"""Search every note, proof, program and index entry, and read only the part you need.

python -B lab/find.py how far apart do two loose keys have to be   ranked passages from everything
python -B lab/find.py --new "Two hidden bars serve three switches"  is this already proved, known, refuted or open?
python -B lab/find.py --pack shape of the solution space --budget 3000   the best passages in full, up to a size
python -B lab/find.py --read research/bars/or_bars.md:40           the section around a line
python -B lab/find.py --read compact_topology                      an index entry, a claim or a Lean file's statements
python -B lab/find.py --outline research/universal/two_keys.md     headings with line numbers and sizes
python -B lab/find.py --links compact_topology                     what it rests on and what uses it
python -B lab/find.py --exact "fixed_meters|travel meter"          a regular expression, with the heading around each hit

Other ways in:

python -B lab/find.py --map                                        how many entries each topic and form has, to see gaps
python -B lab/find.py --tag hidden --tag lower                     every entry with both tags
python -B lab/find.py --tag solver sliding pieces in a tray        programs by what they do
python -B lab/find.py --like compact_topology                      entries nearest to one you know
python -B lab/find.py --since 2026-12-30                           entries added or changed since a day
python -B lab/find.py --missing                                    entries without a row in index/asked.csv

Narrow any search with --kind, --in, --step, --status and --tag. Sizes are in tokens, about four characters each.
index/asked.csv holds questions and tags for each entry and program, so a search can use words the entry does not.
The first run builds a small search file in .scratch/. Later runs reread only the files that changed.
"""
import argparse
import ast
import collections
import csv
import io
import os
import re
import sqlite3
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import index as library

ROOT = library.ROOT
STORE = ROOT / ".scratch" / "find.sqlite"
VERSION = 2  # raise it when the way files are cut changes
SUFFIXES = {".md", ".lean", ".py", ".js", ".cpp", ".c", ".g"}
KINDS = ["theorem", "known", "dead end", "open", "claim", "lean", "note", "code"]
# Entries were written to be found, so they come before the long text they point to.
ASKED = "index/asked.csv"
FORMS = "exact upper lower build never criterion algorithm hardness counterexample census people method".split()
TOPICS = ("bar key dial plate peg loop tile ball hinge switch shape hidden cube topology group circuit algebraic graph recursion "
          "invariant automaton information order").split()
MEASURES = "moves travel parts positions gap readings mistakes dimension size".split()
PURPOSES = "solver generator checker geometry mesh render page measure helper".split()
WEIGHT = {"theorem": 1.5, "known": 1.3, "dead end": 1.5, "open": 1.3, "claim": 1.25, "lean": 1.1, "note": 1.0, "code": .7}
LONG = 3200  # characters in one passage
STOP = set("a an and are as at be but by can do does for from has have how if in into is it its no not of on or so such "
           "than that the their them then there these they this to was we what when where which who why will with you".split())
SCHEMA = """
create table files(path text primary key, stamp text);
create table parts(id integer primary key, path text, first int, last int, kind text, name text, title text,
                   step text, status text, tags text, size int);
create index parts_path on parts(path);
create index parts_name on parts(name);
create table links(path text, source text, target text, how text);
create index links_source on links(source);
create index links_target on links(target);
create virtual table words using fts5(name, title, body, plain, asks, content='', contentless_delete=1,
                                      tokenize="porter unicode61 tokenchars '_'");
"""


# ---- cutting files into passages

def passage(first, last, kind, name, title, body, step="", status="", plain=""):
    return dict(first=first, last=last, kind=kind, name=name, title=title, body=body, step=step, status=status, plain=plain)


def split_long(lines, first):
    """Cut a long passage at a blank line or between table rows, or anywhere once it is twice too long.
    Yields first line, last line and text."""
    start, size = 0, 0
    for i, line in enumerate(lines):
        size += len(line) + 1
        if size > LONG and not line.strip() and i + 1 < len(lines):
            yield first + start, first + i, "\n".join(lines[start:i])
            start, size = i + 1, 0
        elif i > start and (size > 2 * LONG or size > LONG and line.startswith("|")):
            yield first + start, first + i - 1, "\n".join(lines[start:i])
            start, size = i, len(line) + 1
    if start < len(lines):
        yield first + start, first + len(lines) - 1, "\n".join(lines[start:])


def headings(lines):
    """Line number, level and title of each heading outside code fences."""
    fenced = False
    for n, line in enumerate(lines, 1):
        if line.lstrip().startswith("```"):
            fenced = not fenced
        elif not fenced and (m := re.match(r"(#{1,6})\s+(.+)", line)):
            yield n, len(m[1]), m[2].strip().rstrip("#").strip()


def cut_note(path, lines):
    marks = list(headings(lines))
    trail = {}
    if not marks or marks[0][0] > 1:
        marks.insert(0, (1, 1, Path(path).stem))
    for (n, level, title), after in zip(marks, [m[0] for m in marks[1:]] + [len(lines) + 1]):
        trail = {k: v for k, v in trail.items() if k < level} | {level: title}
        for a, b, text in split_long(lines[n - 1:after - 1], n):
            if text.strip():
                yield passage(a, b, "note", Path(path).stem, " > ".join(trail.values()), text)


def cut_lean(path, lines):
    """One passage for the header and one for each declaration, with the comment above it."""
    decl = re.compile(r"\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                      r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([\w.'«»]+)?")
    starts, depth = [], 0
    for i, line in enumerate(lines):
        if not depth and (m := decl.match(line)):
            j = i
            while j:  # take in attributes and the whole comment above
                above = lines[j - 1].strip()
                if above.endswith("-/"):
                    j -= 1
                    while j and "/-" not in lines[j]:
                        j -= 1
                elif above.startswith(("@[", "--")):
                    j -= 1
                else:
                    break
            starts.append((max(j, starts[-1][0] + 1 if starts else 0), i, m[1] or "instance"))
        depth += line.count("/-") - line.count("-/")
    stem = Path(path).stem
    head = lines[:starts[0][0]] if starts else lines
    for a, b, text in split_long(head, 1):
        if text.strip():
            yield passage(a, b, "lean", stem, stem + " header", text, status="lean")
    for (j, i, name), after in zip(starts, [s[0] for s in starts[1:]] + [len(lines)]):
        # Index the statement and its comment. Proof steps only add noise.
        text = "\n".join(lines[j:after])
        statement = text.partition(":= by")[0][:LONG]
        yield passage(j + 1, after, "lean", name, f"{stem}.{name}", statement, status="lean")


def cut_python(path, lines):
    """One passage for each function or class and for the code between them."""
    try:
        tree = ast.parse("\n".join(lines))
    except (SyntaxError, ValueError):
        yield from cut_code(path, lines)
        return
    stem, at = Path(path).stem, 1
    for n in tree.body + [None]:
        if n and not isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)):
            continue
        start = min([n.lineno] + [d.lineno for d in n.decorator_list]) if n else len(lines) + 1
        pieces = [(stem, path, at, start - 1)] + ([(n.name, f"{stem}.{n.name}", start, n.end_lineno)] if n else [])
        for name, title, a, b in pieces:
            for first, last, text in split_long(lines[a - 1:b], a):
                if text.strip():
                    yield passage(first, last, "code", name, title, text)
        at = n.end_lineno + 1 if n else at


def cut_code(path, lines):
    for a, b, text in split_long(lines, 1):
        if text.strip():
            yield passage(a, b, "code", Path(path).stem, path, text)


def cut_entries(path, text):
    """The index and the tables hold one entry in each block or row."""
    lines = text.splitlines()
    if path in {"index/" + b for b in library.BOOKS.values()}:
        kind = {"index/" + b: k for k, b in library.BOOKS.items()}[path]
        for n, _, name in [h for h in headings(lines) if h[1] == 3]:
            end = next((i for i in range(n, len(lines)) if lines[i].startswith("#")), len(lines))
            body = "\n".join(lines[n:end]).strip()
            fields = dict(re.findall(r"^- (\w+): (.+)$", body, re.M))
            yield passage(n, end, kind, name, name.replace("_", " "), body, fields.get("for", ""), fields.get("status", ""))
    elif path == "research/open_questions.md":
        rows = {int(q["at"].rsplit(":", 1)[1]): q for q in library.questions()}
        yield from cut_note(path, ["" if n in rows else line for n, line in enumerate(lines, 1)])
        for n, q in rows.items():
            yield passage(n, n, "open", q["id"], q["id"], lines[n - 1], q["for"])
    else:
        reader = csv.DictReader(io.StringIO(text))
        last = 1
        for row in reader:
            body = "\n".join(f"{k}: {v}" for k, v in row.items() if k and isinstance(v, str) and v)
            if path == "index/lean.csv":
                yield passage(last + 1, reader.line_num, "lean", row["file"], row["file"] + " " + row["main"], body, row["for"], "lean")
            else:
                yield passage(last + 1, reader.line_num, "claim", row["id"], row["family"], body, status=row["evidence"])
            last = reader.line_num


ENTRIES = {"index/theorems.md", "index/known.md", "index/dead_ends.md", "index/lean.csv",
           "research/families.csv", "research/open_questions.md"}


def cut(path, text):
    lines = text.splitlines()
    if path in ENTRIES:
        return cut_entries(path, text)
    return {".md": cut_note, ".lean": cut_lean, ".py": cut_python}.get(Path(path).suffix, cut_code)(path, lines)


# ---- links between entries and files

def find_links(path, text):
    """Source, target and the kind of link. A target is a path or an entry name."""
    here = Path(path).parent
    if path in ENTRIES:
        for p in cut_entries(path, text):
            fields = dict(re.findall(r"^-? ?(\w+): (.+)$", p["body"], re.M))
            for word in (fields.get("needs", "") + " " + fields.get("related", "")).split():
                yield p["name"], word, "needs" if word in fields.get("needs", "").split() else "related"
            for word in set(re.findall(r"`(\w+)`", p["body"])) | set(re.findall(r"\b\w+_\w+\b", fields.get("instead", ""))):
                yield p["name"], word, "names"
            for target in re.findall(r"(?:research|lab|proofs|audit)/[\w/.-]+\.\w+", fields.get("where", "")):
                yield p["name"], target, "where"
            if fields.get("note"):
                yield p["name"], "research/" + fields["note"], "where"
            for target in re.findall(r"\]\(([^)#\s:]+)", p["body"]):
                yield p["name"], os.path.normpath(here / target).replace("\\", "/"), "where"
        return
    if path.endswith(".md"):
        for target in set(re.findall(r"\]\(([^)#\s:]+)", text)):
            yield path, os.path.normpath(here / target).replace("\\", "/"), "links"
    if Path(path).suffix in {".py", ".lean", ".md"}:
        for target in set(re.findall(r"\b(?:research|lab|proofs|audit)/[\w/-]+\.(?:md|py|lean|csv|js|cpp|c)\b", text)):
            yield path, target, "names"


# ---- keeping the search file fresh

def sources():
    for p in library.tracked():
        if p in ENTRIES or Path(p).suffix in SUFFIXES and not re.search(r"(?:^|/)(?:vendor|node_modules)/|\.min\.js$", p):
            yield p


def connect():
    """Several people may search at once, so the tables are made inside one locked step."""
    try:
        STORE.parent.mkdir(exist_ok=True)
        db = sqlite3.connect(STORE, timeout=60, isolation_level=None)
        try:
            prepare(db)
        except sqlite3.DatabaseError as error:
            if isinstance(error, sqlite3.OperationalError):
                raise
            db.close()
            discard()
            db = sqlite3.connect(STORE, timeout=60, isolation_level=None)
            prepare(db)
    except (OSError, sqlite3.Error) as error:
        print(f"Searching without a saved file ({error}).", file=sys.stderr)
        db = sqlite3.connect(":memory:", isolation_level=None)
        prepare(db)
    return db


def discard():
    """Throw away a damaged search file. It is rebuilt from the library."""
    for end in ("", "-journal", "-wal", "-shm"):
        try:
            Path(f"{STORE}{end}").unlink(missing_ok=True)
        except OSError:
            pass  # someone else has it open


def prepare(db, fresh=False):
    if not fresh and db.execute("pragma user_version").fetchone()[0] == VERSION:
        return
    db.execute("begin immediate")
    if fresh or db.execute("pragma user_version").fetchone()[0] != VERSION:
        for table in ("files", "parts", "links", "words"):
            db.execute(f"drop table if exists {table}")
        for statement in filter(str.strip, SCHEMA.split(";")):
            db.execute(statement)
        db.execute(f"pragma user_version={VERSION}")
    db.execute("commit")


@lru_cache(None)
def asked():
    """Entry name or program path to the questions it answers and its tags."""
    try:
        with open(ROOT / ASKED, encoding="utf-8-sig", newline="") as f:
            return {r["id"]: (r["asks"] or "", r["tags"] or "") for r in csv.DictReader(f)}
    except (OSError, KeyError, csv.Error):
        return {}


def stamp(path):
    """Size and time. Entries and described programs also change when their questions or everyday words do."""
    also = [ASKED, "index/plain_words.md"] if path in ENTRIES else [ASKED] if path in asked() else []
    found = []
    for p in [path] + [p for p in also if (ROOT / p).is_file()]:
        s = (ROOT / p).stat()
        found.append(f"{s.st_size}:{s.st_mtime_ns}")
    return " ".join(found)


def compare(db):
    """Files as they are now, files that left and files to read again."""
    now = {}
    for p in sources():
        try:
            now[p] = stamp(p)
        except OSError:
            pass  # moved away a moment ago
    old = dict(db.execute("select path, stamp from files"))
    return now, [p for p in old if p not in now], [p for p in now if old.get(p) != now[p]]


def refresh(db):
    """Reread new and changed files and forget deleted ones."""
    _, gone, changed = compare(db)
    if not gone and not changed:
        return 0
    db.execute("begin immediate")
    try:
        now, gone, changed = compare(db)  # someone else may have done it while we waited
        read = {}
        for p in list(changed):
            try:
                text = (ROOT / p).read_text(encoding="utf-8-sig", errors="replace")
                read[p] = list(cut(p, text)), list(find_links(p, text))
            except Exception as error:  # a half-written row must not stop everyone's search
                print(f"Could not read {p} ({error}). Its last good version is still searched.", file=sys.stderr)
                changed.remove(p)
        for p in gone + changed:
            db.execute("delete from words where rowid in (select id from parts where path=?)", (p,))
            for table in ("parts", "links", "files"):
                db.execute(f"delete from {table} where path=?", (p,))
        for p in changed:
            cuts, links = read[p]
            for k, c in enumerate(cuts):
                about = asked().get(c["name"] if p in ENTRIES and c["kind"] != "note" else p if not k else "", ("", ""))
                row = db.execute("insert into parts(path,first,last,kind,name,title,step,status,tags,size) values(?,?,?,?,?,?,?,?,?,?)",
                                 (p, c["first"], c["last"], c["kind"], c["name"], c["title"], c["step"], c["status"], about[1], len(c["body"]) // 4))
                plain = ", ".join(library.plain_words().get(c["name"], []))
                # Joined names are also found by their separate words.
                spoken = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", c["name"]).replace("_", " ")
                db.execute("insert into words(rowid,name,title,body,plain,asks) values(?,?,?,?,?,?)",
                           (row.lastrowid, f"{c['name']} {spoken}", c["title"], c["body"], plain, about[0]))
            db.executemany("insert into links values(?,?,?,?)", [(p, *link) for link in links])
            db.execute("insert into files values(?,?)", (p, now[p]))
    except BaseException:
        db.execute("rollback")
        raise
    db.execute("commit")
    return len(gone) + len(changed)


# ---- searching

def terms(text):
    found = re.findall(r"\w+", text.casefold())
    return list(dict.fromkeys(w for w in found if w not in STOP)) or found


RANK = (4.0, 3.0, 1.0, 4.0, 2.0)  # name, title, body, everyday words, questions


def search(db, text, args, pool=400):
    """Passages by BM25, with more weight on names, entries and passages that hold all the words."""
    words = terms(text)
    if not words:
        return []
    query = " OR ".join(f'"{w}"' for w in words)
    best = f"""select rowid as r, -bm25(words, {', '.join(map(str, RANK))}) as score
               from words where words match ? order by score desc limit ?"""
    rows = db.execute(f"select p.*, b.score from ({best}) b join parts p on p.id=b.r",
                      (query, 50000 if narrowed(args) else pool))
    keys = [c[0] for c in rows.description]
    hits = [h for h in (dict(zip(keys, r)) for r in rows) if wanted(h, args)]
    for h in hits:
        h["score"] *= WEIGHT[h["kind"]]
        if h["path"].startswith("handoff/") or "/test_" in h["path"]:
            h["score"] *= .7
    hits.sort(key=lambda h: -h["score"])
    return hits


def narrowed(args):
    return args.kind or args.place or args.step or args.status or args.tag


def wanted(h, args):
    return ((not args.kind or h["kind"] in args.kind) and (not args.place or h["path"].startswith(tuple(args.place)))
            and (not args.step or args.step in h["step"].split())
            and (not args.status or h["status"].startswith(args.status)) and set(args.tag or []) <= set(h["tags"].split()))


def spread(hits, count, each=2):
    """Each entry once and at most `each` passages from one note or program, so nothing fills the page."""
    seen, out = collections.Counter(), []
    for h in hits:
        if len(out) >= count:
            break
        entry = h["path"] in ENTRIES and h["kind"] != "note"
        key = h["name"] if entry else h["path"]
        if seen[key] < (1 if entry else each):
            seen[key] += 1
            out.append(h)
    return out


def text_of(h):
    lines = (ROOT / h["path"]).read_text(encoding="utf-8-sig", errors="replace").splitlines()
    return "\n".join(lines[h["first"] - 1:h["last"]])


def snippet(h, words, width=200):
    """The sentence window with the most query words."""
    text = text_of(h)
    if h["path"].endswith(".csv"):
        row = next((r for r in (library.lean_rows() if h["kind"] == "lean" else library.family_rows()) if r["id"] == h["name"]), {})
        text = row.get("says") or f"{row.get('result', '')}. Limit: {row.get('limit', '')}"
    elif h["kind"] in library.BOOKS:
        f = dict(re.findall(r"^- (\w+): (.+)$", text, re.M))
        text = f.get("says") or f"{f.get('tried', '')} {f.get('why', '')}"
    elif h["kind"] == "note":
        text = re.sub(r"^#+ .*$", "", text, flags=re.M)
    text = " ".join(text.split())
    if len(text) <= width:
        return text
    low, best = text.casefold(), (0, 0)
    stems = [w[:max(4, len(w) - 3)] for w in words]
    for m in re.finditer(r"(?:^|(?<=[.;|] ))\S", text):
        window = low[m.start():m.start() + width]
        best = max(best, (sum(s in window for s in stems), -m.start()))
    at = -best[1]
    return ("... " if at else "") + text[at:at + width].rsplit(" ", 1)[0] + " ..."


def show(h, words):
    tag = " ".join(filter(None, [h["kind"], h["status"] if h["status"] != h["kind"] else "", f"[{h['step']}]" if h["step"] else ""]))
    name = h["name"] if h["path"] in ENTRIES and h["kind"] != "note" else "" if h["title"] == h["path"] else h["title"]
    print(f"{h['path']}:{h['first']}  {name}  ({tag}, {h['size']} tokens)\n  {snippet(h, words)}")


def around(path, line):
    """The heading above a line, for plain text search."""
    last = ""
    for n, _, title in headings((ROOT / path).read_text(encoding="utf-8-sig", errors="replace").splitlines()):
        if n > line:
            break
        last = title
    return last


# ---- commands

def run_new(db, text, args):
    """The closest entry of each kind, so that earlier work and failed routes are both seen."""
    words, hits = terms(text), search(db, text, args, 50000)
    titles = {"theorem": "Proved here", "lean": "Checked by Lean", "claim": "Claims in the catalog", "known": "Published results",
              "dead end": "Routes that failed", "open": "Open questions", "note": "Notes", "code": "Programs"}
    for kind, title in titles.items():
        best = spread([h for h in hits if h["kind"] == kind], 3, 1)
        if best:
            print(f"== {title}")
            for h in best:
                show(h, words)
    if not hits:
        raise SystemExit("Nothing matched any of these words. Say it in other words.")
    print("\nRead the closest ones with --read. Then search the web for a published theorem before proving it.")


def run_pack(hits, args):
    left = args.budget
    for h in spread(hits, 40, 3):
        if h["size"] + 20 > left:
            continue
        text = text_of(h)
        cost = len(text) // 4 + 20
        if cost > left:
            continue
        left -= cost
        print(f"--- {h['path']}:{h['first']}-{h['last']}  {h['title']}\n{text.strip()}\n")
        if left < 120:
            break
    if left == args.budget:
        print("No passage fits. Raise --budget.")
    print(f"--- about {args.budget - left} of {args.budget} tokens used")


def run_read(db, what, args):
    path, _, line = re.sub(r"^\./", "", what.replace("\\", "/")).partition(":") if not re.match(r"\w:[\\/]", what) else (what, "", "")
    line = re.match(r"\d+", line)
    if (full := (ROOT / path).resolve()).is_file():
        if ROOT.resolve() not in full.parents:
            raise SystemExit("That file is outside the library.")
        path = full.relative_to(ROOT.resolve()).as_posix()
    elif "." in path:
        path = library.resolve(path) or path
    if (ROOT / path).is_file():
        lines = (ROOT / path).read_text(encoding="utf-8-sig", errors="replace").splitlines()
        size = sum(map(len, lines)) // 4
        if not line:
            if size <= args.budget:
                print("\n".join(lines))
            elif db.execute("select 1 from parts where path=?", (path,)).fetchone():
                print(f"{path} is about {size} tokens. Pick a section:")
                run_outline(db, path)
            else:
                print(f"{path} is about {size} tokens. Give a line, as in {path}:1, or raise --budget.")
            return
        n = int(line[0])
        if not 0 < n <= len(lines):
            raise SystemExit(f"{path} has {len(lines)} lines.")
        row = db.execute("select first,last,title from parts where path=? and first<=? and last>=? order by last-first",
                         (path, n, n)).fetchone()
        a, b, title = row or (max(1, n - 20), min(len(lines), n + 40), path)
        if len("\n".join(lines[a - 1:n])) > args.budget * 4:
            a = max(a, n - 5)  # a long passage starts near the line that was asked for
        print(f"--- {path}:{a}-{b}  {title}")
        print(clip("\n".join(lines[a - 1:b]), args.budget))
        return
    rows = db.execute("select path,first,last,kind,name,title from parts where name=? or title like ? escape '!'",
                      (what, "%." + what.replace("_", "!_"))).fetchall()
    if not rows:
        raise SystemExit(f"Nothing is named {what}. Search for it without --read.")
    # Entries first, then declarations. A whole note or program is only pointed to.
    files = {r[0] for r in rows if r[0] not in ENTRIES and Path(r[0]).stem == what}
    rows = sorted([r for r in rows if r[0] not in files], key=lambda r: (r[0] not in ENTRIES, r[0].startswith("handoff/")))
    for path, a, b, _, _, title in rows[:6]:
        print(f"--- {path}:{a}-{b}  {title}")
        print(clip("\n".join((ROOT / path).read_text(encoding="utf-8-sig").splitlines()[a - 1:b]), args.budget // min(len(rows), 6)))
    for path, a, *_ in rows[6:12]:
        print(f"also {path}:{a}")
    if len(rows) > 12:
        print(f"and {len(rows) - 12} more")
    for path in sorted(files, key=lambda p: (p.startswith("handoff/"), p))[:6]:
        print(f"file {path}  (--outline shows its sections)")
    if what in library.lean_files():
        library.signature(what, [])


def clip(text, budget):
    return text if len(text) <= budget * 4 else text[:budget * 4] + "\n... raise --budget to see the rest"


def run_outline(db, path):
    path = library.resolve(path.replace("\\", "/")) or path
    rows = []
    for a, b, title, size in db.execute("select first,last,title,size from parts where path=? order by first", (path,)):
        if rows and rows[-1][2] == title:
            rows[-1][1], rows[-1][3] = b, rows[-1][3] + size
        else:
            rows.append([a, b, title, size])
    for a, b, title, size in rows:
        print(f"{a:5}-{b:<5} {size:5} tokens  {title}")
    if not rows:
        raise SystemExit(f"No such file: {path}")


def run_links(db, what):
    what = what.replace("\\", "/")
    if "/" in what:
        what = library.resolve(what) or what
    out = db.execute("select distinct how,target from links where source=? order by how,target", (what,)).fetchall()
    back = db.execute("select distinct how,source from links where target=? order by how,source", (what,)).fetchall()
    names = {r[0] for r in db.execute("select name from parts")} | {r[0] for r in db.execute("select path from files")}
    for title, rows in (("Rests on or points to", out), ("Used or named by", back)):
        groups = collections.defaultdict(list)
        for how, other in rows:
            if other in names and other != what:
                groups[how].append(other)
        print(f"== {title}")
        for how, others in groups.items():
            print(f"  {how}: {'  '.join(others[:30])}" + (f"  and {len(others) - 30} more" if len(others) > 30 else ""))
    if not out and not back:
        print("No links. Give an entry name or a path.")


def run_exact(pattern, args):
    try:
        rule, count = re.compile(pattern, re.I), 0
    except re.error as error:
        raise SystemExit(f"Not a regular expression ({error}). Put a backslash before ( ) [ ] . * + ?")
    for path in sorted(sources(), key=lambda p: (p.startswith("handoff/"), p not in ENTRIES)):
        if args.place and not path.startswith(tuple(args.place)):
            continue
        for n, line in enumerate((ROOT / path).read_text(encoding="utf-8-sig", errors="replace").splitlines(), 1):
            if m := rule.search(line):
                count += 1
                if count <= args.limit:
                    a = max(0, m.start() - 80)
                    under = around(path, n) if path.endswith(".md") else ""
                    print(f"{path}:{n}  {under}\n  {line[a:m.end() + 120].strip()}")
    print(f"{count} lines match." + (" Raise --limit or narrow with --in." if count > args.limit else ""))


def entries(db, args):
    """Every entry and described program that passes the filters, one dictionary each."""
    rows = db.execute("select * from parts where tags<>'' or kind in ('theorem','known','dead end','open','claim') order by path,first")
    keys = [c[0] for c in rows.description]
    return [h for h in (dict(zip(keys, r)) for r in rows) if wanted(h, args)]


def run_list(found, args):
    for h in found[:args.limit]:
        print(f"{h['path']}:{h['first']}  {h['title'] if h['path'] in ENTRIES and h['kind'] != 'code' else ''}  ({h['kind']}; {h['tags']})")
    print(f"{len(found)} found." + (" Raise --limit, or add words to rank them." if len(found) > args.limit else ""))


def run_map(db, args):
    """Counts of entries by topic and form. A small number is a gap or a place nobody tagged."""
    found = [set(h["tags"].split()) for h in entries(db, args) if h["kind"] != "code"]
    short = [f[:6] for f in FORMS]
    print(" " * 12 + "".join(f"{s:>7}" for s in short))
    for topic in TOPICS + MEASURES:
        print(f"{topic:12}" + "".join(f"{sum({topic, form} <= t for t in found):7}" for form in FORMS))
    print("\nList a cell with --tag TOPIC --tag FORM. The forms are " + ", ".join(FORMS) + ".")
    programs = [h["tags"].split() for h in entries(db, args) if h["kind"] == "code"]
    print("Programs: " + ", ".join(f"{p} {sum(p in t for t in programs)}" for p in PURPOSES) + ".")


def run_like(db, what, args):
    found = db.execute("select * from parts where name=? or path=? order by tags='', path like 'handoff/%', id limit 1", (what, what))
    keys = [c[0] for c in found.description]
    row = next((dict(zip(keys, r)) for r in found), None)
    if not row:
        raise SystemExit(f"Nothing is named {what}.")
    text = f"{row['title']} {asked().get(what, ('',))[0]} {snippet(row, [], 900)}"
    for h in spread([h for h in search(db, text, args) if h["name"] != row["name"]], args.limit, 1):
        show(h, terms(text))


def run_since(db, day, args):
    """Entries on lines that git has added since a day, with those not committed yet."""
    def added(*command):
        out = subprocess.run(["git", *command, "-U0", "--", *sorted(ENTRIES)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
        if out.returncode:
            raise SystemExit(out.stderr.strip())
        return re.findall(r'^\+(?:### |\| \[|"?)([^\],"\n]+)', out.stdout, re.M)
    names = set(added("log", f"--since={day} 00:00", "--format=", "-p")) | set(added("diff", "HEAD"))
    run_list([h for h in entries(db, args) if h["kind"] != "code" and h["name"] in names], args)


def run_missing(db):
    have = asked()
    gone = sorted({n for n, in db.execute("select distinct name from parts where path in (%s) and kind<>'note'"
                                          % ",".join("?" * len(ENTRIES)), sorted(ENTRIES))} - set(have))
    print("\n".join(gone) or "Every entry has questions.")
    names = {n for n, in db.execute("select distinct name from parts")} | set(sources())
    for n in sorted(set(have) - names):
        print(f"{n}: gone from the library, so its row in {ASKED} can go")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        run()
    except sqlite3.DatabaseError as error:
        if isinstance(error, sqlite3.OperationalError):
            raise
        print("The search file was damaged. Starting it afresh.", file=sys.stderr)
        discard()
        run()


def run():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("words", nargs="*")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--new", action="store_true", help="the closest earlier work of every kind")
    mode.add_argument("--pack", action="store_true", help="print whole passages up to --budget")
    mode.add_argument("--read", metavar="WHAT", help="a path, path:line or name")
    mode.add_argument("--outline", metavar="PATH")
    mode.add_argument("--links", metavar="WHAT", help="a name or a path")
    mode.add_argument("--exact", metavar="REGEX")
    mode.add_argument("--map", action="store_true", help="count entries by topic and form")
    mode.add_argument("--like", metavar="NAME", help="entries nearest to this one")
    mode.add_argument("--since", metavar="DAY", help="entries added or changed since YYYY-MM-DD")
    mode.add_argument("--missing", action="store_true", help="entries without questions and tags")
    mode.add_argument("--rebuild", action="store_true", help="start the search file afresh")
    parser.add_argument("--kind", action="append", choices=KINDS)
    parser.add_argument("--in", dest="place", action="append", metavar="FOLDER", help="such as research/bars")
    parser.add_argument("--step", help="a step of the goal, such as M or D")
    parser.add_argument("--status", help="lean, reviewed, written, draft, computed, or a claim's evidence")
    parser.add_argument("--tag", action="append", choices=FORMS + TOPICS + MEASURES + PURPOSES, metavar="TAG", help="repeat it to need several; --map lists most")
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--budget", type=int, default=3000, help="tokens for --pack and --read")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be at least 1")
    if args.since and not re.fullmatch(r"\d{4}-\d\d-\d\d", args.since):
        parser.error("write the day as YYYY-MM-DD")
    if args.place:
        args.place = [re.sub(r"^\./", "", p.replace("\\", "/")) for p in args.place]
    args.step = args.step and args.step.upper()
    args.status = args.status and args.status.lower().removesuffix("ed")  # review and reviewed are one status
    if args.words and (args.exact or args.read or args.outline or args.links or args.like or args.since or args.map):
        parser.error("put quotes around the whole phrase, and give no other words")
    if args.exact:
        return run_exact(args.exact, args)
    db = connect()
    if args.rebuild:
        prepare(db, fresh=True)
    changed = refresh(db)
    if args.rebuild:
        print(f"{changed} files, {db.execute('select count(*) from parts').fetchone()[0]} passages, "
              f"{STORE.stat().st_size / 1e6:.1f} MB")
        return
    if args.read:
        return run_read(db, args.read, args)
    if args.outline:
        return run_outline(db, args.outline)
    if args.links:
        return run_links(db, args.links)
    if args.map:
        return run_map(db, args)
    if args.like:
        return run_like(db, args.like, args)
    if args.since:
        return run_since(db, args.since, args)
    if args.missing:
        return run_missing(db)
    text = " ".join(args.words)
    if not text and args.tag:
        return run_list(entries(db, args), args)
    if not text:
        parser.error("give words, or --read, --outline, --links or --exact")
    if args.new:
        return run_new(db, text, args)
    hits = search(db, text, args)
    if not hits:
        raise SystemExit("Nothing found. Try other words or fewer limits."
                         + (" Claims, notes and programs carry no step." if args.step else "")
                         + (" Only index entries and programs carry tags." if args.tag else ""))
    if args.pack:
        return run_pack(hits, args)
    for h in spread(hits, args.limit):
        show(h, terms(text))


if __name__ == "__main__":
    main()
