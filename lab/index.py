"""Find a theorem, a known result, a dead end or an open question without loading the library.

python -B lab/index.py free plate          every source, all words must match
python -B lab/index.py --show one_body     one whole entry
python -B lab/index.py --for M --status lean   everything that serves one step
python -B lab/index.py --lean CompactMachine circuit_machine   the exact Lean statement
python -B lab/index.py --check             the index, file places and names
python -B lab/index.py --relink            mend Markdown links after git mv
"""
import argparse
import csv
import os
import re
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "index"
BOOKS = {"theorem": "theorems.md", "known": "known.md", "dead end": "dead_ends.md"}
FIELDS = {
    "theorem": ({"status", "where", "says", "for"}, {"limits", "needs"}),
    "known": ({"cite", "says", "gives", "for"}, {"limits", "where", "read", "use"}),
    "dead end": ({"tried", "why", "where", "for"}, {"instead"}),
}
STATUS = {"lean", "reviewed", "written", "draft", "computed"}
STEPS = {"M", "A", "A-", "B", "C", "D", "E", "O", "T",
         "cost", "word", "limit", "bound", "example"}
# These notes carry the universal theorem. Some entry has to name each of them.
COVERED = (r"research/universal/(?:compact_compiler|two_keys|one_machine|one_dial|tracking_fibers|hidden_start_games"
           r"|hidden_parts|travel_meters|exact_travel|departure_criterion|departure_limits|loose_distance|loose_recipe"
           r"|shared_steps|\w+_review|compact_machine_prior|unified_prior)\.md",
           r"research/universal/(?:one_body|hole_free|hole_free_small|knot_cube)\.md", r"research/bars/\w+\.md",
           r"research/travel/night_gap\.md", r"audit/lean_\w+\.md")
# Where files may stand. AGENTS.md gives the same rules in words.
ROOT_NOTES = {"README.md", "AGENTS.md", "CLAUDE.md", "CONTRIBUTING.md", "THEORY.md", "INDEX.md"}
RESEARCH_TOP = {"README.md", "open_questions.md", "papers.md", "families.csv", "track_census.csv"}
NAME = r"[a-z0-9][a-z0-9_]*\.(?:md|csv|json|txt|svg|png)"
# A status page outside the index goes stale.
STATUS_PAGE = r"(?:.*/)?(?:STATUS|NEXT|HANDOFF|TODO|PROGRESS)\.md"
DECL = r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+"


@lru_cache(None)
def tracked():
    """Files known to git, plus new ones it does not ignore."""
    out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"], cwd=ROOT,
                         capture_output=True, text=True, encoding="utf-8", check=True)
    return [p for p in out.stdout.splitlines() if (ROOT / p).is_file()]


@lru_cache(None)
def committed():
    out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True,
                         encoding="utf-8", check=True)
    return set(out.stdout.splitlines())


@lru_cache(None)
def resolve(path):
    """A path in the repository. A file that moved is found by its unique name."""
    if (ROOT / path).is_file():
        return path
    same = [p for p in tracked() if p.rsplit("/", 1)[-1] == path.rsplit("/", 1)[-1]]
    return same[0] if len(same) == 1 else None


@lru_cache(None)
def lean_files():
    """File stem to path. The copy in proofs/ wins over a copy still waiting in handoff/."""
    found = {}
    for p in sorted(tracked(), key=lambda p: not p.startswith("proofs/")):
        if re.fullmatch(r"proofs/\w+\.lean|handoff/(?:\w[\w-]*/)+proofs/\w+\.lean", p):
            found.setdefault(Path(p).stem, p)
    return found


def books():
    for kind, name in BOOKS.items():
        entry = None
        for n, line in enumerate((INDEX / name).read_text(encoding="utf-8").splitlines(), 1):
            if line.startswith("### "):
                if entry:
                    yield entry
                entry = {"kind": kind, "id": line[4:].strip(), "at": f"index/{name}:{n}"}
            elif entry and (m := re.match(r"- (\w+): (.+)", line)):
                entry[m[1]] = m[2].strip()
            elif entry and line.startswith("#"):
                yield entry
                entry = None
            elif entry and line.strip():
                entry["bad"] = f"line {n} is not '- field: text'"
        if entry:
            yield entry


def lean_rows():
    with (INDEX / "lean.csv").open(encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            yield {"kind": "lean", "id": row["file"], "status": "lean", **row}


def family_rows():
    with (ROOT / "research/families.csv").open(encoding="utf-8-sig", newline="") as handle:
        for row in csv.DictReader(handle):
            yield {"kind": "claim", **row}


def questions():
    path = ROOT / "research/open_questions.md"
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("| [") and (cells := [c.strip() for c in line.strip("| ").split(" | ")]):
            step = re.match(r"\((.*?)\)", cells[-1])
            yield {"kind": "open", "id": re.match(r"\[(.*?)\]", cells[0])[1], "at": f"research/open_questions.md:{n}",
                   "known": cells[1], "next": cells[-1], "for": step[1] if step else ""}


@lru_cache(None)
def plain_words():
    """Entry id to the everyday words a designer may search for."""
    found = {}
    for line in (INDEX / "plain_words.md").read_text(encoding="utf-8").splitlines():
        if m := re.match(r"- ([^:]+): (.+)", line):
            for i in m[2].split():
                found.setdefault(i, []).extend(m[1].casefold().split(", "))
    return found


def everything():
    for source in (books, lean_rows, questions, family_rows):
        for e in source():
            yield e | {"plain": ", ".join(plain_words().get(e["id"], []))}


def brief(e, width=230):
    """One or two lines for one entry."""
    text = {"lean": "says", "claim": "result", "open": "known", "theorem": "says",
            "known": "says", "dead end": "why"}[e["kind"]]
    where = {"lean": lambda: lean_files().get(e["id"], "?"), "claim": lambda: "research/" + e["note"],
             "open": lambda: e["at"]}.get(e["kind"], lambda: e.get("where", e["at"]))()
    tag = " ".join(filter(None, [e["kind"], e.get("status") if e["kind"] != "lean" else "", e.get("evidence"),
                                 f"[{e['for']}]" if e.get("for") else ""]))
    body = " ".join(e[text].split())
    return f"{e['id']}  ({tag})  {where}\n  {body if len(body) <= width else body[:width] + ' ...'}"


def signature(stem, names):
    """Exact Lean statements, read from the file."""
    path = lean_files().get(stem)
    if not path:
        raise SystemExit(f"No Lean file named {stem}")
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
    row = next((r for r in lean_rows() if r["id"] == stem), None)
    for name in names or (row["main"].split() if row else []):
        at = [i for i, line in enumerate(lines) if declares(line, name)]
        if not at:
            print(f"{path}: no {name}")
        for i in at:
            taken = []
            for line in lines[i:i + 40]:
                head, stop, _ = line.partition(":=")
                taken.append(head.rstrip())
                if stop or not line.strip():
                    break
            print(f"{path}:{i + 1}\n" + "\n".join(taken).rstrip() + "\n")


def declares(line, name):
    return re.search(DECL + r"(?:[\w.'«»]*\.)?" + re.escape(name.split(".")[-1]) + r"(?![\w'.])", line)


def layout():
    """Files that stand in the wrong place or carry a name the rules do not allow."""
    names = {}
    for path in sorted(committed() | {p for p in tracked() if p.startswith("research/")}):
        if not (ROOT / path).is_file():
            continue
        parts = path.split("/")
        if len(parts) == 1 and path.endswith(".md") and path not in ROOT_NOTES:
            yield f"{path}: the root holds only {', '.join(sorted(ROOT_NOTES))}"
        if re.fullmatch(STATUS_PAGE, path) and parts[0] != "handoff":
            yield f"{path}: put open work in research/open_questions.md"
        if parts[0] != "research":
            continue
        if len(parts) == 2 and parts[1] not in RESEARCH_TOP:
            yield f"{path}: move it into research/<area>/"
        if len(parts) > 3:
            yield f"{path}: research has one level of areas"
        if len(parts) == 3:
            if not re.fullmatch(NAME, parts[2]):
                yield f"{path}: use lower case words joined by underscores"
            if parts[2] in names:
                yield f"{path}: {names[parts[2]]} has the same name"
            names[parts[2]] = path


def relink():
    """Point relative Markdown links at files that moved. Only a unique file name is followed."""
    places = {}
    for p in tracked():
        places.setdefault(p.rsplit("/", 1)[-1], []).append(p)
    for path in (p for p in tracked() if p.endswith(".md")):
        text = (ROOT / path).read_bytes().decode("utf-8")
        here = (ROOT / path).parent

        def mend(m):
            target = m[1]
            if re.match(r"[a-z]+:|/", target) or (here / target).exists():
                return m[0]
            found = places.get(target.rsplit("/", 1)[-1], [])
            if len(found) != 1:
                print(f"{path}: {target} has {len(found)} candidates")
                return m[0]
            return "](" + os.path.relpath(ROOT / found[0], here).replace("\\", "/") + m[2]

        new = re.sub(r"\]\(([^)#\s]+)([#)])", mend, text)
        if new != text:
            (ROOT / path).write_bytes(new.encode("utf-8"))
            print("Mended", path)


def check():
    issues, moved = list(layout()), []
    rows, lean = list(books()), list(lean_rows())
    claims = {r["id"] for r in family_rows()}
    ids = [e["id"] for e in rows]
    stems = [e["id"] for e in lean]
    issues += [f"Duplicate id {i}" for i in {i for i in ids if ids.count(i) > 1}]
    issues += [f"Duplicate Lean row {i}" for i in {i for i in stems if stems.count(i) > 1}]
    known = set(ids) | set(stems) | claims

    def steps(e):
        bad = set(e.get("for", "").split()) - STEPS
        if bad or not e.get("for"):
            issues.append(f"{e['id']}: unknown or missing step {sorted(bad)}")

    named = set()
    for e in rows:
        must, may = FIELDS[e["kind"]]
        have = set(e) - {"kind", "id", "at", "bad"}
        if e.get("bad") or must - have or have - must - may:
            issues.append(f"{e['at']} {e['id']}: {e.get('bad', '')} missing {sorted(must - have)} extra {sorted(have - must - may)}")
            continue
        steps(e)
        if e["kind"] == "theorem" and e["status"] not in STATUS:
            issues.append(f"{e['id']}: status {e['status']}")
        for need in e.get("needs", "").split():
            if need not in known:
                issues.append(f"{e['id']}: needs unknown {need}")
        for part in e.get("where", "").split("; "):
            path = part.split(" ")[0]
            if not path:
                continue
            real = resolve(path)
            if not real:
                issues.append(f"{e['id']}: no file {path}")
                continue
            named.add(real)
            if real != path:
                moved.append(f"{e['id']}: {path} is now {real}")
            if real.endswith(".lean"):
                text = (ROOT / real).read_text(encoding="utf-8").splitlines()
                for name in re.findall(r"`([^`]+)`", part):
                    if not any(declares(line, name) for line in text):
                        issues.append(f"{e['id']}: {real} has no {name}")
    for e in lean:
        if None in e or None in e.values():
            issues.append(f"lean.csv {e['id']}: wrong number of cells")
            continue
        steps(e)
        if e["id"] not in lean_files():
            issues.append(f"lean.csv {e['id']}: no such Lean file")
            continue
        text = (ROOT / lean_files()[e["id"]]).read_text(encoding="utf-8").splitlines()
        for name in e["main"].split():
            if not any(declares(line, name) for line in text):
                issues.append(f"lean.csv {e['id']}: no theorem {name}")
        for need in e["needs"].split():
            if need not in lean_files():
                issues.append(f"lean.csv {e['id']}: needs unknown {need}")
    for stem, path in lean_files().items():
        if stem not in stems:
            # Only remind while a file is uncommitted or its header says WORK IN PROGRESS.
            head = (ROOT / path).read_text(encoding="utf-8")[:300]
            done = path in committed() and "WORK IN PROGRESS" not in head
            (issues if done else moved).append(f"No line in index/lean.csv for {path}")
    for path in tracked():
        if any(re.fullmatch(c, path) for c in COVERED) and path not in named:
            issues.append(f"No index entry names {path}")
    for q in questions():
        if set(q["for"].split()) - STEPS or not q["for"]:
            issues.append(f"{q['at']}: start the next test with the step it serves, such as (M)")
    issues += [f"plain_words.md names unknown {i}" for i in plain_words() if i not in known]
    for target in re.findall(r"\]\(([^)#: ]+)\)", (ROOT / "INDEX.md").read_text(encoding="utf-8")):
        if not (ROOT / target).exists():
            issues.append(f"INDEX.md links to missing {target}")
    for line in moved:
        print("Reminder:", line)
    if issues:
        raise SystemExit("\n".join(issues))
    print(f"{len(rows)} entries, {len(lean)} Lean files, {len(claims)} claims and "
          f"{len(list(questions()))} open questions agree with the files.")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("terms", nargs="*")
    parser.add_argument("--show", metavar="ID")
    parser.add_argument("--for", dest="step", metavar="STEP", help=" ".join(sorted(STEPS)))
    parser.add_argument("--kind", choices=["theorem", "known", "dead end", "lean", "open", "claim"])
    parser.add_argument("--status", choices=sorted(STATUS))
    parser.add_argument("--lean", metavar="FILE", help="print exact statements; terms name the theorems")
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--relink", action="store_true", help="mend Markdown links after files moved")
    args = parser.parse_args()
    if args.relink:
        return relink()
    if args.check:
        return check()
    if args.lean:
        return signature(args.lean, args.terms)
    if args.show:
        hits = [e for e in everything() if e["id"] == args.show]
        for e in hits:
            print("\n".join(f"{k}: {v}" for k, v in e.items() if v))
        raise SystemExit(0 if hits else f"No entry {args.show}")
    if not (args.terms or args.step or args.kind or args.status):
        parser.error("give words, --show, --for, --kind, --status, --lean or --check")
    words = [w.casefold() for w in args.terms]
    hits = []
    for e in everything():
        text = " ".join(str(v) for v in e.values()).casefold()
        if (all(w in text for w in words) and (not args.step or args.step in e.get("for", "").split())
                and (not args.kind or e["kind"] == args.kind)
                and (not args.status or e.get("status") == args.status)):
            plain = plain_words().get(e["id"], [])
            hits.append((-sum(2 * (w in plain) + (w in e["id"].casefold()) for w in words), len(hits), e))
    for _, _, e in sorted(hits, key=lambda h: h[:2])[:args.limit]:
        print(brief(e))
    if len(hits) > args.limit:
        print(f"{len(hits) - args.limit} more. Add a word, --kind or --limit.")
    if not hits:
        print("Nothing found. Try fewer words.")


if __name__ == "__main__":
    main()
