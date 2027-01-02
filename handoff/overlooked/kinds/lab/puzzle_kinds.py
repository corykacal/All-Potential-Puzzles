"""Check and query the table of puzzle kinds.

python -B lab/puzzle_kinds.py                 check every row
python -B lab/puzzle_kinds.py --count         how the kinds spread over the columns
python -B lab/puzzle_kinds.py --show vanish   one row
python -B lab/puzzle_kinds.py --gaps          kinds without any result here
"""
import argparse
import csv
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lab"))
import index  # noqa: E402

TABLE = ROOT / "research/background/puzzle_kinds.csv"
FIELDS = "id kind class state move reversible sees hard examples source results parts force places".split()
# The first word of a cell in these columns comes from a fixed list. A reason may follow a colon.
WORDS = {
    "reversible": {"yes", "no", "mixed"},
    "sees": {"all", "part", "nothing"},
    "parts": {"stay", "leave", "change"},
    "force": {"hand", "gravity", "spring", "magnet", "liquid", "light"},
    "places": {"finite", "endless", "flexible"},
}
# Dalgety and Hordern's classes. EPH, for printed matter that is no puzzle, is left out.
CLASSES = "DEX RTF TNG OPN INT JIG ASS PAT FOL SEQ JUG OTH AMB".split()
NONE = "nothing yet"


def first(cell):
    return cell.split(":")[0].strip()


def load(path=TABLE):
    with Path(path).open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def known_ids():
    return {e["id"] for source in (index.books, index.lean_rows, index.family_rows) for e in source()}


def problems(rows, ids):
    seen = set()
    for row in rows:
        name = row.get("id") or "?"
        if list(row) != FIELDS or None in row.values():
            yield f"{name}: wrong columns"
            continue
        if name in seen or not re.fullmatch(r"[a-z][a-z0-9_]*", name):
            yield f"{name}: id is repeated or not in lower case"
        seen.add(name)
        for field in FIELDS:
            if not row[field].strip():
                yield f"{name}: {field} is empty"
        for field, words in WORDS.items():
            if first(row[field]) not in words:
                yield f"{name}: {field} starts with {first(row[field])!r}"
        for code in row["class"].split():
            if code[:3] not in CLASSES or not re.fullmatch(r"[A-Z]{3}-[A-Z&]+", code):
                yield f"{name}: class {code}"
        for link in row["source"].split():
            if not re.fullmatch(r"https?://\S+\.\S+", link):
                yield f"{name}: source {link}"
        if row["results"] != NONE:
            for i in row["results"].split():
                if i not in ids:
                    yield f"{name}: no entry {i} in the index"
    used = {code[:3] for row in rows for code in (row.get("class") or "").split()}
    for missing in sorted(set(CLASSES) - used):
        yield f"no kind for class {missing}"


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", action="store_true")
    parser.add_argument("--gaps", action="store_true")
    parser.add_argument("--show", metavar="ID")
    args = parser.parse_args()
    rows = load()
    if args.show:
        hit = next((r for r in rows if r["id"] == args.show), None)
        if not hit:
            raise SystemExit(f"No kind {args.show}")
        print("\n".join(f"{k}: {v}" for k, v in hit.items()))
    elif args.gaps:
        for r in rows:
            if r["results"] == NONE:
                print(f"{r['id']}: {r['kind']}")
    elif args.count:
        for field in WORDS:
            print(field, dict(Counter(first(r[field]) for r in rows)))
    else:
        issues = list(problems(rows, known_ids()))
        if issues:
            raise SystemExit("\n".join(issues))
        print(f"{len(rows)} kinds checked, {sum(r['results'] == NONE for r in rows)} without a result here.")


if __name__ == "__main__":
    main()
