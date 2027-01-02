"""Look up or validate physical-puzzle claims. Never load the full library to query."""
import argparse
import csv
import re
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / "research"


def entries():
    with (NOTES / "families.csv").open(encoding="utf-8-sig", newline="") as handle:
        yield from csv.DictReader(handle)


def source(ref, folder=NOTES):
    path = (folder / ref).resolve()
    if not path.is_relative_to(ROOT):
        raise ValueError(f"Reference outside project: {ref}")
    return path


def location(row):
    path = source(row["note"])
    with path.open(encoding="utf-8") as handle:
        for n, line in enumerate(handle, 1):
            if row["find"].casefold() in line.casefold():
                return f"{path.relative_to(ROOT).as_posix()}:{n}"
    raise ValueError("Phrase not found: " + row["find"])


def verify(rows):
    issues = []
    ids = {r["id"] for r in rows}
    if len(rows) != len(ids):
        issues.append("Duplicate claim IDs")
    for r in rows:
        if None in r or any(not value or not value.strip() for value in r.values()):
            issues.append(f"Invalid column count or blank value in {r['id']}")
            continue
        if r["evidence"] not in {"proof", "census", "lean", "proposal", "open", "review"}:
            issues.append(f"Unknown evidence type in {r['id']}")
        dangling = set(r["related"].split()) - ids
        if dangling:
            issues.append(f"{r['id']} has unknown neighbors: {sorted(dangling)}")
        try:
            location(r)
        except (ValueError, OSError) as err:
            issues.append(f"{r['id']}: {err}")
    index = (NOTES / "README.md").read_text(encoding="utf-8")
    papers = sorted(NOTES.rglob("*.md"))
    for file in papers:
        name = file.relative_to(NOTES).as_posix()
        if name != "README.md" and f"]({name})" not in index:
            issues.append("Unindexed paper: " + name)
        for target in re.findall(r"\]\(([^ )]+)", file.read_text(encoding="utf-8")):
            if target.startswith(("#", "https://", "http://")):
                continue
            try:
                if not source(unquote(target.split("#")[0]), file.parent).exists():
                    issues.append(f"{name} links to missing {target}")
            except ValueError as exc:
                issues.append(str(exc))
    if issues:
        raise SystemExit("\n".join(issues))
    print(f"{len(ids)} claims and {len(papers)-1} research notes. Local references, IDs and search phrases passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="All words must match. A single exact ID takes precedence.")
    parser.add_argument("--check", action="store_true", help="Verify references, sources and local paper links.")
    parser.add_argument("--related", action="store_true", help="Include direct and incoming neighbors.")
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    rows = list(entries())
    if args.check:
        verify(rows)
        return
    terms = [t.casefold() for t in args.terms]
    matches = [r for r in rows if terms == [r["id"]]]
    if not matches:
        matches = [r for r in rows if all(t in " ".join(r.values()).casefold() for t in terms)]
    if args.related:
        current = {r["id"] for r in matches}
        linked = {i for r in matches for i in r["related"].split()}
        matches += [r for r in rows if r["id"] not in current and (
            r["id"] in linked or current.intersection(r["related"].split()))]
    print(f"{len(matches)} matches")
    for r in matches[:max(0, args.limit)]:
        print(f"{r['id']} [{r['evidence']}] {r['family']} | {location(r)}")
        print(f"  {r['result']} ({r['limit']})")


if __name__ == "__main__":
    if sys.stdout.encoding and sys.stdout.encoding.lower() != "utf-8":
        sys.stdout.reconfigure(errors="backslashreplace")
    main()
