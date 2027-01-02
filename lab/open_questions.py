"""Search the reviewed questions or locate possible new ones in the research notes."""
import argparse
import re
import sys
from pathlib import Path

NOTES = Path(__file__).resolve().parents[1] / "research"
INDEX = NOTES / "open_questions.md"
# A link may carry an anchor or lead out of research/. Web addresses contain a colon and do not match.
LINK = re.compile(r"\[([^\]]+)\]\(([\w./-]+)(?:#[^)]*)?\)")
# These phrases are leads only. "Open" alone mostly finds open sets or gates.
MARKER = re.compile(
    r"\b(?:conjectur\w*|(?:open|unresolved|unanswered) (?:question|problem|case|bound)"
    r"|(?:remains?|still|left|leaves?) (?:an? )?(?:open|unknown|unsettled|unresolved)"
    r"|(?:leaves?|leaving|left) [^.]{1,100} open(?=[.?!])"
    r"|(?:do not know|not yet known|does not settle|separate questions|next question)"
    r"|(?:minimum|optimum|sharpness|optimality|hardness|growth rate|tight bound|closing the remaining)"
    r"[^.]{0,100}(?:open|unknown|not established))\b", re.I,
)


def reviewed():
    section = ""
    for n, line in enumerate(INDEX.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("## "):
            section = line[3:]
        if not line.startswith("|") or line.startswith(("| Question |", "| ---")):
            continue
        cells = [s.strip() for s in line.split("|")[1:-1]]
        if (len(cells) != 3 or not all(cells) or not section or not line.endswith("|")
                or not LINK.search(cells[0])):
            raise ValueError(f"Malformed question at {INDEX.name}:{n}")
        yield n, section, cells


def search_hits(terms, scan, detail):
    def matches(s):
        return all(term in s.casefold() for term in terms)

    if scan:
        for path in sorted(NOTES.rglob("*.md")):
            if path == INDEX:
                continue
            lines = path.read_text(encoding="utf-8").splitlines()
            for n, line in enumerate(lines, 1):
                hit = MARKER.search(line)
                if hit and matches(path.name + " " + line):
                    # Include nearby words on wrapped lines, preserving the marker's line number.
                    if detail:
                        excerpt = line
                    else:
                        left = (lines[n-2] + " " if n > 1 else "") + line[:hit.start()]
                        right = line[hit.end():] + (" " + lines[n] if n < len(lines) else "")
                        excerpt = left[-65:] + hit.group() + right[:90]
                    yield f"{path.relative_to(NOTES).as_posix()}:{n}  {excerpt}"
    else:
        for n, section, cells in reviewed():
            if matches(" ".join([section, *cells])):
                row = "  ".join(cells) if detail else cells[0]
                yield f"{INDEX.name}:{n}  {section}  {row}"


def verify():
    seen, sources = set(), set()
    for n, _, cells in reviewed():
        if cells[0] in seen:
            raise ValueError(f"Duplicate question at {INDEX.name}:{n}")
        seen.add(cells[0])
    # Resolved cases in the closing section should retain working citations too.
    for n, line in enumerate(INDEX.read_text(encoding="utf-8").splitlines(), 1):
        for _, ref in LINK.findall(line):
            if not (NOTES / ref).is_file():
                raise ValueError(f"Missing {ref} at {INDEX.name}:{n}")
            if ref.endswith(".md"):
                sources.add((NOTES / ref).resolve())
    if not seen:
        raise ValueError("Empty question index")
    print(f"{len(seen)} questions, {len(sources)} linked notes. Structure and local files checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="All terms must match in one entry or scanned line.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Validate table rows and local note links.")
    mode.add_argument("--scan", action="store_true", help="Unreviewed phrase matches, including stale or false leads.")
    parser.add_argument("--detail", action="store_true", help="Include bounds and next tests, or full scanned lines.")
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    if args.check:
        verify()
        return
    hits = list(search_hits([t.casefold() for t in args.terms], args.scan, args.detail))
    label = "indexed question" if len(hits) == 1 else "indexed questions"
    if args.scan:
        label = "unreviewed phrase match" if len(hits) == 1 else "unreviewed phrase matches"
        label += " (requires review)"
    print(f"{len(hits)} {label}")
    for line in hits[:max(0, args.limit)]:
        print(line)


if __name__ == "__main__":
    if sys.stdout.encoding and sys.stdout.encoding.lower() != "utf-8":
        sys.stdout.reconfigure(errors="backslashreplace")
    main()
