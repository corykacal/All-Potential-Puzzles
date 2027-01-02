"""List the papers cited in the notes and check their ids without the network.

Reads every Markdown and CSV file outside handoff/. Knows three kinds of id: arXiv numbers,
DOIs, and the article numbers in ScienceDirect links (pii).

index/citations.csv holds one row per id. Its last column says how the title
was compared with the paper. "no" means that nobody has done so.

    python -B lab/citations.py                 every citation with its place
    python -B lab/citations.py tethered 2607   those that match every word
    python -B lab/citations.py --check         bad, repeated or unlisted ids
"""
import argparse
import csv
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
TABLE = "index/citations.csv"
COLUMNS = ["id", "title", "first author", "year", "checked"]

ARXIV = r"\d{4}\.\d{4,5}(?!\d)|[a-z]+(?:-[a-z]+)?(?:\.[A-Z]{2})?/\d{7}(?!\d)"
LINK = re.compile(r"arxiv\.org/(?:abs|pdf|html|format)/([^\s)\]>|,;#?\"'`]+)", re.I)
NAMED = re.compile(rf"arxiv(?:\s+|:\s*)({ARXIV})", re.I)
BARE = re.compile(r"(?<![\w./-])\d{4}\.\d{5}(?!\d)")
DOI = re.compile(r"10\.\d{4,9}/[^\s|<>\"'`*,;\]}?#]+")
DOI_LINK = re.compile(r"doi\.org/([^\s|<>\"'`*,;\]}]+)")
LIPICS = re.compile(r"LIPIcs\.[A-Za-z]+\.\d{4}\.\d+")
PII = re.compile(r"/pii/(S?\d{7}[\dX]\d{7}[\dA-Z])(?!\w)", re.I)
TAIL = re.compile(r"/(?:full|pdf|html|abstract|epdf|meta)$|\.(?:pdf|html|full)$")


def trim(doi):
    """Drop the punctuation and page suffixes that follow a DOI in a link."""
    doi = unquote(doi)
    while True:
        short = TAIL.sub("", doi.rstrip(".:"))
        if short.endswith(")") and short.count(")") > short.count("("):
            short = short[:-1]
        if short == doi:
            return doi
        doi = short


def fault(number):
    """Why an arXiv number cannot be right, or an empty string."""
    new = re.fullmatch(r"(\d\d)(\d\d)\.(\d{4,5})", number)
    if new:
        year, month, serial = new.groups()
        if not 1 <= int(month) <= 12 or year + month < "0704":
            return "no such month"
        if len(serial) != (5 if int(year) >= 15 else 4):
            return "wrong number of digits"
        return ""
    old = re.fullmatch(r"[a-z]+(?:-[a-z]+)?(?:\.[A-Z]{2})?/\d\d(\d\d)\d{3}", number)
    if old:
        return "" if 1 <= int(old[1]) <= 12 else "no such month"
    return "not an arXiv number"


def find(line):
    """Return the ids on one line and the faults in them."""
    ids, faults = {}, []

    def arxiv(number):
        number = re.sub(r"(?:v\d+)?(?:\.pdf)?$", "", number.rstrip(".:/*"))
        number = re.sub(r"^([a-z-]+)\.[A-Z]{2}/", r"\1/", number)
        why = fault(number)
        if why:
            faults.append(f"arXiv {number}: {why}")
        else:
            ids["arXiv:" + number] = None

    rest = DOI.sub(" ", line)
    for pattern in (LINK, NAMED):
        for match in pattern.finditer(line):
            arxiv(match[1])
    if "arxiv" in line.lower():
        for match in BARE.finditer(rest):
            arxiv(match[0])
    for match in DOI.finditer(line):
        ids["doi:" + trim(match[0]).lower()] = None
    for match in DOI_LINK.finditer(line):
        if not DOI.match(unquote(match[1])):
            faults.append(f"doi.org/{match[1]}: not a DOI")
    for match in LIPICS.finditer(line):
        ids["doi:10.4230/" + match[0].lower()] = None
    for match in PII.finditer(line):
        ids["pii:" + match[1].upper()] = None
    return list(ids), list(dict.fromkeys(faults))


def files():
    out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.md", "*.csv"],
                         cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=True)
    return sorted(name for name in set(out.stdout.splitlines())
                  if name != TABLE and not name.startswith("handoff/") and (ROOT / name).is_file())


def scan():
    """Return {id: [place, ...]} and the faults with their places."""
    cited, faults = defaultdict(list), []
    for name in files():
        text = (ROOT / name).read_text(encoding="utf-8-sig")
        for n, line in enumerate(text.splitlines(), 1):
            ids, bad = find(line)
            for key in ids:
                cited[key].append(f"{name}:{n}")
            faults += [f"{name}:{n}: {why}" for why in bad]
    return cited, faults


def table():
    with (ROOT / TABLE).open(encoding="utf-8-sig", newline="") as handle:
        return list(csv.DictReader(handle))


def problems(rows, cited):
    """Compare the table with the ids found in the files."""
    issues = []
    counts = Counter(r["id"].lower() for r in rows)
    issues += [f"{TABLE}: {key} has {n} rows" for key, n in counts.items() if n > 1]
    for r in rows:
        if list(r) != COLUMNS or None in r.values() or not r["id"] or not r["checked"]:
            issues.append(f"{TABLE}: incomplete row {r.get('id')}")
        elif r["checked"] != "no" and not r["title"]:
            issues.append(f"{TABLE}: {r['id']} is checked but has no title")
    for key in sorted(cited):
        if key.lower() not in counts:
            issues.append(f"{cited[key][0]}: {key} is not in {TABLE}. "
                          "Open the paper, compare its title and add a row")
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("words", nargs="*", help="show citations that match every word")
    parser.add_argument("--check", action="store_true", help="report faults")
    args = parser.parse_args()
    cited, faults = scan()
    rows = table()
    if args.check:
        issues = faults + problems(rows, cited)
        for issue in issues:
            print(issue)
        unused = [r["id"] for r in rows if r["id"] not in cited]
        if unused:
            print("No longer cited:", ", ".join(unused))
        print(f"{len(cited)} papers cited in {sum(map(len, cited.values()))} places. "
              f"{sum(r['checked'] == 'no' for r in rows)} not yet compared with the paper. "
              f"{len(issues)} faults.")
        return bool(issues)
    known = {r["id"]: r for r in rows}
    for key in sorted(cited):
        r = known.get(key, {})
        head = " | ".join([key] + [r.get(c) or "-" for c in COLUMNS[1:]])
        line = head + "\n    " + " ".join(cited[key])
        if all(word.lower() in line.lower() for word in args.words):
            print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
