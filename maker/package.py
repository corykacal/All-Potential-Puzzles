"""Package the offline kit, without a build directory. Python 3.10+."""
import argparse
from base64 import b64encode
from io import BytesIO
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = ROOT / "downloads" / "Puzzle-Research-Kit.zip"


def read(path):
    return path.read_text(encoding="utf-8").replace("\r\n", "\n")


def embed(css):
    """Put the pictures and the two small fonts inside the page."""
    def data(match):
        path = (HERE / match[1]).resolve()
        kind = {".png": "image/png", ".woff2": "font/woff2"}[path.suffix]
        if path.parent not in (HERE, ROOT / "docs"):
            raise ValueError(f"Unexpected picture {match[1]}")
        return f'url("data:{kind};base64,{b64encode(path.read_bytes()).decode()}")'
    return re.sub(r'url\("(?!data:)([^"]+)"\)', data, css)


def page():
    source = read(HERE / "index.html")

    def inline(match):
        filename = match[1] or match[2]
        path = (HERE / filename).resolve()
        if path.parent not in (HERE, ROOT / "docs") or path.suffix not in (".css", ".js"):
            raise ValueError(f"Unexpected source {filename}")
        tag = "style" if path.suffix == ".css" else "script"
        code = embed(read(path)) if tag == "style" else read(path)
        if "</" + tag in code.lower():
            raise ValueError(f"Unsafe closing tag in {filename}")
        return f"<{tag}>\n{code}\n</{tag}>"

    result = re.sub(r'<script src="([^"]+)"></script>|<link rel="stylesheet" href="([^"]+)">',
                    inline, source)
    if re.search(r"<(?:script|link)\s+[^>]*(?:src|href)=", result, re.I):
        raise ValueError("An external dependency was left in the kit")
    return result


def package():
    out = BytesIO()
    with ZipFile(out, "w") as archive:
        for name, text in (("Puzzle Research Kit.html", page()), ("LICENSE.txt", read(ROOT / "LICENSE"))):
            entry = ZipInfo(name, date_time=(2026, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, text.encode("utf-8"), compress_type=ZIP_DEFLATED, compresslevel=9)
    return out.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify the distribution without writing files.")
    args = parser.parse_args()
    data = package()
    if args.check:
        # Compare the contents, allowing for zlib version differences.
        with ZipFile(OUTPUT) as actual, ZipFile(BytesIO(data)) as expected:
            if actual.namelist() != expected.namelist() or any(
                actual.read(key) != expected.read(key) for key in expected.namelist()
            ):
                raise SystemExit("Run python -B maker/package.py to refresh the kit.")
    elif not OUTPUT.exists() or OUTPUT.read_bytes() != data:
        OUTPUT.parent.mkdir(exist_ok=True)
        OUTPUT.write_bytes(data)
    print(f"{OUTPUT.name} checked ({len(data):,} bytes)")


if __name__ == "__main__":
    main()
