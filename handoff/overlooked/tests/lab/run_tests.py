"""Find and run every test in the repository.

python -B lab/run_tests.py                    everything, two files at a time
python -B lab/run_tests.py relay lab/engine   only files with one of these words in the path
python -B lab/run_tests.py --kind js          only JavaScript, or --kind python
python -B lab/run_tests.py --list             show the files and how each is started
python -B lab/run_tests.py --jobs 4 --limit 1800 --save out

A file fails when it stops with an error, runs no test or passes the time limit
in seconds. A file that needs a program or package this computer lacks is listed
as not run, with what it needs. The exit code is 1 after any failure.
--save keeps the full output of each file in a folder.
"""
import argparse
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAMES = {".py": re.compile(r"test(_.*)?\.py$|verify_.*\.py$"),
         ".js": re.compile(r"test(_.*)?\.js$|.*\.test\.js$")}
# Checkers with other names, and the folders they read. Each run gets copies of
# these folders, because verify.py writes its findings into them.
ALSO = {"lab/trapdoor-lantern/trapdoor/cad/verify.js": [], "verify.py": ["Relay", "Switchback"]}
# Copies that wait for filing. A word that names the folder still finds them.
HELD = "handoff/"
SKIP_FOLDERS = {"node_modules", "__pycache__"}
BROWSER = {"lab/trapdoor-lantern/lantern/play/test_page.js", "lab/trapdoor-lantern/trapdoor/play/test.js"}
# Module name and the package to install. Anything else that is missing is a failure.
PYTHON_PACKAGES = {"numpy": "numpy", "scipy": "scipy", "regina": "regina", "z3": "z3-solver", "cadquery": "cadquery",
                   "pysat": "python-sat", "trimesh": "trimesh", "shapely": "shapely", "manifold3d": "manifold3d"}
NODE_PACKAGES = {"manifold-3d", "three", "playwright"}
RUNNING = set()


def find(words=(), kind=None, root=ROOT):
    """Paths of the test files below root, with forward slashes, in order."""
    found = []
    for folder, inside, files in os.walk(root):
        inside[:] = [d for d in inside if not d.startswith(".") and d not in SKIP_FOLDERS]
        for name in files:
            path = (Path(folder) / name).relative_to(root).as_posix()
            pattern = NAMES.get(Path(name).suffix)
            if path in ALSO or pattern and pattern.match(name):
                found.append(path)
    words = [w.replace("\\", "/").removeprefix("./") for w in words]
    if not any(w.startswith("handoff") for w in words):
        found = [f for f in found if not f.startswith(HELD)]
    if kind:
        found = [f for f in found if f.endswith(".py" if kind == "python" else ".js")]
    return sorted(f for f in found if not words or any(w in f for w in words))


def command(path, root=ROOT):
    """The command for one file, and the folder it runs in."""
    if path.endswith(".js"):
        return ["node", str(root / path)], root
    text = (root / path).read_text(encoding="utf-8")
    if "TestCase" in text and "__main__" not in text:
        # Started directly, such a file would define its tests, run none and pass.
        return [sys.executable, "-B", "-m", "unittest", Path(path).stem], (root / path).parent
    return [sys.executable, "-B", str(root / path)], root


def missing(path, output=""):
    """What this computer lacks for the file, or an empty string."""
    if path.endswith(".js") and not shutil.which("node"):
        return "Node"
    if path in BROWSER and not shutil.which("google-chrome"):
        return "google-chrome"
    lines = output.strip().splitlines()
    if path.endswith(".py"):
        # Only when the import ended the whole file. A test that failed inside a run stays a failure.
        hit = re.match(r"ModuleNotFoundError: No module named '(\w+)", lines[-1] if lines else "")
        if hit and hit[1] in PYTHON_PACKAGES:
            return f"Python package {PYTHON_PACKAGES[hit[1]]}"
        return ""
    hit = re.search(r"^Error(?: \[ERR_MODULE_NOT_FOUND\])?: Cannot find (?:module|package) '([^']+)'", output, re.M)
    name = Path(hit[1]).name if hit else ""
    return f"Node package {name}" if name in NODE_PACKAGES else ""


def stop(process):
    """Stop a test together with everything it started."""
    if os.name == "nt":
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(process.pid)], capture_output=True)
    else:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    process.wait()


def run(path, limit, root=ROOT):
    """Run one file. Returns path, status, seconds, reason and output."""
    lack = missing(path)
    if lack:
        return path, "not run", 0.0, "needs " + lack, ""
    line, folder = command(path, root)
    start = time.monotonic()
    late = False
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as scratch, tempfile.TemporaryFile() as log:
        for name in ALSO.get(path, []):
            line.append(str(shutil.copytree(root / name, Path(scratch) / name)))
        # SHOTS is where the browser tests put their pictures.
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONIOENCODING="utf-8", SHOTS=str(Path(scratch) / "shots"))
        process = subprocess.Popen(line, cwd=folder, env=env, stdin=subprocess.DEVNULL, stdout=log,
                                   stderr=subprocess.STDOUT, start_new_session=os.name != "nt")
        RUNNING.add(process)
        try:
            process.wait(limit)
        except subprocess.TimeoutExpired:
            late = True
        finally:
            stop(process)
            RUNNING.discard(process)
        log.seek(0)
        output = log.read().decode("utf-8", "replace")
    seconds = time.monotonic() - start
    if late:
        return path, "FAIL", seconds, f"passed the limit of {limit:g} s", output
    lack = process.returncode and missing(path, output)
    if lack:
        return path, "not run", seconds, "needs " + lack, output
    if re.search(r"^Ran 0 tests", output, re.M):
        return path, "FAIL", seconds, "ran no test", output
    if process.returncode:
        return path, "FAIL", seconds, f"exit code {process.returncode}", output
    part = re.search(r"^OK \(.*skipped=(\d+)", output, re.M) or re.search(r"^(?:#|ℹ) skipped ([1-9]\d*)", output, re.M)
    return path, "pass", seconds, f"left out {part[1]} of its own tests" if part else "", output


def gist(output, lines=12):
    """The lines that say what failed. Node prints its counts last, so its failures need a search."""
    text = output.strip().splitlines()
    named = []
    for i, line in enumerate(text):
        if re.match(r"\s*(not ok|FAIL|error:|\w*Error\b|✖)", line):
            named += text[i:i + 4] if line.endswith("|-") else [line]
    return named[:lines] if len(named) > 1 else [*named, *text[-lines:]]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("words", nargs="*", help="run files whose path holds one of these")
    parser.add_argument("--kind", choices=["python", "js"])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--limit", type=float, default=900, metavar="SECONDS", help="for each file (900)")
    parser.add_argument("--save", type=Path, metavar="FOLDER")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args(argv)
    paths = find(args.words, args.kind)
    if not paths:
        parser.error("no test file matches")
    if args.list:
        for path in paths:
            line, folder = command(path)
            program = "node" if path.endswith(".js") else "python -B"
            print(f"{program} -m unittest {Path(path).stem}   in {Path(path).parent.as_posix()}/"
                  if "unittest" in line else " ".join([program, path, *ALSO.get(path, [])]))
        return 0
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
    results = []
    with ThreadPoolExecutor(max(1, args.jobs)) as pool:
        try:
            for job in as_completed([pool.submit(run, path, args.limit) for path in paths]):
                path, status, seconds, reason, output = result = job.result()
                results.append(result)
                print(f"{status:<8}{seconds:7.1f} s  {path}" + (f"  ({reason})" if reason else ""), flush=True)
                if args.save:
                    (args.save / (path.replace("/", "__") + ".txt")).write_text(output, encoding="utf-8")
        except KeyboardInterrupt:
            pool.shutdown(wait=False, cancel_futures=True)
            for process in list(RUNNING):
                stop(process)
            raise
    results.sort()
    failed = [r for r in results if r[1] == "FAIL"]
    absent = [r for r in results if r[1] == "not run"]
    for path, _, _, reason, output in failed:
        print(f"\n== {path}: {reason}")
        print("\n".join("   " + line[:200] for line in gist(output)))
    if absent:
        print("\nNot run:")
        for path, _, _, reason, _ in absent:
            print(f"   {path}: {reason}")
    print(f"\n{len(results) - len(failed) - len(absent)} passed, {len(failed)} failed, {len(absent)} not run.")
    return 1 if failed else 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
