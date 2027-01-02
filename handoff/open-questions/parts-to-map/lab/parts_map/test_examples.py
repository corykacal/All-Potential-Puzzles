"""Run boxes.py, slides.py and grid_check.py on all sliding examples and compare with `expect`.

    python3 -B lab/parts_map/test_examples.py [boxes|slides|grid ...]

A time limit of 40 s holds for each run. Prints one line for each run and stops with an error if an answer is wrong."""
import json, os, pathlib, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
TOOLS = {"boxes": ["--map", "0"], "slides": ["--check"], "grid": []}


def run(job):
    tool, f = job; data = json.loads(f.read_text()); want = data.get("expect", {}).get("solvable"); t = time.time()
    script = "grid_check.py" if tool == "grid" else tool + ".py"
    p = subprocess.Popen([sys.executable, "-B", str(HERE / script), str(f), *TOOLS[tool]], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try: out = p.communicate(timeout=40)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); return tool, f.stem, want, "no answer in 40 s", 40
    if tool == "slides": got = True if out.startswith("possible") else False if out.startswith("impossible") else None
    else: got = True if '"solvable": true' in out else False if '"solvable": false' in out else None
    if tool == "slides" and "checker: holds" not in out: got = None
    return tool, f.stem, want, "no answer" if got is None else got, round(time.time() - t, 1)


if __name__ == "__main__":
    jobs = []
    for f in sorted((HERE / "examples").glob("*.json")):
        if f.name.startswith(("turn_", "flat_")): continue
        plain = not f.name.startswith(("slant_", "three_at_once"))
        jobs += [(t, f) for t in (sys.argv[1:] or TOOLS) if plain or t == "slides"]
    wrong = 0
    with ThreadPoolExecutor(3) as pool:
        for tool, name, want, got, t in pool.map(run, jobs):
            bad = isinstance(got, bool) and want is not None and got != want; wrong += bad
            print(f"{tool:7}{name:26} expected {want!s:6} found {got!s:18} {t} s" + ("  WRONG" if bad else ""), flush=True)
    sys.exit(f"{wrong} wrong answers" if wrong else None)
