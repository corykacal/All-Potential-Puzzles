"""Driver for r10_faces.c: writes the formula to the binary's stdin, reads survivors of collapse,
and computes Betti numbers over GF(2) and Q of the surviving core.  Writes nothing to disk."""
import subprocess, os
from R10_r10_lib import betti

BIN = os.environ.get("R10_FACES_BIN", "/tmp/r10/r10_faces")


def c_complex(L, N, order, forced=None, logcap=26):
    forced = forced or {}
    lines = [f"{N} {len(L)} {len(forced)}", " ".join(map(str, order))]
    for cl in L:
        lines.append(" ".join([str(len(cl))] + [f"{v} {s}" for v, s in cl]))
    for v, t in forced.items():
        lines.append(f"{v} {t}")
    p = subprocess.run([BIN, str(logcap)], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    out = p.stdout.split("\n")
    head = out[0].split()
    ncells, nsurv = int(head[1]), int(head[3])
    surv = [tuple(int(t, 16) for t in ln.split()) for ln in out[1:] if ln.strip()]
    assert len(surv) == nsurv
    return ncells, surv


def c_betti(L, N, order, forced=None, logcap=26):
    """Betti numbers of the complex of legal faces with the forced coordinates held as given.
    Coordinates forced free (t = 2) are stripped, so the result is the point fibre over the
    interior of that face (a complex in the other coordinates)."""
    ncells, surv = c_complex(L, N, order, forced, logcap)
    strip = sum(1 << v for v, t in (forced or {}).items() if t == 2)
    surv = [(fm & ~strip, val) for fm, val in surv]
    b2, bq, ncore = betti(surv, True, N)
    return ncells, len(surv), b2, bq, ncore


def c_count(L, N, order, forced=None):
    """Number of legal faces per dimension (no storage); returns list of counts."""
    forced = forced or {}
    lines = [f"{N} {len(L)} {len(forced)}", " ".join(map(str, order))]
    for cl in L:
        lines.append(" ".join([str(len(cl))] + [f"{v} {s}" for v, s in cl]))
    for v, t in forced.items():
        lines.append(f"{v} {t}")
    p = subprocess.run([BIN, "10", "count"], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return [int(t) for t in p.stdout.split()[1:]]
