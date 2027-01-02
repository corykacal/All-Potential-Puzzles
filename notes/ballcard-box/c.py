# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time
sys.path.insert(0, ".")
from lab import ball_card as bc
from lab.test_ball_card import some_moves
def run(shift=0, **size):
    t0 = time.time(); b = bc.Box(**size); m = some_moves(b)
    if size.get("hole"): pass
    files = {k: bc.read_stl(bc.stl_bytes(T, k)) for k, T in bc.parts(b, m).items()}
    vol = {k: round(bc.closed_volume(T) / 1000, 1) for k, T in files.items()}
    t1 = time.time(); tray, lid, card = bc.assemble(b, files, shift); t2 = time.time()
    f = bc.fit(b, tray, lid, card); t3 = time.time()
    R = bc.Rooms(b, tray, lid, card); t4 = time.time()
    try: got = R.table(); res = "table equal %s" % (got == m); extra = sorted(got ^ m, key=str)[:8]
    except ValueError as e: res, extra = str(e), R.lanes()
    print(size, shift, vol, "pieces", len(tray), len(lid), len(card), "fit", f, res, extra, "times %.1f %.1f %.1f %.1f" % (t1-t0, t2-t1, t3-t2, t4-t3), len(R.free))
for a in eval(sys.argv[1]): run(**a)
