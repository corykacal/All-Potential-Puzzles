# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys, time
sys.path.insert(0, ".")
from lab import ball_card as bc
from lab.test_ball_card import some_moves
for size in eval(sys.argv[1]):
    b = bc.Box(**size); m = some_moves(b)
    files = {k: bc.read_stl(bc.stl_bytes(T, k)) for k, T in bc.parts(b, m).items()}
    tray, lid, card = bc.assemble(b, files)
    t0 = time.time(); R = bc.Rooms(b, tray, lid, card); print(size, "table", R.table() == m, "%.1f s" % (time.time() - t0))
    t0 = time.time(); S = tray + lid + card
    room = {k: bc.room_to_spare(b, S, P) for k, P in bc.paths(b, m).items()}
    worst = sorted(room.items(), key=lambda kv: kv[1])[:4]; print("paths", len(room), "least room", [(k, round(v / 100, 3)) for k, v in worst], "%.1f s" % (time.time() - t0))
    t0 = time.time(); G = bc.Ground(b, tray, lid, card, R); print("nodes", len(G.z), "%.1f s" % (time.time() - t0))
    for tilt in (14, 15, 40):
        t0 = time.time(); stuck, drops, passed = G.steer(tilt)
        print("tilt", tilt, "stuck", sorted(stuck), "drops = table", drops == m, sorted(drops ^ m)[:6], "pass", sorted(passed), "%.1f s" % (time.time() - t0))
    C = G.crossings(); print("wrong crossings", sorted(((k, round(v, 1)) for k, v in C.items() if k not in m), key=lambda kv: kv[1])[:5], "down", max(v for k, v in C.items() if k in m), set(C) - m - {(j, i) for i, j in m})
