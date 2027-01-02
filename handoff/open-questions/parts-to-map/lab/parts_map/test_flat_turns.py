"""Flat turning puzzles with answers known on paper. python3 -B lab/parts_map/test_flat_turns.py

A rectangle turns round in a rectangular room when the smaller side of the room is at least its diagonal.
A rod of length l and width w passes the corner of two corridors of widths a and b when
a sin t + b cos t - l sin t cos t >= w for every t. For w = 0 this is l <= (a^(2/3) + b^(2/3))^(3/2)."""
import json, math, pathlib
from flat_turns import box, critical, room, solve


def rect_room(l, w, a, b):
    return dict(freedoms=[dict(name="x", kind="shift", range=[0, a]), dict(name="y", kind="shift", range=[0, b]),
                          dict(name="a", kind="turn", range=[0, 2 * math.pi], cyclic=True, cells=16)],
        parts=[dict(name="Room", flat=room(0, 0, a, b)), dict(name="Bar", at=["x", "y"], turn={"a": 1}, flat=[box(-l/2, -w/2, l/2, w/2)])],
        start=dict(x=a/2, y=b/2, a=0), goal={"in": {"a": [math.pi, math.pi]}})


def corner(l, w, a=30, b=40, L=150):
    walls = [box(-5, -5, L+5, 0), box(-5, 0, 0, L+5), box(a, b, L+5, L+5), box(0, L, a, L+5), box(L, 0, L+5, b)]
    return dict(name="flat_rod_corner", freedoms=[dict(name="x", kind="shift", range=[0, L]), dict(name="y", kind="shift", range=[0, L]),
                          dict(name="a", kind="turn", range=[0, 2 * math.pi], cyclic=True, cells=16)],
        parts=[dict(name="Walls", flat=walls), dict(name="Rod", at=["x", "y"], turn={"a": 1}, flat=[box(-l/2, -w/2, l/2, w/2)])],
        start=dict(x=a/2, y=L-l/2-1, a=math.pi/2), goal={"in": {"x": [L/2, L], "y": [0, b]}})


def longest(a, b, w):
    def least(c):
        f = lambda t: a*math.sin(t) + b*math.cos(t) - c*math.sin(t)*math.cos(t)
        k = min(range(4001), key=lambda i: f(i*math.pi/8000)); lo, hi = max(0, k-1)*math.pi/8000, min(4000, k+1)*math.pi/8000
        for _ in range(100):
            p, q = lo+(hi-lo)/3, hi-(hi-lo)/3
            if f(p) < f(q): hi = q
            else: lo = p
        return f(lo)
    lo, hi = max(a, b), 150
    for _ in range(60):
        c = (lo+hi)/2
        if least(c) >= w: lo = c
        else: hi = c
    return lo


if __name__ == "__main__":
    good, bad, _ = critical(lambda s: rect_room(10, 10, s, s), 14, 15, 1e-6, grows="good"); print("square", bad, math.sqrt(200), good)
    assert bad <= math.sqrt(200) <= good
    for a, b, w in ((30, 40, 8), (25, 25, 5)):
        good, bad, _ = critical(lambda s: corner(s, w, a, b), max(a, b)+1, 110, 1e-6); print("corner", a, b, w, good, longest(a, b, w), bad)
        assert good <= longest(a, b, w) <= bad
    p = pathlib.Path(__file__).resolve().parent / "examples/flat_rod_corner.json"; p.write_text(json.dumps(corner(82, 8)) + "\n")
    print("all as expected")
