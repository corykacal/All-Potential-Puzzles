"""Small machines with few hidden parts behind plain switches, and an exactness test.

The rule is "at least one of k switches is on". Every switch has two positions. A hidden part
runs on a straight track ('bar') or around a circle ('dial'). A place of a hidden part may
demand that some switches are on, which means that these switches block it while they are off.
Hidden parts object only in pairs, at the listed places (part, place, part, place).

For a set Y of switches let M_Y be the legal hidden poses whose demands lie in Y. The machine is
exact when M_empty is empty and M_Y is nonempty and connected for every nonempty Y. The reason is
in research/bars/keep_one_in.md. The test below lists all poses and uses nothing else.

    python -B lab/hidden_parts_small.py
"""
from itertools import product


def own(k, extra, hits):
    """k own bars with places 0, 1 and one that demands the bar's switch, then free bars of given lengths."""
    return k, [("bar", ((), (), (i,))) for i in range(k)] + [("bar", ((),) * n) for n in extra], hits


DIALS = {
    4: (4, [("dial", ((0,), (1,), ())), ("dial", ((2,), (3,), ()))], [(0, 2, 1, 2)]),
    5: (5, [("dial", ((), (2,), ())), ("dial", ((), (1,), (0,))), ("dial", ((4,), (), (3,)))],
        [(0, 0, 2, 1), (0, 2, 1, 0)]),
    6: (6, [("dial", ((1,), (), ())), ("dial", ((0,), (), (4,))), ("dial", ((), (3,), ())),
            ("dial", ((), (5,), (2,)))], [(0, 1, 3, 0), (0, 2, 2, 0), (1, 1, 2, 2)]),
    7: (7, [("dial", ((0,), (1,), (), (), ())), ("dial", ((2,), (3,), (), (), ())),
            ("dial", ((4,), (5,), (), (), ())), ("dial", ((6,), (), (), ()))],
        [(0, 0, 3, 1), (0, 2, 1, 2), (0, 2, 1, 3), (0, 2, 2, 2), (0, 2, 3, 2), (0, 3, 1, 2), (0, 3, 1, 3),
         (0, 3, 2, 4), (0, 4, 2, 4), (0, 4, 3, 3), (1, 0, 3, 1), (1, 2, 2, 4), (1, 2, 3, 2), (1, 3, 2, 2),
         (1, 4, 2, 2), (1, 4, 3, 3), (2, 2, 3, 1), (2, 3, 3, 1), (2, 3, 3, 2), (2, 4, 3, 1)]),
}
MIXED = (7, [("dial", ((0,), (1,), (), (), ())), ("dial", ((2,), (3,), (), (), ())),
             ("bar", ((4,), (), (), (), (), (5,))), ("dial", ((4,), (), (), (), (6,)))],
         [(0, 0, 2, 0), (0, 1, 2, 0), (0, 2, 2, 0), (0, 2, 2, 2), (0, 2, 3, 2), (0, 2, 3, 3), (0, 3, 1, 4),
          (0, 3, 2, 0), (0, 3, 2, 2), (0, 3, 2, 4), (0, 4, 1, 2), (0, 4, 1, 4), (0, 4, 2, 0), (0, 4, 3, 2),
          (1, 0, 2, 0), (1, 1, 2, 0), (1, 2, 2, 0), (1, 2, 2, 1), (1, 2, 2, 2), (1, 2, 2, 3), (1, 3, 2, 0),
          (1, 3, 2, 1), (1, 3, 2, 2), (1, 3, 3, 3), (1, 4, 2, 0), (1, 4, 2, 1), (2, 0, 3, 0), (2, 0, 3, 1),
          (2, 0, 3, 2), (2, 0, 3, 3), (2, 0, 3, 4), (2, 3, 3, 1), (2, 3, 3, 2), (2, 4, 3, 1)])
THREE_PLACES = {
    6: own(6, [3], [(0, 1, 1, 1), (0, 0, 2, 0), (0, 0, 5, 0), (1, 0, 4, 0), (1, 0, 5, 0), (2, 0, 3, 0),
                    (2, 1, 6, 1), (3, 1, 4, 1), (3, 0, 6, 0), (4, 0, 6, 0), (5, 0, 6, 0), (5, 1, 6, 2)]),
    7: own(7, [3, 3], [(0, 0, 1, 0), (0, 1, 2, 1), (0, 0, 8, 2), (1, 1, 3, 1), (1, 0, 7, 2), (2, 0, 6, 0),
                       (2, 0, 8, 2), (3, 0, 6, 0), (3, 0, 7, 2), (4, 1, 5, 1), (4, 0, 7, 1), (5, 0, 8, 1),
                       (6, 1, 7, 0), (6, 1, 8, 0)]),
    8: own(8, [3, 3], [(0, 0, 2, 0), (0, 0, 7, 0), (0, 1, 9, 2), (1, 0, 3, 0), (1, 0, 7, 0), (1, 1, 8, 2),
                       (2, 1, 5, 1), (2, 0, 8, 0), (3, 1, 4, 1), (3, 0, 9, 0), (4, 0, 6, 0), (4, 0, 9, 0),
                       (5, 0, 6, 0), (5, 0, 8, 0), (6, 1, 7, 1), (8, 1, 9, 1)]),
}
FOUR_PLACES = own(8, [4], [(0, 1, 2, 1), (0, 0, 7, 0), (0, 0, 8, 0), (1, 1, 3, 1), (1, 0, 7, 0), (1, 0, 8, 3),
                           (2, 0, 4, 0), (2, 0, 8, 0), (3, 0, 5, 0), (3, 0, 8, 3), (4, 0, 6, 0), (4, 0, 8, 3),
                           (4, 1, 8, 1), (5, 0, 6, 0), (5, 0, 8, 0), (5, 1, 8, 2), (6, 1, 7, 1)])


def faults(machine):
    """Empty list when the machine is exact for 'at least one of k switches is on'."""
    k, parts, hits = machine
    hits = set(hits) | {(b, q, a, p) for a, p, b, q in hits}
    masks = [[sum(1 << s for s in place) for place in places] for _, places in parts]
    stack, legal = [((), 0)], {}
    for a in range(len(parts)):
        stack = [(pose + (p,), need | masks[a][p]) for pose, need in stack for p in range(len(masks[a]))
                 if not any((b, q, a, p) in hits for b, q in enumerate(pose))]
    legal = dict(stack)
    bad = ["all switches off is possible"] if 0 in legal.values() else []

    def near(pose):
        for a, (kind, places) in enumerate(parts):
            n = len(places)
            for p in (pose[a] - 1, pose[a] + 1):
                if kind == "dial":
                    p %= n
                if 0 <= p < n:
                    yield pose[:a] + (p,) + pose[a + 1:]

    links = {pose: [q for q in near(pose) if q in legal] for pose in legal}
    for on in range(1, 1 << k):
        inside = {pose for pose, need in legal.items() if not need & ~on}
        if not inside:
            bad.append(f"no pose for {on:0{k}b}")
            continue
        seen = {next(iter(inside))}
        todo = list(seen)
        while todo:
            for q in links[todo.pop()]:
                if q in inside and q not in seen:
                    seen.add(q)
                    todo.append(q)
        if len(seen) < len(inside):
            bad.append(f"poses for {on:0{k}b} are not connected")
    return bad


if __name__ == "__main__":
    todo = [(f"{len(m[1])} dials for {k} switches", m) for k, m in DIALS.items()]
    todo += [("3 dials and 1 straight bar for 7 switches", MIXED)]
    todo += [(f"{len(m[1])} bars of three places for {k} switches", m) for k, m in THREE_PLACES.items()]
    todo += [("8 bars of three places and 1 of four for 8 switches", FOUR_PLACES)]
    for name, m in todo:
        bad = faults(m)
        print(name, "exact" if not bad else bad[:3], flush=True)
        # The test must notice damage: some contact has to matter.
        assert not bad and any(faults((m[0], m[1], m[2][:i] + m[2][i + 1:])) for i in range(len(m[2]))), name
