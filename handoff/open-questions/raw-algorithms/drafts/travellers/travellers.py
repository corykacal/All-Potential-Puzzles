"""One traveller among devices that change when it passes. Checks for travellers.md.

A device is a list of trips (s, x, y, t): in state s the traveller may enter at port x,
leave at port y and leave the device in state t. A network joins ports at places.
"""
from collections import deque
from itertools import combinations, permutations, product
import random


# ---------------------------------------------------------------- networks of any devices

class Network:
    def __init__(self, doors):
        self.doors = list(doors)            # outside places
        self.trips, self.start, self.at = [], [], {}

    def add(self, device, ports, start=0):
        """Mount a device. ports maps each port of the device to a place."""
        i = len(self.start)
        self.start.append(start)
        self.trips.append(device)
        for s, x, y, t in device:
            self.at.setdefault(ports[x], []).append((i, s, ports[y], t))
        return i

    def steps(self, place, f):
        for i, s, q, t in self.at.get(place, ()):
            if f[i] == s:
                yield q, f[:i] + (t,) + f[i+1:]

    def walk(self, place, f):
        """Distances to every (place, state) the traveller can reach from here."""
        dist = {(place, f): 0}
        todo = deque(dist)
        while todo:
            now = todo.popleft()
            for new in self.steps(*now):
                if new not in dist:
                    dist[new] = dist[now] + 1
                    todo.append(new)
        return dist


def single(device, ports, start=0):
    net = Network(ports)
    net.add(device, {p: p for p in ports}, start)
    return net


def same_trips(a, b):
    """Do two networks with the same outside places allow the same sequences of trips?"""
    first = (frozenset([tuple(a.start)]), frozenset([tuple(b.start)]))
    seen, todo, memo = {first}, [first], {}

    def after(net, f, x):
        key = id(net), f, x
        if key not in memo:
            out = {}
            for place, g in net.walk(x, f):
                if place in net.doors:
                    out.setdefault(place, set()).add(g)
            memo[key] = out
        return memo[key]

    while todo:
        fa, fb = todo.pop()
        for x in a.doors:
            for y in a.doors:
                na = frozenset(g for f in fa for g in after(a, f, x).get(y, ()))
                nb = frozenset(g for f in fb for g in after(b, f, x).get(y, ()))
                if bool(na) != bool(nb):
                    return False
                if na and (na, nb) not in seen:
                    seen.add((na, nb))
                    todo.append((na, nb))
    return True


def traps(net):
    """Number of reachable inside situations from which no outside place can be reached."""
    nodes, back = set(), {}
    todo = [(d, tuple(net.start)) for d in net.doors]
    nodes.update(todo)
    while todo:
        now = todo.pop()
        new = list(net.steps(*now))
        if now[0] in net.doors:             # the traveller may walk round outside
            new += [(d, now[1]) for d in net.doors]
        for q in new:
            back.setdefault(q, []).append(now)
            if q not in nodes:
                nodes.add(q)
                todo.append(q)
    good = {q for q in nodes if q[0] in net.doors}
    todo = list(good)
    while todo:
        for p in back.get(todo.pop(), ()):
            if p not in good:
                good.add(p)
                todo.append(p)
    return len(nodes) - len(good)


# ---------------------------------------------------------------- counting turnstiles

def turnstile(p, q):
    """Port 0 to port 1 at most p net times, back at most q net times. State q is the start."""
    return [(s, 0, 1, s+1) for s in range(p+q)] + [(s+1, 1, 0, s) for s in range(p+q)]


def turnstile_network(edges, doors=(0, 1)):
    net = Network(doors)
    for u, v, p, q in edges:
        net.add(turnstile(p, q), (u, v), q)
    return net


def least_cuts(edges, places):
    """Least cut out of place 0 and least cut into it, over all sets with 0 and without 1."""
    cuts = []
    for mask in range(1 << places):
        if mask & 1 and not mask & 2:
            out = into = 0
            for u, v, p, q in edges:
                a, b = mask >> u & 1, mask >> v & 1
                out += p if a > b else q if b > a else 0
                into += q if a > b else p if b > a else 0
            cuts.append((out, into))
    return min(c[0] for c in cuts), min(c[1] for c in cuts)


def sums(box, exact, cap):
    """Largest second count, cut off at cap, of a sum of types whose first count is exact."""
    turned = {(p, q) for p, q in box} | {(q, p) for p, q in box}
    best = [-1] * (exact+1)
    best[0] = 0
    changed = True
    while changed:
        changed = False
        for x in range(exact+1):
            if best[x] >= 0:
                for p, q in turned:
                    if x+p <= exact and min(cap, best[x]+q) > best[x+p]:
                        best[x+p] = min(cap, best[x]+q)
                        changed = True
    return best[exact]


def builds(box, p, q):
    """builds_iff of Travellers.lean: is (p, q) a minimum of two sums of types of the box?"""
    return sums(box, p, q) >= q and sums(box, q, p) >= p


# ---------------------------------------------------------------- one device for all devices

# Self-closing door. Ports 0 to 1 open it. Ports 2 to 3 need it open and close it.
SELF_CLOSING = [(0, 0, 1, 1), (1, 0, 1, 1), (1, 2, 3, 0)]
# Door with two treadles. Ports 0 to 1 open it, 2 to 3 close it, 4 and 5 are its two-way lane.
TREADLE = [(0, 0, 1, 1), (1, 0, 1, 1), (0, 2, 3, 0), (1, 2, 3, 0), (1, 4, 5, 1), (1, 5, 4, 1)]


def from_self_closing(device, ports, start=0):
    """Theorem 2.4 and Lemma 2.3 of arXiv 2006.01256, one door per state and two per trip."""
    net = Network(ports)
    states = {s for s, *_ in device} | {t for *_, t in device} | {start}
    for s in states:
        net.add(SELF_CLOSING, {0: ("o", s), 1: ("O", s), 2: ("c", s), 3: ("C", s)}, int(s == start))
    for n, (s, x, y, t) in enumerate(device):
        net.add(SELF_CLOSING, {0: x, 1: ("c", s), 2: ("C", s), 3: ("mid", n)})
        net.add(SELF_CLOSING, {0: ("mid", n), 1: ("o", t), 2: ("O", t), 3: y})
    return net


def from_treadles(device, ports, start=0):
    """No trap anywhere. One door for each used pair (state, entrance) and two for each trip."""
    net = Network(ports)
    uses = {}
    for s, x, y, t in device:
        uses.setdefault(s, [])
        if x not in uses[s]:
            uses[s].append(x)
    for s in {start} | {t for *_, t in device}:
        uses.setdefault(s, [])
    for s, xs in uses.items():
        for i, x in enumerate(xs):          # the lane tests the state, the treadles form two chains
            net.add(TREADLE, {4: x, 5: ("in", s, x), 2: ("close", s, i), 3: ("close", s, i+1),
                              0: ("open", s, i), 1: ("open", s, i+1)}, int(s == start))
    for n, (s, x, y, t) in enumerate(device):
        net.add(TREADLE, {0: ("in", s, x), 1: ("close", s, 0), 4: ("close", s, len(uses[s])),
                          5: ("a", n), 2: ("a", n), 3: ("b", n)})
        net.add(TREADLE, {0: ("b", n), 1: ("open", t, 0), 4: ("open", t, len(uses[t])),
                          5: ("c", n), 2: ("c", n), 3: y})
    return net


def trip_lengths(net, device, ports):
    """From every outside state of the network: the passes of the trips that change something."""
    seen, todo, lengths = {tuple(net.start)}, [tuple(net.start)], set()
    while todo:
        f = todo.pop()
        for x in net.doors:
            for (place, g), n in net.walk(x, f).items():
                if place in net.doors and g not in seen:
                    seen.add(g)
                    todo.append(g)
                    lengths.add(n)
    return lengths


# ---------------------------------------------------------------- tunnels that affect each other

def tunnel_device(maps):
    """maps[i] is a partial injection of states for tunnel i from port 2i to port 2i+1."""
    return ([(s, 2*i, 2*i+1, t) for i, m in enumerate(maps) for s, t in m.items()] +
            [(t, 2*i+1, 2*i, s) for i, m in enumerate(maps) for s, t in m.items()])


def interacting(device):
    """Does using one tunnel ever change at once what another tunnel allows?"""
    can = {(s, x) for s, x, _, _ in device}
    ports = {x for _, x, _, _ in device} | {y for _, _, y, _ in device}
    return any(((s, z) in can) != ((t, z) in can)
               for s, x, _, t in device for z in ports if z//2 != x//2)


def independent(device, start=0):
    """Is every tunnel, from the start, unaffected by all earlier uses of the other tunnels?"""
    go = {(s, x): t for s, x, _, t in device}
    ports = sorted({x for _, x, _, _ in device})
    tunnels = sorted({x//2 for x in ports})
    first = (start,) * (len(tunnels)+1)
    seen, todo = {first}, [first]
    while todo:
        now = todo.pop()
        for x in ports:
            i = 1 + tunnels.index(x//2)     # position 0 is the device, position i only tunnel i
            if ((now[0], x) in go) != ((now[i], x) in go):
                return False
            if (now[0], x) in go:
                new = list(now)
                new[0], new[i] = go[now[0], x], go[now[i], x]
                if tuple(new) not in seen:
                    seen.add(tuple(new))
                    todo.append(tuple(new))
    return True


def partial_injections(n):
    for r in range(n+1):
        for dom in combinations(range(n), r):
            for im in permutations(range(n), r):
                yield dict(zip(dom, im))


def delayed(n):
    """First reversible two-tunnel device on n states whose tunnels affect each other only later."""
    maps = list(partial_injections(n))
    for a in maps:
        for b in maps:
            d = tunnel_device([a, b])
            if not interacting(d) and not independent(d):
                return a, b
    return None


def remote_control(net, places):
    """Count changes of 'd can be reached from c' by walks from a, and those where a could not
    have reached d itself."""
    f = tuple(net.start)
    here = {x: {y for y, _ in net.walk(x, f)} for x in places}
    changes = remote = 0
    for a in places:
        for _, g in list(net.walk(a, f))[:30]:
            for c in places:
                there = {y for y, _ in net.walk(c, g)}
                for d in places:
                    if (d in here[c]) != (d in there):
                        changes += 1
                        remote += d not in here[a]
    return changes, remote


# ---------------------------------------------------------------- switches played by a traveller

def switch_maze(n, legal):
    """A hall with one loop for each switch. A loop tests all other switches, sets its own switch
    and tests the others again. legal is a set of tuples of n bits. Returns the maze, its start
    is the first legal setting."""
    start = min(legal)
    net = Network(["hall"])
    lanes = [[] for _ in range(n)]
    ports = [{} for _ in range(n)]

    def lane(j, x, y, rule):                # rule: partial injection on the state of switch j
        k = len(ports[j])
        ports[j][k], ports[j][k+1] = x, y
        lanes[j].extend([(s, k, k+1, t) for s, t in rule.items()] +
                        [(t, k+1, k, s) for s, t in rule.items()])

    for i in range(n):
        others = [j for j in range(n) if j != i]
        free = {x for x in product((0, 1), repeat=n-1)
                if x[:i]+(0,)+x[i:] in legal and x[:i]+(1,)+x[i:] in legal}
        for side in (0, 1):                 # a tree of tests with one leaf for each good setting
            for d, j in enumerate(others):
                for pre in sorted({x[:d+1] for x in free}):
                    a = "hall" if d == 0 else (i, side, pre[:-1])
                    b = (i, side) if d == n-2 else (i, side, pre)
                    lane(j, a, b, {pre[-1]: pre[-1]})
        if free:
            lane(i, (i, 0), (i, 1), {0: 1})
    for j in range(n):
        net.add(lanes[j], ports[j], start[j])
    return net


def move_graph(n, legal):
    start = min(legal)
    seen, todo, edges = {start}, [start], 0
    while todo:
        x = todo.pop()
        for i in range(n):
            y = x[:i] + (1-x[i],) + x[i+1:]
            if y in legal:
                edges += 1
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    return seen, edges//2


def check_switch_maze(n, legal):
    """The settings seen from the hall, the number of independent loops, and the length of a loop."""
    net = switch_maze(n, legal)
    f = tuple(net.start)
    dist = net.walk("hall", f)
    edges = sum(1 for p in dist for _ in net.steps(*p))//2
    settings, moves = move_graph(n, legal)
    hall = {g: d for (p, g), d in dist.items() if p == "hall"}
    flips = {f: 0}
    todo = deque([f])
    while todo:
        x = todo.popleft()
        for i in range(n):
            y = x[:i] + (1-x[i],) + x[i+1:]
            if y in legal and y not in flips:
                flips[y] = flips[x] + 1
                todo.append(y)
    return (set(hall) == settings and edges-len(dist) == moves-len(settings) and
            all(hall[x] == (2*n-1)*flips[x] for x in hall))


# ---------------------------------------------------------------- report

def random_device(rng, states, ports, trips):
    out = set()
    while len(out) < trips:
        x, y = rng.sample(range(ports), 2)
        out.add((rng.randrange(states), x, y, rng.randrange(states)))
    return sorted(out)


def check_cut_rule(rng, tries):
    done = 0
    while done < tries:
        places = rng.choice([2, 3, 4])
        edges = [(*rng.sample(range(places), 2), rng.randint(0, 2), rng.randint(0, 2))
                 for _ in range(rng.randint(1, 4))]
        size = 1
        for *_, p, q in edges:
            size *= p+q+1
        if size > 130:
            continue
        p, q = least_cuts(edges, places)
        if not same_trips(turnstile_network(edges), single(turnstile(p, q), (0, 1), q)):
            return False
        done += 1
    return True


def check_box_rule(box, copies, places=4):
    """All networks of at most this many copies: every least cut obeys builds, and every pair
    that builds promises within reach of so few copies is found."""
    found = set()
    kinds = sorted({(p, q) for p, q in box} | {(q, p) for p, q in box})
    links = [(u, v, p, q) for u, v in combinations(range(places), 2) for p, q in kinds]

    def grow(first, edges):
        found.add(least_cuts(edges, places))
        if len(edges) < copies:
            for i in range(first, len(links)):
                grow(i, edges+[links[i]])
    grow(0, [])
    bad = [x for x in found if not builds(box, *x)]
    top = max(max(x) for x in found)
    return not bad, found, {(p, q) for p in range(top+1) for q in range(top+1) if builds(box, p, q)}


def main():
    rng = random.Random(7)
    print("cut rule on 300 random networks:", check_cut_rule(rng, 300))
    for box in ([(1, 0)], [(2, 0)], [(2, 1)], [(3, 1)], [(2, 0), (3, 0)], [(2, 4)]):
        ok, found, allowed = check_box_rule(box, 4)
        print("box", box, "obeys the rule:", ok, "pairs found", len(found), "of", len(allowed))
    squares = [(i, i*i) for i in range(1, 9)]
    print("squares independent up to 8:", all(
        not builds([y for y in squares if y != x], *x) for x in squares))
    worst, trapped = 0, 0
    for _ in range(60):
        states, ports = rng.randint(1, 3), rng.randint(2, 3)
        device = random_device(rng, states, ports, rng.randint(1, min(4, states*states*ports)))
        plain = single(device, range(ports))
        one = from_self_closing(device, range(ports))
        two = from_treadles(device, range(ports))
        assert same_trips(plain, one) and same_trips(plain, two)
        assert traps(two) == 0
        trapped += traps(one) > 0
        worst = max([worst, *trip_lengths(two, device, ports)])
    print("60 random devices rebuilt from each door. Traps in", trapped,
          "of the self-closing copies and in none of the others")
    for n in range(1, 5):
        print("delayed device on", n, "states:", delayed(n))
    changes = remote = 0
    for _ in range(150):
        places = range(rng.randint(3, 5))
        net = Network(places)
        for _ in range(rng.randint(2, 5)):
            net.add(random_device(rng, 3, 2, 4), rng.sample(places, 2))
        c, r = remote_control(net, places)
        changes, remote = changes+c, remote+r
    print("one-tunnel devices: changes", changes, "remote", remote)
    good = all(check_switch_maze(3, {x for i, x in enumerate(product((0, 1), repeat=3))
                                     if mask >> i & 1}) for mask in range(1, 256))
    print("all 255 rules on three switches played by a traveller:", good)


if __name__ == "__main__":
    main()
