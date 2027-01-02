"""Check or minimize passive binary markings on finite puzzle worlds.

Run python -B lab/sensors.py --help or see research/observation/sensor_lab.md.
"""

import argparse
import json
import sys
from collections import defaultdict
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def name(x):
    return isinstance(x, str) and bool(x)


def names(items):
    return isinstance(items, list) and all(map(name, items))


def backwards(seeds, reverse):
    reached = set(seeds)
    queue = list(reached)
    for state in queue:
        for src in reverse[state]:
            if src not in reached:
                reached.add(src)
                queue.append(src)
    return reached


class Lab:
    """Compile the world × mission graph once, including illegal plays."""

    def __init__(self, spec):
        require(isinstance(spec, dict) and set(spec) == {"start", "terminal", "edges", "mission"},
                "expected start, terminal, edges and mission")
        starts, terminals, edges = spec["start"], spec["terminal"], spec["edges"]
        require(names(starts) and starts and names(terminals), "bad start or terminal list")
        require(isinstance(edges, list), "edges must be a list")
        sites, events = set(), set()
        world = defaultdict(list)
        for i, row in enumerate(edges):
            require(isinstance(row, list) and len(row) == 5 and all(map(name, row[:4]))
                    and (row[4] is None or name(row[4])), f"bad edge {i}")
            src, coarse, event, dst, site = row
            require(src not in terminals, f"terminal {src} has an outgoing edge")
            world[src].append(i)
            events.add(event)
            if site is not None:
                sites.add(site)
        mission = spec["mission"]
        require(isinstance(mission, dict) and set(mission) == {"start", "accept", "delta"},
                "mission needs start, accept and delta")
        delta = mission["delta"]
        require(isinstance(delta, dict) and all(map(name, delta)) and name(mission["start"])
                and mission["start"] in delta and names(mission["accept"])
                and set(mission["accept"]) <= delta.keys(), "bad mission states")
        for state, row in delta.items():
            require(isinstance(row, dict) and events <= row.keys()
                    and all(name(dst) and dst in delta for dst in row.values()),
                    f"incomplete mission at {state}")
        self.sites = {site: 1 << i for i, site in enumerate(sorted(sites))}
        self.bits = [self.sites.get(edge[4], 0) for edge in edges]
        self.edges = edges
        starts = list(dict.fromkeys((s, mission["start"]) for s in starts))
        states = list(starts)
        seen = set(starts)
        graph, reverse = defaultdict(list), defaultdict(set)
        outcomes = (set(), set())
        for x in states:
            s, q = x
            if s in terminals:
                outcomes[q in mission["accept"]].add(x)
            for i in world[s]:
                _, coarse, event, dst, _ = edges[i]
                y = (dst, delta[q][event])
                graph[x].append((coarse, i, y))
                reverse[y].add(x)
                if y not in seen:
                    seen.add(y)
                    states.append(y)

        # Left copy must reach an accepting terminal, right a rejecting one.
        lose, win = [backwards(t, reverse) for t in outcomes]
        self.roots = [(x, y) for x in starts if x in win for y in starts if y in lose]
        self.won = outcomes[1]
        self.lost = outcomes[0]
        self.left = {x: [(c, i, y) for c, i, y in graph[x] if y in win] for x in win}
        self.right = defaultdict(list)
        for x in lose:
            for coarse, i, y in graph[x]:
                if y in lose:
                    self.right[x, coarse].append((i, y))

    def check(self, marked):
        """Breadth first twin search. Return a shortest conflict or exhaust all pairs."""
        require(names(marked) and set(marked) <= self.sites.keys(), "unknown or invalid site")
        mask = sum(self.sites[s] for s in set(marked))
        bits = [int(bool(bit & mask)) for bit in self.bits]
        todo = list(self.roots)
        previous = dict.fromkeys(todo)
        for x, y in todo:
            if x in self.won and y in self.lost:
                pair = x, y
                a, b = [], []
                while previous[pair] is not None:
                    pair, i, j = previous[pair]
                    a.append(i)
                    b.append(j)
                a.reverse()
                b.reverse()
                return {"start": [pair[0][0], pair[1][0]], "accept": a, "reject": b,
                        "record": [[self.edges[i][1], bits[i]] for i in a]}
            for coarse, i, u in self.left[x]:
                for j, v in self.right.get((y, coarse), ()):
                    child = u, v
                    if bits[i] == bits[j] and child not in previous:
                        previous[child] = ((x, y), i, j)
                        todo.append(child)
        return None

    def clause(self, witness):
        tests = {self.bits[i] ^ self.bits[j]
                 for i, j in zip(witness["accept"], witness["reject"])}
        return tuple(sorted(tests - {0}))

    def minimum(self, all_minima=False):
        """A shortest surviving collision gives a necessary disjunction of XORs."""
        constraints = []
        while True:
            mask = cheapest(constraints, (1 << len(self.sites)) - 1)
            if mask is None:
                result = {"minimum": None, "marked": None, "conflicts": len(constraints)}
                if all_minima:
                    result["optima"] = []
                return result
            marks = [s for s, bit in self.sites.items() if bit & mask]
            witness = self.check(marks)
            if witness is None:
                break
            constraints.append(self.clause(witness))
        result = {"minimum": len(marks), "marked": marks}
        if all_minima:
            result["optima"] = []
            for candidate in combinations(self.sites, len(marks)):
                mask = sum(self.sites[s] for s in candidate)
                if any(not any((pair & mask).bit_count() == 1 for pair in clause)
                       for clause in constraints):
                    continue
                witness = self.check(list(candidate))
                if witness is None:
                    result["optima"].append(list(candidate))
                else:
                    constraints.append(self.clause(witness))
        result["conflicts"] = len(constraints)
        return result


def cheapest(constraints, allowed):
    """Exact branch and bound for a conjunction of disjunctions of pairwise XORs."""
    best = None

    def visit(marked, free):
        nonlocal best
        bound = best.bit_count() if best is not None else allowed.bit_count() + 1
        used = marked.bit_count()
        if used >= bound:
            return
        choices = []
        for clause in constraints:
            remaining = 0
            for pair in clause:
                if (pair & marked).bit_count() == 1:
                    break
                remaining |= pair & free
            else:
                if not remaining:
                    return
                choices.append(remaining)
        if not choices:
            best = marked
            return
        # Each still-false clause needs another marked site. Disjoint sets add.
        choices.sort(key=int.bit_count)
        covered = 0
        for options in choices:
            if not covered & options:
                covered |= options
                used += 1
                if used >= bound:
                    return
        options = choices[0]
        while options:
            bit = options & -options
            options ^= bit
            free ^= bit
            visit(marked | bit, free)

    visit(0, allowed)
    return best


def selector():
    edges = [["in", "ring", c, "middle", c] for c in "AB"]
    edges += [["middle", "ring", c, "out", c] for c in "CD"]
    return {"start": ["in"], "terminal": ["out"], "edges": edges,
            "mission": observer(edges, "", lambda q, e: q + e if len(q) < 2 else q,
                                lambda q: q in ("AC", "BD"))}


def observer(edges, start, step, accept):
    """Materialize a finite DFA with a total transition table over edge events."""
    alphabet = sorted({row[2] for row in edges})
    states = [start]
    ids = {start: "0"}
    delta, goals = {}, []
    for x in states:
        row = {}
        for event in alphabet:
            y = step(x, event)
            if y not in ids:
                ids[y] = str(len(states))
                states.append(y)
            row[event] = ids[y]
        delta[ids[x]] = row
        if accept(x):
            goals.append(ids[x])
    return {"start": "0", "accept": goals, "delta": delta}


def cards(rewired=False):
    """A public card choice, followed by two anonymous taps on seven sites."""
    edges = []
    for i in range(7):
        card = str(i)
        edges.append(["in", card, "select", card, None])
        paths = [(i, i), (i + 1, i + 2)] if rewired else [(i, i + 1), (i + 1, i + 3)]
        for verdict, (a, b) in zip(("win", "lose"), paths):
            edges.append([card, "tap", verdict, card + verdict, str(a % 7)])
            edges.append([card + verdict, "tap", "end", "out", str(b % 7)])
    return {"start": ["in"], "terminal": ["out"], "edges": edges,
            "mission": observer(edges, False, lambda q, e: q or e == "win", bool)}


def counterweight(layout="directed", exchange=False):
    """Two sheets, one fixed reader, clip range 0 through n-1."""
    require(layout in ("directed", "undirected", "rows"), "unknown reader layout")
    core = "ABCDEFGH" if exchange else "ABCDEFGHIJ"
    edges, starts, ends = [], [], []
    for split in (5, 3):
        sheet = f"{split}{len(core) - split}"
        rings = core[:split], core[split:]
        starts.append(sheet + "S")
        ends.append(sheet + "T")

        def edge(u, v, coarse, site=None):
            edges.append([sheet + u, coarse, u + v, sheet + v, site])

        edge("S", "h", "gate")
        edge("h", "S", "gate")
        edge("h", "T", "exit")
        ordinal = len(core) + 2
        for ring in rings:
            for u, v in zip(ring, ring[1:] + ring[:1]):
                ordinal += 1
                spoke = str(ord(u) - ord("A") + 3) if layout == "rows" else u
                edge("h", u, "spoke", spoke)
                edge(u, "h", "spoke", spoke)
                row = str(ordinal) if layout == "rows" else "".join(sorted((u, v)))
                edge(u, v, "ring", u + v if layout == "directed" else row)
                edge(v, u, "ring", v + u if layout == "directed" else row)

    def step(state, event):
        if state == "start":
            return ("hub", 0, False) if event == "Sh" else "dead"
        if state in ("dead", "success"):
            return "dead"
        u, v = event
        if state[0] == "hub":
            _, credit, played = state
            if event == "hT" and played and credit == 0:
                return "success"
            if u == "h" and v in (core[0], core[-1]):
                return ("lap", credit, v, None, v)
            return "dead"
        _, credit, anchor, previous, current = state
        if u != current:
            return "dead"
        if previous is not None and current == anchor:
            return ("hub", credit, True) if v == "h" else "dead"
        if v == "h" or v == previous:
            return "dead"
        if previous is None and v != ("B" if anchor == "A" else core[-2]):
            return "dead"
        credit += 1 if anchor == "A" else -1
        if 0 <= credit < len(core):
            return ("lap", credit, anchor, current, v)
        return "dead"

    return {"start": starts, "terminal": ends, "edges": edges,
            "mission": observer(edges, "start", step, lambda q: q == "success")}


def reader(j, sites):
    marks = ["A", "J"]
    for site in sites:
        if len(site) == 2:
            u, v = map(ord, site)
            if (v == u + 1 or v < u - 1) != (u > ord("J") - j):
                marks.append(site)
    return marks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("file", nargs="?", help="JSON model path or - for stdin")
    source.add_argument("--example", choices=["selector", "cards", "rewired", "counterweight",
                                             "exchange"])
    parser.add_argument("--layout", choices=["directed", "undirected", "rows"],
                        help="Counterweight sites, default directed")
    request = parser.add_mutually_exclusive_group()
    request.add_argument("--all-minima", action="store_true", help="enumerate every optimum")
    request.add_argument("--check", nargs="*", metavar="SITE",
                         help="verify these markings instead of minimizing")
    request.add_argument("--reader", type=int, choices=range(11), metavar="J",
                         help="check the directed reader complementing the last J columns")
    args = parser.parse_args()
    try:
        layout = args.layout or "directed"
        require(not args.layout or args.example in ("counterweight", "exchange"),
                "--layout requires --example counterweight or exchange")
        require(args.reader is None or (args.example == "counterweight" and layout == "directed"),
                "--reader requires directed Counterweight sites")
        if args.example in ("counterweight", "exchange"):
            spec = counterweight(layout, args.example == "exchange")
        elif args.example == "selector":
            spec = selector()
        elif args.example in ("cards", "rewired"):
            spec = cards(args.example == "rewired")
        elif args.file == "-":
            spec = json.load(sys.stdin)
        else:
            with open(args.file, encoding="utf-8-sig") as file:
                spec = json.load(file)
        lab = Lab(spec)
        marks = reader(args.reader, lab.sites) if args.reader is not None else args.check
        if marks is None:
            result = lab.minimum(args.all_minima)
        else:
            witness = lab.check(marks)
            if witness is not None:
                for key in ("accept", "reject"):
                    witness[key + "_events"] = [lab.edges[i][2] for i in witness[key]]
            result = {"observable": witness is None, "marked": sorted(set(marks)),
                      "ambiguity": witness}
        print(json.dumps(result))
    except (ValueError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
