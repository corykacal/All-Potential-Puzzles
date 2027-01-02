"""Compare finite puzzle mechanisms by the records they can complete.

Run python -B lab/compare.py --help or see research/background/compare.md.
"""

import argparse
import json
import sys
from collections import defaultdict, deque
from heapq import heappop, heappush
from itertools import count, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(x):
    return type(x) is int and x >= 0


def name(x):
    return isinstance(x, str) and bool(x)


def vector(x):
    require(isinstance(x, list) and all(map(natural, x)), "expected a list of nonnegative integers")
    return tuple(x)


class Machine:
    """A run retains its own remaining budget, including on silent edges."""

    def __init__(self, spec, budget, observe):
        require(isinstance(spec, dict) and set(spec) == {"start", "goal", "edges"},
                "each machine needs exactly start, goal and edges")
        for field in ("start", "goal"):
            require(isinstance(spec[field], list) and all(map(name, spec[field])),
                    f"{field} must list state names")
        require(spec["start"], "missing initial state")
        require(isinstance(spec["edges"], list), "edges must be a list")
        self.goals = set(spec["goal"])
        self.edges = defaultdict(list)
        for edge in spec["edges"]:
            require(isinstance(edge, list) and 3 <= len(edge) <= 5, f"bad edge {edge!r}")
            src, command, dst = edge[:3]
            require(name(src) and name(dst) and (command is None or name(command)),
                    f"bad edge names {edge!r}")
            spend = vector(edge[3]) if len(edge) >= 4 else (0,) * len(budget)
            require(len(spend) == len(budget), "resource and budget dimensions differ")
            report = edge[4] if len(edge) == 5 else ""
            require(isinstance(report, str) and (command is not None or report == ""),
                    "reports must be strings attached to visible commands")
            token = (command, report if observe else "") if command is not None else None
            self.edges[src].append((token, spend, dst))
        self.initial = self.close((s, budget) for s in spec["start"])

    def outcomes(self, state):
        src, remaining = state
        for token, spend, dst in self.edges.get(src, ()):
            after = tuple(r - s for r, s in zip(remaining, spend))
            if all(r >= 0 for r in after):
                yield token, (dst, after)

    def close(self, states):
        seen = set(states)
        todo = list(seen)
        while todo:
            for token, target in self.outcomes(todo.pop()):
                if token is None and target not in seen:
                    seen.add(target)
                    todo.append(target)
        return frozenset(seen)

    def advance(self, states):
        grouped = defaultdict(set)
        for state in states:
            for token, target in self.outcomes(state):
                if token is not None:
                    grouped[token].add(target)
        return {token: self.close(group) for token, group in grouped.items()}

    def accepts(self, states):
        return any(s in self.goals for s, remaining in states)


def compare(spec):
    """Return exact minimum witnesses for each nonempty acceptance pattern."""
    fields = {"left", "right", "costs", "budget", "observe"}
    require(isinstance(spec, dict) and {"left", "right"} <= set(spec) <= fields,
            "expected left, right and optional costs, budget, observe")
    budget = vector(spec.get("budget", []))
    costs = spec.get("costs", {})
    require(isinstance(costs, dict) and all(name(k) and natural(v) for k, v in costs.items()),
            "costs must map commands to nonnegative integers")
    observe = spec.get("observe", False)
    require(type(observe) is bool, "observe must be a boolean")
    left, right = (Machine(spec[k], budget, observe) for k in ("left", "right"))
    initial = (left.initial, right.initial)
    serial = count()
    queue = [(0, 0, next(serial), initial)]
    distance = {initial: (0, 0)}
    parent = {}
    answers = {"left_only": None, "right_only": None, "both": None}
    while queue:
        cost, length, _, pair = heappop(queue)
        if distance[pair] != (cost, length):
            continue
        a, b = pair
        flags = left.accepts(a), right.accepts(b)
        if any(flags):
            key = "both" if all(flags) else "left_only" if flags[0] else "right_only"
            if answers[key] is None:
                record = []
                cursor = pair
                while cursor in parent:
                    cursor, token = parent[cursor]
                    record.append(list(token) if observe else token[0])
                answers[key] = {"cost": cost, "record": record[::-1]}
        la, rb = left.advance(a), right.advance(b)
        for token in sorted(la.keys() | rb.keys()):
            child = la.get(token, frozenset()), rb.get(token, frozenset())
            rank = cost + costs.get(token[0], 1), length + 1
            if child not in distance or rank < distance[child]:
                distance[child] = rank
                parent[child] = pair, token
                heappush(queue, (*rank, next(serial), child))

    only, extra, common = (answers[k] for k in ("left_only", "right_only", "both"))
    effect = None
    if extra is None and common is not None:
        if only is None:
            effect = "invisible"
        elif only["cost"] < common["cost"]:
            effect = "raises_minimum"
        elif only["cost"] == common["cost"]:
            effect = "removes_some_fastest"
        else:
            effect = "changes_only_slower"
    return {**answers, "equal": only is None and extra is None,
            "right_extension": effect, "reachable_pairs": len(distance)}


def track_stack(paths, probes):
    """Construct the reachable synchronized graph from unit-step height strings."""
    start = (0,) * len(paths)
    goal = tuple(len(path) - 1 for path in paths)
    todo = deque([start])
    seen = {start}
    edges = []
    while todo:
        src = todo.popleft()
        if src == goal:
            continue
        for command, delta in (("U", 1), ("D", -1)):
            choices = [[j for j in (i - 1, i + 1)
                        if 0 <= j < len(path) and path[j] == path[i] + delta]
                       for path, i in zip(paths, src)]
            if probes and all(choices):
                edges.append([str(src), "probe_" + command, str(src)])
            for dst in product(*choices):
                edges.append([str(src), command, str(dst)])
                if dst not in seen:
                    seen.add(dst)
                    todo.append(dst)
    return {"start": [str(start)], "goal": [str(goal)], "edges": edges}


def example(kind, width=1):
    if kind == "tracks":
        require(natural(width) and width > 0, "width must be positive")
        paths = [list(map(int, s)) for s in ("01232345432123456", "012343212323456", "012323456")]
        return {"left": track_stack(paths[:2], width > 1),
                "right": track_stack(paths, width > 1),
                "costs": {"U": width, "D": width, "probe_U": 2, "probe_D": 2}}
    if kind == "soundings":
        def routes(pairs):
            return {"start": ["a"], "goal": ["b"],
                    "edges": [["a", "pass", "b", p] for p in pairs]}
        base = [[1, 11], [3, 9], [9, 3], [11, 1]]
        return {"left": routes(base), "right": routes(base + [[5, 9], [7, 7]]),
                "budget": [7, 7]}
    require(kind == "click", "unknown example")
    def latch(reply):
        return {"start": ["s"], "goal": ["g"],
                "edges": [["s", "push", "g", [], reply]]}
    return {"left": latch("click"), "right": latch("quiet")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("file", nargs="?", help="comparison JSON path or - for stdin")
    source.add_argument("--example", choices=("tracks", "soundings", "click"))
    parser.add_argument("--width", type=int, help="uniform width for the tracks example")
    parser.add_argument("--observe", action="store_true", help="include reports in records")
    parser.add_argument("--budget", type=int, nargs="+", help="override upper bounds")
    args = parser.parse_args()
    try:
        require(args.width is None or args.example == "tracks", "--width requires --example tracks")
        if args.example:
            spec = example(args.example, args.width if args.width is not None else 1)
        elif args.file == "-":
            spec = json.load(sys.stdin)
        else:
            with open(args.file, encoding="utf-8-sig") as file:
                spec = json.load(file)
        require(isinstance(spec, dict), "expected a JSON object")
        if args.observe:
            spec["observe"] = True
        if args.budget is not None:
            spec["budget"] = args.budget
        print(json.dumps(compare(spec)))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
