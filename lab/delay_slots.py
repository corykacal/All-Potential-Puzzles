"""Smallest permutation machine matching a trim partial reversible rule to a horizon."""
from collections import deque
from dataclasses import dataclass

if __package__:
    from .opposite import Rule, infer
else:
    from opposite import Rule, infer


def distances(rule, reverse=False):
    edges = [set() for _ in range(rule.n)]
    for row in rule.rows.values():
        for q, j in enumerate(row):
            if j is not None:
                if reverse:
                    edges[j].add(q)
                else:
                    edges[q].add(j)
    first = rule.goal if reverse else rule.start
    dist = [None]*rule.n
    dist[first] = 0
    todo = deque([first])
    while todo:
        q = todo.popleft()
        for j in edges[q]:
            if dist[j] is None:
                dist[j] = dist[q]+1
                todo.append(j)
    if None in dist:
        raise ValueError("Every state must occur on a successful path")
    return tuple(dist)


@dataclass(frozen=True)
class Plan:
    machine: Rule
    layers: tuple
    threshold: int
    tight: tuple


def data(rule):
    p, s = distances(rule), distances(rule, True)
    threshold = max(a+b for a, b in zip(p, s))
    gaps = {}
    for a, row in rule.rows.items():
        outputs = set(range(rule.n))
        missing = []
        for q, j in enumerate(row):
            if j is None:
                missing.append(q)
            else:
                threshold = max(threshold, p[q]+1+s[j])
                outputs.remove(j)
        gaps[a] = (missing, sorted(outputs))
    return p, s, threshold, gaps


def plan(rule, horizon):
    """At the threshold, all original states and live transitions are pinned."""
    p, s, threshold, gaps = data(rule)
    if type(horizon) is not int or horizon < threshold:
        raise ValueError(f"Need an integer horizon of at least {threshold}")
    layers = [0]*horizon
    tight = [None]*horizon
    for a, (missing, outputs) in gaps.items():
        diff = [0]*(horizon+2)
        for q in missing:
            diff[p[q]+1] += 1
        for j in outputs:
            diff[horizon+1-s[j]] -= 1
        total = 0
        for i in range(horizon):
            total += diff[i+1]
            if total > layers[i]:
                layers[i] = total
                tight[i] = a

    ages = [d for d, count in enumerate(layers, 1) for _ in range(count)]
    n = rule.n + len(ages)
    rows = {}
    for a, (missing, outputs) in gaps.items():
        row = list(rule.rows[a]) + [None]*len(ages)
        sources = [(p[q]+1, q) for q in missing]
        targets = [(horizon+1-s[j], j) for j in outputs]
        for i, age in enumerate(ages, rule.n):
            sources.append((age+1, i))
            targets.append((age, i))
        for (available, i), (release, j) in zip(sorted(sources), sorted(targets), strict=True):
            if available < release:
                raise AssertionError("Cumulative constraint failed")
            row[i] = j
        rows[a] = tuple(row)
    return Plan(Rule(n, rows, rule.start, rule.goal), tuple(layers), threshold, tuple(tight))


def from_wins(positive, alphabet, horizon):
    """All unlisted words through the horizon must lose. No longer words tested."""
    wins = dict.fromkeys(map(tuple, positive))
    symbols = tuple(dict.fromkeys(alphabet))
    if (type(horizon) is not int or horizon < 0 or
            any(len(w) > horizon or not set(w) <= set(symbols) for w in wins)):
        raise ValueError("Need a finite positive list within the alphabet and horizon")
    if not wins:
        return Plan(Rule(2, {a: (0, 1) for a in symbols}, 0, 1), (), 0, ())
    rule = infer(wins, alphabet=symbols)
    counts = [int(i == rule.start) for i in range(rule.n)]
    accepted = counts[rule.goal]
    for _ in range(horizon):
        new = [0]*rule.n
        for row in rule.rows.values():
            for q, dest in enumerate(row):
                if dest is not None:
                    new[dest] += counts[q]
        counts = new
        accepted += counts[rule.goal]
    if accepted != len(wins):
        raise ValueError(f"Folding forces {accepted-len(wins)} additional wins")
    return plan(rule, horizon)
