"""Minimum station copies for a reversible, score-checked directed program.

A station is one occurrence of a vertex ID. Rows retain the input arc index.
The cap alone excludes reverse crossings. See research/boards/spine.md for scope.
"""
import argparse
from collections import deque
from heapq import heappop, heappush
import json
from pathlib import Path

EXAMPLE = dict(vertices=4, start=0, goal=3, budget=3,
               edges=[[0,1,1],[0,2,1],[1,2,1],[2,1,1],[1,3,1],[2,3,1]])


def distances(adj, start, budget):
    result = [budget+1]*len(adj)
    result[start] = 0
    todo = [(0, start)]
    while todo:
        cost, v = heappop(todo)
        if cost != result[v]:
            continue
        for u, w in adj[v]:
            if cost+w < result[u]:
                result[u] = cost+w
                heappush(todo, (cost+w, u))
    return result


def validate(data):
    if not isinstance(data, dict) or set(data) != {"vertices","start","goal","budget","edges"}:
        raise ValueError("Supply vertices, start, goal, budget and edges.")
    n, s, t, b = (data[k] for k in ("vertices","start","goal","budget"))
    if not all(type(x) is int for x in (n,s,t,b)) or not (0 <= s < n and 0 <= t < n and s != t and b >= 0):
        raise ValueError("Use distinct valid integer endpoints and a nonnegative integer budget.")
    if not isinstance(data["edges"], (tuple,list)):
        raise ValueError("Expected an ordered edge list.")
    for arc in data["edges"]:
        if not isinstance(arc,(tuple,list)) or len(arc) != 3 or any(type(x) is not int for x in arc):
            raise ValueError("Expected integer triples [from, to, cost].")
        u,v,w = arc
        if not (0 <= u < n and 0 <= v < n and w >= 0):
            raise ValueError("Invalid endpoint or negative cost.")
    return n,s,t,b


def trim(data):
    n,s,t,b = validate(data)
    adj = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for u,v,w in data["edges"]:
        if u != t:
            adj[u].append((v,w))
            rev[v].append((u,w))
    d,f = distances(adj,s,b), distances(rev,t,b)
    if d[t] > b:
        raise ValueError("No successful source records under the budget.")
    live = [[] for _ in range(n)]
    zeros = [[] for _ in range(n)]
    indegree = [0]*n
    for i,(u,v,w) in enumerate(data["edges"]):
        if u != t and d[u]+w+f[v] <= b:
            live[u].append((v,w,i))
            if not w:
                zeros[u].append(v)
                indegree[v] += 1
    ready = [i for i in range(n) if not indegree[i]]
    for u in ready:
        for v in zeros[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                ready.append(v)
    if len(ready) != n:
        raise ValueError("A live zero-cost cycle makes the record family infinite.")
    return live,f


def synthesize(data, *, limit=100_000):
    """BFS over minimum consumed prefix costs, without enumerating the records."""
    adj,f = trim(data)
    n,s,b = len(adj),data["start"],data["budget"]
    dead = b+1
    end = (dead,)*n
    frontier = list(end)
    frontier[s] = 0
    root = tuple(frontier)
    parent = {root: None}
    todo = deque([root])
    while todo:
        state = todo.popleft()
        if state == end:
            break
        for u,cost in enumerate(state):
            if cost == dead:
                continue
            child = list(state)
            child[u] = dead
            for v,w,_ in adj[u]:
                if cost+w+f[v] <= b:
                    child[v] = min(child[v], cost+w)
            child = tuple(child)
            if child not in parent:
                if len(parent) >= limit:
                    raise RuntimeError(f"Exceeded {limit} vectors. No optimum certified.")
                parent[child] = (state,u)
                todo.append(child)
    if end not in parent:
        raise AssertionError("A finite nonempty word family must admit a supersequence.")
    tape = []
    state = end
    while state != root:
        state,u = parent[state]
        tape.append(u)
    tape.reverse()

    # Each original edge leads to the earliest later matching copy.
    # If no such copy exists no affordable solution needs that continuation.
    K = b//2+1
    next_copy = {}
    rows = []
    for i in reversed(range(len(tape))):
        u = tape[i]
        for v,w,a in adj[u]:
            if v in next_copy:
                j = next_copy[v]
                rows.append(dict(source_arc=a, start=i, end=j, price=w+K*(j-i)))
        next_copy[u] = i
    rows.sort(key=lambda r:(r["start"],r["source_arc"]))
    return dict(stations=tape, start=0, goal=len(tape)-1, cap=K*(len(tape)-1)+b,
                offset=K*(len(tape)-1), rows=rows, vectors=len(parent))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", nargs="?", type=Path, help="Source JSON. Default is the two-order example.")
    p.add_argument("--limit", type=int, default=100_000, help="Maximum BFS vectors to hold in memory.")
    args = p.parse_args()
    try:
        source = json.loads(args.source.read_text(encoding="utf8")) if args.source else EXAMPLE
        print(json.dumps(synthesize(source,limit=args.limit),indent=2))
    except (OSError,ValueError,RuntimeError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
