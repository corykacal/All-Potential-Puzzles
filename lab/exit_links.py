"""Classify finite targets through dimension three for the departure theorem.

Input is a list of simplices. Redundant faces are allowed. Vertices must be
hashable. Call with section=True to require continuous registration as well.
"""
from collections import Counter
from itertools import combinations


def subfaces(facet, size):
    return map(frozenset, combinations(facet, size))


def connected(facets):
    todo = list(facets)
    reached = set(todo.pop())
    while todo:
        for i, f in enumerate(todo):
            if reached.intersection(f):
                reached.update(todo.pop(i))
                break
        else:
            return False
    return True


def classify(simplices, section=False):
    given = {frozenset(s) for s in simplices}
    given.discard(frozenset())
    if not given or not connected(given):
        raise ValueError("Expected a nonempty connected complex")
    top = max(map(len, given))
    if top > 4:
        raise ValueError("Dimension greater than three")
    facets = [f for f in given if len(f) == top]
    if any(not any(s <= f for f in facets) for s in given if len(s) < top):
        return "mixed dimensions"
    if top == 1:
        return "yes"
    ridges = Counter(r for f in facets for r in subfaces(f, top-1))
    if max(ridges.values()) > 2:
        return "branching ridge"
    for size in range(top-2, 0, -1):
        for s in {s for f in facets for s in subfaces(f, size)}:
            link = [f - s for f in facets if s <= f]
            if not connected(link):
                return "disconnected link"
    if top == 4:
        for v in set().union(*facets):
            # The previous checks ensure this is a connected compact surface.
            triangles = [f - {v} for f in facets if v in f]
            edges = Counter(e for f in triangles for e in subfaces(f, 2))
            chi = len(set().union(*triangles)) - len(edges) + len(triangles)
            if chi <= 0:
                return "infinite link group"
            if section and chi == 1 and min(edges.values()) == 2:
                return "projective link"
    return "yes"
