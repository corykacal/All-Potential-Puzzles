"""Compile a fork with three sets of replicated upper settings.

python -B lab/fork_twins.py
python -B lab/fork_twins.py --fixed --show model
python -B lab/fork_twins.py --easy-pairs DE --show input
python -B lab/fork_twins.py --all-fields --fixed

The first copy uses the identity on each side. Other copies permute the
extra labels on the second side. A common fixed label on any one pair
permits a two-budget realization.
"""
import argparse
from itertools import product
import json

if __package__:
    from .filtration import below, compile_board
    from .fork_gap import BOTTOM, TOP, PLANE, cube, mappings, states
else:
    from filtration import below, compile_board
    from fork_gap import BOTTOM, TOP, PLANE, cube, mappings, states


IDENTITY = tuple(range(6))
EASY = (IDENTITY, (1, 0, 3, 2, 4, 5), (2, 3, 0, 1, 4, 5))
HARD = (IDENTITY, (1, 0, 2, 3, 5, 4), (0, 1, 3, 2, 5, 4))


def translation(p, plus, dx, dy):
    """Translation on a plane plus p points, or on all line quotients."""
    if plus:
        plane = [(x+dx) % p + p*((y+dy) % p) for y, x in product(range(p), repeat=2)]
        return plane + list(range(p*p, p*p+p))
    shifts = [dx, dy] + [dx + slope*dy for slope in range(1, p)]
    return [p*j + (i+shift) % p for j, shift in enumerate(shifts) for i in range(p)]


def all_fields_table(easy):
    table = []
    for dx, dy in [(0, 0), (1, 0), (0, 1)]:
        perm = []
        for plus in (True, False):
            u = translation(2, plus, dx, dy)
            v = translation(3, plus == easy, dx, dy)
            offset = len(perm)
            perm.extend(offset + a*len(v) + b for a, b in product(u, v))
        table.append(tuple(perm))
    return tuple(table)


def rules(easy_pairs='', all_fields=False):
    if not set(easy_pairs) <= TOP.keys():
        raise ValueError('Use D, T or E for a family of upper settings.')
    easy, hard = (all_fields_table(True), all_fields_table(False)) if all_fields else (EASY, HARD)
    return {h: easy if h in easy_pairs else hard for h in TOP}


def fixed_labels(tables):
    """Each family can use its own number of labels and copies."""
    if tables.keys() != TOP.keys():
        raise ValueError('Supply one permutation table per upper family.')
    shared = {}
    for h in TOP:
        table = tables[h]
        if not table or not table[0]:
            raise ValueError('Use a nonempty table of nonempty permutations.')
        ids = list(range(len(table[0])))
        if (list(table[0]) != ids or any(any(type(i) is not int for i in row)
                                        or sorted(row) != ids for row in table)):
            raise ValueError('Start with the identity and permute the same labels in every copy.')
        shared[h] = [i for i in ids if all(p[i] == i for p in table)]
    return shared


def plane_for(h):
    """Relabel the pair that has a common label as T in the original plane."""
    a, b = TOP[h]
    x, = set(BOTTOM) - {a, b}
    rename = {a: 'l', b: 'r', x: 'x'}
    for t, pair in TOP.items():
        corners = {rename[i] for i in pair}
        rename[t], = (j for j in TOP if set(TOP[j]) == corners)
    return {s: PLANE[''.join(rename[i] for i in s)] for s in PLANE}


def base(s):
    return s[0] if s[0] in TOP else s


def labels(s, tables):
    v = base(s)
    return states(v) + ([] if v in BOTTOM else list(tables[v[-1]][0]))


def generate(tables):
    """Return stage grades and a diagram consumable by filtration.py."""
    shared = fixed_labels(tables)
    chosen = next((h for h in 'TDE' if shared[h]), None)
    coords = plane_for(chosen) if chosen else cube()
    scale = max(4, max(map(len, tables.values())))
    grades = {}
    for s, g in coords.items():
        point = tuple(scale*i for i in g)
        if s in TOP:
            n = len(tables[s])
            for j in range(n):
                grades[s+str(j)] = (point[0]+j, point[1]+n-1-j, *point[2:])
        else:
            grades[s] = point

    old = mappings()
    levels = [[g, [[i] for i in range(len(labels(s, tables)))]] for s, g in grades.items()]
    arrows = []
    for (s, g), (t, k) in product(grades.items(), repeat=2):
        if s == t or not below(g, k):
            continue
        v = base(t)
        if (s, v) in old:
            image = old[s, v].copy()
            if s not in BOTTOM:
                # An original arrow from a middle stage to a copy of its top.
                j = int(t[1:]) if s[0] == TOP[v][1] else 0
                image.extend(len(states(v))+i for i in tables[v][j])
        else:
            # Every extra comparison ends at a middle or top of the chosen pair.
            if not chosen or v[-1] != chosen:
                raise ValueError('Unexpected comparison')
            image = [len(states(v))+shared[chosen][0]]*len(labels(s, tables))
        arrows.append([g, k, image])
    return grades, {'levels': levels, 'arrows': arrows}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--fixed', action='store_true', help='Use fixed labels at all three pairs')
    modes.add_argument('--easy-pairs', default='', help='Use the fixed-label rule on a subset of DTE')
    parser.add_argument('--all-fields', action='store_true', help='Use 144 extra labels in each family')
    parser.add_argument('--show', choices=['model', 'input', 'challenge'], default='challenge')
    args = parser.parse_args()
    try:
        tables = rules('DTE' if args.fixed else args.easy_pairs, args.all_fields)
    except ValueError as error:
        parser.error(str(error))
    grades, data = generate(tables)
    if args.show == 'challenge':
        rail = [max(row)+1 for row in zip(*grades.values())]
        report = [{'stage': s, 'budgets': [3*r+2*(b+1) for r, b in zip(rail, g)],
                   'groups': labels(s, tables)} for s, g in grades.items()]
    else:
        report = data if args.show == 'input' else compile_board(data)
    print(json.dumps(report, indent=2))
