# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
path = "lab/level_rods.py"
text = open(path, encoding="utf-8").read()
def swap(old, new):
    global text
    assert text.count(old) == 1, (text.count(old), old[:60])
    text = text.replace(old, new)
swap('''def random_pose(rng, long, stroke):
    """A random rigid placement whose trimmed plank fits in the channel, often pressed against its walls."""''',
'''def random_pose(rng, long, stroke, near=None):
    """A random rigid placement whose trimmed plank fits in the channel, often pressed against its walls.

    With `near`, the travel stays within 10.5 units of that value.
    """''')
swap('''        d.append(-min(x) + (room[i] - (max(x) - min(x))) * rng.choice((0, 1, Q(rng.randint(0, 100), 100))))
    return r, d''', '''        slack = room[i] - (max(x) - min(x))
        d.append(-min(x) + slack * rng.choice((0, 1, Q(rng.randint(0, 100), 100))))
        if i == 0 and near is not None:
            want = near + Q(rng.choice((-105, 105, rng.randint(-105, 105))), 10) - put(r, d + [0, 0], (1, 1, 1))[0] + 1
            d[0] = min(max(d[0] + want, -min(x)), -min(x) + slack)
    return r, d''')
swap('''        a, b = rng.randint(0, 2), rng.randint(0, 2)
        while True:
            poses = [random_pose(rng, ROW + 120, 40) for _ in range(2)]
            s = [put(r, d, (1, 1, 1))[0] - 1 for r, d in poses]
            if abs(s[0] - 20 * a) <= Q(21, 2) and abs(s[1] - 20 * b) <= Q(21, 2):
                break
        x = EDGE + 80 * a + 10 + (s[0] - 20 * a) / 2
        y = EDGE + 80 * b + 10 + (s[1] - 20 * b) / 2''', '''        a, b = rng.randint(0, 2), rng.randint(0, 2)
        poses = [random_pose(rng, ROW + 120, 40, 20 * n) for n in (a, b)]
        s = [put(r, d, (1, 1, 1))[0] - 1 for r, d in poses]
        if max(abs(s[0] - 20 * a), abs(s[1] - 20 * b)) > Q(21, 2):
            return False
        x = EDGE + 80 * a + 10 + 3 * (s[0] - 20 * a) / 8
        y = EDGE + 80 * b + 10 + 3 * (s[1] - 20 * b) / 8''')
swap('''    """Two turned bars near a forbidden pair of places always share a point of their trimmed bumps."""''',
'''    """Two turned bars near a forbidden pair of places always share a point of their trimmed bumps.

    The point lies on the middle level. Along each direction it is 3/8 of the way from the middle of the
    bump of the other bar to the middle of the bump of this bar.
    """''')
a = text.index('if __name__ == "__main__":')
text = text[:a] + '''def report():
    for t, n in ((Q(1, 10), 6), (Q(1, 20), 14)):
        print(f"old box, trim {t}, {n} plates: a leaning rod breaks the rule,"
              f" exact margin {float(leaning_rod(n, t)):.4f}", flush=True)
    rng = random.Random(7)
    lists = [(3, random_rules(rng, 3, k)) for k in (1, 1, 2, 2, 3) for _ in range(6)]
    print("rule lists that match:", sum(same_puzzle(n, f) for n, f in lists), "of", len(lists))
    print("solids that match:", sum(solids_match(*machine(n, f)) for n, f in lists[:12]), "of 12")
    print("largest errors of a turned bar in units:", [round(float(x), 3) for x in worst_errors(rng)])
    print("bumps near a forbidden pair always meet:", bumps_meet(rng))


if __name__ == "__main__":
    report()
'''
open(path, "w", encoding="utf-8", newline="\n").write(text)
