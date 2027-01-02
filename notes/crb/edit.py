# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
p='lab/classic_rod_boxes.py'; t=open(p,encoding='utf-8').read()
a=t.index("def hanoi(n):"); b=t.index("def slide_graph(wide):")
t=t[:a]+'''def hanoi(n):
    """A larger disc has one plate per peg. Between two pegs it holds both of them. It may be there
    only while every smaller disc holds the third peg. The smallest disc needs just two plates and
    must really stand on the third peg, not between."""
    away = {"a": ["-y"], "b": ["-x", "y"], "c": ["x", "y"]}
    rules = [f"a{i} b{i} c{i}" for i in range(2, n + 1)]
    for i in range(2, n + 1):
        for one, two, rest in ("abc", "bca", "cab"):
            rules += [f"-{one}{i} -{two}{i} {l}" for l in away[rest]]
            rules += [f"-{one}{i} -{two}{i} {rest}{j}" for j in range(2, i)]

    def read(s):
        first = 1 + s["x"] if s["y"] else 0
        return (first,) + tuple("abc".index(next(c for c in "abc" if s[f"{c}{i}"]))
                                for i in range(2, n + 1))
    return Box(f"Tower of Hanoi, {n} discs",
               "x y " + " ".join(f"{c}{i}" for i in range(2, n + 1) for c in "abc"), rules, read,
               hanoi_graph(n), (0,) * n, lambda p: p == (2,) * n)


'''+t[b:]
open(p,'w',encoding='utf-8',newline='\n').write(t)
