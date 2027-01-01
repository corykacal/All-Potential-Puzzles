"""Compare plate implementations with small independently enumerated families."""
from collections import defaultdict
from itertools import combinations
import unittest

if __package__:
    from . import face_lift as compiler
    from . import triangle_selector as selector
else:
    import face_lift as compiler
    import triangle_selector as selector


def entries(word,n):
    return [i+1 for i in range(n) if word & (1<<i)]


def expand(bank):
    groups=defaultdict(set)
    n=bank["visible"]
    for word in range(1<<bank["bars"]):
        if all(any((word >> (abs(i)-1)) & 1 == int(i>0) for i in plate) for plate in bank["plates"]):
            groups[word % (1<<n)].add(word>>n)
    return groups


def four_vertex_families():
    # Directly test all subsets of the eleven non-singleton candidates.
    optional=[v for v in range(1,16) if v.bit_count()>1]
    for mask in range(1<<len(optional)):
        faces={1,2,4,8}|{f for i,f in enumerate(optional) if mask & (1<<i)}
        def boundary(f):
            return all((f^b) in faces for b in (1,2,4,8) if f & b)
        if all(boundary(f) for f in faces if f in optional):
            forbidden=[entries(f,4) for f in optional if f not in faces and boundary(f)]
            yield faces,forbidden


class FaceLiftTests(unittest.TestCase):
    def test_lift_every_four_vertex_family(self):
        count=0
        for faces,bad in four_vertex_families():
            count+=1
            data={"vertices":4,"forbidden":bad}
            bank=compiler.compile_bank(data)
            states=expand(bank)
            self.assertEqual(set(states),faces)
            for a,hidden in states.items():
                # Every hidden point over the same setting can reach every other.
                reached={min(hidden)}
                todo=list(reached)
                for x in todo:
                    for y in hidden-reached:
                        if (x^y).bit_count()==1:
                            todo.append(y)
                            reached.add(y)
                self.assertEqual(reached,hidden)
                for b in faces:
                    if (a^b).bit_count()!=1:
                        continue
                    self.assertTrue(hidden & states[b])
                    program=compiler.compile_bank(dict(data,route=[entries(a,4),entries(b,4)]))
                    commands=selector.lift(program)
                    self.assertEqual(sum(m.get("bar",5)<=4 for m in commands["moves"]),1)
        self.assertEqual(count,114)

    def test_circle_and_disk(self):
        for fill,plates in [(False,9),(True,8)]:
            bank=compiler.compile_bank(compiler.EXAMPLE,fill=fill)
            self.assertEqual(len(bank["plates"]),plates)
            self.assertEqual(7 in expand(bank),fill)
            self.assertEqual(len(selector.geometry(bank)["selectors"]),plates)
            moves=selector.lift(bank)["moves"]
            self.assertEqual(sum(m.get("bar",6)<=5 for m in moves),6)

    def test_every_graph_on_four_vertices(self):
        pairs=list(combinations(range(1,5),2))
        for flags in range(1<<len(pairs)):
            edges=[list(e) for i,e in enumerate(pairs) if flags>>i&1]
            for fill in (False,True):
                expected={w for w in range(1,16) if (fill or w.bit_count()<=2)
                          and all(list(e) in edges for e in combinations(entries(w,4),2))}
                bank=compiler.compile_bank({"vertices":4,"edges":edges},fill=fill)
                self.assertEqual(set(expand(bank)),expected)

    def test_long_lists_in_both_directions(self):
        # The only forbidden group is the whole set. Moving the sole active
        # control across the array and back relocates the positive witness.
        # Its complement exercises the corresponding negative relay.
        forward=[[1],[1,8],[8],[1,8],[1]]
        for steps in (forward,[[i for i in range(1,9) if i not in s] for s in forward]):
            bank=compiler.compile_bank({"vertices":8,"forbidden":[list(range(1,9))],"route":steps})
            self.assertEqual(bank["bars"],18)
            self.assertEqual(len(bank["plates"]),12)
            lift=selector.lift(bank)
            self.assertEqual(sum(m.get("bar",9)<=8 for m in lift["moves"]),4)

    def test_boundaries(self):
        one=compiler.compile_bank({"vertices":1,"edges":[],"route":[[1]]})
        self.assertEqual(selector.lift(one)["moves"],[])
        for rule in ({"vertices":0,"edges":[]},{"vertices":4,"forbidden":[[1,1]]},
                     {"vertices":4,"forbidden":[[1,2]],"route":[[1],[1,2]]},
                     {"vertices":4,"forbidden":[],"route":[[1],[4]]},
                     {"vertices":4,"edges":[[1,5]]},{"vertices":4,"edges":[],"route":[[]]}):
            with self.assertRaises(ValueError):
                compiler.compile_bank(rule)


if __name__=="__main__":
    unittest.main()
