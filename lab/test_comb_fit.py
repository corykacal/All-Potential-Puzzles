"""Audit physical inequalities without presupposing nested lane shapes."""
import unittest
from fractions import Fraction
from itertools import product

if __package__:
    from .comb_fit import capacity, compile_fit, matched
else:
    from comb_fit import capacity, compile_fit, matched


def tables():
    for bits in product("01", repeat=9):
        rows = ["".join(bits[3*i:3*i+3]) for i in range(3)]
        if all("1" in row for row in rows) and all("1" in col for col in zip(*rows)):
            yield rows, int("".join(bits), 2)


def physical_masks(ticks, p, q):
    # Every tooth serves at least one fit. A tooth as long as the gap cannot.
    # Neither order nor complementarity is imposed on any of the six heights.
    fits = {v for v in range(2, 2*ticks) if v*(1+p)<ticks*(1-q)}
    blocks = {v for v in range(2, 2*ticks) if v*(1-p)>ticks*(1+q)}
    out = set()
    for heights in product(range(1,ticks), repeat=6):
        good = bad = 0
        for a in heights[:3]:
            for b in heights[3:]:
                good = good*2 + (a+b in fits)
                bad = bad*2 + (a+b in blocks)
        if good and bad:
            out.add((good,bad))
    return out


def brute(table, masks):
    need = 511 ^ table
    if not need:
        return 0
    allowed = {b for g,b in masks if table & ~g == 0}
    seen = {0}
    for d in range(1,10):
        more = {a | b for a in seen for b in allowed}
        if need in more:
            return d
        if more <= seen:
            return None
        seen |= more


class CombFitTests(unittest.TestCase):
    def audit(self, result, rows, p=0, q=0):
        p,q = Fraction(p),Fraction(q)
        n = result["lanes"]
        gap = result["gap"]
        self.assertEqual(len(rows),len(result["left"]))
        self.assertEqual(len(rows[0]),len(result["right"]))
        for side in ("left","right"):
            for profile in result[side]:
                self.assertEqual(len(profile),n)
                self.assertTrue(all(Fraction(h)>0 for h in profile))
        for i,row in enumerate(result["left"]):
            for j,col in enumerate(result["right"]):
                lengths = [Fraction(a)+Fraction(b) for a,b in zip(row,col)]
                if rows[i][j]=="1":
                    self.assertTrue(all(v*(1+p)<gap*(1-q) for v in lengths))
                else:
                    self.assertTrue(any(v*(1-p)>gap*(1+q) for v in lengths))
        return n

    def test_exhaustive_grids(self):
        for ticks,p,q in [(4,0,0),(5,0,0),(6,0,0),(6,"1/7",0),(7,"1/8","1/20")]:
            p,q = Fraction(p),Fraction(q)
            masks = physical_masks(ticks,p,q)
            count = 0
            for rows, table in tables():
                want = brute(table,masks)
                if want is None:
                    with self.assertRaisesRegex(ValueError,"No robust"):
                        compile_fit(rows,p,q,ticks)
                else:
                    got = self.audit(compile_fit(rows,p,q,ticks),rows,p,q)
                    self.assertEqual(got,want)
                count += 1
            self.assertEqual(count,265)

    def test_seven_pairs(self):
        rows = ["0"*i+"1"+"0"*(6-i) for i in range(7)]
        for ticks in [41, None]:
            result = matched(7,"1/6","1/100",ticks)
            self.assertEqual(self.audit(result,rows,"1/6","1/100"),3)
            if ticks:
                self.assertEqual(result["left"][0],[1,17,33])
        self.assertEqual(capacity(3,2),3)
        self.assertEqual(capacity(3,3),7)
        self.assertEqual(matched(8,"1/6","1/100",41)["lanes"],4)

    def test_fano(self):
        rows = ["".join("1" if (i-j)%7 in (0,1,3) else "0" for i in range(7)) for j in range(7)]
        for error,want in [("1/5",7),("1/6",5),("0",4)]:
            self.assertEqual(self.audit(compile_fit(rows,error),rows,error),want)

    def test_duality(self):
        for n in range(3,6):
            same = ["0"*i+"1"+"0"*(n-i-1) for i in range(n)]
            diff = ["1"*i+"0"+"1"*(n-i-1) for i in range(n)]
            self.assertEqual(self.audit(compile_fit(same),same),2)
            self.assertEqual(self.audit(compile_fit(diff),diff),n)

    def test_limits(self):
        self.assertEqual(compile_fit(["11","11"])["lanes"],0)
        for invalid in [[], ["00"], ["11","00"],["01","01"],["1","11"],["x"]]:
            with self.assertRaises(ValueError):
                compile_fit(invalid)
        for error in ["1/3","9/10"]:
            with self.assertRaises(ValueError):
                matched(2,error)
        with self.assertRaises(ValueError):
            compile_fit(["01","10"],ticks=0)


if __name__ == "__main__":
    unittest.main()
