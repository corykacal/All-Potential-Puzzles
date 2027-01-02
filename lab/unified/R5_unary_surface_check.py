#!/usr/bin/env python3
"""R5 referee check 6: the mass surface Sigma cut out by unary tests only.

fewer_selectors.md claims that W = U_F conv(0,F) intersected with finitely many
W_a = U_F conv(a,F), a rational, equals Sigma = U F.  For small examples this builds such a
list of apices by the recipe of the proof (a = twice a surface point) and verifies the
equality by branch and bound: for every small triangle F0 and every choice F_1,...,F_k of
one piece per apex, the least value of the linear form l_F0 (one on F0) on
conv(0,F0) n conv(a_1,F_1) n ... must be 1 (or the intersection empty).
Linear programs in floating point (HiGHS), tolerance 1e-7; apices are exact rationals.

Usage: python3 -B R5_unary_surface_check.py
"""
import sys
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from R5_four_exact import make, EX, bary

TOL = 1e-7


class Surf:
    def __init__(self, M):
        self.F = [np.array([[float(c) for c in p] for p in T]) for T in M.sig]
        self.l = [np.linalg.solve(A, np.ones(3)) for A in self.F]
        self.n = 0

    def minimise(self, i, tets):
        """min l_i(x) over the intersection of the tetrahedra (each 4x3 array)"""
        self.n += 1
        k = len(tets)
        nv = 3+4*k
        Aeq, beq = [], []
        for j, V in enumerate(tets):
            for c in range(3):
                r = np.zeros(nv)
                r[c] = -1
                r[3+4*j:7+4*j] = V[:, c]
                Aeq.append(r)
                beq.append(0)
            r = np.zeros(nv)
            r[3+4*j:7+4*j] = 1
            Aeq.append(r)
            beq.append(1)
        c = np.zeros(nv)
        c[:3] = self.l[i]
        res = linprog(c, A_eq=np.array(Aeq), b_eq=beq,
                      bounds=[(None, None)]*3+[(0, None)]*(4*k), method='highs')
        if res.status == 2:
            return None, None
        assert res.status == 0, res.message
        return res.fun, res.x[:3]

    def scale(self, x):
        """gauge of x: x = gauge * (surface point)"""
        for A, l in zip(self.F, self.l):
            w = np.linalg.solve(A.T, x)
            if w.min() >= -1e-12:
                return l@x
        raise AssertionError

    def worst(self, i, apices):
        """search for a point of W n W_a1 n ... in the cone over F_i with l_i < 1"""
        O = np.zeros(3)
        base = np.vstack([O, self.F[i]])
        stack = [[base]]
        while stack:
            T = stack.pop()
            v, x = self.minimise(i, T)
            if v is None or v >= 1-TOL:
                continue
            d = len(T)-1
            if d == len(apices):
                return v, x
            a = apices[d]
            for A in self.F:
                stack.append(T+[np.vstack([a, A])])
        return None


def main():
    for name, seed in (('path', 0), ('circle', 1), ('triangle', 0), ('triangle', 1), ('triangle+point', 1)):
        M, _ = make(EX[name], seed)
        S = Surf(M)
        apices = [np.array([0.3, 0.3, 0.4])*2.0]
        exact = [(Fr(3, 5), Fr(3, 5), Fr(4, 5))]
        while True:
            found = None
            for i in range(len(S.F)):
                found = S.worst(i, apices)
                if found:
                    break
            if not found:
                break
            v, x = found
            # recipe of the proof: twice the surface point on the ray of x (generic nudge
            # into the ray of the centroid keeps it rational and off the lower strata)
            g = S.scale(x) if np.abs(x).sum() > 1e-9 else None
            y = np.array([.33, .33, .34]) if g is None else x/g
            q = [Fr(round(c*2*4096), 4096) for c in y]
            a = np.array([float(c) for c in q])
            if any(np.allclose(a, b) for b in apices):
                q = [c+Fr(np.random.randint(-3, 4), 4096) for c in q]
                q = [max(c, Fr(0)) for c in q]
                a = np.array([float(c) for c in q])
            apices.append(a)
            exact.append(tuple(q))
            if len(apices) > 60:
                print(name, 'gave up'); break
        else:
            pass
        hi = max(float(h) for h in M.hgt.values())
        print(f"{name:15s} seed {seed}: {len(S.F)} small triangles, heights 1..{hi:.2f}, "
              f"{len(apices)} apices suffice, {S.n} linear programs", flush=True)


if __name__ == '__main__':
    main()
