#!/usr/bin/env python3
"""R5 referee check 5: the three numerical constants used to lock rotations in ray_hardware.md.
Floating point, random plus local search; it looks for violations of
  (a) corner test => |U-I| <= 6/R and |q| <= 1+8/R   (sup norms, R > 100, |U-I| <= 1/8),
  (b) |P(U-I)|_inf >= |U-I|_inf / 3 for every rank-two orthogonal projection P,
  (c) |P|_inf <= 2.
Usage: python3 -B R5_rotation_check.py
"""
import numpy as np
rng = np.random.default_rng(3)
inf = lambda A: np.abs(A).sum(1).max()


def rot(w):
    t = np.linalg.norm(w)
    if t == 0:
        return np.eye(3)
    k = w/t
    K = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K


# (b), (c)
worst, big = 9, 0
def ratio(x):
    w, n = x[:3], x[3:]/np.linalg.norm(x[3:])
    U = rot(w)-np.eye(3)
    P = np.eye(3)-np.outer(n, n)
    return inf(P@U)/inf(U), inf(P)
for _ in range(20000):
    x = rng.normal(size=6)
    x[:3] *= 10**rng.uniform(-5, 0.3)/np.linalg.norm(x[:3])
    r, p = ratio(x)
    big = max(big, p)
    if r < worst*1.2:
        s = 0.3
        for _ in range(200):
            y = x+s*rng.normal(size=6)*np.r_[np.full(3, np.linalg.norm(x[:3])), np.ones(3)]
            q, p = ratio(y)
            big = max(big, p)
            if q < r:
                x, r = y, q
            else:
                s *= 0.97
        worst = min(worst, r)
print(f"(b) smallest |P(U-I)|/|U-I| found {worst:.4f} (proof needs 0.3333)   (c) largest |P| found {big:.4f} (proof needs 2)")

# (a) maximise |U-I| R and |q| subject to |q_i|+E_i <= R+1, R+1, 2
for R in (101., 1000., 1e5):
    besta = bestq = 0
    for _ in range(4000):
        # the extreme rotations have size O(1/R); sample there and also larger ones
        w = rng.normal(size=3)
        w *= rng.choice([1/R, 3/R, 10/R, 1e-2, 5e-2])/np.linalg.norm(w)*rng.uniform(0, 2)
        for it in range(60):
            U = rot(w)
            E = np.array([R*(abs(U[i, 0])+abs(U[i, 1]))+abs(U[i, 2]) for i in range(3)])
            slack = np.array([R+1, R+1, 2])-E
            if slack.min() >= 0 and inf(U-np.eye(3)) <= 1/8:
                besta = max(besta, inf(U-np.eye(3))*R)
                bestq = max(bestq, (slack.max()-1)*R)
                w = w*1.03 if it < 40 else w+rng.normal(size=3)*0.1/R
            else:
                w = w*0.93
    print(f"(a) R={R:g}: largest |U-I| R found {besta:.3f} (bound 6), largest (|q|-1) R found {bestq:.3f} (bound 8)")
