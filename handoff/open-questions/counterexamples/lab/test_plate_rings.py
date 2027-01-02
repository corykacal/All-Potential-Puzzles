"""Checks for the ring argument of research/universal/free_plate.md.

Part one tests every size inequality of the proof in exact arithmetic for
small plates. Part two turns a square ring inside its tray about random axes
as far as the eight marked corners allow, and compares the largest turn and
the shift of the ring center with the stated bounds. Sampling is not a proof.
"""
from fractions import Fraction as Q
from math import isqrt
import numpy as np


def sizes(n, k, r):
    S, L = 12*(n+1), 12*n+4
    M = (2*k-1)*S
    m = n+7*n*k                     # most segments one display can have
    h = Q(1, 8)/(384*m)
    eta, sigma = h/100, h/1600
    D = max(10, L+1, M+1, 4*n+1)
    B = D+11
    side = max(L+2, M+4*n+4, 4*n+2)
    fields = r*(int(side/h)+4)**3
    w = isqrt(fields-1)+1
    C = 120*B*(w+2*r+1)
    R = 100*D*C/eta
    return S, L, M, h, eta, sigma, D, B, C, R


def part_one():
    count = 0
    for n in range(1, 7):
        for k in range(1, 7):
            for r in range(1, 5):
                S, L, M, h, eta, sg, D, B, C, R = sizes(n, k, r)
                assert C+D+1 < R/3 and C >= (23+10*r)*B
                assert R-R/8-R/8-2*sg > R/2                  # corners miss the shaft
                assert 10*B-(4*n+2)-2*eta > 2*sg             # trays stay apart
                assert max(L, M)+eta < 3*B                   # walls stay thick
                assert Q(max(L, M, 4*n), 2)+eta+2*sg <= 2*D  # half extents
                assert 2*n+1+eta+2*sg <= 2*D
                assert 2*D/(R-2*sg) <= 3*D/R
                assert (2*D+2*sg)/(R-2*sg)+(3*D/R)**2 <= 3*D/R
                assert Q(8, 7)*3*D/R <= 4*D/R and 9*D/R < Q(1, 8)
                assert eta+4*sg+32*D*D/R < 2*eta and D+2*eta < R/8
                assert 9*D*C/R < eta and 3*eta < 1
                assert 3*(h/2+6*eta)**2 < 4*(h-sg)**2
                count += 1
    print('size inequalities hold exactly for', count, 'choices of (n, k, r)')


def turns(axis, angle):
    """Rotation matrices by the exponential formula."""
    x, y, z = axis.T
    K = np.zeros((len(axis), 3, 3))
    K[:, 0, 1], K[:, 0, 2], K[:, 1, 2] = -z, y, -x
    K[:, 1, 0], K[:, 2, 0], K[:, 2, 1] = z, -y, x
    s, c = np.sin(angle)[:, None, None], 2*np.sin(angle/2)[:, None, None]**2
    return s*K+c*(K @ K)                                    # U minus identity


def part_two(samples=40000):
    rng = np.random.default_rng(3)
    D = C = 10.0
    eta = .05
    sg = eta/16
    R = 100*D*C/eta
    worst = np.zeros(4)
    for box in ([D, D, 0], [0, D, D], [0, 0, 0], [D, 0, D]):
        half = np.array([R, R, 1])+np.array(box)/2+eta+2*sg
        arm = np.array([R-2*sg, R-2*sg, 1-2*sg])
        axis = rng.normal(size=(samples, 3))*np.exp(rng.normal(size=(samples, 3))*3)
        axis /= np.linalg.norm(axis, axis=1)[:, None]

        def fits(angle):
            V = turns(axis, angle)
            return ((np.abs(V+np.eye(3))*arm).sum(2) <= half).all(1), V
        # Largest turn that fits, found from small angles upward.
        low, high = np.zeros(samples), np.full(samples, .1)
        for _ in range(60):
            mid = (low+high)/2
            ok, _ = fits(mid)
            low, high = np.where(ok, mid, low), np.where(ok, high, mid)
        ok, V = fits(low)
        assert ok.all()
        norm = np.abs(V).sum(2).max(1)
        room = half-(np.abs(V+np.eye(3))*arm).sum(2)-np.array(box)/2
        worst = np.maximum(worst, [norm.max()*R/(9*D), np.abs(V[:, 0, 1]).max()*R/(4*D),
                                   room.max()/(2*eta), norm.max()*C/eta])
        # No pose fits between the stated bound and the exit threshold 1/8.
        for a in np.geomspace(9*D/R*1.01, .2, 60):
            ok, V = fits(np.full(samples, a))
            size = np.abs(V).sum(2).max(1)
            assert not (ok & (size > 9*D/R) & (size <= 1/8)).any()
    assert (worst < 1).all()
    print('largest sampled share of each bound (turn, yaw, center, marker):',
          *np.round(worst, 3))


if __name__ == '__main__':
    part_one()
    part_two()
