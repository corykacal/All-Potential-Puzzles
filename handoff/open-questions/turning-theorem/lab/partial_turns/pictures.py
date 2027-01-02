"""Start and solved pictures of the five layouts, side by side, written to pictures/.

Every picture is drawn from the map itself: the color of a point is the color that its piece has there at home.
"""
import math, os, sys
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.path import Path
from matplotlib.colors import to_rgb
from layouts import LAYOUTS, HERE, run, graph, distances, solution

PAPER, INK = '#F4EFE4', '#22303C'


def arc_points(c, a, n=40):
    """Points of one cell side. a = [cut, start, middle, end, sweep] as written by explore.cpp."""
    p, mid, q = np.array(a[1:4]), np.array(a[4:7]), np.array(a[7:10]); v = p-c; w = np.array([-v[1], v[0], 0])
    sw = a[10]; f = lambda t: c+math.cos(t)*v+math.sin(t)*w
    if np.linalg.norm(f(sw/2)-mid) > 1e-6: sw = -sw
    return np.array([f(t) for t in np.linspace(0, sw, n)])


def outlines(m):
    """For every piece: list of closed outlines, and list of (cut, points) sides."""
    out = []
    for p in m['pieces']:
        polys, sides = [], []
        for cell in p['cells']:
            S = [(a[0], arc_points(np.array(m['cuts'][a[0]][:3]), a)) for a in cell]
            polys.append(np.vstack([x[:, :2] for _, x in S])); sides += S
        # a side between two cells of one piece is not an edge of the piece
        keep = [(k, x) for k, x in sides if sum(np.linalg.norm(x[20]-y[20]) < 1e-6 or np.linalg.norm(x[19]-y[20]) < 1e-6 for _, y in sides) == 1]
        out.append((polys, keep))
    return out


def raster(m, state, art, box, px):
    """Color picture of one position. art(x, y, piece) gives colors at home."""
    x0, x1, y0, y1 = box; W = int((x1-x0)*px); H = int((y1-y0)*px)
    X, Y = np.meshgrid(x0+(np.arange(W)+.5)/px, y1-(np.arange(H)+.5)/px); img = np.zeros((H, W, 4)); O = outlines(m); lines = []
    for i, p in enumerate(m['pieces']):
        if not p['moving']: continue
        M = np.array(m['poses'][state[i]]).reshape(3, 3); polys, sides = O[i]
        x, y = X-M[0, 2], Y-M[1, 2]; hx, hy = M[0, 0]*x+M[1, 0]*y, M[0, 1]*x+M[1, 1]*y
        inside = np.zeros(X.shape, bool)
        for poly in polys: inside |= Path(poly).contains_points(np.c_[hx.ravel(), hy.ravel()]).reshape(X.shape)
        img[inside, :3] = art(hx[inside], hy[inside], i); img[inside, 3] = 1
        lines += [(M@np.vstack([s[:, :2].T, np.ones(len(s))]))[:2] for _, s in sides]
    return img, lines


def flat_pair(name, m, start, art, plate, file, px=420, gap=.035, pad=.28, deco=None, width=None):
    cuts = LAYOUTS[name]['cuts']; r = cuts[0][2]
    box = (min(c[0] for c in cuts)-r-pad, max(c[0] for c in cuts)+r+pad, min(c[1] for c in cuts)-r-pad, max(c[1] for c in cuts)+r+pad)
    w, h = box[1]-box[0], box[3]-box[2]; sep = .55
    fig = plt.figure(figsize=((2*w+sep+.5)*1.9, (h+.5)*1.9), facecolor=PAPER); ax = fig.add_axes([0, 0, 1, 1]); ax.set_facecolor(PAPER)
    for k, st in enumerate((m['states'][start], m['states'][0])):
        dx = k*(w+sep); ax.add_patch(matplotlib.patches.FancyBboxPatch((box[0]+dx+.12, box[2]+.12), w-.24, h-.24, boxstyle='round,pad=0,rounding_size=.28', fc=plate, ec='none', zorder=0))
        img, lines = raster(m, st, art, box, px); ax.imshow(img, extent=(box[0]+dx, box[1]+dx, box[2], box[3]), zorder=2, interpolation='antialiased')
        for l in lines: ax.plot(l[0]+dx, l[1], color=INK, lw=gap*72*1.9, solid_capstyle='round', zorder=3)
        if deco: deco(ax, dx)
    # a plain arrow between the two
    cx, cy = box[1]+sep/2, (box[2]+box[3])/2
    ax.annotate('', xy=(cx+.3, cy), xytext=(cx-.3, cy), arrowprops=dict(arrowstyle='-|>,head_width=.55,head_length=.8', lw=7, color=INK), zorder=5)
    ax.set_xlim(box[0]-.25, box[1]+w+sep+.25); ax.set_ylim(box[2]-.25, box[3]+.25); ax.set_aspect('equal'); ax.axis('off')
    fig.savefig(os.path.join(HERE, 'pictures', file), dpi=110, facecolor=PAPER); plt.close(fig)


def rgb(*c): return np.array([to_rgb(x) for x in c])


def rings_art(cuts, colors, base, band=.11, order=None):
    B = np.array(to_rgb(base)); C = rgb(*colors); D = np.array([c[:2] for c in cuts]); R = np.array([c[2] for c in cuts])
    def art(x, y, piece):
        out = np.tile(B, (len(x), 1))
        for k in (order or range(len(cuts))):
            d = np.hypot(x-D[k, 0], y-D[k, 1]); on = (d < R[k]+1e-9) & (d > R[k]-band); out[on] = C[k]
        return out
    return art


def paint(base, *shapes):
    """Later shapes cover earlier ones. A shape is (color, polygon points) or (color, center, radius)."""
    def art(x, y, piece):
        out = np.tile(to_rgb(base), (len(x), 1)); P = np.c_[x, y]
        for s in shapes:
            on = np.hypot(x-s[1][0], y-s[1][1]) < s[2] if len(s) == 3 else Path(np.array(s[1])).contains_points(P); out[on] = to_rgb(s[0])
        return out
    return art


def box4(x0, x1, y0, y1): return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]


def heart(cx, cy, w, h, n=400):
    t = np.linspace(0, 2*np.pi, n); x = 16*np.sin(t)**3; y = 13*np.cos(t)-5*np.cos(2*t)-2*np.cos(3*t)-np.cos(4*t)
    return np.c_[cx+x/32*w, cy+(y+2.5)/29*h]


ART = {
    'heart': paint('#FBF3E4', ('#D7263D', heart(.5, -.37, 1.9, 2.0))),
    'house': paint('#CFE8F3', ('#F2C14E', box4(-.36, 1.36, -.36, 1.28)), ('#C8402F', [(-.42, 1.22), (1.42, 1.22), (.5, 2.40)]),
                   ('#6B3E26', box4(.27, .73, -.36, .38)), ('#F7E9B0', (.63, .02), .045),
                   ('#FFFFFF', box4(-.2, .2, .55, 1.0)), ('#2F6690', box4(-.15, .15, .6, .95)), ('#FFFFFF', box4(.8, 1.2, .55, 1.0)), ('#2F6690', box4(.85, 1.15, .6, .95)),
                   ('#FFFFFF', (.5, 1.52), .2), ('#2F6690', (.5, 1.52), .145)),
}


def looks(m, art, step=.03):
    """Positions that look the same get one number. Returns the number of every position."""
    O = outlines(m); home = []
    for i, p in enumerate(m['pieces']):
        P = np.vstack([q for q in O[i][0]]); lo, hi = P.min(0), P.max(0)
        X, Y = np.meshgrid(np.arange(lo[0], hi[0], .01), np.arange(lo[1], hi[1], .01)); Q = np.c_[X.ravel(), Y.ravel()]
        on = np.zeros(len(Q), bool)
        for q in O[i][0]: on |= Path(q).contains_points(Q)
        Q = Q[on]; home.append((Q, art(Q[:, 0], Q[:, 1], i)))
    seen, ids = {}, {}
    def look(i, ps):
        if (i, ps) not in ids:
            # total, first and second moments of each color channel over the piece where it lies now
            M = np.array(m['poses'][ps]).reshape(3, 3); Q, C = home[i]; X = np.c_[Q, np.ones(len(Q))]@M.T; f = np.c_[np.ones(len(Q)), C]
            v = np.concatenate([(f*w[:, None]).mean(0) for w in (np.ones(len(Q)), X[:, 0], X[:, 1], X[:, 0]**2, X[:, 1]**2, X[:, 0]*X[:, 1])])
            for k, u in seen.items():
                if np.abs(u-v).max() < 6e-3: ids[i, ps] = k; break
            else: seen[len(seen)] = v; ids[i, ps] = len(seen)-1
        return ids[i, ps]
    mv = [i for i, p in enumerate(m['pieces']) if p['moving']]; num = {}
    return [num.setdefault(tuple(sorted(look(i, s[i]) for i in mv)), len(num)) for s in m['states']]


def solve(name, start=None, pick=None):
    """Map, distances to any position that looks solved, and a start: given, or the farthest stop (or as pick says)."""
    L = LAYOUTS[name]; r, m = run(True, **L); A = graph(m)
    look = looks(m, ART[name]) if name in ART and L.get('paint') is None and L['kind'] == 'flat' else m['shape'] if L.get('paint') == {} else None
    goals = [i for i, k in enumerate(look) if k == look[0]] if look else [0]
    d = distances(A, goals); far = [i for i in d if m['stop'][i]]
    return r, m, A, d, goals, far, look


def three_arms_art():
    cuts = LAYOUTS['three_arms']['cuts']; D = np.array([c[:2] for c in cuts]); r = cuts[0][2]
    pale, full = rgb('#F6B8A8', '#F8E3A0', '#A9D3E6'), rgb('#D7263D', '#E8A200', '#1B6CA8')
    def art(x, y, piece):
        d = np.hypot(x[:, None]-D[:, 0], y[:, None]-D[:, 1]); inside = d < r; k = np.argmin(d, 1); out = np.tile(to_rgb('#FBF3E4'), (len(x), 1)); arm = (k-1)//2
        out[k > 0] = pale[arm[k > 0]]; leaf = inside.sum(1) == 2; b = np.array([np.flatnonzero(q).max() if q.any() else 0 for q in inside])
        out[leaf] = full[(b[leaf]-1)//2]
        # an eye and a tail line make each leaf a fish
        lo = np.array([np.flatnonzero(q).min() if q.any() else 0 for q in inside]); mid = (D[b]+D[lo])/2; u = D[b]-D[lo]; n = np.linalg.norm(u, axis=1); u = u/np.where(n, n, 1)[:, None]
        v = np.c_[-u[:, 1], u[:, 0]]; g = np.c_[x, y]-mid; s, t = (g*v).sum(1), (g*u).sum(1)
        h = np.hypot(s-.25, t); out[leaf & (h < .075)] = 1; out[leaf & (h < .038)] = to_rgb(INK)
        out[leaf & (np.abs(s+.27+.9*np.abs(t)) < .022) & (s < -.2)] = 1; out[leaf & (np.abs(np.hypot(s-.02, t)-.17) < .018) & (s > .08)] = 1
        return out
    return art


ART['three_arms'] = three_arms_art()


# ---------------------------------------------------------------- round bodies

class Round:
    """An egg or a ball, drawn point by point. A turned piece keeps its own shape, so it sticks out where it does not belong."""
    def __init__(self, m, egg):
        self.m = m; A = np.array([c[:3] for c in m['cuts']]); self.A, self.h = A, np.cos([c[3] for c in m['cuts']]); self.egg = egg
        view = A.sum(0); view /= np.linalg.norm(view); up = A[2]-A[3] if egg else A[0]; up = up-(up@view)*view; up /= np.linalg.norm(up); self.B = np.array([np.cross(up, view), up, view])
        a = np.linspace(-1, 1, 2001); lo, hi = np.zeros_like(a), np.full_like(a, 2.)    # radius for each height over length
        for _ in range(50):
            t = (lo+hi)/2; u = t*a; s2 = t*t*(1-a*a); out = ((u/1.3)**2+s2/(.97-.17*u)**2 if egg else t*t/1.44) > 1; hi = np.where(out, t, hi); lo = np.where(out, lo, t)
        self.a, self.rad = a, t; self.sig = []
        for p in m['pieces']:       # on which side of each cut the piece lies, read from the middles of its sides
            c = p['cells'][0]; s = []
            for k in range(len(A)):
                f = [np.dot(A[k], q[4:7])-self.h[k] for q in c if q[0] != k]; g = max(f, key=abs) if f else 0; s.append(g > 0)
            self.sig.append(tuple(s))

    def home(self, D):
        """Radius and paint for home directions D."""
        u = D@self.B[1]; r = np.interp(u, self.a, self.rad); y = u*r
        if not self.egg: return r, rgb('#E4572E', '#F3C13A', '#2E86AB')[np.argmax(D@self.A.T, 1)]
        C = np.tile(to_rgb('#FFF6E5'), (len(D), 1))
        for lo, hi, c in ((-.62, -.40, '#2E86AB'), (-.30, -.20, '#F3C13A'), (.02, .30, '#E4572E'), (.42, .52, '#F3C13A'), (.68, .88, '#2E86AB')): C[(y > lo) & (y < hi)] = to_rgb(c)
        return r, C

    def draw(self, state, px=300, nb=1400, step=.006):
        m = self.m; na = 2*nb
        b = (np.arange(nb)+.5)/nb*np.pi; a = (np.arange(na)+.5)/na*2*np.pi; sb = np.sin(b)
        V = np.stack([np.outer(sb, np.cos(a)), np.outer(np.cos(b), np.ones(na)), np.outer(sb, np.sin(a))], -1).reshape(-1, 3)@self.B
        rad = np.zeros(len(V)); col = np.zeros((len(V), 3)); who = np.full(len(V), -1)
        for i, p in enumerate(m['pieces']):
            M = np.array(m['poses'][state[i]]).reshape(3, 3) if p['moving'] else np.eye(3)
            H = V@M; near = np.ones(len(V), bool)
            for k, s in enumerate(self.sig[i]): near &= ((H@self.A[k]) > self.h[k]) == s
            r, C = self.home(H[near]); rad[near] = r; col[near] = C; who[near] = i
        W, Ht = int(2.6*px), int(3.0*px); X, Y = np.meshgrid((np.arange(W)+.5)/px-1.3, 1.5-(np.arange(Ht)+.5)/px)
        Z = np.full(X.shape, np.nan); hit = np.full(X.shape, -1)
        for z in np.arange(1.5, -.9, -step):
            todo = hit < 0; x, y = X[todo], Y[todo]; R = np.sqrt(x*x+y*y+z*z); bi = np.clip((np.arccos(np.clip(y/R, -1, 1))/np.pi*nb).astype(int), 0, nb-1); ai = ((np.arctan2(z, x) % (2*np.pi))/(2*np.pi)*na).astype(int) % na
            j = bi*na+ai; on = R <= rad[j]; t = np.where(todo.ravel())[0][on]; Z.ravel()[t] = z; hit.ravel()[t] = j[on]
        on = hit >= 0; img = np.zeros(X.shape+(4,)); j = hit[on]; R = np.sqrt(X[on]**2+Y[on]**2+Z[on]**2); c = col[j].copy(); wall = R < rad[j]-.03; c[wall] = to_rgb('#E9A93A')
        from scipy.ndimage import gaussian_filter
        z = np.where(on, Z, 0); w = gaussian_filter(on.astype(float), 3); g = gaussian_filter(z, 3)/np.maximum(w, 1e-3); gy, gx = np.gradient(g, 1/px)
        N = np.stack([-gx, gy, np.ones_like(g)], -1); N = N if self.egg else np.stack([X, Y, np.sqrt(np.maximum(0, 1.44-X**2-Y**2))], -1); N /= np.linalg.norm(N, axis=-1, keepdims=True); light = (N@np.array([-.45, .55, .70]))[on]
        c *= (np.where(light > .62, 1., np.where(light > .3, .90, .76)) if self.egg else np.where(light > .25, 1., .86))[:, None]; img[on, :3] = np.clip(c, 0, 1); img[on, 3] = 1
        # dark lines between pieces and around the whole
        I = np.where(on, who[np.maximum(hit, 0)], -9); E = np.zeros(X.shape, bool)
        E[:, 1:] |= I[:, 1:] != I[:, :-1]; E[1:] |= I[1:] != I[:-1]; J = np.where(on, Z, -2); E[:, 1:] |= np.abs(np.diff(J, axis=1)) > .09; E[1:] |= np.abs(np.diff(J, axis=0)) > .09
        k = max(1, px//110); q = gaussian_filter(E.astype(float), k*.9); dark = np.clip(q/q.max()*2.6, 0, 1); img[..., :3] = img[..., :3]*(1-dark[..., None])+np.array(to_rgb(INK))*dark[..., None]; img[..., 3] = np.maximum(img[..., 3], dark)
        return img


def round_pair(m, start, file, egg, px=420):
    e = Round(m, egg); fig = plt.figure(figsize=(11, 6), facecolor='#DCE8E1'); ax = fig.add_axes([0, 0, 1, 1])
    for k, st in enumerate((m['states'][start], m['states'][0])): ax.imshow(e.draw(st, px), extent=(k*3.3-1.3, k*3.3+1.3, -1.5, 1.5), interpolation='antialiased', zorder=2)
    ax.annotate('', xy=(1.95, 0), xytext=(1.35, 0), arrowprops=dict(arrowstyle='-|>,head_width=.55,head_length=.8', lw=7, color=INK))
    ax.set_xlim(-1.5, 4.8); ax.set_ylim(-1.72, 1.72); ax.set_aspect('equal'); ax.axis('off'); fig.savefig(os.path.join(HERE, 'pictures', file), dpi=120, facecolor=fig.get_facecolor()); plt.close(fig)


def most_broken(name, m, d, far, near_top):
    """Of the stops within near_top turns of the farthest, the one whose picture differs most from the solved one."""
    top = max(d[i] for i in far); C = [i for i in far if d[i] >= top-near_top][:400]
    if LAYOUTS[name]['kind'] == 'ball': e = Round(m, name == 'egg'); H = lambda s: e.draw(m['states'][s], 24, 150, .04); C = C[:60]
    else:
        cuts = LAYOUTS[name]['cuts']; r = cuts[0][2]; box = (min(c[0] for c in cuts)-r, max(c[0] for c in cuts)+r, min(c[1] for c in cuts)-r, max(c[1] for c in cuts)+r); H = lambda s: raster(m, m['states'][s], ART[name], box, 24)[0]
    home = H(0); return max(C, key=lambda s: np.abs(H(s)-home).sum())


if __name__ == '__main__':
    PLATE = dict(heart='#3D5A80', house='#4F7F52', three_arms='#2F5D62')
    for name in sys.argv[1:] or LAYOUTS:
        r, m, A, d, goals, far, look = solve(name); top = max(d[i] for i in far)
        C = [i for i in far if m['open'][i] == 7] if name == 'three_arms' else far      # the fish start with every disc whole
        # the ball starts with every cap whole and all three petals in wrong places
        if name == 'three_colors': C = [i for i in far if m['open'][i] == 3 and d[i] == 7]
        s = most_broken(name, m, d, C, 1 if name != 'egg' else 3)
        if LAYOUTS[name]['kind'] == 'flat': flat_pair(name, m, s, ART[name], PLATE[name], name+'.png', px=420 if name != 'three_arms' else 300)
        else: round_pair(m, s, name+'.png', name == 'egg')
        print(name, 'positions', r['positions'], 'different to the eye', len({look[i] for i in far}) if look else len(far), 'farthest', top, 'start', s, 'is', d[s], 'turns away:', solution(m, A, d, s)[0], flush=True)
