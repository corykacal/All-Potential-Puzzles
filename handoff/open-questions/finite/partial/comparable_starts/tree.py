"""Case trees proving that every plane of an order compares some given pair."""
import sys
sys.setrecursionlimit(10000)
def rel(rows):
    n = len(rows)
    return {(x, y) for x in range(n) for y in range(n) if rows[x] >> y & 1}
def bars(rows):
    n = len(rows); lt = rel(rows); out = set()
    for x in range(n):
        for y in range(n):
            if x != y and (x, y) not in lt and (y, x) not in lt and any(
                    (x, u) in lt and (y, u) in lt or (u, x) in lt and (u, y) in lt for u in range(n)):
                out.add((x, y))
    return out
def minima(rows):
    return [x for x in range(len(rows)) if not any(r >> x & 1 for r in rows)]
def propagate(known, queue, lt, bar, n):
    """known: fact -> reason. Return a clash or None."""
    while queue:
        f, why = queue.pop(0)
        if f in known: continue
        k, x, y = f
        known[f] = why; order.append(f)
        if (k, y, x) in known: return f
        if (x, y) in bar: queue.append(((1-k, y, x), ('flip', k, x, y)))
        for z in range(n):
            if (k, y, z) in known: queue.append(((k, x, z), ('trans', k, x, y, z)))
            if (k, z, x) in known: queue.append(((k, z, y), ('trans', k, z, x, y)))
    return None
order = []
def prove(rows, extra):
    n = len(rows); lt = rel(rows); bar = bars(rows) | set(extra)
    def go(known, log, queue, depth):
        global order
        order = log[:]; start = len(log)
        clash = propagate(known, queue, lt, bar, n); log = order[:]
        new = log[start:]
        if clash:
            t = ('clash',)+clash; k, x, y = clash; used = {clash, (k, y, x)}
        else:
            # pick a split by looking ahead
            best = None
            for k in (0, 1):
                for x in range(n):
                    for y in range(x+1, n):
                        if (k, x, y) in known or (k, y, x) in known: continue
                        if (x, y) not in bar and (y, x) not in bar: continue
                        s = []
                        for f in ((k, x, y), (k, y, x)):
                            kk = dict(known); order = log[:]
                            c = propagate(kk, [(f, None)], lt, bar, n)
                            s.append(1000 if c else len(kk)-len(known))
                        v = min(s)*3+max(s)
                        if best is None or v > best[0]: best = (v, k, x, y)
            if best is None: return None
            _, k, x, y = best
            a = go(dict(known), log[:], [((k, x, y), ('case',))], depth+1)
            if a is None: return None
            if (k, x, y) not in a[1]: t, used = a
            else:
                b = go(dict(known), log[:], [((k, y, x), ('case',))], depth+1)
                if b is None: return None
                if (k, y, x) not in b[1]: t, used = b
                else:
                    t = ('split', k, x, y, a[0], b[0]); used = (a[1]-{(k, x, y)}) | (b[1]-{(k, y, x)})
        for f in reversed(new):
            if f not in used or known[f][0] == 'case': continue
            used = used-{f}; why = known[f]
            t = why+(t,)
            if why[0] == 'flip': used |= {why[1:]}
            if why[0] == 'trans': _, k, x, y, z = why; used |= {(k, x, y), (k, y, z)}
        return t, used
    r = go({}, [], [((k, x, y), ('old', k, x, y)) for k in (0, 1) for x, y in sorted(lt)], 0)
    if r is None: return None
    assert not r[1], r[1]
    return r[0]
def size(t): return 1+sum(size(s) for s in t if isinstance(s, tuple))
def show(t):
    b = lambda k: 'true' if k == 0 else 'false'
    out = []
    def rec(t):
        out.append('(.'+t[0]+' '+b(t[1])+' '+' '.join(map(str, [a for a in t[2:] if not isinstance(a, tuple)])))
        for s in t[2:]:
            if isinstance(s, tuple): out.append(' '); rec(s)
        out.append(')')
    rec(t); return ''.join(out)
if __name__ == '__main__':
    for line in sys.stdin:
        w = line.split(); rows = [int(v, 16) for v in w[1:]]
        m = minima(rows); ex = [(a, b) for a in m for b in m if a != b]
        t = prove(rows, ex)
        # which single ordered pairs are forced
        one = [p for p in ex if prove(rows, [p])]
        print(line.strip(), 'size', size(t) if t else None, 'forced', one, [size(prove(rows, [p])) for p in one])
