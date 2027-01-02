#!/usr/bin/env python3
"""Rules on switches made from bars that can only collide in pairs.

A machine is a list of bars.  Bar i has positions 0 .. sizes[i]-1 on its own straight track.  The first len(cuts)
bars are visible and read off (0) below cuts[i] and on (1) from cuts[i] upward.  The other bars are hidden.
studs[i, j], with i < j, is the set of pairs (position of i, position of j) that collide.  A pose is legal when no
pair of bars collides.  A step moves one bar by one position.

Constructors, with the notes that prove them:

  arrow_chain(k), comb(k)     at least one of k inputs is on, no hidden bar          research/bars/or_bars.md
  glue(A, x, B, y, z)         two such locks joined along one bar                    research/bars/or_bars.md
  seven_bars(), short_lock(k) the same rule with fewer off positions from seven bars on
  press(k)                    the same rule for two-position inputs, ceil(2k/3) hidden bars
  three_bars(allowed)         any rule on three bits with tracks 1|1, 2|2, 2|2        research/bars/two_fit.md
  four_bars(allowed)          any rule on four bits with four tracks 2|2
  clause_machine(n, clauses)  any rule on n bits, given as clauses                   research/bars/three_positions.md
  rule_machine(n, allowed)    the same, given as the set of allowed settings
  constraint_logic(...)       AND/OR constraint graphs with at most three positions per bar
  constraint_bars(...)        the same graphs with one bar per edge, at most four positions and no hidden bar
  cam_bank_rail()             the six-flip rule of the Cam Bank with one five-position bar   research/bars/idle_loop.md

Run  python -B lab/pair_gates.py --help  for windows that can be drawn and played on paper.
"""
import argparse
from base64 import b85decode
from itertools import combinations, permutations, product
from zlib import decompress


class Machine:
    def __init__(self, sizes, cuts, studs, names=None):
        self.sizes, self.cuts = list(sizes), list(cuts)
        self.studs = {pair: set(cells) for pair, cells in studs.items() if cells}
        self.names = list(names) if names else [f"b{i}" for i in range(len(self.sizes))]

    def add(self, i, a, j, b):
        """Make position a of bar i collide with position b of bar j."""
        if i > j:
            i, a, j, b = j, b, i, a
        self.studs.setdefault((i, j), set()).add((a, b))

    def stud_count(self):
        return sum(map(len, self.studs.values()))


# ---------------------------------------------------------------- at least one of k

def chain_states(n):
    """Off states of the n bars of an arrow chain, from the bottom of the track to the top."""
    return [(["S"] if i >= 3 else []) + (["L"] if i >= 2 else []) + (["R"] if i < n else [])
            for i in range(1, n + 1)]


def _chain_rules(machine, bars, states):
    for i in range(len(bars) - 1):
        machine.add(bars[i], states[i].index("R"), bars[i + 1], states[i + 1].index("L"))
    for i in range(len(bars) - 2):
        machine.add(bars[i], states[i].index("R"), bars[i + 2], states[i + 2].index("S"))


def arrow_chain(k):
    """At least one of k >= 2 bars is on.  At most four positions per bar, 4k-4 positions and 2k-3 studs in all."""
    if k < 2:
        raise ValueError("an arrow chain needs at least two bars")
    states = chain_states(k)
    machine = Machine([len(s) + 1 for s in states], [len(s) for s in states], {}, [f"x{i + 1}" for i in range(k)])
    _chain_rules(machine, list(range(k)), states)
    return machine


def seven_bars():
    """At least one of seven bars is on, with 16 off positions where the chain has 17.  Found by a search."""
    return Machine([3, 3, 3, 3, 3, 4, 4], [2, 2, 2, 2, 2, 3, 3], {
        (0, 1): [(0, 0)], (0, 3): [(0, 0)], (0, 5): [(1, 1)], (0, 6): [(1, 0)], (1, 2): [(0, 0)], (1, 6): [(1, 2)],
        (2, 4): [(0, 0)], (2, 5): [(1, 2)], (3, 4): [(1, 0)], (3, 5): [(0, 0)], (3, 6): [(1, 0)], (4, 5): [(1, 0)],
        (4, 6): [(1, 1)]}, [f"x{i + 1}" for i in range(7)])


def glue(first, x, second, y, z):
    """Glue two locks along bar x of the first and bar y of the second.  One on position per bar, without studs.

    Bar x gets the off positions of y above its own.  Bar z of the second lock gets a new bottom position that collides with
    whatever the top off position of x collides with.  The result is exact when for every bar e of the second lock some legal
    pose with only e on has y or z at its bottom."""
    for m in (first, second):
        if any(s != c + 1 for s, c in zip(m.sizes, m.cuts)) or any(
                a >= m.cuts[i] or b >= m.cuts[j] for (i, j), cells in m.studs.items() for a, b in cells):
            raise ValueError("glue needs one on position per bar and no stud on it")
    low = first.cuts[x]
    place, cuts = {y: x}, list(first.cuts)
    cuts[x] += second.cuts[y]
    for i, c in enumerate(second.cuts):
        if i != y:
            place[i] = len(cuts)
            cuts.append(c + (i == z))
    machine = Machine([c + 1 for c in cuts], cuts, first.studs, [f"x{i + 1}" for i in range(len(cuts))])
    for (i, j), cells in first.studs.items():
        for a, b in cells:
            if (i, a) == (x, low - 1):
                machine.add(j, b, place[z], 0)
            if (j, b) == (x, low - 1):
                machine.add(i, a, place[z], 0)
    for (i, j), cells in second.studs.items():
        for a, b in cells:
            machine.add(place[i], a + (low if i == y else i == z), place[j], b + (low if j == y else j == z))
    return machine


def short_lock(k):
    """At least one of k bars is on, with 3k-4-(k-1)//6 off positions and at most five positions per bar."""
    if k < 7:
        return arrow_chain(k)
    machine, end = seven_bars(), 2
    for _ in range((k - 1) // 6 - 1):
        machine, end = glue(machine, end, seven_bars(), 0, 1), len(machine.cuts) + 1
    for _ in range((k - 1) % 6):
        machine, end = glue(machine, end, arrow_chain(2), 0, 1), len(machine.cuts)
    return machine


def comb(k):
    """The same rule and the same totals, with one long bar z and k-1 bars of at most three positions."""
    if k < 2:
        raise ValueError("a comb needs at least two bars")
    machine = Machine([2] + [3] * (k - 2) + [k], [1] + [2] * (k - 2) + [k - 1], {},
                      [f"y{i + 1}" for i in range(k - 1)] + ["z"])
    for i in range(k - 1):
        top = 0 if i == 0 else 1
        machine.add(i, top, k - 1, i)
        if i + 2 < k:
            machine.add(i, top, i + 1, 0)
    return machine


def press(k):
    """At least one of k >= 3 two-position inputs is on, with ceil(2k/3) hidden bars of at most six positions."""
    if k < 3:
        raise ValueError("two inputs need no hidden bar")
    pairs = k // 3
    long_bars = k - pairs
    first, second = (long_bars + 1) // 2, long_bars // 2
    tracks = []
    for size in (first, second):
        tracks += [(["P"] if i < pairs else []) + ["E"] + s + ["N"] for i, s in enumerate(chain_states(size))]
    machine = Machine([2] * k + [len(t) for t in tracks], [1] * k, {},
                      [f"x{i + 1}" for i in range(k)] + [f"h{i + 1}" for i in range(long_bars)])
    _chain_rules(machine, list(range(k, k + first)), tracks[:first])
    _chain_rules(machine, list(range(k + first, k + long_bars)), tracks[first:])
    for i in range(first):
        for j in range(first, long_bars):
            machine.add(k + i, tracks[i].index("E"), k + j, tracks[j].index("E"))
    for i in range(long_bars):                       # input i lets long bar i go up to N
        machine.add(i, 0, k + i, len(tracks[i]) - 1)
    for g in range(pairs):                           # input long_bars + g lets one bar of each half go down to P
        machine.add(long_bars + g, 0, k + g, 0)
        machine.add(long_bars + g, 0, k + first + g, 0)
    return machine


# ---------------------------------------------------------------- fixed kits for three and four bits

def _unpack(word, sizes, cuts, names):
    machine = Machine(sizes, cuts, {}, names)
    for i, j in combinations(range(len(sizes)), 2):
        for a in range(sizes[i]):
            for b in range(sizes[j]):
                if word & 1:
                    machine.add(i, a, j, b)
                word >>= 1
    return machine


def _mask(n, allowed):
    settings = {v: i for i, v in enumerate(product((0, 1), repeat=n))}
    return sum(1 << settings[tuple(v)] for v in set(map(tuple, allowed)))


def three_bars(allowed):
    """A machine for any set of allowed settings of three bits.  The tracks are always 1|1, 2|2 and 2|2."""
    table, m = decompress(b85decode(_THREE)), _mask(3, allowed)
    return _unpack(int.from_bytes(table[4 * m:4 * m + 4], "big"), (2, 4, 4), (1, 2, 2), "xyz")


SYMMETRIES = [(p, f) for p in permutations(range(4)) for f in product((0, 1), repeat=4)]


def four_bar_classes():
    """The least mask of each class of rules on four bits under permuting and reversing bars, in increasing order."""
    images = []
    for p, f in SYMMETRIES:
        where = [sum((v[p[i]] ^ f[i]) << 3 - i for i in range(4)) for v in product((0, 1), repeat=4)]
        images.append([[sum(1 << where[8 * h + b] for b in range(8) if byte >> b & 1) for byte in range(256)]
                       for h in (0, 1)])
    seen, least = bytearray(1 << 16), []
    for m in range(1 << 16):
        if not seen[m]:
            least.append(m)
            for low, high in images:
                seen[low[m & 255] | high[m >> 8]] = 1
    return least


def four_bars(allowed, _cache=[]):
    """A machine for any set of allowed settings of four bits.  All four tracks are 2|2."""
    if not _cache:
        _cache.append({m: i for i, m in enumerate(four_bar_classes())})
    table, allowed = decompress(b85decode(_FOUR)), set(map(tuple, allowed))
    for p, f in SYMMETRIES:
        m = _mask(4, [tuple(v[p[i]] ^ f[i] for i in range(4)) for v in allowed])
        if m in _cache[0]:
            break
    at = 12 * _cache[0][m]
    plain = _unpack(int.from_bytes(table[at:at + 12], "big"), (4,) * 4, (2,) * 4, None)
    machine = Machine((4,) * 4, (2,) * 4, {}, "wxyz")
    for (i, j), cells in plain.studs.items():
        for a, b in cells:
            machine.add(p[i], 3 - a if f[i] else a, p[j], 3 - b if f[j] else b)
    return machine


# ---------------------------------------------------------------- any rule on n bits

def clause_machine(n, clauses):
    """A rule on n >= 2 bits as a list of clauses.  The literal i+1 asks for bit i on and -(i+1) asks for bit i off.

    Visible bars have two positions.  A clause of width w >= 3 gets its own ceil(2w/3) hidden bars."""
    machine = Machine([2] * n, [1] * n, {}, [f"x{i + 1}" for i in range(n)])
    for number, clause in enumerate(clauses, 1):
        bits = [abs(c) - 1 for c in clause]
        false = [0 if c > 0 else 1 for c in clause]
        if not clause or len(set(bits)) != len(bits):
            raise ValueError("a clause needs at least one literal and distinct bits")
        if len(bits) == 1:
            other = 0 if bits[0] else 1
            for b in (0, 1):
                machine.add(bits[0], false[0], other, b)
        elif len(bits) == 2:
            machine.add(bits[0], false[0], bits[1], false[1])
        else:
            gate, base = press(len(bits)), len(machine.sizes) - len(bits)
            machine.sizes += gate.sizes[len(bits):]
            machine.names += [f"c{number}{name}" for name in gate.names[len(bits):]]
            for (i, j), cells in gate.studs.items():
                for a, b in cells:
                    if i < len(bits):                # inputs of a press are only ever blocked when they are off
                        machine.add(bits[i], false[i], base + j, b)
                    else:
                        machine.add(base + i, a, base + j, b)
    return machine


def clauses_of(n, allowed):
    """Clauses for a set of allowed settings: maximal forbidden subcubes, chosen greedily."""
    allowed = set(map(tuple, allowed))
    left = [v for v in product((0, 1), repeat=n) if v not in allowed]
    clauses = []
    while left:
        cube = list(left[0])
        for i in range(n):
            trial = cube[:i] + [None] + cube[i + 1:]
            if not any(all(c is None or c == x for c, x in zip(trial, v)) for v in allowed):
                cube = trial
        clauses.append([(-1 if c else 1) * (i + 1) for i, c in enumerate(cube) if c is not None])
        left = [v for v in left if not all(c is None or c == x for c, x in zip(cube, v))]
    return clauses


def rule_machine(n, allowed):
    """A machine for any nonempty set of allowed settings of n >= 2 bits."""
    return clause_machine(n, clauses_of(n, allowed))


def _away(edges, e, w):
    """The direction (0 or 1) in which edge e points away from its end w."""
    if w not in edges[e] or edges[e][0] == edges[e][1]:
        raise ValueError("an edge must join two different vertices, one of them this one")
    return 1 if edges[e][0] == w else 0


def constraint_logic(edges, ands, ors):
    """Constraint logic on a loopless graph.  edges[e] = (u, v).  Position 0 of bar e points to u and 1 points to v.

    ands[w] = (blue, red, red) needs the blue edge or both red edges to point to w.
    ors[w] = (x, y, z) needs at least one of its three edges to point to w.  It adds two hidden bars of three positions."""
    machine = Machine([2] * len(edges), [1] * len(edges), {}, [f"e{i}" for i in range(len(edges))])
    for w, (blue, *reds) in ands.items():
        for red in reds:
            machine.add(blue, _away(edges, blue, w), red, _away(edges, red, w))
    for w, (x, y, z) in ors.items():
        s, t = len(machine.sizes), len(machine.sizes) + 1
        machine.sizes += [3, 3]
        machine.names += [f"s{w}", f"t{w}"]
        machine.add(x, _away(edges, x, w), s, 0)
        machine.add(x, _away(edges, x, w), t, 0)
        machine.add(y, _away(edges, y, w), s, 2)
        machine.add(z, _away(edges, z, w), t, 2)
        machine.add(s, 1, t, 1)
    return machine


def constraint_bars(edges, ands, ors):
    """The same rule with one bar per edge.  The lower part of a track points to edges[e][0], the upper part to edges[e][1].

    Each part has one or two positions.  The positions pointing away from a vertex serve the lock at that vertex."""
    spare = {}
    for w, trio in list(ands.items()) + list(ors.items()):
        for place, e in enumerate(trio):
            spare[e, w] = 2 if w in ors and place else 1
    down = [spare[e, v] for e, (u, v) in enumerate(edges)]
    up = [spare[e, u] for e, (u, v) in enumerate(edges)]
    machine = Machine([a + b for a, b in zip(down, up)], down, {}, [f"e{i}" for i in range(len(edges))])

    def place(e, w, rank):
        """Position of bar e pointing away from w, counted from the far end, so the last rank is next to the cut."""
        return down[e] + up[e] - 1 - rank if _away(edges, e, w) else rank

    for w, (blue, *reds) in ands.items():
        for red in reds:
            machine.add(blue, place(blue, w, 0), red, place(red, w, 0))
    for w, (x, y, z) in ors.items():
        machine.add(x, place(x, w, 0), y, place(y, w, 0))
        machine.add(x, place(x, w, 0), z, place(z, w, 0))
        machine.add(y, place(y, w, 1), z, place(z, w, 1))
    return machine


def cam_bank_rail():
    """The nine settings of the Cam Bank with no cam: slider 2 gets five positions and meets the three plain sliders."""
    return Machine([2, 5, 2, 2], [1, 3, 1, 1], {(0, 1): [(0, 2), (0, 4), (1, 0)], (1, 2): [(0, 1), (1, 1), (3, 0)],
                                                (1, 3): [(1, 0), (2, 0), (4, 1)]}, "1234")


# ---------------------------------------------------------------- paper version

def windows(machine):
    """One small board per pair of bars that can collide.  Blocked cells are #.  A rule marks the cut of a visible bar."""
    out = []
    visible = len(machine.cuts)
    for i, name in enumerate(machine.names):
        if i < visible:
            off = machine.cuts[i]
            out.append(f"{name}: positions 0 to {machine.sizes[i] - 1}, off at {', '.join(map(str, range(off)))}, "
                       f"on at {', '.join(map(str, range(off, machine.sizes[i])))}")
        else:
            out.append(f"{name}: positions 0 to {machine.sizes[i] - 1}, hidden")
    for (i, j), cells in sorted(machine.studs.items()):
        out.append(f"\n{machine.names[i]} across, {machine.names[j]} up")
        for b in reversed(range(machine.sizes[j])):
            row = ""
            for a in range(machine.sizes[i]):
                if i < visible and a == machine.cuts[i]:
                    row += " |"
                row += " #" if (a, b) in cells else " ."
            out.append(f"{b:3d} {row}")
            if j < visible and b == machine.cuts[j]:
                out.append("    " + " -" * (machine.sizes[i] + (i < visible)))
    return "\n".join(out)


_THREE = (
    "c-j?{Ply~v6vn^$<81A0?MxNBftCzdnUN?MLJgb1u)AO-^d<@()|23=2|;p_MfBdyh}5_vNe;q-3M+dVmt_qEBxG~wA(uf19X;jX"
    "VN4E&5W*e=gAwt~p}W6Fe_ijZU%zr#{M+I`fN{FvUyb91E%dh}tNydNxx0h(1x}=Qb7mh#4)z>476{K7n(UY~ET(nH_{{P@YEa?n"
    "6+D>Rln0qS-FtijkCjz_a+W@c43BbwGLq*}mhJ?cE~XBXfFn7E?EFk31^oDi{V+i2sTAr-jhg|M-}r65{HO;nCQZ*K<hhTuQ=(~0"
    "a5JUMzr2Poa#%hlJ(f^E0lL(dkDkH=lw!zK<wro2bI4-_H@XOF2*-xxr*$TEW}YSBzn)bH_vB0a`*6P-&G_9E(N}L>_^SHX+dII0"
    "-^9>s;5IHkI2As)8Nerw+Rxf*@L^5G(3co3P>mo)l@ueWcsciSRH5&|F;vu2ARPg2$Y$*&+x=dfGhe4-+tmacr0lSni+8fv+HjH$"
    "sNQSMUwr?&!1l7LxG;z;Yn55@uJrj$#j;(A{Q9EipKFNtF`}e=+Y<d;JJy>4sZ5JrBUV05(ZwYciu_#}Vj*2okj_JTB>B{Q6R>uU"
    "*sg2%HKg~THh!pX;PqPqICAk5iE!I+*gND|!Pvuk*Y>~`)2%}$2ZvVfonb0Fu=1c~=>K;&Kl^eyUVDqj_i`rp_vyV`ikV{C?fEnY"
    "`|7u+jLI@vkNBS@zAF^nYlU;fZykZHRwO#aYefjzsnV19wW;>RuS5LW#Lq*ZPIIN>C7jHgFq)&$r7OQ|szn7!r2N|=s2;}>`7o=y"
    "JR}8ow%{;1A$oIORaOHQX#ZGOkZUwQzBK$i1?rH0jcLA0^W$m$sWAl!s!grim<0&=D@db8=r%|<koM_(^iBDYEfePiVcYVwr;v8R"
    "Ly=(0Ect;eg(1H|)6|WxEzf!NGOgAi1QxDg<cd<#C5iAjDelOGwr#j)37lEN)x^MA@)<)J>QJ&q=eI_h_(|eNaafi3DdHuBlk+rx"
    "g7`72Nd(1c{)r#(KhloXG5"
)

_FOUR = (
    "c-l=^Z)jZEbwBsMtCuq`FT;I1v#DIP%av@lQ&X0wjk72q!X0^5sHy78Nj~I*KRoA;aUl(Es}whw<w;u1wRT!$wiJB`MVqD|HW0it"
    "ADm^OZ*0fBcn4=)`eC=YWo$wb>SE;7Y-D9B_jjM1CNs>;(|hOMd+s^E^E<yQqF=wBJb8K%Q~YF@)3<4a44eAD>?lEu`;ww3`|7}k"
    "iJuJVH)H!sD}r5w`+JJQOi|4dKmLFe35<y_c2AJ9B&zG(0LxS__r#G=qFRHWY?H%0)e28a|AYJF$C4%c)MmH3|I{X|9UaN=7e~MR"
    "#f*@XA$wn+lq^Cxd|*?E_l*jqCizQmNxVVW+yA=X@}E?bDAXL)dHC3S5K`>E>)yp4nyG5mG5@2-LTNmSR_oi3Sd3!Wx|;d;UOX10"
    "9n!F8_lRm!e!kE~_lDEnONINf8@ilRT;H(uKUzFbnP5Dz!&-ftIN;EDt6g`nUxYsz?)ibLMXY##i;Ry@EMgvF?^p0>-o|c`>(7(s"
    "*7NfFOYw(slh&tRBw6%M%-KlGaG+{+dbAsu8Ge3C)inJ>p(ZgQ4NWYR%abE?gN8DOAIdo4M4=1)Gub3Z=jmHmW6@Ehy+=Vkc=SJ2"
    "$eCYP$M^4hKZP0wh!*nlNfMoy82-CvpyUoO$Kr$akOT+S?)TmjRgCNR`SoED;OY&IN%F^Ani>>PeV}NEYhkqDVO5WYkDDCMg<C#$"
    "cb)J*qY*H(|4{hkDHZWs`val#NRpc2pYERzECW_CMesqSGqg<god0lmUh^znq}%xo+h@R2(~<foiG~j=G`H08@bvyY>;w<$L7jGX"
    ";Ef@=4NR^h7oQ=TKrWIUqE6tn_ieDlG~rQ&To7`>!4>8kz{<Ll));;xKlCT`zL9|Qx?xwhk60piEaC+APLc<39iAfBM>L*9qAngi"
    "^!X(d_u}5Lw~&dKCX-DuPjJhKRH*m>8`|IanHe-JX(KRG9f8?(#*o(fKe$7kga{#|A7cK+D&l}E#jC>~qjo6PJ6+7Q{_EO_%OO`r"
    "hNk_xA)U#H*I3#502>y*+G8>NMar=qWMs#(3pI~U<nm}e-`$?6*1O{79qJf}5{A;c@EGn?RgL|^nl+r3{iy#~U9sz<E&9TZ-ifwN"
    "0H2bMBERJd&Csik#9iQ!b%>b5w;Ez=r`-&r=4<-}r#|tN!XL*8_U4@IaHoK^;FOtZ|3fO63zTP{`U?kmCNUH-Dl4Z;0M<v;wcat0"
    "=%;x0uOhxayzVa=*hYOYh+IwznSZS>$YkUrSDRAThdm#&0Bq2){i;qIv_o|Rx4=t?A;Y(a)iqH!)<bO(Ghu31<M!?n;!decsp}(e"
    "DXl6=0M8f+T$T?mbtttISWEn_I8{`$OjL93P+9qGZ;Km58H)-jVz@=X{G{It{P4ly7wOzN@k8Jjqb242M*siW&F3Np%y~`9NP^$Q"
    "1U!xSo#^gE6(Dffkvy}He9f?Axgo!~f41UX8NJ1;`vWC#7Zn@1{jIPTeTC?I6h;5}`2OTI@oD>vXwsND;M)*2ICQc1@~bjsH^iz}"
    "i2nFyoR+hm%O{Enc2n*Gb>$l7{|0vaDuu#5Ln-^Q$*C5dcA2l|VbT%qF!qei4b3dEDC{cYc!G+g03Ti>CGTpbU4)`Xm~K;8^I3{S"
    "6b*l+QXfTrw>CZ0f<sGRf1O6(`oM)XkI3kscy)OF!sctdm?v}yroHAZx<xP1E12OZ&~Hd3|4y&|^Km~lUL!nwi2D6;VQ0*AIWN8>"
    "41dKgtM8N}Bn5J6>-UyhcY&q!jB=yyIQMOo2xD!SU3I5~ua=m$R|<+(zSdl0GLpZ|-}>|SkY1*l^cepQMI%D7kuIWrcQv^pmF^&r"
    "v#>}c)$gIu>xbz%py8YMV{#|7mFM238ArBwML0@-hwKbZxp_p2GBRPdw;B7E<<>4sI!mXLTIkU;!VwQA1=xkc>on?a6U(>Z-OnjP"
    "SL%xcHX`#8`i(`YrTAmsLpJp}Vjg~Y%(2D0V05sKzfX)L4>7&dIaWXKF6g<S+)%89HGSbKP%2w+U!gA?$Oj(&O2l%`&MCHA55z1b"
    "uEM?RC)hDohT+u*UqfYpxBQd7483ob-{j3<Zx&%wKEwRc0Hs5PDM?Lsg|vxtTB(Bi`i?JfDkOG=9*4}J>PYPWWte#fs7>t$_i>+5"
    "cav9_=7Z1>h=atycFR1GoLZF?G#?aM5<hEmFiDpVVpD*t`#pe!ge!!~`c4^;8hWP_{rqXw?ZAiNz=arJ{p2a-q;b&?fa(y)LNfcJ"
    "Y@l?MA{+L>SAG(2*QaEyVs2CDe#3VxYT2IZJpczAu=D%i!+9xvoV*XzH-*vQ+W~4~UK9swA#cCo0nGUsEv(JTjgsuVcuEfV^ud@O"
    "Gyc;T1K%U8j=@;^x5h#v@#yS$bmr=vRxSKH9u1e|k9cYCb6=d;x~!NIaI%>Z*J>BD?-<qk`q|dxO+%NONZGvCV<w`Tv`u5KOiH7W"
    "mB*SziDv0&*DEGI2GbWr#Qf~u+vLKw8apZ?+S(4q2)4<~(Le6}cPKPZ*=zI#_ipElN1}D8I-#P+yECBM6&;O-{Ai0OkJB<=G*-Nd"
    "b%Qj(y0?II_|Kt`hdJN-!MvDmO(Rn;p*z?y$U7keHM4gGIz%8DQM8Kd34i_N<J@~^Gsv7s=o-AgPxe>@d#u~u+gw`ydHd2Rs*TR6"
    "AN+3A+#H`>BcaEiO%YzPWjKDZ%ldn%J&bO6`H|JxVa}2<{@28s=EUzMl$UyrMuE)N(E?^^m9z^oi0AQXD#SIjs%qebMWpAFTTapK"
    "pp=!}b<1W+1MyJlp9LoQ&GXaYo!2g%Z;!WHa)W;|`6DqSk<am7^M2A=KfyKy3<3HP^v~SXs761*d&<>xWT*ipfoHkSmx|^Y@;w|G"
    "!u(i4myHoB^D-X*|09($4vBl*+kG#zFP}w7Yn%<T#r%T%bk$&;N@$`5Oj>n3zBfT$N)$;fx@AwlgjK-ZjkrL!hvyuW#6`y}LZ7%b"
    "lyT$Bb1!3_ssOO(uNub6-4*rM$4UjS=B#^V3Nv04w_JgUs%*k}y@C0$yPm!V769fOYN4mL5zC^|I*FF8oy{VH{ppkR&L%1zF^t=7"
    "`U{Fe(0d~^!a{hc__EW3pr=2EcRBoQf+QrbBNJhEajxx479OjBjqm45#<mcJZ2Kq$h!~Y&W#i*UzK2Ddpsu7Fbl(<pawBs^`{L=i"
    "=S!dHgES6YaE@e_sxq-CM0K(%W>W@G3L?!zaF^4c^4w`ymRdDR%B<IZTbSSBuAp}O`FtwBzDkuQypH#@y8`wE9RW>?q+jrC8!d%{"
    "-Rl}%JUw$HdENmD$Ixf<NQYwQj?ywu)wGyiD+2Kcp5Ns7_M7nY1v<JwOUX9;ZMev!+ySq!S1@q&I$cZZl!Pgo<u<_nDT_vShC8ou"
    "2zp7qsQ5EQN0#qBGb(5{nuyJ*d?P?UK%~<Ibi>2qFx~>uHE9<SM}|8YP(b#u6{WaEA-bV`);f!bqIosT4G!9L69kw-sIj;A9iO^A"
    "^n%Q-xN$|@9E}R!)R5LC3z3b=M42>J*w|H8nF}N!nz|asmn3Y7{1Ng8_Q$ogZ7P8d2|cbd61xfC5r<Tn(nk2VlrQu|2wvP2-7J@Z"
    "kAo@5O~xXLQ)qn&JapSK^-T^PNz?~ghd3BaK~0o&F6KlU1MN~K(&qVsULqWj6PzuuBC_qJ#zebq2Ru5eZypjRn-nD{HT7@WReGkd"
    "y<~bxjY(=fC-dxbS0>YBPLKP8`hQ)j`jNhq<V(-3kQs=aglH#=17Jf7x<@^*7qDTnKtp5B1~f*W$QGn)xf|%*g(={bp-v-j<~%rw"
    "Yvg-!tN@EV12KFP{Fg&=B3E=n;NX~Kz|&NI13Y7sGGRLBs|~CRQ3rnc*f*9Ut{Ra;u9fK)tj`gnmla`Qi(28J-u$}QR{?Zy&<KVy"
    "`g&O@I-5bJCWudr6SCKVRC>$=79Ug?jy{;zj-Zo3`3tOTO2k}2+Jv-5>-aus#Uraw@w0ng$CV>c?C*tBm8J{OReJP!*9A@VfVy;a"
    "wk2(;^A(|sr58}jW$sW&9hp>ThZ6Q}dKs<Bg*aoJbkbG-VhC$-u{p9Ck#(|2T%!Qqv~}jvs1wb0Z;2EXNuvmzS*0~z%fleFx!7RJ"
    "5(fII0RP}5V37*(Q_-|u2^GQM;H2gS0T@B)o(2LA>?{88_whLKbwphpP?bU?A6Hr{tH%EQpGG6zE*ja}yO=e3Y_r*FW;f>+R>*#z"
    "ma}i@&vs>doaextzn}jV_r{D|i2R5%bdo0RNVL3s_Ki&_>J)%EEjGDnSI1R0$w;<wjb)?kB!8}Jq094;_jMSDyrwr$P3`YCn~^Hv"
    "PZ;=}rj^fDtU{HN0|pXA#xA2XG~-+!TCw4V@E=4qK<QcAFgX}bJe4HaOO9u`SgSINWJqP8nlx8h(zC5k&{`FhgG1Q=0kxwF<p"
)

def main():
    parser = argparse.ArgumentParser(description="Print the windows of a machine whose bars only collide in pairs.")
    parser.add_argument("--chain", type=int, metavar="K", help="at least one of K bars on, no hidden bar")
    parser.add_argument("--comb", type=int, metavar="K", help="the same rule with one long bar")
    parser.add_argument("--short", type=int, metavar="K", help="the same rule with fewer positions from seven bars on")
    parser.add_argument("--press", type=int, metavar="K", help="the same rule with two-position inputs and hidden bars")
    parser.add_argument("--cam-bank", action="store_true", help="the Cam Bank rule with one long bar and no cam")
    parser.add_argument("--allow", nargs="+", metavar="SETTING",
                        help="allowed settings such as 011 101 110 (kits for three or four bits, clauses otherwise)")
    args = parser.parse_args()
    if args.comb:
        machine = comb(args.comb)
    elif args.short:
        machine = short_lock(args.short)
    elif args.press:
        machine = press(args.press)
    elif args.cam_bank:
        machine = cam_bank_rail()
    elif args.allow:
        allowed = [tuple(map(int, word)) for word in args.allow]
        n = len(allowed[0])
        if n < 2 or any(len(v) != n or set(v) - {0, 1} for v in allowed):
            parser.error("settings must be words of equal length at least two in 0 and 1")
        machine = three_bars(allowed) if n == 3 else four_bars(allowed) if n == 4 else rule_machine(n, allowed)
    else:
        machine = arrow_chain(args.chain or 3)
    print(windows(machine))


if __name__ == "__main__":
    main()
