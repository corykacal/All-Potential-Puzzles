exec(open('cert.py').read().split("for F in list(")[0])
from fractions import Fraction
from math import lcm
def fmt(F,sign):
    o=solve(W2(F))
    fr=[(w,Fraction(float(y)).limit_denominator(60)) for w,y in o]
    den=1
    for _,q in fr: den=lcm(den,q.denominator)
    d={w:int(q*den) for w,q in fr}
    # exact check
    wit=W2(F)
    for p in pats: assert sum(c*runs(p,w) for w,c in d.items())==den*wit(p)
    top=d.pop(W); assert top==sign*den
    G=[a for a in range(1,5) if a not in F]
    P=['N']*5;P[0]='H'
    for g in G:P[g]='L'
    Ps=[P]
    if len(G)==2:
        P2=['N']*5;P2[0]='L'
        for g in G:P2[g]='H'
        Ps.append(P2)
    s='  ⟨['+', '.join('['+','.join(p)+']' for p in Ps)+f'], {den},\n    ['+', '.join(f"({c},[{','.join(map(str,w))}])" for w,c in d.items())+']⟩'
    return s
import textwrap
def wrap(s): return '\n'.join('\n'.join(textwrap.wrap(l,96,initial_indent='',subsequent_indent='     ',break_long_words=False,break_on_hyphens=False)) if len(l)>96 else l for l in s.split('\n'))
pairs=list(itertools.combinations(range(1,5),2));tri=list(itertools.combinations(range(1,5),3))
print('def pairCerts : List Cert := [\n'+',\n'.join(wrap(fmt(F,-1)) for F in pairs)+']\n')
print('def tripleCerts : List Cert := [\n'+',\n'.join(wrap(fmt(F,1)) for F in tri)+']\n')
