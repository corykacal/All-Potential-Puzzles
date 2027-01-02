RIMS = ['u-uuuuuu-', 'u-uu-uu--', 'uu-uuuu-u']; BARS = ['T.T.T....TT', 'TT....TT..T', '.T.TTT....T']; HOLES = [2, 2, 7]
for i,r in enumerate(RIMS):
    C=[]
    for t in range(9):
        c={j for j in range(3) if r[(3*j-t)%9]!='u'}
        if t!=HOLES[i]: c.add('M')
        C.append(c)
    print('wheel',i,[''.join(map(str,sorted(map(str,c)))) for c in C])
    for t in range(9):
        a,b=C[t],C[(t+1)%9]
        print('  gap',t,(t+1)%9,'left only',sorted(map(str,a-b)),'right only',sorted(map(str,b-a)),'' if a<=b or b<=a else '  CONFLICT', '' if a-{'M'}<=b-{'M'} or b-{'M'}<=a-{'M'} else 'bars')
# stretches of each bar at each wheel
for i in range(3):
    for j in range(3):
        te=[6.5*(c-2) for c,x in enumerate(BARS[j]) if x=='T']
        print(i,j,''.join('#' if any(abs(t+o/2-26*i)<5.5-1e-9 for t in te) else '.' for o in range(27)))
