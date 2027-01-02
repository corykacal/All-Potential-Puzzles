from math import log2, floor
def slim(n,g):
    N=2*n+3*g+1
    d=0
    while 2**(d+1)<N: d+=1
    return N,d,exact(n,g,d)
def exact(n,g,d):
    B=(d+1)*2**d
    return dict(B=B,S=6*B,K=45*B+4*n+3*g+4,F=105*B+10*n+7*g+3,c=90*B+4*n+6*g+6)
worst={}
for n in range(0,80):
    for g in range(0,120):
        N=2*n+3*g+1; d=N.bit_length()-1; M=N*(d+1)
        assert N<=2**(d+1)
        e=exact(n,g,d)
        tot=e['S']+e['K']+e['F']
        assert tot==156*e['B']+14*n+10*g+7
        assert e['S']<=6*M and e['K']<=49*M and e['F']<=110*M and e['c']<=96*M and tot<=163*M
        worst['tot']=max(worst.get('tot',0),tot/M)
        q=(2*n+g+1)**2
        cS=4*g*n+g*g+2*n+1; cK=36*g*n+9*g*g+22*n+3*g+4; cF=84*g*n+21*g*g+52*n+7*g+3; cc=72*g*n+18*g*g+40*n+6*g+6
        G=12*g*n+3*g*g+6*n+g
        assert cK==4*n+3*G+4 and cF==10*n+7*G+3 and cc==4*n+6*G+6
        assert cS<=q and cK<=9*q and cF<=21*q and cc<=18*q
        assert cS+cK+cF==124*g*n+31*g*g+76*n+10*g+8 and cS+cK+cF<=31*q+8*0+ (0 if cS+cK+cF<=31*q else 10**9)
print('max total/M',worst)
n,g=144,12135
print('cube slim',slim(n,g)); N=2*n+3*g+1; d=N.bit_length()-1; M=N*(d+1); e=exact(n,g,d)
print('N',N,'M',M,'165M',165*M,'parts',e['S']+e['K']+e['F'])
print('cube circuit_box S,K,F',4*g*n+g*g+2*n+1,36*g*n+9*g*g+22*n+3*g+4,84*g*n+21*g*g+52*n+7*g+3)
print('single cube machine',4*n+3*g+4,10*n+7*g+3,14*n+10*g+7)
T=12*(48*3*(3*48+7)+3)+3
print('sticker box',12*48*48,4*144+3*T+4,10*144+7*T+3,4*144+6*T+6,'parts',12*48*48+4*144+3*T+4+10*144+7*T+3)
# one_box
for N in (1,2,5,10):
    g=4*N*N+8*N
    assert 4*N+3*g+4==12*N*N+28*N+4 and 10*N+7*g+3==28*N*N+66*N+3 and 4*N+6*g+6==24*N*N+52*N+6
    g+=2
    assert 4*N+3*g+4==12*N*N+28*N+10 and 10*N+7*g+3==28*N*N+66*N+17 and 4*N+6*g+6==24*N*N+52*N+18
    g+=1
    print(N,'single from table',4*N+3*g+4-(12*N*N+28*N),10*N+7*g+3-(28*N*N+66*N), 'slim N', 2*N+3*g+1-(12*N*N+26*N))
# order_of_switches
for e_ in range(0,8):
    m=2**(e_+1); n=2*m; g=14*m+6; d=e_+6
    assert 2*n+3*g+1<=2**(d+1) and 6*(d+1)*2**d==384*(e_+7)*2**e_
print(2**30/(90),499500/63)
