# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("t.py").read()
a=s.index("    def ridge("); b=s.index("def conn(S)")
new='''    def room(s,x,y,z):
        N,M=s.N,s.M
        return ((0<=y<3*N and y%3!=0 and x<=8*M and -1<=z<=1 and (-1-y//3<=x or (z==1 and y//3-2*N<=x))) or (0<=y<=3*N and y%3==0 and s.window(x,z))
          or ((y==-1 or y==3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or (y<=-2 and -1-x//8<=y and s.window(x,z))
          or (3*N+2<=y<=3*N+M-x//8 and s.window(x,z)))
    def comb(s,i,x,y,z): return (s.plate(i,x,y,z) and z<=1) or (y==3*i+1 and z==1 and i-2*s.N<=x<-1-i)
    def build(s):
        N,M=s.N,s.M
        R=[(x,y,z) for x in range(-2-2*N,8*M+3) for y in range(-2-M,3*N+M+3) for z in range(-3,N+6)]
        s.H={c for c in R if s.hollow(*c)}; s.Ro={c for c in R if s.room(*c)}
        s.P=[{c for c in R if s.plate(i,*c)} for i in range(N)]; s.C=[{c for c in R if s.comb(i,*c)} for i in range(N)]
        s.Rd=[{c for c in R if s.rod(r,*c)} for r in range(M)]
        B={c for c in R if -1-2*N<=c[0]<=8*M+1 and -1-M<=c[1]<=3*N+M+1 and -2<=c[2]<=2}
        I={c for c in R if -1-2*N<c[0]<8*M+1 and -1-M<c[1]<3*N+M+1 and -2<c[2]<2}
        assert s.Ro<=I
        s.lid={c for c in B if c[2]==2}; s.tray={c for c in B if c[2]<=1 and c not in s.Ro}
'''
s=s[:a]+new+s[b:]
s=s.replace("box=[(a,b,c) for a in range(-2,3) for b in range(-2,3) for c in range(-2,3)]","box=[(a,b,c) for a in range(-9,10) for b in range(-10,11) for c in range(-3,4)]")
s=s.replace("-t<35","-t<50")
s=s.replace("    assert all(c[2]==N+4 or True for c in d.lid)\n","")
open("t2.py","w").write(s)
