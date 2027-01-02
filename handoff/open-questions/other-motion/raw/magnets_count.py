pull=[0,0,4,4,-4,-4]
J=[[0]*6 for _ in range(6)]
for i,j,v in [(0,2,2),(0,3,-2),(0,4,4),(0,5,-4),(1,2,-4),(1,3,4),(1,4,2),(1,5,-2)]: J[i][j]=J[j][i]=v
up=[1,1,3,5,3,-3]; down=[0,0,3,5,3,-3]
def wants(x,m):
    for i in range(6):
        p=pull[i]*x+sum(J[i][j]*m[j] for j in range(6))
        if (p>=up[i] and not m[i]) or (p<down[i] and m[i]): yield i
def ends(x,m):
    seen={m};st=[m];e=set()
    while st:
        u=st.pop();w=list(wants(x,u))
        if not w:e.add(u)
        for i in w:
            v=u[:i]+(1-u[i],)+u[i+1:]
            if v not in seen: seen.add(v);st.append(v)
    return e,seen
m=(0,0,0,0,0,1)
assert ends(0,m)[0]=={m}
for t in range(8):
    x=(t+1)%2; e,s=ends(x,m); print(x,e,sorted(s)); m,=e
