import sys; sys.path.insert(0,'/home/user/swarm/o_powers/lab')
import two_quaternions as q
p,x,z,n=q.PAULI
pl=q.even_places(p,x,z)
i,j=q.FOUR; k=q.mul(i,j,p)
print(q.controls(p,x,z),q.period(p,x,z),[q.order(g,p) for g in q.controls(p,x,z)], 'readout at T',q.readout(p,x,z,q.period(p,x,z)))
print({nm:(pl.get(g),pl.get(q.negate(g,p))) for nm,g in zip('1ijk',(q.ONE,i,j,k))}, k)
for nm,g in zip('1ijk',(q.ONE,i,j,k)):
    print(nm,[q.merged_address(q.PAULI,e,g,pl) for e in range(4)],[q.merged_address(q.MODULAR,e,g,pl) for e in range(8)])
print(q.controls(79,5,30),q.period(79,5,30),[q.order(g,79) for g in q.controls(79,5,30)],q.readout(79,5,30,q.period(79,5,30)))
pl=q.even_places(79,5,30); u,f=q.EIGHT
row=[]
for l in range(2):
    for k in range(8):
        v=q.mul(q.power(u,k,79),q.power(f,l,79),79)
        row.append(((k,l),q.merged_address(q.SEMIDIHEDRAL,(k+l)%4,v,pl)))
print(row)
row=[]
pl=q.even_places(p,x,z)
for l in range(2):
    for k in range(8):
        v=q.mul(q.power(i,k,p),q.power(j,l,p),p)
        row.append(((k,l),q.merged_address(q.MODULAR,(k+2*l)%8,v,pl)))
print(row)
