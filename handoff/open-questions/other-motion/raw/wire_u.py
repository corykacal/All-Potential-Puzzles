exec(open('wire_t.py').read().split('for n in range(1,5)')[0])
def a(k,n):
    T=[tuple(1 if i-k<=j else 0 for j in range(i)) for i in range(n)]
    return dist(T,n,(1,)*n,(0,)*n)
for k in range(1,7):
    v=[a(k,n) for n in range(0,17)]
    assert all(v[n]==v[n-1]+2*(v[n-k-1] if n>k else 0)+1 for n in range(1,17)); print(k,v)
