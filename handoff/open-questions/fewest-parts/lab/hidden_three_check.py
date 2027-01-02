"""independent: build full machine with plain switches + hidden bars using lab/pair_gates.Machine and its test 'faults'"""
import sys; sys.path.insert(0,'/root/app/lab')
import pair_gates as pg, test_pair_gates as t
def full(k,z,col,off=None):
    off=off or [2]*k; m=k+z
    M=pg.Machine([2]*k+[o+1 for o in off]+[3]*z,[1]*k,{})
    for b,a,c,e in col: M.add(k+b,a,k+c,e)
    for i in range(k): M.add(i,0,k+i,off[i])
    return M
if __name__=="__main__":
    import ast
    k,z=int(sys.argv[2]),int(sys.argv[3]); col=ast.literal_eval(open(sys.argv[1]).read().strip().splitlines()[-1])
    M=full(k,z,col); print(M.sizes,len(col),t.faults(M,t.at_least_one(k)))
