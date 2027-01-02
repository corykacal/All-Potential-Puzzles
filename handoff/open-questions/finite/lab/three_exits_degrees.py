"""Degree sequences of arc-maximal digraphs that are not 3-regular, on n vertices.
In such a digraph every u with outdegree<3 has an arc to every v!=u with indegree<3."""
import sys,itertools
def seqs(n):
    res=set()
    # |outdeficient minus v|<=2 for every indeficient v, and the reverse
    for a in range(0,4):
        for b in range(0,4):
            for o in itertools.combinations_with_replacement(range(3),a):
                for i in itertools.combinations_with_replacement(range(3),b):
                    if sum(3-x for x in o)!=sum(3-x for x in i) or a==0: continue
                    for ov in range(0,min(a,b)+1):
                        # ov vertices are deficient both ways
                        for p in set(itertools.permutations(i)):
                            if a+b-ov>n: continue
                            od=list(o)+[3]*(n-a); id_=[3]*n
                            pos=list(range(ov))+list(range(a,a+b-ov))
                            for q,x in zip(pos,p): id_[q]=x
                            res.add(tuple(sorted(zip(od,id_))))
    return sorted(res)
if __name__=="__main__":
    for s in seqs(int(sys.argv[1])): print(''.join(str(a) for a,b in s),''.join(str(b) for a,b in s))
