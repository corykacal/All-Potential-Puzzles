"""Classical, closed, tame links only. Requires Regina 7.4.1.
A negative link invariant test returns UNKNOWN, never SPLIT.
"""
from pathlib import Path
import json, regina as r

def evaluate_at_i(poly):
    # Regina uses x=sqrt(t). Integer arithmetic with four powers of i.
    result=[0,0]
    for k in range(poly.minExp(),poly.maxExp()+1):
        result[k%2]+=int(str(poly[k]))*(1 if k%4<2 else -1)
    return result

def analyze(link):
    if not link.isClassical() or not link.countComponents(): raise ValueError('nonempty classical link required')
    m=link.countComponents()
    result={'components':m,'diagram':link.brief(),'PD':link.pdData()}
    if m==1:
        t=link.complement()
        assert t.isValid() and t.isOrientable()
        result['class']='unknot' if t.isSolidTorus() else 'nontrivial knot'
        return result
    poly=link.jones()
    z=evaluate_at_i(poly)
    result.update(jones=str(poly),jones_at_i=z)
    if m==2: result['linking_number']=link.linking()
    if link.countDiagramComponents()>1: verdict='split diagram'
    elif (m==2 and link.linking()!=0) or z!=[0,0]: verdict='nonsplit'
    else: verdict='unknown'
    result['class']=verdict
    return result

if __name__=='__main__':
    examples={k:getattr(r.ExampleLink,k)() for k in ['unknot','trefoil','figureEight','hopf','whitehead','borromean']}
    examples['unlink']=r.Link(2)
    results={name:analyze(v) for name,v in examples.items()}
    assert results['unknot']['class']=='unknot'
    assert all(results[k]['class']=='nontrivial knot' for k in ('trefoil','figureEight'))
    assert results['whitehead']['linking_number']==0 and results['whitehead']['class']=='nonsplit'
    assert results['unlink']['class']=='split diagram'
    assert results['hopf']['class']==results['borromean']['class']=='nonsplit'
    Path('knots.json').write_text(json.dumps(results,indent=2)+'\n')
    for k,v in results.items(): print(k,v['class'],v.get('jones_at_i'))
