"""Check the actual binary mesh, motion envelope and critical gate poses."""
from pathlib import Path
import argparse,json
from math import pi,cos,sin,asin,atan2,degrees,sqrt
import numpy as np
from search import Model, geometry, solve
STL=np.dtype([('normal','<f4',3),('p','<f4',(3,3)),('attr','<u2')])

def read(file):
    with open(file,'rb') as stream:
        head=stream.read(80)
        n=int.from_bytes(stream.read(4),'little')
        data=np.fromfile(stream,dtype=STL)
    assert len(data)==n
    return head,data

def clean_stl(file):
    # OCCT sometimes emits triangles with two identical points at a sphere pole.
    head,data=read(file)
    v=data['p']
    h=v[:,:,2]
    h[abs(h)<1.e-6]=0.
    ok=(np.cross(v[:,1]-v[:,0],v[:,2]-v[:,0])!=0).any(axis=1)
    data=data[ok]
    with open(file,'wb') as stream:
        stream.write(head)
        stream.write(len(data).to_bytes(4,'little'))
        data.tofile(stream)

def mesh(file):
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    tri=read(file)[1]['p'].astype(float)
    assert np.isfinite(tri).all()
    v,index=np.unique(tri.reshape(-1,3),return_inverse=True,axis=0)
    index=index.reshape(-1,3)
    a=index.flatten(); b=np.roll(index,-1,axis=1).flatten()
    assert not np.any(a==b)
    codes=np.minimum(a,b)*len(v)+np.maximum(a,b)
    edges,rev,counts=np.unique(codes,return_inverse=True,return_counts=True)
    assert np.all(counts==2), 'open or nonmanifold edges'
    assert not np.any(np.bincount(rev.flatten(),weights=np.sign(a-b))), 'inconsistent orientation'
    adj=coo_matrix((np.ones(len(a)),(a,b)),shape=(len(v),len(v)))
    assert connected_components(adj,directed=False,return_labels=False)==1
    assert len(v)-len(edges)+len(tri)==2
    vol=(tri[:,0]*np.cross(tri[:,1],tri[:,2])).sum()/6
    assert vol>0 and np.min(v[:,2])==0
    return v,dict(triangles=len(tri),vertices=len(v),volume_mm3=round(float(vol),2),
                  extents_mm=np.ptp(v,axis=0).round(3).tolist(),closed_oriented_connected=True)

def verify(folder):
    import cadquery as cq
    from build import placed
    j=json.loads((folder/'design.json').read_text())
    m=Model(**j['model'])
    s=solve(m,j['cuts'])
    assert np.allclose(j['poses_mm_deg'],s['poses_mm_deg'])
    assert s['min_clearance_mm']>=.8
    pieces=cq.importers.importStep(str(folder/'assembled.step')).solids().vals()
    assert len(pieces)==2 and all(x.isValid() for x in pieces)
    frame,loop=sorted(pieces,key=lambda shape:-shape.Volume())
    report={}
    for name,b in [('frame',frame),('ring',loop)]:
        verts,info=mesh(folder/(name+'.stl'))
        info['cad_volume_mm3']=round(b.Volume(),2)
        assert abs(info['volume_mm3']/b.Volume()-1)<.003
        assert abs(info['extents_mm'][2]-(m.base+m.d/2))<.001
        assert abs(info['extents_mm'][1]-2*((m.outer if name=='frame' else m.L)+m.d/2))<.1
        report[name]=info
    # Undo the stored assembly transform, then measure exact CAD surface distance
    # at every gate as well as in the initial and separated configurations.
    a,theta=s['poses_mm_deg'][0]
    hoop=loop.translate((-(a+m.L)*cos(theta*pi/180),-(a+m.L)*sin(theta*pi/180),0))
    hoop=hoop.rotate((0,0,0),(0,0,1),-theta-180).rotate((0,0,0),(1,0,0),-90)
    checks=[s['poses_mm_deg'][0]]
    for ix in s['gate_order']:
        p,q,kind,k,j=list(m.edges())[ix]
        if kind=='arc': checks.append((sqrt((k*m.pitch)**2-m.h**2)-m.offset,(j+.5)*360/m.sectors))
        else: checks.append(((k+.5)*m.pitch,j*360/m.sectors))
    checks.append(s['poses_mm_deg'][-1])
    actual=[frame.distance(placed(hoop,m,*pt)) for pt in checks]
    assert min(actual)>=s['min_clearance_mm']-.001
    report.update(cad_at_start_gates_end_mm=np.round(actual,5).tolist(),
                  continuous_envelope_min_mm=round(s['min_clearance_mm'],5))
    print(folder,report,flush=True)
    (folder/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folders',type=Path,nargs='+')
    for f in parser.parse_args().folders: verify(f)
