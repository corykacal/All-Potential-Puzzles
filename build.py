"""Build separate flat-backed PLA parts and a STEP assembly from one design."""
from pathlib import Path
import json, argparse
from math import cos, sin, pi, degrees, asin
import cadquery as cq
from OCP.BRepPrimAPI import BRepPrimAPI_MakeTorus
from OCP.gp import gp_Ax2,gp_Dir,gp_Pnt
from search import Model, geometry, solve, TAU

def at(r,a):
    return cq.Vector(r*cos(a),r*sin(a),0)
def ball(v,r):
    return cq.Solid.makeSphere(r,v,angleDegrees1=-90)
def arc(r,l,h,tube):
    if h-l>=TAU-1e-8: return cq.Solid.makeTorus(r,tube)
    axes=gp_Ax2(gp_Pnt(0,0,0),gp_Dir(0,0,1),gp_Dir(cos(l),sin(l),0))
    body=cq.Solid(BRepPrimAPI_MakeTorus(axes,r,tube,h-l).Shape())
    return body.fuse(ball(at(r,l),tube),ball(at(r,h),tube)).clean()
def bar(a,x,y,tube):
    unit=at(1,a)
    return cq.Solid.makeCylinder(tube,y-x,at(x,a),unit).fuse(ball(at(x,a),tube),ball(at(y,a),tube)).clean()

def clip(s,m):
    box=cq.Solid.makeBox(4*m.outer,4*m.outer,2*m.d,cq.Vector(-2*m.outer,-2*m.outer,-m.base))
    s=s.intersect(box).clean()
    if len(s.Solids())!=1 or not s.isValid(): raise RuntimeError('not a valid connected solid')
    return s.Solids()[0]
def parts(m,cuts):
    arcs,rods=geometry(m,cuts)
    r=m.d/2
    a=asin(m.h/m.L)
    loop=clip(arc(m.L,a,TAU-a,r),m)
    elems=[arc(*args,r) for args in arcs]+[bar(*args,r-.25) for args in rods]
    body=elems[0]
    for el in elems[1:]:
        body=body.fuse(el,tol=1e-6)
    frame=clip(body,m)
    b=frame.BoundingBox()
    assert b.xlen>2*m.outer and b.ylen>2*m.outer, "CAD extents lost"
    assert frame.Volume()>m.outer*TAU*(m.d/2)**2*pi*.8 and m.base <= r-.25
    return frame,loop
def placed(loop,m,a,t):
    # Link's local +X (opening) points inwards. Local Y becomes world +Z.
    return loop.rotate((0,0,0),(1,0,0),90).rotate((0,0,0),(0,0,1),180+t).translate(at(a+m.L,t*pi/180))
def build(folder):
    data=json.loads((folder/'design.json').read_text())
    m=Model(**data['model'])
    solution=solve(m,data['cuts'])
    assert solution['min_clearance_mm']>0
    frame,loop=parts(m,data['cuts'])
    for name,s in [('frame',frame),('ring',loop)]:
        bed=s.translate((0,0,m.base))
        print(name,s.Volume(),s.isValid(),len(s.Solids()),flush=True)
        bed.exportStl(str(folder/(name+'.stl')),tolerance=.025,angularTolerance=.075,relative=False)
        from verify import clean_stl
        clean_stl(folder/(name+".stl"))
    assy=cq.Assembly(name=folder.name)
    assy.add(frame,color=cq.Color(.18,.40,.53),name='frame')
    start=placed(loop,m,*solution['poses_mm_deg'][0])
    assy.add(start,color=cq.Color(.93,.59,.22),name='ring')
    assy.export(str(folder/'assembled.step'))
    print('STEP initial surface clearance',frame.distance(start),flush=True)
    assert frame.distance(start)>=solution['min_clearance_mm']-1e-4
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    build(parser.parse_args().folder)
