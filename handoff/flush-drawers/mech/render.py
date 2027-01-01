import bpy,json,sys,math
from mathutils import Vector
a=sys.argv[sys.argv.index('--')+1:] if '--' in sys.argv else sys.argv[1:]
src,out,pose,px,spp=a[0],a[1],a[2],int(a[3]),int(a[4]);explode=float(a[5]) if len(a)>5 else 0;view=a[6] if len(a)>6 else 'hero'
d=json.load(open(src));p=d['p'];q=d['q'];P=q['pitch'];nx=p['nx']
v=p['home'] if pose=='home' else [int(c) for c in pose]
bpy.ops.wm.read_factory_settings(use_empty=True);S=bpy.context.scene
def mat(name,col,metal=0,rough=.35,coat=.6,trans=0):
    m=bpy.data.materials.new(name);m.use_nodes=True;b=m.node_tree.nodes['Principled BSDF']
    b.inputs['Base Color'].default_value=(*[(int(col[i:i+2],16)/255)**2.2 for i in(1,3,5)],1);b.inputs['Metallic'].default_value=metal;b.inputs['Roughness'].default_value=rough;b.inputs['Coat Weight'].default_value=coat;b.inputs['Transmission Weight'].default_value=trans;return m
for t in d['parts']:
    me=bpy.data.meshes.new(t['name']);me.from_pydata(t['v'],[],t['f']);me.update();o=bpy.data.objects.new(t['name'],me);S.collection.objects.link(o)
    n=t['name'];k=int(n[-1])-1 if n.startswith('Upper') else nx+'ABCDEF'.index(n[-1]) if n.startswith('Lower') else nx+p['gem'] if n=='Gem' else None
    if k is not None:
        s=(v[k]-p['home'][k])*P;o.location=(s*q['sx'],0,0) if k<nx else (0,s*q['sy'],0)
    lvl={'T':0,'L':1,'G':1.6,'U':2,'C':3,'P':4}[n[0]];o.location.z+=explode*lvl
    b=o.modifiers.new('b','BEVEL');b.width=.45;b.segments=2;b.limit_method='ANGLE';b.angle_limit=.9
    mt=mat(n,t['color'],metal=.35 if n[0]=='U' else 0,rough=.28 if n!='Gem' else .05,trans=.15 if n=='Gem' else 0);me.materials.append(mt)
    if n=='Gem':
        e=mt.node_tree.nodes['Principled BSDF'];e.inputs['Emission Color'].default_value=(1,.03,.12,1);e.inputs['Emission Strength'].default_value=.9
# checkerboard floor and sky, in the project's desktop style
bpy.ops.mesh.primitive_plane_add(size=3000,location=(0,0,-.05));f=bpy.context.object;m=mat('floor','#ffffff',rough=.25,coat=.3);f.data.materials.append(m);nt=m.node_tree
c=nt.nodes.new('ShaderNodeTexChecker');c.inputs['Scale'].default_value=1/24;c.inputs['Color1'].default_value=(.75,.78,.82,1);c.inputs['Color2'].default_value=(.42,.5,.62,1);g=nt.nodes.new('ShaderNodeTexCoord');nt.links.new(g.outputs['Object'],c.inputs['Vector']);nt.links.new(c.outputs['Color'],nt.nodes['Principled BSDF'].inputs['Base Color'])
w=bpy.data.worlds.new('w');S.world=w;w.use_nodes=True;w.node_tree.nodes['Background'].inputs[0].default_value=(.45,.68,1,1);w.node_tree.nodes['Background'].inputs[1].default_value=.7
for loc,e,sz in(((-150,-200,330),1.25e6,120),((260,120,260),5e5,200)):
    l=bpy.data.lights.new('l','AREA');l.energy=e;l.size=sz;o=bpy.data.objects.new('l',l);S.collection.objects.link(o);o.location=loc;o.rotation_euler=(Vector((0,0,0))-Vector(loc)).to_track_quat('-Z','Y').to_euler()
ext=max(q['x1']-q['x0'],q['y1']-q['y0'])+30;mid=Vector(((q['x0']+q['x1'])/2,(q['y0']+q['y1'])/2,explode*1.9+5))
dirv=Vector({'hero':(.42,-.85,1.15),'low':(.55,-.95,.62),'top':(0,-.02,1)}[view]).normalized()
cam=bpy.data.cameras.new('c');cam.lens=70;cam.clip_end=5000;o=bpy.data.objects.new('c',cam);S.collection.objects.link(o);o.location=mid+dirv*(ext*2.75+explode*6);o.rotation_euler=(-dirv).to_track_quat('-Z','Y').to_euler();S.camera=o
S.render.engine='CYCLES';S.cycles.samples=spp;S.cycles.use_denoising=True;S.render.resolution_x=px;S.render.resolution_y=int(px*.8);S.view_settings.view_transform='Standard';S.render.filepath=out;bpy.ops.render.render(write_still=True)
