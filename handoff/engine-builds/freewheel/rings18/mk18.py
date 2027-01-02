import json,re
d=json.load(open('/home/user/swarm/scratch/freewheel_rings.json'))
old=open('/tmp/freewheel/new/freewheel/freewheel-mesh.js').read()
v4=open('/tmp/freewheel/v4/freewheel-mesh.js').read()
def pc(l):
    q=d[l]['pieces']; return [q[k] for k in ['innerStraight','innerRadius','innerTurn','outerStraight1','outerRadius1','outerTurn1','outerStraight2','outerRadius2','outerTurn2']]
head='''// Plastic for Freewheel, in millimetres. Five fixed parts and 18 pegs. All print as they stand,
// except the two small tiles, which print upside down.
// Tray: floor, rim and island with 45 degree lips over one side of every track, and a low dome at each crossing.
// Two home plates: flat lips over the other side, each with the doorway of its own pegs.
// Two tiles on the island: the half beside a ring has that ring's colour.
(() => {
  "use strict";
  const {union,difference,intersection,disc,rect,stack,distance}=PuzzleSolid;
  const N=10,C=3,tau=2*Math.PI;       // pegs per ring, steps between crossings
  const range=n=>Array.from({length:n},(_,i)=>i);

  // ---- The loops. Each is straights and arcs that all bend the same way, for a spacing of 22.6 mm.
  // From crossing 0: straight, arc, straight, crossing 3, then straight, arc, straight and half the
  // last arc, and the same again mirrored. Found by a numeric search for loops in which round feet fit.
  const unit=22.6,half=30.29,shape={A:%s,B:%s};
  function loops(pitch) {
    const k=pitch/unit,ring={};
    for (const r of "AB") {
      const [s0,r0,t0,s1,r1,t1,s2,r2,t2]=shape[r],w=r==="A"?-1:1;        // A turns clockwise, B the other way
      const list=[[s0],[r0,t0],[s0],[s1],[r1,t1],[s2],[r2,2*t2],[s2],[r1,t1],[s1]];
      let p=[0,-half*k],a=Math.PI/2-w*t0/2*Math.PI/180,u=0; const pieces=[];
      for (const [x,t] of list) {
        const dir=[Math.cos(a),Math.sin(a)];
        if (t===undefined) { const l=x*k,from=p; pieces.push({u,l,at:q=>({at:[from[0]+q*dir[0],from[1]+q*dir[1]],dir})}); p=pieces.at(-1).at(l).at; u+=l; }
        else { const R=x*k,c=[p[0]-w*R*dir[1],p[1]+w*R*dir[0]],b=a-w*Math.PI/2,turn=t*Math.PI/180,l=R*turn,f=q=>{ const e=b+w*q/R; return {at:[c[0]+R*Math.cos(e),c[1]+R*Math.sin(e)],dir:[-w*Math.sin(e),w*Math.cos(e)]}; };
          pieces.push({u,l,at:f,c,R,b,turn}); p=f(l).at; a+=w*turn; u+=l; }
      }
      const inner=pieces[3].u,total=u,point=u=>{ const q=pieces.findLast(q=>q.u<=u+1e-9)||pieces[0]; return q.at(u-q.u); };
      // Stops: equal gaps between centres from crossing 0 to crossing 3, and again from there back to crossing 0.
      const even=(from,to,n)=>{ const walk=d=>{ const s=[from]; for (let i=0;i<n;i++) { const a=point(s[i]).at; let lo=s[i]+.8*d,hi=s[i]+1.3*d; for (let j=0;j<40;j++) { const m=(lo+hi)/2,b=point(Math.min(m,total)).at; if (m<total+d && Math.hypot(a[0]-b[0],a[1]-b[1])+Math.max(0,m-total)<d) lo=m; else hi=m; } s.push(lo); } return s; };
        let lo=.9*pitch,hi=1.1*pitch; for (let j=0;j<40;j++) { const m=(lo+hi)/2; if (walk(m)[n]<to) lo=m; else hi=m; } return walk(lo); };
      const stops=[...even(0,inner,C),...even(inner,total,N-C).slice(1)]; stops[C]=inner; stops[N]=total; const stop=i=>stops[i];
      // The loop moved out by e (in when negative): the same centres with other radii.
      const grown=e=>{ const out=pieces.filter(q=>q.c).flatMap(q=>{ const n=Math.ceil(q.turn/.085); return range(n+1).map(i=>{ const t=q.b+w*q.turn*i/n; return [q.c[0]+(q.R+e)*Math.cos(t),q.c[1]+(q.R+e)*Math.sin(t)]; }); }); return [w<0?out.reverse():out]; };
      ring[r]={w,pieces,stop,point,grown};
    }
    // Where peg i of a ring stands t steps past its stop.
    const track=(r,i,t)=>{ const n=((i+t)%%N+N)%%N,j=Math.floor(n),g=ring[r]; return g.point(g.stop(j)+(n-j)*(g.stop(j+1)-g.stop(j))); };
    const A=i=>track("A",i,0).at,B=i=>track("B",i,0).at;
    // The smallest gap between neighbours' centres at any time.
    let least=Infinity; for (const r of "AB") for (let t=0;t<1;t+=.02) for (let i=0;i<N;i++) { const p=track(r,i,t).at,q=track(r,i+1,t).at; least=Math.min(least,Math.hypot(p[0]-q[0],p[1]-q[1])); }
    return {k,ring,A,B,track,least,cross:half*k,middle:{A:[18*k,0],B:[-18*k,0]}};
  }

'''%(json.dumps(pc('laneA')),json.dumps(pc('laneB')))
sizes='''  // ---- Heights from the table, and the sizes every part shares.
  function sizes(p) {
    const P=p.pitch,c=p.clearance,foot=.4867*P,floor=2.4,footH=2.4,dome=.4,under=floor+footH+.7,deck=under+2.6,groove=foot+c,fat=.35*P,neck=4.5;
    // The tray's lip starts to lean in just above the rim of the foot, at 45 degrees.
    const lean=floor+2.5+.3*c,lip=groove-(deck-1-lean);
    // rise: a peg is drawn this far over the floor, high enough to clear the domes.
    // brim: height over the deck where the star is done being wide. stem: where the ball starts to widen.
    return {P,c,foot,floor,footH,dome,rise:.45,under,deck,neck,fat,slot:neck+c+.15,groove,lip,lean,border:6,brim:fat-neck+.6,stem:3.4,lipUp:.3,
      door:fat+c+.4,tight:neck+c+.4,band:10,crown:4,thick:Math.min(3.2,P/2-fat-c-.1)};
  }
'''
t0=old.index("  // A turned shape from its outline"); t1=old.index("  // A loop's centre line moved out by d")
turned=old[t0:t1]
# dimple under the foot
turned=turned.replace("const v=[[0,0,profile[0][1]]]","const v=[[0,0,profile[0][1]]]")
turned=turned.replace("foot=[[F-.5,0],[F,.5]","foot=[[3.1,.8],[3.9,0],[F-.5,0],[F,.5]")
regions='''  function regions(p) {
    const z=sizes(p),g=loops(p.pitch),A=g.ring.A.grown,B=g.ring.B.grown,k=g.k,rim=z.groove+z.border;
    const box=(x0,y0,x1,y1)=>[[[x0,y0],[x1,y0],[x1,y1],[x0,y1]]];
    // The notch at the front and the back, where the loops meet, is filled.
    const outline=e=>{ const f=24-e,fill=w=>{
        const [a,b]=["A","B"].map(r=>g.ring[r].pieces.filter(q=>q.c)[w<0?3:1]),Ra=a.R+rim+e+f,Rb=b.R+rim+e+f,dx=b.c[0]-a.c[0],dy=b.c[1]-a.c[1],D=Math.hypot(dx,dy),m=(Ra*Ra-Rb*Rb+D*D)/2/D,h=Math.sqrt(Ra*Ra-m*m);
        const o=[1,-1].map(s=>[a.c[0]+m*dx/D-s*h*dy/D,a.c[1]+m*dy/D+s*h*dx/D]).sort((p,q)=>w*(q[1]-p[1]))[0];
        const a0=Math.atan2(a.c[1]-o[1],a.c[0]-o[0]); let a1=Math.atan2(b.c[1]-o[1],b.c[0]-o[0]); while (a1-a0>Math.PI) a1-=tau; while (a1-a0<-Math.PI) a1+=tau;
        const l=[[0,w*(g.cross-4)],...range(13).map(i=>{ const t=a0+(a1-a0)*i/12; return [o[0]+f*Math.cos(t),o[1]+f*Math.sin(t)]; })];
        return [w<0?l:l.reverse()].map(l=>l.reduce((s,p,i)=>{ const q=l[(i+1)%l.length]; return s+p[0]*q[1]-p[1]*q[0]; },0)<0?[...l].reverse():l); };
      // The front edge runs straight across, so that the pillar of the two doorways stands on solid ground.
      const [a,b]=["A","B"].map(r=>g.ring[r].pieces.filter(q=>q.c)[3]),front=[[[b.c[0],b.c[1]-b.R-rim-e],[a.c[0],a.c[1]-a.R-rim-e],[a.c[0],-g.cross],[b.c[0],-g.cross]]];
      return union(A(rim+e),B(rim+e),front,fill(1)); },outer=outline(0);
    const spots=[[31.5,15],[31.5,-15],[33.5,0]],bosses={A:spots.map(([x,y])=>[x*k,y*k]),B:spots.map(([x,y])=>[-x*k,y*k])};
    // At a crossing the walls lose their sharp tips, so a foot a little off line is led in.
    const e=Math.SQRT2*z.groove+1.1,ease=[-1,1].map(w=>box(-e,w*g.cross-e,e,w*g.cross+e));
    const places=range(N).flatMap(i=>[g.A(i),g.B(i)]),scallop=d=>places.map(([x,y])=>disc(x,y,z.fat+z.c+d,24));
    const tips=[-1,1].map(w=>disc(0,w*g.cross,Math.SQRT2*z.groove+1.6,36)),lens=d=>intersection(A(-d),B(-d)),core=difference(lens(z.groove),...ease);
    return {z,g,outer,outline,bosses,box,lens,core,
      // A doorway keeps clear of the heads that pass on the other ring.
      clear:(at,area)=>difference(area,at?A(z.fat+z.c+.2):B(z.fat+z.c+.2)),
      beside:(at,area,d)=>difference(intersection(area,at?B(-d):A(-d)),...places.map(([x,y])=>disc(x,y,z.fat+z.c+.15,24))),
      tracks:union(A(z.groove),B(z.groove),...ease),
      rimLip:difference(union(A(z.groove),B(z.groove)),A(z.lip),B(z.lip),...tips),
      islandLip:difference(lens(z.lip),core,...tips),
      rootA:difference(A(-z.groove),B(z.groove),...ease),rootB:difference(B(-z.groove),A(z.groove),...ease),
      homeA:d=>difference(A(-z.slot-d),B(z.slot+d),...scallop(d)),homeB:d=>difference(B(-z.slot-d),A(z.slot+d),...scallop(d))};
  }
'''
m0=old.index("  // ---- The three fixed parts at their places"); mk=old[m0:]
def sub(a,b,n=1):
    global mk
    assert mk.count(a)==n,(mk.count(a),a[:90]); mk=mk.replace(a,b)
a=mk.index("    const add=(name,color,mesh)=>"); b=mk.index("    // Each doorway is a thick outline of its own peg")
mk=mk[:a]+'''    const add=(name,color,mesh,over=false)=>{ const b=PuzzleGeometry.bounds(mesh.v); list.push(PuzzleGeometry.part(name,{v:over?mesh.v.map(([x,y,h])=>[x,-y,-h]):mesh.v,f:mesh.f},color,b.lo.map((x,i)=>x+b.size[i]/2),0,over)); };
    // A doorway lies across the track half way between the last place and place 0. u runs along the track,
    // v across it: negative over the home plate, positive over the rim. at=0 is ring A, at=1 ring B.
    const frame=["A","B"].map(r=>{ const {at,dir:T}=g.track(r,N-1,.5),R=r==="A"?[-T[1],T[0]]:[T[1],-T[0]]; return {at,T,R}; });
    const put=(list,at)=>{ const f=frame[at],l=list.map(([u,v])=>[f.at[0]+u*f.T[0]+v*f.R[0],f.at[1]+u*f.T[1]+v*f.R[1]]),area=l.reduce((a,p,i)=>{ const n=l[(i+1)%l.length]; return a+p[0]*n[1]-p[1]*n[0]; },0); return [area<0?l.reverse():l]; };
    // The two outer legs meet on the line x=0 and stand there as one pillar, 0.2 mm apart.
    const side=at=>at?q.box(-200,-200,-.1,200):q.box(.1,-200,200,200);
    const plain=(at,u0,v0,u1,v1)=>put([[u0,v0],[u0,v1],[u1,v1],[u1,v0]],at),box=(at,...w)=>q.clear(at,intersection(plain(at,...w),side(at)));
    const wide=near+band,across=at=>(x,y)=>Math.abs((x-frame[at].at[0])*frame[at].R[0]+(y-frame[at].at[1])*frame[at].R[1]);
'''+mk[b:]
# tiles from v4 style
sub("    const edge=distance(q.outer)",'''    // The island carries two tiles side by side, each beside the ring of its colour.
    const k=g.k,bar=(l,s,q0,q1)=>s>0?q.box(-q1,-l,-q0,l):q.box(q0,-l,q1,l),well=intersection(q.lens(z.groove-.58),q.box(-20,-8*k,20,8*k)),bottom=d-1.6;
    const tile=s=>{ const l=8*k+.1-.6; return stack([{region:union(intersection(q.lens(z.groove-.4),bar(7.8*k,s,.1,20)),disc(-1.2*s,l,.6,12),disc(-1.2*s,-l,.6,12)),z0:bottom+.2,z1:d+.5},{region:intersection(q.lens(near),bar(13*k,s,.1,20)),z0:d,z1:d+4.5,c1:.6}]); };
    const edge=distance(q.outer)''')
sub("      {region:union(q.rootA,q.rootB)",'''      {region:difference(q.core,well),z0:z.floor-.5,z1:d},{region:intersection(q.core,well),z0:z.floor-.5,z1:bottom},
      {region:difference(q.islandLip,well),z0:slope(distance(q.core)),z1:d},{region:intersection(q.islandLip,well),z0:slope(distance(q.core)),z1:bottom},
      // A low dome under each crossing drops into the dimple of a foot, so a ring clicks when it stands right.
      ...[-1,1].map(w=>({region:disc(0,w*g.cross,3,24),z0:z.floor-.5,z1:(x,y)=>z.floor+Math.min(z.dome,Math.max(.02,.2*(3-Math.hypot(x,y-w*g.cross))))})),
      {region:union(q.rootA,q.rootB)''')
sub('    return {parts:list,regions:q};','    add("Star tile",K[0],tile(1),true); add("Ball tile",K[3],tile(-1),true);\n    return {parts:list,regions:q};')
sub("[x,y,z.floor+h/2]","[x,y,z.floor+z.rise+h/2]")
sub("region:intersection(box(at,-h-2.2","region:intersection(box(at,-h-2.2",0)
def pre(a,b,n=1):
    global mk,turned
    t=turned if a in turned else mk
    assert t.count(a)==n,(t.count(a),a[:90])
    if t is turned: turned=t.replace(a,b)
    else: mk=t.replace(a,b)
pre("core+(r-core)*(.3+.7*k)","core+(r-core)*(.6+.4*k)"); pre("core=Math.min(r,5)","core=Math.min(r,4.5)")
import re as _r
i=turned.index('    if (kind==="ball")'); j=turned.index("\n",i)
turned=turned[:i]+'    if (kind==="ball") { const t=d+z.stem+up; return [...foot,[n,d+z.stem],[w,t],[w,t+2.2],[w-.9,t+3.1],[w-2.6,t+3.8],[w-5,t+4.2]]; }'+turned[j:]
pre("sill=d+z.brim+.7","sill=d+z.brim+.5")
pre("d+13.4-Math.max(0,v(x,y)-5.5)","{ const w=v(x,y); return d+z.stem+z.lipUp+near-z.tight+.1+(w>near*.7071?Math.sqrt(Math.max(0,near**2-w*w)):near*1.4142-Math.max(1,w)); }")
pre("d+z.stem-.1+v(x,y)-z.tight","d+z.stem+z.lipUp+v(x,y)-z.tight"); pre("-v(x,y)+1.42*band:(x,y)=>d+7.5+","-v(x,y)+1.42*band+z.crown:(x,y)=>d+7.5+z.crown+")
pre("[0,3,5.5,7.5,near]","[0,1,near*.7071,near*.86,near*.96,near]")
open('freewheel-mesh.js','w').write(head+sizes+turned+regions+mk)

# ---- rule file
s=open('/tmp/freewheel/new/freewheel/freewheel.js').read(); v=open('/tmp/freewheel/v4/freewheel.js').read()
def sb(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
rows=[]
for l in d['search']['levels']:
    e=[q['cells']+' '+q['way'].replace(' ','') for q in l['starts']]
    rows.append('    ['+',\n     '.join(', '.join(json.dumps(x) for x in e[i:i+3]) for i in range(0,len(e),3))+']')
    print(l['level'],l['from'],l['to'],len(e))
a=s.index("  const letters="); b=s.index("  // Shortest way home by searching from both ends")
s=s[:a]+'''  const read=text=>{ const [cells,way]=text.split(" "); return {cells,pushes:way.match(/[AB][+-]\\d/g).map(q=>({ring:q[0],way:q[1]==="+"?1:-1,steps:+q[2]}))}; };
  // Made once by an exact search of all 1,969,110 arrangements, outward from home.
  const table=[
'''+',\n'.join(rows)+'];\n\n'+s[b:]
sb("two rings of eight pegs that share one step.","two crossing rings of ten pegs.")
sb("N=8,C=1,kinds","N=10,C=3,kinds")
a=s.index("  // 14 places. Ring A"); b=s.index("  const ring={A:"); s=s[:a]+"  // 18 places. Ring A holds places 0 to 9. Ring B shares places 0 and 3, its others are 10 to 17.\n  // Both lists run from crossing 0 at the front, along the island, to crossing 3 at the back.\n"+s[b:]
sb("i<=C?i:N-2+i","i===0?0:i===C?C:i<C?N-1+i:N-2+i")
s=s.replace("range(14)","range(18)")
sb("between place 7 and place 0","between place 9 and place 0"); sb("+1 carries place 7 through","+1 carries place 9 through")
sb("the 14 places","the 18 places")
a=s.index("    // One step of a ring. Straights are pushes"); b=s.index("    // All pegs of a kind are alike, and a peg meets")
s=s[:a]+'''    // One step of a ring in eight short shifts along the loop. On the tightest bend they cut the corner by 0.05 mm.
    const leg=(s,r,way,half=false)=>range(half?5:9).map(k=>Object.fromEntries(ring[r].map((c,i)=>[names[s[c]],off(s[c],g.track(r,i,way*k/8).at)])));
'''+s[b:]
sb("beside=[2,N-1]","beside=[1,2,N-1,4]"); sb("i<3||i>N-3?beside","i<5||i>N-3?beside")
sb("into=(turn>0?[N-1]:[C+1])","into=(turn>0?[N-1,C-1]:[1,C+1])"); sb("beside=[N-1,0,1,2]","beside=[N-1,0,1,C-1,C,C+1]")
sb("for (const c of [0,1,2,3,4,8,9,13])","for (const c of [0,C,1,5,7,10,15])")
sb("// Pull pegs straight up: on the shared step, beside it, on a straight and on the far bend.","// Pull pegs straight up: at a crossing, beside the island, on the outside, at a bend.")
sb('side=far,to=','side=(i>0&&i<C)?-far:far,to='); sb("    // The lip is on the outside of a loop. The two pegs on the shared step lift straight out.\n","    // The lip is on the outside of a loop, except along the island, where it is on the inside.\n    // The two pegs on the crossings lift straight out.\n")
sb('"Tray|Star home":.2,"Tray|Ball home":.2','"Tray|Star home":.2,"Tray|Ball home":.2,"Tray|Star tile":.2,"Tray|Ball tile":.2')
sb('(q.ring==="B")?" clockwise','(q.ring==="A")?" clockwise')
sb("Six yellow stars and six red balls","Eight yellow stars and eight red balls"); sb('secondary:[14,"pegs"]','secondary:[18,"pegs"]')
sb('"Fewest pushes",1,14]','"Fewest pushes",1,23]')
import re
s=re.sub(r'\["pitch","Peg spacing \(mm\)",[^\]]*\]','["pitch","Peg spacing (mm)",22.6,24.6,1]',s); sb("pitch:[22,24,25][size]","pitch:[22.6,23.6,24.6][size]")
sb("The two front middle pegs drop straight in.","The two pegs on the crossings drop straight in. Press the two tiles onto the island: yellow towards the red plate, red towards the yellow plate, because the rings cross there.")
sb("14 pegs · ","18 pegs · ")
sb('''path:only(leg(s,r,way),new Set''','''path:only(push(s,r,way),new Set''')
sb('''    // All pegs of a kind are alike, and a peg meets''','''    // A push at the doorway in long legs, so that a stop is measured at its full depth, not at first touch.
    // The straight legs leave the loop by 0.6 mm at most. The tests measure the depth in the doorway itself.
    const push=(s,r,way)=>{ const i=way>0?N-1:0,c=ring[r][i]; return [0,.05,.5,1].map(t=>({[names[s[c]]]:off(s[c],g.track(r,i,way*t).at)})); };
    // All pegs of a kind are alike, and a peg meets''')
s=s.replace("a=at(0),p=place[c],turn=","a=at(0),turn=").replace(",home=place[s[c]],pivot=[bend",",pivot=[bend")
open('freewheel.js','w').write(s)
