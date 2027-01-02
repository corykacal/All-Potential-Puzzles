// Plastic for Heartmend, in mm. The disc lies in the plane z = 0, the hub's axis is z,
// and the halves part at the plane y = 0. The front half turns over about the y axis.
//
// Hub. A flattened ball with a flat collar, cut in two at y = 0. A groove runs all round its
// middle: wide inside, narrow at the mouth, with 45 degree shoulders. An axle with two cone
// heads holds the halves together. It drops into a slot from above, and a plug shuts the slot.
// Slices. Each is a red and a white half, mirror images, pressed together on pegs. Its foot
// runs in the groove. When the halves of the hub stand crossed, the ball of one covers the end
// of the groove of the other, so no slice can leave.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {disc,rect,union,difference,intersection,transform,offset,stack,layers}=PuzzleSolid;
  const rad=a=>a*Math.PI/180, {hypot,min,max,sqrt,cos,sin,PI}=Math;
  const S={core:8.5,hook:12,wide:5.5,neck:3.2,collar:22,half:7,ball:16,top:13,
    face:.15,side:.15,axle:3,head:4.7,lip:1.6,tilt:15};
  const upTo=c=>max(.15,c-.1);           // gap above and below a foot

  // ---- The heart, tip down, then turned so that cracks fall on multiples of 30 degrees ----
  function heart() {
    const C=[19,16],R=24,T=[0,-50],q=3,n=2,L=hypot(C[0]-T[0],C[1]-T[1]),a=Math.atan2(C[0]-T[0],C[1]-T[1])+Math.asin(R/L);
    const arc=(x,y,r,a0,a1,k)=>Array.from({length:k+1},(_,i)=>{ const t=a0+(a1-a0)*i/k; return [x+r*cos(t),y+r*sin(t)]; });
    const dip=C[1]+sqrt((R+n)**2-C[0]**2), to=Math.atan2(dip-C[1],-C[0]);     // centre of the round notch
    const side=-a, tip=T[1]+q/sin(a);                                          // a is measured from the vertical
    const right=arc(C[0],C[1],R,side,to,40), nook=arc(0,dip,n,to-PI,-to,8).slice(1,-1);
    const left=right.map(([x,y])=>[-x,y]).reverse(), nose=arc(0,tip,q,PI+a,2*PI-a,10);
    return transform([[...right,...nook,...left,...nose]],{rotate:-rad(S.tilt)});
  }
  let outline=null;
  const whole=()=>outline||(outline=heart());
  // The plane between two cracks, drawn in by `s` on both sides.
  function sector(a0,a1,s,far=90) {
    const w=a1-a0,m=(a0+a1)/2,r=s/sin(rad(w/2)),A=[r*cos(rad(m)),r*sin(rad(m))],n=max(1,Math.ceil(w/30)),p=[A];
    for (let i=0;i<=n;i++) { const a=rad(a0+w*i/n); p.push([A[0]+far*cos(a),A[1]+far*sin(a)]); }
    return [p];
  }
  const ring=(r0,r1,n=96)=>difference(disc(0,0,r1,n),disc(0,0,r0,n));
  const circle=(r,n=96)=>{ const l=disc(0,0,r,n)[0]; return [...l,l[0]]; };
  const hex=(x,y,r,turn=0)=>[Array.from({length:6},(_,i)=>{ const a=rad(turn+30+60*i); return [x+r/cos(PI/6)*cos(a),y+r/cos(PI/6)*sin(a)]; })];
  const peg={r:2.5,deep:4.9,long:9.4};
  // Three wide slices carry a click spring in the white half, so their pegs stand further out.
  const click={3:[[.5,30],[1.5,30]],6:[[1,30],[1.67,38]],7:[[.37,29],[2.67,33]]}, rim={dent:.7,slope:28*PI/180,bite:.65,every:30};
  const arm={thick:1.3,back:25.3,from:15-6,to:47}, lead={in:1,down:1.9};
  const spots=(k,h,w)=>(click[k]||[[w/2,26.6]]).map(([u,r])=>{ const a=rad(30*(h+u)); return [r*cos(a),r*sin(a),30*(h+u)]; });
  const wedge=(a0,a1,r0,r1)=>{ const n=max(2,Math.ceil((a1-a0)/3)),at=(r,i)=>{ const a=rad(a0+(a1-a0)*i/n); return [r*cos(a),r*sin(a)]; },q=Array.from({length:n+1},(_,i)=>i);
    return [[...q.map(i=>at(r1,i)),...q.toReversed().map(i=>at(r0,i))]]; };

  // One half of a slice, joint face down. It spans units h to h+w.
  function slice(k,h,w,p,white=false) {
    const c=p.clearance,cz=upTo(c),T=S.wide-cz,N=S.neck-cz,ra=S.hook-c,rb=ra+T-N,ri=S.collar+c+.1,cut=sector(30*h,30*(h+w),S.side);
    const top=(x,y)=>{ const r=hypot(x,y); return r<=ra?T:r>=rb?N:T-(r-ra); };
    let leaf=null, plain=null, body=intersection(cut,difference(whole(),disc(0,0,ri,96))), foot=intersection(cut,ring(S.core+c,S.collar+2));
    const skin=intersection(cut,whole()),low=S.half-lead.down,d=PuzzleSolid.distance(skin),inner=offset(skin,-lead.in),mid=30*h+15,sprung=!!click[k];
    const window=sprung&&wedge(30*h+arm.from,30*h+arm.to,20.9,arm.back);
    if (sprung && white) {
      const foot2=S.collar-rim.bite, reach=ri+.3-foot2, half=reach/Math.tan(rim.slope)/S.collar*180/PI, nose=.25/S.collar*180/PI, at=(r,a)=>[r*cos(rad(a)),r*sin(rad(a))];
      leaf=union(wedge(mid-half-nose-.3,30*h+arm.to+1,ri,ri+arm.thick),[[at(foot2,mid-nose),at(foot2,mid+nose),at(ri+.3,mid+nose+half),at(ri+.3,mid-nose-half)]]);
      plain=difference(body,window); body=union(plain,leaf); foot=difference(foot,window);
    }
    const holes=spots(k,h,w).map(([x,y,a])=>hex(x,y,peg.r+.05,a)), sole=union(foot,body), bends=[circle(ra),circle(rb),...inner.map(l=>[...l,l[0]])];
    const slope=(x,y)=>{ const e=d(x,y); return e>lead.in-.02?S.half:S.half-(lead.in-e)*lead.down/lead.in; };
    // The red half is hollowed a little over the spring, so that the spring swings free.
    const over=sprung&&!white?wedge(30*h+arm.from-1,30*h+arm.to+1,ri-.3,arm.back+.3):null;
    const slabs=[{region:difference(sole,...holes,...(over?[over]:[])),z0:0,z1:.8,c0:.3,rim:sole},{region:foot,z0:.8,z1:top},{region:difference(body,...holes),z0:.8,z1:peg.deep}];
    if (over) slabs.push({region:difference(intersection(sole,over),...holes),z0:.4,z1:.8});
    // A groove round the hub marks the red side. Fingers can feel it.
    const line=white?null:intersection(inner.length?offset(skin,-lead.in-.1):skin,ring(25.8,27.4));
    slabs.push({region:body,z0:peg.deep,z1:low-.1},{region:plain||(line?.length?difference(body,line):body),z0:low-.1,z1:slope});
    if (leaf) slabs.push({region:leaf,z0:low-.1,z1:S.half-.2});
    if (line?.length) slabs.push({region:line,z0:low-.1,z1:S.half-.8});
    return stack(slabs,{creases:bends});
  }
  // ---- Half a hub, drawn cut face down: first x, second minus z, height y less the face gap ----
  const arc=(r,x)=>sqrt(max(0,r*r-x*x)), lines=(r,z0,z1,b,n,r1=r)=>{     // bends of a round wall
    const t=Math.asin(b/r); return Array.from({length:n+1},(_,i)=>cos(t+(PI-2*t)*i/n)).map(k=>[[r*k,z0],[r1*k,z1]]); };
  const fitOf=p=>({bear:max(.15,p.clearance-.15),slip:.15});
  const deep=p=>S.face+S.lip+(S.head-S.axle)+1.2+.15+fitOf(p).slip;   // ceiling of the axle slot
  // Outline of the collar as [x,y] points, from the cut to the top. Twelve dents, one in the
  // middle of every 30 degrees. They are the same seen from either side.
  const wide=rim.dent/Math.tan(rim.slope)/S.collar;
  const at=(r,t)=>[r*cos(t),r*sin(t)];
  const rimTop=(()=>{ const t0=rad(15)+wide,list=[t0]; for (const j of [45,75]) { for (const a of [-1,0,1]) list.push(rad(j)+a*wide); } for (let t=25;t<90;t+=5) if (![45,75].some(j=>Math.abs(t-j)<6)) list.push(rad(t));
    list.push(PI/2); list.sort((x,y)=>x-y); return list.map(t=>at([45,75].some(j=>Math.abs(t-rad(j))<1e-9)?S.collar-rim.dent:S.collar,t)); })();
  const along=(line,x)=>{ x=Math.abs(x); for (let i=1;i<line.length;i++) { const [a,c]=line[i-1],[u,v]=line[i]; if ((a-x)*(u-x)<=1e-12) return a===u?v:c+(v-c)*(x-a)/(u-a); } return x>line[0][0]?line[0][1]:line.at(-1)[1]; };
  function hub(p) {
    const {core,hook,wide:fat,neck,collar,half,ball:R,top,face:g}=S,f=fitOf(p),sn=S.axle+f.bear,sh=S.head+f.bear,b=g+.85,rc=hook+fat-neck,roof=deep(p);
    const slot=r=>union(disc(0,0,r,32),rect(-r,-30,r,0)),Sn=slot(sn),Sh=slot(sh), dent=at(collar-rim.dent,rad(15)),edge=rimTop[0];
    const open=k=>[[[core*k,-fat],[hook*k,-fat],[rc*k,-neck],[40*k,-neck],[40*k,neck],[rc*k,neck],[hook*k,fat],[core*k,fat]]];
    // Arrow heads beside the cut, on both faces of the collar.
    const head={x0:15.6,x1:20.2,deep:.8,slope:.95}, arrow=(i,k)=>rect(min(i*head.x0,i*head.x1),min(k*(half-head.deep),k*half),max(i*head.x0,i*head.x1),max(k*(half-head.deep),k*half));
    const arrows=[1,-1].flatMap(i=>[1,-1].map(k=>arrow(i,k))), tip=x=>b+(head.x1-Math.abs(x))*head.slope;
    const whole=difference(intersection(union(disc(0,0,R,96),rect(-collar,-half,collar,half)),rect(-40,-top,40,top)),open(1),open(-1),...arrows), face=difference(whole,Sn);
    const X0=arc(core,b),Xh=arc(hook,b),Xr=arc(rc,b),rs=v=>hook+fat-min(fat,max(neck,Math.abs(v))), out=x=>along(rimTop,x);
    const low=[...[2.75,6,9].map(t=>at(collar,rad(t))),at(collar,rad(15)-wide),dent], flank=[dent,edge];
    low[0]=[arc(collar,b),b];
    const slabs=[],bends=[], off=h=>typeof h==="function"?(x,y)=>h(x,y)-g:h-g, add=(region,z0,z1)=>{ if (region.length) slabs.push({region,z0:off(z0),z1:off(z0===b&&typeof z1==="function"?(x,y)=>max(b,z1(x,y)):z1)}); };
    const holed=(region,z1)=>{ add(difference(region,Sh),b,z1); add(intersection(region,Sh),roof,z1); };
    const bevel=.8,d=PuzzleSolid.distance(whole), chamfer=(x,y)=>{ const e=d(x,y); return e>bevel-.02?0:bevel-e; };
    slabs.push({region:face,z0:chamfer,z1:b-g}); for (const l of offset(whole,-bevel)) bends.push([...l,l[0]]);
    holed(rect(-X0,-fat,X0,fat),x=>arc(core,x)); bends.push(...lines(core,-fat,fat,b,16));
    const Xn=dent[0],box=(x0,x1,v0,v1)=>rect(min(x0,x1),min(v0,v1),max(x0,x1),max(v0,v1));
    for (const k of [1,-1]) {
      const plate=box(-Xn,Xn,k*fat,k*half), marks=arrows.filter((_,i)=>(i%2?-1:1)===k);
      holed(difference(plate,...marks),out); for (const m of marks) add(m,tip,out);
      const arch=[[[-Xh,k*fat],[Xh,k*fat],[Xr,k*neck],[-Xr,k*neck]]];
      add(arch,(x,v)=>{ const y=arc(rs(v),x); return y<b+.06?b:y; },out); add(difference(box(-Xn,Xn,k*neck,k*fat),arch),b,out);
      for (const i of [1,-1]) {
        add(box(i*Xn,i*low[0][0],k*neck,k*half),b,x=>along(low,x)); add(box(i*Xn,i*edge[0],k*neck,k*half),x=>along(flank,x),out);
        for (const [x] of [...low.slice(1,-1),...rimTop]) bends.push([[i*x,k*neck],[i*x,k*half]]);
      }
      bends.push(...lines(hook,k*fat,k*neck,b,20,rc));
      // The grip: a bar along the cut. Its ends point at the two cracks that must line up.
      const tall=7.5,blunt=4.3,grip=intersection(disc(0,0,R-.02,96),box(-40,40,k*half,k*top));
      holed(grip,(x,v)=>min(tall,blunt+R-hypot(x,v),tall+12-Math.abs(v)));
      bends.push(circle(R+blunt-tall),[[-16,k*12],[16,k*12]]);
      for (const i of [1,-1]) bends.push([12,12.33,12.67,13].map(v=>[i*sqrt(1.6*v+.64),k*v]));
    }
    add(difference(intersection(Sh,rect(-40,-top,40,40)),Sn),b,(x,v)=>g+S.lip+max(0,(v>0?hypot(x,v):Math.abs(x))-sn));
    return stack(slabs,{creases:bends});
  }
  function axle(p) {
    const f=fitOf(p),{axle:r,head:R}=S,e=1.2,up=S.face+S.lip-f.bear+f.slip,L=2*(up+R-r+e),q=ring(r,R,48),d=(x,y)=>min(R,max(r,hypot(x,y)));
    return {long:L,mesh:stack([{region:disc(0,0,r,48),z0:0,z1:L},{region:q,z0:.4,z1:(x,y)=>e+R-d(x,y)},
      {region:disc(0,0,R,48),z0:0,z1:.4,c0:.3},{region:q,z0:(x,y)=>L-e-R+d(x,y),z1:L}])};
  }
  // The plug stands behind the axle in the slot. It prints on its broad back.
  function plug(p) {
    const f=fitOf(p),s=.08,w=S.head+f.bear-s,n=S.axle+f.bear-s,z0=S.head+f.slip,z1=S.top,back=deep(p)-.1,e=back-(S.face+S.lip+w-n)-.05,all=rect(-w,z0,w,z1);
    const ribs=[-1,1].flatMap(k=>[z0+2,z1-2].map(z=>disc(k*(w-.42),z,.6,12)));
    return stack([{region:union(all,...ribs),z0:0,z1:e,c0:.3,rim:all},{region:all,z0:e,z1:(x,y)=>e+w-max(n,Math.abs(x))},
      {region:rect(-n,z0,n,z1),z0:e,z1:back-S.face-.05}],{creases:[[[n,z0],[n,z1]],[[-n,z0],[-n,z1]]]});
  }
  // A six-sided peg, printed lying on a flat.
  const pin=()=>{ const r=peg.r,a=r/sqrt(3),w=2*a-.1,g=(x,y)=>max(0,Math.abs(y)-a)*sqrt(3);
    return stack([{region:rect(0,-w,peg.long,w),z0:g,z1:(x,y)=>2*r-g(x,y)}],{creases:[[[0,a],[peg.long,a]],[[0,-a],[peg.long,-a]]]}); };
  const turnX=[1,0,0,0,0,1,0,-1,0];      // print pose of a hub half to the finished pose
  const made=new Map();                   // one print serves every seed, so draw it once
  function parts(widths,p) { const id=widths+"|"+p.clearance; if (!made.has(id)) made.set(id,draw(widths,p)); return made.get(id); }
  function draw(widths,p) {
    const [yellow,,,red]=PuzzleLab.colors,pale="#f2efe6",list=[],seat={};
    const add=(name,mesh,color,m,t,body)=>{
      const {lo,hi}=PuzzleGeometry.bounds(mesh.v); list.push(PuzzleGeometry.part(name,mesh,color,lo.map((x,i)=>(x+hi[i])/2))); seat[name]={m,t,body}; };
    const half=hub(p),key=plug(p),rod=axle(p),back=deep(p)-.1, spin=[-1,0,0,0,-1,0,0,0,1];
    const mul=(a,b)=>[0,1,2].flatMap(i=>[0,1,2].map(j=>a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j])), up=[1,0,0,0,0,-1,0,1,0];
    add("Hub back",half,yellow,turnX,[0,S.face,0],"A"); add("Hub front",half,yellow,mul(spin,turnX),[0,-S.face,0],"B");
    add("Axle",rod.mesh,PuzzleLab.dark,turnX,[0,-rod.long/2,0],"A");
    add("Plug back",key,yellow,up,[0,back,0],"A"); add("Plug front",key,yellow,mul(spin,up),[0,-back,0],"B");
    let h=0; widths.forEach((w,k)=>{
      const face=slice(k,h,w,p),under=slice(k,h,w,p,true);
      add("Red "+(k+1),face,red,[1,0,0,0,1,0,0,0,1],[0,0,0],k);
      add("White "+(k+1),{v:under.v.map(([x,y,z])=>[x,-y,z]),f:under.f.map(([a,b,c])=>[a,c,b])},pale,[1,0,0,0,-1,0,0,0,-1],[0,0,0],k);
      spots(k,h,w).forEach(([x,y,a],i)=>{ const q=rad(a);      // lying peg: its length becomes z
        add("Peg "+(k+1)+"abc"[i],pin(),PuzzleLab.dark,[0,-sin(q),cos(q),0,cos(q),sin(q),-1,0,0],[x-peg.r*cos(q),y-peg.r*sin(q),peg.long/2],k); });
      h+=w; });
    return {list,seat};
  }
  globalThis.HeartMesh={parts,S,click,arm,lead,rim,slice,whole,sector,hub,axle,plug,pin,spots,peg,upTo,deep,fitOf};
})();
