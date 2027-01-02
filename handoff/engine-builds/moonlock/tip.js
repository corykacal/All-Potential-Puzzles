// Can the loose lid be tipped or shifted out past a moon that still leans on it?
//
//   node lab/engine/moonlock/tip.js            both gaps, normal and loose
//   reach({gap,moons,...})                     every pose the lid can get to
//
// The lid is taken as a turned part, so a pose has five numbers: tilt about x and y, shift along x
// and y, and height. Starting at rest, this floods through all poses in small steps.
// The lid is made 0.2 mm smaller all round first. That makes narrow ways wider, so none is
// lost between two steps, and it stands for wear. The lid is out once it has
// risen 10 mm, for then its rim is above every moon.
//
// One leaning moon is the weakest case. Every moon that shows a whole place to the lid
// fills the same 60 degree piece of its disc there, whatever its other bites are, and
// more moons only take space away. So one such piece, alone, stands for every position of
// the puzzle in which the lid must stay in.
"use strict";
const tau=2*Math.PI, rad=Math.PI/180, R=20, D=36.25;

// Radius over height of the lid and of the well, as in moonlock-mesh.js. test.js makes sure
// that they agree with the printed shapes. The skirt counts only down to its bevel. The lid
// counts as an empty tube with a brim: everything within 14.2 mm of its axis, where the
// windows are, and the handle on top are left out. They could only get in the way, so a lid
// that stays in without them stays in with them.
const tube=14.2;
function shapes(gap,smaller,skirtEnd) {
  const m=smaller, k=m*(Math.SQRT2-1);
  const lid=[[17.5-m,skirtEnd+m],[17.5-m,17.5+k],[20-m,20+k],[20-m,20.3-k],[19.5-k,20.8-m]];
  const lidR=z=>z<skirtEnd+m?-1:z<17.5+k?17.5-m:z<20+k?17.5-m+(z-17.5-k):z<20.3-k?20-m:z<20.8-m?20-m-(z-20.3+k):-1;
  const zp=17.4+gap, wellR=z=>z<2.6||z>22?99:z<zp?17.5+gap:z>21.2?20+gap+z-21.2:Math.min(20+gap,17.5+gap+z-zp);
  return {lid,lidR,wellR,edges:[[17.5+gap,zp],[20+gap,21.2],[20.8+gap,22],[17.5+gap,2.6]]};
}
// A piece of a moon that faces the lid, 60 degrees wide, as a closed outline.
const leaning=[[...Array.from({length:25},(_,i)=>{ const a=(180-30+2.5*i)*rad; return [D+R*Math.cos(a),R*Math.sin(a)]; }),[D-8*Math.cos(30*rad),-8*Math.sin(30*rad)],[D-8*Math.cos(30*rad),8*Math.sin(30*rad)]]];

function reach({gap=.35,moons=[leaning],smaller=.2,skirtEnd=3.6,step={tilt:.5*rad,shift:.2,lift:.25},flat=false,limit=3e6,out=10}={}) {
  const {lid,lidR,wellR,edges}=shapes(gap,smaller,skirtEnd), around=40;
  const A=Array.from({length:around},(_,i)=>[Math.cos(tau*i/around),Math.sin(tau*i/around)]);
  const own=lid.flatMap(([r,z])=>A.map(([c,s])=>[r*c,r*s,z-20])), rims=edges.flatMap(([r,z])=>A.map(([c,s])=>[r*c,r*s,z]));
  const inside=(poly,x,y)=>{ let odd=false; for (const l of poly) for (let i=0,j=l.length-1;i<l.length;j=i++) if ((l[i][1]>y)!==(l[j][1]>y) && x<(l[j][0]-l[i][0])*(y-l[i][1])/(l[j][1]-l[i][1])+l[i][0]) odd=!odd; return odd; };
  // Points along the lower edge of each moon, close to the lid. 0.4 mm bevel included.
  const edge=moons.flatMap(poly=>poly.flatMap(l=>l.flatMap((p,i)=>{ const q=l[(i+1)%l.length],n=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/1.5); return Array.from({length:n},(_,k)=>[p[0]+(q[0]-p[0])*k/n,p[1]+(q[1]-p[1])*k/n,22.8]); }))).filter(p=>Math.hypot(p[0],p[1])<24);
  function free(a,b,x,y,h) {
    const t=Math.hypot(a,b),c=Math.cos(t),s=t?Math.sin(t)/t:1,k=t?(1-c)/t/t:.5;
    const m0=c+a*a*k,m1=a*b*k,m2=b*s,m4=c+b*b*k,m5=-a*s,m6=-b*s,m7=a*s,Z=20+h;
    for (const [u,v,w] of own) {
      const X=m0*u+m1*v+m2*w+x,Y=m1*u+m4*v+m5*w+y,z=m6*u+m7*v+c*w+Z;
      if (z<22) { const r=wellR(z); if (X*X+Y*Y>r*r) return false; }
      else if (z>22.8 && z<28.7) for (const poly of moons) if (X*X+Y*Y>200 && inside(poly,X,Y)) return false;
    }
    for (const list of [rims,edge]) for (const [u,v,w] of list) {
      const X=u-x,Y=v-y,z=w-Z,p=m0*X+m1*Y+m6*z,q=m1*X+m4*Y+m7*z,r=lidR(m2*X+m5*Y+c*z+20);
      const e=p*p+q*q; if (e<r*r && r>0 && e>tube*tube) return false;
    }
    return true;
  }
  // Flood. Each step changes one number, or a tilt together with a shift or the height.
  const seen=new Set(),queue=[[0,0,0,0,1]],key=q=>(((q[0]+64)*128+q[1]+64)*128+q[2]+64)*128*128+(q[3]+64)*128+q[4], most={lift:0,tilt:0,shift:0}, wall=[];
  seen.add(key(queue[0])); const units=[]; const axes=flat?[1,2,4]:[0,1,2,3,4];
  for (const i of axes) for (const d of [1,-1]) { const u=[0,0,0,0,0]; u[i]=d; units.push(u); if (i<2) for (const j of axes) if (j>1) for (const e of [1,-1]) { const w=[...u]; w[j]=e; units.push(w); } }
  let escaped=false;
  for (let n=0;n<queue.length && n<limit && !escaped;n++) {
    const p=queue[n];
    for (const u of units) {
      const q=p.map((x,i)=>x+u[i]); if (q[4]<-2 || q.some((x,i)=>Math.abs(x)>60)) continue;
      const k=key(q); if (seen.has(k)) continue; seen.add(k);
      if (!free(q[0]*step.tilt,q[1]*step.tilt,q[2]*step.shift,q[3]*step.shift,q[4]*step.lift)) { if (seen.size%97===0) wall.push(q); continue; }
      queue.push(q); const lift=q[4]*step.lift, tilt=Math.hypot(q[0],q[1])*step.tilt/rad, shift=Math.hypot(q[2],q[3])*step.shift;
      if (lift>most.lift) { most.lift=lift; most.top=q; } if (tilt>most.tilt) { most.tilt=tilt; most.lean=q; } if (shift>most.shift) { most.shift=shift; most.side=q; }
      if (lift>=out) { escaped=true; break; }
    }
  }
  const pose=q=>{ const a=q[0]*step.tilt,b=q[1]*step.tilt,t=Math.hypot(a,b); return {rotate:t,axis:t?[a,b,0]:[0,0,1],pivot:[0,0,20],dx:q[2]*step.shift,dy:q[3]*step.shift,dz:q[4]*step.lift}; };
  return {escaped,poses:queue.length,full:queue.length>=limit,lift:+most.lift.toFixed(2),tilt:+most.tilt.toFixed(1),shift:+most.shift.toFixed(2),extremes:[most.top,most.lean,most.side].filter(Boolean).map(pose),wall:wall.map(pose)};
}
module.exports={reach,leaning};
if (require.main===module) {
  const show=(name,o)=>{ const t=Date.now(),r=reach(o); console.log(name+": "+(r.escaped?"OUT":"stays in")+", "+r.poses+" poses, lift "+r.lift+" mm, tilt "+r.tilt+" degrees, shift "+r.shift+" mm ("+(Date.now()-t)+" ms)"+(r.full?" NOT FINISHED":"")); };
  for (const flat of [true,false]) for (const gap of [.35,.55]) show((flat?"in one plane":"all ways")+", gap "+gap,{gap,flat});
  show("no moon leaning",{moons:[],flat:true}); show("skirt only 3 mm deep",{skirtEnd:14.5,flat:true});
}
