// Can a leaning cage cheat? If one finger could run a level ahead of the others,
// the lock would be gone. Run: node lab/engine/birdcage/lean.js [seed] [level] [gap]
// The cage is tipped as far as the posts let it, in 8 directions, at every place on
// the way out. Then every turn and lift that the rule forbids is swept again.
"use strict";
const {load,rigOf}=require("../load.js"),{straight,turn,resting}=require("../sweep.js");
function lean({seed=42,level=3,clearance=.6,every=1}={}) {
  const {result:r}=load(__dirname,{seed,level,set:{clearance}}),rig=rigOf(r),M=BirdCageMesh,D=M.D,L=r.layout,A=L.headings,step=2*Math.PI/A;
  const P=Object.fromEntries(r.parts.map(p=>[p.name,PuzzleCheck.world(p)])),cage=P.Cage,posts=M.names.map(n=>P[n]),top=M.top;
  // Guides touch near both ends, so they alone hold the lean under this angle.
  const guide=D.collar.guide-1.5,most=2*clearance/guide,spread=1.5*(D.far+D.R)*most;
  const at=(i,a)=>({rotate:-a*step,pivot:[...M.post(i),0]}),out={most,spread,tests:0,weakest:9,bad:[],leans:[]};
  let s=rig.start; const places=[s]; for (const id of rig.solution) { s=rig.moves(s).find(m=>m.id===id).to; if (!s.out) places.push(s); }
  places.forEach((s,k)=>{
    if (k%every) return;
    const legal=new Set(BirdCage.steps(L,s.z,s.a).filter(m=>m.n===1).map(m=>m.i+":"+m.e));
    for (let d=0;d<8;d++) for (const up of [-2,0,2]) {
      const w=d*Math.PI/4,axis=[Math.cos(w),Math.sin(w),0];
      let pose=null,f; for (f of [1,.8,.6,.4,.2]) { const q={rotate:most*f,axis,pivot:[0,0,top+guide/2],dz:s.z*D.pitch+up*f}; if (posts.every((p,i)=>resting(cage,p,{poseA:q,poseB:at(i,s.a[i]),grid:.25})<.05)) { pose=q; break; } }
      if (!pose) continue; out.leans.push(most*f);
      const tell=(what,width)=>{ out.tests++; out.weakest=Math.min(out.weakest,width); if (width<.6) out.bad.push("place "+k+" lean "+d+"/"+up+": "+what+" "+width.toFixed(2)); };
      posts.forEach((p,i)=>{ for (const e of [1,-1]) if (!legal.has(i+":"+e)) tell("turn "+M.names[i]+" "+e,turn(p,cage,{axis:[0,0,1],pivot:[...M.post(i),0],angle:-e*step},{poseA:at(i,s.a[i]),poseB:pose}).width); });
      for (const e of [1,-1]) if (!legal.has("-1:"+e) && s.z+e>=0) tell(e>0?"lift":"lower",Math.max(...posts.map((p,i)=>straight(cage,p,[0,0,e*D.pitch],{poseA:pose,poseB:at(i,s.a[i])}).width)));
    }
  });
  return out;
}
module.exports={lean};
if (require.main===module) {
  const [seed,level,clearance]=process.argv.slice(2).map(Number),r=lean({...(seed>=0&&{seed}),...(level>=0&&{level}),...(clearance&&{clearance})}),deg=x=>(x*180/Math.PI).toFixed(2);
  console.log((r.bad.length?"NO ":"yes")+"  leaning cage: guides allow "+deg(r.most)+" degrees at most, fingers then differ by "+r.spread.toFixed(1)+" mm of a "+BirdCageMesh.D.pitch+" mm level; largest lean that fits "+deg(Math.max(...r.leans))+"; "+r.tests+" forbidden moves stopped or not, weakest "+r.weakest.toFixed(2)+" mm");
  for (const b of r.bad.slice(0,12)) console.log("       "+b); process.exitCode=r.bad.length?1:0;
}
