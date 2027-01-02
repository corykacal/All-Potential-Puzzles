// Second check for the Stopper sets. Uses the solver text of lab/engine/stopper/test.js unchanged (plastic, held, finished, unbuild),
// which shares no code with stopper_sets.cpp. Run: node check.js sets.json [fewest]
// For every challenge: lists all finished boxes, tries to take each one apart, compares the counts. With "fewest" also the slides.
// Then it replays the stored solution move by move with its own rules and checks that the finished box cannot sink.
"use strict";
const fs=require("fs"),vm=require("vm"),src=fs.readFileSync("/home/user/work/lab/engine/stopper/test.js","utf8");
const a=src.indexOf("const here="),b=src.indexOf("function cellsOf");
const body=src.slice(a,b).replace("const here=__dirname,","const ")+"\n;globalThis.T={plastic,finished,unbuild,held,bit,step,floor,below};";
vm.runInThisContext("(()=>{"+body+"})()");
const {plastic,finished,unbuild,bit,step,below}=globalThis.T, d=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), want=process.argv[3]==="fewest", only=process.argv[4];
const hole=[]; d.box.hole.forEach((r,y)=>[...r].forEach((c,x)=>{ if(c==="O") hole.push([x,y]); }));
const dir={right:[1,0,0],left:[-1,0,0],back:[0,1,0],forward:[0,-1,0],up:[0,0,1],down:[0,0,-1]}, solid=plastic(hole); let bad=0;
for (const c of d.challenges) {
  if (only && c.blocks!==only) continue;
  const t0=Date.now(), blocks=[...c.blocks].map(n=>d.pool.find(p=>p.name===n).cells), {found}=finished(blocks,hole);
  const key=f=>f.map(String).join(), real=[...c.blocks].map(n=>{ let m=0n; [...c.finished].forEach((ch,i)=>{ if(ch===n) m|=bit(i%3,Math.floor(i/3)%3,Math.floor(i/9)); }); return m; });
  let can=0,right=false,slides=null; const note=[];
  for (const f of found) { const mine=key(f)===key(real); if (mine) { right=true; if (!want) continue; } const n=unbuild(f,solid); if (n>=0) { if (mine) slides=n; else can++; } }
  if (!right) note.push("stored finish is not in the list"); if (found.length!==c.paper) note.push("paper "+found.length+" not "+c.paper); if (can) note.push(can+" false boxes can be built");
  if (want && slides!==c.slides) note.push("slides "+slides+" not "+c.slides);
  // replay
  const now=blocks.map(()=>0n);
  for (const m of c.solution) { const i=c.blocks.indexOf(m.block), to=m.to.reduce((s,p)=>s|bit(...p),0n); let rest=solid; now.forEach((x,j)=>{ if (j!==i) rest|=x; });
    if (m.way==="in") { let x=to; while (x&below) { if (x&rest) note.push("blocked on the way in"); x<<=step.z; } if (now[i]) note.push("already in"); }
    else { const v=dir[m.way], s=BigInt(v[0])*step.x+BigInt(v[1])*step.y+BigInt(v[2])*step.z; let x=now[i]; for (let n=0;n<m.cubes;n++) { x=s>0n?x<<s:x>>-s; if (x&rest) note.push("blocked at "+m.block+" "+m.way); } if (x!==to) note.push("does not arrive"); }
    now[i]=to; }
  if (key(now)!==key(real)) note.push("replay ends elsewhere");
  // nothing may sink: every block rests on the floor or on a block that rests
  const held=real.map(()=>false); for (let go=true;go;) { go=false; real.forEach((m,i)=>{ if (held[i]) return; const low=m>>step.z, onFloor=(m&((1n<<(step.z))-1n))!==0n; if (onFloor || real.some((o,j)=>j!==i&&held[j]&&(low&o)) ) { held[i]=true; go=true; } }); } if (held.includes(false)) note.push("a block floats");
  if (note.length) bad++; console.log(c.blocks,found.length,"on paper,",found.length-1,"false ones tried",want?", fewest "+slides:"",note.length?"WRONG: "+[...new Set(note)].join("; "):"ok",((Date.now()-t0)/1000).toFixed(1)+" s");
}
console.log(bad?bad+" WRONG":"all "+(only?1:d.challenges.length)+" agree"); process.exit(bad?1:0);
