// Write the whole state graph of a puzzle so that difficulty.py can measure it.
//   node lab/difficulty.js FAMILY [--seeds 0-9] [--levels 0-3] [--set key=value] [--cap 400000]
//   node lab/difficulty.js lab/engine/tumble --seeds 42        any folder whose puzzle has a rig
// Each line is one puzzle:
//   {name,family,seed,level,grade,states,goals,pieces:[names],from:[],to:[],piece:[]}
// State 0 is the start. Moves out of a goal are left out because play ends there.
// grade is the number that the website shows for this puzzle.
//
// An adapter turns one generated result into {start, moves(state), won(state)}. A state is a
// string. A move is [piece, next state], where piece is what the hand takes hold of:
// a bar, a disc, a knob, a line of tiles. In Tilt every hand motion moves the whole tray.
"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=fs.existsSync(path.join(__dirname,"../docs"))?path.join(__dirname,".."):process.env.PUZZLES;

const letter=i=>String.fromCharCode(65+i);
const adapters={
  sliders({layout:{side:n,bars,start}}) {
    const cells=([axis,lane,len],t)=>Array.from({length:len},(_,k)=>axis==="x"?lane*n+t+k:(t+k)*n+lane);
    return {start:start.join(),won:s=>+s.split(",")[0]===n-2,
      *moves(s) {
        const at=s.split(",").map(Number), full=new Set(bars.flatMap((b,i)=>cells(b,at[i])));
        for (let i=0;i<bars.length;i++) for (const d of [-1,1]) {
          const t=at[i]+d;
          if (t<0 || t+bars[i][2]>n) continue;
          const own=new Set(cells(bars[i],at[i]));
          if (cells(bars[i],t).some(c=>full.has(c) && !own.has(c))) continue;
          const to=at.slice(); to[i]=t;
          yield [letter(i),to.join()];
        }
      }};
  },
  ferry({layout:{start,goal,packing},recipe}) {
    // Masks of cells can pass 32 bits on the larger trays.
    const n=recipe.params.side&&recipe.params.kit==="Generated"?recipe.params.side:5;
    const cells=m=>{ const out=[]; for (let b=BigInt(m),i=0;b;b>>=1n,i++) if (b&1n) out.push(i); return out; };
    const target=new Set(cells(goal)), shapes=packing.map(m=>cells(m));
    return {start:shapes.map(s=>s.join(".")).join("|"),
      won:s=>!s.split(/[|.]/).some(c=>target.has(+c)),
      *moves(s) {
        const at=s.split("|").map(p=>p.split(".").map(Number)), full=new Set(at.flat());
        for (let i=0;i<at.length;i++) for (const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]) {
          const own=new Set(at[i]);
          if (at[i].some(c=>{ const x=c%n+dx,y=Math.floor(c/n)+dy; return x<0||y<0||x>=n||y>=n||full.has(x+n*y)&&!own.has(x+n*y); })) continue;
          const to=at.slice(); to[i]=at[i].map(c=>c+dx+n*dy);
          yield [letter(i),to.map(p=>p.join(".")).join("|")];
        }
      }};
  },
  dials({layout:{tracks}}) {
    const {practice}=PuzzleLab.engines.dials;
    const turns=tracks.flatMap((_,disc)=>[1,-1].map(turn=>({disc,turn})));
    return {start:JSON.stringify(practice.start(tracks)),won:s=>practice.solved(JSON.parse(s)),
      *moves(s) {
        const state=JSON.parse(s);
        for (const m of [...turns,{slide:1},{slide:-1}]) {
          const r=practice.act(tracks,state,m);
          if (!r.why) yield [m.slide?"pin":"disc "+(m.disc+1),JSON.stringify(r.state)];
        }
      }};
  },
  breakwater({layout:{n,start,goal},recipe}) {
    // Two parallel dominoes turn together. The piece is the square they fill.
    const engine=PuzzleLab.engines.breakwater, guard=recipe.params.rule==="Protected";
    return {start,won:s=>s===goal,*moves(s) {
      const frame=engine.frame(s,n,guard);
      for (const [x,y] of frame.legal) yield [x+","+y,engine.flip(s,n,x,y)];
    }};
  },
  tilt({layout:{rooms,start,goal}}) {
    const ways={U:[0,-1],R:[1,0],D:[0,1],L:[-1,0]}, n=5;
    return {start:start.join(),won:s=>s===goal.join(),*moves(s) {
      for (const [d,[dx,dy]] of Object.entries(ways)) yield ["tray",s.split(",").map((c,i)=>{
        let x=c%n,y=Math.floor(c/n);
        while (rooms[i][y+dy]?.[x+dx]===".") { x+=dx; y+=dy; }
        return n*y+x;
      }).join()];
    }};
  },
  roll({layout:{side,from,to,edges,start,goal}}) {
    const {tip}=PuzzleLab.engines.roll, step={N:[0,1],E:[1,0],S:[0,-1],W:[-1,0]};
    const near=new Map();
    const name=i=>[i%side-2,2-Math.floor(i/side)];
    for (const [a,b] of edges) for (const [u,v] of [[a,b],[b,a]]) near.set(u,[...(near.get(u)||[]),v]);
    return {start:JSON.stringify([from,start]),won:s=>{ const [at,face]=JSON.parse(s); return at===to && face[2]===goal[2]; },
      *moves(s) {
        const [at,face]=JSON.parse(s), [x,y]=name(at);
        for (const b of near.get(at)||[]) {
          const [u,v]=name(b), d=Object.keys(step).find(k=>step[k][0]===u-x && step[k][1]===v-y);
          yield ["die",JSON.stringify([b,tip(face,d)])];
        }
      }};
  },
  loop({layout}) {
    const {legal}=PuzzleLab.engines.loop;
    return {start:String(layout.start),won:s=>+s===layout.goal,*moves(s) {
      for (let i=0;i<12;i++) if (layout.active>>i&1 && legal(layout,s^(1<<i))) yield ["knob "+i,String(s^(1<<i))];
    }};
  },
  quilt({layout}) {
    const lines=QuiltSearch.moves(layout);
    return {start:String(layout.start),won:s=>+s===layout.goal,*moves(s) {
      for (const m of lines) yield [m.axis+m.mask,String(QuiltSearch.step(layout,+s,m))];
    }};
  }
};
function byRig(result) {
  const rig=PuzzleRig.rigOf(result), text=JSON.stringify;
  return {start:text(rig.start),won:s=>!!rig.won(JSON.parse(s)),*moves(s) {
    for (const m of rig.moves(JSON.parse(s)))
      yield [m.part||[...new Set(m.path.flatMap(p=>Object.keys(p)))].sort().join("+")||"hand",text(m.to)];
  }};
}

function graph({start,moves,won},cap) {
  const index=new Map([[start,0]]), states=[start], goals=[], pieces=new Map(), from=[],to=[],piece=[];
  for (let a=0;a<states.length;a++) {
    if (won(states[a])) { goals.push(a); continue; }
    for (const [name,next] of moves(states[a])) {
      let b=index.get(next);
      if (b===undefined) {
        if (states.length>=cap) return null;
        index.set(next,b=states.length); states.push(next);
      }
      if (!pieces.has(name)) pieces.set(name,pieces.size);
      from.push(a); to.push(b); piece.push(pieces.get(name));
    }
  }
  return {states:states.length,goals,pieces:[...pieces.keys()],from,to,piece};
}

function load(folder) {
  if (fs.existsSync(path.join(root,folder,path.basename(folder)+".js"))) {
    require(path.join(root,"lab/engine/load.js"));
    const before=new Set(Object.keys(PuzzleLab.engines)), id=path.basename(folder), dir=path.join(root,folder);
    for (const f of [id+"-mesh.js",id+".js"]) if (fs.existsSync(path.join(dir,f))) require(path.join(dir,f));
    return PuzzleLab.engines[id]?id:Object.keys(PuzzleLab.engines).find(k=>!before.has(k));
  }
  const page=fs.readFileSync(path.join(root,"docs/index.html"),"utf8");
  for (const [,f] of page.matchAll(/<script defer src="([^"]+)"/g)) {
    if (f==="play-steps.js") break;
    require(path.join(root,"docs",f));
  }
  return folder;
}
const range=text=>text.split(",").flatMap(t=>{ const [a,b=a]=t.split("-").map(Number); return Array.from({length:b-a+1},(_,i)=>a+i); });

function main(argv) {
  const opt={seeds:"42",levels:"0-3",cap:"400000"}, set={}, plain=[];
  for (let i=0;i<argv.length;i++) {
    if (!argv[i].startsWith("--")) plain.push(argv[i]);
    else if (argv[i]==="--set") { const [k,v]=argv[++i].split("="); set[k]=v!=="" && !isNaN(v)?+v:v; }
    else { const k=argv[i].slice(2); opt[k]=argv[++i]; }
  }
  for (const folder of plain) {
    const family=load(folder);
    for (const seed of range(opt.seeds)) for (const level of range(opt.levels)) {
      const name=family+" "+seed+" "+["Easy","Medium","Hard","Expert"][level];
      let r;
      try { r=PuzzleLab.generate(family,level,1,seed,set,"none"); } catch (e) { console.error(name+": "+e.message); continue; }
      const puzzle=adapters[family]?adapters[family](r):r.rig?byRig(r):null;
      if (!puzzle) { console.error(family+" has no adapter and no rig."); break; }
      const g=graph(puzzle,+opt.cap);
      if (!g) { console.error(name+": more than "+opt.cap+" states."); continue; }
      const grade=r.difficulty||{value:r.metric[0],unit:r.metric[1]};
      fs.writeSync(1,JSON.stringify({name,family,seed,level,grade:[grade.value,grade.unit],...g})+"\n");
    }
  }
}
module.exports={adapters,byRig,graph,load,root};
if (require.main===module) main(process.argv.slice(2));
