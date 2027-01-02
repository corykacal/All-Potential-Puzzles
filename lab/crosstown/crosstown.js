// Crosstown: a peg stands in every maze, and every bar drives a whole row or column of pegs.
// The state is one stop per bar. Each maze tile is the rule between its row bar and its column bar.
(() => {
  "use strict";
  if (typeof require==="function") require("./crosstown-mesh.js");
  const range=n=>Array.from({length:n},(_,i)=>i);

  // ---- Tiles ---------------------------------------------------------------
  // A tile has n by n cells, numbered y*n+x. right[c] is a wall between c and c+1,
  // up[c] a wall between c and c+n. Every cell is open, so every stop is a legal place.
  const copy=t=>({right:t.right.slice(),up:t.up.slice()});
  function connected(t,n) {
    const seen=new Uint8Array(n*n),todo=[0]; seen[0]=1; let count=1;
    const go=c=>{ if (!seen[c]) { seen[c]=1; count++; todo.push(c); } };
    while (todo.length) {
      const c=todo.pop(),x=c%n;
      if (x<n-1 && !t.right[c]) go(c+1);
      if (x && !t.right[c-1]) go(c-1);
      if (c<n*n-n && !t.up[c]) go(c+n);
      if (c>=n && !t.up[c-n]) go(c-n);
    }
    return count===n*n;
  }
  // A quarter turn counterclockwise: cell (x,y) goes to (n-1-y,x).
  function turn(t,n,times=1) {
    for (let k=0;k<times;k++) {
      const s={right:new Uint8Array(n*n),up:new Uint8Array(n*n)};
      for (let y=0;y<n;y++) for (let x=0;x<n;x++) {
        if (x<n-1 && t.right[y*n+x]) s.up[x*n+n-1-y]=1;
        if (y<n-1 && t.up[y*n+x]) s.right[x*n+n-2-y]=1;
      }
      t=s;
    }
    return t;
  }

  // ---- Rule and solver -----------------------------------------------------
  // Bars 0..k-1 are the rows and slide left and right, bars k..2k-1 are the columns and slide
  // front and back. board[row*k+column] is the tile there, turned as it lies.
  const code=(s,n)=>s.reduceRight((a,x)=>a*n+x,0);
  const decode=(v,n,bars)=>range(bars).map(()=>{ const x=v%n; v=(v-x)/n; return x; });
  function open(board,n,k,s,bar,lower) { // May this bar pass between stops lower and lower+1?
    if (bar<k) { for (let c=0;c<k;c++) if (board[bar*k+c].right[s[k+c]*n+lower]) return false; }
    else for (let r=0;r<k;r++) if (board[r*k+bar-k].up[lower*n+s[r]]) return false;
    return true;
  }
  const startOf=(n,k)=>range(2*k).map(b=>b<k?n-1:0), goalOf=(n,k)=>Array(2*k).fill((n-1)/2);
  // One push slides one bar any distance. Breadth first over every reachable place.
  function solve(board,n,k,full=false) {
    const bars=2*k,total=n**bars,weight=range(bars).map(i=>n**i),s=new Array(bars);
    const far=new Int16Array(total).fill(-1),from=new Int32Array(total),queue=new Int32Array(total);
    const start=code(startOf(n,k),n),goal=code(goalOf(n,k),n);
    far[start]=0; queue[0]=start; let size=1;
    for (let h=0;h<size;h++) {
      const v=queue[h]; if (v===goal && !full) break;
      for (let b=0,q=v;b<bars;b++) { s[b]=q%n; q=(q-s[b])/n; }
      for (let b=0;b<bars;b++) for (const d of [1,-1]) {
        let u=v,x=s[b];
        for (;;) {
          const lower=d>0?x:x-1;
          if (lower<0 || lower>n-2 || !open(board,n,k,s,b,lower)) break;
          x+=d; u+=d*weight[b];
          if (far[u]<0) { far[u]=far[v]+1; from[u]=v; queue[size++]=u; }
        }
      }
    }
    if (far[goal]<0) return {pushes:-1,places:size};
    const route=[goal]; while (route[0]!==start) route.unshift(from[route[0]]);
    return {pushes:far[goal],places:size,route:route.map(v=>decode(v,n,bars))};
  }

  // ---- Generator -----------------------------------------------------------
  // Change a few walls at a time and keep what comes closer to the wanted number of pushes.
  function generate(n,k,want,seed,tries) {
    const rnd=PuzzleLab.random(seed),cells=n*n;
    const flip=t=>{ const w=rnd(2)?t.right:t.up; w[rnd(cells)]^=1; };
    const clean=t=>{ for (let i=0;i<n;i++) { t.right[i*n+n-1]=0; t.up[(n-1)*n+i]=0; } return t; };
    const fresh=share=>{ const t={right:new Uint8Array(cells),up:new Uint8Array(cells)};
      for (let i=0;i<cells*share;i++) { const s=copy(t); flip(s); clean(s); if (connected(s,n)) Object.assign(t,s); } return t; };
    // Open up the first guess until it can be solved at all.
    let share=.8,board,r,best;
    do { board=range(k*k).map(()=>fresh(share)); r=solve(board,n,k); share*=.7; } while (r.pushes<0);
    const cost=r=>r.pushes<0?Infinity:Math.abs(want-r.pushes);
    best=cost(r);
    for (let i=0;i<tries && best>0;i++) {
      const at=rnd(k*k),t=copy(board[at]); for (let j=rnd(3);j>=0;j--) flip(t); clean(t);
      if (!connected(t,n)) continue;
      const next=board.slice(); next[at]=t;
      const q=solve(next,n,k),c=cost(q);
      if (c<=best || c<best+4 && rnd(40)===0) { board=next; r=q; best=c; }
    }
    return tidy(board,n,k,r.pushes);
  }
  // Join lone posts to a neighbour where that leaves the shortest solution as long as it was.
  function tidy(board,n,k,pushes) {
    const lone=(t,x,y)=>!(t.right[(y-1)*n+x-1] || t.right[y*n+x-1] || t.up[(y-1)*n+x-1] || t.up[(y-1)*n+x]);
    board.forEach((t,at)=>{
      for (let y=1;y<n;y++) for (let x=1;x<n;x++) for (const [side,c] of [["up",(y-1)*n+x],["right",y*n+x-1],["up",(y-1)*n+x-1],["right",(y-1)*n+x-1]]) {
        if (!lone(board[at],x,y)) break;
        const s=copy(board[at]); s[side][c]=1;
        const next=board.slice(); next[at]=s;
        if (connected(s,n) && solve(next,n,k).pushes===pushes) board=next;
      }
    });
    return board;
  }
  // The same tiles laid out in other ways, from short to long. lay[i]=[tile,quarter turns].
  function cards(tiles,n,k,seed,count=8,tries=k===2?400:60) {
    const rnd=PuzzleLab.random(seed^0x5bd1),found=new Map();
    const turned=tiles.map(t=>range(4).map(q=>turn(t,n,q)));
    for (let i=0;i<tries;i++) {
      const order=range(k*k); for (let j=order.length-1;j>0;j--) { const m=rnd(j+1); [order[j],order[m]]=[order[m],order[j]]; }
      const lay=order.map(t=>[t,rnd(4)]),r=solve(lay.map(([t,q])=>turned[t][q]),n,k);
      if (r.pushes>3 && !found.has(r.pushes)) found.set(r.pushes,lay);
    }
    const list=[...found].sort((a,b)=>a[0]-b[0]);
    return range(Math.min(count,list.length)).map(i=>list[Math.round(i*(list.length-1)/Math.max(1,Math.min(count,list.length)-1))])
      .map(([pushes,lay])=>({pushes,lay}));
  }

  // ---- Moving model --------------------------------------------------------
  function rigFor(board,n,k,names,pitch,route) {
    const start=startOf(n,k),won=s=>s.every(x=>x===(n-1)/2);
    const shift=(s,b)=>(s[b]-start[b])*pitch;
    const poseBar=(s,b)=>b<k?{dx:shift(s,b)}:{dy:shift(s,b)};
    const driven=b=>range(k).map(i=>b<k?[b,i]:[i,b-k]);
    const pegs=(s,list)=>Object.fromEntries(list.flatMap(([r,c])=>["Peg","Cap"].map(w=>[names.peg(w,r,c),{dx:shift(s,r),dy:shift(s,k+c)}])));
    const part=(s,b)=>({[names.bar(b)]:poseBar(s,b),...pegs(s,driven(b))});
    const all=range(k).flatMap(r=>range(k).map(c=>[r,c]));
    const poseAll=s=>({...Object.fromEntries(range(2*k).map(b=>[names.bar(b),poseBar(s,b)])),...pegs(s,all)});
    const moved=(s,b,x)=>s.map((v,i)=>i===b?x:v);
    const ways=b=>b<k?["left","right"]:["toward you","away from you"];
    const say=(b,a,x)=>"Slide "+names.bar(b).toLowerCase()+" "+ways(b)[+(x>a)]+" "+Math.abs(x-a)+(Math.abs(x-a)===1?" click.":" clicks.");
    const moves=s=>range(2*k).flatMap(b=>[1,-1].flatMap(d=>{
      const out=[]; let x=s[b];
      while (x+d>=0 && x+d<n && open(board,n,k,s,b,d>0?x:x-1)) { x+=d; const to=moved(s,b,x); out.push({id:b+":"+x,to,say:say(b,s[b],x),path:[{},part(to,b)]}); }
      return out;
    }));
    const blocked=s=>[...range(2*k).flatMap(b=>[1,-1].flatMap(d=>{
      const x=s[b]+d;
      return x<0 || x>=n || !open(board,n,k,s,b,d>0?s[b]:x)?[{id:b+">"+x,path:[{},part(moved(s,b,x),b)]}]:[];
    })),{id:"lift a peg",path:[{},Object.fromEntries(["Peg","Cap"].map(w=>[names.peg(w,0,0),{...pegs(s,[[0,0]])[names.peg(w,0,0)],dz:2.4}]))]}];
    const solution=route.slice(1).map((s,i)=>{ const b=s.findIndex((x,j)=>x!==route[i][j]); return b+":"+s[b]; });
    return {start,solution,won,moves,blocked,pose:poseAll,
      show:{start:poseAll(start),win:poseAll(goalOf(n,k))},press:{"Row*|Deck*":1.1,"Column*|Deck*":1.1},directions:["+z","-z"]};
  }

  PuzzleLab.engines.crosstown={
    title:"Crosstown",
    subtitle:"Every peg on its star",
    fields:[["bars","Bars each way",[2,3]],["cells","Cells across a maze",[3,5]],["pushes","Pushes wanted",4,110]],
    printFields:[["pitch","Lane pitch (mm)",9,12,.5],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({bars:size===2?3:2,cells:size===0?3:5,
      pushes:size===0?[6,10,15,20][level]:size===2?[10,16,24,36][level]:[8,14,22,35][level],pitch:9,clearance:.35}),
    build({bars:k,cells:n,pushes,pitch,clearance},level,seed) {
      const board=generate(n,k,pushes,seed,k===2?3000:1500);
      const r=solve(board,n,k);
      if (Math.abs(r.pushes-pushes)>pushes*.25) throw Error("No maze of this size needs about "+pushes+" pushes. Ask for fewer.");
      const sheet=cards(board,n,k,seed);
      const names={bar:b=>b<k?"Row "+(b+1):"Column "+(b-k+1),peg:(w,i,j)=>w+" "+(i*k+j+1)};
      const parts=CrosstownMesh.parts({board,n,k,pitch,clearance,names,start:startOf(n,k)});
      const rig=rigFor(board,n,k,names,pitch,r.route);
      const layout={bars:k,cells:n,tiles:board.map(t=>({right:[...t.right].join(""),up:[...t.up].join("")})),start:startOf(n,k),cards:sheet};
      const startText="Every bar is pulled out. Push the bars until all "+k*k+" pegs stand on their stars.", winText="All "+k*k+" pegs stand on their stars.";
      return {layout,parts,rig,reusable:false,startText,winText,
        setupText:"Lift the deck off, lay the tiles in the tray, pull every bar out as far as it goes, and set the deck back on.",
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:r.route,
        metric:[r.pushes,"pushes"],secondary:[k*k,"mazes"],difficulty:{metric:"pushes",value:r.pushes,unit:"pushes"},
        difficultyNote:"The shortest solution. One push slides one bar any distance. "+r.places+" of "+n**(2*k)+" places were visited by the search.",
        rules:"Each bar moves every peg in its row or column. A wall in any one maze stops the whole bar. Win when every peg stands on its star.",
        print:"Print every part flat, as placed, without supports. The two halves of the deck are the same part, printed twice. Lay the bars in the channels, close the halves, push the pegs up from below and press on the caps.",
        solution:rig.solution.map(id=>{ const [b,x]=id.split(":"); return names.bar(+b)+" to "+(+x+1); }).join(", ")};
    },
    page:{
      note:"A bar moves a whole row or column of pegs at once. Turn or swap the maze tiles for a new puzzle.",
      steps:r=>["Every peg has its own maze. Every bar moves "+r.layout.bars+" pegs at once.","Lay the tiles in the tray, pull all bars out and set the deck on top.","Slide any bar. It stops when one of its pegs meets a wall.","Win when all pegs stand on their stars."],
      info:r=>r.layout.bars**2+" mazes · "+r.metric[0]+" pushes",
      kit:r=>"Print new tiles only. The same tiles turned and swapped also make "+r.layout.cards.length+" listed puzzles."
    }
  };
  globalThis.CrosstownRules={connected,turn,open,solve,generate,cards,startOf,goalOf};
  if (typeof module==="object" && module.exports) module.exports=globalThis.CrosstownRules;
})();
