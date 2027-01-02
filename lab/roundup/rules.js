// Roundup: one loose fence on a board, ducks that stand still until a wall of the fence reaches them.
// The player slides the fence one cell. A wall takes a duck along, and a pushed duck pushes the next.
// The level is won when every duck stands on the pond.
//
// The fence is F by F cells inside and has R places each way, so the ducks use F+R-1 cells each way.
// A board is {bars, ducks, fence}. Every inner wall is a straight bar that is held at one end by the rim of the
// fence: [side, line, length], side 0 top, 1 right, 2 bottom, 3 left, line 1..F-1, length 1..F-1.
// ducks lists the cells of the fence where the ducks start, fence the place where the fence starts.
"use strict";
const F=4,R=3,CELLS=F*F,GO=[[1,0],[-1,0],[0,1],[0,-1]],NAMES="RLDU",LAST=F-1;
const CORNERS=[[0,0],[LAST,LAST],[LAST,0],[0,LAST]],MIDDLE=[1,1],POND=[[2,2],[3,2],[2,3],[3,3]];

// The grid points a bar covers, from the rim inward.
function points([side,line,length]){
  const p=[];
  for(let n=0;n<=length;n++)p.push([[line,n],[F-n,line],[line,F-n],[n,line]][side]);
  return p;
}
// Bars may not touch each other, so each one is held by the rim alone.
function fits(bars){
  const used=new Set();
  for(const bar of bars)for(const [x,y] of points(bar).slice(1)){const at=y*9+x;if(used.has(at))return false;used.add(at);}
  return true;
}
// V[y][x] is the wall left of cell x, H[y][x] the wall above cell y.
function walls(bars){
  const V=Array.from({length:F},()=>[1,...Array(F-1).fill(0),1]),H=Array.from({length:F+1},(_,y)=>Array(F).fill(y%F?0:1));
  for(const bar of bars){const p=points(bar);
    for(let n=1;n<p.length;n++){const [a,b]=[p[n-1],p[n]];
      if(a[0]==b[0])V[Math.min(a[1],b[1])][a[0]]=1;else H[a[1]][Math.min(a[0],b[0])]=1;}}
  return{V,H};
}
const scratch={};
// A state is the place of the fence and the set of cells of the fence that hold a duck.
function rules(board){
  const{V,H}=walls(board.bars),cells=1<<CELLS;
  // slip[d][c]: the cell of the fence a duck is in after the fence goes past it, or -1 when a wall takes it along
  const slip=GO.map(([dx,dy],d)=>Array.from({length:CELLS},(_,c)=>{const x=c%F,y=c/F|0;
    return[V[y][x],V[y][x+1],H[y][x],H[y+1][x]][d]?-1:c-dx-dy*F;}));
  const order=GO.map(([dx,dy])=>Array.from({length:CELLS},(_,c)=>c).sort((a,b)=>(a%F-b%F)*dx+((a/F|0)-(b/F|0))*dy));
  const go=(s,d)=>{const set=s%cells,at=s/cells|0,x=at%R+GO[d][0],y=(at/R|0)+GO[d][1];
    if(x<0||y<0||x>=R||y>=R)return-1;
    let held=0,next=0;
    for(const c of order[d])if(set>>c&1){const t=slip[d][c];if(t<0||held>>t&1){held|=1<<c;next|=1<<c;}else next|=1<<t;}
    return(y*R+x)*cells+next;};
  const pond=Array.from({length:R*R},(_,at)=>{let m=0;for(const[x,y]of POND){const u=x-at%R,v=y-(at/R|0);if(u>=0&&v>=0&&u<F&&v<F)m|=1<<v*F+u;}return m;});
  const won=s=>(s%cells&~pond[s/cells|0])==0;
  let set=0;for(const[x,y]of board.ducks)set|=1<<y*F+x;
  return{go,won,start:((board.fence||MIDDLE)[1]*R+(board.fence||MIDDLE)[0])*cells+set,
    read:s=>({fence:[(s/cells|0)%R,(s/cells|0)/R|0],ducks:Array.from({length:CELLS},(_,c)=>c).filter(c=>s>>c&1).map(c=>[c%F,c/F|0])})};
}
// Exact: every state that can be reached is visited. full also finds dead ends and wrong turns.
function solve(board,full){
  const r=rules(board),seen=scratch.seen||(scratch.seen=new Int32Array(R*R<<CELLS)),q=[r.start],from=[-1];
  seen[r.start]=1;let goal=-1;const won=[];
  for(let h=0;h<q.length;h++){won[h]=r.won(q[h]);
    if(won[h]){if(goal<0)goal=h;if(!full)break;continue;}
    for(let d=0;d<4;d++){const t=r.go(q[h],d);if(t>=0&&!seen[t]){q.push(t);from.push(h*4+d);seen[t]=q.length;}}}
  const out={steps:-1,places:q.length};
  if(goal>=0){const path=[];for(let h=goal;h;h=from[h]>>2)path.unshift(from[h]&3);
    out.path=path;out.steps=path.length;out.turns=path.filter((d,i)=>d!=path[i-1]).length;}
  if(full){const next=q.map((s,h)=>won[h]?[]:[0,1,2,3].map(d=>r.go(s,d)).map(t=>t<0?-1:seen[t]-1)),back=q.map(()=>[]),left=q.map((_,h)=>won[h]?0:-1),w=[];
    next.forEach((n,h)=>n.forEach(t=>{if(t>=0)back[t].push(h);}));won.forEach((z,h)=>{if(z)w.push(h);});
    for(let i=0;i<w.length;i++)for(const h of back[w[i]])if(left[h]<0){left[h]=left[w[i]]+1;w.push(h);}
    out.dead=q.length-w.length;
    // the chance that a player who picks every step at random has won after `limit` steps, worked out exactly
    out.luck=limit=>{let p=new Float64Array(q.length),sum=0;p[0]=1;
      for(let n=0;n<limit;n++){const z=new Float64Array(q.length);
        for(let h=0;h<q.length;h++)if(p[h]){const m=next[h].filter(t=>t>=0);for(const t of m)if(won[t])sum+=p[h]/m.length;else z[t]+=p[h]/m.length;}p=z;}
      return sum;};
    // places on the shortest way where some other step leads away from the win
    if(goal>=0){let h=0;out.tempting=0;for(const d of out.path){if(next[h].some((t,e)=>t>=0&&e!=d&&!(left[t]>=0&&left[t]<left[h])))out.tempting++;h=next[h][d];}}}
  for(const s of q)seen[s]=0;
  return out;
}
function show(board,s){
  const r=rules(board),{fence:[u,v],ducks}=r.read(s===undefined?r.start:s),{V,H}=walls(board.bars),G=F+R-1,lines=[];
  const inside=(x,y)=>x>=0&&y>=0&&x<F&&y<F;
  for(let y=0;y<=G;y++){let a="",b="";
    for(let x=0;x<=G;x++){const i=x-u,j=y-v,corner=i>=0&&j>=0&&i<=F&&j<=F;
      a+=(corner?"+":" ")+(i>=0&&i<F&&j>=0&&j<=F&&H[j][i]?"--":"  ");
      if(y<G)b+=(i>=0&&i<=F&&j>=0&&j<F&&V[j][i]?"|":" ")+(x==G?"":ducks.some(([p,q])=>p==i&&q==j)?"D":POND.some(([p,q])=>p==x&&q==y)?"~":".")+(x==G?"":" ");}
    lines.push(a,b);}
  return lines.map(t=>t.trimEnd()).join("\n").trimEnd();
}
module.exports={F,R,GO,NAMES,CORNERS,MIDDLE,POND,points,fits,walls,rules,solve,show};
