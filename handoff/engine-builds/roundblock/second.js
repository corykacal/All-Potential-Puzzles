// The rule once more, written from the README alone and sharing no code with roundblock.js.
// A petal is [x,y,dx,dy]: the middle of its flat side in street widths from the lower left
// corner of the town, and the way its round side points. Every step is worked out from the drawing.
"use strict";
const block=(x,y)=>x>0&&y>0&&x<7&&y<7&&x%3>1&&y%3>1;
// Middles of the two squares a petal covers.
const under=([x,y,dx,dy])=>[-1,1].map(s=>[x+dx/2+s*Math.abs(dy)/2,y+dy/2+s*Math.abs(dx)/2]);
const inside=([x,y])=>x>0&&y>0&&x<7&&y<7&&!block(x,y);
function steps(p,over=true) {
  const [x,y,dx,dy]=p,out=[],ax=Math.abs(dy),ay=Math.abs(dx);
  const leans=m=>[-1,1].some(k=>block(m[0]-dx/2+k*ax/2,m[1]-dy/2+k*ay/2));
  for (const s of [-1,1]) {
    const n=[x+s*ax,y+s*ay,dx,dy],here=block(x-dx/2+s*ax/2,y-dy/2+s*ay/2);
    if (leans(n) && (over || here)) out.push(n);                                // straight on, still leaning on a block
    if (!here && block(x-dx/2-s*ax/2,y-dy/2-s*ay/2)) out.push([x,y,s*ax,s*ay]); // the block ends here: swing round its corner
  }
  return out.filter(n=>under(n).every(inside));
}
const flower=(bx,by)=>[[bx,by-1,0,-1],[bx,by+1,0,1],[bx-1,by,-1,0],[bx+1,by,1,0]], goal=[...flower(2,2),...flower(5,5)];
const name=p=>p.join(":"), key=s=>[s.slice(0,4),s.slice(4)].map(k=>k.map(name).sort().join(" ")).join(" | ");

// Everything that can be reached from the finished bed within `deepest` moves, with its exact
// distance. Positions are split into where the eight petals lie and which four have rays.
function outward(walls,deepest=99,over=true) {
  const spots=goal.slice(), id=new Map(goal.map((p,i)=>[name(p),i])), open=n=>under(n).every(c=>!walls.has(String(c)));
  for (const p of spots) for (const n of steps(p,over)) if (!id.has(name(n)) && open(n)) { id.set(name(n),spots.length); spots.push(n); }
  const next=spots.map(p=>steps(p,over).filter(open).map(n=>id.get(name(n)))), sq=spots.map(p=>under(p).map(([x,y])=>Math.floor(y)*7+Math.floor(x)));
  const pattern=[], of=new Int16Array(256).fill(-1); for (let b=0;b<256;b++) { let n=0; for (let i=0;i<8;i++) n+=b>>i&1; if (n===4) { of[b]=pattern.length; pattern.push(b); } }
  const carry=new Uint8Array(64*70); for (let i=0;i<8;i++) for (let j=0;j<8;j++) pattern.forEach((b,k)=>{ const bit=b>>i&1, rest=(b&(1<<i)-1)|(b>>i+1)<<i; carry[(i*8+j)*70+k]=of[(rest&(1<<j)-1)|bit<<j|(rest>>j)<<j+1]; });
  const shapes=new Map(), lists=[], far=[], moves=[];
  const shape=l=>{ let k=0; for (const s of l) k=k*64+s; let n=shapes.get(k); if (n===undefined) { shapes.set(k,n=lists.length); lists.push(Uint8Array.from(l)); far.push(new Uint8Array(70).fill(255)); moves.push(null); } return n; };
  const place=s=>{ const l=s.map(p=>id.get(name(p))); if (l.includes(undefined)) return null; const o=l.map((_,i)=>i).sort((a,b)=>l[a]-l[b]); return [shape(o.map(i=>l[i])),of[o.reduce((b,i,k)=>b|(i<4)<<k,0)]]; };
  const full=new Uint8Array(49), seen=new Uint32Array(spots.length), list=new Uint8Array(64); let stamp=0;
  function routes(n) {
    const l=lists[n], out=[]; for (const s of l) { full[sq[s][0]]=1; full[sq[s][1]]=1; }
    for (let i=0;i<8;i++) {
      const s=l[i]; full[sq[s][0]]=full[sq[s][1]]=0; stamp++; seen[s]=stamp; list[0]=s; let m=1;
      for (let k=0;k<m;k++) for (const t of next[list[k]]) if (seen[t]!==stamp && !full[sq[t][0]] && !full[sq[t][1]]) { seen[t]=stamp; list[m++]=t; }
      for (let k=1;k<m;k++) { const t=list[k], q=[]; let j=0; for (let a=0;a<8;a++) if (a!==i) { if (l[a]<t) j++; q.push(l[a]); } q.splice(j,0,t); out.push(shape(q),(i*8+j)*70); }
      full[sq[s][0]]=full[sq[s][1]]=1;
    }
    for (const s of l) full[sq[s][0]]=full[sq[s][1]]=0;
    return Int32Array.from(out);
  }
  const [s0,k0]=place(goal); far[s0][k0]=0; let front=new Set([s0]), d=0, count=1;
  for (;front.size && d<deepest;d++) {
    const now=new Set();
    for (const n of front) {
      const r=moves[n]||=routes(n), f=far[n], live=[]; for (let k=0;k<70;k++) if (f[k]===d) live.push(k);
      for (let m=0;m<r.length;m+=2) { const g=far[r[m]], c=r[m+1]; let any=false; for (const k of live) { const q=carry[c+k]; if (g[q]===255) { g[q]=d+1; any=true; count++; } } if (any) now.add(r[m]); }
    }
    front=now;
  }
  // Shortest way home from s. Looks `ahead` moves from s and adds the distance already known there.
  // That is exact whenever the answer is at most deepest + ahead, because a shortest way passes such a position.
  function distance(s,ahead=0) {
    const q=place(s); if (!q) return null;
    if (far[q[0]][q[1]]!==255) return far[q[0]][q[1]];
    let best=Infinity, edge=[q[0]*70+q[1]]; const been=new Set(edge);
    for (let n=1;n<=ahead && n<best;n++) {
      const now=[];
      for (const e of edge) { const a=Math.floor(e/70), k=e%70, r=moves[a]||=routes(a); for (let m=0;m<r.length;m+=2) { const b=carry[r[m+1]+k], t=r[m]*70+b; if (been.has(t)) continue; been.add(t); now.push(t); const g=far[r[m]][b]; if (g!==255 && g+n<best) best=g+n; } }
      edge=now;
    }
    return best<=deepest+ahead?best:null;
  }
  return {distance,count,shapes:lists.length,depth:d};
}
module.exports={steps,under,goal,key,name,outward};
