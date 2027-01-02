// The finite model of proofs/PawlLatch.lean, searched to the end.
//
// The hand moves one thing by one step: the latch, the button or one plate of the two rows. A step may
// push the pawl up by at most one notch. Then the spring drops the pawl as far as it can go, before the
// hand moves again. `machine` has
//   hold   the pulled latch meets the pawl here        tall   height of the tooth in notches
//   drop   the pushed latch lets the pawl fall here    need   height of the tooth under the tip at 0..hold-1
//   stop   end of travel of the latch                  lift   height that the button forces at 0..deep
//   rightFree, leftFree   the right row is free up to here, the left row from here on
//   homeFrom              beyond this the button makes the right row copy the left one
"use strict";

// The four conditions of the theorem, each with its name.
function faults(m) {
  const bad=[];
  if (m.tall<2) bad.push("tooth");
  if (!(m.rightFree<m.hold)) bad.push("backlash");
  if (!(m.drop<=m.leftFree)) bad.push("late click");
  if (m.lift.some((h,y)=>m.tall<=h+1 && y<=m.homeFrom)) bad.push("early release");
  return bad;
}
// What every machine of this kind has, good or bad.
function shape(m) {
  const {need:n,lift:l}=m,up=a=>a.every((h,i)=>!i || h>=a[i-1] && h<=a[i-1]+1);
  return 0<m.hold && m.hold<=m.drop && m.drop<=m.stop && m.leftFree<=m.stop && n.length===m.hold && n[0]===0 && n[m.hold-1]===m.tall
    && up(n) && l[0]===0 && up(l) && m.tall<=l[l.length-1];
}
const fits=(m,x,y,h)=>x>=0 && x<=m.stop && y>=0 && y<m.lift.length && m.lift[y]<=h
  && (x>=m.hold || m.need[x]<=h) && (x<m.hold || x>=m.drop || h===0 || h>=m.tall);
function settle(m,x,y,h) { while (h>0 && fits(m,x,y,h-1)) h--; return h; }
// One step of the hand on latch or button, and the fall of the pawl. null if something blocks it.
function push(m,[x,y,h],dx,dy) {
  const X=x+dx,Y=y+dy;
  if (fits(m,X,Y,h)) return [X,Y,settle(m,X,Y,h)];
  return fits(m,X,Y,h+1)?[X,Y,settle(m,X,Y,h+1)]:null;
}
const latched=(m,[x,,h])=>x>=m.drop || x>=m.hold && h<m.tall;

// Every play of the box that is set to the puzzle with `n` positions and the moves [[u,v],...].
// Returns the changes of the shown position that can happen, as "u>v".
function plays(m,n,moves,{pinned=false}={}) {
  if (pinned) m={...m,lift:m.lift.map(()=>m.tall)};
  const link=(u,v)=>u===v || moves.some(([a,b])=>a===u && b===v),all=(1<<n)-1,one=r=>(r&r-1)===0;
  const table=Array.from({length:1<<2*n},(_,c)=>{ const a=c&all,b=c>>n; if (!a || !b) return false;
    for (let u=0;u<n;u++) for (let v=0;v<n;v++) if (a>>u&1 && b>>v&1 && !link(u,v)) return false; return true; });
  const ok=(a,b,[x,y])=>table[a|b<<n] && (x>=m.leftFree || one(a)) && (x<=m.rightFree || one(b)) && (y<=m.homeFrom || (b&~a)===0);
  const seen=new Set(),todo=[],changes=new Set(),high=Math.max(m.tall,...m.lift)+2;
  const key=(a,b,[x,y,h])=>((((a<<n|b)*(m.stop+1)+x)*m.lift.length)+y)*high+h;
  const reading=(a,b,s)=>31-Math.clz32(latched(m,s)?b:a);
  const visit=(a,b,s,from)=>{
    if (!ok(a,b,s)) return;
    const r=reading(a,b,s); if (from!==undefined && r!==from) changes.add(from+">"+r);
    const k=key(a,b,s); if (!seen.has(k)) { seen.add(k); todo.push([a,b,s]); }
  };
  for (let u=0;u<n;u++) visit(1<<u,1<<u,[0,0,settle(m,0,0,m.tall)]);
  while (todo.length) {
    const [a,b,s]=todo.pop(),r=reading(a,b,s);
    for (let u=0;u<n;u++) { visit(a^1<<u,b,s,r); visit(a,b^1<<u,s,r); }
    for (const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]) { const t=push(m,s,dx,dy); if (t) visit(a,b,t,r); }
  }
  return {changes:[...changes].sort(),states:seen.size};
}
// The two stations of the latch that can be reached from each other with the button held still.
function stations(m,held) {
  const deep=m.lift.length-1,y=held?deep:0,walk=(x,to)=>{ let s=[x,y,settle(m,x,y,m.lift[deep])]; while (s && s[0]!==to) s=push(m,s,Math.sign(to-x),0); return !!s; };
  return {goesIn:walk(0,m.stop),comesOut:walk(m.stop,0)};
}
module.exports={faults,shape,fits,settle,push,latched,plays,stations};
