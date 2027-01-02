(globalThis.SnakeCode??=[]).push(function() {
// Shape Snake. One cord of 36 cubes, two solids. Generation and exact fold counts only.
// A fold is a route through every cell of a solid whose bends match the chain.
// `folds` treats rotations and mirror images as the same. `foldsRot` treats only
// rotations as the same, since a mirrored fold takes different hand moves.
(() => {
  "use strict";
  const D=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], HALF=30, ONE=Array.from({length:30},(_,i)=>1<<i);
  const BRICK=[];
  for (let z=0;z<3;z++) for (let y=0;y<3;y++) for (let x=0;x<4;x++) BRICK.push([x,y,z]);
  const key=c=>c.join(), bits=v=>{v-=v>>>1&0x55555555; v=(v&0x33333333)+(v>>>2&0x33333333); return Math.imul(v+(v>>>4)&0x0f0f0f0f,0x01010101)>>>24;};
  function random(seed) {
    let s=seed>>>0;
    return n=>{s=s+0x6d2b79f5>>>0; let t=Math.imul(s^s>>>15,1|s); t=t+Math.imul(t^t>>>7,61|t)^t; return Math.floor(((t^t>>>14)>>>0)/4294967296*n);};
  }

  // Cells sit in two 30-bit words, which keeps every step in plain integers.
  function solid(cells) {
    const p=cells.map(c=>c.slice()).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]), n=p.length, at=new Map(p.map((c,i)=>[key(c),i]));
    if (n<3 || n>60 || at.size!==n || p.some(c=>c.length!==3||c.some(v=>!Number.isInteger(v)))) throw Error("A solid needs 3 to 60 different cells.");
    const nb=new Int8Array(n*6).fill(-1), lo=new Int32Array(n), hi=new Int32Array(n);
    p.forEach((c,i)=>D.forEach((d,k)=>{
      const q=at.get(key(c.map((v,a)=>v+d[a])));
      if (q===undefined) return;
      nb[i*6+k]=q; if (q<HALF) lo[i]|=ONE[q]; else hi[i]|=ONE[q-HALF];
    }));
    const low=[0,1,2].map(k=>Math.min(...p.map(c=>c[k]))), sym=[], proper=[];
    for (const o of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]) for (let f=0;f<8;f++) {
      const q=p.map(c=>o.map((a,k)=>f>>k&1?-c[a]:c[a])), m=[0,1,2].map(k=>Math.min(...q.map(c=>c[k])));
      const w=q.map(c=>at.get(key(c.map((v,k)=>v-m[k]+low[k]))));
      if (w.includes(undefined)) continue;
      const turns=(o[0]>o[1])+(o[0]>o[2])+(o[1]>o[2])+bits(f);
      sym.push(w); proper.push(turns%2===0);
    }
    const starts=[];
    for (let i=0;i<n;i++) if (sym.every(w=>w[i]>=i)) starts.push([i,sym.filter(w=>w[i]===i).length]);
    const g={p,n,nb,lo,hi,sym,proper,rotations:proper.filter(Boolean).length,starts,
      allLo:n>=HALF?(1<<HALF)-1:(1<<n)-1, allHi:n>HALF?(1<<n-HALF)-1:0, endLo:0, endHi:0};
    for (let i=0;i<n;i++) if (bits(lo[i])+bits(hi[i])<2) {if (i<HALF) g.endLo|=ONE[i]; else g.endHi|=ONE[i-HALF];}
    return g;
  }

  // After the head leaves `old` for `at`: free cells stay in one piece and at
  // most one is a dead end. Updated dead ends are left in eLo and eHi.
  let eLo=0,eHi=0;
  function open(g,uLo,uHi,old,at) {
    const {lo,hi}=g, fLo=g.allLo&~uLo, fHi=g.allHi&~uHi;
    if (!((lo[at]&fLo)|(hi[at]&fHi))) return false;
    const aLo=at<HALF?ONE[at]:0, aHi=at<HALF?0:ONE[at-HALF], tLo=lo[old]&fLo, tHi=hi[old]&fHi;
    eLo&=fLo; eHi&=fHi;
    for (let w=0;w<2;w++) for (let m=w?tHi:tLo;m;m&=m-1) {
      const b=31-Math.clz32(m&-m), c=w?b+HALF:b, k=bits(lo[c]&(fLo|aLo))+bits(hi[c]&(fHi|aHi));
      if (!k) return false;
      if (k<2) {if (w) eHi|=ONE[b]; else eLo|=ONE[b];}
    }
    if (eLo&&eHi || eLo&eLo-1 || eHi&eHi-1) return false;
    if (bits(tLo)+bits(tHi)<2) return true;
    let sLo=tLo&-tLo, sHi=tLo?0:tHi&-tHi, qLo=sLo, qHi=sHi;
    while (qLo|qHi) {
      let c;
      if (qLo) {c=31-Math.clz32(qLo&-qLo); qLo&=qLo-1;} else {c=31-Math.clz32(qHi&-qHi)+HALF; qHi&=qHi-1;}
      const x=lo[c]&fLo&~sLo, y=hi[c]&fHi&~sHi;
      sLo|=x; sHi|=y; qLo|=x; qHi|=y;
    }
    return !(tLo&~sLo || tHi&~sHi);
  }

  // Exact count. Stops with exact:false past `limit` classes or `cap` steps.
  function count(g,turns,limit=Infinity,cap=Infinity) {
    const n=g.n, straight=Array.from(turns,c=>c==="S"), path=new Int8Array(n), pal=turns===[...turns].reverse().join("");
    let found=0,nodes=0,room=Infinity,first=null,stop=false,visit=null;
    function go(i,uLo,uHi,at,dir,dLo,dHi) {
      if (i===n-1) {found++; if (!first) first=Array.from(path); if (visit) visit(); if (found>=room) stop=true; return;}
      if (++nodes>cap) {stop=true; return;}
      const s=i>0&&straight[i];
      for (let d=s?dir:0,end=s?dir+1:6;d<end;d++) {
        if (i && !s && d>>1===dir>>1) continue;
        const q=g.nb[at*6+d];
        if (q<0 || (q<HALF?uLo&ONE[q]:uHi&ONE[q-HALF])) continue;
        const vLo=q<HALF?uLo|ONE[q]:uLo, vHi=q<HALF?uHi:uHi|ONE[q-HALF];
        eLo=dLo; eHi=dHi;
        if (i<n-2 && !open(g,vLo,vHi,at,q)) continue;
        path[i+1]=q; go(i+1,vLo,vHi,q,d,eLo,eHi);
        if (stop) return;
      }
    }
    const order=g.sym.length, all=new Set(), turnsOnly=new Set();
    // A palindrome has no head or tail, so its folds are classed one by one.
    if (pal) visit=()=>{
      let a="~",b="~";
      g.sym.forEach((w,k)=>{const f=Array.from(path,c=>String.fromCharCode(32+w[c]));
        for (const s of [f.join(""),f.reverse().join("")]) if (g.proper[k]) {if (s<a) a=s;} else if (s<b) b=s;});
      turnsOnly.add(a); if (b!=="~") turnsOnly.add(b); all.add(a<b?a:b); if (all.size>limit) stop=true;
    };
    let weight=0;
    for (const [s,fixed] of g.starts) {
      const each=order/fixed; found=0; room=pal?Infinity:(limit*order-weight)/each+1e-9; if (!pal) room=Math.floor(room)+1;
      path[0]=s; go(0,s<HALF?ONE[s]:0,s<HALF?0:ONE[s-HALF],s,-1,s<HALF?g.endLo&~ONE[s]:g.endLo,s<HALF?g.endHi:g.endHi&~ONE[s-HALF]);
      weight+=found*each; if (stop) break;
    }
    const folds=pal?all.size:Math.ceil(weight/order);
    return {folds,foldsRot:pal?turnsOnly.size:weight/g.rotations,exact:!stop,nodes,fold:first&&first.map(i=>g.p[i].slice())};
  }

  // Blind folding from one end: partial folds that stay inside but have no next step.
  // Counted up to symmetry. The easier end is the grade.
  function grade(g,turns,cap=5e7) {
    const one=t=>{
      let dead=0,nodes=0;
      const go=(i,lo,hi,at,dir)=>{
        if (i===g.n-1) return 0; if (++nodes>cap) return 0;
        let any=false,sum=0;
        for (let d=0;d<6;d++) {
          if (i && ((t[i]==="S")!==(d===dir) || (d^1)===dir)) continue;
          const q=g.nb[at*6+d]; if (q<0 || (q<HALF?lo&ONE[q]:hi&ONE[q-HALF])) continue;
          any=true; sum+=go(i+1,q<HALF?lo|ONE[q]:lo,q<HALF?hi:hi|ONE[q-HALF],q,d);
        }
        return any?sum:1;
      };
      for (const [s,k] of g.starts) dead+=go(0,s<HALF?ONE[s]:0,s<HALF?0:ONE[s-HALF],s,-1)/k;
      return nodes>cap?Infinity:Math.round(dead);
    };
    return Math.min(one(turns),one([...turns].reverse().join("")));
  }

  // Rows of a picture, top first. "." and space are empty, all else is a pixel.
  function drawing(rows,depth=2,pixels=18) {
    if (!Array.isArray(rows) || !rows.length || rows.some(r=>typeof r!=="string")) throw Error("Draw the picture as rows of pixels.");
    const on=[]; rows.forEach((r,j)=>[...r].forEach((c,i)=>{if (c!=="."&&c!==" ") on.push([i,rows.length-1-j]);}));
    if (on.length!==pixels) throw Error("Draw exactly "+pixels+" pixels. This picture has "+on.length+".");
    const have=new Set(on.map(key)), seen=new Set([key(on[0])]), stack=[on[0]];
    while (stack.length) {const [x,z]=stack.pop(); for (const q of [[x+1,z],[x-1,z],[x,z+1],[x,z-1]]) if (have.has(key(q))&&!seen.has(key(q))) {seen.add(key(q)); stack.push(q);}}
    if (seen.size!==pixels) throw Error("Join all pixels edge to edge.");
    const x0=Math.min(...on.map(c=>c[0])), z0=Math.min(...on.map(c=>c[1]));
    return on.flatMap(([x,z])=>Array.from({length:depth},(_,y)=>[x-x0,y,z-z0]));
  }

  // Walk both solids together, bending in both or going straight in both, then
  // keep regrowing part of the chain while the product of the counts falls.
  // Yields progress so a page can stay responsive.
  function* search(cells,{seed=42,budget=4e7,each=30000,probes=40}={}) {
    const A=solid(cells), B=solid(BRICK), pair=[A,B], n=A.n, rand=random(seed);
    if (n!==B.n) throw Error("The picture solid needs "+B.n+" cubes.");
    let work=0,left=0,bias=.5,t=[],trail=[[],[]];
    const head=(g,s)=>[s<HALF?ONE[s]:0,s<HALF?0:ONE[s-HALF],s,-1,s<HALF?g.endLo&~ONE[s]:g.endLo,s<HALF?g.endHi:g.endHi&~ONE[s-HALF]];
    const step=(g,h,i,d)=>{
      const q=g.nb[h[2]*6+d]; if (q<0 || (q<HALF?h[0]&ONE[q]:h[1]&ONE[q-HALF])) return null;
      const lo=q<HALF?h[0]|ONE[q]:h[0], hi=q<HALF?h[1]:h[1]|ONE[q-HALF]; eLo=h[4]; eHi=h[5];
      return i<n-2&&!open(g,lo,hi,h[2],q)?null:[lo,hi,q,d,eLo,eHi];
    };
    function grow(i) {
      if (i===n-1) {t[i]="E"; return true;}
      if (--left<0) return false; work+=8;
      const first=rand(1000)<bias*1000?1:0;
      for (const s of i?[first,1-first]:[0]) {
        const next=[[],[]];
        for (let k=0;k<2 && (!k||next[0].length);k++) {
          const h=trail[k][i],out=next[k];
          for (let d=i&&s?h[3]:0,end=i&&s?d+1:6;d<end;d++) {
            if (i && !s && d>>1===h[3]>>1) continue;
            const x=step(pair[k],h,i,d);
            if (x) {const j=rand(out.length+1); out.push(out[j]); out[j]=x;}
          }
        }
        if (!next[1].length) continue;
        t[i]=i?s?"S":"C":"E";
        for (const a of next[0]) for (const b of next[1]) {trail[0][i+1]=a; trail[1][i+1]=b; if (grow(i+1)) return true; if (left<0) return false;}
      }
      return false;
    }
    const replay=()=>{pair.forEach((g,k)=>{const r=trail[k].map(h=>h[2]).reverse(); let h=head(g,r[0]); trail[k]=[h]; for (let i=1;i<n;i++) trail[k].push(h=step(g,h,i-1,g.nb.subarray(h[2]*6,h[2]*6+6).indexOf(r[i])));}); t.reverse();};
    // Knuth's estimate of the steps a count needs, from random descents of its tree.
    // It costs far less than a count, and steers chains that are still too tangled to count.
    const guess=(g,s)=>{
      let sum=0;
      for (let z=0;z<probes;z++) {
        let w=g.starts.length, h=head(g,g.starts[rand(w)][0]);
        for (let i=0;i<n-1;i++) {
          sum+=w; let k=0,next=null;
          for (let d=0;d<6;d++) {if (i&&(s[i]==="S"?d!==h[3]:d>>1===h[3]>>1)) continue; const x=step(g,h,i,d); if (x&&rand(++k)===0) next=x;}
          if (!k) break; w*=k; h=next;
        }
      }
      work+=probes*n; return sum/probes;
    };
    const score=limit=>{
      const s=t.join(""), x=guess(A,s), y=guess(B,s), steps=Math.max(x,y), rough={turns:s,cost:x*y*1e9};
      const top=Math.min(limit,1e6);
      if (steps>each) return rough.cost>limit?null:rough;
      const a=count(A,s,Math.floor(Math.sqrt(top)),each); work+=a.nodes; if (!a.exact) return a.nodes>each?rough:null;
      const b=count(B,s,Math.floor(top/a.folds**2),each); work+=b.nodes; if (!b.exact) return b.nodes>each?rough:null;
      return {turns:s,a,b,cost:a.folds**2*b.folds}; // the picture's count matters most
    };
    // Some solids have no route at all. Settle that first when it is quick.
    const route=exists(A); if (route===false) throw Error("No single chain can fill this picture. Move a pixel and try again.");
    let best=null,spare=null;
    while (work<budget || !best && work<1.5*budget) {
      // Start from the least tangled of a handful of random pairs.
      let start=null;
      for (let k=0;k<12;k++) {
        bias=.5+rand(50)/100; left=1000; work+=50; trail=pair.map(g=>[head(g,rand(n))]); t=[];
        if (!grow(0)) continue;
        const s=t.join(""), c=guess(A,s)*guess(B,s); if (!start || c<start.c) start={c,t,trail};
      }
      yield {work,budget,best}; if (!start) continue;
      ({t,trail}=start);
      let now=score(Infinity)||{turns:t.join(""),cost:Infinity}, kept=trail.map(x=>x.slice()), stale=0;
      const keep=()=>{if (!now.a && (!spare || now.cost<spare.cost)) spare={...now}; if (now.a && (!best || now.cost<best.cost)) best=now;};
      keep();
      while (work<(best?budget:1.5*budget) && stale<300 && best?.cost!==1) {
        // Estimates are noisy. Look again so a lucky low one cannot stick.
        if (!now.a && stale%8===7) now.cost=(now.cost+1e9*guess(A,now.turns)*guess(B,now.turns))/2;
        trail=kept.map(x=>x.slice()); t=[...now.turns]; if (rand(2)) replay();
        bias=.3+rand(60)/100; left=200; stale++;
        if (!grow(n-4-rand(n-8)) || t.join("")===now.turns) continue;
        const x=score(now.cost*(now.a?1:2)); yield {work,budget,best}; if (!x) continue;
        if (x.cost<now.cost) stale=0;
        now=x; kept=trail.map(x=>x.slice()); keep();
      }
      if (best?.cost===1) break;
    }
    // Spend a longer count on the least tangled chain when none was quick to count.
    if (!best && spare) {
      const a=count(A,spare.turns,Infinity,1e7), b=count(B,spare.turns,Infinity,1e7);
      if (a.exact && b.exact) best={turns:spare.turns,a,b};
    }
    if (!best) throw Error("No chain found for this picture. Try another seed or a rounder picture.");
    return {id:"custom-"+seed,name:"custom",turns:best.turns,target:best.a.fold,brick:best.b.fold,targetFolds:best.a.folds,brickFolds:best.b.folds,
      targetFoldsRot:best.a.foldsRot,brickFoldsRot:best.b.foldsRot,deadEnds:grade(A,best.turns),brickDeadEnds:grade(B,best.turns),work};
  }
  // true, false, or null when `cap` steps do not settle it.
  function exists(g,cap=300000) {
    let nodes=0;
    const go=(i,lo,hi,at,a,b)=>{
      if (i===g.n-1) return true; if (++nodes>cap) return null;
      for (let d=0;d<6;d++) {
        const q=g.nb[at*6+d]; if (q<0 || (q<HALF?lo&ONE[q]:hi&ONE[q-HALF])) continue;
        const x=q<HALF?lo|ONE[q]:lo, y=q<HALF?hi:hi|ONE[q-HALF]; eLo=a; eHi=b;
        if (i<g.n-2 && !open(g,x,y,at,q)) continue;
        const r=go(i+1,x,y,q,eLo,eHi); if (r!==false) return r;
      }
      return false;
    };
    for (const [s] of g.starts) {const r=go(0,s<HALF?ONE[s]:0,s<HALF?0:ONE[s-HALF],s,s<HALF?g.endLo&~ONE[s]:g.endLo,s<HALF?g.endHi:g.endHi&~ONE[s-HALF]); if (r!==false) return r;}
    return false;
  }
  function generate(picture,options) {
    const cells=typeof picture[0]==="string"?drawing(picture):picture, run=search(cells,options);
    for (;;) {const x=run.next(); if (x.done) return x.value;}
  }

  const turnsOf=path=>path.map((p,i)=>!i||i===path.length-1?"E":p.every((v,k)=>path[i-1][k]+path[i+1][k]===2*v)?"S":"C").join("");
  // Structural check plus, unless quick, a full recount of every solid in the entry.
  function verify(e,quick=false) {
    const list=[[e.target,e.targetFolds,e.targetFoldsRot],[e.brick,e.brickFolds,e.brickFoldsRot],...(e.also||[]).map(a=>[a.fold,a.folds,a.foldsRot])];
    return /^E[SC]{34}E$/.test(e.turns) && list.every(([path,folds,rot])=>{
      if (!Array.isArray(path) || path.length!==36 || new Set(path.map(key)).size!==36 || path.some((p,i)=>i&&p.reduce((s,v,k)=>s+Math.abs(v-path[i-1][k]),0)!==1) || turnsOf(path)!==e.turns) return false;
      if (quick) return true;
      const r=count(solid(path),e.turns,folds); return r.exact&&r.folds===folds&&r.foldsRot===rot;
    });
  }
  let catalog=[];
  function load(entries) {
    const bad=entries.find(e=>!verify(e,true)); if (bad) throw Error("Catalog entry "+bad.id+" does not fold.");
    catalog=entries.slice(); return catalog.length;
  }
  // Level 0 to 3 takes one quarter of the chosen shape's chains, by dead ends.
  function pick({level=1,seed=42,shape}={}) {
    if (![0,1,2,3].includes(level)) throw Error("Choose a level from 0 to 3.");
    const all=catalog.filter(e=>!shape||e.shape===shape).sort((a,b)=>a.deadEnds-b.deadEnds||(a.id<b.id?-1:1));
    if (!all.length) throw Error("No chain in the catalog for this choice.");
    const from=Math.min(all.length-1,Math.floor(level*all.length/4)), to=Math.max(from+1,Math.floor((level+1)*all.length/4));
    return all[from+random(seed)(to-from)];
  }
  globalThis.ShapeSnake={BRICK,solid,count,grade,drawing,exists,search,generate,verify,turnsOf,load,pick,shapes:()=>[...new Set(catalog.map(e=>e.shape))]};
})();
});
SnakeCode.at(-1)();
