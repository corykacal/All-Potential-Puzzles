// Heartmend. A heart cut like a pie into eight uneven slices round a hub in two halves.
//
// Rule. The ring of slices turns freely. The front half of the hub turns over only when a
// crack runs straight across, in line with the cut through the hub. A slice lying over the
// cut has its foot in both halves of the hub and bolts them together.
// The player holds the yellow grip and turns the hub inside the ring, or the ring round the hub.
// A position: q = where the cut points, p = the unit (30 degrees) where a slice starts, both
// counted round the heart, and f = 1 when the white side of a slice is up. Seen from the cut a
// slice starts at p-q. Turning over the front half, units 6 to 12 from the cut, sends a start
// at r to 18-r-w and changes f. b counts the same for the front half of the hub.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=12, W=[1,1,1,2,1,1,2,3], K=W.length, all=W.map((_,k)=>k);
  const home=all.map(k=>W.slice(0,k).reduce((a,b)=>a+b,0)), mod=x=>((x%N)+N)%N;
  const from=(s,k)=>mod(s.p[k]-s.q);
  const clear=s=>all.every(k=>{ const r=from(s,k),e=r+W[k]; return e<=6 || r>=6 && e<=12; });
  const turned=(s,n)=>({...s,q:mod(s.q+n)});
  const flipped=s=>({q:s.q,p:s.p.map((p,k)=>from(s,k)<6?p:mod(s.q+18-from(s,k)-W[k])),f:s.f.map((f,k)=>from(s,k)<6?f:1-f),b:1-s.b});
  // The same arrangement, whatever way the heart is held: read from slice 1, its red side up.
  function key(s) {
    const o=s.f[0]?{p:s.p.map((p,k)=>mod(-p-W[k])),f:s.f.map(f=>1-f)}:s;
    return o.p.map(p=>mod(p-o.p[0]).toString(12)).join("")+o.f.join("");
  }
  const solved={q:0,p:home,f:all.map(()=>0),b:0}, goal=key(solved);
  const options=s=>Array.from({length:N},(_,n)=>n).filter(n=>clear(turned(s,n)));
  let known=null;
  function explore() {                       // every arrangement, by the fewest flips to the heart
    if (known) return known;
    const far=new Map([[goal,{d:0,s:solved}]]), queue=[solved];
    for (let h=0;h<queue.length;h++) { const s=queue[h],d=far.get(key(s)).d;
      for (const n of options(s)) { const t=flipped(turned(s,n)),k=key(t); if (!far.has(k)) { far.set(k,{d:d+1,s:t}); queue.push(t); } } }
    return known=far;
  }
  const depth=s=>explore().get(key(s)).d;
  // Shortest way home, as the turn of the hub before each flip. Of the two halves that can be
  // turned over, take the one that needs the shorter turn. The last flip ends red side up.
  const best=(s,pick=()=>true)=>{ const d=depth(s); return options(s).filter(n=>{ const t=flipped(turned(s,n)); return depth(t)===d-1 && pick(t); }).map(n=>n>6?n-12:n).sort((a,b)=>Math.abs(a)-Math.abs(b) || b-a); };
  function route(s) {
    const list=[]; while (depth(s)) { const n=best(s,depth(s)===1?t=>!t.f[0]:undefined)[0]; list.push(n); s=flipped(turned(s,n)); }
    return {list,end:s};
  }
  // ---- The moving model. Every pose is a matrix, as slices turn about two lines. ----
  const mul=(a,b)=>[0,1,2].flatMap(i=>[0,1,2].map(j=>a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j])), put=(a,t)=>[0,1,2].map(i=>a[3*i]*t[0]+a[3*i+1]*t[1]+a[3*i+2]*t[2]);
  const rz=a=>{ const c=Math.cos(a),s=Math.sin(a); return [c,-s,0,s,c,0,0,0,1]; }, ry=a=>{ const c=Math.cos(a),s=Math.sin(a); return [c,0,s,0,1,0,-s,0,c]; };
  const unit=Math.PI/6, over=ry(Math.PI), one=[1,0,0,0,1,0,0,0,1];
  // Rounded, so that one place always gives the same numbers.
  const tidy=m=>m.map(x=>+x.toFixed(10)+0), upright=rz(unit/2);
  const stand=(k,p,f)=>f?mul(rz(unit*(p+home[k]+W[k])-Math.PI),over):rz(unit*(p-home[k]));
  function rigFor(seat,start,solution) {
    const names=Object.keys(seat), isSlice=b=>typeof b==="number";
    const world=(s,b)=>b==="A"?rz(unit*s.q):b==="B"?mul(rz(unit*s.q),s.b?over:one):stand(b,s.p[b],s.f[b]);
    const place=(n,m,shift=[0,0,0])=>{ const u=mul(upright,m); return {matrix:tidy(mul(u,seat[n].m)),t:tidy(put(u,seat[n].t).map((x,i)=>x+put(upright,shift)[i]))}; };
    const pose=s=>Object.fromEntries(names.map(n=>[n,place(n,world(s,seat[n].body))]));
    const isHub=b=>!isSlice(b), front=s=>b=>b==="B" || isSlice(b) && from(s,b)>=6 && from(s,b)+W[b]<=12;
    const moved=(s,pick,m,shift)=>Object.fromEntries(names.filter(n=>pick(seat[n].body)).map(n=>[n,place(n,mul(m,world(s,seat[n].body)),shift)]));
    const about=(s,a)=>mul(rz(unit*s.q),mul(ry(a),rz(-unit*s.q)));          // turn over about the axle
    const sweep=(s,pick,turn,angle,step,n=Math.round(Math.abs(angle)/step))=>Array.from({length:n+1},(_,i)=>moved(s,pick,turn(angle*i/n)));
    const moves=s=>[...(clear(s)?[{id:"flip",to:flipped(s),say:"Turn the front half over.",dense:true,path:sweep(s,front(s),a=>about(s,a),Math.PI,unit)}]:[]),
      ...options(s).filter(Boolean).map(n=>n>6?n-12:n).map(n=>({id:"turn "+n,to:turned(s,n),dense:true,path:sweep(s,isHub,rz,unit*n,unit/3),
        say:"Turn the yellow hub "+(Math.abs(n)===1?"one click":Math.abs(n)+" clicks")+(n>0?" to the left.":" to the right.")}))];
    // One or two slices per position, chosen by the position. test.js tries them all.
    const blocked=s=>{
      const list=[], add=(id,...path)=>list.push({id,path}), k=(s.q+s.p[2]+3*s.f[4]+s.p[6])%K, a=unit*(s.p[k]+W[k]/2), only=b=>b===k;
      if (!clear(s)) for (const w of [1,-1]) add("flip over a slice "+(w>0?"up":"down"),{},moved(s,front(s),about(s,w*.35)));
      add("pull out slice "+(k+1),{},moved(s,only,one,[4*Math.cos(a),4*Math.sin(a),0])); add("lift slice "+(k+1),{},moved(s,only,one,[0,0,s.q%2?4:-4]));
      const half=turned(s,.5); half.q=s.q+.5; add("flip between two clicks",moved(half,isHub,one),moved(half,b=>b==="B",about(half,.35)));
      if (clear(s)) {                      // stop half-way and push the front slices round
        const m=about(s,Math.PI/2), slices=b=>isSlice(b)&&front(s)(b), w=s.q%2?1:-1;
        add("slide out while crossed",moved(s,front(s),m),moved(s,slices,mul(m,rz(w*.2))));
        add("pull the halves apart",{},moved(s,front(s),one,[2*Math.sin(unit*s.q),-2*Math.cos(unit*s.q),0]));
      }
      return list;
    };
    return {start,solution,pose,moves,blocked,won:s=>key(s)===goal,show:{start:pose(start),win:pose(solved)},
      // Thumb and finger on the two ends of the grip, and a hand on the rim for the flip.
      grip:{"Hub*":[[[11,-10,4],[-11,-10,4]],[[11,10,4],[-11,10,4]]]},
      press:{"Peg*|Red*":.15,"Peg*|White*":.15,"Plug*|Hub*":.3,"White 4|Hub*":.62,"White 7|Hub*":.62,"White 8|Hub*":.62}};
  }
    function build(p,level,seed) {
    const rand=random(seed), want=Math.min(20,Math.max(1,p.flips)), list=[...explore().values()].filter(x=>x.d>=want && x.d<=want+(want>17?2:1));
    let s=list[rand(list.length)].s; const shut=Array.from({length:N},(_,n)=>n).filter(n=>!clear(turned(s,n))); if (shut.length) s=turned(s,shut[rand(shut.length)]);
    // Hold it so that the finished heart stands upright.
    const way=route(s), turn=way.end.p[0]; s={q:mod(s.q-turn),p:s.p.map(x=>mod(x-turn)),f:s.f,b:0};
    const ids=way.list.flatMap(n=>n?["turn "+n,"flip"]:["flip"]), n=way.list.length;
    const made=globalThis.HeartMesh?HeartMesh.parts(W,p):{list:[],seat:{}}, parts=made.list, rig=rigFor(made.seat,s,ids);
    rig.assembly=false; rig.assemblyNote="slices go in round a bend as red and white pairs, so test.js sweeps it";
    return {layout:{widths:W,start:s,flips:n},parts,rig,path:ids,
      walkthrough:globalThis.PuzzleRig&&parts.length?PuzzleRig.walkthrough(parts,rig,{start:"The heart is broken. Point the yellow grip at two cracks that face each other.",end:"One whole heart."}):[],
      startText:"The slices stand as in the picture.",winText:"A whole heart, one side all red.",
      setupText:"Start from the whole heart and follow the solution backwards, or just play until it is broken.",
      metric:[n,"flips"],secondary:[K,"slices"],difficulty:{metric:"flips",value:n,unit:"flips"},
      difficultyNote:"At least "+n+" flips. The hardest of all "+explore().size+" arrangements needs 20.",
      rules:"Turn the yellow grip until both its ends point at a crack. Then turn one half over. A slice across the line locks it. Make one red heart. Do not force anything.",
      print:"Print every part as it lies, without supports. Slices lie with the joint down. Hub halves lie on the cut face.",
      solution:ids.map((id,i)=>(i+1)+". "+(id==="flip"?"Flip the front half.":"Turn the hub "+Math.abs(+id.slice(5))+(id[5]==="-"?" right.":" left."))).join(" "),reusable:true};
  }
  engines.heart={title:"Heartmend",subtitle:"Mend the heart",
    fields:[["flips","Fewest flips",1,20,1]],printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({flips:[4,8,13,18][level],clearance:.35}),build,
    page:{note:"The same heart serves every seed. A new seed only breaks it in another way.",
      steps:r=>["Hold the yellow grip and turn it inside the ring. It clicks.","When both ends point at a crack, turn one half over about the hub. A slice across the line locks it.","The shortest way home takes "+r.metric[0]+" flips.","You win when you hold one whole heart, red on one side."],
      info:r=>"8 slices · "+r.metric[0]+" flips",kit:()=>"Nothing. One print serves every seed."}};
  globalThis.Heartmend={W,N,home,clear,turned,flipped,key,goal,solved,from,options,explore,depth,route,stand};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Heartmend;
})();
