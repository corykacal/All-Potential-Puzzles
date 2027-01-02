// DOME. Seven posts turn in place, a sixth of a turn at a time.
//
// Post 0 is the centre. Posts 1 to 6 stand round it at 0, 60 up to 300 degrees.
// A place is seven numbers: how many clicks each post has turned to the left from
// the dome pose. In that pose side k of every post faces 60k degrees and corner k
// sits between sides k and k+1. Each pattern has two bit masks per post: which
// corners are sharp and which sides are flat.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=7, S=6**N, range=n=>Array.from({length:n},(_,i)=>i);
  const pow=range(N).map(i=>6**i), sixth=Math.PI/3;
  const next=range(N).map(i=>range(6).map(d=>{
    const at=i=>i?[Math.cos((i-1)*sixth),Math.sin((i-1)*sixth)]:[0,0], [x,y]=at(i);
    return range(N).findIndex(j=>{ const [u,v]=at(j); return Math.hypot(u-x-Math.cos(d*sixth),v-y-Math.sin(d*sixth))<.01; });
  }));
  // The one rule. A sharp corner can swing past a neighbour only where that
  // neighbour shows a scooped side. Round corners always pass. Gives the post
  // that stops the turn, or -1. way is 1 for left and -1 for right.
  function stopper(layout,a,i,way) {
    for (let d=0;d<6;d++) {
      const j=next[i][d]; if (j<0) continue;
      const corner=(way>0?d-1:d)-a[i]+12;
      if (layout.corners[i]>>corner%6&1 && layout.flats[j]>>(d+3-a[j]+6)%6&1) return j;
    }
    return -1;
  }
  const turned=(a,i,way)=>a.map((q,k)=>k===i?(q+way+6)%6:q);
  const won=a=>a.slice(1).every(q=>!q);
  const code=a=>a.reduce((s,q,i)=>s+q*pow[i],0), decode=s=>range(N).map(i=>Math.floor(s/pow[i])%6);

  // Fewest clicks from every place to a dome, by one sweep back from the domes.
  // Only places that can be reached by playing from the built dome are listed.
  function distances(layout) {
    const sharp=range(N).map(i=>range(6).map(q=>[-1,1].map(w=>range(6).filter(d=>next[i][d]>=0 && layout.corners[i]>>((w>0?d-1:d)-q+12)%6&1).map(d=>[next[i][d],d]))));
    const flat=range(N).map(j=>range(6).map(d=>range(6).map(q=>layout.flats[j]>>(d+3-q+6)%6&1)));
    const dig=new Uint8Array(N), D=new Int16Array(S), Q=new Int32Array(S);
    function sweep(from) {
      let n=0; D.fill(-1); for (const s of from) { D[s]=0; Q[n++]=s; }
      for (let h=0;h<n;h++) {
        const s=Q[h]; let x=s; for (let i=0;i<N;i++) { const y=(x/6)|0; dig[i]=x-6*y; x=y; }
        for (let i=0;i<N;i++) for (let w=0;w<2;w++) {
          let free=true; for (const [j,d] of sharp[i][dig[i]][w]) if (flat[j][d][dig[j]]) { free=false; break; }
          if (!free) continue;
          const q=dig[i], t=w?(q===5?s-5*pow[i]:s+pow[i]):(q===0?s+5*pow[i]:s-pow[i]);
          if (D[t]<0) { D[t]=D[s]+1; Q[n++]=t; }
        }
      }
      return n;
    }
    sweep([0]);
    const n=sweep(range(6).filter(q=>D[q]>=0));
    return {D,Q:Q.subarray(0,n)};
  }

  // Patterns found by a long search, easiest level first. Fourteen letters each:
  // the sharp corners of posts 0 to 6, then their flat sides.
  const letters="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
  const found=/*FOUND*/[
    ["GHHan0800Hz0G1","54Ep7N4OW10GOG","AliG2BL1O0AK02","II02G44Eoh892A","3GLq7J2X0JW63W","SGnGfHG8JAR421",
     "QnKC4W42BY2kGD","4419O21v2d1IMO","sD-L-w0W2e1Wm9","0WVgOM1nIiI0-j","NqD47Jtm0CC2gY","H4F8DNA3cB9Ku2",
     "p46H9W6bmH8aHx","1mKznzV0ojaG2w","qOt_KU1X3qee8W","mE9N1W2amQSyz1"],
    ["04b1YW94Ylk2J_","0YKJ5W8T0WI9Fi","8aYZ0WGmuFklNP","8meyy2VmYWmXCW","8jm50WK2AUZd5j","Mq33Cb0VWEL74X",
     "aW85WC639OxMLf","OXY8pJI3FR5ACC","3D0D66I5q3uhFK","2850mKOVsguO3J","J-57TL8H0G4kEL","miVIXjoWLsQ21Y",
     "8568C5PDL5ROjz","C7BPAY95J7ZK7B","1ims86FU25cJ50","OHaNUmgXlIuOBW"],
    ["2H6E702VfQzMFW","i2Bb69GUUJjd5W","YW1iHqY9ezfp6k","I6hGRZOOUiejEA","He1GXC8s05_pl2","LH11e4yVeraozM",
     "LFYPGnLKO9qzZC","G0i9-pPcYTAZl3","u4B2I1H5lCxTBv","Hx4YEA-Fuq2FyA","efWD5GWv0zytyQ","emO2SqtyTzFwxY",
     "dS97craaJxWHSE","u4SOe7qJwUhfyb","BNHHiUafUIu2gD","ygORtwIHm9mGsg"],
    ["cGNWIh4kkeuel-","TZfvAmeuM-sdU9","B9cWXqAlffz2WV","oi-C-2QUazkICV","SZIqnuQLzLnRpk","p3dpaG2xVjORyy",
     "AwGXwL67ulLV3V","3Ejy4w_EwAbl-C","CjAiPNdSgzJu9U","-zmD9SVUx0jP-C","3w_yxZDR6e3F3d","klaD95lj2vbeTF",
     "zAbgBvNwUYhs70","C1lqbQBrkPDx2j","RP5mnqhDzw2y1T","9VPzZKpiriezbz"]]/*END*/;
  // Each pattern also works turned round or mirrored, so it gives twelve puzzles.
  const spin=(m,n)=>(m<<n|m>>6-n)&63, flip=(m,f)=>range(6).reduce((s,k)=>s|(m>>k&1)<<f(k),0);
  function pattern(level,pick) {
    const list=found[level], all=[...list[pick%list.length]].map(c=>letters.indexOf(c));
    let corners=all.slice(0,N), flats=all.slice(N);
    const n=Math.floor(pick/list.length)%6, mirror=Math.floor(pick/list.length/6)%2;
    if (mirror) { const to=i=>i?(7-i)%6+1:0; corners=range(N).map(i=>flip(corners[to(i)],k=>5-k)); flats=range(N).map(i=>flip(flats[to(i)],k=>(6-k)%6)); }
    const from=i=>i?(i-1+6-n)%6+1:0;
    return {corners:range(N).map(i=>spin(corners[from(i)],n)),flats:range(N).map(i=>spin(flats[from(i)],n))};
  }
  const label=(i,way)=>i+(way>0?"+":"-");
  // One shortest way home. It stays on the same post while it can.
  function solve(layout,start,D) {
    const path=[]; let a=start;
    while (!won(a)) {
      const d=D[code(a)]; let best=null;
      for (let i=0;i<N;i++) for (const w of [1,-1]) if (stopper(layout,a,i,w)<0) {
        const b=turned(a,i,w);
        if (D[code(b)]===d-1 && (!best || label(i,w)===path[path.length-1])) best=[label(i,w),b];
      }
      path.push(best[0]); a=best[1];
    }
    return path;
  }

  function rigOf(layout,parts,p,start,solution) {
    const M=globalThis.DomeMesh, s=M.sizes(p), pivot=range(N).map(i=>[...M.spot(s,i),0]), clipName=i=>"Clip "+(i+1);
    // Clips print lying down and stand up in the puzzle.
    const up=Object.fromEntries(range(N).map(i=>[clipName(i),{rotate:Math.PI/2,axis:[1,0,0],pivot:[...parts.find(q=>q.name===clipName(i)).center]}]));
    const at=(i,q)=>({[M.names[i]]:{rotate:q*sixth,pivot:pivot[i]}});
    const pose=a=>Object.assign({},up,...a.map((q,i)=>at(i,q)));
    const each=f=>range(N).flatMap(i=>[1,-1].flatMap(way=>f(i,way)));
    const say=(i,way)=>"Turn "+(i?"post "+i:"the centre")+" one click "+(way>0?"left.":"right.");
    return {start,solution,won,pose,
      moves:a=>each((i,way)=>stopper(layout,a,i,way)<0?[{id:label(i,way),to:turned(a,i,way),say:say(i,way),path:[{},at(i,a[i]+way)]}]:[]),
      blocked:a=>{
        const list=each((i,way)=>{
          const j=stopper(layout,a,i,way); if (j<0) return [];
          const go=at(i,a[i]+way);
          return [{id:label(i,way),path:[{},go]},
            // The neighbour is left half-way between two clicks first.
            ...[1,-1].filter(v=>stopper(layout,a,j,v)<0).map(v=>({id:label(i,way)+" with "+j+" half turned "+(v>0?"left":"right"),path:[at(j,a[j]+v/2),go]}))];
        });
        // One of these stops again, now with both posts turned together. Every place tries another one.
        const stuck=each((i,way)=>{ const j=stopper(layout,a,i,way); return j<0?[]:[[i,way,j]]; }), n=code(a);
        for (const [i,way,j] of stuck.slice(n%stuck.length||0).slice(0,1)) {
          const v=n%2?1:-1;
          list.push({id:label(i,way)+" and "+label(j,v)+" together",dense:true,path:[{},{...at(i,a[i]+way/2),...at(j,a[j]+v/2)},{...at(i,a[i]+way),...at(j,a[j]+v)}]});
        }
        // A post pulled up brings its clip along, until the clip's bar meets the base.
        const lift=i=>({id:"lift "+(i?"post "+i:"the centre"),path:[{},{[M.names[i]]:{rotate:a[i]*sixth,pivot:pivot[i],dz:20},[clipName(i)]:{...up[clipName(i)],dz:20}}]});
        return [...list,...range(N).map(lift)];
      },
      show:{start:pose(start),win:pose([0,0,0,0,0,0,0]),flower:pose([0,3,3,3,3,3,3])},
      // The arms of a clip bend when a post clicks round and when the clip is pushed in.
      press:{"Clip*|Post*":1.4,"Clip*|Centre":1.4}};
  }
  const plural=n=>n===1?"":"s";
  engines.dome={
    title:"Dome",subtitle:"Make one smooth hill",
    fields:[["minimum","Fewest turns",6,40]],
    printFields:[["pitch","Post pitch (mm)",42,48,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({minimum:[10,15,22,32][level],pitch:44,clearance:.35}),
    build(p,level,seed) {
      const rand=random(seed), layout=pattern(level,rand(found[level].length*12)), {D,Q}=distances(layout);
      // A start as many turns away as asked, with at least five of the six outer posts askew.
      const far=D[Q[Q.length-1]], goal=Math.min(p.minimum,far), near=[];
      for (const s of Q) if (D[s]===goal) near.push(s);
      const rough=near.filter(s=>decode(s).slice(1).filter(q=>q).length>4), pool=rough.length?rough:near;
      const start=decode(pool[rand(pool.length)]), solution=solve(layout,start,D), n=solution.length;
      const parts=DomeMesh.parts(layout,p), rig=rigOf(layout,parts,p,start,solution);
      rig.built=()=>PuzzleRig.frame(parts,rig,[0,0,0,0,0,0,0]);
      const words=solution.map(id=>(id[0]==="0"?"C":id[0])+(id[1]==="+"?"L":"R")).join(" ");
      return {layout:{...layout,start},parts,rig,path:solution,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:"Every post leans its own way.",end:"One smooth hill."}),
        startText:"The seven tops point every way.",winText:"The seven tops make one smooth hill.",
        setupText:"Build it as the finished hill. To mix it, twist posts at random for a minute, or play the solution backwards to get the start shown.",
        metric:[n,"turns"],secondary:[7,"posts"],difficulty:{metric:"turns",value:n,unit:"turns"},
        difficultyNote:"Fewest clicks from the start shown to the hill. The furthest place is "+far+" click"+plural(far)+" away.",
        rules:"Turn one post at a time. Each click is a sixth of a turn. A sharp corner passes a neighbour only where that neighbour shows a scooped side. A round corner always passes.",
        print:"Two plates, no supports. First the base with the seven clips lying flat beside it, then the seven posts standing up. To build it, set one post at a time on its hub, number over number, hold it down and press a clip in from below until it snaps.",
        solution:"C is the centre. Post 1 stands at the notch in the rim, and the others follow to the left. L is one click left, R one click right. "+words,
        reusable:false};
    },
    page:{
      note:"Every seed cuts the corners and sides of the posts in a new way. The base and the clips stay the same.",
      steps:()=>["Twist the posts at random until the hill is a mess.","Turn one post at a time. It clicks six times in a full turn.","A sharp corner needs a scoop to swing past. Turn the neighbour, or come back later.","You win when the tops make one smooth hill. Then try for a flower, with every outer post turned half-way round."],
      info:r=>"7 posts · "+r.metric[0]+" turns",
      kit:()=>"Seven new posts and seven clips. The base fits every seed of the same size."
    }
  };
  globalThis.DomeRule={N,S,next,stopper,turned,won,distances,code,decode,solve,pattern,found,letters};
})();
