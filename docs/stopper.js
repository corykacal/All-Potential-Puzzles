// Stopper: get every block into the box so that the last one plugs the hole.
// The room is 3 x 3 x 3 cells. The lid above it is one cell thick and has a
// ragged hole. Blocks are made of cubes and only slide, one at a time.
// A cell is [x,y,z], z=3 is the hole, z>3 is the open air above the box.
(() => {
  "use strict";
  if (!globalThis.StopperMesh && typeof require==="function") require("./stopper-mesh.js");
  const names=["Red","Yellow","Blue","Green","Violet"], paint=[3,0,1,2,4];
  const axes=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]], words=["right","left","back","forward","up","down"];

  // ---- Table of searched puzzles ----
  // 36 letters: who fills each cell, x first, then y, then z from the floor up.
  // Then four numbers: fewest slides, finished boxes that exist on paper, how
  // many of those can really be built, and how many blocks could plug the hole.
  const table=/*TABLE*/[
    ["A.B.CBCCCA.BAABCCCAABAABCCCAABAAB...",4,8,8,0],
    ["AB.AB.ABBABCABB.BBABCACCABC.CC.CC.BC",4,8,8,0],
    ["AAABA.BB.AAAAABBBBAAA..CBBBCCCCCC...",4,18,7,1],
    ["BBBBCC.CCBBB.CC.CCBBBACAAAC...AAAAAA",4,10,6,1],
    ["AABAAACCCAAB.AACCCAAB..ACCCBBBBBB...",4,6,5,2],
    ["AACB.C..CAACBBC.BCAACBBCBBC.A.BB.BB.",5,4,4,0],
    ["BB..BCA.CBBBACCACCBB.ACCAAC...AAAAAA",4,5,4,2],
    ["CCBC.B.BBCCBCCB.BBCCACBA.BB.AA.AA.AA",4,8,3,3],
    [".AA.ACCCCAAAAACC.CAAAABCC.C...BBBBBB",4,12,3,2],
    [".BBABC...BBBACCACCBBBAACAAC...AACAAC",4,2,2,0],
    ["AACAACB.CAAC.ACBBCAAC.BCBBCA..AB.BB.",5,2,2,0],
    ["ACCAACAA.ACCAACAACBBCB.CBB.BB.BB.BB.",4,2,2,2],
    ["BBBA..AA.BBBBBBAAABBCCCC.AABCCCCC...",4,2,2,1],
    ["B..BAABA.BCCBAABAABCCBAABCA.CC.CC.CC",4,4,2,2],
    ["BAABAABBABAABAABB..AACC.CB.CC.CC.CC.",4,4,2,3],
    ["AAAACCCCCAAAAA.CC.A.BBBBCCCBBBBBB...",4,7,2,1],
    ["ACCA.CAACACBA..AACABBABBAA..BB.BB.BB",4,7,2,2],
    [".CCABC.B.ACCABC.BBAACABB.BBAA.AA.A..",6,7,1,3],
    ["CAACAA..BCAACAA.BBCCACBA.BB....BB.BB",6,7,1,2],
    [".BBABCACC.BBABBAAC.BB.BBAAC...AA.AA.",6,6,1,2],
    [".BBCAACAA.BBCAA.AA.BBCBACCA.BB.BB...",6,6,1,2],
    [".BBCABCAA.BBCBBCCA.BB.BB.CA...CC.CC.",6,6,1,2],
    ["...ACCACC.BBACCAAC.BBBBCAACBBBBB....",6,4,1,2],
    [".BBBBB..ACBBCCB.AACCBCCAAAA....AAAAA",6,3,1,2],
    ["BBABAA...BBACAA..CBBACBACCC...CC.CCC",6,3,1,2],
    ["CCCBB.BB.CCCBBABB.CCCBAABA....AAA.AA",5,4,1,2],
    ["CCCCBABBACCCCCABB.C..CCA.AA...AAAAAA",5,4,1,2],
    ["BAABAABB.BAACAABB.CA.CCACB.C..CC.CC.",5,3,1,2],
    ["CCB.BB.AAC.BCCBCAACBBCABCA..AA.AA.AA",5,3,1,2],
    [".C.BAABBA.C.BAABAA.CCBCCBAA.CC.CC.C.",6,3,1,1],
    ["BB.BC.CC.BB.BBACAABB.CAACAA....AA.AA",6,3,1,1],
    [".BBCBBCDD.BBCBBCAD.BBCADCAD....ADCAD",6,8,1,2],
    ["AAAAAACC.AADCDDCCC.DDBDD.BC...BBBBBB",6,8,1,2],
    ["AAAAACDDCA.BABCDCC.BBAB.DDCBBBBB....",7,8,1,2],
    ["ABBABBABB..BAABAAD.DDCADCADCC.CC.CC.",6,8,1,2],
    ["A.DACCACCAADAACACC.ADBBDB.DBB.BB.BB.",6,6,1,2],
    ["B..BCCBBCBDDBCCBBCADDAADAACA..AA.AA.",7,5,1,2],
    ["BAABAAB.DBAABAABDDCA.CCA.CDCC.CC.CC.",6,5,1,2],
    ["BBCDB.DD.BBCDDADD.BACBAADD.AAC.AA...",7,5,1,2],
    ["AA.AADBBBAADBBDBBBAADB.D.CC...CCDCCC",6,4,1,2],
    ["B.AB.ABBACCACDABBACCDCDD.BD.DD.DD.BD",6,4,1,2],
    ["CCCBBAAAACCCBCCBAADDDBD.B..DDDBDD...",6,4,1,2],
    [".A..DDCDDAAABBDCDD.AACBBCDD.AACBBC..",7,6,1,1],
    ["..DAADAA.CDDCBDAABCCDCBDABB....BBBBB",8,12,1,2],
    [".AACBBCBB.AACBBCCB.AADDACCCDD.DDD...",8,11,1,2],
    [".BBDBB.CCDBBDBB.ACDDBDABAAC...DAAAA.",8,7,1,2],
    ["CB.CBD.DDCBBCCDAADCBBCBDAA....AAAAA.",8,21,1,2],
    ["CCADDADDBCAA..ADBBCAACBADB.....BB.BB",8,12,1,2],
    ["CCDCADBA.CCDAADBB..ADAADBB..AD.AD...",10,6,1,1],
    ["DCC.ACBAADCCBAABAADDCD..BBADDCDD....",9,9,1,0],
    ["DD.BBABB.DDACBACBADDACDAC.A.DACCA..A",9,15,1,0],
    ["A.DADDCCDADDAADC.DAADAADCA.BB.BB.CC.",11,2,1,1],
    [".CCBBCBDD.ACB.CBDD.ACADDBDDAA.AD.B..",9,3,1,1],
    [".DBAABACCDD..DBACCDD.DDBACB....BB.CB",9,4,1,1],
    ["BCCACCAD.BCCBCCADD..CBBCADD...BDDADD",9,2,1,1],
    [".D.ADC.ACDDBAACAACDDBAACAACDBB.BB...",8,4,1,1],
    ["CC.ADDAA.CCBADDAD.CCBADBADD.CB.DB.D.",8,4,1,1],
    [".CCDDBDDB.CCDBBDDB.CCABBAAB.CCABB.A.",10,3,1,0],
    ["AADAAD.CCAA.BCDBCCAA.BCDBCD...BC.BCC",9,4,1,0],
    ["BB.AA.AC.BBDBCDACDBBDBCDCCD.BD.CD..D",9,2,1,0],
    ["BB.CCCCDDBB.BDDCDDAB.ADACDDAB.AAAA..",9,2,1,0],
    ["BBB.C..CADBBCCACCADDBDCACCA...DCA.AA",9,2,1,0],
    ["C..AADAADCCBCCDAAD.BBCBBDDD.BBCBB..D",9,4,1,0],
    ["ABCABCAD.ABCABCAD..CCBBCDD..C.DD.DD.",8,4,1,0],
    ["ACCB.DB..ACCBDDBBDACCBDDBBDAA.BD.B..",8,3,1,0],
    ["CBBAA.AA.CBBAADAA.CBBCDDCDD.BBCDD..D",8,3,1,0],
    ["DBBDABDAADBB.AA.AADBBCA.CA.DDDCA.C..",8,4,1,0],
    ["DD.DDACC.BB.CAACCABBBCBACCABBB.BA...",8,3,1,0]
  ]/*END*/;

  const read=text=>{
    const blocks=[], hole=[];
    [...text].forEach((ch,i)=>{
      const c=[i%3,Math.floor(i/3)%3,Math.floor(i/9)];
      if (ch!==".") { (blocks[ch.charCodeAt(0)-65]||=[]).push(c); if (c[2]===3) hole.push([c[0],c[1]]); }
    });
    return {blocks,hole};
  };
  // Turn the whole box, or look at it in a mirror: eight different puzzles to print.
  const twist=(text,k)=>{
    const out=Array(36);
    [...text].forEach((ch,i)=>{
      let x=i%3, y=Math.floor(i/3)%3; const z=Math.floor(i/9);
      if (k&4) x=2-x;
      for (let n=0;n<(k&3);n++) [x,y]=[2-y,x];
      out[x+3*y+9*z]=ch;
    });
    return out.join("");
  };

  // ---- The rule ----
  const G=11, at=(x,y,z)=>(x+4)+G*(y+4)+G*G*z;             // Room for blocks that stick out
  function rule({blocks,hole}) {
    const open=new Set(hole.map(([x,y])=>x+3*y)), K=blocks.length;
    const solid=(x,y,z)=>z>3?false:z<0||x<0||y<0||x>2||y>2||z===3&&!open.has(x+3*y);
    const low=blocks.map(b=>Math.min(...b.map(c=>c[2])));
    const grid=(s,skip)=>{
      const g=new Uint8Array(G*G*12);
      s.forEach((o,i)=>{ if (o && i!==skip) for (const c of blocks[i]) g[at(c[0]+o[0],c[1]+o[1],c[2]+o[2])]=i+1; });
      return g;
    };
    const fits=(i,o,g)=>blocks[i].every(c=>{ const x=c[0]+o[0],y=c[1]+o[1],z=c[2]+o[2]; return !solid(x,y,z) && !g[at(x,y,z)]; });
    const outside=(i,o)=>low[i]+o[2]>3;
    // Every place a block can slide to in one go. null means out of the box.
    function slides(s,i,g=grid(s,i)) {
      const list=[];
      axes.forEach((d,k)=>{
        let o=s[i];
        for (let n=1;n<8;n++) {
          o=o.map((x,j)=>x+d[j]);
          if (k<4 && Math.abs(o[k>>1])>3) break;
          if (!fits(i,o,g)) break;
          if (outside(i,o)) { list.push({k,n,o:null}); break; }
          list.push({k,n,o});
        }
      });
      return list;
    }
    // Every place a block can be lowered to from above, the right way round.
    function drops(s,i,g=grid(s,i)) {
      const list=[];
      for (let x=-2;x<3;x++) for (let y=-2;y<3;y++) for (let z=3-low[i];z>-4;z--) {
        if (!fits(i,[x,y,z],g)) break;
        list.push([x,y,z]);
      }
      return list;
    }
    const won=s=>s.every(Boolean) && (g=>hole.every(([x,y])=>g[at(x,y,3)]) && s.every((o,i)=>blocks[i].every(c=>c[2]+o[2]<4)))(grid(s,-1));
    return {blocks,hole,K,solid,fits,grid,slides,drops,won,outside,low};
  }
  const code=s=>s.reduce((n,o)=>n*729+(o?(o[0]+4)*81+(o[1]+4)*9+(o[2]+4):728),0);
  // Breadth first from the finished box until every block is out. Read
  // backwards, that is the shortest way in.
  function solve(R,cap=400000) {
    const start=Array(R.K).fill(0).map(()=>[0,0,0]), q=[start], from=[-1], how=[null], seen=new Set([code(start)]);
    for (let h=0;h<q.length && q.length<cap;h++) {
      const s=q[h];
      if (s.every(o=>!o)) {
        const path=[]; for (let i=h;from[i]>=0;i=from[i]) path.push({before:q[i],after:q[from[i]],i:how[i].i,k:how[i].k,n:how[i].n});
        return {path,states:q.length};
      }
      for (let i=0;i<R.K;i++) if (s[i]) {
        const g=R.grid(s,i);
        for (const m of R.slides(s,i,g)) {
          const t=s.slice(); t[i]=m.o; const c=code(t);
          if (!seen.has(c)) { seen.add(c); q.push(t); from.push(h); how.push({i,k:m.k,n:m.n}); }
        }
      }
    }
    return {path:null,states:q.length};
  }

  // ---- Turning a block from the way it prints to the way it goes in ----
  const turns=[];
  for (const p of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]) for (let s=0;s<8;s++) {
    const m=[0,1,2].map(i=>[0,1,2].map(j=>p[i]===j?(s>>i&1?-1:1):0));
    const det=m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
    if (det===1) turns.push(m);
  }
  const mul=(m,p)=>m.map(r=>r[0]*p[0]+r[1]*p[1]+r[2]*p[2]), back=m=>[0,1,2].map(i=>[0,1,2].map(j=>m[j][i]));
  function lying(cells) {                                  // Every cube stands on a cube or on the bed
    let best=null;
    for (const m of turns) {
      const q=cells.map(c=>mul(m,c)), lo=[0,1,2].map(i=>Math.min(...q.map(c=>c[i]))), r=q.map(c=>c.map((x,i)=>x-lo[i]));
      const has=new Set(r.map(c=>c.join()));
      if (!r.every(c=>!c[2] || has.has([c[0],c[1],c[2]-1].join()))) continue;
      const score=100*r.filter(c=>!c[2]).length-10*Math.max(...r.map(c=>c[2]))-Math.max(...r.map(c=>c[1]))+(m[2][2]===1?.5:0);
      if (!best || score>best.score) best={score,m,cells:r};
    }
    return best;
  }
  function spin(m) {                                       // Matrix to axis and angle
    const c=(m[0][0]+m[1][1]+m[2][2]-1)/2, angle=Math.acos(Math.max(-1,Math.min(1,c)));
    if (angle<1e-6) return {axis:[0,0,1],rotate:0};
    if (angle>Math.PI-1e-6) {
      const d=[0,1,2].map(i=>Math.sqrt(Math.max(0,(m[i][i]+1)/2))), k=d.indexOf(Math.max(...d));
      return {axis:d.map((x,i)=>i===k?x:(m[k][i]+m[i][k])/(4*d[k])),rotate:Math.PI};
    }
    const s=2*Math.sin(angle);
    return {axis:[(m[2][1]-m[1][2])/s,(m[0][2]-m[2][0])/s,(m[1][0]-m[0][1])/s],rotate:angle};
  }

  function build(params,level,seed) {
    const random=PuzzleLab.random(seed), list=choose(params);
    const pick=list[random(list.length)], text=twist(pick[0],random(8)), layout={cells:text,fits:pick[2],ways:pick[3],plugs:pick[4]}, R=rule(read(text));
    const {pitch:P,clearance}=params, S=StopperMesh.sizes(params), e=clearance/2, {path}=solve(R);
    if (!path) throw Error("This set of blocks cannot be put in.");

    const parts=[];
    const boxMesh=StopperMesh.box(R.hole.map(([x,y])=>[x,2-y]),params);
    parts.push(PuzzleGeometry.part("Box",boxMesh,PuzzleLab.dark,[0,0,S.top/2],0,true));
    parts.push(PuzzleGeometry.part("Floor",StopperMesh.floor(params),PuzzleLab.dark,[0,0,StopperMesh.base/2]));
    const turn=[];
    // Blocks lie beside the box in two rows, the tall ones behind.
    const lies=R.blocks.map(lying), meshes=lies.map(l=>StopperMesh.cubes(l.cells,P,e)), spans=meshes.map(m=>PuzzleGeometry.bounds(m.v).size);
    const rows=[...spans.keys()].sort((a,b)=>spans[b][2]-spans[a][2]), behind=rows.slice(0,Math.ceil(R.K/2)), spot=[];
    for (const row of [behind,rows.slice(behind.length)]) {
      let x=S.out+20;
      for (const i of row) { spot[i]=[x+spans[i][0]/2,row===behind?spans[i][1]/2+9:-spans[i][1]/2-9,spans[i][2]/2]; x+=spans[i][0]+18; }
    }
    R.blocks.forEach((cells,i)=>{
      const lie=lies[i], size=spans[i], centre=spot[i];
      const M=back(lie.m), from=lie.cells[0].map((c,j)=>centre[j]-size[j]/2-e+(c+.5)*P);
      const c0=cells[0], home=[(c0[0]-1)*P,(c0[1]-1)*P,StopperMesh.base+(c0[2]+.5)*P];
      // pivot is the block's own centre, so home = pivot + M (from - pivot) + shift
      const arm=mul(M,from.map((v,j)=>v-centre[j]));
      turn.push({...spin(M),pivot:centre,shift:home.map((v,j)=>v-centre[j]-arm[j]),reach:Math.hypot(...size)/2,centre});
      parts.push(PuzzleGeometry.part(names[i],meshes[i],PuzzleLab.colors[paint[i]],centre));
    });
    // The same block held another way round, for the tries that must fail.
    const other=(i,T)=>{
      const q=R.blocks[i].map(c=>mul(T,c)), lo=[0,1,2].map(j=>Math.min(...q.map(c=>c[j]))), cells=q.map(c=>c.map((v,j)=>v-lo[j])), lie=lying(R.blocks[i]), centre=turn[i].centre;
      const M=back(lie.m).map((_,a)=>[0,1,2].map(b=>[0,1,2].reduce((n,k)=>n+T[a][k]*lie.m[b][k],0))), size=parts[i+2].size;
      const from=lie.cells[0].map((c,j)=>centre[j]-size[j]/2-e+(c+.5)*P), arm=mul(M,from.map((v,j)=>v-centre[j])), home=[(cells[0][0]-1)*P,(cells[0][1]-1)*P,StopperMesh.base+(cells[0][2]+.5)*P];
      const t={...spin(M),pivot:centre}, shift=home.map((v,j)=>v-centre[j]-arm[j]);
      return {cells,at:(o,z)=>({...t,dx:shift[0]+o[0]*P,dy:shift[1]+o[1]*P,dz:z===undefined?shift[2]+o[2]*P:z})};
    };
    const held=(i,o,z)=>{ const {axis,rotate,pivot,shift}=turn[i]; return {axis,rotate,pivot,dx:shift[0]+o[0]*P,dy:shift[1]+o[1]*P,dz:z===undefined?shift[2]+o[2]*P:z}; };
    const sky=i=>S.top+3*P+turn[i].reach+2-turn[i].centre[2];   // Clear of anything that sticks out
    const way=(i,o)=>[{},{[names[i]]:{dz:sky(i)}},{[names[i]]:{axis:turn[i].axis,pivot:turn[i].pivot,rotate:turn[i].rotate,dz:sky(i)}},{[names[i]]:held(i,o,sky(i))},{[names[i]]:held(i,o)}];
    const pose=s=>Object.fromEntries(s.flatMap((o,i)=>o?[[names[i],held(i,o)]]:[]));
    const swap=(s,i,o)=>{ const t=s.slice(); t[i]=o; return t; };
    const idIn=(i,o)=>names[i]+" in "+o.join(), idGo=(i,k,n)=>names[i]+" "+words[k]+" "+n;
    const cellsOf=n=>n===1?"1 cube":n+" cubes";
    function moves(s) {
      const list=[];
      for (let i=0;i<R.K;i++) {
        const g=R.grid(s,i);
        if (!s[i]) for (const o of R.drops(s,i,g)) list.push({id:idIn(i,o),to:swap(s,i,o),path:way(i,o),
          say:"Turn the "+names[i].toLowerCase()+" block as shown and lower it into the hole."});
        else for (const m of R.slides(s,i,g)) list.push(m.o
          ?{id:idGo(i,m.k,m.n),to:swap(s,i,m.o),path:[{},{[names[i]]:held(i,m.o)}],say:"Slide the "+names[i].toLowerCase()+" block "+words[m.k]+" by "+cellsOf(m.n)+"."}
          :{id:names[i]+" out",to:swap(s,i,null),path:[{[names[i]]:held(i,s[i])},...way(i,s[i]).slice(1,4).reverse(),{[names[i]]:{}}],say:"Lift the "+names[i].toLowerCase()+" block out."});
      }
      return list;
    }
    // What a player tries and what must not work: pushing on into a wall, the
    // lid or another block, two blocks at once, and lowering onto the lid.
    function blocked(s) {
      const list=[], all=R.grid(s,-1);
      for (let i=0;i<R.K;i++) {
        const g=R.grid(s,i);
        if (s[i]) axes.forEach((d,k)=>{
          const o=s[i].map((v,j)=>v+d[j]);
          if (!R.fits(i,o,g)) list.push({id:names[i]+" "+words[k]+" into something",path:[{},{[names[i]]:held(i,o)}]});
        });
        else {
          const free=new Set(R.drops(s,i,g).map(String));
          for (let a=-1;a<2;a++) for (let b=-1;b<2;b++) {
            const o=[a,b,2-R.low[i]];
            if (!free.has(String(o))) list.push({id:names[i]+" onto the lid "+a+","+b,path:[{[names[i]]:held(i,o,sky(i))},{[names[i]]:held(i,o)}]});
          }
          // Held a way that the hole does not pass, over any part of the hole.
          if (s.every(o=>!o)) turns.forEach((T,k)=>{
            const w=other(i,T), foot=w.cells.filter(c=>!c[2]);
            for (const [hx,hy] of R.hole) { const o=[hx-foot[0][0],hy-foot[0][1],3]; if (foot.every(c=>!R.solid(c[0]+o[0],c[1]+o[1],3))) return; }
            // Only claim a stop where a cube lands on the lid. A block may also straddle the outer wall.
            const lid=c=>c[0]>=0&&c[1]>=0&&c[0]<3&&c[1]<3&&R.solid(c[0],c[1],3);
            const o=R.hole.map(([hx,hy])=>[hx-foot[0][0],hy-foot[0][1],3]).find(o=>foot.some(c=>lid([c[0]+o[0],c[1]+o[1]])));
            if (o) list.push({id:names[i]+" wrong way round "+k,path:[{[names[i]]:w.at(o,sky(i))},{[names[i]]:w.at(o)}]});
          });
        }
      }
      // Two blocks pushed together.
      for (let i=0;i<R.K;i++) for (let j=i+1;j<R.K;j++) if (s[i]&&s[j]) axes.forEach((d,k)=>{
        const t=swap(s,i,null); t[j]=null; const g=R.grid(t,-1), a=s[i].map((v,n)=>v+d[n]), b=s[j].map((v,n)=>v+d[n]);
        if (!R.fits(i,a,g) || !R.fits(j,b,g)) list.push({id:names[i]+" and "+names[j]+" "+words[k]+" together",path:[{},{[names[i]]:held(i,a),[names[j]]:held(j,b)}]});
      });
      return list;
    }
    // path runs from the finished box outwards, already reversed by solve().
    const start=Array(R.K).fill(null), solution=path.map(({before,after,i,k,n})=>before[i]===null?idIn(i,after[i]):idGo(i,k^1,n));
    const end=path.reduce((s,p)=>p.after,start);
    const rig={start,solution,won:R.won,pose,moves,blocked,press:{"Box|Floor":.4},
      show:{start:{},win:pose(end)},directions:["+z","-z"],built:()=>parts.slice(0,2)};
    const walkthrough=PuzzleRig.walkthrough(parts,rig,{start:"All blocks are out of the box.",end:"The hole is gone and the top is flat."});
    const last=names[path[path.length-1].i];
    return {layout,parts,rig,walkthrough,path:solution,
      startText:"Box empty, blocks on the table.",winText:"All blocks inside, hole filled, top flat.",
      setupText:"Turn the box over and slide the blocks out.",
      metric:[path.length,"slides"],secondary:[R.K,"blocks"],
      difficulty:{metric:"slides",value:path.length,unit:"slides"},
      difficultyNote:pick[2]+" finished boxes exist on paper. "+(pick[3]===1?"Only one of them":pick[3]+" of them")+" can be put in through the hole.",
      rules:"Put every block inside the box. Blocks go in through the hole and slide under the lid. You win when the hole is filled and the top is flat. Nothing may stick out.",
      print:"Box hole side down, floor and blocks as they lie. No supports. Press the floor into the open side of the box for good.",
      solution:"The "+last.toLowerCase()+" block goes in last. "+walkthrough.slice(1).map((w,i)=>(i+1)+". "+w.caption).join(" "),reusable:false};
  }
  const levels=[{blocks:3,minimum:4,ways:8},{blocks:3,minimum:5,ways:1},{blocks:4,minimum:6,ways:1},{blocks:4,minimum:8,ways:1}];
  function choose({blocks,minimum,ways}) {
    const list=table.filter(r=>new Set(r[0].replaceAll(".","")).size===blocks && r[1]>=minimum && (ways===1?r[3]===1:r[3]>1&&r[3]<=ways)), low=Math.min(...list.map(r=>r[1]));
    if (!list.length) throw Error("No box like that in the table. Ask for fewer slides or another number of blocks.");
    return list.filter(r=>r[1]<=low+(low<8?1:3));          // Long ones are rare, so take a wider band
  }

  PuzzleLab.engines.stopper={
    title:"Stopper",subtitle:"Fill the box, top flat",
    fields:[["blocks","Blocks",3,4,1],["minimum","Fewest slides",3,10,1],["ways","Most ways in",1,8,1]],
    printFields:[["pitch","Cube size (mm)",14,20,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({...levels[level],pitch:[14,16,18][size],clearance:.35}),
    build,
    page:{
      note:"The blocks fit the box in many ways on paper. Few can be built, on most levels just one. A block that fits the hole may still be the wrong one to keep for last.",
      steps:r=>["Start with the box empty and the "+r.secondary[0]+" blocks on the table.","Lower a block through the hole, then slide it under the lid. Tip the box or push with a finger.","Blocks may be turned any way before they go in.","You win when every block is inside and the top is flat under your palm."],
      info:r=>r.secondary[0]+" blocks · "+r.metric[0]+" slides",
      kit:()=>"A new seed needs a new box and new blocks. The floor stays the same."
    }
  };
  globalThis.StopperRule={table,read,twist,rule,solve,turns,mul,lying};
  if (typeof module==="object" && module.exports) module.exports=globalThis.StopperRule;
})();
