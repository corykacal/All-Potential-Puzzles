// Half-moons in the streets of a 2 by 2 town. Rule, solver, generator and rig.
//
// The town is drawn on 7 by 7 squares, each one street wide. Blocks are 2 by 2
// squares, streets 2 by 1, crossings 1 by 1. A half-moon covers two squares in
// a line and leans its flat side on one block. One step is either
//   a slide of one square along the street, if that square is free, or
//   a swing round a corner of its own block, when its middle is at that corner
//   and the square round the corner is free.
// One move is one half-moon, taken any number of steps.
(() => {
  "use strict";
  if (typeof require==="function") { if (!globalThis.RoundblockMesh) require("./roundblock-mesh.js"); }
  const {engines,random,colors,dark}=PuzzleLab, M=()=>globalThis.RoundblockMesh;
  const N=7, range=n=>Array.from({length:n},(_,i)=>i), cell=(x,y)=>y*N+x;
  const isBlock=(x,y)=>x>=0&&y>=0&&x<N&&y<N&&x%3>0&&y%3>0;
  // Ways to lean: toward +y, -y, +x, -x. turn is the angle of a moon made with its body on the +y side.
  const leans=[[0,1,Math.PI],[0,-1,0],[1,0,Math.PI/2],[-1,0,-Math.PI/2]];
  // Streets 0..11: rows of horizontal ones first, then vertical ones.
  const streets=[];
  for (let j=0;j<3;j++) for (let i=0;i<2;i++) streets.push({cells:[cell(3*i+1,3*j),cell(3*i+2,3*j)],across:false,x:3*i+1.5,y:3*j});
  for (let j=0;j<2;j++) for (let i=0;i<3;i++) streets.push({cells:[cell(3*i,3*j+1),cell(3*i,3*j+2)],across:true,x:3*i,y:3*j+1.5});

  const places=[], at=new Map();
  for (let y=0;y<N;y++) for (let x=0;x<N;x++) for (const across of [false,true]) {
    const a=[x,y], b=across?[x,y+1]:[x+1,y];
    if (b[0]>=N || b[1]>=N || isBlock(...a) || isBlock(...b) || (across?x%3:y%3)) continue;
    for (const lean of across?[2,3]:[0,1]) {
      const [lx,ly]=leans[lean], on=[a,b].map(([p,q])=>isBlock(p+lx,q+ly));
      if (!on[0] && !on[1]) continue;
      const [bx,by]=on[0]?a:b, block=Math.floor((bx+lx)/3)+2*Math.floor((by+ly)/3);
      at.set(a+"|"+across+"|"+lean,places.length);
      // hinge: where the middle of the flat side touches the block, in squares from the board's middle
      places.push({cells:[cell(...a),cell(...b)],lean,block,parked:on[0]&&on[1],turn:leans[lean][2],
        hinge:[(a[0]+b[0])/2-3+lx/2,(a[1]+b[1])/2-3+ly/2],steps:[]});
    }
  }
  const find=(x,y,across,lean)=>at.get([x,y]+"|"+across+"|"+lean);
  const link=(a,b,step)=>{ if (a!==undefined && b!==undefined) { places[a].steps.push({to:b,...step}); places[b].steps.push({to:a,...step,angle:step.angle&&-step.angle}); } };
  for (let y=0;y<N;y++) for (let x=0;x<N;x++) {
    for (const l of [0,1]) link(find(x,y,false,l),find(x+1,y,false,l),{kind:"slide"});
    for (const l of [2,3]) link(find(x,y,true,l),find(x,y+1,true,l),{kind:"slide"});
    if (x%3 || y%3) continue;
    const q=Math.PI/2;
    link(find(x-1,y,false,1),find(x,y-1,true,3),{kind:"swing",angle:-q});    // block down and left
    link(find(x,y,false,1),find(x,y-1,true,2),{kind:"swing",angle:q});
    link(find(x-1,y,false,0),find(x,y,true,3),{kind:"swing",angle:q});
    link(find(x,y,false,0),find(x,y,true,2),{kind:"swing",angle:-q});
  }
  const parkedAt=range(4).map(b=>places.flatMap((p,i)=>p.parked&&p.block===b?[i]:[]));

  // Everywhere one moon can go while the others stay, with the step that leads there.
  function reach(filled,from) {
    const seen=new Map([[from,null]]), list=[from];
    for (const i of list) for (const s of places[i].steps) if (!seen.has(s.to) && places[s.to].cells.every(c=>!filled[c])) { seen.set(s.to,{from:i,step:s}); list.push(s.to); }
    return seen;
  }
  const fill=(layout,spots)=>{ const f=new Uint8Array(N*N); for (const h of layout.hedges) for (const c of streets[h].cells) f[c]=1; for (const i of spots) for (const c of places[i].cells) f[c]=1; return f; };
  const key=spots=>[...spots.slice(0,4).toSorted((a,b)=>a-b),...spots.slice(4).toSorted((a,b)=>a-b)].join();
  const won=(layout,spots)=>layout.homes.every((h,k)=>spots.slice(4*k,4*k+4).every(i=>places[i].parked && places[i].block===h));
  function movesFrom(layout,spots) {
    const out=[], filled=fill(layout,spots);
    spots.forEach((from,m)=>{
      for (const c of places[from].cells) filled[c]=0;
      for (const [to,how] of reach(filled,from)) if (to!==from) out.push({m,to,how});
      for (const c of places[from].cells) filled[c]=1;
    });
    return out;
  }
  // Breadth first from both ends. Good for the short ones, tables hold the rest.
  function solve(layout,start,cap=400000) {
    const goal=layout.homes.flatMap(h=>parkedAt[h]), sides=[new Map([[key(start),{spots:start}]]),new Map([[key(goal),{spots:goal}]])], fronts=[[start],[goal]];
    if (won(layout,start)) return [];
    while (fronts[0].length && fronts[1].length) {
      const s=fronts[0].length<=fronts[1].length?0:1, next=[];
      for (const spots of fronts[s]) { const from=key(spots); for (const {m,to} of movesFrom(layout,spots)) {
        const n=spots.slice(); n[m]=to; const k=key(n); if (sides[s].has(k)) continue;
        sides[s].set(k,{spots:n,from}); next.push(n);
        if (sides[1-s].has(k)) {
          const walk=(side,k)=>{ const l=[]; for (;k;k=side.get(k).from) l.push(side.get(k).spots); return l; };
          return [...walk(sides[0],k).reverse(),...walk(sides[1],k).slice(1)];
        }
      } }
      if (sides[0].size+sides[1].size>cap) return null;
      fronts[s]=next;
    }
    return null;
  }

  // ---- plastic and the moving model --------------------------------------
  const cache=new Map();
  const shape=(name,p,...rest)=>{ const k=JSON.stringify([name,p.W,p.clearance,...rest]); if (!cache.has(k)) { if (cache.size>40) cache.clear(); cache.set(k,M()[name](p,...rest)); } return cache.get(k); };
  const put=(name,mesh,color,[x,y,h],rotate=0,invert=false)=>{
    const b=PuzzleGeometry.bounds(mesh.v), c=b.lo.map((l,i)=>l+b.size[i]/2), s=Math.sin(rotate), k=Math.cos(rotate);
    return PuzzleGeometry.part(name,mesh,color,[x+c[0]*k-c[1]*s,y+c[0]*s+c[1]*k,h+c[2]],rotate,invert);
  };
  const names=["Ray petal","Ring petal"];
  function parts(layout,p) {
    const W=p.W, z=M().z, out=[put("Board",shape("board",p),dark,[0,0,0])];
    range(4).forEach(b=>{ const k=layout.homes.indexOf(b); out.push(put(k<0?"Plain block "+(b+1):k?"Ring block":"Ray block",shape("block",p,k<0?null:k),k<0?dark:colors[k?3:0],[1.5*W*(b%2?1:-1),1.5*W*(b>1?1:-1),z.floor])); });
    layout.hedges.forEach((h,i)=>out.push(put("Hedge "+(i+1),shape("hedge",p),colors[5],[(streets[h].x-3)*W,(streets[h].y-3)*W,.3],streets[h].across?Math.PI/2:0,true)));
    layout.start.forEach((i,m)=>out.push(put(names[m>>2]+" "+(m%4+1),shape("petal",p,m>>2),colors[m>>2?3:0],[places[i].hinge[0]*W,places[i].hinge[1]*W,z.floor],places[i].turn)));
    return out;
  }
  const free2=(p,free)=>p.cells.every(free), dir=(a,b)=>[Math.sign(b.hinge[0]-a.hinge[0]),Math.sign(b.hinge[1]-a.hinge[1])];
  function rig(layout,p,route) {
    const W=p.W, name=m=>names[m>>2]+" "+(m%4+1), start=layout.start;
    const pose=(m,i,turn=places[i].turn)=>{ const o=places[start[m]].hinge; return {rotate:turn-places[start[m]].turn,pivot:[o[0]*W,o[1]*W,0],dx:(places[i].hinge[0]-o[0])*W,dy:(places[i].hinge[1]-o[1])*W}; };
    const way=(m,how,to)=>{ const l=[]; for (let i=to;i!==undefined;) { const h=how(i); l.unshift({i,step:h?.step}); i=h?h.from:undefined; } return l; };
    const moves=spots=>{
      const filled=fill(layout,spots), out=[];
      spots.forEach((from,m)=>{
        for (const c of places[from].cells) filled[c]=0;
        const seen=reach(filled,from);
        for (const to of seen.keys()) if (to!==from) {
          let turn=places[from].turn; const line=way(m,i=>seen.get(i),to).map(({i,step})=>{ if (step?.angle) turn+=step.angle; return {[name(m)]:pose(m,i,turn)}; });
          const next=spots.slice(); next[m]=to; out.push({id:m+">"+to,to:next,path:line,say:say(m+">"+to)});
        }
        for (const c of places[from].cells) filled[c]=1;
      });
      return out;
    };
    // Everything a player will try that plastic must stop.
    const blocked=spots=>{
      const filled=fill(layout,spots), out=[], free=c=>!filled[c];
      spots.forEach((i,m)=>{
        const p=places[i], n=name(m), here=pose(m,i), [lx,ly]=leans[p.lean], add=(id,...path)=>out.push({id:m+" "+id,path:[{},...path.map(q=>({[n]:q}))]});
        for (const c of p.cells) filled[c]=0;
        add("lift",{...here,dz:12});
        add("pull off its block",{...here,dx:here.dx-lx*6,dy:here.dy-ly*6});
        for (const s of [1,-1]) {
          const a=s*Math.PI/2, along=Math.abs(lx)?[0,s]:[s,0], open=p.steps.some(q=>q.kind==="slide" && free2(places[q.to],free) && Math.abs(dir(p,places[q.to])[0]-along[0])+Math.abs(dir(p,places[q.to])[1]-along[1])<.01);
          const swing=p.steps.find(q=>q.kind==="swing" && Math.sign(q.angle)===s);
          if (!swing || !free2(places[swing.to],free)) add("turn "+(s>0?"left":"right"),{...here,rotate:here.rotate+a});
          if (!open) add("push "+(s>0?"on":"back"),{...here,dx:here.dx+along[0]*W,dy:here.dy+along[1]*W});
          else { const part={...here,dx:here.dx+along[0]*W*.45,dy:here.dy+along[1]*W*.45}; for (const t of [1,-1]) add("turn "+(t>0?"left":"right")+" half way "+(s>0?"on":"back"),part,{...part,rotate:here.rotate+t*Math.PI/2}); }
        }
        for (const c of p.cells) filled[c]=1;
      });
      return out;
    };
    const say=id=>{ const [m,to]=id.split(">").map(Number), b=places[to]; return "Move "+name(m).toLowerCase()+" to "+(b.parked?where(layout,to):"a stop half way over a crossing")+"."; };
    return {start,solution:route,won:s=>won(layout,s),moves,say,
      pose:s=>Object.fromEntries(s.map((i,m)=>[name(m),pose(m,i)])),
      blocked,press:{"*block*|Board":.3,"Plain*|Board":.3,"Ray block|Board":.3,"Ring block|Board":.3,"Hedge*|Board":.3},directions:["+z",[1,0,1],[-1,0,1],[0,1,1],[0,-1,1]],show:{start:Object.fromEntries(start.map((i,m)=>[name(m),pose(m,i)])),win:Object.fromEntries(layout.end.map((i,m)=>[name(m),pose(m,i)]))}};
  }
  // Streets that touch no home. Only these can carry a hedge.
  const spare=[1,4,8,9], homes=[0,3];
  // Starts with their shortest solutions, from a full search outward from the finished bed.
  // Key: streets with a hedge. Each word is eight letters for the places of the petals, four
  // rays then four rings, and two letters a move, from and to. A is place 0.
  const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz", num=c=>A.indexOf(c);
  const words={
    "1,4,8,9":"CMVuKeklutlvKOCBMCkGelVgGVtFVtOjFMgWBKldvltu LVejCKlueguvjtVkLQKWCOQBkCtFWtOjFMBKgWldvltu KMVuCejllpCAMDeLjhudLuDoAGKCVKdTGdTWoMujpuhl CWeuKLjluvjtCALjWDKMeKlSvdtljuModMojSdMWDMAC KVjuCMelKBMGjnVOlpehnoGdCVoCuFduVjFMOWBKhdpl CMduKWjlutlvKOCBMCjFWVdjVlOgjOtWgdFjCMvuBCOK CWjuKMdlutWTlvdlMgTaKOCBaCOFjOtWgdvuFjCMBCOK CMluKVdkKOCBMCkMujltdvVlMgOFjOtWgdvuFjCMBCOK CWduKLjlKBlpWOdVjhudLuCoBGOCVKdTGdTWoMdjhdpl MVelCKjuVXKTuvjtCKMAXDTkKMeKlSklMdSWtjvuDMAC KMelCVkuuvegVSktSjMWCMKDWAgKlSjlMdSWDMACtjvu MWjuCKdlutlvdlWgjcKWCOMBcCtFWtOjFMBKgWjdtjvu KVklCLdukoLFKBVOoVdjlduhjpFuCoVCdMojOWBKhdpl KLdlCVjuLFuvjtdgVjFYCMKDYAgKlSjlMdSWDMtjACvu CWeuKMjlCAuvjtMkWDKMeKlSvftlkuSnfSMdSWnjDMAC CMluKWejMGePlduhjpPuWoKSCKGAdDhMojplSdMWDMAC CWjlKMduCAuvMDjLdtLeDkWDKMeKlSklMdSWtjvuDMAC MVkuCKdlutlvdlVdKWCOMBkCdFtgWtOjBKFMgWldvltu KMjlCVduuvCAMDjLdtljVlKgATDKLCjFTjFMgWldvltu CMeuKWklkoCAMDWSeMoXujltXvSlKgMKjWgdtjvuDMAC CVjuKLdlutKOCBlvdlLgjFVjFCOFjOtWvugdFjWMOWBK MVdlCKjujnVcKWCOMBcCdFlgulnvWtOjBKFMgWldvltu KMVuCekllpMGKBkoehVOoeGoCWoCuFeuWjFMhdOWplBK KLdlCWjuuvjtLFdgWkFaCMKDaAgKlSklMdSWtjDMACvu CWkuKLelkolpLFehFdWcKWCOcBoCuFduWjFMOWhdplBK MWdlCKjulhupjuModaCMKDWAaKhSMhDdACSWoMdjhdpl KWklCMeuCDlhupKAWKkSMoeMouhoMhDdSWACoMdjhdpl KWjlCMeuegKBWOMFjVgjlduhjpFuCoVCdMojOWhdplBK CLWlKdkuCAWTdfuvLDTMkSftlkSlKgMKkWgdtjvuDMAC CLVlKdkuuvVSCAdfLDktSLfSlkSlKgLKkWgdtjDMACvu CWjlKLduKOuvCBjtLjWCdVjFljVlOgjOtWgdvuFjWMOWBK KLVlCdkuVSKBkXujltdvXljfSkLOCWkCtFWjFMvuOWBKfd CWduKLklCDKAWKlpdSkhudLuDoAGKCSKdTGdoMujpuhlTW KLklCVduutlvdlVfKBLOCWkCtLvnluflLfnFWjFMOWfdBK KdkuCLWlLFlpKBdhWekOejhVjhudFuCoVCdMojOWhdBKpl KejlCMVuCDKAuvjtVkeKlSkftovufpMhDdSWACoMdjhdpl MWduCKjlWTMYCMKDTAYKdSjfuolufpMhDdACSWoMdjhdpl CkluKLVdKOCBlpdhLekCuFpnhvelngVtOjBKFMgWjdtjvu KWluCMejjnCDKAWKMSeLlduhnpLuDodDhMplojSdKWAKDC KMVlCekuegVSKBuvktSkMOCWkCWjgFlVjlFdVMtjOWvuBK MWduCKklWTMYCMKDTAYKdSkfuolufpMhDdACSWoMdjhdpl CVdlKLkuuvkoLFCAVTdgotFjTDKMgKlSjlMdSWtjDMACvu KWluCLekKBLFWOkVunluepVhnWudFuCoWCdMojhdplOWBK CVluKLdjjndbCAlduhnpbuLndeVDKMeKhSplMdSWDMnjAC LWduCKjldfLaCMKDWAaKfSjfuolufpMhDdACSWoMdjhdpl LVekCKluLFkoegVTFYlpCMKDTAYKgTMhDdACoMTWdjhdpl CWjlKLeuKOuvjtCBLjWCeFjVljVlOgjOtWvugdFjCMBCOK CVluKMdjjndblduhnpbuMoVGKSCKGAdDhMplojSdMWDMAC KMjuCWelWTMGKBjnlpehnkTeGOCWkCuFeuWjFMOWhdBKpl CMluKVekCAMDeLlfulVSkvLtfMlkSlKgMKkWgdtjvuDMAC KLeuCWjlutKBWOeWlvjlLgCkWCOFgOkftWfdvuFjCMBCOK CejlKLVuuvVSCAjtLjeDjftLftlkSlKgLKkWgdDMACtjvu KVluCLdjKBuvLFjtVOdjlVvdthjpFuCoVCdMojhdplOWBK KLkuCWelkoLFlpehWSKBFGSdGOCWoCuFduWjFMOWBKhdpl KdkuCLVlLFlpKBdhVdkOdjhVjhueFuCoVCeMojOWBKhdpl CWklKMduWTuvCAMDkMdtMgDkTDKLgKlSklLdSWtjvuDMAC KVdlCLkuKBdfkoLFVOojfVlduhjpFuCoVCdMojhdOWBKpl CKluMWekKBegWOMFkVgZujltZvVlOgjOtWvugdFjWMOWBK CLVlKekuVSuvCAegktLDSWgjWgKMgKlSjlMdSWDMACtjvu CLluKVdjKOCBdfjZujltfvZlVfLCOFjOtWvufdFjCMBCOK CeklKLVuuvCAVSegktLjgDjdtLdtlkSlKgLKkWgdtjDMvuAC WeluCKMjuvjtMkCMKDWAeKlSvftpkufoMhDdACSWoMdjhdpl LWjuCKelLPlpCGegKCWBPOGFjWghudFuCoWCdMojhdplOWBK CWklKMeuWTCAuvMDeMkfMtfeDkTDKMeKlSklMdSWtjDMACvu CekuKLVlkoLFlpCAehFdoDuLdthjpvVlKgLKjWgdDMtjvuAC KdkuCMVllpdhVSKBMFSdkOdnhWnhudFuCoWCdMojhdOWplBK LekuCKVlegCAlpVSLDgMShKeAWDOMBkCuFeuWjFMOWhdBKpl CekuKLWlkoKBWOlpeWLhWMOeBWCOMBoCuFeuWjFMOWhdBKpl KdkuCMWlkoKBWOMWlpdFWhFGOdGOCWoCuFduWjFMhdOWBKpl LWkuCKeleglpLPkoCGKCWBPOghGdCVoCuFduVjFMhdOWplBK CdkuKMVlCAkolpVSdhMdoDuLduLohMShKeMKoWejDMAChdpl KekuCLVlLFkolpKBVOeWFhWGOeGOCVoCuFeuVjFMOWBKhdpl CeluKMVjCAuvMDjtVkKMeKlSvhtpkuhoMhDdACSWoMujpuhl KkluCLWdlpdhLeKBWOCWkCuFpthveltgWtOjFMBKgWldvltu KLluCVejeguvKBjtVjLOgLlVvdthjpLuCoVCdMojhdplOWBK VeklCKLuuvKBLFkoVOoWFtCkBMODWAeKlSklMdSWtjDMACvu KLjlCVduCAuvVSdfLDjMftljSlKeATDKMCeGTgjWgdtjvuGM CejlKMWuuvMGCAjtWSGkeDkdtLdtlkSlKgLKkWgdtjvuDMAC CLluKVejegVSLGgPlduhjpPuSoKSCKGAdDhMojplSdKWAKDC CdjlKLVuuvjtVSdkCALgkDgftMftljSlKgMKjWgdtjDMvuAC CVjlKLdudfuvCAjtVjLTjDTVtLftljVlKgLKjWgdDMACtjvu WeklCKMuuvegKBWOMFkWFtCkBMODWAgKlSklMdSWtjvuDMAC KLklCWeuuvKBWOLFkWetFgCkWCgGkVljVlOgjWgdGMBKtjvu MjluCKVdCAMDjLujltdvVlKgAODBLCOFjOtWvugdFjCMBCOK KMjlCWeuuvKBjtWOMWCkWCeFkVljVlOgjOtWgdvuFjWMOWBK KLjlCWduKButlvdlWgjkLOCWkCtFvnluglWfnWFjfdCMBCOK KjluCMVdCAMDjLujltdvVlLTDgAFKCTBjOtWgdvuFjWMOWBK MkluCKWdlpdhWeKWCOMBkCuFpthveltgWtOjFMgWBKjdtjvu LVelCKkuegVSuvktSkKTCKLAkDTjKLgKlVjlLdVWtjvuDMAC KeklCLVuuvVSKBegktSjgOlVvpjhtdLuCoVCdMojhdplOWBK WdkuCKMlkoCDlpKAWKdSMhDdACKBSOCVoCuLduVjLMhdOWBKpl CjluKLWdlpWTCAdhjoLdoDTVuLpjhtdvVlKgLKjWgdtjDMACvu LVdlCKkuLFKBuvkoVOdgotFWCkBMODWAgKlSklMdSWDMACtjvu LWluCKdkutlvdlLaCMKDWAaKkftSvolufpMhDdSWACoMdjhdpl CVluKLekLFkoCAlpehFdVDoSuLpjhtdvSlKgLKjWgdtjDMACvu CkluKMVeCAVSMGlpkoehGdoDuLpjhtdvSlKgLKjWgdtjvuDMAC MdjlCKWuKOuvCBMCjFdgWtOjBTCKFAgDTMlSjlMdSWtjDMACvu WdklCKMudfKBuvWOMFkWfeFtCkBMODWAeKlSklMdSWDMACtjvu MVluCKejlhupjuVkKWCOMBkCenhFpgulnvWtOjBKFMgWldvltu LVjuCKelegVSCAlpLDjoghSMKeAWDOMBoCuFeuWjFMhdOWBKpl CkluKLWeCALFlpkoWSehFdoDuLpjhtdvSlKgLKjWgdDMACtjvu KjluCMWdKBlpWOdhjkMeCWkCuFpnhvelngWtOjFMBKgWjdtjvu KkluCMWeKBWOMWkGunluepWhnkOeGOCWkCuFeuWjFMOWBKhdpl VdjlCKLulhupjuLnCGKCVBdOGFhWnhudFuCoWCdMojOWBKhdpl CeluKLVjuvVSCAjtLjeDlZvftljvZMStfjKgMKjWgdtjvuDMAC LWjlCKeuKBWOLFegjWuvgtFeCkBMODWAeKlSklMdSWtjvuDMAC CdjuKMWllpdhjdCAMoWSdDoLudLudohMShKeMKoWejDMAChdpl MdjuCKWlCAMDWMlpdSjoMhSMKeAWDOMBoCuFeuWjFMhdOWBKpl LVduCKjllpdhLejnCGKCVBeOGFhVnhueFuCoVCeMojhdplOWBK CdluKMVjCAlhVSupjuModDhMpluvotljSlKgMKjWgdtjvuDMAC WekuCKLllpkoKBWOeWLhCGBCOBWOGeCWoCuFeuWjFMOWhdBKpl KLduCVkllpCDKAdhVSLMSdMKkSdLudLuDodDhMojplSdKWAKDC LejuCKVllpegCAVSjoLDgMShKeAWDOMBoCuFeuWjFMhdplOWBK MWluCKdjjndblduhnpbuModeCMKDWAeKhSMhDdACSWoMujpuhl LdjlCKVuuvjtdjVfKTCKLAjDTStMftljSlKgMKjWgdtjDMvuAC WekuCKMlCDKAlpWKeTkoMhDeAXKBTOXVoCuFeuVjFMhdOWplBK KLklCVeuKBLFuvkoVOoWetFgCkWDOLBAgKlSklLdSWtjvuDMAC LWluCKdjuvjtdjLaCMKDWAaKlSvdtpjudoMhDdACSWoMdjhdpl KLluCVekKBVSeguvktSjLOgLlVvdthjpLuCoVCdMojhdplOWBK CdjlKMWuuvKOCBMCjFdgWtFWCkWDOMBAgKlSklMdSWtjvuDMAC VejuCKMluvMGjtVTGkCMKDTAeKkftSvolufpMhDdACSWoMujpuhl LejuCKWlCAegWTjolpLDTSgMShKeAWDOMBoCuFeuWjFMOWBKhdpl LVjlCKeuKBjnLFVOeWuvngWtFWCkBMODWAgKlSklMdSWDMACtjvu VeluCKMjMGuvjtVTGkCMKDTAeKlSvftpkufoMhDdSWoMACdjhdpl VkluCKLdlpdhLekoVQKWCOQBoCuFpthveltgWtOjFMgWBKldvltu VdjuCKMlCAlpdhjdVoMSdDhMShKeAWDOMBoCuFeuWjFMOWBKhdpl KdluCLVkLFdfuvKBVSktfgSjgOlVvdthjpFuCoVCdMojOWBKhdpl LkluCKVdVSCAdfLDkMukltfpShKeAWDOMBkCtFeuWjFMhdplOWBK KkluCLVekoLFKBlpVOehFdCWoCuFpthvdltgWtOjBKFMgWjdtjvu LVluCKejLFePlduhjpPuVodWFaCMKDWAaKhSMhDdACSWoMdjhdpl KkluCLWekoKBWOLFlpehFdCWoCuFpPhvdlPgWtOjBKFMgWjdtjvu WeluCKMkWTuvegktMjCFKCTBgOlVvdthjpFuCoVCdMojOWhdplBK LdjlCKWuKBuvjtdjLgWFjOtWFtCkBMODWAgKlSklMdSWDMtjACvu VdklCKMuMGkoKBVOdgGFoWuvFtCkBMODWAgKlSklMdSWtjvuDMAC MeluCKVkVSCAMDeLkXujltXvSlKgAODBLCOFjOtWvugdFjWMOWBK VdkuCKLllpLFkoKBdhVOoWudFuCoBQOAWKQSdDhMplojSdMWDMAC LjluCKVdVSdfCALDjLujltfvSlKgATDBLCTFjOtWgdFjWMOWvuBK CjluKLVeVSLFCAegjolpghFdoDuLpjhtdvSlKgLKjWgdDMACtjvu CVluKMekegVSkjCAMFgPlduhjpPuFndDSeKMeKhSplMdSWDMnjAC LeklCKVuCAuvegVSktLDgLljSlKgAODBLCOFjOtWvugdFjCMBCOK KdluCMWkWTdfKBMFuvktfgTjgOlVvdthjpFuCoVCdMojhdOWplBK MVluCKekkoVcKWCOMBcCefWFoVujltfvVlOgjOtWvugdFjWMOWBK VdluCKLjKBLFjnVOdVleuhnpFuCoBGOAVKGSeDhMojSdKWplAKDC WkluCKLeKBLFWOkVenleuhnpFuCoBGOAVKGSeDhMojplSdMWDMAC WdluCKLkKBdfWOknfVlduhnpLuCoBGOAVKGSdDhMplojSdMWDMAC VeluCKLjLFjnKBVOeWlgulnvFtCkBMODWAgKlSklMdSWDMACtjvu LekuCKWllpkoLFegCAWSFDgMShKeAWDOMBoCuFeuWjFMhdOWBKpl KLluCWekegWTLFuvktKBTjFOgLlVvdthjpLuCoVCdMojOWBKhdpl MVluCKdkkodfVcKWCOMBcCWFoZujltfvZlOgjOtWvugdFjCMBCOK LkluCKWdlpdhWTLGTeKWCOGBkCuFpnhvelngWtOjFMBKgWldvltu VkluCKLeLFlpkoehFdVMKWCOMBoCuFpjhvdljgWtOjBKFMgWjdtjvu MdluCKVkVSkoCAMDdMoXujltXvSlKgAaDBMCaFjOtWvugdFjWMOWBK VekuCKMllpMGKBkoehVOGFoVueFuCoBDOAVKDSeDhMojplSdMWDMAC WdluCKMkKBdfWOknMLfVlduhnpLuCoBGOAVKGSdDhMplojSdMWDMAC WkluCKMeegKBWOMFkWgPlduhPpFuCoBcOAWKcSdDhMplojSdKWAKDC LdluCKWjLFuvjtdgWjFWCMKDWAgKlSvhtpjuhoMhDdSWoMdjhdACpl WjluCKMeKBegWOMFjWgjlduhjpFuCoBDOAWKDSdDhMplojSdKWAKDC WjluCKLeegLFKBWOjWgblduhbpFuCoBMOAWKMSdDhMojplSdMWDMAC MjluCKWeKOCBMCjFenlgulnvWtOjBOCAFDOMgKlSjlMdSWtjDMACvu WjluCKMdlpWTdhjoMdTMKWCOMBoCuFpnhvdlngWtOjFMgWldBKvltu VjluCKMdlpdhVSjoMeSQKWCOQBoCuFpthveltgWtOjFMgWBKjdtjvu LeluCKVkCAVSegLDgMkdujltdvSlKgAODBMCOFjOtWgdvuFjWMOWBK VkluCKMdkolpdhVSMeSGKVCOGBoCuFpthveltgVtOjBKFMgWldvltu CdluKLVkkcVSunludpCAchnoLdoDuLpjhtdvSlKgLKjWgdtjDMvuAC VdluCKMjlhupjuMoVGKSCKGAdDhLpfulovStfkKgLKkWgdDMtjACvu MeluCKWkkoCAMDWSeLoZujltZvSlKgATDBLCTFjOtWgdvuFjWMOWBK MdluCKWjWTlhupjudoTeKWCOMBoCenhFpgulnvWtOjFMBKgWjdtjvu LeklCKWuuvegLPCGKCWBPOGFkWFtCkBMODWAgKlSklMdSWDMACtjvu MdluCKWkCAkoMDWSdLofujltfvSlKgATDBLCTFjOtWvugdFjCMBCOK VjluCKLdVSlpdhjoLdSQKWCOQBoCuFpbhvdlbgWtOjFMgWBKjdtjvu LjluCKWdWTlpdhjoLMTeKWCOMBoCuFpthveltgWtOjBKFMgWldvltu LdluCKVjLFuvjtdgVjFaCMKDaAgKlSvhtpjuhoMhDdSWACoMujpuhl LeluCKWjegLFuvjtWjFYCMKDYAgKlSvdtpjudoMhDdSWoMujpuhlAC KjluCLVeLFlpKBjnehFdnFujpthvdlVfjkFOCWkCtFvuWjFMOWfdBK LkluCKWekoWTLFlpehFMTeKWCOMBoCuFpnhvelngWtOjFMgWBKldvltu VeluCKMkVSMGeguvktSWGkCMKDWAgKlSvftpkufoMhDdACSWoMdjhdpl VjluCKLeuvjtLFKBVOejlVvdthjpFuCoBGOAVKGSdDhMojSdKWplAKDC dkluCKLVkoCAlpdhLdoDuLpjhtdvVlKgATDBLCTFjOtWvugdFjWMOWBK ejluCKLVuvegKBjtVjgOlVvdthjpLuCoBDOAVKDSdDhMplojSdMWDMAC ekluCKLWuvLFKBWOkWFtCkBMODWAeKlSvhtpkuhoMhDdSWACoMdjhdpl VeluCKLkVSKBLFegknSOgVlduhnpFuCoBDOAVKDSdDhMojplSdMWDMAC LjluCKVejnCALFefVSFDnLukltfvSlKgAODBLCOFkOtWvugdFjCMBCOK ekluCKMVlpVSCAMDeMShKeAWDOMBkCuFpnhvelngWtOjFMgWBKjdtjvu LdluCKVkVSCAkodfLDfModujltdvSlKgAWDBMCWFjOtWgdFjvuWMOWBK VdluCKLkKBVSdfknLFSOfVleuhnpFuCoBDOAVKDSeDhMojSdMWplDMAC LjluCKWejnLFWSefCAFDnLujltfvSlKgATDBLCTFjOtWvugdFjCMBCOK VkluCKMeVSlpkoMGehGdScKWCOcBoCuFpnhvdlngWtOjFMBKgWldvltu LkluCKVekoLFlpVSehFGSeKVCOGBoCuFpthveltgVtOjFMBKgWjdtjvu VdluCKMkMGkodguvVTotGkCMKDTAgKlSvftpkufoMhDdACSWoMdjhdpl LVluCKekKBkoLFVOoWenlgulnvWtFWCkBMODWAgKlSklMdSWDMtjACvu LeluCKWkWTuvLFegktTkFaCMKDaAgKlSvhtpkuhoMhDdSWACoMujpuhl CKMVdkludfVSMGknSWfdnjGM CKMkVdluKOCBMCkMdjVdOWBK CKLWejluWTjnegLGTWgdnjGM CKMWeklukoMGWTefGMojfdTW CKLVekluVSegLGknSWgdnjGM CKLVdklukoLFVTdfFMojTWfd CKMeVjlueguvjtVjgWldvltu CKLVdjludfVSLGjnfdSWGMnj CKWkLdluLFKBWOkWFjWMOWBK CKWeLjlulhupjuLjWMeWhdpl CKMVekluegMGVSknSWgdGMnj CKLVejluLFjnVTefFMnjTWfd CKLWekluLFWTkoefFMojfdTW CKWeLkluCDKAWKeTkdLjDMTWAC CKVeLjlulhupjuLnVMnjeWhdpl CKMeWjluCAMDegWLgWjdLjDMAC CKMkWdluMGlpdhWekWejhdGMpl CKMdVjluuvVSjtdkSdMWkMtjvu CKWdLjlujnKBWOdVLdVMOWnjBK CKWkLeluLFlpkoehFdoMdjhdpl CKWeMjluuvWTjtMkeMkdtjTWvu CKWkMdluKBkoWOMVoMdjVdOWBK CKMkVeluKOCBMCkGejVdGMOWBK CKMjVdluCAdfMDjLVjLWfdDMAC CKMeVkluuvegVSktSjgWldvltu CKVkLdluLFkoKBVOoWFjCMBCOK CKLkVdluutlvdlVfLWkMtjvufd CKLeVjluegCAVSLDgMSdKWAKDC CKWjLdluLFlpdhjeFjWMeWhdpl CKMuVdklVSkXujltdvXljkSdMWkMtjvu CKVjMelulpMGegVSjoghGdSWoMujpuhl CKWlLejuLFePlduhjpPudeFjWMeWhdpl CMVkKdlukoVcKWCOMBcCWVoMdjVdOWBK KMWkCdlukoMQCGKCWBQOGVoMdjVdOWBK CKVdMkludfVSknKBMFSOfVFdVMnjOWBK CKMlVdjudZVSlfuljvZtfkSdMWkMtjvu CMWeKjluWYegKTCKMAYDTLgWjdLjDMAC CKWuLdjljbLFunludpbhneFjWMeWhdpl CKLjWeluLFCAjnefWSFDnMSjKWAKfdDC KLWeCjluegLaCMKDWAaKMLgWjdLjDMAC CKLdWkluuvLFdfWTktfgTjFMgWjdtjvu KMWeCjluegMQCGKCWBQOGLgWjdLjCMBCOK CKVuMdklVSkcunludpchnoMdSWoMujpuhl CKMlVejuVSMGeYlfuljvYtfkSdkWtjGMvu CKLlWejuLFealfuljvatfgWjFMgWldvltu CKVlLejuLFePlduhjpPuVTFndMnjhdTWpl CMWdKklukoWYKTCKMAYDTSdMojSdKWAKDC CMVeKkluVXKTCKMAkoXDTSeMojSdKWAKDC CMWkKdluCAMDWMlpdhKeMKkWejDMAChdpl CMWeKkluegWaKTCKMAaDknTLgWndLjDMAC CKVuLdjlLFjPunludpPhVTneFjeMTWhdpl CMVeKjlujnVcKWCOMBcCeFWfFMOWnjBKfd CKMuWdklMGWTkXujltdvXlTgjWgdGMtjvu CKVuMdjljbVSunludpbhnoMdSWoMujpuhl CKLuVdjldfjZujltfvZlVfLGjWfdGMtjvu CKWuLdklWTkcunluLFdpchneFjTMeWhdpl CKLlVdjuLFdZlfuljvZtfgVjFMgWjdtjvu KMWdCjlujnWTMYCMKDTAYKdSMdSWDMnjAC CKLlWdjuLFdZlfuljvZtfgWjFMgWldvltu KMWjCeluegMQCGKCWBQOGFjWgdFjWMOWBK CMWjKeluMGWQKWCOGBQCjFefWjFMfdOWBK CMVkKelukoVcKWCOMBcCoGefWjGMfdOWBK CKWuMdjljbWTunludpbhMenFejFMTWhdpl CMWdKjluWYjnKTCKMAYDTMdSMdSWDMACnj CMVjKdludfjnVcKWCOMBcCnFWjFMfdOWBK CKWlLdjujnLFdPlduhnpPudeFjWMeWhdpl CKVlMdjujndblduhnpbuMoVTdMojhdplTW CMWjKdluMGWQdfKWCOGBQCjFWjFMfdOWBK KLWeCkluegLaCMKDWAaKkjMLgWjdLjDMAC KLWjCdluLPCGdfKCWBPOjoGVoMfjVdOWBK KLWkCdlukoLbCGKCdfWBbOGVoMVjOWBKfd KWdjCLlulpCDKAWKdSjoLhDdSWACoMdjhdpl CKdkMVluVSlpdhCAMekDenhMplSdMWnjDMAC KMVdCjluMGjnVTGYCMKDTAYKdSMdSWDMACnj CKMlVdkuCAlhupMDkMduVnhSplMdSWDMACnj KWdjCMluCDlpKAWKdSjoMhDdACSWoMujpuhl CKdlLVjuCAlhupjuLnVSdDhMSdKWnjplAKDC CKelMWjuCAlhupjuMoWSeDhMojplSdMWDMAC CKelLWjuCAlhupjuLnWSeDhMnjSdMWplDMAC CKekMWluCAMDlpWMkoeTMhDdoMACdjhdTWpl CKdkLWluKBkoWOdVlpLhVGOdBKGWoMujpuhl CMejKWluKOegCBuvMCjFWtOjBKFMgWldvltu CKjuMWdlutlvdlWgMFKBjOtWvugdFjCMBCOK CKelMVjuCDKAuvjtVkeKlSklMdSWtjDMvuAC CLWeKjluuvCAjtLjWDKMeKjSMdSWDMtjACvu KMVeCjluuvCDKAjtVkMKkTDkACeMkdTWtjvu CLWdKjluuvjtdjWgKTCKLCjFTjFMgWjdtjvu CKejMVluVSCAuvjtMkeDkftMvuSjfdKWAKDC CKjuLVdlLFKButlvdlVfjOtWFjfdvuCMBCOK CKkuMWdlKButlvdlWgMFkOtWvugdFjCMBCOK CKekLWluKBeguvWOLWkGWtOjGMBKgWldvltu CLWkKdluKOlpdhCBLeWCeGOeBKkWejhdGMpl CKWlLdkuuvdfKBWOktfjlVjlLdVMOWBKtjvu KWejCMluCDKAWKlpeTjoMhDdTWoMACdjhdpl KWdkCMlukoCDKAWKlpdSMhDdACSWoMdjhdpl CKdkMWluCAMDkoWMdSlpMhDdSWoMACdjhdpl CMdjKWluKOuvCBMCjFdgWtOjFMBKgWldvltu CKjuMVdlutlvdlVfMFKBjOtWvuFjfdCMBCOK CKejLWluuvegKBWOjVLtVFOjBKFMgWjdtjvu CKWuLejllpKBWOeWjhLeuFeuWjFMhdplOWBK CKkuLVdlutlvKBdlVfLFkOtWvufdFjCMBCOK",
    "1,4,8":"CMVeijluCDimVAeKmdMWDMAC KLWidkludfKCWKkjLMKWiKfd KLikVdluVSdfLCkMfjSdKWiK CKMVdijljvdtVkidMWkMtjvu CKMWeiluCAMDejWMidKWAKDC CKWiLejuuljuLnednjCMKCiK CKWeLkluKBWieTkdLjTMBWiK CVdiLkluiBVmdTkdLjTMBWmK CKdiMWjljuMoWSdMojSdKWiK CLWeijluCDWAeKLMidKWAKDC CWdiLkluWBdSknLdSMnjBWiK CKLiWejlLFjuWSejFMSdKWiK KMVkdiluMAkDVMdjidKWAKDC CMVeKjluCAVmMDeMKdAWmKDC CWikMdluWBMWkMimdjWdBWmK CKWeLjluegKBWmLOgMOdmWBK CKMeWjluCDKAWieKidKWAKDC CKVkMdluKmVBMVkMdjVdBWmK CKWiMdjlWTdfjuMjfdTMKWiK CKikLWdudlLgkGWniWgdnjGM CLWiekluegWKknLGiWgdnjGM KVeiMjluimKCVBMUeMUdBWmK CKViMdjuVSjndlMdSMKWiKnj CKMeVijljvegVtijgWldvltu CWikMeluWKMTkGenTdiWGMnj CWeiMkluegWBkSMjgMSdiWBK CKVkLeluVikVLnedVMnjKWiK CKijMWluWgMFjWgdFjCMKCiK CKMWdijljvdtWgijgWldvltu CKeiLVjuVSuljuLjeMSdKWiK CKVjLdludfKBVmjULjfdUMBWmK CKMeWiluCAegMDWjgMidMWDMAC CLeiVkluCKVSegLCkjgMSdKWiK CKMiVeklKBVSimegkuSjgdBWmK CKMiWdklimWTluKBdlkjTdmWBK CWijLeluWKLFegjTgdFjTMKWiK CKWdMkluKBkoWmMSdMojSdBWmK CKdiLWklWTdfkuLnfGTdiWGMnj CKMkWeluKUCKMCkGenWdUWGMnj CKMeVijuulegjvVtijgWjdtjvu CMViKjluimuvjtVkKdkWtjmKvu CWeiKkluCAimWDeMkjKdAWDCmK CKVdLiluuvLtVMdkidMWkMtjvu CKLWdijljvdtLgWMijgWldvltu CKeiMWklWTegkuMngGTdiWGMnj CKMjVdluCAMDjLdjVfLWfdDMAC CKLiVejuulegjuVnLGgdiWGMnj CKdkViluVSCAkDdMSjidMWDMAC CMViKdluimCAMDVMdjKdmWAKDC CVdiMkluiKVmkSModMojSdKWmK MWikCeluCOMBimkCejWMOdmWBK CMWdikluCDWAimdKkjmdMWDMAC CKikLWdlludlLekGenWdiWGMnj CMikKVduimdpVhKdkWdjmKhdpl CKdkWiluCAkDWodMojidKWAKDC KLikVeluegVSLCkFgjFMSdKWiK CKWiMejujnMGelWTGdTGiWGMnj CKWdMiluMoCAWDdMojidMWDMAC KLijVeluegVSLCjFgjFMSdKWiK CKLkWiluLgCAkDWjgMidMWDMAC CMVdKijuuljudfCAMDVMijfmKdmWAKDC CKMlVekuVmeTKBuvktlkTlmdkWBKtjvu CKjlVeiujFVoeSCAFDlMolSjidKWAKDC CLiuKVdldfimCAVSLDuMfuSjKdmWAKDC VikuCMeliBVmMOCWkCuFeuWjFMOdmWBK CKLlWijuLeuvjtWSeMlkSlidMWkMtjvu MWelKikuMAWDeMlfulkuijfmKdmWAKDC KiklCVeuimVUCWkCenlFWlFMnjUdKWmK KLekCWluKmegWUCKLAgDkMUjKdmWAKDC CWikKMduimCAWTdlMgkDTMKjgdAWDCmK KikuMWelKBimWUMWkCuFeuWjFMUdBWmK KLVdCiluCDKALnVKDSdDnMSjidKWAKDC CLilKdkuuvkSimdtLMlkSlKdkWtjmKvu MekuKWilMAkDefWSuMSuijfmKdmWAKDC KLeiCWjljvLtWSCkeCkftMvufjSdKWiK CekuKVilCAVSeDkfuMSuijfmKdmWAKDC KeilCMkuCDKAeKknlSMlDdSWAMKCnjiK CMiuKdjldfimCAjSMDuMSuKjAWfdDCmK MWilKekukoimMAWDeUlMUlojKdmWAKDC CMilKekukoCAimMDeUlMUlojKdAWmKDC CKejLVilegimVUjVLvVMUtmjgWjdtjvu CMkuWeilCKMAkDWSefuLSuijLWfdDMAC CKdlMVkuCAkoViMSdDlMojSlidKWAKDC KijuCLdlimdfjUuVLuCoVMKCojUWfdmK CKelMVjuViCAjnMSeDlMnlSjidKWAKDC KLdiCVklimdfVUkuLWCoWCfMojUdKWmK CKklMViuVSCAkfMofDlMSlojidKWAKDC CKVlMdijjuMoCAVDdSlMSlojidKWAKDC CKLlVeikVSegLGkvgtlkSlidkWtjvuGM LdijKWludfimWTLAjDTofMojKdAWDCmK KdijCLWlKBdfimWOjVLuCoVCfMojOdmWBK CVjlKeiuCAjnVDeSlMSlnfijfmKdmWAKDC CejlKMiuCAjnMSeDlMSlifnmKjAWfdDCmK CMdlKVkuKiVSkoCKMAdDlMojSlidKWAKDC KiklCMeuKBimMUCWkCenlFnlWjFMUdmWBK CKMuWejlKmCBWUegjVMCuFVugjFMUdmWBK MWilCejujnCKimMAWDeSlMnlSjKdAWmKDC WijuKMdlKDiAWmdfjKuSMuDjAMfdKCSWmK KMkuCWilWgiVKmCUMBkCuLVuUjLMgdmWBK KWjuCMilCDKAWKifjmuSMuDjfdAMKCSWmK CKklMWduCAMDWMkmdnlSMlDdACSMKWmKnj CLWkKeiukoCALFelWfFDoMijfmKdmWAKDC CLVleijuimVBeTuvLMjtlkTlmdkWtjvuBK MWijCKdlludlimKUCKMAWDjMUjKdAWDCmK WdilCLjuiBWmdOlVjlLgCoVCOMojgdmWBK CLVueikliKVmCAkSegLDuMSuKjgdmWAKDC LWilCdjuimWKdUlVjlLgCoVCojgMUdKWmK KWdlCLkuKmCDWAdKlUklLnDdACUGmWGMnj CMelKWjuKBuvjtWkemlUklUkBdkWmKtjvu CWelKMjuMGuvjtWmGSeMlkSlKdkWmKtjvu KLiuCdjlKBdfLOjLuVLuCoVMojOWBCfdiK CWduKLjlCDKmWAdKjUufLufMUjmdKWAKDC CKdjMWiljuCAMoWSdDofuMfuSjidMWDMAC CLklKViukoCAVSLDlMSlifomKjfdmWAKDC KLiuCWjljfKBWOLkCWkCuFWuOjFMfdBWiK VeilCKkukoimKUCKVAeDlMojUlKdmWAKDC CLkuKWdldfKmWUCKLAkDuMfuUjmdMWDMAC KeilMWkuKDkoiAWmeKlSMlSMojmdKWAKDC CdilMWkuimCAWKkoMSdDlMojSlKdAWDCmK KLdlWijudfLFjnWSFAfDlMnlSjidKWAKDC CLilKVekimCAVUegkuLDgolMojUlKdmWAKDC VdjuCKLldfVmjUuVLuCoVAfDUMojKdmWAKDC VijuCKLljfimVUuVLuCoVAUDfMojKdmWAKDC KejuCMWlCDKAWieKifjmuSMuDjfdAMKCSWmK MdilCKWjjuimKUCKMAWodDlMUlojKdmWAKDC CkluKWdiCAkDdnWSlMufnlSuijfmKdmWAKDC CLWkKeilLFlukoelFfCAWDoMijfmKdmWAKDC KVjlLdiuKAimVKdSjfLofDlMSlojmdMWDMAC KMVuCdijuhjpduVdioMiCSdChMplojSdKWiK MeluKWijjnMAWSeDlMnlufSuijfmKdAWmKDC KejuMVilVSuvjtMkeAkftDvLSuijLWfdDMAC CViuKMejMGuhjpeuVeKoeBGShMojSdBWiKpl KMilCVdkKBltdvVlkfMOCFtWFjvuBMOCiKfd KWejCMilegCDKAWKjSMuSTDjTDgMidKWAKDC MejlCViuCKMAjnVSeDlMSlifnmfjKdAWDCmK CeklLViuimCKVUkVLnVAeDlMnlUjmdKWAKDC KMekCWilegimKUCKMAkDWuUMKjgKmdMWDMAC CLluKVijjnVSCALDlMufnlSuijfmKdmWAKDC KeilCVkulheLVSupkuLdCodChMplojSdKWiK KMkuCVdiutdvVlMgCTkAtDvuTjgMidKWAKDC VikuCKMlimVUMgCWkAuFWuFDUMKjgdmWAKDC LVjlCKeuVmegKSCKLAjDgnlMnlSjKdmWAKDC KMeuCVilegCAMDuLVuijKmATDBLCgMTdmWBK LWiuCKelimLjKUegCKWAjDuMUuKjgdAWDCmK CKeuMWikWTulegkvMtTSgMlkSlidMWkMtjvu KWeuCLilLnCGKAWKGSeDnfuLSuijLWDMACfd KijlMWduimKAWKdUjfMofDlMolUjKdmWAKDC KVduCMilCDMoKAVKDSdDofuMfuSjidMWDMAC KdkuCVilimVUCWkAdFugWuUjFDgMmdMWDMAC CKluMVdjVmdUlfuljvMtfMlkUlmdMWkMtjvu KeilCMWjlhMGjpWoeSouhoGhCdSCiWoMdjhdpl KVluCLiklhupVdkSLuCodAhDpMolSjidKWAKDC MkluCKWeKmCOMBkCuFevWtlkFMOlmdkWBKtjvu CijlKLWeKBegWOjVLvimgtVMlkOlBdkWtjmKvu KVluCLekLFVmkUenlWufnlFuCoWCfMojUdKWmK LeluKVikkoVSegLAgDlMufolSuijfmKdmWAKDC KLluCWijlhLeupjuCoWSeAhDpMojSlidMWDMAC CLiuKVekLFegimVUulkvgtFMlkUlKdkWtjvumK KiluLVejLFePlduhVSjpPuFndChMplSdKWiKnj CejlLWiuWKjnegLSCAgDlMSlifnmfjKdmWAKDC CejuKLWljnCAKmWKegLSnDuMSuKjgKmdKWAKDC MiluKVejMAeFimVUlVudjlFuVDdMUjKdAWDCmK CjluKWeijFWSenCAFDlMufnlSuijfmKdmWAKDC MkluCVeiVSCKMAkDeolMolufSuijfmKdAWDCmK KeiuCMWjMGuhjpWoeTouhoGhCdTCiWoMdjhdpl KkluCLViutlvVlifkmtUvVLuCoVMojKCUWmKfd CLejKWiuWTCAegjnLDTSgMSlnfijfmKdAWmKDC KkluCMVeKmCUMBkCuFevVtlkFMUlBdkWmKtjvu LWjlCdiuimWKdULWjdCoWAdDlMUlojmdMWDMAC KMiuCWekKBWOkVMoelVfCWoCuFWuOjFMBWiKfd ikluCKVeimKUCBkCuFevVtlkUlFMBdkWtjmKvu ijluCKVdutimVSlvdlCgjAtDvMSuKjgdAWmKDC KVluCMdilhupduVdMSCodAhDpMojSlidMWDMAC CdkuKLWlCAkodfKmWKLUoDuMUuKjfKmdKWAKDC KLVlCdikltVSdvklLkCgkCtGgtSkidGWkMtjvu KLjlCeiulpeTjhLeToCSeAhDpMSlojidMWDMAC VeklCKiuCMimKDVAkKMSDoeDlMolSjmdMWDMAC KVjuCMdidlCDKAiKVmKfjKuUMuDjAMfdKCUWmK MWkuCKeiimKUCKMAkDelugWMUuKjgKmdKWAKDC KkluMVdiimVUMWkAuFlnduWlFDnMUjmdKWAKDC LVluKeijegVSLAjoSDgSlMolufSuijfmKdAWDCmK KeluLViklhimupVUkVLuVoeAhDpMojUlmdMWDMAC LkluCVeiVSCKegLAkDgolMufolSuijfmKdmWAKDC WiluCKMkWgimMFkUuWFuCoWAgDlMolUjKdAWmKDC LiluCKdjdfimjUCALDuMUvftlkKlAdDCkWmKtjvu WiklCKLelhCDKAWKkSLpeuhoDhAdSCiWoMdjhdpl LeklCKVuKmVUkVLnCKVAeDlMUlmfnmKjAWmKfdDC CeluKMWjMGCAjnWiGSeDlMnlufSuijfmKdAWmKDC WdiuCKMkulCDKAWKdSkuloMpDhAdSCiWoMdjhdpl VdluKMijKAlhupjuMoVKASdAhDpMSlojidMWDMAC KkluCMeiimkoMUCWoAuFlneuWlFDnMUjmdMWDMAC WeluCKMkKmCUMKWAkoeDlMolufUumjfmKdAWDCmK LikuCKWeimLFkoelKUWgCKFAoDuMUuKjgdAWmKDC LiluKVekegimVULAkDuWguDoWDlMojUlKdAWmKDC ijluCMVdimCKVSutlvdlMgjAtDvMSuKjgdmWAKDC MWduCKikkoimKUCKMAWDdMolufUumjfmKdmWAKDC KdluCMikCDKAimdKkSlnMlDfnDuMfuSjmdKWAKDC CkluKMWeKmWUMWCKkCuFevWtFGlkUlmdGWkMtjvu MWduCKijdfuljvCAMDWMitfmlkKlAdkWmKtjDCvu CWduKMikulCAdfWTkvMtfDlkTMilKdkWtjAKDCvu ijluCKVeeLjfimVUuVLuCoVAfDlMUlojKdAWmKDC KeiuCLWkCDuhKAWKimkSLuDoeDhMSlojKdAWDCmK CWekKMiukoMGehCAWeGSeDhMSlofijfmKdAWDCmK KMluCVejMGePlduhjpPuVoGiCSdChMplojSdKWiK ViluKMekKDutiAVmlvelkftKvUMuDjAWKMfdUCmK LVluKeikkoVSegLASDgSlMufolSuijfmKdmWAKDC MWklCKdiCAMDkMimdvWgKtAjgAlKvlmdKWtuAKDC eiluCMVjimCKVUlhupjuMoeAhDpMojUlKdmWAKDC MVjlCKdiCAMDjLdvLfVMitfklmKlAdDCkWtjvumK WeluCKLiimLnKUCKWAeDlMufnlUuKjfKmdMWDMAC"
  };
  const table=Object.fromEntries(Object.entries(words).map(([h,w])=>[h,w.split(" ").map(s=>{
    const start=[...s.slice(0,8)].map(num), steps=[];
    for (let i=8;i<s.length;i+=2) steps.push([num(s[i]),num(s[i+1])]);
    return [steps.length,start,steps];
  })]));
  // The bed looks the same turned half round or flipped over either diagonal.
  const views=[(x,y)=>[x,y],(x,y)=>[y,x],(x,y)=>[6-x,6-y],(x,y)=>[6-y,6-x]];
  const spot=(i,f)=>{ const c=places[i].cells.map(q=>cell(...f(q%N,Math.floor(q/N)))).sort((a,b)=>a-b).join(), [lx,ly]=leans[places[i].lean], [ax,ay]=f(0,0), [bx,by]=f(lx,ly);
    return places.findIndex(p=>p.cells.slice().sort((a,b)=>a-b).join()===c && leans[p.lean][0]===bx-ax && leans[p.lean][1]===by-ay); };
  const street=(h,f)=>{ const c=streets[h].cells.map(q=>cell(...f(q%N,Math.floor(q/N)))).sort((a,b)=>a-b).join(); return streets.findIndex(t=>t.cells.slice().sort((a,b)=>a-b).join()===c); };
  // Petals of one kind are alike, so the two halves of a search may list them in another order.
  const step=(a,b)=>{ for (const k of [0,4]) { const p=a.slice(k,k+4), q=b.slice(k,k+4), from=p.find(x=>!q.includes(x)); if (from!==undefined) return [from,q.find(x=>!p.includes(x))]; } };
  function choose(depth,seed) {
    const rand=random(seed), list=Object.entries(table).flatMap(([h,l])=>l.filter(e=>e[0]===depth).map(e=>({hedges:h==="-"?[]:h.split(",").map(Number),start:e[1],route:e[2]})));
    if (list.length) {
      const q=list[rand(list.length)], f=views[rand(4)], swap=rand(2)===1;
      // Turning the bed half round swaps the two homes, so the two kinds swap as well.
      const at=i=>spot(i,f), flip=f(0,0)[0]===0?false:true; void swap;
      let spots=q.start.map(at), route=q.route.map(([a,b])=>[at(a),at(b)]);
      if (flip) spots=[...spots.slice(4),...spots.slice(0,4)];
      return {hedges:q.hedges.map(h=>street(h,f)).sort((a,b)=>a-b),start:spots,steps:route};
    }
    // Short ones are found here: wander off from the finished bed, then solve exactly.
    for (let tries=0;tries<400;tries++) {
      const hedges=spare.filter(()=>rand(3)===0), layout={homes,hedges}; let spots=homes.flatMap(h=>parkedAt[h]);
      for (let i=0;i<depth+rand(3);i++) { const l=movesFrom(layout,spots).filter(q=>places[q.to].parked && q.to!==spots[q.m]); if (!l.length) break; const q=l[rand(l.length)]; spots=spots.slice(); spots[q.m]=q.to; }
      const line=solve(layout,spots,120000); if (!line || line.length-1!==depth) continue;
      return {hedges,start:spots,steps:line.slice(1).map((n,i)=>step(line[i],n))};
    }
    throw Error("No start at that depth. Try another number of moves.");
  }
  const where=(layout,i)=>places[i].parked?(layout.homes.includes(places[i].block)?["the ray block","","","the ring block"][places[i].block]:"a plain block"):"the crossing";
  engines.roundblock={
    title:"Flower Bed",subtitle:"Make two whole flowers",
    fields:[["depth","Fewest moves",3,24]],
    printFields:[["W","Street width (mm)",16,20,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({depth:[4,8,13,20][level],W:[16,18,20][size],clearance:.35}),
    build(p,level,seed) {
      const {hedges,start,steps}=choose(p.depth,seed), layout={homes,hedges,start,end:start.slice()};
      const ids=[]; for (const [a,b] of steps) { const m=layout.end.indexOf(a); layout.end[m]=b; ids.push(m+">"+b); }
      const list=parts(layout,p), r=rig(layout,p,ids), n=ids.length;
      return {layout,parts:list,rig:r,path:ids,
        walkthrough:PuzzleRig.walkthrough(list,r,{start:"Eight petals lie mixed up in the streets.",end:"Both flowers are whole."}),
        startText:"Mixed petals",winText:"Two whole flowers",
        setupText:"Press in the hedges and slide the petals to the places shown.",
        metric:[n,"moves"],secondary:[hedges.length,hedges.length===1?"hedge":"hedges"],
        difficulty:{metric:"moves",value:n,unit:"moves"},difficultyNote:"One move is one petal, slid as far as you like.",
        rules:"Slide petals along the streets. A petal keeps its flat side on its block and swings round the corners of that block. It changes blocks only by going straight over a crossing. Bring the four ray petals to the ray block and the four ring petals to the ring block.",
        print:"Board, blocks and petals print as they stand. Hedges print upside down. No supports.",
        solution:ids.map((id,i)=>(i+1)+". "+r.say(id)).join("\n"),reusable:true};
    },
    page:{
      note:"A petal can only turn round the block it leans on. Going straight over a crossing is the only way to change blocks.",
      steps:r=>["Push a petal along its street. At a corner it swings round its own block.","To change blocks, push it straight over a crossing.","Petals never lift out and never turn on the spot.","Win when both raised blocks have four matching petals."],
      info:r=>r.metric[0]+" moves · "+r.layout.hedges.length+" hedges",
      kit:()=>"Nothing. Move the hedges and slide the petals to the new start."
    }
  };
  globalThis.Roundblock={places,streets,parkedAt,movesFrom,solve,won,key,fill,reach};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Roundblock;
})();
