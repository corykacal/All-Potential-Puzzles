// Does a real puck behave like the model where two gears meet? Flood the
// puck's centre over (x, y, turn) with the nominal arcs, no model input.
(() => {
  "use strict";
  // A disc of radius R-rim with one round notch of radius h centred on the
  // pitch circle. Is a round peg of radius r at polar (q,a) clear of it?
  // a is measured from the notch centre line.
  function clear(R,rim,h,r,x,y) {
    const E=R-rim, q=Math.hypot(x,y);
    if (q>=E+r) return true;
    // Notch corners, where the rim circle meets the notch circle.
    const cx=(E*E+R*R-h*h)/(2*R), cy=Math.sqrt(E*E-cx*cx);
    if (Math.hypot(x-cx,y-cy)<r || Math.hypot(x-cx,y+cy)<r) return false;
    if (x*cy<Math.abs(y)*cx) return false;       // over the solid rim
    const u=x-R, d=Math.hypot(u,y);
    // Nearest point of the notch arc lies inward of the corners.
    if (d>1e-9 && u/d<(cx-R)/h) return d<=h-r;
    return true;
  }
  const size={flange:5.2,stem:2.9,pocket:6,slot:3.75,rim:.25,wall:6,lip:3.75};
  // Gear A left of gear B, contact at the origin. Pockets of A and B reach
  // it at turn 0 and at turn "late" teeth, plus slack mm of lost motion.
  function flood({tA,tB,late=0,slack=0,M=3,step=.2,span=2,wear=0,z=size}) {
    const A=M*tA/2,B=M*tB/2,p=Math.PI*M, c=Math.cos,s=Math.sin;
    const X=13,Y=24,nx=2*Math.round(X/step)+1,ny=2*Math.round(Y/step)+1;
    const turns=Math.round(2*span*p/step)+1, seen=new Uint8Array(nx*ny*turns);
    const layers=[[z.flange-wear,z.pocket,z.wall],[z.stem-wear,z.slot,z.lip]];
    function free(i,j,k) {
      const x=-X+i*step,y=-Y+j*step,w=(k-(turns-1)/2)*step;
      const a=w/A, b=(w-late*p-slack)/B;
      // Both surfaces move toward +y as w grows.
      const ax=(x+A)*c(a)+y*s(a), ay=-(x+A)*s(a)+y*c(a);
      const bx=(B-x)*c(b)+y*s(b), by=-(B-x)*s(b)+y*c(b);
      return layers.every(([r,h,o])=>clear(A,z.rim,h,r,ax,ay) && clear(B,z.rim,h,r,bx,by) && inside(x,y,r,o));
    }
    // The tray wall fills everything outside both channels.
    function inside(x,y,r,o) {
      const a=Math.hypot(x+A,y),b=Math.hypot(B-x,y);
      if (a<=A+o-r || b<=B+o-r) return true;
      if (a>A+o && b>B+o) return false;
      // Otherwise only the two cusps of the wall can touch the peg.
      const D=A+B,px=(D*D+(A+o)**2-(B+o)**2)/(2*D)-A,py=Math.sqrt((A+o)**2-(px+A)**2);
      if (Math.hypot(x-px,Math.abs(y)-py)<r) return false;
      // Nearest wall point on circle A counts only where B does not cover it.
      const near=(ox,R2,q,ux)=>{ const hx=ox+(x-ox)*R2/q,hy=y*R2/q; return Math.hypot(hx-ux[0],hy)>=ux[1]-1e-9; };
      if (R_(a,A+o,r) && near(-A,A+o,a,[B,B+o])) return false;
      if (R_(b,B+o,r) && near(B,B+o,b,[-A,A+o])) return false;
      return true;
    }
    const R_=(q,R,r)=>q>R-r && q<R+r;
    const id=(i,j,k)=>(k*ny+j)*nx+i;
    // Start in A's pocket well before contact.
    const k0=0, w0=-span*p, out={transfer:false,pass:false,back:false};
    const pocket=(R,w)=>[R*c(w/R)-R,R*s(w/R)];
    const near=(x,y,[u,v])=>Math.hypot(x-u,y-v)<1.2;
    const [u,v]=pocket(A,w0); let begin;
    for (let j=0;j<ny && !begin;j++) for (let i=0;i<nx;i++) if (Math.hypot(-X+i*step-u,-Y+j*step-v)<.3 && free(i,j,k0)) { begin=[i,j,k0]; break; }
    if (!begin) throw Error("No start");
    seen[id(...begin)]=1;
    const queue=[begin]; let deepest=-Infinity, states=0;
    while (queue.length) {
      const [i,j,k]=queue.pop(), w=(k-(turns-1)/2)*step, x=-X+i*step,y=-Y+j*step; states++;
      deepest=Math.max(deepest,w);
      if (k===turns-1 && near(x,y,pocket(A,w))) out.pass=true;
      // Riding with B, well clear of A on either side.
      const v=w-late*p-slack, q=pocket(B,v);
      if (Math.abs(v)>1.7*p && Math.abs(v)<2*p && near(x,y,[-q[0],q[1]])) out[v>0?"transfer":"back"]=true;
      for (const [a,b,e] of [[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1],[0,1,1],[0,-1,-1],[1,0,1],[-1,0,1],[1,0,-1],[-1,0,-1],[1,1,1],[-1,1,1],[1,-1,-1],[-1,-1,-1]]) {
        const I=i+a,J=j+b,K=k+e;
        if (I<0||J<0||K<0||I>=nx||J>=ny||K>=turns) continue;
        const n=id(I,J,K); if (seen[n]) continue;
        if (!free(I,J,K)) continue;
        seen[n]=1; queue.push([I,J,K]);
      }
    }
    return {...out,deepest,states};
  }
  // Largest round piece that could be lifted through the top opening.
  function lift({tA,tB,late,M=3,z=size,step=.25,span=2}) {
    const A=M*tA/2,B=M*tB/2,p=Math.PI*M; let best=0;
    for (let w=-span*p;w<=span*p;w+=step) for (let x=-7;x<=7;x+=step) for (let y=-22;y<=22;y+=step) {
      const a=w/A,b=(w-late*p)/B;
      const ax=(x+A)*Math.cos(a)+y*Math.sin(a), ay=-(x+A)*Math.sin(a)+y*Math.cos(a);
      const bx=(B-x)*Math.cos(b)+y*Math.sin(b), by=-(B-x)*Math.sin(b)+y*Math.cos(b);
      const qa=Math.hypot(x+A,y),qb=Math.hypot(B-x,y),o=z.lip;
      if (qa>A+o && qb>B+o) continue;
      const D=A+B,px=(D*D+(A+o)**2-(B+o)**2)/(2*D)-A,py=Math.sqrt((A+o)**2-(px+A)**2);
      // Away from the cusps the slot is no wider than lip + notch.
      let r=Math.hypot(x-px,Math.abs(y)-py);
      if (r<=best || r<4) continue;
      let lo=best,hi=r;
      const ok=r=>clear(A,z.rim,z.slot,r,ax,ay)&&clear(B,z.rim,z.slot,r,bx,by)&&(qb<B+o?true:qa<=A+o-r)&&(qa<A+o?true:qb<=B+o-r);
      if (!ok(best+.01)) continue;
      while (hi-lo>.01) { const m=(lo+hi)/2; if (ok(m)) lo=m; else hi=m; }
      best=lo;
    }
    return best;
  }
  globalThis.GearContact={clear,flood,lift,size};
})();
