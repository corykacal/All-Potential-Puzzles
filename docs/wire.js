// Analytic sections of the ball-ended wires from build.py. At a given Z, a
// rail is a circular strip and a spoke is a capsule. Stitch their exposed
// boundaries at the exact intersection instead of exporting overlapping tubes.
(() => {
  "use strict";
  const G=PuzzleGeometry, {sin,cos,sqrt,atan2,asin,acos,PI}=Math;
  const tau=2*PI, eps=1e-7;
  function wire(m,{arcs,rods}) {
    const r=m.d/2, tube=m.rodRadius??r-.25;
    const v=[], f=[], points=new Map();
    function vertex(x,y,z) {
      const key=[x,y,z].map(t=>Math.round(t*1e6)).join();
      if (!points.has(key)) points.set(key,v.push([x,y,z])-1);
      return points.get(key);
    }
    function tri(a,b,c) {
      if (a!==b && b!==c && c!==a) f.push([a,b,c]);
    }
    function quad(a,b,c,d) { tri(a,b,c); tri(a,c,d); }
    function floor(path) {
      for (let i=2;i<path.length;i++) tri(path[0],path[i],path[i-1]);
    }
    function stitch(lower,upper) {
      for (let j=1;j<lower.length;j++) quad(lower[j-1],lower[j],upper[j],upper[j-1]);
    }
    const count=rods.length?18:20, half=G.range(count+1).map(i=>i/count);
    const stops=[-m.base,0,r];
    // Above the rod crowns the rails continue alone. Limit the change of
    // section angle as the vertical step shrinks near each crown.
    function sample(radius,start,end) {
      const a=asin(start/radius), b=asin(end/radius);
      const steps=Math.ceil((b-a)*count/PI);
      for (let i=1;i<steps;i++) stops.push(radius*sin(a+(b-a)*i/steps));
    }
    if (rods.length) {
      stops.push(tube);
      sample(tube,-m.base,0);
      sample(tube,0,tube);
      sample(r,tube,r);
    } else {
      sample(r,-m.base,0);
      sample(r,0,r);
    }

    // A joint belongs to one side of a rail. Positive points outward.
    function joint(R,side,tip) {
      if (Math.abs(R-Math.round(R/m.pitch)*m.pitch)>eps) return;
      // A short stub's round tip can meet the rail before its straight
      // portion becomes visible. Include both transition heights.
      const width=(tip*tip-R*R-r*r+tube*tube)/(2*side*R);
      if (width>0 && width<r) {
        const z=sqrt(r*r-width*width);
        if (z<tube) { stops.push(z); if (z<m.base) stops.push(-z); }
      }
      return {R,side,tip};
    }
    const spokes=rods.map(([angle,lo,hi])=>({
      angle, left:joint(lo,1,hi), right:joint(hi,-1,lo)
    }));
    const bands=arcs.map(([R,lo,hi])=>{
      const full=hi-lo>tau-eps;
      if (full) { lo=PI/m.sectors; hi=lo+tau; }
      const knots=[];
      function knot(theta,joint) {
        theta+=Math.ceil((lo-theta)/tau)*tau;
        if (theta<=lo+eps || theta>=hi-eps) return;
        let k=knots.find(a=>Math.abs(a.theta-theta)<eps);
        if (!k) {k={theta};knots.push(k);}
        if (joint) k[joint.side]=joint;
      }
      for (const {angle,left,right} of spokes) for (const j of [left,right])
        if (j && Math.abs(j.R-R)<eps) knot(angle,j);
      for (let i=0;i<4;i++) knot(i*PI/2);
      knots.push({theta:lo},{theta:hi});
      knots.sort((a,b)=>a.theta-b.theta);
      const sections=knots.slice(1).map((end,i)=>{
        const start=knots[i];
        // Keep the outer rail's chord error below 0.018 mm at 100%.
        const step=2*acos(1-.0045*r/(R+r));
        return {start,end,n:Math.ceil((end.theta-start.theta)/step),innerKey:{},outerKey:{}};
      });
      return {R,lo,hi,sections,full,startCap:{},endCap:{}};
    });

    stops.sort((a,b)=>a-b);
    const levels=stops.filter((z,i)=>!i || z-stops[i-1]>eps);
    const prior=new Map();
    function sweep(id,path) {
      const old=prior.get(id);
      if (old) stitch(old,path);
      prior.set(id,path);
    }
    for (const z of levels) {
      const a=z===r?0:sqrt(r*r-z*z);
      const b=z>=tube?0:sqrt(Math.max(0,tube*tube-z*z));
      const bed=z===levels[0];
      const at=(angle,x,y=0)=>vertex(x*cos(angle)-y*sin(angle),x*sin(angle)+y*cos(angle),z);
      if (z<=tube) for (const s of spokes) {
        const {angle,left,right}=s;
        const pos=(x,y)=>at(angle,x,y);
        function hit(j) {
          const radius=j.R+j.side*a;
          j.x=sqrt(radius*radius-b*b);
          j.y=b;
          j.limit=PI/2;
          if (j.side*(j.x-j.tip)>0) {
            j.x=(radius*radius+j.tip*j.tip-b*b)/(2*j.tip);
            j.y=sqrt(Math.max(0,b*b-(j.x-j.tip)**2));
            j.limit=atan2(j.y,j.side*(j.x-j.tip));
          }
          j.delta=atan2(j.y,j.x);
        }
        if (left) hit(left);
        if (right) hit(right);
        if (left && right) {
          const p=pos(left.x,-b),q=pos(right.x,-b),u=pos(right.x,b),t=pos(left.x,b);
          sweep(left,[p,q]);sweep(right,[u,t]);
          if (bed) quad(p,t,u,q);
        } else {
          const j=left||right, sign=j.side;
          const cap=half.map(t=>{
            const phi=(2*t-1)*j.limit;
            return pos(j.tip+sign*b*cos(phi),sign*b*sin(phi));
          });
          const path=[pos(j.x,-sign*j.y),...cap,pos(j.x,sign*j.y)];
          sweep(s,path);
          if (bed) floor(path);
        }
      }
      for (const band of bands) {
        const {R,lo,hi,sections,full}=band;
        if (!full) for (const sign of [-1,1]) {
          const cap=half.map(t=>at(sign===1?hi:lo,R+sign*a*cos(t*PI),sign*a*sin(t*PI)));
          sweep(sign===1?band.endCap:band.startCap,cap);
          if (bed) floor(cap);
        }
        let last;
        for (const {start,end,n,innerKey,outerKey} of sections) {
          function rail(side) {
            const d=k=>z<tube && k[side]?k[side].delta:0;
            const from=start.theta+d(start), to=end.theta-d(end);
            return G.range(n+1).map(i=>at(from+(to-from)*i/n,R+side*a));
          }
          const inner=rail(-1),outer=rail(1);
          if (bed) {
            if (last) quad(last.inner,inner[0],outer[0],last.outer);
            for (let i=1;i<=n;i++) quad(inner[i-1],inner[i],outer[i],outer[i-1]);
            last={inner:inner[n],outer:outer[n]};
          }
          sweep(outerKey,outer);
          sweep(innerKey,inner.reverse());
        }
      }
    }
    return {v,f};
  }

  function relayParts(m,cuts,geometry) {
    const alpha=asin(m.h/m.L);
    function part(name,shape,color) {
      const mesh=wire(m,shape), {lo,hi}=G.bounds(mesh.v);
      return G.part(name,mesh,color,lo.map((x,i)=>(x+hi[i])/2));
    }
    return [part("Frame",geometry,"#3b779a"),
      part("Ring",{arcs:[[m.L,alpha,tau-alpha]],rods:[]},"#eeaa3d")];
  }
  globalThis.relayParts=relayParts;
})();
