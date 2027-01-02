// node lab/sword/draw_concept.js [blender|check] [step] [start|win]   Pictures of the first concept. To be replaced by the real parts.
"use strict";
const fs=require("node:fs"),path=require("node:path"),repo=path.join(__dirname,"../..");process.argv.splice(2,0,repo,"");
const {render}=require(path.join(repo,"classics/lib/render.js")),S=require(path.join(repo,"classics/lib/solid.js"));
const {picture}=require(path.join(repo,"lab/engine/look.js")),{K,L,solve}=require("./concept.js");
const P={F:4193788,G:8677865,B:[0,5,4,0,7,0,5,4,5,4]},u=8,c=i=>(i-2)*u;
const box=(x0,y0,x1,y1,r=0)=>{const q=[[x0+r,y0+r],[x1-r,y0+r],[x1-r,y1-r],[x0+r,y1-r]];return r?S.offset([q],r,24):[q];};
const cells=(F,g)=>{let R=[];for(let i=0;i<25;i++) if(F>>i&1){const x=c(i%5),y=c(i/5|0);R=R.length?S.union(R,box(x-u/2-g,y-u/2-g,x+u/2+g,y+u/2+g)):box(x-u/2-g,y-u/2-g,x+u/2+g,y+u/2+g);}return R;};
// A boulder with an open mouth towards the front corner. Inner room: a square with room for every arm.
const W=Math.max(36,(2.5+Math.max(...P.B.map(a=>Math.max(a/3|0,a%3))))*u+1.2);
let seed=11; const jit=()=>(seed=(seed*16807)%2147483647)/2147483647*2-1;
const H=i=>u*(1+i),top=L-1,low=L-1-K,ALL=H(top)+7.4,CAP=H(top)+.6,M=26,mouth=-63*Math.PI/180;
const ray=(t,w)=>w/Math.pow(Math.abs(Math.cos(t))**6+Math.abs(Math.sin(t))**6,1/6); // rounded square
const ang=Array.from({length:M},(_,i)=>(i+.25*jit())/M*2*Math.PI),off=t=>Math.abs(Math.atan2(Math.sin(t-mouth),Math.cos(t-mouth)))*180/Math.PI;
const mesh=(rings,close)=>{const v=rings.flat(),f=[],n=M,q=rings.length; // rings run up the outside, over the rim, down the inside
  for(let j=0;j<(close?q:q-1);j++) for(let i=0;i<n;i++){const a=j*n+i,b=j*n+(i+1)%n,c=((j+1)%q)*n+(i+1)%n,d=((j+1)%q)*n+i;(i+j)%2?f.push([a,b,c],[a,c,d]):f.push([a,b,d],[b,c,d]);}
  if(!close) for(const [j,up] of [[0,false],[q-1,true]]){const k=v.length;v.push([0,0,rings[j][0][2]]);for(let i=0;i<n;i++) f.push(up?[j*n+i,j*n+(i+1)%n,k]:[j*n+(i+1)%n,j*n+i,k]);}
  return {v,f};};
const rim=ang.map(t=>off(t)<62?15+9*Math.abs(jit())+off(t)*.16:off(t)<76?52+6*jit():CAP),J=5;
const out=(t,z)=>ray(t,W*.97)+5+11*(1-z/ALL)**1.3; // the rock leans in as it rises
const rock=[];for(let j=0;j<=J;j++) rock.push(ang.map((t,i)=>{const z=-4+(rim[i]+4)*j/J,k=out(t,Math.max(0,z))+(j<J?2.2:.8)*jit(),w=t+(j&&j<J?.05*jit():0);return[k*Math.cos(w),k*Math.sin(w),z+(j&&j<J?1.5*jit():0)];}));
const inner=z=>ang.map((t,i)=>{const k=ray(t,W);return[k*Math.cos(t),k*Math.sin(t),z===null?rim[i]:z];});
const stone=mesh([...rock,inner(null),inner(7.4)],false);
const ring=(k,z,m)=>ang.map(t=>{const q=k(t)+m*jit();return[q*Math.cos(t),q*Math.sin(t),z];});
// The top floor is the crown of the rock: a slab with sloping broken edges. The lower floor sits inside.
const slab=(F,z0,z1,b,t)=>{const A=[],n=1;for(let i=0;i<n;i++){const f=(i+.5)/n,R=ang.map((a,k)=>{const q=b[k]+(t[k]-b[k])*f;return[q*Math.cos(a),q*Math.sin(a)];});A.push({z0:z0+(z1-z0)*i/n,z1:z0+(z1-z0)*(i+1)/n,region:S.difference([R],cells(F,.45))});}return S.layers(A);};
const edge=(k,m)=>ang.map(t=>k(t)+m*jit());
const upper=slab(P.F,CAP,ALL,edge(t=>off(t)<62?ray(t,W)+1:out(t,CAP)-1,1.2),edge(t=>off(t)<62?ray(t,W)-2:out(t,CAP)-1,1.2));
const lower=slab(P.G,H(low)+.6,H(low)+7.4,edge(t=>ray(t,W)+(off(t)<62?-1:1.2),.6),edge(t=>ray(t,W)+(off(t)<62?-3:1.2),.9));
const grass=S.layers([[-8,13],[-6.5,13],[-5,11.5]].map(([z,d],i)=>({z0:z,z1:z+1.5,region:[ang.map(t=>{const q=ray(t,W)+d+10+(i?0:0);return[q*Math.cos(t),q*Math.sin(t)];})]})));
const r=3.6,blade=[];
P.B.forEach((a,i)=>{const R=(a/3|0)*u,Q=(a%3)*u;const body=(g,z0,z1)=>{let q=S.disc?S.stroke([[0,0],[.01,0]],2*(r-g),24):0;
  if(R||Q) q=S.union(q,S.intersection(box(-Q-(Q?3.6:0)+g,-r+.3+g,R+(R?3.6:0)-g,r-.3-g),S.stroke([[0,0],[.01,0]],2*(Math.max(R,Q)+3.9-g),48)));
  blade.push({z0,z1,region:q});};
  if(i===0){body(2.2,0,2);body(1.2,2,4);body(.2,4,u);} else {const o=i*u;blade.push({z0:o,z1:o+.6,region:S.stroke([[0,0],[.01,0]],2*r-.4,24)});body(.7,o+.6,o+1.3);body(0,o+1.3,o+6.7);body(.7,o+6.7,o+7.4);blade.push({z0:o+7.4,z1:o+u,region:S.stroke([[0,0],[.01,0]],2*r-.4,24)});}});
const B=S.layers(blade),o=L*u+.2;
const guard=S.layers([{z0:o,z1:o+1,region:S.stroke([[-22,0],[22,0]],9,32)},{z0:o+1,z1:o+7,region:S.stroke([[-22,0],[22,0]],11,32)},{z0:o+7,z1:o+8,region:S.stroke([[-22,0],[22,0]],9,32)}]);
const dot=q=>S.stroke([[0,0],[.01,0]],q,40),g0=o+8,bands=[];for(let i=0;i<5;i++) bands.push({z0:g0+i*6.4,z1:g0+i*6.4+5.4,region:dot(11)},{z0:g0+i*6.4+5.4,z1:g0+i*6.4+6.4,region:dot(9)});
const grip=S.layers(bands),pz=g0+32,pom=S.layers(Array.from({length:12},(_,i)=>{const z=-7+i*14/12+7/12;return{z0:pz+6+z-7/12,z1:pz+6+z+7/12,region:dot(2*Math.sqrt(Math.max(4,64-z*z)))};}));
const sword=[["blade",B,"#ffc226"],["guard",guard,"#1fb8a2"],["grip",grip,"#e5402f"],["pommel",pom,"#1fb8a2"]];
const still=[["grass",grass,"#4fae54"],["stone",stone,"#8791a0"],["lower",lower,"#c3cbd6"],["upper",upper,"#aab4c2"]];
const put=(list,f)=>list.map(([name,m,color])=>({name,color,v:m.v.map(f),f:m.f}));
const place=v=>{const x=v%5,y=(v/5|0)%5,t=(v/25|0)%4,p=v/100|0,C=[1,0,-1,0][t],s=[0,1,0,-1][t];return([X,Y,Z])=>[C*X-s*Y+c(x),s*X+C*Y+c(y),Z+H(top-p)];};
const lean=([X,Y,Z])=>{const yaw=.45,a=.2;let x=X*Math.cos(a)+Z*Math.sin(a),z=-X*Math.sin(a)+Z*Math.cos(a)-5,y=Y;return[x*Math.cos(yaw)-y*Math.sin(yaw)+96,x*Math.sin(yaw)+y*Math.cos(yaw)-8,z];};
const {start,path:way}=solve(P),opt={tilt:33,yaw:-27};
const scenes={start:[...put(still,q=>q),...put(sword,place(+process.argv[5]>=0?way[+process.argv[5]]:start))],win:[...put(still,q=>q),...put(sword,lean)]};
if (process.argv[4]==="check") { // every mesh of the sword against every mesh of the stone, along the grid solution
  const C=require(path.join(repo,"classics/lib/check.js"))||globalThis.PuzzleCheck,X=globalThis.PuzzleCheck||C,T=v=>({t:(v/25|0)%4,x:c(v%5),y:c((v/5|0)%5),z:H(top-(v/100|0))});
  const poses=[]; way.forEach((v,i)=>{ const a=T(v),b=way[i+1]>=0?T(way[i+1]):{...a,z:a.z+(Math.floor(v/100)+1)*u+20}; let d=b.t-a.t; if (d===3) d=-1; if (d===-3) d=1;
    const n=d?30:Math.ceil(Math.hypot(b.x-a.x,b.y-a.y,b.z-a.z)); for (let j=0;j<=n;j++) { const f=j/n; poses.push({rotate:(a.t+d*f)*Math.PI/2,pivot:[0,0],dx:a.x+(b.x-a.x)*f,dy:a.y+(b.y-a.y)*f,dz:a.z+(b.z-a.z)*f}); } });
  for (const [n,m] of still) for (const [n2,m2] of sword) console.log(n,n2,poses.length,JSON.stringify(X.sweep({name:n,v:m.v,f:m.f},{name:n2,v:m2.v,f:m2.f},poses,{tol:.05})));
  process.exit(); }
for (const k in scenes) if (process.argv[6]&&k!==process.argv[6]) continue; else if (process.argv[4]==="blender") console.log(render({parts:scenes[k],out:path.join(__dirname,k+".png"),...opt,width:960,height:720,samples:24}));
  else fs.writeFileSync(path.join(__dirname,k+".png"),picture([{parts:scenes[k]}],{...opt,width:960,height:720}));
