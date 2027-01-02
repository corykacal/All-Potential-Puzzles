"use strict";
// tier 1 with an upper limit: stop as soon as the candidate cannot beat lim
const G=require("./g2.js"),E=require("./g4.js");const {T}=G;
const d=[0,0,0,0],inc=[0,0,0,0],bd=[0,0,0,0],bi=[0,0,0,0];const TF=[0,1,2,3].map(()=>new Uint8Array(6));
let SP,WANT,best,bestTot,BEAM,near;
const miss=x=>x<SP.a?2*(SP.a-x):x>SP.b?(x-SP.b):0;
function go(f,t0,c0){const Tf=TF[f];Tf.set(T[f]);if(f===1&&!near){E.nearTable(SP.r);near=1;}const ban=f?E.near[f-1][d[f-1]]:1;
  if(f===3){for(let o=0;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,c=c0+miss(a)+(ban>>o&1?3:0)+Math.max(0,SP.lo-x)+Math.max(0,x-SP.hi)+(a===WANT[3]?0:.001);if(c<best){best=c;bestTot=x;d[3]=o;inc[3]=a;for(let q=0;q<4;q++){bd[q]=d[q];bi[q]=inc[q];}}}return;}
  let tried=0;for(let k=0;k<BEAM[f];k++){let bo=-1,bv=1e9,bm=0;for(let o=f?0:1;o<6;o++){if(tried>>o&1)continue;const x=Tf[o];if(x===255)continue;const a=x-t0,m=miss(a)+(f&&ban>>o&1?3:0),v=m+.01*Math.abs(a-WANT[f]);if(v<bv){bv=v;bo=o;bm=m;}}
    if(bo<0||c0+bm>=best)return;tried|=1<<bo;const x=Tf[bo];d[f]=bo;inc[f]=x-t0;G.stage(f+1,bo);go(f+1,x,c0+bm);if(best<.01)return;}}
function tier1(h,sp,want,beam,lim=98){if(!G.walls(h))return {c:99};if(!G.build(sp.cap))return {c:99};SP=sp;WANT=want;BEAM=beam;near=0;best=lim+1e-6;bestTot=0;const b0=best;go(0,0,0);if(best===b0)return {c:99};if(best<.01)best=0;return {c:best,d:bd.slice(),inc:bi.slice(),tot:bestTot,size:G.size};}
module.exports={tier1};
