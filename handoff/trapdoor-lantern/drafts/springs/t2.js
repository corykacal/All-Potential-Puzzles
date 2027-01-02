const S=require("/home/user/work/lantern/final/springs/springs.js");
function V({th,p,root,t,tilt,t2=0,step=99,b=15,cut=6.35,xs=-4.5,rot=30}){const yv=cut-p,T=Math.tan(S.rad(th)),hw=3.9,c=Math.cos(S.rad(tilt)),s=Math.sin(S.rad(tilt));const yH=yv-.6;
 const R=([x,y])=>[x*c+y*s, yv+ -x*s+y*c];return {af:11,cut,rot,root,yRoot:yH+Math.tan(S.rad(tilt))*(xs-root),xs,yHead:yH,t,t2,step,b,face:[[-hw,-hw*T],[0,0],[hw,-hw*T]].map(R)};}
const F=(w)=>{const c=(k,mu)=>S.wheelCurve(w,{...S.SPREAD[k],mu,n:24});const a=c("drawn",.25),lo=c("thin",.15),hi=c("fat",.5),age=S.wheelCurve(w,{mu:.25,set:w.p*.5||0});return [a.peak,a.strain,a.lift,a.home,c("drawn",.5).home,lo.peak,hi.peak,hi.peak/lo.peak,c("fat",.25).strain,a.rest].map(x=>x.toFixed(2)).join(" ")};
console.log("peak strain lift home home.5 thin.15 fat.5 ratio fatstrain rest");
const mode=process.argv[2];
if(mode=="w"){for(const t of[1.3,1.7])for(const root of[-20,-22])for(const th of[30,36,42])for(const p of[.3,.7]){const w=V({th,p,root,t,tilt:5});console.log(t,root,th,p,"|",F(w));}
 for(const root of[-20,-22])for(const t of[1.3,1.7])for(const p of[0.3,.5,.8]){console.log("flat",root,t,p,F({af:11,cut:6.35,rot:0,root,yRoot:6.15-p,xs:-4,yHead:6.15-p,t,b:15,face:[[-6,5.5-p],[3.9,5.5-p]]}))}}
else {for(const L of[19,20.5])for(const th of[30,35,40])for(const wn of[2.2,2.6])for(const pre of[.3,.6]){const b={L,t:1.3,b:5.4,rn:1.5,root:1.0,wall:5.8,pre,th,wn,nd:9};const c=(k,mu,d=1)=>S.barLeafCurve(b,{...S.SPREAD[k],mu,dir:d});const a=c("drawn",.25),q=c("drawn",.25,-1);
 const lo=Math.min(c("thin",.15).peak,c("thin",.15,-1).peak),hi=Math.max(c("fat",.5).peak,c("fat",.5,-1).peak);
 console.log(L,th,wn,pre,"|",[a.peak,q.peak,a.strain,a.lift,a.travel,a.home,q.home,a.pull,lo,hi,hi/lo,c("fat",.25).strain,a.rest].map(x=>x.toFixed(2)).join(" "))}}
