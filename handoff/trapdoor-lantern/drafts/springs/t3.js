const S=require("/home/user/work/lantern/final/springs/springs.js");
function flat({root,p,t,t2,step,tilt,b=17,xs=-4}){const s=Math.tan(S.rad(tilt)),y=5.5-p,yH=y+.65-xs*-s*0;const yc=y+.65+ -xs*s*-1; // face through (0,y), dropping towards the tip
 const fy=x=>y-x*s, yh=fy(xs)+.65;return {af:11,cut:6.35,rot:0,root,xs,yHead:yh,yRoot:yh+s*(xs-root),t,t2,step,b,face:[[-7,fy(-7)],[4,fy(4)]]};}
const O=(w)=>{const c=(k,mu)=>S.wheelCurve(w,{...S.SPREAD[k],mu,n:30});const a=c("drawn",.25),h=c("drawn",.5),lo=c("thin",.15),hi=c("fat",.5);return [a.peak,a.strain,a.lift,a.home,h.home,lo.peak,hi.peak,hi.peak/lo.peak,c("fat",.25).strain,a.rest,a.N].map(x=>x.toFixed(2)).join(" ")};
console.log("peak strain lift home home.5 thin.15 fat.5 ratio fatstrain rest N");
if(process.argv[2]=="w")for(const root of[-20.5,-22.5])for(const [t,t2,step] of[[1.7,1.7,99],[1.7,1.3,8],[2.1,1.7,6],[2.1,1.3,9]])for(const p of[.4,.7])for(const tilt of [1.5,3.5])console.log(root,t,t2,step,p,tilt,"|",O(flat({root,p,t,t2,step,tilt})));
else for(const L of[20.5])for(const [t,t2,step] of[[1.3,1.3,99],[1.7,1.3,6],[1.7,1.3,10]])for(const th of [28,32])for(const wn of[2.2,2.6,3])for(const pre of[.3,.6]){const b={L,t,t2,step,b:5.4,rn:1.5,root:1.0,wall:5.8,pre,th,wn,nd:9};const c=(k,mu,d=1)=>S.barLeafCurve(b,{...S.SPREAD[k],mu,dir:d});const a=c("drawn",.25),q=c("drawn",.25,-1);
 const lo=Math.min(c("thin",.15).peak,c("thin",.15,-1).peak),hi=Math.max(c("fat",.5).peak,c("fat",.5,-1).peak);
 console.log(L,t,t2,step,th,wn,pre,"|",[a.peak,q.peak,a.strain,a.lift,a.travel,a.home,c("drawn",.5).home,lo,hi,hi/lo,c("fat",.25).strain,a.rest].map(x=>x.toFixed(2)).join(" "))}
