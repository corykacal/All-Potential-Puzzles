const S=require("/home/user/work/lantern/final/springs/springs.js");
const old={af:11,cut:6.35,rot:0,root:-15.2,yRoot:6.35,xs:-4,yHead:6.35,t:1.5,b:15,face:[[-6,5.6],[3.6,5.6]]};
for(const k in S.SPREAD) for(const mu of [.15,.25,.5]){const r=S.wheelCurve(old,{...S.SPREAD[k],mu});console.log("old",k,mu,r.peak.toFixed(2),"strain",r.strain.toFixed(2),"N",r.N.toFixed(1),"home",r.home.toFixed(0));}
const R={L:18,t:1.5,gap0:1.3,gap1:1.3,tip:4.5,latchL:20,latchT:1.4,ro:43.15,ri:39,H:9};
for(const s of[false,true]){const q=S.ring(R,0,s);console.log("ring",s,q.give,q.tongue,q.wall,q.slope, "straight",4*18**3/(3000*9*1.5**3), Math.min(...q.hoop),Math.max(...q.hoop))}
const ob={ring:R,th:45,rn:.05,wg:.8,tg:45,dg:.8,bite:.7,slack:.3};
for(const k in S.SPREAD) for(const mu of [.15,.25,.5]){const r=S.barCurve(ob,{...S.SPREAD[k],mu});console.log("oldbar",k,mu,r.peak.toFixed(2),r.strain.toFixed(2),r.crest)}
