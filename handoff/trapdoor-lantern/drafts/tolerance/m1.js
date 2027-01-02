// plays of the core on the real solids
const C="/home/user/work/lantern/final/cad",{kit}=require(C+"/build.js"),{D,coreAt}=require(C+"/solids.js"),fs=require("fs");
(async()=>{
 const L=JSON.parse(fs.readFileSync("/home/user/work/lantern/final/logic/layouts/seed9_medium.json")),t0=Date.now(),{K,P,F}=await kit(L);
 console.log("kit",Date.now()-t0,"ms");
 const vol=(a,b)=>a.intersect(b).volume(), max=(f,hi,n=14)=>{let lo=0;if(!f(0))return -1;for(let i=0;i<n;i++){const m=(lo+hi)/2;f(m)?lo=m:hi=m;}return +lo.toFixed(3);};
 const tol=5e-3;
 // core in base: twist
 for(const [n,part] of [["base",P.base],["roof",P.roof],["wheel0 collar(flex)",F.wheel0_flex]]) for(const s of [1,-1]) console.log("core twist in",n,s,max(a=>vol(P.core.rotate([0,0,s*a]),part)<tol,20));
 for(const [n,part] of [["base",P.base],["roof",P.roof]]) for(const g of [0,30,60,90]){const c=Math.cos(g*Math.PI/180),s=Math.sin(g*Math.PI/180);console.log("core shift in",n,"at",g,max(a=>vol(P.core.translate([a*c,a*s,0.05]),part)<tol,3));}
 // wheel on core, flex leaves away: shift
 for(let i=0;i<1;i++) for(const g of [0,30,60,90,120,150]){const c=Math.cos(g*Math.PI/180),s=Math.sin(g*Math.PI/180);console.log("wheel0 (springs pressed) shift on core at",g,max(a=>vol(F.wheel0_flex.translate([a*c,a*s,0]),P.core)<tol,3), "springs as drawn",max(a=>vol(P.wheel0.translate([a*c,a*s,0]),P.core)<tol,3));}
})();
