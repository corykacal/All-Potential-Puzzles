const fs=require("fs"),C="/home/user/work/lantern/final/cad/";
const S=require(C+"solids.js"),H=require(C+"housing.js");
const cpu=()=>{const c=process.cpuUsage();return (c.user+c.system)/1000};
function speed(W){const {Manifold:M,CrossSection:X}=W,slow=Object.getPrototypeOf(M.prototype).minkowskiSum;
 Object.getPrototypeOf(M.prototype).minkowskiSum=function(B){const f=fast(M,X,this,B);return f||slow.call(this,B);};return slow;}
function fast(M,X,A,B){
  const ba=A.boundingBox(),bb=B.boundingBox(),[z0,z1]=[ba.min[2],ba.max[2]],eps=1e-9*(1+Math.abs(z0)+Math.abs(z1));
  const g=A.getMesh(),p=g.numProp,v=g.vertProperties;for(let i=2;i<v.length;i+=p)if(Math.min(Math.abs(v[i]-z0),Math.abs(v[i]-z1))>1e-5){console.log("z",v[i],z0,z1);return null;}
  const c=A.slice((z0+z1)/2);if(Math.abs(c.area()*(z1-z0)-A.volume())>1e-6*A.volume())return null;
  // B convex and holding its own axis
  const q=B.getMesh(),bp=[];for(let i=0;i<q.vertProperties.length;i+=q.numProp)bp.push([...q.vertProperties.slice(i,i+3)]);
  const hb=M.hull([...bp,[0,0,bb.min[2]],[0,0,bb.max[2]]]);if(Math.abs(hb.volume()-B.volume())>1e-5*B.volume())return null;
  const parts=[M.extrude(c,z1-z0+bb.max[2]-bb.min[2]).translate([0,0,z0+bb.min[2]])];
  let n=0;
  for(const loop of c.toPolygons()){const N=loop.length,P=i=>loop[((i%N)+N)%N],turn=i=>{const a=P(i-1),b=P(i),d=P(i+1);return Math.atan2((b[0]-a[0])*(d[1]-b[1])-(b[1]-a[1])*(d[0]-b[0]),(b[0]-a[0])*(d[0]-b[0])+(b[1]-a[1])*(d[1]-b[1]));};
   let st=0;while(st<N&&turn(st)>0)st++;
   for(let i=0;i<N;){let k=1,t=0;while(i+k<N){const u=turn(st+i+k);if(u<=0||t+u>1.6)break;t+=u;k++;}
    let ch=Array.from({length:k+1},(_,q)=>P(st+i+q));
    if(k>1){const big=new X([ch]);if(big.subtract(c).area()>1e-9){k=1;ch=ch.slice(0,2);}}
    i+=k;n++;const pts=[];for(const [x,y] of ch)for(const z of [z0,z1])for(const b of bp)pts.push([x+b[0],y+b[1],z+b[2]]);parts.push(M.hull(pts));}}
  const r=M.union(parts);r.numTri();fast.n=n;return r;}
(async()=>{const L=JSON.parse(fs.readFileSync(process.argv[2]));const K=await S.kernel();const slow=speed(K.W);const real=Object.getPrototypeOf(K.W.Manifold.prototype).minkowskiSum;
for(const [n,f] of [["core",()=>S.core(K,L)],["bar0",()=>S.bar(K,L,0)],["bar1",()=>S.bar(K,L,1)],["bar2",()=>S.bar(K,L,2)]]){
 Object.getPrototypeOf(K.W.Manifold.prototype).minkowskiSum=slow;let t=cpu();const a=f();a.numTri();const ta=cpu()-t;
 Object.getPrototypeOf(K.W.Manifold.prototype).minkowskiSum=real;t=cpu();const b=f();b.numTri();const tb=cpu()-t;
 console.log(n,"slow",ta.toFixed(0),"fast",tb.toFixed(0),"edges",fast.n,"tri",a.numTri(),b.numTri(),"vol",a.volume(),b.volume(),"xor",a.subtract(b).volume(),b.subtract(a).volume(),"bb",a.boundingBox().max.map((v,i)=>v-b.boundingBox().max[i]).join(),JSON.stringify(a.boundingBox())===JSON.stringify(b.boundingBox()),a.genus(),b.genus());}
})();
