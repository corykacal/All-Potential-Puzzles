// Draws the Snake Ball. Run: node snake_ball.js OUTFOLDER     Needs docs/solid.js, docs/geometry.js and lab/engine/look.js from the repository. Set ROOT if this file is outside the repository.
// Sketch for the eye. The blocking shapes (square or round corners, tabs over the edges) are the searched ones.
const fs=require('fs'),path=require('path'),findRoot=d=>fs.existsSync(d+'/docs/solid.js')||d===path.dirname(d)?d:findRoot(path.dirname(d)),ROOT=path.resolve(process.env.ROOT||findRoot(__dirname))+'/',OUT=process.argv[2]||'.';
for(const f of ['geometry','core','solid'])require(ROOT+'docs/'+f+'.js');
const S=globalThis.PuzzleSolid,{disc,rect,union,difference,intersection,transform,offset,stack,stroke}=S;
const look=fs.readFileSync(ROOT+'lab/engine/look.js','utf8').replace('.34+.62*l+.16*m','.52+.5*l+.13*m').replace('"./load.js"',JSON.stringify(ROOT+'lab/engine/load.js'));
const tmp=path.join(require('os').tmpdir(),'look_bright.js');fs.writeFileSync(tmp,look);const L=require(tmp);
const D=JSON.parse(fs.readFileSync(path.join(__dirname,'snake_ball.json')));
const TAB=+(process.env.TAB||14),R=37,H=22,Z=22.4,LIFT=1.3,rad=a=>a*Math.PI/180;
const dome=(r0,lift=0)=>(x,y)=>Math.sqrt(Math.max(0,(r0+lift)**2-x*x-y*y));
const mesh=(...s)=>{const m=stack(s);return{v:m.v,f:m.f}};
const rq=(r,q)=>transform(r,{rotate:q*Math.PI/2});
const BLUE='#2f78c4',YEL='#f2b62b',GREEN='#3fa35a',RED='#d8432f',WHITE='#f4efe4',BLACK='#26292e',DARK='#1d3650';
const ball=(x,y,z,a,b=a,c=a,n=28)=>{const v=[],f=[],m=n/2;for(let i=0;i<=m;i++)for(let j=0;j<n;j++){const t=Math.PI*i/m,u=2*Math.PI*j/n;v.push([x+a*Math.sin(t)*Math.cos(u),y+b*Math.sin(t)*Math.sin(u),z+c*Math.cos(t)])}
 for(let i=0;i<m;i++)for(let j=0;j<n;j++){const k=(j+1)%n,p=i*n+j,q=i*n+k,r=p+n,s=q+n;if(i>0)f.push([p,r,q]);if(i<m-1)f.push([q,r,s])}return{v,f}};
const clip=r=>disc(0,0,r,120);
// the body: a quarter ring round the corner between port c and port c+1, then out over each edge
const ring=(c,w,a0=0,a1=90)=>{const n=24,p=Array.from({length:n+1},(_,k)=>{const t=rad(180+a0+(a1-a0)*k/n);return[H+H*Math.cos(t),H+H*Math.sin(t)]});return rq(stroke(p,w,36),c)};
const BW=13,reach=Math.sqrt((R+LIFT)**2-22.7**2);
function face(i){
 const strap=D.strap[i],port=D.port[i],sharp=D.sharp[i],parts=[];
 let plate=disc(0,0,H-.05,96);for(let k=0;k<4;k++)if(sharp>>k&1)plate=union(plate,rq(rect(0,0,H,H),k));
 const tabs=[0,1,2,3].filter(k=>strap>>k&1);for(const k of tabs)plate=union(plate,rq(rect(H-4,-TAB,40,TAB),k));
 plate=intersection(plate,clip(Math.sqrt(R*R-22.7**2)));
 parts.push({color:BLUE,...mesh({region:plate,z0:Z,z1:dome(R),step:2})});
 const c=[0,1,2,3].find(k=>(port>>k&1)&&(port>>((k+1)%4)&1)); // ports c and c+1
 const sq=rect(-H,-H,H,H);let run=intersection(ring(c,BW),sq);
 const head=i===0,tail=i===1;const body=[],band=[],add=(r,z,col,lo=.8)=>parts.push({color:col,...mesh({region:r,z0:(x,y)=>Math.max(Z+.3,dome(R)(x,y)-lo),z1:dome(R,z),step:2})});
 const out=k=>intersection(rq(rect(H-2,-BW/2,40,BW/2),k),clip(reach-.3));
 const bands=(angles,w)=>{for(const a of angles){const t=rad(180+a),p=[[H+(H-w/2-.3)*Math.cos(t),H+(H-w/2-.3)*Math.sin(t)],[H+(H+w/2+.3)*Math.cos(t),H+(H+w/2+.3)*Math.sin(t)]];add(intersection(rq(stroke(p,4.4,20),c),sq,ring(c,w-.6)),LIFT+.6,GREEN,.3)}};
 return {parts,add,c,out,tabs,sq,run,head,tail,bands};
}
function build(i,info){const F=face(i),{parts,add,c,out,tabs,sq,bands}=F;
 // ring angle 0 is the end at port c+1, 90 the end at port c
 if(F.head){const jaw=info.jaw===c?90:0,near=a=>jaw?a:90-a; // near(90) is the jaw end
  const neck=intersection(ring(c,BW,...(jaw?[0,62]:[28,90])),sq);add(union(neck,...tabs.filter(k=>k!==info.jaw).map(out)),LIFT,YEL);
  // head: a broad wedge over the jaw edge
  const wedge=rq([[[2,-9],[9,-12.5],[24,-11],[40,-9],[40,9],[24,11],[9,12.5],[2,9]]],info.jaw);
  add(intersection(offset(offset(wedge,-3),3),clip(reach-.3)),LIFT+2.6,YEL,1.5);
  add(intersection(rq(rect(24.2,-5.2,40,5.2),info.jaw),clip(reach+.6)),LIFT+3,RED,6);
  const e=s=>{const[[p]]=rq([[[13.5,s*7.2]]],info.jaw);return p};for(const s of[1,-1]){const[x,y]=e(s),z=Math.sqrt(R*R-x*x-y*y)+LIFT+2.6;parts.push({color:WHITE,...ball(x*1.03,y*1.03,z+.6,3.7)});const[[q]]=rq([[[15.4,s*8.3]]],info.jaw);parts.push({color:BLACK,...ball(q[0]*1.05,q[1]*1.05,z+2.3,2.3)})}
 }else if(F.tail){ // tapers to a point at the edge it shares with the head
  const end=info.bite===c?90:0,N=18,l=[],r=[];for(let k=0;k<=N;k++){const a=end?90*k/N:90-90*k/N,t=rad(180+a),w=BW*(1-.8*(k/N)**1.3)/2;l.push([H+(H-w)*Math.cos(t),H+(H-w)*Math.sin(t)]);r.push([H+(H+w)*Math.cos(t),H+(H+w)*Math.sin(t)])}
  let poly=[[...l,...r.reverse()]];if(S.area(poly)<0)poly=[poly[0].reverse()];add(intersection(union(rq(poly,c)),sq),LIFT,YEL);
  for(const [a,w]of[[16,11.5],[37,9.5],[57,7]]){const b=end?a:90-a,t=rad(180+b),p=[[H+(H-w/2)*Math.cos(t),H+(H-w/2)*Math.sin(t)],[H+(H+w/2)*Math.cos(t),H+(H+w/2)*Math.sin(t)]];add(intersection(rq(stroke(p,4.2,20),c),sq,offset(rq(poly,c),-.3)),LIFT+.6,GREEN,.3)}
 }else{add(union(F.run,...tabs.map(out)),LIFT,YEL);bands([20,45,70],BW)}
 return parts}
// world frame: head face up, tail face to the right, neck face to the front left
const N=[[1,0,0],[0,1,0],[0,0,1],[-1,0,0],[0,-1,0],[0,0,-1]],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const up=N[0],right=N[1],front=N[5]; // these become +z, +x, -y
const world=p=>[dot(p,right),-dot(p,front),dot(p,up)];
const side=(i,k)=>{const a=N[(i+1)%3],b=cross(N[i],a);return k<2?[a,b][k]:[a,b][k-2].map(x=>-x)};
const find=(i,j)=>[0,1,2,3].find(k=>dot(side(i,k),N[j])>.5);
const local=[0,1,2,3,4,5].map(i=>build(i,{jaw:find(0,1),bite:find(1,0)}));
const put=(i,q,m)=>{const a=N[(i+1)%3],b=cross(N[i],a),c=Math.cos(q*Math.PI/2),s=Math.sin(q*Math.PI/2);return m.v.map(([x,y,z])=>{const u=x*c-y*s,v=x*s+y*c;return world([0,1,2].map(t=>u*a[t]+v*b[t]+z*N[i][t]))})};
const core={color:DARK,...mesh({region:rect(-H+.1,-H+.1,H-.1,H-.1),z0:-H+.1,z1:H-.1})};
const scene=st=>[core,...local.flatMap((ps,i)=>ps.map(p=>({name:'f'+i,color:p.color,f:p.f,v:put(i,st[i],p)})))];
const shot=(name,states,cam)=>{fs.writeFileSync(path.join(OUT,name),L.picture(states.map(s=>({parts:scene(s)})),{width:760,height:760,tilt:30,yaw:-45,...cam}));console.log(name)};
module.exports={scene,shot};
const won=[0,0,0,0,0,0],lv=D.levels;
if(require.main===module){const want=process.argv[3]||'all';
 shot('pair.png',[lv['35'].start,won],{});if(want==='all'){shot('start.png',[lv['35'].start],{});shot('win.png',[won],{});shot('back.png',[lv['35'].start,won],{tilt:-33,yaw:138});shot('levels.png',['12','18','25','35'].map(k=>lv[k].start),{width:480,height:480})}}
