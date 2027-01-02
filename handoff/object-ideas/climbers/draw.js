// node draw.js board.json start|win out.png [blender]
"use strict";
const fs=require("fs"),path=require("path"),root=process.cwd(),M=require("./roped.js".replace("./",__dirname+"/"));
const S=require(root+"/docs/solid.js"),{N,H}=M;
const b=JSON.parse(fs.readFileSync(process.argv[2])),win=process.argv[3]==="win",st=b[win?"end":"start"];
const parts=[],add=(name,color,m)=>parts.push({name,color,v:m.v,f:m.f});
// rings of (r,z) turned about a vertical axis
function lathe(x,y,prof,n=48){const v=[],f=[];prof.forEach(([r,z])=>{for(let i=0;i<n;i++){const t=2*Math.PI*i/n;v.push([x+r*Math.cos(t),y+r*Math.sin(t),z]);}});
  for(let k=0;k+1<prof.length;k++)for(let i=0;i<n;i++){const j=(i+1)%n,a=k*n;f.push([a+i,a+j,a+n+j],[a+i,a+n+j,a+n+i]);}
  const lo=v.length;v.push([x,y,prof[0][1]]);const hi=v.length;v.push([x,y,prof.at(-1)[1]]);const e=(prof.length-1)*n;
  for(let i=0;i<n;i++){const j=(i+1)%n;f.push([lo,j,i],[hi,e+i,e+j]);}return{v,f};}
function tube(p,r,n=14){const v=[],f=[];p.forEach((q,i)=>{const a=p[Math.max(0,i-1)],c=p[Math.min(p.length-1,i+1)];let d=[c[0]-a[0],c[1]-a[1]];const l=Math.hypot(...d)||1;d=[d[0]/l,d[1]/l];
    for(let k=0;k<n;k++){const t=2*Math.PI*k/n;v.push([q[0]-d[1]*r*Math.cos(t),q[1]+d[0]*r*Math.cos(t),q[2]+r*Math.sin(t)]);}});
  for(let i=0;i+1<p.length;i++)for(let k=0;k<n;k++){const j=(k+1)%n,a=i*n;f.push([a+k,a+n+j,a+j],[a+k,a+n+k,a+n+j]);}
  const e=(p.length-1)*n;for(let k=1;k+1<n;k++)f.push([0,k,k+1],[e,e+k+1,e+k]);return{v,f};}
const top=4*H,out=[[[-106,-17],[106,-17],[97,8],[88,16],[84,38],[70,47],[66,70],[51,79],[47,100],[37,112],[28,top+17],[13,top+24],[0,top+42],[-14,top+23],[-29,top+15],[-38,108],[-46,97],[-53,77],[-67,68],[-71,45],[-85,36],[-89,14],[-98,6]]];
const snow=S.intersection(out,[[[-90,top-20],[-27,top-22],[-17,top-12],[-7,top-24],[5,top-11],[14,top-23],[25,top-12],[90,top-20],[90,top+60],[-90,top+60]]]);
const lines=b.E.map(([i,j])=>[N[i],N[j]]),track=S.union(S.stroke(lines,9),...N.filter((_,i)=>b.E.some(e=>e.includes(i))).map(p=>S.disc(p[0],p[1],7.4)));
const rock=S.difference(out,snow);
add("rock","tray",S.layers([{region:out,z0:0,z1:4},{region:S.difference(out,track),z0:4,z1:7}]));
add("floor","sand",S.layers([{region:S.offset(track,-.02),z0:3.5,z1:4.3}]));
add("snow","white",S.layers([{region:S.offset(snow,-.3),z0:2,z1:3},{region:S.difference(S.offset(snow,-.3),S.offset(track,.2)),z0:3,z1:7.7}]));
b.T.forEach(([x,y],i)=>{add("trunk"+i,"#8a5a3b",lathe(x,y,[[2.6,6],[2.6,15]]));
  add("tree"+i,"green",lathe(x,y,[[2,14],[6.8,14],[7,15],[3.6,21],[5.4,21],[5.5,22],[2.4,27],[3.8,27],[3.8,28],[.4,33]]));});
add("pole","white",lathe(0,top+19,[[1.5,6],[1.5,47]]));
{const y=top+19;const v=[],f=[];for(const q of[[0,46],[24,39],[0,31]])for(const s of[-.9,.9])v.push([q[0]+1,y+s+(q[1]-46)*.9,q[1]]);
 f.push([0,4,2],[1,3,5],[0,3,1],[0,2,3],[2,5,3],[2,4,5],[4,1,5],[4,0,1]);add("flag","orange",{v,f});}
const man=(name,c,p)=>{const[x,y]=p,ball=[];for(let k=0;k<=12;k++){const t=-Math.PI/2+Math.PI*k/12;ball.push([Math.max(.05,5*Math.cos(t)),24.5+5*Math.sin(t)]);}
  add(name,c,lathe(x,y,[[6.2,4.2],[6.4,5],[6.2,9],[3.6,20],[3,21]]));add(name+"head","#f2c9a0",lathe(x,y,ball));
  add(name+"cap",c,lathe(x,y,[[5.6,25.6],[5.6,26.6],[5.0,26.8],[4.6,29.4],[2.6,31],[.1,31.4]]));};
const A=N[st.a],B=N[st.b];man("red","red",A);man("blue","blue",B);
// cord: taut round the trunks, the spare length as a loose bow
const P=[];{const r0=3.9,z=10.5,ps=[A,...st.r.map(x=>b.T[x[0]]),B],sg=st.r.map(x=>Math.sign(x[1]));
  const tan=(u,su,w,sw)=>{const ru=su?r0:0,rw=sw?r0:0,d=[w[0]-u[0],w[1]-u[1]],l=Math.hypot(...d),e=[d[0]/l,d[1]/l],n=[e[1],-e[0]],k=(su*ru-sw*rw)/l,c=Math.sqrt(1-k*k),m=[n[0]*c+e[0]*k,n[1]*c+e[1]*k];
    return[[u[0]+m[0]*ru*su,u[1]+m[1]*ru*su],[w[0]+m[0]*rw*sw,w[1]+m[1]*rw*sw]];};
  const seg=[];for(let i=0;i+1<ps.length;i++)seg.push(tan(ps[i],i?sg[i-1]:0,ps[i+1],i<sg.length?sg[i]:0));
  seg.forEach(([u,w],i)=>{if(i){const c=ps[i],s=sg[i-1],a0=Math.atan2(seg[i-1][1][1]-c[1],seg[i-1][1][0]-c[0]);let a1=Math.atan2(u[1]-c[1],u[0]-c[0]);while(s>0&&a1<a0)a1+=2*Math.PI;while(s<0&&a1>a0)a1-=2*Math.PI;
      for(let k=1;k<12;k++){const t=a0+(a1-a0)*k/12;P.push([c[0]+r0*Math.cos(t),c[1]+r0*Math.sin(t),z]);}}
    const free=!st.r.length?13:0;for(let k=0;k<=40;k++){const t=k/40,d=[w[0]-u[0],w[1]-u[1]],l=Math.hypot(...d),q=Math.sin(Math.PI*t);
      P.push([u[0]+d[0]*t+(free?9*Math.sin(2*Math.PI*t)*-1:0),u[1]+d[1]*t-free*q*(Math.abs(d[1])<1?1:0),z]);}});}
add("cord","yellow",tube(P,2));
const view={tilt:74,yaw:0};
if(process.argv[5]){const{render}=require(root+"/classics/lib/render.js");
  render({parts:parts.map(p=>({...p,color:p.color==="sand"?"#e2c89a":p.color})),out:process.argv[4],...view,width:960,height:720,samples:40});}
else{const C={tray:"#35485e",white:"#f4f4f0",sand:"#e2c89a",green:"#3f9d5a",orange:"#f08a2c",red:"#d8433b",blue:"#2f6fd0",yellow:"#f5c518"};
  const pic=require(root+"/lab/engine/look.js").picture([{parts:parts.map(p=>({...p,color:C[p.color]||p.color}))}],{...view,width:960,height:720});fs.writeFileSync(process.argv[4],pic);}
