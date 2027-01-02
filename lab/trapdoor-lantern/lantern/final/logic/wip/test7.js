// backward engine against the plain exact solver on random hardware with separated chains
const G=require("./g2.js"),E7=require("./b7.js"),X=require("./exact.js"),S2=require("./s2.js"),R=require("./rich.js");const {rng}=G;const r=rng(31),ri=n=>Math.floor(r()*n);let n=0,bad=0,t7=0,t0=0;
for(let q=0;q<60000&&n<3000;q++){let h=S2.rand(ri);if(!G.walls(h)||!G.build(600)||G.size<8)continue;E7.nearTable(2);const has=[0,0,0,0];for(let k=0;k<G.size;k++)for(let f=0;f<4;f++)has[f]|=1<<G.offs[k*4+f];const all=[];
  for(let a=1;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)for(let d=0;d<6;d++)if(has[0]>>a&1&&has[1]>>b&1&&has[2]>>c&1&&has[3]>>d&1&&!(E7.near[0][a]>>b&1)&&!(E7.near[1][b]>>c&1)&&!(E7.near[2][c]>>d&1))all.push([a,b,c,d]);
  for(let w=0;w<8&&all.length;w++){const ch=all[ri(all.length)];
  let a=process.hrtime.bigint();E7.seed3(ch[3]);E7.B[3].set(E7.B3[ch[3]]);E7.flow(2,ch[2],E7.B3[ch[3]],E7.L3[ch[3]]);E7.flow(1,ch[1],E7.B[2],E7.LB[2]);E7.flow(0,ch[0],E7.B[1],E7.LB[1]);const y=E7.leaf(0,ch);t7+=Number(process.hrtime.bigint()-a);
  const mk=X.markers(ch);a=process.hrtime.bigint();const z=X.solve(h,mk);const w=X.spread(h,mk);t0+=Number(process.hrtime.bigint()-a);n++;
  const ok=z&&z.hands===y.H&&z.travel===y.clicks&&w.mn.join()===y.mn.join()&&w.mx.join()===y.mx.join();if(!ok){bad++;if(bad<5)console.log(JSON.stringify(h),ch,z&&[z.hands,z.travel,w.mn.join(),w.mx.join(),w.ways],[y.H,y.clicks,y.mn.join(),y.mx.join(),y.ways]);}}}
console.log({n,bad,us7:t7/n/1000,us0:t0/n/1000});
