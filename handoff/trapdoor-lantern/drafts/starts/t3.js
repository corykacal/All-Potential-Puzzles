const S=require("/home/user/work/lantern/final/starts/starts.js"),fs=require("fs");
const dir="/home/user/work/lantern/final/logic/layouts/";
for(const f of fs.readdirSync(dir)){const L=JSON.parse(fs.readFileSync(dir+f)),t0=Date.now(),B=S.open(L),V=S.survey(B),t1=Date.now();
 console.log(f,"n",B.n,"survey",t1-t0);
 for(const fr of [.15,.25,.33]){const t=Date.now(),d=S.deck(B,V,{fresh:fr});let at=0,near=new Float32Array(B.n).fill(1);const txt=[];let sum=0;
  for(const a of d){const c=S.changed(B,at,a);txt.push((at===a?"=":"+"+c)+" "+B.hands[a]+(a===0?"*":"")+"("+near[a].toFixed(2)+")");sum+=near[a];V.fresh[a].forEach((x,k)=>{if(x<near[k])near[k]=x});at=V.sol[a].end;}
  console.log("  fresh",fr,Date.now()-t+"ms cards",d.length,"worth",sum.toFixed(2),txt.join(" "));}}
