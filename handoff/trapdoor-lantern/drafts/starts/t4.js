const S=require("/home/user/work/lantern/final/starts/starts.js"),fs=require("fs");
const dir="/home/user/work/lantern/final/logic/layouts/";
function surveyShown(B){const n=B.n,sol=B.pos.map((_,a)=>S.solve(B,a)),fresh=sol.map(()=>new Float32Array(n)),ord=sol.map(()=>new Float32Array(n));for(let b=0;b<n;b++){const D=S.meet(B,sol[b].states);for(let a=0;a<n;a++){fresh[b][a]=Math.min(1,D[B.start[a]]/B.hands[a]);ord[b][a]=S.unlike(sol[a].word,sol[b].word);fresh[b][a]=Math.min(fresh[b][a],ord[b][a]);}}return{sol,fresh,ord};}
const worth=(B,V,d)=>{let near=new Float32Array(B.n).fill(1),sum=0;for(const a of d){sum+=near[a];V.fresh[a].forEach((x,k)=>{if(x<near[k])near[k]=x});}return sum;};
for(const f of fs.readdirSync(dir)){const L=JSON.parse(fs.readFileSync(dir+f)),B=S.open(L),V=surveyShown(B),W=S.survey(B);
 const o=[];for(const [nm,opt] of [["fr.2 set3",{fresh:.2}],["fr.15 set3",{fresh:.15}],["fr.2 set5",{fresh:.2,set:5,first:6}],["fr.2 any order",{fresh:.2,set:99,first:99,rise:-99}]]){const d=S.deck(B,V,opt);o.push(nm+": "+d.length+" worth "+worth(B,V,d).toFixed(2)+" H "+d.map(a=>B.hands[a]).join(","));}
 const d=S.deck(B,{...V,fresh:V.ord},{fresh:.2});o.push("order only: "+d.length+" H "+d.map(a=>B.hands[a]).join(","));
 console.log(f+"\n   "+o.join("\n   "));}
