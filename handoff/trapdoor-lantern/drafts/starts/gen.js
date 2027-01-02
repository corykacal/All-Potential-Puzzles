const G=require("/home/user/work/lantern/final/logic/lantern_c.js"),fs=require("fs");
const dir="/home/user/work/lantern/final/logic/layouts/",out="/tmp/w_starts/boards/";fs.mkdirSync(out,{recursive:true});
const lv=+process.argv[2],name=["easy","medium","hard","expert"][lv];let got=0,t=Date.now();
for(let s=1;got<20;s++){const f="seed"+s+"_"+name+".json";if(fs.existsSync(dir+f))continue;got++;if(fs.existsSync(out+f))continue;const L=G.generate(s,lv);fs.writeFileSync(out+f,JSON.stringify({...L,report:G.report(L)}));}
console.log(name,got,(Date.now()-t)/1000);
