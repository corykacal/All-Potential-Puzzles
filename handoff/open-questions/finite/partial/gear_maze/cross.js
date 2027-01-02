// Random timings of generated mazes: hops by the generator's solver and by the one-step-at-a-time solver of its test.
const fs=require("fs"), {reduce,text}=require("./reduce.js"), G=GearMaze,{mod,unit}=G;
const src=fs.readFileSync((process.env.REPO||"app")+"/classics/gears/test.js","utf8"), i=src.indexOf("function brute("), j=src.indexOf('test("a second solver');
const brute=eval("("+src.slice(i,j).trim()+")");
const per=+process.argv[2], rand=PuzzleLab.random(5); let n=0,bn=0,bad=0;
for(const f of process.argv.slice(3)) for(const x of JSON.parse(fs.readFileSync(f))) for(let q=0;q<per;q++){
  let l=x.layout; l.gears.forEach((g,k)=>{ l=G.misplace(l,k,rand(g.t)); }); for(const g of l.gears) g.pockets.sort((a,b)=>a-b);
  const h=G.solve(l)?.hops??-1; if(q<2){ bn++; if((brute(l)??-1)!==h) bad++; }
  n++; console.log(x.level,x.seed,h,text(reduce(l))); }
console.error("timings",n,"also by brute",bn,"brute disagreements",bad);
