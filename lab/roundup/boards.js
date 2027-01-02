// Roundup levels. node boards.js           the table of all four levels
//                 node boards.js 3        the cards of level 3, as text
//                 node boards.js 3 17     level 3 from seed 17, with its shortest solution
// A level uses only the bars of one printed set, and every bar clips straight into the rim.
"use strict";
const{F,R,GO,NAMES,MIDDLE,points,fits,rules,solve,show}=require("./rules.js");
const SET=[0,3,2,2];            // how many bars of 1, 2 and 3 cells are printed
// Number of ducks, the lowest number of steps the shortest solution may have, how much that limit rises over
// five seeds in a row, the highest number of steps, and the most bars.
const LEVELS=[null,{ducks:1,least:3,rise:0,most:7,bars:3},{ducks:2,least:6,rise:1,most:11,bars:4},{ducks:3,least:9,rise:2,most:20,bars:5},{ducks:4,least:16,rise:2,most:40,bars:5}];
function random(seed){let a=seed|0;return()=>{a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
const enough=bars=>[1,2,3].every(n=>bars.filter(b=>b[2]==n).length<=SET[n]);
// One board for a seed and a level. Boards where the player can get stuck are thrown away.
function level(seed,number){
  const want=LEVELS[number],rnd=random(seed*1009+number*9176),pick=n=>rnd()*n|0,least=want.least+(seed-1)%5*want.rise;
  for(let tries=1;;tries++){
    const bars=[],ducks=[],count=1+pick(want.bars);
    for(let t=0;t<40&&bars.length<count;t++){const more=[...bars,[pick(4),1+pick(F-1),1+pick(F-1)]];if(enough(more)&&fits(more))bars.push(more.at(-1));}
    while(ducks.length<want.ducks){const d=[pick(F),pick(F)];if(!ducks.some(e=>e[0]==d[0]&&e[1]==d[1]))ducks.push(d);}
    const board={bars,ducks,fence:number==1?[pick(R),pick(R)]:MIDDLE},first=solve(board).steps;
    if(first<least||first>want.most)continue;
    // leave out a bar that changes neither the length nor the safety of the board
    for(let i=bars.length;i--;){const less={...board,bars:board.bars.filter((_,j)=>j!=i)};if(less.bars.length&&solve(less).steps==first&&!solve(less,true).dead)board.bars=less.bars;}
    const r=solve(board,true);
    if(!r.dead)return{...board,tries,r};
  }
}
// The same text for a board and its turned and mirrored copies.
function shape(board){
  let best="";
  for(let n=0;n<8;n++){
    const turn=(x,y,m)=>{if(n&4)x=m-x;for(let i=n&3;i--;)[x,y]=[m-y,x];return x+""+y;};
    const text=[board.bars.map(b=>points(b).map(([x,y])=>turn(x,y,F)).join("-")).sort(),board.ducks.map(([x,y])=>turn(x,y,F-1)).sort(),turn(...board.fence,R-1)].join("|");
    if(text>best)best=text;}
  return best;
}
// The first `count` different boards of a level, each with its seed, easiest first.
function boards(number,count=20){
  const seen=new Set(),all=[];
  for(let seed=1;all.length<count;seed++){const b=level(seed,number),s=shape(b);if(!seen.has(s)){seen.add(s);all.push({seed,...b});}}
  return all.sort((a,b)=>a.r.steps-b.r.steps||a.seed-b.seed);
}
const word=path=>path.map(d=>NAMES[d]).join("");
if(require.main===module){
  const[number,seed]=process.argv.slice(2).map(Number),T=Date.now();
  const card=(b,s)=>`seed ${s}: ${b.r.steps} steps, bars ${b.bars.map(x=>"top right bottom left".split(" ")[x[0]]+" "+x[1]+" length "+x[2]).join(", ")}\n${show(b)}`;
  if(seed){const b=level(seed,number);console.log(card(b,seed)+"\nshortest solution "+word(b.r.path));}
  else if(number)for(const b of boards(number))console.log(card(b,b.seed)+"\n");
  else{console.log("level ducks boards | steps least middle most | turns middle | wrong turns middle | places middle | dead ends | random play wins in 200 steps: least middle most");
    for(let n=1;n<5;n++){const all=boards(n),mid=f=>all.map(f).sort((a,b)=>a-b)[all.length>>1],luck=all.map(b=>b.r.luck(200)).sort((a,b)=>a-b),pc=x=>+(100*x).toPrecision(2)+"%";
      console.log(n,LEVELS[n].ducks,all.length,"|",all[0].r.steps,mid(b=>b.r.steps),all.at(-1).r.steps,"|",mid(b=>b.r.turns),"|",mid(b=>b.r.tempting),"|",mid(b=>b.r.places),"|",all.reduce((s,b)=>s+b.r.dead,0),"|",pc(luck[0]),pc(luck[10]),pc(luck.at(-1)),"| seeds",all.map(b=>b.seed+":"+b.r.steps).join(" "),`(${((Date.now()-T)/1000).toFixed(1)} s)`);}}
}
module.exports={SET,LEVELS,level,boards,shape,enough,word,random};
