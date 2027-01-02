// A small print that shows which gap a printer needs. See guides/print_fit.md.
//
//   node lab/fit_test.js OUT.stl
//
// Three parts on one plate: a gauge, a square tile and a round peg. The gauge
// has one square window and one round hole for each gap in `gaps`. Both are
// larger than the tile and the peg by that gap on every side. The number in
// front of each pair is the gap in hundredths of a millimetre.
"use strict";
const path=require("node:path"),fs=require("node:fs");
for (const f of ["geometry","solid"]) require(path.join(__dirname,"../docs",f+".js"));
const G=PuzzleGeometry,S=PuzzleSolid;

const gaps=[.1,.15,.2,.25,.3,.4,.5];
const size={tile:14,tileHigh:9,peg:6,pegHigh:8,head:11,headHigh:2.4,gauge:5,wall:3,bevel:.4,groove:.6};

// Digits drawn as strokes on a 2.6 by 5 mm frame, like a pocket calculator.
const ends={a:[0,5,2.6,5],b:[2.6,5,2.6,2.5],c:[2.6,2.5,2.6,0],d:[0,0,2.6,0],e:[0,0,0,2.5],f:[0,2.5,0,5],g:[0,2.5,2.6,2.5]};
const lit={0:"abcdef",1:"bc",2:"abged",3:"abgcd",4:"fgbc",5:"afgcd"};
function number(text,x,y) {
  const lines=[...text].flatMap((n,i)=>[...lit[n]].map(k=>{
    const [a,b,c,d]=ends[k],s=x-3.4+4.2*i;
    return [[a+s,b+y],[c+s,d+y]];
  }));
  return S.stroke(lines,.8,16);
}

function fitTest() {
  const {tile,tileHigh,peg,pegHigh,head,headHigh,gauge,wall,bevel,groove}=size;
  const step=tile+2*gaps.at(-1)+wall, wide=gaps.length*step+wall;
  const rowPeg=11, rowTile=rowPeg+peg/2+wall+1+tile/2, deep=rowTile+tile/2+1+wall;
  const at=gaps.map((gap,i)=>({gap,x:wall/2+step*(i+.5)}));
  const plate=S.rect(0,0,wide,deep), h=tile/2;
  const holes=S.union(...at.flatMap(({gap,x})=>[
    S.rect(x-h-gap,rowTile-h-gap,x+h+gap,rowTile+h+gap),S.disc(x,rowPeg,peg/2+gap,96)]));
  const body=S.difference(plate,holes);
  const digits=S.union(...at.map(({gap,x})=>number(String(Math.round(gap*100)),x,1.6)));
  const top=S.difference(body,digits);
  const frame=S.stack([
    {region:body,z0:0,z1:gauge-groove,c0:bevel},
    {region:top,z0:gauge-groove,z1:gauge,c1:bevel,rim:body}]);
  const square=S.stack([{region:S.rect(-h,-h,h,h),z0:0,z1:tileHigh,c0:bevel,c1:bevel}]);
  const pin=S.stack([
    {region:S.disc(0,0,head/2,96),z0:0,z1:headHigh,c0:bevel},
    {region:S.disc(0,0,peg/2,96),z0:headHigh,z1:headHigh+pegHigh,c1:bevel}]);
  const parts=[G.part("Gauge",frame,"#d8d2c4",[0,0,0]),G.part("Tile",square,"#c8553d",[0,0,0]),
    G.part("Peg",pin,"#3d6f8e",[0,0,0])];
  return {parts:G.plate(parts),at:at.map(a=>({...a,tile:rowTile,peg:rowPeg})),size};
}

module.exports={fitTest,gaps,size};
if (require.main===module) {
  const out=process.argv[2];
  if (!out) { console.error("Name the file to write, for example: node lab/fit_test.js fit_test.stl"); process.exit(1); }
  const {parts}=fitTest();
  fs.writeFileSync(out,Buffer.from(G.stl(parts)));
  const {hi}=G.bounds(parts.flatMap(p=>p.v));
  console.log("Wrote "+out+". It needs "+hi.slice(0,2).map(Math.ceil).join(" x ")+" mm on the plate.");
}
