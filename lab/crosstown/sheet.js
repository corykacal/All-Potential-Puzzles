// Writes the layouts one set of tiles can make, as a page to print.
//   node lab/crosstown/sheet.js [seed] [--level N] [--size N] [--out FILE]
"use strict";
const fs=require("node:fs"),path=require("node:path");
const {load,arguments:args}=require("../engine/load.js"),o=args([__dirname,...process.argv.slice(2)]);
const {layout:l}=load(__dirname,o).result,{bars:k,cells:n}=l,w=46,gap=6;
function tile([t,q],r,c) {
  const u=w/n,x=c*(w+gap),y=(k-1-r)*(w+gap),m=l.tiles[t],out=[`<rect width="${w}" height="${w}" rx="2"/>`];
  for (let i=0;i<n*n;i++) { const X=i%n,Y=n-1-(i/n|0);
    if (m.right[i]==="1") out.push(`<path d="M${(X+1)*u} ${Y*u}v${u}"/>`);
    if (m.up[i]==="1") out.push(`<path d="M${X*u} ${Y*u}h${u}"/>`); }
  for (let i=0;i<=t;i++) out.push(`<circle cx="${w/2+(i-t/2)*4}" cy="-1.6" r="1.2"/>`);
  return `<g transform="translate(${x} ${y}) rotate(${-90*q} ${w/2} ${w/2})">${out.join("")}</g>`;
}
const side=k*(w+gap)+2,cards=l.cards.map((c,i)=>`<figure><svg viewBox="-4 -5 ${side+4} ${side+4}">${c.lay.map((x,j)=>tile(x,j/k|0,j%k)).join("")}</svg><figcaption>Puzzle ${i+1}<br>${c.pushes} pushes</figcaption></figure>`);
const html=`<!doctype html><meta charset="utf-8"><title>Crosstown layouts</title><style>body{font:16px sans-serif;margin:24px}main{display:grid;grid-template-columns:repeat(4,1fr);gap:20px}figure{margin:0;text-align:center;break-inside:avoid}rect{fill:#f5f1e6}rect,path{stroke:#28445f;stroke-width:2;fill-opacity:1;stroke-linecap:round}circle{fill:#dd7152}</style><h1>Crosstown</h1><p>Lay the tiles as drawn. The dots on a tile show which one it is and which way it lies. Then pull every bar out and bring all pegs to the stars.</p><main>${cards.join("")}</main>`;
const out=o.opt.out||path.join(__dirname,"sheet.html"); fs.writeFileSync(out,html); console.log(out);
