// Who touches whom in, round dials out that touch in exactly that way.
//
//   node lab/manifest/dials.js A-B B-C C-A ... [--width MM] [--svg FILE.svg]
//   node lab/manifest/dials.js A-B B-C C-A ... --ball [--radius MM]
//
// Each pair names two dials that must touch. All other pairs stay apart. In the
// plane it prints the centre and radius of every dial. With --ball the dials are
// caps of a ball, each given by the direction of its middle and its half angle.
// Any web that can be drawn without crossings works. web.js does the work.
"use strict";
const W=require("./web.js");
function layout(pairs,{ball=false,width=100}={}) {
  const edges=pairs.map(p=>{ const m=p.match(/^(\w+)-(\w+)$/); if (!m) throw Error("Cannot read the pair \""+p+"\". Write it like A-B"); return [m[1],m[2]]; });
  const seen=new Set(); for (const e of edges) { const k=[...e].sort().join("-"); if (seen.has(k)) throw Error(k+" appears twice"); seen.add(k); }
  const names=[...new Set(edges.flat())]; if (names.length<3) throw Error("Give at least three dials");
  const web=W.fromEdges(names,edges);
  if (ball) { const b=W.ball(web); return {names,web,caps:b.sites.map(s=>({axis:s.axis,angle:s.size*360/W.TAU}))}; }
  const t=W.tray(web).sites,lo=[0,1].map(a=>Math.min(...t.map(s=>s.at[a]-s.size))),hi=[0,1].map(a=>Math.max(...t.map(s=>s.at[a]+s.size))),k=width/(hi[0]-lo[0]);
  return {names,web,size:[width,(hi[1]-lo[1])*k],discs:t.map(s=>({x:(s.at[0]-lo[0])*k,y:(s.at[1]-lo[1])*k,r:s.size*k}))};
}
function svg({names,size,discs}) {
  const f=v=>v.toFixed(3),[w,h]=size;
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${f(w)}mm" height="${f(h)}mm" viewBox="0 0 ${f(w)} ${f(h)}">\n`+discs.map((d,i)=>`<circle cx="${f(d.x)}" cy="${f(h-d.y)}" r="${f(d.r)}" fill="none" stroke="black" stroke-width=".3"/><text x="${f(d.x)}" y="${f(h-d.y)}" font-size="${f(d.r/2)}" text-anchor="middle" dominant-baseline="central">${names[i]}</text>`).join("\n")+"\n</svg>\n";
}
module.exports={layout,svg};
if (require.main===module) {
  const args=process.argv.slice(2),pairs=[],o={}; for (let i=0;i<args.length;i++) if (args[i]==="--ball") o.ball=true; else if (args[i].startsWith("--")) { o[args[i].slice(2)]=args[i+1]; i++; } else pairs.push(args[i]);
  if (!pairs.length) { console.log("node lab/manifest/dials.js A-B B-C C-A ... [--width MM] [--svg FILE.svg] [--ball [--radius MM]]"); process.exit(1); }
  try {
    const l=layout(pairs,{ball:o.ball,width:+(o.width||100)}),f=v=>v.toFixed(2).padStart(8);
    if (o.ball) { const r=+(o.radius||40); console.log("dial   direction from the middle     half angle   rim radius in mm"); l.caps.forEach((c,i)=>console.log(l.names[i].padEnd(5)+c.axis.map(f).join("")+f(c.angle)+"       "+f(r*Math.sin(c.angle*Math.PI/180)))); }
    else { console.log("dial       x       y  radius   in mm, plate "+l.size.map(v=>v.toFixed(0)).join(" x ")); l.discs.forEach((d,i)=>console.log(l.names[i].padEnd(5)+f(d.x)+f(d.y)+f(d.r))); if (o.svg) { require("fs").writeFileSync(o.svg,svg(l)); console.log(o.svg); } }
  } catch (e) { console.error(e.message); process.exit(1); }
}
