// No files, graphics dependencies or network. Exercise the browser's actual
// diagram markup using the small DOM surface needed by the PDF exporter.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  require("./docs/"+file);
}
require("./docs/diagrams.js");
require("./docs/challenge-pdf.js");
global.document={
  createElement:()=>({append(){},getContext:()=>({measureText:s=>({width:s.length*52})})})
};
function diagramsFor(r) {
  const boards=[];
  function node(tag,attrs,content="") {
    const fields=Object.fromEntries([...attrs.matchAll(/([\w-]+)="([^"]*)"/g)].map(([,key,val])=>[key,val]));
    return {localName:tag,textContent:content,getAttribute:k=>fields[k]??null};
  }
  const holder={
    replaceChildren(){boards.length=0;},
    append(f) {
      if (!f.innerHTML) return;
      const [,attr,body]=f.innerHTML.match(/^<svg(.*?)>(.*)<\/svg>$/);
      const svg=node("svg",attr);
      svg.children=[...body.matchAll(/<(\w+)([^>]*?)(?:\/>|>([^<]*)<\/text>)/g)].map(a=>node(...a.slice(1)));
      boards.push(svg);
    },
    querySelectorAll:()=>boards
  };
  PuzzleDiagrams(r,holder);
  return holder;
}
async function check(family,form,overrides) {
  const r=PuzzleLab.generate(family,1,1,42,overrides,"none",form);
  const diagrams=diagramsFor(r);
  r.solution="Spoiler";
  const bytes=await challengePDF(r,{diagrams,hardware:"Kit (A)",challenge:"Keep these pieces for your next challenge."});
  const data=new TextDecoder().decode(bytes);
  assert.ok(data.startsWith("%PDF-1.4") && data.endsWith("%%EOF\n"));
  assert.doesNotMatch(data,/NaN|undefined|Spoiler|Infinity/);
  for (const label of ["CHALLENGE SHEET","START","WIN","HOW TO PLAY","Kit \\050A\\051"]) assert.ok(data.includes(label));
  if (form==="posts") {
    assert.match(data,/Breakwater  \/  Posts/);
    assert.match(data,/V-notch/);
    assert.doesNotMatch(data,/\b(?:lid|canopy)\b/i);
    assert.equal((data.match(/2 w [\d.]+ [\d.]+ m [\d.]+ [\d.]+ l [\d.]+ [\d.]+ l S/g)||[]).length,2);
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
  }
  if (r.diagrams?.length) {
    assert.equal(diagrams.querySelectorAll().length,2);
    assert.equal((data.match(/\nQ\n/g)||[]).length,2);
    assert.ok(data.includes("re\nf"));
  }
  assert.equal(data.indexOf("xref\n"),Number(data.match(/startxref\n(\d+)/)[1]));
  for (const [i,offset] of [...data.matchAll(/^(\d{10}) 00000 n /gm)].entries())
    assert.ok(data.slice(Number(offset[1])).startsWith((i+1)+" 0 obj"));
  const [,length,body]=data.match(/\/Length (\d+) >>\nstream\n([^]*?)endstream/);
  assert.equal(body.length,Number(length));
  return bytes;
}
(async()=>{
  const jobs=[["ferry","corners"],["ferry","grips"],["ferry","gate",{kit:"Generated"}],
    ["sliders"],["breakwater","posts"],["breakwater","posts",{board:"13 × 13"}],
    ["dials"],["relay"],["blocks"]];
  for (const family of ["toggles","comb"]) if (PuzzleLab.engines[family]) jobs.push([family]);
  jobs.push(["toggles",undefined,{rule:"Shell"}]);
  jobs.push(["breakwater","posts",{mode:"Moving dot"}]);
  for (const job of jobs) await check(...job);
  console.log(jobs.length+" printable challenge sheets checked.");
})();
