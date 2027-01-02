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
require("./docs/play-steps.js");
global.document={
  createElement:()=>({append(...nodes){this.children=nodes;},getContext:()=>({measureText:s=>({width:s.length*52})})})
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
      svg.caption=f.children.at(-1).textContent;
      svg.children=[...body.matchAll(/<(\w+)([^>]*?)(?:\/>|>([^<]*)<\/text>)/g)].map(a=>node(...a.slice(1)));
      boards.push(svg);
    },
    querySelectorAll:selector=>selector==="svg"?boards:[]
  };
  PuzzleDiagrams(r,holder);
  return holder;
}
function verifyOffsets(data) {
  assert.equal(data.indexOf("xref\n"),Number(data.match(/startxref\n(\d+)/)[1]));
  for (const [i,offset] of [...data.matchAll(/^(\d{10}) 00000 n /gm)].entries())
    assert.ok(data.slice(Number(offset[1])).startsWith((i+1)+" 0 obj"));
  const [,length,body]=data.match(/\/Length (\d+) >>\nstream\n([^]*?)endstream/);
  assert.equal(body.length,Number(length));
}
async function check(family,form,overrides,level=1,legacy=false) {
  const r=PuzzleLab.generate(family,level,1,42,overrides,"none",form,legacy);
  if (family==="roll" || family==="tilt") assert.equal(!!r.layout.generated,!legacy);
  if (["blackout","tilt","loop","quilt"].includes(family) || family==="roll" && !legacy) for (const key of ["path","walkthrough"])
    Object.defineProperty(r,key,{get(){throw Error(family+" example read the solution");}});
  const diagrams=diagramsFor(r);
  r.solution="Spoiler";
  const bytes=await challengePDF(r,{diagrams,hardware:"Kit (A)",challenge:"Keep these pieces for your next challenge."});
  const data=Buffer.from(bytes).toString("latin1");
  assert.ok(data.startsWith("%PDF-1.4") && data.endsWith("%%EOF\n"));
  assert.doesNotMatch(data,/NaN|undefined|Spoiler|Infinity/);
  for (const label of ["CHALLENGE SHEET","START","WIN","HOW TO PLAY","Kit \\050A\\051"]) assert.ok(data.includes(label));
  assert.equal(playSteps(r).length,4);
  const play=data.split("(HOW TO PLAY)")[1].split("endstream")[0];
  for (let i=1;i<=4;i++) assert.ok(play.includes("("+i+") Tj ET"));
  const settingsY=Number(data.match(/36 ([\d.]+) Tm \(CHALLENGE SETTINGS\)/)[1]);
  for (const [,y] of play.matchAll(/ ([\d.]+) Tm /g)) assert.ok(Number(y)<settingsY-10,"Steps must fit on the page");
  if (form==="posts") {
    assert.match(data,/Breakwater  \/  Posts/);
    assert.match(data,/V-notch/);
    assert.doesNotMatch(data,/\b(?:lid|canopy)\b/i);
    assert.equal((data.match(/2 w [\d.]+ [\d.]+ m [\d.]+ [\d.]+ l [\d.]+ [\d.]+ l S/g)||[]).length,2);
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
    const {n,start,goal}=r.layout;
    const drawings=data.split("\nq ").slice(1).map(x=>x.split("\nQ\n")[0]);
    for (const [i,state] of [start,goal].entries()) {
      const index=state.indexOf("."), x=index%n, y=Math.floor(index/n);
      assert.ok(data.includes("Dot at row "+(y+1)+", column "+(x+1)+"."));
      // The inner disk begins its vector path at the dot's rightmost edge.
      assert.ok(drawings[i].includes(Number((x+.78).toFixed(4))+" "+(y+.5)+" m "));
      assert.equal(drawings[i].includes("0.1 w"),r.recipe.params.mode==="Fixed dot");
      // Recover the board using only vector rectangles and the printed dot.
      // No colors, part identifiers or poses should be needed after a spill.
      const grid=Array(n*n).fill("?");
      grid[index]=".";
      for (const rect of drawings[i].matchAll(/^([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) re$/gm)) {
        const [a,b,w,h]=rect.slice(1).map(Math.round);
        if (w+h!==3) continue;
        const j=b*n+a;
        grid[j]=w===2?"H":"V";
        grid[j+(w===2?1:n)]=w===2?"h":"v";
      }
      assert.equal(grid.join(""),state);
    }
  }
  if (family==="tilt") {
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
    assert.match(data,/Seed 42/);
    assert.match(data,legacy?/Rings are targets/:/All four flags are hidden/);
    const {rooms,start,goal}=r.layout, {pitch:p}=r.recipe.params;
    const n=rooms[0].length, mid=(2*n*p+9)/2;
    const drawings=data.split("\nq ").slice(1).map(s=>s.split("\nQ\n")[0]);
    assert.equal(drawings.length,2);
    for (const [i,state] of [start,goal].entries()) {
      const diagram=drawings[i];
      assert.ok(diagram.includes((mid-5)+" 0 m\n"+mid+" 3 l\n"+(mid+5)+" 0 l"));
      // Reconstruct the open lanes and all circle centers without using
      // colors. Each PDF circle starts at its right edge, then curves down.
      const circles=[...diagram.matchAll(/^([\d.]+) ([\d.]+) m (?:[\d.]+ ){4}([\d.]+) [\d.]+ c/gm)]
        .map(([,right,y,x])=>[Number(x),Number(y),+(right-x).toFixed(4)]);
      const expected=[];
      rooms.forEach((room,k)=>{
        const x=3+(k%2)*(n*p+3), y=3+Math.floor(k/2)*(n*p+3);
        const center=cell=>[x+(cell%n+.5)*p,y+(Math.floor(cell/n)+.5)*p];
        for (let j=0;j<n*n;j++) {
          const col=j%n, row=Math.floor(j/n);
          const square=[x+col*p,y+row*p,p,p,"re"].join(" ");
          assert.equal(diagram.includes("\n"+square+"\n"),room[row][col]===".");
        }
        if (i===(legacy?0:1)) for (const radius of [.3*p,.3*p-1.5])
          expected.push([...center(legacy?goal[k]:start[k]),+radius.toFixed(4)]);
        if (!legacy) {
          const [u,v]=center(goal[k]);
          const flag=TiltMesh.flag.map(([dx,dy],j)=>[u+p*dx,v+p*dy,j?"l":"m"].join(" ")).join("\n");
          assert.equal(diagram.includes(flag),!i);
        }
        expected.push([...center(state[k]),+(.4*p).toFixed(4)]);
      });
      assert.deepEqual(circles,expected);
    }
  } else if (family==="quilt") {
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
    assert.match(data,/Seed 42/);
    const drawings=data.split("\nq ").slice(1).map(s=>s.split("\nQ\n")[0]);
    assert.equal(drawings.length,2);
    const {rows,cols,goal}=r.layout;
    assert.ok(data.includes(r.difficulty.value+" sweeps"));
    for (const [index,drawing] of drawings.entries()) {
      assert.ok(drawing.includes(index?"(Column flip)":"(Row flip)"));
      // Recover the notch in each printed outline without color or the
      // original order of the tiles. Check both example flips separately.
      const found=new Map(), examples=[];
      let rim=false;
      for (const [,path] of drawing.matchAll(/^((?:[\d.]+ [\d.]+ [ml]\n)+)h\nf/gm)) {
        const points=path.trim().split("\n").map(s=>s.split(" ").slice(0,2).map(Number));
        const xs=points.map(([x])=>x), ys=points.map(([,y])=>y);
        const x=Math.min(...xs), y=Math.min(...ys);
        const w=Math.max(...xs)-x, h=Math.max(...ys)-y;
        if (points.length===3) {
          assert.ok(y===0 && x+w/2===200 && h>0);
          rim=true;
          continue;
        }
        if (Math.abs(w-h)>.01) continue; // Arrow
        const corners=points.map(([u,v])=>[Math.round(100*(u-x)/w)-50,Math.round(100*(v-y)/h)-50]);
        const nick=corners.filter(([u,v])=>Math.abs(u)<50 && Math.abs(v)<50);
        assert.equal(nick.length,1);
        if (y>300) {examples.push(nick[0]);continue;}
        const col=Math.round((x+w/2-200)/100+(cols-1)/2), row=Math.round((y+h/2-50)/100);
        found.set(row*cols+col,nick[0]);
      }
      assert.ok(rim);
      assert.equal(found.size,rows*cols);
      for (let j=0;j<rows*cols;j++)
        assert.deepEqual(found.get(j),index && (goal&(1<<j))?[25,30]:[-25,-30]);
      assert.deepEqual(examples,[[-25,-30],index?[30,25]:[-25,30]]);
      const axes=[...drawing.matchAll(/([\d.]+) ([\d.]+) m\n([\d.]+) ([\d.]+) l\nS/g)];
      assert.ok(axes.length>1);
      for (const [,x,y,u,v] of axes) assert.equal(y-v,index?u-x:0);
    }
  } else if (family==="loop") {
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
    const drawings=data.split("\nq ").slice(1).map(s=>s.split("\nQ\n")[0]);
    assert.equal(drawings.length,2);
    const {start,goal,crossing,active}=r.layout;
    for (const [index,state] of [start,goal].entries()) {
      // Follow the actual PDF lines. Each port must join two strokes,
      // with all ports on one circuit. A bridge has no middle junction.
      const drawing=drawings[index], links=new Map();
      for (const [,path] of drawing.matchAll(/ RG 9 w\n1 j\n1 J\n((?:[\d.]+ [\d.]+ [ml]\n)+)S/g)) {
        const ends=path.trim().split("\n").map(s=>s.slice(0,-2));
        const a=ends[0], b=ends.at(-1);
        for (const p of [a,b]) {
          if (!links.has(p)) links.set(p,[]);
          links.get(p).push(p===a?b:a);
        }
      }
      assert.equal(links.size,31);
      assert.ok(links.get("82 82").includes(r.layout.shift?"32 132":"182 82"));
      const seen=new Set([links.keys().next().value]);
      for (const p of seen) {
        assert.equal(links.get(p).length,2);
        for (const q of links.get(p)) seen.add(q);
      }
      assert.equal(seen.size,links.size);
      for (let i=0;i<12;i++) {
        const x=82+i%4*100, y=132+Math.floor(i/4)*100, bit=1<<i;
        const sign=state&bit?-1:1;
        const north=links.get(x+" "+(y-50));
        assert.ok(north.includes(crossing&bit?x+" "+(y+50):(x+50*sign)+" "+y));
        const overpass=(x-19)+" "+y+" m\n"+(x+19)+" "+y+" l";
        assert.equal(drawing.includes(overpass),!!(crossing&bit));
        if (!(active&bit)) continue;
        const dotX=x+(start&bit?-35.5:35.5), poleX=x+(goal&bit?35.5:-35.5)-6.5;
        assert.ok(drawing.includes("\n"+(dotX+6.5)+" "+(y+35.5)+" m "));
        assert.equal(drawing.includes("\n"+poleX+" "+(y-27.5)+" m\n"),!!((start^goal)&bit));
        assert.ok(drawing.includes((x-16.25*sign)+" "+(y-16.25)+" m\n"+(x+16.25*sign)+" "+(y+16.25)+" l"));
      }
    }
  } else if (family==="blackout") {
    const {side:n}=r.recipe.params;
    const boards=diagrams.querySelectorAll("svg");
    assert.equal(boards.length,2);
    assert.match(boards[0].caption,/^Start .*tray/);
    assert.match(boards[1].caption,/^Win .*straight path/);
    await assert.rejects(challengePDF(r),/sightline diagrams/);
    const drawings=data.split("\nq ").slice(1).map(s=>s.split("\nQ\n")[0]);
    assert.equal(drawings.length,2);
    // Each plate is a filled square followed by smaller white squares.
    // Recover their grid positions from the PDF rather than the source SVG.
    const masks=[];
    let plate;
    for (const row of drawings[0].matchAll(/^([-.\d]+) ([-.\d]+) ([.\d]+) ([.\d]+) re$/gm)) {
      const [x,y,w,h]=row.slice(1).map(Number);
      assert.equal(w,h);
      if (w>1) {plate={x,y,pitch:w/(n+1)};continue;}
      if (!plate.mask) {
        plate.mask=Array(n*n).fill("0");
        masks.push(plate.mask);
      }
      const col=Math.round((x+w/2-plate.x)/plate.pitch)-1;
      const line=Math.round((y+h/2-plate.y)/plate.pitch)-1;
      assert.ok(col>=0 && col<n && line>=0 && line<n);
      plate.mask[line*n+col]="1";
    }
    assert.deepEqual(masks.map(cells=>cells.join("")),r.layout.masks);
    const labels=Array.from(drawings[0].matchAll(/\((\d+)\) Tj ET/g),m=>Number(m[1]));
    assert.deepEqual(labels,r.layout.masks.slice(1).map(mask=>mask.split("1").length-1));
    assert.match(drawings[1],/\(Open\)[^]*\(Blocked\)/);
  } else if (family==="roll" && !legacy) {
    await assert.rejects(challengePDF(r),/both Start and Win diagrams/);
    assert.doesNotMatch(data,/FRONT|notches|facing you/);
    const {side,from,to,edges}=r.layout;
    const drawings=data.split("\nq ").slice(1).map(x=>x.split("\nQ\n")[0]);
    assert.equal(drawings.length,2);
    for (const [i,drawing] of drawings.entries()) {
      const up=i?6:1;
      assert.ok(data.includes("TOP "+up));
      const boards=diagrams.querySelectorAll("svg");
      assert.equal(boards[i].caption,(i?"Win":"Start")+" · "+up+" on top");
      // Recover the bridge graph, die position and pip counts using the
      // printed shapes alone. The die spans an entire square.
      const links=new Set(), dice=[], counts=new Map();
      for (const rect of drawing.matchAll(/^([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) re$/gm)) {
        const [x,y,w,h]=rect.slice(1).map(Number);
        const at=Math.floor(x)+side*Math.floor(y);
        if (w===1 && h===1) dice.push(at);
        if (w>1 && h<1) links.add(at+","+(at+1));
        if (h>1 && w<1) links.add(at+","+(at+side));
      }
      for (const [,x,y] of drawing.matchAll(/^([\d.]+) ([\d.]+) m .* c$/gm)) {
        const at=Math.floor(x)+side*Math.floor(y);
        counts.set(at,(counts.get(at)||0)+1);
      }
      assert.deepEqual(links,new Set(edges.map(([a,b])=>[Math.min(a,b),Math.max(a,b)].join())));
      assert.deepEqual(dice,[i?to:from]);
      assert.deepEqual(counts,new Map([[from,1],[to,6]]));
    }
  } else if (family==="roll") {
    const boards=diagrams.querySelectorAll("svg");
    assert.equal(boards.length,2);
    const drawings=data.split("\nq ").slice(1).map(x=>x.split("\nQ\n")[0]);
    for (const [i,[east,north,up]] of [r.layout.start,r.layout.goal].entries()) {
      const countText="Top "+up+" · Front "+(7-north);
      assert.equal(boards[i].caption,(i?"Win · Three notches":"Start · One notch")+" · "+countText);
      assert.ok(boards[i].getAttribute("aria-label").endsWith(countText+" · Right "+east));
      assert.ok(data.includes("TOP "+up+"    FRONT "+(7-north)));
      // Read the PDF shapes without labels. Each outlined face is a quad,
      // then each projected pip on it is a separate filled polygon.
      const counts=[];
      for (const line of drawings[i].split("\n")) {
        if (line==="B") counts.push(0);
        if (line==="f") counts[counts.length-1]++;
      }
      assert.deepEqual(counts,[up,7-north,east]);
    }
  } else if (r.diagrams?.length) {
    assert.equal(diagrams.querySelectorAll("svg").length,2);
    assert.equal((data.match(/\nQ\n/g)||[]).length,2);
    assert.ok(data.includes("re\nf"));
  }
  verifyOffsets(data);
  return bytes;
}
async function pictures() {
  const r=PuzzleLab.generate("dials",1,1,42,{},"none");
  // Stub just canvas encoding. Include NUL, line breaks and non-ASCII octets
  // to exercise the binary stream lengths and cross-reference offsets.
  const pair=["Start · Closed slots","Goal · Free pin"].map((caption,i)=>({
    width:960,height:720,parentElement:{querySelector:()=>({textContent:caption})},
    toDataURL:type=>"data:"+type+";base64,"+btoa("\xff\xd8\xff\0\n"+i+"\xff\xd9")
  }));
  const diagrams={querySelectorAll:key=>key==="canvas.playPicture"?pair:[]};
  const data=Buffer.from(await challengePDF(r,{diagrams})).toString("latin1");
  verifyOffsets(data);
  for (let i=0;i<2;i++) {
    assert.ok(data.includes("/Pic"+i+" Do Q"));
    assert.ok(data.includes("/DCTDecode /Length 8 >>\nstream\n\xff\xd8\xff\0\n"+i+"\xff\xd9\nendstream"));
  }
  assert.ok(data.includes("Closed slots") && data.includes("Free pin"));
  pair[1].toDataURL=()=>{throw Error("Blocked canvas");};
  const fallback=Buffer.from(await challengePDF(r,{diagrams})).toString("latin1");
  assert.ok(!fallback.includes("/DCTDecode") && fallback.includes("HOW TO PLAY"));
  verifyOffsets(fallback);
}
// Confirm the generated pose, the visible pip polygons and the spoken
// orientation agree at every attitude of the die, across print sizes.
function rollPoses() {
  const poses=new Set();
  for (let seed=0;seed<120 && poses.size<24;seed++) {
    const r=PuzzleLab.generate("roll",seed%4,seed%3,seed,{},"none",undefined,true);
    const boards=diagramsFor(r).querySelectorAll("svg");
    for (const [i,state] of [r.layout.start,r.layout.goal].entries()) {
      poses.add(state.join());
      const [east,north,up]=state, counts=[];
      for (const shape of boards[i].children) {
        if (shape.getAttribute("stroke")) counts.push(0);
        else counts[counts.length-1]++;
      }
      assert.deepEqual(counts,[up,7-north,east]);
      assert.ok(r.walkthrough.at(i?-1:0).caption.includes(up+" on top and "+(7-north)+" facing you"));
    }
  }
  assert.equal(poses.size,24);
}
(async()=>{
  const jobs=[["ferry","corners"],["ferry","grips"],["ferry","gate",{kit:"Generated"}],
    ["sliders"],["breakwater","posts"],["breakwater","posts",{board:"13 × 13"}],
    ["dials"],["relay"],["blocks"],["roll"],["tilt"],["loop"],["loop",undefined,{bridges:2}]];
  for (const family of ["toggles","comb"]) if (PuzzleLab.engines[family]) jobs.push([family]);
  jobs.push(["toggles",undefined,{rule:"Shell"}]);
  jobs.push(["snake"],["snake",undefined,{shape:"Giraffe"}],["snake",undefined,{shape:"Chair"}]);
  jobs.push(["breakwater","posts",{mode:"Moving dot"}]);
  for (const [side,count] of [[5,3],[6,4],[8,5]]) jobs.push(["blackout",undefined,{side,count}]);
  for (const cols of [3,4]) for (const sweeps of ["Single","Neighbors"]) jobs.push(["quilt",undefined,{cols,sweeps}]);
  for (const [family,form,params] of jobs)
    for (const level of [0,1,2,3]) await check(family,form,params,level);
  for (const family of ["roll","tilt"]) await check(family,undefined,{},1,true);
  await pictures();
  rollPoses();
  console.log((jobs.length*4+2)+" printable challenge sheets, all 24 legacy Roll orientations, pictures and text fallback checked.");
})();
