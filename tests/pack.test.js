"use strict";
// Run with node tests/pack.test.js. All archives stay in memory.
const assert = require("node:assert/strict");
const test = require("node:test");
const {crc32} = require("node:zlib");
for (const name of ["geometry","core","three-mf","dials"]) require("../docs/"+name+".js");
for (const name of ["session","aspect","cards","channel","facets","ghost"]) require("../maker/"+name+".js");
const families=KitSession.families;
require("../maker/pack.js");
const {arrange,bundle} = KitFiles;
const G = PuzzleGeometry;

// Walk the central directory, verify each local entry, then check its payload
// with Node's independent CRC implementation. Also used inside every 3MF.
function unzip(bytes) {
  assert.ok(bytes instanceof Uint8Array);
  const b = Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const end = b.length-22, count = b.readUInt16LE(end+10);
  assert.equal(b.readUInt32LE(end),0x06054b50);
  assert.equal(b.readUInt16LE(end+8),count);
  assert.equal(b.readUInt16LE(end+20),0);
  const files = new Map();
  let c = b.readUInt32LE(end+16), cursor = 0;
  assert.equal(c+b.readUInt32LE(end+12),end);
  for (let i=0; i<count; i++) {
    assert.equal(b.readUInt32LE(c),0x02014b50);
    const local = b.readUInt32LE(c+42), n = b.readUInt16LE(c+28);
    assert.equal(local,cursor);
    assert.equal(b.readUInt32LE(local),0x04034b50);
    assert.ok(b.subarray(c+6,c+32).equals(b.subarray(local+4,local+30)));
    assert.equal(b.readUInt16LE(c+10),0);
    assert.equal(b.readUInt16LE(c+30),0);
    assert.equal(b.readUInt16LE(c+32),0);
    const size = b.readUInt32LE(c+20);
    assert.equal(b.readUInt32LE(c+24),size);
    const path = b.toString("utf8",c+46,c+46+n);
    assert.equal(b.toString("utf8",local+30,local+30+n),path);
    assert.doesNotMatch(path,/^\/|\\|\.\./);
    assert.ok(!files.has(path));
    cursor = local+30+n+size;
    const data = b.subarray(local+30+n,cursor);
    assert.equal(crc32(data),b.readUInt32LE(c+16));
    files.set(path,data);
    c += 46+n;
  }
  assert.equal(cursor,b.readUInt32LE(end+16));
  assert.equal(c,end);
  return files;
}

function checkPlates(result,plates,bed) {
  assert.deepEqual(plates.flat().map(p=>p.name).sort(),result.parts.map(p=>p.name).sort());
  for (const plate of plates) {
    assert.ok(plate.length);
    const prior = [];
    for (const p of plate) {
      const {lo,hi} = G.bounds(p.v);
      assert.deepEqual(lo,p.origin);
      assert.equal(lo[2],0);
      assert.ok(p.volume>0);
      for (const axis of [0,1]) {
        assert.ok(lo[axis]>=3 && hi[axis]<=bed-3+1e-8);
      }
      for (const q of prior) {
        assert.ok([0,1].some(a=>q.lo[a]-hi[a]>=3-1e-8 || lo[a]-q.hi[a]>=3-1e-8));
      }
      prior.push({lo,hi});
    }
  }
}

function checkSTL(data,p) {
  assert.equal(data.readUInt32LE(80),p.f.length);
  assert.equal(data.length,84+50*p.f.length);
  const lo = G.bounds(p.v).lo;
  let pos = 84;
  for (const face of p.f) {
    const points = face.map(i=>p.v[i].map((v,j)=>Math.fround(v-lo[j])));
    for (const v of [G.normal(...points),...points]) {
      for (const x of v) {
        assert.equal(data.readFloatLE(pos),Math.fround(x));
        pos+=4;
      }
    }
    assert.equal(data.readUInt16LE(pos),0);
    pos+=2;
  }
}

for (const family of families) test("full export of "+family,()=>{
  const result = KitSession.generate(family);
  const before = JSON.stringify(result.parts);
  const bed = 220, plates = arrange(result,bed);
  checkPlates(result,plates,bed);
  const recipe = JSON.stringify(result.recipe), guide = "Fit check · 3 mm\n"+result.print;
  const bytes = bundle(result,plates,recipe,guide);
  const files = unzip(bytes);
  assert.equal(files.size,3+plates.length+result.parts.length);
  assert.equal(files.get("recipe.json").toString(),recipe);
  assert.equal(files.get("guide.txt").toString(),guide);
  assert.equal(files.get("solution.txt").toString(),result.solution);
  const stls = Array.from(files.keys()).filter(path=>path.endsWith(".stl"));
  assert.equal(stls.length,result.parts.length);
  result.parts.forEach((p,i)=>checkSTL(files.get(stls[i]),p));
  plates.forEach((plate,i)=>{
    const data = files.get("plate-"+String(i+1).padStart(2,"0")+".3mf");
    assert.ok(data.equals(puzzle3mf(plate)));
    const archive = unzip(data);
    assert.deepEqual([...archive.keys()],["[Content_Types].xml","_rels/.rels","3D/3dmodel.model"]);
    const xml = archive.get("3D/3dmodel.model").toString();
    assert.match(xml,/unit="millimeter"/);
    assert.equal(xml.match(/<object /g).length,plate.length);
    assert.equal(xml.match(/<item /g).length,plate.length);
  });
  assert.ok(Buffer.from(bytes).equals(bundle(result,arrange(result,bed),recipe,guide)));
  assert.ok(JSON.stringify(result.parts)===before);
});

test("exact edge fits, spillover and export errors",()=>{
  const cube = G.blocks([[0,0,0]],10,0);
  const parts = ["A","B","C","../pin","Ø & <tag>"].map(name=>({name,v:cube.v,f:cube.f}));
  const result = {parts,solution:"Done"};
  const plates = arrange(result,29);
  checkPlates(result,plates,29);
  assert.deepEqual(plates.map(p=>p.length),[4,1]);
  const data = bundle(result,plates,"{}","Test");
  const files = unzip(data);
  assert.equal(files.get("parts/01-A.stl").length,684);
  assert.match(unzip(files.get("plate-02.3mf")).get("3D/3dmodel.model").toString(),/Ø &amp; &lt;tag&gt;/);
  assert.equal(arrange(result,16).length,5);
  assert.throws(()=>arrange(result,15.99),/16 mm/);
  assert.throws(()=>arrange(result,NaN),/bed/);
  assert.throws(()=>arrange({parts:[]},29),/No printable/);
  assert.throws(()=>bundle(result,plates.slice(1),"{}","Test"),/Missing/);
  assert.throws(()=>bundle(result,[...plates,plates[1]],"{}","Test"),/repeated/);
  data[30+"recipe.json".length] ^= 1;
  assert.throws(()=>unzip(data),assert.AssertionError);
});
