// Run with Node 22.2+ from the repository root. All archives stay in memory.
const assert=require("node:assert/strict");
const {crc32}=require("node:zlib");
require("./docs/geometry.js");
require("./docs/three-mf.js");

function unpack(bytes) {
  const zip=Buffer.from(bytes), end=zip.length-22;
  assert.equal(zip.readUInt32LE(end),0x06054b50);
  assert.equal(zip.readUInt16LE(end+10),3);
  assert.equal(zip.readUInt32LE(end+12),184);
  let cursor=zip.readUInt32LE(end+16), offset=0;
  const files={};
  for (const path of ["[Content_Types].xml","_rels/.rels","3D/3dmodel.model"]) {
    assert.equal(zip.readUInt32LE(cursor),0x02014b50);
    assert.equal(zip.readUInt32LE(cursor+42),offset);
    assert.equal(zip.readUInt32LE(offset),0x04034b50);
    assert.equal(zip.readUInt16LE(offset+8),0);
    assert.equal(zip.readUInt16LE(offset+26),path.length);
    assert.deepEqual(zip.subarray(offset+4,offset+30),zip.subarray(cursor+6,cursor+32));
    const n=zip.readUInt32LE(offset+18), start=offset+30+path.length;
    assert.equal(zip.readUInt32LE(offset+22),n);
    assert.equal(zip.toString("ascii",offset+30,start),path);
    assert.equal(zip.toString("ascii",cursor+46,cursor+46+path.length),path);
    const data=zip.subarray(start,start+n);
    assert.equal(crc32(data),zip.readUInt32LE(offset+14));
    files[path]=data.toString("utf8");
    cursor+=46+path.length;
    offset=start+n;
  }
  assert.equal(cursor,end);
  assert.equal(offset,end-184);
  assert.equal(bytes.length,342+Object.values(files).reduce((n,x)=>n+Buffer.byteLength(x),0));
  return files;
}

const G=PuzzleGeometry;
const cube=G.blocks([[0,0,0]],10.5,0.5);
const plate=G.plate([
  G.part('É & "A" <1>',cube),G.part("Copy",cube),
  G.part("Elbow",G.blocks([[0,0,0],[1,0,0],[0,1,0]],13.2,0.4,3))
]);
assert.equal(G.stl([plate[0]]).byteLength,684);
assert.ok(Math.abs(plate[0].volume-1000)<1e-6);
const bytes=puzzle3mf(plate);
assert.deepEqual(bytes,puzzle3mf(plate));
const files=unpack(bytes);
assert.match(files["_rels/.rels"],/Target="\/3D\/3dmodel\.model"/);
const model=files["3D/3dmodel.model"];
assert.ok(model.includes('name="É &amp; &quot;A&quot; &lt;1&gt;"'));
assert.ok(model.includes('unit="millimeter"'));
const objects=[...model.matchAll(/<object id="(\d+)"[^>]*>(.*?)<\/object>/gs)];
assert.equal(objects.length,plate.length);
assert.deepEqual([...model.matchAll(/<item objectid="(\d+)"\/>/g)].map(m=>m[1]),["1","2","3"]);
objects.forEach(([,id,mesh],i)=>{
  assert.equal(Number(id),i+1);
  const v=[...mesh.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g)].map(m=>m.slice(1).map(Number));
  const f=[...mesh.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g)].map(m=>m.slice(1).map(Number));
  assert.equal(G.check({v,f}),plate[i].volume);
  assert.deepEqual(G.stl([{v,f}]),G.stl([plate[i]]));
});
bytes[64]^=1;
assert.throws(()=>unpack(bytes));
assert.throws(()=>puzzle3mf([]));
assert.throws(()=>puzzle3mf([{...plate[0],name:"bad\0name"}]));
assert.throws(()=>puzzle3mf([{...plate[0],f:[[0,1,100]]}]));
assert.throws(()=>puzzle3mf([{...plate[0],v:[[NaN,0,0]]}]));
console.log("3MF package, CRCs, mesh, placement and STL equivalence verified.");
