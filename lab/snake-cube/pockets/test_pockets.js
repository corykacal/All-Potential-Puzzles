// node --test test_pockets.js   (about a minute: 30 boards for every level)
"use strict";
const test=require("node:test"), assert=require("node:assert/strict");
const fs=require("node:fs"), path=require("node:path"), vm=require("node:vm");
const source=fs.readFileSync(path.join(__dirname,"pockets.js"),"utf8");
const P=require("./pockets.js"), data=JSON.parse(fs.readFileSync(path.join(__dirname,"boards.json"),"utf8"));
const every=[...data.boards,...data.alternates], back={E:"W",W:"E",N:"S",S:"N"};
const timed=f=>{const t=process.hrtime.bigint(), v=f(); return [v,Number(process.hrtime.bigint()-t)/1e6];};

// Everything reachable from one state, using nothing but step().
function wander(from) {
  const key=s=>[s.x,s.y,s.pose,s.filled].join(), far=new Map([[key(from),0]]), list=[from];
  let par=-1;
  for (const s of list) {
    const n=far.get(key(s));
    if (par<0 && P.solved(s)) par=n;
    for (const d of P.dirs) {
      const t=P.step(s,d);
      if (t && !far.has(key(t))) {far.set(key(t),n+1); list.push(t);}
    }
  }
  return {list,par};
}
const play=(s,word)=>[...word].reduce((a,d)=>{const t=P.step(a,d); assert.ok(t,"An illegal roll in a solution"); return t;},s);

test("the cube: 24 poses, rolls follow the brief, and every roll is odd",()=>{
  assert.equal(P.poses.length,24);
  assert.equal(P.odd.filter(Boolean).length,12);
  const open={side:4,cells:"....."+"0...."+"..1234"}, s={side:4,cells:".".repeat(16),x:1,y:1,pose:0,filled:1};
  assert.throws(()=>P.start(open)); // one peg is missing
  const was=P.faces(s), is=d=>P.faces(P.step(s,d));
  assert.deepEqual(Object.values(was).map(f=>f.shape),[0,1,2,3,4,5]);
  assert.deepEqual(Object.values(was).map(f=>f.filled),[true,false,false,false,false,false]);
  // up to east, east to down, down to west, west to up
  assert.deepEqual([is("E").east,is("E").down,is("E").west,is("E").up],[was.up,was.east,was.down,was.west]);
  for (const [d,side] of [["E","east"],["N","north"],["W","west"],["S","south"]]) {
    assert.deepEqual(is(d)[side],was.up);
    assert.deepEqual(is(d).down,was[side]);
    assert.deepEqual(P.step(P.step(s,d),back[d]),s);
  }
  for (let p=0;p<24;p++) for (const q of P.tip[p]) assert.notEqual(P.odd[p],P.odd[q]);
  // A quarter turn counterclockwise brings the east face to the north.
  const four=[0,1,2,3].map(k=>P.faces({pose:P.twists[k],filled:1}));
  for (let k=0;k<4;k++) assert.equal(four[(k+1)%4].north.shape,four[k].east.shape);
  assert.deepEqual(P.twists.map(p=>P.odd[p]),[0,1,0,1]);
});

test("rolls are refused for the right reason",()=>{
  const s=P.start({side:4,cells:".1.."+"#0.."+".2.."+"345."},0); // star on column 2, second row from the top
  assert.deepEqual([s.x,s.y,s.filled],[1,2,1]);
  assert.equal(P.step(s,"W"),null);
  assert.equal(P.why(s,"W"),"post");
  assert.equal(P.step(s,"N"),null);
  assert.equal(P.why(s,"N"),"wrong shape"); // the square comes down on the disc
  assert.equal(P.why(s,"E"),null);
  const east=P.step(P.step(s,"E"),"E");
  assert.equal(P.step(east,"E"),null);
  assert.equal(P.why(east,"E"),"edge");
  assert.throws(()=>P.step(s,"up"));
  assert.throws(()=>P.step(s,"EN"));
  // The right pocket takes the peg along and bares the square.
  const t=P.start({side:4,cells:"1..."+".04."+".2.."+"35.."},0), got=P.step(t,"E");
  assert.equal(got.filled,1|1<<4);
  assert.equal(got.cells,"1......."+".2.."+"35..");
  assert.equal(P.faces(got).down.shape,4);
  assert.ok(P.faces(got).down.filled && !P.faces(got).up.filled);
  assert.equal(t.cells.includes("4"),true,"a state never changes in place");
});

test("broken and hopeless boards are reported",()=>{
  for (const cells of ["0123","012345..........x".slice(1),"0012345.........","01234..........."," 12345.........."])
    assert.throws(()=>P.solve({side:4,cells}));
  const walled={side:4,cells:"0.1#"+"23#5"+"4..#"+"...."};
  assert.throws(()=>P.solve(walled),/cannot all be reached/);
  assert.equal(P.complete(4,walled.cells),null);
  assert.equal(P.measure(walled),null);
  for (const args of [[{},4,1],[{},-1,1],[{},1,-1],[{},1,1.5],[{},1,1000000],[{side:3},1,1],[{posts:9},1,1],[{par:99},1,1],[{posts:0,par:40},0,1]])
    assert.throws(()=>P.generate(...args));
  assert.throws(()=>P.start(data.boards[0],4));
});

test("runs as a plain browser script and repeats itself there",()=>{
  const box={};
  vm.runInNewContext(source,box);
  for (const b of data.boards) {
    const again=JSON.parse(JSON.stringify(box.PocketsGame.generate({},b.level,b.seed)));
    for (const k in again) assert.deepEqual(again[k],b[k],b.id+" "+k);
  }
});

test("published boards replay, and their measures are what the rules give",()=>{
  for (const b of every) {
    const {measure,id,level,name,seed,...layout}=b;
    assert.deepEqual(P.complete(b.side,b.cells),layout,id);
    const m=P.measure(b);
    for (const k in measure) [].concat(m[k]).forEach((v,i)=>assert.ok(Math.abs(v-[].concat(measure[k])[i])<1e-3,id+" "+k));
    assert.ok(P.solved(play(P.start(b),b.path)));
    assert.equal(b.path.length,b.par);
    b.pars.forEach((n,k)=>assert.equal(P.solve(b,P.start(b,k)).length,n));
  }
});

test("from any reachable state solve() is shortest, and no state is lost",()=>{
  for (const b of data.boards) {
    const {list,par}=wander(P.start(b));
    assert.equal(par,b.par);
    const spots=new Map(), home=P.start(b);
    for (const s of list) { // parity: at most half of the poses on any square
      const key=s.x+","+s.y;
      spots.set(key,(spots.get(key)??new Set()).add(s.pose));
      assert.equal(P.odd[s.pose]^P.odd[home.pose],(s.x+s.y+home.x+home.y)&1);
      for (const d of P.dirs) {const t=P.step(s,d); if (t) {const r=P.step(t,back[d]); assert.ok(r && r.pose===s.pose && r.filled===t.filled);}}
    }
    for (const set of spots.values()) assert.ok(set.size<=12);
    for (let i=0;i<60;i++) {
      const s=list[(i*7919)%list.length], word=P.solve(b,s);
      assert.ok(P.solved(play(s,word)));
      if (i<12) assert.equal(word.length,wander(s).par);
    }
  }
});

test("30 seeds per level: on time, on par, strictly ordered, all promises kept, all different",t=>{
  const table=[];
  let last=0;
  P.levels.forEach((l,level)=>{
    const seen=new Set(), ms=[], rows=[];
    for (let seed=1;seed<=30;seed++) {
      const [b,time]=timed(()=>P.generate({},level,seed));
      ms.push(time); seen.add(P.canon(b)); rows.push(P.measure(b));
      assert.equal(b.cells.split("#").length-1,l.posts);
      assert.ok(Math.abs(b.pars[b.twist]-b.par)===0 && Math.min(...b.pars)===b.par && b.par===l.par && b.par>last);
    }
    for (const m of rows) for (const [k,v] of Object.entries(l.need))
      assert.ok(["choices","orders","greedy","typical"].includes(k)?m[k]>=v:m[k]<=v,l.name+" "+k);
    assert.equal(seen.size,30);
    assert.ok(Math.max(...ms)<2000,l.name+" took "+Math.max(...ms)+" ms");
    const mid=k=>{const v=rows.map(m=>m[k]).sort((a,b)=>a-b); return v[0].toFixed(k==="luck"?3:k==="typical"?1:0)+" / "+((v[14]+v[15])/2).toFixed(k==="luck"?3:k==="typical"?1:0)+" / "+v[29].toFixed(k==="luck"?3:k==="typical"?1:0);};
    table.push([l.name,l.posts,l.par,...["ways","choices","stretch","leg","orders","greedy","typical","first","touch","luck","half"].map(mid),Math.max(...ms).toFixed(0)]);
    last=l.par;
  });
  const names=["level","posts","par","ways","choices","stretch","leg","orders","greedy","typical","first","touch","luck","half","max ms"];
  t.diagnostic("lowest / middle / highest of 30 seeds");
  names.forEach((n,i)=>t.diagnostic(n.padEnd(8)+table.map(r=>String(r[i]).padStart(22)).join("")));
});

test("seeds differ until the whole table has been used",()=>{
  // Take a seed and the seeds right after it, far from the ones above.
  P.tables.forEach(({list,total},level)=>{
    assert.equal(list.reduce((a,e)=>a+e.count,0),total);
    const slots=new Set();
    for (let s=0;s<total;s++) slots.add((s*631+level*97)%total);
    assert.equal(slots.size,total);
  });
  const a=P.nextSeed({},5,5,3);
  assert.notEqual(P.canon(P.generate({},3,a)),P.canon(P.generate({},3,5)));
});

test("the longest boards on record have the length the engine quotes",()=>{
  data.records.forEach((r,posts)=>{
    const b=P.complete(r.side,r.cells);
    assert.equal(r.cells.split("#").length-1,posts);
    assert.equal(b.par,P.longest[posts]);
    assert.deepEqual(b.pars,r.pars);
  });
});

test("turning or mirroring a board changes nothing that counts",()=>{
  const b=data.boards[2], rows=b.cells.match(/.{4}/g), flip=rows.map(r=>[...r].reverse().join("").replace(/[45]/g,c=>9-c)).join("");
  const turned=[0,1,2,3].map(y=>[0,1,2,3].map(x=>rows[3-x][y]).join("")).join("");
  for (const cells of [flip,turned]) {
    const c=P.complete(4,cells), {pars,...m}=P.measure(c), {pars:old,...k}=P.measure(b);
    assert.deepEqual([...pars].sort(),[...old].sort());
    for (const i in k) assert.ok(Math.abs(m[i]-k[i])<1e-9,i);
    assert.equal(P.canon(c),P.canon(b));
  }
  assert.notEqual(P.canon(data.boards[2]),P.canon(data.boards[3]));
});

test("the table of playable patterns can be recounted",()=>{
  for (let level=0;level<4;level++) {
    const {list}=P.tables[level], known=new Set(list.map(e=>e.code));
    for (const i of [0,list.length>>1,list.length-1]) assert.equal(P.survey(level,list[i].code).layouts,list[i].count);
    // A pattern that is not in the table has no board: star in a corner behind posts.
    const code=level?0+16*(1<<1|(level>1?1<<4:0)|(level>2?1<<15:0)|(level===1?1<<4:0)):null;
    if (code!==null) {assert.ok(!known.has(code)); assert.equal(P.survey(level,code).layouts,0);}
  }
});

test("every offered length is delivered, on both board sizes",t=>{
  let most=0, count=0;
  for (const side of [4,5]) for (let posts=0;posts<5;posts++) {
    const {values}=P.limits({side,posts}).par;
    assert.ok(side===5 || values.at(-1)<=P.longest[posts]);
    for (const par of [values[0],values[values.length>>1],values.at(-1)]) for (const seed of [3,500003]) {
      const [b,ms]=timed(()=>P.generate({side,posts,par},1,seed));
      assert.equal(b.par,par); assert.equal(b.side,side); assert.equal(b.cells.split("#").length-1,posts);
      assert.ok(P.solved(play(P.start(b),b.path)));
      assert.deepEqual(P.generate({side,posts,par},1,seed),b);
      most=Math.max(most,ms); count++;
    }
  }
  assert.ok(most<2000,"a custom board took "+most+" ms");
  t.diagnostic(count+" custom boards, slowest "+most.toFixed(0)+" ms");
});
