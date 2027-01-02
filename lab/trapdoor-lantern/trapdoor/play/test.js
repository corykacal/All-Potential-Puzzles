// Headless check of index.html: looks, a played-out solution, a blocked drag, keys, errors.
"use strict";
const { chromium } = require("/opt/node22/lib/node_modules/playwright"), path = require("path"), fs = require("fs");
const shots = process.env.SHOTS || path.join(__dirname,"shots"), T = require("../logic/trapdoor.js");
fs.mkdirSync(shots,{recursive:true});
const url = "file://"+path.join(__dirname,"index.html"), bad = [];
const ok = (x,m) => { console.log(x?"ok  ":"FAIL",m); if (!x) process.exitCode=1; };
(async () => {
  const browser = await chromium.launch({executablePath:"/usr/bin/google-chrome"});
  const open = async (w,h,more={}) => {
    const c = await browser.newContext({viewport:{width:w,height:h},deviceScaleFactor:more.scale||1,...more}), p = await c.newPage();
    p.on("console",m => { if (["error","warning"].includes(m.type())) bad.push(m.text()); }); p.on("pageerror",e => bad.push(String(e)));
    p.on("request",r => { if (!/^(file|data|blob):/.test(r.url())) bad.push("network "+r.url()); });
    await p.goto(url); await p.waitForSelector(".grip"); await p.waitForTimeout(1100); return p;
  };
  const pos = p => p.$$eval(".grip",g => g.map(x => x.getAttribute("aria-valuenow")-1));
  const centre = async (p,k) => { const b = await p.locator(`.grip[data-k="${k}"]`).boundingBox(); return [b.x+b.width/2,b.y+b.height/2]; };
  const unit = p => p.$eval("#board",b => b.getBoundingClientRect().width/136*8);
  const pull = async (p,k,by,{steps=8,hold,up=true}={}) => {
    const [x,y] = await centre(p,k), u = await unit(p);
    await p.mouse.move(x,y); await p.mouse.down(); await p.mouse.move(x+(k<2?by*u:0),y+(k<2?0:by*u),{steps});
    if (hold) await hold(); if (up) { await p.mouse.up(); await p.waitForTimeout(200); }
  };
  const setLevel = async (p,i,seed) => { if (seed) await p.fill("#seed",""+seed); await p.click(`#levels button:nth-child(${i+1})`); await p.waitForFunction(() => document.querySelector("#board").dataset.still==="false",null,{timeout:20000}); await p.waitForTimeout(300); };

  for (const [w,h,name] of [[390,800,"phone"],[1280,800,"desk"]]) {
    const p = await open(w,h); await p.screenshot({path:`${shots}/${name}.png`});
    const L = T.generate(3,0), moves = L.solution.moves;
    for (let i=0;i<moves.length;i++) {
      const k = T.NAMES.indexOf(moves[i][0]);
      if (i===2) await p.screenshot({path:`${shots}/${name}_mid.png`});
      if (i===moves.length-1) { await p.screenshot({path:`${shots}/${name}_last.png`}); await pull(p,k,moves[i][1],{up:false}); await p.waitForTimeout(330); await p.screenshot({path:`${shots}/${name}_drop.png`}); await p.mouse.up(); }
      else { await pull(p,k,moves[i][1]); ok(""+await pos(p)===""+L.solution.states[i+1],`${name} slide ${i+1} lands on ${L.solution.states[i+1]}`); }
    }
    await p.waitForTimeout(2300); await p.screenshot({path:`${shots}/${name}_won.png`});
    const text = await p.textContent("#say"); ok(text.includes("fewest possible"),`${name} win: ${text}`);
    await p.reload(); await p.waitForSelector(".grip"); ok(await p.getAttribute("#out","visibility")==="visible",name+" win survives a reload");
    await p.click("#restart"); await p.waitForTimeout(400); ok(""+await pos(p)===""+L.start,name+" restart");
    await p.context().close();
  }
  { // blocked drags from every start, and the exact stopping place
    const p = await open(390,800,{scale:2}), L = T.generate(3,0); let seen=0;
    for (let k=0;k<4;k++) for (const s of [-1,1]) {
      const before = await pos(p); let lim=0;
      const openTo = q => { const x=[...before]; x[k]=q; try { const r=T.analyze({...L,start:before,home:x}).solution; return r.slides<=1; } catch { return false; } };
      let q=before[k]; while (q+s>=0&&q+s<L.n&&openTo(q+s)) q+=s; lim=q-before[k];
      const u = await unit(p), a = await centre(p,k);
      await pull(p,k,s*6,{hold:async()=>{ const b=await centre(p,k), got=(b[k<2?0:1]-a[k<2?0:1])/u; ok(Math.abs(got-(lim+s*.05))<.02,`handle ${k} pulled ${6*s} stops at ${got.toFixed(2)} (wall at ${lim})`); seen+=await p.locator(".flash").count(); if (k===0&&s>0) await p.screenshot({path:`${shots}/blocked.png`}); }});
      ok((await pos(p))[k]===before[k]+lim,`handle ${k} rests at stop ${before[k]+lim}`);
      if (lim) await p.click("#undo"); await p.waitForTimeout(250);
      ok(""+await pos(p)===""+before,"undo returns");
    }
    ok(seen>=16,"blocking pins and walls flash");
    await p.click("#hint"); await p.waitForTimeout(100); await p.screenshot({path:`${shots}/hint.png`}); console.log("     hint:",await p.textContent("#say"));
    await p.context().close();
  }
  { // keyboard solves Medium by following hints
    const p = await open(1280,800,{colorScheme:"dark"}); await setLevel(p,1,2); const L=T.generate(2,1);
    await p.screenshot({path:`${shots}/dark_desk.png`});
    for (let i=0;i<L.solution.slides;i++) {
      await p.click("#hint"); const t=await p.textContent("#say"), m=/the (\w+) handle (\w+) (\w+) stop/.exec(t), k=["top","bottom","left","right"].indexOf(m[1]);
      await p.focus(`.grip[data-k="${k}"]`);
      for (let j=0;j<["one","two","three","four"].indexOf(m[3])+1;j++) await p.keyboard.press("Arrow"+m[2][0].toUpperCase()+m[2].slice(1));
      if (i===3) await p.screenshot({path:`${shots}/keys.png`});
    }
    await p.waitForTimeout(2400); ok((await p.textContent("#say")).includes("13 slides, the fewest"),"keyboard and hints solve Medium: "+await p.textContent("#say"));
    await p.context().close();
  }
  { // other levels, narrow, dark, touch, reduced motion
    const p = await open(360,740,{colorScheme:"dark",reducedMotion:"reduce",hasTouch:true,isMobile:true,scale:2});
    for (const i of [2,3]) { await setLevel(p,i,1); await p.screenshot({path:`${shots}/narrow_${i}.png`}); }
    ok(await p.evaluate(() => document.documentElement.scrollWidth<=innerWidth),"no sideways scroll at 360");
    await p.click("summary"); await p.screenshot({path:`${shots}/how.png`,fullPage:true});
    const small = await p.$$eval("button,input,summary,.grip",a => a.filter(e => { const b=e.getBoundingClientRect(); return b.width<44||b.height<44; }).map(e => e.id||e.textContent)); ok(!small.length,"targets at least 44 px "+small);
    const t=Date.now(); await p.click("#fresh"); await p.waitForTimeout(700); ok(""+await pos(p)==="0,3,3,0","new puzzle");
    await p.context().close();
  }
  { // sandboxed frame with no storage
    const p = await open(700,900); await p.setContent(`<iframe sandbox="allow-scripts" style="width:600px;height:850px"></iframe>`);
    await p.$eval("iframe",(f,h) => { f.srcdoc=h; },fs.readFileSync(path.join(__dirname,"index.html"),"utf8"));
    await p.waitForTimeout(2500); ok(await p.frames()[1].locator(".grip").count()===4,"runs in a sandboxed frame");
    await p.context().close();
  }
  ok(!bad.length,"no console errors or network "+bad.join(" | "));
  await browser.close();
})();
