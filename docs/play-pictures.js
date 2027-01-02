// Static assembly views for the setup panel and printable challenge sheet.
(() => {
  "use strict";
  const G=PuzzleGeometry, W=960, H=720, ink="#233d50";
  const assemble=parts=>parts.map(p=>G.assemble(p));

  // Fit the projected silhouette instead of the viewer's full orbit sphere.
  function camera(yaw,pitch) {
    const c=Math.cos(yaw),s=Math.sin(yaw),a=Math.cos(pitch),b=Math.sin(pitch);
    return {right:[c,s,0],up:[-s*b,c*b,a],eye:[s*a,-c*a,b]};
  }
  function box(parts,{right,up}) {
    let l=Infinity,r=-l,b=l,t=-l;
    for (const p of parts) for (const v of p.v) {
      const x=G.dot(v,right), y=G.dot(v,up);
      l=Math.min(l,x); r=Math.max(r,x); b=Math.min(b,y); t=Math.max(t,y);
    }
    return {x:(l+r)/2,y:(t+b)/2,w:r-l,h:t-b};
  }
  function draw(canvas,parts,cam,area=[38,32,W-76,H-72]) {
    const {right,up,eye}=cam, [x,y,w,h]=area, b=box(parts,cam);
    const s=Math.min(w/b.w,h/b.h), dx=x+w/2-b.x*s, dy=y+h/2+b.y*s;
    PuzzleViewer.still(canvas,parts,{right:right.map(v=>2*s*v/W),
      up:up.map(v=>2*s*v/H),eye,offset:[2*dx/W-1,1-2*dy/H]});
    return v=>[dx+s*G.dot(v,right),dy-s*G.dot(v,up)];
  }

  function label(ctx,text,x,y,size=48) {
    ctx.font="bold "+size+"px Arial, sans-serif";
    ctx.textAlign="center"; ctx.textBaseline="middle";
    ctx.fillStyle=ink; ctx.fillText(text,x,y);
  }
  function line(ctx,points,color=ink,width=5) {
    ctx.beginPath();
    points.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));
    ctx.lineJoin="round"; ctx.lineCap="round";
    ctx.lineWidth=width; ctx.strokeStyle=color; ctx.stroke();
  }
  function callout(ctx,text,[x,y]) {
    const left=x>780, end=left?700:818;
    const path=[[x,y],[x+(end-x)*.55,68],[end,68]];
    for (const [color,width] of [["white",15],[ink,6]]) {
      line(ctx,path,color,width);
      ctx.beginPath(); ctx.arc(x,y,width*.6+5,0,Math.PI*2);
      ctx.fillStyle=color; ctx.fill();
    }
    label(ctx,text,left?634:880,70,44);
  }

  function dials(r,goal,canvas,ctx) {
    const parts=assemble(r.walkthrough.at(goal?-1:0).parts);
    // Omit hidden thread faces inside the seated cap. The outer knurl,
    // shank and visible foot retain their original geometry.
    if (r.recipe.fastener) for (const part of parts) {
      if (part.name==="Pin cap") {
        const [a,b]=part.center, outside=part.v.map(([x,y])=>Math.hypot(x-a,y-b)>4);
        part.f=part.f.filter(face=>face.some(i=>outside[i]));
      }
      if (part.name!=="Cap" && part.name!=="Spindle") continue;
      const exterior=part.v.map(([x,y])=>x*x+y*y>4.5**2);
      part.f=part.f.filter(face=>face.some(i=>exterior[i]));
    }
    const pin=parts.find(p=>p.name==="Pin");
    const point=draw(canvas,parts,camera(Math.PI/2,.92),[38,98,W-76,H-142]);
    const [x,y,z]=pin.center;
    callout(ctx,"PIN",point([x,y,z+pin.size[2]/2+(r.layout.branched?2:0)]));
    return goal?(r.layout.branched?"Goal · Gates together, pin free":"Goal · Pin clear of every rim"):"Start · Pin through all slots";
  }

  function relay(r,goal,canvas,ctx) {
    const i=goal?-1:0, parts=assemble(r.walkthrough.at(i).parts);
    const [radius,angle]=r.layout.motions.at(i);
    // Face the ring broadside in each view so the split stays visible.
    const point=draw(canvas,parts,camera(angle+.13,.81),[38,98,W-76,H-142]);
    callout(ctx,"GAP",point([radius*Math.cos(angle),radius*Math.sin(angle),0]));
    return goal?"Goal · Ring completely free":"Start · Gap facing the hub";
  }

  function toggles(r,goal,canvas,ctx) {
    const p=r.recipe.params.pitch, tiles=r.walkthrough.at(goal?-1:0).parts.slice(0,7);
    const controls=assemble(tiles).flatMap((part,i)=>i?
      tint(part,z=>z>=part.center[2]+part.size[2]/2-1e-6,"#fff9e7"):[part]);
    const point=draw(canvas,controls,camera(0,1.32),[160,78,640,606]);
    for (let j=0;j<3;j++) label(ctx,j+1,point([(j-1)*p,0,0])[0],39);
    for (const side of [1,-1]) {
      const y=point([0,side*.85*p,8])[1], on=(side===1)!==goal;
      label(ctx,side===1?"A":"B",101,y,58);
      label(ctx,on?"ON":"OFF",872,y,46);
    }
    return goal?"Goal · All pegs point away":"Start · All pegs point toward you";
  }

  // Increase contrast on paper without changing the print models.
  function tint(p,match,color) {
    const body=[], marks=[];
    for (const face of p.f) (face.every(i=>match(p.v[i][2]))?marks:body).push(face);
    return [{...p,f:body},{...p,f:marks,color}];
  }
  function letters(parts) {
    return parts.flatMap(p=>{
      if (!p.name.startsWith("Tile ")) return [p];
      return tint(p,z=>Math.abs(Math.abs(z-p.center[2])-p.size[2]/2+.6)<1e-6,"#102537");
    });
  }
  function comb(r,reverse,canvas,ctx) {
    if (!reverse) {
      draw(canvas,letters(assemble(r.parts)),camera(0,1.27));
      return "Start · Plain letters face up";
    }
    // Show both faces of a single piece without showing where it fits.
    const tile=r.parts[1], cam=camera(0,1.28), w=r.recipe.params.pitch;
    const pair=[{...tile,center:[-1.07*w,0,0]},
      {...tile,center:[1.07*w,0,0],rotate:-Math.PI/2,invert:true}];
    draw(canvas,letters(assemble(pair)),cam);
    label(ctx,"Plain",207,106); label(ctx,"Underlined",751,106);
    line(ctx,[[423,360],[535,360]]);
    line(ctx,[[509,335],[535,360],[509,385]]);
    return "Turn · Flip a tile to its underlined face";
  }

  // Arrange the loose print shapes in a camera-aligned grid. Neither the
  // positions nor the joins of the solved assembly appear in the guide.
  function loose(r,cam) {
    const parts=assemble(r.parts.slice(0,r.layout.pieces.length)
      .map((p,i)=>({...p,center:[0,0,0],invert:false,rotate:(i%4)*Math.PI/2})));
    const boxes=parts.map(p=>box([p],cam));
    const w=1.14*Math.max(...boxes.map(b=>b.w)), h=1.14*Math.max(...boxes.map(b=>b.h));
    let cols=1, score=0;
    for (let c=1;c<=parts.length;c++) {
      const scale=Math.min(W/(c*w),H/(Math.ceil(parts.length/c)*h));
      if (scale>score) { score=scale; cols=c; }
    }
    return parts.map((part,i)=>{
      const row=Math.floor(i/cols), n=Math.min(cols,parts.length-row*cols);
      const dx=(i%cols-(n-1)/2)*w-boxes[i].x, dy=-row*h-boxes[i].y;
      return {...part,v:part.v.map(v=>v.map((a,k)=>a+dx*cam.right[k]+dy*cam.up[k]))};
    });
  }
  function dimension(ctx,a,b,n) {
    const dx=b[0]-a[0], dy=b[1]-a[1], d=Math.hypot(dx,dy);
    const offset=([x,y],u)=>[x-u*dy/d,y+u*dx/d];
    line(ctx,[offset(a,20),offset(a,58),offset(b,58),offset(b,20)],ink,4);
    const [x,y]=offset([(a[0]+b[0])/2,(a[1]+b[1])/2],58);
    ctx.fillStyle="white"; ctx.fillRect(x-34,y-27,68,54);
    label(ctx,n,x,y,46);
  }
  function blocks(r,goal,canvas,ctx) {
    const cam=camera(.68,.54);
    if (!goal) {
      const parts=loose(r,cam);
      draw(canvas,parts,cam);
      return "Start · "+parts.length+" loose pieces";
    }
    const dims=r.layout.box||[4,4,2], [x,y,z]=dims.map(d=>d/2);
    const outline=G.rectangle(2*x,2*y);
    const target=G.part("Target",G.loft([outline,0],[outline,2*z]),"#76abc1",[0,0,0]);
    const point=draw(canvas,[G.assemble(target)],cam,[131,37,737,573]);
    const a=point([-x,-y,-z]), b=point([x,-y,-z]);
    dimension(ctx,a,b,dims[0]);
    dimension(ctx,b,point([x,y,-z]),dims[1]);
    dimension(ctx,point([-x,-y,z]),a,dims[2]);
    return "Goal · Solid "+dims.join(" × ")+" block";
  }

  // Any puzzle with a rig. page.view sets the camera.
  function rig(r,goal,canvas,ctx) {
    const {yaw=.43,pitch=.99}=PuzzleLab.engines[r.recipe.family].page.view||{};
    draw(canvas,assemble(r.walkthrough.at(goal?-1:0).parts),camera(yaw,pitch));
    return (goal?"Win · "+r.winText:"Start · "+r.startText);
  }

  // A rig can have many faces. Draw its pictures one at a time, or all at once
  // when something needs them now.
  let later=[];
  function next() {
    const job=later.shift(); if (job?.canvas.isConnected) job.paint();
  }
  const finish=()=>{ while (later.length) next(); };
  globalThis.addEventListener?.("beforeprint",finish);

  globalThis.playPictures=(result,container)=>{
    const render={dials,relay,toggles,comb,blocks}[result.recipe.family]||(PuzzleRigPlay.handles(result)?rig:null);
    if (!render) return;
    const pair=[false,true].map(goal=>{
      const figure=document.createElement("figure"), canvas=document.createElement("canvas");
      canvas.className="playPicture"; canvas.width=W; canvas.height=H;
      const ctx=canvas.getContext("2d"), caption=document.createElement("figcaption");
      const paint=()=>{
        caption.textContent=render(result,goal,canvas,ctx);
        ctx.globalCompositeOperation="destination-over";
        ctx.fillStyle="white"; ctx.fillRect(0,0,W,H);
        ctx.globalCompositeOperation="source-over";
      };
      if (render===rig) { caption.textContent=goal?result.winText:result.startText; later.push({canvas,paint}); setTimeout(next,30); }
      else paint();
      canvas.setAttribute("role","img"); canvas.setAttribute("aria-label",caption.textContent);
      figure.append(canvas,caption);
      return figure;
    });
    container.replaceChildren(...pair);
  };
  globalThis.playPictures.finish=finish;
})();
