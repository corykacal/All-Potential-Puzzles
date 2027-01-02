// One page of selectable text and vector diagrams. Coordinates in points,
// measured downwards from the paper's top left. No fonts or network needed.
(() => {
  "use strict";
  const ink="#000000", quiet="#404040", navy="#000080", paper="#ffffff";
  const num=n=>String(+n.toFixed(4));
  const rgb=(hex,stroke=false)=>{
    if (hex.length===4) hex="#"+hex.slice(1).split("").map(v=>v+v).join("");
    return [1,3,5].map(i=>num(parseInt(hex.slice(i,i+2),16)/255)).join(" ")+(stroke?" RG":" rg");
  };
  // The base PDF fonts use WinAnsi. Escape every non-ASCII byte so string
  // positions are also byte offsets in the final cross-reference table.
  function literal(s) {
    const special={"–":150,"—":151,"’":146,"“":147,"”":148,"…":133};
    return s.replaceAll("→","->").replaceAll("≥",">=").replaceAll("≤","<=")
      .replace(/[^ -~]|[()\\]/g,c=>{
        const code=special[c]??c.charCodeAt(0);
        return code>255?"?":"\\"+code.toString(8).padStart(3,"0");
      });
  }
  // The controls draw two white-backed examples. Capture them before any
  // asynchronous work so a new generation cannot change a sheet mid-export.
  function pictures(diagrams) {
    const pair=Array.from(diagrams?.querySelectorAll("canvas.playPicture")||[]);
    if (pair.length!==2) return [];
    try {
      return pair.map(canvas=>{
        const url=canvas.toDataURL("image/jpeg",.86);
        if (!url.startsWith("data:image/jpeg;base64,")) throw Error("JPEG unavailable");
        const caption=canvas.parentElement?.querySelector("figcaption")?.textContent||"";
        return {width:canvas.width,height:canvas.height,data:atob(url.split(",")[1]),caption};
      });
    } catch {
      // Text remains useful on browsers where canvas readback is disabled.
      return [];
    }
  }
  function pack(content,images) {
    const refs=images.map((_,i)=>"/Pic"+i+" "+(7+i)+" 0 R").join(" ");
    const objects=[
      "<< /Type /Catalog /Pages 2 0 R >>",
      "<< /Type /Pages /Count 1 /Kids [3 0 R] >>",
      "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << /Font << /R 4 0 R /B 5 0 R >> /XObject << "+refs+" >> >> /Contents 6 0 R >>",
      ...["Helvetica","Helvetica-Bold"].map(name=>"<< /Type /Font /Subtype /Type1 /BaseFont /"+name+" /Encoding /WinAnsiEncoding >>"),
      "<< /Length "+content.length+" >>\nstream\n"+content+"endstream",
      ...images.map(({width,height,data})=>
        "<< /Type /XObject /Subtype /Image /Width "+width+" /Height "+height+
        " /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length "+data.length+" >>\nstream\n"+data+"\nendstream")
    ];
    const count=1+objects.length;
    let pdf="%PDF-1.4\n"+(images.length?"%\xe2\xe3\xcf\xd3\n":""), index="xref\n0 "+count+"\n0000000000 65535 f \n";
    objects.forEach((body,i)=>{
      index+=String(pdf.length).padStart(10,"0")+" 00000 n \n";
      pdf+=(i+1)+" 0 obj\n"+body+"\nendobj\n";
    });
    pdf+=index+"trailer\n<< /Size "+count+" /Root 1 0 R >>\nstartxref\n"+pdf.length+"\n%%EOF\n";
    // Text operators are ASCII. Binary JPEG octets must survive unchanged.
    const bytes=new Uint8Array(pdf.length);
    for (let i=0;i<pdf.length;i++) bytes[i]=pdf.charCodeAt(i);
    return bytes;
  }

  // The workshop diagrams contain only rects, circles, text, points, and
  // horizontal / vertical grid paths. Keep their geometry and edge cues.
  function gridPath(d) {
    let x=0,y=0;
    return d.match(/M[\d.]+ [\d.]+|[hv]-?[\d.]+|z/g).map(op=>{
      const a=op.slice(1);
      if (op[0]==="M") { [x,y]=a.split(" ").map(Number); return a+" m"; }
      if (op==="z") return "h";
      if (op[0]==="h") x+=Number(a);
      else y+=Number(a);
      return x+" "+y+" l";
    }).join(" ");
  }
  function circle(x,y,r) {
    const k=.552285*r;
    return [x+r,y,"m",x+r,y+k,x+k,y+r,x,y+r,"c",x-k,y+r,x-r,y+k,x-r,y,"c",
      x-r,y-k,x-k,y-r,x,y-r,"c",x+k,y-r,x+r,y-k,x+r,y,"c"].map(v=>typeof v==="number"?num(v):v).join(" ");
  }
  function draw(svg,out,text,x,y,size,interchangeable,cellLabels) {
    const [u,v,w]=svg.getAttribute("viewBox").split(/\s+/).map(Number), s=size/w;
    out("q",num(s),0,0,num(s),num(x-u*s),num(y-v*s),"cm");
    for (const element of svg.children) {
      const attr=key=>element.getAttribute(key), n=key=>Number(attr(key));
      const fill=attr("fill"), stroke=attr("stroke");
      if (fill && fill!=="none") out(rgb(fill));
      if (stroke) out(rgb(stroke,true),num(n("stroke-width")),"w");
      if (attr("stroke-linejoin")==="round") out("1 j");
      if (attr("stroke-linecap")==="round") out("1 J");
      switch (element.localName) {
        case "rect": out(n("x"),n("y"),n("width"),n("height"),"re"); break;
        case "circle": out(circle(n("cx"),n("cy"),n("r"))); break;
        case "path": out(gridPath(attr("d"))); break;
        case "polyline":
        case "polygon": {
          const pairs=attr("points").trim().split(/\s+/);
          pairs.forEach((p,i)=>out(...p.split(",").map(Number),i?"l":"m"));
          if (element.localName==="polygon") out("h");
          break;
        }
        case "text": {
          if (interchangeable) continue;
          const f=cellLabels?Math.min(n("font-size"),.58/element.textContent.length):n("font-size");
          text(element.textContent,n("x"),n("y")+.34*f,f,true,fill,true);
          continue;
        }
        default: continue;
      }
      out(stroke?(fill==="none"?"S":"B"):"f");
    }
    out("Q");
  }

  globalThis.challengePDF=async function(r,{hardware,challenge,diagrams}={}) {
    const {family,form,seed,params,level}=r.recipe;
    const current=form?PuzzleForms.engine(family,form):PuzzleLab.engines[family];
    const engine=r.recipe.version===1 && current.legacy?current.legacy:current;
    const version=form?PuzzleForms.forms[family][form][0]:"";
    const controls=engine.generationFields||engine.fields||[];
    const hidden=engine.inactive?.(params)||[];
    const settings=controls.filter(([key])=>!hidden.includes(key) && params[key]!==undefined)
      .map(([key,label])=>{
        if (key==="mode") return params[key];
        if (family==="quilt" && key==="target" && params[key]==="By difficulty") return "";
        if (params.mode==="Moving dot") label=label.replace("flips","moves");
        return label+" "+(key==="maximum" && !params[key]?"any":params[key]);
      }).filter(Boolean).join("   /   ");
    const ruleSet=family==="toggles";
    const score=r.difficulty;
    const id=params.rank?"Rank "+params.rank:ruleSet?params.rule:"Seed "+seed;
    const header=engine.title+(version?"  /  "+version:"");
    const svgs=Array.from(diagrams?.querySelectorAll("svg")||[]);
    const images=svgs.length===2 || ruleSet?[]:pictures(diagrams);
    const boards=svgs.length===2 || ruleSet || images.length===2;
    const posts=family==="breakwater" && form==="posts";
    if ((posts || family==="tilt" || family==="loop" || family==="quilt" || (family==="roll" && r.layout.generated)) && svgs.length!==2)
      throw Error(engine.title+" needs both Start and Win diagrams. Regenerate the challenge sheet.");
    if (family==="snake" && svgs.length!==2) throw Error("Snake needs both Start and Win pictures. Regenerate the challenge sheet.");
    if (family==="blackout" && svgs.length!==2) throw Error("Blackout needs the tray and sightline diagrams. Regenerate the challenge sheet.");
    let rules=r.rules.replace(r.startText,"").replace(r.winText,"").trim();
    if (family==="sliders" || family==="ferry") rules=rules.replaceAll("gold key","key");
    const steps=globalThis.playSteps?.(r)||[rules];
    const starts=[r.startText.replaceAll("gold key","key"),r.winText];
    if (family==="quilt") {
      starts[0]="All tile notches start at the top left.";
      starts[1]="Check which notches end at the bottom right.";
    }
    if (family==="tilt") {
      starts[0]=r.layout.generated?"One puck on each circle. Keep the V-notch at the top.":"Dots are pucks. Rings are targets.";
      starts[1]=r.layout.generated?"All four flags are hidden.":"All four pucks cover their rings.";
    }
    if (family==="blackout") {
      starts[0]=svgs[0].getAttribute("aria-label");
      starts[1]="Look straight through each hole. The stack wins only when every path is blocked.";
    }
    if (family==="roll" && !r.layout.generated) {
      starts[0]="One notch on the left. Front is the face toward you.";
      starts[1]="Three notches on the right. Check both faces without turning the board.";
    }
    if (ruleSet) {
      starts[0]="Three notches near you. The dots are pegs. All six point toward you.";
      starts[1]="All six point away from you. Only the near row faces the middle.";
    }
    if (posts) {
      const {start,goal,n}=r.layout;
      const dot=state=>{
        const i=state.indexOf(".");
        return "Dot at row "+(1+Math.floor(i/n))+", column "+(1+i%n)+".";
      };
      starts[0]=dot(start)+" Keep the V-notch at the top. All dominoes are interchangeable.";
      starts[1]=dot(goal)+" Match every domino and the dot to this pattern.";
    }
    images.forEach(({caption},i)=>{
      const label=caption.replace(/^(Start|Goal|Win)\s*·\s*/i,"");
      if (label) starts[i]=label+(i && family==="comb"?" "+r.winText:"");
    });
    if (family==="ferry" && form!=="corners")
      starts[0]="Locate the key P by its round hole. "+(params.kit==="Generated"?"Match every piece to the diagram.":"Seat P as shown, then pack the other pieces around it.");
    const measure=document.createElement("canvas").getContext("2d");
    function width(str,fs,bold=false) {
      measure.font=(bold?"bold ":"")+"100px Arial, sans-serif";
      return measure.measureText(str).width*fs/100;
    }
    function wrap(str,fs,max) {
      const lines=[];
      let row="";
      for (const word of str.trim().split(/\s+/)) {
        const next=row?row+" "+word:word;
        if (row && width(next,fs)>max*.98) { lines.push(row);row=word; }
        else row=next;
      }
      if (row) lines.push(row);
      return lines;
    }

    const commands=[],out=(...args)=>commands.push(args.join(" "));
    const box=(x,y,w,h,color)=>out(rgb(color),x,y,w,h,"re f");
    function text(str,x,y,fs,bold=false,color=ink,center=false) {
      const pos=center?x-width(str,fs,bold)/2:x;
      out(rgb(color),"BT",bold?"/B":"/R",num(fs),"Tf 1 0 0 -1",num(pos),num(y),"Tm ("+literal(str)+") Tj ET");
    }
    function paragraph(rows,x,y,f,color=ink) {
      for (const line of rows) {text(line,x,y+f,f,false,color);y+=f*1.28;}
      return y;
    }
    out("1 0 0 -1 0 792 cm");
    box(36,34,540,24,navy);
    text("ALL POTENTIAL PUZZLES    /    CHALLENGE SHEET",46,50,10,true,paper);
    text(id,565-width(id,11,true),50,11,true,paper);
    text(header,36,93,26,true);
    if (score) {
      const metric=score.metric+"   "+score.value+" "+(score.value===1?score.unit.replace(/s$/,""):score.unit);
      text(metric,575-width(metric,11,true),91,11,true,navy);
    }
    const kit=hardware||(ruleSet?"Tray and six tiles":r.parts.length+" printable parts");
    const kitLines=wrap(kit,11,536);
    let top=paragraph(kitLines,37,103,11,quiet);
    if (challenge) top=paragraph(wrap(challenge,11,536),37,top+2,11);
    top=Math.ceil(top)+16;

    const preset=score && !(family==="quilt" && params.target!=="By difficulty");
    const details=(preset?["Easy","Medium","Hard","Expert"][level]+" preset   /   ":"")+
      (settings||r.parts.length+" printable parts");
    const settingsLines=wrap(details,10,530);
    const bottom=698-Math.ceil(12.8*settingsLines.length);
    text("CHALLENGE SETTINGS",36,bottom+12,10,true,navy);
    paragraph(settingsLines,36,bottom+18,10,quiet);
    box(36,732,540,1,navy);
    text("github.com/corykacal/All-Potential-Puzzles",36,749,10,true,navy);
    text("Keep this sheet with the kit.",447,749,10,false,quiet);

    // Reserve space for both explanations before choosing the diagram scale.
    let f=boards?12:14, notes, instructions, space;
    do {
      notes=starts.map(s=>wrap(s,f,251));
      instructions=steps.map(s=>wrap(s,f,511));
      const rows=Math.max(...notes.map(a=>a.length))+instructions.reduce((n,lines)=>n+lines.length,0);
      space=bottom-top-111-Math.ceil(1.28*f*rows)-6*instructions.length;
      if (space>=(boards?170:0) || f<=9) break;
      f-=.5;
    } while (true);
    const size=boards?Math.min(ruleSet?160:images.length?192:244,space):0;
    let rulesTop=0;
    for (let i=0;i<2;i++) {
      const x=36+i*277, center=x+131;
      box(x,top,263,25,"#d6d6d6");
      box(x,top,4,25,i?"#1f74cc":"#ff9a10");
      text(i?(images.length && family==="comb"?"WIN   /   EXAMPLE TURN":"WIN"):"START",x+12,top+17,11,true,navy);
      if (family==="roll") {
        const [,north,up]=i?r.layout.goal:r.layout.start;
        const counts="TOP "+up+(r.layout.generated?"":"    FRONT "+(7-north));
        text(counts,x+251-width(counts,12,true),top+17,12,true,ink);
      }
      if (boards) {
        const y=top+43;
        if (images.length) {
          const w=size*images[i].width/images[i].height;
          out("q",num(w),0,0,-size,num(center-w/2),y+size,"cm /Pic"+i,"Do Q");
        } else if (ruleSet) {
          const mask=i?r.layout.goal:r.layout.start;
          box(center-80,y-1,160,size,navy);
          // Match the one far and three near V cuts on the actual tray.
          for (const dx of [-14,0,14]) {
            const cx=center+dx, edge=y+size-1;
            out(rgb(paper),cx-5,edge,"m",cx,edge-4,"l",cx+5,edge,"l f");
          }
          out(rgb(paper),center-5,y-1,"m",center,y+3,"l",center+5,y-1,"l f");
          for (let j=0;j<6;j++) {
            const row=Math.floor(j/3), col=j%3, on=!!(mask&(1<<j));
            const x=center+(col-1)*50, h=size/2, base=y+row*h;
            box(x-23,base+3,46,h-8,"#dbe6f4");
            const nearTop=row?on:!on;
            out(rgb(ink),circle(x,base+h*(nearTop ? .19 : .79),8),"f");
          }
        } else draw(svgs[i],out,text,center-size/2,y,size,posts,family!=="blackout" && family!=="quilt");
        if (posts) {
          out(rgb(ink,true),2,"w",center-6,y-7,"m",center,y,"l",center+6,y-7,"l S");
        }
      }
      rulesTop=Math.max(rulesTop,paragraph(notes[i],x+4,top+(boards?size+49:38),f));
    }
    const line=Math.ceil(rulesTop)+16;
    box(36,line,540,1,navy);
    text("HOW TO PLAY",36,line+21,11,true,navy);
    let y=line+31;
    instructions.forEach((rows,i)=>{
      box(36,y,17,16,navy);
      text(String(i+1),44.5,y+12,11,true,paper,true);
      y=paragraph(rows,60,y,f)+6;
    });
    return pack(commands.join("\n")+"\n",images);
  };
})();
