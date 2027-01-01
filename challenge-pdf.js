// One page of selectable text and vector diagrams. Coordinates in points,
// measured downwards from the paper's top left. No fonts or network needed.
(() => {
  "use strict";
  const ink="#172d40", quiet="#41576a", navy="#1c4465", paper="#ffffff";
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
  function pack(content) {
    const objects=[
      "<< /Type /Catalog /Pages 2 0 R >>",
      "<< /Type /Pages /Count 1 /Kids [3 0 R] >>",
      "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << /Font << /R 4 0 R /B 5 0 R >> >> /Contents 6 0 R >>",
      ...["Helvetica","Helvetica-Bold"].map(name=>"<< /Type /Font /Subtype /Type1 /BaseFont /"+name+" /Encoding /WinAnsiEncoding >>"),
      "<< /Length "+content.length+" >>\nstream\n"+content+"endstream"
    ];
    let pdf="%PDF-1.4\n", index="xref\n0 7\n0000000000 65535 f \n";
    objects.forEach((body,i)=>{
      index+=String(pdf.length).padStart(10,"0")+" 00000 n \n";
      pdf+=(i+1)+" 0 obj\n"+body+"\nendobj\n";
    });
    return new TextEncoder().encode(pdf+index+"trailer\n<< /Size 7 /Root 1 0 R >>\nstartxref\n"+pdf.length+"\n%%EOF\n");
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
  function draw(svg,out,text,x,y,size,interchangeable) {
    const [u,v,w]=svg.getAttribute("viewBox").split(/\s+/).map(Number), s=size/w;
    out("q",num(s),0,0,num(s),num(x-u*s),num(y-v*s),"cm");
    for (const element of svg.children) {
      const attr=key=>element.getAttribute(key), n=key=>Number(attr(key));
      const fill=attr("fill"), stroke=attr("stroke");
      if (fill && fill!=="none") out(rgb(fill));
      if (stroke) out(rgb(stroke,true),num(n("stroke-width")),"w");
      switch (element.localName) {
        case "rect": out(n("x"),n("y"),n("width"),n("height"),"re"); break;
        case "circle": out(circle(n("cx"),n("cy"),n("r"))); break;
        case "path": out(gridPath(attr("d"))); break;
        case "polyline":
        case "polygon": {
          const pairs=attr("points").trim().split(/\s+/);
          pairs.forEach((p,i)=>out(...p.split(",").map(Number),i?"l":"m"));
          break;
        }
        case "text": {
          if (interchangeable) continue;
          const f=Math.min(n("font-size"),.58/element.textContent.length);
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
    const engine=form?PuzzleForms.engine(family,form):PuzzleLab.engines[family];
    const version=form?PuzzleForms.forms[family][form][0]:"";
    const controls=engine.generationFields||engine.fields||[];
    const hidden=engine.inactive?.(params)||[];
    const settings=controls.filter(([key])=>!hidden.includes(key) && params[key]!==undefined)
      .map(([key,label])=>label+" "+(key==="maximum" && !params[key]?"any":params[key])).join("   /   ");
    const ruleSet=family==="toggles";
    const score=r.difficulty;
    const id=params.rank?"Rank "+params.rank:ruleSet?params.rule:"Seed "+seed;
    const header=engine.title+(version?"  /  "+version:"");
    const svgs=Array.from(diagrams?.querySelectorAll("svg")||[]);
    const boards=svgs.length===2 || ruleSet;
    const posts=family==="breakwater" && form==="posts";
    if (posts && !boards) throw Error("Breakwater needs both Start and Win diagrams. Regenerate the challenge sheet.");
    let rules=r.rules.replace(r.startText,"").replace(r.winText,"").trim();
    if (posts) rules+=" The dominoes are interchangeable. Keep the tray’s V-notch at the top. Compare every domino to the Win diagram.";
    if (family==="sliders" || family==="ferry") rules=rules.replaceAll("gold key","key");
    const starts=[r.startText.replaceAll("gold key","key"),r.winText];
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
    const kit=hardware||r.parts.length+" printable parts";
    const kitLines=wrap(kit,11,536);
    let top=paragraph(kitLines,37,103,11,quiet);
    if (challenge) top=paragraph(wrap(challenge,11,536),37,top+2,11);
    top=Math.ceil(top)+16;

    const details=(score?["Easy","Medium","Hard","Expert"][level]+" preset   /   ":"")+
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
      instructions=wrap(rules,f,536);
      space=bottom-top-97-Math.ceil(1.28*f*(Math.max(...notes.map(a=>a.length))+instructions.length));
      if (space>=(boards?170:0) || f<=9) break;
      f-=.5;
    } while (true);
    const size=boards?Math.min(ruleSet?160:244,space):0;
    let rulesTop=0;
    for (let i=0;i<2;i++) {
      const x=36+i*277, center=x+131;
      box(x,top,263,25,"#e8eff2");
      box(x,top,4,25,i?"#217461":"#bf7214");
      text(i?"02    WIN":"01    START",x+12,top+17,11,true,navy);
      if (boards) {
        const y=top+43;
        if (ruleSet) {
          const mask=i?r.layout.goal:r.layout.start;
          box(center-80,y-1,160,size,navy);
          for (let j=0;j<6;j++) {
            const row=Math.floor(j/3), col=j%3, on=!!(mask&(1<<j));
            const x=center+(col-1)*50, h=size/2, base=y+row*h;
            box(x-23,base+3,46,h-8,"#e8eff2");
            text((row?"B":"A")+(col+1),x,base+h/2+3,10,true,ink,true);
            const nearTop=row?on:!on;
            out(rgb(ink),circle(x,base+h*(nearTop ? .19 : .79),8),"f");
          }
        } else draw(svgs[i],out,text,center-size/2,y,size,posts);
        if (posts) {
          out(rgb(ink,true),2,"w",center-6,y-7,"m",center,y,"l",center+6,y-7,"l S");
        }
      }
      rulesTop=Math.max(rulesTop,paragraph(notes[i],x+4,top+(boards?size+49:38),f));
    }
    const line=Math.ceil(rulesTop)+16;
    box(36,line,540,1,navy);
    text("HOW TO PLAY",36,line+21,11,true,navy);
    paragraph(instructions,36,line+29,f);
    return pack(commands.join("\n")+"\n");
  };
})();
