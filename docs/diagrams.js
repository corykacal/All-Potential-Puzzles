// Setup and goal diagrams for the printable guide.
(() => {
  "use strict";
  const {engines}=PuzzleLab, {range}=PuzzleGeometry;
  const sideName={north:"top",south:"bottom",west:"left",east:"right"};
  const rect=(x,y,w,h,color,r=.1)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+color+'"/>';
  const dot=(x,y,r,color)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+color+'"/>';
  const text=(x,y,s,c)=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" font-size=".43" font-weight="700" text-anchor="middle" dominant-baseline="central">'+s+'</text>';
  function board(n,contents,label) {
    return '<svg class="board" role="img" xmlns="http://www.w3.org/2000/svg" viewBox="-.39 -.39 '+(n+.78)+' '+(n+.78)+'" aria-label="'+label+'">'+contents+'</svg>';
  }
  // See the die from the near edge of the board. North faces away, so
  // the visible front has the opposite count. Project each pip in its face.
  function roll([east,north,up],tile,i) {
    const front=7-north, caption=(i?"Win · Three notches":"Start · One notch")+" · Top "+up+" · Front "+front;
    // Read the recessed centers in the actual end pose. This keeps both
    // the diagonals and the rotation of the six aligned with the print.
    const p=tile.size[0], pips=[new Set(),new Set(),new Set()];
    for (const [x,y,z] of tile.v) {
      const faces=[[x,p-y,p-z],[x,p-z,y],[p-y,p-z,p-x]];
      faces.forEach(([u,v,depth],j)=>{
        if (depth<=0 || depth>=p/10) return;
        const col=3*u/p, row=3*v/p;
        if (Math.abs(col%1-.5)<1e-5 && Math.abs(row%1-.5)<1e-5)
          pips[j].add(Math.floor(col)+3*Math.floor(row));
      });
    }
    const ring=range(20).map(j=>[Math.cos(j*Math.PI/10),Math.sin(j*Math.PI/10)]);
    const ink="#17344f";
    function face([x,y],[u,v],[a,b],dots,color) {
      const project=(s,t)=>[+(x+s*u+t*a).toFixed(3),+(y+s*v+t*b).toFixed(3)];
      const corners=[project(0,0),project(1,0),project(1,1),project(0,1)];
      let svg='<polygon points="'+corners.join(" ")+'" fill="'+color+'" stroke="'+ink+'" stroke-width=".065" stroke-linejoin="round"/>';
      for (const k of dots) {
        const s=(.5+k%3)/3, t=(.5+Math.floor(k/3))/3;
        const points=ring.map(([dx,dy])=>project(s+dx*.096,t+dy*.096));
        svg+='<polygon points="'+points.join(" ")+'" fill="'+ink+'"/>';
      }
      return svg;
    }
    const right=[4.2,.8], near=[-1.4,2.4], down=[0,3.1];
    const svg=face([1.75,0],right,near,pips[0],"#ffe3a0")+
      face([.35,2.4],right,down,pips[1],"#a2d9d5")+
      face([5.95,.8],near,down,pips[2],"#83a6bf");
    return {svg:board(6.3,svg,caption+" · Right "+east),caption};
  }
  function slider(r) {
    const {side:n,bars,start}=r.layout, row=bars[0][1];
    const goal=[n-2];
    const point=([axis,lane],t)=>axis==="x"?[t,lane]:[lane,t];
    function draw(state,letters) {
      let svg=rect(-.14,-.14,n+.28,n+.28,"#364e60",.2);
      for (let i=0;i<n*n;i++) svg+=rect(i%n+.01,Math.floor(i/n)+.01,.98,.98,"#eff3f1",.03);
      if (letters) svg+=rect(start[0]+.88,-.25,.24,.27,"#e6961e",.02)+rect(-.25,row+.38,.27,.24,"#e6961e",.02);
      for (const h of [.22,.5,.78]) svg+=rect(n-.045,row+h-.055,.285,.11,"#e6961e",.014);
      state.forEach((t,i)=>{
        const bar=bars[i], [x,y]=point(bar,t);
        const w=bar[0]==="x"?bar[2]:1,h=bar[0]==="x"?1:bar[2];
        svg+=rect(x+.04,y+.04,w-.08,h-.08,r.parts[i+1].color,.13);
        if (!i) svg+=rect(x+.6,y+.29,.8,.42,"#ffd885",.14);
        svg+=text(x+w/2,y+h/2,String.fromCharCode(65+i),i?"#fff":"#614006");
      });
      return board(n,svg,letters?"Start positions of all bars":"A must reach the notches in row "+(row+1));
    }
    return [draw(start,true),draw(goal,false)];
  }
  function ferry(r) {
    const {side:n=5,pieces,packing,start,goal}=r.layout;
    const corners=r.recipe.form==="corners", generated=r.recipe.params.kit==="Generated";
    // Board masks extend to 49 bits. The first cell is the top left.
    const cells=mask=>range(n*n).filter(j=>Math.floor(mask/2**j)%2)
      .map(j=>[j%n,Math.floor(j/n)]);
    let tray=rect(-.14,-.14,n+.28,n+.28,"#364e60",.2);
    for (let j=0;j<n*n;j++) tray+=rect(j%n+.016,Math.floor(j/n)+.016,.968,.968,"#eff3f1",.04);
    if (corners) {
      tray+=rect(-.24,.44,.26,.12,"#e6961e",.014);
      for (const h of [.23,.5,.77]) tray+=rect(n-.02,n-1+h-.055,.26,.11,"#e6961e",.014);
      let svg=tray+'<polygon points=".5,.16 .84,.5 .5,.84 .16,.5" fill="#eeaa3d" stroke="#895a13" stroke-width=".05"/>';
      packing.forEach((mask,i)=>{
        const row=cells(mask), [x,y]=row[0], [u,v]=row.at(-1);
        const w=u-x+1,h=v-y+1;
        svg+=rect(x+.035,y+.035,w-.07,h-.07,r.parts[i+1].color,.1);
        svg+=text(x+w/2,y+h/2,pieces[i],row.length===1?"#614006":"#fff");
      });
      const ring=dot(n-.5,n-.5,.35,"#006348")+dot(n-.5,n-.5,.22,"#eff3f1");
      return [board(n,svg,"Start with the gold diamond square empty beside the single notch"),
        board(n,tray+ring,"Leave the bottom right square empty beside the three notches")];
    }

    // Outline only exposed edges so adjacent cells read as one connected
    // slider. Keep a faint grid inside each shape for counting squares.
    function shape(mask,color,label) {
      const points=cells(mask);
      const has=(x,y)=>points.some(([a,b])=>a===x && b===y);
      let fill="",edge="";
      for (const [x,y] of points) {
        fill+="M"+x+" "+y+"h1v1h-1z";
        if (!has(x,y-1)) edge+="M"+x+" "+y+"h1";
        if (!has(x,y+1)) edge+="M"+x+" "+(y+1)+"h1";
        if (!has(x-1,y)) edge+="M"+x+" "+y+"v1";
        if (!has(x+1,y)) edge+="M"+(x+1)+" "+y+"v1";
      }
      let svg='<path d="'+fill+'" fill="'+color+'" stroke="#fff" stroke-opacity=".25" stroke-width=".03"/>'+
        '<path d="'+edge+'" fill="none" stroke="#364e60" stroke-linecap="round" stroke-width=".07"/>';
      if (label==="P") {
        // Every orientation has one 2 × 2 body and one projecting tip.
        const [x,y]=points.find(([x,y])=>has(x+1,y) && has(x,y+1) && has(x+1,y+1));
        const [a,b]=points.find(([u,v])=>u<x || u>x+1 || v<y || v>y+1);
        const radius=Math.min(.6,9/r.recipe.params.pitch);
        svg+=dot(x+1,y+1,radius+.04,"#895a13")+dot(x+1,y+1,radius,"#eff3f1");
        return svg+text(a+.5,b+.5,"P","#614006");
      }
      const cx=points.reduce((s,p)=>s+p[0],0)/points.length;
      const cy=points.reduce((s,p)=>s+p[1],0)/points.length;
      const distance=([x,y])=>(x-cx)**2+(y-cy)**2;
      const [x,y]=points.reduce((a,b)=>distance(a)<=distance(b)?a:b);
      return svg+text(x+.5,y+.5,label,"#fff");
    }
    let initial=tray;
    if (generated) packing.forEach((mask,i)=>{ initial+=shape(mask,r.parts[i+2].color,pieces[i+1]); });
    const key=mask=>shape(mask,r.parts[1].color,"P");
    return [board(n,initial+key(start),generated?"Starting packing with key P":"Starting position of key P"),
      board(n,tray+key(goal),"Final position of key P")];
  }
  function water(r) {
    const {n,start,goal}=r.layout, k=(n-1)/2, center=n/2;
    const engine=engines.breakwater, guard=r.recipe.params.rule==="Protected";
    const moving=r.recipe.params.mode==="Moving dot";
    const frame=s=>engine.frame(s,n,guard);
    // The half-cell offset is the lane between two aligned rows of posts.
    function exitPath(state,side) {
      const vertical=side==="north" || side==="south";
      const low=side==="north" || side==="west";
      const offset=[k-2,k-1].find(first=>range(k).every(i=>{
        const line=low?i:n-1-i;
        return [first,first+2].every(j=>vertical?state[line*n+j]==="H":state[j*n+line]==="V");
      }));
      const lane=offset+2, sign=low?-1:1, end=low?-.33:n+.33;
      const xy=(a,b)=>vertical?[a,b]:[b,a];
      const line=[center,center]+" "+xy(lane,center+sign*.5)+" "+xy(lane,end-sign*.22);
      const tip=[xy(lane-.18,end-sign*.32),xy(lane,end),xy(lane+.18,end-sign*.32)].join(" ");
      return '<polyline fill="none" stroke="#fff" stroke-width=".19" points="'+line+'"/>'+
        '<polyline fill="none" stroke="#006348" stroke-width=".10" points="'+line+'"/>'+
        '<polygon fill="#006348" points="'+tip+'"/>';
    }
    function draw(state) {
      const i=state.indexOf("."), col=i%n, row=Math.floor(i/n);
      let svg=rect(-.06,-.06,n+.12,n+.12,"#394e61",.09)+rect(col+.035,row+.035,.93,.93,"#fff6d9",.06);
      for (const [j,s] of Array.from(state).entries()) {
        if (s!=="V" && s!=="H") continue;
        const x=j%n,y=Math.floor(j/n),w=s==="V"?1:2,h=3-w;
        svg+=rect(x+.035,y+.035,w-.07,h-.07,s==="V"?"#72c8b7":"#88b9d5",.09);
        svg+=dot(x+w/2,y+h/2,.29,s==="V"?"#185b53":"#245571");
      }
      const edges=moving?[]:frame(state).open;
      for (const side of edges) svg+=exitPath(state,side);
      svg+=dot(col+.5,row+.5,.33,"#694410")+dot(col+.5,row+.5,.28,"#eeaa3d");
      return board(n,svg,"Dot in column "+(col+1)+", row "+(row+1)+
        (moving?"":". Open edges "+edges.map(s=>sideName[s]).join(" and ")));
    }
    return [draw(start),draw(goal)];
  }
  globalThis.PuzzleDiagrams=(r,container)=>{
    if (r.recipe.family==="roll") {
      container.replaceChildren();
      [r.layout.start,r.layout.goal].forEach((state,i)=>{
        const {svg,caption}=roll(state,r.walkthrough.at(i?-1:0).parts[1],i);
        const f=document.createElement("figure"), label=document.createElement("figcaption");
        f.innerHTML=svg;
        label.textContent=caption;
        f.append(label); container.append(f);
      });
      return;
    }
    const diagrams={sliders:slider,breakwater:water,ferry}[r.recipe.family]?.(r);
    container.replaceChildren();
    (r.diagrams||[]).forEach((diagram,i)=>{
      const f=document.createElement("figure"), g=document.createElement("pre");
      if (diagrams) {
        f.innerHTML=diagrams[i]; g.className="access";
      }
      g.textContent=i && r.recipe.form==="corners"?r.winText:diagram;
      const caption=document.createElement("figcaption");
      caption.textContent=i?"Win":"Start";
      f.append(g,caption); container.append(f);
    });
  };
})();
