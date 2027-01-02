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
  // Top view in millimeters. Draw the puck symbol slightly smaller than
  // the actual piece so a white margin separates it from walls in grayscale.
  function tilt(r) {
    const {rooms,start,goal,generated}=r.layout, {pitch:p}=r.recipe.params;
    const n=rooms[0].length, wall=3, span=n*p+wall, side=2*span+wall;
    const names=["Top left","Top right","Bottom left","Bottom right"];
    const ink="#294663", floor="#ffffff";
    let tray=rect(0,0,side,side,ink,1);
    const centers=rooms.map((room,i)=>{
      const x=wall+(i%2)*span, y=wall+Math.floor(i/2)*span;
      for (let j=0;j<n*n;j++) {
        const col=j%n, row=Math.floor(j/n);
        if (room[row][col]===".") tray+=rect(x+col*p,y+row*p,p,p,floor,0);
      }
      return cell=>[x+(cell%n+.5)*p,y+(Math.floor(cell/n)+.5)*p];
    });
    const mid=side/2;
    tray+='<polygon points="'+[[mid-5,0],[mid,wall],[mid+5,0]].join(" ")+'" fill="'+floor+'"/>';
    return [start,goal].map((state,index)=>{
      let svg=tray, label=(index?"Win":"Start")+". V-notch at the top.";
      state.forEach((cell,i)=>{
        if (generated && !index) {
          const [x,y]=centers[i](goal[i]);
          const points=TiltMesh.flag.map(([u,v])=>[x+p*u,y+p*v]);
          svg+='<polygon points="'+points.join(" ")+'" fill="#146253"/>';
        } else if (generated || cell!==goal[i]) {
          // A custom tray has rings at the starts. The original reusable
          // tray had rings at the goals and used the sheet to set up.
          const [x,y]=centers[i](generated?start[i]:goal[i]);
          svg+=dot(x,y,.3*p,"#146253")+dot(x,y,.3*p-1.5,floor);
        }
        const [x,y]=centers[i](cell);
        svg+=dot(x,y,.4*p,"#ac4a04");
        label+=" "+names[i]+" puck at row "+(Math.floor(cell/n)+1)+", column "+(cell%n+1)+".";
      });
      return board(side,svg,label);
    });
  }
  // The printed pads and bridges change with the seed. Show only the
  // top face, since a side view would imply an extra orientation rule.
  function track(r) {
    const {side,edges,from,to}=r.layout, {offset,one,six,pad,bridge,half}=engines.roll.marks;
    const ink="#17344f", paper="#ffffff";
    const center=id=>[id%side+.5,Math.floor(id/side)+.5];
    let base=rect(side/2-half,side/2-half,2*half,2*half,"#e1eaf0");
    for (const [a,b] of edges) {
      const [x,y]=center(a), [u,v]=center(b);
      base+=rect(Math.min(x,u)-bridge,Math.min(y,v)-bridge,
        Math.abs(u-x)+2*bridge,Math.abs(v-y)+2*bridge,ink,0);
    }
    for (const id of new Set(edges.flat())) {
      const [x,y]=center(id), inset=pad-.05;
      base+=rect(x-pad,y-pad,2*pad,2*pad,ink,.04)+rect(x-inset,y-inset,2*inset,2*inset,paper,.02);
    }
    return [from,to].map((at,i)=>{
      let svg=base;
      for (const id of [from,to]) {
        const [x,y]=center(id), die=id===at, color=die?paper:ink;
        if (die) svg+=rect(x-.5,y-.5,1,1,ink,.12);
        if (id===from) svg+=dot(x,y,die ? .109 : one,color);
        else {
          const d=die?1/3:offset;
          for (const u of [-d,d]) for (const v of [-d,0,d]) svg+=dot(x+u,y+v,die ? .109 : six,color);
        }
      }
      const caption=i?"Win · 6 on top":"Start · 1 on top";
      const label=caption+". Die on the "+(i?"six":"one")+"-dot square. Any side can face you.";
      return {svg:board(side,svg,label),caption};
    });
  }
  // Plan view in hundredths of a pitch, centered on a square handout.
  // Draw both pairings of every track directly from the selected layout.
  function loop(r) {
    const {cols,rows,shift,crossing,active,start,goal}=r.layout;
    const width=100*cols, height=100*rows, margin=100*LoopMesh.margin, side=width+2*margin;
    const radius=100*LoopMesh.radius, span=16.25; // End centres of the rounded handle
    const ink="#182e49", white="#ffffff", base="#f4f7f9";
    const point=([x,y])=>[+(x+margin).toFixed(2),+(y+(side-height)/2).toFixed(2)];
    const line=(pts,color=ink,w=200*LoopMesh.half)=>'<polyline fill="none" stroke="'+color+
      '" stroke-width="'+w+'" stroke-linejoin="round" stroke-linecap="round" points="'+pts.map(point).join(" ")+'"/>';
    function arc(x,y,dx,dy) {
      return range(9).map(i=>[x+dx*Math.cos(i*Math.PI/16),y+dy*Math.sin(i*Math.PI/16)]);
    }

    // Walk clockwise around the rim. The final join can wrap across the
    // top left corner. Round each bend before meeting the next port.
    const ports=[];
    const sides=[[0,0,0,-1,cols],[width,0,1,0,rows],[width,height,0,1,cols],[0,height,-1,0,rows]];
    for (const [x,y,u,v,n] of sides) for (let i=50;i<100*n;i+=100)
      ports.push({x:x-i*v,y:y+i*u,u,v});
    let boardTracks="";
    for (let i=shift;i<ports.length;i+=2) {
      const a=ports[i], b=ports[(i+1)%ports.length];
      const via=[a,b].map(({x,y,u,v})=>[x+20*u,y+20*v]);
      if (a.u!==b.u) via.splice(1,0,[via[a.u?0:1][0],via[a.v?0:1][1]]);
      const path=[[a.x,a.y],...via,[b.x,b.y]], bent=[path[0]];
      for (let j=1;j<path.length-1;j++) {
        const [x,y]=path[j], [l,t]=path[j-1], [h,k]=path[j+1];
        const dx=14*Math.sign((l-x)+(h-x)),dy=14*Math.sign((t-y)+(k-y));
        const bend=arc(x+dx,y+dy,-dx,-dy);
        bent.push(...(l===x?bend:bend.reverse()));
      }
      boardTracks+=line([...bent,path.at(-1)]);
    }
    return [start,goal].map((state,index)=>{
      let svg=rect(0,(width-height)/2,side,height+2*margin,"#869aad",10)+
        rect(2,(width-height)/2+2,side-4,height+2*margin-4,base,8)+boardTracks;
      const caption=index?"Win · Two flags and four dots":"Start · All six dots";
      let label=caption+".";
      for (let i=0;i<rows*cols;i++) {
        const x=i%cols*100+50, y=Math.floor(i/cols)*100+50;
        const bit=1<<i, s=state&bit?-1:1;
        if (crossing&bit) {
          // A white break in the lower strand makes the bridge legible
          // even on monochrome paper. Both strands continue straight.
          svg+=line([[x,y-50],[x,y+50]])+line([[x-19,y],[x+19,y]],base,20)+
            line([[x-50,y],[x+50,y]]);
          continue;
        }
        if (active&bit) svg+=dot(...point([x,y]),radius,"#74899c")+dot(...point([x,y]),radius-2.5,white);
        for (const d of [-1,1])
          svg+=line([[x,y-50*d],...arc(x+radius*d*s,y-radius*d,-radius*d*s,radius*d),[x+50*d*s,y]]);
        if (!(active&bit)) continue;
        const grip=[[x-span*s,y-span],[x+span*s,y+span]];
        svg+=line(grip,ink,14)+line(grip,"#ffc451",8);
        svg+=dot(...point([x+(start&bit?-35.5:35.5),y+35.5]),6.5,ink);
        const flagged=(start^goal)&bit;
        if (flagged) {
          const u=x+(goal&bit?35.5:-35.5), v=y-35.5;
          const flag=LoopMesh.pennant.map(([a,b])=>point([u+100*a,v-100*b]));
          svg+='<polygon points="'+flag.join(" ")+'" fill="#942f23"/>';
        }
        label+=" Row "+(1+Math.floor(i/cols))+", column "+(1+i%cols)+
          (flagged && index?" points to the flag.":" points to the dot.");
      }
      return {svg:board(side,svg,label),caption};
    });
  }
  // A tile's off-center nick distinguishes all eight poses, even in one
  // color. The strip below each tray shows a single flip on a fresh tile.
  function quilt(r) {
    const {cols,rows,start,goal}=r.layout, p=r.recipe.params.pitch;
    const ink="#17344f", white="#ffffff", side=400, mid=side/2;
    const square=r.parts[1], edge=square.size[0], left=mid-cols*50, width=100*edge/p;
    const polygon=(points,fill)=>'<polygon points="'+points.map(xy=>xy.map(n=>+n.toFixed(3))).join(" ")+'" fill="'+fill+'"/>';
    // The tile is a single extrusion. Its bottom vertices follow the
    // outline in order, preserving the exact cut on the printed part.
    const shape=square.v.filter(([,,z])=>!z).map(([x,y])=>[x/edge-.5,.5-y/edge]);
    function tile(x,y,w,pose,fill) {
      return polygon(shape.map(([u,v])=>{
        if (pose==="half") return [x-w*u,y-w*v];
        if (pose==="row") return [x+w*u,y-w*v];
        // Screen y grows down. Reflect in the rising diagonal.
        if (pose==="column") return [x-w*v,y-w*u];
        return [x+w*u,y+w*v];
      }),fill);
    }
    const tray=rect(left,0,100*cols,100*rows,ink,4)+
      polygon([[mid-500/p,0],[mid,200/p],[mid+500/p,0]],white);
    return [start,goal].map((mask,i)=>{
      const caption=i?"Win · Match every notch":"Start · All notches at top left";
      let svg=tray, label=caption+". Tray notch at the top.";
      for (let j=0;j<rows*cols;j++) {
        const row=Math.floor(j/cols), col=j%cols, turned=mask&(1<<j);
        svg+=tile(left+100*col+50,100*row+50,width,turned?"half":"start",turned?"#ffcd67":white);
        if (turned) label+=" Bottom edge near the right at row "+(row+1)+", column "+(col+1)+".";
      }
      if (i) label+=" All other notches stay at the top left.";
      label+=i?" Example column flip from Start puts the notch on the right edge near the bottom.":
        " Example row flip from Start puts the notch on the bottom edge near the left.";
      svg+=rect(0,316,side,84,"#e8eff2",4)+
        '<text x="95" y="358" fill="'+ink+'" font-size="24" font-weight="700" text-anchor="middle" dominant-baseline="central">'+
        (i?"Column flip":"Row flip")+'</text>'+
        tile(220,358,62,"start",ink)+tile(350,358,62,i?"column":"row",ink)+
        polygon([[265,355],[292,355],[292,346],[307,358],[292,370],[292,361],[265,361]],ink);
      // Draw short segments so the browser and vector PDF share the axis.
      for (let d=-27;d<=21;d+=12) {
        const point=a=>[220+a,358-(i?a:0)];
        svg+='<polyline fill="none" stroke="'+white+'" stroke-width="3.5" points="'+point(d)+" "+point(d+6)+'"/>';
      }
      return {svg:board(side,svg,label),caption};
    });
  }
  function blackout(r) {
    const {masks}=r.layout, n=r.recipe.params.side, count=masks.length;
    const navy="#17344f", blue="#336386", white="#ffffff", green="#105d54";
    const line=(pts,color,width=.09)=>'<polyline points="'+pts.join(" ")+'" stroke="'+color+'" stroke-width="'+width+'" fill="none"/>';
    // Show every opening, including those in the fixed tray. The interrupted
    // rim identifies the finger grips even on monochrome paper.
    const centers=count===3?[[1.4,3],[4.6,1.12],[4.6,4.38]]:
      count===4?[[1.4,1.12],[4.6,1.12],[1.4,4.38],[4.6,4.38]]:
      [[3,3],[.85,.85],[5.15,.85],[.85,5.15],[5.15,5.15]];
    const side=count===5?1.78:2.38, pitch=side/(n+1);
    let pieces="";
    masks.forEach((mask,i)=>{
      const x=centers[i][0]-side/2, y=centers[i][1]-side/2;
      if (!i) for (const sign of [-1,1]) {
        const edge=centers[i][1]+sign*(side/2+.14), grip=centers[i][1]+sign*side/6;
        pieces+=line([[x-.14,grip],[x-.14,edge],[x+side+.14,edge],[x+side+.14,grip]],navy,.12);
      }
      pieces+=rect(x,y,side,side,i?blue:navy,.03);
      let holes=0;
      for (let j=0;j<n*n;j++) if (mask[j]==="1") {
        pieces+=rect(x+(j%n+.72)*pitch,y+(Math.floor(j/n)+.72)*pitch,.56*pitch,.56*pitch,white,0);
        holes++;
      }
      if (i) pieces+=count===5?text(x<3?2.19:3.81,centers[i][1],holes,navy):
        text(centers[i][0],y+side+.34,holes,navy);
    });
    // A cut through one column illustrates the sightline, without drawing
    // any particular winning orientation or revealing the solution.
    let check="";
    for (const blocked of [false,true]) {
      const x=blocked?4.58:1.42, stop=Math.floor(count/2), dy=2.8/count;
      const color=blocked?green:navy, bottom=blocked?1.04+stop*dy:4.47;
      check+=rect(x-1.48,0,2.96,6,blocked?"#e4f4ed":"#eff3f8");
      for (let j=0;j<count;j++) {
        const y=1.04+j*dy, h=dy-.07, fill=j===count-1?navy:blue;
        if (blocked && j===stop) check+=rect(x-1.23,y,2.46,h,fill,.03);
        else for (const a of [-1.23,.34]) check+=rect(x+a,y,.89,h,fill,.03);
      }
      check+=line([[x,.24],[x,bottom]],navy,.095)+
        line([[x-.19,bottom-.22],[x,bottom],[x+.19,bottom-.22]],navy,.095);
      if (blocked) check+=line([[x-.33,4.86],[x-.10,5.08],[x+.35,4.60]],color,.14);
      else for (const d of [-1,1]) check+=line([[x-.24,4.84-d*.24],[x+.24,4.84+d*.24]],color,.12);
      check+=text(x,5.54,blocked?"Blocked":"Open",color);
    }
    const start="The tray has a rim. Numbers count the holes in each loose plate.";
    const win="Side view of one hole. Block every straight path through the stack.";
    return [{svg:board(6,pieces,start),caption:"Start · "+start},
      {svg:board(6,check,"Open on the left, blocked on the right. "+win),caption:"Win · "+win}];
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
    const family=r.recipe.family;
    if (family==="snake") {SnakePictures.show(r,container);return;}
    if (family==="roll" || family==="blackout" || family==="loop" || family==="quilt" || (family==="tilt" && r.layout.generated)) {
      container.replaceChildren();
      const examples=family==="quilt"?quilt(r):
        family==="loop"?loop(r):
        family==="blackout"?blackout(r):
        family==="tilt"?tilt(r).map((svg,i)=>({svg,caption:i?"Win · Hide all four flags":"Start · One puck per circle"})):
        r.layout.generated?track(r):
        [r.layout.start,r.layout.goal].map((state,i)=>roll(state,r.walkthrough.at(i?-1:0).parts[1],i));
      for (const {svg,caption} of examples) {
        const f=document.createElement("figure"), label=document.createElement("figcaption");
        f.innerHTML=svg;
        label.textContent=caption;
        f.append(label); container.append(f);
      }
      return;
    }
    const diagrams={sliders:slider,breakwater:water,ferry,tilt}[r.recipe.family]?.(r);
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
