// Snake · 36 cubes on one elastic cord. Fold the brick into a picture.
// snake-search.js counts folds, snake-motion.js replays the hand moves and
// snake-mesh.js builds the cubes. This file picks a chain and explains it.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,dark}=PuzzleLab, {range}=G;
  const own="Your drawing", cubes=36, middle=18, view={yaw:.5,tilt:.42};
  // The front of the picture is red and the rest is blue. The brick is a jumble
  // of both, and a finished picture shows one clean red face.
  const red=colors[3], blue=colors[1], yellow=colors[0];
  const number=n=>n.toLocaleString("en-US");

  // A path is its first cell and then one letter per step.
  const ways={E:[1,0,0],W:[-1,0,0],N:[0,1,0],S:[0,-1,0],U:[0,0,1],D:[0,0,-1]};
  const step=(p,d)=>p.map((v,i)=>v+ways[d][i]);
  function readPath(text) {
    const path=[[...text.slice(0,3)].map(Number)];
    for (const d of text.slice(3)) path.push(step(path.at(-1),d));
    return path;
  }
  const writePath=path=>path[0].join("")+path.slice(1).map((p,i)=>
    Object.keys(ways).find(d=>step(path[i],d).join()===p.join())).join("");

  // A route takes two characters per move: the joint in base 36, then the turn,
  // in capitals when the joint is pulled open. "*" turns the whole snake once,
  // at its most open. "|" stands there when no such turn is needed.
  const quarters=[1,-1,2,-2], angles=[Math.PI/2,2*Math.PI/3,Math.PI];
  const writeRoute=moves=>moves.map((m,i)=>m.type==="turn"?
    "*"+m.axis.map(v=>"-0+"[1+Math.sign(Math.round(9*v))]).join("")+
      angles.findIndex(a=>Math.abs(a-m.angle)<1e-6)+m.shift.map(v=>(v+middle).toString(36)).join(""):
    (m.phase==="close" && i && moves[i-1].phase==="open" && moves[i-1].type!=="turn"?"|":"")+
      m.joint.toString(36)+"abcdABCD"[quarters.indexOf(m.k)+4*m.s]).join("");
  function readRoute(text) {
    if (!/^(?:\*[-0+]{3}[012][0-9a-z]{3}|\||[0-9a-y][a-dA-D])+$/.test(text)) throw Error("Check the folding route of this drawing.");
    const moves=[];
    let phase="open";
    for (const [all,axis,angle,shift,joint,turn] of text.matchAll(/\*([-0+]{3})(.)(.{3})|\||(.)([a-dA-D])/g)) {
      if (joint) {
        const j=parseInt(joint,36), code="abcdABCD".indexOf(turn);
        moves.push({type:"swivel",phase,joint:j,k:quarters[code%4],s:code>>2,side:j+1>cubes/2?"end":"start"});
        continue;
      }
      if (all!=="|") {
        const v=[...axis].map(c=>"-0+".indexOf(c)-1), d=Math.hypot(...v);
        if (!d) throw Error("Check the folding route of this drawing.");
        moves.push({type:"turn",phase,axis:v.map(x=>x/d),angle:angles[angle],shift:[...shift].map(c=>parseInt(c,36)-middle)});
      }
      phase="close";
    }
    return moves;
  }
  // The route must be legal and must end in the picture, upright.
  function checked(e) {
    const end=SnakeMotion.verify(e,e.moves).ok && SnakeMotion.pose(e,e.moves,e.moves.length);
    if (!end || end.some((c,i)=>c.t.join()!==e.target[i].join())) throw Error("This folding route does not reach the picture.");
    return e;
  }

  let chains;
  function catalog() {
    if (!chains) {
      chains=Object.entries(SnakeCatalog).flatMap(([shape,rows])=>rows.map(
        ([deadEnds,targetFolds,targetFoldsRot,brickFolds,brickFoldsRot,target,brick,route],i)=>{
          const path=readPath(target);
          return {id:shape+" "+(i+1),shape,turns:ShapeSnake.turnsOf(path),target:path,brick:readPath(brick),
            targetFolds,targetFoldsRot,brickFolds,brickFoldsRot,deadEnds,route};
        }));
      ShapeSnake.load(chains);
    }
    return chains;
  }
  function pick(level,seed,shape) {
    catalog();
    const e=ShapeSnake.pick({level,seed,shape});
    e.moves??=readRoute(e.route);
    return e;
  }

  // How many snakes a picture has, in all or at one level.
  function choices(shape,level) {
    if (shape===own) return 1;
    const all=catalog().filter(e=>e.shape===shape);
    return level===undefined?all.length:new Set(range(60).map(seed=>pick(level,seed,shape))).size;
  }

  // "XX.XX/XXXXX/… ESSC…E route". Nothing in the text is taken on trust: the
  // folds are counted again and the route is replayed.
  const drawn=new Map();
  function readDrawing(text) {
    if (!text) throw Error("Draw a picture first. It needs exactly 18 squares.");
    if (!drawn.has(text)) {
      const [rows,turns,route,...rest]=String(text).split(" ");
      if (rest.length || !/^E[SC]{34}E$/.test(turns) || !route) throw Error("This drawing is incomplete. Draw it again.");
      const A=ShapeSnake.solid(ShapeSnake.drawing(rows.split("/"))), B=ShapeSnake.solid(ShapeSnake.BRICK);
      const a=ShapeSnake.count(A,turns,1e6,3e6), b=ShapeSnake.count(B,turns,1e6,3e6);
      if (!a.exact || !b.exact || !a.fold || !b.fold) throw Error("This chain does not fold into the drawing and the brick.");
      const deadEnds=ShapeSnake.grade(A,turns,3e6);
      if (!Number.isFinite(deadEnds)) throw Error("This chain is too tangled to grade. Draw again.");
      const e={shape:own,turns,target:a.fold,brick:b.fold,targetFolds:a.folds,targetFoldsRot:a.foldsRot,
        brickFolds:b.folds,brickFoldsRot:b.foldsRot,deadEnds,route,moves:readRoute(route)};
      if (drawn.size>7) drawn.delete(drawn.keys().next().value);
      drawn.set(text,checked(e));
    }
    return drawn.get(text);
  }

  // Rotations are nine numbers, row by row.
  const mul=(A,B)=>range(9).map(i=>{const r=3*Math.floor(i/3),c=i%3; return A[r]*B[c]+A[r+1]*B[c+3]+A[r+2]*B[c+6];});
  const act=(R,[x,y,z])=>[R[0]*x+R[1]*y+R[2]*z,R[3]*x+R[4]*y+R[5]*z,R[6]*x+R[7]*y+R[8]*z];
  const spin=(v,R,h)=>v.map(([x,y,z])=>act(R,[x-h,y-h,z-h]).map(a=>a+h));

  // How each printed cube sits in the brick. An end cube spins freely on the
  // cord, so its open pocket can face a neighbour in both solids.
  function seat(e) {
    const end=SnakeMotion.pose(e,e.moves,e.moves.length);
    const has=cells=>{const s=new Set(cells.map(String)); return p=>s.has(p.map(x=>Math.round(x)).join());};
    const inBrick=has(e.brick), inGoal=has(e.target);
    return e.brick.map((p,i)=>{
      const prev=i && G.sub(e.brick[i-1],p), next=i<cubes-1 && G.sub(e.brick[i+1],p);
      const type={E:"End",S:"Straight",C:"Corner"}[e.turns[i]];
      let open;
      if (type==="End") {
        const score=d=>2*inGoal(e.target[i].map((v,k)=>v+act(end[i].R,d)[k]))+inBrick(p.map((v,k)=>v+d[k]));
        open=Object.values(ways).filter(d=>!G.dot(d,prev||next)).reduce((a,b)=>score(b)>score(a)?b:a);
      }
      return SnakeMesh.orient(type,prev,next,open).flat();
    });
  }
  // Keep the middle cube in place and the lowest corner on the table.
  function stand(list,pitch,side) {
    const [x,y]=list[middle].t;
    const low=Math.min(...list.map(({R,t})=>t[2]*pitch-side/2*(Math.abs(R[6])+Math.abs(R[7])+Math.abs(R[8]))));
    return list.map(({t})=>[(t[0]-x)*pitch,(t[1]-y)*pitch,t[2]*pitch-low]);
  }
  // The goal tray lies to the right of the cubes, as the empty shape to fill.
  function beside(tray,cubesNow) {
    const {lo,size}=G.bounds(cubesNow.flatMap(p=>p.v.map(v=>v.map((x,k)=>x-p.size[k]/2+p.center[k]))));
    return {...tray,center:[lo[0]+size[0]+14+tray.size[0]/2,lo[1]+size[1]/2,tray.size[2]/2]};
  }
  const moves=(m,i)=>m.type==="turn" || (m.side==="end"?i>m.joint:i<=m.joint);

  const a=name=>(/^[AEIOU]/i.test(name)?"an ":"a ")+name;
  function words(e) {
    const {size}=G.bounds(e.target), deep=size[1]+1;
    const name=e.shape===own?"picture":/^(T-rex|Letter .)$/.test(e.shape)?e.shape.replace("L","l"):e.shape.toLowerCase();
    return {name,some:e.shape===own?"your picture":a(name),the:"the "+name,thick:deep+(deep===2?" cubes thick":" cubes deep")};
  }
  function where([x,y,z]) {
    return ["bottom","middle","top"][z]+" layer, "+["front","middle","back"][y]+" row, "+
      ["first","second","third","last"][x]+" from the left";
  }
  // Seen from the cubes that turn, a positive quarter is counterclockwise.
  function caption(e,i) {
    const m=e.moves[i];
    if (m.type==="turn") return "Turn the whole snake in your hands until it points the way it does here. Nothing folds in this step.";
    const last=m.side==="end", n=last?cubes-1-m.joint:m.joint+1, it=n===1?"it":"them";
    const group=n===1?(last?"the last cube":"cube 1"):"the "+(last?"last ":"first ")+n+" cubes";
    const cells=SnakeMotion.pose(e,e.moves,i).map(c=>c.t), centre=cells[middle];
    const jar=m.k>0?", like opening a jar":", like closing a jar";
    // Say which way for half a turn only if the other way is blocked.
    const either=Math.abs(m.k)===2 && SnakeMotion.stretch(cells.map(p=>G.sub(p,centre)),m.joint,-m.k,m.s,0,m.s)===m.s;
    const turn=(Math.abs(m.k)===2?"half a turn":"a quarter turn")+(either?"":jar);
    return m.s?"Pull "+group+" one cube away. Give "+it+" "+turn+", then let "+it+" close.":
      "Give "+group+" "+turn+".";
  }
  function narrate(e,{the}) {
    const turn=e.moves.findIndex(m=>m.phase==="close");
    return e.moves.map((m,i)=>(i===turn?"The brick is open. Now fold "+the+". ":"")+caption(e,i)+
      (i===e.moves.length-1?" That’s "+the+". You win!":""));
  }
  const plural=(n,one)=>n+" "+one+(n===1?"":"s");
  function foldNote(e,{the}) {
    const make=(n,what)=>n===1?"One fold makes "+what:n+" different folds make "+what;
    const both=e.targetFoldsRot>e.targetFolds;
    const group=e.shape===own?null:catalog().filter(x=>x.shape===e.shape).map(x=>x.deadEnds);
    return make(e.targetFolds,the)+(both?", and its mirror image works too":"")+". "+make(e.brickFolds,"the brick")+". "+
      "A computer counted every fold. Trying folds blindly from the easier end runs into "+number(e.deadEnds)+" dead ends. "+
      (!group?"Difficulty levels do not apply to a drawing.":
      group.length===1?"This is the only checked chain for "+the+", so every level uses it.":
      "The "+group.length+" checked chains for "+the+" range from "+number(Math.min(...group))+" to "+number(Math.max(...group))+".");
  }
  function threading(e,params,{the}) {
    const c=SnakeMesh.cord(e,params), marks=c.marks.map(m=>m.at);
    const order=e.turns.match(/E|S+|C+/g).map(s=>s[0]==="E"?"end":plural(s.length,s[0]==="S"?"straight":"corner")).join(", ");
    return "This puzzle has been checked on the computer but not test-printed yet. Print one cube of each kind first to check the cord and the fit. Print the parts as they lie, without supports. The number in a cube’s name is its place on the cord. Full rows on the print plate run in that order too, left to right from the front. "+
      "The front of the picture is red and the rest is blue. With one filament at a time, print the red cubes and the blue cubes in two runs. All in one color makes a harder puzzle. "+
      "Cut "+c.cut+" mm of round elastic cord, "+params.cord+" mm thick. "+
      "Tie a double overhand knot in one end. Ink the slack cord at "+marks.join(", ")+" and "+Math.round(c.relaxed)+" mm from it. "+
      "Feed the other end into the pocket of an end cube and pull the knot home. "+
      "Add the cubes in this order, any way round: "+order+". "+
      "After every sixth cube, pull until the next mark reaches the last hole and clip a clothes peg on the cord there. It holds the pull while you add the next six. "+
      "Tie the second knot at the last mark and let it snap into the last pocket. "+
      "Turn both pockets toward a neighboring cube. "+
      "Check the pull before you trim: hold the snake up by one end. Every joint should stay closed, and open by one whole cube when you pull it. If gaps show, tie the knot 10 mm shorter. If a joint will not open that far, tie it 10 mm longer."+
      (SnakeMesh.outline(e.target)?" The tray is optional. It holds the finished "+the.slice(4)+" on its back.":"");
  }

  // Underside label on the goal tray. Its outline is not convex, so engrave a
  // plain rectangle and fill the rest of the floor around it.
  function identify(result,recipe) {
    const index=cubes, tray=result.parts[index];
    if (!tray || recipe.mark==="none") return;
    const {pitch,clearance,cord}=recipe.params, {entry}=result;
    const flat=new Set(entry.target.map(([x,,z])=>x+","+z)), low=G.bounds(entry.target).lo;
    const title=["SNAKE",entry.shape===own?"OWN DRAWING":entry.shape.toUpperCase()];
    const more=recipe.mark==="specs"?["SEED "+recipe.seed,"P"+pitch+" C"+clearance+" CORD "+cord]:[];
    const texts=[[...title,"ALL POTENTIAL","PUZZLES",...more],[title.join(" / "),"ALL POTENTIAL PUZZLES",...more]];
    const raster=lines=>{
      const rows=lines.map(PuzzleLettering.raster), width=Math.max(...rows.map(r=>r[0].length));
      return rows.flatMap((r,i)=>[...(i?Array(3).fill(""):[]),...r.map(s=>".".repeat((width-s.length)>>1)+s)]).map(s=>s.padEnd(width,"."));
    };
    let best=null;
    for (const at of flat) {
      const [x,z]=at.split(",").map(Number);
      for (let w=1,top=99;flat.has((x+w-1)+","+z) && top;w++) {
        let h=0; while (h<top && flat.has((x+w-1)+","+(z+h))) h++;
        top=h;
        for (const lines of texts) {
          const rows=raster(lines), pixel=Math.min(.65,Math.floor(100*Math.min((w*pitch-3)/rows[0].length,(h*pitch-3)/rows.length))/100);
          if (!best || pixel>best.pixel) best={pixel,lines,rows,x:x+w/2-low[0],z:z+h/2-low[2]};
        }
      }
    }
    if (!(best?.pixel>=.44)) return;
    const {lines,rows,pixel}=best, size=[rows[0].length,rows.length].map(n=>n*pixel+1.6);
    const middleOf=[best.x*pitch+tray.inset[0],best.z*pitch+tray.inset[1]];
    const mesh=new G.Mesh(), put=(f,v)=>mesh.tri(...f.map(i=>v[i]));
    const stock=G.part("Label",G.loft([G.rectangle(...size),0],[G.rectangle(...size),1]),dark,[0,0,0]);
    const cut=engraveBottom(stock,rows,pixel,.6), corner=middleOf.map((c,i)=>c-size[i]/2);
    const v=cut.v.map(([x,y,z])=>[x+corner[0],y+corner[1],z]);
    for (const f of cut.f) if (f.every(i=>v[i][2]<1)) put(f,v);
    const next=new Map();
    for (const f of tray.f) {
      if (!f.every(i=>tray.v[i][2]===0)) {put(f,tray.v); continue;}
      f.forEach((p,i)=>{const q=f[(i+1)%3]; if (next.get(q)===p) next.delete(q); else next.set(p,q);});
    }
    result.parts[index]={...tray,...fill(mesh,tray.v,tray.f,corner,size)};
    recipe.engraving={part:tray.name,lines,pixel,depth:.6};
    result.labelIndex=index;
    result.print+=" The underside of the tray carries the puzzle name. Check the first layers for the "+pixel+" mm strokes.";
  }
  // The tray's floor is a face with a hole in it. Join hole and rim with one
  // cut, then clip ears.
  function fill(mesh,v,f,[x,y],[w,h]) {
    const links=new Map();
    for (const t of f) if (t.every(i=>v[i][2]===0)) t.forEach((p,i)=>links.set(p+","+t[(i+1)%3],[p,t[(i+1)%3]]));
    const next=new Map([...links.values()].filter(([p,q])=>!links.has(q+","+p)));
    // Seen from below the rim runs clockwise in plan. Work in plan and flip.
    const rim=[];
    for (let p=next.keys().next().value;rim.length<next.size;p=next.get(p)) rim.push(v[p].slice(0,2));
    rim.reverse();
    const hole=[[x,y],[x,y+h],[x+w,y+h],[x+w,y]];
    const turn=([a,b],[c,d],[e,g])=>(c-a)*(g-b)-(d-b)*(e-a);
    const apart=(p,q,a,b)=>p===a||p===b||q===a||q===b||turn(p,q,a)*turn(p,q,b)>0||turn(a,b,p)*turn(a,b,q)>0;
    const walls=[rim,hole].flatMap(l=>l.map((p,i)=>[p,l[(i+1)%l.length]]));
    const cuts=rim.flatMap((p,i)=>hole.map((q,j)=>[Math.hypot(p[0]-q[0],p[1]-q[1]),i,j])).sort((a,b)=>a[0]-b[0]);
    const [,i,j]=cuts.find(([,i,j])=>walls.every(([p,q])=>apart(rim[i],hole[j],p,q)));
    const loop=[...rim.slice(i),...rim.slice(0,i+1),...hole.slice(j),...hole.slice(0,j+1)];
    while (loop.length>=3) {
      const k=loop.findIndex((b,k)=>{
        const a=loop[(k+loop.length-1)%loop.length], c=loop[(k+1)%loop.length];
        return turn(a,b,c)>1e-9 && !loop.some(p=>p.join()!==a.join() && p.join()!==b.join() && p.join()!==c.join() &&
          turn(a,b,p)>=-1e-9 && turn(b,c,p)>=-1e-9 && turn(c,a,p)>=-1e-9);
      });
      if (k<0) throw Error("The label does not fit this tray. Turn off engraving.");
      const t=[loop[(k+loop.length-1)%loop.length],loop[k],loop[(k+1)%loop.length]];
      mesh.tri(...t.reverse().map(p=>[...p,0]));
      loop.splice(k,1);
    }
    return {v:mesh.v,f:mesh.f};
  }

  // Spread the brick so that every cube shows its holes, above the tray.
  function exploded({walkthrough,parts}) {
    const brick=walkthrough[0].parts, at=G.bounds(brick.map(p=>p.center)), [x,y]=at.lo.map((v,i)=>v+at.size[i]/2);
    const tray=parts[cubes], lift=tray?45:0;
    return [...brick.map(p=>G.assemble({...p,center:[1.8*(p.center[0]-x),1.8*(p.center[1]-y),1.8*p.center[2]+lift]})),
      ...(tray?[G.assemble({...tray,center:[0,0,tray.size[2]/2]})]:[])];
  }

  // The moving model for lab/engine/check.js. Places count moves along the route.
  // A hand can go on or back. Blocked are the next turn without its pull, and
  // joints that stay jammed even when they are pulled one cube open. Turns that
  // only brush a corner are left out, since the bevels and the cord may let them by.
  function rig(e,parts,seats,pitch) {
    const list=e.moves, n=list.length, off=Object.fromEntries(parts.slice(cubes).map(p=>[p.name,false]));
    const tidy=rows=>Object.fromEntries(rows.flatMap(({R,t},i)=>{
      const M=mul(R,seats[i]), c=act(M,parts[i].center);
      return [[parts[i].name,{matrix:M,t:t.map((v,k)=>v*pitch-c[k])}]];
    }));
    const at=(route,i,t=0)=>tidy(SnakeMotion.pose(e,route,i,t));
    const only=(pose,m)=>Object.fromEntries(Object.entries(pose).filter((_,i)=>moves(m,i)));
    // Way-points every 7.5 degrees, and where a pull starts and ends.
    function path(route,i) {
      const m=route[i], turns=12*Math.abs(m.k||1);
      if (m.type==="turn") return [{},at(route,i,1)];
      const ts=m.s?[.125,.25,...range(turns).map(k=>.25+(k+1)/turns/2),.875,1]:range(turns).map(k=>(k+1)/turns);
      return [{},...ts.map(t=>only(at(route,i,t),m))];
    }
    const routes=list.map((m,i)=>path(list,i));
    const back=i=>{const p=routes[i], m=list[i], from=m.type==="turn"?at(list,i):only(at(list,i),m); return [{},...p.slice(1,-1).reverse(),from];};
    function blocked({at:i}) {
      if (i===n) return [];
      const out=[], cells=SnakeMotion.pose(e,list,i).map(c=>c.t.map(Math.round)), now=cells.map(p=>G.sub(p,cells[middle]));
      // Show the spot where the two sides overlap most, and count it only from 3 mm.
      function attempt(id,m) {
        const axis=G.sub(now[m.joint+1],now[m.joint]), e1=axis[0]?[0,1,0]:[1,0,0], e2=G.cross(axis,e1);
        const flat=j=>{const d=G.sub(now[j],now[m.joint]); return [G.dot(d,e1),G.dot(d,e2),G.dot(d,axis)+(j>m.joint?m.s:0)];};
        const held=range(m.joint+1).map(flat), turned=range(cubes-1-m.joint).map(j=>flat(m.joint+1+j));
        const clash=t=>Math.max(0,...held.flatMap(a=>turned.filter(b=>b[2]===a[2]).map(b=>SnakeMotion.depth(a[0],a[1],b[0],b[1],m.k*t*Math.PI/2))));
        const worst=range(13).map(k=>k/12).reduce((a,b)=>clash(b)>clash(a)?b:a);
        if (clash(worst)*pitch<3) return false;
        const route=[...list.slice(0,i),m], eased=.5-Math.sin(Math.asin(1-2*worst)/3), t=m.s?.25+eased/2:eased;
        out.push({id,dense:true,path:[{},only(at(route,i,t),m)]});
        return true;
      }
      const m=list[i];
      if (m.s && SnakeMotion.stretch(now,m.joint,m.k,0)<0) attempt("turn joint "+(m.joint+1)+" without a pull",{...m,s:0});
      for (let k=0,found=0;k<cubes-1 && found<2;k++) {
        const joint=(11*k+7*i)%(cubes-1);
        if (SnakeMotion.stretch(now,joint,1,1)>=0) continue;
        found+=attempt("joint "+(joint+1)+" pulled open",{type:"swivel",phase:m.phase,joint,k:1,s:1,side:joint+1>cubes/2?"end":"start"});
      }
      return out;
    }
    return {start:{at:0},solution:range(n).map(i=>"step "+(i+1)),won:({at:i})=>i===n,pose:({at:i})=>({...at(list,i),...off}),
      moves:({at:i})=>[...(i<n?[{id:"step "+(i+1),to:{at:i+1},dense:true,path:routes[i]}]:[]),...(i?[{id:"back "+i,to:{at:i-1},dense:true,path:back(i-1)}]:[])],
      blocked,assembly:false,assemblyNote:"threaded on a cord, so straight pulls do not apply. shape-snake/parts_check.py checks the bore, bends and knots"};
  }

  // Easy pictures first, by the dead ends of their middle chain.
  const effort=shape=>{const rows=SnakeCatalog[shape].map(r=>r[0]).sort((a,b)=>a-b); return rows[rows.length>>1];};
  const fields=[["shape","Shape",[...Object.keys(SnakeCatalog).sort((a,b)=>effort(a)-effort(b)),own]]];
  engines.snake={
    title:"Snake",subtitle:"Fold it into a heart",own,view,fields,
    printFields:[["pitch","Cube size (mm)",16,20,2],["clearance","Gap per side (mm)",.1,.3,.05],["cord","Cord thickness (mm)",2.5,3,.5]],
    defaults:(level,size)=>({shape:"Heart",drawing:"",pitch:[16,18,20][size],clearance:.1,cord:2.5}),
    // The picture menu is always on show, so the expert list leaves it out.
    inactive:()=>["shape"],
    writePath,writeRoute,readPath,readRoute,readDrawing,checked,catalog,choices,pick,identify,exploded,
    page:{
      note:"Choose the picture above. The difficulty level picks a group of snakes for it and the seed picks one of them.",
      steps:result=>[
        "Start with the solid brick, 4 × 3 × 3 cubes. A loose, half-folded snake is just as good a start.",
        "Turn the snake where two cubes meet. Every cube stays on the cord and in its place in the line.",
        "If a turn catches on other cubes, pull that joint one cube apart, turn it there and let it close.",
        "Win when all 36 cubes make the "+result.picture+" in the Win picture, with no gaps and no cube left over."+
          (SnakePictures.even(result.solids[1])?"":" The small drawing shows its back.")
      ],
      info:result=>result.info,
      kit:result=>result.kitNote
    },
    // Another seed is only worth a click if it brings another chain.
    nextSeed({shape},current,fresh,level) {
      if (shape===own) return current;
      const now=pick(level,current,shape);
      return range(200).map(i=>(fresh+i)%1000000).find(seed=>pick(level,seed,shape)!==now)??fresh;
    },
    build({shape,drawing,pitch,clearance,cord},level,seed) {
      const entry=shape===own?readDrawing(drawing):pick(level,seed,shape);
      const params={cube:pitch,gap:2*clearance,cord,tray:1}, text=words(entry), {the,some,thick,name}=text;
      const parts=SnakeMesh.kit(entry,params);
      const front=Math.min(...entry.target.map(p=>p[1]));
      parts.forEach((p,i)=>{
        if (i>=cubes) {p.color=dark; return;}
        const face=entry.target[i][1]===front;
        p.color=face?red:blue; p.name+=face?" red":" blue";
      });
      const side=parts[0].size[0], seats=seat(entry), turned=new Map();
      // At rest a cube has one of 24 poses. Equal poses share their points.
      const points=(i,R)=>{
        const key=entry.turns[i]+R;
        if (!turned.has(key)) turned.set(key,spin(parts[i].v,R,side/2));
        return turned.get(key);
      };
      const startText="Start with the solid brick, 4 × 3 × 3 cubes.";
      const winText="Make "+some+", "+thick+", using all 36 cubes.";
      const says=["Start with the solid brick. Cube 1 is dark here. It is in the "+where(entry.brick[0])+". Count from there. Yellow shows what to turn.",
        ...narrate(entry,text)];
      const walkthrough=says.map((caption,i)=>{
        const list=SnakeMotion.pose(entry,entry.moves,i), centers=stand(list,pitch,side), m=entry.moves[i-1];
        const now=list.map(({R},j)=>({...parts[j],v:points(j,mul(R,seats[j])),center:centers[j]}));
        return {caption,duration:!m?700:m.type==="turn"?1300:m.s?1500:1000,
          parts:[...now,...parts.slice(cubes).map(p=>beside(p,now))]};
      });
      const n=entry.targetFolds;
      return {parts,walkthrough,path:entry.moves,entry,seats,
        layout:{shape:entry.shape,turns:entry.turns,brick:writePath(entry.brick),picture:writePath(entry.target),
          folds:[n,entry.targetFoldsRot],brickFolds:[entry.brickFolds,entry.brickFoldsRot],deadEnds:entry.deadEnds,route:entry.route},
        reusable:false,rig:()=>rig(entry,parts,seats,pitch),metric:[number(entry.deadEnds),"dead ends, folding blind"],secondary:[n,n===1?"way to fold it":"ways to fold it"],
        ...(entry.shape===own?{}:{difficulty:{metric:"Folding blind",value:entry.deadEnds,unit:"dead ends"}}),
        difficultyNote:foldNote(entry,text),
        picture:name,
        info:entry.shape+" · "+thick+" · 36 cubes",
        scoreNote:plural(n,"way")+" to fold it · "+number(entry.deadEnds)+" dead ends",
        kitNote:"Nobody has test-printed this puzzle yet. Keep the cubes. Another snake needs them threaded in another order, and may need a few more of one kind.",
        startText,winText,setupText:startText,diagrams:["Solid brick, 4 × 3 × 3 cubes",entry.shape+", "+thick],
        // The pictures get the filled cells in a fixed order, never the chain.
        solids:[entry.brick,entry.target].map(path=>[...path].sort((p,q)=>p[2]-q[2]||p[1]-q[1]||p[0]-q[0])),
        rules:"The cubes stay on the cord. Turn the snake where two cubes meet. If a turn catches, pull that joint one cube apart, turn it and let it close. Use every cube and leave no gaps. "+
          "A loose snake is as good a start as the brick, since every turn can be undone. The brick is a puzzle of its own: to get it back, follow How to solve in reverse.",
        print:threading(entry,params,text),
        solution:says[0].replace(" is dark here. It","").replace(" Yellow shows what to turn.","")+"\n\n"+says.slice(1).map((s,i)=>(i+1)+". "+s).join("\n")};
    },
    // One rigid move: pull apart, turn about the cord, close.
    pose(result,index,t) {
      // The tray shows at the start and at the end, and is out of the way between.
      const last=result.walkthrough.length-1, still=i=>{const {parts}=result.walkthrough[i]; return i && i<last?parts.slice(0,cubes):parts;};
      if (!index || t>=1) return still(index);
      if (t<=0) return still(index-1);
      const before=result.walkthrough[index-1].parts.slice(0,cubes);
      const {entry,seats,parts,recipe}=result, m=entry.moves[index-1], side=parts[0].size[0];
      const list=SnakeMotion.pose(entry,entry.moves,index-1,t), centers=stand(list,recipe.params.pitch,side);
      return before.map((p,i)=>({...p,center:centers[i],v:moves(m,i)?spin(parts[i].v,mul(list[i].R,seats[i]),side/2):p.v}));
    },
    // Fit every pose of the route once, as seen in the default view.
    bounds({entry,parts,recipe,walkthrough}) {
      const {yaw,tilt}=view, c=Math.cos(yaw), s=Math.sin(yaw), a=Math.cos(tilt), b=Math.sin(tilt);
      const axes=[[c,s,0],[-s*b,c*b,a],[s*a,-c*a,b]], lo=[1e9,1e9,1e9], hi=[-1e9,-1e9,-1e9];
      const {pitch}=recipe.params, side=parts[0].size[0];
      entry.moves.forEach((m,i)=>[0,.3,.5,.7,1].forEach(t=>stand(SnakeMotion.pose(entry,entry.moves,i,t),pitch,side).forEach(p=>
        axes.forEach((d,k)=>{const v=G.dot(p,d); lo[k]=Math.min(lo[k],v); hi[k]=Math.max(hi[k],v);}))));
      for (const {parts:all} of [walkthrough[0],walkthrough.at(-1)]) for (const p of all.slice(cubes)) for (const x of [-1,1]) for (const y of [-1,1])
        axes.forEach((d,k)=>{const v=G.dot([p.center[0]+x*(p.size[0]-side)/2,p.center[1]+y*(p.size[1]-side)/2,0],d); lo[k]=Math.min(lo[k],v); hi[k]=Math.max(hi[k],v);});
      const center=range(3).map(i=>axes.reduce((sum,d,k)=>sum+d[i]*(lo[k]+hi[k])/2,0));
      return {center,span:Math.max(hi[0]-lo[0],hi[1]-lo[1])+1.7*side,floor:0};
    },
    // Colours while stepping through. The finished picture shows its own.
    shade({entry,parts},index,t,i) {
      const m=entry.moves[index-1], own=parts[i].color;
      if (i>=cubes || index===entry.moves.length && t>=1) return own;
      return !i?dark:m && m.type!=="turn" && moves(m,i)?yellow:own;
    }
  };
})();
