// Crossed bars. Rules, exact solver and seeded generator shared by Flush and Drawers.
// Upper bars slide left and right and carry windows. Lower bars slide front to back and
// carry one pin under every window. rule[i*ny+j][u*m+v] is 1 where pin j may stand in
// window i, with upper bar i at stop u and lower bar j at stop v.
(() => {
  "use strict";
  const range=n=>Array.from({length:n},(_,i)=>i);

  // Every wall must touch the window frame along a full cell side. Corner contact would
  // leave a thin neck, and no contact would leave a loose island.
  function anchored(rule,m) {
    const seen=new Uint8Array(m*m),queue=[];
    const visit=(x,y)=>{
      const k=x*m+y;
      if (x<0 || y<0 || x>=m || y>=m || rule[k] || seen[k]) return;
      seen[k]=1; queue.push(k);
    };
    for (const t of range(m)) {visit(t,0);visit(t,m-1);visit(0,t);visit(m-1,t);}
    for (const k of queue) {
      const y=k%m,x=(k-y)/m;
      visit(x-1,y);visit(x+1,y);visit(x,y-1);visit(x,y+1);
    }
    return rule.every((open,k)=>open || seen[k]);
  }

  // A position is one number with a base-m digit per bar, upper bars first. hits[s] counts
  // the pins standing in walls, so one edited wall updates only the positions that use it.
  function space({nx,ny,m,rule}) {
    const n=nx+ny,size=m**n,stride=range(n).map(i=>m**i);
    const digits=new Uint8Array(size*n),hits=new Uint8Array(size);
    for (let s=0;s<size;s++) for (let i=0;i<n;i++) digits[s*n+i]=Math.floor(s/stride[i])%m;
    const groups=range(nx*ny*m*m).map(()=>[]);
    for (let s=0;s<size;s++) for (let k=0;k<nx*ny;k++) {
      const i=Math.floor(k/ny),j=nx+k%ny,c=digits[s*n+i]*m+digits[s*n+j];
      groups[k*m*m+c].push(s);
      if (!rule[k][c]) hits[s]++;
    }
    return {n,m,size,stride,digits,hits,
      wall(k,c,add) {for (const s of groups[k*m*m+c]) hits[s]+=add;},
      encode:a=>a.reduce((s,v,i)=>s+v*stride[i],0),
      decode:s=>range(n).map(i=>digits[s*n+i])};
  }

  // One push moves one bar any distance along its clear run.
  function search(g,start,store={}) {
    const {n,m,size,stride,digits,hits}=g;
    const distance=store.distance||=new Int16Array(size),from=store.from||=new Int32Array(size);
    const queue=store.queue||=new Int32Array(size);
    distance.fill(-1); from[start]=-1;
    let head=0,count=0;
    if (!hits[start]) {distance[start]=0;queue[count++]=start;}
    while (head<count) {
      const s=queue[head++],next=distance[s]+1;
      for (let i=0;i<n;i++) for (let e=-1;e<2;e+=2)
        for (let v=digits[s*n+i]+e,t=s+e*stride[i];v>=0 && v<m && !hits[t];v+=e,t+=e*stride[i])
          if (distance[t]<0) {distance[t]=next;from[t]=s;queue[count++]=t;}
    }
    return {distance,from,queue,count,max:count?distance[queue[count-1]]:-1};
  }

  function won(d,state) {
    return d.gem==null?state.every((v,i)=>v===d.home[i]):state[d.nx+d.gem]===d.m-1;
  }
  // Furthest stops one bar can reach while the others stay put.
  function reach(d,state,bar) {
    const open=v=>v>=0 && v<d.m && range(bar<d.nx?d.ny:d.nx).every(o=>bar<d.nx?
      d.rule[bar*d.ny+o][v*d.m+state[d.nx+o]]:d.rule[o*d.ny+bar-d.nx][state[o]*d.m+v]);
    let lo=state[bar],hi=lo;
    while (open(lo-1)) lo--;
    while (open(hi+1)) hi++;
    return [lo,hi];
  }
  function trace(g,r,end) {
    const path=[];
    for (let t=end;r.from[t]>=0;t=r.from[t]) {
      const a=g.decode(r.from[t]),b=g.decode(t),bar=a.findIndex((v,i)=>v!==b[i]);
      path.unshift({bar,from:a[bar],to:b[bar]});
    }
    return path;
  }
  // Shortest solution, or undefined when the goal is out of reach or the start is illegal.
  function solve(d,start=d.start) {
    const g=space(d),r=search(g,g.encode(start));
    for (let q=0;q<r.count;q++) if (won(d,g.decode(r.queue[q]))) return trace(g,r,r.queue[q]);
  }

  // Log base two by linear interpolation. Math.log and Math.exp may round differently
  // between browsers, and a shared seed must rebuild the same puzzle everywhere.
  const bits=n=>{const k=31-Math.clz32(n);return k+n/2**k-1;};

  // Hill climb on walls for a shortest solution of exactly `target` pushes, then keep the
  // find that offers the most choices. A long corridor of forced pushes is dull, however
  // long it is. The budget counts trials, never time. random(n) returns 0 to n-1.
  function generate({kind,nx,ny,m,target},random,rounds=6,trials=5000,limit=24) {
    const drawers=kind==="drawers",pairs=nx*ny,cells=m*m,n=nx+ny;
    const fraction=()=>random(1048576)/1048576;
    let best;
    for (let round=0;round<rounds || (!best && round<limit);round++) {
      const home=range(n).map(()=>drawers?0:m%2?(m-1)/2:m/2-1+random(2));
      const d={kind,nx,ny,m,home,rule:range(pairs).map(()=>Array(cells).fill(1)),
        ...(drawers?{gem:ny-1}:{})};
      const g=space(d),origin=g.encode(home),store={};
      let score=-Infinity;
      for (let trial=0;trial<trials;trial++) {
        const left=1-trial/trials,heat=4*left*left+.1,edits=[];
        for (let a=1+random(3);a>0;a--) {
          const k=random(pairs),c=random(cells);
          if (c===home[Math.floor(k/ny)]*m+home[nx+k%ny]) continue;
          const open=d.rule[k][c]^=1;
          g.wall(k,c,open?-1:1); edits.push([k,c]);
        }
        let next=-Infinity,r,end=-1;
        if (edits.length && edits.every(([k])=>anchored(d.rule[k],m))) {
          r=search(g,origin,store);
          if (drawers) {
            for (let q=0;q<r.count && end<0;q++)
              if (g.digits[r.queue[q]*n+n-1]===m-1) end=r.queue[q];
          }
          const depth=drawers?(end<0?-1:r.distance[end]):Math.min(target,r.max);
          // A drawer that cannot open still earns credit for a deep set of positions.
          next=(depth<0?Math.min(r.max,target)-60:-Math.abs(target-depth)*1.2)+2.4*bits(r.count);
          if (depth===target) {
            const found=finish(d,g,r,end,target,random);
            if (found && (!best || found.score>best.score)) best=found;
          }
        }
        if (next>=score-heat*2*fraction()) score=next;
        else for (const [k,c] of edits) {const open=d.rule[k][c]^=1;g.wall(k,c,open?-1:1);}
      }
    }
    if (best) return best.design;
    throw Error("No design with a "+target+"-push solution turned up. Try another seed or a smaller push count.");
  }
  // Positions along the solution where at least two bars, besides the one just pushed, can move.
  function choices(d,path) {
    const state=d.start.slice();
    let last=-1,count=0;
    for (const {bar,to} of path) {
      const free=state.filter((_,i)=>{const [lo,hi]=reach(d,state,i);return i!==last && lo<hi;});
      if (free.length>1) count++;
      state[bar]=to; last=bar;
    }
    return count;
  }
  // Keep a design only if every bar has a job in the solution.
  function finish(d,g,r,end,target,random) {
    const {n}=g;
    const busy=path=>new Set(path.map(p=>p.bar)).size===n;
    const pack=(start,path)=>{
      const design={...d,home:d.home.slice(),rule:d.rule.map(a=>a.slice()),start};
      return {design,score:choices(design,path)+Math.min(1000,r.count)/1001};
    };
    if (d.gem!=null) {
      const path=trace(g,r,end);
      return busy(path) && pack(d.home.slice(),path);
    }
    // Flush runs backwards. Prefer starts where the most bars visibly stick out.
    const out=s=>d.home.reduce((t,v,i)=>t+(g.digits[s*n+i]!==v),0);
    const far=Array.from(r.queue.subarray(0,r.count)).filter(s=>r.distance[s]===target);
    const most=Math.max(...far.map(out)),starts=far.filter(s=>out(s)===most);
    const s=starts[random(starts.length)];
    const path=trace(g,r,s).reverse().map(({bar,from,to})=>({bar,from:to,to:from}));
    return most>=Math.min(3,n) && busy(path) && pack(g.decode(s),path);
  }

  // Thin adapter to crossed-mesh.js. Solids come back assembled with every bar at home, so a
  // pose is a shift of whole parts along their own slots.
  function kit(d,print) {
    const shape=d.gem==null?d:{...d,sx:1,sy:-1,closed:true,front:16};
    const {parts,q}=CrossedMesh.parts(shape,print);
    const solids=parts.map(part=>part.stand?upright(part):part);
    const names=[...range(d.nx).map(i=>"Upper bar "+(i+1)),...range(d.ny).map(j=>"Lower bar "+"ABCDEF"[j])];
    for (const name of names) if (!solids.some(p=>p.name===name)) throw Error("crossed-mesh.js has no part named "+name+".");
    const pose=state=>solids.map(part=>{
      const bar=part.name==="Gem"?d.nx+d.gem:names.indexOf(part.name);
      if (bar<0) return part;
      const center=part.center.slice(),shift=(state[bar]-d.home[bar])*q.pitch;
      center[bar<d.nx?0:1]+=shift*(bar<d.nx?q.sx:q.sy);
      return {...part,center};
    });
    return {pose,frame:q};
  }
  // crossed-mesh.js lays the pegs on their sides and marks them to stand when assembled.
  // PuzzleGeometry.assemble cannot tip a part up, so turn the mesh itself. The pegs print
  // tapered end up and turn over to enter the cover taper first.
  function upright(part) {
    const {stand,...rest}=part,[a,b,c]=part.size;
    return {...rest,v:part.v.map(([x,y,z])=>[y,z,x]),size:[b,c,a],invert:true};
  }

  // Everything the two engines share. Each file supplies its targets, sizes and words.
  function family({kind,stops,targets,title,subtitle,fields,defaults,mesh,words}) {
    const menu=[...fields,["pushes","Shortest solution (0 = by difficulty)",0,40]];
    function design(p,level,seed) {
      const target=p.pushes||targets[level];
      if (target<p.upper+p.lower+1) throw Error("Ask for at least "+(p.upper+p.lower+1)+" pushes, or 0 to follow the difficulty.");
      return generate({kind,nx:p.upper,ny:p.lower,m:stops,target},PuzzleLab.random(seed*4+level));
    }
    return {
      title,subtitle,targets,fields:menu,generationFields:menu,design,solve,
      action:(d,move)=>words.action(d,move),
      printFields:[["pitch","Travel per stop (mm)",8,10,.5],["clear","Clearance per side (mm)",.25,.5,.05]],
      defaults:(level,size)=>({...defaults,pushes:0,pitch:[8,9,10][size],clear:.35}),
      build(p,level,seed) {
        const layout=design(p,level,seed),path=solve(layout),n=path.length;
        // Pins grow with the pitch and keep 0.7 mm of slack per side. Past 6 mm a pin would fold
        // over the handle's grid lines in crossed-mesh.js, so wider pitches thicken the walls.
        const pin=Math.min(5.8,p.pitch-3.4);
        const {pose}=kit(layout,{...mesh(p),pitch:p.pitch,lane:pin+1.4,pin,clear:p.clear});
        const {startText,setupText,winText,rules,print}=words.text(layout);
        const state=layout.start.slice(),parts=pose(state);
        const walkthrough=[{caption:startText,parts}];
        path.forEach((move,i)=>{
          state[move.bar]=move.to;
          walkthrough.push({caption:words.action(layout,move)+(i===n-1?" "+words.done:""),parts:pose(state)});
        });
        return {layout,parts,path,walkthrough,reusable:false,startText,setupText,winText,rules,print,
          metric:[n,"pushes"],secondary:[layout.nx+layout.ny,"bars"],
          difficulty:{metric:"Shortest solution",value:n,unit:"pushes"},
          difficultyNote:"This one takes at least "+n+" pushes. One push moves one bar any distance.",
          solution:setupText+"\n\n"+path.map((m,i)=>(i+1)+". "+words.action(layout,m)).join("\n")};
      }
    };
  }
  const plural=(n,word)=>n+" "+word+(n===1?"":"s");

  globalThis.Crossed={range,anchored,space,search,solve,reach,won,choices,generate,kit,family,plural};
})();
