// Interactive instructions. Play on a copy of the generated starting layout.
// The exported pieces, share link and print guide always describe the original.
(() => {
  "use strict";
  const {engines}=PuzzleLab, {range}=PuzzleGeometry;
  const $=id=>document.getElementById(id);
  const stage=document.querySelector(".stage");
  const rect=(x,y,w,h,color,r=.1)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+color+'"/>';
  const dot=(x,y,r,color)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+color+'"/>';
  const text=(x,y,s,c)=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" font-size=".43" font-weight="700" text-anchor="middle" dominant-baseline="central">'+s+'</text>';
  const dir={left:180,up:270,right:0,down:90};
  const sideName={north:"top",south:"bottom",west:"left",east:"right"};
  const turn='<path d="M.125 -.098A.16 .16 0 1 0 .14 .08" fill="none" stroke="currentColor" stroke-width=".055"/><path d="M.15 -.22L.17 -.04L-.01 -.05Z" fill="currentColor"/>';
  const arrow='<path fill="currentColor" d="M.2 0 0 -.18V-.055H-.17V.055H0V.18Z"/>';
  function button(i,x,y,label,icon,angle=0) {
    return '<g class="move" data-id="'+i+'" role="button" tabindex="0" aria-label="'+label+'" transform="translate('+x+' '+y+')">'+
      '<title>'+label+'</title>'+rect(-.46,-.46,.92,.92,"transparent")+
      '<circle class="knob" r=".29"/><g transform="rotate('+angle+')">'+icon+'</g></g>';
  }
  function board(n,contents,label) {
    return '<svg class="board" xmlns="http://www.w3.org/2000/svg" viewBox="-.39 -.39 '+(n+.78)+' '+(n+.78)+'" aria-label="'+label+'">'+contents+'</svg>';
  }
  function slider(r) {
    const {side:n,bars,start}=r.layout, row=bars[0][1];
    const goal=[n-2];
    const point=([axis,lane],t)=>axis==="x"?[t,lane]:[lane,t];
    function moves(state) {
      const occupied=new Set(), options=[];
      bars.forEach((bar,i)=>{
        for (let j=0;j<bar[2];j++) occupied.add(point(bar,state[i]+j).join());
      });
      bars.forEach((bar,i)=>{
        const [axis,,length]=bar, t=state[i], id=String.fromCharCode(65+i);
        for (const sign of [-1,1]) {
          const dest=t+(sign>0?length:-1);
          if (dest<0 || dest>=n || occupied.has(point(bar,dest).join())) continue;
          const [x,y]=point(bar,t+(sign>0?length-1:0));
          const direction=axis==="x"?(sign>0?"right":"left"):(sign>0?"down":"up");
          const next=state.slice(); next[i]+=sign;
          options.push({next,x:x+.5,y:y+.5,angle:dir[direction],label:"Slide "+id+" "+direction});
        }
      });
      return options;
    }
    function draw(state,actions=[],letters=false) {
      let svg=rect(-.14,-.14,n+.28,n+.28,"#364e60",.2);
      for (let i=0;i<n*n;i++) svg+=rect(i%n+.01,Math.floor(i/n)+.01,.98,.98,"#eff3f1",.03);
      for (const h of [.22,.5,.78]) svg+=rect(n-.045,row+h-.055,.285,.11,"#e6961e",.014);
      state.forEach((t,i)=>{
        const bar=bars[i], [x,y]=point(bar,t);
        const w=bar[0]==="x"?bar[2]:1,h=bar[0]==="x"?1:bar[2];
        svg+=rect(x+.04,y+.04,w-.08,h-.08,r.parts[i+1].color,.13);
        if (!i) svg+=rect(x+.6,y+.29,.8,.42,"#ffd885",.14);
        svg+=text(x+w/2,y+h/2,String.fromCharCode(65+i),i?"#fff":"#614006");
      });
      actions.forEach(({x,y,label,angle},i)=>svg+=button(i,x,y,label,arrow,angle));
      return board(n,svg,letters?"Start positions of all bars":"A must reach the notches in row "+(row+1));
    }
    return {start,goal,draw,moves,won:s=>s[0]===n-2,
      title:"Slide the gold bar to the three notches.",
      setup:"Start A in row "+(row+1)+", columns "+(start[0]+1)+"–"+(start[0]+2)+". Finish in columns "+(n-1)+"–"+n+" of the same row. Keep it inside the tray.",
      help:"Tap an arrow to slide one bar one square. Clear the way for A. The other bars can finish anywhere.",
      status:s=>s[0]===n-2?"A reached the notches.":"A is "+(n-2-s[0])+" square"+(n-2-s[0]===1?"":"s")+" from the right wall.",
      hint(state,actions) {
        const path=engines.sliders.solve(n,{bars,start:state},50000);
        if (path?.length) return actions.find(a=>a.label==="Slide "+path[0].join(" "));
      }};
  }

  function water(r) {
    const {n,start,goal}=r.layout, k=(n-1)/2, center=n/2;
    const engine=engines.breakwater, guard=r.recipe.params.rule==="Protected";
    const frame=s=>engine.frame(s,n,guard);
    const moves=s=>frame(s).legal.map(([x,y])=>({x,y,next:engine.flip(s,n,x,y),
      label:"Flip the pair at column "+x+", row "+y}));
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
    function draw(state,actions=[],letters=false) {
      let svg=rect(-.06,-.06,n+.12,n+.12,"#394e61",.09)+rect(k,k,1,1,"#f7edd8",.04);
      let index=0;
      for (const [j,s] of Array.from(state).entries()) {
        if (s!=="V" && s!=="H") continue;
        const x=j%n,y=Math.floor(j/n),w=s==="V"?1:2,h=3-w;
        svg+=rect(x+.035,y+.035,w-.07,h-.07,s==="V"?"#72c8b7":"#88b9d5",.09);
        svg+=dot(x+w/2,y+h/2,.29,s==="V"?"#185b53":"#245571");
        if (letters) svg+=text(x+w/2,y+h/2,String.fromCharCode(65+index),"#fff");
        index++;
      }
      for (const side of frame(state).open) svg+=exitPath(state,side);
      svg+=dot(center,center,.43,"#fff")+dot(center,center,.37,"#de5536");
      actions.forEach(({x,y,label},i)=>{
        svg+='<g class="flip">'+button(i,x,y,label,turn)+
          '<rect class="pair" x="'+(x-.97)+'" y="'+(y-.97)+'" width="1.94" height="1.94" rx=".11"/></g>';
      });
      return board(n,svg,"Dominoes with exits at the "+frame(state).open.map(s=>sideName[s]).join(" and "));
    }
    function hint(state,actions) {
      // Protected flips are directed. A legal detour can lose the goal.
      const seen=new Set([state]),queue=actions.map(a=>({s:a.next,first:a}));
      for (const {s,first} of queue) {
        if (s===goal) return first;
        if (seen.has(s)) continue;
        seen.add(s);
        for (const {next} of moves(s)) if (!seen.has(next)) queue.push({s:next,first});
      }
    }
    return {start,goal,draw,moves,hint,won:s=>s===goal,
      title:"Match the domino pattern. Keep a way out.",
      setup:"Turn a pair of parallel dominoes 90° inside a 2 × 2 square. The small red puck needs an exit after every flip.",
      help:"Tap a gold arrow to turn two dominoes together. Green arrows show escape routes."+
        (guard?" Leave the edges with green arrows untouched.":""),
      status:s=>"Open "+(frame(s).open.length>1?"edges":"edge")+" · "+frame(s).open.map(side=>sideName[side]).join(" and ")+"."};
  }

  let game,history,current,actions;
  function close() {
    $("practice").hidden=true; stage.hidden=false; $("viewTools").hidden=false;
    $("try").textContent="Try moves"; $("try").setAttribute("aria-expanded","false");
    $("caption").textContent=$("caption").textContent.replace("Try moves","3D preview");
  }
  function show(message="") {
    const won=game.won(current);
    actions=won?[]:game.moves(current);
    $("position").innerHTML=game.draw(current,actions);
    $("now").textContent=won?"Solved!":history.length?"Your board":"Start";
    $("undo").disabled=$("restart").disabled=!history.length;
    $("step").disabled=won || !actions.length;
    $("feedback").textContent=won?"Solved in "+history.length+" moves!":
      !actions.length?"No legal moves. Undo or restart.":message || game.status(current);
    $("feedback").classList.toggle("won",won);
    $("help").textContent=game.help;
  }
  function apply(a) {
    if (!a) return;
    history.push(current); current=a.next; show(a.label+". "+game.status(current));
  }
  $("try").onclick=()=>{
    if (!$("practice").hidden) {close();return;}
    stage.hidden=true; $("practice").hidden=false; $("viewTools").hidden=true;
    $("try").textContent="3D view"; $("try").setAttribute("aria-expanded","true");
    $("caption").textContent=$("caption").textContent.replace("3D preview","Try moves");
    show();
  };
  $("undo").onclick=()=>{if (history.length) {current=history.pop();show();}};
  $("restart").onclick=()=>{current=game.start;history=[];show();};
  $("step").onclick=()=>{
    const move=game.hint(current,actions);
    if (move) apply(move);
    else $("feedback").textContent="No route found from here. Undo a turn or restart.";
  };
  function interact(e) {
    const node=e.target.closest("[data-id]");
    if (!node) return;
    e.preventDefault(); apply(actions[Number(node.dataset.id)]);
    if (e.type==="keydown") ($("position").querySelector("[data-id]")||$("undo")).focus();
  }
  $("position").onclick=interact;
  $("position").onkeydown=e=>{if (e.key==="Enter" || e.key===" ") interact(e);};
  function set(r) {
    close();
    const id=r.recipe.family;
    game=id==="sliders"?slider(r):id==="breakwater"?water(r):null;
    $("mission").hidden=!game; $("diagrams").replaceChildren();
    if (game) {
      history=[]; current=game.start;
      $("win").textContent=game.title; $("setup").textContent=game.setup;
      $("target").innerHTML=game.draw(game.goal);
      $("finish").innerHTML=game.draw(game.goal);
    }
    (r.diagrams||[]).forEach((diagram,i)=>{
      const f=document.createElement("figure"), g=document.createElement("pre");
      if (game) {
        f.innerHTML=game.draw(i?game.goal:game.start,[],true);
        g.className="access";
      }
      g.textContent=diagram;
      f.append(g,i?"Goal":"Start"); $("diagrams").append(f);
    });
  }
  globalThis.PuzzlePractice={set,close};
})();
