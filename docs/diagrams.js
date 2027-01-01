// Setup and goal diagrams for the printable guide.
(() => {
  "use strict";
  const {engines}=PuzzleLab, {range}=PuzzleGeometry;
  const sideName={north:"top",south:"bottom",west:"left",east:"right"};
  const rect=(x,y,w,h,color,r=.1)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+color+'"/>';
  const dot=(x,y,r,color)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+color+'"/>';
  const text=(x,y,s,c)=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" font-size=".43" font-weight="700" text-anchor="middle" dominant-baseline="central">'+s+'</text>';
  function board(n,contents,label) {
    return '<svg class="board" xmlns="http://www.w3.org/2000/svg" viewBox="-.39 -.39 '+(n+.78)+' '+(n+.78)+'" aria-label="'+label+'">'+contents+'</svg>';
  }
  function slider(r) {
    const {side:n,bars,start}=r.layout, row=bars[0][1];
    const goal=[n-2];
    const point=([axis,lane],t)=>axis==="x"?[t,lane]:[lane,t];
    function draw(state,letters) {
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
      return board(n,svg,letters?"Start positions of all bars":"A must reach the notches in row "+(row+1));
    }
    return [draw(start,true),draw(goal,false)];
  }
  function water(r) {
    const {n,start,goal}=r.layout, k=(n-1)/2, center=n/2;
    const engine=engines.breakwater, guard=r.recipe.params.rule==="Protected";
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
      let svg=rect(-.06,-.06,n+.12,n+.12,"#394e61",.09)+rect(k,k,1,1,"#f7edd8",.04);
      let index=0;
      for (const [j,s] of Array.from(state).entries()) {
        if (s!=="V" && s!=="H") continue;
        const x=j%n,y=Math.floor(j/n),w=s==="V"?1:2,h=3-w;
        svg+=rect(x+.035,y+.035,w-.07,h-.07,s==="V"?"#72c8b7":"#88b9d5",.09);
        svg+=dot(x+w/2,y+h/2,.29,s==="V"?"#185b53":"#245571");
        svg+=text(x+w/2,y+h/2,engine.label?.(index)||String.fromCharCode(65+index),"#fff");
        index++;
      }
      for (const side of frame(state).open) svg+=exitPath(state,side);
      svg+=dot(center,center,.43,"#fff")+dot(center,center,.37,"#de5536");
      return board(n,svg,"Dominoes with exits at the "+frame(state).open.map(s=>sideName[s]).join(" and "));
    }
    return [draw(start),draw(goal)];
  }
  globalThis.PuzzleDiagrams=(r,container)=>{
    const diagrams={sliders:slider,breakwater:water}[r.recipe.family]?.(r);
    container.replaceChildren();
    (r.diagrams||[]).forEach((diagram,i)=>{
      const f=document.createElement("figure"), g=document.createElement("pre");
      if (diagrams) {
        f.innerHTML=diagrams[i]; g.className="access";
      }
      g.textContent=diagram;
      f.append(g,i?"Goal":"Start"); container.append(f);
    });
  };
})();
