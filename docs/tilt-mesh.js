// Tilt: one open tray and four identical reversible pucks, in millimetres.
(() => {
  "use strict";
  const G=PuzzleGeometry, wall=3, floor=2.8, top=floor+6, height=8;

  // Local cell zero is the upper left. The two halves meet at a thin
  // central divider. Keep the same transverse clearance on every stroke.
  function center(rooms,i,cell,pitch) {
    const n=rooms[i].length, half=(n*pitch+wall)/2;
    return [(i%2?half:-half)+(cell%n-(n-1)/2)*pitch,
      (i<2?half:-half)+((n-1)/2-Math.floor(cell/n))*pitch,floor+height/2];
  }

  // Recess the circle without adding a lip. A bevel on each side leaves
  // a flat 0.7 mm valley. The four outer edges still match ordinary cells.
  function circle(mesh,corners,pitch) {
    const [x,y]=corners[0], r=.30*pitch, count=48;
    function ring(radius,depth) {
      return G.range(count).map(i=>{
        const a=G.tau*(i/count-3/8);
        return [x+pitch/2+radius*Math.cos(a),y+pitch/2+radius*Math.sin(a),floor-depth];
      });
    }
    let edge=ring(r,0);
    for (let k=0;k<4;k++) {
      const a=corners[k], b=corners[(k+1)%4], m=(k+.5)*count/4;
      mesh.tri(a,b,edge[m]);
      for (let j=k*count/4;j<(k+1)*count/4;j++)
        mesh.tri(j<m?a:b,edge[(j+1)%count],edge[j]);
    }
    for (const next of [ring(r-.4,.5),ring(r-1.1,.5),ring(r-1.5,0)]) {
      edge.forEach((p,i)=>{
        const j=(i+1)%count;
        mesh.quad(p,edge[j],next[j],next[i]);
      });
      edge=next;
    }
    edge.forEach((p,i)=>mesh.tri([x+pitch/2,y+pitch/2,floor],p,edge[(i+1)%count]));
  }

  // Coordinates in lane widths from the cell centre, y down as on the
  // printed diagram. Every corner fits inside the start circle.
  const flag=[[-.18,.235],[-.06,.235],[-.06,.05],[.21,.05],[.21,-.21],[-.18,-.21]];
  function finish(mesh,corners,pitch) {
    const [a,b,c,d]=corners;
    // A broad pennant and its pole form a single recess. The 0.4 mm
    // bevels stay below the sliding plane and leave a flat 0.76 mm
    // minimum at the narrowest part of the pole.
    const edge=flag.map(([x,y])=>[a[0]+pitch*(.5+x),a[1]+pitch*(.5-y),floor]);
    const inset=[[1,1],[-1,1],[-1,1],[-1,1],[-1,-1],[1,-1]];
    const base=edge.map(([x,y],i)=>[x+.4*inset[i][0],y+.4*inset[i][1],floor-.5]);
    mesh.quad(a,b,edge[1],edge[0]);
    mesh.tri(b,edge[2],edge[1]);
    mesh.tri(b,edge[3],edge[2]);
    mesh.quad(b,c,edge[4],edge[3]);
    mesh.quad(c,d,edge[5],edge[4]);
    mesh.quad(d,a,edge[0],edge[5]);
    edge.forEach((p,i)=>{
      const j=(i+1)%edge.length;
      mesh.quad(p,edge[j],base[j],base[i]);
    });
    mesh.quad(base[0],base[1],base[2],base[5]);
    mesh.quad(base[2],base[3],base[4],base[5]);
  }

  function tray(rooms,goal,pitch,start) {
    const mesh=new G.Mesh(), n=rooms[0].length, mid=n+1, end=2*mid;
    const half=n*pitch+1.5*wall;
    const side=G.range(n+1).map(i=>wall/2+i*pitch);
    const axis=[-half,...side.map(x=>-x).reverse(),...side,half];
    const cells=G.range(end+1).map(i=>G.range(end+1).map(j=>{
      if ([0,mid,end].includes(i) || [0,mid,end].includes(j)) return {z:top};
      const q=(j<mid?2:0)+(i>mid?1:0), x=i%mid-1, y=n-j%mid;
      const cell=y*n+x;
      let mark=null;
      if ((start||goal)[q]===cell) mark=circle;
      if (start && goal[q]===cell) mark=finish;
      return {z:rooms[q][y][x]==="#"?top:floor,mark};
    }));
    cells.forEach((column,i)=>column.forEach(({z,mark},j)=>{
      const l=axis[i], r=axis[i+1], b=axis[j], t=axis[j+1];
      // Widen the centre strip at the outer edge only, so a fingertip
      // can find the 10 mm V without cutting through a lane or the base.
      const rim=x=>j===end && Math.abs(x)===wall/2?Math.sign(x)*5:x;
      const xy=[[l,b],[r,b],[rim(r),t],[rim(l),t]];
      const cap=xy.map(p=>[...p,z]);
      const notch=i===mid && j===end, tip=[0,half,top-3];
      mesh.quad(...xy.map(p=>[...p,0]).reverse());
      if (notch) {
        const valley=[0,half-wall+.6,tip[2]];
        mesh.tri(cap[0],cap[1],valley);
        mesh.quad(cap[0],valley,tip,cap[3]);
        mesh.quad(valley,cap[1],cap[2],tip);
      } else if (mark) mark(mesh,cap,pitch);
      else mesh.quad(...cap);
      [column[j-1],cells[i+1]?.[j],column[j+1],cells[i-1]?.[j]].forEach((adj,k)=>{
        const lo=adj?.z??0, next=(k+1)%4;
        if (lo>=z) return;
        const a=[...xy[k],lo], b=[...xy[next],lo];
        if (notch && k===2) {
          mesh.tri(a,b,tip);
          mesh.tri(b,cap[next],tip);
          mesh.tri(cap[k],a,tip);
        } else mesh.quad(a,b,cap[next],cap[k]);
      });
    }));
    return mesh;
  }

  function parts(rooms,positions,pitch,gap,goal,generated=false) {
    // The original reusable tray had only rings, all of them goals.
    const board=G.part("Tray",tray(rooms,goal,pitch,generated?positions:null),PuzzleLab.dark,[0,0,top/2]);
    const r=pitch/2-gap, face=G.circle(r-.75), edge=G.circle(r);
    const puck=G.loft([face,0],[edge,.75],[edge,height-.75],[face,height]);
    return [board,...positions.map((cell,i)=>G.part("Puck "+(i+1),puck,
      PuzzleLab.colors[0],center(rooms,i,cell,pitch)))];
  }
  globalThis.TiltMesh={parts,center,flag};
})();
