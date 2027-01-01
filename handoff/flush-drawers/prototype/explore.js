const C=require('./core.js'),{climb}=require('./climb.js');
const[nx,ny,m,pins,w,ms,seed]=process.argv.slice(2).map(Number);
const R=C.rng(seed*77+1),home=Array.from({length:nx+ny},()=>m==3?R()*3|0:m==4?1+(R()*2|0):2);
const sc=p=>{const g=C.compile(p),b=C.bfs(g,[C.enc(g,home)]);return b.max+w*Math.log10(b.count)};
const r=climb({nx,ny,m,pins,home,score:sc},seed,ms),g=C.compile(r),b=C.bfs(g,[C.enc(g,home)]);
let mv=0,mean=0;for(let q=0;q<b.count;q++){const s=b.Q[q];mean+=b.D[s];for(let i=0;i<g.n;i++){const v=C.dec(g,s)[i];if(v&&g.ok[s-g.pw[i]])mv++;if(v<m-1&&g.ok[s+g.pw[i]])mv++}}
console.log(nx,ny,'m'+m,'pins',pins,'w',w,'home',home.join(''),'ecc',b.max,'mean',(mean/b.count).toFixed(1),'states',b.count,'deg',(mv/b.count).toFixed(2),'walls',r.rule.reduce((a,x)=>a+(x?x.filter(v=>!v).length:0),0),'it',r.it);
