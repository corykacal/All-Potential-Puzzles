const {S,G}=require('./cmp.js'),fs=require('fs');const o={startHeld:1};const H=L=>S.search(L,'hands',o).best;
for(const l of [1,2])for(const x of fs.readFileSync('b/l'+l+'.jsonl','utf8').trim().split('\n'))for(let k=0;k<36;k++){let L=JSON.parse(x);const d=G.steps(L);d[0]=0;d[1]=k%6;d[2]=k/6|0;if(!d[1])continue;Object.assign(L,G.markers(d));
 const h=H(L);if(!(h>=6&&h<1e9)||S.search(L,'hands').best===h)continue;
 for(const s of G.singles(L)){const B=G.without(L,...s);if(H(B)===h)L=B}
 if([0,1,2].some(j=>L.teeth.every(t=>!t[j]))||L.solid.some(g=>!g)||G.PERM&&L.teeth.some(t=>t.every(v=>!v)))continue;
 const a=S.search(L,'hands',o),c=S.search(L,'clicks',o),real=S.search(L,'hands').best;if(real===h)continue;
 const y={name:L.name,seed:0,level:0,levelName:'Easy',n:6,m:3,sites:L.sites,solid:L.solid,teeth:L.teeth,pocket:L.pocket,exit:L.exit,top:L.pocket[0],start:L.start,hands:h,clicks:c.best,handPath:S.pathOf(a).states,clickPath:S.pathOf(c).states};
 // play between stations must not matter either
 if(!G.safe(L,d,h))continue;
 fs.writeFileSync('b/lined.json',JSON.stringify(y));console.log('claimed',h,c.best,'real',real,S.search(L,'clicks').best,JSON.stringify(y).slice(0,260));process.exit()}
console.log('none');
