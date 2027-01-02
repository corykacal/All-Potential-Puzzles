const fs=require('fs');for(let l=0;l<4;l++){const R=fs.readFileSync('b/c'+l+'.txt','utf8').split('\n').filter(x=>x[0]==='{').map(JSON.parse);if(!R.length)continue;
const diff=k=>R.filter(r=>r.v[k]!==r.h[0]);const mm=(f)=>[Math.min(...R.map(f)),Math.max(...R.map(f))];
console.log('level',l,'n',R.length,'ok',R.filter(r=>r.ok).length,'hands',mm(r=>r.h[0]),'clicks',mm(r=>r.c[0]),'comp',mm(r=>r.comp[0]),'states',mm(r=>r.states),'made core',R.filter(r=>r.made==='core').length,'ms',mm(r=>r.ms),'ways max',mm(r=>r.ways)[1]);
for(const k of ['onlyAtEnd','stopAtFall','max5','max6','oneFall'])console.log('   ',k,'differs on',diff(k).length,diff(k).slice(0,3).map(r=>'s'+r.seed+':'+r.h[0]+'->'+r.v[k]).join(' '));
console.log('    multi click',R.filter(r=>r.multi>1).length,'multi hand',R.filter(r=>r.multiH>1).length);
console.log(R.filter(r=>!r.ok).slice(0,3).map(x=>JSON.stringify(x)).join('\n'));}
