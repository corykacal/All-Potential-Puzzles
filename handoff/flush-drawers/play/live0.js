const M=require('./lib.js'),l=require('./live.js');for(const f of['f1','d1','d2'])console.log(f,l(M.graph(M.load(__dirname+'/../prototype/'+f+'.json')),undefined,100));
