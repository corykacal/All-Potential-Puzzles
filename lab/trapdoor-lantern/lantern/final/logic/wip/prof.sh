#!/bin/bash
# prof.sh script args...
rm -rf /tmp/gem/prof; node --cpu-prof --cpu-prof-dir=/tmp/gem/prof "$@" | tail -1
node -e '
const fs=require("fs"),f=fs.readdirSync("/tmp/gem/prof")[0],p=JSON.parse(fs.readFileSync("/tmp/gem/prof/"+f));
const self={},dt=p.timeDeltas,idx=new Map(p.nodes.map(n=>[n.id,n]));p.samples.forEach((s,i)=>{const n=idx.get(s).callFrame;const k=n.functionName+":"+n.lineNumber;self[k]=(self[k]||0)+dt[i];});
const t=Object.values(self).reduce((a,b)=>a+b);Object.entries(self).sort((a,b)=>b[1]-a[1]).slice(0,14).forEach(([k,v])=>console.log(k.padEnd(30),(v/1000).toFixed(0)+"ms",(100*v/t).toFixed(1)+"%"));'
