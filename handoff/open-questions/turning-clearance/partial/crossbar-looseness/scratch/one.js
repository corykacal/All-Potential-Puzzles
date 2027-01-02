const fs=require("fs");const k=JSON.parse(fs.readFileSync(process.argv[2]));
console.log(JSON.stringify(k[+process.argv[3]].levels[0]).slice(0,200), k[0].gem);
