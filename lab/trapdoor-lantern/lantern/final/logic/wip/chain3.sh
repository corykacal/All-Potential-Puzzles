#!/bin/bash
# one process at a time, each under a minute; new boards must differ in hardware and in solution shape
cd "$(dirname "$0")"
E='{"sp":{"lo":8,"hi":12,"cap":250,"retr":0.2,"r":1,"one":0.9,"opts":1.5,"forced":3,"shut":0.5},"stale":500,"leaves":20,"nov":1,"scratch":0.5,"kick":0.2}'
M='{"nov":1,"scratch":0.1}'
H='{"sp":{"lo":19,"hi":22},"nov":1,"scratch":0.1}'
X='{"sp":{"lo":25,"hi":30,"a":3},"stale":1200,"leaves":20,"budget":30000,"nov":1,"parents":"h2.pool","pp":0.3,"scratch":0}'
for k in 1 2 3; do
node grow2.js 0 e2.pool 55 "$E"
node grow2.js 3 x2.pool 50 "$X"
node grow2.js 1 m2.pool 35 "$M"
node grow2.js 0 e2.pool 55 "$E"
node grow2.js 2 h2.pool 35 "$H"
done
echo finished
