#!/bin/bash
cd /home/user/swarm/scratch/stopper_sets
python3 - <<'PY'
import json
for n in ('fa','fb'):
    rows=[json.loads(l) for l in open(n+'.jsonl')][1:]; drop=[r['blocks'] for r in rows if r.get('turnOpens') or r.get('turnUnknown')]; print(n,'dropped by the first turning check:',drop)
PY
node check.js fb.json > checkfb.txt 2>&1; tail -1 checkfb.txt
for n in fb fa; do timeout 40 ./turn5 0.45 < $n.grids > $n.turns; echo "$n false boxes $(wc -l < $n.grids), tried $(wc -l < $n.turns): out by slides $(grep -c 'slides 1' $n.turns), by turns $(grep -c 'turns 1' $n.turns), unknown $(grep -c -- '-1' $n.turns)"; done
timeout 60 node check.js fb.json fewest > fewfb.txt 2>&1; tail -2 fewfb.txt
