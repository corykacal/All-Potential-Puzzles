#!/bin/bash
# publish.sh NAME KEPT FEWESTTEXT
cd /home/user/swarm/scratch/stopper_sets
python3 - "$2" "$3" "$4" "$5" > note_full.txt <<'PY'
import sys
t=open('note.txt').read(); print(t.replace("{VMAX}","6").replace("{KEPT}",sys.argv[1]).replace("{FEWEST}",sys.argv[2]).replace("{SOLVED}",sys.argv[3]).replace("{POOLS}",sys.argv[4]),end="")
PY
python3 make_sets.py $1.jsonl 0 ../stopper_sets.json ../stopper_sets.md note_full.txt > /dev/null
D=/mnt/project-files/handoff/engine-builds/stopper/sets; mkdir -p $D
cp ../stopper_sets.json ../stopper_sets.md stopper_sets.cpp turn5.cpp check.js make_sets.py note.txt $D/; cp $1.jsonl $D/measured.jsonl; ls $D
