#!/bin/bash
# finish.sh POOLFILE VMAX NAME : measure, second turning check, ladder
cd /home/user/swarm/scratch/stopper_sets; ./stopper_sets_new measure 0 0 $1 $3.jsonl $2 3 5 $3.grids 2>&1 | tail -1
timeout 60 ./turn5 0.45 < $3.grids > $3.turns; echo "false boxes $(wc -l < $3.grids), second turning check done on $(wc -l < $3.turns): opened by slides $(grep -c 'slides 1' $3.turns), by turns $(grep -c 'turns 1' $3.turns), unknown $(grep -c -- '-1' $3.turns)"
