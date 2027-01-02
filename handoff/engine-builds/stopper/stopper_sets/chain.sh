#!/bin/bash
cd /home/user/swarm/scratch/stopper_sets
grep "^POOL" c59_a.txt > pa.txt; ./finish.sh pa.txt 6 fa > fa.log 2>&1
./stopper_sets_new climb 23 75 31 8 3 7 3 5 6 > c31_b.txt 2> c31_b.err
grep "^POOL" c31_b.txt > pb.txt; ./finish.sh pb.txt 6 fb > fb.log 2>&1
