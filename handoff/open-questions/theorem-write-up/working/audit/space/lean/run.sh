#!/bin/bash
export PATH=/root/lean/lean-4.12.0-linux/bin:$PATH
cd /root/out/audit/space/lean
: > lean.log
run(){ f=$1; out=$2; t0=$(date +%s); LEAN_PATH=$PWD timeout 1500 nice lean $out $f.lean > $f.out 2>&1; c=$?; echo "$f exit=$c errors=$(grep -c 'error' $f.out) sorry=$(grep -c sorry $f.out) secs=$(( $(date +%s)-t0 ))" >> lean.log; }
for f in DepartureSize BallCage ClearanceInterval HiddenLoose FiberTracking MeterCount ExactTravel HiddenStarts; do run $f; done
run CompactMachine "-o CompactMachine.olean"; run FewBodies
run FourSelectors "-o FourSelectors.olean"; run FourMovers
echo DONE >> lean.log
