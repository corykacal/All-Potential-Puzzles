#!/bin/sh
# Every check, one after another, for the four layouts in layouts/. About 15 minutes. Results go to results/.
# ./check_all.sh shape  skips the slow wall and marble runs (they depend only on mazes, jaws and posts).
cd "$(dirname "$0")"; S=../../shared
for n in easy medium hard expert; do
  node verify.js layouts/$n.json > results/verify_$n.txt; echo "verify $n: $(tail -1 results/verify_$n.txt)"
  [ "$1" = shape ] && continue
  node walls/dump.js $n > /dev/null; python3 walls/walls2d.py $n > results/walls2d_$n.txt; echo "walls 2-D $n: $(sed -n 5p results/walls2d_$n.txt)"
done
node export.js layouts/medium.json > results/export.txt; tail -1 results/export.txt
python3 $S/printability.py out > results/printability.txt; echo "printability: $(tail -1 results/printability.txt)"
python3 $S/check.py asm > results/check.txt; echo "check.py: $(tail -1 results/check.txt)"
node visible.js layouts/medium.json > results/visible.txt; cat results/visible.txt
[ "$1" = shape ] && exit
python3 marble_check.py > results/marble.txt; cat results/marble.txt
python3 marble_friction.py > results/friction.txt; cat results/friction.txt
for n in easy medium hard expert; do python3 walls/walls3d.py $n $n 4 > results/walls3d_$n.txt; echo "walls 3-D: $(grep weakest results/walls3d_$n.txt | head -1)"; done
