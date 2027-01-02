#!/bin/bash
# save.sh lean|py|md|all
D=/mnt/project-files/handoff/open-questions/universal
cd /root/work/median-bars
cp -f proofs/MedianBars.lean $D/proofs/MedianBars.lean 2>/dev/null
cp -f lab/median_bars.py $D/lab/ ; cp -f lab/test_median_bars.py $D/lab/ 2>/dev/null
cp -f research/bars/median_bars.md $D/research/bars/ 2>/dev/null
cp -f filing/median-bars.md $D/filing/ 2>/dev/null
ls -la $D/proofs/MedianBars.lean $D/lab/*median* $D/research/bars/ $D/filing/median* 2>/dev/null
