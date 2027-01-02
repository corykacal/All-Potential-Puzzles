"""Compare the grades of the generator presets with the numbers of difficulty.py.

    node lab/difficulty.js sliders --seeds 0-19 | python -B lab/difficulty.py --json > out/presets_sliders.jsonl
    python -B lab/compare_presets.py

It reads out/presets_*.jsonl in the current folder. See research/background/player_difficulty.md.
"""
import json,sys,glob
import numpy as np
from scipy.stats import spearmanr
from collections import defaultdict
for f in sorted(glob.glob('out/presets_*.jsonl')):
    rows=[json.loads(l) for l in open(f)]
    if not rows: continue
    fam=rows[0]['family']; by=defaultdict(dict)
    for r in rows: by[r['seed']][r['level']]=r
    bad=[r['name'] for r in rows if r['length'] is None or r['error']>1e-7]
    mis=[(r['name'],r['length'],r['grade']) for r in rows if r['length']!=r['grade'][0]]
    print('\n==',fam,len(rows),'puzzles','uncertified',bad[:3],'grade differs',len(mis),mis[:2])
    for k in ('length','changes','switches','walk','routes','states'):
        v={l:[by[s][l][k] for s in by if l in by[s] and by[s][l][k] is not None] for l in range(4)}
        inv=[(s,l) for s in by for l in range(3) if l in by[s] and l+1 in by[s] and by[s][l][k] is not None and by[s][l+1][k] is not None and by[s][l+1][k]<by[s][l][k]]
        tie=sum(1 for s in by for l in range(3) if l in by[s] and l+1 in by[s] and by[s][l][k]==by[s][l+1][k])
        tot=sum(1 for s in by for l in range(3) if l in by[s] and l+1 in by[s])
        # cross-seed overlap: share of pairs (any seeds) level l+1 below level l
        cross=[np.mean([b<a for a in v[l] for b in v[l+1]]) if v[l] and v[l+1] else float('nan') for l in range(3)]
        print('%-9s'%k,' | '.join('%6.4g %6.4g %6.4g'%tuple(np.quantile(v[l],[0,.5,1])) if v[l] else '-' for l in range(4)),' same seed: %d falls %d ties of %d'%(len(inv),tie,tot),' cross',np.round(cross,2))
