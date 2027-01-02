import sys,time,pickle
sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_puzzles as P
rows=[];T=time.time()
for p in P.sample():
    t=time.time()
    try: f,g=R.fingerprint(p); rows.append(f)
    except Exception as e:
        import traceback; traceback.print_exc(); print(p.name,'ERR',repr(e)); continue
    dt=time.time()-t
    print(f"{f['name'][:40]:40} n{f['positions']:6} L{f['shortest']} sol{f['solutions']} fair{f['fair']} cnt{f['counting']} str{f['stretched']} shp{f['shape']} cor{int(f['corridor'])} parts {f['parts']} loops {f['loops_raw']}/{f['loops']} bip{int(f['two_colour'])} com {f.get('commute')} G {f.get('group')} greedy {f.get('greedy_true')}/{f.get('greedy_enough')} F{f['ahead']} B{f['behind']} ch{f['changes']} cb{f['comebacks']} nc{int(f['no_choice'])}"+(f"  [{dt:.0f}s]" if dt>3 else ''),flush=True)
pickle.dump(rows,open('/tmp/w/work_G/rows.pkl','wb')); print(time.time()-T)
