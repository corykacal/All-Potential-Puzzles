import sys,json,glob,time,os
sys.path.insert(0,os.path.expanduser('~/work/boxes/lab/parts_map')); sys.dont_write_bytecode=True
import boxes
for f in sorted(glob.glob(os.path.expanduser('~/work/boxes/ex/*.json'))+glob.glob(os.path.expanduser('~/work/lit/tests/*.json'))):
    d=json.load(open(f)); e=d.get('expect',{}); g=e.get('grid',{}) or {}
    t=time.time()
    try:
        m=boxes.solve(d,['--map','20000','--limit','300000'],timeout=100)
        print(f"{d['name'][:26]:26} N{len(d['parts'])} solv {m.get('solvable',m.get('comes_apart'))}/{e.get('solvable',g.get('solvable'))} rooms {m.get('rooms')} phases {m['decision']['phases']} dec {m['decision']['seconds']:.3f} places {m['grid']['places']}/{g.get('placements')} slides {m['fewest_slides']}/{g.get('moves',g.get('level',e.get('level',e.get('grid_level'))))} same {m.get('same_map_when_faces_grow_by')} stops {m.get('stop_count')} links {m.get('link_count')} t {time.time()-t:.1f}",flush=True)
    except Exception as x: print(f"{d['name'][:26]:26} N{len(d['parts'])} FAIL {str(x)[-100:]}",flush=True)
