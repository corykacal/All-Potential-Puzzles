import sys,json,time,pathlib
sys.path.insert(0,str(pathlib.Path.home()/'work/slides/lab'))
import slides
lim=sys.argv[1]
for f in sys.argv[2:]:
    d=json.load(open(f)); e=d.get('expect',{}); w=e.get('solvable',e.get('grid',{}).get('solvable'))
    t=time.time()
    try:
        p=slides.Puzzle(d); r=slides.solve(p,options=('--time',lim,'--rooms','100000')); t1=time.time()
        bad=slides.verify(p,r); 
    except Exception as x:
        print(pathlib.Path(f).stem,'ERROR',repr(x)[:200],flush=True); continue
    k=r['work']
    print(f"{pathlib.Path(f).stem:26} want {w} got {r['answer']:10} check {bad or 'holds'} rooms {k['rooms']} regions {k['regions']} pairs {k['piece_pairs']} LP {k['programs']} repairs {k['repairs']} engine {k['seconds']}s all {t1-t:.1f}s check {time.time()-t1:.1f}s",flush=True)
