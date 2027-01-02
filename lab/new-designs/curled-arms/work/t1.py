from eng import *
arms=[(-60,44,discs(curl_pts(46,21,6.5,1.25,1),3.5,2.2)),(-28,-46,discs(curl_pts(46,21,6.5,1.25,-1),3.5,2.2)),(35,46,discs(curl_pts(46,21,6.5,1.25,-1),3.5,2.2))]
t=time.time(); g=run(arms,(-38,2,40),[(-98,0,28)]); print(g and (g["n"],len(g["e"])),time.time()-t)
b,*_=strokes(g); print(len(b),sorted(((c,int(g["d"][r]),int(g["size"][r])) for r,c in b.items()),reverse=True)[:10])
