cd 07-bloom; python3 -B sketch_it.py draft && python3 -c "
from PIL import Image
a=Image.open('lab/p.png');b=Image.open('lab/q.png');c=Image.new('RGB',(a.width,a.height*2));c.paste(a,(0,0));c.paste(b,(0,a.height));c.save('lab/pq.png')
import sys;sys.path.insert(0,'.')
from sketch_it import *
s=shell(BOARDS['A']);print('shell pieces',len(s.decompose()),s.bounding_box(),'cam',len(cam(0).decompose()),'belly',len(belly()[0].decompose()))"
