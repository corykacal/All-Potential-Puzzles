"""Top view of the frame. Mark the position of the moving gap during assembly."""
from search import *
import sys
def guide(folder):
    j=json.loads((folder/'design.json').read_text())
    m=Model(**j['model'])
    poses=list(reversed(solve(m,j['cuts'])['poses_mm_deg']))
    arcs,rods=geometry(m,j['cuts'])
    scale=280/(m.outer+4); X=360; Y=412
    def xy(r,t): return (X+scale*r*cos(t),Y-scale*r*sin(t))
    def pt(r,t): return '%.3f %.3f'%xy(r,t)
    def curve(r,l,h):
        return f'M{pt(r,l)} A{scale*r} {scale*r} 0 {int(abs(h-l)>pi)} {int(l>h)} {pt(r,h)}'
    def txt(x,y,text,size,color='#153649',w=400,anchor='start'):
        return f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{w}" text-anchor="{anchor}">{text}</text>'
    s=['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="938" viewBox="0 0 720 938" font-family="Arial, sans-serif"><rect width="720" height="938" fill="#fbfaf6"/>',
       txt(30,45,folder.name+'   /   Assembly',29,w=700),
       txt(30,78,'Look down on the frame with its flat face underneath.',19),
       txt(30,105,'The gold line tracks the gap of the upright ring.',19)]
    for r,l,h in arcs:
        s.append(f'<path d="{curve(r,l,h)}" fill="none" stroke="#21566b" stroke-width="{scale*m.d}" stroke-linecap="round"/>')
    for a,x,y in rods:
        s.append(f'<path d="M{pt(x,a)} L{pt(y,a)}" stroke="#21566b" stroke-width="{scale*(m.d-.5)}" stroke-linecap="round"/>')
    points=[(a+m.offset,t*pi/180) for a,t in poses]
    for (a,t),(b,w) in zip(points,points[1:]):
        line=curve(a,t,w) if abs(a-b)<1e-6 else f'M{pt(a,t)} L{pt(b,w)}'
        s.append(f'<path d="{line}" stroke="#d18b1d" stroke-width="4" fill="none" stroke-linecap="round"/>')
    for i,(a,t) in enumerate(points):
        x,y=xy(a,t)
        s.append(f'<circle cx="{x}" cy="{y}" r="15" fill="#ffcf76" stroke="#714317" stroke-width="1.5"/>')
        s.append(txt(x,y+5.5,str(i+1),16,'#472609',700,'middle'))
    s += [txt(30,744,'Start at 1 and follow the numbers.',23,w=700),
          txt(30,779,'Hold the ring perpendicular to the frame, like a wheel.',19),
          txt(30,808,'Keep the gap facing the center and its tips above and below',19),
          txt(30,836,'the frame. At a turn, swing the whole ring around the center.',19),
          txt(30,877,'If it catches, realign the tips. Never pry the ring open.',19),
          txt(30,905,'For disassembly follow the numbers in reverse.',19),'</svg>']
    (folder/'assembly.svg').write_text('\n'.join(s))
if __name__=='__main__':
    for name in sys.argv[1:]: guide(Path(name))
