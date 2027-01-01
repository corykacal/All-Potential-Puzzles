"""Top view of the frame. Mark the position of the moving gap during assembly."""
from search import *
import sys

# The same window as the other pictures, drawn in units of two pixels.
CUBE='data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAABAAAAAQBAMAAADt3eJSAAAAG1BMVEUAAAAAAAAAAP8AgIAA//+AAACAgAD//wD///+qse9EAAAAAXRSTlMAQObYZgAAAFRJREFUeNpjYGBgEBRgAAPBjkYBCN0BZjF2tLi4uDgCGSaOgi6OgiCGs7GgECOEYaiEwhAUhjLKCwUNFUCKy8vTBIE0mCEKMbk8DWZXIgMUCDAgAwA8cBADfSCgVgAAAABJRU5ErkJggg=='
FACE,LIGHT,SHADE,DARK,NAVY='#c0c0c0','#fff','#808080','#000','#000080'
def box(x,y,w,h,c): return f'<rect x="{2*x}" y="{2*y}" width="{2*w}" height="{2*h}" fill="{c}"/>'
def window(w,h):
    s=[box(0,0,w,h,DARK),box(0,0,w-1,h-1,SHADE),box(0,0,w-2,h-2,FACE),box(1,1,w-3,1,LIGHT),box(1,1,1,h-3,LIGHT),
       box(3,3,w-6,18,NAVY),box(5,23,w-10,h-28,LIGHT),box(5,23,w-11,h-29,SHADE),box(6,24,w-12,h-30,FACE),
       box(6,24,w-13,h-31,DARK),box(7,25,w-14,h-32,LIGHT),
       f'<image x="8" y="10" width="32" height="32" href="{CUBE}" style="image-rendering:pixelated"/>']
    for x,sign in ((w-55,'M0 16h12v4H0z'),(w-39,'M0 4h18v4H0zM0 8h2v12H0zM16 8h2v12h-2zM2 18h14v2H2z'),
                   (w-21,'M0 4h4l4 4 4-4h4L10 11l6 7h-4l-4-4-4 4H0l6-7z')):
        s += [box(x,5,16,14,DARK),box(x,5,15,13,LIGHT),box(x+1,6,14,12,SHADE),box(x+1,6,13,11,FACE),
              f'<path transform="translate({2*x+6} 12)" d="{sign}"/>']
    return s
# Each bar is four strokes. Dark edge, blue metal, lit side and a thin glint.
METAL=(('#0a2f70',1,0),('#1f74cc',.84,0),('#62bcf8',.5,.07),('#e4f6ff',.13,.2))

def guide(folder):
    j=json.loads((folder/'design.json').read_text())
    m=Model(**j['model'])
    poses=list(reversed(solve(m,j['cuts'])['poses_mm_deg']))
    arcs,rods=geometry(m,j['cuts'])
    scale=280/(m.outer+4); X=360; Y=424
    def xy(r,t): return (X+scale*r*cos(t),Y-scale*r*sin(t))
    def pt(r,t): return '%.3f %.3f'%xy(r,t)
    def curve(r,l,h):
        return f'M{pt(r,l)} A{scale*r} {scale*r} 0 {int(abs(h-l)>pi)} {int(l>h)} {pt(r,h)}'
    def txt(x,y,text,size,color='#000',w=400,anchor='start'):
        return f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{w}" text-anchor="{anchor}">{text}</text>'
    s=['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="960" viewBox="0 0 720 960" font-family="Tahoma, Verdana, Arial, sans-serif">',
       *window(360,480),
       txt(48,35,folder.name+' · Assembly',23,LIGHT,700),
       txt(30,88,'Look down on the frame with its flat face underneath.',19),
       txt(30,115,'The gold line tracks the gap of the upright ring.',19),
       '<defs><g id="arcs">',*(f'<path d="{curve(r,l,h)}"/>' for r,l,h in arcs),
       '</g><g id="rods">',*(f'<path d="M{pt(x,a)} L{pt(y,a)}"/>' for a,x,y in rods),
       '</g></defs>','<g fill="none" stroke-linecap="round">']
    for color,part,up in METAL:
        for shape,d in ('arcs',m.d),('rods',m.d-.5):
            s.append(f'<use href="#{shape}" stroke="{color}" stroke-width="{scale*d*part:.3f}" transform="translate({-scale*d*up:.3f} {-scale*d*up:.3f})"/>')
    points=[(a+m.offset,t*pi/180) for a,t in poses]
    route=[curve(a,t,w) if abs(a-b)<1e-6 else f'M{pt(a,t)} L{pt(b,w)}' for (a,t),(b,w) in zip(points,points[1:])]
    s += [f'<path d="{" ".join(route)}" stroke="{c}" stroke-width="{w}"/>' for c,w in (('#06134a',9),('#ffae1c',5))]+['</g>']
    for i,(a,t) in enumerate(points):
        x,y=xy(a,t)
        s.append(f'<circle cx="{x}" cy="{y}" r="15" fill="#ffae1c" stroke="#06134a" stroke-width="2"/>')
        s.append(txt(x,y+5.5,str(i+1),16,'#06134a',700,'middle'))
    s += [txt(30,758,'Start at 1 and follow the numbers.',23,NAVY,700),
          txt(30,793,'Hold the ring perpendicular to the frame, like a wheel.',19),
          txt(30,822,'Keep the gap facing the center and its tips above and below',19),
          txt(30,850,'the frame. At a turn, swing the whole ring around the center.',19),
          txt(30,891,'If it catches, realign the tips. Never pry the ring open.',19),
          txt(30,919,'For disassembly follow the numbers in reverse.',19),'</svg>']
    (folder/'assembly.svg').write_text('\n'.join(s),encoding='utf-8')
if __name__=='__main__':
    for name in sys.argv[1:]: guide(Path(name))
