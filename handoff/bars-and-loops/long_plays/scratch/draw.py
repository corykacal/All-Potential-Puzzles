W,H=760,430
o=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif">',
'<title>Three coins: a paper puzzle with a shortest play of 14 moves</title>',
f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
'<text x="24" y="34" font-size="20" font-weight="bold" fill="#1a1a1a">Three coins, fourteen moves</text>',
'<text x="24" y="58" font-size="13" fill="#333">Move one coin by one place. Bring coin 3 to IN and the others back to OUT.</text>']
names=["OUT","HALF","IN"]
for b in range(3):
    x=90+b*100
    o.append(f'<text x="{x}" y="96" font-size="15" text-anchor="middle" fill="#1a1a1a">coin {b+1}</text>')
    o.append(f'<line x1="{x}" y1="140" x2="{x}" y2="340" stroke="#1a1a1a" stroke-width="3"/>')
    for a in range(3):
        y=340-a*100
        o.append(f'<circle cx="{x}" cy="{y}" r="30" fill="#ffffff" stroke="#1a1a1a" stroke-width="2"/>')
        if a==0:
            o.append(f'<circle cx="{x}" cy="{y}" r="21" fill="#d9d9d9" stroke="#1a1a1a" stroke-width="1.5"/>')
            o.append(f'<text x="{x}" y="{y+6}" font-size="17" text-anchor="middle" fill="#1a1a1a">{b+1}</text>')
for a in range(3):
    o.append(f'<text x="34" y="{340-a*100+5}" font-size="12" text-anchor="middle" fill="#333">{names[a]}</text>')
o.append('<text x="24" y="402" font-size="13" fill="#333">The start. A star marks the place where a coin ends.</text>')
# goal stars
def star(x,y,r=6):
    import math
    pts=[]
    for i in range(10):
        q=r if i%2==0 else r*0.45
        t=-math.pi/2+i*math.pi/5
        pts.append(f'{x+q*math.cos(t):.1f},{y+q*math.sin(t):.1f}')
    return f'<polygon points="{" ".join(pts)}" fill="#1a1a1a"/>'
o+= [star(90+38,340-34),star(190+38,340-34),star(290+38,140-34)]
# table
x0,y0=380,112
o.append(f'<text x="{x0}" y="96" font-size="15" fill="#1a1a1a">These pairs may never stand together</text>')
rows=[("2 at HALF","1 at OUT"),("2 at HALF","1 at HALF"),("3 at HALF","2 at OUT"),("3 at HALF","2 at HALF"),("3 at HALF","1 at HALF"),("3 at HALF","1 at IN")]
for i,(a,b) in enumerate(rows):
    y=y0+i*40
    o.append(f'<rect x="{x0}" y="{y}" width="170" height="34" fill="#f4f4f4" stroke="#1a1a1a"/><rect x="{x0+176}" y="{y}" width="170" height="34" fill="#f4f4f4" stroke="#1a1a1a"/>')
    o.append(f'<text x="{x0+85}" y="{y+22}" font-size="14" text-anchor="middle" fill="#1a1a1a">{a}</text><text x="{x0+261}" y="{y+22}" font-size="14" text-anchor="middle" fill="#1a1a1a">{b}</text>')
o.append(f'<text x="{x0}" y="{y0+6*40+22}" font-size="13" fill="#333">In words: a coin may be at HALF only if the coin before it</text>')
o.append(f'<text x="{x0}" y="{y0+6*40+40}" font-size="13" fill="#333">is IN and all earlier coins are OUT.</text></svg>')
open('/home/user/swarm/long_plays/research/long_plays.svg','w').write("\n".join(o)+"\n")
