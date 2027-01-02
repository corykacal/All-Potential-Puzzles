# direct replay of the 13-line script on tiles; labels: e=0, inner 1..4, outer 5..8, b 9..12 -> printed 1..13
G="0-1 0-2 0-7 0-8 2-3 3-11 4-12 5-9 6-10 11-12"; 
# first candidate: k=1: G(5,9),(1,0); k=2:(6,10),(2,0); k=3:(7,0),(3,11); k=4:(8,0),(4,12); H (k,4+k), (3,0)(4,2) ; (9,10)(0,11)
H=[(1,5),(2,6),(3,7),(4,8),(0,3),(2,4),(9,10),(0,11)]
G=[tuple(map(int,x.split('-'))) for x in G.split()]
n=13
word=[('C',0,3),('C',2,4),('C',1),('R',1),('C',1,5),('R',5),('C',5),('R',5,9),('R',0,1),('C',9),('R',9),('C',9,10),('C',0,11),('C',12),('R',10),('C',10),
('R',10,6),('R',0,2),('C',6),('R',6),('C',6,2),('R',2,3),('C',3,7),('R',7),('C',7),('R',7,0),('R',3,11),('C',11),('R',11,12),('C',12),('R',12,4),('R',0,8),('C',8),('R',8),('C',8,4),('R',4)]
pose=[[(-1,2)]*n for _ in range(n)]
for w in word:
    l=w[1:]; 
    if len(l)==2: assert tuple(sorted(l)) in {tuple(sorted(p)) for p in (G if w[0]=='R' else H)},w
    for a in l:
        for b in range(n):
            if w[0]=='R': x,y=pose[a][b]; pose[a][b]=(x,-y)
            else: x,y=pose[b][a]; pose[b][a]=(y,x)
ok=all(pose[i][j]==((1,-2) if i==j else (-1,2)) for i in range(n) for j in range(n))
print(len(word),ok)
