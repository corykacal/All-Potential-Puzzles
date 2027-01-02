# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# builds a swap text that puts rows into index/asked.csv in order: py askrow.py out.txt < rows
import sys, io
rows = [l for l in io.open(sys.stdin.fileno(), encoding='utf-8').read().split("\n") if l.strip()]
s = io.open("index/asked.csv", encoding="utf-8", newline="").read().replace("\r\n", "\n")
L = s.rstrip("\n").split("\n")
key = rows[0].split(",")[0]
old = [x for x in L[1:] if x.split(",")[0] == key]
if old:
    a, b = old[0], rows[0]
else:
    nxt = next(x for x in L[1:] if x.split(",")[0].lower() > key.lower())
    a, b = nxt, rows[0] + "\n" + nxt
assert s.count(a) == 1, (s.count(a), a[:60])
io.open(sys.argv[1], "w", encoding="utf-8", newline="\n").write(a + "\n=====\n" + b + "\n")
