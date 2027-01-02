from pathlib import Path
p = Path("lab/ball_card.py"); t = p.read_text(encoding="utf-8")
old = "        s.door = {(s.root(p), s.root(q)) for p, q in s.door}\n"
assert t.count(old) == 1
t = t.replace(old, "        s.door = {(s.root(p), s.root(q)) for p, q in s.door if s.root(p) != s.root(q)}\n")
p.write_text(t, encoding="utf-8", newline="\n")
