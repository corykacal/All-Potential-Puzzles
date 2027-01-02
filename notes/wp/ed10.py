# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("W3.lean",encoding="utf-8").read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""WORK IN PROGRESS. Proved so far: the new box has the same full arrangements, the same solutions
and the same single slides as the old one. Not proved yet: that the pieces are connected, the
order of assembly, the choice of the order of the pieces in each rule, and that the old plates
have to be cut.
""","""WORK IN PROGRESS. Proved so far: the new box has the same full arrangements, the same solutions
and the same single slides as the old one (`fits_same`, `crate_same`, `crate_single`), and the
tray, the lid, every plate and every rod are one block each (`crate_made`, `tray_whole`,
`lid_whole`). Unfinished: the order of assembly is tested by program but not proved. The next steps
are the slides of the assembly, the choice of the order of the pieces in each rule, and the proof
that the old plates have to be cut.
""")
open("W3.lean","w",encoding="utf-8",newline="\n").write(s)
