# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import io
p='proofs/RoomsAndPages.lean'
s=io.open(p,encoding='utf-8',newline='').read()
a="* `presents_iff`, `presents_iso` and `byPages_iff` compare"
assert s.count(a)==1
new="""* `finite_iff_paged`. The groups that have the form of rooms and pages are exactly the groups with a
  finite presentation.
* `other_start`. The closed plays at another starting position have the same rooms and pages as soon
  as some play leads there. This is the usual change of the base point in a groupoid.
"""
s=s.replace(a,new+a)
io.open(p,'w',encoding='utf-8',newline='').write(s)
r='<notes>/rap/'
t=io.open(r+'r.txt',encoding='utf-8').read()
t=t.replace("RoomsAndPages,every_presentation rooms_and_pages","RoomsAndPages,every_presentation finite_iff_paged other_start byPages_map rooms_and_pages")
t=t.replace("every presentation has its group as classes of words\"","the groups of this form are exactly the finitely presented ones; the closed plays at another position that can be reached have the same rooms and pages\"")
assert "finite_iff_paged" in t and "exactly the finitely presented" in t
io.open(r+'r.txt','w',encoding='utf-8',newline='\n').write(t)
e=io.open(r+'e.txt',encoding='utf-8').read()
e=e.replace("`every_presentation` `rooms_and_pages`","`every_presentation` `finite_iff_paged` `other_start` `rooms_and_pages`")
e=e.replace("respect the relations and undo each other.\n","respect the relations and undo each other. So the groups of this form are exactly the finitely presented groups. The group at another starting position has the same rooms and pages as soon as some play leads there.\n")
assert "finite_iff_paged" in e and "So the groups of this form" in e
io.open(r+'e.txt','w',encoding='utf-8',newline='\n').write(e)
