s=open('out_main.md').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
rep("""Give me the shapes of some rigid parts. Which puzzle do they make? This note defines the answer from the shapes alone, for parts that slide, and proves that it is finite and computable. It then treats printed parts with gaps and the gaps at which a puzzle changes. [A second note](parts_to_map_limits.md) treats the size of the map, parts that turn and fewest moves. Every proof below is written and has had no second reading.""",
"""Which puzzle does a set of rigid parts make? This note defines the answer from the shapes alone, for parts that slide, and proves that it is finite and computable. It then treats printed parts with gaps. [A second note](parts_to_map_limits.md) treats size, parts that turn and fewest moves. The proofs are written and have had no second reading.""")
rep(" These are the small motions that the parts allow.","")
rep("A small program enumerated these from the definition. Other contacts do not clutter the map. A block that slides past another one without being hindered stays in one class.","A program listed these from the definition. A block that slides past another one without being hindered stays in one class.")
rep(" A goal that cuts through a class is added as one more marked set, and T then also records the directions that stay in it."," If a goal cuts through a class, T also records the directions that stay in the goal.")
rep(" The map forgets the loop. The rooms do not. They are convex, so the pattern of their common points has all loops of F"," The map forgets the loop. The rooms keep it. They are convex, so the pattern of their common points has all loops of F")
rep(" No bound on the size of F is needed. By Helly's theorem sets of N + 2 indices suffice."," F may be unbounded. By Helly's theorem sets of at most N + 2 indices suffice.")
rep("The exact map of printed parts is useless to a player. Each stop becomes a small box with corners and edges of its own.\n\n","In printed parts each stop becomes a small box with corners and edges of its own, which is no use to a player.\n\n")
rep(" A program confirmed both pictures."," A program confirmed this picture.")
rep("The number of opened rooms is the real cost.","The cost is decided by the number of opened rooms.")
rep(" Its face directions are fixed and its bounds linear in e. The insides of parts never overlap in the limit unless they overlap before it, so the union is closed. The rooms found in this way need not grow one by one, but (1) and (2) hold and e* is one of the values g(A)."," Its face directions are fixed and its bounds are linear in e. The union is closed: two insides that overlap at e still overlap a little above e. Rooms found in this way need not grow one by one, but (1) and (2) hold and e* is one of the values g(A).")
rep(" A round C bends the faces at inner edges, and the result is then exact only between an inner and an outer polytope."," A round C makes curved faces at inner edges. Then only bounds from an inner and an outer polytope remain.")
rep("The cap cannot be avoided. A play of 0.2 mm and a real step of 0.2 mm are the same shape. So the program should state the range of caps that gives the same map.","A cap is needed, because a play of 0.2 mm and a real step of 0.2 mm are the same shape. The program should state the range of caps that gives the same map.")
open('out_main.md','w').write(s)
t=open('out_limits.md').read()
a="it turns with zero margin, and no inner map finds it."; assert a in t
t=t.replace(a,"it turns with zero margin, and an inner map with an error allowance never finds it.")
a="**What the error bounds must supply:** there is"; assert a in t
t=t.replace(a,"The error bounds of the program must supply")
t=t.replace("supply δ(h), tending to 0 with h, with","supply a number δ(h), tending to 0 with h, with")
open('out_limits.md','w').write(t)
