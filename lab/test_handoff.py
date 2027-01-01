"""Read legal settings back from the physical geometry, then audit the route."""
import unittest
from itertools import product
from collections import deque

if __package__:
    from .handoff import design, search, moves, NAMES, START, GOAL
    from .test_cam_bank import detents
else:
    from handoff import design, search, moves, NAMES, START, GOAL
    from test_cam_bank import detents


def geometry_failures(model,state):
    word,stop=state
    failed={name for name,shaft in zip("ABCD",model["shafts"])
            if not set(detents(model,word,shaft))}
    rail=model["gate_rail"]
    for stud,probe in product(rail["studs"],rail["probes"]):
        x,y,z=stud["center_at_zero"]
        x+=24*((word>>(stud["slider"]-1))&1)
        a,b,c=probe["center_at_zero"]
        # Check every contact, including pieces in different rows.
        if all(abs(d)*2<u+v for d,u,v in zip((x-a,y-b-stop,z-c),stud["size"],probe["size"])):
            failed.add("G"+str(stud["slider"]))
    return failed


class HandoffTests(unittest.TestCase):
    def test_all_rule_subsets(self):
        model=design()
        f={v:geometry_failures(model,v) for v in product(range(16),range(5))}
        for mask in range(64):
            omit={name for i,name in enumerate(NAMES) if mask>>i&1}
            allowed={v for v,collisions in f.items() if collisions<=omit}
            # Reverse breadth-first search and independent counting.
            todo=deque([GOAL])
            distance={GOAL:0}
            ways={GOAL:1}
            while todo:
                u=todo.popleft()
                for v in allowed:
                    if abs(u[1]-v[1])+(u[0]^v[0]).bit_count()!=1:
                        continue
                    if v not in distance:
                        todo.append(v)
                        distance[v]=distance[u]+1
                        ways[v]=0
                    if distance[v]==distance[u]+1:
                        ways[v]+=ways[u]
            route=search(omit)
            self.assertEqual(len(allowed),route["legal"])
            self.assertEqual((distance[START],ways[START]),(route["distance"],route["shortest"]))
            if mask==0:
                self.assertEqual((len(allowed),distance[START],ways[START]),(31,20,1))
            else:
                self.assertLess(distance[START],20)
        self.assertEqual([search([name])["distance"] for name in NAMES],[10,8,8,16,10,12])
        self.assertEqual([search(s)["distance"] for s in (NAMES,NAMES[:4],NAMES[4:])],[6,8,10])

    def test_program(self):
        model=design()
        program=moves()
        angles=program["initial_degrees"]
        path=[START]
        for step in program["moves"]:
            v,j=path[-1]
            if "shaft" in step:
                self.assertEqual(abs(step["turn_degrees"]),120)
                i=step["shaft"]-1
                angles[i]=(angles[i]+step["turn_degrees"])%360
            else:
                if "slider" in step:
                    bit=1<<(step["slider"]-1)
                    self.assertEqual(step["shift_mm"],-24 if v&bit else 24)
                    v^=bit
                else:
                    self.assertEqual(abs(step["rail_mm"]),1)
                    j+=step["rail_mm"]
                path.append((v,j))
            self.assertFalse(geometry_failures(model,(v,j)))
            for angle,shaft in zip(angles,model["shafts"]):
                self.assertIn(angle,detents(model,v,shaft))
        self.assertEqual(path,search()["route"])
        self.assertEqual(len(program["moves"]),36)


if __name__=="__main__":
    unittest.main()
