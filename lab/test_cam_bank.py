"""Check the concrete cam puzzle by measuring interference at each registration."""
from itertools import product
import unittest

if __package__:
    from .cam_bank import DEMO, geometry, lift
else:
    from cam_bank import DEMO, geometry, lift


def detents(model, state, shaft):
    # At the selected angle the corresponding lobe extends below the pad top.
    # Other lobes are at ±120 degrees and stay above it.
    for lobe in shaft["lobes"]:
        if all(abs(p["center_at_zero"][0]+24*((state>>(p["slider"]-1))&1)-shaft["x"])>17+4.5
               or abs(p["center_at_zero"][1]-lobe["y"])>2+0.5 for p in model["pads"]):
            yield lobe["down_degrees"]


class CamBankTests(unittest.TestCase):
    def test_paths_from_geometry(self):
        for omit, distance in enumerate([6,4,2,2,4]):
            model=geometry(dict(DEMO,shafts=[s for i,s in enumerate(DEMO["shafts"]) if i+1!=omit]))
            options={v:[set(detents(model,v,s)) for s in model["shafts"]] for v in range(16)}
            legal={v for v in options if all(options[v])}
            if not omit:
                self.assertEqual(legal,{0,3,6,7,8,9,13,14,15})
            paths={0:[[0]]}
            for _ in range(distance):
                self.assertNotIn(3,paths)
                nxt={}
                for u, routes in paths.items():
                    for v in legal:
                        if (u^v).bit_count()==1:
                            self.assertTrue(all(a&b for a,b in zip(options[u],options[v])))
                            nxt.setdefault(v,[]).extend(path+[v] for path in routes)
                paths=nxt
            self.assertEqual(len(paths[3]),1)
            if not omit:
                self.assertEqual(paths[3][0],DEMO["path"])

    def test_physical_lift(self):
        model=geometry(DEMO)
        action=lift(DEMO)
        angles=action["initial_degrees"]
        path=[0]
        for move in action["moves"]:
            if "shaft" in move:
                i=move["shaft"]-1
                self.assertEqual(abs(move["turn_degrees"]),120)
                angles[i]=(angles[i]+move["turn_degrees"])%360
            else:
                delta=move["shift_mm"]
                self.assertEqual(abs(delta),24)
                bit=1<<(move["slider"]-1)
                self.assertEqual(bool(path[-1]&bit),delta<0)
                path.append(path[-1]^bit)
            self.assertTrue(all(a in detents(model,path[-1],s) for a,s in zip(angles,model["shafts"])))
        self.assertEqual(path,DEMO["path"])

    def test_local_rule(self):
        for signs in product([-1,1],repeat=3):
            data=dict(sliders=3,shafts=[[s*(i+1) for i,s in enumerate(signs)]])
            model=geometry(data)
            for state in range(8):
                self.assertEqual(set(detents(model,state,model["shafts"][0])),
                                 {i*120 for i,s in enumerate(signs) if bool(state & (1<<i))==(s>0)})
        with self.assertRaises(ValueError):
            lift(dict(DEMO,path=[0,3]))
        with self.assertRaises(ValueError):
            lift(dict(DEMO,path=[0,1]))
        with self.assertRaises(ValueError):
            geometry(dict(DEMO,shafts=[[1,-1,2]]))


if __name__=="__main__":
    unittest.main()
