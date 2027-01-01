"""Independent replay for the nine-tile registered comb puzzle.

Each face is one rigid placement. Lift and placement are separate actions.
The verifier tests the exact grid model, not the motion of physical pins.
"""
from itertools import combinations
import unittest

FRONT = {
    "A": "313333 311212 133312 132312",
    "B": "313333 313332 133232 133232",
    "C": "311132 313322 132223 131112",
    "D": "312233 313332 133312 133232",
    "E": "311112 313322 132223 131112",
    "F": "313332 312132 132223 131122",
    "G": "312221 312322 131322 133232",
    "H": "313122 311112 131111 132122",
    "I": "311211 313232 131111 133232",
}
# Lower case records the diagonal flip. Sides are north, east, south, west.
TILES = {k: v.split() for k, v in FRONT.items()}
TILES.update({k.lower(): v.split()[::-1] for k, v in FRONT.items()})
EDGES = [(i,i+1,1) for i in range(9) if i%3 < 2] + [(i,i+3,2) for i in range(6)]


def collision_level(a, b, side):
    return max(int(x)+int(y) for x,y in zip(TILES[a][side], TILES[b][side+2 if side==1 else 0]))


def enumerate_boards(x=4, y=5):
    # Fill from the centre out, checking both incoming and outgoing sides.
    order = (4,1,5,7,3,0,2,8,6)
    pos = [""]*9
    options = {(a,b,k) for a in TILES for b in TILES for k in (1,2)
               if a.upper()!=b.upper() and collision_level(a,b,k) <= (x if k==1 else y)}

    def fill(depth, unused):
        if depth == 9:
            yield "".join(pos)
            return
        place = order[depth]
        for letter in unused:
            for tile in (letter,letter.lower()):
                pos[place] = tile
                if all((pos[i],pos[j],k) in options for i,j,k in EDGES
                       if place in (i,j) and pos[i] and pos[j]):
                    yield from fill(depth+1,unused-{letter})
                pos[place] = ""

    return sorted(fill(0,set(FRONT)))


class CombPuzzleTests(unittest.TestCase):
    def test_all_orientations(self):
        first,second = enumerate_boards()
        self.assertEqual([first,second],["ABCDEFGHI","bidhacfge"])
        self.assertTrue(all(a!=b.upper() for a,b in zip(first,second)))
        def contacts(word):
            return {frozenset([word[i].upper(),word[j].upper()]) for i,j,_ in EDGES}
        self.assertEqual(len(contacts(first)),12)
        self.assertFalse(contacts(first) & contacts(second))
        self.assertEqual(len(enumerate_boards(4,4)),0)
        self.assertEqual(len(enumerate_boards(5,5)),640)

    def test_four_lifts_necessary(self):
        for a in FRONT:
            for b in FRONT:
                if a==b:
                    continue
                for side in (1,2):
                    self.assertGreater(collision_level(a,b.lower(),side),5)
                    self.assertGreater(collision_level(a.lower(),b,side),5)
        # Just before a second flipped placement, that cell and the
        # exterior neighbors of both flipped positions must all be empty.
        def boundary(pair):
            return {v for i,j,_ in EDGES for u,v in [(i,j),(j,i)]
                    if u in pair and v not in pair}
        self.assertEqual(min(len(boundary(pair)) for pair in combinations(range(9),2)),3)

    def test_four_lifts_suffice(self):
        pos = list("ABCDEFGHI")
        lifted = set()
        peak = 0
        for group,cell,tile in zip(["EFHI","G","D","C","A","B","","",""],
                                   [8,7,6,5,3,4,2,1,0],"egfchadib"):
            for item in group:
                pos[pos.index(item)] = ""
                lifted.add(item)
            peak = max(peak,len(lifted))
            self.assertFalse(pos[cell])
            lifted.remove(tile.upper())
            pos[cell] = tile
            for i,j,k in EDGES:
                if pos[i] and pos[j]:
                    self.assertLessEqual(collision_level(pos[i],pos[j],k),4 if k==1 else 5)
        self.assertEqual("".join(pos),"bidhacfge")
        self.assertEqual(peak,4)
        self.assertFalse(lifted)


if __name__ == "__main__":
    unittest.main()
