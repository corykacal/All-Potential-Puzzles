"""Regression checks for the two released grids. Run with python test_model.py."""
import unittest
from pathlib import Path
from search import *

class Tests(unittest.TestCase):
    def test_grid(self):
        for rails,total,count,depth,ties in [(2,792,192,5,3),(3,167960,15750,9,16)]:
            m=Model(rails,4)
            rows,stats=search(m,None,record=False)
            self.assertEqual(stats['gate_subsets'],total)
            self.assertEqual(len(rows),count)
            self.assertEqual(rows[0][0][0],depth)
            self.assertEqual(stats['min_crossing_histogram'][depth],ties)
            for score,ids in rows:
                s=solve(m,ids)
                self.assertTrue(s['min_clearance_mm']>1.05)
                self.assertEqual(len(s['gate_order']),score[0])
                self.assertEqual(len(set(s['cells'])),1+score[0])
                self.assertEqual(s['cells'][-1],m.end)
                self.assertGreater(s['poses_mm_deg'][-1][0],m.outer+m.d)
    def test_blockage(self):
        m=Model(2,4,gap=2.5)
        self.assertLess(solve(m,[0,1,7,10,11])['min_clearance_mm'],0)
        with self.assertRaises(ValueError): Model(2,4,gap=6.5).check()
    def test_solid_wall_is_not_a_gate(self):
        m=Model(2,4)
        f=geometry(m,[0,1,7,10,11])
        self.assertLess(clearance(m,f,m.pose(1,0),m.pose(2,0)),0)
        self.assertLess(clearance(m,f,m.pose(1,0),m.pose(1,1)),0)
    def test_tree_rejection(self):
        self.assertIsNone(path_in_tree(list(Model(2,4).edges()),(0,1,9,4,5),1,5))
    def test_angles(self):
        self.assertAlmostEqual(angle_distance(-.5,.1,TAU+.2,TAU+.4),.1)
        self.assertAlmostEqual(angle_distance(.1,-.5,TAU-.2,TAU+.4),0)
    def test_exact_gap(self):
        m=Model(2,4)
        s=solve(m,[0,1,7,10,11])
        self.assertAlmostEqual(s['min_clearance_mm'],sqrt(2)*m.h-m.d)
if __name__=='__main__': unittest.main()
