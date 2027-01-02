from classes import *
# shaft x in [0,1], y in [-2,2]; channel x in [0,4], y in [0,1]. Pin 1x2, key 2x1
W=[(-3,-5,0,5),(-3,-5,5,-2),(-3,2,5,5),(1,-5,7,0),(1,1,7,5),(4,-5,7,5)]
K=[(0,0,2,1)]; B=[(0,-2,1,0)]
# loose shifts: key x 0..2, pin y 0..2
r=run([W,K,B],-1,2,2); show('pin and key',r,True)
