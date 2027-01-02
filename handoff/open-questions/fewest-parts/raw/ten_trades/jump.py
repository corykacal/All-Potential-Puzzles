from test_twelve_trades import *
J=(12,"012 016 02a 03b 048 057 068 079 09b 127 139 13a 149 14b 156 15b 178 18a 235 238 245 247 268 269 29b 2ab 349 367 37a 38b 457 46b 48a 589 58b 59a 67b 69a 789 7ab",(("034 05a 356 46a","035 04a 346 56a"),),None)
for b,f in corners(J): print(b,len(f),resolve(12,f)[1:],cup_rank(12,f),homology(f))
