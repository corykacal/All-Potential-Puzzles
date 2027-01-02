H='[[(0,0),(1,1)],[(2,0),(3,1)],[(4,0)],[(6,0)]]'
timeout 1000 python3 sat.py 7 3,3,4,4 oooo "$H"
timeout 1000 python3 sat.py 7 3,3,5,5 oooo "$H"
timeout 1500 python3 sat.py 7 4,4,4,4 oooo "$H"
