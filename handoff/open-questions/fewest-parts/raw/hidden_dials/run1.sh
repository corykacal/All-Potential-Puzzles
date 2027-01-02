H='[[(0,0),(1,1)],[(2,0),(3,1)],[(4,0),(5,1)],[(6,0)]]'
timeout 1200 python3 sat.py 7 3,3,3,3 oooo "$H"
timeout 1500 python3 sat.py 7 3,3,3,4 oooo "$H"
timeout 1500 python3 sat.py 7 4,4,4,4 oooo "$H"
