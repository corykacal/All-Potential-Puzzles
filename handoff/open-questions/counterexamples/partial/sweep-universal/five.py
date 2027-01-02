exec(open('mirror.py').read().split("t0=time.time()")[0])
import threading
from pysat.solvers import Cadical153
