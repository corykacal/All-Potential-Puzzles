import sys,time,unittest
sys.path.insert(0,'/home/user/swarm/o_movers/lab')
import test_one_body as t
for n in unittest.defaultTestLoader.getTestCaseNames(t.OneBody):
    a=time.time(); r=unittest.TestResult(); t.OneBody(n).run(r); print(n,round(time.time()-a,2),'OK' if r.wasSuccessful() else (r.errors+r.failures)[0][1][-600:])
