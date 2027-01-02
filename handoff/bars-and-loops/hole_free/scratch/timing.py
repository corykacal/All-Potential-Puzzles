import sys,time,unittest
sys.path.insert(0,'/home/user/swarm/hole_free/lab')
mod=__import__(sys.argv[1]); 
suite=unittest.defaultTestLoader.loadTestsFromModule(mod)
def it(s):
    for t in s:
        if isinstance(t,unittest.TestSuite): yield from it(t)
        else: yield t
for t in it(suite):
    r=unittest.TestResult(); a=time.process_time(); t.run(r); print(f'{time.process_time()-a:6.2f}',t.id(),'ok' if r.wasSuccessful() else r.failures or r.errors)
