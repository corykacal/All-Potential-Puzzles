# run the index check on the trial copy, listing its files directly
import os,sys,runpy,subprocess
root=sys.argv[1]; os.chdir(root)
files=sorted(os.path.relpath(os.path.join(d,f),root) for d,_,fs in os.walk(root) for f in fs)
real=subprocess.run
def fake(cmd,*a,**k):
    if list(cmd[:2])==['git','ls-files']: return subprocess.CompletedProcess(cmd,0,'\n'.join(files)+'\n','')
    return real(cmd,*a,**k)
subprocess.run=fake; sys.argv=['lab/index.py','--check']; sys.path.insert(0,root+'/lab'); runpy.run_path(root+'/lab/index.py',run_name='__main__')
