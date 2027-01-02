# run the library's index check on the scratch copy with a plain file listing in place of git
import os, sys
root='/home/user/swarm/every_group_review/scratch/libcopy'
sys.path.insert(0,root+'/lab'); sys.dont_write_bytecode=True
import index
files={os.path.relpath(os.path.join(d,f),root) for d,_,fs in os.walk(root) for f in fs if '__pycache__' not in d}
index.committed=lambda: set(files)
index.tracked=lambda *a: sorted(files)
sys.exit(index.check())
