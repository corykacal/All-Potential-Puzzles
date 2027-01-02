import sys; from exact_lib import *
h=Q(289,10000); m=Q(44,100); k=int(sys.argv[1])
a=[(m,1,1,1,h,'1 leaning, b=1, left rod at choice b'),(m,1,0,1,h,'2 leaning, b=1, left rod at choice a'),(m,Q(1,2),0,1,h,'3 leaning, b halfway'),(m,0,0,1,h,'4 leaning, b=0'),(m,0,0,0,h,'5 leaning, b=0, right rod at choice not b'),(Q(1,2),Q(1,2),0,1,Q(0),'6 control, no lean, b halfway')][k]
check(*a)
