export A=/home/user/swarm/o_powers/scratch/alg
export LD_LIBRARY_PATH=$A/usr/lib/x86_64-linux-gnu
export GAPBIN="$A/usr/lib/x86_64-linux-gnu/gap/gap -l $A/usr/share/gap;$A/usr/lib/gap -q"
export SINGULARPATH=$A/usr/share/singular/LIB
gapq(){ nice -n 10 $A/usr/lib/x86_64-linux-gnu/gap/gap -l "$A/usr/share/gap" -q "$@"; }
sing(){ nice -n 10 $A/usr/bin/Singular -q "$@"; }
gpq(){ nice -n 10 $A/usr/bin/gp-2.15 -q "$@"; }
