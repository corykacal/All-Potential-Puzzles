#!/bin/bash
# save.sh PARTS... : join the parts and copy to the handoff folder
cd /root/work/four-movers
(sed '/^end FourMovers/d' A.lean; cat "$@"; echo; echo "end FourMovers") > FourMovers.lean
cp FourMovers.lean /mnt/project-files/handoff/open-questions/universal/proofs/FourMovers.lean
