#!/bin/bash
# fast.sh F.lean G.lean : check later parts over a compiled base of A..E
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/paper
if [ ! -f PaperBase.olean ]; then
 (cat A.lean; cat B.lean C.lean D.lean E.lean | grep -v '^#print') > PaperBase.lean
 LEAN_PATH=/root/work/lib lean -j1 -o PaperBase.olean PaperBase.lean
fi
(echo "import PaperBase"; cat "$@") > /tmp/paper_f.lean
LEAN_PATH=/root/work/lib:/root/work/paper lean -j1 /tmp/paper_f.lean
