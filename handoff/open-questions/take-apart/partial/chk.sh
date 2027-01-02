cd /root/work/imitation/lean; export LEAN_PATH=/root/olean:.
for f in "$@"; do timeout 1500 lean -o $f.olean $f.lean 2>&1 | cut -c1-300 | head -60; done; cp *.lean *.sh /mnt/project-files/handoff/open-questions/take-apart/partial/; echo ok
