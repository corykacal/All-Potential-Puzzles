export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/rope; python3 asm.py "$@"
cat /root/work/lib/Motion.lean ThickRope.lean > /tmp/rope_x.lean && timeout 300 lean -j1 /tmp/rope_x.lean 2>&1 | head -${N:-40}
python3 -c "[print(i,l) for i,l in enumerate(open('ThickRope.lean'),1) if len(l)>101]"
