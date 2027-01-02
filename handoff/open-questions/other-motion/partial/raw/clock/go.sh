export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/clock && python3 build.py $1 && cat ../lib/Motion.lean SelfMovers.lean > /tmp/clockx.lean && lean -j1 /tmp/clockx.lean
