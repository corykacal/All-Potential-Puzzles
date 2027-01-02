export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/weigh; LEAN_PATH=/root/work/lib:/root/work/weigh lean -j1 -o $1.olean $1.lean 2>&1 | head -60
