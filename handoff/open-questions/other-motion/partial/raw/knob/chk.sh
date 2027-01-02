export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/knob; (echo "import Motion"; cat "$@") > At.lean; LEAN_PATH=/root/work/lib timeout 300 lean -j1 At.lean 2>&1 | head -${L:-70}
