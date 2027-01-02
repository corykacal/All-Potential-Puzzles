export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
(echo "import Motion"; cat /root/work/flex/$1) > /root/work/flex/T.lean; LEAN_PATH=/root/work/lib lean -j1 /root/work/flex/T.lean 2>&1 | head -${2:-60}
