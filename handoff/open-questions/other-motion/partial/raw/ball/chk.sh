export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/ball
(echo "import Motion"; cat body.lean foot.txt) > T.lean
LEAN_PATH=/root/work/lib timeout 110 lean -j1 T.lean 2>&1 | head -${1:-70}
