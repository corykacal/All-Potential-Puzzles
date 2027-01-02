export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/apart; (echo "import Motion"; cat "$@") > T_.lean; time LEAN_PATH=/root/work/lib lean -j1 T_.lean
