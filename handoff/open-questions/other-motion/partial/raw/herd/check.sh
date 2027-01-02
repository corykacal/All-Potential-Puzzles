export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cat /root/work/lib/Motion.lean $1 > /tmp/herd_x.lean && lean -j1 /tmp/herd_x.lean
python3 -c "import sys;[print('long',i+1) for i,l in enumerate(open(sys.argv[1])) if len(l)>101]" $1
