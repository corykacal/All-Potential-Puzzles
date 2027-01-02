#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
export LEAN_PATH=/root/work/lib:/root/work/friction
cd /root/work/friction
exec timeout 300 lean -j1 "$@"
