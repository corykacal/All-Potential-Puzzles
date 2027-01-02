#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/rope
LEAN_PATH=/root/work/lib:/root/work/rope timeout 300 lean -j1 "$@"
