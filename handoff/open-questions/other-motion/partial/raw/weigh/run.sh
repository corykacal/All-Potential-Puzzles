#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/weigh
LEAN_PATH=/root/work/lib:/root/work/weigh timeout 300 lean -j1 $1 2>&1 | head -${2:-70}
