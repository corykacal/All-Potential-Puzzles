#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/paper
cat "$@" > /tmp/paper_x.lean
time LEAN_PATH=/root/work/lib:/root/work/paper lean -j1 /tmp/paper_x.lean
