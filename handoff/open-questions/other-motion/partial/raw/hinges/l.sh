#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cd /root/work/hinges; LEAN_PATH=/root/work/lib:/root/work/hinges timeout 300 lean -j1 "$@"
