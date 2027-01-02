#!/bin/bash
# usage: run.sh files... ; joins them after an import line and checks
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
(echo "import Motion"; cat "$@") > /tmp/push_x.lean
LEAN_PATH=/root/work/lib timeout 300 lean -j1 /tmp/push_x.lean
