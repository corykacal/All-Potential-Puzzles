#!/bin/bash
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
LEAN_PATH=/root/work/lib:/root/work/magnets lean -j1 "$@"
