#!/bin/bash
# quick check against a compiled PairGates
cd /home/user/swarm/corner_contacts/scratch
(echo "import PairGates"; cat ../proofs/CornerContacts.lean) > All.lean
LEAN_PATH=$PWD timeout 110 /opt/lean/lean-4.12.0-linux/bin/lean -j1 All.lean 2>&1 | head -${1:-60}
