cd /home/user/swarm/many_hands/scratch
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
(echo "import Unwind"; cat ../proofs/ManyHands.lean) > MH.lean; LEAN_PATH=. nice lean -j1 MH.lean | grep -v "^note" | head -${1:-60}; date
