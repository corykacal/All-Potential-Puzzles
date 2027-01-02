# Friction by simulation

Small simulations that push the real shapes of some puzzles and look for the friction at which they lock. They need Python 3, numpy and [MuJoCo](https://mujoco.org). **Nothing has been printed or measured.**

Results and advice: [SIM.md](SIM.md). Proofs: [when friction stops a move](../../../research/puzzles/friction.md). For a new puzzle use [friction.js](../friction.js) first. It is quicker and works from the rig.

Run everything from this folder, as in `python calibrate.py`. Each `.out` file is the saved output of the program with the same name.

| File | What it does | State |
|---|---|---|
| `lib.py` | A finger that pushes, a friction search, and boxes | used by the others |
| `calibrate.py` | Checks the jam rules for drawers, captive feet and ramps | done |
| `latchkey.py`, `latchkey2.py`, `latchkey3.py`, `latchkey4.py` | Latchkey: by place, by height of push, with changed parts, and held by finger and thumb | done, on the earlier key with a tall ring |
| `latchkey5.py`, `key3.py` | Latchkey: the new key with a low head | done, see SIM.md |
| `keybunch.py` | Key Bunch: can a tooth lift the ring? | done, on the earlier ring without ears |
| `freewheel.py`, `freewheel2.py` | Freewheel: 12 pegs pushed round a closed lane, flat | done for the board with 22 pegs. Leaning pegs are not in it |
| `stopper.py` | Stopper: a block in a lane | done |
| `tips.py` | Freewheel: one peg pushed high or low | done |
| `heart.py`, `flip.py`, `more.py` | Heartmend: turning the ring and turning one half over | done, see SIM.md |
| `birdcage.py`, `cage2.py`, `cage3.py`, `turn2.py` | Caged Bird: lifting the cage and turning a post | partial |

`audit_scripts.zip` holds the sums behind two audits and the check of `friction.js`. They are rough scripts, kept so that the numbers can be traced. Unpack them here and run them from the top folder of the project.

- `audit_site/`: [puzzles on the website](../../../research/puzzles/friction_audit_site.md)
- `audit_lab/`: [puzzles in the lab](../../../research/puzzles/friction_audit_lab.md)
- `tool/`: cases with a known answer, used to check `friction.js`
