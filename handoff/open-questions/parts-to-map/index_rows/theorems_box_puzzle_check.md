### box_puzzle_check
- status: lean
- where: proofs/BoxPuzzleCheck.lean `exact_map` `never` `reaches` `escapes` `locked` `graph`; lab/parts_map/to_lean.py
- says: For a puzzle made of axis-parallel boxes of any whole sizes, a finite certificate is checked by the kernel of Lean. If it passes, a continuous motion of all parts leads from the start to an arrangement exactly when the arrangement lies in one of the listed rooms. Further checks show that a goal is reached or never reached, that a part comes out or never does, and which rooms share an arrangement. Eleven small puzzles were settled this way, among them the smallest comb and key box and printed tiles with gaps.
- limits: Sliding only. A puzzle with 60 arrangements took 35 seconds. Certificates from the fast box program cannot be read yet.
- for: M T
- needs: grid_motion
