# Classic puzzles as boxes of plates and rods

**Unfinished. The boxes below run and are checked. Missing are the proofs that the lists of rules are as short as they can be for these codes, a token puzzle on a railway Y, and the choice of the best boxes to build.**

[`machine_box`](../../proofs/PlatesOnRods.lean) says that every finite puzzle whose moves can be undone is a closed box of sliding plates with one hidden rod per rule. This note writes out the boxes of ten puzzles that people know. [The program](../../lab/classic_rod_boxes.py) holds every rule, and [its test](../../lab/test_classic_rod_boxes.py) searches all settings.

| Puzzle | Plates | Helpers among them | Rods | Plates per rod | Positions | Shortest solution |
| --- | --- | --- | --- | --- | --- | --- |
| Chinese rings, 3 rings | 5 | 0 | 5 | 2 to 3 | 8 | 5 |
| Chinese rings, 5 rings | 9 | 0 | 14 | 2 to 3 | 32 | 21 |
| Spin-Out, 7 dials | 13 | 0 | 27 | 2 to 3 | 128 | 85 |
| Tower of Hanoi, 3 discs | 8 | 0 | 15 | 3 | 27 | 7 |
| Tower of Hanoi, 4 discs | 11 | 0 | 27 | 3 | 81 | 15 |
| Sliding tiles, 2 by 2 | 9 | 3 | 12 | 3 | 24 | 6 |
| Sliding tiles, 2 by 3 | 45 | 30 | 95 | 2 to 3 | 720 | 21 |
| Rush Hour, 4 by 4, 5 cars | 10 | 0 | 11 | 2 | 34 | 10 |
| Wolf, goat and cabbage | 6 | 2 | 6 | 3 | 10 | 7 |
| Three crossed bars | 7 | 0 | 7 | 2 to 3 | 22 | 9 |
