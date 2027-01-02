# Marble machines: the logic (draft)

Status: outline. Claim 1 and the part of claim 3 about balls that count at one or both of their stations are in Lean ([MarbleLogic.lean](../../proofs/MarbleLogic.lean), `same_plays` and `motion_sound`). Claim 2 is half done in the same file: the flag passes only if the circuit accepts, but it is not proved that every allowed move can be made. The program [marble_logic.py](../../lab/marble_logic.py) compared 150 random rule lists and 60 random circuits with their machines and found no fault. Claim 4 is an argument on paper, and the program shows an example of the failure.

## Model

A marble machine has finitely many balls. Each ball has its own track with two or three stations. A list of clashes names pairs of stations of different balls that may not both be occupied. One ball moves at a time from a station to a neighboring station of its own track.

## Claims to be proved and checked

1. Clauses. Take n shown switches and m clauses of at most three literals, no clause containing a switch and its opposite. There is a marble machine with n + 3m + m balls: the n switches, one relay per literal use, one ball per clause on a ring track with three stations. Every station clashes with at most two others and every ball touches at most three others. The machine shows exactly the plays of the clause puzzle, from every hidden state.
   Design: the relays that use one literal form a chain. A raised relay needs the relay before it raised, and the first needs the switch to satisfy the literal. The clause ball at station k needs relay k raised.
2. Whole puzzles. Positions are codes of n bits. A circuit of g two-input gates decides a symmetric relation R(A,B). There is a marble machine with 4n + 6g + 2 balls: registers A and B (2n balls with a middle station), 2n locks, a flag with stations 0, M, 1, two rails per gate, and one relay per use. Shown moves are passes of the flag.
3. Balls on the way. If the zones of the stations cover each track and zones of stations that are not neighbors are disjoint, then every continuous motion, with any number of balls moving at once, follows a play of the machine with the same shown moves.
   If a ball under way is counted at no station, the chain of relays leaks and claim 1 is false.
4. A clause ball cannot work on a Y track in the continuous version. At the fork all three literals would be needed false or the clause leaks. A ring track works. Whole puzzles need no ring and no Y.
