# Entries for travellers.md

Files: `research/universal/travellers.md`, `research/universal/travellers_prior.md`, `proofs/Travellers.lean`, `lab/travellers.py`, `lab/test_travellers.py`. Link the note from `research/README.md`.

## For index/theorems.md

### turnstile_cuts
- status: lean
- where: proofs/Travellers.lean `cut_rule` `door_open` `no_endless_passage`; research/universal/travellers.md; lab/travellers.py
- says: One traveller walks in a network of turnstiles, each passable at most p net times forward and q back. The network behaves as the turnstile (P, Q) exactly when its least cuts are P forward and Q back, in every state the traveller can leave behind. The walk is the augmenting path of a maximum flow.
- limits: It keeps which trips are possible. The number of passes of a trip is not kept.
- for: M limit

### turnstile_boxes
- status: lean
- where: proofs/Travellers.lean `builds_iff` `builds_closed` `toggle_divides` `square_independent` `no_list_of_boxes` `least_copies`; research/universal/travellers.md
- says: A box of turnstile types builds (P, Q) exactly when it is the coordinatewise minimum of two sums of types. So k stops build m stops exactly when k divides m, infinitely many devices are independent of each other, no numbered list holds all toolkits, and toggles alone need exactly P+Q copies.
- limits: Only devices with one lane whose passes can be undone. A 2023 thesis read only as an abstract has an infinite family of one-use gates.
- for: M limit bound
- needs: turnstile_cuts

### no_remote_control
- status: lean
- where: proofs/Travellers.lean `no_remote_control`; research/universal/travellers.md
- says: If using a passage changes nothing but that passage, a traveller at a who cannot reach d never changes whether d can be reached from c. So devices whose lanes do not affect each other never make a switch that works at a distance.
- limits: Passages may be one-way, breakable or random. It is about one traveller.
- for: M limit

### door_without_traps
- status: written
- where: research/universal/travellers.md Theorems 4 and 5; lab/travellers.py
- says: A door with an opening treadle, a closing treadle and a two-way lane builds every finite device for one traveller without traps, with u+2T copies for T trips and u used pairs of state and entrance. Forced devices with s states and k ports take at most 3sk copies, and for every fixed base device some of them need a constant times sk.
- limits: A trip costs 7 passes plus the entrances in use before and after. 60 random devices were checked by program.
- for: M bound
- needs: door_gadgets

### flat_crossings
- status: written
- where: research/universal/travellers.md Theorems 6 and 7
- says: On a flat board no crossing comes from devices whose lanes do not affect each other. The locking 2-toggle gives no crossing that stays usable without end.
- limits: A crossing with a bounded lead in one direction is open for the locking 2-toggle.
- for: M limit
- needs: no_remote_control turnstile_cuts

### switches_by_traveller
- status: written
- where: research/universal/travellers.md Section 5; lab/travellers.py
- says: Every puzzle of n switches flipped one at a time under any rule is played by one traveller in a hall with one loop for each switch. A shortest solution with m flips becomes (2n-1)m passes, no traps appear and the loops of the move graph are kept. Conversely a traveller puzzle is exactly a puzzle in which one piece takes part in every move.
- limits: Squares of commuting flips are not filled. The number of locks can reach the number of settings. Checked for all rules on three switches and for 200 on four.
- for: M cost

## For index/lean.csv

Travellers,cut_rule door_open no_endless_passage builds_iff builds_closed toggle_divides square_independent no_list_of_boxes least_copies no_remote_control,"One traveller in a network of counting turnstiles sees exactly the least cuts; a box of types builds the minimum of two sums of types, so k stops build m stops iff k divides m, infinitely many devices are independent and no numbered list holds all toolkits; toggles need exactly P+Q copies; passages that change only themselves never work at a distance",,M limit bound

## For index/known.md

Replace the lines `says` and `gives` of `motion_gadgets` by these.

- says: Simulation is tensor product, quotient and restriction (Definition 3.15). Reversible, bounded, acyclic, balanced and all implication classes are closed (4.3, 4.15, 4.17, 4.19, 4.24). One device builds each of about fifteen classes, among them the door for all devices (5.8), the 2-toggle for reversible ones (5.10) and the locking 2-toggle for reversible ones with bounded counts (5.16).
- gives: The list of known classes with their building devices. When a set simulates a device is asked in general (Question 3.2). `turnstile_boxes` answers it for turnstiles. Lengths, traps and the topology of the solution space are not addressed.
- read: tables and the text to Definition 5.3

Add to `says` of `interacting_tunnels`: Section 2.3 leaves open whether the locking 2-toggle makes a full crossing. Add to `gives`: see `flat_crossings`.

### gizmo_thesis
- cite: Unsimulability, Universality, and Undecidability in the Gizmo Framework, thesis, MIT 2023, https://dspace.mit.edu/handle/1721.1/150149
- says: The 1-toggle does not simulate the 2-toggle. Partial results tell which variants of a one-use gate simulate which others.
- read: abstract
- gives: Probably the first infinite family of devices that are not equivalent. It may contain the law for one-way gates with limited uses.
- use: Read it before claiming anything about one-way gates with limited uses.
- for: limit
- where: research/universal/travellers_prior.md

## For index/dead_ends.md

### remote_gate_from_single_lanes
- tried: Build a maze in which a treadle in one corridor works a gate in another from flaps, ratchets and counting turnstiles alone.
- why: Parts whose passages change only themselves never act at a distance, however many are joined.
- where: proofs/Travellers.lean `no_remote_control`
- instead: One part that touches both corridors, such as a rocker between two lanes (`two_state_toggles`).
- for: M

### self_closing_door_as_printed
- tried: Print the published network of self-closing doors for a device as it stands.
- why: The traveller can enter a passage whose door is shut and find no way out. 41 of 60 random devices had such traps.
- where: research/universal/travellers.md Theorem 4; lab/travellers.py
- instead: door_without_traps
- for: M

### stops_by_wrong_bars
- tried: Make a turnstile with m stops from bars with k stops when k does not divide m.
- why: Stops add up like coins.
- where: proofs/Travellers.lean `toggle_divides`
- instead: Bars whose stops add up to m, or linked doors that count in binary.
- for: M bound

## For index/plain_words.md

- Add to the line of trapped, stuck, jam: door_without_traps
- Add to the line of lock, key, latch: no_remote_control
- Add to the line of maze, labyrinth, path: no_remote_control flat_crossings switches_by_traveller
- New line. turnstile, flap, gate, door, treadle, count: turnstile_cuts turnstile_boxes door_without_traps door_gadgets two_state_toggles

## For research/open_questions.md

| Question | What has been established | Next test |
| --- | --- | --- |
| [How many classes of linked reversible devices?](universal/travellers.md) | Every reversible device with lanes that affect each other builds all reversible devices with bounded counts. At least three classes differ. | (M limit) Two lanes, a ring passes the first p times and then the second p times, in a cycle. Decide whether this device and the locking 2-toggle build the 2-toggle for p = 2. A yes would suggest that the list is finite. Every cut between two doors must carry its endless flow through the new device alone. |
| [Lanes that affect each other only later](universal/travellers.md) | Such devices exist from four states on. They never make a switch at a distance, and turnstiles do not build them. | (M limit) Ask whether the smallest one is built from a smaller list together with turnstiles. Start with all networks of two and three copies. |
| [No traps from the self-closing door](universal/travellers.md) | The published construction traps the traveller. A door with two treadles avoids it. | (M) Build the door with two treadles from self-closing doors so that an exit can always be reached, or find an invariant against it. It decides whether the simplest printed part is enough for safe play. |
| [Two states, two lanes, one-way moves allowed](universal/travellers.md) | The reversible ones fall into five classes. | (limit) List all devices by program, join equivalent ones by small networks and separate the rest by closed classes such as bounded use and never changing. |
