# Earlier work on one traveller among changing devices

This page belongs to [One traveller among devices that change when it passes](travellers.md). It says what is known, where, and how much of each source was read. The literature calls a device a gadget or gizmo, a lane a tunnel, and standing in simulation.

## Which devices build which

[Chung, Demaine, Diomidova, Hendrickson, Hu, Layers, Lynch, Nag, Gadgets and Gizmos, 2612.10147](https://arxiv.org/abs/2612.10147). Read: the tables and the text up to Definition 5.3. The proofs of Section 5 were cut off.

- A gizmo is a set of sequences of trips (3.6). Simulation is tensor product, quotient and restriction (3.15).
- When a set simulates a device is asked as Question 3.2. No general answer was found in the part read.
- Closed under simulation: classes given by implication properties, an infinite family of definitions (4.3), reversible (4.15), at most n trips (4.17), acyclic (4.19), bounded counts, called balanced (4.24).
- One device builds each of these classes (Table 2). Everything: the door (5.8), the self-closing door and mismatched one-use gates (5.9). Reversible: the 2-toggle (5.10), the lock with tripwire (5.11). Reversible with bounded counts: the locking 2-toggle and the lockable toggle (5.16). At most n trips: ordered one-use gates (5.19). Acyclic: the brittle door (5.20). Never changing: the one-way passage (5.45) and the corridor (5.46). Further rows cover one-use gates and passages that close each other (5.27 to 5.42).
- There are uncountably many gizmos with three ports when infinitely many states are allowed (3.5.4). `no_list_of_boxes` is a different statement: it counts toolkits of finite devices.
- No statement about flows, cuts or divisibility was found in the part read.

[Unsimulability, Universality, and Undecidability in the Gizmo Framework](https://dspace.mit.edu/handle/1721.1/150149), thesis, MIT 2023. **Read only as an abstract**, the file could not be opened. It proves that the 1-toggle does not simulate the 2-toggle and gives partial results on variants of the one-use gate. Section 1.1 of 2612.10147 says that a 2023 thesis, apparently this one, characterizes simulation between infinitely many such variants. So infinitely many classes were known before, and the one-way case in Section 1 of our note may be in it.

## Which devices are hard

- [Demaine, Hendrickson, Lynch, 1812.03592](https://arxiv.org/abs/1812.03592). Read: definitions, statements, Section 2. Without linked tunnels reachability is in NL (Theorem 2). Every reversible deterministic device with linked tunnels simulates the locking 2-toggle (3), also in the plane (9), and is PSPACE-complete (7, 10). Theorem 2 and our Theorem 3 rest on the same observation, that only the first use of each passage matters. Section 2.3 leaves open whether the locking 2-toggle makes a full crossing.
- [Demaine, Grosof, Lynch, Rudoy, 1806.03539](https://arxiv.org/abs/1806.03539). Read: statements. The four linked pairs of two-state tunnels simulate one another (5.1). They make crossings (Lemma 4.10). Two-state reversible deterministic devices are PSPACE-complete with such a pair and in P otherwise (7.1). This is a classification by difficulty. The five classes of our note are a classification by simulation.
- [Ani, Demaine, Diomidova, Hendrickson, Lynch, 2204.00600](https://arxiv.org/abs/2204.00600). Read: statements. Reaching a full configuration, and classifications of one-state and acyclic devices by difficulty.

## One device for everything

- [Bosboom, Demaine, Diomidova, Hendrickson, Layers, Lynch, 2006.01256](https://arxiv.org/abs/2006.01256). Read: Section 2. Every device from one self-closing door for each state (2.4), many lanes from simple doors (2.3), crossings (2.6), the plane (2.7), doors opened and closed on purpose (3.7). Counts of copies and passes are implicit. Traps are not discussed in the part read, and the definition of simulation allows them.
- [Ani, Demaine, Hendrickson, Lynch, 2005.03192](https://arxiv.org/abs/2005.03192). One switch for devices with separate entrances and exits. Quoted from the library, not read again.

## Searches

No earlier result was found for the cut rule, the rule for boxes, uncountably many toolkits, the number of copies, the limits on flat boards or a construction without traps. We looked in the papers above, searched the web for simulation with limited uses, maximum flow by one token, infinite families of inequivalent devices, uncountably many closed classes and crossings from the locking 2-toggle, and searched this library.
