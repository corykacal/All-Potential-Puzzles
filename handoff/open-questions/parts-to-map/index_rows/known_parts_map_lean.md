### verified_cell_decomposition
- cite: Bertot and Portet, Formally Verifying a Vertical Cell Decomposition Algorithm, ITP 2025, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.24
- says: A program cuts a plane scene with straight segments as obstacles into cells, and a proof assistant checks that the cells are safe. That the cells cover the whole free space and that neighbours meet through doors is stated as not yet proved.
- gives: The nearest formal proof found for `parts_map_exact`. It covers one moving point in the plane and the safety of cells.
- use: The sweep that builds the cells. Covering, chains and the converse for motions are in `proofs/PartsMap.lean`.
- where: proofs/PartsMap.lean
- for: M
