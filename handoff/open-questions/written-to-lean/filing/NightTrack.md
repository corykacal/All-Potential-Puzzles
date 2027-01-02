# NightTrack

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 22 seconds to compile. Imports NightLine.

2. Row for `index/lean.csv`:

```
NightTrack,single_legal track_get,"The track of Night Line built from the wiring list of 3n sites is one closed loop exactly when every center except signal 1 has a right signal above it and every run of supporting right signals after a non-supporting one is even, for every number of signals",NightLine,cost
```

3. No entry of its own in `index/theorems.md`. It is named in the entry `night_keys_lean`, see `NightKeys.md`.

4. Sentences to change:

* `research/travel/night_formal.md`, "What Lean does not cover": replace "The passage from wires to the run rule is not formalized. It is the [determinant argument](../puzzles/hand_trial.md#reading-the-track-without-tracing-it) of the original note." by "The passage from wires to the run rule is now in Lean too, in [NightTrack.lean](../../proofs/NightTrack.lean) (`single_legal`). The proof there colors the track from the last signal down and does not use the [determinant argument](../puzzles/hand_trial.md#reading-the-track-without-tracing-it) of the original note."
* `proofs/NightLine.lean`, header: replace "The passage from wires to the run rule is not formalized." by "NightTrack.lean proves that the run rule says exactly when the wires form a single loop."
* `research/families.csv`, row `night_lean`, limit: replace "wiring and script counts and physical play are not formalized" by "script counts and physical play are not formalized".
* `research/puzzles/hand_trial.md`, end of "Proof from the wiring": after "This proves the rule." add "Lean checks the same statement from the wiring list on, for every $n$, in [NightTrack.lean](../../proofs/NightTrack.lean). That proof uses no determinant. It takes the signals from the last one down. The part of the track seen so far has four open ends, joined in one of two ways, and each signal keeps this, changes it or closes a loop."

5. Errors and gaps in the note: none found. The wiring list, the table of pictures with its exception at $A_1$, and the run rule are right for every $n$.
