# Loose boxes with a secret: partial second reading, and an idea for a small box

Read: `research/universal/hidden_loose.md`, `proofs/HiddenLoose.lean`. Checked by hand only. Nothing was run, no Lean written, no literature read. There are no scripts or outputs.

## Second reading

**Found right:** the Lean statements against Theorems 1 and 2(a); Theorem 3 with turning; the solid box of 2(b) (squared center distance at most 10.25 < 16; a plug sinks at most 1 into a tube, and that unit belongs to the room); 2(c) apart from E6; at most n! homes, about k·n^c sets; the proofs of Propositions 4 and 5; the scale half of Proposition 6.

**Not checked:** Lean proofs line by line, the program and its 300 puzzles, cited papers, the plate-and-rod box for shared rooms.

No leak was found in the box of Theorem 2 or the three doors. Plugs cannot leave their rooms or be touched from outside, and each room has one plug.

**Errors and gaps, with repairs**

* **E1, "entered".** 2(b) and 3(c) fail as worded for one refused push that starts outside a shut room and leads through it: the ball never entered, yet the record tells. Lean is right (`Within` covers refused pushes). Say: "no carried out *or refused* push has a position in a room about which the secrets differ".
* **E2, old box (section 6).** Proposition 4 needs a hidden part that cannot yield further. A loosened slider can turn, which is not checked, and each dead end is stopped by two sliders, not one. So "loose guides give away which slider blocks" is a draft. Exact repair for tips (written): *A plate has two equal ball tips. Hidden part i touches only tip i and may slide and turn. Push the untilted plate down until either tip would be at its lowest possible place. Turn it about the center of tip 1 so that tip 2 goes lower, with nothing else in the way. For secret 1 the tip has not moved, so the hidden part rests and the turn is carried out. For secret 2 the tip is lower than any hidden position allows, so it is refused.* The old box would need such tips.
* **E3, Proposition 6.** "Never be sure" also needs that pushes are known only through the inexact readings. Then stretching [0,5] to [0,5+δ] and reading the midpoint fits both labels when δ ≤ 2e.
* **E4, Proposition 5.** "A symmetry keeps a secret only if it moves hidden parts" is false: the secret may be safe for other reasons. Say "proves it safe only if".
* **E5, shared rooms.** If hidden plates count as visible, a refused push stands for all their joint motions. None may put an arm into a room about which the secrets differ. Not shown.
* **E6.** 2(a) in Lean covers possible starts only, not that the home reached matches the commands made, which 2(c) uses. The same induction should give it.
* **E7.** `stations_alike`, `slot` and the door sizes use whole-number positions.
* **E8.** "Turning is open for plates and rods" should cite `plate_turns` (written).

## Size: polynomially many parts? (idea, unproved)

Keep the secret s fixed. A visible machine stores g and sets n visible bits σ_i = [g(i) ∈ D_a]. A gadget answers only σ_s.

* One hidden ball K lies in a flat channel with two lanes. The divider has a gap at each of n stations.
* A closed cage holds the loose inserts of station i. For i ≠ s one insert fills the gap. For i = s two ramps form a diagonal corridor from lower to upper lane and close the other two ends. Both are needed, or K can be trapped when play is reversed.
* A visible slider moves cage i into the channel if σ_i = 1, otherwise a plain divider piece.
* A thin visible sheet in a slit at mid-height sweeps K to the far end. K lands in the upper room exactly when σ_s = 1. A wall closes that room and a probe tests it.

Why it may be safe: inserts rest in their cages. If K's free centers form a band a(x) ≤ y ≤ b(x), K keeps its relative height and never blocks the sheet. The test is a closed room, equal for all s with the same answer. At most about 2n hidden parts.

Missing: the band with loose, tilted ramps; play independent of n; interlocks so that cages move only with K at the start; a loose turning control machine of polynomial size.

**Failed:** pouring selected cups into one tube of equal balls hides which cup was full, but the balls need not return to their cups.

**Best next step:** prove the band property for one station in coordinates, with play δ.
