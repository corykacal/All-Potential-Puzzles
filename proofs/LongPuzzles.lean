import PlatesOnRods

/-!
WORK IN PROGRESS. Unfinished: only the definitions, the counts of parts and the
bound on the plates that a rod reads are proved here. The statements about the
number of moves are not proved yet. The next step is `written_iff` and the
comparison with the Chinese rings. `lab/long_puzzles.py` checks the whole list
of rules by exhaustive search for one to seven rings.

# Small boxes of plates and rods with long solutions

A box of `PlatesOnRods.lean` has plates with two places each and one hidden rod
for every rule. Here the plates are

* `n` rings, which the player sees. A ring is on or out.
* `n - 1` latches, hidden. Latch `j` belongs to ring `j + 1`.
* `n - 3` flags, hidden. Flag `j` up says that the rings `0` to `j + 1` are out.

The rings are the Chinese rings. Ring `0` is free. Every other ring moves only
while the ring below it is on and all rings below that one are out.

The rods enforce five kinds of rules, and a rod reads at most three plates.

1. A ring that is on has its latch on. Two plates, `n - 1` rods.
2. If the latch of a ring is on and the ring is out, then the ring below is on.
   Three plates, `n - 1` rods.
3. If the latch of a ring is on and the ring is out, then everything two or more
   below is out. Three plates, `n - 2` rods: the third plate is ring `0` or a flag.
4. A flag that is up has its top ring out. Two plates, `n - 3` rods.
5. A flag that is up has the flag below it up, or ring `0` out for the first
   flag. Two plates, `n - 3` rods.

A ring can therefore move only while its latch is on, and it must leave the
latch on while it is out. This is how a rule about a move becomes rules about
places.
-/

namespace LongPuzzles
open PlatesOnRods

/-- The hidden plates: a latch for every ring but the first, and the flags. -/
abbrev Helper (n : Nat) := Fin (n - 1) ⊕ Fin (n - 3)

/-- A plate together with one of its two places. -/
abbrev Choice (n : Nat) := (Fin n ⊕ Helper n) × Bool

/-- Ring `i` in place `b`. On is `true`. -/
def ring {n : Nat} (i : Nat) (h : i < n) (b : Bool) : Choice n := (.inl ⟨i, h⟩, b)

/-- The latch of ring `j + 1`. -/
def latch {n : Nat} (j : Nat) (h : j + 1 < n) (b : Bool) : Choice n :=
  (.inr (.inl ⟨j, by omega⟩), b)

/-- The flag which says that the rings `0` to `j + 1` are out. -/
def flag {n : Nat} (j : Nat) (h : j + 3 < n) (b : Bool) : Choice n :=
  (.inr (.inr ⟨j, by omega⟩), b)

/-- The one plate that says that the rings `0` to `j` are out. -/
def clear {n : Nat} : (j : Nat) → j + 2 < n → Choice n
  | 0, h => ring 0 (by omega) false
  | j + 1, h => flag j (by omega) true

/-- The list of rules, one rod for each. -/
def rules (n : Nat) : List (Rule (Fin n ⊕ Helper n)) :=
  ((fins (n - 1)).map fun j =>
    [ring (j.1 + 1) (by omega) false, latch j.1 (by omega) true]) ++
  (((fins (n - 1)).map fun j =>
    [latch j.1 (by omega) false, ring (j.1 + 1) (by omega) true, ring j.1 (by omega) true]) ++
  (((fins (n - 2)).map fun j =>
    [latch (j.1 + 1) (by omega) false, ring (j.1 + 2) (by omega) true, clear j.1 (by omega)]) ++
  (((fins (n - 3)).map fun j =>
    [flag j.1 (by omega) false, ring (j.1 + 1) (by omega) false]) ++
  ((fins (n - 3)).map fun j =>
    [flag j.1 (by omega) false, clear j.1 (by omega)]))))

/-- Every rod reads at most three plates. -/
theorem rules_small (n : Nat) : ∀ c, c ∈ rules n → c.length ≤ 3 := by
  intro c hc
  simp only [rules, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ <;>
    (subst e; simp)

/-- The number of rods: `5 n - 10` from three rings on. -/
theorem rules_length (n : Nat) :
    (rules n).length = (n - 1) + ((n - 1) + ((n - 2) + ((n - 3) + (n - 3)))) := by
  simp [rules, fins_length]

end LongPuzzles
