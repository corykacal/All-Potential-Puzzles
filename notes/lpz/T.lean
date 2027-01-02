-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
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

/-! ### What the rules say -/

theorem holds_two {I : Type} {a b : I × Bool} {s : I → Bool} :
    Holds [a, b] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 := by
  constructor
  · rintro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro (e | e)
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e⟩

theorem holds_three {I : Type} {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 ∨ s c.1 = c.2 := by
  constructor
  · rintro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rintro (e | e | e)
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e⟩
    · exact ⟨c, by simp, e⟩

/-- What the third plate of a rule of the third kind says. -/
def Told (X F : Nat → Bool) : Nat → Prop
  | 0 => X 0 = false
  | j + 1 => F j = true

/-- The rules in terms of numbers: `X` lists the rings, `A` the latches and `F` the flags. -/
structure Legal (n : Nat) (X A F : Nat → Bool) : Prop where
  hold : ∀ j, j + 1 < n → X (j + 1) = true → A j = true
  prev : ∀ j, j + 1 < n → A j = true → X (j + 1) = false → X j = true
  rest : ∀ j, j + 2 < n → A (j + 1) = true → X (j + 2) = false → Told X F j
  top : ∀ j, j + 3 < n → F j = true → X (j + 1) = false
  down : ∀ j, j + 3 < n → F j = true → Told X F j

/-- `X`, `A` and `F` list the places of the plates. -/
structure Names {n : Nat} (x : Fin n → Bool) (h : Helper n → Bool) (X A F : Nat → Bool) :
    Prop where
  ring : ∀ i, x i = X i.1
  latch : ∀ j, h (.inl j) = A j.1
  flag : ∀ j, h (.inr j) = F j.1

variable {n : Nat} {x y z : Fin n → Bool} {h g : Helper n → Bool} {X Y A B F G : Nat → Bool}

theorem join_ring (N : Names x h X A F) (i : Nat) (hi : i < n) (b : Bool) :
    join x h (ring i hi b).1 = X i := N.ring ⟨i, hi⟩

theorem join_latch (N : Names x h X A F) (j : Nat) (hj : j + 1 < n) (b : Bool) :
    join x h (latch j hj b).1 = A j := N.latch ⟨j, by omega⟩

theorem join_flag (N : Names x h X A F) (j : Nat) (hj : j + 3 < n) (b : Bool) :
    join x h (flag j hj b).1 = F j := N.flag ⟨j, by omega⟩

theorem join_clear (N : Names x h X A F) : ∀ (j : Nat) (hj : j + 2 < n),
    join x h (clear j hj).1 = (clear j hj).2 ↔ Told X F j
  | 0, _ => by rw [show clear 0 _ = ring 0 _ false from rfl, join_ring N]; exact Iff.rfl
  | j + 1, _ => by rw [show clear (j + 1) _ = flag j (by omega) true from rfl, join_flag N]; exact Iff.rfl

theorem or_imp {a b : Bool} {P : Prop} : (a = false ∨ b = true ∨ P) ↔ (a = true → b = false → P) := by
  cases a <;> cases b <;> simp

theorem or_imp_two {a : Bool} {P : Prop} : (a = false ∨ P) ↔ (a = true → P) := by
  cases a <;> simp

/-- The list of rules says exactly what `Legal` says. -/
theorem written_iff (N : Names x h X A F) : Written (rules n) x h ↔ Legal n X A F := by
  have mem : ∀ c, c ∈ rules n ↔
      (∃ j : Nat, ∃ hj : j + 1 < n, c = [ring (j + 1) hj false, latch j hj true]) ∨
      (∃ j : Nat, ∃ hj : j + 1 < n,
        c = [latch j hj false, ring (j + 1) hj true, ring j (by omega) true]) ∨
      (∃ j : Nat, ∃ hj : j + 2 < n,
        c = [latch (j + 1) hj false, ring (j + 2) hj true, clear j hj]) ∨
      (∃ j : Nat, ∃ hj : j + 3 < n, c = [flag j hj false, ring (j + 1) (by omega) false]) ∨
      (∃ j : Nat, ∃ hj : j + 3 < n, c = [flag j hj false, clear j (by omega)]) := by
    intro c
    simp only [rules, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩)
      · exact .inl ⟨j.1, by omega, e.symm⟩
      · exact .inr (.inl ⟨j.1, by omega, e.symm⟩)
      · exact .inr (.inr (.inl ⟨j.1, by omega, e.symm⟩))
      · exact .inr (.inr (.inr (.inl ⟨j.1, by omega, e.symm⟩)))
      · exact .inr (.inr (.inr (.inr ⟨j.1, by omega, e.symm⟩)))
    · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩)
      · exact .inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩
      · exact .inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)
      · exact .inr (.inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩))
      · exact .inr (.inr (.inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)))
      · exact .inr (.inr (.inr (.inr ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)))
  constructor
  · intro w
    constructor
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inl ⟨j, hj, rfl⟩)))
      rw [join_ring N, join_latch N] at this
      exact or_imp_two.mp this
    · intro j hj
      have := holds_three.mp (w _ ((mem _).mpr (.inr (.inl ⟨j, hj, rfl⟩))))
      rw [join_ring N, join_latch N, join_ring N] at this
      exact or_imp.mp this
    · intro j hj
      have := holds_three.mp (w _ ((mem _).mpr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))))
      rw [join_ring N, join_latch N, join_clear N] at this
      exact or_imp.mp this
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))))))
      rw [join_ring N, join_flag N] at this
      exact or_imp_two.mp this
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))))
      rw [join_flag N, join_clear N] at this
      exact or_imp_two.mp this
  · intro l c hc
    rcases (mem c).mp hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩
    · rw [holds_two, join_ring N, join_latch N]
      exact or_imp_two.mpr (l.hold j hj)
    · rw [holds_three, join_ring N, join_latch N, join_ring N]
      exact or_imp.mpr (l.prev j hj)
    · rw [holds_three, join_ring N, join_latch N, join_clear N]
      exact or_imp.mpr (l.rest j hj)
    · rw [holds_two, join_ring N, join_flag N]
      exact or_imp_two.mpr (l.top j hj)
    · rw [holds_two, join_flag N, join_clear N]
      exact or_imp_two.mpr (l.down j hj)

/-! ### The moves are those of the rings -/

/-- A flag that is up, or ring `0` out, means that all rings up to there are out. -/
theorem told_out (l : Legal n X A F) : ∀ j, j + 2 < n → Told X F j → ∀ i, i ≤ j → X i = false
  | 0, _, t, i, hi => by
    have : i = 0 := by omega
    subst this
    exact t
  | j + 1, hj, t, i, hi => by
    have up : F j = true := t
    by_cases e : i = j + 1
    · subst e
      exact l.top j (by omega) up
    · exact told_out l j (by omega) (l.down j (by omega) up) i (by omega)

/-- Ring `i` can move in the Chinese rings: the ring below is on and all others below are out. -/
def Free (X : Nat → Bool) (i : Nat) : Prop := ∀ j, j < i → X j = decide (j + 1 = i)

/-- If a ring moves while all hidden plates stand still, then the rings allow it. -/
theorem legal_free (l : Legal n X A F) (m : Legal n Y A F) {i : Nat} (hi : i < n)
    (new : Y i ≠ X i) (same : ∀ j, j ≠ i → Y j = X j) : Free X i := by
  cases i with
  | zero => intro j hj; omega
  | succ k =>
    have up : A k = true := by
      cases hx : X (k + 1) with
      | true => exact l.hold k hi hx
      | false =>
        refine m.hold k hi ?_
        cases hy : Y (k + 1) with
        | true => rfl
        | false => exact absurd (hy.trans hx.symm) new
    have key : ∀ {Z : Nat → Bool}, Legal n Z A F → Z (k + 1) = false → ∀ j, j < k + 1 →
        Z j = decide (j + 1 = k + 1) := by
      intro Z lz out j hj
      by_cases e : j = k
      · subst e
        simpa using lz.prev j hi up out
      · have : decide (j + 1 = k + 1) = false := by simp; omega
        rw [this]
        cases k with
        | zero => omega
        | succ m => exact told_out lz m hi (lz.rest m hi up out) j (by omega)
    intro j hj
    cases hx : X (k + 1) with
    | false => exact key l hx j hj
    | true =>
      have hy : Y (k + 1) = false := by
        cases hy : Y (k + 1) with
        | false => rfl
        | true => exact absurd (hy.trans hx.symm) new
      rw [← same j (by omega)]
      exact key m hy j hj

/-- The latches and flags with which ring `i` may move. -/
def openLatch (X : Nat → Bool) (i j : Nat) : Bool := decide (j + 1 = i) || X (j + 1)

def openFlag (i j : Nat) : Bool := decide (j + 3 ≤ i)

theorem open_legal {i : Nat} (free : Free X i) : Legal n X (openLatch X i) (openFlag i) := by
  have told : ∀ j, j + 3 ≤ i ∨ j + 2 = i → Told X (openFlag i) j := by
    intro j hj
    cases j with
    | zero => exact (free 0 (by omega)).trans (by simp; omega)
    | succ m => exact decide_eq_true (by omega)
  constructor
  · intro j _ on
    simp [openLatch, on]
  · intro j _ up out
    have e : j + 1 = i := by simpa [openLatch, out] using up
    exact (free j (by omega)).trans (by simp [e])
  · intro j _ up out
    have e : j + 2 = i := by simpa [openLatch, out] using up
    exact told j (.inr e)
  · intro j _ up
    have e : j + 3 ≤ i := of_decide_eq_true up
    exact (free (j + 1) (by omega)).trans (by simp; omega)
  · intro j _ up
    exact told j (.inl (of_decide_eq_true up))

theorem open_same {i : Nat} (same : ∀ j, j ≠ i → Y j = X j) : openLatch Y i = openLatch X i := by
  funext j
  by_cases e : j + 1 = i
  · simp [openLatch, e]
  · simp [openLatch, same _ e]

theorem free_same {i : Nat} (free : Free X i) (same : ∀ j, j ≠ i → Y j = X j) : Free Y i :=
  fun j hj => (same j (by omega)).trans (free j hj)

/-! ### Hidden moves join all hidden arrangements of one reading -/

/-- The places of the rings, latches and flags as functions of a number. -/
def ringOf (x : Fin n → Bool) (i : Nat) : Bool := if h : i < n then x ⟨i, h⟩ else false

def latchOf (h : Helper n → Bool) (j : Nat) : Bool :=
  if e : j < n - 1 then h (.inl ⟨j, e⟩) else false

def flagOf (h : Helper n → Bool) (j : Nat) : Bool :=
  if e : j < n - 3 then h (.inr ⟨j, e⟩) else false

theorem names (x : Fin n → Bool) (h : Helper n → Bool) :
    Names x h (ringOf x) (latchOf h) (flagOf h) :=
  ⟨fun i => by simp [ringOf, i.2], fun j => by simp [latchOf, j.2], fun j => by simp [flagOf, j.2]⟩

/-- Latches and flags placed by two functions. -/
def hide (A F : Nat → Bool) : Helper n → Bool
  | .inl j => A j.1
  | .inr j => F j.1

theorem names_hide (x : Fin n → Bool) (A F : Nat → Bool) :
    Names x (hide A F) (ringOf x) A F :=
  ⟨fun i => by simp [ringOf, i.2], fun _ => rfl, fun _ => rfl⟩

theorem hide_names (N : Names x h X A F) : h = hide A F := by
  funext e
  cases e with
  | inl j => exact N.latch j
  | inr j => exact N.flag j

/-- `Legal` looks only at the plates that exist. -/
theorem Legal.congr (l : Legal n X A F) (a : ∀ j, j + 1 < n → B j = A j)
    (f : ∀ j, j + 3 < n → G j = F j) : Legal n X B G := by
  have told : ∀ j, j + 2 < n → Told X F j → Told X G j := by
    intro j hj t
    cases j with
    | zero => exact t
    | succ m => exact (f m (by omega)).trans t
  constructor
  · intro j hj on; rw [a j hj]; exact l.hold j hj on
  · intro j hj up; rw [a j hj] at up; exact l.prev j hj up
  · intro j hj up out; rw [a _ (by omega)] at up; exact told j hj (l.rest j hj up out)
  · intro j hj up; rw [f j hj] at up; exact l.top j hj up
  · intro j hj up; rw [f j hj] at up; exact told j (by omega) (l.down j hj up)

/-- Two hidden arrangements are joined if all mixtures of them are legal. -/
theorem mix (ok : ∀ C H : Nat → Bool, (∀ j, j + 1 < n → C j = A j ∨ C j = B j) →
      (∀ j, j + 3 < n → H j = F j ∨ H j = G j) → Legal n (ringOf x) C H) :
    Play (Written (rules n)) x (hide A F) 0 x (hide B G) := by
  refine turn_hidden Listed.all _ (fun e he => absurd (Listed.complete e) he) ?_
  intro f hf
  refine (written_iff (names x f)).mpr (ok _ _ ?_ ?_)
  · intro j hj
    rw [show latchOf f j = f (.inl ⟨j, by omega⟩) by simp [latchOf, show j < n - 1 by omega]]
    exact hf (.inl ⟨j, by omega⟩)
  · intro j hj
    rw [show flagOf f j = f (.inr ⟨j, by omega⟩) by simp [flagOf, show j < n - 3 by omega]]
    exact hf (.inr ⟨j, by omega⟩)

/-- The latches at rest: a latch is on exactly when its ring is on. -/
def atRest (X : Nat → Bool) (j : Nat) : Bool := X (j + 1)

/-- The flags from number `m` on are down. -/
def below (F : Nat → Bool) (m j : Nat) : Bool := F j && decide (j < m)

theorem latch_mixed (l : Legal n X A F)
    (a : ∀ j, j + 1 < n → B j = A j ∨ B j = atRest X j) : Legal n X B F := by
  have old : ∀ j, j + 1 < n → B j = true → X (j + 1) = false → A j = true := by
    intro j hj up out
    rcases a j hj with e | e
    · exact e.symm.trans up
    · rw [e] at up
      exact absurd (up.symm.trans out) (by simp)
  constructor
  · intro j hj on
    rcases a j hj with e | e
    · exact e.trans (l.hold j hj on)
    · exact e.trans on
  · intro j hj up out
    exact l.prev j hj (old j hj up out) out
  · intro j hj up out
    exact l.rest j hj (old (j + 1) hj up out) out
  · exact l.top
  · exact l.down

theorem flag_mixed (l : Legal n X (atRest X) F) (m : Nat)
    (f : ∀ j, j + 3 < n → G j = below F (m + 1) j ∨ G j = below F m j) :
    Legal n X (atRest X) G := by
  have up : ∀ j, j + 3 < n → G j = true → F j = true ∧ j < m + 1 := by
    intro j hj e
    rcases f j hj with e' | e' <;>
      (rw [e] at e'; simp [below] at e'; exact ⟨e'.1, by omega⟩)
  constructor
  · intro j _ on; exact on
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j hj e; exact l.top j hj (up j hj e).1
  · intro j hj e
    have t := l.down j hj (up j hj e).1
    cases j with
    | zero => exact t
    | succ k =>
      have t : F k = true := t
      have := (up _ hj e).2
      show G k = true
      rcases f k (by omega) with e' | e' <;>
        (rw [e']; simp [below, t]; omega)

/-- From the latches at rest all flags can be let down, and be put up again. -/
theorem flags_down (l : Legal n (ringOf x) (atRest (ringOf x)) F) : ∀ m,
    Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F m)) 0 x
        (hide (atRest (ringOf x)) (below F 0)) ∧
      Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F 0)) 0 x
        (hide (atRest (ringOf x)) (below F m))
  | 0 => by
    have : Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F 0)) 0 x
        (hide (atRest (ringOf x)) (below F 0)) := by
      refine mix fun C H c h => ?_
      refine (flag_mixed l 0 ?_).congr (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)
      intro j hj
      exact .inr ((h j hj).elim id id)
    exact ⟨this, this⟩
  | m + 1 => by
    obtain ⟨down, up⟩ := flags_down l m
    constructor
    · refine Play.trans (m := 0) (mix fun C H c h => ?_) down
      exact (flag_mixed l m h).congr (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)
    · refine Play.trans (m := 0) up (mix fun C H c h => ?_)
      exact (flag_mixed l m fun j hj => (h j hj).symm).congr
        (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)

/-- All hidden arrangements of one reading are joined by hidden moves. -/
theorem hidden_joined (a : Written (rules n) x h) (b : Written (rules n) x g) :
    Play (Written (rules n)) x h 0 x g := by
  have key : ∀ {h : Helper n → Bool}, Written (rules n) x h →
      Play (Written (rules n)) x h 0 x (hide (atRest (ringOf x)) fun _ => false) ∧
      Play (Written (rules n)) x (hide (atRest (ringOf x)) fun _ => false) 0 x h := by
    intro h w
    have N := names x h
    have l := (written_iff N).mp w
    have r : Legal n (ringOf x) (atRest (ringOf x)) (flagOf h) := latch_mixed l fun _ _ => .inr rfl
    have zero : below (flagOf h) 0 = fun _ => false := by funext j; simp [below]
    have full : hide (atRest (ringOf x)) (below (flagOf h) n) =
        (hide (atRest (ringOf x)) (flagOf h) : Helper n → Bool) := by
      funext e
      cases e with
      | inl j => rfl
      | inr j => simp [hide, below]; intro _; have := j.2; omega
    obtain ⟨down, up⟩ := flags_down r n
    rw [zero, full] at down up
    have one : Play (Written (rules n)) x (hide (latchOf h) (flagOf h)) 0 x
        (hide (atRest (ringOf x)) (flagOf h)) := by
      refine mix fun C H c f => ?_
      exact (latch_mixed l c).congr (fun _ _ => rfl) (fun j hj => (f j hj).elim id id)
    have two : Play (Written (rules n)) x (hide (atRest (ringOf x)) (flagOf h)) 0 x
        (hide (latchOf h) (flagOf h)) := by
      refine mix fun C H c f => ?_
      exact (latch_mixed l fun j hj => (c j hj).symm).congr (fun _ _ => rfl)
        (fun j hj => (f j hj).elim id id)
    rw [← hide_names N] at one two
    exact ⟨one.trans down, up.trans two⟩
  exact (key a).1.trans (key b).2

/-! ### Plays are routes of the rings -/

/-- The Chinese rings with `n` rings. Ring `0` is free. Every other ring moves only while the ring
below it is on and all others below are out. -/
def rings (n : Nat) : Puzzle (Fin n → Bool) where
  move x y := ∃ i, y i ≠ x i ∧ (∀ j, j ≠ i → y j = x j) ∧
    ∀ j, j < i → x j = decide (j.1 + 1 = i.1)
  changes := by
    rintro x ⟨i, new, -⟩
    exact new rfl

theorem ringOf_at (x : Fin n → Bool) (i : Fin n) : ringOf x i.1 = x i := by
  simp [ringOf, i.2]

theorem ringOf_same {i : Fin n} (same : ∀ j, j ≠ i → y j = x j) :
    ∀ j, j ≠ i.1 → ringOf y j = ringOf x j := by
  intro j ne
  by_cases h : j < n
  · simp only [ringOf, h, dite_true]
    exact same ⟨j, h⟩ fun e => ne (congrArg Fin.val e)
  · simp [ringOf, h]

theorem free_iff {i : Fin n} :
    Free (ringOf x) i.1 ↔ ∀ j, j < i → x j = decide (j.1 + 1 = i.1) := by
  constructor
  · intro f j hj
    rw [← ringOf_at x j]
    exact f j.1 hj
  · intro f j hj
    have h : j < n := by omega
    rw [show j = (⟨j, h⟩ : Fin n).1 from rfl, ringOf_at]
    exact f ⟨j, h⟩ hj

/-- Every play of the box shows a route of the rings with as many moves. -/
theorem play_route {k : Nat} (p : Play (Written (rules n)) x h k y g) : (rings n).Route x k y := by
  induction p with
  | stay _ => exact .stay
  | hidden _ _ _ ih => exact ih
  | @visible k y g z p m ok ih =>
    obtain ⟨i, new, same⟩ := m
    refine .move ih ⟨i, new, same, free_iff.mp ?_⟩
    refine legal_free ((written_iff (names y g)).mp p.finish) ((written_iff (names z g)).mp ok) i.2
      ?_ (ringOf_same same)
    rw [ringOf_at, ringOf_at]
    exact new

/-- Every route of the rings is shown by a play between any two hidden arrangements. -/
theorem route_play {k : Nat} (r : (rings n).Route x k y) (a : Written (rules n) x h) :
    ∀ {g : Helper n → Bool}, Written (rules n) y g → Play (Written (rules n)) x h k y g := by
  induction r with
  | stay => exact fun b => hidden_joined a b
  | @move k y z _ m ih =>
    intro g b
    obtain ⟨i, new, same, free⟩ := m
    have free := free_iff.mpr free
    have same' := ringOf_same same
    have before : Written (rules n) y (hide (openLatch (ringOf y) i.1) (openFlag i.1)) :=
      (written_iff (names_hide y _ _)).mpr (open_legal free)
    have after : Written (rules n) z (hide (openLatch (ringOf y) i.1) (openFlag i.1)) := by
      refine (written_iff (names_hide z _ _)).mpr ?_
      rw [← open_same same']
      exact open_legal (free_same free same')
    exact (Play.visible (ih before) ⟨i, new, same⟩ after).trans (hidden_joined after b)

/-- Every reading of the rings occurs. -/
theorem reading_legal (x : Fin n → Bool) : ∃ h, Written (rules n) x h := by
  refine ⟨hide (atRest (ringOf x)) fun _ => false, (written_iff (names_hide x _ _)).mpr ?_⟩
  constructor
  · intro j _ on; exact on
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up; exact absurd up (by simp)
  · intro j _ up; exact absurd up (by simp)

end LongPuzzles
