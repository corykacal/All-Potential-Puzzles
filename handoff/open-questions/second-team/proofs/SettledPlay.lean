-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A play with many parts moving at once is still a solution.

This file holds the logical last step of free_motion_box.md. A puzzle has pieces with two ends. A
real piece can also stand between its ends, and many pieces can move at the same time. Look at the
pieces at the times 0, 1, 2, ..., n. At each time a piece is `some false` if it is near its first
end, `some true` if it is near its second end, and `none` if it is in between.

The pieces obey short rules. A rule lists choices, and a choice names a piece and one of its ends.
We ask two things of the motion.

* `jump`. No piece gets from one end to the other without being in between at some listed time. Any
  continuous motion has this property when the times are close enough together.
* `held`. At every time every rule has a choice whose piece is near the end that is named. A piece
  in between helps no rule. In the box of plates and rods this is what the solids enforce.

The label of a piece is the end at which it was last. What is proved:

* `settled_play`. The labels form legal settings at all times, and they can be changed one after the
  other. So the motion is a play of the machine in the sense of CompactMachine.lean and
  PlatesOnRods.lean, and the number of its visible moves is exactly the number of changes of labels
  of visible pieces.
* `settled_route`. If the machine is the same puzzle as `R`, then the motion is a solution of `R`
  with exactly this number of moves.

What is not covered. The file does not speak about solids, angles or gaps. That free solids satisfy
`held` is shown on paper in free_motion_box.md. That every solution gives a motion is `rules_box` of
PlatesOnRods.lean. The definitions `OneMove`, `Route`, `Play`, `SamePuzzle`, `Rule`, `Holds`, `Meets`,
`join` and `Written` are copied from that file.
-/

namespace SettledPlay

variable {V H I : Type}

/-! ### Puzzles, machines and rules, as in PlatesOnRods.lean -/

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A solution of the puzzle with exactly `k` moves. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k y z} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- A play of the machine with exactly `k` visible moves. -/
inductive Play (L : (V → Bool) → (H → Bool) → Prop) (x : V → Bool) (h : H → Bool) :
    Nat → (V → Bool) → (H → Bool) → Prop
  | stay : L x h → Play L x h 0 x h
  | hidden {k y g g'} : Play L x h k y g → OneMove g g' → L y g' → Play L x h k y g'
  | visible {k y g z} : Play L x h k y g → OneMove y z → L z g → Play L x h (k + 1) z g

/-- The machine reads as the puzzle and has the same solutions of every length. -/
structure SamePuzzle (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  positions : ∀ x, R x ↔ ∃ h, L x h
  solutions : ∀ k x h y g, L x h → L y g → (Play L x h k y g ↔ Route R x k y)

theorem Play.trans {L : (V → Bool) → (H → Bool) → Prop} {x h k y g m z f}
    (p : Play L x h k y g) (q : Play L y g m z f) : Play L x h (k + m) z f := by
  induction q with
  | stay _ => exact p
  | hidden _ move ok ih => exact .hidden ih move ok
  | visible _ move ok ih => exact .visible ih move ok

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The machine given by a list of rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-! ### Motions with pieces in between -/

/-- A motion seen at the times `0, 1, 2, ...`. -/
abbrev Motion (I : Type) := Nat → I → Option Bool

/-- The end at which a piece was last. Before the motion starts this is given by `s`. -/
def label (m : Motion I) (s : I → Bool) : Nat → I → Bool
  | 0 => s
  | t + 1 => fun i => (m (t + 1) i).getD (label m s t i)

/-- What a real motion up to time `n` has to satisfy. -/
structure Settled (F : List (Rule I)) (m : Motion I) (s : I → Bool) (n : Nat) : Prop where
  /-- at the start the labels agree with the pieces that are near an end -/
  start : ∀ i b, m 0 i = some b → s i = b
  /-- no piece jumps from one end to the other -/
  jump : ∀ t, t < n → ∀ i b, m t i = some b → m (t + 1) i ≠ some (!b)
  /-- every rule is met by a piece that is near the named end -/
  held : ∀ t, t ≤ n → ∀ c, c ∈ F → ∃ l, l ∈ c ∧ m t l.1 = some l.2

/-- The number of visible pieces whose labels differ. -/
def changes (vs : List V) (x y : V → Bool) : Nat := (vs.filter fun v => x v != y v).length

/-- The number of changes of visible labels up to time `n`. -/
def count (vs : List V) (x : Nat → V → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count vs x n + changes vs (x n) (x (n + 1))

/-- A piece that is near an end has the label of this end. -/
theorem label_near {m : Motion I} {s : I → Bool} (start : ∀ i b, m 0 i = some b → s i = b)
    (t : Nat) {i : I} {b : Bool} (h : m t i = some b) : label m s t i = b := by
  cases t with
  | zero => exact start i b h
  | succ t => simp [label, h]

/-- All settings between the labels of two neighbouring times are legal. -/
theorem between {F : List (Rule I)} {m : Motion I} {s : I → Bool} {n : Nat} (ok : Settled F m s n)
    {t : Nat} (ht : t < n) {z : I → Bool}
    (mix : ∀ i, z i = label m s t i ∨ z i = label m s (t + 1) i) : Meets F z := by
  intro c hc
  obtain ⟨l, hl, near⟩ := ok.held t (Nat.le_of_lt ht) c hc
  refine ⟨l, hl, ?_⟩
  have old := label_near ok.start t near
  have no := ok.jump t ht l.1 l.2 near
  have new : label m s (t + 1) l.1 = l.2 := by
    show (m (t + 1) l.1).getD (label m s t l.1) = l.2
    cases e : m (t + 1) l.1 with
    | none => simpa using old
    | some b =>
      rw [e] at no
      cases b <;> cases h : l.2 <;> simp_all
  cases mix l.1 with
  | inl h => rw [h, old]
  | inr h => rw [h, new]

/-- The labels are legal at every time. -/
theorem legal_label {F : List (Rule I)} {m : Motion I} {s : I → Bool} {n : Nat}
    (ok : Settled F m s n) {t : Nat} (ht : t ≤ n) : Meets F (label m s t) := by
  intro c hc
  obtain ⟨l, hl, near⟩ := ok.held t ht c hc
  exact ⟨l, hl, label_near ok.start t near⟩

/-! ### Changing labels one after the other -/

/-- The pieces of the list `l` already have their new positions. -/
def part [DecidableEq I] (x y : I → Bool) (l : List I) : I → Bool :=
  fun i => if i ∈ l then y i else x i

theorem part_or [DecidableEq I] (x y : I → Bool) (l : List I) (i : I) :
    part x y l i = x i ∨ part x y l i = y i := by
  unfold part
  by_cases h : i ∈ l
  · exact .inr (if_pos h)
  · exact .inl (if_neg h)

theorem part_nil [DecidableEq I] (x y : I → Bool) : part x y [] = x := by
  funext i
  simp [part]

theorem part_all [DecidableEq I] {x y : I → Bool} {l : List I} (all : ∀ i, i ∈ l) :
    part x y l = y := by
  funext i
  exact if_pos (all i)

/-- One more piece of the list gets its new position. -/
theorem part_cons [DecidableEq I] (x y : I → Bool) {a : I} {l : List I} (new : a ∉ l) :
    (x a = y a ∧ part x y (a :: l) = part x y l) ∨
    (x a ≠ y a ∧ OneMove (part x y l) (part x y (a :: l))) := by
  by_cases h : x a = y a
  · refine .inl ⟨h, funext fun i => ?_⟩
    by_cases e : i = a
    · subst e
      simp [part, new, h]
    · simp [part, e]
  · refine .inr ⟨h, a, ?_, fun j ne => ?_⟩
    · simp only [part, List.mem_cons, true_or, if_true, if_neg new]
      exact fun c => h c.symm
    · simp [part, ne]

/-- All visible pieces change one after the other. -/
theorem change_visible [DecidableEq V] {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool}
    {h : H → Bool} (ok : ∀ z : V → Bool, (∀ v, z v = x v ∨ z v = y v) → L z h) :
    ∀ l : List V, l.Nodup → Play L x h (changes l x y) (part x y l) h
  | [], _ => by
    rw [part_nil]
    exact .stay (ok x fun _ => .inl rfl)
  | a :: l, nd => by
    have nd' := List.nodup_cons.mp nd
    have ih := change_visible ok l nd'.2
    cases part_cons x y nd'.1 with
    | inl e =>
      have same : changes (a :: l) x y = changes l x y := by simp [changes, List.filter, e.1]
      rw [same, e.2]
      exact ih
    | inr e =>
      have more : changes (a :: l) x y = changes l x y + 1 := by
        have ne : (x a != y a) = true := by simpa using e.1
        simp [changes, List.filter, ne]
      rw [more]
      exact .visible ih e.2 (ok _ (part_or x y _))

/-- All hidden pieces change one after the other, free of charge. -/
theorem change_hidden [DecidableEq H] {L : (V → Bool) → (H → Bool) → Prop} {x : V → Bool}
    {h g : H → Bool} (ok : ∀ f : H → Bool, (∀ e, f e = h e ∨ f e = g e) → L x f) :
    ∀ l : List H, l.Nodup → Play L x h 0 x (part h g l)
  | [], _ => by
    rw [part_nil]
    exact .stay (ok h fun _ => .inl rfl)
  | a :: l, nd => by
    have nd' := List.nodup_cons.mp nd
    have ih := change_hidden ok l nd'.2
    cases part_cons h g nd'.1 with
    | inl e => rw [e.2]; exact ih
    | inr e => exact .hidden ih e.2 (ok _ (part_or h g _))

/-! ### The main theorem -/

/-- The labels of the visible pieces. -/
def seen (z : V ⊕ H → Bool) : V → Bool := fun v => z (.inl v)

/-- The labels of the hidden pieces. -/
def unseen (z : V ⊕ H → Bool) : H → Bool := fun e => z (.inr e)

/-- **A motion with many pieces in between is a play.** Every rule is met at every time by a piece
near the named end, and no piece jumps. Then the motion is a play of the machine from the first
labels to the last ones. Its number of visible moves is the number of changes of visible labels. -/
theorem settled_play [DecidableEq V] [DecidableEq H] {F : List (Rule (V ⊕ H))}
    {m : Motion (V ⊕ H)} {s : V ⊕ H → Bool} {vs : List V} {hs : List H} (nv : vs.Nodup)
    (nh : hs.Nodup) (av : ∀ v, v ∈ vs) (ah : ∀ e, e ∈ hs) :
    ∀ n, Settled F m s n → Play (Written F) (seen s) (unseen s)
      (count vs (fun t => seen (label m s t)) n) (seen (label m s n)) (unseen (label m s n)) := by
  intro n
  induction n with
  | zero =>
    intro ok
    refine .stay ?_
    have h := legal_label ok (Nat.le_refl 0)
    intro c hc
    obtain ⟨l, hl, e⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    obtain ⟨i, b⟩ := l
    cases i <;> exact e
  | succ n ih =>
    intro ok
    have before : Settled F m s n :=
      ⟨ok.start, fun t ht => ok.jump t (Nat.lt_succ_of_lt ht),
        fun t ht => ok.held t (Nat.le_succ_of_le ht)⟩
    have mid := fun (x : V → Bool) (h : H → Bool)
        (hx : ∀ v, x v = seen (label m s n) v ∨ x v = seen (label m s (n + 1)) v)
        (hh : ∀ e, h e = unseen (label m s n) e ∨ h e = unseen (label m s (n + 1)) e) =>
      show Written F x h from between ok (Nat.lt_succ_self n) fun i => by
        cases i with
        | inl v => exact hx v
        | inr e => exact hh e
    have one := change_visible (L := Written F) (x := seen (label m s n))
      (y := seen (label m s (n + 1))) (h := unseen (label m s n))
      (fun z hz => mid z _ hz fun _ => .inl rfl) vs nv
    rw [part_all av] at one
    have two := change_hidden (L := Written F) (x := seen (label m s (n + 1)))
      (h := unseen (label m s n)) (g := unseen (label m s (n + 1)))
      (fun f hf => mid _ f (fun _ => .inr rfl) hf) hs nh
    rw [part_all ah] at two
    exact ((ih before).trans one).trans two

/-- **A motion with many pieces in between is a solution** with exactly as many moves as there are
changes of visible labels, when the machine is the same puzzle as `R`. -/
theorem settled_route [DecidableEq V] [DecidableEq H] {R : (V → Bool) → Prop}
    {F : List (Rule (V ⊕ H))} (same : SamePuzzle R (Written F)) {m : Motion (V ⊕ H)}
    {s : V ⊕ H → Bool} {vs : List V} {hs : List H} (nv : vs.Nodup) (nh : hs.Nodup)
    (av : ∀ v, v ∈ vs) (ah : ∀ e, e ∈ hs) {n : Nat} (ok : Settled F m s n) :
    Route R (seen s) (count vs (fun t => seen (label m s t)) n) (seen (label m s n)) := by
  have play := settled_play nv nh av ah n ok
  have a : Written F (seen s) (unseen s) := by
    have q := settled_play nv nh av ah 0
      ⟨ok.start, fun t ht => absurd ht (Nat.not_lt_zero t),
        fun t ht => ok.held t (Nat.le_trans ht (Nat.zero_le n))⟩
    cases q with
    | stay h => exact h
    | hidden _ _ h => exact h
  have b : Written F (seen (label m s n)) (unseen (label m s n)) := by
    have h := legal_label ok (Nat.le_refl n)
    intro c hc
    obtain ⟨l, hl, e⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    obtain ⟨i, b⟩ := l
    cases i <;> exact e
  exact (same.solutions _ _ _ _ _ a b).mp play

end SettledPlay
-- `#print axioms` gives [propext, Quot.sound] for `settled_play` and for `settled_route`.
