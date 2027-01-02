-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
namespace SpringHands
open Motion

variable {P : Type}

/-! ### Counting -/

/-- Set one of the plates and leave the others alone. -/
def put {n : Nat} (f : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else f j

/-- How many are on. -/
def count : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f 0 = true then 1 else 0) + count n fun i => f i.succ

/-- The first `k` are on. -/
def upto (n k : Nat) : Fin n → Bool := fun i => decide (i.val < k)

/-- None is on. -/
def none_on (n : Nat) : Fin n → Bool := fun _ => false

section count

variable {n : Nat} {f g : Fin n → Bool} {i : Fin n}

theorem put_same (f : Fin n → Bool) (i : Fin n) (b : Bool) : put f i b i = b := if_pos rfl

theorem put_other (f : Fin n → Bool) {i j : Fin n} (b : Bool) (h : j ≠ i) : put f i b j = f j :=
  if_neg h

theorem put_put (f : Fin n → Bool) (i : Fin n) (b c : Bool) : put (put f i b) i c = put f i c := by
  funext j
  unfold put
  split <;> rfl

theorem put_self (f : Fin n → Bool) (i : Fin n) : put f i (f i) = f := by
  funext j
  unfold put
  split
  · next e => rw [e]
  · rfl

theorem put_back {b : Bool} (h : f i = b) (c : Bool) : put (put f i c) i b = f := by
  rw [put_put, ← h, put_self]

theorem count_le : ∀ (n : Nat) (f : Fin n → Bool), count n f ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, f => by
    have := count_le n fun i => f i.succ
    unfold count
    split <;> omega

theorem count_mono : ∀ (n : Nat) {f g : Fin n → Bool}, (∀ i, f i = true → g i = true) →
    count n f ≤ count n g
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, f, g, h => by
    have := count_mono (f := fun i => f i.succ) (g := fun i => g i.succ) fun i => h i.succ
    unfold count
    by_cases hf : f 0 = true
    · rw [if_pos hf, if_pos (h 0 hf)]; omega
    · rw [if_neg hf]; omega

theorem count_on : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), f i = false →
    count n (put f i true) = count n f + 1
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, h => by
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      have e : (fun k : Fin n => put f 0 true k.succ) = fun k => f k.succ :=
        funext fun k => put_other f true (Fin.succ_ne_zero k)
      unfold count
      rw [e, put_same, h]
      simp; omega
    · intro h
      have e : (fun k : Fin n => put f j.succ true k.succ) = put (fun k => f k.succ) j true := by
        funext k
        by_cases c : k = j
        · rw [c, put_same, put_same]
        · rw [put_other _ _ c, put_other _ _ fun e => c (Fin.succ_inj.1 e)]
      have := count_on n (fun k => f k.succ) j h
      unfold count
      rw [e, this, put_other f true (Fin.succ_ne_zero j).symm]
      omega

theorem count_off (h : f i = true) : count n f = count n (put f i false) + 1 := by
  have := count_on n (put f i false) i (put_same _ _ _)
  rwa [put_back h] at this

theorem count_none : ∀ n, count n (none_on n) = 0
  | 0 => rfl
  | n + 1 => by
    have := count_none n
    unfold count
    simp only [none_on] at this ⊢
    simpa using this

theorem count_zero (h : count n f = 0) (i : Fin n) : f i = false := by
  cases e : f i with
  | false => rfl
  | true => have := count_off e; omega

theorem eq_none (h : count n f = 0) : f = none_on n := funext fun i => count_zero h i

/-- One hand holds one thing. -/
theorem count_one (h : count n f ≤ 1) {i j : Fin n} (hi : f i = true) (hj : f j = true) :
    i = j := by
  apply Classical.byContradiction
  intro ne
  have a := count_off hi
  have b := count_off (f := put f i false) (i := j)
    (by rw [put_other _ _ fun e => ne e.symm]; exact hj)
  omega

theorem upto_zero (n : Nat) : upto n 0 = none_on n :=
  funext fun _ => decide_eq_false (Nat.not_lt_zero _)

theorem upto_on {k : Nat} {i : Fin n} : upto n k i = true ↔ i.val < k := decide_eq_true_iff _

theorem upto_succ {k : Nat} (h : k < n) : upto n (k + 1) = put (upto n k) ⟨k, h⟩ true := by
  funext j
  by_cases c : j = ⟨k, h⟩
  · rw [c, put_same]
    exact upto_on.2 (Nat.lt_succ_self k)
  · rw [put_other _ _ c]
    have : j.val ≠ k := fun e => c (Fin.ext e)
    unfold upto
    rw [decide_eq_decide]
    omega

theorem count_upto : ∀ {k : Nat}, k ≤ n → count n (upto n k) = k
  | 0, _ => by rw [upto_zero, count_none]
  | k + 1, h => by
    rw [upto_succ h, count_on, count_upto (Nat.le_of_succ_le h)]
    exact decide_eq_false (Nat.lt_irrefl k)

end count

/-! ### Boxes with sprung plates -/

/-- A box of solid parts with some sprung plates. `Base` are the arrangements of all parts without
a spring, and `slide` is one slide of one of these parts. A sprung plate has two places. Its spring
pulls it out, and the hand can push it in. `fits` says which arrangements the solids allow. -/
structure Kit (P : Type) where
  Base : Type
  slide : Base → Base → Prop
  springs : Nat
  fits : Base → (Fin springs → Bool) → Prop
  look : Base → (Fin springs → Bool) → P

namespace Kit

/-- Every slide can be taken back. So the box has no latch besides its springs. -/
def Solid (K : Kit P) : Prop := ∀ c d, K.slide c d → K.slide d c

/-- What is the case while a player with `h` hands plays. The places of the parts, and the sprung
plates on which a hand is laid. One hand is laid on one plate. -/
structure State (K : Kit P) (h : Nat) where
  base : K.Base
  pushed : Fin K.springs → Bool
  held : Fin K.springs → Bool
  ok : K.fits base pushed
  few : count K.springs held ≤ h

/-- The sprung plate `i` is in, and no solid part keeps it from jumping out. -/
def Free (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) (i : Fin K.springs) : Prop :=
  f i = true ∧ K.fits c (put f i false)

/-- Nothing jumps. Every sprung plate that could jump out is held. -/
def Calm (K : Kit P) {h : Nat} (a : K.State h) : Prop :=
  ∀ i, a.held i = false → ¬ K.Free a.base a.pushed i

/-- The steps. A spring is faster than a hand. So the player acts only when nothing jumps. -/
inductive Step (K : Kit P) (h : Nat) (a b : K.State h) : Prop
  /-- A sprung plate that nobody holds jumps out. -/
  | jump (i : Fin K.springs) : a.held i = false → a.pushed i = true →
      b.pushed = put a.pushed i false → b.base = a.base → b.held = a.held → Step K h a b
  /-- A free hand is laid on a sprung plate. -/
  | grip (i : Fin K.springs) : K.Calm a → a.held i = false → b.held = put a.held i true →
      b.base = a.base → b.pushed = a.pushed → Step K h a b
  /-- Some hands let go. -/
  | release : K.Calm a → (∀ i, b.held i = true → a.held i = true) →
      b.base = a.base → b.pushed = a.pushed → Step K h a b
  /-- The hand that is laid on a sprung plate pushes it in, or lets it come out. -/
  | push (i : Fin K.springs) : K.Calm a → a.held i = true →
      b.pushed = put a.pushed i (!a.pushed i) → b.base = a.base → b.held = a.held → Step K h a b
  /-- A free hand slides one of the other parts. -/
  | slide : K.Calm a → count K.springs a.held + 1 ≤ h → K.slide a.base b.base →
      b.pushed = a.pushed → b.held = a.held → Step K h a b

/-- The box in the hands of a player with `h` hands. -/
def mech (K : Kit P) (h : Nat) : Mech P :=
  ⟨K.State h, K.Step h, fun a => K.look a.base a.pushed⟩

end Kit

/-! ### How to see that a mechanism is a puzzle -/

/-- A play with one change has one step in which the look changes. -/
theorem turn_step {M : Mech P} {a b : M.State} {k : Nat} (p : M.Play a k b) :
    (k = 0 → M.look b = M.look a) ∧
    (k = 1 → ∃ c d, M.step c d ∧ M.look c = M.look a ∧ M.look d = M.look b ∧
      M.look d ≠ M.look c) := by
  induction p with
  | stay => exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | still _ _ e ih =>
    refine ⟨fun z => e.trans (ih.1 z), fun z => ?_⟩
    obtain ⟨c, d, s, x, y, ne⟩ := ih.2 z
    exact ⟨c, d, s, x, y.trans e.symm, ne⟩
  | @turn k b c _ h e ih =>
    refine ⟨fun z => absurd z (Nat.succ_ne_zero _), fun z => ?_⟩
    exact ⟨b, c, h, ih.1 (Nat.succ.inj z), rfl, e⟩

/-- It is enough that every visible step is a move, and that every move can be made from every
state. -/
theorem is_of {M : Mech P} {Z : Puzzle P} (shows : ∀ p, ∃ s, M.look s = p)
    (one : ∀ a b, M.step a b → M.look b ≠ M.look a → Z.move (M.look a) (M.look b))
    (go : ∀ a q, Z.move (M.look a) q → ∃ b, M.Play a 1 b ∧ M.look b = q) : M.Is Z := by
  refine ⟨shows, fun s k q => ⟨?_, ?_⟩⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | turn _ h e ih => exact .move ih (one _ _ h e)
  · intro r
    induction r with
    | stay => exact ⟨s, .stay, rfl⟩
    | move _ m ih =>
      obtain ⟨t, p, rfl⟩ := ih
      obtain ⟨b, p', e⟩ := go t _ m
      exact ⟨b, p.trans p', e⟩

/-- A puzzle move is a visible step of every mechanism that is the puzzle. -/
theorem move_step {M : Mech P} {Z : Puzzle P} (is : M.Is Z) {a : M.State} {q : P}
    (m : Z.move (M.look a) q) : ∃ b k c d, M.Play a k b ∧ k = 1 ∧ M.look b = q ∧ M.step c d ∧
      M.look c = M.look a ∧ M.look d = q ∧ M.look d ≠ M.look c := by
  obtain ⟨b, p, e⟩ := (is.same a 1 q).2 (.move .stay m)
  obtain ⟨c, d, s, x, y, ne⟩ := (turn_step p).2 rfl
  exact ⟨b, 1, c, d, p, rfl, e, s, x, y.trans e, ne⟩

/-- And every visible step is a move of the puzzle. -/
theorem step_move {M : Mech P} {Z : Puzzle P} (is : M.Is Z) {a b : M.State} (s : M.step a b)
    (ne : M.look b ≠ M.look a) : Z.move (M.look a) (M.look b) := by
  have r := (is.same a 1 (M.look b)).1 ⟨b, .turn .stay s ne, rfl⟩
  cases r with
  | move r m =>
    cases r
    exact m

/-! ### More hands can do more -/

namespace Kit

variable {K : Kit P} {h h' : Nat}

/-- The same state with other hands. -/
def State.lift (a : K.State h) (le : count K.springs a.held ≤ h') : K.State h' :=
  ⟨a.base, a.pushed, a.held, a.ok, le⟩

theorem step_lift {a b : K.State h} (s : K.Step h a b) (ha : count K.springs a.held ≤ h')
    (hb : count K.springs b.held ≤ h')
    (more : count K.springs a.held + 1 ≤ h → count K.springs a.held + 1 ≤ h') :
    K.Step h' (a.lift ha) (b.lift hb) := by
  cases s with
  | jump i x y z u v => exact .jump i x y z u v
  | grip i x y z u v => exact .grip i x y z u v
  | release x y z u => exact .release x y z u
  | push i x y z u v => exact .push i x y z u v
  | slide x y z u v => exact .slide x (more y) z u v

/-- A player with `h'` hands can do all that a player with `h` hands does. -/
def Serves (K : Kit P) (h h' : Nat) : Prop := ∀ m, m ≤ K.springs → m ≤ h → m ≤ h'

theorem moves_serve (le : K.Serves h h') (le' : ∀ m, m ≤ K.springs → m + 1 ≤ h → m + 1 ≤ h')
    {Y Z : Puzzle P} (hY : (K.mech h).Is Y)
    (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q := by
  obtain ⟨a, rfl⟩ := hY.shows p
  obtain ⟨_, _, c, d, _, _, _, s, x, y, ne⟩ := move_step hY m
  have few : ∀ a : K.State h, count K.springs a.held ≤ h' := fun a => le _ (count_le _ _) a.few
  have r := step_move hZ (step_lift s (few c) (few d) (le' _ (count_le _ _))) ne
  have x : K.look c.base c.pushed = (K.mech h).look a := x
  have y : K.look d.base d.pushed = q := y
  have r : Z.move (K.look c.base c.pushed) (K.look d.base d.pushed) := r
  rwa [x, y] at r

end Kit

/-- **More hands can do more.** What a player can do with a box stays possible with more hands. -/
theorem more_hands {K : Kit P} {h h' : Nat} (le : h ≤ h') {Y Z : Puzzle P}
    (hY : (K.mech h).Is Y) (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q :=
  Kit.moves_serve (fun _ _ x => Nat.le_trans x le) (fun _ _ x => Nat.le_trans x le) hY hZ m

/-- **Spare hands do nothing.** One hand for every sprung plate and one more hand are enough. -/
theorem spare_hands {K : Kit P} {h h' : Nat} (le : K.springs + 1 ≤ h') {Y Z : Puzzle P}
    (hY : (K.mech h).Is Y) (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q :=
  Kit.moves_serve (fun _ x _ => by omega) (fun _ x _ => by omega) hY hZ m

/-- **Enough hands can take everything back.** A player who can hold all sprung plates and still has
a free hand can take back every move. -/
theorem enough_hands {K : Kit P} (solid : K.Solid) {h : Nat} (le : K.springs + 1 ≤ h)
    {Z : Puzzle P} (is : (K.mech h).Is Z) {p q : P} (m : Z.move p q) : Z.move q p := by
  obtain ⟨a, rfl⟩ := is.shows p
  obtain ⟨_, _, c, d, _, _, _, s, x, y, ne⟩ := move_step is m
  let all : Fin K.springs → Bool := fun _ => true
  have few : count K.springs all ≤ h := by have := count_le _ all; omega
  let full : K.State h → K.State h := fun a => ⟨a.base, a.pushed, all, a.ok, few⟩
  have calm : ∀ a, K.Calm (full a) := fun a i hi => absurd hi (by simp [full, all])
  have back : (K.mech h).step (full d) (full c) := by
    have flip : ∀ i b, c.pushed i = b → d.pushed = put c.pushed i (!b) → d.base = c.base →
        K.Step h (full d) (full c) := by
      intro i b e h1 h2
      refine .push i (calm d) rfl ?_ h2.symm rfl
      show c.pushed = put d.pushed i (!d.pushed i)
      rw [h1, put_same, put_put, Bool.not_not, ← e, put_self]
    cases s with
    | jump i _ h1 h2 h3 _ => exact flip i true h1 h2 h3
    | grip i _ _ _ h2 h3 =>
      refine absurd ?_ ne
      show K.look d.base d.pushed = K.look c.base c.pushed
      rw [h2, h3]
    | release _ _ h2 h3 =>
      refine absurd ?_ ne
      show K.look d.base d.pushed = K.look c.base c.pushed
      rw [h2, h3]
    | push i _ _ h1 h2 _ => exact flip i _ rfl h1 h2
    | slide _ _ h1 h2 _ =>
      refine .slide (calm d) ?_ (solid _ _ h1) h2.symm rfl
      have := count_le _ all
      show count K.springs all + 1 ≤ h
      omega
  have r := step_move is back fun e => ne e.symm
  have x : K.look c.base c.pushed = (K.mech h).look a := x
  have y : K.look d.base d.pushed = q := y
  have r : Z.move (K.look d.base d.pushed) (K.look c.base c.pushed) := r
  rwa [x, y] at r

