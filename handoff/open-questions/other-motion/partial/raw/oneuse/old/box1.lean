-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LatchBase
import SingleUse
namespace SingleUseBox
open PlatesOnRods OneLatch SingleUse
open Motion (Mech)

variable {P : Type} {n k : Nat}

/-! ### A box with parts that work once -/

section anybox

variable {V : Type}

/-- The shown parts `once i` go in and never come out again. -/
def Once (once : Fin k → V) (x y : V → Bool) : Prop := ∀ i, x (once i) = true → y (once i) = true

/-- Playing with a box in which the shown parts `once i` work once. One solid part after the other
slides by one cube. -/
def boxMech (B : Box V) (once : Fin k → V) (read : (V → Bool) → P) : Mech P where
  State := { a : B.Part → Place // B.Fits a }
  step a b := (∃ p, Slide p a.1 b.1) ∧ Once once (B.look a.1) (B.look b.1)
  look a := read (B.look a.1)

theorem tick_le : ∀ b : Bool, b.toNat ≤ 1 := by decide

theorem tick_mono : ∀ {a b : Bool}, (a = true → b = true) → a.toNat ≤ b.toNat := by decide

theorem tick_inj : ∀ {a b : Bool}, a.toNat = b.toNat → a = b := by decide

/-- In the language of `SingleUse.lean` these are `k` parts with one use each. Every other slide can
be taken back, because a solid part that has slid can slide back. -/
def boxKit (B : Box V) (once : Fin k → V) (read : (V → Bool) → P) :
    Kit (boxMech B once read) fun _ : Fin k => 1 where
  worn a i := (B.look a.1 (once i)).toNat
  limit a i := tick_le _
  keeps h i := tick_mono (h.2 i)
  back {a b} h e := by
    obtain ⟨⟨p, s⟩, _⟩ := h
    exact ⟨⟨p, slide_symm s⟩, fun i hi => (tick_inj (e i)).trans hi⟩

end anybox

/-! ### The pieces -/

/-- The plates that are shown. There are `k` single-use plates. There are `k + 1` rows. Each row has
one plate for every position and one more plate that says that the row is idle. -/
inductive Piece (n k : Nat)
  | part (i : Fin k)
  | idle (l : Fin (k + 1))
  | cell (l : Fin (k + 1)) (u : Fin (n + 3))

/-- Exactly the first `l` single-use plates are in. -/
def At (s : Piece n k → Bool) (l : Fin (k + 1)) : Prop :=
  ∀ i, s (.part i) = true ↔ i.val < l.val

/-- The same position, or a move that can be reversed. -/
def Tied (Z : Motion.Puzzle P) (p q : P) : Prop := p = q ∨ (Z.move p q ∧ Z.move q p)

/-- A move that can't be reversed. -/
def Falls (Z : Motion.Puzzle P) (p q : P) : Prop := Z.move p q ∧ ¬ Z.move q p

/-- What the rods allow. The single-use plates go in one after the other. Two plates of one row are
on together only if their positions are tied. Neighbouring rows allow the one-way moves. In row `l`
only positions are used from which the rest of the single-use plates is enough. An idle row is not
the row that counts. -/
structure Good (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) (s : Piece n k → Bool) : Prop where
  level : ∃ l, At s l
  tied : ∀ l u v, s (.cell l u) = true → s (.cell l v) = true →
    Tied Z (name u) (name v) ∧ Room Z (name u) (k - l.val)
  next : ∀ (i : Fin k) u v, s (.cell i.castSucc u) = true → s (.cell i.succ v) = true →
    Falls Z (name u) (name v)
  idle : ∀ l, s (.idle l) = true → ¬ At s l
  some : ∀ l, s (.idle l) = true ∨ ∃ u, s (.cell l u) = true

theorem At.one {s : Piece n k → Bool} {l m : Fin (k + 1)} (h : At s l) (h' : At s m) : l = m := by
  refine Fin.ext (Classical.byContradiction fun ne => ?_)
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := (h ⟨l.val, by omega⟩).1 ((h' ⟨l.val, by omega⟩).2 lt)
    exact absurd this (Nat.lt_irrefl _)
  · have := (h' ⟨m.val, by omega⟩).1 ((h ⟨m.val, by omega⟩).2 lt)
    exact absurd this (Nat.lt_irrefl _)

open Classical in
/-- The row that counts. -/
noncomputable def row (s : Piece n k → Bool) : Fin (k + 1) :=
  if h : ∃ l, At s l then choose h else 0

theorem At.row {s : Piece n k → Bool} {l : Fin (k + 1)} (h : At s l) : row s = l := by
  have e : ∃ l, At s l := ⟨l, h⟩
  unfold SingleUseBox.row
  rw [dif_pos e]
  exact (Classical.choose_spec e).one h

/-- The position that the plates show. It is the first plate that is on in the row that counts. -/
noncomputable def shows (name : Fin (n + 3) → P) (s : Piece n k → Bool) : P :=
  name (first fun u => s (.cell (row s) u))

section play

variable {Z : Motion.Puzzle P} {name : Fin (n + 3) → P} {s t : Piece n k → Bool}

theorem Good.on (h : Good Z name s) {l : Fin (k + 1)} (a : At s l) :
    s (.cell l (first fun u => s (.cell l u))) = true :=
  first_on ((h.some l).resolve_left fun i => h.idle l i a)

/-- The number of single-use plates that are in. -/
noncomputable def inside (s : Piece n k → Bool) : Nat := (row s).val

/-- What a single move does. Either all single-use plates stay, and then the position stays or moves
along a move that can be reversed. Or one of them goes in, and this is a one-way move. -/
theorem good_step (hs : Good Z name s) (ht : Good Z name t) (move : OneMove s t)
    (once : Once Piece.part s t) :
    (inside t = inside s ∧ Tied Z (shows name s) (shows name t)) ∨
      (inside t = inside s + 1 ∧ Falls Z (shows name s) (shows name t)) := by
  obtain ⟨l, hl⟩ := hs.level
  obtain ⟨m, hm⟩ := ht.level
  have us := hs.on hl
  have ut := ht.on hm
  unfold inside shows
  rw [hl.row, hm.row]
  obtain ⟨i, ne, same⟩ := move
  by_cases c : ∃ j, i = .part j
  · obtain ⟨j, rfl⟩ := c
    right
    have sj : s (.part j) = false := by
      cases e : s (.part j) with
      | false => rfl
      | true => exact absurd ((once j e).trans e.symm) ne
    have tj : t (.part j) = true := by
      cases e : t (.part j) with
      | true => rfl
      | false => exact absurd (e.trans sj.symm) ne
    have low : ¬ j.val < l.val := fun h => by rw [(hl j).2 h] at sj; exact absurd sj (by simp)
    have high : j.val < m.val := (hm j).1 tj
    have other : ∀ x : Fin k, x ≠ j → (x.val < l.val ↔ x.val < m.val) := fun x hx => by
      rw [← hl x, ← hm x, same (.part x) fun e => hx (Piece.part.inj e)]
    have el : l.val = j.val := Classical.byContradiction fun h => by
      have := (other ⟨l.val, by omega⟩ fun e => h (congrArg Fin.val e)).2 (by simp only; omega)
      exact absurd this (Nat.lt_irrefl _)
    have em : m.val = j.val + 1 := Classical.byContradiction fun h => by
      have := (other ⟨j.val + 1, by omega⟩ fun e => absurd (congrArg Fin.val e) (by simp)).2
        (by simp only; omega)
      simp only at this
      omega
    refine ⟨by omega, ?_⟩
    have l' : l = j.castSucc := Fin.ext el
    have m' : m = j.succ := Fin.ext em
    rw [same _ (by simp)] at ut
    subst l' m'
    exact hs.next j _ _ us ut
  · left
    have parts : ∀ j, t (.part j) = s (.part j) := fun j => same _ fun e => c ⟨j, e.symm⟩
    have e : m = l := by
      refine hm.one fun j => ?_
      rw [parts j]
      exact hl j
    subst e
    refine ⟨rfl, ?_⟩
    cases e : s i with
    | false =>
      refine (ht.tied m _ _ ?_ ut).1
      by_cases h : Piece.cell m (first fun u => s (.cell m u)) = i
      · rw [h, e] at us
        exact absurd us (by simp)
      · rw [same _ h]; exact us
    | true =>
      refine (hs.tied m _ _ us ?_).1
      by_cases h : Piece.cell m (first fun u => t (.cell m u)) = i
      · rw [h]; exact e
      · rw [← same _ h]; exact ut

end play


