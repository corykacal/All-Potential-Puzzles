-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import TiltCube

/-!
# Small tilt cubes, checked completely

`TiltCube.lean` holds for every three boards. Here two cubes are fixed and every
play on them is followed. Cells are numbered row by row. A maze is a list with one
digit for each cell: 1 opens toward the next column, 2 toward the next row, 3 both.

On a cube with two by two cells, by tips and deep leans,

* three targets can be won, but never without a ball leaving its target again,
* three other targets can be filled two at a time in every pairing, with the same
  side underneath and room for all three to lie still, but never all at once.

Light leans remove both obstructions on that cube. On a cube with three by three
cells the first obstruction stays although all three kinds of moves are allowed,
and so does the second.
-/

namespace TiltCube

/-- The board of maze `a` with `n` columns. Its columns run along axis `a + 1` and
its rows along axis `a + 2`. -/
def grid (n : Nat) (a : Fin 3) (m : List Nat) : Board Nat := fun e c =>
  if e.axis = a then none
  else if e.axis = a + 1 then
    if e.up then (if m.getD c 0 % 2 = 1 then some (c + 1) else none)
    else if c % n = 0 then none else if m.getD (c - 1) 0 % 2 = 1 then some (c - 1) else none
  else
    if e.up then (if m.getD c 0 / 2 % 2 = 1 then some (c + n) else none)
    else if c < n then none else if m.getD (c - n) 0 / 2 % 2 = 1 then some (c - n) else none

/-- Plays whose moves are of the kinds in `K` and obey `R` from one position to the next. -/
inductive Path (B : Fin 3 → Board C) (K : Kind → Prop) (R : Pos C → Pos C → Prop) :
    Pos C → Pos C → Prop
  | stay {s} : Path B K R s s
  | move {s m t u} : K m.kind → Step B s m t → R s t → Path B K R t u → Path B K R s u

/-- No ball that is on its target leaves it. -/
def Loyal (h : Fin 3 → C) (s t : Pos C) : Prop := ∀ a, s.ball a = h a → t.ball a = h a

def Free (_ _ : Pos C) : Prop := True

/-! ## Following a ball by computation -/

def slideF (B : Board C) (e : Side) : Nat → C → Option C
  | 0, _ => none
  | k + 1, c => match B e c with
    | none => some c
    | some c₁ => slideF B e k c₁

def swingF (B : Board C) (d e : Side) : Nat → C → Option C
  | 0, _ => none
  | k + 1, c => match B d c with
    | some c₁ => swingF B d e k c₁
    | none => match B e c with
      | some c₁ => swingF B d e k c₁
      | none => some c

def pullF (B : Board C) (a : Fin 3) (d e : Side) (c : C) : Option C :=
  if e.axis = a then some c else if d.axis = a then slideF B e 9 c else swingF B d e 9 c

theorem slideF_spec {B : Board C} {e : Side} : ∀ {k c y}, slideF B e k c = some y →
    ∀ x, Slide B e c x ↔ x = y
  | 0, _, _, h => by cases h
  | k + 1, c, y, h => by
    intro x
    unfold slideF at h
    split at h
    · rename_i w
      cases h
      exact ⟨slide_still w, fun h => h ▸ .stop w⟩
    · rename_i c₁ w
      rw [← slideF_spec h x]
      constructor
      · intro s
        cases s with
        | stop h => rw [w] at h; cases h
        | go h s => rw [w] at h; cases h; exact s
      · exact fun s => .go w s

theorem swingF_spec {B : Board C} {d e : Side} : ∀ {k c y}, swingF B d e k c = some y →
    ∀ x, Swing B d e c x ↔ x = y
  | 0, _, _, h => by cases h
  | k + 1, c, y, h => by
    intro x
    unfold swingF at h
    split at h
    · rename_i c₁ w
      rw [← swingF_spec h x]
      constructor
      · intro s
        cases s with
        | stop h _ => rw [w] at h; cases h
        | fall h s => rw [w] at h; cases h; exact s
        | roll h _ _ => rw [w] at h; cases h
      · exact fun s => .fall w s
    · rename_i w
      split at h
      · rename_i c₁ w'
        rw [← swingF_spec h x]
        constructor
        · intro s
          cases s with
          | stop _ h => rw [w'] at h; cases h
          | fall h _ => rw [w] at h; cases h
          | roll _ h s => rw [w'] at h; cases h; exact s
        · exact fun s => .roll w w' s
      · rename_i w'
        cases h
        exact ⟨swing_still w w', fun h => h ▸ .stop w w'⟩

theorem pullF_spec {B : Board C} {a : Fin 3} {d e : Side} {c y : C} (h : pullF B a d e c = some y)
    (x : C) : Pull B a d e c x ↔ x = y := by
  unfold pullF at h
  unfold Pull
  split at h
  · cases h; rename_i w; rw [if_pos w]
  · rename_i w; rw [if_neg w]
    split at h
    · rename_i w'; rw [if_pos w']; exact slideF_spec h x
    · rename_i w'; rw [if_neg w']; exact swingF_spec h x

/-- Three cells as the balls of a position. -/
def three (x y z : C) (a : Fin 3) : C := if a = 0 then x else if a = 1 then y else z

theorem three_eta (f : Fin 3 → C) : f = three (f 0) (f 1) (f 2) := by
  funext a
  match a with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- The position after one move, by computation. -/
def stepF (B : Fin 3 → Board C) (s : Pos C) (m : Move) : Option (Pos C) :=
  if s.side.axis = m.to.axis then none
  else match pullF (B 0) 0 s.side m.to (s.ball 0), pullF (B 1) 1 s.side m.to (s.ball 1),
      pullF (B 2) 2 s.side m.to (s.ball 2) with
    | some x, some y, some z => some (match m.kind with
        | .tip => ⟨m.to, three x y z⟩
        | .deep => ⟨s.side, three x y z⟩
        | .light => ⟨s.side, three (if s.side.axis = 0 then s.ball 0 else x)
            (if s.side.axis = 1 then s.ball 1 else y) (if s.side.axis = 2 then s.ball 2 else z)⟩)
    | _, _, _ => none

theorem forall3 {P : Fin 3 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ a
    match a with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2

theorem pos_ext {s t : Pos C} (h : s.side = t.side) (h0 : s.ball 0 = t.ball 0)
    (h1 : s.ball 1 = t.ball 1) (h2 : s.ball 2 = t.ball 2) : s = t := by
  obtain ⟨d, f⟩ := s
  obtain ⟨e, g⟩ := t
  cases h
  have : f = g := funext (forall3.2 ⟨h0, h1, h2⟩)
  rw [this]

/-- The computed move is the only legal outcome. -/
theorem stepF_spec {B : Fin 3 → Board C} {s t : Pos C} {m : Move} (h : stepF B s m = some t)
    (u : Pos C) : Step B s m u ↔ u = t := by
  obtain ⟨k, e⟩ := m
  unfold stepF at h
  split at h
  · cases h
  · rename_i hax
    split at h
    · rename_i x y z h0 h1 h2
      have p0 := pullF_spec h0
      have p1 := pullF_spec h1
      have p2 := pullF_spec h2
      cases h
      cases k with
      | tip =>
        constructor
        · rintro ⟨_, a, b⟩
          exact pos_ext a ((p0 _).1 (b 0)) ((p1 _).1 (b 1)) ((p2 _).1 (b 2))
        · rintro rfl
          exact ⟨hax, rfl, forall3.2 ⟨(p0 _).2 rfl, (p1 _).2 rfl, (p2 _).2 rfl⟩⟩
      | deep =>
        constructor
        · rintro ⟨_, a, b⟩
          exact pos_ext a ((p0 _).1 (b 0)) ((p1 _).1 (b 1)) ((p2 _).1 (b 2))
        · rintro rfl
          exact ⟨hax, rfl, forall3.2 ⟨(p0 _).2 rfl, (p1 _).2 rfl, (p2 _).2 rfl⟩⟩
      | light =>
        have q : ∀ (a : Fin 3) (v w : C), (∀ x, Pull (B a) a s.side e (s.ball a) x ↔ x = v) →
            ((if s.side.axis = a then w = s.ball a else Pull (B a) a s.side e (s.ball a) w) ↔
              w = if s.side.axis = a then s.ball a else v) := by
          intro a v w h
          split
          · exact Iff.rfl
          · exact h w
        constructor
        · rintro ⟨_, a, b⟩
          exact pos_ext a ((q 0 _ _ p0).1 (b 0)) ((q 1 _ _ p1).1 (b 1)) ((q 2 _ _ p2).1 (b 2))
        · rintro rfl
          exact ⟨hax, rfl, forall3.2 ⟨(q 0 _ _ p0).2 rfl, (q 1 _ _ p1).2 rfl, (q 2 _ _ p2).2 rfl⟩⟩
    · cases h

/-! ## Playing a script -/

def loyalB (h : Fin 3 → Nat) (s t : Pos Nat) : Bool :=
  (s.ball 0 != h 0 || t.ball 0 == h 0) && (s.ball 1 != h 1 || t.ball 1 == h 1) &&
    (s.ball 2 != h 2 || t.ball 2 == h 2)

theorem loyalB_spec {h : Fin 3 → Nat} {s t : Pos Nat} : loyalB h s t = true ↔ Loyal h s t := by
  unfold loyalB Loyal
  rw [forall3]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, and_assoc]
  have g : ∀ p q : Prop, [Decidable p] → ((¬p ∨ q) ↔ (p → q)) := by
    intro p q _
    exact ⟨fun h hp => h.resolve_left (fun n => n hp), fun h => if hp : p then .inr (h hp) else .inl hp⟩
  rw [g, g, g]

/-- Plays a script and checks `r` at every move. -/
def runF (B : Fin 3 → Board Nat) (r : Pos Nat → Pos Nat → Bool) : List Move → Pos Nat →
    Option (Pos Nat)
  | [], s => some s
  | m :: w, s => match stepF B s m with
    | none => none
    | some t => if r s t then runF B r w t else none

theorem runF_path {B : Fin 3 → Board Nat} {r : Pos Nat → Pos Nat → Bool}
    {R : Pos Nat → Pos Nat → Prop} (hr : ∀ s t, r s t = true → R s t) {K : Kind → Prop} :
    ∀ {w : List Move} {s t : Pos Nat}, (∀ m ∈ w, K m.kind) → runF B r w s = some t →
      Path B K R s t
  | [], s, t, _, h => by cases h; exact .stay
  | m :: w, s, t, k, h => by
    unfold runF at h
    split at h
    · cases h
    · rename_i u hu
      split at h
      · rename_i hr'
        exact .move (k m (List.mem_cons_self m w)) ((stepF_spec hu u).2 rfl) (hr _ _ hr')
          (runF_path hr (fun m hm => k m (List.mem_cons_of_mem _ hm)) h)
      · cases h

/-! ## Following every play

The positions that can be reached are stored as the bits of one number. -/

def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && below n p

theorem below_spec : ∀ {n : Nat} {p : Nat → Bool}, below n p = true → ∀ i, i < n → p i = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, h, i, hi => by
    unfold below at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact below_spec h.2 i hi
    · exact h.1

def code (N : Nat) (s : Pos Nat) : Nat :=
  2 * s.side.axis.val + (if s.side.up then 1 else 0)
    + 6 * (s.ball 0 + N * (s.ball 1 + N * s.ball 2))

/-- The position is one of those stored in `M`. -/
def Inside (N M : Nat) (s : Pos Nat) : Prop :=
  s.ball 0 < N ∧ s.ball 1 < N ∧ s.ball 2 < N ∧ M.testBit (code N s) = true

def insideB (N M : Nat) (s : Pos Nat) : Bool :=
  Nat.blt (s.ball 0) N && Nat.blt (s.ball 1) N && Nat.blt (s.ball 2) N && M.testBit (code N s)

theorem insideB_spec {N M : Nat} {s : Pos Nat} : insideB N M s = true ↔ Inside N M s := by
  unfold insideB Inside
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc]

def sides : List Side := [⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨2, true⟩]

theorem sides_all : ∀ e : Side, e ∈ sides := by
  rintro ⟨a, u⟩
  revert a u
  decide

/-- Every move from position `s` is known, and it stays inside when `r` allows it. -/
def goodB (B : Fin 3 → Board Nat) (ks : List Kind) (r : Pos Nat → Pos Nat → Bool) (N M : Nat)
    (s : Pos Nat) : Bool :=
  sides.all fun e => decide (s.side.axis = e.axis) || ks.all fun k =>
    match stepF B s ⟨k, e⟩ with
    | none => false
    | some t => !(r s t) || insideB N M t

/-- No stored position is a win, and no allowed move leads out. -/
def closedB (B : Fin 3 → Board Nat) (ks : List Kind) (r : Pos Nat → Pos Nat → Bool)
    (h : Fin 3 → Nat) (N M : Nat) : Bool :=
  sides.all fun e => below N fun z => below N fun y => below N fun x =>
    !(M.testBit (code N ⟨e, three x y z⟩)) ||
      (!(x == h 0 && y == h 1 && z == h 2) && goodB B ks r N M ⟨e, three x y z⟩)

theorem never {B : Fin 3 → Board Nat} {ks : List Kind} {r : Pos Nat → Pos Nat → Bool}
    {R : Pos Nat → Pos Nat → Prop} (hr : ∀ s t, R s t → r s t = true) {h : Fin 3 → Nat}
    {N M : Nat} (ck : closedB B ks r h N M = true) {s t : Pos Nat}
    (p : Path B (fun k => k ∈ ks) R s t) (hs : insideB N M s = true) : ¬ Home h t := by
  have here : ∀ s, Inside N M s → ¬ Home h s ∧ goodB B ks r N M s = true := by
    rintro ⟨e, f⟩ ⟨h0, h1, h2, hb⟩
    have e1 := List.all_eq_true.1 ck e (sides_all e)
    have e2 := below_spec (below_spec (below_spec e1 _ h2) _ h1) _ h0
    have hf : f = three (f 0) (f 1) (f 2) := three_eta f
    rw [Bool.or_eq_true] at e2
    have e3 : M.testBit (code N ⟨e, three (f 0) (f 1) (f 2)⟩) = true := by rw [← hf]; exact hb
    rcases e2 with e2 | e2
    · rw [show (M.testBit (code N ⟨e, three (f 0) (f 1) (f 2)⟩)) = true from e3] at e2
      cases e2
    · rw [Bool.and_eq_true] at e2
      refine ⟨fun w => ?_, by rw [hf]; exact e2.2⟩
      have e4 := e2.1
      have w0 : f 0 = h 0 := w 0
      have w1 : f 1 = h 1 := w 1
      have w2 : f 2 = h 2 := w 2
      rw [w0, w1, w2] at e4
      simp at e4
  have stay : Inside N M t := by
    have hs := insideB_spec.1 hs
    clear ck
    induction p with
    | stay => exact hs
    | @move s m t u hk st hR _ ih =>
      refine ih ?_
      have g := List.all_eq_true.1 (here s hs).2 m.to (sides_all _)
      rw [Bool.or_eq_true] at g
      have g := (g.resolve_left fun w => st.1 (of_decide_eq_true w))
      have g := List.all_eq_true.1 g m.kind hk
      change (match stepF B s m with
        | none => false
        | some t => !(r s t) || insideB N M t) = true at g
      split at g
      · cases g
      · rename_i v hv
        have := (stepF_spec hv t).1 st
        subst this
        rw [hr _ _ hR] at g
        exact insideB_spec.1 g
  exact (here t stay).1

/-- The cube stands on the negative side of axis 2 with every ball at the shared corner. -/
def start (n : Nat) : Pos Nat := ⟨⟨2, false⟩, three (n * n - 1) (n * n - 1) (n * n - 1)⟩

def cube (n : Nat) (p q r : List Nat) : Fin 3 → Board Nat
  | 0 => grid n 0 p
  | 1 => grid n 1 q
  | 2 => grid n 2 r

def tips : Kind → Prop := fun k => k ∈ [Kind.tip]
def firm : Kind → Prop := fun k => k ∈ [Kind.tip, Kind.deep]
def every : Kind → Prop := fun k => k ∈ [Kind.tip, Kind.deep, Kind.light]

theorem every_all (k : Kind) : every k := by cases k <;> simp [every]

def X (u : Bool) : Side := ⟨0, u⟩
def Y (u : Bool) : Side := ⟨1, u⟩
def Z (u : Bool) : Side := ⟨2, u⟩

end TiltCube
