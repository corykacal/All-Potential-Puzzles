-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion

namespace StepCells

open GridMotion GridMotion.Line GridMotion.Continuum

variable {P A T : Type}

/-! ### Cells and moves -/

open Classical in
/-- The arrangement `c` with the axis `x` taken from `d`. -/
noncomputable def put (c d : P → A → Int) (x : A) : P → A → Int :=
  fun p y => if y = x then d p y else c p y

/-- Along the axis `x` the arrangements differ by a slide of one group by one cell, or not at
all. -/
def Beside (x : A) (c d : P → A → Int) : Prop :=
  (∀ p, d p x = c p x ∨ d p x = c p x + 1) ∨ ∀ p, d p x = c p x ∨ d p x = c p x + -1

/-- A whole step along the axis `x`, or a rest. -/
def Along (M : P → Prop) (x : A) (c d : P → A → Int) : Prop :=
  (∀ p y, y ≠ x → d p y = c p y) ∧ Beside x c d ∧ ∀ p, ¬ M p → d p = c p

/-- Every demand is met by one bond that holds in all arrangements of the list. -/
def Shared (R : Rules P A) (l : List (P → A → Int)) : Prop :=
  ∀ D, R D → ∃ b, D b ∧ ∀ c, c ∈ l → b.Holds c

/-- Two routes are the same if one becomes the other by three kinds of changes and their
opposites. A rest is left out. Two steps along one axis become one step. Two steps along different
axes change their order. -/
inductive Same (R : Rules P A) (M : P → Prop) : List (P → A → Int) → List (P → A → Int) → Prop
  | refl l : Same R M l l
  | symm {l l'} : Same R M l l' → Same R M l' l
  | trans {l l' l''} : Same R M l l' → Same R M l' l'' → Same R M l l''
  | rest u g v : Same R M (u ++ g :: g :: v) (u ++ g :: v)
  | triangle u v {x g h k} : Along M x g h → Along M x h k → Along M x g k →
      Shared R [g, h, k] → Same R M (u ++ g :: h :: k :: v) (u ++ g :: k :: v)
  | square u v {x y g h j k} : x ≠ y → Along M x g h → Along M y h k → Along M y g j →
      Along M x j k → Shared R [g, h, j, k] →
      Same R M (u ++ g :: h :: k :: v) (u ++ g :: j :: k :: v)

theorem Same.inside {R : Rules P A} {M : P → Prop} {l l' : List (P → A → Int)}
    (s : Same R M l l') (a b : List (P → A → Int)) : Same R M (a ++ l ++ b) (a ++ l' ++ b) := by
  induction s with
  | refl l => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | rest u g v => simpa using Same.rest (R := R) (M := M) (a ++ u) g (v ++ b)
  | triangle u v h i j k => simpa using Same.triangle (a ++ u) (v ++ b) h i j k
  | square u v n h i j k s => simpa using Same.square (a ++ u) (v ++ b) n h i j k s

/-- A set of arrangements that fill a product of simplices: any two of them are beside each other
along every axis, axes can be exchanged, and every demand has one bond that holds in all of them. -/
structure Flock (R : Rules P A) (M : P → Prop) (F : (P → A → Int) → Prop) : Prop where
  mix : ∀ {c d} x, F c → F d → F (put c d x)
  pair : ∀ {c d} x, F c → F d → Beside x c d
  still : ∀ {c d} p, F c → F d → ¬ M p → d p = c p
  shared : ∀ D, R D → ∃ b, D b ∧ ∀ c, F c → b.Holds c

theorem Flock.sharedList {R : Rules P A} {M : P → Prop} {F : (P → A → Int) → Prop}
    (f : Flock R M F) {l : List (P → A → Int)} (h : ∀ c, c ∈ l → F c) : Shared R l := fun D hD =>
  let ⟨b, hb, i⟩ := f.shared D hD
  ⟨b, hb, fun c hc => i c (h c hc)⟩

theorem Flock.along {R : Rules P A} {M : P → Prop} {F : (P → A → Int) → Prop} (f : Flock R M F)
    {c d : P → A → Int} (hc : F c) (hd : F d) {x : A} (h : ∀ p y, y ≠ x → d p y = c p y) :
    Along M x c d := ⟨h, f.pair x hc hd, fun p => f.still p hc hd⟩

theorem put_at (c d : P → A → Int) (x : A) (p : P) : put c d x p x = d p x := if_pos rfl

theorem put_off (c d : P → A → Int) {x y : A} (h : y ≠ x) (p : P) : put c d x p y = c p y :=
  if_neg h

/-- From `c` the axes in the list are changed to those of `d`, one at a time. The start is left
out. -/
noncomputable def turn (c d : P → A → Int) : List A → List (P → A → Int)
  | [] => []
  | x :: l => put c d x :: turn (put c d x) d l

/-- The arrangements are equal outside the axes in the list. -/
def Agree (l : List A) (c d : P → A → Int) : Prop := ∀ p x, x ∉ l → d p x = c p x

theorem Agree.nil {c d : P → A → Int} (h : Agree [] c d) : d = c := by
  funext p x
  exact h p x (List.not_mem_nil x)

theorem Agree.next {c d : P → A → Int} {x : A} {l : List A} (h : Agree (x :: l) c d) :
    Agree l (put c d x) d := by
  intro p y m
  by_cases yx : y = x
  · subst yx
    exact (put_at c d y p).symm
  · rw [put_off c d yx]
    exact h p y fun k => (List.mem_cons.1 k).elim yx m

/-- A step along the axis `x` can be done before or after the change of other axes. -/
theorem prism {R : Rules P A} {M : P → Prop} {F : (P → A → Int) → Prop} (f : Flock R M F) {x : A}
    {e : P → A → Int} (he : F e) : ∀ (l : List A) {c d : P → A → Int}, x ∉ l → F c → F d →
      Agree l c d → ∀ u w, Same R M (u ++ c :: (turn c d l ++ put d e x :: w))
        (u ++ c :: put c e x :: (turn (put c e x) (put d e x) l ++ w))
  | [], c, d, _, _, _, ag, u, w => by
    obtain rfl := ag.nil
    exact .refl _
  | y :: l, c, d, nx, hc, hd, ag, u, w => by
    have xy : x ≠ y := fun h => nx (h ▸ List.mem_cons_self x l)
    have nx' : x ∉ l := fun h => nx (List.mem_cons_of_mem y h)
    have hc' := f.mix y hc hd
    have ih := prism f he l nx' hc' hd ag.next (u ++ [c]) w
    have swap : put (put c e x) (put d e x) y = put (put c d y) e x := by
      funext p z
      by_cases zx : z = x
      · subst zx
        rw [put_at, put_off _ _ xy, put_at]
      · rw [put_off _ _ zx]
        by_cases zy : z = y
        · subst zy
          rw [put_at, put_at, put_off _ _ (Ne.symm xy)]
        · rw [put_off _ _ zy, put_off _ _ zx, put_off _ _ zy]
    have sq := Same.square (R := R) (M := M) u
      (turn (put (put c d y) e x) (put d e x) l ++ w) (x := y) (y := x) (g := c)
      (h := put c d y) (j := put c e x) (k := put (put c d y) e x) (Ne.symm xy)
      (f.along hc hc' fun p z h => put_off c d h p)
      (f.along hc' (f.mix x hc' he) fun p z h => put_off _ e h p)
      (f.along hc (f.mix x hc he) fun p z h => put_off c e h p)
      (f.along (f.mix x hc he) (f.mix x hc' he) fun p z h => by
        by_cases zx : z = x
        · subst zx
          rw [put_at, put_at]
        · rw [put_off _ _ zx, put_off _ _ zx, put_off _ _ h])
      (f.sharedList fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · exact hc
        · exact hc'
        · exact f.mix x hc he
        · exact f.mix x hc' he)
    have ih : Same R M (u ++ c :: put c d y :: (turn (put c d y) d l ++ put d e x :: w))
        (u ++ c :: put c d y :: put (put c d y) e x ::
          (turn (put (put c d y) e x) (put d e x) l ++ w)) := by simpa using ih
    show Same R M (u ++ c :: put c d y :: (turn (put c d y) d l ++ put d e x :: w))
      (u ++ c :: put c e x :: put (put c e x) (put d e x) y ::
        (turn (put (put c e x) (put d e x) y) (put d e x) l ++ w))
    rw [swap]
    exact ih.trans sq

/-- Inside a product of simplices two changes in a row are the same as one. -/
theorem turn_turn {R : Rules P A} {M : P → Prop} {F : (P → A → Int) → Prop} (f : Flock R M F) :
    ∀ (l : List A) {c d e : P → A → Int}, l.Nodup → F c → F d → F e → Agree l c d → Agree l d e →
      ∀ u w, Same R M (u ++ c :: (turn c d l ++ (turn d e l ++ w))) (u ++ c :: (turn c e l ++ w))
  | [], _, _, _, _, _, _, _, _, _, u, w => .refl _
  | x :: l, c, d, e, nd, hc, hd, he, cd, de, u, w => by
    obtain ⟨nx, nd⟩ := List.nodup_cons.1 nd
    have hc' := f.mix x hc hd
    have pr := prism f he l nx hc' hd cd.next (u ++ [c]) (turn (put d e x) e l ++ w)
    have same : put (put c d x) e x = put c e x := by
      funext p y
      by_cases yx : y = x
      · subst yx
        rw [put_at, put_at]
      · rw [put_off _ _ yx, put_off _ _ yx, put_off _ _ yx]
    rw [same] at pr
    have tr := Same.triangle (R := R) (M := M) u
      (turn (put c e x) (put d e x) l ++ (turn (put d e x) e l ++ w)) (x := x) (g := c)
      (h := put c d x) (k := put c e x)
      (f.along hc hc' fun p z h => put_off c d h p)
      (f.along hc' (f.mix x hc he) fun p z h => by rw [put_off _ _ h, put_off _ _ h])
      (f.along hc (f.mix x hc he) fun p z h => put_off c e h p)
      (f.sharedList fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact hc
        · exact hc'
        · exact f.mix x hc he)
    have ag : Agree l (put c e x) (put d e x) := by
      intro p y m
      by_cases yx : y = x
      · subst yx
        rw [put_at, put_at]
      · rw [put_off _ _ yx, put_off _ _ yx]
        exact cd p y fun k => (List.mem_cons.1 k).elim yx m
    have ih := turn_turn f l nd (f.mix x hc he) (f.mix x hd he) he ag de.next (u ++ [c]) w
    have pr : Same R M
        (u ++ c :: put c d x :: (turn (put c d x) d l ++ put d e x :: (turn (put d e x) e l ++ w)))
        (u ++ c :: put c d x :: put c e x ::
          (turn (put c e x) (put d e x) l ++ (turn (put d e x) e l ++ w))) := by simpa using pr
    have ih : Same R M
        (u ++ c :: put c e x :: (turn (put c e x) (put d e x) l ++ (turn (put d e x) e l ++ w)))
        (u ++ c :: put c e x :: (turn (put c e x) e l ++ w)) := by simpa using ih
    exact (pr.trans tr).trans ih

theorem turn_self {R : Rules P A} {M : P → Prop} (c : P → A → Int) :
    ∀ (l : List A) u w, Same R M (u ++ c :: (turn c c l ++ w)) (u ++ c :: w)
  | [], _, _ => .refl _
  | x :: l, u, w => by
    have e : put c c x = c := by
      funext p y
      exact ite_self _
    show Same R M (u ++ c :: put c c x :: (turn (put c c x) c l ++ w)) (u ++ c :: w)
    rw [e]
    exact (Same.rest u c _).trans (turn_self c l u w)

theorem turn_last : ∀ (l : List A) {c d : P → A → Int}, Agree l c d → ∀ u : List (P → A → Int),
    ∃ v, u ++ c :: turn c d l = v ++ [d]
  | [], c, d, ag, u => ⟨u, by rw [ag.nil]; rfl⟩
  | x :: l, c, d, ag, u => by
    obtain ⟨v, e⟩ := turn_last l ag.next (u ++ [c])
    exact ⟨v, by rw [← e]; simp [turn]⟩

