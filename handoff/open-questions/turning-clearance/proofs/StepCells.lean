-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion

/-!
Whole steps keep the loops.

Take solids made of unit cubes that slide and never turn. The fixed box is one more solid.
`GridMotion.lean` shows that continuous motion and whole steps reach the same arrangements. This
file compares the motions themselves. In a whole step one group of parts slides by one cell along
one axis. When can one motion be deformed into another while both ends stay where they are? Exactly
when their whole steps can be exchanged by two rules:

* triangle: two steps along the same axis, first one group and then another, are the same as one
  step of both groups, if all three arrangements are legal and differ by whole steps;
* square: two steps along different axes can change their order, if all four arrangements are legal.

Nothing has to be deformed to see this. The space of legal arrangements already is a complex. Its
corners are whole arrangements, its edges are whole steps, its faces are triangles and squares.

What is proved:
* `corner_flock`: every legal arrangement lies in a cell. The corners of the cell are legal whole
  arrangements and any two of them differ by at most one whole step along every axis.
* `holds_iff_corners`, `legal_iff_corners`: for solids, an arrangement is legal exactly when all
  corners of its cell are legal. So the whole arrangements alone decide the whole space.
* `triangle_shared`, `square_shared`, `cell_filled`: a triangle or a square of whole steps of solids
  with legal corners is filled by legal arrangements.
* `trace_exists`, `Trace.unique`: every continuous motion of finitely many parts has a trace, a
  route of whole steps, and the trace is unique up to triangles and squares.
* `trace_film`: the trace does not change when the motion is deformed with its ends held still.
* `loops_kept`: if two motions run through whole steps and one can be deformed into the other, then
  the two lists of steps differ by triangles and squares only. With equal ends this is a statement
  about loops. `slide_on_edge` shows that the slides of `GridMotion.step_slides` are such motions.
* `play_piece`: with a small gap between all neighbours, any list of demands can be met together
  exactly when it can be met without the gap. The bound on the gap is the one of `GridMotion`.

How the proof works. Near every arrangement `a` all arrangements have the rounded arrangement of `a`
as a corner of their cell. So a motion can be cut into pieces, and during each piece one whole
arrangement `v` is a corner all the time. The trace goes from the rounded start of the piece to `v`
and on to its rounded end. Another choice of `v` changes the trace by triangles and squares only,
because both choices are corners of one cell, and a cell is a product of simplices.

Not formalized: that a motion can be deformed into its trace, and that exchanging steps by a
triangle or a square is a deformation. Both follow from straight lines inside one legal cell, see
research/universal/whole_step_loops.md. The statement about all dimensions is also only there.
Turning is not covered.

This file imports GridMotion.lean. Compile that first:
  lean -o GridMotion.olean GridMotion.lean
  LEAN_PATH=. lean StepCells.lean
-/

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


/-! ### The corners of the cell of an arrangement -/

/-- `v` is a corner of the cell of `a`. It satisfies every whole bond that `a` satisfies. Every
part sits at the whole place below its place in `a`, or one cell further if it is not at a whole
place in `a`. Parts that cannot move stay. -/
def Corner [Line T] (M : P → Prop) (a : P → A → T) (v : P → A → Int) : Prop :=
  (∀ b : Bond P A, b.Holds a → b.Holds v) ∧
    (∀ p x, v p x = whole (a p x) ∨
      (¬ le (a p x) (mark (whole (a p x))) ∧ v p x = whole (a p x) + 1)) ∧ ∀ p, ¬ M p → v p = wholes a p

theorem corner_wholes [Line T] (M : P → Prop) (a : P → A → T) : Corner M a (wholes a) :=
  ⟨fun _ h => h.whole, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩

/-- **The corners of a legal arrangement are the corners of a product of simplices.** All of them
are legal, they satisfy a common bond for every demand, and any two of them differ along every axis
by one whole step at most. -/
theorem corner_flock [Continuum T] {R : Rules P A} {M : P → Prop} {a : P → A → T} (ok : Legal R a) :
    Flock R M (Corner M a) where
  mix := by
    rintro c d x ⟨bc, nc, sc⟩ ⟨bd, nd, sd⟩
    refine ⟨fun b h => ?_, fun p y => ?_, fun p np => ?_⟩
    · show put c d x b.back b.axis + b.gap ≤ put c d x b.front b.axis
      by_cases e : b.axis = x
      · unfold put
        rw [if_pos e, if_pos e]
        exact bd b h
      · rw [put_off _ _ e, put_off _ _ e]
        exact bc b h
    · unfold put
      by_cases e : y = x
      · rw [if_pos e]
        exact nd p y
      · rw [if_neg e]
        exact nc p y
    · funext y
      unfold put
      rw [sc p np, sd p np]
      exact ite_self _
  pair := by
    rintro c d x ⟨bc, nc, _⟩ ⟨bd, nd, _⟩
    refine Classical.byContradiction fun no => ?_
    have no := not_or.1 no
    obtain ⟨p, hp⟩ := Classical.not_forall.1 no.1
    obtain ⟨q, hq⟩ := Classical.not_forall.1 no.2
    have cp := nc p x
    have cq := nc q x
    have dp := nd p x
    have dq := nd q x
    rcases Continuum.total (shift (a p x) (whole (a q x) - whole (a p x))) (a q x) with h | h
    · have : c p x + (whole (a q x) - whole (a p x)) ≤ c q x := bc ⟨p, q, x, _⟩ h
      omega
    · have h : le (shift (a q x) (whole (a p x) - whole (a q x))) (a p x) := by
        have i := shift_mono (whole (a p x) - whole (a q x)) h
        rwa [shift_shift, show whole (a q x) - whole (a p x) + (whole (a p x) - whole (a q x)) = 0
          by omega, shift_zero] at i
      have : d q x + (whole (a p x) - whole (a q x)) ≤ d p x := bd ⟨q, p, x, _⟩ h
      omega
  still := fun p hc hd np => (hd.2.2 p np).trans (hc.2.2 p np).symm
  shared := fun D hD =>
    let ⟨b, hb, h⟩ := ok D hD
    ⟨b, hb, fun _ hc => hc.1 b h⟩

/-! ### Routes along motions -/

/-- The route `g :: r` ends at `c`. -/
def Ends (g : P → A → Int) (r : List (P → A → Int)) (c : P → A → Int) : Prop :=
  ∃ v, g :: r = v ++ [c]

theorem Ends.turn {g c d : P → A → Int} {r : List (P → A → Int)} {axes : List A}
    (e : Ends g r c) (ag : Agree axes c d) : Ends g (r ++ turn c d axes) d := by
  obtain ⟨v, e⟩ := e
  obtain ⟨w, i⟩ := turn_last axes ag v
  exact ⟨w, by rw [← i, ← List.cons_append, e, List.append_assoc]; rfl⟩

theorem Ends.join {R : Rules P A} {M : P → Prop} {F : (P → A → Int) → Prop} (f : Flock R M F)
    {axes : List A} (nd : axes.Nodup) (all : ∀ x, x ∈ axes) {g c d k : P → A → Int}
    {r : List (P → A → Int)} (e : Ends g r c) (hc : F c) (hd : F d) (hk : F k)
    (w : List (P → A → Int)) :
    Same R M (g :: (r ++ (StepCells.turn c d axes ++ (StepCells.turn d k axes ++ w))))
      (g :: (r ++ (StepCells.turn c k axes ++ w))) := by
  obtain ⟨v, e⟩ := e
  have h := turn_turn f axes nd hc hd hk (fun _ x m => absurd (all x) m)
    (fun _ x m => absurd (all x) m) v w
  rw [← List.cons_append, ← List.cons_append, e, List.append_assoc, List.append_assoc]
  exact h

theorem Ends.drop {R : Rules P A} {M : P → Prop} {axes : List A} {g c : P → A → Int}
    {r : List (P → A → Int)} (e : Ends g r c) (w : List (P → A → Int)) :
    Same R M (g :: (r ++ (StepCells.turn c c axes ++ w))) (g :: (r ++ w)) := by
  obtain ⟨v, e⟩ := e
  rw [← List.cons_append, ← List.cons_append, e, List.append_assoc, List.append_assoc]
  exact turn_self c axes v w

/-- From the rounded arrangement of `a` to the corner `v` and on to the rounded arrangement of
`b`. -/
noncomputable def hop [Line T] (axes : List A) (a : P → A → T) (v : P → A → Int) (b : P → A → T) :
    List (P → A → Int) := turn (wholes a) v axes ++ turn v (wholes b) axes

section hops

variable [Continuum T] {R : Rules P A} {M : P → Prop} {axes : List A} {a b c : P → A → T}
  {g v v' : P → A → Int} {r : List (P → A → Int)}

theorem Ends.hop (all : ∀ x, x ∈ axes) (e : Ends g r (wholes a)) :
    Ends g (r ++ hop axes a v b) (wholes b) := by
  have i := (e.turn (d := v) fun _ x m => absurd (all x) m).turn (d := wholes b) (axes := axes)
    fun _ x m => absurd (all x) m
  rwa [List.append_assoc] at i

/-- A hop can use any common corner. -/
theorem hop_swap (nd : axes.Nodup) (all : ∀ x, x ∈ axes) (e : Ends g r (wholes a))
    (oa : Legal R a) (ob : Legal R b) (va : Corner M a v) (vb : Corner M b v)
    (va' : Corner M a v') (vb' : Corner M b v') (w : List (P → A → Int)) :
    Same R M (g :: (r ++ (hop axes a v b ++ w))) (g :: (r ++ (hop axes a v' b ++ w))) := by
  have i := e.join (corner_flock (M := M) oa) nd all (corner_wholes M a) va' va
    (turn v (wholes b) axes ++ w)
  have e' : Ends g (r ++ turn (wholes a) v' axes) v' := e.turn fun _ x m => absurd (all x) m
  have j := e'.join (corner_flock (M := M) ob) nd all vb' vb (corner_wholes M b) w
  simp only [hop, List.append_assoc] at i j ⊢
  exact i.symm.trans j

/-- Two hops over the same corner are one. -/
theorem hop_hop (nd : axes.Nodup) (all : ∀ x, x ∈ axes) (e : Ends g r (wholes a))
    (ob : Legal R b) (vb : Corner M b v) (w : List (P → A → Int)) :
    Same R M (g :: (r ++ (hop axes a v b ++ (hop axes b v c ++ w))))
      (g :: (r ++ (hop axes a v c ++ w))) := by
  have e' : Ends g (r ++ turn (wholes a) v axes) v := e.turn fun _ x m => absurd (all x) m
  have i := e'.join (corner_flock (M := M) ob) nd all vb (corner_wholes M b) vb
    (turn v (wholes c) axes ++ w)
  have j := e'.drop (R := R) (M := M) (axes := axes) (turn v (wholes c) axes ++ w)
  simp only [hop, List.append_assoc] at i j ⊢
  exact i.trans j

/-- A hop back to the start is nothing. -/
theorem hop_self (nd : axes.Nodup) (all : ∀ x, x ∈ axes) (e : Ends g r (wholes a))
    (oa : Legal R a) (va : Corner M a v) (w : List (P → A → Int)) :
    Same R M (g :: (r ++ (hop axes a v a ++ w))) (g :: (r ++ w)) := by
  have i := e.join (corner_flock (M := M) oa) nd all (corner_wholes M a) va (corner_wholes M a) w
  have j := e.drop (R := R) (M := M) (axes := axes) w
  simp only [hop, List.append_assoc] at i j ⊢
  exact i.trans j

end hops

/-- A trace of a motion between the times `s` and `t` is a route of whole steps. The time is cut
into pieces, and during each piece all arrangements have one common corner. The route goes from the
rounded arrangement at the start of the piece to the corner and on to the rounded arrangement at
the end of the piece. The start of the route is left out. -/
inductive Trace [Line T] (M : P → Prop) (axes : List A) (path : T → P → A → T) (s : T) :
    T → List (P → A → Int) → Prop
  | start : Trace M axes path s s []
  | go {t t' r} (v : P → A → Int) : Trace M axes path s t r → le t t' →
      (∀ u, le t u → le u t' → Corner M (path u) v) →
      Trace M axes path s t' (r ++ hop axes (path t) v (path t'))

section traces

variable [Continuum T] {R : Rules P A} {M : P → Prop} {axes : List A} {path : T → P → A → T}
  {s t t' : T} {r r' : List (P → A → Int)} {v : P → A → Int}

theorem Trace.after (h : Trace M axes path s t r) : le s t := by
  induction h with
  | start => exact le_self _
  | go _ _ i _ ih => exact le_trans ih i

theorem Trace.ends (all : ∀ x, x ∈ axes) (h : Trace M axes path s t r) :
    Ends (wholes (path s)) r (wholes (path t)) := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | go v _ _ _ ih => exact ih.hop all

/-- A trace can be cut at every time of its last piece. -/
theorem Trace.cut (nd : axes.Nodup) (all : ∀ x, x ∈ axes) (ok : ∀ u, Legal R (path u))
    (h : Trace M axes path s t' r) : ∀ {t}, le s t → le t t' →
      (∀ u, le t u → le u t' → Corner M (path u) v) →
      ∃ r₀, Trace M axes path s t r₀ ∧ ∀ w, Same R M (wholes (path s) :: (r ++ w))
        (wholes (path s) :: (r₀ ++ (hop axes (path t) v (path t') ++ w))) := by
  induction h with
  | start =>
    intro t a b c
    obtain rfl := antisymm a b
    exact ⟨[], .start, fun w => (hop_self nd all ⟨[], rfl⟩ (ok _)
      (c _ (le_self _) (le_self _)) w).symm⟩
  | @go x y r v' h xy c' ih =>
    intro t a b c
    rcases Continuum.total t x with tx | xt
    · obtain ⟨r₀, h₀, i⟩ := ih a tx fun u l m => c u l (le_trans m xy)
      refine ⟨r₀, h₀, fun w => ?_⟩
      have k := hop_swap nd all (h.ends all) (ok x) (ok y) (c' x (le_self _) xy)
        (c' y xy (le_self _)) (c x tx xy) (c y b (le_self _)) w
      have j := i (hop axes (path x) v (path y) ++ w)
      have l := hop_hop (c := path y) nd all (h₀.ends all) (ok x) (c x tx xy) w
      rw [List.append_assoc]
      exact (k.trans j).trans l
    · refine ⟨_, .go v' h xt fun u l m => c' u l (le_trans m b), fun w => ?_⟩
      have j := hop_hop (c := path y) nd all (h.ends all) (ok t) (c' t xt b) w
      have e := (h.ends all).hop (v := v') (b := path t) all
      have k := hop_swap nd all e (ok t) (ok y) (c' t xt b) (c' y xy (le_self _))
        (c t (le_self _) b) (c y b (le_self _)) w
      rw [List.append_assoc] at k ⊢
      rw [List.append_assoc] at k
      rw [List.append_assoc]
      exact j.symm.trans k

/-- **A motion has one trace.** Any two traces over the same time are the same route. -/
theorem Trace.unique (nd : axes.Nodup) (all : ∀ x, x ∈ axes) (ok : ∀ u, Legal R (path u))
    (h : Trace M axes path s t r) : ∀ {r'}, Trace M axes path s t r' → ∀ w,
      Same R M (wholes (path s) :: (r ++ w)) (wholes (path s) :: (r' ++ w)) := by
  have base : ∀ {t r}, Trace M axes path s t r → le t s → ∀ w,
      Same R M (wholes (path s) :: (r ++ w)) (wholes (path s) :: w) := by
    intro t r h
    induction h with
    | start => exact fun _ _ => .refl _
    | @go x y r v h xy c ih =>
      intro ys w
      have i := ih (le_trans xy ys)
      obtain rfl : y = s := antisymm ys (h.go v xy c).after
      obtain rfl : x = y := antisymm xy h.after
      have j := hop_self nd all (h.ends all) (ok x) (c x (le_self _) xy) w
      rw [List.append_assoc]
      exact j.trans (i w)
  induction h with
  | start =>
    intro r' h' w
    exact (base h' (le_self _) w).symm
  | @go x y r v h xy c ih =>
    intro r' h' w
    obtain ⟨r₀, h₀, i⟩ := h'.cut nd all ok h.after xy c
    rw [List.append_assoc]
    exact (ih h₀ _).trans (i w).symm

end traces

/-! ### The legal arrangements are a complex with whole corners -/

open Classical in
/-- Some corner of the cell of `a` breaks every whole bond that `a` breaks. -/
theorem corner_breaks [Continuum T] {M : P → Prop} {a : P → A → T}
    (seat : ∀ p, ¬ M p → ∀ x, le (a p x) (mark (whole (a p x)))) {b : Bond P A}
    (no : ¬ b.Holds a) : ∃ v, Corner M a v ∧ ¬ b.Holds v := by
  obtain ⟨p, q, x, k⟩ := b
  have no : ¬ le (shift (a p x) k) (a q x) := no
  by_cases h : le (shift (a p x) (whole (a q x) - whole (a p x))) (a q x)
  · refine ⟨_, corner_wholes M a, fun c => no (le_trans (shift_le _ ?_) h)⟩
    have c : whole (a p x) + k ≤ whole (a q x) := c
    omega
  · -- `late r` says that `r` is at least as far inside its cell as `p`.
    let late : P → Prop := fun r => le (shift (a p x) (whole (a r x) - whole (a p x))) (a r x)
    have inner : ∀ r, late r → ¬ le (a r x) (mark (whole (a r x))) := by
      intro r l c
      have i : le (a p x) (mark (whole (a p x))) := by
        have j := shift_mono (whole (a p x) - whole (a r x)) (le_trans l c)
        rwa [shift_shift, shift_mark, show whole (a r x) - whole (a p x) +
          (whole (a p x) - whole (a r x)) = 0 by omega, shift_zero,
          show whole (a r x) + (whole (a p x) - whole (a r x)) = whole (a p x) by omega] at j
      have j := shift_mono (whole (a q x) - whole (a p x)) i
      rw [shift_mark, show whole (a p x) + (whole (a q x) - whole (a p x)) = whole (a q x) by omega]
        at j
      exact h (le_trans j (floor_le _))
    have lp : late p := by
      show le (shift (a p x) (whole (a p x) - whole (a p x))) (a p x)
      rw [Int.sub_self, shift_zero]
      exact le_self _
    refine ⟨fun r y => if y = x ∧ late r then whole (a r y) + 1 else whole (a r y),
      ⟨fun b hb => ?_, fun r y => ?_, fun r nr => ?_⟩, fun c => ?_⟩
    · obtain ⟨i, j, y, g⟩ := b
      have hb : le (shift (a i y) g) (a j y) := hb
      have w := whole_mono hb
      rw [whole_shift] at w
      show (if y = x ∧ late i then whole (a i y) + 1 else whole (a i y)) + g ≤
        (if y = x ∧ late j then whole (a j y) + 1 else whole (a j y))
      by_cases ci : y = x ∧ late i
      · by_cases cj : y = x ∧ late j
        · rw [if_pos ci, if_pos cj]
          omega
        · rw [if_pos ci, if_neg cj]
          obtain ⟨rfl, li⟩ := ci
          by_cases eq : whole (a i y) + g = whole (a j y)
          · refine absurd ⟨rfl, ?_⟩ cj
            have m := shift_mono g li
            rw [shift_shift, show whole (a i y) - whole (a p y) + g = whole (a j y) - whole (a p y)
              by omega] at m
            exact le_trans m hb
          · omega
      · rw [if_neg ci]
        by_cases cj : y = x ∧ late j
        · rw [if_pos cj]
          omega
        · rw [if_neg cj]
          exact w
    · by_cases c : y = x ∧ late r
      · obtain ⟨rfl, l⟩ := c
        exact Or.inr ⟨inner r l, if_pos ⟨rfl, l⟩⟩
      · exact Or.inl (if_neg c)
    · funext y
      exact if_neg fun c => inner r c.2 (by have := seat r nr y; rwa [c.1] at this)
    · have c : (if x = x ∧ late p then whole (a p x) + 1 else whole (a p x)) + k ≤
        (if x = x ∧ late q then whole (a q x) + 1 else whole (a q x)) := c
      rw [if_pos ⟨rfl, lp⟩, if_neg fun i => h i.2] at c
      have i : le (shift (a p x) (whole (a q x) - whole (a p x) - 1)) (a q x) :=
        (Continuum.total _ _).resolve_right fun c => by
          have := whole_mono c
          rw [whole_shift] at this
          omega
      exact no (le_trans (shift_le _ (by omega)) i)

/-- A bond holds in an arrangement exactly when it holds in all corners of its cell. -/
theorem holds_iff_corners [Continuum T] {M : P → Prop} {a : P → A → T}
    (seat : ∀ p, ¬ M p → ∀ x, le (a p x) (mark (whole (a p x)))) {b : Bond P A} :
    b.Holds a ↔ ∀ v, Corner M a v → b.Holds v :=
  ⟨fun h _ c => c.1 b h, fun h => Classical.byContradiction fun no =>
    let ⟨v, c, n⟩ := corner_breaks seat no
    n (h v c)⟩

theorem Beside.symm {x : A} {c d : P → A → Int} (h : Beside x c d) : Beside x d c :=
  h.elim (fun h => Or.inr fun p => by have := h p; omega) fun h => Or.inl fun p => by
    have := h p
    omega

/-- **Solids leave no gaps.** Take whole arrangements that fill a product of simplices. If all of
them are legal, then any two cells of different parts keep one side on which they are apart in all
of them. -/
theorem full {shape : P → (A → Int) → Prop} {F : (P → A → Int) → Prop}
    (prod : ∀ c : A → P → A → Int, (∀ x, F (c x)) → F fun p x => c x p x)
    (pair : ∀ {c d} x, F c → F d → Beside x c d) (legal : ∀ v, F v → Legal (solids shape) v) :
    ∀ D, solids shape D → ∃ b, D b ∧ ∀ c, F c → b.Holds c := by
  rintro D ⟨p, q, c, d, ne, hc, hd, rfl⟩
  refine Classical.byContradiction fun no => ?_
  have meet : ∀ x, ∃ g, F g ∧ g p x + c x = g q x + d x := by
    intro x
    obtain ⟨g, hg, i⟩ : ∃ g, F g ∧ ¬ g p x + (c x + 1 - d x) ≤ g q x :=
      Classical.byContradiction fun k => no ⟨⟨p, q, x, _⟩, Or.inl ⟨rfl, rfl, rfl⟩, fun g hg =>
        Classical.byContradiction fun i => k ⟨g, hg, i⟩⟩
    obtain ⟨h, hh, j⟩ : ∃ g, F g ∧ ¬ g q x + (d x + 1 - c x) ≤ g p x :=
      Classical.byContradiction fun k => no ⟨⟨q, p, x, _⟩, Or.inr ⟨rfl, rfl, rfl⟩, fun g hg =>
        Classical.byContradiction fun i => k ⟨g, hg, i⟩⟩
    have near : h p x + c x = h q x + d x ∨ g p x + c x = g q x + d x := by
      rcases pair x hg hh with b | b
      · have := b p
        have := b q
        omega
      · have := b p
        have := b q
        omega
    exact near.elim (fun e => ⟨h, hh, e⟩) fun e => ⟨g, hg, e⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice meet
  exact legal_whole.1 (legal _ (prod g fun x => (hg x).1)) p q c d ne hc hd fun x => (hg x).2

theorem corner_prod [Line T] {M : P → Prop} {a : P → A → T} (c : A → P → A → Int)
    (h : ∀ x, Corner M a (c x)) : Corner M a fun p x => c x p x :=
  ⟨fun b hb => (h b.axis).1 b hb, fun p x => (h x).2.1 p x, fun p np => funext fun x =>
    congrFun ((h x).2.2 p np) x⟩

/-- **An arrangement of solids is legal exactly when all corners of its cell are legal.** So the
legal arrangements are the full complex on the legal whole arrangements. -/
theorem legal_iff_corners [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop}
    {a : P → A → T} (seat : ∀ p, ¬ M p → ∀ x, le (a p x) (mark (whole (a p x)))) :
    Legal (solids shape) a ↔ ∀ v, Corner M a v → Legal (solids shape) v := by
  have pairs : ∀ {c d} x, Corner M a c → Corner M a d → Beside x c d :=
    fun x => (corner_flock (R := fun _ => False) (a := a) fun _ h => h.elim).pair x
  refine ⟨fun ok v c D hD => let ⟨b, hb, h⟩ := ok D hD; ⟨b, hb, c.1 b h⟩, fun ok D hD => ?_⟩
  obtain ⟨b, hb, h⟩ := full corner_prod pairs ok D hD
  exact ⟨b, hb, (holds_iff_corners seat).2 h⟩

theorem Beside.same {x : A} {c d : P → A → Int} (h : ∀ p, d p x = c p x) : Beside x c d :=
  Or.inl fun p => Or.inl (h p)

/-- For solids a triangle with legal corners is legal. -/
theorem triangle_shared {shape : P → (A → Int) → Prop} {M : P → Prop} {x : A}
    {g h k : P → A → Int} (gh : Along M x g h) (hk : Along M x h k) (gk : Along M x g k)
    (og : Legal (solids shape) g) (oh : Legal (solids shape) h) (ok : Legal (solids shape) k) :
    Shared (solids shape) [g, h, k] := by
  have off : ∀ c, c ∈ [g, h, k] → ∀ p y, y ≠ x → c p y = g p y := by
    intro c m p y yx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rfl
    · exact gh.1 p y yx
    · exact gk.1 p y yx
  refine full (F := (· ∈ [g, h, k])) (fun c m => ?_) (fun {c d} y mc md => ?_) fun v m => ?_
  · have e : (fun p y => c y p y) = c x := by
      funext p y
      by_cases yx : y = x
      · rw [yx]
      · rw [off _ (m y) p y yx, off _ (m x) p y yx]
    rw [e]
    exact m x
  · by_cases yx : y = x
    · subst yx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mc md
      rcases mc with rfl | rfl | rfl <;> rcases md with rfl | rfl | rfl
      · exact .same fun _ => rfl
      · exact gh.2.1
      · exact gk.2.1
      · exact gh.2.1.symm
      · exact .same fun _ => rfl
      · exact hk.2.1
      · exact gk.2.1.symm
      · exact hk.2.1.symm
      · exact .same fun _ => rfl
    · exact .same fun p => (off d md p y yx).trans (off c mc p y yx).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact og
    · exact oh
    · exact ok

/-- For solids a square with legal corners is legal. -/
theorem square_shared {shape : P → (A → Int) → Prop} {M : P → Prop} {x y : A}
    {g h j k : P → A → Int} (xy : x ≠ y) (gh : Along M x g h) (hk : Along M y h k)
    (gj : Along M y g j) (jk : Along M x j k) (og : Legal (solids shape) g)
    (oh : Legal (solids shape) h) (oj : Legal (solids shape) j) (ok : Legal (solids shape) k) :
    Shared (solids shape) [g, h, j, k] := by
  have jx : ∀ p, j p x = g p x := fun p => gj.1 p x xy
  have kx : ∀ p, k p x = h p x := fun p => hk.1 p x xy
  have hy : ∀ p, h p y = g p y := fun p => gh.1 p y (Ne.symm xy)
  have ky : ∀ p, k p y = j p y := fun p => jk.1 p y (Ne.symm xy)
  have off : ∀ c, c ∈ [g, h, j, k] → ∀ p z, z ≠ x → z ≠ y → c p z = g p z := by
    intro c m p z zx zy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · rfl
    · exact gh.1 p z zx
    · exact gj.1 p z zy
    · rw [hk.1 p z zy, gh.1 p z zx]
  have sides : ∀ c, c ∈ [g, h, j, k] → ((∀ p, c p x = g p x) ∨ ∀ p, c p x = h p x) ∧
      ((∀ p, c p y = g p y) ∨ ∀ p, c p y = j p y) := by
    intro c m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl fun _ => rfl, Or.inl fun _ => rfl⟩
    · exact ⟨Or.inr fun _ => rfl, Or.inl hy⟩
    · exact ⟨Or.inl jx, Or.inr fun _ => rfl⟩
    · exact ⟨Or.inr kx, Or.inr ky⟩
  refine full (F := (· ∈ [g, h, j, k])) (fun c m => ?_) (fun {c d} z mc md => ?_) fun v m => ?_
  · have e : ∀ w : P → A → Int, (∀ p, c x p x = w p x) → (∀ p, c y p y = w p y) →
        (∀ p z, z ≠ x → z ≠ y → w p z = g p z) → (fun p z => c z p z) = w := by
      intro w a b o
      funext p z
      by_cases zx : z = x
      · rw [zx, a]
      · by_cases zy : z = y
        · rw [zy, b]
        · rw [off _ (m z) p z zx zy, o p z zx zy]
    rcases (sides _ (m x)).1 with a | a <;> rcases (sides _ (m y)).2 with b | b
    · rw [e g a b fun _ _ _ _ => rfl]
      simp
    · rw [e j (fun p => (a p).trans (jx p).symm) b (off j (by simp))]
      simp
    · rw [e h a (fun p => (b p).trans (hy p).symm) (off h (by simp))]
      simp
    · rw [e k (fun p => (a p).trans (kx p).symm) (fun p => (b p).trans (ky p).symm)
        (off k (by simp))]
      simp
  · by_cases zx : z = x
    · subst zx
      rcases (sides c mc).1 with a | a <;> rcases (sides d md).1 with b | b
      · exact .same fun p => by rw [a, b]
      · have := gh.2.1
        unfold Beside at this ⊢
        simpa only [a, b] using this
      · have := gh.2.1.symm
        unfold Beside at this ⊢
        simpa only [a, b] using this
      · exact .same fun p => by rw [a, b]
    · by_cases zy : z = y
      · subst zy
        rcases (sides c mc).2 with a | a <;> rcases (sides d md).2 with b | b
        · exact .same fun p => by rw [a, b]
        · have := gj.2.1
          unfold Beside at this ⊢
          simpa only [a, b] using this
        · have := gj.2.1.symm
          unfold Beside at this ⊢
          simpa only [a, b] using this
        · exact .same fun p => by rw [a, b]
      · exact .same fun p => by rw [off d md p z zx zy, off c mc p z zx zy]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact og
    · exact oh
    · exact oj
    · exact ok

/-! ### Motions that change continuously -/

/-- `Q` holds at all pairs close to the pair `s`, `t`. -/
def Close [Line T] (s t : T) (Q : T → T → Prop) : Prop :=
  ∃ l r l' r', (lt l s ∧ lt s r) ∧ (lt l' t ∧ lt t r') ∧
    ∀ u w, lt l u → lt u r → lt l' w → lt w r' → Q u w

theorem Close.mono [Line T] {s t : T} {Q Q' : T → T → Prop} (h : Close s t Q)
    (i : ∀ u w, Q u w → Q' u w) : Close s t Q' :=
  let ⟨l, r, l', r', hs, ht, q⟩ := h
  ⟨l, r, l', r', hs, ht, fun u w a b c d => i u w (q u w a b c d)⟩

theorem between_two [Continuum T] {t l r l' r' : T} (h : lt l t ∧ lt t r) (h' : lt l' t ∧ lt t r') :
    ∃ m n, (lt m t ∧ lt t n) ∧ (∀ w, lt m w → lt l w ∧ lt l' w) ∧ ∀ w, lt w n → lt w r ∧ lt w r' := by
  obtain ⟨m, hm, i⟩ : ∃ m, lt m t ∧ ∀ w, lt m w → lt l w ∧ lt l' w :=
    (Continuum.total l l').elim (fun c => ⟨l', h'.1, fun _ k => ⟨lt_of_le_lt c k, k⟩⟩)
      fun c => ⟨l, h.1, fun _ k => ⟨k, lt_of_le_lt c k⟩⟩
  obtain ⟨n, hn, j⟩ : ∃ n, lt t n ∧ ∀ w, lt w n → lt w r ∧ lt w r' :=
    (Continuum.total r r').elim (fun c => ⟨r, h.2, fun _ k => ⟨k, lt_of_lt_le k c⟩⟩)
      fun c => ⟨r', h'.2, fun _ k => ⟨lt_of_lt_le k c, k⟩⟩
  exact ⟨m, n, ⟨hm, hn⟩, i, j⟩

theorem Close.and [Continuum T] {s t : T} {Q Q' : T → T → Prop} (h : Close s t Q)
    (h' : Close s t Q') : Close s t fun u w => Q u w ∧ Q' u w := by
  obtain ⟨l, r, k, o, hs, ht, q⟩ := h
  obtain ⟨l', r', k', o', hs', ht', q'⟩ := h'
  obtain ⟨m, n, i, a, b⟩ := between_two hs hs'
  obtain ⟨m', n', i', a', b'⟩ := between_two ht ht'
  exact ⟨m, n, m', n', i, i', fun u w c d e f =>
    ⟨q u w (a u c).1 (b u d).1 (a' w e).1 (b' w f).1,
      q' u w (a u c).2 (b u d).2 (a' w e).2 (b' w f).2⟩⟩

theorem Close.all [Continuum T] {s t : T} {I : Type} {Q : I → T → T → Prop}
    (h : ∀ i, Close s t (Q i)) : ∀ l : List I, Close s t fun u w => ∀ i, i ∈ l → Q i u w
  | [] => ⟨_, _, _, _, ⟨shift_down s, shift_up s⟩, ⟨shift_down t, shift_up t⟩,
      fun _ _ _ _ _ _ _ c => nomatch c⟩
  | i :: l => ((h i).and (Close.all h l)).mono fun _ _ c j m =>
      (List.mem_cons.1 m).elim (fun e => e ▸ c.1) (c.2 j)

/-- A place that depends continuously on two numbers. -/
def Continuous₂ [Line T] (f : T → T → T) : Prop :=
  ∀ s t u, (lt u (f s t) → Close s t fun v w => lt u (f v w)) ∧
    (lt (f s t) u → Close s t fun v w => lt (f v w) u)

/-- Close to the pair `s`, `t` two places satisfy no whole bond that fails there. -/
theorem close_bond [Continuum T] {f g : T → T → T} (cf : Continuous₂ f) (cg : Continuous₂ g)
    (s t : T) : Close s t fun v w => ∀ k, le (shift (f v w) k) (g v w) →
      le (shift (f s t) k) (g s t) := by
  obtain ⟨k, far, near⟩ : ∃ k, lt (g s t) (shift (f s t) k) ∧
      le (shift (f s t) (k - 1)) (g s t) := by
    have up : lt (g s t) (shift (f s t) (whole (g s t) - whole (f s t) + 1)) := fun c => by
      have := whole_mono c
      rw [whole_shift] at this
      omega
    have low : le (shift (f s t) (whole (g s t) - whole (f s t) - 1)) (g s t) :=
      (Continuum.total _ _).resolve_right fun c => by
        have := whole_mono c
        rw [whole_shift] at this
        omega
    by_cases c : le (shift (f s t) (whole (g s t) - whole (f s t))) (g s t)
    · exact ⟨_, up, by rwa [Int.add_sub_cancel]⟩
    · exact ⟨_, c, low⟩
  obtain ⟨u, gu, uf⟩ := Continuum.dense far
  have uf : lt (shift u (-k)) (f s t) := fun c => uf (by
    have r := shift_mono k c
    rwa [shift_shift, Int.add_left_neg, shift_zero] at r)
  refine (((cg s t u).2 gu).and ((cf s t _).1 uf)).mono fun v w c j h => ?_
  refine le_trans (shift_le _ ?_) near
  refine Classical.byContradiction fun big => c.2 ?_
  have r := shift_mono (-k)
    (le_trans (le_trans (shift_le (f v w) (by omega : k ≤ j)) h) (le_of_lt c.1))
  rwa [shift_shift, Int.add_right_neg, shift_zero] at r

theorem close_whole [Continuum T] {f : T → T → T} (cf : Continuous₂ f) (s t : T) :
    Close s t fun v w => whole (f s t) = whole (f v w) ∨
      (¬ le (f v w) (mark (whole (f v w))) ∧ whole (f s t) = whole (f v w) + 1) := by
  have up : lt (f s t) (mark (whole (f s t) + 1)) := fun c => by
    have := whole_mono c
    rw [whole_mark] at this
    omega
  have low : lt (mark (whole (f s t) - 1)) (f s t) := fun c => by
    have := whole_mono (le_trans (floor_le (f s t)) c)
    rw [whole_mark] at this
    have e : whole (shift (zero : T) (whole (f s t))) = whole (f s t) := whole_mark _
    omega
  refine (((cf s t _).2 up).and ((cf s t _).1 low)).mono fun v w c => ?_
  have a : whole (f v w) ≤ whole (f s t) := Int.not_lt.1 fun k =>
    c.1 (le_trans (mark_le k) (floor_le _))
  have b : whole (f s t) - 1 ≤ whole (f v w) := by
    have := whole_mono (le_of_lt c.2)
    rwa [whole_mark] at this
  by_cases e : whole (f s t) = whole (f v w)
  · exact Or.inl e
  · have e : whole (f s t) = whole (f v w) + 1 := by omega
    exact Or.inr ⟨by rw [show whole (f v w) = whole (f s t) - 1 by omega]; exact c.2, e⟩

/-- Close to the pair `s`, `t` the rounded arrangement at `s`, `t` is a corner of the cell of every
arrangement. -/
theorem close_corner [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {M : P → Prop} {film : T → T → P → A → T}
    (cont : ∀ p x, Continuous₂ fun s t => film s t p x)
    (still : ∀ p, ¬ M p → ∀ s t s' t', film s t p = film s' t' p) (s t : T) :
    Close s t fun v w => Corner M (film v w) (wholes (film s t)) := by
  have bonds := Close.all (fun p => Close.all (fun q => Close.all (fun x =>
    close_bond (cont p x) (cont q x) s t) axes) parts) parts
  have nears := Close.all (fun p => Close.all (fun x => close_whole (cont p x) s t) axes) parts
  refine (bonds.and nears).mono fun v w c => ⟨fun b h => ?_, fun p x => c.2 p (allp p) x (all x),
    fun p np => ?_⟩
  · exact Bond.Holds.whole
      (c.1 b.back (allp _) b.front (allp _) b.axis (all _) b.gap h : b.Holds (film s t))
  · funext x
    show whole _ = whole _
    rw [still p np s t v w]

theorem Close.here [Line T] {s t : T} {Q : T → T → Prop} (h : Close s t Q) : Q s t :=
  let ⟨_, _, _, _, hs, ht, q⟩ := h
  q s t hs.1 hs.2 ht.1 ht.2

theorem here [Line T] {t : T} {Q : T → Prop} (h : Around t Q) : Q t :=
  let ⟨_, _, a, b, q⟩ := h
  q t a b

section films

variable [Continuum T] {R : Rules P A} {M : P → Prop} {axes : List A}

/-- Every motion of finitely many parts has a trace. -/
theorem trace_exists {parts : List P} (allp : ∀ p, p ∈ parts) (nd : axes.Nodup)
    (all : ∀ x, x ∈ axes) {path : T → P → A → T} (cont : ∀ p x, Continuous fun t => path t p x)
    (ok : ∀ t, Legal R (path t)) (still : ∀ p, ¬ M p → ∀ t t', path t p = path t' p) {s e : T}
    (se : le s e) : ∃ r, Trace M axes path s e r := by
  have loc : ∀ t, Around t fun w => Corner M (path w) (wholes (path t)) := by
    intro t
    have c : ∀ p x, Continuous₂ fun _ t => path t p x := fun p x _ t u => by
      have := cont p x t u
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨l, r, a, b, q⟩ := this.1 h
        exact ⟨_, _, l, r, ⟨shift_down _, shift_up _⟩, ⟨a, b⟩, fun _ w _ _ i j => q w i j⟩
      · obtain ⟨l, r, a, b, q⟩ := this.2 h
        exact ⟨_, _, l, r, ⟨shift_down _, shift_up _⟩, ⟨a, b⟩, fun _ w _ _ i j => q w i j⟩
    obtain ⟨_, _, l, r, hs, ht, q⟩ := close_corner allp all (film := fun _ t => path t) c
      (fun p np _ t _ t' => still p np t t') zero t
    exact ⟨l, r, ht.1, ht.2, fun w a b => q zero w hs.1 hs.2 a b⟩
  have step : ∀ {t w}, (∀ u, (le t u ∧ le u w) ∨ (le w u ∧ le u t) → Corner M (path u)
      (wholes (path t))) ∨ (∀ u, (le t u ∧ le u w) ∨ (le w u ∧ le u t) → Corner M (path u)
      (wholes (path w))) → le s w → (∃ r, Trace M axes path s t r) →
      ∃ r, Trace M axes path s w r := by
    rintro t w c sw ⟨r, h⟩
    obtain ⟨v, c⟩ : ∃ v, ∀ u, (le t u ∧ le u w) ∨ (le w u ∧ le u t) → Corner M (path u) v :=
      c.elim (fun c => ⟨_, c⟩) fun c => ⟨_, c⟩
    rcases Continuum.total t w with tw | wt
    · exact ⟨_, h.go v tw fun u a b => c u (Or.inl ⟨a, b⟩)⟩
    · obtain ⟨r₀, h₀, _⟩ := h.cut nd all ok sw wt fun u a b => c u (Or.inr ⟨a, b⟩)
      exact ⟨r₀, h₀⟩
  refine never_changes (C := fun t => le s t → ∃ r, Trace M axes path s t r) (fun t => ?_)
    (fun _ => ⟨[], .start⟩) se
  obtain ⟨l, r, hl, hr, q⟩ := loc t
  refine ⟨l, r, hl, hr, fun w lw wr => ?_⟩
  have seg : ∀ u, (le t u ∧ le u w) ∨ (le w u ∧ le u t) → Corner M (path u) (wholes (path t)) :=
    fun u h => h.elim (fun h => q u (lt_of_lt_le hl h.1) (lt_of_le_lt h.2 wr))
      fun h => q u (lt_of_lt_le lw h.1) (lt_of_le_lt h.2 hr)
  have flip : ∀ u, (le w u ∧ le u t) ∨ (le t u ∧ le u w) → Corner M (path u) (wholes (path t)) :=
    fun u h => seg u h.symm
  constructor
  · intro h st
    by_cases sw : le s w
    · exact step (Or.inr flip) st (h sw)
    · have ws := le_of_lt sw
      exact ⟨_, Trace.start.go _ st fun u a b => seg u (Or.inr ⟨le_trans ws a, b⟩)⟩
  · intro h sw
    by_cases st : le s t
    · exact step (Or.inl seg) sw (h st)
    · have ts := le_of_lt st
      exact ⟨_, Trace.start.go _ sw fun u a b => seg u (Or.inl ⟨le_trans ts a, b⟩)⟩

/-- The times between `t` and `w`, in either order. -/
def Mid [Line T] (t w u : T) : Prop := (le t u ∧ le u w) ∨ (le w u ∧ le u t)

/-- At the time `t` the traces of two neighbouring motions differ by a hop over `v`. -/
def Level [Line T] (R : Rules P A) (M : P → Prop) (axes : List A) (path path' : T → P → A → T)
    (s t : T) (v : P → A → Int) : Prop :=
  Corner M (path t) v ∧ Corner M (path' t) v ∧ ∀ r r', Trace M axes path s t r →
    Trace M axes path' s t r' → ∀ z, Same R M
      (wholes (path s) :: (r ++ (hop axes (path t) v (path' t) ++ z)))
      (wholes (path s) :: (r' ++ z))

/-- The hop between two neighbouring motions can be carried along over a common corner. -/
theorem Level.carry (nd : axes.Nodup) (all : ∀ x, x ∈ axes) {path path' : T → P → A → T}
    (ok : ∀ t, Legal R (path t)) (ok' : ∀ t, Legal R (path' t)) {s t t' : T}
    (meet : path' s = path s) {v v₀ : P → A → Int} (l : Level R M axes path path' s t v)
    (st : le s t) (c : ∀ u, Mid t t' u → Corner M (path u) v₀)
    (c' : ∀ u, Mid t t' u → Corner M (path' u) v₀) : Level R M axes path path' s t' v₀ := by
  obtain ⟨vt, vt', l⟩ := l
  have at_t : Mid t t' t := (Continuum.total t t').elim (fun h => Or.inl ⟨le_self _, h⟩)
    fun h => Or.inr ⟨h, le_self _⟩
  have at_t' : Mid t t' t' := (Continuum.total t t').elim (fun h => Or.inl ⟨h, le_self _⟩)
    fun h => Or.inr ⟨le_self _, h⟩
  refine ⟨c t' at_t', c' t' at_t', fun r r' h h' z => ?_⟩
  rcases Continuum.total t t' with tt | tt
  · obtain ⟨r₀, h₀, i⟩ := h.cut nd all ok st tt fun u a b => c u (Or.inl ⟨a, b⟩)
    obtain ⟨r₁, h₁, j⟩ := h'.cut nd all ok' st tt fun u a b => c' u (Or.inl ⟨a, b⟩)
    rw [meet] at j
    have e := h₀.ends all
    refine (i _).trans ?_
    refine (hop_hop nd all e (ok t') (c t' at_t') z).trans ?_
    refine (hop_hop nd all e (ok' t) (c' t at_t) z).symm.trans ?_
    refine (hop_swap nd all e (ok t) (ok' t) (c t at_t) (c' t at_t) vt vt' _).trans ?_
    exact (l r₀ r₁ h₀ h₁ _).trans (j z).symm
  · have e := h.ends all
    have e' := h'.ends all
    rw [meet] at e'
    have g := h.go v₀ tt fun u a b => c u (Or.inr ⟨a, b⟩)
    have g' := h'.go v₀ tt fun u a b => c' u (Or.inr ⟨a, b⟩)
    have k := l _ _ g g' (hop axes (path' t) v₀ (path' t') ++ z)
    have swap := hop_swap nd all (e.hop (v := v₀) (b := path t) all) (ok t) (ok' t) vt vt'
      (c t at_t) (c' t at_t) (hop axes (path' t) v₀ (path' t') ++ z)
    have k := swap.symm.trans k
    simp only [List.append_assoc] at k
    have a := hop_hop (c := path' t) nd all e (ok t) (c t at_t)
      (hop axes (path' t) v₀ (path' t') ++ z)
    have b := hop_hop (c := path' t') nd all e (ok' t) (c' t at_t) z
    have d := hop_hop (c := path' t') nd all e' (ok' t) (c' t at_t) z
    have f := hop_self nd all e' (ok' t') (c' t' at_t') z
    exact (b.symm.trans a.symm).trans (k.trans (d.trans f))

/-- **Traces do not change when a motion is deformed.** A film is a family of motions that depends
continuously on a number. All its motions start together at the time `a` and end together at the
time `b`. Then the traces of any two of them are the same route, up to triangles and squares. -/
theorem trace_film {parts : List P} (allp : ∀ p, p ∈ parts) (nd : axes.Nodup)
    (all : ∀ x, x ∈ axes) {film : T → T → P → A → T}
    (cont : ∀ p x, Continuous₂ fun s t => film s t p x) (ok : ∀ s t, Legal R (film s t))
    (still : ∀ p, ¬ M p → ∀ s t s' t', film s t p = film s' t' p) {a b : T} (ab : le a b)
    (start : ∀ s s', film s a = film s' a) (finish : ∀ s s', film s b = film s' b) {s s' : T}
    {r r' : List (P → A → Int)} (h : Trace M axes (film s) a b r)
    (h' : Trace M axes (film s') a b r') :
    Same R M (wholes (film s a) :: r) (wholes (film s a) :: r') := by
  have slice : ∀ s p x, Continuous fun t => film s t p x := fun s p x t u => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, _, l, r, i, j, q⟩ := (cont p x s t u).1 h
      exact ⟨l, r, j.1, j.2, fun w c d => q s w i.1 i.2 c d⟩
    · obtain ⟨_, _, l, r, i, j, q⟩ := (cont p x s t u).2 h
      exact ⟨l, r, j.1, j.2, fun w c d => q s w i.1 i.2 c d⟩
  have base : ∀ s w, Level R M axes (film s) (film w) a a (wholes (film s a)) := fun s w => by
    refine ⟨corner_wholes M _, by rw [start s w]; exact corner_wholes M _, fun r r' h h' z => ?_⟩
    have i := h.unique nd all (ok s) .start (hop axes (film s a) (wholes (film s a)) (film s a) ++ z)
    have j := h'.unique nd all (ok w) .start z
    rw [start w s] at j ⊢
    exact (i.trans (hop_self nd all (r := []) ⟨[], rfl⟩ (ok s a) (corner_wholes M _) z)).trans j.symm
  -- Neighbouring motions have the same traces.
  have near : ∀ s, Around s fun w => ∀ r r', Trace M axes (film s) a b r →
      Trace M axes (film w) a b r' → Same R M (wholes (film s a) :: r) (wholes (film s a) :: r') := by
    intro s
    have tube : ∃ v, Around s fun w => Level R M axes (film s) (film w) a b v := by
      refine never_changes (C := fun t => le a t → ∃ v, Around s fun w =>
        Level R M axes (film s) (film w) a t v) (fun t => ?_) (s := a) (fun _ => ?_) ab
      · obtain ⟨l, r, l', r', hs, ht, q⟩ := close_corner allp all cont still s t
        have go : ∀ {x y}, le a x → (∀ u, Mid x y u → lt l' u ∧ lt u r') →
            (∃ v, Around s fun w => Level R M axes (film s) (film w) a x v) →
            ∃ v, Around s fun w => Level R M axes (film s) (film w) a y v := by
          rintro x y ax i ⟨v, k⟩
          have box : Around s fun w => lt l w ∧ lt w r := ⟨l, r, hs.1, hs.2, fun w c d => ⟨c, d⟩⟩
          refine ⟨wholes (film s t), (k.and box).mono fun w k => ?_⟩
          exact k.1.carry nd all (ok s) (ok w) (start w s) ax
            (fun u m => q s u hs.1 hs.2 (i u m).1 (i u m).2)
            fun u m => q w u k.2.1 k.2.2 (i u m).1 (i u m).2
        have first : ∃ v, Around s fun w => Level R M axes (film s) (film w) a a v :=
          ⟨_, _, _, shift_down s, shift_up s, fun w _ _ => base s w⟩
        refine ⟨l', r', ht.1, ht.2, fun w lw wr => ⟨fun k at' => ?_, fun k aw => ?_⟩⟩
        · have i : ∀ u, Mid t w u → lt l' u ∧ lt u r' := fun u m => m.elim
            (fun m => ⟨lt_of_lt_le ht.1 m.1, lt_of_le_lt m.2 wr⟩)
            fun m => ⟨lt_of_lt_le lw m.1, lt_of_le_lt m.2 ht.2⟩
          by_cases aw : le a w
          · exact go aw (fun u m => i u m.symm) (k aw)
          · have wa := le_of_lt aw
            exact go (le_self a) (fun u m => m.elim
              (fun m => i u (Or.inr ⟨le_trans wa m.1, m.2⟩))
              fun m => i u (Or.inr ⟨le_trans wa (le_trans at' m.1),
                le_trans m.2 at'⟩)) first
        · have i : ∀ u, Mid t w u → lt l' u ∧ lt u r' := fun u m => m.elim
            (fun m => ⟨lt_of_lt_le ht.1 m.1, lt_of_le_lt m.2 wr⟩)
            fun m => ⟨lt_of_lt_le lw m.1, lt_of_le_lt m.2 ht.2⟩
          by_cases at' : le a t
          · exact go at' i (k at')
          · have ta := le_of_lt at'
            exact go (le_self a) (fun u m => m.elim
              (fun m => i u (Or.inl ⟨le_trans ta m.1, m.2⟩))
              fun m => i u (Or.inl ⟨le_trans ta (le_trans aw m.1),
                le_trans m.2 aw⟩)) first
      · exact ⟨_, _, _, shift_down s, shift_up s, fun w _ _ => base s w⟩
    obtain ⟨v, k⟩ := tube
    refine k.mono fun w k r r' h h' => ?_
    have i := k.2.2 r r' h h' []
    have j := hop_self nd all (h.ends all) (ok s b) k.1 []
    rw [finish w s] at i
    simpa using j.symm.trans i
  have any := never_changes (C := fun w => ∀ r₁, Trace M axes (film w) a b r₁ →
      Same R M (wholes (film s a) :: r) (wholes (film s a) :: r₁)) (fun t => (near t).mono
    fun w k => ⟨fun i r₁ h₁ => ?_, fun i r₁ h₁ => ?_⟩) (s := s) (fun r₁ h₁ => by
      simpa using h.unique nd all (ok s) h₁ []) (e := s')
  · exact any r' h'
  · obtain ⟨r₂, h₂⟩ := trace_exists allp nd all (slice w) (ok w)
      (fun p np t t' => still p np w t w t') ab
    have := (k r₁ r₂ h₁ h₂).symm
    rw [start t s] at this
    exact (i r₂ h₂).trans this
  · obtain ⟨r₂, h₂⟩ := trace_exists allp nd all (slice t) (ok t)
      (fun p np t' t'' => still p np t t' t t'') ab
    have := k r₂ r₁ h₂ h₁
    rw [start t s] at this
    exact (i r₂ h₂).trans this

/-! ### Motions that run through whole steps -/

theorem Trace.append {path : T → P → A → T} {s t t' : T} {r r' : List (P → A → Int)}
    (h : Trace M axes path s t r) (h' : Trace M axes path t t' r') :
    Trace M axes path s t' (r ++ r') := by
  induction h' with
  | start => rwa [List.append_nil]
  | go v _ i c ih =>
    rw [← List.append_assoc]
    exact ih.go v i c

/-- As long as a motion stays inside one product of simplices, its trace is the direct route from
the start to the end. -/
theorem Trace.direct (nd : axes.Nodup) (all : ∀ x, x ∈ axes) {F : (P → A → Int) → Prop}
    (f : Flock R M F) {path : T → P → A → T} {s t : T} {r : List (P → A → Int)}
    (h : Trace M axes path s t r) (inside : ∀ u, le s u → le u t → ∀ v, Corner M (path u) v → F v)
    (w : List (P → A → Int)) : Same R M (wholes (path s) :: (r ++ w))
      (wholes (path s) :: (turn (wholes (path s)) (wholes (path t)) axes ++ w)) := by
  have any : ∀ c d : P → A → Int, Agree axes c d := fun _ _ _ x m => absurd (all x) m
  induction h generalizing w with
  | start => exact (turn_self (R := R) (M := M) _ axes [] w).symm
  | @go t t' r v h i c ih =>
    have st := h.after
    have i₀ := inside s (le_self _) (le_trans st i) _ (corner_wholes M _)
    have i₁ := inside t st i _ (corner_wholes M _)
    have i₂ := inside t st i _ (c t (le_self _) i)
    have i₃ := inside t' (le_trans st i) (le_self _) _ (corner_wholes M _)
    have a := ih (fun u a b => inside u a (le_trans b i)) (hop axes (path t) v (path t') ++ w)
    have b := turn_turn f axes nd i₀ i₁ i₂ (any _ _) (any _ _) [] (turn v (wholes (path t')) axes ++ w)
    have d := turn_turn f axes nd i₀ i₂ i₃ (any _ _) (any _ _) [] w
    simp only [hop, List.append_assoc, List.nil_append] at a b d ⊢
    exact a.trans (b.trans d)

/-- The direct route along one step is the step. -/
theorem turn_step {c d : P → A → Int} {x : A} (off : ∀ p y, y ≠ x → d p y = c p y) :
    ∀ l : List A, x ∈ l → ∀ u w, Same R M (u ++ c :: (turn c d l ++ w)) (u ++ c :: d :: w)
  | y :: l, m, u, w => by
    show Same R M (u ++ c :: put c d y :: (turn (put c d y) d l ++ w)) _
    by_cases yx : y = x
    · have e : put c d y = d := by
        funext p z
        by_cases zy : z = y
        · rw [zy, put_at]
        · rw [put_off _ _ zy, off p z (yx ▸ zy)]
      rw [e]
      simpa using turn_self (R := R) (M := M) d l (u ++ [c]) w
    · have e : put c d y = c := by
        funext p z
        by_cases zy : z = y
        · rw [zy, put_at, off p y yx]
        · rw [put_off _ _ zy]
      rw [e]
      exact (Same.rest u c _).trans
        (turn_step off l ((List.mem_cons.1 m).resolve_left (Ne.symm yx)) u w)

/-- The motion runs through the whole arrangements of the list, one whole step after the other.
During a step from `c` to `d` every arrangement lies on the edge from `c` to `d`: its cell has no
other corners. The start is left out of the list. -/
inductive Follows (R : Rules P A) (M : P → Prop) (path : T → P → A → T) (s : T) :
    T → List (P → A → Int) → Prop
  | start : Follows R M path s s []
  | go {t t' l c d x} : Follows R M path s t l → le t t' → wholes (path t) = c →
      wholes (path t') = d → Along M x c d → Shared R [c, d] →
      (∀ u, le t u → le u t' → ∀ v, Corner M (path u) v → v = c ∨ v = d) →
      Follows R M path s t' (l ++ [d])

theorem edge_flock {c d : P → A → Int} {x : A} (a : Along M x c d) (sh : Shared R [c, d]) :
    Flock R M fun v => v = c ∨ v = d where
  mix := by
    have off : ∀ y, y ≠ x → ∀ p, d p y = c p y := fun y yx p => a.1 p y yx
    have one : ∀ y, put c d y = c ∨ put c d y = d := by
      intro y
      by_cases yx : y = x
      · refine Or.inr (funext fun p => funext fun z => ?_)
        by_cases zy : z = y
        · rw [zy, put_at]
        · rw [put_off _ _ zy, off z (yx ▸ zy)]
      · refine Or.inl (funext fun p => funext fun z => ?_)
        by_cases zy : z = y
        · rw [zy, put_at, off y yx]
        · rw [put_off _ _ zy]
    have two : ∀ y, put d c y = c ∨ put d c y = d := by
      intro y
      by_cases yx : y = x
      · refine Or.inl (funext fun p => funext fun z => ?_)
        by_cases zy : z = y
        · rw [zy, put_at]
        · rw [put_off _ _ zy, off z (yx ▸ zy)]
      · refine Or.inr (funext fun p => funext fun z => ?_)
        by_cases zy : z = y
        · rw [zy, put_at, off y yx]
        · rw [put_off _ _ zy]
    have idle : ∀ (e : P → A → Int) y, put e e y = e := fun e y =>
      funext fun p => funext fun z => ite_self _
    rintro _ _ y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (idle _ y)
    · exact one y
    · exact two y
    · exact Or.inr (idle _ y)
  pair := by
    have b : ∀ y, Beside y c d := fun y => by
      by_cases yx : y = x
      · exact yx ▸ a.2.1
      · exact .same fun p => a.1 p y yx
    rintro _ _ y (rfl | rfl) (rfl | rfl)
    · exact .same fun _ => rfl
    · exact b y
    · exact (b y).symm
    · exact .same fun _ => rfl
  still := by
    rintro _ _ p (rfl | rfl) (rfl | rfl) np
    · rfl
    · exact a.2.2 p np
    · exact (a.2.2 p np).symm
    · rfl
  shared := fun D hD => let ⟨b, hb, h⟩ := sh D hD
    ⟨b, hb, fun v hv => h v (by simpa using hv)⟩

/-- The trace of a motion that runs through whole steps is the list of these steps. -/
theorem Follows.trace {parts : List P} (allp : ∀ p, p ∈ parts) (nd : axes.Nodup)
    (all : ∀ x, x ∈ axes) {path : T → P → A → T} (cont : ∀ p x, Continuous fun t => path t p x)
    (ok : ∀ t, Legal R (path t)) (still : ∀ p, ¬ M p → ∀ t t', path t p = path t' p) {s t : T}
    {l : List (P → A → Int)} (h : Follows R M path s t l) : ∃ r, Trace M axes path s t r ∧
      ∀ w, Same R M (wholes (path s) :: (r ++ w)) (wholes (path s) :: (l ++ w)) := by
  induction h with
  | start => exact ⟨[], .start, fun _ => .refl _⟩
  | @go t t' l c d x _ i hc hd a sh on ih =>
    obtain ⟨r, hr, e⟩ := ih
    obtain ⟨r', hr'⟩ := trace_exists allp nd all cont ok still i
    refine ⟨_, hr.append hr', fun w => ?_⟩
    obtain ⟨v, hv⟩ := hr.ends all
    have j := hr'.direct nd all (edge_flock a sh) on w
    have k := turn_step (R := R) (M := M) a.1 axes (all x) [] w
    have j := (j.trans (by rw [hc, hd]; exact k)).inside v []
    have e := e (d :: w)
    rw [List.append_assoc, List.append_assoc]
    refine Same.trans ?_ e
    rw [← List.cons_append, ← List.cons_append, hv]
    simpa [hc] using j

/-- **Whole steps keep the loops.** Two motions run through whole steps, from a common start to a
common end. If one can be deformed into the other with the ends held still, then the two lists of
steps differ by rests, triangles and squares only. -/
theorem loops_kept {parts : List P} (allp : ∀ p, p ∈ parts) (nd : axes.Nodup)
    (all : ∀ x, x ∈ axes) {film : T → T → P → A → T}
    (cont : ∀ p x, Continuous₂ fun s t => film s t p x) (ok : ∀ s t, Legal R (film s t))
    (still : ∀ p, ¬ M p → ∀ s t s' t', film s t p = film s' t' p) {a b : T} (ab : le a b)
    (start : ∀ s s', film s a = film s' a) (finish : ∀ s s', film s b = film s' b) {s s' : T}
    {l l' : List (P → A → Int)} (h : Follows R M (film s) a b l)
    (h' : Follows R M (film s') a b l') :
    Same R M (wholes (film s a) :: l) (wholes (film s a) :: l') := by
  have slice : ∀ s p x, Continuous fun t => film s t p x := fun s p x t u => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, _, l, r, i, j, q⟩ := (cont p x s t u).1 h
      exact ⟨l, r, j.1, j.2, fun w c d => q s w i.1 i.2 c d⟩
    · obtain ⟨_, _, l, r, i, j, q⟩ := (cont p x s t u).2 h
      exact ⟨l, r, j.1, j.2, fun w c d => q s w i.1 i.2 c d⟩
  obtain ⟨r, hr, e⟩ := h.trace allp nd all (slice s) (ok s) fun p np t t' => still p np s t s t'
  obtain ⟨r', hr', e'⟩ := h'.trace allp nd all (slice s') (ok s') fun p np t t' =>
    still p np s' t s' t'
  have t := trace_film allp nd all cont ok still ab start finish hr hr'
  have e := e []
  have e' := e' []
  rw [start s' s] at e'
  simp only [List.append_nil] at e e'
  exact e.symm.trans (t.trans e')

end films

/-- While a group slides by one cell, every arrangement lies on the edge between the two whole
arrangements. So the motions that `GridMotion.step_slides` builds run through whole steps. -/
theorem slide_on_edge [Continuum T] {M : P → Prop} {c d : P → A → Int} {S : P → Prop} {x : A}
    {e : Int} (unit : e = 1 ∨ e = -1) (go : ∀ p, S p → d p x = c p x + e)
    (rest : ∀ p y, (S p → y ≠ x) → d p y = c p y) {t : T} (on : Between e t) {v : P → A → Int}
    (h : Corner M (slide c S x t) v) : v = c ∨ v = d := by
  obtain ⟨bonds, near, _⟩ := h
  have idle : ∀ p y, ¬ (S p ∧ y = x) → v p y = c p y := by
    intro p y n
    have e : slide c S x t p y = mark (c p y) := if_neg n
    have := near p y
    rw [e, whole_mark] at this
    exact this.resolve_right fun k => k.1 (le_self _)
  have same : ∀ p q, S p → S q → v p x - c p x = v q x - c q x := by
    have one : ∀ p q, S p → S q → v p x + (c q x - c p x) ≤ v q x := by
      intro p q sp sq
      refine bonds ⟨p, q, x, _⟩ ?_
      show le (shift (slide c S x t p x) (c q x - c p x)) (slide c S x t q x)
      unfold slide
      rw [if_pos ⟨sp, rfl⟩, if_pos ⟨sq, rfl⟩, shift_shift]
      exact shift_le _ (by omega)
    intro p q sp sq
    have := one p q sp sq
    have := one q p sq sp
    omega
  have each : ∀ p, S p → v p x = c p x ∨ v p x = c p x + e := by
    intro p sp
    have i : slide c S x t p x = shift t (c p x) := if_pos ⟨sp, rfl⟩
    have n := near p x
    rw [i, whole_shift] at n
    have z : whole (mark e : T) = e := whole_mark _
    have high : ∀ k : Int, le t (mark k) → whole t = k → ¬ ¬ le (shift t (c p x))
        (mark (k + c p x)) := by
      intro k a _ b
      refine b ?_
      have := shift_mono (c p x) a
      rwa [shift_mark] at this
    rcases on with ⟨a, b⟩ | ⟨a, b⟩
    · have wa := whole_mono a
      have wb := whole_mono b
      rw [whole_zero] at wa
      rw [z] at wb
      rcases unit with rfl | rfl
      · by_cases k : whole t = 1
        · rcases n with n | ⟨n, _⟩
          · omega
          · exact absurd (by rwa [k] at n) (high 1 b k)
        · omega
      · omega
    · have wa := whole_mono a
      have wb := whole_mono b
      rw [z] at wa
      rw [whole_zero] at wb
      rcases unit with rfl | rfl
      · omega
      · by_cases k : whole t = 0
        · rcases n with n | ⟨n, _⟩
          · omega
          · exact absurd (by rwa [k] at n) (high 0 (by rwa [mark_zero]) k)
        · omega
  by_cases some : ∃ p, S p ∧ v p x = d p x
  · obtain ⟨p, sp, hp⟩ := some
    refine Or.inr (funext fun q => funext fun y => ?_)
    by_cases k : S q ∧ y = x
    · obtain ⟨sq, rfl⟩ := k
      have := same p q sp sq
      have := go p sp
      have := go q sq
      omega
    · rw [idle q y k, rest q y fun s yx => k ⟨s, yx⟩]
  · refine Or.inl (funext fun q => funext fun y => ?_)
    by_cases k : S q ∧ y = x
    · obtain ⟨sq, rfl⟩ := k
      exact (each q sq).resolve_right fun m => some ⟨q, sq, by rw [m, go q sq]⟩
    · exact idle q y k

/-! ### The same pieces with and without play -/

/-- **Play changes no piece.** Choose any set of bonds, finite or not. Loosen each of them by `r`
units, where a cell is `N` units wide. If one gap for every moving part and one more add up to less
than a cell, then some arrangement meets all loosened bonds exactly when some whole arrangement
meets all bonds without play. Parts that cannot move sit at whole places. So the convex pieces of
the legal arrangements meet in the same way with and without play. -/
theorem play_piece [Continuum T] {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N)
    {B : Bond P A → Prop} {g : P → A → Int} :
    (∃ a : P → A → T, (∀ p, ¬ M p → a p = cells N g p) ∧
      ∀ b, B b → (⟨b.back, b.front, b.axis, N * b.gap - r⟩ : Bond P A).Holds a) ↔
    ∃ h : P → A → Int, (∀ p, ¬ M p → h p = g p) ∧ ∀ b, B b → b.Holds h := by
  have pos : 0 < N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  constructor
  · rintro ⟨a, seat, h⟩
    obtain ⟨s, c⟩ := clear_exists cover nonneg small seat
    exact ⟨snap N s a, fun p np => snap_cells nonneg c (seat p np), fun b hb =>
      snap_holds pos c (h b hb)⟩
  · rintro ⟨h, seat, k⟩
    refine ⟨cells N h, fun p np => ?_, fun b hb => ?_⟩
    · funext x
      show mark _ = mark _
      rw [seat p np]
    · show le (shift (mark (N * h b.back b.axis)) (N * b.gap - r)) (mark (N * h b.front b.axis))
      rw [shift_mark]
      refine mark_le ?_
      have i : h b.back b.axis + b.gap ≤ h b.front b.axis := k b hb
      have := Int.mul_le_mul_of_nonneg_left i (by omega : 0 ≤ N)
      rw [Int.mul_add] at this
      omega

/-- If all corners of the cell of `a` belong to a list whose arrangements share a bond for every
demand, then `a` is legal. So triangles and squares are filled by legal arrangements. -/
theorem cell_filled [Continuum T] {R : Rules P A} {M : P → Prop} {a : P → A → T}
    (seat : ∀ p, ¬ M p → ∀ x, le (a p x) (mark (whole (a p x)))) {l : List (P → A → Int)}
    (sh : Shared R l) (h : ∀ v, Corner M a v → v ∈ l) : Legal R a := fun D hD =>
  let ⟨b, hb, k⟩ := sh D hD
  ⟨b, hb, (holds_iff_corners seat).2 fun v c => k v (h v c)⟩

end StepCells

#print axioms StepCells.corner_flock
#print axioms StepCells.holds_iff_corners
#print axioms StepCells.legal_iff_corners
#print axioms StepCells.triangle_shared
#print axioms StepCells.square_shared
#print axioms StepCells.cell_filled
#print axioms StepCells.trace_exists
#print axioms StepCells.Trace.unique
#print axioms StepCells.trace_film
#print axioms StepCells.loops_kept
#print axioms StepCells.slide_on_edge
#print axioms StepCells.play_piece
