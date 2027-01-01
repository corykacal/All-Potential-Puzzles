prelude
import Init

/-!
One travel meter cannot report the distances of a filled square.
This is the finite form of Theorem 3 in research/unified/unreviewed/A1.md.

A machine has a region of poses. A meter shows one number for every pose,
like the height of a float. The travel of a motion is the total up and down
movement of that number. D x y is the least travel of any motion from x
to y. We say that the region has no hole if every closed motion can be
shrunk to a point and any two poses are joined by a motion.

What is proved.
1. If the region has no hole, then for any four poses x, y, z and w
   D x z + D y w <= max (D x y + D z w) (D y z + D x w).
   See `four_point`.
2. Take two commands that commute, each used at most once. Their four
   states are the corners of a square. The word distance is 1 along each
   side and 2 along each diagonal. If the region has no hole, no single
   meter reports these distances. Changing the scale does not help, and
   neither does rounding.
   See `diagonal_le_side`, `square_no_meter` and `square_no_scale`.
3. The same holds for the corners of a filled polygon with four or more
   sides. See `polygon_no_scale`, `polygon_no_readout`, `polygon_no_meter`
   and `filled_polygon_no_meter`.
4. Two meters are enough for the filled square if their travels are added.
   See `one_meter_fails` and `two_meters`.
5. The result can fail when the region has a hole. Around a hole one meter
   can report every distance of a polygon, doubled.
   See `hole_breaks_four_point`, `square_with_hole` and `hole_meter`.

Why it is true. Put two poses on one shelf if a motion with no travel joins
them. A filled triangle meets at most two shelves. So if the region has no
hole, all motions between two poses leave the same trail of shelves, once
steps forth and back are removed. See `run_unique`. It helps to picture the
shelves as a tree. Lean does not state that they form a tree. It proves the
inequality directly from the trails.

What is not covered.
Lean sees the region as vertices, edges and filled triangles. A motion is a
walk along edges. A reading is an integer that changes by at most one along
each edge. Outside Lean, any rational piecewise linear reading on a finite
rational complex gets this form after cutting along level sets and
rescaling. That step is not checked here.
Lean does not check that the region of a real machine has no hole. That has
to be shown for each machine.
The theorem is about the total travel of one reading. It does not exclude a
single number of another kind, such as a count of events.
-/

namespace ScalarMeter

universe u

/-- A triangulated region. The vertices are poses. `Adj a b` says that an
edge joins a and b. `Tri a b c` says that the triangle a b c is filled. -/
structure Region (V : Type u) where
  Adj : V → V → Prop
  Tri : V → V → V → Prop
  symm : ∀ {a b}, Adj a b → Adj b a
  first : ∀ {a b c}, Tri a b c → Adj a b
  second : ∀ {a b c}, Tri a b c → Adj b c
  third : ∀ {a b c}, Tri a b c → Adj a c

/-- A walk is a sequence of adjacent vertices. -/
inductive Walk {V : Type u} (R : Region V) : V → V → Type u
  | stay (a : V) : Walk R a a
  | step {a b c : V} (h : R.Adj a b) (p : Walk R b c) : Walk R a c

variable {V : Type u} {R : Region V} {f : V → Int} {a b c d x y z w : V}

/-- The total up and down movement of the reading f along a walk. -/
def travel (f : V → Int) : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => (f a - f b).natAbs + travel f p

/-- Deformation of walks with fixed ends. A backtrack a b a may be
inserted or deleted, and a b c may be pushed across a filled triangle
to a c. Both moves may be made anywhere along a walk. -/
inductive Deform : {a b : V} → Walk R a b → Walk R a b → Prop
  | refl {a b : V} (p : Walk R a b) : Deform p p
  | symm {a b : V} {p q : Walk R a b} : Deform p q → Deform q p
  | trans {a b : V} {p q r : Walk R a b} :
      Deform p q → Deform q r → Deform p r
  | later {a b c : V} (h : R.Adj a b) {p q : Walk R b c} :
      Deform p q → Deform (.step h p) (.step h q)
  | backtrack {a b c : V} (h : R.Adj a b) (p : Walk R a c) :
      Deform (.step h (.step (R.symm h) p)) p
  | push {a b c d : V} (t : R.Tri a b c) (p : Walk R c d) :
      Deform (.step (R.first t) (.step (R.second t) p)) (.step (R.third t) p)

/-- Any two vertices are joined by a walk, and every closed walk deforms
to the walk that stays where it is. -/
structure SimplyConnected (R : Region V) : Prop where
  joined : ∀ a b, Nonempty (Walk R a b)
  contract : ∀ (a : V) (p : Walk R a a), Deform p (.stay a)

/-- The reading changes by at most one along each edge. -/
def Slow (R : Region V) (f : V → Int) : Prop :=
  ∀ a b, R.Adj a b → (f a - f b).natAbs ≤ 1

/-- Every filled triangle has two corners with the same reading. -/
def Layered (R : Region V) (f : V → Int) : Prop :=
  ∀ a b c, R.Tri a b c → f a = f b ∨ f b = f c ∨ f a = f c

theorem Slow.layered (slow : Slow R f) : Layered R f := by
  intro a b c t
  have h1 := slow a b (R.first t)
  have h2 := slow b c (R.second t)
  have h3 := slow a c (R.third t)
  omega

/-! ### Least travel -/

theorem least_exists (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, lt, hk⟩ := h
      exact ih k lt hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      apply Nat.le_of_not_lt
      intro lt
      exact h ⟨k, lt, hk⟩

open Classical in
/-- The least travel over all walks from x to y. If no walk joins x and
y the value is 0 by convention. Connected regions never use that case. -/
noncomputable def D (R : Region V) (f : V → Int) (x y : V) : Nat :=
  if h : ∃ m, (∃ p : Walk R x y, travel f p = m) ∧
      ∀ q : Walk R x y, m ≤ travel f q
  then Classical.choose h else 0

theorem D_spec (p : Walk R x y) :
    (∃ q : Walk R x y, travel f q = D R f x y) ∧
      ∀ q : Walk R x y, D R f x y ≤ travel f q := by
  have h : ∃ m, (∃ p : Walk R x y, travel f p = m) ∧
      ∀ q : Walk R x y, m ≤ travel f q := by
    obtain ⟨m, hm, low⟩ :=
      least_exists (fun m => ∃ p : Walk R x y, travel f p = m) _ ⟨p, rfl⟩
    exact ⟨m, hm, fun q => low _ ⟨q, rfl⟩⟩
  have e : D R f x y = Classical.choose h := by
    unfold D
    rw [dif_pos h]
  rw [e]
  exact Classical.choose_spec h

theorem D_le (p : Walk R x y) : D R f x y ≤ travel f p :=
  (D_spec p).2 p

theorem D_attained (sc : SimplyConnected R) (x y : V) :
    ∃ p : Walk R x y, travel f p = D R f x y := by
  obtain ⟨p⟩ := sc.joined x y
  exact (D_spec p).1

/-! ### Joining and reversing walks -/

def Walk.append : {a b c : V} → Walk R a b → Walk R b c → Walk R a c
  | _, _, _, .stay _, q => q
  | _, _, _, .step h p, q => .step h (p.append q)

def Walk.back : {a b : V} → Walk R a b → Walk R b a
  | _, _, .stay a => .stay a
  | _, _, .step h p => p.back.append (.step (R.symm h) (.stay _))

theorem travel_append (p : Walk R a b) (q : Walk R b c) :
    travel f (p.append q) = travel f p + travel f q := by
  induction p with
  | stay _ => simp [Walk.append, travel]
  | step _ p ih => simp [Walk.append, travel, ih, Nat.add_assoc]

theorem travel_back (p : Walk R a b) : travel f p.back = travel f p := by
  induction p with
  | stay _ => rfl
  | @step a b c h p ih =>
    simp only [Walk.back, travel_append, travel, ih]
    omega

theorem D_symm (sc : SimplyConnected R) (x y : V) :
    D R f x y = D R f y x := by
  obtain ⟨p, hp⟩ := D_attained (f := f) sc x y
  obtain ⟨q, hq⟩ := D_attained (f := f) sc y x
  have h1 := D_le (f := f) p.back
  have h2 := D_le (f := f) q.back
  rw [travel_back] at h1 h2
  omega

/-! ### Shelves

Two vertices are on one shelf if a walk with no travel joins them. -/

def Joined (R : Region V) (f : V → Int) (a b : V) : Prop :=
  ∃ p : Walk R a b, travel f p = 0

theorem Walk.level (p : Walk R a b) (h : travel f p = 0) : f a = f b := by
  induction p with
  | stay _ => rfl
  | @step a b c _ p ih =>
    simp only [travel] at h
    have := ih (by omega)
    omega

def shelves (R : Region V) (f : V → Int) : Setoid V where
  r := Joined R f
  iseqv :=
    { refl := fun a => ⟨.stay a, rfl⟩
      symm := fun ⟨p, h⟩ => ⟨p.back, by rw [travel_back, h]⟩
      trans := fun ⟨p, h⟩ ⟨q, k⟩ =>
        ⟨p.append q, by rw [travel_append, h, k]⟩ }

abbrev Shelf (R : Region V) (f : V → Int) := Quotient (shelves R f)

def shelf (R : Region V) (f : V → Int) (a : V) : Shelf R f :=
  Quotient.mk (shelves R f) a

def height (q : Shelf R f) : Int :=
  Quotient.lift (s := shelves R f) f (fun _ _ ⟨p, h⟩ => p.level h) q

theorem height_shelf (a : V) : height (shelf R f a) = f a := rfl

theorem shelf_eq (h : shelf R f a = shelf R f b) : Joined R f a b :=
  Quotient.exact (s := shelves R f) h

/-- Adjacent vertices with the same reading are on one shelf. -/
theorem shelf_of_edge (h : R.Adj a b) (e : f a = f b) :
    shelf R f a = shelf R f b := by
  apply Quotient.sound (s := shelves R f)
  refine ⟨.step h (.stay b), ?_⟩
  simp only [travel]
  omega

/-- Two shelves are linked if an edge of the region joins them. -/
def Link (q r : Shelf R f) : Prop :=
  ∃ a b, shelf R f a = q ∧ shelf R f b = r ∧ R.Adj a b

/-! ### Trails

A trail lists shelves, the current one first. Moving to a new shelf adds
it. Moving back to the shelf just left removes the last entry instead. -/

open Classical in
noncomputable def move (q : Shelf R f) : List (Shelf R f) → List (Shelf R f)
  | [] => [q]
  | r :: t =>
    if q = r then r :: t else if t.head? = some q then t else q :: r :: t

/-- Neighbours in a tidy trail are linked and different, and the trail
never turns straight back. -/
def Tidy : List (Shelf R f) → Prop
  | [] => False
  | [_] => True
  | q :: r :: t => q ≠ r ∧ Link q r ∧ t.head? ≠ some q ∧ Tidy (r :: t)

theorem move_same (q : Shelf R f) (t : List (Shelf R f)) :
    move q (q :: t) = q :: t := by
  simp [move]

/-- Moving along an edge keeps the trail tidy and puts the new shelf on top. -/
theorem move_tidy {t : List (Shelf R f)} (tidy : Tidy (shelf R f a :: t))
    (h : R.Adj a b) :
    ∃ t', move (shelf R f b) (shelf R f a :: t) = shelf R f b :: t' ∧
      Tidy (shelf R f b :: t') := by
  by_cases e : shelf R f b = shelf R f a
  · refine ⟨t, ?_, ?_⟩
    · rw [e, move_same]
    · rw [e]
      exact tidy
  · by_cases k : t.head? = some (shelf R f b)
    · cases t with
      | nil => simp at k
      | cons r t' =>
        simp only [List.head?_cons, Option.some.injEq] at k
        subst k
        refine ⟨t', ?_, tidy.2.2.2⟩
        simp [move, e]
    · refine ⟨shelf R f a :: t, ?_, e, ⟨b, a, rfl, rfl, R.symm h⟩, k, tidy⟩
      simp [move, e, k]

/-- Moving away and straight back changes nothing. -/
theorem move_back {q : Shelf R f} {t : List (Shelf R f)}
    (tidy : Tidy (q :: t)) (r : Shelf R f) :
    move q (move r (q :: t)) = q :: t := by
  by_cases e : r = q
  · subst e
    rw [move_same, move_same]
  · by_cases k : t.head? = some r
    · cases t with
      | nil => simp at k
      | cons s t' =>
        simp only [List.head?_cons, Option.some.injEq] at k
        subst k
        have n : ¬ q = s := tidy.1
        have m : t'.head? ≠ some q := tidy.2.2.1
        simp [move, e, n, m]
    · have n : ¬ q = r := fun h => e h.symm
      simp [move, e, k, n]

/-- The trail after following a walk. -/
noncomputable def run : {a b : V} → List (Shelf R f) → Walk R a b →
    List (Shelf R f)
  | _, _, s, .stay _ => s
  | _, _, s, .step (b := b) _ p => run (move (shelf R f b) s) p

theorem run_append (p : Walk R a b) (q : Walk R b c) :
    ∀ s : List (Shelf R f), run s (p.append q) = run (run s p) q := by
  induction p with
  | stay _ => intro s; rfl
  | step _ _ ih => intro s; exact ih q _

theorem run_tidy (p : Walk R a b) :
    ∀ {t : List (Shelf R f)}, Tidy (shelf R f a :: t) →
      ∃ t', run (shelf R f a :: t) p = shelf R f b :: t' ∧
        Tidy (shelf R f b :: t') := by
  induction p with
  | stay _ => intro t tidy; exact ⟨t, rfl, tidy⟩
  | step h _ ih =>
    intro t tidy
    obtain ⟨t1, e1, tidy1⟩ := move_tidy tidy h
    obtain ⟨t2, e2, tidy2⟩ := ih tidy1
    refine ⟨t2, ?_, tidy2⟩
    simp only [run]
    rw [e1, e2]

/-- Walking a closed-up walk backwards undoes its effect on the trail. -/
theorem run_undo (p : Walk R a b) :
    ∀ {t : List (Shelf R f)}, Tidy (shelf R f b :: t) →
      run (run (shelf R f b :: t) p.back) p = shelf R f b :: t := by
  induction p with
  | stay _ => intro t _; rfl
  | step h p ih =>
    intro t tidy
    obtain ⟨t1, e1, tidy1⟩ := run_tidy p.back tidy
    have := ih tidy
    simp only [Walk.back, run_append, run]
    rw [e1] at this ⊢
    rw [move_back tidy1, this]

/-- Deforming a walk does not change the trail. This is where the filled
triangles are used. A filled triangle meets at most two shelves. -/
theorem run_deform (lay : Layered R f) {p q : Walk R a b} (h : Deform p q) :
    ∀ {t : List (Shelf R f)}, Tidy (shelf R f a :: t) →
      run (shelf R f a :: t) p = run (shelf R f a :: t) q := by
  induction h with
  | refl _ => intro t _; rfl
  | symm _ ih => intro t tidy; exact (ih tidy).symm
  | trans _ _ ih1 ih2 => intro t tidy; exact (ih1 tidy).trans (ih2 tidy)
  | later h _ ih =>
    intro t tidy
    obtain ⟨t1, e1, tidy1⟩ := move_tidy tidy h
    simp only [run]
    rw [e1]
    exact ih tidy1
  | backtrack _ _ =>
    intro t tidy
    simp only [run]
    rw [move_back tidy]
  | @push a b c d tri p =>
    intro t tidy
    simp only [run]
    congr 1
    rcases lay a b c tri with e | e | e
    · rw [← shelf_of_edge (R.first tri) e, move_same]
    · rw [← shelf_of_edge (R.second tri) e]
      obtain ⟨t1, e1, _⟩ := move_tidy tidy (R.first tri)
      rw [e1, move_same]
    · rw [← shelf_of_edge (R.third tri) e, move_back tidy, move_same]

/-- In a simply connected region the trail depends only on the two ends. -/
theorem run_unique (sc : SimplyConnected R) (lay : Layered R f)
    (p q : Walk R a b) :
    run [shelf R f a] p = run [shelf R f a] q := by
  have one : Tidy [shelf R f a] := trivial
  have closed := run_deform lay (sc.contract a (p.append q.back)) one
  rw [run_append] at closed
  obtain ⟨t, e, tidy⟩ := run_tidy p one
  have undo := run_undo q tidy
  rw [← e, closed] at undo
  exact undo.symm

/-! ### Trail length and least travel -/

/-- The travel needed to follow a trail from its first entry to its last. -/
def len : List (Shelf R f) → Nat
  | [] => 0
  | [_] => 0
  | q :: r :: t => (height q - height r).natAbs + len (r :: t)

/-- Lower bound. A walk turns the trail s into the trail t. It costs at
least the part of s and the part of t above some common end c. -/
theorem travel_lower (p : Walk R a b) :
    ∀ {t : List (Shelf R f)}, Tidy (shelf R f a :: t) →
      ∃ c, c ≠ [] ∧ c <:+ shelf R f a :: t ∧
        c <:+ run (shelf R f a :: t) p ∧
        len (shelf R f a :: t) + len (run (shelf R f a :: t) p)
          ≤ travel f p + 2 * len c := by
  induction p with
  | stay a =>
    intro t _
    refine ⟨shelf R f a :: t, by simp, List.suffix_refl _,
      List.suffix_refl _, ?_⟩
    simp only [run]
    omega
  | @step a b d h p ih =>
    intro t tidy
    obtain ⟨t1, e1, tidy1⟩ := move_tidy tidy h
    obtain ⟨c, some_c, old, new, low⟩ := ih tidy1
    simp only [run, travel]
    rw [e1]
    by_cases e : shelf R f b = shelf R f a
    · rw [e, move_same] at e1
      rw [← e] at e1
      rw [← e1] at old low new ⊢
      rw [e] at old low new ⊢
      exact ⟨c, some_c, old, new, by omega⟩
    · by_cases k : t.head? = some (shelf R f b)
      · cases t with
        | nil => simp at k
        | cons r t' =>
          simp only [List.head?_cons, Option.some.injEq] at k
          subst k
          have same : shelf R f b :: t' = shelf R f b :: t1 := by
            rw [← e1]
            simp [move, e]
          rw [same] at tidy ⊢
          refine ⟨c, some_c, old.trans (List.suffix_cons _ _), new, ?_⟩
          simp only [len, height_shelf]
          omega
      · have same : shelf R f b :: shelf R f a :: t = shelf R f b :: t1 := by
          rw [← e1]
          simp [move, e, k]
        rw [← same] at old new low ⊢
        simp only [len, height_shelf] at low
        rcases List.suffix_cons_iff.mp old with whole | inside
        · refine ⟨shelf R f a :: t, by simp, List.suffix_refl _, ?_, ?_⟩
          · rw [whole] at new
            exact (List.suffix_cons _ _).trans new
          · rw [whole] at low
            simp only [len, height_shelf] at low
            omega
        · exact ⟨c, some_c, inside, new, by omega⟩

/-- Upper bound. From the top of a tidy trail one can walk down to any
lower entry at the cost shown by the trail. -/
theorem descend : ∀ (s c : List (Shelf R f)), Tidy s → c <:+ s →
    ∀ a b : V, s.head? = some (shelf R f a) → c.head? = some (shelf R f b) →
      ∃ p : Walk R a b, travel f p + len c ≤ len s := by
  intro s
  induction s with
  | nil => intro c tidy; exact tidy.elim
  | cons q s ih =>
    intro c tidy suffix a b top low
    simp only [List.head?_cons, Option.some.injEq] at top
    subst top
    rcases List.suffix_cons_iff.mp suffix with whole | inside
    · subst whole
      simp only [List.head?_cons, Option.some.injEq] at low
      obtain ⟨p, hp⟩ := shelf_eq low
      exact ⟨p, by omega⟩
    · cases s with
      | nil =>
        rw [List.suffix_nil] at inside
        subst inside
        simp at low
      | cons r s =>
        obtain ⟨_, ⟨a', b', ea, eb, edge⟩, _, rest⟩ := tidy
        obtain ⟨p, hp⟩ := shelf_eq ea.symm
        obtain ⟨p', hp'⟩ := ih c rest inside b' b (by simp [eb]) low
        refine ⟨p.append (.step edge p'), ?_⟩
        rw [travel_append]
        simp only [travel, len]
        rw [← ea, ← eb]
        rw [← eb] at hp'
        simp only [height_shelf]
        omega

/-- Two trails with a common end c give a walk between their tops. -/
theorem D_upper {s t c : List (Shelf R f)}
    (ts : Tidy (shelf R f a :: s)) (tt : Tidy (shelf R f b :: t))
    (some_c : c ≠ []) (cs : c <:+ shelf R f a :: s)
    (ct : c <:+ shelf R f b :: t) :
    D R f a b + 2 * len c
      ≤ len (shelf R f a :: s) + len (shelf R f b :: t) := by
  cases c with
  | nil => exact absurd rfl some_c
  | cons q c =>
    obtain ⟨v, hv⟩ : ∃ v, shelf R f v = q := Quotient.exists_rep q
    obtain ⟨p, hp⟩ := descend _ _ ts cs a v rfl (by simp [hv])
    obtain ⟨p', hp'⟩ := descend _ _ tt ct b v rfl (by simp [hv])
    have := D_le (f := f) (p.append p'.back)
    rw [travel_append, travel_back] at this
    omega

/-! ### The four-point inequality -/

/-- The general form. It is enough that every filled triangle has two
corners with the same reading. Edges may change the reading by any amount. -/
theorem four_point_layered (sc : SimplyConnected R) (lay : Layered R f)
    (x y z w : V) :
    D R f x z + D R f y w
      ≤ max (D R f x y + D R f z w) (D R f y z + D R f x w) := by
  obtain ⟨xy, hxy⟩ := D_attained (f := f) sc x y
  obtain ⟨yz, hyz⟩ := D_attained (f := f) sc y z
  obtain ⟨zw, hzw⟩ := D_attained (f := f) sc z w
  obtain ⟨xw, hxw⟩ := D_attained (f := f) sc x w
  have one : Tidy [shelf R f x] := trivial
  -- the trails of y, z and w, all started at x
  obtain ⟨Y, eY, tY⟩ := run_tidy xy one
  obtain ⟨Z, eZ, tZ⟩ := run_tidy yz tY
  obtain ⟨W, eW, tW⟩ := run_tidy zw tZ
  have eW' : run [shelf R f x] xw = shelf R f w :: W := by
    rw [run_unique sc lay xw ((xy.append yz).append zw), run_append,
      run_append, eY, eZ, eW]
  have base : ∀ c : List (Shelf R f), c ≠ [] → c <:+ [shelf R f x] →
      c = [shelf R f x] := by
    intro c ne h
    rcases List.suffix_cons_iff.mp h with h | h
    · exact h
    · exact absurd (List.suffix_nil.mp h) ne
  have len0 : len [shelf R f x] = 0 := rfl
  obtain ⟨c1, n1, o1, _, l1⟩ := travel_lower xy one
  obtain ⟨c2, n2, o2, o2', l2⟩ := travel_lower yz tY
  obtain ⟨c3, n3, o3, o3', l3⟩ := travel_lower zw tZ
  obtain ⟨c4, n4, o4, _, l4⟩ := travel_lower xw one
  obtain ⟨c5, n5, o5, o5', _⟩ := travel_lower (xy.append yz) one
  rw [base c1 n1 o1, eY, len0] at l1
  rw [base c4 n4 o4, eW', len0] at l4
  rw [base c5 n5 o5, run_append, eY, eZ] at o5'
  rw [eZ] at o2' l2
  rw [eW] at o3' l3
  have up := D_upper one tZ (by simp) (List.suffix_refl _) o5'
  rw [len0] at up
  rcases List.suffix_or_suffix_of_suffix o2' o3 with h | h
  · have := D_upper tY tW n2 o2 (h.trans o3')
    omega
  · have := D_upper tY tW n3 (h.trans o2) o3'
    omega

/-- **Main theorem.** In a simply connected region the least travel of one
reading satisfies the four-point inequality. -/
theorem four_point (sc : SimplyConnected R) (slow : Slow R f)
    (x y z w : V) :
    D R f x z + D R f y w
      ≤ max (D R f x y + D R f z w) (D R f y z + D R f x w) :=
  four_point_layered sc slow.layered x y z w

/-! ### What one meter cannot report -/

/-- If four seats have equal sides and equal diagonals, then the
diagonals are no longer than the sides. -/
theorem diagonal_le_side (sc : SimplyConnected R) (slow : Slow R f)
    {p q : Nat} (xy : D R f x y = p) (yz : D R f y z = p)
    (zw : D R f z w = p) (wx : D R f w x = p)
    (xz : D R f x z = q) (yw : D R f y w = q) : q ≤ p := by
  have := four_point sc slow x y z w
  rw [D_symm sc x w] at this
  omega

/-- A change of scale that keeps strict order. -/
def Increasing (F : Nat → Nat) : Prop := ∀ a b, a < b → F a < F b

/-- A change of scale that never decreases. Rounding is an example. -/
def Nondecreasing (F : Nat → Nat) : Prop := ∀ a b, a ≤ b → F a ≤ F b

theorem Increasing.nondecreasing {F : Nat → Nat} (up : Increasing F) :
    Nondecreasing F := by
  intro a b h
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Nat.le_of_lt (up a b h)
  · rw [h]; exact Nat.le_refl _

theorem Nondecreasing.lt {F : Nat → Nat} (up : Nondecreasing F) {a b : Nat}
    (h : F a < F b) : a < b := by
  apply Nat.lt_of_not_le
  intro k
  have := up b a k
  omega

/-- A state of two one-use commands says which of them have been used. -/
abbrev State := Bool × Bool

/-- The number of commands in which two states differ. The commands
commute, so this is the word distance. It is 1 on the four sides of the
square of states and 2 on its two diagonals. -/
def apart (s t : State) : Nat :=
  (if s.1 = t.1 then 0 else 1) + (if s.2 = t.2 then 0 else 1)

/-- No scale on one meter reads off the distances 1,1,1,1,2,2 of a filled
square. Rounding the travel does not help. -/
theorem square_no_meter (sc : SimplyConnected R) (slow : Slow R f)
    (seat : State → V) {F : Nat → Nat} (up : Nondecreasing F) :
    ¬ ∀ s t, F (D R f (seat s) (seat t)) = apart s t := by
  intro h
  have key := four_point sc slow (seat (false, false)) (seat (true, false))
    (seat (true, true)) (seat (false, true))
  have side : ∀ s t s' t', apart s t = 1 → apart s' t' = 2 →
      D R f (seat s) (seat t) < D R f (seat s') (seat t') := by
    intro s t s' t' h1 h2
    apply up.lt
    rw [h, h, h1, h2]
    decide
  have h1 := side (false, false) (true, false) (false, false) (true, true) rfl rfl
  have h2 := side (true, true) (false, true) (true, false) (false, true) rfl rfl
  have h3 := side (true, false) (true, true) (false, false) (true, true) rfl rfl
  have h4 := side (false, false) (false, true) (true, false) (false, true) rfl rfl
  omega

/-- The same with the scale on the other side. The travel is not any
increasing function of the word distance. -/
theorem square_no_scale (sc : SimplyConnected R) (slow : Slow R f)
    (seat : State → V) {F : Nat → Nat} (up : Increasing F) :
    ¬ ∀ s t, D R f (seat s) (seat t) = F (apart s t) := by
  intro h
  have key := four_point sc slow (seat (false, false)) (seat (true, false))
    (seat (true, true)) (seat (false, true))
  rw [h, h, h, h, h, h] at key
  have : F 1 < F 2 := up 1 2 (by decide)
  simp only [apart] at key
  simp at key
  omega

/-- The distance between corners i and j along the rim of an m-gon. -/
def around (m i j : Nat) : Nat :=
  min ((i - j) + (j - i)) (m - ((i - j) + (j - i)))

/-- The four corners 0, 1, k, k+1 with k = m/2 already defeat every
increasing function of the word distance. -/
theorem polygon_no_scale (sc : SimplyConnected R) (slow : Slow R f)
    {m : Nat} (four : 4 ≤ m) (seat : Nat → V) {F : Nat → Nat}
    (up : Increasing F) :
    ¬ ∀ i ∈ [0, 1, m/2, m/2+1], ∀ j ∈ [0, 1, m/2, m/2+1],
      D R f (seat i) (seat j) = F (around m i j) := by
  intro h
  have key := four_point sc slow (seat 0) (seat 1) (seat (m/2)) (seat (m/2+1))
  rw [h 0 (by simp) (m/2) (by simp), h 1 (by simp) (m/2+1) (by simp),
    h 0 (by simp) 1 (by simp), h (m/2) (by simp) (m/2+1) (by simp),
    h 1 (by simp) (m/2) (by simp), h 0 (by simp) (m/2+1) (by simp)] at key
  have e1 : around m 0 1 = 1 := by unfold around; omega
  have e2 : around m (m/2) (m/2+1) = 1 := by unfold around; omega
  have e3 : around m 1 (m/2) = m/2 - 1 := by unfold around; omega
  have e4 : around m 0 (m/2) = m/2 := by unfold around; omega
  have e5 : around m 1 (m/2+1) = m/2 := by unfold around; omega
  have e6 : around m 0 (m/2+1) ≤ m/2 := by unfold around; omega
  rw [e1, e2, e3, e4, e5] at key
  have u1 := up 1 (m/2) (by omega)
  have u2 := up (m/2-1) (m/2) (by omega)
  have u3 := up.nondecreasing _ _ e6
  omega

/-- The same four corners defeat every increasing readout of the travel. -/
theorem polygon_no_readout (sc : SimplyConnected R) (slow : Slow R f)
    {m : Nat} (four : 4 ≤ m) (seat : Nat → V) {F : Nat → Nat}
    (up : Increasing F) :
    ¬ ∀ i ∈ [0, 1, m/2, m/2+1], ∀ j ∈ [0, 1, m/2, m/2+1],
      F (D R f (seat i) (seat j)) = around m i j := by
  intro h
  have key := four_point sc slow (seat 0) (seat 1) (seat (m/2)) (seat (m/2+1))
  have h1 := h 0 (by simp) (m/2) (by simp)
  have h2 := h 1 (by simp) (m/2+1) (by simp)
  have h3 := h 0 (by simp) 1 (by simp)
  have h4 := h (m/2) (by simp) (m/2+1) (by simp)
  have h5 := h 1 (by simp) (m/2) (by simp)
  have h6 := h 0 (by simp) (m/2+1) (by simp)
  have e1 : around m 0 1 = 1 := by unfold around; omega
  have e2 : around m (m/2) (m/2+1) = 1 := by unfold around; omega
  have e3 : around m 1 (m/2) = m/2 - 1 := by unfold around; omega
  have e4 : around m 0 (m/2) = m/2 := by unfold around; omega
  have e5 : around m 1 (m/2+1) = m/2 := by unfold around; omega
  have e6 : around m 0 (m/2+1) ≤ m/2 := by unfold around; omega
  have mono := up.nondecreasing
  have u1 := mono.lt (show F (D R f (seat 0) (seat 1)) <
    F (D R f (seat 0) (seat (m/2))) by omega)
  have u2 := mono.lt (show F (D R f (seat (m/2)) (seat (m/2+1))) <
    F (D R f (seat 1) (seat (m/2+1))) by omega)
  have u3 := mono.lt (show F (D R f (seat 1) (seat (m/2))) <
    F (D R f (seat 1) (seat (m/2+1))) by omega)
  have u4 : D R f (seat 0) (seat (m/2+1)) ≤ D R f (seat 0) (seat (m/2)) := by
    apply Nat.le_of_not_lt
    intro lt
    have := up _ _ lt
    omega
  omega

theorem largest (g : Nat → Nat) (m : Nat) (pos : 0 < m) :
    ∃ i, i < m ∧ ∀ j, j < m → g j ≤ g i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst h
      exact ⟨0, by omega, fun j hj => by
        have : j = 0 := by omega
        rw [this]; exact Nat.le_refl _⟩
    · obtain ⟨i, hi, top⟩ := ih (by omega)
      by_cases k : g m ≤ g i
      · refine ⟨i, by omega, fun j hj => ?_⟩
        by_cases e : j = m
        · rw [e]; exact k
        · exact top j (by omega)
      · refine ⟨m, by omega, fun j hj => ?_⟩
        by_cases e : j = m
        · rw [e]; exact Nat.le_refl _
        · have := top j (by omega)
          omega

/-- The corner reached from corner i by k steps around an m-gon. -/
def turn (m i k : Nat) : Nat := if i + k < m then i + k else i + k - m

/-- With all m corners in use, rounding does not help either. -/
theorem polygon_no_meter (sc : SimplyConnected R) (slow : Slow R f)
    {m : Nat} (four : 4 ≤ m) (seat : Nat → V) {F : Nat → Nat}
    (up : Nondecreasing F) :
    ¬ ∀ i, i < m → ∀ j, j < m →
      F (D R f (seat i) (seat j)) = around m i j := by
  intro h
  -- start from a longest pair of opposite corners
  obtain ⟨i, hi, top⟩ :=
    largest (fun i => D R f (seat i) (seat (turn m i (m/2)))) m (by omega)
  have less : ∀ a, a < m → ∀ b, b < m → ∀ c, c < m → ∀ d, d < m →
      around m a b < around m c d →
      D R f (seat a) (seat b) < D R f (seat c) (seat d) := by
    intro a ha b hb c hc d hd lt
    apply up.lt
    rw [h a ha b hb, h c hc d hd]
    exact lt
  have b1 : turn m i 1 < m := by unfold turn; split <;> omega
  have b2 : turn m i (m/2) < m := by unfold turn; split <;> omega
  have b3 : turn m i (m/2+1) < m := by unfold turn; split <;> omega
  have e1 : around m i (turn m i 1) = 1 := by
    unfold turn around; split <;> omega
  have e2 : around m (turn m i (m/2)) (turn m i (m/2+1)) = 1 := by
    unfold turn around; split <;> split <;> omega
  have e3 : around m (turn m i 1) (turn m i (m/2)) = m/2 - 1 := by
    unfold turn around; split <;> split <;> omega
  have e4 : around m i (turn m i (m/2)) = m/2 := by
    unfold turn around; split <;> omega
  have e5 : around m (turn m i 1) (turn m i (m/2+1)) = m/2 := by
    unfold turn around; split <;> split <;> omega
  have key := four_point sc slow (seat i) (seat (turn m i 1))
    (seat (turn m i (m/2))) (seat (turn m i (m/2+1)))
  have u1 := less i hi _ b1 i hi _ b2 (by omega)
  have u2 := less _ b2 _ b3 _ b1 _ b3 (by omega)
  have u3 := less _ b1 _ b2 _ b1 _ b3 (by omega)
  have u4 : D R f (seat i) (seat (turn m i (m/2+1)))
      ≤ D R f (seat i) (seat (turn m i (m/2))) := by
    by_cases even : m = 2 * (m/2)
    · have e6 : around m i (turn m i (m/2+1)) = m/2 - 1 := by
        unfold turn around; split <;> omega
      exact Nat.le_of_lt (less i hi _ b3 i hi _ b2 (by omega))
    · have back : turn m (turn m i (m/2+1)) (m/2) = i := by
        unfold turn; split <;> split <;> omega
      have := top _ b3
      simp only [back] at this
      rw [D_symm sc]
      exact this
  omega

/-! ### Control: a hole lets one meter work -/

/-- The number of steps of a walk. -/
def size : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | _, _, .step _ p => size p + 1

theorem size_append (p : Walk R a b) (q : Walk R b c) :
    size (p.append q) = size p + size q := by
  induction p with
  | stay _ => simp [Walk.append, size]
  | step _ p ih =>
    simp only [Walk.append, size, ih]
    omega

theorem size_back (p : Walk R a b) : size p.back = size p := by
  induction p with
  | stay _ => rfl
  | step _ p ih => simp only [Walk.back, size_append, size, ih]

/-- If every edge changes the reading by exactly one, travel counts steps. -/
theorem travel_eq_size (unit : ∀ a b, R.Adj a b → (f a - f b).natAbs = 1)
    (p : Walk R a b) : travel f p = size p := by
  induction p with
  | stay _ => rfl
  | step h p ih =>
    simp only [travel, size, ih, unit _ _ h]
    omega

theorem D_eq {n : Nat} (p : Walk R x y) (hp : travel f p = n)
    (low : ∀ q : Walk R x y, n ≤ travel f q) : D R f x y = n := by
  obtain ⟨⟨q, hq⟩, least⟩ := D_spec (f := f) p
  have h1 := least p
  have h2 := low q
  omega

/-- The unfilled ring with n vertices. Consecutive numbers are adjacent,
and the last vertex is adjacent to vertex 0. No triangle is filled. -/
def ring (n : Nat) : Region (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)
  Tri _ _ _ := False
  symm := by intro a b h; omega
  first h := h.elim
  second h := h.elim
  third h := h.elim

theorem around_le_size {n : Nat} {i j : Fin n} (p : Walk (ring n) i j) :
    around n i j ≤ size p := by
  induction p with
  | stay _ => unfold around; omega
  | @step a b c h p ih =>
    have h' : a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n) := h
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    simp only [size]
    unfold around at ih ⊢
    omega

theorem ring_up {n : Nat} : ∀ (k : Nat) (i j : Fin n), i.val + k = j.val →
    ∃ p : Walk (ring n) i j, size p = k := by
  intro k
  induction k with
  | zero =>
    intro i j e
    have : i = j := Fin.ext (by omega)
    subst this
    exact ⟨.stay i, rfl⟩
  | succ k ih =>
    intro i j e
    obtain ⟨p, hp⟩ := ih ⟨i.val + 1, by omega⟩ j (by simp only; omega)
    exact ⟨.step (Or.inl rfl) p, by simp only [size, hp]⟩

/-- `around` is the least number of steps between two corners of a ring. -/
theorem around_attained {n : Nat} (i j : Fin n) :
    ∃ p : Walk (ring n) i j, size p = around n i j := by
  have up : ∀ i j : Fin n, i.val ≤ j.val →
      ∃ p : Walk (ring n) i j, size p = around n i j := by
    intro i j le
    by_cases short : j.val - i.val ≤ n - (j.val - i.val)
    · obtain ⟨p, hp⟩ := ring_up (j.val - i.val) i j (by omega)
      refine ⟨p, ?_⟩
      rw [hp]
      unfold around
      omega
    · obtain ⟨p, hp⟩ := ring_up i.val ⟨0, by omega⟩ i (by simp)
      obtain ⟨q, hq⟩ := ring_up (n - 1 - j.val) j ⟨n - 1, by omega⟩
        (by simp only; omega)
      have edge : (ring n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
        Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega⟩))
      refine ⟨p.back.append (.step edge q.back), ?_⟩
      simp only [size_append, size, size_back, hp, hq]
      unfold around
      omega
  by_cases le : i.val ≤ j.val
  · exact up i j le
  · obtain ⟨p, hp⟩ := up j i (by omega)
    refine ⟨p.back, ?_⟩
    rw [size_back, hp]
    unfold around
    omega

/-- The reading 0 at even vertices and 1 at odd vertices. -/
def parity (n : Nat) (i : Fin n) : Int := (i.val % 2 : Nat)

theorem parity_slow (m : Nat) : Slow (ring (2*m)) (parity (2*m)) := by
  intro a b _
  unfold parity
  omega

/-- On a ring of even length this one meter reports the distance along
the ring exactly. -/
theorem ring_meter (m : Nat) (i j : Fin (2*m)) :
    D (ring (2*m)) (parity (2*m)) i j = around (2*m) i j := by
  have unit : ∀ a b, (ring (2*m)).Adj a b →
      (parity (2*m) a - parity (2*m) b).natAbs = 1 := by
    intro a b h
    have h' : a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val + 1 = 2*m) ∨ (b.val = 0 ∧ a.val + 1 = 2*m) := h
    unfold parity
    omega
  obtain ⟨p, hp⟩ := around_attained i j
  apply D_eq p
  · rw [travel_eq_size unit, hp]
  · intro q
    rw [travel_eq_size unit]
    exact around_le_size q

/-- Put m seats on the even vertices. They all have reading 0, and one
meter reports every distance around the m-gon, doubled. So simple
connectivity cannot be dropped from `polygon_no_scale`. -/
theorem hole_meter (m i j : Nat) (hi : i < m) (hj : j < m) :
    D (ring (2*m)) (parity (2*m)) ⟨2*i, by omega⟩ ⟨2*j, by omega⟩
      = 2 * around m i j := by
  rw [ring_meter]
  unfold around
  simp only
  omega

/-- The square with a hole. Four seats at reading 0 are separated by four
vertices at reading 1. The sides are 2 and the diagonals are 4. -/
theorem square_with_hole :
    D (ring 8) (parity 8) 0 2 = 2 ∧ D (ring 8) (parity 8) 2 4 = 2 ∧
    D (ring 8) (parity 8) 4 6 = 2 ∧ D (ring 8) (parity 8) 6 0 = 2 ∧
    D (ring 8) (parity 8) 0 4 = 4 ∧ D (ring 8) (parity 8) 2 6 = 4 :=
  ⟨ring_meter 4 0 2, ring_meter 4 2 4, ring_meter 4 4 6, ring_meter 4 6 0,
    ring_meter 4 0 4, ring_meter 4 2 6⟩

/-- Any two vertices of a ring are joined by a walk. -/
theorem ring_joined (n : Nat) (i j : Fin n) : Nonempty (Walk (ring n) i j) :=
  let ⟨p, _⟩ := around_attained i j
  ⟨p⟩

/-- Simple connectivity cannot be dropped from `four_point`. The ring is
connected and the reading is slow, but the inequality says 8 <= 4. -/
theorem hole_breaks_four_point :
    (∀ a b, Nonempty (Walk (ring 8) a b)) ∧ Slow (ring 8) (parity 8) ∧
    ¬ D (ring 8) (parity 8) 0 4 + D (ring 8) (parity 8) 2 6
      ≤ max (D (ring 8) (parity 8) 0 2 + D (ring 8) (parity 8) 4 6)
          (D (ring 8) (parity 8) 2 4 + D (ring 8) (parity 8) 0 6) := by
  obtain ⟨h1, h2, h3, _, h4, h5⟩ := square_with_hole
  have h6 : D (ring 8) (parity 8) 0 6 = 2 := ring_meter 4 0 6
  refine ⟨ring_joined 8, parity_slow 4, ?_⟩
  rw [h1, h2, h3, h4, h5, h6]
  decide

/-- So the ring really is not simply connected. -/
theorem ring_not_simply_connected (m : Nat) (four : 4 ≤ m) :
    ¬ SimplyConnected (ring (2*m)) := by
  intro sc
  let seat : Nat → Fin (2*m) := fun i =>
    if h : i < m then ⟨2*i, by omega⟩ else ⟨0, by omega⟩
  have double : Increasing (fun n => 2 * n) := by intro a b h; simp only; omega
  apply polygon_no_scale sc (parity_slow m) four seat double
  have small : ∀ i ∈ [0, 1, m/2, m/2+1], i < m := by
    intro i h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    omega
  intro i hi j hj
  have hi := small i hi
  have hj := small j hj
  simp only [seat, hi, hj, dif_pos]
  exact hole_meter m i j hi hj

/-! ### Filled polygons -/

/-- Fill a region from a new centre. The centre is joined to every vertex,
and it spans a filled triangle with every edge. -/
def cone (R : Region V) : Region (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => R.Adj a b
  Tri
    | none, some a, some b => R.Adj a b
    | some a, some b, some c => R.Tri a b c
    | _, _, _ => False
  symm := by
    intro a b h
    cases a <;> cases b <;> first | exact h | exact R.symm h
  first := by
    intro a b c h
    cases a <;> cases b <;> cases c <;>
      first | exact h.elim | trivial | exact R.first h
  second := by
    intro a b c h
    cases a <;> cases b <;> cases c <;>
      first | exact h.elim | exact h | exact R.second h
  third := by
    intro a b c h
    cases a <;> cases b <;> cases c <;>
      first | exact h.elim | trivial | exact R.third h

/-- The straight walk from the centre. -/
def spoke (R : Region V) : (a : Option V) → Walk (cone R) none a
  | none => .stay none
  | some a => .step (b := some a) trivial (.stay (some a))

theorem spoke_sweep {a b : Option V} (p : Walk (cone R) a b) :
    Deform ((spoke R a).append p) (spoke R b) := by
  induction p with
  | stay a => cases a <;> exact .refl _
  | @step a b c h p ih =>
    refine .trans ?_ ih
    cases a with
    | none =>
      cases b with
      | none => exact h.elim
      | some b => exact .refl _
    | some a =>
      cases b with
      | none => exact .backtrack (R := cone R) (a := none) (b := some a) trivial p
      | some b =>
        exact .push (R := cone R) (a := none) (b := some a) (c := some b) h p

theorem cone_simply_connected (R : Region V) : SimplyConnected (cone R) where
  joined a b := ⟨(spoke R a).back.append (spoke R b)⟩
  contract a p := by
    have sweep := spoke_sweep p
    cases a with
    | none => exact sweep
    | some a =>
      have out : (cone R).Adj (some a) none := trivial
      exact .trans (.symm (.backtrack out p))
        (.trans (.later out sweep) (.backtrack out (.stay (some a))))

/-- No reading of the filled m-gon reports the distances around its rim,
not even after rounding. -/
theorem filled_polygon_no_meter {m : Nat} (four : 4 ≤ m)
    (f : Option (Fin m) → Int) (slow : Slow (cone (ring m)) f)
    {F : Nat → Nat} (up : Nondecreasing F) :
    ¬ ∀ i j : Fin m,
      F (D (cone (ring m)) f (some i) (some j)) = around m i j := by
  intro h
  let seat : Nat → Option (Fin m) := fun i =>
    if h : i < m then some ⟨i, h⟩ else none
  apply polygon_no_meter (cone_simply_connected _) slow four seat up
  intro i hi j hj
  simp only [seat, hi, hj, dif_pos]
  exact h ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Control: two meters are enough for the filled square -/

/-- The four states of two one-use commands. One command joins two states. -/
def rim : Region State where
  Adj s t := apart s t = 1
  Tri _ _ _ := False
  symm := by
    intro s t h
    unfold apart at h ⊢
    simp only [eq_comm] at h ⊢
    exact h
  first h := h.elim
  second h := h.elim
  third h := h.elim

/-- On this filled square one meter is not enough, not even after rounding. -/
theorem one_meter_fails (f : Option State → Int) (slow : Slow (cone rim) f)
    {F : Nat → Nat} (up : Nondecreasing F) :
    ¬ ∀ s t, F (D (cone rim) f (some s) (some t)) = apart s t :=
  square_no_meter (cone_simply_connected rim) slow some up

/-- The first meter reads 1 exactly when the first command has been used. -/
def meterA : Option State → Int
  | some (true, _) => 1
  | _ => 0

/-- The second meter reads 1 exactly when the second command has been used. -/
def meterB : Option State → Int
  | some (_, true) => 1
  | _ => 0

theorem meterA_slow : Slow (cone rim) meterA := by
  intro a b _
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | ⟨_ | _, _ | _⟩ <;>
    decide

theorem meterB_slow : Slow (cone rim) meterB := by
  intro a b _
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | ⟨_ | _, _ | _⟩ <;>
    decide

theorem gap_le_travel (p : Walk R a b) : (f a - f b).natAbs ≤ travel f p := by
  induction p with
  | stay _ => simp
  | step _ p ih =>
    simp only [travel]
    omega

/-- Use or undo at most one command. -/
theorem one_step (s t : State) (near : apart s t ≤ 1) :
    ∃ p : Walk (cone rim) (some s) (some t),
      travel meterA p = (if s.1 = t.1 then 0 else 1) ∧
      travel meterB p = (if s.2 = t.2 then 0 else 1) := by
  have single : apart s t = 1 →
      ∃ p : Walk (cone rim) (some s) (some t), ∀ f, travel f p =
        (f (some s) - f (some t)).natAbs := fun h =>
    ⟨.step (show (cone rim).Adj (some s) (some t) from h) (.stay _),
      fun _ => rfl⟩
  by_cases e : apart s t = 1
  · obtain ⟨p, hp⟩ := single e
    refine ⟨p, ?_, ?_⟩ <;> rw [hp] <;>
      rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> rfl
  · have same : s = t := by
      rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;>
        first | rfl | exact absurd rfl e | exact absurd near (by decide)
    subst same
    exact ⟨.stay _, by simp [travel], by simp [travel]⟩

/-- Use or undo the first command if needed, then the second. -/
theorem two_step (s t : State) :
    ∃ p : Walk (cone rim) (some s) (some t),
      travel meterA p = (if s.1 = t.1 then 0 else 1) ∧
      travel meterB p = (if s.2 = t.2 then 0 else 1) := by
  obtain ⟨p, pa, pb⟩ := one_step s (t.1, s.2)
    (by simp [apart]; split <;> omega)
  obtain ⟨q, qa, qb⟩ := one_step (t.1, s.2) t
    (by simp [apart]; split <;> omega)
  refine ⟨p.append q, ?_, ?_⟩
  · rw [travel_append, pa, qa]; simp
  · rw [travel_append, pb, qb]; simp

/-- The two least travels add up to the word distance. -/
theorem two_meters (s t : State) :
    D (cone rim) meterA (some s) (some t) +
      D (cone rim) meterB (some s) (some t) = apart s t := by
  obtain ⟨p, ha, hb⟩ := two_step s t
  have gapA : (meterA (some s) - meterA (some t)).natAbs =
      (if s.1 = t.1 then 0 else 1) := by
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> rfl
  have gapB : (meterB (some s) - meterB (some t)).natAbs =
      (if s.2 = t.2 then 0 else 1) := by
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> rfl
  rw [D_eq p ha (fun q => gapA ▸ gap_le_travel q),
    D_eq p hb (fun q => gapB ▸ gap_le_travel q)]
  rfl

/-- One walk can be best for both meters at once. So the least combined
travel of the two meters is also the word distance. -/
theorem two_meters_together (s t : State) :
    (∃ p : Walk (cone rim) (some s) (some t),
      travel meterA p + travel meterB p = apart s t) ∧
    ∀ p : Walk (cone rim) (some s) (some t),
      apart s t ≤ travel meterA p + travel meterB p := by
  constructor
  · obtain ⟨p, ha, hb⟩ := two_step s t
    exact ⟨p, by rw [ha, hb]; rfl⟩
  · intro p
    rw [← two_meters s t]
    exact Nat.add_le_add (D_le p) (D_le p)

end ScalarMeter

#print axioms ScalarMeter.four_point_layered
#print axioms ScalarMeter.four_point
#print axioms ScalarMeter.diagonal_le_side
#print axioms ScalarMeter.square_no_meter
#print axioms ScalarMeter.square_no_scale
#print axioms ScalarMeter.polygon_no_scale
#print axioms ScalarMeter.polygon_no_readout
#print axioms ScalarMeter.polygon_no_meter
#print axioms ScalarMeter.cone_simply_connected
#print axioms ScalarMeter.filled_polygon_no_meter
#print axioms ScalarMeter.one_meter_fails
#print axioms ScalarMeter.two_meters
#print axioms ScalarMeter.two_meters_together
#print axioms ScalarMeter.hole_meter
#print axioms ScalarMeter.square_with_hole
#print axioms ScalarMeter.hole_breaks_four_point
#print axioms ScalarMeter.ring_not_simply_connected
