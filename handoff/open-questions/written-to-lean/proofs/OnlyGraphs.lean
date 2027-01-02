-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StepGraphs

/-!
Three bars with a rule for each pair: if just one of the three flat mazes has no hole, nothing but
graphs occurs.

Needs `StepGraphs.lean`, and its words are used here. A pose is `(x, y, z)` in the whole numbers, one
step changes one coordinate by one, and a pose is `Legal` when its three pairs are open cells of
three flat mazes. Two plays with the same ends deform into each other (`Homotopic`) when one leads
to the other by undoing a step at once, or putting in a step and its undoing, and by going around a
legal square the other way.

* `NoHole`: a flat maze has no hole when every closed walk through open cells shrinks to a point in
  the same two ways, undoing steps at once and pushing across open blocks of two by two cells.
* `no_hole_iff`: in a drawing with a rim this says exactly that from every wall cell one reaches the
  rim through wall cells that share sides or corners. So a plate that stays in one piece when it is
  cut right through has no hole (`plate_no_hole`).
* `NoHole.cut`: keep any set of rows and any set of columns of a maze without a hole. What is left
  has no hole.
* `rooms`: the graph of rooms. A vertex is a connected piece of a layer `x = constant` of legal
  poses. An edge is a connected piece of the set of steps from one layer to the next.
* `nothing_but_graphs`: if the maze of `y` and `z` has no hole, the plays are the walks of the graph
  of rooms. Every play makes a walk, every walk is made by a play between any two poses of its end
  rooms, and two plays with the same ends deform into each other exactly when their walks reduce to
  the same walk. To reduce a walk means to cancel edges that are undone at once (`reduce`).
* `one_face`: the same with a suitable graph when any one of the three mazes has no hole.
* `PlaysGraph.one_play`: up to deformation there is exactly one play between two poses for each walk
  between their rooms that never turns back at once. `PlaysGraph.shrinks_iff`: a closed play shrinks
  to a point exactly when its walk cancels completely.
* `parts_simple`: each vertex and each edge of the graph of rooms is a connected and simply connected
  set of poses.
* `ring`: three mazes without a hole and a closed play of twelve steps that does not shrink. `pillar`:
  a square with a wall in the middle has a hole.

The mazes may be infinite. The idea of the cut: a closed walk that goes around no wall cell shrinks,
because its farthest corner can be pushed in. A walk that keeps to the chosen rows and columns does
not go around a cell in another row or column, and it goes around no wall of a maze without a hole.

Not proved here: the statement about the space of legal poses with all squares and cubes filled, that
it is homotopy equivalent to the graph. The theorem is about plays, so about loops in this space. That
the space has no hollow parts of higher dimension is left to the written proof. Rods with thickness
are outside this file.

See research/universal/hole_free.md, section "Nothing but graphs".
-/
set_option autoImplicit false
namespace OnlyGraphs
open StepGraphs

/-! ## Tools for plays -/

section Tools
variable {X Y : Type} {adj : X → X → Prop} {P : X → Prop} {c d : X} {α β : List X}

/-- A play that passes `t` is a play to `t` and a play from `t`. -/
theorem split_at {t : X} (h : Play adj P c α d) (m : t ∈ α) :
    ∃ β γ, α = β ++ t :: γ ∧ Play adj P c (β ++ [t]) t ∧ Play adj P t γ d := by
  induction h with
  | stop _ => cases m
  | @move c x d α p a k ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨[], α, rfl, .move p a (.stop k.first), k⟩
    · obtain ⟨β, γ, rfl, h1, h2⟩ := ih m
      exact ⟨x :: β, γ, rfl, .move p a h1, h2⟩

/-- The last step of a play. -/
theorem last_step (h : Play adj P c α d) : α = [] ∧ c = d ∨
    ∃ β f, α = β ++ [d] ∧ Play adj P c β f ∧ adj f d := by
  induction h with
  | stop _ => exact .inl ⟨rfl, rfl⟩
  | @move c x d α p a k ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨β, f, rfl, h1, h2⟩
    · exact .inr ⟨[], c, rfl, .stop p, a⟩
    · exact .inr ⟨x :: β, f, rfl, .move p a h1, h2⟩

theorem last_mem (h : Play adj P c α d) : d = c ∨ d ∈ α := by
  rcases last_step h with ⟨_, e⟩ | ⟨β, f, rfl, _⟩
  · exact .inl e.symm
  · exact .inr (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))

theorem all_legal (h : Play adj P c α d) : ∀ x ∈ α, P x := by
  induction h with
  | stop _ => intro x m; cases m
  | move _ _ k ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact k.first
    · exact ih x m

/-- A closed play shrinks from one starting pose when it shrinks from another. -/
theorem rotate (sym : ∀ {a b}, adj a b → adj b a) (h : Play adj P c α d) (k : Play adj P d β c)
    (z : Homotopic adj P d (β ++ α) []) : Homotopic adj P c (α ++ β) [] := by
  obtain ⟨α', _, h2, _⟩ := h.reverse sym
  have e1 : Homotopic adj P d (β ++ (α ++ α')) β := by
    simpa only [List.append_nil] using Homotopic.left k h2
  have e2 : Homotopic adj P d (β ++ (α ++ α')) α' := by
    simpa only [List.append_assoc, List.nil_append] using z.right α'
  exact (Homotopic.left h (e1.symm.trans e2)).trans h2

/-- A map that keeps legal poses and steps keeps plays. -/
theorem play_map {adj' : Y → Y → Prop} {Q : Y → Prop} (f : X → Y) (sub : ∀ c, P c → Q (f c))
    (steps : ∀ c d, P c → P d → adj c d → adj' (f c) (f d)) (h : Play adj P c α d) :
    Play adj' Q (f c) (α.map f) (f d) := by
  induction h with
  | stop p => exact .stop (sub _ p)
  | move p a k ih => exact .move (sub _ p) (steps _ _ p k.first a) ih

/-- A map that keeps legal poses and steps keeps deformations. -/
theorem homotopic_map {adj' : Y → Y → Prop} {Q : Y → Prop} (f : X → Y) (sub : ∀ c, P c → Q (f c))
    (steps : ∀ c d, P c → P d → adj c d → adj' (f c) (f d)) (h : Homotopic adj P c α β) :
    P c → Homotopic adj' Q (f c) (α.map f) (β.map f) := by
  induction h with
  | refl c α => intro _; exact .refl _ _
  | symm _ ih => intro p; exact (ih p).symm
  | trans _ _ ih1 ih2 => intro p; exact (ih1 p).trans (ih2 p)
  | cons pd a _ ih => intro p; exact .cons (sub _ pd) (steps _ _ p pd a) (ih pd)
  | back α pd a => intro p; exact .back _ (sub _ pd) (steps _ _ p pd a)
  | square α pd pe pf a b a' b' =>
    intro p
    exact .square _ (sub _ pd) (sub _ pe) (sub _ pf) (steps _ _ p pd a) (steps _ _ pd pe b)
      (steps _ _ p pf a') (steps _ _ pf pe b')

end Tools

/-! ## Flat mazes without a hole -/

/-- Two cells of a flat maze share a side. -/
def Side (a b : Int × Int) : Prop :=
  (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨ (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))

/-- A flat maze has no hole: every closed walk through open cells shrinks to a point. One may undo
    a step at once and push the walk across a block of two by two open cells. -/
def NoHole (F : Int → Int → Prop) : Prop :=
  ∀ c α, Play Side (fun c => F c.1 c.2) c α c → Homotopic Side (fun c => F c.1 c.2) c α []

theorem Side.symm {a b : Int × Int} (h : Side a b) : Side b a := by unfold Side at *; omega

/-! ### How often a walk goes around a cell -/

/-- `1` to the right of the line between the columns `q` and `q + 1`, and `0` to the left. -/
def beyond (q : Int) (a : Int × Int) : Int := if q < a.2 then 1 else 0

/-- A step counts when it crosses the ray that starts next to the cell `(p, q)`. -/
def cross (p q : Int) (a b : Int × Int) : Int := if p < a.1 then beyond q b - beyond q a else 0

/-- How often a walk goes around the cell `(p, q)`. -/
def wind (p q : Int) : Int × Int → List (Int × Int) → Int
  | _, [] => 0
  | a, b :: l => cross p q a b + wind p q b l

theorem beyond_spec (q : Int) (a : Int × Int) :
    (q < a.2 ∧ beyond q a = 1) ∨ (a.2 ≤ q ∧ beyond q a = 0) := by
  unfold beyond; split <;> omega

theorem cross_spec (p q : Int) (a b : Int × Int) :
    (p < a.1 ∧ cross p q a b = beyond q b - beyond q a) ∨ (a.1 ≤ p ∧ cross p q a b = 0) := by
  unfold cross; split <;> omega

theorem cross_back (p q : Int) {a b : Int × Int} (h : Side a b) :
    cross p q a b + cross p q b a = 0 := by
  have := beyond_spec q a; have := beyond_spec q b
  have := cross_spec p q a b; have := cross_spec p q b a
  unfold Side at h
  omega

/-- The two ways around a block without the cell `(p, q)` cross the ray equally often. -/
theorem cross_square {p q : Int} {c d e f : Int × Int} (hc : ¬ (c.1 = p ∧ c.2 = q))
    (hd : ¬ (d.1 = p ∧ d.2 = q)) (he : ¬ (e.1 = p ∧ e.2 = q)) (hf : ¬ (f.1 = p ∧ f.2 = q))
    (cd : Side c d) (de : Side d e) (cf : Side c f) (fe : Side f e) :
    cross p q c d + cross p q d e = cross p q c f + cross p q f e := by
  by_cases df : d = f
  · rw [df]
  by_cases ce : c = e
  · rw [← ce, cross_back p q cd, cross_back p q cf]
  have df' : ¬ (d.1 = f.1 ∧ d.2 = f.2) := fun h => df (Prod.ext h.1 h.2)
  have ce' : ¬ (c.1 = e.1 ∧ c.2 = e.2) := fun h => ce (Prod.ext h.1 h.2)
  -- two sides of the block lie in one column each, the other two in one row each
  have key : ∀ {c d e f : Int × Int}, ¬ (c.1 = p ∧ c.2 = q) → ¬ (d.1 = p ∧ d.2 = q) →
      ¬ (e.1 = p ∧ e.2 = q) → ¬ (f.1 = p ∧ f.2 = q) → c.2 = d.2 → f.2 = e.2 → c.1 = f.1 →
      d.1 = e.1 → (d.1 = c.1 + 1 ∨ c.1 = d.1 + 1) → (e.2 = d.2 + 1 ∨ d.2 = e.2 + 1) →
      cross p q c d + cross p q d e = cross p q c f + cross p q f e := by
    intro c d e f hc hd he hf h1 h2 h3 h4 h5 h6
    have b1 : beyond q c = beyond q d := by unfold beyond; rw [h1]
    have b2 : beyond q f = beyond q e := by unfold beyond; rw [h2]
    have c1 : cross p q c d = 0 := by unfold cross; rw [b1, Int.sub_self, ite_self]
    have c2 : cross p q f e = 0 := by unfold cross; rw [b2, Int.sub_self, ite_self]
    have := beyond_spec q c; have := beyond_spec q e
    have := cross_spec p q d e; have := cross_spec p q c f
    omega
  have shape : (c.2 = d.2 ∧ f.2 = e.2 ∧ c.1 = f.1 ∧ d.1 = e.1 ∧
      (d.1 = c.1 + 1 ∨ c.1 = d.1 + 1) ∧ (e.2 = d.2 + 1 ∨ d.2 = e.2 + 1)) ∨
      (c.2 = f.2 ∧ d.2 = e.2 ∧ c.1 = d.1 ∧ f.1 = e.1 ∧
        (f.1 = c.1 + 1 ∨ c.1 = f.1 + 1) ∧ (e.2 = f.2 + 1 ∨ f.2 = e.2 + 1)) := by
    unfold Side at *
    rcases cd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases cf with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exfalso; rcases de with h | h <;> omega
    · left; rcases de with h | h <;> rcases fe with k | k <;> omega
    · right; rcases de with h | h <;> rcases fe with k | k <;> omega
    · exfalso; rcases de with h | h <;> omega
  rcases shape with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact key hc hd he hf h1 h2 h3 h4 h5 h6
  · exact (key hc hf he hd h1 h2 h3 h4 h5 h6).symm

theorem wind_append {P : Int × Int → Prop} {c d : Int × Int} {α : List (Int × Int)} (p q : Int)
    (β : List (Int × Int)) (h : Play Side P c α d) :
    wind p q c (α ++ β) = wind p q c α + wind p q d β := by
  induction h with
  | stop _ => simp [wind]
  | @move c x d α _ _ _ ih =>
    show cross p q c x + wind p q x (α ++ β) = cross p q c x + wind p q x α + wind p q d β
    rw [ih, Int.add_assoc]

/-- No closed walk in `S` goes around a cell outside `S`. -/
def Unwound (S : Int × Int → Prop) : Prop :=
  ∀ c α p q, Play Side S c α c → ¬ S (p, q) → wind p q c α = 0

/-- Deformations do not change how often a walk goes around a wall cell. -/
theorem wind_same {S : Int × Int → Prop} {p q : Int} (out : ¬ S (p, q)) {c : Int × Int}
    {α β : List (Int × Int)} (h : Homotopic Side S c α β) : S c → wind p q c α = wind p q c β := by
  have no : ∀ {c : Int × Int}, S c → ¬ (c.1 = p ∧ c.2 = q) := by
    rintro ⟨y, z⟩ h ⟨rfl, rfl⟩; exact out h
  induction h with
  | refl => intro _; rfl
  | symm _ ih => intro s; exact (ih s).symm
  | trans _ _ ih1 ih2 => intro s; exact (ih1 s).trans (ih2 s)
  | cons sd _ _ ih => intro _; simp only [wind, ih sd]
  | back α _ a =>
    intro _
    have := cross_back p q a
    simp only [wind]; omega
  | square α sd se sf a b a' b' =>
    intro sc
    have := cross_square (no sc) (no sd) (no se) (no sf) a b a' b'
    simp only [wind]; omega

theorem NoHole.unwound {F : Int → Int → Prop} (h : NoHole F) :
    Unwound (fun c => F c.1 c.2) := by
  intro c α p q k out
  exact wind_same (S := fun c => F c.1 c.2) out (h c α k) k.first

/-- A closed walk that never visits row `p` does not go around a cell of this row. -/
theorem wind_row {S : Int × Int → Prop} {p q : Int} (free : ∀ z, ¬ S (p, z)) {c : Int × Int}
    {α : List (Int × Int)} (k : Play Side S c α c) : wind p q c α = 0 := by
  have key : ∀ {c d α}, Play Side S c α d →
      (p < c.1 ∧ p < d.1 ∧ wind p q c α = beyond q d - beyond q c) ∨
      (c.1 < p ∧ d.1 < p ∧ wind p q c α = 0) := by
    intro c d α k
    have no : ∀ {c : Int × Int}, S c → c.1 ≠ p := by
      rintro ⟨y, z⟩ h rfl; exact free z h
    induction k with
    | stop s =>
      rcases Int.lt_or_gt_of_ne (no s) with h | h
      · exact .inr ⟨h, h, rfl⟩
      · exact .inl ⟨h, h, (Int.sub_self _).symm⟩
    | @move c x d α s a k ih =>
      have := no s; have := no k.first; have := cross_spec p q c x
      unfold Side at a
      simp only [wind]; omega
  have := key k
  omega

/-- A closed walk that never visits column `q` does not go around a cell of this column. -/
theorem wind_column {S : Int × Int → Prop} {p q : Int} (free : ∀ y, ¬ S (y, q)) {c d : Int × Int}
    {α : List (Int × Int)} (k : Play Side S c α d) : wind p q c α = 0 := by
  have no : ∀ {c : Int × Int}, S c → c.2 ≠ q := by
    rintro ⟨y, z⟩ h rfl; exact free y h
  induction k with
  | stop _ => rfl
  | @move c x d α s a k ih =>
    have := no s; have := no k.first; have := cross_spec p q c x
    have := beyond_spec q c; have := beyond_spec q x
    unfold Side at a
    simp only [wind]; omega

/-- Keep only some rows and some columns of a maze. Still no closed walk goes around a wall. -/
theorem Unwound.cut {F : Int → Int → Prop} (h : Unwound (fun c => F c.1 c.2)) (A B : Int → Prop) :
    Unwound (fun c => A c.1 ∧ B c.2 ∧ F c.1 c.2) := by
  intro c α p q k out
  by_cases ha : A p
  · by_cases hb : B q
    · exact h _ _ _ _ (k.mono (fun _ s => s.2.2) (fun _ _ _ _ a => a)) (fun f => out ⟨ha, hb, f⟩)
    · exact wind_column (fun y s => hb s.2.1) k
  · exact wind_row (fun z s => ha s.1) k

/-! ### A closed walk that goes around no wall shrinks -/

/-- The sum of the distances from the corner `(L, L)`. -/
def size (L : Int) : List (Int × Int) → Nat
  | [] => 0
  | a :: l => (a.1 - L + (a.2 - L)).toNat + size L l

theorem size_append (L : Int) (α β : List (Int × Int)) :
    size L (α ++ β) = size L α + size L β := by
  induction α with
  | nil => simp [size]
  | cons a α ih =>
    show (a.1 - L + (a.2 - L)).toNat + size L (α ++ β) = _
    rw [ih, ← Nat.add_assoc]; rfl

/-- A cell of the walk that is farthest along the diagonal. -/
theorem top_cell : ∀ α : List (Int × Int), α ≠ [] →
    ∃ t ∈ α, ∀ x ∈ α, x.1 + x.2 ≤ t.1 + t.2
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.mpr rfl, fun x m => by rw [List.mem_singleton.mp m]; omega⟩
  | a :: b :: l, _ => by
    obtain ⟨t, m, h⟩ := top_cell (b :: l) (by simp)
    by_cases le : a.1 + a.2 ≤ t.1 + t.2
    · refine ⟨t, List.mem_cons_of_mem _ m, fun x mx => ?_⟩
      rcases List.mem_cons.mp mx with rfl | mx
      · exact le
      · exact h x mx
    · refine ⟨a, List.mem_cons_self _ _, fun x mx => ?_⟩
      rcases List.mem_cons.mp mx with rfl | mx
      · omega
      · have := h x mx; omega

theorem lower_bound : ∀ α : List (Int × Int), ∃ L : Int, ∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2
  | [] => ⟨0, fun x m => by cases m⟩
  | a :: l => by
    obtain ⟨L, h⟩ := lower_bound l
    refine ⟨min L (min a.1 a.2), fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := h x m; omega

/-- A walk that stays below the top cell `t` and misses it does not cross the ray under `t`. -/
theorem wind_below {S : Int × Int → Prop} {t : Int × Int} {c d : Int × Int}
    {α : List (Int × Int)} (k : Play Side S c α d)
    (low : ∀ x ∈ c :: α, x.1 + x.2 ≤ t.1 + t.2 ∧ x ≠ t) : wind (t.1 - 1) (t.2 - 1) c α = 0 := by
  have ne : ∀ {x : Int × Int}, x ≠ t → ¬ (x.1 = t.1 ∧ x.2 = t.2) :=
    fun h e => h (Prod.ext e.1 e.2)
  induction k with
  | stop _ => rfl
  | @move c x _ α _ a _ ih =>
    have h1 := low c (List.mem_cons_self _ _)
    have h2 := low x (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have := ne h1.2; have := ne h2.2
    have := ih fun y m => low y (List.mem_cons_of_mem _ m)
    have := cross_spec (t.1 - 1) (t.2 - 1) c x
    have := beyond_spec (t.2 - 1) c; have := beyond_spec (t.2 - 1) x
    unfold Side at a
    simp only [wind]; omega

/-- The step of the induction: a closed walk that starts at its top cell. -/
theorem shrink_top {S : Int × Int → Prop} (un : Unwound S) (L : Int) (n m : Nat)
    (ih : ∀ c α, α.length ≤ n → Play Side S c α c → Homotopic Side S c α [])
    (ih' : ∀ c α, α.length ≤ n + 1 → size L α < m → (∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2) →
      Play Side S c α c → Homotopic Side S c α [])
    {t : Int × Int} {α : List (Int × Int)} (len : α.length ≤ n + 1) (sz : size L α ≤ m)
    (lo : ∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2) (top : ∀ x ∈ α, x.1 + x.2 ≤ t.1 + t.2)
    (k : Play Side S t α t) : Homotopic Side S t α [] := by
  cases k with
  | stop _ => exact .refl _ _
  | @move _ d _ α st td k =>
    rcases last_step k with ⟨_, rfl⟩ | ⟨β, f, rfl, kb, ft⟩
    · unfold Side at td; omega
    have md : d ∈ d :: (β ++ [t]) := List.mem_cons_self _ _
    have mt : t ∈ d :: (β ++ [t]) := by simp
    have mf : f ∈ d :: (β ++ [t]) := by
      rcases last_mem kb with rfl | h
      · exact md
      · simp [h]
    have sd := kb.first
    have sf := kb.last
    have hd := top d md
    have hf := top f mf
    have ed : (d.1 = t.1 - 1 ∧ d.2 = t.2) ∨ (d.1 = t.1 ∧ d.2 = t.2 - 1) := by
      unfold Side at td; omega
    have ef : (f.1 = t.1 - 1 ∧ f.2 = t.2) ∨ (f.1 = t.1 ∧ f.2 = t.2 - 1) := by
      unfold Side at ft; omega
    simp only [List.length_cons, List.length_append, List.length_nil] at len
    by_cases e : d = f
    · subst e
      have := ih d β (by omega) kb
      exact (Homotopic.cons sd td (this.right [t])).trans (.back [] sd td)
    have ne : ¬ (d.1 = f.1 ∧ d.2 = f.2) := fun h => e (Prod.ext h.1 h.2)
    by_cases ss : S (t.1 - 1, t.2 - 1)
    · -- push the corner at `t` across an open block
      have ds : Side d (t.1 - 1, t.2 - 1) := by unfold Side; simp only; omega
      have fs : Side f (t.1 - 1, t.2 - 1) := by unfold Side; simp only; omega
      have loop : Play Side S d (β ++ [(t.1 - 1, t.2 - 1), d]) d :=
        kb.append (.move sf fs (.move ss ds.symm (.stop sd)))
      have ld := lo d md; have lf := lo f mf; have lt := lo t mt
      have z : Homotopic Side S d (β ++ [(t.1 - 1, t.2 - 1), d]) [] := by
        refine ih' d _ ?_ ?_ ?_ loop
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · simp only [size, size_append] at sz ⊢
          have b1 : 1 ≤ t.1 - L ∧ 1 ≤ t.2 - L := by omega
          have n1 := Int.toNat_of_nonneg (a := t.1 - L + (t.2 - L)) (by omega)
          have n2 := Int.toNat_of_nonneg (a := t.1 - 1 - L + (t.2 - 1 - L)) (by omega)
          omega
        · intro x mx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
          rcases mx with mx | rfl | rfl
          · exact lo x (by simp [mx])
          · simp only; omega
          · exact ld
      have e1 : Homotopic Side S f [t, d, t] [t] := .cons st ft (.back [] sd td)
      have e2 : Homotopic Side S f [t, d, t] [(t.1 - 1, t.2 - 1), d, t] :=
        .square [t] st sd ss ft td fs ds.symm
      have e3 : Homotopic Side S d (β ++ [t]) [t] := by
        have := (Homotopic.left kb (e1.symm.trans e2)).trans
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using z.right [t])
        exact this
      exact (Homotopic.cons sd td e3).trans (.back [] sd td)
    by_cases tb : t ∈ β
    · -- the walk passes `t` once more, so it falls apart into two shorter ones
      obtain ⟨β1, β2, rfl, k1, k2⟩ := split_at kb tb
      simp only [List.length_append, List.length_cons] at len
      have z1 : Homotopic Side S t (d :: (β1 ++ [t])) [] :=
        ih t _ (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
          (.move st td k1)
      have z2 : Homotopic Side S t (β2 ++ [t]) [] :=
        ih t _ (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
          (k2.append (.move sf ft (.stop st)))
      have := (z1.right (β2 ++ [t])).trans z2
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using this
    · -- otherwise the walk goes once around the wall cell below `t`
      exfalso
      have w := un _ _ _ _ (Play.move st td k) ss
      have b := wind_below (t := t) kb (by
        intro x mx
        refine ⟨top x ?_, ?_⟩
        · rcases List.mem_cons.mp mx with rfl | mx
          · exact md
          · simp [mx]
        · rintro rfl
          rcases List.mem_cons.mp mx with rfl | mx
          · unfold Side at td; omega
          · exact tb mx)
      simp only [wind, wind_append _ _ _ kb] at w
      have := cross_spec (t.1 - 1) (t.2 - 1) t d; have := cross_spec (t.1 - 1) (t.2 - 1) f t
      have := beyond_spec (t.2 - 1) t; have := beyond_spec (t.2 - 1) d
      have := beyond_spec (t.2 - 1) f
      rcases ed with ed | ed <;> rcases ef with ef | ef <;> omega

/-- If no closed walk in `S` goes around a cell outside `S`, every closed walk in `S` shrinks. -/
theorem Unwound.shrink {S : Int × Int → Prop} (un : Unwound S) {c : Int × Int}
    {α : List (Int × Int)} (k : Play Side S c α c) : Homotopic Side S c α [] := by
  have key : ∀ n c α, α.length ≤ n → Play Side S c α c → Homotopic Side S c α [] := by
    intro n
    induction n with
    | zero =>
      intro c α le _
      have : α = [] := List.length_eq_zero.mp (by omega)
      subst this; exact .refl _ _
    | succ n ih =>
      intro c α le k
      obtain ⟨L, lo⟩ := lower_bound α
      have step : ∀ m, (∀ c α, α.length ≤ n + 1 → size L α < m → (∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2) →
          Play Side S c α c → Homotopic Side S c α []) → ∀ c α, α.length ≤ n + 1 → size L α ≤ m →
          (∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2) → Play Side S c α c → Homotopic Side S c α [] := by
        intro m ih' c α le sz lo k
        by_cases e : α = []
        · subst e; exact .refl _ _
        obtain ⟨t, mt, top⟩ := top_cell α e
        obtain ⟨β, γ, rfl, k1, k2⟩ := split_at k mt
        have z : Homotopic Side S t (γ ++ (β ++ [t])) [] := by
          refine shrink_top un L n m ih ih' ?_ ?_ ?_ ?_ (k2.append k1)
          · simp only [List.length_append, List.length_cons, List.length_nil] at le ⊢; omega
          · simp only [size_append, size] at sz ⊢; omega
          · intro x mx
            refine lo x ?_
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx ⊢
            rcases mx with h | h | h
            · exact .inr (.inr h)
            · exact .inl h
            · exact .inr (.inl h)
          · intro x mx
            refine top x ?_
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx ⊢
            rcases mx with h | h | h
            · exact .inr (.inr h)
            · exact .inl h
            · exact .inr (.inl h)
        have := rotate Side.symm k1 k2 z
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      have key : ∀ m c α, α.length ≤ n + 1 → size L α ≤ m → (∀ x ∈ α, L ≤ x.1 ∧ L ≤ x.2) →
          Play Side S c α c → Homotopic Side S c α [] := by
        intro m
        induction m with
        | zero => exact step 0 fun _ _ _ h => absurd h (Nat.not_lt_zero _)
        | succ m ihm => exact step (m + 1) fun c α le h => ihm c α le (by omega)
      exact key _ c α le (Nat.le_refl _) lo k
  exact key _ c α (Nat.le_refl _) k

/-- **The key lemma.** Keep any set `A` of rows and any set `B` of columns of a maze without a hole.
    What is left has no hole. -/
theorem NoHole.cut {F : Int → Int → Prop} (h : NoHole F) (A B : Int → Prop) :
    NoHole fun a b => A a ∧ B b ∧ F a b :=
  fun _ _ k => (Unwound.cut h.unwound A B).shrink k

/-! ## Rooms and doors -/

/-- A step that keeps the first bar in its place. -/
def Level (c d : Pos) : Prop := c.x = d.x ∧ Near c d

/-- The first bar goes one place up. -/
def up (c : Pos) : Pos := ⟨c.x + 1, c.y, c.z⟩

/-- At `c` the first bar can go one place up. -/
def Door (P : Pos → Prop) (c : Pos) : Prop := P c ∧ P (up c)

theorem Level.symm {c d : Pos} (h : Level c d) : Level d c := ⟨h.1.symm, h.2.symm⟩

/-- Two poses of `P` belong together when level steps inside `P` lead from one to the other. -/
def together (P : Pos → Prop) : Setoid { c : Pos // P c } where
  r a b := Path Level P a.1 b.1
  iseqv := ⟨fun a => .here a.2, fun h => h.symm Level.symm, fun h k => h.trans k⟩

/-- The connected pieces of the layers of `P`. In one piece the first bar stands still. -/
def Piece (P : Pos → Prop) : Type := Quotient (together P)

def piece {P : Pos → Prop} (c : Pos) (h : P c) : Piece P := Quotient.mk (together P) ⟨c, h⟩

theorem piece_eq {P : Pos → Prop} {c d : Pos} {h : P c} {k : P d} :
    piece c h = piece d k ↔ Path Level P c d :=
  ⟨fun e => Quotient.exact (s := together P) e, fun e => Quotient.sound (s := together P) e⟩

theorem level_up {c d : Pos} (h : Level c d) : Level (up c) (up d) := by
  unfold Level Near up at *; simp only at *; omega

/-- **The graph of rooms.** A vertex is a connected piece of a layer `x = constant` of legal poses.
    An edge is a connected piece of the set of steps from one layer to the next. It leads from the
    piece where these steps start to the piece where they end. -/
def rooms (P : Pos → Prop) : Graph where
  V := Piece P
  E := Piece (Door P)
  tail := Quotient.lift (fun c : { c : Pos // Door P c } => piece c.1 c.2.1)
    fun _ _ h => piece_eq.mpr (h.mono fun _ k => k.1)
  head := Quotient.lift (fun c : { c : Pos // Door P c } => piece (up c.1) c.2.2)
    fun _ _ h => piece_eq.mpr (by
      obtain ⟨α, k⟩ := h
      exact ⟨_, play_map up (fun _ k => k.2) (fun _ _ _ _ => level_up) k⟩)

/-- The room of a legal pose. -/
def room {P : Pos → Prop} (c : Pos) (h : P c) : (rooms P).V := piece c h

open Classical in
/-- The directed edge of the graph that one step uses. A level step uses none. -/
noncomputable def pass (P : Pos → Prop) (c d : Pos) : List (rooms P).Dart :=
  if h : Door P c ∧ d = up c then [(piece c h.1, true)]
  else if h : Door P d ∧ c = up d then [(piece d h.1, false)] else []

/-- The walk in the graph of rooms that a play makes. -/
noncomputable def trace (P : Pos → Prop) : Pos → List Pos → List (rooms P).Dart
  | _, [] => []
  | c, d :: α => pass P c d ++ trace P d α

section Traces
variable {P : Pos → Prop} {c d e f : Pos} {α β : List Pos}

theorem pass_up (h : Door P c) : pass P c (up c) = [(piece c h, true)] := by
  unfold pass
  rw [dif_pos ⟨h, rfl⟩]

theorem pass_down (h : Door P c) : pass P (up c) c = [(piece c h, false)] := by
  unfold pass
  have no : ¬ (Door P (up c) ∧ c = up (up c)) := by
    rintro ⟨_, e⟩
    have := congrArg Pos.x e
    simp only [up] at this; omega
  rw [dif_neg no, dif_pos ⟨h, rfl⟩]

theorem pass_level (h : c.x = d.x) : pass P c d = [] := by
  unfold pass
  rw [dif_neg, dif_neg]
  · rintro ⟨_, e⟩; have := congrArg Pos.x e; simp only [up] at this; omega
  · rintro ⟨_, e⟩; have := congrArg Pos.x e; simp only [up] at this; omega

/-- A step is level, or it goes up through a door, or down through a door. -/
theorem step_kind (pc : P c) (pd : P d) (a : Near c d) :
    Level c d ∨ (Door P c ∧ d = up c) ∨ (Door P d ∧ c = up d) := by
  by_cases h : c.x = d.x
  · exact .inl ⟨h, a⟩
  · have a' := a
    unfold Near at a'
    by_cases k : d.x = c.x + 1
    · have e : d = up c := Pos.eq k (by show d.y = c.y; omega) (by show d.z = c.z; omega)
      subst e
      exact .inr (.inl ⟨⟨pc, pd⟩, rfl⟩)
    · have e : c = up d := Pos.eq (by show c.x = d.x + 1; omega) (by show c.y = d.y; omega)
        (by show c.z = d.z; omega)
      subst e
      exact .inr (.inr ⟨⟨pd, pc⟩, rfl⟩)

theorem trace_append (β : List Pos) (h : Play Near P c α d) :
    trace P c (α ++ β) = trace P c α ++ trace P d β := by
  induction h with
  | stop _ => rfl
  | @move c x d α _ _ _ ih =>
    show pass P c x ++ trace P x (α ++ β) = (pass P c x ++ trace P x α) ++ trace P d β
    rw [ih, List.append_assoc]

theorem trace_level (h : Play Level P c α d) : trace P c α = [] := by
  induction h with
  | stop _ => rfl
  | @move c x _ α _ a _ ih =>
    show pass P c x ++ trace P x α = []
    rw [pass_level a.1, ih]; rfl

theorem Level.play (h : Play Level P c α d) : Play Near P c α d :=
  h.mono (fun _ => id) fun _ _ _ _ a => a.2

theorem Level.homotopic (h : Homotopic Level P c α β) (p : P c) : Homotopic Near P c α β :=
  h.mono (fun _ => id) (fun _ _ _ _ a => a.2) p

theorem source_up (h : Door P c) : (rooms P).source (piece c h, true) = room c h.1 := rfl
theorem target_up (h : Door P c) : (rooms P).target (piece c h, true) = room (up c) h.2 := rfl
theorem source_down (h : Door P c) : (rooms P).source (piece c h, false) = room (up c) h.2 := rfl
theorem target_down (h : Door P c) : (rooms P).target (piece c h, false) = room c h.1 := rfl

/-- Every play makes a walk in the graph of rooms. -/
theorem project (h : Play Near P c α d) :
    (rooms P).Walk (room c h.first) (trace P c α) (room d h.last) := by
  induction h with
  | stop _ => exact .stop _
  | @move c x d α p a k ih =>
    show (rooms P).Walk (room c p) (pass P c x ++ trace P x α) (room d k.last)
    rcases step_kind p k.first a with l | ⟨h, e⟩ | ⟨h, e⟩
    · rw [pass_level l.1]
      have : room c p = room x k.first := piece_eq.mpr (.step p l (.here k.first))
      rw [this]; exact ih
    · subst e
      rw [pass_up h]
      exact .move (G := rooms P) (piece c h, true) ih
    · subst e
      rw [pass_down h]
      exact .move (G := rooms P) (piece x h, false) ih

/-- Every walk is made by a play, from any pose of its first room to any pose of its last. -/
theorem lift {v u : (rooms P).V} {w : List (rooms P).Dart} (h : (rooms P).Walk v w u) :
    ∀ {c d} (pc : P c) (pd : P d), room c pc = v → room d pd = u →
      ∃ α, Play Near P c α d ∧ trace P c α = w := by
  induction h with
  | stop v =>
    intro c d pc pd e e'
    obtain ⟨α, k⟩ := piece_eq.mp (e.trans e'.symm)
    exact ⟨α, Level.play k, trace_level k⟩
  | move δ _ ih =>
    intro c d pc pd e e'
    obtain ⟨q, b⟩ := δ
    induction q using Quotient.ind with
    | _ q =>
    obtain ⟨p, hp⟩ := q
    cases b with
    | true =>
      obtain ⟨α, k⟩ := piece_eq.mp (e.trans (source_up hp))
      obtain ⟨β, l, t⟩ := ih hp.2 pd rfl e'
      refine ⟨α ++ up p :: β, (Level.play k).append (.move hp.1 ?_ l), ?_⟩
      · exact near_x (.inl rfl)
      · rw [trace_append _ (Level.play k), trace_level k]
        show pass P p (up p) ++ trace P (up p) β = _
        rw [pass_up hp, t]; rfl
    | false =>
      obtain ⟨α, k⟩ := piece_eq.mp (e.trans (source_down hp))
      obtain ⟨β, l, t⟩ := ih hp.1 pd rfl e'
      refine ⟨α ++ p :: β, (Level.play k).append (.move hp.2 ?_ l), ?_⟩
      · exact near_x (.inr rfl)
      · rw [trace_append _ (Level.play k), trace_level k]
        show pass P (up p) p ++ trace P p β = _
        rw [pass_down hp, t]; rfl

end Traces

/-! ## Reduced walks -/

section Reduce
variable {G : Graph}

open Classical in
/-- Put an edge in front of a walk, or cancel it with the first edge. -/
noncomputable def push (δ : G.Dart) : List G.Dart → List G.Dart
  | [] => [δ]
  | ε :: w => if ε = G.flip δ then w else δ :: ε :: w

/-- Cancel edges that are undone at once until no such edge is left. -/
noncomputable def reduce (w : List G.Dart) : List G.Dart := w.foldr push []

theorem reduce_append (v w : List G.Dart) : reduce (v ++ w) = v.foldr push (reduce w) :=
  List.foldr_append _ _ _ _

theorem push_noTurn (δ : G.Dart) {w : List G.Dart} (h : G.NoTurn w) : G.NoTurn (push δ w) := by
  cases w with
  | nil => trivial
  | cons ε w =>
    by_cases e : ε = G.flip δ
    · rw [show push δ (ε :: w) = w from if_pos e]; exact h.tail
    · rw [show push δ (ε :: w) = δ :: ε :: w from if_neg e]; exact ⟨e, h⟩

/-- The reduced walk never turns back at once. -/
theorem reduce_noTurn (w : List G.Dart) : G.NoTurn (reduce w) := by
  induction w with
  | nil => trivial
  | cons δ w ih => exact push_noTurn δ ih

/-- A walk that never turns back at once is its own reduced walk. -/
theorem reduce_of_noTurn : ∀ {w : List G.Dart}, G.NoTurn w → reduce w = w
  | [], _ => rfl
  | [δ], _ => rfl
  | δ :: ε :: w, h => by
    show push δ (reduce (ε :: w)) = _
    rw [reduce_of_noTurn h.2]
    exact if_neg h.1

theorem push_back (δ : G.Dart) {w : List G.Dart} (h : G.NoTurn w) :
    push δ (push (G.flip δ) w) = w := by
  cases w with
  | nil => exact if_pos rfl
  | cons ε w =>
    by_cases e : ε = δ
    · have e1 : push (G.flip δ) (ε :: w) = w := if_pos (by rw [Graph.flip_flip]; exact e)
      rw [e1]
      subst e
      cases w with
      | nil => rfl
      | cons ζ w => exact if_neg h.1
    · have e1 : push (G.flip δ) (ε :: w) = G.flip δ :: ε :: w :=
        if_neg (by rw [Graph.flip_flip]; exact e)
      rw [e1]
      exact if_pos rfl

theorem push_same (δ : G.Dart) (w : List G.Dart) :
    G.Homotopic (G.source δ) (push δ w) (δ :: w) := by
  cases w with
  | nil => exact .refl _ _
  | cons ε w =>
    by_cases e : ε = G.flip δ
    · rw [show push δ (ε :: w) = w from if_pos e, e]; exact .symm (.back δ w)
    · rw [show push δ (ε :: w) = δ :: ε :: w from if_neg e]; exact .refl _ _

theorem reduce_same {u v : G.V} {w : List G.Dart} (h : G.Walk u w v) :
    G.Homotopic u (reduce w) w := by
  induction h with
  | stop _ => exact .refl _ _
  | @move δ w _ _ ih => exact (push_same δ (reduce w)).trans (.cons δ ih)

/-- Two walks with the same ends deform into each other in the graph exactly when they have the
    same reduced walk. -/
theorem homotopic_iff_reduce {u v v' : G.V} {w w' : List G.Dart} (h : G.Walk u w v)
    (h' : G.Walk u w' v') : G.Homotopic u w w' ↔ reduce w = reduce w' := by
  constructor
  · intro k
    clear h h'
    induction k with
    | refl _ _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons δ _ ih => exact congrArg (push δ) ih
    | back δ w => exact push_back δ (reduce_noTurn w)
  · intro e
    exact (reduce_same h).symm.trans (e ▸ reduce_same h')

end Reduce

section Deform
variable {P : Pos → Prop} {c d e f : Pos} {α β : List Pos}

/-! ## Deformed plays have the same reduced walk -/

theorem pass_back (pc : P c) (pd : P d) (a : Near c d) :
    (pass P c d = [] ∧ pass P d c = []) ∨
      ∃ δ, pass P c d = [δ] ∧ pass P d c = [(rooms P).flip δ] := by
  rcases step_kind pc pd a with l | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl ⟨pass_level l.1, pass_level l.1.symm⟩
  · exact .inr ⟨_, pass_up h, pass_down h⟩
  · exact .inr ⟨_, pass_down h, pass_up h⟩

theorem reduce_back (pc : P c) (pd : P d) (a : Near c d) (w : List (rooms P).Dart) :
    reduce (pass P c d ++ (pass P d c ++ w)) = reduce w := by
  rcases pass_back pc pd a with ⟨e, e'⟩ | ⟨δ, e, e'⟩
  · rw [e, e']; rfl
  · rw [e, e']; exact push_back δ (reduce_noTurn w)

/-- Opposite sides of a square that does not fold up go the same way. -/
theorem square_sides (cd : Near c d) (de : Near d e) (cf : Near c f) (fe : Near f e) (ce : c ≠ e)
    (df : d ≠ f) (x : c.x ≠ d.x) : c.x = f.x ∧ d.x = e.x := by
  have ce' : ¬ (c.x = e.x ∧ c.y = e.y ∧ c.z = e.z) := fun h => ce (Pos.eq h.1 h.2.1 h.2.2)
  have df' : ¬ (d.x = f.x ∧ d.y = f.y ∧ d.z = f.z) := fun h => df (Pos.eq h.1 h.2.1 h.2.2)
  rcases cd with ⟨h1, h2, h3⟩ | h | h
  · rcases cf with ⟨k1, k2, k3⟩ | h | h
    · exfalso
      rcases de with h | h | h <;> rcases fe with k | k | k <;> omega
    · rcases de with h | h | h <;> rcases fe with k | k | k <;> omega
    · rcases de with h | h | h <;> rcases fe with k | k | k <;> omega
  · exact absurd h.1 x
  · exact absurd h.1 x

/-- Across a square that is not level, both ways go through the same door. -/
theorem pass_slide (pc : P c) (pd : P d) (pe : P e) (pf : P f) (cd : Near c d) (de : Near d e)
    (cf : Near c f) (fe : Near f e) (ce : c ≠ e) (df : d ≠ f) (x : c.x ≠ d.x) :
    pass P c d ++ pass P d e = pass P c f ++ pass P f e := by
  have sides := square_sides cd de cf fe ce df x
  have lcf : Level c f := ⟨sides.1, cf⟩
  have lde : Level d e := ⟨sides.2, de⟩
  rw [pass_level lde.1, pass_level lcf.1, List.append_nil, List.nil_append]
  rcases step_kind pc pd cd with l | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact absurd l.1 x
  · rcases step_kind pf pe fe with l | ⟨k, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (lcf.1.trans (l.1.trans lde.1.symm)) x
    · rw [pass_up h, pass_up k, piece_eq.mpr (.step h lcf (.here k))]
    · have := lcf.1; have := lde.1; simp only [up] at *; omega
  · rcases step_kind pf pe fe with l | ⟨_, rfl⟩ | ⟨k, rfl⟩
    · exact absurd (lcf.1.trans (l.1.trans lde.1.symm)) x
    · have := lcf.1; have := lde.1; simp only [up] at *; omega
    · rw [pass_down h, pass_down k, piece_eq.mpr (.step h lde (.here k))]

theorem reduce_square (pc : P c) (pd : P d) (pe : P e) (pf : P f) (cd : Near c d) (de : Near d e)
    (cf : Near c f) (fe : Near f e) (w : List (rooms P).Dart) :
    reduce (pass P c d ++ (pass P d e ++ w)) = reduce (pass P c f ++ (pass P f e ++ w)) := by
  by_cases ce : c = e
  · subst ce
    rw [reduce_back pc pd cd, reduce_back pc pf cf]
  by_cases df : d = f
  · subst df; rfl
  have key : pass P c d ++ pass P d e = pass P c f ++ pass P f e := by
    by_cases x : c.x = d.x
    · by_cases x' : c.x = f.x
      · have y : d.x = e.x := Classical.byContradiction fun n => by
          have := square_sides de.symm cd.symm fe.symm cf.symm (Ne.symm ce) df (Ne.symm n)
          omega
        rw [pass_level x, pass_level x', pass_level y, pass_level (x'.symm.trans (x.trans y))]
      · exact (pass_slide pc pf pe pd cf fe cd de ce (Ne.symm df) x').symm
    · exact pass_slide pc pd pe pf cd de cf fe ce df x
  rw [← List.append_assoc, ← List.append_assoc, key]

/-- Plays that deform into each other make walks with the same reduced walk. -/
theorem reduce_trace (h : Homotopic Near P c α β) :
    P c → reduce (trace P c α) = reduce (trace P c β) := by
  induction h with
  | refl _ _ => intro _; rfl
  | symm _ ih => intro p; exact (ih p).symm
  | trans _ _ ih1 ih2 => intro p; exact (ih1 p).trans (ih2 p)
  | cons pd _ _ ih =>
    intro _
    simp only [trace, reduce_append, ih pd]
  | back α pd a => intro p; exact reduce_back p pd a _
  | square α pd pe pf a b a' b' => intro p; exact reduce_square p pd pe pf a b a' b' _

/-! ## Plays with the same reduced walk deform into each other -/

/-- Cut a play at its first step that is not level. -/
theorem first_pass (h : Play Near P c α d) : (trace P c α = [] ∧ Play Level P c α d) ∨
    ∃ α0 b b' α1 δ, α = α0 ++ b' :: α1 ∧ Play Level P c α0 b ∧ Near b b' ∧
      pass P b b' = [δ] ∧ Play Near P b' α1 d ∧ trace P c α = δ :: trace P b' α1 := by
  induction h with
  | stop p => exact .inl ⟨rfl, .stop p⟩
  | @move c x d α p a k ih =>
    have other : ∀ δ, pass P c x = [δ] → ∃ α0 b b' α1 δ, x :: α = α0 ++ b' :: α1 ∧
        Play Level P c α0 b ∧ Near b b' ∧ pass P b b' = [δ] ∧ Play Near P b' α1 d ∧
          trace P c (x :: α) = δ :: trace P b' α1 := fun δ e =>
      ⟨[], c, x, α, δ, rfl, .stop p, a, e, k, by show pass P c x ++ _ = _; rw [e]; rfl⟩
    rcases step_kind p k.first a with l | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have e : trace P c (x :: α) = trace P x α := by
        show pass P c x ++ _ = _
        rw [pass_level l.1]; rfl
      rcases ih with ⟨t, k'⟩ | ⟨α0, b, b', α1, δ, rfl, h1, h2, h3, h4, h5⟩
      · exact .inl ⟨e.trans t, .move p l k'⟩
      · exact .inr ⟨x :: α0, b, b', α1, δ, rfl, .move p l h1, h2, h3, h4, e.trans h5⟩
    · exact .inr (other _ (pass_up h))
    · exact .inr (other _ (pass_down h))

/-- Carry a level play through a door, upwards. -/
theorem ladder_up {σ : List Pos} (h : Play Level (Door P) c σ d) :
    Homotopic Near P c (σ ++ [up d]) (up c :: σ.map up) := by
  induction h with
  | stop _ => exact .refl _ _
  | @move c x d σ p a k ih =>
    have q := k.first
    exact (Homotopic.cons q.1 a.2 ih).trans
      (.square _ q.1 q.2 p.2 a.2 (near_x (.inl rfl)) (near_x (.inl rfl)) (level_up a).2)

/-- Carry a level play through a door, downwards. -/
theorem ladder_down {σ : List Pos} (h : Play Level (Door P) c σ d) :
    Homotopic Near P (up c) (σ.map up ++ [d]) (c :: σ) := by
  induction h with
  | stop _ => exact .refl _ _
  | @move c x d σ p a k ih =>
    have q := k.first
    exact (Homotopic.cons q.2 (level_up a).2 ih).trans
      (.square _ q.2 q.1 p.1 (level_up a).2 (near_x (.inr rfl)) (near_x (.inr rfl)) a.2)

/-- Two steps through the same door, in the same direction, are joined by a ladder. -/
theorem doorway {b b' c c' : Pos} (pb : P b) (pb' : P b') (pc : P c) (pc' : P c')
    (bb : Near b b') (cc : Near c c') {δ : (rooms P).Dart} (hb : pass P b b' = [δ])
    (hc : pass P c c' = [δ]) :
    ∃ σ τ, Play Level P b σ c ∧ Play Level P b' τ c' ∧ Homotopic Near P b (σ ++ [c']) (b' :: τ) := by
  rcases step_kind pb pb' bb with l | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [pass_level l.1] at hb; cases hb
  · rcases step_kind pc pc' cc with l | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [pass_level l.1] at hc; cases hc
    · rw [pass_up h] at hb; rw [pass_up k] at hc
      have e : (piece b h, true) = (piece c k, true) :=
        (List.cons.inj hb).1.trans (List.cons.inj hc).1.symm
      obtain ⟨σ, s⟩ := piece_eq.mp (congrArg Prod.fst e)
      exact ⟨σ, σ.map up, s.mono (fun _ h => h.1) fun _ _ _ _ a => a,
        play_map up (fun _ h => h.2) (fun _ _ _ _ => level_up) s, ladder_up s⟩
    · rw [pass_up h] at hb; rw [pass_down k] at hc
      have e : (piece b h, true) = (piece c' k, false) :=
        (List.cons.inj hb).1.trans (List.cons.inj hc).1.symm
      cases congrArg Prod.snd e
  · rcases step_kind pc pc' cc with l | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [pass_level l.1] at hc; cases hc
    · rw [pass_down h] at hb; rw [pass_up k] at hc
      have e : (piece b' h, false) = (piece c k, true) :=
        (List.cons.inj hb).1.trans (List.cons.inj hc).1.symm
      cases congrArg Prod.snd e
    · rw [pass_down h] at hb; rw [pass_down k] at hc
      have e : (piece b' h, false) = (piece c' k, false) :=
        (List.cons.inj hb).1.trans (List.cons.inj hc).1.symm
      obtain ⟨σ, s⟩ := piece_eq.mp (congrArg Prod.fst e)
      exact ⟨σ.map up, σ, play_map up (fun _ h => h.2) (fun _ _ _ _ => level_up) s,
        s.mono (fun _ h => h.1) fun _ _ _ _ a => a, ladder_down s⟩

/-- Every closed level play shrinks by level steps. -/
def FlatRooms (P : Pos → Prop) : Prop :=
  ∀ c α, Play Level P c α c → Homotopic Level P c α []

theorem FlatRooms.same (flat : FlatRooms P) (h : Play Level P c α d) (k : Play Level P c β d) :
    Homotopic Near P c α β :=
  Level.homotopic (same_of_closed Level.symm (fun h => flat _ _ h) h k) h.first

/-- Two plays with the same ends and the same walk deform into each other. -/
theorem same_trace (flat : FlatRooms P) : ∀ n {c d α β}, (trace P c α).length ≤ n →
    Play Near P c α d → Play Near P c β d → trace P c α = trace P c β →
      Homotopic Near P c α β := by
  intro n
  induction n with
  | zero =>
    intro c d α β le h k e
    have e0 : trace P c α = [] := List.length_eq_zero.mp (by omega)
    rcases first_pass h with ⟨_, h'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, t⟩
    · rcases first_pass k with ⟨_, k'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, t⟩
      · exact flat.same h' k'
      · rw [t, e0] at e; cases e
    · rw [t] at e0; cases e0
  | succ n ih =>
    intro c d α β le h k e
    rcases first_pass h with ⟨t, h'⟩ | ⟨α0, b, b', α1, δ, rfl, h1, h2, h3, h4, h5⟩
    · rcases first_pass k with ⟨_, k'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, t'⟩
      · exact flat.same h' k'
      · rw [t, t'] at e; cases e
    rcases first_pass k with ⟨t, _⟩ | ⟨β0, a, a', β1, ε, rfl, k1, k2, k3, k4, k5⟩
    · rw [t, h5] at e; cases e
    rw [h5, k5] at e
    have e' := (List.cons.inj e).2
    obtain rfl := (List.cons.inj e).1
    rw [h5] at le
    simp only [List.length_cons] at le
    obtain ⟨σ, τ, s, t, l⟩ := doorway h1.last h4.first k1.last k4.first h2 k2 h3 k3
    have r1 : Homotopic Near P b' α1 (τ ++ β1) := by
      refine ih (by omega) h4 ((Level.play t).append k4) ?_
      rw [trace_append _ (Level.play t), trace_level t, e']; rfl
    have r2 : Homotopic Near P b (b' :: α1) (σ ++ a' :: β1) := by
      have := (Homotopic.cons h4.first h2 r1).trans (by simpa using (l.right β1).symm)
      exact this
    have r3 := Homotopic.left (Level.play h1) r2
    have r4 := (flat.same (h1.append s) k1).right (a' :: β1)
    rw [List.append_assoc] at r4
    exact r3.trans r4

/-- A door that is passed and passed back at once can be left out. -/
theorem skip_door (flat : FlatRooms P) {δ : (rooms P).Dart} {w : List (rooms P).Dart}
    (h : Play Near P c α d) (e : trace P c α = δ :: (rooms P).flip δ :: w) :
    ∃ β, Play Near P c β d ∧ Homotopic Near P c α β ∧ trace P c β = w := by
  rcases first_pass h with ⟨t, _⟩ | ⟨α0, b, b', α1, ε, rfl, h1, h2, h3, h4, h5⟩
  · rw [t] at e; cases e
  rw [h5] at e
  have e' := (List.cons.inj e).2
  obtain rfl := (List.cons.inj e).1
  rcases first_pass h4 with ⟨t, _⟩ | ⟨γ, a', a, α2, ζ, rfl, k1, k2, k3, k4, k5⟩
  · rw [t] at e'; cases e'
  rw [k5] at e'
  have e'' := (List.cons.inj e').2
  obtain rfl := (List.cons.inj e').1
  have k3' : pass P a a' = [ε] := by
    rcases pass_back k1.last k4.first k2 with ⟨z, _⟩ | ⟨η, z, z'⟩
    · rw [z] at k3; cases k3
    · rw [z] at k3
      rw [z', (List.cons.inj k3).1, Graph.flip_flip]
  obtain ⟨σ, τ, s, t, l⟩ := doorway h1.last h4.first k4.first k1.last h2 k2.symm h3 k3'
  refine ⟨α0 ++ (σ ++ α2), (Level.play h1).append ((Level.play s).append k4), ?_, ?_⟩
  · refine Homotopic.left (Level.play h1) ?_
    have r1 : Homotopic Near P b (b' :: (γ ++ a :: α2)) (b' :: (τ ++ a :: α2)) :=
      .cons h4.first h2 ((flat.same k1 t).right _)
    have r2 : Homotopic Near P b (b' :: (τ ++ a :: α2)) (σ ++ a' :: a :: α2) := by
      simpa using (l.right (a :: α2)).symm
    exact (r1.trans r2).trans (Homotopic.left (Level.play s) (.back _ k1.last k2.symm))
  · rw [trace_append _ (Level.play h1), trace_level h1, trace_append _ (Level.play s),
      trace_level s]
    exact e''

/-- Every play deforms into one that makes the reduced walk. -/
theorem straighten (flat : FlatRooms P) (h : Play Near P c α d) :
    ∃ β, Play Near P c β d ∧ Homotopic Near P c α β ∧ trace P c β = reduce (trace P c α) := by
  induction h with
  | stop p => exact ⟨[], .stop p, .refl _ _, rfl⟩
  | @move c x d α p a k ih =>
    obtain ⟨β, k', z, t⟩ := ih
    have z' := Homotopic.cons k.first a z
    have m := Play.move p a k'
    have tr : trace P c (x :: β) = pass P c x ++ reduce (trace P x α) := by rw [← t]; rfl
    have tr' : reduce (trace P c (x :: α)) = (pass P c x).foldr push (reduce (trace P x α)) :=
      reduce_append _ _
    rcases pass_back p k.first a with ⟨e, _⟩ | ⟨δ, e, _⟩
    · refine ⟨x :: β, m, z', ?_⟩
      rw [tr, tr', e]; rfl
    · rw [e] at tr tr'
      cases w : reduce (trace P x α) with
      | nil => exact ⟨x :: β, m, z', by rw [tr, tr', w]; rfl⟩
      | cons ε w' =>
        rw [w] at tr tr'
        by_cases fl : ε = (rooms P).flip δ
        · subst fl
          obtain ⟨β', m', y, t'⟩ := skip_door flat m tr
          exact ⟨β', m', z'.trans y, by rw [t', tr']; exact (if_pos rfl).symm⟩
        · exact ⟨x :: β, m, z', by rw [tr, tr']; exact (if_neg fl).symm⟩

/-- Two plays with the same ends deform into each other exactly when their walks in the graph of
    rooms have the same reduced walk. -/
theorem homotopic_iff (flat : FlatRooms P) (h : Play Near P c α d) (k : Play Near P c β d) :
    Homotopic Near P c α β ↔ reduce (trace P c α) = reduce (trace P c β) := by
  refine ⟨fun z => reduce_trace z h.first, fun e => ?_⟩
  obtain ⟨α', h1, h2, h3⟩ := straighten flat h
  obtain ⟨β', k1, k2, k3⟩ := straighten flat k
  exact h2.trans ((same_trace flat _ (Nat.le_refl _) h1 k1 (h3.trans (e.trans k3.symm))).trans
    k2.symm)

end Deform

/-! ## Three bars -/

section Bars
variable {P : Pos → Prop} {A B F : Int → Int → Prop} {c d : Pos} {α β : List Pos}

/-- If in each layer the legal poses are a maze without a hole, cut by a set of places of the
    second bar and a set of places of the third, then every closed level play shrinks. -/
theorem flat_of_cut (h : NoHole F)
    (cut : ∀ c, P c ↔ A c.x c.y ∧ B c.x c.z ∧ F c.y c.z) : FlatRooms P := by
  intro c α k
  have keep : ∀ {c α d}, Play Level P c α d → c.x = d.x ∧
      (α.map fun e => (e.y, e.z)).map (fun a => Pos.mk c.x a.1 a.2) = α := by
    intro c α d k
    induction k with
    | stop _ => exact ⟨rfl, rfl⟩
    | @move c e d α _ a _ ih =>
      refine ⟨a.1.trans ih.1, ?_⟩
      have h1 : Pos.mk c.x e.y e.z = e := Pos.eq a.1 rfl rfl
      have h2 := ih.2
      rw [← a.1] at h2
      simp only [List.map_cons]
      rw [h1, h2]
  have inside : ∀ {c α d}, Play Level P c α d →
      Play Side (fun a => A c.x a.1 ∧ B c.x a.2 ∧ F a.1 a.2) (c.y, c.z)
        (α.map fun e => (e.y, e.z)) (d.y, d.z) := by
    intro c α d k
    induction k with
    | stop p => exact .stop ((cut _).mp p)
    | @move c e d α p a _ ih =>
      rw [← a.1] at ih
      refine .move ((cut _).mp p) ?_ ih
      have := a.1; have := a.2
      unfold Near at this; unfold Side; simp only; omega
  have raise : ∀ a b : Int × Int, Side a b → Level ⟨c.x, a.1, a.2⟩ ⟨c.x, b.1, b.2⟩ := by
    intro a b s
    rcases s with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨rfl, .inr (.inl ⟨rfl, h, h'⟩)⟩
    · exact ⟨rfl, .inr (.inr ⟨rfl, h, h'⟩)⟩
  have z := homotopic_map (adj := Side) (adj' := Level) (Q := P)
    (fun a : Int × Int => Pos.mk c.x a.1 a.2) (fun a h => (cut _).mpr h)
    (fun a b _ _ => raise a b) (h.cut (A c.x) (B c.x) _ _ (inside k)) ((cut _).mp k.first)
  rw [(keep k).2] at z
  exact z

/-- The legal poses of three bars, when the maze of the last two has no hole. -/
theorem flat_legal {Rxy Rxz Ryz : Int → Int → Prop} (h : NoHole Ryz) :
    FlatRooms (Legal Rxy Rxz Ryz) :=
  flat_of_cut h fun _ => Iff.rfl

/-- The steps of the first bar, when the maze of the other two has no hole. -/
theorem flat_doors {Rxy Rxz Ryz : Int → Int → Prop} (h : NoHole Ryz) :
    FlatRooms (Door (Legal Rxy Rxz Ryz)) :=
  flat_of_cut (A := fun x y => Rxy x y ∧ Rxy (x + 1) y) (B := fun x z => Rxz x z ∧ Rxz (x + 1) z) h
    fun _ => ⟨fun ⟨⟨a, b, f⟩, ⟨a', b', _⟩⟩ => ⟨⟨a, a'⟩, ⟨b, b'⟩, f⟩,
      fun ⟨⟨a, a'⟩, ⟨b, b'⟩, f⟩ => ⟨⟨a, b, f⟩, ⟨a', b', f⟩⟩⟩

/-- When closed level plays shrink, each connected piece is connected and simply connected. -/
theorem FlatRooms.simple (flat : FlatRooms P) (pc : P c) : Simple Level (Path Level P c) := by
  have legal : ∀ {e}, Path Level P c e → P e := fun ⟨_, k⟩ => k.last
  have next : ∀ {e f}, Path Level P c e → P f → Level e f → Path Level P c f :=
    fun h p a => h.trans (.step (legal h) a (.here p))
  have stay : ∀ {e α f}, Play Level P e α f → Path Level P c e →
      Play Level (Path Level P c) e α f := by
    intro e α f k
    induction k with
    | stop _ => exact fun h => .stop h
    | move _ a k ih => exact fun h => .move h a (ih (next h k.first a))
  have shrink : ∀ {e α β}, Homotopic Level P e α β → Path Level P c e →
      Homotopic Level (Path Level P c) e α β := by
    intro e α β k
    induction k with
    | refl _ _ => exact fun _ => .refl _ _
    | symm _ ih => exact fun h => (ih h).symm
    | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
    | cons p a _ ih => exact fun h => .cons (next h p a) a (ih (next h p a))
    | back α p a => exact fun h => .back _ (next h p a) a
    | square α pd pe pf a b a' b' =>
      exact fun h => .square _ (next h pd a) (next (next h pd a) pe b) (next h pf a') a b a' b'
  refine ⟨⟨c, .here pc⟩, fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨α, l⟩ := (h.symm Level.symm).trans k
    exact ⟨α, stay l h⟩
  · exact same_of_closed Level.symm
      (fun l => shrink (flat _ _ (l.mono (fun _ => legal) fun _ _ _ _ a => a)) l.first) h k

/-- The plays inside `P` are the walks of the graph `G`. Every legal pose lies in a room, which is
    a vertex of `G`, and every play makes a walk. -/
structure PlaysGraph (P : Pos → Prop) (G : Graph) (room : ∀ c, P c → G.V)
    (trace : Pos → List Pos → List G.Dart) : Prop where
  /-- every vertex is a room -/
  rooms : ∀ v, ∃ c h, room c h = v
  /-- every edge is used, in both directions, by single steps -/
  doors : ∀ δ, ∃ c d, P c ∧ P d ∧ Near c d ∧ trace c [d] = [δ]
  /-- a play makes a walk from the room of its start to the room of its end -/
  walks : ∀ {c d α} (h : Play Near P c α d), G.Walk (room c h.first) (trace c α) (room d h.last)
  /-- plays in a row make walks in a row -/
  joined : ∀ {c d α} (β), Play Near P c α d → trace c (α ++ β) = trace c α ++ trace d β
  /-- every walk is made by a play between any two poses of its end rooms -/
  played : ∀ {c d w} (pc : P c) (pd : P d), G.Walk (room c pc) w (room d pd) →
    ∃ α, Play Near P c α d ∧ trace c α = w
  /-- two plays with the same ends deform into each other exactly when their walks reduce to the
      same walk -/
  same : ∀ {c d α β}, Play Near P c α d → Play Near P c β d →
    (Homotopic Near P c α β ↔ reduce (trace c α) = reduce (trace c β))

theorem FlatRooms.playsGraph (flat : FlatRooms P) : PlaysGraph P (rooms P) room (trace P) where
  rooms v := by
    induction v using Quotient.ind with
    | _ a => exact ⟨a.1, a.2, rfl⟩
  doors δ := by
    obtain ⟨q, b⟩ := δ
    induction q using Quotient.ind with
    | _ a =>
      obtain ⟨c, h⟩ := a
      cases b with
      | true => exact ⟨c, up c, h.1, h.2, near_x (.inl rfl),
          (List.append_nil _).trans (pass_up h)⟩
      | false => exact ⟨up c, c, h.2, h.1, near_x (.inr rfl),
          (List.append_nil _).trans (pass_down h)⟩
  walks h := project h
  joined β h := trace_append β h
  played pc pd h := lift h pc pd rfl rfl
  same h k := homotopic_iff flat h k

/-- **Nothing but graphs.** Three bars move one place at a time, with a rule for each pair. If the
    flat maze of the second and third bar has no hole, the plays are the walks of the graph of
    rooms, and two plays with the same ends deform into each other exactly when their walks reduce
    to the same walk. -/
theorem nothing_but_graphs {Rxy Rxz Ryz : Int → Int → Prop} (h : NoHole Ryz) :
    PlaysGraph (Legal Rxy Rxz Ryz) (rooms (Legal Rxy Rxz Ryz)) room (trace (Legal Rxy Rxz Ryz)) :=
  (flat_legal h).playsGraph

/-- Renaming the bars changes nothing. -/
theorem PlaysGraph.rename {Q : Pos → Prop} {G : Graph} {room : ∀ c, Q c → G.V}
    {trace : Pos → List Pos → List G.Dart} (h : PlaysGraph Q G room trace) (f g : Pos → Pos)
    (gf : ∀ c, g (f c) = c) (fg : ∀ c, f (g c) = c) (legal : ∀ c, P c ↔ Q (f c))
    (near : ∀ c d, Near c d → Near (f c) (f d)) (near' : ∀ c d, Near c d → Near (g c) (g d)) :
    PlaysGraph P G (fun c k => room (f c) ((legal c).mp k)) fun c α => trace (f c) (α.map f) := by
  have back : ∀ c, Q c → P (g c) := fun c k => (legal _).mpr (by rw [fg]; exact k)
  have mapfg : ∀ α : List Pos, (α.map g).map f = α := fun α => by
    rw [List.map_map, show f ∘ g = id from funext fg, List.map_id]
  have mapgf : ∀ α : List Pos, (α.map f).map g = α := fun α => by
    rw [List.map_map, show g ∘ f = id from funext gf, List.map_id]
  have there : ∀ {c d α}, Play Near P c α d → Play Near Q (f c) (α.map f) (f d) := fun k =>
    play_map f (fun _ => (legal _).mp) (fun _ _ _ _ => near _ _) k
  constructor
  · intro v
    obtain ⟨c, k, e⟩ := h.rooms v
    refine ⟨g c, back c k, ?_⟩
    have : ∀ (c' : Pos) (k' : Q c'), c' = c → room c' k' = v := by
      rintro c' k' rfl; exact e
    exact this _ _ (fg c)
  · intro δ
    obtain ⟨c, d, k, l, a, e⟩ := h.doors δ
    refine ⟨g c, g d, back c k, back d l, near' _ _ a, ?_⟩
    simpa only [List.map_cons, List.map_nil, fg] using e
  · exact fun k => h.walks (there k)
  · intro c d α β k
    show trace (f c) ((α ++ β).map f) = _
    rw [List.map_append]; exact h.joined _ (there k)
  · intro c d w pc pd k
    obtain ⟨α, l, e⟩ := h.played _ _ k
    refine ⟨α.map g, ?_, by show trace (f c) ((α.map g).map f) = w; rw [mapfg]; exact e⟩
    have := play_map (Q := P) g back (fun _ _ _ _ => near' _ _) l
    rwa [gf, gf] at this
  · intro c d α β k l
    refine Iff.trans ⟨fun z => ?_, fun z => ?_⟩ (h.same (there k) (there l))
    · exact homotopic_map f (fun _ => (legal _).mp) (fun _ _ _ _ => near _ _) z k.first
    · have := homotopic_map (Q := P) g back (fun _ _ _ _ => near' _ _) z ((legal _).mp k.first)
      rwa [gf, mapgf, mapgf] at this

/-- **One face is enough.** If just one of the three flat mazes has no hole, the plays are the walks
    of a graph. -/
theorem one_face {Rxy Rxz Ryz : Int → Int → Prop} (h : NoHole Rxy ∨ NoHole Rxz ∨ NoHole Ryz) :
    ∃ (G : Graph) (room : ∀ c, Legal Rxy Rxz Ryz c → G.V) (trace : Pos → List Pos → List G.Dart),
      PlaysGraph (Legal Rxy Rxz Ryz) G room trace := by
  rcases h with h | h | h
  · refine ⟨_, _, _, (nothing_but_graphs (Rxy := fun z x => Rxz x z) (Rxz := fun z y => Ryz y z)
      h).rename (P := Legal Rxy Rxz Ryz) (fun c => ⟨c.z, c.x, c.y⟩) (fun c => ⟨c.y, c.z, c.x⟩)
      (fun _ => rfl) (fun _ => rfl) (fun c => ?_) (fun c d => ?_) (fun c d => ?_)⟩
    · unfold Legal; exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩
    · unfold Near; simp only; omega
    · unfold Near; simp only; omega
  · refine ⟨_, _, _, (nothing_but_graphs (Rxy := fun y x => Rxy x y) (Rxz := Ryz)
      h).rename (P := Legal Rxy Rxz Ryz) (fun c => ⟨c.y, c.x, c.z⟩) (fun c => ⟨c.y, c.x, c.z⟩)
      (fun _ => rfl) (fun _ => rfl) (fun c => ?_) (fun c d => ?_) (fun c d => ?_)⟩
    · unfold Legal; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
    · unfold Near; simp only; omega
    · unfold Near; simp only; omega
  · exact ⟨_, _, _, nothing_but_graphs h⟩

/-- **Plays are counted by walks without turns.** From `c` to `d` there is, up to deformation,
    exactly one play for every walk between their rooms that never turns back at once. With `d = c`
    these are the closed plays. -/
theorem PlaysGraph.one_play {G : Graph} {room : ∀ c, P c → G.V}
    {trace : Pos → List Pos → List G.Dart} (h : PlaysGraph P G room trace) (pc : P c) (pd : P d)
    {w : List G.Dart} (k : G.Walk (room c pc) w (room d pd)) (turn : G.NoTurn w) :
    ∃ α, Play Near P c α d ∧ reduce (trace c α) = w ∧
      ∀ β, Play Near P c β d → (reduce (trace c β) = w ↔ Homotopic Near P c α β) := by
  obtain ⟨α, l, e⟩ := h.played pc pd k
  have r : reduce (trace c α) = w := by rw [e, reduce_of_noTurn turn]
  exact ⟨α, l, r, fun β m => ⟨fun e' => (h.same l m).mpr (r.trans e'.symm),
    fun z => ((h.same l m).mp z).symm.trans r⟩⟩

/-- A closed play shrinks to a point exactly when its walk cancels completely. -/
theorem PlaysGraph.shrinks_iff {G : Graph} {room : ∀ c, P c → G.V}
    {trace : Pos → List Pos → List G.Dart} (h : PlaysGraph P G room trace)
    (k : Play Near P c α c) : Homotopic Near P c α [] ↔ reduce (trace c α) = [] := by
  have e : trace c [] = [] := by
    have := congrArg List.length (h.joined [] (.stop k.first))
    rw [List.append_nil, List.length_append] at this
    exact List.length_eq_zero.mp (by omega)
  have := h.same k (.stop k.first)
  rw [e] at this
  exact this

/-- If the maze of the last two bars has no hole, every room and every door is connected and simply
    connected: closed level plays inside it shrink inside it. -/
theorem parts_simple {Rxy Rxz Ryz : Int → Int → Prop} (h : NoHole Ryz) :
    (∀ c, Legal Rxy Rxz Ryz c → Simple Level (Path Level (Legal Rxy Rxz Ryz) c)) ∧
      ∀ c, Door (Legal Rxy Rxz Ryz) c → Simple Level (Path Level (Door (Legal Rxy Rxz Ryz)) c) :=
  ⟨fun _ => (flat_legal h).simple, fun _ => (flat_doors h).simple⟩

end Bars

/-! ## No hole means that every piece of wall is held at the rim -/

section Rim
variable {F : Int → Int → Prop}

/-- Two cells of a flat maze share a side or a corner. -/
def Touch (a b : Int × Int) : Prop :=
  a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1

/-- The cell lies in the drawing with `w` rows and `h` columns. Everything else is rim. -/
def Inside (w h : Int) (c : Int × Int) : Prop := 0 ≤ c.1 ∧ c.1 < w ∧ 0 ≤ c.2 ∧ c.2 < h

theorem Side.touch {a b : Int × Int} (h : Side a b) : Touch a b := by
  unfold Side at h; unfold Touch; omega

/-- Going around a wall cell or around its neighbor in the next row is the same, if the cell to the
    right of one of them is not used. -/
theorem wind_next_row {S : Int × Int → Prop} {p q : Int}
    (free : ¬ S (p + 1, q) ∨ ¬ S (p + 1, q + 1)) {c d : Int × Int} {α : List (Int × Int)}
    (k : Play Side S c α d) : wind p q c α = wind (p + 1) q c α := by
  have no : ∀ {a b : Int × Int}, S a → S b →
      ¬ (a.1 = p + 1 ∧ a.2 = q ∧ b.1 = p + 1 ∧ b.2 = q + 1) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ sa sb ⟨rfl, rfl, rfl, rfl⟩
    exact free.elim (fun h => h sa) fun h => h sb
  induction k with
  | stop _ => rfl
  | @move c x d α s a k ih =>
    have := no s k.first; have := no k.first s
    have := cross_spec p q c x; have := cross_spec (p + 1) q c x
    have := beyond_spec q c; have := beyond_spec q x
    unfold Side at a
    simp only [wind]
    omega

/-- The same for the neighbor in the next column. The cell in the next column is a wall. -/
theorem wind_next_column {S : Int × Int → Prop} {p q : Int}
    (free : ¬ S (p, q + 1) ∨ ¬ S (p + 1, q + 1)) {c : Int × Int} {α : List (Int × Int)}
    (k : Play Side S c α c) : wind p q c α = wind p (q + 1) c α := by
  have no : ∀ {a b : Int × Int}, S a → S b →
      ¬ (a.1 = p ∧ a.2 = q + 1 ∧ b.1 = p + 1 ∧ b.2 = q + 1) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ sa sb ⟨rfl, rfl, rfl, rfl⟩
    exact free.elim (fun h => h sa) fun h => h sb
  let I : Int × Int → Int := fun a => if p < a.1 ∧ a.2 = q + 1 then 1 else 0
  have spec : ∀ a : Int × Int, (p < a.1 ∧ a.2 = q + 1 ∧ I a = 1) ∨
      (¬ (p < a.1 ∧ a.2 = q + 1) ∧ I a = 0) := by
    intro a; by_cases h : p < a.1 ∧ a.2 = q + 1
    · exact .inl ⟨h.1, h.2, if_pos h⟩
    · exact .inr ⟨h, if_neg h⟩
  have key : ∀ {c d α}, Play Side S c α d →
      wind p q c α - wind p (q + 1) c α = I d - I c := by
    intro c d α k
    induction k with
    | stop _ => simp [wind]
    | @move c x d α s a k ih =>
      have := no s k.first; have := no k.first s
      have := cross_spec p q c x; have := cross_spec p (q + 1) c x
      have := beyond_spec q c; have := beyond_spec q x
      have := beyond_spec (q + 1) c; have := beyond_spec (q + 1) x
      have := spec c; have := spec x
      unfold Side at a
      simp only [wind]
      omega
  have := key k
  omega

/-- A closed walk goes equally often around two wall cells that touch. -/
theorem wind_touch {S : Int × Int → Prop} {a b : Int × Int} (sa : ¬ S a) (sb : ¬ S b)
    (t : Touch a b) {c : Int × Int} {α : List (Int × Int)} (k : Play Side S c α c) :
    wind a.1 a.2 c α = wind b.1 b.2 c α := by
  have key : ∀ {a b : Int × Int}, ¬ S a → ¬ S b → Touch a b → a.1 ≤ b.1 →
      wind a.1 a.2 c α = wind b.1 b.2 c α := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ sa sb t le
    unfold Touch at t
    simp only at t le ⊢
    have hp : p' = p ∨ p' = p + 1 := by omega
    have hq : q' = q ∨ q' = q + 1 ∨ q = q' + 1 := by omega
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · rfl
    · exact wind_next_column (.inl sb) k
    · exact (wind_next_column (.inl sa) k).symm
    · exact wind_next_row (.inl sb) k
    · exact (wind_next_row (.inr sb) k).trans (wind_next_column (.inl sb) k)
    · exact (wind_next_column (.inl sa) k).symm.trans (wind_next_row (.inl sb) k)
  by_cases le : a.1 ≤ b.1
  · exact key sa sb t le
  · exact (key sb sa (by unfold Touch at *; omega) (by omega)).symm

/-- **Held walls leave no hole.** If from every wall cell one reaches the rim through wall cells
    that share sides or corners, the maze has no hole. -/
theorem held_no_hole {w h : Int} (fits : ∀ {a b}, F a b → Inside w h (a, b))
    (held : ∀ c : Int × Int, ¬ F c.1 c.2 → ∃ d, ¬ Inside w h d ∧
      Path Touch (fun c => ¬ F c.1 c.2) c d) : NoHole F := by
  have un : Unwound (fun c => F c.1 c.2) := by
    intro c α p q k out
    obtain ⟨d, hd, β, l⟩ := held (p, q) out
    have e : ∀ {a b β}, Play Touch (fun c => ¬ F c.1 c.2) a β b →
        wind a.1 a.2 c α = wind b.1 b.2 c α := by
      intro a b β l
      induction l with
      | stop _ => rfl
      | move n t l ih =>
        exact (wind_touch (S := fun c => F c.1 c.2) n l.first t k).trans ih
    rw [show wind p q c α = wind d.1 d.2 c α from e l]
    by_cases row : ∃ z, F d.1 z
    · obtain ⟨z, hz⟩ := row
      refine wind_column (fun y hy => hd ?_) k
      have h1 := fits hz; have h2 := fits hy
      unfold Inside at *; simp only at *; omega
    · exact wind_row (fun z hz => row ⟨z, hz⟩) k
  exact fun c α k => un.shrink k

/-- The same for walls that reach the rim through common sides, as in a plate that is cut right
    through. -/
theorem plate_no_hole {w h : Int} (fits : ∀ {a b}, F a b → Inside w h (a, b))
    (held : ∀ c : Int × Int, ¬ F c.1 c.2 → ∃ d, ¬ Inside w h d ∧
      Path Side (fun c => ¬ F c.1 c.2) c d) : NoHole F :=
  held_no_hole fits fun c hc => by
    obtain ⟨d, hd, α, k⟩ := held c hc
    exact ⟨d, hd, α, k.mono (fun _ => id) fun _ _ _ _ => Side.touch⟩

/-! ### The other direction -/

/-- There are no two functions on the plane with finite support that differ around exactly one
    cell. -/
theorem no_sheet (s v : Int → Int → Int) (p q lo : Int) (n : Nat) (hp : lo ≤ p ∧ p < lo + n)
    (hq : lo ≤ q ∧ q < lo + n) (s0 : ∀ j, s lo j = 0) (s1 : ∀ j, s (lo + n) j = 0)
    (v0 : ∀ i, v i lo = 0) (v1 : ∀ i, v i (lo + n) = 0)
    (law : ∀ i j, s i j - s (i + 1) j + v i (j + 1) - v i j = if i = p ∧ j = q then 1 else 0) :
    False := by
  let sum : Int → Nat → Int := fun i m => Nat.rec 0 (fun k r => r + s i (lo + k)) m
  have row : ∀ i m, sum i m - sum (i + 1) m + v i (lo + m) =
      if i = p ∧ q < lo + m then 1 else 0 := by
    intro i m
    induction m with
    | zero =>
      have := v0 i
      rw [if_neg (by omega)]
      show (0 : Int) - 0 + v i (lo + (0 : Nat)) = 0
      simpa using this
    | succ m ih =>
      have l := law i (lo + m)
      show (sum i m + s i (lo + m)) - (sum (i + 1) m + s (i + 1) (lo + m)) +
        v i (lo + (m + 1 : Nat)) = _
      have c : lo + ((m + 1 : Nat) : Int) = lo + m + 1 := by omega
      rw [c]
      split at ih <;> split at l <;> split <;> omega
  have zero : ∀ i, (∀ j, s i j = 0) → ∀ m, sum i m = 0 := by
    intro i h m
    induction m with
    | zero => rfl
    | succ m ih => show sum i m + s i (lo + m) = 0; rw [ih, h]; rfl
  have col : ∀ m : Nat, sum (lo + m) n = if p < lo + m then -1 else 0 := by
    intro m
    induction m with
    | zero =>
      rw [if_neg (by omega)]
      have : lo + ((0 : Nat) : Int) = lo := by omega
      rw [this]; exact zero lo s0 n
    | succ m ih =>
      have r := row (lo + m) n
      have c : lo + ((m + 1 : Nat) : Int) = lo + m + 1 := by omega
      rw [c, v1] at *
      split at ih <;> split at r <;> split <;> omega
  have := col n
  rw [zero _ s1 n, if_pos (by omega)] at this
  omega

/-- In a maze without a hole the open cells have a height that changes along every step by the
    crossing of the ray at a given wall cell. -/
theorem height (no : NoHole F) {p q : Int} (out : ¬ F p q) : ∃ H : Int × Int → Int,
    ∀ a b, F a.1 a.2 → F b.1 b.2 → Side a b → H b - H a = cross p q a b := by
  let S : Int × Int → Prop := fun c => F c.1 c.2
  let base : Int × Int → Int × Int := fun a => Classical.epsilon fun b => Path Side S a b
  have play : ∀ a, S a → ∃ α, Play Side S a α (base a) := fun a sa =>
    Classical.epsilon_spec (p := fun b => Path Side S a b) ⟨a, .here sa⟩
  have same : ∀ {a b}, S a → S b → Side a b → base a = base b := by
    intro a b sa sb s
    have : (fun c => Path Side S a c) = fun c => Path Side S b c := funext fun c => propext
      ⟨fun h => .step sb s.symm h, fun h => .step sa s h⟩
    show Classical.epsilon (fun c => Path Side S a c) = Classical.epsilon fun c => Path Side S b c
    rw [this]
  have one : ∀ {a b α β}, Play Side S a α b → Play Side S a β b → wind p q a α = wind p q a β :=
    fun h k => wind_same (S := S) out (same_of_closed Side.symm (fun h => no _ _ h) h k) h.first
  let α : Int × Int → List (Int × Int) := fun a => Classical.epsilon fun α => Play Side S a α (base a)
  have spec : ∀ a, S a → Play Side S a (α a) (base a) := fun a sa => Classical.epsilon_spec (play a sa)
  refine ⟨fun a => - wind p q a (α a), fun a b sa sb s => ?_⟩
  have k := spec b sb
  rw [← same sa sb s] at k
  have e : wind p q a (α a) = cross p q a b + wind p q b (α b) := one (spec a sa) (.move sa s k)
  show - wind p q b (α b) - - wind p q a (α a) = cross p q a b
  omega

/-- **No hole, so all walls are held.** In a maze without a hole one reaches the rim from every
    wall cell through wall cells that share sides or corners. -/
theorem NoHole.held (no : NoHole F) (w h : Int) (c : Int × Int) (hc : ¬ F c.1 c.2) :
    ∃ d, ¬ Inside w h d ∧ Path Touch (fun c => ¬ F c.1 c.2) c d := by
  refine Classical.byContradiction fun stuck => ?_
  obtain ⟨p, q⟩ := c
  -- the piece of wall that contains the cell
  let K : Int → Int → Prop := fun i j => Path Touch (fun c => ¬ F c.1 c.2) (p, q) (i, j)
  have inK : ∀ {i j}, K i j → 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < h := fun k =>
    Classical.byContradiction fun n => stuck ⟨(_, _), n, k⟩
  have grow : ∀ {i j i' j'}, K i j → Touch (i, j) (i', j') → ¬ K i' j' → F i' j' := by
    intro i j i' j' ⟨α, k⟩ t n
    refine Classical.byContradiction fun f => n ?_
    exact Path.trans ⟨α, k⟩ (.step k.last t (.here f))
  have K0 : K p q := .here hc
  obtain ⟨H, step⟩ := height (p := p) (q := q) no hc
  -- the blocks of two by two cells that touch this piece of wall
  let U : Int → Int → Prop := fun i j => K i j ∨ K (i + 1) j ∨ K i (j + 1) ∨ K (i + 1) (j + 1)
  have U0 : U p q := .inl K0
  have inU : ∀ {i j}, U i j → -1 ≤ i ∧ i < w ∧ -1 ≤ j ∧ j < h := by
    rintro i j (k | k | k | k) <;> have := inK k <;> omega
  -- what the height misses along a step, and only along steps that touch this piece of wall
  let gh : Int → Int → Int := fun i j => cross p q (i, j) (i, j + 1) - (H (i, j + 1) - H (i, j))
  let gv : Int → Int → Int := fun i j => cross p q (i, j) (i + 1, j) - (H (i + 1, j) - H (i, j))
  have edge_h : ∀ i j, (U i j ∧ ¬ U (i + 1) j) ∨ (¬ U i j ∧ U (i + 1) j) → gh (i + 1) j = 0 := by
    intro i j u
    have both : F (i + 1) j ∧ F (i + 1) (j + 1) := by
      rcases u with ⟨u, n⟩ | ⟨n, u⟩
      · have n1 : ¬ K (i + 1) j := fun k => n (.inl k)
        have n2 : ¬ K (i + 1) (j + 1) := fun k => n (.inr (.inr (.inl k)))
        rcases u with k | k | k | k
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact absurd k n1
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact absurd k n2
      · have n1 : ¬ K (i + 1) j := fun k => n (.inr (.inl k))
        have n2 : ¬ K (i + 1) (j + 1) := fun k => n (.inr (.inr (.inr k)))
        rcases u with k | k | k | k
        · exact absurd k n1
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact absurd k n2
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
    have := step (i + 1, j) (i + 1, j + 1) both.1 both.2 (.inr ⟨rfl, .inl rfl⟩)
    show cross p q (i + 1, j) (i + 1, j + 1) - (H (i + 1, j + 1) - H (i + 1, j)) = 0
    omega
  have edge_v : ∀ i j, (U i j ∧ ¬ U i (j + 1)) ∨ (¬ U i j ∧ U i (j + 1)) → gv i (j + 1) = 0 := by
    intro i j u
    have both : F i (j + 1) ∧ F (i + 1) (j + 1) := by
      rcases u with ⟨u, n⟩ | ⟨n, u⟩
      · have n1 : ¬ K i (j + 1) := fun k => n (.inl k)
        have n2 : ¬ K (i + 1) (j + 1) := fun k => n (.inr (.inl k))
        rcases u with k | k | k | k
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact absurd k n1
        · exact absurd k n2
      · have n1 : ¬ K i (j + 1) := fun k => n (.inr (.inr (.inl k)))
        have n2 : ¬ K (i + 1) (j + 1) := fun k => n (.inr (.inr (.inr k)))
        rcases u with k | k | k | k
        · exact absurd k n1
        · exact absurd k n2
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
        · exact ⟨grow k (by unfold Touch; simp only; omega) n1,
            grow k (by unfold Touch; simp only; omega) n2⟩
    have := step (i, j + 1) (i + 1, j + 1) both.1 both.2 (.inl ⟨rfl, .inl rfl⟩)
    show cross p q (i, j + 1) (i + 1, j + 1) - (H (i + 1, j + 1) - H (i, j + 1)) = 0
    omega
  have around : ∀ i j, gh i j - gh (i + 1) j + gv i (j + 1) - gv i j =
      if i = p ∧ j = q then -1 else 0 := by
    intro i j
    have := cross_spec p q (i, j) (i, j + 1); have := cross_spec p q (i + 1, j) (i + 1, j + 1)
    have := cross_spec p q (i, j) (i + 1, j); have := cross_spec p q (i, j + 1) (i + 1, j + 1)
    have := beyond_spec q (i, j); have := beyond_spec q (i, j + 1)
    have := beyond_spec q (i + 1, j); have := beyond_spec q (i + 1, j + 1)
    simp only [gh, gv] at *
    split <;> omega
  have hw := inK K0
  have outU : ∀ {i j}, i = -2 ∨ w ≤ i ∨ j = -2 ∨ h ≤ j → ¬ U i j := fun o u => by
    have := inU u; omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = w + h + 2 :=
    ⟨(w + h + 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  have dec : ∀ i j, Decidable (U i j) := fun _ _ => Classical.propDecidable _
  refine no_sheet (fun i j => if U i j then - gh i j else 0) (fun i j => if U i j then - gv i j else 0)
    p q (-2) n (by omega) (by omega) (fun j => if_neg (outU (i := -2) (j := j) (.inl rfl)))
    (fun j => if_neg (outU (i := -2 + n) (j := j) (by omega)))
    (fun i => if_neg (outU (i := i) (j := -2) (by omega)))
    (fun i => if_neg (outU (i := i) (j := -2 + n) (by omega))) (fun i j => ?_)
  have a := around i j
  have b := edge_h i j
  have c := edge_v i j
  show (if U i j then - gh i j else 0) - (if U (i + 1) j then - gh (i + 1) j else 0) +
    (if U i (j + 1) then - gv i (j + 1) else 0) - (if U i j then - gv i j else 0) = _
  by_cases u : U i j
  · rw [if_pos u, if_pos u]
    by_cases u1 : U (i + 1) j
    · rw [if_pos u1]
      by_cases u2 : U i (j + 1)
      · rw [if_pos u2]; split at a <;> omega
      · rw [if_neg u2]; have := c (.inl ⟨u, u2⟩); split at a <;> omega
    · rw [if_neg u1]
      have := b (.inl ⟨u, u1⟩)
      by_cases u2 : U i (j + 1)
      · rw [if_pos u2]; split at a <;> omega
      · rw [if_neg u2]; have := c (.inl ⟨u, u2⟩); split at a <;> omega
  · have off : ¬ (i = p ∧ j = q) := by rintro ⟨rfl, rfl⟩; exact u U0
    rw [if_neg u, if_neg u, if_neg off]
    have z1 : (if U (i + 1) j then - gh (i + 1) j else 0) = 0 := by
      by_cases u1 : U (i + 1) j
      · rw [if_pos u1, b (.inr ⟨u, u1⟩)]; rfl
      · exact if_neg u1
    have z2 : (if U i (j + 1) then - gv i (j + 1) else 0) = 0 := by
      by_cases u2 : U i (j + 1)
      · rw [if_pos u2, c (.inr ⟨u, u2⟩)]; rfl
      · exact if_neg u2
    rw [z1, z2]; rfl

/-- **What a hole is.** A drawing has no hole exactly when every piece of wall is held at the rim,
    where pieces of wall hold each other at sides and at corners. -/
theorem no_hole_iff {w h : Int} (fits : ∀ {a b}, F a b → Inside w h (a, b)) :
    NoHole F ↔ ∀ c : Int × Int, ¬ F c.1 c.2 → ∃ d, ¬ Inside w h d ∧
      Path Touch (fun c => ¬ F c.1 c.2) c d :=
  ⟨fun no => no.held w h, held_no_hole fits⟩

/-- A full rectangle has no hole. -/
theorem rectangle (w h : Int) : NoHole fun a b => 0 ≤ a ∧ a < w ∧ 0 ≤ b ∧ b < h :=
  plate_no_hole (w := w) (h := h) id fun c hc => ⟨c, hc, .here hc⟩

/-- A square of three by three cells with a wall in the middle has a hole. -/
theorem pillar : ¬ NoHole fun a b => (0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b ∧ b ≤ 2) ∧ ¬ (a = 1 ∧ b = 1) := by
  intro no
  have := no.unwound (0, 0) [(1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0)] 1 1
    (by repeat' first | exact .stop (by decide) | refine .move (by decide) (by unfold Side; decide) ?_)
    (by decide)
  exact absurd this (by decide)

end Rim

/-! ## An example with a loop -/

/-- The first face of the smallest example. -/
def CombY (x y : Int) : Prop := (x = 0 ∧ 0 ≤ y ∧ y ≤ 2) ∨ (x = 1 ∧ (y = 0 ∨ y = 2))

/-- The second face of the smallest example. -/
def CombZ (x z : Int) : Prop := (x = 0 ∧ (z = 0 ∨ z = 2)) ∨ (x = 1 ∧ 0 ≤ z ∧ z ≤ 2)

/-- The third face of the smallest example, a full square. -/
def Square (y z : Int) : Prop := 0 ≤ y ∧ y < 3 ∧ 0 ≤ z ∧ z < 3

theorem combs_no_hole : NoHole CombY ∧ NoHole CombZ ∧ NoHole Square := by
  refine ⟨plate_no_hole (w := 2) (h := 3) ?_ ?_, plate_no_hole (w := 2) (h := 3) ?_ ?_,
    rectangle 3 3⟩
  · intro a b k; unfold CombY at k; unfold Inside; simp only; omega
  · rintro ⟨a, b⟩ k
    by_cases o : Inside 2 3 (a, b)
    · refine ⟨(2, 1), by unfold Inside; decide, .step k ?_ (.here (by unfold CombY; decide))⟩
      unfold CombY at k; unfold Inside at o; unfold Side; simp only at *; omega
    · exact ⟨_, o, .here k⟩
  · intro a b k; unfold CombZ at k; unfold Inside; simp only; omega
  · rintro ⟨a, b⟩ k
    by_cases o : Inside 2 3 (a, b)
    · refine ⟨(-1, 1), by unfold Inside; decide, .step k ?_ (.here (by unfold CombZ; decide))⟩
      unfold CombZ at k; unfold Inside at o; unfold Side; simp only at *; omega
    · exact ⟨_, o, .here k⟩

/-- The twelve steps of the smallest example. -/
def twelve : List Pos :=
  [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨1, 2, 0⟩, ⟨1, 2, 1⟩, ⟨1, 2, 2⟩, ⟨0, 2, 2⟩, ⟨0, 1, 2⟩, ⟨0, 0, 2⟩,
    ⟨1, 0, 2⟩, ⟨1, 0, 1⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩]

/-- **A graph with a loop.** Three faces without a hole, and a closed play of twelve steps that does
    not shrink. Its walk passes four different doors. -/
theorem ring : Play Near (Legal CombY CombZ Square) ⟨0, 0, 0⟩ twelve ⟨0, 0, 0⟩ ∧
    ¬ Homotopic Near (Legal CombY CombZ Square) ⟨0, 0, 0⟩ twelve [] := by
  have play : Play Near (Legal CombY CombZ Square) ⟨0, 0, 0⟩ twelve ⟨0, 0, 0⟩ := by
    unfold twelve
    repeat' first
      | exact .stop (by unfold Legal CombY CombZ Square; decide)
      | refine .move (by unfold Legal CombY CombZ Square; decide) (by unfold Near; decide) ?_
  refine ⟨play, fun z => ?_⟩
  have door : ∀ y z, (y = 0 ∨ y = 2) → (z = 0 ∨ z = 2) →
      Door (Legal CombY CombZ Square) ⟨0, y, z⟩ := by
    rintro y z (rfl | rfl) (rfl | rfl) <;> unfold Door Legal CombY CombZ Square up <;> decide
  have apart : ∀ {c d} (h : Door (Legal CombY CombZ Square) c)
      (k : Door (Legal CombY CombZ Square) d), c ≠ d → piece c h ≠ piece d k := by
    intro c d h k ne e
    obtain ⟨α, l⟩ := piece_eq.mp e
    cases l with
    | stop _ => exact ne rfl
    | move _ a l =>
      have h' := l.first
      unfold Door Legal CombY CombZ Square up at h h'
      unfold Level Near at a
      simp only at h h'
      omega
  have d1 := door 2 0 (.inr rfl) (.inl rfl)
  have d2 := door 2 2 (.inr rfl) (.inr rfl)
  have d3 := door 0 2 (.inl rfl) (.inr rfl)
  have d4 := door 0 0 (.inl rfl) (.inl rfl)
  have t : trace (Legal CombY CombZ Square) ⟨0, 0, 0⟩ twelve =
      [(piece _ d1, true), (piece _ d2, false), (piece _ d3, true), (piece _ d4, false)] := by
    let P := Legal CombY CombZ Square
    have u1 : pass P ⟨0, 2, 0⟩ ⟨1, 2, 0⟩ = [(piece _ d1, true)] := pass_up d1
    have u2 : pass P ⟨1, 2, 2⟩ ⟨0, 2, 2⟩ = [(piece _ d2, false)] := pass_down d2
    have u3 : pass P ⟨0, 0, 2⟩ ⟨1, 0, 2⟩ = [(piece _ d3, true)] := pass_up d3
    have u4 : pass P ⟨1, 0, 0⟩ ⟨0, 0, 0⟩ = [(piece _ d4, false)] := pass_down d4
    have level : ∀ x y z y' z', pass P ⟨x, y, z⟩ ⟨x, y', z'⟩ = [] := fun _ _ _ _ _ =>
      pass_level rfl
    unfold twelve
    simp only [trace, level, P] at u1 u2 u3 u4 ⊢
    rw [u1, u2, u3, u4]
    rfl
  have r := ((nothing_but_graphs combs_no_hole.2.2).shrinks_iff play).mp z
  rw [t, reduce_of_noTurn] at r
  · cases r
  · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, trivial⟩
    · exact apart d2 d1 (by decide) (congrArg Prod.fst e)
    · exact apart d3 d2 (by decide) (congrArg Prod.fst e)
    · exact apart d4 d3 (by decide) (congrArg Prod.fst e)

end OnlyGraphs
