-- WORK IN PROGRESS: 0 sorry left
-- Done: the key lemma, a maze without a hole cut by a set of rows and a set of columns has no hole. Open: graph of rooms, plays are walks, rim criterion.
import StepGraphs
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

theorem cross_square {p q : Int} {c d e f : Int × Int} (hc : ¬ (c.1 = p ∧ c.2 = q))
    (hd : ¬ (d.1 = p ∧ d.2 = q)) (he : ¬ (e.1 = p ∧ e.2 = q)) (hf : ¬ (f.1 = p ∧ f.2 = q))
    (cd : Side c d) (de : Side d e) (cf : Side c f) (fe : Side f e) :
    cross p q c d + cross p q d e = cross p q c f + cross p q f e := by
  have := beyond_spec q c; have := beyond_spec q d; have := beyond_spec q e
  have := beyond_spec q f
  have := cross_spec p q c d; have := cross_spec p q d e; have := cross_spec p q c f
  have := cross_spec p q f e
  unfold Side at *
  rcases cd with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rcases fe with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega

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
  ∀ {c α p q}, Play Side S c α c → ¬ S (p, q) → wind p q c α = 0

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
    · exact h (k.mono (fun _ s => s.2.2) (fun _ _ _ _ a => a)) (fun f => out ⟨ha, hb, f⟩)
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
  | @move c x d α s a k ih =>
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
    simp only [List.length_cons, List.length_append, List.length_nil] at len
    by_cases e : d = f
    · subst e
      have := ih d β (by omega) kb
      exact (Homotopic.cons sd td (this.right [t])).trans (.back [] sd td)
    have ne : ¬ (d.1 = f.1 ∧ d.2 = f.2) := fun h => e (Prod.ext h.1 h.2)
    by_cases ss : S (t.1 - 1, t.2 - 1)
    · -- push the corner at `t` across an open block
      have ds : Side d (t.1 - 1, t.2 - 1) := by unfold Side at *; simp only; omega
      have fs : Side f (t.1 - 1, t.2 - 1) := by unfold Side at *; simp only; omega
      have loop : Play Side S d (β ++ [(t.1 - 1, t.2 - 1), d]) d :=
        kb.append (.move sf fs (.move ss ds.symm (.stop sd)))
      have ld := lo d md; have lf := lo f mf; have lt := lo t mt
      have z : Homotopic Side S d (β ++ [(t.1 - 1, t.2 - 1), d]) [] := by
        refine ih' d _ ?_ ?_ ?_ loop
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · simp only [size, size_append] at sz ⊢
          unfold Side at td ft
          have b1 : 1 ≤ t.1 - L ∧ 1 ≤ t.2 - L := by omega
          have n1 := Int.toNat_of_nonneg (a := t.1 - L + (t.2 - L)) (by omega)
          have n2 := Int.toNat_of_nonneg (a := t.1 - 1 - L + (t.2 - 1 - L)) (by omega)
          omega
        · intro x mx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
          rcases mx with mx | rfl | rfl
          · exact lo x (by simp [mx])
          · unfold Side at td ft; simp only; omega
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
      have w := un (Play.move st td k) ss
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
      unfold Side at td ft
      omega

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

end OnlyGraphs
