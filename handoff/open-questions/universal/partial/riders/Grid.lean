-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import HiddenTeams
namespace HiddenRiders

/-! ## Five points of a square grid cannot be joined without crossing -/

/-- A step on the square grid: one unit along a row or a column, or none. -/
def Step (p q : Int × Int) : Prop :=
  (q.2 = p.2 ∧ (q.1 = p.1 ∨ q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) ∨
  (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1))

/-- `Trail a l b`: the points of `l`, taken in order after `a`, lead by steps from `a` to `b`. -/
def Trail (a : Int × Int) : List (Int × Int) → Int × Int → Prop
  | [], b => a = b
  | c :: l, b => Step a c ∧ Trail c l b

/-- The sum of `f` over the steps of a walk. -/
def along (f : Int × Int → Int × Int → Nat) (a : Int × Int) : List (Int × Int) → Nat
  | [] => 0
  | c :: l => f a c + along f c l

open Classical in
/-- 1 if the proposition holds and 0 otherwise. -/
noncomputable def one (P : Prop) : Nat := if P then 1 else 0

theorem one_yes {P : Prop} (h : P) : one P = 1 := if_pos h
theorem one_no {P : Prop} (h : ¬P) : one P = 0 := if_neg h

theorem one_spec (P : Prop) : (P ∧ one P = 1) ∨ (¬P ∧ one P = 0) := by
  by_cases h : P
  · exact Or.inl ⟨h,one_yes h⟩
  · exact Or.inr ⟨h,one_no h⟩

/-- The step `p q` goes right from the same point from which `r s` goes down, or up from the
point from which `r s` goes left. Directions of travel do not matter. This counts the crossings of
`p q` with a copy of `r s` shifted by half a unit in both directions. -/
noncomputable def cross (p q r s : Int × Int) : Nat :=
  one ((p.1 ≠ q.1 ∧ r.2 ≠ s.2 ∧ (r.1 = p.1 ∨ r.1 = q.1) ∧ r.1 ≤ p.1 ∧ r.1 ≤ q.1 ∧
      (r.2 = p.2 ∨ s.2 = p.2) ∧ r.2 ≤ p.2 ∧ s.2 ≤ p.2) ∨
    (p.2 ≠ q.2 ∧ r.1 ≠ s.1 ∧ (r.2 = p.2 ∨ r.2 = q.2) ∧ r.2 ≤ p.2 ∧ r.2 ≤ q.2 ∧
      (r.1 = p.1 ∨ s.1 = p.1) ∧ r.1 ≤ p.1 ∧ s.1 ≤ p.1))

/-- The shifted step `r s` crosses the ray that leaves `p` to the right. -/
noncomputable def ray (p r s : Int × Int) : Nat :=
  one (r.2 ≠ s.2 ∧ p.1 ≤ r.1 ∧ (r.2 = p.2 ∨ s.2 = p.2) ∧ r.2 ≤ p.2 ∧ s.2 ≤ p.2)

/-- The correction at an end `r` of the second walk, for a step `p q` of the first. -/
noncomputable def edge (r p q : Int × Int) : Nat :=
  one (p.2 ≠ q.2 ∧ p.1 ≤ r.1 ∧ (r.2 = p.2 ∨ r.2 = q.2) ∧ r.2 ≤ p.2 ∧ r.2 ≤ q.2)

/-- The step `p q` uses the edge to the right of `r` or the edge below `r`. -/
noncomputable def low (r p q : Int × Int) : Nat :=
  one ((p.1 ≠ q.1 ∧ p.2 = r.2 ∧ (p.1 = r.1 ∨ q.1 = r.1) ∧ r.1 ≤ p.1 ∧ r.1 ≤ q.1) ∨
    (p.2 ≠ q.2 ∧ p.1 = r.1 ∧ (p.2 = r.2 ∨ q.2 = r.2) ∧ p.2 ≤ r.2 ∧ q.2 ≤ r.2))

/-- The step `p q` uses the edge to the left of `r` or the edge above `r`. -/
noncomputable def high (r p q : Int × Int) : Nat :=
  one ((p.1 ≠ q.1 ∧ p.2 = r.2 ∧ (p.1 = r.1 ∨ q.1 = r.1) ∧ p.1 ≤ r.1 ∧ q.1 ≤ r.1) ∨
    (p.2 ≠ q.2 ∧ p.1 = r.1 ∧ (p.2 = r.2 ∨ q.2 = r.2) ∧ r.2 ≤ p.2 ∧ r.2 ≤ q.2))

theorem one_congr {P Q : Prop} (h : P ↔ Q) : one P = one Q := by rw [propext h]

theorem Step.back {p q : Int × Int} (h : Step p q) : Step q p := by unfold Step at *; omega

theorem cross_left {p q : Int × Int} (k : Step p q) (r s : Int × Int) :
    cross q p r s = cross p q r s :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)
theorem cross_right (p q : Int × Int) {r s : Int × Int} (k : Step r s) :
    cross p q s r = cross p q r s :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)
theorem ray_right (p : Int × Int) {r s : Int × Int} (k : Step r s) : ray p s r = ray p r s :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)
theorem edge_back (r : Int × Int) {p q : Int × Int} (k : Step p q) : edge r q p = edge r p q :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)
theorem low_back (r : Int × Int) {p q : Int × Int} (k : Step p q) : low r q p = low r p q :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)
theorem high_back (r : Int × Int) {p q : Int × Int} (k : Step p q) : high r q p = high r p q :=
  one_congr (by unfold Step at k; constructor <;> intro h <;> omega)

/-- Up to its direction a step is a rest, a unit to the right or a unit up. -/
theorem Step.cases {p q : Int × Int} (h : Step p q) {P : Int × Int → Int × Int → Prop}
    (sym : ∀ {p q}, Step p q → P p q → P q p) (stay : ∀ x y, P (x,y) (x,y))
    (right : ∀ x y, P (x,y) (x+1,y)) (up : ∀ x y, P (x,y) (x,y+1)) : P p q := by
  have back := h.back
  obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q
  simp only [Step] at h
  rcases h with ⟨h1,h2|h2|h2⟩ | ⟨h1,h2|h2⟩ <;> subst h1 <;> subst h2
  · exact stay _ _
  · exact right _ _
  · exact sym back (right _ _)
  · exact up _ _
  · exact sym back (up _ _)

section
variable (x y z w : Int) (r : Int × Int)

theorem cross_0 : cross (x,y) (x,y) r s = 0 := by apply one_no; intro h; simp at h
theorem cross_0' : cross p q (x,y) (x,y) = 0 := by apply one_no; intro h; simp at h
theorem cross_rr : cross (x,y) (x+1,y) (z,w) (z+1,w) = 0 := by apply one_no; intro h; simp at h
theorem cross_uu : cross (x,y) (x,y+1) (z,w) (z,w+1) = 0 := by apply one_no; intro h; simp at h
theorem cross_ru : cross (x,y) (x+1,y) (z,w) (z,w+1) = one (z = x ∧ w+1 = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem cross_ur : cross (x,y) (x,y+1) (z,w) (z+1,w) = one (z+1 = x ∧ w = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem ray_0 : ray r (x,y) (x,y) = 0 := by apply one_no; intro h; simp at h
theorem ray_r : ray r (x,y) (x+1,y) = 0 := by apply one_no; intro h; simp at h
theorem ray_u : ray r (x,y) (x,y+1) = one (r.1 ≤ x ∧ y+1 = r.2) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem edge_0 : edge r (x,y) (x,y) = 0 := by apply one_no; intro h; simp at h
theorem edge_r : edge r (x,y) (x+1,y) = 0 := by apply one_no; intro h; simp at h
theorem edge_u : edge r (x,y) (x,y+1) = one (x ≤ r.1 ∧ r.2 = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem low_0 : low r (x,y) (x,y) = 0 := by apply one_no; intro h; simp at h
theorem low_r : low r (x,y) (x+1,y) = one (r.1 = x ∧ r.2 = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem low_u : low r (x,y) (x,y+1) = one (r.1 = x ∧ r.2 = y+1) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem high_0 : high r (x,y) (x,y) = 0 := by apply one_no; intro h; simp at h
theorem high_r : high r (x,y) (x+1,y) = one (r.1 = x+1 ∧ r.2 = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
theorem high_u : high r (x,y) (x,y+1) = one (r.1 = x ∧ r.2 = y) :=
  one_congr (by dsimp only; constructor <;> intro h <;> omega)
end

macro "settle" : tactic => `(tactic|
  (simp only [cross_0,cross_0',cross_rr,cross_uu,cross_ru,cross_ur,ray_0,ray_r,ray_u,edge_0,edge_r,
    edge_u,low_0,low_r,low_u,high_0,high_r,high_u,one] <;> (repeat' split) <;> omega))

theorem local_ray {p q r s : Int × Int} (h : Step p q) (k : Step r s) :
    (cross p q r s + ray p r s + ray q r s + edge r p q + edge s p q) % 2 = 0 := by
  refine h.cases (P := fun p q =>
    (cross p q r s + ray p r s + ray q r s + edge r p q + edge s p q) % 2 = 0) ?_ ?_ ?_ ?_
  · intro p q h e
    rw [cross_left h,edge_back _ h,edge_back _ h]; omega
  all_goals
    intro x y
    refine k.cases (P := fun r s => (cross (x,y) _ r s + ray (x,y) r s + ray _ r s +
      edge r (x,y) _ + edge s (x,y) _) % 2 = 0) ?_ ?_ ?_ ?_
    · intro r s k e
      rw [cross_right _ _ k,ray_right (x,y) k]
      try rw [ray_right (x+1,y) k]
      try rw [ray_right (x,y+1) k]
      omega
    all_goals intro z w; settle

theorem local_turn {p q r s : Int × Int} (h : Step p q) (k : Step r s) :
    (cross p q r s + cross r s p q + low r p q + low s p q + high p r s + high q r s) % 2 = 0 := by
  refine h.cases (P := fun p q => (cross p q r s + cross r s p q + low r p q + low s p q +
    high p r s + high q r s) % 2 = 0) ?_ ?_ ?_ ?_
  · intro p q h e
    rw [cross_left h,cross_right _ _ h,low_back _ h,low_back _ h]; omega
  all_goals
    intro x y
    refine k.cases (P := fun r s => (cross (x,y) _ r s + cross r s (x,y) _ + low r (x,y) _ +
      low s (x,y) _ + high (x,y) r s + high _ r s) % 2 = 0) ?_ ?_ ?_ ?_
    · intro r s k e
      rw [cross_right _ _ k,cross_left k,high_back (x,y) k]
      try rw [high_back (x+1,y) k]
      try rw [high_back (x,y+1) k]
      omega
    all_goals intro z w; settle

/-- The number of ends of a step at `r` has the parity of the number of its edges at `r`. -/
theorem local_degree {p q : Int × Int} (r : Int × Int) (h : Step p q) :
    (low r p q + high r p q + one (r = p) + one (r = q)) % 2 = 0 := by
  obtain ⟨r1,r2⟩ := r
  refine h.cases (P := fun p q => (low (r1,r2) p q + high (r1,r2) p q + one ((r1,r2) = p) +
    one ((r1,r2) = q)) % 2 = 0) ?_ ?_ ?_ ?_
  · intro p q h e
    rw [low_back _ h,high_back _ h]; omega
  all_goals intro x y; simp only [Prod.mk.injEq]; settle
theorem low_end {r p q : Int × Int} (h : Step p q) (n1 : r ≠ p) (n2 : r ≠ q) : low r p q = 0 := by
  apply one_no
  intro k
  apply n1
  have n3 : ¬(r.1 = q.1 ∧ r.2 = q.2) := fun e => n2 (Prod.ext e.1 e.2)
  unfold Step at h
  apply Prod.ext <;> omega

theorem high_end {r p q : Int × Int} (h : Step p q) (n1 : r ≠ p) (n2 : r ≠ q) :
    high r p q = 0 := by
  apply one_no
  intro k
  apply n1
  have n3 : ¬(r.1 = q.1 ∧ r.2 = q.2) := fun e => n2 (Prod.ext e.1 e.2)
  unfold Step at h
  apply Prod.ext <;> omega

/-- Steps without a common end do not cross. -/
theorem cross_end {p q r s : Int × Int} (h : Step p q) (k : Step r s) (n1 : p ≠ r) (n2 : p ≠ s)
    (n3 : q ≠ r) (n4 : q ≠ s) : cross p q r s = 0 := by
  apply one_no
  intro c
  have m1 : ¬(p.1 = r.1 ∧ p.2 = r.2) := fun e => n1 (Prod.ext e.1 e.2)
  have m2 : ¬(p.1 = s.1 ∧ p.2 = s.2) := fun e => n2 (Prod.ext e.1 e.2)
  have m3 : ¬(q.1 = r.1 ∧ q.2 = r.2) := fun e => n3 (Prod.ext e.1 e.2)
  have m4 : ¬(q.1 = s.1 ∧ q.2 = s.2) := fun e => n4 (Prod.ext e.1 e.2)
  clear n1 n2 n3 n4
  unfold Step at h k
  rcases c with c | c <;> omega

/-! ### Whole walks -/

variable {a b c d : Int × Int} {l m : List (Int × Int)}

/-- The crossings of a walk from `a` with the shifted copy of a walk from `c`. -/
noncomputable def meets (a : Int × Int) (l : List (Int × Int)) (c : Int × Int)
    (m : List (Int × Int)) : Nat := along (fun p q => along (cross p q) c m) a l

theorem along_add (f g : Int × Int → Int × Int → Nat) :
    ∀ (l : List (Int × Int)) (a : Int × Int),
      along (fun p q => f p q + g p q) a l = along f a l + along g a l
  | [], _ => rfl
  | c :: l, a => by
    show f a c + g a c + along _ c l = f a c + along f c l + (g a c + along g c l)
    rw [along_add f g l c]; omega

theorem along_zero : ∀ (l : List (Int × Int)) (a : Int × Int), along (fun _ _ => 0) a l = 0
  | [], _ => rfl
  | c :: l, a => by show 0 + along _ c l = 0; rw [along_zero l c]

theorem along_swap (f : Int × Int → Int × Int → Int × Int → Int × Int → Nat) (c : Int × Int)
    (m : List (Int × Int)) : ∀ (l : List (Int × Int)) (a : Int × Int),
      along (fun p q => along (f p q) c m) a l = along (fun r s => along (fun p q => f p q r s) a l) c m
  | [], _ => (along_zero m c).symm
  | e :: l, a => by
    show along (f a e) c m + along (fun p q => along (f p q) c m) e l = _
    rw [along_swap f c m l e,← along_add]
    rfl

theorem along_none {f : Int × Int → Int × Int → Nat} : ∀ {l : List (Int × Int)} {a : Int × Int},
    Trail a l b → (∀ p q, Step p q → p ∈ a :: l → q ∈ a :: l → f p q = 0) → along f a l = 0
  | [], _, _, _ => rfl
  | c :: l, a, t, h => by
    show f a c + along f c l = 0
    rw [h a c t.1 (List.mem_cons_self _ _) (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),
      along_none t.2 fun p q s x y => h p q s (List.mem_cons_of_mem _ x) (List.mem_cons_of_mem _ y)]

theorem step_ray {p q : Int × Int} (h : Step p q) :
    ∀ {m : List (Int × Int)} {c : Int × Int}, Trail c m d →
      (along (cross p q) c m + along (ray p) c m + along (ray q) c m + edge c p q + edge d p q) % 2 = 0
  | [], c, t => by
    have t : c = d := t
    subst t
    show (0 + 0 + 0 + edge c p q + edge c p q) % 2 = 0
    omega
  | e :: m, c, t => by
    have a := local_ray h t.1
    have b := step_ray h t.2
    show (cross p q c e + along _ e m + (ray p c e + along _ e m) + (ray q c e + along _ e m) +
      edge c p q + edge d p q) % 2 = 0
    omega

/-- The crossings of two walks are fixed by what happens at their ends. -/
theorem walk_ray (k : Trail c m d) : ∀ {l : List (Int × Int)} {a : Int × Int}, Trail a l b →
    (meets a l c m + along (ray a) c m + along (ray b) c m + along (edge c) a l +
      along (edge d) a l) % 2 = 0
  | [], a, t => by
    have t : a = b := t
    subst t
    show (0 + along (ray a) c m + along (ray a) c m + 0 + 0) % 2 = 0
    omega
  | e :: l, a, t => by
    have x := step_ray t.1 k
    have y := walk_ray k t.2
    show (along (cross a e) c m + meets e l c m + along (ray a) c m + along (ray b) c m +
      (edge c a e + along (edge c) e l) + (edge d a e + along (edge d) e l)) % 2 = 0
    omega

theorem step_turn {p q : Int × Int} (h : Step p q) :
    ∀ {m : List (Int × Int)} {c : Int × Int}, Trail c m d →
      (along (cross p q) c m + along (fun r s => cross r s p q) c m + low c p q + low d p q +
        along (high p) c m + along (high q) c m) % 2 = 0
  | [], c, t => by
    have t : c = d := t
    subst t
    show (0 + 0 + low c p q + low c p q + 0 + 0) % 2 = 0
    omega
  | e :: m, c, t => by
    have a := local_turn h t.1
    have b := step_turn h t.2
    show (cross p q c e + along _ e m + (cross c e p q + along _ e m) + low c p q + low d p q +
      (high p c e + along _ e m) + (high q c e + along _ e m)) % 2 = 0
    omega

theorem walk_turn_aux (k : Trail c m d) : ∀ {l : List (Int × Int)} {a : Int × Int}, Trail a l b →
    (meets a l c m + along (fun p q => along (fun r s => cross r s p q) c m) a l + along (low c) a l +
      along (low d) a l + along (high a) c m + along (high b) c m) % 2 = 0
  | [], a, t => by
    have t : a = b := t
    subst t
    show (0 + 0 + 0 + 0 + along (high a) c m + along (high a) c m) % 2 = 0
    omega
  | e :: l, a, t => by
    have x := step_turn t.1 k
    have y := walk_turn_aux k t.2
    show (along (cross a e) c m + meets e l c m + (along (fun r s => cross r s a e) c m + along _ e l) +
      (low c a e + along (low c) e l) + (low d a e + along (low d) e l) + along (high a) c m +
      along (high b) c m) % 2 = 0
    omega

/-- Exchanging two walks changes the number of crossings only by what happens at their ends. -/
theorem walk_turn (t : Trail a l b) (k : Trail c m d) :
    (meets a l c m + meets c m a l + along (low c) a l + along (low d) a l + along (high a) c m +
      along (high b) c m) % 2 = 0 := by
  have x := walk_turn_aux k t
  have e := along_swap (fun p q r s => cross r s p q) c m l a
  rw [e] at x
  exact x

theorem walk_degree (r : Int × Int) : ∀ {l : List (Int × Int)} {a : Int × Int}, Trail a l b →
    (along (low r) a l + along (high r) a l + one (r = a) + one (r = b)) % 2 = 0
  | [], a, t => by
    have t : a = b := t
    subst t
    show (0 + 0 + one (r = a) + one (r = a)) % 2 = 0
    omega
  | e :: l, a, t => by
    have x := local_degree r t.1
    have y := walk_degree r t.2
    show (low r a e + along (low r) e l + (high r a e + along (high r) e l) + one (r = a) +
      one (r = b)) % 2 = 0
    omega

theorem low_away {r : Int × Int} (t : Trail a l b) (n : r ∉ a :: l) : along (low r) a l = 0 :=
  along_none t fun _ _ s hp hq => low_end s (fun e => n (e ▸ hp)) (fun e => n (e ▸ hq))

theorem high_away {r : Int × Int} (t : Trail a l b) (n : r ∉ a :: l) : along (high r) a l = 0 :=
  along_none t fun _ _ s hp hq => high_end s (fun e => n (e ▸ hp)) (fun e => n (e ▸ hq))

/-- Walks without a common point do not cross. -/
theorem meets_none (t : Trail a l b) (k : Trail c m d)
    (n : ∀ p, p ∈ a :: l → p ∈ c :: m → False) : meets a l c m = 0 :=
  along_none t fun p q s hp hq => along_none k fun _ _ u hr hw =>
    cross_end s u (fun e => n p hp (e ▸ hr)) (fun e => n p hp (e ▸ hw)) (fun e => n q hq (e ▸ hr))
      (fun e => n q hq (e ▸ hw))

theorem end_mem : ∀ {l : List (Int × Int)} {a : Int × Int}, Trail a l b → b ∈ a :: l
  | [], _, t => by cases t; exact List.mem_cons_self _ _
  | _ :: _, _, t => List.mem_cons_of_mem _ (end_mem t.2)

/-- **Five points of a square grid cannot all be joined without crossing.** Ten walks, one for each
pair of five points, always include two that share a grid point although their pairs have no point
in common. -/
theorem five_points (x : Fin 5 → Int × Int) (L : Fin 5 → Fin 5 → List (Int × Int))
    (walk : ∀ i j, i ≠ j → Trail (x i) (L i j) (x j))
    (apart : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ p, p ∈ x i :: L i j → p ∈ x k :: L k l → False) : False := by
  -- the walks from point 0 to the points i, j, k, l and two walks that close them
  have split : ∀ i j k l : Fin 5, 0 ≠ i → 0 ≠ j → 0 ≠ k → 0 ≠ l → i ≠ j → k ≠ l → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l →
      (meets (x 0) (L 0 i) (x 0) (L 0 k) + meets (x 0) (L 0 i) (x 0) (L 0 l) +
        meets (x 0) (L 0 j) (x 0) (L 0 k) + meets (x 0) (L 0 j) (x 0) (L 0 l)) % 2 = 0 := by
    intro i j k l oi oj ok ol ij kl ik il jk jl
    have a1 := walk_ray (walk 0 k ok) (walk 0 i oi)
    have a2 := walk_ray (walk k l kl) (walk 0 i oi)
    have a3 := walk_ray (walk 0 l ol) (walk 0 i oi)
    have b1 := walk_ray (walk 0 k ok) (walk i j ij)
    have b2 := walk_ray (walk k l kl) (walk i j ij)
    have b3 := walk_ray (walk 0 l ol) (walk i j ij)
    have c1 := walk_ray (walk 0 k ok) (walk 0 j oj)
    have c2 := walk_ray (walk k l kl) (walk 0 j oj)
    have c3 := walk_ray (walk 0 l ol) (walk 0 j oj)
    rw [meets_none (walk 0 i oi) (walk k l kl) (apart _ _ _ _ oi kl ok ol ik il)] at a2
    rw [meets_none (walk i j ij) (walk 0 k ok)
      (apart _ _ _ _ ij ok (Ne.symm oi) ik (Ne.symm oj) jk)] at b1
    rw [meets_none (walk i j ij) (walk k l kl) (apart _ _ _ _ ij kl ik il jk jl)] at b2
    rw [meets_none (walk i j ij) (walk 0 l ol)
      (apart _ _ _ _ ij ol (Ne.symm oi) il (Ne.symm oj) jl)] at b3
    rw [meets_none (walk 0 j oj) (walk k l kl) (apart _ _ _ _ oj kl ok ol jk jl)] at c2
    omega
  have off : ∀ i j k : Fin 5, i ≠ j → k ≠ i → k ≠ j → x k ∉ x i :: L i j := by
    intro i j k ij ki kj m
    have : ∃ l : Fin 5, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
      have : ∀ i j k : Fin 5, (0 ≠ i ∧ 0 ≠ j ∧ 0 ≠ k) ∨ (1 ≠ i ∧ 1 ≠ j ∧ 1 ≠ k) ∨
        (2 ≠ i ∧ 2 ≠ j ∧ 2 ≠ k) ∨ (3 ≠ i ∧ 3 ≠ j ∧ 3 ≠ k) := by decide
      rcases this i j k with h | h | h | h <;> exact ⟨_,h⟩
    obtain ⟨l,li,lj,lk⟩ := this
    exact apart i j k l ij (Ne.symm lk) (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) _ m
      (List.mem_cons_self _ _)
  have turn : ∀ i j : Fin 5, 0 ≠ i → 0 ≠ j → i ≠ j →
      (meets (x 0) (L 0 i) (x 0) (L 0 j) + meets (x 0) (L 0 j) (x 0) (L 0 i) +
        along (low (x 0)) (x 0) (L 0 i) + along (high (x 0)) (x 0) (L 0 j)) % 2 = 0 := by
    intro i j oi oj ij
    have t := walk_turn (walk 0 i oi) (walk 0 j oj)
    rw [low_away (walk 0 i oi) (off 0 i j oi (Ne.symm oj) (Ne.symm ij)),
      high_away (walk 0 j oj) (off 0 j i oj (Ne.symm oi) ij)] at t
    omega
  have s1 := split 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := split 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := split 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have t1 := turn 2 3 (by decide) (by decide) (by decide)
  have t2 := turn 2 4 (by decide) (by decide) (by decide)
  have t3 := turn 3 4 (by decide) (by decide) (by decide)
  have deg := walk_degree (x 0) (walk 0 3 (by decide))
  have ne : x 0 ≠ x 3 := fun e => off 1 3 0 (by decide) (by decide) (by decide)
    (e ▸ end_mem (walk 1 3 (by decide)))
  rw [one_yes rfl,one_no ne] at deg
  omega
end HiddenRiders
