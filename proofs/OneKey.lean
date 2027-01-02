/-!
# One loose key is not enough

WORK IN PROGRESS. Still unproved here: the theorem about the machines.
-/

namespace OneKey

/-! ## Walks in the plane grid -/

/-- A point of the plane grid. -/
abbrev Pt := Int × Int

/-- `q` is one unit step away from `p`. -/
def Near (p q : Pt) : Prop :=
  (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) ∨ (q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1))

/-- `q` can be reached from `p` by unit steps that stay in `A`. -/
inductive Reach (A : Pt → Prop) (p : Pt) : Pt → Prop
  | stop : A p → Reach A p p
  | step {q r : Pt} : Reach A p q → Near q r → A r → Reach A p r

theorem Reach.mono {A B : Pt → Prop} {p q : Pt} (h : ∀ t, A t → B t) (r : Reach A p q) :
    Reach B p q := by
  induction r with
  | stop a => exact .stop (h _ a)
  | step _ n a ih => exact .step ih n (h _ a)

theorem Reach.trans {A : Pt → Prop} {p q r : Pt} (f : Reach A p q) (g : Reach A q r) :
    Reach A p r := by
  induction g with
  | stop _ => exact f
  | step _ n a ih => exact .step ih n a

/-- This is 1 if the step from `p` to `q` crosses the ray that starts just above `t` and runs to
the right. Otherwise it is 0. -/
def cross (p q t : Pt) : Int :=
  if t.1 < p.1 ∧ ((p.2 = t.2 ∧ q.2 = t.2 + 1) ∨ (q.2 = t.2 ∧ p.2 = t.2 + 1)) then 1 else 0

/-- This is 1 if `p` lies in a lower row than `q`, or in the same row to the right of `q`.
Otherwise it is 0. -/
def before (p q : Pt) : Int :=
  if p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1) then 1 else 0

theorem before_swap {p q : Pt} (h : p ≠ q) : before p q + before q p = 1 := by
  have h' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun e => h (Prod.ext e.1 e.2)
  unfold before
  split <;> split <;> omega

theorem cross_flat {p q : Pt} (e : q.2 = p.2) (t : Pt) : cross p q t = 0 := by
  unfold cross
  exact if_neg (by omega)

theorem cross_up {p q : Pt} (e : q.2 = p.2 + 1) (t : Pt) :
    cross p q t = if t.1 < p.1 ∧ t.2 = p.2 then 1 else 0 := by
  unfold cross
  split <;> split <;> omega

theorem cross_swap {p q : Pt} (e : Near p q) (t : Pt) : cross q p t = cross p q t := by
  unfold Near at e
  unfold cross
  split <;> split <;> omega

/-- One step up and one point that is not an end of it. -/
theorem up_point {p q t : Pt} (e1 : q.1 = p.1) (e2 : q.2 = p.2 + 1) (hq : q ≠ t) :
    (cross p q t + before p t + before q t) % 2 = if p.1 < t.1 ∧ t.2 = p.2 + 1 then 1 else 0 := by
  have hq' : ¬ (q.1 = t.1 ∧ q.2 = t.2) := fun e => hq (Prod.ext e.1 e.2)
  rw [cross_up e2]
  unfold before
  split <;> split <;> split <;> split <;> omega

/-- One step to the right and one point that is not an end of it. -/
theorem flat_point {p q t : Pt} (e1 : q.1 = p.1 + 1) (e2 : q.2 = p.2) (hp : p ≠ t) (hq : q ≠ t) :
    (cross p q t + before p t + before q t) % 2 = 0 := by
  have hp' : ¬ (p.1 = t.1 ∧ p.2 = t.2) := fun e => hp (Prod.ext e.1 e.2)
  have hq' : ¬ (q.1 = t.1 ∧ q.2 = t.2) := fun e => hq (Prod.ext e.1 e.2)
  rw [cross_flat e2]
  unfold before
  split <;> split <;> omega

/-- A step up or a step to the right. -/
def Forward (p q : Pt) : Prop := (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2)

theorem Near.forward {p q : Pt} (e : Near p q) : Forward p q ∨ Forward q p := by
  unfold Near at e
  unfold Forward
  omega

theorem forward_step {p q r s : Pt} (e : Forward p q) (f : Forward r s) (h1 : p ≠ r) (h2 : p ≠ s)
    (h3 : q ≠ r) (h4 : q ≠ s) :
    (cross p q r + cross p q s + cross r s p + cross r s q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  have h3' : ¬ (q.1 = r.1 ∧ q.2 = r.2) := fun e => h3 (Prod.ext e.1 e.2)
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have a := up_point e1 e2 h3
    have b := up_point e1 e2 h4
    rcases f with ⟨_, f2⟩ | ⟨_, f2⟩
    · rw [cross_up f2 p, cross_up f2 q]
      split at a <;> split at b <;> split <;> split <;> omega
    · rw [cross_flat f2 p, cross_flat f2 q]
      split at a <;> split at b <;> omega
  · have a := flat_point e1 e2 h1 h3
    have b := flat_point e1 e2 h2 h4
    rcases f with ⟨_, f2⟩ | ⟨_, f2⟩
    · rw [cross_up f2 p, cross_up f2 q]
      split <;> split <;> omega
    · rw [cross_flat f2 p, cross_flat f2 q]
      omega

/-- Two unit steps without a common end. The crossings of the four rays and the order of the four
ends add up to an even number. -/
theorem step_step {p q r s : Pt} (e : Near p q) (f : Near r s) (h1 : p ≠ r) (h2 : p ≠ s)
    (h3 : q ≠ r) (h4 : q ≠ s) :
    (cross p q r + cross p q s + cross r s p + cross r s q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  rcases e.forward with e' | e' <;> rcases f.forward with f' | f'
  · exact forward_step e' f' h1 h2 h3 h4
  · have := forward_step e' f' h2 h1 h4 h3
    rw [cross_swap f p, cross_swap f q] at this
    omega
  · have := forward_step e' f' h3 h4 h1 h2
    rw [cross_swap e r, cross_swap e s] at this
    omega
  · have := forward_step e' f' h4 h3 h2 h1
    rw [cross_swap f p, cross_swap f q, cross_swap e r, cross_swap e s] at this
    omega

/-- A walk from `p` to `q` inside `A`. The number `w t` counts how often it crosses the ray
of `t`. -/
inductive Walk (A : Pt → Prop) (p : Pt) : Pt → (Pt → Int) → Prop
  | stop : A p → Walk A p p (fun _ => 0)
  | step {q r : Pt} {w : Pt → Int} : Walk A p q w → Near q r → A r →
      Walk A p r (fun t => w t + cross q r t)

theorem Reach.walk {A : Pt → Prop} {p q : Pt} (r : Reach A p q) : ∃ w, Walk A p q w := by
  induction r with
  | stop a => exact ⟨_, .stop a⟩
  | step _ n a ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, .step hw n a⟩

theorem Walk.first {A : Pt → Prop} {p q : Pt} {w : Pt → Int} (f : Walk A p q w) : A p := by
  induction f with
  | stop a => exact a
  | step _ _ _ ih => exact ih

theorem Walk.last {A : Pt → Prop} {p q : Pt} {w : Pt → Int} (f : Walk A p q w) : A q := by
  cases f with
  | stop a => exact a
  | step _ _ a => exact a

theorem step_walk {A B : Pt → Prop} (apart : ∀ t, A t → ¬ B t) {p q r s : Pt} {w : Pt → Int}
    (e : Near p q) (hp : A p) (hq : A q) (f : Walk B r s w) :
    (cross p q r + cross p q s + w p + w q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  induction f with
  | stop _ => dsimp only; omega
  | @step s u w f n hu ih =>
    have ne : ∀ {a b}, A a → B b → a ≠ b := fun ha hb e => apart _ ha (e ▸ hb)
    have := step_step e n (ne hp f.last) (ne hp hu) (ne hq f.last) (ne hq hu)
    dsimp only
    omega

/-- **Two walks without a common point.** The crossings of the rays of the four ends and the order
of the four ends add up to an even number. -/
theorem walk_walk {A B : Pt → Prop} (apart : ∀ t, A t → ¬ B t) {p q r s : Pt} {w u : Pt → Int}
    (e : Walk A p q w) (f : Walk B r s u) :
    (w r + w s + u p + u q + before p r + before p s + before q r + before q s) % 2 = 0 := by
  induction e with
  | stop _ => dsimp only; omega
  | @step q v w e n hv ih =>
    have := step_walk apart n e.last hv f
    dsimp only
    omega

/-! ## Five points cannot all be joined in the plane -/

/-- **Five points in the plane grid.** It is impossible to join every two of them by a walk so that
walks without a common end never meet. -/
theorem no_drawing (v : Fin 5 → Pt) (A : Fin 5 → Fin 5 → Pt → Prop)
    (walk : ∀ i j, i < j → Reach (A i j) (v i) (v j))
    (apart : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ t, A i j t → ¬ A k l t) : False := by
  have ex : ∀ e : Fin 5 × Fin 5, ∃ w : Pt → Int,
      e.1 < e.2 → Walk (A e.1 e.2) (v e.1) (v e.2) w := by
    intro e
    by_cases h : e.1 < e.2
    · obtain ⟨w, hw⟩ := (walk _ _ h).walk
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice ex
  have W : ∀ i j, i < j → Walk (A i j) (v i) (v j) (w (i, j)) := fun i j h => hw (i, j) h
  have two : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (w (i, j) (v k) + w (i, j) (v l) + w (k, l) (v i) + w (k, l) (v j) + before (v i) (v k) +
        before (v i) (v l) + before (v j) (v k) + before (v j) (v l)) % 2 = 0 ∧
      v j ≠ v k ∧ v j ≠ v l := by
    intro i j k l h1 h2 h3 h4 h5 h6
    have ap := apart i j k l h1 h2 h3 h4 h5 h6
    exact ⟨walk_walk ap (W i j h1) (W k l h2),
      fun e => ap _ (W i j h1).last (e ▸ (W k l h2).first),
      fun e => ap _ (W i j h1).last (e ▸ (W k l h2).last)⟩
  have four : ∀ a b c d, a < b → b < c → c < d →
      (w (a, b) (v c) + w (a, b) (v d) + w (c, d) (v a) + w (c, d) (v b) +
        w (a, c) (v b) + w (a, c) (v d) + w (b, d) (v a) + w (b, d) (v c) +
        w (a, d) (v b) + w (a, d) (v c) + w (b, c) (v a) + w (b, c) (v d)) % 2 = 1 := by
    intro a b c d h1 h2 h3
    have x := two a b c d h1 h3 (by omega) (by omega) (by omega) (by omega)
    have y := two a c b d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have z := two a d b c (by omega) h2 (by omega) (by omega) (by omega) (by omega)
    have bc := before_swap x.2.1
    have bd := before_swap x.2.2
    have cd := before_swap y.2.2
    omega
  have e1 := four 0 1 2 3 (by decide) (by decide) (by decide)
  have e2 := four 0 1 2 4 (by decide) (by decide) (by decide)
  have e3 := four 0 1 3 4 (by decide) (by decide) (by decide)
  have e4 := four 0 2 3 4 (by decide) (by decide) (by decide)
  have e5 := four 1 2 3 4 (by decide) (by decide) (by decide)
  omega

/-- `A` is connected by unit steps. -/
def Joined (A : Pt → Prop) : Prop := ∀ p q, A p → A q → Reach A p q

/-- **Five regions in the plane grid.** There are no five connected sets `B i` with ten connected
sets `C i j`, one for every two of them, such that `C i j` meets `B i` and `B j` and two of the
fifteen sets meet only if the problem asks for it or if they are two connectors with a common
end. -/
theorem five_regions (B : Fin 5 → Pt → Prop) (C : Fin 5 → Fin 5 → Pt → Prop)
    (joinB : ∀ i, Joined (B i)) (joinC : ∀ i j, i < j → Joined (C i j))
    (left : ∀ i j, i < j → ∃ t, B i t ∧ C i j t) (right : ∀ i j, i < j → ∃ t, B j t ∧ C i j t)
    (apartB : ∀ i j, i ≠ j → ∀ t, B i t → ¬ B j t)
    (apartBC : ∀ i j k, i < j → k ≠ i → k ≠ j → ∀ t, B k t → ¬ C i j t)
    (apartC : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ t, C i j t → ¬ C k l t) : False := by
  have some : ∀ i, ∃ t, B i t := by
    intro i
    by_cases h : i < 4
    · obtain ⟨t, ht, _⟩ := left i 4 h
      exact ⟨t, ht⟩
    · obtain ⟨t, ht, _⟩ := right 0 i (by omega)
      exact ⟨t, ht⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice some
  refine no_drawing v (fun i j t => B i t ∨ B j t ∨ C i j t) ?_ ?_
  · intro i j h
    obtain ⟨s, hs, hs'⟩ := left i j h
    obtain ⟨t, ht, ht'⟩ := right i j h
    exact (((joinB i _ _ (hv i) hs).mono fun _ a => Or.inl a).trans
      ((joinC i j h _ _ hs' ht').mono fun _ a => Or.inr (Or.inr a))).trans
      ((joinB j _ _ ht (hv j)).mono fun _ a => Or.inr (Or.inl a))
  · intro i j k l h1 h2 h3 h4 h5 h6 t a b
    rcases a with a | a | a <;> rcases b with b | b | b
    · exact apartB i k h3 t a b
    · exact apartB i l h4 t a b
    · exact apartBC k l i h2 h3 h4 t a b
    · exact apartB j k h5 t a b
    · exact apartB j l h6 t a b
    · exact apartBC k l j h2 h5 h6 t a b
    · exact apartBC i j k h1 (Ne.symm h3) (Ne.symm h5) t b a
    · exact apartBC i j l h1 (Ne.symm h4) (Ne.symm h6) t b a
    · exact apartC i j k l h1 h2 h3 h4 h5 h6 t a b

/-! ## Puzzles -/

section Puzzles

variable {V : Type}

/-- A move changes one piece and leaves all others alone. -/
def OneMove (x y : V → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A route of `k` moves through the positions that `R` allows. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k : Nat} {y z : V → Bool} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- One or two pieces are pushed in: some piece is in, and no three different pieces are in. -/
def OneOrTwo (x : V → Bool) : Prop :=
  (∃ i, x i = true) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x i = true → x j = true → x k = true → False

/-- Exactly `m` pieces differ between two positions. -/
def Differ (m : Nat) (x y : V → Bool) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = m ∧ ∀ i, i ∈ l ↔ y i ≠ x i

end Puzzles

/-! ## Boxes with plates and one loose key -/

/-- A set of unit cells of space. -/
abbrev Cells := Int → Int → Int → Prop

/-- Where a part is: how far it has moved from its starting place along the three axes. -/
structure Place where
  x : Int
  y : Int
  z : Int

/-- The part `C` moved to the place `p` stays inside `room`. -/
def Fits (room C : Cells) (p : Place) : Prop :=
  ∀ x y z, C x y z → room (x + p.x) (y + p.y) (z + p.z)

/-- The part `C` at the place `p` and the part `D` at the place `q` share no cell. -/
def Apart (C : Cells) (p : Place) (D : Cells) (q : Place) : Prop :=
  ∀ x y z, C (x - p.x) (y - p.y) (z - p.z) → ¬ D (x - q.x) (y - q.y) (z - q.z)

/-- The three axes of space. -/
inductive Axis
  | x | y | z
  deriving DecidableEq

/-- The place `p` moved by `t` cells along the axis `a`. -/
def Place.slide (p : Place) (a : Axis) (t : Int) : Place :=
  match a with
  | .x => ⟨p.x + t, p.y, p.z⟩
  | .y => ⟨p.x, p.y + t, p.z⟩
  | .z => ⟨p.x, p.y, p.z + t⟩

/-- A box with one plate for every piece and one loose key. All shapes are arbitrary sets of
cells. `room` is the empty space of the box. Plate `i` slides along `axis i`, and pushing it in
moves it by `stroke i` cells. A negative number means the other direction. -/
structure Machine (V : Type) where
  room : Cells
  plate : V → Cells
  axis : V → Axis
  stroke : V → Int
  key : Cells

namespace Machine

variable {V : Type}

/-- The place of plate `i` when it is in (`true`) or out (`false`). -/
def spot (M : Machine V) (i : V) : Bool → Place
  | true => Place.slide ⟨0, 0, 0⟩ (M.axis i) (M.stroke i)
  | false => ⟨0, 0, 0⟩

/-- All parts fit: the plates show the position `x` and the key is at the place `h`. -/
structure Legal (M : Machine V) (x : V → Bool) (h : Place) : Prop where
  plates_fit : ∀ i, Fits M.room (M.plate i) (M.spot i (x i))
  key_fits : Fits M.room M.key h
  plates_apart : ∀ i j, i ≠ j → Apart (M.plate i) (M.spot i (x i)) (M.plate j) (M.spot j (x j))
  key_apart : ∀ i, Apart (M.plate i) (M.spot i (x i)) M.key h

end Machine

/-- A step leads from a position and a place of the key to another position and place. -/
abbrev Step (V : Type) := (V → Bool) → Place → (V → Bool) → Place → Prop

section Play

variable {V : Type}

/-- One part moves alone. Either the key slides by one cell or one plate goes to its other
place. -/
def Alone : Step V := fun x h y g =>
  (y = x ∧ ∃ a t, (t = 1 ∨ t = -1) ∧ g = h.slide a t) ∨ (OneMove x y ∧ g = h)

/-- A group of parts slides by one cell. All of them move in the same direction. The group may hold
the key and any number of plates. -/
def Together (M : Machine V) : Step V := fun x h y g =>
  ∃ a t, (t = 1 ∨ t = -1) ∧ (g = h ∨ g = h.slide a t) ∧
    ∀ i, y i = x i ∨ M.spot i (y i) = (M.spot i (x i)).slide a t

/-- A play of the box with steps from `S`. The number counts the visible moves. A step that only
moves the key is free, and a step that moves `m` plates counts as `m` visible moves. -/
inductive Play (M : Machine V) (S : Step V) (x : V → Bool) (h : Place) :
    Nat → (V → Bool) → Place → Prop
  | stay : M.Legal x h → Play M S x h 0 x h
  | step {k m : Nat} {y z : V → Bool} {g g' : Place} : Play M S x h k y g → S y g z g' →
      Differ m y z → M.Legal z g' → Play M S x h (k + m) z g'

/-- The box is the same puzzle as `R`. Its readable positions are the allowed ones. From every
legal state to every other one there is a play with exactly `k` visible moves if and only if the
puzzle has a route with `k` moves. -/
structure SamePuzzle (R : (V → Bool) → Prop) (M : Machine V) (S : Step V) : Prop where
  positions : ∀ x, R x ↔ ∃ h, M.Legal x h
  solutions : ∀ k x h y g, M.Legal x h → M.Legal y g → (Play M S x h k y g ↔ Route R x k y)

end Play

/-! ## The key and the plates move together -/

theorem slide_slide (p : Place) (a : Axis) (t : Int) : (p.slide a t).slide a (-t) = p := by
  have e : ∀ u : Int, u + t + -t = u := fun u => by omega
  cases a <;> simp only [Place.slide, e]

theorem apart_slide {C D : Cells} {p q : Place} (a : Axis) (t : Int) (h : Apart C p D q) :
    Apart C (p.slide a t) D (q.slide a t) := by
  have e : ∀ u v : Int, u - (v + t) = u - t - v := fun u v => by omega
  intro x y z c d
  cases a
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d

namespace Machine

variable {V : Type} {M : Machine V}

/-- Plate `i` at its place `s` leaves room for the key at `h`. -/
def Free (M : Machine V) (i : V) (s : Bool) (h : Place) : Prop :=
  Apart (M.plate i) (M.spot i s) M.key h

/-- Pushing in a plate and carrying the key along changes nothing between the two. -/
theorem free_in {i : V} {h g : Place} (e : g = h.slide (M.axis i) (M.stroke i))
    (f : M.Free i false h) : M.Free i true g := by
  subst e
  exact apart_slide (M.axis i) (M.stroke i) f

/-- The same for pulling it out. -/
theorem free_out {i : V} {h g : Place} (e : g = h.slide (M.axis i) (M.stroke i))
    (f : M.Free i true g) : M.Free i false h := by
  subst e
  have f' := apart_slide (M.axis i) (-M.stroke i) f
  rw [slide_slide] at f'
  have e' : (M.spot i true).slide (M.axis i) (-M.stroke i) = M.spot i false :=
    slide_slide _ _ _
  rw [e'] at f'
  exact f'

end Machine

end OneKey
