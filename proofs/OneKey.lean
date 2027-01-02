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

end OneKey
