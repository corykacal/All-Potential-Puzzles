-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ThreeRooms
open StepGraphs

section Assemble
variable {H : Type} [Grp H] {N m : Nat} {S : Nat → Nat → Bool} {L : Pose → Pose → H}

section
variable (g : Good (plate N m S).Step (plate N m S).Legal L)
include g

/-- Along the lower side of the outline of a page the handles multiply up. -/
theorem lift_under {j : Nat} (hj : j < m) : ∀ x y, Rim N (S j) x y → y ≤ 2 →
    pageValue (handle L) (S j) x y * lift L j x y = lift L j 0 2 := by
  have across : ∀ {x y}, Rim N (S j) x y → Rim N (S j) (x+1) y →
      pageValue (handle L) (S j) x y * lift L j x y = pageValue (handle L) (S j) (x+1) y * lift L j (x+1) y := by
    intro x y p q
    rw [lift_step g hj p q (bR _ _), rim_right _ p q]; grp
  have up : ∀ {x y}, y ≠ 2 → Rim N (S j) x y → Rim N (S j) x (y+1) →
      pageValue (handle L) (S j) x y * lift L j x y = pageValue (handle L) (S j) x (y+1) * lift L j x (y+1) := by
    intro x y e p q
    rw [lift_step g hj p q (bU _ _), rim_up _ p q (.inr (.inl e))]; grp
  have col : ∀ {x y y'}, Rim N (S j) x y → Rim N (S j) x y' → y ≤ y' → y' ≤ 2 →
      pageValue (handle L) (S j) x y * lift L j x y = pageValue (handle L) (S j) x y' * lift L j x y' := by
    intro x y y' p q a b
    have c : (y = y') ∨ (y' = y + 1) ∨ (y = 0 ∧ y' = 2) := by omega
    rcases c with rfl | rfl | ⟨rfl, rfl⟩
    · rfl
    · exact up (by omega) p q
    · have r : Rim N (S j) x 1 := by
        unfold Rim at p q ⊢
        rcases p with p | p | p | p
        · omega
        · omega
        · omega
        · rcases q with q | q | q | q
          · omega
          · omega
          · exact .inr (.inr (.inr ⟨p.1, p.2.1, by omega, fun k => q.2.2 ⟨k.1, p.2.2.2.2⟩, p.2.2.2.2⟩))
          · omega
      exact (up (by omega) p r).trans (up (by omega) r q)
  intro x
  induction x with
  | zero =>
    intro y p hy
    have : y = 2 := by unfold Rim at p; omega
    subst this
    show 1 * _ = _
    rw [Grp.one_mul]
  | succ x ih =>
    intro y p hy
    have w : x + 1 ≤ 4*N := by unfold Rim at p; omega
    have key : ∃ y0, y0 ≤ 2 ∧ Rim N (S j) x y0 ∧ Rim N (S j) (x+1) y0 := by
      by_cases s : S j (x/4) = true ∧ (x % 4 = 1 ∨ x % 4 = 2)
      · have e : (x+1)/4 = x/4 := by omega
        refine ⟨0, by omega, ?_, ?_⟩
        · exact .inr (.inr (.inr ⟨by omega, by omega, by omega, by omega, s.1⟩))
        · exact .inr (.inr (.inr ⟨by omega, by omega, by omega, by omega, by rw [e]; exact s.1⟩))
      · refine ⟨2, by omega, ?_, ?_⟩
        · exact .inr (.inr (.inl ⟨by omega, rfl, fun k => s ⟨k.2, .inr k.1⟩⟩))
        · refine .inr (.inr (.inl ⟨w, rfl, fun k => s ⟨?_, .inl (by omega)⟩⟩))
          have e : (x+1)/4 = x/4 := by omega
          rw [← e]; exact k.2
    obtain ⟨y0, h0, p0, q0⟩ := key
    rw [← ih y0 p0 h0, across p0 q0]
    rcases Nat.le_total y y0 with h | h
    · exact col p q0 h h0
    · exact (col q0 p h hy).symm

theorem lift_over {j : Nat} (hj : j < m) : ∀ x, x ≤ 4*N → lift L j x 4 = lift L j 0 2 := by
  intro x
  induction x with
  | zero =>
    intro _
    have p2 : Rim N (S j) 0 2 := .inr (.inr (.inl ⟨by omega, rfl, by omega⟩))
    have p3 : Rim N (S j) 0 3 := .inr (.inl ⟨.inl rfl, rfl⟩)
    have p4 : Rim N (S j) 0 4 := .inl ⟨by omega, rfl⟩
    rw [lift_step g hj p2 p3 (bU _ _), lift_step g hj p3 p4 (bU _ _), cut_up, cut_up, Grp.one_mul, Grp.one_mul]
  | succ x ih =>
    intro h
    have a := lift_step g hj (x := x) (y := 4) (x' := x+1) (y' := 4) (.inl ⟨by omega, rfl⟩) (.inl ⟨h, rfl⟩) (bR _ _)
    rw [cut_high _ (by omega), Grp.one_mul] at a
    rw [← a]; exact ih (by omega)

theorem lift_side {j x : Nat} (hj : j < m) (h : x = 0 ∨ x = 4*N) : lift L j x 3 = lift L j 0 2 := by
  have a := lift_step g hj (x := x) (y := 3) (x' := x) (y' := 4) (.inr (.inl ⟨h, rfl⟩)) (.inl ⟨by omega, rfl⟩) (bU _ _)
  rw [cut_up, Grp.one_mul] at a
  rw [a]; exact lift_over g hj x (by omega)

/-- Every page gives a relation between the handles. -/
theorem handle_relation (j : Nat) (hj : j < m) : prodTo (handle L) (S j) N = 1 := by
  have p2 : Rim N (S j) (4*N) 2 := .inr (.inr (.inl ⟨by omega, rfl, by omega⟩))
  have p3 : Rim N (S j) (4*N) 3 := .inr (.inl ⟨.inr rfl, rfl⟩)
  have a := lift_under g hj _ _ p2 (by omega)
  have b := lift_step g hj p2 p3 (bU _ _)
  rw [cut_up, Grp.one_mul, lift_side g hj (.inr rfl)] at b
  unfold pageValue at a
  have e : (4*N+1)/4 = N := by omega
  rw [if_neg (by omega), b, e] at a
  exact Grp.right_cancel (a := lift L j 0 2) (by rw [a, Grp.one_mul])

theorem lift_all {j x y : Nat} (hj : j < m) (p : Rim N (S j) x y) :
    pageValue (handle L) (S j) x y * lift L j x y = lift L j 0 2 := by
  by_cases h : y ≤ 2
  · exact lift_under g hj x y p h
  · have a : (y = 4 ∧ x ≤ 4*N) ∨ (y = 3 ∧ (x = 0 ∨ x = 4*N)) := by unfold Rim at p; omega
    unfold pageValue
    rw [if_pos (by omega), Grp.one_mul]
    rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩
    · exact lift_over g hj x a
    · exact lift_side g hj a

end

/-- The values `v` of the rooms satisfy the relations of all pages, and nothing more. -/
def Free {G : Type} [Grp G] (N m : Nat) (S : Nat → Nat → Bool) (v : Nat → G) : Prop :=
  ∀ (H : Type) [Grp H] (w : Nat → H), (∀ j, j < m → prodTo w (S j) N = 1) →
    ∃ f : G → H, (∀ a b, f (a * b) = f a * f b) ∧ ∀ p, p < N → f (v p) = w p

theorem rule_width {x y : Nat} {h : Track} (r : Rule N m S x y h) : x ≤ 4*N := by
  cases h with
  | hub => have r : Hall N x y := r; unfold Hall at r; omega
  | half j => have r := rim_hall r.2; unfold Hall at r; omega
  | full j => have r := r.2; unfold Page at r; omega

/-- Every good label of the machine comes from `label v S`. -/
theorem label_richest {G : Type} [Grp G] {v : Nat → G} (free : Free N m S v) :
    Machine.Richest (plate N m S) (label v S) := by
  intro H _ L g
  obtain ⟨f, mul, fv⟩ := free H (handle L) (handle_relation g)
  have f1 : f 1 = 1 := Grp.self_one (by rw [← mul, Grp.one_mul])
  have fi : ∀ a, f a⁻¹ = (f a)⁻¹ := fun a => Grp.eq_inv (by rw [← mul, Grp.mul_inv, f1])
  have fp : ∀ (T : Nat → Bool) (n : Nat), n ≤ N → f (prodTo v T n) = prodTo (handle L) T n := by
    intro T n
    induction n with
    | zero => intro _; exact f1
    | succ n ih =>
      intro h
      show f (_ * (if T n = true then _ else _)) = _ * (if T n = true then _ else _)
      rw [mul, ih (by omega)]
      split
      · rw [fv n (by omega)]
      · rw [f1]
  have fc : ∀ x y x' y', x ≤ 4*N → x' ≤ 4*N → f (cut v x y x' y') = cut (handle L) x y x' y' := by
    intro x y x' y' a b
    unfold cut
    split
    · rw [mul, fi, fp _ _ (by omega), fp _ _ (by omega)]
    · exact f1
  have fq : ∀ (T : Nat → Bool) x y, x ≤ 4*N → f (pageValue v T x y) = pageValue (handle L) T x y := by
    intro T x y a
    unfold pageValue
    split
    · exact f1
    · exact fp _ _ (by omega)
  refine ⟨f, fun p => match p.h with
    | .hub => pot L .hub p.x p.y
    | .half j => pot L .hub p.x p.y * L ⟨p.x, p.y, .hub⟩ ⟨p.x, p.y, .half j⟩
    | .full j => (pageValue (handle L) (S j) p.x p.y)⁻¹ * (lift L j 0 2 * pot L (.full j) p.x p.y), mul, ?_⟩
  rintro ⟨x, y, h⟩ ⟨x', y', k⟩ pc pd s
  have pc : Rule N m S x y h := pc
  have pd : Rule N m S x' y' k := pd
  have wc := rule_width pc
  have wd := rule_width pd
  have turned : ∀ j, (hj : j < m) → Rim N (S j) x y → L ⟨x, y, .half j⟩ ⟨x, y, .full j⟩ =
      (pot L .hub x y * L ⟨x, y, .hub⟩ ⟨x, y, .half j⟩)⁻¹ *
        ((pageValue (handle L) (S j) x y)⁻¹ * (lift L j 0 2 * pot L (.full j) x y)) := by
    intro j hj p
    rw [← lift_all g hj p]; unfold lift; grp
  rcases s with ⟨e, b⟩ | ⟨e1, e2, s⟩
  · have e : h = k := e
    subst e
    cases h with
    | hub =>
      show L _ _ = (pot L .hub x y)⁻¹ * (f (cut v x y x' y') * pot L .hub x' y')
      rw [fc _ _ _ _ wc wd]; exact hall_flat g pc pd b
    | half j =>
      show L _ _ = (pot L .hub x y * _)⁻¹ * (f (cut v x y x' y') * (pot L .hub x' y' * _))
      rw [fc _ _ _ _ wc wd, half_step g pc.1 pc.2 pd.2 b, hall_flat g (rim_hall pc.2) (rim_hall pd.2) b]; grp
    | full j =>
      show L _ _ = ((pageValue (handle L) (S j) x y)⁻¹ * _)⁻¹ *
        (f ((pageValue v (S j) x y)⁻¹ * pageValue v (S j) x' y') * ((pageValue (handle L) (S j) x' y')⁻¹ * _))
      rw [mul, fi, fq _ _ _ wc, fq _ _ _ wd,
        show L ⟨x, y, .full j⟩ ⟨x', y', .full j⟩ = _ from page_flat g pc.1 pc.2 pd.2 b]
      grp
  · have e1 : x = x' := e1
    have e2 : y = y' := e2
    subst e1; subst e2
    have st : Step ⟨x, y, h⟩ ⟨x, y, k⟩ := .inr ⟨rfl, rfl, s⟩
    rw [label_slide v S s, f1]
    cases s with
    | lift j =>
      show L _ _ = (pot L .hub x y)⁻¹ * (1 * (pot L .hub x y * _)); grp
    | drop j =>
      show L _ _ = (pot L .hub x y * _)⁻¹ * (1 * pot L .hub x y)
      rw [good_inv g (p := ⟨x, y, .hub⟩) (q := ⟨x, y, .half j⟩) pd pc (step_symm st)]; grp
    | turn j =>
      rw [Grp.one_mul]; exact turned j pc.1 pc.2
    | unturn j =>
      rw [Grp.one_mul, good_inv g (p := ⟨x, y, .half j⟩) (q := ⟨x, y, .full j⟩) pd pc (step_symm st),
        turned j pd.1 pd.2]
      show _ = ((pageValue (handle L) (S j) x y)⁻¹ * _)⁻¹ * (pot L .hub x y * _)
      grp

/-! ## Every value occurs -/

/-- The play `α` leads from `c` to `d` and has the product `a`. -/
def Goes {G : Type} [Grp G] (M : Machine) (l : M.Pose → M.Pose → G) (α : List M.Pose) (c d : M.Pose) (a : G) : Prop :=
  M.Play c α d ∧ total l c α = a

theorem Goes.trans {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G} {α β : List M.Pose} {c d e : M.Pose}
    {a b : G} (h : Goes M l α c d a) (k : Goes M l β d e b) : Goes M l (α ++ β) c e (a * b) :=
  ⟨h.1.append k.1, by rw [total_append l h.1, h.2, k.2]⟩

theorem Goes.back {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G} (g : Good M.Step M.Legal l)
    {α : List M.Pose} {c d : M.Pose} {a : G} (h : Goes M l α c d a) : Goes M l (ThreeRooms.back c α) d c a⁻¹ := by
  refine ⟨play_back M.undo h.1, ?_⟩
  have e := total_deforms g (back_right h.1) h.1.first
  rw [total_append l h.1, h.2] at e
  exact Grp.eq_inv e

/-- Along the lowest row of the strip from the left end to column `x`. -/
def along : Nat → List Pose
  | 0 => []
  | x+1 => along x ++ [⟨x+1, 2, .hub⟩]

/-- From the left end of the strip to handle `q`, once around it, and back. -/
def around (q : Nat) : List Pose :=
  along (4*q+1) ++ ([⟨4*q+1, 1, .hub⟩, ⟨4*q+1, 0, .hub⟩, ⟨4*q+2, 0, .hub⟩, ⟨4*q+3, 0, .hub⟩, ⟨4*q+3, 1, .hub⟩,
    ⟨4*q+3, 2, .hub⟩] ++ back ⟨0, 2, .hub⟩ (along (4*q+3)))

/-- The play around handle `q` is legal and its product is the value of room `q`. -/
theorem around_goes {G : Type} [Grp G] {v : Nat → G} (rel : ∀ j, j < m → prodTo v (S j) N = 1) {q : Nat}
    (hq : q < N) : Goes (plate N m S) (label v S) (around q) (plate N m S).base (plate N m S).base (v q) := by
  have g := label_good rel
  have one : ∀ {x y x' y'}, Hall N x y → Hall N x' y' → Beside x y x' y' →
      Goes (plate N m S) (label v S) [(⟨x', y', .hub⟩ : Pose)] (⟨x, y, .hub⟩ : Pose) (⟨x', y', .hub⟩ : Pose)
        (cut v x y x' y') := by
    intro x y x' y' p q b
    refine ⟨.move p (.inl ⟨rfl, b⟩) (.stop q), ?_⟩
    show cut v x y x' y' * 1 = _
    rw [Grp.mul_one]
  have row : ∀ x, x ≤ 4*N → Goes (plate N m S) (label v S) (along x) (plate N m S).base (⟨x, 2, .hub⟩ : Pose) 1 := by
    intro x
    induction x with
    | zero => intro _; exact ⟨.stop (plate N m S).start, rfl⟩
    | succ x ih =>
      intro h
      have a := (ih (by omega)).trans (one (x := x) (y := 2) (x' := x+1) (y' := 2) (.inl (by omega)) (.inl (by omega)) (bR _ _))
      rwa [cut_high _ (by omega), Grp.mul_one] at a
  have h1 := one (x := 4*q+1) (y := 2) (x' := 4*q+1) (y' := 1) (.inl (by omega)) (.inr (by omega)) (bD _ _)
  have h2 := one (x := 4*q+1) (y := 1) (x' := 4*q+1) (y' := 0) (.inr (by omega)) (.inr (by omega)) (bD _ _)
  have h3 := one (x := 4*q+1) (y := 0) (x' := 4*q+1+1) (y' := 0) (.inr (by omega)) (.inr (by omega)) (bR _ _)
  have h4 := one (x := 4*q+2) (y := 0) (x' := 4*q+2+1) (y' := 0) (.inr (by omega)) (.inr (by omega)) (bR _ _)
  have h5 := one (x := 4*q+3) (y := 0) (x' := 4*q+3) (y' := 0+1) (.inr (by omega)) (.inr (by omega)) (bU _ _)
  have h6 := one (x := 4*q+3) (y := 1) (x' := 4*q+3) (y' := 1+1) (.inr (by omega)) (.inl (by omega)) (bU _ _)
  rw [cut_high _ (by omega)] at h1 h2
  rw [cut_right _ (by omega)] at h3
  rw [cut_bottom _ (by omega), show (4*q+2)/4 = q by omega] at h4
  rw [cut_up] at h5 h6
  have a := (row (4*q+1) (by omega)).trans ((h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).trans
    ((row (4*q+3) (by omega)).back g))
  refine ⟨a.1, a.2.trans ?_⟩
  simp only [Grp.one_mul, Grp.mul_one, Grp.inv_one]

end Assemble

/-! ## The group of closed plays -/

/-- The value of a closed play under a good label. -/
def Machine.value {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G} (g : Good M.Step M.Legal l) :
    M.Loops → G :=
  Quotient.lift (s := M.closedSetoid) (fun α => total l M.base α.1) (fun _ _ h => total_deforms g h M.start)

theorem Machine.value_mul {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G}
    (g : Good M.Step M.Legal l) (a b : M.Loops) : value g (a * b) = value g a * value g b := by
  induction a using induct with | h α ha =>
  induction b using induct with | h β _ =>
  exact total_append l ha β

/-- If the values of the rooms satisfy the relations of the pages, nothing more, and generate `G`,
then the closed plays of the machine form the group `G`. -/
theorem closed_plays {G : Type} [Grp G] {N m : Nat} {S : Nat → Nat → Bool} {v : Nat → G}
    (rel : ∀ j, j < m → prodTo v (S j) N = 1) (free : Free N m S v)
    (gen : ∀ C : G → Prop, C 1 → (∀ a b, C a → C b → C (a * b)) → (∀ a, C a → C a⁻¹) →
      (∀ p, p < N → C (v p)) → ∀ a, C a) :
    (∀ a b, Machine.value (label_good rel) a = Machine.value (label_good rel) b → a = b) ∧
    (∀ c, ∃ a, Machine.value (label_good rel) a = c) := by
  constructor
  · intro a b
    induction a using Machine.induct with | h α ha =>
    induction b using Machine.induct with | h β hb =>
    intro e
    exact Machine.cls_eq (Machine.deforms_of_total (label_richest free) ha hb e)
  · intro c
    have : ∃ α, Goes (plate N m S) (label v S) α (plate N m S).base (plate N m S).base c :=
      gen _ ⟨[], .stop (plate N m S).start, rfl⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.trans k⟩)
        (fun _ ⟨_, h⟩ => ⟨_, h.back (label_good rel)⟩) (fun p hp => ⟨_, around_goes rel hp⟩) c
    obtain ⟨α, p, e⟩ := this
    exact ⟨Machine.cls α p, e⟩

end ThreeRooms
