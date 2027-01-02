-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ThreeRooms
open StepGraphs

/-! ## Every good label comes from the one above -/

section Rich
variable {H : Type} [Grp H] {N m : Nat} {S : Nat → Nat → Bool} {L : Pose → Pose → H}

/-- The product of a label along the lowest row of the strip. -/
def row (L : Pose → Pose → H) (h : Track) : Nat → H
  | 0 => 1
  | x+1 => row L h x * L ⟨x, 2, h⟩ ⟨x+1, 2, h⟩

/-- The product of a label along a fixed way from the left end of the strip to the point. -/
def pot (L : Pose → Pose → H) (h : Track) (x : Nat) : Nat → H
  | 0 => if x % 4 = 2 then
      row L h (x-1) * L ⟨x-1, 2, h⟩ ⟨x-1, 1, h⟩ * L ⟨x-1, 1, h⟩ ⟨x-1, 0, h⟩ * L ⟨x-1, 0, h⟩ ⟨x, 0, h⟩
    else row L h x * L ⟨x, 2, h⟩ ⟨x, 1, h⟩ * L ⟨x, 1, h⟩ ⟨x, 0, h⟩
  | 1 => row L h x * L ⟨x, 2, h⟩ ⟨x, 1, h⟩
  | 2 => row L h x
  | 3 => row L h x * L ⟨x, 2, h⟩ ⟨x, 3, h⟩
  | _ => row L h x * L ⟨x, 2, h⟩ ⟨x, 3, h⟩ * L ⟨x, 3, h⟩ ⟨x, 4, h⟩

/-- The label of a step is the quotient of the two products. -/
def Flat (L : Pose → Pose → H) (h : Track) (x y x' y' : Nat) : Prop :=
  L ⟨x, y, h⟩ ⟨x', y', h⟩ = (pot L h x y)⁻¹ * pot L h x' y'

theorem bR (x y : Nat) : Beside x y (x+1) y := .inl ⟨rfl, rfl⟩
theorem bU (x y : Nat) : Beside x y x (y+1) := .inr (.inr (.inl ⟨rfl, rfl⟩))
theorem bD (x y : Nat) : Beside x (y+1) x y := .inr (.inr (.inr ⟨rfl, rfl⟩))

section
variable (g : Good (plate N m S).Step (plate N m S).Legal L)
include g

theorem good_inv {p q : Pose} (pp : Rule N m S p.x p.y p.h) (pq : Rule N m S q.x q.y q.h) (s : Step p q) :
    L q p = (L p q)⁻¹ := Grp.eq_inv (g.back pp pq s)

theorem flat_back {h : Track} {x y x' y' : Nat} (p : Rule N m S x y h) (q : Rule N m S x' y' h)
    (b : Beside x y x' y') (f : Flat L h x y x' y') : Flat L h x' y' x y := by
  unfold Flat at *
  rw [good_inv g (p := ⟨x, y, h⟩) (q := ⟨x', y', h⟩) p q (.inl ⟨rfl, b⟩), f]; grp

theorem flat_square {h : Track} {x y x1 y1 x2 y2 x3 y3 : Nat} (pc : Rule N m S x y h)
    (pd : Rule N m S x1 y1 h) (pe : Rule N m S x2 y2 h) (pf : Rule N m S x3 y3 h)
    (cd : Beside x y x1 y1) (de : Beside x1 y1 x2 y2) (cf : Beside x y x3 y3) (fe : Beside x3 y3 x2 y2)
    (a : Flat L h x y x1 y1) (b : Flat L h x1 y1 x2 y2) (c : Flat L h x y x3 y3) : Flat L h x3 y3 x2 y2 := by
  have e := g.square (c := (⟨x, y, h⟩ : Pose)) (d := (⟨x1, y1, h⟩ : Pose)) (e := (⟨x2, y2, h⟩ : Pose))
    (f := (⟨x3, y3, h⟩ : Pose)) pc pd pe pf (.inl ⟨rfl, cd⟩) (.inl ⟨rfl, de⟩) (.inl ⟨rfl, cf⟩) (.inl ⟨rfl, fe⟩)
  unfold Flat at *
  rw [a, b, c] at e
  apply Grp.left_cancel (a := (pot L h x y)⁻¹ * pot L h x3 y3)
  rw [← e]; grp

end

theorem flat_row (L : Pose → Pose → H) (h : Track) (x : Nat) : Flat L h x 2 (x+1) 2 := by
  show _ = (row L h x)⁻¹ * (row L h x * _); grp
theorem flat_up2 (L : Pose → Pose → H) (h : Track) (x : Nat) : Flat L h x 2 x 3 := by
  show _ = (row L h x)⁻¹ * (row L h x * _); grp
theorem flat_up3 (L : Pose → Pose → H) (h : Track) (x : Nat) : Flat L h x 3 x 4 := by
  show _ = (row L h x * _)⁻¹ * (row L h x * _ * _); grp
theorem flat_down2 (L : Pose → Pose → H) (h : Track) (x : Nat) : Flat L h x 2 x 1 := by
  show _ = (row L h x)⁻¹ * (row L h x * _); grp
theorem flat_down1 (L : Pose → Pose → H) (h : Track) {x : Nat} (e : x % 4 ≠ 2) : Flat L h x 1 x 0 := by
  show _ = (row L h x * _)⁻¹ * (if x % 4 = 2 then _ else _)
  rw [if_neg e]; grp
theorem flat_low (L : Pose → Pose → H) (h : Track) {x : Nat} (e : x % 4 = 1) : Flat L h x 0 (x+1) 0 := by
  show _ = (if x % 4 = 2 then _ else _)⁻¹ * (if (x+1) % 4 = 2 then _ else _)
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]; grp

section
variable (g : Good (plate N m S).Step (plate N m S).Legal L)
include g

theorem flat_row3 {h : Track} (strip : ∀ x y, x ≤ 4*N → 2 ≤ y → y ≤ 4 → Rule N m S x y h) {x : Nat}
    (e : x + 1 ≤ 4*N) : Flat L h x 3 (x+1) 3 :=
  flat_square g (strip x 2 (by omega) (by omega) (by omega)) (strip (x+1) 2 e (by omega) (by omega))
    (strip (x+1) 3 e (by omega) (by omega)) (strip x 3 (by omega) (by omega) (by omega))
    (bR _ _) (bU _ _) (bU _ _) (bR _ _) (flat_row L h x) (flat_up2 L h _) (flat_up2 L h x)

theorem flat_row4 {h : Track} (strip : ∀ x y, x ≤ 4*N → 2 ≤ y → y ≤ 4 → Rule N m S x y h) {x : Nat}
    (e : x + 1 ≤ 4*N) : Flat L h x 4 (x+1) 4 :=
  flat_square g (strip x 3 (by omega) (by omega) (by omega)) (strip (x+1) 3 e (by omega) (by omega))
    (strip (x+1) 4 e (by omega) (by omega)) (strip x 4 (by omega) (by omega) (by omega))
    (bR _ _) (bU _ _) (bU _ _) (bR _ _) (flat_row3 g strip e) (flat_up3 L h _) (flat_up3 L h x)

/-! On a turned page every label is a quotient. -/

theorem page_right {j : Nat} (hj : j < m) {x y : Nat} (p : Page N (S j) x y) (q : Page N (S j) (x+1) y) :
    Flat L (.full j) x y (x+1) y ∧ (y = 0 → x % 4 = 1 → Flat L (.full j) (x+1) 1 (x+1) 0) := by
  have st : ∀ x y, x ≤ 4*N → 2 ≤ y → y ≤ 4 → Rule N m S x y (.full j) := fun _ _ a b c => ⟨hj, .inl ⟨a, b, c⟩⟩
  have R : ∀ {x y}, Page N (S j) x y → Rule N m S x y (.full j) := fun h => ⟨hj, h⟩
  have top : ∀ {x}, x < 4*N → x % 4 ≠ 0 → S j (x/4) = true → ∀ y, y ≤ 1 → Page N (S j) x y :=
    fun a b c y d => .inr ⟨a, b, d, c⟩
  -- the middle row of a handle
  have mid : ∀ {x}, x + 1 < 4*N → x % 4 ≠ 0 → x % 4 ≠ 3 → S j (x/4) = true → Flat L (.full j) x 1 (x+1) 1 := by
    intro x a b c s
    have e : (x+1)/4 = x/4 := by omega
    have s' : S j ((x+1)/4) = true := by rw [e]; exact s
    exact flat_square g (st x 2 (by omega) (by omega) (by omega)) (st (x+1) 2 (by omega) (by omega) (by omega))
      (R (top a (by omega) s' 1 (by omega))) (R (top (by omega) b s 1 (by omega)))
      (bR _ _) (bD _ _) (bD _ _) (bR _ _) (flat_row L _ x) (flat_down2 L _ _) (flat_down2 L _ x)
  -- the step from a room to the bottom
  have room : ∀ {x}, x + 1 < 4*N → x % 4 = 1 → S j (x/4) = true → Flat L (.full j) (x+1) 1 (x+1) 0 := by
    intro x a b s
    have e : (x+1)/4 = x/4 := by omega
    have s' : S j ((x+1)/4) = true := by rw [e]; exact s
    exact flat_square g (R (top (by omega) (by omega) s 1 (by omega))) (R (top (by omega) (by omega) s 0 (by omega)))
      (R (top a (by omega) s' 0 (by omega))) (R (top a (by omega) s' 1 (by omega)))
      (bD _ _) (bR _ _) (bR _ _) (bD _ _) (flat_down1 L _ (by omega)) (flat_low L _ b) (mid a (by omega) (by omega) s)
  unfold Page at p q
  constructor
  · by_cases hy : y ≤ 1
    · have s : S j (x/4) = true := by
        rcases p with p | p
        · omega
        · exact p.2.2.2
      have a : x + 1 < 4*N ∧ x % 4 ≠ 0 ∧ x % 4 ≠ 3 := by omega
      have e : (x+1)/4 = x/4 := by omega
      have s' : S j ((x+1)/4) = true := by rw [e]; exact s
      by_cases h0 : y = 0
      · subst h0
        by_cases h1 : x % 4 = 1
        · exact flat_low L _ h1
        · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
          have e0 : x/4 = (x+1)/4 := by omega
          exact flat_square g (R (top (by omega) a.2.1 s 1 (by omega))) (R (top a.1 (by omega) s' 1 (by omega)))
            (R (top a.1 (by omega) s' 0 (by omega))) (R (top (by omega) a.2.1 s 0 (by omega)))
            (bR _ _) (bD _ _) (bD _ _) (bR _ _) (mid a.1 a.2.1 a.2.2 s) (flat_down1 L _ (by omega))
            (room (by omega) (by omega) (by rw [e0]; exact s))
      · obtain rfl : y = 1 := by omega
        exact mid a.1 a.2.1 a.2.2 s
    · have a : x + 1 ≤ 4*N := by omega
      have b : y = 2 ∨ y = 3 ∨ y = 4 := by omega
      rcases b with rfl | rfl | rfl
      · exact flat_row L _ x
      · exact flat_row3 g st a
      · exact flat_row4 g st a
  · intro h0 h1
    have s : S j (x/4) = true := by
      rcases p with p | p
      · omega
      · exact p.2.2.2
    exact room (by omega) h1 s

theorem page_up {j : Nat} (hj : j < m) {x y : Nat} (p : Page N (S j) x y) (q : Page N (S j) x (y+1)) :
    Flat L (.full j) x y x (y+1) := by
  have R : ∀ {x y}, Page N (S j) x y → Rule N m S x y (.full j) := fun h => ⟨hj, h⟩
  have a : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by unfold Page at q; omega
  rcases a with rfl | rfl | rfl | rfl
  · refine flat_back g (R q) (R p) (bD _ _) ?_
    by_cases e : x % 4 = 2
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      have e0 : x/4 = (x+1)/4 := by omega
      have s : S j (x/4) = true := by
        rw [e0]; unfold Page at p
        rcases p with p | p
        · omega
        · exact p.2.2.2
      have b : x + 1 < 4*N := by unfold Page at p; omega
      exact (page_right g hj (x := x) (y := 0) (.inr ⟨by omega, by omega, by omega, s⟩) p).2 rfl (by omega)
    · exact flat_down1 L _ e
  · exact flat_back g (R q) (R p) (bD _ _) (flat_down2 L _ x)
  · exact flat_up2 L _ x
  · exact flat_up3 L _ x

theorem page_flat {j : Nat} (hj : j < m) {x y x' y' : Nat} (p : Page N (S j) x y) (q : Page N (S j) x' y')
    (b : Beside x y x' y') : Flat L (.full j) x y x' y' := by
  have R : ∀ {x y}, Page N (S j) x y → Rule N m S x y (.full j) := fun h => ⟨hj, h⟩
  rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (page_right g hj p q).1
  · exact flat_back g (R q) (R p) (bR _ _) (page_right g hj q p).1
  · exact page_up g hj p q
  · exact flat_back g (R q) (R p) (bU _ _) (page_up g hj q p)

end

/-- The value that a label gives to handle `q`. -/
def handle (L : Pose → Pose → H) (q : Nat) : H :=
  pot L .hub (4*q+2) 0 * L ⟨4*q+2, 0, .hub⟩ ⟨4*q+2+1, 0, .hub⟩ * (pot L .hub (4*q+2+1) 0)⁻¹

section
variable (g : Good (plate N m S).Step (plate N m S).Legal L)
include g

theorem hall_flat {x y x' y' : Nat} (p : Hall N x y) (q : Hall N x' y') (b : Beside x y x' y') :
    L ⟨x, y, .hub⟩ ⟨x', y', .hub⟩ = (pot L .hub x y)⁻¹ * (cut (handle L) x y x' y' * pot L .hub x' y') := by
  have st : ∀ x y, x ≤ 4*N → 2 ≤ y → y ≤ 4 → Rule N m S x y .hub := fun _ _ a b c => .inl ⟨a, b, c⟩
  have one : ∀ {x y x' y'}, Flat L .hub x y x' y' → cut (handle L) x y x' y' = 1 →
      L ⟨x, y, .hub⟩ ⟨x', y', .hub⟩ = (pot L .hub x y)⁻¹ * (cut (handle L) x y x' y' * pot L .hub x' y') := by
    intro x y x' y' f e; rw [e, Grp.one_mul]; exact f
  have right : ∀ {x y}, Hall N x y → Hall N (x+1) y →
      L ⟨x, y, .hub⟩ ⟨x+1, y, .hub⟩ = (pot L .hub x y)⁻¹ * (cut (handle L) x y (x+1) y * pot L .hub (x+1) y) := by
    intro x y p q
    unfold Hall at p q
    by_cases e : y = 0 ∧ x % 4 = 2
    · obtain ⟨rfl, e⟩ := e
      rw [cut_bottom _ e]
      obtain ⟨z, rfl⟩ : ∃ z, x = 4*z+2 := ⟨x/4, by omega⟩
      have e1 : (4*z+2)/4 = z := by omega
      rw [e1]; unfold handle; grp
    · refine one ?_ (cut_right _ e)
      by_cases h0 : y = 0
      · subst h0; exact flat_low L _ (by omega)
      · have a : x + 1 ≤ 4*N := by omega
        have b : y = 2 ∨ y = 3 ∨ y = 4 := by omega
        rcases b with rfl | rfl | rfl
        · exact flat_row L _ x
        · exact flat_row3 g st a
        · exact flat_row4 g st a
  have up : ∀ {x y}, Hall N x y → Hall N x (y+1) →
      L ⟨x, y, .hub⟩ ⟨x, y+1, .hub⟩ = (pot L .hub x y)⁻¹ * (cut (handle L) x y x (y+1) * pot L .hub x (y+1)) := by
    intro x y p q
    refine one ?_ (cut_up _ x y)
    have a : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by unfold Hall at q; omega
    rcases a with rfl | rfl | rfl | rfl
    · exact flat_back g (h := .hub) q p (bD _ _) (flat_down1 L _ (by unfold Hall at q; omega))
    · exact flat_back g (h := .hub) q p (bD _ _) (flat_down2 L _ x)
    · exact flat_up2 L _ x
    · exact flat_up3 L _ x
  rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact right p q
  · rw [good_inv g (p := ⟨x', y', .hub⟩) (q := ⟨x'+1, y', .hub⟩) q p (.inl ⟨rfl, bR _ _⟩), right q p, cut_inv _ x' y']
    grp
  · exact up p q
  · rw [good_inv g (p := ⟨x', y', .hub⟩) (q := ⟨x', y'+1, .hub⟩) q p (.inl ⟨rfl, bU _ _⟩), up q p, cut_inv _ x' y']
    grp

/-- The step of the plate on a half turned page, seen from the hub. -/
theorem half_step {j : Nat} (hj : j < m) {x y x' y' : Nat} (p : Rim N (S j) x y) (q : Rim N (S j) x' y')
    (b : Beside x y x' y') : L ⟨x, y, .half j⟩ ⟨x', y', .half j⟩ =
      (L ⟨x, y, .hub⟩ ⟨x, y, .half j⟩)⁻¹ * (L ⟨x, y, .hub⟩ ⟨x', y', .hub⟩ * L ⟨x', y', .hub⟩ ⟨x', y', .half j⟩) := by
  have e := g.square (c := (⟨x, y, .hub⟩ : Pose)) (d := (⟨x', y', .hub⟩ : Pose)) (e := (⟨x', y', .half j⟩ : Pose))
    (f := (⟨x, y, .half j⟩ : Pose)) (rim_hall p) (rim_hall q) ⟨hj, q⟩ ⟨hj, p⟩ (.inl ⟨rfl, b⟩)
    (.inr ⟨rfl, rfl, .lift j⟩) (.inr ⟨rfl, rfl, .lift j⟩) (.inl ⟨rfl, b⟩)
  rw [e]; grp

/-- The way from the hub to the turned page `j` at a point of the outline, as a closed play. -/
def lift (L : Pose → Pose → H) (j x y : Nat) : H :=
  pot L .hub x y * (L ⟨x, y, .hub⟩ ⟨x, y, .half j⟩ * (L ⟨x, y, .half j⟩ ⟨x, y, .full j⟩ * (pot L (.full j) x y)⁻¹))

theorem lift_step {j : Nat} (hj : j < m) {x y x' y' : Nat} (p : Rim N (S j) x y) (q : Rim N (S j) x' y')
    (b : Beside x y x' y') : lift L j x y = cut (handle L) x y x' y' * lift L j x' y' := by
  have e := g.square (c := (⟨x, y, .half j⟩ : Pose)) (d := (⟨x', y', .half j⟩ : Pose)) (e := (⟨x', y', .full j⟩ : Pose))
    (f := (⟨x, y, .full j⟩ : Pose)) ⟨hj, p⟩ ⟨hj, q⟩ ⟨hj, rim_page q⟩ ⟨hj, rim_page p⟩ (.inl ⟨rfl, b⟩)
    (.inr ⟨rfl, rfl, .turn j⟩) (.inr ⟨rfl, rfl, .turn j⟩) (.inl ⟨rfl, b⟩)
  rw [half_step g hj p q b, hall_flat g (rim_hall p) (rim_hall q) b,
    show L ⟨x, y, .full j⟩ ⟨x', y', .full j⟩ = _ from page_flat g hj (rim_page p) (rim_page q) b] at e
  unfold lift
  apply Grp.left_cancel (a := (L ⟨x, y, .hub⟩ ⟨x, y, .half j⟩)⁻¹ * (pot L .hub x y)⁻¹)
  apply Grp.right_cancel (a := pot L (.full j) x' y')
  have e' := e.symm
  simp only [Grp.mul_assoc, Grp.inv_mul_left, Grp.mul_inv_left, Grp.inv_mul, Grp.mul_one] at e' ⊢
  exact e'

end

end Rich

end ThreeRooms
