-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ThreeRooms
open StepGraphs

/-! ## One plate and one slider -/

/-- Places of the slider. The track is a star. Page `j` has its own arm with two places, half
turned and fully turned. -/
inductive Track
  | hub
  | half (j : Nat)
  | full (j : Nat)
deriving DecidableEq

/-- Neighboring places of the track. -/
inductive Slide : Track → Track → Prop
  | lift (j) : Slide .hub (.half j)
  | drop (j) : Slide (.half j) .hub
  | turn (j) : Slide (.half j) (.full j)
  | unturn (j) : Slide (.full j) (.half j)

/-- The plate is shifted to the point `(x, y)` and the slider stands at `h`. -/
structure Pose where
  x : Nat
  y : Nat
  h : Track
deriving DecidableEq

/-- Neighboring points of the board. -/
def Beside (x y x' y' : Nat) : Prop :=
  (x' = x + 1 ∧ y' = y) ∨ (x = x' + 1 ∧ y' = y) ∨ (x' = x ∧ y' = y + 1) ∨ (x' = x ∧ y = y' + 1)

/-- One step. The plate moves by one unit, or the slider moves to a neighboring place. -/
def Step (p q : Pose) : Prop :=
  (p.h = q.h ∧ Beside p.x p.y q.x q.y) ∨ (p.x = q.x ∧ p.y = q.y ∧ Slide p.h q.h)

/-- The hall. It is a strip of three rows with `N` handles below it. Handle `p` goes around
room `p`, which is the point `(4 p + 2, 1)`. -/
def Hall (N x y : Nat) : Prop :=
  (x ≤ 4*N ∧ 2 ≤ y ∧ y ≤ 4) ∨ (x < 4*N ∧ x % 4 ≠ 0 ∧ y ≤ 1 ∧ ¬ (x % 4 = 2 ∧ y = 1))

/-- The page of a set `S` of rooms. It is the strip with the filled handles of these rooms. -/
def Page (N : Nat) (S : Nat → Bool) (x y : Nat) : Prop :=
  (x ≤ 4*N ∧ 2 ≤ y ∧ y ≤ 4) ∨ (x < 4*N ∧ x % 4 ≠ 0 ∧ y ≤ 1 ∧ S (x/4) = true)

/-- The outline of the page. -/
def Rim (N : Nat) (S : Nat → Bool) (x y : Nat) : Prop :=
  (x ≤ 4*N ∧ y = 4) ∨ ((x = 0 ∨ x = 4*N) ∧ y = 3) ∨
  (x ≤ 4*N ∧ y = 2 ∧ ¬ (x % 4 = 2 ∧ S (x/4) = true)) ∨
  (x < 4*N ∧ x % 4 ≠ 0 ∧ y ≤ 1 ∧ ¬ (x % 4 = 2 ∧ y = 1) ∧ S (x/4) = true)

/-- The contact rule between the plate and the slider. At the hub the plate stays in the hall. On
the first half of arm `j` it stays on the outline of page `j`, and at the end on the page. -/
def Rule (N m : Nat) (S : Nat → Nat → Bool) (x y : Nat) : Track → Prop
  | .hub => Hall N x y
  | .half j => j < m ∧ Rim N (S j) x y
  | .full j => j < m ∧ Page N (S j) x y

theorem slide_symm {h k : Track} (s : Slide h k) : Slide k h := by
  cases s
  · exact .drop _
  · exact .lift _
  · exact .unturn _
  · exact .turn _

theorem slide_irrefl (h : Track) : ¬ Slide h h := by intro s; cases s

theorem beside_symm {x y x' y' : Nat} (h : Beside x y x' y') : Beside x' y' x y := by
  unfold Beside at *; omega

theorem step_symm {p q : Pose} (s : Step p q) : Step q p := by
  rcases s with ⟨h, b⟩ | ⟨x, y, s⟩
  · exact .inl ⟨h.symm, beside_symm b⟩
  · exact .inr ⟨x.symm, y.symm, slide_symm s⟩

/-- The machine with `N` rooms and `m` pages. Page `j` goes around the rooms `p` with `S j p`. -/
def plate (N m : Nat) (S : Nat → Nat → Bool) : Machine where
  Pose := Pose
  Step := Step
  Legal p := Rule N m S p.x p.y p.h
  base := ⟨0, 2, .hub⟩
  undo := step_symm
  start := Or.inl ⟨Nat.zero_le _, Nat.le_refl _, by decide⟩

theorem rim_hall {N : Nat} {S : Nat → Bool} {x y : Nat} (h : Rim N S x y) : Hall N x y := by
  unfold Rim at h; unfold Hall; omega

theorem rim_page {N : Nat} {S : Nat → Bool} {x y : Nat} (h : Rim N S x y) : Page N S x y := by
  unfold Rim at h; unfold Page
  rcases h with h | h | h | h
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-! ## The label of the machine -/

section Label
variable {G : Type} [Grp G]

/-- The product of the values of the rooms `p < n` in `S`, from left to right. -/
def prodTo (v : Nat → G) (S : Nat → Bool) : Nat → G
  | 0 => 1
  | p+1 => prodTo v S p * (if S p = true then v p else 1)

/-- On a turned page every point has a value, and a step is labelled by the quotient. -/
def pageValue (v : Nat → G) (S : Nat → Bool) (x y : Nat) : G :=
  if 3 ≤ y then 1 else prodTo v S ((x+1)/4)

/-- In the hall only the bottom step of each handle has a label, the value of its room. -/
def cut (v : Nat → G) (x y x' y' : Nat) : G :=
  if y = 0 ∧ y' = 0 then (prodTo v (fun _ => true) ((x+1)/4))⁻¹ * prodTo v (fun _ => true) ((x'+1)/4) else 1

/-- The label of every step. -/
def label (v : Nat → G) (S : Nat → Nat → Bool) (p q : Pose) : G :=
  match p.h, q.h with
  | .full j, .full _ => (pageValue v (S j) p.x p.y)⁻¹ * pageValue v (S j) q.x q.y
  | _, _ => cut v p.x p.y q.x q.y

variable {v : Nat → G} {N m : Nat} {S : Nat → Nat → Bool}

theorem cut_self (v : Nat → G) (x y : Nat) : cut v x y x y = 1 := by
  unfold cut; split
  · exact Grp.inv_mul _
  · rfl

theorem cut_inv (v : Nat → G) (x y x' y' : Nat) : cut v x' y' x y = (cut v x y x' y')⁻¹ := by
  unfold cut
  by_cases h : y = 0 ∧ y' = 0
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; grp
  · rw [if_neg h, if_neg (fun k => h ⟨k.2, k.1⟩)]; grp

theorem cut_back (v : Nat → G) (x y x' y' : Nat) : cut v x y x' y' * cut v x' y' x y = 1 := by
  rw [cut_inv v x y x' y']; grp

theorem cut_up (v : Nat → G) (x y : Nat) : cut v x y x (y+1) = 1 := by
  unfold cut; rw [if_neg (by omega)]

theorem cut_high (v : Nat → G) {x y x' y' : Nat} (h : y ≠ 0) : cut v x y x' y' = 1 := by
  unfold cut; rw [if_neg (by omega)]

/-- The bottom step of handle `q`. -/
theorem cut_bottom (v : Nat → G) {x : Nat} (h : x % 4 = 2) : cut v x 0 (x+1) 0 = v (x/4) := by
  unfold cut; rw [if_pos ⟨rfl, rfl⟩]
  have e1 : (x+1)/4 = x/4 := by omega
  have e2 : (x+1+1)/4 = x/4 + 1 := by omega
  rw [e1, e2]
  show _ * (_ * (if true = true then _ else _)) = _
  rw [if_pos rfl]; grp

theorem cut_right (v : Nat → G) {x y : Nat} (h : ¬ (y = 0 ∧ x % 4 = 2)) : cut v x y (x+1) y = 1 := by
  by_cases h0 : y = 0
  · unfold cut; rw [if_pos ⟨h0, h0⟩]
    have e1 : (x+1+1)/4 = (x+1)/4 := by omega
    rw [e1]; grp
  · exact cut_high v h0

theorem prodTo_skip (v : Nat → G) {S : Nat → Bool} {p : Nat} (h : ¬ S p = true) :
    prodTo v S (p+1) = prodTo v S p := by
  show _ * (if S p = true then _ else _) = _
  rw [if_neg h]; grp

theorem prodTo_take (v : Nat → G) {S : Nat → Bool} {p : Nat} (h : S p = true) :
    prodTo v S (p+1) = prodTo v S p * v p := by
  show _ * (if S p = true then _ else _) = _
  rw [if_pos h]

/-- Along the outline the two kinds of labels agree, sideways. -/
theorem rim_right (v : Nat → G) {S : Nat → Bool} {x y : Nat} (h : Rim N S x y) (k : Rim N S (x+1) y) :
    cut v x y (x+1) y = (pageValue v S x y)⁻¹ * pageValue v S (x+1) y := by
  unfold pageValue
  by_cases h3 : 3 ≤ y
  · rw [if_pos h3, if_pos h3, cut_high v (by omega)]; grp
  · rw [if_neg h3, if_neg h3]
    by_cases h2 : x % 4 = 2
    · have e1 : (x+1)/4 = x/4 := by omega
      have e2 : (x+1+1)/4 = x/4 + 1 := by omega
      rw [e2, e1]
      unfold Rim at h k
      rw [e1] at k
      by_cases s : S (x/4) = true
      · have y0 : y = 0 := by
          rcases h with h | h | h | h
          · omega
          · omega
          · exact absurd ⟨h2, s⟩ h.2.2
          · have := h.2.2.1
            have := h.2.2.2.1
            omega
        subst y0
        rw [cut_bottom v h2, prodTo_take v s]; grp
      · have y2 : y = 2 := by
          rcases h with h | h | h | h
          · omega
          · omega
          · exact h.2.1
          · exact absurd h.2.2.2.2 s
        rw [prodTo_skip v s, cut_high v (by omega)]; grp
    · have e1 : (x+1+1)/4 = (x+1)/4 := by omega
      rw [e1, cut_right v (by omega)]; grp

/-- The same upward. The last step on the right side needs the relation of the page. -/
theorem rim_up (v : Nat → G) {S : Nat → Bool} {x y : Nat} (h : Rim N S x y) (k : Rim N S x (y+1))
    (r : x = 0 ∨ y ≠ 2 ∨ prodTo v S N = 1) :
    cut v x y x (y+1) = (pageValue v S x y)⁻¹ * pageValue v S x (y+1) := by
  rw [cut_up]
  unfold pageValue
  by_cases h3 : 3 ≤ y
  · rw [if_pos h3, if_pos (by omega)]; grp
  · by_cases h2 : y = 2
    · subst h2
      rw [if_neg h3, if_pos (by omega)]
      have hx : x = 0 ∨ x = 4*N := by unfold Rim at k; omega
      have e : prodTo v S ((x+1)/4) = 1 := by
        rcases hx with e | e
        · subst e; rfl
        · rcases r with r | r | r
          · subst r; rfl
          · exact absurd rfl r
          · have : (x+1)/4 = N := by omega
            rw [this]; exact r
      rw [e]; grp
    · rw [if_neg h3, if_neg (by omega)]; grp

theorem rim_label (v : Nat → G) {S : Nat → Bool} (r : prodTo v S N = 1) {x y x' y' : Nat} (h : Rim N S x y)
    (k : Rim N S x' y') (b : Beside x y x' y') :
    cut v x y x' y' = (pageValue v S x y)⁻¹ * pageValue v S x' y' := by
  rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rim_right v h k
  · rw [cut_inv, rim_right v k h]; grp
  · exact rim_up v h k (.inr (.inr r))
  · rw [cut_inv, rim_up v k h (.inr (.inr r))]; grp

theorem label_slide (v : Nat → G) (S : Nat → Nat → Bool) {x y : Nat} {h k : Track} (s : Slide h k) :
    label v S ⟨x, y, h⟩ ⟨x, y, k⟩ = 1 := by
  cases s <;> exact cut_self v x y

theorem label_back (v : Nat → G) (S : Nat → Nat → Bool) {p q : Pose} (s : Step p q) :
    label v S p q * label v S q p = 1 := by
  obtain ⟨x, y, h⟩ := p
  obtain ⟨x', y', k⟩ := q
  rcases s with ⟨e, b⟩ | ⟨e1, e2, s⟩
  · have e : h = k := e
    subst e
    cases h with
    | hub => exact cut_back v _ _ _ _
    | half j => exact cut_back v _ _ _ _
    | full j =>
      show (pageValue v (S j) x y)⁻¹ * pageValue v (S j) x' y' * ((pageValue v (S j) x' y')⁻¹ * pageValue v (S j) x y) = 1
      grp
  · have e1 : x = x' := e1
    have e2 : y = y' := e2
    subst e1; subst e2
    rw [label_slide v S s, label_slide v S (slide_symm s), Grp.one_mul]

/-- A square with four different corners in the hall has no side in the bottom row. -/
theorem no_bottom {x y x1 y1 x2 y2 x3 y3 : Nat}
    (h2 : y2 = 1 → x2 % 4 = 1 ∨ x2 % 4 = 3) (h3 : y3 = 1 → x3 % 4 = 1 ∨ x3 % 4 = 3)
    (a : Beside x y x1 y1) (b : Beside x1 y1 x2 y2) (c : Beside x2 y2 x3 y3) (d : Beside x3 y3 x y)
    (n : ¬ (x1 = x3 ∧ y1 = y3)) (n' : ¬ (x = x2 ∧ y = y2)) : ¬ (y = 0 ∧ y1 = 0) := by
  rintro ⟨rfl, rfl⟩
  unfold Beside at *
  rcases a with a | a | a | a <;> rcases b with b | b | b | b <;> omega

/-- Inside the hall both ways around a square have the same label. -/
theorem cut_square (v : Nat → G) {x y x1 y1 x2 y2 x3 y3 : Nat}
    (h0 : y = 1 → x % 4 = 1 ∨ x % 4 = 3) (h1 : y1 = 1 → x1 % 4 = 1 ∨ x1 % 4 = 3)
    (h2 : y2 = 1 → x2 % 4 = 1 ∨ x2 % 4 = 3) (h3 : y3 = 1 → x3 % 4 = 1 ∨ x3 % 4 = 3)
    (a : Beside x y x1 y1) (b : Beside x1 y1 x2 y2) (c : Beside x y x3 y3) (d : Beside x3 y3 x2 y2) :
    cut v x y x1 y1 * cut v x1 y1 x2 y2 = cut v x y x3 y3 * cut v x3 y3 x2 y2 := by
  by_cases e : x1 = x3 ∧ y1 = y3
  · obtain ⟨rfl, rfl⟩ := e; rfl
  by_cases e' : x = x2 ∧ y = y2
  · obtain ⟨rfl, rfl⟩ := e'; rw [cut_back, cut_back]
  have e2 : ¬ (x2 = x ∧ y2 = y) := fun h => e' ⟨h.1.symm, h.2.symm⟩
  have e3 : ¬ (x3 = x1 ∧ y3 = y1) := fun h => e ⟨h.1.symm, h.2.symm⟩
  have a' := beside_symm a
  have b' := beside_symm b
  have c' := beside_symm c
  have d' := beside_symm d
  unfold cut
  rw [if_neg (no_bottom h2 h3 a b d' c' e e'), if_neg (no_bottom h3 h0 b d' c' a e2 e),
    if_neg (no_bottom h2 h1 c d b' a' e3 e'), if_neg (no_bottom h1 h0 d b' a' c e2 e3)]

theorem rule_low {x y : Nat} {h : Track} (r : Rule N m S x y h) (f : ∀ j, h ≠ .full j) :
    y = 1 → x % 4 = 1 ∨ x % 4 = 3 := by
  intro e
  have : Hall N x y := by
    cases h with
    | hub => exact r
    | half j => exact rim_hall r.2
    | full j => exact absurd rfl (f j)
  unfold Hall at this; omega

/-- A slide step followed by a step of the plate has the same label as the other way around. -/
theorem label_corner (rel : ∀ j, j < m → prodTo v (S j) N = 1) {x y x' y' : Nat} {h k : Track}
    (s : Slide h k) (b : Beside x y x' y') (r1 : Rule N m S x y h) (r2 : Rule N m S x' y' h)
    (r3 : Rule N m S x y k) (r4 : Rule N m S x' y' k) :
    label v S ⟨x, y, h⟩ ⟨x', y', h⟩ = label v S ⟨x, y, k⟩ ⟨x', y', k⟩ := by
  cases s with
  | lift j => rfl
  | drop j => rfl
  | turn j => exact rim_label v (rel j r1.1) r1.2 r2.2 b
  | unturn j => exact (rim_label v (rel j r3.1) r3.2 r4.2 b).symm

/-- The label is good: both ways around every legal square have the same product. -/
theorem label_good (rel : ∀ j, j < m → prodTo v (S j) N = 1) :
    Good (plate N m S).Step (plate N m S).Legal (label v S) := by
  constructor
  · intro c d _ _ s; exact label_back v S s
  · rintro ⟨x, y, h⟩ ⟨x1, y1, h1⟩ ⟨x2, y2, h2⟩ ⟨x3, y3, h3⟩ pc pd pe pf cd de cf fe
    have pc : Rule N m S x y h := pc
    have pd : Rule N m S x1 y1 h1 := pd
    have pe : Rule N m S x2 y2 h2 := pe
    have pf : Rule N m S x3 y3 h3 := pf
    have bc := label_back v S cd
    have bf := label_back v S cf
    have near : ∀ {a b : Nat}, ¬ Beside a b a b := by intro a b; unfold Beside; omega
    rcases cd with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ <;> rcases de with ⟨a2, b2⟩ | ⟨a2, b2, c2⟩ <;>
      rcases cf with ⟨a3, b3⟩ | ⟨a3, b3, c3⟩ <;> rcases fe with ⟨a4, b4⟩ | ⟨a4, b4, c4⟩ <;>
      dsimp only at a1 a2 a3 a4 b1 b2 b3 b4 <;> subst a1 <;> subst a2
    · -- all four steps move the plate
      subst a3
      cases h with
      | full j =>
        show (pageValue v (S j) x y)⁻¹ * pageValue v (S j) x1 y1 * ((pageValue v (S j) x1 y1)⁻¹ * pageValue v (S j) x2 y2) =
          (pageValue v (S j) x y)⁻¹ * pageValue v (S j) x3 y3 * ((pageValue v (S j) x3 y3)⁻¹ * pageValue v (S j) x2 y2)
        grp
      | hub =>
        have f : ∀ j, Track.hub ≠ .full j := fun j e => by cases e
        exact cut_square v (rule_low pc f) (rule_low pd f) (rule_low pe f) (rule_low pf f) b1 b2 b3 b4
      | half i =>
        have f : ∀ j, Track.half i ≠ .full j := fun j e => by cases e
        exact cut_square v (rule_low pc f) (rule_low pd f) (rule_low pe f) (rule_low pf f) b1 b2 b3 b4
    · subst a3; exact absurd c4 (slide_irrefl _)
    · subst a4; exact absurd c3 (slide_irrefl _)
    · subst a3; subst a4; subst b3; subst b4; rw [bc, bf]
    · subst a3; subst a4; exact absurd c2 (slide_irrefl _)
    · subst a3; subst a4; subst b2; subst b4; rfl
    · subst a3; subst a4; subst b2; subst b3
      rw [label_slide v S c2, label_slide v S c3, Grp.mul_one, Grp.one_mul]
      exact label_corner rel c2 b1 pc pd pf pe
    · subst a3; subst a4; subst b2; subst b3; subst b4; exact absurd b1 near
    · subst a3; subst a4; exact absurd c1 (slide_irrefl _)
    · subst a3; subst a4; subst b1; subst b4
      rw [label_slide v S c1, label_slide v S c4, Grp.mul_one, Grp.one_mul]
      exact (label_corner rel c1 b3 pc pf pd pe).symm
    · subst a3; subst a4; subst b1; subst b3; rfl
    · subst a3; subst a4; subst b1; subst b3; subst b4; exact absurd b2 near
    · subst a3; subst a4; subst b1; subst b2; rw [bc, bf]
    · subst a3; subst a4; subst b1; subst b2; subst b4; exact absurd b3 near
    · subst a3; subst a4; subst b1; subst b2; subst b3; exact absurd b4 near
    · subst a3; subst b1; subst b2; subst b3
      rw [label_slide v S c1, label_slide v S c2, label_slide v S c3, label_slide v S c4]

end Label

end ThreeRooms
