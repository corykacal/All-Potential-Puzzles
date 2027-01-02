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

/-- On a board with a slider it is enough to check a label on two kinds of squares: unit squares of
the board, and squares of one step of the plate and one step of the slider. -/
theorem good_of_units {G : Type} [Grp G] {Legal : Pose → Prop} {l : Pose → Pose → G}
    (bk : ∀ {p q}, Legal p → Legal q → Step p q → l p q * l q p = 1)
    (sq : ∀ x y h, Legal ⟨x, y, h⟩ → Legal ⟨x+1, y, h⟩ → Legal ⟨x+1, y+1, h⟩ → Legal ⟨x, y+1, h⟩ →
      l ⟨x, y, h⟩ ⟨x+1, y, h⟩ * l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ = l ⟨x, y, h⟩ ⟨x, y+1, h⟩ * l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩)
    (sl : ∀ {x y x' y' h k}, Slide h k → Beside x y x' y' → Legal ⟨x, y, h⟩ → Legal ⟨x', y', h⟩ →
      Legal ⟨x, y, k⟩ → Legal ⟨x', y', k⟩ → l ⟨x, y, h⟩ ⟨x', y', h⟩ * l ⟨x', y', h⟩ ⟨x', y', k⟩ =
        l ⟨x, y, h⟩ ⟨x, y, k⟩ * l ⟨x, y, k⟩ ⟨x', y', k⟩) : Good Step Legal l := by
  have R : ∀ x y h, Step ⟨x, y, h⟩ ⟨x+1, y, h⟩ := fun _ _ _ => .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have U : ∀ x y h, Step ⟨x, y, h⟩ ⟨x, y+1, h⟩ := fun _ _ _ => .inl ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  -- the unit square seen from each of its corners
  have all : ∀ x y h, Legal ⟨x, y, h⟩ → Legal ⟨x+1, y, h⟩ → Legal ⟨x+1, y+1, h⟩ → Legal ⟨x, y+1, h⟩ →
      (l ⟨x+1, y, h⟩ ⟨x, y, h⟩ * l ⟨x, y, h⟩ ⟨x, y+1, h⟩ = l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ * l ⟨x+1, y+1, h⟩ ⟨x, y+1, h⟩) ∧
      (l ⟨x+1, y+1, h⟩ ⟨x, y+1, h⟩ * l ⟨x, y+1, h⟩ ⟨x, y, h⟩ = l ⟨x+1, y+1, h⟩ ⟨x+1, y, h⟩ * l ⟨x+1, y, h⟩ ⟨x, y, h⟩) ∧
      (l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩ * l ⟨x+1, y+1, h⟩ ⟨x+1, y, h⟩ = l ⟨x, y+1, h⟩ ⟨x, y, h⟩ * l ⟨x, y, h⟩ ⟨x+1, y, h⟩) := by
    intro x y h a b c d
    have q := sq x y h a b c d
    rw [Grp.eq_inv (bk a b (R x y h)), Grp.eq_inv (bk d c (R x (y+1) h)), Grp.eq_inv (bk a d (U x y h)),
      Grp.eq_inv (bk b c (U (x+1) y h))]
    generalize l ⟨x, y, h⟩ ⟨x+1, y, h⟩ = r at *
    generalize l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ = s at *
    generalize l ⟨x, y, h⟩ ⟨x, y+1, h⟩ = t at *
    generalize l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩ = u at *
    have e : s = r⁻¹ * (t * u) := by rw [← q]; grp
    subst e
    refine ⟨?_, ?_, ?_⟩ <;> grp
  refine ⟨bk, ?_⟩
  rintro ⟨x, y, h⟩ ⟨x1, y1, h1⟩ ⟨x2, y2, h2⟩ ⟨x3, y3, h3⟩ pc pd pe pf cd de cf fe
  have bc := bk pc pd cd
  have bf := bk pc pf cf
  have near : ∀ {a b : Nat}, ¬ Beside a b a b := by intro a b; unfold Beside; omega
  rcases cd with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ <;> rcases de with ⟨a2, b2⟩ | ⟨a2, b2, c2⟩ <;>
    rcases cf with ⟨a3, b3⟩ | ⟨a3, b3, c3⟩ <;> rcases fe with ⟨a4, b4⟩ | ⟨a4, b4, c4⟩ <;>
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4 <;> subst a1 <;> subst a2
  · -- all four steps move the plate
    subst a3
    by_cases e : x1 = x3 ∧ y1 = y3
    · obtain ⟨rfl, rfl⟩ := e; rfl
    by_cases e' : x = x2 ∧ y = y2
    · obtain ⟨rfl, rfl⟩ := e'; rw [bc, bf]
    unfold Beside at b1 b2 b3 b4
    rcases b1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases b3 with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x1 = x+1 ∧ y1 = y ∧ x3 = x ∧ y3 = y+1 ∧ x2 = x+1 ∧ y2 = y+1 := by omega
      exact sq _ _ _ pc pd pe pf
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x3 ∧ y = y3+1 ∧ x1 = x3+1 ∧ y1 = y3+1 ∧ x2 = x3+1 ∧ y2 = y3 := by omega
      exact (all _ _ _ pf pe pd pc).2.2
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x1+1 ∧ y = y1 ∧ x3 = x1+1 ∧ y3 = y1+1 ∧ x2 = x1 ∧ y2 = y1+1 := by omega
      exact (all _ _ _ pd pc pf pe).1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x2+1 ∧ y = y2+1 ∧ x1 = x2 ∧ y1 = y2+1 ∧ x3 = x2+1 ∧ y3 = y2 := by omega
      exact (all _ _ _ pe pf pc pd).2.1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x1 = x ∧ y1 = y+1 ∧ x3 = x+1 ∧ y3 = y ∧ x2 = x+1 ∧ y2 = y+1 := by omega
      exact (sq _ _ _ pc pf pe pd).symm
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x3+1 ∧ y = y3 ∧ x1 = x3+1 ∧ y1 = y3+1 ∧ x2 = x3 ∧ y2 = y3+1 := by omega
      exact (all _ _ _ pf pc pd pe).1.symm
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x1 ∧ y = y1+1 ∧ x3 = x1+1 ∧ y3 = y1+1 ∧ x2 = x1+1 ∧ y2 = y1 := by omega
      exact (all _ _ _ pd pe pf pc).2.2.symm
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x2+1 ∧ y = y2+1 ∧ x1 = x2+1 ∧ y1 = y2 ∧ x3 = x2 ∧ y3 = y2+1 := by omega
      exact (all _ _ _ pe pd pc pf).2.1.symm
    · omega
    · omega
  · subst a3; exact absurd c4 (slide_irrefl _)
  · subst a4; exact absurd c3 (slide_irrefl _)
  · subst a3; subst a4; subst b3; subst b4; rw [bc, bf]
  · subst a3; subst a4; exact absurd c2 (slide_irrefl _)
  · subst a3; subst a4; subst b2; subst b4; rfl
  · subst a3; subst a4; subst b2; subst b3; exact sl c2 b1 pc pd pf pe
  · subst a3; subst a4; subst b2; subst b3; subst b4; exact absurd b1 near
  · subst a3; subst a4; exact absurd c1 (slide_irrefl _)
  · subst a3; subst a4; subst b1; subst b4; exact (sl c1 b3 pc pf pd pe).symm
  · subst a3; subst a4; subst b1; subst b3; rfl
  · subst a3; subst a4; subst b1; subst b3; subst b4; exact absurd b2 near
  · subst a3; subst a4; subst b1; subst b2; rw [bc, bf]
  · subst a3; subst a4; subst b1; subst b2; subst b4; exact absurd b3 near
  · subst a3; subst a4; subst b1; subst b2; subst b3; exact absurd b4 near
  · subst a3; subst b1; subst b2; subst b3
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> first | rfl | exact bc.trans bf.symm

/-- The machine with `N` rooms and `m` pages. Page `j` goes around the rooms `p` with `S j p`. -/
def plate (N m : Nat) (S : Nat → Nat → Bool) : Machine where
  Pose := Pose
  Step := Step
  Legal p := Rule N m S p.x p.y p.h
  base := ⟨0, 2, .hub⟩
  undo := step_symm
  start := Or.inl ⟨Nat.zero_le _, Nat.le_refl _, by decide⟩

/-- The places of the track with `m` arms. -/
def OnTrack (m : Nat) : Track → Prop
  | .hub => True
  | .half j => j < m
  | .full j => j < m

/-- The distance of a place from the hub. -/
def depth : Track → Nat
  | .hub => 0
  | .half _ => 1
  | .full _ => 2

/-- The track is a finite tree with `2 m + 1` places. -/
theorem track_tree (m : Nat) : Tree Slide (OnTrack m) := by
  refine Tree.of_rank slide_symm depth .hub trivial ?_ ?_ ?_
  · intro c hc ne
    cases c with
    | hub => exact absurd rfl ne
    | half j => exact ⟨.hub, trivial, .drop j, Nat.zero_lt_one⟩
    | full j => exact ⟨.half j, hc, .unturn j, Nat.lt_succ_self 1⟩
  · intro c d e _ _ _ s t h h'
    cases s <;> cases t <;> first | rfl | (simp [depth] at h; done) | (simp [depth] at h'; done)
  · intro c d _ _ s e
    cases s <;> simp [depth] at e

/-- All legal poses lie on a finite board and a finite track. -/
theorem legal_finite {N m : Nat} {S : Nat → Nat → Bool} {p : Pose} (h : (plate N m S).Legal p) :
    p.x ≤ 4*N ∧ p.y ≤ 4 ∧ OnTrack m p.h := by
  obtain ⟨x, y, k⟩ := p
  have h : Rule N m S x y k := h
  cases k with
  | hub => have h : Hall N x y := h; unfold Hall at h; exact ⟨by show x ≤ _; omega, by show y ≤ _; omega, trivial⟩
  | half j => obtain ⟨a, h⟩ := h; unfold Rim at h; exact ⟨by show x ≤ _; omega, by show y ≤ _; omega, a⟩
  | full j => obtain ⟨a, h⟩ := h; unfold Page at h; exact ⟨by show x ≤ _; omega, by show y ≤ _; omega, a⟩

/-- The contact rule can be checked. -/
instance (N m : Nat) (S : Nat → Nat → Bool) (x y : Nat) : (h : Track) → Decidable (Rule N m S x y h)
  | .hub => by unfold Rule Hall; infer_instance
  | .half j => by unfold Rule Rim; infer_instance
  | .full j => by unfold Rule Page; infer_instance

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

/-- In the hall the row through the rooms meets a handle only at its two sides. -/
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
  refine good_of_units (Legal := (plate N m S).Legal) (fun _ _ s => label_back v S s) ?_ ?_
  · intro x y h _ _ _ pd
    have flat : (∀ j, h ≠ .full j) → cut v x y (x+1) y * cut v (x+1) y (x+1) (y+1) =
        cut v x y x (y+1) * cut v x (y+1) (x+1) (y+1) := by
      intro f
      have h2 := rule_low (x := x) (y := y+1) pd f
      rw [cut_right v (by omega), cut_right v (by omega), cut_up, cut_up]
    cases h with
    | hub => exact flat fun j e => by cases e
    | half i => exact flat fun j e => by cases e
    | full j =>
      show (pageValue v (S j) x y)⁻¹ * pageValue v (S j) (x+1) y * ((pageValue v (S j) (x+1) y)⁻¹ * pageValue v (S j) (x+1) (y+1)) =
        (pageValue v (S j) x y)⁻¹ * pageValue v (S j) x (y+1) * ((pageValue v (S j) x (y+1))⁻¹ * pageValue v (S j) (x+1) (y+1))
      grp
  · intro x y x' y' h k s b pc pd pf pe
    rw [label_slide v S s, label_slide v S s, Grp.mul_one, Grp.one_mul]
    exact label_corner rel s b pc pd pf pe

end Label

end ThreeRooms
