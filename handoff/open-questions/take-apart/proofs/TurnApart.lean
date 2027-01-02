-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
set_option linter.unusedVariables false
namespace TurnApart

/-- A first motion: speed `(p, q, r)` at the corner of the box and turning rates `u, v, w`. -/
structure Motion where
  p : Int
  q : Int
  r : Int
  u : Int
  v : Int
  w : Int

namespace Motion
def alongX (m : Motion) (y z : Int) : Int := m.p + m.v * z - m.w * y
def alongY (m : Motion) (x z : Int) : Int := m.q + m.w * x - m.u * z
def alongZ (m : Motion) (x y : Int) : Int := m.r + m.u * y - m.v * x
def neg (m : Motion) : Motion := ⟨-m.p, -m.q, -m.r, -m.u, -m.v, -m.w⟩
def Zero (m : Motion) : Prop := m.p = 0 ∧ m.q = 0 ∧ m.r = 0 ∧ m.u = 0 ∧ m.v = 0 ∧ m.w = 0
end Motion
open Motion

def Box (a b c i j k : Int) : Prop := 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j < b ∧ 0 ≤ k ∧ k < c

/-- `t` is one of the two ends of the cell with number `j`. -/
def End (j t : Int) : Prop := t = j ∨ t = j + 1

structure Starts (a b c : Int) (G : Int → Int → Int → Prop) (m : Motion) : Prop where
  xu : ∀ i j k, Box a b c i j k → Box a b c (i+1) j k → G i j k → ¬ G (i+1) j k →
    ∀ y z, End j y → End k z → m.alongX y z ≤ 0
  xd : ∀ i j k, Box a b c i j k → Box a b c (i+1) j k → ¬ G i j k → G (i+1) j k →
    ∀ y z, End j y → End k z → 0 ≤ m.alongX y z
  yu : ∀ i j k, Box a b c i j k → Box a b c i (j+1) k → G i j k → ¬ G i (j+1) k →
    ∀ x z, End i x → End k z → m.alongY x z ≤ 0
  yd : ∀ i j k, Box a b c i j k → Box a b c i (j+1) k → ¬ G i j k → G i (j+1) k →
    ∀ x z, End i x → End k z → 0 ≤ m.alongY x z
  zu : ∀ i j k, Box a b c i j k → Box a b c i j (k+1) → G i j k → ¬ G i j (k+1) →
    ∀ x y, End i x → End j y → m.alongZ x y ≤ 0
  zd : ∀ i j k, Box a b c i j k → Box a b c i j (k+1) → ¬ G i j k → G i j (k+1) →
    ∀ x y, End i x → End j y → 0 ≤ m.alongZ x y

/-- The group slides off along `(d, e, f)`: pushed by any number of cells it never meets a cell of
the box that belongs to another part. -/
def SlidesOff (a b c : Int) (G : Int → Int → Int → Prop) (d e f : Int) : Prop :=
  ∀ (t : Nat) i j k, Box a b c i j k → G i j k → Box a b c (i+t*d) (j+t*e) (k+t*f) →
    G (i+t*d) (j+t*e) (k+t*f)

def Unit (d e f : Int) : Prop :=
  (d = 1 ∧ e = 0 ∧ f = 0) ∨ (d = -1 ∧ e = 0 ∧ f = 0) ∨ (d = 0 ∧ e = 1 ∧ f = 0) ∨
  (d = 0 ∧ e = -1 ∧ f = 0) ∨ (d = 0 ∧ e = 0 ∧ f = 1) ∨ (d = 0 ∧ e = 0 ∧ f = -1)

variable {a b c : Int} {G : Int → Int → Int → Prop} {m : Motion}

/-- One of the six directions is free cell by cell. -/
def Free (a b c : Int) (G : Int → Int → Int → Prop) : Prop :=
  (∀ i j k, Box a b c i j k → Box a b c (i+1) j k → G i j k → G (i+1) j k) ∨
  (∀ i j k, Box a b c i j k → Box a b c (i+1) j k → G (i+1) j k → G i j k) ∨
  (∀ i j k, Box a b c i j k → Box a b c i (j+1) k → G i j k → G i (j+1) k) ∨
  (∀ i j k, Box a b c i j k → Box a b c i (j+1) k → G i (j+1) k → G i j k) ∨
  (∀ i j k, Box a b c i j k → Box a b c i j (k+1) → G i j k → G i j (k+1)) ∨
  (∀ i j k, Box a b c i j k → Box a b c i j (k+1) → G i j (k+1) → G i j k)

/-! ### Walking along rows -/

/-- A property of whole numbers that passes from `i` to `i+1` inside `0..a` goes up. -/
theorem climb {P : Int → Prop} (h : ∀ i, 0 ≤ i → i + 1 < a → P i → P (i+1)) :
    ∀ (t : Nat) i, 0 ≤ i → i + t < a → P i → P (i + t) := by
  intro t
  induction t with
  | zero => intro i _ _ p; simpa using p
  | succ t ih =>
    intro i h0 h1 p
    have := h (i+t) (by omega) (by push_cast at h1; omega) (ih i h0 (by push_cast at h1; omega) p)
    have e : i + ((t+1 : Nat) : Int) = i + t + 1 := by push_cast; omega
    rw [e]; exact this

theorem climb_to {P : Int → Prop} (h : ∀ i, 0 ≤ i → i + 1 < a → P i → P (i+1)) {i j : Int}
    (h0 : 0 ≤ i) (ij : i ≤ j) (ja : j < a) (p : P i) : P j := by
  have e : i + ((j-i).toNat : Int) = j := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have := climb h (j - i).toNat i h0 (by rw [e]; exact ja) p
  rwa [e] at this

theorem drop_to {P : Int → Prop} (h : ∀ i, 0 ≤ i → i + 1 < a → P (i+1) → P i) {i j : Int}
    (h0 : 0 ≤ j) (ij : j ≤ i) (ia : i < a) (p : P i) : P j := by
  apply Classical.byContradiction
  intro n
  exact climb_to (P := fun i => ¬ P i) (fun i x y z w => z (h i x y w)) h0 ij ia n p

theorem free_slides (h : Free a b c G) : ∃ d e f, Unit d e f ∧ SlidesOff a b c G d e f := by
  rcases h with h | h | h | h | h | h
  · refine ⟨1,0,0,.inl ⟨rfl,rfl,rfl⟩,?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero, Int.mul_one] at *
    obtain ⟨h1,h2,h3⟩ := B; obtain ⟨h1',h2',_⟩ := B'
    exact climb_to (P := fun i => G i j k)
      (fun i x y z => h i j k ⟨x, by omega, h3⟩ ⟨by omega, y, h3⟩ z) h1 (by omega) h2' g
  · refine ⟨-1,0,0,.inr (.inl ⟨rfl,rfl,rfl⟩),?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero] at *
    obtain ⟨h1,h2,h3⟩ := B; obtain ⟨h1',h2',_⟩ := B'
    exact drop_to (P := fun i => G i j k)
      (fun i x y z => h i j k ⟨x, by omega, h3⟩ ⟨by omega, y, h3⟩ z) h1' (by omega) h2 g
  · refine ⟨0,1,0,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)),?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero, Int.mul_one] at *
    obtain ⟨h1,h2,h3,h4,h5⟩ := B; obtain ⟨_,_,h3',h4',_⟩ := B'
    exact climb_to (P := fun j => G i j k)
      (fun j x y z => h i j k ⟨h1,h2, x, by omega, h5⟩ ⟨h1,h2,by omega, y, h5⟩ z) h3 (by omega) h4' g
  · refine ⟨0,-1,0,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))),?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero] at *
    obtain ⟨h1,h2,h3,h4,h5⟩ := B; obtain ⟨_,_,h3',h4',_⟩ := B'
    exact drop_to (P := fun j => G i j k)
      (fun j x y z => h i j k ⟨h1,h2, x, by omega, h5⟩ ⟨h1,h2,by omega, y, h5⟩ z) h3' (by omega) h4 g
  · refine ⟨0,0,1,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero, Int.mul_one] at *
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B; obtain ⟨_,_,_,_,h5',h6'⟩ := B'
    exact climb_to (P := fun k => G i j k)
      (fun k x y z => h i j k ⟨h1,h2,h3,h4,x,by omega⟩ ⟨h1,h2,h3,h4,by omega,y⟩ z) h5 (by omega) h6' g
  · refine ⟨0,0,-1,.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))),?_⟩
    intro t i j k B g B'
    simp only [Int.mul_zero, Int.add_zero] at *
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B; obtain ⟨_,_,_,_,h5',h6'⟩ := B'
    exact drop_to (P := fun k => G i j k)
      (fun k x y z => h i j k ⟨h1,h2,h3,h4,x,by omega⟩ ⟨h1,h2,h3,h4,by omega,y⟩ z) h5' (by omega) h6 g

theorem Free.compl (h : Free a b c (fun i j k => ¬ G i j k)) : Free a b c G := by
  have t : ∀ {A B : Prop}, (¬ A → ¬ B) → B → A := fun h b => Classical.byContradiction fun n => h n b
  rcases h with h | h | h | h | h | h
  · exact .inr (.inl fun i j k x y => t (h i j k x y))
  · exact .inl fun i j k x y => t (h i j k x y)
  · exact .inr (.inr (.inr (.inl fun i j k x y => t (h i j k x y))))
  · exact .inr (.inr (.inl fun i j k x y => t (h i j k x y)))
  · exact .inr (.inr (.inr (.inr (.inr fun i j k x y => t (h i j k x y)))))
  · exact .inr (.inr (.inr (.inr (.inl fun i j k x y => t (h i j k x y)))))

theorem Starts.compl (h : Starts a b c G m) : Starts a b c (fun i j k => ¬ G i j k) m.neg := by
  have nn : ∀ {A : Prop}, ¬ ¬ A → A := fun h => Classical.byContradiction h
  constructor
  · intro i j k x y g g' s t hs ht
    have := h.xd i j k x y g (nn g') s t hs ht
    clear g g' nn; simp only [alongX, Motion.neg, Int.neg_mul] at this ⊢; omega
  · intro i j k x y g g' s t hs ht
    have := h.xu i j k x y (nn g) g' s t hs ht
    clear g g' nn; simp only [alongX, Motion.neg, Int.neg_mul] at this ⊢; omega
  · intro i j k x y g g' s t hs ht
    have := h.yd i j k x y g (nn g') s t hs ht
    clear g g' nn; simp only [alongY, Motion.neg, Int.neg_mul] at this ⊢; omega
  · intro i j k x y g g' s t hs ht
    have := h.yu i j k x y (nn g) g' s t hs ht
    clear g g' nn; simp only [alongY, Motion.neg, Int.neg_mul] at this ⊢; omega
  · intro i j k x y g g' s t hs ht
    have := h.zd i j k x y g (nn g') s t hs ht
    clear g g' nn; simp only [alongZ, Motion.neg, Int.neg_mul] at this ⊢; omega
  · intro i j k x y g g' s t hs ht
    have := h.zu i j k x y (nn g) g' s t hs ht
    clear g g' nn; simp only [alongZ, Motion.neg, Int.neg_mul] at this ⊢; omega

/-! ### The rules for whole rows -/

section
variable (h : Starts a b c G m) {i i' j j' k k' x y z : Int}
include h

theorem Starts.up_x (g : G i j k) (B : Box a b c i j k) (le : i ≤ i') (lt : i' < a)
    (hy : End j y) (hz : End k z) (pos : 0 < m.alongX y z) : G i' j k := by
  obtain ⟨h1,h2,h3⟩ := B
  refine climb_to (P := fun i => G i j k) ?_ h1 le lt g
  intro i x y' g
  apply Classical.byContradiction; intro n
  have := h.xu i j k ⟨x,by omega,h3⟩ ⟨by omega,y',h3⟩ g n y z hy hz
  omega

theorem Starts.down_x (g : G i j k) (B : Box a b c i j k) (le : i' ≤ i) (lt : 0 ≤ i')
    (hy : End j y) (hz : End k z) (pos : m.alongX y z < 0) : G i' j k := by
  obtain ⟨h1,h2,h3⟩ := B
  refine drop_to (P := fun i => G i j k) ?_ lt le h2 g
  intro i x y' g
  apply Classical.byContradiction; intro n
  have := h.xd i j k ⟨x,by omega,h3⟩ ⟨by omega,y',h3⟩ n g y z hy hz
  omega

theorem Starts.up_y (g : G i j k) (B : Box a b c i j k) (le : j ≤ j') (lt : j' < b)
    (hx : End i x) (hz : End k z) (pos : 0 < m.alongY x z) : G i j' k := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := B
  refine climb_to (P := fun j => G i j k) ?_ h3 le lt g
  intro j x' y' g
  apply Classical.byContradiction; intro n
  have := h.yu i j k ⟨h1,h2,x',by omega,h5⟩ ⟨h1,h2,by omega,y',h5⟩ g n x z hx hz
  omega

theorem Starts.down_y (g : G i j k) (B : Box a b c i j k) (le : j' ≤ j) (lt : 0 ≤ j')
    (hx : End i x) (hz : End k z) (pos : m.alongY x z < 0) : G i j' k := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := B
  refine drop_to (P := fun j => G i j k) ?_ lt le h4 g
  intro j x' y' g
  apply Classical.byContradiction; intro n
  have := h.yd i j k ⟨h1,h2,x',by omega,h5⟩ ⟨h1,h2,by omega,y',h5⟩ n g x z hx hz
  omega

theorem Starts.up_z (g : G i j k) (B : Box a b c i j k) (le : k ≤ k') (lt : k' < c)
    (hx : End i x) (hy : End j y) (pos : 0 < m.alongZ x y) : G i j k' := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
  refine climb_to (P := fun k => G i j k) ?_ h5 le lt g
  intro k x' y' g
  apply Classical.byContradiction; intro n
  have := h.zu i j k ⟨h1,h2,h3,h4,x',by omega⟩ ⟨h1,h2,h3,h4,by omega,y'⟩ g n x y hx hy
  omega

theorem Starts.down_z (g : G i j k) (B : Box a b c i j k) (le : k' ≤ k) (lt : 0 ≤ k')
    (hx : End i x) (hy : End j y) (pos : m.alongZ x y < 0) : G i j k' := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
  refine drop_to (P := fun k => G i j k) ?_ lt le h6 g
  intro k x' y' g
  apply Classical.byContradiction; intro n
  have := h.zd i j k ⟨h1,h2,h3,h4,x',by omega⟩ ⟨h1,h2,h3,h4,by omega,y'⟩ n g x y hx hy
  omega

end

/-! ### A row is always pushed one way or the other -/

theorem pushed_x (n : m.v ≠ 0 ∨ m.w ≠ 0) (j k : Int) :
    ∃ y z, End j y ∧ End k z ∧ (m.alongX y z < 0 ∨ 0 < m.alongX y z) := by
  apply Classical.byContradiction; intro h
  have z : ∀ y z, End j y → End k z → m.alongX y z = 0 := by
    intro y z hy hz
    apply Classical.byContradiction; intro ne
    exact h ⟨y,z,hy,hz, by omega⟩
  have h1 := z j k (.inl rfl) (.inl rfl)
  have h2 := z (j+1) k (.inr rfl) (.inl rfl)
  have h3 := z j (k+1) (.inl rfl) (.inr rfl)
  simp only [alongX, Int.mul_add, Int.mul_one] at h1 h2 h3
  omega

theorem pushed_y (n : m.u ≠ 0 ∨ m.w ≠ 0) (i k : Int) :
    ∃ x z, End i x ∧ End k z ∧ (m.alongY x z < 0 ∨ 0 < m.alongY x z) := by
  apply Classical.byContradiction; intro h
  have z : ∀ x z, End i x → End k z → m.alongY x z = 0 := by
    intro y z hy hz
    apply Classical.byContradiction; intro ne
    exact h ⟨y,z,hy,hz, by omega⟩
  have h1 := z i k (.inl rfl) (.inl rfl)
  have h2 := z (i+1) k (.inr rfl) (.inl rfl)
  have h3 := z i (k+1) (.inl rfl) (.inr rfl)
  simp only [alongY, Int.mul_add, Int.mul_one] at h1 h2 h3
  omega

theorem pushed_z (n : m.u ≠ 0 ∨ m.v ≠ 0) (i j : Int) :
    ∃ x y, End i x ∧ End j y ∧ (m.alongZ x y < 0 ∨ 0 < m.alongZ x y) := by
  apply Classical.byContradiction; intro h
  have z : ∀ x y, End i x → End j y → m.alongZ x y = 0 := by
    intro y z hy hz
    apply Classical.byContradiction; intro ne
    exact h ⟨y,z,hy,hz, by omega⟩
  have h1 := z i j (.inl rfl) (.inl rfl)
  have h2 := z (i+1) j (.inr rfl) (.inl rfl)
  have h3 := z i (j+1) (.inl rfl) (.inr rfl)
  simp only [alongZ, Int.mul_add, Int.mul_one] at h1 h2 h3
  omega

/-! ### A group that misses six corners slides off -/

theorem six_missed (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (vw : m.v ≠ 0 ∨ m.w ≠ 0) (uw : m.u ≠ 0 ∨ m.w ≠ 0) (uv : m.u ≠ 0 ∨ m.v ≠ 0)
    (n1 : ¬ G 0 0 (c-1)) (n2 : ¬ G (a-1) 0 (c-1)) (n3 : ¬ G (a-1) 0 0)
    (n4 : ¬ G (a-1) (b-1) 0) (n5 : ¬ G 0 (b-1) 0) (n6 : ¬ G 0 (b-1) (c-1)) : Free a b c G := by
  have ends : ∀ n : Int, End n n ∧ End n (n+1) := fun n => ⟨.inl rfl, .inr rfl⟩
  -- from a cell at a wall across x to a corner of this wall
  have wall : ∀ i j k, Box a b c i j k → G i j k →
      (G i 0 0 ∨ G i (b-1) 0) ∨ (G i 0 (c-1) ∨ G i (b-1) (c-1)) := by
    intro i j k B g
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    have y_end : ∀ k', 0 ≤ k' → k' < c → G i j k' → G i 0 k' ∨ G i (b-1) k' := by
      intro k' p q g
      obtain ⟨x,z,hx,hz,s | s⟩ := pushed_y uw i k'
      · exact .inl (h.down_y g ⟨h1,h2,h3,h4,p,q⟩ h3 (Int.le_refl 0) hx hz s)
      · exact .inr (h.up_y g ⟨h1,h2,h3,h4,p,q⟩ (by omega) (by omega) hx hz s)
    obtain ⟨x,y,hx,hy,s | s⟩ := pushed_z uv i j
    · exact .inl (y_end 0 (by omega) hc
        (h.down_z g ⟨h1,h2,h3,h4,h5,h6⟩ h5 (Int.le_refl 0) hx hy s))
    · exact .inr (y_end (c-1) (by omega) (by omega)
        (h.up_z g ⟨h1,h2,h3,h4,h5,h6⟩ (by omega) (by omega) hx hy s))
  have low : G 0 0 0 → ∀ i j k, Box a b c i j k → G i j k → ∀ y z, End j y → End k z →
      ¬ (G (a-1) (b-1) (c-1)) → m.alongX y z ≤ 0 := by
    intro _ i j k B g y z hy hz n
    apply Classical.byContradiction; intro s
    have g' := h.up_x g B (i' := a-1) (by have := B.2.1; omega) (by omega) hy hz (by omega)
    have := wall (a-1) j k ⟨by omega, by omega, B.2.2⟩ g'
    rcases this with (x | x) | (x | x)
    · exact n3 x
    · exact n4 x
    · exact n2 x
    · exact n x
  have high : ¬ G 0 0 0 → ∀ i j k, Box a b c i j k → G i j k → ∀ y z, End j y → End k z →
      0 ≤ m.alongX y z := by
    intro n i j k B g y z hy hz
    apply Classical.byContradiction; intro s
    have g' := h.down_x g B (i' := 0) B.1 (Int.le_refl 0) hy hz (by omega)
    have := wall 0 j k ⟨by omega, by omega, B.2.2⟩ g'
    rcases this with (x | x) | (x | x)
    · exact n x
    · exact n5 x
    · exact n1 x
    · exact n6 x
  have flat : ∀ j k, (∀ y z, End j y → End k z → m.alongX y z = 0) → False := by
    intro j k z
    obtain ⟨y,z',hy,hz,s⟩ := pushed_x vw j k
    have := z y z' hy hz
    omega
  by_cases g0 : G 0 0 0
  · by_cases g1 : G (a-1) (b-1) (c-1)
    · -- both remaining corners: impossible
      exfalso
      have X0 : ∀ y z, End 0 y → End 0 z → m.alongX y z ≤ 0 := by
        intro y z hy hz
        apply Classical.byContradiction; intro s
        exact n3 (h.up_x g0 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) hy hz (by omega))
      have Y0 : ∀ y z, End 0 y → End 0 z → m.alongY y z ≤ 0 := by
        intro y z hy hz
        apply Classical.byContradiction; intro s
        exact n5 (h.up_y g0 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) hy hz (by omega))
      have Z0 : ∀ y z, End 0 y → End 0 z → m.alongZ y z ≤ 0 := by
        intro y z hy hz
        apply Classical.byContradiction; intro s
        exact n1 (h.up_z g0 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) hy hz (by omega))
      have X1 : 0 ≤ m.alongX b c := by
        apply Classical.byContradiction; intro s
        exact n6 (h.down_x (y := b) (z := c) g1 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (by omega))
      have Y1 : 0 ≤ m.alongY a c := by
        apply Classical.byContradiction; intro s
        exact n2 (h.down_y (x := a) (z := c) g1 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (by omega))
      have Z1 : 0 ≤ m.alongZ a b := by
        apply Classical.byContradiction; intro s
        exact n4 (h.down_z (x := a) (y := b) g1 ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (by omega))
      have e0 := ends 0
      have x1 := X0 0 0 e0.1 e0.1
      have x2 := X0 1 0 e0.2 e0.1
      have x3 := X0 0 1 e0.1 e0.2
      have y1 := Y0 0 0 e0.1 e0.1
      have y2 := Y0 1 0 e0.2 e0.1
      have y3 := Y0 0 1 e0.1 e0.2
      have z1 := Z0 0 0 e0.1 e0.1
      have z2 := Z0 1 0 e0.2 e0.1
      have z3 := Z0 0 1 e0.1 e0.2
      have k1 := Int.mul_nonneg (Int.le_of_lt ha) X1
      have k2 := Int.mul_nonneg (Int.le_of_lt hb) Y1
      have k3 := Int.mul_nonneg (Int.le_of_lt hc) Z1
      simp only [alongX, alongY, alongZ] at *
      have p1 := Int.mul_nonneg (Int.le_of_lt ha) (a := a) (b := -m.p) (by omega)
      have p2 := Int.mul_nonneg (Int.le_of_lt hb) (a := b) (b := -m.q) (by omega)
      have p3 := Int.mul_nonneg (Int.le_of_lt hc) (a := c) (b := -m.r) (by omega)
      have sum : a * (m.p + m.v * c - m.w * b) + b * (m.q + m.w * a - m.u * c)
          + c * (m.r + m.u * b - m.v * a) = a * m.p + b * m.q + c * m.r := by
        have e1 : a * (m.v * c) = c * (m.v * a) := by
          rw [Int.mul_left_comm, Int.mul_comm a c, Int.mul_left_comm]
        have e2 : a * (m.w * b) = b * (m.w * a) := by
          rw [Int.mul_left_comm, Int.mul_comm a b, Int.mul_left_comm]
        have e3 : b * (m.u * c) = c * (m.u * b) := by
          rw [Int.mul_left_comm, Int.mul_comm b c, Int.mul_left_comm]
        simp only [Int.mul_add, Int.mul_sub]
        omega
      have zero : ∀ s t : Int, 0 < s → t ≤ 0 → 0 ≤ s * t → t = 0 := by
        intro s t hs ht hst
        apply Classical.byContradiction; intro n
        have := Int.mul_pos hs (b := -t) (by omega)
        rw [Int.mul_neg] at this; omega
      rw [Int.mul_neg] at p1 p2 p3
      have q1 := zero a m.p ha (by omega) (by omega)
      have q2 := zero b m.q hb (by omega) (by omega)
      have q3 := zero c m.r hc (by omega) (by omega)
      omega
    · refine .inr (.inl ?_)
      intro i j k B B' g
      apply Classical.byContradiction; intro n
      refine flat j k fun y z hy hz => ?_
      have := low g0 (i+1) j k B' g y z hy hz g1
      have := h.xd i j k B B' n g y z hy hz
      omega
  · refine .inl ?_
    intro i j k B B' g
    apply Classical.byContradiction; intro n
    refine flat j k fun y z hy hz => ?_
    have := high g0 i j k B g y z hy hz
    have := h.xu i j k B B' g n y z hy hz
    omega

/-! ### The tour through six corners -/

theorem tour (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x1 : 0 < m.alongX 0 c) (x2 : m.alongX b 0 < 0) (y1 : 0 < m.alongY a 0) (y2 : m.alongY 0 c < 0)
    (z1 : 0 < m.alongZ 0 b) (z2 : m.alongZ a 0 < 0) :
    (G 0 0 (c-1) → G (a-1) 0 (c-1)) ∧ (G (a-1) 0 (c-1) → G (a-1) 0 0) ∧
    (G (a-1) 0 0 → G (a-1) (b-1) 0) ∧ (G (a-1) (b-1) 0 → G 0 (b-1) 0) ∧
    (G 0 (b-1) 0 → G 0 (b-1) (c-1)) ∧ (G 0 (b-1) (c-1) → G 0 0 (c-1)) := by
  have lo : ∀ {n : Int}, End n n := .inl rfl
  have hi : ∀ {n : Int}, End (n-1) n := .inr (by omega)
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · exact h.up_x g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) lo hi x1
  · exact h.down_z g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) hi lo z2
  · exact h.up_y g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) hi lo y1
  · exact h.down_x g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) hi lo x2
  · exact h.up_z g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) lo hi z1
  · exact h.down_y g ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) lo hi y2

/-! ### One-sided speeds -/

theorem corner_bound (p s t B C : Int) (hB : 0 ≤ B) (hC : 0 ≤ C) {y z : Int}
    (y0 : 0 ≤ y) (y1 : y ≤ B) (z0 : 0 ≤ z) (z1 : z ≤ C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p + s*z - t*y ≤ p + s*C - t*0 ∧ p + s*0 - t*B ≤ p + s*z - t*y := by
  have a1 := Int.mul_le_mul_of_nonneg_left z1 hs
  have a2 := Int.mul_nonneg ht y0
  have a3 := Int.mul_nonneg hs z0
  have a4 := Int.mul_le_mul_of_nonneg_left y1 ht
  rw [Int.mul_zero, Int.mul_zero]
  omega

theorem oneside_x (h : Starts a b c G m) (n : m.v ≠ 0 ∨ m.w ≠ 0)
    (o : (∀ y z, 0 ≤ y → y ≤ b → 0 ≤ z → z ≤ c → 0 ≤ m.alongX y z) ∨
      (∀ y z, 0 ≤ y → y ≤ b → 0 ≤ z → z ≤ c → m.alongX y z ≤ 0)) : Free a b c G := by
  rcases o with o | o
  · refine .inl fun i j k B B' g => ?_
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_x n j k
    have := h.xu i j k B B' g n' y z hy hz
    obtain ⟨_,_,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega
  · refine .inr (.inl fun i j k B B' g => ?_)
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_x n j k
    have := h.xd i j k B B' n' g y z hy hz
    obtain ⟨_,_,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega

theorem oneside_y (h : Starts a b c G m) (n : m.u ≠ 0 ∨ m.w ≠ 0)
    (o : (∀ x z, 0 ≤ x → x ≤ a → 0 ≤ z → z ≤ c → 0 ≤ m.alongY x z) ∨
      (∀ x z, 0 ≤ x → x ≤ a → 0 ≤ z → z ≤ c → m.alongY x z ≤ 0)) : Free a b c G := by
  rcases o with o | o
  · refine .inr (.inr (.inl fun i j k B B' g => ?_))
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_y n i k
    have := h.yu i j k B B' g n' y z hy hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega
  · refine .inr (.inr (.inr (.inl fun i j k B B' g => ?_)))
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_y n i k
    have := h.yd i j k B B' n' g y z hy hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega

theorem oneside_z (h : Starts a b c G m) (n : m.u ≠ 0 ∨ m.v ≠ 0)
    (o : (∀ x y, 0 ≤ x → x ≤ a → 0 ≤ y → y ≤ b → 0 ≤ m.alongZ x y) ∨
      (∀ x y, 0 ≤ x → x ≤ a → 0 ≤ y → y ≤ b → m.alongZ x y ≤ 0)) : Free a b c G := by
  rcases o with o | o
  · refine .inr (.inr (.inr (.inr (.inl fun i j k B B' g => ?_))))
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_z n i j
    have := h.zu i j k B B' g n' y z hy hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega
  · refine .inr (.inr (.inr (.inr (.inr fun i j k B B' g => ?_))))
    apply Classical.byContradiction; intro n'
    obtain ⟨y,z,hy,hz,s⟩ := pushed_z n i j
    have := h.zd i j k B B' n' g y z hy hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    unfold End at hy hz
    have := o y z (by omega) (by omega) (by omega) (by omega)
    omega

/-- All three speeds change sign and the turning rates are not negative. -/
theorem mixed (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (vw : m.v ≠ 0 ∨ m.w ≠ 0) (uw : m.u ≠ 0 ∨ m.w ≠ 0) (uv : m.u ≠ 0 ∨ m.v ≠ 0)
    (x1 : 0 < m.alongX 0 c) (x2 : m.alongX b 0 < 0) (y1 : 0 < m.alongY a 0) (y2 : m.alongY 0 c < 0)
    (z1 : 0 < m.alongZ 0 b) (z2 : m.alongZ a 0 < 0) : Free a b c G := by
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := tour h ha hb hc x1 x2 y1 y2 z1 z2
  by_cases g : G 0 0 (c-1)
  · have g2 := t1 g
    have g3 := t2 g2
    have g4 := t3 g3
    have g5 := t4 g4
    have g6 := t5 g5
    refine Free.compl (six_missed h.compl ha hb hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [Motion.neg]; omega
    · simp only [Motion.neg]; omega
    · simp only [Motion.neg]; omega
    all_goals (intro n; exact n ‹_›)
  · exact six_missed h ha hb hc vw uw uv g (fun x => g (t6 (t5 (t4 (t3 (t2 x))))))
      (fun x => g (t6 (t5 (t4 (t3 x))))) (fun x => g (t6 (t5 (t4 x))))
      (fun x => g (t6 (t5 x))) (fun x => g (t6 x))

/-! ### Turning about the first axis -/

theorem planar (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (v0 : m.v = 0) (w0 : m.w = 0) (u0 : m.u ≠ 0)
    (y1 : 0 < m.alongY 0 0) (y2 : m.alongY 0 c < 0)
    (z1 : m.alongZ 0 0 < 0) (z2 : 0 < m.alongZ 0 b) : Free a b c G := by
  have lo : ∀ {n : Int}, End n n := .inl rfl
  have hi : ∀ {n : Int}, End (n-1) n := .inr (by omega)
  have sY : ∀ i z, m.alongY i z = m.alongY 0 z := by intro i z; simp [alongY, w0]
  have sZ : ∀ i y, m.alongZ i y = m.alongZ 0 y := by intro i y; simp [alongZ, v0]
  have home : ∀ i j k, Box a b c i j k → G i j k → G i 0 0 := by
    intro i j k B g
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    have left : ∀ k, 0 ≤ k → k < c → G i 0 k → G i 0 0 := fun k p q g =>
      h.down_z g ⟨h1,h2,by omega,hb,p,q⟩ p (Int.le_refl 0) lo lo (by rw [sZ]; exact z1)
    obtain ⟨x,z,hx,hz,s | s⟩ := pushed_y (.inl u0) i k
    · exact left k h5 h6 (h.down_y g ⟨h1,h2,h3,h4,h5,h6⟩ h3 (Int.le_refl 0) hx hz s)
    · have g1 := h.up_y g ⟨h1,h2,h3,h4,h5,h6⟩ (j' := b-1) (by omega) (by omega) hx hz s
      have g2 := h.up_z g1 ⟨h1,h2,by omega,by omega,h5,h6⟩ (k' := c-1) (by omega) (by omega) lo hi
        (by rw [sZ]; exact z2)
      have g3 := h.down_y g2 ⟨h1,h2,by omega,by omega,by omega,by omega⟩ (j' := 0) (by omega)
        (Int.le_refl 0) lo hi (by rw [sY]; exact y2)
      exact left (c-1) (by omega) (by omega) g3
  have away : ∀ i j k, Box a b c i j k → ¬ G i j k → ¬ G i 0 0 := by
    have h' := h.compl
    have nY : ∀ i z, m.neg.alongY i z = - m.alongY 0 z := by
      intro i z; rw [← sY i z]; simp only [alongY, Motion.neg, Int.neg_mul]; omega
    have nZ : ∀ i y, m.neg.alongZ i y = - m.alongZ 0 y := by
      intro i y; rw [← sZ i y]; simp only [alongZ, Motion.neg, Int.neg_mul]; omega
    intro i j k B g
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := B
    have low : ∀ k, 0 ≤ k → k < c → ¬ G i (b-1) k → ¬ G i 0 0 := by
      intro k p q g
      have g1 := h'.down_z g ⟨h1,h2,by omega,by omega,p,q⟩ p (Int.le_refl 0) lo hi
        (by rw [nZ]; omega)
      exact h'.down_y g1 ⟨h1,h2,by omega,by omega,by omega,hc⟩ (j' := 0) (by omega)
        (Int.le_refl 0) lo lo (by rw [nY]; omega)
    have n0 : m.neg.u ≠ 0 ∨ m.neg.w ≠ 0 := by left; simp only [Motion.neg]; omega
    obtain ⟨x,z,hx,hz,s | s⟩ := pushed_y n0 i k
    · have g1 := h'.down_y g ⟨h1,h2,h3,h4,h5,h6⟩ (j' := 0) h3 (Int.le_refl 0) hx hz s
      have g2 := h'.up_z g1 ⟨h1,h2,by omega,by omega,h5,h6⟩ (k' := c-1) (by omega) (by omega) lo lo
        (by rw [nZ]; omega)
      have g3 := h'.up_y g2 ⟨h1,h2,by omega,by omega,by omega,by omega⟩ (j' := b-1) (by omega)
        (by omega) lo hi (by rw [nY]; omega)
      exact low (c-1) (by omega) (by omega) g3
    · exact low k h5 h6 (h'.up_y g ⟨h1,h2,h3,h4,h5,h6⟩ (by omega) (by omega) hx hz s)
  refine .inr (.inr (.inl fun i j k B B' g => ?_))
  apply Classical.byContradiction; intro n
  exact away i (j+1) k B' n (home i j k B g)

/-! ### Turning the names of the axes round, and mirrors -/

def Motion.round (m : Motion) : Motion := ⟨m.q, m.r, m.p, m.v, m.w, m.u⟩

theorem Box.round {i j k : Int} (B : Box b c a i j k) : Box a b c k i j := by
  unfold Box at *; omega

theorem Starts.round (h : Starts a b c G m) :
    Starts b c a (fun i j k => G k i j) m.round := by
  constructor
  · intro i j k x y g g' s t hs ht
    have := h.yu k i j x.round y.round g g' t s ht hs
    simp only [alongX, alongY, Motion.round] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.yd k i j x.round y.round g g' t s ht hs
    simp only [alongX, alongY, Motion.round] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.zu k i j x.round y.round g g' t s ht hs
    simp only [alongZ, alongY, Motion.round] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.zd k i j x.round y.round g g' t s ht hs
    simp only [alongZ, alongY, Motion.round] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.xu k i j x.round y.round g g' s t hs ht
    simp only [alongX, alongZ, Motion.round] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.xd k i j x.round y.round g g' s t hs ht
    simp only [alongX, alongZ, Motion.round] at *; omega

theorem Free.round (h : Free b c a (fun i j k => G k i j)) : Free a b c G := by
  have r : ∀ {i j k : Int}, Box a b c i j k → Box b c a j k i := by
    intro i j k B; unfold Box at *; omega
  rcases h with h | h | h | h | h | h
  · exact .inr (.inr (.inl fun i j k x y => h j k i (r x) (r y)))
  · exact .inr (.inr (.inr (.inl fun i j k x y => h j k i (r x) (r y))))
  · exact .inr (.inr (.inr (.inr (.inl fun i j k x y => h j k i (r x) (r y)))))
  · exact .inr (.inr (.inr (.inr (.inr fun i j k x y => h j k i (r x) (r y)))))
  · exact .inl fun i j k x y => h j k i (r x) (r y)
  · exact .inr (.inl fun i j k x y => h j k i (r x) (r y))

def Motion.mirror (a : Int) (m : Motion) : Motion :=
  ⟨-m.p, m.q + m.w * a, m.r - m.v * a, m.u, -m.v, -m.w⟩

theorem Starts.mirror (h : Starts a b c G m) :
    Starts a b c (fun i j k => G (a-1-i) j k) (m.mirror a) := by
  have box : ∀ {i j k}, Box a b c i j k → Box a b c (a-1-i) j k := by
    intro i j k B; unfold Box at *; omega
  have next : ∀ i : Int, a-1-i = a-1-(i+1)+1 := by intro i; omega
  have e : ∀ {i x}, End i x → End (a-1-i) (a-x) := by intro i x; unfold End; omega
  constructor
  · intro i j k x y g g' s t hs ht
    have b1 := box x; have b2 := box y
    rw [next i] at b1
    have := h.xd _ j k b2 b1 g' (by rw [← next i]; exact g) s t hs ht
    simp only [alongX, Motion.mirror, Int.neg_mul] at *; omega
  · intro i j k x y g g' s t hs ht
    have b1 := box x; have b2 := box y
    rw [next i] at b1
    have := h.xu _ j k b2 b1 g' (by rw [← next i]; exact g) s t hs ht
    simp only [alongX, Motion.mirror, Int.neg_mul] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.yu _ j k (box x) (box y) g g' (a-s) t (e hs) ht
    simp only [alongY, Motion.mirror, Int.neg_mul, Int.mul_sub] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.yd _ j k (box x) (box y) g g' (a-s) t (e hs) ht
    simp only [alongY, Motion.mirror, Int.neg_mul, Int.mul_sub] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.zu _ j k (box x) (box y) g g' (a-s) t (e hs) ht
    simp only [alongZ, Motion.mirror, Int.neg_mul, Int.mul_sub] at *; omega
  · intro i j k x y g g' s t hs ht
    have := h.zd _ j k (box x) (box y) g g' (a-s) t (e hs) ht
    simp only [alongZ, Motion.mirror, Int.neg_mul, Int.mul_sub] at *; omega

theorem Free.mirror (h : Free a b c (fun i j k => G (a-1-i) j k)) : Free a b c G := by
  have box : ∀ {i j k}, Box a b c i j k → Box a b c (a-1-i) j k := by
    intro i j k B; unfold Box at *; omega
  have back : ∀ i : Int, a-1-(a-1-i) = i := by intro i; omega
  have next : ∀ i : Int, a-1-i = a-1-(i+1)+1 := by intro i; omega
  have back' : ∀ i j k, (fun i j k => G (a-1-i) j k) (a-1-i) j k ↔ G i j k := by
    intro i j k; show G (a-1-(a-1-i)) j k ↔ _; rw [back]
  rcases h with h | h | h | h | h | h
  · refine .inr (.inl fun i j k x y g => ?_)
    have b1 := box x; have b2 := box y
    rw [next i] at b1
    have := h _ j k b2 b1 ((back' _ _ _).2 g)
    rw [← next i] at this; exact (back' _ _ _).1 this
  · refine .inl fun i j k x y g => ?_
    have b1 := box x; have b2 := box y
    rw [next i] at b1
    have := h _ j k b2 b1 (by rw [← next i]; exact (back' _ _ _).2 g)
    exact (back' _ _ _).1 this
  · refine .inr (.inr (.inl fun i j k x y g => ?_))
    have := h _ j k (box x) (box y) ((back' _ _ _).2 g)
    exact (back' _ _ _).1 this
  · refine .inr (.inr (.inr (.inl fun i j k x y g => ?_)))
    have := h _ j k (box x) (box y) ((back' _ _ _).2 g)
    exact (back' _ _ _).1 this
  · refine .inr (.inr (.inr (.inr (.inl fun i j k x y g => ?_))))
    have := h _ j k (box x) (box y) ((back' _ _ _).2 g)
    exact (back' _ _ _).1 this
  · refine .inr (.inr (.inr (.inr (.inr fun i j k x y g => ?_))))
    have := h _ j k (box x) (box y) ((back' _ _ _).2 g)
    exact (back' _ _ _).1 this

/-! ### All cases -/

/-- Only the first rate can be different from zero. -/
theorem about_first (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u0 : 0 < m.u) (v0 : m.v = 0) (w0 : m.w = 0) : Free a b c G := by
  by_cases y1 : 0 < m.alongY 0 0
  · by_cases y2 : m.alongY 0 c < 0
    · by_cases z1 : m.alongZ 0 0 < 0
      · by_cases z2 : 0 < m.alongZ 0 b
        · exact planar h ha hb hc v0 w0 (by omega) y1 y2 z1 z2
        · refine oneside_z h (.inl (by omega)) (.inr fun x y x0 x1 y0 y1 => ?_)
          have := Int.mul_le_mul_of_nonneg_left y1 (Int.le_of_lt u0)
          simp only [alongZ, v0, Int.zero_mul] at *; omega
      · refine oneside_z h (.inl (by omega)) (.inl fun x y x0 x1 y0 y1 => ?_)
        have := Int.mul_nonneg (Int.le_of_lt u0) y0
        simp only [alongZ, v0, Int.zero_mul, Int.mul_zero] at *; omega
    · refine oneside_y h (.inl (by omega)) (.inl fun x z x0 x1 z0 z1 => ?_)
      have := Int.mul_le_mul_of_nonneg_left z1 (Int.le_of_lt u0)
      simp only [alongY, w0, Int.zero_mul] at *; omega
  · refine oneside_y h (.inl (by omega)) (.inr fun x z x0 x1 z0 z1 => ?_)
    have := Int.mul_nonneg (Int.le_of_lt u0) z0
    simp only [alongY, w0, Int.zero_mul, Int.mul_zero] at *; omega

theorem shift_x (h : Starts a b c G m) (v0 : m.v = 0) (w0 : m.w = 0) (p0 : m.p ≠ 0) :
    Free a b c G := by
  by_cases p : 0 < m.p
  · refine .inl fun i j k B B' g => ?_
    apply Classical.byContradiction; intro n
    have := h.xu i j k B B' g n j k (.inl rfl) (.inl rfl)
    simp only [alongX, v0, w0, Int.zero_mul] at this; omega
  · refine .inr (.inl fun i j k B B' g => ?_)
    apply Classical.byContradiction; intro n
    have := h.xd i j k B B' n g j k (.inl rfl) (.inl rfl)
    simp only [alongX, v0, w0, Int.zero_mul] at this; omega

/-- No turning rate is negative. -/
theorem plus (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u0 : 0 ≤ m.u) (v0 : 0 ≤ m.v) (w0 : 0 ≤ m.w) (ne : ¬ m.Zero) : Free a b c G := by
  by_cases two : (m.v ≠ 0 ∨ m.w ≠ 0) ∧ (m.u ≠ 0 ∨ m.w ≠ 0) ∧ (m.u ≠ 0 ∨ m.v ≠ 0)
  · obtain ⟨vw,uw,uv⟩ := two
    have bd := fun (p s t B C y z : Int) hB hC y0 y1 z0 z1 hs ht =>
      @corner_bound p s t B C hB hC y z y0 y1 z0 z1 hs ht
    by_cases x1 : 0 < m.alongX 0 c
    · by_cases x2 : m.alongX b 0 < 0
      · by_cases y1 : 0 < m.alongY a 0
        · by_cases y2 : m.alongY 0 c < 0
          · by_cases z1 : 0 < m.alongZ 0 b
            · by_cases z2 : m.alongZ a 0 < 0
              · exact mixed h ha hb hc vw uw uv x1 x2 y1 y2 z1 z2
              · refine oneside_z h uv (.inl fun x y p q r s => ?_)
                have := (bd m.r m.u m.v a b x y (by omega) (by omega) p q r s u0 v0).2
                simp only [alongZ] at *; omega
            · refine oneside_z h uv (.inr fun x y p q r s => ?_)
              have := (bd m.r m.u m.v a b x y (by omega) (by omega) p q r s u0 v0).1
              simp only [alongZ] at *; omega
          · refine oneside_y h uw (.inl fun x z p q r s => ?_)
            have := (bd m.q m.w m.u c a z x (by omega) (by omega) r s p q w0 u0).2
            simp only [alongY] at *; omega
        · refine oneside_y h uw (.inr fun x z p q r s => ?_)
          have := (bd m.q m.w m.u c a z x (by omega) (by omega) r s p q w0 u0).1
          simp only [alongY] at *; omega
      · refine oneside_x h vw (.inl fun y z p q r s => ?_)
        have := (bd m.p m.v m.w b c y z (by omega) (by omega) p q r s v0 w0).2
        simp only [alongX] at *; omega
    · refine oneside_x h vw (.inr fun y z p q r s => ?_)
      have := (bd m.p m.v m.w b c y z (by omega) (by omega) p q r s v0 w0).1
      simp only [alongX] at *; omega
  · by_cases u1 : m.u = 0
    · by_cases v1 : m.v = 0
      · by_cases w1 : m.w = 0
        · by_cases p0 : m.p = 0
          · by_cases q0 : m.q = 0
            · refine Free.round (Free.round (shift_x h.round.round u1 v1 ?_))
              intro r0; exact ne ⟨p0,q0,r0,u1,v1,w1⟩
            · exact Free.round (shift_x h.round w1 u1 q0)
          · exact shift_x h v1 w1 p0
        · exact Free.round (Free.round
            (about_first h.round.round hc ha hb (by show 0 < m.w; omega) u1 v1))
      · have w1 : m.w = 0 := by omega
        exact Free.round (about_first h.round hb hc ha (by show 0 < m.v; omega) w1 u1)
    · exact about_first h ha hb hc (by omega) (by omega) (by omega)

/-- The number of negative turning rates is even. -/
theorem even (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ne : ¬ m.Zero)
    (s : (0 ≤ m.u ∧ 0 ≤ m.v ∧ 0 ≤ m.w) ∨ (0 ≤ m.u ∧ m.v ≤ 0 ∧ m.w ≤ 0) ∨
      (m.u ≤ 0 ∧ 0 ≤ m.v ∧ m.w ≤ 0) ∨ (m.u ≤ 0 ∧ m.v ≤ 0 ∧ 0 ≤ m.w)) : Free a b c G := by
  have flip : ∀ {a b c : Int} {G : Int → Int → Int → Prop} {m : Motion}, Starts a b c G m →
      0 < a → 0 < b → 0 < c → ¬ m.Zero → 0 ≤ m.u → m.v ≤ 0 → m.w ≤ 0 → Free a b c G := by
    intro a b c G m h ha hb hc ne u0 v0 w0
    refine Free.mirror (plus h.mirror ha hb hc u0 ?_ ?_ ?_)
    · show 0 ≤ -m.v; omega
    · show 0 ≤ -m.w; omega
    · rintro ⟨h1,h2,h3,h4,h5,h6⟩
      simp only [Motion.mirror] at h1 h2 h3 h4 h5 h6
      have v1 : m.v = 0 := by omega
      have w1 : m.w = 0 := by omega
      simp only [v1, w1, Int.zero_mul] at h2 h3
      exact ne ⟨by omega, by omega, by omega, h4, v1, w1⟩
  rcases s with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩
  · exact plus h ha hb hc p q r ne
  · exact flip h ha hb hc ne p q r
  · exact Free.round (flip h.round hb hc ha (fun ⟨h1,h2,h3,h4,h5,h6⟩ => ne ⟨h3,h1,h2,h6,h4,h5⟩) q r p)
  · exact Free.round (Free.round (flip h.round.round hc ha hb
      (fun ⟨h1,h2,h3,h4,h5,h6⟩ => ne ⟨h2,h3,h1,h5,h6,h4⟩) r p q))

/-- **What can move can slide.** -/
theorem what_moves_slides (h : Starts a b c G m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ne : ¬ m.Zero) : ∃ d e f, Unit d e f ∧ SlidesOff a b c G d e f := by
  apply free_slides
  by_cases s : (0 ≤ m.u ∧ 0 ≤ m.v ∧ 0 ≤ m.w) ∨ (0 ≤ m.u ∧ m.v ≤ 0 ∧ m.w ≤ 0) ∨
      (m.u ≤ 0 ∧ 0 ≤ m.v ∧ m.w ≤ 0) ∨ (m.u ≤ 0 ∧ m.v ≤ 0 ∧ 0 ≤ m.w)
  · exact even h ha hb hc ne s
  · refine Free.compl (even h.compl ha hb hc ?_ ?_)
    · rintro ⟨h1,h2,h3,h4,h5,h6⟩
      simp only [Motion.neg] at h1 h2 h3 h4 h5 h6
      exact ne ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
    · simp only [Motion.neg]; omega

end TurnApart
namespace TurnApart.Hands

structure Vec where
  x : Int
  y : Int
  z : Int

def Hub (N : Int) (k : Nat) (o : Vec) : Prop :=
  ∃ i : Int, 0 ≤ i ∧ i < k ∧ -N ≤ o.x ∧ o.x < 2*N ∧ -(2*N) ≤ o.y - i*o.x ∧ o.y - i*o.x < 2*N ∧
    4*(i*N) ≤ o.z ∧ o.z < 4*(i*N) + 4*N ∧
    ¬ (0 ≤ o.x ∧ -N ≤ o.y - i*o.x ∧ o.y - i*o.x < N ∧ 4*(i*N) + N ≤ o.z ∧ o.z < 4*(i*N) + 3*N)

def Wide (N : Int) (k : Nat) (y : Int) : Prop := -N ≤ y ∧ y < 2*(k*N) + 4*N

def Tongue (N i : Int) (o : Vec) : Prop :=
  0 ≤ o.x ∧ o.x < 2*N ∧ -N ≤ o.y - i*o.x ∧ o.y - i*o.x < N ∧
    4*(i*N) + N ≤ o.z ∧ o.z < 4*(i*N) + 3*N

def Bar (N : Int) (k : Nat) (i : Int) (o : Vec) : Prop :=
  2*N ≤ o.x ∧ o.x < 3*N ∧ Wide N k o.y ∧ 4*(i*N) + N ≤ o.z ∧ o.z < 4*(i*N) + 4*N

def Lip (N : Int) (k : Nat) (i : Int) (o : Vec) : Prop :=
  3*N ≤ o.x ∧ o.x < 4*N ∧ Wide N k o.y ∧ 4*(i*N) - N ≤ o.z ∧ o.z < 4*(i*N) + 3*N

def Cover (N : Int) (k : Nat) (i : Int) (o : Vec) : Prop :=
  i = 0 ∧ 4*N ≤ o.x ∧ o.x < 5*N ∧ Wide N k o.y ∧ -N ≤ o.z ∧ o.z < 4*(k*N)

def Petal (N : Int) (k : Nat) (i : Int) (o : Vec) : Prop :=
  Tongue N i o ∨ Bar N k i o ∨ Lip N k i o ∨ Cover N k i o

/-- Part 0 is the hub, part `i+1` is petal `i`. -/
def Solid (N : Int) (k : Nat) : Nat → Vec → Prop
  | 0 => Hub N k
  | i+1 => Petal N k i

def Moved (S : Vec → Prop) (d : Vec) (o : Vec) : Prop := S ⟨o.x - d.x, o.y - d.y, o.z - d.z⟩

def Legal (N : Int) (k : Nat) (D : Nat → Vec) : Prop :=
  ∀ p q, p ≤ k → q ≤ k → p ≠ q → ∀ o, Moved (Solid N k p) (D p) o → ¬ Moved (Solid N k q) (D q) o

/-- Petal `i` still has its tongue in the hub, or is not farther off than three units sideways. -/
def Near (N : Int) (k : Nat) (D : Nat → Vec) : Prop :=
  ∀ i : Nat, i < k →
    -N ≤ (D (i+1)).x - (D 0).x ∧ (D (i+1)).x - (D 0).x < 2*N ∧
    -(3*N) < (D (i+1)).y - (D 0).y - i*((D (i+1)).x - (D 0).x) ∧
    (D (i+1)).y - (D 0).y - i*((D (i+1)).x - (D 0).x) < 3*N ∧
    -(3*N) < (D (i+1)).z - (D 0).z ∧ (D (i+1)).z - (D 0).z < 3*N

/-- All petals have gone out by the same `s`, petal `i` in direction `(1, i, 0)`. -/
def Spread (k : Nat) (D : Nat → Vec) (s : Int) : Prop :=
  ∀ i : Nat, i < k → (D (i+1)).x = (D 0).x + s ∧ (D (i+1)).y = (D 0).y + i*s ∧ (D (i+1)).z = (D 0).z

variable {N : Int} {k : Nat} {D : Nat → Vec}

/-- The straight tunnel leaves a petal one free direction. -/
theorem rail (hN : 0 < N) (L : Legal N k D) (i : Nat) (hi : i < k) (n : Near N k D) :
    0 ≤ (D (i+1)).x - (D 0).x ∧
    (D (i+1)).y - (D 0).y = i*((D (i+1)).x - (D 0).x) ∧ (D (i+1)).z - (D 0).z = 0 := by
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := n i hi
  have key : ∀ a c d : Int, -N ≤ a → a < 2*N → -(2*N) ≤ c → c < 2*N → 0 ≤ d → d < 4*N →
      ¬ (0 ≤ a ∧ -N ≤ c ∧ c < N ∧ N ≤ d ∧ d < 3*N) →
      ¬ ((D (i+1)).x - (D 0).x ≤ a ∧ a < (D (i+1)).x - (D 0).x + 2*N ∧
        -N ≤ c - ((D (i+1)).y - (D 0).y - i*((D (i+1)).x - (D 0).x)) ∧
        c - ((D (i+1)).y - (D 0).y - i*((D (i+1)).x - (D 0).x)) < N ∧
        N ≤ d - ((D (i+1)).z - (D 0).z) ∧ d - ((D (i+1)).z - (D 0).z) < 3*N) := by
    intro a c d a1 a2 c1 c2 d1 d2 out inn
    refine L 0 (i+1) (by omega) (by omega) (by omega)
      ⟨a + (D 0).x, i*a + c + (D 0).y, 4*(i*N) + d + (D 0).z⟩ ?_ ?_
    · refine ⟨i, by omega, by omega, ?_⟩
      have e1 : a + (D 0).x - (D 0).x = a := by omega
      have e2 : (i:Int)*a + c + (D 0).y - (D 0).y - i*a = c := by omega
      have e3 : 4*((i:Int)*N) + d + (D 0).z - (D 0).z = 4*(i*N) + d := by omega
      simp only [e1, e2, e3]
      refine ⟨a1,a2,c1,c2,by omega,by omega,?_⟩
      intro h; exact out (by omega)
    · refine .inl ?_
      have e1 : a + (D 0).x - (D (i+1)).x = a - ((D (i+1)).x - (D 0).x) := by omega
      have e2 : (i:Int)*a + c + (D 0).y - (D (i+1)).y - i*(a - ((D (i+1)).x - (D 0).x))
          = c - ((D (i+1)).y - (D 0).y - i*((D (i+1)).x - (D 0).x)) := by
        rw [Int.mul_sub]; omega
      have e3 : 4*((i:Int)*N) + d + (D 0).z - (D (i+1)).z
          = 4*(i*N) + (d - ((D (i+1)).z - (D 0).z)) := by omega
      simp only [Tongue, e1, e2, e3]
      omega
  generalize (D (i+1)).x - (D 0).x = X at *
  have e : ∃ t, t = (D (i+1)).y - (D 0).y - i*X := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := e
  rw [← ht] at key n3 n4
  generalize (D (i+1)).z - (D 0).z = Z at *
  generalize hM : (if X < 0 then 0 else X) = M
  have M1 : 0 ≤ M ∧ X ≤ M ∧ M < X + 2*N ∧ M < 2*N := by
    by_cases h : X < 0
    · rw [if_pos h] at hM; omega
    · rw [if_neg h] at hM; omega
  have z0 : Z = 0 := by
    apply Classical.byContradiction; intro z
    generalize hc : (if t < -N then -(2*N) else if t ≤ N then t - 0 else t - N) = c0
    have c1 : -(2*N) ≤ c0 ∧ c0 < 2*N ∧ -N ≤ c0 - t ∧ c0 - t < N := by
      by_cases h : t < -N
      · rw [if_pos h] at hc; omega
      · rw [if_neg h] at hc
        by_cases h' : t ≤ N
        · rw [if_pos h'] at hc; omega
        · rw [if_neg h'] at hc; omega
    by_cases h : 0 < Z
    · by_cases h2 : Z ≤ 2*N
      · exact key M c0 (3*N) (by omega) (by omega) c1.1 c1.2.1 (by omega) (by omega)
          (by omega) (by omega)
      · exact key M c0 (N + Z) (by omega) (by omega) c1.1 c1.2.1 (by omega) (by omega)
          (by omega) (by omega)
    · by_cases h2 : -(2*N) < Z
      · exact key M c0 (N-1) (by omega) (by omega) c1.1 c1.2.1 (by omega) (by omega)
          (by omega) (by omega)
      · exact key M c0 (3*N + Z - 1) (by omega) (by omega) c1.1 c1.2.1 (by omega) (by omega)
          (by omega) (by omega)
  have t0 : t = 0 := by
    apply Classical.byContradiction; intro z
    by_cases h : 0 < t
    · by_cases h2 : t ≤ 2*N
      · exact key M N N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · exact key M (t-N) N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
    · by_cases h2 : -(2*N) < t
      · exact key M (-N-1) N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · exact key M (t+N-1) N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
  have x0 : 0 ≤ X := by
    apply Classical.byContradiction; intro z
    exact key X 0 N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  exact ⟨x0, by omega, z0⟩

theorem meet {a b l : Int} (h1 : b < a + l) (h2 : a < b + l) :
    ∃ x, a ≤ x ∧ x < a + l ∧ b ≤ x ∧ x < b + l := by
  by_cases h : a ≤ b
  · exact ⟨b, h, h1, Int.le_refl b, by omega⟩
  · exact ⟨a, Int.le_refl a, by omega, by omega, h2⟩

theorem wide_bound {k i : Nat} (hi : i < k) {t : Int} (t1 : -(2*N) ≤ t) (t2 : t ≤ 2*N)
    (hN : 0 < N) : -(2*(k*N)) ≤ i*t ∧ i*t ≤ 2*(k*N) := by
  have a := Int.mul_le_mul_of_nonneg_left t2 (Int.ofNat_nonneg i)
  have b := Int.mul_le_mul_of_nonneg_left t1 (Int.ofNat_nonneg i)
  have c : (i:Int)*(2*N) ≤ k*(2*N) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have e : (k:Int)*(2*N) = 2*(k*N) := by rw [Int.mul_left_comm]
  rw [Int.mul_neg] at b
  omega

/-- The bar of petal `i` cannot pass the lip of petal `j = i+1`. -/
theorem bar_lip {i j : Int} (hj : j = i + 1) {d e : Vec} (z : d.z = e.z)
    (ahead : e.x < d.x) (near : d.x < e.x + 2*N)
    (w1 : e.y < d.y + 2*(k*N) + 5*N) (w2 : d.y < e.y + 2*(k*N) + 5*N) (hN : 0 < N) :
    ∃ o, Moved (Bar N k i) d o ∧ Moved (Lip N k j) e o := by
  obtain ⟨x,x1,x2,x3,x4⟩ := meet (a := 2*N + d.x) (b := 3*N + e.x) (l := N) (by omega) (by omega)
  obtain ⟨y,y1,y2,y3,y4⟩ := meet (a := d.y - N) (b := e.y - N) (l := 2*(k*N) + 5*N)
    (by omega) (by omega)
  have cz : j*N = i*N + N := by rw [hj, Int.add_mul, Int.one_mul]
  refine ⟨⟨x, y, 4*(i*N) + 3*N + d.z⟩, ?_, ?_⟩
  · simp only [Moved, Bar, Wide]; omega
  · simp only [Moved, Lip, Wide, cz]; omega

/-- The lip of petal `i` cannot pass the cover, which belongs to petal 0. -/
theorem lip_cover {i : Int} (i0 : 0 ≤ i) (ik : i*N + N ≤ k*N) (iN : 0 ≤ i*N) {d e : Vec}
    (z : d.z = e.z) (ahead : e.x < d.x) (near : d.x < e.x + 2*N)
    (w1 : e.y < d.y + 2*(k*N) + 5*N) (w2 : d.y < e.y + 2*(k*N) + 5*N) (hN : 0 < N) :
    ∃ o, Moved (Lip N k i) d o ∧ Moved (Cover N k 0) e o := by
  obtain ⟨x,x1,x2,x3,x4⟩ := meet (a := 3*N + d.x) (b := 4*N + e.x) (l := N) (by omega) (by omega)
  obtain ⟨y,y1,y2,y3,y4⟩ := meet (a := d.y - N) (b := e.y - N) (l := 2*(k*N) + 5*N)
    (by omega) (by omega)
  refine ⟨⟨x, y, 4*(i*N) + d.z⟩, ?_, ?_⟩
  · simp only [Moved, Lip, Wide]; omega
  · simp only [Moved, Cover, Wide]; refine ⟨trivial, ?_⟩; omega

/-- **The only way is together.** -/
theorem together (hN : 0 < N) (hk : 0 < k) (L : Legal N k D) (n : Near N k D) :
    ∃ s, 0 ≤ s ∧ s < 2*N ∧ Spread k D s := by
  have R := fun i hi => rail hN L i hi n
  have kN : 0 ≤ (k:Int)*N := Int.mul_nonneg (by omega) (by omega)
  -- a petal cannot get ahead of the next one
  have next : ∀ i : Nat, i + 1 < k → (D (i+1)).x - (D 0).x ≤ (D (i+2)).x - (D 0).x := by
    intro i hi
    apply Classical.byContradiction; intro h
    obtain ⟨a1,a2,a3⟩ := R i (by omega)
    obtain ⟨b1,b2,b3⟩ := R (i+1) hi
    have s1 := (n i (by omega)).2.1
    have cast : ((i+1 : Nat) : Int) = i + 1 := by omega
    rw [show i+1+1 = i+2 from rfl] at b1 b2 b3
    rw [cast, Int.add_mul, Int.one_mul] at b2
    have w := wide_bound (k := k) (show i < k by omega)
      (t := ((D (i+1)).x - (D 0).x) - ((D (i+2)).x - (D 0).x)) (by omega) (by omega) hN
    rw [Int.mul_sub] at w
    obtain ⟨o,p,q⟩ := bar_lip (N := N) (k := k) (i := i) (j := ((i+1:Nat):Int)) cast
      (d := D (i+1)) (e := D (i+2)) (by omega) (by omega) (by omega) (by omega) (by omega) hN
    exact L (i+1) (i+2) (by omega) (by omega) (by omega) o (.inr (.inl p)) (.inr (.inr (.inl q)))
  -- no petal can get ahead of the first one
  have first : ∀ i : Nat, 0 < i → i < k → (D (i+1)).x - (D 0).x ≤ (D 1).x - (D 0).x := by
    intro i i0 hi
    apply Classical.byContradiction; intro h
    obtain ⟨a1,a2,a3⟩ := R i hi
    obtain ⟨b1,b2,b3⟩ := R 0 hk
    have s1 := (n i hi).2.1
    rw [Nat.zero_add] at b1 b2 b3
    rw [Int.ofNat_zero, Int.zero_mul] at b2
    have w := wide_bound (k := k) hi (t := (D (i+1)).x - (D 0).x) (by omega) (by omega) hN
    have iN : (i:Int)*N + N ≤ k*N := by
      have := Int.mul_le_mul_of_nonneg_right (c := N) (show (i:Int)+1 ≤ k by omega) (by omega)
      rwa [Int.add_mul, Int.one_mul] at this
    obtain ⟨o,p,q⟩ := lip_cover (N := N) (k := k) (i := i) (by omega) iN
      (Int.mul_nonneg (by omega) (by omega))
      (d := D (i+1)) (e := D 1) (by omega) (by omega) (by omega) (by omega) (by omega) hN
    exact L (i+1) 1 (by omega) (by omega) (by omega) o (.inr (.inr (.inl p))) (.inr (.inr (.inr q)))
  have up : ∀ i : Nat, i < k → (D 1).x - (D 0).x ≤ (D (i+1)).x - (D 0).x := by
    intro i
    induction i with
    | zero => intro _; exact Int.le_refl _
    | succ i ih => intro hi; exact Int.le_trans (ih (by omega)) (next i hi)
  have s0 := n 0 hk
  have r0 := R 0 hk
  rw [Nat.zero_add] at s0 r0
  refine ⟨(D 1).x - (D 0).x, r0.1, s0.2.1, fun i hi => ?_⟩
  have eq : (D (i+1)).x - (D 0).x = (D 1).x - (D 0).x := by
    by_cases i0 : i = 0
    · subst i0; rfl
    · exact Int.le_antisymm (first i (by omega) hi) (up i hi)
  obtain ⟨_,r1,r2⟩ := R i hi
  rw [eq] at r1
  exact ⟨by omega, by omega, by omega⟩

/-- Two parts that go the same way: then nothing has moved. So `k+1` parts need `k+1` hands. -/
theorem all_different (hN : 0 < N) (hk : 0 < k) (L : Legal N k D) (n : Near N k D)
    {p q : Nat} (hp : p ≤ k) (hq : q ≤ k) (ne : p ≠ q) (same : D p = D q) :
    ∀ r, r ≤ k → D r = D 0 := by
  obtain ⟨s,s0,_,S⟩ := together hN hk L n
  have sz : s = 0 := by
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd rfl ne
      | succ q => have := (S q (by omega)).1; rw [← same] at this; omega
    | succ p =>
      cases q with
      | zero => have := (S p (by omega)).1; rw [same] at this; omega
      | succ q =>
        have a := (S p (by omega)).2.1
        have b := (S q (by omega)).2.1
        rw [same] at a
        have e : ((p:Int) - q) * s = 0 := by rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.1 e with h | h
        · omega
        · exact h
  intro r hr
  cases r with
  | zero => rfl
  | succ r =>
    obtain ⟨a,b,c⟩ := S r (by omega)
    rw [sz] at a b
    rw [Int.mul_zero] at b
    cases h1 : D (r+1); cases h0 : D 0
    rw [h1, h0] at a b c
    simp only [Int.add_zero] at a b c
    rw [a, b, c]

/-- **Together it works.** All petals can go out by the same `s`, as far as you like. -/
theorem spread_legal (hN : 0 < N) {s : Int} (s0 : 0 ≤ s) (S : Spread k D s) : Legal N k D := by
  have layer : ∀ {i j : Int}, i < j → i*N + N ≤ j*N := by
    intro i j h
    have := Int.mul_le_mul_of_nonneg_right (c := N) (show i+1 ≤ j by omega) (by omega)
    rwa [Int.add_mul, Int.one_mul] at this
  have hub : ∀ i : Nat, i < k → ∀ o, Moved (Hub N k) (D 0) o → ¬ Moved (Petal N k i) (D (i+1)) o := by
    intro i hi o h h'
    obtain ⟨e1,e2,e3⟩ := S i hi
    obtain ⟨j,j0,jk,h1,h2,h3,h4,h5,h6,h7⟩ := h
    simp only [Moved, Petal, Tongue, Bar, Lip, Cover, e1, e2, e3] at h' h1 h2 h3 h4 h5 h6 h7
    rcases h' with h' | h' | h' | h'
    · obtain ⟨g1,g2,g3,g4,g5,g6⟩ := h'
      have ij : j = i := by
        rcases Int.lt_trichotomy j i with c | c | c
        · have := layer c; omega
        · exact c
        · have := layer c; omega
      subst ij
      have ex : (i:Int)*(o.x - ((D 0).x + s)) = i*(o.x - (D 0).x) - i*s := by
        rw [← Int.mul_sub]; congr 1; omega
      rw [ex] at g3 g4
      exact h7 (by omega)
    · omega
    · omega
    · omega
  have petals : ∀ i j : Nat, i < j → j < k → ∀ o, Moved (Petal N k i) (D (i+1)) o →
      ¬ Moved (Petal N k j) (D (j+1)) o := by
    intro i j ij hj o h h'
    obtain ⟨e1,e2,e3⟩ := S i (by omega)
    obtain ⟨f1,f2,f3⟩ := S j hj
    have l := layer (i := i) (j := j) (by omega)
    have j0 : (j:Int) ≠ 0 := by omega
    simp only [Moved, Petal, Tongue, Bar, Lip, Cover, e1, e3, f1, f3] at h h'
    rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
      first
      | exact j0 h'.1
      | (obtain ⟨a1,a2,a3⟩ := h; obtain ⟨b1,b2,b3⟩ := h'; omega)
  intro p q hp hq ne o a b
  cases p with
  | zero =>
    cases q with
    | zero => exact ne rfl
    | succ q => exact hub q (by omega) o a b
  | succ p =>
    cases q with
    | zero => exact hub p (by omega) o b a
    | succ q =>
      rcases Nat.lt_or_gt_of_ne (show p ≠ q by omega) with h | h
      · exact petals p q h (by omega) o a b
      · exact petals q p h (by omega) o b a

/-- **And it comes apart.** For every distance `M` the petals can go out so far that any two parts
are more than `M` apart along x or along y. -/
theorem comes_apart (hN : 0 < N) (M : Int) (hM : 0 ≤ M) :
    ∃ s, 0 ≤ s ∧ ∀ D, Spread k D s → ∀ p q, p ≤ k → q ≤ k → p ≠ q → ∀ o o',
      Moved (Solid N k p) (D p) o → Moved (Solid N k q) (D q) o' →
      (o.x + M < o'.x ∨ o'.x + M < o.x) ∨ (o.y + M < o'.y ∨ o'.y + M < o.y) := by
  have kN : 0 ≤ (k:Int)*N := Int.mul_nonneg (by omega) (by omega)
  refine ⟨M + 2*(k*N) + 5*N, by omega, ?_⟩
  intro D S
  generalize hs : M + 2*(k*N) + 5*N = s at S
  -- every point of a petal lies in this box
  have inn : ∀ i : Nat, i < k → ∀ o, Moved (Petal N k i) (D (i+1)) o →
      (D 0).x + s ≤ o.x ∧ (D 0).y + i*s - N ≤ o.y ∧ o.y < (D 0).y + i*s + 2*(k*N) + 4*N := by
    intro i hi o h
    obtain ⟨e1,e2,e3⟩ := S i hi
    simp only [Moved, Petal, Tongue, Bar, Lip, Cover, Wide, e1, e2, e3] at h
    rcases h with h | h | h | h
    · obtain ⟨g1,g2,g3,g4,g5,g6⟩ := h
      have w := wide_bound (k := k) hi (t := o.x - ((D 0).x + s)) (by omega) (by omega) hN
      have w0 : 0 ≤ (i:Int)*(o.x - ((D 0).x + s)) := Int.mul_nonneg (by omega) (by omega)
      omega
    · omega
    · omega
    · omega
  have hub : ∀ o, Moved (Hub N k) (D 0) o → o.x < (D 0).x + 2*N := by
    rintro o ⟨j,_,_,_,h,_⟩
    simp only at h; omega
  have far : ∀ i j : Nat, i < j → (i:Int)*s + s ≤ j*s := by
    intro i j h
    have := Int.mul_le_mul_of_nonneg_right (c := s) (show (i:Int)+1 ≤ j by omega) (by omega)
    rwa [Int.add_mul, Int.one_mul] at this
  intro p q hp hq ne o o' a b
  cases p with
  | zero =>
    cases q with
    | zero => exact absurd rfl ne
    | succ q =>
      have := hub o a
      have := inn q (by omega) o' b
      left; left; omega
  | succ p =>
    have a' := inn p (by omega) o a
    cases q with
    | zero => have := hub o' b; left; right; omega
    | succ q =>
      have b' := inn q (by omega) o' b
      rcases Nat.lt_or_gt_of_ne (show p ≠ q by omega) with h | h
      · have := far p q h; right; left; omega
      · have := far q p h; right; right; omega

/-- A motion in small steps from home. In each step every part shifts by at most `e` along every
axis, and every arrangement on the way is legal. -/
inductive Walk (N : Int) (k : Nat) (e : Int) : (Nat → Vec) → Prop
  | home : Walk N k e (fun _ => ⟨0,0,0⟩)
  | step {D E} : Walk N k e D → Legal N k E →
      (∀ p, p ≤ k → -e ≤ (E p).x - (D p).x ∧ (E p).x - (D p).x ≤ e ∧
        -e ≤ (E p).y - (D p).y ∧ (E p).y - (D p).y ≤ e ∧
        -e ≤ (E p).z - (D p).z ∧ (E p).z - (D p).z ≤ e) → Walk N k e E

/-- **Every motion starts that way.** At each moment of a motion in small steps, either all petals
have gone out by the same `s`, or there was an earlier moment at which all of them were at the end
of their tunnels together. -/
theorem until_out (hN : 0 < N) (hk : 0 < k) {e : Int} (e0 : 0 ≤ e) (fine : k*(2*e) + 2*e < N)
    (W : Walk N k e D) :
    (∃ s, 0 ≤ s ∧ s < 2*N ∧ Spread k D s) ∨
    ∃ E s, Walk N k e E ∧ Spread k E s ∧ 2*N - 2*e ≤ s ∧ s < 2*N := by
  induction W with
  | home =>
    refine .inl ⟨0, Int.le_refl 0, by omega, fun i _ => ?_⟩
    simp
  | @step D E W L small ih =>
    rcases ih with ⟨s,s0,s1,S⟩ | h
    · by_cases c : 2*N - 2*e ≤ s
      · exact .inr ⟨D,s,W,S,c,s1⟩
      · refine .inl (together hN hk L fun i hi => ?_)
        obtain ⟨a1,a2,a3⟩ := S i hi
        obtain ⟨b1,b2,b3,b4,b5,b6⟩ := small (i+1) (by omega)
        obtain ⟨c1,c2,c3,c4,c5,c6⟩ := small 0 (by omega)
        have ex : ∃ t, (E (i+1)).x - (E 0).x = s + t := ⟨(E (i+1)).x - (E 0).x - s, by omega⟩
        obtain ⟨t,ht⟩ := ex
        rw [ht, Int.mul_add]
        have t1 : -(2*e) ≤ t := by omega
        have t2 : t ≤ 2*e := by omega
        have m1 := Int.mul_le_mul_of_nonneg_left t2 (Int.ofNat_nonneg i)
        have m2 := Int.mul_le_mul_of_nonneg_left t1 (Int.ofNat_nonneg i)
        have m3 : (i:Int)*(2*e) ≤ k*(2*e) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have m4 : 0 ≤ (k:Int)*(2*e) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at m2
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
    · exact .inr h

end TurnApart.Hands
