-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
`every_presentation`, `deforms_iff`, `word_play`: for every finite presentation one plate and one slider whose closed plays form the group.
-/
namespace ThreeRooms
open StepGraphs

/-! ## Groups -/

/-- A group. Some of the laws follow from the others. -/
class Grp (G : Type) extends Mul G where
  one : G
  inv : G → G
  mul_assoc' : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul' : ∀ a : G, one * a = a
  mul_one' : ∀ a : G, a * one = a
  inv_mul' : ∀ a : G, inv a * a = one
  mul_inv' : ∀ a : G, a * inv a = one

instance (G : Type) [Grp G] : OfNat G 1 := ⟨Grp.one⟩
postfix:max "⁻¹" => Grp.inv

namespace Grp
variable {G : Type} [Grp G]
theorem mul_assoc (a b c : G) : a * b * c = a * (b * c) := Grp.mul_assoc' a b c
theorem one_mul (a : G) : 1 * a = a := Grp.one_mul' a
theorem mul_one (a : G) : a * 1 = a := Grp.mul_one' a
theorem inv_mul (a : G) : a⁻¹ * a = 1 := Grp.inv_mul' a
theorem mul_inv (a : G) : a * a⁻¹ = 1 := Grp.mul_inv' a
theorem inv_mul_left (a b : G) : a⁻¹ * (a * b) = b := by rw [← mul_assoc, inv_mul, one_mul]
theorem mul_inv_left (a b : G) : a * (a⁻¹ * b) = b := by rw [← mul_assoc, mul_inv, one_mul]
theorem left_cancel {a b c : G} (h : a * b = a * c) : b = c := by rw [← inv_mul_left a b, h, inv_mul_left]
theorem right_cancel {a b c : G} (h : b * a = c * a) : b = c := by
  have e : b * a * a⁻¹ = c * a * a⁻¹ := by rw [h]
  rwa [mul_assoc, mul_assoc, mul_inv, mul_one, mul_one] at e
theorem eq_inv {a b : G} (h : a * b = 1) : b = a⁻¹ := left_cancel (a := a) (by rw [h, mul_inv])
theorem inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  (eq_inv (by rw [mul_assoc, mul_inv_left, mul_inv])).symm
theorem inv_inv (a : G) : a⁻¹⁻¹ = a := (eq_inv (inv_mul a)).symm
theorem inv_one : (1 : G)⁻¹ = 1 := (eq_inv (mul_one 1)).symm
theorem self_one {a : G} (h : a * a = a) : a = 1 := left_cancel (a := a) (by rw [h, mul_one])
end Grp

/-- Puts a product of letters and inverse letters into shortest form. -/
macro "grp" : tactic => `(tactic| simp only [Grp.mul_assoc, Grp.one_mul, Grp.mul_one, Grp.inv_mul,
  Grp.mul_inv, Grp.inv_mul_left, Grp.mul_inv_left, Grp.inv_rev, Grp.inv_inv, Grp.inv_one])

/-! ## Labels

A label gives every step an element of a group. It is good if a step cancels the step back and if
both ways around a legal square have the same product. Then the product along a play does not
change when the play deforms. -/

section Labels
variable {X : Type} {G : Type} [Grp G] {adj : X → X → Prop} {P : X → Prop}

structure Good (adj : X → X → Prop) (P : X → Prop) (l : X → X → G) : Prop where
  back : ∀ {c d}, P c → P d → adj c d → l c d * l d c = 1
  square : ∀ {c d e f}, P c → P d → P e → P f → adj c d → adj d e → adj c f → adj f e →
    l c d * l d e = l c f * l f e

/-- The product of the labels along a play. -/
def total (l : X → X → G) : X → List X → G
  | _, [] => 1
  | c, d :: α => l c d * total l d α

theorem total_deforms {l : X → X → G} (g : Good adj P l) {c : X} {α β : List X}
    (h : Homotopic adj P c α β) : P c → total l c α = total l c β := by
  induction h with
  | refl _ _ => intro _; rfl
  | symm _ ih => intro p; exact (ih p).symm
  | trans _ _ ih ih' => intro p; exact (ih p).trans (ih' p)
  | cons pd _ _ ih => intro _; show l _ _ * _ = l _ _ * _; rw [ih pd]
  | back α pd a =>
    intro p; show l _ _ * (l _ _ * _) = _
    rw [← Grp.mul_assoc, g.back p pd a, Grp.one_mul]
  | square α pd pe pf a b a' b' =>
    intro p; show l _ _ * (l _ _ * _) = l _ _ * (l _ _ * _)
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, g.square p pd pe pf a b a' b']

theorem total_append (l : X → X → G) {c d : X} {α : List X} (h : Play adj P c α d) (β : List X) :
    total l c (α ++ β) = total l c α * total l d β := by
  induction h with
  | stop _ => exact (Grp.one_mul _).symm
  | move _ _ _ ih =>
    rw [List.cons_append]
    show l _ _ * _ = l _ _ * _ * _
    rw [ih, Grp.mul_assoc]

/-- The same play backwards. -/
def back : X → List X → List X
  | _, [] => []
  | c, d :: α => back d α ++ [c]

theorem play_back (sym : ∀ {a b}, adj a b → adj b a) {c d : X} {α : List X}
    (h : Play adj P c α d) : Play adj P d (back c α) c := by
  induction h with
  | stop h => exact .stop h
  | move p a q ih => exact ih.append (.move q.first (sym a) (.stop p))

theorem back_right {c d : X} {α : List X} (h : Play adj P c α d) :
    Homotopic adj P c (α ++ back c α) [] := by
  induction h with
  | stop _ => exact .refl _ _
  | @move c x e α _ a q ih =>
    have := (Homotopic.cons q.first a (ih.right [c])).trans (.back [] q.first a)
    simpa only [back, List.cons_append, List.append_assoc, List.nil_append] using this

theorem back_left (sym : ∀ {a b}, adj a b → adj b a) {c d : X} {α : List X}
    (h : Play adj P c α d) : Homotopic adj P d (back c α ++ α) [] := by
  induction h with
  | stop _ => exact .refl _ _
  | @move c x e α p a q ih =>
    have := (Homotopic.left (play_back sym q) (Homotopic.back α p (sym a))).trans ih
    simpa only [back, List.append_assoc, List.cons_append, List.nil_append] using this

theorem deforms_append {c d : X} {α α' β β' : List X} (h : Play adj P c α d)
    (k : Homotopic adj P c α α') (k' : Homotopic adj P d β β') :
    Homotopic adj P c (α ++ β) (α' ++ β') := (Homotopic.left h k').trans (k.right β')

end Labels

/-! ## Machines and their closed plays -/

/-- Poses, steps that can be taken back, the legal poses and a base pose. -/
structure Machine where
  Pose : Type
  Step : Pose → Pose → Prop
  Legal : Pose → Prop
  base : Pose
  undo : ∀ {a b}, Step a b → Step b a
  start : Legal base

namespace Machine
variable (M : Machine)

/-- `M.Play c α d`: the poses in the list `α` lead from `c` to `d` by legal steps. -/
abbrev Play (c : M.Pose) (α : List M.Pose) (d : M.Pose) : Prop := StepGraphs.Play M.Step M.Legal c α d

/-- Two plays from `c` deform into each other when one changes into the other by the two changes:
insert or delete a step that is undone at once, and go around a legal square the other way. -/
abbrev Deforms (c : M.Pose) (α β : List M.Pose) : Prop := StepGraphs.Homotopic M.Step M.Legal c α β

/-- The closed plays at the base. -/
def Closed : Type := { α : List M.Pose // M.Play M.base α M.base }

instance closedSetoid : Setoid M.Closed :=
  ⟨fun α β => M.Deforms M.base α.1 β.1, fun _ => .refl _ _, .symm, .trans⟩

/-- The closed plays at the base up to deformation. -/
def Loops : Type := Quotient M.closedSetoid

variable {M}

/-- The class of a closed play. -/
def cls (α : List M.Pose) (h : M.Play M.base α M.base) : M.Loops := Quotient.mk M.closedSetoid ⟨α, h⟩

theorem cls_eq {α β : List M.Pose} {h : M.Play M.base α M.base} {k : M.Play M.base β M.base}
    (d : M.Deforms M.base α β) : cls α h = cls β k := Quotient.sound (s := M.closedSetoid) d

theorem eq_of_cls {α β : List M.Pose} {h : M.Play M.base α M.base} {k : M.Play M.base β M.base}
    (e : cls α h = cls β k) : M.Deforms M.base α β := Quotient.exact (s := M.closedSetoid) e

@[elab_as_elim]
theorem induct {C : M.Loops → Prop} (x : M.Loops) (h : ∀ α k, C (cls α k)) : C x :=
  Quotient.ind (s := M.closedSetoid) (fun a => h a.1 a.2) x

theorem deforms_back {c d : M.Pose} {α β : List M.Pose} (h : M.Play c α d) (k : M.Play c β d)
    (e : M.Deforms c α β) : M.Deforms d (back c α) (back c β) := by
  have hb := play_back M.undo h
  have s1 : M.Deforms d (back c α ++ (β ++ back c β)) (back c α ++ []) := Homotopic.left hb (back_right k)
  have s2 : M.Deforms d (back c α ++ (α ++ back c β)) (back c α ++ (β ++ back c β)) :=
    Homotopic.left hb (e.right _)
  have s3 : M.Deforms d ((back c α ++ α) ++ back c β) ([] ++ back c β) := (back_left M.undo h).right _
  rw [List.append_nil] at s1
  rw [List.append_assoc] at s3
  exact (s1.symm.trans s2.symm).trans s3

def loopMul : M.Loops → M.Loops → M.Loops :=
  Quotient.lift₂ (s₁ := M.closedSetoid) (s₂ := M.closedSetoid)
    (fun α β => cls (α.1 ++ β.1) (α.2.append β.2))
    (fun α _ _ _ h k => cls_eq (deforms_append α.2 h k))

def loopInv : M.Loops → M.Loops :=
  Quotient.lift (s := M.closedSetoid) (fun α => cls (back M.base α.1) (play_back M.undo α.2))
    (fun α β h => cls_eq (deforms_back α.2 β.2 h))

/-- The closed plays form a group. One play is followed by the other. -/
instance : Grp M.Loops where
  mul := loopMul
  one := cls [] (.stop M.start)
  inv := loopInv
  mul_assoc' := by
    intro a b c
    induction a using induct with | h α ha =>
    induction b using induct with | h β hb =>
    induction c using induct with | h γ hc =>
    exact cls_eq (by rw [List.append_assoc]; exact .refl _ _)
  one_mul' := by
    intro a
    induction a using induct with | h α ha => rfl
  mul_one' := by
    intro a
    induction a using induct with | h α ha =>
    exact cls_eq (by rw [List.append_nil]; exact .refl _ _)
  inv_mul' := by
    intro a
    induction a using induct with | h α ha => exact cls_eq (back_left M.undo ha)
  mul_inv' := by
    intro a
    induction a using induct with | h α ha => exact cls_eq (back_right ha)

theorem cls_mul {α β : List M.Pose} (h : M.Play M.base α M.base) (k : M.Play M.base β M.base) :
    cls α h * cls β k = cls (α ++ β) (h.append k) := rfl

/-! ### The label that knows every closed play -/

/-- Some play leads from the base to `c`. -/
def Near (c : M.Pose) : Prop := ∃ α, M.Play M.base α c

theorem Near.step {c d : M.Pose} (h : Near c) (l : M.Legal d) (s : M.Step c d) : Near d :=
  let ⟨_, k⟩ := h; ⟨_, k.append (.move k.last s (.stop l))⟩

theorem near_base : Near M.base := ⟨[], .stop M.start⟩

open Classical in
/-- A chosen play from the base to `c`. -/
noncomputable def home (c : M.Pose) : List M.Pose := if h : Near c then Classical.choose h else []

theorem home_play {c : M.Pose} (h : Near c) : M.Play M.base (home c) c := by
  unfold home; rw [dif_pos h]; exact Classical.choose_spec h

open Classical in
/-- The closed play that goes to `c`, makes the step to `d` and returns. -/
noncomputable def stepLoop (c d : M.Pose) : M.Loops :=
  if h : Near c ∧ M.Legal d ∧ M.Step c d then
    cls (home c ++ d :: back M.base (home d)) ((home_play h.1).append
      (.move (home_play h.1).last h.2.2 (play_back M.undo (home_play (h.1.step h.2.1 h.2.2)))))
  else 1

theorem total_stepLoop {d : M.Pose} {c : M.Pose} {α : List M.Pose} (h : M.Play c α d) (n : Near c) :
    ∃ k, total stepLoop c α = cls (home c ++ (α ++ back M.base (home d))) k := by
  induction h with
  | stop _ => exact ⟨(home_play n).append (play_back M.undo (home_play n)), (cls_eq (back_right (home_play n))).symm⟩
  | @move c x d α p a q ih =>
    have nx := n.step q.first a
    obtain ⟨k, e⟩ := ih nx
    have nd : Near d := by obtain ⟨β, hb⟩ := nx; exact ⟨_, hb.append q⟩
    refine ⟨(home_play n).append ((Play.move p a q).append (play_back M.undo (home_play nd))), ?_⟩
    show stepLoop c x * total stepLoop x α = _
    rw [e]
    unfold stepLoop
    rw [dif_pos ⟨n, q.first, a⟩, cls_mul]
    refine cls_eq ?_
    rw [List.append_assoc]
    refine Homotopic.left (home_play n) ?_
    refine .cons q.first a ?_
    show M.Deforms x (back M.base (home x) ++ (home x ++ (α ++ back M.base (home d)))) (α ++ back M.base (home d))
    rw [← List.append_assoc]
    exact (back_left M.undo (home_play nx)).right _

theorem stepLoop_far {c d : M.Pose} (h : ¬ Near c) : stepLoop c d = 1 := by
  unfold stepLoop; rw [dif_neg (fun k => h k.1)]

theorem stepLoop_good : Good M.Step M.Legal (stepLoop (M := M)) := by
  have same : ∀ {c d : M.Pose} {α β : List M.Pose}, Near c → M.Play c α d → M.Play c β d →
      M.Deforms c α β → total stepLoop c α = total stepLoop c β := by
    intro c d α β n h k e
    obtain ⟨p, hp⟩ := total_stepLoop h n
    obtain ⟨q, hq⟩ := total_stepLoop k n
    rw [hp, hq]
    exact cls_eq (Homotopic.left (home_play n) (e.right _))
  have far : ∀ {c d : M.Pose}, M.Legal c → M.Step c d → ¬ Near c → ¬ Near d :=
    fun p s n k => n (k.step p (M.undo s))
  constructor
  · intro c d pc pd s
    by_cases n : Near c
    · have := same n (.move pc s (.move pd (M.undo s) (.stop pc))) (.stop pc) (.back [] pd s)
      simpa only [total, Grp.mul_one] using this
    · rw [stepLoop_far n, stepLoop_far (far pc s n), Grp.one_mul]
  · intro c d e f pc pd pe pf cd de cf fe
    by_cases n : Near c
    · have := same n (.move pc cd (.move pd de (.stop pe))) (.move pc cf (.move pf fe (.stop pe)))
        (.square [] pd pe pf cd de cf fe)
      simpa only [total, Grp.mul_one] using this
    · rw [stepLoop_far n, stepLoop_far (far pc cd n), stepLoop_far n, stepLoop_far (far pc cf n)]

/-! ### When a label is the group of closed plays -/

/-- Every other good label comes from `l` by a map of groups, up to a value at every pose. -/
def Richest {G : Type} [Grp G] (M : Machine) (l : M.Pose → M.Pose → G) : Prop :=
  ∀ (H : Type) [Grp H] (L : M.Pose → M.Pose → H), Good M.Step M.Legal L →
    ∃ (f : G → H) (k : M.Pose → H), (∀ a b, f (a * b) = f a * f b) ∧
      ∀ {c d}, M.Legal c → M.Legal d → M.Step c d → L c d = (k c)⁻¹ * (f (l c d) * k d)

/-- If `l` is the richest good label, two closed plays with the same product deform into each
other. -/
theorem deforms_of_total {G : Type} [Grp G] {l : M.Pose → M.Pose → G} (r : Richest M l)
    {α β : List M.Pose} (h : M.Play M.base α M.base) (k : M.Play M.base β M.base)
    (e : total l M.base α = total l M.base β) : M.Deforms M.base α β := by
  obtain ⟨f, u, mul, eq⟩ := r M.Loops stepLoop stepLoop_good
  have f1 : f 1 = 1 := Grp.self_one (by rw [← mul, Grp.one_mul])
  have tot : ∀ {c d : M.Pose} {γ : List M.Pose}, M.Play c γ d →
      total stepLoop c γ = (u c)⁻¹ * (f (total l c γ) * u d) := by
    intro c d γ w
    induction w with
    | stop _ => show 1 = _ * (f 1 * _); rw [f1]; grp
    | move p a q ih =>
      show stepLoop _ _ * _ = _ * (f (l _ _ * _) * _)
      rw [ih, eq p q.first a, mul]; grp
  obtain ⟨p, hp⟩ := total_stepLoop h near_base
  obtain ⟨q, hq⟩ := total_stepLoop k near_base
  rw [tot h] at hp
  rw [tot k, ← e] at hq
  have d := eq_of_cls (hp.symm.trans hq)
  have hb := home_play (M := M) near_base
  have cut : ∀ {γ : List M.Pose}, M.Play M.base γ M.base →
      M.Deforms M.base (back M.base (home M.base) ++ ((home M.base ++ (γ ++ back M.base (home M.base))) ++ home M.base)) γ := by
    intro γ w
    have a1 : M.Deforms M.base ((back M.base (home M.base) ++ home M.base) ++
        (γ ++ (back M.base (home M.base) ++ home M.base))) ([] ++ (γ ++ [])) :=
      deforms_append ((play_back M.undo hb).append hb) (back_left M.undo hb)
        (Homotopic.left w (back_left M.undo hb))
    rw [List.append_nil] at a1
    simp only [List.append_assoc] at a1 ⊢
    exact a1
  exact (cut h).symm.trans ((Homotopic.left (play_back M.undo hb) (d.right _)).trans (cut k))

end Machine

end ThreeRooms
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

/-- Some play from `c` to `d` has the product `a`. -/
def Goes {G : Type} [Grp G] (M : Machine) (l : M.Pose → M.Pose → G) (c d : M.Pose) (a : G) : Prop :=
  ∃ α, M.Play c α d ∧ total l c α = a

theorem Goes.trans {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G} {c d e : M.Pose} {a b : G}
    (h : Goes M l c d a) (k : Goes M l d e b) : Goes M l c e (a * b) := by
  obtain ⟨α, p, rfl⟩ := h
  obtain ⟨β, q, rfl⟩ := k
  exact ⟨α ++ β, p.append q, total_append l p β⟩

theorem Goes.back {G : Type} [Grp G] {M : Machine} {l : M.Pose → M.Pose → G} (g : Good M.Step M.Legal l)
    {c d : M.Pose} {a : G} (h : Goes M l c d a) : Goes M l d c a⁻¹ := by
  obtain ⟨α, p, rfl⟩ := h
  refine ⟨ThreeRooms.back c α, play_back M.undo p, ?_⟩
  have e := total_deforms g (back_right p) p.first
  rw [total_append l p] at e
  exact Grp.eq_inv e

theorem handle_goes {G : Type} [Grp G] {v : Nat → G} (rel : ∀ j, j < m → prodTo v (S j) N = 1) {q : Nat}
    (hq : q < N) : Goes (plate N m S) (label v S) (plate N m S).base (plate N m S).base (v q) := by
  have g := label_good rel
  have one : ∀ {x y x' y'}, Hall N x y → Hall N x' y' → Beside x y x' y' →
      Goes (plate N m S) (label v S) (⟨x, y, .hub⟩ : Pose) (⟨x', y', .hub⟩ : Pose) (cut v x y x' y') := by
    intro x y x' y' p q b
    refine ⟨[(⟨x', y', .hub⟩ : Pose)], .move p (.inl ⟨rfl, b⟩) (.stop q), ?_⟩
    show cut v x y x' y' * 1 = _
    rw [Grp.mul_one]
  have along : ∀ x, x ≤ 4*N → Goes (plate N m S) (label v S) (plate N m S).base (⟨x, 2, .hub⟩ : Pose) 1 := by
    intro x
    induction x with
    | zero => intro _; exact ⟨[], .stop (plate N m S).start, rfl⟩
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
  have a := ((along (4*q+1) (by omega)).trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))).trans
    ((along (4*q+3) (by omega)).back g)
  simpa only [Grp.one_mul, Grp.mul_one, Grp.inv_one] using a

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
    have : Goes (plate N m S) (label v S) (plate N m S).base (plate N m S).base c :=
      gen _ ⟨[], .stop (plate N m S).start, rfl⟩ (fun _ _ h k => h.trans k) (fun _ h => h.back (label_good rel))
        (fun p hp => handle_goes rel hp) c
    obtain ⟨α, p, e⟩ := this
    exact ⟨Machine.cls α p, e⟩

end ThreeRooms
namespace ThreeRooms
open StepGraphs

/-! ## Presented groups -/

/-- A letter is a generator `(i, true)` or its inverse `(i, false)`. -/
abbrev Letter (n : Nat) := Fin n × Bool

section Words
variable {n : Nat} {H : Type} [Grp H]

/-- The value of a letter when generator `i` has the value `u i`. -/
def letter (u : Fin n → H) (a : Letter n) : H := if a.2 = true then u a.1 else (u a.1)⁻¹

/-- The value of a word. -/
def eval (u : Fin n → H) : List (Letter n) → H
  | [] => 1
  | a :: w => letter u a * eval u w

theorem eval_append (u : Fin n → H) (w z : List (Letter n)) : eval u (w ++ z) = eval u w * eval u z := by
  induction w with
  | nil => exact (Grp.one_mul _).symm
  | cons a w ih => show _ * eval u (w ++ z) = _ * _ * _; rw [ih, Grp.mul_assoc]

/-- Two words are the same in the presented group when one changes into the other by inserting and
deleting relators and letters next to their inverses. -/
inductive Same (R : List (List (Letter n))) : List (Letter n) → List (Letter n) → Prop
  | refl (w) : Same R w w
  | symm {w z} : Same R w z → Same R z w
  | trans {w z y} : Same R w z → Same R z y → Same R w y
  | cancel (w i s z) : Same R (w ++ (i, s) :: (i, !s) :: z) (w ++ z)
  | relator (w z) {r} : r ∈ R → Same R (w ++ (r ++ z)) (w ++ z)

variable {R : List (List (Letter n))}

theorem Same.left {w z : List (Letter n)} (y : List (Letter n)) (h : Same R w z) : Same R (y ++ w) (y ++ z) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z => simpa only [List.append_assoc] using Same.cancel (R := R) (y ++ w) i s z
  | relator w z h => simpa only [List.append_assoc] using Same.relator (y ++ w) z h

theorem Same.right {w z : List (Letter n)} (y : List (Letter n)) (h : Same R w z) : Same R (w ++ y) (z ++ y) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z => rw [List.append_assoc, List.append_assoc]; exact .cancel w i s (z ++ y)
  | relator w z h => rw [List.append_assoc, List.append_assoc, List.append_assoc]; exact .relator w (z ++ y) h

/-- The inverse word. -/
def invWord : List (Letter n) → List (Letter n)
  | [] => []
  | (i, s) :: w => invWord w ++ [(i, !s)]

theorem inv_right (w : List (Letter n)) : Same R (w ++ invWord w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have h := ((ih.right [(i, !s)]).left [(i, s)]).trans (.cancel [] i s [])
    simpa only [invWord, List.cons_append, List.nil_append, List.append_assoc] using h

theorem inv_left (w : List (Letter n)) : Same R (invWord w ++ w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have h := (Same.cancel (R := R) (invWord w) i (!s) w).trans ih
    simpa only [invWord, Bool.not_not, List.append_assoc, List.cons_append, List.nil_append] using h

instance sameSetoid (n : Nat) (R : List (List (Letter n))) : Setoid (List (Letter n)) :=
  ⟨Same R, .refl, .symm, .trans⟩

/-- The group with `n` generators and the relators in the list `R`. -/
def Presented (n : Nat) (R : List (List (Letter n))) : Type := Quotient (sameSetoid n R)

/-- The element that a word spells. -/
def spell (R : List (List (Letter n))) (w : List (Letter n)) : Presented n R := Quotient.mk (sameSetoid n R) w

theorem spell_eq {w z : List (Letter n)} : spell R w = spell R z ↔ Same R w z :=
  ⟨fun h => Quotient.exact (s := sameSetoid n R) h, fun h => Quotient.sound (s := sameSetoid n R) h⟩

@[elab_as_elim]
theorem spelled {C : Presented n R → Prop} (a : Presented n R) (h : ∀ w, C (spell R w)) : C a :=
  Quotient.ind (s := sameSetoid n R) h a

instance : Grp (Presented n R) where
  mul := Quotient.lift₂ (s₁ := sameSetoid n R) (s₂ := sameSetoid n R) (fun w z => spell R (w ++ z))
    (fun _ b c _ h k => spell_eq.2 ((h.right b).trans (k.left c)))
  one := spell R []
  inv := Quotient.lift (s := sameSetoid n R) (fun w => spell R (invWord w)) (fun w z h => by
    have h : Same R w z := h
    have s1 := (inv_right (R := R) z).left (invWord w)
    have s2 := (h.right (invWord z)).left (invWord w)
    have s3 := (inv_left (R := R) w).right (invWord z)
    rw [List.append_nil] at s1
    rw [List.append_assoc] at s3
    exact spell_eq.2 ((s1.symm.trans s2.symm).trans s3))
  mul_assoc' := by
    intro a b c
    induction a using spelled with | h w =>
    induction b using spelled with | h z =>
    induction c using spelled with | h y =>
    show spell R ((w ++ z) ++ y) = spell R (w ++ (z ++ y))
    rw [List.append_assoc]
  one_mul' := by
    intro a
    induction a using spelled with | h w => rfl
  mul_one' := by
    intro a
    induction a using spelled with | h w =>
    show spell R (w ++ []) = spell R w
    rw [List.append_nil]
  inv_mul' := by
    intro a
    induction a using spelled with | h w => exact spell_eq.2 (inv_left w)
  mul_inv' := by
    intro a
    induction a using spelled with | h w => exact spell_eq.2 (inv_right w)

/-- The generators as elements of the presented group. -/
def gen (R : List (List (Letter n))) (i : Fin n) : Presented n R := spell R [(i, true)]

theorem letter_gen (a : Letter n) : letter (gen R) a = spell R [a] := by
  obtain ⟨i, s⟩ := a
  cases s <;> rfl

theorem eval_gen (w : List (Letter n)) : eval (gen R) w = spell R w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show letter (gen R) a * eval (gen R) w = _
    rw [ih, letter_gen]; rfl

theorem relator_one {r : List (Letter n)} (h : r ∈ R) : spell R r = 1 := by
  have e : Same R r [] := by simpa only [List.append_nil, List.nil_append] using Same.relator (R := R) [] [] h
  exact spell_eq.2 e

theorem eval_same {u : Fin n → H} (h : ∀ r, r ∈ R → eval u r = 1) {w z : List (Letter n)} (s : Same R w z) :
    eval u w = eval u z := by
  induction s with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z =>
    rw [eval_append, eval_append]
    show _ * (letter u (i, s) * (letter u (i, !s) * _)) = _
    cases s
    · show _ * ((u i)⁻¹ * (u i * _)) = _; grp
    · show _ * (u i * ((u i)⁻¹ * _)) = _; grp
  | relator w z k => rw [eval_append, eval_append, eval_append, h _ k, Grp.one_mul]

/-- Values of the generators that satisfy the relators give a map of groups. -/
def extend (u : Fin n → H) (h : ∀ r, r ∈ R → eval u r = 1) : Presented n R → H :=
  Quotient.lift (s := sameSetoid n R) (eval u) (fun _ _ s => eval_same h s)

end Words

/-! ## Rooms and pages for a presentation

Generator `i` gets the rooms `2 i` and `2 i + 1`. Every letter of a relator gets a room of its
own. A page around two rooms makes their values inverse to each other. Such pages tie the two rooms
of a generator, and tie the room of each letter to one of them. One more page for each relator
goes around the rooms of its letters. -/

section Rooms
variable {n : Nat} {H : Type} [Grp H]

/-- The page around the rooms `a` and `b`. -/
def pair (a b : Nat) : Nat → Bool := fun p => decide (p = a ∨ p = b)

/-- The page around `l` rooms from room `k` on. -/
def block (k l : Nat) : Nat → Bool := fun p => decide (k ≤ p ∧ p < k + l)

/-- The pages that tie the two rooms of every generator. -/
def mates (n : Nat) : List (Nat → Bool) := (List.range n).map fun i => pair (2*i) (2*i+1)

/-- The pages that tie the rooms of the letters, which start at room `k`. -/
def links : Nat → List (Letter n) → List (Nat → Bool)
  | _, [] => []
  | k, a :: w => pair (2*a.1.val + (if a.2 = true then 1 else 0)) k :: links (k+1) w

/-- The pages of the relators. -/
def blocks : Nat → List (List (Letter n)) → List (Nat → Bool)
  | _, [] => []
  | k, r :: R => block k r.length :: blocks (k + r.length) R

/-- The number of rooms. -/
def rooms (n : Nat) (R : List (List (Letter n))) : Nat := 2*n + R.join.length

/-- All pages. -/
def pages (n : Nat) (R : List (List (Letter n))) : List (Nat → Bool) :=
  mates n ++ (links (2*n) R.join ++ blocks (2*n) R)

theorem prodTo_flat (w : Nat → H) {S : Nat → Bool} (k : Nat) : ∀ l, (∀ p, k ≤ p → p < k + l → ¬ S p = true) →
    prodTo w S (k + l) = prodTo w S k := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro h
    show prodTo w S ((k + l) + 1) = _
    rw [prodTo_skip w (h (k+l) (by omega) (by omega)), ih fun p a b => h p a (by omega)]

theorem prodTo_pair (w : Nat → H) {a b N : Nat} (h : a < b) (k : b < N) : prodTo w (pair a b) N = w a * w b := by
  have no : ∀ {p}, p ≠ a → p ≠ b → ¬ pair a b p = true := by
    intro p h1 h2 h; simp only [pair, decide_eq_true_eq] at h; omega
  have ya : pair a b a = true := decide_eq_true (.inl rfl)
  have yb : pair a b b = true := decide_eq_true (.inr rfl)
  have h0 : prodTo w (pair a b) a = 1 := by
    have := prodTo_flat w (S := pair a b) 0 a fun p _ q => no (by omega) (by omega)
    rwa [Nat.zero_add] at this
  obtain ⟨c, rfl⟩ : ∃ c, b = (a + 1) + c := ⟨b - (a+1), by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = ((a + 1) + c + 1) + d := ⟨N - ((a+1)+c+1), by omega⟩
  rw [prodTo_flat w _ d fun p _ _ => no (by omega) (by omega), prodTo_take w yb,
    prodTo_flat w _ c fun p _ _ => no (by omega) (by omega), prodTo_take w ya, h0, Grp.one_mul]

/-- The rooms from `k` on carry the values of the letters of the word. -/
def Reads (u : Fin n → H) (w : Nat → H) : Nat → List (Letter n) → Prop
  | _, [] => True
  | k, a :: z => w k = letter u a ∧ Reads u w (k+1) z

theorem reads_append {u : Fin n → H} {w : Nat → H} : ∀ (z y : List (Letter n)) (k : Nat),
    Reads u w k (z ++ y) ↔ Reads u w k z ∧ Reads u w (k + z.length) y
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | a :: z, y, k => by
    have e : k + (a :: z).length = (k + 1) + z.length := by simp only [List.length_cons]; omega
    rw [e]
    show (_ ∧ Reads u w (k+1) (z ++ y)) ↔ (_ ∧ _) ∧ _
    rw [reads_append z y (k+1), and_assoc]

theorem prodTo_reads {u : Fin n → H} {w : Nat → H} {S : Nat → Bool} : ∀ (r : List (Letter n)) (k : Nat),
    Reads u w k r → (∀ p, k ≤ p → p < k + r.length → S p = true) → prodTo w S (k + r.length) = prodTo w S k * eval u r
  | [], k, _, _ => (Grp.mul_one _).symm
  | a :: r, k, h, s => by
    have e : k + (a :: r).length = (k + 1) + r.length := by simp only [List.length_cons]; omega
    rw [e] at s ⊢
    rw [prodTo_reads r (k+1) h.2 (fun p a b => s p (by omega) b), prodTo_take w (s k (by omega) (by omega)), h.1,
      Grp.mul_assoc]
    rfl

theorem prodTo_block {u : Fin n → H} {w : Nat → H} {r : List (Letter n)} {k N : Nat} (h : Reads u w k r)
    (b : k + r.length ≤ N) : prodTo w (block k r.length) N = eval u r := by
  have no : ∀ {p}, ¬ (k ≤ p ∧ p < k + r.length) → ¬ block k r.length p = true := by
    intro p h1 h; simp only [block, decide_eq_true_eq] at h; exact h1 h
  have h0 : prodTo w (block k r.length) k = 1 := by
    have := prodTo_flat w (S := block k r.length) 0 k fun p _ q => no (by omega)
    rwa [Nat.zero_add] at this
  obtain ⟨d, rfl⟩ : ∃ d, N = (k + r.length) + d := ⟨N - (k + r.length), by omega⟩
  rw [prodTo_flat w _ d fun p _ _ => no (by omega), prodTo_reads r k h, h0, Grp.one_mul]
  intro p a b; simp only [block, decide_eq_true_eq]; exact ⟨a, b⟩

theorem mates_iff {w : Nat → H} {N : Nat} (b : 2*n ≤ N) : (∀ P, P ∈ mates n → prodTo w P N = 1) ↔
    ∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹ := by
  have key : ∀ i, i < n → (prodTo w (pair (2*i) (2*i+1)) N = 1 ↔ w (2*i+1) = (w (2*i))⁻¹) := by
    intro i hi
    rw [prodTo_pair w (by omega) (by omega)]
    exact ⟨Grp.eq_inv, fun h => by rw [h]; grp⟩
  constructor
  · intro h i hi
    exact (key i hi).1 (h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  · intro h P hP
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
    exact (key i (List.mem_range.1 hi)).2 (h i (List.mem_range.1 hi))

theorem links_iff {w : Nat → H} {N : Nat} (mate : ∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹) :
    ∀ (z : List (Letter n)) (k : Nat), 2*n ≤ k → k + z.length ≤ N →
      ((∀ P, P ∈ links k z → prodTo w P N = 1) ↔ Reads (fun i => w (2*i.val)) w k z)
  | [], _, _, _ => ⟨fun _ => trivial, fun _ P hP => absurd hP (List.not_mem_nil P)⟩
  | (i, s) :: z, k, a, b => by
    have b' : (k + 1) + z.length ≤ N := by simp only [List.length_cons] at b; omega
    have hi := i.isLt
    have head : prodTo w (pair (2*i.val + (if s = true then 1 else 0)) k) N = 1 ↔
        w k = letter (fun i : Fin n => w (2*i.val)) (i, s) := by
      cases s with
      | true =>
        show prodTo w (pair (2*i.val + 1) k) N = 1 ↔ w k = w (2*i.val)
        rw [prodTo_pair w (by omega) (by omega), mate i.val hi]
        constructor
        · intro h; rw [Grp.eq_inv h]; grp
        · intro h; rw [h]; grp
      | false =>
        show prodTo w (pair (2*i.val) k) N = 1 ↔ w k = (w (2*i.val))⁻¹
        rw [prodTo_pair w (by omega) (by omega)]
        exact ⟨Grp.eq_inv, fun h => by rw [h]; grp⟩
    have tail := links_iff mate z (k+1) (by omega) b'
    constructor
    · intro h
      exact ⟨head.1 (h _ (.head _)), tail.1 fun P hP => h P (.tail _ hP)⟩
    · rintro ⟨h1, h2⟩ P hP
      rcases List.mem_cons.1 hP with e | e
      · subst e; exact head.2 h1
      · exact tail.2 h2 P e

theorem blocks_iff {u : Fin n → H} {w : Nat → H} {N : Nat} : ∀ (R : List (List (Letter n))) (k : Nat),
    Reads u w k R.join → k + R.join.length ≤ N →
      ((∀ P, P ∈ blocks k R → prodTo w P N = 1) ↔ ∀ r, r ∈ R → eval u r = 1)
  | [], _, _, _ => ⟨fun _ r h => absurd h (List.not_mem_nil r), fun _ P h => absurd h (List.not_mem_nil P)⟩
  | r :: R, k, h, b => by
    have h : Reads u w k (r ++ R.join) := h
    have b : k + (r ++ R.join).length ≤ N := b
    rw [reads_append] at h
    rw [List.length_append] at b
    have head := prodTo_block (N := N) h.1 (by omega)
    have tail := blocks_iff (N := N) R (k + r.length) h.2 (by omega)
    constructor
    · intro t q hq
      rcases List.mem_cons.1 hq with e | e
      · subst e; rw [← head]; exact t _ (.head _)
      · exact tail.1 (fun P hP => t P (.tail _ hP)) q e
    · intro t P hP
      rcases List.mem_cons.1 hP with e | e
      · subst e; exact head.trans (t _ (.head _))
      · exact tail.2 (fun q hq => t q (.tail _ hq)) P e

/-- The relations of all pages say exactly three things: the rooms of a generator are inverse to
each other, every later room carries its letter, and the relators hold. -/
theorem pages_iff {R : List (List (Letter n))} {w : Nat → H} :
    (∀ P, P ∈ pages n R → prodTo w P (rooms n R) = 1) ↔
      (∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹) ∧ Reads (fun i : Fin n => w (2*i.val)) w (2*n) R.join ∧
        ∀ r, r ∈ R → eval (fun i : Fin n => w (2*i.val)) r = 1 := by
  have m := mates_iff (n := n) (w := w) (N := rooms n R) (by unfold rooms; omega)
  constructor
  · intro h
    have h1 := m.1 fun P hP => h P (List.mem_append.2 (.inl hP))
    have h2 := (links_iff h1 R.join (2*n) (Nat.le_refl _) (Nat.le_refl _)).1 fun P hP =>
      h P (List.mem_append.2 (.inr (List.mem_append.2 (.inl hP))))
    exact ⟨h1, h2, (blocks_iff R (2*n) h2 (Nat.le_refl _)).1 fun P hP =>
      h P (List.mem_append.2 (.inr (List.mem_append.2 (.inr hP))))⟩
  · rintro ⟨h1, h2, h3⟩ P hP
    rcases List.mem_append.1 hP with e | e
    · exact m.2 h1 P e
    · rcases List.mem_append.1 e with e | e
      · exact (links_iff h1 R.join (2*n) (Nat.le_refl _) (Nat.le_refl _)).2 h2 P e
      · exact (blocks_iff R (2*n) h2 (Nat.le_refl _)).2 h3 P e

/-- The value of every room in the presented group. -/
def roomValue (n : Nat) (R : List (List (Letter n))) (p : Nat) : Presented n R :=
  if h : p < 2*n then letter (gen R) (⟨p/2, by omega⟩, decide (p % 2 = 0))
  else match R.join.get? (p - 2*n) with
    | some a => letter (gen R) a
    | none => 1

theorem room_even {R : List (List (Letter n))} (i : Fin n) : roomValue n R (2*i.val) = gen R i := by
  have hi := i.isLt
  unfold roomValue
  have e : decide (2*i.val % 2 = 0) = true := decide_eq_true (by omega)
  rw [dif_pos (by omega), e]
  show gen R ⟨2*i.val/2, _⟩ = _
  congr 1; apply Fin.ext; show 2*i.val/2 = i.val; omega

theorem room_odd {R : List (List (Letter n))} (i : Fin n) : roomValue n R (2*i.val+1) = (gen R i)⁻¹ := by
  have hi := i.isLt
  unfold roomValue
  have e : decide ((2*i.val+1) % 2 = 0) = false := decide_eq_false (by omega)
  rw [dif_pos (by omega), e]
  show (gen R ⟨(2*i.val+1)/2, _⟩)⁻¹ = _
  congr 2; apply Fin.ext; show (2*i.val+1)/2 = i.val; omega

theorem get_middle {A : Type} (a : A) (z : List A) : ∀ y : List A, (y ++ a :: z).get? y.length = some a
  | [] => rfl
  | _ :: y => get_middle a z y

theorem room_reads (R : List (List (Letter n))) : Reads (gen R) (roomValue n R) (2*n) R.join := by
  have : ∀ (z y : List (Letter n)), y ++ z = R.join → Reads (gen R) (roomValue n R) (2*n + y.length) z := by
    intro z
    induction z with
    | nil => intro _ _; trivial
    | cons a z ih =>
      intro y h
      refine ⟨?_, ?_⟩
      · unfold roomValue
        rw [dif_neg (by omega), show 2*n + y.length - 2*n = y.length by omega, ← h, get_middle]
      · have := ih (y ++ [a]) (by rw [List.append_assoc]; exact h)
        rw [List.length_append] at this
        exact this
  exact this R.join [] rfl

theorem room_relations (R : List (List (Letter n))) :
    ∀ P, P ∈ pages n R → prodTo (roomValue n R) P (rooms n R) = 1 := by
  have e : (fun i : Fin n => roomValue n R (2*i.val)) = gen R := funext room_even
  refine pages_iff.2 ⟨fun i hi => ?_, ?_, fun r hr => ?_⟩
  · rw [room_odd ⟨i, hi⟩, room_even ⟨i, hi⟩]
  · rw [e]; exact room_reads R
  · rw [e, eval_gen]; exact relator_one hr

theorem reads_agree {u : Fin n → H} {R : List (List (Letter n))} {f : Presented n R → H}
    (hf : ∀ a, f (letter (gen R) a) = letter u a) {v : Nat → Presented n R} {w : Nat → H} :
    ∀ (z : List (Letter n)) (k : Nat), Reads (gen R) v k z → Reads u w k z →
      ∀ p, k ≤ p → p < k + z.length → f (v p) = w p
  | [], k, _, _, p, a, b => by simp only [List.length_nil] at b; omega
  | a :: z, k, h, h', p, c, d => by
    by_cases e : p = k
    · subst e; rw [h.1, h'.1, hf]
    · refine reads_agree hf z (k+1) h.2 h'.2 p (by omega) ?_
      simp only [List.length_cons] at d; omega

theorem room_free (R : List (List (Letter n))) (H : Type) [Grp H] (w : Nat → H)
    (h : ∀ P, P ∈ pages n R → prodTo w P (rooms n R) = 1) :
    ∃ f : Presented n R → H, (∀ a b, f (a * b) = f a * f b) ∧ ∀ p, p < rooms n R → f (roomValue n R p) = w p := by
  obtain ⟨h1, h2, h3⟩ := pages_iff.1 h
  have f1 : ∀ a : Letter n, extend (fun i : Fin n => w (2*i.val)) h3 (letter (gen R) a) =
      letter (fun i : Fin n => w (2*i.val)) a := by
    intro a
    rw [letter_gen]
    show letter _ a * 1 = _
    rw [Grp.mul_one]
  refine ⟨extend _ h3, ?_, ?_⟩
  · intro a b
    induction a using spelled with | h y =>
    induction b using spelled with | h z =>
    exact eval_append _ y z
  · intro p hp
    by_cases c : p < 2*n
    · by_cases d : p % 2 = 0
      · have e : p = 2*(p/2) := by omega
        have k := f1 (⟨p/2, by omega⟩, true)
        have l := room_even (R := R) ⟨p/2, by omega⟩
        rw [e]; rw [l]; exact k
      · have e : p = 2*(p/2)+1 := by omega
        have k := f1 (⟨p/2, by omega⟩, false)
        have l := room_odd (R := R) ⟨p/2, by omega⟩
        rw [e, l, h1 (p/2) (by omega)]; exact k
    · exact reads_agree f1 R.join (2*n) (room_reads R) h2 p (by omega) hp

end Rooms

/-! ## The general theorem -/

section Main
variable (n : Nat) (R : List (List (Letter n)))

/-- The pages as a function of their number. -/
def pageOf (j : Nat) : Nat → Bool := ((pages n R)[j]?).getD fun _ => false

/-- The machine of a presentation. One plate slides by whole steps over a board with `rooms n R`
rooms. One slider runs on a star with one arm for every page. -/
def machine : Machine := plate (rooms n R) (pages n R).length (pageOf n R)

/-- The label of every step, an element of the presented group. -/
def steps : Pose → Pose → Presented n R := label (roomValue n R) (pageOf n R)

theorem page_mem {j : Nat} (h : j < (pages n R).length) : pageOf n R j ∈ pages n R := by
  unfold pageOf
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem _ _ h

theorem mem_page {P : Nat → Bool} (h : P ∈ pages n R) : ∃ j, j < (pages n R).length ∧ pageOf n R j = P := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  refine ⟨j, hj, ?_⟩
  unfold pageOf
  rw [List.getElem?_eq_getElem hj]; exact e

theorem steps_relation (j : Nat) (h : j < (pages n R).length) :
    prodTo (roomValue n R) (pageOf n R j) (rooms n R) = 1 := room_relations R _ (page_mem n R h)

/-- (i) The label is trivial on every legal square and on every step that is undone at once. -/
theorem steps_good : Good (machine n R).Step (machine n R).Legal (steps n R) := label_good (steps_relation n R)

/-- The element of the presented group that a closed play spells. -/
def spells : (machine n R).Loops → Presented n R := Machine.value (steps_good n R)

/-- (i) Plays from the base that deform into each other spell the same element. -/
theorem spells_deforms {α β : List Pose} (h : (machine n R).Deforms (machine n R).base α β) :
    total (steps n R) (machine n R).base α = total (steps n R) (machine n R).base β :=
  total_deforms (steps_good n R) h (machine n R).start

/-- **The general theorem for plays.** The closed plays of the machine, up to the two changes, form
the presented group. The element that a play spells is the product of the labels of its steps. -/
theorem every_presentation :
    (∀ a b, spells n R (a * b) = spells n R a * spells n R b) ∧
    (∀ a b, spells n R a = spells n R b → a = b) ∧
    (∀ c, ∃ a, spells n R a = c) ∧
    (∀ α h, spells n R (Machine.cls α h) = total (steps n R) (machine n R).base α) := by
  have free : Free (rooms n R) (pages n R).length (pageOf n R) (roomValue n R) := by
    intro H _ w h
    refine room_free R H w fun P hP => ?_
    obtain ⟨j, hj, e⟩ := mem_page n R hP
    rw [← e]; exact h j hj
  have gens : ∀ C : Presented n R → Prop, C 1 → (∀ a b, C a → C b → C (a * b)) → (∀ a, C a → C a⁻¹) →
      (∀ p, p < rooms n R → C (roomValue n R p)) → ∀ a, C a := by
    intro C c1 cm ci cv a
    induction a using spelled with | h w =>
    rw [← eval_gen]
    induction w with
    | nil => exact c1
    | cons a w ih =>
      obtain ⟨i, s⟩ := a
      have hi := i.isLt
      have g : C (gen R i) := by
        rw [← room_even i]; exact cv _ (by unfold rooms; omega)
      refine cm _ _ ?_ ih
      cases s
      · exact ci _ g
      · exact g
  have k := closed_plays (steps_relation n R) free gens
  exact ⟨Machine.value_mul (steps_good n R), k.1, k.2, fun _ _ => rfl⟩

/-- (iii) Two closed plays deform into each other exactly when they spell the same element. -/
theorem deforms_iff {α β : List Pose} (h : (machine n R).Play (machine n R).base α (machine n R).base)
    (k : (machine n R).Play (machine n R).base β (machine n R).base) :
    (machine n R).Deforms (machine n R).base α β ↔
      total (steps n R) (machine n R).base α = total (steps n R) (machine n R).base β := by
  refine ⟨spells_deforms n R, fun e => ?_⟩
  exact Machine.eq_of_cls ((every_presentation n R).2.1 (Machine.cls α h) (Machine.cls β k) e)

/-- For every word there is a closed play that spells it. It can be changed into waiting exactly
when the word is trivial in the presented group. -/
theorem word_play (w : List (Letter n)) : ∃ α, (machine n R).Play (machine n R).base α (machine n R).base ∧
    total (steps n R) (machine n R).base α = spell R w ∧
    ((machine n R).Deforms (machine n R).base α [] ↔ Same R w []) := by
  obtain ⟨a, ha⟩ := (every_presentation n R).2.2.1 (spell R w)
  induction a using Machine.induct with | h α p =>
  have e : total (steps n R) (machine n R).base α = spell R w := ha
  refine ⟨α, p, e, ?_⟩
  rw [deforms_iff n R p (.stop (machine n R).start), e]
  exact spell_eq

end Main

end ThreeRooms
