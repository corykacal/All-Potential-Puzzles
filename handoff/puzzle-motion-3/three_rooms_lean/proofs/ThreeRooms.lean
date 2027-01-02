-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Work in progress. Proved so far: closed plays up to deformation form a group, and the machine with one
plate and one slider has a label that is trivial on every legal square.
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
