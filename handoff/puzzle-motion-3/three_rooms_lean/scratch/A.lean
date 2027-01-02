-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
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
