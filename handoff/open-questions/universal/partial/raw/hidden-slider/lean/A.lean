-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StepGraphs

namespace HiddenSlider
open StepGraphs

/-! ## Part 1. What it means that one machine plays another -/

section Play
variable {X Y Z : Type}

open Classical in
/-- The places that a watcher sees, one entry for each visible step. The first argument is the
    visible place at the start. Steps that change nothing visible leave no entry. -/
noncomputable def watch (read : X → Y) : Y → List X → List Y
  | _, [] => []
  | y, c :: α => if read c = y then watch read y α else read c :: watch read (read c) α

/-- The machine with poses `X` plays the machine with poses `Y` exactly. `LX` and `LY` are the legal
    poses and `read` forgets the hidden bars. -/
structure Plays (sX : X → X → Prop) (LX : X → Prop) (sY : Y → Y → Prop) (LY : Y → Prop)
    (read : X → Y) : Prop where
  /-- nothing illegal is ever seen -/
  sound : ∀ {c}, LX c → LY (read c)
  /-- every legal place can be shown -/
  every : ∀ {y}, LY y → ∃ c, LX c ∧ read c = y
  /-- one step of the machine is hidden or is one visible step -/
  step : ∀ {c d}, LX c → LX d → sX c d → read c = read d ∨ sY (read c) (read d)
  /-- every visible step is possible from every setting after hidden moves -/
  lift : ∀ {c y}, LX c → LY y → sY (read c) y → ∃ c' d,
    Path sX (fun x => LX x ∧ read x = read c) c c' ∧ sX c' d ∧ LX d ∧ read d = y
  /-- two settings over one place are joined by hidden moves -/
  settings : ∀ {c d}, LX c → LX d → read c = read d →
    Path sX (fun x => LX x ∧ read x = read c) c d
  /-- hidden moves cannot be exchanged for visible ones: a visible step determines its setting -/
  rigid : ∀ {c c' d}, sX c d → sX c' d → read c = read c' → read c ≠ read d → c = c'
  /-- In every part `S` of the board two plays with the same ends deform into each other exactly
      when the visible plays do. -/
  loops : ∀ (S : Y → Prop) {c d α β}, Play sX (fun x => LX x ∧ S (read x)) c α d →
    Play sX (fun x => LX x ∧ S (read x)) c β d →
    (Homotopic sX (fun x => LX x ∧ S (read x)) c α β ↔
      Homotopic sY (fun y => LY y ∧ S y) (read c) (watch read (read c) α) (watch read (read c) β))

end Play

/-! ## Part 2. One more bar with a range of positions -/

/-- Neighbouring positions of a bar. -/
def Next (v w : Nat) : Prop := w = v + 1 ∨ v = w + 1

/-- A set in which the poses are numbered without gaps, and steps join consecutive numbers, is a
    tree. -/
theorem line_tree {X : Type} {adj : X → X → Prop} (sym : ∀ {a b}, adj a b → adj b a)
    (put : Nat → X) (rank : X → Nat) (S : X → Prop) (lo hi : Nat) (le : lo ≤ hi)
    (mem : ∀ k, lo ≤ k → k ≤ hi → S (put k)) (is : ∀ {c}, S c → c = put (rank c) ∧ lo ≤ rank c ∧
      rank c ≤ hi) (rk : ∀ k, rank (put k) = k)
    (go : ∀ {c d}, S c → S d → (adj c d ↔ Next (rank c) (rank d))) : Tree adj S := by
  refine Tree.of_rank sym rank (put lo) (mem lo (Nat.le_refl _) le) ?_ ?_ ?_
  · intro c hc ne
    obtain ⟨e, l, h⟩ := is hc
    have : rank c ≠ lo := fun k => ne (by rw [e, k])
    have m := mem (rank c - 1) (by omega) (by omega)
    refine ⟨_, m, (go hc m).mpr ?_, ?_⟩
    · rw [rk]; unfold Next; omega
    · rw [rk]; omega
  · intro c d e hc hd he cd ce l l'
    have a := (go hc hd).mp cd
    have b := (go hc he).mp ce
    rw [(is hd).1, (is he).1]
    unfold Next at a b
    congr 1
    omega
  · intro c d hc hd cd
    have a := (go hc hd).mp cd
    unfold Next at a
    omega

/-- A pose is a visible pose together with the position of one more bar, the dial. -/
structure Dial (X Y : Type) where
  read : X → Y
  dial : X → Nat
  put : Y → Nat → X
  read_put : ∀ y w, read (put y w) = y
  dial_put : ∀ y w, dial (put y w) = w
  put_read : ∀ c, put (read c) (dial c) = c

namespace Dial
variable {X Y : Type} (D : Dial X Y)

theorem ext {c d : X} (a : D.read c = D.read d) (b : D.dial c = D.dial d) : c = d := by
  rw [← D.put_read c, ← D.put_read d, a, b]

/-- One step moves the visible machine or moves the dial by one. -/
def step (sY : Y → Y → Prop) (c d : X) : Prop :=
  (sY (D.read c) (D.read d) ∧ D.dial c = D.dial d) ∨ (D.read c = D.read d ∧ Next (D.dial c) (D.dial d))

/-- Over the place `y` the dial may take the positions from `lo y` to `hi y`. -/
def legal (M : Y → Prop) (lo hi : Y → Nat) (c : X) : Prop :=
  M (D.read c) ∧ lo (D.read c) ≤ D.dial c ∧ D.dial c ≤ hi (D.read c)

/-- The places with at least one position of the dial. -/
def shown (M : Y → Prop) (lo hi : Y → Nat) (y : Y) : Prop := M y ∧ lo y ≤ hi y

end Dial

section One
variable {X Y : Type} {D : Dial X Y} {sY : Y → Y → Prop} {M : Y → Prop} {lo hi : Y → Nat}

/-- What is needed: visible steps are symmetric and change the place, and the ranges over the
    corners of a legal step or square meet pairwise. On a line they then have a common position. -/
structure Fits (sY : Y → Y → Prop) (M : Y → Prop) (lo hi : Y → Nat) : Prop where
  sym : ∀ {y z}, sY y z → sY z y
  irr : ∀ y, ¬ sY y y
  edge : ∀ {y z}, Dial.shown M lo hi y → Dial.shown M lo hi z → sY y z → lo y ≤ hi z
  square : ∀ {c d e f}, Dial.shown M lo hi c → Dial.shown M lo hi d → Dial.shown M lo hi e →
    Dial.shown M lo hi f → sY c d → sY d e → sY c f → sY f e → lo c ≤ hi e

theorem Fits.part (F : Fits sY M lo hi) (S : Y → Prop) : Fits sY (fun y => M y ∧ S y) lo hi :=
  ⟨F.sym, F.irr, fun a b => F.edge ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩,
    fun a b c d => F.square ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩ ⟨c.1.1, c.2⟩ ⟨d.1.1, d.2⟩⟩

theorem step_symm (F : Fits sY M lo hi) {c d : X} (h : D.step sY c d) : D.step sY d c := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨F.sym a, b.symm⟩
  · exact Or.inr ⟨a.symm, by unfold Next at b ⊢; omega⟩

theorem put_legal {y w} (h : M y) (a : lo y ≤ w) (b : w ≤ hi y) : D.legal M lo hi (D.put y w) := by
  unfold Dial.legal
  rw [D.read_put, D.dial_put]
  exact ⟨h, a, b⟩

theorem legal_shown {c : X} (h : D.legal M lo hi c) : Dial.shown M lo hi (D.read c) :=
  ⟨h.1, Nat.le_trans h.2.1 h.2.2⟩

/-- The settings over one place form a tree, here a line. -/
theorem fibre_tree (F : Fits sY M lo hi) {y : Y} (h : Dial.shown M lo hi y) :
    Tree (D.step sY) (fun c => D.legal M lo hi c ∧ D.read c = y) := by
  refine line_tree (step_symm F) (D.put y) D.dial _ (lo y) (hi y) h.2 ?_ ?_ (D.dial_put y) ?_
  · intro k a b
    exact ⟨put_legal h.1 a b, D.read_put y k⟩
  · rintro c ⟨⟨_, a, b⟩, rfl⟩
    exact ⟨(D.put_read c).symm, a, b⟩
  · rintro c d ⟨_, a⟩ ⟨_, b⟩
    constructor
    · rintro (⟨k, _⟩ | ⟨_, k⟩)
      · rw [a, b] at k; exact absurd k (F.irr y)
      · exact k
    · intro k; exact Or.inr ⟨a.trans b.symm, k⟩

/-! ### What the watcher sees -/

theorem watch_same {y : Y} {c : X} (α) (h : D.read c = y) :
    watch D.read y (c :: α) = watch D.read y α := by simp only [watch, if_pos h]

theorem watch_new {y : Y} {c : X} (α) (h : D.read c ≠ y) :
    watch D.read y (c :: α) = D.read c :: watch D.read (D.read c) α := by
  simp only [watch, if_neg h]

theorem watch_append {P : X → Prop} {c d α} (β) (h : Play (D.step sY) P c α d) :
    watch D.read (D.read c) (α ++ β) =
      watch D.read (D.read c) α ++ watch D.read (D.read d) β := by
  induction h with
  | stop _ => rfl
  | @move c x e α _ _ _ ih =>
    by_cases k : D.read x = D.read c
    · rw [List.cons_append, watch_same _ k, watch_same _ k, ← k]; exact ih
    · rw [List.cons_append, watch_new _ k, watch_new _ k, ih]; rfl

/-- Hidden moves leave no trace. -/
theorem watch_hidden {P : X → Prop} {y c d α} (h : Play (D.step sY) (fun x => P x ∧ D.read x = y) c α d) :
    watch D.read y α = [] := by
  induction h with
  | stop _ => rfl
  | @move c x e α _ _ k ih => rw [watch_same _ k.first.2, ih]

/-- A play that shows nothing stays over one place. -/
theorem hidden_play {P : X → Prop} {c d α} (h : Play (D.step sY) P c α d) :
    watch D.read (D.read c) α = [] →
      Play (D.step sY) (fun x => P x ∧ D.read x = D.read c) c α d ∧ D.read d = D.read c := by
  induction h with
  | stop h => intro _; exact ⟨.stop ⟨h, rfl⟩, rfl⟩
  | @move c x e α p a q ih =>
    intro t
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k] at t
      obtain ⟨r, e⟩ := ih t
      rw [k] at r e
      exact ⟨.move ⟨p, rfl⟩ a r, e⟩
    · rw [watch_new _ k] at t; exact absurd t (List.cons_ne_nil _ _)

theorem steps_read {c d : X} (h : D.step sY c d) (ne : D.read d ≠ D.read c) :
    sY (D.read c) (D.read d) ∧ D.dial c = D.dial d := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · exact absurd h.symm ne

/-- The visible places of a play form a play. -/
theorem project {c d α} (h : Play (D.step sY) (D.legal M lo hi) c α d) :
    Play sY (Dial.shown M lo hi) (D.read c) (watch D.read (D.read c) α) (D.read d) := by
  induction h with
  | stop h => exact .stop (legal_shown h)
  | @move c x e α p a q ih =>
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k]; exact ih
    · rw [watch_new _ k]; exact .move (legal_shown p) (steps_read a k).1 ih

/-- Cut a play at its first visible step. -/
theorem cut {P : X → Prop} {c d α} (h : Play (D.step sY) P c α d) : ∀ {y μ},
    watch D.read (D.read c) α = y :: μ → ∃ β x γ, α = β ++ D.put y (D.dial x) :: γ ∧
      Play (D.step sY) (fun z => P z ∧ D.read z = D.read c) c β x ∧ sY (D.read c) y ∧
      Play (D.step sY) P (D.put y (D.dial x)) γ d ∧ watch D.read y γ = μ := by
  induction h with
  | stop _ => intro y μ t; exact absurd t (List.cons_ne_nil _ _).symm
  | @move c x e α p a q ih =>
    intro y μ t
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k] at t
      obtain ⟨β, z, γ, rfl, h1, h2, h3, h4⟩ := ih t
      rw [k] at h1 h2
      exact ⟨x :: β, z, γ, rfl, .move ⟨p, rfl⟩ a h1, h2, h3, h4⟩
    · rw [watch_new _ k] at t
      injection t with e1 e2
      obtain ⟨s, e⟩ := steps_read a k
      have : D.put y (D.dial c) = x := by rw [← e1, e, D.put_read]
      refine ⟨[], c, α, by rw [this]; rfl, .stop ⟨p, rfl⟩, e1 ▸ s, by rw [this]; exact q, ?_⟩
      rw [← e1]; exact e2

end One
end HiddenSlider
