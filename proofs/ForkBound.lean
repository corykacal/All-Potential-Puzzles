prelude
import Init

/-!
One additional budget axis when the roots below each stage form an interval.
The stages carrying vertices are the input. The original minimal stages
can be used as roots. A planar layout keeping these stages incomparable
satisfies this hypothesis. The arrows here are maps of sets.
-/

namespace ForkBound

universe u v

private theorem least (p : Nat → Prop) (ok : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  have aux : ∀ n, (∃ i, p i ∧ i ≤ n) → ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
    intro n
    induction n with
    | zero =>
      intro h
      obtain ⟨i, hi, b⟩ := h
      exact ⟨i, hi, fun j _ => Nat.le_trans b (Nat.zero_le j)⟩
    | succ n ih =>
      intro h
      by_cases smaller : ∃ i, p i ∧ i ≤ n
      · exact ih smaller
      obtain ⟨i, hi, b⟩ := h
      refine ⟨i, hi, ?_⟩
      intro j hj
      have : ¬ j ≤ n := fun le => smaller ⟨j, hj, le⟩
      exact Nat.le_trans b (Nat.lt_of_not_ge this)
  obtain ⟨i, hi⟩ := ok
  exact aux i ⟨i, hi, Nat.le_refl _⟩

private theorem greatest (p : Nat → Prop) (n : Nat) (ok : ∃ i, p i ∧ i ≤ n) :
    ∃ i, p i ∧ i ≤ n ∧ ∀ j, p j → j ≤ n → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, hi, b⟩ := ok
    exact ⟨i, hi, b, fun j _ hj => Nat.le_trans hj (Nat.zero_le i)⟩
  | succ n ih =>
    by_cases top : p (n+1)
    · exact ⟨_, top, Nat.le_refl _, fun _ _ hj => hj⟩
    have drop : ∀ j, p j → j ≤ n+1 → j ≤ n := by
      intro j hj le
      have ne : j ≠ n+1 := fun eq => top (eq ▸ hj)
      omega
    obtain ⟨j, hj, bj⟩ := ok
    obtain ⟨i, hi, b, best⟩ := ih ⟨j, hj, drop j hj bj⟩
    exact ⟨i, hi, Nat.le_succ_of_le b, fun k hk bk => best k hk (drop k hk bk)⟩

def PlaneLE (a b : S → Nat) (x y : S) : Prop := a x ≤ a y ∧ b x ≤ b y

structure Layout (S : Type u) where
  old : S → S → Prop
  refl : ∀ x, old x x
  trans : ∀ {x z y}, old x z → old z y → old x y
  q : S → S → Prop
  qtrans : ∀ {x z y}, q x z → q z y → q x y
  mono : ∀ {x y}, old x y → q x y
  intervals : ∀ {x z y}, old x y → q x z → q z y → old x z ∧ old z y
  root : S → Prop
  cover : ∀ x, ∃ r, root r ∧ old r x
  a : S → Nat
  unique : ∀ {r s}, root r → root s → a r ≤ a s → a s ≤ a r → r = s
  inside : ∀ {r s t z}, root r → root s → root t →
    q r z → q t z → a r ≤ a s → a s ≤ a t → q s z

structure Plane (S : Type u) where
  old : S → S → Prop
  refl : ∀ x, old x x
  trans : ∀ {x z y}, old x z → old z y → old x y
  a : S → Nat
  b : S → Nat
  mono : ∀ {x y}, old x y → PlaneLE a b x y
  intervals : ∀ {x z y}, old x y → PlaneLE a b x z → PlaneLE a b z y → old x z ∧ old z y
  root : S → Prop
  cover : ∀ x, ∃ r, root r ∧ old r x
  antichain : ∀ {r s}, root r → root s → PlaneLE a b r s → r = s

variable {S : Type u} {x y z r s : S}

namespace Layout

variable (D : Layout S)

def rankAt (x : S) (i : Nat) := ∃ r, D.root r ∧ D.old r x ∧ D.a r = i

theorem first_exists (x : S) : ∃ r, D.root r ∧ D.old r x ∧
    ∀ s, D.root s → D.old s x → D.a r ≤ D.a s := by
  obtain ⟨t, rt, tx⟩ := D.cover x
  obtain ⟨_, ⟨r, rr, rx, rfl⟩, best⟩ :=
    least (D.rankAt x) ⟨D.a t, t, rt, tx, rfl⟩
  exact ⟨r, rr, rx, fun s rs sx => best _ ⟨s, rs, sx, rfl⟩⟩

noncomputable def first (x : S) := Classical.choose (D.first_exists x)

theorem first_spec (x : S) : D.root (D.first x) ∧ D.old (D.first x) x ∧
    ∀ s, D.root s → D.old s x → D.a (D.first x) ≤ D.a s :=
  Classical.choose_spec (D.first_exists x)

/-- A reversed third coordinate. On finite stages subtract it from its maximum. -/
def step (x y : S) := D.q x y ∧ D.a (D.first y) ≤ D.a (D.first x)

/-- Add one rank, indexed by none, to any family of ranks describing q. -/
noncomputable def added {I : Type v} (ranks : I → S → Nat) (cap : Nat) : Option I → S → Nat
  | some i => ranks i
  | none => fun x => cap - D.a (D.first x)

theorem one_more {I : Type v} (ranks : I → S → Nat)
    (model : ∀ x y, D.q x y ↔ ∀ i, ranks i x ≤ ranks i y)
    (cap : Nat) (bounded : ∀ r, D.root r → D.a r ≤ cap) :
    D.step x y ↔ ∀ i, D.added ranks cap i x ≤ D.added ranks cap i y := by
  have hx := bounded _ (D.first_spec x).1
  have hy := bounded _ (D.first_spec y).1
  constructor
  · intro h i
    cases i with
    | some j => exact (model _ _).mp h.1 j
    | none =>
      have := h.2
      simp only [added]
      omega
  · intro h
    have rev := h none
    simp only [added] at rev
    exact ⟨(model _ _).mpr (fun i => h (some i)), by omega⟩

theorem preserve (h : D.old x y) : D.step x y :=
  ⟨D.mono h, (D.first_spec y).2.2 _ (D.first_spec x).1 (D.trans (D.first_spec x).2.1 h)⟩

theorem join (h : D.step x z) (k : D.step z y) : D.step x y :=
  ⟨D.qtrans h.1 k.1, Nat.le_trans k.2 h.2⟩

theorem between (h : D.step x z) (hr : D.root r) (hs : D.root s) (rz : D.old r z)
    (le : D.a r ≤ D.a s) (cap : D.a s ≤ D.a (D.first x)) : D.q s z :=
  D.inside hr hs (D.first_spec x).1 (D.mono rz)
    (D.qtrans (D.mono (D.first_spec x).2.1) h.1) le cap

theorem choice_exists (h : D.step x y) : ∃ r, D.root r ∧ D.old r y ∧
    D.a r ≤ D.a (D.first x) ∧
    ∀ s, D.root s → D.old s y → D.a s ≤ D.a (D.first x) → D.a s ≤ D.a r := by
  obtain ⟨ry, yy, _⟩ := D.first_spec y
  obtain ⟨_, ⟨r, rr, ry', rfl⟩, le, best⟩ :=
    greatest (D.rankAt y) (D.a (D.first x)) ⟨_, ⟨D.first y, ry, yy, rfl⟩, h.2⟩
  exact ⟨r, rr, ry', le, fun s rs sy => best _ ⟨s, rs, sy, rfl⟩⟩

noncomputable def pick (h : D.step x y) := Classical.choose (D.choice_exists h)

theorem pick_spec (h : D.step x y) : D.root (D.pick h) ∧ D.old (D.pick h) y ∧
    D.a (D.pick h) ≤ D.a (D.first x) ∧
    ∀ s, D.root s → D.old s y → D.a s ≤ D.a (D.first x) → D.a s ≤ D.a (D.pick h) :=
  Classical.choose_spec (D.choice_exists h)

theorem strictly_left (h : D.step x y) (new : ¬ D.old x y) :
    D.a (D.pick h) < D.a (D.first x) := by
  obtain ⟨rr, ry, le, _⟩ := D.pick_spec h
  obtain ⟨fr, fx, _⟩ := D.first_spec x
  exact Nat.lt_of_not_ge (fun rev =>
    new (D.intervals ry (D.between (D.preserve (D.refl x)) fr rr fx rev le) h.1).2)

/-- When the last step is new, both paths use the same origin in the final fiber. -/
theorem new_last (h : D.step x z) (k : D.step z y) (new : ¬ D.old z y) :
    D.pick (D.join h k) = D.pick k := by
  obtain ⟨rp, py, lp, maxp⟩ := D.pick_spec (D.join h k)
  obtain ⟨rq, qy, lq, maxq⟩ := D.pick_spec k
  apply D.unique rp rq _ (maxp _ rq qy (Nat.le_trans lq h.2))
  apply maxq _ rp py
  rcases Nat.le_total (D.a (D.pick (D.join h k))) (D.a (D.first z)) with done | rev
  · exact done
  have pz := D.between h (D.first_spec z).1 rp (D.first_spec z).2.1 rev lp
  exact False.elim (new (D.intervals py pz k.1).2)

/-- An old last step transports the chosen origin without changing it. -/
theorem old_last (h : D.step x z) (k : D.step z y) (old : D.old z y) :
    D.pick (D.join h k) = D.pick h := by
  obtain ⟨rp, py, lp, maxp⟩ := D.pick_spec (D.join h k)
  obtain ⟨rq, qz, lq, maxq⟩ := D.pick_spec h
  have le := maxp _ rq (D.trans qz old) lq
  have pz := D.between h rq rp qz le lp
  exact D.unique rp rq (maxq _ rp (D.intervals py pz k.1).1 lp) le

end Layout

namespace Plane

variable (D : Plane S)

theorem tilt (hr : D.root r) (hs : D.root s) (le : D.a r ≤ D.a s) : D.b s ≤ D.b r := by
  rcases Nat.le_total (D.b s) (D.b r) with done | rev
  · exact done
  rw [D.antichain hr hs ⟨le, rev⟩]
  exact Nat.le_refl _

theorem unique (hr : D.root r) (hs : D.root s) (le : D.a r ≤ D.a s)
    (rev : D.a s ≤ D.a r) : r = s :=
  D.antichain hr hs ⟨le, D.tilt hs hr rev⟩

theorem consecutive {t : S} (hr : D.root r) (hs : D.root s) (_ : D.root t)
    (rz : PlaneLE D.a D.b r z) (tz : PlaneLE D.a D.b t z)
    (lo : D.a r ≤ D.a s) (hi : D.a s ≤ D.a t) : PlaneLE D.a D.b s z :=
  ⟨Nat.le_trans hi tz.1, Nat.le_trans (D.tilt hr hs lo) rz.2⟩

def layout : Layout S where
  old := D.old
  refl := D.refl
  trans := D.trans
  q := PlaneLE D.a D.b
  qtrans := fun h k => ⟨Nat.le_trans h.1 k.1, Nat.le_trans h.2 k.2⟩
  mono := D.mono
  intervals := D.intervals
  root := D.root
  cover := D.cover
  a := D.a
  unique := D.unique
  inside := D.consecutive

theorem three_axes (cap : Nat) (bounded : ∀ r, D.root r → D.a r ≤ cap) :
    D.layout.step x y ↔ D.a x ≤ D.a y ∧ D.b x ≤ D.b y ∧
      cap - D.a (D.layout.first x) ≤ cap - D.a (D.layout.first y) := by
  have hx := bounded _ (D.layout.first_spec x).1
  have hy := bounded _ (D.layout.first_spec y).1
  change (D.a x ≤ D.a y ∧ D.b x ≤ D.b y) ∧ D.a (D.layout.first y) ≤ D.a (D.layout.first x) ↔ _
  omega

end Plane

/-- Each root supplies one arbitrary vertex. The old maps need not agree
    on chosen vertices from different roots. -/
structure Diagram (D : Layout S) where
  V : S → Type v
  origin : ∀ r, D.root r → V r
  send : ∀ {x y}, D.old x y → V x → V y
  ident : ∀ x (w : V x), send (D.refl x) w = w
  comp : ∀ {x z y} (h : D.old x z) (k : D.old z y) (w : V x),
    send k (send h w) = send (D.trans h k) w

namespace Diagram

variable {D : Layout S} (F : Diagram D)

noncomputable def constant (h : D.step x y) : F.V y :=
  F.send (D.pick_spec h).2.1 (F.origin _ (D.pick_spec h).1)

noncomputable def extend (h : D.step x y) (w : F.V x) : F.V y := by
  letI := Classical.propDecidable (D.old x y)
  exact if prior : D.old x y then F.send prior w else F.constant h

theorem agrees (h : D.old x y) (w : F.V x) :
    F.extend (D.preserve h) w = F.send h w := by
  simp [extend, h]

theorem extra (h : D.step x y) (new : ¬ D.old x y) (w : F.V x) :
    F.extend h w = F.constant h := by
  simp [extend, new]

theorem identity (x : S) (w : F.V x) :
    F.extend (D.preserve (D.refl x)) w = w :=
  (F.agrees (D.refl x) w).trans (F.ident x w)

theorem same (eq : r = s) (hr : D.root r) (hs : D.root s) (ry : D.old r y) (sy : D.old s y) :
    F.send ry (F.origin r hr) = F.send sy (F.origin s hs) := by
  subst s
  rfl

theorem commutes (h : D.step x z) (k : D.step z y) (w : F.V x) :
    F.extend k (F.extend h w) = F.extend (D.join h k) w := by
  by_cases prior : D.old x y
  · obtain ⟨a, b⟩ := D.intervals prior h.1 k.1
    exact (congrArg (F.extend k) (F.agrees a w)).trans
      ((F.agrees b _).trans ((F.comp a b w).trans (F.agrees prior w).symm))
  rw [F.extra (D.join h k) prior]
  by_cases last : D.old z y
  · have first : ¬ D.old x z := fun a => prior (D.trans a last)
    rw [F.extra h first]
    refine (F.agrees last _).trans ?_
    unfold constant
    rw [F.comp]
    exact F.same (D.old_last h k last).symm _ _ _ _
  rw [F.extra k last]
  exact F.same (D.new_last h k last).symm _ _ _ _

end Diagram

/-- A finite list represents its support. Closure under subsets of supports
    allows repetitions and the empty face. -/
structure Complex {D : Layout S} (F : Diagram D) where
  face : ∀ x, List (F.V x) → Prop
  vertex : ∀ x v, face x [v]
  down : ∀ {x} {vs ws : List (F.V x)}, face x vs → (∀ v, v ∈ ws → v ∈ vs) → face x ws
  maps : ∀ {x y} (h : D.old x y) {vs}, face x vs → face y (vs.map (F.send h))

namespace Complex

variable {D : Layout S} {F : Diagram D} (C : Complex F)

theorem simplicial (h : D.step x y) {vs} (valid : C.face x vs) :
    C.face y (vs.map (F.extend h)) := by
  by_cases prior : D.old x y
  · have eq : F.extend h = F.send prior := funext (F.agrees prior)
    rw [eq]
    exact C.maps prior valid
  apply C.down (C.vertex y (F.constant h))
  intro v hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  rw [F.extra h prior]
  exact List.Mem.head _

end Complex

end ForkBound
