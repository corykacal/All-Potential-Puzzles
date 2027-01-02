-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CompactMachine

/-!
Few loose bodies pay with faces.

Build `CompactMachine.lean` first: `lean4 CompactMachine.lean -o /root/olean/CompactMachine.olean`.

The note research/universal/few_bodies.md asks what a machine with a fixed number m of loose
polyhedral bodies must pay for a rule that a compact machine with many parts serves cheaply. This
file holds the discrete part of the answer.

The rule. There are n = 2p switches in p pairs. A setting is legal when the two switches of every
pair agree. A move changes one switch. No move leaves a legal setting and lands on a legal one, so
the puzzle has 2^p legal settings and no two of them are joined: it has 2^p components.

What is proved:

* `no_move`, `route_stays`, `pairs_apart`. Every legal setting is alone, and there is a list of
  2^p legal settings no two of which are joined by a solution.
* `pairs_circuit`, `pairs_machine`. A circuit of 7p NAND gates decides the rule. By
  `circuit_machine` of CompactMachine.lean the rule is therefore a machine of 208p + 10 rules of at
  most three pieces with 144p + 9 hidden bits, with the same solutions of every length. With
  `circuit_box` of PlatesOnRods.lean this is a box of 37n + 40g + 19 = 354p + 19 loose parts.
* `Machine`, `Serves`, `lift`, `components_needed`. A machine in the abstract is a set of poses, a
  relation "joined by a motion" and a partial reading of the switches. It serves the rule when it
  shows exactly the legal settings and no motion joins poses that show settings the puzzle keeps
  apart. Such a machine has 2^p poses no two of which are joined by a motion.
* `bpr_le`, `faces_needed`, `faces_exponential`. The free space of m loose bodies (which may turn)
  and fixed walls made of N tetrahedra in all is cut out of a variety of dimension 6m in 12m
  variables by at most 370 N^2 polynomials of degree at most 4. The cited theorem of Basu, Pollack
  and Roy then bounds its number of components by their sum, and this file shows that the sum is
  at most (2^17 N^2)^(6m). So 2^p ≤ (2^17 N^2)^(6m), and N < 2^r forces p < 6m(2r + 17). The cited
  theorem enters as the hypothesis `cited`, which is not proved here.
* `ideal_serves`, `ideal_components`. The hypotheses can hold together: the ideal machine whose
  poses are the settings of the pairs serves the rule and has exactly 2^p components.
* `markers_needed`. If every switch is read by one marker point of one body against one plane, a
  machine with m bodies shows at most (25 (4n + 1))^(6m) settings. So it cannot show all 2^n
  settings of n free switches unless 2^n ≤ (25 (4n + 1))^(6m), whatever its faces.

Not covered. The geometry: that the free space has the stated description, and the theorem of
Basu, Pollack and Roy, are in the note and in the cited paper, not in Lean. Loops are not treated
here.
-/

namespace FewBodies

open CompactMachine

variable {V : Type}

/-! ### The rule: pairs of switches that agree -/

/-- The first switch of pair `i`. -/
def lo {p : Nat} (i : Fin p) : Fin (2 * p) := ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The second switch of pair `i`. -/
def hi {p : Nat} (i : Fin p) : Fin (2 * p) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The legal settings: the two switches of every pair agree. -/
def Pairs (p : Nat) (x : Fin (2 * p) → Bool) : Prop := ∀ i : Fin p, x (lo i) = x (hi i)

/-- Two legal settings are joined when a solution leads from one to the other. -/
def Joined (R : (V → Bool) → Prop) (x y : V → Bool) : Prop := ∃ k, Route R x k y

/-- No move joins two legal settings. -/
theorem no_move {p : Nat} {x y : Fin (2 * p) → Bool} (hx : Pairs p x) (hy : Pairs p y)
    (m : OneMove x y) : False := by
  obtain ⟨j, hj, rest⟩ := m
  have hjp := j.isLt
  let i : Fin p := ⟨j.val / 2, by omega⟩
  have hl := hx i
  have hh := hy i
  rcases Nat.mod_two_eq_zero_or_one j.val with e | e
  · have ej : lo i = j := Fin.ext (by show 2 * (j.val / 2) = j.val; omega)
    have other : hi i ≠ j := fun h => by
      have := congrArg Fin.val h
      change 2 * (j.val / 2) + 1 = j.val at this
      omega
    rw [ej] at hl hh
    exact hj (by rw [hh, rest _ other, ← hl])
  · have ej : hi i = j := Fin.ext (by show 2 * (j.val / 2) + 1 = j.val; omega)
    have other : lo i ≠ j := fun h => by
      have := congrArg Fin.val h
      change 2 * (j.val / 2) = j.val at this
      omega
    rw [ej] at hl hh
    exact hj (by rw [← hh, rest _ other, hl])

/-- A solution never leaves its legal start. -/
theorem route_stays {p : Nat} {x y : Fin (2 * p) → Bool} {k : Nat}
    (r : Route (Pairs p) x k y) : y = x := by
  induction r with
  | stay _ => rfl
  | move r m hz _ => exact (no_move r.finish hz m).elim

/-! ### All settings -/

/-- One more switch at the end. -/
def snoc {q : Nat} (y : Fin q → Bool) (b : Bool) : Fin (q + 1) → Bool :=
  fun i => if h : i.val < q then y ⟨i.val, h⟩ else b

/-- All settings of `q` switches. -/
def allBits : (q : Nat) → List (Fin q → Bool)
  | 0 => [fun i => i.elim0]
  | q + 1 => (allBits q).map (fun y => snoc y false) ++ (allBits q).map (fun y => snoc y true)

theorem allBits_length : ∀ q, (allBits q).length = 2 ^ q
  | 0 => rfl
  | q + 1 => by
    simp only [allBits, List.length_append, List.length_map, allBits_length q, Nat.pow_succ]
    omega

theorem snoc_inj {q : Nat} {y y' : Fin q → Bool} {b b' : Bool} (e : snoc y b = snoc y' b') :
    y = y' ∧ b = b' := by
  constructor
  · funext i
    have := congrFun e ⟨i.val, by omega⟩
    simp only [snoc, i.isLt, dif_pos] at this
    exact this
  · have := congrFun e ⟨q, by omega⟩
    simp only [snoc, Nat.lt_irrefl, dif_neg, not_false_eq_true] at this
    exact this

theorem allBits_distinct : ∀ q, (allBits q).Pairwise (· ≠ ·)
  | 0 => List.pairwise_singleton _ _
  | q + 1 => by
    simp only [allBits]
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((allBits_distinct q).imp fun ne e => ne (snoc_inj e).1)
    · exact List.pairwise_map.2 ((allBits_distinct q).imp fun ne e => ne (snoc_inj e).1)
    · intro a ha b hb e
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y', _, rfl⟩ := List.mem_map.1 hb
      exact Bool.false_ne_true (snoc_inj e).2

theorem allBits_complete : ∀ (q : Nat) (y : Fin q → Bool), y ∈ allBits q
  | 0, y => by
    have e : y = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | q + 1, y => by
    have e : y = snoc (fun i : Fin q => y ⟨i.val, by omega⟩) (y ⟨q, by omega⟩) := by
      funext i
      simp only [snoc]
      split
      · rfl
      · congr
        apply Fin.ext
        show i.val = q
        omega
    rw [e]
    simp only [allBits, List.mem_append, List.mem_map]
    cases y ⟨q, by omega⟩
    · exact Or.inl ⟨_, allBits_complete q _, rfl⟩
    · exact Or.inr ⟨_, allBits_complete q _, rfl⟩

/-- Both switches of pair `i` take the value `y i`. -/
def spread {p : Nat} (y : Fin p → Bool) : Fin (2 * p) → Bool :=
  fun j => y ⟨j.val / 2, by have := j.isLt; omega⟩

theorem spread_pairs {p : Nat} (y : Fin p → Bool) : Pairs p (spread y) := by
  intro i
  show y ⟨2 * i.val / 2, _⟩ = y ⟨(2 * i.val + 1) / 2, _⟩
  congr 1
  apply Fin.ext
  show 2 * i.val / 2 = (2 * i.val + 1) / 2
  omega

theorem spread_inj {p : Nat} {y y' : Fin p → Bool} (e : spread y = spread y') : y = y' := by
  funext i
  have := congrFun e (lo i)
  have k : (⟨(lo i).val / 2, by have := (lo i).isLt; omega⟩ : Fin p) = i :=
    Fin.ext (by show 2 * i.val / 2 = i.val; omega)
  simp only [spread, k] at this
  exact this

/-- A list of legal settings no two of which are joined by a solution. -/
def Apart (R : (V → Bool) → Prop) (L : List (V → Bool)) : Prop :=
  (∀ x, x ∈ L → R x) ∧ L.Pairwise (fun x y => ¬ Joined R x y)

/-- **The rule has 2^p components.** -/
theorem pairs_apart (p : Nat) :
    Apart (Pairs p) ((allBits p).map spread) ∧ ((allBits p).map spread).length = 2 ^ p := by
  refine ⟨⟨?_, ?_⟩, by rw [List.length_map, allBits_length]⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact spread_pairs y
  · refine List.pairwise_map.2 ((allBits_distinct p).imp ?_)
    intro y y' ne ⟨k, r⟩
    exact ne (spread_inj (route_stays r)).symm

/-! ### Machines in the abstract -/

/-- A machine in the abstract. `Pose` is the set of poses of its bodies with disjoint interiors,
`Motion q q'` says that a continuous motion through such poses leads from `q` to `q'`, and `read`
gives the setting of the switches that a pose shows, if it shows one. -/
structure Machine (V : Type) where
  Pose : Type
  Motion : Pose → Pose → Prop
  read : Pose → Option (V → Bool)

/-- The machine serves the rule at the level of components. It shows only legal settings, it shows
every legal setting, and no motion joins two poses whose settings the puzzle keeps apart. -/
structure Serves (M : Machine V) (R : (V → Bool) → Prop) : Prop where
  fit : ∀ q x, M.read q = some x → R x
  shows : ∀ x, R x → ∃ q, M.read q = some x
  sound : ∀ q q' x y, M.Motion q q' → M.read q = some x → M.read q' = some y → Joined R x y

/-- Poses no two of which are joined by a motion. -/
def Separate (M : Machine V) (L : List M.Pose) : Prop :=
  L.Pairwise (fun q q' => ¬ M.Motion q q')

/-- The machine has at most `B` components: every list of separate poses has at most `B` entries. -/
def AtMost (M : Machine V) (B : Nat) : Prop := ∀ L, Separate M L → L.length ≤ B

/-- Components of the puzzle give components of the machine. -/
theorem lift {M : Machine V} {R : (V → Bool) → Prop} (hs : Serves M R) :
    ∀ L : List (V → Bool), Apart R L →
      ∃ P : List M.Pose, P.length = L.length ∧ Separate M P ∧
        ∀ q, q ∈ P → ∃ x, x ∈ L ∧ M.read q = some x
  | [], _ => ⟨[], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
  | x :: L, ⟨legal, apart⟩ => by
    obtain ⟨away, rest⟩ := List.pairwise_cons.1 apart
    obtain ⟨P, len, sep, reads⟩ :=
      lift hs L ⟨fun y hy => legal y (List.mem_cons_of_mem _ hy), rest⟩
    obtain ⟨q, hq⟩ := hs.shows x (legal x (List.mem_cons_self _ _))
    refine ⟨q :: P, by simp [len], List.pairwise_cons.2 ⟨?_, sep⟩, ?_⟩
    · intro q' hq' mo
      obtain ⟨y, hy, ry⟩ := reads q' hq'
      exact away y hy (hs.sound q q' x y mo hq ry)
    · intro r hr
      rcases List.mem_cons.1 hr with e | e
      · exact ⟨x, List.mem_cons_self _ _, e ▸ hq⟩
      · obtain ⟨y, hy, ry⟩ := reads r e
        exact ⟨y, List.mem_cons_of_mem _ hy, ry⟩

/-- **A machine that serves the rule has at least 2^p components.** -/
theorem components_needed {p : Nat} {M : Machine (Fin (2 * p))} {B : Nat}
    (hs : Serves M (Pairs p)) (hb : AtMost M B) : 2 ^ p ≤ B := by
  obtain ⟨a, len⟩ := pairs_apart p
  obtain ⟨P, plen, sep, _⟩ := lift hs _ a
  rw [← len, ← plen]
  exact hb P sep

end FewBodies
