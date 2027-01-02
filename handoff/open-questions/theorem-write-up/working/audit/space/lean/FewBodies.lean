-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CompactMachine

/-!
Few loose bodies pay with faces.

Build `CompactMachine.lean` first. The note is research/universal/few_bodies.md.

The rule. There are n = 2p switches in p pairs. A setting is legal when the two switches of every
pair agree. A move changes one switch. No move leads from a legal setting to a legal one, so each of
the 2^p legal settings is a component of its own.

What is proved:

* `pairs_apart`. There are 2^p legal settings no two of which are joined by a solution.
* `pairs_circuit` and `pairs_machine`. Seven NAND gates for each pair decide the rule. By
  `circuit_machine` of CompactMachine.lean it is therefore a machine of 208 p + 10 rules on at most
  three pieces each with 144 p + 9 hidden bits, with the same solutions of every length. For
  n = 2p switches and g = 7p gates, `circuit_box` of PlatesOnRods.lean counts
  37 n + 40 g + 19 = 354 p + 19 sliding parts.
* `components_le`. A machine is a set of poses with a relation "joined by a motion" and a reading,
  which may be missing in some poses. It serves a rule when it shows exactly the legal settings and
  no motion joins poses that show settings the puzzle keeps apart. It then has at least as many
  components as the rule.
* `faces_needed` and `faces_exponential`. Suppose m loose bodies with walls have F triangular faces
  in all, and different solids may not touch. Then a rule with K components needs
  K ≤ (2^8 F^2)^(6m). For the rule of pairs, F < 2^r forces p < 6m (2r + 8).
* `faces_sliding`. If the bodies never turn, 6m becomes 3m.
* `tetrahedra_needed`. If touching is allowed and the solids are made of N tetrahedra, then
  2^p ≤ (2^17 N^2)^(6m).
* `loops_le`. The closed form of the published bound for loops that the note uses.
* `readings_needed` and `markers_needed`. Readings by s simple tests show at most
  (25 (4s + 1))^(6m) settings.
* `hypotheses_hold`. The hypotheses can hold together, for every p.

What is assumed. One published fact is not proved here. It enters as the hypothesis called
`cited`: at most `bpr s k' k d` components belong to the sign conditions of s polynomials of degree
at most d on a real variety of dimension k' in k variables. This is Theorem 1.1 (with i = 0) of
S. Basu, R. Pollack and M.-F. Roy, On the Betti numbers of sign conditions, Proc. Amer. Math. Soc.
133 (2005) 965-974. That the free space of a machine is described by the counted polynomials is a
written proof in the note. Solids, motions and loops themselves do not occur in this file.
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

/-! ### A circuit of seven gates for each pair -/

/-- The value of switch `j`, and "off" beyond the last switch. -/
def bit {n : Nat} (x : Fin n → Bool) (j : Nat) : Bool := if h : j < n then x ⟨j, h⟩ else false

theorem bit_eq {n : Nat} (x : Fin n → Bool) (j : Nat) (h : j < n) : bit x j = x ⟨j, h⟩ := dif_pos h

/-- The pairs `0`, ..., `i` all agree. -/
def good {n : Nat} (x : Fin n → Bool) : Nat → Bool
  | 0 => bit x 0 == bit x 1
  | i + 1 => good x i && (bit x (2 * (i + 1)) == bit x (2 * (i + 1) + 1))

/-- The wires of gate `k = 7 i + o`. With `a` and `b` for the two switches of pair `i`, the gates
compute: not a, not b, not (a and b), a or b, a = b, not (all pairs so far agree), all pairs so far
agree. -/
def pairWire (q : Nat) (k : Fin (7 * (q + 1))) (second : Bool) :
    Fin (2 * (q + 1)) ⊕ Fin k.val :=
  have hk := k.isLt
  if h0 : k.val % 7 = 0 then .inl ⟨2 * (k.val / 7), by omega⟩
  else if h1 : k.val % 7 = 1 then .inl ⟨2 * (k.val / 7) + 1, by omega⟩
  else if h2 : k.val % 7 = 2 then
    (if second then .inl ⟨2 * (k.val / 7) + 1, by omega⟩ else .inl ⟨2 * (k.val / 7), by omega⟩)
  else if h3 : k.val % 7 = 3 then
    (if second then .inr ⟨k.val - 2, by omega⟩ else .inr ⟨k.val - 3, by omega⟩)
  else if h4 : k.val % 7 = 4 then
    (if second then .inr ⟨k.val - 1, by omega⟩ else .inr ⟨k.val - 2, by omega⟩)
  else if h5 : k.val % 7 = 5 then
    (if second then .inr ⟨k.val - 1, by omega⟩
      else if k.val < 7 then .inr ⟨k.val - 1, by omega⟩ else .inr ⟨k.val - 6, by omega⟩)
  else .inr ⟨k.val - 1, by omega⟩

/-- The circuit for `q + 1` pairs. Its last gate says whether all pairs agree. -/
def pairCircuit (q : Nat) : Circuit (2 * (q + 1)) (7 * (q + 1)) where
  left k := pairWire q k false
  right k := pairWire q k true
  out := .inr ⟨7 * (q + 1) - 1, by omega⟩

/-- What gate `7 i + o` computes. -/
def spec {n : Nat} (x : Fin n → Bool) (i : Nat) : Nat → Bool
  | 0 => !(bit x (2 * i))
  | 1 => !(bit x (2 * i + 1))
  | 2 => !(bit x (2 * i) && bit x (2 * i + 1))
  | 3 => bit x (2 * i) || bit x (2 * i + 1)
  | 4 => bit x (2 * i) == bit x (2 * i + 1)
  | 5 => !(good x i)
  | _ => good x i

theorem gate_spec (q : Nat) (x : Fin (2 * (q + 1)) → Bool) :
    ∀ (N : Nat) (k : Fin (7 * (q + 1))), k.val < N →
      (pairCircuit q).gate x k = spec x (k.val / 7) (k.val % 7)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, k, h => by
    have ih : ∀ (j i o : Nat) (hj : j < 7 * (q + 1)), j < k.val → j / 7 = i → j % 7 = o →
        (pairCircuit q).gate x ⟨j, hj⟩ = spec x i o := by
      intro j i o hj l e1 e2
      have := gate_spec q x N ⟨j, hj⟩ (by show j < N; omega)
      rw [this, ← e1, ← e2]
    have b0 := bit_eq x (2 * (k.val / 7)) (by omega)
    have b1 := bit_eq x (2 * (k.val / 7) + 1) (by omega)
    rw [Circuit.gate_eq]
    show (!(join x _ (wire k (pairWire q k false)) && join x _ (wire k (pairWire q k true)))) = _
    have cases7 : k.val % 7 = 0 ∨ k.val % 7 = 1 ∨ k.val % 7 = 2 ∨ k.val % 7 = 3 ∨ k.val % 7 = 4 ∨
        k.val % 7 = 5 ∨ k.val % 7 = 6 := by omega
    rcases cases7 with e | e | e | e | e | e | e
    · simp [pairWire, e, wire, join, spec, b0]
    · simp [pairWire, e, wire, join, spec, b1]
    · simp [pairWire, e, wire, join, spec, b0, b1]
    · have l := ih (k.val - 3) (k.val / 7) 0 (by omega) (by omega) (by omega) (by omega)
      have r := ih (k.val - 2) (k.val / 7) 1 (by omega) (by omega) (by omega) (by omega)
      simp [pairWire, e, wire, join, l, r, spec]
    · have l := ih (k.val - 2) (k.val / 7) 2 (by omega) (by omega) (by omega) (by omega)
      have r := ih (k.val - 1) (k.val / 7) 3 (by omega) (by omega) (by omega) (by omega)
      cases u : bit x (2 * (k.val / 7)) <;> cases v : bit x (2 * (k.val / 7) + 1) <;>
        simp [pairWire, e, wire, join, l, r, spec, u, v]
    · have r := ih (k.val - 1) (k.val / 7) 4 (by omega) (by omega) (by omega) (by omega)
      by_cases c : k.val < 7
      · have z : k.val / 7 = 0 := by omega
        simp [pairWire, e, wire, join, c, r, spec, z, good]
      · have l := ih (k.val - 6) (k.val / 7 - 1) 6 (by omega) (by omega) (by omega) (by omega)
        obtain ⟨i, hi⟩ : ∃ i, k.val / 7 = i + 1 := ⟨k.val / 7 - 1, by omega⟩
        rw [hi] at r l
        simp [pairWire, e, wire, join, c, l, r, spec, hi, good]
    · have l := ih (k.val - 1) (k.val / 7) 5 (by omega) (by omega) (by omega) (by omega)
      simp [pairWire, e, wire, join, l, spec]

theorem good_iff {n : Nat} (x : Fin n → Bool) :
    ∀ i, good x i = true ↔ ∀ j, j ≤ i → bit x (2 * j) = bit x (2 * j + 1)
  | 0 => by
    constructor
    · intro h j hj
      have : j = 0 := by omega
      subst this
      exact (beq_iff_eq _ _).1 h
    · intro h
      exact (beq_iff_eq _ _).2 (h 0 (Nat.le_refl 0))
  | i + 1 => by
    have ih := good_iff x i
    constructor
    · intro h j hj
      have ⟨a, b⟩ := (Bool.and_eq_true_iff _ _).1 h
      rcases Nat.lt_or_ge j (i + 1) with c | c
      · exact ih.1 a j (by omega)
      · have : j = i + 1 := by omega
        subst this
        exact (beq_iff_eq _ _).1 b
    · intro h
      exact (Bool.and_eq_true_iff _ _).2 ⟨ih.2 fun j hj => h j (by omega),
        (beq_iff_eq _ _).2 (h (i + 1) (Nat.le_refl _))⟩

/-- **The circuit decides the rule.** -/
theorem pairs_circuit (q : Nat) (x : Fin (2 * (q + 1)) → Bool) :
    (pairCircuit q).Accepts x ↔ Pairs (q + 1) x := by
  have g := gate_spec q x _ ⟨7 * (q + 1) - 1, by omega⟩ (Nat.lt_succ_self _)
  have d : (7 * (q + 1) - 1) / 7 = q := by omega
  have r : (7 * (q + 1) - 1) % 7 = 6 := by omega
  simp only [d, r] at g
  show (pairCircuit q).gate x ⟨7 * (q + 1) - 1, _⟩ = true ↔ _
  rw [g]
  show good x q = true ↔ _
  rw [good_iff]
  constructor
  · intro h i
    have hi := i.isLt
    have := h i.val (by omega)
    rw [bit_eq x _ (by omega), bit_eq x _ (by omega)] at this
    exact this
  · intro h j hj
    rw [bit_eq x _ (by omega), bit_eq x _ (by omega)]
    exact h ⟨j, by omega⟩

/-- **The small machine of the rule.** The rule of `q + 1` pairs is a machine of short rules, with
the same solutions of every length. Its size grows in proportion to the number of pairs. -/
theorem pairs_machine (q : Nat) :
    SamePuzzle (Pairs (q + 1)) (Written (compact (pairCircuit q).wiring)) ∧
    (∀ c, c ∈ compact (pairCircuit q).wiring → c.length ≤ 3) ∧
    (compact (pairCircuit q).wiring).length = 208 * (q + 1) + 10 ∧
    size (Inner (pairCircuit q).wiring) = 144 * (q + 1) + 9 := by
  obtain ⟨a, b, c, d⟩ := circuit_machine (pairCircuit q)
  have e : (pairCircuit q).Accepts = Pairs (q + 1) :=
    funext fun x => propext (pairs_circuit q x)
  rw [e] at a
  exact ⟨a, b, by omega, by omega⟩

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

/-- **A machine has at least as many components as the rule it serves.** -/
theorem components_le {M : Machine V} {R : (V → Bool) → Prop} {L : List (V → Bool)} {B : Nat}
    (hs : Serves M R) (a : Apart R L) (hb : AtMost M B) : L.length ≤ B := by
  obtain ⟨P, plen, sep, _⟩ := lift hs _ a
  rw [← plen]
  exact hb P sep

/-- **A machine that serves the rule has at least 2^p components.** -/
theorem components_needed {p : Nat} {M : Machine (Fin (2 * p))} {B : Nat}
    (hs : Serves M (Pairs p)) (hb : AtMost M B) : 2 ^ p ≤ B := by
  obtain ⟨a, len⟩ := pairs_apart p
  rw [← len]
  exact components_le hs a hb

/-! ### The cited bound and its arithmetic -/

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | s + 1, j + 1 => choose s j + choose s (j + 1)

theorem choose_le_pow : ∀ s j, choose s j ≤ s ^ j
  | _, 0 => by simp [choose]
  | 0, j + 1 => by simp [choose]
  | s + 1, j + 1 => by
    have a := choose_le_pow s j
    have b := choose_le_pow s (j + 1)
    have c : s ^ j ≤ (s + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ s) j
    have d : s ^ j * s ≤ (s + 1) ^ j * s := Nat.mul_le_mul_right s c
    show choose s j + choose s (j + 1) ≤ (s + 1) ^ (j + 1)
    rw [Nat.pow_succ] at b
    rw [Nat.pow_succ, Nat.mul_succ]
    omega

/-- `sumTo f K` is `f 0 + f 1 + ... + f K`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | K + 1 => sumTo f K + f (K + 1)

theorem sumTo_mono {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) : ∀ K, sumTo f K ≤ sumTo g K
  | 0 => h 0
  | K + 1 => Nat.add_le_add (sumTo_mono h K) (h (K + 1))

theorem geom_le (a : Nat) : ∀ K, sumTo (fun j => a ^ j) K ≤ (a + 1) ^ K
  | 0 => by simp [sumTo]
  | K + 1 => by
    have ih := geom_le a K
    have c : a ^ K ≤ (a + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ a) K
    have d : a ^ K * a ≤ (a + 1) ^ K * a := Nat.mul_le_mul_right a c
    show sumTo _ K + a ^ (K + 1) ≤ (a + 1) ^ (K + 1)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_succ]
    omega

/-- The number of Basu, Pollack and Roy. Let `s` polynomials in `k` variables and the equations of
a real variety of dimension `k'` all have degree at most `d`. Then the connected components of all
their sign conditions on the variety number at most
`(Σ_{j ≤ k'} C(s, j) 4^j) d (2d - 1)^(k - 1)`: Theorem 1.1 with i = 0 of S. Basu, R. Pollack and
M.-F. Roy, On the Betti numbers of sign conditions, Proc. Amer. Math. Soc. 133 (2005) 965-974. -/
def bpr (s k' k d : Nat) : Nat :=
  sumTo (fun j => choose s j * 4 ^ j) k' * (d * (2 * d - 1) ^ (k - 1))

theorem sum_le (s K : Nat) : sumTo (fun j => choose s j * 4 ^ j) K ≤ (4 * s + 1) ^ K := by
  refine Nat.le_trans (sumTo_mono (g := fun j => (4 * s) ^ j) ?_ K) (geom_le (4 * s) K)
  intro j
  show choose s j * 4 ^ j ≤ (4 * s) ^ j
  rw [Nat.mul_pow, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (choose_le_pow s j)

/-- **The bound in closed form for m bodies that may turn.** Degree 4 and 12m variables on a
variety of dimension 6m. -/
theorem bpr_le (s m : Nat) (hm : 1 ≤ m) :
    bpr s (6 * m) (12 * m) 4 ≤ ((4 * s + 1) * 49) ^ (6 * m) := by
  have t : 4 * 7 ^ (12 * m - 1) ≤ 49 ^ (6 * m) := by
    have : (49 : Nat) ^ (6 * m) = 7 ^ (12 * m - 1) * 7 := by
      rw [show (49 : Nat) = 7 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_succ]
      congr 1
      omega
    rw [this]
    show 4 * 7 ^ (12 * m - 1) ≤ 7 ^ (12 * m - 1) * 7
    rw [Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold bpr
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (sum_le s (6 * m)) t

/-- **The bound in closed form for marker readings.** Degree 3 and 12m variables on a variety of
dimension 6m. -/
theorem bpr_le_three (s m : Nat) (hm : 1 ≤ m) :
    bpr s (6 * m) (12 * m) 3 ≤ ((4 * s + 1) * 25) ^ (6 * m) := by
  have t : 3 * 5 ^ (12 * m - 1) ≤ 25 ^ (6 * m) := by
    have : (25 : Nat) ^ (6 * m) = 5 ^ (12 * m - 1) * 5 := by
      rw [show (25 : Nat) = 5 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_succ]
      congr 1
      omega
    rw [this]
    show 3 * 5 ^ (12 * m - 1) ≤ 5 ^ (12 * m - 1) * 5
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold bpr
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (sum_le s (6 * m)) t

/-- The sign tests for one pair of tetrahedra in different bodies: four face normals of each, with
sixteen comparisons of corners, and six times six pairs of edges, with sixteen comparisons of
corners and one test that their cross product is not zero. -/
def perPair : Nat := (4 + 4) * 16 + 6 * 6 * (16 + 1)

theorem perPair_eq : perPair = 740 := rfl

/-- The number of tetrahedra in all. The fixed walls count as one body. -/
def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

/-- The number of pairs of tetrahedra that lie in different bodies. -/
def cross : List Nat → Nat
  | [] => 0
  | a :: l => a * total l + cross l

theorem square_add (a b : Nat) : (a + b) ^ 2 = a * a + 2 * (a * b) + b ^ 2 := by
  have e : b * a = a * b := Nat.mul_comm b a
  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, e]
  omega

theorem cross_le : ∀ l, 2 * cross l ≤ total l ^ 2
  | [] => by simp [cross, total]
  | a :: l => by
    have ih := cross_le l
    show 2 * (a * total l + cross l) ≤ (a + total l) ^ 2
    have e : (a + total l) ^ 2 = a * a + 2 * (a * total l) + total l ^ 2 := square_add a (total l)
    omega

/-- At most 370 N^2 polynomials. -/
theorem count_le (l : List Nat) : perPair * cross l ≤ 370 * total l ^ 2 := by
  have := cross_le l
  rw [perPair_eq]
  omega

theorem pow_lt_pow_left' {a b : Nat} (h : a < b) : ∀ {n : Nat}, 0 < n → a ^ n < b ^ n
  | 0, z => absurd z (Nat.lt_irrefl 0)
  | 1, _ => by simpa using h
  | n + 2, _ => by
    have ih : a ^ (n + 1) < b ^ (n + 1) := pow_lt_pow_left' h (Nat.succ_pos n)
    rw [Nat.pow_succ a (n + 1), Nat.pow_succ b (n + 1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_of_lt h) (by omega)

/-- Fewer than `2^r` units, each squared and with a factor `2^e`, leave room for fewer than
`2^(q (2r + e))` components. -/
theorem room {p q e r N : Nat} (hq : 0 < q) (h : 2 ^ p ≤ (2 ^ e * N ^ 2) ^ q) (hr : N < 2 ^ r) :
    p < q * (2 * r + e) := by
  have a : N ^ 2 < 2 ^ (2 * r) := by
    rw [Nat.mul_comm 2 r, Nat.pow_mul]
    exact pow_lt_pow_left' hr (by decide)
  have b : 2 ^ e * N ^ 2 < 2 ^ (2 * r + e) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (2 * r))]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl _) a (Nat.two_pow_pos e)
  have c := pow_lt_pow_left' b hq
  rw [← Nat.pow_mul] at c
  have d := Nat.lt_of_le_of_lt h c
  rw [Nat.pow_lt_pow_iff_right (by decide)] at d
  rw [Nat.mul_comm q]
  exact d

/-- **Touching allowed, size in tetrahedra.** Let a machine with `m` loose bodies serve the rule of
`p` pairs, and let `bodies` list the numbers of tetrahedra of the walls and of the bodies, `N` in
all. The hypothesis `cited` is the theorem of Basu, Pollack and Roy applied to its free space, as
the note explains: `perPair * cross bodies` polynomials of degree at most 4 in 12m variables on a
variety of dimension 6m. Then 2^p ≤ (2^17 N^2)^(6m). -/
theorem tetrahedra_needed {p m : Nat} {M : Machine (Fin (2 * p))} (hs : Serves M (Pairs p))
    (bodies : List Nat) (hm : 1 ≤ m) (hN : 1 ≤ total bodies)
    (cited : AtMost M (bpr (perPair * cross bodies) (6 * m) (12 * m) 4)) :
    2 ^ p ≤ (2 ^ 17 * total bodies ^ 2) ^ (6 * m) := by
  have h1 := components_needed hs cited
  have h2 := bpr_le (perPair * cross bodies) m hm
  have h3 : (4 * (perPair * cross bodies) + 1) * 49 ≤ 2 ^ 17 * total bodies ^ 2 := by
    have a := count_le bodies
    have b : 1 ≤ total bodies ^ 2 := Nat.pos_pow_of_pos 2 hN
    have c : (2 : Nat) ^ 17 = 131072 := rfl
    rw [c]
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_left h3 _))

/-! ### Clearance, and size in faces -/

/-- The numbers of corners, edges and triangles on the surfaces of all pieces of one solid. Every
edge lies on at least two triangles and every corner on at least three. -/
structure Solid where
  corners : Nat
  edges : Nat
  faces : Nat
  edge_count : 2 * edges ≤ 3 * faces
  corner_count : corners ≤ faces

def allCorners : List Solid → Nat
  | [] => 0
  | a :: l => a.corners + allCorners l

def allEdges : List Solid → Nat
  | [] => 0
  | a :: l => a.edges + allEdges l

/-- The number of faces of a machine, walls included. -/
def allFaces : List Solid → Nat
  | [] => 0
  | a :: l => a.faces + allFaces l

/-- The number of contact polynomials: a corner of one solid against a triangle of another, and an
edge of one against an edge of another. -/
def contacts : List Solid → Nat
  | [] => 0
  | a :: l => (a.corners * allFaces l + a.faces * allCorners l + a.edges * allEdges l) + contacts l

theorem edges_le : ∀ l, 2 * allEdges l ≤ 3 * allFaces l
  | [] => by simp [allEdges, allFaces]
  | a :: l => by
    have h := edges_le l
    have k := a.edge_count
    simp only [allEdges, allFaces]
    omega

theorem corners_le : ∀ l, allCorners l ≤ allFaces l
  | [] => by simp [allCorners, allFaces]
  | a :: l => by
    have h := corners_le l
    have k := a.corner_count
    simp only [allCorners, allFaces]
    omega

/-- At most 17/8 F^2 contact polynomials. -/
theorem contacts_le : ∀ l, 8 * contacts l ≤ 17 * allFaces l ^ 2
  | [] => by simp [contacts]
  | a :: l => by
    have ih := contacts_le l
    have x : a.corners * allFaces l ≤ a.faces * allFaces l := Nat.mul_le_mul_right _ a.corner_count
    have y : a.faces * allCorners l ≤ a.faces * allFaces l := Nat.mul_le_mul_left _ (corners_le l)
    have z : (2 * a.edges) * (2 * allEdges l) ≤ (3 * a.faces) * (3 * allFaces l) :=
      Nat.mul_le_mul a.edge_count (edges_le l)
    have z1 : (2 * a.edges) * (2 * allEdges l) = 4 * (a.edges * allEdges l) := by
      rw [Nat.mul_mul_mul_comm]
    have z2 : (3 * a.faces) * (3 * allFaces l) = 9 * (a.faces * allFaces l) := by
      rw [Nat.mul_mul_mul_comm]
    rw [z1, z2] at z
    have e := square_add a.faces (allFaces l)
    show 8 * ((a.corners * allFaces l + a.faces * allCorners l + a.edges * allEdges l)
      + contacts l) ≤ 17 * (a.faces + allFaces l) ^ 2
    omega

/-- **Faces needed.** Let a machine with `m` loose bodies that may not touch serve a rule, and let
`L` be legal settings no two of which are joined. `solids` holds the walls and the bodies, `F`
faces in all. The hypothesis `cited` is the theorem of Basu, Pollack and Roy for the contact
polynomials, of degree at most 3 in 12m variables on a variety of dimension 6m. Then `L` has at most
(2^8 F^2)^(6m) entries. -/
theorem faces_needed {V : Type} {m : Nat} {M : Machine V} {R : (V → Bool) → Prop}
    {L : List (V → Bool)} (hs : Serves M R) (apart : Apart R L)
    (solids : List Solid) (hm : 1 ≤ m) (hF : 1 ≤ allFaces solids)
    (cited : AtMost M (bpr (contacts solids) (6 * m) (12 * m) 3)) :
    L.length ≤ (2 ^ 8 * allFaces solids ^ 2) ^ (6 * m) := by
  have h1 := components_le hs apart cited
  have h2 := bpr_le_three (contacts solids) m hm
  have h3 : (4 * contacts solids + 1) * 25 ≤ 2 ^ 8 * allFaces solids ^ 2 := by
    have a := contacts_le solids
    have b : 1 ≤ allFaces solids ^ 2 := Nat.pos_pow_of_pos 2 hF
    have c : (2 : Nat) ^ 8 = 256 := rfl
    rw [c]
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_left h3 _))

/-- **Exponentially many faces for the rule of pairs.** Fewer than 2^r faces force
p < 6m(2r + 8). So m bodies need at least about 2^(p/(12m) - 4) faces. -/
theorem faces_exponential {p m r : Nat} {M : Machine (Fin (2 * p))} (hs : Serves M (Pairs p))
    (solids : List Solid) (hm : 1 ≤ m) (hF : 1 ≤ allFaces solids)
    (cited : AtMost M (bpr (contacts solids) (6 * m) (12 * m) 3))
    (hr : allFaces solids < 2 ^ r) : p < 6 * m * (2 * r + 8) := by
  obtain ⟨a, len⟩ := pairs_apart p
  have h := faces_needed hs a solids hm hF cited
  rw [len] at h
  exact room (by omega) h hr

/-- **Bodies that only slide.** Then there are 3m variables, no equations, and degree 1. -/
theorem faces_sliding {p m r : Nat} {M : Machine (Fin (2 * p))} (hs : Serves M (Pairs p))
    (solids : List Solid) (hm : 1 ≤ m) (hF : 1 ≤ allFaces solids)
    (cited : AtMost M (bpr (contacts solids) (3 * m) (3 * m) 1))
    (hr : allFaces solids < 2 ^ r) : p < 3 * m * (2 * r + 8) := by
  have h1 := components_needed hs cited
  have h2 : bpr (contacts solids) (3 * m) (3 * m) 1 ≤ (4 * contacts solids + 1) ^ (3 * m) := by
    unfold bpr
    rw [show 2 * 1 - 1 = 1 from rfl, Nat.one_pow, Nat.mul_one]
    exact sum_le _ _
  have h3 : 4 * contacts solids + 1 ≤ 2 ^ 8 * allFaces solids ^ 2 := by
    have a := contacts_le solids
    have b : 1 ≤ allFaces solids ^ 2 := Nat.pos_pow_of_pos 2 hF
    have c : (2 : Nat) ^ 8 = 256 := rfl
    rw [c]
    omega
  exact room (by omega) (Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_left h3 _))) hr

/-! ### The closed form for loops -/

/-- The bound of Theorem 4.1 of the same paper on the sum of all Betti numbers of a set that is
given on the variety by "and" and "or" from weak inequalities between `s` polynomials and zero. -/
def bprLoops (s k' k d : Nat) : Nat :=
  sumTo (fun i => sumTo (fun j => choose s j * 6 ^ j) (k' - i)) k' * (d * (2 * d - 1) ^ (k - 1))

theorem sumTo_le {f g : Nat → Nat} : ∀ K, (∀ j, j ≤ K → f j ≤ g j) → sumTo f K ≤ sumTo g K
  | 0, h => h 0 (Nat.le_refl 0)
  | K + 1, h => Nat.add_le_add (sumTo_le K fun j hj => h j (Nat.le_succ_of_le hj))
      (h (K + 1) (Nat.le_refl _))

theorem sumTo_first (f : Nat → Nat) : ∀ K, sumTo f (K + 1) = f 0 + sumTo (fun j => f (j + 1)) K
  | 0 => rfl
  | K + 1 => by
    show sumTo f (K + 1) + f (K + 2) = f 0 + (sumTo (fun j => f (j + 1)) K + f (K + 2))
    rw [sumTo_first f K, Nat.add_assoc]

theorem geom_down (a : Nat) : ∀ K, sumTo (fun i => a ^ (K - i)) K ≤ (a + 1) ^ K
  | 0 => by simp [sumTo]
  | K + 1 => by
    have ih := geom_down a K
    have c : a ^ K ≤ (a + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ a) K
    have d : a ^ K * a ≤ (a + 1) ^ K * a := Nat.mul_le_mul_right a c
    rw [sumTo_first]
    have e : sumTo (fun j => a ^ (K + 1 - (j + 1))) K = sumTo (fun i => a ^ (K - i)) K := by
      congr
      funext j
      rw [Nat.add_sub_add_right]
    rw [e, Nat.sub_zero, Nat.pow_succ, Nat.pow_succ, Nat.mul_succ]
    omega

/-- **Loops in closed form.** With at most 704 N^2 polynomials of degree at most 3 the sum of all
Betti numbers is at most (2^17 N^2)^(6m). -/
theorem loops_le (s m N : Nat) (hm : 1 ≤ m) (hN : 1 ≤ N) (hs : s ≤ 704 * N ^ 2) :
    bprLoops s (6 * m) (12 * m) 3 ≤ (2 ^ 17 * N ^ 2) ^ (6 * m) := by
  have inner : ∀ K, sumTo (fun j => choose s j * 6 ^ j) K ≤ (6 * s + 1) ^ K := by
    intro K
    refine Nat.le_trans (sumTo_mono (g := fun j => (6 * s) ^ j) ?_ K) (geom_le (6 * s) K)
    intro j
    show choose s j * 6 ^ j ≤ (6 * s) ^ j
    rw [Nat.mul_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (choose_le_pow s j)
  have outer : sumTo (fun i => sumTo (fun j => choose s j * 6 ^ j) (6 * m - i)) (6 * m)
      ≤ (6 * s + 1 + 1) ^ (6 * m) :=
    Nat.le_trans (sumTo_mono (fun i => inner (6 * m - i)) _) (geom_down (6 * s + 1) (6 * m))
  have t : 3 * (2 * 3 - 1) ^ (12 * m - 1) ≤ 25 ^ (6 * m) := by
    have : (25 : Nat) ^ (6 * m) = 5 ^ (12 * m - 1) * 5 := by
      rw [show (25 : Nat) = 5 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_succ]
      congr 1
      omega
    rw [this]
    show 3 * 5 ^ (12 * m - 1) ≤ 5 ^ (12 * m - 1) * 5
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ (by decide)
  have b : 1 ≤ N ^ 2 := Nat.pos_pow_of_pos 2 hN
  have c : (6 * s + 1 + 1) * 25 ≤ 2 ^ 17 * N ^ 2 := by
    rw [show (2 : Nat) ^ 17 = 131072 from rfl]
    omega
  refine Nat.le_trans (Nat.mul_le_mul outer t) ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left c _

/-! ### The hypotheses can hold together -/

/-- The ideal machine: its poses are the values of the pairs, no motion leaves a pose, and the
reading puts the value of each pair on both of its switches. -/
def ideal (p : Nat) : Machine (Fin (2 * p)) where
  Pose := Fin p → Bool
  Motion := fun y y' => y = y'
  read := fun y => some (spread y)

theorem ideal_serves (p : Nat) : Serves (ideal p) (Pairs p) where
  fit := fun y x e => by
    cases e
    exact spread_pairs y
  shows := fun x hx => by
    refine ⟨fun i => x (lo i), congrArg some (funext fun j => ?_)⟩
    have hj := j.isLt
    show x (lo ⟨j.val / 2, _⟩) = x j
    rcases Nat.mod_two_eq_zero_or_one j.val with e | e
    · congr 1
      apply Fin.ext
      show 2 * (j.val / 2) = j.val
      omega
    · rw [hx ⟨j.val / 2, by omega⟩]
      congr 1
      apply Fin.ext
      show 2 * (j.val / 2) + 1 = j.val
      omega
  sound := fun y y' x z e ry rz => by
    cases e
    have : x = z := Option.some.inj (ry.symm.trans rz)
    cases this
    cases ry
    exact ⟨0, Route.stay (spread_pairs y)⟩

theorem split_length {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.filter f).length + (l.filter (fun a => !f a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := split_length f l
    cases h : f a <;> simp [List.filter_cons, h] <;> omega

/-- The first `q` switches of a setting of `q + 1` switches. -/
def init {q : Nat} (y : Fin (q + 1) → Bool) : Fin q → Bool := fun i => y ⟨i.val, by omega⟩

theorem init_inj {q : Nat} {y y' : Fin (q + 1) → Bool} (e : init y = init y')
    (l : y ⟨q, by omega⟩ = y' ⟨q, by omega⟩) : y = y' := by
  funext i
  by_cases h : i.val < q
  · have := congrFun e ⟨i.val, h⟩
    exact this
  · have : i = ⟨q, by omega⟩ := Fin.ext (by have := i.isLt; show i.val = q; omega)
    rw [this]
    exact l

/-- Pigeonholes: distinct settings of `q` switches are at most 2^q. -/
theorem distinct_le : ∀ (q : Nat) (L : List (Fin q → Bool)), L.Pairwise (· ≠ ·) → L.length ≤ 2 ^ q
  | 0, [], _ => by decide
  | 0, [_], _ => Nat.le_refl 1
  | 0, a :: b :: _, h => by
    have := (List.pairwise_cons.1 h).1 b (List.mem_cons_self _ _)
    exact absurd (funext fun i => i.elim0) this
  | q + 1, L, h => by
    let last : (Fin (q + 1) → Bool) → Bool := fun y => y ⟨q, by omega⟩
    have part : ∀ c : Bool, ((L.filter (fun y => last y == c)).map init).length ≤ 2 ^ q := by
      intro c
      apply distinct_le q
      refine List.pairwise_map.2 ((h.filter _).imp_of_mem ?_)
      intro a b ha hb ne e
      have la := (List.mem_filter.1 ha).2
      have lb := (List.mem_filter.1 hb).2
      simp only [beq_iff_eq] at la lb
      exact ne (init_inj e (la.trans lb.symm))
    have s := split_length (fun y => last y == true) L
    have f0 := part true
    have f1 := part false
    simp only [List.length_map] at f0 f1
    have same : (L.filter (fun y => !(last y == true))) = L.filter (fun y => last y == false) := by
      congr
      funext y
      cases last y <;> rfl
    rw [same] at s
    rw [Nat.pow_succ]
    omega

/-- **The ideal machine has exactly 2^p components.** So `components_needed` is sharp. -/
theorem ideal_components (p : Nat) : AtMost (ideal p) (2 ^ p) :=
  fun L sep => distinct_le p L sep

theorem one_le_sum (s : Nat) : ∀ K, 1 ≤ sumTo (fun j => choose s j * 4 ^ j) K
  | 0 => by simp [sumTo, choose]
  | K + 1 => Nat.le_trans (one_le_sum s K) (Nat.le_add_right _ _)

/-- A cube with its faces cut into twelve triangles. -/
def cube : Solid := ⟨8, 18, 12, by decide, by decide⟩

/-- A list of `p` cubes. -/
def cubes : Nat → List Solid
  | 0 => []
  | p + 1 => cube :: cubes p

/-- **All hypotheses can hold together.** Take one cube for each pair, each in a closed room of its
own with two cells. The poses of this machine fall into 2^p components, and the ideal machine stands
for them. Whatever the walls are, the cited bound is true for it. -/
theorem hypotheses_hold (p : Nat) (hp : 1 ≤ p) (walls : Solid) :
    Serves (ideal p) (Pairs p) ∧
      AtMost (ideal p) (bpr (contacts (walls :: cubes p)) (6 * p) (12 * p) 3) ∧
      1 ≤ allFaces (walls :: cubes p) := by
  refine ⟨ideal_serves p, fun L sep => ?_, ?_⟩
  · refine Nat.le_trans (ideal_components p L sep) ?_
    have a : 2 ^ p ≤ 5 ^ p := Nat.pow_le_pow_left (by decide) p
    have b : 5 ^ p ≤ 5 ^ (12 * p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have c : 5 ^ (12 * p - 1) ≤ 3 * 5 ^ (12 * p - 1) := by omega
    have d := Nat.mul_le_mul (one_le_sum (contacts (walls :: cubes p)) (6 * p))
      (Nat.le_refl (3 * 5 ^ (12 * p - 1)))
    rw [Nat.one_mul] at d
    exact Nat.le_trans a (Nat.le_trans b (Nat.le_trans c d))
  · match p, hp with
    | q + 1, _ =>
      show 1 ≤ walls.faces + (12 + allFaces (cubes q))
      omega

/-! ### Marker readings -/

/-- Every list of distinct settings that the machine shows has at most `B` entries. -/
def ShowsAtMost (M : Machine V) (B : Nat) : Prop :=
  ∀ L : List (V → Bool), L.Pairwise (· ≠ ·) → (∀ x, x ∈ L → ∃ q, M.read q = some x) → L.length ≤ B

/-- **Readings.** Suppose the reading of a machine with `m` bodies depends only on the signs of `s`
polynomials of degree at most 3 in the pose, for instance of one marker point against one plane for
every switch. The hypothesis `cited` is then the theorem of Basu, Pollack and Roy for these tests.
The machine shows at most (25 (4s + 1))^(6m) settings. The faces of the bodies play no part. -/
theorem readings_needed {m s : Nat} {M : Machine V} (hm : 1 ≤ m) (L : List (V → Bool))
    (distinct : L.Pairwise (· ≠ ·)) (shown : ∀ x, x ∈ L → ∃ q, M.read q = some x)
    (cited : ShowsAtMost M (bpr s (6 * m) (12 * m) 3)) :
    L.length ≤ ((4 * s + 1) * 25) ^ (6 * m) :=
  Nat.le_trans (cited L distinct shown) (bpr_le_three s m hm)

/-- **Free switches.** To show all 2^n settings of `n` switches with one marker and one plane for
each switch one needs 2^n ≤ (25 (4n + 1))^(6m). -/
theorem markers_needed {n m : Nat} {M : Machine (Fin n)} (hm : 1 ≤ m)
    (all : ∀ x : Fin n → Bool, ∃ q, M.read q = some x)
    (cited : ShowsAtMost M (bpr n (6 * m) (12 * m) 3)) :
    2 ^ n ≤ ((4 * n + 1) * 25) ^ (6 * m) := by
  have h := readings_needed hm (allBits n) (allBits_distinct n) (fun x _ => all x) cited
  rw [allBits_length] at h
  exact h

end FewBodies

#print axioms FewBodies.pairs_apart
#print axioms FewBodies.pairs_circuit
#print axioms FewBodies.pairs_machine
#print axioms FewBodies.components_le
#print axioms FewBodies.tetrahedra_needed
#print axioms FewBodies.faces_needed
#print axioms FewBodies.faces_exponential
#print axioms FewBodies.faces_sliding
#print axioms FewBodies.loops_le
#print axioms FewBodies.hypotheses_hold
#print axioms FewBodies.ideal_components
#print axioms FewBodies.readings_needed
#print axioms FewBodies.markers_needed
