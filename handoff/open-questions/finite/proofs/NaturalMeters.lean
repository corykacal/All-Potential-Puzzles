-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
How many adjustable readings select every complex when only the natural maps
on homology must agree?

Four finite parts of `research/spaces/natural_meters.md`.

1. `dead_class`: a comparison of settings is impossible when a class that
   vanishes on the way survives above. `three_readings` combines seven such
   comparisons for three labels.
2. `antichain_needs`: if every set of an antichain of labels must cost
   strictly more, in some reading, than the complex of all sets not containing
   it, then there are at least as many readings as sets. `six_readings`,
   `ten_readings` and `twenty_readings` count the middle sets.
3. `no_balanced_loops`: the group lemma about the complete graph on four
   vertices, in the free group of rank three modulo the third term of its mod 2
   lower central series.
4. `plane_twice` and `plane_class`: the projective plane on six vertices has an
   integral chain with odd coefficients whose boundary is twice a cycle that
   is no boundary modulo 2.

The topology that joins these parts is in the note.
-/
namespace NaturalMeters

/-! ## Readings and complexes -/

/-- A set of labels. -/
abbrev Face (α : Type) := α → Prop
/-- A family of sets of labels. -/
abbrev Family (α : Type) := Face α → Prop

def Sub {α : Type} (F G : Face α) : Prop := ∀ x, F x → G x
def Within {α : Type} (K L : Family α) : Prop := ∀ G, K G → L G
def Nonempty' {α : Type} (G : Face α) : Prop := ∃ x, G x

/-- Downward closed families of nonempty sets. -/
def IsComplex {α : Type} (K : Family α) : Prop :=
  (∀ G, K G → Nonempty' G) ∧ ∀ G H, K G → Nonempty' H → Sub H G → K H

/-- All nonempty subsets of `F`. -/
def closure {α : Type} (F : Face α) : Family α := fun G => Nonempty' G ∧ Sub G F
/-- All nonempty sets that do not contain `F`. -/
def avoid {α : Type} (F : Face α) : Family α := fun G => Nonempty' G ∧ ¬ Sub F G

theorem closure_complex {α : Type} (F : Face α) : IsComplex (closure F) :=
  ⟨fun _ h => h.1, fun _ _ h n s => ⟨n, fun x hx => h.2 x (s x hx)⟩⟩

theorem avoid_complex {α : Type} (F : Face α) : IsComplex (avoid F) :=
  ⟨fun _ h => h.1, fun _ _ h n s => ⟨n, fun c => h.2 (fun x hx => s x (c x hx))⟩⟩

/-- `k` readings, each giving every request an upper limit, monotone on complexes. -/
def Monotone {α : Type} {k : Nat} (t : Fin k → Family α → Nat) : Prop :=
  ∀ j K L, IsComplex K → IsComplex L → Within K L → t j K ≤ t j L

/-- Every limit for `K` is at most the limit for `L`. -/
def Below {α : Type} {k : Nat} (t : Fin k → Family α → Nat) (K L : Family α) : Prop :=
  ∀ j, t j K ≤ t j L

theorem below_of_within {α : Type} {k : Nat} {t : Fin k → Family α → Nat} (mono : Monotone t)
    {K L : Family α} (hK : IsComplex K) (hL : IsComplex L) (h : Within K L) : Below t K L :=
  fun j => mono j K L hK hL h

/-- A functor on settings cannot kill a class below and keep it above.
`M v` holds the classes at setting `v`, `map` the induced maps. -/
theorem dead_class {k : Nat} {M : (Fin k → Nat) → Type} (zero : ∀ v, M v)
    (map : ∀ {v w : Fin k → Nat}, (∀ j, v j ≤ w j) → M v → M w)
    (map_zero : ∀ {v w : Fin k → Nat} (h : ∀ j, v j ≤ w j), map h (zero v) = zero w)
    (map_comp : ∀ {u v w : Fin k → Nat} (h : ∀ j, u j ≤ v j) (g : ∀ j, v j ≤ w j)
      (f : ∀ j, u j ≤ w j) (z : M u), map g (map h z) = map f z)
    {a b x y : Fin k → Nat} (ax : ∀ j, a j ≤ x j) (yb : ∀ j, y j ≤ b j) (ab : ∀ j, a j ≤ b j)
    (z : M a) (dead : map ax z = zero x ∨ ∀ u : M y, map yb u = zero b)
    (alive : map ab z ≠ zero b) : ¬ ∀ j, x j ≤ y j := by
  intro xy
  have ay : ∀ j, a j ≤ y j := fun j => Nat.le_trans (ax j) (xy j)
  rcases dead with d | d
  · apply alive
    rw [← map_comp ay yb ab z, ← map_comp ax xy ay z, d, map_zero, map_zero]
  · apply alive
    rw [← map_comp ay yb ab z]
    exact d _

/-! ## Counting -/

theorem small_list : ∀ (k : Nat) (l : List Nat), l.Nodup → (∀ x, x ∈ l → x < k) → l.length ≤ k
  | 0, l, _, h => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a l => exact absurd (h a (by simp)) (Nat.not_lt_zero a)
  | k+1, l, nd, h => by
      by_cases hk : k ∈ l
      · have nd' : (l.erase k).Nodup := nd.erase k
        have small := small_list k (l.erase k) nd' (by
          intro x hx
          have hx' := (List.Nodup.mem_erase_iff nd).mp hx
          have := h x hx'.2
          have := hx'.1
          omega)
        have len := List.length_erase_of_mem hk
        omega
      · have := small_list k l nd (by
          intro x hx
          have := h x hx
          have : x ≠ k := fun e => hk (e ▸ hx)
          omega)
        omega

/-- Two sets, neither inside the other, cannot use the same reading. -/
theorem separate {α : Type} {k : Nat} {t : Fin k → Family α → Nat} (mono : Monotone t)
    {F G : Face α} (fg : ¬ Sub F G) (gf : ¬ Sub G F) {j : Fin k}
    (hF : t j (avoid F) < t j (closure F)) (hG : t j (avoid G) < t j (closure G)) : False := by
  have a := mono j (closure F) (avoid G) (closure_complex F) (avoid_complex G)
    (fun H h => ⟨h.1, fun s => gf (fun x hx => h.2 x (s x hx))⟩)
  have b := mono j (closure G) (avoid F) (closure_complex G) (avoid_complex F)
    (fun H h => ⟨h.1, fun s => fg (fun x hx => h.2 x (s x hx))⟩)
  omega

open Classical in
/-- **Counting lemma.** If no set `F` of an antichain has all limits of its
full simplex at most the limits of the complex avoiding `F`, then there are at
least as many readings as sets in the antichain. -/
theorem antichain_needs {α : Type} {k : Nat} {t : Fin k → Family α → Nat} (mono : Monotone t)
    (l : List (Face α)) (anti : l.Pairwise (fun F G => ¬ Sub F G ∧ ¬ Sub G F))
    (strict : ∀ F, F ∈ l → ¬ Below t (closure F) (avoid F)) : l.length ≤ k := by
  have pick : ∀ F, F ∈ l → ∃ j : Fin k, t j (avoid F) < t j (closure F) := by
    intro F hF
    apply Classical.byContradiction
    intro none
    exact strict F hF (fun j => Nat.le_of_not_lt (fun lt => none ⟨j, lt⟩))
  let g : Face α → Nat := fun F =>
    if h : ∃ j : Fin k, t j (avoid F) < t j (closure F) then (Classical.choose h).val else 0
  have spec : ∀ F, F ∈ l → ∃ j : Fin k, g F = j.val ∧ t j (avoid F) < t j (closure F) := by
    intro F hF
    have h := pick F hF
    exact ⟨Classical.choose h, by simp only [g, dif_pos h], Classical.choose_spec h⟩
  have nd : (l.map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ anti
    intro F G hF hG apart same
    obtain ⟨i, ei, hi⟩ := spec F hF
    obtain ⟨j, ej, hj⟩ := spec G hG
    have : i = j := Fin.ext (by rw [← ei, ← ej, same])
    subst this
    exact separate mono apart.1 apart.2 hi hj
  have bound := small_list k (l.map g) nd (by
    intro x hx
    obtain ⟨F, hF, e⟩ := List.mem_map.mp hx
    obtain ⟨j, ej, _⟩ := spec F hF
    rw [← e, ej]
    exact j.isLt)
  simpa using bound

/-- The set of labels given by the binary digits of `m`. -/
def face (m : Nat) : Face Nat := fun i => m.testBit i = true

theorem face_sub {m n : Nat} (h : Sub (face m) (face n)) : m &&& n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : m.testBit i with
  | false => rfl
  | true => rw [h i e]; rfl

theorem sub_face {m n : Nat} (h : m &&& n = m) : Sub (face m) (face n) := by
  intro i hi
  have : (m &&& n).testBit i = true := by rw [h]; exact hi
  rw [Nat.testBit_and, Bool.and_eq_true] at this
  exact this.2

/-- Number of binary digits one among the first `n`. -/
def size (n m : Nat) : Nat := ((List.range n).filter (fun i => m.testBit i)).length
/-- All sets of `r` labels out of `n`. -/
def sets (n r : Nat) : List Nat := (List.range (2^n)).filter (fun m => size n m == r)

def incomparable (l : List Nat) : Bool :=
  decide (l.Pairwise (fun m n => m &&& n ≠ m ∧ n &&& m ≠ n))

theorem sets_need {k : Nat} {t : Fin k → Family Nat → Nat} (mono : Monotone t) (l : List Nat)
    (anti : incomparable l = true)
    (strict : ∀ m, m ∈ l → ¬ Below t (closure (face m)) (avoid (face m))) : l.length ≤ k := by
  have p := of_decide_eq_true anti
  have := antichain_needs mono (l.map face) (by
    rw [List.pairwise_map]
    exact p.imp (fun h => ⟨fun s => h.1 (face_sub s), fun s => h.2 (face_sub s)⟩)) (by
    intro F hF
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hF
    rw [← e]
    exact strict m hm)
  simpa using this

/-- Four labels: six readings. -/
theorem six_readings {k : Nat} {t : Fin k → Family Nat → Nat} (mono : Monotone t)
    (strict : ∀ m, m ∈ sets 4 2 → ¬ Below t (closure (face m)) (avoid (face m))) : 6 ≤ k :=
  (by decide : (sets 4 2).length = 6) ▸ sets_need mono (sets 4 2) (by decide) strict

/-- Five labels: ten readings. -/
theorem ten_readings {k : Nat} {t : Fin k → Family Nat → Nat} (mono : Monotone t)
    (strict : ∀ m, m ∈ sets 5 2 → ¬ Below t (closure (face m)) (avoid (face m))) : 10 ≤ k :=
  (by decide : (sets 5 2).length = 10) ▸ sets_need mono (sets 5 2) (by decide) strict

/-- Six labels: twenty readings. -/
theorem twenty_readings {k : Nat} {t : Fin k → Family Nat → Nat} (mono : Monotone t)
    (strict : ∀ m, m ∈ sets 6 3 → ¬ Below t (closure (face m)) (avoid (face m))) : 20 ≤ k :=
  (by decide : (sets 6 3).length = 20) ▸ sets_need mono (sets 6 3) (by decide) strict

/-! ## Three labels -/

/-- The complex whose largest sets are among the listed ones. -/
def gen (ms : List Nat) : Family Nat := fun G => Nonempty' G ∧ ∃ m, m ∈ ms ∧ Sub G (face m)

theorem gen_complex (ms : List Nat) : IsComplex (gen ms) :=
  ⟨fun _ h => h.1, fun _ _ h n s =>
    ⟨n, h.2.elim fun m hm => ⟨m, hm.1, fun x hx => hm.2 x (s x hx)⟩⟩⟩

theorem gen_within {ms ns : List Nat}
    (h : ∀ m, m ∈ ms → ∃ n, n ∈ ns ∧ m &&& n = m) : Within (gen ms) (gen ns) := by
  intro G ⟨ne, m, hm, s⟩
  obtain ⟨n, hn, e⟩ := h m hm
  exact ⟨ne, n, hn, fun x hx => sub_face e x (s x hx)⟩

/-- The seven comparisons for the labels 0, 1, 2. The numbers are binary sets,
so 1, 2, 4 are the points and 3, 5, 6 the edges. In each pair one complex is
connected and two points of the first are apart in the second or in the union.
So `dead_class` excludes the comparison. -/
def seven : List (List Nat × List Nat) :=
  [([1,2],[5]), ([5],[1,6]), ([6],[2,5]), ([1,2],[6]), ([2,4],[3]), ([3],[2,5]), ([1,4],[3])]

/-- Two readings cannot exclude all seven comparisons. -/
theorem three_readings {k : Nat} {t : Fin k → Family Nat → Nat} (mono : Monotone t)
    (strict : ∀ p, p ∈ seven → ¬ Below t (gen p.1) (gen p.2)) : 3 ≤ k := by
  apply Classical.byContradiction
  intro small
  have pick : ∀ p, p ∈ seven → ∃ j : Fin k, t j (gen p.2) < t j (gen p.1) := by
    intro p hp
    apply Classical.byContradiction
    intro none
    exact strict p hp (fun j => Nat.le_of_not_lt (fun lt => none ⟨j, lt⟩))
  have differ : ∀ (K L K' L' : List Nat) (i j : Fin k),
      (∀ m, m ∈ K → ∃ n, n ∈ L' ∧ m &&& n = m) → (∀ m, m ∈ K' → ∃ n, n ∈ L ∧ m &&& n = m) →
      t i (gen L) < t i (gen K) → t j (gen L') < t j (gen K') → i.val ≠ j.val := by
    intro K L K' L' i j a b hi hj e
    have e : i = j := Fin.ext e
    subst e
    have u := mono i _ _ (gen_complex K) (gen_complex L') (gen_within a)
    have v := mono i _ _ (gen_complex K') (gen_complex L) (gen_within b)
    omega
  obtain ⟨j1, h1⟩ := pick ([1,2],[5]) (by decide)
  obtain ⟨j2, h2⟩ := pick ([5],[1,6]) (by decide)
  obtain ⟨j3, h3⟩ := pick ([6],[2,5]) (by decide)
  obtain ⟨j4, h4⟩ := pick ([1,2],[6]) (by decide)
  obtain ⟨j5, h5⟩ := pick ([2,4],[3]) (by decide)
  obtain ⟨j6, h6⟩ := pick ([3],[2,5]) (by decide)
  obtain ⟨j7, h7⟩ := pick ([1,4],[3]) (by decide)
  have d1 := differ _ _ _ _ _ _ (by decide) (by decide) h1 h2
  have d2 := differ _ _ _ _ _ _ (by decide) (by decide) h2 h3
  have d3 := differ _ _ _ _ _ _ (by decide) (by decide) h3 h4
  have d4 := differ _ _ _ _ _ _ (by decide) (by decide) h4 h5
  have d5 := differ _ _ _ _ _ _ (by decide) (by decide) h5 h6
  have d6 := differ _ _ _ _ _ _ (by decide) (by decide) h6 h7
  have d7 := differ _ _ _ _ _ _ (by decide) (by decide) h7 h1
  have := j1.isLt; have := j2.isLt; have := j3.isLt; have := j4.isLt
  have := j5.isLt; have := j6.isLt; have := j7.isLt
  omega

/-! ## Four triangles of the complete graph on four vertices -/

/-- Sum of two bits. -/
local infixl:33 " ^^ " => xor

/-- The free group of rank three modulo the third term of its mod 2 lower
central series, as triples of bits `v` with six central bits: three squares
`s` and the commutators `a = [1,2]`, `b = [1,3]`, `c = [2,3]`. -/
@[ext] structure E where
  (v1 v2 v3 s1 s2 s3 a b c : Bool)
  deriving DecidableEq

def E.one : E := ⟨false,false,false,false,false,false,false,false,false⟩

def E.mul (x y : E) : E where
  v1 := x.v1 ^^ y.v1
  v2 := x.v2 ^^ y.v2
  v3 := x.v3 ^^ y.v3
  s1 := x.s1 ^^ y.s1 ^^ (x.v1 && y.v1)
  s2 := x.s2 ^^ y.s2 ^^ (x.v2 && y.v2)
  s3 := x.s3 ^^ y.s3 ^^ (x.v3 && y.v3)
  a := x.a ^^ y.a ^^ (x.v1 && y.v2)
  b := x.b ^^ y.b ^^ (x.v1 && y.v3)
  c := x.c ^^ y.c ^^ (x.v2 && y.v3)

instance : Mul E := ⟨E.mul⟩

theorem bit_assoc (p q r x y z x' y' z' : Bool) :
    ((p ^^ q ^^ (x && y')) ^^ r ^^ ((x ^^ y) && z')) =
      (p ^^ (q ^^ r ^^ (y && z')) ^^ (x && (y' ^^ z'))) := by
  revert p q r x y z x' y' z'; decide

theorem xor3 (x y z : Bool) : ((x ^^ y) ^^ z) = (x ^^ (y ^^ z)) := by
  revert x y z; decide

theorem mul_assoc (x y z : E) : x * y * z = x * (y * z) := by
  apply E.ext
  · exact xor3 _ _ _
  · exact xor3 _ _ _
  · exact xor3 _ _ _
  all_goals first
    | exact bit_assoc _ _ _ _ _ false false _ _

theorem one_mul (x : E) : E.one * x = x := by
  apply E.ext <;> simp [HMul.hMul, Mul.mul, E.mul, E.one]

theorem mul_one (x : E) : x * E.one = x := by
  apply E.ext <;> simp [HMul.hMul, Mul.mul, E.mul, E.one]

/-- Every fourth power is one, so closure under products is closure under inverses. -/
theorem fourth (x : E) : x * x * (x * x) = E.one := by
  apply E.ext <;> simp [HMul.hMul, Mul.mul, E.mul, E.one]

/-- The subgroup generated by `x` and `y`. -/
inductive Gen (x y : E) : E → Prop
  | one : Gen x y E.one
  | left : Gen x y x
  | right : Gen x y y
  | mul {z w : E} : Gen x y z → Gen x y w → Gen x y (z * w)

def e1 : E := ⟨true,false,false,false,false,false,false,false,false⟩
def e2 : E := ⟨false,true,false,false,false,false,false,false,false⟩
def e3 : E := ⟨false,false,true,false,false,false,false,false,false⟩

theorem gen_rule {x y : E} (P : E → Prop) (one : P E.one) (left : P x) (right : P y)
    (mul : ∀ z w, P z → P w → P (z * w)) {z : E} (h : Gen x y z) : P z := by
  induction h with
  | one => exact one
  | left => exact left
  | right => exact right
  | mul _ _ hz hw => exact mul _ _ hz hw

theorem flat12 {z : E} (h : Gen e1 e2 z) : z.v3 = false ∧ z.b = false ∧ z.c = false := by
  refine gen_rule (fun z => z.v3 = false ∧ z.b = false ∧ z.c = false)
    (by decide) (by decide) (by decide) ?_ h
  intro z w ⟨z1,z2,z3⟩ ⟨w1,w2,w3⟩
  simp [HMul.hMul, Mul.mul, E.mul, z1, z2, z3, w1, w2, w3]

theorem flat13 {z : E} (h : Gen e1 e3 z) : z.v2 = false ∧ z.a = false ∧ z.c = false := by
  refine gen_rule (fun z => z.v2 = false ∧ z.a = false ∧ z.c = false)
    (by decide) (by decide) (by decide) ?_ h
  intro z w ⟨z1,z2,z3⟩ ⟨w1,w2,w3⟩
  simp [HMul.hMul, Mul.mul, E.mul, z1, z2, z3, w1, w2, w3]

theorem flat23 {z : E} (h : Gen e2 e3 z) : z.v1 = false ∧ z.a = false ∧ z.b = false := by
  refine gen_rule (fun z => z.v1 = false ∧ z.a = false ∧ z.b = false)
    (by decide) (by decide) (by decide) ?_ h
  intro z w ⟨z1,z2,z3⟩ ⟨w1,w2,w3⟩
  simp [HMul.hMul, Mul.mul, E.mul, z1, z2, z3, w1, w2, w3]

theorem bits34 (k x y b c b' c' w3 : Bool) (h : (b ^^ c) = (x && k)) (h' : (b' ^^ c') = (y && k)) :
    ((b ^^ b' ^^ (x && w3)) ^^ (c ^^ c' ^^ (x && w3))) = ((x ^^ y) && k) := by
  revert k x y b c b' c' w3; decide

/-- In the subgroup of `e3` and `t` the sum of the bits `b` and `c` counts `t`. -/
theorem count34 {t z : E} (ht : t.v1 = true ∧ t.v2 = true ∧ t.v3 = true) (h : Gen e3 t z) :
    z.v2 = z.v1 ∧ (z.b ^^ z.c) = (z.v1 && (t.b ^^ t.c)) := by
  obtain ⟨t1,t2,t3⟩ := ht
  refine gen_rule (fun z => z.v2 = z.v1 ∧ (z.b ^^ z.c) = (z.v1 && (t.b ^^ t.c)))
    (by simp [E.one]) (by simp [e3]) (by simp [t1,t2]) ?_ h
  intro z w ⟨z1,z2⟩ ⟨w1,w2⟩
  refine ⟨by show (z.v2 ^^ w.v2) = (z.v1 ^^ w.v1); rw [z1,w1], ?_⟩
  show ((z.b ^^ w.b ^^ (z.v1 && w.v3)) ^^ (z.c ^^ w.c ^^ (z.v2 && w.v3))) = _
  rw [z1]
  exact bits34 _ _ _ _ _ _ _ _ z2 w2

theorem bits24 (k x y a c a' c' z2 w2 : Bool)
    (h : (a ^^ c ^^ (x && z2)) = (x && k)) (h' : (a' ^^ c' ^^ (y && w2)) = (y && k)) :
    ((a ^^ a' ^^ (x && w2)) ^^ (c ^^ c' ^^ (z2 && y)) ^^ ((x ^^ y) && (z2 ^^ w2))) = ((x ^^ y) && k) := by
  revert k x y a c a' c' z2 w2; decide

/-- In the subgroup of `e2` and `t` the same holds for `a`, `c` with a correction. -/
theorem count24 {t z : E} (ht : t.v1 = true ∧ t.v2 = true ∧ t.v3 = true) (h : Gen e2 t z) :
    z.v3 = z.v1 ∧ (z.a ^^ z.c ^^ (z.v1 && z.v2)) = (z.v1 && (t.a ^^ t.c ^^ true)) := by
  obtain ⟨t1,t2,t3⟩ := ht
  refine gen_rule (fun z => z.v3 = z.v1 ∧
      (z.a ^^ z.c ^^ (z.v1 && z.v2)) = (z.v1 && (t.a ^^ t.c ^^ true)))
    (by simp [E.one]) (by simp [e2]) (by simp [t1,t2,t3]) ?_ h
  intro z w ⟨z1,z2⟩ ⟨w1,w2⟩
  refine ⟨by show (z.v3 ^^ w.v3) = (z.v1 ^^ w.v1); rw [z1,w1], ?_⟩
  show ((z.a ^^ w.a ^^ (z.v1 && w.v2)) ^^ (z.c ^^ w.c ^^ (z.v2 && w.v3)) ^^
    ((z.v1 ^^ w.v1) && (z.v2 ^^ w.v2))) = _
  rw [w1]
  exact bits24 _ _ _ _ _ _ _ _ _ z2 w2

theorem bits14 (k x y a b a' b' z1 : Bool) (h : (a ^^ b) = (x && k)) (h' : (a' ^^ b') = (y && k)) :
    ((a ^^ a' ^^ (z1 && y)) ^^ (b ^^ b' ^^ (z1 && y))) = ((x ^^ y) && k) := by
  revert k x y a b a' b' z1; decide

/-- In the subgroup of `e1` and `t` the same holds for `a` and `b`. -/
theorem count14 {t z : E} (ht : t.v1 = true ∧ t.v2 = true ∧ t.v3 = true) (h : Gen e1 t z) :
    z.v3 = z.v2 ∧ (z.a ^^ z.b) = (z.v2 && (t.a ^^ t.b)) := by
  obtain ⟨t1,t2,t3⟩ := ht
  refine gen_rule (fun z => z.v3 = z.v2 ∧ (z.a ^^ z.b) = (z.v2 && (t.a ^^ t.b)))
    (by simp [E.one]) (by simp [e1]) (by simp [t2,t3]) ?_ h
  intro z w ⟨z1,z2⟩ ⟨w1,w2⟩
  refine ⟨by show (z.v3 ^^ w.v3) = (z.v2 ^^ w.v2); rw [z1,w1], ?_⟩
  show ((z.a ^^ w.a ^^ (z.v1 && w.v2)) ^^ (z.b ^^ w.b ^^ (z.v1 && w.v3))) = _
  rw [w1]
  exact bits14 _ _ _ _ _ _ _ _ z2 w2

/-- **Group lemma.** Let `e1`, `e2`, `e3` be the standard generators and let
`t` have class `e1 + e2 + e3`. No three elements `p`, `q`, `r` of classes
`e1 + e2`, `e1 + e3`, `e2 + e3` lie each in both of the subgroups
`⟨e1,e2⟩` and `⟨e3,t⟩`, `⟨e1,e3⟩` and `⟨e2,t⟩`, `⟨e2,e3⟩` and `⟨e1,t⟩`. -/
theorem no_balanced_loops (t p q r : E) (ht : t.v1 = true ∧ t.v2 = true ∧ t.v3 = true)
    (hp : p.v1 = true ∧ p.v2 = true ∧ p.v3 = false) (p12 : Gen e1 e2 p) (p34 : Gen e3 t p)
    (hq : q.v1 = true ∧ q.v2 = false ∧ q.v3 = true) (q13 : Gen e1 e3 q) (q24 : Gen e2 t q)
    (hr : r.v1 = false ∧ r.v2 = true ∧ r.v3 = true) (r23 : Gen e2 e3 r) (r14 : Gen e1 t r) :
    False := by
  have a1 := flat12 p12
  have a2 := (count34 ht p34).2
  have b1 := flat13 q13
  have b2 := (count24 ht q24).2
  have c1 := flat23 r23
  have c2 := (count14 ht r14).2
  rw [a1.2.1, a1.2.2, hp.1] at a2
  rw [b1.2.1, b1.2.2, hq.1, hq.2.1] at b2
  rw [c1.2.1, c1.2.2, hr.2.1] at c2
  revert a2 b2 c2
  generalize t.a = a; generalize t.b = b; generalize t.c = c
  revert a b c; decide

/-! ## The projective plane on six vertices -/

/-- Ten triangles on the vertices 0 to 5 with signs. -/
def plane : List (Nat × Nat × Nat × Int) :=
  [(0,1,2,1), (0,1,5,1), (0,2,3,1), (0,3,4,1), (0,4,5,1), (1,2,4,1), (1,3,4,1), (1,3,5,1), (2,3,5,1), (2,4,5,1)]

/-- Coefficient of the edge `x < y` in the boundary of a signed list. -/
def rim (l : List (Nat × Nat × Nat × Int)) (x y : Nat) : Int :=
  l.foldr (fun (a,b,c,s) n =>
    (if (b,c) == (x,y) then s else 0) - (if (a,c) == (x,y) then s else 0) +
    (if (a,b) == (x,y) then s else 0) + n) 0

def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
  (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- Half of the boundary. -/
def half (x y : Nat) : Int := rim plane x y / 2

/-- A parity on edges that is even on every triangle. -/
def parity (x y : Nat) : Int := if ([(0,2), (0,3), (1,2), (1,4), (3,4)] : List (Nat × Nat)).contains (x,y) then 1 else 0

/-- All ten coefficients are odd and the boundary is twice `half`. -/
theorem plane_twice : (∀ s, s ∈ plane → s.2.2.2 = 1 ∨ s.2.2.2 = -1) ∧
    (∀ e, e ∈ edges → rim plane e.1 e.2 = 2 * half e.1 e.2) := by decide

/-- `half` has an odd sum against a parity that is even on every triangle.
So `half` is no boundary modulo 2. -/
theorem plane_class : (∀ s, s ∈ plane →
      (parity s.1 s.2.1 + parity s.2.1 s.2.2.1 + parity s.1 s.2.2.1) % 2 = 0) ∧
    (edges.foldr (fun e n => parity e.1 e.2 * half e.1 e.2 + n) 0) % 2 = 1 := by decide

end NaturalMeters

#print axioms NaturalMeters.dead_class
#print axioms NaturalMeters.antichain_needs
#print axioms NaturalMeters.six_readings
#print axioms NaturalMeters.ten_readings
#print axioms NaturalMeters.twenty_readings
#print axioms NaturalMeters.three_readings
#print axioms NaturalMeters.mul_assoc
#print axioms NaturalMeters.fourth
#print axioms NaturalMeters.no_balanced_loops
#print axioms NaturalMeters.plane_twice
#print axioms NaturalMeters.plane_class
