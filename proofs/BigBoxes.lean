import UniversalBox
import PlatesOnRods

/-!
WORK IN PROGRESS. Unproved so far: everything that is stated in this header. The file
holds the definitions and the first lemmas.

# Most puzzles need a big box

Goal. Take `n` visible pieces with two places each. A puzzle is a set `R` of legal settings of
these pieces. For every `n` there is a set `R` such that every box of solids that shows exactly
this set is big: if the box has `p` parts and its hollow has `V` unit cells, then
`2 ^ n ≤ (p + 1) * V`.
-/

namespace BigBoxes

open UniversalBox (Cells Place Fits Apart Legal OnePiece Path Face bit)

/-! ### Places as vectors -/

/-- The cell `q` belongs to the solid `C`. -/
def At (C : Cells) (q : Place) : Prop := C q.x q.y q.z

/-- The place `q`, shifted by `e`. -/
def add (q e : Place) : Place := ⟨q.x + e.x, q.y + e.y, q.z + e.z⟩

/-- The shift that leads from `e` to `q`. -/
def sub (q e : Place) : Place := ⟨q.x - e.x, q.y - e.y, q.z - e.z⟩

theorem eq_iff {a b : Place} : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · cases a
    cases b
    simp only
    rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    rfl

/-- The order of the cells: first by height, then by depth, then from left to right. -/
def Lex (a b : Place) : Prop :=
  a.z < b.z ∨ (a.z = b.z ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.x < b.x)))

/-- `vec h g` proves a linear fact about places from `h` and `g`, coordinate by coordinate. -/
syntax "vec" (ppSpace colGt ident)* : tactic

macro_rules
  | `(tactic| vec) =>
    `(tactic| (simp only [eq_iff, add, sub, Lex] <;> (try refine ⟨?_, ?_, ?_⟩) <;> omega))
  | `(tactic| vec $h $hs*) =>
    `(tactic| (simp only [eq_iff, add, sub, Lex] at $h $hs* ⊢ <;>
      (try refine ⟨?_, ?_, ?_⟩) <;> omega))

theorem Lex.trans {a b c : Place} (h : Lex a b) (g : Lex b c) : Lex a c := by vec h g

theorem lex_cases (a b : Place) : Lex a b ∨ a = b ∨ Lex b a := by vec

/-! ### The cells of a hollow in their order -/

/-- The hollow `H` has exactly the cells `c 0, …, c (v - 1)`, and they are listed in order. -/
structure Ordered (H : Cells) (v : Nat) (c : Nat → Place) : Prop where
  up : ∀ i j, i < j → j < v → Lex (c i) (c j)
  all : ∀ q, At H q ↔ ∃ i, i < v ∧ c i = q

theorem put_in (q : Place) : ∀ s : List Place, s.Pairwise Lex →
    ∃ t : List Place, t.Pairwise Lex ∧ (∀ r, r ∈ t ↔ r = q ∨ r ∈ s) ∧ t.length ≤ s.length + 1
  | [], _ => ⟨[q], by simp, by simp, by simp⟩
  | a :: s, h => by
    have ha := (List.pairwise_cons.1 h).1
    have hs := (List.pairwise_cons.1 h).2
    rcases lex_cases q a with l | e | g
    · refine ⟨q :: a :: s, List.pairwise_cons.2 ⟨fun r hr => ?_, h⟩, by simp, by simp⟩
      rcases List.mem_cons.1 hr with e | m
      · rw [e]; exact l
      · exact l.trans (ha r m)
    · refine ⟨a :: s, h, fun r => ?_, by simp⟩
      rw [e, List.mem_cons]
      constructor
      · exact fun h => .inr h
      · rintro (h | h)
        · exact .inl h
        · exact h
    · obtain ⟨t, ht, mem, len⟩ := put_in q s hs
      refine ⟨a :: t, List.pairwise_cons.2 ⟨fun r hr => ?_, ht⟩, fun r => ?_, ?_⟩
      · rcases (mem r).1 hr with e | m
        · rw [e]; exact g
        · exact ha r m
      · rw [List.mem_cons, mem, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
      · rw [List.length_cons, List.length_cons]
        omega

theorem sorted (H : Cells) : ∀ l : List Place, ∃ s : List Place, s.Pairwise Lex ∧
    (∀ q, q ∈ s ↔ q ∈ l ∧ At H q) ∧ s.length ≤ l.length
  | [] => ⟨[], .nil, by simp, Nat.le_refl _⟩
  | a :: l => by
    obtain ⟨s, hs, mem, len⟩ := sorted H l
    by_cases h : At H a
    · obtain ⟨t, ht, mem', len'⟩ := put_in a s hs
      refine ⟨t, ht, fun q => ?_, by rw [List.length_cons]; omega⟩
      rw [mem', mem, List.mem_cons]
      constructor
      · rintro (e | m)
        · exact ⟨.inl e, by rw [e]; exact h⟩
        · exact ⟨.inr m.1, m.2⟩
      · rintro ⟨e | m, hq⟩
        · exact .inl e
        · exact .inr ⟨m, hq⟩
    · refine ⟨s, hs, fun q => ?_, by rw [List.length_cons]; omega⟩
      rw [mem, List.mem_cons]
      constructor
      · exact fun m => ⟨.inr m.1, m.2⟩
      · rintro ⟨e | m, hq⟩
        · rw [e] at hq
          exact absurd hq h
        · exact ⟨m, hq⟩

theorem numbered : ∀ s : List Place, s.Pairwise Lex → ∃ c : Nat → Place,
    (∀ i j, i < j → j < s.length → Lex (c i) (c j)) ∧
      ∀ q, q ∈ s ↔ ∃ i, i < s.length ∧ c i = q
  | [], _ => ⟨fun _ => ⟨0, 0, 0⟩, by simp, by simp⟩
  | a :: s, h => by
    have ha := (List.pairwise_cons.1 h).1
    obtain ⟨c, up, mem⟩ := numbered s (List.pairwise_cons.1 h).2
    refine ⟨fun i => match i with | 0 => a | i + 1 => c i, fun i j ij hj => ?_, fun q => ?_⟩
    · rw [List.length_cons] at hj
      match i, j with
      | i, 0 => omega
      | 0, j + 1 => exact ha _ ((mem _).2 ⟨j, by omega, rfl⟩)
      | i + 1, j + 1 => exact up i j (by omega) (by omega)
    · rw [List.mem_cons, mem]
      constructor
      · rintro (e | ⟨i, hi, e⟩)
        · exact ⟨0, by rw [List.length_cons]; omega, e.symm⟩
        · exact ⟨i + 1, by rw [List.length_cons]; omega, e⟩
      · rintro ⟨i, hi, e⟩
        rw [List.length_cons] at hi
        match i with
        | 0 => exact .inl e.symm
        | i + 1 => exact .inr ⟨i, by omega, e⟩

/-- Every hollow with finitely many cells can be listed in order. -/
theorem ordered {H : Cells} {l : List Place} (h : ∀ q, At H q → q ∈ l) :
    ∃ v c, v ≤ l.length ∧ Ordered H v c := by
  obtain ⟨s, hs, mem, len⟩ := sorted H l
  obtain ⟨c, up, mem'⟩ := numbered s hs
  refine ⟨s.length, c, len, up, fun q => ?_⟩
  rw [← mem', mem]
  exact ⟨fun a => ⟨h q a, a⟩, fun a => a.2⟩

theorem Ordered.at {H : Cells} {v : Nat} {c : Nat → Place} (o : Ordered H v c) {i : Nat}
    (hi : i < v) : At H (c i) := (o.all _).2 ⟨i, hi, rfl⟩

/-- The order of the numbers is the order of the cells. -/
theorem Ordered.lt {H : Cells} {v : Nat} {c : Nat → Place} (o : Ordered H v c) {i j : Nat}
    (hi : i < v) (h : Lex (c i) (c j)) : i < j := by
  rcases Nat.lt_trichotomy i j with l | e | g
  · exact l
  · rw [e] at h
    exfalso
    vec h
  · have := o.up j i g hi
    exfalso
    vec h this

theorem Ordered.inj {H : Cells} {v : Nat} {c : Nat → Place} (o : Ordered H v c) {i j : Nat}
    (hi : i < v) (hj : j < v) (h : c i = c j) : i = j := by
  rcases Nat.lt_trichotomy i j with l | e | g
  · have := o.up i j l hj
    exfalso
    vec h this
  · exact e
  · have := o.up j i g hi
    exfalso
    vec h this

/-! ### Which cells are neighbors

For each cell of the hollow, note whether the next cell in some fixed direction belongs to the
hollow, and whether the cell before it does. These marks already tell which two numbers belong
to neighboring cells. The reason is that a shift keeps the order of the cells. -/

/-- One direction of `matched`, for the cell number `i`. -/
theorem match_step {H H' : Cells} {v : Nat} {c c' : Nat → Place} (o : Ordered H v c)
    (o' : Ordered H' v c') {e : Place}
    (ahead : ∀ i, i < v → (At H (add (c i) e) ↔ At H' (add (c' i) e)))
    (behind : ∀ i, i < v → (At H (sub (c i) e) ↔ At H' (sub (c' i) e)))
    {i : Nat} (hi : i < v)
    (ih : ∀ k, k < i → ∀ j, j < v → (c j = add (c k) e ↔ c' j = add (c' k) e))
    {j : Nat} (hj : j < v) (h : c j = add (c i) e) : c' j = add (c' i) e := by
  obtain ⟨j', hj', e'⟩ := (o'.all _).1 ((ahead i hi).1 (by rw [← h]; exact o.at hj))
  rcases Nat.lt_trichotomy j j' with l | same | g
  · have back : At H (sub (c j) e) := by
      have : sub (c j) e = c i := by vec h
      rw [this]
      exact o.at hi
    obtain ⟨k, hk, ek⟩ := (o'.all _).1 ((behind j hj).1 back)
    have up := o'.up j j' l hj'
    have ki : k < i := o'.lt hk (by vec ek up e')
    have := (ih k ki j hj).2 (by vec ek)
    have : k = i := o.inj hk hi (by vec this h)
    omega
  · rw [same]
    exact e'
  · have back : At H' (sub (c' j') e) := by
      have : sub (c' j') e = c' i := by vec e'
      rw [this]
      exact o'.at hi
    obtain ⟨k, hk, ek⟩ := (o.all _).1 ((behind j' hj').2 back)
    have up := o.up j' j g hj
    have ki : k < i := o.lt hk (by vec ek up h)
    have := (ih k ki j' hj').1 (by vec ek)
    have : k = i := o'.inj hk hi (by vec this e')
    omega

/-- **The marks tell the neighbors.** -/
theorem matched {H H' : Cells} {v : Nat} {c c' : Nat → Place} (o : Ordered H v c)
    (o' : Ordered H' v c') {e : Place}
    (ahead : ∀ i, i < v → (At H (add (c i) e) ↔ At H' (add (c' i) e)))
    (behind : ∀ i, i < v → (At H (sub (c i) e) ↔ At H' (sub (c' i) e))) :
    ∀ i, i < v → ∀ j, j < v → (c j = add (c i) e ↔ c' j = add (c' i) e) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi j hj
    constructor
    · exact match_step o o' ahead behind hi (fun k hk j hj => ih k hk (by omega) j hj) hj
    · exact match_step o' o (fun i hi => (ahead i hi).symm) (fun i hi => (behind i hi).symm) hi
        (fun k hk j hj => (ih k hk (by omega) j hj).symm) hj

/-- The cell to the right of a cell has the next number. -/
theorem Ordered.next {H : Cells} {v : Nat} {c : Nat → Place} (o : Ordered H v c) {i j : Nat}
    (hi : i < v) (hj : j < v) (h : c j = add (c i) ⟨1, 0, 0⟩) : j = i + 1 := by
  have ij : i < j := o.lt hi (by vec h)
  rcases Nat.lt_or_ge (i + 1) j with l | g
  · have a := o.up i (i + 1) (by omega) (by omega)
    have b := o.up (i + 1) j l hj
    exfalso
    vec a b h
  · omega

/-- A shift by one cell in one of the six directions. -/
def Unit (e : Place) : Prop := e.x.natAbs + e.y.natAbs + e.z.natAbs = 1

theorem unit_cases {e : Place} (h : Unit e) :
    (e = ⟨1, 0, 0⟩ ∨ e = ⟨-1, 0, 0⟩) ∨ (e = ⟨0, 1, 0⟩ ∨ e = ⟨0, -1, 0⟩) ∨
      (e = ⟨0, 0, 1⟩ ∨ e = ⟨0, 0, -1⟩) := by
  unfold Unit at h
  rcases (by omega : e.x = 0 ∨ e.x = 1 ∨ e.x = -1) with a | a | a
  · rcases (by omega : e.y = 0 ∨ e.y = 1 ∨ e.y = -1) with b | b | b
    · rcases (by omega : e.z = 1 ∨ e.z = -1) with g | g
      · exact .inr (.inr (.inl (eq_iff.2 ⟨a, b, g⟩)))
      · exact .inr (.inr (.inr (eq_iff.2 ⟨a, b, g⟩)))
    · exact .inr (.inl (.inl (eq_iff.2 ⟨a, b, by show e.z = 0; omega⟩)))
    · exact .inr (.inl (.inr (eq_iff.2 ⟨a, b, by show e.z = 0; omega⟩)))
  · exact .inl (.inl (eq_iff.2 ⟨a, by show e.y = 0; omega, by show e.z = 0; omega⟩))
  · exact .inl (.inr (eq_iff.2 ⟨a, by show e.y = 0; omega, by show e.z = 0; omega⟩))

/-! ### One letter for each cell -/

open Classical in
/-- One if the statement holds, and zero if not. -/
noncomputable def flag (P : Prop) : Nat := if P then 1 else 0

theorem flag_le (P : Prop) : flag P ≤ 1 := by
  unfold flag
  split <;> omega

theorem flag_iff {P Q : Prop} (h : flag P = flag Q) : P ↔ Q := by
  unfold flag at h
  split at h <;> split at h <;> simp_all

open Classical in
/-- The color of a cell: zero for an empty cell, and `k + 1` for a cell of part `k`. -/
noncomputable def color (T : Nat → Cells) (q : Place) : Nat :=
  if h : ∃ k, At (T k) q then Classical.choose h + 1 else 0

/-- The letter of a cell: its color and five marks for its neighbors in the hollow. -/
noncomputable def letter (H : Cells) (T : Nat → Cells) (q : Place) : Nat :=
  2 * (2 * (2 * (2 * (2 * color T q + flag (At H (add q ⟨1, 0, 0⟩))) +
    flag (At H (add q ⟨0, 1, 0⟩))) + flag (At H (sub q ⟨0, 1, 0⟩))) +
    flag (At H (add q ⟨0, 0, 1⟩))) + flag (At H (sub q ⟨0, 0, 1⟩))

theorem digit {a b : Nat} {P Q : Prop} (h : 2 * a + flag P = 2 * b + flag Q) :
    a = b ∧ (P ↔ Q) := by
  have hp := flag_le P
  have hq := flag_le Q
  exact ⟨by omega, flag_iff (by omega)⟩

/-- Equal letters have equal parts. -/
theorem letter_eq {H H' : Cells} {T T' : Nat → Cells} {q q' : Place}
    (h : letter H T q = letter H' T' q') : color T q = color T' q' ∧
      (At H (add q ⟨1, 0, 0⟩) ↔ At H' (add q' ⟨1, 0, 0⟩)) ∧
      (At H (add q ⟨0, 1, 0⟩) ↔ At H' (add q' ⟨0, 1, 0⟩)) ∧
      (At H (sub q ⟨0, 1, 0⟩) ↔ At H' (sub q' ⟨0, 1, 0⟩)) ∧
      (At H (add q ⟨0, 0, 1⟩) ↔ At H' (add q' ⟨0, 0, 1⟩)) ∧
      (At H (sub q ⟨0, 0, 1⟩) ↔ At H' (sub q' ⟨0, 0, 1⟩)) := by
  obtain ⟨h5, e5⟩ := digit h
  obtain ⟨h4, e4⟩ := digit h5
  obtain ⟨h3, e3⟩ := digit h4
  obtain ⟨h2, e2⟩ := digit h3
  obtain ⟨h1, e1⟩ := digit h2
  exact ⟨h1, e1, e2, e3, e4, e5⟩

/-- A letter is below `32 * (p + 1)` when there are at most `p` parts. -/
theorem letter_lt {H : Cells} {T : Nat → Cells} {p : Nat} (few : ∀ k q, At (T k) q → k < p)
    (q : Place) : letter H T q < 32 * (p + 1) := by
  have c : color T q ≤ p := by
    unfold color
    split
    · rename_i h
      have := few _ _ (Classical.choose_spec h)
      omega
    · omega
  have a1 := flag_le (At H (add q ⟨1, 0, 0⟩))
  have a2 := flag_le (At H (add q ⟨0, 1, 0⟩))
  have a3 := flag_le (At H (sub q ⟨0, 1, 0⟩))
  have a4 := flag_le (At H (add q ⟨0, 0, 1⟩))
  have a5 := flag_le (At H (sub q ⟨0, 0, 1⟩))
  unfold letter
  omega

/-! ### A box at its start -/

/-- A hollow with parts in it. The hollow `H` has the cells `c 0, …, c (v - 1)`. Part `k` fills
the cells `T k`. Different parts share no cell, and each part is one connected piece. -/
structure Packed (H : Cells) (T : Nat → Cells) (v : Nat) (c : Nat → Place) : Prop where
  order : Ordered H v c
  inside : ∀ k q, At (T k) q → At H q
  sep : ∀ k l q, At (T k) q → At (T l) q → k = l
  whole : ∀ k a b, At (T k) a → At (T k) b → Path (T k) a b

/-- The two boxes have the same word of letters. -/
def SameWord (H : Cells) (T : Nat → Cells) (c : Nat → Place) (H' : Cells) (T' : Nat → Cells)
    (c' : Nat → Place) (v : Nat) : Prop :=
  ∀ i, i < v → letter H T (c i) = letter H' T' (c' i)

theorem color_eq {H : Cells} {T : Nat → Cells} {v : Nat} {c : Nat → Place} (b : Packed H T v c)
    {k : Nat} {q : Place} : color T q = k + 1 ↔ At (T k) q := by
  unfold color
  split
  · rename_i h
    have s := Classical.choose_spec h
    constructor
    · intro e
      have : Classical.choose h = k := by omega
      rw [this] at s
      exact s
    · intro hk
      rw [b.sep _ _ _ s hk]
  · rename_i h
    constructor
    · intro e
      omega
    · intro hk
      exact absurd ⟨k, hk⟩ h

section Word

variable {H H' : Cells} {T T' : Nat → Cells} {v : Nat} {c c' : Nat → Place}

theorem SameWord.symm (w : SameWord H T c H' T' c' v) : SameWord H' T' c' H T c v :=
  fun i hi => (w i hi).symm

/-- Cells with the same number belong to parts with the same number. -/
theorem same_part (b : Packed H T v c) (b' : Packed H' T' v c')
    (w : SameWord H T c H' T' c' v) {i : Nat} (hi : i < v) (k : Nat) :
    At (T k) (c i) ↔ At (T' k) (c' i) := by
  rw [← color_eq b, ← color_eq b', (letter_eq (w i hi)).1]

/-- Cells with the same numbers are neighbors in the same directions. -/
theorem same_steps (o : Ordered H v c) (o' : Ordered H' v c')
    (w : SameWord H T c H' T' c' v) {e : Place} (u : Unit e) {i j : Nat} (hi : i < v)
    (hj : j < v) (h : c j = add (c i) e) : c' j = add (c' i) e := by
  have right : ∀ i j, i < v → j < v → c j = add (c i) ⟨1, 0, 0⟩ →
      c' j = add (c' i) ⟨1, 0, 0⟩ := by
    intro i j hi hj h
    have a : At H (add (c i) ⟨1, 0, 0⟩) := by rw [← h]; exact o.at hj
    obtain ⟨k, hk, e⟩ := (o'.all _).1 ((letter_eq (w i hi)).2.1.1 a)
    rw [o.next hi hj h, ← o'.next hi hk e]
    exact e
  have up := matched o o' (fun i hi => (letter_eq (w i hi)).2.2.1)
    (fun i hi => (letter_eq (w i hi)).2.2.2.1)
  have high := matched o o' (fun i hi => (letter_eq (w i hi)).2.2.2.2.1)
    (fun i hi => (letter_eq (w i hi)).2.2.2.2.2)
  rcases unit_cases u with (h1 | h1) | (h1 | h1) | (h1 | h1) <;> subst h1
  · exact right i j hi hj h
  · have := right j i hj hi (by vec h)
    vec this
  · exact (up i hi j hj).1 h
  · have := (up j hj i hi).1 (by vec h)
    vec this
  · exact (high i hi j hj).1 h
  · have := (high j hj i hi).1 (by vec h)
    vec this

/-- The parts, shifted by `d` from the start, lie in the hollow and do not overlap. -/
def Shifted (H : Cells) (T : Nat → Cells) (d : Nat → Place) : Prop :=
  (∀ k q, At (T k) q → At H (add q (d k))) ∧
    ∀ k l q r, k ≠ l → At (T k) q → At (T l) r → add q (d k) ≠ add r (d l)

theorem join {a b m q e u : Place} (h1 : b = add a e) (h2 : m = add a u) (h3 : q = add b u) :
    q = add m e := by
  subst h1 h2 h3
  vec

/-- One part moves over the same numbers in both boxes. -/
theorem carried_part (b : Packed H T v c) (b' : Packed H' T' v c')
    (w : SameWord H T c H' T' c' v) (k : Nat) (d : Place)
    (fits : ∀ q, At (T k) q → At H (add q d)) :
    ∃ d' : Place, ∀ i j, i < v → j < v → At (T k) (c i) → c j = add (c i) d →
      c' j = add (c' i) d' := by
  by_cases h : ∃ i, i < v ∧ At (T k) (c i)
  · obtain ⟨i0, hi0, t0⟩ := h
    obtain ⟨j0, hj0, e0⟩ := (b.order.all _).1 (fits _ t0)
    refine ⟨sub (c' j0) (c' i0), ?_⟩
    have walk : ∀ q, Path (T k) (c i0) q → ∀ i j, i < v → j < v → c i = q → c j = add q d →
        c' j = add (c' i) (sub (c' j0) (c' i0)) := by
      intro q way
      induction way with
      | start _ =>
        intro i j hi hj ei ej
        have h1 := b.order.inj hi hi0 ei
        have h2 := b.order.inj hj hj0 (ej.trans e0.symm)
        subst h1 h2
        vec
      | @step m q way face _ ih =>
        intro i j hi hj ei ej
        have tm : At (T k) m := way.finish
        obtain ⟨i1, hi1, e1⟩ := (b.order.all _).1 (b.inside _ _ tm)
        obtain ⟨j1, hj1, f1⟩ := (b.order.all _).1 (fits _ tm)
        have past := ih i1 j1 hi1 hj1 e1 f1
        have u : Unit (sub q m) := face
        have s1 := same_steps b.order b'.order w u hi1 hi (by rw [e1, ei]; vec)
        have s2 := same_steps b.order b'.order w u hj1 hj (by rw [f1, ej]; vec)
        exact join past s1 s2
    intro i j hi hj ti ej
    exact walk _ (b.whole k _ _ t0 ti) i j hi hj rfl ej
  · exact ⟨⟨0, 0, 0⟩, fun i j hi _ ti => absurd ⟨i, hi, ti⟩ h⟩

/-- **An arrangement of one box is an arrangement of every box with the same word.** -/
theorem carried (b : Packed H T v c) (b' : Packed H' T' v c')
    (w : SameWord H T c H' T' c' v) {d : Nat → Place} (s : Shifted H T d) :
    ∃ d' : Nat → Place, Shifted H' T' d' ∧ ∀ k i j, i < v → j < v → At (T k) (c i) →
      c j = add (c i) (d k) → c' j = add (c' i) (d' k) := by
  have each := fun k => carried_part b b' w k (d k) (s.1 k)
  refine ⟨fun k => Classical.choose (each k), ⟨?_, ?_⟩, fun k => Classical.choose_spec (each k)⟩
  · intro k q hq
    obtain ⟨i, hi, e⟩ := (b'.order.all _).1 (b'.inside _ _ hq)
    subst e
    have t := (same_part b b' w hi k).2 hq
    obtain ⟨j, hj, f⟩ := (b.order.all _).1 (s.1 k _ t)
    have := Classical.choose_spec (each k) i j hi hj t f
    show At H' (add (c' i) (Classical.choose (each k)))
    rw [← this]
    exact b'.order.at hj
  · intro k l q r ne hq hr same
    obtain ⟨i, hi, e⟩ := (b'.order.all _).1 (b'.inside _ _ hq)
    obtain ⟨m, hm, g⟩ := (b'.order.all _).1 (b'.inside _ _ hr)
    subst e g
    have t := (same_part b b' w hi k).2 hq
    have t2 := (same_part b b' w hm l).2 hr
    obtain ⟨j, hj, f⟩ := (b.order.all _).1 (s.1 k _ t)
    obtain ⟨j2, hj2, f2⟩ := (b.order.all _).1 (s.1 l _ t2)
    have g1 := Classical.choose_spec (each k) i j hi hj t f
    have g2 := Classical.choose_spec (each l) m j2 hm hj2 t2 f2
    have : j = j2 := b'.order.inj hj hj2 (by rw [g1, g2]; exact same)
    subst this
    exact s.2 k l _ _ ne t t2 (f.symm.trans f2)

end Word

/-! ### The set of settings that a box shows -/

/-- The setting `x` can be reached from the start setting `x0`: there is a legal arrangement in
which visible part `i`, which has the number `s i`, is shifted from its start place to its
place for `x i`. -/
def Shows {n : Nat} (place : Fin n → Bool → Place) (H : Cells) (T : Nat → Cells)
    (s : Fin n → Nat) (x0 x : Fin n → Bool) : Prop :=
  ∃ d, Shifted H T d ∧ ∀ i, d (s i) = sub (place i (x i)) (place i (x0 i))

/-- The two places of every visible part are one step apart. -/
def OneStep {n : Nat} (place : Fin n → Bool → Place) : Prop :=
  ∀ i, Face (place i false) (place i true)

theorem abs_flip (a b : Int) : (a - b).natAbs = (b - a).natAbs := by omega

theorem OneStep.cases {n : Nat} {place : Fin n → Bool → Place} (o : OneStep place) (i : Fin n)
    (a b : Bool) : sub (place i a) (place i b) = ⟨0, 0, 0⟩ ∨
      Unit (sub (place i a) (place i b)) := by
  have h : ((place i true).x - (place i false).x).natAbs +
    ((place i true).y - (place i false).y).natAbs +
      ((place i true).z - (place i false).z).natAbs = 1 := o i
  cases a <;> cases b
  · left; vec
  · right
    show ((place i false).x - (place i true).x).natAbs +
      ((place i false).y - (place i true).y).natAbs +
        ((place i false).z - (place i true).z).natAbs = 1
    rw [abs_flip (place i false).x, abs_flip (place i false).y, abs_flip (place i false).z]
    exact h
  · right
    exact h
  · left; vec

/-- **The word, the numbers of the visible parts and the start setting tell the puzzle.** -/
theorem same_shows {n : Nat} {place : Fin n → Bool → Place} (o : OneStep place)
    {H H' : Cells} {T T' : Nat → Cells} {v : Nat} {c c' : Nat → Place} (b : Packed H T v c)
    (b' : Packed H' T' v c') (w : SameWord H T c H' T' c' v) {s : Fin n → Nat}
    (some : ∀ i, ∃ q, At (T (s i)) q) {x0 x : Fin n → Bool} (h : Shows place H T s x0 x) :
    Shows place H' T' s x0 x := by
  obtain ⟨d, sh, reads⟩ := h
  obtain ⟨d', sh', same⟩ := carried b b' w sh
  refine ⟨d', sh', fun i => ?_⟩
  obtain ⟨q, hq⟩ := some i
  obtain ⟨m, hm, e⟩ := (b.order.all _).1 (b.inside _ _ hq)
  subst e
  obtain ⟨j, hj, f⟩ := (b.order.all _).1 (sh.1 _ _ hq)
  have g := same (s i) m j hm hj hq f
  rw [reads i] at f
  rcases o.cases i (x i) (x0 i) with z | u
  · rw [z] at f ⊢
    have : j = m := b.order.inj hj hm (by vec f)
    subst this
    vec g
  · have g2 := same_steps b.order b'.order w u hm hj f
    vec g g2

/-! ### From a box of solids to its word -/

theorem shift_sub (a b e : Int) : a + e - (b + e) = a - b := by omega

theorem path_shift {C D : Cells} {e : Place} (h : ∀ q, At C q → At D (add q e)) {a b : Place}
    (w : Path C a b) : Path D (add a e) (add b e) := by
  induction w with
  | start ok => exact .start (h _ ok)
  | @step b c _ f ok ih =>
    refine .step ih ?_ (h _ ok)
    show (c.x + e.x - (b.x + e.x)).natAbs + (c.y + e.y - (b.y + e.y)).natAbs +
      (c.z + e.z - (b.z + e.z)).natAbs = 1
    rw [shift_sub, shift_sub, shift_sub]
    exact f

section Normal

variable {P : Type} {n : Nat} {room : Cells} {shape : P → Cells} {a0 : P → Place}
  {num : P → Nat}

/-- Legal arrangements, said with places as vectors. -/
theorem legal_at {a : P → Place} : Legal room shape a ↔
    (∀ s q, At (shape s) q → At room (add q (a s))) ∧
      ∀ s t q r, s ≠ t → At (shape s) q → At (shape t) r → add q (a s) ≠ add r (a t) := by
  constructor
  · intro h
    refine ⟨fun s q hq => h.1 s q.x q.y q.z hq, fun s t q r ne hq hr same => ?_⟩
    have e : sub (add q (a s)) (a s) = q := by vec
    have f : sub (add q (a s)) (a t) = r := by vec same
    have no := h.2 s t ne (add q (a s)).x (add q (a s)).y (add q (a s)).z
    have no : At (shape s) (sub (add q (a s)) (a s)) →
      ¬ At (shape t) (sub (add q (a s)) (a t)) := no
    rw [e, f] at no
    exact no hq hr
  · intro h
    refine ⟨fun s x y z hq => h.1 s ⟨x, y, z⟩ hq, fun s t ne x y z hq hr => ?_⟩
    exact h.2 s t (sub ⟨x, y, z⟩ (a s)) (sub ⟨x, y, z⟩ (a t)) ne hq hr (by vec)

/-- The cells that part number `k` fills at the start. -/
def tinted (shape : P → Cells) (a0 : P → Place) (num : P → Nat) (k : Nat) : Cells :=
  fun x y z => ∃ s, num s = k ∧ shape s (x - (a0 s).x) (y - (a0 s).y) (z - (a0 s).z)

theorem tinted_at {k : Nat} {q : Place} :
    At (tinted shape a0 num k) q ↔ ∃ s, num s = k ∧ At (shape s) (sub q (a0 s)) := Iff.rfl

theorem tinted_packed (l : Legal room shape a0) (whole : ∀ s, OnePiece (shape s))
    (inj : ∀ s t, num s = num t → s = t) {v : Nat} {c : Nat → Place} (o : Ordered room v c) :
    Packed room (tinted shape a0 num) v c where
  order := o
  inside := by
    intro k q h
    obtain ⟨s, _, h⟩ := tinted_at.1 h
    have := (legal_at.1 l).1 s _ h
    have e : add (sub q (a0 s)) (a0 s) = q := by vec
    rwa [e] at this
  sep := by
    intro k m q h g
    obtain ⟨s, e, h⟩ := tinted_at.1 h
    obtain ⟨t, f, g⟩ := tinted_at.1 g
    by_cases st : s = t
    · rw [← e, ← f, st]
    · exact absurd (by vec) ((legal_at.1 l).2 s t _ _ st h g)
  whole := by
    intro k a b h g
    obtain ⟨s, e, h⟩ := tinted_at.1 h
    obtain ⟨t, f, g⟩ := tinted_at.1 g
    have st : s = t := inj _ _ (e.trans f.symm)
    subst st
    have way := (whole s).2 (sub a (a0 s)) (sub b (a0 s)) h g
    have way := path_shift (D := tinted shape a0 num k) (e := a0 s) (fun q hq =>
      tinted_at.2 ⟨s, e, by
        have : sub (add q (a0 s)) (a0 s) = q := by vec
        rw [this]
        exact hq⟩) way
    have e1 : add (sub a (a0 s)) (a0 s) = a := by vec
    have e2 : add (sub b (a0 s)) (a0 s) = b := by vec
    rwa [e1, e2] at way

open Classical in
/-- The arrangements of the box are the shifts of its parts from the start. -/
theorem shown_iff {place : Fin n → Bool → Place} {shown : Fin n → P}
    (inj : ∀ s t, num s = num t → s = t) {x0 x : Fin n → Bool}
    (start : ∀ i, a0 (shown i) = place i (x0 i)) :
    (∃ a, Legal room shape a ∧ ∀ i, a (shown i) = place i (x i)) ↔
      Shows place room (tinted shape a0 num) (fun i => num (shown i)) x0 x := by
  constructor
  · rintro ⟨a, la, ra⟩
    have la := legal_at.1 la
    have each : ∀ k, ∃ d : Place, ∀ s, num s = k → d = sub (a s) (a0 s) := by
      intro k
      by_cases h : ∃ s, num s = k
      · obtain ⟨s, e⟩ := h
        exact ⟨sub (a s) (a0 s), fun t f => by rw [inj _ _ (e.trans f.symm)]⟩
      · exact ⟨⟨0, 0, 0⟩, fun s e => absurd ⟨s, e⟩ h⟩
    have hd := fun k => Classical.choose_spec (each k)
    refine ⟨fun k => Classical.choose (each k), ⟨fun k q h => ?_, fun k m q r ne h g same => ?_⟩,
      fun i => ?_⟩
    · obtain ⟨s, e, h⟩ := tinted_at.1 h
      have := la.1 s _ h
      have f : add q (Classical.choose (each k)) = add (sub q (a0 s)) (a s) := by
        rw [hd k s e]
        vec
      show At room (add q (Classical.choose (each k)))
      rw [f]
      exact this
    · obtain ⟨s, e, h⟩ := tinted_at.1 h
      obtain ⟨t, f, g⟩ := tinted_at.1 g
      have st : s ≠ t := by
        intro h
        subst h
        exact ne (e.symm.trans f)
      have same : add q (Classical.choose (each k)) = add r (Classical.choose (each m)) := same
      rw [hd k s e, hd m t f] at same
      exact la.2 s t _ _ st h g (by vec same)
    · show Classical.choose (each (num (shown i))) = _
      rw [hd _ (shown i) rfl, ra i, start i]
  · rintro ⟨d, sh, reads⟩
    refine ⟨fun s => add (a0 s) (d (num s)), legal_at.2 ⟨fun s q h => ?_,
      fun s t q r ne h g same => ?_⟩, fun i => ?_⟩
    · have t : At (tinted shape a0 num (num s)) (add q (a0 s)) := tinted_at.2 ⟨s, rfl, by
        have : sub (add q (a0 s)) (a0 s) = q := by vec
        rw [this]
        exact h⟩
      have := sh.1 _ _ t
      have e : add (add q (a0 s)) (d (num s)) = add q (add (a0 s) (d (num s))) := by vec
      rwa [e] at this
    · have t1 : At (tinted shape a0 num (num s)) (add q (a0 s)) := tinted_at.2 ⟨s, rfl, by
        have : sub (add q (a0 s)) (a0 s) = q := by vec
        rw [this]
        exact h⟩
      have t2 : At (tinted shape a0 num (num t)) (add r (a0 t)) := tinted_at.2 ⟨t, rfl, by
        have : sub (add r (a0 t)) (a0 t) = r := by vec
        rw [this]
        exact g⟩
      exact sh.2 _ _ _ _ (fun h => ne (inj _ _ h)) t1 t2 (by vec same)
    · show add (a0 (shown i)) (d (num (shown i))) = _
      rw [reads i, start i]
      vec

end Normal

/-! ### Numbers for the parts -/

open Classical in
theorem split_length {C : Type} (p : C → Prop) : ∀ l : List C,
    (l.filter fun c => decide (p c)).length + (l.filter fun c => decide (¬ p c)).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length p l
    by_cases h : p c
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h),
        List.length_cons, List.length_cons]
      omega

open Classical in
/-- A list that holds `n` different things has at least `n` entries. -/
theorem pigeon {A : Type} : ∀ (n : Nat) (f : Fin n → A) (l : List A),
    (∀ i j, f i = f j → i = j) → (∀ i, f i ∈ l) → n ≤ l.length
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, f, l, inj, mem => by
    have h1 := pigeon n (fun i => f i.succ) (l.filter fun c => decide (¬ c = f 0))
      (fun i j h => Fin.succ_inj.1 (inj _ _ h))
      (fun i => List.mem_filter.2 ⟨mem _, decide_eq_true fun h => Fin.succ_ne_zero i (inj _ _ h)⟩)
    have h2 := List.length_pos_of_mem
      (List.mem_filter.2 ⟨mem 0, decide_eq_true rfl⟩ : f 0 ∈ l.filter fun c => decide (c = f 0))
    have h3 := split_length (fun c => c = f 0) l
    omega

open Classical in
/-- The parts get numbers below `q`. The visible parts come first. There are at least as many
numbers as visible parts, and no more numbers than entries of the list. -/
theorem numbers {P : Type} {n : Nat} (shown : Fin n → P) (inj : ∀ i j, shown i = shown j → i = j)
    (l : List P) (all : ∀ s, s ∈ l) : ∃ (num : P → Nat) (q : Nat),
      (∀ s t, num s = num t → s = t) ∧ (∀ i, num (shown i) = i.val) ∧ (∀ s, num s < q) ∧
        n ≤ q ∧ q ≤ l.length := by
  let seen : P → Prop := fun s => ∃ i, shown i = s
  let rest := l.filter fun s => decide (¬ seen s)
  have each : ∀ s, ∃ k, (∃ i : Fin n, shown i = s ∧ k = i.val) ∨
      (¬ seen s ∧ ∃ j, rest.get? j = some s ∧ k = n + j) := by
    intro s
    by_cases h : seen s
    · obtain ⟨i, e⟩ := h
      exact ⟨i.val, .inl ⟨i, e, rfl⟩⟩
    · obtain ⟨j, e⟩ := List.mem_iff_get?.1
        (List.mem_filter.2 ⟨all s, decide_eq_true h⟩ : s ∈ rest)
      exact ⟨n + j, .inr ⟨h, j, e, rfl⟩⟩
  have spec := fun s => Classical.choose_spec (each s)
  have len := split_length seen l
  have many := pigeon n shown (l.filter fun s => decide (seen s)) inj
    (fun i => List.mem_filter.2 ⟨all _, decide_eq_true ⟨i, rfl⟩⟩)
  refine ⟨fun s => Classical.choose (each s), n + rest.length, fun s t h => ?_, fun i => ?_,
    fun s => ?_, Nat.le_add_right _ _, by show n + (l.filter _).length ≤ _; omega⟩
  · have h : Classical.choose (each s) = Classical.choose (each t) := h
    rcases spec s with ⟨i, e, k⟩ | ⟨_, j, e, k⟩ <;> rcases spec t with ⟨i', e', k'⟩ | ⟨_, j', e', k'⟩
    · have : i = i' := Fin.ext (by omega)
      rw [← e, ← e', this]
    · have := i.isLt
      omega
    · have := i'.isLt
      omega
    · have : j = j' := by omega
      rw [this, e'] at e
      exact (Option.some.inj e).symm
  · rcases spec (shown i) with ⟨j, e, k⟩ | ⟨no, _⟩
    · show Classical.choose (each (shown i)) = i.val
      rw [k, inj _ _ e]
    · exact absurd ⟨i, rfl⟩ no
  · show Classical.choose (each s) < _
    rcases spec s with ⟨i, _, k⟩ | ⟨_, j, e, k⟩
    · have := i.isLt
      omega
    · have := (List.get?_eq_some.1 e).1
      omega

open Classical in
/-- Every part fills a cell of its own, so there are no more parts than cells. -/
theorem few_parts {P : Type} {room : Cells} {shape : P → Cells} {a0 : P → Place}
    (l : Legal room shape a0) (whole : ∀ s, OnePiece (shape s)) {cells : List Place}
    (all : ∀ q, At room q → q ∈ cells) :
    ∃ parts : List P, (∀ s, s ∈ parts) ∧ parts.length ≤ cells.length := by
  let owner : Place → Option P := fun q =>
    if h : ∃ s, At (shape s) (sub q (a0 s)) then some (Classical.choose h) else none
  refine ⟨cells.filterMap owner, fun s => ?_, List.length_filterMap_le _ _⟩
  obtain ⟨x, y, z, hq⟩ := (whole s).1
  have hq : At (shape s) ⟨x, y, z⟩ := hq
  have l := legal_at.1 l
  refine List.mem_filterMap.2 ⟨add ⟨x, y, z⟩ (a0 s), all _ (l.1 s _ hq), ?_⟩
  have back : sub (add ⟨x, y, z⟩ (a0 s)) (a0 s) = ⟨x, y, z⟩ := by vec
  have h : ∃ t, At (shape t) (sub (add ⟨x, y, z⟩ (a0 s)) (a0 t)) := ⟨s, by rw [back]; exact hq⟩
  show (if h : ∃ t, At (shape t) (sub (add ⟨x, y, z⟩ (a0 s)) (a0 t)) then
    some (Classical.choose h) else none) = some s
  rw [dif_pos h]
  by_cases e : Classical.choose h = s
  · rw [e]
  · exact absurd (by vec) (l.2 _ s _ _ e (Classical.choose_spec h) hq)

/-! ### Words -/

theorem length_bind {A B : Type} {f : A → List B} {n : Nat} : ∀ l : List A,
    (∀ a, (f a).length = n) → (l.bind f).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.bind_cons, List.length_append, h, length_bind l h, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- All lists of `k` entries from the list `all`. -/
def wordsOf {A : Type} (all : List A) : Nat → List (List A)
  | 0 => [[]]
  | k + 1 => (wordsOf all k).bind fun l => all.map fun a => a :: l

theorem wordsOf_length {A : Type} (all : List A) : ∀ k, (wordsOf all k).length = all.length ^ k
  | 0 => rfl
  | k + 1 => by
    have h := length_bind (f := fun l : List A => all.map fun a => a :: l) (n := all.length)
      (wordsOf all k) fun l => List.length_map _ _
    rw [wordsOf, h, wordsOf_length all k, Nat.pow_succ]

theorem mem_wordsOf {A : Type} {all : List A} : ∀ l : List A, (∀ a, a ∈ l → a ∈ all) →
    l ∈ wordsOf all l.length
  | [], _ => List.mem_cons_self _ _
  | a :: l, h => List.mem_bind.2 ⟨l, mem_wordsOf l fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.mem_map.2 ⟨a, h a (List.mem_cons_self _ _), rfl⟩⟩

/-- The word of a packed hollow: the letters of its cells in their order. -/
noncomputable def word (H : Cells) (T : Nat → Cells) (v : Nat) (c : Nat → Place) : List Nat :=
  (List.range v).map fun i => letter H T (c i)

theorem word_length (H : Cells) (T : Nat → Cells) (v : Nat) (c : Nat → Place) :
    (word H T v c).length = v := by
  rw [word, List.length_map, List.length_range]

theorem word_same {H H' : Cells} {T T' : Nat → Cells} {v v' : Nat} {c c' : Nat → Place}
    (h : word H T v c = word H' T' v' c') : v = v' ∧ SameWord H T c H' T' c' v := by
  have e : v = v' := by rw [← word_length H T v c, h, word_length]
  subst e
  refine ⟨rfl, fun i hi => ?_⟩
  exact List.map_inj_left.1 h i (List.mem_range.2 hi)

theorem word_mem {H : Cells} {T : Nat → Cells} {v p m : Nat} {c : Nat → Place}
    (few : ∀ k q, At (T k) q → k < p) (le : p + 1 ≤ m) :
    word H T v c ∈ wordsOf (List.range (32 * m)) v := by
  have h := mem_wordsOf (all := List.range (32 * m)) (word H T v c) (by
    intro a ha
    obtain ⟨i, _, e⟩ := List.mem_map.1 ha
    have := letter_lt (H := H) few (c i)
    rw [List.mem_range, ← e]
    omega)
  rwa [word_length] at h

/-- The set `R` belongs to the word `w`: some packed hollow with this word shows it. The start
setting is `x0`, and the visible part `i` has the number `s i`. -/
def Spelled {n : Nat} (place : Fin n → Bool → Place) (s : Fin n → Nat) (x0 : Fin n → Bool)
    (w : List Nat) (R : (Fin n → Bool) → Prop) : Prop :=
  ∃ H T v c, Packed H T v c ∧ w = word H T v c ∧ (∀ i, ∃ q, At (T (s i)) q) ∧
    ∀ x, R x ↔ Shows place H T s x0 x

/-- **One word, one puzzle.** -/
theorem spelled_once {n : Nat} {place : Fin n → Bool → Place} (o : OneStep place)
    {s : Fin n → Nat} {x0 : Fin n → Bool} {w : List Nat} {R R' : (Fin n → Bool) → Prop}
    (h : Spelled place s x0 w R) (h' : Spelled place s x0 w R') (x : Fin n → Bool) :
    R x ↔ R' x := by
  obtain ⟨H, T, v, c, b, e, some, r⟩ := h
  obtain ⟨H', T', v', c', b', e', some', r'⟩ := h'
  obtain ⟨ev, same⟩ := word_same (e.symm.trans e')
  subst ev
  rw [r, r']
  exact ⟨same_shows o b b' same some, same_shows o b' b same.symm some'⟩

end BigBoxes
