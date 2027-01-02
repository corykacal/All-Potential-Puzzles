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
  | `(tactic| vec) => `(tactic| (simp only [eq_iff, add, sub, Lex] <;> omega))
  | `(tactic| vec $h $hs*) =>
    `(tactic| (simp only [eq_iff, add, sub, Lex] at $h $hs* ⊢ <;> omega))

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
  32 * color T q + 16 * flag (At H (add q ⟨1, 0, 0⟩)) +
    8 * flag (At H (add q ⟨0, 1, 0⟩)) + 4 * flag (At H (sub q ⟨0, 1, 0⟩)) +
    2 * flag (At H (add q ⟨0, 0, 1⟩)) + flag (At H (sub q ⟨0, 0, 1⟩))

/-- Equal letters have equal parts. -/
theorem letter_eq {H H' : Cells} {T T' : Nat → Cells} {q q' : Place}
    (h : letter H T q = letter H' T' q') : color T q = color T' q' ∧
      (At H (add q ⟨1, 0, 0⟩) ↔ At H' (add q' ⟨1, 0, 0⟩)) ∧
      (At H (add q ⟨0, 1, 0⟩) ↔ At H' (add q' ⟨0, 1, 0⟩)) ∧
      (At H (sub q ⟨0, 1, 0⟩) ↔ At H' (sub q' ⟨0, 1, 0⟩)) ∧
      (At H (add q ⟨0, 0, 1⟩) ↔ At H' (add q' ⟨0, 0, 1⟩)) ∧
      (At H (sub q ⟨0, 0, 1⟩) ↔ At H' (sub q' ⟨0, 0, 1⟩)) := by
  unfold letter at h
  have a1 := flag_le (At H (add q ⟨1, 0, 0⟩))
  have a2 := flag_le (At H (add q ⟨0, 1, 0⟩))
  have a3 := flag_le (At H (sub q ⟨0, 1, 0⟩))
  have a4 := flag_le (At H (add q ⟨0, 0, 1⟩))
  have a5 := flag_le (At H (sub q ⟨0, 0, 1⟩))
  have b1 := flag_le (At H' (add q' ⟨1, 0, 0⟩))
  have b2 := flag_le (At H' (add q' ⟨0, 1, 0⟩))
  have b3 := flag_le (At H' (sub q' ⟨0, 1, 0⟩))
  have b4 := flag_le (At H' (add q' ⟨0, 0, 1⟩))
  have b5 := flag_le (At H' (sub q' ⟨0, 0, 1⟩))
  exact ⟨by omega, flag_iff (by omega), flag_iff (by omega), flag_iff (by omega),
    flag_iff (by omega), flag_iff (by omega)⟩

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
      | @step m q way face ok ih =>
        intro i j hi hj ei ej
        have tm : At (T k) m := way.finish
        obtain ⟨i1, hi1, e1⟩ := (b.order.all _).1 (b.inside _ _ tm)
        obtain ⟨j1, hj1, f1⟩ := (b.order.all _).1 (fits _ tm)
        have past := ih i1 j1 hi1 hj1 e1 f1
        have u : Unit (sub q m) := face
        have s1 := same_steps b.order b'.order w u hi1 hi (by vec e1 ei)
        have s2 := same_steps b.order b'.order w u hj1 hj (by vec f1 ej)
        vec past s1 s2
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

theorem OneStep.cases {n : Nat} {place : Fin n → Bool → Place} (o : OneStep place) (i : Fin n)
    (a b : Bool) : sub (place i a) (place i b) = ⟨0, 0, 0⟩ ∨
      Unit (sub (place i a) (place i b)) := by
  have h := o i
  unfold Face at h
  cases a <;> cases b
  · left; vec
  · right; show _ = 1; simp only [sub]; omega
  · right; show _ = 1; simp only [sub]; omega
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

end BigBoxes
