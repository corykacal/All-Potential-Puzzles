/-!
How many switches and how many rules no puzzle box can do without.

Prepend `UniversalPuzzle.lean`.

A puzzle box has switches. They are set once, and from then on the box is one puzzle. The box of
`one_box` in `UniversalPuzzle.lean` has N² switches and plays every puzzle with N positions whose
moves can be undone. This file says how small such a box can be, and how small a machine for a
single puzzle can be.

What a puzzle player should take away. A box for all puzzles on N positions needs one switch for
every pair of positions, and that is also enough. Five positions need exactly 10 switches. A box for
M chosen puzzles needs just enough switches to give every puzzle its own setting. And some puzzles
need an enormous machine, however cleverly its hidden pieces are arranged.

What is proved about switches:

* `least_switches`. Let N be at least 1. A box with n two-position switches that plays every puzzle
  on N positions whose moves can be undone exists if and only if n is at least N (N - 1) / 2.
* `pair_box` is the box, for N at least 1. Besides its N (N - 1) / 2 switches it has 12 N² + 28 N +
  10 pieces and 28 N² + 66 N + 17 rules that name at most three pieces each. Every setting of its
  switches is a puzzle, and every puzzle has exactly one setting.
* `switches_needed` is the lower bound. It holds for any machine at all, with any legal states and
  any reading, even a reading that is changed together with the setting. It only needs that each
  setting comes with one reading. `settings_needed` says the same for dials or any other way to set
  up a box: there must be at least 2^(N (N - 1) / 2) settings.
* `switches_for_collection`. A box with n switches that plays M given different puzzles on the same
  positions, each with moves that can be undone, exists if and only if M is at most 2^n.

What is proved about rules. Here a puzzle is a set of allowed positions of n visible two-position
pieces. Hidden pieces may help. A rule names at most three pieces, unless it is said otherwise.

* `sets_need_rules`. If m rules and K hidden pieces are enough for every set, and there is at least
  one piece, then 2^(2^n) is at most (2 (n + K) + 1)^(3 m). So if 2 (n + K) + 1 is at most 2^b, at
  least 2^n / (3 b) rules are needed (`sets_need_rules_digits`). Without any piece the bound fails:
  for n = K = 0 one rule serves both sets, but 2 is not at most 1 (`piece_needed`).
* `few_hidden`. More than three hidden pieces for every rule are never needed.
* `some_set_needs_many_rules`. For every n from 1 on, some set needs more than 2^n / (3 n) rules,
  with any collection of hidden pieces. For n = 30 that is more than 11 million rules.
* `some_set_needs_heavy_rules`. Long rules do not make the rules shorter in total. If rules of any
  length are allowed, and every rule counts one plus the number of pieces that it names, then some
  set needs rules that count more than 2^n / (n + 2) together.
* `every_set`. Every set has a machine with exactly 6 · 2^t - 3 hidden pieces and at most 2^n + 6 ·
  2^t rules, where t is a third of n, rounded up. If the set is not empty, the machine is the puzzle
  of the set in the sense of `Plays`: one visible piece moves at a time, the position stays in the
  set, and the hidden pieces never block a move.
* `third_root`. For n = 3 t with t at least 1, the number of hidden pieces that the worst set needs
  is at least (2^t - 1) / 2 - 3 t and at most 6 · 2^t - 3, however many rules are used.
* `puzzles_need_rules`, `some_puzzle_needs_many_rules` and `puzzles_need_pieces` treat puzzles on N
  positions with any kind of move, played by k pieces with a fixed reading. If 2 k + 1 is at most
  2^b, then some puzzle needs at least N (N - 1) / 2 / (3 b) rules. For 1000 positions and up to a
  million pieces that is more than 7900 rules. And N (N - 1) / 2 is at most (2 k + 1)^3.

How the proofs work. Two positions are joined by a move exactly when some play from one to the other
changes the reading once. So a machine is only one puzzle (`one_puzzle`), and different puzzles need
different settings. There are 2^(N (N - 1) / 2) puzzles, because every pair of positions is joined
or not. The bounds for rules count in the same way. A list of m rules is a word with 3 m letters,
and every letter is empty or names a piece and one of its two positions. So there are few lists of
rules and many puzzles. This is the classical counting argument of Shannon for circuits (The
synthesis of two-terminal switching circuits, Bell System Technical Journal 28, 1949). The machine
for an arbitrary set reads the visible pieces with three trees of hidden pieces, one for each third,
and has one more rule for every position outside the set. A tree lights the branch of the position
that it reads. During a move both branches are lit, and afterwards the hidden pieces of the old
branch are switched off one at a time.

What is not covered. The counting shows that hard puzzles exist and does not name one. Between 2^n /
(3 n) and about 2^n rules there is a gap. It closes up to a constant factor with the circuits of
Lupanov (1958), about 2^n / n gates for every set, written as rules as in `small_machine`; this is
not done here. The number of rules, unlike their total length, can be much smaller when rules may be
long: about the square root of 2^n is enough and needed (Krapivin, Przybocki, Subercaseaux, The CNF
Encoding Complexity of Boolean Functions, arXiv 2611.05614, Lemma 34 and Proposition 36). The bounds
for switches and for puzzles on N positions need a reading that does not depend on the puzzle. If a
new reading may be chosen for every puzzle while the setting stays, they do not apply. That case is
treated in `FreeLabels.lean`: then a box with n switches exists exactly when N is at most 2^n.
-/

namespace SwitchCount

open UniversalPuzzle

variable {I J K P S V : Type}

/-! ### Counting -/

/-- Every entry of a list passes a test or fails it. -/
theorem split_length {C : Type} (p : C → Bool) : ∀ l : List C,
    (l.filter p).length + (l.filter fun c => !p c).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length p l
    cases h : p c
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp),
        List.length_cons, List.length_cons]
      omega

/-- The word that starts with the letter `b` and goes on with the word `x`. -/
def start {a : Nat} (b : Bool) (x : Fin a → Bool) : Fin (a + 1) → Bool := Fin.cases b x

theorem start_zero {a : Nat} (b : Bool) (x : Fin a → Bool) : start b x 0 = b := rfl

theorem start_succ {a : Nat} (b : Bool) (x : Fin a → Bool) (i : Fin a) :
    start b x i.succ = x i := rfl

open Classical in
/-- **Words need names.** There are `2 ^ a` words of `a` letters, each letter on or off. If
different words have different names, then a list with all the names has at least `2 ^ a`
entries. -/
theorem names_needed : ∀ (a : Nat) {C : Type} (f : (Fin a → Bool) → C) (all : List C),
    (∀ x y, f x = f y → x = y) → (∀ x, f x ∈ all) → 2 ^ a ≤ all.length
  | 0, _, f, all, _, mem => by
    have h := mem fun k => k.elim0
    cases all with
    | nil => exact absurd h (List.not_mem_nil _)
    | cons c l => rw [List.length_cons]; exact Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, C, f, all, inj, mem => by
    have tail : ∀ (b : Bool) (x y : Fin a → Bool), start b x = start b y → x = y := by
      intro b x y h
      funext i
      exact congrFun h i.succ
    have head : ∀ x y : Fin a → Bool, start true x ≠ start false y := by
      intro x y h
      exact Bool.noConfusion (congrFun h 0)
    let p : C → Bool := fun c => decide (∃ x, f (start true x) = c)
    have h1 := names_needed a (fun x => f (start true x)) (all.filter p)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, decide_eq_true ⟨x, rfl⟩⟩)
    have h2 := names_needed a (fun x => f (start false x)) (all.filter fun c => !p c)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, by
        have no : ¬ ∃ y, f (start true y) = f (start false x) :=
          fun ⟨y, h⟩ => head y x (inj _ _ h)
        show (!decide (∃ y, f (start true y) = f (start false x))) = true
        rw [decide_eq_false no]
        rfl⟩)
    have h3 := split_length p all
    rw [Nat.pow_succ]
    omega

open Classical in
/-- All settings of the switches in a list. Every other switch is off. -/
noncomputable def settings : List S → List (S → Bool)
  | [] => [fun _ => false]
  | a :: l => (settings l).map (fun f s => if s = a then false else f s) ++
      (settings l).map (fun f s => if s = a then true else f s)

theorem settings_length : ∀ l : List S, (settings l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    simp only [settings, List.length_append, List.length_map, List.length_cons, settings_length l,
      Nat.pow_succ]
    omega

open Classical in
/-- A setting is in the list when it only turns on switches of the list. -/
theorem mem_settings : ∀ (l : List S) (f : S → Bool), (∀ s, f s = true → s ∈ l) → f ∈ settings l
  | [], f, h => by
    have e : f = fun _ => false := by
      funext s
      cases hs : f s with
      | false => rfl
      | true => exact absurd (h s hs) (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | a :: l, f, h => by
    have ih := mem_settings l (fun s => if s = a then false else f s) (by
      intro s hs
      have hs' : (if s = a then false else f s) = true := hs
      by_cases e : s = a
      · rw [if_pos e] at hs'
        exact Bool.noConfusion hs'
      · rw [if_neg e] at hs'
        exact (List.mem_cons.1 (h s hs')).resolve_left e)
    refine List.mem_append.2 ?_
    cases ha : f a with
    | false =>
      refine Or.inl (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]
    | true =>
      refine Or.inr (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]

/-- **Switches are needed for words.** If different words of `a` letters have different settings of
the switches, then there are at least `a` switches. -/
theorem switches_for_words [Listed S] {a : Nat} (f : (Fin a → Bool) → S → Bool)
    (inj : ∀ x y, f x = f y → x = y) : a ≤ size S := by
  have h := names_needed a f (settings Listed.all) inj
    (fun x => mem_settings _ _ fun s _ => Listed.complete s)
  rw [settings_length] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

/-- The positions `0` to `n - 1`. -/
instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

/-- **The counting lemma.** If there is an injection from the words of `a` letters to the words of
`b` letters, then `a` is at most `b`. -/
theorem injection_bound {a b : Nat} (f : (Fin a → Bool) → Fin b → Bool)
    (inj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  have h := switches_for_words f inj
  rw [size_fin] at h
  exact h

/-- The position of `n` pieces that belongs to the number `k`, written with binary digits. -/
def bits (n : Nat) (k : Fin (2 ^ n)) : Fin n → Bool := fun i => k.val.testBit i.val

theorem bits_inj (n : Nat) {j k : Fin (2 ^ n)} (h : bits n j = bits n k) : j = k := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k.isLt le)]

/-! ### One number for every pair of positions -/

/-- The number of pairs of different numbers below `N`. -/
def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

theorem pairs_double : ∀ N : Nat, 2 * pairs N = N * (N - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := pairs_double (n + 1)
    have e1 : pairs (n + 2) = pairs (n + 1) + (n + 1) := rfl
    have e2 : n + 1 - 1 = n := rfl
    have e3 : n + 2 - 1 = n + 1 := rfl
    rw [e2] at ih
    rw [e1, e3, Nat.mul_add, ih, Nat.mul_comm (n + 1) n, ← Nat.add_mul]

theorem pairs_eq (N : Nat) : pairs N = N * (N - 1) / 2 := by
  have h := pairs_double N
  omega

theorem pairs_step {a b : Nat} (h : a < b) : pairs a + a ≤ pairs b := by
  induction b with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ b ih =>
    show pairs a + a ≤ pairs b + b
    by_cases e : a = b
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega)
      omega

/-- The number of the switch between the positions `p` and `q`. The pairs are counted row by row:
first {0, 1}, then {0, 2} and {1, 2}, then {0, 3}, {1, 3} and {2, 3}, and so on. -/
def number (p q : Nat) : Nat := if p < q then pairs q + p else pairs p + q

theorem number_comm (p q : Nat) : number p q = number q p := by
  unfold number
  by_cases h : p < q
  · rw [if_pos h, if_neg (by omega)]
  · by_cases h' : q < p
    · rw [if_neg h, if_pos h']
    · have e : p = q := by omega
      rw [e]

theorem number_of_lt {p q : Nat} (h : p < q) : number p q = pairs q + p := if_pos h

theorem number_lt {p q N : Nat} (ne : p ≠ q) (hp : p < N) (hq : q < N) : number p q < pairs N := by
  by_cases h : p < q
  · rw [number_of_lt h]
    have := pairs_step hq
    omega
  · rw [number_comm, number_of_lt (by omega : q < p)]
    have := pairs_step hp
    omega

theorem number_row {p q p' q' : Nat} (h : p < q) (h' : p' < q')
    (e : pairs q + p = pairs q' + p') : p = p' ∧ q = q' := by
  by_cases a : q < q'
  · have := pairs_step a
    omega
  · by_cases b : q' < q
    · have := pairs_step b
      omega
    · have c : q = q' := by omega
      rw [c] at e
      exact ⟨by omega, c⟩

/-- Different pairs have different numbers. -/
theorem number_inj {p q p' q' : Nat} (ne : p ≠ q) (ne' : p' ≠ q')
    (e : number p q = number p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  by_cases h : p < q
  · by_cases h' : p' < q'
    · rw [number_of_lt h, number_of_lt h'] at e
      exact Or.inl (number_row h h' e)
    · rw [number_of_lt h, number_comm p' q', number_of_lt (by omega : q' < p')] at e
      exact Or.inr (number_row h (by omega) e)
  · by_cases h' : p' < q'
    · rw [number_comm p q, number_of_lt (by omega : q < p), number_of_lt h'] at e
      exact Or.inr (number_row (by omega) h' e).symm
    · rw [number_comm p q, number_comm p' q', number_of_lt (by omega : q < p),
        number_of_lt (by omega : q' < p')] at e
      exact Or.inl (number_row (by omega) (by omega) e).symm

/-- Every number below `pairs N` belongs to a pair of positions. -/
theorem number_onto : ∀ (N k : Nat), k < pairs N → ∃ p q, p < q ∧ q < N ∧ number p q = k
  | 0, k, h => absurd h (Nat.not_lt_zero _)
  | N + 1, k, h => by
    by_cases a : k < pairs N
    · obtain ⟨p, q, h1, h2, h3⟩ := number_onto N k a
      exact ⟨p, q, h1, Nat.lt_succ_of_lt h2, h3⟩
    · have b : k < pairs N + N := h
      refine ⟨k - pairs N, N, by omega, Nat.lt_succ_self N, ?_⟩
      rw [number_of_lt (by omega)]
      omega

/-! ### The puzzle that a setting describes -/

/-- The position of switch number `k`. A number without a switch counts as off. -/
def isOn {n : Nat} (σ : Fin n → Bool) (k : Nat) : Bool := if h : k < n then σ ⟨k, h⟩ else false

/-- The puzzle on the positions `0` to `N - 1` in which two positions are joined by a move when
their switch is on. -/
def wired (N : Nat) {n : Nat} (σ : Fin n → Bool) : Puzzle (Fin N) where
  move p q := p ≠ q ∧ isOn σ (number p q) = true
  changes _ h := h.1 rfl

theorem wired_undoable (N : Nat) {n : Nat} (σ : Fin n → Bool) : (wired N σ).Undoable := by
  intro p q h
  refine ⟨fun e => h.1 e.symm, ?_⟩
  rw [number_comm]
  exact h.2

/-- Two puzzles with the same moves are the same puzzle. -/
theorem same_puzzle {Z Y : Puzzle P} (h : ∀ p q, Z.move p q ↔ Y.move p q) : Z = Y := by
  cases Z with
  | mk a ha =>
    cases Y with
    | mk b hb =>
      have e : a = b := funext fun p => funext fun q => propext (h p q)
      subst e
      rfl

open Classical in
/-- Every puzzle whose moves can be undone is described by a setting, as soon as every pair of
positions has a switch. -/
theorem wired_all {N n : Nat} (hn : pairs N ≤ n) (Z : Puzzle (Fin N)) (undo : Z.Undoable) :
    ∃ σ : Fin n → Bool, Z = wired N σ := by
  refine ⟨fun k => decide (∃ p q : Fin N, Z.move p q ∧ number p q = k.val), same_puzzle ?_⟩
  intro p q
  have differ : ∀ {p q : Fin N}, p ≠ q → p.val ≠ q.val := fun h e => h (Fin.ext e)
  constructor
  · intro h
    have ne : p ≠ q := fun e => Z.changes q (e ▸ h)
    have lt := Nat.lt_of_lt_of_le (number_lt (differ ne) p.isLt q.isLt) hn
    refine ⟨ne, ?_⟩
    unfold isOn
    rw [dif_pos lt]
    exact decide_eq_true ⟨p, q, h, rfl⟩
  · intro ⟨ne, h⟩
    unfold isOn at h
    by_cases lt : number p q < n
    · rw [dif_pos lt] at h
      obtain ⟨p', q', h', e⟩ := of_decide_eq_true h
      have ne' : p' ≠ q' := fun e => Z.changes q' (e ▸ h')
      rcases number_inj (differ ne') (differ ne) e with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← Fin.ext a, ← Fin.ext b]; exact h'
      · rw [← Fin.ext a, ← Fin.ext b]; exact undo _ _ h'
    · rw [dif_neg lt] at h
      exact Bool.noConfusion h

/-- With exactly one switch for every pair, different settings describe different puzzles. -/
theorem wired_inj {N n : Nat} (hn : n ≤ pairs N) {σ τ : Fin n → Bool}
    (h : wired N σ = wired N τ) : σ = τ := by
  funext k
  obtain ⟨p, q, pq, qN, e⟩ := number_onto N k.val (Nat.lt_of_lt_of_le k.isLt hn)
  have read : ∀ ρ : Fin n → Bool,
      (wired N ρ).move ⟨p, Nat.lt_trans pq qN⟩ ⟨q, qN⟩ ↔ ρ k = true := by
    intro ρ
    have on : isOn ρ (number p q) = ρ k := by
      unfold isOn
      rw [e, dif_pos k.isLt]
    constructor
    · intro m
      exact on.symm.trans m.2
    · intro m
      refine ⟨fun c => ?_, on.trans m⟩
      have := congrArg Fin.val c
      exact absurd this (Nat.ne_of_lt pq)
  have same : σ k = true ↔ τ k = true := by rw [← read σ, ← read τ, h]
  cases a : σ k <;> cases b : τ k <;> rw [a, b] at same <;> simp at same ⊢

/-! ### A machine is only one puzzle -/

/-- Two puzzles that are played by the same legal states with the same reading are the same
puzzle. The reason is that two positions are joined by a move exactly when some play from one to
the other changes the reading once. -/
theorem one_puzzle {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z Y : Puzzle P} {d e : Nat}
    (T : Plays L read Z d) (U : Plays L read Y e) : Z = Y := by
  have go : ∀ {Z Y : Puzzle P} {d e : Nat}, Plays L read Z d → Plays L read Y e →
      ∀ p q, Z.move p q → Y.move p q := by
    intro Z Y d e T U p q h
    obtain ⟨s, ls, rs⟩ := T.shows p
    obtain ⟨t, lt, rt⟩ := T.shows q
    have route : Z.Route (read s) 1 (read t) := by
      rw [rs, rt]
      exact .move .stay h
    have back := (U.same 1 s t ls lt).1 ((T.same 1 s t ls lt).2 route)
    rw [rs, rt] at back
    cases back with
    | move r h =>
      cases r with
      | stay => exact h
  exact same_puzzle fun p q => ⟨go T U p q, go U T p q⟩

/-! ### The lower bound -/

/-- **Settings are needed for puzzles.** Take a box that can be set up in several ways. Each way
`c` may have its own pieces, its own legal states and its own reading. If every puzzle on `N`
positions whose moves can be undone is played in one of these ways, then there are at least
`2 ^ (N (N - 1) / 2)` ways. -/
theorem settings_needed (N : Nat) {C : Type} {I : C → Type} (L : (c : C) → (I c → Bool) → Prop)
    (read : (c : C) → (I c → Bool) → Fin N) (all : List C) (complete : ∀ c, c ∈ all)
    (plays : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ c d, Plays (L c) (read c) Z d) :
    2 ^ (N * (N - 1) / 2) ≤ all.length := by
  rw [← pairs_eq]
  have pick : ∀ x : Fin (pairs N) → Bool, ∃ c d, Plays (L c) (read c) (wired N x) d :=
    fun x => plays _ (wired_undoable N x)
  refine names_needed (pairs N) (fun x => Classical.choose (pick x)) all ?_ fun x => complete _
  intro x y e
  obtain ⟨d1, h1⟩ := Classical.choose_spec (pick x)
  obtain ⟨d2, h2⟩ := Classical.choose_spec (pick y)
  have e' : Classical.choose (pick x) = Classical.choose (pick y) := e
  rw [e'] at h1
  exact wired_inj (Nat.le_refl _) (one_puzzle h1 h2)

/-- **The switches that no box can do without.** Take any machine with switches, any legal states
for each setting of the switches, and any reading, which may even depend on the setting. If every
puzzle on `N` positions whose moves can be undone is played with some setting, then the machine has
at least `N (N - 1) / 2` switches. -/
theorem switches_needed (N : Nat) [Listed S] (L : (S → Bool) → (I → Bool) → Prop)
    (read : (S → Bool) → (I → Bool) → Fin N)
    (plays : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ d, Plays (L σ) (read σ) Z d) :
    N * (N - 1) / 2 ≤ size S := by
  have h := settings_needed N L read (settings Listed.all)
    (fun f => mem_settings _ f fun s _ => Listed.complete s) plays
  rw [settings_length] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

/-! ### The upper bound -/

/-- Two more gates make a wire that is always on. -/
theorem constant {g : Nat} (C : Gates J g) (j : J) :
    ∃ D : Gates J (g + 2), (∀ e, C.Has e → D.Has e) ∧ D.Has fun _ => true := by
  obtain ⟨D1, k1, n1⟩ := grow C (has_input C j) (has_input C j)
  obtain ⟨D2, k2, n2⟩ := grow D1 (k1 _ (has_input C j)) n1
  refine ⟨D2, fun e he => k2 _ (k1 _ he), ?_⟩
  have e : (fun _ : J → Bool => true) = fun x => !(x j && !(x j && x j)) := by
    funext x
    cases x j <;> rfl
  rw [e]
  exact n2

/-- One box for all puzzles on `N` positions. It has `n` switches, and that is at least the number
of pairs of positions. Every setting of the switches turns the box into the puzzle in which the
pairs with a switch that is on are joined by a move. -/
theorem box_with (N n : Nat) (hN : 0 < N) (hn : pairs N ≤ n) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin n ⊕ K))) (read : (K → Bool) → Fin N),
      Short F ∧ F.length = 28 * (N * N) + 66 * N + 17 ∧
      size K = 12 * (N * N) + 28 * N + 10 ∧
      ∀ σ : Fin n → Bool, Plays (Setting F σ) read (wired N σ) (24 * (N * N) + 52 * N + 18) := by
  have differ : ∀ {p q : Fin N}, p ≠ q → p.val ≠ q.val := fun h e => h (Fin.ext e)
  let first : Fin N := ⟨0, hN⟩
  -- The entry of the table for the positions `p` and `q`.
  let entry : Fin N → Fin N → (Input (Fin N) (Fin n) → Bool) → Bool := fun p q =>
    if h : p = q then fun _ => true
    else fun z => z (.inr ⟨number p q,
      Nat.lt_of_lt_of_le (number_lt (differ h) p.isLt q.isLt) hn⟩)
  obtain ⟨D0, _, yes⟩ := constant (Gates.none : Gates (Input (Fin N) (Fin n)) 0)
    (.inl (false, first))
  have entries : ∀ p q, D0.Has (entry p q) := by
    intro p q
    by_cases h : p = q
    · have e : entry p q = fun _ => true := dif_pos h
      rw [e]; exact yes
    · have e : entry p q = fun z => z (.inr ⟨number p q,
          Nat.lt_of_lt_of_le (number_lt (differ h) p.isLt q.isLt) hn⟩) := dif_neg h
      rw [e]; exact has_input _ _
  obtain ⟨g, D, hg, _, out, ho⟩ := table first Listed.all Listed.all D0 entries
  have sN : size (Fin N) = N := size_fin N
  have hg' : g = 4 * (N * N) + 8 * N + 2 := by
    have e : g = 0 + 2 + 4 * size (Fin N) + size (Fin N) * (4 * size (Fin N) + 4) := hg
    rw [e, sN, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm N 4, Nat.mul_assoc]
    omega
  refine ⟨Piece (Fin N) g, inferInstance, rules D out,
    fun s => lead first (shown s) Listed.all, rules_short D out, ?_, ?_, ?_⟩
  · rw [rules_count, hg', sN]; omega
  · rw [size_piece, hg', sN]; omega
  · intro σ
    rw [setting_eq]
    have right : Right D out σ (fun x => lead first x Listed.all) (wired N σ) := by
      intro x y _
      unfold Says
      rw [ho]
      show entry (lead first x Listed.all) (lead first y Listed.all) (seen x y σ) = true ↔
        lead first x Listed.all = lead first y Listed.all ∨
          (wired N σ).move (lead first x Listed.all) (lead first y Listed.all)
      generalize lead first x Listed.all = p
      generalize lead first y Listed.all = q
      by_cases h : p = q
      · have e : entry p q = fun _ => true := dif_pos h
        rw [e]
        exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
      · have lt := Nat.lt_of_lt_of_le (number_lt (differ h) p.isLt q.isLt) hn
        have e : entry p q = fun z => z (.inr ⟨number p q, lt⟩) := dif_neg h
        rw [e]
        have on : isOn σ (number p q) = σ ⟨number p q, lt⟩ := dif_pos lt
        constructor
        · intro s
          exact Or.inr ⟨h, on.trans s⟩
        · intro s
          exact on.symm.trans (s.resolve_left h).2
    have plays := machine_plays (wired_undoable N σ)
      (fun p => lead_onto first Listed.all p (Listed.complete p)) right
    have e : 4 * size (Fin N) + 6 * g + 6 = 24 * (N * N) + 52 * N + 18 := by
      rw [hg', sN]; omega
    rw [e] at plays
    exact plays

/-! ### The exact number of switches -/

/-- **One switch for every pair is enough, and no setting is wasted.** Let `N` be at least 1. One
box has `N (N - 1) / 2` switches, `12 N² + 28 N + 10` further two-position pieces and
`28 N² + 66 N + 17` rules that name at most three pieces each. With the switches set to `σ` it is
the puzzle `wired N σ`, in which two positions are joined by a move when their switch is on. Every
puzzle on `N` positions whose moves can be undone is played with exactly one setting. -/
theorem pair_box (N : Nat) (hN : 0 < N) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin (N * (N - 1) / 2) ⊕ K)))
      (read : (K → Bool) → Fin N),
      Short F ∧ F.length = 28 * (N * N) + 66 * N + 17 ∧
      size K = 12 * (N * N) + 28 * N + 10 ∧
      (∀ σ, Plays (Setting F σ) read (wired N σ) (24 * (N * N) + 52 * N + 18)) ∧
      ∀ Z : Puzzle (Fin N), Z.Undoable →
        ∃ σ, Plays (Setting F σ) read Z (24 * (N * N) + 52 * N + 18) ∧
          ∀ τ d, Plays (Setting F τ) read Z d → τ = σ := by
  rw [← pairs_eq]
  obtain ⟨K, listed, F, read, short, count, pieces, plays⟩ :=
    box_with N (pairs N) hN (Nat.le_refl _)
  refine ⟨K, listed, F, read, short, count, pieces, plays, ?_⟩
  intro Z undo
  obtain ⟨σ, e⟩ := wired_all (Nat.le_refl _) Z undo
  refine ⟨σ, e ▸ plays σ, ?_⟩
  intro τ d h
  exact wired_inj (Nat.le_refl _) ((one_puzzle (plays τ) h).trans e)

/-- **The exact number of switches.** Let `N` be at least 1. A box with `n` two-position switches
that plays every puzzle on `N` positions whose moves can be undone exists if and only if `n` is at
least `N (N - 1) / 2`. -/
theorem least_switches (N n : Nat) (hN : 0 < N) :
    (∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin n ⊕ K))) (read : (K → Bool) → Fin N),
      Short F ∧ ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ d, Plays (Setting F σ) read Z d) ↔
    N * (N - 1) / 2 ≤ n := by
  constructor
  · intro ⟨K, _, F, read, _, plays⟩
    have h := switches_needed N (Setting F) (fun _ => read) plays
    rw [size_fin] at h
    exact h
  · intro h
    rw [← pairs_eq] at h
    obtain ⟨K, listed, F, read, short, _, _, plays⟩ := box_with N n hN h
    refine ⟨K, listed, F, read, short, fun Z undo => ?_⟩
    obtain ⟨σ, e⟩ := wired_all h Z undo
    exact ⟨σ, _, e ▸ plays σ⟩

/-! ### Any collection of puzzles -/

open Classical in
/-- **Pigeonhole.** The entries of `l` are pairwise different. Each of them is matched with an entry
of `all`, and different entries never have the same match. Then `l` is not longer than `all`. -/
theorem pigeonhole {A B : Type} {fits : A → B → Prop}
    (one : ∀ a a' b, fits a b → fits a' b → a = a') : ∀ (l : List A) (all : List B), l.Nodup →
    (∀ a, a ∈ l → ∃ b, b ∈ all ∧ fits a b) → l.length ≤ all.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, all, nodup, h => by
    obtain ⟨b, hb, r⟩ := h a (List.mem_cons_self _ _)
    obtain ⟨new, nodup'⟩ := List.nodup_cons.1 nodup
    have ih := pigeonhole one l (all.filter fun c => !decide (c = b)) nodup' (by
      intro a' ha'
      obtain ⟨b', hb', r'⟩ := h a' (List.mem_cons_of_mem _ ha')
      refine ⟨b', List.mem_filter.2 ⟨hb', ?_⟩, r'⟩
      have ne : b' ≠ b := by
        intro e
        rw [e] at r'
        exact new (one a a' b r r' ▸ ha')
      rw [decide_eq_false ne]
      rfl)
    have split := split_length (fun c => decide (c = b)) all
    have pos : 0 < (all.filter fun c => decide (c = b)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hb, decide_eq_true rfl⟩)
    rw [List.length_cons]
    omega

open Classical in
/-- Gates can compute every function of finitely many switches. -/
theorem compute (wire : S → J) : ∀ (l : List S) (f : (S → Bool) → Bool),
    (∀ σ τ, (∀ s, s ∈ l → σ s = τ s) → f σ = f τ) → ∀ {g : Nat} (C : Gates J g),
    (C.Has fun _ => true) → (C.Has fun _ => false) →
    ∃ (g' : Nat) (D : Gates J g'), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => f fun s => x (wire s)
  | [], f, h, g, C, yes, no => by
    refine ⟨g, C, fun _ he => he, ?_⟩
    have e : (fun x : J → Bool => f fun s => x (wire s)) = fun _ => f fun _ => false :=
      funext fun x => h _ _ fun s hs => absurd hs (List.not_mem_nil _)
    rw [e]
    cases f fun _ => false
    · exact no
    · exact yes
  | a :: l, f, h, g, C, yes, no => by
    have less : ∀ (b : Bool) (σ τ : S → Bool), (∀ s, s ∈ l → σ s = τ s) →
        f (fun s => if s = a then b else σ s) = f fun s => if s = a then b else τ s := by
      intro b σ τ same
      apply h
      intro s hs
      show (if s = a then b else σ s) = if s = a then b else τ s
      by_cases e : s = a
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]
        exact same s ((List.mem_cons.1 hs).resolve_left e)
    obtain ⟨g1, D1, k1, n1⟩ := compute wire l _ (less true) C yes no
    obtain ⟨g2, D2, k2, n2⟩ := compute wire l _ (less false) D1 (k1 _ yes) (k1 _ no)
    obtain ⟨D3, k3, n3⟩ := choose D2 (has_input D2 (wire a)) (k2 _ n1) n2
    refine ⟨g2 + 4, D3, fun e he => k3 _ (k2 _ (k1 _ he)), ?_⟩
    have e : (fun x : J → Bool => f fun s => x (wire s)) = fun x => bif x (wire a) then
        f (fun s => if s = a then true else x (wire s))
        else f (fun s => if s = a then false else x (wire s)) := by
      funext x
      have set : ∀ b, x (wire a) = b →
          (fun s => x (wire s)) = fun s => if s = a then b else x (wire s) := by
        intro b hb
        funext s
        by_cases e : s = a
        · rw [if_pos e, e, hb]
        · rw [if_neg e]
      cases hb : x (wire a)
      · exact congrArg f (set false hb)
      · exact congrArg f (set true hb)
    rw [e]
    exact n3

/-- Gates can compute several functions at once. -/
theorem compute_all {ι : Type} (f : ι → (J → Bool) → Bool)
    (one : ∀ i {g : Nat} (C : Gates J g), (C.Has fun _ => true) → (C.Has fun _ => false) →
      ∃ (g' : Nat) (D : Gates J g'), (∀ e, C.Has e → D.Has e) ∧ D.Has (f i)) :
    ∀ (l : List ι) {g : Nat} (C : Gates J g), (C.Has fun _ => true) → (C.Has fun _ => false) →
      ∃ (g' : Nat) (D : Gates J g'), (∀ e, C.Has e → D.Has e) ∧ ∀ i, i ∈ l → D.Has (f i)
  | [], g, C, _, _ => ⟨g, C, fun _ he => he, fun _ hi => absurd hi (List.not_mem_nil _)⟩
  | i :: l, g, C, yes, no => by
    obtain ⟨g1, D1, k1, n1⟩ := one i C yes no
    obtain ⟨g2, D2, k2, n2⟩ := compute_all f one l D1 (k1 _ yes) (k1 _ no)
    refine ⟨g2, D2, fun e he => k2 _ (k1 _ he), fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with e | e
    · rw [e]; exact k2 _ n1
    · exact n2 j e

open Classical in
/-- **A box for any choice of puzzles.** Write a puzzle whose moves can be undone on every setting
of the switches, in any way you like. There is one box with these switches and with rules that name
at most three pieces each, and with every setting it is the puzzle that is written there. -/
theorem box_for_family [Listed P] [Listed S] (first : P) (W : (S → Bool) → Puzzle P)
    (undo : ∀ σ, (W σ).Undoable) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (S ⊕ K))) (read : (K → Bool) → P) (d : Nat),
      Short F ∧ ∀ σ, Plays (Setting F σ) read (W σ) d := by
  let entry : P × P → (Input P S → Bool) → Bool := fun pq z =>
    decide (pq.1 = pq.2 ∨ (W fun s => z (.inr s)).move pq.1 pq.2)
  obtain ⟨D0, _, yes⟩ := constant (Gates.none : Gates (Input P S) 0) (.inl (false, first))
  obtain ⟨D1, k1, no'⟩ := grow D0 yes yes
  have no : D1.Has fun _ => false := no'
  obtain ⟨g2, D2, _, has⟩ := compute_all entry (fun pq _ C yes no =>
      compute (fun s => .inr s) Listed.all
        (fun σ => decide (pq.1 = pq.2 ∨ (W σ).move pq.1 pq.2))
        (fun σ τ same => by rw [funext fun s => same s (Listed.complete s)]) C yes no)
    ((Listed.all : List P).bind fun p => (Listed.all : List P).map fun q => (p, q)) D1 (k1 _ yes) no
  have entries : ∀ p q, D2.Has (entry (p, q)) := fun p q => has (p, q)
    (List.mem_bind.2 ⟨p, Listed.complete p, List.mem_map.2 ⟨q, Listed.complete q, rfl⟩⟩)
  obtain ⟨g, D, _, _, out, ho⟩ :=
    table (e := fun p q => entry (p, q)) first Listed.all Listed.all D2 entries
  refine ⟨Piece P g, inferInstance, rules D out, fun s => lead first (shown s) Listed.all,
    4 * size P + 6 * g + 6, rules_short D out, fun σ => ?_⟩
  rw [setting_eq]
  have right : Right D out σ (fun x => lead first x Listed.all) (W σ) := by
    intro x y _
    unfold Says
    rw [ho]
    exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  exact machine_plays (undo σ) (fun p => lead_onto first Listed.all p (Listed.complete p)) right

open Classical in
/-- **The exact number of switches for any collection.** Take a list of `M` different puzzles on the
same finitely many positions, each with moves that can be undone. A box with `n` two-position
switches that plays all of them exists if and only if `M` is at most `2 ^ n`. -/
theorem switches_for_collection [Listed P] (first : P) (n : Nat) (Zs : List (Puzzle P))
    (different : Zs.Nodup) (undo : ∀ Z, Z ∈ Zs → Z.Undoable) :
    (∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin n ⊕ K))) (read : (K → Bool) → P),
      Short F ∧ ∀ Z, Z ∈ Zs → ∃ σ d, Plays (Setting F σ) read Z d) ↔ Zs.length ≤ 2 ^ n := by
  constructor
  · intro ⟨K, _, F, read, _, plays⟩
    have h := pigeonhole (fits := fun Z σ => ∃ d, Plays (Setting F σ) read Z d)
      (fun Z Y σ ⟨_, h⟩ ⟨_, h'⟩ => one_puzzle h h') Zs (settings (fins n)) different (by
        intro Z hZ
        obtain ⟨σ, d, h⟩ := plays Z hZ
        exact ⟨σ, mem_settings _ _ fun i _ => fins_complete n i, d, h⟩)
    rw [settings_length, fins_length] at h
    exact h
  · intro h
    let code : Fin Zs.length → Fin n → Bool := fun i => bits n ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    have code_inj : ∀ {i j}, code i = code j → i = j := by
      intro i j e
      have h := congrArg (fun k : Fin (2 ^ n) => k.val) (bits_inj n e)
      exact Fin.ext h
    let W : (Fin n → Bool) → Puzzle P := fun σ =>
      if c : ∃ i, code i = σ then Zs.get (Classical.choose c) else ⟨fun _ _ => False, fun _ h => h⟩
    have W_undo : ∀ σ, (W σ).Undoable := by
      intro σ
      by_cases c : ∃ i, code i = σ
      · have e : W σ = Zs.get (Classical.choose c) := dif_pos c
        rw [e]
        exact undo _ (List.get_mem _ _ _)
      · have e : W σ = ⟨fun _ _ => False, fun _ h => h⟩ := dif_neg c
        rw [e]
        exact fun _ _ h => h
    obtain ⟨K, listed, F, read, d, short, plays⟩ := box_for_family first W W_undo
    refine ⟨K, listed, F, read, short, fun Z hZ => ?_⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hZ
    have c : ∃ j, code j = code i := ⟨i, rfl⟩
    have e : W (code i) = Zs.get (Classical.choose c) := dif_pos c
    have same := code_inj (Classical.choose_spec c)
    rw [same, hi] at e
    exact ⟨code i, d, e ▸ plays (code i)⟩

/-! ### Lists of rules as words -/

/-- All lists of `k` entries from the list `all`. -/
def wordsOf {A : Type} (all : List A) : Nat → List (List A)
  | 0 => [[]]
  | k + 1 => (wordsOf all k).bind fun l => all.map fun a => a :: l

theorem wordsOf_length {A : Type} (all : List A) : ∀ k, (wordsOf all k).length = all.length ^ k
  | 0 => rfl
  | k + 1 => by
    have h := length_bind (f := fun l : List A => all.map fun a => a :: l) (n := all.length)
      (wordsOf all k) fun l => List.length_map _ _
    rw [wordsOf, h, wordsOf_length all k, Nat.pow_succ, Nat.mul_comm]

theorem mem_wordsOf {A : Type} {all : List A} : ∀ l : List A, (∀ a, a ∈ l → a ∈ all) →
    l ∈ wordsOf all l.length
  | [], _ => List.mem_cons_self _ _
  | a :: l, h => List.mem_bind.2 ⟨l, mem_wordsOf l fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.mem_map.2 ⟨a, h a (List.mem_cons_self _ _), rfl⟩⟩

/-- What a slot can hold: nothing, or one of the pieces in one of its two positions. -/
def letters (I : Type) [Listed I] : List (Option (I × Bool)) :=
  none :: (Listed.all : List I).bind fun i => [some (i, false), some (i, true)]

theorem letters_length (I : Type) [Listed I] : (letters I).length = 2 * size I + 1 := by
  have h := length_bind (f := fun i : I => [some (i, false), some (i, true)]) (n := 2)
    Listed.all fun _ => rfl
  rw [letters, List.length_cons, h]
  rfl

theorem mem_letters [Listed I] (o : Option (I × Bool)) : o ∈ letters I := by
  cases o with
  | none => exact List.mem_cons_self _ _
  | some l =>
    obtain ⟨i, b⟩ := l
    refine List.mem_cons_of_mem _ (List.mem_bind.2 ⟨i, Listed.complete i, ?_⟩)
    cases b <;> simp

/-- Three slots for a rule that names at most three pieces. -/
def slots : Rule I → List (Option (I × Bool))
  | [] => [none, none, none]
  | [a] => [some a, none, none]
  | [a, b] => [some a, some b, none]
  | a :: b :: c :: _ => [some a, some b, some c]

theorem slots_length : ∀ c : Rule I, (slots c).length = 3
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- The rules that are written in a list of slots, three slots for every rule. -/
def rulesOf : List (Option (I × Bool)) → List (Rule I)
  | a :: b :: c :: l => [a, b, c].filterMap id :: rulesOf l
  | _ => []

theorem rulesOf_slots : ∀ (c : Rule I) (l : List (Option (I × Bool))), c.length ≤ 3 →
    rulesOf (slots c ++ l) = c :: rulesOf l
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | [_, _, _], _, _ => rfl
  | _ :: _ :: _ :: _ :: _, _, h => by simp at h

theorem rulesOf_bind : ∀ F : List (Rule I), Short F → rulesOf (F.bind slots) = F
  | [], _ => rfl
  | c :: F, h => by
    rw [List.bind_cons, rulesOf_slots c _ (h c (List.mem_cons_self _ _)),
      rulesOf_bind F fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- **Few rules make few machines.** With `k` two-position pieces, at least one, and at most `m`
rules that name at most three pieces each, at most `(2 k + 1) ^ (3 m)` different sets of legal
states are possible. -/
theorem few_machines [Listed I] (i : I) (m : Nat) :
    ∃ T : List ((I → Bool) → Prop), T.length = (2 * size I + 1) ^ (3 * m) ∧
      ∀ F : List (Rule I), Short F → F.length ≤ m → Meets F ∈ T := by
  refine ⟨(wordsOf (letters I) (3 * m)).map fun w => Meets (rulesOf w), ?_, ?_⟩
  · rw [List.length_map, wordsOf_length, letters_length]
  · intro F short few
    -- Fill up with rules that are always met until there are exactly `m` rules.
    let G : List (Rule I) := F ++ List.replicate (m - F.length) [(i, true), (i, false)]
    have G_short : Short G := by
      refine short_append short fun c hc => ?_
      rw [List.eq_of_mem_replicate hc]
      exact (by decide : 2 ≤ 3)
    have G_length : G.length = m := by
      show (F ++ List.replicate (m - F.length) [(i, true), (i, false)]).length = m
      rw [List.length_append, List.length_replicate]
      omega
    have code : (G.bind slots).length = 3 * m := by
      rw [length_bind (n := 3) G slots_length, G_length]
    have same : Meets (rulesOf (G.bind slots)) = Meets F := by
      rw [rulesOf_bind G G_short]
      funext s
      apply propext
      refine Iff.trans meets_append ⟨fun h => h.1, fun h => ⟨h, fun c hc => ?_⟩⟩
      rw [List.eq_of_mem_replicate hc]
      cases e : s i with
      | false => exact ⟨(i, false), by simp, e⟩
      | true => exact ⟨(i, true), by simp, e⟩
    refine List.mem_map.2 ⟨G.bind slots, ?_, same⟩
    rw [← code]
    exact mem_wordsOf _ fun o _ => mem_letters o

open Classical in
/-- **Few pieces make few machines.** With `k` two-position pieces and any number of rules that
name at most three pieces each, at most `2 ^ ((2 k + 1) ^ 3)` different sets of legal states are
possible. -/
theorem small_machines_few (I : Type) [Listed I] :
    ∃ T : List ((I → Bool) → Prop), T.length = 2 ^ ((2 * size I + 1) ^ 3) ∧
      ∀ F : List (Rule I), Short F → Meets F ∈ T := by
  refine ⟨(settings (wordsOf (letters I) 3)).map fun χ s =>
    ∀ w, χ w = true → Meets (rulesOf w) s, ?_, ?_⟩
  · rw [List.length_map, settings_length, wordsOf_length, letters_length]
  · intro F short
    have one : ∀ c, c ∈ F → rulesOf (slots c) = [c] := by
      intro c hc
      have h := rulesOf_slots c [] (short c hc)
      rw [List.append_nil] at h
      exact h
    refine List.mem_map.2 ⟨fun w => decide (∃ c, c ∈ F ∧ slots c = w), mem_settings _ _ ?_, ?_⟩
    · intro w h
      obtain ⟨c, _, e⟩ := of_decide_eq_true h
      have mem := mem_wordsOf (all := letters I) (slots c) fun o _ => mem_letters o
      rw [slots_length, e] at mem
      exact mem
    · funext s
      apply propext
      constructor
      · intro all c hc
        have h := all (slots c) (decide_eq_true ⟨c, hc, rfl⟩)
        rw [one c hc] at h
        exact h c (List.mem_cons_self _ _)
      · intro all w h
        obtain ⟨c, hc, e⟩ := of_decide_eq_true h
        rw [← e, one c hc]
        exact meets_cons.2 ⟨all c hc, meets_nil⟩

/-! ### Sets of positions of the visible pieces -/

/-- The visible pieces may stand at `x` when some positions of the hidden pieces fit. -/
def Allows (F : List (Rule (V ⊕ K))) (x : V → Bool) : Prop := ∃ h : K → Bool, Meets F (join x h)

/-- The set of positions of `n` pieces that is described by a word of `2 ^ n` letters. -/
def setOf {n : Nat} (x : Fin (2 ^ n) → Bool) (v : Fin n → Bool) : Prop :=
  ∃ k, bits n k = v ∧ x k = true

theorem setOf_inj {n : Nat} (x y : Fin (2 ^ n) → Bool) (h : setOf x = setOf y) : x = y := by
  have read : ∀ (z : Fin (2 ^ n) → Bool) (k : Fin (2 ^ n)), setOf z (bits n k) ↔ z k = true := by
    intro z k
    constructor
    · intro ⟨j, e, hj⟩
      rw [← bits_inj n e]
      exact hj
    · intro hk
      exact ⟨k, rfl, hk⟩
  funext k
  have same : x k = true ↔ y k = true := by rw [← read x, ← read y, h]
  cases a : x k <;> cases b : y k <;> rw [a, b] at same <;> simp at same ⊢

/-- A list that contains every set of positions of `n` pieces has at least `2 ^ (2 ^ n)`
entries. -/
theorem sets_in_list (n : Nat) (T : List ((Fin n → Bool) → Prop)) (all : ∀ R, R ∈ T) :
    2 ^ (2 ^ n) ≤ T.length :=
  names_needed (2 ^ n) setOf T setOf_inj fun _ => all _

instance sumListed [Listed J] [Listed K] : Listed (J ⊕ K) where
  all := (Listed.all : List J).map .inl ++ (Listed.all : List K).map .inr
  complete i := by
    cases i with
    | inl j => exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨j, Listed.complete j, rfl⟩))
    | inr k => exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, Listed.complete k, rfl⟩))

theorem size_sum [Listed J] [Listed K] : size (J ⊕ K) = size J + size K := by
  show ((Listed.all : List J).map Sum.inl ++ (Listed.all : List K).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

/-- **Rules are needed for sets.** There are `n` visible and `K` hidden two-position pieces, and at
least one piece. If every set of positions of the visible pieces is allowed by a suitable list of
at most `m` rules that name at most three pieces each, then `2 ^ (2 ^ n)` is at most
`(2 (n + K) + 1) ^ (3 m)`. -/
theorem sets_need_rules (n K m : Nat) (piece : 0 < n + K)
    (all : ∀ R : (Fin n → Bool) → Prop, ∃ F : List (Rule (Fin n ⊕ Fin K)),
      Short F ∧ F.length ≤ m ∧ ∀ x, Allows F x ↔ R x) :
    2 ^ (2 ^ n) ≤ (2 * (n + K) + 1) ^ (3 * m) := by
  have i : Fin n ⊕ Fin K := if h : 0 < n then .inl ⟨0, h⟩ else .inr ⟨0, by omega⟩
  obtain ⟨T, hT, mem⟩ := few_machines i m
  have h := sets_in_list n (T.map fun L x => ∃ h : Fin K → Bool, L (join x h)) (by
    intro R
    obtain ⟨F, short, few, eq⟩ := all R
    exact List.mem_map.2 ⟨Meets F, mem F short few, funext fun x => propext (eq x)⟩)
  rw [List.length_map, hT, size_sum, size_fin, size_fin] at h
  exact h

open Classical in
/-- The bound needs at least one piece. Without any piece there is one position and there are two
sets of positions. One rule is enough for both, but `2 ^ (2 ^ 0)` is 2 and the bound would be 1. -/
theorem piece_needed :
    (∀ R : (Fin 0 → Bool) → Prop, ∃ F : List (Rule (Fin 0 ⊕ Fin 0)),
      Short F ∧ F.length ≤ 1 ∧ ∀ x, Allows F x ↔ R x) ∧
    ¬ 2 ^ (2 ^ 0) ≤ (2 * (0 + 0) + 1) ^ (3 * 1) := by
  refine ⟨fun R => ?_, by decide⟩
  have one : ∀ x : Fin 0 → Bool, x = fun i => i.elim0 := fun x => funext fun i => i.elim0
  by_cases h : R fun i => i.elim0
  · exact ⟨[], short_nil, Nat.zero_le _, fun x =>
      ⟨fun _ => by rw [one x]; exact h, fun _ => ⟨fun _ => false, meets_nil⟩⟩⟩
  · refine ⟨[[]], short_cons (Nat.zero_le _) short_nil, Nat.le_refl _, fun x => ⟨?_, ?_⟩⟩
    · intro ⟨_, meets⟩
      obtain ⟨l, hl, _⟩ := meets [] (List.mem_cons_self _ _)
      exact absurd hl (List.not_mem_nil _)
    · intro hx
      rw [one x] at hx
      exact absurd hx h

/-- **Hidden pieces are needed for sets.** If every set of positions of `n` visible pieces is
allowed by suitable rules on these and `K` hidden pieces, each rule names at most three pieces, and
there may be as many rules as you like, then `2 ^ n` is at most `(2 (n + K) + 1) ^ 3`. -/
theorem sets_need_pieces (n K : Nat)
    (all : ∀ R : (Fin n → Bool) → Prop, ∃ F : List (Rule (Fin n ⊕ Fin K)),
      Short F ∧ ∀ x, Allows F x ↔ R x) :
    2 ^ n ≤ (2 * (n + K) + 1) ^ 3 := by
  obtain ⟨T, hT, mem⟩ := small_machines_few (Fin n ⊕ Fin K)
  have h := sets_in_list n (T.map fun L x => ∃ h : Fin K → Bool, L (join x h)) (by
    intro R
    obtain ⟨F, short, eq⟩ := all R
    exact List.mem_map.2 ⟨Meets F, mem F short, funext fun x => propext (eq x)⟩)
  rw [List.length_map, hT, size_sum, size_fin, size_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

/-! ### Any number of hidden pieces -/

/-- The same rules for pieces with new names. -/
def rename (r : I → J) (F : List (Rule I)) : List (Rule J) :=
  F.map fun c => c.map fun l => (r l.1, l.2)

theorem rename_length (r : I → J) (F : List (Rule I)) : (rename r F).length = F.length :=
  List.length_map _ _

theorem rename_short (r : I → J) {F : List (Rule I)} (short : Short F) : Short (rename r F) := by
  intro c hc
  obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
  rw [← e, List.length_map]
  exact short d hd

theorem meets_rename (r : I → J) (F : List (Rule I)) (s : J → Bool) :
    Meets (rename r F) s ↔ Meets F fun i => s (r i) := by
  constructor
  · intro all c hc
    obtain ⟨l, hl, e⟩ := all _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 hl
    refine ⟨k, hk, ?_⟩
    rw [← e'] at e
    exact e
  · intro all c hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    obtain ⟨k, hk, e'⟩ := all d hd
    refine ⟨(r k.1, k.2), ?_, e'⟩
    rw [← e]
    exact List.mem_map.2 ⟨k, hk, rfl⟩

/-- New names for the hidden pieces. The visible pieces keep their names. -/
def relabel (r : K → J) : V ⊕ K → V ⊕ J
  | .inl v => .inl v
  | .inr k => .inr (r k)

theorem meets_relabel (r : K → J) (F : List (Rule (V ⊕ K))) (x : V → Bool) (h : J → Bool) :
    Meets (rename (relabel r) F) (join x h) ↔ Meets F (join x fun k => h (r k)) := by
  rw [meets_rename]
  have e : (fun i => join x h (relabel r i)) = join x fun k => h (r k) := by
    funext i
    cases i <;> rfl
  rw [e]

/-- The hidden pieces that the rules name. -/
def hiddenNames (F : List (Rule (V ⊕ K))) : List K :=
  F.bind fun c => c.filterMap fun l => match l.1 with
    | .inl _ => none
    | .inr k => some k

theorem hiddenNames_length : ∀ (F : List (Rule (V ⊕ K))), Short F →
    (hiddenNames F).length ≤ 3 * F.length
  | [], _ => Nat.zero_le _
  | c :: F, h => by
    have ih := hiddenNames_length F fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hc := h c (List.mem_cons_self _ _)
    have le := List.length_filterMap_le (fun l : (V ⊕ K) × Bool => match l.1 with
      | .inl _ => none
      | .inr k => some k) c
    unfold hiddenNames at ih ⊢
    rw [List.bind_cons, List.length_append, List.length_cons]
    omega

theorem mem_hiddenNames {F : List (Rule (V ⊕ K))} {c : Rule (V ⊕ K)} {k : K} {b : Bool}
    (hc : c ∈ F) (h : (.inr k, b) ∈ c) : k ∈ hiddenNames F :=
  List.mem_bind.2 ⟨c, hc, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩

open Classical in
/-- The place of `k` in a list. -/
noncomputable def place (k : K) : List K → Nat
  | [] => 0
  | a :: l => if a = k then 0 else place k l + 1

theorem place_lt (k : K) : ∀ l : List K, k ∈ l → place k l < l.length
  | [], h => absurd h (List.not_mem_nil _)
  | a :: l, h => by
    unfold place
    rw [List.length_cons]
    by_cases e : a = k
    · rw [if_pos e]; exact Nat.succ_pos _
    · rw [if_neg e]
      have m : k ∈ l := (List.mem_cons.1 h).resolve_left fun c => e c.symm
      exact Nat.succ_lt_succ (place_lt k l m)

theorem place_inj {j k : K} : ∀ l : List K, j ∈ l → k ∈ l → place j l = place k l → j = k
  | [], h, _, _ => absurd h (List.not_mem_nil _)
  | a :: l, hj, hk, e => by
    unfold place at e
    by_cases ej : a = j
    · by_cases ek : a = k
      · exact ej.symm.trans ek
      · rw [if_pos ej, if_neg ek] at e
        exact absurd e (Nat.succ_ne_zero _).symm
    · by_cases ek : a = k
      · rw [if_neg ej, if_pos ek] at e
        exact absurd e (Nat.succ_ne_zero _)
      · rw [if_neg ej, if_neg ek] at e
        exact place_inj l ((List.mem_cons.1 hj).resolve_left fun c => ej c.symm)
          ((List.mem_cons.1 hk).resolve_left fun c => ek c.symm) (Nat.succ.inj e)

open Classical in
/-- New names for the hidden pieces do not matter when named pieces keep different names. -/
theorem allows_relabel (r : K → J) (F : List (Rule (V ⊕ K)))
    (inj : ∀ j k, j ∈ hiddenNames F → k ∈ hiddenNames F → r j = r k → j = k) (x : V → Bool) :
    Allows (rename (relabel r) F) x ↔ Allows F x := by
  constructor
  · intro ⟨h, meets⟩
    exact ⟨fun k => h (r k), (meets_relabel r F x h).1 meets⟩
  · intro ⟨h, meets⟩
    refine ⟨fun j => decide (∃ k, k ∈ hiddenNames F ∧ r k = j ∧ h k = true), ?_⟩
    refine (meets_relabel r F x _).2 ?_
    intro c hc
    obtain ⟨⟨i, b⟩, hl, e⟩ := meets c hc
    refine ⟨(i, b), hl, ?_⟩
    cases i with
    | inl v => exact e
    | inr k =>
      have mem := mem_hiddenNames hc hl
      have e' : h k = b := e
      show decide (∃ j, j ∈ hiddenNames F ∧ r j = r k ∧ h j = true) = b
      cases b with
      | true => exact decide_eq_true ⟨k, mem, rfl, e'⟩
      | false =>
        refine decide_eq_false ?_
        intro ⟨j, hj, same, on⟩
        rw [inj j k hj mem same, e'] at on
        exact Bool.noConfusion on

open Classical in
/-- Hidden pieces that no rule names can be left out. So `M` hidden pieces are enough when `M` is at
least the number of names of hidden pieces in the rules. -/
theorem named_hidden (F : List (Rule (V ⊕ K))) {M : Nat} (pos : 0 < M)
    (hM : (hiddenNames F).length ≤ M) :
    ∃ r : V ⊕ K → V ⊕ Fin M, ∀ x, Allows (rename r F) x ↔ Allows F x := by
  -- The new name of a hidden piece is its place in the list of names.
  let r : K → Fin M := fun k =>
    if h : place k (hiddenNames F) < M then ⟨_, h⟩ else ⟨0, pos⟩
  refine ⟨relabel r, allows_relabel r F fun j k hj hk e => ?_⟩
  have lj : place j (hiddenNames F) < M := Nat.lt_of_lt_of_le (place_lt j _ hj) hM
  have lk : place k (hiddenNames F) < M := Nat.lt_of_lt_of_le (place_lt k _ hk) hM
  have ej : r j = ⟨_, lj⟩ := dif_pos lj
  have ek : r k = ⟨_, lk⟩ := dif_pos lk
  rw [ej, ek] at e
  exact place_inj _ hj hk (congrArg Fin.val e)

/-- **Three hidden pieces for every rule are enough.** Take any list of rules that name at most
three pieces each, with any collection of hidden pieces, finite or not. The same sets of visible
positions are allowed by equally many rules with only `M` hidden pieces, whenever `M` is at least
three times the number of rules. -/
theorem few_hidden (F : List (Rule (V ⊕ K))) (short : Short F) {M : Nat} (hM : 3 * F.length ≤ M) :
    ∃ G : List (Rule (V ⊕ Fin M)), Short G ∧ G.length = F.length ∧
      ∀ x, Allows G x ↔ Allows F x := by
  by_cases pos : 0 < M
  · obtain ⟨r, hr⟩ := named_hidden F pos (Nat.le_trans (hiddenNames_length F short) hM)
    exact ⟨rename r F, rename_short r short, rename_length r F, hr⟩
  · have none : F = [] := by
      cases F with
      | nil => rfl
      | cons c F => rw [List.length_cons] at hM; omega
    subst none
    exact ⟨[], short_nil, rfl, fun x => ⟨fun _ => ⟨fun _ => false, meets_nil⟩,
      fun _ => ⟨fun _ => false, meets_nil⟩⟩⟩

/-- A machine may be given more hidden pieces than it uses. -/
theorem more_hidden [Listed K] (F : List (Rule (V ⊕ K))) (short : Short F) {M : Nat}
    (hM : size K ≤ M) :
    ∃ G : List (Rule (V ⊕ Fin M)), Short G ∧ ∀ x, Allows G x ↔ Allows F x := by
  let r : K → Fin M := fun k =>
    ⟨place k Listed.all, Nat.lt_of_lt_of_le (place_lt k _ (Listed.complete k)) hM⟩
  exact ⟨rename (relabel r) F, rename_short _ short, allows_relabel r F fun j k _ _ e =>
    place_inj _ (Listed.complete j) (Listed.complete k) (congrArg Fin.val e)⟩

/-- **Hidden pieces do not save rules.** If every set of positions of `n` visible pieces, `n` at
least 1, is allowed by a suitable list of at most `m` rules that name at most three pieces each,
with any collection of hidden pieces, then `2 ^ (2 ^ n)` is at most
`(2 (n + 3 m) + 1) ^ (3 m)`. -/
theorem sets_need_rules_any (n m : Nat) (hn : 0 < n)
    (all : ∀ R : (Fin n → Bool) → Prop, ∃ (K : Type) (F : List (Rule (Fin n ⊕ K))),
      Short F ∧ F.length ≤ m ∧ ∀ x, Allows F x ↔ R x) :
    2 ^ (2 ^ n) ≤ (2 * (n + 3 * m) + 1) ^ (3 * m) := by
  refine sets_need_rules n (3 * m) m (by omega) fun R => ?_
  obtain ⟨K, F, short, few, eq⟩ := all R
  obtain ⟨G, shortG, lenG, eqG⟩ := few_hidden F short (M := 3 * m) (by omega)
  exact ⟨G, shortG, by omega, fun x => (eqG x).trans (eq x)⟩

/-! ### An explicit number of rules -/

theorem pow_lt {a b k : Nat} (h : a < b) (hk : 0 < k) : a ^ k < b ^ k := by
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl _)
  | succ k _ =>
    have le : a ^ k ≤ b ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h) k
    have pos : 0 < b ^ k := Nat.pos_pow_of_pos k (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a le) (Nat.mul_lt_mul_of_pos_left h pos)

theorem below_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := below_pow n
    rw [Nat.pow_succ]
    omega

theorem base_small {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : 3 * n * m ≤ 2 ^ n) :
    2 * (n + 3 * m) + 1 < 2 ^ n := by
  have h3 : 3 * n ≤ 2 ^ n :=
    Nat.le_trans (Nat.le_mul_of_pos_right (3 * n) hm) h
  have large : ∀ k, 5 * (2 * (k + 5) + 1) < 3 * 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have e : 2 ^ (k + 1 + 5) = 2 ^ (k + 5) * 2 := Nat.pow_succ 2 (k + 5)
      omega
  by_cases h5 : 5 ≤ n
  · have l := large (n - 5)
    have e : n - 5 + 5 = n := by omega
    rw [e] at l
    have h15 : 15 * m ≤ 3 * n * m := Nat.mul_le_mul_right m (by omega)
    omega
  · have c : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases c with e | e | e | e <;> subst e <;> simp at h h3 ⊢ <;> omega

theorem digits {x B b m : Nat} (h : 2 ^ x ≤ B ^ (3 * m)) (hb : B ≤ 2 ^ b) : x ≤ 3 * b * m := by
  have h' := Nat.le_trans h (Nat.pow_le_pow_left hb (3 * m))
  rw [← Nat.pow_mul] at h'
  have h'' := (Nat.pow_le_pow_iff_right (by decide)).1 h'
  rw [← Nat.mul_assoc, Nat.mul_comm b 3] at h''
  exact h''

/-- The bound of `sets_need_rules` without powers of powers. When `2 (n + K) + 1` is at most
`2 ^ b`, at least `2 ^ n / (3 b)` rules are needed. -/
theorem sets_need_rules_digits (n K m b : Nat) (piece : 0 < n + K) (hb : 2 * (n + K) + 1 ≤ 2 ^ b)
    (all : ∀ R : (Fin n → Bool) → Prop, ∃ F : List (Rule (Fin n ⊕ Fin K)),
      Short F ∧ F.length ≤ m ∧ ∀ x, Allows F x ↔ R x) :
    2 ^ n ≤ 3 * b * m :=
  digits (sets_need_rules n K m piece all) hb

/-- **Some puzzles need enormous machines.** Let `n` be at least 1. There is a set `R` of positions
of `n` visible two-position pieces such that every machine for it has more than `2 ^ n / (3 n)`
rules. Each rule may name three pieces, and there may be any collection of hidden pieces. -/
theorem some_set_needs_many_rules (n : Nat) (hn : 0 < n) :
    ∃ R : (Fin n → Bool) → Prop, ∀ (K : Type) (F : List (Rule (Fin n ⊕ K))), Short F →
      (∀ x, Allows F x ↔ R x) → 2 ^ n < 3 * n * F.length := by
  apply Classical.byContradiction
  intro none
  have small : ∀ R : (Fin n → Bool) → Prop, ∃ (K : Type) (F : List (Rule (Fin n ⊕ K))),
      Short F ∧ F.length ≤ 2 ^ n / (3 * n) ∧ ∀ x, Allows F x ↔ R x := by
    intro R
    apply Classical.byContradiction
    intro no
    refine none ⟨R, fun K F short eq => Nat.lt_of_not_le fun le => no ⟨K, F, short, ?_, eq⟩⟩
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact le
  have h := sets_need_rules_any n (2 ^ n / (3 * n)) hn small
  have hm : 3 * n * (2 ^ n / (3 * n)) ≤ 2 ^ n := Nat.mul_div_le _ _
  generalize 2 ^ n / (3 * n) = m at h hm
  have pos : 0 < 2 ^ n := Nat.pos_pow_of_pos n (by decide)
  by_cases m0 : m = 0
  · subst m0
    have : 1 < 2 ^ (2 ^ n) := Nat.one_lt_two_pow (by omega)
    rw [Nat.mul_zero, Nat.pow_zero] at h
    omega
  · have lt : (2 * (n + 3 * m) + 1) ^ (3 * m) < (2 ^ n) ^ (3 * m) :=
      pow_lt (base_small hn (by omega) hm) (by omega)
    rw [← Nat.pow_mul] at lt
    have le : 2 ^ (n * (3 * m)) ≤ 2 ^ (2 ^ n) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← Nat.mul_assoc, Nat.mul_comm n 3]
      exact hm
    omega

/-! ### Long rules -/

/-- The weight of a list of rules. Every rule counts one, and every piece that it names counts one
more. -/
def weight : List (Rule I) → Nat
  | [] => 0
  | c :: F => c.length + 1 + weight F

/-- The rules written one after the other, with an empty slot after every rule. -/
def spell : List (Rule I) → List (Option (I × Bool))
  | [] => []
  | c :: F => c.map some ++ none :: spell F

theorem spell_length : ∀ F : List (Rule I), (spell F).length = weight F
  | [] => rfl
  | c :: F => by
    rw [spell, weight, List.length_append, List.length_map, List.length_cons, spell_length F]
    omega

/-- Read the rules again. The second argument is the part of the current rule that has been read
already. A rule that does not end is left out. -/
def unspell : List (Option (I × Bool)) → Rule I → List (Rule I)
  | [], _ => []
  | none :: l, c => c :: unspell l []
  | some a :: l, c => unspell l (c ++ [a])

theorem unspell_rule : ∀ (c d : Rule I) (l : List (Option (I × Bool))),
    unspell (c.map some ++ none :: l) d = (d ++ c) :: unspell l []
  | [], d, l => by rw [List.append_nil]; rfl
  | a :: c, d, l => by
    show unspell (c.map some ++ none :: l) (d ++ [a]) = _
    rw [unspell_rule c (d ++ [a]) l, List.append_assoc]
    rfl

theorem unspell_rest (a : I × Bool) : ∀ (k : Nat) (c : Rule I),
    unspell (List.replicate k (some a)) c = []
  | 0, _ => rfl
  | k + 1, c => unspell_rest a k (c ++ [a])

theorem unspell_spell (a : I × Bool) (k : Nat) : ∀ F : List (Rule I),
    unspell (spell F ++ List.replicate k (some a)) [] = F
  | [] => unspell_rest a k []
  | c :: F => by
    rw [spell, List.append_assoc, List.cons_append, unspell_rule, unspell_spell a k F]
    rfl

/-- **Light rules make few machines.** With `k` two-position pieces, at least one, and rules of any
length with weight at most `M`, at most `(2 k + 1) ^ M` different sets of legal states are
possible. -/
theorem light_machines_few [Listed I] (i : I) (M : Nat) :
    ∃ T : List ((I → Bool) → Prop), T.length = (2 * size I + 1) ^ M ∧
      ∀ F : List (Rule I), weight F ≤ M → Meets F ∈ T := by
  refine ⟨(wordsOf (letters I) M).map fun w => Meets (unspell w []), ?_, ?_⟩
  · rw [List.length_map, wordsOf_length, letters_length]
  · intro F light
    have code : (spell F ++ List.replicate (M - weight F) (some (i, true))).length = M := by
      rw [List.length_append, List.length_replicate, spell_length]
      omega
    refine List.mem_map.2 ⟨spell F ++ List.replicate (M - weight F) (some (i, true)), ?_, ?_⟩
    · have mem := mem_wordsOf (all := letters I)
        (spell F ++ List.replicate (M - weight F) (some (i, true))) fun o _ => mem_letters o
      rw [code] at mem
      exact mem
    · rw [unspell_spell]

theorem hiddenNames_weight : ∀ (F : List (Rule (V ⊕ K))), (hiddenNames F).length ≤ weight F
  | [] => Nat.zero_le _
  | c :: F => by
    have ih := hiddenNames_weight F
    have le := List.length_filterMap_le (fun l : (V ⊕ K) × Bool => match l.1 with
      | .inl _ => none
      | .inr k => some k) c
    unfold hiddenNames at ih ⊢
    rw [List.bind_cons, List.length_append, weight]
    omega

theorem rename_weight (r : I → J) : ∀ F : List (Rule I), weight (rename r F) = weight F
  | [] => rfl
  | c :: F => by
    show (c.map fun l => (r l.1, l.2)).length + 1 + weight (rename r F) = _
    rw [List.length_map, rename_weight r F]
    rfl

/-- **Long rules do not help.** For every `n` there is a set `R` of positions of `n` visible pieces
such that every machine for it has rules of weight more than `2 ^ n / (n + 2)`. The rules may name
any number of pieces, and there may be any collection of hidden pieces. -/
theorem some_set_needs_heavy_rules (n : Nat) :
    ∃ R : (Fin n → Bool) → Prop, ∀ (K : Type) (F : List (Rule (Fin n ⊕ K))),
      (∀ x, Allows F x ↔ R x) → 2 ^ n < (n + 2) * weight F := by
  apply Classical.byContradiction
  intro none
  have small : ∀ R : (Fin n → Bool) → Prop, ∃ (K : Type) (F : List (Rule (Fin n ⊕ K))),
      weight F ≤ 2 ^ n / (n + 2) ∧ ∀ x, Allows F x ↔ R x := by
    intro R
    apply Classical.byContradiction
    intro no
    refine none ⟨R, fun K F eq => Nat.lt_of_not_le fun le => no ⟨K, F, ?_, eq⟩⟩
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact le
  have hM : (n + 2) * (2 ^ n / (n + 2)) ≤ 2 ^ n := Nat.mul_div_le _ _
  generalize 2 ^ n / (n + 2) = M at small hM
  have pos : n < 2 ^ n := below_pow n
  by_cases M0 : M = 0
  · -- Without rules everything is allowed, so the empty set has no machine.
    subst M0
    obtain ⟨K, F, light, eq⟩ := small fun _ => False
    have e : F = [] := by
      cases F with
      | nil => rfl
      | cons c F => rw [weight] at light; omega
    subst e
    exact (eq fun _ => false).1 ⟨fun _ => false, meets_nil⟩
  · obtain ⟨T, hT, mem⟩ := light_machines_few (I := Fin n ⊕ Fin M) (.inr ⟨0, by omega⟩) M
    have h := sets_in_list n (T.map fun L x => ∃ h : Fin M → Bool, L (join x h)) (by
      intro R
      obtain ⟨K, F, light, eq⟩ := small R
      obtain ⟨r, hr⟩ := named_hidden F (by omega)
        (Nat.le_trans (hiddenNames_weight F) light)
      exact List.mem_map.2 ⟨Meets (rename r F), mem _ (by rw [rename_weight]; exact light),
        funext fun x => propext ((hr x).trans (eq x))⟩)
    rw [List.length_map, hT, size_sum, size_fin, size_fin] at h
    have base : 2 * (n + M) + 1 < 2 ^ (n + 2) := by
      have e : 2 ^ (n + 2) = 2 ^ n * 4 := Nat.pow_add 2 n 2
      have two : 2 * M ≤ (n + 2) * M := Nat.mul_le_mul_right M (by omega)
      omega
    have lt : (2 * (n + M) + 1) ^ M < (2 ^ (n + 2)) ^ M := pow_lt base (by omega)
    rw [← Nat.pow_mul] at lt
    have le : 2 ^ ((n + 2) * M) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) hM
    omega

/-! ### Switching pieces off -/

/-- Pieces are switched off one at a time, from `h` down to `g`, in exactly `m` moves. Every state
on the way belongs to `L`. -/
inductive Sink (L : (T → Bool) → Prop) (h : T → Bool) : Nat → (T → Bool) → Prop
  | stay : L h → Sink L h 0 h
  | off {m f g} (i : T) : Sink L h m f → f i = true → g i = false → (∀ j, j ≠ i → g j = f j) →
      L g → Sink L h (m + 1) g

section Sinks

variable {L : (T → Bool) → Prop} {h f g : T → Bool} {m m' : Nat}

theorem Sink.start (p : Sink L h m g) : L h := by
  induction p with
  | stay a => exact a
  | off _ _ _ _ _ _ ih => exact ih

theorem Sink.finish (p : Sink L h m g) : L g := by
  cases p <;> assumption

/-- A piece that is on at the end was on all the time. -/
theorem Sink.was_on (p : Sink L h m g) : ∀ i, g i = true → h i = true := by
  induction p with
  | stay _ => exact fun _ hi => hi
  | off i _ _ offi rest _ ih =>
    intro j hj
    by_cases e : j = i
    · rw [e, offi] at hj
      exact Bool.noConfusion hj
    · exact ih j ((rest j e).symm.trans hj)

theorem Sink.trans (p : Sink L h m f) (q : Sink L f m' g) : Sink L h (m + m') g := by
  induction q with
  | stay _ => exact p
  | off i _ a b c d ih => exact .off i ih a b c d

/-- Switch off pieces in one part `T` of a larger collection `K`. The map `put` writes a state of
the part into a state of the whole. -/
theorem Sink.embed {M : (K → Bool) → Prop} (put : (T → Bool) → K → Bool) (ι : T → K)
    (at_part : ∀ f i, put f (ι i) = f i)
    (away : ∀ f f' j, (∀ i, j ≠ ι i) → put f j = put f' j) (p : Sink L h m g)
    (ok : ∀ f, L f → (∀ i, g i = true → f i = true) → (∀ i, f i = true → h i = true) →
      M (put f)) : Sink M (put h) m (put g) := by
  have go : ∀ {m g}, Sink L h m g → ∀ g0 : T → Bool, (∀ i, g0 i = true → g i = true) →
      (∀ f, L f → (∀ i, g0 i = true → f i = true) → (∀ i, f i = true → h i = true) →
        M (put f)) → Sink M (put h) m (put g) := by
    intro m g p
    induction p with
    | stay a => exact fun g0 le ok => .stay (ok _ a le fun _ hi => hi)
    | @off m f g i p on offi rest lg ih =>
      intro g0 le ok
      have gf : ∀ j, g j = true → f j = true := by
        intro j hj
        by_cases e : j = i
        · rw [e, offi] at hj
          exact Bool.noConfusion hj
        · exact (rest j e).symm.trans hj
      refine .off (ι i) (ih g0 (fun j hj => gf j (le j hj)) ok) ((at_part f i).trans on)
        ((at_part g i).trans offi) ?_ (ok g lg le fun j hj => p.was_on j (gf j hj))
      intro j hj
      by_cases e : ∃ i', j = ι i'
      · obtain ⟨i', e⟩ := e
        have ne : i' ≠ i := fun c => hj (e.trans (congrArg ι c))
        rw [e, at_part, at_part]
        exact rest i' ne
      · exact away g f j fun i' c => e ⟨i', c⟩
  exact go p g (fun _ hi => hi) ok

end Sinks

/-! ### A tree that reads visible pieces -/

instance unitListed : Listed Unit := ⟨[()], fun _ => List.mem_cons_self _ _⟩

/-- A tree of hidden pieces that reads the visible pieces `e 0`, `e 1` and so on. There is one
hidden piece for every beginning of a word of `k` letters. The state `span x y` switches on all
words in which every letter is shown by `x` or by `y`. So `span x x` is a single branch. The last
two facts say that the hidden pieces never jam. They can be switched off one at a time until only
the branch of `x` is left, and if the root is not needed, until nothing is left. -/
structure Reader {k : Nat} (e : Fin k → V) where
  T : Type
  listed : Listed T
  D : List (Rule (V ⊕ T))
  root : T
  leaf : (Fin k → Bool) → T
  span : (V → Bool) → (V → Bool) → T → Bool
  pieces : size T + 1 = 2 ^ (k + 1)
  count : D.length + 2 = 2 ^ (k + 1)
  short : Short D
  empty : ∀ x, Meets D (join x fun _ => false)
  left : ∀ x y, Meets D (join x (span x y))
  right : ∀ x y, Meets D (join y (span x y))
  root_on : ∀ x y, span x y root = true
  leaf_on : ∀ x y w, span x y (leaf w) = true → ∀ i, w i = x (e i) ∨ w i = y (e i)
  leaf_own : ∀ x, span x x (leaf fun i => x (e i)) = true
  sink : ∀ x h, Meets D (join x h) → h root = true →
    ∃ m, m ≤ size T ∧ Sink (fun h => Meets D (join x h)) h m (span x x)
  clear : ∀ x h, Meets D (join x h) →
    ∃ m, m ≤ size T ∧ Sink (fun h => Meets D (join x h)) h m fun _ => false

/-- The state of a tree with the root at `r` and the two smaller trees at `s` and `t`. -/
def tree (r : Bool) (s t : T → Bool) : Unit ⊕ (T ⊕ T) → Bool
  | .inl _ => r
  | .inr (.inl i) => s i
  | .inr (.inr i) => t i

theorem tree_eta (h : Unit ⊕ (T ⊕ T) → Bool) :
    tree (h (.inl ())) (fun i => h (.inr (.inl i))) (fun i => h (.inr (.inr i))) = h := by
  funext i
  rcases i with _ | i | i <;> rfl

/-- The rules of a tree: two rules for the root and the rules of the two smaller trees. -/
def treeRules (a : V) (root : T) (D : List (Rule (V ⊕ T))) :
    List (Rule (V ⊕ (Unit ⊕ (T ⊕ T)))) :=
  [(.inr (.inl ()), false), (.inl a, true), (.inr (.inr (.inl root)), true)] ::
  [(.inr (.inl ()), false), (.inl a, false), (.inr (.inr (.inr root)), true)] ::
  (rename (relabel fun i => .inr (.inl i)) D ++ rename (relabel fun i => .inr (.inr i)) D)

theorem treeRules_iff (a : V) (root : T) (D : List (Rule (V ⊕ T))) (x : V → Bool) (r : Bool)
    (s t : T → Bool) : Meets (treeRules a root D) (join x (tree r s t)) ↔
      (r = false ∨ x a = true ∨ s root = true) ∧ (r = false ∨ x a = false ∨ t root = true) ∧
      Meets D (join x s) ∧ Meets D (join x t) := by
  unfold treeRules
  rw [meets_cons, meets_cons, meets_append, meets_relabel, meets_relabel, holds_three, holds_three]
  exact Iff.rfl

/-- **Every word of visible pieces has a tree that reads it and never jams.** -/
theorem reader : ∀ (k : Nat) (e : Fin k → V), Nonempty (Reader e)
  | 0, e => ⟨{
      T := Unit
      listed := inferInstance
      D := []
      root := ()
      leaf := fun _ => ()
      span := fun _ _ _ => true
      pieces := rfl
      count := rfl
      short := short_nil
      empty := fun _ => meets_nil
      left := fun _ _ => meets_nil
      right := fun _ _ => meets_nil
      root_on := fun _ _ => rfl
      leaf_on := fun _ _ _ _ i => i.elim0
      leaf_own := fun _ => rfl
      sink := fun x h _ on => ⟨0, Nat.zero_le _, by
        have e : h = fun _ => true := funext fun _ => on
        rw [e]
        exact .stay meets_nil⟩
      clear := fun x h a => by
        cases b : h () with
        | false =>
          have e : h = fun _ => false := funext fun _ => b
          rw [e]
          exact ⟨0, Nat.zero_le _, .stay meets_nil⟩
        | true =>
          exact ⟨0 + 1, Nat.le_refl _, .off () (.stay a) b rfl (fun j hj => absurd rfl hj)
            meets_nil⟩ }⟩
  | k + 1, e => by
    obtain ⟨⟨T, _, D, root, leaf, span, pieces, count, short, empty, left, right, root_on, leaf_on,
      leaf_own, sink, clear⟩⟩ := reader k fun i => e i.succ
    have leg := treeRules_iff (e 0) root D
    have part0 : ∀ (r : Bool) (t f f' : T → Bool) (j : Unit ⊕ (T ⊕ T)),
        (∀ i, j ≠ .inr (.inl i)) → tree r f t j = tree r f' t j := by
      intro r t f f' j hj
      rcases j with _ | j | j
      · rfl
      · exact absurd rfl (hj j)
      · rfl
    have part1 : ∀ (r : Bool) (s f f' : T → Bool) (j : Unit ⊕ (T ⊕ T)),
        (∀ i, j ≠ .inr (.inr i)) → tree r s f j = tree r s f' j := by
      intro r s f f' j hj
      rcases j with _ | j | j
      · rfl
      · rfl
      · exact absurd rfl (hj j)
    have gate : ∀ (b : Bool) (x : V → Bool) (s : T → Bool), Meets D (join x s) →
        Meets D (join x fun i => b && s i) := by
      intro b x s h
      cases b
      · exact empty x
      · exact h
    have dark : tree false (fun _ : T => false) (fun _ => false) = fun _ => false := by
      funext i
      rcases i with _ | i | i <;> rfl
    have whole : size (Unit ⊕ (T ⊕ T)) = 1 + (size T + size T) := by
      rw [size_sum, size_sum]
      rfl
    exact ⟨{
      T := Unit ⊕ (T ⊕ T)
      listed := inferInstance
      D := treeRules (e 0) root D
      root := .inl ()
      leaf := fun w =>
        .inr (bif w 0 then .inr (leaf fun i => w i.succ) else .inl (leaf fun i => w i.succ))
      span := fun x y => tree true (fun i => (!x (e 0) || !y (e 0)) && span x y i)
        (fun i => (x (e 0) || y (e 0)) && span x y i)
      pieces := by
        rw [whole, Nat.pow_succ]
        omega
      count := by
        unfold treeRules
        rw [List.length_cons, List.length_cons, List.length_append, rename_length, rename_length,
          Nat.pow_succ]
        omega
      short := short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3)
        (short_append (rename_short _ short) (rename_short _ short)))
      empty := fun x => by
        rw [← dark]
        exact (leg x _ _ _).2 ⟨Or.inl rfl, Or.inl rfl, empty x, empty x⟩
      left := fun x y => by
        refine (leg x _ _ _).2 ⟨Or.inr ?_, Or.inr ?_, gate _ x _ (left x y), gate _ x _ (left x y)⟩
        · rw [root_on]
          cases x (e 0) <;> cases y (e 0) <;> simp
        · rw [root_on]
          cases x (e 0) <;> cases y (e 0) <;> simp
      right := fun x y => by
        refine (leg y _ _ _).2
          ⟨Or.inr ?_, Or.inr ?_, gate _ y _ (right x y), gate _ y _ (right x y)⟩
        · rw [root_on]
          cases x (e 0) <;> cases y (e 0) <;> simp
        · rw [root_on]
          cases x (e 0) <;> cases y (e 0) <;> simp
      root_on := fun _ _ => rfl
      leaf_on := fun x y w h => by
        have both : (w 0 = x (e 0) ∨ w 0 = y (e 0)) ∧
            span x y (leaf fun i => w i.succ) = true := by
          have h0 : tree true (fun i => (!x (e 0) || !y (e 0)) && span x y i)
              (fun i => (x (e 0) || y (e 0)) && span x y i) (.inr (bif w 0 then
                .inr (leaf fun i => w i.succ) else .inl (leaf fun i => w i.succ))) = true := h
          revert h0
          cases w 0 with
          | false =>
            intro h
            have h' : ((!x (e 0) || !y (e 0)) && span x y (leaf fun i => w i.succ)) = true := h
            revert h'
            cases x (e 0) <;> cases y (e 0) <;> simp
          | true =>
            intro h
            have h' : ((x (e 0) || y (e 0)) && span x y (leaf fun i => w i.succ)) = true := h
            revert h'
            cases x (e 0) <;> cases y (e 0) <;> simp
        intro i
        refine Fin.cases both.1 (fun j => ?_) i
        exact leaf_on x y _ both.2 j
      leaf_own := fun x => by
        have own := leaf_own x
        show tree true (fun i => (!x (e 0) || !x (e 0)) && span x x i)
          (fun i => (x (e 0) || x (e 0)) && span x x i) (.inr (bif x (e 0) then
            .inr (leaf fun i => x (e i.succ)) else .inl (leaf fun i => x (e i.succ)))) = true
        cases x (e 0)
        · exact own
        · exact own
      sink := fun x h a on => by
        rw [← tree_eta h] at a ⊢
        rw [on] at a ⊢
        generalize (fun i => h (.inr (.inl i))) = s at a ⊢
        generalize (fun i => h (.inr (.inr i))) = t at a ⊢
        obtain ⟨r0, r1, ds, dt⟩ := (leg x true s t).1 a
        cases b : x (e 0) with
        | false =>
          have rs : s root = true := by
            rcases r0 with c | c | c
            · exact Bool.noConfusion c
            · exact Bool.noConfusion (b.symm.trans c)
            · exact c
          obtain ⟨m1, h1, p1⟩ := clear x t dt
          obtain ⟨m0, h0, p0⟩ := sink x s ds rs
          have q1 := p1.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
            (fun f => tree true s f) (fun i => .inr (.inr i)) (fun _ _ => rfl) (part1 true s)
            fun f hf _ _ => (leg x true s f).2 ⟨Or.inr (Or.inr rs), Or.inr (Or.inl b), ds, hf⟩
          have q0 := p0.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
            (fun f => tree true f fun _ => false) (fun i => .inr (.inl i)) (fun _ _ => rfl)
            (part0 true _) fun f hf le _ => (leg x true f _).2
              ⟨Or.inr (Or.inr (le root (root_on x x))), Or.inr (Or.inl b), hf, empty x⟩
          have last : tree true (fun i => (!x (e 0) || !x (e 0)) && span x x i)
              (fun i => (x (e 0) || x (e 0)) && span x x i) =
                tree true (span x x) fun _ => false := by
            rw [b]
            rfl
          refine ⟨m1 + m0, by rw [whole]; omega, ?_⟩
          show Sink _ _ _ (tree true (fun i => (!x (e 0) || !x (e 0)) && span x x i)
            fun i => (x (e 0) || x (e 0)) && span x x i)
          rw [last]
          exact q1.trans q0
        | true =>
          have rt : t root = true := by
            rcases r1 with c | c | c
            · exact Bool.noConfusion c
            · exact Bool.noConfusion (b.symm.trans c)
            · exact c
          obtain ⟨m0, h0, p0⟩ := clear x s ds
          obtain ⟨m1, h1, p1⟩ := sink x t dt rt
          have q0 := p0.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
            (fun f => tree true f t) (fun i => .inr (.inl i)) (fun _ _ => rfl) (part0 true t)
            fun f hf _ _ => (leg x true f t).2 ⟨Or.inr (Or.inl b), Or.inr (Or.inr rt), hf, dt⟩
          have q1 := p1.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
            (fun f => tree true (fun _ => false) f) (fun i => .inr (.inr i)) (fun _ _ => rfl)
            (part1 true _) fun f hf le _ => (leg x true _ f).2
              ⟨Or.inr (Or.inl b), Or.inr (Or.inr (le root (root_on x x))), empty x, hf⟩
          have last : tree true (fun i => (!x (e 0) || !x (e 0)) && span x x i)
              (fun i => (x (e 0) || x (e 0)) && span x x i) =
                tree true (fun _ => false) (span x x) := by
            rw [b]
            rfl
          refine ⟨m0 + m1, by rw [whole]; omega, ?_⟩
          show Sink _ _ _ (tree true (fun i => (!x (e 0) || !x (e 0)) && span x x i)
            fun i => (x (e 0) || x (e 0)) && span x x i)
          rw [last]
          exact q0.trans q1
      clear := fun x h a => by
        rw [← tree_eta h] at a ⊢
        generalize h (.inl ()) = r at a ⊢
        generalize (fun i => h (.inr (.inl i))) = s at a ⊢
        generalize (fun i => h (.inr (.inr i))) = t at a ⊢
        obtain ⟨_, _, ds, dt⟩ := (leg x r s t).1 a
        have first : ∃ m, m ≤ 1 ∧ Sink (fun h => Meets (treeRules (e 0) root D) (join x h))
            (tree r s t) m (tree false s t) := by
          cases r with
          | false => exact ⟨0, Nat.zero_le _, .stay a⟩
          | true =>
            refine ⟨0 + 1, Nat.le_refl _, .off (.inl ()) (.stay a) rfl rfl ?_
              ((leg x false s t).2 ⟨Or.inl rfl, Or.inl rfl, ds, dt⟩)⟩
            intro j hj
            rcases j with _ | j | j
            · exact absurd rfl hj
            · rfl
            · rfl
        obtain ⟨m, hm, p⟩ := first
        obtain ⟨m0, h0, p0⟩ := clear x s ds
        obtain ⟨m1, h1, p1⟩ := clear x t dt
        have q0 := p0.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
          (fun f => tree false f t) (fun i => .inr (.inl i)) (fun _ _ => rfl) (part0 false t)
          fun f hf _ _ => (leg x false f t).2 ⟨Or.inl rfl, Or.inl rfl, hf, dt⟩
        have q1 := p1.embed (M := fun h => Meets (treeRules (e 0) root D) (join x h))
          (fun f => tree false (fun _ => false) f) (fun i => .inr (.inr i)) (fun _ _ => rfl)
          (part1 false _) fun f hf _ _ =>
            (leg x false _ f).2 ⟨Or.inl rfl, Or.inl rfl, empty x, hf⟩
        have all := (p.trans q0).trans q1
        rw [← dark]
        exact ⟨m + m0 + m1, by rw [whole]; omega, all⟩ }⟩

/-! ### The puzzle of a set of positions -/

/-- The puzzle whose positions are the members of `R`. A move changes one visible piece and stays in
`R`. -/
def onePiece (R : (V → Bool) → Prop) : Puzzle {x // R x} where
  move x y := OneMove x.1 y.1
  changes _ h := by
    obtain ⟨_, ne, _⟩ := h
    exact ne rfl

open Classical in
/-- The window shows the visible pieces. It does not matter what it shows in a state that is not
legal, and there it shows `x0`. -/
noncomputable def window {R : (V → Bool) → Prop} (x0 : {x // R x}) (s : V ⊕ K → Bool) :
    {x // R x} := if h : R fun v => s (.inl v) then ⟨fun v => s (.inl v), h⟩ else x0

theorem join_eta (s : V ⊕ K → Bool) : join (fun v => s (.inl v)) (fun k => s (.inr k)) = s := by
  funext i
  cases i <;> rfl

theorem window_join {R : (V → Bool) → Prop} (x0 : {x // R x}) {x : V → Bool} (hx : R x)
    (h : K → Bool) : window x0 (join x h) = ⟨x, hx⟩ := dif_pos hx

/-- **Four facts make a machine the puzzle of a set.** The rules allow only positions of `R`. Every
position of `R` has a home state. From every legal state the hidden pieces can be switched off one
at a time until the home state is reached. And any two positions of `R` that differ in one piece
have a common state of the hidden pieces. -/
theorem visible_plays {F : List (Rule (V ⊕ K))} {R : (V → Bool) → Prop} (x0 : {x // R x})
    (home : (V → Bool) → K → Bool) (M : Nat) (fit : ∀ x h, Meets F (join x h) → R x)
    (fill : ∀ x, R x → Meets F (join x (home x)))
    (rest : ∀ x h, Meets F (join x h) →
      ∃ m, m ≤ M ∧ Sink (fun h => Meets F (join x h)) h m (home x))
    (shared : ∀ x y, R x → R y → OneMove x y → ∃ h, Meets F (join x h) ∧ Meets F (join y h)) :
    Plays (Meets F) (window x0) (onePiece R) (2 * M + 1) := by
  have sinks : ∀ {x h m g}, Sink (fun h => Meets F (join x h)) h m g →
      Play (Meets F) (window x0) (join x h) 0 m (join x g) := by
    intro x h m g p
    induction p with
    | stay a => exact .stay a
    | @off m f g i _ on offi same lg ih =>
      refine .still ih ⟨.inr i, ?_, ?_⟩ lg rfl
      · show g i ≠ f i
        rw [on, offi]
        simp
      · intro j hj
        cases j with
        | inl v => rfl
        | inr k => exact same k fun e => hj (congrArg Sum.inr e)
  have step : ∀ x y, (hx : R x) → (hy : R y) → OneMove x y → ∃ m, m ≤ 2 * M + 1 ∧
      Play (Meets F) (window x0) (join x (home x)) 1 m (join y (home y)) := by
    intro x y hx hy move
    obtain ⟨h, a, b⟩ := shared x y hx hy move
    obtain ⟨m1, h1, p1⟩ := rest x h a
    obtain ⟨m2, h2, p2⟩ := rest y h b
    have one : OneMove (join x h) (join y h) := by
      obtain ⟨i, ne, same⟩ := move
      refine ⟨.inl i, ne, fun j hj => ?_⟩
      cases j with
      | inl v => exact same v fun e => hj (congrArg Sum.inl e)
      | inr k => rfl
    have change : window x0 (join y h) ≠ window x0 (join x h) := by
      rw [window_join x0 hx, window_join x0 hy]
      intro e
      obtain ⟨i, ne, _⟩ := move
      exact ne (congrFun (congrArg Subtype.val e) i)
    have all := (Play.turn (sinks p1).symm one b change).trans (sinks p2)
    exact ⟨m1 + 1 + m2, by omega, all⟩
  have follow : ∀ {p k q}, (onePiece R).Route p k q → ∃ m, m ≤ k * (2 * M + 1) ∧
      Play (Meets F) (window x0) (join p.1 (home p.1)) k m (join q.1 (home q.1)) := by
    intro p k q r
    induction r with
    | stay => exact ⟨0, Nat.zero_le _, .stay (fill p.1 p.2)⟩
    | @move k q r _ h ih =>
      obtain ⟨m, hm, play⟩ := ih
      obtain ⟨m', hm', play'⟩ := step q.1 r.1 q.2 r.2 h
      refine ⟨m + m', ?_, play.trans play'⟩
      rw [Nat.succ_mul]
      omega
  have legal : ∀ s, Meets F s → R fun v => s (.inl v) := by
    intro s ls
    rw [← join_eta s] at ls
    exact fit _ _ ls
  have shown_by : ∀ s, (ls : Meets F s) → window x0 s = ⟨fun v => s (.inl v), legal s ls⟩ :=
    fun s ls => dif_pos (legal s ls)
  have go_home : ∀ s, Meets F s → ∃ m, m ≤ M ∧ Play (Meets F) (window x0) s 0 m
      (join (window x0 s).1 (home (window x0 s).1)) := by
    intro s ls
    rw [shown_by s ls]
    have ls' : Meets F (join (fun v => s (.inl v)) fun k => s (.inr k)) := by
      rw [join_eta]
      exact ls
    obtain ⟨m, hm, p⟩ := rest _ _ ls'
    have play := sinks p
    rw [join_eta] at play
    exact ⟨m, hm, play⟩
  have complete : ∀ k s t, Meets F s → Meets F t →
      (onePiece R).Route (window x0 s) k (window x0 t) →
      ∃ m, m ≤ (k + 3) * (2 * M + 1) ∧ Play (Meets F) (window x0) s k m t := by
    intro k s t ls lt route
    obtain ⟨m1, h1, p1⟩ := go_home s ls
    obtain ⟨m2, h2, p2⟩ := follow route
    obtain ⟨m3, h3, p3⟩ := go_home t lt
    have all := (p1.trans p2).trans p3.symm
    rw [Nat.zero_add, Nat.add_zero] at all
    refine ⟨_, ?_, all⟩
    rw [Nat.add_mul]
    omega
  have sound : ∀ {k m s t}, Play (Meets F) (window x0) s k m t →
      (onePiece R).Route (window x0 s) k (window x0 t) := by
    intro k m s t play
    induction play with
    | stay _ => exact .stay
    | still _ _ _ r ih =>
      rw [r]
      exact ih
    | @turn k _ t u p move lu r ih =>
      refine .move ih ?_
      rw [shown_by t p.finish, shown_by u lu] at r ⊢
      obtain ⟨i, ne, same⟩ := move
      cases i with
      | inl v => exact ⟨v, ne, fun j hj => same (.inl j) fun e => hj (Sum.inl.inj e)⟩
      | inr k =>
        refine absurd (Subtype.ext ?_) r
        funext v
        exact same (.inl v) (by simp)
  refine ⟨?_, ?_, complete⟩
  · intro p
    exact ⟨join p.1 (home p.1), fill p.1 p.2, window_join x0 p.2 _⟩
  · intro k s t ls lt
    exact ⟨fun ⟨_, play⟩ => sound play, fun route =>
      let ⟨m, _, play⟩ := complete k s t ls lt route
      ⟨m, play⟩⟩

/-! ### Every set has a machine -/

theorem holds_one {a : I × Bool} {s : I → Bool} : Holds [a] s ↔ s a.1 = a.2 := by
  constructor
  · intro ⟨l, hl, e⟩
    rw [List.mem_singleton.1 hl] at e
    exact e
  · intro e
    exact ⟨a, List.mem_cons_self _ _, e⟩

theorem meets_map {f : J → Rule I} {l : List J} {s : I → Bool} :
    Meets (l.map f) s ↔ ∀ a, a ∈ l → Holds (f a) s := by
  constructor
  · intro all a ha
    exact all _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro all c hc
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
    exact e ▸ all a ha

/-- The states of three groups of hidden pieces side by side. -/
def three {A B C : Type} (f : A → Bool) (g : B → Bool) (h : C → Bool) : A ⊕ (B ⊕ C) → Bool
  | .inl a => f a
  | .inr (.inl b) => g b
  | .inr (.inr c) => h c

theorem three_eta {A B C : Type} (s : A ⊕ (B ⊕ C) → Bool) :
    three (fun a => s (.inl a)) (fun b => s (.inr (.inl b))) (fun c => s (.inr (.inr c))) = s := by
  funext i
  rcases i with a | b | c <;> rfl

/-- When `x` and `y` differ in one piece, a position that agrees everywhere with `x` or with `y` is
one of the two. -/
theorem no_third {x y w : V → Bool} (move : OneMove x y) (h : ∀ v, w v = x v ∨ w v = y v) :
    w = x ∨ w = y := by
  obtain ⟨i, _, same⟩ := move
  have others : ∀ v, v ≠ i → w v = x v := fun v hv =>
    (h v).elim id fun e => e.trans (same v hv)
  rcases h i with e | e
  · refine Or.inl (funext fun v => ?_)
    by_cases c : v = i
    · rw [c]; exact e
    · exact others v c
  · refine Or.inr (funext fun v => ?_)
    by_cases c : v = i
    · rw [c]; exact e
    · exact (others v c).trans (same v c).symm

open Classical in
/-- **Every set of positions is a machine, and the third root is enough.** Let `n` be at least 1 and
let `t` be a third of `n`, rounded up. Take any set `R` of positions of `n` visible two-position
pieces, with at least one position. There is a machine with exactly `6 · 2 ^ t - 3` hidden pieces
and at most `2 ^ n + 6 · 2 ^ t` rules that name at most three pieces each. Its rules allow exactly
the positions in `R`, and it is the puzzle in which one visible piece moves at a time and the
position stays in `R`. So the hidden pieces never block a move. -/
theorem every_set (n t : Nat) (hn : 0 < n) (ht : n ≤ 3 * t) (R : (Fin n → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin n ⊕ K))), Short F ∧
      size K = 6 * 2 ^ t - 3 ∧ F.length ≤ 2 ^ n + 6 * 2 ^ t ∧ (∀ x, Allows F x ↔ R x) ∧
      ∀ x0 : {x // R x}, Plays (Meets F) (window x0) (onePiece R) (12 * 2 ^ t - 5) := by
  -- Three trees read the first, the second and the last third of the visible pieces.
  let e : Nat → Fin t → Fin n := fun j i => ⟨min (j * t + i.val) (n - 1), by omega⟩
  have hit : ∀ v, (∃ i, e 0 i = v) ∨ (∃ i, e 1 i = v) ∨ ∃ i, e 2 i = v := by
    intro v
    have hv := v.isLt
    by_cases a : v.val < t
    · refine Or.inl ⟨⟨v.val, a⟩, Fin.ext ?_⟩
      show min (0 * t + v.val) (n - 1) = v.val
      omega
    · by_cases b : v.val < 2 * t
      · refine Or.inr (Or.inl ⟨⟨v.val - t, by omega⟩, Fin.ext ?_⟩)
        show min (1 * t + (v.val - t)) (n - 1) = v.val
        omega
      · refine Or.inr (Or.inr ⟨⟨v.val - 2 * t, by omega⟩, Fin.ext ?_⟩)
        show min (2 * t + (v.val - 2 * t)) (n - 1) = v.val
        omega
  obtain ⟨⟨T0, _, D0, root0, leaf0, span0, hT0, hD0, short0, _, left0, right0, on0, leaf_on0, own0,
    sink0, _⟩⟩ := reader t (e 0)
  obtain ⟨⟨T1, _, D1, root1, leaf1, span1, hT1, hD1, short1, _, left1, right1, on1, leaf_on1, own1,
    sink1, _⟩⟩ := reader t (e 1)
  obtain ⟨⟨T2, _, D2, root2, leaf2, span2, hT2, hD2, short2, _, left2, right2, on2, leaf_on2, own2,
    sink2, _⟩⟩ := reader t (e 2)
  -- One more rule for every position outside the set.
  let bad : List (Fin n → Bool) := (settings (fins n)).filter fun w => decide (¬ R w)
  have mem_bad : ∀ w, w ∈ bad ↔ ¬ R w := by
    intro w
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.1 h).2
    · intro h
      exact List.mem_filter.2 ⟨mem_settings _ _ fun i _ => fins_complete n i, decide_eq_true h⟩
  have bad_length : bad.length ≤ 2 ^ n := by
    have h := List.length_filter_le (fun w => decide (¬ R w)) (settings (fins n))
    rw [settings_length, fins_length] at h
    exact h
  let in1 : T1 → T0 ⊕ (T1 ⊕ T2) := fun i => .inr (.inl i)
  let in2 : T2 → T0 ⊕ (T1 ⊕ T2) := fun i => .inr (.inr i)
  let close : (Fin n → Bool) → Rule (Fin n ⊕ (T0 ⊕ (T1 ⊕ T2))) := fun w =>
    [(.inr (.inl (leaf0 fun i => w (e 0 i))), false),
      (.inr (in1 (leaf1 fun i => w (e 1 i))), false),
      (.inr (in2 (leaf2 fun i => w (e 2 i))), false)]
  let F : List (Rule (Fin n ⊕ (T0 ⊕ (T1 ⊕ T2)))) :=
    [(.inr (.inl root0), true)] :: [(.inr (in1 root1), true)] :: [(.inr (in2 root2), true)] ::
      (rename (relabel .inl) D0 ++ (rename (relabel in1) D1 ++
        (rename (relabel in2) D2 ++ bad.map close)))
  have short : Short F := by
    have one : 1 ≤ 3 := by decide
    refine short_cons one (short_cons one (short_cons one
      (short_append (rename_short _ short0) (short_append (rename_short _ short1)
        (short_append (rename_short _ short2) ?_)))))
    intro c hc
    obtain ⟨w, _, h⟩ := List.mem_map.1 hc
    rw [← h]
    exact Nat.le_refl 3
  have pieces : size (T0 ⊕ (T1 ⊕ T2)) = size T0 + (size T1 + size T2) := by
    rw [size_sum, size_sum]
  -- The rules in words.
  have legal : ∀ (x : Fin n → Bool) (f0 : T0 → Bool) (f1 : T1 → Bool) (f2 : T2 → Bool),
      Meets F (join x (three f0 f1 f2)) ↔
        f0 root0 = true ∧ f1 root1 = true ∧ f2 root2 = true ∧ Meets D0 (join x f0) ∧
        Meets D1 (join x f1) ∧ Meets D2 (join x f2) ∧ ∀ w, ¬ R w →
          f0 (leaf0 fun i => w (e 0 i)) = false ∨ f1 (leaf1 fun i => w (e 1 i)) = false ∨
          f2 (leaf2 fun i => w (e 2 i)) = false := by
    intro x f0 f1 f2
    show Meets (_ :: _ :: _ :: (_ ++ (_ ++ (_ ++ _)))) _ ↔ _
    rw [meets_cons, meets_cons, meets_cons, meets_append, meets_append, meets_append,
      meets_relabel, meets_relabel, meets_relabel, meets_map, holds_one, holds_one, holds_one]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl ?_)))))
    constructor
    · intro all w hw
      exact holds_three.1 (all w ((mem_bad w).2 hw))
    · intro all w hw
      exact holds_three.2 (all w ((mem_bad w).1 hw))
  let home : (Fin n → Bool) → T0 ⊕ (T1 ⊕ T2) → Bool := fun x =>
    three (span0 x x) (span1 x x) (span2 x x)
  have fit : ∀ x h, Meets F (join x h) → R x := by
    intro x h meets
    rw [← three_eta h] at meets
    obtain ⟨r0, r1, r2, m0, m1, m2, closed⟩ := (legal _ _ _ _).1 meets
    apply Classical.byContradiction
    intro no
    obtain ⟨_, _, p0⟩ := sink0 x _ m0 r0
    obtain ⟨_, _, p1⟩ := sink1 x _ m1 r1
    obtain ⟨_, _, p2⟩ := sink2 x _ m2 r2
    rcases closed x no with h | h | h
    · exact Bool.noConfusion (h.symm.trans (p0.was_on _ (own0 x)))
    · exact Bool.noConfusion (h.symm.trans (p1.was_on _ (own1 x)))
    · exact Bool.noConfusion (h.symm.trans (p2.was_on _ (own2 x)))
  -- The branches of `x` and `y` may be on together when `x` and `y` are neighbors in the set.
  have together : ∀ x y, (∀ w, (∀ v, w v = x v ∨ w v = y v) → R w) → ∀ w, ¬ R w →
      span0 x y (leaf0 fun i => w (e 0 i)) = false ∨ span1 x y (leaf1 fun i => w (e 1 i)) = false ∨
      span2 x y (leaf2 fun i => w (e 2 i)) = false := by
    intro x y all w no
    cases a0 : span0 x y (leaf0 fun i => w (e 0 i)) with
    | false => exact Or.inl rfl
    | true =>
      cases a1 : span1 x y (leaf1 fun i => w (e 1 i)) with
      | false => exact Or.inr (Or.inl rfl)
      | true =>
        cases a2 : span2 x y (leaf2 fun i => w (e 2 i)) with
        | false => exact Or.inr (Or.inr rfl)
        | true =>
          refine absurd (all w fun v => ?_) no
          rcases hit v with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
          · exact h ▸ leaf_on0 x y _ a0 i
          · exact h ▸ leaf_on1 x y _ a1 i
          · exact h ▸ leaf_on2 x y _ a2 i
  have fill : ∀ x, R x → Meets F (join x (home x)) := by
    intro x hx
    refine (legal x _ _ _).2 ⟨on0 x x, on1 x x, on2 x x, left0 x x, left1 x x, left2 x x,
      together x x fun w h => ?_⟩
    have e : w = x := funext fun v => (h v).elim id id
    exact e ▸ hx
  have shared : ∀ x y, R x → R y → OneMove x y →
      ∃ h, Meets F (join x h) ∧ Meets F (join y h) := by
    intro x y hx hy move
    have closed := together x y fun w h => by
      rcases no_third move h with e | e
      · exact e ▸ hx
      · exact e ▸ hy
    exact ⟨three (span0 x y) (span1 x y) (span2 x y),
      (legal x _ _ _).2 ⟨on0 x y, on1 x y, on2 x y, left0 x y, left1 x y, left2 x y, closed⟩,
      (legal y _ _ _).2 ⟨on0 x y, on1 x y, on2 x y, right0 x y, right1 x y, right2 x y, closed⟩⟩
  have down : ∀ {A : Type} {f h : A → Bool}, (∀ i, f i = true → h i = true) →
      ∀ i, h i = false → f i = false := by
    intro A f h le i hi
    cases a : f i with
    | false => rfl
    | true => exact Bool.noConfusion (hi.symm.trans (le i a))
  have rest : ∀ x h, Meets F (join x h) → ∃ m, m ≤ size (T0 ⊕ (T1 ⊕ T2)) ∧
      Sink (fun h => Meets F (join x h)) h m (home x) := by
    intro x h meets
    rw [← three_eta h] at meets ⊢
    generalize (fun a => h (.inl a)) = f0 at meets ⊢
    generalize (fun b => h (.inr (.inl b))) = f1 at meets ⊢
    generalize (fun c => h (.inr (.inr c))) = f2 at meets ⊢
    obtain ⟨r0, r1, r2, m0, m1, m2, closed⟩ := (legal _ _ _ _).1 meets
    obtain ⟨k0, h0, p0⟩ := sink0 x _ m0 r0
    obtain ⟨k1, h1, p1⟩ := sink1 x _ m1 r1
    obtain ⟨k2, h2, p2⟩ := sink2 x _ m2 r2
    have le0 := down p0.was_on
    have le1 := down p1.was_on
    have q0 := p0.embed (M := fun h => Meets F (join x h)) (fun f => three f f1 f2) .inl
      (fun _ _ => rfl) (fun f f' j hj => by
        rcases j with j | j | j
        · exact absurd rfl (hj j)
        · rfl
        · rfl) fun f hf up lo => (legal x f f1 f2).2 ⟨up _ (on0 x x), r1, r2, hf, m1, m2,
          fun w no => (closed w no).imp (down lo _) id⟩
    have q1 := p1.embed (M := fun h => Meets F (join x h)) (fun f => three (span0 x x) f f2) in1
      (fun _ _ => rfl) (fun f f' j hj => by
        rcases j with j | j | j
        · rfl
        · exact absurd rfl (hj j)
        · rfl) fun f hf up lo => (legal x _ f f2).2 ⟨on0 x x, up _ (on1 x x), r2, left0 x x, hf, m2,
          fun w no => (closed w no).imp (le0 _) (Or.imp (down lo _) id)⟩
    have q2 := p2.embed (M := fun h => Meets F (join x h))
      (fun f => three (span0 x x) (span1 x x) f) in2
      (fun _ _ => rfl) (fun f f' j hj => by
        rcases j with j | j | j
        · rfl
        · rfl
        · exact absurd rfl (hj j)) fun f hf up lo => (legal x _ _ f).2
          ⟨on0 x x, on1 x x, up _ (on2 x x), left0 x x, left1 x x, hf,
          fun w no => (closed w no).imp (le0 _) (Or.imp (le1 _) (down lo _))⟩
    exact ⟨k0 + k1 + k2, by rw [pieces]; omega, (q0.trans q1).trans q2⟩
  have count : size (T0 ⊕ (T1 ⊕ T2)) = 6 * 2 ^ t - 3 := by
    rw [pieces]
    omega
  have moves : 2 * size (T0 ⊕ (T1 ⊕ T2)) + 1 = 12 * 2 ^ t - 5 := by
    rw [count]
    omega
  refine ⟨T0 ⊕ (T1 ⊕ T2), inferInstance, F, short, count, ?_, fun x =>
    ⟨fun ⟨h, meets⟩ => fit x h meets, fun hx => ⟨home x, fill x hx⟩⟩, fun x0 => ?_⟩
  · show List.length (_ :: _ :: _ :: (_ ++ (_ ++ (_ ++ _)))) ≤ _
    simp only [List.length_cons, List.length_append, rename_length, List.length_map]
    omega
  · have plays := visible_plays x0 home (size (T0 ⊕ (T1 ⊕ T2))) fit fill rest shared
    rw [moves] at plays
    exact plays

/-! ### The third root law -/

/-- A property that holds at 0 and fails later fails for the first time somewhere. -/
theorem last_time {Q : Nat → Prop} (h0 : Q 0) : ∀ N, ¬ Q N → ∃ M, Q M ∧ ¬ Q (M + 1)
  | 0, h => absurd h0 h
  | N + 1, h => by
    by_cases q : Q N
    · exact ⟨N, q, h⟩
    · exact last_time h0 N q

/-- **Some puzzles need many hidden pieces.** There is a set `R` of positions of `n` visible pieces
such that every machine for it with `k` hidden pieces has `2 ^ n ≤ (2 (n + k) + 1) ^ 3`. Each rule
may name three pieces, and the number of rules does not matter. -/
theorem some_set_needs_many_pieces (n : Nat) :
    ∃ R : (Fin n → Bool) → Prop, ∀ (K : Type) [Listed K] (F : List (Rule (Fin n ⊕ K))), Short F →
      (∀ x, Allows F x ↔ R x) → 2 ^ n ≤ (2 * (n + size K) + 1) ^ 3 := by
  have grows : ∀ {a b : Nat}, a ≤ b → (2 * (n + a) + 1) ^ 3 ≤ (2 * (n + b) + 1) ^ 3 :=
    fun h => Nat.pow_le_pow_left (by omega) 3
  by_cases h0 : (2 * (n + 0) + 1) ^ 3 < 2 ^ n
  · have far : ¬ (2 * (n + 2 ^ n) + 1) ^ 3 < 2 ^ n := by
      have h1 : 2 * (n + 2 ^ n) + 1 ≤ (2 * (n + 2 ^ n) + 1) ^ 3 := by
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_pow_of_pos 2 (by omega))
      omega
    obtain ⟨M, yes, no⟩ :=
      last_time (Q := fun k => (2 * (n + k) + 1) ^ 3 < 2 ^ n) h0 (2 ^ n) far
    apply Classical.byContradiction
    intro none
    refine absurd (sets_need_pieces n M fun R => ?_) (Nat.not_le.2 yes)
    apply Classical.byContradiction
    intro bad
    refine none ⟨R, fun K _ F short eq => ?_⟩
    by_cases hk : size K ≤ M
    · obtain ⟨G, shortG, eqG⟩ := more_hidden F short hk
      exact absurd ⟨G, shortG, fun x => (eqG x).trans (eq x)⟩ bad
    · exact Nat.le_trans (Nat.not_lt.1 no) (grows (by omega))
  · exact ⟨fun _ => True, fun K _ F _ _ =>
      Nat.le_trans (Nat.not_lt.1 h0) (grows (Nat.zero_le _))⟩

/-- **The third root law.** Let there be `3 t` visible pieces, `t` at least 1, and let every rule
name at most three pieces. Then `6 · 2 ^ t - 3` hidden pieces are enough for every set of
positions. And some set needs at least `(2 ^ t - 1) / 2 - 3 t` hidden pieces, however many rules
are used. -/
theorem third_root (t : Nat) (ht : 0 < t) :
    (∀ R : (Fin (3 * t) → Bool) → Prop, ∃ (K : Type) (_ : Listed K)
      (F : List (Rule (Fin (3 * t) ⊕ K))),
      Short F ∧ size K = 6 * 2 ^ t - 3 ∧ ∀ x, Allows F x ↔ R x) ∧
    ∃ R : (Fin (3 * t) → Bool) → Prop, ∀ (K : Type) [Listed K]
      (F : List (Rule (Fin (3 * t) ⊕ K))), Short F → (∀ x, Allows F x ↔ R x) →
      2 ^ t ≤ 2 * (3 * t + size K) + 1 := by
  constructor
  · intro R
    obtain ⟨K, listed, F, short, pieces, _, eq, _⟩ :=
      every_set (3 * t) t (by omega) (Nat.le_refl _) R
    exact ⟨K, listed, F, short, pieces, eq⟩
  · obtain ⟨R, hard⟩ := some_set_needs_many_pieces (3 * t)
    refine ⟨R, fun K _ F short eq => ?_⟩
    have h := hard K F short eq
    rw [Nat.mul_comm 3 t, Nat.pow_mul] at h
    apply Classical.byContradiction
    intro lt
    have h' := pow_lt (Nat.not_le.1 lt) (k := 3) (by decide)
    rw [Nat.mul_comm 3 t] at h'
    omega

/-! ### Puzzles with any kind of move -/

/-- **Rules are needed for puzzles.** Fix `k` two-position pieces and a reading of their states as
positions `0` to `N - 1`. If every puzzle on these positions whose moves can be undone is played
with at most `m` rules that name at most three pieces each, then `2 ^ (N (N - 1) / 2)` is at most
`(2 k + 1) ^ (3 m)`. -/
theorem puzzles_need_rules (N m : Nat) [Listed I] (read : (I → Bool) → Fin N)
    (all : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ (F : List (Rule I)) (d : Nat),
      Short F ∧ F.length ≤ m ∧ Plays (Meets F) read Z d) :
    2 ^ (N * (N - 1) / 2) ≤ (2 * size I + 1) ^ (3 * m) := by
  rw [← pairs_eq]
  by_cases hN : N ≤ 1
  · have e : pairs N = 0 := by
      have c : N = 0 ∨ N = 1 := by omega
      rcases c with c | c <;> subst c <;> rfl
    rw [e]
    exact Nat.pos_pow_of_pos _ (by omega)
  · -- Two positions have different states, so there is a piece.
    obtain ⟨F0, d0, _, _, plays0⟩ :=
      all (wired N (n := 0) fun _ => false) (wired_undoable N _)
    obtain ⟨s, _, hs⟩ := plays0.shows ⟨0, by omega⟩
    obtain ⟨t, _, ht⟩ := plays0.shows ⟨1, by omega⟩
    have piece : ∃ i, s i ≠ t i := by
      apply Classical.byContradiction
      intro none
      have e : s = t := funext fun i => Classical.byContradiction fun h => none ⟨i, h⟩
      rw [e, ht] at hs
      exact absurd (congrArg Fin.val hs) (by simp)
    obtain ⟨i, _⟩ := piece
    obtain ⟨T, hT, mem⟩ := few_machines i m
    rw [← hT]
    have pick := fun x : Fin (pairs N) → Bool => all (wired N x) (wired_undoable N x)
    refine names_needed (pairs N) (fun x => Meets (Classical.choose (pick x))) T ?_ ?_
    · intro x y e
      obtain ⟨d1, _, _, h1⟩ := Classical.choose_spec (pick x)
      obtain ⟨d2, _, _, h2⟩ := Classical.choose_spec (pick y)
      have e' : Meets (Classical.choose (pick x)) = Meets (Classical.choose (pick y)) := e
      rw [e'] at h1
      exact wired_inj (Nat.le_refl _) (one_puzzle h1 h2)
    · intro x
      obtain ⟨d1, short, few, _⟩ := Classical.choose_spec (pick x)
      exact mem _ short few

/-- **Some puzzles on `N` positions need many rules.** Fix `k` two-position pieces, a reading of
their states as positions `0` to `N - 1`, and a number `b` with `2 k + 1 ≤ 2 ^ b`. There is a
puzzle on these positions whose moves can be undone and which needs at least
`N (N - 1) / 2 / (3 b)` rules that name at most three pieces each. -/
theorem some_puzzle_needs_many_rules (N b : Nat) [Listed I] (read : (I → Bool) → Fin N)
    (pos : 0 < b) (hb : 2 * size I + 1 ≤ 2 ^ b) :
    ∃ Z : Puzzle (Fin N), Z.Undoable ∧ ∀ (F : List (Rule I)) (d : Nat), Short F →
      Plays (Meets F) read Z d → N * (N - 1) / 2 ≤ 3 * b * F.length := by
  apply Classical.byContradiction
  intro none
  have big : 0 < N * (N - 1) / 2 := by
    apply Nat.pos_of_ne_zero
    intro zero
    refine none ⟨wired N (n := 0) fun _ => false, wired_undoable N _, fun F d _ _ => ?_⟩
    rw [zero]
    exact Nat.zero_le _
  have h := digits (puzzles_need_rules N ((N * (N - 1) / 2 - 1) / (3 * b)) read fun Z undo => by
    apply Classical.byContradiction
    intro no
    refine none ⟨Z, undo, fun F d short plays => Nat.le_of_not_lt fun lt =>
      no ⟨F, d, short, ?_, plays⟩⟩
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    omega) hb
  have le := Nat.mul_div_le (N * (N - 1) / 2 - 1) (3 * b)
  omega

/-- **Pieces are needed for puzzles.** Fix `k` two-position pieces and a reading of their states as
positions `0` to `N - 1`. If every puzzle on these positions whose moves can be undone is played
with rules that name at most three pieces each, then `N (N - 1) / 2` is at most `(2 k + 1) ^ 3`,
however many rules are used. -/
theorem puzzles_need_pieces (N : Nat) [Listed I] (read : (I → Bool) → Fin N)
    (all : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ (F : List (Rule I)) (d : Nat),
      Short F ∧ Plays (Meets F) read Z d) :
    N * (N - 1) / 2 ≤ (2 * size I + 1) ^ 3 := by
  rw [← pairs_eq]
  obtain ⟨T, hT, mem⟩ := small_machines_few I
  have pick := fun x : Fin (pairs N) → Bool => all (wired N x) (wired_undoable N x)
  have h := names_needed (pairs N) (fun x => Meets (Classical.choose (pick x))) T (by
    intro x y e
    obtain ⟨d1, _, h1⟩ := Classical.choose_spec (pick x)
    obtain ⟨d2, _, h2⟩ := Classical.choose_spec (pick y)
    have e' : Meets (Classical.choose (pick x)) = Meets (Classical.choose (pick y)) := e
    rw [e'] at h1
    exact wired_inj (Nat.le_refl _) (one_puzzle h1 h2)) (by
    intro x
    obtain ⟨d1, short, _⟩ := Classical.choose_spec (pick x)
    exact mem _ short)
  rw [hT] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

end SwitchCount

#print axioms SwitchCount.least_switches
#print axioms SwitchCount.pair_box
#print axioms SwitchCount.switches_needed
#print axioms SwitchCount.switches_for_collection
#print axioms SwitchCount.sets_need_rules
#print axioms SwitchCount.piece_needed
#print axioms SwitchCount.some_set_needs_many_rules
#print axioms SwitchCount.some_set_needs_heavy_rules
#print axioms SwitchCount.every_set
#print axioms SwitchCount.third_root
#print axioms SwitchCount.puzzles_need_rules
#print axioms SwitchCount.some_puzzle_needs_many_rules
#print axioms SwitchCount.puzzles_need_pieces
