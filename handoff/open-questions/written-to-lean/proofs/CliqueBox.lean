-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import UniversalPuzzle
import SwitchCount
/-!
A small box that plays every puzzle on N positions whose moves can be undone.

The box has one switch for every pair of positions. Set the switches once, and the box is the
puzzle in which the chosen pairs are joined by a move. It also has one piece for every position.
Two position pieces may be on together only when the switch of their pair is on, and at least one
position piece is on. The box shows the least position whose piece is on. So the legal states are
the nonempty groups of positions that are all joined to each other.

The rule "at least one is on" names N pieces. It is cut into rules on three pieces with N - 3
helpers. This is done in two ways, as a chain and as a balanced tree.

What is proved, for N at least 3:

* `clique_box`. The box with the chain has N (N - 1) / 2 switches, 2 N - 3 other pieces and
  N (N - 1) / 2 + N - 2 rules that name at most three pieces each. Every setting of its switches is
  a puzzle, and every puzzle has exactly one setting. A play with k changes of the reading needs at
  most (k + 3) (2 N - 3) moves of pieces.
* `exact_plays`. Take any setting and any two legal states. There is a play with exactly k changes
  of the reading if and only if the puzzle has a solution with exactly k moves between the two
  readings. So the helpers and the other position pieces never block a move.
* `fibers`. Every position is shown by some legal state, and all legal states with the same reading
  are connected by moves that keep the reading.
* `reading_is_least`. The reading of a legal state is the least position whose piece is on.
* `balanced_box`. The box with the tree has the same numbers of switches, pieces and rules. One
  move of the puzzle needs at most 2 log₂ N + 2 moves of pieces between clean states. In a clean
  state only one position piece is on, and only the helpers above it. Between any two legal states
  at most 2 (2 N - 3) moves are added once, however long the solution is.
* `chain_slow`. In the box with the chain a single move of the puzzle can need N - 1 moves of
  pieces, also between clean states.
* `no_fewer_switches`. No box that plays all these puzzles has fewer than N (N - 1) / 2 switches.
  This is `switches_needed` of SwitchCount.lean. It holds for any legal states and any reading.

`small_boxes` is the box for one, two or three positions, with N pieces besides the switches, no
helpers and N (N - 1) / 2 + 1 rules.

`Puzzle`, `Route`, `Rule`, `Short`, `Play`, `Plays`, `Setting` and `size` are those of
UniversalPuzzle.lean, where `one_box` does the same with N² switches and about 12 N² other pieces.
`wired N σ` is the puzzle that a setting describes. It comes from SwitchCount.lean, where `pair_box`
has the least number of switches but again about 12 N² other pieces.

How the proof works. From every legal state hidden moves lead to the clean state with the same
reading: first the helpers move, then the other position pieces are switched off. To go from u to v
the piece of v is switched on, the helpers move, and the piece of u is switched off. Exactly one of
these moves changes the reading. In the other direction, the larger one of two neighbouring states
contains both readings, so they are joined by a move.

What is not covered. This is logic only, without solid parts, friction or tolerance. Nothing says
that 2 N - 3 other pieces or the number of rules are least possible, or that 2 log₂ N is.

The states without helpers are the cliques of a graph, and the long rule is cut as in Lemma 3.5 of
Gopalan, Kolaitis, Maneva and Papadimitriou, arXiv cs/0609072.

See research/universal/universal_puzzle_prior.md.
-/

namespace CliqueBox

open UniversalPuzzle SwitchCount

variable {N n : Nat}

/-! ### The long rule in short pieces -/

/-- A way to write the long rule "some position piece is on" with `n` helpers. Every helper says
that one of two things below it is on. A thing is a position piece or another helper. The root
names the things at the top. `path u` are the helpers that are on when only the position piece `u`
is on and nothing is wasted. -/
structure Split (N n : Nat) where
  root : List (Fin N ⊕ Fin n)
  left : Fin n → Fin N ⊕ Fin n
  right : Fin n → Fin N ⊕ Fin n
  path : Fin N → Fin n → Bool

/-- The position pieces stand as `x`, the helpers as `h`. Something at the top is on, and below
every helper that is on something is on. -/
structure Split.Fits (T : Split N n) (x : Fin N → Bool) (h : Fin n → Bool) : Prop where
  top : ∃ r, r ∈ T.root ∧ join x h r = true
  below : ∀ i, h i = true → join x h (T.left i) = true ∨ join x h (T.right i) = true

/-- Only the position piece `u` is on. -/
def only (u : Fin N) : Fin N → Bool := fun v => decide (v = u)

theorem only_self (u : Fin N) : only u u = true := decide_eq_true rfl

theorem only_on {u v : Fin N} (h : only u v = true) : v = u := of_decide_eq_true h

/-- What a split must satisfy to be used in a box. -/
structure Split.Good (T : Split N n) : Prop where
  short : T.root.length ≤ 3
  later : ∀ i j, T.left i = .inr j ∨ T.right i = .inr j → i < j
  fits : ∀ u, T.Fits (only u) (T.path u)

variable {T : Split N n} {x y : Fin N → Bool} {h h' : Fin n → Bool}

theorem join_mono (le : ∀ u, x u = true → y u = true) (le' : ∀ i, h i = true → h' i = true)
    (w : Fin N ⊕ Fin n) (on : join x h w = true) : join y h' w = true := by
  cases w with
  | inl u => exact le u on
  | inr i => exact le' i on

/-- More position pieces do no harm. -/
theorem Split.Fits.mono (a : T.Fits x h) (le : ∀ u, x u = true → y u = true) : T.Fits y h := by
  obtain ⟨⟨r, hr, on⟩, b⟩ := a
  refine ⟨⟨r, hr, join_mono le (fun _ e => e) r on⟩, fun i hi => ?_⟩
  exact (b i hi).imp (join_mono le (fun _ e => e) _) (join_mono le (fun _ e => e) _)

/-- The short rules say what the long rule says: some position piece is on. -/
theorem Split.Fits.some_on (good : T.Good) (a : T.Fits x h) : ∃ u, x u = true := by
  have down : ∀ d (i : Fin n), n - i.val ≤ d → h i = true → ∃ u, x u = true := by
    intro d
    induction d with
    | zero => intro i le; have := i.isLt; omega
    | succ d ih =>
      intro i le on
      have go : ∀ w, (T.left i = w ∨ T.right i = w) → join x h w = true → ∃ u, x u = true := by
        intro w hw hon
        cases w with
        | inl u => exact ⟨u, hon⟩
        | inr j =>
          have lt : i.val < j.val := good.later i j hw
          exact ih j (by have := j.isLt; omega) hon
      rcases a.below i on with b | b
      · exact go _ (.inl rfl) b
      · exact go _ (.inr rfl) b
  obtain ⟨⟨r, _, on⟩, _⟩ := a
  cases r with
  | inl u => exact ⟨u, on⟩
  | inr i => exact down _ i (Nat.le_refl _) on

/-! ### Counting helpers -/

/-- How many numbers below `t` pass the test. -/
def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => tally p t + if p t = true then 1 else 0

theorem tally_le (p : Nat → Bool) : ∀ t, tally p t ≤ t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have := tally_le p t
    unfold tally
    split <;> omega

theorem tally_mono {p q : Nat → Bool} (le : ∀ i, p i = true → q i = true) :
    ∀ t, tally p t ≤ tally q t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have := tally_mono le t
    unfold tally
    by_cases a : p t = true
    · rw [if_pos a, if_pos (le t a)]; omega
    · rw [if_neg a]; split <;> omega

/-- Two tests that are never passed together. -/
theorem tally_apart {p q : Nat → Bool} (no : ∀ i, p i = true → q i = true → False) :
    ∀ t, tally p t + tally q t ≤ t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have := tally_apart no t
    unfold tally
    by_cases a : p t = true
    · rw [if_pos a, if_neg (no t a)]; omega
    · rw [if_neg a]; split <;> omega

/-- The helpers that are on in `h'` and off in `h`, as a test on numbers. -/
def fresh (h h' : Fin n → Bool) (t : Nat) : Bool :=
  if lt : t < n then h' ⟨t, lt⟩ && !h ⟨t, lt⟩ else false

/-- The number of helpers that stand differently in `h` and `h'`. -/
def apart (h h' : Fin n → Bool) : Nat := tally (fresh h h') n + tally (fresh h' h) n

theorem apart_le (h h' : Fin n → Bool) : apart h h' ≤ n := by
  refine tally_apart (fun i a b => ?_) n
  unfold fresh at a b
  by_cases lt : i < n
  · rw [dif_pos lt] at a b
    revert a b
    cases h ⟨i, lt⟩ <;> cases h' ⟨i, lt⟩ <;> simp
  · rw [dif_neg lt] at a
    exact Bool.noConfusion a

/-! ### The states of the box -/

/-- Any two position pieces that are on belong to positions that are joined by a move. -/
def Clique (Z : Puzzle (Fin N)) (x : Fin N → Bool) : Prop :=
  ∀ p q, x p = true → x q = true → p ≠ q → Z.move p q

/-- The legal states in words. -/
structure Legal (T : Split N n) (Z : Puzzle (Fin N)) (s : Fin N ⊕ Fin n → Bool) : Prop where
  clique : Clique Z fun u => s (.inl u)
  fits : T.Fits (fun u => s (.inl u)) fun i => s (.inr i)

/-- The reading: the least position whose piece is on. -/
def reading (pos : 0 < N) (s : Fin N ⊕ Fin n → Bool) : Fin N :=
  lead ⟨0, pos⟩ (fun u => s (.inl u)) (fins N)

variable {P : Type}

theorem lead_map {Q : Type} (f : Q → P) (d : Q) (x : P → Bool) : ∀ l : List Q,
    lead (f d) x (l.map f) = f (lead d (fun q => x (f q)) l)
  | [] => rfl
  | q :: l => by
    simp only [List.map_cons, lead, lead_map f d x l]
    cases x (f q) <;> rfl

/-- The leading lamp is the least one that is on. -/
theorem lead_least : ∀ (N : Nat) (d : Fin N) (x : Fin N → Bool) (u : Fin N), x u = true →
    (∀ v, x v = true → u ≤ v) → lead d x (fins N) = u
  | 0, d, _, _, _, _ => d.elim0
  | N + 1, d, x, u, on, least => by
    show (bif x 0 then 0 else lead d x ((fins N).map Fin.succ)) = u
    cases z : x 0 with
    | true =>
      have := least 0 z
      exact Fin.ext (Nat.le_zero.1 this).symm
    | false =>
      show lead d x ((fins N).map Fin.succ) = u
      have up : ∃ w : Fin N, u = w.succ := by
        refine ⟨⟨u.val - 1, ?_⟩, ?_⟩
        · have := u.isLt
          have : u.val ≠ 0 := fun e => by
            have : u = 0 := Fin.ext e
            rw [this, z] at on
            exact Bool.noConfusion on
          omega
        · have : u.val ≠ 0 := fun e => by
            have : u = 0 := Fin.ext e
            rw [this, z] at on
            exact Bool.noConfusion on
          exact Fin.ext (by show u.val = u.val - 1 + 1; omega)
      obtain ⟨w, rfl⟩ := up
      have any : ∀ (l : List (Fin N)) (d d' : Fin (N + 1)) , w ∈ l →
          lead d x (l.map Fin.succ) = lead d' x (l.map Fin.succ) := by
        intro l d d' mem
        induction l with
        | nil => exact absurd mem (List.not_mem_nil _)
        | cons a l ih =>
          simp only [List.map_cons, lead]
          cases e : x a.succ with
          | true => rfl
          | false =>
            have ne : w ≠ a := fun c => by rw [← c, on] at e; exact Bool.noConfusion e
            exact ih ((List.mem_cons.1 mem).resolve_left ne)
      rw [any (fins N) d w.succ (fins_complete N w), lead_map]
      rw [lead_least N w (fun q => x q.succ) w on fun v hv => Nat.le_of_succ_le_succ (least _ hv)]

/-- Every state with some position piece on has a least one. -/
theorem least_on (x : Fin N → Bool) {u : Fin N} (on : x u = true) :
    ∃ v, x v = true ∧ ∀ w, x w = true → v ≤ w := by
  have go : ∀ d (u : Fin N), u.val ≤ d → x u = true → ∃ v, x v = true ∧ ∀ w, x w = true → v ≤ w := by
    intro d
    induction d with
    | zero => intro u le on; exact ⟨u, on, fun w _ => Nat.le_trans le (Nat.zero_le _)⟩
    | succ d ih =>
      intro u le on
      by_cases h : ∃ w, x w = true ∧ w.val < u.val
      · obtain ⟨w, a, b⟩ := h
        exact ih w (by omega) a
      · exact ⟨u, on, fun w hw => Nat.le_of_not_lt fun lt => h ⟨w, hw, lt⟩⟩
  exact go _ u (Nat.le_refl _) on

theorem reading_eq (pos : 0 < N) {s : Fin N ⊕ Fin n → Bool} {u : Fin N} (on : s (.inl u) = true)
    (least : ∀ v, s (.inl v) = true → u ≤ v) : reading pos s = u :=
  lead_least N _ _ u on least

/-- In a legal state the reading is a position whose piece is on, and the least one. -/
theorem reading_least (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N)
    {s : Fin N ⊕ Fin n → Bool} (a : Legal T Z s) :
    s (.inl (reading pos s)) = true ∧ ∀ v, s (.inl v) = true → reading pos s ≤ v := by
  obtain ⟨u, on⟩ := a.fits.some_on good
  obtain ⟨v, hv, least⟩ := least_on (fun u => s (.inl u)) on
  rw [reading_eq pos hv least]
  exact ⟨hv, least⟩

/-! ### Moving the helpers -/

/-- The helpers on the way from `h` to `h'`: those of `h`, and those of `h'` from number `t` on. -/
def climb (h h' : Fin n → Bool) (t : Nat) (i : Fin n) : Bool := h i || (h' i && decide (t ≤ i.val))

theorem climb_fits (good : T.Good) (a : T.Fits x h) (b : T.Fits x h') (t : Nat) :
    T.Fits x (climb h h' t) := by
  have old : ∀ i, h i = true → climb h h' t i = true := fun i e => by simp [climb, e]
  obtain ⟨⟨r, hr, on⟩, below⟩ := a
  refine ⟨⟨r, hr, join_mono (fun _ e => e) old r on⟩, fun i hi => ?_⟩
  by_cases e : h i = true
  · exact (below i e).imp (join_mono (fun _ e => e) old _) (join_mono (fun _ e => e) old _)
  · have e' : h i = false := by simpa using e
    have two : h' i = true ∧ t ≤ i.val := by simpa [climb, e'] using hi
    have go : ∀ w, (T.left i = w ∨ T.right i = w) → join x h' w = true →
        join x (climb h h' t) w = true := by
      intro w hw on
      cases w with
      | inl u => exact on
      | inr j =>
        have lt : i.val < j.val := good.later i j hw
        have on' : h' j = true := on
        have le : t ≤ j.val := by omega
        show climb h h' t j = true
        simp [climb, on', le]
    exact (b.below i two.1).imp (go _ (.inl rfl)) (go _ (.inr rfl))

theorem reading_join (pos : 0 < N) (x : Fin N → Bool) (h h' : Fin n → Bool) :
    reading pos (join x h) = reading pos (join x h') := rfl

theorem legal_join {Z : Puzzle (Fin N)} (c : Clique Z x) (f : T.Fits x h) :
    Legal T Z (join x h) := ⟨c, f⟩

/-- Helpers can be switched on one at a time, the last ones first. -/
theorem climb_play (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N) (c : Clique Z x)
    (a : T.Fits x h) (b : T.Fits x h') :
    ∃ m, m ≤ tally (fresh h h') n ∧
      Play (Legal T Z) (reading pos) (join x h) 0 m (join x (climb h h' 0)) := by
  have go : ∀ t, t ≤ n → ∃ m, m ≤ tally (fresh h h') t ∧
      Play (Legal T Z) (reading pos) (join x (climb h h' t)) 0 m (join x (climb h h' 0)) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, .stay (legal_join c (climb_fits good a b 0))⟩
    | succ t ih =>
      intro le
      obtain ⟨m, hm, play⟩ := ih (by omega)
      have lt : t < n := by omega
      have rest : ∀ j : Fin n, j ≠ ⟨t, lt⟩ → climb h h' t j = climb h h' (t + 1) j := by
        intro j hj
        have : j.val ≠ t := fun e => hj (Fin.ext e)
        have : decide (t ≤ j.val) = decide (t + 1 ≤ j.val) := decide_eq_decide.2 (by omega)
        unfold climb
        rw [this]
      by_cases f : fresh h h' t = true
      · refine ⟨m + 1, by unfold tally; rw [if_pos f]; omega, ?_⟩
        have f' := f
        unfold fresh at f'
        rw [dif_pos lt] at f'
        have g : h' ⟨t, lt⟩ = true ∧ h ⟨t, lt⟩ = false := by simpa using f'
        have first : Play (Legal T Z) (reading pos) (join x (climb h h' (t + 1))) 0 1
            (join x (climb h h' t)) := by
          refine .still (.stay (legal_join c (climb_fits good a b _))) ⟨.inr ⟨t, lt⟩, ?_, ?_⟩
            (legal_join c (climb_fits good a b _)) rfl
          · show climb h h' t ⟨t, lt⟩ ≠ climb h h' (t + 1) ⟨t, lt⟩
            simp [climb, g.1, g.2]
          · intro j hj
            cases j with
            | inl u => rfl
            | inr j => exact rest j fun e => hj (by rw [e])
        have all := first.trans play
        rw [Nat.add_comm 1 m] at all
        exact all
      · have same : climb h h' (t + 1) = climb h h' t := by
          funext j
          by_cases e : j = ⟨t, lt⟩
          · subst e
            unfold fresh at f
            rw [dif_pos lt] at f
            revert f
            unfold climb
            cases h ⟨t, lt⟩ <;> cases h' ⟨t, lt⟩ <;> simp
          · exact (rest j e).symm
        rw [same]
        exact ⟨m, by unfold tally; omega, play⟩
  obtain ⟨m, hm, play⟩ := go n (Nat.le_refl _)
  have e : climb h h' n = h := by
    funext i
    have : ¬ n ≤ i.val := by have := i.isLt; omega
    simp [climb, this]
  rw [e] at play
  exact ⟨m, hm, play⟩

theorem climb_comm (h h' : Fin n → Bool) : climb h h' 0 = climb h' h 0 := by
  funext i
  simp [climb, Bool.or_comm]

/-- **The helpers never get stuck.** While the position pieces stay, the helpers can be moved from
any legal setting to any other. Each helper that stands differently moves once. -/
theorem helpers_play (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N) (c : Clique Z x)
    (a : T.Fits x h) (b : T.Fits x h') :
    ∃ m, m ≤ apart h h' ∧ Play (Legal T Z) (reading pos) (join x h) 0 m (join x h') := by
  obtain ⟨m, hm, p⟩ := climb_play good pos c a b
  obtain ⟨m', hm', p'⟩ := climb_play good pos c b a
  rw [climb_comm] at p'
  exact ⟨m + m', Nat.add_le_add hm hm', p.trans p'.symm⟩

/-! ### Changing the reading -/

/-- One move of a piece keeps the reading or follows a move of the puzzle. -/
theorem one_step (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N)
    {s t : Fin N ⊕ Fin n → Bool} (a : Legal T Z s) (b : Legal T Z t) (m : OneMove s t)
    (ne : reading pos t ≠ reading pos s) : Z.move (reading pos s) (reading pos t) := by
  obtain ⟨i, _, rest⟩ := m
  have ra := (reading_least good pos a).1
  have rb := (reading_least good pos b).1
  have ne' : reading pos s ≠ reading pos t := fun e => ne e.symm
  by_cases hs : i = .inl (reading pos s)
  · -- The piece of the new reading did not move, so both were on before.
    have : s (.inl (reading pos t)) = true := by
      rw [← rest (.inl (reading pos t)) fun e => ne (Sum.inl.inj (e.trans hs))]
      exact rb
    exact a.clique _ _ ra this ne'
  · have : t (.inl (reading pos s)) = true := by
      rw [rest (.inl (reading pos s)) fun e => hs e.symm]
      exact ra
    exact b.clique _ _ this rb ne'

/-- Every play follows a solution of the puzzle. -/
theorem play_route (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N)
    {s t : Fin N ⊕ Fin n → Bool} {k m : Nat} (p : Play (Legal T Z) (reading pos) s k m t) :
    Z.Route (reading pos s) k (reading pos t) := by
  induction p with
  | stay _ => exact .stay
  | still p _ _ e ih => rw [e]; exact ih
  | turn p a b ne ih => exact .move ih (one_step good pos p.finish b a ne)

/-- The clean state for the position `u`: its piece is on, the helpers above it are on, and
everything else is off. -/
def clean (T : Split N n) (u : Fin N) : Fin N ⊕ Fin n → Bool := join (only u) (T.path u)

theorem clique_only (Z : Puzzle (Fin N)) (u : Fin N) : Clique Z (only u) :=
  fun _ _ a b ne => absurd ((only_on a).trans (only_on b).symm) ne

theorem clean_legal (good : T.Good) (Z : Puzzle (Fin N)) (u : Fin N) : Legal T Z (clean T u) :=
  ⟨clique_only Z u, good.fits u⟩

theorem reading_clean (pos : 0 < N) (u : Fin N) : reading pos (clean T u) = u :=
  reading_eq pos (only_self u) fun _ hv => Nat.le_of_eq (congrArg Fin.val (only_on hv).symm)

/-- **From every legal state hidden moves lead to the clean state with the same reading.** Every
piece moves at most once. -/
theorem settle (good : T.Good) {Z : Puzzle (Fin N)} (pos : 0 < N) {s : Fin N ⊕ Fin n → Bool}
    (a : Legal T Z s) : ∃ m, m ≤ N + n ∧
      Play (Legal T Z) (reading pos) s 0 m (clean T (reading pos s)) := by
  obtain ⟨on, least⟩ := reading_least good pos a
  generalize hu : reading pos s = u at on least ⊢
  have le : ∀ v, only u v = true → s (.inl v) = true := fun v hv => by rw [only_on hv]; exact on
  have big : T.Fits (fun v => s (.inl v)) (T.path u) := (good.fits u).mono le
  have es : s = join (fun v => s (.inl v)) fun i => s (.inr i) := by
    funext i; cases i <;> rfl
  obtain ⟨m1, h1, p1⟩ := helpers_play good pos a.clique a.fits big
  rw [← es] at p1
  have r1 : reading pos (join (fun v => s (.inl v)) (T.path u)) = u := hu
  obtain ⟨m2, h2, p2⟩ := change (L := Legal T Z) (read := reading pos)
    (s := join (fun v => s (.inl v)) (T.path u)) (t := clean T u) ((fins N).map Sum.inl)
    (fun i ne => by
      cases i with
      | inl v => exact List.mem_map.2 ⟨v, fins_complete N v, rfl⟩
      | inr i => exact absurd rfl ne)
    (fun f hf => by
      have sub : ∀ v, f (.inl v) = true → s (.inl v) = true := by
        intro v hv
        rcases hf (.inl v) with e | e
        · exact e.symm.trans hv
        · exact le v (e.symm.trans hv)
      have sup : ∀ v, only u v = true → f (.inl v) = true := by
        intro v hv
        rcases hf (.inl v) with e | e
        · exact e.trans (le v hv)
        · exact e.trans hv
      have same : (fun i => f (.inr i)) = T.path u := funext fun i => (hf (.inr i)).elim id id
      refine ⟨⟨fun p q hp hq => a.clique p q (sub p hp) (sub q hq), ?_⟩, ?_⟩
      · rw [same]
        exact (good.fits u).mono sup
      · rw [r1]
        exact reading_eq pos (sup u (only_self u)) fun v hv => least v (sub v hv))
  rw [List.length_map, fins_length] at h2
  have := apart_le (fun i => s (.inr i)) (T.path u)
  exact ⟨m1 + m2, by omega, p1.trans p2⟩

/-- The pieces of `u` and `v` are on. -/
def both (u v : Fin N) : Fin N → Bool := fun w => decide (w = u ∨ w = v)

theorem clique_both {Z : Puzzle (Fin N)} (undo : Z.Undoable) {u v : Fin N} (j : Z.move u v) :
    Clique Z (both u v) := by
  intro p q hp hq ne
  rcases of_decide_eq_true hp with a | a <;> rcases of_decide_eq_true hq with b | b
  · exact absurd (a.trans b.symm) ne
  · rw [a, b]; exact j
  · rw [a, b]; exact undo _ _ j
  · exact absurd (a.trans b.symm) ne

theorem reading_both (pos : 0 < N) (u v : Fin N) (h : Fin n → Bool) :
    reading pos (join (both u v) h) = if u ≤ v then u else v := by
  by_cases le : u ≤ v
  · rw [if_pos le]
    refine reading_eq pos (decide_eq_true (.inl rfl)) fun w hw => ?_
    rcases of_decide_eq_true hw with e | e
    · rw [e]; exact Nat.le_refl _
    · rw [e]; exact le
  · rw [if_neg le]
    have lt : v < u := Nat.lt_of_not_le le
    refine reading_eq pos (decide_eq_true (.inr rfl)) fun w hw => ?_
    rcases of_decide_eq_true hw with e | e
    · rw [e]; exact Nat.le_of_lt lt
    · rw [e]; exact Nat.le_refl _

theorem both_move (u v : Fin N) (ne : u ≠ v) (h : Fin n → Bool) :
    OneMove (join (only u) h) (join (both u v) h) := by
  refine ⟨.inl v, ?_, ?_⟩
  · show decide (v = u ∨ v = v) ≠ decide (v = u)
    have ne' : ¬ v = u := fun e => ne e.symm
    simp [ne']
  · intro j hj
    cases j with
    | inr i => rfl
    | inl w =>
      have : w ≠ v := fun e => hj (by rw [e])
      show decide (w = u ∨ w = v) = decide (w = u)
      simp [this]

theorem both_comm (u v : Fin N) : both u v = both v u := by
  funext w
  simp [both, or_comm]

/-- **Every move of the puzzle can be played.** Two position pieces move, and only those helpers
move that are needed for one of the two positions and not for the other. -/
theorem cross (good : T.Good) {Z : Puzzle (Fin N)} (undo : Z.Undoable) (pos : 0 < N) {u v : Fin N}
    (j : Z.move u v) : ∃ m, m ≤ apart (T.path u) (T.path v) + 2 ∧
      Play (Legal T Z) (reading pos) (clean T u) 1 m (clean T v) := by
  have ne : u ≠ v := fun e => Z.changes v (e ▸ j)
  have cb := clique_both undo j
  have fu : T.Fits (both u v) (T.path u) :=
    (good.fits u).mono fun w hw => decide_eq_true (.inl (only_on hw))
  have fv : T.Fits (both u v) (T.path v) :=
    (good.fits v).mono fun w hw => decide_eq_true (.inr (only_on hw))
  have up : OneMove (clean T u) (join (both u v) (T.path u)) := both_move u v ne _
  have down : OneMove (join (both u v) (T.path v)) (clean T v) := by
    rw [both_comm]
    exact (both_move v u (fun e => ne e.symm) _).symm
  obtain ⟨m, hm, mid⟩ := helpers_play (Z := Z) good pos cb fu fv
  have lu := clean_legal good Z u
  have lv := clean_legal good Z v
  have lb : Legal T Z (join (both u v) (T.path u)) := ⟨cb, fu⟩
  refine ⟨1 + m + 1, by omega, ?_⟩
  by_cases le : u ≤ v
  · have a := (Play.still (read := reading pos) (.stay lu) up lb
      (by rw [reading_both, if_pos le, reading_clean])).trans mid
    have b := Play.turn a down lv (by
      rw [reading_both, if_pos le, reading_clean]; exact fun e => ne e.symm)
    rw [Nat.zero_add] at b
    exact b
  · have a := (Play.turn (read := reading pos) (.stay lu) up lb
      (by rw [reading_both, if_neg le, reading_clean]; exact fun e => ne e.symm)).trans mid
    have b := Play.still a down lv (by rw [reading_both, if_neg le, reading_clean])
    rw [Nat.zero_add] at b
    exact b

/-- A solution of `k` moves is played between clean states with at most `D + 2` moves of pieces
for each move of the puzzle, if the helpers of two positions differ in at most `D` places. -/
theorem route_play (good : T.Good) {Z : Puzzle (Fin N)} (undo : Z.Undoable) (pos : 0 < N) {D : Nat}
    (near : ∀ u v, apart (T.path u) (T.path v) ≤ D) {u v : Fin N} {k : Nat} (r : Z.Route u k v) :
    ∃ m, m ≤ k * (D + 2) ∧ Play (Legal T Z) (reading pos) (clean T u) k m (clean T v) := by
  induction r with
  | stay => exact ⟨0, Nat.zero_le _, .stay (clean_legal good Z u)⟩
  | @move k q r _ j ih =>
    obtain ⟨m, hm, p⟩ := ih
    obtain ⟨m', hm', p'⟩ := cross good undo pos j
    have := near q r
    refine ⟨m + m', ?_, p.trans p'⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A solution of `k` moves is played between any two legal states that show its ends. -/
theorem route_play_any (good : T.Good) {Z : Puzzle (Fin N)} (undo : Z.Undoable) (pos : 0 < N)
    {D : Nat} (near : ∀ u v, apart (T.path u) (T.path v) ≤ D) {s t : Fin N ⊕ Fin n → Bool}
    (a : Legal T Z s) (b : Legal T Z t) {k : Nat} (r : Z.Route (reading pos s) k (reading pos t)) :
    ∃ m, m ≤ k * (D + 2) + 2 * (N + n) ∧ Play (Legal T Z) (reading pos) s k m t := by
  obtain ⟨m1, h1, p1⟩ := settle good pos a
  obtain ⟨m2, h2, p2⟩ := route_play good undo pos near r
  obtain ⟨m3, h3, p3⟩ := settle good pos b
  have p := (p1.trans p2).trans p3.symm
  rw [Nat.zero_add, Nat.add_zero] at p
  exact ⟨m1 + m2 + m3, by omega, p⟩

/-- **The box is the puzzle.** -/
theorem split_plays (good : T.Good) {Z : Puzzle (Fin N)} (undo : Z.Undoable) (pos : 0 < N) {d : Nat}
    (enough : N + n ≤ d) (two : n + 2 ≤ d) : Plays (Legal T Z) (reading pos) Z d where
  shows p := ⟨clean T p, clean_legal good Z p, reading_clean pos p⟩
  same k s t a b := ⟨fun ⟨_, p⟩ => play_route good pos p, fun r => by
    obtain ⟨m, _, p⟩ := route_play_any good undo pos (fun u v => apart_le _ _) a b r
    exact ⟨m, p⟩⟩
  quick k s t a b r := by
    obtain ⟨m, hm, p⟩ := route_play_any good undo pos (fun u v => apart_le _ _) a b r
    refine ⟨m, Nat.le_trans hm ?_, p⟩
    have h1 : k * (n + 2) ≤ k * d := Nat.mul_le_mul_left k two
    have h2 : (k + 3) * d = k * d + 3 * d := Nat.add_mul _ _ _
    omega

/-! ### The list of rules -/

/-- The pieces of a box for `N` positions: `N (N - 1) / 2` switches, one piece for each position,
and `n` helpers. -/
abbrev Piece (N n : Nat) := Fin (N * (N - 1) / 2) ⊕ (Fin N ⊕ Fin n)

theorem switch_lt {p q N : Nat} (hp : p < q) (hq : q < N) : pairs q + p < N * (N - 1) / 2 := by
  rw [← pairs_eq]
  have := pairs_step hq
  omega

/-- The switch between the position `p` and the larger position `q`. The switches are counted row
by row: first {0, 1}, then {0, 2} and {1, 2}, and so on. This is the switch that `wired` uses. -/
def switch (q : Fin N) (p : Fin q.val) : Fin (N * (N - 1) / 2) :=
  ⟨pairs q.val + p.val, switch_lt p.isLt q.isLt⟩

/-- The pieces of `p` and `q` may be on together only when their switch is on. -/
def pairRule (n : Nat) (q : Fin N) (p : Fin q.val) : Rule (Piece N n) :=
  [(.inr (.inl ⟨p.val, Nat.lt_trans p.isLt q.isLt⟩), false), (.inr (.inl q), false),
    (.inl (switch q p), true)]

/-- One rule for every pair of positions. -/
def pairRules (N n : Nat) : List (Rule (Piece N n)) :=
  (fins N).bind fun q => (fins q.val).map (pairRule n q)

/-- The helper `i` may be on only when one of the two things below it is on. -/
def helperRule (T : Split N n) (i : Fin n) : Rule (Piece N n) :=
  [(.inr (.inr i), false), (.inr (T.left i), true), (.inr (T.right i), true)]

/-- Something at the top is on. -/
def rootRule (T : Split N n) : Rule (Piece N n) := T.root.map fun r => (.inr r, true)

/-- **The box.** One rule for every pair, one rule for the root and one rule for every helper. -/
def box (T : Split N n) : List (Rule (Piece N n)) :=
  pairRules N n ++ rootRule T :: (fins n).map (helperRule T)

theorem rows_length {A : Type} : ∀ (N c : Nat) (f : Fin N → List A), (∀ q, (f q).length = q.val + c) →
    ((fins N).bind f).length = pairs N + c * N
  | 0, _, _, _ => by simp [fins, pairs]
  | N + 1, c, f, len => by
    have ih := rows_length N (c + 1) (fun q => f q.succ) fun q => by
      rw [len]; show q.val + 1 + c = _; omega
    have e : ((fins N).map Fin.succ).bind f = (fins N).bind fun q => f q.succ := by
      generalize fins N = l
      induction l with
      | nil => rfl
      | cons a l ihl => simp only [List.map_cons, List.bind_cons, ihl]
    show (((0 : Fin (N + 1)) :: (fins N).map Fin.succ).bind f).length = _
    rw [List.bind_cons, List.length_append, e, ih, len]
    show 0 + c + _ = pairs N + N + c * (N + 1)
    rw [Nat.add_mul, Nat.mul_add]
    omega

theorem pairRules_length (N n : Nat) : (pairRules N n).length = N * (N - 1) / 2 := by
  rw [← pairs_eq]
  have := rows_length N 0 (fun q => (fins q.val).map (pairRule n q)) fun q => by
    rw [List.length_map, fins_length]; rfl
  rw [Nat.zero_mul] at this
  exact this

theorem box_length (T : Split N n) : (box T).length = N * (N - 1) / 2 + n + 1 := by
  unfold box
  rw [List.length_append, List.length_cons, List.length_map, fins_length, pairRules_length]
  rfl

theorem box_short (good : T.Good) : Short (box T) := by
  refine short_append (fun c hc => ?_) (short_cons ?_ fun c hc => ?_)
  · obtain ⟨q, _, hq⟩ := List.mem_bind.1 hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    exact Nat.le_refl 3
  · unfold rootRule
    rw [List.length_map]
    exact good.short
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
    exact Nat.le_refl 3

/-- Two different position pieces are on and the switch of their positions is on. -/
theorem on_switch {σ : Fin (N * (N - 1) / 2) → Bool} (q : Fin N) (p : Fin q.val) :
    (wired N σ).move ⟨p.val, Nat.lt_trans p.isLt q.isLt⟩ q ↔ σ (switch q p) = true := by
  have e : isOn σ (number p.val q.val) = σ (switch q p) := by
    unfold isOn
    have lt := switch_lt p.isLt q.isLt
    rw [number_of_lt p.isLt, dif_pos lt]
    rfl
  constructor
  · intro m; exact e.symm.trans m.2
  · intro m
    exact ⟨fun c => Nat.ne_of_lt p.isLt (congrArg Fin.val c), e.trans m⟩

/-- The list of rules says exactly what `Legal` says in words, for every setting. -/
theorem box_legal (T : Split N n) (σ : Fin (N * (N - 1) / 2) → Bool) :
    Setting (box T) σ = Legal T (wired N σ) := by
  funext s
  apply propext
  have look : ∀ w : Fin N ⊕ Fin n,
      join (fun u => s (.inl u)) (fun i => s (.inr i)) w = s w := fun w => by cases w <;> rfl
  unfold Setting box
  rw [meets_append, meets_cons]
  constructor
  · intro ⟨pr, rt, hp⟩
    have low : ∀ p q : Fin N, p < q → s (.inl p) = true → s (.inl q) = true →
        (wired N σ).move p q := by
      intro p q lt a b
      have mem : pairRule n q ⟨p.val, lt⟩ ∈ pairRules N n :=
        List.mem_bind.2 ⟨q, fins_complete N q, List.mem_map.2 ⟨_, fins_complete _ _, rfl⟩⟩
      rcases holds_three.1 (pr _ mem) with e | e | e
      · have e' : s (.inl p) = false := e
        rw [a] at e'; exact Bool.noConfusion e'
      · have e' : s (.inl q) = false := e
        rw [b] at e'; exact Bool.noConfusion e'
      · exact (on_switch q ⟨p.val, lt⟩).2 e
    refine ⟨fun p q a b ne => ?_, ?_, fun i hi => ?_⟩
    · by_cases lt : p < q
      · exact low p q lt a b
      · have gt : q < p := Nat.lt_of_le_of_ne (Nat.le_of_not_lt lt) fun e => ne (Fin.ext e.symm)
        exact wired_undoable N σ _ _ (low q p gt b a)
    · obtain ⟨l, hl, on⟩ := rt
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
      exact ⟨r, hr, (look r).trans on⟩
    · rcases holds_three.1 (hp _ (List.mem_map.2 ⟨i, fins_complete n i, rfl⟩)) with e | e | e
      · have e' : s (.inr i) = false := e
        have hi' : s (.inr i) = true := hi
        rw [hi'] at e'; exact Bool.noConfusion e'
      · exact .inl ((look _).trans e)
      · exact .inr ((look _).trans e)
  · intro ⟨c, ⟨r, hr, on⟩, below⟩
    refine ⟨fun rule hc => ?_, ⟨(.inr r, true), List.mem_map.2 ⟨r, hr, rfl⟩, (look r).symm.trans on⟩,
      fun rule hc => ?_⟩
    · obtain ⟨q, _, hq⟩ := List.mem_bind.1 hc
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      apply holds_three.2
      have lt : p.val < N := Nat.lt_trans p.isLt q.isLt
      cases a : s (.inl ⟨p.val, lt⟩) with
      | false => exact .inl a
      | true =>
        cases b : s (.inl q) with
        | false => exact .inr (.inl b)
        | true =>
          exact .inr (.inr ((on_switch q p).1
            (c _ _ a b fun e => Nat.ne_of_lt p.isLt (congrArg Fin.val e))))
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      apply holds_three.2
      cases a : s (.inr i) with
      | false => exact .inl a
      | true => exact .inr ((below i a).imp (look _).symm.trans (look _).symm.trans)

/-- Position pieces and helpers, each listed once. -/
instance : Listed (Fin N ⊕ Fin n) where
  all := (fins N).map .inl ++ (fins n).map .inr
  complete i := by
    cases i with
    | inl u => exact List.mem_append.2 (.inl (List.mem_map.2 ⟨u, fins_complete N u, rfl⟩))
    | inr i => exact List.mem_append.2 (.inr (List.mem_map.2 ⟨i, fins_complete n i, rfl⟩))

theorem size_others (N n : Nat) : size (Fin N ⊕ Fin n) = N + n := by
  show ((fins N).map Sum.inl ++ (fins n).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map, fins_length, fins_length]

/-! ### The chain -/

/-- What stands at place `i` of the chain: the helper `i`, and at the end the last position. -/
def chainItem (h3 : 3 ≤ N) (i : Nat) : Fin N ⊕ Fin (N - 3) :=
  if h : i < N - 3 then .inr ⟨i, h⟩ else .inl ⟨N - 1, by omega⟩

/-- The long rule as a chain. The helper `i` says that the piece of some position from `i + 2` on
is on. -/
def chain (N : Nat) (h3 : 3 ≤ N) : Split N (N - 3) where
  root := [.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, chainItem h3 0]
  left i := .inl ⟨i.val + 2, by have := i.isLt; omega⟩
  right i := chainItem h3 (i.val + 1)
  path u i := decide (i.val + 2 ≤ u.val)

theorem chainItem_on (h3 : 3 ≤ N) (u : Fin N) (i : Nat) (hi : i ≤ N - 3) (le : i + 2 ≤ u.val) :
    join (only u) ((chain N h3).path u) (chainItem h3 i) = true := by
  unfold chainItem
  by_cases h : i < N - 3
  · rw [dif_pos h]
    exact decide_eq_true le
  · rw [dif_neg h]
    have := u.isLt
    exact decide_eq_true (Fin.ext (by show N - 1 = u.val; omega))

theorem chain_good (h3 : 3 ≤ N) : (chain N h3).Good where
  short := Nat.le_refl 3
  later i j h := by
    rcases h with h | h
    · exact Sum.noConfusion h
    · have h' : chainItem h3 (i.val + 1) = .inr j := h
      unfold chainItem at h'
      by_cases lt : i.val + 1 < N - 3
      · rw [dif_pos lt] at h'
        rw [← Sum.inr.inj h']
        exact Nat.lt_succ_self i.val
      · rw [dif_neg lt] at h'
        exact Sum.noConfusion h'
  fits u := by
    constructor
    · by_cases h0 : u.val = 0
      · exact ⟨_, List.mem_cons_self _ _, decide_eq_true (Fin.ext h0.symm)⟩
      · by_cases h1 : u.val = 1
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _),
            decide_eq_true (Fin.ext h1.symm)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),
            chainItem_on h3 u 0 (Nat.zero_le _) (by omega)⟩
    · intro i hi
      have le : i.val + 2 ≤ u.val := of_decide_eq_true hi
      by_cases e : i.val + 2 = u.val
      · exact .inl (decide_eq_true (Fin.ext e))
      · exact .inr (chainItem_on h3 u (i.val + 1) (by have := i.isLt; omega) (by omega))

/-! ### The balanced split -/

/-- The thing with the number `c` in the tree. The numbers from 3 to `N - 1` are helpers, and the
numbers from `N` to `2 N - 1` are positions. Below the number `a` are `2 a` and `2 a + 1`. -/
def treeItem (h3 : 3 ≤ N) (c : Nat) : Fin N ⊕ Fin (N - 3) :=
  if h : c - 3 < N - 3 then .inr ⟨c - 3, h⟩ else .inl ⟨(c - N) % N, Nat.mod_lt _ (by omega)⟩

/-- Is `a` one of the numbers q/2, q/4, q/8, ..., with at most `f` halvings? -/
def above : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, q, a => decide (a = q / 2) || above f (q / 2) a

/-- The long rule as a balanced tree. The helper `i` has the number `i + 3`, and at the top are
the numbers 3, 4 and 5. -/
def tree (N : Nat) (h3 : 3 ≤ N) : Split N (N - 3) where
  root := [treeItem h3 3, treeItem h3 4, treeItem h3 5]
  left i := treeItem h3 (2 * (i.val + 3))
  right i := treeItem h3 (2 * (i.val + 3) + 1)
  path u i := above N.log2 (N + u.val) (i.val + 3)

theorem or_on {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by simp

theorem and_on {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by simp

theorem above_half : ∀ f q a, above f q a = true → a ≤ q / 2
  | 0, _, _, h => Bool.noConfusion h
  | f + 1, q, a, h => by
    rcases or_on.1 h with h | h
    · exact Nat.le_of_eq (of_decide_eq_true h)
    · have := above_half f (q / 2) a h
      omega

theorem above_child : ∀ f q a, above f q a = true →
    ∃ c, c / 2 = a ∧ (c = q ∨ above f q c = true)
  | 0, _, _, h => Bool.noConfusion h
  | f + 1, q, a, h => by
    rcases or_on.1 h with h | h
    · exact ⟨q, (of_decide_eq_true h).symm, .inl rfl⟩
    · obtain ⟨c, e, o⟩ := above_child f (q / 2) a h
      refine ⟨c, e, .inr (or_on.2 ?_)⟩
      exact o.imp decide_eq_true id

theorem above_top : ∀ f q, 3 ≤ q → q < 3 * 2 ^ (f + 1) →
    ∃ c, 3 ≤ c ∧ c ≤ 5 ∧ (c = q ∨ above f q c = true)
  | 0, q, h3, lt => ⟨q, h3, by rw [Nat.zero_add, Nat.pow_one] at lt; omega, .inl rfl⟩
  | f + 1, q, h3, lt => by
    by_cases s : q ≤ 5
    · exact ⟨q, h3, s, .inl rfl⟩
    · obtain ⟨c, a, b, o⟩ := above_top f (q / 2) (by omega) (by
        rw [Nat.pow_succ] at lt; omega)
      refine ⟨c, a, b, .inr (or_on.2 ?_)⟩
      exact o.imp decide_eq_true id

theorem treeItem_on (h3 : 3 ≤ N) (u : Fin N) (c : Nat) (hc : 3 ≤ c)
    (o : c = N + u.val ∨ above N.log2 (N + u.val) c = true) :
    join (only u) ((tree N h3).path u) (treeItem h3 c) = true := by
  have := u.isLt
  unfold treeItem
  rcases o with rfl | o
  · rw [dif_neg (by omega)]
    refine decide_eq_true (Fin.ext ?_)
    show (N + u.val - N) % N = u.val
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt u.isLt]
  · have := above_half _ _ _ o
    rw [dif_pos (by omega)]
    show above N.log2 (N + u.val) (c - 3 + 3) = true
    rw [Nat.sub_add_cancel hc]
    exact o

theorem lt_log (N : Nat) : N < 2 ^ (N.log2 + 1) := Nat.lt_log2_self

theorem tree_good (h3 : 3 ≤ N) : (tree N h3).Good where
  short := Nat.le_refl 3
  later i j h := by
    have go : ∀ c, i.val + 3 < c → treeItem h3 c = .inr j → i < j := by
      intro c hc e
      unfold treeItem at e
      by_cases lt : c - 3 < N - 3
      · rw [dif_pos lt] at e
        rw [← Sum.inr.inj e]
        show i.val < c - 3
        omega
      · rw [dif_neg lt] at e
        exact Sum.noConfusion e
    rcases h with h | h
    · exact go _ (by omega) h
    · exact go _ (by omega) h
  fits u := by
    have := u.isLt
    constructor
    · obtain ⟨c, a, b, o⟩ := above_top N.log2 (N + u.val) (by omega) (by
        have := lt_log N; omega)
      have on := treeItem_on h3 u c a o
      refine ⟨treeItem h3 c, ?_, on⟩
      show treeItem h3 c ∈ [treeItem h3 3, treeItem h3 4, treeItem h3 5]
      have : c = 3 ∨ c = 4 ∨ c = 5 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · intro i hi
      obtain ⟨c, e, o⟩ := above_child _ _ _ hi
      have on := treeItem_on h3 u c (by omega) o
      have : c = 2 * (i.val + 3) ∨ c = 2 * (i.val + 3) + 1 := by omega
      rcases this with rfl | rfl
      · exact .inl on
      · exact .inr on

/-! ### How many helpers a move of the tree needs -/

theorem tally_or (p q : Nat → Bool) : ∀ t, tally (fun i => p i || q i) t ≤ tally p t + tally q t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have := tally_or p q t
    unfold tally
    cases p t <;> cases q t <;> simp <;> omega

theorem tally_one (a : Nat) : ∀ t, tally (fun i => decide (i + 3 = a)) t ≤ if a < t + 3 then 1 else 0
  | 0 => Nat.zero_le _
  | t + 1 => by
    have := tally_one a t
    unfold tally
    by_cases e : t + 3 = a
    · rw [if_neg (by omega)] at this
      rw [if_pos (decide_eq_true e), if_pos (by omega)]
      omega
    · rw [if_neg (by simpa using e)]
      split at this <;> split <;> omega

theorem tally_above : ∀ f q t, tally (fun i => above f q (i + 3)) t ≤ f
  | 0, q, t => by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => unfold tally; rw [if_neg (by simp [above])]; exact ih
  | f + 1, q, t => by
    have a := tally_or (fun i => decide (i + 3 = q / 2)) (fun i => above f (q / 2) (i + 3)) t
    have b := tally_one (q / 2) t
    have c := tally_above f (q / 2) t
    show tally (fun i => decide (i + 3 = q / 2) || above f (q / 2) (i + 3)) t ≤ f + 1
    split at b <;> omega

/-- In the tree, two positions need at most `2 log₂ N` different helpers. -/
theorem tree_near (h3 : 3 ≤ N) (u v : Fin N) :
    apart ((tree N h3).path u) ((tree N h3).path v) ≤ 2 * N.log2 := by
  have go : ∀ u v : Fin N, tally (fresh ((tree N h3).path u) ((tree N h3).path v)) (N - 3) ≤
      N.log2 := by
    intro u v
    refine Nat.le_trans (tally_mono (fun i hi => ?_) _) (tally_above N.log2 (N + v.val) _)
    unfold fresh at hi
    by_cases lt : i < N - 3
    · rw [dif_pos lt] at hi
      exact (and_on.1 hi).1
    · rw [dif_neg lt] at hi
      exact Bool.noConfusion hi
  have a := go u v
  have b := go v u
  unfold apart
  omega

/-! ### No helpers for up to three positions -/

/-- For up to three positions the rule is short already. -/
def plain (N : Nat) : Split N 0 where
  root := (fins N).map .inl
  left i := i.elim0
  right i := i.elim0
  path _ i := i.elim0

theorem plain_good (h3 : N ≤ 3) : (plain N).Good where
  short := by
    show ((fins N).map Sum.inl).length ≤ 3
    rw [List.length_map, fins_length]; exact h3
  later i := i.elim0
  fits u := ⟨⟨.inl u, List.mem_map.2 ⟨u, fins_complete N u, rfl⟩, only_self u⟩, fun i => i.elim0⟩

/-! ### The price of the chain -/

theorem tally_flip {p q : Nat → Bool} {j : Nat} (rest : ∀ i, i ≠ j → q i = p i) (t : Nat) :
    tally q t ≤ tally p t + 1 := by
  have a := tally_mono (p := q) (q := fun i => p i || decide (i + 3 = j + 3)) (fun i hi => by
    by_cases e : i = j
    · exact or_on.2 (.inr (decide_eq_true (by rw [e])))
    · exact or_on.2 (.inl ((rest i e).symm.trans hi))) t
  have b := tally_or p (fun i => decide (i + 3 = j + 3)) t
  have c := tally_one (j + 3) t
  split at c <;> omega

theorem tally_all {p : Nat → Bool} : ∀ t, (∀ i, i < t → p i = true) → tally p t = t
  | 0, _ => rfl
  | t + 1, all => by
    unfold tally
    rw [if_pos (all t (Nat.lt_succ_self t)), tally_all t fun i hi => all i (Nat.lt_succ_of_lt hi)]

theorem tally_none {p : Nat → Bool} (no : ∀ i, p i = false) : ∀ t, tally p t = 0
  | 0 => rfl
  | t + 1 => by unfold tally; rw [if_neg (by rw [no t]; simp), tally_none no t]

/-- Is the helper with the number `i` on? -/
def helperOn (s : Fin N ⊕ Fin n → Bool) (i : Nat) : Bool :=
  if lt : i < n then s (.inr ⟨i, lt⟩) else false

/-- How far the chain is from its state for the position 0. -/
def far (a b : Fin N) (s : Fin N ⊕ Fin n → Bool) : Nat :=
  tally (helperOn s) n + (if s (.inl b) = true then 1 else 0) + if s (.inl a) = true then 0 else 1

theorem far_step {a b : Fin N} (ne : a ≠ b) {s t : Fin N ⊕ Fin n → Bool} (m : OneMove s t) :
    far a b t ≤ far a b s + 1 := by
  obtain ⟨i, _, rest⟩ := m
  unfold far
  cases i with
  | inr j =>
    rw [rest (.inl a) (by simp), rest (.inl b) (by simp)]
    have := tally_flip (p := helperOn s) (q := helperOn t) (j := j.val) (fun i hi => by
      unfold helperOn
      by_cases lt : i < n
      · rw [dif_pos lt, dif_pos lt]
        exact rest _ fun e => hi (congrArg Fin.val (Sum.inr.inj e))
      · rw [dif_neg lt, dif_neg lt]) n
    omega
  | inl w =>
    have same : helperOn t = helperOn s := by
      funext i
      unfold helperOn
      by_cases lt : i < n
      · rw [dif_pos lt, dif_pos lt]; exact rest _ (by simp)
      · rw [dif_neg lt, dif_neg lt]
    rw [same]
    by_cases e : a = w
    · rw [rest (.inl b) fun c => ne (e.trans (Sum.inl.inj c).symm)]
      split <;> split <;> split <;> omega
    · rw [rest (.inl a) fun c => e (Sum.inl.inj c)]
      split <;> split <;> split <;> omega

theorem far_play {L : (Fin N ⊕ Fin n → Bool) → Prop} {P : Type} {read : (Fin N ⊕ Fin n → Bool) → P}
    {a b : Fin N} (ne : a ≠ b) {s t : Fin N ⊕ Fin n → Bool} {k m : Nat} (p : Play L read s k m t) :
    far a b t ≤ far a b s + m := by
  induction p with
  | stay _ => exact Nat.le_refl _
  | still _ o _ _ ih => have := far_step ne o; omega
  | turn _ o _ _ ih => have := far_step ne o; omega

theorem chainItem_helper (h3 : 3 ≤ N) {i : Nat} (lt : i < N - 3) :
    chainItem h3 i = .inr ⟨i, lt⟩ := dif_pos lt

/-- When only the last position piece is on, every helper of the chain is on. -/
theorem chain_all (h3 : 3 ≤ N) {Z : Puzzle (Fin N)} {t : Fin N ⊕ Fin (N - 3) → Bool}
    (b : Legal (chain N h3) Z t) (off : ∀ v : Fin N, v.val < N - 1 → t (.inl v) = true → False) :
    ∀ i, (lt : i < N - 3) → t (.inr ⟨i, lt⟩) = true := by
  have n0 : 0 < N := by omega
  have n1 : 1 < N := by omega
  have m0 : 0 < N - 1 := by omega
  have m1 : 1 < N - 1 := by omega
  have root : join (fun u => t (.inl u)) (fun i => t (.inr i)) (chainItem h3 0) = true := by
    obtain ⟨r, hr, o⟩ := b.fits.top
    have hr' : r = .inl ⟨0, n0⟩ ∨ r = .inl ⟨1, n1⟩ ∨ r = chainItem h3 0 := by
      have : r ∈ [Sum.inl ⟨0, n0⟩, .inl ⟨1, n1⟩, chainItem h3 0] := hr
      simpa using this
    rcases hr' with rfl | rfl | rfl
    · exact (off ⟨0, n0⟩ m0 o).elim
    · exact (off ⟨1, n1⟩ m1 o).elim
    · exact o
  intro i
  induction i with
  | zero =>
    intro lt
    rw [chainItem_helper h3 lt] at root
    exact root
  | succ i ih =>
    intro lt
    have l1 : i < N - 3 := Nat.lt_of_succ_lt lt
    have l2 : i + 2 < N := by clear root b off ih; omega
    have l3 : i + 2 < N - 1 := by clear root b off ih; omega
    rcases b.fits.below ⟨i, l1⟩ (ih l1) with o | o
    · exact (off ⟨i + 2, l2⟩ l3 o).elim
    · have o' : join (fun u => t (.inl u)) (fun i => t (.inr i)) (chainItem h3 (i + 1)) = true := o
      rw [chainItem_helper h3 lt] at o'
      exact o'

theorem far_start (h3 : 3 ≤ N) (a z : Fin N) (a0 : a.val = 0) (ne : a ≠ z) :
    far a z (clean (chain N h3) a) = 0 := by
  have on : clean (chain N h3) a (.inl a) = true := only_self a
  have off : ¬ clean (chain N h3) a (.inl z) = true := fun e => ne (only_on e).symm
  unfold far
  rw [tally_none fun i => ?_, if_neg off, if_pos on]
  unfold helperOn
  by_cases lt : i < N - 3
  · rw [dif_pos lt]
    exact decide_eq_false (by rw [a0]; exact Nat.not_succ_le_zero _)
  · rw [dif_neg lt]

/-- In the chain, every play from the clean state of the position 0 to a state that shows the last
position moves at least `N - 1` pieces. -/
theorem chain_far (N : Nat) (h3 : 3 ≤ N) (Z : Puzzle (Fin N)) (pos : 0 < N)
    {t : Fin N ⊕ Fin (N - 3) → Bool} (b : Legal (chain N h3) Z t)
    (last : (reading pos t).val = N - 1) {k m : Nat}
    (p : Play (Legal (chain N h3) Z) (reading pos) (clean (chain N h3) ⟨0, pos⟩) k m t) :
    N - 1 ≤ m := by
  obtain ⟨on, least⟩ := reading_least (chain_good h3) pos b
  have m0 : 0 < N - 1 := by omega
  have off : ∀ v : Fin N, v.val < N - 1 → t (.inl v) = true → False := fun v lt hv =>
    Nat.not_lt_of_le (last ▸ least v hv : N - 1 ≤ v.val) lt
  have all := chain_all h3 b off
  have ne : (⟨0, pos⟩ : Fin N) ≠ reading pos t := fun e =>
    Nat.ne_of_lt m0 ((congrArg Fin.val e).trans last)
  have f := far_play ne p
  rw [far_start h3 _ _ rfl ne] at f
  have stop : far ⟨0, pos⟩ (reading pos t) t = N - 3 + 1 + 1 := by
    unfold far
    rw [tally_all _ fun i hi => by unfold helperOn; rw [dif_pos hi]; exact all i hi, if_pos on,
      if_neg fun h => off ⟨0, pos⟩ m0 h]
  rw [stop] at f
  clear stop all off ne p b
  omega

/-! ### The main theorems -/

theorem fins_nodup : ∀ n, (fins n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.2 ⟨fun m => ?_, ?_⟩
    · obtain ⟨i, _, e⟩ := List.mem_map.1 m
      exact Fin.succ_ne_zero i e
    · exact List.pairwise_map.2 ((fins_nodup n).imp fun ne e => ne (Fin.succ_inj.1 e))

/-- The list of position pieces and helpers names nothing twice, so its length is their number. -/
theorem others_nodup (N n : Nat) : (Listed.all : List (Fin N ⊕ Fin n)).Nodup := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((fins_nodup N).imp fun ne e => ne (Sum.inl.inj e)),
    List.pairwise_map.2 ((fins_nodup n).imp fun ne e => ne (Sum.inr.inj e)), ?_⟩
  intro a ha b hb e
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
  exact Sum.noConfusion e

/-- The box with the switches `σ` is the puzzle `wired N σ`. -/
theorem box_plays (good : T.Good) (pos : 0 < N) {d : Nat} (enough : N + n ≤ d) (two : n + 2 ≤ d)
    (σ : Fin (N * (N - 1) / 2) → Bool) :
    Plays (Setting (box T) σ) (reading pos) (wired N σ) d := by
  rw [box_legal]
  exact split_plays good (wired_undoable N σ) pos enough two

/-- Every puzzle whose moves can be undone has exactly one setting. -/
theorem one_setting (good : T.Good) (pos : 0 < N) (Z : Puzzle (Fin N)) (undo : Z.Undoable) :
    ∃ σ : Fin (N * (N - 1) / 2) → Bool, Z = wired N σ ∧
      ∀ τ d, Plays (Setting (box T) τ) (reading pos) Z d → τ = σ := by
  have e : pairs N = N * (N - 1) / 2 := pairs_eq N
  obtain ⟨σ, hσ⟩ := wired_all (Nat.le_of_eq e) Z undo
  refine ⟨σ, hσ, fun τ d p => wired_inj (Nat.le_of_eq e.symm) ?_⟩
  exact (one_puzzle (box_plays good pos (Nat.le_add_right (N + n) 2) (by omega) τ) p).trans hσ

/-- **The clique box.** Let `N` be at least 3. The list `box (chain N _)` has
`N (N - 1) / 2 + N - 2` rules that name at most three pieces each. Besides one switch for every
pair of positions the box has `2 N - 3` pieces. For every setting `σ` of the switches it is the
puzzle `wired N σ`, in which two positions are joined by a move when their switch is on. Every
puzzle on `N` positions whose moves can be undone is played with exactly one setting. -/
theorem clique_box (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) :
    Short (box (chain N h3)) ∧
    (box (chain N h3)).length = N * (N - 1) / 2 + N - 2 ∧
    size (Fin N ⊕ Fin (N - 3)) = 2 * N - 3 ∧
    (∀ σ, Plays (Setting (box (chain N h3)) σ) (reading pos) (wired N σ) (2 * N - 3)) ∧
    ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ, Z = wired N σ ∧
      ∀ τ d, Plays (Setting (box (chain N h3)) τ) (reading pos) Z d → τ = σ :=
  ⟨box_short (chain_good h3), by rw [box_length]; omega, by rw [size_others]; omega,
    box_plays (chain_good h3) pos (by omega) (by omega), one_setting (chain_good h3) pos⟩

/-- **The balanced box.** The same numbers of switches, pieces and rules, with the long rule split
as a balanced tree. A solution of `k` moves is played with at most `k (2 log₂ N + 2)` moves of
pieces between clean states, and with at most `2 (2 N - 3)` more between any two legal states. -/
theorem balanced_box (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) :
    Short (box (tree N h3)) ∧
    (box (tree N h3)).length = N * (N - 1) / 2 + N - 2 ∧
    size (Fin N ⊕ Fin (N - 3)) = 2 * N - 3 ∧
    (∀ σ, Plays (Setting (box (tree N h3)) σ) (reading pos) (wired N σ) (2 * N - 3)) ∧
    (∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ, Z = wired N σ ∧
      ∀ τ d, Plays (Setting (box (tree N h3)) τ) (reading pos) Z d → τ = σ) ∧
    (∀ σ u v k, (wired N σ).Route u k v → ∃ m, m ≤ k * (2 * N.log2 + 2) ∧
      Play (Setting (box (tree N h3)) σ) (reading pos) (clean (tree N h3) u) k m
        (clean (tree N h3) v)) ∧
    ∀ σ s t k, Setting (box (tree N h3)) σ s → Setting (box (tree N h3)) σ t →
      (wired N σ).Route (reading pos s) k (reading pos t) →
      ∃ m, m ≤ k * (2 * N.log2 + 2) + 2 * (2 * N - 3) ∧
        Play (Setting (box (tree N h3)) σ) (reading pos) s k m t := by
  refine ⟨box_short (tree_good h3), by rw [box_length]; omega, by rw [size_others]; omega,
    box_plays (tree_good h3) pos (by omega) (by omega), one_setting (tree_good h3) pos, ?_, ?_⟩
  · intro σ u v k r
    rw [box_legal]
    exact route_play (tree_good h3) (wired_undoable N σ) pos (tree_near h3) r
  · intro σ s t k a b r
    rw [box_legal] at a b ⊢
    obtain ⟨m, hm, p⟩ := route_play_any (tree_good h3) (wired_undoable N σ) pos (tree_near h3) a b r
    exact ⟨m, by omega, p⟩

/-- **The chain is slow.** Suppose the first and the last position are joined by a move. In the box
with the chain this one move can be played from the clean state of the first position. But every
play from there to a state that shows the last position moves at least `N - 1` pieces. -/
theorem chain_slow (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) (σ : Fin (N * (N - 1) / 2) → Bool)
    (j : (wired N σ).move ⟨0, pos⟩ ⟨N - 1, by omega⟩) :
    (∃ m, Play (Setting (box (chain N h3)) σ) (reading pos) (clean (chain N h3) ⟨0, pos⟩) 1 m
      (clean (chain N h3) ⟨N - 1, by omega⟩)) ∧
    ∀ t k m, (reading pos t).val = N - 1 →
      Play (Setting (box (chain N h3)) σ) (reading pos) (clean (chain N h3) ⟨0, pos⟩) k m t →
      N - 1 ≤ m := by
  rw [box_legal]
  constructor
  · obtain ⟨m, _, p⟩ := cross (chain_good h3) (wired_undoable N σ) pos j
    exact ⟨m, p⟩
  · intro t k m last p
    exact chain_far N h3 _ pos p.finish last p

/-- **The same box for one, two or three positions.** It needs no helpers: `N` pieces besides the
switches and `N (N - 1) / 2 + 1` rules. -/
theorem small_boxes (N : Nat) (pos : 0 < N) (le : N ≤ 3) :
    Short (box (plain N)) ∧
    (box (plain N)).length = N * (N - 1) / 2 + 1 ∧
    size (Fin N ⊕ Fin 0) = N ∧
    (∀ σ, Plays (Setting (box (plain N)) σ) (reading pos) (wired N σ) (N + 2)) ∧
    ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ, Z = wired N σ ∧
      ∀ τ d, Plays (Setting (box (plain N)) τ) (reading pos) Z d → τ = σ :=
  ⟨box_short (plain_good le), box_length _, size_others N 0,
    box_plays (plain_good le) pos (by omega) (by omega), one_setting (plain_good le) pos⟩

/-- **Every hidden state is as good as any other.** Take the box with the chain or with the tree,
and any setting of the switches. From a legal state `s` to a legal state `t` there is a play with
exactly `k` changes of the reading if and only if the puzzle has a solution with exactly `k` moves
from the reading of `s` to the reading of `t`. -/
theorem exact_plays (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) (T : Split N (N - 3))
    (which : T = chain N h3 ∨ T = tree N h3) (σ : Fin (N * (N - 1) / 2) → Bool)
    (s t : Fin N ⊕ Fin (N - 3) → Bool) (a : Setting (box T) σ s) (b : Setting (box T) σ t)
    (k : Nat) : (∃ m, Play (Setting (box T) σ) (reading pos) s k m t) ↔
      (wired N σ).Route (reading pos s) k (reading pos t) := by
  have good : T.Good := by
    rcases which with rfl | rfl
    · exact chain_good h3
    · exact tree_good h3
  exact (box_plays good pos (Nat.le_add_right _ 2) (by omega) σ).same k s t a b

/-- **The states with one reading are connected.** For every setting every position is shown by
some legal state, and hidden moves lead between any two legal states with the same reading. -/
theorem fibers (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) (T : Split N (N - 3))
    (which : T = chain N h3 ∨ T = tree N h3) (σ : Fin (N * (N - 1) / 2) → Bool) (u : Fin N) :
    (∃ s, Setting (box T) σ s ∧ reading pos s = u) ∧
    ∀ s t, Setting (box T) σ s → Setting (box T) σ t → reading pos s = u → reading pos t = u →
      ∃ m, Play (Setting (box T) σ) (reading pos) s 0 m t := by
  have good : T.Good := by
    rcases which with rfl | rfl
    · exact chain_good h3
    · exact tree_good h3
  refine ⟨(box_plays good pos (Nat.le_add_right _ 2) (by omega) σ).shows u, fun s t a b hs ht => ?_⟩
  refine (exact_plays N h3 pos T which σ s t a b 0).2 ?_
  rw [hs, ht]
  exact .stay

/-- The reading of a legal state is the least position whose piece is on. -/
theorem reading_is_least (N : Nat) (h3 : 3 ≤ N) (pos : 0 < N) (T : Split N (N - 3))
    (which : T = chain N h3 ∨ T = tree N h3) (σ : Fin (N * (N - 1) / 2) → Bool)
    (s : Fin N ⊕ Fin (N - 3) → Bool) (a : Setting (box T) σ s) :
    s (.inl (reading pos s)) = true ∧ ∀ v, s (.inl v) = true → reading pos s ≤ v := by
  have good : T.Good := by
    rcases which with rfl | rfl
    · exact chain_good h3
    · exact tree_good h3
  rw [box_legal] at a
  exact reading_least good pos a

/-- **No box has fewer switches.** Take any machine with switches `S`, any pieces `I`, any legal
states for each setting, rules or not, and any reading. If every puzzle on `N` positions whose
moves can be undone is played with some setting, there are at least `N (N - 1) / 2` switches. This
is `switches_needed` of SwitchCount.lean. -/
theorem no_fewer_switches (N : Nat) {S I : Type} [Listed S] (L : (S → Bool) → (I → Bool) → Prop)
    (read : (S → Bool) → (I → Bool) → Fin N)
    (plays : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ σ d, Plays (L σ) (read σ) Z d) :
    N * (N - 1) / 2 ≤ size S := switches_needed N L read plays

end CliqueBox
