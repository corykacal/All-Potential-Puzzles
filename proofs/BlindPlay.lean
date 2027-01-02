/-!
Prepend `UniversalPuzzle.lean`.

The machine can be played with closed eyes.

`UniversalPuzzle.lean` turns every finite puzzle whose moves can be undone into a machine of
two-position pieces. A reading shows which position of the puzzle the machine is in. All other
pieces may be hidden in a closed box. This file shows that the player never has to look inside.

The player can only push pieces. A push names a piece and the position where it should go. If the
new state is not legal, the piece is blocked and nothing happens. The player is not told whether a
piece has moved. A program is a fixed list of pushes.

What is proved about the machine of `machine_plays`, for pictures of n bits and g gates:

* `blind_play`. For every route of the puzzle there is one program. Start it in any legal state
  that reads the first position, whatever the hidden pieces are doing. The player reads the
  positions of the route in their order and nothing else. So a route with k moves gives exactly k
  changes of the reading. The program always ends in one and the same state. It has
  (2 * 2^n + k + 2) (2 n + 4 g + 10) pushes.
* `blind_play_short`. If every position has only one picture, then (k + 2) (2 n + 4 g + 10) pushes
  are enough.
* `no_short_program`. In general the long search is needed. For every n there is such a machine
  with 10 n + 17 pieces, for the puzzle with two positions, on which every program that leaves the
  first position from all of its states has at least 2^n pushes.
* `blind_solution`. The same as `blind_play` in the words of `UniversalPuzzle.lean`. Every solution
  with k moves can be played with closed eyes and with exactly k changes of the reading.
* `blind_strategy`. A player who sees only the reading can follow every strategy that chooses the
  next move from the positions seen so far. Somebody may even shake the box between two moves, as
  long as the reading stays.
* `blind_box` and `blind_iff_undoable`. The box of `one_box` can be played like this for every
  puzzle. So a finite puzzle is a machine that can be played with closed eyes exactly when each of
  its moves can be undone.
* `blind_box_short`. Another box for all puzzles with N positions has short programs as well. It
  has at most 48 N² + 8 N two-position pieces and one switch for every pair of positions. A route
  with k moves takes at most (4 N + k + 2) (64 N² + 4 N) pushes.

What is proved about all machines:

* `run_play`. Running a program is always a legal play.
* `not_every_machine`. Four pieces with three short rules are the puzzle with three positions in a
  row, but this machine cannot be played with closed eyes. So a machine has to be built with care
  if nobody can look inside.
* `solve_blind` and `solve_puzzle`. If only the goal matters, and not the way, then every machine
  will do. Take any finite number of two-position pieces, any legal states and any goal. One fixed
  list of pushes leads to the goal from every state from which it can be reached at all. The player
  does not even need the reading. A puzzle that is moved by turns, like the Rubik's Cube, has no
  such list (`turns_keep_apart`), but its machine has one.
* `one_list`. The player does not even need to know the rules. For a fixed number of pieces there
  is one list of pushes that passes through the goal in every machine with these pieces, whatever
  its rules, its start and its goal are, if the goal can be reached at all.

How the proof works. Four pushes switch the piece `free` on in every legal state (`run_openUp`).
Then the player switches the gates off and writes a new picture at the covered side. If the
uncovered picture is known, the gates can be set to their right values, `free` goes off, and the
pointer swings to the new picture (`swing_right`). If the player has guessed a wrong picture or the
wrong side, some of these pushes are blocked. But then the old picture stays or the new one is
uncovered, and nothing else can happen (`swing_right_side`, `swing_wrong_side`). So the player
tries all pictures of the first position and always writes the same new picture of this position.
In the end the new picture is uncovered for certain, and the reading has not changed (`run_sweep`).
From then on everything is known.

For `blind_box_short` the positions get names of as few bits as possible. Then there are at most 2 N
pictures to try (`enough_bits`), and a circuit looks up the switch of two names (`lookup`).

For `no_short_program` the gates turn every bit around, so their right values tell the picture.
Until `free` goes off for the first time, all pushes of gates have the same effect for every
picture. So each push of `free` can find at most one picture (`search_needed`).

For `solve_blind`, give two copies of the machine the same pushes. Push along the shortest way from
the first copy to the second. If no push were idle for the second copy, every named piece would
start in the same position in both copies, and the copies would be equal. So some push is idle for
the second copy, and then the copies are one move closer. Two copies that are n moves apart meet
after at most n (n + 1) / 2 pushes (`meet`). This is the way in which particles in a flat maze are
collected by a shared force in A. V. Mahadev, D. Krupke, J.-M. Reinhardt, S. P. Fekete and A. T.
Becker, Collecting a Swarm in a Grid Environment Using Shared, Global Inputs,
https://arxiv.org/abs/1701.00441, Theorems 1 and 3. Here the states of a machine take the place of
the cells of the maze.

This file covers the logic only. It does not cover solid parts, or how hard it is to find a program.
The lengths count pushes, and some of these pushes are blocked or idle. The box of `blind_box` shows
a position with N bits, so its programs can be very long. For `solve_blind` only the length for two
copies is bounded.

A computer search looked for smaller machines that fail like the one in `not_every_machine`, on a
route of one move. It found none with three pieces, and none with four pieces and fewer than nine
legal states. This is a computation and not a proof in Lean.
-/

namespace BlindPlay

open UniversalPuzzle

variable {I P S V : Type} {g : Nat}

/-! ### Pushes and programs -/

/-- A program is a list of pushes. A push names a piece and the position where it should go. -/
abbrev Program (I : Type) := List (I × Bool)

open Classical in
/-- The state `s` with piece `i` at `b`. -/
noncomputable def put (s : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j = i then b else s j

open Classical in
/-- A push. The piece goes where it is pushed if the new state is legal. Otherwise it is blocked
and nothing happens. -/
noncomputable def push (L : (I → Bool) → Prop) (m : I × Bool) (s : I → Bool) : I → Bool :=
  if L (put s m.1 m.2) then put s m.1 m.2 else s

/-- The state after all pushes of a program. -/
noncomputable def run (L : (I → Bool) → Prop) : Program I → (I → Bool) → I → Bool
  | [], s => s
  | m :: prog, s => run L prog (push L m s)

open Classical in
/-- What the player writes down while the program runs: the reading at the start, and then every
new reading when the reading changes. -/
noncomputable def record (L : (I → Bool) → Prop) (read : (I → Bool) → P) :
    Program I → (I → Bool) → List P
  | [], s => [read s]
  | m :: prog, s =>
    if read (push L m s) = read s then record L read prog (push L m s)
    else read s :: record L read prog (push L m s)

section General

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool}

theorem put_same (s : I → Bool) (i : I) (b : Bool) : put s i b i = b := if_pos rfl

theorem put_other (s : I → Bool) {i j : I} (b : Bool) (h : j ≠ i) : put s i b j = s j := if_neg h

theorem put_eq {i : I} {b : Bool} (h : t i = b) (rest : ∀ j, j ≠ i → t j = s j) :
    put s i b = t := by
  funext j
  by_cases e : j = i
  · rw [e, put_same, h]
  · rw [put_other s b e, rest j e]

/-- A push that leads to a legal state is not blocked. -/
theorem push_ok {i : I} {b : Bool} (h : t i = b) (rest : ∀ j, j ≠ i → t j = s j) (l : L t) :
    push L (i, b) s = t := by
  unfold push
  rw [put_eq h rest, if_pos l]

/-- A push to the position where the piece already is changes nothing. -/
theorem push_idle {i : I} {b : Bool} (h : s i = b) : push L (i, b) s = s := by
  unfold push
  have e : put s i b = s := put_eq h fun _ _ => rfl
  simp only [e]
  split <;> rfl

theorem push_legal (m : I × Bool) (l : L s) : L (push L m s) := by
  unfold push
  split
  · assumption
  · exact l

/-- A push leaves every other piece where it is. -/
theorem push_other {m : I × Bool} {i : I} (h : m.1 ≠ i) : push L m s i = s i := by
  unfold push
  split
  · exact put_other s _ (Ne.symm h)
  · rfl

/-- A push changes nothing or it moves one piece. -/
theorem push_move (L : (I → Bool) → Prop) (m : I × Bool) (s : I → Bool) :
    push L m s = s ∨ OneMove s (push L m s) := by
  by_cases e : push L m s m.1 = s m.1
  · refine Or.inl (funext fun j => ?_)
    by_cases h : j = m.1
    · rw [h]; exact e
    · exact push_other (Ne.symm h)
  · exact Or.inr ⟨m.1, e, fun j h => push_other (Ne.symm h)⟩

theorem run_legal : ∀ (prog : Program I) {s : I → Bool}, L s → L (run L prog s)
  | [], _, l => l
  | m :: prog, _, l => run_legal prog (push_legal m l)

theorem run_append : ∀ (p q : Program I) (s : I → Bool), run L (p ++ q) s = run L q (run L p s)
  | [], _, _ => rfl
  | m :: p, q, s => run_append p q (push L m s)

/-- A piece that no push names stays where it is. -/
theorem run_other {i : I} : ∀ (prog : Program I) {s : I → Bool}, (∀ m, m ∈ prog → m.1 ≠ i) →
    run L prog s i = s i
  | [], _, _ => rfl
  | m :: prog, s, h => by
    show run L prog (push L m s) i = s i
    rw [run_other prog fun n hn => h n (List.mem_cons_of_mem _ hn)]
    exact push_other (h m (List.mem_cons_self _ _))

theorem record_same {m : I × Bool} {prog : Program I} (h : read (push L m s) = read s) :
    record L read (m :: prog) s = record L read prog (push L m s) := by
  rw [record, if_pos h]

theorem record_new {m : I × Bool} {prog : Program I} (h : read (push L m s) ≠ read s) :
    record L read (m :: prog) s = read s :: record L read prog (push L m s) := by
  rw [record, if_neg h]

theorem record_ne (prog : Program I) (s : I → Bool) : record L read prog s ≠ [] := by
  induction prog generalizing s with
  | nil => simp [record]
  | cons m prog ih =>
    by_cases h : read (push L m s) = read s
    · rw [record_same h]; exact ih _
    · rw [record_new h]; simp

/-- The readings of two programs, one after the other. The last reading of the first program is the
first reading of the second. -/
theorem record_append (p q : Program I) (s : I → Bool) :
    record L read (p ++ q) s = (record L read p s).dropLast ++ record L read q (run L p s) := by
  induction p generalizing s with
  | nil => simp [record, run]
  | cons m p ih =>
    show record L read (m :: (p ++ q)) s = _
    by_cases h : read (push L m s) = read s
    · rw [record_same h, record_same h, ih]; rfl
    · rw [record_new h, record_new h, ih, List.dropLast_cons_of_ne_nil (record_ne _ _)]; rfl

/-- **Running a program is a legal play.** It takes at most as many moves as there are pushes, and
the reading changes once for every new entry in the list of the player. -/
theorem run_play (prog : Program I) (l : L s) : ∃ k m, (record L read prog s).length = k + 1 ∧
    m ≤ prog.length ∧ Play L read s k m (run L prog s) := by
  induction prog generalizing s with
  | nil => exact ⟨0, 0, rfl, Nat.le_refl _, .stay l⟩
  | cons a prog ih =>
    obtain ⟨k, m, hk, hm, play⟩ := ih (push_legal a l)
    have l' : L (push L a s) := push_legal a l
    by_cases r : read (push L a s) = read s
    · have e : record L read (a :: prog) s = record L read prog (push L a s) := record_same r
      refine ⟨k, ?_⟩
      rw [e]
      rcases push_move L a s with h | h
      · refine ⟨m, hk, Nat.le_succ_of_le hm, ?_⟩
        show Play L read s k m (run L prog (push L a s))
        rw [h] at play ⊢
        exact play
      · refine ⟨0 + 1 + m, hk, by rw [List.length_cons]; omega, ?_⟩
        have p := (Play.still (.stay l) h l' r).trans play
        rw [Nat.zero_add] at p
        exact p
    · have e : record L read (a :: prog) s = read s :: record L read prog (push L a s) := record_new r
      refine ⟨k + 1, ?_⟩
      rw [e]
      rcases push_move L a s with h | h
      · exact absurd (by rw [h]) r
      · refine ⟨0 + 1 + m, by rw [List.length_cons, hk], by rw [List.length_cons]; omega, ?_⟩
        have p := (Play.turn (.stay l) h l' r).trans play
        rw [Nat.add_comm (0 + 1) k] at p
        exact p

end General

/-! ### Writing many pieces at once -/

/-- Push every piece of the list to its position in `t`. -/
def write (t : I → Bool) (l : List I) : Program I := l.map fun i => (i, t i)

theorem write_length (t : I → Bool) (l : List I) : (write t l).length = l.length :=
  List.length_map _ _

/-- No push is blocked if every mixture of the old and the new positions is legal. -/
theorem run_write {L : (I → Bool) → Prop} (t : I → Bool) : ∀ (l : List I) {s : I → Bool},
    (∀ f : I → Bool, (∀ i, f i = s i ∨ i ∈ l ∧ f i = t i) → L f) →
    run L (write t l) s = mix s t l
  | [], s, _ => by
    show s = mix s t []
    funext i
    simp [mix]
  | a :: l, s, ok => by
    have e : push L (a, t a) s = put s a (t a) := by
      refine push_ok (put_same _ _ _) (fun j h => put_other _ _ h) (ok _ fun i => ?_)
      by_cases h : i = a
      · exact Or.inr ⟨h ▸ List.mem_cons_self _ _, by rw [h, put_same]⟩
      · exact Or.inl (put_other _ _ h)
    show run L (write t l) (push L (a, t a) s) = _
    rw [e, run_write t l]
    · funext i
      by_cases h : i = a
      · rw [h]
        unfold mix
        rw [if_pos (List.mem_cons_self a l), put_same]
        split <;> rfl
      · rw [mix_cons l h]
        unfold mix
        rw [put_other _ _ h]
    · intro f hf
      refine ok f fun i => ?_
      rcases hf i with h | ⟨h, h'⟩
      · by_cases e : i = a
        · exact Or.inr ⟨e ▸ List.mem_cons_self _ _, by rw [h, e, put_same]⟩
        · exact Or.inl (by rw [h, put_other _ _ e])
      · exact Or.inr ⟨List.mem_cons_of_mem _ h, h'⟩

theorem mix_in {s t : I → Bool} {l : List I} {i : I} (h : i ∈ l) : mix s t l i = t i := if_pos h

theorem mix_out {s t : I → Bool} {l : List I} {i : I} (h : i ∉ l) : mix s t l i = s i := if_neg h

/-! ### The machine: switching `free` on without looking -/

section Machine

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool} {pos : (V → Bool) → P}

/-- When `free` is on, only four conditions are left. -/
theorem fits_free {f : Piece V g → Bool} (w : f .free = true)
    (uncovered : ∀ v, f (.bit (f (.pointer false)) false v) = f (.bit (f (.pointer false)) true v))
    (locked : f (.pointer false) = f (.pointer true))
    (equal : f .alike = true → ∀ v, f (.bit false false v) = f (.bit true false v))
    (never : ∀ k, f (.value k) = true → f (.left k) = true → f (.right k) = true → False) :
    Fits C out σ f := by
  have no : ∀ {q : Prop}, f .free = false → q := fun h => absurd (w.symm.trans h) (by simp)
  exact ⟨uncovered, no, fun _ => locked, equal, never, no, no, no, no, no⟩

/-- When `free` is off, the twin of the pointer may go anywhere. -/
theorem fits_twin {s f : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = false)
    (e : ∀ i, i ≠ .pointer true → f i = s i) : Fits C out σ f := by
  have ep : f (.pointer false) = s (.pointer false) := e _ (by simp)
  have eb : ∀ c t v, f (.bit c t v) = s (.bit c t v) := fun c t v => e _ (by simp)
  have ef : f .free = s .free := e _ (by simp)
  have ea : f .alike = s .alike := e _ (by simp)
  have eo : (fun k => f (.value k)) = fun k => s (.value k) := funext fun k => e _ (by simp)
  have el : ∀ k, f (.left k) = s (.left k) := fun k => e _ (by simp)
  have er : ∀ k, f (.right k) = s (.right k) := fun k => e _ (by simp)
  have ev : view σ f = view σ s := by
    unfold view
    rw [show (fun v => f (.bit false false v)) = fun v => s (.bit false false v) from
        funext fun v => eb _ _ v,
      show (fun v => f (.bit true false v)) = fun v => s (.bit true false v) from
        funext fun v => eb _ _ v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [ep, eb, eb]; exact a.uncovered v
  · intro h b v; rw [eb, eb]; exact a.closed (ef ▸ h) b v
  · intro h; rw [ef, w] at h; exact Bool.noConfusion h
  · intro h v; rw [eb, eb]; exact a.equal (ea ▸ h) v
  · intro k h1 h2 h3
    exact a.never k ((congrFun eo k).symm.trans h1) ((el k).symm.trans h2) ((er k).symm.trans h3)
  · intro _ k
    rw [show f (.value k) = s (.value k) from congrFun eo k, el]
    exact a.one w k
  · intro _ k
    rw [show f (.value k) = s (.value k) from congrFun eo k, er]
    exact a.two w k
  · intro _ k; rw [el, ev, eo]; exact a.first w k
  · intro _ k; rw [er, ev, eo]; exact a.second w k
  · intro _; rw [ea, ev, eo]; exact a.yes w

theorem push_blocked {L : (I → Bool) → Prop} {s : I → Bool} {i : I} {b : Bool}
    (h : ¬ L (put s i b)) : push L (i, b) s = s := if_neg h

/-- Four pushes that switch `free` on from every legal state. -/
def openUp : Program (Piece V g) :=
  [(.pointer true, false), (.free, true), (.pointer true, true), (.free, true)]

/-- The state after these pushes: `free` is on and the twin agrees with the pointer. -/
def opened (s : Piece V g → Bool) : Piece V g → Bool
  | .bit c t v => s (.bit c t v)
  | .pointer _ => s (.pointer false)
  | .free => true
  | .alike => s .alike
  | .value k => s (.value k)
  | .left k => s (.left k)
  | .right k => s (.right k)

theorem opened_fits {s : Piece V g → Bool} (a : Fits C out σ s) : Fits C out σ (opened s) :=
  fits_free rfl a.uncovered rfl a.equal a.never

/-- While `free` is on, the twin of the pointer is stuck. -/
theorem twin_stuck {s : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = true) (c : Bool) :
    push (Fits C out σ) (.pointer true, c) s = s := by
  by_cases h : s (.pointer true) = c
  · exact push_idle h
  · refine push_blocked fun f => h ?_
    have e := f.locked (by rw [put_other _ _ (by simp)]; exact w)
    rw [put_same, put_other _ _ (by simp), a.locked w] at e
    exact e

/-- While `free` is off, the twin of the pointer goes where it is pushed. -/
theorem twin_moves {s : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = false) (c : Bool) :
    push (Fits C out σ) (.pointer true, c) s = put s (.pointer true) c ∧
      Fits C out σ (put s (.pointer true) c) := by
  have f : Fits C out σ (put s (.pointer true) c) := fits_twin a w fun i h => put_other _ _ h
  exact ⟨push_ok (put_same _ _ _) (fun j h => put_other _ _ h) f, f⟩

/-- **Four pushes switch `free` on from every legal state.** Nothing else changes, apart from the
twin of the pointer. -/
theorem run_openUp {s : Piece V g → Bool} (a : Fits C out σ s) :
    run (Fits C out σ) openUp s = opened s := by
  have go : ∀ {u : Piece V g → Bool}, Fits C out σ u → (∀ i, i ≠ .pointer true → i ≠ .free →
      u i = s i) → u (.pointer true) = s (.pointer false) →
      push (Fits C out σ) (.free, true) u = opened s := by
    intro u _ e h
    refine push_ok rfl (fun j hj => ?_) (opened_fits a)
    cases j with
    | pointer t =>
      cases t with
      | true => exact h.symm
      | false => exact (e _ (by simp) (by simp)).symm
    | free => exact absurd rfl hj
    | _ => exact (e _ (by simp) (by simp)).symm
  have full : Fits C out σ (opened s) := opened_fits a
  cases w : s .free with
  | true =>
    have e : opened s = s := by
      funext i
      cases i with
      | pointer t =>
        cases t with
        | false => rfl
        | true => exact a.locked w
      | free => exact w.symm
      | _ => rfl
    show push _ _ (push _ _ (push _ _ (push _ _ s))) = _
    rw [twin_stuck a w, push_idle w, twin_stuck a w, push_idle w, e]
  | false =>
    obtain ⟨e1, f1⟩ := twin_moves a w false
    have w1 : put s (.pointer true) false .free = false := by rw [put_other _ _ (by simp)]; exact w
    show push _ _ (push _ _ (push _ _ (push _ _ s))) = _
    rw [e1]
    cases b : s (.pointer false) with
    | false =>
      rw [go f1 (fun i h _ => put_other _ _ h) (by rw [put_same, b]), twin_stuck full rfl]
      exact push_idle rfl
    | true =>
      have stuck : push (Fits C out σ) (.free, true) (put s (.pointer true) false) =
          put s (.pointer true) false := by
        refine push_blocked fun f => ?_
        have e := f.locked (put_same _ _ _)
        rw [put_other _ _ (by simp), put_other _ _ (by simp), put_other _ _ (by simp),
          put_same, b] at e
        exact absurd e (by simp)
      obtain ⟨e2, f2⟩ := twin_moves f1 w1 true
      rw [stuck, e2]
      refine go f2 (fun i h _ => ?_) (by rw [put_same, b])
      rw [put_other _ _ h, put_other _ _ h]

/-! ### One swing of the pointer, played without looking -/

/-- The piece `alike` and the values of the gates. -/
def verdicts (V : Type) (g : Nat) : List (Piece V g) := .alike :: (fins g).map .value

/-- The bits of picture `c`, their twins, and the two values that every gate has read. -/
def drafts [Listed V] (g : Nat) (c : Bool) : List (Piece V g) :=
  Listed.all.map (.bit c false) ++ (Listed.all.map (.bit c true) ++
    ((fins g).map .left ++ (fins g).map .right))

theorem mem_verdicts {i : Piece V g} : i ∈ verdicts V g ↔ i = .alike ∨ ∃ k, i = .value k := by
  unfold verdicts
  rw [List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨k, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, h.symm⟩
  · rintro (h | ⟨k, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, fins_complete g k, h.symm⟩

theorem mem_drafts [Listed V] {c : Bool} {i : Piece V g} : i ∈ drafts g c ↔
    (∃ t v, i = .bit c t v) ∨ (∃ k, i = .left k) ∨ ∃ k, i = .right k := by
  unfold drafts
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨v, _, h⟩ | ⟨v, _, h⟩ | ⟨k, _, h⟩ | ⟨k, _, h⟩)
    · exact Or.inl ⟨_, v, h.symm⟩
    · exact Or.inl ⟨_, v, h.symm⟩
    · exact Or.inr (Or.inl ⟨k, h.symm⟩)
    · exact Or.inr (Or.inr ⟨k, h.symm⟩)
  · rintro (⟨t, v, h⟩ | ⟨k, h⟩ | ⟨k, h⟩)
    · cases t with
      | false => exact Or.inl ⟨v, Listed.complete v, h.symm⟩
      | true => exact Or.inr (Or.inl ⟨v, Listed.complete v, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, fins_complete g k, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, fins_complete g k, h.symm⟩))

/-- Picture `x` at side `b`, picture `y` at the other side, and every gate right. The pointer, its
twin and `free` are at `p`, `q` and `w`. -/
noncomputable def goal (C : Gates (Input V S) g) (σ : S → Bool) (b : Bool) (x y : V → Bool)
    (p q w : Bool) : Piece V g → Bool :=
  stage C σ (bif b then y else x) (bif b then x else y) p q w

/-- The first pushes of a swing. Switch `free` on, switch `alike` and the values of the gates off,
and write the covered picture and the values that the gates read. -/
noncomputable def draft [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) (b : Bool)
    (x y : V → Bool) : Program (Piece V g) :=
  openUp ++ (write (fun _ => false) (verdicts V g) ++ write (goal C σ b x y b b true) (drafts g (!b)))

/-- The state after the covered picture has been written. The uncovered picture is `z`. -/
noncomputable def drafted (C : Gates (Input V S) g) (σ : S → Bool) (b : Bool) (x y z : V → Bool) :
    Piece V g → Bool
  | .bit c _ v => bif c == b then z v else y v
  | .pointer _ => b
  | .free => true
  | .alike => false
  | .value _ => false
  | .left k => goal C σ b x y b b true (.left k)
  | .right k => goal C σ b x y b b true (.right k)

theorem run_draft [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) {b : Bool}
    (hb : s (.pointer false) = b) (x y : V → Bool) :
    run (Fits C out σ) (draft C σ b x y) s = drafted C σ b x y (shown s) := by
  have bits : ∀ t v, s (.bit b t v) = shown s v := by
    intro t v
    have u := a.uncovered v
    show _ = s (.bit (s (.pointer false)) false v)
    rw [hb] at u ⊢
    cases t with
    | false => rfl
    | true => exact u.symm
  -- Switch off `alike` and the values.
  have e1 : run (Fits C out σ) (write (fun _ => false) (verdicts V g)) (opened s) =
      mix (opened s) (fun _ => false) (verdicts V g) := by
    apply run_write
    intro f hf
    have out : ∀ i, i ∉ verdicts V g → f i = opened s i := fun i h =>
      (hf i).resolve_right fun h' => h h'.1
    have on : ∀ i, f i = true → opened s i = true := by
      intro i h
      rcases hf i with e | ⟨_, e⟩
      · exact e.symm.trans h
      · exact absurd (e.symm.trans h) (by simp)
    have nb : ∀ c t v, (.bit c t v : Piece V g) ∉ verdicts V g := by simp [mem_verdicts]
    have np : ∀ t, (.pointer t : Piece V g) ∉ verdicts V g := by simp [mem_verdicts]
    refine fits_free (out _ (by simp [mem_verdicts])) ?_ ?_ ?_ ?_
    · intro v
      rw [out _ (np _), out _ (nb _ _ _), out _ (nb _ _ _)]
      exact a.uncovered v
    · rw [out _ (np _), out _ (np _)]; rfl
    · intro h v
      rw [out _ (nb _ _ _), out _ (nb _ _ _)]
      exact a.equal (on _ h) v
    · intro k h1 h2 h3
      exact a.never k (on _ h1) (on _ h2) (on _ h3)
  have i1 : ∀ i : Piece V g, i ∈ verdicts V g →
      mix (opened s) (fun _ => false) (verdicts V g) i = false := fun i h => mix_in h
  have o1 : ∀ i : Piece V g, i ∉ verdicts V g →
      mix (opened s) (fun _ => false) (verdicts V g) i = opened s i := fun i h => mix_out h
  -- Write the covered picture and what the gates read.
  have e2 : run (Fits C out σ) (write (goal C σ b x y b b true) (drafts g (!b)))
      (mix (opened s) (fun _ => false) (verdicts V g)) =
      mix (mix (opened s) (fun _ => false) (verdicts V g)) (goal C σ b x y b b true)
        (drafts g (!b)) := by
    apply run_write
    intro f hf
    have out : ∀ i, i ∉ drafts g (!b) → f i = mix (opened s) (fun _ => false) (verdicts V g) i :=
      fun i h => (hf i).resolve_right fun h' => h h'.1
    have fa : f .alike = false := by
      rw [out _ (by simp [mem_drafts])]
      exact i1 _ (by simp [mem_verdicts])
    have fo : ∀ k, f (.value k) = false := by
      intro k
      rw [out _ (by simp [mem_drafts])]
      exact i1 _ (by simp [mem_verdicts])
    have fp : ∀ t, f (.pointer t) = b := by
      intro t
      rw [out _ (by simp [mem_drafts]), o1 _ (by simp [mem_verdicts])]
      exact hb
    have fb : ∀ t v, f (.bit b t v) = shown s v := by
      intro t v
      rw [out _ (by rw [mem_drafts]; cases b <;> simp), o1 _ (by simp [mem_verdicts])]
      exact bits t v
    refine fits_free ?_ ?_ ?_ ?_ ?_
    · rw [out _ (by simp [mem_drafts]), o1 _ (by simp [mem_verdicts])]; rfl
    · intro v
      rw [fp, fb, fb]
    · rw [fp, fp]
    · intro h; exact absurd (fa.symm.trans h) (by simp)
    · intro k h; exact absurd ((fo k).symm.trans h) (by simp)
  unfold draft
  rw [run_append, run_append, run_openUp a, e1, e2]
  funext i
  cases i with
  | bit c t v =>
    by_cases h : c = b
    · subst h
      rw [mix_out (by rw [mem_drafts]; cases c <;> simp), o1 _ (by simp [mem_verdicts])]
      show s (.bit c t v) = bif c == c then shown s v else y v
      rw [bits t v]
      simp
    · have e : c = !b := by cases c <;> cases b <;> simp at h ⊢
      rw [mix_in (by rw [mem_drafts, e]; exact Or.inl ⟨t, v, rfl⟩), e]
      cases b <;> rfl
  | pointer t =>
    rw [mix_out (by simp [mem_drafts]), o1 _ (by simp [mem_verdicts])]
    exact hb
  | free => rw [mix_out (by simp [mem_drafts]), o1 _ (by simp [mem_verdicts])]; rfl
  | alike => rw [mix_out (by simp [mem_drafts]), i1 _ (by simp [mem_verdicts])]; rfl
  | value k => rw [mix_out (by simp [mem_drafts]), i1 _ (by simp [mem_verdicts])]; rfl
  | left k => rw [mix_in (by simp [mem_drafts])]; rfl
  | right k => rw [mix_in (by simp [mem_drafts])]; rfl

/-- The swing from picture `x` at side `b` to picture `y` is allowed: the pictures are equal, or the
circuit says yes. -/
def Opens (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) (b : Bool)
    (x y : V → Bool) : Prop :=
  x = y ∨ Says C out σ (bif b then y else x) (bif b then x else y)

theorem goal_fits {b : Bool} {x y : V → Bool} (h : Opens C out σ b x y) {p q w : Bool}
    (hw : w = true → p = q) : Fits C out σ (goal C σ b x y p q w) := by
  refine stage_fits ?_ hw
  rcases h with h | h
  · rw [h]; exact Or.inl (by cases b <;> rfl)
  · exact Or.inr h

theorem goal_bit (b c t : Bool) (x y : V → Bool) (p q w : Bool) (v : V) :
    goal C σ b x y p q w (.bit c t v) = bif c == b then x v else y v := by
  cases b <;> cases c <;> rfl

/-- The second pushes of a swing. Write `alike` and the values of the gates, and switch `free`
off. -/
noncomputable def verdict (C : Gates (Input V S) g) (σ : S → Bool) (b : Bool) (x y : V → Bool) :
    Program (Piece V g) :=
  write (goal C σ b x y b b true) (verdicts V g) ++ [(.free, false)]

/-- The last two pushes of a swing. Move the twin of the pointer to the other side and switch `free`
on. -/
def follow (b : Bool) : Program (Piece V g) := [(.pointer true, !b), (.free, true)]

/-- The last three pushes of a swing. The first of them moves the pointer to the other side. It is
the only push of a swing that can change the reading. -/
def turn (b : Bool) : Program (Piece V g) := (.pointer false, !b) :: follow b

/-- If the uncovered picture was guessed right, the gates can be set and `free` can be switched
off. -/
theorem run_verdict {b : Bool} {x y : V → Bool} (h : Opens C out σ b x y) :
    run (Fits C out σ) (verdict C σ b x y) (drafted C σ b x y x) = goal C σ b x y b b false := by
  have e : run (Fits C out σ) (write (goal C σ b x y b b true) (verdicts V g))
      (drafted C σ b x y x) = mix (drafted C σ b x y x) (goal C σ b x y b b true)
        (verdicts V g) := by
    apply run_write
    intro f hf
    have out : ∀ i, i ∉ verdicts V g → f i = drafted C σ b x y x i := fun i h =>
      (hf i).resolve_right fun h' => h h'.1
    have on : ∀ i, drafted C σ b x y x i = false → f i = true →
        goal C σ b x y b b true i = true := by
      intro i h0 h
      rcases hf i with e | ⟨_, e⟩
      · exact absurd ((e.trans h0).symm.trans h) (by simp)
      · exact e.symm.trans h
    have fb : ∀ c t v, f (.bit c t v) = goal C σ b x y b b true (.bit c t v) := by
      intro c t v
      rw [out _ (by simp [mem_verdicts]), goal_bit]; rfl
    have full := goal_fits (p := b) (q := b) (w := true) h fun _ => rfl
    refine fits_free (out _ (by simp [mem_verdicts])) ?_ ?_ ?_ ?_
    · intro v
      rw [fb, fb, goal_bit, goal_bit]
    · rw [out _ (by simp [mem_verdicts]), out _ (by simp [mem_verdicts])]; rfl
    · intro h v
      rw [fb, fb]
      exact full.equal (on _ rfl h) v
    · intro k h1 h2 h3
      rw [out _ (by simp [mem_verdicts])] at h2 h3
      exact full.never k (on _ rfl h1) h2 h3
  have m : mix (drafted C σ b x y x) (goal C σ b x y b b true) (verdicts V g) =
      goal C σ b x y b b true := by
    funext i
    cases i with
    | bit c t v => rw [mix_out (by simp [mem_verdicts]), goal_bit]; rfl
    | pointer t => rw [mix_out (by simp [mem_verdicts])]; cases t <;> rfl
    | free => rw [mix_out (by simp [mem_verdicts])]; rfl
    | alike => exact mix_in (by simp [mem_verdicts])
    | value k => exact mix_in (by simp [mem_verdicts])
    | left k => rw [mix_out (by simp [mem_verdicts])]; rfl
    | right k => rw [mix_out (by simp [mem_verdicts])]; rfl
  unfold verdict
  rw [run_append, e, m]
  refine push_ok rfl (fun j hj => ?_) (goal_fits h fun e => Bool.noConfusion e)
  cases j with
  | bit c t v => rw [goal_bit, goal_bit]
  | pointer t => cases t <;> rfl
  | free => exact absurd rfl hj
  | _ => rfl

/-- If the circuit allows the swing, the pointer goes to the other side. -/
theorem run_turn {b : Bool} {x y : V → Bool} (h : Opens C out σ b x y) :
    run (Fits C out σ) (turn b) (goal C σ b x y b b false) = goal C σ b x y (!b) (!b) true := by
  have e1 : push (Fits C out σ) (.pointer false, !b) (goal C σ b x y b b false) =
      goal C σ b x y (!b) b false := by
    refine push_ok rfl (fun j hj => ?_) (goal_fits h fun e => Bool.noConfusion e)
    cases j with
    | bit c t v => rw [goal_bit, goal_bit]
    | pointer t =>
      cases t with
      | false => exact absurd rfl hj
      | true => rfl
    | _ => rfl
  have e2 : push (Fits C out σ) (.pointer true, !b) (goal C σ b x y (!b) b false) =
      goal C σ b x y (!b) (!b) false := by
    refine push_ok rfl (fun j hj => ?_) (goal_fits h fun e => Bool.noConfusion e)
    cases j with
    | bit c t v => rw [goal_bit, goal_bit]
    | pointer t =>
      cases t with
      | true => exact absurd rfl hj
      | false => rfl
    | _ => rfl
  have e3 : push (Fits C out σ) (.free, true) (goal C σ b x y (!b) (!b) false) =
      goal C σ b x y (!b) (!b) true := by
    refine push_ok rfl (fun j hj => ?_) (goal_fits h fun _ => rfl)
    cases j with
    | bit c t v => rw [goal_bit, goal_bit]
    | pointer t => cases t <;> rfl
    | free => exact absurd rfl hj
    | _ => rfl
  show push _ _ (push _ _ (push _ _ _)) = _
  rw [e1, e2, e3]

/-- One swing. The player guesses that picture `x` is uncovered at side `b` and tries to uncover
picture `y`. -/
noncomputable def swing [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) (b : Bool)
    (x y : V → Bool) : Program (Piece V g) :=
  draft C σ b x y ++ (verdict C σ b x y ++ turn b)

/-- **A swing with the right guess.** Whatever the inner pieces are doing, it ends in the same
state, which shows `y`. -/
theorem swing_right [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) {b : Bool}
    {x y : V → Bool} (hb : s (.pointer false) = b) (hx : shown s = x) (h : Opens C out σ b x y) :
    run (Fits C out σ) (swing C σ b x y) s = goal C σ b x y (!b) (!b) true := by
  unfold swing
  rw [run_append, run_append, run_draft a hb, hx, run_verdict h, run_turn h]

theorem shown_goal (b : Bool) (x y : V → Bool) (q w : Bool) :
    shown (goal C σ b x y (!b) q w) = y := by
  funext v
  show goal C σ b x y (!b) q w (.bit (!b) false v) = y v
  rw [goal_bit]
  cases b <;> rfl

theorem swing_length [Listed V] (b : Bool) (x y : V → Bool) :
    (swing C σ b x y).length = 2 * size V + 4 * g + 10 := by
  simp only [swing, draft, verdict, turn, follow, openUp, List.length_append, write_length, verdicts, drafts,
    List.length_cons, List.length_map, fins_length, List.length_nil, size]
  omega

/-! ### Swings with a wrong guess -/

/-- A push of any piece except the pointer leaves the uncovered picture as it is. -/
theorem push_shown {s : Piece V g → Bool} (a : Fits C out σ s) {m : Piece V g × Bool}
    (h : m.1 ≠ .pointer false) : shown (push (Fits C out σ) m s) = shown s := by
  rcases push_move (Fits C out σ) m s with e | e
  · rw [e]
  · exact shown_stays a (push_legal m a) e (push_other h)

/-- A program that never names the pointer changes nothing that can be read. -/
theorem quiet : ∀ (prog : Program (Piece V g)) {s : Piece V g → Bool}, Fits C out σ s →
    (∀ m, m ∈ prog → m.1 ≠ .pointer false) → shown (run (Fits C out σ) prog s) = shown s ∧
      record (Fits C out σ) (fun s => pos (shown s)) prog s = [pos (shown s)]
  | [], _, _, _ => ⟨rfl, rfl⟩
  | m :: prog, s, a, h => by
    have e := push_shown a (h m (List.mem_cons_self _ _))
    obtain ⟨h1, h2⟩ := quiet prog (push_legal m a) fun n hn => h n (List.mem_cons_of_mem _ hn)
    refine ⟨h1.trans e, ?_⟩
    rw [record_same (read := fun s => pos (shown s)) (congrArg pos e), h2, e]

theorem mem_write {t : I → Bool} {l : List I} {m : I × Bool} (h : m ∈ write t l) : m.1 ∈ l := by
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h
  rw [← e]
  exact hi

theorem draft_names [Listed V] {b : Bool} {x y : V → Bool} {m : Piece V g × Bool}
    (h : m ∈ draft C σ b x y) : m.1 ≠ .pointer false := by
  intro e
  unfold draft openUp at h
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h <;> rw [h] at e <;> exact absurd e (by simp)
  · rcases List.mem_append.1 h with h | h
    · have := mem_write h
      rw [e, mem_verdicts] at this
      simp at this
    · have := mem_write h
      rw [e, mem_drafts] at this
      simp at this

theorem verdict_names {b : Bool} {x y : V → Bool} {m : Piece V g × Bool}
    (h : m ∈ verdict C σ b x y) : (∀ t, m.1 ≠ .pointer t) ∧ ∀ c t v, m.1 ≠ .bit c t v := by
  unfold verdict at h
  rcases List.mem_append.1 h with h | h
  · have := mem_verdicts.1 (mem_write h)
    constructor
    · intro t e
      rw [e] at this
      simp at this
    · intro c t v e
      rw [e] at this
      simp at this
  · rw [List.mem_singleton.1 h]
    simp

theorem follow_names {b : Bool} {m : Piece V g × Bool} (h : m ∈ follow b) :
    m.1 ≠ .pointer false := by
  unfold follow at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h <;> rw [h] <;> simp

theorem front_names [Listed V] {b : Bool} {x y : V → Bool} {m : Piece V g × Bool}
    (h : m ∈ draft C σ b x y ++ verdict C σ b x y) : m.1 ≠ .pointer false := by
  rcases List.mem_append.1 h with h | h
  · exact draft_names h
  · exact (verdict_names h).1 false

theorem swing_parts [Listed V] (b : Bool) (x y : V → Bool) : swing C σ b x y =
    (draft C σ b x y ++ verdict C σ b x y) ++ (.pointer false, !b) :: follow b := by
  unfold swing turn
  rw [List.append_assoc]

/-- During a swing the reading changes at most once. -/
theorem swing_record [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) (b : Bool)
    (x y : V → Bool) :
    (pos (shown (run (Fits C out σ) (swing C σ b x y) s)) = pos (shown s) →
      record (Fits C out σ) (fun s => pos (shown s)) (swing C σ b x y) s = [pos (shown s)]) ∧
    (pos (shown (run (Fits C out σ) (swing C σ b x y) s)) ≠ pos (shown s) →
      record (Fits C out σ) (fun s => pos (shown s)) (swing C σ b x y) s =
        [pos (shown s), pos (shown (run (Fits C out σ) (swing C σ b x y) s))]) := by
  obtain ⟨h1, h2⟩ := quiet (pos := pos) _ a fun _ => front_names (b := b) (x := x) (y := y)
  have f1 := run_legal (draft C σ b x y ++ verdict C σ b x y) a
  have f2 := push_legal (.pointer false, !b) f1
  obtain ⟨h3, h4⟩ := quiet (pos := pos) (follow b) f2 fun _ => follow_names
  rw [swing_parts, record_append, run_append, h2]
  have last : shown (run (Fits C out σ) ((.pointer false, !b) :: follow b) (run (Fits C out σ)
      (draft C σ b x y ++ verdict C σ b x y) s)) =
      shown (push (Fits C out σ) (.pointer false, !b) (run (Fits C out σ)
      (draft C σ b x y ++ verdict C σ b x y) s)) := h3
  rw [last]
  show (_ → [] ++ _ = _) ∧ (_ → [] ++ _ = _)
  rw [List.nil_append]
  constructor
  · intro e
    rw [record_same (read := fun s => pos (shown s)) (e.trans (congrArg pos h1).symm), h4, e]
  · intro e
    rw [record_new (read := fun s => pos (shown s)) fun e' => e (e'.trans (congrArg pos h1)), h4, h1]

/-- If the player guesses the wrong side, nothing that can be read changes and the pointer stays. -/
theorem swing_wrong_side [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) {b : Bool}
    (hb : s (.pointer false) = !b) (x y : V → Bool) :
    shown (run (Fits C out σ) (swing C σ b x y) s) = shown s ∧
      run (Fits C out σ) (swing C σ b x y) s (.pointer false) = !b := by
  have f1 := run_legal (draft C σ b x y ++ verdict C σ b x y) a
  have p1 := (run_other (L := Fits C out σ) (s := s) (draft C σ b x y ++ verdict C σ b x y)
    fun _ => front_names).trans hb
  have h1 := (quiet (pos := id) (draft C σ b x y ++ verdict C σ b x y) a fun _ => front_names).1
  have e : run (Fits C out σ) (swing C σ b x y) s =
      run (Fits C out σ) (follow b)
        (run (Fits C out σ) (draft C σ b x y ++ verdict C σ b x y) s) := by
    rw [swing_parts, run_append]
    show run _ (follow b) (push _ (.pointer false, !b) _) = _
    rw [push_idle p1]
  rw [e]
  exact ⟨((quiet (pos := id) _ f1 fun _ => follow_names).1).trans h1,
    (run_other _ fun _ => follow_names).trans p1⟩

/-- If the player guesses the right side but perhaps a wrong picture, then the swing uncovers `y` or
changes nothing that can be read. -/
theorem swing_right_side [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) {b : Bool}
    (hb : s (.pointer false) = b) (x y : V → Bool) :
    shown (run (Fits C out σ) (swing C σ b x y) s) = shown s ∨
      shown (run (Fits C out σ) (swing C σ b x y) s) = y := by
  have f0 := run_legal (draft C σ b x y) a
  have e0 := run_draft a hb x y
  have h0 := (quiet (pos := id) (draft C σ b x y) a fun m h => draft_names h).1
  have f1 := run_legal (verdict C σ b x y) f0
  have h1 := (quiet (pos := id) (verdict C σ b x y) f0 fun m h => (verdict_names h).1 false).1
  have bits : ∀ v, run (Fits C out σ) (verdict C σ b x y) (run (Fits C out σ) (draft C σ b x y) s)
      (.bit (!b) false v) = y v := by
    intro v
    rw [run_other _ fun m h => (verdict_names h).2 _ _ _, e0]
    show (bif (!b) == b then shown s v else y v) = y v
    cases b <;> rfl
  have f2 := push_legal (.pointer false, !b) f1
  have h2 := (quiet (pos := id) (follow b) f2 fun _ => follow_names).1
  have e : shown (run (Fits C out σ) (swing C σ b x y) s) =
      shown (push (Fits C out σ) (.pointer false, !b) (run (Fits C out σ) (verdict C σ b x y)
        (run (Fits C out σ) (draft C σ b x y) s))) := by
    unfold swing
    rw [run_append, run_append]
    exact h2
  rw [e]
  by_cases ok : Fits C out σ (put (run (Fits C out σ) (verdict C σ b x y)
      (run (Fits C out σ) (draft C σ b x y) s)) (.pointer false) (!b))
  · refine Or.inr (funext fun v => ?_)
    unfold push
    rw [if_pos ok]
    unfold shown
    rw [put_same, put_other _ _ (by simp)]
    exact bits v
  · rw [push_blocked ok]
    exact Or.inl (h1.trans h0)

end Machine

/-! ### Routes played without looking -/

/-- From `p`, the positions in the list can be visited in this order, each by one move. -/
def Walk (Z : Puzzle P) : P → List P → Prop
  | _, [] => True
  | p, q :: l => Z.move p q ∧ Walk Z q l

/-- The last position of the route that starts at `p`. -/
def final : P → List P → P
  | p, [] => p
  | _, q :: l => final q l

/-- The program plays the route `p`, `l` with closed eyes and ends in the state `t`. From every
legal state that reads `p`, whatever the other pieces are doing, the player reads `p`, then the
positions in `l` in this order, and nothing else, and the last state is `t`. -/
def Blindly (L : (I → Bool) → Prop) (read : (I → Bool) → P) (prog : Program I) (p : P)
    (l : List P) (t : I → Bool) : Prop :=
  ∀ s, L s → read s = p → record L read prog s = p :: l ∧ run L prog s = t

/-- Such a program is a legal play. The reading changes exactly once for each move of the route. -/
theorem Blindly.play {L : (I → Bool) → Prop} {read : (I → Bool) → P} {prog : Program I} {p : P}
    {l : List P} {t : I → Bool} (b : Blindly L read prog p l t) {s : I → Bool} (hs : L s)
    (hp : read s = p) : ∃ m, m ≤ prog.length ∧ Play L read s l.length m t := by
  obtain ⟨h1, h2⟩ := b s hs hp
  obtain ⟨k, m, hk, hm, play⟩ := run_play (read := read) prog hs
  rw [h1, List.length_cons] at hk
  have e : k = l.length := by omega
  rw [h2, e] at play
  exact ⟨m, hm, play⟩

section Machine

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool} {pos : (V → Bool) → P}

/-- The circuit allows every swing that stays in a position or makes one move of the puzzle. -/
theorem opens_of {Z : Puzzle P} (undo : Z.Undoable) (right : Right C out σ pos Z) (b : Bool)
    {x y : V → Bool} (h : pos x = pos y ∨ Z.move (pos x) (pos y)) : Opens C out σ b x y := by
  by_cases e : x = y
  · exact Or.inl e
  · cases b with
    | false => exact Or.inr ((right x y e).2 h)
    | true => exact Or.inr ((right y x (Ne.symm e)).2 (h.imp Eq.symm (undo _ _)))

/-- Follow a list of pictures. At the start picture `x` is uncovered at side `b`. -/
noncomputable def chain [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) :
    Bool → (V → Bool) → List (V → Bool) → Program (Piece V g)
  | _, _, [] => []
  | b, x, y :: l => swing C σ b x y ++ chain C σ (!b) y l

theorem chain_length [Listed V] : ∀ (b : Bool) (x : V → Bool) (l : List (V → Bool)),
    (chain C σ b x l).length = l.length * (2 * size V + 4 * g + 10)
  | _, _, [] => by simp [chain]
  | b, x, y :: l => by
    rw [chain, List.length_append, swing_length, chain_length, List.length_cons,
      Nat.succ_mul l.length]
    exact Nat.add_comm _ _

theorem chain_record [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (right : Right C out σ pos Z) :
    ∀ (l : List (V → Bool)) (b : Bool) (x : V → Bool) {s : Piece V g → Bool}, Fits C out σ s →
    s (.pointer false) = b → shown s = x → Walk Z (pos x) (l.map pos) →
    record (Fits C out σ) (fun s => pos (shown s)) (chain C σ b x l) s = pos x :: l.map pos ∧
      pos (shown (run (Fits C out σ) (chain C σ b x l) s)) = final (pos x) (l.map pos)
  | [], b, x, s, _, _, hx, _ => by
    subst hx
    exact ⟨rfl, rfl⟩
  | y :: l, b, x, s, a, hb, hx, walk => by
    obtain ⟨mv, walk⟩ := walk
    have h := opens_of undo right b (Or.inr mv)
    have e := swing_right a hb hx h
    have se := (swing_record (pos := pos) a b x y).2 (by
      rw [e, shown_goal, hx]
      intro e'
      rw [e'] at mv
      exact Z.changes _ mv)
    rw [e, shown_goal, hx] at se
    obtain ⟨h1, h2⟩ := chain_record undo right l (!b) y (goal_fits (out := out) h fun _ => rfl)
      (show goal C σ b x y (!b) (!b) true (.pointer false) = !b from rfl) (shown_goal b x y _ _) walk
    constructor
    · rw [chain, record_append, se, e, h1]
      rfl
    · rw [chain, run_append, e, h2]
      rfl

/-- Two swings that bring the machine into one known state when the uncovered picture `x` is
known. -/
noncomputable def start [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) (x : V → Bool) :
    Program (Piece V g) := swing C σ true x x ++ swing C σ false x x

theorem run_start [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) {x : V → Bool}
    (hx : shown s = x) : run (Fits C out σ) (start C σ x) s = goal C σ false x x true true true ∧
      record (Fits C out σ) (fun s => pos (shown s)) (start C σ x) s = [pos x] := by
  have one : shown (run (Fits C out σ) (swing C σ true x x) s) = x ∧
      run (Fits C out σ) (swing C σ true x x) s (.pointer false) = false := by
    cases hb : s (.pointer false) with
    | true =>
      rw [swing_right a hb hx (Or.inl rfl)]
      exact ⟨shown_goal true x x _ _, rfl⟩
    | false =>
      obtain ⟨h1, h2⟩ := swing_wrong_side (b := true) a hb x x
      exact ⟨h1.trans hx, h2⟩
  have f := run_legal (swing C σ true x x) a
  have e := swing_right f one.2 one.1 (Or.inl rfl)
  have s1 := (swing_record (pos := pos) a true x x).1 (by rw [one.1, hx])
  have s2 := (swing_record (pos := pos) f false x x).1 (by
    rw [e, one.1]
    exact congrArg pos (shown_goal false x x _ _))
  unfold start
  constructor
  · rw [run_append, e]; rfl
  · rw [record_append, s1, s2, one.1]; rfl

/-- The program for a route of pictures that starts with the picture `x`. -/
noncomputable def tour [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) (x : V → Bool)
    (l : List (V → Bool)) : Program (Piece V g) := start C σ x ++ chain C σ true x l

theorem tour_length [Listed V] (x : V → Bool) (l : List (V → Bool)) :
    (tour C σ x l).length = (l.length + 2) * (2 * size V + 4 * g + 10) := by
  rw [tour, start, List.length_append, List.length_append, swing_length, swing_length, chain_length,
    Nat.add_mul]
  omega

/-- The state in which the program for a route ends. -/
noncomputable def stop [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (x : V → Bool) (l : List (V → Bool)) : Piece V g → Bool :=
  run (Fits C out σ) (chain C σ true x l) (goal C σ false x x true true true)

theorem run_tour [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (right : Right C out σ pos Z)
    {x : V → Bool} {l : List (V → Bool)} (walk : Walk Z (pos x) (l.map pos))
    {s : Piece V g → Bool} (a : Fits C out σ s) (hx : shown s = x) :
    run (Fits C out σ) (tour C σ x l) s = stop C out σ x l ∧
      record (Fits C out σ) (fun s => pos (shown s)) (tour C σ x l) s = pos x :: l.map pos := by
  obtain ⟨h1, h2⟩ := run_start (pos := pos) a hx
  have f : Fits C out σ (goal C σ false x x true true true) := goal_fits (Or.inl rfl) fun _ => rfl
  obtain ⟨h3, _⟩ := chain_record undo right l true x f rfl (shown_goal false x x _ _) walk
  unfold tour
  exact ⟨by rw [run_append, h1]; rfl, by rw [record_append, h1, h2, h3]; rfl⟩

theorem stop_reads [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (right : Right C out σ pos Z)
    {x : V → Bool} {l : List (V → Bool)} (walk : Walk Z (pos x) (l.map pos)) :
    Fits C out σ (stop C out σ x l) ∧ pos (shown (stop C out σ x l)) = final (pos x) (l.map pos) := by
  have f : Fits C out σ (goal C σ false x x true true true) := goal_fits (Or.inl rfl) fun _ => rfl
  exact ⟨run_legal _ f,
    (chain_record undo right l true x f rfl (shown_goal false x x _ _) walk).2⟩

/-- Every list of positions is shown by a list of pictures. -/
theorem pictures_of (onto : ∀ p, ∃ x, pos x = p) : ∀ l : List P, ∃ xs : List (V → Bool),
    xs.map pos = l
  | [] => ⟨[], rfl⟩
  | p :: l => by
    obtain ⟨x, hx⟩ := onto p
    obtain ⟨xs, hxs⟩ := pictures_of onto l
    exact ⟨x :: xs, by rw [List.map_cons, hx, hxs]⟩

/-! ### When the player does not know the picture -/

/-- A swing towards another picture of the same position cannot be read, whatever the guess. -/
theorem swing_silent [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) (b : Bool)
    (z : V → Bool) {y : V → Bool} (hy : pos (shown s) = pos y) :
    pos (shown (run (Fits C out σ) (swing C σ b z y) s)) = pos y ∧
      record (Fits C out σ) (fun s => pos (shown s)) (swing C σ b z y) s = [pos y] ∧
      (shown s = y → shown (run (Fits C out σ) (swing C σ b z y) s) = y) := by
  have e : shown (run (Fits C out σ) (swing C σ b z y) s) = shown s ∨
      shown (run (Fits C out σ) (swing C σ b z y) s) = y := by
    by_cases h : s (.pointer false) = b
    · exact swing_right_side a h z y
    · exact Or.inl (swing_wrong_side a (by
        cases h' : s (.pointer false) <;> cases b <;> simp_all) z y).1
  have r : pos (shown (run (Fits C out σ) (swing C σ b z y) s)) = pos y := by
    rcases e with e | e
    · rw [e, hy]
    · rw [e]
  refine ⟨r, ?_, fun h => ?_⟩
  · rw [(swing_record (pos := pos) a b z y).1 (r.trans hy.symm), hy]
  · rcases e with e | e
    · exact e.trans h
    · exact e

/-- Try all pictures of a list, on both sides. Whichever of them is uncovered, the picture `y` is
uncovered in the end. -/
noncomputable def sweep [Listed V] (C : Gates (Input V S) g) (σ : S → Bool) (y : V → Bool) :
    List (V → Bool) → Program (Piece V g)
  | [] => []
  | z :: l => swing C σ false z y ++ (swing C σ true z y ++ sweep C σ y l)

theorem sweep_length [Listed V] (y : V → Bool) : ∀ l : List (V → Bool),
    (sweep C σ y l).length = 2 * l.length * (2 * size V + 4 * g + 10)
  | [] => by simp [sweep]
  | z :: l => by
    rw [sweep, List.length_append, List.length_append, swing_length, swing_length, sweep_length y l,
      List.length_cons, Nat.mul_add 2 l.length 1, Nat.add_mul (2 * l.length)]
    omega

theorem run_sweep [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (right : Right C out σ pos Z)
    {y : V → Bool} : ∀ (l : List (V → Bool)) {s : Piece V g → Bool}, Fits C out σ s →
    pos (shown s) = pos y → (shown s = y ∨ shown s ∈ l) →
    shown (run (Fits C out σ) (sweep C σ y l) s) = y ∧
      record (Fits C out σ) (fun s => pos (shown s)) (sweep C σ y l) s = [pos y]
  | [], s, _, _, h => by
    have h := h.resolve_right (List.not_mem_nil _)
    subst h
    exact ⟨rfl, rfl⟩
  | z :: l, s, a, hy, h => by
    obtain ⟨r1, s1, k1⟩ := swing_silent a false z hy
    have f1 := run_legal (swing C σ false z y) a
    obtain ⟨r2, s2, k2⟩ := swing_silent f1 true z r1
    have f2 := run_legal (swing C σ true z y) f1
    -- After both swings the picture `y` is uncovered, or the picture is still one of `l`.
    have next : shown (run (Fits C out σ) (swing C σ true z y)
        (run (Fits C out σ) (swing C σ false z y) s)) = y ∨
        shown (run (Fits C out σ) (swing C σ true z y)
        (run (Fits C out σ) (swing C σ false z y) s)) ∈ l := by
      have keep : ∀ (b : Bool) {u : Piece V g → Bool}, Fits C out σ u →
          shown (run (Fits C out σ) (swing C σ b z y) u) = shown u ∨
          shown (run (Fits C out σ) (swing C σ b z y) u) = y := by
        intro b u f
        by_cases h : u (.pointer false) = b
        · exact swing_right_side f h z y
        · exact Or.inl (swing_wrong_side f (by
            cases h' : u (.pointer false) <;> cases b <;> simp_all) z y).1
      rcases h with h | h
      · exact Or.inl (k2 (k1 h))
      · rcases List.mem_cons.1 h with h | h
        · refine Or.inl ?_
          have hz : pos z = pos y := by rw [← h]; exact hy
          cases hb : s (.pointer false) with
          | false =>
            refine k2 ?_
            rw [swing_right a hb h (opens_of undo right false (Or.inl hz))]
            exact shown_goal false z y _ _
          | true =>
            obtain ⟨e1, e2⟩ := swing_wrong_side (b := false) a hb z y
            have e2 : run (Fits C out σ) (swing C σ false z y) s (.pointer false) = true := e2
            rw [swing_right f1 e2 (e1.trans h) (opens_of undo right true (Or.inl hz))]
            exact shown_goal true z y _ _
        · rcases keep true f1 with e | e
          · rcases keep false a with e' | e'
            · rw [e, e']; exact Or.inr h
            · rw [e, e']; exact Or.inl rfl
          · exact Or.inl e
    obtain ⟨h1, h2⟩ := run_sweep undo right l f2 r2 next
    unfold sweep
    constructor
    · rw [run_append, run_append]; exact h1
    · rw [record_append, record_append, s1, s2, h2]; rfl

/-- All pictures whose lit bits are in the list. -/
noncomputable def pictures : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: l => pictures l ++ (pictures l).map fun x => put x v true

theorem pictures_length : ∀ l : List V, (pictures l).length = 2 ^ l.length
  | [] => rfl
  | v :: l => by
    rw [pictures, List.length_append, List.length_map, pictures_length l, List.length_cons,
      Nat.pow_succ]
    omega

theorem pictures_complete : ∀ (l : List V) (x : V → Bool), (∀ v, v ∉ l → x v = false) →
    x ∈ pictures l
  | [], x, h => by
    have e : x = fun _ => false := funext fun v => h v (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | v :: l, x, h => by
    unfold pictures
    cases hv : x v with
    | false =>
      refine List.mem_append.2 (Or.inl (pictures_complete l x fun w hw => ?_))
      by_cases e : w = v
      · rw [e, hv]
      · exact h w fun m => (List.mem_cons.1 m).elim e hw
    | true =>
      refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨put x v false, ?_, ?_⟩))
      · refine pictures_complete l _ fun w hw => ?_
        by_cases e : w = v
        · rw [e, put_same]
        · rw [put_other _ _ e]
          exact h w fun m => (List.mem_cons.1 m).elim e hw
      · exact put_eq hv fun w hw => (put_other x false hw).symm

/-- The program for a route when the player has a list `zs` of the pictures that may be uncovered.
First uncover the picture `y` for certain, then follow the route. -/
theorem blind_play_list [Listed V] {Z : Puzzle P} (undo : Z.Undoable)
    (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) (y : V → Bool)
    (zs : List (V → Bool)) (all : ∀ x, pos x = pos y → x = y ∨ x ∈ zs) (l : List P)
    (walk : Walk Z (pos y) l) :
    ∃ (prog : Program (Piece V g)) (t : Piece V g → Bool),
      prog.length = (2 * zs.length + l.length + 2) * (2 * size V + 4 * g + 10) ∧
      Fits C out σ t ∧ pos (shown t) = final (pos y) l ∧
      Blindly (Fits C out σ) (fun s => pos (shown s)) prog (pos y) l t := by
  obtain ⟨xs, hxs⟩ := pictures_of onto l
  subst hxs
  obtain ⟨h1, h2⟩ := stop_reads undo right walk
  refine ⟨sweep C σ y zs ++ tour C σ y xs, stop C out σ y xs, ?_, h1, h2, ?_⟩
  · rw [List.length_append, sweep_length, tour_length, List.length_map, ← Nat.add_mul]
    rfl
  · intro s a hs
    have hs : pos (shown s) = pos y := hs
    obtain ⟨e1, e2⟩ := run_sweep undo right zs a hs (all _ hs)
    obtain ⟨e3, e4⟩ := run_tour undo right walk (run_legal _ a) e1
    exact ⟨by rw [record_append, e2, e4]; rfl, by rw [run_append, e3]⟩

/-- **The machine can be played with closed eyes.** Take the machine of `machine_plays`, for a
puzzle whose moves can be undone. For every route of the puzzle there is one program. From every
legal state that reads the first position of the route, whatever the other pieces are doing and
whichever picture is shown, the player reads exactly the positions of the route in their order,
and the program always ends in the same state. -/
theorem blind_play [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (onto : ∀ p, ∃ x, pos x = p)
    (right : Right C out σ pos Z) (p : P) (l : List P) (walk : Walk Z p l) :
    ∃ (prog : Program (Piece V g)) (t : Piece V g → Bool),
      prog.length = (2 * 2 ^ size V + l.length + 2) * (2 * size V + 4 * g + 10) ∧
      Fits C out σ t ∧ pos (shown t) = final p l ∧
      Blindly (Fits C out σ) (fun s => pos (shown s)) prog p l t := by
  obtain ⟨y, hy⟩ := onto p
  subst hy
  have h := blind_play_list undo onto right y (pictures Listed.all)
    (fun x _ => Or.inr (pictures_complete _ x fun v h => absurd (Listed.complete v) h)) l walk
  rw [pictures_length] at h
  exact h

/-- **If every position has only one picture, the program is short.** A route with `k` moves needs
`(k + 2) (2 n + 4 g + 10)` pushes, for pictures of `n` bits and a circuit of `g` gates. -/
theorem blind_play_short [Listed V] {Z : Puzzle P} (undo : Z.Undoable)
    (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z)
    (one : ∀ x y, pos x = pos y → x = y) (p : P) (l : List P) (walk : Walk Z p l) :
    ∃ (prog : Program (Piece V g)) (t : Piece V g → Bool),
      prog.length = (l.length + 2) * (2 * size V + 4 * g + 10) ∧
      Fits C out σ t ∧ pos (shown t) = final p l ∧
      Blindly (Fits C out σ) (fun s => pos (shown s)) prog p l t := by
  obtain ⟨y, hy⟩ := onto p
  subst hy
  have h := blind_play_list undo onto right y [] (fun x h => Or.inl (one x y h)) l walk
  rw [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
  exact h

end Machine

/-! ### Every solution, and every way to play -/

/-- The machine can be played with closed eyes. For every route of the puzzle there is one program
that plays it from every legal state with the right reading, and that always ends in the same
state. -/
def Blind (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) : Prop :=
  ∀ p l, Walk Z p l → ∃ (prog : Program I) (t : I → Bool),
    L t ∧ read t = final p l ∧ Blindly L read prog p l t

theorem walk_end {Z : Puzzle P} : ∀ (l : List P) {p r : P}, Walk Z p l → Z.move (final p l) r →
    Walk Z p (l ++ [r]) ∧ final p (l ++ [r]) = r
  | [], _, _, _, h => ⟨⟨h, trivial⟩, rfl⟩
  | _ :: l, _, _, w, h => ⟨⟨w.1, (walk_end l w.2 h).1⟩, (walk_end l w.2 h).2⟩

/-- Every solution with `k` moves visits a list of `k` positions. -/
theorem route_walk {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ l : List P, l.length = k ∧ Walk Z p l ∧ final p l = q := by
  induction r with
  | stay => exact ⟨[], rfl, trivial, rfl⟩
  | @move k q r _ mv ih =>
    obtain ⟨l, hl, w, e⟩ := ih
    rw [← e] at mv
    obtain ⟨w', e'⟩ := walk_end l w mv
    exact ⟨l ++ [r], by rw [List.length_append, hl]; rfl, w', e'⟩

section Players

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P}

/-- **Every solution of the puzzle can be played with closed eyes.** For every solution with `k`
moves from `p` to `q` there are one program and one legal state that reads `q`. From every legal
state that reads `p` the program is a legal play to this state with exactly `k` changes of the
reading. -/
theorem blind_solution (b : Blind L read Z) {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ (prog : Program I) (t : I → Bool), L t ∧ read t = q ∧ ∀ s, L s → read s = p →
      run L prog s = t ∧ ∃ m, m ≤ prog.length ∧ Play L read s k m t := by
  obtain ⟨l, hl, w, e⟩ := route_walk r
  obtain ⟨prog, t, lt, rt, bl⟩ := b p l w
  refine ⟨prog, t, lt, rt.trans e, fun s ls rs => ⟨(bl s ls rs).2, ?_⟩⟩
  rw [← hl]
  exact bl.play ls rs

/-- A way to play the puzzle. It looks at all positions seen so far, the newest one at the end, and
names the next position or stops. -/
abbrev Strategy (P : Type) := List P → Option P

/-- The strategy makes only moves of the puzzle. -/
def Strategy.Fair (f : Strategy P) (Z : Puzzle P) : Prop :=
  ∀ h p q, f (h ++ [p]) = some q → Z.move p q

/-- The positions that the strategy visits in the first `n` rounds when it starts at `p`. -/
def Strategy.visits (f : Strategy P) (p : P) : Nat → List P
  | 0 => [p]
  | n + 1 => match f (f.visits p n) with
    | none => f.visits p n
    | some q => f.visits p n ++ [q]

/-- The state of the machine after `n` rounds, and everything that was read. A player sees only the
readings. In each round the player looks at all readings so far and runs the program that `player`
names for them. Before each round somebody may shake the box. Without shaking, `shake` changes
nothing. -/
noncomputable def rounds (L : (I → Bool) → Prop) (read : (I → Bool) → P)
    (player : List P → Program I) (shake : Nat → (I → Bool) → I → Bool) (s : I → Bool) :
    Nat → (I → Bool) × List P
  | 0 => (s, [read s])
  | n + 1 =>
    let u := shake n (rounds L read player shake s n).1
    let h := (rounds L read player shake s n).2
    (run L (player h) u, h ++ (record L read (player h) u).tail)

/-- **A player who sees only the reading can follow every strategy.** Take any way to play the
puzzle that chooses the next move from the positions seen so far. There is a player for the machine
who chooses programs from the readings seen so far. From every legal state this player reads
exactly the positions that the strategy visits. This stays true if the box is shaken between the
rounds in any way that keeps it legal and keeps the reading. -/
theorem blind_strategy (b : Blind L read Z) (f : Strategy P) (fair : f.Fair Z) :
    ∃ player : List P → Program I, ∀ shake : Nat → (I → Bool) → I → Bool,
      (∀ n s, L s → L (shake n s) ∧ read (shake n s) = read s) →
      ∀ s, L s → ∀ n, L (rounds L read player shake s n).1 ∧
        (rounds L read player shake s n).2 = f.visits (read s) n := by
  -- One program for every move of the puzzle.
  have one : ∀ p q, ∃ prog : Program I, Z.move p q → ∀ s, L s → read s = p →
      record L read prog s = [p, q] ∧ read (run L prog s) = q := by
    intro p q
    by_cases mv : Z.move p q
    · obtain ⟨prog, t, _, rt, bl⟩ := b p [q] ⟨mv, trivial⟩
      exact ⟨prog, fun _ s ls rs => ⟨(bl s ls rs).1, by rw [(bl s ls rs).2, rt]; rfl⟩⟩
    · exact ⟨[], fun h => absurd h mv⟩
  have ⟨go, hgo⟩ : ∃ go : P → P → Program I, ∀ p q, Z.move p q → ∀ s, L s → read s = p →
      record L read (go p q) s = [p, q] ∧ read (run L (go p q) s) = q :=
    ⟨fun p q => Classical.choose (one p q), fun p q => Classical.choose_spec (one p q)⟩
  have ⟨player, rest, act⟩ : ∃ player : List P → Program I, (∀ h, f h = none → player h = []) ∧
      ∀ h p q, f (h ++ [p]) = some q → player (h ++ [p]) = go p q := by
    refine ⟨fun h => match h.getLast?, f h with
      | some p, some q => go p q
      | _, _ => [], fun h e => ?_, fun h p q e => ?_⟩
    · show (match h.getLast?, f h with
        | some p, some q => go p q
        | _, _ => []) = []
      rw [e]
      cases h.getLast? <;> rfl
    · show (match (h ++ [p]).getLast?, f (h ++ [p]) with
        | some p, some q => go p q
        | _, _ => []) = go p q
      rw [e, show (h ++ [p]).getLast? = some p by simp]
  refine ⟨player, fun shake safe s ls n => ?_⟩
  -- The newest entry of the record is always the present reading.
  suffices all : L (rounds L read player shake s n).1 ∧
      (rounds L read player shake s n).2 = f.visits (read s) n ∧
      ∃ h, f.visits (read s) n = h ++ [read (rounds L read player shake s n).1] from
    ⟨all.1, all.2.1⟩
  induction n with
  | zero => exact ⟨ls, rfl, [], rfl⟩
  | succ n ih =>
    obtain ⟨l1, e1, h, e2⟩ := ih
    obtain ⟨l2, r2⟩ := safe n _ l1
    refine ⟨run_legal _ l2, ?_⟩
    simp only [rounds, Strategy.visits]
    rw [e1]
    cases hf : f (f.visits (read s) n) with
    | none =>
      rw [rest _ hf]
      refine ⟨List.append_nil _, h, ?_⟩
      show f.visits (read s) n = h ++ [read (shake n (rounds L read player shake s n).1)]
      rw [r2, ← e2]
    | some q =>
      rw [e2] at hf
      have mv := fair _ _ _ hf
      obtain ⟨g1, g2⟩ := hgo _ _ mv _ l2 r2
      have e3 : player (f.visits (read s) n) = go (read (rounds L read player shake s n).1) q := by
        rw [e2]; exact act _ _ _ hf
      rw [e3, g1, g2]
      exact ⟨rfl, _, rfl⟩

end Players

/-! ### Every puzzle has a machine that can be played with closed eyes -/

/-- The machine of `machine_plays` can be played with closed eyes. -/
theorem machine_blind [Listed V] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g}
    {σ : S → Bool} {pos : (V → Bool) → P} {Z : Puzzle P} (undo : Z.Undoable)
    (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) :
    Blind (Fits C out σ) (fun s => pos (shown s)) Z := fun p l walk =>
  let ⟨prog, t, _, h⟩ := blind_play undo onto right p l walk
  ⟨prog, t, h⟩

open Classical in
/-- **One box plays every puzzle, and it can be played with closed eyes.** This is the box of
`one_box`, with the same number of pieces and rules. Set the switches once for the puzzle. Then
there is for every route of the puzzle one program that plays it from every legal state with the
right reading. -/
theorem blind_box (P : Type) [Listed P] (start : P) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule ((P × P) ⊕ K))) (read : (K → Bool) → P),
      Short F ∧ F.length = 28 * (size P * size P) + 66 * size P + 3 ∧
      size K = 12 * (size P * size P) + 28 * size P + 4 ∧
      ∀ Z : Puzzle P, Z.Undoable → ∃ σ : P × P → Bool,
        Plays (Setting F σ) read Z (24 * (size P * size P) + 52 * size P + 6) ∧
        Blind (Setting F σ) read Z := by
  have inputs : ∀ p q : P, (Gates.none : Gates (Input P (P × P)) 0).Has fun z => z (.inr (p, q)) :=
    fun p q => has_input _ _
  obtain ⟨g, D, hg, _, out, ho⟩ := table start Listed.all Listed.all _ inputs
  have hg' : g = 4 * (size P * size P) + 8 * size P := by
    have e : g = 0 + 4 * size P + size P * (4 * size P + 4) := hg
    rw [e, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (size P) 4, Nat.mul_assoc]
    omega
  refine ⟨Piece P g, inferInstance, rules D out,
    fun s => lead start (shown s) Listed.all, rules_short D out, ?_, ?_, ?_⟩
  · rw [rules_count, hg']; omega
  · rw [size_piece, hg']; omega
  · intro Z undo
    refine ⟨fun pq => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2), ?_⟩
    rw [setting_eq]
    have right : Right D out (fun pq : P × P => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2))
        (fun x => lead start x Listed.all) Z := by
      intro x y _
      unfold Says
      rw [ho]
      exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    have onto := fun p => lead_onto start Listed.all p (Listed.complete p)
    have plays := machine_plays undo onto right
    have e : 4 * size P + 6 * g + 6 = 24 * (size P * size P) + 52 * size P + 6 := by
      rw [hg']; omega
    rw [e] at plays
    exact ⟨plays, machine_blind undo onto right⟩

/-- A rule in which the switches have been set for good is always met, or it is a rule about the
other pieces. -/
theorem set_rule {K : Type} (σ : S → Bool) : ∀ c : Rule (S ⊕ K),
    (∀ s : K → Bool, Holds c (join σ s)) ∨
    ∃ d : Rule K, d.length ≤ c.length ∧ ∀ s, Holds d s ↔ Holds c (join σ s)
  | [] => Or.inr ⟨[], Nat.le_refl _, fun s =>
      ⟨fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil _), fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil _)⟩⟩
  | l :: c => by
    have more : ∀ {s : K → Bool}, Holds c (join σ s) → Holds (l :: c) (join σ s) :=
      fun ⟨m, hm, e⟩ => ⟨m, List.mem_cons_of_mem _ hm, e⟩
    rcases set_rule σ c with h | ⟨d, hd, h⟩
    · exact Or.inl fun s => more (h s)
    · obtain ⟨i, b⟩ := l
      cases i with
      | inl a =>
        by_cases e : σ a = b
        · exact Or.inl fun s => ⟨_, List.mem_cons_self _ _, e⟩
        · refine Or.inr ⟨d, Nat.le_succ_of_le hd, fun s => ⟨fun hs => more ((h s).1 hs), ?_⟩⟩
          intro ⟨m, hm, e'⟩
          rcases List.mem_cons.1 hm with hm | hm
          · rw [hm] at e'; exact absurd e' e
          · exact (h s).2 ⟨m, hm, e'⟩
      | inr k =>
        refine Or.inr ⟨(k, b) :: d, Nat.succ_le_succ hd, fun s => ⟨?_, ?_⟩⟩
        · intro ⟨m, hm, e'⟩
          rcases List.mem_cons.1 hm with hm | hm
          · rw [hm] at e'; exact ⟨_, List.mem_cons_self _ _, e'⟩
          · exact more ((h s).1 ⟨m, hm, e'⟩)
        · intro ⟨m, hm, e'⟩
          rcases List.mem_cons.1 hm with hm | hm
          · rw [hm] at e'; exact ⟨_, List.mem_cons_self _ _, e'⟩
          · obtain ⟨m', hm', e''⟩ := (h s).2 ⟨m, hm, e'⟩
            exact ⟨m', List.mem_cons_of_mem _ hm', e''⟩

/-- Once the switches are set for good, they can be left out of the rules. -/
theorem set_rules {K : Type} (σ : S → Bool) : ∀ F : List (Rule (S ⊕ K)), Short F →
    ∃ G : List (Rule K), Short G ∧ ∀ s, Meets G s ↔ Meets F (join σ s)
  | [], _ => ⟨[], short_nil, fun _ => ⟨fun _ => meets_nil, fun _ => meets_nil⟩⟩
  | c :: F, short => by
    obtain ⟨G, sg, h⟩ := set_rules σ F fun d hd => short d (List.mem_cons_of_mem _ hd)
    rcases set_rule σ c with hc | ⟨d, hd, hc⟩
    · refine ⟨G, sg, fun s => ?_⟩
      rw [meets_cons, h s]
      exact ⟨fun a => ⟨hc s, a⟩, fun a => a.2⟩
    · refine ⟨d :: G, short_cons (Nat.le_trans hd (short c (List.mem_cons_self _ _))) sg,
        fun s => ?_⟩
      rw [meets_cons, meets_cons, h s, hc s]

/-- **Every finite puzzle whose moves can be undone is a machine that can be played with closed
eyes.** The pieces have two positions, and no rule names more than three pieces. A puzzle with a
move that cannot be undone is not a machine at all. -/
theorem blind_iff_undoable (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
      Short F ∧ Plays (Meets F) read Z d ∧ Blind (Meets F) read Z := by
  constructor
  · intro undo
    obtain ⟨K, lk, F, read, short, _, _, all⟩ := blind_box P start
    obtain ⟨σ, plays, blind⟩ := all Z undo
    obtain ⟨G, sg, h⟩ := set_rules σ F short
    have e : Setting F σ = Meets G := funext fun s => propext (h s).symm
    rw [e] at plays blind
    exact ⟨K, lk, G, read, _, sg, plays, blind⟩
  · intro ⟨K, _, F, read, d, _, plays, _⟩
    exact undoable_of_plays plays

/-! ### A box with short programs -/

/-- Every piece that is not in the list is off in these pictures. -/
theorem pictures_off : ∀ (l : List V) {x : V → Bool} {v : V}, x ∈ pictures l → v ∉ l → x v = false
  | [], x, v, h, _ => by rw [List.mem_singleton.1 h]
  | w :: l, x, v, h, hv => by
    have h1 : v ≠ w := fun e => hv (e ▸ List.mem_cons_self _ _)
    have h2 : v ∉ l := fun m => hv (List.mem_cons_of_mem _ m)
    unfold pictures at h
    rcases List.mem_append.1 h with h | h
    · exact pictures_off l h h2
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      rw [← e, put_other _ _ h1]
      exact pictures_off l hy h2

/-- The list of pictures names no picture twice. -/
theorem pictures_nodup : ∀ l : List V, l.Nodup → (pictures l).Nodup
  | [], _ => List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩
  | v :: l, h => by
    obtain ⟨hv, hl⟩ := List.nodup_cons.1 h
    have ih := pictures_nodup l hl
    unfold pictures
    refine List.pairwise_append.2 ⟨ih, List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ ih), ?_⟩
    · intro x y hx hy ne e
      refine ne (funext fun w => ?_)
      by_cases hw : w = v
      · rw [hw, pictures_off l hx hv, pictures_off l hy hv]
      · have := congrFun e w
        rwa [put_other _ _ hw, put_other _ _ hw] at this
    · intro x hx y hy e
      obtain ⟨z, _, hz⟩ := List.mem_map.1 hy
      have h1 := pictures_off l hx hv
      rw [e, ← hz, put_same] at h1
      exact Bool.noConfusion h1

theorem fins_nodup : ∀ n, (fins n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.pairwise_map.2 ?_⟩
    · obtain ⟨k, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero k e
    · exact List.Pairwise.imp (fun ne e => ne (Fin.succ_inj.1 e)) (fins_nodup n)

/-- The bits of the list as they are in `z`. All other bits are off. -/
noncomputable def only (z : Input V S → Bool) : List (Bool × V) → Bool × V → Bool
  | [] => fun _ => false
  | b :: l => put (only z l) b (z (.inl b))

theorem only_in (z : Input V S → Bool) : ∀ (l : List (Bool × V)) {b : Bool × V}, b ∈ l →
    only z l b = z (.inl b)
  | [], _, h => absurd h (List.not_mem_nil _)
  | c :: l, b, h => by
    by_cases e : b = c
    · rw [e]; exact put_same _ _ _
    · rw [show only z (c :: l) b = only z l b from put_other _ _ e]
      exact only_in z l ((List.mem_cons.1 h).resolve_left e)

/-- A circuit that looks up an entry of a table. The bits in the list say which entry. -/
theorem lookup : ∀ (l : List (Bool × V)) {g : Nat} (C : Gates (Input V S) g)
    (e : (Bool × V → Bool) → (Input V S → Bool) → Bool), (∀ x, C.Has (e x)) →
    ∃ (g' : Nat) (D : Gates (Input V S) g'), g' + 4 = g + 4 * 2 ^ l.length ∧
      (∀ f, C.Has f → D.Has f) ∧ D.Has fun z => e (only z l) z
  | [], g, C, e, h => ⟨g, C, rfl, fun _ hf => hf, h _⟩
  | b :: l, g, C, e, h => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := lookup l C (fun x => e (put x b true)) fun x => h _
    obtain ⟨g2, D2, e2, k2, n2⟩ := lookup l D1 (fun x => e (put x b false)) fun x => k1 _ (h _)
    obtain ⟨D3, k3, n3⟩ := choose D2 (has_input D2 (.inl b)) (k2 _ n1) n2
    refine ⟨g2 + 4, D3, ?_, fun f hf => k3 _ (k2 _ (k1 _ hf)), ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      omega
    · have eq : (fun z : Input V S → Bool => e (only z (b :: l)) z) = fun z =>
          bif z (.inl b) then e (put (only z l) b true) z else e (put (only z l) b false) z := by
        funext z
        show e (put (only z l) b (z (.inl b))) z = _
        cases z (.inl b) <;> rfl
      rw [eq]
      exact n3

open Classical in
/-- If there are enough different things, they can carry all the names of a list. -/
theorem name_all {X : Type} (start : P) : ∀ (ps : List P) (xs : List X), xs.Nodup →
    ps.length ≤ xs.length → ∃ f : X → P, ∀ p, p ∈ ps → ∃ x, x ∈ xs ∧ f x = p
  | [], _, _, _ => ⟨fun _ => start, fun _ h => absurd h (List.not_mem_nil _)⟩
  | _ :: _, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | p :: ps, x :: xs, different, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.1 different
    obtain ⟨f, hf⟩ := name_all start ps xs hxs (Nat.le_of_succ_le_succ h)
    refine ⟨fun y => if y = x then p else f y, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with e | hq
    · exact ⟨x, List.mem_cons_self _ _, (if_pos rfl).trans e.symm⟩
    · obtain ⟨y, hy, e⟩ := hf q hq
      have other : y ≠ x := fun e' => hx (e' ▸ hy)
      exact ⟨y, List.mem_cons_of_mem _ hy, (if_neg other).trans e⟩

/-- Enough bits for `N` names, but not many more pictures than names. -/
theorem enough_bits : ∀ N : Nat, 1 ≤ N → ∃ n, N ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * N
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨0, by decide, by decide⟩
  | N + 2, _ => by
    obtain ⟨n, h1, h2⟩ := enough_bits (N + 1) (by omega)
    by_cases h : N + 2 ≤ 2 ^ n
    · exact ⟨n, h, by omega⟩
    · refine ⟨n + 1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

/-- A larger bound is still a bound. -/
theorem more_time {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {d d' : Nat}
    (plays : Plays L read Z d) (h : d ≤ d') : Plays L read Z d' :=
  ⟨plays.shows, plays.same, fun k s t a b r =>
    let ⟨m, hm, play⟩ := plays.quick k s t a b r
    ⟨m, Nat.le_trans hm (Nat.mul_le_mul_left _ h), play⟩⟩

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

theorem below_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have := below_pow n
    rw [Nat.pow_succ]
    omega

open Classical in
/-- **One box plays every puzzle with closed eyes, and its programs are short.** Here the position
of the puzzle is written with as few bits as possible, so that there are at most `2 N` pictures
for `N` positions. For a route with `k` moves at most `(4 N + k + 2) (64 N² + 4 N)` pushes are
enough, and they work from every legal state that reads the first position. -/
theorem blind_box_short (P : Type) [Listed P] (start : P) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule ((P × P) ⊕ K))) (read : (K → Bool) → P),
      Short F ∧ F.length ≤ 112 * (size P * size P) + 20 * size P ∧
      size K ≤ 48 * (size P * size P) + 8 * size P ∧
      ∀ Z : Puzzle P, Z.Undoable → ∃ σ : P × P → Bool,
        Plays (Setting F σ) read Z (96 * (size P * size P) + 8 * size P) ∧
        ∀ p l, Walk Z p l → ∃ (prog : Program K) (t : K → Bool),
          prog.length ≤ (4 * size P + l.length + 2) * (64 * (size P * size P) + 4 * size P) ∧
          Setting F σ t ∧ read t = final p l ∧ Blindly (Setting F σ) read prog p l t := by
  have one : 1 ≤ size P := List.length_pos_of_mem (Listed.complete start)
  obtain ⟨n, n1, n2⟩ := enough_bits (size P) one
  -- Give every position at least one picture of `n` bits.
  obtain ⟨pos, hpos⟩ := name_all start (Listed.all : List P) (pictures (fins n))
    (pictures_nodup _ (fins_nodup n)) (by rw [pictures_length, fins_length]; exact n1)
  have onto : ∀ p, ∃ x, pos x = p := fun p =>
    let ⟨x, _, e⟩ := hpos p (Listed.complete p)
    ⟨x, e⟩
  -- Look the two positions up in the table of the switches.
  let bits : List (Bool × Fin n) :=
    (fins n).map (fun v => (false, v)) ++ (fins n).map (fun v => (true, v))
  have all : ∀ b, b ∈ bits := fun (c, v) => by
    cases c
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨v, fins_complete n v, rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v, fins_complete n v, rfl⟩))
  have len : bits.length = n + n := by
    show ((fins n).map _ ++ (fins n).map _).length = _
    rw [List.length_append, List.length_map, List.length_map, fins_length]
  obtain ⟨g, D, hg, _, out, ho⟩ := lookup bits
    (Gates.none : Gates (Input (Fin n) (P × P)) 0)
    (fun b z => z (.inr (pos fun v => b (false, v), pos fun v => b (true, v))))
    fun b => has_input _ _
  have hg' : g + 4 ≤ 16 * (size P * size P) := by
    have sq : 2 ^ n * 2 ^ n ≤ (2 * size P) * (2 * size P) := Nat.mul_le_mul n2 n2
    have e : (2 * size P) * (2 * size P) = 4 * (size P * size P) := by
      rw [Nat.mul_mul_mul_comm]
    rw [hg, len, Nat.pow_add]
    rw [e] at sq
    omega
  have hn : n ≤ 2 * size P := Nat.le_trans (Nat.le_of_lt (below_pow n)) n2
  have hs := size_fin n
  refine ⟨Piece (Fin n) g, inferInstance, rules D out, fun s => pos (shown s),
    rules_short D out, ?_, ?_, ?_⟩
  · rw [rules_count, hs]; omega
  · rw [size_piece, hs]; omega
  · intro Z undo
    refine ⟨fun pq => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2), ?_⟩
    rw [setting_eq]
    have right : Right D out (fun pq : P × P => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2))
        pos Z := by
      intro x y _
      unfold Says
      rw [ho]
      have e1 : (fun v => only (seen x y fun pq : P × P =>
          decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2)) bits (false, v)) = x :=
        funext fun v => only_in _ bits (all _)
      have e2 : (fun v => only (seen x y fun pq : P × P =>
          decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2)) bits (true, v)) = y :=
        funext fun v => only_in _ bits (all _)
      show seen x y (fun pq : P × P => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2))
        (.inr (pos fun v => only _ bits (false, v), pos fun v => only _ bits (true, v))) = true ↔ _
      rw [e1, e2]
      exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    refine ⟨more_time (machine_plays undo onto right) (by rw [hs]; omega), ?_⟩
    intro p l walk
    obtain ⟨prog, t, h, rest⟩ := blind_play undo onto right p l walk
    refine ⟨prog, t, ?_, rest⟩
    rw [h, hs]
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Every machine of two-position pieces can be solved with closed eyes -/

section Solve

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P}

/-- Every push of the program moves a piece when the program runs from `s`. -/
def Active (L : (I → Bool) → Prop) : Program I → (I → Bool) → Prop
  | [], _ => True
  | m :: w, s => push L m s ≠ s ∧ Active L w (push L m s)

theorem active_append : ∀ (u v : Program I) (s : I → Bool),
    Active L (u ++ v) s ↔ Active L u s ∧ Active L v (run L u s)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | m :: u, v, s => by
    have ih := active_append u v (push L m s)
    exact ⟨fun h => ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩, fun h => ⟨h.1.1, ih.2 ⟨h.1.2, h.2⟩⟩⟩

/-- A piece that moves was in its other position before. -/
theorem moved {m : I × Bool} {s : I → Bool} (h : push L m s ≠ s) : s m.1 = !m.2 := by
  have e : s m.1 ≠ m.2 := fun e => h (push_idle (i := m.1) (b := m.2) e)
  cases h1 : s m.1 <;> cases h2 : m.2 <;> simp_all

/-- If all pushes of a program move pieces from `s` and also from `t`, then `s` and `t` agree on
every piece that the program names. -/
theorem active_same {i : I} : ∀ (w : Program I) {s t : I → Bool}, Active L w s → Active L w t →
    (∃ m, m ∈ w ∧ m.1 = i) → s i = t i
  | [], _, _, _, _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil _)
  | m :: w, s, t, a, b, ⟨n, hn, e⟩ => by
    by_cases h : m.1 = i
    · rw [← h, moved a.1, moved b.1]
    · have hw : n ∈ w := (List.mem_cons.1 hn).resolve_left fun h' => h (by rw [← h', e])
      have := active_same w a.2 b.2 ⟨n, hw, e⟩
      rwa [push_other h, push_other h] at this

/-- A program cannot move pieces with all its pushes twice in a row, unless it comes back to the
state where it started. -/
theorem active_twice {w : Program I} {s : I → Bool} (a : Active L w s)
    (b : Active L w (run L w s)) : run L w s = s := by
  funext i
  by_cases h : ∃ m, m ∈ w ∧ m.1 = i
  · exact (active_same w a b h).symm
  · exact run_other w fun m hm e => h ⟨m, hm, e⟩

theorem first_idle : ∀ (w : Program I) {t : I → Bool}, ¬ Active L w t →
    ∃ u m v, w = u ++ m :: v ∧ Active L u t ∧ push L m (run L u t) = run L u t
  | [], _, h => absurd trivial h
  | m :: w, t, h => by
    by_cases e : push L m t = t
    · exact ⟨[], m, w, rfl, trivial, e⟩
    · obtain ⟨u, n, v, hw, a, i⟩ := first_idle w fun a => h ⟨e, a⟩
      exact ⟨m :: u, n, v, by rw [hw]; rfl, ⟨e, a⟩, i⟩

/-- **Two states can be brought together without looking.** If `n` moves lead from one state to the
other, then there is a program with at most `n (n + 1) / 2` pushes that leads both to the same
state. -/
theorem meet : ∀ (n : Nat) (w : Program I) {s : I → Bool}, w.length ≤ n → Active L w s →
    ∃ prog : Program I, 2 * prog.length ≤ n * (n + 1) ∧ run L prog s = run L prog (run L w s)
  | 0, w, s, hn, _ => by
    have e : w = [] := List.length_eq_zero.1 (Nat.le_zero.1 hn)
    rw [e]
    exact ⟨[], Nat.le_refl _, rfl⟩
  | n + 1, w, s, hn, a => by
    by_cases b : Active L w (run L w s)
    · exact ⟨[], Nat.zero_le _, (active_twice a b).symm⟩
    · -- Some push is idle for the second state. Up to there both walk along the same way.
      obtain ⟨u, m, v, hw, au, idle⟩ := first_idle w b
      have len : u.length + v.length + 1 = w.length := by
        rw [hw, List.length_append, List.length_cons]; omega
      have a' := a
      rw [hw] at a'
      obtain ⟨_, _, av⟩ := (active_append u (m :: v) s).1 a'
      have rw1 : run L v (push L m (run L u s)) = run L w s := by
        rw [hw, run_append]; rfl
      have next : Active L (v ++ u) (push L m (run L u s)) :=
        (active_append v u _).2 ⟨av, by rw [rw1]; exact au⟩
      obtain ⟨prog, hp, e⟩ := meet n (v ++ u) (by rw [List.length_append]; omega) next
      refine ⟨(u ++ [m]) ++ prog, ?_, ?_⟩
      · rw [List.length_append, List.length_append, List.length_singleton]
        have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
          rw [Nat.mul_comm]
          exact Nat.add_mul n 2 (n + 1)
        rw [h1]
        omega
      · have p1 : run L (u ++ [m]) s = push L m (run L u s) := by rw [run_append]; rfl
        have p2 : run L (u ++ [m]) (run L w s) = run L u (run L w s) := by
          rw [run_append]; exact idle
        rw [run_append (u ++ [m]), run_append (u ++ [m]), p1, p2, e, run_append, rw1]

/-- Pushes that do nothing can be left out. -/
theorem make_active : ∀ (w : Program I) (s : I → Bool),
    ∃ w' : Program I, w'.length ≤ w.length ∧ Active L w' s ∧ run L w' s = run L w s
  | [], _ => ⟨[], Nat.le_refl _, trivial, rfl⟩
  | m :: w, s => by
    obtain ⟨w', h1, h2, h3⟩ := make_active w (push L m s)
    by_cases e : push L m s = s
    · refine ⟨w', Nat.le_succ_of_le h1, by rw [e] at h2; exact h2, ?_⟩
      show _ = run L w (push L m s)
      rw [← h3, e]
    · exact ⟨m :: w', Nat.succ_le_succ h1, ⟨e, h2⟩, h3⟩

/-- Every program can be undone when the state is known. -/
theorem undo_run : ∀ (w : Program I) {s : I → Bool}, L s → ∃ w' : Program I,
    w'.length ≤ w.length ∧ run L w' (run L w s) = s
  | [], _, _ => ⟨[], Nat.le_refl _, rfl⟩
  | m :: w, s, l => by
    obtain ⟨w', h, e⟩ := undo_run w (push_legal m l)
    by_cases i : push L m s = s
    · refine ⟨w', Nat.le_succ_of_le h, ?_⟩
      show run L w' (run L w (push L m s)) = s
      rw [e, i]
    · refine ⟨w' ++ [(m.1, !m.2)], by rw [List.length_append]; exact Nat.succ_le_succ h, ?_⟩
      show run L (w' ++ [(m.1, !m.2)]) (run L w (push L m s)) = s
      rw [run_append, e]
      exact push_ok (moved i) (fun j h => (push_other (Ne.symm h)).symm) l

/-- Every play is the run of a program. -/
theorem play_run {s t : I → Bool} {k m : Nat} (p : Play L read s k m t) :
    L s ∧ ∃ w : Program I, w.length = m ∧ run L w s = t := by
  have step : ∀ {t u : I → Bool}, OneMove t u → L u → ∃ m, push L m t = u := by
    intro t u ⟨i, _, rest⟩ l
    exact ⟨(i, u i), push_ok rfl rest l⟩
  induction p with
  | stay l => exact ⟨l, [], rfl, rfl⟩
  | still _ mv l _ ih =>
    obtain ⟨ls, w, hw, e⟩ := ih
    obtain ⟨m, hm⟩ := step mv l
    exact ⟨ls, w ++ [m], by rw [List.length_append, hw]; rfl, by rw [run_append, e]; exact hm⟩
  | turn _ mv l _ ih =>
    obtain ⟨ls, w, hw, e⟩ := ih
    obtain ⟨m, hm⟩ := step mv l
    exact ⟨ls, w ++ [m], by rw [List.length_append, hw]; rfl, by rw [run_append, e]; exact hm⟩

theorem gather {goal : I → Bool} (hg : L goal) : ∀ ss : List (I → Bool), ∃ prog : Program I,
    ∀ s, s ∈ ss → L s → (∃ w, run L w s = goal) → run L prog s = goal
  | [] => ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: ss => by
    obtain ⟨p0, h0⟩ := gather hg ss
    by_cases c : L a ∧ ∃ w, run L w a = goal
    · obtain ⟨la, w, hw⟩ := c
      -- The first program takes `a` to some state. Bring this state and the goal together.
      obtain ⟨b, _, hb⟩ := undo_run p0 la
      obtain ⟨w', _, aw, ew⟩ := make_active (L := L) (b ++ w) (run L p0 a)
      rw [run_append, hb, hw] at ew
      obtain ⟨p1, _, h1⟩ := meet w'.length w' (Nat.le_refl _) aw
      rw [ew] at h1
      -- From there go back to the goal.
      obtain ⟨p2, _, h2⟩ := undo_run p1 hg
      refine ⟨p0 ++ (p1 ++ p2), fun s hs ls ways => ?_⟩
      rw [run_append, run_append]
      rcases List.mem_cons.1 hs with e | hs
      · rw [e, h1, h2]
      · rw [h0 s hs ls ways, h2]
    · refine ⟨p0, fun s hs ls ways => ?_⟩
      rcases List.mem_cons.1 hs with e | hs
      · rw [e] at ls ways; exact absurd ⟨ls, ways⟩ c
      · exact h0 s hs ls ways

/-- **One program solves everything.** Take any machine of finitely many two-position pieces, with
any legal states and any goal. There is one fixed list of pushes that leads to the goal from every
state from which the goal can be reached at all. The player needs to see nothing. -/
theorem solve_blind [Listed I] (L : (I → Bool) → Prop) (read : (I → Bool) → P) (goal : I → Bool)
    (hg : L goal) : ∃ prog : Program I, ∀ s, (∃ k m, Play L read s k m goal) →
      run L prog s = goal := by
  obtain ⟨prog, h⟩ := gather hg (pictures Listed.all)
  refine ⟨prog, fun s ⟨k, m, p⟩ => ?_⟩
  obtain ⟨ls, w, _, e⟩ := play_run p
  exact h s (pictures_complete _ s fun v h => absurd (Listed.complete v) h) ls ⟨w, e⟩

/-- **One program solves the puzzle from everywhere.** Take any machine of finitely many
two-position pieces that is the puzzle, and any position `q`. One fixed list of pushes leads to the
same state, which reads `q`, from every legal state whose position has a solution to `q`. The
player does not even need to see the reading. -/
theorem solve_puzzle [Listed I] {Z : Puzzle P} {d : Nat} (T : Plays L read Z d) (q : P) :
    ∃ (prog : Program I) (t : I → Bool), L t ∧ read t = q ∧
      ∀ s, L s → (∃ k, Z.Route (read s) k q) → run L prog s = t := by
  obtain ⟨t, lt, rt⟩ := T.shows q
  obtain ⟨prog, h⟩ := solve_blind L read t lt
  refine ⟨prog, t, lt, rt, fun s ls ⟨k, r⟩ => h s ⟨k, ?_⟩⟩
  rw [← rt] at r
  exact (T.same k s t ls lt).2 r

/-- The run of the program from `s` passes through the state `t`. -/
def Passes (L : (I → Bool) → Prop) (prog : Program I) (s t : I → Bool) : Prop :=
  ∃ a b, prog = a ++ b ∧ run L a s = t

open Classical in
theorem pass_all : ∀ T : List (((I → Bool) → Bool) × (I → Bool) × (I → Bool)), ∃ prog : Program I,
    ∀ f s t, (f, s, t) ∈ T → f s = true → (∃ w, run (fun s => f s = true) w s = t) →
      Passes (fun s => f s = true) prog s t
  | [] => ⟨[], fun _ _ _ h => absurd h (List.not_mem_nil _)⟩
  | (f, s, t) :: T => by
    obtain ⟨p, h⟩ := pass_all T
    by_cases c : f s = true ∧ ∃ w, run (fun s => f s = true) w s = t
    · -- First undo everything, then go to the goal of the new machine.
      obtain ⟨l, w, hw⟩ := c
      obtain ⟨b, _, hb⟩ := undo_run (L := fun s => f s = true) p l
      refine ⟨p ++ (b ++ w), fun f' s' t' m l' ways => ?_⟩
      rcases List.mem_cons.1 m with e | m
      · obtain ⟨rfl, rfl, rfl⟩ : f' = f ∧ s' = s ∧ t' = t := by
          injection e with e1 e2
          injection e2 with e2 e3
          exact ⟨e1, e2, e3⟩
        exact ⟨p ++ (b ++ w), [], (List.append_nil _).symm, by rw [run_append, run_append, hb, hw]⟩
      · obtain ⟨a, b', e, ha⟩ := h f' s' t' m l' ways
        exact ⟨a, b' ++ (b ++ w), by rw [e, List.append_assoc], ha⟩
    · refine ⟨p, fun f' s' t' m l' ways => ?_⟩
      rcases List.mem_cons.1 m with e | m
      · obtain ⟨rfl, rfl, rfl⟩ : f' = f ∧ s' = s ∧ t' = t := by
          injection e with e1 e2
          injection e2 with e2 e3
          exact ⟨e1, e2, e3⟩
        exact absurd ⟨l', ways⟩ c
      · exact h f' s' t' m l' ways

open Classical in
/-- **One list of pushes opens every box.** Fix the pieces, each with two positions. There is one
list of pushes that works for all machines with these pieces at once. Whatever the legal states
are, and whatever the start and the goal are, the run passes through the goal if the goal can be
reached at all. So the player does not even need to know the rules. -/
theorem one_list (I : Type) [Listed I] : ∃ prog : Program I, ∀ (P : Type) (L : (I → Bool) → Prop)
    (read : (I → Bool) → P) (s goal : I → Bool), (∃ k m, Play L read s k m goal) →
    Passes L prog s goal := by
  let states : List (I → Bool) := pictures Listed.all
  have all : ∀ s : I → Bool, s ∈ states := fun s =>
    pictures_complete _ s fun v h => absurd (Listed.complete v) h
  obtain ⟨prog, h⟩ := pass_all ((pictures states).bind fun f => states.bind fun s =>
    states.map fun t => (f, s, t))
  refine ⟨prog, fun P L read s goal ⟨k, m, p⟩ => ?_⟩
  obtain ⟨ls, w, _, e⟩ := play_run p
  have same : (fun s => decide (L s) = true) = L := funext fun s => propext (decide_eq_true_iff _)
  have := h (fun s => decide (L s)) s goal
    (List.mem_bind.2 ⟨_, pictures_complete _ _ fun v h => absurd (all v) h,
      List.mem_bind.2 ⟨s, all s, List.mem_map.2 ⟨goal, all goal, rfl⟩⟩⟩)
    (decide_eq_true ls) (by rw [same]; exact ⟨w, e⟩)
  rwa [same] at this

/-- A puzzle that is moved by turns cannot be solved like this. A turn, like a turn of the Rubik's
Cube, takes different positions to different positions. So no list of turns brings two different
positions to the same position. -/
theorem turns_keep_apart {X : Type} : ∀ (turns : List (X → X)),
    (∀ f, f ∈ turns → ∀ x y, f x = f y → x = y) → ∀ {x y : X},
    turns.foldl (fun x f => f x) x = turns.foldl (fun x f => f x) y → x = y
  | [], _, _, _, h => h
  | f :: turns, one, x, y, h =>
    one f (List.mem_cons_self _ _) x y
      (turns_keep_apart turns (fun g hg => one g (List.mem_cons_of_mem _ hg)) h)

end Solve

/-! ### A machine that cannot be played with closed eyes -/

/-- A machine is the puzzle if hidden moves connect all states with the same reading, and the moves
that change the reading are exactly the moves of the puzzle. -/
theorem plays_of {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {D : Nat}
    (shows : ∀ p, ∃ s, L s ∧ read s = p)
    (inside : ∀ s t, L s → L t → read s = read t → ∃ m, m ≤ D ∧ Play L read s 0 m t)
    (only : ∀ s t, L s → L t → OneMove s t → read t ≠ read s → Z.move (read s) (read t))
    (across : ∀ p q, Z.move p q → ∃ s t, L s ∧ L t ∧ OneMove s t ∧ read s = p ∧ read t = q) :
    Plays L read Z (D + 1) := by
  have sound : ∀ {k m s t}, Play L read s k m t → Z.Route (read s) k (read t) := by
    intro k m s t play
    induction play with
    | stay _ => exact .stay
    | still _ _ _ r ih => rw [r]; exact ih
    | turn p mv l r ih => exact .move ih (only _ _ p.finish l mv r)
  have complete : ∀ {k p q}, Z.Route p k q → ∀ s t, L s → L t → read s = p → read t = q →
      ∃ m, m ≤ k * (D + 1) + D ∧ Play L read s k m t := by
    intro k p q r
    induction r with
    | stay =>
      intro s t ls lt hs ht
      obtain ⟨m, hm, play⟩ := inside s t ls lt (hs.trans ht.symm)
      exact ⟨m, by omega, play⟩
    | @move k q r _ mv ih =>
      intro s t ls lt hs ht
      obtain ⟨u, v, lu, lv, uv, hu, hv⟩ := across q r mv
      obtain ⟨m1, h1, p1⟩ := ih s u ls lu hs hu
      obtain ⟨m2, h2, p2⟩ := inside v t lv lt (hv.trans ht.symm)
      have ne : read v ≠ read u := by
        rw [hu, hv]
        intro e
        rw [e] at mv
        exact Z.changes _ mv
      refine ⟨m1 + 1 + m2, ?_, (Play.turn p1 uv lv ne).trans p2⟩
      rw [Nat.succ_mul]
      omega
  refine ⟨shows, fun k s t ls lt => ⟨fun ⟨_, play⟩ => sound play, fun r => ?_⟩,
    fun k s t ls lt r => ?_⟩
  · obtain ⟨m, _, play⟩ := complete r s t ls lt rfl rfl
    exact ⟨m, play⟩
  · obtain ⟨m, hm, play⟩ := complete r s t ls lt rfl rfl
    refine ⟨m, Nat.le_trans hm ?_, play⟩
    rw [Nat.add_mul]
    omega

/-- The puzzle with three positions in a row. A move goes to a neighbour. -/
def row : Puzzle (Fin 3) where
  move p q := p.val + 1 = q.val ∨ q.val + 1 = p.val
  changes p h := by omega

/-- The state in which the four pieces are at `a`, `b`, `c` and `d`. -/
def four (a b c d : Bool) : Fin 4 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Three rules about four pieces. -/
def trapRules : List (Rule (Fin 4)) :=
  [[(0, false), (2, false)], [(0, false), (1, false), (3, true)], [(0, true), (2, true), (3, false)]]

/-- The reading. One state reads `0`, one state reads `2`, and all others read `1`. -/
def trapRead (s : Fin 4 → Bool) : Fin 3 :=
  match s 0, s 1, s 2, s 3 with
  | false, false, true, false => 0
  | true, true, false, true => 2
  | _, _, _, _ => 1

theorem four_eq (s : Fin 4 → Bool) : s = four (s 0) (s 1) (s 2) (s 3) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- Which of the sixteen states are legal. -/
def trapLegal (a b c d : Bool) : Bool :=
  (!a || !c) && ((!a || !b || d) && (a || c || !d))

theorem trap_legal (a b c d : Bool) : Meets trapRules (four a b c d) ↔ trapLegal a b c d = true := by
  unfold trapRules
  rw [meets_cons, meets_cons, meets_cons, holds_three, holds_three]
  have h : Holds [((0 : Fin 4), false), (2, false)] (four a b c d) ↔ a = false ∨ c = false := by
    constructor
    · intro ⟨l, hl, e⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with h | h <;> rw [h] at e
      · exact Or.inl e
      · exact Or.inr e
    · intro h
      rcases h with h | h
      · exact ⟨_, List.mem_cons_self _ _, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), h⟩
  rw [h]
  show ((a = false ∨ c = false) ∧ (a = false ∨ b = false ∨ d = true) ∧
    (a = true ∨ c = true ∨ d = false) ∧ _) ↔ _
  cases a <;> cases b <;> cases c <;> cases d <;> simp [trapLegal, meets_nil]

/-- What a push does to the four pieces. -/
def trapStep : Fin 4 × Bool → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool
  | (0, e), (a, b, c, d) => bif trapLegal e b c d then (e, b, c, d) else (a, b, c, d)
  | (1, e), (a, b, c, d) => bif trapLegal a e c d then (a, e, c, d) else (a, b, c, d)
  | (2, e), (a, b, c, d) => bif trapLegal a b e d then (a, b, e, d) else (a, b, c, d)
  | (3, e), (a, b, c, d) => bif trapLegal a b c e then (a, b, c, e) else (a, b, c, d)

/-- The state with the four given positions. -/
def at4 (x : Bool × Bool × Bool × Bool) : Fin 4 → Bool := four x.1 x.2.1 x.2.2.1 x.2.2.2

theorem trap_push (m : Fin 4 × Bool) (x : Bool × Bool × Bool × Bool) :
    push (Meets trapRules) m (at4 x) = at4 (trapStep m x) := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨i, e⟩ := m
  have key : ∀ {a' b' c' d' : Bool}, four a' b' c' d' i = e →
      (∀ j, j ≠ i → four a' b' c' d' j = four a b c d j) →
      push (Meets trapRules) (i, e) (four a b c d) =
        at4 (bif trapLegal a' b' c' d' then (a', b', c', d') else (a, b, c, d)) := by
    intro a' b' c' d' h rest
    cases l : trapLegal a' b' c' d' with
    | true => exact push_ok h rest ((trap_legal _ _ _ _).2 l)
    | false =>
      refine push_blocked fun f => ?_
      rw [put_eq h rest, trap_legal, l] at f
      exact Bool.noConfusion f
  have other : ∀ {a' b' c' d' : Bool}, (i ≠ 0 → a' = a) → (i ≠ 1 → b' = b) → (i ≠ 2 → c' = c) →
      (i ≠ 3 → d' = d) → ∀ j, j ≠ i → four a' b' c' d' j = four a b c d j := by
    intro a' b' c' d' h0 h1 h2 h3 j hj
    match j with
    | 0 => exact h0 (Ne.symm hj)
    | 1 => exact h1 (Ne.symm hj)
    | 2 => exact h2 (Ne.symm hj)
    | 3 => exact h3 (Ne.symm hj)
  match i with
  | 0 => exact key rfl (other (fun h => absurd rfl h) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  | 1 => exact key rfl (other (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) fun _ => rfl)
  | 2 => exact key rfl (other (fun _ => rfl) (fun _ => rfl) (fun h => absurd rfl h) fun _ => rfl)
  | 3 => exact key rfl (other (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun h => absurd rfl h)

theorem record_head {L : (I → Bool) → Prop} {read : (I → Bool) → P} : ∀ (prog : Program I)
    (s : I → Bool), ∃ l, record L read prog s = read s :: l
  | [], _ => ⟨[], rfl⟩
  | m :: prog, s => by
    by_cases h : read (push L m s) = read s
    · obtain ⟨l, e⟩ := record_head prog (push L m s)
      exact ⟨l, by rw [record_same h, e, h]⟩
    · exact ⟨_, record_new h⟩

/-- The reading of four given positions. -/
def read4 (x : Bool × Bool × Bool × Bool) : Fin 3 := trapRead (at4 x)

/-- The first push of a program for four given positions. -/
theorem trap_record (m : Fin 4 × Bool) (prog : Program (Fin 4)) (x : Bool × Bool × Bool × Bool) :
    (read4 (trapStep m x) = read4 x → record (Meets trapRules) trapRead (m :: prog) (at4 x) =
      record (Meets trapRules) trapRead prog (at4 (trapStep m x))) ∧
    (read4 (trapStep m x) ≠ read4 x → record (Meets trapRules) trapRead (m :: prog) (at4 x) =
      read4 x :: record (Meets trapRules) trapRead prog (at4 (trapStep m x))) := by
  constructor
  · intro h
    rw [record_same (by rw [trap_push]; exact h), trap_push]
  · intro h
    rw [record_new (by rw [trap_push]; exact h), trap_push]
    rfl

/-- One machine reads `2` and must stay. Another one reads `1`, and it cannot reach `2` without the
push that makes the first one leave. -/
theorem trap_late : ∀ (prog : Program (Fin 4)) (x : Bool × Bool × Bool × Bool),
    x ∈ [(false, true, true, true), (false, true, true, false), (false, true, false, false)] →
    record (Meets trapRules) trapRead prog (at4 x) = [1, 2] →
    record (Meets trapRules) trapRead prog (at4 (true, true, false, true)) = [2] → False
  | [], x, _, h, _ => by
    have h : [read4 x] = [1, 2] := h
    exact absurd h (by simp)
  | (i, e) :: prog, x, hx, h1, h2 => by
    have facts : ∀ i : Fin 4, ∀ e : Bool, ((i, e) = (1, false) ∧
        read4 (trapStep (i, e) (true, true, false, true)) ≠ 2) ∨
        (trapStep (i, e) (true, true, false, true) = (true, true, false, true) ∧
        ∀ x, x ∈ [(false, true, true, true), (false, true, true, false), (false, true, false, false)] →
          trapStep (i, e) x ∈
            [(false, true, true, true), (false, true, true, false), (false, true, false, false)]) := by
      decide
    have ones : ∀ x, x ∈ [(false, true, true, true), (false, true, true, false),
        (false, true, false, false)] → read4 x = 1 := by decide
    rcases facts i e with ⟨_, f⟩ | ⟨f, g⟩
    · rw [(trap_record (i, e) prog _).2 f] at h2
      exact record_ne _ _ (List.cons.inj h2).2
    · rw [(trap_record (i, e) prog _).1 (by rw [f]), f] at h2
      have hx' := g x hx
      rw [(trap_record (i, e) prog x).1 ((ones _ hx').trans (ones _ hx).symm)] at h1
      exact trap_late prog _ hx' h1 h2

/-- No program changes the reading from `1` to `2` and nothing else from both of these states. -/
theorem trap_start : ∀ prog : Program (Fin 4),
    record (Meets trapRules) trapRead prog (at4 (false, false, true, true)) = [1, 2] →
    record (Meets trapRules) trapRead prog (at4 (true, false, false, true)) = [1, 2] → False
  | [], h, _ => by
    have h : [read4 (false, false, true, true)] = [1, 2] := h
    exact absurd h (by simp)
  | (i, e) :: prog, h1, h2 => by
    have facts : ∀ i : Fin 4, ∀ e : Bool,
        (trapStep (i, e) (false, false, true, true) = (false, false, true, true) ∧
          trapStep (i, e) (true, false, false, true) = (true, false, false, true)) ∨
        read4 (trapStep (i, e) (false, false, true, true)) = 0 ∨
        (trapStep (i, e) (false, false, true, true) = (false, true, true, true) ∧
          trapStep (i, e) (true, false, false, true) = (true, true, false, true)) := by
      decide
    rcases facts i e with ⟨f, g⟩ | f | ⟨f, g⟩
    · rw [(trap_record (i, e) prog _).1 (by rw [f]), f] at h1
      rw [(trap_record (i, e) prog _).1 (by rw [g]), g] at h2
      exact trap_start prog h1 h2
    · rw [(trap_record (i, e) prog _).2 (by rw [f]; decide)] at h1
      obtain ⟨l, hl⟩ := record_head (L := Meets trapRules) (read := trapRead) prog
        (at4 (trapStep (i, e) (false, false, true, true)))
      have f : trapRead (at4 (trapStep (i, e) (false, false, true, true))) = 0 := f
      rw [hl, f] at h1
      exact absurd (List.cons.inj (List.cons.inj h1).2).1 (by decide)
    · rw [(trap_record (i, e) prog _).1 (by rw [f]; decide), f] at h1
      rw [(trap_record (i, e) prog _).2 (by rw [g]; decide), g] at h2
      exact trap_late prog _ (by simp) h1 (List.cons.inj h2).2

/-- The seven states that read `1`. Each of them is one move away from the next. -/
def middle : Nat → Bool × Bool × Bool × Bool
  | 0 => (false, false, true, true)
  | 1 => (false, true, true, true)
  | 2 => (false, true, true, false)
  | 3 => (false, true, false, false)
  | 4 => (false, false, false, false)
  | 5 => (true, false, false, false)
  | _ => (true, false, false, true)

theorem trap_states {s : Fin 4 → Bool} (l : Meets trapRules s) :
    s = at4 (false, false, true, false) ∨ s = at4 (true, true, false, true) ∨
      ∃ i, i ≤ 6 ∧ s = at4 (middle i) := by
  have all : ∀ a b c d : Bool, trapLegal a b c d = true →
      (a, b, c, d) = (false, false, true, false) ∨ (a, b, c, d) = (true, true, false, true) ∨
      ∃ i, i < 7 ∧ (a, b, c, d) = middle i := by decide
  rw [four_eq s, trap_legal] at l
  have e : s = at4 (s 0, s 1, s 2, s 3) := four_eq s
  rcases all _ _ _ _ l with h | h | ⟨i, hi, h⟩
  · exact Or.inl (by rw [e, h])
  · exact Or.inr (Or.inl (by rw [e, h]))
  · exact Or.inr (Or.inr ⟨i, by omega, by rw [e, h]⟩)

theorem middle_legal (i : Nat) : Meets trapRules (at4 (middle i)) ∧ trapRead (at4 (middle i)) = 1 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨(trap_legal _ _ _ _).2 rfl, rfl⟩
  | n + 6 => exact ⟨(trap_legal _ _ _ _).2 rfl, rfl⟩

/-- Two states that differ in one piece. -/
theorem one_move {x y : Bool × Bool × Bool × Bool} (i : Fin 4) (e : Bool) (h : trapStep (i, e) x = y)
    (ne : at4 y i ≠ at4 x i) : OneMove (at4 x) (at4 y) := by
  rcases push_move (Meets trapRules) (i, e) (at4 x) with h' | h'
  · rw [trap_push, h] at h'
    exact absurd (congrFun h' i) ne
  · rw [trap_push, h] at h'
    exact h'

theorem middle_step {i : Nat} (h : i < 6) : OneMove (at4 (middle i)) (at4 (middle (i + 1))) := by
  match i with
  | 0 => exact one_move 1 true rfl (by decide)
  | 1 => exact one_move 3 false rfl (by decide)
  | 2 => exact one_move 2 false rfl (by decide)
  | 3 => exact one_move 1 false rfl (by decide)
  | 4 => exact one_move 0 true rfl (by decide)
  | 5 => exact one_move 3 true rfl (by decide)
  | n + 6 => omega

theorem middle_walk (i : Nat) : ∀ n, i + n ≤ 6 →
    Play (Meets trapRules) trapRead (at4 (middle i)) 0 n (at4 (middle (i + n)))
  | 0, _ => .stay (middle_legal i).1
  | n + 1, h => .still (middle_walk i n (by omega)) (middle_step (by omega)) (middle_legal _).1
      ((middle_legal _).2.trans (middle_legal _).2.symm)

/-- The four pieces are the puzzle with three positions in a row. -/
theorem trap_plays : Plays (Meets trapRules) trapRead row 7 := by
  have left : Meets trapRules (at4 (false, false, true, false)) := (trap_legal _ _ _ _).2 rfl
  have right : Meets trapRules (at4 (true, true, false, true)) := (trap_legal _ _ _ _).2 rfl
  have first : OneMove (at4 (false, false, true, false)) (at4 (middle 0)) :=
    one_move 3 true rfl (by decide)
  have last : OneMove (at4 (middle 6)) (at4 (true, true, false, true)) :=
    one_move 1 true rfl (by decide)
  refine plays_of (D := 6) ?_ ?_ ?_ ?_
  · intro p
    match p with
    | 0 => exact ⟨_, left, rfl⟩
    | 1 => exact ⟨_, middle_legal 0⟩
    | 2 => exact ⟨_, right, rfl⟩
  · intro s t ls lt e
    have stay : ∀ {s}, Meets trapRules s → ∃ m, m ≤ 6 ∧ Play (Meets trapRules) trapRead s 0 m s :=
      fun l => ⟨0, by omega, .stay l⟩
    rcases trap_states ls with hs | hs | ⟨i, hi, hs⟩ <;>
      rcases trap_states lt with ht | ht | ⟨j, hj, ht⟩ <;> subst hs <;> subst ht
    · exact stay ls
    · exact absurd e (by decide)
    · rw [(middle_legal j).2] at e; exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact stay ls
    · rw [(middle_legal j).2] at e; exact absurd e (by decide)
    · rw [(middle_legal i).2] at e; exact absurd e (by decide)
    · rw [(middle_legal i).2] at e; exact absurd e (by decide)
    · by_cases h : i ≤ j
      · have w := middle_walk i (j - i) (by omega)
        rw [show i + (j - i) = j by omega] at w
        exact ⟨j - i, by omega, w⟩
      · have w := middle_walk j (i - j) (by omega)
        rw [show j + (i - j) = i by omega] at w
        exact ⟨i - j, by omega, w.symm⟩
  · intro s t ls lt mv ne
    have far : ¬ OneMove (at4 (false, false, true, false)) (at4 (true, true, false, true)) := by
      intro ⟨i, _, h⟩
      by_cases h0 : (0 : Fin 4) = i
      · exact absurd (h 1 (by rw [← h0]; decide)) (by decide)
      · exact absurd (h 0 h0) (by decide)
    rcases trap_states ls with hs | hs | ⟨i, _, hs⟩ <;>
      rcases trap_states lt with ht | ht | ⟨j, _, ht⟩ <;> subst hs <;> subst ht
    · exact absurd rfl ne
    · exact absurd mv far
    · rw [(middle_legal j).2]; exact Or.inl rfl
    · exact absurd mv.symm far
    · exact absurd rfl ne
    · rw [(middle_legal j).2]; exact Or.inr rfl
    · rw [(middle_legal i).2]; exact Or.inr rfl
    · rw [(middle_legal i).2]; exact Or.inl rfl
    · exact absurd ((middle_legal j).2.trans (middle_legal i).2.symm) ne
  · intro p q mv
    have cases3 : ∀ p q : Fin 3, p.val + 1 = q.val ∨ q.val + 1 = p.val →
        (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by decide
    rcases cases3 p q mv with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst hp <;> subst hq
    · exact ⟨_, _, left, (middle_legal 0).1, first, rfl, rfl⟩
    · exact ⟨_, _, (middle_legal 0).1, left, first.symm, rfl, rfl⟩
    · exact ⟨_, _, (middle_legal 6).1, right, last, rfl, rfl⟩
    · exact ⟨_, _, right, (middle_legal 6).1, last.symm, rfl, rfl⟩

/-- **Not every machine can be played with closed eyes.** Four pieces with three short rules are
the puzzle with three positions in a row. But no program moves from the middle position to the last
one, and nowhere else, from all states that read the middle position. -/
theorem not_every_machine : ∃ (F : List (Rule (Fin 4))) (read : (Fin 4 → Bool) → Fin 3) (d : Nat),
    Short F ∧ F.length = 3 ∧ row.Undoable ∧ Plays (Meets F) read row d ∧ row.move 1 2 ∧
    (∀ prog : Program (Fin 4), ∃ s, Meets F s ∧ read s = 1 ∧ record (Meets F) read prog s ≠ [1, 2]) ∧
    ¬ Blind (Meets F) read row := by
  have none : ∀ prog : Program (Fin 4), ∃ s, Meets trapRules s ∧ trapRead s = 1 ∧
      record (Meets trapRules) trapRead prog s ≠ [1, 2] := by
    intro prog
    by_cases h : record (Meets trapRules) trapRead prog (at4 (middle 0)) = [1, 2]
    · exact ⟨_, (middle_legal 6).1, (middle_legal 6).2, fun h' => trap_start prog h h'⟩
    · exact ⟨_, (middle_legal 0).1, (middle_legal 0).2, h⟩
  refine ⟨trapRules, trapRead, 7, ?_, rfl, fun p q h => h.symm, trap_plays, Or.inl rfl, none, ?_⟩
  · intro c hc
    simp only [trapRules, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h | h <;> rw [h] <;> decide
  · intro b
    obtain ⟨prog, _, _, _, bl⟩ := b 1 [2] ⟨Or.inl rfl, trivial⟩
    obtain ⟨s, ls, rs, h⟩ := none prog
    exact h (bl s ls rs).1

/-! ### Sometimes the player has to try all pictures -/

section Search

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool} {pos : (V → Bool) → P}

/-- The values of the gates tell which two pictures the circuit sees. -/
def Tells (C : Gates (Input V S) g) (σ : S → Bool) : Prop :=
  ∀ x y x' y', C.value (seen x y σ) = C.value (seen x' y' σ) → x = x' ∧ y = y'

/-- The three pieces of every gate are at the same positions in both states. -/
def SameGates (f h : Piece V g → Bool) : Prop :=
  ∀ k, f (.value k) = h (.value k) ∧ f (.left k) = h (.left k) ∧ f (.right k) = h (.right k)

/-- No gate has its value and both read values on. -/
def Never (f : Piece V g → Bool) : Prop :=
  ∀ k, f (.value k) = true → f (.left k) = true → f (.right k) = true → False

/-- The states in which the player can be before the first picture has been found. The piece
`free` is on, the pointer is at the first side, and picture `z` is uncovered. -/
structure Waiting (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (G : Piece V g → Bool) (z : V → Bool) (s : Piece V g → Bool) : Prop where
  legal : Fits C out σ s
  free : s .free = true
  side : s (.pointer false) = false
  picture : shown s = z
  gates : SameGates s G

/-- While `free` stays on, every push changes the gates in the same way for all pictures, and it
changes nothing that can be read. -/
theorem waiting_push {G : Piece V g → Bool} {m : Piece V g × Bool} (hm : m ≠ (.free, false))
    {z : V → Bool} {s : Piece V g → Bool} (w : Waiting C out σ G z s) :
    Waiting C out σ (push Never m G) z (push (Fits C out σ) m s) := by
  have l := push_legal m w.legal
  have hf : push (Fits C out σ) m s .free = true := by
    by_cases h : m.1 = .free
    · have h2 : m.2 = true := by
        cases e : m.2 with
        | true => rfl
        | false => exact absurd (Prod.ext h e) hm
      have e : m = (.free, true) := Prod.ext h h2
      rw [e, push_idle w.free]
      exact w.free
    · rw [push_other h]; exact w.free
  have hp : push (Fits C out σ) m s (.pointer false) = s (.pointer false) := by
    by_cases h : m.1 = .pointer false
    · rw [l.locked hf, push_other (by rw [h]; simp), w.legal.locked w.free]
    · exact push_other h
  have hs : shown (push (Fits C out σ) m s) = shown s := by
    rcases push_move (Fits C out σ) m s with e | e
    · rw [e]
    · exact shown_stays w.legal l e hp
  refine ⟨l, hf, hp.trans w.side, hs.trans w.picture, ?_⟩
  -- A push of a gate piece is blocked for all pictures or for none.
  by_cases gate : ∃ k, m.1 = .value k ∨ m.1 = .left k ∨ m.1 = .right k
  · have same : SameGates (put s m.1 m.2) (put G m.1 m.2) := by
      intro k
      have one : ∀ i, s i = G i → put s m.1 m.2 i = put G m.1 m.2 i := by
        intro i e
        by_cases h : i = m.1
        · rw [h, put_same, put_same]
        · rw [put_other _ _ h, put_other _ _ h, e]
      exact ⟨one _ (w.gates k).1, one _ (w.gates k).2.1, one _ (w.gates k).2.2⟩
    have other : ∀ i, (∀ k, i ≠ .value k ∧ i ≠ .left k ∧ i ≠ .right k) → put s m.1 m.2 i = s i := by
      intro i hi
      refine put_other _ _ fun e => ?_
      obtain ⟨k, h | h | h⟩ := gate
      · exact (hi k).1 (e.trans h)
      · exact (hi k).2.1 (e.trans h)
      · exact (hi k).2.2 (e.trans h)
    have iff : Fits C out σ (put s m.1 m.2) ↔ Never (put G m.1 m.2) := by
      constructor
      · intro f k h1 h2 h3
        exact f.never k ((same k).1.trans h1) ((same k).2.1.trans h2) ((same k).2.2.trans h3)
      · intro n
        refine fits_free ?_ ?_ ?_ ?_ ?_
        · rw [other _ (by simp)]; exact w.free
        · intro v
          rw [other (.pointer false) (by simp), other _ (by simp), other _ (by simp)]
          exact w.legal.uncovered v
        · rw [other (.pointer false) (by simp), other (.pointer true) (by simp)]
          exact w.legal.locked w.free
        · intro h v
          rw [other .alike (by simp)] at h
          rw [other _ (by simp), other _ (by simp)]
          exact w.legal.equal h v
        · intro k h1 h2 h3
          exact n k ((same k).1.symm.trans h1) ((same k).2.1.symm.trans h2)
            ((same k).2.2.symm.trans h3)
    unfold push
    by_cases h : Never (put G m.1 m.2)
    · rw [if_pos h, if_pos (iff.2 h)]; exact same
    · rw [if_neg h, if_neg fun f => h (iff.1 f)]; exact w.gates
  · have no : ∀ k, m.1 ≠ .value k ∧ m.1 ≠ .left k ∧ m.1 ≠ .right k := fun k =>
      ⟨fun e => gate ⟨k, Or.inl e⟩, fun e => gate ⟨k, Or.inr (Or.inl e)⟩,
        fun e => gate ⟨k, Or.inr (Or.inr e)⟩⟩
    intro k
    rw [push_other (no k).1, push_other (no k).2.1, push_other (no k).2.2, push_other (no k).1,
      push_other (no k).2.1, push_other (no k).2.2]
    exact w.gates k

/-- If the gates tell the pictures, then the push that switches `free` off is blocked for all
pictures except perhaps one. -/
theorem waiting_lock (tells : Tells C σ) {G : Piece V g → Bool} {z z' : V → Bool}
    {s s' : Piece V g → Bool} (w : Waiting C out σ G z s) (w' : Waiting C out σ G z' s')
    (f : Fits C out σ (put s .free false)) (f' : Fits C out σ (put s' .free false)) : z = z' := by
  have read : ∀ {u : Piece V g → Bool}, Fits C out σ (put u .free false) →
      (fun k => u (.value k)) = C.value (view σ u) := fun {u} h => by
    have e := h.values (put_same _ _ _)
    have o : ∀ i : Piece V g, i ≠ .free → put u .free false i = u i := fun i hi => put_other _ _ hi
    have v1 : (fun k => put u .free false (.value k)) = fun k => u (.value k) :=
      funext fun k => o _ (by simp)
    have v2 : view σ (put u .free false) = view σ u := by
      unfold view
      rw [show (fun v => put u .free false (.bit false false v)) = fun v => u (.bit false false v)
          from funext fun v => o _ (by simp),
        show (fun v => put u .free false (.bit true false v)) = fun v => u (.bit true false v)
          from funext fun v => o _ (by simp)]
    rw [v1, v2] at e
    exact e
  have same : (fun k => s (.value k)) = fun k => s' (.value k) :=
    funext fun k => (w.gates k).1.trans (w'.gates k).1.symm
  have e := (tells _ _ _ _ ((read f).symm.trans (same.trans (read f')))).1
  rw [← w.picture, ← w'.picture]
  funext v
  show s (.bit (s (.pointer false)) false v) = s' (.bit (s' (.pointer false)) false v)
  rw [w.side, w'.side]
  exact congrFun e v

open Classical in
/-- As long as `free` has not been switched off for a picture, its reading has not changed. So the
program needs one push for every picture. -/
theorem waiting_count (tells : Tells C σ) {p : P} : ∀ (prog : Program (Piece V g))
    (zs : List (V → Bool)) (G : Piece V g → Bool) (state : (V → Bool) → Piece V g → Bool),
    zs.Nodup → (∀ z, z ∈ zs → Waiting C out σ G z (state z) ∧ pos z = p ∧
      record (Fits C out σ) (fun s => pos (shown s)) prog (state z) ≠ [p]) →
    zs.length ≤ prog.length
  | [], zs, _, state, _, h => by
    cases zs with
    | nil => exact Nat.le_refl _
    | cons z zs =>
      obtain ⟨w, hp, r⟩ := h z (List.mem_cons_self _ _)
      refine absurd ?_ r
      show [pos (shown (state z))] = [p]
      rw [w.picture, hp]
  | m :: prog, zs, G, state, nodup, h => by
    by_cases hm : m = (.free, false)
    · subst hm
      -- A picture for which the push is blocked stays as it is.
      have idle : ∀ z, ¬ Fits C out σ (put (state z) .free false) →
          record (Fits C out σ) (fun s => pos (shown s)) ((.free, false) :: prog) (state z) =
          record (Fits C out σ) (fun s => pos (shown s)) prog (state z) := by
        intro z f
        have e : push (Fits C out σ) (.free, false) (state z) = state z := push_blocked f
        rw [record_same (by rw [e]), e]
      by_cases found : ∃ z, z ∈ zs ∧ Fits C out σ (put (state z) .free false)
      · -- At most one picture is found with this push.
        obtain ⟨z, hz, f⟩ := found
        have rest : (zs.erase z).length ≤ prog.length := by
          refine waiting_count (p := p) tells prog (zs.erase z) G state (nodup.erase z) fun y hy => ?_
          obtain ⟨ne, hy⟩ := nodup.mem_erase_iff.1 hy
          obtain ⟨w, hp, r⟩ := h y hy
          refine ⟨w, hp, ?_⟩
          rw [idle y fun f' => ne (waiting_lock tells w (h z hz).1 f' f)] at r
          exact r
        rw [List.length_erase_of_mem hz] at rest
        rw [List.length_cons]
        omega
      · refine Nat.le_succ_of_le (waiting_count (p := p) tells prog zs G state nodup fun y hy => ?_)
        obtain ⟨w, hp, r⟩ := h y hy
        refine ⟨w, hp, ?_⟩
        rw [idle y fun f => found ⟨y, hy, f⟩] at r
        exact r
    · refine Nat.le_succ_of_le (waiting_count (p := p) tells prog zs (push Never m G)
        (fun z => push (Fits C out σ) m (state z)) nodup fun y hy => ?_)
      obtain ⟨w, hp, r⟩ := h y hy
      have w' := waiting_push hm w
      refine ⟨w', hp, ?_⟩
      rw [record_same (read := fun s => pos (shown s))
        (congrArg pos (w'.picture.trans w.picture.symm))] at r
      exact r

/-- **The player may have to try all pictures.** Suppose that the values of the gates tell which two
pictures the circuit sees. Take any list of different pictures of the position `p`. A program that
changes the reading from every legal state that reads `p` has at least one push for each of these
pictures. -/
theorem search_needed (tells : Tells C σ) {p : P} (zs : List (V → Bool)) (different : zs.Nodup)
    (show_p : ∀ z, z ∈ zs → pos z = p) (prog : Program (Piece V g))
    (works : ∀ s, Fits C out σ s → pos (shown s) = p →
      record (Fits C out σ) (fun s => pos (shown s)) prog s ≠ [p]) :
    zs.length ≤ prog.length :=
  waiting_count tells prog zs (fun _ => false) (resting false) different fun z hz =>
    ⟨⟨resting_fits false z, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, show_p z hz,
      works _ (resting_fits false z) (show_p z hz)⟩

end Search

/-- One gate for every wire in the list. It turns the wire around. -/
def nots {J : Type} : (l : List J) → Gates J l.length
  | [] => .none
  | j :: l => (nots l).add (.inl j) (.inl j)

theorem nots_value {J : Type} : ∀ (l : List J) {j : J}, j ∈ l →
    ∃ k, ∀ x, (nots l).value x k = !(x j)
  | [], _, h => absurd h (List.not_mem_nil _)
  | i :: l, j, h => by
    rcases List.mem_cons.1 h with e | h
    · refine ⟨Fin.last _, fun x => ?_⟩
      show ((nots l).add (.inl i) (.inl i)).value x (Fin.last l.length) = _
      rw [value_new, e]
      show (!(x i && x i)) = !(x i)
      rw [Bool.and_self]
    · obtain ⟨k, hk⟩ := nots_value l h
      refine ⟨k.castSucc, fun x => ?_⟩
      exact (congrFun (value_up (nots l) (.inl i) (.inl i) x) k).trans (hk x)

/-- **No short program in general.** The puzzle has two positions and one move between them. Its
pictures have `n + 1` bits and only the first bit is read. The circuit has `2 n + 3` gates and the
machine has `10 n + 17` pieces. Every program that changes the reading from every legal state that
reads `false` has at least `2 ^ n` pushes. So the search through all pictures in `blind_play`
cannot be avoided for this machine. -/
theorem no_short_program (n : Nat) :
    ∃ (g : Nat) (C : Gates (Input (Fin (n + 1)) Empty) g) (out : Input (Fin (n + 1)) Empty ⊕ Fin g)
      (pos : (Fin (n + 1) → Bool) → Bool) (Z : Puzzle Bool),
      g = 2 * n + 3 ∧ size (Piece (Fin (n + 1)) g) = 10 * n + 17 ∧ Z.Undoable ∧
      (∀ p, ∃ x, pos x = p) ∧ Right C out (fun e => e.elim) pos Z ∧
      ∀ prog : Program (Piece (Fin (n + 1)) g),
        (∀ s, Fits C out (fun e => e.elim) s → pos (shown s) = false →
          record (Fits C out fun e => e.elim) (fun s => pos (shown s)) prog s ≠ [false]) →
        2 ^ n ≤ prog.length := by
  let wires : List (Input (Fin (n + 1)) Empty) :=
    (fins (n + 1)).map (fun v => .inl (false, v)) ++ (fins (n + 1)).map fun v => .inl (true, v)
  have inside : ∀ c v, (.inl (c, v) : Input (Fin (n + 1)) Empty) ∈ wires := by
    intro c v
    cases c with
    | false => exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨v, fins_complete _ v, rfl⟩))
    | true => exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v, fins_complete _ v, rfl⟩))
  obtain ⟨k, hk⟩ := nots_value wires (inside false 0)
  -- The last gate always says yes.
  have yes : ∀ z, ((nots wires).add (.inl (.inl (false, 0))) (.inr k)).value z (Fin.last _) =
      true := by
    intro z
    rw [value_new]
    show (!(z (.inl (false, 0)) && (nots wires).value z k)) = true
    rw [hk]
    cases z (.inl (false, 0)) <;> rfl
  have count : wires.length + 1 = 2 * n + 3 := by
    show ((fins (n + 1)).map _ ++ (fins (n + 1)).map _).length + 1 = _
    rw [List.length_append, List.length_map, List.length_map, fins_length]
    omega
  refine ⟨wires.length + 1, (nots wires).add (.inl (.inl (false, 0))) (.inr k), .inr (Fin.last _),
    fun x => x 0, ⟨fun p q => p ≠ q, fun _ h => h rfl⟩, count, ?_, fun _ _ h => Ne.symm h,
    fun p => ⟨fun _ => p, rfl⟩, ?_, ?_⟩
  · have bits : size (Fin (n + 1)) = n + 1 := fins_length _
    rw [size_piece, count, bits]
    omega
  · intro x y _
    constructor
    · intro _
      exact Classical.em _
    · intro _
      exact yes _
  · intro prog works
    have tells : Tells ((nots wires).add (.inl (.inl (false, 0))) (.inr k))
        (fun e : Empty => e.elim) := by
      intro x y x' y' e
      have bit : ∀ c v, seen x y (fun e : Empty => e.elim) (.inl (c, v)) =
          seen x' y' (fun e : Empty => e.elim) (.inl (c, v)) := by
        intro c v
        obtain ⟨i, hi⟩ := nots_value wires (inside c v)
        have h := congrFun e i.castSucc
        have h1 := congrFun (value_up (nots wires) (.inl (.inl (false, 0))) (.inr k)
          (seen x y fun e : Empty => e.elim)) i
        have h2 := congrFun (value_up (nots wires) (.inl (.inl (false, 0))) (.inr k)
          (seen x' y' fun e : Empty => e.elim)) i
        have h3 := (h1.symm.trans h).trans h2
        rw [hi, hi] at h3
        revert h3
        cases seen x y (fun e : Empty => e.elim) (.inl (c, v)) <;>
          cases seen x' y' (fun e : Empty => e.elim) (.inl (c, v)) <;> simp
      exact ⟨funext fun v => bit false v, funext fun v => bit true v⟩
    have h := search_needed tells (pictures ((fins n).map Fin.succ))
      (pictures_nodup _ (List.pairwise_map.2
        (List.Pairwise.imp (fun ne e => ne (Fin.succ_inj.1 e)) (fins_nodup n))))
      (p := false) (fun z hz => pictures_off _ hz fun m => by
        obtain ⟨i, _, e⟩ := List.mem_map.1 m
        exact Fin.succ_ne_zero i e) prog works
    rw [pictures_length, List.length_map, fins_length] at h
    exact h

end BlindPlay

#print axioms BlindPlay.run_play
#print axioms BlindPlay.blind_play
#print axioms BlindPlay.blind_play_short
#print axioms BlindPlay.blind_solution
#print axioms BlindPlay.blind_strategy
#print axioms BlindPlay.blind_box
#print axioms BlindPlay.blind_box_short
#print axioms BlindPlay.blind_iff_undoable
#print axioms BlindPlay.solve_blind
#print axioms BlindPlay.solve_puzzle
#print axioms BlindPlay.one_list
#print axioms BlindPlay.turns_keep_apart
#print axioms BlindPlay.not_every_machine
#print axioms BlindPlay.no_short_program
