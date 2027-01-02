-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Parts that work once.

Prepend `Motion.lean`.

A tab breaks. A weight drops into a hole. A seal is torn, two parts are glued, a pin falls out of
the box. Each of these is a part with two places that goes from the first to the second and never
back. This file says which puzzles can be built when such parts are the only thing that can't be
taken back.

The model. `Kit M r` says that the mechanism `M` has `n` parts that wear out, and part `i` has
`r i` uses. A step never gives a use back. A step that uses nothing can be taken back, as the slide
of a solid part can. A single-use part has `r i = 1`. A move `p` to `q` of a puzzle is one-way when
`q` to `p` is not a move. `Within Z n` says that no solution route of `Z` has more than `n` one-way
moves. A route may start anywhere.

What is proved:

* `single_use_iff`. A puzzle can be played with `n` single-use parts exactly when no route has more
  than `n` one-way moves. Played means `Mech.Is`: from every state the same solutions with the same
  numbers of moves.
* `uses_iff`. Parts with several uses can be mixed in any way. Only the sum of the uses counts.
* `none_iff`. No part is needed exactly when every move can be reversed.
* `loops_iff`. A finite puzzle can be played with some number of single-use parts exactly when no
  one-way move lies on a loop. Then one part less than there are positions is enough.
* `stairs_iff`. The staircase with `n + 1` places needs exactly `n`. So no number is enough for all.
* `from_start`. If every position can be reached from a start, only routes from the start count.
* `Kit.price` and `stock_price`. A play with `m` one-way moves uses up at least `m` uses in every
  machine, and exactly `m` in the machine of this file. This is what a reset has to give back.
* `Kit.no_return`. After a play with a one-way move no play leads back to the look of the start.
* `Kit.show_wear`. If every position can also be shown while a certain part is worn out, then this
  part was not needed. So wear that has no effect on the other parts is worth nothing.

How it works. If a play uses nothing, it can be played backwards. So a one-way move always uses
something. For the other direction the state is the position with the number of uses so far. Only
those states are kept from which the remaining uses are enough.

The same with solid blocks is in `SingleUseBox.lean`. Puzzles with a one-way move on a loop need a
part that can be used without end. One latch is enough for all of them (`OneLatch.lean`).

What was known. Demaine, Hendrickson and Lynch, Toward a general theory of motion planning
complexity (2018, https://arxiv.org/abs/1812.03592), study a walker in a maze of small devices. They
call a device a DAG gadget when its states never repeat. They show that every such device has a
passage that works once (Lemma 17) and that mazes of them are in NP (Lemma 18), while mazes of
reversible devices can be PSPACE-complete. They do not count how many are needed. No earlier source
for the count was found in a short search.

Not covered. Nothing is said about forces, or about whether a tab breaks when it should. A step may
change several things at once. A part that wears out by chance, or by being shaken, is not treated.
-/

namespace SingleUse
open Motion

variable {P : Type}

/-! ### One-way moves on a route -/

/-- A solution with `k` moves. Exactly `m` of them are one-way. -/
inductive Trail (Z : Puzzle P) (p : P) : Nat → Nat → P → Prop
  | stay : Trail Z p 0 0 p
  | both {k m q r} : Trail Z p k m q → Z.move q r → Z.move r q → Trail Z p (k + 1) m r
  | once {k m q r} : Trail Z p k m q → Z.move q r → ¬ Z.move r q → Trail Z p (k + 1) (m + 1) r

/-- No solution route of `Z` has more than `n` one-way moves. -/
def Within (Z : Puzzle P) (n : Nat) : Prop := ∀ p k m q, Trail Z p k m q → m ≤ n

section trail

variable {Z : Puzzle P} {p q r : P} {k l m n : Nat}

theorem Trail.trans (a : Trail Z p k m q) (b : Trail Z q l n r) :
    Trail Z p (k + l) (m + n) r := by
  induction b with
  | stay => exact a
  | both _ h h' ih => exact .both ih h h'
  | once _ h h' ih => exact .once ih h h'

theorem Trail.route (a : Trail Z p k m q) : Z.Route p k q := by
  induction a with
  | stay => exact .stay
  | both _ h _ ih => exact .move ih h
  | once _ h _ ih => exact .move ih h

theorem trail_of_route (a : Z.Route p k q) : ∃ m, Trail Z p k m q := by
  induction a with
  | stay => exact ⟨0, .stay⟩
  | @move k q r _ h ih =>
    obtain ⟨m, t⟩ := ih
    by_cases h' : Z.move r q
    · exact ⟨m, .both t h h'⟩
    · exact ⟨m + 1, .once t h h'⟩

/-- A route that ends where it starts can be repeated. -/
theorem Trail.repeat (a : Trail Z p k m p) : ∀ i, ∃ l, Trail Z p l (i * m) p
  | 0 => ⟨0, by rw [Nat.zero_mul]; exact .stay⟩
  | i + 1 => by
    obtain ⟨l, b⟩ := a.repeat i
    exact ⟨_, by rw [Nat.succ_mul]; exact b.trans a⟩

end trail

/-! ### Parts with a limited number of uses -/

/-- The sum of `n` numbers. -/
def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, r => r 0 + total fun i => r i.succ

theorem total_le : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i ≤ g i) → total f ≤ total g
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, _, h => Nat.add_le_add (h 0) (total_le fun i => h i.succ)

theorem total_lt : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i ≤ g i) → (∃ i, f i ≠ g i) →
    total f < total g
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, f, g, h, ⟨i, ne⟩ => by
    show f 0 + _ < g 0 + _
    have rest := total_le fun i : Fin n => h i.succ
    have h0 := h 0
    rcases Nat.lt_or_ge (f 0) (g 0) with lt | ge
    · omega
    · have := total_lt (fun i : Fin n => h i.succ) (by
        refine Fin.cases (fun ne => absurd (by omega) ne) (fun j ne => ⟨j, ne⟩) i ne)
      omega

theorem total_one : ∀ n : Nat, total (fun _ : Fin n => 1) = n
  | 0 => rfl
  | n + 1 => by show 1 + total _ = _; rw [total_one n]; omega

/-- The mechanism has `n` parts that wear out. Part `i` can be used `r i` times, and `worn s i`
says how often it has been used in the state `s`. Nothing gives a use back. A step that uses
nothing can be taken back, as a slide of a solid part can. One step may use several parts. -/
structure Kit (M : Mech P) {n : Nat} (r : Fin n → Nat) where
  worn : M.State → Fin n → Nat
  limit : ∀ s i, worn s i ≤ r i
  keeps : ∀ {s t}, M.step s t → ∀ i, worn s i ≤ worn t i
  back : ∀ {s t}, M.step s t → (∀ i, worn s i = worn t i) → M.step t s

/-- All uses so far. -/
def Kit.spent {M : Mech P} {n : Nat} {r : Fin n → Nat} (K : Kit M r) (s : M.State) : Nat :=
  total (K.worn s)

/-- A play of `M` with `k` changes of the look. Exactly `m` of these changes are one-way moves of
the puzzle `Z`. -/
inductive Shown (Z : Puzzle P) (M : Mech P) (a : M.State) : Nat → Nat → M.State → Prop
  | stay : Shown Z M a 0 0 a
  | still {k m b c} : Shown Z M a k m b → M.step b c → M.look c = M.look b → Shown Z M a k m c
  | both {k m b c} : Shown Z M a k m b → M.step b c → M.look c ≠ M.look b →
      Z.move (M.look c) (M.look b) → Shown Z M a (k + 1) m c
  | once {k m b c} : Shown Z M a k m b → M.step b c → M.look c ≠ M.look b →
      ¬ Z.move (M.look c) (M.look b) → Shown Z M a (k + 1) (m + 1) c

section kit

variable {M : Mech P} {Z : Puzzle P} {n : Nat} {r : Fin n → Nat} {a b c : M.State} {k l m : Nat}

theorem Shown.play (p : Shown Z M a k m b) : M.Play a k b := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih h e
  | both _ h e _ ih => exact .turn ih h e
  | once _ h e _ ih => exact .turn ih h e

theorem Shown.trans {m' : Nat} (p : Shown Z M a k m b) (q : Shown Z M b l m' c) :
    Shown Z M a (k + l) (m + m') c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | both _ h e w ih => exact .both ih h e w
  | once _ h e w ih => exact .once ih h e w

theorem shown_of_play (Z : Puzzle P) (p : M.Play a k b) : ∃ m, Shown Z M a k m b := by
  induction p with
  | stay => exact ⟨0, .stay⟩
  | still _ h e ih =>
    obtain ⟨m, q⟩ := ih
    exact ⟨m, .still q h e⟩
  | @turn k b c _ h e ih =>
    obtain ⟨m, q⟩ := ih
    by_cases w : Z.move (M.look c) (M.look b)
    · exact ⟨m, .both q h e w⟩
    · exact ⟨m + 1, .once q h e w⟩

/-- A single visible step of a mechanism that is the puzzle is a move of the puzzle. -/
theorem step_move (is : M.Is Z) (h : M.step a b) (e : M.look b ≠ M.look a) :
    Z.move (M.look a) (M.look b) := by
  have r := (is.same a 1 _).1 ⟨b, .turn .stay h e, rfl⟩
  cases r with
  | move r m =>
    cases r
    exact m

/-- The changes of the look are a solution of the puzzle with the same one-way moves. -/
theorem Shown.trail (is : M.Is Z) (p : Shown Z M a k m b) : Trail Z (M.look a) k m (M.look b) := by
  induction p with
  | stay => exact .stay
  | still _ _ e ih => rw [e]; exact ih
  | both _ h e w ih => exact .both ih (step_move is h e) w
  | once _ h e w ih => exact .once ih (step_move is h e) w

theorem Kit.step_le (K : Kit M r) (h : M.step a b) : K.spent a ≤ K.spent b :=
  total_le fun i => K.keeps h i

theorem Kit.step_back (K : Kit M r) (h : M.step a b) (e : K.spent b ≤ K.spent a) :
    M.step b a := by
  refine K.back h fun i => Classical.byContradiction fun ne => ?_
  exact absurd (total_lt (K.keeps h) ⟨i, ne⟩) (Nat.not_lt.2 e)

theorem Kit.play_le (K : Kit M r) (p : M.Play a k b) : K.spent a ≤ K.spent b := by
  induction p with
  | stay => exact Nat.le_refl _
  | still _ h _ ih => exact Nat.le_trans ih (K.step_le h)
  | turn _ h _ ih => exact Nat.le_trans ih (K.step_le h)

/-- A play that uses no part can be taken back. -/
theorem Kit.play_back (K : Kit M r) (p : M.Play a k b) (e : K.spent b ≤ K.spent a) :
    M.Play b k a := by
  induction p with
  | stay => exact .stay
  | @still k b c p h e' ih =>
    have q := (Mech.Play.still (M := M) .stay
      (K.step_back h (Nat.le_trans e (K.play_le p))) e'.symm).trans
        (ih (Nat.le_trans (K.step_le h) e))
    rwa [Nat.zero_add] at q
  | @turn k b c p h e' ih =>
    have q := (Mech.Play.turn (M := M) .stay
      (K.step_back h (Nat.le_trans e (K.play_le p))) fun x => e' x.symm).trans
        (ih (Nat.le_trans (K.step_le h) e))
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **Every one-way move uses up a part.** This is also the price of a reset. At least `m` uses have
to be given back by hand after a play that shows `m` one-way moves. -/
theorem Kit.price (K : Kit M r) (is : M.Is Z) (p : Shown Z M a k m b) :
    K.spent a + m ≤ K.spent b := by
  induction p with
  | stay => exact Nat.le_refl _
  | still _ h _ ih => exact Nat.le_trans ih (K.step_le h)
  | both _ h _ _ ih => exact Nat.le_trans ih (K.step_le h)
  | once _ h e w ih =>
    rename_i b c _
    have lt : K.spent b < K.spent c := Nat.lt_of_not_le fun le =>
      w (step_move is (K.step_back h le) fun x => e x.symm)
    omega

/-- Every solution of the puzzle can be followed on the mechanism, also with its one-way moves. -/
theorem follow (is : M.Is Z) {q : P} (t : Trail Z (M.look a) k m q) :
    ∃ b, Shown Z M a k m b ∧ M.look b = q := by
  have one : ∀ {b : M.State} {r : P}, Z.move (M.look b) r → ∃ c, M.look c = r ∧
      ((Z.move r (M.look b) → Shown Z M b 1 0 c) ∧
        (¬ Z.move r (M.look b) → Shown Z M b 1 1 c)) := by
    intro b r h
    obtain ⟨c, p, e⟩ := (is.same b 1 r).2 (.move .stay h)
    refine ⟨c, e, ?_⟩
    obtain ⟨m, q⟩ := shown_of_play Z p
    have t := q.trail is
    rw [e] at t
    cases t with
    | both t _ w =>
      cases t
      exact ⟨fun _ => q, fun w' => absurd w w'⟩
    | once t _ w =>
      cases t
      exact ⟨fun w' => absurd w' w, fun _ => q⟩
  induction t with
  | stay => exact ⟨a, .stay, rfl⟩
  | both _ h w ih =>
    obtain ⟨b, p, e⟩ := ih
    rw [← e] at h w
    obtain ⟨c, e', q, _⟩ := one h
    exact ⟨c, p.trans (q w), e'⟩
  | once _ h w ih =>
    obtain ⟨b, p, e⟩ := ih
    rw [← e] at h w
    obtain ⟨c, e', _, q⟩ := one h
    exact ⟨c, p.trans (q w), e'⟩

/-- No route has more one-way moves than the parts have uses. -/
theorem Kit.within (K : Kit M r) (is : M.Is Z) : Within Z (total r) := by
  intro p k m q t
  obtain ⟨a, e⟩ := is.shows p
  rw [← e] at t
  obtain ⟨b, s, _⟩ := follow is t
  have := K.price is s
  have : K.spent b ≤ total r := total_le (K.limit b)
  omega

end kit

/-! ### The machine that needs no more -/

/-- From `p` at most `n` more one-way moves can follow. -/
def Room (Z : Puzzle P) (p : P) (n : Nat) : Prop := ∀ k m q, Trail Z p k m q → m ≤ n

theorem Room.both {Z : Puzzle P} {p q : P} {n : Nat} (h : Room Z p n) (a : Z.move p q)
    (b : Z.move q p) : Room Z q n := fun _ _ _ t => by
  have := h _ _ _ ((Trail.both .stay a b).trans t)
  omega

theorem Room.once {Z : Puzzle P} {p q : P} {n l : Nat} (h : Room Z p (n - l)) (a : Z.move p q)
    (b : ¬ Z.move q p) : l < n ∧ Room Z q (n - (l + 1)) := by
  have one := h _ _ _ (.once .stay a b)
  refine ⟨by omega, fun _ _ _ t => ?_⟩
  have := h _ _ _ ((Trail.once .stay a b).trans t)
  omega

/-- The parts are used up one after the other. After `l` uses the first parts are worn out. -/
def fill : {n : Nat} → (Fin n → Nat) → Nat → Fin n → Nat
  | 0, _, _ => fun i => i.elim0
  | _ + 1, r, l => Fin.cases (min l (r 0)) (fill (fun i => r i.succ) (l - r 0))

theorem fill_le : ∀ {n : Nat} (r : Fin n → Nat) (l : Nat) (i : Fin n), fill r l i ≤ r i
  | 0, _, _, i => i.elim0
  | _ + 1, r, l, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.min_le_right _ _
    · exact fill_le (fun i => r i.succ) (l - r 0) j

theorem fill_mono : ∀ {n : Nat} (r : Fin n → Nat) {l l' : Nat}, l ≤ l' → ∀ i : Fin n,
    fill r l i ≤ fill r l' i
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, r, l, l', h, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · show min l (r 0) ≤ min l' (r 0)
      omega
    · exact fill_mono (fun i => r i.succ) (by omega : l - r 0 ≤ l' - r 0) j

theorem fill_total : ∀ {n : Nat} (r : Fin n → Nat) {l : Nat}, l ≤ total r → total (fill r l) = l
  | 0, _, l, h => by
    have h : l ≤ 0 := h
    show 0 = l
    omega
  | n + 1, r, l, h => by
    have h : l ≤ r 0 + total fun i => r i.succ := h
    show min l (r 0) + total (fill (fun i : Fin n => r i.succ) (l - r 0)) = l
    rw [fill_total _ (by omega)]
    omega

/-- The machine for `n` uses. A state is a position with the number `l` of uses so far. There are
only states from which the rest of the uses is enough. Moves that can be reversed use nothing.
A one-way move takes one use. -/
def stock (Z : Puzzle P) (n : Nat) : Mech P where
  State := { x : P × Nat // x.2 ≤ n ∧ Room Z x.1 (n - x.2) }
  step x y := Z.move x.1.1 y.1.1 ∧
    ((Z.move y.1.1 x.1.1 ∧ y.1.2 = x.1.2) ∨ (¬ Z.move y.1.1 x.1.1 ∧ y.1.2 = x.1.2 + 1))
  look x := x.1.1

theorem stock_is {Z : Puzzle P} {n : Nat} (w : Within Z n) : (stock Z n).Is Z := by
  rw [Mech.is_iff]
  refine ⟨fun s p => p = (stock Z n).look s, Match.of_steps (fun r => r) ?_ ?_,
    fun s => ⟨_, rfl⟩, fun p => ⟨⟨(p, 0), Nat.zero_le _, fun k m q t => w p k m q t⟩, rfl⟩⟩
  · intro s p s' e h
    refine ⟨1, _, .turn .stay (b := p) (c := s'.1.1) ?_ ?_, rfl, ?_, fun _ => rfl⟩
    · rw [e]; exact h.1
    · rw [e]; intro x
      have x : s'.1.1 = s.1.1 := x
      exact Z.changes _ (x ▸ h.1)
    · intro x
      have x : s'.1.1 = s.1.1 := x
      exact absurd (x ▸ h.1) (Z.changes _)
  · intro s p q e h
    have h : Z.move s.1.1 q := by
      have h : Z.move p q := h
      rw [e] at h
      exact h
    have ne : q ≠ s.1.1 := fun x => Z.changes _ (x ▸ h)
    have ok := s.2
    by_cases b : Z.move q s.1.1
    · refine ⟨1, ⟨(q, s.1.2), ok.1, ok.2.both h b⟩, .turn .stay ⟨h, .inl ⟨b, rfl⟩⟩ ne, rfl, ?_,
        fun _ => rfl⟩
      intro x
      rw [e] at x
      exact absurd x ne
    · have more := ok.2.once h b
      refine ⟨1, ⟨(q, s.1.2 + 1), more⟩, .turn .stay ⟨h, .inr ⟨b, rfl⟩⟩ ne, rfl, ?_,
        fun _ => rfl⟩
      intro x
      rw [e] at x
      exact absurd x ne

/-- The uses can be shared out over any parts that have enough of them together. -/
def stockKit (Z : Puzzle P) {n : Nat} (r : Fin n → Nat) : Kit (stock Z (total r)) r where
  worn s := fill r s.1.2
  limit s i := fill_le r _ i
  keeps := by
    intro s t h i
    refine fill_mono r ?_ i
    rcases h.2 with h | h <;> omega
  back := by
    intro s t h e
    rcases h.2 with ⟨b, e'⟩ | ⟨_, e'⟩
    · exact ⟨b, .inl ⟨h.1, e'.symm⟩⟩
    · have e : fill r s.1.2 = fill r t.1.2 := funext e
      have := congrArg total e
      rw [fill_total r s.2.1, fill_total r t.2.1] at this
      omega

theorem stock_spent (Z : Puzzle P) {n : Nat} (r : Fin n → Nat)
    (s : (stock Z (total r)).State) : (stockKit Z r).spent s = s.1.2 :=
  fill_total r s.2.1

/-- In this machine a play uses exactly as many parts as it shows one-way moves. -/
theorem stock_price {Z : Puzzle P} {n : Nat} (r : Fin n → Nat)
    {a b : (stock Z (total r)).State} {k m : Nat} (p : Shown Z (stock Z (total r)) a k m b) :
    (stockKit Z r).spent b = (stockKit Z r).spent a + m := by
  rw [stock_spent, stock_spent]
  induction p with
  | stay => rfl
  | still _ h e _ =>
    exact absurd (show Z.move _ _ from h.1) (by
      have e : _ = _ := e
      simp only [stock] at e
      rw [e]
      exact Z.changes _)
  | both _ h _ w ih =>
    rcases h.2 with h | h
    · omega
    · exact absurd w h.1
  | once _ h _ w ih =>
    rcases h.2 with h | h
    · exact absurd h.1 w
    · omega

/-- **Only the sum of the uses counts.** A puzzle can be played with parts that have `r i` uses each
exactly when no route has more one-way moves than there are uses in all. -/
theorem uses_iff (Z : Puzzle P) {n : Nat} (r : Fin n → Nat) :
    (∃ M : Mech P, Nonempty (Kit M r) ∧ M.Is Z) ↔ Within Z (total r) :=
  ⟨fun ⟨_, ⟨K⟩, is⟩ => K.within is, fun w => ⟨_, ⟨stockKit Z r⟩, stock_is w⟩⟩

/-- **The number of single-use parts.** A puzzle can be played with `n` of them exactly when no
route has more than `n` one-way moves. -/
theorem single_use_iff (Z : Puzzle P) (n : Nat) :
    (∃ M : Mech P, Nonempty (Kit M fun _ : Fin n => 1) ∧ M.Is Z) ↔ Within Z n := by
  rw [uses_iff, total_one]

/-! ### Which puzzles need how many -/

/-- **No single-use part at all.** These are the puzzles in which every move can be reversed. -/
theorem none_iff (Z : Puzzle P) : Within Z 0 ↔ ∀ p q, Z.move p q → Z.move q p := by
  constructor
  · intro w p q h
    exact Classical.byContradiction fun h' => absurd (w _ _ _ _ (.once .stay h h')) (by omega)
  · intro all p k m q t
    induction t with
    | stay => exact Nat.le_refl _
    | both _ _ _ ih => exact ih
    | once _ h h' _ => exact absurd (all _ _ h) h'

/-- **With any supply of single-use parts there is no way back.** After a solution with a one-way
move no route leads to its start. -/
theorem no_return {Z : Puzzle P} {n k m : Nat} {p q : P} (w : Within Z n) (t : Trail Z p k m q)
    (some : 0 < m) : ∀ l, ¬ Z.Route q l p := by
  intro l back
  obtain ⟨m', b⟩ := trail_of_route back
  obtain ⟨_, long⟩ := (t.trans b).repeat (n + 1)
  have := w _ _ _ _ long
  have := Nat.mul_le_mul_left (n + 1) (show 1 ≤ m + m' by omega)
  omega

/-- The same said about a machine. From the goal nobody gets back to the look of the start. -/
theorem Kit.no_return {M : Mech P} {Z : Puzzle P} {n : Nat} {r : Fin n → Nat} (K : Kit M r)
    (is : M.Is Z) {a b : M.State} {k m : Nat} (p : Shown Z M a k m b) (some : 0 < m) :
    ∀ l c, M.Play b l c → M.look c ≠ M.look a := fun l c q e =>
  SingleUse.no_return (K.within is) (p.trail is) some l ((is.same b l _).1 ⟨c, q, e⟩)

/-- The positions after the one-way moves of a route. -/
theorem Trail.marks {Z : Puzzle P} {p q : P} {k m : Nat} (t : Trail Z p k m q) :
    ∃ f : Nat → P, (∀ i, i ≤ m → ∃ l, Trail Z (f i) l (m - i) q) ∧
      ∀ i j, i ≤ j → j ≤ m → ∃ l, Trail Z (f i) l (j - i) (f j) := by
  induction t with
  | stay =>
    refine ⟨fun _ => p, fun i _ => ⟨0, ?_⟩, fun i j _ h => ⟨0, ?_⟩⟩
    · rw [Nat.zero_sub]; exact .stay
    · rw [show j - i = 0 by omega]; exact .stay
  | both _ h h' ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨f, fun i hi => let ⟨_, t⟩ := a i hi; ⟨_, .both t h h'⟩, b⟩
  | once _ h h' ih =>
    rename_i m _ r _
    obtain ⟨f, a, b⟩ := ih
    have last : ∀ i, i ≤ m → ∃ l, Trail Z (f i) l (m + 1 - i) r := fun i hi => by
      obtain ⟨_, t⟩ := a i hi
      rw [show m + 1 - i = m - i + 1 by omega]
      exact ⟨_, .once t h h'⟩
    refine ⟨fun i => if i ≤ m then f i else r, fun i hi => ?_, fun i j ij hj => ?_⟩
    · by_cases c : i ≤ m
      · simp only [if_pos c]; exact last i c
      · simp only [if_neg c, show m + 1 - i = 0 by omega]; exact ⟨0, .stay⟩
    · by_cases d : j ≤ m
      · simp only [if_pos d, if_pos (Nat.le_trans ij d)]; exact b i j ij d
      · have e : j = m + 1 := by omega
        by_cases c : i ≤ m
        · subst e; simp only [if_pos c, if_neg d]; exact last i c
        · simp only [if_neg c, if_neg d, show j - i = 0 by omega]; exact ⟨0, .stay⟩

/-- **A finite puzzle can be built with single-use parts exactly when no one-way move lies on a
loop.** Then one part less than there are positions is always enough. -/
theorem loops_iff [Listed P] (Z : Puzzle P) :
    ((∃ n, Within Z n) ↔ ∀ p k m, Trail Z p k m p → m = 0) ∧
      ((∀ p k m, Trail Z p k m p → m = 0) → Within Z (size P - 1)) := by
  have bound : (∀ p k m, Trail Z p k m p → m = 0) → Within Z (size P - 1) := by
    intro flat p k m q t
    obtain ⟨f, _, b⟩ := t.marks
    refine Classical.byContradiction fun big => ?_
    obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List P) f fun _ _ => Listed.complete _
    have le : j ≤ size P := le
    obtain ⟨l, loop⟩ := b i j (by omega) (by omega)
    rw [e] at loop
    have := flat _ _ _ loop
    omega
  refine ⟨⟨fun ⟨n, w⟩ p k m t => ?_, fun flat => ⟨_, bound flat⟩⟩, bound⟩
  refine Classical.byContradiction fun ne => ?_
  exact SingleUse.no_return w t (by omega) 0 .stay

/-- If every position can be reached from a start, it is enough to look at the routes from there. -/
theorem from_start {Z : Puzzle P} {start : P} (reach : ∀ p, ∃ k, Z.Route start k p) (n : Nat) :
    Within Z n ↔ ∀ k m q, Trail Z start k m q → m ≤ n := by
  refine ⟨fun w => w start, fun w p k m q t => ?_⟩
  obtain ⟨_, a⟩ := reach p
  obtain ⟨_, a⟩ := trail_of_route a
  have := w _ _ _ (a.trans t)
  omega

/-- A staircase. From every step one can only go down to the next one. -/
def stairs (n : Nat) : Puzzle (Fin (n + 1)) where
  move i j := j.val = i.val + 1
  changes i h := by omega

/-- **Every number of parts is needed somewhere.** The staircase with `n + 1` places needs exactly
`n` single-use parts. -/
theorem stairs_iff (n k : Nat) : Within (stairs n) k ↔ n ≤ k := by
  have climb : ∀ i (h : i < n + 1), Trail (stairs n) ⟨0, by omega⟩ i i ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro _; exact .stay
    | succ i ih =>
      intro h
      refine .once (ih (by omega)) (show i + 1 = i + 1 from rfl) ?_
      show ¬ i = i + 1 + 1
      omega
  have high : ∀ {p k m q}, Trail (stairs n) p k m q → p.val + m = q.val := by
    intro p k m q t
    induction t with
    | stay => rfl
    | both _ h h' _ =>
      have h : _ = _ := h
      have h' : _ = _ := h'
      omega
    | once _ h _ ih =>
      have h : _ = _ := h
      omega
  constructor
  · intro w
    exact w _ _ _ _ (climb n (by omega))
  · intro le p k' m q t
    have := high t
    omega

/-! ### Wear that nobody feels -/

/-- The same mechanism, but only with states of one kind. -/
def only (M : Mech P) (S : M.State → Prop) : Mech P :=
  ⟨{ s // S s }, fun a b => M.step a.1 b.1, fun a => M.look a.1⟩

/-- **Wear must show.** Take a part and suppose that every position of the puzzle can also be shown
while this part is worn out. Then the part was not needed. The worn states alone are the puzzle,
and the uses of the other parts are enough. -/
theorem Kit.show_wear {M : Mech P} {Z : Puzzle P} {n : Nat} {r : Fin n → Nat} (K : Kit M r)
    (is : M.Is Z) (i : Fin n) (hidden : ∀ p, ∃ s, M.look s = p ∧ K.worn s i = r i) :
    (only M fun s => K.worn s i = r i).Is Z ∧
      Within Z (total fun j => if j = i then 0 else r j) := by
  have stays : ∀ {a b : M.State} {k : Nat}, M.Play a k b → K.worn a i = r i →
      K.worn b i = r i := by
    intro a b k p
    induction p with
    | stay => exact id
    | still _ h _ ih => exact fun e => Nat.le_antisymm (K.limit _ i) (ih e ▸ K.keeps h i)
    | turn _ h _ ih => exact fun e => Nat.le_antisymm (K.limit _ i) (ih e ▸ K.keeps h i)
  have inside : ∀ {a b : M.State} {k : Nat}, M.Play a k b → ∀ (ha : K.worn a i = r i)
      (hb : K.worn b i = r i), (only M fun s => K.worn s i = r i).Play ⟨a, ha⟩ k ⟨b, hb⟩ := by
    intro a b k p ha
    induction p with
    | stay => exact fun _ => .stay
    | still p h e ih => exact fun hb => .still (ih (stays p ha)) h e
    | turn p h e ih => exact fun hb => .turn (ih (stays p ha)) h e
  have outside : ∀ {a b : (only M fun s => K.worn s i = r i).State} {k : Nat},
      (only M fun s => K.worn s i = r i).Play a k b → M.Play a.1 k b.1 := by
    intro a b k p
    induction p with
    | stay => exact .stay
    | still _ h e ih => exact .still ih h e
    | turn _ h e ih => exact .turn ih h e
  have worn : (only M fun s => K.worn s i = r i).Is Z := by
    refine ⟨fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
    · obtain ⟨s, e, w⟩ := hidden p
      exact ⟨⟨s, w⟩, e⟩
    · intro ⟨t, p, e⟩
      exact (is.same s.1 k q).1 ⟨t.1, outside p, e⟩
    · intro route
      obtain ⟨t, p, e⟩ := (is.same s.1 k q).2 route
      exact ⟨⟨t, stays p s.2⟩, inside p s.2 _, e⟩
  refine ⟨worn, Kit.within (M := only M fun s => K.worn s i = r i)
    ⟨fun s j => if j = i then 0 else K.worn s.1 j, fun s j => ?_, fun h j => ?_, fun h e => ?_⟩
    worn⟩
  · by_cases c : j = i
    · simp only [if_pos c]; exact Nat.le_refl _
    · simp only [if_neg c]; exact K.limit _ _
  · by_cases c : j = i
    · simp only [if_pos c]; exact Nat.le_refl _
    · simp only [if_neg c]; exact K.keeps h j
  · rename_i s t
    refine K.back h fun j => ?_
    by_cases c : j = i
    · rw [c, s.2, t.2]
    · have := e j
      simp only [if_neg c] at this
      exact this

end SingleUse

#print axioms SingleUse.single_use_iff
#print axioms SingleUse.uses_iff
#print axioms SingleUse.Kit.price
#print axioms SingleUse.stock_price
#print axioms SingleUse.Kit.no_return
#print axioms SingleUse.loops_iff
#print axioms SingleUse.stairs_iff
#print axioms SingleUse.Kit.show_wear
