-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A reversible machine and one marble that only falls.

The machine is an undirected graph of positions. The marble lies at a height, a number that
counts the drops still ahead. For each height there is a set of positions in which the floor under
the marble is open. The marble falls as soon as it can. The machine does not feel the marble.

What is proved:

* `never_stuck`, `meeting`. Parts of a second kind have levels that only go up. A higher level
  never takes a move away. Then everything that could be reached at the start can be reached, at
  the same level or a higher one, after any play, and one state can be reached from all others.
* `marble_out`. The marble can get out exactly when the component of the machine meets the set of
  open positions of every floor that is left. `never_spoiled` says that no play can change this.
* `exact_counts`. A machine that plays a puzzle in the sense of `Plays` has, from every hidden
  state, solutions with exactly the same numbers of moves.
* `marble_iff`. Let every position of a puzzle be reachable from its start. The puzzle is played
  by a reversible machine with one marble that has at most `H` drops ahead at the start, if and
  only if no play of the puzzle has more than `H` one-way moves and some position can be reached
  from every position.
* `no_repeat`. In such a puzzle no one-way move lies on a closed play.

The puzzle may be infinite. For a finite puzzle the number of one-way moves in a play is bounded
exactly when no one-way move lies on a closed play. This last remark is not proved here.

The machine built in `marble_iff` is a list of dials, one for each height. A condition on a dial
looks at several dials below it. That it can be split into conditions on pairs is in the note
cascade.md and not in this file. The file covers the logic only, no solids and no friction.
-/

namespace Cascade

/-! ### Plays -/

/-- Any number of steps. -/
inductive Play {S : Type} (step : S → S → Prop) (s : S) : S → Prop
  | stay : Play step s s
  | more {t u} : Play step s t → step t u → Play step s u

theorem Play.trans {S : Type} {step : S → S → Prop} {s t u : S} (a : Play step s t)
    (b : Play step t u) : Play step s u := by
  induction b with
  | stay => exact a
  | more _ h ih => exact .more ih h

theorem Play.one {S : Type} {step : S → S → Prop} {s t : S} (h : step s t) : Play step s t :=
  .more .stay h

theorem Play.back {S : Type} {step : S → S → Prop} (sym : ∀ s t, step s t → step t s) {s t : S}
    (a : Play step s t) : Play step t s := by
  induction a with
  | stay => exact .stay
  | more _ h ih => exact (Play.one (sym _ _ h)).trans ih

/-! ### Never stuck -/

/-- Positions `V` of the reversible parts and levels `L` of the parts that only go up. -/
structure OnlyOpens {V L : Type} (le : L → L → Prop) (step : V × L → V × L → Prop) : Prop where
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  up : ∀ u a v b, step (u, a) (v, b) → le a b
  /-- A move can be undone at the level it leads to and at every higher level. -/
  undo : ∀ u a v b, step (u, a) (v, b) → ∀ c, le b c → ∃ d, step (v, c) (u, d)
  /-- From a higher level the same move is legal and leads at least as high. -/
  mono : ∀ u a v b, step (u, a) (v, b) → ∀ c, le a c → ∃ d, le b d ∧ step (u, c) (v, d)

section NeverStuck

variable {V L : Type} {le : L → L → Prop} {step : V × L → V × L → Prop}

theorem OnlyOpens.rise (M : OnlyOpens le step) {s t : V × L} (p : Play step s t) :
    le s.2 t.2 := by
  induction p with
  | stay => exact M.refl _
  | more _ h ih => exact M.trans _ _ _ ih (M.up _ _ _ _ h)

/-- The same play from a higher level. -/
theorem OnlyOpens.again (M : OnlyOpens le step) {s t : V × L} (p : Play step s t) (c : L)
    (h : le s.2 c) : ∃ d, le t.2 d ∧ Play step (s.1, c) (t.1, d) := by
  induction p with
  | stay => exact ⟨c, h, .stay⟩
  | more _ m ih =>
    obtain ⟨d, hd, pd⟩ := ih
    obtain ⟨e, he, me⟩ := M.mono _ _ _ _ m d hd
    exact ⟨e, he, .more pd me⟩

/-- A play can be taken back from its end or from any higher level. -/
theorem OnlyOpens.home (M : OnlyOpens le step) {s t : V × L} (p : Play step s t) :
    ∀ c, le t.2 c → ∃ d, le c d ∧ Play step (t.1, c) (s.1, d) := by
  induction p with
  | stay => exact fun c _ => ⟨c, M.refl _, .stay⟩
  | more _ m ih =>
    intro c hc
    obtain ⟨d, md⟩ := M.undo _ _ _ _ m c hc
    have cd := M.up _ _ _ _ md
    obtain ⟨e, he, pe⟩ := ih d (M.trans _ _ _ (M.up _ _ _ _ m) (M.trans _ _ _ hc cd))
    exact ⟨e, M.trans _ _ _ cd he, (Play.one md).trans pe⟩

/-- **Never stuck.** What could be reached from `s` can still be reached after any play. -/
theorem never_stuck (M : OnlyOpens le step) {s t w : V × L} (pw : Play step s w)
    (pt : Play step s t) : ∃ l, le w.2 l ∧ Play step t (w.1, l) := by
  obtain ⟨d, hd, back⟩ := M.home pt t.2 (M.refl _)
  obtain ⟨e, he, go⟩ := M.again pw d (M.trans _ _ _ (M.rise pt) hd)
  exact ⟨e, he, back.trans go⟩

/-- **One last state.** If levels cannot rise without end, one state can be reached from every
state that can be reached from `s`. -/
theorem meeting (M : OnlyOpens le step) (rank : L → Nat) (N : Nat) (bound : ∀ a, rank a ≤ N)
    (strict : ∀ a b, le a b → a = b ∨ rank a < rank b) (s : V × L) :
    ∃ w, Play step s w ∧ ∀ t, Play step s t → Play step t w := by
  have high : ∀ n (w : V × L), Play step s w → N - rank w.2 ≤ n →
      ∃ w, Play step s w ∧ ∀ x, Play step s x → le w.2 x.2 → w.2 = x.2 := by
    intro n
    induction n with
    | zero =>
      intro w pw hw
      refine ⟨w, pw, fun x _ hx => ?_⟩
      cases strict _ _ hx with
      | inl e => exact e
      | inr l =>
        have := bound x.2
        omega
    | succ n ih =>
      intro w pw hw
      refine Classical.byCases (p := ∃ x, Play step s x ∧ rank w.2 < rank x.2) ?_ ?_
      · intro ⟨x, px, hx⟩
        have := bound x.2
        exact ih x px (by omega)
      · intro no
        refine ⟨w, pw, fun x px hx => ?_⟩
        cases strict _ _ hx with
        | inl e => exact e
        | inr l => exact absurd ⟨x, px, l⟩ no
  obtain ⟨w, pw, top⟩ := high _ s .stay (Nat.le_refl _)
  refine ⟨w, pw, fun t pt => ?_⟩
  obtain ⟨l, hl, go⟩ := never_stuck M pw pt
  have e : w.2 = l := top (w.1, l) (pt.trans go) hl
  rw [← e] at go
  exact go

end NeverStuck

/-! ### The marble -/

section Marble

variable {V : Type} {adj : V → V → Prop} {hole : Nat → V → Prop}

/-- At height 0 the marble is out. Above it lies still when the floor is closed. -/
def Rest (hole : Nat → V → Prop) (i : Nat) (v : V) : Prop := i = 0 ∨ ¬ hole i v

/-- A marble at height `i` comes to rest at height `j` when the machine stands at `v`. -/
def Lands (hole : Nat → V → Prop) (v : V) (i j : Nat) : Prop :=
  j ≤ i ∧ Rest hole j v ∧ ∀ k, j < k → k ≤ i → hole k v

/-- One move of the machine, and then the marble falls as far as it can. -/
def Step (adj : V → V → Prop) (hole : Nat → V → Prop) (s t : V × Nat) : Prop :=
  adj s.1 t.1 ∧ Lands hole t.1 s.2 t.2

theorem lands_exists (hole : Nat → V → Prop) (v : V) : ∀ i, ∃ j, Lands hole v i j
  | 0 => ⟨0, Nat.le_refl _, .inl rfl, fun k a b => by omega⟩
  | i + 1 => by
    refine Classical.byCases (p := hole (i + 1) v) ?_ ?_
    · intro h
      obtain ⟨j, a, b, c⟩ := lands_exists hole v i
      refine ⟨j, by omega, b, fun k hk hi => ?_⟩
      refine Classical.byCases (p := k = i + 1) (fun e => e ▸ h) (fun e => c k hk (by omega))
    · intro h
      exact ⟨i + 1, Nat.le_refl _, .inr h, fun k a b => by omega⟩

theorem lands_rest {v : V} {i j : Nat} (h : Lands hole v i j) (r : Rest hole i v) : j = i := by
  refine Classical.byContradiction fun ne => ?_
  have l := h.1
  have o := h.2.2 i (by omega) (Nat.le_refl _)
  cases r with
  | inl z => omega
  | inr c => exact c o

theorem rest_lands {v : V} {i : Nat} (r : Rest hole i v) : Lands hole v i i :=
  ⟨Nat.le_refl _, r, fun k a b => by omega⟩

theorem marble_opens (sym : ∀ u v, adj u v → adj v u) :
    OnlyOpens (fun a b : Nat => b ≤ a) (Step adj hole) where
  refl := fun a => Nat.le_refl a
  trans := fun _ _ _ h k => Nat.le_trans k h
  up := fun _ _ _ _ h => h.2.1
  undo := by
    intro u a v b h c _
    obtain ⟨d, hd⟩ := lands_exists hole u c
    exact ⟨d, sym _ _ h.1, hd⟩
  mono := by
    intro u a v b h c hc
    refine Classical.byCases (p := b ≤ c) ?_ ?_
    · intro le
      exact ⟨b, Nat.le_refl _, h.1, le, h.2.2.1, fun k x y => h.2.2.2 k x (Nat.le_trans y hc)⟩
    · intro gt
      obtain ⟨d, hd⟩ := lands_exists hole v c
      have := hd.1
      exact ⟨d, by show d ≤ b; omega, h.1, hd⟩

/-- A walk of the machine carries the marble along. -/
theorem carry {u v : V} (w : Play adj u v) (i : Nat) :
    ∃ j, j ≤ i ∧ Play (Step adj hole) (u, i) (v, j) := by
  induction w with
  | stay => exact ⟨i, Nat.le_refl _, .stay⟩
  | @more t x _ h ih =>
    obtain ⟨j, hj, pj⟩ := ih
    obtain ⟨k, hk⟩ := lands_exists hole x j
    exact ⟨k, Nat.le_trans hk.1 hj, .more pj ⟨h, hk⟩⟩

theorem walked {s t : V × Nat} (p : Play (Step adj hole) s t) : Play adj s.1 t.1 := by
  induction p with
  | stay => exact .stay
  | more _ h ih => exact .more ih h.1

theorem rest_kept {s t : V × Nat} (p : Play (Step adj hole) s t) (r : Rest hole s.2 s.1) :
    Rest hole t.2 t.1 := by
  cases p with
  | stay => exact r
  | more _ h => exact h.2.2.1

/-- Every floor that the marble has left was opened at some position of the component. -/
theorem fell {s t : V × Nat} (p : Play (Step adj hole) s t) :
    ∀ k, t.2 < k → k ≤ s.2 → ∃ v, Play adj s.1 v ∧ hole k v := by
  induction p with
  | stay => intro k a b; omega
  | @more x y q h ih =>
    intro k a b
    refine Classical.byCases (p := x.2 < k) (fun l => ih k l b) fun l => ?_
    exact ⟨y.1, .more (walked q) h.1, h.2.2.2 k a (by omega)⟩

/-- **When can the marble get out?** Exactly when the component of the machine meets the open
positions of every floor that is left. -/
theorem marble_out (sym : ∀ u v, adj u v → adj v u) :
    ∀ (i : Nat) (u : V), Rest hole i u →
      ((∃ v, Play (Step adj hole) (u, i) (v, 0)) ↔
        ∀ k, 0 < k → k ≤ i → ∃ v, Play adj u v ∧ hole k v) := by
  intro i u r
  constructor
  · intro ⟨v, p⟩ k a b
    exact fell p k a b
  · intro all
    have go : ∀ n i u, i ≤ n → Rest hole i u →
        (∀ k, 0 < k → k ≤ i → ∃ v, Play adj u v ∧ hole k v) →
        ∃ v, Play (Step adj hole) (u, i) (v, 0) := by
      intro n
      induction n with
      | zero =>
        intro i u hi _ _
        have : i = 0 := by omega
        subst this
        exact ⟨u, .stay⟩
      | succ n ih =>
        intro i u hi r all
        refine Classical.byCases (p := i = 0) (fun e => e ▸ ⟨u, .stay⟩) fun ne => ?_
        obtain ⟨v, w, hv⟩ := all i (by omega) (Nat.le_refl _)
        obtain ⟨j, hj, p⟩ := carry (hole := hole) w i
        have rj : Rest hole j v := rest_kept p r
        have lt : j ≠ i := by
          intro e
          subst e
          cases rj with
          | inl z => exact ne z
          | inr c => exact c hv
        obtain ⟨x, q⟩ := ih j v (by omega) rj fun k a b => by
          obtain ⟨y, wy, hy⟩ := all k a (by omega)
          exact ⟨y, (w.back sym).trans wy, hy⟩
        exact ⟨x, p.trans q⟩
    exact go i i u (Nat.le_refl _) r all

/-- **No play can spoil the puzzle.** -/
theorem never_spoiled (sym : ∀ u v, adj u v → adj v u) {s t : V × Nat} {v : V}
    (win : Play (Step adj hole) s (v, 0)) (p : Play (Step adj hole) s t) :
    Play (Step adj hole) t (v, 0) := by
  obtain ⟨l, hl, q⟩ := never_stuck (marble_opens sym) win p
  have : l = 0 := Nat.le_zero.1 hl
  subst this
  exact q

end Marble

/-! ### Puzzles and machines that play them -/

section Puzzles

variable {P S : Type}

/-- A solution with exactly `k` moves. -/
inductive Route (move : P → P → Prop) (p : P) : Nat → P → Prop
  | stay : Route move p 0 p
  | more {k q r} : Route move p k q → move q r → Route move p (k + 1) r

/-- A play of the machine in which the reading changes exactly `k` times. -/
inductive Shown (step : S → S → Prop) (read : S → P) (s : S) : Nat → S → Prop
  | stay : Shown step read s 0 s
  | quiet {k t u} : Shown step read s k t → step t u → read u = read t → Shown step read s k u
  | turn {k t u} : Shown step read s k t → step t u → read u ≠ read t → Shown step read s (k + 1) u

/-- The machine plays the puzzle. Only states that can be reached from the start count. -/
structure Plays (move : P → P → Prop) (start : P) (step : S → S → Prop) (read : S → P) (s₀ : S) :
    Prop where
  begins : read s₀ = start
  shows : ∀ p, ∃ s, Play step s₀ s ∧ read s = p
  nothing_new : ∀ s t, Play step s₀ s → step s t → read t = read s ∨ move (read s) (read t)
  nothing_lost : ∀ s q, Play step s₀ s → move (read s) q →
    ∃ t u, Shown step read s 0 t ∧ step t u ∧ read u = q

theorem Shown.play {step : S → S → Prop} {read : S → P} {s t : S} {k : Nat}
    (h : Shown step read s k t) : Play step s t := by
  induction h with
  | stay => exact .stay
  | quiet _ a _ ih => exact .more ih a
  | turn _ a _ ih => exact .more ih a

theorem Shown.add {step : S → S → Prop} {read : S → P} {s t u : S} {k m : Nat}
    (h : Shown step read s k t) (g : Shown step read t m u) : Shown step read s (k + m) u := by
  induction g with
  | stay => exact h
  | quiet _ a b ih => exact .quiet ih a b
  | turn _ a b ih => exact .turn ih a b

theorem Shown.same {step : S → S → Prop} {read : S → P} {s t : S} {k : Nat}
    (h : Shown step read s k t) (z : k = 0) : read t = read s := by
  induction h with
  | stay => rfl
  | quiet _ _ b ih => exact b.trans (ih z)
  | turn => exact absurd z (Nat.succ_ne_zero _)

/-- **From every hidden state the machine has solutions of the same lengths as the puzzle.** -/
theorem exact_counts {move : P → P → Prop} (changes : ∀ p, ¬ move p p) {start : P}
    {step : S → S → Prop} {read : S → P} {s₀ : S} (M : Plays move start step read s₀) {s : S}
    (hs : Play step s₀ s) (k : Nat) (q : P) :
    (∃ t, read t = q ∧ Shown step read s k t) ↔ Route move (read s) k q := by
  constructor
  · intro ⟨t, e, h⟩
    subst e
    induction h with
    | stay => exact .stay
    | quiet _ _ b ih => rw [b]; exact ih
    | turn h a b ih =>
      cases M.nothing_new _ _ (hs.trans h.play) a with
      | inl e => exact absurd e b
      | inr m => exact .more ih m
  · intro r
    induction r with
    | stay => exact ⟨s, rfl, .stay⟩
    | more _ m ih =>
      obtain ⟨t, e, h⟩ := ih
      subst e
      obtain ⟨x, u, hx, st, e⟩ := M.nothing_lost t _ (hs.trans h.play) m
      refine ⟨u, e, .turn (h.add hx) st ?_⟩
      rw [e, hx.same rfl]
      intro c
      rw [c] at m
      exact changes _ m

/-- A solution with exactly `n` one-way moves. Other moves are not counted. -/
inductive Ways (move : P → P → Prop) (p : P) : Nat → P → Prop
  | stay : Ways move p 0 p
  | both {n q r} : Ways move p n q → move q r → move r q → Ways move p n r
  | one {n q r} : Ways move p n q → move q r → ¬ move r q → Ways move p (n + 1) r

theorem Ways.trans {move : P → P → Prop} {p q r : P} {n m : Nat} (a : Ways move p n q)
    (b : Ways move q m r) : Ways move p (n + m) r := by
  induction b with
  | stay => exact a
  | both _ h g ih => exact .both ih h g
  | one _ h g ih => exact .one ih h g

theorem ways_of_play {move : P → P → Prop} {p q : P} (a : Play move p q) :
    ∃ n, Ways move p n q := by
  induction a with
  | stay => exact ⟨0, .stay⟩
  | @more t u _ h ih =>
    obtain ⟨n, w⟩ := ih
    refine Classical.byCases (p := move u t) (fun g => ⟨n, .both w h g⟩) fun g => ⟨n + 1, .one w h g⟩

/-- If the one-way moves in a play are bounded, none of them lies on a closed play. -/
theorem no_repeat {move : P → P → Prop} {p q : P} {N : Nat}
    (bound : ∀ n r, Ways move p n r → n ≤ N) (h : move p q) (g : ¬ move q p) :
    ¬ Play move q p := by
  intro back
  obtain ⟨m, w⟩ := ways_of_play back
  have loop : Ways move p (0 + 1 + m) p := (Ways.one .stay h g).trans w
  have many : ∀ n, ∃ k, n ≤ k ∧ Ways move p k p := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, .stay⟩
    | succ n ih =>
      obtain ⟨k, hk, wk⟩ := ih
      exact ⟨_, by omega, wk.trans loop⟩
  obtain ⟨k, hk, wk⟩ := many (N + 1)
  have := bound k p wk
  omega

end Puzzles

/-! ### What a machine with a marble cannot do -/

section Needed

variable {P V : Type} {move : P → P → Prop} {start : P} {adj : V → V → Prop}
  {hole : Nat → V → Prop} {read : V × Nat → P} {s₀ : V × Nat}

theorem shown_fall {s t : V × Nat} {k : Nat} (h : Shown (Step adj hole) read s k t) :
    t.2 ≤ s.2 := by
  induction h with
  | stay => exact Nat.le_refl _
  | quiet _ a _ ih => exact Nat.le_trans a.2.1 ih
  | turn _ a _ ih => exact Nat.le_trans a.2.1 ih

/-- Each one-way move costs a drop. -/
theorem ways_cost (sym : ∀ u v, adj u v → adj v u) (M : Plays move start (Step adj hole) read s₀)
    (r₀ : Rest hole s₀.2 s₀.1) {n : Nat} {q : P} (w : Ways move start n q) :
    ∃ t, Play (Step adj hole) s₀ t ∧ read t = q ∧ t.2 + n ≤ s₀.2 := by
  induction w with
  | stay => exact ⟨s₀, .stay, M.begins, Nat.le_refl _⟩
  | both _ h _ ih =>
    obtain ⟨t, pt, e, c⟩ := ih
    subst e
    obtain ⟨x, u, hx, st, e⟩ := M.nothing_lost t _ pt h
    have a := shown_fall hx
    have b : u.2 ≤ x.2 := st.2.1
    exact ⟨u, .more (pt.trans hx.play) st, e, by omega⟩
  | @one n q r _ h g ih =>
    obtain ⟨t, pt, e, c⟩ := ih
    subst e
    obtain ⟨x, u, hx, st, e⟩ := M.nothing_lost t _ pt h
    have a := shown_fall hx
    have b : u.2 ≤ x.2 := st.2.1
    have px := pt.trans hx.play
    have ne : u.2 ≠ x.2 := by
      intro same
      have rx : Rest hole u.2 x.1 := same ▸ rest_kept px r₀
      have undo : Step adj hole u x := ⟨sym _ _ st.1, same ▸ rest_lands rx⟩
      cases M.nothing_new _ _ (.more px st) undo with
      | inl f =>
        rw [hx.same rfl, e] at f
        rw [← f] at g
        exact g (f ▸ h)
      | inr f =>
        rw [hx.same rfl, e] at f
        exact g f
    exact ⟨u, .more px st, e, by omega⟩

/-- Some position can be reached from every position. -/
theorem one_end (sym : ∀ u v, adj u v → adj v u)
    (M : Plays move start (Step adj hole) read s₀) : ∃ z, ∀ p, Play move p z := by
  have project : ∀ {s t}, Play (Step adj hole) s₀ s → Play (Step adj hole) s t →
      Play move (read s) (read t) := by
    intro s t hs p
    induction p with
    | stay => exact .stay
    | more q h ih =>
      cases M.nothing_new _ _ (hs.trans q) h with
      | inl e => rw [e]; exact ih
      | inr m => exact .more ih m
  have open' := marble_opens (hole := hole) sym
  -- the lowest height that can be reached
  have low : ∀ n (w : V × Nat), Play (Step adj hole) s₀ w → w.2 ≤ n →
      ∃ w, Play (Step adj hole) s₀ w ∧ ∀ x, Play (Step adj hole) s₀ x → w.2 ≤ x.2 := by
    intro n
    induction n with
    | zero => exact fun w pw hw => ⟨w, pw, fun x _ => by omega⟩
    | succ n ih =>
      intro w pw hw
      refine Classical.byCases (p := ∃ x, Play (Step adj hole) s₀ x ∧ x.2 < w.2) ?_ ?_
      · intro ⟨x, px, hx⟩
        exact ih x px (by omega)
      · intro no
        exact ⟨w, pw, fun x px => Nat.le_of_not_lt fun l => no ⟨x, px, l⟩⟩
  obtain ⟨w, pw, least⟩ := low _ s₀ .stay (Nat.le_refl _)
  refine ⟨read w, fun p => ?_⟩
  obtain ⟨s, ps, e⟩ := M.shows p
  subst e
  obtain ⟨l, hl, go⟩ := never_stuck open' pw ps
  have e : l = w.2 := Nat.le_antisymm hl (least _ (ps.trans go))
  rw [e] at go
  exact project ps go

end Needed

/-! ### The machine of dials -/

section Dials

variable {P : Type} {move : P → P → Prop}

/-- Heights of positions, with the four facts the machine needs. -/
structure Heights (move : P → P → Prop) (h : P → Nat) (z : P) : Prop where
  level : ∀ p q, move p q → move q p → h q = h p
  down : ∀ p q, move p q → ¬ move q p → h q < h p
  exit : ∀ p, 0 < h p → ∃ p' q, Ways move p 0 p' ∧ move p' q ∧ ¬ move q p'
  last : ∀ p, h p = 0 → Ways move p 0 z
  floor : h z = 0

/-- Put dial `i` at `x`. -/
def put (d : Nat → Option P) (i : Nat) (x : Option P) : Nat → Option P :=
  fun k => if k = i then x else d k

theorem put_at (d : Nat → Option P) (i : Nat) (x : Option P) : put d i x i = x := if_pos rfl

theorem put_off (d : Nat → Option P) {i k : Nat} (x : Option P) (e : k ≠ i) : put d i x k = d k :=
  if_neg e

/-- Each dial shows positions of its own height and the last dial is never open. -/
def Good (h : P → Nat) (d : Nat → Option P) : Prop :=
  (∀ i p, d i = some p → h p = i) ∧ d 0 ≠ none

/-- Dial `i` opens at `p`: the next closed dial below it stands at a position one move after `p`. -/
def Opens (move : P → P → Prop) (h : P → Nat) (d e : Nat → Option P) : Prop :=
  ∃ i p q, d i = some p ∧ move p q ∧ ¬ move q p ∧ d (h q) = some q ∧
    (∀ k, h q < k → k < i → d k = none) ∧ e = put d i none

def Slides (move : P → P → Prop) (d e : Nat → Option P) : Prop :=
  ∃ i p q, d i = some p ∧ move p q ∧ move q p ∧ e = put d i (some q)

/-- The moves of the machine. -/
def Turn (move : P → P → Prop) (h : P → Nat) (d e : Nat → Option P) : Prop :=
  Good h d ∧ Good h e ∧ (Slides move d e ∨ Opens move h d e ∨ Opens move h e d)

theorem put_put (d : Nat → Option P) (i : Nat) (x y : Option P) :
    put (put d i x) i y = put d i y := by
  funext k
  refine Classical.byCases (p := k = i) (fun e => ?_) fun e => ?_
  · subst e; rw [put_at, put_at]
  · rw [put_off _ _ e, put_off _ _ e, put_off _ _ e]

theorem put_self {d : Nat → Option P} {i : Nat} {x : Option P} (e : d i = x) : put d i x = d := by
  funext k
  refine Classical.byCases (p := k = i) (fun f => ?_) fun f => put_off _ _ f
  subst f; rw [put_at, e]

theorem turn_symm {h : P → Nat} (d e : Nat → Option P) (t : Turn move h d e) :
    Turn move h e d := by
  obtain ⟨a, b, c⟩ := t
  refine ⟨b, a, ?_⟩
  rcases c with ⟨i, p, q, x, y, w, rfl⟩ | c | c
  · exact .inl ⟨i, q, p, put_at _ _ _, w, y, by rw [put_put, put_self x]⟩
  · exact .inr (.inr c)
  · exact .inr (.inl c)

/-- Plays that move only dials below `i`. -/
def Low (move : P → P → Prop) (h : P → Nat) (i : Nat) :
    (Nat → Option P) → (Nat → Option P) → Prop :=
  Play fun d e => Turn move h d e ∧ ∀ k, i ≤ k → e k = d k

theorem low_symm {h : P → Nat} {i : Nat} {d e : Nat → Option P} (p : Low move h i d e) :
    Low move h i e d :=
  p.back fun _ _ a => ⟨turn_symm _ _ a.1, fun k hk => (a.2 k hk).symm⟩

theorem low_mono {h : P → Nat} {i j : Nat} (ij : i ≤ j) {d e : Nat → Option P}
    (p : Low move h i d e) : Low move h j d e := by
  induction p with
  | stay => exact .stay
  | more _ a ih => exact .more ih ⟨a.1, fun k hk => a.2 k (Nat.le_trans ij hk)⟩

theorem good_put {h : P → Nat} {d : Nat → Option P} (g : Good h d) {i : Nat} {p : P}
    (e : h p = i) : Good h (put d i (some p)) := by
  constructor
  · intro k q hq
    refine Classical.byCases (p := k = i) (fun f => ?_) fun f => ?_
    · subst f
      rw [put_at] at hq
      cases hq
      exact e
    · rw [put_off _ _ f] at hq
      exact g.1 k q hq
  · refine Classical.byCases (p := 0 = i) (fun f => ?_) fun f => ?_
    · subst f
      rw [put_at]
      exact fun c => Option.noConfusion c
    · rw [put_off _ _ f]
      exact g.2

theorem good_open {h : P → Nat} {d : Nat → Option P} (g : Good h d) {i : Nat} (e : 0 < i) :
    Good h (put d i none) := by
  constructor
  · intro k q hq
    refine Classical.byCases (p := k = i) (fun f => ?_) fun f => ?_
    · subst f
      rw [put_at] at hq
      exact Option.noConfusion hq
    · rw [put_off _ _ f] at hq
      exact g.1 k q hq
  · rw [put_off _ _ (by omega)]
    exact g.2

/-- Walk dial `i` inside a class. -/
theorem slide_along {h : P → Nat} {z : P} (H : Heights move h z) {i : Nat}
    {d : Nat → Option P} (g : Good h d) {p q : P} {n : Nat} (w : Ways move p n q) (n0 : n = 0)
    (e : d i = some p) : h q = i ∧ Low move h (i + 1) d (put d i (some q)) := by
  induction w with
  | stay => exact ⟨g.1 i p e, by rw [put_self e]; exact .stay⟩
  | @both n q r _ a b ih =>
    obtain ⟨hq, l⟩ := ih n0
    have hr : h r = i := (H.level q r a b).trans hq
    refine ⟨hr, .more l ⟨⟨good_put g hq, good_put g hr, .inl ⟨i, q, r, put_at _ _ _, a, b, ?_⟩⟩, ?_⟩⟩
    · rw [put_put]
    · intro k hk
      rw [put_off _ _ (by omega), put_off _ _ (by omega)]
  | one => exact absurd n0 (Nat.succ_ne_zero _)

/-- All dials from 1 to `i` open and the last dial at `z`. -/
def clear (z : P) (i : Nat) (d : Nat → Option P) : Nat → Option P :=
  fun k => if k = 0 then some z else if k ≤ i then none else d k

/-- The same with dial `h q` at `q`. -/
def aim (h : P → Nat) (z : P) (i : Nat) (d : Nat → Option P) (q : P) : Nat → Option P :=
  put (clear z i d) (h q) (some q)

theorem clear_same {z : P} {i : Nat} {d e : Nat → Option P} (a : ∀ k, i < k → e k = d k) :
    clear z i e = clear z i d := by
  funext k
  show (if k = 0 then some z else if k ≤ i then none else e k) =
    (if k = 0 then some z else if k ≤ i then none else d k)
  refine Classical.byCases (p := k ≤ i) (fun f => ?_) fun f => ?_
  · rw [if_pos f, if_pos f]
  · rw [a k (by omega)]

theorem clear_high {z : P} {i k : Nat} {d : Nat → Option P} (a : i < k) : clear z i d k = d k := by
  show (if k = 0 then some z else if k ≤ i then none else d k) = d k
  rw [if_neg (by omega), if_neg (by omega)]

theorem clear_good {h : P → Nat} {z : P} (H : Heights move h z) {i : Nat} {d : Nat → Option P}
    (g : Good h d) : Good h (clear z i d) := by
  constructor
  · intro k p e
    have e : (if k = 0 then some z else if k ≤ i then none else d k) = some p := e
    refine Classical.byCases (p := k = 0) (fun f => ?_) fun f => ?_
    · rw [if_pos f] at e
      cases e
      rw [f]
      exact H.floor
    · rw [if_neg f] at e
      refine Classical.byCases (p := k ≤ i) (fun f => ?_) fun f => ?_
      · rw [if_pos f] at e
        exact Option.noConfusion e
      · rw [if_neg f] at e
        exact g.1 k p e
  · exact fun c => Option.noConfusion c

/-- The lower dials can always be cleared. -/
theorem to_clear {h : P → Nat} {z : P} (H : Heights move h z) :
    ∀ (i : Nat) (d : Nat → Option P), Good h d → Low move h (i + 1) d (clear z i d)
  | 0, d, g => by
    cases e : d 0 with
    | none => exact absurd e g.2
    | some p =>
      have l := (slide_along H g (H.last p (g.1 0 p e)) rfl e).2
      have same : clear z 0 d = put d 0 (some z) := by
        funext k
        refine Classical.byCases (p := k = 0) (fun f => ?_) fun f => ?_
        · subst f; rw [put_at]; rfl
        · rw [put_off _ _ f, clear_high (by omega)]
      rw [same]
      exact l
  | i + 1, d, g => by
    have done : ∀ e, Good h e → e (i + 1) = none → (∀ k, i + 1 < k → e k = d k) →
        Low move h (i + 1 + 1) e (clear z (i + 1) d) := by
      intro e ge none' high
      have l := low_mono (Nat.le_succ _) (to_clear H i e ge)
      have same : clear z i e = clear z (i + 1) d := by
        rw [← clear_same high]
        funext k
        show (if k = 0 then some z else if k ≤ i then none else e k) =
          (if k = 0 then some z else if k ≤ i + 1 then none else e k)
        refine Classical.byCases (p := k = i + 1) (fun f => ?_) fun f => ?_
        · rw [f, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), if_neg (by omega),
            if_pos (Nat.le_refl _), none']
        · refine Classical.byCases (p := k ≤ i) (fun f => ?_) fun f' => ?_
          · rw [if_pos f, if_pos (Nat.le_succ_of_le f)]
          · rw [if_neg f', if_neg (by omega : ¬ k ≤ i + 1)]
      rw [same] at l
      exact l
    cases e : d (i + 1) with
    | none => exact done d g e fun _ _ => rfl
    | some p =>
      have hp : h p = i + 1 := g.1 _ p e
      obtain ⟨p', q, w, a, b⟩ := H.exit p (by omega)
      obtain ⟨hp', l₁⟩ := slide_along H g w rfl e
      have g₁ := good_put g hp'
      have hq : h q < i + 1 := hp' ▸ H.down p' q a b
      have g₂ : Good h (aim h z i (put d (i + 1) (some p')) q) := good_put (clear_good H g₁) rfl
      have far : ∀ k, i < k →
          aim h z i (put d (i + 1) (some p')) q k = put d (i + 1) (some p') k := by
        intro k hk
        show put _ _ _ k = _
        rw [put_off _ _ (by omega), clear_high hk]
      have l₂ : Low move h (i + 1) (put d (i + 1) (some p'))
          (aim h z i (put d (i + 1) (some p')) q) := by
        have x := to_clear H i _ g₁
        have y := low_symm (to_clear H i _ g₂)
        rw [clear_same far] at y
        exact x.trans y
      have at' : aim h z i (put d (i + 1) (some p')) q (i + 1) = some p' := by
        rw [far _ (Nat.lt_succ_self _), put_at]
      have turn : Turn move h (aim h z i (put d (i + 1) (some p')) q)
          (put (aim h z i (put d (i + 1) (some p')) q) (i + 1) none) := by
        refine ⟨g₂, good_open g₂ (Nat.succ_pos _), .inr (.inl ⟨i + 1, p', q, at', a, b, ?_, ?_, rfl⟩)⟩
        · exact put_at _ _ _
        · intro k x y
          show put _ _ _ k = none
          rw [put_off _ _ (by omega)]
          show (if k = 0 then some z else if k ≤ i then none else _) = none
          rw [if_neg (by omega), if_pos (by omega)]
      have l₃ := done _ (good_open g₂ (Nat.succ_pos _)) (put_at _ _ _) fun k hk => by
        rw [put_off _ _ (by omega), far _ (by omega), put_off _ _ (by omega)]
      exact ((l₁.trans (low_mono (Nat.le_succ _) l₂)).trans
        (Play.one ⟨turn, fun k hk => put_off _ _ (by omega)⟩)).trans l₃

/-- The hole of floor `i` is open when dial `i` is. -/
def gap (i : Nat) (d : Nat → Option P) : Prop := d i = none

/-- The machine shows the position of the dial on which the marble lies. -/
def look (z : P) (s : (Nat → Option P) × Nat) : P := (s.1 s.2).getD z

theorem some_of_rest {h : P → Nat} {d : Nat → Option P} {i : Nat} (g : Good h d)
    (r : Rest gap i d) : ∃ p, d i = some p := by
  cases e : d i with
  | some p => exact ⟨p, rfl⟩
  | none =>
    cases r with
    | inl z => subst z; exact absurd e g.2
    | inr c => exact absurd e c

theorem rest_some {d : Nat → Option P} {i : Nat} {p : P} (e : d i = some p) : Rest gap i d :=
  .inr fun c => by
    have c : d i = none := c
    rw [e] at c
    exact Option.noConfusion c

/-- A play that leaves the marble's dial and all dials above alone shows nothing. -/
theorem low_quiet {h : P → Nat} {z p : P} {i : Nat} {d e : Nat → Option P}
    (l : Low move h i d e) (at' : d i = some p) :
    e i = some p ∧ Shown (Step (Turn move h) gap) (look z) (d, i) 0 (e, i) := by
  induction l with
  | stay => exact ⟨at', .stay⟩
  | @more x y _ a ih =>
    obtain ⟨ex, s⟩ := ih
    have ey : y i = some p := (a.2 i (Nat.le_refl _)).trans ex
    refine ⟨ey, .quiet s ⟨a.1, rest_lands (rest_some ey)⟩ ?_⟩
    show (y i).getD z = (x i).getD z
    rw [ex, ey]

/-- **The dials play the puzzle.** -/
theorem dials_play {h : P → Nat} {z start : P} (H : Heights move h z)
    (all : ∀ p, Play move start p) :
    ∃ d, Rest gap (h start) d ∧
      Plays move start (Step (Turn move h) gap) (look z) (d, h start) := by
  let d₀ : Nat → Option P := aim h z (h start) (fun _ => none) start
  have base : Good h (fun k : Nat => if k = 0 then some z else none) := by
    constructor
    · intro k p e
      have e : (if k = 0 then some z else none) = some p := e
      refine Classical.byCases (p := k = 0) (fun f => ?_) fun f => ?_
      · rw [if_pos f] at e; cases e; rw [f]; exact H.floor
      · rw [if_neg f] at e; exact Option.noConfusion e
    · exact fun c => Option.noConfusion c
  have same : clear z (h start) (fun _ => none) = fun k : Nat => if k = 0 then some z else none := by
    funext k
    show (if k = 0 then some z else if k ≤ h start then none else none) = _
    rw [show (if k ≤ h start then none else none : Option P) = none from ite_self _]
  have g₀ : Good h d₀ := by
    show Good h (put (clear z (h start) fun _ => none) _ _)
    rw [same]
    exact good_put base rfl
  have at₀ : d₀ (h start) = some start := put_at _ _ _
  have keep : ∀ s, Play (Step (Turn move h) gap) (d₀, h start) s →
      Good h s.1 ∧ ∃ p, s.1 s.2 = some p := by
    intro s ps
    cases ps with
    | stay => exact ⟨g₀, _, at₀⟩
    | more _ a => exact ⟨a.1.2.1, some_of_rest a.1.2.1 a.2.2.1⟩
  have lost : ∀ s q, Play (Step (Turn move h) gap) (d₀, h start) s → move (look z s) q →
      ∃ t u, Shown (Step (Turn move h) gap) (look z) s 0 t ∧ Step (Turn move h) gap t u ∧
        look z u = q := by
    intro ⟨d, i⟩ q ps m
    obtain ⟨g, p, e⟩ := keep _ ps
    have e : d i = some p := e
    have g : Good h d := g
    have hp := g.1 i p e
    have r : look z (d, i) = p := by show (d i).getD z = p; rw [e]; rfl
    rw [r] at m
    refine Classical.byCases (p := move q p) (fun b => ?_) fun b => ?_
    · have hq : h q = i := (H.level p q m b).trans hp
      have f : put d i (some q) i = some q := put_at _ _ _
      refine ⟨(d, i), (put d i (some q), i), .stay,
        ⟨⟨g, good_put g hq, .inl ⟨i, p, q, e, m, b, rfl⟩⟩, rest_lands (rest_some f)⟩, ?_⟩
      show (put d i (some q) i).getD z = q
      rw [f]; rfl
    · have hq : h q < i := hp ▸ H.down p q m b
      cases i with
      | zero => exact absurd hq (Nat.not_lt_zero _)
      | succ i =>
        have g₂ : Good h (aim h z i d q) := good_put (clear_good H g) rfl
        have far : ∀ k, i < k → aim h z i d q k = d k := by
          intro k hk
          show put _ _ _ k = _
          rw [put_off _ _ (by omega), clear_high hk]
        have l : Low move h (i + 1) d (aim h z i d q) := by
          have y := low_symm (to_clear H i _ g₂)
          rw [clear_same far] at y
          exact (to_clear H i d g).trans y
        obtain ⟨e₂, s⟩ := low_quiet (z := z) l e
        have mid : ∀ k, h q < k → k < i + 1 → aim h z i d q k = none := by
          intro k x y
          show put _ _ _ k = none
          rw [put_off _ _ (by omega)]
          show (if k = 0 then some z else if k ≤ i then none else _) = none
          rw [if_neg (by omega), if_pos (by omega)]
        have end' : put (aim h z i d q) (i + 1) none (h q) = some q := by
          rw [put_off _ _ (by omega)]
          exact put_at _ _ _
        refine ⟨_, (put (aim h z i d q) (i + 1) none, h q), s,
          ⟨⟨g₂, good_open g₂ (Nat.succ_pos _), .inr (.inl ⟨i + 1, p, q, e₂, m, b, put_at _ _ _,
            mid, rfl⟩)⟩, Nat.le_of_lt hq, rest_some end', ?_⟩, ?_⟩
        · intro k x y
          show put _ _ _ k = none
          refine Classical.byCases (p := k = i + 1) (fun f => by rw [f, put_at]) fun f => ?_
          rw [put_off _ _ f]
          exact mid k x (by have y : k ≤ i + 1 := y; omega)
        · show (put (aim h z i d q) (i + 1) none (h q)).getD z = q
          rw [end']; rfl
  have begins : look z (d₀, h start) = start := by
    show (d₀ (h start)).getD z = start
    rw [at₀]; rfl
  refine ⟨d₀, rest_some at₀, begins, ?_, ?_, lost⟩
  · intro p
    have w := all p
    induction w with
    | stay => exact ⟨_, .stay, begins⟩
    | more _ m ih =>
      obtain ⟨s, ps, e⟩ := ih
      subst e
      obtain ⟨t, u, a, b, c⟩ := lost s _ ps m
      exact ⟨u, .more (ps.trans a.play) b, c⟩
  · intro ⟨d, i⟩ ⟨e, j⟩ ps st
    obtain ⟨g, p, at'⟩ := keep _ ps
    have at' : d i = some p := at'
    obtain ⟨⟨_, ge, t⟩, land⟩ := st
    have land : Lands gap e i j := land
    have rd : look z (d, i) = p := by show (d i).getD z = p; rw [at']; rfl
    have still : ∀ x, e i = some x → look z (e, j) = x := by
      intro x hx
      have := lands_rest land (rest_some hx)
      subst this
      show (e j).getD z = x
      rw [hx]; rfl
    have stays : e i = d i → look z (e, j) = look z (d, i) := by
      intro f
      rw [rd]
      exact still p (f.trans at')
    rcases t with ⟨k, x, y, a, b, c, ee⟩ | ⟨k, x, y, a, b, c, l, m, ee⟩ | ⟨k, x, y, a, b, c, l, m, ee⟩
    · have ee : e = put d k (some y) := ee
      refine Classical.byCases (p := i = k) (fun f => ?_) fun f => .inl (stays ?_)
      · subst f
        have a : d i = some x := a
        rw [at'] at a
        cases a
        rw [rd, still y (by rw [ee, put_at])]
        exact .inr b
      · rw [ee, put_off _ _ f]
    · have ee : e = put d k none := ee
      have l : d (h y) = some y := l
      have m : ∀ n, h y < n → n < k → d n = none := m
      refine Classical.byCases (p := i = k) (fun f => ?_) fun f => .inl (stays ?_)
      · subst f
        have a : d i = some x := a
        have hx := g.1 i x a
        have hy : h y < i := hx ▸ H.down x y b c
        have ey : e (h y) = some y := by rw [ee, put_off _ _ (by omega)]; exact l
        rw [at'] at a
        cases a
        have jy : j = h y := by
          refine Classical.byContradiction fun ne => ?_
          refine Classical.byCases (p := j < h y) (fun lt => ?_) fun ge' => ?_
          · have o : e (h y) = none := land.2.2 (h y) lt (Nat.le_of_lt hy)
            rw [ey] at o
            exact Option.noConfusion o
          · have ji := land.1
            obtain ⟨v, hv⟩ := some_of_rest ge land.2.1
            rw [ee] at hv
            refine Classical.byCases (p := j = i) (fun f => ?_) fun f => ?_
            · rw [f, put_at] at hv
              exact Option.noConfusion hv
            · rw [put_off _ _ f, m j (by omega) (by omega)] at hv
              exact Option.noConfusion hv
        have re : look z (e, j) = y := by
          show (e j).getD z = y
          rw [jy, ey]; rfl
        rw [rd, re]
        exact .inr b
      · rw [ee, put_off _ _ f]
    · have ee : d = put e k none := ee
      refine .inl (stays ?_)
      have f : i ≠ k := by
        intro f
        rw [ee, f, put_at] at at'
        exact Option.noConfusion at'
      rw [ee, put_off _ _ f]

end Dials

/-! ### The theorem -/

section Main

variable {P : Type} {move : P → P → Prop}

/-- The greatest number with a property, if the property is bounded. -/
theorem greatest {p : Nat → Prop} : ∀ N, (∀ n, p n → n ≤ N) → (∃ n, p n) →
    ∃ n, p n ∧ ∀ m, p m → m ≤ n
  | 0, b, ⟨n, hn⟩ => ⟨n, hn, fun m hm => Nat.le_trans (b m hm) (Nat.zero_le _)⟩
  | N + 1, b, ex => by
    refine Classical.byCases (p := p (N + 1)) (fun h => ⟨N + 1, h, b⟩) fun h => ?_
    refine greatest N (fun n hn => ?_) ex
    have := b n hn
    refine Classical.byContradiction fun c => h ?_
    have : n = N + 1 := by omega
    exact this ▸ hn

theorem ways_exit {p q : P} {n : Nat} (w : Ways move p n q) :
    0 < n → ∃ p' r, Ways move p 0 p' ∧ move p' r ∧ ¬ move r p' := by
  induction w with
  | stay => exact fun h => absurd h (Nat.lt_irrefl _)
  | both _ _ _ ih => exact ih
  | @one n q r w a b ih =>
    intro _
    cases n with
    | zero => exact ⟨q, r, w, a, b⟩
    | succ n => exact ih (Nat.succ_pos _)

/-- Heights exist when the one-way moves in a play are bounded and there is a common end. -/
theorem heights {start z : P} {N : Nat} (all : ∀ p, Play move start p)
    (bound : ∀ n q, Ways move start n q → n ≤ N) (common : ∀ p, Play move p z) :
    ∃ h, Heights move h z ∧ h start ≤ N := by
  have ex : ∀ p, ∃ n, (∃ q, Ways move p n q) ∧ ∀ m, (∃ q, Ways move p m q) → m ≤ n := by
    intro p
    obtain ⟨k, w⟩ := ways_of_play (all p)
    refine greatest N (fun n ⟨q, v⟩ => ?_) ⟨0, p, .stay⟩
    have := bound _ q (w.trans v)
    omega
  refine ⟨fun p => Classical.choose (ex p), ?_, ?_⟩
  · have has : ∀ p, ∃ q, Ways move p (Classical.choose (ex p)) q :=
      fun p => (Classical.choose_spec (ex p)).1
    have most : ∀ p n q, Ways move p n q → n ≤ Classical.choose (ex p) :=
      fun p n q w => (Classical.choose_spec (ex p)).2 n ⟨q, w⟩
    have floor : Classical.choose (ex z) = 0 := by
      refine Classical.byContradiction fun c => ?_
      obtain ⟨_, w⟩ := has z
      obtain ⟨p, q, _, a, b⟩ := ways_exit w (by omega)
      -- the class of z has no exit, for after it one could come back to z
      obtain ⟨zq, wq⟩ := has z
      obtain ⟨k, back⟩ := ways_of_play (common q)
      obtain ⟨p, q', v, a', b'⟩ := ways_exit wq (by omega)
      obtain ⟨k', back'⟩ := ways_of_play (common q')
      have long := ((Ways.one v a' b').trans back').trans wq
      have := most z _ _ long
      omega
    refine ⟨?_, ?_, ?_, ?_, floor⟩
    · intro p q a b
      obtain ⟨x, wp⟩ := has p
      obtain ⟨y, wq⟩ := has q
      have i := most p _ _ ((Ways.both .stay a b).trans wq)
      have j := most q _ _ ((Ways.both .stay b a).trans wp)
      show Classical.choose (ex q) = Classical.choose (ex p)
      omega
    · intro p q a b
      obtain ⟨y, wq⟩ := has q
      have i := most p _ _ ((Ways.one .stay a b).trans wq)
      show Classical.choose (ex q) < Classical.choose (ex p)
      omega
    · intro p hp
      obtain ⟨y, w⟩ := has p
      exact ways_exit w hp
    · intro p hp
      obtain ⟨k, w⟩ := ways_of_play (common p)
      have hp : Classical.choose (ex p) = 0 := hp
      have := most p _ _ w
      have k0 : k = 0 := by omega
      exact k0 ▸ w
  · obtain ⟨q, w⟩ := (Classical.choose_spec (ex start)).1
    exact bound _ q w

/-- **What a reversible machine with one falling marble can be.** Let every position of the
puzzle be reachable from the start. A reversible machine with a marble that it does not feel and
that has at most `H` drops ahead plays the puzzle if and only if no play has more than `H` one-way
moves and some position can be reached from every position. -/
theorem marble_iff {start : P} (all : ∀ p, Play move start p) (H : Nat) :
    (∃ (V : Type) (adj : V → V → Prop) (hole : Nat → V → Prop) (read : V × Nat → P)
        (s₀ : V × Nat), (∀ u v, adj u v → adj v u) ∧ Rest hole s₀.2 s₀.1 ∧ s₀.2 ≤ H ∧
        Plays move start (Step adj hole) read s₀) ↔
      (∀ n q, Ways move start n q → n ≤ H) ∧ ∃ z, ∀ p, Play move p z := by
  constructor
  · intro ⟨V, adj, hole, read, s₀, sym, r₀, le, M⟩
    refine ⟨fun n q w => ?_, one_end sym M⟩
    obtain ⟨t, _, _, c⟩ := ways_cost sym M r₀ w
    omega
  · intro ⟨bound, z, common⟩
    obtain ⟨h, hh, le⟩ := heights all bound common
    obtain ⟨d, r, M⟩ := dials_play hh all
    exact ⟨_, Turn move h, gap, look z, (d, h start), turn_symm, r, le, M⟩

end Main

end Cascade

#print axioms Cascade.marble_iff
#print axioms Cascade.exact_counts
#print axioms Cascade.meeting
#print axioms Cascade.marble_out
