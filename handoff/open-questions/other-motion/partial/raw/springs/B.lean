-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### One hand can't load a spring -/

namespace Kit

variable {K : Kit P}

/-- Some sprung plate is in and nothing but a hand can keep it there. -/
def Ready (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) : Prop := ∃ i, K.Free c f i

open Classical in
/-- The load. It is the number of sprung plates that are in. One of them is not counted if some
sprung plate is free to jump. -/
noncomputable def load (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) : Nat :=
  count K.springs f - if K.Ready c f then 1 else 0

theorem load_le (c : K.Base) (f : Fin K.springs → Bool) : K.load c f ≤ K.springs := by
  have := count_le _ f
  unfold load
  omega

theorem load_ready {c : K.Base} {f : Fin K.springs → Bool} (r : K.Ready c f) :
    K.load c f + 1 = count K.springs f := by
  obtain ⟨i, hi⟩ := r
  have := count_off hi.1
  unfold load
  rw [if_pos ⟨i, hi⟩]
  omega

theorem load_rest {c : K.Base} {f : Fin K.springs → Bool} (r : ¬ K.Ready c f) :
    K.load c f = count K.springs f := by
  unfold load
  rw [if_neg r]
  rfl

theorem load_most (c : K.Base) (f : Fin K.springs → Bool) : K.load c f ≤ count K.springs f :=
  Nat.sub_le _ _

theorem held_empty {a : K.State 1} (h : count K.springs a.held + 1 ≤ 1) : ¬ ∃ i, a.held i = true :=
  fun ⟨i, hi⟩ => by
    have := count_zero (f := a.held) (by omega) i
    rw [this] at hi
    exact absurd hi (by decide)

/-- A plate that comes out loses load, or nothing is ready to jump afterwards. Then one hand can push
the plate in again. -/
theorem out_back {a b : K.State 1} {i : Fin K.springs} (fi : a.pushed i = true)
    (hb : b.pushed = put a.pushed i false) (base : b.base = a.base) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed ∧
    (K.load b.base b.pushed = K.load a.base a.pushed → ∃ b' a' : K.State 1, K.Step 1 b' a' ∧
      b'.base = b.base ∧ b'.pushed = b.pushed ∧ a'.base = a.base ∧ a'.pushed = a.pushed) := by
  have free : K.Ready a.base a.pushed := ⟨i, fi, by rw [← hb, ← base]; exact b.ok⟩
  have l := load_ready free
  have c := count_off fi
  rw [← hb] at c
  have m := load_most b.base b.pushed
  refine ⟨by omega, fun e => ?_⟩
  have rest : ¬ K.Ready b.base b.pushed := fun r => by
    have := load_ready r
    omega
  have few : count K.springs (put (none_on K.springs) i true) ≤ 1 := by
    rw [count_on _ _ _ rfl, count_none]
    exact Nat.le_refl _
  refine ⟨⟨b.base, b.pushed, _, b.ok, few⟩, ⟨a.base, a.pushed, _, a.ok, few⟩,
    .push i (fun j _ r => rest ⟨j, r⟩) (put_same _ _ _) ?_ base.symm rfl, rfl, rfl, rfl, rfl⟩
  show a.pushed = put b.pushed i (!b.pushed i)
  rw [hb, put_same, put_put]
  show a.pushed = put a.pushed i true
  rw [← fi, put_self]

/-- **One hand never adds load.** A step that keeps the load can be taken back. -/
theorem load_step (solid : K.Solid) {a b : K.State 1} (s : K.Step 1 a b) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed ∧
    (K.load b.base b.pushed = K.load a.base a.pushed →
      (b.base = a.base ∧ b.pushed = a.pushed) ∨ ∃ b' a' : K.State 1, K.Step 1 b' a' ∧
      b'.base = b.base ∧ b'.pushed = b.pushed ∧ a'.base = a.base ∧ a'.pushed = a.pushed) := by
  cases s with
  | jump i _ h1 h2 h3 _ =>
    have := out_back h1 h2 h3
    exact ⟨this.1, fun e => .inr (this.2 e)⟩
  | grip i _ _ _ h2 h3 => rw [h2, h3]; exact ⟨Nat.le_refl _, fun _ => .inl ⟨rfl, rfl⟩⟩
  | release _ _ h2 h3 => rw [h2, h3]; exact ⟨Nat.le_refl _, fun _ => .inl ⟨rfl, rfl⟩⟩
  | push i calm hi h1 h2 _ =>
    cases e : a.pushed i with
    | true =>
      rw [e] at h1
      have := out_back e h1 h2
      exact ⟨this.1, fun e => .inr (this.2 e)⟩
    | false =>
      rw [e] at h1
      have h1 : b.pushed = put a.pushed i true := h1
      have rest : ¬ K.Ready a.base a.pushed := by
        rintro ⟨j, hj⟩
        cases c : a.held j with
        | false => exact calm j c hj
        | true =>
          have := count_one a.few hi c
          rw [← this] at hj
          rw [hj.1] at e
          exact absurd e (by decide)
      have back : a.pushed = put b.pushed i false := by rw [h1, put_back e]
      have on : b.pushed i = true := by rw [h1, put_same]
      have free : K.Ready b.base b.pushed := ⟨i, on, by rw [← back, h2]; exact a.ok⟩
      have l := load_ready free
      have l' := load_rest rest
      have c := count_on _ _ _ e
      rw [← h1] at c
      refine ⟨by omega, fun _ => .inr ?_⟩
      have few : count K.springs (none_on K.springs) ≤ 1 := by rw [count_none]; omega
      exact ⟨⟨b.base, b.pushed, _, b.ok, few⟩, ⟨a.base, a.pushed, _, a.ok, few⟩,
        .jump i rfl on back h2.symm rfl, rfl, rfl, rfl, rfl⟩
  | slide calm free h1 h2 h3 =>
    have no := held_empty free
    have rest : ¬ K.Ready a.base a.pushed := by
      rintro ⟨j, hj⟩
      cases c : a.held j with
      | false => exact calm j c hj
      | true => exact no ⟨j, c⟩
    have l := load_rest rest
    have m := load_most b.base b.pushed
    have c : count K.springs b.pushed = count K.springs a.pushed := by rw [h2]
    refine ⟨by omega, fun e => .inr ?_⟩
    have rest' : ¬ K.Ready b.base b.pushed := fun r => by
      have := load_ready r
      omega
    exact ⟨b, a, .slide (fun j _ r => rest' ⟨j, r⟩) (by rw [h3]; exact free) (solid _ _ h1) h2.symm
      h3.symm, rfl, rfl, rfl, rfl⟩

theorem load_play (solid : K.Solid) {a b : K.State 1} {k : Nat} (p : (K.mech 1).Play a k b) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed := by
  induction p with
  | stay => exact Nat.le_refl _
  | still _ s _ ih => exact Nat.le_trans (load_step solid s).1 ih
  | turn _ s _ ih => exact Nat.le_trans (load_step solid s).1 ih

end Kit

/-- The least number that occurs. -/
theorem least {S : Nat → Prop} (h : ∃ n, S n) : ∃ n, S n ∧ ∀ m, S m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ S m
    · obtain ⟨m, lt, hm⟩ := c
      exact ih m lt hm
    · refine ⟨n, hn, fun m hm => ?_⟩
      exact Nat.le_of_not_lt fun lt => c ⟨m, lt, hm⟩

/-- A solution in which exactly `k` moves can't be taken back by one move. -/
inductive Falls (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Falls Z p 0 p
  | level {k q r} : Falls Z p k q → Z.move q r → Z.move r q → Falls Z p k r
  | fall {k q r} : Falls Z p k q → Z.move q r → ¬ Z.move r q → Falls Z p (k + 1) r

/-- Every position has a level from 0 to `n`. No move goes up, and a one-way move goes down. -/
def Levels (Z : Puzzle P) (n : Nat) (level : P → Nat) : Prop :=
  (∀ p, level p ≤ n) ∧ ∀ p q, Z.move p q → level q ≤ level p ∧ (¬ Z.move q p → level q < level p)

theorem Falls.trans {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Falls Z p k q) (b : Falls Z q m r) :
    Falls Z p (k + m) r := by
  induction b with
  | stay => exact a
  | level _ x y ih => exact .level ih x y
  | fall _ x y ih => exact .fall ih x y

/-- There are such levels exactly when no solution uses more than `n` one-way moves. -/
theorem levels_iff {Z : Puzzle P} {n : Nat} :
    (∃ level, Levels Z n level) ↔ ∀ p k q, Falls Z p k q → k ≤ n := by
  constructor
  · rintro ⟨level, top, down⟩ p k q f
    have : level q + k ≤ level p := by
      induction f with
      | stay => exact Nat.le_refl _
      | level _ x _ ih => have := (down _ _ x).1; omega
      | fall _ x y ih => have := (down _ _ x).2 y; omega
    have := top p
    omega
  · intro short
    -- The level of `p` is the largest number of one-way moves in a solution from `p`.
    have most : ∀ p, ∃ l, l ≤ n ∧ (∃ q, Falls Z p l q) ∧ ∀ k q, Falls Z p k q → k ≤ l := by
      intro p
      obtain ⟨d, ⟨le, q, hq⟩, least⟩ := least (S := fun d => d ≤ n ∧ ∃ q, Falls Z p (n - d) q)
        ⟨n, Nat.le_refl _, p, by rw [Nat.sub_self]; exact .stay⟩
      refine ⟨n - d, Nat.sub_le _ _, ⟨q, hq⟩, fun k r f => ?_⟩
      have kn := short _ _ _ f
      have := least (n - k) ⟨Nat.sub_le _ _, r, by rw [Nat.sub_sub_self kn]; exact f⟩
      omega
    refine ⟨fun p => (most p).choose, fun p => (most p).choose_spec.1, fun p q m => ?_⟩
    obtain ⟨r, f⟩ := (most q).choose_spec.2.1
    have up := (most p).choose_spec.2.2
    show (most q).choose ≤ (most p).choose ∧ (_ → (most q).choose < (most p).choose)
    refine ⟨?_, fun no => ?_⟩
    · by_cases b : Z.move q p
      · have := up _ _ ((Falls.stay.level m b).trans f)
        simpa using this
      · have := up _ _ ((Falls.stay.fall m b).trans f)
        omega
    · have := up _ _ ((Falls.stay.fall m no).trans f)
      omega

/-- **One hand runs out of springs.** If a player with one hand plays the puzzle `Z` on a box without
a latch, then no solution of `Z` uses more one-way moves than there are sprung plates. -/
theorem one_hand_falls {K : Kit P} (solid : K.Solid) {Z : Puzzle P} (is : (K.mech 1).Is Z) :
    ∃ level, Levels Z K.springs level := by
  have low : ∀ p, ∃ l, (∃ a : K.State 1, (K.mech 1).look a = p ∧ K.load a.base a.pushed = l) ∧
      ∀ m, (∃ a : K.State 1, (K.mech 1).look a = p ∧ K.load a.base a.pushed = m) → l ≤ m :=
    fun p => by
      obtain ⟨a, e⟩ := is.shows p
      exact least (S := fun l => ∃ a : K.State 1, (K.mech 1).look a = p ∧
        K.load a.base a.pushed = l) ⟨_, a, e, rfl⟩
  refine ⟨fun p => (low p).choose, fun p => ?_, fun p q m => ?_⟩
  · obtain ⟨a, _, e⟩ := (low p).choose_spec.1
    show (low p).choose ≤ _
    rw [← e]
    exact Kit.load_le _ _
  · obtain ⟨a, ea, la⟩ := (low p).choose_spec.1
    have m' : Z.move ((K.mech 1).look a) q := ea ▸ m
    obtain ⟨b, play, eb⟩ := (is.same a 1 q).2 (.move .stay m')
    have ab := Kit.load_play solid play
    have qb := (low q).choose_spec.2 _ ⟨b, eb, rfl⟩
    refine ⟨by show (low q).choose ≤ (low p).choose; omega, fun no => ?_⟩
    apply Classical.byContradiction
    intro nlt
    have nlt : ¬ (low q).choose < (low p).choose := nlt
    have same : K.load b.base b.pushed = K.load a.base a.pushed := by omega
    -- So the load stays the same all the time, and the visible step can be taken back.
    have key : ∀ {k : Nat} {b : K.State 1}, (K.mech 1).Play a k b →
        K.load b.base b.pushed = K.load a.base a.pushed →
        (k = 0 → (K.mech 1).look b = (K.mech 1).look a) ∧
        (k = 1 → Z.move ((K.mech 1).look b) ((K.mech 1).look a)) := by
      intro k b play
      induction play with
      | stay => exact fun _ => ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
      | @still k b c p s e ih =>
        intro same
        have l1 := (Kit.load_step solid s).1
        have l2 := Kit.load_play solid p
        have := ih (by omega)
        rw [e]
        exact this
      | @turn k b c p s e ih =>
        intro same
        have l1 := Kit.load_step solid s
        have l2 := Kit.load_play solid p
        have := ih (by omega)
        refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => ?_⟩
        rw [← this.1 (Nat.succ.inj h)]
        have look : ∀ {x y : K.State 1}, x.base = y.base → x.pushed = y.pushed →
            (K.mech 1).look x = (K.mech 1).look y := fun {x y} h1 h2 => by
          show K.look x.base x.pushed = K.look y.base y.pushed
          rw [h1, h2]
        rcases l1.2 (by omega) with ⟨h1, h2⟩ | ⟨b', a', s', h1, h2, h3, h4⟩
        · exact absurd (look h1 h2) e
        · rw [← look h1 h2, ← look h3 h4]
          refine step_move is s' ?_
          rw [look h1 h2, look h3 h4]
          exact fun h => e h.symm
    have r := (key play same).2 rfl
    rw [eb, ea] at r
    exact no r
