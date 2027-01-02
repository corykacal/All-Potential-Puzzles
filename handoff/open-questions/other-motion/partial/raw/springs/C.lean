-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.


/-! ### Playing with hands and springs -/

namespace Kit

variable {K : Kit P} {h : Nat}

/-- The springs are not seen. -/
def Blind (K : Kit P) : Prop := ∀ c f g, K.look c f = K.look c g

/-- All that can jump jumps, and the hands stay where they are. -/
theorem jumps (blind : K.Blind) : ∀ (m : Nat) (a : K.State h), count K.springs a.pushed ≤ m →
    ∃ b : K.State h, (K.mech h).Play a 0 b ∧ b.base = a.base ∧ b.held = a.held ∧ K.Calm b := by
  intro m
  induction m with
  | zero =>
    intro a z
    refine ⟨a, .stay, rfl, rfl, fun i _ r => ?_⟩
    have := count_zero (Nat.le_zero.1 z) i
    rw [r.1] at this
    exact absurd this (by decide)
  | succ m ih =>
    intro a le
    by_cases c : K.Calm a
    · exact ⟨a, .stay, rfl, rfl, c⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 c
      obtain ⟨no, hi⟩ := Classical.not_imp.1 hi
      have r := Classical.not_not.1 hi
      have := count_off r.1
      obtain ⟨b, p, e1, e2, e3⟩ := ih ⟨a.base, _, a.held, r.2, a.few⟩
        (show count K.springs (put a.pushed i false) ≤ m by omega)
      refine ⟨b, ?_, e1, e2, e3⟩
      have s : (K.mech h).step a ⟨a.base, _, a.held, r.2, a.few⟩ := .jump i no r.1 rfl rfl rfl
      exact (Mech.Play.still .stay s (blind _ _ _)).trans p

/-- **The box comes to rest.** All hands let go and everything jumps that can jump. -/
theorem rests (blind : K.Blind) (a : K.State h) :
    ∃ b : K.State h, (K.mech h).Play a 0 b ∧ b.base = a.base ∧ b.held = none_on K.springs ∧
      K.Calm b := by
  obtain ⟨b, p, e, _, calm⟩ := jumps blind _ a (Nat.le_refl _)
  have few : count K.springs (none_on K.springs) ≤ h := by rw [count_none]; omega
  let c : K.State h := ⟨b.base, b.pushed, _, b.ok, few⟩
  have s : (K.mech h).step b c := .release calm (fun i x => absurd x (by simp [c, none_on])) rfl rfl
  obtain ⟨d, q, e', f, calm'⟩ := jumps blind _ c (Nat.le_refl _)
  exact ⟨d, (p.still s (blind _ _ _)).trans q, e'.trans e, f, calm'⟩

/-- With nothing held, a plate that is in is kept in by solid parts. -/
theorem caught {a : K.State h} (calm : K.Calm a) (no : a.held = none_on K.springs)
    {i : Fin K.springs} (hi : a.pushed i = true) : ¬ K.fits a.base (put a.pushed i false) :=
  fun f => calm i (by rw [no]; rfl) ⟨hi, f⟩

theorem eq_state {a b : K.State h} (x : a.base = b.base) (y : a.pushed = b.pushed)
    (z : a.held = b.held) : a = b := by
  cases a; cases b; cases x; cases y; cases z; rfl

/-- When all plates that are in are held, nothing jumps. -/
theorem calm_upto {c : K.Base} {k : Nat} {ok} {few} :
    K.Calm (⟨c, upto _ k, upto _ k, ok, few⟩ : K.State h) := fun i x r => by
  have x : upto K.springs k i = false := x
  have y : upto K.springs k i = true := r.1
  rw [y] at x
  exact absurd x (by decide)

/-- **Holding with many hands.** Where the solids allow everything, the hands push in one plate after
the other and hold it. -/
theorem press (blind : K.Blind) {c : K.Base} (fits : ∀ f, K.fits c f) :
    ∀ k (n : k ≤ K.springs) (le : k ≤ h),
      (K.mech h).Play (⟨c, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ : K.State h) 0
        (⟨c, upto _ k, upto _ k, fits _, by rw [count_upto n]; exact le⟩ : K.State h) := by
  intro k
  induction k with
  | zero =>
    intro n le
    have e : (⟨c, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ : K.State h) =
        ⟨c, upto _ 0, upto _ 0, fits _, by rw [count_upto n]; exact le⟩ :=
      eq_state rfl (upto_zero _).symm (upto_zero _).symm
    rw [e]
    exact .stay
  | succ k ih =>
    intro n le
    have p := ih (by omega) (by omega)
    have off : upto K.springs k ⟨k, n⟩ = false := decide_eq_false (Nat.lt_irrefl k)
    let b : K.State h := ⟨c, upto _ k, upto _ (k + 1), fits _, by rw [count_upto n]; exact le⟩
    have s : K.Step h ⟨c, upto _ k, upto _ k, fits _, by rw [count_upto (by omega)]; omega⟩ b :=
      .grip ⟨k, n⟩ calm_upto off (upto_succ n) rfl rfl
    refine (p.still s rfl).still (.push ⟨k, n⟩ (fun i x r => ?_)
      (upto_on.2 (Nat.lt_succ_self k)) ?_ rfl rfl) (blind _ _ _)
    · have x : upto K.springs (k + 1) i = false := x
      have y : upto K.springs k i = true := r.1
      have : upto K.springs (k + 1) i = true := upto_on.2 (by have := upto_on.1 y; omega)
      rw [this] at x
      exact absurd x (by decide)
    · show upto K.springs (k + 1) = put (upto K.springs k) ⟨k, n⟩ (!upto K.springs k ⟨k, n⟩)
      rw [off]
      exact upto_succ n

/-- At rest where the solids allow everything, all sprung plates are out. -/
theorem rest_out {a : K.State h} (calm : K.Calm a) (no : a.held = none_on K.springs)
    (fits : ∀ f, K.fits a.base f) : a.pushed = none_on K.springs := by
  funext i
  cases e : a.pushed i with
  | false => rfl
  | true => exact absurd (fits _) (caught calm no e)

/-- From every state the first `k` plates can be pushed in and held, if the solids allow
everything. -/
theorem press_all (blind : K.Blind) (a : K.State h) (fits : ∀ f, K.fits a.base f) {k : Nat}
    (n : k ≤ K.springs) (le : k ≤ h) :
    (K.mech h).Play a 0 (⟨a.base, upto _ k, upto _ k, fits _, by rw [count_upto n]; exact le⟩ :
      K.State h) := by
  obtain ⟨b, p, e, no, calm⟩ := rests blind a
  have out := rest_out calm no (by rw [e]; exact fits)
  have same : b = ⟨a.base, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ :=
    eq_state e out no
  rw [same] at p
  exact p.trans (press blind fits k n le)

end Kit

/-! ### One hand: the puzzle with levels -/

/-- The box for one hand. A position of level `l` keeps the first `l` sprung plates in. -/
def steps (Z : Puzzle P) (n : Nat) (level : P → Nat) : Kit P where
  Base := P
  slide p q := Z.move p q ∨ Z.move q p
  springs := n
  fits p f := ∀ i, i.val < level p → f i = true
  look p _ := p

theorem steps_solid (Z : Puzzle P) (n : Nat) (level : P → Nat) : (steps Z n level).Solid :=
  fun _ _ h => h.symm

theorem steps_is {Z : Puzzle P} {n : Nat} {level : P → Nat} (l : Levels Z n level) :
    ((steps Z n level).mech 1).Is Z := by
  have blind : (steps Z n level).Blind := fun _ _ _ => rfl
  refine is_of (fun p => ⟨⟨p, fun _ => true, none_on _, fun _ _ => rfl,
    by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_
  · intro a b s ne
    cases s with
    | jump i _ _ _ h _ => exact absurd h ne
    | grip i _ _ _ h _ => exact absurd h ne
    | release _ _ h _ => exact absurd h ne
    | push i _ _ _ h _ => exact absurd h ne
    | slide calm free h1 h2 h3 =>
      rcases h1 with m | m
      · exact m
      · apply Classical.byContradiction
        intro no
        have lt : level a.base < level b.base := (l.2 _ _ m).2 no
        have top : level b.base ≤ n := l.1 b.base
        have small : level a.base < n := by omega
        have hi := b.ok ⟨level a.base, small⟩ lt
        rw [h2] at hi
        refine calm ⟨level a.base, small⟩ (count_zero (by omega) _) ⟨hi, fun j hj => ?_⟩
        rw [put_other _ _ fun e => by rw [e] at hj; exact Nat.lt_irrefl _ hj]
        exact a.ok j hj
  · intro a q m
    obtain ⟨b, p, e, no, calm⟩ := Kit.rests blind a
    have m' : Z.move b.base q := by rw [e]; exact m
    let c : (steps Z n level).State 1 := ⟨q, b.pushed, b.held, fun i hi =>
      b.ok i (Nat.lt_of_lt_of_le hi (l.2 _ _ m').1), b.few⟩
    have s : ((steps Z n level).mech 1).step b c :=
      .slide calm (by rw [no, count_none]; exact Nat.le_refl _) (.inl m') rfl rfl
    refine ⟨c, p.turn s (fun x => ?_), rfl⟩
    have x : q = b.base := x
    rw [← x] at m'
    exact Z.changes _ m'

/-- **The puzzles for one hand.** A player with one hand can play the puzzle `Z` on some box with `n`
touchable sprung plates and no latch exactly when no solution of `Z` uses more than `n` one-way
moves. -/
theorem one_hand (Z : Puzzle P) (n : Nat) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech 1).Is Z) ↔ ∀ p k q, Falls Z p k q → k ≤ n := by
  rw [← levels_iff]
  constructor
  · rintro ⟨K, solid, rfl, is⟩
    exact one_hand_falls solid is
  · rintro ⟨level, l⟩
    exact ⟨steps Z n level, steps_solid _ _ _, rfl, steps_is l⟩

/-! ### Fewer springs than hands -/

/-- The box for a puzzle in which every move can be reversed. Its springs do nothing. -/
def idle (Z : Puzzle P) (n : Nat) : Kit P where
  Base := P
  slide := Z.move
  springs := n
  fits _ _ := True
  look p _ := p

/-- **Fewer springs than hands.** Then exactly the puzzles can be played in which every move can be
reversed. -/
theorem few_springs (Z : Puzzle P) {n h : Nat} (lt : n < h) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z) ↔
      ∀ p q, Z.move p q → Z.move q p := by
  constructor
  · rintro ⟨K, solid, rfl, is⟩ p q
    exact enough_hands solid lt is
  · intro back
    refine ⟨idle Z n, back, rfl, is_of (fun p => ⟨⟨p, none_on _, none_on _, trivial,
      by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_⟩
    · intro a b s ne
      cases s with
      | jump i _ _ _ h _ => exact absurd h ne
      | grip i _ _ _ h _ => exact absurd h ne
      | release _ _ h _ => exact absurd h ne
      | push i _ _ _ h _ => exact absurd h ne
      | slide _ _ h1 _ _ => exact h1
    · intro a q m
      obtain ⟨b, p, e, no, calm⟩ := Kit.rests (K := idle Z n) (fun _ _ _ => rfl) a
      have m' : Z.move b.base q := by rw [e]; exact m
      let c : (idle Z n).State h := ⟨q, b.pushed, b.held, trivial, b.few⟩
      have s : ((idle Z n).mech h).step b c :=
        .slide calm (by rw [no, count_none]; omega) m' rfl rfl
      refine ⟨c, p.turn s (fun x => ?_), rfl⟩
      have x : q = b.base := x
      rw [← x] at m'
      exact Z.changes _ m'

/-! ### At least as many springs as hands -/

/-- An arrangement of the box for several hands. `(p, none)` shows `p`. `(p, some (q, k))` also
shows `p`. It is on the way to `q`, and the first `k` springs are caught. -/
abbrev Way (P : Type) (n : Nat) := P × Option (P × Fin (n + 1))

/-- The slides. First choose a way, then load one spring after the other, then pass. When the box has
passed, all springs are free and jump out. -/
inductive Hop (Z : Puzzle P) (n : Nat) : Way P n → Way P n → Prop
  | enter {p q} (k : Fin (n + 1)) : k.val = 0 → Hop Z n (p, none) (p, some (q, k))
  | load {p q} (k m : Fin (n + 1)) : m.val = k.val + 1 → Hop Z n (p, some (q, k)) (p, some (q, m))
  | pass {p q} (k : Fin (n + 1)) : k.val = n → Z.move p q → Hop Z n (p, some (q, k)) (q, none)

/-- How many springs an arrangement keeps in. -/
def needs {n : Nat} : Way P n → Nat
  | (_, none) => 0
  | (_, some (_, k)) => k.val

/-- The box for several hands. -/
def loads (Z : Puzzle P) (n : Nat) : Kit P where
  Base := Way P n
  slide c d := Hop Z n c d ∨ Hop Z n d c
  springs := n
  fits c f := ∀ i, i.val < needs c → f i = true
  look c _ := c.1

section loads

variable {Z : Puzzle P} {n h : Nat}

theorem loads_solid : (loads Z n).Solid := fun _ _ h => h.symm

theorem loads_blind : (loads Z n).Blind := fun _ _ _ => rfl

/-- At rest exactly the springs are in that the arrangement needs. -/
theorem loads_rest {a : (loads Z n).State h} (calm : (loads Z n).Calm a)
    (no : a.held = none_on n) : a.pushed = upto n (needs a.base) := by
  funext i
  by_cases c : i.val < needs a.base
  · rw [a.ok i c]
    exact (upto_on.2 c).symm
  · have off : upto n (needs a.base) i = false := decide_eq_false c
    rw [off]
    cases e : a.pushed i with
    | false => rfl
    | true =>
      refine absurd (fun j hj => ?_) (Kit.caught calm no e)
      rw [put_other _ _ fun x => by rw [x] at hj; exact c hj]
      exact a.ok j hj

/-- The box at rest in the arrangement `c`. -/
def still (c : Way P n) : (loads Z n).State h :=
  ⟨c, upto n (needs c), none_on n, fun _ hi => upto_on.2 hi, by
    show count n (none_on n) ≤ h
    rw [count_none]; exact Nat.zero_le _⟩

theorem still_calm (c : Way P n) : (loads Z n).Calm (still c : (loads Z n).State h) := by
  intro i _ r
  have a := r.2 i (upto_on.1 r.1)
  rw [put_same] at a
  exact absurd a (by decide)

theorem to_still (a : (loads Z n).State h) :
    ((loads Z n).mech h).Play a 0 (still a.base : (loads Z n).State h) := by
  obtain ⟨b, p, e, no, calm⟩ := Kit.rests loads_blind a
  have : b = (still a.base : (loads Z n).State h) := by
    refine Kit.eq_state e ?_ no
    rw [loads_rest calm no, e]
    rfl
  rwa [this] at p

/-- A slide that needs no further spring is made with one hand. -/
theorem go_down (one : 1 ≤ h) {c d : Way P n} (s : (loads Z n).slide c d) (le : needs d ≤ needs c)
    (same : d.1 = c.1) :
    ((loads Z n).mech h).Play (still c : (loads Z n).State h) 0
      (still d : (loads Z n).State h) := by
  let b : (loads Z n).State h := ⟨d, upto n (needs c), none_on n,
    fun _ hi => upto_on.2 (Nat.lt_of_lt_of_le hi le), by
      show count n (none_on n) ≤ h
      rw [count_none]; exact Nat.zero_le _⟩
  have s : ((loads Z n).mech h).step (still c : (loads Z n).State h) b :=
    .slide (still_calm c) (by show count n (none_on n) + 1 ≤ h; rw [count_none]; exact one) s rfl rfl
  exact (Mech.Play.still .stay s same).trans (to_still b)

/-- Two hands load one more spring. One hand pushes it in, and the other one slides the part that
catches it. -/
theorem go_up (two : 2 ≤ h) {p q : P} {k m : Fin (n + 1)} (e : m.val = k.val + 1) :
    ((loads Z n).mech h).Play (still (p, some (q, k)) : (loads Z n).State h) 0
      (still (p, some (q, m)) : (loads Z n).State h) := by
  have kn : k.val < n := by have := m.isLt; omega
  let i : Fin n := ⟨k.val, kn⟩
  have few : count n (put (none_on n) i true) ≤ h := by
    rw [count_on _ _ _ rfl, count_none]; omega
  let b : (loads Z n).State h := ⟨(p, some (q, k)), upto n k.val, put (none_on n) i true,
    fun _ hi => upto_on.2 hi, few⟩
  let c : (loads Z n).State h := ⟨(p, some (q, k)), upto n m.val, put (none_on n) i true,
    fun _ (hi : _ < k.val) => upto_on.2 (by omega), few⟩
  let d : (loads Z n).State h := ⟨(p, some (q, m)), upto n m.val, put (none_on n) i true,
    fun _ hi => upto_on.2 hi, few⟩
  have off : upto n k.val i = false := decide_eq_false (Nat.lt_irrefl _)
  have on : upto n m.val = put (upto n k.val) i true := by rw [e]; exact upto_succ kn
  have s1 : ((loads Z n).mech h).step (still (p, some (q, k)) : (loads Z n).State h) b :=
    .grip i (still_calm _) rfl rfl rfl rfl
  have s2 : ((loads Z n).mech h).step b c := by
    refine .push i (fun j _ r => ?_) (put_same _ _ _) ?_ rfl rfl
    · have a := r.2 j (upto_on.1 r.1)
      rw [put_same] at a
      exact absurd a (by decide)
    · show upto n m.val = put (upto n k.val) i (!upto n k.val i)
      rw [off]; exact on
  have s3 : ((loads Z n).mech h).step c d := by
    refine .slide (fun j x r => ?_) ?_ (.inl (.load k m e)) rfl rfl
    · have ne : j ≠ i := fun y => by
        rw [y] at x
        have x : put (none_on n) i true i = false := x
        rw [put_same] at x
        exact absurd x (by decide)
      have y : j.val < m.val := upto_on.1 r.1
      have z : j.val ≠ k.val := fun z => ne (Fin.ext z)
      have a := r.2 j (show j.val < k.val by omega)
      rw [put_same] at a
      exact absurd a (by decide)
    · show count n (put (none_on n) i true) + 1 ≤ h
      rw [count_on _ _ _ rfl, count_none]; omega
  exact (((Mech.Play.still .stay s1 rfl).still s2 rfl).still s3 rfl).trans (to_still d)

/-- From everywhere the box comes back to the plain arrangement. -/
theorem go_home (one : 1 ≤ h) (p q : P) : ∀ (k : Nat) (lt : k < n + 1),
    ((loads Z n).mech h).Play (still (p, some (q, ⟨k, lt⟩)) : (loads Z n).State h) 0
      (still (p, none) : (loads Z n).State h)
  | 0, _ => go_down one (.inr (.enter _ rfl)) (Nat.le_refl _) rfl
  | k + 1, lt =>
    (go_down (c := (p, some (q, ⟨k + 1, lt⟩))) (d := (p, some (q, ⟨k, by omega⟩))) one
      (.inr (.load _ _ rfl)) (Nat.le_succ k) rfl).trans (go_home one p q k _)

theorem to_home (one : 1 ≤ h) (a : (loads Z n).State h) :
    ((loads Z n).mech h).Play a 0 (still (a.base.1, none) : (loads Z n).State h) := by
  have p := to_still a
  obtain ⟨⟨p0, o⟩, f, g, ok, few⟩ := a
  cases o with
  | none => exact p
  | some x => exact p.trans (go_home one p0 x.1 x.2.val x.2.isLt)

theorem go_load (two : 2 ≤ h) (p q : P) : ∀ (k : Nat) (lt : k < n + 1),
    ((loads Z n).mech h).Play (still (p, none) : (loads Z n).State h) 0
      (still (p, some (q, ⟨k, lt⟩)) : (loads Z n).State h)
  | 0, _ => go_down (by omega) (.inl (.enter _ rfl)) (Nat.le_refl _) rfl
  | k + 1, lt => (go_load two p q k (by omega)).trans (go_up two rfl)

/-- From every state the box can make every move of the puzzle. -/
theorem loads_go (two : 2 ≤ h) (a : (loads Z n).State h) {q : P} (m : Z.move a.base.1 q) :
    ∃ b : (loads Z n).State h, ((loads Z n).mech h).Play a 1 b ∧ b.base.1 = q := by
  let b : (loads Z n).State h := ⟨(q, none), upto n n, none_on n,
    fun i hi => absurd hi (Nat.not_lt_zero _), by
      show count n (none_on n) ≤ h
      rw [count_none]; exact Nat.zero_le _⟩
  have s : ((loads Z n).mech h).step
      (still (a.base.1, some (q, ⟨n, Nat.lt_succ_self n⟩)) : (loads Z n).State h) b :=
    .slide (still_calm _) (by show count n (none_on n) + 1 ≤ h; rw [count_none]; omega)
      (.inl (.pass _ rfl m)) rfl rfl
  refine ⟨b, ((to_home (by omega) a).trans (go_load two _ _ n _)).turn s fun e => ?_, rfl⟩
  have e : q = a.base.1 := e
  rw [← e] at m
  exact Z.changes _ m

/-- A visible step is a move of the puzzle, or a move backwards for which all springs are held. -/
theorem loads_step {a b : (loads Z n).State h} (s : (loads Z n).Step h a b)
    (ne : b.base.1 ≠ a.base.1) :
    Z.move a.base.1 b.base.1 ∨ (Z.move b.base.1 a.base.1 ∧ n + 1 ≤ h) := by
  cases s with
  | jump i _ _ _ h _ => exact absurd (by rw [h]) ne
  | grip i _ _ _ h _ => exact absurd (by rw [h]) ne
  | release _ _ h _ => exact absurd (by rw [h]) ne
  | push i _ _ _ h _ => exact absurd (by rw [h]) ne
  | slide calm free h1 h2 h3 =>
    obtain ⟨ca, fa, ga, oka, fewa⟩ := a
    obtain ⟨cb, fb, gb, okb, fewb⟩ := b
    simp only at ne h1 h2 free ⊢
    rcases h1 with s | s
    · cases s with
      | enter | load => exact absurd rfl ne
      | pass k e m => exact .inl m
    · cases s with
      | enter | load => exact absurd rfl ne
      | pass k e m =>
        refine .inr ⟨m, ?_⟩
        have all : ∀ i : Fin n, ga i = true := fun i => by
          cases c : ga i with
          | true => rfl
          | false =>
            have on := okb i (show i.val < k.val by rw [e]; exact i.isLt)
            rw [h2] at on
            exact absurd ⟨on, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (calm i c)
        have c := count_mono (f := upto n n) (g := ga) fun i _ => all i
        rw [count_upto (Nat.le_refl n)] at c
        have free : count n ga + 1 ≤ h := free
        omega

theorem loads_shows (p : P) : ∃ s, ((loads Z n).mech h).look s = p := ⟨still (p, none), rfl⟩

/-- **Springs beat hands.** With at least as many sprung plates as hands, and with two hands or more,
the box is the puzzle, one-way moves included. -/
theorem loads_is (two : 2 ≤ h) (le : h ≤ n) : ((loads Z n).mech h).Is Z :=
  is_of loads_shows
    (fun _ _ s ne => (loads_step s ne).resolve_right fun x => by have := x.2; omega)
    fun a _ m => loads_go two a m

/-- The puzzle with every move made reversible. -/
def both (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

/-- **Hands beat springs.** With more hands than sprung plates, and with two hands or more, the same
box is the puzzle with every move made reversible. -/
theorem loads_both (two : 2 ≤ h) (lt : n < h) : ((loads Z n).mech h).Is (both Z) := by
  refine is_of loads_shows (fun _ _ s ne => (loads_step s ne).imp id And.left) ?_
  intro a q m
  rcases m with m | m
  · exact loads_go two a m
  · have p := to_home (by omega) a
    have fits : ∀ f, (loads Z n).fits (a.base.1, none) f :=
      fun _ _ hi => absurd hi (Nat.not_lt_zero _)
    have p' := Kit.press_all loads_blind (still (a.base.1, none) : (loads Z n).State h) fits
      (Nat.le_refl n) (Nat.le_of_lt lt)
    let b : (loads Z n).State h := ⟨(q, some (a.base.1, ⟨n, Nat.lt_succ_self n⟩)), upto n n,
      upto n n, fun _ hi => upto_on.2 hi, by
        show count n (upto n n) ≤ h
        rw [count_upto (Nat.le_refl n)]; omega⟩
    refine ⟨b, (p.trans p').turn (.slide Kit.calm_upto ?_ (.inr (.pass _ rfl m)) rfl rfl)
      fun e => ?_, rfl⟩
    · show count n (upto n n) + 1 ≤ h
      rw [count_upto (Nat.le_refl n)]; exact lt
    · have e : q = a.base.1 := e
      have m : Z.move q a.base.1 := m
      rw [← e] at m
      exact Z.changes _ m

end loads

/-- **At least as many springs as hands.** With two hands or more every puzzle can be played then. -/
theorem enough_springs (Z : Puzzle P) {n h : Nat} (two : 2 ≤ h) (le : h ≤ n) :
    ∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z :=
  ⟨loads Z n, loads_solid, rfl, loads_is two le⟩

/-- **Hands against springs.** Which puzzles can a player with `h` hands play on a box of solids with
`n` touchable sprung plates and no latch?
* With fewer springs than hands: exactly those in which every move can be reversed.
* With one hand: exactly those in which no solution uses more than `n` one-way moves.
* With two hands or more and at least as many springs as hands: all. -/
theorem hands_and_springs (Z : Puzzle P) {n h : Nat} (one : 1 ≤ h) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z) ↔
      (∀ p q, Z.move p q → Z.move q p) ∨ (h = 1 ∧ ∀ p k q, Falls Z p k q → k ≤ n) ∨
        (2 ≤ h ∧ h ≤ n) := by
  constructor
  · intro ex
    by_cases lt : n < h
    · exact .inl ((few_springs Z lt).1 ex)
    · by_cases e : h = 1
      · subst e
        exact .inr (.inl ⟨rfl, (one_hand Z n).1 ex⟩)
      · exact .inr (.inr ⟨by omega, by omega⟩)
  · rintro (back | ⟨rfl, short⟩ | ⟨two, le⟩)
    · by_cases lt : n < h
      · exact (few_springs Z lt).2 back
      · by_cases e : h = 1
        · subst e
          refine (one_hand Z n).2 fun p k q f => ?_
          have : k = 0 := by
            induction f with
            | stay => rfl
            | level _ _ _ ih => exact ih
            | fall _ m no _ => exact absurd (back _ _ m) no
          omega
        · exact enough_springs Z (by omega) (by omega)
    · exact (one_hand Z n).2 short
    · exact enough_springs Z two le
