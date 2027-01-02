-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
When is a fixed list of parts enough to build every finite button puzzle?

A puzzle has finitely many positions and some buttons. A button leads from a position to one other
position or is blocked there. Moves may be one-way. A part has finitely many places and arrows
between them. A network is a finite collection of parts. Its rule sees all parts and the button, so
parts may look at each other in circles. One press of the network answers one press of the puzzle,
and it is blocked exactly when the press is blocked in the puzzle (`Carries`, `Carries.run`).

What is proved:

* `exact_together`. All parts may move at each press and the network has to be an exact copy. The
  list is enough exactly when one part has two places with all four steps: stay, go, come back,
  stay. This is Glushkov's theorem.
* `match_together`. All parts may move, and several arrangements may show the same position. The list
  is enough exactly when one part has a place with two different ways out that can both lead back.
  This is Letichevsky's theorem of 1961. `match_size` gives `L * (k + 2)` parts for `2 ^ k` positions.
* `exact_never`. If one part moves per press, no finite list makes exact copies.
* `match_one_at_a_time`. If one part moves per press and several arrangements may show the same
  position, the list is enough exactly when one part can leave a place and come back to it.
* `match_undoable`. For puzzles whose moves can be undone, carried by networks whose moves can be
  undone, it is enough and necessary that one part can go somewhere and straight back.
* `coins` and `coins_least`. For `2 ^ d` positions, `2 ^ d - 1` two-sided coins are enough, each press
  turns over exactly one coin, and some puzzles need this number.
* `circle_needed`. Without circles of looking, no number of two-position parts carries the wheel with
  three positions. `LayeredWheels.lean` treats layers of larger parts.
* `circles_are_enough_and_needed` joins the last points.

What is not covered. The rule of a network may be any function of all parts. Its cost is not counted
here, and no solid parts are built. `UniversalPuzzle.lean` has short rules and pays with inner moves.
-/

namespace WiredParts

/-! ## 1. Puzzles, parts and what it means to carry a puzzle -/

/-- A button puzzle with positions `S` and buttons `B`. `none` says that the press is blocked. -/
structure Puzzle (S B : Type) where
  press : B → S → Option S

/-- A list of all members of a type. Its length is what we pay. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

variable {S T B Q K I : Type}

/-- Press the buttons of a list, one after the other. `none` says that some press was blocked. -/
def Puzzle.run (Z : Puzzle S B) : List B → S → Option S
  | [], s => some s
  | b :: l, s => (Z.press b s).bind (Z.run l)

/-- The network `W` carries the puzzle `Z`. Every position can be shown. A press keeps the
arrangement legal, it is blocked exactly when it is blocked in the puzzle, and otherwise it shows
the position that the puzzle reaches. One press is answered by one press. -/
structure Carries (W : Puzzle T B) (legal : T → Prop) (read : T → S) (Z : Puzzle S B) : Prop where
  shows : ∀ p, ∃ t, legal t ∧ read t = p
  stays : ∀ b t u, legal t → W.press b t = some u → legal u
  same : ∀ b t, legal t → (W.press b t).map read = Z.press b (read t)

/-- Every list of presses does the same in both, with the same number of presses. -/
theorem Carries.run {W : Puzzle T B} {legal : T → Prop} {read : T → S} {Z : Puzzle S B}
    (c : Carries W legal read Z) : ∀ (l : List B) (t : T), legal t →
    (W.run l t).map read = Z.run l (read t) := by
  intro l
  induction l with
  | nil => intro t _; rfl
  | cons b l ih =>
    intro t ht
    have h := c.same b t ht
    show ((W.press b t).bind (W.run l)).map read = (Z.press b (read t)).bind (Z.run l)
    rw [← h]
    cases e : W.press b t with
    | none => rfl
    | some u => exact ih u (c.stays b t u ht e)

/-- Every part may move at the same time. `A k` lists the arrows of a part of kind `k`. A rule of
the network sees all parts and the button, so it can send every part along any arrow that leaves
the place of the part. -/
def Together (A : K → Q → Q → Prop) (kind : I → K) (t u : I → Q) : Prop :=
  ∀ i, A (kind i) (t i) (u i)

/-- One part moves along an arrow and every other part rests. -/
def OneMoves (A : K → Q → Q → Prop) (kind : I → K) (t u : I → Q) : Prop :=
  ∃ i, A (kind i) (t i) (u i) ∧ ∀ j, j ≠ i → u j = t j

/-- A network whose presses are all of the kind `M`. -/
def Obeys (W : Puzzle T B) (M : T → T → Prop) : Prop := ∀ b t u, W.press b t = some u → M t u

/-- A network for `Z` from `n` parts. `M` says what one press may do to the parts. `copy` asks for
an exact copy, in which no two legal arrangements show the same position. -/
def Built (M : ∀ {I : Type}, (I → K) → (I → Q) → (I → Q) → Prop) (copy : Prop) (n : Nat)
    (Z : Puzzle S B) : Prop :=
  ∃ (I : Type) (l : Listed I) (kind : I → K) (W : Puzzle (I → Q) B) (legal : (I → Q) → Prop)
    (read : (I → Q) → S), l.all.length = n ∧ Obeys W (M kind) ∧ Carries W legal read Z ∧
      (copy → ∀ t u, legal t → legal u → read t = read u → t = u)

/-- The list of parts is enough: every finite button puzzle has a network. -/
def Enough (M : ∀ {I : Type}, (I → K) → (I → Q) → (I → Q) → Prop) (copy : Prop) : Prop :=
  ∀ (N : Nat) (B : Type) (Z : Puzzle (Fin (N + 1)) B), ∃ n, Built M copy n Z

/-- From `a` to `b` along arrows. -/
inductive Path (A : Q → Q → Prop) (a : Q) : Q → Prop
  | stay : Path A a a
  | step {b c} : Path A a b → A b c → Path A a c

theorem Path.trans {A : Q → Q → Prop} {a b c : Q} (p : Path A a b) (q : Path A b c) :
    Path A a c := by
  induction q with
  | stay => exact p
  | step _ h ih => exact .step ih h

/-! ## 2. Building a network from single steps -/

open Classical in
/-- If the arrangements that show `p` can always be changed by one `M` step to an arrangement that
shows the next position, there is a network. -/
theorem build [Inhabited S] {M : T → T → Prop} {Shows : S → T → Prop} (Z : Puzzle S B)
    (some_ : ∀ p, ∃ t, Shows p t) (uniq : ∀ p q t, Shows p t → Shows q t → p = q)
    (step : ∀ b p t q, Shows p t → Z.press b p = some q → ∃ u, M t u ∧ Shows q u) :
    ∃ (W : Puzzle T B) (read : T → S), Obeys W M ∧ Carries W (fun t => ∃ p, Shows p t) read Z ∧
      ∀ p t, Shows p t → read t = p := by
  let read : T → S := fun t => if h : ∃ p, Shows p t then Classical.choose h else default
  have readIs : ∀ p t, Shows p t → read t = p := by
    intro p t h
    have e : ∃ p, Shows p t := ⟨p, h⟩
    have : read t = Classical.choose e := dif_pos e
    rw [this]
    exact uniq _ _ t (Classical.choose_spec e) h
  let Next (b : B) (t u : T) : Prop := ∃ p q, Shows p t ∧ Z.press b p = some q ∧ M t u ∧ Shows q u
  let W : Puzzle T B := ⟨fun b t => if h : ∃ u, Next b t u then some (Classical.choose h) else none⟩
  have pressed : ∀ b t u, W.press b t = some u → Next b t u := by
    intro b t u h
    by_cases e : ∃ u, Next b t u
    · have : W.press b t = some (Classical.choose e) := dif_pos e
      rw [this] at h
      cases h
      exact Classical.choose_spec e
    · have : W.press b t = none := dif_neg e
      rw [this] at h
      cases h
  refine ⟨W, read, ?_, ⟨?_, ?_, ?_⟩, readIs⟩
  · intro b t u h
    obtain ⟨_, _, _, _, m, _⟩ := pressed b t u h
    exact m
  · intro p
    obtain ⟨t, h⟩ := some_ p
    exact ⟨t, ⟨p, h⟩, readIs p t h⟩
  · intro b t u _ h
    obtain ⟨_, q, _, _, _, s⟩ := pressed b t u h
    exact ⟨q, s⟩
  · intro b t ht
    obtain ⟨p, hp⟩ := ht
    rw [readIs p t hp]
    cases e : W.press b t with
    | none =>
      cases z : Z.press b p with
      | none => rfl
      | some q =>
        obtain ⟨u, m, s⟩ := step b p t q hp z
        have ex : ∃ u, Next b t u := ⟨u, p, q, hp, z, m, s⟩
        have : W.press b t = some (Classical.choose ex) := dif_pos ex
        rw [this] at e
        cases e
    | some u =>
      obtain ⟨p', q, sp, z, _, s⟩ := pressed b t u e
      have := uniq p' p t sp hp
      subst this
      rw [z]
      exact congrArg some (readIs q u s)

/-! ## 3. Finite counting -/

theorem least {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases e : ∃ k, k < n ∧ P k
    · obtain ⟨k, kn, hk⟩ := e
      exact ih k kn hk
    · exact ⟨n, h, fun k kn hk => e ⟨k, kn, hk⟩⟩

/-- Different members of `0..a-1` with different values in `0..b-1`. -/
theorem room : ∀ (b a : Nat) (f : Nat → Nat), (∀ i, i < a → f i < b) →
    (∀ i j, i < a → j < a → f i = f j → i = j) → a ≤ b := by
  intro b
  induction b with
  | zero =>
    intro a f h _
    cases a with
    | zero => exact Nat.le_refl _
    | succ a => exact absurd (h 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
  | succ b ih =>
    intro a f h inj
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      refine Nat.succ_le_succ (ih a (fun i => if f i = b then f a else f i) ?_ ?_)
      · intro i ia
        have h1 := h i (by omega)
        have h2 := h a (by omega)
        show (if f i = b then f a else f i) < b
        split
        · rename_i e
          have : f a ≠ b := fun e' => by
            have := inj i a (by omega) (by omega) (e.trans e'.symm)
            omega
          omega
        · omega
      · intro i j ia ja e
        have e' : (if f i = b then f a else f i) = (if f j = b then f a else f j) := e
        split at e' <;> split at e'
        · rename_i x y
          exact inj i j (by omega) (by omega) (x.trans y.symm)
        · have := inj a j (by omega) (by omega) e'
          omega
        · have := inj i a (by omega) (by omega) e'
          omega
        · exact inj i j (by omega) (by omega) e'

/-- Different members of `0..a-1` with different values in a list. -/
theorem room_list (l : List Q) (a : Nat) (f : Nat → Q) (h : ∀ i, i < a → f i ∈ l)
    (inj : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ l.length := by
  have g : ∀ q, q ∈ l → ∃ i, i < l.length ∧ l[i]? = some q := by
    intro q hq
    obtain ⟨⟨i, hi⟩, e⟩ := List.mem_iff_get.1 hq
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi]; exact congrArg some e⟩
  have g' : ∀ i, ∃ n, i < a → n < l.length ∧ l[n]? = some (f i) := by
    intro i
    by_cases ia : i < a
    · obtain ⟨n, hn⟩ := g _ (h i ia)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun x => absurd x ia⟩
  refine room l.length a (fun i => Classical.choose (g' i))
    (fun i ia => (Classical.choose_spec (g' i) ia).1) ?_
  intro i j ia ja e
  have h1 := (Classical.choose_spec (g' i) ia).2
  have h2 := (Classical.choose_spec (g' j) ja).2
  have e' : Classical.choose (g' i) = Classical.choose (g' j) := e
  rw [e'] at h1
  exact inj i j ia ja (Option.some.inj (h1.symm.trans h2))

open Classical in
/-- All arrangements of finitely many parts with finitely many places. -/
theorem all_arrangements [Listed I] [Listed Q] : ∃ l : List (I → Q), ∀ f, f ∈ l := by
  by_cases ne : Nonempty Q
  · obtain ⟨q0⟩ := ne
    have h : ∀ m : List I, ∃ l : List (I → Q), ∀ f : I → Q, ∃ g, g ∈ l ∧ ∀ i, i ∈ m → g i = f i := by
      intro m
      induction m with
      | nil =>
        exact ⟨[fun _ => q0], fun f => ⟨_, List.mem_cons_self _ _, fun i hi => by cases hi⟩⟩
      | cons a m ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨l.bind fun g => (Listed.all : List Q).map fun q i => if i = a then q else g i, ?_⟩
        intro f
        obtain ⟨g, gl, e⟩ := hl f
        refine ⟨fun i => if i = a then f a else g i, ?_, ?_⟩
        · exact List.mem_bind.2 ⟨g, gl, List.mem_map.2 ⟨f a, Listed.complete _, rfl⟩⟩
        · intro i hi
          show (if i = a then f a else g i) = f i
          split
          · rename_i x; rw [x]
          · rename_i x
            rcases List.mem_cons.1 hi with y | y
            · exact absurd y x
            · exact e i y
    obtain ⟨l, hl⟩ := h Listed.all
    refine ⟨l, fun f => ?_⟩
    obtain ⟨g, gl, e⟩ := hl f
    have : g = f := funext fun i => e i (Listed.complete i)
    rw [← this]; exact gl
  · by_cases ni : Nonempty I
    · obtain ⟨i⟩ := ni
      exact ⟨[], fun f => absurd ⟨f i⟩ ne⟩
    · exact ⟨[fun i => absurd ⟨i⟩ ni], fun f =>
        List.mem_singleton.2 (funext fun i => absurd ⟨i⟩ ni)⟩

theorem countP_same (p q : T → Bool) (pq : ∀ x, p x = true → q x = true) : ∀ l : List T,
    l.countP p ≤ l.countP q ∧ (l.countP p = l.countP q → ∀ x, x ∈ l → q x = true → p x = true) := by
  intro l
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun _ x hx => by cases hx⟩
  | cons a l ih =>
    have h := pq a
    obtain ⟨i1, i2⟩ := ih
    have cp : (a :: l).countP p = l.countP p + if p a = true then 1 else 0 := List.countP_cons _ _ _
    have cq : (a :: l).countP q = l.countP q + if q a = true then 1 else 0 := List.countP_cons _ _ _
    rw [cp, cq]
    by_cases pa : p a = true
    · rw [if_pos pa, if_pos (h pa)]
      refine ⟨by omega, fun e x hx => ?_⟩
      rcases List.mem_cons.1 hx with y | y
      · exact fun _ => y ▸ pa
      · exact i2 (by omega) x y
    · rw [if_neg pa]
      by_cases qa : q a = true
      · rw [if_pos qa]
        exact ⟨by omega, fun e => by omega⟩
      · rw [if_neg qa]
        refine ⟨by omega, fun e x hx => ?_⟩
        rcases List.mem_cons.1 hx with y | y
        · exact fun z => absurd (y ▸ z) qa
        · exact i2 (by omega) x y

open Classical in
/-- From every state of a finite machine one can reach a state to which one can always return. -/
theorem returning (l : List T) (hl : ∀ t : T, t ∈ l) (M : T → T → Prop) (t : T) :
    ∃ u, Path M t u ∧ ∀ v, Path M u v → Path M v u := by
  let size (u : T) : Nat := l.countP fun v => decide (Path M u v)
  obtain ⟨n, ⟨u, tu, un⟩, small⟩ := least (P := fun n => ∃ u, Path M t u ∧ size u = n) (size t)
    ⟨t, .stay, rfl⟩
  refine ⟨u, tu, fun v uv => ?_⟩
  have h := countP_same (fun w => decide (Path M v w)) (fun w => decide (Path M u w))
    (fun w hw => decide_eq_true (uv.trans (of_decide_eq_true hw))) l
  have : size v = size u := by
    apply Nat.le_antisymm h.1
    apply Nat.le_of_not_lt
    exact fun lt => small (size v) (un ▸ lt) ⟨v, tu.trans uv, rfl⟩
  exact of_decide_eq_true (h.2 this u (hl u) (decide_eq_true .stay))

/-- The list of the numbers below `n`. -/
def numbers : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (numbers n).map Fin.succ

theorem numbers_length : ∀ n, (numbers n).length = n
  | 0 => rfl
  | n + 1 => by
    show ((numbers n).map Fin.succ).length + 1 = n + 1
    rw [List.length_map, numbers_length n]

theorem mem_numbers : ∀ n (i : Fin n), i ∈ numbers n
  | 0, i => i.elim0
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | n + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, mem_numbers n _, rfl⟩)

instance (n : Nat) : Listed (Fin n) := ⟨numbers n, mem_numbers n⟩

theorem below_two_pow : ∀ n, n + 1 ≤ 2 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := below_two_pow n
    rw [Nat.pow_succ]
    omega

/-! ## 4. Exact copies, all parts at once -/

/-- The puzzle with two positions. One button keeps the position and one changes it. -/
def keepOrFlip : Puzzle (Fin 2) Bool := ⟨fun b p => some (if b then 1 - p else p)⟩

/-- `k` parts are enough for an exact copy of a puzzle with at most `2 ^ k` positions, if the part
has two places between which all four steps exist. -/
theorem exact_size (A : K → Q → Q → Prop) {k : K} {a b : Q} (ab : a ≠ b) (aa : A k a a)
    (ab' : A k a b) (ba : A k b a) (bb : A k b b) {N n : Nat} (big : N + 1 ≤ 2 ^ n)
    (Z : Puzzle (Fin (N + 1)) B) : Built (Together A) True n Z := by
  let code (p : Fin (N + 1)) (i : Fin n) : Q := if p.val.testBit i.val then b else a
  have arrow : ∀ p q i, A k (code p i) (code q i) := by
    intro p q i
    show A k (if _ then b else a) (if _ then b else a)
    split <;> split <;> assumption
  have inj : ∀ p q, code p = code q → p = q := by
    intro p q h
    apply Fin.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have e : (if p.val.testBit i then b else a) = if q.val.testBit i then b else a :=
        congrFun h ⟨i, hi⟩
      cases x : p.val.testBit i <;> cases y : q.val.testBit i <;> rw [x, y] at e
      · exact absurd e ab
      · exact absurd e.symm ab
    · have small : ∀ r : Fin (N + 1), r.val.testBit i = false := by
        intro r
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le r.isLt
          (Nat.le_trans big (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [small, small]
  obtain ⟨W, read, o, c, r⟩ := build (M := Together A fun _ : Fin n => k)
    (Shows := fun p t => t = code p) Z (fun p => ⟨_, rfl⟩)
    (fun p q t x y => inj p q (x.symm.trans y))
    (fun _ p t q x _ => ⟨code q, fun i => by rw [x]; exact arrow p q i, rfl⟩)
  refine ⟨Fin n, inferInstance, fun _ => k, W, _, read, numbers_length n, o, c, ?_⟩
  rintro _ t u ⟨p, hp⟩ ⟨q, hq⟩ e
  rw [r p t hp, r q u hq] at e
  rw [hp, hq, e]

/-- **Exact copies, all parts at once** (Glushkov). A list of parts is enough exactly when one of
them has two places between which all four steps exist: stay, go, come back, stay. -/
theorem exact_together (A : K → Q → Q → Prop) : Enough (Together A) True ↔
    ∃ k a b, a ≠ b ∧ A k a a ∧ A k a b ∧ A k b a ∧ A k b b := by
  constructor
  · intro h
    obtain ⟨n, I, l, kind, W, legal, read, _, o, c, inj⟩ := h 1 Bool keepOrFlip
    obtain ⟨t, lt, rt⟩ := c.shows 0
    obtain ⟨u, lu, ru⟩ := c.shows 1
    have go : ∀ (b : Bool) (x y : I → Q), legal x → legal y →
        keepOrFlip.press b (read x) = some (read y) → Together A kind x y := by
      intro b x y lx ly e
      have s := c.same b x lx
      rw [e] at s
      cases w : W.press b x with
      | none => rw [w] at s; cases s
      | some z =>
        rw [w] at s
        have : z = y := inj trivial z y (c.stays b x z lx w) ly (Option.some.inj s)
        rw [← this]
        exact o b x z w
    have tt := go false t t lt lt (by rw [rt]; rfl)
    have tu := go true t u lt lu (by rw [rt, ru]; rfl)
    have ut := go true u t lu lt (by rw [rt, ru]; rfl)
    have uu := go false u u lu lu (by rw [ru]; rfl)
    have ne : ∃ i, t i ≠ u i := by
      apply Classical.byContradiction
      intro no
      have : t = u := funext fun i => Classical.byContradiction fun x => no ⟨i, x⟩
      rw [this, ru] at rt
      exact absurd rt (by decide)
    obtain ⟨i, hi⟩ := ne
    exact ⟨kind i, t i, u i, hi, tt i, tu i, ut i, uu i⟩
  · rintro ⟨k, a, b, ab, aa, ab', ba, bb⟩ N B Z
    exact ⟨N, exact_size A ab aa ab' ba bb (below_two_pow N) Z⟩

/-! ## 5. Exact copies, one part at a time -/

/-- The puzzle in which button `q` leads from every other position to `q`. -/
def goTo (N : Nat) : Puzzle (Fin N) (Fin N) := ⟨fun q p => if p = q then none else some q⟩

theorem goTo_press {N : Nat} {p q : Fin N} (h : p ≠ q) : (goTo N).press q p = some q := if_neg h

/-- **Exact copies, one part at a time.** No finite list of parts is enough. A puzzle in which
every position leads to every other one in one move needs a part with as many places as the puzzle
has positions. -/
theorem exact_one_at_a_time (A : K → Q → Q → Prop) [lq : Listed Q] {N n : Nat} (three : 3 ≤ N)
    (h : Built (OneMoves A) True n (goTo N)) : N ≤ lq.all.length := by
  obtain ⟨I, l, kind, W, legal, read, _, o, c, inj⟩ := h
  have ex : ∀ p, ∃ t, legal t ∧ read t = p := c.shows
  let at_ (p : Fin N) : I → Q := Classical.choose (ex p)
  have la : ∀ p, legal (at_ p) := fun p => (Classical.choose_spec (ex p)).1
  have ra : ∀ p, read (at_ p) = p := fun p => (Classical.choose_spec (ex p)).2
  have go : ∀ p q, p ≠ q → OneMoves A kind (at_ p) (at_ q) := by
    intro p q pq
    have s := c.same q (at_ p) (la p)
    have e : (goTo N).press q (read (at_ p)) = some q := by
      rw [ra]; exact if_neg pq
    rw [e] at s
    cases w : W.press q (at_ p) with
    | none => rw [w] at s; cases s
    | some z =>
      rw [w] at s
      have : z = at_ q := inj trivial z (at_ q) (c.stays q _ z (la p) w) (la q)
        ((Option.some.inj s).trans (ra q).symm)
      rw [← this]
      exact o q _ z w
  have diff : ∀ p q, p ≠ q → at_ p ≠ at_ q := fun p q pq e => pq (by rw [← ra p, e, ra])
  let z : Fin N := ⟨0, by omega⟩
  let w : Fin N := ⟨1, by omega⟩
  have zw : z ≠ w := fun e => absurd (congrArg Fin.val e) (Nat.ne_of_lt (Nat.lt_succ_self 0))
  obtain ⟨i, _, hi⟩ := go z w zw
  -- every position differs from `z` in part `i` alone
  have only : ∀ q, ∀ j, j ≠ i → at_ q j = at_ z j := by
    intro q j ji
    by_cases qz : q = z
    · rw [qz]
    by_cases qw : q = w
    · rw [qw]; exact hi j ji
    obtain ⟨a, _, ha⟩ := go z q (fun e => qz e.symm)
    obtain ⟨b, _, hb⟩ := go w q (fun e => qw e.symm)
    by_cases ai : a = i
    · exact ha j (by rw [ai]; exact ji)
    by_cases bi : b = i
    · rw [hb j (by rw [bi]; exact ji), hi j ji]
    · exfalso
      have h1 : at_ q i = at_ z i := ha i (fun e => ai e.symm)
      have h2 : at_ q i = at_ w i := hb i (fun e => bi e.symm)
      apply diff z w zw
      funext x
      by_cases xi : x = i
      · rw [xi, ← h1, h2]
      · exact (hi x xi).symm
  refine room_list lq.all N (fun x => if hx : x < N then at_ ⟨x, hx⟩ i else at_ z i)
    (fun _ _ => lq.complete _) ?_
  intro x y hx hy e
  have e' : (if hx : x < N then at_ ⟨x, hx⟩ i else at_ z i) =
    (if hx : y < N then at_ ⟨y, hx⟩ i else at_ z i) := e
  rw [dif_pos hx, dif_pos hy] at e'
  apply Classical.byContradiction
  intro xy
  apply diff ⟨x, hx⟩ ⟨y, hy⟩ (fun e => xy (congrArg Fin.val e))
  funext j
  by_cases ji : j = i
  · rw [ji]; exact e'
  · exact (only _ j ji).trans (only _ j ji).symm

theorem exact_never (A : K → Q → Q → Prop) [lq : Listed Q] : ¬ Enough (OneMoves A) True := by
  intro h
  obtain ⟨n, b⟩ := h (lq.all.length + 2) _ (goTo _)
  have := exact_one_at_a_time A (by omega) b
  omega

/-! ## 6. Matching positions, all parts at once -/

/-- The walk along a path. -/
theorem walk {A : Q → Q → Prop} {b c : Q} (p : Path A b c) :
    ∃ n, ∃ f : Nat → Q, f 0 = b ∧ f n = c ∧ ∀ i, i < n → A (f i) (f (i + 1)) := by
  induction p with
  | stay => exact ⟨0, fun _ => b, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | @step x y _ xy ih =>
    obtain ⟨n, f, f0, fn, fs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else y, ?_, ?_, ?_⟩
    · exact (if_pos (Nat.zero_le _)).trans f0
    · exact if_neg (by omega)
    · intro i hi
      show A (if i ≤ n then f i else y) (if i + 1 ≤ n then f (i + 1) else y)
      rw [if_pos (by omega)]
      by_cases e : i + 1 ≤ n
      · rw [if_pos e]; exact fs i (by omega)
      · rw [if_neg e, show i = n by omega, fn]; exact xy

/-- A part that leaves `a` for `b` and can come back to `a` can go round for ever. -/
theorem round {A : Q → Q → Prop} {a b : Q} (ab : A a b) (ba : Path A b a) :
    ∃ L, 0 < L ∧ ∃ w : Nat → Q, w 0 = a ∧ w 1 = b ∧ (∀ i, A (w i) (w (i + 1))) ∧
      ∀ i, w (i + L) = w i := by
  obtain ⟨n, f, f0, fn, fs⟩ := walk ba
  let g (r : Nat) : Q := if r = 0 then a else f (r - 1)
  refine ⟨n + 1, Nat.succ_pos _, fun i => g (i % (n + 1)), ?_, ?_, ?_, ?_⟩
  · show g (0 % (n + 1)) = a
    rw [Nat.zero_mod]; rfl
  · show g (1 % (n + 1)) = b
    cases n with
    | zero => show a = b; rw [← fn, f0]
    | succ n => rw [Nat.mod_eq_of_lt (by omega)]; exact f0
  · intro i
    show A (g (i % (n + 1))) (g ((i + 1) % (n + 1)))
    have hr : i % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have step : ∀ r, r < n + 1 → A (g r) (g ((r + 1) % (n + 1))) := by
      intro r hr
      by_cases last : r = n
      · rw [last, Nat.mod_self]
        show A (if n = 0 then a else f (n - 1)) a
        by_cases n0 : n = 0
        · rw [if_pos n0]
          have : b = a := by rw [← f0, ← fn, n0]
          rw [this] at ab; exact ab
        · rw [if_neg n0]
          have := fs (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega, fn] at this
          exact this
      · rw [Nat.mod_eq_of_lt (by omega)]
        show A (if r = 0 then a else f (r - 1)) (f r)
        by_cases r0 : r = 0
        · rw [if_pos r0, r0, f0]; exact ab
        · rw [if_neg r0]
          have := fs (r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega] at this
          exact this
    have := step _ hr
    rw [Nat.mod_add_mod] at this
    exact this
  · intro i
    show g ((i + (n + 1)) % (n + 1)) = g (i % (n + 1))
    rw [Nat.add_mod_right]

theorem periodic_mul {w : Nat → Q} {L : Nat} (h : ∀ i, w (i + L) = w i) :
    ∀ m i, w (i + m * L) = w i := by
  intro m
  induction m with
  | zero => intro i; rw [Nat.zero_mul]; rfl
  | succ m ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem periodic_mod {w : Nat → Q} {L : Nat} (h : ∀ i, w (i + L) = w i) (i : Nat) :
    w (i % L) = w i := by
  have := periodic_mul h (i / L) (i % L)
  rw [Nat.mul_comm, Nat.mod_add_div] at this
  exact this.symm

/-- The list of all pairs. -/
def pairs {X Y : Type} (l : List X) (m : List Y) : List (X × Y) := l.bind fun x => m.map fun y => (x, y)

theorem pairs_length {X Y : Type} (l : List X) (m : List Y) :
    (pairs l m).length = l.length * m.length := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    show ((m.map fun y => (a, y)) ++ pairs l m).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_pairs {X Y : Type} {l : List X} {m : List Y} {x : X} {y : Y} (hx : x ∈ l) (hy : y ∈ m) :
    (x, y) ∈ pairs l m := List.mem_bind.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- A part with a place that has two different ways out, both of which can lead back, is enough.
For puzzles with at most `2 ^ k` positions, `L * (k + 2)` parts do it, where the number `L` belongs
to the part. -/
theorem match_size (A : K → Q → Q → Prop) {k : K} {a b c : Q} (bc : b ≠ c) (ab : A k a b)
    (ac : A k a c) (ba : Path (A k) b a) (ca : Path (A k) c a) :
    ∃ L, ∀ (B : Type) (N n : Nat) (Z : Puzzle (Fin (N + 1)) B), N + 1 ≤ 2 ^ n →
      Built (Together A) False (L * (n + 2)) Z := by
  obtain ⟨L1, p1, w1, z1, o1, s1, r1⟩ := round ab ba
  obtain ⟨L2, p2, w2, z2, o2, s2, r2⟩ := round ac ca
  let w (e : Bool) : Nat → Q := if e then w1 else w2
  have w0 : ∀ e, w e 0 = a := fun e => by cases e; exact z2; exact z1
  have w1' : ∀ e f, w e 1 = w f 1 → e = f := by
    intro e f h
    cases e <;> cases f
    · rfl
    · exact absurd (o1.symm.trans (h.symm.trans o2)) bc
    · exact absurd (o1.symm.trans (h.trans o2)) bc
    · rfl
  have ws : ∀ e i, A k (w e i) (w e (i + 1)) := fun e => by cases e; exact s2; exact s1
  -- the least common period
  obtain ⟨L, ⟨Lp, per⟩, small⟩ := least
    (P := fun L => 0 < L ∧ ∀ e i, w e (i + L) = w e i) (L1 * L2) ⟨Nat.mul_pos p1 p2, by
      intro e i
      cases e
      · exact periodic_mul r2 L1 i
      · rw [Nat.mul_comm]; exact periodic_mul r1 L2 i⟩
  have L2' : 2 ≤ L := by
    apply Classical.byContradiction
    intro h
    have L1' : L = 1 := by omega
    have h1 := per true 0
    have h2 := per false 0
    rw [L1', w0] at h1 h2
    exact Bool.noConfusion (w1' true false (h1.trans h2.symm))
  refine ⟨L, fun B N n Z big => ?_⟩
  let code (p : Fin (N + 1)) (j : Fin n) : Bool := p.val.testBit j.val
  have inj : ∀ p q, code p = code q → p = q := by
    intro p q h
    apply Fin.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · have small : ∀ r : Fin (N + 1), r.val.testBit i = false := by
        intro r
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le r.isLt
          (Nat.le_trans big (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [small, small]
  let I := Fin L × (Bool ⊕ Fin n)
  let Shows (p : Fin (N + 1)) (t : I → Q) : Prop := ∃ τ,
    (∀ s e, t (s, .inl e) = w e (τ + s.val)) ∧ (∀ s j, ∃ e, t (s, .inr j) = w e (τ + s.val)) ∧
    ∀ s j, (τ + s.val) % L = 1 → t (s, .inr j) = w (code p j) 1
  have uniq : ∀ p q t, Shows p t → Shows q t → p = q := by
    rintro p q t ⟨τ, c1, _, d1⟩ ⟨σ, c2, _, d2⟩
    have same : ∀ x y, (∀ s, s < L → ∀ e, w e (x + s) = w e (y + s)) → ¬ x % L < y % L := by
      intro x y h lt
      have yl : y % L < L := Nat.mod_lt _ Lp
      refine small (y % L - x % L) (by omega) ⟨by omega, fun e i => ?_⟩
      have h1 := h ((i + (L - x % L)) % L) (Nat.mod_lt _ Lp) e
      rw [← periodic_mod (per e) (x + _), ← periodic_mod (per e) (y + _), Nat.add_mod_mod,
        Nat.add_mod_mod, ← Nat.mod_add_mod x, ← Nat.mod_add_mod y, periodic_mod (per e),
        periodic_mod (per e), show x % L + (i + (L - x % L)) = i + L by omega,
        show y % L + (i + (L - x % L)) = i + (y % L - x % L) + L by omega, per, per] at h1
      exact h1.symm
    have e : τ % L = σ % L := by
      have h1 := same τ σ fun s hs e => (c1 ⟨s, hs⟩ e).symm.trans (c2 ⟨s, hs⟩ e)
      have h2 := same σ τ fun s hs e => (c2 ⟨s, hs⟩ e).symm.trans (c1 ⟨s, hs⟩ e)
      omega
    have sL : (1 + (L - τ % L)) % L < L := Nat.mod_lt _ Lp
    have tL : τ % L < L := Nat.mod_lt _ Lp
    have one : ∀ x, x % L = τ % L → (x + (1 + (L - τ % L)) % L) % L = 1 := by
      intro x hx
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hx,
        show τ % L + (1 + (L - τ % L)) = 1 + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    apply inj
    funext j
    exact w1' _ _ ((d1 ⟨_, sL⟩ j (one τ rfl)).symm.trans (d2 ⟨_, sL⟩ j (one σ e.symm)))
  have step : ∀ p t q, Shows p t → ∃ u, Together A (fun _ : I => k) t u ∧ Shows q u := by
    rintro p t q ⟨τ, c1, c2, _⟩
    let e (s : Fin L) (j : Fin n) : Bool := Classical.choose (c2 s j)
    have he : ∀ s j, t (s, .inr j) = w (e s j) (τ + s.val) := fun s j => Classical.choose_spec (c2 s j)
    have at0 : ∀ s : Fin L, (τ + s.val) % L = 0 → ∀ f i, w f (τ + s.val + i) = w f i := by
      intro s hs f i
      rw [← periodic_mod (per f) (_ + i), ← Nat.mod_add_mod, hs, Nat.zero_add, periodic_mod (per f)]
    let u : I → Q := fun x => match x with
      | (s, .inl f) => w f (τ + s.val + 1)
      | (s, .inr j) => if (τ + s.val) % L = 0 then w (code q j) 1 else w (e s j) (τ + s.val + 1)
    refine ⟨u, ?_, τ + 1, ?_, ?_, ?_⟩
    · rintro ⟨s, f | j⟩
      · show A k (t (s, .inl f)) (w f (τ + s.val + 1))
        rw [c1]; exact ws _ _
      · show A k (t (s, .inr j))
          (if (τ + s.val) % L = 0 then w (code q j) 1 else w (e s j) (τ + s.val + 1))
        rw [he]
        split
        · rename_i h
          have h1 := at0 s h (e s j) 0
          rw [Nat.add_zero, w0] at h1
          rw [h1, ← w0 (code q j)]; exact ws _ _
        · exact ws _ _
    · intro s f
      show w f (τ + s.val + 1) = w f (τ + 1 + s.val)
      rw [Nat.add_right_comm]
    · intro s j
      show ∃ e', (if (τ + s.val) % L = 0 then w (code q j) 1 else w (e s j) (τ + s.val + 1)) =
        w e' (τ + 1 + s.val)
      split
      · rename_i h
        refine ⟨code q j, ?_⟩
        rw [Nat.add_right_comm]; exact (at0 s h _ 1).symm
      · exact ⟨e s j, by rw [Nat.add_right_comm]⟩
    · intro s j h
      show (if (τ + s.val) % L = 0 then w (code q j) 1 else w (e s j) (τ + s.val + 1)) = _
      rw [if_pos]
      have hl : (τ + s.val) % L < L := Nat.mod_lt _ Lp
      rw [Nat.add_right_comm, ← Nat.mod_add_mod] at h
      by_cases last : (τ + s.val) % L + 1 = L
      · rw [last, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have first : ∀ p, ∃ t, Shows p t := by
    intro p
    refine ⟨fun x => match x with
      | (s, .inl f) => w f (0 + s.val)
      | (s, .inr j) => w (code p j) (0 + s.val), 0, fun _ _ => rfl, fun s j => ⟨_, rfl⟩, ?_⟩
    intro s j h
    show w (code p j) (0 + s.val) = _
    rw [← periodic_mod (per _), h]
  obtain ⟨W, read, o, c, _⟩ := build (M := Together A fun _ : I => k) Z first uniq
    (fun _ p t q h _ => step p t q h)
  let l : Listed I := ⟨pairs (numbers L) ([.inl true, .inl false] ++ (numbers n).map .inr), by
    rintro ⟨s, x⟩
    refine mem_pairs (mem_numbers L s) ?_
    rcases x with (_ | _) | j
    · simp
    · simp
    · exact List.mem_append_of_mem_right _ (List.mem_map.2 ⟨j, mem_numbers n j, rfl⟩)⟩
  refine ⟨I, l, fun _ => k, W, _, read, ?_, o, c, False.elim⟩
  show (pairs _ _).length = _
  rw [pairs_length, numbers_length, List.length_append, List.length_map, numbers_length]
  show L * (2 + n) = L * (n + 2)
  rw [Nat.add_comm]

/-- Arrangements that can be reached by presses. -/
theorem reach_legal {W : Puzzle T B} {legal : T → Prop} {read : T → S} {Z : Puzzle S B}
    (c : Carries W legal read Z) {t u : T} (lt : legal t)
    (p : Path (fun x y => ∃ b, W.press b x = some y) t u) : legal u := by
  induction p with
  | stay => exact lt
  | step _ h ih => obtain ⟨b, hb⟩ := h; exact c.stays b _ _ ih hb

theorem path_part {M : (I → Q) → (I → Q) → Prop} {E : Q → Q → Prop} {i : I}
    (h : ∀ x y, M x y → Path E (x i) (y i)) {t u : I → Q} (p : Path M t u) :
    Path E (t i) (u i) := by
  induction p with
  | stay => exact .stay
  | step _ xy ih => exact ih.trans (h _ _ xy)

/-- In a finite network that carries a puzzle there is a legal arrangement to which one can always
return. -/
theorem legal_return [Listed Q] [Listed I] {W : Puzzle (I → Q) B} {legal : (I → Q) → Prop}
    {read : (I → Q) → S} {Z : Puzzle S B} (c : Carries W legal read Z) (p : S) :
    ∃ t, legal t ∧ ∀ v, Path (fun x y => ∃ b, W.press b x = some y) t v →
      Path (fun x y => ∃ b, W.press b x = some y) v t := by
  obtain ⟨l, hl⟩ := all_arrangements (I := I) (Q := Q)
  obtain ⟨t, lt, _⟩ := c.shows p
  obtain ⟨u, tu, back⟩ := returning l hl (fun x y => ∃ b, W.press b x = some y) t
  exact ⟨u, reach_legal c lt tu, back⟩

theorem press_some {W : Puzzle T B} {legal : T → Prop} {read : T → S} {Z : Puzzle S B}
    (c : Carries W legal read Z) {b : B} {t : T} {q : S} (lt : legal t)
    (h : Z.press b (read t) = some q) : ∃ u, W.press b t = some u ∧ read u = q := by
  have s := c.same b t lt
  rw [h] at s
  cases e : W.press b t with
  | none => rw [e] at s; cases s
  | some u => rw [e] at s; exact ⟨u, rfl, Option.some.inj s⟩

/-- **Matching positions, all parts at once** (Letichevsky). A finite list of finite parts is
enough exactly when one of them has a place with two different ways out, both of which can lead
back to it. -/
theorem match_together (A : K → Q → Q → Prop) [Listed Q] : Enough (Together A) False ↔
    ∃ k a b c, b ≠ c ∧ A k a b ∧ A k a c ∧ Path (A k) b a ∧ Path (A k) c a := by
  constructor
  · intro h
    obtain ⟨n, I, l, kind, W, legal, read, _, o, c, _⟩ := h 1 Bool keepOrFlip
    obtain ⟨t, lt, back⟩ := legal_return c 0
    obtain ⟨u, wu, ru⟩ := press_some (b := false) c lt rfl
    obtain ⟨v, wv, rv⟩ := press_some (b := true) c lt rfl
    have ne : ∃ i, u i ≠ v i := by
      apply Classical.byContradiction
      intro no
      have : u = v := funext fun i => Classical.byContradiction fun x => no ⟨i, x⟩
      rw [this, rv] at ru
      have : ∀ p : Fin 2, 1 - p ≠ p := by decide
      exact this _ ru
    obtain ⟨i, hi⟩ := ne
    have part : ∀ x y, (∃ b, W.press b x = some y) → Path (A (kind i)) (x i) (y i) :=
      fun x y ⟨b, hb⟩ => .step .stay (o b x y hb i)
    exact ⟨kind i, t i, u i, v i, hi, o _ _ _ wu i, o _ _ _ wv i,
      path_part part (back u (.step .stay ⟨_, wu⟩)), path_part part (back v (.step .stay ⟨_, wv⟩))⟩
  · rintro ⟨k, a, b, c, bc, ab, ac, ba, ca⟩ N B Z
    obtain ⟨L, h⟩ := match_size A bc ab ac ba ca
    exact ⟨_, h B N N Z (below_two_pow N)⟩

/-! ## 7. Matching positions, one part at a time -/

/-- The digit number `j` of `p` in base `m`. -/
def digit (m p j : Nat) : Nat := p / m ^ j % m

theorem digit_succ (m p j : Nat) : digit m p (j + 1) = digit m (p / m) j := by
  unfold digit
  rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem digit_zero (m p : Nat) : digit m p 0 = p % m := by
  unfold digit
  rw [Nat.pow_zero, Nat.div_one]

theorem digit_lt {m : Nat} (h : 0 < m) (p j : Nat) : digit m p j < m := Nat.mod_lt _ h

theorem zero_digit (m j : Nat) : digit m 0 j = 0 := by
  unfold digit
  rw [Nat.zero_div, Nat.zero_mod]

/-- Every list of digits belongs to a number. -/
theorem with_digits {m : Nat} (h : 0 < m) : ∀ (d : Nat) (y : Nat → Nat), (∀ j, j < d → y j < m) →
    ∃ p, p < m ^ d ∧ ∀ j, j < d → digit m p j = y j := by
  intro d
  induction d with
  | zero => exact fun _ _ => ⟨0, Nat.one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro y hy
    obtain ⟨p, pd, hp⟩ := ih (fun j => y (j + 1)) fun j hj => hy _ (by omega)
    have y0 := hy 0 (by omega)
    refine ⟨y 0 + m * p, ?_, ?_⟩
    · rw [Nat.pow_succ]
      have : m * (p + 1) ≤ m * m ^ d := Nat.mul_le_mul_left m pd
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm (m ^ d)]
      omega
    · intro j hj
      cases j with
      | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y0]
      | succ j =>
        rw [digit_succ, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt y0, Nat.zero_add]
        exact hp j (by omega)

/-- Numbers with the same digits are equal. -/
theorem same_digits {m : Nat} : ∀ (d p q : Nat), p < m ^ d → q < m ^ d →
    (∀ j, j < d → digit m p j = digit m q j) → p = q := by
  intro d
  induction d with
  | zero =>
    intro p q hp hq _
    rw [Nat.pow_zero] at hp hq
    omega
  | succ d ih =>
    intro p q hp hq h
    have h0 := h 0 (by omega)
    rw [digit_zero, digit_zero] at h0
    rw [Nat.pow_succ] at hp hq
    have e := ih (p / m) (q / m) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
      (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)) fun j hj => by
        rw [← digit_succ, ← digit_succ]; exact h _ (by omega)
    rw [← Nat.mod_add_div p m, ← Nat.mod_add_div q m, h0, e]

/-- `F 0 + ... + F (n - 1)` -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sum n F + F n

theorem sum_same {F G : Nat → Nat} : ∀ n, (∀ i, i < n → F i = G i) → sum n F = sum n G
  | 0, _ => rfl
  | n + 1, h => by
    show sum n F + F n = sum n G + G n
    rw [sum_same n fun i hi => h i (by omega), h n (by omega)]

theorem sum_change {F G : Nat → Nat} {i : Nat} : ∀ n, i < n → (∀ j, j < n → j ≠ i → G j = F j) →
    sum n G + F i = sum n F + G i
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, e => by
    show sum n G + G n + F i = sum n F + F n + G i
    by_cases last : i = n
    · rw [last, sum_same n fun j hj => e j (by omega) (by omega)]; omega
    · have := sum_change n (by omega) fun j hj => e j (by omega)
      rw [e n (by omega) (fun x => last x.symm)]; omega

/-- A wheel inside a part: `m` different places in a circle, each with an arrow to the next. -/
structure Wheel (A : Q → Q → Prop) (m : Nat) (g : Nat → Q) : Prop where
  two : 2 ≤ m
  apart : ∀ i j, i < m → j < m → g i = g j → i = j
  turn : ∀ i, i < m → A (g i) (g ((i + 1) % m))

/-- A part that can leave a place and come back contains a wheel. -/
theorem wheel {A : Q → Q → Prop} {a b : Q} (ne : a ≠ b) (ab : A a b) (ba : Path A b a) :
    ∃ m g, Wheel A m g := by
  obtain ⟨n0, h0⟩ := walk ba
  obtain ⟨n, ⟨f, f0, fn, fs⟩, small⟩ := least
    (P := fun n => ∃ f : Nat → Q, f 0 = b ∧ f n = a ∧ ∀ i, i < n → A (f i) (f (i + 1))) n0 h0
  have n0 : n ≠ 0 := fun e => ne (by rw [← fn, e, f0])
  have cut : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j ij jn e
    refine small (n - (j - i)) (by omega)
      ⟨fun x => if x ≤ i then f x else f (x + (j - i)), ?_, ?_, ?_⟩
    · exact (if_pos (Nat.zero_le _)).trans f0
    · show (if n - (j - i) ≤ i then f (n - (j - i)) else f (n - (j - i) + (j - i))) = a
      by_cases x : n - (j - i) ≤ i
      · rw [if_pos x, show n - (j - i) = i by omega, e, show j = n by omega, fn]
      · rw [if_neg x, show n - (j - i) + (j - i) = n by omega, fn]
    · intro x hx
      show A (if x ≤ i then f x else f (x + (j - i)))
        (if x + 1 ≤ i then f (x + 1) else f (x + 1 + (j - i)))
      by_cases x1 : x + 1 ≤ i
      · rw [if_pos x1, if_pos (by omega)]; exact fs x (by omega)
      · rw [if_neg x1]
        by_cases xi : x = i
        · rw [if_pos (by omega), xi, e, show i + 1 + (j - i) = j + 1 by omega]
          exact fs j (by omega)
        · rw [if_neg (by omega), show x + 1 + (j - i) = x + (j - i) + 1 by omega]
          exact fs _ (by omega)
  let g (i : Nat) : Q := if i = 0 then a else f (i - 1)
  have gs : ∀ i, g (i + 1) = f i := fun i => if_neg (Nat.succ_ne_zero i)
  refine ⟨n + 1, g, by omega, ?_, ?_⟩
  · have away : ∀ i, i < n → g 0 ≠ g (i + 1) := by
      intro i hi e
      rw [gs] at e
      exact cut i n hi (Nat.le_refl _) (e.symm.trans fn.symm)
    intro i j hi hj e
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j => exact absurd e (away j (by omega))
    | succ i => cases j with
      | zero => exact absurd e.symm (away i (by omega))
      | succ j =>
        rw [gs, gs] at e
        by_cases h1 : i < j
        · exact absurd e (cut i j h1 (by omega))
        by_cases h2 : j < i
        · exact absurd e.symm (cut j i h2 (by omega))
        omega
  · intro i hi
    cases i with
    | zero =>
      rw [Nat.mod_eq_of_lt (by omega), gs, f0]; exact ab
    | succ i =>
      rw [gs]
      by_cases last : i + 1 = n
      · rw [last, Nat.mod_self]
        show A (f i) a
        rw [← fn, ← last]; exact fs i (by omega)
      · rw [Nat.mod_eq_of_lt (by omega), gs]; exact fs i (by omega)

section Turning

variable {m n d z : Nat} {g : Nat → Q}

/-- Part number `i` stands on place `c i` of its wheel, and for each `j` the sum of `c i` times
digit `j` of the number of the part is `y j` up to multiples of `m`. The parts carry the numbers
`z, z + 1, ...`. -/
def Sums (m d z : Nat) (g : Nat → Q) (y : Nat → Nat) (t : Fin n → Q) : Prop :=
  ∃ c : Nat → Nat, (∀ i : Fin n, c i.val < m ∧ t i = g (c i.val)) ∧
    ∀ j, j < d → sum n (fun i => digit m (i + z) j * c i) % m = y j

/-- Part `i` goes one place further on its wheel and every other part rests. -/
def Turn (m : Nat) (g : Nat → Q) (i : Fin n) (t u : Fin n → Q) : Prop :=
  ∃ c, c < m ∧ t i = g c ∧ u i = g ((c + 1) % m) ∧ ∀ j, j ≠ i → u j = t j

theorem Sums.unique {A : Q → Q → Prop} (w : Wheel A m g) {y y' : Nat → Nat} {t : Fin n → Q}
    (h : Sums m d z g y t) (h' : Sums m d z g y' t) : ∀ j, j < d → y j = y' j := by
  obtain ⟨c, hc, s⟩ := h
  obtain ⟨c', hc', s'⟩ := h'
  intro j hj
  rw [← s j hj, ← s' j hj]
  congr 1
  apply sum_same
  intro i hi
  have := w.apart _ _ (hc ⟨i, hi⟩).1 (hc' ⟨i, hi⟩).1 ((hc ⟨i, hi⟩).2.symm.trans (hc' ⟨i, hi⟩).2)
  show _ * c i = _ * c' i
  rw [show c i = c' i from this]

theorem Sums.turn {A : Q → Q → Prop} (w : Wheel A m g) {y : Nat → Nat} {t u : Fin n → Q}
    {i : Fin n} (h : Sums m d z g y t) (r : Turn m g i t u) :
    Sums m d z g (fun j => (y j + digit m (i.val + z) j) % m) u := by
  obtain ⟨c, hc, s⟩ := h
  obtain ⟨e, em, te, ue, rest⟩ := r
  have mp : 0 < m := Nat.lt_of_lt_of_le (by decide) w.two
  have ce : c i.val = e := w.apart _ _ (hc i).1 em ((hc i).2.symm.trans te)
  refine ⟨fun x => if x = i.val then (e + 1) % m else c x, ?_, ?_⟩
  · intro j
    show (if j.val = i.val then (e + 1) % m else c j.val) < m ∧
      u j = g (if j.val = i.val then (e + 1) % m else c j.val)
    by_cases ji : j.val = i.val
    · rw [if_pos ji, Fin.eq_of_val_eq ji]; exact ⟨Nat.mod_lt _ mp, ue⟩
    · rw [if_neg ji, rest j fun x => ji (congrArg Fin.val x)]; exact hc j
  · intro j hj
    have k := sum_change (F := fun x => digit m (x + z) j * c x)
      (G := fun x => digit m (x + z) j * if x = i.val then (e + 1) % m else c x) n i.isLt
      (fun x _ xi => by show _ * (if _ then _ else _) = _; rw [if_neg xi])
    have k' : sum n (fun x => digit m (x + z) j * if x = i.val then (e + 1) % m else c x) +
        digit m (i.val + z) j * e = sum n (fun x => digit m (x + z) j * c x) +
        digit m (i.val + z) j * ((e + 1) % m) := by
      have := k
      simp only [if_true, ce] at this
      exact this
    show sum n (fun x => digit m (x + z) j * if x = i.val then (e + 1) % m else c x) % m =
      (y j + digit m (i.val + z) j) % m
    rw [← s j hj, Nat.mod_add_mod]
    generalize sum n (fun x => digit m (x + z) j * if x = i.val then (e + 1) % m else c x) = s1 at k' ⊢
    generalize sum n (fun x => digit m (x + z) j * c x) = s0 at k' ⊢
    generalize digit m (i.val + z) j = D at k' ⊢
    by_cases last : e + 1 = m
    · rw [last, Nat.mod_self, Nat.mul_zero, Nat.add_zero] at k'
      rw [← k', Nat.add_assoc, ← Nat.mul_succ, show e.succ = m from last, Nat.add_mul_mod_self_right]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_add, Nat.mul_one] at k'
      rw [show s1 = s0 + D by omega]

/-- The step from digit `p` to digit `q`. -/
theorem gap {m p q : Nat} (hp : p < m) (hq : q < m) : (p + (q + (m - p)) % m) % m = q := by
  rw [Nat.add_mod_mod, show p + (q + (m - p)) = q + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hq]

/-- Some part leads from position `p` to position `q` by one turn. -/
theorem turn_to {A : Q → Q → Prop} (w : Wheel A m g) (all : m ^ d ≤ n + z) {p q : Nat}
    (pq : z = 0 ∨ (z = 1 ∧ p ≠ q)) (hp : p < m ^ d) (hq : q < m ^ d) {t : Fin n → Q}
    (h : Sums m d z g (digit m p) t) :
    ∃ i u, Turn m g i t u ∧ Sums m d z g (digit m q) u := by
  have mp : 0 < m := Nat.lt_of_lt_of_le (by decide) w.two
  obtain ⟨r, rd, hr⟩ := with_digits mp d (fun j => (digit m q j + (m - digit m p j)) % m)
    fun j _ => Nat.mod_lt _ mp
  have zr : z ≤ r := by
    rcases pq with z0 | ⟨z1, ne⟩
    · omega
    · rw [z1]
      apply Nat.pos_of_ne_zero
      intro r0
      apply ne
      apply same_digits d p q hp hq
      intro j hj
      have e := hr j hj
      rw [r0, zero_digit] at e
      have g := gap (digit_lt mp p j) (digit_lt mp q j)
      rw [← e, Nat.add_zero, Nat.mod_eq_of_lt (digit_lt mp p j)] at g
      exact g
  let i : Fin n := ⟨r - z, by omega⟩
  obtain ⟨c, hc, s⟩ := h
  let u : Fin n → Q := fun j => if j = i then g ((c i.val + 1) % m) else t j
  have tu : Turn m g i t u := ⟨c i.val, (hc i).1, (hc i).2, if_pos rfl, fun j ji => if_neg ji⟩
  refine ⟨i, u, tu, ?_⟩
  obtain ⟨c', hc', s'⟩ := Sums.turn w (d := d) (z := z) ⟨c, hc, s⟩ tu
  refine ⟨c', hc', fun j hj => ?_⟩
  have e := s' j hj
  have iz : i.val + z = r := Nat.sub_add_cancel zr
  rw [iz] at e
  have g := gap (digit_lt mp p j) (digit_lt mp q j)
  rw [← hr j hj] at g
  exact e.trans g

/-- The network of wheels for a puzzle. -/
theorem turning (A : K → Q → Q → Prop) {k : K} (w : Wheel (A k) m g) {N : Nat}
    (big : N + 1 ≤ m ^ d) (all : m ^ d ≤ n + z) (Z : Puzzle (Fin (N + 1)) B)
    (self : z = 0 ∨ (z = 1 ∧ ∀ b p, Z.press b p ≠ some p)) :
    ∃ (W : Puzzle (Fin n → Q) B) (read : (Fin n → Q) → Fin (N + 1)),
      Obeys W (fun t u => ∃ i, Turn m g i t u) ∧
      Carries W (fun t => ∃ p : Fin (N + 1), Sums m d z g (digit m p.val) t) read Z ∧
      ∀ (p : Fin (N + 1)) t, Sums m d z g (digit m p.val) t → read t = p := by
  have mp : 0 < m := Nat.lt_of_lt_of_le (by decide) w.two
  have inside : ∀ p : Fin (N + 1), p.val < m ^ d := fun p => Nat.lt_of_lt_of_le p.isLt big
  have zero : Sums m d z g (digit m 0) (fun _ : Fin n => g 0) := by
    refine ⟨fun _ => 0, fun _ => ⟨mp, rfl⟩, fun j _ => ?_⟩
    rw [zero_digit]
    have : ∀ n, sum n (fun i => digit m (i + z) j * 0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => show sum n _ + _ * 0 = 0; rw [ih]; rfl
    rw [this, Nat.zero_mod]
  refine build (M := fun t u => ∃ i, Turn m g i t u)
    (Shows := fun (p : Fin (N + 1)) t => Sums m d z g (digit m p.val) t) Z ?_ ?_ ?_
  · intro p
    by_cases p0 : p.val = 0
    · refine ⟨fun _ => g 0, ?_⟩
      show Sums m d z g (digit m p.val) _
      rw [p0]; exact zero
    · obtain ⟨_, u, _, h⟩ := turn_to w all (p := 0) (q := p.val)
        (self.imp id fun h => ⟨h.1, fun e => p0 e.symm⟩) (inside 0) (inside p) zero
      exact ⟨u, h⟩
  · intro p q t hp hq
    exact Fin.eq_of_val_eq (same_digits d _ _ (inside p) (inside q) (hp.unique w hq))
  · intro b p t q h z'
    obtain ⟨i, u, tu, s⟩ := turn_to w all (p := p.val) (q := q.val)
      (self.imp id fun h => ⟨h.1, fun e => h.2 b p (by rw [z', Fin.eq_of_val_eq e])⟩)
      (inside p) (inside q) h
    exact ⟨u, ⟨i, tu⟩, s⟩

theorem Turn.one {A : K → Q → Q → Prop} {k : K} (w : Wheel (A k) m g) {t u : Fin n → Q}
    (h : ∃ i, Turn m g i t u) : OneMoves A (fun _ => k) t u := by
  obtain ⟨i, c, cm, tc, uc, rest⟩ := h
  exact ⟨i, by rw [tc, uc]; exact w.turn c cm, rest⟩

end Turning

/-- A part with a wheel of `m` places is enough. `m ^ d` parts carry every puzzle with at most
`m ^ d` positions, and every press turns exactly one part by one place. -/
theorem one_size (A : K → Q → Q → Prop) {k : K} {m : Nat} {g : Nat → Q} (w : Wheel (A k) m g)
    {N d : Nat} (big : N + 1 ≤ m ^ d) (Z : Puzzle (Fin (N + 1)) B) :
    Built (OneMoves A) False (m ^ d) Z := by
  obtain ⟨W, read, o, c, _⟩ := turning (n := m ^ d) (z := 0) A w big (Nat.le_refl _) Z (.inl rfl)
  exact ⟨Fin (m ^ d), inferInstance, fun _ => k, W, _, read, numbers_length _,
    fun b t u h => Turn.one w (o b t u h), c, False.elim⟩

/-- **Matching positions, one part at a time.** A finite list of finite parts is enough exactly when
one of them can leave a place and come back to it. -/
theorem match_one_at_a_time (A : K → Q → Q → Prop) [Listed Q] : Enough (OneMoves A) False ↔
    ∃ k a b, a ≠ b ∧ A k a b ∧ Path (A k) b a := by
  constructor
  · intro h
    obtain ⟨n, I, l, kind, W, legal, read, _, o, c, _⟩ := h 1 Bool keepOrFlip
    obtain ⟨t, lt, back⟩ := legal_return c 0
    obtain ⟨u, wu, ru⟩ := press_some (b := true) c lt rfl
    obtain ⟨i, hi, rest⟩ := o _ _ _ wu
    have part : ∀ x y, (∃ b, W.press b x = some y) → Path (A (kind i)) (x i) (y i) := by
      rintro x y ⟨b, hb⟩
      obtain ⟨j, hj, r⟩ := o b x y hb
      by_cases ij : i = j
      · rw [ij]; exact .step .stay hj
      · rw [r i ij]; exact .stay
    refine ⟨kind i, t i, u i, ?_, hi, path_part part (back u (.step .stay ⟨_, wu⟩))⟩
    intro e
    have : u = t := funext fun j => by
      by_cases ji : j = i
      · rw [ji, e]
      · exact rest j ji
    rw [this] at ru
    have : ∀ p : Fin 2, p ≠ 1 - p := by decide
    exact this _ ru
  · rintro ⟨k, a, b, ne, ab, ba⟩ N B Z
    obtain ⟨m, g, w⟩ := wheel ne ab ba
    exact ⟨_, one_size A w (d := N)
      (Nat.le_trans (below_two_pow N) (Nat.pow_le_pow_left w.two N)) Z⟩

/-! ## 8. Coins: the exact number of two-position parts -/

/-- The steps of a coin. It can only be turned over. -/
def coin : Unit → Bool → Bool → Prop := fun _ x y => x ≠ y

theorem coin_wheel : Wheel (coin ()) 2 (fun i => i == 1) := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro i j hi hj h
    have : ∀ i j : Fin 2, (i.val == 1) = (j.val == 1) → i.val = j.val := by decide
    exact this ⟨i, hi⟩ ⟨j, hj⟩ h
  · intro i hi
    have : ∀ i : Fin 2, ¬ (i.val == 1) = ((i.val + 1) % 2 == 1) := by decide
    exact this ⟨i, hi⟩

/-- **Coins are enough.** Take a puzzle with at most `2 ^ d` positions in which every move changes
the position. Then `2 ^ d - 1` coins carry it, and every press turns over exactly one coin. -/
theorem coins (d N : Nat) (big : N + 1 ≤ 2 ^ d) (Z : Puzzle (Fin (N + 1)) B)
    (changes : ∀ b p, Z.press b p ≠ some p) : Built (OneMoves coin) False (2 ^ d - 1) Z := by
  have pos : 0 < 2 ^ d := Nat.pos_pow_of_pos d (by decide)
  obtain ⟨W, read, o, c, _⟩ := turning (n := 2 ^ d - 1) (z := 1) coin coin_wheel big (by omega) Z
    (.inr ⟨rfl, changes⟩)
  exact ⟨Fin (2 ^ d - 1), inferInstance, fun _ => (), W, _, read, numbers_length _,
    fun b t u h => Turn.one coin_wheel (o b t u h), c, False.elim⟩

/-- **Fewer coins are not enough.** If every position leads to every other one in one move and one
press changes one two-position part, there are at least `N - 1` parts, whatever steps the parts
allow. -/
theorem coins_least {A : K → Bool → Bool → Prop} {copy : Prop} {N n : Nat}
    (h : Built (OneMoves A) copy n (goTo N)) : N - 1 ≤ n := by
  obtain ⟨I, l, kind, W, legal, read, len, o, c, _⟩ := h
  by_cases small : N ≤ 1
  · omega
  obtain ⟨t, lt, rt⟩ := c.shows ⟨0, by omega⟩
  have go : ∀ x, ∃ i, ∀ h : x + 1 < N, ∃ u, read u = ⟨x + 1, h⟩ ∧ u i ≠ t i ∧
      ∀ j, j ≠ i → u j = t j := by
    intro x
    by_cases h : x + 1 < N
    · obtain ⟨u, wu, ru⟩ := press_some (b := ⟨x + 1, h⟩) (q := ⟨x + 1, h⟩) c lt (by
        rw [rt]
        apply goTo_press
        intro e
        exact Nat.succ_ne_zero x (congrArg Fin.val e).symm)
      obtain ⟨i, _, rest⟩ := o _ _ _ wu
      refine ⟨i, fun h' => ⟨u, ru, ?_, rest⟩⟩
      intro e
      have : u = t := funext fun j => by
        by_cases ji : j = i
        · rw [ji, e]
        · exact rest j ji
      rw [this, rt] at ru
      exact absurd (congrArg Fin.val ru) (Nat.ne_of_lt (Nat.succ_pos x))
    · obtain ⟨u, wu, _⟩ := press_some (b := ⟨1, by omega⟩) (q := ⟨1, by omega⟩) c lt (by
        rw [rt]
        apply goTo_press
        intro e
        exact Nat.zero_ne_one (congrArg Fin.val e))
      obtain ⟨i, _⟩ := o _ _ _ wu
      exact ⟨i, fun h' => absurd h' h⟩
  rw [← len]
  refine room_list l.all (N - 1) (fun x => Classical.choose (go x)) (fun _ _ => l.complete _) ?_
  intro x y hx hy e
  obtain ⟨u, ru, au, bu⟩ := Classical.choose_spec (go x) (by omega)
  obtain ⟨v, rv, av, bv⟩ := Classical.choose_spec (go y) (by omega)
  have e' : Classical.choose (go x) = Classical.choose (go y) := e
  rw [← e'] at av bv
  have : u = v := by
    funext j
    by_cases ji : j = Classical.choose (go x)
    · rw [ji]
      generalize u (Classical.choose (go x)) = p at au
      generalize v (Classical.choose (go x)) = q at av
      generalize t (Classical.choose (go x)) = r at au av
      cases p <;> cases q <;> cases r <;> simp_all
    · rw [bu j ji, bv j ji]
  rw [this, rv] at ru
  have := congrArg Fin.val ru
  simp at this
  exact this.symm

/-! ## 9. Moves that can be undone -/

/-- From every arrangement in `legal`, each press can be undone by some press. -/
def Undoable (Z : Puzzle S B) (legal : S → Prop) : Prop :=
  ∀ b p q, legal p → Z.press b p = some q → ∃ b', Z.press b' q = some p

/-- A network in which every press can be undone carries only puzzles of this kind. -/
theorem undoable_of_carries {W : Puzzle T B} {legal : T → Prop} {read : T → S} {Z : Puzzle S B}
    (c : Carries W legal read Z) (h : Undoable W legal) : Undoable Z fun _ => True := by
  intro b p q _ e
  obtain ⟨t, lt, rt⟩ := c.shows p
  obtain ⟨u, wu, ru⟩ := press_some (b := b) (q := q) c lt (by rw [rt]; exact e)
  obtain ⟨b', hb⟩ := h b t u lt wu
  refine ⟨b', ?_⟩
  have s := c.same b' u (c.stays b t u lt wu)
  rw [hb, ru] at s
  rw [← s, ← rt]; rfl

/-- A network for `Z` in which every press can be undone. -/
def BuiltUndoable (A : K → Q → Q → Prop) (Z : Puzzle S B) : Prop :=
  ∃ (I : Type) (_ : Listed I) (kind : I → K) (W : Puzzle (I → Q) B) (legal : (I → Q) → Prop)
    (read : (I → Q) → S), Obeys W (OneMoves A kind) ∧ Carries W legal read Z ∧ Undoable W legal

/-- **Moves that can be undone, one part at a time.** A list of parts carries every finite puzzle
whose moves can be undone, by networks whose moves can be undone, exactly when one of the parts can
go from one place to another and straight back. -/
theorem match_undoable (A : K → Q → Q → Prop) :
    (∀ (N : Nat) (B : Type) (Z : Puzzle (Fin (N + 1)) B), Undoable Z (fun _ => True) →
      BuiltUndoable A Z) ↔ ∃ k a b, a ≠ b ∧ A k a b ∧ A k b a := by
  constructor
  · intro h
    have fine : Undoable keepOrFlip fun _ => True := by
      intro b p q _ e
      refine ⟨b, ?_⟩
      have : ∀ (b : Bool) (p q : Fin 2), (if b then 1 - p else p) = q →
          (if b then 1 - q else q) = p := by decide
      exact congrArg some (this b p q (Option.some.inj e))
    obtain ⟨I, _, kind, W, legal, read, o, c, back⟩ := h 1 Bool keepOrFlip fine
    obtain ⟨t, lt, rt⟩ := c.shows 0
    obtain ⟨u, wu, ru⟩ := press_some (b := true) (q := 1) c lt (by rw [rt]; rfl)
    obtain ⟨b', hb⟩ := back _ _ _ lt wu
    obtain ⟨i, hi, rest⟩ := o _ _ _ wu
    obtain ⟨j, hj, _⟩ := o _ _ _ hb
    have ne : t i ≠ u i := by
      intro e
      have : u = t := funext fun x => by
        by_cases xi : x = i
        · rw [xi, e]
        · exact rest x xi
      rw [this, rt] at ru
      exact absurd ru (by decide)
    by_cases ij : j = i
    · rw [ij] at hj
      exact ⟨kind i, t i, u i, ne, hi, hj⟩
    · -- the way back moves the same part, since every other part already stands right
      rename_i r
      have := r i (fun e => ij e.symm)
      exact absurd this ne
  · rintro ⟨k, a, b, ne, ab, ba⟩ N B Z undo
    let g : Nat → Q := fun i => if i = 0 then a else b
    have w : Wheel (A k) 2 g := by
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro i j hi hj e
        by_cases i0 : i = 0 <;> by_cases j0 : j = 0
        · omega
        · have e' : (if i = 0 then a else b) = if j = 0 then a else b := e
          rw [if_pos i0, if_neg j0] at e'; exact absurd e' ne
        · have e' : (if i = 0 then a else b) = if j = 0 then a else b := e
          rw [if_neg i0, if_pos j0] at e'; exact absurd e'.symm ne
        · omega
      · intro i hi
        by_cases i0 : i = 0
        · rw [i0]; exact ab
        · rw [show i = 1 by omega]; exact ba
    obtain ⟨W, read, o, c, rd⟩ := turning (n := 2 ^ N) (z := 0) A w (below_two_pow N)
      (Nat.le_refl _) Z (.inl rfl)
    refine ⟨Fin (2 ^ N), inferInstance, fun _ => k, W, _, read, fun b t u h => Turn.one w (o b t u h),
      c, ?_⟩
    rintro b t u ⟨p, hp⟩ wu
    obtain ⟨q, hq⟩ := c.stays b t u ⟨p, hp⟩ wu
    have z : Z.press b p = some q := by
      have s := c.same b t ⟨p, hp⟩
      rw [wu, rd p t hp] at s
      rw [← s, ← rd q u hq]; rfl
    obtain ⟨b', hb⟩ := undo b p q trivial z
    obtain ⟨v, wv, rv⟩ := press_some (b := b') (q := p) c (c.stays b t u ⟨p, hp⟩ wu)
      (by rw [rd q u hq]; exact hb)
    obtain ⟨p', hp'⟩ := c.stays b' u v ⟨q, hq⟩ wv
    have pp : p' = p := by rw [← rd p' v hp', rv]
    rw [pp] at hp'
    refine ⟨b', ?_⟩
    rw [wv]
    congr 1
    obtain ⟨i, ti⟩ := o b t u wu
    obtain ⟨j, tj⟩ := o b' u v wv
    have e1 := (hp.turn w ti).unique w hq
    have e2 := (hq.turn w tj).unique w hp'
    have ij : i = j := by
      apply Fin.eq_of_val_eq
      refine same_digits (m := 2) N _ _ i.isLt j.isLt fun x hx => ?_
      have a1 := e1 x hx
      have a2 := e2 x hx
      have b3 := digit_lt (m := 2) (by decide) i.val x
      have b4 := digit_lt (m := 2) (by decide) j.val x
      simp only [Nat.add_zero] at a1 a2
      omega
    obtain ⟨e, em, te, ue, r1⟩ := ti
    obtain ⟨f, fm, uf, vf, r2⟩ := tj
    rw [← ij] at uf vf r2
    have ef : (e + 1) % 2 = f := w.apart _ _ (Nat.mod_lt _ (by decide)) fm (ue.symm.trans uf)
    funext x
    by_cases xi : x = i
    · rw [xi, vf, te, show (f + 1) % 2 = e by omega]
    · rw [r2 x xi, r1 x xi]

/-! ## 10. Without circles of looking -/

/-- The wheel with three positions. Its one button turns it by one position. -/
def threeWheel : Puzzle (Fin 3) Unit := ⟨fun _ p => some (p + 1)⟩

/-- No circle of looking. What part `i` does is settled by the button, by its own place and by the
places of the parts before it. Parts may move at the same time and in any way. -/
def NoCircle {n : Nat} (W : Puzzle (Fin n → Q) B) (legal : (Fin n → Q) → Prop) : Prop :=
  ∀ b t t' u u', legal t → legal t' → W.press b t = some u → W.press b t' = some u' →
    ∀ i : Fin n, (∀ j : Fin n, j.val ≤ i.val → t j = t' j) → u i = u' i

/-- **Without a circle of looking two-position parts are not enough.** No number of them carries the
wheel with three positions. -/
theorem circle_needed {n : Nat} {W : Puzzle (Fin n → Bool) Unit} {legal : (Fin n → Bool) → Prop}
    {read : (Fin n → Bool) → Fin 3} (c : Carries W legal read threeWheel) : ¬ NoCircle W legal := by
  intro free
  obtain ⟨t0, l0, _⟩ := c.shows 0
  have next : ∀ t : {t // legal t}, ∃ u : {t // legal t}, W.press () t.1 = some u.1 ∧
      read u.1 = read t.1 + 1 := by
    rintro ⟨t, lt⟩
    obtain ⟨u, wu, ru⟩ := press_some (b := ()) c lt rfl
    exact ⟨⟨u, c.stays _ _ _ lt wu⟩, wu, ru⟩
  let x : Nat → {t // legal t} := fun r => Nat.rec ⟨t0, l0⟩ (fun _ t => Classical.choose (next t)) r
  have xs : ∀ r, W.press () (x r).1 = some (x (r + 1)).1 ∧ read (x (r + 1)).1 = read (x r).1 + 1 :=
    fun r => Classical.choose_spec (next (x r))
  -- agreement on the first parts is kept
  have keep : ∀ m r r', (∀ j : Fin n, j.val < m → (x r).1 j = (x r').1 j) →
      ∀ k, ∀ j : Fin n, j.val < m → (x (r + k)).1 j = (x (r' + k)).1 j := by
    intro m r r' h k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro j hj
      exact free () _ _ _ _ (x (r + k)).2 (x (r' + k)).2 (xs _).1 (xs _).1 j
        fun i hi => ih i (Nat.lt_of_le_of_lt hi hj)
  have cycle : ∀ m, m ≤ n → ∃ s, ∀ r, s ≤ r → ∀ j : Fin n, j.val < m →
      (x (r + 2 ^ m)).1 j = (x r).1 j := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro mn
      obtain ⟨s, hs⟩ := ih (by omega)
      have pw : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      let e : Fin n := ⟨m, mn⟩
      -- two equal settings of the first parts stay equal
      have from_ : ∀ r k, s ≤ r → (∀ j : Fin n, j.val < m + 1 → (x (r + k)).1 j = (x r).1 j) →
          ∀ r', r ≤ r' → ∀ j : Fin n, j.val < m + 1 → (x (r' + k)).1 j = (x r').1 j := by
        intro r k _ h r' rr j hj
        have := keep (m + 1) _ _ h (r' - r) j hj
        rw [show r + k + (r' - r) = r' + k by omega, show r + (r' - r) = r' by omega] at this
        exact this
      have join : ∀ r k, (∀ j : Fin n, j.val < m → (x (r + k)).1 j = (x r).1 j) →
          (x (r + k)).1 e = (x r).1 e →
          ∀ j : Fin n, j.val < m + 1 → (x (r + k)).1 j = (x r).1 j := by
        intro r k h h' j hj
        by_cases jm : j.val = m
        · rw [show j = e from Fin.eq_of_val_eq jm]; exact h'
        · exact h j (by omega)
      have p1 := hs s (Nat.le_refl _)
      have p2 := hs (s + 2 ^ m) (Nat.le_add_right _ _)
      have three : ∀ p q r : Bool, q = p ∨ r = q ∨ r = p := by decide
      rcases three ((x s).1 e) ((x (s + 2 ^ m)).1 e) ((x (s + 2 ^ m + 2 ^ m)).1 e) with h | h | h
      · refine ⟨s, fun r hr j hj => ?_⟩
        have f := from_ s _ (Nat.le_refl _) (join _ _ p1 h)
        rw [pw, ← Nat.add_assoc, f _ (Nat.le_trans hr (Nat.le_add_right _ _)) j hj, f r hr j hj]
      · refine ⟨s + 2 ^ m, fun r hr j hj => ?_⟩
        have f := from_ (s + 2 ^ m) _ (Nat.le_add_right _ _) (join _ _ p2 h)
        rw [pw, ← Nat.add_assoc, f _ (Nat.le_trans hr (Nat.le_add_right _ _)) j hj, f r hr j hj]
      · refine ⟨s, fun r hr j hj => ?_⟩
        rw [pw]
        refine from_ s (2 ^ m + 2 ^ m) (Nat.le_refl _) (join _ _ (fun j hj => ?_) ?_) r hr j hj
        · rw [← Nat.add_assoc, p2 j hj, p1 j hj]
        · rw [← Nat.add_assoc]; exact h
  obtain ⟨s, hs⟩ := cycle n (Nat.le_refl _)
  have same : (x (s + 2 ^ n)).1 = (x s).1 := funext fun j => hs s (Nat.le_refl _) j j.isLt
  have count : ∀ k, (read (x (s + k)).1).val = ((read (x s).1).val + k) % 3 := by
    intro k
    induction k with
    | zero => exact (Nat.mod_eq_of_lt (read (x s).1).isLt).symm
    | succ k ih =>
      rw [← Nat.add_assoc, (xs (s + k)).2]
      show ((read (x (s + k)).1).val + 1) % 3 = _
      omega
  have h := count (2 ^ n)
  rw [same] at h
  have odd : ∀ n, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have := odd n
  have := (read (x s).1).isLt
  omega

/-! ## 11. The joint statement -/

/-- **Circles of looking are what makes a finite list of parts enough.**

1. With circles, coins carry every finite button puzzle, one press for one press, and each press
   turns over exactly one coin. For a puzzle with at most `2 ^ d` positions whose moves all change
   the position, `2 ^ d - 1` coins are enough. This is the least number if the puzzle has `2 ^ d`
   positions and leads from every position to every other one.
2. Without circles, no number of two-position parts of any kinds carries the wheel with three
   positions, even if all of them may move at every press. -/
theorem circles_are_enough_and_needed :
    (Enough (OneMoves coin) False ∧
      (∀ (B : Type) (d N : Nat) (Z : Puzzle (Fin (N + 1)) B), N + 1 ≤ 2 ^ d →
        (∀ b p, Z.press b p ≠ some p) → Built (OneMoves coin) False (2 ^ d - 1) Z) ∧
      ∀ d n, Built (OneMoves coin) False n (goTo (2 ^ d)) → 2 ^ d - 1 ≤ n) ∧
    ∀ (n : Nat) (W : Puzzle (Fin n → Bool) Unit) (legal : (Fin n → Bool) → Prop)
      (read : (Fin n → Bool) → Fin 3), Carries W legal read threeWheel → ¬ NoCircle W legal := by
  have : Listed Bool := ⟨[true, false], fun b => by cases b <;> simp⟩
  exact ⟨⟨(match_one_at_a_time coin).2 ⟨(), false, true, Bool.noConfusion, Bool.noConfusion,
    .step .stay (Bool.noConfusion : true ≠ false)⟩, fun B d N Z big => coins d N big Z, fun _ _ h => coins_least h⟩,
    fun _ _ _ _ c => circle_needed c⟩

end WiredParts

#print axioms WiredParts.exact_together
#print axioms WiredParts.exact_never
#print axioms WiredParts.match_together
#print axioms WiredParts.match_one_at_a_time
#print axioms WiredParts.match_undoable
#print axioms WiredParts.coins_least
#print axioms WiredParts.circles_are_enough_and_needed
