-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace SelfMovers
open Motion

variable {V : Type}

/-! ### Momentum -/

/-- A track. Its places are joined by links, and every place has a height in whole units. -/
structure Track (V : Type) where
  link : V → V → Prop
  both : ∀ {x y}, link x y → link y x
  height : V → Nat

/-- There is a way from `x` to `y` that never goes higher than `c`. -/
inductive Track.Under (K : Track V) (c : Nat) (x : V) : V → Prop
  | here : K.Under c x x
  | on {y z} : K.Under c x y → K.link y z → K.height z ≤ c → K.Under c x z

/-- What a ball can do that starts at `x` with the energy `e`. Height and speed together make up the
energy. Without friction it stays the same while the ball rolls, and the ball reaches a place
exactly when it has enough energy for its height. A push adds `F` units. The number counts the
pushes. At a junction and at a turning point the ball may take any way, so this is what it can get
to and not where it must go. -/
inductive Track.Roll (K : Track V) (F : Nat) (x : V) (e : Nat) : Nat → V → Nat → Prop
  | start : K.Roll F x e 0 x e
  | roll {r y z a} : K.Roll F x e r y a → K.link y z → K.height z ≤ a → K.Roll F x e r z a
  | push {r y a} : K.Roll F x e r y a → K.Roll F x e (r + 1) y (a + F)

section track

variable {K : Track V} {x y z : V} {c d : Nat}

theorem Track.Under.trans (p : K.Under c x y) (q : K.Under c y z) : K.Under c x z := by
  induction q with
  | here => exact p
  | on _ l h ih => exact .on ih l h

theorem Track.Under.up (le : c ≤ d) (p : K.Under c x y) : K.Under d x y := by
  induction p with
  | here => exact .here
  | on _ l h ih => exact .on ih l (Nat.le_trans h le)

theorem Track.Under.back (h : K.height x ≤ c) (p : K.Under c x y) : K.Under c y x := by
  have : K.height y ≤ c ∧ K.Under c y x := by
    induction p with
    | here => exact ⟨h, .here⟩
    | on _ l h' ih => exact ⟨h', (Track.Under.on .here (K.both l) ih.1).trans ih.2⟩
  exact this.2

theorem Track.Under.low (h : K.height x ≤ c) (p : K.Under c x y) : K.height y ≤ c := by
  cases p with
  | here => exact h
  | on _ _ h => exact h

/-- **Momentum adds up effort.** With `r` pushes of size `F` the ball gets exactly to the places
that can be reached without going higher than its first energy plus `r` times `F`. It does not
matter when and where the pushes come. From rest the first energy is the height of the start. -/
theorem roll_iff (K : Track V) (F : Nat) (x y : V) (e r : Nat) :
    (∃ a, K.Roll F x e r y a) ↔ K.Under (e + r * F) x y := by
  constructor
  · intro ⟨a, p⟩
    have : a = e + r * F ∧ K.Under (e + r * F) x y := by
      induction p with
      | start => exact ⟨by omega, .here⟩
      | roll _ l h ih => exact ⟨ih.1, .on ih.2 l (by rw [← ih.1]; exact h)⟩
      | @push r y a _ ih =>
        have e : (r + 1) * F = r * F + F := Nat.succ_mul r F
        exact ⟨by omega, ih.2.up (by omega)⟩
    exact this.2
  · intro p
    have first : ∀ r, K.Roll F x e r x (e + r * F) := by
      intro r
      induction r with
      | zero => rw [Nat.zero_mul]; exact .start
      | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact .push ih
    refine ⟨e + r * F, ?_⟩
    induction p with
    | here => exact first r
    | on _ l h ih => exact .roll ih l h

/-- The places that a ball can get to from rest at `x` without a push. -/
def Track.Falls (K : Track V) (x y : V) : Prop := K.Under (K.height x) x y

/-- **Nested regions.** If two starts share one place that both can get to, then the higher start
gets to everything that the lower one gets to, and also to the lower start. So the regions of two
starts lie one in the other, or they have nothing in common. -/
theorem nested (K : Track V) (hx : K.Falls x z) (hy : K.Falls y z)
    (le : K.height x ≤ K.height y) : K.Falls y x ∧ ∀ w, K.Falls x w → K.Falls y w := by
  have h : K.Falls y x := hy.trans ((hx.back (Nat.le_refl _)).up le)
  exact ⟨h, fun w p => h.trans (p.up le)⟩

end track

open Classical in
/-- How many members of the list have the property. -/
noncomputable def count (p : V → Prop) : List V → Nat
  | [] => 0
  | v :: l => count p l + if p v then 1 else 0

theorem count_le {p q : V → Prop} (h : ∀ v, p v → q v) : ∀ l : List V, count p l ≤ count q l
  | [] => Nat.le_refl _
  | v :: l => by
    have := count_le h l
    unfold count
    by_cases a : p v
    · rw [if_pos a, if_pos (h v a)]; omega
    · rw [if_neg a]; omega

theorem count_lt {p q : V → Prop} (h : ∀ v, p v → q v) {w : V} (no : ¬ p w) (yes : q w) :
    ∀ l : List V, w ∈ l → count p l < count q l
  | [], m => absurd m (List.not_mem_nil _)
  | v :: l, m => by
    have le := count_le h l
    unfold count
    rcases List.mem_cons.1 m with e | m
    · subst e
      rw [if_neg no, if_pos yes]
      omega
    · have lt := count_lt h no yes l m
      by_cases a : p v
      · rw [if_pos a, if_pos (h v a)]; omega
      · rw [if_neg a]; omega

/-- **Which one-way filters gravity makes.** A relation between finitely many places says which
place can be reached from rest at which other place on some track if and only if three things hold.
Every place reaches itself. What is reached from a reached place is reached. And of two places that
reach a common third one, one reaches the other. -/
theorem filter_iff [Listed V] (R : V → V → Prop) :
    (∃ K : Track V, ∀ x y, K.Falls x y ↔ R x y) ↔
      (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
      ∀ x y z, R x z → R y z → R x y ∨ R y x := by
  constructor
  · intro ⟨K, h⟩
    refine ⟨fun x => (h x x).1 .here, fun x y z a b => ?_, fun x y z a b => ?_⟩
    · have a := (h x y).2 a
      have b := (h y z).2 b
      exact (h x z).1 (a.trans (b.up (a.low (Nat.le_refl _))))
    · have a := (h x z).2 a
      have b := (h y z).2 b
      rcases Nat.le_total (K.height x) (K.height y) with le | le
      · exact .inr ((h y x).1 (nested K a b le).1)
      · exact .inl ((h x y).1 (nested K b a le).1)
  · intro ⟨refl, trans, comp⟩
    let K : Track V := ⟨fun x y => R x y ∨ R y x, fun h => h.symm, fun x => count (R x) Listed.all⟩
    have mono : ∀ x y, R x y → K.height y ≤ K.height x := fun x y h =>
      count_le (fun z => trans x y z h) _
    -- of two comparable places the one that is not higher is reached
    have down : ∀ x y, R y x → K.height y ≤ K.height x → R x y := by
      intro x y h le
      refine Classical.byContradiction fun no => ?_
      have := count_lt (fun z => trans y x z h) no (refl y) Listed.all (Listed.complete y)
      exact absurd le (Nat.not_le.2 this)
    refine ⟨K, fun x y => ⟨fun p => ?_, fun h => .on .here (.inl h) (mono x y h)⟩⟩
    have q : K.Under (K.height x) x y := p
    clear p
    induction q with
    | here => exact refl x
    | @on y z _ l le ih =>
      rcases l with l | l
      · exact trans x y z ih l
      · rcases comp x z y ih l with h | h
        · exact h
        · exact down x z h le

/-! ### With and without a running start -/

/-- The ball comes to rest after every push, and it may rest only at certain places. Then every
push starts from nothing. -/
inductive Track.Stops (K : Track V) (F : Nat) (rest : V → Prop) (x : V) : Nat → V → Prop
  | start : K.Stops F rest x 0 x
  | push {r y z} : K.Stops F rest x r y → K.Under (K.height y + F) y z → rest z →
      K.Stops F rest x (r + 1) z

/-- **Without momentum effort does not add up.** Let all resting places of a region lie at height
`c` or lower, and let every way out of the region lead over a place higher than `c + F`. Then a
ball that comes to rest after every push never leaves the region, however often it is pushed. -/
theorem stops_inside (K : Track V) (F c : Nat) (rest A : V → Prop) (x : V) (inside : A x)
    (low : K.height x ≤ c) (floor : ∀ y, A y → rest y → K.height y ≤ c)
    (wall : ∀ y z, A y → K.link y z → ¬ A z → c + F < K.height z) {n : Nat} {y : V}
    (p : K.Stops F rest x n y) : A y := by
  have : A y ∧ K.height y ≤ c := by
    induction p with
    | start => exact ⟨inside, low⟩
    | @push _ y z _ u h ih =>
      have : A z := by
        clear h
        induction u with
        | here => exact ih.1
        | @on a b _ l le ih' =>
          refine Classical.byContradiction fun no => ?_
          have := wall a b ih' l no
          have := ih.2
          omega
      exact ⟨this, floor z this h⟩
  exact this.1

/-- Two cups with a hump between them. -/
inductive Spot
  | cup
  | hump
  | far

/-- The cups are at height 0, and the hump is at height `H`. -/
def cups (H : Nat) : Track Spot where
  link := fun x y => (x = .hump ∧ y ≠ .hump) ∨ (x ≠ .hump ∧ y = .hump)
  both := fun h => h.symm.imp And.symm And.symm
  height := fun x => match x with
    | .hump => H
    | _ => 0

theorem cups_under (H c : Nat) : (cups H).Under c .cup .far ↔ H ≤ c := by
  constructor
  · intro p
    have all : ∀ y, (cups H).Under c .cup y → y = .cup ∨ H ≤ c := by
      intro y p
      induction p with
      | here => exact .inl rfl
      | @on y z _ l h ih =>
        rcases ih with e | h'
        · rcases l with l | l
          · rw [e] at l; cases l.1
          · rw [l.2] at h; exact .inr h
        · exact .inr h'
    rcases all _ p with e | h
    · cases e
    · exact h
  · intro h
    exact .on (.on .here (.inr ⟨fun e => (by cases e), rfl⟩) h) (.inl ⟨rfl, fun e => (by cases e)⟩)
      (Nat.zero_le _)

/-- **A running start.** A ball lies in a cup, and a hump of height `H` keeps it from the other cup.
With momentum it gets across with `r` pushes of size `F` exactly if `H` is at most `r` times `F`. If
it comes to rest in a cup after every push, then it gets across only if one push is enough. -/
theorem running_start (H F : Nat) :
    (∀ r, (∃ a, (cups H).Roll F .cup 0 r .far a) ↔ H ≤ r * F) ∧
    ((∃ r, (cups H).Stops F (fun y => y ≠ .hump) .cup r .far) ↔ H ≤ F) := by
  refine ⟨fun r => by rw [roll_iff, Nat.zero_add, cups_under], ⟨?_, fun h => ⟨1, ?_⟩⟩⟩
  · intro ⟨r, p⟩
    refine Classical.byContradiction fun no => ?_
    have := stops_inside (cups H) F 0 (fun y => y ≠ .hump) (fun y => y = .cup) .cup rfl
      (Nat.le_refl _) (fun y e _ => by rw [e]; exact Nat.le_refl _) (fun y z e l _ => by
        rcases l with l | l
        · rw [e] at l; cases l.1
        · rw [l.2]; show 0 + F < H; omega) p
    cases this
  · refine .push .start ?_ fun e => by cases e
    exact ((cups_under H _).2 (by show H ≤ 0 + F; omega))

/-- **What the speed remembers.** Take any machine that is pushed again and again and gives a sign
exactly from the `H`-th push on. It has more than `H` states. So the ball and its hump do the work
of a part with `H + 1` places. -/
theorem counter_states {S : Type} [Listed S] (s : Nat → S) (push : S → S) (sign : S → Prop)
    (H : Nat) (next : ∀ r, s (r + 1) = push (s r)) (exact : ∀ r, sign (s r) ↔ H ≤ r) :
    H < size S := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List S) s fun _ _ => Listed.complete _
  have shift : ∀ d, s (i + d) = s (j + d) := by
    intro d
    induction d with
    | zero => exact e
    | succ d ih => rw [← Nat.add_assoc, next, ih, ← next]; rfl
  have le : j ≤ size S := le
  have h := (exact (j + (H - j))).2 (by omega)
  rw [← shift] at h
  have := (exact _).1 h
  omega

/-- The ball as a mechanism when pushes are free and nobody counts them. What is seen is the place
of the ball. -/
def Track.ball (K : Track V) (F : Nat) : Mech V where
  State := { a : V × Nat // K.height a.1 ≤ a.2 }
  step := fun a b => (K.link a.1.1 b.1.1 ∧ b.1.2 = a.1.2) ∨ (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 + F)
  look := fun a => a.1.1

/-- **Free pushes make all humps vanish.** If pushes cost nothing and nobody counts them, then the
ball plays like a walker on the flat track. Then momentum adds nothing, and every step can be taken
back. -/
theorem free_pushes (K : Track V) (F : Nat) (pos : 0 < F) :
    Alike (K.ball F) ⟨V, K.link, id⟩ := by
  refine ⟨fun a v => v = a.1.1, Match.of_steps (fun r => r) ?_ ?_, fun a => ⟨_, rfl⟩,
    fun v => ⟨⟨(v, K.height v), Nat.le_refl _⟩, rfl⟩⟩
  · intro a v b r h
    have r : v = a.1.1 := r
    subst r
    rcases h with h | h
    · obtain ⟨k, p, z | z⟩ := Mech.Play.one (M := ⟨V, K.link, id⟩) h.1
      · exact ⟨k, _, p, rfl, fun _ => z.1, fun e => absurd z.2 e⟩
      · exact ⟨k, _, p, rfl, fun e => absurd e z.2, fun _ => z.1⟩
    · exact ⟨0, _, .stay, h.1.symm, fun _ => rfl, fun e => absurd h.1 e⟩
  · intro a v w r h
    have r : v = a.1.1 := r
    subst r
    have more : ∀ n, ∃ b : (K.ball F).State, (K.ball F).Play a 0 b ∧ b.1.1 = a.1.1 ∧
        b.1.2 = a.1.2 + n * F := by
      intro n
      induction n with
      | zero => exact ⟨a, .stay, rfl, by omega⟩
      | succ n ih =>
        obtain ⟨b, p, e, e'⟩ := ih
        refine ⟨⟨(b.1.1, b.1.2 + F), Nat.le_trans b.2 (Nat.le_add_right _ _)⟩,
          .still p (.inr ⟨rfl, rfl⟩) rfl, e, ?_⟩
        show b.1.2 + F = a.1.2 + (n + 1) * F
        rw [Nat.succ_mul, e', Nat.add_assoc]
    obtain ⟨b, p, e, e'⟩ := more (K.height w)
    have high : K.height w ≤ b.1.2 := by
      have := Nat.mul_le_mul_left (K.height w) (show 1 ≤ F from pos)
      omega
    have go : (K.ball F).step b ⟨(w, b.1.2), high⟩ := .inl ⟨by rw [e]; exact h, rfl⟩
    by_cases same : w = a.1.1
    · exact ⟨0, _, .still p go (same.trans e.symm), rfl, fun _ => rfl, fun x => absurd same x⟩
    · exact ⟨1, _, .turn p go fun x => same (Eq.trans x e), rfl, fun x => absurd x same,
        fun _ => rfl⟩

/-! ### A ball that rolls by itself -/

/-- A ball on a straight track of places with heights `h`. It has the energy `E`, and nobody touches
it. At every tick it goes one place on in its direction. If that place is too high, then it turns
round. -/
def roller (h : Int → Nat) (E : Nat) : Timed Int where
  State := Int × Bool
  act := fun _ _ => False
  tick := fun a =>
    if a.2 then if h (a.1 + 1) ≤ E then (a.1 + 1, true) else (a.1, false)
    else if h (a.1 - 1) ≤ E then (a.1 - 1, false) else (a.1, true)
  look := Prod.fst

theorem roll_right (h : Int → Nat) (E : Nat) (x : Int) : ∀ n : Nat,
    (∀ i : Nat, i < n → h (x + i + 1) ≤ E) → (roller h E).after n (x, true) = (x + n, true) := by
  intro n
  induction n with
  | zero => intro _; rw [Int.ofNat_zero, Int.add_zero]; rfl
  | succ n ih =>
    intro low
    rw [after_succ, ih fun i hi => low i (by omega)]
    show (if h (x + n + 1) ≤ E then (x + n + 1, true) else (x + n, false)) = _
    rw [if_pos (low n (by omega)), Int.add_assoc]
    rfl

theorem roll_left (h : Int → Nat) (E : Nat) (x : Int) : ∀ n : Nat,
    (∀ i : Nat, i < n → h (x - i - 1) ≤ E) → (roller h E).after n (x, false) = (x - n, false) := by
  intro n
  induction n with
  | zero => intro _; rw [Int.ofNat_zero, Int.sub_zero]; rfl
  | succ n ih =>
    intro low
    rw [after_succ, ih fun i hi => low i (by omega)]
    show (if h (x - n - 1) ≤ E then (x - n - 1, false) else (x - n, true)) = _
    rw [if_pos (low n (by omega))]
    congr 1
    omega

/-- **A free ball sweeps its valley.** Let the places from `a` to `a + w` be low enough for the
energy of the ball, and let the next place on each side be too high. Then the ball visits exactly
these places. After `2 w + 2` ticks it is again where it was, with the same direction. So without
friction every chance comes again. -/
theorem sweep (h : Int → Nat) (E w : Nat) (a : Int) (low : ∀ i : Nat, i ≤ w → h (a + i) ≤ E)
    (left : E < h (a - 1)) (right : E < h (a + w + 1)) (i : Nat) (hi : i ≤ w) (d : Bool) :
    (roller h E).after (2 * w + 2) (a + i, d) = (a + i, d) ∧
    ∀ y, (∃ n, ((roller h E).after n (a + i, d)).1 = y) ↔ a ≤ y ∧ y ≤ a + w := by
  have low' : ∀ y : Int, a ≤ y → y ≤ a + w → h y ≤ E := by
    intro y l r
    obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - a by omega)
    have e : y = a + (j : Nat) := by omega
    rw [e]
    exact low _ (by omega)
  have up : ∀ (x : Int) (n : Nat), a ≤ x → x + n ≤ a + w →
      (roller h E).after n (x, true) = (x + n, true) := fun x n l r =>
    roll_right h E x n fun i hi => low' _ (by omega) (by omega)
  have down : ∀ (x : Int) (n : Nat), x ≤ a + w → a ≤ x - n →
      (roller h E).after n (x, false) = (x - n, false) := fun x n l r =>
    roll_left h E x n fun i hi => low' _ (by omega) (by omega)
  have top : (roller h E).tick (a + w, true) = (a + w, false) :=
    if_neg (Nat.not_le.2 right)
  have bottom : (roller h E).tick (a, false) = (a, true) := if_neg (Nat.not_le.2 left)
  -- once around from the low end
  have circle : (roller h E).after (2 * w + 2) (a, true) = (a, true) := by
    rw [show 2 * w + 2 = ((w + 1) + w) + 1 by omega, after_succ, after_add, after_succ,
      up a w (by omega) (by omega), top, down _ w (by omega) (by omega),
      show a + (w : Int) - w = a by omega, bottom]
  have from_low : ∀ m s, (roller h E).after m (a, true) = s →
      (roller h E).after (2 * w + 2) s = s := by
    intro m s e
    rw [← e, ← after_add, Nat.add_comm, after_add, circle]
  have on_way : ∃ m, (roller h E).after m (a, true) = (a + i, d) := by
    cases d with
    | true => exact ⟨i, up a i (by omega) (by omega)⟩
    | false =>
      refine ⟨(w + 1) + (w - i), ?_⟩
      rw [after_add, after_succ, up a w (by omega) (by omega), top,
        down _ _ (by omega) (by omega)]
      congr 1
      omega
  obtain ⟨m, hm⟩ := on_way
  refine ⟨from_low m _ hm, fun y => ⟨?_, ?_⟩⟩
  · intro ⟨n, e⟩
    subst e
    have all : ∀ n, a ≤ ((roller h E).after n (a + i, d)).1 ∧
        ((roller h E).after n (a + i, d)).1 ≤ a + w := by
      intro n
      induction n with
      | zero => exact ⟨show a ≤ a + i by omega, show a + i ≤ a + w by omega⟩
      | succ n ih =>
        rw [after_succ]
        generalize (roller h E).after n (a + i, d) = s at ih
        obtain ⟨x, b⟩ := s
        have ih : a ≤ x ∧ x ≤ a + w := ih
        cases b with
        | true =>
          show a ≤ (if h (x + 1) ≤ E then (x + 1, true) else (x, false)).1 ∧
            (if h (x + 1) ≤ E then (x + 1, true) else (x, false)).1 ≤ a + w
          by_cases e : h (x + 1) ≤ E
          · rw [if_pos e]
            have : x ≠ a + w := fun q => by rw [q] at e; omega
            exact ⟨show a ≤ x + 1 by omega, show x + 1 ≤ a + w by omega⟩
          · rw [if_neg e]; exact ih
        | false =>
          show a ≤ (if h (x - 1) ≤ E then (x - 1, false) else (x, true)).1 ∧
            (if h (x - 1) ≤ E then (x - 1, false) else (x, true)).1 ≤ a + w
          by_cases e : h (x - 1) ≤ E
          · rw [if_pos e]
            have : x ≠ a := fun q => by rw [q] at e; omega
            exact ⟨show a ≤ x - 1 by omega, show x - 1 ≤ a + w by omega⟩
          · rw [if_neg e]; exact ih
    exact all n
  · intro ⟨l, r⟩
    -- first to the low end, then up to the place
    have home : ∃ n, (roller h E).after n (a + i, d) = (a, true) := by
      cases d with
      | false =>
        refine ⟨i + 1, ?_⟩
        rw [after_succ, down _ i (by omega) (by omega), show a + (i : Int) - i = a by omega, bottom]
      | true =>
        refine ⟨((w - i) + 1 + w) + 1, ?_⟩
        rw [after_succ, after_add, after_succ, up _ (w - i) (by omega) (by omega),
          show a + (i : Int) + ((w - i : Nat) : Int) = a + w by omega, top,
          down _ w (by omega) (by omega), show a + (w : Int) - w = a by omega, bottom]
    obtain ⟨n, e⟩ := home
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - a by omega)
    refine ⟨n + j, ?_⟩
    rw [after_add, e, up a _ (by omega) (by omega)]
    show a + (j : Int) = y
    omega

/-! ### Friction makes a deadline -/

/-- Rolling with friction. Every step costs one unit of energy. The number counts the steps. -/
inductive Track.Slows (K : Track V) (x : V) (e : Nat) : Nat → V → Nat → Prop
  | start : K.Slows x e 0 x e
  | roll {n y z a} : K.Slows x e n y (a + 1) → K.link y z → K.height z ≤ a → K.Slows x e (n + 1) z a

/-- **With friction everything comes to rest.** A ball with the energy `e` is at a place that is no
higher than `e` minus the number of its steps. So it makes at most `e` steps. -/
theorem slows_down (K : Track V) {x y : V} {e n a : Nat} (start : K.height x ≤ e)
    (p : K.Slows x e n y a) : a + n = e ∧ K.height y + n ≤ e := by
  have : a + n = e ∧ K.height y ≤ a := by
    induction p with
    | start => exact ⟨rfl, start⟩
    | roll _ _ h ih => exact ⟨by omega, h⟩
  omega

/-- A ball in a cup with friction. A hump of height `H` is at the rim. Every tick costs `c` units of
energy, and a push adds `F`. The state is the energy, or `none` when the ball is out. The player
sees only whether the ball is out. -/
def rhythm (F c H : Nat) : Timed Bool where
  State := Option Nat
  act := fun a b => ∃ e, a = some e ∧ b = if H ≤ e + F then none else some (e + F)
  tick := Option.map (· - c)
  look := Option.isNone

theorem rhythm_wait (F c H : Nat) : ∀ n e,
    (rhythm F c H).after n (some e) = some (e - n * c)
  | 0, e => by rw [Nat.zero_mul]; rfl
  | n + 1, e => by
    show (rhythm F c H).after n (some (e - c)) = _
    rw [rhythm_wait F c H n, Nat.succ_mul, Nat.sub_sub, Nat.add_comm c]

/-- **Two quick knocks.** One push is too weak for the hump, and two together are strong enough. The
second push brings the ball out exactly if at most `(2 F - H) / c` ticks lie between them. -/
theorem two_knocks (F c H g : Nat) (weak : F < H) (strong : H ≤ 2 * F) :
    (rhythm F c H).act (some 0) (some F) ∧
    ((rhythm F c H).act ((rhythm F c H).after g (some F)) none ↔ g * c ≤ 2 * F - H) := by
  refine ⟨⟨0, rfl, by rw [if_neg (by omega), Nat.zero_add]⟩, ?_⟩
  rw [rhythm_wait]
  constructor
  · intro ⟨e, h, h'⟩
    cases h
    by_cases le : H ≤ F - g * c + F
    · omega
    · rw [if_neg le] at h'
      cases h'
  · intro le
    exact ⟨_, rfl, by rw [if_pos (by omega)]⟩

/-- **No box feels a rhythm.** Let the player make at most one push for every tick. Then the cup
with friction is not like any box in which nothing moves by itself. -/
theorem rhythm_no_box (F c H : Nat) (loss : 0 < c) (weak : F < H) :
    ¬ ∃ M : Mech Bool, AlikeInTime (rhythm F c H).once (atRest M) := by
  intro h
  let T := (rhythm F c H).once
  -- with this energy one push is just enough
  obtain ⟨s, p, w⟩ := ((box_iff _).1 h (some (H - F), false)).1
  have inside : ∀ {n k} {t : T.State}, T.Play (some (H - F), false) n k t → k = 0 →
      (n = 0 → t = (some (H - F), false)) ∧ (n = 1 → ∃ e b, t = (some e, b) ∧
        ((b = false ∧ e = H - F - c) ∨ b = true)) ∧ (n ≤ 1 → ∃ e, t.1 = some e) := by
    intro n k t p
    induction p with
    | stay => exact fun _ => ⟨fun _ => rfl, fun h => absurd h (by omega), fun _ => ⟨_, rfl⟩⟩
    | @act n k b d _ a ih =>
      intro z
      have zb : k = 0 := by omega
      have zc : T.change b d = 0 := by omega
      obtain ⟨i0, _, i⟩ := ih zb
      obtain ⟨⟨e, he, hd⟩, hb, hd'⟩ := a
      have same : T.look d = T.look b := by
        refine Classical.byContradiction fun ne => ?_
        rw [T.change_one ne] at zc
        cases zc
      have same : d.1.isNone = b.1.isNone := same
      by_cases le : H ≤ e + F
      · rw [if_pos le] at hd
        rw [he, hd] at same
        cases same
      · rw [if_neg le] at hd
        refine ⟨fun n0 => ?_, fun _ => ⟨e + F, true, Prod.ext hd hd', .inr rfl⟩, fun _ => ⟨_, hd⟩⟩
        have := i0 n0
        rw [this] at he
        cases he
        omega
    | @tick n k b _ ih =>
      intro z
      have zb : k = 0 := by omega
      obtain ⟨i0, _, _⟩ := ih zb
      refine ⟨fun h => absurd h (by omega), fun n1 => ?_, fun n1 => ?_⟩
      · rw [i0 (by omega)]
        exact ⟨H - F - c, false, rfl, .inl ⟨rfl, rfl⟩⟩
      · rw [i0 (by omega)]
        exact ⟨_, rfl⟩
  have go : T.act (some (H - F), false) (none, true) :=
    ⟨⟨_, rfl, by rw [if_pos (by omega)]⟩, rfl, rfl⟩
  have out : T.Play (some (H - F), false) 0 1 (none, true) := by
    have p := Timed.Play.one (T := T) go
    rwa [T.change_one (by intro e; cases e)] at p
  obtain ⟨t, q, _⟩ := w.forth out
  obtain ⟨e, b, hs, kind⟩ := (inside p rfl).2.1 rfl
  rw [hs] at q
  -- from there no push brings the ball out before the next tick
  have stuck : ∀ {n k} {t : T.State}, T.Play (some e, b) n k t → n = 0 →
      k = 0 ∧ (t = (some e, b) ∨ t.2 = true) := by
    intro n k t q
    induction q with
    | stay => exact fun _ => ⟨rfl, .inl rfl⟩
    | @act n k x y _ a ih =>
      intro n0
      obtain ⟨k0, h | h⟩ := ih n0
      · obtain ⟨⟨e', he, hy⟩, hb, hy'⟩ := a
        rw [h] at he hb
        cases he
        have hb : b = false := hb
        rcases kind with ⟨_, ee⟩ | bt
        · rw [if_neg (by omega)] at hy
          refine ⟨?_, .inr hy'⟩
          rw [k0, Nat.zero_add]
          refine T.change_zero ?_
          show y.1.isNone = x.1.isNone
          rw [hy, h]; rfl
        · rw [bt] at hb; cases hb
      · obtain ⟨_, hb, _⟩ := a
        rw [h] at hb; cases hb
    | tick => exact fun h => absurd h (Nat.succ_ne_zero _)
  exact absurd (stuck q rfl).1 (by decide)

end SelfMovers
