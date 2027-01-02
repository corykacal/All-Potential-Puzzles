-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One weight and a box that may be turned over replace the latch.

Prepend `Motion.lean`. Check the joined file with `lean`. Lean 4.12.0, no other library.

Solid parts that only stop each other never make a one-way move (`one_way_needed` in
`OneLatch.lean`). There one latch with a house rule is added. Here nothing is ruled. Some parts are
moved by the hand, and every such move can be taken back. One more part is a weight that the hand
never touches. It falls as far as it can. The player may turn the box over, and then the weight
falls the other way. This file finds out exactly what the weight adds.

What is proved:

* `one_weight`. Three heights of the weight are enough for every finite puzzle, also with one-way
  moves. For N positions the other parts have 3 N arrangements. Plays with k changes match
  solutions with k moves, from every state.
* `two_heights`. Two heights are never enough. If the weight has only two heights, every play can be
  taken back by turning the box over at the right time.
* `only_falling`. Turning over is needed too. Let there be as many weights as you like, and let
  nothing lift them, so the box always stands upright. Then a puzzle can be played exactly when
  each of its moves that lies on a round trip can be reversed.
* `weight_is_latch`. Take any parts with a latch and a button. The house rule says that the latch
  comes out only while the button is in. With the weight the rule is not needed, and everything
  else stays the same.
* `solid`. The latch, the button and the weight can be three solid parts in a hollow of eighteen
  cubes. All shifts by whole cubes are allowed, and exactly the wanted arrangements fit.

How it works. While the latch is out, it sits in a notch of the weight and holds the weight in the
middle. When the latch goes in, the weight is free and falls to the bottom, or to the top if the box
lies on its head. It never stops in the middle by itself. So the notch is not in front of the latch
any more, and the latch is stuck. To free it, push the button in while the weight is at the bottom.
This closes the top. Then turn the box over. Now the weight falls only to the middle, and the latch
can come out. With two heights this fails, because both of them are ends of a fall.

What was known. `FallingLatch.lean` has a domino that falls behind a bolt in an upright box. There
the button lifts the domino. Here the hand lifts nothing, and the box is safe on its feet and on
its head. Pins that fall and have to be turned away are common in old puzzle boxes. No earlier
source was found for a theorem of this kind, which is not a proof that none exists.

What is not covered. The fall is over before the hand pushes again. A box that lies on its side lets
the weight slide freely, and then it can stand in the middle and the latch can be taken back. So the
box has only two poses here. Friction, momentum and shaking are not treated. `one_weight` speaks of
arrangements of the other parts. That solid parts can have these arrangements follows from
`PlatesOnRods.lean` for parts with two places, and the joint of these files is not in Lean. `solid`
says which arrangements fit. It does not treat the way the hand reaches the parts.
-/

namespace OneWeight
open Motion

variable {P S : Type}

/-! ### A box with one weight -/

/-- A box with one weight. `S` is the collection of the arrangements of all other parts. The hand
moves them, and every such move can be taken back. `ok s h` says that the weight has room at height
`h` while the other parts stand in the arrangement `s`. -/
structure Box (S : Type) where
  hand : S → S → Prop
  fair : ∀ s t, hand s t → hand t s
  ok : S → Nat → Prop

/-- The next height in the direction of the fall. Upright the weight goes down. When the box is
turned over, the weight goes the other way. -/
def Next (over : Bool) (h k : Nat) : Prop := if over then k = h + 1 else h = k + 1

@[simp] theorem next_up {h k : Nat} : Next false h k ↔ h = k + 1 := Iff.rfl
@[simp] theorem next_over {h k : Nat} : Next true h k ↔ k = h + 1 := Iff.rfl

/-- The weight falls step by step as long as there is room. -/
inductive Box.Fall (B : Box S) (over : Bool) (s : S) (h : Nat) : Nat → Prop
  | stay : B.Fall over s h h
  | drop {k l} : B.Fall over s h k → Next over k l → B.ok s l → B.Fall over s h l

/-- How the box lies, how the other parts stand and how high the weight is. -/
structure Pose (S : Type) where
  over : Bool
  parts : S
  height : Nat

/-- The weight has room and can't fall any further. -/
def Box.Rest (B : Box S) (x : Pose S) : Prop :=
  B.ok x.parts x.height ∧ ∀ k, Next x.over x.height k → ¬ B.ok x.parts k

/-- The hand moves other parts while the weight keeps its height. Then the weight falls as far as it
can. -/
def Box.Push (B : Box S) (x y : Pose S) : Prop :=
  y.over = x.over ∧ B.hand x.parts y.parts ∧ B.ok y.parts x.height ∧
    B.Fall y.over y.parts x.height y.height

/-- The box is turned over. Then the weight falls as far as it can. -/
def Box.Turn (B : Box S) (x y : Pose S) : Prop :=
  y.over = !x.over ∧ y.parts = x.parts ∧ B.Fall y.over y.parts x.height y.height

/-- The box with its weight. The player may push and may turn the box over. The weight is never
touched. Only the other parts are read. -/
def Box.mech (B : Box S) (read : S → P) : Mech P where
  State := { x : Pose S // B.Rest x }
  step x y := B.Push x.1 y.1 ∨ B.Turn x.1 y.1
  look x := read x.1.parts

/-- The same box when it always stands upright. -/
def Box.upright (B : Box S) (read : S → P) : Mech P where
  State := { x : Pose S // B.Rest x ∧ x.over = false }
  step x y := B.Push x.1 y.1
  look x := read x.1.parts

section fall

variable {B : Box S} {s : S} {h k : Nat} {over : Bool}

theorem fall_down (f : B.Fall false s h k) : k ≤ h := by
  induction f with
  | stay => exact Nat.le_refl _
  | drop _ n _ ih => have n := next_up.1 n; omega

theorem fall_up (f : B.Fall true s h k) : h ≤ k := by
  induction f with
  | stay => exact Nat.le_refl _
  | drop _ n _ ih => have n := next_over.1 n; omega

theorem Box.Fall.before {l : Nat} (n : Next over h l) (o : B.ok s l) (f : B.Fall over s l k) :
    B.Fall over s h k := by
  induction f with
  | stay => exact .drop .stay n o
  | drop _ n' o' ih => exact .drop ih n' o'

/-- In a box with finitely many heights every fall ends. -/
theorem lands {N : Nat} (top : ∀ h, B.ok s h → h ≤ N) (over : Bool) :
    ∀ n h, B.ok s h → (if over then N - h else h) ≤ n →
      ∃ k, B.Fall over s h k ∧ B.Rest ⟨over, s, k⟩
  | n, h, o, le => by
    by_cases go : ∃ k, Next over h k ∧ B.ok s k
    · obtain ⟨k, nx, ok⟩ := go
      have t' := top _ ok
      match n with
      | 0 =>
        exfalso
        cases over
        · have nx := next_up.1 nx
          simp only [Bool.false_eq_true, ↓reduceIte] at le; omega
        · have nx := next_over.1 nx
          simp only [↓reduceIte] at le; omega
      | n + 1 =>
        obtain ⟨l, f, r⟩ := lands top over n k ok (by
          cases over
          · have nx := next_up.1 nx
            simp only [Bool.false_eq_true, ↓reduceIte] at le ⊢; omega
          · have nx := next_over.1 nx
            simp only [↓reduceIte] at le ⊢; omega)
        exact ⟨l, .before nx ok f, r⟩
    · exact ⟨h, .stay, o, fun k nx ok => go ⟨k, nx, ok⟩⟩

theorem land {N : Nat} (top : ∀ h, B.ok s h → h ≤ N) (over : Bool) (o : B.ok s h) :
    ∃ k, B.Fall over s h k ∧ B.Rest ⟨over, s, k⟩ := lands top over _ h o (Nat.le_refl _)

end fall

/-! ### Three heights and turning over make every finite puzzle -/

/-- The arrangements of the parts that the hand moves. There are three for each position of the
puzzle. -/
inductive Spot (P : Type)
  | home (p : P)
  | gate (p : P)
  | back (p : P)

/-- The position that the player sees. -/
def Spot.pos : Spot P → P
  | home p => p
  | gate p => p
  | back p => p

/-- The moves of the hand in one direction. -/
inductive Link (Z : Puzzle P) : Spot P → Spot P → Prop
  | go {p q} : Z.move p q → Link Z (.home p) (.gate q)
  | on (p) : Link Z (.gate p) (.back p)
  | rest (p) : Link Z (.back p) (.home p)

/-- The heights that are free. At home the weight is held in the middle. At the gate it is free.
At the back the top is closed. -/
def room : Spot P → Nat → Prop
  | .home _, h => h = 1
  | .gate _, h => h ≤ 2
  | .back _, h => h ≤ 1

/-- The box for the puzzle `Z`. -/
def boxOf (Z : Puzzle P) : Box (Spot P) where
  hand s t := Link Z s t ∨ Link Z t s
  fair _ _ h := h.symm
  ok := room

theorem room_top (s : Spot P) (h : Nat) (o : room s h) : h ≤ 2 := by
  cases s <;> simp only [room] at o <;> omega

section every

variable {Z : Puzzle P}

theorem rest_home {o : Bool} {p : P} {h : Nat} (r : (boxOf Z).Rest ⟨o, .home p, h⟩) : h = 1 := r.1

theorem rest_gate {o : Bool} {p : P} {h : Nat} (r : (boxOf Z).Rest ⟨o, .gate p, h⟩) :
    h = if o then 2 else 0 := by
  have a : h ≤ 2 := r.1
  cases o
  · have b : ∀ k, h = k + 1 → ¬ k ≤ 2 := r.2
    match h, a, b with
    | 0, _, _ => rfl
    | k + 1, a, b => exact absurd (by omega : k ≤ 2) (b k rfl)
  · have b : ∀ k, k = h + 1 → ¬ k ≤ 2 := r.2
    have := b _ rfl
    simp only [↓reduceIte]; omega

theorem rest_back {o : Bool} {p : P} {h : Nat} (r : (boxOf Z).Rest ⟨o, .back p, h⟩) :
    h = if o then 1 else 0 := by
  have a : h ≤ 1 := r.1
  cases o
  · have b : ∀ k, h = k + 1 → ¬ k ≤ 1 := r.2
    match h, a, b with
    | 0, _, _ => rfl
    | k + 1, a, b => exact absurd (by omega : k ≤ 1) (b k rfl)
  · have b : ∀ k, k = h + 1 → ¬ k ≤ 1 := r.2
    have := b _ rfl
    simp only [↓reduceIte]; omega

/-- Turning over leads to a state at rest with the same parts. -/
theorem can_turn {B : Box S} {N : Nat} (top : ∀ s h, B.ok s h → h ≤ N) (read : S → P)
    (x : (B.mech read).State) (o : Bool) : ∃ y : (B.mech read).State,
      (B.mech read).Play x 0 y ∧ y.1.parts = x.1.parts ∧ y.1.over = o := by
  by_cases e : o = x.1.over
  · exact ⟨x, .stay, rfl, e.symm⟩
  · obtain ⟨k, f, r⟩ := land (top x.1.parts) (!x.1.over) x.2.1
    refine ⟨⟨⟨!x.1.over, x.1.parts, k⟩, r⟩, .still .stay (.inr ⟨rfl, rfl, f⟩) rfl, rfl, ?_⟩
    show (!x.1.over) = o
    revert e
    cases o <;> cases x.1.over <;> decide

/-- A push leads to a state at rest. -/
theorem can_push {B : Box S} {N : Nat} (top : ∀ s h, B.ok s h → h ≤ N) (read : S → P)
    (x : (B.mech read).State) {t : S} (hand : B.hand x.1.parts t) (o : B.ok t x.1.height) :
    ∃ y : (B.mech read).State, (B.mech read).step x y ∧ y.1.parts = t ∧ y.1.over = x.1.over := by
  obtain ⟨k, f, r⟩ := land (top t) x.1.over o
  exact ⟨⟨⟨x.1.over, t, k⟩, r⟩, .inl ⟨rfl, hand, o, f⟩, rfl, rfl⟩

/-- From every state the player gets home without a change of the position. -/
theorem to_home (x : ((boxOf Z).mech Spot.pos).State) :
    ∃ y : ((boxOf Z).mech Spot.pos).State, ((boxOf Z).mech Spot.pos).Play x 0 y ∧
      y.1.parts = .home x.1.parts.pos := by
  have top := room_top (P := P)
  -- from the back
  have back : ∀ (x : ((boxOf Z).mech Spot.pos).State) p, x.1.parts = .back p →
      ∃ y : ((boxOf Z).mech Spot.pos).State, ((boxOf Z).mech Spot.pos).Play x 0 y ∧
        y.1.parts = .home p := by
    intro x p e
    obtain ⟨y, play, same, over⟩ := can_turn (B := boxOf Z) top Spot.pos x true
    have ey : y.1.parts = .back p := same.trans e
    have h1 : y.1.height = 1 := by
      obtain ⟨⟨o, s, h⟩, r⟩ := y
      simp only at over ey; subst over; subst ey
      exact rest_back r
    obtain ⟨z, st, ez, _⟩ := can_push (B := boxOf Z) top Spot.pos y (t := .home p)
      (by rw [ey]; exact .inl (.rest p)) h1
    refine ⟨z, .still play st ?_, ez⟩
    show z.1.parts.pos = y.1.parts.pos
    rw [ez, ey]; rfl
  match e : x.1.parts with
  | .home p => exact ⟨x, .stay, e⟩
  | .back p => exact back x p e
  | .gate p =>
    obtain ⟨y, play, same, over⟩ := can_turn (B := boxOf Z) top Spot.pos x false
    have ey : y.1.parts = .gate p := same.trans e
    have h0 : y.1.height = 0 := by
      obtain ⟨⟨o, s, h⟩, r⟩ := y
      simp only at over ey; subst over; subst ey
      exact rest_gate r
    obtain ⟨z, st, ez, _⟩ := can_push (B := boxOf Z) top Spot.pos y (t := .back p)
      (by rw [ey]; exact .inl (.on p)) (by rw [h0]; exact Nat.zero_le 1)
    obtain ⟨w, play', ew⟩ := back z p ez
    have q : ((boxOf Z).mech Spot.pos).Play x 0 z := .still play st (by
      show z.1.parts.pos = y.1.parts.pos
      rw [ez, ey]; rfl)
    exact ⟨w, q.trans play', ew⟩

/-- **The box with one weight is the puzzle.** -/
theorem box_is (Z : Puzzle P) : ((boxOf Z).mech Spot.pos).Is Z := by
  have top := room_top (P := P)
  refine Mech.is_iff.2 ⟨fun x p => p = x.1.parts.pos, Match.of_steps (fun r => r) ?_ ?_,
    fun x => ⟨_, rfl⟩, fun p => ⟨⟨⟨false, .home p, 1⟩, rfl, ?_⟩, rfl⟩⟩
  · rintro x p y rfl st
    have quiet : y.1.parts.pos = x.1.parts.pos → ∃ k t', Z.mech.Play x.1.parts.pos k t' ∧
        t' = y.1.parts.pos ∧ (y.1.parts.pos = x.1.parts.pos → k = 0) ∧
        (y.1.parts.pos ≠ x.1.parts.pos → k = 1) := fun e =>
      ⟨0, _, .stay, e.symm, fun _ => rfl, fun ne => absurd e ne⟩
    rcases st with ⟨_, hand, o, _⟩ | ⟨_, same, _⟩
    · obtain ⟨⟨ov, s, h⟩, r⟩ := x
      obtain ⟨⟨ov', t, h'⟩, r'⟩ := y
      simp only at hand o quiet ⊢
      rcases hand with l | l
      · cases l with
        | @go p q m =>
          have ne : q ≠ p := fun e => Z.changes p (e ▸ m)
          exact ⟨1, q, .turn .stay m ne, rfl, fun e => absurd e ne, fun _ => rfl⟩
        | on p => exact quiet rfl
        | rest p => exact quiet rfl
      · cases l with
        | @go p q m =>
          have a := rest_gate r
          have b : h = 1 := o
          cases ov <;> simp at a <;> omega
        | on p => exact quiet rfl
        | rest p => exact quiet rfl
    · exact quiet (by rw [same])
  · rintro x p q rfl m
    obtain ⟨y, play, ey⟩ := to_home x
    have h1 : y.1.height = 1 := by
      obtain ⟨⟨o, s, h⟩, r⟩ := y
      simp only at ey; subst ey
      exact rest_home r
    obtain ⟨z, st, ez, _⟩ := can_push (B := boxOf Z) top Spot.pos y (t := .gate q)
      (by rw [ey]; exact .inl (.go m)) (by rw [h1]; exact (by decide : 1 ≤ 2))
    have m : Z.move x.1.parts.pos q := m
    have ne : q ≠ x.1.parts.pos := fun e => Z.changes x.1.parts.pos (e ▸ m)
    refine ⟨1, z, .turn play st ?_, ?_, fun e => absurd e ne, fun _ => rfl⟩
    · show z.1.parts.pos ≠ y.1.parts.pos
      rw [ez, ey]; exact ne
    · show q = z.1.parts.pos
      rw [ez]; rfl
  · intro k nx
    have nx := next_up.1 nx
    show ¬ k = 1
    simp only at nx; omega

instance [l : Listed P] : Listed (Spot P) :=
  ⟨l.all.map .home ++ (l.all.map .gate ++ l.all.map .back), by
    intro a; cases a <;> simp [l.complete]⟩

/-- **One weight and a box that may be turned over are enough.** -/
theorem one_weight [Listed P] (Z : Puzzle P) : ∃ (S : Type) (_ : Listed S) (B : Box S)
    (read : S → P), size S = 3 * size P ∧ (∀ s h, B.ok s h → h ≤ 2) ∧ (B.mech read).Is Z := by
  refine ⟨Spot P, inferInstance, boxOf Z, Spot.pos, ?_, room_top, box_is Z⟩
  show (_ ++ _ : List _).length = 3 * (Listed.all : List P).length
  simp only [List.length_append, List.length_map]; omega

end every

/-! ### Two heights are not enough -/

/-- If every step can be taken back by a play, then every play can. -/
theorem play_back {M : Mech P} (one : ∀ a b, M.step a b → ∃ k, M.Play b k a ∧
    (M.look b = M.look a → k = 0) ∧ (M.look b ≠ M.look a → k = 1))
    {a b : M.State} {k : Nat} (p : M.Play a k b) : M.Play b k a := by
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    obtain ⟨j, q, zero, _⟩ := one _ _ h
    have q := q.trans ih
    rwa [zero e, Nat.zero_add] at q
  | turn _ h e ih =>
    obtain ⟨j, q, _, one⟩ := one _ _ h
    have q := q.trans ih
    rwa [one e, Nat.add_comm] at q

/-- A mechanism whose plays can all be taken back is a puzzle with reversible moves only. -/
theorem back_moves {M : Mech P} {Z : Puzzle P} (is : M.Is Z)
    (back : ∀ {a b k}, M.Play a k b → M.Play b k a) {p q : P} (m : Z.move p q) : Z.move q p := by
  obtain ⟨s, rfl⟩ := is.shows p
  obtain ⟨t, play, rfl⟩ := (is.same s 1 q).2 (.move .stay m)
  have r := (is.same t 1 _).1 ⟨s, back play, rfl⟩
  cases r with
  | move r m => cases r; exact m

section two

variable {B : Box S}

/-- With two heights a fall can be taken back by turning the box over. -/
theorem fall_back (top : ∀ s h, B.ok s h → h ≤ 1) {o : Bool} {s : S} {h k : Nat}
    (ok : B.ok s h) (ok' : B.ok s k) (f : B.Fall o s h k) : B.Fall (!o) s k h := by
  by_cases e : h = k
  · subst e; exact .stay
  · have a := top _ _ ok
    have b := top _ _ ok'
    refine .drop .stay ?_ ok
    cases o
    · have := fall_down f
      exact next_over.2 (by omega)
    · have := fall_up f
      exact next_up.2 (by omega)

/-- Where the weight came from, it also rests when the box is turned over. -/
theorem rest_turned (top : ∀ s h, B.ok s h → h ≤ 1) {o : Bool} {s t : S} {h k : Nat} (ne : h ≠ k)
    (ok : B.ok s h) (ok' : B.ok s k) (f : B.Fall o s h k) (at' : B.ok t h) :
    B.Rest ⟨!o, t, h⟩ := by
  refine ⟨at', fun l nx okl => ?_⟩
  have a := top _ _ ok
  have b := top _ _ ok'
  have c := top _ _ okl
  cases o
  · have := fall_down f
    have nx := next_over.1 nx
    simp only at nx; omega
  · have := fall_up f
    have nx := next_up.1 nx
    simp only at nx; omega

theorem two_heights_step (top : ∀ s h, B.ok s h → h ≤ 1) (read : S → P)
    (x y : (B.mech read).State) (st : (B.mech read).step x y) : ∃ k, (B.mech read).Play y k x ∧
      ((B.mech read).look y = (B.mech read).look x → k = 0) ∧
      ((B.mech read).look y ≠ (B.mech read).look x → k = 1) := by
  obtain ⟨⟨o, s, h⟩, r⟩ := x
  obtain ⟨⟨o', t, k⟩, r'⟩ := y
  rcases st with ⟨e, hand, ok, f⟩ | ⟨e, e', f⟩
  · simp only at e hand ok f
    subst e
    by_cases same : h = k
    · subst same
      have push : (B.mech read).step ⟨⟨o', t, h⟩, r'⟩ ⟨⟨o', s, h⟩, r⟩ :=
        .inl ⟨rfl, B.fair _ _ hand, r.1, .stay⟩
      obtain ⟨k, p, a⟩ := Mech.Play.one push
      refine ⟨k, p, fun e => ?_, fun e => ?_⟩
      · rcases a with a | a
        · exact a.1
        · exact absurd e.symm a.2
      · rcases a with a | a
        · exact absurd a.2.symm e
        · exact a.1
    · have r1 : B.Rest ⟨!o', t, h⟩ := rest_turned top same ok r'.1 f ok
      have r2 : B.Rest ⟨!o', s, h⟩ := rest_turned top same ok r'.1 f r.1
      have one : (B.mech read).step ⟨⟨o', t, k⟩, r'⟩ ⟨⟨!o', t, h⟩, r1⟩ :=
        .inr ⟨rfl, rfl, fall_back top ok r'.1 f⟩
      have two : (B.mech read).step ⟨⟨!o', t, h⟩, r1⟩ ⟨⟨!o', s, h⟩, r2⟩ :=
        .inl ⟨rfl, B.fair _ _ hand, r.1, .stay⟩
      have three : (B.mech read).step ⟨⟨!o', s, h⟩, r2⟩ ⟨⟨o', s, h⟩, r⟩ :=
        .inr ⟨(Bool.not_not _).symm, rfl, .stay⟩
      have p1 := Mech.Play.still .stay one rfl
      by_cases e : read t = read s
      · exact ⟨0, (p1.still two e.symm).still three rfl, fun _ => rfl, fun ne => absurd e ne⟩
      · exact ⟨1, (p1.turn two fun x => e x.symm).still three rfl, fun x => absurd x e,
          fun _ => rfl⟩
  · simp only at e e' f
    subst e; subst e'
    have back : (B.mech read).step ⟨⟨!o, t, k⟩, r'⟩ ⟨⟨o, t, h⟩, r⟩ :=
      .inr ⟨(Bool.not_not _).symm, rfl, by
        have := fall_back top r.1 r'.1 f
        rwa [Bool.not_not] at this⟩
    exact ⟨0, .still .stay back rfl, fun _ => rfl, fun ne => absurd rfl ne⟩

/-- **Two heights give no one-way move.** When the weight has only two heights, every play can be
taken back with the same number of changes, by turning the box over at the right time. So the box
plays puzzles with reversible moves only. -/
theorem two_heights (top : ∀ s h, B.ok s h → h ≤ 1) (read : S → P) :
    (∀ a b k, (B.mech read).Play a k b → (B.mech read).Play b k a) ∧
      ∀ Z : Puzzle P, (B.mech read).Is Z → ∀ p q, Z.move p q → Z.move q p :=
  ⟨fun _ _ _ => play_back (two_heights_step top read), fun _ is _ _ =>
    back_moves is (play_back (two_heights_step top read))⟩

end two

/-! ### Weights that only fall -/

/-- Something falls and nothing lifts it. There may be many weights, and `H` is the sum of all their
heights. No step makes `H` bigger, and a step that keeps it can be taken back. -/
def Falls (M : Mech P) : Prop :=
  ∃ H : M.State → Nat, ∀ a b, M.step a b → H b ≤ H a ∧ (H b = H a → M.step b a)

/-- A box with one weight that always stands upright is an example. -/
theorem upright_falls (B : Box S) (read : S → P) : Falls (B.upright read) := by
  refine ⟨fun x => x.1.height, ?_⟩
  rintro ⟨⟨o, s, h⟩, r, e⟩ ⟨⟨o', t, k⟩, r', e'⟩ ⟨_, hand, ok, f⟩
  simp only at e e' hand ok f ⊢
  subst e; subst e'
  refine ⟨fall_down f, fun same => ?_⟩
  subst same
  exact ⟨rfl, B.fair _ _ hand, r.1, .stay⟩

theorem falls_play {M : Mech P} {H : M.State → Nat}
    (falls : ∀ a b, M.step a b → H b ≤ H a ∧ (H b = H a → M.step b a)) {a b : M.State} {k : Nat}
    (p : M.Play a k b) : H b ≤ H a ∧ (H b = H a → M.Play b k a) := by
  induction p with
  | stay => exact ⟨Nat.le_refl _, fun _ => .stay⟩
  | still _ h e ih =>
    obtain ⟨le, back⟩ := falls _ _ h
    refine ⟨Nat.le_trans le ih.1, fun same => ?_⟩
    have q := (Mech.Play.still (M := M) .stay (back (by omega)) e.symm).trans (ih.2 (by omega))
    rwa [Nat.zero_add] at q
  | turn _ h e ih =>
    obtain ⟨le, back⟩ := falls _ _ h
    refine ⟨Nat.le_trans le ih.1, fun same => ?_⟩
    have q := (Mech.Play.turn (M := M) .stay (back (by omega)) fun x => e x.symm).trans
      (ih.2 (by omega))
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **Without lifting, no round trip is one-way.** If weights only fall, then every move of the
puzzle that lies on a round trip can be reversed. -/
theorem no_lift {M : Mech P} {Z : Puzzle P} (falls : Falls M) (is : M.Is Z) {p q : P} {k : Nat}
    (m : Z.move p q) (r : Z.Route q k p) : Z.move q p := by
  obtain ⟨H, falls⟩ := falls
  have all : ∀ n s, H s ≤ n → M.look s = p → Z.move q p := by
    intro n
    induction n with
    | zero =>
      intro s le e
      obtain ⟨t, go, et⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
      have a := falls_play falls go
      have back := (is.same t 1 p).1 ⟨s, a.2 (by have := a.1; omega), e⟩
      rw [et] at back
      cases back with
      | move r m => cases r; exact m
    | succ n ih =>
      intro s le e
      obtain ⟨t, go, et⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
      obtain ⟨u, home, eu⟩ := (is.same t k p).2 (by rw [et]; exact r)
      have a := falls_play falls go
      have b := falls_play falls home
      by_cases same : H u = H s
      · have back := (is.same t 1 p).1 ⟨s, a.2 (by have := a.1; have := b.1; omega), e⟩
        rw [et] at back
        cases back with
        | move r m => cases r; exact m
      · exact ih u (by have := a.1; have := b.1; omega) eu
  obtain ⟨s, e⟩ := is.shows p
  exact all _ s (Nat.le_refl _) e

/-- The number of members of a list with a property. -/
noncomputable def count (f : P → Prop) : List P → Nat
  | [] => 0
  | a :: l => (open Classical in if f a then 1 else 0) + count f l

theorem count_mono {f g : P → Prop} (h : ∀ a, f a → g a) : ∀ l : List P, count f l ≤ count g l
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := count_mono h l
    unfold count
    by_cases c : f a
    · rw [if_pos c, if_pos (h a c)]; omega
    · rw [if_neg c]; omega

theorem count_length {f : P → Prop} : ∀ l : List P, count f l ≤ l.length
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := count_length (f := f) l
    unfold count
    simp only [List.length_cons]
    split <;> omega

theorem count_less {f g : P → Prop} (h : ∀ a, f a → g a) {b : P} (fb : ¬ f b) (gb : g b) :
    ∀ l : List P, b ∈ l → count f l < count g l
  | a :: l, m => by
    unfold count
    rcases List.mem_cons.1 m with e | m
    · subst e
      have := count_mono h l
      rw [if_neg fb, if_pos gb]; omega
    · have ih := count_less h fb gb l m
      by_cases c : f a
      · rw [if_pos c, if_pos (h a c)]; omega
      · rw [if_neg c]; omega

theorem Route.join {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Z.Route p k q) (b : Z.Route q m r) :
    Z.Route p (k + m) r := by
  induction b with
  | stay => exact a
  | move _ m ih => exact .move ih m

section ranks

variable [Listed P] (Z : Puzzle P)

/-- How many positions can still be reached. -/
noncomputable def rank (p : P) : Nat := count (fun q => ∃ k, Z.Route p k q) Listed.all

variable {Z}

theorem rank_le {p q : P} {k : Nat} (r : Z.Route p k q) : rank Z q ≤ rank Z p :=
  count_mono (fun _ ⟨_, r'⟩ => ⟨_, Route.join r r'⟩) _

theorem rank_same {p q : P} {k : Nat} (r : Z.Route p k q) (e : rank Z p ≤ rank Z q) :
    ∃ m, Z.Route q m p := by
  apply Classical.byContradiction
  intro no
  have := count_less (f := fun a => ∃ k, Z.Route q k a) (g := fun a => ∃ k, Z.Route p k a)
    (fun _ ⟨_, r'⟩ => ⟨_, Route.join r r'⟩) no ⟨0, .stay⟩ Listed.all (Listed.complete p)
  exact absurd e (Nat.not_le.2 this)

/-- The hand parts show the position. The weight is at least as high as the number of positions that
can still be reached. -/
noncomputable def sink (Z : Puzzle P) : Box P where
  hand p q := Z.move p q ∨ Z.move q p
  fair _ _ h := h.symm
  ok p h := rank Z p ≤ h ∧ h ≤ size P

theorem rank_size (p : P) : rank Z p ≤ size P := count_length _

theorem sink_rest {p : P} {h : Nat} (r : (sink Z).Rest ⟨false, p, h⟩) : h = rank Z p := by
  have a : rank Z p ≤ h := r.1.1
  have a' : h ≤ size P := r.1.2
  apply Classical.byContradiction
  intro ne
  exact r.2 (h - 1) (next_up.2 (by show h = h - 1 + 1; omega))
    ⟨by show rank Z p ≤ h - 1; omega, by show h - 1 ≤ size P; omega⟩

theorem at_rank (p : P) : (sink Z).Rest ⟨false, p, rank Z p⟩ := by
  refine ⟨⟨Nat.le_refl _, rank_size p⟩, fun k nx ok => ?_⟩
  have nx := next_up.1 nx
  have : rank Z p ≤ k := ok.1
  simp only at nx; omega

theorem sink_is (round : ∀ p q k, Z.move p q → Z.Route q k p → Z.move q p) :
    ((sink Z).upright id).Is Z := by
  refine Mech.is_iff.2 ⟨fun x p => p = x.1.parts, Match.of_steps (fun r => r) ?_ ?_,
    fun x => ⟨_, rfl⟩, fun (p : P) => ⟨⟨⟨false, p, rank Z p⟩, at_rank p, rfl⟩, rfl⟩⟩
  · rintro ⟨⟨o, p, h⟩, r, e⟩ p' ⟨⟨o', q, k⟩, r', e'⟩ same ⟨_, hand, ok, _⟩
    have same : p = p' := same.symm
    subst same
    simp only at e e' hand ok
    subst e; subst e'
    have h1 := sink_rest r
    have h2 : rank Z q ≤ h := ok.1
    have m : Z.move p q := by
      rcases hand with m | m
      · exact m
      · obtain ⟨n, back⟩ := rank_same (P := P) (.move .stay m) (by rw [← h1]; exact h2)
        exact round q p n m back
    have ne : q ≠ p := fun e => Z.changes p (by rw [e] at m; exact m)
    exact ⟨1, q, .turn .stay m ne, rfl, fun e => absurd e ne, fun _ => rfl⟩
  · rintro ⟨⟨o, p, h⟩, r, e⟩ p' q same m
    have same : p = p' := same.symm
    subst same
    simp only at e
    subst e
    have m : Z.move p q := m
    have h1 := sink_rest r
    have le := rank_le (Z := Z) (.move .stay m)
    have ok : (sink Z).ok q h := ⟨by rw [h1]; exact le, r.1.2⟩
    obtain ⟨k, f, r'⟩ := land (B := sink Z) (N := size P) (fun _ o => o.2) false ok
    have ne : q ≠ p := fun e => Z.changes p (by rw [e] at m; exact m)
    exact ⟨1, ⟨⟨false, q, k⟩, r', rfl⟩, .turn .stay ⟨rfl, .inl m, ok, f⟩ ne, rfl,
      fun e => absurd e ne, fun _ => rfl⟩

end ranks

/-- **Exactly what falling weights can do.** The weights only fall, and nobody lifts them or turns
the box over. Such a mechanism can be the puzzle `Z` exactly when every move of `Z` that lies on a
round trip can be reversed. One weight is then enough. -/
theorem only_falling [Listed P] (Z : Puzzle P) :
    ((∃ M : Mech P, Falls M ∧ M.Is Z) ↔ ∀ p q k, Z.move p q → Z.Route q k p → Z.move q p) ∧
      ((∃ (B : Box P) (read : P → P), (∀ s h, B.ok s h → h ≤ size P) ∧ (B.upright read).Is Z) ↔
        ∀ p q k, Z.move p q → Z.Route q k p → Z.move q p) := by
  refine ⟨⟨fun ⟨M, f, is⟩ p q k m r => no_lift f is m r, fun round =>
    ⟨_, upright_falls _ _, sink_is round⟩⟩, ⟨fun ⟨B, read, _, is⟩ p q k m r =>
      no_lift (upright_falls B read) is m r, fun round =>
        ⟨sink Z, id, fun _ _ o => o.2, sink_is round⟩⟩⟩

/-! ### The weight does the work of the latch -/

/-- Any parts that the hand moves, among them a latch and a button. The house rule says that the
latch comes out only while the button is in. -/
def ruled (hand : S → S → Prop) (latch button : S → Bool) (read : S → P) : Mech P where
  State := S
  step s t := hand s t ∧ (latch s = true → latch t = false → button s = true)
  look := read

/-- Where the weight has room. While the latch is out, it holds the weight in the middle. While the
button is in, the top is closed. -/
def Held (latch button : Bool) (h : Nat) : Prop :=
  h ≤ 2 ∧ (latch = false → h = 1) ∧ (button = true → h ≤ 1)

/-- The same parts with a weight and without the house rule. -/
def weighted (hand : S → S → Prop) (fair : ∀ s t, hand s t → hand t s) (latch button : S → Bool) :
    Box S where
  hand := hand
  fair := fair
  ok s h := Held (latch s) (button s) h

section rule

variable {hand : S → S → Prop} {fair : ∀ s t, hand s t → hand t s} {latch button : S → Bool}
  {read : S → P}

theorem weight_top (s : S) (h : Nat) (o : (weighted hand fair latch button).ok s h) : h ≤ 2 := o.1

/-- **The weight keeps the rule.** When the box is turned over the other parts stay. When the hand
pushes, the latch comes out only while the button is in. -/
theorem weight_obeys {x y : ((weighted hand fair latch button).mech read).State}
    (st : ((weighted hand fair latch button).mech read).step x y) : y.1.parts = x.1.parts ∨
      (ruled hand latch button read).step x.1.parts y.1.parts := by
  rcases st with ⟨_, h, ok, _⟩ | ⟨_, e, _⟩
  · refine .inr ⟨h, fun lin lout => ?_⟩
    have mid : x.1.height = 1 := ok.2.1 lout
    cases b : button x.1.parts with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨⟨o, s, k⟩, r⟩ := x
      simp only at lin mid b
      subst mid
      have free : ∀ j, j ≤ 2 → (weighted hand fair latch button).ok s j := fun j le =>
        ⟨le, fun e => absurd (lin.symm.trans e) (by decide),
          fun e => absurd (b.symm.trans e) (by decide)⟩
      cases o
      · exact r.2 0 (next_up.2 rfl) (free 0 (by decide))
      · exact r.2 2 (next_over.2 rfl) (free 2 (by decide))
  · exact .inl e

/-- **The weight does not get in the way.** Whatever the rule allows can be done, if need be after
the box has been turned over. -/
theorem weight_lets (x : ((weighted hand fair latch button).mech read).State) {t : S}
    (st : (ruled hand latch button read).step x.1.parts t) :
    ∃ y z : ((weighted hand fair latch button).mech read).State,
      ((weighted hand fair latch button).mech read).Play x 0 y ∧ y.1.parts = x.1.parts ∧
        ((weighted hand fair latch button).mech read).step y z ∧ z.1.parts = t := by
  obtain ⟨h, law⟩ := st
  obtain ⟨y, play, ey, over⟩ := can_turn weight_top read x (!latch t)
  have ok : (weighted hand fair latch button).ok t y.1.height := by
    obtain ⟨⟨o, s, k⟩, r⟩ := y
    simp only at ey over
    subst ey; subst over
    have a : k ≤ 2 := r.1.1
    have b : latch x.1.parts = false → k = 1 := r.1.2.1
    have c : button x.1.parts = true → k ≤ 1 := r.1.2.2
    have rest := r.2
    simp only at rest ⊢
    cases lt : latch t with
    | false =>
      rw [lt] at rest
      have mid : k = 1 := by
        cases ls : latch x.1.parts with
        | false => exact b ls
        | true =>
          have c := c (law ls lt)
          apply Classical.byContradiction
          intro ne
          have z : k = 0 := by omega
          refine rest 1 (next_over.2 (by omega)) ⟨by decide, fun _ => rfl, fun _ => by decide⟩
      exact ⟨a, fun _ => mid, fun _ => by omega⟩
    | true =>
      rw [lt] at rest
      refine ⟨a, fun e => absurd (lt.symm.trans e) (by decide), fun _ => ?_⟩
      cases ls : latch x.1.parts with
      | false => have := b ls; omega
      | true =>
        apply Classical.byContradiction
        intro big
        exact rest 1 (next_up.2 (by omega)) ⟨by decide, fun _ => rfl, fun _ => by decide⟩
  obtain ⟨z, st, ez, _⟩ := can_push weight_top read y (t := t) (by rw [ey]; exact h) ok
  exact ⟨y, z, play, ey, st, ez⟩

/-- With the weight every arrangement of the other parts is possible. -/
theorem weight_stands (s : S) :
    ∃ x : ((weighted hand fair latch button).mech read).State, x.1.parts = s := by
  obtain ⟨k, _, r⟩ := land (B := weighted hand fair latch button) (weight_top s) false (h := 1)
    ⟨by decide, fun _ => rfl, fun _ => by decide⟩
  exact ⟨⟨_, r⟩, rfl⟩

end rule

/-- **One weight takes the place of the latch rule.** Take any parts whose moves can be taken back,
with a latch and a button among them. Add the weight and allow the player to
turn the box over. Then the house rule for the latch is not needed any more. -/
theorem weight_is_latch (hand : S → S → Prop) (fair : ∀ s t, hand s t → hand t s)
    (latch button : S → Bool) (read : S → P) :
    Alike ((weighted hand fair latch button).mech read) (ruled hand latch button read) := by
  refine ⟨fun x s => s = x.1.parts, Match.of_steps (fun r => by rw [r]; rfl) ?_ ?_,
    fun x => ⟨_, rfl⟩, fun s => (weight_stands s).imp fun _ e => e.symm⟩
  · intro x s y same st
    subst same
    rcases weight_obeys st with e | step
    · have l : ((weighted hand fair latch button).mech read).look y =
          ((weighted hand fair latch button).mech read).look x := congrArg read e
      exact ⟨0, _, .stay, e.symm, fun _ => rfl, fun ne => absurd l ne⟩
    · obtain ⟨k, p, a⟩ := Mech.Play.one step
      refine ⟨k, _, p, rfl, fun e => ?_, fun e => ?_⟩
      · exact a.elim And.left fun a => absurd e a.2
      · exact a.elim (fun a => absurd a.2 e) And.left
  · intro x s t same st
    subst same
    obtain ⟨y, z, play, ey, st, ez⟩ := weight_lets x st
    have l1 : ((weighted hand fair latch button).mech read).look y = read x.1.parts :=
      congrArg read ey
    have l2 : ((weighted hand fair latch button).mech read).look z = read t := congrArg read ez
    by_cases e : read t = read x.1.parts
    · exact ⟨0, z, .still play st (by rw [l1, l2, e]), ez.symm, fun _ => rfl, fun ne => absurd e ne⟩
    · exact ⟨1, z, .turn play st (by rw [l1, l2]; exact e), ez.symm, fun x => absurd x e,
        fun _ => rfl⟩

/-! ### Three solid parts in a hollow -/

/-- A cube of space, or a shift. -/
structure Place where
  x : Int
  y : Int
  z : Int

inductive Part | latch | button | weight
  deriving DecidableEq

/-- The hollow of eighteen cubes. The third axis points up. -/
def Hollow (x y z : Int) : Prop :=
  (x = 0 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 4) ∨ (x = 0 ∧ -2 ≤ y ∧ y ≤ 0 ∧ 5 ≤ z ∧ z ≤ 6) ∨
    (-2 ≤ x ∧ x ≤ -1 ∧ y = 0 ∧ z = 2)

/-- The latch is a domino. The button has four cubes, a bar of three and a tip below its end. The
weight has five cubes and looks like the letter C. Each shape is written in its own place, with the
latch out, the button in and the weight at the bottom. The three do not stand there together, since
the latch and the weight would share a cube. `stand` shifts them. -/
def shape : Part → Int → Int → Int → Prop
  | .latch => fun x y z => -1 ≤ x ∧ x ≤ 0 ∧ y = 0 ∧ z = 2
  | .button => fun x y z => x = 0 ∧ ((-2 ≤ y ∧ y ≤ 0 ∧ z = 5) ∨ (y = 0 ∧ z = 4))
  | .weight => fun x y z => x = 0 ∧ ((y = 1 ∧ 0 ≤ z ∧ z ≤ 2) ∨ (y = 0 ∧ (z = 0 ∨ z = 2)))

/-- Every part is shifted by any whole numbers. All parts lie in the hollow and no two share a
cube. -/
def Fits (a : Part → Place) : Prop :=
  (∀ p x y z, shape p x y z → Hollow (x + (a p).x) (y + (a p).y) (z + (a p).z)) ∧
    ∀ p q, p ≠ q → ∀ x y z, shape p (x - (a p).x) (y - (a p).y) (z - (a p).z) →
      ¬ shape q (x - (a q).x) (y - (a q).y) (z - (a q).z)

/-- The arrangement for a latch that is in or not, a button that is in or not and a height. -/
def stand (latch button : Bool) (h : Nat) : Part → Place
  | .latch => ⟨if latch then -1 else 0, 0, 0⟩
  | .button => ⟨0, 0, if button then 0 else 1⟩
  | .weight => ⟨0, 0, h⟩

/-- **Three solid parts obey the rule.** The arrangements that fit are exactly those in which the
weight has room in the sense of `Held`. -/
theorem solid (a : Part → Place) :
    Fits a ↔ ∃ latch button h, a = stand latch button h ∧ Held latch button h := by
  constructor
  · intro ⟨f, d⟩
    have l1 := f .latch (-1) 0 2 (by simp [shape])
    have l2 := f .latch 0 0 2 (by simp [shape])
    have b1 := f .button 0 (-2) 5 (by simp [shape])
    have b2 := f .button 0 0 5 (by simp [shape])
    have w1 := f .weight 0 1 0 (by simp [shape])
    have w2 := f .weight 0 1 2 (by simp [shape])
    have w3 := f .weight 0 0 0 (by simp [shape])
    have w4 := f .weight 0 0 2 (by simp [shape])
    have d1 := d .weight .latch (by decide) 0 0 2
    have d2 := d .weight .button (by decide) 0 0 4
    simp only [Hollow] at l1 l2 b1 b2 w1 w2 w3 w4
    simp only [shape] at d1 d2
    have hl : ((a .latch).x = 0 ∨ (a .latch).x = -1) ∧ (a .latch).y = 0 ∧ (a .latch).z = 0 := by
      clear b1 b2 w1 w2 w3 w4 d1 d2; omega
    have hb : (a .button).x = 0 ∧ (a .button).y = 0 ∧
        ((a .button).z = 0 ∨ (a .button).z = 1) := by
      clear l1 l2 w1 w2 w3 w4 d1 d2; omega
    have hw : (a .weight).x = 0 ∧ (a .weight).y = 0 ∧ 0 ≤ (a .weight).z ∧ (a .weight).z ≤ 2 := by
      clear l1 l2 b1 b2 d1 d2; omega
    clear l1 l2 b1 b2 w1 w2 w3 w4 f d
    have hn := Int.toNat_of_nonneg hw.2.2.1
    refine ⟨decide ((a .latch).x = -1), decide ((a .button).z = 0), (a .weight).z.toNat, ?_,
      by omega, fun e => ?_, fun e => ?_⟩
    · funext p
      cases p
      · show a .latch = ⟨_, _, _⟩
        obtain ⟨h, h2, h3⟩ := hl
        cases c : a .latch with | mk x y z =>
        rw [c] at h h2 h3
        simp only at h h2 h3 ⊢
        rcases h with h | h <;> simp [h, h2, h3]
      · show a .button = ⟨_, _, _⟩
        obtain ⟨h, h2, h3⟩ := hb
        cases c : a .button with | mk x y z =>
        rw [c] at h h2 h3
        simp only at h h2 h3 ⊢
        rcases h3 with h3 | h3 <;> simp [h, h2, h3]
      · show a .weight = ⟨_, _, _⟩
        obtain ⟨h, h2, h3, _⟩ := hw
        cases c : a .weight with | mk x y z =>
        rw [c] at h h2 h3
        simp only at h h2 h3 ⊢
        rw [h, h2, Int.toNat_of_nonneg h3]
    · have e := of_decide_eq_false e
      clear d2; omega
    · have e := of_decide_eq_true e
      clear d1; omega
  · rintro ⟨l, b, h, rfl, h2, hl, hb⟩
    constructor
    · intro p x y z c
      cases p <;> simp only [shape, stand, Hollow] at c ⊢
      · cases l <;> simp <;> omega
      · cases b <;> simp <;> omega
      · omega
    · intro p q ne x y z c d
      cases l <;> cases b <;> simp at hl hb <;> cases p <;> cases q <;>
        first
        | exact ne rfl
        | (simp only [shape, stand] at c d; simp at c d; omega)

end OneWeight

#print axioms OneWeight.one_weight
#print axioms OneWeight.two_heights
#print axioms OneWeight.only_falling
#print axioms OneWeight.weight_is_latch
#print axioms OneWeight.solid
