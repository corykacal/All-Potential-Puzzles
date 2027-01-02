-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Take-apart puzzles: a part that is out never has to go back in.

Prepend `Motion.lean`.

The notes on taking apart in `research/apart/` come with a different file of the same name. It treats
positions that tell more than which parts are out. One of the two files has to get another name.

A take-apart puzzle is a few loose parts, maybe in a box. The player sees which parts are out.
A move takes a part out or puts one back. This file says exactly which puzzles of this kind exist,
and why they are easier than they look.

The reason behind everything is short. Parts only block. Take a part away, and whatever was possible
is still possible. This holds for every shape and every motion, also when parts turn, move in groups
or first shift around inside.

What is proved:

* `never_back`. Whatever the player has done so far, the remaining parts can come out without any
  part going back in. So a puzzle of parts that only block has no dead end that costs a return.
  `Kit.blocks` shows that this covers parts in any space with any motion, also hidden parts that
  never come out.
* `only_in`. If all parts can come out, then every reachable position is put together from the loose
  parts without taking one out again.
* `take_apart_iff`. The main theorem. Take any puzzle on the sets of `n` parts that are out, in
  which every move takes one part out or puts one back. Loose parts can show it exactly when it
  keeps one law: moves can be reversed, and a move stays possible when more parts are out. And
  every such puzzle is a box with `n` straight bars. The box and every bar are connected solids made
  of unit cubes, and the bars only slide.
* `leaves_iff`. How the box works, for every choice of pins and teeth. A bar can come out exactly
  when one of its lanes is free.
* `no_wrong_move`, `out_first` and `short`. What the law means for solutions. Any order of taking
  out what is free works. A shortest solution may first take parts out and then put parts back, so
  each part goes out at most once and in at most once. With `n` parts it has fewer than `2 n` moves.
* `single_families` and `union_families`. Look at the sets of parts that can be taken out without
  putting anything back. When parts leave one by one, these are exactly the antimatroids. When
  groups may leave together, they are exactly the families closed under union.
* `must_go_back`. The theorem needs parts that only block. With a key that also pushes a bolt, every
  step can be reversed, and still the key must go out and in again before the bolt comes out.

How the box works. The bars lie side by side at different heights, each with one pin at the back and
teeth in front. Behind them is an empty half. In front of them stand upright slats with gaps
between them, and behind the slats is a shaft that is open only at the top. A bar goes back, shifts
lengthwise to choose a lane, goes down below all others, comes forward under the slats and rises in
the shaft. On this way up its pin runs in the gap between two slats. There the teeth of the other
bars stick out. So a bar passes exactly when no bar that is still at home has a tooth in its lane.
Every lane is one way to satisfy the rules of this bar.

What was known. Goldwasser and Motwani, Complexity measures for assembly sequences (1999,
https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf), Observations 2 and 3, say that the
removal of a part never spoils a later removal, for parts that leave one after the other by given
motions. Here parts may also move inside, in groups and by any motion, and the player may already
have made moves. Eppstein, Parts assembly and the burr puzzle antimatroid (2008,
https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html), lists the 24 states of a
burr with six pieces and finds that they form an antimatroid. Antimatroids are due to Dilworth, and
Korte, Lovász and Schrader, Greedoids (1991), is the standard book. Dietrich, A circuit set
characterization of antimatroids (1987), describes them by rules of the kind used here. A targeted
search found no earlier statement of the exact class or of the box. That is no proof that none
exists. `OutSets.lean` also proves the facts behind `never_back`,
`single_families` and `union_families`, and it has a list of rules about pairs of parts that plays
every such family, also with groups.

What is not covered. The box has a house rule: bring a bar all the way out or all the way home
before you touch the next one. Without this rule the box can play more. The law itself needs no
house rule, and `pair_is` plays every lawful puzzle in free play by parts that block in pairs. But
these parts live in an abstract space and are not solids. Groups of parts that leave together are
treated in the theorems on any parts and not in the box. A bar that is out is taken away and needs
no room. Gravity, friction and gaps are not treated. The box of `planOf` has a lane for every set of
parts, so its length grows like `2 ^ n`. With `leaves_iff` one lane for every way to satisfy the
rules is enough.
-/

namespace TakeApart
open Motion

variable {I : Type}

/-! ### Which parts are out -/

/-- A position tells for every part whether it is out. -/
abbrev Out (I : Type) := I → Bool

/-- The parts of both collections together. -/
def plus (S T : Out I) : Out I := fun i => S i || T i

/-- Every part of `S` is in `T`. -/
def Sub (S T : Out I) : Prop := ∀ i, S i = true → T i = true

theorem plus_eq {S T : Out I} (h : Sub T S) : plus S T = S := by
  funext i
  have := h i
  cases a : S i <;> cases b : T i <;> simp_all [plus]

/-- The same mechanism when only some of its steps are used. -/
def only (M : Mech (Out I)) (use : M.State → M.State → Prop) : Mech (Out I) :=
  ⟨M.State, fun a b => M.step a b ∧ use a b, M.look⟩

/-- No part of `S` goes back in. -/
def stayOut (M : Mech (Out I)) (S : Out I) : Mech (Out I) :=
  only M fun a b => Sub S (M.look a) ∧ Sub S (M.look b)

/-- Nothing goes out. Parts only go in. -/
def goIn (M : Mech (Out I)) : Mech (Out I) := only M fun a b => Sub (M.look b) (M.look a)

/-- **Parts only block.** From every state the parts of `T` can be taken away. Every step that was
possible is still possible without them, or it was a step of these parts alone. -/
structure Blocks (M : Mech (Out I)) where
  take : Out I → M.State → M.State
  look : ∀ T a, M.look (take T a) = plus (M.look a) T
  gone : ∀ T a, Sub T (M.look a) → take T a = a
  step : ∀ T a b, M.step a b → take T a = take T b ∨ M.step (take T a) (take T b)

/-- A single step, possible in any part of the mechanism, is a play. -/
theorem play_le {M : Mech (Out I)} {a b c : M.State} {k m : Nat} (mk : m ≤ k)
    (p : M.Play a m b) (h : b = c ∨ M.step b c)
    (e : M.look c ≠ M.look b → m + 1 ≤ k) : ∃ j, j ≤ k ∧ M.Play a j c := by
  rcases h with h | h
  · exact ⟨m, mk, h ▸ p⟩
  · by_cases same : M.look c = M.look b
    · exact ⟨m, mk, .still p h same⟩
    · exact ⟨m + 1, e same, .turn p h same⟩

/-- Whatever can be done is still possible when some parts are taken away first. -/
theorem Blocks.play {M : Mech (Out I)} (B : Blocks M) (T : Out I) {a b : M.State} {k : Nat}
    (p : M.Play a k b) : ∃ m, m ≤ k ∧ (stayOut M T).Play (B.take T a) m (B.take T b) := by
  have has : ∀ a, Sub T (M.look (B.take T a)) := fun a i h => by rw [B.look]; simp [plus, h]
  have go : ∀ b c, M.step b c →
      B.take T b = B.take T c ∨ (stayOut M T).step (B.take T b) (B.take T c) := fun b c h =>
    (B.step T b c h).imp id fun h => ⟨h, has b, has c⟩
  induction p with
  | stay => exact ⟨0, Nat.le_refl _, .stay⟩
  | @still k b c _ h e ih =>
    obtain ⟨m, mk, q⟩ := ih
    refine play_le (M := stayOut M T) mk q (go _ _ h) fun ne => absurd ?_ ne
    show M.look _ = M.look _
    rw [B.look, B.look, e]
  | turn _ h _ ih =>
    obtain ⟨m, mk, q⟩ := ih
    exact play_le (M := stayOut M T) (Nat.le_succ_of_le mk) q (go _ _ h) fun _ =>
      Nat.succ_le_succ mk

/-- A play that uses only some steps is a play. -/
theorem only_play {M : Mech (Out I)} {use} {a b : (only M use).State} {k : Nat}
    (p : (only M use).Play a k b) : M.Play a k b := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still (M := M) ih h.1 e
  | turn _ h e ih => exact .turn (M := M) ih h.1 e

/-- **A part that is out never has to go back in.** Suppose the parts only block and every step can
be taken back. The player has gone from the start to any position `s`, maybe by foolish moves.
Another play from the start would have brought out the parts that are out in `g`. Then these parts
can be brought out from `s` too, and no part that is out in `s` goes back in on the way. The number
of moves in and out is at most that of the two plays together. -/
theorem never_back {M : Mech (Out I)} (B : Blocks M) (fair : M.Fair) {o s g : M.State} {k m : Nat}
    (p : M.Play o k s) (q : M.Play o m g) :
    ∃ t j, j ≤ k + m ∧ (stayOut M (M.look s)).Play s j t ∧
      M.look t = plus (M.look g) (M.look s) := by
  obtain ⟨a, ak, p'⟩ := B.play (M.look s) (p.back fair)
  obtain ⟨b, bm, q'⟩ := B.play (M.look s) q
  rw [B.gone _ s fun _ h => h] at p'
  exact ⟨_, _, Nat.add_le_add ak bm, p'.trans q', B.look _ _⟩

/-- **Parts can be put together without ever taking one out again.** From the state `g` with all
parts out every reachable state is reached by a play in which parts only go in. Read backward this
says that every state comes apart by a play in which parts only go out. -/
theorem only_in {M : Mech (Out I)} (B : Blocks M) {g s : M.State} {k : Nat}
    (all : ∀ i, M.look g i = true) (p : M.Play g k s) :
    ∃ m, m ≤ k ∧ (goIn M).Play g m s := by
  have drop : ∀ (T : Out I) {b : (goIn M).State} {j : Nat}, (goIn M).Play g j b →
      ∃ m, m ≤ j ∧ (goIn M).Play g m (B.take T b) := by
    intro T b j q
    have go : ∀ b c, (goIn M).step b c →
        B.take T b = B.take T c ∨ (goIn M).step (B.take T b) (B.take T c) := fun b c h =>
      (B.step T b c h.1).imp id fun h' => ⟨h', fun i x => by
        rw [B.look] at x ⊢
        simp only [plus, Bool.or_eq_true] at x ⊢
        exact x.imp (h.2 i) id⟩
    induction q with
    | stay => exact ⟨0, Nat.le_refl _, by rw [B.gone T g fun i _ => all i]; exact .stay⟩
    | @still k b c _ h e ih =>
      obtain ⟨m, mk, q⟩ := ih
      refine play_le (M := goIn M) mk q (go _ _ h) fun ne => absurd ?_ ne
      show M.look _ = M.look _
      have e : M.look c = M.look b := e
      rw [B.look, B.look, e]
    | turn _ h _ ih =>
      obtain ⟨m, mk, q⟩ := ih
      exact play_le (M := goIn M) (Nat.le_succ_of_le mk) q (go _ _ h) fun _ => Nat.succ_le_succ mk
  have last : ∀ {b c : M.State}, M.step b c →
      B.take (M.look c) b = c ∨ (goIn M).step (B.take (M.look c) b) c := by
    intro b c h
    have same := B.gone (M.look c) c fun _ h => h
    have := B.step (M.look c) b c h
    rw [same] at this
    exact this.imp id fun h => ⟨h, fun i x => by rw [B.look]; simp [plus, x]⟩
  induction p with
  | stay => exact ⟨0, Nat.le_refl _, .stay⟩
  | @still k b c _ h e ih =>
    obtain ⟨m, mk, q⟩ := ih
    obtain ⟨m', mm, q⟩ := drop (M.look c) q
    refine play_le (M := goIn M) (Nat.le_trans mm mk) q (last h) fun ne => absurd ?_ ne
    show M.look c = M.look _
    rw [B.look, e]
    exact (plus_eq fun _ h => h).symm
  | turn _ h _ ih =>
    obtain ⟨m, mk, q⟩ := ih
    obtain ⟨m', mm, q⟩ := drop (M.look _) q
    exact play_le (M := goIn M) (Nat.le_succ_of_le (Nat.le_trans mm mk)) q (last h) fun _ =>
      Nat.succ_le_succ (Nat.le_trans mm mk)

/-! ### The law of take-apart puzzles -/

/-- **The law.** Every move can be taken back, and a move stays possible when more parts are out. -/
structure Lawful (Z : Puzzle (Out I)) : Prop where
  back : ∀ S S', Z.move S S' → Z.move S' S
  more : ∀ S S' T, Z.move S S' → plus S T ≠ plus S' T → Z.move (plus S T) (plus S' T)

theorem route_one {P : Type} {Z : Puzzle P} {p q : P} : Z.Route p 1 q ↔ Z.move p q := by
  constructor
  · intro h
    cases h with
    | move h m => cases h; exact m
  · exact fun m => .move .stay m

/-- If parts only block, the puzzle that they show keeps the law. -/
theorem lawful_of_blocks {M : Mech (Out I)} (B : Blocks M) (fair : M.Fair) {Z : Puzzle (Out I)}
    (h : M.Is Z) : Lawful Z := by
  have get : ∀ {S S'}, Z.move S S' → ∃ s t, M.look s = S ∧ M.look t = S' ∧ M.Play s 1 t := by
    intro S S' m
    obtain ⟨s, e⟩ := h.shows S
    obtain ⟨t, p, e'⟩ := (h.same s 1 S').2 (by rw [e]; exact route_one.2 m)
    exact ⟨s, t, e, e', p⟩
  constructor
  · intro S S' m
    obtain ⟨s, t, rfl, rfl, p⟩ := get m
    exact route_one.1 ((h.same t 1 _).1 ⟨s, p.back fair, rfl⟩)
  · intro S S' T m ne
    obtain ⟨s, t, rfl, rfl, p⟩ := get m
    obtain ⟨k, k1, q⟩ := B.play T p
    have q := only_play q
    have hk : k = 1 := by
      have : k ≠ 0 := fun z => ne (by rw [← B.look, ← B.look]; exact (q.same z).symm)
      omega
    subst hk
    have := route_one.1 ((h.same _ 1 _).1 ⟨_, q, rfl⟩)
    rwa [B.look, B.look] at this

/-! ### Parts in any space, with any motion -/

/-- Loose parts in a space. Nothing is said about the space, the shapes or the motions. A pose is a
place together with a turn. A ride is an allowed motion of one part in the time of one step, such as
a continuous path. During a ride the part may come out of the puzzle or go in. Then its pose is
`none`. `together` says which groups of parts may move in one step. It may allow all groups or only
single parts. If a group may move, then so may a smaller one. Parts that are not shown may be hidden
helpers or parts that never come out. -/
structure Kit (I : Type) where
  Part : Type
  shown : I → Part
  different : ∀ i j, shown i = shown j → i = j
  Time : Type
  start : Time
  stop : Time
  flip : Time → Time
  flip_start : flip start = stop
  flip_stop : flip stop = start
  Pose : Type
  Spot : Type
  wall : Spot → Prop
  covers : Part → Pose → Spot → Prop
  ride : Part → (Time → Option Pose) → Prop
  away : ∀ p, ride p fun _ => none
  back : ∀ p f, ride p f → ride p fun t => f (flip t)
  together : (Part → Prop) → Prop
  fewer : ∀ G G', (∀ p, G p → G' p) → together G' → together G

/-- No part runs into the walls and no two parts share a spot. Parts that are out don't count. -/
structure Kit.Fits (K : Kit I) (a : K.Part → Option K.Pose) : Prop where
  walls : ∀ p d x, a p = some d → K.covers p d x → ¬ K.wall x
  apart : ∀ p q d e x, p ≠ q → a p = some d → a q = some e → K.covers p d x → ¬ K.covers q e x

/-- The parts as a mechanism. The player sees which of the shown parts are out. -/
def Kit.mech (K : Kit I) : Mech (Out I) where
  State := { a : K.Part → Option K.Pose // K.Fits a }
  step a b := ∃ f : K.Time → K.Part → Option K.Pose, f K.start = a.1 ∧ f K.stop = b.1 ∧
    (∀ t, K.Fits (f t)) ∧ (∀ p, K.ride p fun t => f t p) ∧
    K.together fun p => ∃ t u, f t p ≠ f u p
  look a i := (a.1 (K.shown i)).isNone

theorem Kit.fair (K : Kit I) : K.mech.Fair := by
  intro a b ⟨f, h0, h1, fit, ride, tog⟩
  exact ⟨fun t => f (K.flip t), by simp only [K.flip_start, h1],
    by simp only [K.flip_stop, h0],
    fun t => fit _, fun p => K.back p _ (ride p),
    K.fewer _ _ (fun p ⟨t, u, h⟩ => ⟨_, _, h⟩) tog⟩

open Classical in
/-- The arrangement after the parts of `T` are taken away. -/
noncomputable def Kit.without (K : Kit I) (T : Out I) (a : K.Part → Option K.Pose) :
    K.Part → Option K.Pose :=
  fun p => if ∃ i, T i = true ∧ K.shown i = p then none else a p

theorem Kit.without_some {K : Kit I} {T : Out I} {a : K.Part → Option K.Pose} {p d}
    (h : K.without T a p = some d) : a p = some d := by
  unfold Kit.without at h
  split at h
  · cases h
  · exact h

theorem Kit.without_fits {K : Kit I} {a : K.Part → Option K.Pose} (T : Out I) (h : K.Fits a) :
    K.Fits (K.without T a) :=
  ⟨fun p d x e => h.walls p d x (without_some e),
    fun p q d e x ne e1 e2 => h.apart p q d e x ne (without_some e1) (without_some e2)⟩

/-- Parts in space only block. -/
noncomputable def Kit.blocks (K : Kit I) : Blocks K.mech where
  take T a := ⟨K.without T a.1, without_fits T a.2⟩
  look T a := by
    funext i
    show (K.without T a.1 (K.shown i)).isNone = ((a.1 (K.shown i)).isNone || T i)
    unfold Kit.without
    split
    · rename_i h
      obtain ⟨j, t, e⟩ := h
      rw [← K.different _ _ e, t]; simp
    · rename_i h
      have : T i = false := by
        cases c : T i
        · rfl
        · exact absurd ⟨i, c, rfl⟩ h
      rw [this]; simp
  gone T a h := by
    apply Subtype.ext
    funext p
    show K.without T a.1 p = a.1 p
    unfold Kit.without
    split
    · rename_i h'
      obtain ⟨i, t, e⟩ := h'
      have : (a.1 (K.shown i)).isNone = true := h i t
      rw [e] at this
      cases c : a.1 p
      · rfl
      · rw [c] at this; cases this
    · rfl
  step T a b := by
    intro ⟨f, h0, h1, fit, ride, tog⟩
    refine .inr ⟨fun t => K.without T (f t), by simp only [h0], by simp only [h1],
      fun t => without_fits T (fit t), fun p => ?_,
      K.fewer _ _ (fun p ⟨t, u, h⟩ => ⟨t, u, fun e => h (by simp only [Kit.without, e])⟩) tog⟩
    by_cases h : ∃ i, T i = true ∧ K.shown i = p
    · have : (fun t => K.without T (f t) p) = fun _ => none := by
        funext t
        simp only [Kit.without, if_pos h]
      rw [this]
      exact K.away p
    · have : (fun t => K.without T (f t) p) = fun t => f t p := by
        funext t
        simp only [Kit.without, if_neg h]
      rw [this]
      exact ride p

/-- **Every take-apart puzzle keeps the law.** Shapes, turns, moves in groups, inner places and
hidden parts make no difference. -/
theorem kit_lawful {K : Kit I} {Z : Puzzle (Out I)} (h : K.mech.Is Z) : Lawful Z :=
  lawful_of_blocks K.blocks K.fair h

end TakeApart

namespace TakeApart
open Motion

variable {I : Type}

/-! ### Solutions -/

/-- Every move takes one part out or puts one part back. -/
def Single (Z : Puzzle (Out I)) : Prop :=
  ∀ S S', Z.move S S' → ∃ i, S' i ≠ S i ∧ ∀ j, j ≠ i → S' j = S j

/-- The same puzzle when parts may only be taken out. -/
def outward (Z : Puzzle (Out I)) : Puzzle (Out I) :=
  ⟨fun S S' => Z.move S S' ∧ Sub S S', fun p h => Z.changes p h.1⟩

theorem route_trans {P : Type} {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Z.Route p k q)
    (b : Z.Route q m r) : Z.Route p (k + m) r := by
  induction b with
  | stay => exact a
  | move _ h ih => exact .move ih h

theorem route_back {Z : Puzzle (Out I)} (law : Lawful Z) {p q : Out I} {k : Nat}
    (a : Z.Route p k q) : Z.Route q k p := by
  induction a with
  | stay => exact .stay
  | @move k q r _ h ih =>
    have := route_trans (route_one.2 (law.back _ _ h)) ih
    rwa [Nat.add_comm] at this

theorem route_out {Z : Puzzle (Out I)} {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) : Z.Route p k q := by
  induction a with
  | stay => exact .stay
  | move _ h ih => exact .move ih h.1

theorem sub_out {Z : Puzzle (Out I)} {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) : Sub p q := by
  induction a with
  | stay => exact fun _ h => h
  | move _ h ih => exact fun i x => h.2 i (ih i x)

theorem plus_sub {S S' : Out I} (T : Out I) (h : Sub S S') : Sub (plus S T) (plus S' T) := by
  intro i x
  simp only [plus, Bool.or_eq_true] at x ⊢
  exact x.imp (h i) id

theorem plus_comm (S T : Out I) : plus S T = plus T S := by
  funext i; exact Bool.or_comm _ _

/-- Taking parts out still works when more parts are out. -/
theorem outward_more {Z : Puzzle (Out I)} (law : Lawful Z) (T : Out I) {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) :
    ∃ m, m ≤ k ∧ (outward Z).Route (plus p T) m (plus q T) := by
  induction a with
  | stay => exact ⟨0, Nat.le_refl _, .stay⟩
  | @move k q r _ h ih =>
    obtain ⟨m, mk, a⟩ := ih
    by_cases e : plus q T = plus r T
    · exact ⟨m, Nat.le_succ_of_le mk, e ▸ a⟩
    · exact ⟨m + 1, Nat.succ_le_succ mk, .move a ⟨law.more _ _ T h.1 e, plus_sub T h.2⟩⟩

/-- **No wrong first move.** From the start `o` one may take out parts and reach `S`, and another
order would reach `T`. Then from `S` all parts of `T` can still be taken out, and nothing has to go
back. -/
theorem no_wrong_move {Z : Puzzle (Out I)} (law : Lawful Z) {o S T : Out I} {k m : Nat}
    (a : (outward Z).Route o k S) (b : (outward Z).Route o m T) :
    ∃ j, j ≤ m ∧ (outward Z).Route S j (plus T S) := by
  obtain ⟨j, jm, r⟩ := outward_more law S b
  rw [plus_comm o S, plus_eq (sub_out a)] at r
  exact ⟨j, jm, r⟩

/-- **First take out, then put back.** Every solution can be replaced by one that is not longer. It
first takes parts out until the parts of some `C` are out, and then only puts parts back. So each
part goes out at most once and goes in at most once. -/
theorem out_first {Z : Puzzle (Out I)} (law : Lawful Z) (single : Single Z) {A B : Out I} {k : Nat}
    (a : Z.Route A k B) : ∃ C m j, m + j ≤ k ∧ (outward Z).Route A m C ∧
      (outward Z).Route B j C := by
  induction a with
  | stay => exact ⟨A, 0, 0, Nat.le_refl _, .stay, .stay⟩
  | @move k q r _ h ih =>
    obtain ⟨C, m, j, le, up, dn⟩ := ih
    obtain ⟨i, ne, same⟩ := single _ _ h
    cases c : q i
    · have sub : Sub q r := fun x hx => by
        by_cases e : x = i
        · rw [e, c] at hx; cases hx
        · rw [same x e]; exact hx
      obtain ⟨j', jj, dn'⟩ := outward_more law r dn
      rw [plus_comm q r, plus_eq sub] at dn'
      have e1 : plus q C = C := by rw [plus_comm]; exact plus_eq (sub_out dn)
      by_cases e : C = plus C r
      · exact ⟨plus C r, m, j', by omega, e ▸ up, dn'⟩
      · refine ⟨plus C r, m + 1, j', by omega, .move up ⟨?_, ?_⟩, dn'⟩
        · have := law.more _ _ C h (by rw [e1, plus_comm r C]; exact e)
          rwa [e1, plus_comm r C] at this
        · intro x hx; simp [plus, hx]
    · have sub : Sub r q := fun x hx => by
        by_cases e : x = i
        · rw [e]; exact c
        · rw [← same x e]; exact hx
      have one : (outward Z).Route r 1 q := route_one.2 ⟨law.back _ _ h, sub⟩
      exact ⟨C, m, 1 + j, by omega, up, route_trans one dn⟩

/-! ### Counting parts -/

/-- How many parts are out. -/
def count : {n : Nat} → Out (Fin n) → Nat
  | 0, _ => 0
  | _ + 1, S => (if S 0 then 1 else 0) + count fun i => S i.succ

theorem count_le : ∀ {n : Nat} (S : Out (Fin n)), count S ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, S => by
    have := count_le fun i => S i.succ
    unfold count
    split <;> omega

theorem count_mono : ∀ {n : Nat} {S T : Out (Fin n)}, Sub S T → count S ≤ count T
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, S, T, h => by
    have := count_mono (S := fun i => S i.succ) (T := fun i => T i.succ) fun i => h i.succ
    have h0 := h 0
    unfold count
    split <;> split <;> simp_all <;> omega

theorem count_lt : ∀ {n : Nat} {S T : Out (Fin n)}, Sub S T → S ≠ T → count S < count T
  | 0, _, _, _, ne => absurd (funext fun i => i.elim0) ne
  | n + 1, S, T, h, ne => by
    have le := count_mono (S := fun i => S i.succ) (T := fun i => T i.succ) fun i => h i.succ
    have h0 := h 0
    by_cases e : (fun i => S (Fin.succ i)) = fun i => T (Fin.succ i)
    · have e0 : S 0 ≠ T 0 := fun z => ne (funext fun i => by
        refine Fin.cases z (fun i => congrFun e i) i)
      unfold count
      rw [e]
      cases a : S 0 <;> cases b : T 0 <;> simp_all
    · have := count_lt (S := fun i => S i.succ) (T := fun i => T i.succ) (fun i => h i.succ) e
      unfold count
      cases a : S 0 <;> cases b : T 0 <;> simp_all <;> omega

theorem outward_count {n : Nat} {Z : Puzzle (Out (Fin n))} {p q : Out (Fin n)} {k : Nat}
    (a : (outward Z).Route p k q) : k + count p ≤ count q := by
  induction a with
  | stay => exact Nat.le_of_eq (Nat.zero_add _)
  | @move k q r _ h ih =>
    have := count_lt h.2 fun e => Z.changes q (by have := h.1; rwa [← e] at this)
    omega

/-- **Such puzzles are never long.** With `n` parts a shortest solution has fewer than `2 n`
moves. -/
theorem short {n : Nat} {Z : Puzzle (Out (Fin n))} (law : Lawful Z) (single : Single Z)
    {A B : Out (Fin n)} {k : Nat} (a : Z.Route A k B) (ne : A ≠ B) :
    ∃ j, j ≤ k ∧ j < 2 * n ∧ Z.Route A j B := by
  obtain ⟨C, m, j, le, up, dn⟩ := out_first law single a
  refine ⟨m + j, le, ?_, route_trans (route_out up) (route_back law (route_out dn))⟩
  have h1 := outward_count up
  have h2 := outward_count dn
  have h3 := count_le C
  have h4 : 0 < count A + count B := by
    by_cases h : count A = 0
    · by_cases h' : count B = 0
      · refine absurd (funext fun i => ?_) ne
        have zero : ∀ {S : Out (Fin n)}, count S = 0 → S i = false := by
          intro S z
          cases c : S i
          · rfl
          · have := count_lt (S := fun _ => false) (T := S) (fun _ h => by cases h)
              (fun e => by rw [← e] at c; cases c)
            omega
        rw [zero h, zero h']
      · omega
    · omega
  omega

/-! ### Which collections can come out without putting anything back -/

/-- Nothing is out. -/
def none' : Out I := fun _ => false

theorem plus_assoc (S T U : Out I) : plus (plus S T) U = plus S (plus T U) := by
  funext i; exact Bool.or_assoc _ _ _

/-- **With groups: exactly the families closed under union.** Several parts may leave together.
The collections that can be taken out from the closed puzzle without putting anything back are
exactly a family that contains the empty collection and the union of any two of its members. -/
theorem union_families (F : Out I → Prop) :
    (F none' ∧ ∀ S T, F S → F T → F (plus S T)) ↔
      ∃ Z : Puzzle (Out I), Lawful Z ∧ ∀ S, F S ↔ ∃ k, (outward Z).Route none' k S := by
  constructor
  · intro ⟨h0, hu⟩
    refine ⟨⟨fun S S' => S ≠ S' ∧ ∃ A, F A ∧ (S' = plus S A ∨ S = plus S' A),
      fun _ h => h.1 rfl⟩, ⟨fun S S' ⟨ne, A, fa, h⟩ => ⟨ne.symm, A, fa, h.symm⟩, ?_⟩, ?_⟩
    · intro S S' T ⟨_, A, fa, h⟩ ne
      have sw : ∀ U : Out I, plus (plus U A) T = plus (plus U T) A := fun U => by
        rw [plus_assoc, plus_comm A T, ← plus_assoc]
      refine ⟨ne, A, fa, h.imp (fun e => ?_) fun e => ?_⟩ <;> rw [e, sw]
    · intro S
      constructor
      · intro fs
        have e : S = plus none' S := by funext i; simp [plus, none']
        by_cases z : none' = S
        · exact ⟨0, z ▸ .stay⟩
        · exact ⟨1, route_one.2 ⟨⟨z, S, fs, .inl e⟩, fun i h => by cases h⟩⟩
      · intro ⟨k, r⟩
        induction r with
        | stay => exact h0
        | @move k q r _ h ih =>
          obtain ⟨⟨ne, A, fa, e⟩, sub⟩ := h
          rcases e with e | e
          · rw [e]; exact hu _ _ ih fa
          · refine absurd (funext fun i => ?_) ne
            have h1 := sub i
            have h2 := congrFun e i
            simp only [plus] at h2
            cases a : q i <;> cases b : r i <;> simp_all
  · intro ⟨Z, law, h⟩
    refine ⟨(h _).2 ⟨0, .stay⟩, fun S T fs ft => (h _).2 ?_⟩
    obtain ⟨k, a⟩ := (h S).1 fs
    obtain ⟨m, b⟩ := (h T).1 ft
    obtain ⟨j, _, r⟩ := no_wrong_move law a b
    rw [plus_comm] at r
    exact ⟨_, route_trans a r⟩

/-- The collection `S` and the part `i`. -/
def add {n : Nat} (S : Out (Fin n)) (i : Fin n) : Out (Fin n) := fun j => S j || decide (j = i)

/-- **One part at a time: exactly the antimatroids.** The collections that can be taken out one
part after the other, without putting anything back, are exactly a family with three properties. It
contains the empty collection. It contains the union of any two members. Every other member has a
part that can be left out, so that the rest is a member again. -/
theorem single_families {n : Nat} (F : Out (Fin n) → Prop) :
    (F none' ∧ (∀ S T, F S → F T → F (plus S T)) ∧
      ∀ S, F S → S ≠ none' → ∃ A i, F A ∧ A i = false ∧ S = add A i) ↔
      ∃ Z : Puzzle (Out (Fin n)), Lawful Z ∧ Single Z ∧
        ∀ S, F S ↔ ∃ k, (outward Z).Route none' k S := by
  constructor
  · intro ⟨h0, hu, ha⟩
    let go : Out (Fin n) → Out (Fin n) → Prop := fun S S' =>
      ∃ A i, F A ∧ F (add A i) ∧ Sub A S ∧ S i = false ∧ S' = add S i
    have irr : ∀ S, ¬ go S S := fun S ⟨A, i, _, _, _, c, e⟩ => by
      have := congrFun e i
      simp [add, c] at this
    have more : ∀ {S S'} (T), go S S' → plus S T ≠ plus S' T → go (plus S T) (plus S' T) := by
      intro S S' T ⟨A, i, fa, fi, sub, c, e⟩ ne
      subst e
      have ti : T i = false := by
        cases t : T i
        · rfl
        · refine absurd (funext fun j => ?_) ne
          by_cases e : j = i
          · subst e; simp [plus, t]
          · simp [plus, add, e]
      refine ⟨A, i, fa, fi, fun j h => by simp [plus, sub j h], by simp [plus, c, ti], ?_⟩
      funext j
      simp only [plus, add]
      cases S j <;> cases T j <;> simp
    refine ⟨⟨fun S S' => go S S' ∨ go S' S, fun S h => h.elim (irr S) (irr S)⟩,
      ⟨fun _ _ h => h.symm, fun S S' T h ne => h.imp (fun h => more T h ne)
        fun h => more T h ne.symm⟩, ?_, ?_⟩
    · intro S S' h
      rcases h with ⟨A, i, _, _, _, c, e⟩ | ⟨A, i, _, _, _, c, e⟩
      · subst e
        exact ⟨i, by simp [add, c], fun j h => by simp [add, h]⟩
      · subst e
        exact ⟨i, by simp [add, c], fun j h => by simp [add, h]⟩
    · intro S
      constructor
      · have all : ∀ m S, count S ≤ m → F S → ∃ k, (outward ⟨fun S S' => go S S' ∨ go S' S,
            fun S h => h.elim (irr S) (irr S)⟩).Route none' k S := by
          intro m
          induction m with
          | zero =>
            intro S c _
            by_cases z : none' = S
            · exact ⟨0, z ▸ .stay⟩
            · have := count_lt (S := none') (T := S) (fun _ h => by cases h) z
              omega
          | succ m ih =>
            intro S c fs
            by_cases z : S = none'
            · exact ⟨0, z ▸ .stay⟩
            · obtain ⟨A, i, fa, c', e⟩ := ha S fs z
              have sub : Sub A S := fun j h => by rw [e]; simp [add, h]
              have := count_lt sub fun e' => by
                have := congrFun e i
                rw [← e'] at this
                simp [add, c'] at this
              obtain ⟨k, r⟩ := ih A (by omega) fa
              exact ⟨k + 1, .move r ⟨.inl ⟨A, i, fa, e ▸ fs, fun _ h => h, c', e⟩, sub⟩⟩
        exact all _ S (Nat.le_refl _)
      · intro ⟨k, r⟩
        induction r with
        | stay => exact h0
        | @move k q r _ h ih =>
          obtain ⟨h, sub⟩ := h
          rcases h with ⟨A, i, fa, fi, s, c, e⟩ | ⟨A, i, _, _, _, c, e⟩
          · have : r = plus q (add A i) := by
              rw [e]; funext j
              have := s j
              simp only [plus, add]
              cases a : q j <;> cases b : A j <;> simp_all
            rw [this]; exact hu _ _ ih fi
          · have := sub i (by rw [e]; simp [add])
            rw [c] at this; cases this
  · intro ⟨Z, law, single, h⟩
    have u := (union_families F).2 ⟨Z, law, h⟩
    refine ⟨u.1, u.2, fun S fs ne => ?_⟩
    obtain ⟨k, r⟩ := (h S).1 fs
    cases r with
    | stay => exact absurd rfl ne
    | @move k q _ r m =>
      obtain ⟨i, c, same⟩ := single _ _ m.1
      have qi : q i = false := by
        cases a : q i
        · rfl
        · exact absurd (by rw [a, m.2 i a]) c
      refine ⟨q, i, (h q).2 ⟨k, r⟩, qi, funext fun j => ?_⟩
      by_cases e : j = i
      · subst e
        rw [qi] at c
        simp [add]
        cases a : S j
        · exact absurd a c
        · rfl
      · simp [add, e, same j e]

end TakeApart

namespace TakeApart
open Motion

variable {n : Nat}

/-! ### Every lawful puzzle by parts that block in pairs -/

/-- The same except for one part. -/
def Differ (i : Fin n) (S S' : Out (Fin n)) : Prop := S' i ≠ S i ∧ ∀ j, j ≠ i → S' j = S j

/-- Parts with a home and some places on the way out. There is one such place for every collection
`A` that can be out when the part leaves. Two parts block each other if one is on its way with `A`
and the other one belongs to `A`. One part moves at a time. -/
def pairKit (Z : Puzzle (Out (Fin n))) (law : Lawful Z) : Kit (Fin n) where
  Part := Fin n
  shown := id
  different _ _ h := h
  Time := Bool
  start := false
  stop := true
  flip := not
  flip_start := rfl
  flip_stop := rfl
  Pose := Option (Out (Fin n))
  Spot := Fin n × Out (Fin n) × Fin n
  wall _ := False
  covers p d x := (p = x.1 ∧ d = some x.2.1) ∨ (p = x.2.2 ∧ x.2.1 p = true ∧ p ≠ x.1)
  ride p f := (∀ t u, f t = f u) ∨ (∀ t, f t ≠ none) ∨
    ∃ A A', Differ p A A' ∧ Z.move A A' ∧ ∃ t, f t = none ∧ f (!t) = some (some A)
  away _ := .inl fun _ _ => rfl
  back p f h := by
    rcases h with h | h | ⟨A, A', d, m, t, h0, h1⟩
    · exact .inl fun t u => h _ _
    · exact .inr (.inl fun t => h _)
    · exact .inr (.inr ⟨A, A', d, m, !t, by simpa using h0, by simpa using h1⟩)
  together G := ∀ p q, G p → G q → p = q
  fewer G G' h t p q a b := t p q (h p a) (h q b)

variable {Z : Puzzle (Out (Fin n))} {law : Lawful Z}

theorem pair_fits {a : Fin n → Option (Option (Out (Fin n)))} :
    (pairKit Z law).Fits a ↔ ∀ j A i, i ≠ j → a j = some (some A) → A i = true → a i = none := by
  constructor
  · intro h j A i ne e t
    cases c : a i with
    | none => rfl
    | some d =>
      exact absurd (show (pairKit Z law).covers i d (j, A, i) from .inr ⟨rfl, t, ne⟩)
        (h.apart j i (some A) d (j, A, i) ne.symm e c (.inl ⟨rfl, rfl⟩))
  · intro h
    refine ⟨fun _ _ _ _ _ => id, ?_⟩
    intro p q d e x ne hp hq cp cq
    rcases cp with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases cq with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · exact ne (a1.trans b1.symm)
    · subst a1; subst a2
      rw [h x.1 x.2.1 q b3 hp b2] at hq; cases hq
    · subst b1; subst b2
      rw [h x.1 x.2.1 p a3 hq a2] at hp; cases hp
    · exact ne (a1.trans b1.symm)

/-- One part changes its pose. -/
def turnTo (a : Fin n → Option (Option (Out (Fin n)))) (i : Fin n)
    (d : Option (Option (Out (Fin n)))) : Fin n → Option (Option (Out (Fin n))) :=
  fun j => if j = i then d else a j

theorem pair_step {a b : (pairKit Z law).mech.State} (i : Fin n)
    (d : Option (Option (Out (Fin n)))) (e : b.1 = turnTo a.1 i d)
    (h : (pairKit Z law).ride i fun t : Bool => if t then d else a.1 i) :
    (pairKit Z law).mech.step a b := by
  refine ⟨fun t : Bool => if t then b.1 else a.1, rfl, rfl, ?_, ?_, ?_⟩
  · intro t; cases t
    · exact a.2
    · exact b.2
  · intro p
    by_cases c : p = i
    · subst c
      have : (fun t : Bool => (if t = true then b.1 else a.1) p) =
          fun t => if t = true then d else a.1 p := by
        funext t; cases t
        · rfl
        · simp [e, turnTo]
      show (pairKit Z law).ride p (fun t : Bool => (if t = true then b.1 else a.1) p)
      rw [this]; exact h
    · refine .inl ?_
      have : b.1 p = a.1 p := by simp [e, turnTo, c]
      intro t u; cases t <;> cases u <;> simp [this]
  · intro p q hp hq
    have : ∀ p, (∃ t u : Bool, (if t = true then b.1 else a.1) p ≠
        (if u = true then b.1 else a.1) p) → p = i := by
      intro p ⟨t, u, h⟩
      refine Classical.byContradiction fun c => h ?_
      have : b.1 p = a.1 p := by simp [e, turnTo, c]
      cases t <;> cases u <;> simp [this]
    exact (this p hp).trans (this q hq).symm

theorem sub_of_differ {i : Fin n} {S S' : Out (Fin n)} (d : Differ i S S') (c : S i = false) :
    plus S' S = S' ∧ S' i = true := by
  have h := d.1
  rw [c] at h
  have h' : S' i = true := by cases e : S' i <;> simp_all
  refine ⟨plus_eq fun j x => ?_, h'⟩
  by_cases e : j = i
  · rw [e]; exact h'
  · rw [d.2 j e]; exact x

/-- **Every lawful puzzle with single moves is played by such parts**, in free play and with any
order of pushes. -/
theorem pair_is (single : Single Z) : (pairKit Z law).mech.Is Z := by
  let M := (pairKit Z law).mech
  let home : Out (Fin n) → M.State := fun S =>
    ⟨fun i => if S i then none else some none, pair_fits.2 (by
      intro j A i _ e _
      cases c : S j <;> simp [c] at e)⟩
  have look_home : ∀ S, M.look (home S) = S := by
    intro S; funext i
    show (if S i = true then none else some none : Option (Option (Out (Fin n)))).isNone = S i
    cases S i <;> rfl
  have toHome : ∀ s : M.State, M.Play s 0 (home (M.look s)) := by
    intro s
    let part : Nat → Fin n → Option (Option (Out (Fin n))) := fun m i =>
      if i.val < m then (if (s.1 i).isNone then none else some none) else s.1 i
    have out : ∀ m i, (part m i).isNone = (s.1 i).isNone := by
      intro m i
      simp only [part]
      split
      · cases s.1 i <;> rfl
      · rfl
    have fit : ∀ m, (pairKit Z law).Fits (part m) := by
      intro m
      refine pair_fits.2 fun j A i ne e t => ?_
      have : s.1 j = some (some A) := by
        simp only [part] at e
        split at e
        · split at e <;> cases e
        · exact e
      have := pair_fits.1 s.2 j A i ne this t
      have o := out m i
      rw [this] at o
      cases c : part m i
      · rfl
      · rw [c] at o; cases o
    have go : ∀ m, m ≤ n → M.Play s 0 ⟨part m, fit m⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        have : (⟨part 0, fit 0⟩ : M.State) = s := Subtype.ext (funext fun i => by simp [part])
        rw [this]; exact .stay
      | succ m ih =>
        intro le
        refine .still (ih (by omega)) (pair_step ⟨m, le⟩ (part (m + 1) ⟨m, le⟩) ?_ ?_) ?_
        · funext j
          simp only [turnTo]
          split
          · rename_i h; rw [h]
          · rename_i h
            have : j.val ≠ m := fun e => h (Fin.ext e)
            have : (j.val < m + 1) ↔ (j.val < m) := by omega
            simp only [part, this]
        · have h1 := out (m + 1) ⟨m, le⟩
          have h0 := out m ⟨m, le⟩
          cases c : s.1 ⟨m, le⟩ with
          | none =>
            refine .inl fun t u => ?_
            rw [c] at h0 h1
            have a0 : part m ⟨m, le⟩ = none := by
              cases c : part m ⟨m, le⟩
              · rfl
              · rw [c] at h0; cases h0
            have a1 : part (m + 1) ⟨m, le⟩ = none := by
              cases c : part (m + 1) ⟨m, le⟩
              · rfl
              · rw [c] at h1; cases h1
            simp [a0, a1]
          | some d =>
            refine .inr (.inl fun t => ?_)
            rw [c] at h0 h1
            cases t
            · intro z
              have z : part m ⟨m, le⟩ = none := z
              rw [z] at h0; cases h0
            · intro z
              have z : part (m + 1) ⟨m, le⟩ = none := z
              rw [z] at h1; cases h1
        · funext i
          exact (out (m + 1) i).trans (out m i).symm
    have last := go n (Nat.le_refl _)
    have : (⟨part n, fit n⟩ : M.State) = home (M.look s) := by
      refine Subtype.ext (funext fun i => ?_)
      show part n i = if (s.1 i).isNone = true then none else some none
      simp [part, i.isLt]
    rwa [this] at last
  -- one part leaves the home position
  have leave : ∀ {S S' i}, Differ i S S' → S i = false → Z.move S S' →
      M.Play (home S) 1 (home S') := by
    intro S S' i d c m
    obtain ⟨_, ti⟩ := sub_of_differ d c
    let mid : M.State := ⟨turnTo (home S).1 i (some (some S)), pair_fits.2 (by
      intro j A k ne e t
      by_cases ji : j = i
      · subst ji
        have e : (if j = j then some (some S) else _) = some (some A) := e
        rw [if_pos rfl] at e
        cases e
        show (if k = j then _ else if S k = true then none else some none) = none
        rw [if_neg ne, if_pos t]
      · simp only [turnTo, if_neg ji] at e
        have e : (if S j = true then none else some none) = some (some A) := e
        cases c : S j <;> simp [c] at e)⟩
    have h0 : (home S).1 i = some none := by
      show (if S i = true then none else some none) = _
      simp [c]
    have s1 : M.step (home S) mid := pair_step i _ rfl (.inr (.inl fun t => by
      cases t
      · intro e
        have e : (home S).1 i = none := e
        rw [h0] at e; cases e
      · simp))
    have s2 : M.step mid (home S') := by
      refine pair_step i none ?_ (.inr (.inr ⟨S, S', d, m, true, rfl, ?_⟩))
      · funext (j : Fin n)
        show (if S' j = true then none else some none) = if j = i then none else
          if j = i then some (some S) else if S j = true then none else some none
        by_cases e : j = i
        · subst e; simp [ti]
        · simp [e, d.2 j e]
      · show turnTo (home S).1 i (some (some S)) i = _
        simp [turnTo]
    have l1 : M.look mid = M.look (home S) := by
      funext j
      show (turnTo (home S).1 i (some (some S)) j).isNone = ((home S).1 j).isNone
      by_cases e : j = i
      · subst e; rw [h0]; simp [turnTo]
      · simp [turnTo, e]
    exact .turn (.still .stay s1 l1) s2 (by
      rw [l1, look_home, look_home]
      intro e; exact d.1 (congrFun e i))
  have move : ∀ {S S'}, Z.move S S' → M.Play (home S) 1 (home S') := by
    intro S S' m
    obtain ⟨i, d⟩ := single _ _ m
    cases c : S i
    · exact leave d c m
    · have c' : S' i = false := by
        have := d.1; rw [c] at this
        cases e : S' i <;> simp_all
      exact (leave ⟨fun e => d.1 e.symm, fun j h => (d.2 j h).symm⟩ c' (law.back _ _ m)).back
        (pairKit Z law).fair
  have step : ∀ {a b : M.State}, M.step a b → M.look b ≠ M.look a →
      Z.move (M.look a) (M.look b) := by
    intro a b ⟨f, h0, h1, fit, ride, tog⟩ ne
    have h0 : f false = a.1 := h0
    have h1 : f true = b.1 := h1
    have : ∃ i, (b.1 i).isNone ≠ (a.1 i).isNone := Classical.byContradiction fun h =>
      ne (funext fun i => Classical.byContradiction fun h' => h ⟨i, h'⟩)
    obtain ⟨i, hi⟩ := this
    have others : ∀ j, j ≠ i → b.1 j = a.1 j := by
      intro j ji
      refine Classical.byContradiction fun c => ji ?_
      exact tog j i ⟨true, false, by rw [h0, h1]; exact c⟩
        ⟨true, false, by rw [h0, h1]; exact fun e => hi (by rw [e])⟩
    -- an arrangement with `i` on its way and the one with `i` out
    have key : ∀ (x y : M.State) (A A' : Out (Fin n)), (∀ j, j ≠ i → y.1 j = x.1 j) →
        x.1 i = some (some A) → y.1 i = none → Differ i A A' → Z.move A A' →
        Z.move (M.look x) (M.look y) := by
      intro x y A A' oth xi yi d m
      have hA : ∀ j, j ≠ i → A j = true → x.1 j = none := fun j ji t =>
        pair_fits.1 x.2 i A j ji xi t
      have lxi : M.look x i = false := by
        show (x.1 i).isNone = false; rw [xi]; rfl
      have lyi : M.look y i = true := by
        show (y.1 i).isNone = true; rw [yi]; rfl
      have oth' : ∀ j, j ≠ i → M.look y j = M.look x j := fun j ji => by
        show (y.1 j).isNone = (x.1 j).isNone; rw [oth j ji]
      -- the part is not in its own collection or else it comes back in
      cases c : A i
      · have ti := (sub_of_differ d c).2
        have e1 : plus A (M.look x) = M.look x := by
          rw [plus_comm]
          refine plus_eq fun j t => ?_
          by_cases ji : j = i
          · rw [ji, c] at t; cases t
          · show (x.1 j).isNone = true; rw [hA j ji t]; rfl
        have e2 : plus A' (M.look x) = M.look y := by
          funext j
          by_cases ji : j = i
          · subst ji; simp [plus, ti, lyi]
          · have := congrFun e1 j
            rw [oth' j ji]
            simpa [plus, d.2 j ji] using this
        have := law.more _ _ (M.look x) m (by
          rw [e1, e2]; intro e; rw [e, lyi] at lxi; cases lxi)
        rwa [e1, e2] at this
      · have c' : A' i = false := by
          have := d.1; rw [c] at this
          cases e : A' i <;> simp_all
        have e1 : plus A' (M.look x) = M.look x := by
          rw [plus_comm]
          refine plus_eq fun j t => ?_
          by_cases ji : j = i
          · rw [ji, c'] at t; cases t
          · rw [d.2 j ji] at t
            show (x.1 j).isNone = true; rw [hA j ji t]; rfl
        have e2 : plus A (M.look x) = M.look y := by
          funext j
          by_cases ji : j = i
          · subst ji; simp [plus, c, lyi]
          · have := congrFun e1 j
            rw [oth' j ji]
            simpa [plus, d.2 j ji] using this
        have := law.more _ _ (M.look x) (law.back _ _ m) (by
          rw [e1, e2]; intro e; rw [e, lyi] at lxi; cases lxi)
        rwa [e1, e2] at this
    rcases ride i with h | h | ⟨A, A', d, m, t, e0, e1⟩
    · have : f true i = f false i := h true false
      rw [h0, h1] at this
      exact absurd (by rw [this]) hi
    · have a1 : f true i ≠ none := h true
      have a0 : f false i ≠ none := h false
      rw [h1] at a1; rw [h0] at a0
      refine absurd ?_ hi
      cases c : b.1 i <;> cases c' : a.1 i <;> simp_all
    · have e0 : f t i = none := e0
      have e1 : f (!t) i = some (some A) := e1
      cases t
      · rw [h0] at e0
        have e1 : f true i = some (some A) := e1
        rw [h1] at e1
        exact law.back _ _ (key b a A A' (fun j ji => (others j ji).symm) e1 e0 d m)
      · rw [h1] at e0
        have e1 : f false i = some (some A) := e1
        rw [h0] at e1
        exact key a b A A' others e1 e0 d m
  refine ⟨fun S => ⟨home S, look_home S⟩, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact .stay
    | still _ _ e ih => exact e ▸ ih
    | turn _ h e ih => exact .move ih (step h e)
  · intro r
    refine ⟨home q, ?_, look_home q⟩
    have all : ∀ {S k q}, Z.Route S k q → M.Play (home S) k (home q) := by
      intro S k q r
      induction r with
      | stay => exact .stay
      | move _ m ih => exact ih.trans (move m)
    have := (toHome s).trans (all r)
    rwa [Nat.zero_add] at this

end TakeApart

namespace TakeApart
open Motion

/-! ### Bars in a box with a comb -/

/-- A solid made of unit cubes. -/
abbrev Solid := Int → Int → Int → Prop

/-- What the builder has to know. There are `n` bars, `long + 1` cubes long, and the box lets them
shift lengthwise by `play` cubes. Bar `i` has one pin, `pin i` cubes from its left end, and teeth at
the places `tooth i`. The lanes in `shut` are closed at the top of the comb. -/
structure Plan (n : Nat) where
  long : Int
  play : Int
  pin : Fin n → Int
  tooth : Fin n → Int → Prop
  shut : Int → Prop
  long_pos : 1 ≤ long
  play_pos : 0 ≤ play
  pin_even : ∀ i, pin i % 2 = 0
  pin_in : ∀ i, 0 ≤ pin i ∧ pin i ≤ long
  tooth_even : ∀ i x, tooth i x → x % 2 = 0
  tooth_in : ∀ i x, tooth i x → 0 ≤ x ∧ x ≤ long

variable {n : Nat}

/-- Bar `i` at home. It lies along the first axis at the height `i`. Its pin points backward and its
teeth point forward. -/
def Plan.bar (D : Plan n) (i : Fin n) : Solid := fun x y z =>
  z = (i.val : Int) ∧ ((y = 0 ∧ 0 ≤ x ∧ x ≤ D.long) ∨ (y = -1 ∧ x = D.pin i) ∨
    (y = 1 ∧ D.tooth i x))

/-- The box without the stops of the closed lanes. It has a floor, four side walls, a roof over the
back half and two rows of upright slats, one in front of the bars and one behind the shaft. -/
def Plan.shell (D : Plan n) : Solid := fun x y z =>
  -1 ≤ x ∧ x ≤ D.long + D.play + 1 ∧ -5 ≤ y ∧ y ≤ 4 ∧ -2 ≤ z ∧ z ≤ n ∧
  (x = -1 ∨ x = D.long + D.play + 1 ∨ y = -5 ∨ y = 4 ∨ z = -2 ∨ (z = n ∧ y ≤ 0) ∨
    (y = 1 ∧ 0 ≤ z ∧ x % 2 = 1) ∨ (y = 3 ∧ x % 2 = 1))

/-- The box. A closed lane has a stop at the top. -/
def Plan.box (D : Plan n) : Solid := fun x y z =>
  D.shell x y z ∨ (y = 1 ∧ z = n ∧ 0 ≤ x ∧ x ≤ D.long + D.play ∧ D.shut x)

/-- Bar `j` has room after a shift by `(a, b, c)`. It meets neither the box nor a bar at home. The
bars that are out in `S` don't count. -/
def Plan.Room (D : Plan n) (S : Out (Fin n)) (j : Fin n) (a b c : Int) : Prop :=
  ∀ x y z, D.bar j (x - a) (y - b) (z - c) →
    ¬ D.box x y z ∧ ∀ i, i ≠ j → S i = false → ¬ D.bar i x y z

/-- The places that bar `j` reaches from home by sliding one cube at a time along the three axes,
while all other bars stay where they are. -/
inductive Plan.Reach (D : Plan n) (S : Out (Fin n)) (j : Fin n) : Int → Int → Int → Prop
  | home : D.Reach S j 0 0 0
  | slide {a b c a' b' c'} : D.Reach S j a b c →
      (((a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c) ∨
       (a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c) ∨
       (a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1))) →
      D.Room S j a' b' c' → D.Reach S j a' b' c'

/-- Bar `j` can be brought out. It reaches a place where all of it is above the box. -/
def Plan.Leaves (D : Plan n) (S : Out (Fin n)) (j : Fin n) : Prop :=
  ∃ a b c, D.Reach S j a b c ∧ ∀ x y z, D.bar j (x - a) (y - b) (z - c) → (n : Int) < z

/-- The box as a mechanism. The house rule is that the player brings a bar all the way out, or all
the way home, before touching the next one. A bar goes home on the way on which it came out. -/
def Plan.mech (D : Plan n) : Mech (Out (Fin n)) where
  State := Out (Fin n)
  step S S' := ∃ j, Differ j S S' ∧ D.Leaves S j
  look := id

/-- A lane through which bar `j` can leave. -/
def Plan.Lane (D : Plan n) (S : Out (Fin n)) (j : Fin n) (s : Int) : Prop :=
  0 ≤ s ∧ s ≤ D.play ∧ s % 2 = 0 ∧ ¬ D.shut (D.pin j + s) ∧
    ∀ i, i ≠ j → S i = false → ¬ D.tooth i (D.pin j + s)

section geometry

variable {D : Plan n} {S : Out (Fin n)} {j : Fin n}

/-- What the free places of a bar look like inside the box. It is in the back half, or on the
floor, or in the shaft. In the shaft its pin is in a lane without teeth up to this height. -/
def Plan.Inside (D : Plan n) (S : Out (Fin n)) (j : Fin n) (a b c : Int) : Prop :=
  0 ≤ a ∧ a ≤ D.play ∧ -1 ≤ j.val + c ∧ j.val + c ≤ n ∧
  ((-3 ≤ b ∧ b ≤ 0 ∧ j.val + c ≤ n - 1) ∨ (j.val + c = -1 ∧ -3 ≤ b ∧ b ≤ 2) ∨
   (b = 2 ∧ 0 ≤ j.val + c ∧ a % 2 = 0 ∧ (j.val + c = n → ¬ D.shut (D.pin j + a)) ∧
     ∀ i : Fin n, i ≠ j → S i = false → (i.val : Int) ≤ j.val + c → ¬ D.tooth i (D.pin j + a)))

/-- What the walls say about a place where a bar has room. -/
theorem walls {a b c : Int} (room : D.Room S j a b c) (b0 : -4 ≤ b) (b1 : b ≤ 3)
    (c0 : -2 ≤ j.val + c) (c1 : j.val + c ≤ n) :
    0 ≤ a ∨ a < -1 := by
  refine Classical.byContradiction fun h => ?_
  refine (room a b (j.val + c) ⟨by omega, .inl ⟨by omega, by omega, ?_⟩⟩).1
    (.inl ⟨by omega, ?_, by omega, by omega, c0, c1, .inl (by omega)⟩)
  · have := D.long_pos; omega
  · have := D.long_pos; have := D.play_pos; omega

theorem walls' {a b c : Int} (room : D.Room S j a b c) (b0 : -4 ≤ b) (b1 : b ≤ 3)
    (c0 : -2 ≤ j.val + c) (c1 : j.val + c ≤ n) (a0 : 0 ≤ a) :
    a ≠ D.play + 1 ∧ (a ≤ D.play → j.val + c ≠ -2 ∧ b ≠ -4 ∧ ¬ (j.val + c = n ∧ b ≤ 0) ∧
      ¬ (b = 1 ∧ 0 ≤ j.val + c) ∧ b ≠ 3 ∧ (b = 2 → 0 ≤ j.val + c → a % 2 = 0)) := by
  have l1 := D.long_pos
  have p0 := D.play_pos
  have pe := D.pin_even j
  have pin := D.pin_in j
  have cell : ∀ t, 0 ≤ t → t ≤ D.long → ¬ D.shell (t + a) b (j.val + c) := fun t t0 t1 x =>
    (room (t + a) b (j.val + c) ⟨by omega, .inl (by omega)⟩).1 (.inl x)
  have tip : ¬ D.shell (D.pin j + a) (b - 1) (j.val + c) := fun x =>
    (room (D.pin j + a) (b - 1) (j.val + c) ⟨by omega, .inr (.inl (by omega))⟩).1 (.inl x)
  refine ⟨fun e => cell D.long (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega, c0, c1, .inr (.inl (by omega))⟩, fun a1 => ?_⟩
  have odd : ∃ t, 0 ≤ t ∧ t ≤ D.long ∧ (t + a) % 2 = 1 := by
    by_cases o : a % 2 = 1
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  obtain ⟨t, t0, t1, ot⟩ := odd
  refine ⟨fun e => cell 0 (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega, c0, c1, .inr (.inr (.inr (.inr (.inl e))))⟩,
    fun e => tip ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inl (by omega)))⟩,
    fun e => cell 0 (by omega) (by omega) ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inl e)))))⟩,
    fun e => cell t t0 t1 ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e.1, e.2, ot⟩))))))⟩,
    fun e => cell t t0 t1 ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e, ot⟩))))))⟩,
    fun e z => Classical.byContradiction fun o => tip ⟨by omega, by omega, by omega, by omega,
      c0, c1, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, z, by omega⟩))))))⟩⟩

set_option maxHeartbeats 1000000 in
/-- A bar that is still inside either stays inside or has found a free lane. -/
theorem inside_step {a b c a' b' c' : Int} (h : D.Inside S j a b c)
    (near : ((a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c) ∨
       (a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c) ∨
       (a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1)))
    (room : D.Room S j a' b' c') : D.Inside S j a' b' c' ∨ ∃ s, D.Lane S j s := by
  have jn := j.isLt
  have l1 := D.long_pos
  have p0 := D.play_pos
  have pin := D.pin_in j
  have tip := room (D.pin j + a') (b' - 1) (j.val + c') ⟨by omega, .inr (.inl (by omega))⟩
  by_cases old : b = 2 ∧ 0 ≤ j.val + c
  · obtain ⟨b2, z0⟩ := old
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h5 : a % 2 = 0 ∧ (j.val + c = n → ¬ D.shut (D.pin j + a)) ∧
        ∀ i : Fin n, i ≠ j → S i = false → (i.val : Int) ≤ j.val + c →
          ¬ D.tooth i (D.pin j + a) := by
      rcases h5 with h5 | h5 | h5
      · omega
      · omega
      · exact h5.2.2
    obtain ⟨even, h6, h7⟩ := h5
    by_cases top : j.val + c = n
    · exact .inr ⟨a, h1, h2, even, h6 top, fun i ne o => h7 i ne o (by omega)⟩
    · have bounds : -4 ≤ b' ∧ b' ≤ 3 ∧ -2 ≤ j.val + c' ∧ j.val + c' ≤ n := by omega
      obtain ⟨b0, b1, c0, c1⟩ := bounds
      have w := walls room b0 b1 c0 c1
      have a0 : 0 ≤ a' := by omega
      obtain ⟨w1, w2⟩ := walls' room b0 b1 c0 c1 a0
      have a1 : a' ≤ D.play := by omega
      obtain ⟨w3, w4, w5, w6, w7, w8⟩ := w2 a1
      have both : a' = a ∧ b' = b := by
        clear w w1 w2 w3 w4 w5 tip pin jn a0 a1 b0 b1 c0 c1 top
        rcases near with ⟨q, r, t⟩ | ⟨q, r, t⟩ | ⟨q, r, t⟩
        · have := w8 (r.trans b2) (by rw [t]; exact z0)
          omega
        · rcases r with r | r
          · exact absurd (by omega) w7
          · exact absurd ⟨by omega, by rw [t]; exact z0⟩ w6
        · exact ⟨q, r⟩
      obtain ⟨aa, bb⟩ := both
      clear w w1 w2 w3 w4 w5 w6 w7 w8
      subst aa; subst bb; subst b2
      refine .inl ⟨h1, h2, by omega, by omega, ?_⟩
      by_cases low : j.val + c' = -1
      · exact .inr (.inl (by omega))
      · refine .inr (.inr ⟨rfl, by omega, even, fun e sh => tip.1 (.inr ?_), fun i ne o le t => ?_⟩)
        · exact ⟨by omega, e, by omega, by omega, sh⟩
        · by_cases eq : (i.val : Int) = j.val + c'
          · exact tip.2 i ne o ⟨eq.symm, .inr (.inr ⟨by omega, t⟩)⟩
          · exact h7 i ne o (by omega) t
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h5 : (-3 ≤ b ∧ b ≤ 0 ∧ j.val + c ≤ n - 1) ∨ (j.val + c = -1 ∧ -3 ≤ b ∧ b ≤ 2) := by
      rcases h5 with h5 | h5 | h5
      · exact .inl h5
      · exact .inr h5
      · exact absurd ⟨h5.1, h5.2.1⟩ old
    clear old
    have bounds : -4 ≤ b' ∧ b' ≤ 3 ∧ -2 ≤ j.val + c' ∧ j.val + c' ≤ n := by omega
    obtain ⟨b0, b1, c0, c1⟩ := bounds
    have w := walls room b0 b1 c0 c1
    have a0 : 0 ≤ a' := by omega
    obtain ⟨w1, w2⟩ := walls' room b0 b1 c0 c1 a0
    have a1 : a' ≤ D.play := by omega
    obtain ⟨w3, w4, w5, w6, w7, w8⟩ := w2 a1
    by_cases new : b' = 2 ∧ 0 ≤ j.val + c'
    · obtain ⟨b2, z0⟩ := new
      subst b2
      refine .inl ⟨by omega, by omega, by omega, by omega, .inr (.inr ⟨rfl, z0, by omega,
        fun e sh => tip.1 (.inr ?_), fun i ne o le t => ?_⟩)⟩
      · exact ⟨by omega, e, by omega, by omega, sh⟩
      · exact tip.2 i ne o ⟨by omega, .inr (.inr ⟨by omega, t⟩)⟩
    · clear tip room
      refine .inl ⟨by omega, by omega, by omega, by omega, ?_⟩
      have : (-3 ≤ b' ∧ b' ≤ 0 ∧ j.val + c' ≤ n - 1) ∨
          (j.val + c' = -1 ∧ -3 ≤ b' ∧ b' ≤ 2) := by omega
      exact this.imp id .inl

theorem lane_of_leaves (h : D.Leaves S j) : ∃ s, D.Lane S j s := by
  obtain ⟨a, b, c, r, above⟩ := h
  have jn := j.isLt
  have key : D.Inside S j a b c ∨ ∃ s, D.Lane S j s := by
    induction r with
    | home =>
      have := D.play_pos
      exact .inl ⟨by omega, by omega, by omega, by omega, .inl (by omega)⟩
    | slide _ near room ih =>
      -- the induction does not use that the last place is above the box
      rename_i r'
      have gen : ∀ {a b c}, D.Reach S j a b c → D.Inside S j a b c ∨ ∃ s, D.Lane S j s := by
        intro a b c r
        induction r with
        | home =>
          have := D.play_pos
          exact .inl ⟨by omega, by omega, by omega, by omega, .inl (by omega)⟩
        | slide _ near room ih =>
          rcases ih with h | h
          · exact inside_step h near room
          · exact .inr h
      exact gen (.slide r' near room)
  rcases key with h | h
  · have := above a b (j.val + c) ⟨by omega, .inl ⟨by omega, by omega, by
      have := D.long_pos; omega⟩⟩
    have := h.2.2.2.1
    omega
  · exact h

/-- Going along a line. -/
theorem along (P : Int → Prop) (C : Int → Prop) (up : ∀ t, P t → C (t + 1) → P (t + 1))
    (down : ∀ t, P t → C (t - 1) → P (t - 1)) {a b : Int} (start : P a)
    (ok : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C t) : P b := by
  have hi : ∀ k : Nat, a + k ≤ b → P (a + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro le
      have := up (a + k) (ih (by omega)) (ok _ (.inl (by omega)))
      have e : a + ((k + 1 : Nat) : Int) = a + k + 1 := by omega
      rw [e]; exact this
  have lo : ∀ k : Nat, b ≤ a - k → P (a - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro le
      have := down (a - k) (ih (by omega)) (ok _ (.inr (by omega)))
      have e : a - ((k + 1 : Nat) : Int) = a - k - 1 := by omega
      rw [e]; exact this
  by_cases h : a ≤ b
  · have := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
    have := hi (b - a).toNat (by omega)
    have e : a + ((b - a).toNat : Int) = b := by omega
    rwa [e] at this
  · have := Int.toNat_of_nonneg (show 0 ≤ a - b by omega)
    have := lo (a - b).toNat (by omega)
    have e : a - ((a - b).toNat : Int) = b := by omega
    rwa [e] at this

/-- Where a bar has room. -/
theorem room_of {a b c : Int} (a0 : 0 ≤ a) (a1 : a ≤ D.play)
    (h : (a = 0 ∧ c = 0 ∧ -3 ≤ b ∧ b ≤ 0) ∨ (b = -3 ∧ -1 ≤ j.val + c ∧ j.val + c ≤ j.val) ∨
      (a % 2 = 0 ∧ -3 ≤ b ∧ b ≤ 2 ∧ j.val + c = -1) ∨
      (b = 2 ∧ -1 ≤ j.val + c ∧ D.Lane S j a)) : D.Room S j a b c := by
  intro x y z ⟨hz, hc⟩
  have jn := j.isLt
  have pe := D.pin_even j
  have pin := D.pin_in j
  -- the cube is part of the bar, the pin or a tooth
  have hc : (y = b ∧ 0 ≤ x - a ∧ x - a ≤ D.long) ∨ (y = b - 1 ∧ x = D.pin j + a) ∨
      (y = b + 1 ∧ (x - a) % 2 = 0 ∧ 0 ≤ x - a ∧ x - a ≤ D.long) := by
    rcases hc with h | h | h
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · have h1 := D.tooth_even j _ h.2
      have h2 := D.tooth_in j _ h.2
      exact .inr (.inr (by omega))
  constructor
  · intro hb
    rcases hb with hb | ⟨y1, zn, _, _, sh⟩
    · unfold Plan.shell at hb
      rcases h with h | h | h | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · have := h3.2.2.1
        omega
    · rcases h with h | h | h | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · refine h3.2.2.2.1 ?_
        have : x = D.pin j + a := by omega
        rwa [← this]
  · intro i ne o ⟨hz', hi⟩
    have ne' : (i.val : Int) ≠ j.val := fun e => ne (Fin.ext (by omega))
    have pi := D.pin_in i
    have hi' : (y = 0 ∧ 0 ≤ x) ∨ y = -1 ∨ (y = 1 ∧ D.tooth i x) := by
      rcases hi with h | h | h
      · exact .inl ⟨h.1, h.2.1⟩
      · exact .inr (.inl h.1)
      · exact .inr (.inr h)
    have hi2 : -1 ≤ y ∧ y ≤ 1 := by
      rcases hi' with h | h | h <;> omega
    rcases h with h | h | h | ⟨h1, h2, h3⟩
    · omega
    · omega
    · omega
    · have y1 : y = 1 ∧ x = D.pin j + a := by omega
      rcases hi' with h | h | h
      · omega
      · omega
      · exact h3.2.2.2.2 i ne o (y1.2 ▸ h.2)

theorem leaves_of_lane {s : Int} (h : D.Lane S j s) : D.Leaves S j := by
  have jn := j.isLt
  have s0 := h.1
  have s1 := h.2.1
  have se := h.2.2.1
  have l1 := D.play_pos
  have back : D.Reach S j 0 (-3) 0 :=
    along (fun t => D.Reach S j 0 t 0) (fun t => D.Room S j 0 t 0)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) .home
      fun t ht => room_of (by omega) (by omega) (.inl (by omega))
  have side : D.Reach S j s (-3) 0 :=
    along (fun t => D.Reach S j t (-3) 0) (fun t => D.Room S j t (-3) 0)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) back
      fun t ht => room_of (by omega) (by omega) (.inr (.inl (by omega)))
  have down : D.Reach S j s (-3) (-1 - j.val) :=
    along (fun t => D.Reach S j s (-3) t) (fun t => D.Room S j s (-3) t)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) side
      fun t ht => room_of (by omega) (by omega) (.inr (.inl (by omega)))
  have front : D.Reach S j s 2 (-1 - j.val) :=
    along (fun t => D.Reach S j s t (-1 - j.val)) (fun t => D.Room S j s t (-1 - j.val))
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) down
      fun t ht => room_of (by omega) (by omega) (.inr (.inr (.inl (by omega))))
  have up : D.Reach S j s 2 (n + 1 - j.val) :=
    along (fun t => D.Reach S j s 2 t) (fun t => D.Room S j s 2 t)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) front
      fun t ht => room_of (by omega) (by omega) (.inr (.inr (.inr ⟨rfl, by omega, h⟩)))
  exact ⟨_, _, _, up, fun x y z hz => by have := hz.1; omega⟩

/-- **A bar can come out exactly when one of its lanes is free.** -/
theorem leaves_iff : D.Leaves S j ↔ ∃ s, D.Lane S j s :=
  ⟨lane_of_leaves, fun ⟨_, h⟩ => leaves_of_lane h⟩

/-- With all bars at home nothing overlaps. -/
theorem home_room : D.Room S j 0 0 0 :=
  room_of (Int.le_refl _) D.play_pos (.inl (by omega))

end geometry

end TakeApart

namespace TakeApart
open Motion

variable {n : Nat}

/-! ### The box of a lawful puzzle -/

/-- Collection number `r`, read from the binary digits of `r`. -/
def pick : (n : Nat) → Nat → Out (Fin n)
  | 0, _ => fun i => i.elim0
  | n + 1, r => fun i => Fin.cases (r % 2 == 1) (fun i => pick n (r / 2) i) i

theorem pick_onto : ∀ {n : Nat} (S : Out (Fin n)), ∃ r, r < 2 ^ n ∧ pick n r = S
  | 0, _ => ⟨0, Nat.one_pos, funext fun i => i.elim0⟩
  | n + 1, S => by
    obtain ⟨r, lt, e⟩ := pick_onto fun i => S i.succ
    refine ⟨2 * r + if S 0 then 1 else 0, by rw [Nat.pow_succ]; split <;> omega,
      funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · show ((2 * r + if S 0 then 1 else 0) % 2 == 1) = S 0
      cases S 0
      · have : (2 * r + 0) % 2 = 0 := by omega
        simp [this]
      · have : (2 * r + 1) % 2 = 1 := by omega
        simp [this]
    · show pick n ((2 * r + if S 0 then 1 else 0) / 2) i = S i.succ
      have : (2 * r + if S 0 then 1 else 0) / 2 = r := by split <;> omega
      rw [this, e]

/-- The lane of bar `l` for collection number `r`. -/
def lane (n : Nat) (l : Fin n) (r : Nat) : Int := 2 * ((2 ^ n * l.val + r : Nat) : Int)

theorem lane_in (l : Fin n) {r : Nat} (h : r < 2 ^ n) :
    0 ≤ lane n l r ∧ lane n l r ≤ 2 * ((2 ^ n * n : Nat) : Int) := by
  have : 2 ^ n * (l.val + 1) ≤ 2 ^ n * n := Nat.mul_le_mul_left _ l.isLt
  rw [Nat.mul_succ] at this
  unfold lane
  omega

theorem lane_inj {l l' : Fin n} {r r' : Nat} (h : r < 2 ^ n) (h' : r' < 2 ^ n)
    (e : lane n l r = lane n l' r') : l = l' ∧ r = r' := by
  have e : 2 ^ n * l.val + r = 2 ^ n * l'.val + r' := by unfold lane at e; omega
  have q := congrArg (· / 2 ^ n) e
  simp only [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt h, Nat.div_eq_of_lt h',
    Nat.add_zero] at q
  refine ⟨Fin.ext q, ?_⟩
  rw [q] at e
  omega

/-- The plan of a puzzle. Bar `l` has one lane for every collection. The bars of this collection
have a tooth in the lane. The lane is shut if the puzzle doesn't let part `l` leave then. -/
def planOf (Z : Puzzle (Out (Fin n))) : Plan n where
  long := 2 * ((2 ^ n * n : Nat) : Int) + 1
  play := 2 * ((2 ^ n - 1 : Nat) : Int)
  pin i := lane n i 0
  tooth i x := ∃ l r, r < 2 ^ n ∧ x = lane n l r ∧ i ≠ l ∧ pick n r i = true
  shut x := ∃ l r, r < 2 ^ n ∧ x = lane n l r ∧
    ¬ (pick n r l = false ∧ Z.move (pick n r) (add (pick n r) l))
  long_pos := by omega
  play_pos := by omega
  pin_even i := by show lane n i 0 % 2 = 0; unfold lane; omega
  pin_in i := by
    have := lane_in i (Nat.two_pow_pos n)
    show 0 ≤ lane n i 0 ∧ lane n i 0 ≤ _
    omega
  tooth_even i x := by
    intro ⟨l, r, _, e, _⟩
    unfold lane at e; omega
  tooth_in i x := by
    intro ⟨l, r, h, e, _⟩
    have := lane_in l h
    omega

theorem plan_leaves {Z : Puzzle (Out (Fin n))} (law : Lawful Z) {S : Out (Fin n)} {j : Fin n}
    (c : S j = false) : (planOf Z).Leaves S j ↔ Z.move S (add S j) := by
  have pos := Nat.two_pow_pos n
  have shift : ∀ r : Nat, lane n j 0 + 2 * (r : Int) = lane n j r := fun r => by
    unfold lane; omega
  rw [leaves_iff]
  constructor
  · intro ⟨s, h0, h1, h2, open', free⟩
    have h1 : s ≤ 2 * ((2 ^ n - 1 : Nat) : Int) := h1
    obtain ⟨r, e⟩ : ∃ r : Nat, s = 2 * (r : Int) := ⟨(s / 2).toNat, by
      have := Int.toNat_of_nonneg (show 0 ≤ s / 2 by omega)
      omega⟩
    subst e
    have lt : r < 2 ^ n := by omega
    have e : (planOf Z).pin j + 2 * (r : Int) = lane n j r := shift r
    rw [e] at open' free
    have ok : pick n r j = false ∧ Z.move (pick n r) (add (pick n r) j) :=
      Classical.byContradiction fun h => open' ⟨j, r, lt, rfl, h⟩
    have sub : Sub (pick n r) S := fun i t => by
      by_cases ij : i = j
      · rw [ij, ok.1] at t; cases t
      · cases o : S i
        · exact absurd ⟨j, r, lt, rfl, ij, t⟩ (free i ij o)
        · rfl
    have e1 : plus (pick n r) S = S := by rw [plus_comm]; exact plus_eq sub
    have e2 : plus (add (pick n r) j) S = add S j := by
      funext i
      have := congrFun e1 i
      simp only [plus, add] at this ⊢
      cases a : S i <;> cases b : pick n r i <;> simp_all
    have := law.more _ _ S ok.2 (by
      rw [e1, e2]; intro e
      have := congrFun e j
      simp [add, c] at this)
    rwa [e1, e2] at this
  · intro m
    obtain ⟨r, lt, e⟩ := pick_onto S
    have e' : (planOf Z).pin j + 2 * (r : Int) = lane n j r := shift r
    refine ⟨2 * (r : Int), by omega, ?_, by omega, ?_, ?_⟩
    · show _ ≤ 2 * ((2 ^ n - 1 : Nat) : Int)
      omega
    · rw [e']
      intro ⟨l, r', lt', same, no⟩
      obtain ⟨a, b⟩ := lane_inj lt lt' same
      subst a; subst b
      rw [e] at no
      exact no ⟨c, m⟩
    · rw [e']
      intro i _ o ⟨l, r', lt', same, _, t⟩
      obtain ⟨a, b⟩ := lane_inj lt lt' same
      subst b
      rw [e, o] at t; cases t

/-- Whether bar `j` can come out doesn't depend on where `j` is noted. -/
theorem leaves_same {D : Plan n} {S S' : Out (Fin n)} {j : Fin n} (d : ∀ i, i ≠ j → S' i = S i) :
    D.Leaves S j → D.Leaves S' j := by
  rw [leaves_iff, leaves_iff]
  exact fun ⟨s, h0, h1, h2, h3, h4⟩ => ⟨s, h0, h1, h2, h3, fun i ne o => h4 i ne (d i ne ▸ o)⟩

/-- **The box plays the puzzle.** -/
theorem plan_is {Z : Puzzle (Out (Fin n))} (law : Lawful Z) (single : Single Z) :
    (planOf Z).mech.Is Z := by
  have up : ∀ {S S' : Out (Fin n)} {j}, Differ j S S' → S j = false → S' = add S j := by
    intro S S' j d c
    funext i
    by_cases e : i = j
    · subst e; simp [add, (sub_of_differ d c).2]
    · simp [add, e, d.2 i e]
  have iff : ∀ S S', (planOf Z).mech.step S S' ↔ Z.move S S' := by
    intro S S'
    have one : ∀ {S S' : Out (Fin n)} {j}, Differ j S S' → S j = false →
        ((planOf Z).Leaves S j ↔ Z.move S S') := fun d c => by
      rw [up d c]; exact plan_leaves law c
    have two : ∀ {j}, Differ j S S' → ((planOf Z).Leaves S j ↔ Z.move S S') := by
      intro j d
      cases c : S j
      · exact one d c
      · have c' : S' j = false := by
          have := d.1; rw [c] at this
          cases e : S' j <;> simp_all
        have d' : Differ j S' S := ⟨fun e => d.1 e.symm, fun i h => (d.2 i h).symm⟩
        exact ⟨fun l => law.back _ _ ((one d' c').1 (leaves_same d.2 l)),
          fun m => leaves_same d'.2 ((one d' c').2 (law.back _ _ m))⟩
    constructor
    · intro ⟨j, d, l⟩; exact (two d).1 l
    · intro m
      obtain ⟨j, d⟩ := single _ _ m
      exact ⟨j, d, (two d).2 m⟩
  have : (planOf Z).mech = Z.mech := by
    unfold Plan.mech Puzzle.mech
    have e : (planOf Z).mech.step = Z.move := funext fun S => funext fun S' => propext (iff S S')
    exact congrArg (fun st => (⟨Out (Fin n), st, id⟩ : Mech (Out (Fin n)))) e
  rw [this]
  exact Mech.is_iff.2 (Alike.refl _)

/-- Bars in such a box only block. -/
def Plan.blocks (D : Plan n) : Blocks D.mech where
  take T S := plus S T
  look _ _ := rfl
  gone _ _ h := plus_eq h
  step T S S' := by
    intro ⟨j, d, l⟩
    by_cases e : plus S T = plus S' T
    · exact .inl e
    · refine .inr ⟨j, ⟨fun e' => e (funext fun i => ?_), fun i ne => ?_⟩, ?_⟩
      · by_cases ij : i = j
        · rw [ij]; exact e'.symm
        · simp [plus, d.2 i ij]
      · simp [plus, d.2 i ne]
      · rw [leaves_iff] at l ⊢
        obtain ⟨s, h0, h1, h2, h3, h4⟩ := l
        refine ⟨s, h0, h1, h2, h3, fun i ne o => h4 i ne ?_⟩
        cases c : S i
        · rfl
        · simp [plus, c] at o

theorem Plan.fair (D : Plan n) : D.mech.Fair := fun _ _ ⟨j, d, l⟩ =>
  ⟨j, ⟨fun e => d.1 e.symm, fun i h => (d.2 i h).symm⟩, leaves_same d.2 l⟩

/-! ### Every part is one piece -/

/-- A way through the cubes of a solid, from cube to neighboring cube. -/
inductive Way (s : Solid) (a b c : Int) : Int → Int → Int → Prop
  | here : s a b c → Way s a b c a b c
  | next {x y z x' y' z'} : Way s a b c x y z →
      (((x' = x + 1 ∨ x' = x - 1) ∧ y' = y ∧ z' = z) ∨
       (x' = x ∧ (y' = y + 1 ∨ y' = y - 1) ∧ z' = z) ∨
       (x' = x ∧ y' = y ∧ (z' = z + 1 ∨ z' = z - 1))) →
      s x' y' z' → Way s a b c x' y' z'

/-- The solid is one connected piece. -/
def OnePiece (s : Solid) : Prop := ∃ a b c, s a b c ∧ ∀ x y z, s x y z → Way s a b c x y z

section pieces

variable {s : Solid} {a b c : Int}

theorem way_x {x x' y z : Int} (w : Way s a b c x y z)
    (h : ∀ t, (x ≤ t ∧ t ≤ x') ∨ (x' ≤ t ∧ t ≤ x) → s t y z) : Way s a b c x' y z :=
  along (fun t => Way s a b c t y z) (fun t => s t y z) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem way_y {x y y' z : Int} (w : Way s a b c x y z)
    (h : ∀ t, (y ≤ t ∧ t ≤ y') ∨ (y' ≤ t ∧ t ≤ y) → s x t z) : Way s a b c x y' z :=
  along (fun t => Way s a b c x t z) (fun t => s x t z) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem way_z {x y z z' : Int} (w : Way s a b c x y z)
    (h : ∀ t, (z ≤ t ∧ t ≤ z') ∨ (z' ≤ t ∧ t ≤ z) → s x y t) : Way s a b c x y z' :=
  along (fun t => Way s a b c x y t) (fun t => s x y t) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem bar_piece (D : Plan n) (i : Fin n) : OnePiece (D.bar i) := by
  have l := D.long_pos
  have core : ∀ x, 0 ≤ x → x ≤ D.long → D.bar i x 0 i.val := fun x h0 h1 =>
    ⟨rfl, .inl ⟨rfl, h0, h1⟩⟩
  refine ⟨0, 0, i.val, core 0 (by omega) (by omega), fun x y z h => ?_⟩
  have to : ∀ x, 0 ≤ x → x ≤ D.long → Way (D.bar i) 0 0 i.val x 0 i.val := fun x h0 h1 =>
    way_x (.here (core 0 (by omega) (by omega))) fun t _ => core t (by omega) (by omega)
  have ⟨hz, h'⟩ := h
  subst hz
  rcases h' with ⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, t⟩
  · exact to x h0 h1
  · exact .next (to _ (D.pin_in i).1 (D.pin_in i).2) (by omega) h
  · exact .next (to _ (D.tooth_in i x t).1 (D.tooth_in i x t).2) (by omega) h

theorem box_piece (D : Plan n) : OnePiece D.box := by
  have l := D.long_pos
  have p := D.play_pos
  have back : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n → D.box x (-5) z :=
    fun x z _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inl rfl))⟩
  have toBack : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n →
      Way D.box (-1) (-5) (-2) x (-5) z := fun x z h0 h1 h2 h3 =>
    way_x (way_z (.here (back _ _ (by omega) (by omega) (by omega) (by omega)))
      fun t _ => back _ _ (by omega) (by omega) (by omega) (by omega))
      fun t _ => back _ _ (by omega) (by omega) (by omega) (by omega)
  have floor : ∀ x y : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -5 ≤ y → y ≤ 4 → D.box x y (-2) :=
    fun x y _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inr (.inl rfl))))⟩
  have front : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n → D.box x 4 z :=
    fun x z _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inl rfl)))⟩
  have toFront : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n →
      Way D.box (-1) (-5) (-2) x 4 z := fun x z h0 h1 h2 h3 =>
    way_z (way_y (toBack x (-2) h0 h1 (by omega) (by omega))
      fun t _ => floor _ _ h0 h1 (by omega) (by omega))
      fun t _ => front _ _ h0 h1 (by omega) (by omega)
  have roof : ∀ x y : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -5 ≤ y → y ≤ 0 → D.box x y n :=
    fun x y _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by omega⟩)))))⟩
  have toRoof : ∀ x : Int, -1 ≤ x → x ≤ D.long + D.play + 1 →
      Way D.box (-1) (-5) (-2) x 0 n := fun x h0 h1 =>
    way_y (toBack x n h0 h1 (by omega) (by omega)) fun t _ => roof _ _ h0 h1 (by omega) (by omega)
  refine ⟨-1, -5, -2, back _ _ (by omega) (by omega) (by omega) (by omega), fun x y z h => ?_⟩
  have h' := h
  rcases h' with ⟨x0, x1, y0, y1, z0, z1, c⟩ | ⟨rfl, rfl, x0, x1, _⟩
  · rcases c with e | e | e | e | e | ⟨e, y2⟩ | ⟨e, z2, o⟩ | ⟨e, o⟩
    · exact way_y (toBack x z x0 x1 z0 z1) fun t _ =>
        .inl ⟨x0, x1, by omega, by omega, z0, z1, .inl e⟩
    · exact way_y (toBack x z x0 x1 z0 z1) fun t _ =>
        .inl ⟨x0, x1, by omega, by omega, z0, z1, .inr (.inl e)⟩
    · subst e; exact toBack x z x0 x1 z0 z1
    · subst e; exact toFront x z x0 x1 z0 z1
    · subst e
      exact way_y (toBack x _ x0 x1 z0 z1) fun t _ => floor _ _ x0 x1 (by omega) (by omega)
    · subst e
      exact way_y (toBack x _ x0 x1 z0 z1) fun t _ => roof _ _ x0 x1 (by omega) (by omega)
    · subst e
      have slat : ∀ t : Int, 0 ≤ t → t ≤ n → D.box x 1 t := fun t _ _ =>
        .inl ⟨x0, x1, by omega, by omega, by omega, by omega,
          .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, o⟩))))))⟩
      exact way_z (.next (toRoof x x0 x1) (by omega) (slat n (by omega) (by omega)))
        fun t _ => slat t (by omega) (by omega)
    · subst e; exact .next (toFront x z x0 x1 z0 z1) (by omega) h
  · exact .next (toRoof x (by omega) (by omega)) (by omega) h

end pieces

/-! ### The theorem -/

/-- **Exactly the lawful puzzles.** Take a puzzle on the sets of parts that are out, where a move
takes out one of `n` parts or puts one back. These three say the same.

1. The puzzle keeps the law: moves can be reversed, and they stay possible when more parts are out.
2. Some loose parts in some space show this puzzle. Any shapes, motions, inner places and hidden
   parts are allowed.
3. A box with `n` straight bars shows it. The box and every bar are connected solids made of unit
   cubes, and the bars slide. They all fit in at home. One bar moves at a time, all the way. -/
theorem take_apart_iff (Z : Puzzle (Out (Fin n))) (single : Single Z) :
    (Lawful Z ↔ ∃ K : Kit (Fin n), K.mech.Is Z) ∧
    (Lawful Z ↔ ∃ D : Plan n, OnePiece D.box ∧ (∀ i, OnePiece (D.bar i)) ∧
      (∀ S i, D.Room S i 0 0 0) ∧ D.mech.Is Z) :=
  ⟨⟨fun law => ⟨pairKit Z law, pair_is single⟩, fun ⟨_, h⟩ => kit_lawful h⟩,
    ⟨fun law => ⟨planOf Z, box_piece _, bar_piece _, fun _ _ => home_room, plan_is law single⟩,
      fun ⟨D, _, _, _, h⟩ => lawful_of_blocks D.blocks D.fair h⟩⟩

/-! ### A part that helps -/

/-- A key and a bolt. The bolt has a place halfway. It gets there only while the key is out. From
there it comes out only while the key is in, because the key pushes it. -/
def helper : Mech (Out Bool) where
  State := Bool × Fin 3
  step a b := (a.2 = b.2 ∧ a.1 ≠ b.1) ∨
    (a.1 = true ∧ b.1 = true ∧ ((a.2 = 0 ∧ b.2 = 1) ∨ (a.2 = 1 ∧ b.2 = 0))) ∨
    (a.1 = false ∧ b.1 = false ∧ ((a.2 = 1 ∧ b.2 = 2) ∨ (a.2 = 2 ∧ b.2 = 1)))
  look a i := if i then a.2 == 2 else a.1

/-- **With a helper a part must go back in.** Every step of `helper` can be taken back, and the bolt
comes out with three moves. But once the key is out, the bolt can't come out unless the key goes
back in. So `never_back` needs parts that only block. -/
theorem must_go_back : helper.Fair ∧ helper.Play (false, 0) 3 (false, 2) ∧
    ∀ k t, (stayOut helper fun i => !i).Play (true, 0) k t → helper.look t true = false := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    rcases h with h | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact .inl ⟨h.1.symm, h.2.symm⟩
    · exact .inr (.inl ⟨h2, h1, h.symm.imp And.symm And.symm⟩)
    · exact .inr (.inr ⟨h2, h1, h.symm.imp And.symm And.symm⟩)
  · have a : helper.Play (false, 0) 1 (true, 0) :=
      .turn .stay (.inl ⟨rfl, by decide⟩) fun e => by simpa [helper] using congrFun e false
    have b : helper.Play (false, 0) 1 (true, 1) :=
      .still a (.inr (.inl ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)) (by funext i; cases i <;> rfl)
    have c : helper.Play (false, 0) 2 (false, 1) :=
      .turn b (.inl ⟨rfl, by decide⟩) fun e => by simpa [helper] using congrFun e false
    exact .turn c (.inr (.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)) fun e => by
      have := congrFun e true
      revert this; decide
  · have key : ∀ k (t : Bool × Fin 3), (stayOut helper fun i => !i).Play (true, 0) k t →
        t.1 = true ∧ t.2 ≠ 2 := by
      intro k t p
      have step : ∀ b c : Bool × Fin 3, (stayOut helper fun i => !i).step b c →
          b.1 = true ∧ b.2 ≠ 2 → c.1 = true ∧ c.2 ≠ 2 := by
        intro b c ⟨h, _, o⟩ ⟨b1, b2⟩
        have c1 : c.1 = true := o false rfl
        refine ⟨c1, ?_⟩
        rcases h with h | ⟨_, _, h⟩ | ⟨h, _⟩
        · exact h.1 ▸ b2
        · rcases h with h | h <;> rw [h.2] <;> decide
        · rw [b1] at h; cases h
      induction p with
      | stay => exact ⟨rfl, by decide⟩
      | still _ h _ ih => exact step _ _ h ih
      | turn _ h _ ih => exact step _ _ h ih
    intro k t p
    have := (key k t p).2
    show (t.2 == 2) = false
    simpa using this

end TakeApart

#print axioms TakeApart.take_apart_iff
#print axioms TakeApart.never_back
#print axioms TakeApart.only_in
#print axioms TakeApart.out_first
#print axioms TakeApart.short
#print axioms TakeApart.no_wrong_move
#print axioms TakeApart.union_families
#print axioms TakeApart.single_families
#print axioms TakeApart.must_go_back
