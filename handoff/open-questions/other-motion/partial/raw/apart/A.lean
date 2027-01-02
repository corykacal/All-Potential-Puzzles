-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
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
    exact play_le (M := stayOut M T) (Nat.le_succ_of_le mk) q (go _ _ h) fun _ => Nat.succ_le_succ mk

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
single parts. If a group may move, then so may a smaller one. Parts that are not shown may be hidden helpers
or parts that never come out. -/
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
