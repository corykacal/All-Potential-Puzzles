-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StepGraphs
/-!
Three bars on rails that are every simple graph, and the least size of such machines.

A machine runs on rails if no two of its moves can be exchanged.

## The machine

Two bars are rulers, `u` with `3n-1` places and `v` with `4n-1`. The third is a latch with three.
The machine shows the state `i` when the latch is low and `u` is at one of its places for `i`, and
when the latch is high and `v` is at one of its places for `i`. With the latch in the middle both
rulers have to be at a mark k. If these marks belong to one state the pose shows this state. If
they belong to two states joined by a move, the pose is the corridor between them. Only the
contacts between the two rulers depend on the graph (`one_table`).

* `rails_board`: for every simple graph on `n` states, the number of places, no two moves that can
  be exchanged, every station a tree, every corridor a single pose that touches exactly one pose of
  each of its two stations, every legal pose in exactly one of these, and exact play: a play can
  enter exactly the states of a list in this order if and only if the list is a walk.
* `crossings`: a play with exactly `k` crossings exists if and only if there is a walk of `k` moves.
* `parent_station`, `parent_only`: in a station every pose except the middle one has a parent one
  move away, and every move inside the station joins a pose and its parent.
* `reading`, `reading_sharp`: the same machine for any list of arcs without loops, in the words of
  StepGraphs.lean. So its theorems on plays and their deformations apply.

## The bound

* `rails_law`: let `n` be at least 6 and let `N` bars with at most `ℓ` places each be every simple
  graph on `n` states by a change of contacts, always on rails. The stations may be chosen anew for
  each graph. Then `9 ^ M ≤ 2 ^ (N(N-1)/2 * ℓ^2) * n! * 8 ^ (2n - 9 + M)` with
  `M = n(n-1)/2 - 3(n-3)`.
* `bars_times_places`: so the product of bars and places is at least `0.4 n` for `n` from 4000 on.
* `three_bars_every`: the three bars above satisfy the assumption for every `n`.
* `reduce`, `few_graphs`: the reason. On rails the poses and moves form a graph with as many
  independent loops as the puzzle (`few_moves`). Without its dead ends and with chains shortened it
  has few edges, and the puzzle arises by contracting some of them.

## Words

`Machine`, `Legal` and `Slide` are those of PairGates.lean, `Play`, `Tree` and `Reading` those of
StepGraphs.lean. A tree is a nonempty connected set of poses in which every move is a bridge.
`OnRails` says that of the four poses made by the moves of two different bars in the two orders at
least one is not legal. `route` lists the states that a play enters. Going into a corridor and back
to the same station counts as nothing. `Plays M G` says that the legal poses of `M` split into
connected and simply connected stations and corridors, one for each state and each move of `G`,
with one move at each end of a corridor and no others between them.

Not covered: shapes, continuous motion, rulers cut into short bars, the step from the topological
words of the note to `Plays`, and machines in which two moves can be exchanged. See
research/bars/on_rails.md.
-/
namespace RailsBoard

open PairGates (Machine Slide)
open StepGraphs (Play Path Tree Graph Place Reading)

/-! ## The machine -/

/-- The three bars: the rulers `u` and `v` and the latch. -/
inductive Bar
  | u | v | latch
  deriving DecidableEq

/-- The marks k of state `i` on the ruler `u` and of state `j` on the ruler `v` fit if `i = j` or
    `(i, j)` is an arc. This is the only thing that depends on the puzzle. -/
def Fits {n : Nat} (A : Fin n → Fin n → Prop) (i j : Nat) : Prop :=
  i = j ∨ ∃ v w : Fin n, v.val = i ∧ w.val = j ∧ A v w

/-- Contacts of the two rulers. Free if `u` is at an a or `v` at an s. Otherwise both are at a k
    and the states fit. -/
def Plate {n : Nat} (A : Fin n → Fin n → Prop) (x y : Nat) : Prop :=
  x % 3 = 0 ∨ y % 4 = 0 ∨ (x % 3 = 1 ∧ y % 4 = 2 ∧ Fits A (x / 3) (y / 4))

/-- Contacts of `u` and the latch. Low: not at a g. Middle: at a k. High: free. -/
def Hold (x z : Nat) : Prop := (z = 0 → x % 3 ≠ 2) ∧ (z = 1 → x % 3 = 1)

/-- Contacts of `v` and the latch. Low: free. Middle: at a k. High: not at a g. -/
def Lift (y z : Nat) : Prop := (z = 1 → y % 4 = 2) ∧ (z = 2 → y % 4 ≠ 3)

/-- Two rulers and a latch. The ruler `u` has the places a, k, g for each state and `v` has
    s, c, k, g, both without the last g. The places count from 0. -/
def rails (n : Nat) (A : Fin n → Fin n → Prop) : Machine Bar where
  top
    | .u => 3 * n - 2
    | .v => 4 * n - 2
    | .latch => 2
  ok
    | .u, .v => Plate A
    | .v, .u => fun y x => Plate A x y
    | .u, .latch => Hold
    | .latch, .u => fun z x => Hold x z
    | .v, .latch => Lift
    | .latch, .v => fun z y => Lift y z
    | _, _ => fun _ _ => True

/-- One move of a machine: some bar slides by one place. -/
def Step {I : Type} (p q : I → Nat) : Prop := ∃ i, Slide i p q

/-- The pose with the given places. -/
def pose (x y z : Nat) : Bar → Nat
  | .u => x
  | .v => y
  | .latch => z

theorem Step.symm {I : Type} {p q : I → Nat} (h : Step p q) : Step q p :=
  let ⟨i, h⟩ := h; ⟨i, h.back⟩

theorem Step.ne {I : Type} {p q : I → Nat} (h : Step p q) : p ≠ q := by
  rintro rfl
  obtain ⟨i, h⟩ := h
  have := h.one
  omega

theorem pose_eta (p : Bar → Nat) : pose (p .u) (p .v) (p .latch) = p := by
  funext i; cases i <;> rfl

theorem pose_ext {p q : Bar → Nat} (a : p .u = q .u) (b : p .v = q .v)
    (c : p .latch = q .latch) : p = q := by
  funext i; cases i <;> assumption

/-- One step in numbers. -/
theorem step_iff {p q : Bar → Nat} : Step p q ↔
    ((q .u = p .u + 1 ∨ p .u = q .u + 1) ∧ q .v = p .v ∧ q .latch = p .latch) ∨
    (q .u = p .u ∧ (q .v = p .v + 1 ∨ p .v = q .v + 1) ∧ q .latch = p .latch) ∨
    (q .u = p .u ∧ q .v = p .v ∧ (q .latch = p .latch + 1 ∨ p .latch = q .latch + 1)) := by
  constructor
  · rintro ⟨i, h⟩
    cases i
    · exact Or.inl ⟨h.one, h.rest _ (by decide), h.rest _ (by decide)⟩
    · exact Or.inr (Or.inl ⟨h.rest _ (by decide), h.one, h.rest _ (by decide)⟩)
    · exact Or.inr (Or.inr ⟨h.rest _ (by decide), h.rest _ (by decide), h.one⟩)
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact ⟨.u, a, fun j ne => by cases j <;> first | exact absurd rfl ne | assumption⟩
    · exact ⟨.v, b, fun j ne => by cases j <;> first | exact absurd rfl ne | assumption⟩
    · exact ⟨.latch, c, fun j ne => by cases j <;> first | exact absurd rfl ne | assumption⟩

section
variable {n : Nat} {A : Fin n → Fin n → Prop} {p q r s : Bar → Nat}

theorem legal_iff : (rails n A).Legal p ↔
    (p .u ≤ 3 * n - 2 ∧ p .v ≤ 4 * n - 2 ∧ p .latch ≤ 2) ∧
      Plate A (p .u) (p .v) ∧ Hold (p .u) (p .latch) ∧ Lift (p .v) (p .latch) := by
  constructor
  · intro h
    exact ⟨⟨h.low .u, h.low .v, h.low .latch⟩, h.fit .u .v (by decide),
      h.fit .u .latch (by decide), h.fit .v .latch (by decide)⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩
    refine ⟨fun i => by cases i <;> assumption, fun i j ne => ?_⟩
    cases i <;> cases j <;> first | exact absurd rfl ne | assumption

/-! ### No legal square -/

/-- Of the two rulers never both can move: one of the four corners of such a square is closed. -/
theorem rulers_locked {x x' y y' : Nat} (hx : x' = x + 1 ∨ x = x' + 1)
    (hy : y' = y + 1 ∨ y = y' + 1) (a : Plate A x y) (b : Plate A x' y) (c : Plate A x y')
    (d : Plate A x' y') : False := by
  unfold Plate at a b c d
  have a := a.imp id (·.imp id fun h => And.intro h.1 h.2.1)
  have b := b.imp id (·.imp id fun h => And.intro h.1 h.2.1)
  have c := c.imp id (·.imp id fun h => And.intro h.1 h.2.1)
  have d := d.imp id (·.imp id fun h => And.intro h.1 h.2.1)
  omega

/-- Next to a pose with the latch in the middle the rulers are fixed. -/
theorem middle_alone (hp : (rails n A).Legal p) (hq : (rails n A).Legal q) (s : Step p q)
    (z : p .latch = 1) : q .u = p .u ∧ q .v = p .v := by
  have a := (legal_iff.mp hp).2
  have b := (legal_iff.mp hq).2
  simp only [Hold, Lift] at a b
  rcases step_iff.mp s with h | h | h
  · have := a.2.1.2 z; have := b.2.1.2 (by omega); omega
  · have := a.2.2.1 z; have := b.2.2.1 (by omega); omega
  · exact ⟨h.1, h.2.1⟩

end

/-- A round trip of four moves through four different poses slides two bars in turn. -/
theorem square_sides {I : Type} {c d e f : I → Nat} (cd : Step c d) (de : Step d e) (cf : Step c f)
    (fe : Step f e) (ce : c ≠ e) (df : d ≠ f) :
    ∃ i j, i ≠ j ∧ Slide i c d ∧ Slide j d e ∧ Slide j c f ∧ Slide i f e := by
  obtain ⟨i, cd⟩ := cd
  obtain ⟨j, de⟩ := de
  obtain ⟨k, cf⟩ := cf
  obtain ⟨l, fe⟩ := fe
  by_cases ij : i = j
  · subst ij
    exfalso
    have far : e i ≠ c i := fun h => ce <| funext fun m => by
      by_cases m' : m = i
      · subst m'; exact h.symm
      · rw [de.rest m m', cd.rest m m']
    have o1 := cd.one
    have o2 := de.one
    have o3 := cf.one
    have o4 := fe.one
    have ki : k = i := Classical.byContradiction fun h => by
      have a := cf.rest i (Ne.symm h)
      by_cases li : l = i
      · subst li; omega
      · have b := fe.rest i (Ne.symm li)
        omega
    subst ki
    have li : l = k := Classical.byContradiction fun h => by
      have b := fe.rest k (Ne.symm h)
      omega
    subst li
    refine df (funext fun m => ?_)
    by_cases m' : m = l
    · subst m'; omega
    · rw [cd.rest m m', cf.rest m m']
  · have o1 := cd.one
    have o2 := de.one
    have o3 := cf.one
    have o4 := fe.one
    have a1 := de.rest i ij
    have a2 := cd.rest j (Ne.symm ij)
    have kj : k = j := Classical.byContradiction fun h => by
      have b1 := cf.rest j (Ne.symm h)
      have lj : l = j := Classical.byContradiction fun h' => by
        have b2 := fe.rest j (Ne.symm h')
        omega
      subst lj
      refine df (funext fun m => ?_)
      by_cases m' : m = l
      · subst m'; omega
      · have c1 := fe.rest m m'
        have c2 := de.rest m m'
        omega
    subst kj
    have li : l = i := Classical.byContradiction fun h => by
      have b1 := fe.rest i (Ne.symm h)
      have b2 := cf.rest i ij
      omega
    subst li
    exact ⟨l, k, ij, cd, de, cf, fe⟩

/-- **On rails.** No two moves of a machine can be exchanged: of the four poses that the moves of
    two different bars make in the two orders, one is not legal. -/
def OnRails {I : Type} (M : Machine I) : Prop :=
  ∀ {i j : I} {p q r s : I → Nat}, i ≠ j → M.Legal p → M.Legal q → M.Legal r → M.Legal s →
    Slide i p q → Slide j q r → Slide j p s → Slide i s r → False

theorem OnRails.flat {I : Type} {M : Machine I} (h : OnRails M) {c d e f : I → Nat}
    (hc : M.Legal c) (hd : M.Legal d) (he : M.Legal e) (hf : M.Legal f) (cd : Step c d)
    (de : Step d e) (cf : Step c f) (fe : Step f e) : c = e ∨ d = f := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨i, j, ij, a, b, a', b'⟩ := square_sides cd de cf fe (fun h => no (Or.inl h))
    (fun h => no (Or.inr h))
  exact h ij hc hd he hf a b a' b'

section
variable {n : Nat} {A : Fin n → Fin n → Prop} {p q r s : Bar → Nat}

theorem rails_latch {i : Bar} (ne : i ≠ .latch) (hp : (rails n A).Legal p)
    (hq : (rails n A).Legal q) (hr : (rails n A).Legal r) (hs : (rails n A).Legal s)
    (pq : Slide i p q) (ps : Slide .latch p s) (sr : Slide i s r) :
    False := by
  have a := (legal_iff.mp hp).1.2.2
  have d := (legal_iff.mp hs).1.2.2
  have o2 := ps.one
  have o3 := pq.rest _ ne.symm
  have move : ∀ {p q : Bar → Nat}, (rails n A).Legal p → (rails n A).Legal q → Slide i p q →
      p .latch ≠ 1 := by
    intro p q hp hq pq z
    have := middle_alone hp hq ⟨i, pq⟩ z
    have := pq.one
    cases i
    · omega
    · omega
    · exact ne rfl
  have := move hp hq pq
  have := move hs hr sr
  omega

theorem rails_onRails : OnRails (rails n A) := by
  intro i j p q r s ij hp hq hr hs pq qr ps sr
  by_cases j' : j = .latch
  · subst j'; exact rails_latch ij hp hq hr hs pq ps sr
  by_cases i' : i = .latch
  · subst i'; exact rails_latch j' hp hs hr hq ps pq qr
  have key : ∀ {p q r s : Bar → Nat}, (rails n A).Legal p → (rails n A).Legal q →
      (rails n A).Legal r → (rails n A).Legal s → Slide .u p q → Slide .v q r → Slide .v p s →
      Slide .u s r → False := by
    intro p q r s hp hq hr hs pq qr ps sr
    have a := (legal_iff.mp hp).2.1
    have b := (legal_iff.mp hq).2.1
    have c := (legal_iff.mp hr).2.1
    have d := (legal_iff.mp hs).2.1
    have e1 := pq.rest .v (by decide)
    have e2 := qr.rest .u (by decide)
    have e3 := ps.rest .u (by decide)
    have e4 := sr.rest .v (by decide)
    rw [e1] at b
    rw [e2, e4] at c
    rw [e3] at d
    exact rulers_locked pq.one ps.one a b d c
  cases i <;> cases j <;> first
    | exact absurd rfl ij
    | exact absurd rfl i'
    | exact absurd rfl j'
    | exact key hp hq hr hs pq qr ps sr
    | exact key hp hs hr hq ps sr pq qr

/-! ### Stations -/

/-- At the number `i`: the latch is low and `u` at a place of `i`, or the latch is high and `v` at
    a place of `i`, or the latch is in the middle and both are. -/
def At (i : Nat) (p : Bar → Nat) : Prop :=
  (p .latch = 0 ∧ p .u / 3 = i) ∨ (p .latch = 1 ∧ p .u / 3 = i ∧ p .v / 4 = i) ∨
    (p .latch = 2 ∧ p .v / 4 = i)

/-- The legal poses of state `i`. -/
def Station (A : Fin n → Fin n → Prop) (i : Nat) (p : Bar → Nat) : Prop :=
  (rails n A).Legal p ∧ At i p

/-- The number of moves from a pose of state `i` to the pose of `i` with the latch in the middle. -/
def height (i : Nat) (p : Bar → Nat) : Nat :=
  if p .latch = 1 then 0
  else if p .u = 3 * i + 1 ∧ p .v = 4 * i + 2 then 1
  else if p .latch = 0 then
    2 + (p .v - (4 * i + 2)) + (4 * i + 2 - p .v) + p .u % 3
  else if p .u = 3 * i then 2 + (4 * i + 2 - p .v)
  else if p .v = 4 * i then 4 + (p .u - 3 * i) + (3 * i - p .u)
  else 4 + (3 * (p .u / 3) - 3 * i) + (3 * i - 3 * (p .u / 3)) + p .v % 4 + p .u % 3

/-- All poses of a station. -/
theorem station_cases {i : Nat} : Station A i p ↔
    p .u ≤ 3 * n - 2 ∧ p .v ≤ 4 * n - 2 ∧
    ((p .latch = 0 ∧ ((p .u = 3 * i) ∨ (p .u = 3 * i + 1 ∧ p .v % 4 = 0) ∨
        (p .u = 3 * i + 1 ∧ p .v % 4 = 2 ∧ Fits A i (p .v / 4)))) ∨
     (p .latch = 1 ∧ p .u = 3 * i + 1 ∧ p .v = 4 * i + 2) ∨
     (p .latch = 2 ∧ ((p .v = 4 * i) ∨ (p .u % 3 = 0 ∧ p .v = 4 * i + 1) ∨
        (p .u % 3 = 0 ∧ p .v = 4 * i + 2) ∨
        (p .u % 3 = 1 ∧ p .v = 4 * i + 2 ∧ Fits A (p .u / 3) i)))) := by
  unfold Station At
  rw [legal_iff]
  unfold Plate Hold Lift
  constructor
  · rintro ⟨⟨⟨a, b, -⟩, c, d, e⟩, f | f | f⟩
    · refine ⟨a, b, Or.inl ⟨f.1, ?_⟩⟩
      rw [f.2] at c
      have := d.1 f.1
      rcases c with c | c | c
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨by omega, c.2⟩)
    · exact ⟨a, b, Or.inr (Or.inl ⟨f.1, by have := d.2 f.1; omega, by have := e.1 f.1; omega⟩)⟩
    · refine ⟨a, b, Or.inr (Or.inr ⟨f.1, ?_⟩)⟩
      rw [f.2] at c
      have := e.2 f.1
      rcases c with c | c | c
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨c.1, by omega, c.2.2⟩))
  · rintro ⟨a, b, ⟨c, d⟩ | ⟨c, d, e⟩ | ⟨c, d⟩⟩
    · refine ⟨⟨⟨a, b, by omega⟩, ?_, by omega, by omega⟩, Or.inl ⟨c, by omega⟩⟩
      rcases d with d | d | ⟨d, e, f⟩
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨by omega, e, by rwa [show p .u / 3 = i by omega]⟩)
    · refine ⟨⟨⟨a, b, by omega⟩, ?_, by omega, by omega⟩, Or.inr (Or.inl ⟨c, by omega, by omega⟩)⟩
      exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)
    · refine ⟨⟨⟨a, b, by omega⟩, ?_, by omega, by omega⟩, Or.inr (Or.inr ⟨c, by omega⟩)⟩
      rcases d with d | d | d | ⟨d, e, f⟩
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨d, by omega, by rwa [show p .v / 4 = i by omega]⟩)

end

section
variable {n : Nat} {A : Fin n → Fin n → Prop} {p q r s : Bar → Nat}

/-- The next pose on the way to the middle of the station. -/
def parent (i : Nat) (p : Bar → Nat) : Bar → Nat :=
  let x := p .u
  let y := p .v
  let z := p .latch
  if z = 1 then p
  else if x = 3 * i + 1 ∧ y = 4 * i + 2 then pose x y 1
  else if z = 0 then
    if x % 3 = 1 then pose (x - 1) y z
    else if y = 4 * i + 2 then pose (x + 1) y z
    else if y < 4 * i + 2 then pose x (y + 1) z else pose x (y - 1) z
  else if x = 3 * i then if y = 4 * i + 2 then pose (x + 1) y z else pose x (y + 1) z
  else if y = 4 * i then if x < 3 * i then pose (x + 1) y z else pose (x - 1) y z
  else if x % 3 = 1 then pose (x - 1) y z else pose x (y - 1) z

def root (i : Nat) : Bar → Nat := pose (3 * i + 1) (4 * i + 2) 1

theorem height_pose (i x y z : Nat) : height i (pose x y z) =
  if z = 1 then 0
  else if x = 3 * i + 1 ∧ y = 4 * i + 2 then 1
  else if z = 0 then
    2 + (y - (4 * i + 2)) + (4 * i + 2 - y) + x % 3
  else if x = 3 * i then 2 + (4 * i + 2 - y)
  else if y = 4 * i then 4 + (x - 3 * i) + (3 * i - x)
  else 4 + (3 * (x / 3) - 3 * i) + (3 * i - 3 * (x / 3)) + y % 4 + x % 3 := rfl

/-- What the poses of a station look like when the arcs are forgotten. -/
theorem loose {i x y z : Nat} (h : Station A i (pose x y z)) :
    x ≤ 3 * n - 2 ∧ y ≤ 4 * n - 2 ∧
    ((z = 0 ∧ (x = 3 * i ∨ (x = 3 * i + 1 ∧ (y % 4 = 0 ∨ y % 4 = 2)))) ∨
     (z = 1 ∧ x = 3 * i + 1 ∧ y = 4 * i + 2) ∨
     (z = 2 ∧ (y = 4 * i ∨ (x % 3 = 0 ∧ y = 4 * i + 1) ∨ (x % 3 ≤ 1 ∧ y = 4 * i + 2)))) := by
  have k := station_cases.mp h
  simp only [pose] at k
  obtain ⟨a, b, ⟨c, d | d | ⟨d, e, -⟩⟩ | c | ⟨c, d | d | d | ⟨d, e, -⟩⟩⟩ := k <;>
    exact ⟨a, b, by omega⟩

/-- These poses belong to the station whatever the arcs are. -/
theorem sure {i x y z : Nat} (a : x ≤ 3 * n - 2) (b : y ≤ 4 * n - 2)
    (k : (z = 0 ∧ x = 3 * i) ∨ (x = 3 * i + 1 ∧ y = 4 * i + 2 ∧ z ≤ 2) ∨
      (z = 2 ∧ (y = 4 * i ∨ (x % 3 = 0 ∧ (y = 4 * i + 1 ∨ y = 4 * i + 2))))) :
    Station A i (pose x y z) := by
  refine station_cases.mpr ?_
  simp only [pose]
  refine ⟨a, b, ?_⟩
  rcases k with ⟨rfl, k⟩ | ⟨k, l, m⟩ | ⟨rfl, k | ⟨k, l | l⟩⟩
  · exact Or.inl ⟨rfl, Or.inl k⟩
  · have f : Fits A i i := Or.inl rfl
    have e1 : y / 4 = i := by omega
    have e2 : x / 3 = i := by omega
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with h | h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr ⟨k, by omega, by rwa [e1]⟩)⟩
    · exact Or.inr (Or.inl ⟨h, k, l⟩)
    · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inr (Or.inr ⟨by omega, l, by rwa [e2]⟩))⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inl k⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨k, l⟩)⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨k, l⟩))⟩)

theorem step_u {x x' y z : Nat} (h : x' = x + 1 ∨ x = x' + 1) : Step (pose x y z) (pose x' y z) :=
  step_iff.mpr (Or.inl ⟨h, rfl, rfl⟩)

theorem step_v {x y y' z : Nat} (h : y' = y + 1 ∨ y = y' + 1) : Step (pose x y z) (pose x y' z) :=
  step_iff.mpr (Or.inr (Or.inl ⟨rfl, h, rfl⟩))

theorem step_latch {x y z z' : Nat} (h : z' = z + 1 ∨ z = z' + 1) :
    Step (pose x y z) (pose x y z') :=
  step_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, h⟩))

theorem height_root (i x y : Nat) : height i (pose x y 1) = 0 := rfl

theorem height_door (i z : Nat) (h : z ≠ 1) : height i (pose (3 * i + 1) (4 * i + 2) z) = 1 := by
  rw [height_pose, if_neg h, if_pos ⟨rfl, rfl⟩]

theorem height_low {i x y : Nat} (h : ¬ (x = 3 * i + 1 ∧ y = 4 * i + 2)) : height i (pose x y 0) =
    2 + (y - (4 * i + 2)) + (4 * i + 2 - y) + x % 3 := by
  rw [height_pose, if_neg (by decide), if_neg h, if_pos rfl]

theorem height_home (i y : Nat) : height i (pose (3 * i) y 2) = 2 + (4 * i + 2 - y) := by
  rw [height_pose, if_neg (by decide), if_neg (by omega), if_neg (by decide), if_pos rfl]

theorem height_row {i x : Nat} (h : x ≠ 3 * i) :
    height i (pose x (4 * i) 2) = 4 + (x - 3 * i) + (3 * i - x) := by
  rw [height_pose, if_neg (by decide), if_neg (by omega), if_neg (by decide), if_neg h, if_pos rfl]

theorem height_high {i x y : Nat} (h : x ≠ 3 * i) (k : ¬ (x = 3 * i + 1 ∧ y = 4 * i + 2))
    (l : y ≠ 4 * i) : height i (pose x y 2) =
      4 + (3 * (x / 3) - 3 * i) + (3 * i - 3 * (x / 3)) + y % 4 + x % 3 := by
  rw [height_pose, if_neg (by decide), if_neg k, if_neg (by decide), if_neg h, if_neg l]

/-- The parent in all cases, as one list. -/
theorem parent_cases {i x y z : Nat} (hi : i < n) (h : Station A i (pose x y z)) (ne : z ≠ 1) :
    ∃ x' y' z', parent i (pose x y z) = pose x' y' z' ∧ Station A i (pose x' y' z') ∧
      Step (pose x y z) (pose x' y' z') ∧
      height i (pose x y z) = height i (pose x' y' z') + 1 := by
  obtain ⟨a, b, k⟩ := loose h
  have high : z = 0 ∨ z = 2 := by omega
  unfold parent
  simp only [pose]
  rw [if_neg ne]
  by_cases c : x = 3 * i + 1 ∧ y = 4 * i + 2
  · rw [if_pos c]
    obtain ⟨rfl, rfl⟩ := c
    refine ⟨_, _, _, rfl, sure a b (by omega), step_latch (by omega), ?_⟩
    rw [height_door _ _ ne, height_root]
  rw [if_neg c]
  rcases high with rfl | rfl
  · rw [if_pos rfl]
    split
    · refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
      rw [height_low c, height_low (by omega)]; omega
    split
    · refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
      rename_i e
      subst e
      have e : x = 3 * i := by omega
      subst e
      rw [height_low c, height_door _ _ (by decide)]; omega
    split
    · refine ⟨_, _, _, rfl, sure a (by omega) (by omega), step_v (by omega), ?_⟩
      rw [height_low c, height_low (by omega)]; omega
    · refine ⟨_, _, _, rfl, sure a (by omega) (by omega), step_v (by omega), ?_⟩
      rw [height_low c, height_low (by omega)]; omega
  · rw [if_neg (by decide)]
    split
    · rename_i e
      subst e
      split
      · rename_i e
        subst e
        refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
        rw [height_home, height_door _ _ (by decide)]; omega
      · refine ⟨_, _, _, rfl, sure a (by omega) (by omega), step_v (by omega), ?_⟩
        rw [height_home, height_home]; omega
    · rename_i x0
      split
      · rename_i e
        subst e
        split
        · refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
          by_cases e : x + 1 = 3 * i
          · rw [height_row x0, e, height_home]; omega
          · rw [height_row x0, height_row e]; omega
        · refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
          by_cases e : x - 1 = 3 * i
          · rw [height_row x0, e, height_home]; omega
          · rw [height_row x0, height_row e]; omega
      · rename_i y0
        split
        · refine ⟨_, _, _, rfl, sure (by omega) b (by omega), step_u (by omega), ?_⟩
          rw [height_high x0 c y0, height_high (by omega) (by omega) y0]; omega
        · refine ⟨_, _, _, rfl, sure a (by omega) (by omega), step_v (by omega), ?_⟩
          by_cases e : y - 1 = 4 * i
          · rw [height_high x0 c y0, e, height_row x0]; omega
          · rw [height_high x0 c y0, height_high x0 (by omega) e]; omega

/-- Every pose of a station except the middle one has a parent in the station, one move away and
    one move nearer to the middle. -/
theorem parent_station {i : Nat} (hi : i < n) (h : Station A i p) (ne : p ≠ root i) :
    Station A i (parent i p) ∧ Step p (parent i p) ∧ height i p = height i (parent i p) + 1 := by
  rw [← pose_eta p] at h ne ⊢
  have z : p .latch ≠ 1 := fun z => by
    obtain ⟨_, _, k⟩ := loose h
    have k : p .u = 3 * i + 1 ∧ p .v = 4 * i + 2 := by omega
    exact ne (by rw [k.1, k.2, z]; rfl)
  obtain ⟨x, y, z, e, k⟩ := parent_cases hi h z
  rw [e]; exact k

theorem parent_up_u {i x y z : Nat} (hi : i < n) (h : Station A i (pose x y z))
    (k : Station A i (pose (x + 1) y z)) :
    pose (x + 1) y z = parent i (pose x y z) ∨ pose x y z = parent i (pose (x + 1) y z) := by
  obtain ⟨-, -, a⟩ := loose h
  obtain ⟨-, -, b⟩ := loose k
  have c : (z = 0 ∧ x = 3 * i) ∨ (z = 2 ∧ y = 4 * i) ∨ (z = 2 ∧ x % 3 = 0 ∧ y = 4 * i + 2) := by
    omega
  clear h k a b hi
  simp only [parent, pose]
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, c, rfl⟩
  · by_cases l : y = 4 * i + 2
    · left
      rw [if_neg (by decide), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos l]
    · right
      rw [if_neg (by decide), if_neg (by omega), if_pos rfl, if_pos (by omega)]; rfl
  · by_cases l : x < 3 * i
    · left
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_neg (by omega), if_pos rfl,
        if_pos l]
    · right
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_neg (by omega), if_pos rfl,
        if_neg (by omega)]; rfl
  · by_cases l : x = 3 * i
    · left
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_pos l, if_pos rfl]
    · right
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]; rfl

theorem parent_up_v {i x y z : Nat} (hi : i < n) (h : Station A i (pose x y z))
    (k : Station A i (pose x (y + 1) z)) :
    pose x (y + 1) z = parent i (pose x y z) ∨ pose x y z = parent i (pose x (y + 1) z) := by
  obtain ⟨-, -, a⟩ := loose h
  obtain ⟨-, -, b⟩ := loose k
  have c : (z = 0 ∧ x = 3 * i) ∨ (z = 2 ∧ x % 3 = 0 ∧ (y = 4 * i ∨ y = 4 * i + 1)) := by
    omega
  clear h k a b hi
  simp only [parent, pose]
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, c, d⟩
  · by_cases l : y < 4 * i + 2
    · left
      rw [if_neg (by decide), if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
        if_pos l]
    · right
      rw [if_neg (by decide), if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]; rfl
  · by_cases l : x = 3 * i
    · left
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_pos l, if_neg (by omega)]
    · right
      rw [if_neg (by decide), if_neg (by omega), if_neg (by decide), if_neg l,
        if_neg (by omega), if_neg (by omega)]; rfl

theorem parent_up_latch {i x y z : Nat} (h : Station A i (pose x y z))
    (k : Station A i (pose x y (z + 1))) :
    pose x y (z + 1) = parent i (pose x y z) ∨ pose x y z = parent i (pose x y (z + 1)) := by
  obtain ⟨-, -, a⟩ := loose h
  obtain ⟨-, -, b⟩ := loose k
  have c : x = 3 * i + 1 ∧ y = 4 * i + 2 ∧ (z = 0 ∨ z = 1) := by omega
  obtain ⟨rfl, rfl, rfl | rfl⟩ := c
  · left
    simp only [parent, pose]
    rw [if_neg (by decide), if_pos ⟨trivial, trivial⟩]
  · right
    simp only [parent, pose]
    rw [if_neg (by decide), if_pos ⟨trivial, trivial⟩]

/-- Every move inside a station joins a pose and its parent. -/
theorem parent_only {i : Nat} (hi : i < n) (h : Station A i p) (k : Station A i q) (s : Step p q) :
    q = parent i p ∨ p = parent i q := by
  have up : ∀ {p q : Bar → Nat}, Station A i p → Station A i q →
      ((q .u = p .u + 1 ∧ q .v = p .v ∧ q .latch = p .latch) ∨
       (q .u = p .u ∧ q .v = p .v + 1 ∧ q .latch = p .latch) ∨
       (q .u = p .u ∧ q .v = p .v ∧ q .latch = p .latch + 1)) →
      q = parent i p ∨ p = parent i q := by
    intro p q h k s
    rw [← pose_eta p] at h ⊢
    rw [← pose_eta q] at k ⊢
    rcases s with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] at k ⊢
    · exact parent_up_u hi h k
    · exact parent_up_v hi h k
    · exact parent_up_latch h k
  rcases step_iff.mp s with ⟨a | a, b, c⟩ | ⟨a, b | b, c⟩ | ⟨a, b, c | c⟩
  · exact up h k (Or.inl ⟨a, b, c⟩)
  · exact (up k h (Or.inl ⟨a, b.symm, c.symm⟩)).symm
  · exact up h k (Or.inr (Or.inl ⟨a, b, c⟩))
  · exact (up k h (Or.inr (Or.inl ⟨a.symm, b, c.symm⟩))).symm
  · exact up h k (Or.inr (Or.inr ⟨a, b, c⟩))
  · exact (up k h (Or.inr (Or.inr ⟨a.symm, b.symm, c⟩))).symm

theorem root_station {i : Nat} (hi : i < n) : Station A i (root i) :=
  sure (by omega) (by omega) (by omega)

theorem parent_root (i : Nat) : parent i (root i) = root i := rfl

/-- The height drops by one from a pose to its parent, also read backwards from a move. -/
theorem lower_parent {i : Nat} (hi : i < n) (h : Station A i p) (k : Station A i q)
    (s : Step p q) (l : height i q < height i p) : q = parent i p := by
  rcases parent_only hi h k s with e | e
  · exact e
  · by_cases r : q = root i
    · have e : p = q := by rw [e, r, parent_root]
      rw [e] at l; exact absurd l (Nat.lt_irrefl _)
    · have := (parent_station hi k r).2.2
      rw [← e] at this; omega

/-- **Every station is a tree of poses.** -/
theorem station_tree {i : Nat} (hi : i < n) : Tree Step (Station A i) := by
  refine Tree.of_rank Step.symm (height i) (root i) (root_station hi) ?_ ?_ ?_
  · intro c hc ne
    obtain ⟨a, b, e⟩ := parent_station hi hc ne
    exact ⟨_, a, b, by omega⟩
  · intro c d e hc hd he cd ce l1 l2
    rw [lower_parent hi hc hd cd l1, lower_parent hi hc he ce l2]
  · intro c d hc hd cd
    have key : ∀ {c d}, Station A i c → Step c d → d = parent i c → height i c ≠ height i d := by
      intro c d hc cd e
      by_cases r : c = root i
      · rw [r, parent_root, ← r] at e; exact absurd e.symm cd.ne
      · have := (parent_station hi hc r).2.2
        rw [← e] at this; omega
    rcases parent_only hi hc hd cd with e | e
    · exact key hc cd e
    · exact (key hd cd.symm e).symm

end

section
variable {n : Nat} {A : Fin n → Fin n → Prop} {p q r s : Bar → Nat}

/-! ### Corridors -/

/-- The only pose of the corridor of the arc `(i, j)`: both rulers at a k and the latch in the
    middle. -/
def gate (i j : Nat) : Bar → Nat := pose (3 * i + 1) (4 * j + 2) 1

theorem gate_legal {i j z : Nat} (hi : i < n) (hj : j < n) (hz : z ≤ 2) (f : Fits A i j) :
    (rails n A).Legal (pose (3 * i + 1) (4 * j + 2) z) := by
  rw [legal_iff]
  have e1 : (3 * i + 1) / 3 = i := by omega
  have e2 : (4 * j + 2) / 4 = j := by omega
  refine ⟨⟨?_, ?_, hz⟩, Or.inr (Or.inr ⟨?_, ?_, ?_⟩), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [pose, e1, e2] <;> first | exact f | omega

/-- With the latch in the middle the legal poses are the pairs of marks k that fit. -/
theorem middle_legal (h : (rails n A).Legal p) (z : p .latch = 1) :
    p = gate (p .u / 3) (p .v / 4) ∧ p .u / 3 < n ∧ p .v / 4 < n ∧
      Fits A (p .u / 3) (p .v / 4) := by
  obtain ⟨⟨a, b, -⟩, c, d, e⟩ := legal_iff.mp h
  have d := d.2 z
  have e := e.1 z
  refine ⟨pose_ext ?_ ?_ z, by omega, by omega, ?_⟩
  · simp only [gate, pose]; omega
  · simp only [gate, pose]; omega
  · rcases c with c | c | c
    · omega
    · omega
    · exact c.2.2

/-- The puzzle with one move for each arc. -/
def arcs (A : Fin n → Fin n → Prop) : Graph :=
  ⟨Fin n, { e : Fin n × Fin n // A e.1 e.2 }, fun e => e.val.1, fun e => e.val.2⟩

theorem same_station {i j : Nat} (h : Station A i p) (k : Station A j q) (s : Step p q) :
    i = j := by
  obtain ⟨h, a⟩ := h
  obtain ⟨k, b⟩ := k
  obtain ⟨-, -, c, d⟩ := legal_iff.mp h
  obtain ⟨-, -, e, f⟩ := legal_iff.mp k
  unfold Hold at c e
  unfold Lift at d f
  unfold At at a b
  rcases step_iff.mp s with s | s | s <;>
    rcases a with a | a | a <;> rcases b with b | b | b <;> omega

/-- A move between a station and a corridor turns the latch. -/
theorem gate_door {i : Nat} {v w : Fin n} (a : v ≠ w) (f : A v w) (h : Station A i p)
    (s : Step p (gate v w)) :
    (i = v ∧ p = pose (3 * v + 1) (4 * w + 2) 0) ∨ (i = w ∧ p = pose (3 * v + 1) (4 * w + 2) 2) := by
  have l : (rails n A).Legal (gate v w) :=
    gate_legal v.isLt w.isLt (by decide) (Or.inr ⟨v, w, rfl, rfl, f⟩)
  obtain ⟨e1, e2⟩ := middle_alone l h.1 s.symm rfl
  have a : v.val ≠ w.val := fun e => a (Fin.ext e)
  have e1 : p .u = 3 * v + 1 := e1
  have e2 : p .v = 4 * w + 2 := e2
  have e3 : p .latch = 0 ∨ p .latch = 1 ∨ p .latch = 2 := by
    have := (legal_iff.mp h.1).1.2.2; omega
  have k := h.2
  unfold At at k
  rcases e3 with e3 | e3 | e3
  · exact Or.inl ⟨by omega, pose_ext e1 e2 e3⟩
  · omega
  · exact Or.inr ⟨by omega, pose_ext e1 e2 e3⟩

theorem single_tree {X : Type} {adj : X → X → Prop} (irr : ∀ x, ¬ adj x x) (c : X) :
    Tree adj (fun x => x = c) where
  some := ⟨c, rfl⟩
  joined := by rintro _ _ rfl rfl; exact .here rfl
  bridge := by rintro _ _ rfl rfl h; exact absurd h (irr _)

def cells (A : Fin n → Fin n → Prop) : Place (arcs A) → (Bar → Nat) → Prop
  | .station (v : Fin n) => Station A v.val
  | .corridor (e : { e : Fin n × Fin n // A e.1 e.2 }) => fun p => p = gate e.val.1 e.val.2

theorem not_at_gate {i : Nat} {v w : Fin n} (a : v ≠ w) : ¬ At i (gate v w) := by
  have a : v.val ≠ w.val := fun e => a (Fin.ext e)
  unfold At gate pose
  simp only
  omega

theorem gate_inj {v w v' w' : Fin n} (h : gate v w = gate v' w') : v = v' ∧ w = w' := by
  have a := congrFun h .u
  have b := congrFun h .v
  simp only [gate, pose] at a b
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem cover (pos : 0 < n) (h : (rails n A).Legal p) :
    (∃ v : Fin n, Station A v p) ∨ ∃ v w : Fin n, A v w ∧ p = gate v w := by
  obtain ⟨⟨a, b, c⟩, -⟩ := legal_iff.mp h
  have e3 : p .latch = 0 ∨ p .latch = 1 ∨ p .latch = 2 := by omega
  rcases e3 with z | z | z
  · exact Or.inl ⟨⟨p .u / 3, by omega⟩, h, Or.inl ⟨z, rfl⟩⟩
  · obtain ⟨e, l1, -, f | ⟨v, w, e1, e2, f⟩⟩ := middle_legal h z
    · exact Or.inl ⟨⟨p .u / 3, l1⟩, h, Or.inr (Or.inl ⟨z, rfl, f.symm⟩)⟩
    · exact Or.inr ⟨v, w, f, by rw [e1, e2]; exact e⟩
  · exact Or.inl ⟨⟨p .v / 4, by omega⟩, h, Or.inr (Or.inr ⟨z, rfl⟩)⟩

theorem at_one {i j : Nat} (h : At i p) (k : At j p) : i = j := by
  unfold At at h k; omega

/-- **The machine reads as the puzzle** with one move for each arc. -/
def reading (pos : 0 < n) (irr : ∀ v, ¬ A v v) : Reading Step (rails n A).Legal (arcs A) where
  cells := cells A
  inner := fun (e : { e : Fin n × Fin n // A e.1 e.2 }) _ => gate e.val.1 e.val.2
  outer := fun (e : { e : Fin n × Fin n // A e.1 e.2 }) b =>
    pose (3 * e.val.1 + 1) (4 * e.val.2 + 2) (if b then 2 else 0)
  legal := by
    intro q c h
    cases q with
    | station v => exact h.1
    | corridor e =>
      have h : c = gate e.val.1 e.val.2 := h
      rw [h]
      exact gate_legal e.val.1.isLt e.val.2.isLt (by decide) (Or.inr ⟨_, _, rfl, rfl, e.property⟩)
  cover := by
    intro c h
    rcases cover pos h with ⟨v, k⟩ | ⟨v, w, a, k⟩
    · exact ⟨.station v, k⟩
    · exact ⟨.corridor ⟨(v, w), a⟩, k⟩
  apart := by
    have ne : ∀ e : { e : Fin n × Fin n // A e.1 e.2 }, e.val.1 ≠ e.val.2 :=
      fun e h => irr _ (h ▸ e.property)
    intro q r c h k
    cases q with
    | station v =>
      cases r with
      | station w => exact congrArg Place.station (Fin.ext (at_one h.2 k.2))
      | corridor e => exact absurd ((show c = gate _ _ from k) ▸ h.2) (not_at_gate (ne e))
    | corridor e =>
      cases r with
      | station w => exact absurd ((show c = gate _ _ from h) ▸ k.2) (not_at_gate (ne e))
      | corridor f =>
        obtain ⟨a, b⟩ := gate_inj ((show c = gate _ _ from h).symm.trans k)
        exact congrArg Place.corridor (Subtype.ext (Prod.ext a b))
  inner_mem := fun _ _ => rfl
  outer_mem := by
    intro (e : { e : Fin n × Fin n // A e.1 e.2 }) b
    have l : ∀ z, z ≤ 2 → (rails n A).Legal (pose (3 * e.val.1 + 1) (4 * e.val.2 + 2) z) :=
      fun z h => gate_legal e.val.1.isLt e.val.2.isLt h (Or.inr ⟨_, _, rfl, rfl, e.property⟩)
    cases b
    · exact ⟨l 0 (by decide), Or.inl ⟨rfl, by simp only [pose, Graph.tip, arcs]; omega⟩⟩
    · exact ⟨l 2 (by decide), Or.inr (Or.inr ⟨rfl, by simp only [pose, Graph.tip, arcs]; omega⟩)⟩
  mouth := by
    intro e b
    cases b
    · exact step_latch (Or.inr rfl)
    · exact step_latch (Or.inl rfl)
  sound := by
    have ne : ∀ e : { e : Fin n × Fin n // A e.1 e.2 }, e.val.1 ≠ e.val.2 :=
      fun e h => irr _ (h ▸ e.property)
    intro q r c d h k s
    cases q with
    | station v =>
      cases r with
      | station w => exact Or.inl (congrArg Place.station (Fin.ext (same_station h k s)))
      | corridor e =>
        have k : d = gate e.val.1 e.val.2 := k
        subst k
        rcases gate_door (ne e) e.property h s with ⟨-, a⟩ | ⟨-, a⟩
        · exact Or.inr (Or.inr ⟨e, false, a, rfl⟩)
        · exact Or.inr (Or.inr ⟨e, true, a, rfl⟩)
    | corridor e =>
      have h : c = gate e.val.1 e.val.2 := h
      subst h
      cases r with
      | station w =>
        rcases gate_door (ne e) e.property k s.symm with ⟨-, a⟩ | ⟨-, a⟩
        · exact Or.inr (Or.inl ⟨e, false, rfl, a⟩)
        · exact Or.inr (Or.inl ⟨e, true, rfl, a⟩)
      | corridor f =>
        have k : d = gate f.val.1 f.val.2 := k
        subst k
        have s := step_iff.mp s
        simp only [gate, pose] at s
        omega
  ends := by
    intro e h
    exact absurd (show (2 : Nat) = 0 from congrFun h.2 .latch) (by decide)

/-- Every station is a tree, every corridor is one pose, and there is no legal square. -/
theorem reading_sharp (pos : 0 < n) (irr : ∀ v, ¬ A v v) :
    (reading (A := A) pos irr).Sharp := by
  refine ⟨?_, fun hc hd he hf a b c d => rails_onRails.flat hc hd he hf a b c d⟩
  intro q
  cases q with
  | station v => exact station_tree v.isLt
  | corridor e => exact single_tree (fun _ h => h.ne rfl) _

/-! ### The states that a play visits -/

/-- The state with the given number, if there is one. -/
def town (n k : Nat) : Option (Fin n) := if h : k < n then some ⟨k, h⟩ else none

/-- What a pose shows. Low: the state of `u`. High: the state of `v`. In the middle: the state of
    both if they agree. In a corridor it shows nothing. -/
def shows (n : Nat) (p : Bar → Nat) : Option (Fin n) :=
  if p .latch = 0 then town n (p .u / 3)
  else if p .latch = 2 then town n (p .v / 4)
  else if p .u / 3 = p .v / 4 then town n (p .u / 3) else none

/-- The states that a list of poses enters one after the other, when the player starts in `s`.
    Poses that show nothing and poses of the present state do not count. -/
def route {n : Nat} : Fin n → List (Bar → Nat) → List (Fin n)
  | _, [] => []
  | s, p :: α => match shows n p with
    | none => route s α
    | some t => if t = s then route s α else t :: route t α

theorem town_some {n k : Nat} {v : Fin n} (h : v.val = k) : town n k = some v := by
  subst h; unfold town; rw [dif_pos v.isLt]

theorem shows_at {v : Fin n} (h : At v p) : shows n p = some v := by
  unfold shows
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩
  · rw [if_pos a]; exact town_some b.symm
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact town_some b.symm
  · rw [if_neg (by omega), if_pos a]; exact town_some b.symm

theorem shows_gate {v w : Fin n} (a : v ≠ w) : shows n (gate v w) = none := by
  have a : v.val ≠ w.val := fun e => a (Fin.ext e)
  unfold shows gate pose
  simp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by omega)]

/-- The legal poses that show `v` are the station of `v`. -/
theorem shows_iff (pos : 0 < n) (irr : ∀ v, ¬ A v v) {v : Fin n} (h : (rails n A).Legal p) :
    shows n p = some v ↔ Station A v p := by
  constructor
  · intro k
    rcases cover pos h with ⟨w, l⟩ | ⟨w, w', a, rfl⟩
    · rw [shows_at l.2] at k
      injection k with k
      exact k ▸ l
    · rw [shows_gate (fun e => irr _ (e ▸ a))] at k
      exact absurd k (by simp)
  · exact fun k => shows_at k.2

end

/-- A walk in a simple puzzle: the list holds the states after the first one. -/
inductive Walk {V : Type} (G : V → V → Prop) : V → List V → V → Prop
  | stop (v) : Walk G v [] v
  | move {u v w l} : G u v → Walk G v l w → Walk G u (v :: l) w

section
variable {n : Nat} {A : Fin n → Fin n → Prop} {p q : Bar → Nat}

/-- There is a move between the two states. -/
def Joined (A : Fin n → Fin n → Prop) (v w : Fin n) : Prop := A v w ∨ A w v

/-- In the station of `s` or in a corridor at `s`. -/
def Around (A : Fin n → Fin n → Prop) (s : Fin n) (p : Bar → Nat) : Prop :=
  Station A s p ∨ ∃ v w : Fin n, A v w ∧ (s = v ∨ s = w) ∧ p = gate v w

theorem around_step (pos : 0 < n) (irr : ∀ v, ¬ A v v) {s : Fin n} (h : Around A s p)
    (k : (rails n A).Legal q) (a : Step p q) :
    (shows n q = none ∧ Around A s q) ∨
      ∃ t, shows n q = some t ∧ Station A t q ∧ (t = s ∨ Joined A s t) := by
  have ne : ∀ {v w}, A v w → v ≠ w := fun h e => irr _ (e ▸ h)
  rcases cover pos k with ⟨t, l⟩ | ⟨v, w, f, rfl⟩
  · refine Or.inr ⟨t, shows_at l.2, l, ?_⟩
    rcases h with h | ⟨v, w, f, e, rfl⟩
    · exact Or.inl (Fin.ext (same_station l h a.symm))
    · rcases gate_door (ne f) f l a.symm with ⟨b, -⟩ | ⟨b, -⟩ <;> have b := Fin.ext b <;>
        subst b <;> rcases e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr f)
      · exact Or.inr (Or.inl f)
      · exact Or.inl rfl
  · refine Or.inl ⟨shows_gate (ne f), Or.inr ⟨v, w, f, ?_, rfl⟩⟩
    rcases h with h | ⟨v', w', -, -, rfl⟩
    · rcases gate_door (ne f) f h a with ⟨b, -⟩ | ⟨b, -⟩
      · exact Or.inl (Fin.ext b)
      · exact Or.inr (Fin.ext b)
    · have s := step_iff.mp a
      simp only [gate, pose] at s
      omega

theorem play_walk (pos : 0 < n) (irr : ∀ v, ¬ A v v) {α} (h : Play Step (rails n A).Legal p α q) :
    ∀ {s t : Fin n}, Around A s p → Station A t q → Walk (Joined A) s (route s α) t := by
  induction h with
  | stop _ =>
    intro s t a b
    have : s = t := by
      rcases a with a | ⟨v, w, f, -, rfl⟩
      · exact Fin.ext (at_one a.2 b.2)
      · exact absurd b.2 (not_at_gate fun e => irr _ (e ▸ f))
    subst this
    exact .stop s
  | move _ a k ih =>
    intro s t h b
    unfold route
    rcases around_step pos irr h k.first a with ⟨e, l⟩ | ⟨u, e, l, j⟩
    · rw [e]; exact ih l b
    · rw [e]
      show Walk _ s (if u = s then _ else _) t
      split
      · rename_i e; subst e; exact ih (Or.inl l) b
      · rename_i ne
        exact .move (j.resolve_left ne) (ih (Or.inl l) b)

/-- A play inside one station enters no state. -/
theorem route_inside {s : Fin n} {α} (h : Play Step (Station A s) p α q) (β) :
    route s (α ++ β) = route s β := by
  induction h with
  | stop _ => rfl
  | move _ _ k ih =>
    rw [List.cons_append, route, shows_at k.first.2]
    show (if s = s then _ else _) = _
    rw [if_pos rfl, ih]

theorem inside_legal {s : Nat} {α} (h : Play Step (Station A s) p α q) :
    Play Step (rails n A).Legal p α q :=
  h.mono (fun _ h => h.1) fun _ _ _ _ a => a

/-- The passage of a corridor in both directions. -/
theorem passage (irr : ∀ v, ¬ A v v) {s t : Fin n} (j : Joined A s t) :
    ∃ a b c, Station A s a ∧ (rails n A).Legal b ∧ shows n b = none ∧ Station A t c ∧
      Step a b ∧ Step b c := by
  have key : ∀ {v w : Fin n}, A v w → ∃ a b c, Station A v a ∧ (rails n A).Legal b ∧
      shows n b = none ∧ Station A w c ∧ Step a b ∧ Step b c := by
    intro v w f
    have l : ∀ z, z ≤ 2 → (rails n A).Legal (pose (3 * v + 1) (4 * w + 2) z) :=
      fun z h => gate_legal v.isLt w.isLt h (Or.inr ⟨_, _, rfl, rfl, f⟩)
    exact ⟨_, gate v w, _, ⟨l 0 (by decide), Or.inl ⟨rfl, by simp only [pose]; omega⟩⟩,
      l 1 (by decide), shows_gate (fun e => irr _ (e ▸ f)),
      ⟨l 2 (by decide), Or.inr (Or.inr ⟨rfl, by simp only [pose]; omega⟩)⟩,
      step_latch (Or.inl rfl), step_latch (Or.inl rfl)⟩
  rcases j with f | f
  · exact key f
  · obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := key f
    exact ⟨c, b, a, h4, h2, h3, h1, h6.symm, h5.symm⟩

theorem walk_play (irr : ∀ v, ¬ A v v) {s t : Fin n} {l} (h : Walk (Joined A) s l t) :
    ∀ {p q}, Station A s p → Station A t q →
      ∃ α, Play Step (rails n A).Legal p α q ∧ route s α = l := by
  induction h with
  | stop v =>
    intro p q hp hq
    obtain ⟨α, k⟩ := (station_tree v.isLt).joined hp hq
    refine ⟨α, inside_legal k, ?_⟩
    have := route_inside k []
    rwa [List.append_nil] at this
  | @move u v w l j _ ih =>
    intro p q hp hq
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := passage irr j
    obtain ⟨α, k⟩ := (station_tree u.isLt).joined hp h1
    obtain ⟨β, m, e⟩ := ih h4 hq
    refine ⟨α ++ b :: c :: β, (inside_legal k).append (.move h1.1 h5 (.move h2 h6 m)), ?_⟩
    have ne : v ≠ u := by
      rintro rfl; exact j.elim (irr _) (irr _)
    rw [route_inside k, route, h3]
    show route u (c :: β) = _
    rw [route, shows_at h4.2]
    show (if v = u then _ else _) = _
    rw [if_neg ne, e]

/-- **Exact play.** Between two poses of the stations `s` and `t` a play can enter exactly the
    states of a list in this order if and only if the list is a walk of the puzzle. -/
theorem exact_play (pos : 0 < n) (irr : ∀ v, ¬ A v v) {s t : Fin n} (hp : Station A s p)
    (hq : Station A t q) (l : List (Fin n)) :
    (∃ α, Play Step (rails n A).Legal p α q ∧ route s α = l) ↔ Walk (Joined A) s l t :=
  ⟨fun ⟨_, h, e⟩ => e ▸ play_walk pos irr h (Or.inl hp) hq, fun h => walk_play irr h hp hq⟩

end

section
variable {n : Nat} {G : Fin n → Fin n → Prop} {p q : Bar → Nat}

/-! ## Every simple graph -/

/-- One arc for each move of a simple graph: from the smaller state to the larger one. -/
def oneWay (G : Fin n → Fin n → Prop) (v w : Fin n) : Prop := v < w ∧ G v w

/-- The machine of a simple graph. -/
def machine (n : Nat) (G : Fin n → Fin n → Prop) : Machine Bar := rails n (oneWay G)

theorem oneWay_irr (v : Fin n) : ¬ oneWay G v v := fun h => Nat.lt_irrefl _ h.1

theorem joined_oneWay (sym : ∀ v w, G v w → G w v) (irr : ∀ v, ¬ G v v) :
    Joined (oneWay G) = G := by
  funext v w
  refine propext ⟨fun h => h.elim (·.2) fun h => sym _ _ h.2, fun h => ?_⟩
  rcases Nat.lt_trichotomy v.val w.val with l | l | l
  · exact Or.inl ⟨l, h⟩
  · exact absurd h (Fin.ext l ▸ irr v)
  · exact Or.inr ⟨l, sym _ _ h⟩

/-- The legal poses that show the state `v`. -/
def StationOf (G : Fin n → Fin n → Prop) (v : Fin n) (p : Bar → Nat) : Prop :=
  (machine n G).Legal p ∧ shows n p = some v

/-- The legal poses between `v` and `w`: the latch is in the middle, one ruler is at a place of
    `v` and the other at a place of `w`. -/
def CorridorOf (G : Fin n → Fin n → Prop) (v w : Fin n) (p : Bar → Nat) : Prop :=
  (machine n G).Legal p ∧ p .latch = 1 ∧
    ((p .u / 3 = v ∧ p .v / 4 = w) ∨ (p .u / 3 = w ∧ p .v / 4 = v))

theorem stationOf_iff (pos : 0 < n) {v : Fin n} : StationOf G v p ↔ Station (oneWay G) v p :=
  ⟨fun h => (shows_iff pos oneWay_irr h.1).mp h.2, fun h => ⟨h.1, shows_at h.2⟩⟩

theorem corridorOf_iff {v w : Fin n} (ne : v ≠ w) : CorridorOf G v w p ↔
    (oneWay G v w ∧ p = gate v w) ∨ (oneWay G w v ∧ p = gate w v) := by
  have ne' : v.val ≠ w.val := fun h => ne (Fin.ext h)
  constructor
  · rintro ⟨l, z, k⟩
    obtain ⟨e, -, -, f | ⟨a, b, e1, e2, f⟩⟩ := middle_legal l z
    · omega
    · rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · have := Fin.ext (e1.trans k1); have := Fin.ext (e2.trans k2); subst a; subst b
        exact Or.inl ⟨f, by rw [← k1, ← k2]; exact e⟩
      · have := Fin.ext (e1.trans k1); have := Fin.ext (e2.trans k2); subst a; subst b
        exact Or.inr ⟨f, by rw [← k1, ← k2]; exact e⟩
  · have key : ∀ {a b : Fin n}, oneWay G a b → (machine n G).Legal (gate a b) ∧
        gate a b .latch = 1 ∧ gate a b .u / 3 = a ∧ gate a b .v / 4 = b := fun f =>
      ⟨gate_legal (Fin.isLt _) (Fin.isLt _) (by decide) (Or.inr ⟨_, _, rfl, rfl, f⟩), rfl,
        by simp only [gate, pose]; omega, by simp only [gate, pose]; omega⟩
    rintro (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · obtain ⟨a, b, c⟩ := key f; exact ⟨a, b, Or.inl c⟩
    · obtain ⟨a, b, c⟩ := key f; exact ⟨a, b, Or.inr c⟩

/-- The two neighbours of a corridor pose. -/
theorem gate_neighbours (pos : 0 < n) {v w : Fin n} (f : oneWay G v w) :
    ∃ a b, StationOf G v a ∧ StationOf G w b ∧
      ∀ d, (machine n G).Legal d ∧ Step (gate v w) d ↔ d = a ∨ d = b := by
  have l : ∀ z, z ≤ 2 → (machine n G).Legal (pose (3 * v + 1) (4 * w + 2) z) :=
    fun z h => gate_legal v.isLt w.isLt h (Or.inr ⟨_, _, rfl, rfl, f⟩)
  refine ⟨pose (3 * v + 1) (4 * w + 2) 0, pose (3 * v + 1) (4 * w + 2) 2,
    (stationOf_iff pos).mpr ⟨l 0 (by decide), Or.inl ⟨rfl, by simp only [pose]; omega⟩⟩,
    (stationOf_iff pos).mpr ⟨l 2 (by decide), Or.inr (Or.inr ⟨rfl, by simp only [pose]; omega⟩)⟩,
    fun d => ⟨fun ⟨h, s⟩ => ?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := middle_alone (l 1 (by decide)) h s rfl
    have a := step_iff.mp s
    simp only [gate, pose] at a e1 e2
    rcases (by omega : d .latch = 0 ∨ d .latch = 2) with z | z
    · exact Or.inl (pose_ext e1 e2 z)
    · exact Or.inr (pose_ext e1 e2 z)
  · rintro (rfl | rfl)
    · exact ⟨l 0 (by decide), step_latch (Or.inr rfl)⟩
    · exact ⟨l 2 (by decide), step_latch (Or.inl rfl)⟩

/-- **Only one contact table depends on the graph**: the one between the two rulers. -/
theorem one_table (G H : Fin n → Fin n → Prop) :
    (machine n G).top = (machine n H).top ∧
    ∀ i j, i = .latch ∨ j = .latch → (machine n G).ok i j = (machine n H).ok i j := by
  refine ⟨rfl, fun i j h => ?_⟩
  rcases h with rfl | rfl
  · cases j <;> rfl
  · cases i <;> rfl

/-- **Three bars on rails are every simple graph.** Let `G` be a graph without loops on the states
    `0, ..., n-1`.
    1. The rulers have `3n-1` and `4n-1` places and the latch has three.
    2. No two moves can be exchanged.
    3. The poses that show a state form a tree.
    4. Two different states have a corridor exactly if `G` joins them. It is a single pose, and the
       moves from it lead to one pose of each of the two stations and nowhere else.
    5. Every legal pose shows one state or lies in the corridor of one pair.
    6. A play between two chosen poses can enter exactly the states of a list, in this order, if
       and only if the list is a walk in `G`. -/
theorem rails_board (n : Nat) (pos : 0 < n) (G : Fin n → Fin n → Prop)
    (sym : ∀ v w, G v w → G w v) (irr : ∀ v, ¬ G v v) :
    ((machine n G).top .u + 1 = 3 * n - 1 ∧ (machine n G).top .v + 1 = 4 * n - 1 ∧
      (machine n G).top .latch + 1 = 3) ∧
    OnRails (machine n G) ∧
    (∀ v, Tree Step (StationOf G v)) ∧
    (∀ v w, v ≠ w → ((∃ c, CorridorOf G v w c) ↔ G v w) ∧
      ∀ c, CorridorOf G v w c → (∀ d, CorridorOf G v w d ↔ d = c) ∧
        ∃ a b, StationOf G v a ∧ StationOf G w b ∧
          ∀ d, (machine n G).Legal d ∧ Step c d ↔ d = a ∨ d = b) ∧
    (∀ p, (machine n G).Legal p →
      (∃ v, StationOf G v p ∧ (∀ w, StationOf G w p → w = v) ∧
        ∀ w w', w ≠ w' → ¬ CorridorOf G w w' p) ∨
      (∃ v w, v < w ∧ CorridorOf G v w p ∧ (∀ x, ¬ StationOf G x p) ∧
        ∀ v' w', v' < w' → CorridorOf G v' w' p → v' = v ∧ w' = w)) ∧
    (∀ s t p q, StationOf G s p → StationOf G t q → ∀ l,
      (∃ α, Play Step (machine n G).Legal p α q ∧ route s α = l) ↔ Walk G s l t) := by
  have gates : ∀ {v w p}, v ≠ w → CorridorOf G v w p → ∃ a b, oneWay G a b ∧ p = gate a b ∧
      ((a = v ∧ b = w) ∨ (a = w ∧ b = v)) := by
    intro v w p ne h
    rcases (corridorOf_iff ne).mp h with ⟨f, e⟩ | ⟨f, e⟩
    · exact ⟨_, _, f, e, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, f, e, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨⟨?_, ?_, rfl⟩, rails_onRails, ?_, ?_, ?_, ?_⟩
  · show 3 * n - 2 + 1 = _; omega
  · show 4 * n - 2 + 1 = _; omega
  · intro v
    exact (station_tree v.isLt).congr (fun _ => (stationOf_iff pos).symm) fun _ _ _ _ => Iff.rfl
  · intro v w ne
    refine ⟨⟨?_, fun h => ?_⟩, ?_⟩
    · rintro ⟨c, h⟩
      rcases (corridorOf_iff ne).mp h with ⟨f, -⟩ | ⟨f, -⟩
      · exact f.2
      · exact sym _ _ f.2
    · rw [← joined_oneWay sym irr] at h
      rcases h with f | f
      · exact ⟨_, (corridorOf_iff ne).mpr (Or.inl ⟨f, rfl⟩)⟩
      · exact ⟨_, (corridorOf_iff ne).mpr (Or.inr ⟨f, rfl⟩)⟩
    · intro c h
      have no : oneWay G v w → ¬ oneWay G w v := fun a b => Nat.lt_asymm a.1 b.1
      rcases (corridorOf_iff ne).mp h with ⟨f, rfl⟩ | ⟨f, rfl⟩
      · refine ⟨fun d => ⟨fun k => ?_, fun e => e ▸ h⟩, gate_neighbours pos f⟩
        exact ((corridorOf_iff ne).mp k).elim (·.2) fun k => absurd k.1 (no f)
      · refine ⟨fun d => ⟨fun k => ?_, fun e => e ▸ h⟩, ?_⟩
        · exact ((corridorOf_iff ne).mp k).elim (fun k => absurd f (no k.1)) (·.2)
        · obtain ⟨a, b, h1, h2, h3⟩ := gate_neighbours pos f
          exact ⟨b, a, h2, h1, fun d => (h3 d).trans Or.comm⟩
  · intro p h
    rcases cover pos h with ⟨v, k⟩ | ⟨v, w, f, rfl⟩
    · refine Or.inl ⟨v, (stationOf_iff pos).mpr k,
        fun w l => Fin.ext (at_one ((stationOf_iff pos).mp l).2 k.2), fun w w' ne l => ?_⟩
      obtain ⟨a, b, f, rfl, -⟩ := gates ne l
      exact not_at_gate (fun e => oneWay_irr _ (e ▸ f)) k.2
    · have ne : v ≠ w := fun e => oneWay_irr _ (e ▸ f)
      refine Or.inr ⟨v, w, f.1, (corridorOf_iff ne).mpr (Or.inl ⟨f, rfl⟩),
        fun x l => not_at_gate ne ((stationOf_iff pos).mp l).2, fun v' w' lt l => ?_⟩
      obtain ⟨a, b, f', e, c⟩ := gates (fun e => absurd (e ▸ lt) (Nat.lt_irrefl _)) l
      obtain ⟨rfl, rfl⟩ := gate_inj e
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd lt (Nat.lt_asymm f.1)
  · intro s t p q hp hq l
    have := exact_play (A := oneWay G) pos oneWay_irr ((stationOf_iff pos).mp hp)
      ((stationOf_iff pos).mp hq) l
    rwa [joined_oneWay sym irr] at this

/-- Between any two poses of the stations `s` and `t` there is a play with exactly `k` crossings
    if and only if `G` has a walk of `k` moves from `s` to `t`. -/
theorem crossings (pos : 0 < n) (sym : ∀ v w, G v w → G w v) (irr : ∀ v, ¬ G v v) {s t : Fin n}
    (hp : StationOf G s p) (hq : StationOf G t q) (k : Nat) :
    (∃ α, Play Step (machine n G).Legal p α q ∧ (route s α).length = k) ↔
      ∃ l, Walk G s l t ∧ l.length = k := by
  have h := (rails_board n pos G sym irr).2.2.2.2.2 s t p q hp hq
  constructor
  · rintro ⟨α, a, b⟩; exact ⟨_, (h _).mp ⟨α, a, rfl⟩, b⟩
  · rintro ⟨l, a, b⟩
    obtain ⟨α, c, rfl⟩ := (h l).mpr a
    exact ⟨α, c, b⟩

end

/-! ## Counting with lists -/

section
variable {X Y : Type}
open Classical

/-- The product `1 * 2 * ... * n`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The sum of `w` over a list. -/
def total (w : X → Nat) : List X → Nat
  | [] => 0
  | x :: l => w x + total w l

theorem total_append (w : X → Nat) (l m : List X) : total w (l ++ m) = total w l + total w m := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    show w x + total w (l ++ m) = w x + total w l + total w m
    omega

theorem total_map (w : Y → Nat) (g : X → Y) (l : List X) :
    total w (l.map g) = total (fun x => w (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map, total, ih]

theorem total_mul (w : X → Nat) (c : Nat) (l : List X) :
    total (fun x => c * w x) l = c * total w l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih, Nat.mul_add]

theorem total_le (w : X → Nat) (c : Nat) (l : List X) (h : ∀ x ∈ l, w x ≤ c) :
    total w l ≤ l.length * c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := h x (List.mem_cons_self _ _)
    have b := ih fun y k => h y (List.mem_cons_of_mem _ k)
    simp only [total, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem total_split (w : X → Nat) (P : X → Prop) [DecidablePred P] (l : List X) :
    total w l = total w (l.filter fun x => decide (P x)) +
      total w (l.filter fun x => decide (¬ P x)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h)]
      simp only [total, ih]; omega
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h)]
      simp only [total, ih]; omega

theorem length_split (P : X → Prop) [DecidablePred P] (l : List X) :
    l.length = (l.filter fun x => decide (P x)).length +
      (l.filter fun x => decide (¬ P x)).length := by
  have h : ∀ l : List X, total (fun _ => 1) l = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [total, ih, List.length_cons]; omega
  rw [← h, ← h, ← h]
  exact total_split _ P l

theorem total_filter_filter (w : X → Nat) (P Q : X → Bool) (l : List X) :
    total w ((l.filter P).filter Q) ≤ total w (l.filter Q) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    by_cases p : P x
    · rw [List.filter_cons_of_pos p]
      by_cases q : Q x
      · rw [List.filter_cons_of_pos q, List.filter_cons_of_pos q]
        exact Nat.add_le_add_left ih _
      · rw [List.filter_cons_of_neg q, List.filter_cons_of_neg q]; exact ih
    · rw [List.filter_cons_of_neg p]
      by_cases q : Q x
      · rw [List.filter_cons_of_pos q]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · rw [List.filter_cons_of_neg q]; exact ih

/-- If a list falls into classes with names in `T` and no class weighs more than `W`, then the list
    weighs at most `|T| * W`. -/
theorem by_class (w : X → Nat) (code : X → Y) (W : Nat) :
    ∀ (T : List Y) (l : List X), (∀ x ∈ l, code x ∈ T) →
      (∀ c, total w (l.filter fun x => decide (code x = c)) ≤ W) → total w l ≤ T.length * W := by
  intro T
  induction T with
  | nil =>
    intro l h _
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l => exact absurd (h x (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | cons c T ih =>
    intro l h k
    have rest := ih (l.filter fun x => decide (¬ code x = c)) ?_ ?_
    · rw [total_split w (fun x => code x = c) l, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := k c
      omega
    · intro x hx
      obtain ⟨a, b⟩ := List.mem_filter.mp hx
      have b : ¬ code x = c := by simpa using b
      exact (List.mem_cons.mp (h x a)).resolve_left b
    · intro d
      refine Nat.le_trans ?_ (k d)
      exact total_filter_filter _ _ _ l

theorem mem_erase_ne {x y : X} {l : List X} (h : x ∈ l) (ne : x ≠ y) : x ∈ l.erase y :=
  (List.mem_erase_of_ne ne).mpr h

/-- An injection from a list without repetitions does not lead to a shorter list. -/
theorem inject (g : X → Y) : ∀ (l : List X) (m : List Y), l.Nodup → (∀ x ∈ l, g x ∈ m) →
    (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons x l ih =>
    intro m nd into inj
    obtain ⟨a, b⟩ := List.nodup_cons.mp nd
    have hx := into x (List.mem_cons_self _ _)
    have := ih (m.erase (g x)) b
      (fun y hy => mem_erase_ne (into y (List.mem_cons_of_mem _ hy)) fun e =>
        a (inj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) e ▸ hy))
      (fun y hy z hz => inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem nodup_map {g : X → Y} {l : List X} (h : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun k => ?_, ih b fun y hy z hz =>
      inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp k
    exact a (inj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) e ▸ hy)

theorem nodup_append {l m : List X} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ x ∈ l, x ∉ m) :
    (l ++ m).Nodup := by
  induction l with
  | nil => exact hm
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨fun k => ?_, ih b fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    exact (List.mem_append.mp k).elim a (h x (List.mem_cons_self _ _))

theorem nodup_bind {g : X → List Y} {l : List X} (h : l.Nodup) (each : ∀ x ∈ l, (g x).Nodup)
    (apart : ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ g x → z ∈ g y → x = y) : (l.bind g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp h
    rw [List.bind_cons]
    refine nodup_append (each x (List.mem_cons_self _ _)) (ih b
      (fun y hy => each y (List.mem_cons_of_mem _ hy)) fun y hy z hz =>
      apart y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)) fun z hz k => ?_
    obtain ⟨y, hy, hz'⟩ := List.mem_bind.mp k
    exact a (apart x (List.mem_cons_self _ _) y (List.mem_cons_of_mem _ hy) z hz hz' ▸ hy)

theorem length_bind (g : X → List Y) (c : Nat) (l : List X) (h : ∀ x ∈ l, (g x).length = c) :
    (l.bind g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.bind_cons, List.length_append, h x (List.mem_cons_self _ _),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

/-! ### Lists of bits -/

/-- All lists of `k` bits. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (cube k).map (true :: ·) ++ (cube k).map (false :: ·)

/-- The number of ones. -/
def ones : List Bool → Nat
  | [] => 0
  | true :: l => ones l + 1
  | false :: l => ones l

theorem cube_length (k : Nat) : (cube k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cube, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem mem_cube {k : Nat} : ∀ {b : List Bool}, b ∈ cube k ↔ b.length = k := by
  induction k with
  | zero => intro b; simp [cube, List.length_eq_zero]
  | succ k ih =>
    intro b
    simp only [cube, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨c, h, rfl⟩ | ⟨c, h, rfl⟩) <;> simp [ih.mp h]
    · intro h
      cases b with
      | nil => simp at h
      | cons x b =>
        have k := ih.mpr (Nat.succ.inj h)
        cases x
        · exact Or.inr ⟨b, k, rfl⟩
        · exact Or.inl ⟨b, k, rfl⟩

theorem cube_nodup (k : Nat) : (cube k).Nodup := by
  induction k with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil _, List.nodup_nil⟩
  | succ k ih =>
    refine nodup_append (nodup_map ih fun x _ y _ e => (List.cons.inj e).2)
      (nodup_map ih fun x _ y _ e => (List.cons.inj e).2) fun z h k => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, _, e⟩ := List.mem_map.mp k
    exact Bool.noConfusion (List.cons.inj e).1

theorem ones_le (b : List Bool) : ones b ≤ b.length := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons x b ih => cases x <;> simp only [ones, List.length_cons] <;> omega

/-- The weights `8 ^ (number of zeros)` of all lists of `k` bits add up to `9 ^ k`. -/
theorem cube_total (k : Nat) : total (fun b => 8 ^ (k - ones b)) (cube k) = 9 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have zero : ∀ l : List (List Bool), (∀ b ∈ l, b.length = k) →
        total (fun b => 8 ^ (k + 1 - ones (false :: b))) l =
          8 * total (fun b => 8 ^ (k - ones b)) l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b l ih =>
        intro h
        have e := ones_le b
        rw [h b (List.mem_cons_self _ _)] at e
        simp only [total, ih fun c hc => h c (List.mem_cons_of_mem _ hc), Nat.mul_add]
        rw [show k + 1 - ones (false :: b) = k - ones b + 1 by simp only [ones]; omega,
          Nat.pow_succ]
        omega
    have one : total (fun b => 8 ^ (k + 1 - ones (true :: b))) (cube k) =
        total (fun b => 8 ^ (k - ones b)) (cube k) := by
      congr 1; funext b
      rw [show k + 1 - ones (true :: b) = k - ones b by simp only [ones]; omega]
    rw [cube, total_append, total_map, total_map, one, zero _ fun b h => mem_cube.mp h, ih,
      Nat.pow_succ]
    omega

/-! ### Arrangements -/

/-- The lists of `k` different entries of `l`. -/
noncomputable def arrange : Nat → List X → List (List X)
  | 0, _ => [[]]
  | k + 1, l => l.bind fun x => (arrange k (l.erase x)).map (x :: ·)

theorem arrange_length : ∀ (k : Nat) (l : List X), l.length = k →
    (arrange k l).length = factorial k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro l h
    rw [arrange, length_bind _ (factorial k), h, factorial]
    intro x hx
    rw [List.length_map, ih]
    rw [List.length_erase_of_mem hx, h]; rfl

theorem mem_arrange : ∀ (k : Nat) (l m : List X), m.Nodup → m.length = k → (∀ x ∈ m, x ∈ l) →
    m ∈ arrange k l := by
  intro k
  induction k with
  | zero =>
    intro l m _ h _
    rw [List.length_eq_zero.mp h]; exact List.mem_cons_self _ _
  | succ k ih =>
    intro l m nd h sub
    cases m with
    | nil => simp at h
    | cons x m =>
      obtain ⟨a, b⟩ := List.nodup_cons.mp nd
      rw [arrange]
      refine List.mem_bind.mpr ⟨x, sub x (List.mem_cons_self _ _), List.mem_map.mpr ⟨m, ?_, rfl⟩⟩
      exact ih _ m b (Nat.succ.inj h) fun y hy =>
        mem_erase_ne (sub y (List.mem_cons_of_mem _ hy)) fun e => a (e ▸ hy)

/-- The numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_length (n : Nat) : (fins n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fins, List.length_cons, List.length_map, ih]

theorem mem_fins : ∀ {n : Nat} (i : Fin n), i ∈ fins n := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro ⟨i, h⟩
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ i =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, ih _, rfl⟩)

theorem fins_nodup (n : Nat) : (fins n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map ih fun x _ y _ e => Fin.succ_inj.mp e⟩
    obtain ⟨y, _, e⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero _ e

end

/-! ## Graphs that arise when edges are contracted -/

section
variable {X V : Type}
open Classical

/-- The pair is in the list, in one of the two orders. -/
def Near (E : List (X × X)) (a b : X) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

theorem Near.symm {E : List (X × X)} {a b : X} (h : Near E a b) : Near E b a := Or.symm h

/-- `b` is reached from `a` along edges whose ends have the same name. -/
inductive Tied (N : X → X → Prop) (f : X → V) : X → X → Prop
  | here (a) : Tied N f a a
  | step {a b c} : N a b → f a = f b → Tied N f b c → Tied N f a c

theorem Tied.trans {N : X → X → Prop} {f : X → V} {a b c : X} (h : Tied N f a b)
    (k : Tied N f b c) : Tied N f a c := by
  induction h with
  | here _ => exact k
  | step n e _ ih => exact .step n e (ih k)

theorem Tied.back {N : X → X → Prop} (sym : ∀ {a b}, N a b → N b a) {f : X → V} {a b : X}
    (h : Tied N f a b) : Tied N f b a := by
  induction h with
  | here _ => exact .here _
  | step n e _ ih => exact ih.trans (.step (sym n) e.symm (.here _))

theorem Tied.name {N : X → X → Prop} {f : X → V} {a b : X} (h : Tied N f a b) : f a = f b := by
  induction h with
  | here _ => rfl
  | step _ e _ ih => exact e.trans ih

theorem Tied.map {N N' : X → X → Prop} {f : X → V} (g : X → X)
    (one : ∀ {a b}, N a b → f a = f b → Tied N' f (g a) (g b)) {a b : X} (h : Tied N f a b) :
    Tied N' f (g a) (g b) := by
  induction h with
  | here _ => exact .here _
  | step n e _ ih => exact (one n e).trans ih

/-- The graph `G` arises from the points `P` and the edges `N`. Every point gets the name of a
    vertex of `G`. Points with one name hang together, an edge between different names is an edge of
    `G`, and every edge of `G` comes from one. -/
structure Arises (P : List X) (N : X → X → Prop) (G : V → V → Prop) (f : X → V) : Prop where
  ends : ∀ {a b}, N a b → a ∈ P
  sound : ∀ {a b}, N a b → f a ≠ f b → G (f a) (f b)
  full : ∀ {i j}, G i j → ∃ a b, N a b ∧ f a = i ∧ f b = j
  tied : ∀ {a b}, a ∈ P → b ∈ P → f a = f b → Tied N f a b

/-- A graph without loops in which every vertex has at least three neighbours. -/
structure Thick (G : V → V → Prop) : Prop where
  sym : ∀ {i j}, G i j → G j i
  irr : ∀ i, ¬ G i i
  three : ∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G i a ∧ G i b ∧ G i c

/-- A point with at most two neighbours is tied to one of them. -/
theorem Arises.tie {P : List X} {N : X → X → Prop} {G : V → V → Prop} {f : X → V}
    (h : Arises P N G f) (th : Thick G) {v : X} (hv : v ∈ P) (l : List X)
    (nb : ∀ b, N v b → b ∈ l) (short : l.length ≤ 2) : ∃ u, N v u ∧ u ≠ v ∧ f v = f u := by
  refine Classical.byContradiction fun no => ?_
  have alone : ∀ {a}, a ∈ P → f v = f a → a = v := by
    intro a ha e
    suffices ∀ {b a}, Tied N f b a → b = v → a = v from this (h.tied hv ha e) rfl
    intro b a t
    induction t with
    | here _ => exact id
    | step n e' _ ih =>
      rintro rfl
      refine ih (Classical.byContradiction fun ne => no ⟨_, n, ne, e'⟩)
  have near : ∀ {j}, G (f v) j → j ∈ l.map f := by
    intro j g
    obtain ⟨a, b, n, e1, e2⟩ := h.full g
    have := alone (h.ends n) e1.symm
    subst this
    exact e2 ▸ List.mem_map_of_mem f (nb _ n)
  obtain ⟨a, b, c, ab, ac, bc, ga, gb, gc⟩ := th.three (f v)
  have := inject id [a, b, c] (l.map f)
    (by simp [ab, ac, bc])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact near ga
      · exact near gb
      · exact near gc)
    (fun _ _ _ _ e => e)
  rw [List.length_map] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- Move the edges at `v` to a neighbour `u` with the same name and remove `v`. -/
theorem Arises.contract {P : List X} {N N' : X → X → Prop} {G : V → V → Prop} {f : X → V}
    (h : Arises P N G f) (th : Thick G) (nd : P.Nodup) {u v : X} (hu : u ∈ P) (ne : u ≠ v)
    (e : f v = f u) (sym : ∀ {a b}, N a b → N b a) (sym' : ∀ {a b}, N' a b → N' b a)
    (loop : ¬ N v v)
    (old : ∀ {a b}, N' a b → (N a b ∧ a ≠ v ∧ b ≠ v) ∨ (a = u ∧ N v b) ∨ (b = u ∧ N v a))
    (keep : ∀ {a b}, N a b → a ≠ v → b ≠ v → N' a b)
    (move : ∀ {b}, N v b → b = u ∨ N' u b) : Arises (P.erase v) N' G f := by
  have inP : ∀ {a}, a ∈ P.erase v ↔ a ≠ v ∧ a ∈ P := fun {a} => nd.mem_erase_iff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b n
    rcases old n with ⟨n, a', _⟩ | ⟨rfl, _⟩ | ⟨rfl, n⟩
    · exact inP.mpr ⟨a', h.ends n⟩
    · exact inP.mpr ⟨ne, hu⟩
    · exact inP.mpr ⟨fun e => loop (e ▸ n), h.ends (sym n)⟩
  · intro a b n d
    rcases old n with ⟨n, _, _⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩
    · exact h.sound n d
    · rw [← e] at d ⊢; exact h.sound n d
    · rw [← e] at d ⊢; exact h.sound (sym n) d
  · intro i j g
    obtain ⟨a, b, n, rfl, rfl⟩ := h.full g
    have d : f a ≠ f b := fun e => th.irr _ (e ▸ g)
    by_cases a' : a = v
    · subst a'
      rcases move n with rfl | n
      · exact absurd e d
      · exact ⟨u, b, n, e.symm, rfl⟩
    · by_cases b' : b = v
      · subst b'
        rcases move (sym n) with rfl | n
        · exact absurd e.symm d
        · exact ⟨a, u, sym' n, rfl, e.symm⟩
      · exact ⟨a, b, keep n a' b', rfl, rfl⟩
  · intro a b ha hb d
    obtain ⟨a', ha⟩ := inP.mp ha
    obtain ⟨b', hb⟩ := inP.mp hb
    have := Tied.map (N' := N') (fun x => if x = v then u else x) ?_ (h.tied ha hb d)
    · simpa only [if_neg a', if_neg b'] using this
    · intro x y n d
      show Tied N' f (if x = v then u else x) (if y = v then u else y)
      by_cases x' : x = v
      · subst x'
        have y' : y ≠ x := fun e => loop (e ▸ n)
        rw [if_pos rfl, if_neg y']
        rcases move n with rfl | n
        · exact .here _
        · exact .step n (e.symm.trans d) (.here _)
      · rw [if_neg x']
        by_cases y' : y = v
        · subst y'
          rw [if_pos rfl]
          rcases move (sym n) with rfl | n
          · exact .here _
          · exact .step (sym' n) (d.trans e) (.here _)
        · rw [if_neg y']
          exact .step (keep n x' y') d (.here _)

/-! ### Degrees -/

/-- What one edge adds to the neighbours of `v`. A loop counts twice. -/
noncomputable def part (v : X) (e : X × X) : List X :=
  (if e.1 = v then [e.2] else []) ++ (if e.2 = v then [e.1] else [])

noncomputable def nbrs (v : X) (E : List (X × X)) : List X := E.bind (part v)

/-- The edges that do not end at `v`. -/
noncomputable def away (v : X) (E : List (X × X)) : List (X × X) :=
  E.filter fun e => decide (e.1 ≠ v ∧ e.2 ≠ v)

theorem mem_part {v b : X} {e : X × X} : b ∈ part v e ↔ (v, b) = e ∨ (b, v) = e := by
  obtain ⟨x, y⟩ := e
  unfold part
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i k; exact Or.inl (Prod.ext k.symm (List.mem_singleton.mp h))
      · exact absurd h (List.not_mem_nil _)
    · split at h
      · rename_i k; exact Or.inr (Prod.ext (List.mem_singleton.mp h) k.symm)
      · exact absurd h (List.not_mem_nil _)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl (by rw [if_pos rfl]; exact List.mem_singleton.mpr rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr (by rw [if_pos rfl]; exact List.mem_singleton.mpr rfl)

theorem mem_nbrs {v b : X} {E : List (X × X)} : b ∈ nbrs v E ↔ Near E v b := by
  unfold nbrs Near
  rw [List.mem_bind]
  constructor
  · rintro ⟨e, h, k⟩
    rcases mem_part.mp k with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, mem_part.mpr (Or.inl rfl)⟩
    · exact ⟨_, h, mem_part.mpr (Or.inr rfl)⟩

theorem near_away {v a b : X} {E : List (X × X)} :
    Near (away v E) a b ↔ Near E a b ∧ a ≠ v ∧ b ≠ v := by
  unfold Near away
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h, a, b⟩ | ⟨h, a, b⟩)
    · exact ⟨Or.inl h, a, b⟩
    · exact ⟨Or.inr h, b, a⟩
  · rintro ⟨h | h, a, b⟩
    · exact Or.inl ⟨h, a, b⟩
    · exact Or.inr ⟨h, b, a⟩

theorem away_length {v : X} : ∀ {E : List (X × X)}, ¬ Near E v v →
    E.length = (away v E).length + (nbrs v E).length := by
  intro E
  induction E with
  | nil => intro _; rfl
  | cons e E ih =>
    intro h
    have ih := ih fun k => h (k.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    have no : ¬ (e.1 = v ∧ e.2 = v) := fun k => h (Or.inl (by
      have : (v, v) = e := Prod.ext k.1.symm k.2.symm
      rw [this]; exact List.mem_cons_self _ _))
    unfold nbrs at ih ⊢
    rw [List.bind_cons, List.length_append]
    unfold away at ih ⊢
    by_cases a : e.1 = v
    · have b : e.2 ≠ v := fun b => no ⟨a, b⟩
      rw [List.filter_cons_of_neg (by simp [a])]
      simp only [part, if_pos a, if_neg b, List.length_append, List.length_cons, List.length_nil]
      omega
    · by_cases b : e.2 = v
      · rw [List.filter_cons_of_neg (by simp [b])]
        simp only [part, if_neg a, if_pos b, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [List.filter_cons_of_pos (by simp [a, b])]
        simp only [part, if_neg a, if_neg b, List.length_append, List.length_cons, List.length_nil]
        omega

/-- A loop at `v` is worth two, so with another neighbour there are at least three entries. -/
theorem loop_long {v u : X} (ne : u ≠ v) : ∀ {E : List (X × X)}, Near E v v →
    2 ≤ (nbrs v E).length ∧ (Near E v u → 3 ≤ (nbrs v E).length) := by
  intro E
  induction E with
  | nil => intro h; exact absurd h (by simp [Near])
  | cons e E ih =>
    intro h
    have len : (nbrs v (e :: E)).length = (part v e).length + (nbrs v E).length := by
      unfold nbrs; rw [List.bind_cons, List.length_append]
    rw [len]
    by_cases l : e = (v, v)
    · have two : (part v e).length = 2 := by rw [l]; simp [part]
      refine ⟨by omega, fun k => ?_⟩
      have k : Near E v u := by
        rcases k with k | k <;> rcases List.mem_cons.mp k with k | k
        · rw [l] at k; exact absurd (Prod.ext_iff.mp k).2 ne
        · exact Or.inl k
        · rw [l] at k; exact absurd (Prod.ext_iff.mp k).1 ne
        · exact Or.inr k
      have := List.length_pos_of_mem (mem_nbrs.mpr k)
      omega
    · have h : Near E v v := by
        rcases h with h | h <;> exact Or.inl ((List.mem_cons.mp h).resolve_left (Ne.symm l))
      obtain ⟨a, b⟩ := ih h
      refine ⟨by omega, fun k => ?_⟩
      by_cases k' : Near E v u
      · have := b k'; omega
      · have : u ∈ part v e := by
          refine mem_part.mpr ?_
          rcases k with k | k <;> rcases List.mem_cons.mp k with k | k
          · exact Or.inl k
          · exact absurd (Or.inl k) k'
          · exact Or.inr k
          · exact absurd (Or.inr k) k'
        have := List.length_pos_of_mem this
        omega

theorem total_add (w z : X → Nat) (l : List X) :
    total (fun x => w x + z x) l = total w l + total z l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih]; omega

theorem total_indicator (x : X) (l : List X) (nd : l.Nodup) :
    total (fun v => if x = v then 1 else 0) l ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp nd
    by_cases e : x = y
    · subst e
      have : ∀ m : List X, x ∉ m → total (fun v => if x = v then 1 else 0) m = 0 := by
        intro m
        induction m with
        | nil => intro _; rfl
        | cons z m ih =>
          intro h
          have h1 : x ≠ z := fun e => h (e ▸ List.mem_cons_self _ _)
          have h2 := ih fun k => h (List.mem_cons_of_mem _ k)
          simp only [total, if_neg h1, h2]
      simp only [total, if_pos, this l a]; exact Nat.le_refl _
    · simp only [total, if_neg e]; have := ih b; omega

/-- All degrees together are at most twice the number of edges. -/
theorem handshake (P : List X) (nd : P.Nodup) (E : List (X × X)) :
    total (fun v => (nbrs v E).length) P ≤ 2 * E.length := by
  induction E with
  | nil =>
    have := total_le (fun v => (nbrs v ([] : List (X × X))).length) 0 P fun _ _ => Nat.le_refl _
    simpa using this
  | cons e E ih =>
    have len : (fun v => (nbrs v (e :: E)).length) =
        fun v => ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) + (nbrs v E).length := by
      funext v
      unfold nbrs
      rw [List.bind_cons, List.length_append, part, List.length_append]
      by_cases a : e.1 = v <;> by_cases b : e.2 = v <;> simp [a, b]
    rw [len, total_add, total_add, List.length_cons]
    have := total_indicator e.1 P nd
    have := total_indicator e.2 P nd
    omega

theorem total_ge (w : X → Nat) (c : Nat) (l : List X) (h : ∀ x ∈ l, c ≤ w x) :
    c * l.length ≤ total w l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := h x (List.mem_cons_self _ _)
    have b := ih fun y k => h y (List.mem_cons_of_mem _ k)
    simp only [total, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

/-- **Dead ends and chains do not matter.** All thick graphs that arise from a list of points and
    edges also arise from one reduced list in which every point has degree at least three. The
    difference between the numbers of edges and points stays the same. -/
theorem reduce : ∀ (k : Nat) (P : List X) (E : List (X × X)), P.length = k → P.Nodup →
    (∃ (G : V → V → Prop) (f : X → V), Thick G ∧ Arises P (Near E) G f) →
    ∃ (P' : List X) (E' : List (X × X)), E'.length + P.length = E.length + P'.length ∧
      3 * P'.length ≤ 2 * E'.length ∧
      ∀ G : V → V → Prop, Thick G → (∃ f : X → V, Arises P (Near E) G f) →
        ∃ f : X → V, Arises P' (Near E') G f := by
  intro k
  induction k with
  | zero =>
    intro P E h _ _
    have : P = [] := List.length_eq_zero.mp h
    subst this
    exact ⟨[], E, rfl, Nat.zero_le _, fun _ _ h => h⟩
  | succ k ih =>
    intro P E h nd some
    rcases Classical.em (∃ v ∈ P, (nbrs v E).length ≤ 2) with low | low
    case inr =>
      refine ⟨P, E, rfl, ?_, fun _ _ h => h⟩
      refine Nat.le_trans (total_ge (fun v => (nbrs v E).length) 3 P fun v hv => ?_)
        (handshake P nd E)
      exact Nat.lt_of_not_le fun l => low ⟨v, hv, l⟩
    obtain ⟨v, hv, short⟩ := low
    -- one reduced list for all graphs
    suffices ∃ E' : List (X × X), E'.length + 1 = E.length ∧
        ∀ G : V → V → Prop, Thick G → (∃ f : X → V, Arises P (Near E) G f) →
          ∃ f : X → V, Arises (P.erase v) (Near E') G f by
      obtain ⟨E', len, all⟩ := this
      have lp : (P.erase v).length = k := by rw [List.length_erase_of_mem hv, h]; rfl
      obtain ⟨G, f, th, a⟩ := some
      obtain ⟨f', a'⟩ := all G th ⟨f, a⟩
      obtain ⟨P'', E'', l1, l2, l3⟩ := ih (P.erase v) E' lp (nd.erase v) ⟨G, f', th, a'⟩
      exact ⟨P'', E'', by omega, l2, fun G th h => l3 G th (all G th h)⟩
    have tie : ∀ {G : V → V → Prop} {f : X → V}, Thick G → Arises P (Near E) G f →
        ∃ u, Near E v u ∧ u ≠ v ∧ f v = f u := fun th a =>
      a.tie th hv (nbrs v E) (fun b n => mem_nbrs.mpr n) short
    obtain ⟨G0, f0, th0, a0⟩ := some
    obtain ⟨u0, n0, ne0, -⟩ := tie th0 a0
    have loop : ¬ Near E v v := fun l => by have := (loop_long ne0 l).2 n0; omega
    have len := away_length loop
    have pos := List.length_pos_of_mem (mem_nbrs.mpr n0)
    match hl : nbrs v E, short, len, pos with
    | [], _, _, pos => exact absurd pos (Nat.lt_irrefl _)
    | [u], _, len, _ =>
      -- a dead end
      refine ⟨away v E, len.symm, fun G th ⟨f, a⟩ => ?_⟩
      have only : ∀ {b}, Near E v b → b = u := fun n => by
        have := mem_nbrs.mpr n; rw [hl] at this; exact List.mem_singleton.mp this
      obtain ⟨w, n, ne, e⟩ := tie th a
      have := only n
      subst this
      exact ⟨f, a.contract th nd (a.ends n.symm) ne e Near.symm Near.symm loop
        (fun n => Or.inl (near_away.mp n)) (fun n a b => near_away.mpr ⟨n, a, b⟩)
        (fun n => Or.inl (only n))⟩
    | [u, w], _, len, _ =>
      -- a point inside a chain
      have both : ∀ {b}, Near E v b ↔ b = u ∨ b = w := by
        intro b
        rw [← mem_nbrs, hl]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨(u, w) :: away v E, by simp only [List.length_cons, List.length_nil] at len ⊢; omega,
        fun G th ⟨f, a⟩ => ?_⟩
      obtain ⟨x, n, ne, e⟩ := tie th a
      have near : ∀ {a b}, Near ((u, w) :: away v E) a b ↔
          (Near E a b ∧ a ≠ v ∧ b ≠ v) ∨ (a = u ∧ b = w) ∨ (b = u ∧ a = w) := by
        intro a b
        rw [← near_away]
        unfold Near
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
      have nu : Near E v u := both.mpr (Or.inl rfl)
      have nw : Near E v w := both.mpr (Or.inr rfl)
      refine ⟨f, a.contract th nd (a.ends n.symm) ne e Near.symm Near.symm loop ?_
        (fun n a b => near.mpr (Or.inl ⟨n, a, b⟩)) ?_⟩
      · intro c d h
        rcases near.mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · rcases both.mp n with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, nw⟩)
          · exact Or.inr (Or.inr ⟨rfl, nu⟩)
        · rcases both.mp n with rfl | rfl
          · exact Or.inr (Or.inr ⟨rfl, nw⟩)
          · exact Or.inr (Or.inl ⟨rfl, nu⟩)
      · intro b h
        rcases both.mp n with rfl | rfl <;> rcases both.mp h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (near.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (near.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inl rfl
    | _ :: _ :: _ :: _, short, _, _ =>
      simp only [List.length_cons] at short; omega

end

/-! ## Few graphs arise from one list of edges -/

section
variable {X B : Type} {n : Nat}
open Classical

theorem total_one (l : List X) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih, List.length_cons]; omega

theorem map_eq {Y : Type} {g h : X → Y} : ∀ {l : List X}, l.map g = l.map h → ∀ x ∈ l, g x = h x := by
  intro l
  induction l with
  | nil => intro _ x hx; exact absurd hx (List.not_mem_nil _)
  | cons y l ih =>
    intro e x hx
    obtain ⟨a, b⟩ := List.cons.inj e
    rcases List.mem_cons.mp hx with rfl | hx
    · exact a
    · exact ih b x hx

theorem Arises.onto {P : List X} {N : X → X → Prop} {G : Fin n → Fin n → Prop} {f : X → Fin n}
    (h : Arises P N G f) (th : Thick G) (i : Fin n) : ∃ a ∈ P, f a = i := by
  obtain ⟨j, _, _, _, _, _, g, _, _⟩ := th.three i
  obtain ⟨a, b, n, e, _⟩ := h.full g
  exact ⟨a, h.ends n, e⟩

/-- Which edges join equal names decides which points have equal names. -/
theorem same_names {P : List X} {E : List (X × X)} {G : Fin n → Fin n → Prop}
    {f f' : X → Fin n} (h : Arises P (Near E) G f)
    (c : ∀ e ∈ E, f e.1 = f e.2 → f' e.1 = f' e.2) {a b : X} (ha : a ∈ P) (hb : b ∈ P)
    (e : f a = f b) : f' a = f' b := by
  have t := h.tied ha hb e
  clear e ha hb
  induction t with
  | here _ => rfl
  | step n d _ ih =>
    refine Eq.trans ?_ ih
    rcases n with n | n
    · exact c _ n d
    · exact (c _ n d.symm).symm

/-- **At most `n! * 2 ^ |E|` graphs.** -/
theorem few_graphs (P : List X) (E : List (X × X)) (G : B → Fin n → Fin n → Prop) (L : List B)
    (nd : L.Nodup) (inj : ∀ b ∈ L, ∀ c ∈ L, G b = G c → b = c) (th : ∀ b ∈ L, Thick (G b))
    (ar : ∀ b ∈ L, ∃ f : X → Fin n, Arises P (Near E) (G b) f) :
    L.length ≤ 2 ^ E.length * factorial n := by
  by_cases some : ∃ b0, b0 ∈ L
  case neg =>
    have : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun b h => some ⟨b, h⟩
    rw [this]; exact Nat.zero_le _
  obtain ⟨b0, h0⟩ := some
  obtain ⟨f0, -⟩ := ar b0 h0
  obtain ⟨F, hF⟩ : ∃ F : B → X → Fin n, ∀ b ∈ L, Arises P (Near E) (G b) (F b) := by
    refine ⟨fun b => if h : ∃ f : X → Fin n, Arises P (Near E) (G b) f then h.choose else f0,
      fun b hb => ?_⟩
    simp only
    rw [dif_pos (ar b hb)]
    exact (ar b hb).choose_spec
  clear f0 h0 b0
  rw [← cube_length, ← total_one L]
  refine by_class _ (fun b => E.map fun e => decide (F b e.1 = F b e.2)) _ _ _
    (fun b _ => mem_cube.mpr (List.length_map _ _)) fun c => ?_
  rw [total_one]
  -- one class
  suffices ∀ K : List B, K.Nodup →
      (∀ b ∈ K, b ∈ L ∧ (E.map fun e => decide (F b e.1 = F b e.2)) = c) →
      K.length ≤ factorial n from
    this _ (nd.sublist (List.filter_sublist _)) fun b h =>
      ⟨(List.mem_filter.mp h).1, @of_decide_eq_true _ (_) (List.mem_filter.mp h).2⟩
  intro K ndK hK
  by_cases some : ∃ b0, b0 ∈ K
  case neg =>
    have := List.eq_nil_iff_forall_not_mem.mpr fun b h => some ⟨b, h⟩
    rw [this]; exact Nat.zero_le _
  obtain ⟨b0, h0⟩ := some
  have mem : ∀ {b}, b ∈ K → b ∈ L ∧
        ∀ e ∈ E, (F b0 e.1 = F b0 e.2 ↔ F b e.1 = F b e.2) := fun {b} h =>
    ⟨(hK b h).1, fun e he => decide_eq_decide.mp
      (map_eq ((hK b0 h0).2.trans (hK b h).2.symm) e he)⟩
  have l0 := (mem h0).1
  obtain ⟨r, hr⟩ : ∃ r : Fin n → X, ∀ i, r i ∈ P ∧ F b0 (r i) = i := by
    have h := fun i => (hF b0 l0).onto (th b0 l0) i
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  -- the name in `b` is a function of the name in `b0`
  have name : ∀ {b}, b ∈ K → ∀ {a}, a ∈ P →
        F b a = F b (r (F b0 a)) := by
    intro b h a ha
    exact same_names (hF b0 l0) (fun e he => ((mem h).2 e he).mp) ha (hr _).1 (hr _).2.symm
  rw [← arrange_length n (fins n) (fins_length n)]
  refine inject (fun b => (fins n).map fun i => F b (r i)) _ _ ndK
    (fun b h => mem_arrange _ _ _ (nodup_map (fins_nodup n) fun i _ j _ e => ?_)
      (by rw [List.length_map, fins_length]) fun x _ => mem_fins x) fun b h b' h' e => ?_
  · have := same_names (hF b (mem h).1) (fun e he => ((mem h).2 e he).mpr) (hr i).1 (hr j).1 e
    rwa [(hr i).2, (hr j).2] at this
  · have e : ∀ i, F b (r i) = F b' (r i) := fun i => map_eq e i (mem_fins i)
    have key : ∀ {b b'}, b ∈ K → b' ∈ K → (∀ i, F b (r i) = F b' (r i)) →
        ∀ {x y}, G b x y → G b' x y := by
      intro b b' h h' e x y g
      have hb := hF b (mem h).1
      obtain ⟨p, q, near, rfl, rfl⟩ := hb.full g
      have hp := hb.ends near
      have hq := hb.ends near.symm
      have e1 : F b p = F b' p := by rw [name h hp, name h' hp, e]
      have e2 : F b q = F b' q := by rw [name h hq, name h' hq, e]
      rw [e1, e2]
      refine (hF b' (mem h').1).sound near fun k => ?_
      rw [← e1, ← e2] at k
      exact (th b (mem h).1).irr _ (k ▸ g)
    refine inj b (mem h).1 b' (mem h').1 ?_
    funext x y
    exact propext ⟨key h h' e, key h' h fun i => (e i).symm⟩

/-- **The weight of one set of contacts.** Let all graphs of a list arise from the same points and
    edges, and let the points and edges have at most as many independent loops as each graph. Here
    `c + d b` stands for the number of moves minus the number of states. If each graph has the
    weight `8 ^ (M - d b)`, then all together weigh at most `n! * 8 ^ (c + M)`. -/
theorem class_weight (P : List X) (E : List (X × X)) (ndP : P.Nodup)
    (G : B → Fin n → Fin n → Prop) (L : List B) (nd : L.Nodup)
    (inj : ∀ b ∈ L, ∀ c ∈ L, G b = G c → b = c) (th : ∀ b ∈ L, Thick (G b))
    (ar : ∀ b ∈ L, ∃ f : X → Fin n, Arises P (Near E) (G b) f) (c M : Nat) (d : B → Nat)
    (loops : ∀ b ∈ L, E.length ≤ P.length + (c + d b)) (small : ∀ b ∈ L, d b ≤ M) :
    total (fun b => 8 ^ (M - d b)) L ≤ factorial n * 8 ^ (c + M) := by
  by_cases some : ∃ b0, b0 ∈ L
  case neg =>
    have : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun b h => some ⟨b, h⟩
    rw [this]; exact Nat.zero_le _
  obtain ⟨b0, h0⟩ := some
  obtain ⟨f0, a0⟩ := ar b0 h0
  obtain ⟨P', E', l1, l2, l3⟩ := reduce (V := Fin n) _ P E rfl ndP ⟨_, f0, th b0 h0, a0⟩
  have few := few_graphs P' E' G L nd inj th fun b hb => l3 _ (th b hb) (ar b hb)
  have each : ∀ b ∈ L, 2 ^ E'.length * 8 ^ (M - d b) ≤ 8 ^ (c + M) := by
    intro b hb
    have h1 := loops b hb
    have h2 := small b hb
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sum := total_le (fun b => 2 ^ E'.length * 8 ^ (M - d b)) _ L each
  rw [total_mul] at sum
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ E'.length) ?_ (Nat.pos_pow_of_pos _ (by decide))
  refine Nat.le_trans sum ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ few

end

/-! ## Without squares simply connected means tree -/

section
variable {X : Type} {adj : X → X → Prop} {S : X → Prop}
open Classical

/-- How often a play passes the move from `c` to `d`, minus how often it passes it backwards. -/
noncomputable def passes (c d : X) : X → List X → Int
  | _, [] => 0
  | a, b :: l => (if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0) + passes c d b l

theorem passes_same (flat : ∀ {c d e f}, S c → S d → S e → S f → adj c d → adj d e → adj c f →
    adj f e → c = e ∨ d = f) (x y : X) {c : X} {α β : List X}
    (h : StepGraphs.Homotopic adj S c α β) : S c → passes x y c α = passes x y c β := by
  induction h with
  | refl _ _ => intro _; rfl
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons pd _ _ ih => intro _; simp only [passes, ih pd]
  | @back c d α _ _ =>
    intro _
    simp only [passes, and_comm]
    omega
  | @square c d e f α pd pe pf a b a' b' =>
    intro pc
    rcases flat pc pd pe pf a b a' b' with rfl | rfl
    · simp only [passes, and_comm]; omega
    · rfl

/-- If no four poses form a square, a simply connected set of poses is a tree. -/
theorem tree_of_simple (ne : ∀ {a b}, adj a b → a ≠ b)
    (flat : ∀ {c d e f}, S c → S d → S e → S f → adj c d → adj d e → adj c f → adj f e →
      c = e ∨ d = f) (h : StepGraphs.Simple adj S) : Tree adj S := by
  refine ⟨h.some, h.joined, fun {c d} hc hd cd => ?_⟩
  refine ⟨fun x => ∃ α, Play adj S c α x ∧ passes c d c α = 0, ⟨[], .stop hc, rfl⟩, ?_, ?_⟩
  · rintro ⟨α, k, z⟩
    have := passes_same flat c d (h.same k (.move hc cd (.stop hd))) hc
    rw [z] at this
    simp only [passes, if_pos, and_self, if_neg fun e : c = d ∧ d = c => ne cd e.1] at this
    exact absurd this (by decide)
  · rintro a b ha hb ab ⟨α, k, z⟩ no
    have join : ∀ {c' α a}, Play adj S c' α a →
        passes c d c' (α ++ [b]) = passes c d c' α + passes c d a [b] := by
      intro c' α a k
      induction k with
      | stop _ => simp [passes]
      | @move _ x _ α _ _ _ ih =>
        have ih : passes c d x (α ++ [b]) = _ := ih
        show _ + passes c d x (α ++ [b]) = _ + passes c d x α + _
        rw [ih, Int.add_assoc]
    have k' := k.append (.move ha ab (.stop hb))
    have p := join k
    rw [z] at p
    by_cases e : a = c ∧ b = d
    · exact e
    · exfalso
      by_cases e' : a = d ∧ b = c
      · exact no ⟨[], by rw [e'.2]; exact .stop hc, rfl⟩
      · refine no ⟨_, k', ?_⟩
        rw [p]; simp only [passes, if_neg e, if_neg e']; rfl

end

/-! ## The points and edges of a machine on rails -/

section
open Classical

theorem without_repeats {X : Type} : ∀ l : List X, ∃ m : List X, m.Nodup ∧ ∀ x, x ∈ m ↔ x ∈ l := by
  intro l
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons y l ih =>
    obtain ⟨m, nd, h⟩ := ih
    by_cases k : y ∈ m
    · refine ⟨m, nd, fun x => (h x).trans ⟨List.mem_cons_of_mem _, fun e => ?_⟩⟩
      rcases List.mem_cons.mp e with rfl | e
      · exact (h _).mp k
      · exact e
    · exact ⟨y :: m, List.nodup_cons.mpr ⟨k, nd⟩, fun x => by
        rw [List.mem_cons, List.mem_cons, h]⟩

variable {I : Type}

/-- The functions that are zero outside a list of bars and at most `top` on it. -/
theorem finite_box (top : I → Nat) : ∀ bars : List I, ∃ l : List (I → Nat),
    ∀ p : I → Nat, (∀ i, p i ≤ top i) → (∀ i, i ∉ bars → p i = 0) → p ∈ l := by
  intro bars
  induction bars with
  | nil => exact ⟨[fun _ => 0], fun p _ h =>
      List.mem_singleton.mpr (funext fun i => h i (List.not_mem_nil _))⟩
  | cons i bars ih =>
    obtain ⟨l, h⟩ := ih
    refine ⟨l.bind fun p => (List.range (top i + 1)).map fun a j => if j = i then a else p j,
      fun p low out => ?_⟩
    refine List.mem_bind.mpr ⟨fun j => if j = i then 0 else p j, h _ ?_ ?_,
      List.mem_map.mpr ⟨p i, List.mem_range.mpr (Nat.lt_succ_of_le (low i)), ?_⟩⟩
    · intro j; split
      · exact Nat.zero_le _
      · exact low j
    · intro j hj; split
      · rfl
      · rename_i ne; exact out j fun k => (List.mem_cons.mp k).elim ne hj
    · funext j; simp only; split
      · rename_i e; rw [e]
      · rfl

/-- All legal poses of a machine with finitely many bars. -/
theorem finite_legal (M : Machine I) (bars : List I) (all : ∀ i, i ∈ bars) :
    ∃ P : List (I → Nat), P.Nodup ∧ ∀ p, p ∈ P ↔ M.Legal p := by
  obtain ⟨l, h⟩ := finite_box M.top bars
  obtain ⟨m, nd, k⟩ := without_repeats (l.filter fun p => decide (M.Legal p))
  refine ⟨m, nd, fun p => (k p).trans ?_⟩
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun q => ⟨h p q.low fun i no => absurd (all i) no, q⟩⟩

/-- One bar goes up by one place. -/
def Up (p q : I → Nat) : Prop := ∃ i, q i = p i + 1 ∧ ∀ j, j ≠ i → q j = p j

theorem Up.step {p q : I → Nat} (h : Up p q) : Step p q :=
  let ⟨i, a, b⟩ := h; ⟨i, Or.inl a, b⟩

theorem step_up {p q : I → Nat} (h : Step p q) : Up p q ∨ Up q p := by
  obtain ⟨i, a | a, b⟩ := h
  · exact Or.inl ⟨i, a, b⟩
  · exact Or.inr ⟨i, a, fun j ne => (b j ne).symm⟩

theorem Up.not_down {p q : I → Nat} (h : Up p q) : ¬ Up q p := by
  rintro ⟨j, c, d⟩
  obtain ⟨i, a, -⟩ := h
  by_cases e : i = j
  · subst e; omega
  · have := d i e; omega

/-- All moves of a machine, each once. -/
theorem finite_moves (M : Machine I) (P : List (I → Nat)) (nd : P.Nodup)
    (all : ∀ p, p ∈ P ↔ M.Legal p) : ∃ E : List ((I → Nat) × (I → Nat)), E.Nodup ∧
      ∀ e, e ∈ E ↔ M.Legal e.1 ∧ M.Legal e.2 ∧ Up e.1 e.2 := by
  refine ⟨(P.bind fun p => P.map fun q => (p, q)).filter fun e => decide (Up e.1 e.2), ?_, ?_⟩
  · refine (nodup_bind nd (fun p _ => nodup_map nd fun _ _ _ _ e => (Prod.mk.inj e).2) ?_).sublist
      (List.filter_sublist _)
    intro p _ q _ z hz hz'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨_, _, e⟩ := List.mem_map.mp hz'
    exact (Prod.mk.inj e).1.symm
  · rintro ⟨p, q⟩
    rw [List.mem_filter, decide_eq_true_eq, List.mem_bind]
    constructor
    · rintro ⟨⟨a, ha, h⟩, u⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨(all _).mp ha, (all _).mp hb, u⟩
    · rintro ⟨a, b, u⟩
      exact ⟨⟨p, (all p).mpr a, List.mem_map.mpr ⟨q, (all q).mpr b, rfl⟩⟩, u⟩

end

/-! ### A forest has few edges -/

section
variable {X : Type}
open Classical

/-- Joined by an edge of the list other than `e`. -/
def Other (D : List (X × X)) (e : X × X) (a b : X) : Prop :=
  ((a, b) ∈ D ∧ (a, b) ≠ e) ∨ ((b, a) ∈ D ∧ (b, a) ≠ e)

theorem Tied.mono {V : Type} {N N' : X → X → Prop} {f : X → V} (sub : ∀ {a b}, N a b → N' a b)
    {a b : X} (h : Tied N f a b) : Tied N' f a b := by
  induction h with
  | here _ => exact .here _
  | step n e _ ih => exact .step (sub n) e ih

/-- If no edge of a list can be replaced by the others, there is a list of names, shorter than the
    list of points by the number of edges, so that points with one name hang together. -/
theorem forest (P : List X) : ∀ D : List (X × X), D.Nodup →
    (∀ e ∈ D, e.1 ∈ P ∧ e.2 ∈ P) →
    (∀ e ∈ D, ¬ Tied (Other D e) (fun _ => ()) e.1 e.2) →
    ∃ (g : X → X) (L : List X), L.length + D.length = P.length ∧ (∀ a ∈ P, g a ∈ L) ∧
      ∀ a ∈ P, ∀ b ∈ P, g a = g b → Tied (Near D) (fun _ => ()) a b := by
  intro D
  induction D with
  | nil =>
    intro _ _ _
    exact ⟨id, P, rfl, fun _ h => h, fun a _ b _ e => by cases e; exact .here _⟩
  | cons e D ih =>
    intro nd ends free
    obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨g, L, len, into, tied⟩ := ih nd (fun x hx => ends x (List.mem_cons_of_mem _ hx))
      fun x hx t => free x (List.mem_cons_of_mem _ hx) (t.mono fun n =>
        n.imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
          fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
    obtain ⟨h1, h2⟩ := ends e (List.mem_cons_self _ _)
    have more : ∀ {a b}, Near D a b → Near (e :: D) a b := fun n =>
      n.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    have ne : g e.1 ≠ g e.2 := fun k => by
      refine free e (List.mem_cons_self _ _) ((tied _ h1 _ h2 k).mono fun {a b} n => ?_)
      rcases n with n | n
      · exact Or.inl ⟨List.mem_cons_of_mem _ n, fun k => new (k ▸ n)⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ n, fun k => new (k ▸ n)⟩
    have join : Tied (Near (e :: D)) (fun _ => ()) e.1 e.2 :=
      .step (Or.inl (List.mem_cons_self _ _)) rfl (.here _)
    have old : ∀ {a b}, a ∈ P → b ∈ P → g a = g b → Tied (Near (e :: D)) (fun _ => ()) a b :=
      fun ha hb k => (tied _ ha _ hb k).mono more
    refine ⟨fun a => if g a = g e.2 then g e.1 else g a, L.erase (g e.2), ?_, ?_, ?_⟩
    · have := List.length_pos_of_mem (into _ h2)
      rw [List.length_erase_of_mem (into _ h2), List.length_cons]; omega
    · intro a ha
      simp only; split
      · exact mem_erase_ne (into _ h1) ne
      · rename_i k; exact mem_erase_ne (into _ ha) k
    · intro a ha b hb k
      simp only at k
      split at k <;> split at k
      · rename_i k1 k2; exact old ha hb (k1.trans k2.symm)
      · rename_i k1 k2
        exact (old ha h2 k1).trans ((join.back Near.symm).trans (old h1 hb k))
      · rename_i k1 k2
        exact (old ha h1 k).trans (join.trans (old h2 hb k2.symm))
      · exact old ha hb k

end

/-! ## What the poses of a machine on rails say about its graph -/

/-- **The machine is the graph `G`.** The legal poses split into stations and corridors as in
    StepGraphs.lean: each of them is connected and simply connected, a corridor is tied by one move
    to the station at each end, and there are no other moves between them. The stations are
    any sets of poses with these properties. -/
def Plays {I : Type} {n : Nat} (M : Machine I) (G : Fin n → Fin n → Prop) : Prop :=
  ∃ R : Reading Step M.Legal (arcs (oneWay G)), R.Exact

theorem OnRails.sharp {I : Type} {M : Machine I} (h : OnRails M) {K : Graph}
    {R : Reading Step M.Legal K} (ex : R.Exact) : R.Sharp :=
  ⟨fun q => tree_of_simple Step.ne
    (fun hc hd he hf a b c d => h.flat (R.legal hc) (R.legal hd) (R.legal he) (R.legal hf) a b c d)
    (ex.simple q), fun hc hd he hf a b c d => h.flat hc hd he hf a b c d⟩

/-- Two states, the smaller one first. -/
def sorted {n : Nat} (v w : Fin n) : Fin n × Fin n := if v < w then (v, w) else (w, v)

theorem sorted_lt {n : Nat} {v w : Fin n} (h : v < w) : sorted v w = (v, w) := if_pos h

theorem sorted_gt {n : Nat} {v w : Fin n} (h : v < w) : sorted w v = (v, w) :=
  if_neg (Nat.lt_asymm h)

section
variable {I : Type} {n : Nat} {M : Machine I} {G : Fin n → Fin n → Prop}
open Classical

/-- All poses `P` and all moves `E` of a machine. -/
structure Lists (M : Machine I) (P : List (I → Nat)) (E : List ((I → Nat) × (I → Nat))) : Prop where
  poses : ∀ p, p ∈ P ↔ M.Legal p
  moves : ∀ e, e ∈ E ↔ M.Legal e.1 ∧ M.Legal e.2 ∧ Up e.1 e.2
  nodupP : P.Nodup
  nodupE : E.Nodup

theorem Lists.near {P E} (l : Lists M P E) {p q : I → Nat} :
    Near E p q ↔ M.Legal p ∧ M.Legal q ∧ Step p q := by
  unfold Near
  rw [l.moves, l.moves]
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact ⟨a, b, c.step⟩
    · exact ⟨b, a, c.step.symm⟩
  · rintro ⟨a, b, c⟩
    exact (step_up c).imp (fun u => ⟨a, b, u⟩) fun u => ⟨b, a, u⟩

/-- The name of a pose: the state of its station, and for a corridor the state at its tail. -/
noncomputable def nameOf (R : Reading Step M.Legal (arcs (oneWay G))) (v0 : Fin n) (p : I → Nat) :
    Fin n := if h : ∃ v : Fin n, R.home v p then h.choose else v0

variable {R : Reading Step M.Legal (arcs (oneWay G))} {v0 : Fin n}

theorem nameOf_eq {v : Fin n} {p : I → Nat} (h : R.home v p) : nameOf R v0 p = v := by
  have k : ∃ v : Fin n, R.home v p := ⟨v, h⟩
  unfold nameOf
  rw [dif_pos k]
  exact R.home_one k.choose_spec h

theorem nameOf_home {p : I → Nat} (h : M.Legal p) : R.home (nameOf R v0 p) p := by
  obtain ⟨v, k⟩ := R.home_some h
  rw [nameOf_eq (v := v) k]; exact k

/-- A move keeps the name or runs along a directed edge. -/
theorem name_step {p q : I → Nat} (hp : M.Legal p) (hq : M.Legal q) (s : Step p q) :
    (R.quiet p q ∧ nameOf R v0 p = nameOf R v0 q) ∨
      ∃ δ : (arcs (oneWay G)).Dart, p = R.before δ ∧ q = R.after δ ∧
        nameOf R v0 p = Graph.source _ δ ∧ nameOf R v0 q = Graph.target _ δ := by
  rcases R.step_kind (nameOf_home (v0 := v0) hp) hq s with ⟨a, b⟩ | ⟨δ, rfl, rfl, e⟩
  · exact Or.inl ⟨a, (nameOf_eq b).symm⟩
  · exact Or.inr ⟨δ, rfl, rfl, e, nameOf_eq (R.after_home δ)⟩

theorem dart_ne (δ : (arcs (oneWay G)).Dart) : Graph.source _ δ ≠ Graph.target _ δ := by
  obtain ⟨⟨⟨v, w⟩, h⟩, b⟩ := δ
  have lt : v < w := h.1
  have ne : v ≠ w := fun e => Nat.lt_irrefl _ (e ▸ lt)
  cases b
  · exact ne.symm
  · exact ne

/-- **The graph arises from the poses and moves.** -/
theorem arises (sym : ∀ v w, G v w → G w v) (irr : ∀ v, ¬ G v v) (ex : R.Exact) {P E}
    (l : Lists M P E) : Arises P (Near E) G (nameOf R v0) := by
  refine ⟨fun n => (l.poses _).mpr (l.near.mp n).1, ?_, ?_, ?_⟩
  · intro p q n d
    obtain ⟨hp, hq, s⟩ := l.near.mp n
    rcases name_step (v0 := v0) hp hq s with ⟨_, e⟩ | ⟨⟨⟨⟨v, w⟩, h⟩, b⟩, _, _, e1, e2⟩
    · exact absurd e d
    · rw [e1, e2]
      cases b
      · exact sym _ _ h.2
      · exact h.2
  · intro i j g
    rw [← joined_oneWay sym irr] at g
    have key : ∀ δ : (arcs (oneWay G)).Dart, ∃ a b, Near E a b ∧
        nameOf R v0 a = Graph.source _ δ ∧ nameOf R v0 b = Graph.target _ δ := fun δ =>
      ⟨R.before δ, R.after δ, l.near.mpr ⟨R.home_legal (R.before_home δ),
        R.home_legal (R.after_home δ), R.before_after Step.symm δ⟩,
        nameOf_eq (R.before_home δ), nameOf_eq (R.after_home δ)⟩
    rcases g with g | g
    · exact key (⟨(i, j), g⟩, true)
    · exact key (⟨(j, i), g⟩, false)
  · intro p q hp hq e
    have a := nameOf_home (R := R) (v0 := v0) ((l.poses p).mp hp)
    have b := nameOf_home (R := R) (v0 := v0) ((l.poses q).mp hq)
    rw [← e] at b
    obtain ⟨α, k⟩ := (ex.home_simple Step.symm _).joined a b
    clear e hp hq a b
    generalize nameOf R v0 p = v at k
    induction k with
    | stop _ => exact .here _
    | move h s k ih =>
      exact .step (l.near.mpr ⟨R.home_legal h, R.home_legal k.first, s.1⟩)
        ((nameOf_eq h).trans (nameOf_eq k.first).symm) ih

/-- **On rails there are no spare moves.** The number of moves minus the number of poses is at most
    the number of edges of the graph minus the number of its vertices. -/
theorem few_moves (rails : OnRails M) (ex : R.Exact) {P E} (l : Lists M P E)
    (onto : ∀ i, ∃ a ∈ P, nameOf R v0 a = i) (A : List (Nat × Nat))
    (hA : ∀ v w : Fin n, oneWay G v w → (v.val, w.val) ∈ A) : E.length + n ≤ P.length + A.length := by
  have sharp := rails.sharp ex
  have crossing : (E.filter fun e => decide (¬ nameOf R v0 e.1 = nameOf R v0 e.2)).length ≤
      A.length := by
    have dart : ∀ e ∈ E.filter fun e => decide (¬ nameOf R v0 e.1 = nameOf R v0 e.2),
        ∃ δ : (arcs (oneWay G)).Dart, e.1 = R.before δ ∧ e.2 = R.after δ ∧
          sorted (nameOf R v0 e.1) (nameOf R v0 e.2) = δ.1.val := by
      intro e he
      obtain ⟨he, ne⟩ := List.mem_filter.mp he
      have ne := of_decide_eq_true ne
      obtain ⟨a, b, u⟩ := (l.moves e).mp he
      rcases name_step (v0 := v0) a b u.step with ⟨_, k⟩ | ⟨⟨⟨⟨v, w⟩, h⟩, t⟩, e1, e2, e3, e4⟩
      · exact absurd k ne
      · refine ⟨_, e1, e2, ?_⟩
        have lt : v < w := h.1
        rw [e3, e4]
        cases t
        · exact sorted_gt lt
        · exact sorted_lt lt
    refine inject (fun e => ((sorted (nameOf R v0 e.1) (nameOf R v0 e.2)).1.val,
      (sorted (nameOf R v0 e.1) (nameOf R v0 e.2)).2.val)) _ _
      (l.nodupE.sublist (List.filter_sublist _)) ?_ ?_
    · intro e he
      obtain ⟨δ, _, _, k⟩ := dart e he
      simp only [k]; exact hA _ _ δ.1.property
    · intro e he e' he' k
      obtain ⟨k1, k2⟩ := Prod.mk.inj k
      have k := Prod.ext (Fin.ext k1) (Fin.ext k2)
      obtain ⟨⟨a, t⟩, h1, h2, h3⟩ := dart e he
      obtain ⟨⟨a', t'⟩, h1', h2', h3'⟩ := dart e' he'
      have same : a = a' := Subtype.ext (h3.symm.trans (k.trans h3'))
      subst same
      by_cases tt : t = t'
      · subst tt
        exact Prod.ext (h1.trans h1'.symm) (h2.trans h2'.symm)
      · exfalso
        have fl : (a, t') = Graph.flip _ (a, t) := by
          cases t <;> cases t' <;> first | exact absurd rfl tt | rfl
        rw [fl, R.before_flip] at h1'
        rw [fl, R.after_flip] at h2'
        have u := ((l.moves e).mp (List.mem_filter.mp he).1).2.2
        have u' := ((l.moves e').mp (List.mem_filter.mp he').1).2.2
        rw [h1, h2] at u
        rw [h1', h2'] at u'
        exact u.not_down u'
  have inside : (E.filter fun e => decide (nameOf R v0 e.1 = nameOf R v0 e.2)).length + n ≤
      P.length := by
    have info : ∀ e ∈ E.filter fun e => decide (nameOf R v0 e.1 = nameOf R v0 e.2),
        M.Legal e.1 ∧ M.Legal e.2 ∧ Up e.1 e.2 ∧ nameOf R v0 e.1 = nameOf R v0 e.2 := by
      intro e he
      obtain ⟨he, k⟩ := List.mem_filter.mp he
      obtain ⟨a, b, u⟩ := (l.moves e).mp he
      exact ⟨a, b, u, of_decide_eq_true k⟩
    have quiet : ∀ {p q}, M.Legal p → M.Legal q → Step p q → nameOf R v0 p = nameOf R v0 q →
        R.quiet p q := by
      intro p q hp hq s e
      rcases name_step (v0 := v0) hp hq s with ⟨k, _⟩ | ⟨δ, _, _, e1, e2⟩
      · exact k
      · exact absurd (e1.symm.trans (e.trans e2)) (dart_ne δ)
    -- every move inside a home is a bridge
    have free : ∀ e ∈ E.filter fun e => decide (nameOf R v0 e.1 = nameOf R v0 e.2),
        ¬ Tied (Other (E.filter fun e => decide (nameOf R v0 e.1 = nameOf R v0 e.2)) e)
          (fun _ => ()) e.1 e.2 := by
      intro e he t
      obtain ⟨hp, hq, u, k⟩ := info e he
      have home1 := nameOf_home (R := R) (v0 := v0) hp
      have home2 := nameOf_home (R := R) (v0 := v0) hq
      rw [← k] at home2
      obtain ⟨K, kp, kq, only⟩ := (sharp.home_tree Step.symm _).bridge home1 home2
        (quiet hp hq u.step k)
      have walk : ∀ {a b}, Tied (Other (E.filter fun e =>
          decide (nameOf R v0 e.1 = nameOf R v0 e.2)) e) (fun _ => ()) a b →
          R.home (nameOf R v0 e.1) a → K a → K b := by
        intro a b t
        induction t with
        | here _ => exact fun _ k => k
        | @step a c b n _ _ ih =>
          intro ha ka
          have facts : M.Legal c ∧ Step a c ∧ nameOf R v0 a = nameOf R v0 c := by
            rcases n with ⟨n, _⟩ | ⟨n, _⟩
            · obtain ⟨_, x, y, z⟩ := info _ n; exact ⟨x, y.step, z⟩
            · obtain ⟨x, _, y, z⟩ := info _ n; exact ⟨x, y.step.symm, z.symm⟩
          obtain ⟨lc, s, e1⟩ := facts
          have hc : R.home (nameOf R v0 e.1) c := by
            rw [← nameOf_eq (v0 := v0) ha, e1]; exact nameOf_home lc
          refine ih hc (Classical.byContradiction fun kc => ?_)
          obtain ⟨rfl, rfl⟩ := only ha hc (quiet (R.home_legal ha) lc s e1) ka kc
          rcases n with ⟨_, n⟩ | ⟨n, _⟩
          · exact n rfl
          · exact u.not_down (info _ n).2.2.1
      exact kq (walk t home1 kp)
    obtain ⟨g, L, len, into, tied⟩ := forest P
      (E.filter fun e => decide (nameOf R v0 e.1 = nameOf R v0 e.2))
      (l.nodupE.sublist (List.filter_sublist _))
      (fun e he => ⟨(l.poses _).mpr (info e he).1, (l.poses _).mpr (info e he).2.1⟩) free
    have : (fins n).length ≤ L.length := by
      have h := fun i => onto i
      refine inject (fun i => g (h i).choose) _ _ (fins_nodup n)
        (fun i _ => into _ (h i).choose_spec.1) fun i _ j _ e => ?_
      have t := tied _ (h i).choose_spec.1 _ (h j).choose_spec.1 e
      have same : ∀ {a b}, Tied (Near (E.filter fun e =>
          decide (nameOf R v0 e.1 = nameOf R v0 e.2))) (fun _ => ()) a b →
          nameOf R v0 a = nameOf R v0 b := by
        intro a b t
        induction t with
        | here _ => rfl
        | step n _ _ ih =>
          refine Eq.trans ?_ ih
          rcases n with n | n
          · exact (info _ n).2.2.2
          · exact (info _ n).2.2.2.symm
      rw [← (h i).choose_spec.2, ← (h j).choose_spec.2]
      exact same t
    rw [fins_length] at this
    omega
  have := length_split (fun e : (I → Nat) × (I → Nat) => nameOf R v0 e.1 = nameOf R v0 e.2) E
  omega

end

/-! ## A family of graphs -/

section
variable {n : Nat}

/-- All pairs of numbers `i < j < k`. -/
def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => pairs k ++ (List.range k).map fun i => (i, k)

theorem pairs_length (k : Nat) : 2 * (pairs k).length + k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_range, Nat.mul_add,
      Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

theorem mem_pairs {k : Nat} : ∀ {i j : Nat}, (i, j) ∈ pairs k ↔ i < j ∧ j < k := by
  induction k with
  | zero => intro i j; simp [pairs]
  | succ k ih =>
    intro i j
    rw [pairs, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (h | ⟨a, h, e⟩)
      · omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := List.mem_range.mp h; omega
    · intro h
      by_cases e : j = k
      · subst e; exact Or.inr ⟨i, List.mem_range.mpr h.1, rfl⟩
      · exact Or.inl ⟨h.1, by omega⟩

theorem range_nodup (k : Nat) : (List.range k).Nodup := List.nodup_range k

theorem pairs_nodup (k : Nat) : (pairs k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    refine nodup_append ih (nodup_map (range_nodup k) fun _ _ _ _ e => (Prod.mk.inj e).1) ?_
    rintro ⟨i, j⟩ h k'
    obtain ⟨a, _, e⟩ := List.mem_map.mp k'
    have := (mem_pairs.mp h).2
    have := (Prod.mk.inj e).2
    omega

/-- The moves that all graphs of the family have: each of the states 0, 1, 2 with each other one. -/
def fixed (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 3)).bind fun j => [(0, j + 3), (1, j + 3), (2, j + 3)]

/-- The pairs that may or may not be moves. -/
def free (n : Nat) : List (Nat × Nat) :=
  (0, 1) :: (0, 2) :: (1, 2) :: (pairs (n - 3)).map fun p => (p.1 + 3, p.2 + 3)

theorem fixed_length (n : Nat) : (fixed n).length = (n - 3) * 3 := by
  rw [fixed, length_bind _ 3, List.length_range]
  intro _ _; rfl

theorem free_length (h : 3 ≤ n) : (free n).length = n * (n - 1) / 2 - 3 * (n - 3) := by
  have a := pairs_length (n - 3)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [free, List.length_cons, List.length_map, Nat.add_sub_cancel] at a ⊢
  have e : (m + 3) * (m + 3 - 1) = 2 * (3 * m + ((pairs m).length + 3)) := by
    rw [show m + 3 - 1 = m + 2 from rfl]
    simp only [Nat.mul_add, Nat.add_mul] at a ⊢
    omega
  rw [e, Nat.mul_div_cancel_left _ (by decide)]
  omega

theorem mem_fixed {i j : Nat} (a : i < 3) (b : 3 ≤ j) (c : j < n) : (i, j) ∈ fixed n := by
  refine List.mem_bind.mpr ⟨j - 3, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel b]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp

theorem mem_free {i j : Nat} (h : 3 ≤ n) :
    (i, j) ∈ free n ↔ i < j ∧ j < n ∧ ¬ (i < 3 ∧ 3 ≤ j) := by
  simp only [free, List.mem_cons, Prod.mk.injEq, List.mem_map]
  constructor
  · rintro (h | h | h | ⟨⟨a, b⟩, k, h⟩)
    · omega
    · omega
    · omega
    · have := mem_pairs.mp k; simp only at h; omega
  · rintro ⟨a, b, c⟩
    by_cases j3 : j < 3
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨(i - 3, j - 3), mem_pairs.mpr (by omega), by
        simp only; omega⟩))

theorem free_nodup (n : Nat) : (free n).Nodup := by
  have big : ∀ i j, (i, j) ∈ (pairs (n - 3)).map (fun p => (p.1 + 3, p.2 + 3)) → 3 ≤ i := by
    intro i j h
    obtain ⟨a, _, e⟩ := List.mem_map.mp h
    have := (Prod.mk.inj e).1; omega
  unfold free
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, fun h => absurd (big _ _ h) (by decide)⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨by decide, fun h => absurd (big _ _ h) (by decide)⟩
  · exact fun h => absurd (big _ _ h) (by decide)
  · refine nodup_map (pairs_nodup _) ?_
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢; omega

/-- The bit that belongs to `p`, if the bits are written below the entries of a list. -/
def look : List (Nat × Nat) → List Bool → Nat × Nat → Bool
  | x :: l, t :: b, p => if p = x then t else look l b p
  | _, _, _ => false

/-- The entries of a list whose bit is one. -/
def chosen : List (Nat × Nat) → List Bool → List (Nat × Nat)
  | x :: l, true :: b => x :: chosen l b
  | _ :: l, false :: b => chosen l b
  | _, _ => []

theorem chosen_length : ∀ (l : List (Nat × Nat)) (b : List Bool), (chosen l b).length ≤ ones b
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl _
  | _ :: l, true :: b => Nat.succ_le_succ (chosen_length l b)
  | _ :: l, false :: b => chosen_length l b

theorem look_chosen {p : Nat × Nat} : ∀ {l : List (Nat × Nat)} {b : List Bool},
    look l b p = true → p ∈ chosen l b
  | [], _, h => by simp [look] at h
  | _ :: _, [], h => by simp [look] at h
  | x :: l, t :: b, h => by
    unfold look at h
    split at h
    · rename_i e; subst h; subst e; exact List.mem_cons_self _ _
    · cases t
      · exact look_chosen (l := l) h
      · exact List.mem_cons_of_mem _ (look_chosen h)

theorem look_inj : ∀ {l : List (Nat × Nat)} {b c : List Bool}, l.Nodup → b.length = l.length →
    c.length = l.length → (∀ p ∈ l, look l b p = look l c p) → b = c
  | [], [], [], _, _, _, _ => rfl
  | x :: l, t :: b, s :: c, nd, h, k, e => by
    obtain ⟨a, nd⟩ := List.nodup_cons.mp nd
    have e1 := e x (List.mem_cons_self _ _)
    simp only [look, if_pos] at e1
    subst e1
    refine congrArg _ (look_inj nd (Nat.succ.inj h) (Nat.succ.inj k) fun p hp => ?_)
    have e2 := e p (List.mem_cons_of_mem _ hp)
    have ne : p ≠ x := fun e => a (e ▸ hp)
    simpa only [look, if_neg ne] using e2

/-- The moves of a member of the family, from the smaller to the larger state. -/
def Edge (n : Nat) (b : List Bool) (i j : Nat) : Prop :=
  i < j ∧ ((i < 3 ∧ 3 ≤ j) ∨ look (free n) b (i, j) = true)

/-- **The family.** The states 0, 1 and 2 are joined to all others, and the bits say which of the
    other pairs are joined. -/
def family (n : Nat) (b : List Bool) (v w : Fin n) : Prop := Edge n b v w ∨ Edge n b w v

theorem family_sym (b : List Bool) (v w : Fin n) (h : family n b v w) : family n b w v := Or.symm h

theorem family_irr (b : List Bool) (v : Fin n) : ¬ family n b v v :=
  fun h => h.elim (fun h => Nat.lt_irrefl _ h.1) fun h => Nat.lt_irrefl _ h.1

theorem family_thick (h : 6 ≤ n) (b : List Bool) : Thick (family n b) := by
  refine ⟨fun {_ _} h => Or.symm h, family_irr b, fun i => ?_⟩
  by_cases k : i.val < 3
  · refine ⟨⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    all_goals exact Or.inl ⟨by simp only; omega, Or.inl ⟨k, by simp only; omega⟩⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    all_goals exact Or.inr ⟨by simp only; omega, Or.inl ⟨by simp only; omega, by omega⟩⟩

theorem family_moves (b : List Bool) (v w : Fin n) (h : oneWay (family n b) v w) :
    (v.val, w.val) ∈ fixed n ++ chosen (free n) b := by
  have lt : v.val < w.val := h.1
  have e : Edge n b v w := h.2.resolve_right fun k => Nat.lt_asymm lt k.1
  rcases e.2 with k | k
  · exact List.mem_append_left _ (mem_fixed k.1 k.2 w.isLt)
  · exact List.mem_append_right _ (look_chosen k)

theorem family_inj (h : 3 ≤ n) {b c : List Bool} (hb : b.length = (free n).length)
    (hc : c.length = (free n).length) (e : family n b = family n c) : b = c := by
  refine look_inj (free_nodup n) hb hc ?_
  rintro ⟨i, j⟩ hp
  obtain ⟨lt, jn, no⟩ := (mem_free h).mp hp
  have key : ∀ b, look (free n) b (i, j) = true ↔
      family n b ⟨i, by omega⟩ ⟨j, jn⟩ := by
    intro b
    constructor
    · exact fun k => Or.inl ⟨lt, Or.inr k⟩
    · rintro (k | k)
      · exact k.2.resolve_left no
      · exact absurd k.1 (Nat.lt_asymm lt)
  have := (key b).trans ((iff_of_eq (by rw [e])).trans (key c).symm)
  exact Bool.eq_iff_iff.mpr this

end

/-! ## Contacts as a list of bits -/

section
variable {I : Type}
open Classical

/-- The pairs of different entries of a list, each once. -/
def couples : List I → List (I × I)
  | [] => []
  | i :: l => l.map (fun j => (i, j)) ++ couples l

theorem couples_length (l : List I) :
    (couples l).length = l.length * (l.length - 1) / 2 := by
  have h : ∀ l : List I, 2 * (couples l).length + l.length = l.length * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [couples, List.length_append, List.length_map, List.length_cons, Nat.mul_add,
        Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
      omega
  have := h l
  rw [Nat.mul_sub_one, ← this, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem mem_couples {i j : I} (ne : i ≠ j) : ∀ {l : List I}, i ∈ l → j ∈ l →
    (i, j) ∈ couples l ∨ (j, i) ∈ couples l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (List.not_mem_nil _)
  | cons k l ih =>
    intro hi hj
    unfold couples
    rw [List.mem_append, List.mem_append]
    rcases List.mem_cons.mp hi with a | a <;> rcases List.mem_cons.mp hj with b | b
    · exact absurd (a.trans b.symm) ne
    · subst a; exact Or.inl (Or.inl (List.mem_map.mpr ⟨j, b, rfl⟩))
    · subst b; exact Or.inr (Or.inl (List.mem_map.mpr ⟨i, a, rfl⟩))
    · exact (ih a b).imp Or.inr Or.inr

/-- All places of a contact: a pair of bars and a place below `ℓ` on each. -/
def spots (bars : List I) (ℓ : Nat) : List ((I × I) × Nat × Nat) :=
  (couples bars).bind fun c => (List.range ℓ).bind fun a => (List.range ℓ).map fun b => (c, a, b)

theorem spots_length (bars : List I) (ℓ : Nat) :
    (spots bars ℓ).length = bars.length * (bars.length - 1) / 2 * ℓ ^ 2 := by
  rw [spots, length_bind _ (ℓ * ℓ), couples_length, Nat.pow_succ, Nat.pow_one]
  intro _ _
  rw [length_bind _ ℓ, List.length_range]
  intro _ _
  rw [List.length_map, List.length_range]

/-- Which contacts are absent, as a list of bits. -/
noncomputable def contacts (bars : List I) (ℓ : Nat) (ok : I → I → Nat → Nat → Prop) : List Bool :=
  (spots bars ℓ).map fun s => decide (ok s.1.1 s.1.2 s.2.1 s.2.2 ∧ ok s.1.2 s.1.1 s.2.2 s.2.1)

/-- The same contacts leave the same legal poses. -/
theorem same_contacts {bars : List I} (all : ∀ i, i ∈ bars) {ℓ : Nat} {top : I → Nat}
    (short : ∀ i, top i + 1 ≤ ℓ) {ok ok' : I → I → Nat → Nat → Prop}
    (h : contacts bars ℓ ok = contacts bars ℓ ok') {p : I → Nat}
    (l : Machine.Legal ⟨top, ok⟩ p) : Machine.Legal ⟨top, ok'⟩ p := by
  refine ⟨l.low, fun i j ne => ?_⟩
  have key : ∀ i j, i ≠ j → (i, j) ∈ couples bars → ok' i j (p i) (p j) ∧ ok' j i (p j) (p i) := by
    intro i j ne c
    have mem : ((i, j), p i, p j) ∈ spots bars ℓ := by
      refine List.mem_bind.mpr ⟨_, c, List.mem_bind.mpr ⟨p i, ?_, List.mem_map.mpr ⟨p j, ?_, rfl⟩⟩⟩
      · have := l.low i; have := short i; exact List.mem_range.mpr (by simp only at *; omega)
      · have := l.low j; have := short j; exact List.mem_range.mpr (by simp only at *; omega)
    have e := decide_eq_decide.mp (map_eq h _ mem)
    exact e.mp ⟨l.fit i j ne, l.fit j i ne.symm⟩
  rcases mem_couples ne (all i) (all j) with c | c
  · exact (key i j ne c).1
  · exact (key j i ne.symm c).2

end

/-! ## The law of bars and places -/

section
open Classical

/-- The bars with the places `0, ..., top i` can be every simple graph on `n` states by a change of
    contacts: for each graph there are contacts for which the machine runs on rails and is the
    graph. The stations may be chosen anew for each graph. -/
def EveryGraph {I : Type} (top : I → Nat) (n : Nat) : Prop :=
  ∀ G : Fin n → Fin n → Prop, (∀ v w, G v w → G w v) → (∀ v, ¬ G v v) →
    ∃ ok : I → I → Nat → Nat → Prop, OnRails ⟨top, ok⟩ ∧ Plays ⟨top, ok⟩ G

/-- **The law of bars and places without a reading.** Let `n` be at least 6 and let `N` bars with at
    most `ℓ` places each be every simple graph on `n` states by a change of contacts, always on
    rails. With `M = n(n-1)/2 - 3(n-3)` this gives
    `9 ^ M ≤ 2 ^ (N(N-1)/2 * ℓ^2) * n! * 8 ^ (2n - 9 + M)`. -/
theorem rails_law {I : Type} (bars : List I) (all : ∀ i, i ∈ bars) (top : I → Nat) (ℓ : Nat)
    (short : ∀ i, top i + 1 ≤ ℓ) (n : Nat) (hn : 6 ≤ n) (every : EveryGraph top n) :
    9 ^ (n * (n - 1) / 2 - 3 * (n - 3)) ≤
      2 ^ (bars.length * (bars.length - 1) / 2 * ℓ ^ 2) *
        (factorial n * 8 ^ (2 * n - 9 + (n * (n - 1) / 2 - 3 * (n - 3)))) := by
  have lenF := free_length (n := n) (by omega)
  rw [← lenF]
  obtain ⟨ok, hok⟩ : ∃ ok : List Bool → I → I → Nat → Nat → Prop,
      ∀ b, OnRails ⟨top, ok b⟩ ∧ Plays ⟨top, ok b⟩ (family n b) := by
    have h := fun b => every (family n b) (family_sym b) (family_irr b)
    exact ⟨fun b => (h b).choose, fun b => (h b).choose_spec⟩
  rw [← cube_total, ← spots_length, ← cube_length]
  refine by_class _ (fun b => contacts bars ℓ (ok b)) _ _ _
    (fun b _ => mem_cube.mpr (List.length_map _ _)) fun c => ?_
  suffices ∀ K : List (List Bool), K.Nodup →
      (∀ b ∈ K, b ∈ cube (free n).length ∧ contacts bars ℓ (ok b) = c) →
      total (fun b => 8 ^ ((free n).length - ones b)) K ≤
        factorial n * 8 ^ (2 * n - 9 + (free n).length) from
    this _ ((cube_nodup _).sublist (List.filter_sublist _)) fun b h =>
      ⟨(List.mem_filter.mp h).1, @of_decide_eq_true _ (_) (List.mem_filter.mp h).2⟩
  intro K nd hK
  by_cases some : ∃ b0, b0 ∈ K
  case neg =>
    rw [List.eq_nil_iff_forall_not_mem.mpr fun b h => some ⟨b, h⟩]; exact Nat.zero_le _
  obtain ⟨b0, h0⟩ := some
  obtain ⟨P, ndP, hP⟩ := finite_legal ⟨top, ok b0⟩ bars all
  obtain ⟨E, ndE, hE⟩ := finite_moves ⟨top, ok b0⟩ P ndP hP
  have same : ∀ b ∈ K, ∀ p, Machine.Legal ⟨top, ok b0⟩ p ↔ Machine.Legal ⟨top, ok b⟩ p := by
    intro b hb p
    have e := (hK b0 h0).2.trans (hK b hb).2.symm
    exact ⟨same_contacts all short e, same_contacts all short e.symm⟩
  have lists : ∀ b ∈ K, Lists ⟨top, ok b⟩ P E := by
    intro b hb
    refine ⟨fun p => (hP p).trans (same b hb p), fun e => (hE e).trans ?_, ndP, ndE⟩
    rw [same b hb, same b hb]
  have v0 : Fin n := ⟨0, by omega⟩
  have len : ∀ b ∈ K, b.length = (free n).length := fun b hb => mem_cube.mp (hK b hb).1
  refine class_weight P E ndP (family n) K nd
    (fun b hb c hc e => family_inj (by omega) (len b hb) (len c hc) e)
    (fun b _ => family_thick hn b) ?_ _ _ ones ?_ ?_
  · intro b hb
    obtain ⟨_, R, ex⟩ := hok b
    exact ⟨nameOf R v0, arises (family_sym b) (family_irr b) ex (lists b hb)⟩
  · intro b hb
    obtain ⟨rails, R, ex⟩ := hok b
    have few := few_moves (v0 := v0) rails ex (lists b hb)
      ((arises (family_sym b) (family_irr b) ex (lists b hb)).onto (family_thick hn b))
      (fixed n ++ chosen (free n) b) (family_moves b)
    rw [List.length_append, fixed_length] at few
    have := chosen_length (free n) b
    omega
  · intro b hb
    rw [← len b hb]; exact ones_le b

/-! ### In round numbers -/

theorem factorial_le (n : Nat) : factorial n ≤ n ^ n := by
  have h : ∀ k m, k ≤ m → factorial k ≤ m ^ k := by
    intro k m
    induction k with
    | zero => intro _; exact Nat.le_refl _
    | succ k ih =>
      intro l
      rw [factorial, Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (ih (by omega)) l
  exact h n n (Nat.le_refl n)

theorem between_powers : ∀ n, 1 ≤ n → ∃ k, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by decide)
  | succ n ih =>
    intro _
    by_cases h : n = 0
    · subst h; exact ⟨0, by decide, by decide⟩
    · obtain ⟨k, a, b⟩ := ih (by omega)
      by_cases c : n + 1 < 2 ^ (k + 1)
      · exact ⟨k, by omega, c⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.pow_succ 2 (k + 1)]
        have := Nat.pos_pow_of_pos (k + 1) (show 0 < 2 by decide)
        omega

/-- From 4000 on the logarithm is small enough. -/
theorem small_log (n : Nat) (h : 4000 ≤ n) : ∃ L, n < 2 ^ L ∧ 2650 * L + 17475 < 13 * n := by
  obtain ⟨k, a, b⟩ := between_powers n (by omega)
  refine ⟨k + 1, b, ?_⟩
  by_cases k12 : k < 12
  · omega
  · have grow : ∀ d, 2650 * (12 + d + 1) + 17475 < 13 * 2 ^ (12 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have := grow (k - 12)
    rw [show 12 + (k - 12) = k by omega] at this
    omega

/-- **The product of bars and places is at least `0.4 n`** for every `n` from 4000 on. Here `N` is
    the number of bars and no bar has more than `ℓ` places. -/
theorem bars_times_places {I : Type} (bars : List I) (all : ∀ i, i ∈ bars) (top : I → Nat)
    (ℓ : Nat) (short : ∀ i, top i + 1 ≤ ℓ) (n : Nat) (hn : 4000 ≤ n)
    (every : EveryGraph top n) : 2 * n ≤ 5 * (bars.length * ℓ) := by
  have law := rails_law bars all top ℓ short n (by omega) every
  obtain ⟨L, hL, small⟩ := small_log n hn
  have hM : 2 * (n * (n - 1) / 2 - 3 * (n - 3)) + 7 * n = n * n + 18 := by
    have a := free_length (n := n) (by omega)
    have b := pairs_length (n - 3)
    rw [← a]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [free, List.length_cons, List.length_map, Nat.add_sub_cancel, Nat.mul_add,
      Nat.add_mul] at b ⊢
    omega
  generalize n * (n - 1) / 2 - 3 * (n - 3) = M at law hM
  have hT : 2 * (bars.length * (bars.length - 1) / 2 * ℓ ^ 2) ≤
      (bars.length * ℓ) * (bars.length * ℓ) := by
    have a : 2 * (bars.length * (bars.length - 1) / 2) ≤ bars.length * bars.length :=
      Nat.le_trans (Nat.mul_div_le _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have b := Nat.mul_le_mul_right (ℓ ^ 2) a
    rw [Nat.mul_assoc] at b
    refine Nat.le_trans b (Nat.le_of_eq ?_)
    rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm bars.length ℓ ℓ,
      ← Nat.mul_assoc ℓ]
  generalize bars.length * (bars.length - 1) / 2 * ℓ ^ 2 = T at law hT
  generalize bars.length * ℓ = X at hT ⊢
  have fac : factorial n ≤ 2 ^ (L * n) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (factorial_le n) (Nat.pow_le_pow_left (Nat.le_of_lt hL) n)
  have two : 9 ^ M ≤ 2 ^ (T + (L * n + 3 * (2 * n - 9 + M))) := by
    refine Nat.le_trans law ?_
    have e : 8 ^ (2 * n - 9 + M) = 2 ^ (3 * (2 * n - 9 + M)) := by rw [Nat.pow_mul]
    rw [e, Nat.pow_add 2 T, Nat.pow_add 2 (L * n)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ fac)
  have exps : 168 * M ≤ (T + (L * n + 3 * (2 * n - 9 + M))) * 53 := by
    refine (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp ?_
    rw [Nat.pow_mul, Nat.pow_mul 2 _ 53]
    refine Nat.le_trans (Nat.pow_le_pow_left (show 2 ^ 168 ≤ 9 ^ 53 by decide) M) ?_
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left two 53
  refine Nat.le_of_not_lt fun lt => ?_
  have sq : 25 * (X * X) ≤ 4 * (n * n) := by
    have := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 2] at this
    exact this
  have strict : (2650 * L + 17475) * n < 13 * n * n :=
    Nat.mul_lt_mul_of_pos_right small (by omega)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 13] at strict
  omega

/-- The two laws for the bars `0, ..., N-1`. -/
theorem law_numbered (N ℓ n : Nat) (top : Fin N → Nat) (short : ∀ i, top i + 1 ≤ ℓ)
    (every : EveryGraph top n) :
    (6 ≤ n → 9 ^ (n * (n - 1) / 2 - 3 * (n - 3)) ≤ 2 ^ (N * (N - 1) / 2 * ℓ ^ 2) *
      (factorial n * 8 ^ (2 * n - 9 + (n * (n - 1) / 2 - 3 * (n - 3))))) ∧
    (4000 ≤ n → 2 * n ≤ 5 * (N * ℓ)) := by
  have a := rails_law (fins N) mem_fins top ℓ short n
  have b := bars_times_places (fins N) mem_fins top ℓ short n
  rw [fins_length] at a b
  exact ⟨fun h => a h every, fun h => b h every⟩

/-- The three bars of `rails_board` satisfy the assumption of the law, for every `n`. -/
theorem three_bars_every (n : Nat) (pos : 0 < n) :
    EveryGraph (rails n fun _ _ => False).top n :=
  fun G _ _ => ⟨(machine n G).ok, rails_onRails, reading pos oneWay_irr,
    (reading_sharp pos oneWay_irr).exact Step.symm⟩

end

end RailsBoard
