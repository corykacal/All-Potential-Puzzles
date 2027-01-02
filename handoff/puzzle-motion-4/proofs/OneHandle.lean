-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StandIn
import StraightBars
import BranchedTracks
import Unwind
/-!
**One handle and one hidden dial for each piece.**

A puzzle is a list of pieces that do not look at each other. Every move takes each piece from a
state to a state by its own rule. `Pieces` lists, for every piece `p`, its states `F p` and its
passages `E p`. A passage belongs to a move and leads from one state to another. In a permutation
puzzle every move has exactly one passage from every state and exactly one to every state. Moves
that are blocked in some states, and moves with a choice, are covered as well.

`Pieces.machine` has one handle and one dial for each piece. The handle has a base place and a
loop with two further places for every move. Dial `p` has its states and two places on every
passage. All rules are between the handle and one dial. Two dials never have a rule.

* `one_handle`: the machine plays the graph in which every move from every state is a path of
  three edges. Plays, solutions and kinds of plays agree.
* `plays_words`: between two poses with the handle at the base there is a play that shows a given
  sequence of moves exactly when the sequence leads from the one state to the other.
* `rounds_distance`: so the least number of rounds is the distance in the puzzle.
* `kinds_words`: two plays with the same ends and the handle at the base are of the same kind
  exactly when their sequences of moves agree after cancelling moves that are undone at once. Here
  a move must not have a choice.
* `each_alone`: the converse. In any machine with one handle and any number of dials that never
  have a rule with each other, a walk of the handle leads from one pose to another exactly when it
  does so for each dial alone.
-/
namespace Tracks

/-! ### Products of stars -/

section Stars

variable {I : Type} (M : Machine I)

open Classical in
/-- Put part `i` back to `r`. -/
noncomputable def home (i : I) (r : M.At i) (q : ∀ i, M.At i) : ∀ i, M.At i :=
  fun j => if h : j = i then h ▸ r else q j

variable {M}

theorem home_at (i : I) (r : M.At i) (q : ∀ i, M.At i) : home M i r q i = r := by
  simp [home]

theorem home_other {i j : I} (h : j ≠ i) (r : M.At i) (q : ∀ i, M.At i) :
    home M i r q j = q j := by
  simp [home, h]

theorem home_fix {i : I} {r : M.At i} {q : ∀ i, M.At i} (h : q i = r) : home M i r q = q := by
  funext j
  by_cases e : j = i
  · subst e; rw [home_at, h]
  · rw [home_other e]

/-- When every part is either at its root or one step away from it, and only steps to and from the
root exist, then the poses form a set without holes. -/
theorem stars_simple (all : Listing I) (root : ∀ i, M.At i) (K : ∀ i, M.At i → Prop)
    (kroot : ∀ i, K i (root i))
    (star : ∀ i a, K i a → a = root i ∨ M.near i a (root i))
    (only : ∀ i a b, K i a → K i b → M.near i a b → a = root i ∨ b = root i) :
    Simple M.table fun q => ∀ i, K i (q i) := by
  have key : ∀ l : List I,
      Simple M.table fun q => (∀ i, K i (q i)) ∧ ∀ i, i ∉ l → q i = root i := by
    intro l
    induction l with
    | nil =>
      refine Simple.point (t := root) ⟨kroot, fun _ _ => rfl⟩ fun q h => ?_
      funext i
      exact h.2 i (List.not_mem_nil i)
    | cons i l ih =>
      refine Simple.push ih (fun q h => ⟨h.1, fun j n => h.2 j fun m => n (.tail _ m)⟩)
        (home M i (root i)) ?_ ?_ ?_
      · intro q h
        refine ⟨fun j => ?_, fun j n => ?_⟩
        · by_cases e : j = i
          · subst e; rw [home_at]; exact kroot _
          · rw [home_other e]; exact h.1 j
        · by_cases e : j = i
          · subst e; rw [home_at]
          · rw [home_other e]
            refine h.2 j fun m => ?_
            cases m with
            | head => exact e rfl
            | tail _ m => exact n m
      · intro q h
        rcases star i _ (h.1 i) with e | e
        · exact .inl (home_fix e)
        · exact .inr ⟨i, by rw [home_at]; exact e, fun j n => home_other n _ _⟩
      · intro x y hx hy ⟨j, n, rest⟩
        by_cases e : j = i
        · subst e
          left
          constructor
          · funext k
            by_cases f : k = j
            · subst f; rw [home_at, home_at]
            · rw [home_other f, home_other f, rest k f]
          · rcases only j _ _ (hx.1 j) (hy.1 j) n with a | a
            · exact .inl (home_fix a)
            · exact .inr (home_fix a)
        · have same : y i = x i := rest i (Ne.symm e)
          rcases star i _ (hx.1 i) with a | a
          · exact .inr (.inl ⟨home_fix a, home_fix (same.trans a)⟩)
          · right; right
            refine ⟨j, i, e, ⟨n, rest⟩, ⟨?_, fun k f => home_other f _ _⟩,
              ⟨?_, fun k f => home_other f _ _⟩, ?_, ?_⟩
            · rw [home_at, same]; exact a
            · rw [home_at]; exact a
            · rw [home_other e, home_other e]; exact n
            · intro k f
              by_cases g : k = i
              · subst g; rw [home_at, home_at]
              · rw [home_other g, home_other g, rest k f]
  exact (key all.all).congr fun q =>
    ⟨fun h => h.1, fun h => ⟨h, fun i n => absurd (all.complete i) n⟩⟩

end Stars

/-! ### The puzzle -/

/-- Pieces that do not look at each other. A passage `e` of piece `p` belongs to the move
`lab p e` and leads from `tail p e` to `head p e`. Several passages of one move may leave the same
state, and then the player chooses. -/
structure Pieces (P S : Type) where
  F : P → Type
  E : P → Type
  lab : ∀ p, E p → S
  tail : ∀ p, E p → F p
  head : ∀ p, E p → F p

/-- Every move is a partial permutation of the states of every piece: no two of its passages share
a tail or a head. -/
structure Pieces.Sharp {P S : Type} (Z : Pieces P S) : Prop where
  tails : ∀ p {e f}, Z.lab p e = Z.lab p f → Z.tail p e = Z.tail p f → e = f
  heads : ∀ p {e f}, Z.lab p e = Z.lab p f → Z.head p e = Z.head p f → e = f

inductive Handle (S : Type)
  | base
  | one (s : S)
  | two (s : S)

inductive Dial (F E : Type)
  | at (c : F)
  | out (e : E)
  | into (e : E)

/-- The places of the handle: a triangle for every move, all joined at the base. -/
def Handle.near {S : Type} : Handle S → Handle S → Prop
  | .base, .one _ => True
  | .one _, .base => True
  | .base, .two _ => True
  | .two _, .base => True
  | .one s, .two t => s = t
  | .two s, .one t => s = t
  | _, _ => False

section Puzzle

variable {P S : Type} (Z : Pieces P S)

def Pieces.near (p : P) : Dial (Z.F p) (Z.E p) → Dial (Z.F p) (Z.E p) → Prop
  | .at c, .out e => Z.tail p e = c
  | .out e, .at c => Z.tail p e = c
  | .out e, .into f => e = f
  | .into e, .out f => e = f
  | .at c, .into e => Z.head p e = c
  | .into e, .at c => Z.head p e = c
  | _, _ => False

/-- The rule between the handle and a dial. -/
def Pieces.allows (p : P) : Handle S → Dial (Z.F p) (Z.E p) → Prop
  | .base, .at _ => True
  | .base, .out _ => True
  | .base, .into _ => False
  | .one _, .at _ => False
  | .one s, .out e => Z.lab p e = s
  | .one s, .into e => Z.lab p e = s
  | .two _, .at _ => True
  | .two _, .out _ => False
  | .two s, .into e => Z.lab p e = s

/-- The places of the part `i`: `none` is the handle, `some p` is dial `p`. -/
def Pieces.At : Option P → Type
  | none => Handle S
  | some p => Dial (Z.F p) (Z.E p)

/-- **The machine.** Only the handle and single dials have rules. -/
def Pieces.machine : Machine (Option P) where
  At := Z.At
  near i := match i with
    | none => Handle.near
    | some p => Z.near p
  fits i j := match i, j with
    | none, some p => Z.allows p
    | _, _ => fun _ _ => True
  sym i a b := by
    cases i with
    | none => cases a <;> cases b <;> simp [Handle.near] <;> intro h <;> exact h.symm
    | some p => cases a <;> cases b <;> simp [Pieces.near] <;> intro h <;> exact h.symm
  irr i a := by
    cases i with
    | none => cases a <;> simp [Handle.near]
    | some p => cases a <;> simp [Pieces.near]

/-- Two dials never have a rule. -/
theorem dials_apart (p q : P) (a : Z.At (some p)) (b : Z.At (some q)) :
    Z.machine.fits (some p) (some q) a b := trivial

/-! ### The graph of the puzzle with every move drawn as three edges -/

/-- `rest x` is a state. `mid s d` is a move on its way, with the passage of every piece.
`door s x` is the last stop before the state `x`. -/
inductive Spot
  | rest (x : ∀ p, Z.F p)
  | mid (s : S) (d : ∀ p, Option (Z.E p))
  | door (s : S) (x : ∀ p, Z.F p)

variable {Z}

/-- All passages of `d` start at `x`. -/
def Starts (d : ∀ p, Option (Z.E p)) (x : ∀ p, Z.F p) : Prop :=
  ∀ p, ∃ e, d p = some e ∧ Z.tail p e = x p

/-- All passages of `d` end at `x`. -/
def Ends (d : ∀ p, Option (Z.E p)) (x : ∀ p, Z.F p) : Prop :=
  ∀ p, ∃ e, d p = some e ∧ Z.head p e = x p

def Spot.step : Spot Z → Spot Z → Prop
  | .rest x, .mid _ d => Starts d x
  | .mid _ d, .rest x => Starts d x
  | .mid s d, .door t x => s = t ∧ Ends d x
  | .door t x, .mid s d => s = t ∧ Ends d x
  | .door _ x, .rest y => x = y
  | .rest y, .door _ x => x = y
  | _, _ => False

variable (Z) in
/-- The graph of the puzzle. Every move from every state is a path `rest`, `mid`, `door`, `rest`.
There are no squares. -/
def Pieces.graph : Table (Spot Z) where
  ok u := match u with
    | .mid s d => ∀ p, ∃ e, d p = some e ∧ Z.lab p e = s
    | _ => True
  step := Spot.step
  square _ _ _ _ := False
  sym {u v} h := by cases u <;> cases v <;> exact h
  irr {u} h := by cases u <;> exact h
  sides h := h.elim

/-! ### The reading -/

def Dial.back {p : P} : Dial (Z.F p) (Z.E p) → Z.F p
  | .at c => c
  | .out e => Z.tail p e
  | .into e => Z.tail p e

def Dial.front {p : P} : Dial (Z.F p) (Z.E p) → Z.F p
  | .at c => c
  | .out e => Z.head p e
  | .into e => Z.head p e

def Dial.pass {F E : Type} : Dial F E → Option E
  | .at _ => none
  | .out e => some e
  | .into e => some e

/-- What the pose shows when the handle is at `h`. -/
def spot (h : Handle S) (d : ∀ p, Dial (Z.F p) (Z.E p)) : Spot Z :=
  match h with
  | .base => .rest fun p => (d p).back
  | .one s => .mid s fun p => (d p).pass
  | .two s => .door s fun p => (d p).front

variable (Z) in
abbrev Pieces.Pose := ∀ i, Z.At i

def Pieces.Pose.handle (q : Z.Pose) : Handle S := q none
def Pieces.Pose.dial (q : Z.Pose) (p : P) : Dial (Z.F p) (Z.E p) := q (some p)

/-- The reading of a pose. -/
def reading (q : Z.Pose) : Spot Z := spot q.handle q.dial

theorem legal_iff {q : Z.Pose} : Z.machine.table.ok q ↔ ∀ p, Z.allows p q.handle (q.dial p) :=
  ⟨fun h p => h none (some p), fun h i j => by
    cases i with
    | none => cases j with
      | none => trivial
      | some p => exact h p
    | some p => trivial⟩

/-- A pose from a handle place and dial places. -/
def pose (h : Handle S) (d : ∀ p, Dial (Z.F p) (Z.E p)) : Z.Pose
  | none => h
  | some p => d p

theorem pose_ext {q r : Z.Pose} (h : q.handle = r.handle) (k : ∀ p, q.dial p = r.dial p) :
    q = r := by
  funext i
  cases i with
  | none => exact h
  | some p => exact k p

/-- A step of a dial keeps the reading. -/
theorem dial_keeps {q r : Z.Pose} {p : P} (hq : Z.machine.table.ok q) (hr : Z.machine.table.ok r)
    (t : Z.machine.Turn (some p) q r) : reading r = reading q := by
  have hq := legal_iff.1 hq
  have hr := legal_iff.1 hr
  obtain ⟨n, rest⟩ := t
  have h : r.handle = q.handle := rest none (by simp)
  have same : ∀ k, k ≠ p → r.dial k = q.dial k := fun k f => rest (some k) (by simpa using f)
  have n : Z.near p (q.dial p) (r.dial p) := n
  have aq := hq p
  have ar := hr p
  rw [h] at ar
  unfold reading
  rw [h]
  cases eh : q.handle with
  | base =>
    rw [eh] at aq ar
    refine congrArg Spot.rest (funext fun k => ?_)
    by_cases f : k = p
    · subst f
      revert aq ar n
      cases q.dial k <;> cases r.dial k <;> simp [Pieces.allows, Pieces.near, Dial.back] <;>
        intro h <;> simp [h]
    · rw [same k f]
  | one s =>
    rw [eh] at aq ar
    refine congrArg (Spot.mid s) (funext fun k => ?_)
    by_cases f : k = p
    · subst f
      revert aq ar n
      cases q.dial k <;> cases r.dial k <;> simp [Pieces.allows, Pieces.near, Dial.pass] <;>
        intro h <;> simp [h]
    · rw [same k f]
  | two s =>
    rw [eh] at aq ar
    refine congrArg (Spot.door s) (funext fun k => ?_)
    by_cases f : k = p
    · subst f
      revert aq ar n
      cases q.dial k <;> cases r.dial k <;> simp [Pieces.allows, Pieces.near, Dial.front] <;>
        intro h <;> simp [h]
    · rw [same k f]

/-- A step of the handle. Both readings lie on a step of the graph, and the dials are where the
rules want them. -/
theorem handle_moves {q r : Z.Pose} (hq : Z.machine.table.ok q) (hr : Z.machine.table.ok r)
    (t : Z.machine.Turn none q r) : Spot.step (reading q) (reading r) := by
  have hq := legal_iff.1 hq
  have hr := legal_iff.1 hr
  obtain ⟨n, rest⟩ := t
  have same : ∀ p, r.dial p = q.dial p := fun p => rest (some p) (by simp)
  have n : Handle.near q.handle r.handle := n
  have e : r.dial = q.dial := funext same
  unfold reading
  rw [e] at hr ⊢
  cases a : q.handle <;> cases b : r.handle <;> rw [a, b] at n <;> rw [a] at hq <;>
    rw [b] at hr <;> simp [Handle.near] at n
  · intro p
    have h1 := hq p
    have h2 := hr p
    show ∃ e, (q.dial p).pass = some e ∧ Z.tail p e = (q.dial p).back
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.pass, Dial.back]
  · refine (funext fun p => ?_ : (fun p => (q.dial p).front) = fun p => (q.dial p).back)
    have h1 := hq p
    have h2 := hr p
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.front, Dial.back]
  · intro p
    have h1 := hq p
    have h2 := hr p
    show ∃ e, (q.dial p).pass = some e ∧ Z.tail p e = (q.dial p).back
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.pass, Dial.back]
  · refine ⟨n, fun p => ?_⟩
    have h1 := hq p
    have h2 := hr p
    show ∃ e, (q.dial p).pass = some e ∧ Z.head p e = (q.dial p).front
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.pass, Dial.front]
  · refine (funext fun p => ?_ : (fun p => (q.dial p).front) = fun p => (q.dial p).back)
    have h1 := hq p
    have h2 := hr p
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.front, Dial.back]
  · refine ⟨n.symm, fun p => ?_⟩
    have h1 := hq p
    have h2 := hr p
    show ∃ e, (q.dial p).pass = some e ∧ Z.head p e = (q.dial p).front
    revert h1 h2
    cases q.dial p <;> simp [Pieces.allows, Dial.pass, Dial.front]

theorem reading_ok {q : Z.Pose} (h : Z.machine.table.ok q) : Z.graph.ok (reading q) := by
  have h := legal_iff.1 h
  unfold reading
  cases a : q.handle with
  | base => trivial
  | two s => trivial
  | one s =>
    rw [a] at h
    intro p
    have h1 := h p
    show ∃ e, (q.dial p).pass = some e ∧ Z.lab p e = s
    revert h1
    cases q.dial p <;> simp [Pieces.allows, Dial.pass]

/-! ### The poses over one spot -/

/-- The handle place of a spot. -/
def Spot.place : Spot Z → Handle S
  | .rest _ => .base
  | .mid s _ => .one s
  | .door s _ => .two s

/-- The central place of dial `p` over a spot. -/
def Spot.center (p : P) (v : Z.F p) : Spot Z → Dial (Z.F p) (Z.E p)
  | .rest x => .at (x p)
  | .door _ x => .at (x p)
  | .mid _ d => match d p with
    | some e => .out e
    | none => .at v

/-- The places of dial `p` over a spot. -/
def Spot.near (p : P) : Spot Z → Dial (Z.F p) (Z.E p) → Prop
  | .rest x, .at c => c = x p
  | .rest x, .out e => Z.tail p e = x p
  | .rest _, .into _ => False
  | .mid _ _, .at _ => False
  | .mid _ d, .out e => d p = some e
  | .mid _ d, .into e => d p = some e
  | .door _ x, .at c => c = x p
  | .door _ _, .out _ => False
  | .door s x, .into e => Z.lab p e = s ∧ Z.head p e = x p

theorem near_spot (h : Handle S) (d : ∀ p, Dial (Z.F p) (Z.E p)) (p : P)
    (a : Z.allows p h (d p)) : (spot h d).near p (d p) := by
  cases h with
  | base =>
    have : ∀ (b : Dial (Z.F p) (Z.E p)) (x : ∀ p, Z.F p), Z.allows p (.base : Handle S) b →
        x p = b.back → (Spot.rest x).near p b := by
      intro b x
      cases b <;> simp [Pieces.allows, Spot.near, Dial.back] <;> intro h <;> exact h.symm
    exact this _ _ a rfl
  | one s =>
    have : ∀ (b : Dial (Z.F p) (Z.E p)) (x : ∀ p, Option (Z.E p)), Z.allows p (.one s) b →
        x p = b.pass → (Spot.mid s x).near p b := by
      intro b x
      cases b <;> simp [Pieces.allows, Spot.near, Dial.pass]
    exact this _ _ a rfl
  | two s =>
    have : ∀ (b : Dial (Z.F p) (Z.E p)) (x : ∀ p, Z.F p), Z.allows p (.two s) b →
        x p = b.front → (Spot.door s x).near p b := by
      intro b x
      cases b <;> simp [Pieces.allows, Spot.near, Dial.front]
      · intro h; exact h.symm
      · intro h k; exact ⟨h, k.symm⟩
    exact this _ _ a rfl

theorem over_iff {u : Spot Z} (hu : Z.graph.ok u) {q : Z.Pose} :
    Over Z.machine.table reading u q ↔ q.handle = u.place ∧ ∀ p, u.near p (q.dial p) := by
  unfold Over
  rw [legal_iff]
  constructor
  · rintro ⟨h, e⟩
    subst e
    refine ⟨?_, fun p => near_spot _ _ p (h p)⟩
    unfold reading
    cases q.handle <;> rfl
  · rintro ⟨h, k⟩
    unfold reading
    rw [h]
    cases u with
    | rest x =>
      refine ⟨fun p => ?_, congrArg Spot.rest (funext fun p => ?_)⟩ <;> have h1 := k p <;>
        revert h1 <;> cases q.dial p <;> simp [Spot.near, Spot.place, Pieces.allows, Dial.back]
    | mid s d =>
      refine ⟨fun p => ?_, congrArg (Spot.mid s) (funext fun p => ?_)⟩ <;> have h1 := k p <;>
        obtain ⟨e, h2, h3⟩ := hu p <;>
        revert h1 <;> cases q.dial p <;>
        simp [Spot.near, Spot.place, Pieces.allows, Dial.pass, h2] <;>
        intro h <;> first | (subst h; exact h3) | exact h | exact h.symm
    | door s x =>
      refine ⟨fun p => ?_, congrArg (Spot.door s) (funext fun p => ?_)⟩ <;> have h1 := k p <;>
        revert h1 <;> cases q.dial p <;>
        simp [Spot.near, Spot.place, Pieces.allows, Dial.front] <;> intro h1 _ <;> exact h1

/-- The poses over one spot form a set without holes. -/
theorem fiber_simple (all : Listing P) {u : Spot Z} (hu : Z.graph.ok u) :
    Simple Z.machine.table (Over Z.machine.table reading u) := by
  have parts : Listing (Option P) :=
    ⟨none :: all.all.map some, List.nodup_cons.2 ⟨by simp, nodup_map (by simp) all.nodup⟩,
      fun i => by cases i with
        | none => exact .head _
        | some p => exact .tail _ (List.mem_map.2 ⟨p, all.complete p, rfl⟩)⟩
  have ex : ∃ c : ∀ p, Dial (Z.F p) (Z.E p), ∀ p, u.near p (c p) ∧
      (∀ a, u.near p a → a = c p ∨ Z.near p a (c p)) ∧
      ∀ a b, u.near p a → u.near p b → Z.near p a b → a = c p ∨ b = c p := by
    suffices h : ∀ p, ∃ c : Dial (Z.F p) (Z.E p), u.near p c ∧
      (∀ a, u.near p a → a = c ∨ Z.near p a c) ∧
      ∀ a b, u.near p a → u.near p b → Z.near p a b → a = c ∨ b = c from
      ⟨fun p => Classical.choose (h p), fun p => Classical.choose_spec (h p)⟩
    intro p
    cases u with
    | rest x =>
      refine ⟨.at (x p), rfl, fun a => ?_, fun a b => ?_⟩
      · cases a <;> simp [Spot.near, Pieces.near]
      · cases a <;> cases b <;> simp [Spot.near, Pieces.near] <;> intro h1 h2 <;> simp [h1, h2]
    | mid s d =>
      obtain ⟨e, h2, _⟩ := hu p
      refine ⟨.out e, h2, fun a => ?_, fun a b => ?_⟩
      · cases a <;> simp [Spot.near, Pieces.near, h2] <;> intro h <;> exact h.symm
      · cases a <;> cases b <;> simp [Spot.near, Pieces.near, h2]
        · intro h1 _ _; exact h1.symm
        · intro _ h1 _; exact h1.symm
    | door s x =>
      refine ⟨.at (x p), rfl, fun a => ?_, fun a b => ?_⟩
      · cases a <;> simp [Spot.near, Pieces.near]
      · cases a <;> cases b <;> simp [Spot.near, Pieces.near]
        · intro h _ _ _; exact h
        · intro _ _ h _; exact h
  obtain ⟨c, hc⟩ := ex
  let K : ∀ i, Z.machine.At i → Prop := fun i => match i with
    | none => fun h => h = u.place
    | some p => u.near p
  have all_iff : ∀ q : Z.Pose, (∀ i, K i (q i)) ↔
      (q.handle = u.place ∧ ∀ p, u.near p (q.dial p)) := fun q =>
    ⟨fun h => ⟨h none, fun p => h (some p)⟩, fun h i => by
      cases i with
      | none => exact h.1
      | some p => exact h.2 p⟩
  refine (stars_simple (M := Z.machine) parts (pose u.place c) K ?_ ?_ ?_).congr fun q =>
    (all_iff q).trans (over_iff hu).symm
  · intro i
    cases i with
    | none => rfl
    | some p => exact (hc p).1
  · intro i a h
    cases i with
    | none => exact .inl h
    | some p => exact (hc p).2.1 a h
  · intro i a b h k n
    cases i with
    | none => exact .inl h
    | some p => exact (hc p).2.2 a b h k n

/-! ### Crossings -/

/-- The place of dial `p` while the handle passes from the spot `u` to the spot `v`. -/
def Gate (p : P) : Spot Z → Spot Z → Dial (Z.F p) (Z.E p) → Prop
  | .rest _, .mid _ d, a => ∃ e, d p = some e ∧ a = .out e
  | .mid _ d, .rest _, a => ∃ e, d p = some e ∧ a = .out e
  | .mid _ d, .door _ _, a => ∃ e, d p = some e ∧ a = .into e
  | .door _ _, .mid _ d, a => ∃ e, d p = some e ∧ a = .into e
  | .door _ x, .rest _, a => a = .at (x p)
  | .rest _, .door _ x, a => a = .at (x p)
  | _, _, _ => False

theorem Gate.one {p : P} {u v : Spot Z} {a b : Dial (Z.F p) (Z.E p)} (h : Gate p u v a)
    (k : Gate p u v b) : a = b := by
  cases u <;> cases v <;> simp only [Gate] at h k <;> first
    | (obtain ⟨e, h1, h2⟩ := h
       obtain ⟨f, k1, k2⟩ := k
       rw [h1] at k1
       cases k1
       rw [h2, k2])
    | rw [h, k]

/-- At a crossing every dial stands at its gate. -/
theorem gate_of {u v : Spot Z} {p : P} (m : Spot.step u v) (hu : Z.graph.ok u)
    (hv : Z.graph.ok v) {a : Dial (Z.F p) (Z.E p)} : (u.near p a ∧ v.near p a) ↔ Gate p u v a := by
  cases u <;> cases v <;> simp only [Spot.step] at m <;>
    cases a <;> simp [Spot.near, Gate]
  case rest.mid.out x s d e =>
    intro h
    obtain ⟨f, h1, h2⟩ := m p
    rw [h1] at h; cases h; exact h2
  case mid.rest.out s d x e =>
    intro h
    obtain ⟨f, h1, h2⟩ := m p
    rw [h1] at h; cases h; exact h2
  case mid.door.into s d t x e =>
    intro h
    obtain ⟨f, h1, h2⟩ := m.2 p
    obtain ⟨g, h3, h4⟩ := hu p
    rw [h1] at h h3; cases h; cases h3; exact ⟨h4.trans m.1, h2⟩
  case door.mid.into t x s d e =>
    intro h
    obtain ⟨f, h1, h2⟩ := m.2 p
    obtain ⟨g, h3, h4⟩ := hv p
    rw [h1] at h h3; cases h; cases h3; exact ⟨h4.trans m.1, h2⟩
  case door.rest.at s x y c => intro h; rw [h, m]
  case rest.door.at y s x c => intro h; rw [h, m]

theorem gate_some {u v : Spot Z} (m : Spot.step u v) (p : P) : ∃ a, Gate p u v a := by
  cases u <;> cases v <;> simp only [Spot.step] at m
  · obtain ⟨e, h, _⟩ := m p; exact ⟨_, e, h, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨e, h, _⟩ := m p; exact ⟨_, e, h, rfl⟩
  · obtain ⟨e, h, _⟩ := m.2 p; exact ⟨_, e, h, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨e, h, _⟩ := m.2 p; exact ⟨_, e, h, rfl⟩

theorem place_near {u v : Spot Z} (m : Spot.step u v) : Handle.near u.place v.place := by
  cases u <;> cases v <;> simp only [Spot.step] at m <;> simp [Spot.place, Handle.near]
  · exact m.1
  · exact m.1.symm

/-- A crossing is a step of the handle with every dial at its gate. -/
theorem cross_shape {u v : Spot Z} (m : Spot.step u v) {q r : Z.Pose}
    (c : Cross Z.machine.table reading u v q r) :
    q.handle = u.place ∧ r.handle = v.place ∧ ∀ p, Gate p u v (q.dial p) ∧ r.dial p = q.dial p := by
  have hu : Z.graph.ok u := by have := reading_ok c.start.1; rwa [c.start.2] at this
  have hv : Z.graph.ok v := by have := reading_ok c.stop.1; rwa [c.stop.2] at this
  have a := (over_iff hu).1 c.start
  have b := (over_iff hv).1 c.stop
  obtain ⟨i, t⟩ := c.step
  cases i with
  | some p =>
    have e := dial_keeps c.start.1 c.stop.1 t
    rw [c.start.2, c.stop.2] at e
    subst e
    exact absurd m Z.graph.irr
  | none =>
    have same : ∀ p, r.dial p = q.dial p := fun p => t.2 (some p) (by simp)
    exact ⟨a.1, b.1, fun p => ⟨(gate_of m hu hv).1 ⟨a.2 p, same p ▸ b.2 p⟩, same p⟩⟩

theorem tight (all : Listing P) : Tight Z.machine.table Z.graph reading where
  fit := reading_ok
  move {q r} hq hr := by
    rintro ⟨i, t⟩
    cases i with
    | none => exact .inr (handle_moves hq hr t)
    | some p => exact .inl (dial_keeps hq hr t)
  down {x y z u} hx hy hz hu := by
    rintro ⟨i, j, ne, a, b, c, d⟩
    cases i with
    | some p => exact .inl ⟨dial_keeps hx hy a, (dial_keeps hu hz d).symm⟩
    | none =>
      cases j with
      | none => exact absurd rfl ne
      | some p => exact .inr (.inl ⟨dial_keeps hy hz b, dial_keeps hx hu c⟩)
  fiber u hu := fiber_simple all hu
  edge {u v} hu hv m := by
    let g : ∀ p, Dial (Z.F p) (Z.E p) := fun p => Classical.choose (gate_some m p)
    have hg : ∀ p, Gate p u v (g p) := fun p => Classical.choose_spec (gate_some m p)
    refine ⟨pose u.place g, pose v.place g,
      (over_iff hu).2 ⟨rfl, fun p => ((gate_of m hu hv).2 (hg p)).1⟩,
      (over_iff hv).2 ⟨rfl, fun p => ((gate_of m hu hv).2 (hg p)).2⟩,
      none, place_near m, fun i ne => ?_⟩
    cases i with
    | none => exact absurd rfl ne
    | some p => rfl
  ladder {u v q r q' r'} m c c' := by
    obtain ⟨a1, a2, a3⟩ := cross_shape m c
    obtain ⟨b1, b2, b3⟩ := cross_shape m c'
    have e : q = q' := pose_ext (a1.trans b1.symm) fun p => (a3 p).1.one (b3 p).1
    have e' : r = r' := pose_ext (a2.trans b2.symm) fun p => by
      rw [(a3 p).2, (b3 p).2, (a3 p).1.one (b3 p).1]
    subst e
    subst e'
    exact Ladder.refl c
  up _ _ _ _ h := h.elim

/-- **One handle plays every puzzle of independent pieces.** The machine with one handle and one
dial for each piece has the same plays, the same solutions and the same kinds of plays as the
graph of the puzzle. -/
theorem one_handle (all : Listing P) : Same Z.machine.table Z.graph reading := (tight all).same

/-! ### Sequences of moves -/

/-- The move `s` leads from the state `x` to the state `y`: every piece takes its own passage. -/
def Goes (s : S) (x y : ∀ p, Z.F p) : Prop :=
  ∀ p, ∃ e, Z.lab p e = s ∧ Z.tail p e = x p ∧ Z.head p e = y p

/-- A move, or a move undone when the sign is `false`. -/
def Turns' (a : S × Bool) (x y : ∀ p, Z.F p) : Prop :=
  match a with
  | (s, true) => Goes s x y
  | (s, false) => Goes s y x

/-- A sequence of moves and undone moves leads from one state to another in the puzzle. -/
inductive Solves : (∀ p, Z.F p) → List (S × Bool) → (∀ p, Z.F p) → Prop
  | stop (x) : Solves x [] x
  | move {x y z a w} : Turns' a x y → Solves y w z → Solves x (a :: w) z

/-- The sign that the handle gives when it passes the middle of a loop. -/
def mark : Spot Z → Spot Z → Option (S × Bool)
  | .mid s _, .door _ _ => some (s, true)
  | .door s _, .mid _ _ => some (s, false)
  | _, _ => none

/-- The sequence of rounds that a walk shows, each with its direction. -/
def word : Spot Z → List (Spot Z) → List (S × Bool)
  | _, [] => []
  | u, v :: b => match mark u v with
    | some l => l :: word v b
    | none => word v b

theorem passages {s : S} {x y : ∀ p, Z.F p} (h : Goes s x y) : ∃ d : ∀ p, Option (Z.E p),
    (Z.graph.ok (.mid s d)) ∧ Starts d x ∧ Ends d y :=
  ⟨fun p => some (Classical.choose (h p)),
    fun p => ⟨_, rfl, (Classical.choose_spec (h p)).1⟩,
    fun p => ⟨_, rfl, (Classical.choose_spec (h p)).2.1⟩,
    fun p => ⟨_, rfl, (Classical.choose_spec (h p)).2.2⟩⟩

theorem goes_of {s : S} {d : ∀ p, Option (Z.E p)} {x y : ∀ p, Z.F p}
    (o : Z.graph.ok (.mid s d)) (h : Starts d x) (k : Ends d y) : Goes s x y := fun p => by
  obtain ⟨e, h1, h2⟩ := o p
  obtain ⟨f, h3, h4⟩ := h p
  obtain ⟨g, h5, h6⟩ := k p
  rw [h1] at h3 h5; cases h3; cases h5
  exact ⟨e, h2, h4, h6⟩

theorem starts_one (D : Z.Sharp) {s : S} {d d' : ∀ p, Option (Z.E p)} {x : ∀ p, Z.F p}
    (o : Z.graph.ok (.mid s d)) (o' : Z.graph.ok (.mid s d')) (h : Starts d x)
    (h' : Starts d' x) : d = d' := funext fun p => by
  obtain ⟨e, h1, h2⟩ := o p
  obtain ⟨f, h3, h4⟩ := h p
  obtain ⟨e', k1, k2⟩ := o' p
  obtain ⟨f', k3, k4⟩ := h' p
  rw [h1] at h3; cases h3
  rw [k1] at k3; cases k3
  rw [h1, k1, D.tails p (h2.trans k2.symm) (h4.trans k4.symm)]

theorem ends_one (D : Z.Sharp) {s : S} {d d' : ∀ p, Option (Z.E p)} {x : ∀ p, Z.F p}
    (o : Z.graph.ok (.mid s d)) (o' : Z.graph.ok (.mid s d')) (h : Ends d x)
    (h' : Ends d' x) : d = d' := funext fun p => by
  obtain ⟨e, h1, h2⟩ := o p
  obtain ⟨f, h3, h4⟩ := h p
  obtain ⟨e', k1, k2⟩ := o' p
  obtain ⟨f', k3, k4⟩ := h' p
  rw [h1] at h3; cases h3
  rw [k1] at k3; cases k3
  rw [h1, k1, D.heads p (h2.trans k2.symm) (h4.trans k4.symm)]

theorem start_one {d : ∀ p, Option (Z.E p)} {x y : ∀ p, Z.F p} (h : Starts d x)
    (k : Starts d y) : x = y := funext fun p => by
  obtain ⟨e, h1, h2⟩ := h p
  obtain ⟨f, k1, k2⟩ := k p
  rw [h1] at k1; cases k1; exact h2.symm.trans k2

theorem end_one {d : ∀ p, Option (Z.E p)} {x y : ∀ p, Z.F p} (h : Ends d x)
    (k : Ends d y) : x = y := funext fun p => by
  obtain ⟨e, h1, h2⟩ := h p
  obtain ⟨f, k1, k2⟩ := k p
  rw [h1] at k1; cases k1; exact h2.symm.trans k2

theorem tails_of {s : S} {d : ∀ p, Option (Z.E p)} (o : Z.graph.ok (.mid s d)) :
    ∃ x, Starts d x :=
  ⟨fun p => Z.tail p (Classical.choose (o p)),
    fun p => ⟨_, (Classical.choose_spec (o p)).1, rfl⟩⟩

/-- The walk that plays a sequence straight, three steps for every move. -/
inductive Canon : (∀ p, Z.F p) → List (S × Bool) → List (Spot Z) → (∀ p, Z.F p) → Prop
  | stop (x) : Canon x [] [] x
  | go {x y z s d w c} : Z.graph.ok (.mid s d) → Starts d x → Ends d y → Canon y w c z →
      Canon x ((s, true) :: w) (.mid s d :: .door s y :: .rest y :: c) z
  | undo {x y z s d w c} : Z.graph.ok (.mid s d) → Ends d x → Starts d y → Canon y w c z →
      Canon x ((s, false) :: w) (.door s x :: .mid s d :: .rest y :: c) z

theorem Canon.walk {x y : ∀ p, Z.F p} {w : List (S × Bool)} {c : List (Spot Z)}
    (h : Canon x w c y) : Walk Z.graph (.rest x) c (.rest y) ∧ word (.rest x) c = w := by
  induction h with
  | stop x => exact ⟨.stop trivial, rfl⟩
  | go o h k _ ih =>
    exact ⟨.move trivial h (.move o ⟨rfl, k⟩ (.move trivial rfl ih.1)),
      by simp only [word, mark, ih.2]⟩
  | undo o h k _ ih =>
    exact ⟨.move trivial rfl (.move trivial ⟨rfl, h⟩ (.move o k ih.1)),
      by simp only [word, mark, ih.2]⟩

theorem Solves.canon {x y : ∀ p, Z.F p} {w : List (S × Bool)} (h : Solves x w y) :
    ∃ c, Canon x w c y := by
  induction h with
  | stop x => exact ⟨_, .stop x⟩
  | @move x y z a w t _ ih =>
    obtain ⟨c, ih⟩ := ih
    obtain ⟨s, b⟩ := a
    cases b with
    | true =>
      obtain ⟨d, o, h, k⟩ := passages (show Goes s x y from t)
      exact ⟨_, .go o h k ih⟩
    | false =>
      obtain ⟨d, o, h, k⟩ := passages (show Goes s y x from t)
      exact ⟨_, .undo o k h ih⟩

theorem Canon.solves {x y : ∀ p, Z.F p} {w : List (S × Bool)} {c : List (Spot Z)}
    (h : Canon x w c y) : Solves x w y := by
  induction h with
  | stop x => exact .stop x
  | go o h k _ ih => exact .move (a := (_, true)) (goes_of o h k) ih
  | undo o h k _ ih => exact .move (a := (_, false)) (goes_of o k h) ih

theorem Canon.one (D : Z.Sharp) {x y : ∀ p, Z.F p} {w : List (S × Bool)} {c : List (Spot Z)}
    (h : Canon x w c y) : ∀ {c' y'}, Canon x w c' y' → c = c' := by
  induction h with
  | stop x => intro c' y' k; cases k; rfl
  | go o h1 h2 _ ih =>
    intro c' y' k
    cases k with
    | go o' k1 k2 k =>
      cases starts_one D o o' h1 k1
      cases end_one h2 k2
      rw [ih k]
  | undo o h1 h2 _ ih =>
    intro c' y' k
    cases k with
    | undo o' k1 k2 k =>
      cases ends_one D o o' h1 k1
      cases start_one h2 k2
      rw [ih k]

/-- The state behind a spot: on a passage it is the state where the passage starts. -/
def Foot : Spot Z → (∀ p, Z.F p) → Prop
  | .rest y, x => y = x
  | .door _ y, x => y = x
  | .mid _ d, x => Starts d x

/-- The way from the state behind a spot to the spot. -/
def near : Spot Z → List (Spot Z)
  | .rest _ => []
  | .door s y => [.door s y]
  | .mid s d => [.mid s d]

/-- Every walk that ends at a state is straightened without changing what it shows. -/
theorem straighten : ∀ {b : List (Spot Z)} {u : Spot Z} {x z : ∀ p, Z.F p},
    Walk Z.graph u b (.rest z) → Foot u x →
    ∃ c, Canon x (word u b) c z ∧ Deform Z.graph (.rest x) (near u ++ b) c
  | [], u, x, z, h, f => by
    cases h
    cases (show z = x from f)
    exact ⟨[], .stop _, .refl _ _⟩
  | v :: b, u, x, z, h, f => by
    cases h with
    | move ou m h =>
      have m : Spot.step u v := m
      have ov := h.first
      cases u with
      | rest y =>
        cases (show y = x from f)
        cases v with
        | rest y' => exact m.elim
        | mid s d =>
          have := straighten h (show Foot (.mid s d) x from m)
          exact this
        | door s y' =>
          cases (show y' = x from m)
          have := straighten h (show Foot (.door s x) x from rfl)
          exact this
      | mid s d =>
        have f : Starts d x := f
        cases v with
        | mid _ _ => exact m.elim
        | rest y' =>
          cases start_one f (show Starts d y' from m)
          obtain ⟨c, h1, h2⟩ := straighten h (show Foot (.rest x) x from rfl)
          have l : Spot.step (.rest x : Spot Z) (.mid s d) := f
          exact ⟨c, h1, .trans (.back b ou l) h2⟩
        | door t y' =>
          obtain ⟨e, k⟩ := m
          subst e
          obtain ⟨c, h1, h2⟩ := straighten h (show Foot (.door s y') y' from rfl)
          have l1 : Spot.step (.rest x : Spot Z) (.mid s d) := f
          have l2 : Spot.step (.mid s d : Spot Z) (.door s y') := ⟨rfl, k⟩
          have l : Spot.step (.door s y' : Spot Z) (.rest y') := rfl
          have o : Z.graph.ok (.rest y') := trivial
          have o' : Z.graph.ok (.door s y') := trivial
          exact ⟨_, .go ou f k h1, .cons ou l1 (.cons o' l2
            (.trans (.symm (.back b o l)) (.cons o l h2)))⟩
      | door t y =>
        cases (show y = x from f)
        have l1 : Spot.step (.rest x : Spot Z) (.door t x) := rfl
        have o1 : Z.graph.ok (.door t x) := trivial
        cases v with
        | door _ _ => exact m.elim
        | rest y' =>
          cases (show x = y' from m)
          obtain ⟨c, h1, h2⟩ := straighten h (show Foot (.rest x) x from rfl)
          exact ⟨c, h1, .trans (.back b o1 l1) h2⟩
        | mid s d =>
          obtain ⟨e, k⟩ := m
          subst e
          obtain ⟨x', g⟩ := tails_of ov
          obtain ⟨c, h1, h2⟩ := straighten h (show Foot (.mid s d) x' from g)
          have l2 : Spot.step (.door s x : Spot Z) (.mid s d) := ⟨rfl, k⟩
          have l : Spot.step (.mid s d : Spot Z) (.rest x') := g
          have o : Z.graph.ok (.rest x') := trivial
          exact ⟨_, .undo ov k g h1, .cons o1 l1 (.cons ov l2
            (.trans (.symm (.back b o l)) (.cons o l h2)))⟩

/-- No two letters can be exchanged. -/
def never (_ _ : S) : Prop := False

instance : DecidableRel (never (S := S)) := fun _ _ => .isFalse id

theorem never_indep : Unwind.Indep (never (S := S)) := ⟨fun h => h, fun _ h => h⟩

theorem never_swap {u v : List (S × Bool)} (h : Unwind.Swap (Unwind.free never) u v) : u = v := by
  induction h with
  | refl w => rfl
  | head a _ ih => rw [ih]
  | swap w h => exact (h : False).elim
  | trans _ _ h k => exact h.trans k

/-- Moves that are undone at once can be taken out of a straight walk. -/
theorem Canon.reduce [DecidableEq S] (D : Z.Sharp) {x y : ∀ p, Z.F p} {w : List (S × Bool)}
    {c : List (Spot Z)} (h : Canon x w c y) :
    ∃ c', Canon x (Unwind.unwind never w) c' y ∧ Deform Z.graph (.rest x) c c' := by
  induction h with
  | stop x => exact ⟨[], .stop x, .refl _ _⟩
  | @go x y z s d w c o h1 h2 _ ih =>
    obtain ⟨c', k, e⟩ := ih
    have l1 : Spot.step (.rest x : Spot Z) (.mid s d) := h1
    have l2 : Spot.step (.mid s d : Spot Z) (.door s y) := ⟨rfl, h2⟩
    have l3 : Spot.step (.door s y : Spot Z) (.rest y) := rfl
    have long : Deform Z.graph (.rest x) (.mid s d :: .door s y :: .rest y :: c)
        (.mid s d :: .door s y :: .rest y :: c') :=
      .cons o l1 (.cons trivial l2 (.cons trivial l3 e))
    rw [Unwind.unwind_cons]
    cases t : Unwind.pull (Unwind.free never) (Unwind.inv (s, true)) (Unwind.unwind never w) with
    | none => rw [Unwind.push_none t]; exact ⟨_, .go o h1 h2 k, long⟩
    | some v =>
      rw [Unwind.push_some t]
      have t := never_swap (Unwind.pull_swap (Unwind.free_indep never_indep) t)
      rw [t] at k
      cases k with
      | undo o' k1 k2 k =>
        cases ends_one D o o' h2 k1
        cases start_one h1 k2
        exact ⟨_, k, long.trans (.trans (.cons o l1 (.cons trivial l2 (.back _ trivial l3)))
          (.trans (.cons o l1 (.back _ trivial l2)) (.back _ o l1)))⟩
  | @undo x y z s d w c o h1 h2 _ ih =>
    obtain ⟨c', k, e⟩ := ih
    have l1 : Spot.step (.rest x : Spot Z) (.door s x) := rfl
    have l2 : Spot.step (.door s x : Spot Z) (.mid s d) := ⟨rfl, h1⟩
    have l3 : Spot.step (.mid s d : Spot Z) (.rest y) := h2
    have long : Deform Z.graph (.rest x) (.door s x :: .mid s d :: .rest y :: c)
        (.door s x :: .mid s d :: .rest y :: c') :=
      .cons trivial l1 (.cons o l2 (.cons trivial l3 e))
    rw [Unwind.unwind_cons]
    cases t : Unwind.pull (Unwind.free never) (Unwind.inv (s, false)) (Unwind.unwind never w) with
    | none => rw [Unwind.push_none t]; exact ⟨_, .undo o h1 h2 k, long⟩
    | some v =>
      rw [Unwind.push_some t]
      have t := never_swap (Unwind.pull_swap (Unwind.free_indep never_indep) t)
      rw [t] at k
      cases k with
      | go o' k1 k2 k =>
        cases starts_one D o o' h2 k1
        cases end_one h1 k2
        exact ⟨_, k, long.trans (.trans (.cons trivial l1 (.cons o l2 (.back _ trivial l3)))
          (.trans (.cons trivial l1 (.back _ o l2)) (.back _ trivial l1)))⟩

/-- Deforming a walk changes the sequence only by moves that are undone at once. -/
theorem deform_word {u : Spot Z} {b c : List (Spot Z)} (h : Deform Z.graph u b c) :
    Unwind.Same never (word u b) (word u c) := by
  induction h with
  | refl _ _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | @cons u v _ _ _ _ _ ih =>
    simp only [word]
    cases mark u v with
    | none => exact ih
    | some l => exact .head l ih
  | @back u v a _ m =>
    have m : Spot.step u v := m
    cases u <;> cases v <;> simp only [Spot.step] at m <;> simp only [word, mark] <;>
      first
      | exact .refl _
      | (obtain ⟨e, _⟩ := m; subst e; exact .cancel _ _)
  | square _ q => exact q.elim

/-! ### The theorem in terms of sequences of moves -/

section Words

variable (all : Listing P) {q r : Z.Pose} {x y : ∀ p, Z.F p}
include all

/-- **The plays of the machine are the sequences of moves.** Between two poses with the handle at
the base there is a play whose rounds are `w` exactly when `w` leads from the one state to the
other. -/
theorem plays_words (hq : Z.machine.table.ok q) (hr : Z.machine.table.ok r)
    (ex : reading q = .rest x) (ey : reading r = .rest y) (w : List (S × Bool)) :
    (∃ a, Walk Z.machine.table q a r ∧ word (.rest x) (seen reading q a) = w) ↔
      Solves x w y := by
  constructor
  · rintro ⟨a, h, e⟩
    have k := (one_handle all).play h
    rw [ex, ey] at k
    obtain ⟨c, h1, _⟩ := straighten k rfl
    rw [e] at h1
    exact h1.solves
  · intro h
    obtain ⟨c, h⟩ := h.canon
    obtain ⟨k, e⟩ := h.walk
    rw [← ex, ← ey] at k
    obtain ⟨a, h1, h2⟩ := (one_handle all).lift hq hr k
    exact ⟨a, h1, by rw [h2, e]⟩

/-- **Rounds are moves.** There is a play with `k` rounds exactly when `k` moves suffice, so the
least number of rounds is the distance in the puzzle. -/
theorem rounds_distance (hq : Z.machine.table.ok q) (hr : Z.machine.table.ok r)
    (ex : reading q = .rest x) (ey : reading r = .rest y) (k : Nat) :
    (∃ a, Walk Z.machine.table q a r ∧ (word (.rest x) (seen reading q a)).length = k) ↔
      ∃ w, Solves x w y ∧ w.length = k := by
  constructor
  · rintro ⟨a, h, e⟩
    exact ⟨_, (plays_words all hq hr ex ey _).1 ⟨a, h, rfl⟩, e⟩
  · rintro ⟨w, h, e⟩
    obtain ⟨a, h1, h2⟩ := (plays_words all hq hr ex ey w).2 h
    exact ⟨a, h1, by rw [h2, e]⟩

/-- **The loops.** Two plays with the same ends, with the handle at the base, are of the same kind
exactly when their sequences of rounds agree after rounds that are undone at once are cancelled or
put in. -/
theorem kinds_words (D : Z.Sharp) (ex : reading q = .rest x) (ey : reading r = .rest y)
    {a b : List Z.Pose} (ha : Walk Z.machine.table q a r) (hb : Walk Z.machine.table q b r) :
    Deform Z.machine.table q a b ↔ Unwind.Same never (word (.rest x) (seen reading q a))
      (word (.rest x) (seen reading q b)) := by
  letI : DecidableEq S := fun _ _ => Classical.propDecidable _
  rw [(one_handle all).loops ha hb, ex]
  refine ⟨deform_word, fun h => ?_⟩
  have ka := (one_handle all).play ha
  have kb := (one_handle all).play hb
  rw [ex, ey] at ka kb
  obtain ⟨c, h1, h2⟩ := straighten ka (show Foot (.rest x) x from rfl)
  obtain ⟨d, k1, k2⟩ := straighten kb (show Foot (.rest x) x from rfl)
  obtain ⟨c', h3, h4⟩ := h1.reduce D
  obtain ⟨d', k3, k4⟩ := k1.reduce D
  rw [never_swap (Unwind.unwind_congr never_indep h)] at h3
  cases h3.one D k3
  exact (h2.trans h4).trans (k2.trans k4).symm

end Words

end Puzzle

/-! ### The converse: dials that never have a rule with each other act one by one -/

section Converse

variable {P : Type} (M : Machine (Option P))

/-- The part `none` is a handle: every rule is about the handle alone, one dial alone, or the
handle and one dial. -/
def Satellites : Prop :=
  ∀ (p q : P) (a : M.At (some p)) (b : M.At (some q)), p ≠ q → M.fits (some p) (some q) a b

/-- Dial `p` at `a` is allowed while the handle is at `v`. -/
def Goes.with (p : P) (v : M.At none) (a : M.At (some p)) : Prop :=
  M.fits none (some p) v a ∧ M.fits (some p) none a v ∧ M.fits (some p) (some p) a a ∧
    M.fits none none v v

/-- The handle with dial `p` alone. The handle walks through the places `h`, and the dial goes
from `a` to `c`. -/
inductive Alone (p : P) : M.At none → M.At (some p) → List (M.At none) → M.At (some p) → Prop
  | stop {v a} : Goes.with M p v a → Alone p v a [] a
  | turn {v a b h c} : Goes.with M p v a → M.near (some p) a b → Alone p v b h c →
      Alone p v a h c
  | pass {v w a h c} : Goes.with M p v a → M.near none v w → Alone p w a h c →
      Alone p v a (w :: h) c

/-- The handle alone walks through the places `h` from `v` to `w`. -/
inductive Strolls : M.At none → List (M.At none) → M.At none → Prop
  | stop {v} : M.fits none none v v → Strolls v [] v
  | move {v w u h} : M.fits none none v v → M.near none v w → Strolls w h u → Strolls v (w :: h) u

variable {M}

/-- The places that the handle visits in a play. -/
noncomputable abbrev trace (q : ∀ i, M.At i) (a : List (∀ i, M.At i)) : List (M.At none) :=
  seen (fun q => q none) q a

theorem Alone.first {p : P} {v : M.At none} {a c : M.At (some p)} {h : List (M.At none)}
    (k : Alone M p v a h c) : Goes.with M p v a := by cases k <;> assumption

theorem Strolls.first {v w : M.At none} {h : List (M.At none)} (k : Strolls M v h w) :
    M.fits none none v v := by cases k <;> assumption

theorem Strolls.still {v w : M.At none} {h : List (M.At none)} (k : Strolls M v h w) :
    h = [] → v = w := by
  cases k with
  | stop _ => intro _; rfl
  | move _ _ _ => intro e; cases e

theorem sat_legal (sat : Satellites M) {q : ∀ i, M.At i} : M.table.ok q ↔
    M.fits none none (q none) (q none) ∧ ∀ p, Goes.with M p (q none) (q (some p)) := by
  constructor
  · intro h
    exact ⟨h _ _, fun p => ⟨h _ _, h _ _, h _ _, h _ _⟩⟩
  · rintro ⟨h, k⟩ i j
    cases i with
    | none => cases j with
      | none => exact h
      | some p => exact (k p).1
    | some p => cases j with
      | none => exact (k p).2.1
      | some q' =>
        by_cases e : p = q'
        · subst e; exact (k p).2.2.1
        · exact sat _ _ _ _ e

/-- A play shows a play of every dial alone. -/
theorem alone_of (sat : Satellites M) {q r : ∀ i, M.At i} {a : List (∀ i, M.At i)}
    (w : Walk M.table q a r) :
    Strolls M (q none) (trace q a) (r none) ∧
      ∀ p, Alone M p (q none) (q (some p)) (trace q a) (r (some p)) := by
  induction w with
  | stop o =>
    have o := (sat_legal sat).1 o
    exact ⟨.stop o.1, fun p => .stop (o.2 p)⟩
  | @move q s r a o m _ ih =>
    have o := (sat_legal sat).1 o
    obtain ⟨i, n, rest⟩ := m
    cases i with
    | none =>
      have ne : s none ≠ q none := fun e => M.irr none (by rw [e] at n; exact n)
      have t : trace q (s :: a) = s none :: trace s a := seen_new ne a
      rw [t]
      refine ⟨.move o.1 n ih.1, fun p => .pass (o.2 p) n ?_⟩
      have k := ih.2 p
      rwa [rest (some p) (by simp)] at k
    | some j =>
      have e : s none = q none := rest none (by simp)
      have t : trace q (s :: a) = trace s a := seen_same e a
      rw [t]
      refine ⟨by rw [← e]; exact ih.1, fun p => ?_⟩
      have k := ih.2 p
      rw [e] at k
      by_cases f : p = j
      · subst f; exact .turn (o.2 p) n k
      · rwa [rest (some p) (by simpa using f)] at k

theorem trace_append {q s r : ∀ i, M.At i} {a b : List (∀ i, M.At i)} (w : Walk M.table q a s)
    (w' : Walk M.table s b r) : trace q (a ++ b) = trace q a ++ trace s b := by
  induction w with
  | stop _ => rfl
  | @move q t _ a _ _ _ ih =>
    by_cases e : t none = q none
    · rw [List.cons_append, trace, seen_same (r := fun q : ∀ i, M.At i => q none) e, trace,
        seen_same (r := fun q : ∀ i, M.At i => q none) e]
      exact ih w'
    · rw [List.cons_append, trace, seen_new (r := fun q : ∀ i, M.At i => q none) e, trace,
        seen_new (r := fun q : ∀ i, M.At i => q none) e, List.cons_append]
      exact congrArg _ (ih w')

/-- While the handle rests, one dial makes its own way. -/
theorem one_dial (sat : Satellites M) {p : P} {v : M.At none} {a c : M.At (some p)}
    {h : List (M.At none)} (w : Alone M p v a h c) : h = [] → ∀ q : ∀ i, M.At i, M.table.ok q →
    q none = v → q (some p) = a → ∃ b r, Walk M.table q b r ∧ trace q b = [] ∧
      r (some p) = c ∧ r none = v ∧ ∀ j, j ≠ p → r (some j) = q (some j) := by
  induction w with
  | stop _ => intro _ q o e f; exact ⟨[], q, .stop o, rfl, f, e, fun _ _ => rfl⟩
  | pass _ _ _ _ => intro e; cases e
  | @turn v a b h c g n k ih =>
    intro eh q o e f
    have hv : Goes.with M p v b := k.first
    obtain ⟨s, sp, rest⟩ : ∃ s : ∀ i, M.At i, s (some p) = b ∧ ∀ j, j ≠ some p → s j = q j :=
      ⟨home M (some p) b q, home_at _ _ _, fun j ne => home_other ne _ _⟩
    have sn : s none = q none := rest none (by simp)
    have so : ∀ j, j ≠ p → s (some j) = q (some j) := fun j ne => rest _ (by simpa using ne)
    have old := (sat_legal sat).1 o
    have ok : M.table.ok s := (sat_legal sat).2 ⟨by rw [sn]; exact old.1, fun j => by
      by_cases ne : j = p
      · subst ne; rw [sn, sp, e]; exact hv
      · rw [sn, so j ne]; exact old.2 j⟩
    obtain ⟨b', r, w, t, h1, h2, h3⟩ := ih eh s ok (sn.trans e) sp
    have m : M.Turn (some p) q s := ⟨by rw [sp, f]; exact n, rest⟩
    exact ⟨s :: b', r, .move o ⟨_, m⟩ w, (seen_same (r := fun q : ∀ i, M.At i => q none) sn b').trans t, h1, h2,
      fun j ne => (h3 j ne).trans (so j ne)⟩

/-- While the handle rests, all dials make their ways one after the other. -/
theorem all_dials (sat : Satellites M) (all : Listing P) {q : ∀ i, M.At i} (o : M.table.ok q)
    (c : ∀ p, M.At (some p)) (w : ∀ p, Alone M p (q none) (q (some p)) [] (c p)) :
    ∃ b r, Walk M.table q b r ∧ trace q b = [] ∧ r none = q none ∧ ∀ p, r (some p) = c p := by
  have key : ∀ l : List P, ∃ b r, Walk M.table q b r ∧ trace q b = [] ∧ r none = q none ∧
      ∀ p, r (some p) = c p ∨ (p ∉ l ∧ r (some p) = q (some p)) := by
    intro l
    induction l with
    | nil => exact ⟨[], q, .stop o, rfl, rfl, fun p => .inr ⟨List.not_mem_nil p, rfl⟩⟩
    | cons p l ih =>
      obtain ⟨b, r, k, t, h1, h2⟩ := ih
      rcases h2 p with e | ⟨_, e⟩
      · refine ⟨b, r, k, t, h1, fun j => ?_⟩
        by_cases f : j = p
        · subst f; exact .inl e
        · exact (h2 j).imp id fun ⟨n, e⟩ => ⟨fun m => n (by
            cases m with
            | head => exact absurd rfl f
            | tail _ m => exact m), e⟩
      · obtain ⟨b', r', k', t', g1, g2, g3⟩ := one_dial sat (w p) rfl r k.last h1 e
        refine ⟨b ++ b', r', k.append k', by rw [trace_append k k', t, t']; rfl, g2,
          fun j => ?_⟩
        by_cases f : j = p
        · subst f; exact .inl g1
        · rw [g3 j f]
          exact (h2 j).imp id fun ⟨n, e⟩ => ⟨fun m => n (by
            cases m with
            | head => exact absurd rfl f
            | tail _ m => exact m), e⟩
  obtain ⟨b, r, k, t, h1, h2⟩ := key all.all
  exact ⟨b, r, k, t, h1, fun p => (h2 p).resolve_right fun n => n.1 (all.complete p)⟩

/-- Up to the first step of the handle. -/
theorem alone_split {p : P} {v w : M.At none} {a c : M.At (some p)} {h h' : List (M.At none)}
    (k : Alone M p v a h' c) : h' = w :: h →
    ∃ b, Alone M p v a [] b ∧ Goes.with M p v b ∧ Alone M p w b h c := by
  induction k with
  | stop _ => intro e; cases e
  | turn g n _ ih =>
    intro e
    obtain ⟨b, h1, h2, h3⟩ := ih e
    exact ⟨b, .turn g n h1, h2, h3⟩
  | @pass v w' a h c g n k _ =>
    intro e
    cases e
    exact ⟨a, .stop g, g, k⟩

/-- **The dials act one by one.** In every machine with one handle whose dials never have a rule
with each other, the handle can be led through the places `h` so that the pose changes from `q` to
`r` exactly when this can be done for every dial alone. So the states at a place of the handle are
tuples, and every walk of the handle acts on each entry by itself. -/
theorem each_alone (sat : Satellites M) (all : Listing P) {r : ∀ i, M.At i} :
    ∀ {h : List (M.At none)} {q : ∀ i, M.At i},
    (∃ a, Walk M.table q a r ∧ trace q a = h) ↔
      Strolls M (q none) h (r none) ∧ ∀ p, Alone M p (q none) (q (some p)) h (r (some p)) := by
  intro h q
  constructor
  · rintro ⟨a, w, e⟩
    rw [← e]; exact alone_of sat w
  · intro ⟨s, k⟩
    induction h generalizing q with
    | nil =>
      have e : q none = r none := s.still rfl
      have o : M.table.ok q := (sat_legal sat).2 ⟨s.first, fun p => (k p).first⟩
      obtain ⟨b, r', w, t, h1, h2⟩ := all_dials sat all o _ k
      have : r' = r := by
        funext i
        cases i with
        | none => exact h1.trans e
        | some p => exact h2 p
      subst this
      exact ⟨b, w, t⟩
    | cons w h ih =>
      have f := s.first
      cases s with
      | move _ n s =>
        have c := fun p => alone_split (k p) rfl
        let g : ∀ p, M.At (some p) := fun p => Classical.choose (c p)
        have hg := fun p => Classical.choose_spec (c p)
        have start : ∀ p, Goes.with M p (q none) (q (some p)) := fun p =>
          (hg p).1.first
        have o : M.table.ok q := (sat_legal sat).2 ⟨f, start⟩
        obtain ⟨b, r', w1, t, h1, h2⟩ := all_dials sat all o g fun p => (hg p).1
        obtain ⟨q', qn, rest⟩ : ∃ s : ∀ i, M.At i, s none = w ∧ ∀ j, j ≠ none → s j = r' j :=
          ⟨home M none w r', home_at _ _ _, fun j ne => home_other ne _ _⟩
        have qs : ∀ p, q' (some p) = g p := fun p => (rest _ (by simp)).trans (h2 p)
        have m : M.Turn none r' q' := ⟨by rw [qn, h1]; exact n, rest⟩
        obtain ⟨b', w2, t'⟩ := ih (q := q') (by rw [qn]; exact s) fun p => by
          rw [qn, qs p]; exact (hg p).2.2
        have ne : q' none ≠ r' none := fun e => M.irr none (by
          have n := m.1; rw [e] at n; exact n)
        have w3 : Walk M.table r' (q' :: b') r := .move w1.last ⟨_, m⟩ w2
        refine ⟨b ++ q' :: b', w1.append w3, ?_⟩
        rw [trace_append w1 w3, t, List.nil_append]
        exact (seen_new (r := fun q : ∀ i, M.At i => q none) ne b').trans (by rw [qn, ← t'])

/-- The machine of this file is of this kind. -/
theorem machine_satellites {P S : Type} (Z : Pieces P S) : Satellites Z.machine :=
  fun _ _ _ _ _ => trivial

end Converse
end Tracks
