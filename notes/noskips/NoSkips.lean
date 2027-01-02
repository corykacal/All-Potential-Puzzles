-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods
import CompactMachine

/-!
A hand that pushes several parts at once cannot skip a step of the puzzle.

`PlatesOnRods.lean` turns every finite puzzle whose moves can be undone into a closed box of plates
and hidden rods. The player looks at a reading of the plates, and the changes of this reading are
the moves of the puzzle. There one part slides at a time. In a real box a hand can push two plates
at once, and the reading could jump from one position to another that is several moves away. This
file gives every such puzzle a box in which this cannot happen.

Every position has its own shown plate. In a position this plate is up and all others are down. In
the middle of a move the two plates of its ends are up. No other setting of the shown plates is
legal (`Code`). The reading names the first plate of the list that is up (`first`).

A push goes one way, so it only raises or only lowers shown plates (`push_order`). One of its two
settings therefore lies below the other, and at most two plates are up in the larger one. Both
readings name one of these two plates, so they are equal or joined by one move (`push_joined`). No
push moves two shown plates (`one_plate`).

The main theorem is `no_skips`. A finite puzzle has such a box exactly when its moves can be
undone. Plays with exactly `k` changes of the reading match routes of exactly `k` moves, both by
single slides and by pushes of any number of parts.

The rules for the hidden parts come from `every_puzzle` of `CompactMachine.lean` and the box from
`rules_box` of `PlatesOnRods.lean`. Giving one raised bit to each vertex and two to each edge is a
known way to place a graph with divided edges in a cube (Beaudou, Gravier and Meslem, 2008).

Not covered: parts that go different ways at the same moment. The file does not count hidden
slides and does not bound the number of hidden parts.
-/

namespace NoSkips

open PlatesOnRods

variable {V P : Type}

/-! ### Play with pushes -/

/-- Play with pushes. In one push any group of parts slides by one cube in one direction and the
other parts stay. `k` is the number of pushes that change the reading. -/
inductive GroupTurns (B : Box V) (read : (V → Bool) → P) (a : B.Part → Place) :
    Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → GroupTurns B read a 0 a
  | still {k b c} (S : B.Part → Prop) : GroupTurns B read a k b → Push S b c → B.Fits c →
      read (B.look c) = read (B.look b) → GroupTurns B read a k c
  | turn {k b c} (S : B.Part → Prop) : GroupTurns B read a k b → Push S b c → B.Fits c →
      read (B.look c) ≠ read (B.look b) → GroupTurns B read a (k + 1) c

/-- The box is the puzzle even when parts are pushed together. Every position is shown by some
arrangement. Between any two arrangements there is a play with pushes that changes the reading
exactly `k` times if and only if the puzzle has a route of exactly `k` moves. -/
structure GroupPlays (B : Box V) (read : (V → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  same : ∀ k a b, B.Fits a → B.Fits b →
    (GroupTurns B read a k b ↔ Z.Route (read (B.look a)) k (read (B.look b)))

theorem GroupTurns.finish {B : Box V} {read : (V → Bool) → P} {a b : B.Part → Place} {k : Nat}
    (t : GroupTurns B read a k b) : B.Fits b := by
  cases t <;> assumption

/-- One slide is a push of one part. -/
theorem group_of_turns {B : Box V} {read : (V → Bool) → P} {a b : B.Part → Place} {k : Nat}
    (t : B.Turns read a k b) : GroupTurns B read a k b := by
  induction t with
  | stay ok => exact .stay ok
  | still _ move ok e ih => exact .still _ ih (slide_push move) ok e
  | turn _ move ok e ih => exact .turn _ ih (slide_push move) ok e

/-- Every plate that is up in `x` is up in `y`. -/
def Under (x y : V → Bool) : Prop := ∀ v, x v = true → y v = true

/-- All parts of a push go the same way. So a push only raises plates or only lowers plates. -/
theorem push_order {B : Box V} {R : (V → Bool) → Prop} (same : B.Same R) {S : B.Part → Prop}
    {b c : B.Part → Place} (fb : B.Fits b) (fc : B.Fits c) (push : Push S b c) :
    Under (B.look b) (B.look c) ∨ Under (B.look c) (B.look b) := by
  obtain ⟨d, _, go, rest⟩ := push
  have rb := (look_legal same fb).1
  have rc := (look_legal same fc).1
  have step : ∀ v, bit (B.look c v) = bit (B.look b v) + d.2.1 ∨
      bit (B.look c v) = bit (B.look b v) := by
    intro v
    by_cases h : S (B.shown v)
    · have e := go _ h
      rw [rb v, rc v] at e
      exact .inl (congrArg (fun p : Place => p.2.1) e)
    · have e := rest _ h
      rw [rb v, rc v] at e
      exact .inr (congrArg (fun p : Place => p.2.1) e)
  by_cases up : 0 ≤ d.2.1
  · refine .inl fun v hv => ?_
    have s := step v
    rw [hv] at s
    cases e : B.look c v with
    | true => rfl
    | false =>
      rw [e] at s
      simp only [bit, if_true, Bool.false_eq_true, if_false] at s
      omega
  · refine .inr fun v hv => ?_
    have s := step v
    rw [hv] at s
    cases e : B.look b v with
    | true => rfl
    | false =>
      rw [e] at s
      simp only [bit, if_true, Bool.false_eq_true, if_false] at s
      omega

/-! ### One plate for every position -/

section code

variable [Listed P]

/-- The plate of a position. -/
noncomputable def plate (p : P) : Fin (size P) := ⟨number p, number_lt p⟩

theorem plate_inj {p q : P} (h : plate p = plate q) : p = q :=
  number_inj p q (congrArg Fin.val h)

open Classical in
/-- The plates of `p` and `q` are up and all other plates are down. -/
noncomputable def pair (p q : P) (i : Fin (size P)) : Bool :=
  decide (i = plate p ∨ i = plate q)

theorem pair_up {p q r : P} : pair p q (plate r) = true ↔ r = p ∨ r = q := by
  unfold pair
  rw [decide_eq_true_iff]
  exact ⟨fun h => h.imp plate_inj plate_inj, fun h => h.imp (congrArg plate) (congrArg plate)⟩

theorem pair_comm (p q : P) : pair p q = pair q p :=
  funext fun _ => decide_eq_decide.mpr or_comm

/-- The legal settings of the plates. In a position one plate is up, the plate of this position.
In the middle of a move two plates are up, the plates of its two ends. -/
def Code (Z : Puzzle P) (x : Fin (size P) → Bool) : Prop :=
  ∃ p q, (p = q ∨ Z.move p q) ∧ x = pair p q

/-- The reading names a plate that is up. -/
def Names (Z : Puzzle P) (read : (Fin (size P) → Bool) → P) : Prop :=
  ∀ x, Code Z x → x (plate (read x)) = true

/-- **Two settings below one legal setting show the same position or the two ends of a move.**
At most two plates are up in the larger setting, and both readings name one of them. -/
theorem joined {Z : Puzzle P} (undo : Z.Undoable) {read : (Fin (size P) → Bool) → P}
    (names : Names Z read) {x y z : Fin (size P) → Bool} (cx : Code Z x) (cy : Code Z y)
    (cz : Code Z z) (xz : Under x z) (yz : Under y z) :
    read x = read y ∨ Z.move (read x) (read y) := by
  have ux := xz _ (names x cx)
  have uy := yz _ (names y cy)
  obtain ⟨p, q, pq, rfl⟩ := cz
  rcases pair_up.mp ux with ex | ex <;> rcases pair_up.mp uy with ey | ey <;> rw [ex, ey]
  · exact .inl rfl
  · exact pq
  · exact pq.elim (fun e => .inl e.symm) fun m => .inr (undo _ _ m)
  · exact .inl rfl

/-- **A push of any number of parts changes the reading by at most one move.** -/
theorem push_joined {Z : Puzzle P} (undo : Z.Undoable) {read : (Fin (size P) → Bool) → P}
    (names : Names Z read) {B : Box (Fin (size P))} (same : B.Same (Code Z)) {S : B.Part → Prop}
    {b c : B.Part → Place} (fb : B.Fits b) (fc : B.Fits c) (push : Push S b c) :
    read (B.look b) = read (B.look c) ∨ Z.move (read (B.look b)) (read (B.look c)) := by
  have lb := (look_legal same fb).2
  have lc := (look_legal same fc).2
  rcases push_order same fb fc push with h | h
  · exact joined undo names lb lc lc h fun _ u => u
  · exact joined undo names lb lc lb (fun _ u => u) h

/-! ### The plates play the puzzle -/

theorem alone (Z : Puzzle P) (p : P) : Code Z (pair p p) := ⟨p, p, .inl rfl, rfl⟩

theorem read_alone {Z : Puzzle P} {read : (Fin (size P) → Bool) → P} (names : Names Z read)
    (p : P) : read (pair p p) = p :=
  (pair_up.mp (names _ (alone Z p))).elim id id

/-- Plate `q` goes down and only plate `p` stays up. -/
theorem drop (p q : P) : pair p q = pair p p ∨ OneMove (pair p q) (pair p p) := by
  by_cases e : p = q
  · subst e
    exact .inl rfl
  · refine .inr ⟨plate q, ?_, fun j hj => ?_⟩
    · rw [pair_up.mpr (.inr rfl)]
      intro h
      exact e ((pair_up.mp h).elim Eq.symm Eq.symm)
    · exact decide_eq_decide.mpr
        ⟨fun h => .inl (h.elim id id), fun h => .inl (h.resolve_right hj)⟩

/-- From every legal setting one slide or none leads to the plate that the reading names. -/
theorem rest {Z : Puzzle P} {read : (Fin (size P) → Bool) → P} (names : Names Z read)
    {x : Fin (size P) → Bool} (cx : Code Z x) :
    x = pair (read x) (read x) ∨ OneMove x (pair (read x) (read x)) := by
  have up := names x cx
  obtain ⟨p, q, _, rfl⟩ := cx
  rcases pair_up.mp up with e | e
  · rw [e]
    exact drop p q
  · rw [e, pair_comm p q]
    exact drop q p

end code

section turns

variable {I : Type} {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool}

theorem turns_trans {k m j n : Nat} (p : Turns L read s k m t) (q : Turns L read t j n u) :
    Turns L read s (k + j) (m + n) u := by
  induction q with
  | stay _ => exact p
  | still _ move ok e ih => exact .still ih move ok e
  | turn _ move ok e ih => exact .turn ih move ok e

theorem move_symm (h : OneMove s t) : OneMove t s :=
  let ⟨i, ne, same⟩ := h
  ⟨i, Ne.symm ne, fun j hj => (same j hj).symm⟩

/-- One slide or none that keeps the reading. -/
theorem hop (ls : L s) (lt : L t) (near : s = t ∨ OneMove s t) (e : read t = read s) :
    ∃ m, Turns L read s 0 m t := by
  rcases near with rfl | move
  · exact ⟨0, .stay ls⟩
  · exact ⟨1, .still (.stay ls) move lt e⟩

/-- One slide that changes the reading. -/
theorem skip (ls : L s) (lt : L t) (near : s = t ∨ OneMove s t) (e : read t ≠ read s) :
    ∃ m, Turns L read s 1 m t := by
  rcases near with rfl | move
  · exact absurd rfl e
  · exact ⟨1, .turn (.stay ls) move lt e⟩

theorem move_order (h : OneMove s t) : Under s t ∨ Under t s := by
  obtain ⟨i, _, same⟩ := h
  cases e : t i with
  | true =>
    refine .inl fun j hj => ?_
    by_cases c : j = i
    · rw [c, e]
    · rw [same j c, hj]
  | false =>
    refine .inr fun j hj => ?_
    by_cases c : j = i
    · rw [c, e] at hj
      exact absurd hj (by decide)
    · rw [← same j c, hj]

end turns

section machine

variable [Listed P] {Z : Puzzle P} {read : (Fin (size P) → Bool) → P}

/-- A route of `k` moves is played with exactly `k` changes of the reading. -/
theorem route_turns (names : Names Z read) {s : Fin (size P) → Bool} (ls : Code Z s) {k : Nat}
    {q : P} (r : Z.Route (read s) k q) :
    ∀ t, Code Z t → read t = q → ∃ m, Turns (Code Z) read s k m t := by
  induction r with
  | stay =>
    intro t lt e
    obtain ⟨m, one⟩ := hop (L := Code Z) (read := read) ls (alone Z _) (rest names ls)
      (read_alone names _)
    obtain ⟨n, two⟩ := hop (L := Code Z) (read := read) (alone Z _) lt
      ((rest names lt).imp Eq.symm move_symm) (read_alone names _).symm
    rw [e] at two
    exact ⟨_, turns_trans one two⟩
  | @move k q r _ step ih =>
    intro t lt e
    obtain ⟨m, before⟩ := ih (pair q q) (alone Z q) (read_alone names q)
    have mid : Code Z (pair q r) := ⟨q, r, .inr step, rfl⟩
    have rise : pair q q = pair q r ∨ OneMove (pair q q) (pair q r) :=
      (drop q r).imp Eq.symm move_symm
    have fall : pair q r = pair r r ∨ OneMove (pair q r) (pair r r) := by
      rw [pair_comm q r]
      exact drop r q
    have ne : r ≠ q := fun h => Z.changes q (by rw [h] at step; exact step)
    have cross : ∃ m, Turns (Code Z) read (pair q q) 1 m (pair r r) := by
      have eq := read_alone names q
      have er := read_alone names r
      rcases pair_up.mp (names _ mid) with c | c
      · obtain ⟨m, one⟩ := hop (L := Code Z) (read := read) (alone Z q) mid rise (by rw [c, eq])
        obtain ⟨n, two⟩ := skip (L := Code Z) (read := read) mid (alone Z r) fall
          (by rw [c, er]; exact ne)
        exact ⟨_, turns_trans one two⟩
      · obtain ⟨m, one⟩ := skip (L := Code Z) (read := read) (alone Z q) mid rise
          (by rw [c, eq]; exact ne)
        obtain ⟨n, two⟩ := hop (L := Code Z) (read := read) mid (alone Z r) fall (by rw [c, er])
        exact ⟨_, turns_trans one two⟩
    obtain ⟨n, cross⟩ := cross
    obtain ⟨j, last⟩ := hop (L := Code Z) (read := read) (alone Z _) lt
      ((rest names lt).imp Eq.symm move_symm) (read_alone names _).symm
    rw [e] at last
    have whole := turns_trans (turns_trans before cross) last
    exact ⟨_, whole⟩

/-- **The plates with this code are the puzzle.** Plays with exactly `k` changes of the reading
match routes of exactly `k` moves. -/
theorem machine (undo : Z.Undoable) (names : Names Z read) : Machine (Code Z) read Z := by
  refine ⟨fun p => ⟨pair p p, alone Z p, read_alone names p⟩, fun k s t ls lt => ⟨?_, fun r =>
    route_turns names ls r t lt rfl⟩⟩
  rintro ⟨m, p⟩
  clear lt
  induction p with
  | stay _ => exact .stay
  | still _ _ _ e ih =>
    rw [e]
    exact ih
  | @turn k m t u before move ok e ih =>
    refine .move ih (Or.resolve_left ?_ (Ne.symm e))
    rcases move_order move with h | h
    · exact joined undo names before.finish ok ok h fun _ up => up
    · exact joined undo names before.finish ok before.finish (fun _ up => up) h

/-- **A push of any number of parts moves at most one shown plate.** One setting lies below the
other, both have a plate up, and at most two are up in the larger one. -/
theorem one_plate {B : Box (Fin (size P))} (same : B.Same (Code Z)) {S : B.Part → Prop}
    {b c : B.Part → Place} (fb : B.Fits b) (fc : B.Fits c) (push : Push S b c) :
    B.look b = B.look c ∨ OneMove (B.look b) (B.look c) := by
  have step : ∀ {x y : Fin (size P) → Bool}, Code Z x → Code Z y → Under x y →
      x = y ∨ OneMove x y := by
    rintro _ _ ⟨p, q, _, rfl⟩ ⟨r, s, _, rfl⟩ under
    have up := pair_up.mp (under _ (pair_up.mpr (.inl rfl)))
    have also := pair_up.mp (under _ (pair_up.mpr (.inr rfl)))
    have near : ∀ t u : P, pair t t = pair t u ∨ OneMove (pair t t) (pair t u) :=
      fun t u => (drop t u).imp Eq.symm move_symm
    rcases up with rfl | rfl <;> rcases also with rfl | rfl
    · exact near _ _
    · exact .inl rfl
    · exact .inl (pair_comm _ _)
    · rw [pair_comm r]
      exact near _ _
  have lb := (look_legal same fb).2
  have lc := (look_legal same fc).2
  rcases push_order same fb fc push with h | h
  · exact step lb lc h
  · exact (step lc lb h).imp Eq.symm move_symm

/-- **Joint pushes play the same puzzle.** When single slides play the puzzle move by move, so
do pushes of any number of parts. -/
theorem group_plays (undo : Z.Undoable) (names : Names Z read) {B : Box (Fin (size P))}
    (same : B.Same (Code Z)) (plays : B.Plays read Z) : GroupPlays B read Z := by
  refine ⟨plays.shows, fun k a b fa fb => ⟨fun g => ?_, fun r =>
    group_of_turns ((plays.same k a b fa fb).mpr r)⟩⟩
  clear fb
  induction g with
  | stay _ => exact .stay
  | still _ _ _ _ e ih =>
    rw [e]
    exact ih
  | turn _ before push ok e ih =>
    exact .move ih ((push_joined undo names same before.finish ok push).resolve_left (Ne.symm e))

end machine

/-! ### The box

`CompactMachine.lean` writes every set of legal settings with short rules. Its definitions are
copies of those in `PlatesOnRods.lean`. -/

section box

variable {H : Type}

theorem route_iff {R : (V → Bool) → Prop} {x y : V → Bool} {k : Nat} :
    CompactMachine.Route R x k y ↔ Route R x k y := by
  constructor <;> intro r <;> induction r with
  | stay ok => exact .stay ok
  | move _ step ok ih => exact .move ih step ok

theorem play_iff {L M : (V → Bool) → (H → Bool) → Prop} (e : ∀ x h, L x h ↔ M x h)
    {x y : V → Bool} {h g : H → Bool} {k : Nat} :
    CompactMachine.Play L x h k y g ↔ Play M x h k y g := by
  constructor
  · intro p
    induction p with
    | stay ok => exact .stay ((e _ _).mp ok)
    | hidden _ step ok ih => exact .hidden ih step ((e _ _).mp ok)
    | visible _ step ok ih => exact .visible ih step ((e _ _).mp ok)
  · intro p
    induction p with
    | stay ok => exact .stay ((e _ _).mpr ok)
    | hidden _ step ok ih => exact .hidden ih step ((e _ _).mpr ok)
    | visible _ step ok ih => exact .visible ih step ((e _ _).mpr ok)

theorem written_iff (G : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) :
    CompactMachine.Written G x h ↔ Written G x h := by
  have e : CompactMachine.join x h = join x h := by
    funext i
    cases i <;> rfl
  show CompactMachine.Meets G (CompactMachine.join x h) ↔ Meets G (join x h)
  rw [e]
  exact Iff.rfl

/-- Every set of legal settings is written with short rules. -/
theorem every_rules {n : Nat} (R : (Fin n → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (G : List (Rule (Fin n ⊕ K))),
      (∀ c, c ∈ G → c.length ≤ 3) ∧ SamePuzzle R (Written G) := by
  obtain ⟨K, list, G, small, same⟩ := CompactMachine.every_puzzle R
  refine ⟨K, ⟨list.all, list.complete⟩, G, small, fun x => ?_, fun k x h y g lx ly => ?_⟩
  · rw [same.positions x]
    exact exists_congr fun h => written_iff G x h
  · rw [← play_iff (written_iff G), ← route_iff]
    exact same.solutions k x h y g ((written_iff G x h).mpr lx) ((written_iff G y g).mpr ly)

variable [Listed P]

/-- The reading. It names the first plate of the list that is up. -/
noncomputable def first (start : P) (x : Fin (size P) → Bool) : P :=
  ((Listed.all : List P).find? fun p => x (plate p)).getD start

theorem first_names (start : P) (Z : Puzzle P) : Names Z (first start) := by
  rintro _ ⟨p, q, _, rfl⟩
  cases e : (Listed.all : List P).find? fun r => pair p q (plate r) with
  | none =>
    have no := List.find?_eq_none.mp e p (Listed.complete p)
    exact absurd (pair_up.mpr (.inl rfl)) no
  | some r =>
    have up := List.find?_some e
    show pair p q (plate (((Listed.all : List P).find? fun r => pair p q (plate r)).getD start)) =
      true
    rw [e]
    exact up

/-- **A finite puzzle is a box in which no push skips a step exactly when its moves can be
undone.** The box has one shown plate for every position. Plays by single slides with exactly `k`
changes of the reading match routes of exactly `k` moves. The same holds when any number of parts
may be pushed together, and then no push moves two shown plates. -/
theorem no_skips (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (B : Box (Fin (size P))) (_ : Listed B.Part) (lo hi : Place)
      (read : (Fin (size P) → Bool) → P),
      B.Made lo hi ∧ B.Plays read Z ∧ GroupPlays B read Z ∧
        ∀ (S : B.Part → Prop) b c, B.Fits b → B.Fits c → Push S b c →
          B.look b = B.look c ∨ OneMove (B.look b) (B.look c) := by
  constructor
  · intro undo
    obtain ⟨K, _, G, small, same⟩ := every_rules (Code Z)
    obtain ⟨one, _, made, _⟩ := rules_box G small same
    have names := first_names start Z
    have plays : (box G).Plays (first start) Z := by
      refine ⟨fun p => ?_, fun k a b fa fb => ?_⟩
      · obtain ⟨a, fa, ra⟩ := (one.positions _).mp (alone Z p)
        exact ⟨a, fa, by rw [look_of ra, read_alone names]⟩
      · rw [turns_iff one _ fa fb]
        exact (machine undo names).same k _ _ (look_legal one fa).2 (look_legal one fb).2
    exact ⟨_, inferInstance, _, _, _, made, plays, group_plays undo names one plays,
      fun _ _ _ fb fc push => one_plate one fb fc push⟩
  · rintro ⟨_, _, _, _, _, _, plays, _⟩
    exact undoable_of_box plays

end box

end NoSkips

#print axioms NoSkips.push_joined
#print axioms NoSkips.machine
#print axioms NoSkips.no_skips
