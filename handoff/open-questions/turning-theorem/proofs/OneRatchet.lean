-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One ratchet is enough for one-way moves.

This file stands alone.

Some puzzles have moves that can't be taken back. A box whose parts can all turn or slide back
never makes such a move. This file finds the least that has to be added. One part is enough, for
all one-way moves of the puzzle together, and this part has to be blocked at one place only.

The machine. It has pieces with two positions. One step takes one piece to its other position. It
also has one special part, the element. The element has stops, and a relation `Go e f` says that
one click takes it from stop `e` to stop `f`. Rules say what is legal. Each rule names at most
three choices and asks that one of them is met. A choice is one piece in one position, or the
element in one set of stops. Somebody watches the machine and writes down the position that it
shows. `Watch` counts how often the note changes. A machine is a puzzle (`Is`) when it shows every
position and when, between any two states at rest, there is a play with exactly `k` changes of the
note if and only if the puzzle has a solution with `k` moves.

What is proved:

* `ratchet_shafts`. Take a puzzle whose positions are written as words of n bits, and a circuit of
  g NAND gates that tells from two words whether they are the same position or a move. There is a
  box with one ratcheted shaft, 4 n + 2 g + 2 shafts with two places and 6 n + 3 g + 3 shafts for
  the rules, 10 n + 5 g + 6 shafts in all. The ratchet has any number of stops from three on. If it
  can't turn back across its first gap, the box is the puzzle, one-way moves included. Whether it
  can turn back across the other gaps does not matter. If it can also turn back across the first
  gap, the same box is the puzzle with every move made reversible.
* `every_puzzle` and `one_ratchet`. Every finite puzzle is such a box and such a machine.
* `enough_iff`. Exactly which elements are enough for all finite puzzles: those that have a step
  which they can't take back directly, but after which they can get back to where they were. So the
  element has to work one way at one place, and it has to go round.
* `snaps_fail`. Snaps that spring shut once and for all are not enough, however many there are.
* `two_stops_fail`. An element with only two stops is never enough. Three are, by `one_ratchet`.
* `round_trips`. This is the reason, for parts of any kind. If the element can take back every step
  that lies on a round trip of the element, then the puzzle can take back every move that lies on a
  round trip of the puzzle.
* `one_way_needed`. Without any one-way step all moves of the puzzle can be reversed.
* `loose_ratchet` and `loose_fails`. A loose ratchet catches at any place, but only after it has
  slipped back by up to `slack` stops. With `slack + 3` stops it is still enough, if the machine
  shows nothing while the ratchet is in the first `slack` stops after stop 0. If every state has to
  show a position, it is not enough for a single one-way move (`play_spoils`).
* `element_plays` and `free_element_plays` are the general form, for any element whose stops are
  divided into zones.
* `rules_legal`, `rules_small`, `rules_length`, `rules_single` and `pieces_count`. The list of
  rules.
* `shafts_play`. From rules to shafts that cross in pairs.

How the machine works. It holds two words x and y, and each word is kept twice. The ratchet has the
zones a, b and c, in this order around its circle. While it is in b the machine shows y, and
elsewhere it shows x. A word that is shown can't change, because its two copies have to agree and
only one piece moves at a time. The other word is free. To make a move from x to y, write y, turn
on the pieces of the circuit that say "this is a move", lock all this with the piece q, and turn
the ratchet from a to b. Now y is shown. Then set x equal to y, lock this with the piece r, and
turn the ratchet through c back to a. Nothing changes on this way. So the position changes when the
ratchet goes from a to b and at no other time. Going back from b to a would take the move back.
That is the only click that has to be blocked.

The pieces of the circuit say only what is true: the piece "gate k has the value v" can be on only
if the wires of the gate give the reason. All of them may be off. So they can be turned off from
the last gate to the first one, and nothing gets stuck.

Play. If the ratchet can slip back by `slack` stops, put `slack` stops between a and b (the zone w)
where x and y are both locked and the machine shows nothing. Once the ratchet has reached b it
can't slip back to a.

Shafts. A rule shaft has three places on a circle, one for every choice of its rule. It can't stand
at a choice while the shaft that this choice names stands wrong. This is a law about two shafts
that cross, and `Fits` has no other law. Any two places of a rule shaft are neighbors. So the rule
shaft can always go from one met choice to another.

From angles to places. CrossedShafts.lean treats continuous turning of such shafts without a
ratchet. RatchetShafts.lean joins it with this file: shafts that turn continuously, one of them with
a pawl, play every finite puzzle. What is written only, in one_ratchet.md and crossed_shafts.md, is
that sectors of a disc have the contacts that are used there, and that a tooth and a springy pawl
obey the law of the pawl.

Not covered. The force of the pawl, friction, and wear. The steps between two moves are not
counted. The circuit of `every_puzzle` can be large. `ratchet_shafts` takes any circuit.

What was known. OneLatch.lean plays every puzzle with at most N positions by sliding blocks with
one latch, with 3 N^2 + 4 N - 8 parts. In its strictest form latch and button move in the fixed
order of a wheel with four stops. Here three stops and one blocked gap are enough, the size follows
a circuit instead of the number of positions, and the elements that are enough are characterized.
Bosboom, Demaine and others, Walking through doors is hard, even without staircases (2020,
https://arxiv.org/abs/2006.01256), show that one kind of door that closes behind a walker builds
every finite gadget, with many copies of the door. Chung, Demaine and others, Gadgets and gizmos
(2026, https://arxiv.org/abs/2612.10147), Corollary 4.15, show that reversible gadgets only build
reversible ones, and Theorem 5.10 that one reversible gadget builds all of these. No earlier result
on one one-way part for all one-way moves, or on which one-way parts are enough, was found in a
search of the gadget papers, of reversible computing and of mechanical computing. That is no proof
that none exists.
-/
namespace OneRatchet

variable {E I P S : Type} {n g : Nat}

/-! ### Puzzles and plays

`Puzzle`, `Route`, `OneMove`, `Listed`, `size` and `fins` are copied from `PlatesOnRods.lean`. -/

/-- A puzzle has positions and moves. A move may change as much as it likes, and it may be one-way. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Puzzle.Route Z p 0 p
  | move {k q r} : Puzzle.Route Z p k q → Z.move q r → Puzzle.Route Z p (k + 1) r

/-- Every move can be reversed. -/
def Puzzle.Reversible (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- The puzzle in which every move of `Z` may also be made backward. -/
def both (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A play. Somebody watches the machine and writes down the position that it shows. In some states
the machine may show nothing (`none`). Then the note stays. The number counts how often the note
changes. `Watch step sees s p k t q` says that a play leads from the state `s` with the note `p` to
the state `t` with the note `q`, and that the note changes `k` times. -/
inductive Watch (step : S → S → Prop) (sees : S → Option P) (s : S) (p : P) :
    Nat → S → P → Prop
  | stay : Watch step sees s p 0 s p
  | still {k t u q} : Watch step sees s p k t q → step t u → (sees u = none ∨ sees u = some q) →
      Watch step sees s p k u q
  | turn {k t u q r} : Watch step sees s p k t q → step t u → sees u = some r → r ≠ q →
      Watch step sees s p (k + 1) u r

theorem Watch.trans {step : S → S → Prop} {sees : S → Option P} {s t u : S} {p q r : P}
    {k l : Nat} (a : Watch step sees s p k t q) (b : Watch step sees t q l u r) :
    Watch step sees s p (k + l) u r := by
  induction b with
  | stay => exact a
  | still _ h e ih => exact .still ih h e
  | turn _ h e ne ih => exact .turn ih h e ne

/-! ### Machines with one special element

The element has stops. `Go e f` says that one click takes it from stop `e` to stop `f`. All other
parts are pieces with two positions, and they can always move both ways. -/

/-- One step of the machine: a piece flips, or the element clicks. It is legal before and after. -/
def Steps (Go : E → E → Prop) (L : E → (I → Bool) → Prop) (s t : E × (I → Bool)) : Prop :=
  L s.1 s.2 ∧ L t.1 t.2 ∧ ((t.1 = s.1 ∧ OneMove s.2 t.2) ∨ (Go s.1 t.1 ∧ t.2 = s.2))

/-- A walk of the element. -/
inductive Path (Go : E → E → Prop) (e : E) : E → Prop
  | stay : Path Go e e
  | step {f h} : Path Go e f → Go f h → Path Go e h

theorem Path.trans {Go : E → E → Prop} {e f h : E} (a : Path Go e f) (b : Path Go f h) :
    Path Go e h := by
  induction b with
  | stay => exact a
  | step _ s ih => exact .step ih s

/-- The circle of the element is divided into zones. `a` lies before the point of no return, `b`
lies past it, and `c` is the way back to `a`. In the zone `w` the element is under way from `a` to
`b`. This zone may be empty. -/
inductive Zone
  | a | w | b | c
  deriving DecidableEq

/-- The element can go from `e` to `f` in the zone `b`, and on the way it stays in the zone `w`. -/
inductive Pass (Go : E → E → Prop) (z : E → Zone) : E → E → Prop
  | last {e f} : Go e f → z f = .b → Pass Go z e f
  | under {e d f} : Go e d → z d = .w → Pass Go z d f → Pass Go z e f

/-- The element can go round. Every stop can be reached from every other one, and somewhere the
element can pass from `a` to `b`. -/
structure Round (Go : E → E → Prop) (z : E → Zone) : Prop where
  walk : ∀ e f, Path Go e f
  pass : ∃ e f, z e = .a ∧ Pass Go z e f

/-- **The element works one way at one place.** Once it has been in `b`, it can't get back to `a`
through `w` or directly. Stops of `w` that can be reached from `b` in this way have the mark `T`. -/
def OneWay (Go : E → E → Prop) (z : E → Zone) (T : E → Prop) : Prop :=
  ∀ e f, Go e f → (z e = .b ∨ (z e = .w ∧ T e)) → z f ≠ .a ∧ (z f = .w → T f)

/-! ### Circuits -/

/-- A circuit of `g` NAND gates. A gate reads two wires. A wire is an input or an earlier gate. The
answer is read from one wire. -/
structure Circuit (I : Type) (g : Nat) where
  left : (k : Fin g) → I ⊕ Fin k.val
  right : (k : Fin g) → I ⊕ Fin k.val
  out : I ⊕ Fin g

/-- A wire of gate `k` as a wire of the whole circuit. -/
def wire (k : Fin g) : I ⊕ Fin k.val → I ⊕ Fin g
  | .inl i => .inl i
  | .inr j => .inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩

/-- The value of gate `k` when the inputs are `x`. -/
def Circuit.gate (C : Circuit I g) (x : I → Bool) (k : Fin g) : Bool :=
  !((match C.left k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) &&
    (match C.right k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))
termination_by k.val

/-- The value of a wire. -/
def Circuit.value (C : Circuit I g) (x : I → Bool) : I ⊕ Fin g → Bool
  | .inl i => x i
  | .inr k => C.gate x k

theorem Circuit.gate_eq (C : Circuit I g) (x : I → Bool) (k : Fin g) :
    C.gate x k = !(C.value x (wire k (C.left k)) && C.value x (wire k (C.right k))) := by
  rw [Circuit.gate]
  cases C.left k <;> cases C.right k <;> rfl

/-- Two words of `n` bits as one input. -/
def pair (x y : Fin n → Bool) : Fin n ⊕ Fin n → Bool
  | .inl i => x i
  | .inr i => y i

/-- The circuit says yes to the pair `x`, `y`. -/
def Circuit.Accepts (C : Circuit (Fin n ⊕ Fin n) g) (x y : Fin n → Bool) : Prop :=
  C.value (pair x y) C.out = true

/-! ### The machine -/

/-- The pieces. Two copies of a word `x`, two copies of a word `y`, two pieces for every gate and
two single pieces. The piece `gate k v` is on only if the gate `k` has the value `v`. -/
inductive Piece (n g : Nat)
  | x (i : Fin n) (copy : Bool)
  | y (i : Fin n) (copy : Bool)
  | gate (k : Fin g) (v : Bool)
  | q
  | r
  deriving DecidableEq

/-- The choice "wire `w` has the value `v`". -/
def claim (v : Bool) : (Fin n ⊕ Fin n) ⊕ Fin g → Piece n g × Bool
  | .inl (.inl i) => (.x i true, v)
  | .inl (.inr i) => (.y i true, v)
  | .inr k => (.gate k v, true)

/-- The choice is met. -/
def Met (s : I → Bool) (l : I × Bool) : Prop := s l.1 = l.2

/-- The legal states. `z` is the zone of the element. -/
structure Legal (C : Circuit (Fin n ⊕ Fin n) g) (z : Zone) (s : Piece n g → Bool) : Prop where
  /-- Outside of the zone `b` the two copies of `x` agree. So neither of them can change. -/
  xx : z ≠ .b → ∀ i, s (.x i false) = s (.x i true)
  /-- While `q` is on, the two copies of `y` agree. -/
  yy : s .q = true → ∀ i, s (.y i false) = s (.y i true)
  /-- In the zones `w` and `b` the piece `q` is on. -/
  wq : z = .w ∨ z = .b → s .q = true
  /-- While `q` is on in the zones `a` and `w`, the circuit says yes. -/
  out : z = .a ∨ z = .w → s .q = true → Met s (claim true C.out)
  /-- While `q` is on in the zone `c`, the piece `r` is on. -/
  cr : z = .c → s .q = true → s .r = true
  /-- While `r` is on, the words `x` and `y` agree. -/
  xy : s .r = true → ∀ i, s (.x i true) = s (.y i true)
  /-- A gate has the value 1 only if one of its wires has the value 0. -/
  one : ∀ k, s (.gate k true) = true →
    Met s (claim false (wire k (C.left k))) ∨ Met s (claim false (wire k (C.right k)))
  /-- A gate has the value 0 only if both of its wires have the value 1. -/
  zero : ∀ k, s (.gate k false) = true →
    Met s (claim true (wire k (C.left k))) ∧ Met s (claim true (wire k (C.right k)))

/-- The word `x` of a state. -/
def wordX (s : Piece n g → Bool) (i : Fin n) : Bool := s (.x i true)

/-- The word `y` of a state. -/
def wordY (s : Piece n g → Bool) (i : Fin n) : Bool := s (.y i true)

/-- The word that is shown: `y` in the zone `b`, nothing in the zone `w`, and `x` elsewhere. -/
def shown (z : Zone) (s : Piece n g → Bool) : Option (Fin n → Bool) :=
  match z with
  | .a => some (wordX s)
  | .w => none
  | .b => some (wordY s)
  | .c => some (wordX s)

variable {C : Circuit (Fin n ⊕ Fin n) g} {z : Zone} {s t : Piece n g → Bool}

/-- A gate piece that is on tells the truth. -/
theorem Legal.truth (h : Legal C z s) : ∀ (w : (Fin n ⊕ Fin n) ⊕ Fin g) (v : Bool),
    Met s (claim v w) → C.value (pair (wordX s) (wordY s)) w = v := by
  have gates : ∀ m (k : Fin g) (v : Bool), k.val < m → s (.gate k v) = true →
      C.gate (pair (wordX s) (wordY s)) k = v := by
    intro m
    induction m with
    | zero => intro k v lt; exact absurd lt (Nat.not_lt_zero _)
    | succ m ih =>
      intro k v lt on
      have wires : ∀ (w : (Fin n ⊕ Fin n) ⊕ Fin k.val) (v : Bool), Met s (claim v (wire k w)) →
          C.value (pair (wordX s) (wordY s)) (wire k w) = v := by
        intro w v met
        rcases w with (i | i) | j
        · exact met
        · exact met
        · exact ih _ v (by simp only; omega) met
      rw [C.gate_eq]
      cases v with
      | true =>
        rcases h.one k on with m | m
        · rw [wires _ _ m]; rfl
        · rw [wires _ _ m, Bool.and_false]; rfl
      | false =>
        obtain ⟨m, m'⟩ := h.zero k on
        rw [wires _ _ m, wires _ _ m']; rfl
  intro w v met
  rcases w with (i | i) | k
  · exact met
  · exact met
  · exact gates _ k v (Nat.lt_succ_self _) met

theorem Legal.accepts (h : Legal C z s) (hz : z = .a ∨ z = .w) (on : s .q = true) :
    C.Accepts (wordX s) (wordY s) := h.truth _ _ (h.out hz on)

/-! ### What one step can do -/

/-- While a piece flips outside of `b`, the word `x` stays. -/
theorem flip_x (hs : Legal C z s) (ht : Legal C z t) (hz : z ≠ .b) (m : OneMove s t) :
    wordX t = wordX s := by
  obtain ⟨j, hj, rest⟩ := m
  funext i
  by_cases e : Piece.x i true = j
  · subst e
    have a := rest (.x i false) (by simp)
    rw [hs.xx hz, ht.xx hz] at a
    exact absurd a hj
  · exact rest _ e

/-- While a piece flips and `q` stays on, the word `y` stays. -/
theorem flip_y (hs : Legal C z s) (ht : Legal C z t) (hz : z = .w ∨ z = .b) (m : OneMove s t) :
    wordY t = wordY s := by
  obtain ⟨j, hj, rest⟩ := m
  funext i
  by_cases e : Piece.y i true = j
  · subst e
    have a := rest (.y i false) (by simp)
    rw [hs.yy (hs.wq hz), ht.yy (ht.wq hz)] at a
    exact absurd a hj
  · exact rest _ e

/-- If the element can go from zone `z` to zone `z'` while the pieces rest, and neither or both of
the two zones show `y`, then nothing changes. -/
theorem words_agree {z' : Zone} (hs : Legal C z s) (hs' : Legal C z' s)
    (h : (z = .c ∧ (z' = .b ∨ z' = .w)) ∨ (z' = .c ∧ (z = .b ∨ z = .w))) : wordX s = wordY s := by
  funext i
  rcases h with ⟨c, d⟩ | ⟨c, d⟩
  · exact hs.xy (hs.cr c (hs'.wq d.symm)) i
  · exact hs'.xy (hs'.cr c (hs.wq d.symm)) i

/-! ### Every play is a solution -/

/-- The circuit tells which pairs of words are fine: both words stand for positions, and they stand
for the same position or for a move of `Z`. Words that stand for no position are not `good`. -/
def Tells (C : Circuit (Fin n ⊕ Fin n) g) (good : (Fin n → Bool) → Prop)
    (name : (Fin n → Bool) → P) (Z : Puzzle P) : Prop :=
  ∀ x y, C.Accepts x y ↔ good x ∧ good y ∧ (name x = name y ∨ Z.move (name x) (name y))

/-- The rule of the machine, for an element with the zones `z`. -/
def Law (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) (e : E) (s : Piece n g → Bool) : Prop :=
  Legal C (z e) s

/-- The position that the machine shows. -/
def sees (name : (Fin n → Bool) → P) (z : E → Zone) (s : E × (Piece n g → Bool)) : Option P :=
  (shown (z s.1) s.2).map name

/-- What the note may say. -/
def Note (good : (Fin n → Bool) → Prop) (name : (Fin n → Bool) → P) (past : Prop) (z : Zone)
    (s : Piece n g → Bool) (p : P) : Prop :=
  match z with
  | .a => good (wordX s) ∧ p = name (wordX s)
  | .w => p = name (wordX s) ∨ (p = name (wordY s) ∧ past)
  | .b => good (wordY s) ∧ p = name (wordY s)
  | .c => good (wordX s) ∧ p = name (wordX s)

section project

variable {good : (Fin n → Bool) → Prop} {name : (Fin n → Bool) → P} {Z W : Puzzle P}
  {Go : E → E → Prop} {z : E → Zone} {T : E → Prop}

theorem note_step (tells : Tells C good name Z) (fwd : ∀ p q, Z.move p q → W.move p q)
    (keep : ∀ e f, Go e f → (z e = .b ∨ (z e = .w ∧ T e)) → z f = .w → T f)
    (bwd : ∀ e f, Go e f → (z e = .b ∨ (z e = .w ∧ T e)) → z f = .a →
      ∀ p q, Z.move q p → W.move p q)
    {s t : E × (Piece n g → Bool)} {p : P} (h : Steps Go (Law C z) s t)
    (note : Note good name (T s.1) (z s.1) s.2 p) :
    Note good name (T t.1) (z t.1) t.2 p ∨
      (z t.1 ≠ .w ∧ ∃ q, W.move p q ∧ Note good name (T t.1) (z t.1) t.2 q) := by
  obtain ⟨e, s⟩ := s
  obtain ⟨f, t⟩ := t
  obtain ⟨hs, ht, ⟨same, m⟩ | ⟨go, same⟩⟩ := h
  · simp only at same m note ⊢
    subst same
    left
    simp only [Law] at hs ht
    cases hz : z f with
    | a => rw [hz] at hs ht note; simpa only [Note, flip_x hs ht (by simp) m] using note
    | c => rw [hz] at hs ht note; simpa only [Note, flip_x hs ht (by simp) m] using note
    | b => rw [hz] at hs ht note; simpa only [Note, flip_y hs ht (.inr rfl) m] using note
    | w =>
      rw [hz] at hs ht note
      simpa only [Note, flip_x hs ht (by simp) m, flip_y hs ht (.inl rfl) m] using note
  · simp only at same go note ⊢
    subst same
    simp only [Law] at hs ht
    have yes : (z e = .a ∨ z e = .w) → (z f = .w ∨ z f = .b) →
        C.Accepts (wordX t) (wordY t) := fun h h' => hs.accepts h (ht.wq h')
    have yes' : (z f = .a ∨ z f = .w) → (z e = .w ∨ z e = .b) →
        C.Accepts (wordX t) (wordY t) := fun h h' => ht.accepts h (hs.wq h')
    have yes'' : z e = .w → C.Accepts (wordX t) (wordY t) :=
      fun h => hs.accepts (.inr h) (hs.wq (.inl h))
    have k := keep e f go
    have b := bwd e f go
    cases hz : z e <;> cases hz' : z f <;> rw [hz] at note hs yes yes' yes'' k b <;>
      rw [hz'] at ht yes yes' k b <;> simp only [Note] at note ⊢
    -- from a
    · exact .inl note
    · exact .inl (.inl note.2)
    · obtain ⟨_, gy, h⟩ := (tells _ _).1 (yes (.inl rfl) (.inr rfl))
      rcases h with h | h
      · exact .inl ⟨gy, note.2.trans h⟩
      · exact .inr ⟨by simp, _, by rw [note.2]; exact fwd _ _ h, gy, rfl⟩
    · exact .inl note
    -- from w
    · obtain ⟨gx, _, h⟩ := (tells _ _).1 (yes'' rfl)
      rcases note with n | ⟨n, past⟩
      · exact .inl ⟨gx, n⟩
      · rcases h with h | h
        · exact .inl ⟨gx, n.trans h.symm⟩
        · exact .inr ⟨by simp, _, by rw [n]; exact b (.inr ⟨rfl, past⟩) rfl _ _ h, gx, rfl⟩
    · exact .inl (note.imp id fun h => ⟨h.1, k (.inr ⟨rfl, h.2⟩) rfl⟩)
    · obtain ⟨_, gy, h⟩ := (tells _ _).1 (yes'' rfl)
      rcases note with n | ⟨n, _⟩
      · rcases h with h | h
        · exact .inl ⟨gy, n.trans h⟩
        · exact .inr ⟨by simp, _, by rw [n]; exact fwd _ _ h, gy, rfl⟩
      · exact .inl ⟨gy, n⟩
    · obtain ⟨gx, _, _⟩ := (tells _ _).1 (yes'' rfl)
      have e := words_agree hs ht (.inr ⟨rfl, .inr rfl⟩)
      exact .inl ⟨gx, note.elim id fun h => by rw [h.1, e]⟩
    -- from b
    · obtain ⟨gx, _, h⟩ := (tells _ _).1 (yes' (.inl rfl) (.inr rfl))
      rcases h with h | h
      · exact .inl ⟨gx, note.2.trans h.symm⟩
      · exact .inr ⟨by simp, _, by rw [note.2]; exact b (.inl rfl) rfl _ _ h, gx, rfl⟩
    · exact .inl (.inr ⟨note.2, k (.inl rfl) rfl⟩)
    · exact .inl note
    · have e := words_agree hs ht (.inr ⟨rfl, .inl rfl⟩)
      exact .inl (by rw [e]; exact note)
    -- from c
    · exact .inl note
    · exact .inl (.inl note.2)
    · have e := words_agree hs ht (.inl ⟨rfl, .inl rfl⟩)
      exact .inl (by rw [← e]; exact note)
    · exact .inl note

theorem note_sees {past : Prop} {e : E} {s : Piece n g → Bool} {p : P} (hz : z e ≠ .w)
    (h : Note good name past (z e) s p) : sees name z (e, s) = some p := by
  unfold sees
  simp only
  cases hz' : z e <;> rw [hz'] at h hz <;> simp only [Note] at h
  · rw [h.2]; rfl
  · exact absurd rfl hz
  · rw [h.2]; rfl
  · rw [h.2]; rfl

theorem project (tells : Tells C good name Z) (fwd : ∀ p q, Z.move p q → W.move p q)
    (keep : ∀ e f, Go e f → (z e = .b ∨ (z e = .w ∧ T e)) → z f = .w → T f)
    (bwd : ∀ e f, Go e f → (z e = .b ∨ (z e = .w ∧ T e)) → z f = .a →
      ∀ p q, Z.move q p → W.move p q)
    {s t : E × (Piece n g → Bool)} {p q : P} {k : Nat}
    (note : Note good name (T s.1) (z s.1) s.2 p)
    (w : Watch (Steps Go (Law C z)) (sees name z) s p k t q) :
    Note good name (T t.1) (z t.1) t.2 q ∧ W.Route p k q := by
  induction w with
  | stay => exact ⟨note, .stay⟩
  | @still k t u q _ h e ih =>
    rcases note_step tells fwd keep bwd h ih.1 with a | ⟨ne, r, m, a⟩
    · exact ⟨a, ih.2⟩
    · have b := note_sees ne a
      rw [show sees name z u = some r from b] at e
      rcases e with e | e
      · exact absurd e (by simp)
      · cases e
        exact absurd m (W.changes _)
  | @turn k t u q r _ h e ne ih =>
    have nw : z u.1 ≠ .w := by
      intro hz
      unfold sees at e
      rw [hz] at e
      exact absurd e (by simp [shown])
    rcases note_step tells fwd keep bwd h ih.1 with a | ⟨_, r', m, a⟩
    · have b := note_sees nw a
      rw [show sees name z u = some q from b] at e
      cases e
      exact absurd rfl ne
    · have b := note_sees nw a
      rw [show sees name z u = some r' from b] at e
      cases e
      exact ⟨a, .move ih.2 m⟩

end project

/-! ### States that are put together from words -/

/-- A state of the pieces. `x` and `x'` are the two copies of the first word, `y` and `y'` are the
two copies of the second one, and `w` tells which gate pieces are on. -/
def build (x x' y y' : Fin n → Bool) (w : Fin g → Bool → Bool) (q r : Bool) : Piece n g → Bool
  | .x i true => x i
  | .x i false => x' i
  | .y i true => y i
  | .y i false => y' i
  | .gate k v => w k v
  | .q => q
  | .r => r

theorem build_eq (s : Piece n g → Bool) :
    s = build (wordX s) (fun i => s (.x i false)) (wordY s) (fun i => s (.y i false))
      (fun k v => s (.gate k v)) (s .q) (s .r) := by
  funext p
  rcases p with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> rfl

/-- Every gate piece that is on has its reason. -/
def Fine (C : Circuit (Fin n ⊕ Fin n) g) (x y : Fin n → Bool) (w : Fin g → Bool → Bool) : Prop :=
  ∀ k, (w k true = true → Met (build x x y y w false false) (claim false (wire k (C.left k))) ∨
      Met (build x x y y w false false) (claim false (wire k (C.right k)))) ∧
    (w k false = true → Met (build x x y y w false false) (claim true (wire k (C.left k))) ∧
      Met (build x x y y w false false) (claim true (wire k (C.right k))))

variable {x x' y y' : Fin n → Bool} {w w' : Fin g → Bool → Bool} {q r : Bool}

theorem met_build (v : Bool) (l : (Fin n ⊕ Fin n) ⊕ Fin g) :
    Met (build x x' y y' w q r) (claim v l) ↔ Met (build x x y y w false false) (claim v l) := by
  rcases l with (i | i) | k <;> exact Iff.rfl

theorem legal_build (fine : Fine C x y w) (xx : z ≠ .b → x' = x) (yy : q = true → y' = y)
    (wq : z = .w ∨ z = .b → q = true)
    (out : z = .a ∨ z = .w → q = true → Met (build x x y y w false false) (claim true C.out))
    (cr : z = .c → q = true → r = true) (xy : r = true → x = y) :
    Legal C z (build x x' y y' w q r) where
  xx h i := congrFun (xx h) i
  yy h i := congrFun (yy h) i
  wq := wq
  out h h' := (met_build _ _).2 (out h h')
  cr := cr
  xy h i := congrFun (xy h) i
  one k h := ((fine k).1 h).imp (met_build _ _).2 (met_build _ _).2
  zero k h := ((fine k).2 h).imp (met_build _ _).2 (met_build _ _).2

theorem Legal.fine (h : Legal C z (build x x' y y' w q r)) : Fine C x y w := fun k =>
  ⟨fun a => (h.one k a).imp (met_build _ _).1 (met_build _ _).1,
    fun a => (h.zero k a).imp (met_build _ _).1 (met_build _ _).1⟩

/-- No gate piece is on. -/
def dark : Fin g → Bool → Bool := fun _ _ => false

/-- Every gate piece that may be on is on. -/
def lit (C : Circuit (Fin n ⊕ Fin n) g) (x y : Fin n → Bool) (k : Fin g) (v : Bool) : Bool :=
  C.gate (pair x y) k == v

theorem dark_fine : Fine C x y dark := fun _ => ⟨fun h => by simp [dark] at h,
  fun h => by simp [dark] at h⟩

theorem lit_met (v : Bool) (l : (Fin n ⊕ Fin n) ⊕ Fin g) :
    Met (build x x y y (lit C x y) false false) (claim v l) ↔ C.value (pair x y) l = v := by
  rcases l with (i | i) | k
  · exact Iff.rfl
  · exact Iff.rfl
  · exact beq_iff_eq _ _

theorem lit_fine : Fine C x y (lit C x y) := by
  intro k
  have e := C.gate_eq (pair x y) k
  constructor <;> intro h <;> rw [lit_met, lit_met]
  · have h : C.gate (pair x y) k = true := (beq_iff_eq _ _).1 h
    rw [h] at e
    cases a : C.value (pair x y) (wire k (C.left k)) with
    | false => exact .inl rfl
    | true =>
      cases b : C.value (pair x y) (wire k (C.right k)) with
      | false => exact .inr rfl
      | true => rw [a, b] at e; exact absurd e (by simp)
  · have h : C.gate (pair x y) k = false := (beq_iff_eq _ _).1 h
    rw [h] at e
    cases a : C.value (pair x y) (wire k (C.left k)) with
    | false => rw [a] at e; exact absurd e (by simp)
    | true =>
      cases b : C.value (pair x y) (wire k (C.right k)) with
      | false => rw [a, b] at e; exact absurd e (by simp)
      | true => exact ⟨rfl, rfl⟩

/-- Only the gates before number `m` keep their pieces, and of gate `m` only the first one. -/
def cut (m : Nat) (half : Bool) (w : Fin g → Bool → Bool) (k : Fin g) (v : Bool) : Bool :=
  w k v && (decide (k.val < m) || (half && v && decide (k.val = m)))

theorem cut_fine (h : Fine C x y w) (m : Nat) (half : Bool) : Fine C x y (cut m half w) := by
  intro k
  have on : ∀ v, cut m half w k v = true → w k v = true ∧ k.val ≤ m := by
    intro v e
    simp only [cut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    refine ⟨e.1, ?_⟩
    rcases e.2 with e | e <;> omega
  have wires : k.val ≤ m → ∀ (v : Bool) (l : (Fin n ⊕ Fin n) ⊕ Fin k.val),
      Met (build x x y y w false false) (claim v (wire k l)) →
      Met (build x x y y (cut m half w) false false) (claim v (wire k l)) := by
    intro le v l met
    rcases l with (i | i) | j
    · exact met
    · exact met
    · have a : w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ v = true := met
      show cut m half w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ v = true
      have lt : j.val < m := by omega
      simp [cut, a, lt]
  constructor <;> intro e <;> obtain ⟨e, le⟩ := on _ e
  · exact ((h k).1 e).imp (wires le _ _) (wires le _ _)
  · exact ((h k).2 e).imp (wires le _ _) (wires le _ _)

theorem cut_zero (w : Fin g → Bool → Bool) : cut 0 false w = dark := by
  funext k v
  simp [cut, dark]

theorem cut_all (w : Fin g → Bool → Bool) : cut g false w = w := by
  funext k v
  simp [cut]

/-! ### Quiet play

`Calm` joins two states in both directions, and the note stays the same all the time. -/

section lift

variable {name : (Fin n → Bool) → P} {Go : E → E → Prop} {z : E → Zone} {p : P} {e : E}

/-- Two states at the same stop can be changed into each other, and the note stays `p`. -/
def Calm (C : Circuit (Fin n ⊕ Fin n) g) (name : (Fin n → Bool) → P) (Go : E → E → Prop)
    (z : E → Zone) (p : P) (e : E) (s t : Piece n g → Bool) : Prop :=
  Watch (Steps Go (Law C z)) (sees name z) (e, s) p 0 (e, t) p ∧
    Watch (Steps Go (Law C z)) (sees name z) (e, t) p 0 (e, s) p

theorem Calm.trans {s t u : Piece n g → Bool} (a : Calm C name Go z p e s t)
    (b : Calm C name Go z p e t u) : Calm C name Go z p e s u :=
  ⟨a.1.trans b.1, b.2.trans a.2⟩

theorem Calm.symm {s t : Piece n g → Bool} (a : Calm C name Go z p e s t) :
    Calm C name Go z p e t s := ⟨a.2, a.1⟩

/-- The state is legal at stop `e`, and it shows `p`. -/
def Shows (C : Circuit (Fin n ⊕ Fin n) g) (name : (Fin n → Bool) → P) (z : E → Zone) (p : P)
    (e : E) (s : Piece n g → Bool) : Prop :=
  Legal C (z e) s ∧ sees name z (e, s) = some p

/-- One piece or none is changed. -/
theorem hop {s t : Piece n g → Bool} (i : Piece n g) (same : ∀ j, j ≠ i → t j = s j)
    (hs : Shows C name z p e s) (ht : Shows C name z p e t) : Calm C name Go z p e s t := by
  by_cases h : t i = s i
  · have e : t = s := by
      funext j
      by_cases hj : j = i
      · rw [hj, h]
      · exact same j hj
    rw [e]
    exact ⟨.stay, .stay⟩
  · exact ⟨.still .stay ⟨hs.1, ht.1, .inl ⟨rfl, i, h, same⟩⟩ (.inr ht.2),
      .still .stay ⟨ht.1, hs.1, .inl ⟨rfl, i, fun e => h e.symm, fun j hj => (same j hj).symm⟩⟩
        (.inr hs.2)⟩

/-- Many hops. -/
theorem ramp (f : Nat → Piece n g → Bool) :
    ∀ m, (∀ t, t < m → Calm C name Go z p e (f t) (f (t + 1))) → Calm C name Go z p e (f 0) (f m)
  | 0, _ => ⟨.stay, .stay⟩
  | m + 1, h => (ramp f m fun t lt => h t (by omega)).trans (h m (by omega))

/-- The first `m` bits come from `b` and the others from `a`. -/
def mix (m : Nat) (a b : Fin n → Bool) (i : Fin n) : Bool := if i.val < m then b i else a i

theorem mix_zero (a b : Fin n → Bool) : mix 0 a b = a := by
  funext i
  simp [mix]

theorem mix_all (a b : Fin n → Bool) : mix n a b = b := by
  funext i
  simp [mix]

theorem mix_next {a b : Fin n → Bool} {m : Nat} {i : Fin n} (h : i.val ≠ m) :
    mix (m + 1) a b i = mix m a b i := by
  unfold mix
  by_cases lt : i.val < m
  · rw [if_pos lt, if_pos (by omega)]
  · rw [if_neg lt, if_neg (by omega)]

/-- All gate pieces can be turned off and on again. -/
theorem gates_off (h : ∀ w', Fine C x y w' → Shows C name z p e (build x x' y y' w' q r))
    (fine : Fine C x y w) :
    Calm C name Go z p e (build x x' y y' w q r) (build x x' y y' dark q r) := by
  have all := ramp (C := C) (name := name) (Go := Go) (z := z) (p := p) (e := e)
    (fun m => build x x' y y' (cut m false w) q r) g (by
      intro m lt
      refine (hop (.gate ⟨m, lt⟩ true) ?_ (h _ (cut_fine fine m false))
        (h _ (cut_fine fine m true))).trans
        (hop (.gate ⟨m, lt⟩ false) ?_ (h _ (cut_fine fine m true))
          (h _ (cut_fine fine (m + 1) false)))
      · intro j hj
        rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
        show cut m true w k v = cut m false w k v
        have ne : ¬ (v = true ∧ k.val = m) := fun ⟨a, b⟩ => hj (by rw [a]; congr; exact Fin.ext b)
        cases v with
        | false => simp [cut]
        | true => simp [cut, show k.val ≠ m from fun b => ne ⟨rfl, b⟩]
      · intro j hj
        rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
        show cut (m + 1) false w k v = cut m true w k v
        have ne : ¬ (v = false ∧ k.val = m) := fun ⟨a, b⟩ => hj (by rw [a]; congr; exact Fin.ext b)
        simp only [cut]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        cases v with
        | false =>
          have : k.val ≠ m := fun b => ne ⟨rfl, b⟩
          simp
          omega
        | true => simp; omega)
  simp only [cut_zero, cut_all] at all
  exact all.symm

/-- A row of bits can be changed bit by bit. -/
theorem row (f : (Fin n → Bool) → Piece n g → Bool) (j : Fin n → Piece n g)
    (alone : ∀ u v i, (∀ k, k ≠ i → v k = u k) → ∀ a, a ≠ j i → f v a = f u a)
    (h : ∀ u, Shows C name z p e (f u)) (a b : Fin n → Bool) :
    Calm C name Go z p e (f a) (f b) := by
  have all := ramp (C := C) (name := name) (Go := Go) (z := z) (p := p) (e := e)
    (fun m => f (mix m a b)) n fun m lt =>
      hop (j ⟨m, lt⟩) (alone _ _ _ fun k hk => mix_next fun c => hk (Fin.ext c)) (h _) (h _)
  simp only [mix_zero, mix_all] at all
  exact all

/-- The state in which all words are `x`, all true gate pieces are on, and `q` and `r` are on. It is
legal at every stop of the element. -/
def full (C : Circuit (Fin n ⊕ Fin n) g) (x : Fin n → Bool) : Piece n g → Bool :=
  build x x x x (lit C x x) true true

theorem full_legal (ok : C.Accepts x x) (z : Zone) : Legal C z (full C x) :=
  legal_build lit_fine (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => (lit_met _ _).2 ok) (fun _ _ => rfl) (fun _ => rfl)

theorem full_sees (hp : name x = p) :
    sees name z (e, full C x) = none ∨ sees name z (e, full C x) = some p := by
  unfold sees
  simp only
  cases z e
  · exact .inr (congrArg some hp)
  · exact .inl rfl
  · exact .inr (congrArg some hp)
  · exact .inr (congrArg some hp)

/-- The element can be taken to every stop that it can reach. -/
theorem full_walk (ok : C.Accepts x x) (hp : name x = p) {e f : E} (walk : Path Go e f) :
    Watch (Steps Go (Law C z)) (sees name z) (e, full C x) p 0 (f, full C x) p := by
  induction walk with
  | stay => exact .stay
  | step _ go ih =>
    exact .still ih ⟨full_legal ok _, full_legal ok _, .inr ⟨go, rfl⟩⟩ (full_sees hp)

/-- In the zones `a` and `c` every legal state can be put in order. -/
theorem settle_x (ok : C.Accepts x x) (hp : name x = p) (hz : z e = .a ∨ z e = .c)
    (h : Legal C (z e) (build x x' y y' w q r)) :
    Calm C name Go z p e (build x x' y y' w q r) (full C x) := by
  have nb : z e ≠ .b := by rcases hz with h | h <;> rw [h] <;> simp
  have nw : ¬ (z e = .w ∨ z e = .b) := by rcases hz with h | h <;> rw [h] <;> simp
  have see : ∀ (x' y y' : Fin n → Bool) (w : Fin g → Bool → Bool) (q r : Bool),
      sees name z (e, build x x' y y' w q r) = some p := by
    intro x' y y' w q r
    unfold sees
    rcases hz with h | h <;> simp only [h] <;> exact congrArg some hp
  -- While `q` and `r` are off, the second word and the gate pieces are free.
  have free : ∀ y y' w, Fine C x y w → Shows C name z p e (build x x y y' w false false) :=
    fun y y' w fine => ⟨legal_build fine (fun _ => rfl) (by simp) (fun h => absurd h nw)
      (by simp) (by simp) (by simp), see _ _ _ _ _ _⟩
  have e1 : x' = x := funext (h.xx nb)
  subst e1
  -- Any state is joined to the one in which `q`, `r` and all gate pieces are off.
  have down : ∀ y y' w q r, Legal C (z e) (build x' x' y y' w q r) →
      Calm C name Go z p e (build x' x' y y' w q r) (build x' x' y y' dark false false) := by
    intro y y' w q r h
    have fine := h.fine
    have mid : Shows C name z p e (build x' x' y y' w false r) :=
      ⟨legal_build fine (fun _ => rfl) (by simp) (fun h => absurd h nw) (by simp) (by simp)
        (fun hr => funext (h.xy hr)), see _ _ _ _ _ _⟩
    refine ((hop .q ?_ ⟨h, see _ _ _ _ _ _⟩ mid).trans (hop .r ?_ mid (free y y' w fine))).trans
      (gates_off (fun w' f => free y y' w' f) fine)
    · intro j hj
      rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;>
        first | rfl | exact absurd rfl hj
    · intro j hj
      rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;>
        first | rfl | exact absurd rfl hj
  refine (down _ _ _ _ _ h).trans (Calm.trans ?_ (down _ _ _ _ _ (full_legal ok _)).symm)
  refine (row (fun u => build x' x' u y' dark false false) (fun i => .y i true) ?_
    (fun u => free u y' dark dark_fine) y x').trans
    (row (fun u => build x' x' x' u dark false false) (fun i => .y i false) ?_
      (fun u => free x' u dark dark_fine) y' x')
  · intro u v i same j hj
    rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
    exact same _ fun c => hj (by rw [c])
  · intro u v i same j hj
    rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
    exact same _ fun c => hj (by rw [c])

/-- In the zone `b` every legal state can be put in order. -/
theorem settle_y (ok : C.Accepts y y) (hp : name y = p) (hz : z e = .b)
    (h : Legal C (z e) (build x x' y y' w q r)) :
    Calm C name Go z p e (build x x' y y' w q r) (full C y) := by
  have see : ∀ (x x' y' : Fin n → Bool) (w : Fin g → Bool → Bool) (q r : Bool),
      sees name z (e, build x x' y y' w q r) = some p := by
    intro x x' y' w q r
    unfold sees
    simp only [hz]
    exact congrArg some hp
  have e1 : q = true := h.wq (.inr hz)
  subst e1
  have e2 : y' = y := funext (h.yy rfl)
  subst e2
  -- While `r` is off, the first word and the gate pieces are free.
  have free : ∀ x x' w, Fine C x y' w → Shows C name z p e (build x x' y' y' w true false) :=
    fun x x' w fine => ⟨legal_build fine (fun h => absurd hz h) (fun _ => rfl) (fun _ => rfl)
      (fun h => by rw [hz] at h; exact absurd h (by simp))
      (fun h => by rw [hz] at h; exact absurd h (by simp)) (by simp), see _ _ _ _ _ _⟩
  have down : ∀ x x' w r, Legal C (z e) (build x x' y' y' w true r) →
      Calm C name Go z p e (build x x' y' y' w true r) (build x x' y' y' dark true false) := by
    intro x x' w r h
    refine (hop .r ?_ ⟨h, see _ _ _ _ _ _⟩ (free x x' w h.fine)).trans
      (gates_off (fun w' f => free x x' w' f) h.fine)
    intro j hj
    rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;>
      first | rfl | exact absurd rfl hj
  refine (down _ _ _ _ h).trans (Calm.trans ?_ (down _ _ _ _ (full_legal ok _)).symm)
  refine (row (fun u => build u x' y' y' dark true false) (fun i => .x i true) ?_
    (fun u => free u x' dark dark_fine) x y').trans
    (row (fun u => build y' u y' y' dark true false) (fun i => .x i false) ?_
      (fun u => free y' u dark dark_fine) x' y')
  · intro u v i same j hj
    rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
    exact same _ fun c => hj (by rw [c])
  · intro u v i same j hj
    rcases j with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, v⟩ | _ | _ <;> try rfl
    exact same _ fun c => hj (by rw [c])

/-! ### Every solution can be played -/

/-- The state from which the element passes: the first word is `x` and the second one is `y`. -/
def ready (C : Circuit (Fin n ⊕ Fin n) g) (x y : Fin n → Bool) : Piece n g → Bool :=
  build x x y y (lit C x y) true false

theorem ready_legal (ok : C.Accepts x y) {z : Zone} (hz : z ≠ .c) : Legal C z (ready C x y) :=
  legal_build lit_fine (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => (lit_met _ _).2 ok) (fun h => absurd h hz) (by simp)

theorem ready_sees_b (hz : z e = .b) : sees name z (e, ready C x y) = some (name y) := by
  unfold sees
  simp only [hz]
  rfl

theorem ready_sees_a (hz : z e = .a) : sees name z (e, ready C x y) = some (name x) := by
  unfold sees
  simp only [hz]
  rfl

/-- The element passes, and the note changes from `name x` to `name y`. -/
theorem pass_on (ok : C.Accepts x y) {e f : E} (pass : Pass Go z e f) :
    z e = .a ∨ z e = .w → z f = .b ∧
      (name y = p → Watch (Steps Go (Law C z)) (sees name z) (e, ready C x y) p 0
        (f, ready C x y) (name y)) ∧
      (name y ≠ p → Watch (Steps Go (Law C z)) (sees name z) (e, ready C x y) p 1
        (f, ready C x y) (name y)) := by
  induction pass with
  | @last e f go hz =>
    intro he
    have step : Steps Go (Law C z) (e, ready C x y) (f, ready C x y) :=
      ⟨ready_legal ok (by rcases he with h | h <;> rw [h] <;> simp),
        ready_legal ok (by rw [hz]; simp), .inr ⟨go, rfl⟩⟩
    refine ⟨hz, fun h => ?_, fun h => ?_⟩
    · subst h
      exact .still .stay step (.inr (ready_sees_b hz))
    · exact .turn .stay step (ready_sees_b hz) h
  | @under e d f go hd _ ih =>
    intro he
    obtain ⟨hf, a, b⟩ := ih (.inr hd)
    have step : Watch (Steps Go (Law C z)) (sees name z) (e, ready C x y) p 0
        (d, ready C x y) p := by
      refine .still .stay ⟨ready_legal ok (by rcases he with h | h <;> rw [h] <;> simp),
        ready_legal ok (by rw [hd]; simp), .inr ⟨go, rfl⟩⟩ (.inl ?_)
      unfold sees
      simp only [hd]
      rfl
    refine ⟨hf, fun h => ?_, fun h => ?_⟩
    · have q := step.trans (a h)
      exact q
    · have q := step.trans (b h)
      rwa [Nat.zero_add] at q

/-- From one full state to another one, with one change of the note, or with none if the two words
have the same name. -/
theorem cross (round : Round Go z) (okx : C.Accepts x x) (oky : C.Accepts y y)
    (ok : C.Accepts x y) (e f : E) :
    (name y = name x → Watch (Steps Go (Law C z)) (sees name z) (e, full C x) (name x) 0
      (f, full C y) (name y)) ∧
    (name y ≠ name x → Watch (Steps Go (Law C z)) (sees name z) (e, full C x) (name x) 1
      (f, full C y) (name y)) := by
  obtain ⟨d, d', hd, pass⟩ := round.pass
  have first := full_walk (name := name) (z := z) okx rfl (round.walk e d)
  have start : Calm C name Go z (name x) d (ready C x y) (full C x) :=
    settle_x okx rfl (.inl hd) (ready_legal ok (by rw [hd]; simp))
  obtain ⟨hd', a, b⟩ := pass_on (name := name) (p := name x) ok pass (.inl hd)
  have stop : Calm C name Go z (name y) d' (ready C x y) (full C y) :=
    settle_y oky rfl hd' (ready_legal ok (by rw [hd']; simp))
  have last := full_walk (name := name) (z := z) oky rfl (round.walk d' f)
  constructor
  · intro h
    exact (((first.trans start.2).trans (a h)).trans stop.1).trans last
  · intro h
    exact (((first.trans start.2).trans (b h)).trans stop.1).trans last

/-- The same backward, for an element that can go back from `b` to `a`. -/
theorem cross_back (round : Round Go z) (back : ∃ e f, z e = .b ∧ z f = .a ∧ Go e f)
    (okx : C.Accepts x x) (oky : C.Accepts y y)
    (ok : C.Accepts x y) (ne : name x ≠ name y) (e f : E) :
    Watch (Steps Go (Law C z)) (sees name z) (e, full C y) (name y) 1
      (f, full C x) (name x) := by
  obtain ⟨d, d', hd, hd', go⟩ := back
  have first := full_walk (name := name) (z := z) oky rfl (round.walk e d)
  have start : Calm C name Go z (name y) d (ready C x y) (full C y) :=
    settle_y oky rfl hd (ready_legal ok (by rw [hd]; simp))
  have step : Steps Go (Law C z) (d, ready C x y) (d', ready C x y) :=
    ⟨ready_legal ok (by rw [hd]; simp), ready_legal ok (by rw [hd']; simp), .inr ⟨go, rfl⟩⟩
  have stop : Calm C name Go z (name x) d' (ready C x y) (full C x) :=
    settle_x okx rfl (.inl hd') (ready_legal ok (by rw [hd']; simp))
  have last := full_walk (name := name) (z := z) okx rfl (round.walk d' f)
  exact ((Watch.turn (first.trans start.2) step (ready_sees_a hd') ne).trans stop.1).trans last

end lift

/-! ### The machine is the puzzle -/

section main

variable {good : (Fin n → Bool) → Prop} {name : (Fin n → Bool) → P} {Z : Puzzle P}
  {Go : E → E → Prop} {z : E → Zone}

/-- A full state of the machine at rest. It is legal, the element is not under way, and the word
that is shown stands for the position `p`. -/
def Rests (C : Circuit (Fin n ⊕ Fin n) g) (good : (Fin n → Bool) → Prop)
    (name : (Fin n → Bool) → P) (z : E → Zone) (s : E × (Piece n g → Bool)) (p : P) : Prop :=
  Legal C (z s.1) s.2 ∧ ∃ u, shown (z s.1) s.2 = some u ∧ good u ∧ name u = p

theorem Rests.note {s : E × (Piece n g → Bool)} {p : P} {past : Prop}
    (h : Rests C good name z s p) : Note good name past (z s.1) s.2 p := by
  obtain ⟨_, u, e, hu, hp⟩ := h
  cases hz : z s.1 <;> rw [hz] at e <;> simp only [shown, Option.some.injEq] at e
  · subst e; exact ⟨hu, hp.symm⟩
  · exact absurd e (by simp)
  · subst e; exact ⟨hu, hp.symm⟩
  · subst e; exact ⟨hu, hp.symm⟩

theorem Tells.self (tells : Tells C good name Z) {x : Fin n → Bool} (h : good x) :
    C.Accepts x x := (tells x x).2 ⟨h, h, .inl rfl⟩

theorem Rests.settle (tells : Tells C good name Z) {s : E × (Piece n g → Bool)} {p : P}
    (h : Rests C good name z s p) :
    ∃ u, good u ∧ name u = p ∧ Calm C name Go z p s.1 s.2 (full C u) := by
  obtain ⟨e, s⟩ := s
  obtain ⟨legal, u, seen, hu, hp⟩ := h
  refine ⟨u, hu, hp, ?_⟩
  have ok := tells.self hu
  simp only at legal seen ⊢
  have l := legal
  rw [build_eq s] at l ⊢
  cases hz : z e with
  | a =>
    have a := seen
    rw [hz] at a
    have a : wordX s = u := Option.some.inj a
    rw [a] at l ⊢
    exact settle_x ok hp (.inl hz) l
  | c =>
    have a := seen
    rw [hz] at a
    have a : wordX s = u := Option.some.inj a
    rw [a] at l ⊢
    exact settle_x ok hp (.inr hz) l
  | b =>
    have a := seen
    rw [hz] at a
    have a : wordY s = u := Option.some.inj a
    rw [a] at l ⊢
    exact settle_y ok hp hz l
  | w => rw [hz] at seen; exact absurd seen (by simp [shown])

theorem lift_route {W : Puzzle P} (round : Round Go z) (tells : Tells C good name Z)
    (shows : ∀ p, ∃ u, good u ∧ name u = p)
    (one : ∀ x y (e f : E), good x → good y → W.move (name x) (name y) →
      Watch (Steps Go (Law C z)) (sees name z) (e, full C x) (name x) 1 (f, full C y) (name y))
    {s t : E × (Piece n g → Bool)} {p q : P} {k : Nat}
    (hs : Rests C good name z s p) (ht : Rests C good name z t q) (r : W.Route p k q) :
    Watch (Steps Go (Law C z)) (sees name z) s p k t q := by
  have reach : ∀ {k q}, W.Route p k q → ∃ u, good u ∧ name u = q ∧
      Watch (Steps Go (Law C z)) (sees name z) s p k (s.1, full C u) q := by
    intro k q r
    induction r with
    | stay =>
      obtain ⟨u, hu, hp, c⟩ := hs.settle (Go := Go) tells
      exact ⟨u, hu, hp, c.1⟩
    | move _ m ih =>
      obtain ⟨u, hu, hq, w⟩ := ih
      obtain ⟨v, hv, hr⟩ := shows _
      refine ⟨v, hv, hr, ?_⟩
      have m := m
      rw [← hq, ← hr] at m
      have a := one u v s.1 s.1 hu hv m
      rw [hq, hr] at a
      exact w.trans a
  obtain ⟨u, hu, hq, w⟩ := reach r
  obtain ⟨v, hv, hq', c⟩ := ht.settle (Go := Go) tells
  have a := (cross (name := name) round (tells.self hu) (tells.self hv)
    ((tells u v).2 ⟨hu, hv, .inl (hq.trans hq'.symm)⟩) s.1 t.1).1 (hq'.trans hq.symm)
  rw [hq, hq'] at a
  exact (w.trans a).trans c.2

/-- **One element that works one way at one place is enough.** The machine is the puzzle `Z`, and
`Z` may have one-way moves. Between any two states at rest there is a play in which the shown
position changes exactly `k` times if and only if the puzzle has a solution with `k` moves. -/
theorem element_plays {T : E → Prop} (round : Round Go z) (oneway : OneWay Go z T)
    (tells : Tells C good name Z) (shows : ∀ p, ∃ u, good u ∧ name u = p)
    {s t : E × (Piece n g → Bool)} {p q : P} (hs : Rests C good name z s p)
    (ht : Rests C good name z t q) (k : Nat) :
    Watch (Steps Go (Law C z)) (sees name z) s p k t q ↔ Z.Route p k q := by
  constructor
  · intro w
    exact (project (T := T) tells (fun _ _ h => h) (fun e f go h => (oneway e f go h).2)
      (fun e f go h h' => absurd h' (oneway e f go h).1) hs.note w).2
  · refine lift_route round tells shows (fun x y e f hx hy m => ?_) hs ht
    exact (cross round (tells.self hx) (tells.self hy) ((tells x y).2 ⟨hx, hy, .inr m⟩) e f).2
      fun h => Z.changes _ (by rw [h] at m; exact m)

/-- **If the element can also go back there, every move becomes reversible.** -/
theorem free_element_plays (round : Round Go z)
    (back : ∃ e f, z e = .b ∧ z f = .a ∧ Go e f)
    (tells : Tells C good name Z) (shows : ∀ p, ∃ u, good u ∧ name u = p)
    {s t : E × (Piece n g → Bool)} {p q : P} (hs : Rests C good name z s p)
    (ht : Rests C good name z t q) (k : Nat) :
    Watch (Steps Go (Law C z)) (sees name z) s p k t q ↔ (both Z).Route p k q := by
  constructor
  · intro w
    exact (project (W := both Z) (T := fun _ => True) tells (fun _ _ => .inl)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => .inr) hs.note w).2
  · refine lift_route round tells shows (fun x y e f hx hy m => ?_) hs ht
    have ne : name y ≠ name x := fun h => (both Z).changes _ (by rw [h] at m; exact m)
    rcases m with m | m
    · exact (cross round (tells.self hx) (tells.self hy)
        ((tells x y).2 ⟨hx, hy, .inr m⟩) e f).2 ne
    · exact cross_back round back (tells.self hy) (tells.self hx)
        ((tells y x).2 ⟨hy, hx, .inr m⟩) ne e f

end main

/-! ### The rules, one by one

A choice names a piece and a position, or it names a set of stops of the element. Every set of stops
that is used here is one of the sets of zones {b}, {a, c}, {b, c} and {a, w, b}. Each of them is one
arc of the circle when the zones lie in the order a, w, b, c. -/

/-- A choice about the element or about a piece. -/
abbrev Choice (E I : Type) := (E → Bool) ⊕ (I × Bool)

/-- A choice is met. -/
def Choice.Met (e : E) (s : I → Bool) : Choice E I → Prop
  | .inl A => A e = true
  | .inr l => s l.1 = l.2

/-- Every rule of the list has a choice that is met. -/
def Meets (F : List (List (Choice E I))) (e : E) (s : I → Bool) : Prop :=
  ∀ c, c ∈ F → ∃ l, l ∈ c ∧ l.Met e s

/-- All numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, fins_complete n j, rfl⟩)

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

/-- The element stands in one of these zones. -/
def inZone (z : E → Zone) (l : List Zone) : Choice E (Piece n g) := .inl fun e => decide (z e ∈ l)

/-- A piece stands in one position. -/
def at' (p : Piece n g) (v : Bool) : Choice E (Piece n g) := .inr (p, v)

/-- The six rules of bit `i`. -/
def bitRules (z : E → Zone) (i : Fin n) : List (List (Choice E (Piece n g))) :=
  [[inZone z [.b], at' (.x i true) false, at' (.x i false) true],
   [inZone z [.b], at' (.x i true) true, at' (.x i false) false],
   [at' .q false, at' (.y i true) false, at' (.y i false) true],
   [at' .q false, at' (.y i true) true, at' (.y i false) false],
   [at' .r false, at' (.x i true) false, at' (.y i true) true],
   [at' .r false, at' (.x i true) true, at' (.y i true) false]]

/-- The three rules of gate `k`. -/
def gateRules (E : Type) (C : Circuit (Fin n ⊕ Fin n) g) (k : Fin g) :
    List (List (Choice E (Piece n g))) :=
  [[at' (.gate k true) false, .inr (claim false (wire k (C.left k))),
      .inr (claim false (wire k (C.right k)))],
   [at' (.gate k false) false, .inr (claim true (wire k (C.left k)))],
   [at' (.gate k false) false, .inr (claim true (wire k (C.right k)))]]

/-- All rules of the machine. -/
def rules (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) : List (List (Choice E (Piece n g))) :=
  [[inZone z [.a, .c], at' .q true],
   [inZone z [.b, .c], at' .q false, .inr (claim true C.out)],
   [inZone z [.a, .w, .b], at' .q false, at' .r true]] ++
  ((fins n).bind (bitRules z) ++ (fins g).bind (gateRules E C))

theorem rules_small (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) :
    ∀ c, c ∈ rules C z → c.length ≤ 3 := by
  intro c hc
  simp only [rules, bitRules, gateRules, List.mem_append, List.mem_bind, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (h | h | h) | ⟨i, _, h | h | h | h | h | h⟩ | ⟨k, _, h | h | h⟩ <;> subst h <;>
    simp

theorem rules_length (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) :
    (rules C z).length = 6 * n + 3 * g + 3 := by
  have six : ∀ l : List (Fin n), (l.bind (bitRules (g := g) z)).length = 6 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_cons]
      simp only [bitRules, List.length_cons, List.length_nil]
      omega
  have three : ∀ l : List (Fin g), (l.bind (gateRules E C)).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_cons]
      simp only [gateRules, List.length_cons, List.length_nil]
      omega
  simp only [rules, List.length_append, List.length_cons, List.length_nil, six, three, fins_length]
  omega

theorem implies_bool {a b : Bool} (h : a = false ∨ b = true) : a = true → b = true := by
  cases a <;> simp_all

/-- **The rules say exactly what is legal.** -/
theorem rules_legal {C : Circuit (Fin n ⊕ Fin n) g} {z : E → Zone} {e : E}
    {s : Piece n g → Bool} : Meets (rules C z) e s ↔ Legal C (z e) s := by
  constructor
  · intro h
    have top : ∀ c, c ∈ [[inZone z [.a, .c], at' .q true],
        [inZone z [.b, .c], at' .q false, .inr (claim true C.out)],
        [inZone z [.a, .w, .b], at' .q false, at' .r true]] → ∃ l, l ∈ c ∧ l.Met e s :=
      fun c hc => h c (List.mem_append.2 (.inl hc))
    have bits : ∀ i c, c ∈ bitRules z i → ∃ l, l ∈ c ∧ l.Met e s := fun i c hc =>
      h c (List.mem_append.2 (.inr (List.mem_append.2 (.inl (List.mem_bind.2
        ⟨i, fins_complete _ i, hc⟩)))))
    have gates : ∀ k c, c ∈ gateRules E C k → ∃ l, l ∈ c ∧ l.Met e s := fun k c hc =>
      h c (List.mem_append.2 (.inr (List.mem_append.2 (.inr (List.mem_bind.2
        ⟨k, fins_complete _ k, hc⟩)))))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, bitRules,
      gateRules, exists_eq_or_imp, exists_eq_left, inZone, at', Choice.Met, decide_eq_true_eq]
      at top bits gates
    obtain ⟨t1, t2, t3⟩ := top
    exact {
      xx := fun nb i => by
        obtain ⟨b1, b2, -⟩ := bits i
        replace b1 := b1.resolve_left nb
        replace b2 := b2.resolve_left nb
        cases u : s (.x i true) <;> simp_all
      yy := fun on i => by
        have b := bits i
        cases u : s (.y i true) <;> simp_all
      wq := fun hz => t1.resolve_left (by rcases hz with h | h <;> rw [h] <;> simp)
      out := fun hz on => (t2.resolve_left (by rcases hz with h | h <;> rw [h] <;> simp)).resolve_left
        (by rw [on]; simp)
      cr := fun hz on => (t3.resolve_left (by rw [hz]; simp)).resolve_left (by rw [on]; simp)
      xy := fun on i => by
        have b := bits i
        cases u : s (.x i true) <;> simp_all
      one := fun k on => (gates k).1.resolve_left (by rw [on]; simp)
      zero := fun k on => ⟨(gates k).2.1.resolve_left (by rw [on]; simp),
        (gates k).2.2.resolve_left (by rw [on]; simp)⟩ }
  · intro h c hc
    rcases List.mem_append.1 hc with hc | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc <;> subst hc <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          inZone, at', Choice.Met, decide_eq_true_eq]
      · cases hz : z e
        · simp
        · exact .inr (h.wq (.inl hz))
        · exact .inr (h.wq (.inr hz))
        · simp
      · cases hq : s .q
        · simp
        · cases hz : z e
          · exact .inr (.inr (h.out (.inl hz) hq))
          · exact .inr (.inr (h.out (.inr hz) hq))
          · simp
          · simp
      · cases hq : s .q
        · simp
        · cases hz : z e
          · simp
          · simp
          · simp
          · exact .inr (.inr (h.cr hz hq))
    · rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨i, _, hc⟩ := List.mem_bind.1 hc
      · simp only [bitRules, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc | hc | hc | hc <;> subst hc <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            inZone, at', Choice.Met, decide_eq_true_eq]
        · by_cases nb : z e = .b
          · exact .inl nb
          · rw [h.xx nb]; cases s (.x i true) <;> simp
        · by_cases nb : z e = .b
          · exact .inl nb
          · rw [h.xx nb]; cases s (.x i true) <;> simp
        · cases hq : s .q
          · simp
          · rw [h.yy hq]; cases s (.y i true) <;> simp
        · cases hq : s .q
          · simp
          · rw [h.yy hq]; cases s (.y i true) <;> simp
        · cases hr : s .r
          · simp
          · rw [h.xy hr]; cases s (.y i true) <;> simp
        · cases hr : s .r
          · simp
          · rw [h.xy hr]; cases s (.y i true) <;> simp
      · simp only [gateRules, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc <;> subst hc <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            at', Choice.Met]
        · cases hv : s (.gate i true)
          · simp
          · exact .inr (h.one i hv)
        · cases hv : s (.gate i false)
          · simp
          · exact .inr (h.zero i hv).1
        · cases hv : s (.gate i false)
          · simp
          · exact .inr (h.zero i hv).2

/-- A list without gaps, and its length. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The length of the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance : Listed (Piece n g) where
  all := (fins n).bind (fun i => [.x i true, .x i false, .y i true, .y i false]) ++
    ((fins g).bind (fun k => [.gate k true, .gate k false]) ++ [.q, .r])
  complete p := by
    rcases p with ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨k, _ | _⟩ | _ | _ <;>
      simp [List.mem_append, List.mem_bind, fins_complete]

theorem pieces_count : size (Piece n g) = 4 * n + 2 * g + 2 := by
  have four : ∀ l : List (Fin n), (l.bind (fun i => [Piece.x i true, .x i false, .y i true,
      (.y i false : Piece n g)])).length = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  have two : ∀ l : List (Fin g), (l.bind (fun k => [Piece.gate k true,
      (.gate k false : Piece n g)])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  show (List.length _) = _
  simp only [Listed.all, List.length_append, List.length_cons, List.length_nil, four, two,
    fins_length]
  omega

/-! ### Ratchets

A ratchet has stops on a circle. It can always click forward. It can also turn back across the gaps
that are `free`. -/

/-- The next stop on the circle. -/
def turn {N : Nat} (i : Fin N) : Fin N :=
  ⟨if i.val + 1 < N then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩

/-- **The ratchet.** It clicks forward everywhere. Backward it crosses the gap between the stop `j`
and the next one only if `free j`. -/
def Ratchet {N : Nat} (free : Fin N → Prop) (i j : Fin N) : Prop :=
  j = turn i ∨ (i = turn j ∧ free j)

/-- The zones of a circle: stop 0 is `a`, the next `slack` stops are `w`, one more is `b`, and the
rest is `c`. -/
def zoneAt (slack : Nat) {N : Nat} (i : Fin N) : Zone :=
  if i.val = 0 then .a else if i.val ≤ slack then .w else if i.val = slack + 1 then .b else .c

/-- **The loose ratchet.** It can back up by `slack` stops from the furthest stop that it has
reached, wherever this is. The second number of a state tells how much of this play is used. -/
def Loose {N slack : Nat} (s t : Fin N × Fin (slack + 1)) : Prop :=
  (t.1 = turn s.1 ∧ t.2.val = s.2.val - 1) ∨ (s.1 = turn t.1 ∧ t.2.val = s.2.val + 1)

/-- Clicking forward leads from every stop to every stop. -/
theorem round_path {N : Nat} {Go : E → E → Prop} (at' : Fin N → E)
    (go : ∀ i, Go (at' i) (at' (turn i))) (i j : Fin N) : Path Go (at' i) (at' j) := by
  have up : ∀ (d : Nat) (i j : Fin N), i.val + d = j.val → Path Go (at' i) (at' j) := by
    intro d
    induction d with
    | zero => intro i j h; rw [show i = j from Fin.ext (by omega)]; exact .stay
    | succ d ih =>
      intro i j h
      have a := ih i ⟨i.val + d, by omega⟩ rfl
      have b := go ⟨i.val + d, by omega⟩
      rw [show turn ⟨i.val + d, by omega⟩ = j from Fin.ext (by
        simp only [turn]; rw [if_pos (by omega)]; omega)] at b
      exact a.step b
  have pos : 0 < N := by have := i.isLt; omega
  have a := up (N - 1 - i.val) i ⟨N - 1, by omega⟩ (by simp only; omega)
  have b := go ⟨N - 1, by omega⟩
  rw [show turn ⟨N - 1, by omega⟩ = ⟨0, pos⟩ from Fin.ext (by
    simp only [turn]; rw [if_neg (by omega)])] at b
  exact (a.step b).trans (up j.val ⟨0, pos⟩ j (by simp))

theorem ratchet_round {m : Nat} (free : Fin (m + 3) → Prop) :
    Round (Ratchet free) (zoneAt 0) where
  walk := round_path id fun _ => .inl rfl
  pass := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, .last (.inl (by
    apply Fin.ext; simp only [turn]; rw [if_pos (by omega)])) rfl⟩

/-- A ratchet that can't turn back across the first gap. The other gaps do not matter. -/
theorem ratchet_oneway {m : Nat} {free : Fin (m + 3) → Prop} (stop : ¬ free ⟨0, by omega⟩) :
    OneWay (Ratchet free) (zoneAt 0) fun _ => False := by
  intro i j go h
  have hi : i.val = 1 := by
    rcases h with h | ⟨_, h⟩
    · unfold zoneAt at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · assumption
          · exact absurd h (by simp)
    · exact absurd h id
  have hj : j.val = 2 := by
    rcases go with go | ⟨go, free⟩
    · rw [go]; simp only [turn]; rw [if_pos (by omega)]; omega
    · have v := congrArg Fin.val go
      simp only [turn] at v
      split at v
      · have : j = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this] at free
        exact absurd free stop
      · omega
  have hz : zoneAt 0 j = .c := by simp [zoneAt, hj]
  rw [hz]
  exact ⟨by simp, by simp⟩

theorem ratchet_back {m : Nat} {free : Fin (m + 3) → Prop} (loose : free ⟨0, by omega⟩) :
    ∃ e f, zoneAt 0 e = .b ∧ zoneAt 0 f = .a ∧ Ratchet free e f :=
  ⟨⟨1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, .inr ⟨by
    apply Fin.ext; simp only [turn]; rw [if_pos (by omega)], loose⟩⟩

theorem loose_round (slack m : Nat) :
    Round (Loose (N := slack + 3 + m) (slack := slack)) fun e => zoneAt slack e.1 where
  walk := by
    have zero : ∀ i j : Fin (slack + 3 + m), Path (Loose (slack := slack)) (i, ⟨0, by omega⟩)
        (j, ⟨0, by omega⟩) :=
      round_path (fun i => (i, (⟨0, by omega⟩ : Fin (slack + 1)))) fun i => .inl ⟨rfl, rfl⟩
    have down : ∀ (d : Nat) (s : Fin (slack + 1)) (i : Fin (slack + 3 + m)), s.val = d →
        ∃ j : Fin (slack + 3 + m), Path (Loose (slack := slack)) (i, s) (j, ⟨0, by omega⟩) := by
      intro d
      induction d with
      | zero => intro s i h; exact ⟨i, by rw [show s = ⟨0, by omega⟩ from Fin.ext h]; exact .stay⟩
      | succ d ih =>
        intro s i h
        obtain ⟨j, p⟩ := ih ⟨d, by omega⟩ (turn i) rfl
        exact ⟨j, (Path.step .stay (.inl ⟨rfl, by simp only; omega⟩)).trans p⟩
    have up : ∀ (d : Nat) (s : Fin (slack + 1)) (i : Fin (slack + 3 + m)), s.val = d →
        ∃ j : Fin (slack + 3 + m), Path (Loose (slack := slack)) (j, ⟨0, by omega⟩) (i, s) := by
      intro d
      induction d with
      | zero => intro s i h; exact ⟨i, by rw [show s = ⟨0, by omega⟩ from Fin.ext h]; exact .stay⟩
      | succ d ih =>
        intro s i h
        obtain ⟨j, p⟩ := ih ⟨d, by omega⟩ (turn i) rfl
        exact ⟨j, p.step (.inr ⟨rfl, by simp only; omega⟩)⟩
    intro e f
    obtain ⟨i, a⟩ := down _ e.2 e.1 rfl
    obtain ⟨j, b⟩ := up _ f.2 f.1 rfl
    exact (a.trans (zero i j)).trans b
  pass := by
    have run : ∀ (d : Nat) (i : Fin (slack + 3 + m)), i.val + d = slack →
        Pass (Loose (slack := slack)) (fun e => zoneAt slack e.1) (i, ⟨0, by omega⟩)
          ((⟨slack + 1, by omega⟩ : Fin (slack + 3 + m)), (⟨0, by omega⟩ : Fin (slack + 1))) := by
      intro d
      induction d with
      | zero =>
        intro i h
        refine .last (.inl ⟨Fin.ext ?_, rfl⟩) ?_
        · simp only [turn]; rw [if_pos (by omega)]; omega
        · simp [zoneAt]
      | succ d ih =>
        intro i h
        refine .under (d := (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)) (.inl ⟨Fin.ext ?_, rfl⟩) ?_
          (ih _ (by simp only; omega))
        · simp only [turn]; rw [if_pos (by omega)]
        · simp only [zoneAt]; rw [if_neg (by omega), if_pos (by omega)]
    exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), _, rfl, run slack _ (by simp)⟩

/-- After the loose ratchet has reached `b`, its play does not let it get back to `a`. -/
theorem loose_oneway (slack m : Nat) :
    OneWay (Loose (N := slack + 3 + m) (slack := slack)) (fun e => zoneAt slack e.1)
      fun e => slack < e.1.val + e.2.val := by
  intro ⟨i, s⟩ ⟨j, t⟩ go h
  have hi : 1 ≤ i.val ∧ i.val ≤ slack + 1 ∧ slack < i.val + s.val := by
    simp only [zoneAt] at h
    split at h
    · simp at h
    · split at h
      · simp at h; omega
      · split at h
        · omega
        · simp at h
  have key : 1 ≤ j.val ∧ (j.val ≤ slack → slack < j.val + t.val) := by
    have ht := t.isLt
    rcases go with ⟨go, u⟩ | ⟨go, u⟩
    · have v := congrArg Fin.val go
      simp only [turn] at v u
      rw [if_pos (by omega)] at v
      omega
    · have v := congrArg Fin.val go
      simp only [turn] at v u
      split at v <;> omega
  constructor
  · simp only [zoneAt]
    rw [if_neg (by omega)]
    split
    · simp
    · split <;> simp
  · intro hz
    simp only [zoneAt] at hz
    rw [if_neg (by omega)] at hz
    split at hz
    · rename_i le; exact key.2 le
    · split at hz <;> simp at hz

/-- With play the loose ratchet can take back every single click. -/
theorem loose_undoes {N slack : Nat} (some : 1 ≤ slack) (s t : Fin N × Fin (slack + 1))
    (go : Loose s t) : ∃ u, u.1 = s.1 ∧ Loose t u := by
  obtain ⟨i, s⟩ := s
  obtain ⟨j, t⟩ := t
  have hs := s.isLt
  rcases go with ⟨go, u⟩ | ⟨go, u⟩ <;> simp only at go u
  · exact ⟨(i, ⟨t.val + 1, by omega⟩), rfl, .inr ⟨go, rfl⟩⟩
  · exact ⟨(i, s), rfl, .inl ⟨go, by simp only; omega⟩⟩

/-! ### Without a one-way element -/

theorem Watch.path {Go : E → E → Prop} {step : E × S → E × S → Prop} {sees : E × S → Option P}
    (moves : ∀ s t, step s t → t.1 = s.1 ∨ Go s.1 t.1) {s t : E × S} {p q : P} {k : Nat}
    (w : Watch step sees s p k t q) : Path Go s.1 t.1 := by
  induction w with
  | stay => exact .stay
  | still _ h _ ih =>
    rcases moves _ _ h with e | go
    · rw [e]; exact ih
    · exact ih.step go
  | turn _ h _ _ ih =>
    rcases moves _ _ h with e | go
    · rw [e]; exact ih
    · exact ih.step go

/-- The note says what the machine shows, if it shows something. -/
theorem Watch.true_note {step : S → S → Prop} {sees : S → Option P} {s t : S} {p q r : P}
    {k : Nat} (hs : sees s = some p) (w : Watch step sees s p k t q) (ht : sees t = some r) :
    r = q := by
  cases w with
  | stay => rw [hs] at ht; exact (Option.some.inj ht).symm
  | still _ _ e =>
    rcases e with e | e
    · rw [e] at ht; exact absurd ht (by simp)
    · rw [e] at ht; exact (Option.some.inj ht).symm
  | turn _ _ e _ => rw [e] at ht; exact (Option.some.inj ht).symm

/-- A play can be made backward with the same number of changes, if the element can get from its end
back to its start and if it can take back every step that lies on a round trip. -/
theorem Watch.back {Go : E → E → Prop} {step : E × S → E × S → Prop} {sees : E × S → Option P}
    (moves : ∀ s t, step s t → t.1 = s.1 ∨ Go s.1 t.1)
    (fair : ∀ s t, step s t → (t.1 = s.1 ∨ Go t.1 s.1) → step t s)
    (trips : ∀ e f, Go e f → Path Go f e → Go f e)
    {s t : E × S} {p q : P} {k : Nat} (hs : sees s = some p) (w : Watch step sees s p k t q) :
    Path Go t.1 s.1 → ∀ r, (sees t = none ∨ sees t = some r) →
      (r = q → Watch step sees t r k s p) ∧ (r ≠ q → Watch step sees t r (k + 1) s p) := by
  have rev : ∀ t u k q, Watch step sees s p k t q → step t u → Path Go u.1 s.1 →
      step u t ∧ Path Go t.1 s.1 := by
    intro t u k q w h back
    rcases moves _ _ h with e | go
    · exact ⟨fair _ _ h (.inl e), e ▸ back⟩
    · exact ⟨fair _ _ h (.inr (trips _ _ go (back.trans (w.path moves)))),
        (Path.step .stay go).trans back⟩
  induction w with
  | stay =>
    intro _ r hr
    have e : r = p := by
      rcases hr with hr | hr
      · rw [hs] at hr; exact absurd hr (by simp)
      · rw [hs] at hr; exact (Option.some.inj hr).symm
    exact ⟨fun _ => e ▸ .stay, fun ne => absurd e ne⟩
  | @still k t u q w h e ih =>
    intro back r _
    obtain ⟨h', b⟩ := rev _ _ _ _ w h back
    cases ht : sees t with
    | none =>
      have a := ih b r (.inl ht)
      refine ⟨fun c => ?_, fun c => ?_⟩
      · have x := (Watch.still .stay h' (.inl ht)).trans (a.1 c)
        rwa [Nat.zero_add] at x
      · have x := (Watch.still .stay h' (.inl ht)).trans (a.2 c)
        rwa [Nat.zero_add] at x
    | some q' =>
      have c := w.true_note hs ht
      subst c
      have a := (ih b q' (.inr ht)).1 rfl
      refine ⟨fun c => ?_, fun c => ?_⟩
      · subst c
        have x := (Watch.still .stay h' (.inr ht)).trans a
        rwa [Nat.zero_add] at x
      · have x := (Watch.turn .stay h' ht fun d => c d.symm).trans a
        rwa [Nat.zero_add, Nat.add_comm] at x
  | @turn k t u q r0 w h e ne ih =>
    intro back r hr
    have c : r = r0 := by
      rcases hr with hr | hr
      · rw [e] at hr; exact absurd hr (by simp)
      · rw [e] at hr; exact (Option.some.inj hr).symm
    subst c
    refine ⟨fun _ => ?_, fun d => absurd rfl d⟩
    obtain ⟨h', b⟩ := rev _ _ _ _ w h back
    cases ht : sees t with
    | none =>
      have x := (Watch.still .stay h' (.inl ht)).trans ((ih b r (.inl ht)).2 ne)
      rwa [Nat.zero_add] at x
    | some q' =>
      have c := w.true_note hs ht
      subst c
      have x := (Watch.turn .stay h' ht fun d => ne d.symm).trans ((ih b q' (.inr ht)).1 rfl)
      rwa [Nat.zero_add, Nat.add_comm] at x

/-- A machine with parts of any kind is the puzzle `Z`. `rests s p` picks the states that we look at,
and it says that `s` shows `p`. -/
structure Is (step : S → S → Prop) (sees : S → Option P) (rests : S → P → Prop)
    (Z : Puzzle P) : Prop where
  true_to : ∀ s p, rests s p → sees s = some p
  shows : ∀ p, ∃ s, rests s p
  same : ∀ s t p q k, rests s p → rests t q → (Watch step sees s p k t q ↔ Z.Route p k q)

theorem Puzzle.Route.one {Z : Puzzle P} {p q : P} (r : Z.Route p 1 q) : Z.move p q := by
  cases r with
  | move r m =>
    cases r
    exact m

/-- **Round trips need an element that goes round.** Take any machine. All of its parts may have any
shape, and many of them may move in one step. Only one element may have a one-way step: a step can be
made backward whenever the element can go back. Suppose that the element can take back every step that
lies on a round trip of the element. A snap that springs shut once and for all is such an element, and
so is any number of them together. If this machine is the puzzle `Z`, every move of `Z` that lies on
a round trip can be reversed. -/
theorem round_trips {Go : E → E → Prop} {step : E × S → E × S → Prop} {sees : E × S → Option P}
    {rests : E × S → P → Prop} {Z : Puzzle P}
    (moves : ∀ s t, step s t → t.1 = s.1 ∨ Go s.1 t.1)
    (fair : ∀ s t, step s t → (t.1 = s.1 ∨ Go t.1 s.1) → step t s)
    (trips : ∀ e f, Go e f → Path Go f e → Go f e)
    (is : Is step sees rests Z) {p q : P} {k : Nat} (m : Z.move p q) (r : Z.Route q k p) :
    Z.move q p := by
  obtain ⟨s, hs⟩ := is.shows p
  obtain ⟨t, ht⟩ := is.shows q
  have w := (is.same s t p q 1 hs ht).2 (.move .stay m)
  have v := (is.same t s q p k ht hs).2 r
  have b := (w.back moves fair trips (is.true_to _ _ hs) (v.path moves) q
    (.inr (is.true_to _ _ ht))).1 rfl
  exact ((is.same t s q p 1 ht hs).1 b).one

/-- **Without a one-way step there is no one-way move.** If every step of the machine can be made
backward, then every move of its puzzle can be reversed. -/
theorem one_way_needed {step : S → S → Prop} {sees : S → Option P} {rests : S → P → Prop}
    {Z : Puzzle P} (fair : ∀ s t, step s t → step t s) (is : Is step sees rests Z) :
    Z.Reversible := by
  intro p q m
  obtain ⟨s, hs⟩ := is.shows p
  obtain ⟨t, ht⟩ := is.shows q
  have w := (is.same s t p q 1 hs ht).2 (.move .stay m)
  -- All parts together are the rest, and the element has one stop.
  have lift : ∀ {k t q}, Watch step sees s p k t q →
      Watch (fun a b : Unit × S => step a.2 b.2) (fun a => sees a.2) ((), s) p k ((), t) q := by
    intro k t q w
    induction w with
    | stay => exact .stay
    | still _ h e ih => exact .still ih h e
    | turn _ h e ne ih => exact .turn ih h e ne
  have drop : ∀ {k} {a b : Unit × S} {p q},
      Watch (fun a b : Unit × S => step a.2 b.2) (fun a => sees a.2) a p k b q →
      Watch step sees a.2 p k b.2 q := by
    intro k a b p q w
    induction w with
    | stay => exact .stay
    | still _ h e ih => exact .still ih h e
    | turn _ h e ne ih => exact .turn ih h e ne
  have b := ((lift w).back (Go := fun _ _ => False) (fun _ _ _ => .inl (Subsingleton.elim _ _))
    (fun _ _ h _ => fair _ _ h) (fun _ _ h => absurd h id) (is.true_to _ _ hs) .stay q
    (.inr (is.true_to _ _ ht))).1 rfl
  exact ((is.same t s q p 1 ht hs).1 (drop b)).one

/-- **Play at every place spoils every one-way move.** The other parts can only see the mark `v e` of
the element, for example its angle. Suppose that after every step the element can take a step that
restores its mark. A ratchet with play that catches at any place is like this. If every legal state
of the machine counts and always shows a position, then every move of its puzzle can be reversed. -/
theorem play_spoils {V : Type} {Go : E → E → Prop} (v : E → V)
    (undoes : ∀ e f, Go e f → ∃ d, v d = v e ∧ Go f d)
    (L : V → (I → Bool) → Prop) (read : V → (I → Bool) → P) {Z : Puzzle P}
    (is : Is (Steps Go fun e => L (v e)) (fun s => some (read (v s.1) s.2))
      (fun s p => L (v s.1) s.2 ∧ read (v s.1) s.2 = p) Z) : Z.Reversible := by
  intro p q m
  obtain ⟨s, hs⟩ := is.shows p
  obtain ⟨t, ht⟩ := is.shows q
  have w := (is.same s t p q 1 hs ht).2 (.move .stay m)
  have zero : ∀ {k t q}, Watch (Steps Go fun e => L (v e))
      (fun s => some (read (v s.1) s.2)) s p k t q → (k = 0 → q = p) ∧ (k = 1 → ∃ c d,
        Steps Go (fun e => L (v e)) c d ∧ read (v c.1) c.2 = p ∧ read (v d.1) d.2 = q) := by
    intro k t q w
    induction w with
    | stay => exact ⟨fun _ => rfl, fun h => absurd h (by omega)⟩
    | still _ _ _ ih => exact ih
    | @turn k t u q r w h e _ ih =>
      refine ⟨fun h => absurd h (by omega), fun hk => ⟨t, u, h, ?_, Option.some.inj e⟩⟩
      have a := w.true_note (sees := fun s : E × (I → Bool) => some (read (v s.1) s.2)) (r := read (v t.1) t.2)
        (congrArg some hs.2) rfl
      exact a.trans (ih.1 (by omega))
  obtain ⟨c, d, ⟨lc, ld, h⟩, hc, hd⟩ := (zero w).2 rfl
  have ne : p ≠ q := fun e => Z.changes _ (e ▸ m)
  obtain ⟨b, lb, hb, back⟩ : ∃ b : E × (I → Bool), L (v b.1) b.2 ∧ read (v b.1) b.2 = p ∧
      Steps Go (fun e => L (v e)) d b := by
    rcases h with ⟨e, i, hi, rest⟩ | ⟨go, e⟩
    · exact ⟨(d.1, c.2), by rw [e]; exact lc, by rw [e]; exact hc, ld, by rw [e]; exact lc,
        .inl ⟨rfl, i, fun h => hi h.symm, fun j hj => (rest j hj).symm⟩⟩
    · obtain ⟨f, hf, go'⟩ := undoes _ _ go
      exact ⟨(f, c.2), by show L (v f) _; rw [hf]; exact lc, by show read (v f) _ = p; rw [hf]; exact hc,
        ld, by show L (v f) _; rw [hf]; exact lc,
        .inr ⟨go', e.symm⟩⟩
  exact ((is.same d b q p 1 ⟨ld, hd⟩ ⟨lb, hb⟩).1
    (.turn .stay back (congrArg some hb) ne)).one

/-! ### Every relation has a circuit -/

/-- A circuit can be made longer by one gate that reads any two wires. -/
theorem extend (C : Circuit I g) (a b : I ⊕ Fin g) : ∃ C' : Circuit I (g + 1),
    (∀ w : I ⊕ Fin g, ∃ w', ∀ x, C'.value x w' = C.value x w) ∧
      ∃ w', ∀ x, C'.value x w' = !(C.value x a && C.value x b) := by
  let back (k : Fin (g + 1)) (h : ¬ k.val < g) : I ⊕ Fin g → I ⊕ Fin k.val
    | .inl i => .inl i
    | .inr j => .inr ⟨j.val, by have := j.isLt; omega⟩
  let C' : Circuit I (g + 1) :=
    { left := fun k => if h : k.val < g then C.left ⟨k.val, h⟩ else back k h a
      right := fun k => if h : k.val < g then C.right ⟨k.val, h⟩ else back k h b
      out := .inr ⟨g, Nat.lt_succ_self g⟩ }
  have old : ∀ m (k : Fin g), k.val < m → ∀ x,
      C'.gate x ⟨k.val, by have := k.isLt; omega⟩ = C.gate x k := by
    intro m
    induction m with
    | zero => intro k h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro k h x
      have wires : ∀ w : I ⊕ Fin k.val,
          C'.value x (wire ⟨k.val, by have := k.isLt; omega⟩ w) = C.value x (wire k w) := by
        intro w
        rcases w with i | j
        · rfl
        · exact ih ⟨j.val, by have := j.isLt; omega⟩ (by simp only; omega) x
      have l : C'.left ⟨k.val, by have := k.isLt; omega⟩ = C.left k := dif_pos k.isLt
      have r : C'.right ⟨k.val, by have := k.isLt; omega⟩ = C.right k := dif_pos k.isLt
      rw [C'.gate_eq, C.gate_eq, l, r, wires, wires]
  refine ⟨C', fun w => ?_, .inr ⟨g, Nat.lt_succ_self g⟩, fun x => ?_⟩
  · rcases w with i | k
    · exact ⟨.inl i, fun _ => rfl⟩
    · exact ⟨.inr ⟨k.val, by have := k.isLt; omega⟩, old _ k (Nat.lt_succ_self _)⟩
  · have wires : ∀ w : I ⊕ Fin g, C'.value x (wire ⟨g, Nat.lt_succ_self g⟩
        (back ⟨g, Nat.lt_succ_self g⟩ (Nat.lt_irrefl g) w)) = C.value x w := by
      intro w
      rcases w with i | j
      · rfl
      · exact old _ j (Nat.lt_succ_self _) x
    show C'.gate x _ = _
    have l : C'.left ⟨g, Nat.lt_succ_self g⟩ = back _ (Nat.lt_irrefl g) a :=
      dif_neg (Nat.lt_irrefl g)
    have r : C'.right ⟨g, Nat.lt_succ_self g⟩ = back _ (Nat.lt_irrefl g) b :=
      dif_neg (Nat.lt_irrefl g)
    rw [C'.gate_eq, l, r, wires, wires]

/-- One input is fixed. -/
def fix [DecidableEq I] (i : I) (v : Bool) (x : I → Bool) (j : I) : Bool := if j = i then v else x j

/-- A function that reads only the inputs in `l` can be added to every circuit. -/
theorem add_function [DecidableEq I] (i0 : I) : ∀ (l : List I) (f : (I → Bool) → Bool),
    (∀ x y, (∀ i, i ∈ l → x i = y i) → f x = f y) → ∀ (g : Nat) (C : Circuit I g),
      ∃ (g' : Nat) (C' : Circuit I g'), (∀ w, ∃ w', ∀ x, C'.value x w' = C.value x w) ∧
        ∃ w', ∀ x, C'.value x w' = f x
  | [], f, h, g, C => by
    obtain ⟨C1, k1, n1, e1⟩ := extend C (.inl i0) (.inl i0)
    obtain ⟨C2, k2, n2, e2⟩ := extend C1 (.inl i0) n1
    obtain ⟨C3, k3, n3, e3⟩ := extend C2 n2 n2
    have yes : ∀ x, C2.value x n2 = true := by
      intro x
      rw [e2, e1]
      show (!(x i0 && !(x i0 && x i0))) = true
      cases x i0 <;> rfl
    refine ⟨_, C3, fun w => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := k1 w
      obtain ⟨b, hb⟩ := k2 a
      obtain ⟨c, hc⟩ := k3 b
      exact ⟨c, fun x => by rw [hc, hb, ha]⟩
    · cases v : f fun _ => false with
      | true =>
        obtain ⟨c, hc⟩ := k3 n2
        exact ⟨c, fun x => by rw [hc, yes, h x (fun _ => false) (by simp), v]⟩
      | false => exact ⟨n3, fun x => by rw [e3, yes, h x (fun _ => false) (by simp), v]; rfl⟩
  | i :: l, f, h, g, C => by
    have part : ∀ v, ∀ x y : I → Bool, (∀ j, j ∈ l → x j = y j) → f (fix i v x) = f (fix i v y) := by
      intro v x y same
      refine h _ _ fun j hj => ?_
      unfold fix
      by_cases e : j = i
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]
        exact same j ((List.mem_cons.1 hj).resolve_left e)
    obtain ⟨_, C1, k1, n1, e1⟩ := add_function i0 l (fun x => f (fix i true x)) (part true) g C
    obtain ⟨_, C2, k2, n2, e2⟩ := add_function i0 l (fun x => f (fix i false x)) (part false) _ C1
    obtain ⟨n1', e1'⟩ := k2 n1
    obtain ⟨C3, k3, n3, e3⟩ := extend C2 (.inl i) n1'
    obtain ⟨C4, k4, n4, e4⟩ := extend C3 (.inl i) (.inl i)
    obtain ⟨a2, ha2⟩ := k3 n2
    obtain ⟨b2, hb2⟩ := k4 a2
    obtain ⟨C5, k5, n5, e5⟩ := extend C4 n4 b2
    obtain ⟨a3, ha3⟩ := k4 n3
    obtain ⟨b3, hb3⟩ := k5 a3
    obtain ⟨C6, k6, n6, e6⟩ := extend C5 b3 n5
    refine ⟨_, C6, fun w => ?_, n6, fun x => ?_⟩
    · obtain ⟨a, ha⟩ := k1 w
      obtain ⟨b, hb⟩ := k2 a
      obtain ⟨c, hc⟩ := k3 b
      obtain ⟨d, hd⟩ := k4 c
      obtain ⟨e, he⟩ := k5 d
      obtain ⟨r, hr⟩ := k6 e
      exact ⟨r, fun x => by rw [hr, he, hd, hc, hb, ha]⟩
    · rw [e6, hb3, ha3, e3, e1', e1, e5, e4, hb2, ha2, e2]
      show (!(!(x i && f (fix i true x)) && !(!(x i && x i) && f (fix i false x)))) = f x
      have same : f (fix i (x i) x) = f x := h _ _ fun j _ => by
        unfold fix
        by_cases e : j = i
        · rw [if_pos e, e]
        · rw [if_neg e]
      cases v : x i with
      | true => rw [v] at same; rw [same]; cases f x <;> simp
      | false => rw [v] at same; rw [same]; cases f x <;> simp

/-- The answer wire does not matter for the gates. -/
theorem other_out (C : Circuit I g) (o : I ⊕ Fin g) (x : I → Bool) (w : I ⊕ Fin g) :
    ({ C with out := o } : Circuit I g).value x w = C.value x w := by
  have gates : ∀ m (k : Fin g), k.val < m →
      ({ C with out := o } : Circuit I g).gate x k = C.gate x k := by
    intro m
    induction m with
    | zero => intro k h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro k h
      have wires : ∀ w : I ⊕ Fin k.val,
          ({ C with out := o } : Circuit I g).value x (wire k w) = C.value x (wire k w) := by
        intro w
        rcases w with i | j
        · rfl
        · exact ih _ (by simp only; omega)
      rw [Circuit.gate_eq, Circuit.gate_eq, wires, wires]
  rcases w with i | k
  · rfl
  · exact gates _ k (Nat.lt_succ_self _)

/-- **Every relation between words has a circuit.** -/
theorem circuit_of (pos : 0 < n) (R : (Fin n → Bool) → (Fin n → Bool) → Prop) :
    ∃ (g : Nat) (C : Circuit (Fin n ⊕ Fin n) g), ∀ x y, C.Accepts x y ↔ R x y := by
  have cl : ∀ q : Prop, Decidable q := Classical.propDecidable
  obtain ⟨g, C, _, w, e⟩ := add_function (I := Fin n ⊕ Fin n) (.inl ⟨0, pos⟩)
    ((fins n).map .inl ++ (fins n).map .inr)
    (fun x => @decide (R (fun i => x (.inl i)) fun i => x (.inr i)) (cl _))
    (fun x y h => by
      have a : (fun i => x (.inl i)) = fun i => y (.inl i) := funext fun i =>
        h _ (List.mem_append.2 (.inl (List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩)))
      have b : (fun i => x (.inr i)) = fun i => y (.inr i) := funext fun i =>
        h _ (List.mem_append.2 (.inr (List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩)))
      simp only [a, b]) 0
    { left := fun k => k.elim0, right := fun k => k.elim0, out := .inl (.inl ⟨0, pos⟩) }
  refine ⟨g, { C with out := w }, fun x y => ?_⟩
  unfold Circuit.Accepts
  rw [other_out, e]
  exact @decide_eq_true_iff _ (cl _)

/-! ### Main theorems -/

/-- Everything in one place. `Machine Go F read Z`: the machine has the element with the steps `Go`
and two-position pieces, and `F` lists its rules. Every legal state shows a position, all positions
are shown, and between any two legal states there is a play that changes the shown position exactly
`k` times if and only if the puzzle has a solution with `k` moves. -/
def Machine (Go : E → E → Prop) (F : List (List (Choice E I))) (read : E → (I → Bool) → P)
    (Z : Puzzle P) : Prop :=
  Is (Steps Go (Meets F)) (fun s => some (read s.1 s.2))
    (fun s p => Meets F s.1 s.2 ∧ read s.1 s.2 = p) Z

theorem meets_law (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) :
    Meets (rules C z) = Law C z := by
  funext e s
  exact propext rules_legal

/-- What the machine reads when the element is never under way. -/
def readOf (name : (Fin n → Bool) → P) (z : E → Zone) (e : E) (s : Piece n g → Bool) : P :=
  if z e = .b then name (wordY s) else name (wordX s)

/-- **One element with one one-way step on a round trip.** The element may be anything with stops
that can be reached from each other. It has one step from a stop `d` to a stop `e` that it can't take
back directly. Then for every circuit that tells the moves of a puzzle on words of `n` bits the
machine is this puzzle. The machine has the element, 4 n + 2 g + 2 pieces and 6 n + 3 g + 3 rules with
at most three choices each. The circuit may also say yes to two words with the same name. -/
theorem one_step_plays [DecidableEq E] {Go : E → E → Prop} (round : ∀ e f, Path Go e f) {d e : E}
    (go : Go d e) (no : ¬ Go e d) {C : Circuit (Fin n ⊕ Fin n) g} {name : (Fin n → Bool) → P}
    {Z : Puzzle P} (tells : Tells C (fun _ => True) name Z) (shows : ∀ p, ∃ u, name u = p) :
    ∃ read, Machine Go (rules C fun i => if i = d then .a else if i = e then .b else .c) read Z := by
  have ne : e ≠ d := fun h => no (h ▸ go)
  obtain ⟨z, hz⟩ : ∃ z : E → Zone, z = fun i => if i = d then .a else if i = e then .b else .c :=
    ⟨_, rfl⟩
  have za : ∀ i, z i = .a → i = d := by
    intro i h
    rw [hz] at h
    simp only at h
    split at h
    · assumption
    · split at h <;> simp at h
  have zb : ∀ i, z i = .b → i = e := by
    intro i h
    rw [hz] at h
    simp only at h
    split at h
    · simp at h
    · split at h
      · assumption
      · simp at h
  have zw : ∀ i, z i ≠ .w := by
    intro i h
    rw [hz] at h
    simp only at h
    split at h
    · simp at h
    · split at h <;> simp at h
  have r : Round Go z := ⟨round, d, e, by rw [hz]; exact if_pos rfl, .last go (by
    rw [hz]; simp [ne])⟩
  have o : OneWay Go z fun _ => False := by
    intro i j step h
    rcases h with h | ⟨_, h⟩
    · rw [zb i h] at step
      exact ⟨fun h' => no (za j h' ▸ step), fun h' => absurd h' (zw j)⟩
    · exact absurd h id
  have see : (fun s : E × (Piece n g → Bool) => some (readOf name z s.1 s.2)) = sees name z := by
    funext s
    unfold sees readOf
    cases hs : z s.1
    · rfl
    · exact absurd hs (zw _)
    · rfl
    · rfl
  have rest : ∀ s p, Meets (rules C z) s.1 s.2 → readOf name z s.1 s.2 = p →
      Rests C (fun _ => True) name z s p := by
    intro s p h h'
    refine ⟨rules_legal.1 h, ?_⟩
    unfold readOf at h'
    cases hs : z s.1
    · exact ⟨_, rfl, trivial, by rw [← h', hs]; rfl⟩
    · exact absurd hs (zw _)
    · exact ⟨_, rfl, trivial, by rw [← h', hs]; rfl⟩
    · exact ⟨_, rfl, trivial, by rw [← h', hs]; rfl⟩
  rw [← hz]
  refine ⟨readOf name z, ⟨fun s p h => congrArg some h.2, fun p => ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := shows p
    exact ⟨(d, full C u), rules_legal.2 (full_legal (tells.self trivial) _), by
      unfold readOf; split <;> exact hu⟩
  · intro s t p q k hs ht
    rw [see, meets_law]
    exact element_plays r o tells (fun p => (shows p).imp fun _ h => ⟨trivial, h⟩)
      (rest s p hs.1 hs.2) (rest t q ht.1 ht.2) k

open Classical in
/-- The word that stands for the position number `p` of the list. Only one bit is on. -/
noncomputable def code [Listed P] (p : P) (i : Fin (size P)) : Bool :=
  decide ((Listed.all : List P).get i = p)

open Classical in
/-- Every finite puzzle with at least one position has words and a circuit. -/
theorem every_circuit [Listed P] (p0 : P) (Z : Puzzle P) :
    ∃ (n g : Nat) (C : Circuit (Fin n ⊕ Fin n) g) (name : (Fin n → Bool) → P),
      Tells C (fun _ => True) name Z ∧ ∀ p, ∃ u, name u = p := by
  have ex : ∀ x : Fin (size P) → Bool, ∃ p, (∃ q, x = code q) → x = code p := by
    intro x
    by_cases h : ∃ q, x = code q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨p0, fun h' => absurd h' h⟩
  have inj : ∀ p q : P, code p = code q → p = q := by
    intro p q h
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (Listed.complete p)
    have a : code p i = true := by
      unfold code
      exact decide_eq_true hi
    rw [h] at a
    unfold code at a
    exact hi.symm.trans (of_decide_eq_true a)
  have pos : 0 < size P := List.length_pos_of_mem (Listed.complete p0)
  let name : (Fin (size P) → Bool) → P := fun x => (ex x).choose
  obtain ⟨g, C, hC⟩ := circuit_of pos fun x y => name x = name y ∨ Z.move (name x) (name y)
  refine ⟨_, g, C, name, fun x y => ?_, fun p => ⟨code p, ?_⟩⟩
  · rw [hC]; simp
  · exact (inj _ _ ((ex (code p)).choose_spec ⟨p, rfl⟩)).symm

/-- **One ratchet plays every finite puzzle.** The ratchet has at least three stops. It can't turn
back across the first gap. Whether it can turn back across the others does not matter. For every
finite puzzle, with one-way moves or not, there are two-position pieces and rules with at most three
choices each such that the machine is this puzzle. -/
theorem one_ratchet [Listed P] (p0 : P) (Z : Puzzle P) {m : Nat} {free : Fin (m + 3) → Prop}
    (stop : ¬ free ⟨0, by omega⟩) :
    ∃ (n g : Nat) (F : List (List (Choice (Fin (m + 3)) (Piece n g))))
      (read : Fin (m + 3) → (Piece n g → Bool) → P),
      (∀ c, c ∈ F → c.length ≤ 3) ∧ Machine (Ratchet free) F read Z := by
  obtain ⟨n, g, C, name, tells, shows⟩ := every_circuit p0 Z
  have no : ¬ Ratchet free (turn ⟨0, by omega⟩ : Fin (m + 3)) ⟨0, by omega⟩ := by
    intro h
    rcases h with h | ⟨_, h⟩
    · have v := congrArg Fin.val h
      simp [turn] at v
    · exact stop h
  obtain ⟨read, h⟩ := one_step_plays (Go := Ratchet free) (ratchet_round free).walk
    (.inl rfl) no tells shows
  exact ⟨n, g, _, read, rules_small _ _, h⟩

/-! ### Which elements are enough? -/

/-- Only the stops in `K` are used. -/
def inside {K : E → Prop} [DecidablePred K] : Choice {e // K e} I → Choice E I
  | .inl A => .inl fun e => if h : K e then A ⟨e, h⟩ else false
  | .inr l => .inr l

/-- The rules for the element that is kept in `K`. One more rule keeps it there. -/
def kept (K : E → Prop) [DecidablePred K] (F : List (List (Choice {e // K e} I))) :
    List (List (Choice E I)) :=
  [.inl fun e => decide (K e)] :: F.map fun c => c.map inside

theorem kept_meets {K : E → Prop} [DecidablePred K] {F : List (List (Choice {e // K e} I))}
    {e : E} {s : I → Bool} : Meets (kept K F) e s ↔ ∃ h : K e, Meets F ⟨e, h⟩ s := by
  have met : ∀ (h : K e) (l : Choice {e // K e} I), (inside l).Met e s ↔ l.Met ⟨e, h⟩ s := by
    intro h l
    rcases l with A | l
    · show (if h : K e then A ⟨e, h⟩ else false) = true ↔ _
      rw [dif_pos h]; exact Iff.rfl
    · exact Iff.rfl
  constructor
  · intro h
    obtain ⟨l, hl, m⟩ := h _ (List.mem_cons_self _ _)
    rw [List.mem_singleton] at hl
    subst hl
    have hK : K e := of_decide_eq_true m
    refine ⟨hK, fun c hc => ?_⟩
    obtain ⟨l, hl, m⟩ := h (c.map inside) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    obtain ⟨l', hl', e'⟩ := List.mem_map.1 hl
    exact ⟨l', hl', (met hK l').1 (e' ▸ m)⟩
  · intro ⟨hK, h⟩ c hc
    rcases List.mem_cons.1 hc with hc | hc
    · subst hc
      exact ⟨_, List.mem_singleton.2 rfl, decide_eq_true hK⟩
    · obtain ⟨c', hc', e'⟩ := List.mem_map.1 hc
      subst e'
      obtain ⟨l, hl, m⟩ := h c' hc'
      exact ⟨inside l, List.mem_map.2 ⟨l, hl, rfl⟩, (met hK l).2 m⟩

/-- A machine for the part of the element inside `K` is a machine for the whole element. -/
theorem kept_machine {K : E → Prop} [DecidablePred K] {Go : E → E → Prop}
    {F : List (List (Choice {e // K e} I))} {read : {e // K e} → (I → Bool) → P} {Z : Puzzle P}
    (p0 : P) (h : Machine (fun a b : {e // K e} => Go a.1 b.1) F read Z) :
    Machine Go (kept K F) (fun e s => if h : K e then read ⟨e, h⟩ s else p0) Z := by
  have see : ∀ (e : {e // K e}) (s : I → Bool),
      (if h : K e.1 then read ⟨e.1, h⟩ s else p0) = read e s := fun e s => dif_pos e.2
  refine ⟨fun s p h => congrArg some h.2, fun p => ?_, ?_⟩
  · obtain ⟨⟨e, s⟩, a, b⟩ := h.shows p
    exact ⟨(e.1, s), kept_meets.2 ⟨e.2, a⟩, (see e s).trans b⟩
  · intro ⟨e, s⟩ ⟨f, t⟩ p q k hs ht
    obtain ⟨ke, ms⟩ := kept_meets.1 hs.1
    obtain ⟨kf, mt⟩ := kept_meets.1 ht.1
    have hs' : read ⟨e, ke⟩ s = p := (see ⟨e, ke⟩ s).symm.trans hs.2
    have ht' : read ⟨f, kf⟩ t = q := (see ⟨f, kf⟩ t).symm.trans ht.2
    refine Iff.trans ⟨fun w => ?_, fun w => ?_⟩
      (h.same (⟨e, ke⟩, s) (⟨f, kf⟩, t) p q k ⟨ms, hs'⟩ ⟨mt, ht'⟩)
    · have lift : ∀ {k} {t : E × (I → Bool)} {q}, Watch (Steps Go (Meets (kept K F)))
          (fun s => some (if h : K s.1 then read ⟨s.1, h⟩ s.2 else p0)) (e, s) p k t q →
          ∃ h : K t.1, Watch (Steps (fun a b : {e // K e} => Go a.1 b.1) (Meets F))
            (fun s => some (read s.1 s.2)) (⟨e, ke⟩, s) p k (⟨t.1, h⟩, t.2) q := by
        intro k t q w
        induction w with
        | stay => exact ⟨ke, .stay⟩
        | @still k t u q _ h v ih =>
          obtain ⟨kt, w⟩ := ih
          obtain ⟨a, b, c⟩ := h
          obtain ⟨_, a⟩ := kept_meets.1 a
          obtain ⟨ku, b⟩ := kept_meets.1 b
          refine ⟨ku, .still w ⟨a, b, ?_⟩ (.inr ?_)⟩
          · rcases c with ⟨c, d⟩ | c
            · exact .inl ⟨Subtype.ext c, d⟩
            · exact .inr c
          · rcases v with v | v
            · exact absurd v (by simp)
            · rw [← v]; exact congrArg some (see ⟨u.1, ku⟩ u.2).symm
        | @turn k t u q r _ h v ne ih =>
          obtain ⟨kt, w⟩ := ih
          obtain ⟨a, b, c⟩ := h
          obtain ⟨_, a⟩ := kept_meets.1 a
          obtain ⟨ku, b⟩ := kept_meets.1 b
          refine ⟨ku, .turn w ⟨a, b, ?_⟩ ?_ ne⟩
          · rcases c with ⟨c, d⟩ | c
            · exact .inl ⟨Subtype.ext c, d⟩
            · exact .inr c
          · rw [← v]; exact congrArg some (see ⟨u.1, ku⟩ u.2).symm
      exact (lift w).2
    · have drop : ∀ {k} {t : {e // K e} × (I → Bool)} {q},
          Watch (Steps (fun a b : {e // K e} => Go a.1 b.1) (Meets F))
            (fun s => some (read s.1 s.2)) (⟨e, ke⟩, s) p k t q →
          Watch (Steps Go (Meets (kept K F)))
            (fun s => some (if h : K s.1 then read ⟨s.1, h⟩ s.2 else p0)) (e, s) p k
              (t.1.1, t.2) q := by
        intro k t q w
        induction w with
        | stay => exact .stay
        | @still k t u q _ h v ih =>
          refine .still ih ⟨kept_meets.2 ⟨t.1.2, h.1⟩, kept_meets.2 ⟨u.1.2, h.2.1⟩, ?_⟩
            (.inr ?_)
          · rcases h.2.2 with ⟨c, d⟩ | c
            · exact .inl ⟨congrArg Subtype.val c, d⟩
            · exact .inr c
          · rcases v with v | v
            · exact absurd v (by simp)
            · rw [← v]; exact congrArg some (see u.1 u.2)
        | @turn k t u q r _ h v ne ih =>
          refine .turn ih ⟨kept_meets.2 ⟨t.1.2, h.1⟩, kept_meets.2 ⟨u.1.2, h.2.1⟩, ?_⟩ ?_ ne
          · rcases h.2.2 with ⟨c, d⟩ | c
            · exact .inl ⟨congrArg Subtype.val c, d⟩
            · exact .inr c
          · rw [← v]; exact congrArg some (see u.1 u.2)
      exact drop w

/-- The element is enough for every finite puzzle: with its help two-position pieces with rules of at
most three choices can be made that are this puzzle. -/
def Enough (Go : E → E → Prop) : Prop :=
  ∀ (P : Type) [Listed P] (_ : P) (Z : Puzzle P), ∃ (I : Type) (_ : Listed I)
    (F : List (List (Choice E I))) (read : E → (I → Bool) → P),
    (∀ c, c ∈ F → c.length ≤ 3) ∧ Machine Go F read Z

/-- Three positions in a ring, and every move goes forward. -/
def ring : Puzzle (Fin 3) where
  move i j := j = turn i
  changes i h := by
    have v := congrArg Fin.val h
    simp only [turn] at v
    split at v <;> omega

instance : Listed (Fin n) := ⟨fins n, fins_complete n⟩

/-- **Exactly which elements are enough.** An element is enough for every finite puzzle if and only if
it has a step that it can't take back directly, but from which it can get back to where it was. So
one such step is enough, and nothing weaker is. An element without such a step does not even make
the ring of three positions. -/
theorem enough_iff {Go : E → E → Prop} :
    Enough Go ↔ ∃ d e, Go d e ∧ ¬ Go e d ∧ Path Go e d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have trips : ∀ e f, Go e f → Path Go f e → Go f e := fun e f a b =>
      Classical.byContradiction fun c => no ⟨e, f, a, c, b⟩
    obtain ⟨I, _, F, read, _, is⟩ := h (Fin 3) 0 ring
    have fair : ∀ s t, Steps Go (Meets F) s t → (t.1 = s.1 ∨ Go t.1 s.1) →
        Steps Go (Meets F) t s := by
      intro s t ⟨a, b, c⟩ back
      refine ⟨b, a, ?_⟩
      rcases c with ⟨e, i, hi, rest⟩ | ⟨go, e⟩
      · exact .inl ⟨e.symm, i, fun h => hi h.symm, fun j hj => (rest j hj).symm⟩
      · rcases back with back | back
        · exact .inr ⟨by rw [back] at go ⊢; exact go, e.symm⟩
        · exact .inr ⟨back, e.symm⟩
    have m := round_trips (k := 2) (fun s t h => h.2.2.elim (fun a => .inl a.1) fun a => .inr a.1)
      fair trips is (show ring.move 0 1 from rfl)
      (.move (.move .stay (show ring.move 1 2 from rfl)) (show ring.move 2 0 from rfl))
    exact absurd (congrArg Fin.val (show (0 : Fin 3) = turn 1 from m)) (by decide)
  · intro ⟨d, e, go, no, back⟩ P _ p0 Z
    have cl : DecidablePred fun f => Path Go d f ∧ Path Go f d := fun _ => Classical.propDecidable _
    have de : DecidableEq {f // Path Go d f ∧ Path Go f d} := fun _ _ => Classical.propDecidable _
    have walk : ∀ a b : {f // Path Go d f ∧ Path Go f d},
        Path (fun a b : {f // Path Go d f ∧ Path Go f d} => Go a.1 b.1) a b := by
      intro a b
      have go : ∀ f, Path Go a.1 f → (hf : Path Go f d) →
          ∃ h : Path Go d f ∧ Path Go f d,
            Path (fun a b : {f // Path Go d f ∧ Path Go f d} => Go a.1 b.1) a ⟨f, h⟩ := by
        intro f w
        induction w with
        | stay => intro _; exact ⟨a.2, .stay⟩
        | @step f h _ s ih =>
          intro hh
          obtain ⟨hf, w'⟩ := ih ((Path.step .stay s).trans hh)
          exact ⟨⟨hf.1.step s, hh⟩, w'.step s⟩
      exact (go b.1 (a.2.2.trans b.2.1) b.2.2).2
    obtain ⟨n, g, C, name, tells, shows⟩ := every_circuit p0 Z
    obtain ⟨read, is⟩ := one_step_plays (d := ⟨d, .stay, .stay⟩) (e := ⟨e, .step .stay go, back⟩)
      walk go no tells shows
    refine ⟨Piece n g, inferInstance, _, _, ?_, kept_machine p0 is⟩
    intro c hc
    rcases List.mem_cons.1 hc with hc | hc
    · subst hc; simp
    · obtain ⟨c', hc', e'⟩ := List.mem_map.1 hc
      subst e'
      rw [List.length_map]
      exact rules_small _ _ c' hc'

/-- Snaps are not enough, however many there are. `k` snaps are open at first. Each of them springs
shut once and never opens again. -/
theorem snaps_fail (k : Nat) :
    ¬ Enough (E := Fin k → Bool) fun s t => ∃ i, s i = false ∧ t i = true ∧ ∀ j, j ≠ i → t j = s j := by
  intro h
  obtain ⟨d, e, ⟨i, a, b, _⟩, _, back⟩ := enough_iff.1 h
  have keep : ∀ {s t : Fin k → Bool}, Path (fun s t => ∃ i, s i = false ∧ t i = true ∧
      ∀ j, j ≠ i → t j = s j) s t → s i = true → t i = true := by
    intro s t w
    induction w with
    | stay => exact id
    | step _ h ih =>
      intro on
      obtain ⟨j, _, hj, rest⟩ := h
      by_cases e : i = j
      · rw [e]; exact hj
      · rw [rest i e]; exact ih on
  rw [keep back b] at a
  exact absurd a (by simp)

/-- Two stops are not enough, whatever the element can do. -/
theorem two_stops_fail (Go : Bool → Bool → Prop) : ¬ Enough Go := by
  intro h
  obtain ⟨d, e, go, no, back⟩ := enough_iff.1 h
  have ne : d ≠ e := fun h => no (h ▸ go)
  have far : ∀ f, Path Go e f → f = e ∨ Go e d := by
    intro f w
    induction w with
    | stay => exact .inl rfl
    | @step f h _ s ih =>
      rcases ih with ih | ih
      · by_cases c : h = e
        · exact .inl c
        · have : h = d := by revert ne c; cases h <;> cases d <;> cases e <;> simp
          rw [ih, this] at s
          exact .inr s
      · exact .inr ih
  exact (far d back).elim ne no

/-- **How much play may a ratchet have?** A loose ratchet can back up by `slack` stops from the
furthest stop that it has reached, wherever this is. With `slack + 3` stops or more it still plays
every finite puzzle, if the machine shows nothing while the ratchet is in the first `slack` stops
after stop 0. `Is` counts how often the last position that was shown changes. -/
theorem loose_ratchet [Listed P] (p0 : P) (Z : Puzzle P) (slack m : Nat) :
    ∃ (n g : Nat) (C : Circuit (Fin n ⊕ Fin n) g) (name : (Fin n → Bool) → P),
      Is (Steps (Loose (N := slack + 3 + m) (slack := slack))
          (Meets (rules C fun e => zoneAt slack e.1)))
        (sees name fun e => zoneAt slack e.1)
        (Rests C (fun _ => True) name fun e => zoneAt slack e.1) Z := by
  obtain ⟨n, g, C, name, tells, shows⟩ := every_circuit p0 Z
  refine ⟨n, g, C, name, fun s p h => ?_, fun p => ?_, fun s t p q k hs ht => ?_⟩
  · obtain ⟨_, u, e, _, hu⟩ := h
    unfold sees
    rw [e]
    exact congrArg some hu
  · obtain ⟨u, hu⟩ := shows p
    exact ⟨((⟨0, by omega⟩, ⟨0, by omega⟩), full C u), full_legal (tells.self trivial) _, u, rfl,
      trivial, hu⟩
  · rw [meets_law]
    exact element_plays (loose_round slack m) (loose_oneway slack m) tells
      (fun p => (shows p).imp fun _ h => ⟨trivial, h⟩) hs ht k

/-- With play of one stop or more, a loose ratchet fails if all legal states count and every state
shows a position. -/
theorem loose_fails {N slack : Nat} (some : 1 ≤ slack) (F : List (List (Choice (Fin N) I)))
    (read : Fin N → (I → Bool) → P) {Z : Puzzle P}
    (is : Is (Steps (Loose (N := N) (slack := slack)) fun e => Meets F e.1)
      (fun s => Option.some (read s.1.1 s.2))
      (fun s p => Meets F s.1.1 s.2 ∧ read s.1.1 s.2 = p) Z) : Z.Reversible :=
  play_spoils Prod.fst (fun e f go => loose_undoes some e f go) (Meets F) read is

/-! ### Shafts

Every piece becomes a shaft with two places, and the element becomes the ratcheted shaft. Every rule
becomes one more shaft. It has three places on a circle, one for each choice, and a short rule
repeats its choices. The only law left is about pairs of shafts that cross: a rule shaft can't point
at a choice while the shaft that the choice names stands wrong. `crossed_shafts.md` builds fans with
exactly this law and shows that continuous turning does nothing else. -/

/-- The choice at which a rule shaft points in place `k`. -/
def pick (c : List (Choice E I)) (k : Fin 3) : Option (Choice E I) := c[k.val % c.length]?

/-- Where all shafts stand: the ratcheted shaft, the shafts of the pieces, and the rule shafts. -/
abbrev Stand (E I : Type) (M : Nat) := E × (I → Bool) × (Fin M → Fin 3)

/-- No two fans meet. Every condition names one rule shaft and one other shaft. -/
def Fits (F : List (List (Choice E I))) (a : Stand E I F.length) : Prop :=
  ∀ r, ∃ l, pick (F.get r) (a.2.2 r) = some l ∧ l.Met a.1 a.2.1

/-- One shaft turns to a neighboring place: the ratcheted shaft as `Go` allows, the shaft of a piece
half a turn, or a rule shaft to one of its two other places. All three places are neighbors. -/
def Turns (Go : E → E → Prop) (F : List (List (Choice E I))) (a b : Stand E I F.length) : Prop :=
  Fits F a ∧ Fits F b ∧
    ((b.2.2 = a.2.2 ∧ ((b.1 = a.1 ∧ OneMove a.2.1 b.2.1) ∨ (Go a.1 b.1 ∧ b.2.1 = a.2.1))) ∨
      (b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ ∃ r, b.2.2 r ≠ a.2.2 r ∧ ∀ j, j ≠ r → b.2.2 j = a.2.2 j))

/-- A rule names every part at most once, apart from repetitions. -/
def Single (c : List (Choice E I)) : Prop :=
  (∀ A B, Sum.inl A ∈ c → Sum.inl B ∈ c → A = B) ∧
    ∀ i v w, Sum.inr (i, v) ∈ c → Sum.inr (i, w) ∈ c → v = w

theorem pick_mem {c : List (Choice E I)} {k : Fin 3} {l : Choice E I} (h : pick c k = some l) :
    l ∈ c := by
  unfold pick at h
  exact List.mem_iff_get?.2 ⟨_, by rw [List.get?_eq_getElem?]; exact h⟩

theorem pick_all {c : List (Choice E I)} (small : c.length ≤ 3) {l : Choice E I} (h : l ∈ c) :
    ∃ k, pick c k = some l := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  have lt := i.isLt
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  unfold pick
  simp only
  rw [Nat.mod_eq_of_lt lt, List.getElem?_eq_getElem lt]
  exact congrArg some hi

section shafts

variable {Go : E → E → Prop} {F : List (List (Choice E I))} {see : E × (I → Bool) → Option P}

theorem Fits.meets {a : Stand E I F.length} (h : Fits F a) : Meets F a.1 a.2.1 := by
  intro c hc
  obtain ⟨r, hr⟩ := List.mem_iff_get.1 hc
  obtain ⟨l, hl, m⟩ := h r
  exact ⟨l, hr ▸ pick_mem hl, m⟩

/-- If one step joins two legal states, every rule has a choice that is met before and after. -/
theorem shared (single : ∀ c, c ∈ F → Single c) {s t : E × (I → Bool)}
    (h : Steps Go (Meets F) s t) {c : List (Choice E I)} (hc : c ∈ F) :
    ∃ l, l ∈ c ∧ l.Met s.1 s.2 ∧ l.Met t.1 t.2 := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨l, hl, m⟩ := a c hc
  obtain ⟨l', hl', m'⟩ := b c hc
  rcases h with ⟨e, i, hi, rest⟩ | ⟨_, e⟩
  · rcases l with A | ⟨j, v⟩
    · exact ⟨_, hl, m, by rw [e]; exact m⟩
    · by_cases hj : j = i
      · rcases l' with A | ⟨j', v'⟩
        · exact ⟨_, hl', by rw [e] at m'; exact m', m'⟩
        · by_cases hj' : j' = i
          · subst hj; subst hj'
            have q := (single c hc).2 _ _ _ hl hl'
            subst q
            exact ⟨_, hl, m, m'⟩
          · exact ⟨_, hl', (rest j' hj').symm.trans m', m'⟩
      · exact ⟨_, hl, m, (rest j hj).trans m⟩
  · rcases l with A | ⟨j, v⟩
    · rcases l' with B | ⟨j', v'⟩
      · have q := (single c hc).1 _ _ hl hl'
        subst q
        exact ⟨_, hl, m, m'⟩
      · exact ⟨_, hl', by rw [e] at m'; exact m', m'⟩
    · exact ⟨_, hl, m, by rw [e]; exact m⟩

/-- What the box shows does not depend on the rule shafts. -/
def look (see : E × (I → Bool) → Option P) (a : Stand E I F.length) : Option P := see (a.1, a.2.1)

/-- The rule shafts can be turned one after the other while all other shafts rest. -/
theorem arrange {e : E} {s : I → Bool} {b d : Fin F.length → Fin 3} {p : P}
    (hb : Fits F (e, s, b)) (hd : Fits F (e, s, d)) (hp : see (e, s) = none ∨ see (e, s) = some p) :
    Watch (Turns Go F) (look see) (e, s, b) p 0 (e, s, d) p := by
  have go : ∀ m, m ≤ F.length → Watch (Turns Go F) (look see) (e, s, b) p 0
      (e, s, fun r => if r.val < m then d r else b r) p := by
    have fits : ∀ m, Fits F (e, s, fun r => if r.val < m then d r else b r) := by
      intro m r
      show ∃ l, pick _ (if r.val < m then d r else b r) = some l ∧ _
      by_cases h : r.val < m
      · rw [if_pos h]; exact hd r
      · rw [if_neg h]; exact hb r
    intro m
    induction m with
    | zero => intro _; simpa using Watch.stay
    | succ m ih =>
      intro lt
      have a := ih (by omega)
      have rest : ∀ j : Fin F.length, j ≠ ⟨m, lt⟩ → (if j.val < m + 1 then d j else b j) =
          if j.val < m then d j else b j := by
        intro j hj
        have : j.val ≠ m := fun h => hj (Fin.ext h)
        by_cases h : j.val < m
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      by_cases same : d ⟨m, lt⟩ = b ⟨m, lt⟩
      · have q : (fun r : Fin F.length => if r.val < m + 1 then d r else b r) =
            fun r => if r.val < m then d r else b r := by
          funext j
          by_cases hj : j = ⟨m, lt⟩
          · subst hj
            simp only
            rw [if_pos (by omega), if_neg (by omega), same]
          · exact rest j hj
        rw [q]; exact a
      · refine .still a ⟨fits m, fits (m + 1), .inr ⟨rfl, rfl, ⟨m, lt⟩, ?_, rest⟩⟩ hp
        simp only
        rw [if_pos (by omega), if_neg (by omega)]
        exact same
  have a := go F.length (Nat.le_refl _)
  have q : (fun r : Fin F.length => if r.val < F.length then d r else b r) = d :=
    funext fun r => if_pos r.isLt
  rw [q] at a
  exact a

/-- **The shafts are the machine.** Between two standings of the shafts that fit there is a play with
exactly `k` changes of what is shown if and only if the machine has one between the two states. -/
theorem shafts_play (small : ∀ c, c ∈ F → c.length ≤ 3) (single : ∀ c, c ∈ F → Single c)
    {a b : Stand E I F.length} {p q : P} {k : Nat} (ha : Fits F a) (hb : Fits F b)
    (hp : see (a.1, a.2.1) = some p) :
    Watch (Turns Go F) (look see) a p k b q ↔
      Watch (Steps Go (Meets F)) see (a.1, a.2.1) p k (b.1, b.2.1) q := by
  constructor
  · intro w
    clear hb
    induction w with
    | stay => exact .stay
    | @still k t u q _ h v ih =>
      obtain ⟨x, y, h | ⟨h1, h2, _⟩⟩ := h
      · exact .still ih ⟨x.meets, y.meets, h.2⟩ v
      · rw [h1, h2]; exact ih
    | @turn k t u q r _ h v ne ih =>
      obtain ⟨x, y, h | ⟨h1, h2, _⟩⟩ := h
      · exact .turn ih ⟨x.meets, y.meets, h.2⟩ v ne
      · unfold look at v
        rw [h1, h2] at v
        exact absurd (ih.true_note hp v) ne
  · intro w
    obtain ⟨e, s, b0⟩ := a
    obtain ⟨f, t, d⟩ := b
    simp only at w hp ⊢
    have all : ∀ {k} {t : E × (I → Bool)} {q}, Watch (Steps Go (Meets F)) see (e, s) p k t q →
        (see t = none ∨ see t = some q) ∧ ∃ d, Fits F (t.1, t.2, d) ∧
          Watch (Turns Go F) (look see) (e, s, b0) p k (t.1, t.2, d) q := by
      intro k t q w
      have both : ∀ {t u : E × (I → Bool)}, Steps Go (Meets F) t u →
          ∃ d, Fits F (t.1, t.2, d) ∧ Fits F (u.1, u.2, d) := by
        intro t u h
        have ch : ∀ r : Fin F.length, ∃ k l, pick (F.get r) k = some l ∧ l.Met t.1 t.2 ∧
            l.Met u.1 u.2 := by
          intro r
          obtain ⟨l, hl, m, m'⟩ := shared single h (List.get_mem F r.val r.isLt)
          obtain ⟨k, hk⟩ := pick_all (small _ (List.get_mem F r.val r.isLt)) hl
          exact ⟨k, l, hk, m, m'⟩
        refine ⟨fun r => (ch r).choose, fun r => ?_, fun r => ?_⟩
        · obtain ⟨l, h1, h2, _⟩ := (ch r).choose_spec
          exact ⟨l, h1, h2⟩
        · obtain ⟨l, h1, _, h3⟩ := (ch r).choose_spec
          exact ⟨l, h1, h3⟩
      induction w with
      | stay => exact ⟨.inr hp, b0, ha, .stay⟩
      | @still k t u q _ h v ih =>
        obtain ⟨note, d, hd, w⟩ := ih
        obtain ⟨d', h1, h2⟩ := both h
        exact ⟨v, d', h2, .still (w.trans (arrange hd h1 note)) ⟨h1, h2, .inl ⟨rfl, h.2.2⟩⟩ v⟩
      | @turn k t u q r _ h v ne ih =>
        obtain ⟨note, d, hd, w⟩ := ih
        obtain ⟨d', h1, h2⟩ := both h
        exact ⟨.inr v, d', h2,
          .turn (w.trans (arrange hd h1 note)) ⟨h1, h2, .inl ⟨rfl, h.2.2⟩⟩ v ne⟩
    obtain ⟨note, d', hd, w'⟩ := all w
    exact w'.trans (arrange hd hb note)

/-- The shafts can stand in every legal state. -/
theorem shafts_stand (small : ∀ c, c ∈ F → c.length ≤ 3) {e : E} {s : I → Bool}
    (h : Meets F e s) : ∃ d, Fits F (e, s, d) := by
  have ch : ∀ r : Fin F.length, ∃ k l, pick (F.get r) k = some l ∧ l.Met e s := by
    intro r
    obtain ⟨l, hl, m⟩ := h _ (List.get_mem F r.val r.isLt)
    obtain ⟨k, hk⟩ := pick_all (small _ (List.get_mem F r.val r.isLt)) hl
    exact ⟨k, l, hk, m⟩
  exact ⟨fun r => (ch r).choose, fun r => (ch r).choose_spec⟩

end shafts

theorem claim_same {v v' v'' : Bool} {w w' : (Fin n ⊕ Fin n) ⊕ Fin g} {i : Piece n g}
    (h : claim v w = (i, v')) (h' : claim v w' = (i, v'')) : v' = v'' := by
  rcases w with (a | a) | a <;> rcases w' with (b | b) | b <;>
    simp only [claim, Prod.mk.injEq] at h h' <;> obtain ⟨h, e⟩ := h <;> obtain ⟨h', e'⟩ := h' <;>
    rw [← e, ← e'] <;> rw [← h'] at h <;> simp at h

/-- No rule names a part in two ways. -/
theorem rules_single (C : Circuit (Fin n ⊕ Fin n) g) (z : E → Zone) :
    ∀ c, c ∈ rules C z → Single c := by
  have cq : ∀ {v u} {w : (Fin n ⊕ Fin n) ⊕ Fin g}, claim v w ≠ (.q, u) := by
    intro v u w h
    rcases w with (a | a) | a <;> simp [claim] at h
  have cg : ∀ {v u} {w : (Fin n ⊕ Fin n) ⊕ Fin g} {k}, claim v w = (.gate k (!v), u) → False := by
    intro v u w k h
    rcases w with (a | a) | a <;> cases v <;> simp [claim] at h
  intro c hc
  simp only [rules, bitRules, gateRules, List.mem_append, List.mem_bind, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (h | h | h) | ⟨i, _, h | h | h | h | h | h⟩ | ⟨k, _, h | h | h⟩ <;> subst h <;>
    refine ⟨fun A B a b => ?_, fun i v w a b => ?_⟩ <;>
    simp only [inZone, at', List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or, false_and, or_self] at a b <;>
    first
    | exact a.trans b.symm
    | exact absurd a id
    | exact a.2.trans b.2.symm
    | (rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        first | (rw [a', b']; done) | (rw [a] at b; simp at b; done))
    | (rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        first | (rw [a', b']; done) | (rw [a] at b; simp at b; done))
    | (rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b <;>
        first
        | (rw [a', b']; done)
        | exact claim_same a.symm b.symm
        | (subst a; exact absurd b.symm cq)
        | (subst b; exact absurd a.symm cq)
        | (subst a; exact absurd b.symm (fun h => cg h))
        | (subst b; exact absurd a.symm (fun h => cg h)))
    | (rcases a with ⟨a, a'⟩ | a | a <;> rcases b with ⟨b, b'⟩ | b | b <;>
        first
        | (rw [a', b']; done)
        | exact claim_same a.symm b.symm
        | (subst a; exact absurd b.symm (fun h => cg h))
        | (subst b; exact absurd a.symm (fun h => cg h)))

/-! ### The box of shafts with one ratchet -/

/-- If a machine is a puzzle, its box of shafts is the same puzzle. -/
theorem is_shafts {Go : E → E → Prop} {F : List (List (Choice E I))}
    {see : E × (I → Bool) → Option P} {rests : E × (I → Bool) → P → Prop} {Z : Puzzle P}
    (small : ∀ c, c ∈ F → c.length ≤ 3) (single : ∀ c, c ∈ F → Single c)
    (legal : ∀ s p, rests s p → Meets F s.1 s.2) (is : Is (Steps Go (Meets F)) see rests Z) :
    Is (Turns Go F) (look see) (fun a p => Fits F a ∧ rests (a.1, a.2.1) p) Z := by
  refine ⟨fun a p h => is.true_to _ p h.2, fun p => ?_, fun a b p q k ha hb => ?_⟩
  · obtain ⟨s, hs⟩ := is.shows p
    obtain ⟨d, hd⟩ := shafts_stand small (legal _ _ hs)
    exact ⟨(s.1, s.2, d), hd, hs⟩
  · exact (shafts_play small single ha.1 hb.1 (is.true_to _ _ ha.2)).trans
      (is.same _ _ p q k ha.2 hb.2)

/-- **One ratcheted shaft, and the size of the box.** Take a circuit of `g` NAND gates that looks at
two words of `n` bits and tells whether they stand for the same position or for a move of `Z`. The
box has the ratcheted shaft, 4 n + 2 g + 2 shafts with two places and 6 n + 3 g + 3 rule shafts. The
ratchet has three stops or more.
* If it can't turn back across its first gap, the box is the puzzle `Z`, one-way moves included. All
  other gaps may be free or not.
* If it can, the same box is the puzzle `Z` with every move made reversible. -/
theorem ratchet_shafts (C : Circuit (Fin n ⊕ Fin n) g) {good : (Fin n → Bool) → Prop}
    {name : (Fin n → Bool) → P} {Z : Puzzle P} (tells : Tells C good name Z)
    (shows : ∀ p, ∃ u, good u ∧ name u = p) {m : Nat} (free : Fin (m + 3) → Prop) :
    1 + size (Piece n g) + (rules C (zoneAt (N := m + 3) 0)).length = 10 * n + 5 * g + 6 ∧
    (¬ free ⟨0, by omega⟩ →
      Is (Turns (Ratchet free) (rules C (zoneAt 0))) (look (sees name (zoneAt 0)))
        (fun a p => Fits _ a ∧ Rests C good name (zoneAt 0) (a.1, a.2.1) p) Z) ∧
    (free ⟨0, by omega⟩ →
      Is (Turns (Ratchet free) (rules C (zoneAt 0))) (look (sees name (zoneAt 0)))
        (fun a p => Fits _ a ∧ Rests C good name (zoneAt 0) (a.1, a.2.1) p) (both Z)) := by
  have legal : ∀ (s : Fin (m + 3) × (Piece n g → Bool)) (p : P),
      Rests C good name (zoneAt 0) s p → Meets (rules C (zoneAt 0)) s.1 s.2 :=
    fun s p h => rules_legal.2 h.1
  have seen : ∀ (s : Fin (m + 3) × (Piece n g → Bool)) (p : P),
      Rests C good name (zoneAt 0) s p → sees name (zoneAt 0) s = some p := by
    intro s p ⟨_, u, e, _, hu⟩
    unfold sees
    rw [e]
    exact congrArg some hu
  have all : ∀ p, ∃ s : Fin (m + 3) × (Piece n g → Bool), Rests C good name (zoneAt 0) s p := by
    intro p
    obtain ⟨u, hu, hp⟩ := shows p
    exact ⟨(⟨0, by omega⟩, full C u), full_legal (tells.self hu) _, u, rfl, hu, hp⟩
  refine ⟨by rw [pieces_count, rules_length]; omega, fun stop => ?_, fun loose => ?_⟩
  · refine is_shafts (rules_small C _) (rules_single C _) legal ⟨seen, all, ?_⟩
    intro s t p q k hs ht
    rw [meets_law]
    exact element_plays (ratchet_round free) (ratchet_oneway stop) tells shows hs ht k
  · refine is_shafts (rules_small C _) (rules_single C _) legal ⟨seen, all, ?_⟩
    intro s t p q k hs ht
    rw [meets_law]
    exact free_element_plays (ratchet_round free) (ratchet_back loose) tells shows hs ht k

/-- **Every finite puzzle is a box of turning shafts with one ratchet.** -/
theorem every_puzzle [Listed P] (p0 : P) (Z : Puzzle P) {m : Nat} {free : Fin (m + 3) → Prop}
    (stop : ¬ free ⟨0, by omega⟩) :
    ∃ (n g : Nat) (F : List (List (Choice (Fin (m + 3)) (Piece n g))))
      (see : Fin (m + 3) × (Piece n g → Bool) → Option P)
      (rests : Stand (Fin (m + 3)) (Piece n g) F.length → P → Prop),
      Is (Turns (Ratchet free) F) (look see) rests Z := by
  obtain ⟨n, g, C, name, tells, shows⟩ := every_circuit p0 Z
  exact ⟨n, g, _, _, _, (ratchet_shafts C tells
    (fun p => (shows p).imp fun _ h => ⟨trivial, h⟩) free).2.1 stop⟩

end OneRatchet

#print axioms OneRatchet.element_plays
#print axioms OneRatchet.free_element_plays
#print axioms OneRatchet.rules_legal
#print axioms OneRatchet.round_trips
#print axioms OneRatchet.one_way_needed
#print axioms OneRatchet.play_spoils
#print axioms OneRatchet.one_ratchet
#print axioms OneRatchet.enough_iff
#print axioms OneRatchet.snaps_fail
#print axioms OneRatchet.two_stops_fail
#print axioms OneRatchet.loose_ratchet
#print axioms OneRatchet.loose_fails
#print axioms OneRatchet.shafts_play
#print axioms OneRatchet.ratchet_shafts
#print axioms OneRatchet.every_puzzle
