/-!
Different ways to solve a puzzle stay different in its box of solid blocks.

Prepend `UniversalPuzzle.lean`, `NoIdleLoops.lean`, `LoopsKept.lean` and `PlatesOnRods.lean`.

Every finite puzzle whose moves can be reversed is a closed box of loose solid blocks. This file
adds that the box has exactly the ways around that the puzzle has. So its hidden parts neither
invent a way around nor lose one.

What a puzzle player can take away. Two ways to solve a puzzle can be really different, or they can
be the same way with small changes. In the box a small change is one of two things. A slide that is
taken back at once may be left out or put in. And two slides that do not disturb each other may be
made in the other order. Two plays of the box that start and end alike can be changed into each
other in this way exactly when the solutions that they show can. So a player who fumbles with the
hidden rods and comes back has not gone around anything. And two solutions that are really
different in the puzzle stay really different in the hand.

The box. `PlatesOnRods.lean` turns a list of rules into a closed box. A rule names at most three
pieces and asks that one of them is in the named position. The box has one plate with two places
for every piece and one rod with four places for every rule. All parts are made of unit cubes, they
only slide, and no two of them overlap. A full arrangement gives the place of every part, the
hidden ones included.

What is proved:

* `box_loops`. Look at all plates of the box. Every walk of the plates that obeys the rules can be
  played between any two full arrangements that show its ends. Two plays with the same ends deform
  into each other if and only if the walks of the plates do. `Deform` says what this means. By
  `seen_append` one play after another shows one walk after another. So the box and its rules have
  the same fundamental group.
* `box_loops_under`. This also holds when a house rule about the plates forbids some arrangements,
  for instance when some plates have to rest.
* `shown_loops`. When only some plates are looked at and the hidden pieces of the rules keep the
  loops of the puzzle, then the box keeps them too.
* `every_set`. Call any positions of n pieces with two places legal. There is a closed box that
  shows exactly these positions, has the same solutions with the same numbers of moves, and has
  exactly the same loops. Here a legal square of two moves of different pieces counts as filled.
* `every_puzzle`. Now a move may change many parts of the puzzle at once, like a turn of the
  Rubik's Cube. A finite puzzle is a closed box with exactly its solutions and exactly its loops if
  and only if its moves can be reversed. `Exact` says what this means. Two plays with the same ends
  deform into each other exactly when they show the same solution, up to moves that are taken back
  at once. `Exact.idle` says that a closed play that shows no move can be shrunk to waiting.
  `Exact.reversible` is the easy half, for parts of any shape.
* `small_box`. If a circuit of g gates on pictures of n bits recognizes the positions and the
  moves, then a box with 94 n + 10 g + 117 solid parts is enough.
* `one_solid_box`. One closed box with 41 N^2 + 294 N + 147 solid parts serves all reversible
  puzzles with N positions. It has N^2 switch plates. Set them once and let them rest. Then the box
  has exactly the solutions and exactly the loops of the chosen puzzle.
* `five_blocks`. Three plates and two rods make a closed box with a round trip that cannot be
  shrunk. So the theorems do not speak about empty cases only.
* `square_filled` and `slide_filled`. These justify the word "deform". Two slides of two different
  parts, or of one part along two different axes, can be made in both orders, and all four corner
  arrangements are full. Then both slides can also be made at once, at any speeds. At no moment do
  two solids overlap. So the one order changes into the other one by a continuous motion. This
  holds for every box of parts made of unit cubes.

How it works. A full arrangement is written with bits, one for each plate and two for each rod. A
slide of a part changes exactly one bit (`slides_flip`), and two slides belong to different bits
exactly when they belong to two parts or to two axes. So a play of the box is a walk of bits, and
the loops are the same (`same_bits`). Now take the plates as given. A rod stands for one choice of
its rule in each of its four places, and the third choice has two places side by side. The places
that it may take are some neighbouring ones out of a ring of four, or all four. In the last case
the square is filled. So moving the rods makes no loops of its own. When one plate moves, or two
plates move around a legal square, then one choice of every rule is met all the time, and the rod
can wait there (`allowed_shared`, `allowed_square`). These are the conditions of the theorem
`same_loops` in `LoopsKept.lean` (`rods_tight`). The last step puts this on top of the machines of
`NoIdleLoops.lean`, which have exactly the loops of their puzzles (`exact_of_loops`).

For two cubes the filled square is a small calculation. On each axis their distance changes by at
most one step for each slide. If the cubes met on the way, then on every axis the distance would be
zero at some corner, and one corner serves all three axes (`meet_corner`).

What was known. Ghrist and Peterson, The geometry and topology of reconfiguration (2007,
https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf), Definitions 2.6 and 2.7, fill in a
cube for moves that commute and study the loops of the space that arises. There two moves commute
when neither of them changes what the other one needs. Here it is enough that all four corners are
legal. Alpert, Bauer, Kahle, MacPherson and Spendlove, Homology of configuration spaces of hard
squares in a rectangle (2023, https://arxiv.org/abs/2010.14480), Theorem 3.5, shrink the space of
all placements of equal squares in a rectangle onto whole steps. Schnider and Weber, A topological
version of Schaefer's dichotomy theorem (2023, https://arxiv.org/abs/2307.03446), show that rules
with three choices write every closed and bounded semi-algebraic shape up to homotopy, without
solid parts. Only a digest of the first paper was read for this file. The other two are cited after
`GridMotion.lean` and `NoIdleLoops.lean`. That hidden parts keep the loops when over every point
they are connected and have no loops is classical, and `LoopsKept.lean` gives the sources. A
targeted search found no earlier source for a box of sliding solids with exactly the loops of a
given puzzle. That is not a proof that none exists.

Which loops occur. This paragraph is an argument on paper and is not checked by Lean. By the last
part of the header of `LoopsKept.lean`, every finitely presented group is the group of loops of
some set of legal positions. By `every_set` it is then also the group of loops of a closed box of
solid blocks.

Not covered. In `square_filled` the two slides have made fractions of their way, and that is enough
for real numbers as well, because solids may touch and a limit of such arrangements is one again.
This last remark is not checked by Lean. The file does not prove that continuous motion has no
further ways to deform one play into another. It treats loops and no holes of higher dimension. The
parts never turn. Friction, gaps and the hand that moves the plates are not treated. In `every_set`
the number of parts follows the number of illegal positions. One-way moves need a latch as in
`OneLatch.lean`, and the loops of such a box are not treated.
-/

namespace SolidLoops
open PlatesOnRods

variable {V H I K M P : Type} {m : Nat}

/-! ### Plays of a box and their deformations -/

/-- Part `p` slides by one cube along the axis `x`. Everything else stays. -/
def Slides (p : P) (x : Axis) (a b : P → Place) : Prop :=
  (along (b p) x = along (a p) x + 1 ∨ along (b p) x = along (a p) x - 1) ∧
    ∀ q y, (q, y) ≠ (p, x) → along (b q) y = along (a q) y

/-- A play. The list holds the arrangements after the first one. Every arrangement satisfies
`L`, and it comes from the one before it by a slide of one part by one cube. -/
inductive Walk (L : (P → Place) → Prop) : (P → Place) → List (P → Place) → (P → Place) → Prop
  | stop {a} : L a → Walk L a [] a
  | slide {a b c l} (p) : L a → Slide p a b → Walk L b l c → Walk L a (b :: l) c

/-- Two plays from `a` deform into each other. There are two ways to change a play. A slide and
its reverse may be cancelled or put in. And where two slides follow each other, the play may go
around the square of these two slides the other way, when all four arrangements satisfy `L`. The
two slides belong to two different parts or to one part along two different axes. -/
inductive Deform (L : (P → Place) → Prop) :
    (P → Place) → List (P → Place) → List (P → Place) → Prop
  | refl (a l) : Deform L a l l
  | symm {a l k} : Deform L a l k → Deform L a k l
  | trans {a l k n} : Deform L a l k → Deform L a k n → Deform L a l n
  | later {a b l k} (p) : L b → Slide p a b → Deform L b l k → Deform L a (b :: l) (b :: k)
  | back {a b} (p l) : L b → Slide p a b → Deform L a (b :: a :: l) l
  | square {a b c d p q x y} (l) : (p, x) ≠ (q, y) → L b → L c → L d → Slides p x a b →
      Slides q y b c → Slides q y a d → Slides p x d c → Deform L a (b :: c :: l) (d :: c :: l)

open Classical in
/-- What a play shows. Slides that change nothing shown are left out. -/
noncomputable def seen (look : P → V → Bool) : P → List P → List (V → Bool)
  | _, [] => []
  | a, b :: l => if look b = look a then seen look b l else look b :: seen look b l

/-- The plays through the arrangements in `L`, looked at through `look`, have the same solutions
and the same loops as the puzzle `R`. -/
structure SameLoops (L : (P → Place) → Prop) (look : (P → Place) → V → Bool)
    (R : (V → Bool) → Prop) : Prop where
  fit : ∀ a, L a → R (look a)
  fill : ∀ x, R x → ∃ a, L a ∧ look a = x
  play : ∀ {a b l}, Walk L a l b → LoopsKept.Walk R (look a) (seen look a l) (look b)
  lift : ∀ {a b w}, L a → L b → LoopsKept.Walk R (look a) w (look b) →
    ∃ l, Walk L a l b ∧ seen look a l = w
  loops : ∀ {a b l k}, Walk L a l b → Walk L a k b →
    (Deform L a l k ↔ LoopsKept.Deform R (look a) (seen look a l) (seen look a k))

theorem place_ext {d e : Place} (h : ∀ x, along d x = along e x) : d = e :=
  Prod.ext (h .first) (Prod.ext (h .second) (h .third))

/-- A slide of a part goes along one axis. -/
theorem slide_iff {p : P} {a b : P → Place} : Slide p a b ↔ ∃ x, Slides p x a b := by
  constructor
  · rintro ⟨near, rest⟩
    have other : ∀ x, (∀ y, y ≠ x → along (b p) y = along (a p) y) →
        ∀ q y, (q, y) ≠ (p, x) → along (b q) y = along (a q) y := by
      intro x h q y ne
      by_cases e : q = p
      · subst e
        exact h y fun e => ne (by rw [e])
      · rw [rest q e]
    rcases near with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · refine ⟨.first, h, other _ fun y ne => ?_⟩
      cases y <;> first | exact absurd rfl ne | assumption
    · refine ⟨.second, h', other _ fun y ne => ?_⟩
      cases y <;> first | exact absurd rfl ne | assumption
    · refine ⟨.third, h'', other _ fun y ne => ?_⟩
      cases y <;> first | exact absurd rfl ne | assumption
  · rintro ⟨x, step, rest⟩
    refine ⟨?_, fun q ne => place_ext fun y => rest q y fun e => ne (congrArg Prod.fst e)⟩
    have same : ∀ y, y ≠ x → along (b p) y = along (a p) y := fun y ne =>
      rest p y fun e => ne (congrArg Prod.snd e)
    cases x with
    | first => exact .inl ⟨step, same .second (by simp), same .third (by simp)⟩
    | second => exact .inr (.inl ⟨same .first (by simp), step, same .third (by simp)⟩)
    | third => exact .inr (.inr ⟨same .first (by simp), same .second (by simp), step⟩)

/-! ### Arrangements written with bits -/

/-- The bits of an arrangement. A plate has one bit, and a rod has one bit for each of its two
directions. -/
def gather (a : I ⊕ Fin m → Place) : I ⊕ Fin m × Bool → Bool
  | .inl i => decide ((a (.inl i)).2.1 = 1)
  | .inr (r, false) => decide ((a (.inr r)).1 = 1)
  | .inr (r, true) => decide ((a (.inr r)).2.2 = 1)

/-- The arrangement with the given bits. -/
def spread (t : I ⊕ Fin m × Bool → Bool) : I ⊕ Fin m → Place :=
  place (fun i => t (.inl i)) fun r => (t (.inr (r, false)), t (.inr (r, true)))

/-- The part and the axis that belong to a bit. -/
def spot : I ⊕ Fin m × Bool → (I ⊕ Fin m) × Axis
  | .inl i => (.inl i, .second)
  | .inr (r, false) => (.inr r, .first)
  | .inr (r, true) => (.inr r, .third)

theorem bit_decide (b : Bool) : decide (bit b = 1) = b := by cases b <;> rfl

theorem gather_spread (t : I ⊕ Fin m × Bool → Bool) : gather (spread t) = t := by
  funext e
  rcases e with i | ⟨r, c⟩
  · exact bit_decide _
  · cases c <;> exact bit_decide _

theorem spread_inj {s t : I ⊕ Fin m × Bool → Bool} (h : spread s = spread t) : s = t := by
  rw [← gather_spread s, h, gather_spread]

theorem spot_inj {e f : I ⊕ Fin m × Bool} (h : spot e = spot f) : e = f := by
  rcases e with i | ⟨r, c⟩ <;> rcases f with j | ⟨t, d⟩
  · simpa [spot] using h
  · cases d <;> simp [spot] at h
  · cases c <;> simp [spot] at h
  · cases c <;> cases d <;> simp [spot] at h ⊢ <;> exact h

/-- Along its own axis a bit says how far its part has moved. -/
theorem along_spot (t : I ⊕ Fin m × Bool → Bool) (e : I ⊕ Fin m × Bool) :
    along (spread t (spot e).1) (spot e).2 = bit (t e) := by
  rcases e with i | ⟨r, c⟩
  · rfl
  · cases c <;> rfl

/-- Every other coordinate is zero. -/
theorem along_other (t : I ⊕ Fin m × Bool → Bool) (c : (I ⊕ Fin m) × Axis)
    (h : ∀ e, spot e ≠ c) : along (spread t c.1) c.2 = 0 := by
  obtain ⟨p, x⟩ := c
  rcases p with i | r
  · cases x
    · rfl
    · exact absurd rfl (h (.inl i))
    · rfl
  · cases x
    · exact absurd rfl (h (.inr (r, false)))
    · rfl
    · exact absurd rfl (h (.inr (r, true)))

/-- A slide of a part is a change of one bit. -/
theorem slides_flip {s t : I ⊕ Fin m × Bool → Bool} {p : I ⊕ Fin m} {x : Axis} :
    Slides p x (spread s) (spread t) ↔ ∃ e, spot e = (p, x) ∧ LoopsKept.Flip e s t := by
  constructor
  · rintro ⟨step, rest⟩
    have known : ∃ e, spot e = (p, x) := by
      refine Classical.byContradiction fun no => ?_
      have zero := fun t => along_other t (p, x) fun e h => no ⟨e, h⟩
      simp only at zero
      rw [zero s, zero t] at step
      omega
    obtain ⟨e, h⟩ := known
    refine ⟨e, h, fun same => ?_, fun f ne => ?_⟩
    · have hs := along_spot s e
      have ht := along_spot t e
      rw [h] at hs ht
      simp only at hs ht
      rw [hs, ht, same] at step
      omega
    · have same := rest (spot f).1 (spot f).2 fun e' => ne (spot_inj (e'.trans h.symm))
      rw [along_spot, along_spot] at same
      exact bit_inj same
  · rintro ⟨e, h, change, rest⟩
    have hs := along_spot s e
    have ht := along_spot t e
    rw [h] at hs ht
    simp only at hs ht
    refine ⟨by rw [hs, ht]; exact bit_step change, fun q y ne => ?_⟩
    by_cases known : ∃ f, spot f = (q, y)
    · obtain ⟨f, k⟩ := known
      have ks := along_spot s f
      have kt := along_spot t f
      rw [k] at ks kt
      simp only at ks kt
      rw [ks, kt, rest f fun e' => ne (by rw [← k, e', h])]
    · have zero := fun t => along_other t (q, y) fun e h => known ⟨e, h⟩
      simp only at zero
      rw [zero s, zero t]

/-! ### Plays of plates and rods are walks of bits -/

section Bits

variable {L : (I ⊕ Fin m → Place) → Prop} {S : (I ⊕ Fin m × Bool → Bool) → Prop}

theorem slide_flip {s t : I ⊕ Fin m × Bool → Bool} {p : I ⊕ Fin m}
    (h : Slide p (spread s) (spread t)) : LoopsKept.OneMove s t := by
  obtain ⟨x, h⟩ := slide_iff.1 h
  obtain ⟨e, -, f⟩ := slides_flip.1 h
  exact ⟨e, f⟩

theorem flip_slide {s t : I ⊕ Fin m × Bool → Bool} (h : LoopsKept.OneMove s t) :
    ∃ p, Slide p (spread s) (spread t) := by
  obtain ⟨e, f⟩ := h
  exact ⟨_, slide_iff.2 ⟨_, slides_flip.2 ⟨e, rfl, f⟩⟩⟩

variable (known : ∀ a, L a ↔ ∃ t, a = spread t ∧ S t)
include known

theorem known_spread {t : I ⊕ Fin m × Bool → Bool} : L (spread t) ↔ S t := by
  rw [known]
  exact ⟨fun ⟨s, e, h⟩ => spread_inj e ▸ h, fun h => ⟨t, rfl, h⟩⟩

theorem spread_gather {a : I ⊕ Fin m → Place} (h : L a) : spread (gather a) = a := by
  obtain ⟨t, rfl, -⟩ := (known a).1 h
  rw [gather_spread]

/-- A play is a walk of bits, and it shows all of them. -/
theorem walk_gather {a b : I ⊕ Fin m → Place} {l : List (I ⊕ Fin m → Place)} (w : Walk L a l b) :
    LoopsKept.Walk S (gather a) (l.map gather) (gather b) ∧ seen gather a l = l.map gather := by
  induction w with
  | @stop a h =>
    obtain ⟨t, rfl, k⟩ := (known _).1 h
    rw [gather_spread]
    exact ⟨.stop k, rfl⟩
  | @slide a b c l p h move w ih =>
    obtain ⟨s, rfl, k⟩ := (known _).1 h
    have hb : L b := by cases w <;> assumption
    obtain ⟨t, rfl, -⟩ := (known _).1 hb
    have step := slide_flip move
    rw [gather_spread] at ih ⊢
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, gather_spread]
      exact .move k step ih.1
    · have ne : gather (spread t) ≠ gather (spread s) := by
        rw [gather_spread, gather_spread]
        exact step.ne
      simp only [seen, if_neg ne, List.map_cons, gather_spread, ih.2]

/-- Every walk of bits is a play. -/
theorem walk_spread {s t : I ⊕ Fin m × Bool → Bool} {l : List (I ⊕ Fin m × Bool → Bool)}
    (w : LoopsKept.Walk S s l t) : Walk L (spread s) (l.map spread) (spread t) := by
  induction w with
  | stop h => exact .stop ((known_spread known).2 h)
  | move h step _ ih =>
    obtain ⟨p, slide⟩ := flip_slide step
    exact .slide p ((known_spread known).2 h) slide ih

/-- A deformation of plays is a deformation of walks of bits. -/
theorem deform_gather {a : I ⊕ Fin m → Place} {l k : List (I ⊕ Fin m → Place)}
    (d : Deform L a l k) : L a → LoopsKept.Deform S (gather a) (l.map gather) (k.map gather) := by
  induction d with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | later p hb move _ ih =>
    intro ha
    have rest := ih hb
    obtain ⟨s, rfl, -⟩ := (known _).1 ha
    obtain ⟨t, rfl, kt⟩ := (known _).1 hb
    simp only [List.map_cons, gather_spread] at rest ⊢
    exact .cons kt (slide_flip move) rest
  | back p l hb move =>
    intro ha
    obtain ⟨s, rfl, -⟩ := (known _).1 ha
    obtain ⟨t, rfl, kt⟩ := (known _).1 hb
    simp only [List.map_cons, gather_spread]
    exact .back _ kt (slide_flip move)
  | square l ne hb hc hd ab bc ad dc =>
    intro ha
    obtain ⟨s, rfl, -⟩ := (known _).1 ha
    obtain ⟨t, rfl, kt⟩ := (known _).1 hb
    obtain ⟨u, rfl, ku⟩ := (known _).1 hc
    obtain ⟨v, rfl, kv⟩ := (known _).1 hd
    obtain ⟨e, he, ab⟩ := slides_flip.1 ab
    obtain ⟨f, hf, bc⟩ := slides_flip.1 bc
    obtain ⟨f', hf', ad⟩ := slides_flip.1 ad
    obtain ⟨e', he', dc⟩ := slides_flip.1 dc
    have ee : e' = e := spot_inj (he'.trans he.symm)
    have ff : f' = f := spot_inj (hf'.trans hf.symm)
    subst ee
    subst ff
    simp only [List.map_cons, gather_spread]
    exact .square _ (fun h => ne (by rw [← he, ← hf, h])) kt ku kv ab bc ad dc

/-- A deformation of walks of bits is a deformation of plays. -/
theorem deform_spread {s : I ⊕ Fin m × Bool → Bool} {l k : List (I ⊕ Fin m × Bool → Bool)}
    (d : LoopsKept.Deform S s l k) : Deform L (spread s) (l.map spread) (k.map spread) := by
  have fits := fun {t} => (known_spread known (t := t)).2
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons h step _ ih =>
    obtain ⟨p, move⟩ := flip_slide step
    exact .later p (fits h) move ih
  | back l h step =>
    obtain ⟨p, move⟩ := flip_slide step
    exact .back p _ (fits h) move
  | square l ne hy hz hu f g f' g' =>
    exact .square _ (fun h => ne (spot_inj h)) (fits hy) (fits hz) (fits hu)
      (slides_flip.2 ⟨_, rfl, f⟩) (slides_flip.2 ⟨_, rfl, g⟩) (slides_flip.2 ⟨_, rfl, f'⟩)
      (slides_flip.2 ⟨_, rfl, g'⟩)

/-- Plays with all parts are walks of their bits, with the same loops. -/
theorem same_bits : SameLoops L gather S where
  fit a h := by
    obtain ⟨t, rfl, k⟩ := (known a).1 h
    rw [gather_spread]
    exact k
  fill t h := ⟨spread t, (known_spread known).2 h, gather_spread t⟩
  play w := by
    obtain ⟨h, e⟩ := walk_gather known w
    rw [e]
    exact h
  lift {a b w} ha hb h := by
    have play := walk_spread known h
    rw [spread_gather known ha, spread_gather known hb] at play
    refine ⟨_, play, ?_⟩
    rw [(walk_gather known play).2, List.map_map]
    have : (gather ∘ spread : (I ⊕ Fin m × Bool → Bool) → _) = id := funext gather_spread
    rw [this, List.map_id]
  loops {a b l k} hl hk := by
    have ha : L a := by cases hl <;> assumption
    have back : ∀ {b l}, Walk L a l b → (l.map gather).map spread = l := by
      intro b l w
      have all : ∀ {a b l}, Walk L a l b → ∀ c, c ∈ l → L c := by
        intro a b l w
        induction w with
        | stop _ => exact fun c h => absurd h (List.not_mem_nil c)
        | slide p _ _ w ih =>
          intro c h
          rcases List.mem_cons.1 h with e | h
          · subst e
            cases w <;> assumption
          · exact ih c h
      rw [List.map_map]
      exact (List.map_congr_left fun c h => spread_gather known (all w c h)).trans (List.map_id l)
    rw [(walk_gather known hl).2, (walk_gather known hk).2]
    refine ⟨fun d => deform_gather known d ha, fun d => ?_⟩
    have d := deform_spread known d
    rw [spread_gather known ha, back hl, back hk] at d
    exact d

end Bits

/-! ### The rods keep the loops of the plates -/

section Rods

variable {F : List (Rule I)} {s x y z u : I → Bool}

/-- Rod `r` may stand for choice number `k` of its rule. The choice is met, or the rule names a
piece in both positions and always holds. -/
def Met (F : List (Rule I)) (s : I → Bool) (r : Fin F.length) (k : Fin 3) : Prop :=
  F.get r ≠ [] ∧ (Sharp (F.get r) → ∃ l, choice (F.get r) k.val = some l ∧ s l.1 = l.2)

theorem met_iff {r : Fin F.length} {p q : Bool} :
    Met F s r (LoopsKept.pick p q) ↔ Allowed (F.get r) s (p, q) := by
  have e : (LoopsKept.pick p q).val = use (p, q) := by cases p <;> cases q <;> rfl
  rw [Met, e]
  rfl

/-- The states of plates and rods in which every rod stands for a choice that is met. -/
def Full (F : List (Rule I)) : (I ⊕ Fin F.length × Bool → Bool) → Prop :=
  LoopsKept.Full fun s => LoopsKept.Aim (Met F s)

/-- Around a legal square of moves one choice of every rule is met at all four corners. So the rod
has a place that is allowed at all four corners. -/
theorem allowed_square {c : Rule I} (small : c.length ≤ 3) {i j : I} (ne : i ≠ j)
    (hx : Holds c x) (hy : Holds c y) (hz : Holds c z) (hu : Holds c u)
    (f : LoopsKept.Flip i x y) (g : LoopsKept.Flip j y z) (f' : LoopsKept.Flip j x u) :
    ∃ w, Allowed c x w ∧ Allowed c y w ∧ Allowed c z w ∧ Allowed c u w := by
  have full : c ≠ [] := by
    obtain ⟨l, hl, -⟩ := hx
    exact List.ne_nil_of_mem hl
  by_cases sharp : Sharp c
  · let rule : Unit → Fin 3 → List (I × Bool) := fun _ k => (choice c k.val).toList
    have mem : ∀ {k l}, l ∈ rule () k ↔ choice c k.val = some l := by
      intro k l
      show l ∈ (choice c k.val).toList ↔ _
      cases choice c k.val with
      | none => simp
      | some l' => simp [eq_comm]
    have strict : LoopsKept.Sharp rule := fun _ v k k' h h' =>
      sharp v (choice_mem (mem.1 h)) (choice_mem (mem.1 h'))
    have written : ∀ {s}, Holds c s → LoopsKept.Written rule s := by
      rintro s ⟨l, hl, e⟩ _
      rcases choice_all small hl with h | h | h
      · exact ⟨0, l, mem.2 h, e⟩
      · exact ⟨1, l, mem.2 h, e⟩
      · exact ⟨2, l, mem.2 h, e⟩
    obtain ⟨k, h1, h2, h3, h4⟩ := LoopsKept.common_square strict ne (written hx) (written hy)
      (written hz) (written hu) f g f' ()
    have place : ∃ w, use w = k.val := by
      match k with
      | 0 => exact ⟨(false, false), rfl⟩
      | 1 => exact ⟨(true, false), rfl⟩
      | 2 => exact ⟨(false, true), rfl⟩
    obtain ⟨w, hw⟩ := place
    have good : ∀ {s}, LoopsKept.Holds rule s () k → Allowed c s w := by
      rintro s ⟨l, hl, e⟩
      exact ⟨full, fun _ => ⟨l, by rw [hw]; exact mem.1 hl, e⟩⟩
    exact ⟨w, good h1, good h2, good h3, good h4⟩
  · have free : ∀ {s : I → Bool}, Allowed c s (false, false) := ⟨full, fun h => absurd h sharp⟩
    exact ⟨_, free, free, free, free⟩

/-- **The places of the rods add no loops.** -/
theorem rods_tight (small : ∀ c, c ∈ F → c.length ≤ 3) :
    LoopsKept.Tight (Meets F) fun s => LoopsKept.Aim (Met F s) := by
  have pointer : LoopsKept.Pointer (LoopsKept.Aim : (Fin F.length → Fin 3 → Prop) → _) :=
    LoopsKept.rod_pointer
  have member : ∀ r : Fin F.length, F.get r ∈ F := fun r => List.get_mem F r.val r.isLt
  exact {
    fit := fun s h ok c hc => by
      obtain ⟨r, hr⟩ := List.get_of_mem hc
      exact hr ▸ allowed_holds (met_iff.1 (ok r))
    fill := fun s ok => pointer.fill _ fun r => by
      obtain ⟨⟨p, q⟩, hw⟩ := holds_allowed (small _ (member r)) (ok _ (member r))
      exact ⟨_, met_iff.2 hw⟩
    joined := fun _ => pointer.joined _
    flat := fun _ _ _ _ _ k l => LoopsKept.no_loops (pointer.major _) k l
    edge := fun x y hx hy move => by
      obtain ⟨h, k⟩ := pointer.fill (fun r k => Met F x r k ∧ Met F y r k) fun r => by
        obtain ⟨⟨p, q⟩, h1, h2⟩ := allowed_shared (small _ (member r)) move (hx _ (member r))
          (hy _ (member r))
        exact ⟨_, met_iff.2 h1, met_iff.2 h2⟩
      exact ⟨h, (pointer.both _ _ h).1 k⟩
    edge_joined := fun x y h g _ a b => by
      obtain ⟨c, w⟩ := pointer.joined _ h g ((pointer.both _ _ h).2 a) ((pointer.both _ _ g).2 b)
      exact ⟨c, w.mono fun k => (pointer.both _ _ k).1⟩
    square := fun x y z u i j ne hx hy hz hu f g f' _ => by
      obtain ⟨h, k⟩ := pointer.fill
        (fun r k => Met F x r k ∧ Met F y r k ∧ Met F z r k ∧ Met F u r k) fun r => by
          obtain ⟨⟨p, q⟩, h1, h2, h3, h4⟩ := allowed_square (small _ (member r)) ne
            (hx _ (member r)) (hy _ (member r)) (hz _ (member r)) (hu _ (member r)) f g f'
          exact ⟨_, met_iff.2 h1, met_iff.2 h2, met_iff.2 h3, met_iff.2 h4⟩
      exact ⟨h, fun r => (k r).1, fun r => (k r).2.1, fun r => (k r).2.2.1,
        fun r => (k r).2.2.2⟩ }

end Rods

/-! ### The box has the loops of its rules -/

section Comp

variable {L : (P → Place) → Prop} {look : (P → Place) → M → Bool}

theorem seen_comp (e : V → M) : ∀ (l : List (P → Place)) (a : P → Place),
    seen (fun a => LoopsKept.look e (look a)) a l = LoopsKept.seen e (look a) (seen look a l)
  | [], _ => rfl
  | b :: l, a => by
    have ih := seen_comp e l b
    by_cases h : look b = look a
    · have k : LoopsKept.look e (look b) = LoopsKept.look e (look a) := by rw [h]
      simp only [seen, if_pos h, if_pos k]
      rw [ih, h]
    · by_cases k : LoopsKept.look e (look b) = LoopsKept.look e (look a)
      · simp only [seen, if_neg h, if_pos k]
        rw [ih, LoopsKept.seen_same k]
      · simp only [seen, if_neg h, if_neg k]
        rw [ih, LoopsKept.seen_new k]

/-- Plays that show all of a machine show as much of the puzzle as the machine does. -/
theorem SameLoops.comp {e : V → M} {R : (V → Bool) → Prop} {S : (M → Bool) → Prop}
    (A : LoopsKept.SameLoops e R S) (B : SameLoops L look S) :
    SameLoops L (fun a => LoopsKept.look e (look a)) R where
  fit a h := A.fit _ (B.fit a h)
  fill x h := by
    obtain ⟨s, hs, es⟩ := A.fill x h
    obtain ⟨a, ha, ea⟩ := B.fill s hs
    exact ⟨a, ha, by rw [ea, es]⟩
  play w := by
    rw [seen_comp]
    exact A.play (B.play w)
  lift ha hb w := by
    obtain ⟨u, hu, eu⟩ := A.lift (B.fit _ ha) (B.fit _ hb) w
    obtain ⟨l, hl, el⟩ := B.lift ha hb hu
    exact ⟨l, hl, by rw [seen_comp, el, eu]⟩
  loops h k := by
    rw [seen_comp, seen_comp]
    exact (B.loops h k).trans (A.loops (B.play h) (B.play k))

end Comp

/-- What all plates say, the hidden ones included. A plate says `true` after one step along the
second axis. -/
def plates (a : I ⊕ Fin m → Place) : I → Bool := fun i => decide ((a (.inl i)).2.1 = 1)

section Rule

variable {R : (V → Bool) → Prop} {W : (V → Bool) → (H → Bool) → Prop} {S T : (I → Bool) → Prop}

theorem deform_mono (le : ∀ x, S x → T x) {x : I → Bool} {l k : List (I → Bool)}
    (d : LoopsKept.Deform S x l k) : LoopsKept.Deform T x l k := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons h step _ ih => exact .cons (le _ h) step ih
  | back l h step => exact .back l (le _ h) step
  | square l ne hy hz hu f g f' g' =>
    exact .square l ne (le _ hy) (le _ hz) (le _ hu) f g f' g'

/-- A further rule about the visible pieces alone does no harm. -/
theorem tight_rule (T : LoopsKept.Tight R W) (C : (V → Bool) → Prop) :
    LoopsKept.Tight (fun x => R x ∧ C x) fun x h => W x h ∧ C x where
  fit x h ok := ⟨T.fit x h ok.1, ok.2⟩
  fill x ok :=
    let ⟨h, k⟩ := T.fill x ok.1
    ⟨h, k, ok.2⟩
  joined x h g a b :=
    let ⟨c, w⟩ := T.joined x h g a.1 b.1
    ⟨c, w.mono fun _ k => ⟨k, a.2⟩⟩
  flat x h g a b k l := deform_mono (fun _ i => ⟨i, k.first.2⟩)
    (T.flat x h g a b (k.mono fun _ => And.left) (l.mono fun _ => And.left))
  edge x y a b move :=
    let ⟨h, k, l⟩ := T.edge x y a.1 b.1 move
    ⟨h, ⟨k, a.2⟩, l, b.2⟩
  edge_joined x y h g move a b :=
    let ⟨c, w⟩ := T.edge_joined x y h g move ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩
    ⟨c, w.mono fun _ k => ⟨⟨k.1, a.1.2⟩, k.2, a.2.2⟩⟩
  square x y z u i j ne a b c d f g f' g' :=
    let ⟨h, k1, k2, k3, k4⟩ := T.square x y z u i j ne a.1 b.1 c.1 d.1 f g f' g'
    ⟨h, ⟨k1, a.2⟩, ⟨k2, b.2⟩, ⟨k3, c.2⟩, k4, d.2⟩

end Rule

section Build

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
include inj lt small

/-- The full arrangements of the box are the states of plates and rods in which every rod stands
for a choice that is met. -/
theorem fits_full (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    (build code N F).Fits a ↔ ∃ t, a = spread t ∧ Full F t := by
  rw [fits_iff inj lt small]
  constructor
  · rintro ⟨s, w, rfl, ok⟩
    refine ⟨fun | .inl i => s i | .inr (r, false) => (w r).1 | .inr (r, true) => (w r).2, rfl, ?_⟩
    exact fun r => met_iff.2 (ok r)
  · rintro ⟨t, rfl, ok⟩
    exact ⟨_, _, rfl, fun r => met_iff.1 (ok r)⟩

/-- **The box has exactly the loops of its rules, also under a house rule.** The house rule `C`
speaks about the plates. It may say, for instance, that some of them never move. -/
theorem build_loops_under (C : (V ⊕ H → Bool) → Prop) :
    SameLoops (fun a => (build code N F).Fits a ∧ C (plates a)) plates
      fun s => Meets F s ∧ C s := by
  refine SameLoops.comp (LoopsKept.same_loops (tight_rule (rods_tight small) C))
    (same_bits fun a => ?_)
  rw [fits_full inj lt small]
  have read : ∀ t : (V ⊕ H) ⊕ Fin F.length × Bool → Bool,
      plates (spread t) = LoopsKept.look .inl t := fun t => funext fun i => bit_decide _
  constructor
  · rintro ⟨⟨t, rfl, k⟩, c⟩
    exact ⟨t, rfl, k, read t ▸ c⟩
  · rintro ⟨t, rfl, k, c⟩
    exact ⟨⟨t, rfl, k⟩, (read t).symm ▸ c⟩

/-- **The box has exactly the loops of its rules.** Two plays of the box with the same ends deform
into each other exactly when the walks of the plates that they show do. -/
theorem build_loops : SameLoops (build code N F).Fits plates (Meets F) := by
  have h := build_loops_under inj lt small fun _ => True
  simpa only [and_true] using h

/-- The plates that are shown give their positions, whatever the hidden parts do. -/
theorem build_reads {a : (V ⊕ H) ⊕ Fin F.length → Place} (fits : (build code N F).Fits a) :
    (build code N F).Reads a ((build code N F).look a) := by
  obtain ⟨t, rfl, -⟩ := (fits_full inj lt small a).1 fits
  intro v
  show (0, bit (t (.inl (.inl v))), 0) =
    ((0, bit (decide (bit (t (.inl (.inl v))) = 1)), 0) : Place)
  rw [bit_decide]

end Build

/-! ### Plays written as lists and plays with a count -/

section Count

variable {L : (P → Place) → Prop} {a b c : P → Place} {l k : List (P → Place)}

theorem Walk.first (w : Walk L a l b) : L a := by
  cases w <;> assumption

theorem Walk.last (w : Walk L a l b) : L b := by
  induction w with
  | stop h => exact h
  | slide _ _ _ _ ih => exact ih

theorem Walk.append (w : Walk L a l b) (u : Walk L b k c) : Walk L a (l ++ k) c := by
  induction w with
  | stop _ => exact u
  | slide p h move _ ih => exact .slide p h move (ih u)

/-- One play after another shows one walk after another. So the loops of a box and the loops of its
puzzle also multiply alike, and the two have the same fundamental group. -/
theorem seen_append {look : (P → Place) → V → Bool} (w : Walk L a l b) (k : List (P → Place)) :
    seen look a (l ++ k) = seen look a l ++ seen look b k := by
  induction w with
  | stop _ => rfl
  | @slide a b c l _ _ _ _ ih =>
    rw [List.cons_append]
    by_cases h : look b = look a
    · simp only [seen, if_pos h, ih]
    · simp only [seen, if_neg h, ih, List.cons_append]

/-- A solution with `k` moves is a walk through `k` further legal positions. -/
theorem route_iff {R : (V → Bool) → Prop} {x y : V → Bool} {k : Nat} :
    Route R x k y ↔ ∃ w, LoopsKept.Walk R x w y ∧ w.length = k := by
  constructor
  · intro r
    induction r with
    | stay h => exact ⟨[], .stop h, rfl⟩
    | move _ step ok ih =>
      obtain ⟨w, h, e⟩ := ih
      exact ⟨w ++ [_], h.append (.move h.last step (.stop ok)), by rw [List.length_append, e]; rfl⟩
  · rintro ⟨w, h, rfl⟩
    induction h with
    | stop h => exact .stay h
    | @move x y z w ok step _ ih =>
      have join : ∀ {k z}, Route R y k z → Route R x (1 + k) z := by
        intro k z r
        induction r with
        | stay h => exact .move (.stay ok) step h
        | move _ step ok ih => exact .move ih step ok
      rw [List.length_cons, Nat.add_comm]
      exact join ih

variable {B : Box V} (reads : ∀ a, B.Fits a → B.Reads a (B.look a))
include reads

/-- A slide of a shown part changes what is shown. -/
theorem shown_slide {a b : B.Part → Place} {v : V} (ha : B.Fits a) (hb : B.Fits b)
    (move : Slide (B.shown v) a b) : B.look b ≠ B.look a := by
  intro e
  have near := move.1
  rw [reads a ha v, reads b hb v, e] at near
  simp only [Near] at near
  omega

/-- There is a play with `k` visible slides exactly when there is a play that shows `k` moves. -/
theorem play_iff {a b : B.Part → Place} {k : Nat} :
    B.Play a k b ↔ ∃ l, Walk B.Fits a l b ∧ (seen B.look a l).length = k := by
  constructor
  · intro p
    induction p with
    | stay h => exact ⟨[], .stop h, rfl⟩
    | @hidden k b c p _ other move ok ih =>
      obtain ⟨l, w, e⟩ := ih
      refine ⟨l ++ [c], w.append (.slide p w.last move (.stop ok)), ?_⟩
      have same := look_same move other
      rw [seen_append w]
      simp only [seen, if_pos same, List.append_nil, e]
    | @visible k b c v _ move ok ih =>
      obtain ⟨l, w, e⟩ := ih
      refine ⟨l ++ [c], w.append (.slide _ w.last move (.stop ok)), ?_⟩
      have new := shown_slide reads w.last ok move
      rw [seen_append w]
      simp only [seen, if_neg new, List.length_append, e, List.length_cons, List.length_nil]
  · rintro ⟨l, w, rfl⟩
    induction w with
    | stop h => exact .stay h
    | @slide a b c l p ha move w ih =>
      have hb := w.first
      by_cases h : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := h
        have new := shown_slide reads ha hb move
        have := (Box.Play.visible (.stay ha) move hb).trans ih
        simp only [seen, if_neg new, List.length_cons]
        rwa [Nat.zero_add, Nat.add_comm] at this
      · have other : ∀ v, B.shown v ≠ p := fun v e => h ⟨v, e⟩
        have same := look_same move other
        have := (Box.Play.hidden (.stay ha) other move hb).trans ih
        simp only [seen, if_pos same]
        rwa [Nat.zero_add] at this

/-- A box with the same loops as the puzzle is the same puzzle in the sense of
`PlatesOnRods.lean`. -/
theorem SameLoops.same {R : (V → Bool) → Prop} (h : SameLoops B.Fits B.look R) : B.Same R where
  shows a fits := ⟨_, reads a fits⟩
  positions x := by
    constructor
    · intro ok
      obtain ⟨a, fits, e⟩ := h.fill x ok
      exact ⟨a, fits, e ▸ reads a fits⟩
    · rintro ⟨a, fits, r⟩
      exact look_of r ▸ h.fit a fits
  solutions k a b x y fa fb ra rb := by
    rw [play_iff reads, route_iff, ← look_of ra, ← look_of rb]
    constructor
    · rintro ⟨l, w, e⟩
      exact ⟨_, h.play w, e⟩
    · rintro ⟨w, r, e⟩
      obtain ⟨l, walk, e'⟩ := h.lift fa fb r
      exact ⟨l, walk, by rw [e', e]⟩

end Count

/-! ### A legal square is filled by continuous motion

Places are now measured in small units, and every cube is `N` units wide. A whole step has `N`
units, so a part can stop after any fraction of a step. -/

/-- No two solids have an inner point in common. The cube `c` of the solid `p` begins at
`N * c x + g p x` along the axis `x` and is `N` units wide. Two cubes have no inner point in common
when one of them ends before the other one begins along some axis. -/
def Apart (shape : P → (Axis → Int) → Prop) (N : Int) (g : P → Axis → Int) : Prop :=
  ∀ p q c d, p ≠ q → shape p c → shape q d → ∃ x,
    N * c x + g p x + N ≤ N * d x + g q x ∨ N * d x + g q x + N ≤ N * c x + g p x

/-- All solids on their way from `a` to `b` and to `d`. The first slide has gone `s` of its `N`
units and the second slide has gone `t` of them. The walls do not move. -/
def between (N s t : Int) (a b d : P → Place) (p : Option P) (x : Axis) : Int :=
  N * grid a p x + s * (grid b p x - grid a p x) + t * (grid d p x - grid a p x)

section Fill

/-- Along one axis two cubes can only meet on the way if they meet at a corner of the square. -/
theorem near_corner {N s t w e f : Int} (pos : 0 < N) (s0 : 0 ≤ s) (sN : s ≤ N) (t0 : 0 ≤ t)
    (tN : t ≤ N) (he : e = -1 ∨ e = 0 ∨ e = 1) (hf : f = -1 ∨ f = 0 ∨ f = 1)
    (lo : -N < N * w + s * e + t * f) (hi : N * w + s * e + t * f < N) :
    ∃ i j : Int, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ w + i * e + j * f = 0 := by
  have small : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by
    have below : -3 < w := Classical.byContradiction fun h => by
      have : N * w ≤ N * (-3) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;> omega
    have above : w < 3 := Classical.byContradiction fun h => by
      have : N * 3 ≤ N * w := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;> omega
    omega
  have try_all : ∀ i j : Int, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → w + i * e + j * f = 0 →
      ∃ i j : Int, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ w + i * e + j * f = 0 :=
    fun i j hi hj h => ⟨i, j, hi, hj, h⟩
  by_cases h00 : w = 0
  · exact try_all 0 0 (by omega) (by omega) (by omega)
  · by_cases h10 : w + e = 0
    · exact try_all 1 0 (by omega) (by omega) (by omega)
    · by_cases h01 : w + f = 0
      · exact try_all 0 1 (by omega) (by omega) (by omega)
      · refine try_all 1 1 (by omega) (by omega) ?_
        rcases small with rfl | rfl | rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
          rcases hf with rfl | rfl | rfl <;> omega

/-- The same for all axes at once. The first slide goes along `x` and the second one along `y`. -/
theorem meet_corner {N s t : Int} (pos : 0 < N) (s0 : 0 ≤ s) (sN : s ≤ N) (t0 : 0 ≤ t)
    (tN : t ≤ N) {w e f : Axis → Int} {x y : Axis} (e0 : ∀ z, z ≠ x → e z = 0)
    (f0 : ∀ z, z ≠ y → f z = 0) (ex : e x = -1 ∨ e x = 0 ∨ e x = 1)
    (fy : f y = -1 ∨ f y = 0 ∨ f y = 1)
    (meet : ∀ z, -N < N * w z + s * e z + t * f z ∧ N * w z + s * e z + t * f z < N) :
    ∃ i j : Int, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ ∀ z, w z + i * e z + j * f z = 0 := by
  have he : ∀ z, e z = -1 ∨ e z = 0 ∨ e z = 1 := fun z => by
    by_cases h : z = x
    · rw [h]; exact ex
    · rw [e0 z h]; omega
  have hf : ∀ z, f z = -1 ∨ f z = 0 ∨ f z = 1 := fun z => by
    by_cases h : z = y
    · rw [h]; exact fy
    · rw [f0 z h]; omega
  have one := fun z => near_corner pos s0 sN t0 tN (he z) (hf z) (meet z).1 (meet z).2
  obtain ⟨i, j', hi, hj', hx⟩ := one x
  obtain ⟨_, j, -, hj, hy⟩ := one y
  by_cases xy : x = y
  · subst xy
    refine ⟨i, j', hi, hj', fun z => ?_⟩
    by_cases h : z = x
    · rw [h]; exact hx
    · obtain ⟨k, n, -, -, hz⟩ := one z
      rw [e0 z h, f0 z h] at hz ⊢
      omega
  · refine ⟨i, j, hi, hj, fun z => ?_⟩
    by_cases h : z = x
    · subst h
      rw [f0 z xy] at hx ⊢
      omega
    · by_cases h' : z = y
      · subst h'
        rw [e0 z h] at hy ⊢
        omega
      · obtain ⟨k, n, -, -, hz⟩ := one z
        rw [e0 z h, f0 z h'] at hz ⊢
        omega

/-- The places of the walls and of all parts change along one axis of one part only. -/
theorem grid_slide {p : P} {x : Axis} {a b : P → Place} (h : Slides p x a b) :
    (grid b (some p) x - grid a (some p) x = 1 ∨ grid b (some p) x - grid a (some p) x = -1) ∧
      ∀ r z, r ≠ some p ∨ z ≠ x → grid b r z = grid a r z := by
  refine ⟨?_, fun r z ne => ?_⟩
  · have step := h.1
    show along (b p) x - along (a p) x = 1 ∨ along (b p) x - along (a p) x = -1
    omega
  · cases r with
    | none => rfl
    | some q =>
      refine h.2 q z fun e => ?_
      rcases ne with ne | ne
      · exact ne (congrArg some (congrArg Prod.fst e))
      · exact ne (congrArg Prod.snd e)

/-- How a slide changes the distance of two solids along an axis. -/
theorem gap_slide {p : P} {x : Axis} {a b : P → Place} (h : Slides p x a b) {r r' : Option P}
    (ne : r ≠ r') :
    (∀ z, z ≠ x → (grid b r z - grid a r z) - (grid b r' z - grid a r' z) = 0) ∧
      ((grid b r x - grid a r x) - (grid b r' x - grid a r' x) = -1 ∨
        (grid b r x - grid a r x) - (grid b r' x - grid a r' x) = 0 ∨
        (grid b r x - grid a r x) - (grid b r' x - grid a r' x) = 1) := by
  obtain ⟨one, rest⟩ := grid_slide h
  refine ⟨fun z hz => by rw [rest r z (.inr hz), rest r' z (.inr hz)]; omega, ?_⟩
  by_cases e : r = some p
  · have e' : r' ≠ some p := fun c => ne (e.trans c.symm)
    rw [rest r' x (.inl e'), e]
    omega
  · by_cases e' : r' = some p
    · rw [rest r x (.inl e), e']
      omega
    · rw [rest r x (.inl e), rest r' x (.inl e')]
      omega

/-- **A legal square is filled.** Two slides belong to two different parts, or to one part along
two different axes. Each of them can be made before or after the other one, and the four
arrangements at the corners are full. Now make both slides at once, at any speeds. Whatever
fractions `s / N` and `t / N` of the two slides have been made, no two solids overlap. -/
theorem square_filled {B : Box V} {p q : B.Part} {x y : Axis} {a b c d : B.Part → Place}
    (ne : (p, x) ≠ (q, y)) (fa : B.Fits a) (fb : B.Fits b) (fc : B.Fits c) (fd : B.Fits d)
    (ab : Slides p x a b) (bc : Slides q y b c) (ad : Slides q y a d) (dc : Slides p x d c)
    {N s t : Int} (pos : 0 < N) (s0 : 0 ≤ s) (sN : s ≤ N) (t0 : 0 ≤ t) (tN : t ≤ N) :
    Apart B.solid N (between N s t a b d) := by
  intro r r' u v rr hu hv
  refine Classical.byContradiction fun no => ?_
  obtain ⟨e0, ex⟩ := gap_slide ab rr
  obtain ⟨f0, fy⟩ := gap_slide ad rr
  have meet := fun z => show
      -N < N * ((u z + grid a r z) - (v z + grid a r' z)) +
          s * ((grid b r z - grid a r z) - (grid b r' z - grid a r' z)) +
          t * ((grid d r z - grid a r z) - (grid d r' z - grid a r' z)) ∧
        N * ((u z + grid a r z) - (v z + grid a r' z)) +
          s * ((grid b r z - grid a r z) - (grid b r' z - grid a r' z)) +
          t * ((grid d r z - grid a r z) - (grid d r' z - grid a r' z)) < N from by
    have h : ¬ (N * u z + between N s t a b d r z + N ≤ N * v z + between N s t a b d r' z ∨
        N * v z + between N s t a b d r' z + N ≤ N * u z + between N s t a b d r z) :=
      fun h => no ⟨z, h⟩
    unfold between at h
    simp only [Int.mul_sub, Int.mul_add] at h ⊢
    omega
  obtain ⟨i, j, hi, hj, zero⟩ := meet_corner pos s0 sN t0 tN e0 f0 ex fy meet
  -- the fourth corner is reached by both slides
  have fourth : ∀ r z, grid c r z = grid b r z + grid d r z - grid a r z := by
    intro r z
    by_cases h : r = some q ∧ z = y
    · have other : r ≠ some p ∨ z ≠ x := by
        by_cases e : r = some p
        · refine .inr fun e' => ne ?_
          rw [Option.some.inj (e.symm.trans h.1), e'.symm.trans h.2]
        · exact .inl e
      rw [(grid_slide dc).2 r z other, (grid_slide ab).2 r z other]
      omega
    · have other : r ≠ some q ∨ z ≠ y := by
        by_cases e : r = some q
        · exact .inr fun e' => h ⟨e, e'⟩
        · exact .inl e
      rw [(grid_slide bc).2 r z other, (grid_slide ad).2 r z other]
      omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact clear_iff.2 fa r r' u v rr hu hv fun z => by have := zero z; omega
  · exact clear_iff.2 fd r r' u v rr hu hv fun z => by have := zero z; omega
  · exact clear_iff.2 fb r r' u v rr hu hv fun z => by have := zero z; omega
  · exact clear_iff.2 fc r r' u v rr hu hv fun z => by
      have := zero z
      rw [fourth r z, fourth r' z]
      omega

/-- **A single slide is a continuous motion.** Whatever fraction of it has been made, no two solids
overlap. -/
theorem slide_filled {B : Box V} {p : B.Part} {a b : B.Part → Place} (fa : B.Fits a)
    (fb : B.Fits b) (move : Slide p a b) {N s : Int} (pos : 0 < N) (s0 : 0 ≤ s) (sN : s ≤ N) :
    Apart B.solid N (between N s 0 a b a) := by
  obtain ⟨x, ab⟩ := slide_iff.1 move
  intro r r' u v rr hu hv
  refine Classical.byContradiction fun no => ?_
  obtain ⟨e0, ex⟩ := gap_slide ab rr
  have meet := fun z => show
      -N < N * ((u z + grid a r z) - (v z + grid a r' z)) +
          s * ((grid b r z - grid a r z) - (grid b r' z - grid a r' z)) + 0 * 0 ∧
        N * ((u z + grid a r z) - (v z + grid a r' z)) +
          s * ((grid b r z - grid a r z) - (grid b r' z - grid a r' z)) + 0 * 0 < N from by
    have h : ¬ (N * u z + between N s 0 a b a r z + N ≤ N * v z + between N s 0 a b a r' z ∨
        N * v z + between N s 0 a b a r' z + N ≤ N * u z + between N s 0 a b a r z) :=
      fun h => no ⟨z, h⟩
    unfold between at h
    simp only [Int.mul_sub, Int.mul_add] at h ⊢
    omega
  obtain ⟨i, j, hi, -, zero⟩ := meet_corner (f := fun _ => 0) (y := x) pos s0 sN (Int.le_refl 0)
    (Int.le_of_lt pos) e0 (fun _ _ => rfl) ex (.inr (.inl rfl)) meet
  rcases hi with rfl | rfl
  · exact clear_iff.2 fa r r' u v rr hu hv fun z => by have := zero z; omega
  · exact clear_iff.2 fb r r' u v rr hu hv fun z => by have := zero z; omega

/-- At whole places the new measure says what it should. -/
theorem apart_iff {B : Box V} {a : B.Part → Place} {N : Int} (pos : 0 < N) :
    Apart B.solid N (fun p x => N * grid a p x) ↔ B.Fits a := by
  rw [← clear_iff]
  constructor
  · intro h p q c d ne hc hd same
    obtain ⟨x, h⟩ := h p q c d ne hc hd
    have e : N * c x + N * grid a p x = N * d x + N * grid a q x := by
      rw [← Int.mul_add, ← Int.mul_add, Int.add_comm (c x), same x, Int.add_comm (d x)]
    simp only at h
    omega
  · intro h p q c d ne hc hd
    have some : ∃ x, grid a p x + c x ≠ grid a q x + d x :=
      Classical.byContradiction fun no => h p q c d ne hc hd fun x =>
        Classical.byContradiction fun e => no ⟨x, e⟩
    obtain ⟨x, e⟩ := some
    refine ⟨x, ?_⟩
    simp only
    have far : grid a p x + c x + 1 ≤ grid a q x + d x ∨
        grid a q x + d x + 1 ≤ grid a p x + c x := by omega
    rcases far with f | f
    · have := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt pos)
      simp only [Int.mul_add, Int.mul_one] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt pos)
      simp only [Int.mul_add, Int.mul_one] at this
      omega

end Fill

/-! ### The closed box -/

/-- The parts of the box of `F` are solid, and the box can be put together. The hollow is closed on
all sides, and the walls and all parts are one block each. One level cut through the walls and the
plates opens the box. Then all pieces can be lifted straight up, one after the other. -/
def Closed [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Prop :=
  (∃ lo hi : Place, (box F).Made lo hi) ∧ ∀ a, (box F).Fits a →
    (∀ p, Whole (piece F a p)) ∧ Lifts (piece F a) Piece.turn

section Closed

variable [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
  {R : (V → Bool) → Prop}
include small

theorem closed_box : Closed F :=
  ⟨⟨_, _, build_made number_lt small⟩, fun _ fits => box_opens small fits⟩

omit small in
theorem box_parts : size (box F).Part = size V + size H + F.length := by
  show size ((V ⊕ H) ⊕ Fin F.length) = _
  rw [size_sum, size_sum, size_fin]

/-- **The closed box has exactly the loops of its rules.** Take a list of rules with at most three
choices each. Its box has one plate for every piece and one rod for every rule. Every walk of the
plates that obeys the rules can be played between any two full arrangements that show its ends. And
two plays with the same ends deform into each other exactly when the walks of the plates do. -/
theorem box_loops : SameLoops (box F).Fits plates (Meets F) :=
  build_loops number_inj number_lt small

/-- The same with a house rule about the plates. -/
theorem box_loops_under (C : (V ⊕ H → Bool) → Prop) :
    SameLoops (fun a => (box F).Fits a ∧ C (plates a)) plates fun s => Meets F s ∧ C s :=
  build_loops_under number_inj number_lt small C

/-- **Hidden pieces that keep the loops keep them in the box.** When the rules have the loops of
the puzzle `R` of the visible pieces, then the box has them too. It is also the same puzzle in the
sense of `PlatesOnRods.lean`. -/
theorem shown_loops (same : LoopsKept.SameLoops Sum.inl R (Meets F)) :
    SameLoops (box F).Fits (box F).look R ∧ (box F).Same R := by
  have h : SameLoops (box F).Fits (box F).look R := SameLoops.comp same (box_loops small)
  exact ⟨h, h.same fun _ fits => build_reads number_inj number_lt small fits⟩

end Closed

/-! ### Every set of legal positions -/

section Sets

variable {n : Nat}

noncomputable instance (R : (Fin n → Bool) → Prop) (m : Nat) : Listed (LoopsKept.Bad R × Fin m) :=
  ⟨LoopsKept.Listed.all, LoopsKept.Listed.complete⟩

/-- The short rules of `LoopsKept.lean`, written as a list. -/
noncomputable def shortRules (R : (Fin n → Bool) → Prop) :
    List (Rule (Fin n ⊕ LoopsKept.Bad R × Fin (n + 1))) :=
  (Listed.all : List (LoopsKept.Bad R × Fin (n + 2))).map fun r =>
    [LoopsKept.literal r 0, LoopsKept.literal r 1, LoopsKept.literal r 2]

theorem shortRules_small (R : (Fin n → Bool) → Prop) : ∀ c, c ∈ shortRules R → c.length ≤ 3 := by
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact Nat.le_refl 3

theorem shortRules_loops (R : (Fin n → Bool) → Prop) :
    LoopsKept.SameLoops Sum.inl R (Meets (shortRules R)) := by
  have long := LoopsKept.split_keeps_loops (fun p : LoopsKept.Bad R => LoopsKept.against p.1)
    LoopsKept.against_sharp
  have e1 : LoopsKept.Written (fun p : LoopsKept.Bad R => LoopsKept.against p.1) = R :=
    funext fun x => propext (LoopsKept.against_written x)
  have e2 : Meets (shortRules R) = LoopsKept.Full fun x =>
      LoopsKept.Chain (LoopsKept.Holds (fun p : LoopsKept.Bad R => LoopsKept.against p.1) x) := by
    funext s
    refine propext (Iff.trans ⟨fun h r => ?_, fun h c hc => ?_⟩ (LoopsKept.literal_chain s))
    · obtain ⟨l, hl, e⟩ := h _ (List.mem_map.2 ⟨r, Listed.complete r, rfl⟩)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨0, e⟩
      · exact ⟨1, e⟩
      · exact ⟨2, e⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨k, e⟩ := h r
      match k, e with
      | 0, e => exact ⟨_, by simp, e⟩
      | 1, e => exact ⟨_, by simp, e⟩
      | 2, e => exact ⟨_, by simp, e⟩
  rw [e1] at long
  rw [e2]
  exact long

/-- **Every set of legal positions is a closed box with exactly its loops.** Take `n` pieces with
two places each, and call any positions legal. There is a closed box of loose solid blocks that
shows exactly the legal positions. Every solution is shown, move by move, by a play between any two
full arrangements with the right ends. And two plays with the same ends deform into each other
exactly when the solutions that they show do. -/
theorem every_set (R : (Fin n → Bool) → Prop) :
    ∃ (H : Type) (_ : Listed H) (F : List (Rule (Fin n ⊕ H))),
      Closed F ∧ (box F).Same R ∧ SameLoops (box F).Fits (box F).look R :=
  let ⟨h, same⟩ := shown_loops (shortRules_small R) (shortRules_loops R)
  ⟨_, _, shortRules R, closed_box (shortRules_small R), same, h⟩

end Sets

/-! ### Puzzles in which a move changes many parts at once

`Puzzle`, `Solution`, `swap`, `Same` and the exact machines come from `UniversalPuzzle.lean` and
`NoIdleLoops.lean`. -/

open Classical in
/-- The moves of the puzzle that a play shows. A move is written as the pair of the positions before
and after it. Slides that do not change the reading show nothing. -/
noncomputable def moves (read : P → M) : P → List P → List (M × M)
  | _, [] => []
  | a, b :: l => if read b = read a then moves read b l else (read a, read b) :: moves read b l

/-- The plays through the arrangements in `L`, looked at through `read`, are the puzzle `Z` with
exactly its solutions and exactly its loops.

* `shown`: every position can be shown.
* `sound`: every play shows a solution.
* `full`: every solution is shown, move by move, by a play between any two arrangements with the
  right readings.
* `loops`: two plays with the same ends deform into each other exactly when they show the same
  solution, up to moves that are taken back at once. -/
structure Exact (L : (P → Place) → Prop) (read : (P → Place) → M) (Z : UniversalPuzzle.Puzzle M) :
    Prop where
  shown : ∀ p, ∃ a, L a ∧ read a = p
  sound : ∀ {a b l}, Walk L a l b → NoIdleLoops.Solution Z (read a) (moves read a l) (read b)
  full : ∀ {a b w}, L a → L b → NoIdleLoops.Solution Z (read a) w (read b) →
    ∃ l, Walk L a l b ∧ moves read a l = w
  loops : ∀ {a b l k}, Walk L a l b → Walk L a k b →
    (Deform L a l k ↔ NoIdleLoops.Same NoIdleLoops.swap (moves read a l) (moves read a k))

section Exact

variable {L : (P → Place) → Prop} {read : (P → Place) → M} {Z : UniversalPuzzle.Puzzle M}
  {a b : P → Place} {l k : List (P → Place)}

/-- **No idle loops.** A play that comes back to its start and shows no move can be shrunk to
waiting. -/
theorem Exact.idle (e : Exact L read Z) (w : Walk L a l a) (h : moves read a l = []) :
    Deform L a l [] := by
  refine (e.loops w (.stop w.first)).2 ?_
  rw [h]
  exact .refl _

/-- Between any two arrangements there is a play that shows exactly `n` moves exactly when the
puzzle has a solution with `n` moves. -/
theorem Exact.solutions (e : Exact L read Z) (ha : L a) (hb : L b) (n : Nat) :
    (∃ l, Walk L a l b ∧ (moves read a l).length = n) ↔ Z.Route (read a) n (read b) := by
  constructor
  · rintro ⟨l, w, rfl⟩
    exact (e.sound w).route
  · intro r
    obtain ⟨w, rfl, s⟩ := NoIdleLoops.solution_of_route r
    obtain ⟨l, walk, h⟩ := e.full ha hb s
    exact ⟨l, walk, by rw [h]⟩

theorem moves_append (w : Walk L a l b) (k : List (P → Place)) :
    moves read a (l ++ k) = moves read a l ++ moves read b k := by
  induction w with
  | stop _ => rfl
  | @slide a b c l _ _ _ _ ih =>
    rw [List.cons_append]
    by_cases h : read b = read a
    · simp only [moves, if_pos h, ih]
    · simp only [moves, if_neg h, ih, List.cons_append]

/-- Every play can be played backwards, and then it shows its moves backwards. -/
theorem Walk.reverse (read : (P → Place) → M) (w : Walk L a l b) :
    ∃ k, Walk L b k a ∧ moves read b k = ((moves read a l).map NoIdleLoops.swap).reverse := by
  induction w with
  | stop h => exact ⟨[], .stop h, rfl⟩
  | @slide a b c l p h move w ih =>
    obtain ⟨k, u, e⟩ := ih
    refine ⟨k ++ [a], u.append (.slide p w.first (slide_symm move) (.stop h)), ?_⟩
    rw [moves_append u, e]
    by_cases same : read b = read a
    · simp only [moves, if_pos same, if_pos same.symm, List.append_nil]
    · have other : ¬ read a = read b := fun c => same c.symm
      simp only [moves, if_neg same, if_neg other, List.map_cons, List.reverse_cons]
      rfl

/-- **Only reversible puzzles are boxes in this sense.** This holds for parts of any shape and
number, for every house rule that only forbids arrangements, and for every reading. -/
theorem Exact.reversible (e : Exact L read Z) : Z.Undoable := by
  intro p q move
  obtain ⟨a, ha, rfl⟩ := e.shown p
  obtain ⟨b, hb, rfl⟩ := e.shown q
  obtain ⟨l, w, h⟩ := e.full ha hb (.move move (.stay _))
  obtain ⟨k, u, h'⟩ := w.reverse read
  have s := e.sound u
  rw [h', h] at s
  cases s with
  | move back _ => exact back

end Exact

/-! The next three lemmas were first written for plates and rods without solids in
`SmallLoops.lean`. They say that the two notions of walk and deformation in `LoopsKept.lean` and
`NoIdleLoops.lean` are the same. -/

section Same

variable {S : (I → Bool) → Prop} {s t : I → Bool} {l k : List (I → Bool)}

theorem walk_iff : LoopsKept.Walk S s l t ↔ NoIdleLoops.Walk S s l t := by
  constructor
  · intro h
    induction h with
    | stop ok => exact .stay ok
    | move ok step _ ih => exact .step ok step ih
  · intro h
    induction h with
    | stay ok => exact .stop ok
    | step ok step _ ih => exact .move ok step ih

theorem flip_flip (s : I → Bool) (i : I) : LoopsKept.Flip i s (NoIdleLoops.flip s i) := by
  refine ⟨?_, fun j h => NoIdleLoops.put_other s _ h⟩
  show NoIdleLoops.put s i (!s i) i ≠ s i
  rw [NoIdleLoops.put_same]
  cases s i <;> simp

theorem deform_iff : LoopsKept.Deform S s l k ↔ NoIdleLoops.Deform S s l k := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons ok step _ ih => exact .later ok step ih
    | back l ok step => exact .back l ok step
    | square l _ oy oz ou f g f' g' =>
      exact .square l oy ou oz ⟨_, f⟩ ⟨_, g⟩ ⟨_, f'⟩ ⟨_, g'⟩
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later ok step _ ih => exact .cons ok step ih
    | back l ok step => exact .back l ok step
    | square l la lb lt sa at' sb bt =>
      rcases NoIdleLoops.square_kinds sa at' sb bt with e | e | ⟨i, j, ij, ea, eb, et, et'⟩
      · rw [e]
        exact .refl _ _
      · subst e
        exact (LoopsKept.Deform.back l la sa).trans (LoopsKept.Deform.back l lb sb).symm
      · subst ea eb
        refine .square l ij la lt lb (flip_flip _ i) ?_ (flip_flip _ j) ?_
        · rw [et]
          exact flip_flip _ j
        · rw [et']
          exact flip_flip _ i

end Same

section Transfer

variable {L : (P → Place) → Prop} {look : (P → Place) → K → Bool} {S : (K → Bool) → Prop}
  {read : (K → Bool) → M} {Z : UniversalPuzzle.Puzzle M} {d : Nat}

theorem moves_seen : ∀ (l : List (P → Place)) (a : P → Place),
    moves (fun a => read (look a)) a l = NoIdleLoops.solution read (look a) (seen look a l)
  | [], _ => rfl
  | b :: l, a => by
    have ih := moves_seen l b
    by_cases h : look b = look a
    · have k : read (look b) = read (look a) := congrArg read h
      simp only [moves, seen, if_pos h, if_pos k]
      rw [ih, h]
    · simp only [seen, if_neg h, NoIdleLoops.solution]
      by_cases k : read (look b) = read (look a)
      · simp only [moves, if_pos k]
        rw [NoIdleLoops.shows_same k, ih]
        rfl
      · simp only [moves, if_neg k]
        rw [NoIdleLoops.shows_move k, ih]
        rfl

/-- **An exact machine makes an exact box.** The machine has exactly the solutions and the loops of
the puzzle. The box has exactly the solutions and the loops of the machine. Then the box has exactly
those of the puzzle. -/
theorem exact_of_loops (A : SameLoops L look S) (E : NoIdleLoops.Exact S read Z d) :
    Exact L (fun a => read (look a)) Z where
  shown p := by
    obtain ⟨s, hs, rfl⟩ := E.shown p
    obtain ⟨a, ha, rfl⟩ := A.fill s hs
    exact ⟨a, ha, rfl⟩
  sound w := by
    rw [moves_seen]
    exact E.sound (walk_iff.1 (A.play w))
  full ha hb s := by
    obtain ⟨u, w, e, -⟩ := E.full (A.fit _ ha) (A.fit _ hb) s
    obtain ⟨l, walk, e'⟩ := A.lift ha hb (walk_iff.2 w)
    exact ⟨l, walk, by rw [moves_seen, e', e]⟩
  loops h k := by
    rw [moves_seen, moves_seen, A.loops h k, deform_iff]
    exact E.loops (walk_iff.1 (A.play h)) (walk_iff.1 (A.play k))

end Transfer

/-! ### Machines whose hidden pieces never move -/

section Fixed

variable {R : (V → Bool) → Prop} {W : (V → Bool) → (H → Bool) → Prop}

/-- Hidden pieces that always stay in the same setting `σ` add no loops. -/
theorem tight_fixed (σ : H → Bool) (h : ∀ x g, W x g ↔ R x ∧ g = σ) : LoopsKept.Tight R W where
  fit x g ok := ((h x g).1 ok).1
  fill x ok := ⟨σ, (h x σ).2 ⟨ok, rfl⟩⟩
  joined x f g a b := by
    have e : f = g := ((h x f).1 a).2.trans ((h x g).1 b).2.symm
    exact ⟨[], e ▸ .stop a⟩
  flat x f g a b k l := by
    have none : ∀ {f g a}, LoopsKept.Walk (W x) f a g → a = [] := by
      intro f g a w
      cases w with
      | stop _ => rfl
      | move ok step w =>
        exact absurd (((h x _).1 w.first).2.trans ((h x _).1 ok).2.symm) step.ne
    rw [none k, none l]
    exact .refl _ _
  edge x y a b _ := ⟨σ, (h x σ).2 ⟨a, rfl⟩, (h y σ).2 ⟨b, rfl⟩⟩
  edge_joined x y f g _ a b := by
    have e : f = g := ((h x f).1 a.1).2.trans ((h x g).1 b.1).2.symm
    exact ⟨[], e ▸ .stop a⟩
  square x y z u i j _ a b c d _ _ _ _ :=
    ⟨σ, (h x σ).2 ⟨a, rfl⟩, (h y σ).2 ⟨b, rfl⟩, (h z σ).2 ⟨c, rfl⟩, (h u σ).2 ⟨d, rfl⟩⟩

end Fixed

/-! ### Every finite reversible puzzle -/

section Every

variable {Z : UniversalPuzzle.Puzzle M} {d : Nat}

instance [lk : UniversalPuzzle.Listed K] : Listed K := ⟨lk.all, lk.complete⟩

theorem lift_small {F : List (Rule K)} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [lift, List.length_map]
  exact small d hd

/-- When all pieces are looked at, the box of the rules has exactly their loops. -/
theorem plain_loops [Listed K] {F : List (Rule K)} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    SameLoops (box (F.map lift)).Fits (box (F.map lift)).look (Meets F) := by
  refine (shown_loops (lift_small small) ?_).1
  have tight : LoopsKept.Tight (Meets F) fun x h => Written (F.map lift) x h :=
    tight_fixed (fun e => e.elim) fun x h =>
      ⟨fun ok => ⟨lift_written.1 ok, funext fun e => e.elim⟩, fun ok => lift_written.2 ok.1⟩
  have e : LoopsKept.Full (fun x h => Written (F.map lift) x h) = Meets (F.map lift) :=
    funext fun s => congrArg (Meets _) (join_parts s).symm
  exact e ▸ LoopsKept.same_loops tight

/-- **Rules that are exact for a puzzle make a closed box that is exact for it.** The box has one
plate for every piece and one rod for every rule. -/
theorem exact_box [Listed K] {F : List (Rule K)} (small : ∀ c, c ∈ F → c.length ≤ 3)
    {read : (K → Bool) → M} (machine : NoIdleLoops.Exact (Meets F) read Z d) :
    Closed (F.map lift) ∧ size (box (F.map lift)).Part = size K + F.length ∧
      Exact (box (F.map lift)).Fits (fun a => read ((box (F.map lift)).look a)) Z := by
  refine ⟨closed_box (lift_small small), ?_, exact_of_loops (plain_loops small) machine⟩
  rw [box_parts, List.length_map]
  rfl

/-- **A finite puzzle is a closed box of loose solid blocks with exactly its solutions and exactly
its loops if and only if its moves can be reversed.** A move may change many parts of the puzzle at
once, like a turn of the Rubik's Cube. -/
theorem every_puzzle (M : Type) [UniversalPuzzle.Listed M] (start : M)
    (Z : UniversalPuzzle.Puzzle M) :
    Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → M),
      Closed F ∧ Exact (box F).Fits (fun a => read ((box F).look a)) Z := by
  constructor
  · intro undo
    obtain ⟨K, _, F, read, _, short, machine⟩ :=
      (NoIdleLoops.exact_iff_undoable M start Z).1 undo
    obtain ⟨closed, -, exact⟩ := exact_box (K := K) (F := F) short machine
    exact ⟨K, inferInstance, F.map lift, read, closed, exact⟩
  · rintro ⟨K, _, F, read, -, exact⟩
    exact exact.reversible

/-- **A puzzle with a small move test is a small closed box.** The positions are shown by pictures
of `size V` bits, and some pictures may show no position. A circuit of `g` NAND gates tells of any
two pictures whether the first shows a position, whether the second does, and whether the two
positions are joined by a move. Every move can be reversed. Then a closed box with
`94 size V + 10 g + 117` solid parts has exactly the solutions and exactly the loops of the
puzzle. -/
theorem small_box [UniversalPuzzle.Listed V] {g : Nat} (undo : Z.Undoable) (start : M)
    (main : M → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (a b c : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (ha : ∀ x y, UniversalPuzzle.Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, UniversalPuzzle.Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q →
      (UniversalPuzzle.Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (K ⊕ Empty))) (read : (K → Bool) → M),
      Closed F ∧ size (box F).Part = 94 * UniversalPuzzle.size V + 10 * g + 117 ∧
        Exact (box F).Fits (fun a => read ((box F).look a)) Z := by
  obtain ⟨K, _, F, read, short, rules, pieces, machine⟩ :=
    NoIdleLoops.small_exact undo start main inj C a b c ha hb hc
  obtain ⟨closed, parts, exact⟩ := exact_box (K := K) (F := F) short machine
  refine ⟨K, inferInstance, F.map lift, read, closed, ?_, exact⟩
  have e : size K = UniversalPuzzle.size K := rfl
  rw [parts, e, pieces, rules]
  omega

end Every

/-! ### A small box with a real loop -/

/-- Three plates that are never all alike. The first rule asks that one of them is in the place
`true`, and the second one asks that one of them is in the place `false`. -/
def mixed : List (Rule (Fin 3)) :=
  [[(0, true), (1, true), (2, true)], [(0, false), (1, false), (2, false)]]

theorem mixed_small : ∀ c, c ∈ mixed → c.length ≤ 3 := by
  intro c hc
  simp only [mixed, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;> exact Nat.le_refl 3

theorem mixed_iff (x : Fin 3 → Bool) : Meets mixed x ↔ LoopsKept.Mixed x := by
  simp only [Meets, mixed, Holds, LoopsKept.Mixed, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- **Five solid blocks with a real loop.** The closed box of three plates and two rods has a round
trip that cannot be shrunk to waiting. It goes once around the six legal positions. -/
theorem five_blocks : Closed (mixed.map lift) ∧ size (box (mixed.map lift)).Part = 5 ∧
    ∃ a l, Walk (box (mixed.map lift)).Fits a l a ∧
      ¬ Deform (box (mixed.map lift)).Fits a l [] := by
  refine ⟨closed_box (lift_small mixed_small), ?_, ?_⟩
  · rw [box_parts, List.length_map, size_fin]
    rfl
  · have same := plain_loops mixed_small
    rw [show Meets mixed = LoopsKept.Mixed from funext fun x => propext (mixed_iff x)] at same
    have ring := LoopsKept.ring
    obtain ⟨a, fits, e⟩ := same.fill _ ring.first
    rw [← e] at ring
    obtain ⟨l, w, shows⟩ := same.lift fits fits ring
    refine ⟨a, l, w, fun d => ?_⟩
    have d := (same.loops w (.stop fits)).1 d
    rw [shows, e, show seen (box (mixed.map lift)).look a [] = [] from rfl] at d
    exact absurd (LoopsKept.turns_keep d LoopsKept.ring.first) (by decide)

/-! ### One box for all reversible puzzles of a size -/

section Switches

variable {S : Type} {Z : UniversalPuzzle.Puzzle M}

/-- The same rule with the two kinds of pieces in the other order. -/
def turnRule (c : Rule (S ⊕ K)) : Rule (K ⊕ S) :=
  c.map fun l => (match l.1 with | .inl s => .inr s | .inr k => .inl k, l.2)

theorem turnRule_holds {c : Rule (S ⊕ K)} {x : K → Bool} {σ : S → Bool} :
    Holds (turnRule c) (join x σ) ↔ UniversalPuzzle.Holds c (UniversalPuzzle.join σ x) := by
  have read : ∀ i : S ⊕ K, join x σ (match i with | .inl s => .inr s | .inr k => .inl k) =
      UniversalPuzzle.join σ x i := fun i => by cases i <;> rfl
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact ⟨m, hm, (read m.1).symm.trans e⟩
  · rintro ⟨l, hl, e⟩
    exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, (read l.1).trans e⟩

theorem turnRule_meets {F : List (Rule (S ⊕ K))} {x : K → Bool} {σ : S → Bool} :
    Meets (F.map turnRule) (join x σ) ↔ UniversalPuzzle.Setting F σ x := by
  constructor
  · intro all c hc
    exact turnRule_holds.1 (all _ (List.mem_map.2 ⟨c, hc, rfl⟩))
  · intro all c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact turnRule_holds.2 (all d hd)

/-- The full arrangements of the box in which the switches stand as in `σ`. -/
def Set [Listed K] [Listed S] (F : List (Rule (K ⊕ S))) (σ : S → Bool)
    (a : (box F).Part → Place) : Prop :=
  (box F).Fits a ∧ ∀ s, plates a (.inr s) = σ s

/-- With resting switches the box has the loops of the rules for this setting. -/
theorem set_loops [Listed K] [Listed S] {F : List (Rule (S ⊕ K))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) (σ : S → Bool) :
    SameLoops (Set (F.map turnRule) σ) (box (F.map turnRule)).look
      (UniversalPuzzle.Setting F σ) := by
  have short : ∀ c, c ∈ F.map turnRule → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [turnRule, List.length_map]
    exact small d hd
  have tight : LoopsKept.Tight (UniversalPuzzle.Setting F σ) fun x h =>
      Meets (F.map turnRule) (join x h) ∧ ∀ s, h s = σ s := by
    refine tight_fixed σ fun x h => ⟨?_, ?_⟩
    · rintro ⟨ok, e⟩
      have e : h = σ := funext e
      subst e
      exact ⟨turnRule_meets.1 ok, rfl⟩
    · rintro ⟨ok, rfl⟩
      exact ⟨turnRule_meets.2 ok, fun _ => rfl⟩
  have e : LoopsKept.Full (fun x h => Meets (F.map turnRule) (join x h) ∧ ∀ s, h s = σ s) =
      fun s => Meets (F.map turnRule) s ∧ ∀ q, s (.inr q) = σ q := by
    funext s
    have j : join (LoopsKept.look Sum.inl s) (LoopsKept.look Sum.inr s) = s := (join_parts s).symm
    show (Meets _ (join (LoopsKept.look Sum.inl s) (LoopsKept.look Sum.inr s)) ∧ _) = _
    rw [j]
    rfl
  exact SameLoops.comp (e ▸ LoopsKept.same_loops tight)
    (box_loops_under short fun t => ∀ q, t (.inr q) = σ q)

/-- **One closed box has the solutions and the loops of every reversible puzzle of its size.** Fix
`N` positions, each named once. There is one closed box with `41 N ^ 2 + 294 N + 147` solid parts.
Among its plates there is one switch for every ordered pair of positions. Take any puzzle on these
positions whose moves can be reversed, and set the switch of every pair according to whether the
puzzle has this move. The switches then stay as they are. Now the box has exactly the solutions and
exactly the loops of this puzzle. -/
theorem one_solid_box (M : Type) [UniversalPuzzle.Listed M]
    (nodup : (UniversalPuzzle.Listed.all : List M).Nodup) (start : M) :
    ∃ (K : Type) (_ : Listed K) (_ : Listed (M × M)) (F : List (Rule (K ⊕ M × M)))
      (read : (K → Bool) → M),
      Closed F ∧ size (M × M) = UniversalPuzzle.size M * UniversalPuzzle.size M ∧
      size (box F).Part = 41 * (UniversalPuzzle.size M * UniversalPuzzle.size M) +
        294 * UniversalPuzzle.size M + 147 ∧
      ∀ (Z : UniversalPuzzle.Puzzle M) (σ : M × M → Bool), Z.Undoable →
        (∀ p q, σ (p, q) = true ↔ Z.move p q) →
        Exact (Set F σ) (fun a => read ((box F).look a)) Z := by
  obtain ⟨K, _, F, read, short, rules, pieces, exact⟩ := NoIdleLoops.one_box_exact M nodup start
  let inst : Listed (M × M) := ⟨(Listed.all : List M).bind fun p =>
    (Listed.all : List M).map fun q => (p, q), fun (p, q) =>
    List.mem_bind.2 ⟨p, Listed.complete p, List.mem_map.2 ⟨q, Listed.complete q, rfl⟩⟩⟩
  have count : size (M × M) = UniversalPuzzle.size M * UniversalPuzzle.size M := by
    have row : ∀ l : List M, (l.bind fun p => (Listed.all : List M).map fun q => (p, q)).length =
        l.length * UniversalPuzzle.size M := by
      intro l
      induction l with
      | nil => exact (Nat.zero_mul _).symm
      | cons p l ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul,
          Nat.add_comm]
        rfl
    exact row _
  have small : ∀ c, c ∈ F.map turnRule → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [turnRule, List.length_map]
    exact short d hd
  refine ⟨K, inferInstance, inst, F.map turnRule, read, closed_box small, count, ?_,
    fun Z σ undo set => exact_of_loops (set_loops short σ) (exact Z σ undo set)⟩
  have e : size K = UniversalPuzzle.size K := rfl
  rw [box_parts, count, e, pieces, List.length_map, rules]
  omega

end Switches

end SolidLoops

#print axioms SolidLoops.box_loops
#print axioms SolidLoops.box_loops_under
#print axioms SolidLoops.shown_loops
#print axioms SolidLoops.every_set
#print axioms SolidLoops.every_puzzle
#print axioms SolidLoops.small_box
#print axioms SolidLoops.one_solid_box
#print axioms SolidLoops.five_blocks
#print axioms SolidLoops.square_filled
#print axioms SolidLoops.slide_filled
#print axioms SolidLoops.apart_iff
#print axioms SolidLoops.Exact.idle
#print axioms SolidLoops.Exact.solutions
#print axioms SolidLoops.Exact.reversible
#print axioms SolidLoops.play_iff
