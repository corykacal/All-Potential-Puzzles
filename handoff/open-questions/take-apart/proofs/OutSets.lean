-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Which parts of a puzzle can be gone together?

Take a puzzle apart. At every moment some set of parts is gone. Such a set is called an out-set here.
This file says exactly which families of sets are the out-sets of a puzzle.

## What is proved

The law. It holds for everything that moves reversibly: solids that slide or turn, strings, with one
part or whole groups moving and leaving. It needs two facts. A step that is possible with more parts
present is possible with fewer. A step in which nobody leaves can be made backwards.
* `out_none`, `out_join`: nothing is gone at home, and if `S` can be gone and `S'` can be gone then
  both can be gone together.
* `no_dead_end`, `all_out`, `never_lost`: whatever has been taken off so far, everything that could
  ever be taken off can still be taken off. No part ever has to be put back.
* `next_mono`, `out_iff_chain`: what can leave next depends only on the set of gone parts, and a
  larger set of gone parts never makes less possible.
* `solids_law`: the same for solids made of unit cubes in a box with a window around it.

The limits of the law.
* `finish_iff`, `building_safe_iff`, `building_dead_end`: putting together is different. If the parts
  `V` are put at home first, the others can be added without taking a part out again exactly when the
  parts outside `V` are an out-set.
* `latch_breaks_law`: one latch that clicks shut for ever is enough to break the law.

The converse.
* `families_iff`: a family of subsets of a finite set of parts is the family of out-sets of a puzzle
  exactly when it contains the empty set and is closed under union.
* `single_families_iff`: if parts leave one at a time the families are exactly the antimatroids.
* `lanes_out`, `every_family`, `every_antimatroid`: one explicit list of rules about single parts and
  pairs of parts does this. For antimatroids it is enough that one part moves in each step.
* `same_out`: how to go from rules to solids. Rules and solids that agree at the allowed places have
  the same out-sets.

Consequences.
* `forced_lane`: a way out that needs exactly the parts `A`, and not fewer, needs its own lane.
* `first_alone`: a part that can leave first and alone is gone in at least half of all out-sets.
* `union_closed_conjecture_iff`: Frankl's union-closed sets conjecture says that in every puzzle some
  part is gone in at least half of all out-sets.

## How it works

The law. The parts that are left at the end of a play were never gone, so they can make their share of
the play backwards, without the other parts, until they are at home. Then they play the second solution.

The box of lanes. A part has three coordinates: `x` chooses a lane, `z` is a level, and `y` is the way
out. On level -1 a part slides from lane to lane, on level 0 it stands in a lane, and on level 1 it can
slide out. A part must not be two levels above another one. And if the lane of `p` needs `q`, then `p`
must not be one level above `q`, or one step further out on the same level. So `p` can rise and leave
only together with `q` or after it (`safe_step`). The rules must not mention lanes, because two parts
only feel their relative displacement. So every part has its own lane spacing, and the difference of
two places tells the lane (`tell`). The rules reach two levels up and one step out and no further,
whatever the length `N` of the way out is. This matters for solids, because two parts that are far
apart do not touch.

## What was known

Union-closed families with the empty set are also called knowledge spaces, and antimatroids are known as
learning spaces: Doignon and Falmagne, "Spaces for the assessment of knowledge" (1985),
https://doi.org/10.1016/S0020-7373(85)80031-6, and Korte, Lovász and Schrader, "Greedoids" (1991). That
a process in which nothing possible is ever lost gives an antimatroid is standard there. The same kind of
argument is used for chip firing by Björner, Lovász and Shor (1991),
https://doi.org/10.1016/S0195-6698(13)80111-4. The union-closed sets conjecture is due to Frankl (1979).
No earlier result was found that links these families to taking puzzles apart.

## What is not covered

The converse is about rules for pairs of parts. Whether connected solids exist for every such list of
rules is not proved here. The bound `2 ^ n` for the number of lanes is not the best one. Nothing is said
about the number of moves.
-/

namespace OutSets

/-! ## Reversible motion with parts that leave -/

/-- No part. -/
def none {P : Type} : P → Prop := fun _ => False
/-- All parts. -/
def all {P : Type} : P → Prop := fun _ => True
/-- The parts of `U` that are not in `G`. -/
def less {P : Type} (U G : P → Prop) : P → Prop := fun p => U p ∧ ¬ G p
/-- The parts in `S` or in `S'`. -/
def join {P : Type} (S S' : P → Prop) : P → Prop := fun p => S p ∨ S' p
/-- The parts that are not in `S`. -/
def rest {P : Type} (S : P → Prop) : P → Prop := fun p => ¬ S p

theorem set_eq {P : Type} {S S' : P → Prop} (h : ∀ p, S p ↔ S' p) : S = S' :=
  funext fun p => propext (h p)

/-- Steps of a puzzle whose parts can leave, before anything is asked about going back.
`go T G a b` says: while exactly the parts `T` are present, one step leads from the arrangement `a`
to the arrangement `b`, and those present parts that are in `G` leave in it. An arrangement may also
record places of parts that are gone. The rule `fewer` makes such records harmless: what is possible
with the parts `T` is possible with fewer parts. -/
structure Steps (P A : Type) where
  go : (P → Prop) → (P → Prop) → A → A → Prop
  fewer : ∀ {T T' G : P → Prop} {a b : A}, (∀ p, T' p → T p) → go T G a b → go T' G a b

/-- Reversible motion: a step in which no present part leaves can be made backwards. -/
structure Motion (P A : Type) extends Steps P A where
  back : ∀ {T G : P → Prop} {a b : A}, (∀ p, T p → ¬ G p) → go T G a b → go T none b a

variable {P A : Type}

/-- `Play M T a U b`: from the arrangement `a` with the parts `T` present, some steps lead to the
arrangement `b` with the parts `U` present. -/
inductive Play (M : Steps P A) (T : P → Prop) (a : A) : (P → Prop) → A → Prop
  | stay : Play M T a T a
  | step {U G : P → Prop} {b c : A} : Play M T a U b → M.go U G b c → Play M T a (less U G) c

/-- `S` is an out-set: it is the set of parts that are gone in some state reached from `h`. -/
def Out (M : Steps P A) (h : A) (S : P → Prop) : Prop := ∃ a, Play M all h (rest S) a

namespace Play

theorem trans {M : Steps P A} {T U V : P → Prop} {a b c : A} (x : Play M T a U b)
    (y : Play M U b V c) : Play M T a V c := by
  induction y with
  | stay => exact x
  | step _ s ih => exact ih.step s

/-- Parts never come back during a play. -/
theorem shrinks {M : Steps P A} {T U : P → Prop} {a b : A} (x : Play M T a U b) :
    ∀ p, U p → T p := by
  induction x with
  | stay => exact fun _ h => h
  | step _ _ ih => exact fun p h => ih p h.1

/-- The same play made by some of the parts while the others are missing from the start. -/
theorem part {M : Steps P A} {T U : P → Prop} {a b : A} (x : Play M T a U b) (V : P → Prop)
    (sub : ∀ p, V p → T p) : Play M V a (fun p => V p ∧ U p) b := by
  induction x with
  | stay =>
    have e : (fun p => V p ∧ T p) = V := set_eq fun p => ⟨fun h => h.1, fun h => ⟨h, sub p h⟩⟩
    rw [e]; exact .stay
  | @step U G b c _ s ih =>
    have e : (fun p => V p ∧ less U G p) = less (fun p => V p ∧ U p) G :=
      set_eq fun p => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]; exact ih.step (M.fewer (fun p h => h.2) s)

/-- The parts that are present at the end make the same play without the others, and nobody leaves. -/
theorem alone {M : Steps P A} {T U : P → Prop} {a b : A} (x : Play M T a U b) :
    Play M U a U b := by
  have y := x.part U x.shrinks
  have e : (fun p => U p ∧ U p) = U := set_eq fun p => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  rw [e] at y; exact y

/-- The parts that are present at the end can go back to where they started. -/
theorem home_again {M : Motion P A} {T U : P → Prop} {a b : A} (x : Play M.toSteps T a U b) :
    Play M.toSteps U b U a := by
  induction x with
  | stay => exact .stay
  | @step U G b c _ s ih =>
    have s' : M.go (less U G) none c b :=
      M.back (fun p h => h.2) (M.fewer (fun p h => h.1) s)
    have e : less (less U G) none = less U G :=
      set_eq fun p => ⟨fun h => h.1, fun h => ⟨h, fun f => f⟩⟩
    have one : Play M.toSteps (less U G) c (less U G) b := by
      have y := (Play.stay (M := M.toSteps) (T := less U G) (a := c)).step s'
      rw [e] at y; exact y
    have y := ih.part (less U G) (fun p h => h.1)
    have e' : (fun p => less U G p ∧ U p) = less U G :=
      set_eq fun p => ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
    rw [e'] at y
    exact one.trans y

end Play

/-! ## The law of out-sets -/

section law
variable {M : Motion P A} {h : A}

/-- **Nothing is gone at home.** -/
theorem out_none (M : Steps P A) (h : A) : Out M h none := by
  have e : rest (none : P → Prop) = all := set_eq fun _ => ⟨fun _ => trivial, fun _ f => f⟩
  exact ⟨h, by rw [e]; exact .stay⟩

/-- **Taking apart has no dead end.** From every state that can be reached, every out-set `S` can
still be taken away. -/
theorem no_dead_end {U : P → Prop} {a : A} (x : Play M.toSteps all h U a) {S : P → Prop}
    (s : Out M.toSteps h S) : ∃ b, Play M.toSteps U a (less U S) b := by
  obtain ⟨b, y⟩ := s
  exact ⟨b, x.home_again.trans (y.part U fun _ _ => trivial)⟩

/-- **The law of out-sets.** If `S` can be gone and `S'` can be gone, then both can be gone. -/
theorem out_join {S S' : P → Prop} (s : Out M.toSteps h S) (s' : Out M.toSteps h S') :
    Out M.toSteps h (join S S') := by
  obtain ⟨a, x⟩ := s
  obtain ⟨b, y⟩ := no_dead_end x s'
  have e : rest (join S S') = less (rest S) S' :=
    set_eq fun p => ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩,
      fun h k => k.elim h.1 h.2⟩
  exact ⟨b, by rw [e]; exact x.trans y⟩

/-- The parts that can ever be gone. -/
def CanGo (M : Steps P A) (h : A) (p : P) : Prop := ∃ S, Out M h S ∧ S p

/-- **Everything that can leave leaves together.** With finitely many parts, listed in `l`, there is
one state in which all parts that can ever be gone are gone. -/
theorem all_out (l : List P) (full : ∀ p, p ∈ l) : Out M.toSteps h (CanGo M.toSteps h) := by
  have key : ∀ l : List P, ∃ S, Out M.toSteps h S ∧ ∀ p, p ∈ l → CanGo M.toSteps h p → S p := by
    intro l
    induction l with
    | nil => exact ⟨none, out_none _ _, fun p m => by cases m⟩
    | cons q l ih =>
      obtain ⟨S, s, c⟩ := ih
      rcases Classical.em (CanGo M.toSteps h q) with ⟨S', s', k⟩ | no
      · refine ⟨join S S', out_join s s', fun p m g => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · exact .inr (e ▸ k)
        · exact .inl (c p m g)
      · refine ⟨S, s, fun p m g => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · exact absurd (e ▸ g) no
        · exact c p m g
  obtain ⟨S, s, c⟩ := key l
  have e : CanGo M.toSteps h = S := set_eq fun p => ⟨c p (full p), fun k => ⟨S, s, k⟩⟩
  rw [e]; exact s

/-- From every state that can be reached, one can go on until all parts that can ever be gone are
gone. So no order of taking apart spoils anything. -/
theorem never_lost (l : List P) (full : ∀ p, p ∈ l) {U : P → Prop} {a : A}
    (x : Play M.toSteps all h U a) :
    ∃ b, Play M.toSteps U a (rest (CanGo M.toSteps h)) b := by
  obtain ⟨b, y⟩ := no_dead_end x (all_out (M := M) (h := h) l full)
  have e : less U (CanGo M.toSteps h) = rest (CanGo M.toSteps h) := by
    refine set_eq fun p => ⟨fun k => k.2, fun k => ⟨Classical.byContradiction fun n => k ?_, k⟩⟩
    refine ⟨rest U, ⟨a, ?_⟩, n⟩
    have e : rest (rest U) = U := set_eq fun p => ⟨Classical.byContradiction, fun u n => n u⟩
    rw [e]; exact x
  rw [e] at y; exact ⟨b, y⟩

/-! ## Only the set of gone parts counts -/

/-- With the parts `S` gone, the parts of `G` that are still there can leave next: from home one
moves without removing anything and then makes a step in which exactly these parts leave. -/
def Next (M : Steps P A) (h : A) (S G : P → Prop) : Prop :=
  ∃ a b, Play M (rest S) h (rest S) a ∧ M.go (rest S) G a b

/-- **More gone, more possible.** What can leave next after `S` can leave next after any larger set. -/
theorem next_mono {M : Steps P A} {h : A} {S S' G : P → Prop} (sub : ∀ p, S p → S' p)
    (x : Next M h S G) : Next M h S' G := by
  obtain ⟨a, b, p, s⟩ := x
  have y := p.part (rest S') (fun q n k => n (sub q k))
  have e : (fun p => rest S' p ∧ rest S p) = rest S' :=
    set_eq fun q => ⟨fun h => h.1, fun h => ⟨h, fun k => h (sub q k)⟩⟩
  rw [e] at y
  exact ⟨a, b, y, M.fewer (fun q n k => n (sub q k)) s⟩

/-- The sets that grow from the empty set when groups leave one after the other. -/
inductive Chain (M : Steps P A) (h : A) : (P → Prop) → Prop
  | nil : Chain M h none
  | add {S G : P → Prop} : Chain M h S → Next M h S G → Chain M h (join S G)

theorem rest_rest (U : P → Prop) : rest (rest U) = U :=
  set_eq fun _ => ⟨Classical.byContradiction, fun u n => n u⟩

/-- **The position does not matter.** The out-sets are the sets that grow from the empty set by groups
that can leave next, where "next" looks only at the set of gone parts. -/
theorem out_iff_chain {S : P → Prop} : Out M.toSteps h S ↔ Chain M.toSteps h S := by
  constructor
  · rintro ⟨a, x⟩
    have key : ∀ {U a}, Play M.toSteps all h U a → Chain M.toSteps h (rest U) := by
      intro U a x
      induction x with
      | stay =>
        have e : rest (all : P → Prop) = none := set_eq fun _ => ⟨fun h => h trivial, False.elim⟩
        rw [e]; exact .nil
      | @step U G b c x s ih =>
        have e : rest (less U G) = join (rest U) G := by
          refine set_eq fun p => ⟨fun k => ?_, fun k n => k.elim (fun f => f n.1) n.2⟩
          rcases Classical.em (U p) with u | u
          · exact .inr (Classical.byContradiction fun g => k ⟨u, g⟩)
          · exact .inl u
        rw [e]
        refine .add ih ⟨b, c, ?_, ?_⟩
        · rw [rest_rest]; exact x.alone
        · rw [rest_rest]; exact s
    have y := key x
    rwa [rest_rest] at y
  · intro c
    induction c with
    | nil => exact out_none _ _
    | @add S G _ n ih =>
      obtain ⟨a, x⟩ := ih
      obtain ⟨b, c, y, s⟩ := n
      have e : rest (join S G) = less (rest S) G :=
        set_eq fun p => ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩,
          fun h k => k.elim h.1 h.2⟩
      exact ⟨c, by rw [e]; exact ((x.trans x.home_again).trans y).step s⟩

/-! ## Putting together -/

/-- If the puzzle comes apart completely, any set `V` of parts can be put at its home places while the
other parts are still outside. Read the play backwards. -/
theorem placed (V : P → Prop) (x : Out M.toSteps h all) : ∃ b, Play M.toSteps V h none b := by
  obtain ⟨b, y⟩ := x
  have y := y.part V fun _ _ => trivial
  have e : (fun p => V p ∧ rest all p) = none := set_eq fun _ => ⟨fun h => h.2 trivial, False.elim⟩
  rw [e] at y; exact ⟨b, y⟩

/-- **When the rest can be added.** The parts `V` stand somewhere, at a place `b` from which they can
go home. Adding the other parts without taking one out is a play of taking apart read backwards. It is
possible exactly when the parts outside `V` are an out-set. -/
theorem finish_iff {V : P → Prop} {b : A} (c : Play M.toSteps V b V h) :
    Play M.toSteps all h V b ↔ Out M.toSteps h (rest V) := by
  constructor
  · intro x; exact ⟨b, by rw [rest_rest]; exact x⟩
  · rintro ⟨a, x⟩
    rw [rest_rest] at x
    exact (x.trans x.home_again).trans c.home_again

/-- **When building is safe.** Every set of parts that is put at home first can be completed without
taking a part out again exactly when every set of parts is an out-set. -/
theorem building_safe_iff :
    (∀ V : P → Prop, Play M.toSteps all h V h) ↔ ∀ S : P → Prop, Out M.toSteps h S := by
  constructor
  · intro x S; exact ⟨h, x (rest S)⟩
  · intro x V; exact (finish_iff .stay).2 (x _)

end law

/-! ## One latch breaks the law -/

/-- A slider with a left and a right end can be pushed down at each end and then stays down. The
arrangement says where the slider is and whether it is down. Part `p` can leave when the slider is
down at its end. The last rule, pushing down, has no way back. -/
def latch : Steps Bool (Bool × Bool) where
  go T G a b :=
    (a.2 = false ∧ b.2 = false ∧ (∀ p, T p → ¬ G p)) ∨
    (a.2 = true ∧ b = a ∧ (∀ p, T p → G p → p = a.1)) ∨
    (a.2 = false ∧ b = (a.1, true) ∧ (∀ p, T p → ¬ G p))
  fewer sub := by
    rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩)
    · exact .inl ⟨x, y, fun p t => z p (sub p t)⟩
    · exact .inr (.inl ⟨x, y, fun p t => z p (sub p t)⟩)
    · exact .inr (.inr ⟨x, y, fun p t => z p (sub p t)⟩)

/-- Every step of the latch puzzle in which nobody leaves has a way back, except pushing down. -/
theorem latch_back {T G : Bool → Prop} {a b : Bool × Bool}
    (s : latch.go T G a b) : latch.go T none b a ∨ (a.2 = false ∧ b = (a.1, true)) := by
  rcases s with ⟨x, y, _⟩ | ⟨x, y, _⟩ | ⟨x, y, _⟩
  · exact .inl (.inl ⟨y, x, fun _ _ f => f⟩)
  · subst y; exact .inl (.inr (.inl ⟨x, rfl, fun _ _ f => f.elim⟩))
  · exact .inr ⟨x, y⟩

theorem latch_one (p : Bool) : Out latch (true, false) (fun q => q = p) := by
  have a1 : Play latch all (true, false) (less all none) (p, false) :=
    .step .stay (.inl ⟨rfl, rfl, fun _ _ f => f⟩)
  have a2 := a1.step (G := none) (c := (p, true)) (.inr (.inr ⟨rfl, rfl, fun _ _ f => f⟩))
  have a3 := a2.step (G := fun q => q = p) (c := (p, true)) (.inr (.inl ⟨rfl, rfl, fun _ _ e => e⟩))
  have e : less (less (less all none) none) (fun q => q = p) = rest (fun q : Bool => q = p) :=
    set_eq fun q => ⟨fun h => h.2, fun h => ⟨⟨⟨trivial, fun f => f⟩, fun f => f⟩, h⟩⟩
  exact ⟨_, e ▸ a3⟩

/-- **One latch breaks the law.** In the latch puzzle each of the two parts can be taken off, and
never both. -/
theorem latch_breaks_law :
    Out latch (true, false) (fun q => q = true) ∧ Out latch (true, false) (fun q => q = false) ∧
    ¬ Out latch (true, false) (join (fun q => q = true) (fun q => q = false)) := by
  refine ⟨latch_one _, latch_one _, ?_⟩
  rintro ⟨a, x⟩
  have key : ∀ {U a}, Play latch all (true, false) U a →
      (a.2 = false → ∀ p, U p) ∧ (a.2 = true → U (!a.1)) := by
    intro U a x
    induction x with
    | stay => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
    | @step U G b c _ s ih =>
      rcases s with ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩
      · exact ⟨fun _ _ => ⟨ih.1 u _, w _ (ih.1 u _)⟩, fun t => by rw [v] at t; cases t⟩
      · subst v
        refine ⟨fun t => (by rw [u] at t; cases t), fun _ => ⟨ih.2 u, fun g => ?_⟩⟩
        have := w _ (ih.2 u) g
        cases e : c.1 <;> rw [e] at this <;> cases this
      · subst v
        exact ⟨fun t => (by cases t), fun _ => ⟨ih.1 u _, w _ (ih.1 u _)⟩⟩
  have k := key x
  cases e : a.2
  · exact (k.1 e true) (.inl rfl)
  · have := k.2 e
    cases f : a.1 <;> rw [f] at this
    · exact this (.inl rfl)
    · exact this (.inr rfl)

/-! ## Out-sets when parts leave one at a time -/

/-- At most one present part leaves in each step. -/
def OneByOne (M : Steps P A) : Prop :=
  ∀ {T G : P → Prop} {a b : A}, M.go T G a b → ∀ p q, T p → T q → G p → G q → p = q

/-- If parts leave one at a time, every nonempty out-set has a part without which it is an out-set.
Together with the law of out-sets this is the definition of an antimatroid. -/
theorem out_drop {M : Steps P A} {h : A} (one : OneByOne M) {S : P → Prop} (s : Out M h S)
    (ne : ∃ p, S p) : ∃ p, S p ∧ Out M h (less S fun q => q = p) := by
  obtain ⟨a, x⟩ := s
  have key : ∀ {U a}, Play M all h U a → (∃ p, ¬ U p) →
      ∃ p, ¬ U p ∧ Out M h (less (rest U) fun q => q = p) := by
    intro U a x
    induction x with
    | stay => exact fun ⟨_, n⟩ => absurd trivial n
    | @step U G b c x s ih =>
      intro ne
      rcases Classical.em (∃ p, U p ∧ G p) with ⟨p, u, g⟩ | no
      · refine ⟨p, fun k => k.2 g, b, ?_⟩
        have e : rest (less (rest (less U G)) fun q => q = p) = U := by
          refine set_eq fun q => ⟨fun k => Classical.byContradiction fun n => ?_, fun k n => ?_⟩
          · exact k ⟨fun l => n l.1, fun e => n (e ▸ u)⟩
          · exact n.1 ⟨k, fun g' => n.2 (one s q p k u g' g)⟩
        rw [e]; exact x
      · have e : less U G = U := set_eq fun q => ⟨fun k => k.1, fun k => ⟨k, fun g => no ⟨q, k, g⟩⟩⟩
        rw [e] at ne ⊢; exact ih ne
  obtain ⟨p, n, o⟩ := key x (ne.elim fun p k => ⟨p, fun n => n k⟩)
  rw [rest_rest] at o
  exact ⟨p, Classical.byContradiction n, o⟩

/-! ## Rules about single parts and pairs of parts -/

/-- How far a part has moved from its home place. -/
@[ext] structure Place where
  x : Int
  y : Int
  z : Int

/-- The home place. -/
def zero : Place := ⟨0, 0, 0⟩
/-- `d` added to `a`. -/
def plus (a d : Place) : Place := ⟨a.x + d.x, a.y + d.y, a.z + d.z⟩
/-- The displacement of `a` relative to `b`. -/
def minus (a b : Place) : Place := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- One unit in one of the six directions. -/
def Unit (d : Place) : Prop :=
  d = ⟨1, 0, 0⟩ ∨ d = ⟨-1, 0, 0⟩ ∨ d = ⟨0, 1, 0⟩ ∨ d = ⟨0, -1, 0⟩ ∨ d = ⟨0, 0, 1⟩ ∨ d = ⟨0, 0, -1⟩

/-- Rules for parts that slide. `room p d`: the part `p` may be at the displacement `d` from its home.
`clash p q d`: the part `p` must not be at the displacement `d` relative to the part `q`, where both
are measured from their homes. `away p d`: at `d` the part `p` is outside the window, and it leaves
when it gets there. -/
structure Rules (P : Type) where
  room : P → Place → Prop
  clash : P → P → Place → Prop
  away : P → Place → Prop

/-- The present parts obey all rules. -/
def Rules.Legal (R : Rules P) (T : P → Prop) (a : P → Place) : Prop :=
  (∀ p, T p → R.room p (a p)) ∧
  ∀ p q, T p → T q → p ≠ q → ¬ R.clash p q (minus (a p) (a q))

/-- Some present parts move together by one unit. If `single` is true, at most one part moves. -/
def Moves (single : Bool) (T : P → Prop) (a b : P → Place) : Prop :=
  ∃ d, Unit d ∧ ∃ K : P → Prop,
    (single = true → ∀ p q, T p → T q → K p → K q → p = q) ∧
    ∀ p, T p → (K p → b p = plus (a p) d) ∧ (¬ K p → b p = a p)

theorem Moves.back {single : Bool} {T : P → Prop} {a b : P → Place} (m : Moves single T a b) :
    Moves single T b a := by
  obtain ⟨d, u, K, s, k⟩ := m
  refine ⟨⟨-d.x, -d.y, -d.z⟩, ?_, K, s, fun p t => ⟨fun g => ?_, fun g => ((k p t).2 g).symm⟩⟩
  · rcases u with u | u | u | u | u | u <;> subst u <;> simp [Unit]
  · rw [(k p t).1 g]; ext <;> simp [plus] <;> omega

/-- The puzzle given by the rules. A step is legal before and after, for all parts that are present,
also those that leave in it. The parts that are then outside the window are put aside. -/
def Rules.motion (R : Rules P) (single : Bool) : Motion P (P → Place) where
  go T G a b := R.Legal T a ∧ R.Legal T b ∧ (∀ p, T p → ¬ R.away p (a p)) ∧ Moves single T a b ∧
    ∀ p, T p → (G p ↔ R.away p (b p))
  fewer := by
    rintro T T' G a b sub ⟨la, lb, ia, ⟨d, u, K, s, k⟩, g⟩
    exact ⟨⟨fun p t => la.1 p (sub p t), fun p q t t' => la.2 p q (sub p t) (sub q t')⟩,
      ⟨fun p t => lb.1 p (sub p t), fun p q t t' => lb.2 p q (sub p t) (sub q t')⟩,
      fun p t => ia p (sub p t),
      ⟨d, u, K, fun e p q t t' => s e p q (sub p t) (sub q t'), fun p t => k p (sub p t)⟩,
      fun p t => g p (sub p t)⟩
  back := by
    rintro T G a b no ⟨la, lb, ia, m, g⟩
    exact ⟨lb, la, fun p t f => no p t ((g p t).2 f), m.back,
      fun p t => ⟨False.elim, fun f => ia p t f⟩⟩

/-- All parts at home. -/
def home : P → Place := fun _ => zero

/-- The out-sets of the puzzle given by the rules. -/
def Rules.Out (R : Rules P) (single : Bool) (S : P → Prop) : Prop :=
  OutSets.Out (R.motion single).toSteps home S

/-- Real solids. `shape p` is the set of unit cubes of part `p` at home. `box` is the set of cubes of
a box or frame that stays put, and `window` is a region around the home arrangement. A part must not
share a cube with the box or with another part, and it is gone when it has no cube in the window. -/
def solids (shape : P → Place → Prop) (box window : Place → Prop) : Rules P where
  room p d := ∀ c, shape p c → ¬ box (plus c d)
  clash p q d := ∃ c, shape p c ∧ shape q (plus c d)
  away p d := ∀ c, shape p c → ¬ window (plus c d)

/-- **The law for sliding solids.** Any solids, any box and any window: if the parts `S` can be gone
together and the parts `S'` can be gone together, then all of them can be gone together. -/
theorem solids_law (shape : P → Place → Prop) (box window : Place → Prop) (single : Bool)
    {S S' : P → Prop} (s : (solids shape box window).Out single S)
    (s' : (solids shape box window).Out single S') :
    (solids shape box window).Out single (join S S') := out_join s s'

theorem Play.map {A : Type} {M M' : Steps P A}
    (f : ∀ {T G : P → Prop} {a b : A}, M.go T G a b → M'.go T G a b) {T U : P → Prop} {a b : A}
    (x : Play M T a U b) : Play M' T a U b := by
  induction x with
  | stay => exact .stay
  | step _ s ih => exact ih.step (f s)

/-- **From rules to solids.** Two lists of rules have the same out-sets when they allow the same places
to each single part, put a part aside at the same allowed places, and forbid the same pairs of allowed
places. -/
theorem same_out {R R' : Rules P}
    (room : ∀ p d, R.room p d ↔ R'.room p d)
    (away : ∀ p d, R.room p d → (R.away p d ↔ R'.away p d))
    (clash : ∀ p q a b, p ≠ q → R.room p a → R.room q b →
      ((R.clash p q (minus a b) ∨ R.clash q p (minus b a)) ↔
       (R'.clash p q (minus a b) ∨ R'.clash q p (minus b a))))
    (single : Bool) (S : P → Prop) : R.Out single S ↔ R'.Out single S := by
  have legal : ∀ T a, R.Legal T a ↔ R'.Legal T a := by
    intro T a
    constructor
    · intro l
      refine ⟨fun p t => (room p _).1 (l.1 p t), fun p q t t' n c => ?_⟩
      exact ((clash p q _ _ n (l.1 p t) (l.1 q t')).2 (.inl c)).elim (l.2 p q t t' n)
        (l.2 q p t' t n.symm)
    · intro l
      refine ⟨fun p t => (room p _).2 (l.1 p t), fun p q t t' n c => ?_⟩
      exact ((clash p q _ _ n ((room p _).2 (l.1 p t)) ((room q _).2 (l.1 q t'))).1 (.inl c)).elim
        (l.2 p q t t' n) (l.2 q p t' t n.symm)
  have go : ∀ {T G a b}, (R.motion single).go T G a b ↔ (R'.motion single).go T G a b := by
    intro T G a b
    constructor
    · rintro ⟨la, lb, ia, m, g⟩
      exact ⟨(legal _ _).1 la, (legal _ _).1 lb,
        fun p t f => ia p t ((away p _ (la.1 p t)).2 f), m,
        fun p t => (g p t).trans (away p _ (lb.1 p t))⟩
    · rintro ⟨la, lb, ia, m, g⟩
      have la' := (legal _ _).2 la
      have lb' := (legal _ _).2 lb
      exact ⟨la', lb', fun p t f => ia p t ((away p _ (la'.1 p t)).1 f), m,
        fun p t => (g p t).trans (away p _ (lb'.1 p t)).symm⟩
  exact ⟨fun ⟨a, x⟩ => ⟨a, x.map fun s => go.1 s⟩, fun ⟨a, x⟩ => ⟨a, x.map fun s => go.2 s⟩⟩

/-! ## The box of lanes -/

/-- A list of lanes for `n` parts. The lanes of a part have the numbers 1 to `m`. `opens p i` says that
lane `i` of part `p` leads out, and `needs p i q` that `q` must be gone, or leave at the same time, when
`p` leaves through this lane. -/
structure Lanes (n : Nat) where
  m : Nat
  opens : Fin n → Nat → Prop
  needs : Fin n → Nat → Fin n → Prop

namespace Lanes
variable {n : Nat} (D : Lanes n)

/-- Where lane `i` of part `p` stands. Every part has its own lane spacing. Lane 0 is at home. -/
def X (p : Fin n) (i : Nat) : Int := (i : Int) * (2 * D.m * n + 1 + p.val)

/-- The length of the corridor. -/
def L : Int := (D.m : Int) * (2 * D.m * n + 1 + n)

/-- The rules of the box of lanes, with way out of length `N`. Displacements are measured from home.
On level -1 a part can change its lane, on level 0 it stands in a lane, and on level 1 it can slide
out through an open lane. The two kinds of clashes use only relative displacements and reach at most
two levels up and one step out. -/
def box (N : Nat) : Rules (Fin n) where
  room p d :=
    (d.z = -1 ∧ d.y = 0 ∧ 0 ≤ d.x ∧ d.x ≤ D.L) ∨
    (d.z = 0 ∧ d.y = 0 ∧ ∃ i, i ≤ D.m ∧ d.x = D.X p i) ∨
    (d.z = 1 ∧ 0 ≤ d.y ∧ ∃ i, 1 ≤ i ∧ i ≤ D.m ∧ D.opens p i ∧ d.x = D.X p i)
  clash p q d :=
    (d.z = 2 ∧ d.y = 0 ∧ -D.L ≤ d.x ∧ d.x ≤ D.L) ∨
    ((d.z = 1 ∧ d.y = 0 ∨ d.z = 0 ∧ d.y = 1) ∧
      ∃ i j, 1 ≤ i ∧ i ≤ D.m ∧ j ≤ D.m ∧ D.opens p i ∧ D.needs p i q ∧ d.x = D.X p i - D.X q j)
  away _ d := (N : Int) ≤ d.y

/-- Every part of `S` has an open lane that needs only parts of `S`. -/
def Good (S : Fin n → Prop) : Prop :=
  ∀ p, S p → ∃ i, 1 ≤ i ∧ i ≤ D.m ∧ D.opens p i ∧ ∀ q, D.needs p i q → S q

theorem small {a p : Int} {m n : Nat} (h : -(m : Int) ≤ a) (h' : a ≤ m) (k : 0 ≤ p) (k' : p ≤ n) :
    -((m : Int) * n) ≤ a * p ∧ a * p ≤ (m : Int) * n := by
  have e1 : a * p ≤ (m : Int) * p := Int.mul_le_mul_of_nonneg_right h' k
  have e2 : (m : Int) * p ≤ (m : Int) * n := Int.mul_le_mul_of_nonneg_left k' (Int.ofNat_nonneg m)
  have e3 : (-(m : Int)) * p ≤ a * p := Int.mul_le_mul_of_nonneg_right h k
  rw [Int.neg_mul] at e3
  exact ⟨by omega, by omega⟩

/-- **The offsets tell the lane.** If two different parts stand in lanes, the difference of their
places tells the lane of the first. -/
theorem tell {p q : Fin n} (ne : p ≠ q) {i i' j j' : Nat} (hi : i ≤ D.m) (hi' : i' ≤ D.m)
    (hj : j ≤ D.m) (hj' : j' ≤ D.m) (e : D.X p i - D.X q j = D.X p i' - D.X q j') : i = i' := by
  have hp := p.isLt
  have hq := q.isLt
  have npq : (p.val : Int) ≠ q.val := fun h => ne (Fin.ext (by omega))
  unfold X at e
  have hp' : (p.val : Int) ≤ n ∧ 0 ≤ (p.val : Int) := by omega
  have hq' : (q.val : Int) ≤ n ∧ 0 ≤ (q.val : Int) := by omega
  generalize (p.val : Int) = P at e npq hp'
  generalize (q.val : Int) = Q at e npq hq'
  generalize D.m = m at e hi hi' hj hj'
  have sa := small (a := (i : Int) - i') (p := P) (m := m) (n := n) (by omega) (by omega)
    (by omega) (by omega)
  have sb := small (a := (j : Int) - j') (p := Q) (m := m) (n := n) (by omega) (by omega)
    (by omega) (by omega)
  have f : ((i : Int) - i') * (2 * m * n + 1 + P) = ((j : Int) - j') * (2 * m * n + 1 + Q) := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  rw [Int.mul_add, Int.mul_add _ _ Q] at f
  have f' : ((i : Int) - i' - (j - j')) * (2 * m * n + 1) =
      ((j : Int) - j') * Q - ((i : Int) - i') * P := by
    rw [Int.sub_mul]; omega
  have t : (2 : Int) * m * n = 2 * (m * n) := Int.mul_assoc _ _ _
  have nn : (0 : Int) ≤ (m : Int) * n := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  rw [t] at f'
  generalize (m : Int) * n = B at f' sa sb nn
  generalize hc : (i : Int) - i' - (j - j') = c at f'
  rcases Int.lt_trichotomy c 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) (show (0 : Int) ≤ 2 * B + 1 by omega)
    omega
  · have ab : (i : Int) - i' = j - j' := by omega
    rw [h, Int.zero_mul, ← ab, ← Int.mul_sub] at f'
    rcases Int.mul_eq_zero.1 f'.symm with g | g <;> omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) (show (0 : Int) ≤ 2 * B + 1 by omega)
    omega

/-- Lanes of one part are more than one step apart. -/
theorem spaced {p : Fin n} {i i' : Nat} (hi : i ≤ D.m) (hi' : i' ≤ D.m)
    (lo : -1 ≤ D.X p i - D.X p i') (up : D.X p i - D.X p i' ≤ 1) : i = i' := by
  apply Classical.byContradiction
  intro ne
  have mp : 0 < D.m * n := Nat.mul_pos (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)
  have mp' : (0 : Int) < (D.m : Int) * n := by exact_mod_cast mp
  unfold X at lo up
  rw [← Int.sub_mul, Int.mul_assoc 2] at lo up
  generalize (D.m : Int) * n = B at lo up mp'
  rcases Int.lt_trichotomy ((i : Int) - i') 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show (i : Int) - i' ≤ -1 by omega)
      (show (0 : Int) ≤ 2 * B + 1 + p.val by omega)
    omega
  · omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (i : Int) - i' by omega)
      (show (0 : Int) ≤ 2 * B + 1 + p.val by omega)
    omega

theorem X_zero (p : Fin n) : D.X p 0 = 0 := Int.zero_mul _

theorem X_range (p : Fin n) {i : Nat} (hi : i ≤ D.m) : 0 ≤ D.X p i ∧ D.X p i ≤ D.L := by
  have hp := p.isLt
  have mp : (0 : Int) ≤ 2 * D.m * n := by
    rw [Int.mul_assoc]; have := Int.mul_nonneg (Int.ofNat_nonneg D.m) (Int.ofNat_nonneg n); omega
  unfold X L
  refine ⟨Int.mul_nonneg (Int.ofNat_nonneg _) (by omega), ?_⟩
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    (Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _))

end Lanes

namespace Lanes
variable {n : Nat} (D : Lanes n)

/-! ### Nothing else can be gone -/

/-- While `p` is on its way out through a lane, every present part that this lane needs is on its way
out too, and at least as far. -/
def Safe (T : Fin n → Prop) (a : Fin n → Place) : Prop :=
  ∀ p, T p → (a p).z = 1 → ∀ i, 1 ≤ i → i ≤ D.m → D.opens p i → (a p).x = D.X p i →
    ∀ q, T q → D.needs p i q → (a q).z = 1 ∧ (a p).y ≤ (a q).y

theorem room_facts {N : Nat} {p : Fin n} {d : Place} (r : (D.box N).room p d) :
    (d.z = -1 ∨ d.z = 0 ∨ d.z = 1) ∧ (d.z ≠ 1 → d.y = 0) ∧ 0 ≤ d.y ∧ 0 ≤ d.x ∧ d.x ≤ D.L ∧
    (d.z ≠ -1 → ∃ j, j ≤ D.m ∧ d.x = D.X p j) := by
  rcases r with ⟨z, y, x, x'⟩ | ⟨z, y, i, hi, x⟩ | ⟨z, y, i, _, hi, _, x⟩
  · exact ⟨.inl z, fun _ => y, by omega, x, x', fun h => absurd z h⟩
  · have := D.X_range p hi
    exact ⟨.inr (.inl z), fun _ => y, by omega, by omega, by omega, fun _ => ⟨i, hi, x⟩⟩
  · have := D.X_range p hi
    exact ⟨.inr (.inr z), fun h => absurd z h, y, by omega, by omega, fun _ => ⟨i, hi, x⟩⟩

theorem safe_step {N : Nat} {single : Bool} {T : Fin n → Prop} {a b : Fin n → Place}
    (la : (D.box N).Legal T a) (lb : (D.box N).Legal T b) (m : Moves single T a b)
    (s : D.Safe T a) : D.Safe T b := by
  intro p tp zp i i1 im op xp q tq nq
  rcases Classical.em (p = q) with e | ne
  · subst e; exact ⟨zp, Int.le_refl _⟩
  obtain ⟨ap1, ap2, ap3, ap4, ap5, ap6⟩ := D.room_facts (la.1 p tp)
  obtain ⟨aq1, aq2, aq3, aq4, aq5, aq6⟩ := D.room_facts (la.1 q tq)
  obtain ⟨bp1, bp2, bp3, bp4, bp5, bp6⟩ := D.room_facts (lb.1 p tp)
  obtain ⟨bq1, bq2, bq3, bq4, bq5, bq6⟩ := D.room_facts (lb.1 q tq)
  have cl := lb.2 p q tp tq ne
  have c1 : ¬ ((b p).z - (b q).z = 2 ∧ (b p).y - (b q).y = 0) := fun h =>
    cl (.inl ⟨h.1, h.2, by show _ ≤ (b p).x - (b q).x; omega, by show (b p).x - (b q).x ≤ _; omega⟩)
  have c2 : (b q).z ≠ -1 → ¬ ((b p).z - (b q).z = 1 ∧ (b p).y - (b q).y = 0 ∨
      (b p).z - (b q).z = 0 ∧ (b p).y - (b q).y = 1) := by
    intro h k
    obtain ⟨j, jm, xj⟩ := bq6 h
    exact cl (.inr ⟨k, i, j, i1, im, jm, op, nq, by show (b p).x - (b q).x = _; rw [xp, xj]⟩)
  clear cl
  have old : (a p).z = 1 → (b p).x - (a p).x ≤ 1 → -1 ≤ (b p).x - (a p).x →
      (a q).z = 1 ∧ (a p).y ≤ (a q).y := by
    intro z u v
    obtain ⟨j, jm, xj⟩ := ap6 (by omega)
    have : i = j := D.spaced im jm (by rw [← xp, ← xj]; exact v) (by rw [← xp, ← xj]; exact u)
    subst this
    exact s p tp z i i1 im op xj q tq nq
  obtain ⟨d, u, K, _, k⟩ := m
  have kp := k p tp
  have kq := k q tq
  clear k s la lb ap6 aq6 bp6 bq6
  have hp : b p = plus (a p) d ∨ b p = a p := (Classical.em (K p)).imp kp.1 kp.2
  have hq : b q = plus (a q) d ∨ b q = a q := (Classical.em (K q)).imp kq.1 kq.2
  have old : (a p).z = 1 → (a q).z = 1 ∧ (a p).y ≤ (a q).y := by
    intro z
    refine old z ?_ ?_ <;>
    · rcases hp with e | e <;> rw [e] <;>
        rcases u with u | u | u | u | u | u <;> subst u <;> (try simp only [plus]) <;> omega
  have yz : ∀ {r : Fin n}, b r = plus (a r) d ∨ b r = a r → (b r).y = (a r).y + d.y ∧
      (b r).z = (a r).z + d.z ∨ (b r).y = (a r).y ∧ (b r).z = (a r).z := by
    rintro r (e | e) <;> rw [e]
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have dd : d.y = 0 ∧ d.z = 0 ∨ d.y = 1 ∧ d.z = 0 ∨ d.y = -1 ∧ d.z = 0 ∨
      d.y = 0 ∧ d.z = 1 ∨ d.y = 0 ∧ d.z = -1 := by
    rcases u with u | u | u | u | u | u <;> subst u <;> simp
  have hp := yz hp
  have hq := yz hq
  clear yz kp kq u ap4 ap5 aq4 aq5 bp4 bp5 bq4 bq5 xp
  generalize (a p).y = A at *
  generalize (a p).z = A' at *
  generalize (a q).y = B at *
  generalize (a q).z = B' at *
  generalize (b p).y = C at *
  generalize (b p).z = C' at *
  generalize (b q).y = E at *
  generalize (b q).z = E' at *
  generalize d.y = u at *
  generalize d.z = v at *
  subst zp
  clear bp1 bp2
  have c2 : E' ≠ -1 → ¬ (1 - E' = 1 ∧ C - E = 0) ∧ ¬ (1 - E' = 0 ∧ C - E = 1) :=
    fun h => ⟨fun k => c2 h (.inl k), fun k => c2 h (.inr k)⟩
  rcases Classical.em (A' = 1) with z | z
  · obtain ⟨o1, o2⟩ := old z
    subst z; subst o1
    clear old ap1 ap2 aq1 aq2
    rcases bq1 with e | e | e <;> subst e <;> simp at c1 c2 bq2 <;>
      rcases dd with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;> subst e' <;> omega
  · have := ap2 z
    clear old aq1 aq2 ap1 ap2
    rcases bq1 with e | e | e <;> subst e <;> simp at c1 c2 bq2 <;>
      rcases dd with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;> subst e' <;> omega

/-- In every state the gone parts are a set in which every part has a lane that needs only gone
parts. -/
theorem good_of_play {N : Nat} (pos : 1 ≤ N) {single : Bool} {U : Fin n → Prop}
    {a : Fin n → Place} (x : Play ((D.box N).motion single).toSteps all home U a) :
    D.Safe U a ∧ D.Good (rest U) := by
  induction x with
  | stay =>
    exact ⟨fun p _ z => by simp [home, zero] at z, fun p f => absurd trivial f⟩
  | @step U G b c _ s ih =>
    obtain ⟨la, lb, _, m, g⟩ := s
    have sb := D.safe_step la lb m ih.1
    refine ⟨fun p t z i i1 im o x q t' => sb p t.1 z i i1 im o x q t'.1, fun p np => ?_⟩
    rcases Classical.em (U p) with u | u
    · have gp : G p := Classical.byContradiction fun g => np ⟨u, g⟩
      have y : (N : Int) ≤ (c p).y := (g p u).1 gp
      rcases lb.1 p u with ⟨_, y', _⟩ | ⟨_, y', _⟩ | ⟨z, _, i, i1, im, o, x⟩
      · omega
      · omega
      · refine ⟨i, i1, im, o, fun q nq t => t.2 ?_⟩
        have := (sb p u z i i1 im o x q t.1 nq).2
        exact (g q t.1).2 (Int.le_trans y this)
    · obtain ⟨i, i1, im, o, nq⟩ := ih.2 p u
      exact ⟨i, i1, im, o, fun q k t => nq q k t.1⟩

/-! ### All of these can be gone -/

/-- Parts that stand in chosen lanes `l` are legal if parts in lane 0 stay low, and if the parts in `G`
are all on the same level and equally far out. -/
theorem stand {N : Nat} {T G : Fin n → Prop} {l : Fin n → Nat} {c : Fin n → Place}
    (lm : ∀ p, l p ≤ D.m) (l0 : ∀ p, ¬ G p → l p = 0)
    (lo : ∀ p, G p → 1 ≤ l p ∧ D.opens p (l p))
    (ln : ∀ p, G p → ∀ q, T q → D.needs p (l p) q → G q)
    (cx : ∀ p, (c p).x = D.X p (l p))
    (cy : ∀ p, (c p).y = 0 ∧ ((c p).z = -1 ∨ (c p).z = 0) ∨ G p ∧ (c p).z = 1 ∧ 0 ≤ (c p).y)
    (two : ∀ p q, T p → T q → ¬ ((c p).z - (c q).z = 2 ∧ (c p).y - (c q).y = 0))
    (same : ∀ p q, G p → G q → (c p).z = (c q).z ∧ (c p).y = (c q).y) :
    (D.box N).Legal T c := by
  refine ⟨fun p _ => ?_, fun p q t t' ne k => ?_⟩
  · have r := D.X_range p (lm p)
    rcases cy p with ⟨y, z | z⟩ | ⟨g, z, y⟩
    · exact .inl ⟨z, y, by rw [cx]; exact r.1, by rw [cx]; exact r.2⟩
    · exact .inr (.inl ⟨z, y, l p, lm p, cx p⟩)
    · exact .inr (.inr ⟨z, y, l p, (lo p g).1, lm p, (lo p g).2, cx p⟩)
  · rcases k with ⟨z, y, _⟩ | ⟨k, i, j, i1, im, jm, _, nq, x⟩
    · exact two p q t t' ⟨z, y⟩
    · have x : D.X p (l p) - D.X q (l q) = D.X p i - D.X q j := by rw [← cx, ← cx]; exact x
      have e := D.tell ne (lm p) im (lm q) jm x
      subst e
      have gp : G p := Classical.byContradiction fun g => by have := l0 p g; omega
      have gq := ln p gp q t' nq
      have s := same p q gp gq
      rcases k with ⟨k, _⟩ | ⟨_, k⟩
      · have k : (c p).z - (c q).z = 1 := k
        omega
      · have k : (c p).y - (c q).y = 1 := k
        omega

/-- One legal step in which nobody gets out. -/
theorem onward {N : Nat} {single : Bool} {T : Fin n → Prop} {h a b : Fin n → Place}
    (x : Play ((D.box N).motion single).toSteps T h T a) (la : (D.box N).Legal T a)
    (lb : (D.box N).Legal T b) (ia : ∀ p, (a p).y < N) (ib : ∀ p, (b p).y < N)
    (m : Moves single T a b) : Play ((D.box N).motion single).toSteps T h T b := by
  have e : less T none = T := set_eq fun p => ⟨fun k => k.1, fun k => ⟨k, fun f => f⟩⟩
  have y := x.step (M := ((D.box N).motion single).toSteps) (G := none) (c := b)
    ⟨la, lb, fun p _ k => absurd (ia p) (Int.not_lt.2 k), m,
      fun p _ => ⟨False.elim, fun k => absurd (ib p) (Int.not_lt.2 k)⟩⟩
  rw [e] at y; exact y

end Lanes

namespace Lanes
variable {n : Nat} (D : Lanes n)

/-- The parts make the same small move one after the other. -/
theorem sweep {N : Nat} {single : Bool} {T : Fin n → Prop} {h a b : Fin n → Place} {d : Place}
    (u : Unit d) (ch : ∀ p, b p = plus (a p) d ∨ b p = a p)
    (leg : ∀ k : Nat, (D.box N).Legal T fun p => if p.val < k then b p else a p)
    (ia : ∀ p, (a p).y < N) (ib : ∀ p, (b p).y < N)
    (x : Play ((D.box N).motion single).toSteps T h T a) :
    Play ((D.box N).motion single).toSteps T h T b := by
  have key : ∀ k : Nat, Play ((D.box N).motion single).toSteps T h T
      (fun p => if p.val < k then b p else a p) := by
    intro k
    induction k with
    | zero => simpa using x
    | succ k ih =>
      refine D.onward ih (leg k) (leg (k + 1)) ?_ ?_ ⟨d, u, fun p => p.val = k ∧ b p = plus (a p) d,
        ?_, ?_⟩
      · intro p; dsimp only; split
        · exact ib p
        · exact ia p
      · intro p; dsimp only; split
        · exact ib p
        · exact ia p
      · intro _ p q _ _ hp hq; exact Fin.ext (hp.1.trans hq.1.symm)
      · intro p _
        refine ⟨fun hp => ?_, fun hp => ?_⟩
        · have e := hp.1
          simp only [e, Nat.lt_succ_self, if_true, Nat.lt_irrefl, if_false]; exact hp.2
        · dsimp only
          rcases Nat.lt_trichotomy p.val k with l | l | l
          · rw [if_pos l, if_pos (Nat.lt_succ_of_lt l)]
          · rcases ch p with c | c
            · exact absurd ⟨l, c⟩ hp
            · rw [c]; split <;> split <;> rfl
          · rw [if_neg (by omega), if_neg (by omega)]
  have y := key n
  have e : (fun p : Fin n => if p.val < n then b p else a p) = b := by
    funext p; rw [if_pos p.isLt]
  rw [e] at y; exact y

/-- On level -1 all arrangements are legal. -/
theorem low {N : Nat} {T : Fin n → Prop} {c : Fin n → Place}
    (h : ∀ p, (c p).z = -1 ∧ (c p).y = 0 ∧ 0 ≤ (c p).x ∧ (c p).x ≤ D.L) : (D.box N).Legal T c := by
  refine ⟨fun p _ => .inl (h p), fun p q _ _ _ k => ?_⟩
  have hp := h p
  have hq := h q
  rcases k with ⟨z, _⟩ | ⟨⟨z, _⟩ | ⟨_, y⟩, _⟩
  · have z : (c p).z - (c q).z = 2 := z
    omega
  · have z : (c p).z - (c q).z = 1 := z
    omega
  · have y : (c p).y - (c q).y = 1 := y
    omega

/-- **A group gets out.** Let the parts `T` be present and at home. The group `G` can leave if each of
its parts has an open lane that needs no present part outside `G`. If parts move one at a time, `G`
must be a single part. -/
theorem take {N : Nat} (pos : 1 ≤ N) (single : Bool) {T G : Fin n → Prop}
    (g : ∀ p, G p → ∃ i, 1 ≤ i ∧ i ≤ D.m ∧ D.opens p i ∧ ∀ q, T q → D.needs p i q → G q)
    (one : single = true → ∀ p q, G p → G q → p = q) :
    ∃ a b, Play ((D.box N).motion single).toSteps T home T a ∧
      ((D.box N).motion single).go T G a b := by
  have pick : ∀ p, ∃ i, i ≤ D.m ∧ (¬ G p → i = 0) ∧ (G p → 1 ≤ i ∧ D.opens p i ∧
      ∀ q, T q → D.needs p i q → G q) := by
    intro p
    rcases Classical.em (G p) with k | k
    · obtain ⟨i, i1, im, o, nq⟩ := g p k
      exact ⟨i, im, fun f => absurd k f, fun _ => ⟨i1, o, nq⟩⟩
    · exact ⟨0, Nat.zero_le _, fun _ => rfl, fun f => absurd f k⟩
  let l : Fin n → Nat := fun p => Classical.choose (pick p)
  have lp : ∀ p, l p ≤ D.m ∧ (¬ G p → l p = 0) ∧ (G p → 1 ≤ l p ∧ D.opens p (l p) ∧
      ∀ q, T q → D.needs p (l p) q → G q) := fun p => Classical.choose_spec (pick p)
  generalize l = l at lp
  have N0 : (0 : Int) < N := by omega
  have dec : ∀ p, Decidable (G p) := fun p => Classical.propDecidable _
  -- legal arrangements with every part in its lane
  have st : ∀ c : Fin n → Place, (∀ p, (c p).x = D.X p (l p)) →
      (∀ p, (c p).y = 0 ∧ ((c p).z = -1 ∨ (c p).z = 0) ∨ G p ∧ (c p).z = 1 ∧ 0 ≤ (c p).y) →
      (∀ p q, T p → T q → ¬ ((c p).z - (c q).z = 2 ∧ (c p).y - (c q).y = 0)) →
      (∀ p q, G p → G q → (c p).z = (c q).z ∧ (c p).y = (c q).y) → (D.box N).Legal T c :=
    fun c => D.stand (fun p => (lp p).1) (fun p => (lp p).2.1)
      (fun p k => ⟨((lp p).2.2 k).1, ((lp p).2.2 k).2.1⟩) (fun p k => ((lp p).2.2 k).2.2)
  -- all parts go down to the corridor, one after the other
  have p1 : Play ((D.box N).motion single).toSteps T home T (fun _ => ⟨0, 0, -1⟩) := by
    refine D.sweep (d := ⟨0, 0, -1⟩) (by simp [Unit]) (fun p => .inl (by simp [plus, home, zero]))
      (fun k => ?_) (fun _ => N0) (fun _ => N0) .stay
    refine D.stand (G := none) (l := fun _ => 0) (fun _ => Nat.zero_le _) (fun _ _ => rfl)
      (fun _ f => f.elim) (fun _ f => f.elim) (fun p => ?_) (fun p => .inl ?_) (fun p q _ _ => ?_)
      (fun _ _ f => f.elim)
    · dsimp only; rw [D.X_zero]; split <;> rfl
    · dsimp only; split
      · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inr rfl⟩
    · dsimp only; split <;> split <;> simp [home, zero]
  -- they slide to their lanes
  have p2 : ∀ s : Nat, Play ((D.box N).motion single).toSteps T home T
      (fun p => ⟨if (s : Int) ≤ D.X p (l p) then s else D.X p (l p), 0, -1⟩) := by
    intro s
    induction s with
    | zero =>
      have e : (fun p => (⟨if ((0 : Nat) : Int) ≤ D.X p (l p) then ((0 : Nat) : Int) else
          D.X p (l p), 0, -1⟩ : Place)) = fun _ => ⟨0, 0, -1⟩ := by
        funext p
        have r := D.X_range p (lp p).1
        simp only [Place.mk.injEq, and_true]; split <;> omega
      rw [e]; exact p1
    | succ s ih =>
      refine D.sweep (d := ⟨1, 0, 0⟩) (by simp [Unit]) (fun p => ?_) (fun k => ?_) (fun _ => N0)
        (fun _ => N0) ih
      · simp only [plus, Place.mk.injEq]
        split <;> split <;> simp <;> omega
      · refine D.low (fun p => ?_)
        have r := D.X_range p (lp p).1
        split <;> refine ⟨rfl, rfl, ?_⟩ <;> dsimp only <;> split <;> omega
  have p2 : Play ((D.box N).motion single).toSteps T home T (fun p => ⟨D.X p (l p), 0, -1⟩) := by
    have y := p2 (D.L.toNat + 1)
    have e : (fun p => (⟨if ((D.L.toNat + 1 : Nat) : Int) ≤ D.X p (l p) then
        ((D.L.toNat + 1 : Nat) : Int) else D.X p (l p), 0, -1⟩ : Place)) =
        fun p => ⟨D.X p (l p), 0, -1⟩ := by
      funext p
      have r := D.X_range p (lp p).1
      have := Int.self_le_toNat D.L
      rw [if_neg (by omega)]
    rw [e] at y; exact y
  -- the group goes up to level 0
  have l2 := st (fun p => ⟨D.X p (l p), 0, -1⟩) (fun _ => rfl) (fun _ => .inl ⟨rfl, .inl rfl⟩)
    (fun _ _ _ _ k => by simp at k) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have l3 : (D.box N).Legal T (fun p => ⟨D.X p (l p), 0, if G p then 0 else -1⟩) := by
    refine st _ (fun _ => rfl) (fun p => .inl ⟨rfl, ?_⟩) (fun p q _ _ k => ?_)
      (fun p q k k' => ⟨by simp [k, k'], rfl⟩)
    · dsimp only; split <;> simp
    · revert k; dsimp only; split <;> split <;> simp
  have p3 := D.onward p2 l2 l3 (fun _ => N0) (fun _ => N0) ⟨⟨0, 0, 1⟩, by simp [Unit], G,
    fun e p q _ _ => one e p q, fun p _ => ⟨fun k => by simp [plus, k], fun k => by simp [k]⟩⟩
  -- the others go up to level 0, one after the other
  have p4 : Play ((D.box N).motion single).toSteps T home T (fun p => ⟨D.X p (l p), 0, 0⟩) := by
    refine D.sweep (d := ⟨0, 0, 1⟩) (by simp [Unit]) (fun p => ?_) (fun k => ?_) (fun _ => N0)
      (fun _ => N0) p3
    · simp only [plus, Place.mk.injEq]; split <;> simp
    · refine st _ (fun p => ?_) (fun p => .inl ?_) (fun p q _ _ k => ?_) (fun p q k k' => ?_)
      · split <;> rfl
      · split
        · exact ⟨rfl, .inr rfl⟩
        · refine ⟨rfl, ?_⟩; dsimp only; split <;> simp
      · revert k; split <;> split <;> (try dsimp only) <;> (try split) <;> (try split) <;> simp
      · simp only [if_pos k, if_pos k', ite_self, and_self]
  have l4 : (D.box N).Legal T (fun p => ⟨D.X p (l p), 0, 0⟩) :=
    st _ (fun _ => rfl) (fun _ => .inl ⟨rfl, .inr rfl⟩) (fun _ _ _ _ k => by simp at k)
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
  -- the group goes up to level 1 and out
  have l5 : ∀ t : Nat, (D.box N).Legal T
      (fun p => ⟨D.X p (l p), if G p then t else 0, if G p then 1 else 0⟩) := by
    intro t
    refine st _ (fun _ => rfl) (fun p => ?_) (fun p q _ _ k => ?_)
      (fun p q k k' => ⟨by simp [k, k'], by simp [k, k']⟩)
    · rcases Classical.em (G p) with k | k
      · exact .inr ⟨k, by simp [k], by simp [k]; omega⟩
      · exact .inl ⟨by simp [k], .inr (by simp [k])⟩
    · have := k.1; revert this; dsimp only; split <;> split <;> simp
  have p5 : ∀ t : Nat, t < N → Play ((D.box N).motion single).toSteps T home T
      (fun p => ⟨D.X p (l p), if G p then t else 0, if G p then 1 else 0⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine D.onward p4 l4 (l5 0) (fun _ => N0) (fun p => ?_) ⟨⟨0, 0, 1⟩, by simp [Unit], G,
        fun e p q _ _ => one e p q, fun p _ => ⟨fun k => by simp [plus, k], fun k => by simp [k]⟩⟩
      dsimp only; split <;> omega
    | succ t ih =>
      intro lt
      refine D.onward (ih (by omega)) (l5 t) (l5 (t + 1)) (fun p => ?_) (fun p => ?_)
        ⟨⟨0, 1, 0⟩, by simp [Unit], G, fun e p q _ _ => one e p q,
          fun p _ => ⟨fun k => by simp [plus, k], fun k => by simp [k]⟩⟩
      · dsimp only; split <;> omega
      · dsimp only; split <;> omega
  refine ⟨_, _, p5 (N - 1) (by omega), l5 (N - 1), l5 N, fun p _ k => ?_, ⟨⟨0, 1, 0⟩,
    by simp [Unit], G, fun e p q _ _ => one e p q, fun p _ => ⟨fun k => ?_, fun k => by simp [k]⟩⟩,
    fun p _ => ⟨fun k => ?_, fun k => Classical.byContradiction fun f => ?_⟩⟩
  · revert k; simp only [box]; split <;> omega
  · simp only [plus, k, if_true, Place.mk.injEq]; omega
  · show (N : Int) ≤ _; simp [k]
  · revert k; simp only [box, f, if_false]; omega

/-- **What can be gone in the box of lanes.** The out-sets are exactly the sets in which every part has
an open lane that needs only parts of the set. Parts may move in groups. -/
theorem lanes_out {N : Nat} (pos : 1 ≤ N) (S : Fin n → Prop) :
    (D.box N).Out false S ↔ D.Good S := by
  constructor
  · rintro ⟨a, x⟩
    have y := (D.good_of_play pos x).2
    rwa [rest_rest] at y
  · intro g
    refine out_iff_chain.2 ?_
    have e : join none S = S := set_eq fun p => ⟨fun h => h.elim False.elim id, .inr⟩
    rw [← e]
    refine .add .nil ?_
    obtain ⟨a, b, x, s⟩ := D.take pos false (T := rest none) (G := S)
      (fun p k => (g p k).elim fun i h => ⟨i, h.1, h.2.1, h.2.2.1, fun q _ => h.2.2.2 q⟩)
      (fun e => by cases e)
    exact ⟨a, b, x, s⟩

end Lanes

/-! ## Which families are families of out-sets -/

/-- Every set of the parts 0 to `n - 1` has a number below `2 ^ n`. -/
theorem numbered (n : Nat) (S : Nat → Prop) :
    ∃ i, i < 2 ^ n ∧ ∀ p, p < n → (i.testBit p = true ↔ S p) := by
  induction n with
  | zero => exact ⟨0, by decide, fun p h => absurd h (Nat.not_lt_zero p)⟩
  | succ n ih =>
    obtain ⟨i, lt, h⟩ := ih
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rcases Classical.em (S n) with s | s
    · refine ⟨2 ^ n + i, by omega, fun p hp => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with l | l
      · rw [Nat.testBit_two_pow_add_gt l]; exact h p l
      · subst l
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt]; simp [s]
    · refine ⟨i, by omega, fun p hp => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with l | l
      · exact h p l
      · subst l; rw [Nat.testBit_lt_two_pow lt]; simp [s]

/-- The set with number `i`. -/
def coded {n : Nat} (i : Nat) : Fin n → Prop := fun p => i.testBit p.val = true

theorem code_of {n : Nat} (S : Fin n → Prop) : ∃ i, i < 2 ^ n ∧ coded i = S := by
  obtain ⟨i, lt, h⟩ := numbered n fun k => ∃ l : k < n, S ⟨k, l⟩
  exact ⟨i, lt, set_eq fun p => (h p.val p.isLt).trans ⟨fun ⟨_, s⟩ => s, fun s => ⟨p.isLt, s⟩⟩⟩

/-- A family of sets that contains the empty set and with two sets their union. -/
structure UnionClosed (F : (P → Prop) → Prop) : Prop where
  empty : F none
  both : ∀ {S S' : P → Prop}, F S → F S' → F (join S S')

/-- An antimatroid: also, every nonempty set of the family has a member that can be dropped. -/
structure Antimatroid (F : (P → Prop) → Prop) extends UnionClosed F : Prop where
  drop : ∀ {S : P → Prop}, F S → (∃ p, S p) → ∃ p, S p ∧ F (less S fun q => q = p)

/-- A set is in a union-closed family if each of its elements lies in a member inside the set. -/
theorem UnionClosed.cover {n : Nat} {F : (Fin n → Prop) → Prop} (c : UnionClosed F)
    {S : Fin n → Prop} (h : ∀ p, S p → ∃ A, F A ∧ A p ∧ ∀ q, A q → S q) : F S := by
  have key : ∀ k : Nat, ∃ B, F B ∧ (∀ q, B q → S q) ∧ ∀ p : Fin n, p.val < k → S p → B p := by
    intro k
    induction k with
    | zero => exact ⟨none, c.empty, fun _ f => f.elim, fun p h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨B, fb, sub, b⟩ := ih
      rcases Classical.em (∃ p : Fin n, p.val = k ∧ S p) with ⟨p, e, s⟩ | no
      · obtain ⟨A, fa, ap, as⟩ := h p s
        refine ⟨join B A, c.both fb fa, fun q k => k.elim (sub q) (as q), fun q l sq => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
        · exact .inl (b q l sq)
        · have : q = p := Fin.ext (l.trans e.symm)
          exact .inr (this ▸ ap)
      · refine ⟨B, fb, sub, fun q l sq => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
        · exact b q l sq
        · exact absurd ⟨q, l, sq⟩ no
  obtain ⟨B, fb, sub, b⟩ := key n
  have e : B = S := set_eq fun p => ⟨sub p, b p p.isLt⟩
  rw [← e]; exact fb

/-- One lane for every part and every member of the family that contains the part. All parts of this
member have to leave together or be gone. -/
def groupLanes {n : Nat} (F : (Fin n → Prop) → Prop) : Lanes n where
  m := 2 ^ n
  opens p i := F (coded (i - 1)) ∧ coded (i - 1) p
  needs _ i q := coded (i - 1) q

/-- One lane for a part `p` and every member `A` of the family without `p` to which `p` can be added.
All of `A` has to be gone. -/
def singleLanes {n : Nat} (F : (Fin n → Prop) → Prop) : Lanes n where
  m := 2 ^ n
  opens p i := F (coded (i - 1)) ∧ F (join (coded (i - 1)) fun q => q = p)
  needs _ i q := coded (i - 1) q

/-- **Every union-closed family occurs.** The box of lanes with one lane for each member has exactly
the given family as its out-sets. Parts may move in groups. -/
theorem every_family {n : Nat} {F : (Fin n → Prop) → Prop} (c : UnionClosed F) {N : Nat}
    (pos : 1 ≤ N) (S : Fin n → Prop) : ((groupLanes F).box N).Out false S ↔ F S := by
  rw [Lanes.lanes_out _ pos]
  constructor
  · intro g
    refine c.cover fun p s => ?_
    obtain ⟨i, _, _, ⟨f, k⟩, nq⟩ := g p s
    exact ⟨_, f, k, nq⟩
  · intro f p s
    obtain ⟨i, lt, e⟩ := code_of S
    refine ⟨i + 1, by omega, by show i + 1 ≤ 2 ^ n; omega, ?_, ?_⟩
    · show F (coded i) ∧ coded i p
      rw [e]; exact ⟨f, s⟩
    · intro q k
      have k : coded i q := k
      rwa [e] at k

/-- **The families of out-sets.** A family of subsets of a finite set of parts is the family of
out-sets of some reversible motion exactly when it contains the empty set and is closed under union. -/
theorem families_iff {n : Nat} (F : (Fin n → Prop) → Prop) :
    (∃ (A : Type) (M : Motion (Fin n) A) (h : A), ∀ S, Out M.toSteps h S ↔ F S) ↔
      UnionClosed F := by
  constructor
  · rintro ⟨A, M, h, e⟩
    exact ⟨(e _).1 (out_none _ _), fun s s' => (e _).1 (out_join ((e _).2 s) ((e _).2 s'))⟩
  · intro c
    exact ⟨_, ((groupLanes F).box 1).motion false, home, every_family c (Nat.le_refl 1)⟩

/-- If at most one part moves in each step, at most one part leaves in each step. -/
theorem one_by_one (R : Rules P) : OneByOne (R.motion true).toSteps := by
  rintro T G a b ⟨_, _, ia, ⟨d, _, K, s, k⟩, g⟩ p q tp tq gp gq
  have moved : ∀ r, T r → G r → K r := fun r t g' => Classical.byContradiction fun n =>
    ia r t (by rw [← (k r t).2 n]; exact (g r t).1 g')
  exact s rfl p q tp tq (moved p tp gp) (moved q tq gq)

/-- **Every antimatroid occurs with single parts.** The box of lanes for an antimatroid has exactly
this family as its out-sets, both when groups may move and when only one part moves in each step. -/
theorem every_antimatroid {n : Nat} {F : (Fin n → Prop) → Prop} (c : Antimatroid F) {N : Nat}
    (pos : 1 ≤ N) (single : Bool) (S : Fin n → Prop) :
    ((singleLanes F).box N).Out single S ↔ F S := by
  constructor
  · rintro ⟨a, x⟩
    have g := ((singleLanes F).good_of_play pos x).2
    rw [rest_rest] at g
    refine c.cover fun p s => ?_
    obtain ⟨i, _, _, ⟨_, f⟩, nq⟩ := g p s
    exact ⟨_, f, .inr rfl, fun q k => k.elim (nq q) fun e => e ▸ s⟩
  · intro f
    refine out_iff_chain.2 ?_
    have key : ∀ (k : Nat) (S : Fin n → Prop), F S → (∀ p, S p → p.val < n) →
        (∃ l : List (Fin n), l.length = k ∧ ∀ p, S p → p ∈ l) →
        Chain (((singleLanes F).box N).motion single).toSteps home S := by
      intro k
      induction k with
      | zero =>
        rintro S _ _ ⟨l, e, h⟩
        have l0 := List.eq_nil_of_length_eq_zero e
        have e : S = none := set_eq fun p => ⟨fun s => (by have := h p s; rw [l0] at this; cases this),
          False.elim⟩
        rw [e]; exact .nil
      | succ k ih =>
        rintro S f b ⟨l, e, h⟩
        rcases Classical.em (∃ p, S p) with ne | em
        · obtain ⟨p, s, f'⟩ := c.drop f ne
          have ch := ih (less S fun q => q = p) f' (fun q k => b q k.1)
            ⟨l.erase p, by rw [List.length_erase_of_mem (h p s), e]; rfl,
              fun q k => (List.mem_erase_of_ne k.2).2 (h q k.1)⟩
          have j : join (less S fun q => q = p) (fun q => q = p) = S := by
            refine set_eq fun q => ⟨fun k => k.elim (fun k => k.1) fun e => e ▸ s, fun k => ?_⟩
            exact (Classical.em (q = p)).elim .inr fun n => .inl ⟨k, n⟩
          rw [← j]
          refine .add ch ?_
          obtain ⟨i, lt, e⟩ := code_of (less S fun q => q = p)
          obtain ⟨a, b, x, y⟩ := (singleLanes F).take pos single
            (T := rest (less S fun q => q = p)) (G := fun q => q = p)
            (by
              rintro q rfl
              refine ⟨i + 1, by omega, by show i + 1 ≤ 2 ^ n; omega, ?_, ?_⟩
              · show F (coded i) ∧ F (join (coded i) _)
                rw [e, j]; exact ⟨f', f⟩
              · intro r t k
                have k : coded i r := k
                rw [e] at k; exact absurd k t)
            (fun _ q r h h' => h.trans h'.symm)
          exact ⟨a, b, x, y⟩
        · have e : S = none := set_eq fun p => ⟨fun s => em ⟨p, s⟩, False.elim⟩
          rw [e]; exact .nil
    obtain ⟨l, h⟩ : ∃ l : List (Fin n), ∀ p, p ∈ l := by
      have : ∀ k : Nat, ∃ l : List (Fin n), ∀ p : Fin n, p.val < k → p ∈ l := by
        intro k
        induction k with
        | zero => exact ⟨[], fun p h => absurd h (Nat.not_lt_zero _)⟩
        | succ k ih =>
          obtain ⟨l, h⟩ := ih
          rcases Nat.lt_or_ge k n with lt | ge
          · refine ⟨⟨k, lt⟩ :: l, fun p hp => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with u | u
            · exact List.mem_cons_of_mem _ (h p u)
            · have : p = ⟨k, lt⟩ := Fin.ext u
              rw [this]; exact List.mem_cons_self _ _
          · exact ⟨l, fun p _ => h p (by omega)⟩
      obtain ⟨l, h⟩ := this n
      exact ⟨l, fun p => h p p.isLt⟩
    exact key _ S f (fun p _ => p.isLt) ⟨l, rfl, fun p _ => h p⟩

/-- **The families when parts leave one at a time.** They are exactly the antimatroids. -/
theorem single_families_iff {n : Nat} (F : (Fin n → Prop) → Prop) :
    (∃ (A : Type) (M : Motion (Fin n) A) (h : A), OneByOne M.toSteps ∧
      ∀ S, Out M.toSteps h S ↔ F S) ↔ Antimatroid F := by
  constructor
  · rintro ⟨A, M, h, one, e⟩
    refine { empty := (e _).1 (out_none _ _)
             both := fun s s' => (e _).1 (out_join ((e _).2 s) ((e _).2 s'))
             drop := fun s ne => ?_ }
    obtain ⟨p, k, o⟩ := out_drop one ((e _).2 s) ne
    exact ⟨p, k, (e _).1 o⟩
  · intro c
    exact ⟨_, ((singleLanes F).box 1).motion true, home, one_by_one _,
      every_antimatroid c (Nat.le_refl 1) true⟩

/-! ## Consequences -/

/-- **Forced lanes.** Let `p` be able to follow the set `A`, and let it be unable to follow `A` with any
one part missing, though that smaller set is an out-set too. Then `p` has a lane that needs exactly the
parts of `A` and perhaps `p` itself. So different sets `A` of this kind need different lanes. -/
theorem forced_lane {n : Nat} (D : Lanes n) {p : Fin n} {A : Fin n → Prop} (out : ¬ A p)
    (yes : D.Good (join A fun q => q = p))
    (sub : ∀ a, A a → D.Good (less A fun q => q = a))
    (no : ∀ a, A a → ¬ D.Good (join (less A fun q => q = a) fun q => q = p)) :
    ∃ i, 1 ≤ i ∧ i ≤ D.m ∧ D.opens p i ∧ ∀ q, q ≠ p → (D.needs p i q ↔ A q) := by
  obtain ⟨i, i1, im, o, nq⟩ := yes p (.inr rfl)
  refine ⟨i, i1, im, o, fun q ne => ⟨fun k => (nq q k).resolve_right ne, fun a => ?_⟩⟩
  apply Classical.byContradiction
  intro free
  refine no q a fun r k => ?_
  rcases k with k | k
  · obtain ⟨j, j1, jm, o', nr⟩ := sub q a r k
    exact ⟨j, j1, jm, o', fun s t => .inl (nr s t)⟩
  · subst k
    refine ⟨i, i1, im, o, fun s t => (nq s t).elim (fun u => .inl ⟨u, fun e => ?_⟩) .inr⟩
    exact free (e ▸ t)

/-- **A dead end in putting together.** There is a puzzle with two parts that comes apart completely.
Part 1 can be put at its home place first. Then part 0 can only be added after part 1 is taken out
again. Think of two coins in a tube that is closed below, with part 1 on top. -/
theorem building_dead_end : ∃ (A : Type) (M : Motion (Fin 2) A) (h : A),
    Out M.toSteps h all ∧ (∃ b, Play M.toSteps (fun p => p = 1) h none b) ∧
    ¬ Play M.toSteps all h (fun p => p = 1) h := by
  have c : UnionClosed (fun S : Fin 2 → Prop => S 0 → S 1) :=
    ⟨fun f => f.elim, fun f f' k => k.elim (fun k => .inl (f k)) fun k => .inr (f' k)⟩
  obtain ⟨A, M, h, e⟩ := (families_iff _).2 c
  have a : Out M.toSteps h all := (e _).2 fun _ => trivial
  refine ⟨A, M, h, a, placed _ a, fun x => ?_⟩
  have o := (e _).1 ((finish_iff (V := fun p => p = 1) .stay).1 x)
  exact o (fun k => by cases k) rfl

/-- Part `p` is in at least half of the sets of the family: the sets without `p` can be sent to
different sets with `p`. -/
def InHalf (F : (P → Prop) → Prop) (p : P) : Prop :=
  ∃ f : (P → Prop) → (P → Prop), (∀ S, F S → ¬ S p → F (f S) ∧ f S p) ∧
    ∀ S S', F S → ¬ S p → F S' → ¬ S' p → f S = f S' → S = S'

/-- **A part that can leave first and alone** is gone in at least half of all out-sets. -/
theorem first_alone {A : Type} {M : Motion P A} {h : A} {p : P}
    (s : Out M.toSteps h fun q => q = p) : InHalf (Out M.toSteps h) p := by
  refine ⟨fun S => join S fun q => q = p, fun S o _ => ⟨out_join o s, .inr rfl⟩,
    fun S S' _ n _ n' e => set_eq fun q => ?_⟩
  have k : (S q ∨ q = p) ↔ (S' q ∨ q = p) := iff_of_eq (congrFun e q)
  constructor
  · intro x; exact (k.1 (.inl x)).resolve_right fun e => n (e ▸ x)
  · intro x; exact (k.2 (.inl x)).resolve_right fun e => n' (e ▸ x)

/-- **The union-closed sets conjecture is about puzzles.** The first statement is Frankl's conjecture for
families with the empty set. The second says that in every puzzle with finitely many parts, of which
some part can leave, some part is gone in at least half of all out-sets. -/
theorem union_closed_conjecture_iff :
    (∀ (n : Nat) (F : (Fin n → Prop) → Prop), UnionClosed F → (∃ S p, F S ∧ S p) →
      ∃ p, InHalf F p) ↔
    (∀ (n : Nat) (A : Type) (M : Motion (Fin n) A) (h : A), (∃ S p, Out M.toSteps h S ∧ S p) →
      ∃ p, InHalf (Out M.toSteps h) p) := by
  constructor
  · intro x n A M h
    exact x n _ ((families_iff _).1 ⟨A, M, h, fun _ => Iff.rfl⟩)
  · intro x n F c
    obtain ⟨A, M, h, e⟩ := (families_iff F).2 c
    have e : Out M.toSteps h = F := funext fun S => propext (e S)
    have y := x n A M h
    rw [e] at y; exact y

end OutSets
