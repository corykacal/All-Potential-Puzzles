-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/- Prepend `HiddenDefs.lean`. -/
/-!
How many pushes does a maze with invisible walls cost?

A knob sticks out of a closed plate and can be pushed from room to room. Hidden walls below stop it.
The player sees where the knob is and feels when it is stopped. The map of all possible passages is
known. Which passages are closed is not known. A push against a wall costs one push, like a move.

What is proved. Here N is the number of rooms and E the number of possible passages. Several passages
may join the same two rooms.

* `tour_price`. There is one plan that reaches the goal with at most E + N - 2 pushes for every hidden
  set of walls that leaves the goal reachable.
* `tour_price_three`. With at least three rooms, E + N - 3 pushes are enough.
* `few_walls`. If at most k passages are closed and some open way from start to goal has length L, then
  one plan, which does not know L, needs at most k (2 L - 1) + L = (2 k + 1) L - k pushes.
* `arms_force`. Take m separate ways of length L from start to goal and close the last passage of all
  ways but one. Every plan needs L + (m - 1)(2 L - 1) pushes for one of these m layouts.
* `arms_exact`. So for these maps, with k = m - 1, the number in `few_walls` cannot be lowered.
* `arms_two_exact`. For L = 2 the number is 3 m - 1 = E + N - 3, so the number in
  `tour_price_three` cannot be lowered either.

How the proofs work. For the first bound the player explores and never pushes toward a room that was
visited already. Add three numbers: the untried passages, the rooms not yet visited, and the length of
the way back to the start. Every push lowers the sum by at least one. A wall uses up a passage. A move
into a new room uses up a passage and a room and makes the way back one longer. A step back makes the
way back one shorter. At the goal the way back still has a positive length. If all passages between
start and goal are tried first, it has length at least two.

For the second bound the player walks along a shortest way that may still be open. At a wall he walks
back to the start and chooses again. For the lower bound every way is said to be closed at its last
passage, as long as another way is left.

What was known. That exploring in depth takes every passage at most twice is classical (Tremaux,
Tarry). The factor 2 k + 1 is due to S. Westphal, A note on the k-Canadian Traveller Problem,
Information Processing Letters 106 (2008), for travellers who see a blocked road when they stand at its
end. Here a wall is found only by pushing and the push costs one. That changes the exact numbers to
(2 k + 1) L - k.

What is not covered. Nothing here says which plan is best for a given map. The lower bound for all
maps (every useful passage must be tried), complete graphs, ladders and grids are treated in the note
`research/observation/walls_by_touch.md` and not in this file.
-/

namespace WallsByTouch

set_option linter.unusedSectionVars false

open HiddenPlay

variable {V P : Type} [DecidableEq V] [DecidableEq P]

/-- A map: every passage `p` joins the rooms `a p` and `b p`. -/
structure Map (V P : Type) where
  a : P → V
  b : P → V

/-- The passage `p` joins `x` and `y`. -/
def Map.Joins (G : Map V P) (p : P) (x y : V) : Prop :=
  (G.a p = x ∧ G.b p = y) ∨ (G.b p = x ∧ G.a p = y)

instance (G : Map V P) (p : P) (x y : V) : Decidable (G.Joins p x y) := by
  unfold Map.Joins; exact inferInstance

theorem Map.Joins.symm {G : Map V P} {p : P} {x y : V} (h : G.Joins p x y) : G.Joins p y x := by
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inr ⟨k, h⟩
  · exact Or.inl ⟨k, h⟩

/-- The closed plate. A state is the room of the knob and the set of walls. The player sees the room.
A push names a passage. It is blocked if there is a wall or if the passage does not start here. -/
def Map.box (G : Map V P) : Hidden (V × (P → Bool)) P V where
  go p s := if s.2 p then none else
    if G.a p = s.1 then some (G.b p, s.2) else if G.b p = s.1 then some (G.a p, s.2) else none
  see s := s.1

theorem go_open (G : Map V P) {W : P → Bool} {p : P} {x y : V} (o : W p = false)
    (j : G.Joins p x y) : G.box.go p (x, W) = some (y, W) := by
  rcases j with ⟨h, k⟩ | ⟨h, k⟩
  · simp [Map.box, o, h, k]
  · by_cases e : G.a p = x
    · have : x = y := by rw [← e, k]
      subst this; simp [Map.box, o, h, k]
    · simp only [Map.box, o, h, k]
      have : ¬ y = x := by rw [← k]; exact e
      simp [this]

theorem go_wall (G : Map V P) {W : P → Bool} {p : P} {x : V} (o : W p = true) :
    G.box.go p (x, W) = none := by simp [Map.box, o]

theorem go_off (G : Map V P) {W : P → Bool} {p : P} {x : V} (h : G.a p ≠ x) (k : G.b p ≠ x) :
    G.box.go p (x, W) = none := by simp [Map.box, h, k]

/-- The plate is reversible: the same passage leads back. -/
theorem box_reversible (G : Map V P) : G.box.Reversible := by
  refine ⟨id, ?_⟩
  rintro p ⟨x, W⟩ ⟨y, W'⟩ h
  by_cases o : W p = true
  · rw [go_wall G o] at h; cases h
  · have o : W p = false := by simpa using o
    by_cases e : G.a p = x
    · rw [go_open G o (Or.inl ⟨e, rfl⟩)] at h
      injection h with h; injection h with h1 h2; subst h1; subst h2
      exact go_open G o (Or.inr ⟨rfl, e⟩)
    · by_cases e' : G.b p = x
      · rw [go_open G o (Or.inr ⟨e', rfl⟩)] at h
        injection h with h; injection h with h1 h2; subst h1; subst h2
        exact go_open G o (Or.inl ⟨rfl, e'⟩)
      · rw [go_off G e e'] at h; cases h

/-- A walk through open passages. -/
inductive Walk (G : Map V P) (W : P → Bool) : V → List P → V → Prop
  | nil (x : V) : Walk G W x [] x
  | cons {x y z : V} {p : P} {l : List P} :
      W p = false → G.Joins p x y → Walk G W y l z → Walk G W x (p :: l) z

/-- What the player meets during a plan: the last room. -/
abbrev endRoom (G : Map V P) (f : Plan P (Bool × V)) (W : P → Bool) (x : V) : V :=
  (f.last G.box G.box.feel (x, W)).1

/-- The number of pushes, those against walls included. -/
abbrev price (G : Map V P) (f : Plan P (Bool × V)) (W : P → Bool) (x : V) : Nat :=
  f.cost G.box G.box.feel (x, W)

section steps
variable (G : Map V P) {W : P → Bool} {p : P} {x y : V} (next : Bool × V → Plan P (Bool × V))

theorem push_open (o : W p = false) (j : G.Joins p x y) :
    endRoom G (.push p next) W x = endRoom G (next (true, y)) W y ∧
    price G (.push p next) W x = price G (next (true, y)) W y + 1 := by
  have h := go_open G o j
  have hs : G.box.step p (x, W) = (y, W) := by simp [Hidden.step, h]
  have hf : G.box.feel p (x, W) = (true, y) := by
    simp only [Hidden.feel, hs, h]; rfl
  simp [endRoom, price, Plan.last, Plan.cost, hs, hf]

theorem push_none (h : G.box.go p (x, W) = none) :
    endRoom G (.push p next) W x = endRoom G (next (false, x)) W x ∧
    price G (.push p next) W x = price G (next (false, x)) W x + 1 := by
  have hs : G.box.step p (x, W) = (x, W) := by simp [Hidden.step, h]
  have hf : G.box.feel p (x, W) = (false, x) := by
    simp only [Hidden.feel, hs, h]; rfl
  simp [endRoom, price, Plan.last, Plan.cost, hs, hf]

end steps

/-! ### Exploring in depth -/

/-- The passage leads from `v` to a room that was not visited. -/
def fresh (G : Map V P) (v : V) (uv : List V) (p : P) : Bool :=
  decide ((G.a p = v ∧ G.b p ∈ uv) ∨ (G.b p = v ∧ G.a p ∈ uv))

theorem fresh_iff (G : Map V P) {v : V} {uv : List V} {p : P} :
    fresh G v uv p = true ↔ ∃ y, G.Joins p v y ∧ y ∈ uv := by
  simp only [fresh, decide_eq_true_eq, Map.Joins]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨_, Or.inl ⟨h, rfl⟩, k⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩, k⟩
  · rintro ⟨y, ⟨h, rfl⟩ | ⟨h, rfl⟩, k⟩
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨h, k⟩

/-- Explore. `st` is the way back, `un` the untried passages, `uv` the rooms not visited. -/
def explore (G : Map V P) (t : V) :
    Nat → V → List (P × V) → List P → List V → Plan P (Bool × V)
  | 0, _, _, _, _ => .stop
  | n + 1, v, st, un, uv =>
    if v = t then .stop else
    match un.find? (fresh G v uv) with
    | some p => .push p fun r =>
        if r.1 then explore G t n r.2 ((p, v) :: st) (un.erase p) (uv.filter (fun z => z ≠ r.2))
        else explore G t n v st (un.erase p) uv
    | none =>
      match st with
      | [] => .stop
      | (p, u) :: st' => .push p fun _ => explore G t n u st' un uv

/-- The way back leads through open passages to the start. -/
def Back (G : Map V P) (W : P → Bool) (s : V) : V → List (P × V) → Prop
  | v, [] => v = s
  | v, (p, u) :: st => W p = false ∧ G.Joins p v u ∧ Back G W s u st

/-- What is true at every moment of the exploration. -/
structure Inv (G : Map V P) (W : P → Bool) (s t v : V) (st : List (P × V)) (un : List P)
    (uv : List V) : Prop where
  back : Back G W s v st
  here : v ∉ uv
  path : ∀ q ∈ st, q.2 ∉ uv
  goal : t ∈ uv ∨ v = t
  untried : ∀ p x y, W p = false → G.Joins p x y → y ∈ uv → p ∈ un
  done : ∀ p x y, W p = false → G.Joins p x y → x ∉ uv → x ≠ v → (∀ q ∈ st, q.2 ≠ x) → y ∉ uv

theorem filter_short {x : V} : ∀ {l : List V}, x ∈ l →
    (l.filter (fun z => z ≠ x)).length + 1 ≤ l.length
  | [], h => absurd h (List.not_mem_nil _)
  | y :: l, h => by
    by_cases e : y = x
    · subst e
      have := List.length_filter_le (fun z => decide (z ≠ y)) l
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_False, Bool.false_eq_true,
        if_false, List.length_cons]
      simpa using this
    · have m : x ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      have := filter_short m
      simp only [List.filter_cons, ne_eq, e, not_false_eq_true, decide_True, if_true,
        List.length_cons] at this ⊢
      omega

theorem closed_walk {G : Map V P} {W : P → Bool} {uv : List V} {x t : V} {l : List P}
    (w : Walk G W x l t) (c : ∀ p x y, W p = false → G.Joins p x y → x ∉ uv → y ∉ uv)
    (h : x ∉ uv) : t ∉ uv := by
  induction w with
  | nil => exact h
  | cons o j _ ih => exact ih (c _ _ _ o j h)

theorem walk_in {G : Map V P} {W : P → Bool} {rooms : List V} {x t : V} {l : List P}
    (c : ∀ p x y, G.Joins p x y → x ∈ rooms → y ∈ rooms) (w : Walk G W x l t)
    (h : x ∈ rooms) : t ∈ rooms := by
  induction w with
  | nil => exact h
  | cons _ j _ ih => exact ih (c _ _ _ j h)

theorem explore_good (G : Map V P) {W : P → Bool} {s t : V} {l : List P} (w : Walk G W s l t)
    (c : Nat) (far : ∀ st, Back G W s t st → c ≤ st.length) :
    ∀ n v st un uv, Inv G W s t v st un uv → s ∉ uv →
      un.length + st.length + uv.length ≤ n →
      endRoom G (explore G t n v st un uv) W v = t ∧
      price G (explore G t n v st un uv) W v + c ≤ un.length + st.length + uv.length := by
  intro n
  induction n with
  | zero =>
    intro v st un uv I hs hn
    have h0 : uv = [] := List.length_eq_zero.1 (by omega)
    have hv : v = t := by
      rcases I.goal with h | h
      · rw [h0] at h; cases h
      · exact h
    subst hv
    refine ⟨rfl, ?_⟩
    have := far st I.back
    show 0 + c ≤ _
    omega
  | succ n ih =>
    intro v st un uv I hs hn
    by_cases e : v = t
    · subst e
      have := far st I.back
      have h1 : explore G v (n + 1) v st un uv = .stop := by simp [explore]
      rw [h1]
      refine ⟨rfl, ?_⟩
      show 0 + c ≤ _
      omega
    · have tu : t ∈ uv := I.goal.resolve_right e
      cases hf : un.find? (fresh G v uv) with
      | some p =>
        have pu : p ∈ un := List.mem_of_find?_eq_some hf
        have pf : fresh G v uv p = true := List.find?_some hf
        obtain ⟨y, j, yu⟩ := (fresh_iff G).1 pf
        have le := List.length_erase_of_mem pu
        have pos := List.length_pos_of_mem pu
        have hx : explore G t (n + 1) v st un uv = .push p fun r =>
            if r.1 then explore G t n r.2 ((p, v) :: st) (un.erase p)
              (uv.filter (fun z => z ≠ r.2))
            else explore G t n v st (un.erase p) uv := by
          simp only [explore, if_neg e, hf]
        rw [hx]
        cases o : W p with
        | false =>
          obtain ⟨h1, h2⟩ := push_open G (fun r =>
            if r.1 then explore G t n r.2 ((p, v) :: st) (un.erase p)
              (uv.filter (fun z => z ≠ r.2))
            else explore G t n v st (un.erase p) uv) o j
          rw [h1, h2]
          have sh := filter_short yu
          have sub : ∀ z, z ∉ uv → z ∉ uv.filter (fun z => z ≠ y) := by
            intro z hz h; exact hz (List.mem_filter.1 h).1
          have I' : Inv G W s t y ((p, v) :: st) (un.erase p) (uv.filter (fun z => z ≠ y)) := by
            constructor
            · exact ⟨o, j.symm, I.back⟩
            · intro h; have := (List.mem_filter.1 h).2; simp at this
            · intro q hq
              rcases List.mem_cons.1 hq with h | h
              · subst h; exact sub _ I.here
              · exact sub _ (I.path q h)
            · by_cases ty : y = t
              · exact Or.inr ty
              · left; exact List.mem_filter.2 ⟨tu, by simpa using fun h => ty h.symm⟩
            · intro p' x z o' j' hz
              obtain ⟨hz1, hz2⟩ := List.mem_filter.1 hz
              have zy : z ≠ y := by simpa using hz2
              have zv : z ≠ v := fun h => I.here (h ▸ hz1)
              have m := I.untried p' x z o' j' hz1
              by_cases pp : p' = p
              · subst pp
                rcases j with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;> rcases j' with ⟨k1, k2⟩ | ⟨k1, k2⟩
                · exact absurd (k2.symm.trans j2) zy
                · exact absurd (k2.symm.trans j1) zv
                · exact absurd (k2.symm.trans j1) zv
                · exact absurd (k2.symm.trans j2) zy
              · exact (List.mem_erase_of_ne pp).2 m
            · intro p' x z o' j' hx' xy hst
              have xo : x ∉ uv := by
                intro h; exact hx' (List.mem_filter.2 ⟨h, by simpa using xy⟩)
              have xv : x ≠ v := fun h => hst (p, v) (List.mem_cons_self _ _) h.symm
              exact sub _ (I.done p' x z o' j' xo xv
                (fun q hq => hst q (List.mem_cons_of_mem _ hq)))
          have hm : (un.erase p).length + ((p, v) :: st).length +
              (uv.filter (fun z => z ≠ y)).length + 1 ≤ un.length + st.length + uv.length := by
            simp only [List.length_cons]; omega
          have := ih y _ _ _ I' (sub _ hs) (by omega)
          simp only [if_true]
          exact ⟨this.1, by omega⟩
        | true =>
          obtain ⟨h1, h2⟩ := push_none G (fun r =>
            if r.1 then explore G t n r.2 ((p, v) :: st) (un.erase p)
              (uv.filter (fun z => z ≠ r.2))
            else explore G t n v st (un.erase p) uv) (go_wall G (x := v) o)
          rw [h1, h2]
          have I' : Inv G W s t v st (un.erase p) uv := by
            refine ⟨I.back, I.here, I.path, I.goal, ?_, I.done⟩
            intro p' x z o' j' hz
            have pp : p' ≠ p := by intro h; subst h; rw [o] at o'; cases o'
            exact (List.mem_erase_of_ne pp).2 (I.untried p' x z o' j' hz)
          have := ih v st _ _ I' hs (by omega)
          simp only [Bool.false_eq_true, if_false]
          exact ⟨this.1, by omega⟩
      | none =>
        have nv : ∀ p z, W p = false → G.Joins p v z → z ∉ uv := by
          intro p z o j hz
          have := List.find?_eq_none.1 hf p (I.untried p v z o j hz)
          exact this ((fresh_iff G).2 ⟨z, j, hz⟩)
        cases st with
        | nil =>
          exfalso
          refine closed_walk w ?_ hs tu
          intro p x y o j hx
          by_cases xv : x = v
          · subst xv; exact nv p y o j
          · exact I.done p x y o j hx xv (fun q hq => absurd hq (List.not_mem_nil _))
        | cons q st =>
          obtain ⟨p, u⟩ := q
          obtain ⟨o, j, bk⟩ := I.back
          have hx : explore G t (n + 1) v ((p, u) :: st) un uv =
              .push p fun _ => explore G t n u st un uv := by
            simp only [explore, if_neg e, hf]
          rw [hx]
          obtain ⟨h1, h2⟩ := push_open G (fun _ => explore G t n u st un uv) o j
          rw [h1, h2]
          have I' : Inv G W s t u st un uv := by
            refine ⟨bk, I.path _ (List.mem_cons_self _ _),
              fun q hq => I.path q (List.mem_cons_of_mem _ hq), Or.inl tu, I.untried, ?_⟩
            intro p' x z o' j' hx' xu hst
            by_cases xv : x = v
            · subst xv; exact nv p' z o' j'
            · refine I.done p' x z o' j' hx' xv ?_
              intro q hq
              rcases List.mem_cons.1 hq with h | h
              · subst h; exact fun h => xu h.symm
              · exact hst q h
          simp only [List.length_cons] at hn ⊢
          have := ih u st _ _ I' hs (by omega)
          exact ⟨this.1, by omega⟩

/-- At the start nothing is explored. `un` holds all passages that may be open. -/
theorem explore_start (G : Map V P) {W : P → Bool} {s t : V} (st : s ≠ t) (rooms : List V)
    (all : ∀ p, G.a p ∈ rooms ∧ G.b p ∈ rooms) (hs : s ∈ rooms) (un : List P)
    (unall : ∀ p, W p = false → p ∈ un) {l : List P} (w : Walk G W s l t)
    (c : Nat) (far : ∀ st, Back G W s t st → c ≤ st.length) :
    let f := explore G t (un.length + rooms.length) s [] un (rooms.filter (fun z => z ≠ s))
    endRoom G f W s = t ∧ price G f W s + c + 1 ≤ un.length + rooms.length := by
  have sh := filter_short hs
  have two : ∀ p x y, G.Joins p x y → x ∈ rooms ∧ y ∈ rooms := by
    rintro p x y (⟨h, k⟩ | ⟨h, k⟩)
    · rw [← h, ← k]; exact all p
    · rw [← h, ← k]; exact ⟨(all p).2, (all p).1⟩
  have ns : s ∉ rooms.filter (fun z => z ≠ s) := by
    intro h; have := (List.mem_filter.1 h).2; simp at this
  have hh : ∀ x, x ∈ rooms → x ∉ rooms.filter (fun z => z ≠ s) → x = s := by
    intro x hx h
    by_cases e : x = s
    · exact e
    · exact absurd (List.mem_filter.2 ⟨hx, by simpa using e⟩) h
  have tr : t ∈ rooms := by
    cases w with
    | nil => exact hs
    | cons _ j w =>
      refine Classical.byContradiction fun h => ?_
      exact h (walk_in (fun p x y j _ => (two p x y j).2) w (two _ _ _ j).2)
  have I : Inv G W s t s [] un (rooms.filter (fun z => z ≠ s)) := by
    refine ⟨rfl, ns, fun q h => absurd h (List.not_mem_nil _), ?_, fun p x y o _ _ => unall p o, ?_⟩
    · left; exact List.mem_filter.2 ⟨tr, by simpa using fun h => st h.symm⟩
    · intro p x y _ j hx xs _
      exact absurd (hh x (two _ _ _ j).1 hx) xs
  have := explore_good G w c far (un.length + rooms.length) s [] un _ I ns
    (by simp only [List.length_nil]; omega)
  simp only [List.length_nil] at this
  exact ⟨this.1, by omega⟩

/-- **The price of any maze with invisible walls.** `rooms` lists the rooms and `passages` the
possible passages. One plan reaches the goal with at most E + N - 2 pushes for every set of walls that
leaves the goal reachable. -/
theorem tour_price (G : Map V P) {s t : V} (st : s ≠ t) (rooms : List V) (passages : List P)
    (all : ∀ p, G.a p ∈ rooms ∧ G.b p ∈ rooms) (hs : s ∈ rooms) (every : ∀ p, p ∈ passages) :
    ∃ f : Plan P (Bool × V), ∀ (W : P → Bool) (l : List P), Walk G W s l t →
      endRoom G f W s = t ∧ price G f W s + 2 ≤ passages.length + rooms.length := by
  refine ⟨explore G t (passages.length + rooms.length) s [] passages
    (rooms.filter (fun z => z ≠ s)), fun W l w => ?_⟩
  exact explore_start G st rooms all hs passages (fun p _ => every p) w 1 (by
    intro b hb
    cases b with
    | nil => exact absurd hb.symm st
    | cons _ _ => simp)

/-- Try a list of passages one after the other until one is open. -/
def tryAll (q : Plan P (Bool × V)) : List P → Plan P (Bool × V)
  | [] => q
  | p :: l => .push p fun r => if r.1 then .stop else tryAll q l

theorem tryAll_good (G : Map V P) {W : P → Bool} {s t : V} (q : Plan P (Bool × V)) :
    ∀ l : List P, (∀ p ∈ l, G.Joins p s t) →
      (endRoom G (tryAll q l) W s = t ∧ price G (tryAll q l) W s ≤ l.length) ∨
      ((∀ p ∈ l, W p = true) ∧ endRoom G (tryAll q l) W s = endRoom G q W s ∧
        price G (tryAll q l) W s = price G q W s + l.length)
  | [], _ => Or.inr ⟨fun p h => absurd h (List.not_mem_nil _), rfl, rfl⟩
  | p :: l, h => by
    have j := h p (List.mem_cons_self _ _)
    simp only [tryAll]
    cases o : W p with
    | false =>
      obtain ⟨h1, h2⟩ := push_open G (fun r => if r.1 then .stop else tryAll q l) o j
      left; rw [h1, h2]
      refine ⟨rfl, ?_⟩
      simp [price, Plan.cost]
    | true =>
      obtain ⟨h1, h2⟩ := push_none G (fun r => if r.1 then .stop else tryAll q l)
        (go_wall G (x := s) o)
      rw [h1, h2]
      simp only [Bool.false_eq_true, if_false, List.length_cons]
      rcases tryAll_good G (W := W) q l (fun p hp => h p (List.mem_cons_of_mem _ hp)) with k | k
      · left; exact ⟨k.1, by omega⟩
      · right
        refine ⟨?_, k.2.1, by omega⟩
        intro p' hp
        rcases List.mem_cons.1 hp with e | e
        · subst e; exact o
        · exact k.1 p' e

/-- **One push less.** With at least three rooms E + N - 3 pushes are enough. -/
theorem tour_price_three (G : Map V P) {s t : V} (st : s ≠ t) (rooms : List V) (passages : List P)
    (all : ∀ p, G.a p ∈ rooms ∧ G.b p ∈ rooms) (hs : s ∈ rooms) (every : ∀ p, p ∈ passages)
    (three : 3 ≤ rooms.length) :
    ∃ f : Plan P (Bool × V), ∀ (W : P → Bool) (l : List P), Walk G W s l t →
      endRoom G f W s = t ∧ price G f W s + 3 ≤ passages.length + rooms.length := by
  let D := passages.filter (fun p => decide (G.Joins p s t))
  let R := passages.filter (fun p => !decide (G.Joins p s t))
  have len : D.length + R.length = passages.length := by
    have : ∀ l : List P, (l.filter (fun p => decide (G.Joins p s t))).length +
        (l.filter (fun p => !decide (G.Joins p s t))).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        by_cases h : G.Joins p s t
        · simp only [List.filter_cons, h, decide_True, if_true, Bool.not_true, Bool.false_eq_true,
            if_false, List.length_cons]; omega
        · simp only [List.filter_cons, h, decide_False, if_true, Bool.not_false, Bool.false_eq_true,
            if_false, List.length_cons]; omega
    exact this passages
  refine ⟨tryAll (explore G t (R.length + rooms.length) s [] R (rooms.filter (fun z => z ≠ s))) D,
    fun W l w => ?_⟩
  rcases tryAll_good G (W := W) (s := s) (t := t)
      (explore G t (R.length + rooms.length) s [] R (rooms.filter (fun z => z ≠ s))) D
      (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) with k | k
  · exact ⟨k.1, by omega⟩
  · obtain ⟨shut, k1, k2⟩ := k
    have no : ∀ p, W p = false → ¬ G.Joins p s t := by
      intro p o j
      have := shut p (List.mem_filter.2 ⟨every p, decide_eq_true j⟩)
      rw [o] at this; cases this
    have := explore_start G st rooms all hs R
      (fun p o => List.mem_filter.2 ⟨every p, by simp [no p o]⟩) w 2 (by
        intro b hb
        match b, hb with
        | [], hb => exact absurd hb.symm st
        | [(p, u)], ⟨o, j, hb⟩ =>
          have hb : u = s := hb
          subst hb; exact absurd j.symm (no p o)
        | _ :: _ :: _, _ => simp)
    rw [k1, k2]
    exact ⟨this.1, by omega⟩

/-! ### At most k walls -/

/-- Walk back along a list of passages and then go on with `q`. -/
def retreat (q : Plan P (Bool × V)) : List P → Plan P (Bool × V)
  | [] => q
  | p :: l => .push p fun _ => retreat q l

/-- Follow a way. At a wall walk back and go on with a plan that may use the wall found. -/
def follow (next : P → Plan P (Bool × V)) : List P → List P → Plan P (Bool × V)
  | _, [] => .stop
  | back, p :: l => .push p fun r =>
      if r.1 then follow next (p :: back) l else retreat (next p) back

theorem retreat_good (G : Map V P) {W : P → Bool} (q : Plan P (Bool × V)) {x s : V} {l : List P}
    (w : Walk G W x l s) :
    endRoom G (retreat q l) W x = endRoom G q W s ∧
      price G (retreat q l) W x = price G q W s + l.length := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons o j _ ih =>
    simp only [retreat]
    obtain ⟨h1, h2⟩ := push_open G (fun _ => retreat q _) o j
    rw [h1, h2, List.length_cons]
    exact ⟨ih.1, by omega⟩

/-- The way is followed to the end, or a wall on it is found. -/
theorem follow_good (G : Map V P) {W C : P → Bool} (next : P → Plan P (Bool × V)) {s t : V} :
    ∀ (l back : List P) (x : V), Walk G C x l t → Walk G W x back s →
      (endRoom G (follow next back l) W x = t ∧ price G (follow next back l) W x = l.length) ∨
      ∃ p, C p = false ∧ W p = true ∧
        endRoom G (follow next back l) W x = endRoom G (next p) W s ∧
        price G (follow next back l) W x + 1 ≤
          price G (next p) W s + 2 * l.length + back.length := by
  intro l
  induction l with
  | nil =>
    intro back x c _
    cases c
    exact Or.inl ⟨rfl, rfl⟩
  | cons p l ih =>
    intro back x c b
    cases c with
    | cons o j c =>
      rename_i y
      simp only [follow]
      cases w : W p with
      | false =>
        obtain ⟨h1, h2⟩ := push_open G (fun r =>
          if r.1 then follow next (p :: back) l else retreat (next p) back) w j
        rw [h1, h2]
        simp only [if_true]
        rcases ih (p :: back) y c (.cons w j.symm b) with k | ⟨q, k1, k2, k3, k4⟩
        · left; exact ⟨k.1, by rw [k.2]; rfl⟩
        · right; refine ⟨q, k1, k2, k3, ?_⟩
          simp only [List.length_cons] at k4 ⊢; omega
      | true =>
        obtain ⟨h1, h2⟩ := push_none G (fun r =>
          if r.1 then follow next (p :: back) l else retreat (next p) back) (go_wall G (x := x) w)
        rw [h1, h2]
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨k1, k2⟩ := retreat_good G (next p) b
        right; refine ⟨p, o, w, k1, ?_⟩
        rw [k2]; simp only [List.length_cons]; omega

/-- The known walls. -/
def known (C : List P) : P → Bool := fun p => decide (p ∈ C)

/-- A shortest way that avoids the known walls, if there is a way. -/
theorem shortest (G : Map V P) (C : List P) (s t : V) :
    ∃ r : List P, ∀ l, Walk G (known C) s l t → Walk G (known C) s r t ∧ r.length ≤ l.length := by
  refine Classical.byCases (p := ∃ l, Walk G (known C) s l t) ?_ ?_
  · rintro ⟨l, w⟩
    have : ∀ n l, l.length ≤ n → Walk G (known C) s l t →
        ∃ r, Walk G (known C) s r t ∧ ∀ l, Walk G (known C) s l t → r.length ≤ l.length := by
      intro n
      induction n with
      | zero => exact fun l h w => ⟨l, w, fun _ _ => by omega⟩
      | succ n ih =>
        intro l h w
        refine Classical.byCases (p := ∃ l', Walk G (known C) s l' t ∧ l'.length < l.length) ?_ ?_
        · rintro ⟨l', w', h'⟩; exact ih l' (by omega) w'
        · intro no
          exact ⟨l, w, fun l' w' => Nat.le_of_not_lt fun h' => no ⟨l', w', h'⟩⟩
    obtain ⟨r, h1, h2⟩ := this _ l (Nat.le_refl _) w
    exact ⟨r, fun l' w' => ⟨h1, h2 l' w'⟩⟩
  · exact fun no => ⟨[], fun l w => absurd ⟨l, w⟩ no⟩

noncomputable def way (G : Map V P) (s t : V) (C : List P) : List P :=
  Classical.choose (shortest G C s t)

/-- Take a shortest way that may be open. At a wall return and choose again. -/
noncomputable def retry (G : Map V P) (s t : V) : Nat → List P → Plan P (Bool × V)
  | 0, C => follow (fun _ => .stop) [] (way G s t C)
  | k + 1, C => follow (fun p => retry G s t k (p :: C)) [] (way G s t C)

theorem walk_mono {G : Map V P} {W C : P → Bool} (h : ∀ p, W p = false → C p = false)
    {x t : V} {l : List P} (w : Walk G W x l t) : Walk G C x l t := by
  induction w with
  | nil => exact .nil _
  | cons o j _ ih => exact .cons (h _ o) j ih

theorem retry_good (G : Map V P) {W : P → Bool} {s t : V} {l : List P} (w : Walk G W s l t) :
    ∀ k (C D : List P), D.length ≤ k → (∀ p ∈ C, W p = true) →
      (∀ p, W p = true → p ∈ C ∨ p ∈ D) →
      endRoom G (retry G s t k C) W s = t ∧
      price G (retry G s t k C) W s ≤ k * (2 * l.length - 1) + l.length := by
  intro k
  induction k with
  | zero =>
    intro C D hD hC hW
    have D0 : D = [] := List.length_eq_zero.1 (by omega)
    subst D0
    have le : ∀ p, W p = false → known C p = false := by
      intro p o; simp only [known, decide_eq_false_iff_not]
      intro h; rw [hC p h] at o; cases o
    obtain ⟨r, rl⟩ := Classical.choose_spec (shortest G C s t) l (walk_mono le w)
    simp only [retry]
    rcases follow_good G (W := W) (fun _ => .stop) (way G s t C) [] s r (.nil s) with
      h | ⟨p, h1, h2, _⟩
    · refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [h2]; simpa using rl
    · rcases hW p h2 with h | h
      · simp [known, h] at h1
      · cases h
  | succ k ih =>
    intro C D hD hC hW
    have le : ∀ p, W p = false → known C p = false := by
      intro p o; simp only [known, decide_eq_false_iff_not]
      intro h; rw [hC p h] at o; cases o
    obtain ⟨r, rl⟩ := Classical.choose_spec (shortest G C s t) l (walk_mono le w)
    have rl : (way G s t C).length ≤ l.length := rl
    simp only [retry]
    rw [Nat.succ_mul]
    rcases follow_good G (W := W) (fun p => retry G s t k (p :: C)) (way G s t C) [] s r (.nil s)
      with h | ⟨p, h1, h2, h3, h4⟩
    · refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [h2]; omega
    · have pC : p ∉ C := by simpa [known] using h1
      have pD : p ∈ D := (hW p h2).resolve_left pC
      have := List.length_erase_of_mem pD
      have pos := List.length_pos_of_mem pD
      have g := ih (p :: C) (D.erase p) (by omega)
        (by
          intro q hq
          rcases List.mem_cons.1 hq with e | e
          · subst e; exact h2
          · exact hC q e)
        (by
          intro q hq
          by_cases e : q = p
          · subst e; exact Or.inl (List.mem_cons_self _ _)
          · rcases hW q hq with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr ((List.mem_erase_of_ne e).2 h))
      rw [h3]
      refine ⟨g.1, ?_⟩
      simp only [List.length_nil] at h4
      omega

/-- **Few walls.** One plan for a map and a number k. If at most k passages are closed and an open way
of length L leads from `s` to `t`, the plan ends at `t` after at most k (2 L - 1) + L pushes. The plan
does not depend on L. -/
theorem few_walls (G : Map V P) (s t : V) (k : Nat) :
    ∃ f : Plan P (Bool × V), ∀ (W : P → Bool) (D l : List P), D.length ≤ k →
      (∀ p, W p = true → p ∈ D) → Walk G W s l t →
      endRoom G f W s = t ∧ price G f W s ≤ k * (2 * l.length - 1) + l.length :=
  ⟨retry G s t k [], fun _ D _ hD hW w => retry_good G w k [] D hD
    (fun p h => absurd h (List.not_mem_nil p)) (fun p h => Or.inr (hW p h))⟩

/-! ### Separate ways of the same length -/

/-- Room number `d` on way `i`. All ways share the start and the goal. -/
def spot (L i d : Nat) : Nat × Nat := (if d = 0 ∨ d = L then 0 else i, d)

/-- `m` separate ways of length `L` from `(0, 0)` to `(0, L)`. -/
def arms (m L : Nat) : Map (Nat × Nat) (Fin m × Fin L) where
  a p := spot L p.1 p.2
  b p := spot L p.1 (p.2 + 1)

/-- Every way but `j` is closed at its last passage. -/
def oneOpen (m L : Nat) (j : Fin m) : Fin m × Fin L → Bool :=
  fun p => decide (p.2.val + 1 = L ∧ p.1 ≠ j)

/-- What a player has to pay who stands at depth `d` of way `i` while the ways in `A` may be open. -/
def need (L : Nat) (A : List Nat) (i d : Nat) : Nat :=
  if d = 0 ∨ i ∈ A then L + (A.length - 1) * (2 * L - 1) - d
  else L + (A.length - 1) * (2 * L - 1) + d

theorem spot_eq {L i d i' d' : Nat} (h : spot L i d = spot L i' d') :
    d = d' ∧ (i = i' ∨ d = 0 ∨ d = L) := by
  simp only [spot, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  refine ⟨rfl, ?_⟩
  by_cases e : d = 0 ∨ d = L
  · exact Or.inr e
  · rw [if_neg e, if_neg e] at h1; exact Or.inl h1

theorem need_step {L : Nat} {A : List Nat} {i d : Nat} (_ : d + 1 < L) :
    need L A i d ≤ need L A i (d + 1) + 1 ∧ need L A i (d + 1) ≤ need L A i d + 1 := by
  unfold need
  generalize (A.length - 1) * (2 * L - 1) = z
  by_cases e : i ∈ A
  · simp only [e, or_true, if_true]; omega
  · by_cases d0 : d = 0
    · subst d0; simp only [e, true_or, if_true, or_false, Nat.add_one_ne_zero, if_false]; omega
    · simp only [e, d0, or_false, Nat.add_one_ne_zero, if_false]; omega

theorem need_hub {L : Nat} {A : List Nat} {i i' : Nat} : need L A i 0 = need L A i' 0 := by
  simp [need]

/-- Every plan that always wins costs at least `need` for one of the layouts left. -/
theorem arms_need (m L : Nat) (hL : 0 < L) (q : Plan (Fin m × Fin L) (Bool × (Nat × Nat))) :
    ∀ (A : List (Fin m)) (i d : Nat), A ≠ [] → A.Nodup → d < L →
      (∀ j ∈ A, endRoom (arms m L) q (oneOpen m L j) (spot L i d) = (0, L)) →
      ∃ j ∈ A, need L (A.map Fin.val) i d ≤ price (arms m L) q (oneOpen m L j) (spot L i d) := by
  induction q with
  | stop =>
    intro A i d ne _ hd win
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil A ne
    have := win j hj
    have : (spot L i d).2 = L := by
      show ((spot L i d : Nat × Nat)).2 = L
      have e : spot L i d = (0, L) := this
      rw [e]
    simp only [spot] at this; omega
  | push p next ih =>
    intro A i d ne nd hd win
    -- the same answer for all layouts left: go on with the next plan
    have keep : ∀ (r : Bool × (Nat × Nat)) (i' d' : Nat) (A' : List (Fin m)), A' ≠ [] → A'.Nodup →
        (∀ j ∈ A', j ∈ A) → d' < L →
        need L (A.map Fin.val) i d ≤ need L (A'.map Fin.val) i' d' + 1 →
        (∀ j ∈ A', endRoom (arms m L) (.push p next) (oneOpen m L j) (spot L i d) =
            endRoom (arms m L) (next r) (oneOpen m L j) (spot L i' d') ∧
          price (arms m L) (.push p next) (oneOpen m L j) (spot L i d) =
            price (arms m L) (next r) (oneOpen m L j) (spot L i' d') + 1) →
        ∃ j ∈ A, need L (A.map Fin.val) i d ≤
          price (arms m L) (.push p next) (oneOpen m L j) (spot L i d) := by
      intro r i' d' A' ne' nd' sub hd' hn same
      obtain ⟨j, hj, h⟩ := ih r A' i' d' ne' nd' hd' (fun j hj => by
        rw [← (same j hj).1]; exact win j (sub j hj))
      exact ⟨j, sub j hj, by rw [(same j hj).2]; omega⟩
    obtain ⟨⟨x, hx⟩, ⟨e, he⟩⟩ := p
    by_cases ja : spot L x e = spot L i d
    · obtain ⟨ed, side⟩ := spot_eq ja
      subst ed
      have xi : x = i ∨ e = 0 := by omega
      have nx : need L (A.map Fin.val) i e = need L (A.map Fin.val) x e := by
        rcases xi with h | h
        · rw [h]
        · subst h; exact need_hub
      by_cases last : e + 1 = L
      · by_cases mem : (⟨x, hx⟩ : Fin m) ∈ A
        · by_cases one : A.erase ⟨x, hx⟩ = []
          · -- the last way left
            have len := List.length_erase_of_mem mem
            rw [one] at len
            have pos := List.length_pos_of_mem mem
            refine ⟨_, mem, ?_⟩
            have mx : x ∈ A.map Fin.val := List.mem_map.2 ⟨_, mem, rfl⟩
            have : need L (A.map Fin.val) i e = 1 := by
              rw [nx]; unfold need
              rw [if_pos (Or.inr mx), List.length_map]
              have : A.length - 1 = 0 := by simpa using len.symm
              rw [this]; omega
            rw [this]
            show 1 ≤ Plan.cost _ _ (.push _ next) _
            simp only [Plan.cost]; omega
          · have mx : x ∈ A.map Fin.val := List.mem_map.2 ⟨_, mem, rfl⟩
            have nmx : x ∉ (A.erase ⟨x, hx⟩).map Fin.val := by
              intro h
              obtain ⟨y, hy, e⟩ := List.mem_map.1 h
              have : y = ⟨x, hx⟩ := Fin.ext e
              subst this
              exact (List.Nodup.not_mem_erase nd) hy
            refine keep (false, spot L i e) x e (A.erase ⟨x, hx⟩) one (nd.erase _)
              (fun j hj => List.mem_of_mem_erase hj) hd ?_ ?_
            · rw [nx]
              have len := List.length_erase_of_mem mem
              have _pos : 0 < (A.erase ⟨x, hx⟩).length := by
                cases h : A.erase ⟨x, hx⟩ with
                | nil => exact absurd h one
                | cons _ _ => simp
              obtain ⟨z, hz⟩ : ∃ z, A.length = z + 2 := ⟨A.length - 2, by omega⟩
              unfold need
              rw [if_pos (Or.inr mx), List.length_map, List.length_map]
              have h1 : A.length - 1 = z + 1 := by omega
              have h2 : (A.erase ⟨x, hx⟩).length - 1 = z := by omega
              rw [h1, h2, Nat.succ_mul]
              generalize z * (2 * L - 1) = y
              by_cases e0 : e = 0
              · rw [if_pos (Or.inl e0)]; omega
              · rw [if_neg (by simp only [e0, false_or]; exact nmx)]; omega
            · intro j hj
              have jx : (⟨x, hx⟩ : Fin m) ≠ j := by
                intro h; subst h; exact (List.Nodup.not_mem_erase nd) hj
              have := push_none (arms m L) (W := oneOpen m L j) (x := spot L i e) next
                (go_wall (arms m L) (p := (⟨x, hx⟩, ⟨e, he⟩)) (by simp [oneOpen, last, jx]))
              rw [this.1, this.2, ja]
              exact ⟨rfl, rfl⟩
        · refine keep (false, spot L i e) i e A ne nd (fun _ h => h) hd (by omega) ?_
          intro j hj
          have jx : (⟨x, hx⟩ : Fin m) ≠ j := by intro h; subst h; exact mem hj
          exact push_none (arms m L) (W := oneOpen m L j) (x := spot L i e) next
            (go_wall (arms m L) (p := (⟨x, hx⟩, ⟨e, he⟩)) (by simp [oneOpen, last, jx]))
      · refine keep (true, spot L x (e + 1)) x (e + 1) A ne nd (fun _ h => h) (by omega) ?_ ?_
        · rw [nx]; exact (need_step (by omega)).1
        · intro j _
          exact push_open (arms m L) (W := oneOpen m L j) (p := (⟨x, hx⟩, ⟨e, he⟩)) next
            (by simp [oneOpen, last]) (Or.inl ⟨ja, rfl⟩)
    · by_cases jb : spot L x (e + 1) = spot L i d
      · obtain ⟨ed, side⟩ := spot_eq jb
        subst ed
        have xi : x = i := by omega
        subst xi
        refine keep (true, spot L x e) x e A ne nd (fun _ h => h) (by omega) ?_ ?_
        · exact (need_step hd).2
        · intro j _
          exact push_open (arms m L) (W := oneOpen m L j) (p := (⟨x, hx⟩, ⟨e, he⟩)) next
            (by simp [oneOpen]; omega) (Or.inr ⟨rfl, rfl⟩)
      · refine keep (false, spot L i d) i d A ne nd (fun _ h => h) hd (by omega) ?_
        intro j _
        exact push_none (arms m L) (W := oneOpen m L j) next
          (go_off (arms m L) (p := (⟨x, hx⟩, ⟨e, he⟩)) ja jb)

/-- All numbers below `m`. -/
def below (m : Nat) : List (Fin m) := (List.range m).attach.map fun x => ⟨x.1, List.mem_range.1 x.2⟩

theorem below_length (m : Nat) : (below m).length = m := by simp [below]

theorem below_mem {m : Nat} (j : Fin m) : j ∈ below m :=
  List.mem_map.2 ⟨⟨j.1, List.mem_range.2 j.2⟩, List.mem_attach _ _, rfl⟩

theorem below_nodup (m : Nat) : (below m).Nodup := by
  have h : (below m).map Fin.val = List.range m := by
    simp only [below, List.map_map]
    show (List.range m).attach.map (fun x => x.1) = _
    simp
  have := List.nodup_range m
  rw [← h] at this
  exact (List.pairwise_map.1 this).imp fun h e => h (congrArg _ e)

/-- **Every plan pays on separate ways.** One of the m layouts with a single open way costs at least
L + (m - 1)(2 L - 1) pushes. -/
theorem arms_force (m L : Nat) (hm : 0 < m) (hL : 0 < L)
    (q : Plan (Fin m × Fin L) (Bool × (Nat × Nat)))
    (win : ∀ j, endRoom (arms m L) q (oneOpen m L j) (0, 0) = (0, L)) :
    ∃ j, L + (m - 1) * (2 * L - 1) ≤ price (arms m L) q (oneOpen m L j) (0, 0) := by
  have h0 : spot L 0 0 = (0, 0) := by simp [spot]
  have ne : below m ≠ [] := by
    intro h; have := below_length m; rw [h] at this; simp at this; omega
  obtain ⟨j, _, h⟩ := arms_need m L hL q (below m) 0 0 ne (below_nodup m) hL
    (fun j _ => by rw [h0]; exact win j)
  refine ⟨j, ?_⟩
  rw [h0] at h
  simpa [need, below_length] using h

/-- The open way. -/
theorem arm_walk (m L : Nat) (j : Fin m) : ∀ n d, d + n = L →
    ∃ l : List (Fin m × Fin L), l.length = n ∧
      Walk (arms m L) (oneOpen m L j) (spot L j d) l (0, L)
  | 0, d, h => by
    refine ⟨[], rfl, ?_⟩
    have : d = L := by omega
    subst this
    have : spot d j d = (0, d) := by simp [spot]
    rw [this]; exact .nil _
  | n + 1, d, h => by
    obtain ⟨l, hl, w⟩ := arm_walk m L j n (d + 1) (by omega)
    exact ⟨(j, ⟨d, by omega⟩) :: l, by simp [hl],
      .cons (by simp [oneOpen]) (Or.inl ⟨rfl, rfl⟩) w⟩

/-- **The exact price of m separate ways of length L** when all but one are closed at the end. It is
the number of `few_walls` for k = m - 1. -/
theorem arms_exact (m L : Nat) (hm : 0 < m) (hL : 0 < L) :
    (∃ f, ∀ j, endRoom (arms m L) f (oneOpen m L j) (0, 0) = (0, L) ∧
      price (arms m L) f (oneOpen m L j) (0, 0) ≤ (m - 1) * (2 * L - 1) + L) ∧
    ∀ q, (∀ j, endRoom (arms m L) q (oneOpen m L j) (0, 0) = (0, L)) →
      ∃ j, (m - 1) * (2 * L - 1) + L ≤ price (arms m L) q (oneOpen m L j) (0, 0) := by
  constructor
  · obtain ⟨f, hf⟩ := few_walls (arms m L) (0, 0) (0, L) (m - 1)
    refine ⟨f, fun j => ?_⟩
    obtain ⟨l, hl, w⟩ := arm_walk m L j L 0 (by omega)
    have h0 : spot L j 0 = (0, 0) := by simp [spot]
    rw [h0] at w
    have := hf (oneOpen m L j)
      (((below m).erase j).map fun x => (x, (⟨L - 1, by omega⟩ : Fin L))) l
      (by rw [List.length_map, List.length_erase_of_mem (below_mem j), below_length]
          exact Nat.le_refl _)
      (by
        rintro ⟨x, e⟩ h
        simp only [oneOpen, decide_eq_true_eq] at h
        refine List.mem_map.2 ⟨x, (List.mem_erase_of_ne h.2).2 (below_mem x), ?_⟩
        have : (⟨L - 1, by omega⟩ : Fin L) = e := Fin.ext (by show L - 1 = e.val; omega)
        rw [this]) w
    rw [hl] at this
    exact this
  · intro q win
    obtain ⟨j, h⟩ := arms_force m L hm hL q win
    exact ⟨j, by omega⟩

/-- The map with `m` ways of length two has `m + 2` rooms. -/
def armRooms (m : Nat) : List (Nat × Nat) := (0, 0) :: (0, 2) :: (List.range m).map fun i => (i, 1)

/-- The map with `m` ways of length two has `2 m` passages. -/
def armPassages (m : Nat) : List (Fin m × Fin 2) :=
  ((below m).map fun i => (i, 0)) ++ ((below m).map fun i => (i, 1))

/-- **The bound for all mazes is reached.** With m ways of length two, E = 2 m and N = m + 2. One plan
needs at most 3 m - 1 = E + N - 3 pushes whatever the walls are, and no plan needs fewer. -/
theorem arms_two_exact (m : Nat) (hm : 0 < m) :
    (armPassages m).length + (armRooms m).length = 3 * m + 2 ∧
    (∃ f, ∀ W l, Walk (arms m 2) W (0, 0) l (0, 2) →
      endRoom (arms m 2) f W (0, 0) = (0, 2) ∧ price (arms m 2) f W (0, 0) ≤ 3 * m - 1) ∧
    ∀ q, (∀ W l, Walk (arms m 2) W (0, 0) l (0, 2) → endRoom (arms m 2) q W (0, 0) = (0, 2)) →
      ∃ W l, Walk (arms m 2) W (0, 0) l (0, 2) ∧ 3 * m - 1 ≤ price (arms m 2) q W (0, 0) := by
  have size : (armPassages m).length + (armRooms m).length = 3 * m + 2 := by
    simp only [armPassages, armRooms, List.length_append, List.length_map, below_length,
      List.length_cons, List.length_range]; omega
  have big : 3 ≤ (armRooms m).length := by
    simp only [armRooms, List.length_map, List.length_cons, List.length_range]; omega
  refine ⟨size, ?_, ?_⟩
  · have r0 : ∀ i < m, ∀ d ≤ 2, spot 2 i d ∈ armRooms m := by
      intro i hi d hd
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with h | h | h <;> subst h
      · simp [spot, armRooms]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, by simp [spot]⟩))
      · simp [spot, armRooms]
    obtain ⟨f, hf⟩ := tour_price_three (arms m 2) (s := (0, 0)) (t := (0, 2)) (by decide)
      (armRooms m) (armPassages m)
      (fun p => ⟨r0 _ p.1.2 _ (by have := p.2.2; omega), r0 _ p.1.2 _ (by have := p.2.2; omega)⟩)
      (List.mem_cons_self _ _)
      (by
        rintro ⟨i, e⟩
        refine List.mem_append.2 ?_
        rcases (by have := e.2; omega : e.val = 0 ∨ e.val = 1) with h | h
        · left; exact List.mem_map.2 ⟨i, below_mem i, by rw [show e = 0 from Fin.ext h]⟩
        · right; exact List.mem_map.2 ⟨i, below_mem i, by rw [show e = 1 from Fin.ext h]⟩)
      big
    refine ⟨f, fun W l w => ?_⟩
    have := hf W l w
    exact ⟨this.1, by omega⟩
  · intro q win
    have open' : ∀ j : Fin m, ∃ l, Walk (arms m 2) (oneOpen m 2 j) (0, 0) l (0, 2) := by
      intro j
      obtain ⟨l, _, w⟩ := arm_walk m 2 j 2 0 (by omega)
      have h0 : spot 2 j 0 = (0, 0) := by simp [spot]
      rw [h0] at w; exact ⟨l, w⟩
    obtain ⟨j, h⟩ := arms_force m 2 hm (by omega) q (fun j => by
      obtain ⟨l, w⟩ := open' j; exact win _ l w)
    obtain ⟨l, w⟩ := open' j
    exact ⟨_, l, w, by omega⟩

end WallsByTouch

#print axioms WallsByTouch.box_reversible
#print axioms WallsByTouch.tour_price
#print axioms WallsByTouch.tour_price_three
#print axioms WallsByTouch.few_walls
#print axioms WallsByTouch.arms_force
#print axioms WallsByTouch.arms_exact
#print axioms WallsByTouch.arms_two_exact
