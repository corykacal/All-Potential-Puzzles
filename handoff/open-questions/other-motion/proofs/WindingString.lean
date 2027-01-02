-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A thread turns a maze into its unfolding.

Prepend `Motion.lean`.

Tie a thread to the start of a maze. A walker takes the other end along and pays out thread. A
walk in a maze remembers only the place. With the thread it remembers the whole way, apart from
detours that were walked back at once. This file says exactly what the thread adds. Posts with a
string around them are the same thing, because every way around a post is a corridor.

The model. A maze has places and corridors, and each corridor is two ways, one for each direction.
Double corridors and corridors that return to their own start are allowed. A state is a list of
ways from the start to the walker, so it says how the thread lies. In one step the walker goes on,
or he steps back and takes the thread in, or slack appears or disappears anywhere along the
thread. The supply says which lengths exist. It can be endless, or it can reach `L` corridors far.

What is proved:

* `one_taut_shape`. Every thread can be pulled to exactly one taut shape.
* `thread_is_unfolding`. The thread in the maze is exactly the puzzle whose positions are the taut
  walks and whose moves add or remove a last way. This is a tree. It holds for every maze, every
  start and every supply, and the number of moves is kept.
* `routes_are_walks`. With an endless thread, `k` moves reach a taut shape exactly when a walk of
  `k` ways in the maze cancels to it. So the task to come back with a free thread asks for a
  closed walk that cancels completely.
* `price_needed`, `price_enough`, `price_from_home`. The fewest moves between two taut threads are
  the ways of both outside the longest piece that they share at the tied end.
* `lamp_tells_all`. Show only the place of the walker and a lamp that is on while the thread is
  free. Still no two different taut threads play alike.
* `nothing_iff_no_loop`. In a maze with finitely many corridors an endless thread can be replaced
  by a finite mechanism exactly when the walker can't reach a loop.
* `thread_size`, `count_closed`, `one_post`. If `d+1` ways leave from every place, a thread that
  reaches `L` corridors needs exactly `count d L` states. For `d = 1` this is 2L+1. For larger `d`
  it is ((d+1) d^L - 2) / (d-1).
* `posts_size`. A string around `n` posts has `count (2n-1) L` states when its shape is seen.
* `dark_is_switch`. If only the lamp is seen and not the walker, all of this is lost. The thread
  is then worth one switch with two positions, whatever its length.

What was known. Taut walks are the vertices of the universal cover of a graph, and each walk has
one taut form (Stallings, Topology of finite graphs, 1983, https://doi.org/10.1007/BF02095993).
Kim, Bhattacharya and Kumar plan for a robot on a cable with states made of a place and a reduced
word (2014, https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf). Demaine
and others show that one string on nails can carry every rule of the form that it falls when
enough nails are pulled (2012, https://arxiv.org/abs/1203.3602). Here the slack is part of the
mechanism, plays are compared with exact numbers of moves, and the fewest states of any
replacement are counted. No earlier source was found for the last two in a short search.

What is not covered. The thread has no thickness, no friction and no knots with itself. It may lie
across itself. Its length is counted in corridors, so the small savings of a tight turn around a
corner are ignored. The posts stay in place. The tied end stays tied and the walker never lets go.
-/

namespace WindingString
open Motion

/-- A maze. Every corridor is two ways, one for each direction. Several corridors may join the
same places, and a corridor may come back to the place where it starts. -/
structure Maze where
  Place : Type
  Way : Type
  src : Way → Place
  dst : Way → Place
  back : Way → Way
  back_back : ∀ e, back (back e) = e
  src_back : ∀ e, src (back e) = dst e
  back_ne : ∀ e, back e ≠ e

variable {G : Maze} {o : G.Place}

theorem Maze.dst_back (G : Maze) (e : G.Way) : G.dst (G.back e) = G.src e := by
  rw [← G.src_back, G.back_back]

/-- The place where the walker stands. A walk is the list of its ways with the last one first. -/
def stand (o : G.Place) : List G.Way → G.Place
  | [] => o
  | e :: _ => G.dst e

/-- The ways follow each other, and the first one leaves from `o`. -/
def Lies (o : G.Place) : List G.Way → Prop
  | [] => True
  | e :: w => G.src e = stand o w ∧ Lies o w

/-- No way is followed at once by the same way back. So the thread has no slack. -/
def Taut : List G.Way → Prop
  | [] => True
  | [_] => True
  | e :: f :: w => e ≠ G.back f ∧ Taut (f :: w)

theorem Taut.tail {e : G.Way} {w : List G.Way} (t : Taut (e :: w)) : Taut w := by
  cases w with
  | nil => trivial
  | cons f w => exact t.2

open Classical in
/-- Put one more way at the end of a taut thread and pull. -/
noncomputable def push (e : G.Way) : List G.Way → List G.Way
  | [] => [e]
  | f :: w => if e = G.back f then w else e :: f :: w

open Classical in
theorem push_cons (e f : G.Way) (w : List G.Way) :
    push e (f :: w) = if e = G.back f then w else e :: f :: w := rfl

/-- The taut shape of a thread. -/
noncomputable def pull : List G.Way → List G.Way
  | [] => []
  | e :: w => push e (pull w)

theorem push_taut {e : G.Way} {w : List G.Way} (t : Taut w) : Taut (push e w) := by
  cases w with
  | nil => trivial
  | cons f w =>
    rw [push_cons]
    split
    · exact t.tail
    · rename_i h
      exact ⟨h, t⟩

theorem pull_taut : ∀ w : List G.Way, Taut (pull w)
  | [] => trivial
  | _ :: w => push_taut (pull_taut w)

theorem push_of_taut {e : G.Way} {w : List G.Way} (t : Taut (e :: w)) : push e w = e :: w := by
  cases w with
  | nil => rfl
  | cons f w => rw [push_cons, if_neg t.1]

theorem pull_of_taut : ∀ {w : List G.Way}, Taut w → pull w = w
  | [], _ => rfl
  | e :: w, t => by rw [pull, pull_of_taut t.tail, push_of_taut t]

/-- Going a way and then back changes nothing. -/
theorem push_back {e : G.Way} {w : List G.Way} (t : Taut w) : push (G.back e) (push e w) = w := by
  cases w with
  | nil => simp [push]
  | cons f w =>
    by_cases h : e = G.back f
    · have : push e (f :: w) = w := by rw [push_cons, if_pos h]
      rw [this, h, G.back_back, push_of_taut t]
    · have : push e (f :: w) = e :: f :: w := by rw [push_cons, if_neg h]
      rw [this]; simp [push]

theorem push_length (e : G.Way) (w : List G.Way) : (push e w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [push]
  | cons f w => rw [push_cons]; split <;> simp only [List.length_cons] <;> omega

theorem pull_length : ∀ w : List G.Way, (pull w).length ≤ w.length
  | [] => Nat.le_refl _
  | e :: w => by
    have := push_length e (pull w)
    have := pull_length w
    simp only [pull, List.length_cons]; omega

theorem push_lies {e : G.Way} {w : List G.Way} (l : Lies o (e :: w)) :
    Lies o (push e w) ∧ stand o (push e w) = G.dst e := by
  cases w with
  | nil => exact ⟨l, rfl⟩
  | cons f w =>
    rw [push_cons]
    split
    · rename_i h
      refine ⟨l.2.2, ?_⟩
      rw [h, G.dst_back]; exact l.2.1.symm
    · exact ⟨l, rfl⟩

theorem pull_lies : ∀ {w : List G.Way}, Lies o w → Lies o (pull w) ∧ stand o (pull w) = stand o w
  | [], _ => ⟨trivial, rfl⟩
  | e :: w, l => by
    obtain ⟨a, b⟩ := pull_lies l.2
    exact push_lies ⟨l.1.trans b.symm, a⟩

/-- A detour that goes a way and comes straight back is pulled out, anywhere along the thread. -/
inductive Slide : List G.Way → List G.Way → Prop
  | out (u : List G.Way) (e : G.Way) (w : List G.Way) : Slide (u ++ G.back e :: e :: w) (u ++ w)

theorem Slide.cons {v w : List G.Way} (e : G.Way) : Slide v w → Slide (e :: v) (e :: w)
  | .out u f w => .out (e :: u) f w

theorem Slide.pull {v w : List G.Way} (s : Slide v w) : pull v = pull w := by
  obtain ⟨u, e, w⟩ := s
  induction u with
  | nil => exact push_back (pull_taut w)
  | cons f u ih => exact congrArg (push f) ih

theorem Slide.shorter {v w : List G.Way} (s : Slide v w) : w.length ≤ v.length := by
  obtain ⟨u, e, w⟩ := s
  simp only [List.length_append, List.length_cons]; omega

theorem Slide.lies {v w : List G.Way} (s : Slide v w) :
    Lies o v → Lies o w ∧ stand o w = stand o v := by
  obtain ⟨u, e, w⟩ := s
  induction u with
  | nil => exact fun l => ⟨l.2.2, l.2.1.symm.trans (G.dst_back e).symm⟩
  | cons f u ih => exact fun l => ⟨⟨l.1.trans (ih l.2).2.symm, (ih l.2).1⟩, rfl⟩

/-- Many slides, each of which pulls slack out. -/
inductive Slides : List G.Way → List G.Way → Prop
  | refl (w) : Slides w w
  | tail {u v w} : Slides u v → Slide v w → Slides u w

theorem Slides.cons {v w : List G.Way} (e : G.Way) (s : Slides v w) : Slides (e :: v) (e :: w) := by
  induction s with
  | refl => exact .refl _
  | tail _ s ih => exact ih.tail (s.cons e)

theorem slides_pull : ∀ w : List G.Way, Slides w (pull w)
  | [] => .refl _
  | e :: w => by
    have a := (slides_pull w).cons e
    show Slides (e :: w) (push e (pull w))
    cases h : pull w with
    | nil => rw [h] at a; exact a
    | cons f v =>
      rw [h] at a
      rw [push_cons]
      split
      · rename_i x
        rw [x] at a
        rw [x]
        exact a.tail (.out [] f v)
      · exact a

theorem Slides.pull {v w : List G.Way} (s : Slides v w) : pull v = pull w := by
  induction s with
  | refl => rfl
  | tail _ s ih => exact ih.trans s.pull

/-- **Every thread has exactly one taut shape.** However the slack is pulled out, the same taut
thread remains. -/
theorem one_taut_shape (w : List G.Way) : ∃ t, (Taut t ∧ Slides w t) ∧
    ∀ t', Taut t' → Slides w t' → t' = t :=
  ⟨pull w, ⟨pull_taut w, slides_pull w⟩, fun t' h s => by rw [s.pull, pull_of_taut h]⟩

/-! ### The thread as a mechanism -/

/-- Which lengths of thread there are. With any length also every smaller one. -/
structure Supply where
  fits : Nat → Prop
  zero : fits 0
  less : ∀ {a b}, a ≤ b → fits b → fits a

/-- A thread that never runs out. -/
def endless : Supply := ⟨fun _ => True, trivial, fun _ _ => trivial⟩

/-- A thread of length `L`. Every way takes one unit. -/
def upTo (L : Nat) : Supply := ⟨(· ≤ L), Nat.zero_le _, fun h h' => Nat.le_trans h h'⟩

variable {S : Supply}

/-- All ways in which the thread can lie in the maze. -/
def Lay (G : Maze) (o : G.Place) (S : Supply) : Type :=
  {w : List G.Way // Lies o w ∧ S.fits w.length}

/-- All taut threads. -/
def Tight (G : Maze) (o : G.Place) (S : Supply) : Type :=
  {w : List G.Way // Lies o w ∧ Taut w ∧ S.fits w.length}

/-- The walker goes on and pays out thread, or steps back and takes the thread in, or the thread
slides and slack appears or disappears somewhere. -/
def Moves (v w : List G.Way) : Prop :=
  (∃ e, w = e :: v) ∨ (∃ e, v = e :: w) ∨ Slide v w ∨ Slide w v

noncomputable def tight (s : Lay G o S) : Tight G o S :=
  ⟨pull s.1, (pull_lies s.2.1).1, pull_taut _, S.less (pull_length _) s.2.2⟩

/-- A thread is tied to the start `o` and the walker carries the other end. We see the shape that
it has when it is pulled. -/
noncomputable def thread (G : Maze) (o : G.Place) (S : Supply) : Mech (Tight G o S) where
  State := Lay G o S
  step v w := Moves v.1 w.1
  look := tight

/-- **The unfolding of the maze.** The positions are the taut walks from the start. A move makes the
walk one way longer or takes its last way off. -/
def unfolding (G : Maze) (o : G.Place) (S : Supply) : Puzzle (Tight G o S) where
  move v w := (∃ e, w.1 = e :: v.1) ∨ ∃ e, v.1 = e :: w.1
  changes p h := by
    rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;>
    · have := congrArg List.length h
      simp only [List.length_cons] at this; omega

theorem thread_fair : (thread G o S).Fair := by
  intro v w h
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

/-- Going on from a taut shape is one move of the unfolding. -/
theorem push_moves (e : G.Way) (w : List G.Way) :
    (∃ f, push e w = f :: w) ∨ ∃ f, w = f :: push e w := by
  cases w with
  | nil => exact .inl ⟨e, rfl⟩
  | cons f w =>
    rw [push_cons]
    split
    · exact .inr ⟨f, rfl⟩
    · exact .inl ⟨e, rfl⟩

def asLay (t : Tight G o S) : Lay G o S := ⟨t.1, t.2.1, t.2.2.2⟩

theorem tight_asLay (t : Tight G o S) : tight (asLay t) = t := Subtype.ext (pull_of_taut t.2.2.1)

theorem slides_play (s : Lay G o S) {w : List G.Way} (h : Slides s.1 w) :
    ∃ l : Lies o w ∧ S.fits w.length, (thread G o S).Play s 0 ⟨w, l⟩ := by
  induction h with
  | refl => exact ⟨s.2, .stay⟩
  | tail _ h ih =>
    obtain ⟨l, p⟩ := ih
    exact ⟨⟨(h.lies l.1).1, S.less h.shorter l.2⟩,
      .still p (.inr (.inr (.inl h))) (Subtype.ext h.pull.symm)⟩

theorem settle (s : Lay G o S) : (thread G o S).Play s 0 (asLay (tight s)) :=
  (slides_play s (slides_pull s.1)).2

/-- What one step does to the taut shape. -/
theorem step_look {v w : Lay G o S} (h : Moves v.1 w.1) :
    ((Slide v.1 w.1 ∨ Slide w.1 v.1) ∧ tight w = tight v) ∨
      (unfolding G o S).move (tight v) (tight w) := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ | h | h
  · right
    have : pull w.1 = push e (pull v.1) := by rw [h]; rfl
    rcases push_moves e (pull v.1) with ⟨f, x⟩ | ⟨f, x⟩
    · exact .inl ⟨f, this.trans x⟩
    · exact .inr ⟨f, by rw [← this] at x; exact x⟩
  · right
    have : pull v.1 = push e (pull w.1) := by rw [h]; rfl
    rcases push_moves e (pull w.1) with ⟨f, x⟩ | ⟨f, x⟩
    · exact .inr ⟨f, this.trans x⟩
    · exact .inl ⟨f, by rw [← this] at x; exact x⟩
  · exact .inl ⟨.inl h, Subtype.ext h.pull.symm⟩
  · exact .inl ⟨.inr h, Subtype.ext h.pull⟩

/-- **A thread turns a maze into its unfolding.** This holds for every maze, every start and every
length of thread. Each taut walk occurs, and from every state the plays with `k` changes of the taut
shape lead to exactly the walks that the unfolding reaches with `k` moves. -/
theorem thread_is_unfolding (G : Maze) (o : G.Place) (S : Supply) :
    (thread G o S).Is (unfolding G o S) := by
  rw [Mech.is_iff]
  refine ⟨fun s t => t = tight s, Match.of_steps (fun r => r) ?_ ?_, fun s => ⟨_, rfl⟩,
    fun t => ⟨asLay t, (tight_asLay t).symm⟩⟩
  · intro s t s' r h
    subst r
    rcases step_look h with ⟨_, e⟩ | m
    · exact ⟨0, _, .stay, e.symm, fun _ => rfl, fun x => absurd e x⟩
    · have ne : tight s' ≠ tight s := fun e => (unfolding G o S).changes _ (by rw [e] at m; exact m)
      exact ⟨1, tight s', .turn .stay m ne, rfl, fun x => absurd x ne, fun _ => rfl⟩
  · intro s t t' r m
    subst r
    have ne : t' ≠ tight s := fun e =>
      (unfolding G o S).changes _ (by rw [e] at m; exact m)
    refine ⟨0 + 1, asLay t', .turn (settle s) ?_ ?_, (tight_asLay t').symm, fun x => absurd x ne,
      fun _ => rfl⟩
    · rcases m with m | m
      · exact .inl m
      · exact .inr (.inl m)
    · show tight (asLay t') ≠ tight (asLay (tight s))
      rw [tight_asLay, tight_asLay]; exact ne

/-- The thread before the walk begins. -/
def home (G : Maze) (o : G.Place) (S : Supply) : Tight G o S := ⟨[], trivial, trivial, S.zero⟩

/-- **The moves are the walks of the maze.** With an endless thread, `k` moves lead to the taut
shape `t` exactly when some walk of `k` ways in the maze becomes `t` when its detours cancel. -/
theorem routes_are_walks (t : Tight G o endless) (k : Nat) :
    (unfolding G o endless).Route (home G o endless) k t ↔
      ∃ w, Lies o w ∧ w.length = k ∧ pull w = t.1 := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨[], trivial, rfl, rfl⟩
    | @move k q r _ m ih =>
      obtain ⟨w, l, len, e⟩ := ih
      rcases m with ⟨f, h⟩ | ⟨f, h⟩
      · refine ⟨f :: w, ⟨?_, l⟩, by rw [List.length_cons, len], ?_⟩
        · have := r.2.1
          rw [h] at this
          rw [this.1, ← e, (pull_lies l).2]
        · have := r.2.2.1
          rw [h] at this
          rw [pull, e, push_of_taut this, h]
      · refine ⟨G.back f :: w, ⟨?_, l⟩, by rw [List.length_cons, len], ?_⟩
        · rw [G.src_back, ← (pull_lies l).2, e, h]; rfl
        · rw [pull, e, h]; simp [push]
  · intro ⟨w, l, len, e⟩
    induction w generalizing t k with
    | nil =>
      subst len
      have : t = home G o endless := Subtype.ext e.symm
      rw [this]; exact .stay
    | cons f w ih =>
      subst len
      let q : Tight G o endless := ⟨pull w, (pull_lies l.2).1, pull_taut w, trivial⟩
      refine .move (ih q _ l.2 rfl rfl) ?_
      rcases push_moves f (pull w) with ⟨g, x⟩ | ⟨g, x⟩
      · exact .inl ⟨g, e.symm.trans x⟩
      · exact .inr ⟨g, x.trans (by rw [← e]; rfl)⟩

/-- **The exact price, one half.** Whatever is played, the old and the new taut thread share a piece
at the tied end, and all the rest of both has been paid for. -/
theorem price_needed {s t : Tight G o S} {k : Nat} (h : (unfolding G o S).Route s k t) :
    ∃ u v c, s.1 = u ++ c ∧ t.1 = v ++ c ∧ u.length + v.length ≤ k := by
  induction h with
  | stay => exact ⟨[], [], s.1, rfl, rfl, Nat.le_refl _⟩
  | @move k q r _ m ih =>
    obtain ⟨u, v, c, a, b, le⟩ := ih
    rcases m with ⟨e, m⟩ | ⟨e, m⟩
    · exact ⟨u, e :: v, c, a, by rw [m, b]; rfl, by simp only [List.length_cons]; omega⟩
    · rw [b] at m
      cases v with
      | cons f v =>
        injection m with _ m
        exact ⟨u, v, c, a, m.symm, by simp only [List.length_cons] at le; omega⟩
      | nil =>
        refine ⟨u ++ [e], [], r.1, ?_, rfl, ?_⟩
        · rw [a, show c = e :: r.1 from m]; simp
        · simp only [List.length_append, List.length_cons, List.length_nil] at le ⊢; omega

theorem lies_drop : ∀ {u v : List G.Way}, Lies o (u ++ v) → Lies o v
  | [], _, l => l
  | _ :: _, _, l => lies_drop l.2

theorem taut_drop : ∀ {u v : List G.Way}, Taut (u ++ v) → Taut v
  | [], _, l => l
  | _ :: _, _, l => taut_drop (Taut.tail l)

theorem unwind : ∀ (u : List G.Way) {s c : Tight G o S}, s.1 = u ++ c.1 →
    (unfolding G o S).Route s u.length c
  | [], s, c, h => by
    have : s = c := Subtype.ext h
    rw [this]; exact .stay
  | e :: u, s, c, h => by
    have l := s.2.1
    have t := s.2.2.1
    have f := s.2.2.2
    rw [h] at l t f
    let q : Tight G o S := ⟨u ++ c.1, l.2, t.tail, S.less (Nat.le_succ _) f⟩
    have r := unwind u (s := q) (c := c) rfl
    have one : (unfolding G o S).Route s 1 q := .move .stay (.inr ⟨e, h⟩)
    have join : ∀ {k x}, (unfolding G o S).Route q k x → (unfolding G o S).Route s (k + 1) x := by
      intro k x h
      induction h with
      | stay => exact one
      | move _ m ih => exact .move ih m
    exact join r

theorem route_back {s t : Tight G o S} {k m : Nat} {c : Tight G o S}
    (p : (unfolding G o S).Route s k c) (q : (unfolding G o S).Route t m c) :
    (unfolding G o S).Route s (k + m) t := by
  induction q generalizing k with
  | stay => exact p
  | @move m q r _ h ih =>
    have := ih (.move p (by rcases h with h | h; exact .inr h; exact .inl h))
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

/-- **The exact price, the other half.** Take the thread back to a shared piece and go out again.
Together with `price_needed` the fewest moves from `s` to `t` are the ways of both outside
the longest piece that they share. -/
theorem price_enough {s t : Tight G o S} {u v c : List G.Way} (a : s.1 = u ++ c)
    (b : t.1 = v ++ c) : (unfolding G o S).Route s (u.length + v.length) t := by
  have l := s.2
  rw [a] at l
  let m : Tight G o S := ⟨c, lies_drop l.1, taut_drop l.2.1, S.less (by simp) l.2.2⟩
  exact route_back (unwind u (c := m) a) (unwind v (c := m) b)

/-- From the start the fewest moves are the length of the taut thread, and so are the fewest moves
that set the thread free. -/
theorem price_from_home (t : Tight G o S) :
    (unfolding G o S).Route (home G o S) t.1.length t ∧
    (unfolding G o S).Route t t.1.length (home G o S) ∧
    ∀ k, (unfolding G o S).Route t k (home G o S) → t.1.length ≤ k := by
  refine ⟨?_, ?_, fun k h => ?_⟩
  · have := price_enough (s := home G o S) (t := t) (u := []) (v := t.1) (c := []) rfl (by simp)
    rwa [List.length_nil, Nat.zero_add] at this
  · exact price_enough (s := t) (t := home G o S) (u := t.1) (v := []) (c := []) (by simp) rfl
  · obtain ⟨u, v, c, a, b, le⟩ := price_needed h
    have : c = [] := (List.append_eq_nil.1 b.symm).2
    rw [this, List.append_nil] at a
    rw [a]; omega

/-! ### What a lamp shows -/

/-- Only the changes of the look are counted, so looks that change together count alike. -/
theorem relook {P Q St : Type} {step : St → St → Prop} {f : St → P} {g : St → Q}
    (same : ∀ a b, step a b → (f b = f a ↔ g b = g a)) {s t : St} {k : Nat}
    (p : (⟨St, step, f⟩ : Mech P).Play s k t) : (⟨St, step, g⟩ : Mech Q).Play s k t := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih h ((same _ _ h).1 e)
  | turn _ h e ih => exact .turn ih h fun x => e ((same _ _ h).2 x)

/-- No corridor comes back to its own start, and no two corridors join the same two places. -/
structure Maze.Simple (G : Maze) : Prop where
  leaves : ∀ e, G.src e ≠ G.dst e
  single : ∀ e f, G.src e = G.src f → G.dst e = G.dst f → e = f

/-- The place of the walker, and whether the thread is free. It is free when it can be pulled out
completely. -/
noncomputable def lamp (G : Maze) (o : G.Place) (S : Supply) : Mech (G.Place × Prop) where
  State := Lay G o S
  step v w := Moves v.1 w.1
  look s := (stand o s.1, pull s.1 = [])

theorem move_stand (simple : G.Simple) {v w : Tight G o S} (m : (unfolding G o S).move v w) :
    stand o w.1 ≠ stand o v.1 := by
  rcases m with ⟨e, h⟩ | ⟨e, h⟩
  · have l := w.2.1
    rw [h] at l ⊢
    exact fun x => simple.leaves e (l.1.trans x.symm)
  · have l := v.2.1
    rw [h] at l ⊢
    exact fun x => simple.leaves e (l.1.trans x)

theorem stand_tight (s : Lay G o S) : stand o (tight s).1 = stand o s.1 := (pull_lies s.2.1).2

theorem looks_together (simple : G.Simple) {a b : Lay G o S} (h : Moves a.1 b.1) :
    tight b = tight a ↔ (stand o b.1, pull b.1 = []) = (stand o a.1, pull a.1 = []) := by
  constructor
  · intro e
    have e' : pull b.1 = pull a.1 := congrArg Subtype.val e
    rw [← stand_tight a, ← stand_tight b, e, e']
  · intro e
    rcases step_look h with h | m
    · exact h.2
    · refine absurd ?_ (move_stand simple m)
      rw [stand_tight, stand_tight]; exact (Prod.mk.inj e).1

theorem lamp_play (simple : G.Simple) {s t : Lay G o S} {k : Nat} :
    (lamp G o S).Play s k t ↔ (thread G o S).Play s k t :=
  ⟨relook (f := (lamp G o S).look) (g := (thread G o S).look)
      fun _ _ h => (looks_together simple h).symm,
    relook (f := (thread G o S).look) (g := (lamp G o S).look)
      fun _ _ h => looks_together simple h⟩

theorem play_route {s t : Lay G o S} {k : Nat} (p : (thread G o S).Play s k t) :
    (unfolding G o S).Route (tight s) k (tight t) :=
  ((thread_is_unfolding G o S).same s k _).1 ⟨t, p, rfl⟩

theorem route_play {s : Lay G o S} {q : Tight G o S} {k : Nat}
    (r : (unfolding G o S).Route (tight s) k q) : ∃ t, (thread G o S).Play s k t ∧ tight t = q :=
  ((thread_is_unfolding G o S).same s k q).2 r

theorem match_length (simple : G.Simple) {rel} (m : Match (lamp G o S) (lamp G o S) rel)
    {s t : Lay G o S} (r : rel s t) : (pull t.1).length ≤ (pull s.1).length := by
  obtain ⟨s', p, e⟩ := route_play (s := s) (price_from_home (tight s)).2.1
  obtain ⟨t', q, r'⟩ := m.forth r ((lamp_play simple).2 p)
  have l : (pull t'.1 = []) = (pull s'.1 = []) := (Prod.mk.inj (m.look r')).2
  have e' : pull s'.1 = [] := congrArg Subtype.val e
  have f : pull t'.1 = [] := by rw [l]; exact e'
  have q := play_route ((lamp_play simple).1 q)
  rw [show tight t' = home G o S from Subtype.ext f] at q
  exact (price_from_home (tight t)).2.2 _ q

/-- **The lamp gives everything away.** We see only where the walker stands and whether the
thread is free. Still two states that no play can tell apart have the same taut thread. -/
theorem lamp_tells_all (simple : G.Simple) {s t : Lay G o S} (tw : Twins (lamp G o S) s t) :
    tight s = tight t := by
  obtain ⟨rel, m, r⟩ := tw
  have main : ∀ n (s t : Lay G o S), (pull s.1).length = n → rel s t → pull s.1 = pull t.1 := by
    intro n
    induction n with
    | zero =>
      intro s t h r
      have := match_length simple m r
      rw [List.length_eq_zero.1 h]
      exact (List.length_eq_zero.1 (by omega)).symm
    | succ n ih =>
      intro s t h r
      have a := match_length simple m r
      have b := match_length simple m.symm r
      cases hs : pull s.1 with
      | nil => rw [hs] at h; cases h
      | cons e w =>
        have ts : (tight s).1 = [e] ++ w := hs
        obtain ⟨l, tt, ft⟩ := (tight s).2
        rw [ts] at l tt ft
        let c : Tight G o S := ⟨w, l.2, tt.tail, S.less (Nat.le_succ _) ft⟩
        obtain ⟨s', p, e1⟩ := route_play (unwind [e] (s := tight s) (c := c) ts)
        obtain ⟨t', q, r'⟩ := m.forth r ((lamp_play simple).2 p)
        have hs' : pull s'.1 = w := congrArg Subtype.val e1
        have w' : pull t'.1 = w := by
          rw [← hs', ih s' t' (by rw [hs']; rw [hs] at h; exact Nat.succ.inj h) r']
        have q := play_route ((lamp_play simple).1 q)
        cases q with
        | move z m' =>
          cases z
          have st : stand o t.1 = stand o s.1 := (Prod.mk.inj (m.look r)).1
          have ps := (pull_lies s.2.1).2
          have pt := (pull_lies t.2.1).2
          rcases m' with ⟨f, x⟩ | ⟨f, x⟩
          · have x : pull t'.1 = f :: pull t.1 := x
            rw [w'] at x
            rw [hs] at b
            rw [x] at b
            simp only [List.length_cons] at b; omega
          · have x : pull t.1 = f :: pull t'.1 := x
            rw [w'] at x
            have lt := (pull_lies t.2.1).1
            rw [x] at lt pt
            rw [hs] at ps
            rw [x, simple.single e f (l.1.trans lt.1.symm) (ps.trans (st.symm.trans pt.symm))]
  exact Subtype.ext (main _ s t rfl r)

/-! ### Counting states -/

theorem fits_in {α β : Type} (f : α → β) : ∀ (l : List α) (m : List β), l.Nodup →
    (∀ a b, f a = f b → a = b) → (∀ a ∈ l, f a ∈ m) → l.length ≤ m.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, m, nd, inj, sub => by
    obtain ⟨s, t, e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    have nd := List.nodup_cons.1 nd
    have := fits_in f l (s ++ t) nd.2 inj (by
      intro b hb
      have h := sub b (List.mem_cons_of_mem _ hb)
      rw [e] at h
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd hb (by rw [inj _ _ h]; exact nd.1)
        · exact List.mem_append_right _ h)
    rw [e]
    simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- A mechanism that plays like another one needs a state for each of its states that differ. -/
theorem states_needed {P : Type} {M F : Mech P} (fin : Listed F.State) (h : Alike M F)
    {α : Type} (f : α → M.State) (apart : ∀ a b, Twins M (f a) (f b) → a = b)
    (l : List α) (nd : l.Nodup) : l.length ≤ size F.State := by
  obtain ⟨rel, m, left, _⟩ := h
  refine fits_in (fun a => (left (f a)).choose) l _ nd ?_ fun a _ => fin.complete _
  intro a b e
  have e : (left (f a)).choose = (left (f b)).choose := e
  refine apart a b ⟨_, m.trans m.symm, (left (f a)).choose, (left (f a)).choose_spec, ?_⟩
  rw [e]; exact (left (f b)).choose_spec

/-- The lamp on the taut threads alone. -/
def tightLamp (G : Maze) (o : G.Place) (S : Supply) : Mech (G.Place × Prop) where
  State := Tight G o S
  step := (unfolding G o S).move
  look t := (stand o t.1, t.1 = [])

theorem tightLamp_play (simple : G.Simple) {s t : Tight G o S} {k : Nat} :
    (tightLamp G o S).Play s k t ↔ (unfolding G o S).Route s k t := by
  have same : ∀ a b : Tight G o S, (unfolding G o S).move a b →
      (id b = id a ↔ (stand o b.1, b.1 = []) = (stand o a.1, a.1 = [])) := fun a b m =>
    ⟨fun e => by rw [show b = a from e], fun e => absurd (Prod.mk.inj e).1 (move_stand simple m)⟩
  rw [← Puzzle.play_iff]
  exact ⟨relook fun a b h => (same a b h).symm, relook same⟩

theorem lamp_alike (simple : G.Simple) : Alike (lamp G o S) (tightLamp G o S) := by
  refine ⟨fun s t => t = tight s, ⟨?_, ?_, ?_⟩, fun s => ⟨_, rfl⟩,
    fun t => ⟨asLay t, (tight_asLay t).symm⟩⟩
  · intro s t r
    subst r
    show (stand o (tight s).1, pull s.1 = []) = (stand o s.1, pull s.1 = [])
    rw [stand_tight]
  · intro s t k s' r p
    subst r
    exact ⟨_, (tightLamp_play simple).2 (play_route ((lamp_play simple).1 p)), rfl⟩
  · intro s t k t' r p
    subst r
    obtain ⟨s', q, e⟩ := route_play ((tightLamp_play simple).1 p)
    exact ⟨s', (lamp_play simple).2 q, e.symm⟩

/-- A list of walks with exactly the taut threads in it. -/
def Lists (G : Maze) (o : G.Place) (S : Supply) (l : List (List G.Way)) : Prop :=
  ∀ w, w ∈ l ↔ Lies o w ∧ Taut w ∧ S.fits w.length

def listed {l : List (List G.Way)} (h : Lists G o S l) : Listed (Tight G o S) :=
  ⟨l.pmap (fun w h => ⟨w, h⟩) fun w m => (h w).1 m, fun t =>
    List.mem_pmap.2 ⟨t.1, (h _).2 t.2, rfl⟩⟩

theorem listed_size {l : List (List G.Way)} (h : Lists G o S l) :
    @size (Tight G o S) (listed h) = l.length := List.length_pmap

theorem listed_nodup {l : List (List G.Way)} (h : Lists G o S l) (nd : l.Nodup) :
    (listed h).all.Nodup := by
  show (l.pmap _ _).Nodup
  unfold List.Nodup
  rw [List.pairwise_pmap]
  exact nd.imp fun ne _ _ e => ne (congrArg Subtype.val e)

/-- **No mechanism does it with fewer states than there are taut threads, and that many are
enough.** -/
theorem fewest_states (simple : G.Simple) {l : List (List G.Way)} (h : Lists G o S l)
    (nd : l.Nodup) :
    (∃ (F : Mech (G.Place × Prop)) (fin : Listed F.State), @size _ fin = l.length ∧
      Alike (lamp G o S) F) ∧
    ∀ (F : Mech (G.Place × Prop)) (fin : Listed F.State), Alike (lamp G o S) F →
      l.length ≤ @size _ fin := by
  refine ⟨⟨tightLamp G o S, listed h, listed_size h, lamp_alike simple⟩, fun F fin a => ?_⟩
  rw [← listed_size h]
  exact states_needed fin a asLay (fun a b t => by
    have := lamp_tells_all simple t
    rwa [tight_asLay, tight_asLay] at this) _ (listed_nodup h nd)

/-! ### Mazes with and without a loop -/

/-- There is a loop that the walker can reach. A taut walk goes around it, so it comes back to a
place where it has been without turning back on the way. -/
def Loop (G : Maze) (o : G.Place) : Prop :=
  ∃ a b : List G.Way, a ≠ [] ∧ Lies o (a ++ b) ∧ Taut (a ++ b) ∧ stand o (a ++ b) = stand o b

theorem repeats {α : Type} : ∀ w : List α, ¬ w.Nodup → ∃ x e a b, w = x ++ (e :: a ++ e :: b)
  | [], h => absurd List.nodup_nil h
  | e :: w, h => by
    by_cases m : e ∈ w
    · obtain ⟨a, b, r⟩ := List.append_of_mem m
      exact ⟨[], e, a, b, by rw [r]; rfl⟩
    · obtain ⟨x, f, a, b, r⟩ := repeats w fun n => h (List.nodup_cons.2 ⟨m, n⟩)
      exact ⟨e :: x, f, a, b, by rw [r]; rfl⟩

/-- All walks of at most `n` ways from a list. -/
def words {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: l.bind fun e => (words l n).map (e :: ·)

theorem mem_words {α : Type} {l : List α} (all : ∀ a, a ∈ l) : ∀ (n : Nat) (w : List α),
    w.length ≤ n → w ∈ words l n
  | 0, [], _ => List.mem_cons_self _ _
  | _ + 1, [], _ => List.mem_cons_self _ _
  | n + 1, e :: w, h => List.mem_cons_of_mem _ (List.mem_bind.2 ⟨e, all e,
      List.mem_map.2 ⟨w, mem_words all n w (Nat.le_of_succ_le_succ h), rfl⟩⟩)

open Classical in
theorem finite_if_short (ways : Listed G.Way) {n : Nat}
    (short : ∀ t : Tight G o S, t.1.length ≤ n) : ∃ l, Lists G o S l :=
  ⟨(words ways.all n).filter fun w => decide (Lies o w ∧ Taut w ∧ S.fits w.length), fun w => by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨mem_words ways.complete n w (short ⟨w, h⟩), h⟩⟩⟩

theorem small_of_lists (simple : G.Simple) {l} (h : Lists G o S l) : (lamp G o S).Small :=
  ⟨tightLamp G o S, ⟨listed h⟩, lamp_alike simple⟩

theorem taut_join : ∀ {p : List G.Way} {y x : G.Way} {q : List G.Way}, Taut (p ++ [y]) →
    Taut (x :: q) → y ≠ G.back x → Taut (p ++ y :: x :: q)
  | [], _, _, _, _, t, ne => ⟨ne, t⟩
  | [_], _, _, _, t, t', ne => ⟨t.1, ne, t'⟩
  | _ :: f :: p, _, _, _, t, t', ne => ⟨t.1, taut_join (p := f :: p) t.2 t' ne⟩

theorem taut_glue {x : List G.Way} {e : G.Way} {y z : List G.Way} (h : Taut (x ++ e :: y))
    (h' : Taut (e :: z)) : Taut (x ++ e :: z) := by
  induction x with
  | nil => exact h'
  | cons f x ih =>
    cases x with
    | nil => exact ⟨h.1, h'⟩
    | cons g x => exact ⟨h.1, ih h.2⟩

theorem taut_take : ∀ {u v : List G.Way}, Taut (u ++ v) → Taut u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: f :: u, _, t => ⟨t.1, taut_take (u := f :: u) t.2⟩

/-- A loop can be chosen so that it can be walked twice in a row without turning back. -/
theorem round : ∀ (n : Nat) (a b : List G.Way), a.length = n → a ≠ [] → Lies o (a ++ b) →
    Taut (a ++ b) → stand o (a ++ b) = stand o b →
    ∃ e a b, Lies o (e :: a ++ b) ∧ Taut (e :: a ++ (e :: a ++ b)) ∧ stand o b = G.dst e := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b len ne l t s
    cases a with
    | nil => exact absurd rfl ne
    | cons x a =>
      rcases List.eq_nil_or_concat a with r | ⟨m, y, r⟩
      · subst r
        exact ⟨x, [], b, l, ⟨fun h => G.back_ne x h.symm, t⟩, s.symm⟩
      · rw [List.concat_eq_append] at r
        subst r
        by_cases c : x = G.back y
        · have ne' : m ≠ [] := by
            intro h; subst h; exact t.1 c
          have as : x :: (m ++ [y]) ++ b = x :: (m ++ y :: b) := by simp
          rw [as] at l t
          refine ih m.length (by rw [← len]; simp; omega) m (y :: b) rfl ne' l.2 t.tail ?_
          rw [← l.1, c, G.src_back]; rfl
        · refine ⟨x, m ++ [y], b, l, ?_, s.symm⟩
          have := taut_join (p := x :: m) (y := y) (x := x) (q := m ++ [y] ++ b)
            (taut_take (v := b) (by simpa using t)) (by simpa using t)
            (fun h => c (by rw [h, G.back_back]))
          simpa using this

def laps (e : G.Way) (a b : List G.Way) : Nat → List G.Way
  | 0 => e :: a ++ b
  | n + 1 => e :: a ++ laps e a b n

theorem lies_glue : ∀ {u v w : List G.Way}, Lies o (u ++ v) → Lies o w → stand o w = stand o v →
    Lies o (u ++ w)
  | [], _, _, _, l, _ => l
  | [_], _, _, l, l', s => ⟨l.1.trans s.symm, l'⟩
  | _ :: f :: u, _, _, l, l', s => ⟨l.1, lies_glue (u := f :: u) l.2 l' s⟩

theorem laps_good {e : G.Way} {a b : List G.Way} (l : Lies o (e :: a ++ b))
    (t : Taut (e :: a ++ (e :: a ++ b))) (s : stand o b = G.dst e) : ∀ n,
    (∃ z, laps e a b n = e :: z) ∧ Lies o (laps e a b n) ∧ Taut (laps e a b n) ∧
      n ≤ (laps e a b n).length
  | 0 => ⟨⟨_, rfl⟩, l, taut_drop t, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨⟨z, h⟩, l', t', le⟩ := laps_good l t s n
    refine ⟨⟨_, rfl⟩, lies_glue (v := b) l l' (by rw [h]; exact s.symm), ?_, ?_⟩
    · show Taut (e :: a ++ laps e a b n)
      rw [h] at t' ⊢
      exact taut_glue (x := e :: a) (y := a ++ b) t t'
    · show n + 1 ≤ (e :: a ++ laps e a b n).length
      simp only [List.length_append, List.length_cons]; omega

theorem laps_grow (e : G.Way) (a b : List G.Way) {i j : Nat} (h : i < j) :
    (laps e a b i).length < (laps e a b j).length := by
  have one : ∀ n, (laps e a b n).length < (laps e a b (n + 1)).length := fun n => by
    show _ < (e :: a ++ laps e a b n).length
    simp only [List.length_append, List.length_cons]; omega
  induction h with
  | refl => exact one i
  | step _ ih => exact Nat.lt_trans ih (one _)

/-- **A thread adds something exactly when the maze has a loop.** Take a maze with finitely many
corridors and a thread that never runs out. We see the place of the walker and whether the thread is
free. Without a loop finitely many states do the same. With a loop no finite mechanism does. -/
theorem nothing_iff_no_loop (simple : G.Simple) (ways : Listed G.Way) :
    (lamp G o endless).Small ↔ ¬ Loop G o := by
  constructor
  · intro small ⟨a, b, ne, l, t, s⟩
    obtain ⟨e, a, b, l, t, s⟩ := round _ a b rfl ne l t s
    have good := laps_good l t s
    let f : Nat → Tight G o endless := fun n =>
      ⟨laps e a b n, (good n).2.1, (good n).2.2.1, trivial⟩
    obtain ⟨i, j, lt, tw⟩ := small.twins fun n => asLay (f n)
    have := lamp_tells_all simple tw
    rw [tight_asLay, tight_asLay] at this
    have := congrArg (fun t => t.1.length) this
    exact absurd this (Nat.ne_of_lt (laps_grow e a b lt))
  · intro no
    obtain ⟨l, h⟩ := finite_if_short (o := o) (S := endless) ways (n := ways.all.length) (by
      intro t
      by_cases nd : t.1.Nodup
      · exact fits_in id _ _ nd (fun _ _ h => h) fun a _ => ways.complete a
      · obtain ⟨x, e, a, b, h⟩ := repeats _ nd
        have l := t.2.1
        have tt := t.2.2.1
        rw [h] at l tt
        exact absurd ⟨e :: a, e :: b, by simp, lies_drop l, taut_drop tt, rfl⟩ no)
    exact small_of_lists simple h

/-- A thread of bounded length is always a finite mechanism. -/
theorem short_is_small (simple : G.Simple) (ways : Listed G.Way) (L : Nat) :
    (lamp G o (upTo L)).Small := by
  obtain ⟨l, h⟩ := finite_if_short (o := o) (S := upTo L) ways (n := L) fun t => t.2.2.2
  exact small_of_lists simple h

/-! ### Exact numbers -/

/-- `out p` lists the `d+1` ways that leave from `p`, each once. -/
structure Regular (G : Maze) (d : Nat) where
  out : G.Place → List G.Way
  nodup : ∀ p, (out p).Nodup
  mem : ∀ p e, e ∈ out p ↔ G.src e = p
  length : ∀ p, (out p).length = d + 1

open Classical in
/-- The ways on which the walk `w` can go on without turning back. -/
noncomputable def Regular.on {d} (R : Regular G d) (o : G.Place) (w : List G.Way) : List G.Way :=
  (R.out (stand o w)).filter fun e => decide (Taut (e :: w))

/-- The taut walks with exactly `n` ways. -/
noncomputable def Regular.level {d} (R : Regular G d) (o : G.Place) : Nat → List (List G.Way)
  | 0 => [[]]
  | n + 1 => (R.level o n).bind fun w => (R.on o w).map (· :: w)

open Classical in
theorem Regular.mem_level {d} (R : Regular G d) : ∀ (n : Nat) (w : List G.Way),
    w ∈ R.level o n ↔ Lies o w ∧ Taut w ∧ w.length = n
  | 0, w => by
    rw [Regular.level, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨trivial, trivial, rfl⟩, fun h => List.length_eq_zero.1 h.2.2⟩
  | n + 1, w => by
    rw [Regular.level, List.mem_bind]
    constructor
    · intro ⟨v, hv, h⟩
      obtain ⟨e, he, r⟩ := List.mem_map.1 h
      obtain ⟨a, _, c⟩ := (R.mem_level n v).1 hv
      have he := List.mem_filter.1 he
      subst r
      exact ⟨⟨(R.mem _ _).1 he.1, a⟩, of_decide_eq_true he.2, by rw [List.length_cons, c]⟩
    · intro ⟨a, b, c⟩
      cases w with
      | nil => cases c
      | cons e v =>
        exact ⟨v, (R.mem_level n v).2 ⟨a.2, b.tail, Nat.succ.inj c⟩, List.mem_map.2
          ⟨e, List.mem_filter.2 ⟨(R.mem _ _).2 a.1, decide_eq_true b⟩, rfl⟩⟩

theorem nodup_join {α : Type} {l m : List α} (a : l.Nodup) (b : m.Nodup)
    (c : ∀ x, x ∈ l → x ∈ m → False) : (l ++ m).Nodup :=
  List.pairwise_append.2 ⟨a, b, fun x hx _ hy e => c x hx (by rw [e]; exact hy)⟩

theorem nodup_bind {α β : Type} (g : α → List β) (r : β → α) : ∀ l : List α, l.Nodup →
    (∀ a ∈ l, (g a).Nodup) → (∀ a ∈ l, ∀ b ∈ g a, r b = a) → (l.bind g).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, nd, each, back => by
    have nd := List.nodup_cons.1 nd
    rw [List.bind_cons]
    refine nodup_join (each a (List.mem_cons_self _ _)) (nodup_bind g r l nd.2
      (fun b h => each b (List.mem_cons_of_mem _ h)) (fun b h => back b (List.mem_cons_of_mem _ h)))
      ?_
    intro b h h'
    obtain ⟨c, hc, h'⟩ := List.mem_bind.1 h'
    have x := back a (List.mem_cons_self _ _) b h
    have y := back c (List.mem_cons_of_mem _ hc) b h'
    exact nd.1 (by rw [← x, y]; exact hc)

theorem Regular.level_nodup {d} (R : Regular G d) : ∀ n, (R.level o n).Nodup
  | 0 => by simp [Regular.level]
  | n + 1 => by
    refine nodup_bind _ List.tail _ (R.level_nodup n) ?_ ?_
    · intro w _
      unfold List.Nodup
      rw [List.pairwise_map]
      exact ((R.nodup _).sublist (List.filter_sublist _)).imp fun ne h => ne (List.cons.inj h).1
    · intro w _ v h
      obtain ⟨e, _, r⟩ := List.mem_map.1 h
      rw [← r]; rfl

theorem bind_length {α β : Type} (g : α → List β) (n : Nat) : ∀ l : List α,
    (∀ a ∈ l, (g a).length = n) → (l.bind g).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.bind_cons, List.length_append, h a (List.mem_cons_self _ _),
      bind_length g n l fun b m => h b (List.mem_cons_of_mem _ m), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem filter_one {α : Type} (x : α) [∀ e, Decidable (e ≠ x)] : ∀ l : List α, l.Nodup → x ∈ l →
    (l.filter fun e => decide (e ≠ x)).length + 1 = l.length
  | [], _, h => absurd h (List.not_mem_nil _)
  | a :: l, nd, h => by
    have nd := List.nodup_cons.1 nd
    by_cases e : a = x
    · subst e
      have all : l.filter (fun e => decide (e ≠ a)) = l := List.filter_eq_self.2 fun b hb =>
        decide_eq_true fun h => nd.1 (by rw [← h]; exact hb)
      rw [List.filter_cons_of_neg (by simp), all, List.length_cons]
    · rw [List.filter_cons_of_pos (by simp [e]), List.length_cons,
        filter_one x l nd.2 ((List.mem_cons.1 h).resolve_left fun h => e h.symm), List.length_cons]

open Classical in
theorem Regular.level_length {d} (R : Regular G d) : ∀ n,
    (R.level o (n + 1)).length = (d + 1) * d ^ n
  | 0 => by
    rw [Regular.level, bind_length _ (d + 1)]
    · simp [Regular.level]
    · intro w h
      have : w = [] := List.mem_singleton.1 h
      subst this
      rw [List.length_map, Regular.on, List.filter_eq_self.2, R.length]
      intro e _; exact decide_eq_true trivial
  | n + 1 => by
    rw [Regular.level, bind_length _ d, R.level_length n, Nat.pow_succ, Nat.mul_assoc]
    intro w h
    obtain ⟨l, t, len⟩ := (R.mem_level _ _).1 h
    cases w with
    | nil => cases len
    | cons f w =>
      have eq : R.on o (f :: w) = (R.out (G.dst f)).filter fun e => decide (e ≠ G.back f) := by
        unfold Regular.on
        congr 1
        funext e
        exact decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, t⟩⟩
      have := filter_one (G.back f) _ (R.nodup (G.dst f)) ((R.mem _ _).2 (G.src_back f))
      rw [R.length] at this
      rw [List.length_map, eq]; omega

/-- The number of taut threads of length at most `L` where `d+1` ways leave from every place. -/
def count (d : Nat) : Nat → Nat
  | 0 => 1
  | L + 1 => count d L + (d + 1) * d ^ L

theorem count_closed (d : Nat) : ∀ L, d * count (d + 1) L + 2 = (d + 2) * (d + 1) ^ L
  | 0 => by simp [count]
  | L + 1 => by
    have ih := count_closed d L
    rw [count, Nat.mul_add, Nat.pow_succ]
    have : (d + 2) * ((d + 1) ^ L * (d + 1)) = (d + 2) * (d + 1) ^ L +
        d * ((d + 1 + 1) * (d + 1) ^ L) := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm d]
    omega

theorem count_ring : ∀ L, count 1 L = 2 * L + 1
  | 0 => rfl
  | L + 1 => by rw [count, count_ring L, Nat.one_pow]; omega

theorem Regular.lists {d} (R : Regular G d) (o : G.Place) : ∀ L,
    ∃ l, Lists G o (upTo L) l ∧ l.Nodup ∧ l.length = count d L
  | 0 => ⟨R.level o 0, fun w => by
      rw [R.mem_level]; exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h => Nat.le_of_eq h, fun h => Nat.le_zero.1 h⟩, R.level_nodup 0, rfl⟩
  | L + 1 => by
    obtain ⟨l, h, nd, len⟩ := R.lists o L
    refine ⟨l ++ R.level o (L + 1), fun w => ?_, nodup_join nd (R.level_nodup _) ?_, ?_⟩
    · rw [List.mem_append, h, R.mem_level, ← and_or_left, ← and_or_left]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h => h.elim (fun h => Nat.le_succ_of_le h) fun h => Nat.le_of_eq h,
          fun h => (Nat.lt_or_eq_of_le h).imp Nat.le_of_lt_succ id⟩
    · intro w a b
      have a : w.length ≤ L := ((h w).1 a).2.2
      have b := ((R.mem_level _ _).1 b).2.2
      omega
    · rw [List.length_append, len, R.level_length, count]

/-- **The exact size of a thread.** Let `d+1` ways leave from every place, and let the thread reach
`L` corridors far. Then `count d L` states do the same as the thread, and no mechanism with fewer
states does. The number is 2L+1 on a ring, and otherwise it grows like `d ^ L`. -/
theorem thread_size {d} (simple : G.Simple) (R : Regular G d) (L : Nat) :
    (∃ (F : Mech (G.Place × Prop)) (fin : Listed F.State), @size _ fin = count d L ∧
      Alike (lamp G o (upTo L)) F) ∧
    ∀ (F : Mech (G.Place × Prop)) (fin : Listed F.State), Alike (lamp G o (upTo L)) F →
      count d L ≤ @size _ fin := by
  obtain ⟨l, h, nd, len⟩ := R.lists o L
  rw [← len]
  exact fewest_states simple h nd

/-! ### Mazes to play with -/

/-- The maze of a puzzle whose moves can all be reversed. -/
def mazeOf {P : Type} (Z : Puzzle P) (rev : ∀ p q, Z.move p q → Z.move q p) : Maze where
  Place := P
  Way := {e : P × P // Z.move e.1 e.2}
  src e := e.1.1
  dst e := e.1.2
  back e := ⟨(e.1.2, e.1.1), rev _ _ e.2⟩
  back_back _ := rfl
  src_back _ := rfl
  back_ne e h := by
    have h : e.1.2 = e.1.1 := congrArg (fun x => x.1.1) h
    exact Z.changes e.1.1 (by have := e.2; rwa [h] at this)

theorem mazeOf_simple {P : Type} (Z : Puzzle P) (rev : ∀ p q, Z.move p q → Z.move q p) :
    (mazeOf Z rev).Simple where
  leaves e h := by
    have h : e.1.1 = e.1.2 := h
    exact Z.changes e.1.1 (by have := e.2; rwa [← h] at this)
  single _ _ a b := Subtype.ext (Prod.ext a b)

/-- `n` places, each joined to all others. For `n = 3` this is a ring of three places around one
post. -/
def allJoined (n : Nat) : Maze :=
  mazeOf (P := Fin n) ⟨(· ≠ ·), fun _ h => h rfl⟩ fun _ _ h => h.symm

def fins (n : Nat) : List (Fin n) := (List.range n).pmap Fin.mk fun _ h => List.mem_range.1 h

theorem mem_fins {n : Nat} (i : Fin n) : i ∈ fins n :=
  List.mem_pmap.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩

theorem fins_nodup (n : Nat) : (fins n).Nodup := by
  unfold fins List.Nodup
  rw [List.pairwise_pmap]
  exact (List.nodup_range n).imp fun ne _ _ e => ne (congrArg Fin.val e)

theorem fins_length (n : Nat) : (fins n).length = n := by
  rw [fins, List.length_pmap, List.length_range]

/-- All places but one. -/
def others {n : Nat} (p : Fin n) : List (Fin n) := (fins n).filter fun q => decide (q ≠ p)

theorem mem_others {n : Nat} {p q : Fin n} : q ∈ others p ↔ q ≠ p := by
  rw [others, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_fins _, h⟩⟩

theorem others_length {n : Nat} (p : Fin (n + 1)) : (others p).length = n := by
  have := filter_one p _ (fins_nodup (n + 1)) (mem_fins p)
  rw [fins_length] at this
  exact Nat.succ.inj this

def allJoined_regular (d : Nat) : Regular (allJoined (d + 2)) d where
  out p := (others p).pmap (fun q (h : p ≠ q) => ⟨(p, q), h⟩) fun _ h => (mem_others.1 h).symm
  nodup p := by
    unfold List.Nodup
    rw [List.pairwise_pmap]
    exact ((fins_nodup _).sublist (List.filter_sublist _)).imp fun ne _ _ e =>
      ne (congrArg (fun x => x.1.2) e)
  mem p e := by
    rw [List.mem_pmap]
    constructor
    · intro ⟨_, _, h⟩; rw [← h]; rfl
    · intro h
      subst h
      exact ⟨e.1.2, mem_others.2 fun x => e.2 x.symm, rfl⟩
  length p := by rw [List.length_pmap]; exact others_length p

/-- **One post.** A walker goes around a post past three marks, tied to a thread that reaches `L`
marks far. It takes exactly `2 L + 1` states, so an endless thread around one post counts turns. -/
theorem one_post (o : (allJoined 3).Place) (L : Nat) :
    (∃ (F : Mech ((allJoined 3).Place × Prop)) (fin : Listed F.State),
      @size _ fin = 2 * L + 1 ∧ Alike (lamp (allJoined 3) o (upTo L)) F) ∧
    ∀ (F : Mech ((allJoined 3).Place × Prop)) (fin : Listed F.State),
      Alike (lamp (allJoined 3) o (upTo L)) F → 2 * L + 1 ≤ @size _ fin := by
  have := thread_size (o := o) (mazeOf_simple _ _) (allJoined_regular 1) L
  rwa [count_ring] at this

/-- `n` posts. All turns start and end at one place, and each post can be passed around in two
senses. The taut threads are the vertices of the tree with `2 n` branches at every vertex. -/
def posts (n : Nat) : Maze where
  Place := Unit
  Way := Fin n × Bool
  src _ := ()
  dst _ := ()
  back e := (e.1, !e.2)
  back_back e := by simp
  src_back _ := rfl
  back_ne e h := by
    have := congrArg Prod.snd h
    cases hb : e.2 <;> simp [hb] at this

def posts_regular (n : Nat) : Regular (posts (n + 1)) (2 * n + 1) where
  out _ := (fins (n + 1)).map (·, true) ++ (fins (n + 1)).map (·, false)
  nodup _ := by
    refine nodup_join ?_ ?_ ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (fins_nodup _).imp fun ne e => ne (congrArg Prod.fst e)
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact (fins_nodup _).imp fun ne e => ne (congrArg Prod.fst e)
    · intro x a b
      obtain ⟨_, _, a⟩ := List.mem_map.1 a
      obtain ⟨_, _, b⟩ := List.mem_map.1 b
      rw [← a] at b
      cases congrArg Prod.snd b
  mem _ e := by
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    obtain ⟨i, b⟩ := e
    cases b
    · exact List.mem_append_right _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
  length _ := by
    rw [List.length_append, List.length_map, List.length_map, fins_length]; omega

/-- **The exact size when the shape is seen.** The same number holds in every maze with `d+1` ways
from each place, also with double corridors, when we look at the taut thread itself. -/
theorem shape_size {d} (R : Regular G d) (L : Nat) :
    (∃ (F : Mech (Tight G o (upTo L))) (fin : Listed F.State), @size _ fin = count d L ∧
      Alike (thread G o (upTo L)) F) ∧
    ∀ (F : Mech (Tight G o (upTo L))) (fin : Listed F.State), Alike (thread G o (upTo L)) F →
      count d L ≤ @size _ fin := by
  obtain ⟨l, h, nd, len⟩ := R.lists o L
  rw [← len, ← listed_size h]
  refine ⟨⟨(unfolding G o _).mech, listed h, rfl,
    Mech.is_iff.1 (thread_is_unfolding G o _)⟩, fun F fin a => ?_⟩
  refine states_needed fin a asLay (fun a b t => ?_) _ (listed_nodup h nd)
  obtain ⟨rel, m, r⟩ := t
  have : tight (asLay b) = tight (asLay a) := m.look r
  rw [tight_asLay, tight_asLay] at this
  exact this.symm

/-- **A string around `n+1` posts.** For length `L` it has `count (2 n + 1) L` states. -/
theorem posts_size (n L : Nat) :
    (∃ (F : Mech (Tight (posts (n + 1)) () (upTo L))) (fin : Listed F.State),
      @size _ fin = count (2 * n + 1) L ∧ Alike (thread (posts (n + 1)) () (upTo L)) F) ∧
    ∀ (F : Mech (Tight (posts (n + 1)) () (upTo L))) (fin : Listed F.State),
      Alike (thread (posts (n + 1)) () (upTo L)) F → count (2 * n + 1) L ≤ @size _ fin :=
  shape_size (posts_regular n) L

/-! ### When nobody sees the turns -/

/-- We see only whether the thread is free. -/
noncomputable def dark (G : Maze) (o : G.Place) (S : Supply) : Mech Prop where
  State := Lay G o S
  step v w := Moves v.1 w.1
  look s := pull s.1 = []

/-- Two positions joined by a move. -/
def twoPlaces : Puzzle Prop := ⟨(· ≠ ·), fun _ h => h rfl⟩

theorem dark_settle {s t : Lay G o S} {k : Nat} (p : (thread G o S).Play s k t) :
    k = 0 → (dark G o S).Play s 0 t := by
  induction p with
  | stay => exact fun _ => .stay
  | still _ h e ih =>
    exact fun z => .still (ih z) h (congrArg (fun t : Tight G o S => (t.1 = [])) e)
  | turn => exact fun z => absurd z (Nat.succ_ne_zero _)

theorem dark_free : ∀ (w : List G.Way) (l : Lies o w ∧ S.fits w.length), Taut w → w ≠ [] →
    (dark G o S).Play ⟨w, l⟩ 1 ⟨[], trivial, S.zero⟩
  | [], _, _, h => absurd rfl h
  | [e], l, t, _ => by
    refine .turn (k := 0) .stay (.inr (.inl ⟨e, rfl⟩)) ?_
    show (pull [] = []) ≠ (pull [e] = [])
    rw [pull_of_taut t]
    intro h
    exact absurd (h.mp rfl) (List.cons_ne_nil _ _)
  | e :: f :: w, l, t, _ => by
    have l' : Lies o (f :: w) ∧ S.fits (f :: w).length := ⟨l.1.2, S.less (Nat.le_succ _) l.2⟩
    have one : (dark G o S).Play ⟨e :: f :: w, l⟩ 0 ⟨f :: w, l'⟩ := by
      refine .still .stay (.inr (.inl ⟨e, rfl⟩)) ?_
      show (pull (f :: w) = []) = (pull (e :: f :: w) = [])
      rw [pull_of_taut t, pull_of_taut t.2]
      simp
    have := one.trans (dark_free (f :: w) l' t.2 (List.cons_ne_nil _ _))
    rwa [Nat.zero_add] at this

/-- **Turns that nobody sees are worth nothing.** If the player sees only whether the thread is
free, then a thread of any length in any maze is a switch with two positions. All that is needed is
one corridor at the start and thread for it. -/
theorem dark_is_switch (e : G.Way) (he : G.src e = o) (one : S.fits 1) :
    (dark G o S).Is twoPlaces := by
  have out : Lies o [e] ∧ S.fits [e].length := ⟨⟨he, trivial⟩, one⟩
  have bound : pull [e] ≠ [] := by
    rw [pull_of_taut (show Taut [e] from trivial)]
    exact List.cons_ne_nil _ _
  rw [Mech.is_iff]
  refine ⟨fun s p => p = (dark G o S).look s, Match.of_steps (fun r => r) ?_ ?_, fun s => ⟨_, rfl⟩,
    fun p => ?_⟩
  · intro s p s' r h
    subst r
    by_cases x : (dark G o S).look s' = (dark G o S).look s
    · exact ⟨0, _, .stay, x.symm, fun _ => rfl, fun y => absurd x y⟩
    · exact ⟨1, _, .turn .stay (fun y => x y.symm) x, rfl, fun y => absurd y x, fun _ => rfl⟩
  · intro s p q r h
    subst r
    have ne : q ≠ (dark G o S).look s := fun y => h y.symm
    suffices ∃ s', (dark G o S).Play s 1 s' ∧ q = (dark G o S).look s' by
      obtain ⟨s', p, r⟩ := this
      exact ⟨1, s', p, r, fun y => absurd y ne, fun _ => rfl⟩
    have rest := dark_settle (settle s) rfl
    by_cases free : pull s.1 = []
    · have q' : ¬ q := fun hq => ne (propext ⟨fun _ => free, fun _ => hq⟩)
      have eq : asLay (tight s) = ⟨[], trivial, S.zero⟩ := Subtype.ext free
      rw [eq] at rest
      refine ⟨⟨[e], out⟩, .turn rest (.inl ⟨e, rfl⟩) ?_,
        propext ⟨fun h => absurd h q', fun h => absurd h bound⟩⟩
      exact fun h => bound (h.mpr rfl)
    · have q' : q := Classical.byContradiction fun hq =>
        ne (propext ⟨fun h => absurd h hq, fun h => absurd h free⟩)
      have := rest.trans (dark_free _ (asLay (tight s)).2 (pull_taut _) free)
      rw [Nat.zero_add] at this
      exact ⟨_, this, propext ⟨fun _ => rfl, fun _ => q'⟩⟩
  · by_cases hp : p
    · exact ⟨⟨[], trivial, S.zero⟩, propext ⟨fun _ => rfl, fun _ => hp⟩⟩
    · exact ⟨⟨[e], out⟩, propext ⟨fun h => absurd h hp, fun h => absurd h bound⟩⟩

end WindingString

#print axioms WindingString.one_taut_shape
#print axioms WindingString.thread_is_unfolding
#print axioms WindingString.routes_are_walks
#print axioms WindingString.price_needed
#print axioms WindingString.price_enough
#print axioms WindingString.lamp_tells_all
#print axioms WindingString.nothing_iff_no_loop
#print axioms WindingString.thread_size
#print axioms WindingString.count_closed
#print axioms WindingString.one_post
#print axioms WindingString.posts_size
#print axioms WindingString.dark_is_switch
