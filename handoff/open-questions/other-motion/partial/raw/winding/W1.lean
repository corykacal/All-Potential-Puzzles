-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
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
def Lay (G : Maze) (o : G.Place) (S : Supply) : Type := {w : List G.Way // Lies o w ∧ S.fits w.length}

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
theorem push_moves (e : G.Way) (w : List G.Way) : (∃ f, push e w = f :: w) ∨ ∃ f, w = f :: push e w := by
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
    ((Slide v.1 w.1 ∨ Slide w.1 v.1) ∧ tight w = tight v) ∨ (unfolding G o S).move (tight v) (tight w) := by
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
Together with `price_needed` the fewest moves from `s` to `t` are the ways of both outside the longest
piece that they share. -/
theorem price_enough {s t : Tight G o S} {u v c : List G.Way} (a : s.1 = u ++ c) (b : t.1 = v ++ c) :
    (unfolding G o S).Route s (u.length + v.length) t := by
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

end WindingString
