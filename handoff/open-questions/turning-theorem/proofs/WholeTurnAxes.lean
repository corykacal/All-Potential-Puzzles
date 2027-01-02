-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
When stopping a turn partway never helps.

Take a solid cut into pieces, with regions that can turn. A turn may stop at any angle. A Helicopter
Cube shows that this can matter: after about 70.5 degrees a neighboring edge can turn as well. A
Rubik's Cube shows that it need not matter. This file proves the exact condition.

Call a turn of a region a whole turn when it takes the pieces inside the region to pieces, so that
all cuts inside are again where they were. Call the puzzle closed when only whole turns open another
turn: if one region turns from the start, and a turn of a region that meets it can then be made, the
first turn was a whole turn.

What is proved:
* `whole_turns_suffice`: in a closed puzzle, stops at any angle reach no position with all cuts in
  place that whole turns do not reach, in no more moves.
* `closed_cuts_stay`: at every moment when two turns that meet are both open, the cuts inside both
  regions are exactly where they started, whatever partial turns came before. Regions that stand
  partway then meet neither of them.
* `normal_form`: every position is one reached by whole turns, followed by some separate regions
  standing partway.
* `closed_iff_cuts_stay`: the condition is exact. In a puzzle that is not closed a single partial
  turn from the start opens another turn while the cuts have moved.
* `cube_closed`, `keeps_iff_quarter` and `cube_needs_no_stops`: a ball with the six face cuts of a
  cube, with neighboring cuts crossing. Caps turn by every angle, given by a cosine and a sine in any
  ordered commutative ring, for example the real numbers. The puzzle is closed, its whole turns are
  the quarter turns, and quarter turns reach everything that stops at any angle reach.
* `faces_kept` and `corners_kept`: a rotation about a face axis of a cube that carries a face axis to
  a face axis keeps all face axes, and the same for corner axes. The rotation is a table of whole
  numbers divided by a whole number.
* `edges_fail`: for edge axes this fails. The turn by the angle with cosine one third opens a
  neighbor and moves another axis to a place where no axis was.

How: a region that stands partway blocks every region that meets it, because the puzzle is closed. So
turns made meanwhile do not touch it, and its partial turns can be put together. When they add up to
a whole turn they count as one whole turn.

The model. A point of the solid is a point of a type `Pt`, a piece is a class of points, a region is a
set of points, and a position says where every point is now. A move turns any number of regions that
do not meet, each by its own motion, so parallel layers and opposite faces may turn together. It is
legal when every piece moves as one body. In `Ball.cube` a piece is the set of points on the same side
of all six cuts, and a point on a cut is a piece by itself, so it blocks nothing.

Only written, in research/universal/whole_turn_axes.md: that the finite test of axes and depths is the
same as being closed for caps on a ball, the list of all symmetric closed systems, and the passage
from the axis tables to a ball with corner cuts. A motion of two meeting regions at the same time is
excluded by the model. Regions that lie inside a region about another axis make a puzzle not closed in
the sense used here, unless every turn of the inner one is whole.

Nearest earlier results: puzzle designers call a puzzle doctrinaire when every turn is always open and
say that it jumbles when no finite number of extra cuts makes it so. The term is due to Bram Cohen, see
"Twisty puzzles that jumble" at https://twistypuzzles.com/articles/other-twistypuzzlesthatjumble/. Sun
and Zheng, "Computational design of twisty joints and puzzles" (2015), build puzzles from rotational
symmetry, https://www.cs.columbia.edu/cg/twisty. No earlier proof of the statements above was found.
-/

namespace WholeTurnAxes

open Classical

/-! ## Bodies cut into pieces, and turns that may stop anywhere -/

/-- A solid cut into pieces, with regions that can turn. -/
structure Body where
  /-- the points of the solid -/
  Pt : Type
  /-- names of the regions that can turn -/
  Reg : Type
  /-- the point lies in the region -/
  inside : Reg → Pt → Prop
  /-- the two points belong to the same piece -/
  piece : Pt → Pt → Prop
  /-- the motions a region can make, one for every angle at which it may stop -/
  turn : Reg → (Pt → Pt) → Prop
  refl : ∀ x, piece x x
  symm : ∀ {x y}, piece x y → piece y x
  trans : ∀ {x y z}, piece x y → piece y z → piece x z
  /-- At the start every region is a union of pieces, so every turn is open. -/
  whole : ∀ {s x y}, piece x y → inside s x → inside s y
  comp : ∀ {s g f}, turn s g → turn s f → turn s (fun x => g (f x))
  /-- A turn keeps its region in place and covers it. -/
  stays : ∀ {s g x}, turn s g → inside s x → inside s (g x)
  onto : ∀ {s g y}, turn s g → inside s y → ∃ x, inside s x ∧ g x = y

variable {B : Body}

/-- The two regions share a point. -/
def Body.Meet (B : Body) (s t : B.Reg) : Prop := ∃ x, B.inside s x ∧ B.inside t x

/-- One move: some regions turn, each by its own motion, and the rest of the solid stays. The
regions that turn do not meet. So opposite faces or parallel layers may turn together. A region
that is moved by nothing is not counted as turning. -/
structure Move (B : Body) where
  on : B.Reg → Prop
  how : B.Reg → B.Pt → B.Pt
  turns : ∀ {s}, on s → B.turn s (how s)
  real : ∀ {s}, on s → how s ≠ id
  apart : ∀ {s t}, on s → on t → s ≠ t → ¬ B.Meet s t

/-- The rigid motion that a move gives to a place in space. -/
noncomputable def Move.motion (m : Move B) (x : B.Pt) : B.Pt → B.Pt :=
  if h : ∃ s, m.on s ∧ B.inside s x then m.how h.choose else id

/-- Where a move takes what is at `x`. -/
noncomputable def Move.act (m : Move B) (x : B.Pt) : B.Pt := m.motion x x

/-- A position says where every point of the solid is now. -/
abbrev Position (B : Body) := B.Pt → B.Pt

/-- A move is legal in a position when every piece moves as one body: no piece lies partly in a
turning region and partly outside it. The angle plays no part, so a legal turn is legal all the
way. -/
def Legal (m : Move B) (p : Position B) : Prop :=
  ∀ x y, B.piece x y → m.motion (p x) = m.motion (p y)

/-- Positions reached in `n` legal moves that may stop at any angle. `P` says which sets of regions
may turn together. -/
inductive Reach (P : (B.Reg → Prop) → Prop) : Nat → Position B → Prop
  | start : Reach P 0 id
  | step {n p} (m : Move B) : Reach P n p → P m.on → Legal m p → Reach P (n+1) (fun x => m.act (p x))

/-- The motion `g` of region `s` takes the pieces inside `s` to pieces. So all cuts inside `s` are
again where they were. These are the whole turns of `s`. -/
def Keeps (B : Body) (s : B.Reg) (g : B.Pt → B.Pt) : Prop :=
  ∀ x y, B.inside s x → B.inside s y → (B.piece x y ↔ B.piece (g x) (g y))

/-- All turns of the move are whole turns. -/
def Listed (m : Move B) : Prop := ∀ s, m.on s → Keeps B s (m.how s)

/-- Positions reached in `n` legal moves that use whole turns only. -/
inductive ReachListed (P : (B.Reg → Prop) → Prop) : Nat → Position B → Prop
  | start : ReachListed P 0 id
  | step {n p} (m : Move B) : ReachListed P n p → P m.on → Listed m → Legal m p →
      ReachListed P (n+1) (fun x => m.act (p x))

/-- Every cut is where it was at the start, although pieces may have changed places. -/
def Home (p : Position B) : Prop :=
  (∀ x y, B.piece x y ↔ B.piece (p x) (p y)) ∧ ∀ y, ∃ x, p x = y

/-- The solid after one region `s` has made the motion `g`. -/
noncomputable def single (s : B.Reg) (g : B.Pt → B.Pt) : Position B :=
  fun x => if B.inside s x then g x else x

/-- **Closed.** Whenever one region turns from the start and a turn of a region that meets it is
then open, the first turn was a whole turn. -/
def Closed (B : Body) (P : (B.Reg → Prop) → Prop) : Prop :=
  ∀ s g, B.turn s g → ∀ m : Move B, P m.on → (∃ t, m.on t ∧ t ≠ s ∧ B.Meet s t) →
    Legal m (single s g) → Keeps B s g

/-! ### How a move acts -/

theorem Move.motion_in (m : Move B) {s x} (h : m.on s) (i : B.inside s x) :
    m.motion x = m.how s := by
  have e : ∃ s, m.on s ∧ B.inside s x := ⟨s,h,i⟩
  unfold Move.motion
  rw [dif_pos e]
  have c := e.choose_spec
  by_cases q : e.choose = s
  · rw [q]
  · exact absurd ⟨x,c.2,i⟩ (m.apart c.1 h q)

theorem Move.motion_out (m : Move B) {x} (h : ∀ s, m.on s → ¬ B.inside s x) :
    m.motion x = id := by
  unfold Move.motion
  rw [dif_neg]
  rintro ⟨s,a,b⟩
  exact h s a b

theorem Move.act_in (m : Move B) {s x} (h : m.on s) (i : B.inside s x) :
    m.act x = m.how s x := by unfold Move.act; rw [m.motion_in h i]

theorem Move.act_out (m : Move B) {x} (h : ∀ s, m.on s → ¬ B.inside s x) : m.act x = x := by
  unfold Move.act; rw [m.motion_out h]; rfl

theorem Move.motion_congr (m : Move B) {x y}
    (h : ∀ s, m.on s → (B.inside s x ↔ B.inside s y)) : m.motion x = m.motion y := by
  by_cases e : ∃ s, m.on s ∧ B.inside s x
  · obtain ⟨s,a,b⟩ := e
    rw [m.motion_in a b, m.motion_in a ((h s a).1 b)]
  · rw [m.motion_out (fun s a b => e ⟨s,a,b⟩), m.motion_out (fun s a b => e ⟨s,a,(h s a).2 b⟩)]

theorem same_side {s : B.Reg} {x y} (h : B.piece x y) : B.inside s x ↔ B.inside s y :=
  ⟨B.whole h, B.whole (B.symm h)⟩

/-- With all cuts in place every turn is open, at every angle. -/
theorem legal_of_home {q : Position B} (h : Home q) (m : Move B) : Legal m q :=
  fun x y a => m.motion_congr fun _ _ => same_side ((h.1 x y).1 a)

theorem Home.start : Home (id : Position B) := ⟨fun _ _ => Iff.rfl, fun y => ⟨y,rfl⟩⟩

/-- Whole turns keep all cuts in place. -/
theorem Home.listed {q : Position B} (h : Home q) (m : Move B) (l : Listed m) :
    Home (fun x => m.act (q x)) := by
  have key : ∀ x y, B.piece x y ↔ B.piece (m.act x) (m.act y) := by
    intro x y
    by_cases ex : ∃ s, m.on s ∧ B.inside s x
    · obtain ⟨s,a,b⟩ := ex
      have ix : B.inside s (m.act x) := by rw [m.act_in a b]; exact B.stays (m.turns a) b
      constructor
      · intro r
        have c := B.whole r b
        rw [m.act_in a b, m.act_in a c]
        exact (l s a x y b c).1 r
      · intro r
        have iy := B.whole r ix
        have c : B.inside s y := by
          by_cases ey : ∃ t, m.on t ∧ B.inside t y
          · obtain ⟨t,d,e⟩ := ey
            have f : B.inside t (m.act y) := by rw [m.act_in d e]; exact B.stays (m.turns d) e
            by_cases q : s = t
            · rw [q]; exact e
            · exact absurd ⟨_,iy,f⟩ (m.apart a d q)
          · rwa [m.act_out (fun t d e => ey ⟨t,d,e⟩)] at iy
        rw [m.act_in a b, m.act_in a c] at r
        exact (l s a x y b c).2 r
    · have ox := m.act_out (fun s a b => ex ⟨s,a,b⟩)
      by_cases ey : ∃ t, m.on t ∧ B.inside t y
      · obtain ⟨t,d,e⟩ := ey
        have f : B.inside t (m.act y) := by rw [m.act_in d e]; exact B.stays (m.turns d) e
        constructor
        · intro r; exact absurd ⟨t,d,(same_side r).2 e⟩ ex
        · intro r; rw [ox] at r; exact absurd ⟨t,d,(same_side r).2 f⟩ ex
      · rw [ox, m.act_out (fun s a b => ey ⟨s,a,b⟩)]
  refine ⟨fun x y => (h.1 x y).trans (key _ _), fun y => ?_⟩
  by_cases ey : ∃ t, m.on t ∧ B.inside t y
  · obtain ⟨t,d,e⟩ := ey
    obtain ⟨z,a,b⟩ := B.onto (m.turns d) e
    obtain ⟨x,hx⟩ := h.2 z
    exact ⟨x, by simp only [hx]; rw [m.act_in d a]; exact b⟩
  · obtain ⟨x,hx⟩ := h.2 y
    exact ⟨x, by simp only [hx]; exact m.act_out (fun s a b => ey ⟨s,a,b⟩)⟩

theorem ReachListed.home {P n} {q : Position B} (h : ReachListed P n q) : Home q := by
  induction h with
  | start => exact Home.start
  | step m _ _ l _ ih => exact ih.listed m l

theorem ReachListed.reach {P n} {q : Position B} (h : ReachListed P n q) : Reach P n q := by
  induction h with
  | start => exact .start
  | step m _ a _ c ih => exact .step m ih a c

/-! ### The normal form -/

/-- Regions that stopped at an angle which is not a whole turn. -/
def Loose (f : Move B) : Prop := ∀ s, f.on s → ¬ Keeps B s (f.how s)

/-- In a closed system an open turn meets no region that is stopped partway, except itself. -/
theorem open_avoids {P} (cl : Closed B P) {q : Position B} (hq : Home q) {f : Move B}
    (lo : Loose f) {m : Move B} (pm : P m.on) (le : Legal m (fun x => f.act (q x)))
    {s t} (hs : f.on s) (ht : m.on t) (ne : t ≠ s) : ¬ B.Meet s t := by
  intro meet
  refine lo s hs (cl s _ (f.turns hs) m pm ⟨t,ht,ne,meet⟩ ?_)
  intro u v r
  by_cases iu : B.inside s u
  · have iv := B.whole r iu
    obtain ⟨x,hx⟩ := hq.2 u
    obtain ⟨y,hy⟩ := hq.2 v
    have h := le x y ((hq.1 x y).2 (by rw [hx,hy]; exact r))
    simp only [hx, hy] at h
    rw [f.act_in hs iu, f.act_in hs iv] at h
    simpa [single, iu, iv] using h
  · have iv : ¬ B.inside s v := fun h => iu ((same_side r).2 h)
    simp only [single, if_neg iu, if_neg iv]
    exact m.motion_congr fun _ _ => same_side r

/-- The motion of region `s` after the stopped motions `f` and then the move `m`. -/
noncomputable def joined (f m : Move B) (s : B.Reg) : B.Pt → B.Pt :=
  if m.on s then (if f.on s then (fun x => m.how s (f.how s x)) else m.how s) else f.how s

section Joined
variable (f m : Move B)
  (sep : ∀ s t, f.on s → m.on t → t ≠ s → ¬ B.Meet s t)

theorem joined_turn {s} (h : f.on s ∨ m.on s) : B.turn s (joined f m s) := by
  unfold joined
  by_cases a : m.on s <;> by_cases b : f.on s
  · rw [if_pos a, if_pos b]; exact B.comp (m.turns a) (f.turns b)
  · rw [if_pos a, if_neg b]; exact m.turns a
  · rw [if_neg a]; exact f.turns b
  · exact absurd h (by simp [a,b])

theorem joined_apart (sep : ∀ s t, f.on s → m.on t → t ≠ s → ¬ B.Meet s t) {s t}
    (hs : f.on s ∨ m.on s) (ht : f.on t ∨ m.on t) (ne : s ≠ t) : ¬ B.Meet s t := by
  rcases hs with a | a <;> rcases ht with b | b
  · exact f.apart a b ne
  · exact sep s t a b (Ne.symm ne)
  · rintro ⟨x,c,d⟩; exact sep t s b a ne ⟨x,d,c⟩
  · exact m.apart a b ne

/-- The regions that have come back to a whole turn. -/
noncomputable def settled (sep : ∀ s t, f.on s → m.on t → t ≠ s → ¬ B.Meet s t) : Move B where
  on s := (f.on s ∨ m.on s) ∧ Keeps B s (joined f m s) ∧ joined f m s ≠ id
  how := joined f m
  turns h := joined_turn f m h.1
  real h := h.2.2
  apart hs ht := joined_apart f m sep hs.1 ht.1

/-- The regions that are still stopped partway. -/
noncomputable def unsettled (sep : ∀ s t, f.on s → m.on t → t ≠ s → ¬ B.Meet s t) : Move B where
  on s := (f.on s ∨ m.on s) ∧ ¬ Keeps B s (joined f m s)
  how := joined f m
  turns h := joined_turn f m h.1
  real h e := h.2 (by rw [e]; exact fun _ _ _ _ => Iff.rfl)
  apart hs ht := joined_apart f m sep hs.1 ht.1

theorem act_joined (x : B.Pt) :
    m.act (f.act x) = (unsettled f m sep).act ((settled f m sep).act x) := by
  by_cases e : ∃ s, (f.on s ∨ m.on s) ∧ B.inside s x
  · obtain ⟨s,h,i⟩ := e
    have other : ∀ t, (f.on t ∨ m.on t) → ∀ z, B.inside s z → B.inside t z → t = s := by
      intro t ht z a b
      exact byContradiction fun ne => joined_apart f m sep h ht (Ne.symm ne) ⟨z,a,b⟩
    have left : m.act (f.act x) = joined f m s x := by
      unfold joined
      by_cases b : f.on s
      · have j : B.inside s (f.how s x) := B.stays (f.turns b) i
        rw [f.act_in b i]
        by_cases a : m.on s
        · rw [if_pos a, if_pos b, m.act_in a j]
        · rw [if_neg a]
          exact m.act_out fun t ht k => a (other t (.inr ht) _ j k ▸ ht)
      · have a : m.on s := h.resolve_left b
        rw [f.act_out (fun t ht k => b (other t (.inl ht) _ i k ▸ ht)), m.act_in a i,
          if_pos a, if_neg b]
    have jin : B.inside s (joined f m s x) := B.stays (joined_turn f m h) i
    rw [left]
    by_cases k : Keeps B s (joined f m s)
    · have first : (settled f m sep).act x = joined f m s x := by
        by_cases z : joined f m s = id
        · rw [z]
          refine (settled f m sep).act_out fun t ht l => ?_
          have := other t ht.1 _ i l
          subst this
          exact ht.2.2 z
        · exact (settled f m sep).act_in (s := s) ⟨h,k,z⟩ i
      rw [first]
      refine ((unsettled f m sep).act_out fun t ht l => ?_).symm
      have := other t ht.1 _ jin l
      subst this
      exact ht.2 k
    · have first : (settled f m sep).act x = x := by
        refine (settled f m sep).act_out fun t ht l => ?_
        have := other t ht.1 _ i l
        subst this
        exact k ht.2.1
      rw [first]
      exact ((unsettled f m sep).act_in (s := s) ⟨h,k⟩ i).symm
  · have no : ∀ t, (f.on t ∨ m.on t) → ¬ B.inside t x := fun t a b => e ⟨t,a,b⟩
    rw [f.act_out fun t a => no t (.inl a), m.act_out fun t a => no t (.inr a),
      (settled f m sep).act_out fun t a => no t a.1, (unsettled f m sep).act_out fun t a => no t a.1]
end Joined

/-- **Normal form.** In a closed system every position reached with stops anywhere is a position
reached by at most as many whole turns, followed by some separate regions standing partway. -/
theorem normal_form {P : (B.Reg → Prop) → Prop} (sub : ∀ A C, P A → (∀ s, C s → A s) → P C)
    (cl : Closed B P) {n} {p : Position B} (h : Reach P n p) :
    ∃ q, ReachListed P n q ∧ ∃ f : Move B, Loose f ∧ p = fun x => f.act (q x) := by
  induction h with
  | start =>
    refine ⟨id,.start,⟨fun _ => False,fun _ => id,fun h => h.elim,fun h => h.elim,
      fun h => h.elim⟩,fun _ h => h.elim,?_⟩
    funext x
    exact (Move.act_out _ fun _ (h : False) => h.elim).symm
  | step m _ pm le ih =>
    obtain ⟨q,hq,f,lo,rfl⟩ := ih
    have sep : ∀ s t, f.on s → m.on t → t ≠ s → ¬ B.Meet s t :=
      fun s t hs ht ne => open_avoids cl hq.home lo pm le hs ht ne
    have lis : Listed (settled f m sep) := fun s h => h.2.1
    refine ⟨_,.step (settled f m sep) hq (sub _ _ pm ?_) lis (legal_of_home hq.home _),
      unsettled f m sep,fun s h => h.2,?_⟩
    · intro s h
      refine byContradiction fun a => ?_
      have b := h.1.resolve_right a
      refine lo s b ?_
      have := h.2.1
      unfold joined at this
      rwa [if_neg a] at this
    · funext x
      exact act_joined f m sep (q x)

/-- **Stops never help.** In a closed system, if stops at any angle lead to a position with all cuts
in place, then whole turns alone lead to the same position, in no more moves. -/
theorem whole_turns_suffice {P : (B.Reg → Prop) → Prop}
    (sub : ∀ A C, P A → (∀ s, C s → A s) → P C) (cl : Closed B P) {n} {p : Position B}
    (h : Reach P n p) (home : Home p) : ReachListed P n p := by
  obtain ⟨q,hq,f,lo,rfl⟩ := normal_form sub cl h
  have none : ∀ s, ¬ f.on s := by
    intro s hs
    refine lo s hs fun x y ix iy => ?_
    obtain ⟨a,ha⟩ := hq.home.2 x
    obtain ⟨b,hb⟩ := hq.home.2 y
    have h1 := hq.home.1 a b
    have h2 := home.1 a b
    simp only [ha, hb] at h1 h2
    rw [f.act_in hs ix, f.act_in hs iy] at h2
    exact h1.symm.trans h2
  have e : (fun x => f.act (q x)) = q := by
    funext x; exact f.act_out fun s hs => absurd hs (none s)
  rw [e]; exact hq

/-- **Whenever two turns that meet are open together, the cuts inside both are the original
ones.** -/
def CutsStay (B : Body) (P : (B.Reg → Prop) → Prop) : Prop :=
  ∀ n p, Reach P n p → ∀ m m' : Move B, P m.on → P m'.on → Legal m p → Legal m' p →
    ∀ s t, m.on s → m'.on t → s ≠ t → B.Meet s t →
      ∀ x y, B.inside s (p x) → B.inside s (p y) → (B.piece x y ↔ B.piece (p x) (p y))

theorem closed_cuts_stay {P : (B.Reg → Prop) → Prop}
    (sub : ∀ A C, P A → (∀ s, C s → A s) → P C) (cl : Closed B P) : CutsStay B P := by
  intro n p h m m' pm pm' le le' s t hs ht ne meet
  obtain ⟨q,hq,f,lo,rfl⟩ := normal_form sub cl h
  have off : ∀ u, f.on u → ¬ B.Meet u s := by
    intro u hu
    by_cases e : s = u
    · subst e
      exact absurd meet (open_avoids cl hq.home lo pm' le' hu ht (Ne.symm ne))
    · exact open_avoids cl hq.home lo pm le hu hs e
  have back : ∀ x, B.inside s (f.act (q x)) → f.act (q x) = q x := by
    intro x i
    refine f.act_out fun u hu j => ?_
    rw [f.act_in hu j] at i
    exact off u hu ⟨_,B.stays (f.turns hu) j,i⟩
  intro x y ix iy
  simp only [back x ix, back y iy]
  exact hq.home.1 x y

/-- **The condition is exact.** If the system is not closed then one turn from the start already
stops at a place where another turn is open and the cuts have moved. -/
theorem closed_iff_cuts_stay {P : (B.Reg → Prop) → Prop}
    (sub : ∀ A C, P A → (∀ s, C s → A s) → P C) (one : ∀ s, P (fun t => t = s)) :
    Closed B P ↔ CutsStay B P := by
  refine ⟨closed_cuts_stay sub,fun cs s g tg m pm => ?_⟩
  rintro ⟨t,ht,ne,meet⟩ le
  by_cases e : g = id
  · rw [e]; exact fun _ _ _ _ => Iff.rfl
  let a : Move B := ⟨fun t => t = s, fun _ => g, fun h => h ▸ tg, fun _ => e,
    fun h k ne => absurd (h.trans k.symm) ne⟩
  have act : (fun x => a.act (id x)) = single s g := by
    funext x
    by_cases i : B.inside s x
    · simp only [single, if_pos i]; exact a.act_in (s := s) rfl i
    · simp only [single, if_neg i]
      refine a.act_out fun t h => ?_
      have h : t = s := h
      rw [h]; exact i
  have r : Reach P 1 (single s g) := by
    rw [← act]; exact .step a .start (one s) (legal_of_home Home.start a)
  have side : ∀ x, B.inside s (single s g x) ↔ B.inside s x := by
    intro x
    by_cases i : B.inside s x
    · simp only [single, if_pos i]; exact ⟨fun _ => i,fun _ => B.stays tg i⟩
    · simp only [single, if_neg i]
  have la : Legal a (single s g) := by
    intro x y h
    refine a.motion_congr fun t h' => ?_
    have h' : t = s := h'
    rw [h', side, side]; exact same_side h
  intro x y ix iy
  have := cs 1 _ r a m (one s) pm la le s t rfl ht (Ne.symm ne) meet x y
    ((side x).2 ix) ((side y).2 iy)
  simpa only [single, if_pos ix, if_pos iy] using this

end WholeTurnAxes

namespace WholeTurnAxes
open Classical

/-! ## A ball with the six face cuts of a cube -/

/-- The signs used for numbers. -/
class Signs (R : Type) extends Add R, Mul R, Neg R, LT R where
  zero : R
  one : R
instance {R : Type} [Signs R] : OfNat R 0 := ⟨Signs.zero⟩
instance {R : Type} [Signs R] : OfNat R 1 := ⟨Signs.one⟩

/-- Numbers: an ordered commutative ring, with every pair of numbers comparable. The real numbers
are the case to think of. -/
class Num (R : Type) extends Signs R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  neg_add : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  irrefl : ∀ a : R, ¬ a < a
  trans : ∀ {a b c : R}, a < b → b < c → a < c
  total : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt : ∀ {a b : R} (c : R), a < b → c + a < c + b
  mul_pos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a * b
  one_pos : (0 : R) < 1

namespace Num
variable {R : Type} [Num R]

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg (a : R) : a + -a = 0 := by rw [add_comm, neg_add]
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have := congrArg (fun z => -a + z) h
  simpa only [← add_assoc, neg_add, zero_add] using this
theorem mul_zero (a : R) : a * 0 = 0 := by
  apply cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply cancel (a := a); rw [h, add_neg]
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply neg_unique; rw [← add_mul, add_neg, zero_mul]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : R) : - -a = a := (neg_unique (neg_add a)).symm
theorem neg_zero : -(0 : R) = 0 := (neg_unique (zero_add 0)).symm
theorem neg_add_rev (a b : R) : -(a + b) = -a + -b := by
  symm; apply neg_unique
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]
theorem neg_cancel (a b : R) : a + (-a + b) = b := by rw [← add_assoc, add_neg, zero_add]
theorem neg_cancel' (a b : R) : -a + (a + b) = b := by rw [← add_assoc, neg_add, zero_add]

theorem neg_lt {a b : R} (h : a < b) : -b < -a := by
  have l : -a + -b + a = -b := by rw [add_comm (-a), add_assoc, neg_add, add_zero]
  have r : -a + -b + b = -a := by rw [add_assoc, neg_add, add_zero]
  have := add_lt (-a + -b) h
  rwa [l, r] at this
theorem lt_neg {a b : R} : a < -b ↔ b < -a :=
  ⟨fun h => by simpa [neg_neg] using neg_lt h, fun h => by simpa [neg_neg] using neg_lt h⟩
theorem neg_lt' {a b : R} : -a < b ↔ -b < a :=
  ⟨fun h => by simpa [neg_neg] using neg_lt h, fun h => by simpa [neg_neg] using neg_lt h⟩
theorem add_lt_right {a b : R} (c : R) (h : a < b) : a + c < b + c := by
  rw [add_comm a, add_comm b]; exact add_lt c h
theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt a hb; rw [add_zero] at this; exact trans ha this
theorem lt_add {a b : R} (h : 0 < b) : a < a + b := by
  have := add_lt a h; rwa [add_zero] at this
theorem pos_of_lt {a b : R} (h : a < b) : 0 < b + -a := by
  have := add_lt (-a) h; rwa [neg_add, add_comm] at this
theorem lt_of_pos {a b : R} (h : 0 < b + -a) : a < b := by
  have := add_lt a h; rwa [add_zero, add_comm b, neg_cancel] at this
theorem mul_lt {a b c : R} (h : 0 < c) (l : a < b) : c * a < c * b := by
  apply lt_of_pos
  have := mul_pos h (pos_of_lt l)
  rwa [mul_add, mul_neg] at this
theorem asymm {a b : R} (h : a < b) : ¬ b < a := fun k => irrefl a (trans h k)
theorem neg_pos {a : R} (h : a < 0) : 0 < -a := by simpa [neg_zero] using neg_lt h
theorem neg_of_pos {a : R} (h : 0 < a) : -a < 0 := by simpa [neg_zero] using neg_lt h

theorem eq_zero_of_mul {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases total a 0 with p | p | p
  · rcases total b 0 with q | q | q
    · have := mul_pos (neg_pos p) (neg_pos q)
      rw [neg_mul, mul_neg, neg_neg, h] at this; exact absurd this (irrefl 0)
    · exact .inr q
    · have := mul_pos (neg_pos p) q
      rw [neg_mul, h, neg_zero] at this; exact absurd this (irrefl 0)
  · exact .inl p
  · rcases total b 0 with q | q | q
    · have := mul_pos p (neg_pos q)
      rw [mul_neg, h, neg_zero] at this; exact absurd this (irrefl 0)
    · exact .inr q
    · have := mul_pos p q
      rw [h] at this; exact absurd this (irrefl 0)

theorem sq_pos {a : R} (h : a ≠ 0) : 0 < a * a := by
  rcases total a 0 with p | p | p
  · have := mul_pos (neg_pos p) (neg_pos p); rwa [neg_mul, mul_neg, neg_neg] at this
  · exact absurd p h
  · exact mul_pos p p

/-- If a square is at most one then the number lies between minus one and one. -/
theorem small {a b : R} (h : a * a + b * b = 1) (hb : b ≠ 0) : a < 1 ∧ -1 < a := by
  have s := sq_pos hb
  constructor
  · rcases total a 1 with p | p | p
    · exact p
    · rw [p, one_mul] at h
      have : b * b = 0 := cancel (a := 1) (by rw [h, add_zero])
      rw [this] at s; exact absurd s (irrefl 0)
    · have q : (1 : R) < a * a := by
        have := mul_lt (trans one_pos p) p; rw [mul_one] at this; exact trans p this
      have := trans q (lt_add (a := a * a) s)
      rw [h] at this; exact absurd this (irrefl 1)
  · rcases total (-1) a with p | p | p
    · exact p
    · rw [← p, neg_mul, mul_neg, neg_neg, one_mul] at h
      have : b * b = 0 := cancel (a := 1) (by rw [h, add_zero])
      rw [this] at s; exact absurd s (irrefl 0)
    · have p' : (1 : R) < -a := lt_neg.1 p
      have q : (1 : R) < a * a := by
        have := mul_lt (trans one_pos p') p'
        rw [mul_one, neg_mul, mul_neg, neg_neg] at this; exact trans p' this
      have := trans q (lt_add (a := a * a) s)
      rw [h] at this; exact absurd this (irrefl 1)

theorem min_pos {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ d : R, 0 < d ∧ ¬ a < d ∧ ¬ b < d := by
  rcases total a b with p | p | p
  · exact ⟨a,ha,irrefl a,asymm p⟩
  · exact ⟨a,ha,irrefl a,p ▸ irrefl a⟩
  · exact ⟨b,hb,asymm p,irrefl b⟩

theorem le_trans {a b c : R} (h : ¬ b < a) (k : ¬ c < b) : ¬ c < a := by
  intro l
  rcases total a b with p | p | p
  · exact k (trans l p)
  · exact k (p ▸ l)
  · exact h p
theorem not_lt_of_lt {a b : R} (h : a < b) : ¬ b < a := asymm h

/-- `a * m ≤ a` when `0 < a` and `m ≤ 1`. -/
theorem shrink {a m : R} (ha : 0 < a) (hm : ¬ 1 < m) : ¬ a < a * m := by
  rcases total m 1 with p | p | p
  · have := mul_lt ha p; rw [mul_one] at this; exact asymm this
  · rw [p, mul_one]; exact irrefl a
  · exact absurd p hm
theorem mul_le {a b c : R} (hc : 0 < c) (h : ¬ b < a) : ¬ c * b < c * a := by
  rcases total a b with p | p | p
  · exact asymm (mul_lt hc p)
  · rw [p]; exact irrefl _
  · exact absurd p h

/-- A factor below one leaves room to grow. -/
theorem room {h u : R} (hh : 0 < h) (hu : u < 1) :
    ∃ d : R, 0 < d ∧ ∀ e : R, 0 < e → ¬ d < e → (h + e) * u < h := by
  rcases total u 0 with p | p | _
  · refine ⟨1,one_pos,fun e he _ => ?_⟩
    have := mul_lt (add_pos hh he) p
    rw [mul_zero] at this; exact trans this hh
  · refine ⟨1,one_pos,fun e _ _ => ?_⟩
    rw [p, mul_zero]; exact hh
  · refine ⟨h + -(h*u),pos_of_lt (by have := mul_lt hh hu; rwa [mul_one] at this),
      fun e he le => ?_⟩
    have a : e * u < e := by have := mul_lt he hu; rwa [mul_one] at this
    have b : e * u < h + -(h*u) := by
      rcases total e (h + -(h*u)) with q | q | q
      · exact trans a q
      · rw [q] at a; rw [q]; exact a
      · exact absurd q le
    have c := add_lt (h*u) b
    rwa [add_left_comm, add_neg, add_zero, ← add_mul] at c
end Num

open Num

/-- The sizes of the ball puzzle. The cuts are at distance `h` from the middle and `r` is the square
of the radius. The number `e` only says that `r` is larger than `2 h h`, so neighboring cuts cross
inside the ball. -/
structure Ball (R : Type) [Num R] where
  h : R
  e : R
  r : R
  hpos : 0 < h
  epos : 0 < e
  big : ¬ r < (h+e)*(h+e) + (h+e)*(h+e)

section Cube
variable {R : Type} [Num R]

def len (v : Fin 3 → R) : R := v 0 * v 0 + (v 1 * v 1 + v 2 * v 2)

/-- Turn about axis `i` by the angle with cosine `c` and sine `s`. -/
def rot (i : Fin 3) (c s : R) (v : Fin 3 → R) : Fin 3 → R := fun j =>
  if j = i then v i
  else if j = i+1 then c * v (i+1) + -(s * v (i+2)) else s * v (i+1) + c * v (i+2)

def flip (b : Bool) (a : R) : R := if b then a else -a

theorem len_eq (i : Fin 3) (v : Fin 3 → R) :
    len v = v i * v i + (v (i+1) * v (i+1) + v (i+2) * v (i+2)) := by
  match i with
  | 0 => rfl
  | 1 => show _ = v 1 * v 1 + (v 2 * v 2 + v 0 * v 0)
         unfold len; rw [add_comm, add_assoc]
  | 2 => show _ = v 2 * v 2 + (v 0 * v 0 + v 1 * v 1)
         unfold len; rw [add_comm (v 2 * v 2), add_assoc]

theorem ne1 (i : Fin 3) : i + 1 ≠ i := by revert i; decide
theorem ne2 (i : Fin 3) : i + 2 ≠ i := by revert i; decide
theorem ne3 (i : Fin 3) : i + 2 ≠ i + 1 := by revert i; decide
theorem three (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by revert i j; decide

theorem rot0 (i : Fin 3) (c s : R) (v) : rot i c s v i = v i := by simp [rot]
theorem rot1 (i : Fin 3) (c s : R) (v) :
    rot i c s v (i+1) = c * v (i+1) + -(s * v (i+2)) := by simp [rot, ne1]
theorem rot2 (i : Fin 3) (c s : R) (v) :
    rot i c s v (i+2) = s * v (i+1) + c * v (i+2) := by simp [rot, ne2, ne3]

theorem rot_rot (i : Fin 3) (c s c' s' : R) (v) :
    rot i c s (rot i c' s' v) = rot i (c*c' + -(s*s')) (s*c' + c*s') v := by
  funext j
  rcases three i j with q | q | q <;> subst q
  · simp only [rot0]
  · simp only [rot1, rot2, mul_add, add_mul, neg_mul, mul_neg, neg_add_rev, mul_assoc, add_assoc]
    simp only [add_assoc, add_left_comm, add_comm]
  · simp only [rot1, rot2, mul_add, add_mul, neg_mul, mul_neg, neg_add_rev, mul_assoc, add_assoc]
    simp only [add_assoc, add_left_comm, add_comm]

theorem rot_one (i : Fin 3) (v : Fin 3 → R) : rot i 1 0 v = v := by
  funext j
  rcases three i j with q | q | q <;> subst q
  · simp only [rot0]
  · simp only [rot1, one_mul, zero_mul, neg_zero, add_zero]
  · simp only [rot2, one_mul, zero_mul, zero_add]

theorem rot_back (i : Fin 3) {c s : R} (u : c*c + s*s = 1) (v) :
    rot i c (-s) (rot i c s v) = v := by
  rw [rot_rot]
  have a : c*c + -(-s*s) = 1 := by rw [neg_mul, neg_neg, u]
  have b : -s*c + c*s = 0 := by rw [neg_mul, mul_comm c s, neg_add]
  rw [a, b, rot_one]
theorem rot_forth (i : Fin 3) {c s : R} (u : c*c + s*s = 1) (v) :
    rot i c s (rot i c (-s) v) = v := by
  have := rot_back i (c := c) (s := -s) (by rw [neg_mul, mul_neg, neg_neg, u]) v
  rwa [neg_neg] at this

theorem unit_mul {c s c' s' : R} (u : c*c + s*s = 1) (u' : c'*c' + s'*s' = 1) :
    (c*c' + -(s*s'))*(c*c' + -(s*s')) + (s*c' + c*s')*(s*c' + c*s') = 1 := by
  have : (c*c + s*s)*(c'*c' + s'*s') = 1 := by rw [u, u', one_mul]
  rw [← this]
  simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add_rev]
  have e1 : c*c'*(s*s') = s*c'*(c*s') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e2 : s*s'*(c*c') = s*c'*(c*s') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e3 : c*s'*(s*c') = s*c'*(c*s') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e4 : c*c'*(c*c') = c*c*(c'*c') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e5 : s*s'*(s*s') = s*s*(s'*s') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e6 : s*c'*(s*c') = s*s*(c'*c') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e7 : c*s'*(c*s') = c*c*(s'*s') := by simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [e1, e2, e3, e4, e5, e6, e7]
  generalize s*c'*(c*s') = z
  generalize c*c*(c'*c') = A
  generalize s*s*(s'*s') = D
  generalize s*s*(c'*c') = C
  generalize c*c*(s'*s') = E
  have f : ∀ w : R, -z + (z + w) = w := neg_cancel' z
  calc A + -z + (-z + D) + (C + z + (z + E))
      = A + (-z + (z + (-z + (z + (D + (C + E)))))) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = A + (D + (C + E)) := by rw [f, f]
    _ = _ := by simp only [add_assoc, add_left_comm, add_comm]

theorem len_rot (i : Fin 3) {c s : R} (u : c*c + s*s = 1) (v) : len (rot i c s v) = len v := by
  rw [len_eq i, len_eq i v, rot0, rot1, rot2]
  congr 1
  generalize v (i+1) = y
  generalize v (i+2) = z
  have e : ∀ w : R, w = (c*c + s*s) * w := fun w => by rw [u, one_mul]
  rw [e (y*y + z*z)]
  simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add_rev]
  have e1 : c*y*(s*z) = s*y*(c*z) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e2 : s*z*(c*y) = s*y*(c*z) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e3 : c*z*(s*y) = s*y*(c*z) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e4 : c*y*(c*y) = c*c*(y*y) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e5 : s*z*(s*z) = s*s*(z*z) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e6 : s*y*(s*y) = s*s*(y*y) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have e7 : c*z*(c*z) = c*c*(z*z) := by simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [e1, e2, e3, e4, e5, e6, e7]
  generalize s*y*(c*z) = w
  generalize c*c*(y*y) = A
  generalize s*s*(z*z) = D
  generalize s*s*(y*y) = C
  generalize c*c*(z*z) = E
  have f : ∀ x : R, -w + (w + x) = x := neg_cancel' w
  calc A + -w + (-w + D) + (C + w + (w + E))
      = A + (-w + (w + (-w + (w + (D + (C + E)))))) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = A + (D + (C + E)) := by rw [f, f]
    _ = _ := by simp only [add_assoc, add_left_comm, add_comm]

/-- The points of the ball. -/
abbrev Ball.Point (S : Ball R) := {v : Fin 3 → R // ¬ S.r < len v}

/-- The region beyond one of the six cuts. The axis is `t.1` and `t.2` says which end of it. -/
def Ball.beyond (S : Ball R) (t : Fin 3 × Bool) (x : S.Point) : Prop := S.h < flip t.2 (x.1 t.1)

/-- The point lies on none of the six cuts. -/
def Ball.clear (S : Ball R) (x : S.Point) : Prop := ∀ t : Fin 3 × Bool, flip t.2 (x.1 t.1) ≠ S.h

def Ball.spin (S : Ball R) (i : Fin 3) (c s : R) (u : c*c + s*s = 1) (x : S.Point) : S.Point :=
  ⟨rot i c s x.1, by rw [len_rot i u]; exact x.2⟩

/-- **A ball with the six face cuts of a cube.** Two points off the cuts are in one piece when they
lie on the same side of every cut. A point on a cut is a crumb of its own, so it never blocks a
turn. Each of the six caps can turn about its axis by every angle. -/
def Ball.cube (S : Ball R) : Body where
  Pt := S.Point
  Reg := Fin 3 × Bool
  inside := S.beyond
  piece x y := x = y ∨ (S.clear x ∧ S.clear y ∧ ∀ t, S.beyond t x ↔ S.beyond t y)
  turn t g := ∃ c s, ∃ u : c*c + s*s = 1, g = S.spin t.1 c s u
  refl _ := .inl rfl
  symm := by
    rintro x y (h | ⟨a,b,h⟩)
    · exact .inl h.symm
    · exact .inr ⟨b,a,fun t => (h t).symm⟩
  trans := by
    rintro x y z (rfl | ⟨a,b,h⟩) k
    · exact k
    · rcases k with rfl | ⟨_,c,k⟩
      · exact .inr ⟨a,b,h⟩
      · exact .inr ⟨a,c,fun t => (h t).trans (k t)⟩
  whole := by
    rintro s x y (rfl | ⟨_,_,h⟩) i
    · exact i
    · exact (h _).1 i
  comp := by
    rintro t g f ⟨c,s,u,rfl⟩ ⟨c',s',u',rfl⟩
    exact ⟨_,_,unit_mul u u',funext fun x => Subtype.ext (rot_rot _ _ _ _ _ _)⟩
  stays := by
    rintro t g x ⟨c,s,u,rfl⟩ h
    show S.h < flip _ (rot _ _ _ _ _)
    rw [rot0]; exact h
  onto := by
    rintro t g y ⟨c,s,u,rfl⟩ h
    have u' : c*c + -s * -s = 1 := by rw [neg_mul, mul_neg, neg_neg, u]
    refine ⟨S.spin t.1 c (-s) u' y,?_,Subtype.ext (rot_forth _ u _)⟩
    show S.h < flip _ (rot _ _ _ _ _)
    rw [rot0]; exact h

theorem flip_flip (b : Bool) (a : R) : flip b (flip b a) = a := by
  cases b <;> simp [flip, neg_neg]
theorem flip_sq (b : Bool) (a : R) : flip b a * flip b a = a * a := by
  cases b <;> simp [flip, neg_mul, mul_neg, neg_neg]
theorem flip_other {h a : R} (b b' : Bool) (ha : h < a) (hh : 0 < h) (k : b' ≠ b) :
    ¬ h < flip b' (flip b a) := by
  have n : -a < h := trans (neg_of_pos (trans hh ha)) hh
  cases b <;> cases b' <;> simp_all [flip, neg_neg] <;> exact asymm n

/-- The point with given entries along axis `i` and the next two axes. -/
def entry (i : Fin 3) (a b d : R) : Fin 3 → R := fun j => if j = i then a else if j = i+1 then b else d
omit [Num R] in
theorem entry0 (i : Fin 3) (a b d : R) : entry i a b d i = a := by simp [entry]
omit [Num R] in
theorem entry1 (i : Fin 3) (a b d : R) : entry i a b d (i+1) = b := by simp [entry, ne1]
omit [Num R] in
theorem entry2 (i : Fin 3) (a b d : R) : entry i a b d (i+2) = d := by simp [entry, ne2, ne3]

theorem Ball.cross (S : Ball R) {k : R} (kpos : 0 < k) (kle : ¬ S.h + S.e < k) :
    ¬ S.r < (S.h+S.e)*(S.h+S.e) + k*k := by
  have H := add_pos S.hpos S.epos
  refine le_trans ?_ S.big
  have a : ¬ (S.h+S.e)*(S.h+S.e) < k*k :=
    le_trans (by have := mul_le kpos kle; rwa [mul_comm k (S.h+S.e)] at this) (mul_le H kle)
  rcases total (k*k) ((S.h+S.e)*(S.h+S.e)) with q | q | q
  · exact asymm (add_lt _ q)
  · rw [q]; exact irrefl _
  · exact absurd q a

/-- Caps about different axes share a point. -/
theorem Ball.meet (S : Ball R) {s t : Fin 3 × Bool} (n : t.1 ≠ s.1) : S.cube.Meet s t := by
  have H := add_pos S.hpos S.epos
  have L : S.h < S.h + S.e := lt_add S.epos
  have big := S.cross H (irrefl _)
  rcases three s.1 t.1 with q | q | q
  · exact absurd q n
  · refine ⟨⟨entry s.1 (flip s.2 (S.h+S.e)) (flip t.2 (S.h+S.e)) 0,?_⟩,?_,?_⟩
    · rw [len_eq s.1, entry0, entry1, entry2, flip_sq, flip_sq, mul_zero, add_zero]; exact big
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · show S.h < flip _ (entry _ _ _ _ _); rw [q, entry1, flip_flip]; exact L
  · refine ⟨⟨entry s.1 (flip s.2 (S.h+S.e)) 0 (flip t.2 (S.h+S.e)),?_⟩,?_,?_⟩
    · rw [len_eq s.1, entry0, entry1, entry2, flip_sq, flip_sq, mul_zero, zero_add]; exact big
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · show S.h < flip _ (entry _ _ _ _ _); rw [q, entry2, flip_flip]; exact L

/-- Opposite caps share no point. -/
theorem Ball.opposite (S : Ball R) {s t : Fin 3 × Bool} (e : t.1 = s.1) (n : t ≠ s) :
    ¬ S.cube.Meet s t := by
  rintro ⟨x,a,b⟩
  have a : S.h < flip s.2 (x.1 s.1) := a
  have b : S.h < flip t.2 (x.1 t.1) := b
  rw [e] at b
  have k : t.2 ≠ s.2 := fun k => n (Prod.ext e k)
  have := flip_other s.2 t.2 a S.hpos k
  rw [flip_flip] at this
  exact this b

/-- **A turn that is not a quarter turn cuts the middle piece of the face.** One piece of the cap
`s` has a point that lands beyond the cut `t` and a point that lands beyond no cut of that axis. -/
theorem Ball.split (S : Ball R) {c s : R} (u : c*c + s*s = 1) (hc : c ≠ 0) (hs : s ≠ 0)
    (a t : Fin 3 × Bool) (n : t.1 ≠ a.1) :
    ∃ x y : S.Point, S.beyond a x ∧ S.beyond a y ∧ S.cube.piece x y ∧
      S.beyond t (S.spin a.1 c s u x) ∧ ∀ b, ¬ S.beyond (t.1,b) (S.spin a.1 c s u y) := by
  have H := add_pos S.hpos S.epos
  have L : S.h < S.h + S.e := lt_add S.epos
  have u' : s*s + c*c = 1 := by rw [add_comm]; exact u
  have c1 := small u hs
  have s1 := small u' hc
  have neg1 : ∀ {w : R}, -1 < w → -w < 1 := fun h => by have := neg_lt h; rwa [neg_neg] at this
  obtain ⟨d1,p1,q1⟩ := room S.hpos c1.1
  obtain ⟨d2,p2,q2⟩ := room S.hpos (neg1 c1.2)
  obtain ⟨d3,p3,q3⟩ := room S.hpos s1.1
  obtain ⟨d4,p4,q4⟩ := room S.hpos (neg1 s1.2)
  obtain ⟨d5,p5,l1,l2⟩ := min_pos p1 p2
  obtain ⟨d6,p6,l3,l4⟩ := min_pos p3 p4
  obtain ⟨d7,p7,l5,l6⟩ := min_pos p5 p6
  obtain ⟨d,p,l7,l8⟩ := min_pos p7 S.epos
  have l57 := le_trans l7 l5
  have l67 := le_trans l7 l6
  -- the two points, at distance `k` from the axis
  have flat : ∀ k, (k * c < S.h ∧ k * -c < S.h ∧ k * s < S.h ∧ k * -s < S.h) →
      ∀ b b' : Bool, flip b (flip b' (k*c)) < S.h ∧ flip b (flip b' (k*s)) < S.h ∧
        flip b (flip b' (-(k*s))) < S.h := by
    rintro k ⟨h1,h2,h3,h4⟩ b b'
    rw [mul_neg] at h2 h4
    cases b <;> cases b' <;> simp only [flip, neg_neg, if_true, Bool.false_eq_true, if_false] <;>
      exact ⟨by assumption,by assumption,by assumption⟩
  have f1 : ∀ w : R, w < 1 → S.h * w < S.h := fun w hw => by
    have := mul_lt S.hpos hw; rwa [mul_one] at this
  have flat1 := flat S.h ⟨f1 _ c1.1,f1 _ (neg1 c1.2),f1 _ s1.1,f1 _ (neg1 s1.2)⟩
  have flat2 := flat (S.h+d) ⟨q1 d p (le_trans l57 l1),q2 d p (le_trans l57 l2),
    q3 d p (le_trans l67 l3),q4 d p (le_trans l67 l4)⟩
  have kpos : 0 < S.h + d := add_pos S.hpos p
  have kle : ¬ S.h + S.e < S.h + d := by
    intro h; have := add_lt (-S.h) h; rw [neg_cancel', neg_cancel'] at this; exact l8 this
  have big1 := S.cross S.hpos (asymm L)
  have big2 := S.cross kpos kle
  have sq : ∀ k : R, k*c*(k*c) + k*s*(k*s) = k*k := by
    intro k
    have e : k*k = k*k*(c*c + s*s) := by rw [u, mul_one]
    rw [e, mul_add]
    congr 1 <;> simp only [mul_assoc, mul_left_comm, mul_comm]
  have sum : ∀ k : R, c*(k*c) + s*(k*s) = k := by
    intro k
    have e : c*(k*c) + s*(k*s) = k*(c*c + s*s) := by
      rw [mul_add]; congr 1 <;> simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [e, u, mul_one]
  have low : ∀ b, ¬ S.h < flip b (flip t.2 S.h) := by
    intro b
    have n : -S.h < S.h := trans (neg_of_pos S.hpos) S.hpos
    cases b <;> cases t.2 <;>
      simp only [flip, neg_neg, if_true, Bool.false_eq_true, if_false] <;> first
      | exact irrefl _
      | exact asymm n
  have high : S.h < flip t.2 (flip t.2 (S.h+d)) := by rw [flip_flip]; exact lt_add p
  have top : ∀ b, flip b (flip a.2 (S.h+S.e)) ≠ S.h := by
    intro b h
    by_cases k : b = a.2
    · rw [k, flip_flip] at h; rw [h] at L; exact irrefl _ L
    · have lo : -(S.h+S.e) < S.h := trans (neg_of_pos H) S.hpos
      have H' := L
      revert k h
      cases b <;> cases a.2 <;>
        simp only [flip, neg_neg, if_true, Bool.false_eq_true, if_false] <;> intro h k
      · exact k trivial
      · rw [h] at lo; exact irrefl _ lo
      · rw [h] at lo; exact irrefl _ lo
      · exact k trivial
  have apart : ∀ {a b : R}, a < b → a ≠ b := fun h e => irrefl _ (e ▸ h)
  rcases three a.1 t.1 with q | q | q
  · exact absurd q n
  · -- entries `k c` and `- k s`
    have L' : ∀ k, ¬ S.r < (S.h+S.e)*(S.h+S.e) + k*k → ¬ S.r < len (entry a.1
        (flip a.2 (S.h+S.e)) (flip t.2 (k*c)) (flip t.2 (-(k*s)))) := by
      intro k hk
      rw [len_eq a.1, entry0, entry1, entry2, flip_sq, flip_sq, flip_sq, neg_mul, mul_neg, neg_neg,
        sq k]
      exact hk
    have R' : ∀ k, rot a.1 c s (entry a.1 (flip a.2 (S.h+S.e)) (flip t.2 (k*c))
        (flip t.2 (-(k*s)))) t.1 = flip t.2 k := by
      intro k
      rw [q, rot1, entry1, entry2]
      cases t.2
      · simp only [flip, Bool.false_eq_true, if_false, mul_neg, neg_neg]
        rw [← neg_add_rev, sum]
      · simp only [flip, if_true, mul_neg, neg_neg]; exact sum k
    refine ⟨⟨_,L' _ big2⟩,⟨_,L' _ big1⟩,?_,?_,?_,?_,?_⟩
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · refine .inr ⟨?_,?_,?_⟩
      · intro z
        show flip _ (entry _ _ _ _ _) ≠ _
        rcases three a.1 z.1 with w | w | w <;> rw [w]
        · rw [entry0]; exact top _
        · rw [entry1]; exact apart (flat2 _ _).1
        · rw [entry2]; exact apart (flat2 _ _).2.2
      · intro z
        show flip _ (entry _ _ _ _ _) ≠ _
        rcases three a.1 z.1 with w | w | w <;> rw [w]
        · rw [entry0]; exact top _
        · rw [entry1]; exact apart (flat1 _ _).1
        · rw [entry2]; exact apart (flat1 _ _).2.2
      intro z
      show S.h < flip _ (entry _ _ _ _ _) ↔ S.h < flip _ (entry _ _ _ _ _)
      rcases three a.1 z.1 with w | w | w <;> rw [w]
      · rw [entry0, entry0]
      · rw [entry1, entry1]
        exact ⟨fun h => absurd h (asymm (flat2 _ _).1),fun h => absurd h (asymm (flat1 _ _).1)⟩
      · rw [entry2, entry2]
        exact ⟨fun h => absurd h (asymm (flat2 _ _).2.2),
          fun h => absurd h (asymm (flat1 _ _).2.2)⟩
    · show S.h < flip _ (rot _ _ _ _ _); rw [R']; exact high
    · intro b
      show ¬ S.h < flip _ (rot _ _ _ _ _); rw [R']; exact low b
  · -- entries `k s` and `k c`
    have L' : ∀ k, ¬ S.r < (S.h+S.e)*(S.h+S.e) + k*k → ¬ S.r < len (entry a.1
        (flip a.2 (S.h+S.e)) (flip t.2 (k*s)) (flip t.2 (k*c))) := by
      intro k hk
      rw [len_eq a.1, entry0, entry1, entry2, flip_sq, flip_sq, flip_sq, add_comm (k*s*(k*s)), sq k]
      exact hk
    have R' : ∀ k, rot a.1 c s (entry a.1 (flip a.2 (S.h+S.e)) (flip t.2 (k*s))
        (flip t.2 (k*c))) t.1 = flip t.2 k := by
      intro k
      rw [q, rot2, entry1, entry2, add_comm]
      cases t.2
      · simp only [flip, Bool.false_eq_true, if_false, mul_neg]
        rw [← neg_add_rev, sum]
      · simp only [flip, if_true]; exact sum k
    refine ⟨⟨_,L' _ big2⟩,⟨_,L' _ big1⟩,?_,?_,?_,?_,?_⟩
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · show S.h < flip _ (entry _ _ _ _ _); rw [entry0, flip_flip]; exact L
    · refine .inr ⟨?_,?_,?_⟩
      · intro z
        show flip _ (entry _ _ _ _ _) ≠ _
        rcases three a.1 z.1 with w | w | w <;> rw [w]
        · rw [entry0]; exact top _
        · rw [entry1]; exact apart (flat2 _ _).2.1
        · rw [entry2]; exact apart (flat2 _ _).1
      · intro z
        show flip _ (entry _ _ _ _ _) ≠ _
        rcases three a.1 z.1 with w | w | w <;> rw [w]
        · rw [entry0]; exact top _
        · rw [entry1]; exact apart (flat1 _ _).2.1
        · rw [entry2]; exact apart (flat1 _ _).1
      intro z
      show S.h < flip _ (entry _ _ _ _ _) ↔ S.h < flip _ (entry _ _ _ _ _)
      rcases three a.1 z.1 with w | w | w <;> rw [w]
      · rw [entry0, entry0]
      · rw [entry1, entry1]
        exact ⟨fun h => absurd h (asymm (flat2 _ _).2.1),
          fun h => absurd h (asymm (flat1 _ _).2.1)⟩
      · rw [entry2, entry2]
        exact ⟨fun h => absurd h (asymm (flat2 _ _).1),fun h => absurd h (asymm (flat1 _ _).1)⟩
    · show S.h < flip _ (rot _ _ _ _ _); rw [R']; exact high
    · intro b
      show ¬ S.h < flip _ (rot _ _ _ _ _); rw [R']; exact low b

/-- The angle is a whole number of quarter turns. -/
def Quarter (c s : R) : Prop := (c = 0 ∧ (s = 1 ∨ s = -1)) ∨ (s = 0 ∧ (c = 1 ∨ c = -1))

theorem unit_sq {a : R} (h : a*a = 1) : a = 1 ∨ a = -1 := by
  have : (a + -1) * (a + 1) = 0 := by
    simp only [mul_add, add_mul, neg_mul, one_mul, mul_one, h]
    rw [add_assoc, neg_cancel', add_neg]
  rcases eq_zero_of_mul this with e | e
  · left; rw [add_comm] at e; have := neg_unique e; rwa [neg_neg] at this
  · right; rw [add_comm] at e; exact neg_unique e

theorem quarter_of {c s : R} (u : c*c + s*s = 1) (h : c = 0 ∨ s = 0) : Quarter c s := by
  rcases h with h | h
  · exact .inl ⟨h,unit_sq (by rwa [h, mul_zero, zero_add] at u)⟩
  · exact .inr ⟨h,unit_sq (by rwa [h, mul_zero, add_zero] at u)⟩

/-- A quarter turn carries the six cuts to the six cuts. -/
theorem quarter_cuts (S : Ball R) {c s : R} (u : c*c + s*s = 1) (k : Quarter c s) (i : Fin 3)
    (t : Fin 3 × Bool) : ∃ t' : Fin 3 × Bool, ∀ x : S.Point,
      flip t.2 ((S.spin i c s u x).1 t.1) = flip t'.2 (x.1 t'.1) := by
  have tt : ∀ b : Bool, ∀ w : R, flip (!b) w = flip b (-w) := by
    intro b w; cases b <;> simp [flip, neg_neg]
  obtain ⟨j,b⟩ := t
  rcases three i j with q | q | q <;> subst q
  · exact ⟨(j,b), fun x => by
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot0]⟩
  · rcases k with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
    · refine ⟨(i+2,!b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot1, zero_mul, zero_add, one_mul, tt]
    · refine ⟨(i+2,b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot1, zero_mul, zero_add, neg_mul, one_mul, neg_neg]
    · refine ⟨(i+1,b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot1, zero_mul, one_mul, neg_zero, add_zero]
    · refine ⟨(i+1,!b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot1, zero_mul, neg_mul, one_mul, neg_zero, add_zero, tt]
  · rcases k with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
    · refine ⟨(i+1,b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot2, zero_mul, one_mul, add_zero]
    · refine ⟨(i+1,!b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot2, zero_mul, neg_mul, one_mul, add_zero, tt]
    · refine ⟨(i+2,b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot2, zero_mul, one_mul, zero_add]
    · refine ⟨(i+2,!b),fun x => ?_⟩
      show flip _ (rot _ _ _ _ _) = flip _ _
      rw [rot2, zero_mul, neg_mul, one_mul, zero_add, tt]

theorem quarter_keeps (S : Ball R) {c s : R} (u : c*c + s*s = 1) (k : Quarter c s)
    (a : Fin 3 × Bool) : Keeps S.cube a (S.spin a.1 c s u) := by
  have u' : c*c + -s * -s = 1 := by rw [neg_mul, mul_neg, neg_neg, u]
  have k' : Quarter c (-s) := by
    rcases k with ⟨e,h | h⟩ | ⟨e,h⟩
    · exact .inl ⟨e,.inr (by rw [h])⟩
    · exact .inl ⟨e,.inl (by rw [h, neg_neg])⟩
    · exact .inr ⟨by rw [e, neg_zero],h⟩
  have go : ∀ {c s : R} (u : c*c + s*s = 1), Quarter c s → ∀ x y,
      S.cube.piece x y → S.cube.piece (S.spin a.1 c s u x) (S.spin a.1 c s u y) := by
    rintro c s u k x y (rfl | ⟨cx,cy,h⟩)
    · exact .inl rfl
    · refine .inr ⟨?_,?_,?_⟩ <;> intro t <;> obtain ⟨t',e⟩ := quarter_cuts S u k a.1 t
      · rw [e]; exact cx t'
      · rw [e]; exact cy t'
      · unfold Ball.beyond; rw [e, e]; exact h t'
  intro x y _ _
  refine ⟨go u k x y,fun h => ?_⟩
  have back : ∀ z, S.spin a.1 c (-s) u' (S.spin a.1 c s u z) = z :=
    fun z => Subtype.ext (rot_back _ u _)
  have := go u' k' _ _ h
  rwa [back, back] at this

/-- **The face cuts of a cube are closed.** If a cap is turned by any angle at all and a cap about
another axis can then turn, the angle was a whole number of quarter turns. -/
theorem cube_closed (S : Ball R) : Closed S.cube (fun _ => True) := by
  rintro a g ⟨c,s,u,rfl⟩ m _ ⟨t,ht,ne,meet⟩ le
  refine quarter_keeps S u (quarter_of u ?_) a
  by_cases hc : c = 0
  · exact .inl hc
  by_cases hs : s = 0
  · exact .inr hs
  exfalso
  have ax : t.1 ≠ a.1 := fun e => S.opposite e ne meet
  obtain ⟨x,y,ix,iy,pc,far,near⟩ := S.split u hc hs a t ax
  have h := le x y pc
  have ix : S.cube.inside a x := ix
  have iy : S.cube.inside a y := iy
  simp only [single, if_pos ix, if_pos iy] at h
  rw [m.motion_in ht far, m.motion_out] at h
  · exact m.real ht h
  · intro z hz k
    by_cases e : z.1 = t.1
    · exact near z.2 (by rw [← e]; exact k)
    · exact m.apart ht hz (fun q => e (by rw [q])) (S.meet e)

/-- The whole turns of a face are exactly the quarter turns. -/
theorem keeps_iff_quarter (S : Ball R) {c s : R} (u : c*c + s*s = 1) (a : Fin 3 × Bool) :
    Keeps S.cube a (S.spin a.1 c s u) ↔ Quarter c s := by
  refine ⟨fun k => quarter_of u ?_,fun k => quarter_keeps S u k a⟩
  by_cases hc : c = 0
  · exact .inl hc
  by_cases hs : s = 0
  · exact .inr hs
  exfalso
  obtain ⟨x,y,ix,iy,pc,far,near⟩ := S.split u hc hs a (a.1+1,true) (ne1 _)
  rcases (k x y ix iy).1 pc with e | ⟨_,_,h⟩
  · exact near true (by rw [← e]; exact far)
  · exact near true ((h (a.1+1,true)).1 far)

/-- **The cube ball needs no stops.** Turn the caps of the ball by any angles, as long as no piece is
in the way, and come to rest with every cut in its old place. Then quarter turns alone reach the same
position, in no more moves. -/
theorem cube_needs_no_stops (S : Ball R) {n} {p : Position S.cube}
    (h : Reach (fun _ => True) n p) (home : Home p) : ReachListed (fun _ => True) n p :=
  whole_turns_suffice (fun _ _ _ _ => trivial) (cube_closed S) h home

end Cube

end WholeTurnAxes

/-! ## The axes of a cube, with whole numbers only -/

namespace WholeTurnAxes.Axes

abbrev V := Int × Int × Int
def dot (a b : V) : Int := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)
def scale (k : Int) (a : V) : V := (k*a.1,k*a.2.1,k*a.2.2)
def add (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
/-- A table of nine numbers, given by its rows. -/
abbrev M := V × V × V
def app (m : M) (v : V) : V := (dot m.1 v,dot m.2.1 v,dot m.2.2 v)

/-- The table `m` divided by `d` is a rotation about `i` that carries `k` to `j`. A rotation keeps
cross products, so these three equations hold for it, and they determine it. -/
def Carries (m : M) (d : Int) (i k j : V) : Prop :=
  app m i = scale d i ∧ app m k = scale d j ∧ app m (cross i k) = scale d (cross i j)

def faces : List V := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def corners : List V :=
  [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
def edges : List V :=
  [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),
   (0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]

theorem app_add (m : M) (u v : V) : app m (add u v) = add (app m u) (app m v) := by
  simp only [app, add, dot, Int.mul_add, Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega
theorem app_scale (m : M) (k : Int) (v : V) : app m (scale k v) = scale k (app m v) := by
  simp only [app, scale, dot, Int.mul_add, Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> simp only [Int.mul_left_comm]
theorem scale_scale (k d : Int) (v : V) : scale k (scale d v) = scale d (scale k v) := by
  simp only [scale, Prod.mk.injEq]
  exact ⟨Int.mul_left_comm _ _ _,Int.mul_left_comm _ _ _,Int.mul_left_comm _ _ _⟩
theorem scale_add (d : Int) (u v : V) : scale d (add u v) = add (scale d u) (scale d v) := by
  simp only [scale, add, Int.mul_add]
theorem scale_cancel {k : Int} (h : k ≠ 0) {u v : V} (e : scale k u = scale k v) : u = v := by
  simp only [scale, Prod.mk.injEq] at e
  obtain ⟨a,b,c⟩ := e
  exact Prod.ext (Int.eq_of_mul_eq_mul_left h a)
    (Prod.ext (Int.eq_of_mul_eq_mul_left h b) (Int.eq_of_mul_eq_mul_left h c))

/-- `D a = x i + y k + z (i × k)`, the coordinates of `a` along the turn. -/
def coords (i k a : V) : Int × Int × Int × Int :=
  let n := cross i k
  (dot n n, dot (cross a k) n, dot (cross i a) n, dot a n)
def combine (c : Int × Int × Int × Int) (i j : V) : V :=
  add (scale c.2.1 i) (add (scale c.2.2.1 j) (scale c.2.2.2 (cross i j)))

/-- The finite check: the turn about `i` that carries `k` to `j` carries every axis of `A` to an axis
of `A`. -/
def Kept (A : List V) (i k j : V) : Prop :=
  ∀ a ∈ A, scale (coords i k a).1 a = combine (coords i k a) i k ∧ (coords i k a).1 ≠ 0 ∧
    ∃ b ∈ A, scale (coords i k a).1 b = combine (coords i k a) i j
instance (A i k j) : Decidable (Kept A i k j) := by unfold Kept; infer_instance

theorem kept_sound {A : List V} {m : M} {d : Int} {i k j : V} (c : Carries m d i k j)
    (h : Kept A i k j) : ∀ a ∈ A, ∃ b ∈ A, app m a = scale d b := by
  intro a ha
  obtain ⟨e,ne,b,hb,f⟩ := h a ha
  refine ⟨b,hb,scale_cancel ne ?_⟩
  rw [← app_scale, e, scale_scale, f]
  simp only [combine, app_add, app_scale, scale_add, c.1, c.2.1, c.2.2]
  simp only [scale_scale]

/-- Two axes are alike for `i` when they have the same angle with `i`. Axes on the line of `i` are
left out. -/
def Alike (i k j : V) : Prop := dot i k = dot i j ∧ cross i k ≠ (0,0,0)
instance (i k j) : Decidable (Alike i k j) := by unfold Alike; infer_instance

set_option maxRecDepth 100000 in
/-- **Face axes.** Every rotation about a face axis of a cube that carries a face axis to a face axis
carries all six to face axes. -/
theorem faces_kept : ∀ i ∈ faces, ∀ k ∈ faces, ∀ j ∈ faces, Alike i k j → ∀ m d,
    Carries m d i k j → ∀ a ∈ faces, ∃ b ∈ faces, app m a = scale d b := by
  have h : ∀ i ∈ faces, ∀ k ∈ faces, ∀ j ∈ faces, Alike i k j → Kept faces i k j := by decide
  exact fun i hi k hk j hj a m d c => kept_sound c (h i hi k hk j hj a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Corner axes.** The same for the eight corner axes of a cube. -/
theorem corners_kept : ∀ i ∈ corners, ∀ k ∈ corners, ∀ j ∈ corners, Alike i k j → ∀ m d,
    Carries m d i k j → ∀ a ∈ corners, ∃ b ∈ corners, app m a = scale d b := by
  have h : ∀ i ∈ corners, ∀ k ∈ corners, ∀ j ∈ corners, Alike i k j → Kept corners i k j := by
    decide
  exact fun i hi k hk j hj a m d c => kept_sound c (h i hi k hk j hj a)

/-- The turn of the Helicopter Cube about the edge axis (1,1,0) by the angle with cosine one third,
about 70.5 degrees. It is this table divided by three. -/
def helicopter : M := ((2,1,2),(1,2,-2),(-2,2,1))

/-- **Edge axes fail.** The table divided by three is a rotation about the edge axis (1,1,0): its rows
have length one and are perpendicular, and its determinant is one. Twice the cosine of its angle plus
one is its trace `5/3`, so the cosine is one third. It carries the neighboring edge axis (0,1,1) to
the neighboring edge axis (1,0,1), 60 degrees away from (1,1,0) like the first. So the cut of (1,0,1)
is filled and that turn opens. But the axis (1,0,1) itself goes to (4,-1,-1) divided by three, which
is no edge axis. So the cuts are not where they were. -/
theorem edges_fail :
    (dot helicopter.1 helicopter.1 = 9 ∧ dot helicopter.2.1 helicopter.2.1 = 9 ∧
      dot helicopter.2.2 helicopter.2.2 = 9 ∧ dot helicopter.1 helicopter.2.1 = 0 ∧
      dot helicopter.1 helicopter.2.2 = 0 ∧ dot helicopter.2.1 helicopter.2.2 = 0 ∧
      dot helicopter.1 (cross helicopter.2.1 helicopter.2.2) = 27 ∧
      helicopter.1.1 + helicopter.2.1.2.1 + helicopter.2.2.2.2 = 5) ∧
    Alike (1,1,0) (0,1,1) (1,0,1) ∧ Carries helicopter 3 (1,1,0) (0,1,1) (1,0,1) ∧
    (1,0,1) ∈ edges ∧ app helicopter (1,0,1) = (4,-1,-1) ∧
    ¬ ∃ b ∈ edges, app helicopter (1,0,1) = scale 3 b := by
  unfold Carries
  decide

end WholeTurnAxes.Axes

#print axioms WholeTurnAxes.whole_turns_suffice
#print axioms WholeTurnAxes.closed_iff_cuts_stay
#print axioms WholeTurnAxes.cube_needs_no_stops
#print axioms WholeTurnAxes.keeps_iff_quarter
#print axioms WholeTurnAxes.Axes.faces_kept
#print axioms WholeTurnAxes.Axes.corners_kept
#print axioms WholeTurnAxes.Axes.edges_fail
