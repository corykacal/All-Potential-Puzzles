/-!
Two positions of the third bar are not enough.

Prepend `StepGraphs.lean` and `OneMaze.lean`. The second file is used in the last theorem only.

Suppose that the coordinate `z` of a machine takes only two values. A road and a bridge over it would
then be neighbours, so no passage can cross another one. Forgetting `z` turns the stations and
corridors into a drawing of the graph in the flat grid. This is `two_positions`. It holds for every
set of legal poses, so the pair rules do not matter. Places only have to be connected, a corridor may
touch its stations in several steps, and there may be further legal poses. These weak assumptions are
called `Loose`.

Three houses joined to three wells have no such drawing. This is `houses_and_wells`. For a path and a
point `p` the proof counts the vertical steps to the right of `p` between its row and the row above,
and those to the left of `p` between its row and the row below. Two paths without a common point, and
a path that avoids `p`, satisfy parity rules, and for nine paths between houses and wells these rules
contradict each other.

`three_needed` says that no machine with two positions of `z` plays three houses and three wells, and
`threshold` says that three is the least number of positions that serves every finite graph.
-/
namespace TwoPositions
open StepGraphs OneMaze

/-! ## Drawings in the flat grid -/

/-- Neighbouring points of the flat grid. -/
def Side (p q : Int × Int) : Prop :=
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) ∨
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1))

theorem Side.symm {p q : Int × Int} (h : Side p q) : Side q p := by
  unfold Side at *; omega

/-- A drawing of a graph in the flat grid without crossings. Vertices are disjoint connected sets
    of points, called rooms. An edge between two different vertices is one step between their rooms
    or a path of points outside all rooms, and the paths of different edges share no point. -/
structure Drawn (G : Graph) where
  room : G.V → Int × Int → Prop
  road : G.E → Int × Int → Prop
  some : ∀ v, ∃ p, room v p
  joined : ∀ {v p q}, room v p → room v q → Path Side (room v) p q
  rooms : ∀ {v w p}, room v p → room w p → v = w
  roads : ∀ {e f p}, road e p → road f p → e = f
  clear : ∀ {e v p}, road e p → ¬ room v p
  ends : ∀ e, G.tail e ≠ G.head e → ∃ p q, room (G.tail e) p ∧ room (G.head e) q ∧
    (Side p q ∨ ∃ p' q', Side p p' ∧ Path Side (road e) p' q' ∧ Side q' q)

/-! ## Forgetting a bar with two positions -/

/-- A play that leads into a set `K` can be stopped when it first enters `K`. -/
theorem enter {X : Type} {adj : X → X → Prop} {P : X → Prop} {c d : X} (h : Path adj P c d)
    (K : X → Prop) (hc : ¬ K c) (hd : K d) :
    ∃ a b, Path adj (fun x => P x ∧ ¬ K x) c a ∧ adj a b ∧ K b := by
  obtain ⟨_, h⟩ := h
  induction h with
  | stop _ => exact absurd hd hc
  | @move c x e _ p a _ ih =>
    by_cases k : K x
    · exact ⟨c, x, Path.here ⟨p, hc⟩, a, k⟩
    · obtain ⟨a', b, path, s, hb⟩ := ih k hd
      exact ⟨a', b, Path.step ⟨p, hc⟩ a path, s, hb⟩

/-- The points that a set of poses covers when `z` is forgotten. -/
def shadow (S : Pos → Prop) (p : Int × Int) : Prop := ∃ z, S ⟨p.1, p.2, z⟩

/-- The point below a pose. -/
def under (c : Pos) : Int × Int := (c.x, c.y)

theorem shadow_under {S : Pos → Prop} {c : Pos} (h : S c) : shadow S (under c) := ⟨c.z, h⟩

theorem near_under {c d : Pos} (h : Near c d) : under c = under d ∨ Side (under c) (under d) := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := d
  simp only [Near] at h
  simp only [under, Side, Prod.mk.injEq]
  omega

theorem path_under {S : Pos → Prop} {c d : Pos} (h : Path Near S c d) :
    Path Side (shadow S) (under c) (under d) := by
  obtain ⟨_, h⟩ := h
  induction h with
  | stop h => exact Path.here (shadow_under h)
  | move p a _ ih =>
    rcases near_under a with e | s
    · rw [e]; exact ih
    · exact Path.step (shadow_under p) s ih

/-- Stations and corridors in a looser sense than `Reading`. They are disjoint connected sets of legal
    poses. A corridor touches the stations at both of its ends, perhaps in several steps, and no other
    two places touch. There may be legal poses outside all places. -/
structure Loose (P : Pos → Prop) (G : Graph) where
  cells : Place G → Pos → Prop
  legal : ∀ {q c}, cells q c → P c
  apart : ∀ {q r c}, cells q c → cells r c → q = r
  some : ∀ v, ∃ c, cells (.station v) c
  joined : ∀ {q c d}, cells q c → cells q d → Path Near (cells q) c d
  rooms : ∀ {v w c d}, cells (.station v) c → cells (.station w) d → Near c d → v = w
  roads : ∀ {e f c d}, cells (.corridor e) c → cells (.corridor f) d → Near c d → e = f
  meet : ∀ {e v c d}, cells (.corridor e) c → cells (.station v) d → Near c d →
    v = G.tail e ∨ v = G.head e
  touch : ∀ e b, ∃ c d, cells (.corridor e) c ∧ cells (.station (G.tip e b)) d ∧ Near c d

/-- Every reading with connected places is one. -/
def Loose.of {P : Pos → Prop} {G : Graph} (R : Reading Near P G)
    (some : ∀ v, ∃ c, R.cells (.station v) c)
    (joined : ∀ q c d, R.cells q c → R.cells q d → Path Near (R.cells q) c d) : Loose P G where
  cells := R.cells
  legal := R.legal
  apart := R.apart
  some := some
  joined := joined _ _ _
  rooms := by
    intro v w c d h k n
    rcases R.sound h k n with e | ⟨e, b, rfl, _⟩ | ⟨e, b, _, rfl⟩
    · exact Place.station.inj e
    · exact Place.noConfusion (R.apart h (R.inner_mem e b))
    · exact Place.noConfusion (R.apart k (R.inner_mem e b))
  roads := by
    intro e f c d h k n
    rcases R.sound h k n with e' | ⟨g, b, _, rfl⟩ | ⟨g, b, rfl, _⟩
    · exact Place.corridor.inj e'
    · exact Place.noConfusion (R.apart k (R.outer_mem g b))
    · exact Place.noConfusion (R.apart h (R.outer_mem g b))
  meet := by
    intro e v c d h k n
    rcases R.sound h k n with e' | ⟨g, b, rfl, rfl⟩ | ⟨g, b, rfl, _⟩
    · exact Place.noConfusion e'
    · cases Place.corridor.inj (R.apart h (R.inner_mem g b))
      have := Place.station.inj (R.apart k (R.outer_mem _ b))
      cases b
      · exact Or.inl this
      · exact Or.inr this
    · exact Place.noConfusion (R.apart h (R.outer_mem g b))
  touch := fun e b => ⟨_, _, R.inner_mem e b, R.outer_mem e b, R.mouth e b⟩

/-- **With two positions of the third bar only flat maps can occur.** Suppose that `z` takes only the
    values `0` and `1`. Then forgetting `z` turns stations and corridors into a drawing of the graph in
    the flat grid without crossings. -/
theorem two_positions {P : Pos → Prop} {G : Graph} (L : Loose P G)
    (two : ∀ c, P c → c.z = 0 ∨ c.z = 1) : Nonempty (Drawn G) := by
  -- two legal poses over one point are equal or neighbours
  have over : ∀ {p : Int × Int} {z z' : Int}, P ⟨p.1, p.2, z⟩ → P ⟨p.1, p.2, z'⟩ →
      z = z' ∨ Near ⟨p.1, p.2, z⟩ ⟨p.1, p.2, z'⟩ := by
    intro p z z' h k
    have a := two _ h
    have b := two _ k
    simp only at a b
    by_cases e : z = z'
    · exact Or.inl e
    · exact Or.inr (near_z (by omega))
  have rooms : ∀ {v w p}, shadow (L.cells (.station v)) p → shadow (L.cells (.station w)) p →
      v = w := by
    rintro v w p ⟨z, h⟩ ⟨z', k⟩
    rcases over (L.legal h) (L.legal k) with e | n
    · subst e; exact Place.station.inj (L.apart h k)
    · exact L.rooms h k n
  have roads : ∀ {e f p}, shadow (L.cells (.corridor e)) p → shadow (L.cells (.corridor f)) p →
      e = f := by
    rintro e f p ⟨z, h⟩ ⟨z', k⟩
    rcases over (L.legal h) (L.legal k) with e' | n
    · subst e'; exact Place.corridor.inj (L.apart h k)
    · exact L.roads h k n
  have meet : ∀ {e v p}, shadow (L.cells (.corridor e)) p → shadow (L.cells (.station v)) p →
      v = G.tail e ∨ v = G.head e := by
    rintro e v p ⟨z, h⟩ ⟨z', k⟩
    rcases over (L.legal h) (L.legal k) with e' | n
    · subst e'; exact Place.noConfusion (L.apart h k)
    · exact L.meet h k n
  refine ⟨{
    room := fun v => shadow (L.cells (.station v))
    road := fun e p => shadow (L.cells (.corridor e)) p ∧ ∀ v, ¬ shadow (L.cells (.station v)) p
    some := fun v => let ⟨c, h⟩ := L.some v; ⟨under c, shadow_under h⟩
    joined := ?_
    rooms := rooms
    roads := fun h k => roads h.1 k.1
    clear := fun h => h.2 _
    ends := ?_ }⟩
  · rintro v p q ⟨z, h⟩ ⟨z', k⟩
    exact path_under (L.joined h k)
  · intro e ne
    obtain ⟨c1, d1, hc1, hd1, n1⟩ := L.touch e true
    obtain ⟨c0, d0, hc0, hd0, n0⟩ := L.touch e false
    -- the whole way from the head room to the tail room
    have way : Path Near (fun c => L.cells (.corridor e) c ∨ L.cells (.station (G.tail e)) c ∨
        L.cells (.station (G.head e)) c) d1 d0 := by
      refine Path.step (Or.inr (Or.inr hd1)) n1.symm ?_
      refine Path.trans ((L.joined hc1 hc0).mono fun _ h => Or.inl h) ?_
      exact Path.step (Or.inl hc0) n0 (Path.here (Or.inr (Or.inl hd0)))
    have start : shadow (L.cells (.station (G.head e))) (under d1) := shadow_under hd1
    have stop : shadow (L.cells (.station (G.tail e))) (under d0) := shadow_under hd0
    obtain ⟨a, b, path, s, hb⟩ := enter (path_under way) (shadow (L.cells (.station (G.tail e))))
      (fun h => ne (rooms h start)) stop
    by_cases ha : shadow (L.cells (.station (G.head e))) a
    · exact ⟨b, a, hb, ha, Or.inl s.symm⟩
    · obtain ⟨a', b', path', s', hb'⟩ := enter (path.symm Side.symm)
        (shadow (L.cells (.station (G.head e)))) ha start
      refine ⟨b, b', hb, hb', Or.inr ⟨a, a', s.symm, path'.mono ?_, s'⟩⟩
      rintro p ⟨⟨⟨z, h⟩, no⟩, no'⟩
      rcases h with h | h | h
      · refine ⟨⟨z, h⟩, fun v k => ?_⟩
        rcases meet ⟨z, h⟩ k with rfl | rfl
        · exact no k
        · exact no' k
      · exact absurd ⟨z, h⟩ no
      · exact absurd ⟨z, h⟩ no'

/-! ## Three houses and three wells cannot be drawn -/

/-- One if the step from `a` to `b` is vertical, to the right of `p`, between the row of `p` and the
    row above. Otherwise zero. -/
def right (p a b : Int × Int) : Nat :=
  if a.1 = b.1 ∧ p.1 < a.1 ∧ min a.2 b.2 = p.2 then 1 else 0

/-- One if the step from `a` to `b` is vertical, to the left of `p`, between the row of `p` and the
    row below. Otherwise zero. -/
def left (p a b : Int × Int) : Nat :=
  if a.1 = b.1 ∧ a.1 < p.1 ∧ max a.2 b.2 = p.2 then 1 else 0

/-- One if `a` is in a higher row than `p`, or in the same row and to the left. -/
def above (p a : Int × Int) : Nat := if p.2 < a.2 ∨ (p.2 = a.2 ∧ a.1 < p.1) then 1 else 0

/-- Count over all steps of a play. -/
def count (f : Int × Int → Int × Int → Nat) : Int × Int → List (Int × Int) → Nat
  | _, [] => 0
  | a, b :: α => f a b + count f b α

/-- Horizontal steps do not count. -/
theorem flat_step (p : Int × Int) {a b : Int × Int} (h : a.1 ≠ b.1) :
    right p a b = 0 ∧ left p a b = 0 :=
  ⟨if_neg fun k => h k.1, if_neg fun k => h k.1⟩

theorem apart {p q : Int × Int} (h : p ≠ q) : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
  fun e => h (Prod.ext e.1 e.2)

theorem right_flip (p a b : Int × Int) : right p a b = right p b a := by
  unfold right
  rw [Int.min_comm]
  by_cases k : a.1 = b.1
  · rw [k]
  · rw [if_neg fun e => k e.1, if_neg fun e => k e.1.symm]

theorem left_flip (p a b : Int × Int) : left p a b = left p b a := by
  unfold left
  rw [Int.max_comm]
  by_cases k : a.1 = b.1
  · rw [k]
  · rw [if_neg fun e => k e.1, if_neg fun e => k e.1.symm]

/-- Two steps upwards. The first step is to the right of an end of the second exactly when the second
    is to the left of an end of the first. -/
theorem up_up {a b p q : Int × Int} (u : a.1 = b.1) (v : p.1 = q.1) (s : b.2 = a.2 + 1)
    (t : q.2 = p.2 + 1) : right p a b = left b p q ∧ right q a b = left a p q := by
  have m1 : min a.2 b.2 = a.2 := by omega
  have m2 : max p.2 q.2 = q.2 := by omega
  unfold right left
  rw [m1, m2]
  constructor
  · by_cases k : p.1 < a.1 ∧ a.2 = p.2
    · rw [if_pos ⟨u, k⟩, if_pos ⟨v, by omega, by omega⟩]
    · rw [if_neg fun e => k e.2, if_neg fun e => k ⟨by omega, by omega⟩]
  · by_cases k : p.1 < a.1 ∧ q.2 = a.2
    · rw [if_pos ⟨u, by omega, by omega⟩, if_pos ⟨v, k⟩]
    · rw [if_neg fun e => k ⟨by omega, by omega⟩, if_neg fun e => k e.2]

/-- Two vertical steps. -/
theorem both_vertical {a b p q : Int × Int} (u : a.1 = b.1) (v : p.1 = q.1)
    (s : b.2 = a.2 + 1 ∨ a.2 = b.2 + 1) (t : q.2 = p.2 + 1 ∨ p.2 = q.2 + 1) :
    (right p a b + right q a b + left a p q + left b p q) % 2 = 0 := by
  rcases s with s | s <;> rcases t with t | t
  · have h := up_up u v s t
    omega
  · have h := up_up u v.symm s t
    rw [left_flip a, left_flip b]
    omega
  · have h := up_up u.symm v s t
    rw [right_flip p, right_flip q]
    omega
  · have h := up_up u.symm v.symm s t
    rw [right_flip p, right_flip q, left_flip a, left_flip b]
    omega

/-- A step upwards from `a` and a horizontal step that avoids `a`. -/
theorem up_flat {a b p q : Int × Int} (u : a.1 = b.1) (s : b.2 = a.2 + 1) (t : p.2 = q.2)
    (t' : q.1 = p.1 + 1 ∨ p.1 = q.1 + 1) (ap : ¬ (a.1 = p.1 ∧ a.2 = p.2))
    (aq : ¬ (a.1 = q.1 ∧ a.2 = q.2)) : right p a b = right q a b := by
  have m : min a.2 b.2 = a.2 := by omega
  unfold right
  rw [m, t]
  by_cases k : a.2 = q.2
  · have ap : a.1 ≠ p.1 := fun e => ap ⟨e, k.trans t.symm⟩
    have aq : a.1 ≠ q.1 := fun e => aq ⟨e, k⟩
    by_cases l : p.1 < a.1
    · rw [if_pos ⟨u, l, k⟩, if_pos ⟨u, by omega, k⟩]
    · rw [if_neg fun e => l e.2.1, if_neg fun e => l (by have := e.2.1; omega)]
  · rw [if_neg fun e => k e.2.2, if_neg fun e => k e.2.2]

/-- A step upwards to `q` and a horizontal step that avoids `q`. -/
theorem flat_up {a b p q : Int × Int} (v : p.1 = q.1) (t : q.2 = p.2 + 1) (s : a.2 = b.2)
    (s' : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) (aq : ¬ (a.1 = q.1 ∧ a.2 = q.2))
    (bq : ¬ (b.1 = q.1 ∧ b.2 = q.2)) : left a p q = left b p q := by
  have m : max p.2 q.2 = q.2 := by omega
  unfold left
  rw [m, s]
  by_cases k : q.2 = b.2
  · have aq : a.1 ≠ q.1 := fun e => aq ⟨e, s.trans k.symm⟩
    have bq : b.1 ≠ q.1 := fun e => bq ⟨e, k.symm⟩
    by_cases l : p.1 < a.1
    · rw [if_pos ⟨v, l, k⟩, if_pos ⟨v, by omega, k⟩]
    · rw [if_neg fun e => l e.2.1, if_neg fun e => l (by have := e.2.1; omega)]
  · rw [if_neg fun e => k e.2.2, if_neg fun e => k e.2.2]

/-- Two steps without a common point. -/
theorem step_step {a b p q : Int × Int} (s : Side a b) (t : Side p q) (ap : a ≠ p) (aq : a ≠ q)
    (bp : b ≠ p) (bq : b ≠ q) :
    (right p a b + right q a b + left a p q + left b p q) % 2 = 0 := by
  have ap := apart ap
  have aq := apart aq
  have bp := apart bp
  have bq := apart bq
  rcases s with ⟨s, s'⟩ | ⟨u, s'⟩ <;> rcases t with ⟨t, t'⟩ | ⟨v, t'⟩
  · have h1 := flat_step p (show a.1 ≠ b.1 by omega)
    have h2 := flat_step q (show a.1 ≠ b.1 by omega)
    have h3 := flat_step a (show p.1 ≠ q.1 by omega)
    have h4 := flat_step b (show p.1 ≠ q.1 by omega)
    rw [h1.1, h2.1, h3.2, h4.2]
  · have h1 := flat_step p (show a.1 ≠ b.1 by omega)
    have h2 := flat_step q (show a.1 ≠ b.1 by omega)
    have same : left a p q = left b p q := by
      rcases t' with t' | t'
      · exact flat_up v t' s s' aq bq
      · rw [left_flip a, left_flip b]
        exact flat_up v.symm t' s s' ap bp
    rw [h1.1, h2.1, same]
    omega
  · have h3 := flat_step a (show p.1 ≠ q.1 by omega)
    have h4 := flat_step b (show p.1 ≠ q.1 by omega)
    have same : right p a b = right q a b := by
      rcases s' with s' | s'
      · exact up_flat u s' t t' ap aq
      · rw [right_flip p, right_flip q]
        exact up_flat u.symm s' t t' bp bq
    rw [h3.2, h4.2, same]
    omega
  · exact both_vertical u v s' t'

/-- A step upwards that does not touch `p`. -/
theorem up_order {a b p : Int × Int} (u : a.1 = b.1) (s : b.2 = a.2 + 1)
    (ap : ¬ (a.1 = p.1 ∧ a.2 = p.2)) (bp : ¬ (b.1 = p.1 ∧ b.2 = p.2)) :
    right p a b + left p a b + above p a = above p b := by
  have m1 : min a.2 b.2 = a.2 := by omega
  have m2 : max a.2 b.2 = b.2 := by omega
  unfold right left above
  rw [m1, m2]
  by_cases k : a.2 = p.2
  · have ne : a.1 ≠ p.1 := fun e => ap ⟨e, k⟩
    clear ap bp
    rw [if_neg (show ¬ (a.1 = b.1 ∧ a.1 < p.1 ∧ b.2 = p.2) by omega),
      if_pos (show p.2 < b.2 ∨ (p.2 = b.2 ∧ b.1 < p.1) from Or.inl (by omega))]
    by_cases l : p.1 < a.1
    · rw [if_pos ⟨u, l, k⟩, if_neg (by omega)]
    · rw [if_neg fun e => l e.2.1, if_pos (Or.inr ⟨k.symm, by omega⟩)]
  · rw [if_neg fun e => k e.2.2]
    by_cases k' : b.2 = p.2
    · clear ap bp
      rw [if_neg (show ¬ (p.2 < a.2 ∨ (p.2 = a.2 ∧ a.1 < p.1)) by omega)]
      by_cases l : a.1 < p.1
      · rw [if_pos ⟨u, l, k'⟩, if_pos (Or.inr ⟨k'.symm, by omega⟩)]
      · rw [if_neg fun e => l e.2.1, if_neg (by omega)]
    · clear ap bp
      rw [if_neg fun e => k' e.2.2]
      by_cases l : p.2 < a.2
      · rw [if_pos (Or.inl l), if_pos (Or.inl (by omega))]
      · rw [if_neg (by omega), if_neg (by omega)]

/-- A step that does not touch `p`. -/
theorem step_order {a b p : Int × Int} (s : Side a b) (ap : a ≠ p) (bp : b ≠ p) :
    (right p a b + left p a b + above p a + above p b) % 2 = 0 := by
  have ap := apart ap
  have bp := apart bp
  rcases s with ⟨s, s'⟩ | ⟨u, s' | s'⟩
  · have h := flat_step p (show a.1 ≠ b.1 by omega)
    have same : above p a = above p b := by
      unfold above
      rw [s]
      by_cases k : p.2 = b.2
      · have ap : a.1 ≠ p.1 := fun e => ap ⟨e, s.trans k.symm⟩
        have bp : b.1 ≠ p.1 := fun e => bp ⟨e, k.symm⟩
        by_cases l : a.1 < p.1
        · rw [if_pos (Or.inr ⟨k, l⟩), if_pos (Or.inr ⟨k, by omega⟩)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · clear ap bp
        by_cases l : p.2 < b.2
        · rw [if_pos (Or.inl l), if_pos (Or.inl l)]
        · rw [if_neg (by omega), if_neg (by omega)]
    rw [h.1, h.2, same]
    omega
  · have h := up_order u s' ap bp
    omega
  · have h := up_order u.symm s' bp ap
    rw [right_flip, left_flip]
    omega

theorem above_one {p q : Int × Int} (h : p ≠ q) : above p q + above q p = 1 := by
  have h := apart h
  unfold above
  by_cases k : p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)
  · rw [if_pos k, if_neg fun e => by omega]
  · rw [if_neg k, if_pos (by omega)]

/-- Two paths without a common point. -/
theorem path_path {S T : Int × Int → Prop} (no : ∀ x, S x → ¬ T x) {c d p q : Int × Int} {α β}
    (h : Play Side S c α d) (k : Play Side T p β q) :
    (count (right p) c α + count (right q) c α + count (left c) p β + count (left d) p β) % 2 = 0 := by
  have ne : ∀ {x y}, S x → T y → x ≠ y := fun hx hy e => no _ hx (e ▸ hy)
  induction h with
  | stop _ => simp only [count]; omega
  | @move c x e α hc s h ih =>
    have hx := h.first
    -- one step against the whole second path
    have one : (right p c x + right q c x + count (left c) p β + count (left x) p β) % 2 = 0 := by
      clear ih h
      induction k with
      | stop _ => simp only [count]; omega
      | @move p y q β hp t k ih' =>
        have hy := k.first
        have := step_step s t (ne hc hp) (ne hc hy) (ne hx hp) (ne hx hy)
        simp only [count]
        omega
    simp only [count]
    omega

/-- A path that does not touch `p`. -/
theorem path_order {S : Int × Int → Prop} {c d p : Int × Int} {α} (h : Play Side S c α d)
    (no : ¬ S p) :
    (count (right p) c α + count (left p) c α + above p c + above p d) % 2 = 0 := by
  have ne : ∀ {x}, S x → x ≠ p := fun hx e => no (e ▸ hx)
  induction h with
  | stop _ => simp only [count]; omega
  | @move c x e α hc s h ih =>
    have := step_order s (ne hc) (ne h.first)
    simp only [count]
    omega

/-- The counting argument. `R i j l` and `L i j l` count the steps of the path from house `i` to well
    `j` on the two sides of well `l`, and `R'` and `L'` do the same for houses. -/
theorem parity {R L R' L' : Fin 3 → Fin 3 → Fin 3 → Nat} {s t : Fin 3 → Fin 3 → Nat}
    (pair : ∀ i j k l, i ≠ k → j ≠ l → (R' i j k + R i j l + L' k l i + L k l j) % 2 = 0)
    (order : ∀ i j l, j ≠ l → (R i j l + L i j l + s i l + t l j) % 2 = 0)
    (one : ∀ j l, j ≠ l → t l j + t j l = 1) : False := by
  -- two different houses
  have first : ∀ i k, i ≠ k → (R i 0 1 + R i 0 2 + R i 1 0 + R i 1 2 + R i 2 0 + R i 2 1 +
      (L k 0 1 + L k 0 2 + L k 1 0 + L k 1 2 + L k 2 0 + L k 2 1)) % 2 = 0 := by
    intro i k h
    have h1 := pair i 0 k 1 h (by decide)
    have h2 := pair i 0 k 2 h (by decide)
    have h3 := pair i 1 k 0 h (by decide)
    have h4 := pair i 1 k 2 h (by decide)
    have h5 := pair i 2 k 0 h (by decide)
    have h6 := pair i 2 k 1 h (by decide)
    omega
  -- one house
  have second : ∀ i, (R i 0 1 + R i 0 2 + R i 1 0 + R i 1 2 + R i 2 0 + R i 2 1 +
      (L i 0 1 + L i 0 2 + L i 1 0 + L i 1 2 + L i 2 0 + L i 2 1)) % 2 = 1 := by
    intro i
    have h1 := order i 0 1 (by decide)
    have h2 := order i 0 2 (by decide)
    have h3 := order i 1 0 (by decide)
    have h4 := order i 1 2 (by decide)
    have h5 := order i 2 0 (by decide)
    have h6 := order i 2 1 (by decide)
    have o1 := one 0 1 (by decide)
    have o2 := one 0 2 (by decide)
    have o3 := one 1 2 (by decide)
    omega
  have f1 := first 0 1 (by decide)
  have f2 := first 1 2 (by decide)
  have f3 := first 2 0 (by decide)
  have s1 := second 0
  have s2 := second 1
  have s3 := second 2
  omega

/-- **Three houses and three wells.** A graph in which each of three vertices is joined to each of
    three others has no drawing in the flat grid. -/
theorem houses_and_wells {G : Graph} (D : Drawn G) (a b : Fin 3 → G.V)
    (ab : ∀ i j, a i ≠ b j) (ia : ∀ {i k}, a i = a k → i = k) (ib : ∀ {j l}, b j = b l → j = l)
    (edge : ∀ i j, ∃ e, (G.tail e = a i ∧ G.head e = b j) ∨ (G.tail e = b j ∧ G.head e = a i)) :
    False := by
  -- a path for every edge, between chosen points of its two rooms
  have along : ∀ e, G.tail e ≠ G.head e → ∀ {x y}, D.room (G.tail e) x → D.room (G.head e) y →
      Path Side (fun p => D.room (G.tail e) p ∨ D.road e p ∨ D.room (G.head e) p) x y := by
    intro e ne x y hx hy
    obtain ⟨p, q, hp, hq, h⟩ := D.ends e ne
    have first := (D.joined hx hp).mono (Q := fun p => D.room (G.tail e) p ∨ D.road e p ∨
      D.room (G.head e) p) fun _ h => Or.inl h
    have last := (D.joined hq hy).mono (Q := fun p => D.room (G.tail e) p ∨ D.road e p ∨
      D.room (G.head e) p) fun _ h => Or.inr (Or.inr h)
    rcases h with s | ⟨p', q', s, road, s'⟩
    · exact first.trans (Path.step (Or.inl hp) s last)
    · have road := road.mono (Q := fun p => D.room (G.tail e) p ∨ D.road e p ∨
        D.room (G.head e) p) fun _ h => Or.inr (Or.inl h)
      have inside := road
      obtain ⟨_, k⟩ := inside
      exact first.trans (Path.step (Or.inl hp) s (road.trans (Path.step k.last s' last)))
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice fun i => D.some (a i)
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun j => D.some (b j)
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (edge i)
  have way : ∀ i j, ∃ α, Play Side (fun p => D.room (a i) p ∨ D.road (E i j) p ∨ D.room (b j) p)
      (A i) α (B j) := by
    intro i j
    rcases hE i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h := along (E i j) (by rw [h1, h2]; exact ab i j) (h1.symm ▸ hA i) (h2.symm ▸ hB j)
      rwa [h1, h2] at h
    · have h := along (E i j) (by rw [h1, h2]; exact (ab i j).symm) (h1.symm ▸ hB j) (h2.symm ▸ hA i)
      rw [h1, h2] at h
      exact (h.symm Side.symm).mono fun _ h =>
        h.elim (fun h => Or.inr (Or.inr h)) fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl
  obtain ⟨α, hα⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (way i)
  -- paths without a common end share no point
  have no : ∀ {i j k l}, i ≠ k → j ≠ l → ∀ p,
      (D.room (a i) p ∨ D.road (E i j) p ∨ D.room (b j) p) →
      ¬ (D.room (a k) p ∨ D.road (E k l) p ∨ D.room (b l) p) := by
    intro i j k l ik jl p h h'
    rcases h with h | h | h <;> rcases h' with h' | h' | h'
    · exact ik (ia (D.rooms h h'))
    · exact D.clear h' h
    · exact ab i l (D.rooms h h')
    · exact D.clear h h'
    · have e := hE i j
      have f := hE k l
      rw [← D.roads h h'] at f
      rcases e with e | e <;> rcases f with f | f
      · exact ik (ia (e.1.symm.trans f.1))
      · exact ab i l (e.1.symm.trans f.1)
      · exact ab k j (f.1.symm.trans e.1)
      · exact ik (ia (e.2.symm.trans f.2))
    · exact D.clear h h'
    · exact ab k j (D.rooms h' h)
    · exact D.clear h' h
    · exact jl (ib (D.rooms h h'))
  refine parity (R := fun i j l => count (right (B l)) (A i) (α i j))
    (L := fun i j l => count (left (B l)) (A i) (α i j))
    (R' := fun i j k => count (right (A k)) (A i) (α i j))
    (L' := fun i j k => count (left (A k)) (A i) (α i j))
    (s := fun i l => above (B l) (A i)) (t := fun l j => above (B l) (B j)) ?_ ?_ ?_
  · intro i j k l ik jl
    exact path_path (no ik jl) (hα i j) (hα k l)
  · intro i j l jl
    refine path_order (hα i j) ?_
    rintro (h | h | h)
    · exact ab i l (D.rooms h (hB l))
    · exact D.clear h (hB l)
    · exact jl (ib (D.rooms h (hB l)))
  · intro j l jl
    exact above_one fun e => jl (ib (D.rooms (e ▸ hB j) (hB l)))

/-! ## Three positions are needed -/

/-- Three houses `0, 1, 2` and three wells `3, 4, 5`. Each house is joined to each well. -/
def houses : Graph :=
  finite 6 9 (fun e => ⟨e.val / 3, by omega⟩) (fun e => ⟨3 + e.val % 3, by omega⟩)

/-- **Three positions are needed.** If the third bar has only two positions then no machine plays three
    houses and three wells. This holds for every set of legal poses, so no choice of pair rules helps.
    With `z = 0` alone it says that no flat maze plays this map. -/
theorem three_needed {P : Pos → Prop} (two : ∀ c, P c → c.z = 0 ∨ c.z = 1) (L : Loose P houses) :
    False := by
  obtain ⟨D⟩ := two_positions L two
  refine houses_and_wells D (fun i => (⟨i.val, by omega⟩ : Fin 6))
    (fun j => (⟨3 + j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
  · intro i j e
    have := congrArg Fin.val e
    simp only at this
    omega
  · intro i k e
    have := congrArg Fin.val e
    simp only at this
    exact Fin.ext (by omega)
  · intro j l e
    have := congrArg Fin.val e
    simp only at this
    exact Fin.ext (by omega)
  · intro i j
    refine ⟨(⟨3 * i.val + j.val, by omega⟩ : Fin 9), Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
    · show (3 * i.val + j.val) / 3 = i.val
      omega
    · show 3 + (3 * i.val + j.val) % 3 = 3 + j.val
      omega

/-- In particular no reading by three houses and three wells is exact. -/
theorem not_exact {P : Pos → Prop} (two : ∀ c, P c → c.z = 0 ∨ c.z = 1)
    (R : Reading Near P houses) : ¬ R.Exact := fun ex =>
  three_needed two (Loose.of R (fun _ => (ex.simple _).some) fun q _ _ h k => (ex.simple q).joined h k)

/-- **Three is the least number of positions that serves every finite graph.** With three positions
    one free flat maze and the fixed comb, used twice, play every graph. With two positions some graph
    cannot be played, whatever the three rules are. -/
theorem threshold :
    (∀ (n m : Nat) (tail head : Fin m → Fin n), ∃ Rxy : Int → Int → Prop,
      (∀ c, Legal Rxy (fun x z => Comb x (2 - z)) Comb c → c.z = 0 ∨ c.z = 1 ∨ c.z = 2) ∧
      ∃ R : Reading Near (Legal Rxy (fun x z => Comb x (2 - z)) Comb) (finite n m tail head),
        R.Sharp) ∧
    ∃ (n m : Nat) (tail head : Fin m → Fin n), ∀ Rxy Rxz Ryz : Int → Int → Prop,
      (∀ c, Legal Rxy Rxz Ryz c → c.z = 0 ∨ c.z = 1) →
      (Loose (Legal Rxy Rxz Ryz) (finite n m tail head) → False) ∧
      ∀ R : Reading Near (Legal Rxy Rxz Ryz) (finite n m tail head), ¬ R.Exact := by
  constructor
  · intro n m tail head
    obtain ⟨Rxy, _, h, R⟩ := one_maze n m tail head
    exact ⟨Rxy, fun c k => by have := h c k; omega, R⟩
  · exact ⟨6, 9, _, _, fun _ _ _ two => ⟨three_needed two, not_exact two⟩⟩

end TwoPositions
