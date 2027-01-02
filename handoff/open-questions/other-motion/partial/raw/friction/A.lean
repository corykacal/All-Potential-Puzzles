-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion

namespace FrictionHolds
open Motion Classical

/-! ### Solids and a hand that pushes -/

/-- A unit cube of space, or a shift by whole cubes. -/
@[ext] structure Cell where
  x : Int
  y : Int
  z : Int

/-- The six directions of a push. -/
inductive Dir
  | east | west | north | south | up | down

def Dir.flip : Dir → Dir
  | east => west
  | west => east
  | north => south
  | south => north
  | up => down
  | down => up

/-- The cube one step further. -/
def Cell.go (c : Cell) : Dir → Cell
  | .east => ⟨c.x + 1, c.y, c.z⟩
  | .west => ⟨c.x - 1, c.y, c.z⟩
  | .north => ⟨c.x, c.y + 1, c.z⟩
  | .south => ⟨c.x, c.y - 1, c.z⟩
  | .up => ⟨c.x, c.y, c.z + 1⟩
  | .down => ⟨c.x, c.y, c.z - 1⟩

/-- Solid parts made of unit cubes in a hollow. Everything that is not hollow is wall. -/
structure Box (I : Type) where
  solid : I → Cell → Prop
  hollow : Cell → Prop

variable {I P : Type}

/-- In the arrangement `a` the part `i` fills the cube `c`. Parts shift and never turn. -/
def Box.Fills (B : Box I) (a : I → Cell) (i : I) (c : Cell) : Prop :=
  B.solid i ⟨c.x - (a i).x, c.y - (a i).y, c.z - (a i).z⟩

/-- No part is in a wall and no two parts share a cube. -/
structure Box.Legal (B : Box I) (a : I → Cell) : Prop where
  inside : ∀ i c, B.Fills a i c → B.hollow c
  apart : ∀ i j c, i ≠ j → B.Fills a i c → B.Fills a j c → False

/-- The parts that move when the hand holds the parts in `H` and goes one step in direction `d`.
These are the held parts, the parts in their way, the parts in the way of those, and so on. -/
inductive Box.Pushed (B : Box I) (a : I → Cell) (d : Dir) (H : I → Prop) : I → Prop
  | held {i} : H i → B.Pushed a d H i
  | next {i j c} : B.Pushed a d H i → B.Fills a i c → B.Fills a j (c.go d) → B.Pushed a d H j

/-- The parts in `M` go one step. All others stay where they are. -/
noncomputable def moved (a : I → Cell) (d : Dir) (M : I → Prop) (i : I) : Cell :=
  if M i then (a i).go d else a i

/-- One push. `hold H` says that the hand can hold exactly the parts in `H`. What is in the way is
pushed ahead. Nothing is pulled, and what is not pushed stays. If a part would have to go into a
wall, the push fails. -/
def Box.Push (B : Box I) (hold : (I → Prop) → Prop) (a b : I → Cell) : Prop :=
  ∃ H d, hold H ∧ B.Legal b ∧ b = moved a d (B.Pushed a d H)

/-- The hand holds one part at a time, and only parts that it can touch. -/
def finger (touch : I → Prop) (H : I → Prop) : Prop := ∃ h, touch h ∧ H = fun i => i = h

/-- The hand holds as many parts as it likes at a time, and only parts that it can touch. -/
def hands (touch : I → Prop) (H : I → Prop) : Prop := ∀ i, H i → touch i

/-- What pushes can make of an arrangement. -/
inductive Box.Reach (B : Box I) (hold : (I → Prop) → Prop) (a : I → Cell) : (I → Cell) → Prop
  | stay : B.Reach hold a a
  | push {b c} : B.Reach hold a b → B.Push hold b c → B.Reach hold a c

/-- The box as a mechanism. Its states are the arrangements that pushes reach from a start. -/
def Box.mech (B : Box I) (hold : (I → Prop) → Prop) (start : (I → Cell) → Prop)
    (look : (I → Cell) → P) : Mech P where
  State := { a : I → Cell // ∃ b, start b ∧ B.Reach hold b a }
  step a b := B.Push hold a.1 b.1
  look a := look a.1

/-! ### A hand that can touch everything loses nothing -/

theorem go_flip (c : Cell) (d : Dir) : (c.go d).go d.flip = c := by
  cases d <;> simp [Cell.go, Dir.flip]

theorem flip_go (c : Cell) (d : Dir) : (c.go d.flip).go d = c := by
  cases d <;> simp [Cell.go, Dir.flip]

section back

variable {B : Box I} {a : I → Cell} {d : Dir} {D : I → Prop} {i : I} {c : Cell}

theorem fills_moved (h : D i) : B.Fills (moved a d D) i (c.go d) ↔ B.Fills a i c := by
  have e : moved a d D i = (a i).go d := if_pos h
  unfold Box.Fills
  rw [e]
  have : ∀ p q : Cell, p = q → (B.solid i p ↔ B.solid i q) := fun p q h => by rw [h]
  apply this
  cases d <;> simp only [Cell.go, Cell.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega

theorem fills_still (h : ¬ D i) : B.Fills (moved a d D) i c ↔ B.Fills a i c := by
  have e : moved a d D i = a i := if_neg h
  unfold Box.Fills
  rw [e]

/-- While the parts in `D` are one step ahead of a legal arrangement, pushing some of them back
moves only parts that are ahead. Fewer parts `E` are ahead then, and the arrangement is legal. -/
theorem pull_back (H : I → Prop) (ha : B.Legal a) (hr : B.Legal (moved a d D))
    (sub : ∀ i, H i → D i) : ∃ E : I → Prop,
      (∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i) ∧
      moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) = moved a d E ∧
      B.Legal (moved a d E) := by
  have key : ∀ i, B.Pushed (moved a d D) d.flip H i → D i := by
    intro i p
    induction p with
    | held h => exact sub _ h
    | @next i j c _ f g ih =>
      apply Classical.byContradiction
      intro no
      rw [fills_still no] at g
      have f' : B.Fills a i (c.go d.flip) := by
        rw [← fills_moved (d := d) ih, flip_go]
        exact f
      exact ha.apart i j _ (fun e => no (e ▸ ih)) f' g
  obtain ⟨E, hE⟩ : ∃ E : I → Prop, ∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i :=
    ⟨_, fun _ => Iff.rfl⟩
  have up : ∀ {i c}, E i → B.Fills (moved a d E) i c → B.Fills (moved a d D) i c := by
    intro i c p f
    rw [← flip_go c d] at f ⊢
    rw [fills_moved p] at f
    rw [fills_moved ((hE i).1 p).1]
    exact f
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · funext i
    by_cases p : B.Pushed (moved a d D) d.flip H i
    · have q : D i := key i p
      have r : ¬ E i := fun h => ((hE i).1 h).2 p
      have e : moved a d D i = (a i).go d := if_pos q
      have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        (moved a d D i).go d.flip := if_pos p
      have e'' : moved a d E i = a i := if_neg r
      rw [e', e'', e, go_flip]
    · have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        moved a d D i := if_neg p
      rw [e']
      by_cases q : D i <;> simp [moved, hE, p, q]
  · intro i c f
    by_cases p : E i
    · exact hr.inside i c (up p f)
    · rw [fills_still p] at f
      exact ha.inside i c f
  · have half : ∀ i j c, E i → ¬ E j → i ≠ j → B.Fills (moved a d E) i c →
        B.Fills (moved a d E) j c → False := by
      intro i j c p q ne f g
      rw [fills_still q] at g
      have f' := up p f
      by_cases dj : D j
      · have pj : B.Pushed (moved a d D) d.flip H j :=
          Classical.byContradiction fun no => q ((hE j).2 ⟨dj, no⟩)
        have g' : B.Fills (moved a d D) j (c.go d) := (fills_moved dj).2 g
        exact ((hE i).1 p).2 (.next pj g' (by rw [go_flip]; exact f'))
      · exact hr.apart i j c ne f' ((fills_still dj).2 g)
    intro i j c ne f g
    by_cases p : E i
    · by_cases q : E j
      · rw [← flip_go c d] at f g
        rw [fills_moved p] at f
        rw [fills_moved q] at g
        exact ha.apart i j _ ne f g
      · exact half i j c p q ne f g
    · by_cases q : E j
      · exact half j i c q p ne.symm g f
      · rw [fills_still p] at f
        rw [fills_still q] at g
        exact ha.apart i j _ ne f g

/-- How many members of a list have a property. -/
noncomputable def count (D : I → Prop) (l : List I) : Nat := (l.filter fun i => decide (D i)).length

theorem count_le {D E : I → Prop} (sub : ∀ i, E i → D i) : ∀ l, count E l ≤ count D l
  | [] => Nat.le_refl _
  | i :: l => by
    have := count_le sub l
    unfold count at this ⊢
    by_cases e : E i
    · simp only [List.filter_cons, e, sub i e, decide_True, if_true, List.length_cons]
      omega
    · by_cases d : D i <;>
        simp only [List.filter_cons, e, d, decide_True, decide_False, if_true, List.length_cons,
          Bool.false_eq_true, if_false] <;> omega

theorem count_lt {D E : I → Prop} (sub : ∀ i, E i → D i) {i : I} (yes : D i) (no : ¬ E i) :
    ∀ l, i ∈ l → count E l < count D l
  | j :: l, h => by
    have := count_le sub l
    by_cases e : j = i
    · subst e
      unfold count at this ⊢
      simp only [List.filter_cons, yes, no, decide_True, decide_False, if_true, List.length_cons,
        Bool.false_eq_true, if_false]
      omega
    · have := count_lt sub yes no l ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      unfold count at this ⊢
      by_cases e : E j
      · simp only [List.filter_cons, e, sub j e, decide_True, if_true, List.length_cons]
        omega
      · by_cases d : D j <;>
          simp only [List.filter_cons, e, d, decide_True, decide_False, if_true, List.length_cons,
            Bool.false_eq_true, if_false] <;> omega

/-- One finger brings back all the parts that are ahead, one after the other. -/
theorem bring_back [Listed I] (touch : I → Prop) (all : ∀ i, touch i) (ha : B.Legal a) :
    ∀ n (D : I → Prop), count D Listed.all ≤ n → B.Legal (moved a d D) →
      B.Reach (finger touch) (moved a d D) a := by
  intro n
  induction n with
  | zero =>
    intro D small _
    have none : ∀ i, ¬ D i := fun i yes => by
      have := count_lt (D := D) (E := fun _ => False) (fun _ h => h.elim) yes id _
        (Listed.complete i)
      omega
    have e : moved a d D = a := by
      funext i
      simp [moved, none i]
    rw [e]
    exact .stay
  | succ n ih =>
    intro D small hr
    by_cases some : ∃ i, D i
    · obtain ⟨i, yes⟩ := some
      obtain ⟨E, hE, e, legal⟩ := pull_back (fun j => j = i) ha hr fun j h => h ▸ yes
      have less := count_lt (D := D) (E := E) (fun j h => ((hE j).1 h).1) yes
        (fun h => ((hE i).1 h).2 (.held rfl)) _ (Listed.complete i)
      have rest := ih _ (by omega) legal
      have first : B.Push (finger touch) (moved a d D) (moved a d E) :=
        ⟨_, d.flip, ⟨i, all i, rfl⟩, legal, e.symm⟩
      have join : ∀ {x y z : I → Cell}, B.Push (finger touch) x y → B.Reach (finger touch) y z →
          B.Reach (finger touch) x z := by
        intro x y z s r
        induction r with
        | stay => exact .push .stay s
        | push _ t ih => exact .push ih t
      exact join first rest
    · have e : moved a d D = a := by
        funext i
        exact if_neg fun h => some ⟨i, h⟩
      rw [e]
      exact .stay

end back

/-- Arrangements that pushes reach from a legal start are legal. -/
theorem reach_legal {B : Box I} {hold : (I → Prop) → Prop} {a b : I → Cell} (ha : B.Legal a)
    (r : B.Reach hold a b) : B.Legal b := by
  cases r with
  | stay => exact ha
  | push _ s =>
    obtain ⟨_, _, _, h, _⟩ := s
    exact h

/-- Pushes are steps of the mechanism. -/
theorem reach_play {B : Box I} {hold : (I → Prop) → Prop} {start : (I → Cell) → Prop}
    {look : (I → Cell) → P} {a b : I → Cell} (r : B.Reach hold a b) :
    ∀ ha, ∃ k hb, (B.mech hold start look).Play ⟨a, ha⟩ k ⟨b, hb⟩ := by
  intro ha
  induction r with
  | stay => exact ⟨0, ha, .stay⟩
  | @push b c _ s ih =>
    obtain ⟨k, hb, p⟩ := ih
    have hc : ∃ b, start b ∧ B.Reach hold b c := by
      obtain ⟨b', h, r⟩ := hb
      exact ⟨b', h, .push r s⟩
    have s' : (B.mech hold start look).step ⟨b, hb⟩ ⟨c, hc⟩ := s
    obtain ⟨j, q, _⟩ := Mech.Play.one s'
    exact ⟨k + j, _, p.trans q⟩

/-- **A hand that can touch every part loses nothing.** It holds one part at a time, it only
pushes, and every part that is not pushed stays. Still every push can be taken back, in several
pushes if need be. So there are no dead ends and no move is lost for good. The parts may have any
shape, and there may be any number of them. -/
theorem touch_all [Listed I] (B : Box I) (touch : I → Prop) (all : ∀ i, touch i)
    (start : (I → Cell) → Prop) (ok : ∀ a, start a → B.Legal a) (look : (I → Cell) → P)
    {s t : (B.mech (finger touch) start look).State} {k : Nat}
    (p : (B.mech (finger touch) start look).Play s k t) :
    ∃ j, (B.mech (finger touch) start look).Play t j s := by
  have one : ∀ {s t}, (B.mech (finger touch) start look).step s t →
      ∃ j, (B.mech (finger touch) start look).Play t j s := by
    intro s t h
    obtain ⟨H, d, _, legal, e⟩ := h
    obtain ⟨b, hb, r⟩ := s.2
    have back := bring_back touch all (reach_legal (ok b hb) r) _ (B.Pushed s.1 d H)
      (Nat.le_refl _) (e ▸ legal)
    rw [← e] at back
    obtain ⟨j, _, q⟩ := reach_play (start := start) (look := look) back t.2
    exact ⟨j, q⟩
  induction p with
  | stay => exact ⟨0, .stay⟩
  | still _ h _ ih =>
    obtain ⟨j, q⟩ := ih
    obtain ⟨m, r⟩ := one h
    exact ⟨m + j, r.trans q⟩
  | turn _ h _ ih =>
    obtain ⟨j, q⟩ := ih
    obtain ⟨m, r⟩ := one h
    exact ⟨m + j, r.trans q⟩

/-- **With both hands one push is enough.** If the hands can hold all the parts that have moved,
then every push is taken back by one push. -/
theorem hands_fair (B : Box I) (touch : I → Prop) (all : ∀ i, touch i)
    (start : (I → Cell) → Prop) (ok : ∀ a, start a → B.Legal a) (look : (I → Cell) → P) :
    (B.mech (hands touch) start look).Fair := by
  intro s t ⟨H, d, _, legal, e⟩
  obtain ⟨b, hb, r⟩ := s.2
  have ha := reach_legal (ok b hb) r
  rw [e] at legal
  obtain ⟨E, hE, e', _⟩ := pull_back (B.Pushed s.1 d H) ha legal fun _ h => h
  have back : moved s.1 d E = s.1 := by
    funext i
    exact if_neg fun h => ((hE i).1 h).2 (.held ((hE i).1 h).1)
  refine ⟨B.Pushed s.1 d H, d.flip, fun i _ => all i, ha, ?_⟩
  rw [e, e', back]

end FrictionHolds
