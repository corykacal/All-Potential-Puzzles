-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# The list of stops of a twisty puzzle is complete

A puzzle has pieces of any outline and turns. Turn `i` moves everything in its cap by any angle, as long as
no piece crosses the edge of the cap. A turn can stop at endlessly many angles. Almost none of them help:
an angle is a *match* when the turned pieces leave the cut of some other turn free that reaches into the cap.

**Proved here** (`stop_list_complete`). Take any play of `n` turns by any angles. If at its end every open turn
stands at a match, then the same end is reached by at most `n` turns that all stop at matches. So the list
built by trying matches only, from position to position, misses nothing and keeps every shortest solution.
`every_position` says where all other positions lie: each is a listed position in which some open turns, whose
caps do not meet, were turned further. `turns_together` shows that two such turns can be done in either order,
so turns made at the same moment are covered too. `quiet_step` is the reason why listed positions in which
no two meeting turns are open can be passed without stopping.

**The model.** Points form any type. `rot i a` is the motion of turn `i` by angle `a`. Angles form a group.
`cap i` is the open cap and `off i` the open region outside it, so a point on the cut is in neither. A piece
is any nonempty collection of marked points, and a position says where each marked point is. Nothing is asked
about outlines, depth, number of turns or pieces. A ball with flat or cone-shaped cuts, a real solid whose
pieces stick out, and flat puzzles of overlapping discs are all examples.

**What is written only** (research/universal/stop_lists.md). That a match needs an edge of a piece to land on
the other cut, so that finitely many angles have to be tried. That the list is finite. That a motion in time
with finitely many changes of the turning parts is a play in the sense used here.

**Nearest earlier results.** Counts of shapes by M. Galla and the page of J. Scherphuis for the Helicopter Cube
use a fixed list of angles. No proof that such a list is complete was found.

Lean 4.12, no Mathlib, no other file needed.
-/

namespace StopLists

/-- Turns acting on points. `cap i` is what turn `i` moves, `off i` is what lies strictly outside. -/
structure Turning (Pt Turn Angle : Type) where
  zero : Angle
  add : Angle → Angle → Angle
  rot : Turn → Angle → Pt → Pt
  cap : Turn → Pt → Prop
  off : Turn → Pt → Prop
  rot_zero : ∀ i x, rot i zero x = x
  rot_add : ∀ i a b x, rot i (add a b) x = rot i a (rot i b x)
  rot_cap : ∀ i a x, cap i x → cap i (rot i a x)
  not_both : ∀ i x, cap i x → off i x → False

variable {Pt Turn Angle Piece : Type} {Body : Piece → Type}

/-- A position: where each marked point of each piece is. -/
abbrev Position (Pt : Type) {Piece : Type} (Body : Piece → Type) := (p : Piece) → Body p → Pt

namespace Turning
variable (T : Turning Pt Turn Angle)

/-- Piece `p` lies wholly in the cap of turn `i`. -/
def Inside (i : Turn) (s : Position Pt Body) (p : Piece) : Prop := ∀ b, T.cap i (s p b)
/-- Piece `p` lies wholly outside the cap of turn `i`. -/
def Outside (i : Turn) (s : Position Pt Body) (p : Piece) : Prop := ∀ b, T.off i (s p b)
/-- Turn `i` is open: no piece crosses its cut. -/
def Open (i : Turn) (s : Position Pt Body) : Prop := ∀ p, T.Inside i s p ∨ T.Outside i s p

open Classical in
/-- Turn `i` by angle `a`: every piece in the cap moves, every other piece stays. -/
noncomputable def turn (i : Turn) (a : Angle) (s : Position Pt Body) : Position Pt Body :=
  fun p => if T.Inside i s p then fun b => T.rot i a (s p b) else s p

/-- The two caps do not meet. Then the turns never disturb each other. -/
def Apart (i j : Turn) : Prop := (∀ x, T.cap i x → T.off j x) ∧ (∀ x, T.cap j x → T.off i x)

/-- The pieces in the cap of `i` leave the cut of `j` free. -/
def Clear (i j : Turn) (s : Position Pt Body) : Prop :=
  ∀ p, T.Inside i s p → T.Inside j s p ∨ T.Outside j s p

/-- Turn `i` stands at a match: it leaves the cut of some other turn free whose cap meets its own. -/
def AtMatch (i : Turn) (s : Position Pt Body) : Prop := ∃ j, j ≠ i ∧ ¬ T.Apart i j ∧ T.Clear i j s

/-- A play of `n` turns by any angles. -/
inductive Play : Nat → Position Pt Body → Position Pt Body → Prop
  | start (s) : Play 0 s s
  | step {n s t} (i : Turn) (a : Angle) : Play n s t → T.Open i t → Play (n + 1) s (T.turn i a t)

/-- A play of `n` turns that all stop at matches. -/
inductive ListPlay : Nat → Position Pt Body → Position Pt Body → Prop
  | start (s) : ListPlay 0 s s
  | step {n s t} (i : Turn) (a : Angle) : ListPlay n s t → T.Open i t → T.AtMatch i (T.turn i a t) →
      ListPlay (n + 1) s (T.turn i a t)

variable {T}

theorem Apart.symm {i j : Turn} (h : T.Apart i j) : T.Apart j i := ⟨h.2, h.1⟩

theorem turn_in {i : Turn} {a : Angle} {s : Position Pt Body} {p : Piece} (h : T.Inside i s p) :
    T.turn i a s p = fun b => T.rot i a (s p b) := by
  simp only [turn, if_pos h]

theorem turn_out {i : Turn} {a : Angle} {s : Position Pt Body} {p : Piece} (h : ¬ T.Inside i s p) :
    T.turn i a s p = s p := by
  simp only [turn, if_neg h]

theorem inside_of_eq {i : Turn} {s t : Position Pt Body} {p : Piece} (h : s p = t p) :
    T.Inside i s p → T.Inside i t p := fun k b => h ▸ k b

theorem outside_of_eq {i : Turn} {s t : Position Pt Body} {p : Piece} (h : s p = t p) :
    T.Outside i s p → T.Outside i t p := fun k b => h ▸ k b

section
variable [full : ∀ p, Nonempty (Body p)]

theorem not_in_out {i : Turn} {s : Position Pt Body} {p : Piece} (h : T.Outside i s p) :
    ¬ T.Inside i s p := fun k => by
  obtain ⟨b⟩ := full p
  exact T.not_both i _ (k b) (h b)

omit full in
/-- A piece in one of two caps that do not meet is outside the other. -/
theorem out_of_apart {i j : Turn} {s : Position Pt Body} {p : Piece} (h : T.Apart i j)
    (k : T.Inside i s p) : T.Outside j s p := fun b => h.1 _ (k b)

/-- How a position arises from a listed one: some open turns `i`, whose caps do not meet, were turned on by
`a i`, and now leave no meeting cut free. -/
structure Ahead (y s : Position Pt Body) (a : Turn → Option Angle) : Prop where
  opened : ∀ i t, a i = some t → T.Open i y
  parked : ∀ i t, a i = some t → ¬ T.AtMatch i s
  apart : ∀ i k t u, a i = some t → a k = some u → i ≠ k → T.Apart i k
  moved : ∀ i t, a i = some t → ∀ p, T.Inside i y p → s p = fun b => T.rot i t (y p b)
  still : ∀ p, (∀ i t, a i = some t → ¬ T.Inside i y p) → s p = y p

omit full in
theorem Ahead.cases {y s : Position Pt Body} {a : Turn → Option Angle} (h : T.Ahead y s a) (p : Piece) :
    (∃ k t, a k = some t ∧ T.Inside k y p ∧ T.Inside k s p) ∨
    ((∀ i t, a i = some t → ¬ T.Inside i y p) ∧ s p = y p) := by
  by_cases c : ∃ k t, a k = some t ∧ T.Inside k y p
  · obtain ⟨k, t, hk, hp⟩ := c
    refine Or.inl ⟨k, t, hk, hp, fun b => ?_⟩
    rw [h.moved k t hk p hp]
    exact T.rot_cap k t _ (hp b)
  · have c' : ∀ i t, a i = some t → ¬ T.Inside i y p := fun i t hi hp => c ⟨i, t, hi, hp⟩
    exact Or.inr ⟨c', h.still p c'⟩

/-- An open turn of the later position is open in the listed one and holds the same pieces. -/
theorem Ahead.same {y s : Position Pt Body} {a : Turn → Option Angle} (h : T.Ahead y s a) {i : Turn}
    (hi : T.Open i s ∨ ∃ t, a i = some t) :
    (∀ k t, a k = some t → k ≠ i → T.Apart k i) ∧ T.Open i y ∧ (∀ p, T.Inside i s p ↔ T.Inside i y p) := by
  have ap : ∀ k t, a k = some t → k ≠ i → T.Apart k i := by
    intro k t hk ne
    cases hi with
    | inl o =>
      by_cases c : T.Apart k i
      · exact c
      · exact absurd ⟨i, fun e => ne e.symm, c, fun p _ => o p⟩ (h.parked k t hk)
    | inr e => obtain ⟨u, hu⟩ := e; exact h.apart k i t u hk hu ne
  have iff : ∀ p, T.Inside i s p ↔ T.Inside i y p := by
    intro p
    rcases h.cases p with ⟨k, t, hk, hy, hs⟩ | ⟨_, e⟩
    · by_cases c : k = i
      · subst c; exact ⟨fun _ => hy, fun _ => hs⟩
      · have q := ap k t hk c
        exact ⟨fun z => absurd z (not_in_out (out_of_apart q hs)),
               fun z => absurd z (not_in_out (out_of_apart q hy))⟩
    · exact ⟨inside_of_eq e, inside_of_eq e.symm⟩
  refine ⟨ap, ?_, iff⟩
  cases hi with
  | inr e => obtain ⟨u, hu⟩ := e; exact h.opened i u hu
  | inl o =>
    intro p
    rcases h.cases p with ⟨k, t, hk, hy, _⟩ | ⟨_, e⟩
    · by_cases c : k = i
      · subst c; exact Or.inl hy
      · exact Or.inr (out_of_apart (ap k t hk c) hy)
    · cases o p with
      | inl z => exact Or.inl (inside_of_eq e z)
      | inr z => exact Or.inr (outside_of_eq e z)

open Classical in
/-- Everything in one step: one more turn of the later position is a step in the list or none at all. -/
theorem Ahead.next {y s : Position Pt Body} {a : Turn → Option Angle} (h : T.Ahead y s a) (i : Turn)
    (b : Angle) (o : T.Open i s) :
    (∃ c a', T.Open i y ∧ T.AtMatch i (T.turn i c y) ∧ T.Ahead (T.turn i c y) (T.turn i b s) a') ∨
    (∃ a', T.Ahead y (T.turn i b s) a') := by
  obtain ⟨ap, oy, iff⟩ := h.same (Or.inl o)
  -- the whole angle of turn i since the listed position
  let c : Angle := T.add b ((a i).getD T.zero)
  have whole : ∀ p, T.Inside i y p → T.turn i b s p = fun x => T.rot i c (y p x) := by
    intro p hp
    rw [turn_in ((iff p).2 hp)]
    funext x
    cases e : a i with
    | some t =>
      have := h.moved i t e p hp
      simp only [this, c, e, Option.getD_some, T.rot_add]
    | none =>
      have : s p = y p := h.still p (fun k t hk hk' => by
        have ne : k ≠ i := fun q => by rw [q, e] at hk; cases hk
        exact not_in_out (out_of_apart (ap k t hk ne) hk') hp)
      simp only [this, c, e, Option.getD_none, T.rot_add, T.rot_zero]
  have rest : ∀ p, ¬ T.Inside i y p → T.turn i b s p = s p := fun p hp =>
    turn_out (fun q => hp ((iff p).1 q))
  -- the other parked turns do not notice
  have other : ∀ k t, a k = some t → k ≠ i → ∀ p, T.Inside k y p → ¬ T.Inside i y p :=
    fun k t hk ne p hp => not_in_out (out_of_apart (ap k t hk ne) hp)
  have parked' : ∀ k t, a k = some t → k ≠ i → ¬ T.AtMatch k (T.turn i b s) := by
    intro k t hk ne ⟨j, hj, hn, hc⟩
    refine h.parked k t hk ⟨j, hj, hn, fun p hp => ?_⟩
    have hy : T.Inside k y p := ((h.same (Or.inr ⟨t, hk⟩)).2.2 p).1 hp
    have e : T.turn i b s p = s p := rest p (other k t hk ne p hy)
    cases hc p (inside_of_eq e.symm hp) with
    | inl z => exact Or.inl (inside_of_eq e z)
    | inr z => exact Or.inr (outside_of_eq e z)
  have turned : ∀ p, T.Inside i (T.turn i b s) p → T.Inside i y p := fun p q =>
    Classical.byContradiction fun n => n ((iff p).1 (inside_of_eq (rest p n) q))
  by_cases m : T.AtMatch i (T.turn i b s)
  · left
    have agree : ∀ p, T.Inside i y p → T.turn i c y p = T.turn i b s p := fun p hp => by
      rw [turn_in hp, whole p hp]
    have keep : ∀ p, ¬ T.Inside i y p → T.turn i c y p = y p := fun p hp => turn_out hp
    have back : ∀ p, T.Inside i (T.turn i c y) p → T.Inside i y p := fun p q =>
      Classical.byContradiction fun n => n (inside_of_eq (keep p n) q)
    refine ⟨c, fun k => if k = i then none else a k, oy, ?_, ?_⟩
    · obtain ⟨j, hj, hn, hc⟩ := m
      refine ⟨j, hj, hn, fun p hp => ?_⟩
      have e := agree p (back p hp)
      cases hc p (inside_of_eq e hp) with
      | inl z => exact Or.inl (inside_of_eq e.symm z)
      | inr z => exact Or.inr (outside_of_eq e.symm z)
    · have get : ∀ k t, (if k = i then none else a k) = some t → a k = some t ∧ k ≠ i := by
        intro k t hk
        by_cases q : k = i
        · rw [if_pos q] at hk; cases hk
        · rw [if_neg q] at hk; exact ⟨hk, q⟩
      -- pieces held by another parked turn are the same in both listed positions
      have inK : ∀ k t, a k = some t → k ≠ i → ∀ p, T.Inside k (T.turn i c y) p → T.Inside k y p := by
        intro k t hk ne p q
        by_cases z : T.Inside i y p
        · have : T.Inside i (T.turn i c y) p := fun x => by
            rw [turn_in z]; exact T.rot_cap i c _ (z x)
          exact absurd q (not_in_out (out_of_apart (ap k t hk ne).symm this))
        · exact inside_of_eq (keep p z) q
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k t hk p
        obtain ⟨hk, ne⟩ := get k t hk
        by_cases z : T.Inside i y p
        · refine Or.inr (out_of_apart (ap k t hk ne).symm (fun x => ?_))
          rw [turn_in z]; exact T.rot_cap i c _ (z x)
        · cases h.opened k t hk p with
          | inl w => exact Or.inl (inside_of_eq (keep p z).symm w)
          | inr w => exact Or.inr (outside_of_eq (keep p z).symm w)
      · intro k t hk
        obtain ⟨hk, ne⟩ := get k t hk
        exact parked' k t hk ne
      · intro k l t u hk hl ne
        exact h.apart k l t u (get k t hk).1 (get l u hl).1 ne
      · intro k t hk p hp
        obtain ⟨hk, ne⟩ := get k t hk
        have hy := inK k t hk ne p hp
        have z := other k t hk ne p hy
        rw [rest p z, keep p z]
        exact h.moved k t hk p hy
      · intro p hp
        by_cases z : T.Inside i y p
        · exact (agree p z).symm
        · rw [rest p z, keep p z]
          refine h.still p (fun k t hk q => ?_)
          have ne : k ≠ i := fun e => z (e ▸ q)
          exact hp k t (by rw [if_neg ne]; exact hk) (inside_of_eq (keep p z).symm q)
  · right
    refine ⟨fun k => if k = i then some c else a k, ?_, ?_, ?_, ?_, ?_⟩
    · intro k t hk
      by_cases q : k = i
      · exact q ▸ oy
      · rw [if_neg q] at hk; exact h.opened k t hk
    · intro k t hk
      by_cases q : k = i
      · exact q ▸ m
      · rw [if_neg q] at hk; exact parked' k t hk q
    · intro k l t u hk hl ne
      by_cases q : k = i
      · have r : l ≠ i := fun e => ne (q.trans e.symm)
        rw [if_neg r] at hl
        exact q ▸ (ap l u hl r).symm
      · rw [if_neg q] at hk
        by_cases r : l = i
        · exact r ▸ ap k t hk q
        · rw [if_neg r] at hl; exact h.apart k l t u hk hl ne
    · intro k t hk p hp
      by_cases q : k = i
      · subst q
        rw [if_pos rfl] at hk
        have e : c = t := Option.some.inj hk
        exact e ▸ whole p hp
      · rw [if_neg q] at hk
        rw [rest p (other k t hk q p hp)]
        exact h.moved k t hk p hp
    · intro p hp
      have z : ¬ T.Inside i y p := hp i c (if_pos rfl)
      rw [rest p z]
      refine h.still p (fun k t hk q => ?_)
      have ne : k ≠ i := fun e => z (e ▸ q)
      exact hp k t (by rw [if_neg ne]; exact hk) q

/-- **Where all positions lie.** After any `n` turns by any angles the puzzle is in a listed position, reached
by at most `n` listed turns, in which some open turns were turned on. The caps of those turns do not meet. -/
theorem every_position {n : Nat} {s t : Position Pt Body} (h : T.Play n s t) :
    ∃ m, m ≤ n ∧ ∃ y a, T.ListPlay m s y ∧ T.Ahead y t a := by
  induction h with
  | start s =>
    exact ⟨0, Nat.le_refl 0, s, fun _ => none, .start s,
      ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
       fun _ _ h => (nomatch h), fun _ _ => rfl⟩⟩
  | step i b _ o ih =>
    obtain ⟨m, hm, y, a, hp, ha⟩ := ih
    rcases ha.next i b o with ⟨c, a', oy, mt, ha'⟩ | ⟨a', ha'⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm, _, a', .step i c hp oy mt, ha'⟩
    · exact ⟨m, Nat.le_succ_of_le hm, y, a', hp, ha'⟩

/-- **The list is complete and keeps shortest solutions.** If every open turn of the end stands at a match, then
any play of `n` turns by any angles can be replaced by at most `n` turns that all stop at matches. -/
theorem stop_list_complete {n : Nat} {s t : Position Pt Body} (h : T.Play n s t)
    (settled : ∀ i, T.Open i t → T.AtMatch i t) : ∃ m, m ≤ n ∧ T.ListPlay m s t := by
  obtain ⟨m, hm, y, a, hp, ha⟩ := every_position h
  have none : ∀ i u, a i = some u → False := by
    intro i u hi
    have o : T.Open i t := fun p => by
      obtain ⟨_, oy, iff⟩ := ha.same (Or.inr ⟨u, hi⟩)
      cases oy p with
      | inl z => exact Or.inl ((iff p).2 z)
      | inr z =>
        rcases ha.cases p with ⟨k, w, hk, _, hs⟩ | ⟨_, e⟩
        · by_cases c : k = i
          · subst c; exact Or.inl hs
          · exact Or.inr (out_of_apart (ha.apart k i w u hk hi c) hs)
        · exact Or.inr (outside_of_eq e.symm z)
    exact ha.parked i u hi (settled i o)
  have e : t = y := funext fun p => ha.still p (fun i u hi => (none i u hi).elim)
  exact ⟨m, hm, e ▸ hp⟩

omit full in
/-- A turn does not touch another one whose cap does not meet its own. -/
theorem open_after {i j : Turn} {a : Angle} {s : Position Pt Body} (h : T.Apart i j) :
    T.Open j (T.turn i a s) ↔ T.Open j s := by
  have key : ∀ p, (T.Inside j (T.turn i a s) p ∨ T.Outside j (T.turn i a s) p) ↔
      (T.Inside j s p ∨ T.Outside j s p) := by
    intro p
    by_cases c : T.Inside i s p
    · refine ⟨fun _ => Or.inr (out_of_apart h c), fun _ => Or.inr (out_of_apart h (fun x => ?_))⟩
      rw [turn_in c]; exact T.rot_cap i a _ (c x)
    · have e : T.turn i a s p = s p := turn_out c
      exact ⟨fun q => q.elim (fun z => Or.inl (inside_of_eq e z)) (fun z => Or.inr (outside_of_eq e z)),
        fun q => q.elim (fun z => Or.inl (inside_of_eq e.symm z)) (fun z => Or.inr (outside_of_eq e.symm z))⟩
  exact ⟨fun q p => (key p).1 (q p), fun q p => (key p).2 (q p)⟩

/-- **Turns made together.** Two turns whose caps do not meet give the same position in either order. -/
theorem turns_together {i j : Turn} (a b : Angle) (s : Position Pt Body) (h : T.Apart i j) :
    T.turn i a (T.turn j b s) = T.turn j b (T.turn i a s) := by
  have one : ∀ {i j : Turn} (a b : Angle), T.Apart i j → ∀ p, T.Inside i s p →
      T.turn i a (T.turn j b s) p = T.turn j b (T.turn i a s) p := by
    intro i j a b h p c
    have nj : ¬ T.Inside j s p := not_in_out (out_of_apart h c)
    have e1 : T.turn j b s p = s p := turn_out nj
    have c1 : T.Inside i (T.turn j b s) p := inside_of_eq e1.symm c
    have c2 : T.Inside i (T.turn i a s) p := fun x => by rw [turn_in c]; exact T.rot_cap i a _ (c x)
    have n2 : ¬ T.Inside j (T.turn i a s) p := not_in_out (out_of_apart h c2)
    rw [turn_in c1, turn_out n2, turn_in c, e1]
  funext p
  by_cases c : T.Inside i s p
  · exact one a b h p c
  · by_cases d : T.Inside j s p
    · exact (one b a h.symm p d).symm
    · have e1 : T.turn j b s p = s p := turn_out d
      have e2 : T.turn i a s p = s p := turn_out c
      rw [turn_out (fun z => c (inside_of_eq e1 z)), turn_out (fun z => d (inside_of_eq e2 z)), e1, e2]

/-- Two open turns whose caps meet: here a play can change over from one to the other. -/
def Branch (T : Turning Pt Turn Angle) (s : Position Pt Body) : Prop :=
  ∃ i j, i ≠ j ∧ ¬ T.Apart i j ∧ T.Open i s ∧ T.Open j s

omit full in
/-- **Nothing happens away from the branches.** If a turn leads from one position that is no branch to another,
then exactly the same turns are open before and after. -/
theorem quiet_step {i : Turn} {a : Angle} {s : Position Pt Body} (o : T.Open i s)
    (h : ¬ T.Branch s) (h' : ¬ T.Branch (T.turn i a s)) (k : Turn) :
    T.Open k (T.turn i a s) ↔ T.Open k s := by
  have oi : T.Open i (T.turn i a s) := fun p => by
    by_cases c : T.Inside i s p
    · exact Or.inl (fun x => by rw [turn_in c]; exact T.rot_cap i a _ (c x))
    · have e : T.turn i a s p = s p := turn_out c
      exact Or.inr (outside_of_eq e.symm ((o p).resolve_left c))
  by_cases e : k = i
  · subst e; exact ⟨fun _ => o, fun _ => oi⟩
  · by_cases c : T.Apart i k
    · exact open_after c
    · exact ⟨fun q => (h' ⟨i, k, fun z => e z.symm, c, oi, q⟩).elim,
             fun q => (h ⟨i, k, fun z => e z.symm, c, o, q⟩).elim⟩

end
end Turning

#print axioms Turning.stop_list_complete
#print axioms Turning.every_position
#print axioms Turning.turns_together
#print axioms Turning.quiet_step

end StopLists
