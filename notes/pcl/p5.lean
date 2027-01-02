-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Plays with counted moves -/

section Count

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The moves that the card `on` allows: one rule with a hole in the card joins `x` and `y`. -/
def Tray.Moves (T : Tray n) (on : Fin T.E → Prop) (x y : Fin n → Nat) : Prop :=
  ∃ j, on j ∧ (T.rule j).Joins x y

theorem half {a : Int} {k : Nat} (h : a / 2 = k) : (a / 2).toNat = k := by
  rw [h]
  rfl

/-- A step that changes the places shown is a move of one rule with a hole in the card. This also
covers steps in which several parts move together. -/
theorem slide_rule {t u : State n} (ot : Ok T on t) (ou : Ok T on u) (s : Slide (arr t) (arr u))
    (new : reads u ≠ reads t) : T.Moves on (reads t) (reads u) := by
  obtain ⟨dx, dy, dz, one, each⟩ := s
  obtain ⟨i, hi⟩ : ∃ i, reads u i ≠ reads t i := Classical.byContradiction fun no =>
    new (funext fun i => Classical.byContradiction fun h => no ⟨i, h⟩)
  have oi : u.o i ≠ t.o i := fun e => hi (by simp only [reads, e])
  have sl : ∀ k, u.o k = t.o k ∨ u.o k = t.o k + dy := fun k => by
    rcases each (.slider k) with e | e
    · exact .inl (congrArg Place.y e)
    · exact .inr (congrArg Place.y e)
  have si : (0 : Int) = 0 + dx ∧ (0 : Int) = 0 + dz := by
    rcases each (.slider i) with e | e
    · exact absurd (congrArg Place.y e) oi
    · exact ⟨congrArg Place.x e, congrArg Place.z e⟩
  have sb : u.X = t.X ∧ u.h = t.h := by
    rcases each .bar with e | e
    · exact ⟨congrArg Place.x e, congrArg Place.z e⟩
    · have : (0 : Int) = 0 + dy := congrArg Place.y e
      omega
  rcases ot.held with ⟨h1, even⟩ | ⟨h0, j, oj, ej, pt⟩
  · rcases ou.held with ⟨_, even'⟩ | ⟨h0, _⟩
    · have := even i
      have := even' i
      have := sl i
      omega
    · omega
  · rcases ou.held with ⟨h1, _⟩ | ⟨_, j', _, ej', pu⟩
    · omega
    have e : j' = j := Fin.ext (by omega)
    subst e
    have others : ∀ k, k ≠ (T.rule j').who → u.o k = t.o k ∧ (T.rule j').ok k (reads t k) := by
      intro k hk
      obtain ⟨a, ha, oka⟩ := (pt k).2 hk
      obtain ⟨b, hb, _⟩ := (pu k).2 hk
      have := sl k
      have r : reads t k = a := half (by omega)
      exact ⟨by omega, r ▸ oka⟩
    have w : i = (T.rule j').who := Classical.byContradiction fun h => oi (others i h).1
    refine ⟨j', oj, fun k hk => ⟨by simp only [reads, (others k hk).1], (others k hk).2⟩, ?_⟩
    have a := (pt _).1 rfl
    have b := (pu _).1 rfl
    have c := sl (T.rule j').who
    rw [w] at hi
    have hi : u.o (T.rule j').who / 2 ≠ t.o (T.rule j').who / 2 := fun e =>
      hi (by simp only [reads, e])
    rcases (show (t.o (T.rule j').who / 2 = (T.rule j').low ∧
        u.o (T.rule j').who / 2 = ((T.rule j').low + 1 : Nat)) ∨
        (t.o (T.rule j').who / 2 = ((T.rule j').low + 1 : Nat) ∧
        u.o (T.rule j').who / 2 = (T.rule j').low) by omega) with h | h
    · exact .inl ⟨half h.1, half h.2⟩
    · exact .inr ⟨half h.1, half h.2⟩

/-- Every play follows the rules, and its visible steps are their moves, one for one. -/
theorem play_route {t : State n} (ot : Ok T on t) {k : Nat} {b : Part n → Place}
    (p : LevelPlay T.room (T.shape on) (arr t) k b) :
    ∃ u, Ok T on u ∧ b = arr u ∧ Route (T.Moves on) (reads t) k (reads u) := by
  induction p with
  | stay _ => exact ⟨t, ot, rfl, .stay⟩
  | hidden _ s l same ih =>
    obtain ⟨u, _, rfl, r⟩ := ih
    obtain ⟨v, ov, rfl⟩ := (legal_iff _).1 l
    have same : reads v = reads u := same
    exact ⟨v, ov, rfl, same ▸ r⟩
  | visible _ s l new ih =>
    obtain ⟨u, ou, rfl, r⟩ := ih
    obtain ⟨v, ov, rfl⟩ := (legal_iff _).1 l
    exact ⟨v, ov, rfl, r.move (slide_rule ou ov s new)⟩

theorem Quiet.play {t u : State n} (h : Quiet T on t u) {a : Part n → Place} {k : Nat}
    (p : LevelPlay T.room (T.shape on) a k (arr t)) : LevelPlay T.room (T.shape on) a k (arr u) := by
  induction h with
  | start _ => exact p
  | step _ near ok same ih => exact .hidden ih near.slide (ok_legal ok) same

/-- One visible step at a dock, with the bar at home before and after. -/
theorem cross {t u : State n} (ot : Ok T on t) (ou : Ok T on u) (near : Near t u)
    (new : reads u ≠ reads t) {a : Part n → Place} {k : Nat}
    (p : LevelPlay T.room (T.shape on) a k (arr (home (reads t)))) :
    LevelPlay T.room (T.shape on) a (k + 1) (arr (home (reads u))) :=
  (to_home ou).play (.visible ((to_home ot).symm.play p) near.slide (ok_legal ou) new)

/-- The bar is down in the dock of the rule `e`, and the slider of this rule has come `c` cells
from its lower place. -/
def docked (e : Rule n) (X : Int) (x : Fin n → Nat) (c : Int) : State n :=
  ⟨fun i => if i = e.who then 2 * (e.low : Int) + c else 2 * (x i : Int), X, 0⟩

theorem docked_ok {j : Fin T.E} (oj : on j) {x : Fin n → Nat} (hx : ∀ i, x i < T.m i)
    (others : ∀ i, i ≠ (T.rule j).who → (T.rule j).ok i (x i)) {c : Int} (c0 : 0 ≤ c)
    (c2 : c ≤ 2) : Ok T on (docked (T.rule j) (3 * (j.val : Int)) x c) := by
  have hj := j.isLt
  have inside := T.inside j
  refine ⟨fun i => ?_, fun i => ?_, by simp only [docked]; omega, by simp only [docked]; omega,
    fun _ => by simp only [docked]; omega, .inr ⟨rfl, j, oj, rfl, fun i => ?_⟩⟩
  · simp only [docked]
    split <;> omega
  · have := hx i
    simp only [docked]
    split
    · rename_i w
      rw [w]
      omega
    · omega
  · simp only [docked]
    split
    · rename_i w
      exact ⟨fun _ => by omega, fun no => absurd w no⟩
    · rename_i w
      exact ⟨fun yes => absurd yes w, fun _ => ⟨x i, rfl, others i w⟩⟩

theorem docked_reads (e : Rule n) (X : Int) {x y : Fin n → Nat} {c : Int} {k : Nat}
    (hc : (2 * (e.low : Int) + c) / 2 = k) (w : y e.who = k) (r : ∀ i, i ≠ e.who → y i = x i) :
    reads (docked e X x c) = y := by
  funext i
  simp only [reads, docked]
  split
  · rename_i h
    rw [h, w]
    exact half hc
  · rename_i h
    rw [r i h]
    exact half (by omega)

/-- Every allowed move can be played with one visible step. -/
theorem rule_play {x y : Fin n → Nat} (hx : ∀ i, x i < T.m i) (m : T.Moves on x y) :
    (∀ i, y i < T.m i) ∧ ∀ {a : Part n → Place} {k : Nat},
      LevelPlay T.room (T.shape on) a k (arr (home x)) →
      LevelPlay T.room (T.shape on) a (k + 1) (arr (home y)) := by
  obtain ⟨j, oj, rest, ends⟩ := m
  have inside := T.inside j
  refine ⟨fun i => ?_, fun {a k} p => ?_⟩
  · by_cases w : i = (T.rule j).who
    · rw [w]
      omega
    · rw [(rest i w).1]
      exact hx i
  have ok1 := docked_ok (c := 1) oj hx (fun i w => (rest i w).2) (by omega) (by omega)
  have ok2 := docked_ok (c := 2) oj hx (fun i w => (rest i w).2) (by omega) (by omega)
  have near : Near (docked (T.rule j) (3 * (j.val : Int)) x 1)
      (docked (T.rule j) (3 * (j.val : Int)) x 2) := by
    refine near_slider (T.rule j).who rfl rfl ?_ fun i hi => ?_
    · simp only [docked, if_true]
      omega
    · simp only [docked, if_neg hi]
  have new : x ≠ y := fun e => by
    subst e
    omega
  rcases ends with ⟨xl, yl⟩ | ⟨xl, yl⟩
  · have r1 : reads (docked (T.rule j) (3 * (j.val : Int)) x 1) = x :=
      docked_reads _ _ (by omega) xl fun _ _ => rfl
    have r2 : reads (docked (T.rule j) (3 * (j.val : Int)) x 2) = y :=
      docked_reads _ _ (by omega) yl fun i hi => (rest i hi).1
    have c := cross (a := a) (k := k) ok1 ok2 near (by rw [r1, r2]; exact new.symm)
    rw [r1, r2] at c
    exact c p
  · have r1 : reads (docked (T.rule j) (3 * (j.val : Int)) x 1) = y :=
      docked_reads _ _ (by omega) yl fun i hi => (rest i hi).1
    have r2 : reads (docked (T.rule j) (3 * (j.val : Int)) x 2) = x :=
      docked_reads _ _ (by omega) xl fun _ _ => rfl
    have c := cross (a := a) (k := k) ok2 ok1 near.symm (by rw [r1, r2]; exact new.symm)
    rw [r1, r2] at c
    exact c p

theorem route_play {x y : Fin n → Nat} (hx : ∀ i, x i < T.m i) {k : Nat}
    (r : Route (T.Moves on) x k y) {a : Part n → Place}
    (p : LevelPlay T.room (T.shape on) a 0 (arr (home x))) :
    (∀ i, y i < T.m i) ∧ LevelPlay T.room (T.shape on) a k (arr (home y)) := by
  induction r with
  | stay => exact ⟨hx, p⟩
  | move _ m ih =>
    have c := rule_play ih.1 m
    exact ⟨c.1, c.2 ih.2⟩

theorem reads_lt {t : State n} (ok : Ok T on t) (i : Fin n) : reads t i < T.m i := by
  have h0 := ok.o0 i
  have h1 := ok.o1 i
  have := Int.toNat_of_nonneg (show 0 ≤ t.o i / 2 by omega)
  simp only [reads]
  omega

/-- **The tray plays its rules.** Take two arrangements `a` and `b` of the parts of the tray with
the card `on`. There is a play from `a` to `b` with exactly `k` visible moves when and only when
`k` moves of the rules with a hole in the card lead from the places shown in `a` to the places shown
in `b`. The parts slide and do not turn, so the bar stays level. -/
theorem Tray.plays (T : Tray n) (on : Fin T.E → Prop) {a b : Part n → Place}
    (la : Legal T.room (T.shape on) a) (lb : Legal T.room (T.shape on) b) (k : Nat) :
    LevelPlay T.room (T.shape on) a k b ↔ Route (T.Moves on) (shown a) k (shown b) := by
  obtain ⟨t, ot, rfl⟩ := (legal_iff a).1 la
  obtain ⟨u, ou, rfl⟩ := (legal_iff b).1 lb
  constructor
  · intro p
    obtain ⟨v, _, e, r⟩ := play_route ot p
    have e : reads u = reads v := congrArg shown e
    rw [shown_arr, shown_arr, e]
    exact r
  · intro r
    have start := (to_home ot).play (.stay (ok_legal ot))
    exact (to_home ou).symm.play (route_play (reads_lt ot) r start).2

end Count

