-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace SelfMovers
open Motion

variable {P Q I H : Type}

/-! ### One clock is enough -/

/-- One pull of a turning shaft. It brings the plate `plate` to the place `to`. If there is a hook,
then the pull takes hold only while one other plate is in the given place. -/
structure Pull (I : Type) where
  plate : I
  to : Bool
  hook : Option (I × Bool)

/-- Does the pull take hold? -/
def Pull.holds (p : Pull I) (x : I → Bool) : Prop := ∀ j b, p.hook = some (j, b) → x j = b

open Classical in
noncomputable def Pull.run (p : Pull I) (x : I → Bool) : I → Bool :=
  fun i => if i = p.plate ∧ p.holds x then p.to else x i

/-- One turn of the shaft. Its pulls come one after another, always in the same order. -/
noncomputable def turn : List (Pull I) → (I → Bool) → I → Bool
  | [], x => x
  | p :: l, x => turn l (p.run x)

theorem turn_append : ∀ (l m : List (Pull I)) (x : I → Bool),
    turn (l ++ m) x = turn m (turn l x)
  | [], _, _ => rfl
  | p :: l, m, x => turn_append l m (p.run x)

theorem turn_keep : ∀ (l : List (Pull I)) (x : I → Bool) (i : I), (∀ p ∈ l, p.plate ≠ i) →
    turn l x i = x i
  | [], _, _, _ => rfl
  | p :: l, x, i, h => by
    rw [turn, turn_keep l _ i fun q m => h q (List.mem_cons_of_mem _ m), Pull.run,
      if_neg fun e => h p (List.mem_cons_self _ _) e.1.symm]

/-- The plates of the box, one test plate, and a note plate for every plate of the box. -/
abbrev More (I : Type) := I ⊕ Option I

/-- The test plate is set, and it is taken back if some plate of the box is not as in `w`. -/
def test (w : I → Bool) (is : List I) : List (Pull (More I)) :=
  is.map fun i => ⟨.inr none, false, some (.inl i, !w i)⟩

/-- If the test plate is set, then the notes take the values `v`. -/
def note (v : I → Bool) (is : List I) : List (Pull (More I)) :=
  is.map fun i => ⟨.inr (some i), v i, some (.inr none, true)⟩

/-- All arrangements are tried one after another. -/
def record (f : (I → Bool) → I → Bool) (is : List I) : List (I → Bool) → List (Pull (More I))
  | [] => []
  | w :: ws => (⟨.inr none, true, none⟩ :: test w is) ++ (note (f w) is ++ record f is ws)

/-- The plates of the box follow the notes. -/
def copy : List I → List (Pull (More I))
  | [] => []
  | i :: is => ⟨.inl i, true, some (.inr (some i), true)⟩ ::
      ⟨.inl i, false, some (.inr (some i), false)⟩ :: copy is

theorem test_value (w : I → Bool) : ∀ (is : List I) (x : More I → Bool),
    turn (test w is) x (.inr none) = true ↔
      x (.inr none) = true ∧ ∀ i ∈ is, x (.inl i) = w i
  | [], x => by simp [test, turn]
  | i :: is, x => by
    have keep : ∀ j, (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inl j) = x (.inl j) :=
      fun j => if_neg fun e => by cases e.1
    have ih := test_value w is (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x)
    simp only [keep] at ih
    rw [show test w (i :: is) = ⟨.inr none, false, some (.inl i, !w i)⟩ :: test w is from rfl, turn,
      ih]
    by_cases e : x (.inl i) = w i
    · have : (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inr none) = x (.inr none) :=
        if_neg fun h => by
          have := h.2 (.inl i) (!w i) rfl
          rw [e] at this
          cases hw : w i <;> simp [hw] at this
      rw [this]
      simp [e]
    · have : (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inr none) = false :=
        if_pos ⟨rfl, fun j b h => by
          cases h
          cases hw : w i <;> cases hx : x (.inl i) <;> simp_all⟩
      rw [this]
      simp [e]

theorem note_value (v : I → Bool) (i : I) : ∀ (is : List I) (x : More I → Bool),
    (x (.inr none) = true → i ∈ is → turn (note v is) x (.inr (some i)) = v i) ∧
    (x (.inr none) = false ∨ i ∉ is → turn (note v is) x (.inr (some i)) = x (.inr (some i)))
  | [], x => ⟨fun _ m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | j :: is, x => by
    have keep : (Pull.run ⟨.inr (some j), v j, some (.inr none, true)⟩ x) (.inr none) =
        x (.inr none) := if_neg fun e => by cases e.1
    obtain ⟨ih, ih'⟩ := note_value v i is (Pull.run ⟨.inr (some j), v j, some (.inr none, true)⟩ x)
    rw [keep] at ih ih'
    rw [show note v (j :: is) = ⟨.inr (some j), v j, some (.inr none, true)⟩ :: note v is from rfl,
      turn]
    constructor
    · intro t m
      by_cases m' : i ∈ is
      · exact ih t m'
      · rcases List.mem_cons.1 m with e | m
        · subst e
          rw [ih' (.inr m')]
          exact if_pos ⟨rfl, fun a b h => by cases h; exact t⟩
        · exact absurd m m'
    · intro h
      rw [ih' (h.imp id fun m m' => m (List.mem_cons_of_mem _ m'))]
      refine if_neg fun e => ?_
      rcases h with h | h
      · have := e.2 (.inr none) true rfl
        rw [h] at this
        cases this
      · have := e.1
        simp only [Sum.inr.injEq, Option.some.injEq] at this
        exact h (this ▸ List.mem_cons_self _ _)

theorem record_keep (f : (I → Bool) → I → Bool) (is : List I) (i : I) :
    ∀ (ws : List (I → Bool)) (x : More I → Bool),
      turn (record f is ws) x (.inl i) = x (.inl i) := by
  intro ws x
  refine turn_keep _ _ _ ?_
  induction ws with
  | nil => intro p m; cases m
  | cons w ws ih =>
    intro p m e
    simp only [record, test, note, List.mem_append, List.mem_cons, List.mem_map] at m
    rcases m with (m | ⟨_, _, m⟩) | ⟨_, _, m⟩ | m
    · rw [m] at e; cases e
    · rw [← m] at e; cases e
    · rw [← m] at e; cases e
    · exact ih p m e

theorem record_value (f : (I → Bool) → I → Bool) (is : List I) (every : ∀ i, i ∈ is) (i : I) :
    ∀ (ws : List (I → Bool)) (x : More I → Bool),
    ((fun j => x (.inl j)) ∈ ws →
      turn (record f is ws) x (.inr (some i)) = f (fun j => x (.inl j)) i) ∧
    ((fun j => x (.inl j)) ∉ ws →
      turn (record f is ws) x (.inr (some i)) = x (.inr (some i)))
  | [], x => ⟨fun m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | w :: ws, x => by
    have one := record_keep f is (ws := [w])
    have split : turn (record f is (w :: ws)) x =
        turn (record f is ws) (turn (record f is [w]) x) := by
      rw [← turn_append]
      simp only [record, List.append_assoc, List.append_nil]
    -- the value after the first arrangement has been tried
    have val : ((fun j => x (.inl j)) = w →
          turn (record f is [w]) x (.inr (some i)) = f w i) ∧
        ((fun j => x (.inl j)) ≠ w →
          turn (record f is [w]) x (.inr (some i)) = x (.inr (some i))) := by
      have e : record f is [w] = (⟨.inr none, true, none⟩ :: test w is) ++ note (f w) is := by
        simp only [record, List.append_nil]
      rw [e, turn_append]
      generalize hy : turn (⟨.inr none, true, none⟩ :: test w is) x = y
      have low : y (.inr (some i)) = x (.inr (some i)) := by
        rw [← hy]
        refine turn_keep _ _ _ ?_
        intro p m e
        simp only [test, List.mem_cons, List.mem_map] at m
        rcases m with m | ⟨_, _, m⟩
        · rw [m] at e; cases e
        · rw [← m] at e; cases e
      have tst : y (.inr none) = true ↔ ∀ j ∈ is, x (.inl j) = w j := by
        rw [← hy, turn, test_value]
        have a : (Pull.run ⟨.inr none, true, none⟩ x) (.inr none) = true :=
          if_pos ⟨rfl, fun _ _ h => by cases h⟩
        have b : ∀ j, (Pull.run ⟨.inr none, true, none⟩ x) (.inl j) = x (.inl j) :=
          fun j => if_neg fun e => by cases e.1
        simp only [a, b, true_and]
      have n := note_value (f w) i is y
      constructor
      · intro same
        exact n.1 (tst.2 fun j _ => congrFun same j) (every i)
      · intro ne
        rw [n.2 (.inl ?_), low]
        cases hh : y (.inr none) with
        | false => rfl
        | true => exact absurd (funext fun j => tst.1 hh j (every j)) ne
    have same : (fun j => turn (record f is [w]) x (.inl j)) = fun j => x (.inl j) :=
      funext fun j => one j x
    obtain ⟨ih, ih'⟩ := record_value f is every i ws (turn (record f is [w]) x)
    rw [same] at ih ih'
    rw [split]
    by_cases m : (fun j => x (.inl j)) ∈ ws
    · exact ⟨fun _ => ih m, fun h => absurd (List.mem_cons_of_mem _ m) h⟩
    · rw [ih' m]
      constructor
      · intro h
        rcases List.mem_cons.1 h with e | h
        · rw [val.1 e, e]
        · exact absurd h m
      · intro h
        exact val.2 fun e => h (e ▸ List.mem_cons_self _ _)

theorem copy_value (i : I) : ∀ (is : List I) (x : More I → Bool),
    (i ∈ is → turn (copy is) x (.inl i) = x (.inr (some i))) ∧
    (i ∉ is → turn (copy is) x (.inl i) = x (.inl i))
  | [], x => ⟨fun m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | j :: is, x => by
    let p : Pull (More I) := ⟨.inl j, true, some (.inr (some j), true)⟩
    let q : Pull (More I) := ⟨.inl j, false, some (.inr (some j), false)⟩
    have keep : ∀ k, (q.run (p.run x)) (.inr (some k)) = x (.inr (some k)) := fun k =>
      (if_neg fun e => by cases e.1).trans (if_neg fun e => by cases e.1)
    have own : (q.run (p.run x)) (.inl j) = x (.inr (some j)) := by
      have k : p.run x (.inr (some j)) = x (.inr (some j)) := if_neg fun e => by cases e.1
      cases v : x (.inr (some j)) with
      | true =>
        refine (if_neg fun e => ?_).trans (if_pos ⟨rfl, fun a b h => by cases h; exact v⟩)
        have := e.2 (.inr (some j)) false rfl
        rw [k, v] at this
        cases this
      | false => exact if_pos ⟨rfl, fun a b h => by cases h; exact k.trans v⟩
    have far : i ≠ j → (q.run (p.run x)) (.inl i) = x (.inl i) := fun ne =>
      (if_neg fun e => ne (Sum.inl.inj e.1)).trans (if_neg fun e => ne (Sum.inl.inj e.1))
    obtain ⟨ih, ih'⟩ := copy_value i is (q.run (p.run x))
    rw [show copy (j :: is) = p :: q :: copy is from rfl, turn, turn]
    constructor
    · intro m
      by_cases m' : i ∈ is
      · rw [ih m', keep]
      · rcases List.mem_cons.1 m with e | m
        · rw [ih' m', e, own]
        · exact absurd m m'
    · intro m
      rw [ih' fun h => m (List.mem_cons_of_mem _ h), far fun e => m (e ▸ List.mem_cons_self _ _)]

/-- All ways to arrange the plates of a list, the others being out. -/
def arrangements [DecidableEq I] : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: is => arrangements is ++ (arrangements is).map fun x j => if j = i then true else x j

theorem arrangements_mem [DecidableEq I] (x : I → Bool) : ∀ is : List I,
    (fun j => x j && decide (j ∈ is)) ∈ arrangements is
  | [] => by simp [arrangements]
  | i :: is => by
    have ih := arrangements_mem x is
    rw [arrangements, List.mem_append]
    by_cases h : (fun j => x j && decide (j ∈ i :: is)) = fun j => x j && decide (j ∈ is)
    · rw [h]; exact .inl ih
    · right
      rw [List.mem_map]
      refine ⟨_, ih, funext fun j => ?_⟩
      have xi : x i = true := by
        cases v : x i with
        | true => rfl
        | false =>
          refine absurd (funext fun j => ?_) h
          by_cases e : j = i
          · rw [e, v]; rfl
          · simp [e]
      by_cases e : j = i
      · rw [e, xi]; simp
      · simp [e]

/-- **Every change of finitely many plates is one turn of a shaft.** Let `f` be any rule that says
where all plates should go. There is one fixed list of pulls that does it, whatever the arrangement
is. Every pull moves one plate and has at most one hook. The hidden plates are one test plate and
one note plate for every plate of the box, and it does not matter how they stand before. -/
theorem every_turn [Listed I] (f : (I → Bool) → I → Bool) :
    ∃ l : List (Pull (More I)), ∀ x i, turn l x (.inl i) = f (fun j => x (.inl j)) i := by
  have : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  let is : List I := Listed.all
  have every : ∀ i, i ∈ is := Listed.complete
  have all : ∀ x : I → Bool, x ∈ arrangements is := by
    intro x
    have h := arrangements_mem x is
    have e : (fun j => x j && decide (j ∈ is)) = x := funext fun j => by simp [every j]
    rwa [e] at h
  refine ⟨record f is (arrangements is) ++ copy is, fun x i => ?_⟩
  rw [turn_append, (copy_value i is _).1 (every i)]
  exact (record_value f is every i _ x).1 (all _)

/-- **A shaft needs hooks.** If no pull has a hook, then a turn leaves a plate as it is or brings it
always to the same place. So it cannot even push one plate in and out by turns. -/
theorem hook_needed : ∀ (l : List (Pull I)), (∀ p ∈ l, p.hook = none) → ∀ i,
    (∀ x, turn l x i = x i) ∨ ∃ b, ∀ x, turn l x i = b
  | [], _, _ => .inl fun _ => rfl
  | p :: l, h, i => by
    have free : ∀ x, p.holds x := fun x j b e => by
      rw [h p (List.mem_cons_self _ _)] at e
      cases e
    rcases hook_needed l (fun q m => h q (List.mem_cons_of_mem _ m)) i with k | ⟨b, k⟩
    · by_cases e : i = p.plate
      · exact .inr ⟨p.to, fun x => by rw [turn, k]; exact if_pos ⟨e, free x⟩⟩
      · exact .inl fun x => by rw [turn, k]; exact if_neg fun h => e h.1
    · exact .inr ⟨b, fun x => by rw [turn, k]⟩

/-- A box of plates with two places each. `ok` says which arrangements the solid parts allow, and
`step` is what the player can do. It may be a box with a latch or without one. -/
structure Plates (I Q : Type) where
  ok : (I → Bool) → Prop
  step : (I → Bool) → (I → Bool) → Prop
  look : (I → Bool) → Q

def Plates.mech (B : Plates I Q) : Mech Q :=
  ⟨{ x // B.ok x }, fun a b => B.step a.1 b.1, fun a => B.look a.1⟩

/-- The plates of the box without the hidden ones. -/
def front (x : I ⊕ H → Bool) : I → Bool := fun i => x (.inl i)

/-- An arrangement of the box together with one of the hidden plates. -/
def both (x : I → Bool) (y : H → Bool) : I ⊕ H → Bool
  | .inl i => x i
  | .inr j => y j

/-- The box with a shaft that turns by itself. At every tick the shaft makes one turn and pulls. The
player can do what he could do before. The hidden plates are loose, so he may also shake them into
any arrangement. -/
noncomputable def Plates.driven (B : Plates I Q) (l : List (Pull (I ⊕ H)))
    (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))) (see : Q → P) : Timed P where
  State := { x : I ⊕ H → Bool // B.ok (front x) }
  act := fun a b => B.step (front a.1) (front b.1) ∨ front a.1 = front b.1
  tick := fun a => ⟨turn l a.1, keeps a.1 a.2⟩
  look := fun a => see (B.look (front a.1))

/-- The acts of a mechanism as a puzzle. -/
def Timed.puzzle (T : Timed P) : Puzzle T.State :=
  ⟨fun a b => T.act a b ∧ a ≠ b, fun _ h => h.2 rfl⟩

/-- **One clock is enough.** Take any mechanism in time and any box of plates that plays its acts
while the clock stands still. Add one shaft that turns by itself, one test plate, and one note plate
for every plate of the box. With the right hooks this is the whole mechanism in time. -/
theorem one_clock [Listed I] (T : Timed P) (B : Plates I T.State) (h : B.mech.Is T.puzzle) :
    ∃ (l : List (Pull (More I))) (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))),
      AlikeInTime T (B.driven l keeps T.look) := by
  -- after the turn the box shows the next state
  let f : (I → Bool) → I → Bool := fun x => (h.shows (T.tick (B.look x))).choose.1
  have good : ∀ x, B.ok (f x) := fun x => (h.shows (T.tick (B.look x))).choose.2
  have next : ∀ x, B.look (f x) = T.tick (B.look x) := fun x =>
    (h.shows (T.tick (B.look x))).choose_spec
  obtain ⟨l, hl⟩ := every_turn f
  have hl : ∀ x, front (turn l x) = f (front x) := fun x => funext fun i => hl x i
  have keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x)) := fun x _ => by
    rw [hl]; exact good _
  refine ⟨l, keeps, ?_⟩
  let U := B.driven l keeps T.look
  -- plays of the box with at most one change
  have lift : ∀ {a b : B.mech.State} {k}, B.mech.Play a k b → k ≤ 1 → ∀ u : U.State,
      front u.1 = a.1 → ∃ v : U.State, front v.1 = b.1 ∧
        U.Play u 0 (T.change (B.look a.1) (B.look b.1)) v := by
    intro a b k p
    induction p with
    | stay =>
      intro _ u e
      refine ⟨u, e, ?_⟩
      rw [T.change_self]
      exact .stay
    | @still k b c _ st same ih =>
      intro le u e
      obtain ⟨v, e', p⟩ := ih le u e
      have ok : B.ok (front (both c.1 fun j => v.1 (.inr j))) := c.2
      let w : U.State := ⟨_, ok⟩
      refine ⟨w, rfl, ?_⟩
      have q := Timed.Play.act p (c := w) (.inl (by rw [e']; exact st))
      have z : U.change v w = 0 := U.change_zero (by
        show T.look (B.look c.1) = T.look (B.look (front v.1))
        rw [e']; exact congrArg T.look same)
      rw [z] at q
      rw [show B.look c.1 = B.look b.1 from same]
      exact q
    | @turn k b c p' st _ ih =>
      intro le u e
      obtain ⟨v, e', p⟩ := ih (by omega) u e
      have ok : B.ok (front (both c.1 fun j => v.1 (.inr j))) := c.2
      let w : U.State := ⟨_, ok⟩
      refine ⟨w, rfl, ?_⟩
      have q := Timed.Play.act p (c := w) (.inl (by rw [e']; exact st))
      have old : B.look b.1 = B.look a.1 := p'.same (by omega)
      rw [old, T.change_self, Nat.zero_add] at q
      have z : U.change v w = T.change (B.look a.1) (B.look c.1) :=
        change_seen (by
          show T.look (B.look (front v.1)) = _
          rw [e']; exact congrArg T.look old) rfl
      rwa [z] at q
  refine ⟨fun s u => B.look (front u.1) = s, InStep.of_steps ?_ ?_ ?_ ?_ ?_, ?_, fun u => ⟨_, rfl⟩⟩
  · intro s u r
    exact congrArg T.look r
  · intro s u s' r a
    by_cases e : s' = s
    · refine ⟨u, ?_, r.trans e.symm⟩
      rw [e, T.change_self]
      exact .stay
    · have route : T.puzzle.Route (B.look (front u.1)) 1 s' := by
        rw [r]
        exact .move .stay ⟨a, fun x => e x.symm⟩
      obtain ⟨b, p, e'⟩ := (h.same ⟨front u.1, u.2⟩ 1 s').2 route
      obtain ⟨v, ev, q⟩ := lift p (Nat.le_refl _) u rfl
      have e' : B.look b.1 = s' := e'
      rw [show B.look (front u.1) = s from r, e'] at q
      exact ⟨v, q, by rw [ev]; exact e'⟩
  · intro s u r
    have e : B.look (front (U.tick u).1) = T.tick s := by
      show B.look (front (turn l u.1)) = _
      rw [hl, next, r]
    refine ⟨U.tick u, ?_, e⟩
    have q := Timed.Play.beat (T := U) u
    have z : U.change u (U.tick u) = T.change s (T.tick s) :=
      change_seen (congrArg T.look r) (congrArg T.look e)
    rwa [z] at q
  · intro s u v r a
    have z : U.change u v = T.change s (B.look (front v.1)) := change_seen (congrArg T.look r) rfl
    rw [z]
    by_cases e : B.look (front v.1) = B.look (front u.1)
    · refine ⟨s, ?_, e.trans r⟩
      rw [e, r, T.change_self]
      exact .stay
    · rcases a with a | a
      · have p : B.mech.Play ⟨front u.1, u.2⟩ 1 ⟨front v.1, v.2⟩ := .turn .stay a e
        have route := (h.same _ 1 _).1 ⟨_, p, rfl⟩
        have route : T.puzzle.Route (B.look (front u.1)) 1 (B.look (front v.1)) := route
        rw [r] at route
        cases route with
        | move p m =>
          cases p
          exact ⟨_, .one m.1, rfl⟩
      · exact absurd (congrArg B.look a.symm) e
  · intro s u r
    have e : B.look (front (U.tick u).1) = T.tick s := by
      show B.look (front (turn l u.1)) = _
      rw [hl, next, r]
    have z : U.change u (U.tick u) = T.change s (T.tick s) :=
      change_seen (congrArg T.look r) (congrArg T.look e)
    rw [z]
    exact ⟨_, .beat s, e⟩
  · intro s
    obtain ⟨b, e⟩ := h.shows s
    exact ⟨⟨both b.1 fun _ => false, b.2⟩, e⟩

end SelfMovers
