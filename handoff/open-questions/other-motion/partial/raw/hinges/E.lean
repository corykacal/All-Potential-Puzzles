-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D
namespace OneLever
open Motion
variable {P V I J E : Type}
namespace Sketch
set_option linter.unusedSectionVars false
variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

/-! ### One push changes the position only along a move -/

theorem has_bar {s : St V P E} (g : G.Good s) : ∃ k, s.on k = true := by
  cases h : s.bolt
  · obtain ⟨k, _, o⟩ := g.s2 (g.b2 h); exact ⟨k, o⟩
  · obtain ⟨k, _, o⟩ := g.s1 (g.b1 h); exact ⟨k, o⟩

/-- What the puzzle must fulfil for this box. -/
structure Suits (G : Sketch V P E) (lever latch : Bool) : Prop where
  way : lever = true ∨ ∀ e, (∀ v, ¬ G.Sinks e v) ∨ (∀ v, ¬ G.Rises e v) ∧ ¬ G.one e
  latch : latch = true ∨ ∀ e, ¬ G.one e

/-- The ends of the lever stand against each other. -/
def Tied (lever : Bool) (s : St V P E) : Prop := lever = true → s.drop = !s.lift

theorem by_lift {s : St V P E} (g : G.Good s) (tied : Tied lever s) {e}
    (o : s.on (.inr e) = true) (h : lever = true ∨ ∀ v, ¬ G.Sinks e v) :
    s.plate = if s.lift then G.high (G.dst e) else G.high (G.src e) := by
  funext v
  have a := g.rest _ v o
  have b := g.rise e v o
  have c := g.sink e v o
  rw [g.lift e o] at b
  rw [g.drop e o] at c
  simp only [Rests, base, Rises, Sinks] at a b c h
  suffices k : s.plate v = if s.lift then G.high (G.dst e) v else G.high (G.src e) v by
    rw [k]; cases s.lift <;> rfl
  rcases h with h | h
  · rw [tied h] at c
    revert a b c
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.lift <;> simp
  · have h := h v
    revert a b h
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.lift <;> simp

theorem by_drop {s : St V P E} (g : G.Good s) {e}
    (o : s.on (.inr e) = true) (h : ∀ v, ¬ G.Rises e v) :
    s.plate = if s.drop then G.high (G.src e) else G.high (G.dst e) := by
  funext v
  have a := g.rest _ v o
  have c := g.sink e v o
  rw [g.drop e o] at c
  have h := h v
  simp only [Rests, base, Rises, Sinks] at a c h
  suffices k : s.plate v = if s.drop then G.high (G.src e) v else G.high (G.dst e) v by
    rw [k]; cases s.drop <;> rfl
  revert a c h
  cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.drop <;> simp

/-- Every good arrangement shows a position. -/
theorem shows {s : St V P E} (u : G.Suits lever latch) (g : G.Good s) (tied : Tied lever s) :
    ∃ p, s.plate = G.high p := by
  obtain ⟨k | e, o⟩ := has_bar g
  · exact ⟨k, funext fun v => g.rest _ v o trivial⟩
  · have one : (lever = true ∨ ∀ v, ¬ G.Sinks e v) ∨ ∀ v, ¬ G.Rises e v := by
      rcases u.way with h | h
      · exact .inl (.inl h)
      · rcases h e with h | h
        · exact .inl (.inr h)
        · exact .inr h.1
    rcases one with h | h
    · have := by_lift g tied o h
      cases l : s.lift <;> rw [l] at this
      · exact ⟨_, this⟩
      · exact ⟨_, this⟩
    · have := by_drop g o h
      cases l : s.drop <;> rw [l] at this
      · exact ⟨_, this⟩
      · exact ⟨_, this⟩

theorem step_sound {s s' : St V P E} (u : G.Suits lever latch) (g : G.Good s) (g' : G.Good s')
    (c : Tied lever s) (c' : Tied lever s') {w t} (h : (G.box lever latch).Push s.pos s'.pos w t)
    (ne : s'.plate ≠ s.plate) : ∃ e, (s.plate = G.high (G.src e) ∧ s'.plate = G.high (G.dst e)) ∨
      (¬ G.one e ∧ s.plate = G.high (G.dst e) ∧ s'.plate = G.high (G.src e)) := by
  have up : w = .z := by
    refine Classical.byContradiction fun n => ne (funext fun v => ?_)
    have e := congrArg Cell.z (h.goes (.plate v))
    cases w
    · exact val_inj e
    · exact val_inj e
    · exact absurd rfl n
  subst up
  have on : s'.on = s.on := funext fun k => val_inj (congrArg Cell.x (h.goes (.bar k)))
  obtain ⟨k | e, o⟩ := has_bar g
  · exact absurd (funext fun v => (g'.rest (.inl k) v (on ▸ o) trivial).trans
      (g.rest (.inl k) v o trivial).symm) ne
  have o' : s'.on (.inr e) = true := on ▸ o
  refine ⟨e, ?_⟩
  have one : (lever = true ∨ ∀ v, ¬ G.Sinks e v) ∨ (∀ v, ¬ G.Rises e v) ∧ ¬ G.one e := by
    rcases u.way with h | h
    · exact .inl (.inl h)
    · exact (h e).imp .inr id
  rcases one with k | ⟨k, no⟩
  · have a := by_lift g c o k
    have a' := by_lift g' c' o' k
    cases l : s.lift <;> cases l' : s'.lift <;> rw [l] at a <;> rw [l'] at a'
    · exact absurd (a'.trans a.symm) ne
    · exact .inl ⟨a, a'⟩
    · refine .inr ⟨fun one => ?_, a, a'⟩
      have y : latch = true := u.latch.resolve_right fun n => n e one
      have m := g.latch e o one
      have m' := g'.latch e o' one
      rw [g.lift e o, l] at m
      rw [g'.lift e o', l'] at m'
      have z := congrArg Cell.z (h.goes .latch)
      simp only [St.pos, Axis.go, ← m, ← m', val] at z
      have b := (h.held .latch .button (by simp [box, y]) rfl (by simp at z; omega)).1
      simp only [St.pos, g.button e o one, val] at b
      simp at b
    · exact absurd (a'.trans a.symm) ne
  · have a := by_drop g o k
    have a' := by_drop g' o' k
    cases l : s.drop <;> cases l' : s'.drop <;> rw [l] at a <;> rw [l'] at a'
    · exact absurd (a'.trans a.symm) ne
    · exact .inr ⟨no, a, a'⟩
    · exact .inl ⟨a, a'⟩
    · exact absurd (a'.trans a.symm) ne

/-- The lever keeps its ends tied. -/
theorem keeps_tied {s s' : St V P E} (c : Tied lever s) {w t}
    (h : (G.box lever latch).Push s.pos s'.pos w t) : Tied lever s' := by
  intro y
  have c := c y
  have a := congrArg Cell.z (h.goes .lift)
  have b := congrArg Cell.z (h.goes .drop)
  have k := h.tied .lift .drop (by simp [box, y])
  rw [show (s'.pos .lift).z = val s'.lift from rfl] at a
  rw [show (s'.pos .drop).z = val s'.drop from rfl] at b
  have inv : val s'.lift + val s'.drop = val s.lift + val s.drop := by
    cases w <;> simp only [Axis.go, St.pos] at a b
    · omega
    · omega
    · have := k rfl; omega
  rw [c] at inv
  revert inv
  cases s.lift <;> cases s'.lift <;> cases s'.drop <;> simp [val]

/-! ### Pushes that exist -/

theorem hop_x {s s' : St V P E} (g : G.Good s) (g' : G.Good s')
    (hz : ∀ i, (s'.pos i).z = (s.pos i).z)
    (hx : (∀ i, 0 ≤ (s'.pos i).x - (s.pos i).x ∧ (s'.pos i).x - (s.pos i).x ≤ 1) ∨
      ∀ i, -1 ≤ (s'.pos i).x - (s.pos i).x ∧ (s'.pos i).x - (s.pos i).x ≤ 0) :
    (G.box lever latch).Push s.pos s'.pos .x fun i => (s'.pos i).x - (s.pos i).x where
  small i := by rcases hx with h | h <;> have := h i <;> omega
  goes i := by
    have a := (g.near i).1
    have b := (g'.near i).1
    have := hz i
    simp only [Axis.go]
    ext <;> simp only <;> omega
  before := g.clear
  after := g'.clear
  way := by
    rcases hx with h | h
    · exact .inl fun i => (h i).1
    · exact .inr (.inl fun i => (h i).2)
  between i j hi hj := by
    exfalso
    rcases hx with h | h
    · have := h j; omega
    · have := h i; omega
  tied _ _ _ h := by cases h
  held _ _ _ h := by cases h

theorem hop_z {s s' : St V P E} (g : G.Good s) (g' : G.Good s')
    (hx : ∀ i, (s'.pos i).x = (s.pos i).x)
    (way : (∀ i, 0 ≤ (s'.pos i).z - (s.pos i).z) ∨ (∀ i, (s'.pos i).z - (s.pos i).z ≤ 0) ∨
      (lever = true ∧ s'.lift ≠ s.lift ∧
        ∀ i j, (s'.pos i).z - (s.pos i).z = 1 → (s'.pos j).z - (s.pos j).z = -1 →
          (∀ x z, ¬ G.Bad (some i) (some j) x z) ∧ ∀ x z, ¬ G.Bad (some j) (some i) x z))
    (tied : lever = true → val s'.lift + val s'.drop = val s.lift + val s.drop)
    (held : s.latch = true → s'.latch = false → s.button = true ∧ s'.button = true) :
    (G.box lever latch).Push s.pos s'.pos .z fun i => (s'.pos i).z - (s.pos i).z where
  small i := by
    have := (g.legal.1 i).near
    have := (g'.legal.1 i).near
    omega
  goes i := by
    have a := (g.near i).1
    have b := (g'.near i).1
    have := hx i
    simp only [Axis.go]
    ext <;> simp only <;> omega
  before := g.clear
  after := g'.clear
  way := by
    refine way.imp id (.imp id ?_)
    rintro ⟨h, n, _⟩
    refine ⟨.lift, .drop, by simp [box, h], rfl, ?_⟩
    show val s'.lift - val s.lift ≠ 0
    exact fun e => n (val_inj (by omega))
  between i j hi hj := by
    rcases way with h | h | ⟨_, _, h⟩
    · have := h j; omega
    · have := h i; omega
    · have ⟨n1, n2⟩ := h i j hi hj
      have ne : i ≠ j := by rintro rfl; omega
      have k := G.plan.meet_iff (m := some i) (m' := some j) (fun e => ne (Option.some.inj e))
        (g'.near i).2 (g.near j).2
      have e1 : s'.pos i = ⟨(s'.pos i).x, 0, (s'.pos i).z⟩ := by ext <;> simp [(g'.near i).1]
      have e2 : s.pos j = ⟨(s.pos j).x, 0, (s.pos j).z⟩ := by ext <;> simp [(g.near j).1]
      rw [← e1, ← e2] at k
      intro m
      rcases k.1 m with m | m
      · exact n1 _ _ (hit_iff.1 m).1
      · exact n2 _ _ (hit_iff.1 m).1
  tied a b e _ := by
    have l : lever = true := by revert e; cases lever <;> simp [box]
    have := tied l
    simp only [box, l, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    show val s'.lift - val s.lift + (val s'.drop - val s.drop) = 0
    omega
  held a b e _ h := by
    have l : latch = true := by revert e; cases latch <;> simp [box]
    simp only [box, l, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have h : val s'.latch - val s.latch = -1 := h
    have x : s.latch = true ∧ s'.latch = false := by
      revert h; cases s.latch <;> cases s'.latch <;> simp [val]
    have y := held x.1 x.2
    show val s.button = 1 ∧ val s'.button - val s.button = 0
    rw [y.1, y.2]; exact ⟨rfl, rfl⟩

end Sketch
end OneLever
