-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
namespace Flexagon

open Motion

/-! ### Stacks, rings and flexes -/

/-- A stack of paper triangles between two neighboring spokes of the ring. A sheet has a color on
its upper and on its lower side. A bigger stack consists of two stacks that lie on each other and
hang together at the rim. -/
inductive Pat where
  | sheet (up down : Nat)
  | pile (top bottom : Pat)

/-- The stack turned over. -/
def Pat.turn : Pat → Pat
  | .sheet u d => .sheet d u
  | .pile t b => .pile b.turn t.turn

/-- The color that is seen from above. -/
def Pat.up : Pat → Nat
  | .sheet u _ => u
  | .pile t _ => t.up

/-- The color that is seen from below. -/
def Pat.down : Pat → Nat
  | .sheet _ d => d
  | .pile _ b => b.down

/-- The number of sheets. -/
def Pat.sheets : Pat → Nat
  | .sheet _ _ => 1
  | .pile t b => t.sheets + b.sheets

/-- The colors between the layers, from top to bottom. -/
def Pat.inner : Pat → List Nat
  | .sheet _ _ => []
  | .pile t b => t.inner ++ t.down :: b.inner

/-- Layers that touch have the same color there. -/
def Pat.Painted : Pat → Prop
  | .sheet _ _ => True
  | .pile t b => t.down = b.up ∧ t.Painted ∧ b.Painted

/-- A hexaflexagon lying flat. Going around there are six stacks, `one two one two one two`. -/
structure Ring where
  one : Pat
  two : Pat

/-- What a hand can do. `around` turns the ring by one sixth of a full turn. `down` is the pinch
flex. Three spokes are folded down such that each stack `two` comes to lie under its neighbor
`one`. The ring opens in the middle, inside the stacks `one`. `up` is the same flex with the spokes
folded up. -/
inductive Step : Ring → Ring → Prop
  | around (p q) : Step ⟨p, q⟩ ⟨q, p⟩
  | down (t b q) : Step ⟨.pile t b, q⟩ ⟨t.turn, .pile b q.turn⟩
  | up (p t b) : Step ⟨p, .pile t b⟩ ⟨.pile p.turn t, b.turn⟩

/-- The color on the upper face of the ring and the color on its lower face. -/
def Ring.seen (r : Ring) : Nat × Nat := (r.one.up, r.one.down)

/-- The number of sheets in each third of the ring. This is the number of faces. -/
def Ring.faces (r : Ring) : Nat := r.one.sheets + r.two.sheets

/-- Each face of the ring has one color, and different faces have different colors. -/
structure Ring.Painted (r : Ring) : Prop where
  one : r.one.Painted
  two : r.two.Painted
  up : r.two.up = r.one.up
  down : r.two.down = r.one.down
  different : (r.one.up :: r.one.down :: (r.one.inner ++ r.two.inner)).Nodup

/-- What can be reached by hand. -/
inductive Reach (r : Ring) : Ring → Prop
  | stay : Reach r r
  | step {s t} : Reach r s → Step s t → Reach r t

/-- The ring as a mechanism. `name` says how the seen pair of faces is read. -/
def Ring.mech {P : Type} (r : Ring) (name : Nat × Nat → P) : Mech P where
  State := {s : Ring // Reach r s}
  step s t := Step s.1 t.1
  look s := name s.1.seen

/-! ### The strip -/

/-- The sheets in the order in which they hang together in the strip of paper, each with its two
colors. The layers of a stack alternate between the two directions. -/
def Pat.strip : Bool → Pat → List (Nat × Nat)
  | true, .sheet u d => [(u, d)]
  | false, .sheet u d => [(d, u)]
  | true, .pile t b => t.strip false ++ b.strip false
  | false, .pile t b => b.strip true ++ t.strip true

/-- One third of the strip. The whole ring is this piece three times, closed to a loop. -/
def Ring.strip (r : Ring) : List (Nat × Nat) := r.one.strip true ++ r.two.strip true

section turning

theorem turn_turn : ∀ p : Pat, p.turn.turn = p
  | .sheet _ _ => rfl
  | .pile t b => by simp only [Pat.turn, turn_turn t, turn_turn b]

theorem up_turn : ∀ p : Pat, p.turn.up = p.down
  | .sheet _ _ => rfl
  | .pile _ b => up_turn b

theorem down_turn : ∀ p : Pat, p.turn.down = p.up
  | .sheet _ _ => rfl
  | .pile t _ => down_turn t

theorem sheets_turn : ∀ p : Pat, p.turn.sheets = p.sheets
  | .sheet _ _ => rfl
  | .pile t b => by simp only [Pat.turn, Pat.sheets, sheets_turn t, sheets_turn b, Nat.add_comm]

theorem sheets_pos : ∀ p : Pat, 0 < p.sheets
  | .sheet _ _ => Nat.one_pos
  | .pile t _ => Nat.add_pos_left (sheets_pos t) _

theorem painted_turn : ∀ p : Pat, p.Painted → p.turn.Painted
  | .sheet _ _, _ => trivial
  | .pile t b, ⟨e, x, y⟩ =>
    ⟨by rw [down_turn, up_turn, e], painted_turn b y, painted_turn t x⟩

theorem inner_turn : ∀ p : Pat, p.Painted → p.turn.inner.Perm p.inner
  | .sheet _ _, _ => .nil
  | .pile t b, ⟨e, x, y⟩ => by
    simp only [Pat.turn, Pat.inner, down_turn, ← e]
    refine (List.Perm.append (inner_turn b y) ((inner_turn t x).cons _)).trans ?_
    refine List.perm_middle.trans ?_
    exact ((List.perm_append_comm).cons _).trans List.perm_middle.symm

theorem strip_turn : ∀ (p : Pat) (s : Bool), p.turn.strip (!s) = p.strip s
  | .sheet _ _, true => rfl
  | .sheet _ _, false => rfl
  | .pile t b, true => by
    have := strip_turn t false; have := strip_turn b false
    simp_all [Pat.turn, Pat.strip]
  | .pile t b, false => by
    have := strip_turn t true; have := strip_turn b true
    simp_all [Pat.turn, Pat.strip]

end turning

/-- **No flex cuts the strip.** The sheets keep their order along the strip and their colors. The
loop may be read from another sheet on. -/
theorem strip_kept {r s : Ring} (h : Step r s) :
    ∃ x y, r.strip = x ++ y ∧ s.strip = y ++ x := by
  cases h with
  | around p q => exact ⟨_, _, rfl, rfl⟩
  | down t b q =>
    refine ⟨[], _, (List.nil_append _).symm, ?_⟩
    have a := strip_turn t false
    have c := strip_turn q true
    simp only [Bool.not_false, Bool.not_true] at a c
    simp only [Ring.strip, Pat.strip, a, c, List.append_assoc, List.append_nil]
  | up p t b =>
    refine ⟨[], _, (List.nil_append _).symm, ?_⟩
    have a := strip_turn b false
    have c := strip_turn p true
    simp only [Bool.not_false, Bool.not_true] at a c
    simp only [Ring.strip, Pat.strip, a, c, List.append_assoc, List.append_nil]

/-- **Every flex can be taken back.** -/
theorem step_back {r s : Ring} (h : Step r s) : Step s r := by
  cases h with
  | around p q => exact .around q p
  | down t b q => simpa only [turn_turn] using Step.up t.turn b q.turn
  | up p t b => simpa only [turn_turn] using Step.down p.turn t b.turn

theorem reach_trans {r s t : Ring} (h : Reach r s) (k : Reach s t) : Reach r t := by
  induction k with
  | stay => exact h
  | step _ m ih => exact .step ih m

theorem reach_back {r s : Ring} (h : Reach r s) : Reach s r := by
  induction h with
  | stay => exact .stay
  | step _ m ih => exact reach_trans (.step .stay (step_back m)) ih

/-- No flex changes the number of faces. -/
theorem faces_kept {r s : Ring} (h : Step r s) : s.faces = r.faces := by
  cases h <;> simp only [Ring.faces, Pat.sheets, sheets_turn] <;> omega

theorem painted_kept {r s : Ring} (h : Step r s) (good : r.Painted) : s.Painted := by
  cases h with
  | around p q =>
    obtain ⟨a, b, c, d, e⟩ := good
    refine ⟨b, a, c.symm, d.symm, ?_⟩
    simp only at c d ⊢
    rw [c, d]
    exact (((List.perm_append_comm).cons _).cons _).nodup_iff.1 e
  | down t b q =>
    obtain ⟨⟨m, a, a'⟩, b', c, d, e⟩ := good
    simp only [Pat.up, Pat.down, Pat.inner] at c d e m
    refine ⟨painted_turn t a, ⟨?_, a', painted_turn q b'⟩, ?_, ?_, ?_⟩
    · rw [up_turn, d]
    · simp only [Pat.up, up_turn, m]
    · simp only [Pat.down, down_turn, c]
    · refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun x => ?_)).1 e
      have h1 := (inner_turn t a).count_eq x
      have h2 := (inner_turn q b').count_eq x
      simp only [Pat.inner, up_turn, down_turn, List.count_append, List.count_cons, h1, h2]
      omega
  | up p t b =>
    obtain ⟨b', ⟨m, a, a'⟩, c, d, e⟩ := good
    simp only [Pat.up, Pat.down, Pat.inner] at c d e m
    refine ⟨⟨?_, painted_turn p b', a⟩, painted_turn b a', ?_, ?_, ?_⟩
    · rw [down_turn, c]
    · simp only [Pat.up, up_turn, d]
    · simp only [Pat.down, down_turn, m]
    · refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun x => ?_)).1 e
      have h1 := (inner_turn p b').count_eq x
      have h2 := (inner_turn b a').count_eq x
      simp only [Pat.inner, Pat.up, Pat.down, up_turn, down_turn, List.count_append,
        List.count_cons, h1, h2]
      omega

