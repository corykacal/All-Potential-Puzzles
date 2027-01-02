import PlatesOnRods

/-!
# A one-rule box assembled in the other orientation

At unit placements the two legitimate orientations below differ only by
reversing the rod end for end. This takes the unique arm of the positive
clause to the opposite layer. The plate can then show false. The orientation
separation is proved geometrically in research/universal/plate_turns.md.
-/

namespace PlateReverse
open PlatesOnRods

abbrev Key := Unit ⊕ Empty

def code (_ : Key) := 0
def rule (b : Bool) : List (Rule Key) := [[(.inl (), b)]]
def design (b : Bool) := plan code 1 (rule b)
def box (b : Bool) := build code 1 (rule b)
def seat (b : Bool) : Key ⊕ Fin 1 → Place :=
  place (fun _ => b) (fun _ => (false, false))

theorem number (k : Key) : code k < 1 := by change 0 < 1; decide
theorem distinct (i j : Key) : code i = code j → i = j := by
  intro _
  cases i with
  | inl u =>
    cases j with
    | inl v => rfl
    | inr v => exact v.elim
  | inr u => exact u.elim

theorem short (b : Bool) (c : Rule Key) (h : c ∈ rule b) : c.length ≤ 3 := by
  simp [rule] at h
  rw [h]; exact Nat.le.intro (k := 2) rfl

theorem normal (b : Bool) : (box b).Fits (seat b) := by
  refine (fits_iff distinct number (short b) (seat b)).mpr
    ⟨fun _ => b, fun _ => (false, false), rfl, ?_⟩
  intro r
  obtain ⟨k,h⟩ := r
  change k < 1 at h
  have e : k = 0 := by omega
  subst k
  exact ⟨List.cons_ne_nil _ _, fun _ => ⟨(.inl (), b), rfl, rfl⟩⟩

/-- The rigid half-turn (x,y,z) ↦ (x,4-y,1-z) acts this way on unit cells.
It is its own inverse, so this also describes the rotated solid. -/
def reverseRod (r : Solid) : Solid := fun x y z => r x (3-y) (-z)

theorem arm (b : Bool) (y : Int) :
    (design b).arm 0 y ↔ y = (if b then 1 else 2) := by
  have sharp : Sharp [((Sum.inl () : Key), b)] := by
    intro i h k
    cases b <;> simp at h k
  change Sharp [((Sum.inl () : Key), b)] ∧
    (∃ l, l ∈ [((Sum.inl () : Key), b)] ∧ y = 3 * code l.1 + (if l.2 then 1 else 2)) ↔ _
  simp [sharp, code]

theorem reversal :
    reverseRod ((design true).rod 0) = (design false).rod 0 := by
  funext x y z
  apply propext
  have clear (b : Bool) : ¬ (design b).spoiled 0 := List.cons_ne_nil _ _
  simp only [reverseRod, Plan.rod, arm, clear,
    show ∀ b, (design b).plates = 1 from fun _ => rfl,
    show ∀ b, (design b).rods = 1 from fun _ => rfl]
  simp
  omega

theorem casing : (design true).hollow = (design false).hollow := rfl

theorem same_stops : (design true).stop = (design false).stop := by
  funext r k i
  have uniform (b : Bool) : (design b).stop r k i ↔ r.toNat = 0 ∧ k < 3 ∧ i = 0 := by
    change (∃ l, choice ((rule b).getD r.toNat []) k = some l ∧ (code l.1 : Int) = i) ↔ _
    cases r.toNat with
    | zero =>
      change (∃ l, ([((Sum.inl () : Key), b), (.inl (), b), (.inl (), b)]).get? k =
          some l ∧ (code l.1 : Int) = i) ↔ _
      cases k with
      | zero => simp [code, eq_comm]
      | succ k =>
        cases k with
        | zero => simp [code, eq_comm]
        | succ k =>
          cases k with
          | zero => simp [code, eq_comm]
          | succ k => simp [code]; omega
    | succ r =>
      simp [rule, List.getD, choice]
  exact propext ((uniform true).trans (uniform false).symm)

theorem same_plate (i : Int) : (design true).plate i = (design false).plate i := by
  unfold Plan.plate Plan.named
  rw [same_stops]
  rfl

def flipped : Box Unit where
  Part := Key ⊕ Fin 1
  hollow := (box true).hollow
  shape p := match p with
    | .inl i => (box true).shape (.inl i)
    | .inr r => reverseRod ((box true).shape (.inr r))
  shown := (box true).shown

theorem same_shapes (p : Key ⊕ Fin 1) : flipped.shape p = (box false).shape p := by
  cases p with
  | inl i => exact same_plate (code i)
  | inr r =>
    have e : r = (0 : Fin 1) := Fin.ext (by omega)
    rw [e]; exact reversal

theorem false_fits : flipped.Fits (seat false) := by
  have fits := normal false
  constructor
  · intro p x y z h
    rw [same_shapes] at h
    exact fits.inside p x y z h
  · intro p q neq x y z h g
    rw [same_shapes] at h g
    exact fits.apart p q neq x y z h g

/-- Even moving the rod to another whole shift cannot realize the false
reading with the original orientations. -/
theorem must_read_true {d : Key ⊕ Fin 1 → Place}
    (fits : (box true).Fits d) : (d (.inl (.inl ()))).2.1 = 1 := by
  obtain ⟨s, w, rfl, allowed⟩ := (fits_iff distinct number (short true) d).mp fits
  have legal : Holds [((.inl () : Key), true)] s := allowed_holds (allowed ⟨0, by decide⟩)
  simp [Holds] at legal
  change bit (s (.inl ())) = 1
  rw [legal]; rfl

theorem other_assembly :
    (box true).Fits (seat true) ∧ flipped.Fits (seat false) ∧
    ¬ (box true).Fits (seat false) ∧
    (seat false (.inl (.inl ()))).2.1 = 0 := by
  exact ⟨normal true, false_fits, fun h => Int.zero_ne_one (must_read_true h), rfl⟩

end PlateReverse

#print axioms PlateReverse.reversal
#print axioms PlateReverse.same_shapes
#print axioms PlateReverse.must_read_true
#print axioms PlateReverse.other_assembly
