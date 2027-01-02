-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### What can be undone -/

section Undo

theorem slide_back {P : Type} {a b : P → Place} (s : Slide a b) : Slide b a := by
  obtain ⟨dx, dy, dz, one, move⟩ := s
  refine ⟨-dx, -dy, -dz, by omega, fun p => ?_⟩
  rcases move p with e | e
  · exact Or.inl e.symm
  · refine Or.inr ?_
    rw [e]
    show a p = ⟨(a p).x + dx + -dx, (a p).y + dy + -dy, (a p).z + dz + -dz⟩
    rw [Int.add_neg_cancel_right, Int.add_neg_cancel_right, Int.add_neg_cancel_right]

/-- A push in a box where nothing falls. -/
def Push {P : Type} (room : Cells) (shape : P → Cells) (a b : P → Place) : Prop :=
  Legal room shape a ∧ Legal room shape b ∧ Slide a b

theorem push_back {P : Type} {room : Cells} {shape : P → Cells} {a b : P → Place}
    (h : Push room shape a b) : Push room shape b a := ⟨h.2.1, h.1, slide_back h.2.2⟩

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

theorem lawful_back {a b : Q → Place} (s : Lawful room shape latch button true a b) :
    Lawful room shape latch button true b a :=
  ⟨s.2.1, s.1, slide_back s.2.2.1, fun e => nomatch e⟩

theorem lawful_over {over : Bool} {a b : Q → Place}
    (s : Lawful room shape latch button over a b) : Lawful room shape latch button true a b :=
  ⟨s.1, s.2.1, s.2.2.1, fun e => nomatch e⟩

variable {W : Type}

/-- With the box on its head every play can be undone. -/
theorem over_back (h : Port room shape latch button X Y Z) (read : (Q → Place) → W)
    {a b : Added Q → Place} {k : Nat} (sa : Stowed a) (sb : Stowed b)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) true a)
    (rb : Rests (space room X Y Z) (solid shape X Y Z) true b)
    (p : Run (Turn (space room X Y Z) (solid shape X Y Z) true)
      (fun c => read fun p => c (.old p)) a k b) :
    Run (Turn (space room X Y Z) (solid shape X Y Z) true)
      (fun c => read fun p => c (.old p)) b k a :=
  (chamber h true read sb sa rb ra).2
    (Run.back (fun _ _ s => lawful_back s) ((chamber h true read sa sb ra rb).1 p))

/-- On its head, the box has its pawl at the other end. -/
theorem over_rests (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place}
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over (put a q l)) :
    Falls (space room X Y Z) (solid shape X Y Z) true (put a q l) (put a true l) ∧
      Rests (space room X Y Z) (solid shape X Y Z) true (put a true l) ∧
      (over = false → Falls (space room X Y Z) (solid shape X Y Z) false (put a true l)
        (put a q l)) := by
  have pla := (legal_put h).1 ra.1
  have up : Legal (space room X Y Z) (solid shape X Y Z) (put a true l) :=
    (legal_put h).2 ⟨pla.1, (fun e => nomatch e), pla.2.2⟩
  refine ⟨?_, (rests_put h).2 ⟨up, (fun e => nomatch e)⟩, fun _ => ?_⟩
  · cases q with
    | true => exact .stay
    | false =>
      rw [← lower_over a l] at up ⊢
      exact .drop .stay up
  · cases q with
    | true => exact .stay
    | false =>
      have low := ra.1
      rw [← lower_down a l] at low ⊢
      exact .drop .stay low

/-- **Turning the box over is a reset.** Every play in the standing box can be taken back after the
box is turned over. The pawl falls to the other end, the same number of visible moves leads back, and
after the box is set up again everything is where it was. -/
theorem reset (h : Port room shape latch button X Y Z) (read : (Q → Place) → W)
    {a b : Added Q → Place} {k : Nat} (sa : Stowed a) (sb : Stowed b)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) false a)
    (rb : Rests (space room X Y Z) (solid shape X Y Z) false b)
    (p : Run (Turn (space room X Y Z) (solid shape X Y Z) false)
      (fun c => read fun p => c (.old p)) a k b) :
    ∃ b' a', Falls (space room X Y Z) (solid shape X Y Z) true b b' ∧
      Rests (space room X Y Z) (solid shape X Y Z) true b' ∧
      Run (Turn (space room X Y Z) (solid shape X Y Z) true)
        (fun c => read fun p => c (.old p)) b' k a' ∧
      Falls (space room X Y Z) (solid shape X Y Z) false a' a := by
  have q := (chamber h false read sa sb ra rb).1 p
  have q' := Run.back (fun _ _ s => lawful_back (lawful_over s)) q
  obtain ⟨q1, l1, e1⟩ := put_old a sa
  obtain ⟨q2, l2, e2⟩ := put_old b sb
  rw [e1] at ra
  rw [e2] at rb
  have r1 := over_rests h ra
  have r2 := over_rests h rb
  refine ⟨put (fun p => b (.old p)) true l2, put (fun p => a (.old p)) true l1, ?_, r2.2.1,
    (chamber h true read (stowed_put _ _ _) (stowed_put _ _ _) r2.2.1 r1.2.1).2 q', ?_⟩
  · have f := r2.1
    rw [← e2] at f
    exact f
  · have f := r1.2.2 rfl
    rw [← e1] at f
    exact f

end Undo
