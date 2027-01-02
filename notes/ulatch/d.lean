-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Play with the small parts -/

section Calm

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

/-- The arrangement of the small parts from which play goes on: lifter down, and the pawl wherever it
rests. -/
def calm (latch : Q) (over : Bool) (a : Q → Place) : Added Q → Place :=
  put a (over || decide ((a latch).x = 1)) false

theorem bit_x {b : Bool} {p : Place} (e : p = ⟨bit b, 0, 0⟩) : p.x = 0 ∨ p.x = 1 := by
  rw [e]; exact bit_range b

theorem calm_rests (h : Port room shape latch button X Y Z) {over : Bool} {a : Q → Place}
    (la : Legal room shape a) :
    Rests (space room X Y Z) (solid shape X Y Z) over (calm latch over a) := by
  obtain ⟨bl, el⟩ := h.latch_at a la
  have rl := bit_x el
  refine (rests_put h).2 ⟨(legal_put h).2 ⟨la, ?_, (fun e => nomatch e)⟩, ?_⟩
  · intro e
    refine ⟨?_, rfl⟩
    cases over with
    | true => cases e
    | false =>
      rcases rl with r | r
      · exact r
      · rw [r] at e; cases e
  · intro e lb
    cases over with
    | true => cases e
    | false =>
      have x0 := (((legal_put h).1 lb).2.1 rfl).1
      rw [x0] at e
      cases e

/-- A push after which nothing falls. -/
theorem turn_of {over : Bool} {a c : Added Q → Place}
    (la : Legal (space room X Y Z) (solid shape X Y Z) a)
    (rc : Rests (space room X Y Z) (solid shape X Y Z) over c) (s : Slide a c) :
    Turn (space room X Y Z) (solid shape X Y Z) over a c :=
  ⟨c, la, rc.1, s, .stay, rc⟩

theorem slide_old {a b : Q → Place} (s : Slide a b) (q l : Bool) :
    Slide (put a q l) (put b q l) := by
  obtain ⟨dx, dy, dz, one, move⟩ := s
  refine ⟨dx, dy, dz, one, fun p => ?_⟩
  cases p with
  | old p => exact move p
  | pawl => exact Or.inl rfl
  | lifter => exact Or.inl rfl

/-- The hand may raise the lifter, and the pawl with it. -/
theorem slide_up (a : Q → Place) (q : Bool) : Slide (put a q false) (put a true true) := by
  refine ⟨0, 1, 0, by decide, fun p => ?_⟩
  cases p with
  | old p => exact Or.inl rfl
  | pawl =>
    cases q with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl
  | lifter => exact Or.inr rfl

theorem slide_down (a : Q → Place) (q : Bool) : Slide (put a q true) (put a q false) := by
  refine ⟨0, -1, 0, by decide, fun p => ?_⟩
  cases p with
  | old p => exact Or.inl rfl
  | pawl => exact Or.inl rfl
  | lifter => exact Or.inr rfl

/-- While the button is in, the lifter can go up and hold the pawl. -/
theorem raise (h : Port room shape latch button X Y Z) {over q : Bool} {a : Q → Place}
    (la : Legal (space room X Y Z) (solid shape X Y Z) (put a q false))
    (hb : (a button).x = 0) :
    Turn (space room X Y Z) (solid shape X Y Z) over (put a q false) (put a true true) := by
  have pla := (legal_put h).1 la
  refine turn_of la ((rests_put h).2 ⟨(legal_put h).2 ⟨pla.1, (fun e => nomatch e), fun _ => hb⟩,
    fun e lb => ?_⟩) (slide_up a q)
  cases over with
  | true => cases e
  | false => exact absurd (((legal_put h).1 lb).2.1 rfl).2 (by decide)

/-- When the lifter goes down, the pawl falls as far as the latch lets it. -/
theorem release (h : Port room shape latch button X Y Z) {over q : Bool} {a : Q → Place}
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over (put a q true)) :
    Turn (space room X Y Z) (solid shape X Y Z) over (put a q true) (calm latch over a) := by
  have pla := (legal_put h).1 ra.1
  have q1 : q = true := by
    cases q with
    | true => rfl
    | false => exact absurd (pla.2.1 rfl).2 (by decide)
  subst q1
  have low : Legal (space room X Y Z) (solid shape X Y Z) (put a true false) :=
    (legal_put h).2 ⟨pla.1, (fun e => nomatch e), (fun e => nomatch e)⟩
  have rc := calm_rests h (over := over) pla.1
  obtain ⟨bl, el⟩ := h.latch_at a pla.1
  cases over with
  | true => exact ⟨_, ra.1, low, slide_down a true, .stay, rc⟩
  | false =>
    rcases bit_x el with r | r
    · have e : calm latch false a = put a false false := by
        show put a (false || decide ((a latch).x = 1)) false = _
        rw [r]; rfl
      rw [e] at rc ⊢
      refine ⟨_, ra.1, low, slide_down a true, ?_, rc⟩
      have l' := rc.1
      rw [← lower_down a false] at l' ⊢
      exact .drop .stay l'
    · have e : calm latch false a = put a true false := by
        show put a (false || decide ((a latch).x = 1)) false = _
        rw [r]; rfl
      rw [e] at rc ⊢
      exact ⟨_, ra.1, low, slide_down a true, .stay, rc⟩

section Reading

variable {W : Type}

/-- From every resting place of the small parts one gets to the calm one, and back, without a
change in what is read. -/
theorem to_calm (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place}
    (read : (Q → Place) → W)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over (put a q l)) :
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
      (put a q l) 0 (calm latch over a) ∧
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
      (calm latch over a) 0 (put a q l) := by
  have pla := (legal_put h).1 ra.1
  cases l with
  | false =>
    have e : put a q false = calm latch over a := by
      show _ = put a (over || decide ((a latch).x = 1)) false
      have rr := ((rests_put h).1 ra).2
      obtain ⟨bl, el⟩ := h.latch_at a pla.1
      cases over with
      | true =>
        cases q with
        | true => rfl
        | false =>
          have up : Legal (space room X Y Z) (solid shape X Y Z) (put a true false) :=
            (legal_put h).2 ⟨pla.1, (fun e => nomatch e), (fun e => nomatch e)⟩
          exact absurd up (rr rfl)
      | false =>
        rcases bit_x el with r | r
        · rw [r]
          cases q with
          | false => rfl
          | true =>
            exact absurd ((legal_put h).2 ⟨pla.1, fun _ => ⟨r, rfl⟩, (fun e => nomatch e)⟩) (rr rfl)
        · rw [r]
          cases q with
          | true => rfl
          | false =>
            have := (pla.2.1 rfl).1
            omega
    rw [e]
    exact ⟨.stay, .stay⟩
  | true =>
    have q1 : q = true := by
      cases q with
      | true => rfl
      | false => exact absurd (pla.2.1 rfl).2 (by decide)
    subst q1
    exact ⟨.still .stay (release h ra) rfl,
      .still .stay (raise h (calm_rests h pla.1).1 (pla.2.2 rfl)) rfl⟩

/-- Every lawful step of the old parts can be made from calm to calm. -/
theorem calm_step (h : Port room shape latch button X Y Z) {over : Bool} {a b : Q → Place}
    (read : (Q → Place) → W) (s : Lawful room shape latch button over a b) :
    (read b = read a → Run (Turn (space room X Y Z) (solid shape X Y Z) over)
      (fun c => read fun p => c (.old p)) (calm latch over a) 0 (calm latch over b)) ∧
    (read b ≠ read a → Run (Turn (space room X Y Z) (solid shape X Y Z) over)
      (fun c => read fun p => c (.old p)) (calm latch over a) 1 (calm latch over b)) := by
  obtain ⟨la, lb, sl, law⟩ := s
  have ra := calm_rests h (over := over) la
  have rb := calm_rests h (over := over) lb
  obtain ⟨ba, ea⟩ := h.latch_at a la
  obtain ⟨bb, eb⟩ := h.latch_at b lb
  by_cases go : over = false ∧ (a latch).x = 0 ∧ (b latch).x = 1
  · obtain ⟨rfl, x0, x1⟩ := go
    obtain ⟨ha, hb⟩ := law rfl x0 x1
    have up := raise h (over := false) ra.1 ha
    have rest : Rests (space room X Y Z) (solid shape X Y Z) false (put b true true) :=
      (rests_put h).2 ⟨(legal_put h).2 ⟨lb, (fun e => nomatch e), fun _ => hb⟩, fun _ l' =>
        absurd (((legal_put h).1 l').2.1 rfl).2 (by decide)⟩
    have mid := turn_of up.choose_spec.2.2.2.2.1 rest (slide_old sl true true)
    have down := release h rest
    exact ⟨fun e => .still (.still (.still .stay up rfl) mid e) down rfl,
      fun e => .still (.turn (.still .stay up rfl) mid e) down rfl⟩
  · have one : Turn (space room X Y Z) (solid shape X Y Z) over (calm latch over a)
        (calm latch over b) := by
      by_cases same : (over || decide ((b latch).x = 1)) = (over || decide ((a latch).x = 1))
      · refine turn_of ra.1 rb ?_
        show Slide (put a (over || decide ((a latch).x = 1)) false)
          (put b (over || decide ((b latch).x = 1)) false)
        rw [same]
        exact slide_old sl _ _
      · have o : over = false := by
          cases over with
          | false => rfl
          | true => exact absurd rfl same
        subst o
        have x1 : (a latch).x = 1 := by
          rcases bit_x ea with r | r
          · rcases bit_x eb with r' | r'
            · rw [r, r'] at same; exact absurd rfl same
            · exact absurd ⟨rfl, r, r'⟩ go
          · exact r
        have x0 : (b latch).x = 0 := by
          rcases bit_x eb with r' | r'
          · exact r'
          · rw [x1, r'] at same; exact absurd rfl same
        have e1 : calm latch false a = put a true false := by
          show put a (false || decide ((a latch).x = 1)) false = _
          rw [x1]; rfl
        have e0 : calm latch false b = put b false false := by
          show put b (false || decide ((b latch).x = 1)) false = _
          rw [x0]; rfl
        rw [e1] at ra ⊢
        rw [e0] at rb ⊢
        have l' := rb.1
        refine ⟨put b true false, ra.1, (legal_put h).2 ⟨lb, (fun e => nomatch e),
          (fun e => nomatch e)⟩, slide_old sl _ _, ?_, rb⟩
        rw [← lower_down b false] at l' ⊢
        exact .drop .stay l'
    exact ⟨fun e => .still .stay one e, fun e => .turn .stay one e⟩

/-- **The chamber.** Two small parts in a side pocket, of which only the pawl falls, add exactly one
law to a box: while the box stands, the latch goes out only while the button is in. Everything else
stays as it was. This holds for every box with a port for the pocket. -/
theorem chamber (h : Port room shape latch button X Y Z) (over : Bool) (read : (Q → Place) → W)
    {a b : Added Q → Place} {k : Nat} (sa : Stowed a) (sb : Stowed b)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over a)
    (rb : Rests (space room X Y Z) (solid shape X Y Z) over b) :
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
        a k b ↔
      Run (Lawful room shape latch button over) read (fun p => a (.old p)) k
        fun p => b (.old p) := by
  constructor
  · intro p
    have q := Run.lift (step' := Lawful room shape latch button over) (read' := read)
      (fun c => Stowed c ∧ Rests (space room X Y Z) (solid shape X Y Z) over c)
      (fun c p => c (.old p)) (fun c d ic t => by
        have o := turn_old h ic.1 ic.2 t
        exact ⟨⟨o.1, t.choose_spec.2.2.2.2⟩, fun e => .still .stay o.2 e,
          fun e => .turn .stay o.2 e⟩) ⟨sa, ra⟩ p
    exact q.2
  · intro p
    have q := Run.lift (step' := Turn (space room X Y Z) (solid shape X Y Z) over)
      (read' := fun c => read fun p => c (.old p)) (fun _ => True) (calm latch over)
      (fun c d _ s => ⟨trivial, calm_step h read s⟩) trivial p
    obtain ⟨q1, l1, e1⟩ := put_old a sa
    obtain ⟨q2, l2, e2⟩ := put_old b sb
    rw [e1] at ra
    rw [e2] at rb
    have t1 := (to_calm h read ra).1
    have t2 := (to_calm h read rb).2
    rw [e1, e2]
    exact Run.zero t1 (q.2.trans t2)

end Reading

end Calm
