-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### The box of a list of rules keeps rules, solutions and loops -/

section Transfer

variable [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))}

/-- The legal states of the bits: every rod stands for a choice of its rule that is met. -/
def Good (F : List (Rule (V ⊕ H))) (ne : ∀ r : Fin F.length, F.get r ≠ []) : Bits F → Prop :=
  LoopsKept.Full (LoopsKept.Rods (lits F ne))

variable (small : ∀ c, c ∈ F → c.length ≤ 3) (sharp : ∀ c, c ∈ F → Sharp c)
  (ne : ∀ r : Fin F.length, F.get r ≠ [])
include small

theorem dec_enc {a : (PlatesOnRods.box F).Part → Place} (h : (PlatesOnRods.box F).Fits a) :
    dec (enc (F := F) a) = a := by
  obtain ⟨s, w, e, -⟩ :=
    (PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small a).1 h
  subst e
  exact dec_enc_place s w

include sharp

theorem fits_dec (s : Bits F) : (PlatesOnRods.box F).Fits (dec s) ↔ Good F ne s := by
  have known := PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small (dec s)
  constructor
  · intro h
    obtain ⟨t, w, e, ok⟩ := known.1 h
    intro r
    have e' : s = enc (F := F) (place t w) := by rw [← e, enc_dec]
    have h1 : ∀ i, s (.inl i) = t i := fun i => by rw [e']; exact bit_one _
    have h2 : s (.inr (r, false)) = (w r).1 := by rw [e']; exact bit_one _
    have h3 : s (.inr (r, true)) = (w r).2 := by rw [e']; exact bit_one _
    have := (allowed_lit (ne r) (sharp _ (List.get_mem F r.val r.isLt)) t (w r).1 (w r).2).1 (ok r)
    show s (.inl (lits F ne r (LoopsKept.pick (s (.inr (r, false))) (s (.inr (r, true))))).1) =
      (lits F ne r (LoopsKept.pick (s (.inr (r, false))) (s (.inr (r, true))))).2
    rw [h1, h2, h3]
    exact this
  · intro h
    exact known.2 ⟨_, _, rfl, fun r =>
      (allowed_lit (ne r) (sharp _ (List.get_mem F r.val r.isLt)) _ _ _).2 (h r)⟩

theorem fits_enc {a : (PlatesOnRods.box F).Part → Place} (h : (PlatesOnRods.box F).Fits a) :
    Good F ne (enc a) :=
  (fits_dec small sharp ne _).1 (by rw [dec_enc small h]; exact h)

omit small sharp in
theorem step_dec (s t : Bits F) :
    Step (PlatesOnRods.box F) (dec s) (dec t) ↔ LoopsKept.OneMove s t := slide_iff s t

omit sharp in
theorem step_enc {a b : (PlatesOnRods.box F).Part → Place} (ha : (PlatesOnRods.box F).Fits a)
    (hb : (PlatesOnRods.box F).Fits b) (h : Step (PlatesOnRods.box F) a b) :
    LoopsKept.OneMove (enc (F := F) a) (enc b) :=
  (step_dec _ _).1 (by rw [dec_enc small ha, dec_enc small hb]; exact h)

theorem walk_enc {a b : (PlatesOnRods.box F).Part → Place} {l}
    (h : Walk (PlatesOnRods.box F) a l b) :
    LoopsKept.Walk (Good F ne) (enc a) (l.map enc) (enc b) := by
  induction h with
  | stay h => exact .stop (fits_enc small sharp ne h)
  | step h s w ih => exact .move (fits_enc small sharp ne h) (step_enc small h w.first s) ih

theorem walk_dec {s t : Bits F} {l} (h : LoopsKept.Walk (Good F ne) s l t) :
    Walk (PlatesOnRods.box F) (dec s) (l.map dec) (dec t) := by
  induction h with
  | stop h => exact .stay ((fits_dec small sharp ne _).2 h)
  | move h m _ ih => exact .step ((fits_dec small sharp ne _).2 h) ((step_dec _ _).2 m) ih

omit sharp in
theorem back_map {a b : (PlatesOnRods.box F).Part → Place} {l}
    (h : Walk (PlatesOnRods.box F) a l b) : (l.map (enc (F := F))).map dec = l := by
  induction h with
  | stay _ => rfl
  | step _ _ w ih =>
    show dec (enc _) :: _ = _
    rw [dec_enc small w.first, ih]

omit [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] small sharp in
theorem forth_map : ∀ l : List (Bits F), (l.map dec).map enc = l
  | [] => rfl
  | s :: l => by
    show enc (dec s) :: _ = _
    rw [enc_dec, forth_map l]

/-- Small changes of a walk of the box are small changes of the walk of its bits. -/
theorem deform_enc {a : (PlatesOnRods.box F).Part → Place} {l m}
    (h : Deform (PlatesOnRods.box F) a l m) :
    LoopsKept.Deform (Good F ne) (enc a) (l.map enc) (m.map enc) := by
  have good := fun {a} => @fits_enc V H _ _ F small sharp ne a
  have one := fun {a b} => @step_enc V H _ _ F small a b
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later ha hb s _ ih => exact .cons (good hb) (one ha hb s) ih
  | back _ ha hb s => exact .back _ (good hb) (one ha hb s)
  | square l ha hb hc hd ab bd ac cd =>
    exact around _ (good hb) (good hc) (good hd) (one ha hb ab)
      (one hb hd bd) (one ha hc ac) (one hc hd cd)

theorem deform_dec {s : Bits F} {l m} (h : LoopsKept.Deform (Good F ne) s l m) :
    Good F ne s → Deform (PlatesOnRods.box F) (dec s) (l.map dec) (m.map dec) := by
  have fits := fun s => (fits_dec small sharp ne s).2
  have one : ∀ {s t : Bits F}, LoopsKept.OneMove s t → Step (PlatesOnRods.box F) (dec s) (dec t) :=
    fun m => (step_dec _ _).2 m
  induction h with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons o m _ ih => exact fun h => .later (fits _ h) (fits _ o) (one m) (ih o)
  | back _ o m => exact fun h => .back _ (fits _ h) (fits _ o) (one m)
  | square _ _ o1 o2 o3 h1 h2 h3 h4 =>
    exact fun h => .square _ (fits _ h) (fits _ o1) (fits _ o3) (fits _ o2) (one ⟨_, h1⟩)
      (one ⟨_, h2⟩) (one ⟨_, h3⟩) (one ⟨_, h4⟩)

omit small sharp in
/-- What the box shows is what its bits show. -/
theorem look_enc (a : (PlatesOnRods.box F).Part → Place) :
    LoopsKept.look (fun v => Sum.inl (Sum.inl v)) (enc (F := F) a) =
      (PlatesOnRods.box F).look a := rfl

end Transfer
