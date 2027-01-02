-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace CompactAll

open PlatesOnRods (Box Place Slide Near bit place Rule Holds Meets Sharp choice use Allowed)

variable {V H I P : Type}

/-! ### Play with a box as walks, and small changes of a walk -/

/-- One part slides by one cube and nothing else moves. -/
def Step (B : Box V) (a b : B.Part → Place) : Prop := ∃ p, Slide p a b

/-- A walk of the box from `a` to `c`. The list holds the arrangements after the first one. All
parts lie in the hollow all the time and no two share a cube. -/
inductive Walk (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → (B.Part → Place) → Prop
  | stay {a} : B.Fits a → Walk B a [] a
  | step {a b l c} : B.Fits a → Step B a b → Walk B b l c → Walk B a (b :: l) c

/-- Two walks of the box from `a` can be changed into each other by small changes. A slide that is
undone at once may be put in or left out. And when `a`, `b`, `d`, `c` are four full arrangements
around a square, the walk may pass from `a` to `d` through `c` and not through `b`. -/
inductive Deform (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → List (B.Part → Place) → Prop
  | refl (a l) : Deform B a l l
  | symm {a l m} : Deform B a l m → Deform B a m l
  | trans {a l m n} : Deform B a l m → Deform B a m n → Deform B a l n
  | later {a b l m} : B.Fits a → B.Fits b → Step B a b → Deform B b l m →
      Deform B a (b :: l) (b :: m)
  | back {a b} (l) : B.Fits a → B.Fits b → Step B a b → Deform B a (b :: a :: l) l
  | square {a b c d} (l) : B.Fits a → B.Fits b → B.Fits c → B.Fits d → Step B a b → Step B b d →
      Step B a c → Step B c d → Deform B a (b :: d :: l) (c :: d :: l)

open Classical in
/-- The positions that a walk shows, one after the other. Slides that show nothing are left out. -/
noncomputable def shown (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → List (V → Bool)
  | _, [] => []
  | a, b :: l => if B.look b = B.look a then shown B b l else B.look b :: shown B b l

theorem Walk.first {B : Box V} {a c : B.Part → Place} {l} (h : Walk B a l c) : B.Fits a := by
  cases h <;> assumption

theorem Walk.last {B : Box V} {a c : B.Part → Place} {l} (h : Walk B a l c) : B.Fits c := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

/-- The box is the puzzle `R` with its exact rules, its exact solutions and its exact loops.

* `fit` and `fill`: the box shows the legal positions and no others.
* `play`: every walk of the box shows a solution of the puzzle.
* `lift`: every solution can be played between any two full arrangements that show its ends, move
  by move and without any extra shown move.
* `loops`: two walks of the box with the same ends can be changed into each other exactly when the
  solutions that they show can. In the puzzle a move and its undo may be put in or left out, and two
  moves of different pieces may be swapped when all four positions are legal. -/
structure Keeps (B : Box V) (R : (V → Bool) → Prop) : Prop where
  fit : ∀ a, B.Fits a → R (B.look a)
  fill : ∀ x, R x → ∃ a, B.Fits a ∧ B.look a = x
  play : ∀ {a l b}, Walk B a l b → LoopsKept.Walk R (B.look a) (shown B a l) (B.look b)
  lift : ∀ {a b w}, B.Fits a → B.Fits b → LoopsKept.Walk R (B.look a) w (B.look b) →
    ∃ l, Walk B a l b ∧ shown B a l = w
  loops : ∀ {a b l m}, Walk B a l b → Walk B a m b →
    (Deform B a l m ↔ LoopsKept.Deform R (B.look a) (shown B a l) (shown B a m))

/-! ### Arrangements of plates and rods as lists of bits

A plate has one bit and a rod has two. By `fits_iff` of `PlatesOnRods.lean` a full arrangement is
the same as a legal state of these bits, and a slide changes one bit. -/

/-- The choice number `k` of a rule that has a choice. -/
noncomputable def lit (c : Rule I) (ne : c ≠ []) (k : Fin 3) : I × Bool :=
  Classical.choose (PlatesOnRods.choice_some ne (k := k.val) (by have := k.isLt; omega))

theorem lit_spec (c : Rule I) (ne : c ≠ []) (k : Fin 3) : choice c k.val = some (lit c ne k) :=
  Classical.choose_spec (PlatesOnRods.choice_some ne (k := k.val) (by have := k.isLt; omega))

theorem lit_mem (c : Rule I) (ne : c ≠ []) (k : Fin 3) : lit c ne k ∈ c :=
  PlatesOnRods.choice_mem (lit_spec c ne k)

theorem pick_use (p q : Bool) : (LoopsKept.pick p q).val = use (p, q) := by
  cases p <;> cases q <;> rfl

theorem allowed_lit {c : Rule I} (ne : c ≠ []) (sharp : Sharp c) (s : I → Bool) (p q : Bool) :
    Allowed c s (p, q) ↔
      s (lit c ne (LoopsKept.pick p q)).1 = (lit c ne (LoopsKept.pick p q)).2 := by
  have e := lit_spec c ne (LoopsKept.pick p q)
  rw [pick_use] at e
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨l, hl, hs⟩ := h sharp
    rw [e] at hl
    cases hl
    exact hs
  · exact fun h => ⟨ne, fun _ => ⟨_, e, h⟩⟩

theorem holds_lit {c : Rule I} (ne : c ≠ []) (small : c.length ≤ 3) (s : I → Bool) :
    (∃ k, s (lit c ne k).1 = (lit c ne k).2) ↔ Holds c s := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨_, lit_mem c ne k, h⟩
  · rintro ⟨l, hl, h⟩
    have find : ∀ k : Fin 3, choice c k.val = some l → s (lit c ne k).1 = (lit c ne k).2 := by
      intro k hk
      rw [lit_spec c ne k] at hk
      cases hk
      exact h
    rcases PlatesOnRods.choice_all small hl with e | e | e
    · exact ⟨0, find 0 e⟩
    · exact ⟨1, find 1 e⟩
    · exact ⟨2, find 2 e⟩

section Bits

variable {F : List (Rule I)}

/-- The bits of plates and rods. -/
abbrev Bits (F : List (Rule I)) := I ⊕ (Fin F.length × Bool) → Bool

/-- Read the bits from an arrangement. -/
def enc (a : I ⊕ Fin F.length → Place) : Bits F
  | .inl i => decide ((a (.inl i)).2.1 = 1)
  | .inr (r, false) => decide ((a (.inr r)).1 = 1)
  | .inr (r, true) => decide ((a (.inr r)).2.2 = 1)

/-- The arrangement with the given bits. -/
def dec (s : Bits F) : I ⊕ Fin F.length → Place :=
  place (fun i => s (.inl i)) fun r => (s (.inr (r, false)), s (.inr (r, true)))

theorem bit_one (b : Bool) : decide (bit b = 1) = b := by cases b <;> rfl

theorem enc_dec (s : Bits F) : enc (dec s) = s := by
  funext i
  rcases i with i | ⟨r, _ | _⟩ <;> exact bit_one _

theorem dec_enc_place (s : I → Bool) (w : Fin F.length → Bool × Bool) :
    dec (enc (F := F) (place s w)) = place s w := by
  funext p
  rcases p with i | r
  · show (0, bit (decide (bit (s i) = 1)), 0) = ((0, bit (s i), 0) : Place)
    rw [bit_one]
  · show (bit (decide (bit (w r).1 = 1)), 0, bit (decide (bit (w r).2 = 1))) =
      ((bit (w r).1, 0, bit (w r).2) : Place)
    rw [bit_one, bit_one]

theorem dec_inj {s t : Bits F} (h : dec s = dec t) : s = t := by
  rw [← enc_dec s, h, enc_dec]

/-- The choices of all rules, one rule for every rod. -/
noncomputable def lits (F : List (Rule I)) (ne : ∀ r : Fin F.length, F.get r ≠ []) :
    Fin F.length → Fin 3 → I × Bool := fun r => lit (F.get r) (ne r)

/-- A slide changes one bit, and every change of one bit is a slide. -/
theorem slide_iff (s t : Bits F) :
    (∃ p, Slide p (dec s) (dec t)) ↔ LoopsKept.OneMove s t := by
  have plate : ∀ j, dec t (.inl j) = dec s (.inl j) → t (.inl j) = s (.inl j) := by
    intro j h
    have : (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place) := h
    exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.2.1) this)
  have rod : ∀ r, dec t (.inr r) = dec s (.inr r) → ∀ b, t (.inr (r, b)) = s (.inr (r, b)) := by
    intro r h b
    have : (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) =
      ((bit (s (.inr (r, false))), 0, bit (s (.inr (r, true)))) : Place) := h
    cases b
    · exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.1) this)
    · exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.2.2) this)
  constructor
  · rintro ⟨p, near, rest⟩
    rcases p with i | r
    · have near : Near (0, bit (s (.inl i)), 0) (0, bit (t (.inl i)), 0) := near
      refine ⟨.inl i, fun e => ?_, fun j ne => ?_⟩
      · rw [e] at near
        simp only [Near] at near
        omega
      · rcases j with j | ⟨r, b⟩
        · exact plate j (rest _ fun e => ne (by rw [Sum.inl.inj e]))
        · exact rod r (rest _ (by simp)) b
    · have near : Near (bit (s (.inr (r, false))), 0, bit (s (.inr (r, true))))
        (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) := near
      have others : ∀ j, (∀ b, j ≠ .inr (r, b)) → t j = s j := by
        intro j ne
        rcases j with j | ⟨q, b⟩
        · exact plate j (rest _ (by simp))
        · exact rod q (rest _ fun e => ne b (by rw [Sum.inr.inj e])) b
      simp only [Near] at near
      rcases near with ⟨h, -, e⟩ | ⟨-, h, -⟩ | ⟨e, -, h⟩
      · have e := PlatesOnRods.bit_inj e
        refine ⟨.inr (r, false), fun c => ?_, fun j ne => ?_⟩
        · rw [c] at h; omega
        · by_cases c : j = .inr (r, true)
          · rw [c]; exact e
          · exact others j fun b => by cases b <;> assumption
      · omega
      · have e := PlatesOnRods.bit_inj e
        refine ⟨.inr (r, true), fun c => ?_, fun j ne => ?_⟩
        · rw [c] at h; omega
        · by_cases c : j = .inr (r, false)
          · rw [c]; exact e
          · exact others j fun b => by cases b <;> assumption
  · rintro ⟨i, change, rest⟩
    have step := PlatesOnRods.bit_step change
    rcases i with i | ⟨r, b⟩
    · refine ⟨.inl i, .inr (.inl ⟨rfl, step, rfl⟩), fun q hq => ?_⟩
      rcases q with j | r
      · show (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place)
        rw [rest (.inl j) fun e => hq (by rw [Sum.inl.inj e])]
      · show (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) =
          ((bit (s (.inr (r, false))), 0, bit (s (.inr (r, true)))) : Place)
        rw [rest _ (by simp), rest _ (by simp)]
    · have others : ∀ q, q ≠ Sum.inr r → dec t q = dec s q := by
        intro q hq
        rcases q with j | q
        · show (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place)
          rw [rest _ (by simp)]
        · have ne : ∀ b', (Sum.inr (q, b') : I ⊕ (Fin F.length × Bool)) ≠ .inr (r, b) := by
            intro b' e
            exact hq (by rw [(Prod.mk.inj (Sum.inr.inj e)).1])
          show (bit (t (.inr (q, false))), 0, bit (t (.inr (q, true)))) =
            ((bit (s (.inr (q, false))), 0, bit (s (.inr (q, true)))) : Place)
          rw [rest _ (ne _), rest _ (ne _)]
      refine ⟨.inr r, ?_, others⟩
      show Near (bit (s (.inr (r, false))), 0, bit (s (.inr (r, true))))
        (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true))))
      cases b
      · exact .inl ⟨step, rfl, by rw [rest (.inr (r, true)) (by simp)]⟩
      · exact .inr (.inr ⟨by rw [rest (.inr (r, false)) (by simp)], rfl, step⟩)

end Bits

/-! ### Two ways to write walks of states

`LoopsKept.lean` and `NoIdleLoops.lean` have the same walks and the same small changes, written in
two ways. -/

section Bridge

variable {S : (I → Bool) → Prop} {s t a b : I → Bool} {l m : List (I → Bool)}

theorem flips (s : I → Bool) (i : I) : LoopsKept.Flip i s (NoIdleLoops.flip s i) :=
  ⟨by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_same]; cases s i <;> simp,
    fun j h => by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_other _ _ h]⟩

/-- Two ways around four legal states may be exchanged, whatever pieces move. -/
theorem around (l : List (I → Bool)) (ha : S a) (hb : S b) (ht : S t)
    (sa : LoopsKept.OneMove s a) (at' : LoopsKept.OneMove a t) (sb : LoopsKept.OneMove s b)
    (bt : LoopsKept.OneMove b t) : LoopsKept.Deform S s (a :: t :: l) (b :: t :: l) := by
  rcases NoIdleLoops.square_kinds sa at' sb bt with e | e | ⟨i, j, ij, ea, eb, et, et'⟩
  · rw [e]; exact .refl _ _
  · subst e; exact (LoopsKept.Deform.back l ha sa).trans (LoopsKept.Deform.back l hb sb).symm
  · refine .square l ij ha ht hb (ea ▸ flips s i) ?_ (eb ▸ flips s j) ?_
    · rw [et, ← ea]; exact flips a j
    · rw [et', ← eb]; exact flips b i

theorem walk_iff : LoopsKept.Walk S s l t ↔ NoIdleLoops.Walk S s l t := by
  constructor
  · intro h
    induction h with
    | stop h => exact .stay h
    | move h m _ ih => exact .step h m ih
  · intro h
    induction h with
    | stay h => exact .stop h
    | step h m _ ih => exact .move h m ih

theorem deform_iff : LoopsKept.Deform S s l m ↔ NoIdleLoops.Deform S s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons h m _ ih => exact .later h m ih
    | back _ h m => exact .back _ h m
    | square _ _ h1 h2 h3 f1 f2 f3 f4 =>
      exact .square _ h1 h3 h2 ⟨_, f1⟩ ⟨_, f2⟩ ⟨_, f3⟩ ⟨_, f4⟩
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later h m _ ih => exact .cons h m ih
    | back _ h m => exact .back _ h m
    | square l h1 h2 h3 m1 m2 m3 m4 => exact around l h1 h2 h3 m1 m2 m3 m4

end Bridge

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
    exact around l (good hb) (good hc) (good hd) (one ha hb ab)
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
end CompactAll
