-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import UniversalPuzzle
import CompactMachine
import LoopsKept
import ThreeCopies
import NoIdleLoops
import PlatesOnRods
/-!
One closed box of loose solid blocks for a reversible puzzle, with size, rules, loops and prices at once.
* `pictures_all`: every picture of n bits shows a position and a circuit of g NAND gates tells of two different
  pictures whether a move joins them. At most 64 n + 10 g + 57 blocks.
* `puzzle_all`: only some pictures show a position. At most 94 n + 10 g + 117 blocks.
* `oneGate_box`, `allMoves_box`: examples that meet the hypotheses.
`Plays` says what is kept: see its description below. Loops are those of the graph of positions and moves.
Only whole-cell sliding is treated here. Turning, clearance and one-way moves are not.
Needs, in this order: UniversalPuzzle, CompactMachine, LoopsKept, ThreeCopies, NoIdleLoops, PlatesOnRods.
NoIdleLoops.lean has no import line of its own, so build it behind UniversalPuzzle.
-/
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

/-! ### The general step: a list of short rules that keeps the loops gives a box that keeps them -/

open Classical in
/-- The rules that do not name one piece in both positions. The others always hold, so they can be
left out. -/
noncomputable def trim (F : List (Rule I)) : List (Rule I) := F.filter fun c => decide (Sharp c)

theorem trim_mem {F : List (Rule I)} {c : Rule I} : c ∈ trim F ↔ c ∈ F ∧ Sharp c := by
  unfold trim
  rw [List.mem_filter, decide_eq_true_iff]

theorem trim_length (F : List (Rule I)) : (trim F).length ≤ F.length := List.length_filter_le _ _

theorem trim_meets (F : List (Rule I)) : Meets (trim F) = Meets F := by
  funext s
  apply propext
  constructor
  · intro h c hc
    by_cases sharp : Sharp c
    · exact h c (trim_mem.2 ⟨hc, sharp⟩)
    · have : ∃ i, (i, true) ∈ c ∧ (i, false) ∈ c := Classical.byContradiction fun no =>
        sharp fun i a b => no ⟨i, a, b⟩
      obtain ⟨i, a, b⟩ := this
      cases e : s i
      · exact ⟨_, b, e⟩
      · exact ⟨_, a, e⟩
  · exact fun h c hc => h c (trim_mem.1 hc).1

theorem shown_enc [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))} :
    ∀ (l : List ((PlatesOnRods.box F).Part → Place)) (a : (PlatesOnRods.box F).Part → Place),
      LoopsKept.seen (fun v => Sum.inl (Sum.inl v)) (enc (F := F) a) (l.map enc) =
        shown (PlatesOnRods.box F) a l
  | [], _ => rfl
  | b :: l, a => by
    have ih := shown_enc l b
    have ea := look_enc (F := F) a
    have eb := look_enc (F := F) b
    show LoopsKept.seen _ (enc a) (enc b :: l.map enc) = _
    unfold shown
    by_cases h : (PlatesOnRods.box F).look b = (PlatesOnRods.box F).look a
    · rw [if_pos h, LoopsKept.seen_same (by rw [ea, eb]; exact h), ih]
    · rw [if_neg h, LoopsKept.seen_new (by rw [ea, eb]; exact h), ih, eb]

/-- **Solid blocks keep the loops.** Let the rules `F` name at most three pieces each, some of them
hidden, and let the machine with these rules have the same solutions and the same loops as the
puzzle `R`. Then the box of plates and rods for these rules is the puzzle `R` with its exact rules,
solutions and loops. -/
theorem rules_keep [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {R : (V → Bool) → Prop}
    (A : LoopsKept.SameLoops Sum.inl R (Meets F)) : Keeps (PlatesOnRods.box (trim F)) R := by
  have small' : ∀ c, c ∈ trim F → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have sharp : ∀ c, c ∈ trim F → Sharp c := fun c hc => (trim_mem.1 hc).2
  rw [← trim_meets F] at A
  revert A small' sharp
  generalize trim F = E
  intro A small' sharp
  by_cases ne : ∀ r : Fin E.length, E.get r ≠ []
  · -- every rule has a choice
    have rods := LoopsKept.rods_keep_loops (lits E ne) fun r k k' e => by
      have a := lit_mem (E.get r) (ne r) k
      have b := lit_mem (E.get r) (ne r) k'
      have s := sharp _ (List.get_mem E r.val r.isLt)
      have e : (lit (E.get r) (ne r) k).1 = (lit (E.get r) (ne r) k').1 := e
      show (lit (E.get r) (ne r) k).2 = (lit (E.get r) (ne r) k').2
      revert a b e
      generalize lit (E.get r) (ne r) k = x
      generalize lit (E.get r) (ne r) k' = y
      obtain ⟨i, p⟩ := x
      obtain ⟨j, q⟩ := y
      intro a b e
      have e : i = j := e
      subst e
      cases p <;> cases q
      · rfl
      · exact (s i b a).elim
      · exact (s i a b).elim
      · rfl
    have puzzle : (fun x => ∀ r, ∃ k, x (lits E ne r k).1 = (lits E ne r k).2) = Meets E := by
      funext x
      apply propext
      constructor
      · intro h c hc
        obtain ⟨r, hr⟩ := List.get_of_mem hc
        rw [← hr]
        exact (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).1 (h r)
      · exact fun h r => (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).2
          (h _ (List.get_mem E r.val r.isLt))
    rw [puzzle] at rods
    have B := A.comp rods
    have good := fun {a} => @fits_enc V H _ _ E small' sharp ne a
    refine ⟨fun a h => B.fit _ (good h), fun x h => ?_, fun w => ?_, fun {a b w} ha hb h => ?_,
      fun {a b l m} h k => ?_⟩
    · obtain ⟨s, hs, e⟩ := B.fill x h
      refine ⟨dec s, (fits_dec small' sharp ne s).2 hs, ?_⟩
      rw [← look_enc, enc_dec]
      exact e
    · rw [← shown_enc]
      exact B.play (walk_enc small' sharp ne w)
    · obtain ⟨l, hl, e⟩ := B.lift (good ha) (good hb) h
      have k := walk_dec small' sharp ne hl
      rw [dec_enc small' ha, dec_enc small' hb] at k
      refine ⟨_, k, ?_⟩
      rw [← shown_enc, forth_map]
      exact e
    · rw [← shown_enc, ← shown_enc]
      refine Iff.trans ?_ (B.loops (walk_enc small' sharp ne h) (walk_enc small' sharp ne k))
      refine ⟨deform_enc small' sharp ne, fun d => ?_⟩
      have d := deform_dec small' sharp ne d (good h.first)
      rw [dec_enc small' h.first, back_map small' h, back_map small' k] at d
      exact d
  · -- a rule without a choice can never be met, so there is nothing to show
    have empty : ∀ s, ¬ Meets E s := by
      intro s h
      refine ne fun r e => ?_
      obtain ⟨l, hl, -⟩ := h _ (List.get_mem E r.val r.isLt)
      have e : E.get ⟨r.val, r.isLt⟩ = [] := e
      rw [e] at hl
      exact absurd hl (List.not_mem_nil _)
    have none : ∀ a, ¬ (PlatesOnRods.box E).Fits a := by
      intro a h
      obtain ⟨s, w, -, ok⟩ :=
        (PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small' a).1 h
      exact empty s (PlatesOnRods.seated_meets ok)
    refine ⟨fun a h => (none a h).elim, fun x h => ?_, fun w => (none _ w.first).elim,
      fun ha _ _ => (none _ ha).elim, fun h _ => (none _ h.first).elim⟩
    obtain ⟨s, hs, -⟩ := A.fill x h
    exact (empty s hs).elim

/-! ### Exact counts and exact prices -/

theorem exists_least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ n, Q n ∧ ∀ m, Q m → n ≤ m := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases c : ∃ m, m < k ∧ Q m
    · obtain ⟨m, lt, hm⟩ := c
      exact ih m lt hm
    · exact ⟨k, hk, fun m hm => Classical.byContradiction fun lt => c ⟨m, by omega, hm⟩⟩

section Prices

variable {B : Box V} {R : (V → Bool) → Prop} {a b : B.Part → Place} {l m : List (B.Part → Place)}

/-- **Exact counts.** A play with exactly `k` shown moves joins two full arrangements exactly when
the puzzle has a solution with `k` moves between the positions that they show. -/
theorem Keeps.counts (A : Keeps B R) (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (shown B a l).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧ w.length = k := by
  constructor
  · rintro ⟨l, h, e⟩
    exact ⟨_, A.play h, e⟩
  · rintro ⟨w, h, e⟩
    obtain ⟨l, hl, e'⟩ := A.lift ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- **Exact prices in every class.** Take a play `l` and all plays that it can be changed into. They
have exactly the numbers of shown moves that the solutions have into which the shown solution can be
changed. -/
theorem Keeps.prices (A : Keeps B R) (h : Walk B a l b) (k : Nat) :
    (∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧
        LoopsKept.Deform R (B.look a) (shown B a l) w ∧ w.length = k := by
  constructor
  · rintro ⟨m, hm, d, e⟩
    exact ⟨_, A.play hm, (A.loops h hm).1 d, e⟩
  · rintro ⟨w, hw, d, e⟩
    obtain ⟨m, hm, e'⟩ := A.lift h.first h.last hw
    exact ⟨m, hm, (A.loops h hm).2 (by rw [e']; exact d), by rw [e', e]⟩

/-- **The cheapest play of a class.** Every play can be changed into one that shows as few moves as
any play of its class. This number is the length of a shortest solution in the class of the shown
solution. -/
theorem Keeps.cheapest (A : Keeps B R) (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      (∀ m', Walk B a m' b → Deform B a l m' → (shown B a m).length ≤ (shown B a m').length) ∧
      ∀ w, LoopsKept.Walk R (B.look a) w (B.look b) →
        LoopsKept.Deform R (B.look a) (shown B a l) w → (shown B a m).length ≤ w.length := by
  obtain ⟨k, ⟨m, hm, d, e⟩, least⟩ :=
    exists_least (Q := fun k => ∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k)
      ⟨_, l, h, .refl _ _, rfl⟩
  refine ⟨m, hm, d, fun m' h' d' => ?_, fun w hw dw => ?_⟩
  · rw [e]; exact least _ ⟨m', h', d', rfl⟩
  · rw [e]; exact least _ ((A.prices h _).2 ⟨w, hw, dw, rfl⟩)

/-- **No idle loops.** A closed play that shows no move can be shrunk to waiting. -/
theorem Keeps.idle (A : Keeps B R) (h : Walk B a l a) (still : shown B a l = []) :
    Deform B a l [] := by
  refine (A.loops h (.stay h.first)).2 ?_
  rw [still]
  exact .refl _ _

end Prices

/-! ### The same counts for plays that push several parts at once

`PlatesOnRods.lean` counts the slides of visible plates, also when several parts are pushed at once.
The next lemmas supply its hypothesis. -/

section Counts

variable {F : List (Rule (V ⊕ H))} {R : (V → Bool) → Prop}

theorem route_walk {x y : V → Bool} {k : Nat} :
    PlatesOnRods.Route R x k y ↔ ∃ w, LoopsKept.Walk R x w y ∧ w.length = k := by
  constructor
  · intro h
    induction h with
    | stay h => exact ⟨[], .stop h, rfl⟩
    | @move k y z _ m hz ih =>
      obtain ⟨w, hw, e⟩ := ih
      exact ⟨w ++ [z], hw.append (.move hw.last m (.stop hz)), by
        rw [List.length_append, e]; rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have front : ∀ {x y z : V → Bool} {k}, R x → LoopsKept.OneMove x y →
        PlatesOnRods.Route R y k z → PlatesOnRods.Route R x (k + 1) z := by
      intro x y z k hx m r
      induction r with
      | stay hy => exact .move (.stay hx) m hy
      | move _ m' hz ih => exact .move ih m' hz
    induction hw with
    | stop h => exact .stay h
    | move h m _ ih => exact front h m ih

theorem join_left (x : V → Bool) (h : H → Bool) :
    LoopsKept.look Sum.inl (PlatesOnRods.join x h) = x := rfl

theorem play_walk {x y : V → Bool} {h g : H → Bool} {k : Nat}
    (p : PlatesOnRods.Play (PlatesOnRods.Written F) x h k y g) :
    ∃ a, LoopsKept.Walk (Meets F) (PlatesOnRods.join x h) a (PlatesOnRods.join y g) ∧
      (LoopsKept.seen Sum.inl (PlatesOnRods.join x h) a).length = k := by
  induction p with
  | stay h => exact ⟨[], .stop h, rfl⟩
  | @hidden k y g g' _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join y g'], ha.append (.move ha.last ⟨.inr i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl _ => rfl
      | inr j => exact r j fun e => n (by rw [e])
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_same (by rfl), List.length_append, e]
      rfl
  | @visible k y g z _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join z g], ha.append (.move ha.last ⟨.inl i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl j => exact r j fun e => n (by rw [e])
      | inr _ => rfl
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_new, List.length_append, e]
      · rfl
      · exact fun e => c (congrFun e i)

theorem walk_play {s t : V ⊕ H → Bool} {a} (w : LoopsKept.Walk (Meets F) s a t) :
    PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v)) (fun i => s (.inr i))
      (LoopsKept.seen Sum.inl s a).length (fun v => t (.inl v)) fun i => t (.inr i) := by
  have whole : ∀ {s : V ⊕ H → Bool}, Meets F s →
      PlatesOnRods.Written F (fun v => s (.inl v)) fun i => s (.inr i) := by
    intro s h
    show Meets F (PlatesOnRods.join _ _)
    rw [← PlatesOnRods.join_parts]
    exact h
  induction w with
  | stop h => exact .stay (whole h)
  | @move s u t a hs m w ih =>
    obtain ⟨i, c, r⟩ := m
    have hu := whole w.first
    cases i with
    | inl v =>
      have e : (fun i => u (.inr i)) = fun i => s (.inr i) := funext fun i => r _ (by simp)
      rw [LoopsKept.seen_new fun e => c (congrFun e v), List.length_cons, Nat.add_comm]
      refine (PlatesOnRods.Play.visible (.stay (whole hs)) ⟨v, c, fun j n => r _ ?_⟩ ?_).trans ?_
      · exact fun e => n (Sum.inl.inj e)
      · rw [← e]; exact hu
      · rw [← e]; exact ih
    | inr i =>
      have e : (fun v => u (.inl v)) = fun v => s (.inl v) := funext fun i => r _ (by simp)
      have e' : LoopsKept.look (Sum.inl : V → V ⊕ H) u = LoopsKept.look Sum.inl s := e
      rw [LoopsKept.seen_same e']
      have one : PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v))
          (fun i => s (.inr i)) 0 (fun v => s (.inl v)) fun i => u (.inr i) := by
        refine .hidden (.stay (whole hs)) ⟨i, c, fun j n => r _ fun e => n (Sum.inr.inj e)⟩ ?_
        rw [← e]; exact hu
      rw [e] at ih
      have both := one.trans ih
      rw [Nat.zero_add] at both
      exact both

/-- A machine with the same loops is in particular the same puzzle in the sense of
`PlatesOnRods.lean`. -/
theorem same_puzzle (A : LoopsKept.SameLoops Sum.inl R (Meets F)) :
    PlatesOnRods.SamePuzzle R (PlatesOnRods.Written F) where
  positions x := by
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := A.fill x h
      refine ⟨fun i => s (.inr i), ?_⟩
      show Meets F (PlatesOnRods.join _ _)
      rw [← e]
      have := PlatesOnRods.join_parts s
      exact this ▸ hs
    · rintro ⟨h, k⟩
      exact A.fit _ k
  solutions k x h y g hx hy := by
    rw [route_walk]
    constructor
    · intro p
      obtain ⟨a, w, e⟩ := play_walk p
      exact ⟨_, A.play w, e⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨a, ha, e'⟩ := A.lift (s := PlatesOnRods.join x h) (t := PlatesOnRods.join y g) hx hy hw
      have p := walk_play ha
      rw [e', e] at p
      exact p

end Counts

/-! ### First answer: positions given by a circuit, commuting moves may be swapped -/

/-- **Size, rules, loops and prices at once.** Let a circuit of `g` NAND gates recognise the legal
positions of `n` two-place pieces. Then there is one closed box of loose solid blocks with these
properties.

* It has at most `151 n + 72 g + 40` parts: a plate for each of the `n` pieces, `54 n + 24 g + 15`
  hidden plates and at most `96 n + 48 g + 25` rods. The walls and all parts are one block each, and
  the outside has the stated measures (`Made`).
* After one level cut every part lifts straight out (`Lifts`).
* It shows exactly the legal positions, plays with exactly `k` slides of shown plates match solutions
  with exactly `k` moves (`Same`), and pushing several parts at once gains nothing (`Single`).
* It has exactly the loops of the puzzle, where two independent moves may be swapped (`Keeps`). By
  `Keeps.cheapest` the least number of shown moves in every class of plays is the length of the
  shortest solution in the class of solutions that it shows. -/
theorem circuit_all {n g : Nat} (C : CompactMachine.Circuit n g) :
    ∃ (H : Type) (_ : PlatesOnRods.Listed H) (F : List (Rule (Fin n ⊕ H))),
      PlatesOnRods.size H = 54 * n + 24 * g + 15 ∧ F.length ≤ 96 * n + 48 * g + 25 ∧
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 151 * n + 72 * g + 40 ∧
      (PlatesOnRods.box F).Made (PlatesOnRods.low (55 * n + 24 * g + 15) F.length)
        (PlatesOnRods.high (55 * n + 24 * g + 15) F.length) ∧
      (∀ a, (PlatesOnRods.box F).Fits a →
        (∀ p, PlatesOnRods.Whole (PlatesOnRods.piece F a p)) ∧
          PlatesOnRods.Lifts (PlatesOnRods.piece F a) PlatesOnRods.Piece.turn) ∧
      (PlatesOnRods.box F).Same C.Accepts ∧ (PlatesOnRods.box F).Single ∧
      Keeps (PlatesOnRods.box F) C.Accepts := by
  obtain ⟨A, small, count, inner⟩ := ThreeCopies.circuit_keeps_loops C
  let E : List (Rule (Fin n ⊕ ThreeCopies.Inner C.wiring)) := ThreeCopies.machine C.wiring
  have A : LoopsKept.SameLoops Sum.inl C.Accepts (Meets E) := A
  have small : ∀ c, c ∈ E → c.length ≤ 3 := small
  have count : E.length = 96 * n + 48 * g + 25 := count
  let here : PlatesOnRods.Listed (ThreeCopies.Inner C.wiring) :=
    ⟨LoopsKept.Listed.all, LoopsKept.Listed.complete⟩
  have hidden : PlatesOnRods.size (ThreeCopies.Inner C.wiring) = 54 * n + 24 * g + 15 := inner
  have keep := rules_keep small A
  rw [← trim_meets E] at A
  have small' : ∀ c, c ∈ trim E → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have fewer := trim_length E
  rw [count] at fewer
  obtain ⟨same, single, made, parts⟩ := PlatesOnRods.rules_box (trim E) small' (same_puzzle A)
  have total : PlatesOnRods.size (Fin n ⊕ ThreeCopies.Inner C.wiring) = 55 * n + 24 * g + 15 := by
    rw [PlatesOnRods.size_sum, PlatesOnRods.size_fin, hidden]; omega
  rw [total] at made
  refine ⟨_, here, trim E, hidden, fewer, ?_, made,
    fun a h => PlatesOnRods.box_opens small' h, same, single, keep⟩
  rw [parts, PlatesOnRods.size_fin, hidden]
  omega

/-! ### Second answer: moves of any kind given by a circuit -/

open Classical in
/-- The moves that a walk shows under a reading, one after the other. Each is written as the pair of
the positions before and after it. -/
noncomputable def moves (B : Box V) (read : (V → Bool) → P) :
    (B.Part → Place) → List (B.Part → Place) → List (P × P)
  | _, [] => []
  | a, b :: l => (if read (B.look b) = read (B.look a) then [] else
      [(read (B.look a), read (B.look b))]) ++ moves B read b l

theorem moves_shown (B : Box V) (read : (V → Bool) → P) :
    ∀ (l : List (B.Part → Place)) (a : B.Part → Place),
      moves B read a l = NoIdleLoops.solution read (B.look a) (shown B a l)
  | [], _ => rfl
  | b :: l, a => by
    have ih := moves_shown B read l b
    unfold moves shown
    by_cases h : B.look b = B.look a
    · rw [if_pos h, if_pos (by rw [h]), ih, h]
      rfl
    · rw [if_neg h, ih]
      rfl

/-- The box with the reading `read` is the puzzle `Z` with its exact solutions and its exact loops.
A move of `Z` may change many parts at once.

* `shows`: every position is shown.
* `sound`: every walk of the box shows a solution.
* `full`: every solution is shown, move by move, between any two full arrangements that show its
  ends.
* `loops`: two walks with the same ends can be changed into each other exactly when they show the
  same solution, up to moves that are undone at once. -/
structure Plays (B : Box V) (read : (V → Bool) → P) (Z : UniversalPuzzle.Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  sound : ∀ {a l b}, Walk B a l b →
    NoIdleLoops.Solution Z (read (B.look a)) (moves B read a l) (read (B.look b))
  full : ∀ {a b w}, B.Fits a → B.Fits b →
    NoIdleLoops.Solution Z (read (B.look a)) w (read (B.look b)) →
      ∃ l, Walk B a l b ∧ moves B read a l = w
  loops : ∀ {a b l m}, Walk B a l b → Walk B a m b →
    (Deform B a l m ↔ NoIdleLoops.Same NoIdleLoops.swap (moves B read a l) (moves B read a m))

open Classical in
theorem push_short {M : Type} (inv : M → M) (e : M) :
    ∀ l : List M, (NoIdleLoops.push inv e l).length ≤ l.length + 1
  | [] => Nat.le_refl _
  | f :: k => by
    show (if f = inv e then k else e :: f :: k).length ≤ k.length + 1 + 1
    by_cases h : f = inv e
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact Nat.le_refl _

theorem reduce_short {M : Type} (inv : M → M) :
    ∀ l : List M, (NoIdleLoops.reduce inv l).length ≤ l.length
  | [] => Nat.le_refl _
  | e :: l => Nat.le_trans (push_short inv e _) (Nat.succ_le_succ (reduce_short inv l))

/-- **The cheapest play of a class.** Every play can be changed into one that shows exactly the
solution without moves that are undone at once. No play of its class shows fewer moves. -/
theorem Plays.cheapest {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} {l} (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      moves B read a m = NoIdleLoops.reduce NoIdleLoops.swap (moves B read a l) ∧
      ∀ m', Walk B a m' b → Deform B a l m' →
        (moves B read a m).length ≤ (moves B read a m').length := by
  obtain ⟨m, hm, e⟩ := A.full h.first h.last (NoIdleLoops.reduce_solution (A.sound h))
  refine ⟨m, hm, (A.loops h hm).2 (by rw [e]; exact NoIdleLoops.same_reduce _), e,
    fun m' h' d => ?_⟩
  have same := (NoIdleLoops.same_iff NoIdleLoops.swap_swap).1 ((A.loops h h').1 d)
  rw [e, same]
  exact reduce_short _ _

/-- **Exact counts.** -/
theorem Plays.counts {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (moves B read a l).length = k) ↔
      Z.Route (read (B.look a)) k (read (B.look b)) := by
  constructor
  · rintro ⟨l, h, rfl⟩
    exact (A.sound h).route
  · intro r
    obtain ⟨w, e, h⟩ := NoIdleLoops.solution_of_route r
    obtain ⟨l, hl, e'⟩ := A.full ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- An exact machine whose box keeps its loops is an exact box. -/
theorem plays_of {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {L : (V → Bool) → Prop} {d : Nat} (A : Keeps B L) (E : NoIdleLoops.Exact L read Z d) :
    Plays B read Z where
  shows p := by
    obtain ⟨s, hs, e⟩ := E.shown p
    obtain ⟨a, ha, e'⟩ := A.fill s hs
    exact ⟨a, ha, by rw [e', e]⟩
  sound h := by
    rw [moves_shown]
    exact E.sound (walk_iff.1 (A.play h))
  full ha hb h := by
    obtain ⟨w, hw, e, -⟩ := E.full (A.fit _ ha) (A.fit _ hb) h
    obtain ⟨l, hl, e'⟩ := A.lift ha hb (walk_iff.2 hw)
    exact ⟨l, hl, by rw [moves_shown, e', e]⟩
  loops h k := by
    rw [moves_shown, moves_shown, A.loops h k, deform_iff]
    exact E.loops (walk_iff.1 (A.play h)) (walk_iff.1 (A.play k))

/-- The box of a machine of `NoIdleLoops.lean`. Every piece of the machine has a plate that shows
it, and every rule has a rod. -/
theorem machine_plays {K : Type} [PlatesOnRods.Listed K] {F : List (Rule K)}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {read : (K → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {d : Nat} (E : NoIdleLoops.Exact (Meets F) read Z d) :
    Plays (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))) read Z ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Single ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Made
        (PlatesOnRods.low (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length)
        (PlatesOnRods.high (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length) ∧
      PlatesOnRods.size (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Part ≤
        PlatesOnRods.size K + F.length := by
  have small' : ∀ c, c ∈ F.map PlatesOnRods.lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [PlatesOnRods.lift, List.length_map]
    exact small d hd
  have A : LoopsKept.SameLoops (Sum.inl : K → K ⊕ Empty) (Meets F)
      (Meets (F.map PlatesOnRods.lift)) := by
    have A := ThreeCopies.renamed (Sum.inl : K → K ⊕ Empty)
      (fun i => match i with | .inl k => k | .inr e => e.elim)
      (fun i => match i with | .inl _ => rfl | .inr e => e.elim) (fun _ => rfl) (S := Meets F)
    have e : (fun s => Meets F (LoopsKept.look (Sum.inl : K → K ⊕ Empty) s)) =
        Meets (F.map PlatesOnRods.lift) := by
      funext s
      apply propext
      have h := PlatesOnRods.lift_written (F := F) (x := fun k => s (.inl k))
        (h := fun e => s (.inr e))
      unfold PlatesOnRods.Written at h
      rw [← PlatesOnRods.join_parts] at h
      exact h.symm
    rw [e] at A
    exact A
  have keep := rules_keep small' A
  rw [← trim_meets (F.map PlatesOnRods.lift)] at A
  have small'' : ∀ c, c ∈ trim (F.map PlatesOnRods.lift) → c.length ≤ 3 :=
    fun c hc => small' c (trim_mem.1 hc).1
  obtain ⟨-, single, made, parts⟩ := PlatesOnRods.rules_box _ small'' (same_puzzle A)
  have z : PlatesOnRods.size Empty = 0 := rfl
  have total : PlatesOnRods.size (K ⊕ Empty) = PlatesOnRods.size K := by
    rw [PlatesOnRods.size_sum, z]; rfl
  rw [total] at made
  refine ⟨plays_of keep E, single, made, ?_⟩
  rw [parts, z]
  have := trim_length (F.map PlatesOnRods.lift)
  rw [List.length_map] at this
  omega

/-- **Size, rules, loops and prices at once for moves of any kind.** The positions of a puzzle are
pictures of `n` bits, and a circuit of `g` NAND gates tells of two different pictures whether a move
joins them. A move may change many bits at once, like a turn of the Rubik's Cube. Every move is
reversible. Then there is a closed box of at most `64 n + 10 g + 57` loose solid blocks, with a
reading of its plates, that has exactly the solutions and exactly the loops of the puzzle. Here the
loops are those of the graph of positions and moves. -/
theorem pictures_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p)
    (inj : ∀ x y, pos x = pos y → x = y)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (out : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (right : UniversalPuzzle.Right C out (fun e => e.elim) pos Z) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 64 * UniversalPuzzle.size V + 10 * g + 57 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact_pictures undo onto inj C out right
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 19 * UniversalPuzzle.size V + 3 * g + 19 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 45 * UniversalPuzzle.size V + 7 * g + 38 := count
  rw [count]
  omega

/-- The same when only some pictures show a position. The circuit gives three answers about two
pictures: whether the first shows a position, whether the second does, and whether a move joins
them. At most `94 n + 10 g + 117` blocks are enough. -/
theorem puzzle_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) (start : P) (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (a b c : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (ha : ∀ x y, UniversalPuzzle.Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, UniversalPuzzle.Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q →
      (UniversalPuzzle.Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 94 * UniversalPuzzle.size V + 10 * g + 117 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact undo start main inj C a b c ha hb hc
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 28 * UniversalPuzzle.size V + 3 * g + 37 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 66 * UniversalPuzzle.size V + 7 * g + 80 := count
  rw [count]
  omega

/-! ### Examples that meet the hypotheses -/

/-- One NAND gate on two pieces. -/
def oneGate : CompactMachine.Circuit 2 1 where
  left _ := .inl 0
  right _ := .inl 1
  out := .inr 0

/-- The gate accepts every position but the one with both pieces on. -/
theorem oneGate_accepts (x : Fin 2 → Bool) : oneGate.Accepts x ↔ (x 0 && x 1) = false := by
  have e : oneGate.Accepts x ↔ oneGate.gate x 0 = true := Iff.rfl
  rw [e, CompactMachine.Circuit.gate_eq]
  show (!(x 0 && x 1)) = true ↔ _
  cases x 0 <;> cases x 1 <;> decide

/-- The box of the one-gate circuit: at most 414 parts, the three positions with at most one piece
on, and their loops. -/
theorem oneGate_box : ∃ (H : Type) (_ : PlatesOnRods.Listed H) (F : List (Rule (Fin 2 ⊕ H))),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 414 ∧
      (PlatesOnRods.box F).Same (fun x => (x 0 && x 1) = false) ∧ (PlatesOnRods.box F).Single ∧
      Keeps (PlatesOnRods.box F) (fun x => (x 0 && x 1) = false) := by
  obtain ⟨H, l, F, -, -, parts, -, -, same, single, keep⟩ := circuit_all oneGate
  have e : oneGate.Accepts = fun x => (x 0 && x 1) = false :=
    funext fun x => propext (oneGate_accepts x)
  rw [e] at same keep
  exact ⟨H, l, F, Nat.le_trans parts (by omega), same, single, keep⟩

instance : UniversalPuzzle.Listed (Fin 2) := ⟨UniversalPuzzle.fins 2, UniversalPuzzle.fins_complete 2⟩

/-- Every two different pictures of two bits are joined by a move. The moves between `00` and `11`
and between `01` and `10` change both bits at once. -/
def allMoves : UniversalPuzzle.Puzzle (Fin 2 → Bool) := ⟨fun p q => p ≠ q, fun _ h => h rfl⟩

/-- Two gates. The second one is always on. -/
def alwaysOn : UniversalPuzzle.Gates (UniversalPuzzle.Input (Fin 2) Empty) 2 :=
  .add (.add .none (.inl (.inl (false, 0))) (.inl (.inl (false, 0)))) (.inl (.inl (false, 0)))
    (.inr 0)

theorem alwaysOn_says (x y : Fin 2 → Bool) :
    UniversalPuzzle.Says alwaysOn (.inr 1) (fun e => e.elim) x y := by
  show (!(x 0 && !(x 0 && x 0))) = true
  cases x 0 <;> rfl

/-- The box of the puzzle on pictures: at most 205 parts, exactly the solutions and the loops of
the complete graph on the four pictures. -/
theorem allMoves_box : ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
    (read : (K → Bool) → (Fin 2 → Bool)) (lo hi : Place),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 205 ∧ (PlatesOnRods.box F).Made lo hi ∧
      Plays (PlatesOnRods.box F) read allMoves := by
  obtain ⟨K, l, F, read, lo, hi, parts, made, plays⟩ :=
    pictures_all (Z := allMoves) (pos := id) (fun _ _ h => Ne.symm h) (fun p => ⟨p, rfl⟩)
      (fun _ _ h => h) alwaysOn (.inr 1) fun x y ne => ⟨fun _ => .inr ne, fun _ => alwaysOn_says x y⟩
  have s : UniversalPuzzle.size (Fin 2) = 2 := UniversalPuzzle.fins_length 2
  rw [s] at parts
  exact ⟨K, l, F, read, lo, hi, parts, made, plays⟩

/-- The same puzzle through `puzzle_all`: at most 325 parts. -/
theorem allMoves_box' : ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
    (read : (K → Bool) → (Fin 2 → Bool)) (lo hi : Place),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 325 ∧ (PlatesOnRods.box F).Made lo hi ∧
      Plays (PlatesOnRods.box F) read allMoves := by
  obtain ⟨K, l, F, read, lo, hi, parts, made, plays⟩ :=
    puzzle_all (Z := allMoves) (fun _ _ h => Ne.symm h) (fun _ => false) id (fun _ _ h => h)
      alwaysOn (.inr 1) (.inr 1) (.inr 1)
      (fun x y => ⟨fun _ => ⟨x, rfl⟩, fun _ => alwaysOn_says x y⟩)
      (fun x y => ⟨fun _ => ⟨y, rfl⟩, fun _ => alwaysOn_says x y⟩)
      (fun p q ne => ⟨fun _ => ne, fun _ => alwaysOn_says p q⟩)
  have s : UniversalPuzzle.size (Fin 2) = 2 := UniversalPuzzle.fins_length 2
  rw [s] at parts
  exact ⟨K, l, F, read, lo, hi, parts, made, plays⟩
end CompactAll
#print axioms CompactAll.oneGate_box
#print axioms CompactAll.allMoves_box
#print axioms CompactAll.allMoves_box'

