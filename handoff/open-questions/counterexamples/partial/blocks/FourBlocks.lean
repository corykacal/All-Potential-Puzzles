-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Blockers and rods replace the word "not", and a latch never helps a puzzle whose moves can be undone.

Prepend `UniversalPuzzle.lean`.

A machine has plates with two places, in and out. A rule names some plates and says that at least one of
them is in the place that it names. So a rule may ask that a plate is out. Here such rules are replaced by
two simple blocks. A blocker keeps two plates from being in together. A rod asks that at least one of its
plates is in. Every plate `a` gets a helper plate that may only be in while `a` is out. Plate and helper may
both be out. A rod uses the helper of `a` where the rule asked that `a` is out.

What is proved:

* `helpers_same`. The new machine plays exactly as the old one, with the same number of changes of the
  reading between any two hidden states. This holds for every law that only looks at the old plates, so
  also for the rule of a latch. The only condition is that no rule names one plate both in and out. Such a
  rule is always true and can be dropped.
* `condition_needed`. Without this condition the new machine can get stuck. One plate and the empty rule
  "the plate is in or out" is an example.
* `law_useless`. Suppose that a law forbids some steps, but never both directions of the same step. A latch
  is such a law. If the machine with this law plays a puzzle whose moves can all be undone, then it plays the
  same puzzle without the law.

This file is about logic only.
-/

namespace FourBlocks
open UniversalPuzzle

variable {I P S : Type}

/-- A walk from one state to the next. The number counts how often the reading changes. -/
inductive Run (step : S → S → Prop) (read : S → P) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b → Run step read a (k + 1) c

theorem Run.trans {step : S → S → Prop} {read : S → P} {a b c : S} {k l : Nat}
    (p : Run step read a k b) (q : Run step read b l c) : Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- A legal step moves one piece and obeys the law. -/
def Moves (law : (I → Bool) → (I → Bool) → Prop) (L : (I → Bool) → Prop) (s t : I → Bool) : Prop :=
  L s ∧ L t ∧ OneMove s t ∧ law s t

/-! ### Helpers -/

/-- The plates of the old machine inside the new one. -/
def base (s : I ⊕ I → Bool) : I → Bool := fun i => s (.inl i)

/-- The plate that stands for a literal: the plate itself, or its helper. -/
def stand (l : I × Bool) : I ⊕ I := if l.2 then .inl l.1 else .inr l.1

/-- The legal states with blockers and rods. -/
def Built (F : List (Rule I)) (s : I ⊕ I → Bool) : Prop :=
  (∀ i, ¬ (s (.inl i) = true ∧ s (.inr i) = true)) ∧ ∀ c, c ∈ F → ∃ l, l ∈ c ∧ s (stand l) = true

/-- No rule names one plate both in and out. -/
def Clean (F : List (Rule I)) : Prop := ∀ c, c ∈ F → ∀ i, ¬ ((i, true) ∈ c ∧ (i, false) ∈ c)

/-- The state in which every helper is the opposite of its plate. -/
def full (x : I → Bool) : I ⊕ I → Bool
  | .inl i => x i
  | .inr i => !x i

/-- A step of a helper is free. A step of an old plate obeys the law. -/
def lawOn (law : (I → Bool) → (I → Bool) → Prop) (s t : I ⊕ I → Bool) : Prop :=
  base s = base t ∨ law (base s) (base t)

variable {F : List (Rule I)} {law : (I → Bool) → (I → Bool) → Prop} {read : (I → Bool) → P}

theorem built_base {s : I ⊕ I → Bool} (h : Built F s) : Meets F (base s) := by
  intro c hc
  obtain ⟨⟨i, b⟩, hl, e⟩ := h.2 c hc
  refine ⟨(i, b), hl, ?_⟩
  cases b with
  | true => exact e
  | false =>
    show s (.inl i) = false
    cases h' : s (.inl i) with
    | false => rfl
    | true => exact absurd ⟨h', e⟩ (h.1 i)

/-- Turning on more helpers never breaks a rod. -/
theorem built_more {s t : I ⊕ I → Bool} (h : Built F s) (e : base t = base s)
    (more : ∀ i, s (.inr i) = true → t (.inr i) = true)
    (block : ∀ i, ¬ (t (.inl i) = true ∧ t (.inr i) = true)) : Built F t := by
  refine ⟨block, fun c hc => ?_⟩
  obtain ⟨⟨i, b⟩, hl, on⟩ := h.2 c hc
  refine ⟨(i, b), hl, ?_⟩
  cases b with
  | true => exact (congrFun e i).trans on
  | false => exact more i on

theorem full_built {x : I → Bool} (h : Meets F x) : Built F (full x) := by
  refine ⟨fun i => by show ¬ (x i = true ∧ (!x i) = true); cases x i <;> simp, fun c hc => ?_⟩
  obtain ⟨⟨i, b⟩, hl, on⟩ := h c hc
  refine ⟨(i, b), hl, ?_⟩
  have on : x i = b := on
  cases b with
  | true => exact on
  | false => show (!x i) = true; rw [on]; rfl

open Classical in
/-- The helpers in the list are set right, the others are as in `s`. -/
noncomputable def part (s : I ⊕ I → Bool) (l : List I) : I ⊕ I → Bool
  | .inl i => s (.inl i)
  | .inr i => if i ∈ l then !s (.inl i) else s (.inr i)

open Classical in
theorem part_built {s : I ⊕ I → Bool} (h : Built F s) (l : List I) : Built F (part s l) := by
  refine built_more h rfl (fun i on => ?_) fun i => ?_
  · show (if i ∈ l then _ else _) = true
    split
    · have := h.1 i
      revert this; rw [on]; cases s (.inl i) <;> simp
    · exact on
  · show ¬ (s (.inl i) = true ∧ (if i ∈ l then _ else _) = true)
    split
    · cases s (.inl i) <;> simp
    · exact h.1 i

/-- From every state the helpers can be set right, and back again. -/
theorem settle [Listed I] {s : I ⊕ I → Bool} (h : Built F s) :
    Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) s 0 (full (base s)) ∧
    Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) (full (base s)) 0 s := by
  have walk : ∀ l : List I,
      Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) s 0 (part s l) ∧
      Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) (part s l) 0 s := by
    intro l
    induction l with
    | nil =>
      have e : part s [] = s := by
        funext i
        cases i <;> simp [part]
      rw [e]
      exact ⟨.stay, .stay⟩
    | cons a l ih =>
      by_cases same : part s (a :: l) (.inr a) = part s l (.inr a)
      · have e : part s (a :: l) = part s l := by
          funext i
          cases i with
          | inl i => rfl
          | inr i =>
            by_cases ia : i = a
            · rw [ia]; exact same
            · simp [part, ia]
        rw [e]
        exact ih
      · have rest : ∀ j, j ≠ .inr a → part s (a :: l) j = part s l j := by
          intro j hj
          cases j with
          | inl i => rfl
          | inr i =>
            have ia : i ≠ a := fun e => hj (by rw [e])
            simp [part, ia]
        have go : OneMove (part s l) (part s (a :: l)) := ⟨_, same, rest⟩
        exact ⟨.still ih.1 ⟨part_built h l, part_built h _, go, Or.inl rfl⟩ rfl,
          (Run.still .stay ⟨part_built h _, part_built h l, go.symm, Or.inl rfl⟩ rfl).trans ih.2⟩
  have e : part s Listed.all = full (base s) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simp [part, full, base, Listed.complete i]
  have := walk Listed.all
  rw [e] at this
  exact this

/-- One step of the old machine. First the helper of the moving plate goes out, and then the plate moves. -/
theorem lift_step [Listed I] (clean : Clean F) {x y : I → Bool} (h : Moves law (Meets F) x y) :
    ∃ u v, Built F u ∧ Built F v ∧ base u = x ∧ base v = y ∧
      Moves (lawOn law) (Built F) u v := by
  obtain ⟨hx, hy, ⟨a, diff, rest⟩, ok⟩ := h
  open Classical in
  let off : (I → Bool) → I ⊕ I → Bool := fun z j => match j with
    | .inl i => z i
    | .inr i => if i = a then false else !x i
  have good : ∀ z : I → Bool, (∀ i, i ≠ a → z i = x i) → Built F (off z) := by
    intro z hz
    constructor
    · intro i
      show ¬ (z i = true ∧ (if i = a then false else !x i) = true)
      by_cases ia : i = a
      · simp [ia]
      · rw [if_neg ia, hz i ia]; cases x i <;> simp
    · intro c hc
      -- Some literal of the rule is true and does not name the moving plate.
      have other : ∃ l, l ∈ c ∧ l.1 ≠ a ∧ x l.1 = l.2 := by
        obtain ⟨⟨i, b⟩, hl, e⟩ := hx c hc
        obtain ⟨⟨j, d⟩, hm, f⟩ := hy c hc
        have e : x i = b := e
        have f : y j = d := f
        by_cases ia : i = a
        · by_cases ja : j = a
          · subst ia; subst ja
            refine absurd (clean c hc j) fun no => no ?_
            revert diff; rw [e, f]
            cases b <;> cases d <;> intro diff
            · exact absurd rfl diff
            · exact ⟨hm, hl⟩
            · exact ⟨hl, hm⟩
            · exact absurd rfl diff
          · exact ⟨(j, d), hm, ja, (rest j ja).symm.trans f⟩
        · exact ⟨(i, b), hl, ia, e⟩
      obtain ⟨⟨i, b⟩, hl, ia, e⟩ := other
      refine ⟨(i, b), hl, ?_⟩
      have e : x i = b := e
      have ia : i ≠ a := ia
      cases b with
      | true => exact (hz i ia).trans e
      | false => show (if i = a then false else !x i) = true; rw [if_neg ia, e]; rfl
  refine ⟨off x, off y, good x fun _ _ => rfl, good y rest, rfl, rfl,
    good x fun _ _ => rfl, good y rest, ⟨.inl a, diff, ?_⟩, Or.inr ok⟩
  intro j hj
  cases j with
  | inl i => exact rest i fun e => hj (by rw [e])
  | inr i => rfl

/-- **Helpers, blockers and rods play exactly like the rules with the word "not".** -/
theorem helpers_same [Listed I] (clean : Clean F) {k : Nat} {s t : I ⊕ I → Bool}
    (hs : Built F s) (ht : Built F t) :
    Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) s k t ↔
      Run (Moves law (Meets F)) read (base s) k (base t) := by
  constructor
  · intro p
    have all : ∀ {k t}, Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) s k t →
        Run (Moves law (Meets F)) read (base s) k (base t) := by
      intro k t p
      have one : ∀ {b c}, Moves (lawOn law) (Built F) b c →
          base c = base b ∨ Moves law (Meets F) (base b) (base c) := by
        intro b c ⟨hb, hc, ⟨j, diff, rest⟩, ok⟩
        by_cases e : base c = base b
        · exact Or.inl e
        · refine Or.inr ⟨built_base hb, built_base hc, ?_, ok.resolve_left fun h => e h.symm⟩
          cases j with
          | inl i => exact ⟨i, diff, fun i' h => rest _ fun e => h (Sum.inl.inj e)⟩
          | inr i => exact absurd (funext fun i' => rest (.inl i') (by simp)) e
      induction p with
      | stay => exact .stay
      | still _ m e ih =>
        rcases one m with h | h
        · rw [h]; exact ih
        · exact .still ih h e
      | turn _ m e ih =>
        rcases one m with h | h
        · exact absurd (congrArg read h) e
        · exact .turn ih h e
    exact all p
  · intro p
    have all : ∀ {k y}, Run (Moves law (Meets F)) read (base s) k y → ∀ t, Built F t → base t = y →
        Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) s k t := by
      intro k y p
      have hop : ∀ {u v : I ⊕ I → Bool}, Built F u → Built F v → base u = base v →
          Run (Moves (lawOn law) (Built F)) (fun s => read (base s)) u 0 v := by
        intro u v hu hv e
        have a := (settle (law := law) (read := read) hu).1
        rw [e] at a
        exact a.trans (settle (law := law) (read := read) hv).2
      induction p with
      | stay => intro t ht e; exact hop hs ht e.symm
      | still _ m e ih =>
        intro t ht et
        obtain ⟨u, v, hu, hv, eu, ev, go⟩ := lift_step clean m
        exact (Run.still (ih u hu eu) go (by show read (base v) = read (base u); rw [eu, ev]; exact e)).trans
          (hop hv ht (ev.trans et.symm))
      | turn _ m e ih =>
        intro t ht et
        obtain ⟨u, v, hu, hv, eu, ev, go⟩ := lift_step clean m
        exact (Run.turn (ih u hu eu) go (by show read (base v) ≠ read (base u); rw [eu, ev]; exact e)).trans
          (hop hv ht (ev.trans et.symm))
    exact all p t ht rfl

/-- **The condition is needed.** The rule "the plate is in or out" says nothing, and the plate moves freely.
With a helper and a rod it is stuck. -/
theorem condition_needed :
    let F : List (Rule Unit) := [[((), true), ((), false)]]
    OneMove (fun _ : Unit => true) (fun _ => false) ∧ (∀ x, Meets F x) ∧
      ∀ s t, Built F s → Built F t → ¬ OneMove s t := by
  refine ⟨⟨(), by simp, fun j h => absurd rfl h⟩, fun x c hc => ?_, fun s t hs ht ⟨j, diff, rest⟩ => ?_⟩
  · rw [List.mem_singleton.1 hc]
    cases h : x () with
    | true => exact ⟨((), true), by simp, h⟩
    | false => exact ⟨((), false), by simp, h⟩
  · have key : ∀ s : Unit ⊕ Unit → Bool, Built [[((), true), ((), false)]] s →
        s (.inr ()) = !s (.inl ()) := by
      intro s h
      have a := h.1 ()
      obtain ⟨l, hl, on⟩ := h.2 _ (List.mem_singleton.2 rfl)
      have : s (.inl ()) = true ∨ s (.inr ()) = true := by
        simp at hl
        rcases hl with e | e <;> subst e
        · exact Or.inl on
        · exact Or.inr on
      revert a this
      cases s (.inl ()) <;> cases s (.inr ()) <;> simp
    have a := key s hs
    have b := key t ht
    cases j with
    | inl u =>
      have r := rest (.inr ()) (by simp)
      rw [a, b] at r
      exact diff (by revert r; cases s (.inl u) <;> cases t (.inl u) <;> simp)
    | inr u =>
      have r := rest (.inl ()) (by simp)
      have : t (.inr u) = s (.inr u) := by
        show t (.inr ()) = s (.inr ())
        rw [a, b, r]
      exact diff this

/-! ### A latch does not help when every move can be undone -/

/-- **A law that never forbids both directions of a step is of no use for a puzzle whose moves can all be
undone.** -/
theorem law_useless {L : (I → Bool) → Prop} {Z : Puzzle P} (undo : Z.Undoable)
    (half : ∀ s t, OneMove s t → law s t ∨ law t s)
    (plays : ∀ k s t, L s → L t →
      (Run (Moves law L) read s k t ↔ Z.Route (read s) k (read t))) :
    ∀ k s t, L s → L t →
      (Run (Moves (fun _ _ => True) L) read s k t ↔ Z.Route (read s) k (read t)) := by
  have one : ∀ {s t}, Moves law L s t → read t ≠ read s → Z.move (read s) (read t) := by
    intro s t m e
    have r := (plays 1 s t m.1 m.2.1).1 (.turn .stay m e)
    cases r with
    | move r h =>
      cases r with
      | stay => exact h
  intro k s t hs ht
  constructor
  · intro p
    clear ht
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | turn _ m e ih =>
      refine .move ih ?_
      rcases half _ _ m.2.2.1 with h | h
      · exact one ⟨m.1, m.2.1, m.2.2.1, h⟩ e
      · exact undo _ _ (one ⟨m.2.1, m.1, m.2.2.1.symm, h⟩ (Ne.symm e))
  · intro r
    have p := (plays k s t hs ht).2 r
    clear r ht
    induction p with
    | stay => exact .stay
    | still _ m e ih => exact .still ih ⟨m.1, m.2.1, m.2.2.1, trivial⟩ e
    | turn _ m e ih => exact .turn ih ⟨m.1, m.2.1, m.2.2.1, trivial⟩ e

end FourBlocks

#print axioms FourBlocks.helpers_same
#print axioms FourBlocks.condition_needed
#print axioms FourBlocks.law_useless
