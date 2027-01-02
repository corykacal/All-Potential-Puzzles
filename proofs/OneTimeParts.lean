/-!
What parts can do that go in once and never come out.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.

There are two ways to make a move one-way. A drop is a part that goes in once and never comes out
again, like a pin that falls. A latch can be used again. This file says which puzzles need which.

What is proved:

* `three_kinds`. Every finite puzzle is of exactly one of three kinds. If all moves are reversible, a
  box without any one-way part is enough. If some move is one-way but no one-way move lies on a closed
  solution, drops are enough, and the fewest drops are the most one-way moves in one solution. If a
  one-way move lies on a closed solution, no number of drops is enough, and one latch is.
* `drops_iff`. A box with d drops is the puzzle exactly when no solution has more than d one-way moves.
* `floors_iff`. This is the case exactly when the positions can be put on the floors 0 to d of a house
  such that reversible moves stay on their floor and one-way moves are trapdoors to lower floors.
* `dominoes`, `dominoes_again`, `breaking_seal` and `trapdoor`. A row of n dominoes needs n drops. If
  the row can be put up again, it needs a latch. A breaking seal and a trapdoor are treated as well.
* `solitaire_most` and `english_board`. Peg solitaire on the English board needs exactly 31 drops.

What was known. In the gizmo framework of Chung, Demaine and others, Gadgets and gizmos (2026,
https://arxiv.org/abs/2612.10147), gadgets that can be used a bounded number of times are a class of
their own. That is about gadgets in unlimited number.

What is not covered. That a drop stays in is a house rule here. Nothing is said about its shape.
-/

namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I V H D : Type} {d : Nat}

/-! ### One-time parts -/

/-- A machine with one-time parts. `gone i s` says that part `i` has been used up in the state `s`.
A used part stays used. Every step can be taken back, or it uses up a part. Nothing else is
asked. The states may be anything. -/
structure Uses (step : S → S → Prop) (gone : D → S → Bool) : Prop where
  stays : ∀ {a b}, step a b → ∀ i, gone i a = true → gone i b = true
  pays : ∀ {a b}, step a b → step b a ∨ ∃ i, gone i a = false ∧ gone i b = true

/-- A walk. The number counts the steps that can't be taken back. -/
inductive Final (step : S → S → Prop) (a : S) : Nat → S → Prop
  | stay : Final step a 0 a
  | free {m b c} : Final step a m b → step b c → step c b → Final step a m c
  | final {m b c} : Final step a m b → step b c → ¬ step c b → Final step a (m + 1) c

/-- The number of used parts. -/
def used (gone : Fin d → S → Bool) (s : S) : Nat := (fins d).countP fun i => gone i s

theorem used_le (gone : Fin d → S → Bool) (s : S) : used gone s ≤ d := by
  have h := List.countP_le_length (fun i => gone i s) (l := fins d)
  rwa [fins_length] at h

theorem used_mono {gone : Fin d → S → Bool} {a b : S}
    (h : ∀ i, gone i a = true → gone i b = true) : used gone a ≤ used gone b :=
  List.countP_mono_left fun i _ => h i

theorem count_less {p q : I → Bool} (h : ∀ i, p i = true → q i = true) {i : I}
    (off : p i = false) (on : q i = true) : ∀ l : List I, i ∈ l → l.countP p < l.countP q
  | [], m => absurd m (List.not_mem_nil _)
  | j :: l, m => by
    have le : l.countP p ≤ l.countP q := List.countP_mono_left fun i _ => h i
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 m with e | m
    · rw [← e, off, on]
      simp only [if_true, Bool.false_eq_true, if_false]
      omega
    · have lt := count_less h off on l m
      by_cases pj : p j = true
      · rw [if_pos pj, if_pos (h j pj)]
        omega
      · rw [if_neg pj]
        omega

theorem used_less {gone : Fin d → S → Bool} {a b : S}
    (h : ∀ i, gone i a = true → gone i b = true) (new : ∃ i, gone i a = false ∧ gone i b = true) :
    used gone a < used gone b :=
  let ⟨i, off, on⟩ := new
  count_less h off on _ (fins_complete d i)

/-- **With `d` one-time parts at most `d` steps of a walk can't be taken back.** -/
theorem few_final {step : S → S → Prop} {gone : Fin d → S → Bool} (h : Uses step gone) {a b : S}
    {m : Nat} (p : Final step a m b) : m + used gone a ≤ used gone b := by
  induction p with
  | stay => omega
  | free _ s _ ih => exact Nat.le_trans ih (used_mono (h.stays s))
  | final _ s no ih =>
    have := used_less (h.stays s) ((h.pays s).resolve_left no)
    omega

/-- **A play can be played backwards, or it has used up a part.** -/
theorem back_or_pay {step : S → S → Prop} {gone : D → S → Bool} (h : Uses step gone)
    {read : S → P} {a b : S} {k : Nat} (p : Run step read a k b) :
    (∀ i, gone i a = true → gone i b = true) ∧
      (Run step read b k a ∨ ∃ i, gone i a = false ∧ gone i b = true) := by
  have one : ∀ {b c}, (∀ i, gone i a = true → gone i b = true) → step b c →
      (∀ i, gone i a = true → gone i c = true) ∧ ((∃ i, gone i a = false ∧ gone i b = true) →
        ∃ i, gone i a = false ∧ gone i c = true) := fun keep s =>
    ⟨fun i x => h.stays s i (keep i x), fun ⟨i, x, y⟩ => ⟨i, x, h.stays s i y⟩⟩
  have fresh : ∀ {b c}, (∀ i, gone i a = true → gone i b = true) →
      (∃ i, gone i b = false ∧ gone i c = true) → ∃ i, gone i a = false ∧ gone i c = true := by
    intro b c keep ⟨i, x, y⟩
    refine ⟨i, ?_, y⟩
    cases e : gone i a with
    | false => rfl
    | true => exact absurd (keep i e) (by rw [x]; simp)
  induction p with
  | stay => exact ⟨fun _ x => x, Or.inl .stay⟩
  | still _ s e ih =>
    refine ⟨(one ih.1 s).1, ?_⟩
    rcases h.pays s with r | r
    · rcases ih.2 with back | paid
      · left
        have q := (Run.one r e.symm).trans back
        rwa [Nat.zero_add] at q
      · exact Or.inr ((one ih.1 s).2 paid)
    · exact Or.inr (fresh ih.1 r)
  | turn _ s e ih =>
    refine ⟨(one ih.1 s).1, ?_⟩
    rcases h.pays s with r | r
    · rcases ih.2 with back | paid
      · left
        have q := (Run.turn .stay r fun c => e c.symm).trans back
        rwa [Nat.zero_add, Nat.add_comm] at q
      · exact Or.inr ((one ih.1 s).2 paid)
    · exact Or.inr (fresh ih.1 r)

/-! ### What it means that a machine is a puzzle -/

/-- **The machine is the puzzle `Z`.** `full` picks out the states that the player can meet. Among
them are the states in `ready`. The machine shows every position in a ready state. Take any full
state and any ready state. There is a play from the first to the second that changes the shown
position exactly `k` times exactly when the puzzle has a solution with `k` moves. -/
structure Is (step : S → S → Prop) (read : S → P) (full ready : S → Prop) (Z : Puzzle P) :
    Prop where
  fits : ∀ a, ready a → full a
  shows : ∀ p, ∃ a, ready a ∧ read a = p
  same : ∀ k a b, full a → ready b → (Run step read a k b ↔ Z.Route (read a) k (read b))

/-- Every full state can be made ready, and the shown position stays. So a state that is not ready
is no dead end. -/
theorem Is.readies {step : S → S → Prop} {read : S → P} {full ready : S → Prop} {Z : Puzzle P}
    (h : Is step read full ready Z) {a : S} (ha : full a) :
    ∃ b, ready b ∧ read b = read a ∧ Run step read a 0 b := by
  obtain ⟨b, hb, e⟩ := h.shows (read a)
  exact ⟨b, hb, e, (h.same 0 a b ha hb).2 (e ▸ .stay)⟩

/-- No solution has more than `d` one-way moves. A one-way move is a move that the puzzle can't take
back. -/
def AtMost (d : Nat) (Z : Puzzle P) : Prop := ∀ p m q, Final Z.move p m q → m ≤ d

/-- Some one-way move lies on a closed solution. The puzzle can go one way and come back to the same
place by another way. -/
def Returns (Z : Puzzle P) : Prop := ∃ p q k, Z.move p q ∧ ¬ Z.move q p ∧ Z.Route q k p

theorem route_one' {Z : Puzzle P} {p q : P} (r : Z.Route p 1 q) : Z.move p q := by
  cases r with
  | move r m =>
    cases r
    exact m

section limits

variable {step : S → S → Prop} {read : S → P} {full ready : S → Prop} {Z : Puzzle P}

/-- **Each one-way move of a solution needs a one-time part of its own.** The machine may have any
states and any steps. -/
theorem drops_needed {gone : Fin d → S → Bool} (h : Uses step gone)
    (same : Is step read full ready Z) : AtMost d Z := by
  intro p m q r
  obtain ⟨a, ha, ea⟩ := same.shows p
  have main : ∀ {m q}, Final Z.move p m q →
      ∃ b, ready b ∧ read b = q ∧ m + used gone a ≤ used gone b := by
    intro m q r
    induction r with
    | stay => exact ⟨a, ha, ea, by omega⟩
    | free _ s _ ih =>
      obtain ⟨b, hb, eb, le⟩ := ih
      obtain ⟨c, hc, ec⟩ := same.shows _
      have go := (same.same 1 b c (same.fits b hb) hc).2 (by rw [eb, ec]; exact .move .stay s)
      exact ⟨c, hc, ec, Nat.le_trans le (used_mono (back_or_pay h go).1)⟩
    | final _ s no ih =>
      obtain ⟨b, hb, eb, le⟩ := ih
      obtain ⟨c, hc, ec⟩ := same.shows _
      have go := (same.same 1 b c (same.fits b hb) hc).2 (by rw [eb, ec]; exact .move .stay s)
      obtain ⟨keep, back | paid⟩ := back_or_pay h go
      · have r := (same.same 1 c b (same.fits c hc) hb).1 back
        rw [eb, ec] at r
        exact absurd (route_one' r) no
      · have := used_less keep paid
        exact ⟨c, hc, ec, by omega⟩
  obtain ⟨b, _, _, le⟩ := main r
  have := used_le gone b
  omega

/-- **No number of one-time parts helps when the puzzle returns.** The supply may even be without
end. In a machine with one-time parts that is the puzzle `Z`, no one-way move of `Z` lies on a closed
solution. -/
theorem no_return {gone : D → S → Bool} (h : Uses step gone) (same : Is step read full ready Z) :
    ¬ Returns Z := by
  intro ⟨p, q, k, go, no, back⟩
  obtain ⟨a, ha, rfl⟩ := same.shows p
  obtain ⟨b, hb, rfl⟩ := same.shows q
  have there := (same.same 1 a b (same.fits a ha) hb).2 (.move .stay go)
  have home := (same.same k b a (same.fits b hb) ha).2 back
  rcases (back_or_pay h there).2 with r | ⟨i, off, on⟩
  · exact no (route_one' ((same.same 1 b a (same.fits b hb) ha).1 r))
  · have := (back_or_pay h home).1 i on
    rw [off] at this
    exact Bool.noConfusion this

end limits

end OneTimeParts

#print axioms OneTimeParts.few_final
#print axioms OneTimeParts.drops_needed
#print axioms OneTimeParts.no_return


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I V H D : Type} {d : Nat}

/-! ### The weakest reading -/

/-- A play from `a` that shows the positions in the list, the latest one first. The start is not in
the list. -/
inductive Shows (step : S → S → Prop) (read : S → P) (a : S) : List P → S → Prop
  | stay : Shows step read a [] a
  | still {l b c} : Shows step read a l b → step b c → read c = read b → Shows step read a l c
  | turn {l b c} : Shows step read a l b → step b c → read c ≠ read b →
      Shows step read a (read c :: l) c

/-- A solution as the list of its positions, the latest one first. The start is not in the list. -/
inductive Tells (Z : Puzzle P) (p : P) : List P → P → Prop
  | stay : Tells Z p [] p
  | move {l q r} : Tells Z p l q → Z.move q r → Tells Z p (r :: l) r

/-- The last position of a list. -/
def tip (p : P) : List P → P
  | [] => p
  | q :: _ => q

theorem Shows.tip {step : S → S → Prop} {read : S → P} {a b : S} {l : List P}
    (h : Shows step read a l b) : tip (read a) l = read b := by
  induction h with
  | stay => rfl
  | still _ _ e ih => exact ih.trans e.symm
  | turn => rfl

theorem Tells.tip {Z : Puzzle P} {p q : P} {l : List P} (h : Tells Z p l q) : tip p l = q := by
  cases h <;> rfl

/-- The machine shows all solutions that start at its position, and nothing else. It may jam. A
state may be a dead end, and a solution may need the right hidden steps from the start on. -/
def Tracks (step : S → S → Prop) (read : S → P) (a : S) (Z : Puzzle P) : Prop :=
  ∀ l, (∃ b, Shows step read a l b) ↔ ∃ q, Tells Z (read a) l q

/-- **Even a machine that may jam needs a one-time part for each one-way move.** -/
theorem drops_needed_weak {step : S → S → Prop} {read : S → P} {gone : Fin d → S → Bool}
    (h : Uses step gone) {a : S} {Z : Puzzle P} (same : Tracks step read a Z) {m : Nat} {q : P}
    (r : Final Z.move (read a) m q) : m ≤ d := by
  -- Write down the positions of the solution.
  have list : ∀ {m q}, Final Z.move (read a) m q → ∃ l, Tells Z (read a) l q ∧
      ∀ b, Shows step read a l b → m + used gone a ≤ used gone b := by
    intro m q r
    induction r with
    | stay =>
      refine ⟨[], .stay, fun b hb => ?_⟩
      have keep : ∀ {l b}, Shows step read a l b → used gone a ≤ used gone b := by
        intro l b hb
        induction hb with
        | stay => exact Nat.le_refl _
        | still _ s _ ih => exact Nat.le_trans ih (used_mono (h.stays s))
        | turn _ s _ ih => exact Nat.le_trans ih (used_mono (h.stays s))
      have := keep hb
      omega
    | @free m q r t s back ih =>
      obtain ⟨l, tl, le⟩ := ih
      refine ⟨r :: l, .move tl s, ?_⟩
      have main : ∀ {l' b}, Shows step read a l' b → l' = r :: l →
          m + used gone a ≤ used gone b := by
        intro l' b hb
        induction hb with
        | stay => intro e; exact absurd e (by simp)
        | still _ s _ ih => intro e; exact Nat.le_trans (ih e) (used_mono (h.stays s))
        | turn p s _ _ =>
          intro e
          obtain ⟨_, e⟩ := List.cons.inj e
          exact Nat.le_trans (le _ (e ▸ p)) (used_mono (h.stays s))
      exact fun b hb => main hb rfl
    | @final m q r t s no ih =>
      obtain ⟨l, tl, le⟩ := ih
      refine ⟨r :: l, .move tl s, ?_⟩
      have main : ∀ {l' b}, Shows step read a l' b → l' = r :: l →
          m + 1 + used gone a ≤ used gone b := by
        intro l' b hb
        induction hb with
        | stay => intro e; exact absurd e (by simp)
        | still _ s _ ih => intro e; exact Nat.le_trans (ih e) (used_mono (h.stays s))
        | @turn l' b c p s ne _ =>
          intro e
          obtain ⟨er, e⟩ := List.cons.inj e
          subst e
          have eb : q = read b := tl.tip.symm.trans p.tip
          rcases h.pays s with back | paid
          · -- The step can be taken back, so the machine shows a move that the puzzle lacks.
            obtain ⟨z, tz⟩ := (same _).1 ⟨b, .turn (.turn p s ne) back fun e => ne e.symm⟩
            cases tz with
            | move t1 m1 =>
              have e1 := t1.tip
              simp only [OneTimeParts.tip] at e1
              rw [← e1, er, ← eb] at m1
              exact absurd m1 no
          · have := used_less (h.stays s) paid
            have := le b p
            omega
      exact fun b hb => main hb rfl
  obtain ⟨l, tl, le⟩ := list r
  obtain ⟨b, hb⟩ := (same l).2 ⟨q, tl⟩
  have := le b hb
  have := used_le gone b
  omega

/-- The machine that uses up one part for each move. Its state is the position and the number of
moves that have been made. -/
def unroll (Z : Puzzle P) (a b : Nat × P) : Prop := b.1 = a.1 + 1 ∧ Z.move a.2 b.2

/-- **With a supply without end every puzzle can be shown.** This holds for the weakest reading, and
it is why the number of one-time parts has to be finite there. -/
theorem endless_supply (Z : Puzzle P) (p : P) :
    Uses (unroll Z) (fun (i : Nat) a => decide (i < a.1)) ∧
      Tracks (unroll Z) Prod.snd (0, p) Z := by
  constructor
  · constructor
    · intro a b s i on
      have on := of_decide_eq_true on
      exact decide_eq_true (by rw [s.1]; omega)
    · intro a b s
      exact Or.inr ⟨a.1, decide_eq_false (by omega), decide_eq_true (by rw [s.1]; omega)⟩
  · intro l
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b.2, ?_⟩
      induction hb with
      | stay => exact .stay
      | still _ s e _ => exact absurd (e ▸ s.2) (Z.changes _)
      | turn _ s _ ih => exact .move ih s.2
    · rintro ⟨q, hq⟩
      have main : ∀ {l q}, Tells Z p l q → ∃ n, Shows (unroll Z) Prod.snd (0, p) l (n, q) := by
        intro l q hq
        induction hq with
        | stay => exact ⟨0, .stay⟩
        | @move l q r _ m ih =>
          obtain ⟨n, hn⟩ := ih
          exact ⟨n + 1, Shows.turn (c := (n + 1, r)) hn ⟨rfl, m⟩
            fun e => Z.changes q (by have e : r = q := e; rwa [e] at m)⟩
      obtain ⟨n, hn⟩ := main hq
      exact ⟨_, hn⟩

/-! ### One-way moves and closed solutions -/

theorem Final.trans {step : S → S → Prop} {a b c : S} {m n : Nat} (p : Final step a m b)
    (q : Final step b n c) : Final step a (m + n) c := by
  induction q with
  | stay => exact p
  | free _ s r ih => exact .free ih s r
  | final _ s r ih => exact .final ih s r

theorem final_of_route {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ m, Final Z.move p m q := by
  induction r with
  | stay => exact ⟨0, .stay⟩
  | @move k q r _ s ih =>
    obtain ⟨m, h⟩ := ih
    by_cases back : Z.move r q
    · exact ⟨m, .free h s back⟩
    · exact ⟨m + 1, .final h s back⟩

theorem route_of_final {Z : Puzzle P} {p q : P} {m : Nat} (r : Final Z.move p m q) :
    ∃ k, Z.Route p k q := by
  induction r with
  | stay => exact ⟨0, .stay⟩
  | free _ s _ ih => exact let ⟨k, h⟩ := ih; ⟨k + 1, .move h s⟩
  | final _ s _ ih => exact let ⟨k, h⟩ := ih; ⟨k + 1, .move h s⟩

/-- Who returns can go round again and again. So the number of one-way moves has no bound. -/
theorem no_bound {Z : Puzzle P} (h : Returns Z) (d : Nat) : ¬ AtMost d Z := by
  intro most
  obtain ⟨p, q, k, go, no, back⟩ := h
  obtain ⟨m, r⟩ := final_of_route back
  have round : Final Z.move p (1 + m) p := (Final.final .stay go no).trans r
  have many : ∀ n, ∃ m, n ≤ m ∧ Final Z.move p m p := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, .stay⟩
    | succ n ih =>
      obtain ⟨l, le, t⟩ := ih
      exact ⟨l + (1 + m), by omega, t.trans round⟩
  obtain ⟨l, le, t⟩ := many (d + 1)
  have := most _ _ _ t
  omega

theorem few_names : ∀ (l m : List P), l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, one, sub => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (sub x (List.mem_cons_self _ _))
    obtain ⟨new, one⟩ := List.nodup_cons.1 one
    have := few_names l (s ++ t) one fun y hy => by
      have h := sub y (List.mem_cons_of_mem _ hy)
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append.2 (Or.inl h)
      · rcases List.mem_cons.1 h with e | h
        · exact absurd (e ▸ hy) new
        · exact List.mem_append.2 (Or.inr h)
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- **In a finite puzzle that never returns, a solution has fewer one-way moves than there are
positions.** -/
theorem bound_of_finite [Listed P] {Z : Puzzle P} (h : ¬ Returns Z) : AtMost (size P - 1) Z := by
  intro p m q r
  have main : ∀ {m q}, Final Z.move p m q → ∃ l : List P, l.length = m + 1 ∧ l.Nodup ∧
      ∀ x, x ∈ l → ∃ k, Z.Route x k q := by
    intro m q r
    induction r with
    | stay =>
      refine ⟨[p], rfl, by simp [List.Nodup], fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]
      exact ⟨0, .stay⟩
    | free _ s _ ih =>
      obtain ⟨l, len, one, all⟩ := ih
      exact ⟨l, len, one, fun x hx => let ⟨k, r⟩ := all x hx; ⟨k + 1, .move r s⟩⟩
    | @final m q r _ s no ih =>
      obtain ⟨l, len, one, all⟩ := ih
      have new : r ∉ l := fun hr => let ⟨k, back⟩ := all r hr; h ⟨q, r, k, s, no, back⟩
      refine ⟨r :: l, by rw [List.length_cons, len], List.nodup_cons.2 ⟨new, one⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with e | hx
      · rw [e]
        exact ⟨0, .stay⟩
      · exact let ⟨k, r⟩ := all x hx; ⟨k + 1, .move r s⟩
  obtain ⟨l, len, one, _⟩ := main r
  have := few_names l Listed.all one fun x _ => Listed.complete x
  show m ≤ (Listed.all : List P).length - 1
  omega

/-- A puzzle without one-way moves is a puzzle in which every move can be taken back. -/
theorem none_iff {Z : Puzzle P} : AtMost 0 Z ↔ Z.Undoable := by
  constructor
  · intro h p q m
    refine Classical.byContradiction fun no => ?_
    have := h _ _ _ (.final .stay m no)
    omega
  · intro h p m q r
    induction r with
    | stay => exact Nat.le_refl _
    | free _ _ _ ih => exact ih
    | final _ s no _ => exact absurd (h _ _ s) no

/-! ### Ranks -/

open Classical in
/-- The greatest number up to `d` with the property `Q`, or 0. -/
noncomputable def top (Q : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => if Q (m + 1) then m + 1 else top Q m

theorem top_le (Q : Nat → Prop) : ∀ d, top Q d ≤ d
  | 0 => Nat.le_refl _
  | m + 1 => by
    have := top_le Q m
    unfold top
    split <;> omega

theorem top_has {Q : Nat → Prop} (zero : Q 0) : ∀ d, Q (top Q d)
  | 0 => zero
  | m + 1 => by
    unfold top
    split
    · assumption
    · exact top_has zero m

theorem top_max {Q : Nat → Prop} : ∀ {d m : Nat}, m ≤ d → Q m → m ≤ top Q d
  | 0, m, le, _ => le
  | d + 1, m, le, h => by
    unfold top
    split
    · exact le
    · rename_i no
      have ne : m ≠ d + 1 := fun e => no (e ▸ h)
      exact top_max (by omega) h

/-- The rank of a position is the largest number of one-way moves in a solution that ends there. -/
noncomputable def rank (Z : Puzzle P) (d : Nat) (p : P) : Nat :=
  top (fun m => ∃ o, Final Z.move o m p) d

/-- The rank stays under moves that can be taken back, and it grows with every one-way move. This is
all that the machine needs. -/
structure Ranks (Z : Puzzle P) (d : Nat) (r : P → Nat) : Prop where
  small : ∀ p, r p ≤ d
  flat : ∀ {p q}, Z.move p q → Z.move q p → r p = r q
  climbs : ∀ {p q}, Z.move p q → ¬ Z.move q p → r p < r q

theorem ranks {Z : Puzzle P} (h : AtMost d Z) : Ranks Z d (rank Z d) := by
  have has : ∀ p, ∃ o, Final Z.move o (rank Z d p) p := fun p =>
    top_has (Q := fun m => ∃ o, Final Z.move o m p) ⟨p, .stay⟩ d
  have up : ∀ {p q}, Z.move p q → Z.move q p → rank Z d p ≤ rank Z d q := by
    intro p q go back
    obtain ⟨o, r⟩ := has p
    exact top_max (top_le _ _) ⟨o, .free r go back⟩
  refine ⟨fun p => top_le _ _, fun go back => Nat.le_antisymm (up go back) (up back go), ?_⟩
  intro p q go no
  obtain ⟨o, r⟩ := has p
  have t := Final.final r go no
  exact top_max (h _ _ _ t) ⟨o, t⟩

theorem Ranks.le {Z : Puzzle P} {r : P → Nat} (R : Ranks Z d r) {p q : P} (m : Z.move p q) :
    r p ≤ r q := by
  by_cases back : Z.move q p
  · exact Nat.le_of_eq (R.flat m back)
  · exact Nat.le_of_lt (R.climbs m back)

theorem Ranks.back {Z : Puzzle P} {r : P → Nat} (R : Ranks Z d r) {p q : P} (m : Z.move p q)
    (e : r p = r q) : Z.move q p :=
  Classical.byContradiction fun no => absurd (R.climbs m no) (by omega)

end OneTimeParts

#print axioms OneTimeParts.drops_needed_weak
#print axioms OneTimeParts.endless_supply
#print axioms OneTimeParts.no_bound
#print axioms OneTimeParts.bound_of_finite
#print axioms OneTimeParts.ranks


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I V H D : Type} {d : Nat}

/-! ### The machine -/

theorem top_zero (Q : Nat → Prop) : ∀ d, top Q d = 0 ∨ Q (top Q d)
  | 0 => Or.inl rfl
  | m + 1 => by
    unfold top
    split
    · exact Or.inr (by assumption)
    · exact top_zero Q m

/-- The level of a state is the number of the highest drop that is down, counted from 1. It is 0 as
long as all drops are up. The plate `.inl p` belongs to the position `p`, and `.inr i` is a drop. -/
noncomputable def level (s : P ⊕ Fin d → Bool) : Nat :=
  top (fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true) d

theorem le_level {s : P ⊕ Fin d → Bool} {i : Fin d} (h : s (.inr i) = true) :
    i.val + 1 ≤ level s := top_max i.isLt ⟨i, rfl, h⟩

theorem level_eq {s : P ⊕ Fin d → Bool} {n : Nat} (low : ∀ i, s (.inr i) = true → i.val + 1 ≤ n)
    (high : n = 0 ∨ ∃ i : Fin d, i.val + 1 = n ∧ s (.inr i) = true) : level s = n := by
  apply Nat.le_antisymm
  · rcases top_zero (fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true) d with h | ⟨i, e, h⟩
    · exact Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)
    · exact Nat.le_trans (Nat.le_of_eq e.symm) (low i h)
  · rcases high with h | ⟨i, e, h⟩
    · omega
    · exact e ▸ le_level h

theorem level_same {s t : P ⊕ Fin d → Bool} (h : ∀ i, t (.inr i) = s (.inr i)) :
    level t = level s := by
  unfold level
  have : (fun m => ∃ i : Fin d, i.val + 1 = m ∧ t (.inr i) = true) =
      fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true := by
    funext m
    simp only [h]
  rw [this]

/-- **The legal states.** -/
structure Legal (Z : Puzzle P) (r : P → Nat) (s : P ⊕ Fin d → Bool) : Prop where
  /-- Two plates are in together only if the puzzle has a move from the one with the lower rank to
  the other one. With equal ranks it has both moves. -/
  joined : ∀ p q, s (.inl p) = true → s (.inl q) = true → p ≠ q → r p ≤ r q → Z.move p q
  /-- Some plate is in whose rank is the level. -/
  here : ∃ p, s (.inl p) = true ∧ r p = level s

/-- The first entry of a list that passes a test, or `o`. -/
def pick (o : P) (f : P → Bool) : List P → P
  | [] => o
  | p :: l => bif f p then p else pick o f l

theorem pick_on {o : P} {f : P → Bool} : ∀ {l : List P}, (∃ p, p ∈ l ∧ f p = true) →
    f (pick o f l) = true
  | [], ⟨_, h, _⟩ => absurd h (List.not_mem_nil _)
  | q :: l, ⟨p, h, e⟩ => by
    unfold pick
    cases c : f q with
    | true => exact c
    | false =>
      refine pick_on ⟨p, (List.mem_cons.1 h).resolve_left fun h => ?_, e⟩
      rw [h, c] at e
      exact Bool.noConfusion e

theorem pick_same {o : P} {f g : P → Bool} (less : ∀ p, f p = true → g p = true) :
    ∀ {l : List P}, f (pick o g l) = true → pick o f l = pick o g l
  | [], _ => rfl
  | q :: l, h => by
    unfold pick at h ⊢
    cases c : g q with
    | true =>
      rw [c] at h
      have h : f q = true := h
      rw [h]
      rfl
    | false =>
      rw [c] at h
      have off : f q = false := by
        cases e : f q with
        | false => rfl
        | true => exact absurd (less q e) (by rw [c]; simp)
      rw [off]
      exact pick_same less h

/-- The plate `p` is in and its rank is the level. -/
noncomputable def live (r : P → Nat) (s : P ⊕ Fin d → Bool) (p : P) : Bool :=
  s (.inl p) && decide (r p = level s)

theorem live_iff {r : P → Nat} {s : P ⊕ Fin d → Bool} {p : P} :
    live r s p = true ↔ s (.inl p) = true ∧ r p = level s := by
  simp [live]

/-- **The position that the machine shows** is the first plate that is in and has the level as its
rank. -/
noncomputable def shown [Listed P] (o : P) (r : P → Nat) (s : P ⊕ Fin d → Bool) : P :=
  pick o (live r s) Listed.all

section machine

variable [Listed P] {o : P} {Z : Puzzle P} {r : P → Nat} {s t : P ⊕ Fin d → Bool} {p q : P}

theorem Legal.shown (h : Legal Z r s) :
    s (.inl (shown o r s)) = true ∧ r (OneTimeParts.shown o r s) = level s :=
  let ⟨p, hp⟩ := h.here
  live_iff.1 (pick_on ⟨p, Listed.complete p, live_iff.2 hp⟩)

/-- The drops in the list `pin` never come up again. -/
def Pins (pin : Fin d → V) (s t : V → Bool) : Prop := ∀ i, s (pin i) = true → t (pin i) = true

/-- A step of the machine. One plate moves, or one drop falls. -/
abbrev Turn (Z : Puzzle P) (r : P → Nat) : (P ⊕ Fin d → Bool) → (P ⊕ Fin d → Bool) → Prop :=
  Moves (Pins Sum.inr) (Legal Z r)

/-- **What one move of a plate or a drop shows.** Nothing new, or a move of the puzzle. The move goes
from the lower level to the higher one. On one level it can be made in both directions. -/
theorem shown_any (hs : Legal Z r s) (ht : Legal Z r t) (m : OneMove s t) :
    shown o r t = shown o r s ∨
      (level s ≤ level t → Z.move (shown o r s) (shown o r t)) ∧
      (level t ≤ level s → Z.move (shown o r t) (shown o r s)) := by
  obtain ⟨x, _, rest⟩ := m
  have a := hs.shown (o := o)
  have b := ht.shown (o := o)
  by_cases e : shown o r t = shown o r s
  · exact Or.inl e
  refine Or.inr ?_
  have both : (s (.inl (shown o r s)) = true ∧ s (.inl (shown o r t)) = true) ∨
      (t (.inl (shown o r s)) = true ∧ t (.inl (shown o r t)) = true) := by
    cases x with
    | inr i => exact Or.inl ⟨a.1, (rest _ (by simp)).symm.trans b.1⟩
    | inl v =>
      -- One of the two states has both plates in.
      cases sv : s (.inl v) with
      | true =>
        refine Or.inl ⟨a.1, ?_⟩
        by_cases c : shown o r t = v
        · rw [c, sv]
        · rw [← rest _ (by simpa using c)]
          exact b.1
      | false =>
        refine Or.inr ⟨?_, b.1⟩
        by_cases c : shown o r s = v
        · rw [c, sv] at a
          exact absurd a.1 (by simp)
        · rw [rest _ (by simpa using c)]
          exact a.1
  have go : ∀ {u : P ⊕ Fin d → Bool}, Legal Z r u → u (.inl (shown o r s)) = true →
      u (.inl (shown o r t)) = true →
      (level s ≤ level t → Z.move (shown o r s) (shown o r t)) ∧
      (level t ≤ level s → Z.move (shown o r t) (shown o r s)) := fun hu p q =>
    ⟨fun le => hu.joined _ _ p q (fun h => e h.symm) (by rw [a.2, b.2]; exact le),
      fun le => hu.joined _ _ q p e (by rw [a.2, b.2]; exact le)⟩
  exact both.elim (fun h => go hs h.1 h.2) fun h => go ht h.1 h.2

/-- **One step shows nothing new, or a move of the puzzle.** -/
theorem shown_step (m : Turn Z r s t) :
    shown o r t = shown o r s ∨ Z.move (shown o r s) (shown o r t) := by
  obtain ⟨hs, ht, one, pins⟩ := m
  refine (shown_any hs ht one).imp id fun h => h.1 ?_
  rcases top_zero (fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true) d with h | h
  · exact Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)
  · obtain ⟨j, ej, hj⟩ := h
    exact Nat.le_trans (Nat.le_of_eq ej.symm) (le_level (pins j hj))

/-- **Every play shows a solution.** -/
theorem play_route {k : Nat} (p : Run (Turn Z r) (shown o r) s k t) :
    Z.Route (shown o r s) k (shown o r t) := by
  induction p with
  | stay => exact .stay
  | still _ _ e ih => exact e ▸ ih
  | turn _ m e ih => exact .move ih ((shown_step m).resolve_left e)

/-! ### Playing a solution -/

omit [Listed P] in
open Classical in
/-- Pieces that have to change are changed one after the other. -/
theorem walk [Listed I] {step : (I → Bool) → (I → Bool) → Prop} {read : (I → Bool) → P}
    (s t : I → Bool) (one : ∀ f g i, (∀ j, f j = s j ∨ f j = t j) → (∀ j, g j = s j ∨ g j = t j) →
      f i = s i → g i = t i → g i ≠ f i → (∀ j, j ≠ i → g j = f j) → step f g ∧ read g = read f) :
    Run step read s 0 t := by
  let mix : List I → I → Bool := fun l i => if i ∈ l then t i else s i
  have fine : ∀ l i, mix l i = s i ∨ mix l i = t i := fun l i => by
    show (if i ∈ l then t i else s i) = s i ∨ (if i ∈ l then t i else s i) = t i
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have main : ∀ l, Run step read s 0 (mix l) := by
    intro l
    induction l with
    | nil =>
      have e : mix [] = s := funext fun i => if_neg (List.not_mem_nil i)
      rw [e]
      exact .stay
    | cons a l ih =>
      have other : ∀ j, j ≠ a → mix (a :: l) j = mix l j := by
        intro j ne
        show (if j ∈ a :: l then t j else s j) = if j ∈ l then t j else s j
        by_cases m : j ∈ l
        · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
        · rw [if_neg m, if_neg fun h => m ((List.mem_cons.1 h).resolve_left ne)]
      by_cases e : mix (a :: l) a = mix l a
      · have e : mix (a :: l) = mix l := by
          funext j
          by_cases c : j = a
          · rw [c, e]
          · exact other j c
        rw [e]
        exact ih
      · have new : mix (a :: l) a = t a := if_pos (List.mem_cons_self _ _)
        have old : mix l a = s a := by
          rcases fine l a with h | h
          · exact h
          · exact absurd (new.trans h.symm) e
        obtain ⟨m, same⟩ := one _ _ a (fine l) (fine (a :: l)) old new e other
        exact .still ih m same
  have e : mix Listed.all = t := funext fun i => if_pos (Listed.complete i)
  rw [← e]
  exact main _

open Classical in
/-- The state to which we always come back. Only the plate `p` is in, and a drop is down when its
number is at most the rank of `p`. -/
noncomputable def calm (r : P → Nat) (p : P) : P ⊕ Fin d → Bool
  | .inl q => decide (q = p)
  | .inr i => decide (i.val < r p)

omit [Listed P] in
open Classical in
theorem calm_in {q : P} : calm (d := d) r p (.inl q) = true ↔ q = p := decide_eq_true_iff _

omit [Listed P] in
theorem calm_down {i : Fin d} : calm r p (.inr i) = true ↔ i.val < r p := decide_eq_true_iff _

/-- **Between a legal state and the calm state with the same position everything is legal**, and the
shown position stays. -/
theorem mixed (small : ∀ p, r p ≤ d) (hs : Legal Z r s) {f : P ⊕ Fin d → Bool}
    (h : ∀ x, f x = s x ∨ f x = calm r (shown o r s) x) :
    Legal Z r f ∧ shown o r f = shown o r s := by
  obtain ⟨p, hp⟩ : ∃ p, p = shown o r s := ⟨_, rfl⟩
  obtain ⟨on, rank⟩ := hs.shown (o := o)
  rw [← hp] at h on rank ⊢
  have lev : level f = r p := by
    apply level_eq
    · intro i hi
      rcases h (.inr i) with e | e
      · rw [rank]
        exact le_level (e.symm.trans hi)
      · exact calm_down.1 (e.symm.trans hi)
    · by_cases zero : r p = 0
      · exact Or.inl zero
      · right
        have lt : r p - 1 < d := by have := small p; omega
        refine ⟨⟨r p - 1, lt⟩, by show r p - 1 + 1 = r p; omega, ?_⟩
        rcases h (.inr ⟨r p - 1, lt⟩) with e | e
        · rw [e]
          rcases top_zero (fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true) d with c | c
          · exact absurd (rank.trans c) zero
          · obtain ⟨i, ei, hi⟩ := c
            have ei : i.val + 1 = level s := ei
            have : i = ⟨r p - 1, lt⟩ := Fin.ext (by show i.val = r p - 1; omega)
            rw [← this]
            exact hi
        · rw [e]
          exact calm_down.2 (by show r p - 1 < r p; omega)
  have inside : ∀ q, f (.inl q) = true → s (.inl q) = true := by
    intro q hq
    rcases h (.inl q) with e | e
    · exact e.symm.trans hq
    · rw [calm_in.1 (e.symm.trans hq)]
      exact on
  have stays : f (.inl p) = true := by
    rcases h (.inl p) with e | e
    · exact e.trans on
    · exact e.trans (calm_in.2 rfl)
  refine ⟨⟨fun a b ha hb => hs.joined a b (inside a ha) (inside b hb), ⟨p, stays, lev.symm⟩⟩, ?_⟩
  have sub : ∀ q, live r f q = true → live r s q = true := by
    intro q hq
    have a := live_iff.1 hq
    exact live_iff.2 ⟨inside q a.1, by rw [a.2, lev, rank]⟩
  rw [hp]
  refine pick_same sub ?_
  show live r f (shown o r s) = true
  rw [← hp]
  exact live_iff.2 ⟨stays, lev.symm⟩

omit [Listed P] in
theorem calm_level (small : ∀ p, r p ≤ d) : level (calm (d := d) r p) = r p := by
  apply level_eq
  · intro i hi
    exact calm_down.1 hi
  · by_cases zero : r p = 0
    · exact Or.inl zero
    · have lt : r p - 1 < d := by have := small p; omega
      exact Or.inr ⟨⟨r p - 1, lt⟩, by show r p - 1 + 1 = r p; omega,
        calm_down.2 (by show r p - 1 < r p; omega)⟩

omit [Listed P] in
theorem calm_legal (small : ∀ p, r p ≤ d) : Legal Z r (calm (d := d) r p) where
  joined _ _ ha hb ne _ := absurd ((calm_in.1 ha).trans (calm_in.1 hb).symm) ne
  here := ⟨p, calm_in.2 rfl, (calm_level small).symm⟩

theorem calm_shown (small : ∀ p, r p ≤ d) : shown o r (calm (d := d) r p) = p :=
  calm_in.1 ((calm_legal (Z := ⟨fun _ _ => False, fun _ h => h⟩) small).shown (o := o)).1

/-- A state is settled when every drop is down that has a number up to the rank of the shown
position. Just after a one-way move some of these drops may still be up. -/
def Settled (o : P) (Z : Puzzle P) (r : P → Nat) (s : P ⊕ Fin d → Bool) : Prop :=
  Legal Z r s ∧ ∀ i : Fin d, i.val < r (shown o r s) → s (.inr i) = true

/-- **Every legal state can be put in order.** The missing drops fall, and the other plates go out.
The shown position stays. -/
theorem settle (small : ∀ p, r p ≤ d) (hs : Legal Z r s) :
    Run (Turn Z r) (shown o r) s 0 (calm r (shown o r s)) := by
  refine walk _ _ fun f g x hf hg old new ne rest => ?_
  have a := mixed (o := o) small hs hf
  have b := mixed (o := o) small hs hg
  refine ⟨⟨a.1, b.1, ⟨x, ne, rest⟩, fun i hi => ?_⟩, b.2.trans a.2.symm⟩
  by_cases e : Sum.inr i = x
  · subst e
    rw [new]
    have h := le_level (old.symm.trans hi)
    rw [← (hs.shown (o := o)).2] at h
    exact calm_down.2 h
  · rw [rest _ e]
    exact hi

/-- **Every settled state can be reached from the calm one.** -/
theorem unsettle (small : ∀ p, r p ≤ d) (ht : Settled o Z r t) :
    Run (Turn Z r) (shown o r) (calm r (shown o r t)) 0 t := by
  have drops : ∀ i, calm r (shown o r t) (.inr i) = t (.inr i) := by
    intro i
    rw [Bool.eq_iff_iff, calm_down]
    refine ⟨ht.2 i, fun h => ?_⟩
    have h := le_level h
    rwa [← (ht.1.shown (o := o)).2] at h
  refine walk _ _ fun f g x hf hg old new ne rest => ?_
  have a := mixed (o := o) small ht.1 fun x => (hf x).symm
  have b := mixed (o := o) small ht.1 fun x => (hg x).symm
  refine ⟨⟨a.1, b.1, ⟨x, ne, rest⟩, fun i hi => ?_⟩, b.2.trans a.2.symm⟩
  by_cases e : Sum.inr i = x
  · subst e
    exact absurd (new.trans ((drops i).symm.trans old.symm)) ne
  · rw [rest _ e]
    exact hi

end machine

end OneTimeParts


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I V H D : Type} {d : Nat}

section crossing

variable [Listed P] {o : P} {Z : Puzzle P} {r : P → Nat} {s t : P ⊕ Fin d → Bool} {p q : P}

open Classical in
/-- The plates `p` and `q` are in. A drop is down when its number is at most the rank of `p`, or when
it is the number `n`. -/
noncomputable def pair (r : P → Nat) (p q : P) (n : Nat) : P ⊕ Fin d → Bool
  | .inl x => decide (x = p ∨ x = q)
  | .inr i => decide (i.val < r p ∨ i.val + 1 = n)

omit [Listed P] in
open Classical in
theorem pair_in {n : Nat} {x : P} : pair (d := d) r p q n (.inl x) = true ↔ x = p ∨ x = q :=
  decide_eq_true_iff _

omit [Listed P] in
open Classical in
theorem pair_down {n : Nat} {i : Fin d} :
    pair r p q n (.inr i) = true ↔ i.val < r p ∨ i.val + 1 = n := decide_eq_true_iff _

omit [Listed P] in
theorem pair_level {n : Nat} (le : r p ≤ n) (most : n ≤ d) :
    level (pair (d := d) r p q n) = n := by
  apply level_eq
  · intro i hi
    have := pair_down.1 hi
    omega
  · by_cases zero : n = 0
    · exact Or.inl zero
    · exact Or.inr ⟨⟨n - 1, by omega⟩, by show n - 1 + 1 = n; omega,
        pair_down.2 (Or.inr (by show n - 1 + 1 = n; omega))⟩

omit [Listed P] in
theorem pair_legal (R : Ranks Z d r) (m : Z.move p q) {n : Nat} (le : r p ≤ n)
    (here : n = r p ∨ n = r q) : Legal Z r (pair (d := d) r p q n) := by
  have most : n ≤ d := by
    rcases here with e | e
    · exact e ▸ R.small p
    · exact e ▸ R.small q
  constructor
  · intro a b ha hb ne hab
    rcases pair_in.1 ha with rfl | rfl <;> rcases pair_in.1 hb with rfl | rfl
    · exact absurd rfl ne
    · exact m
    · exact R.back m (Nat.le_antisymm (R.le m) hab)
    · exact absurd rfl ne
  · rw [pair_level le most]
    rcases here with e | e
    · exact ⟨p, pair_in.2 (Or.inl rfl), e.symm⟩
    · exact ⟨q, pair_in.2 (Or.inr rfl), e.symm⟩

omit [Listed P] in
theorem legal_step (hs : Legal Z r s) (ht : Legal Z r t) (one : OneMove s t)
    (pins : ∀ i, s (.inr i) = true → t (.inr i) = true) : Turn Z r s t := ⟨hs, ht, one, pins⟩

/-- **A move of the puzzle.** From the calm state of `p` to the calm state of `q` there is a play in
which the shown position changes once. A move that can be taken back is made by plates alone. At a
one-way move the drop falls whose number is the rank of `q`. -/
theorem cross (R : Ranks Z d r) (m : Z.move p q) :
    Run (Turn Z r) (shown o r) (calm (d := d) r p) 1 (calm r q) := by
  have ne : p ≠ q := fun e => Z.changes p (by rw [← e] at m; exact m)
  have sp := calm_shown (o := o) (p := p) R.small
  have sq := calm_shown (o := o) (p := q) R.small
  have first : Turn Z r (calm (d := d) r p) (pair r p q (r p)) := by
    refine legal_step (calm_legal R.small) (pair_legal R m (Nat.le_refl _) (Or.inl rfl))
      ⟨.inl q, ?_, ?_⟩ ?_
    · have a : pair (d := d) r p q (r p) (.inl q) = true := pair_in.2 (Or.inr rfl)
      have b : calm (d := d) r p (.inl q) ≠ true := fun h => ne (calm_in.1 h).symm
      rw [a]
      exact fun h => b h.symm
    · intro x hx
      cases x with
      | inl x =>
        rw [Bool.eq_iff_iff, pair_in, calm_in]
        exact ⟨fun h => h.resolve_right fun h => hx (by rw [h]), Or.inl⟩
      | inr i =>
        rw [Bool.eq_iff_iff, pair_down, calm_down]
        omega
    · intro i hi
      exact pair_down.2 (Or.inl (calm_down.1 hi))
  by_cases back : r p = r q
  · -- Only plates move. The shown position changes at the first or at the second step.
    have second : Turn Z r (pair (d := d) r p q (r p)) (calm r q) := by
      refine legal_step first.2.1 (calm_legal R.small) ⟨.inl p, ?_, ?_⟩ ?_
      · have a : pair (d := d) r p q (r p) (.inl p) = true := pair_in.2 (Or.inl rfl)
        have b : calm (d := d) r q (.inl p) ≠ true := fun h => ne (calm_in.1 h)
        rw [a]
        exact b
      · intro x hx
        cases x with
        | inl x =>
          rw [Bool.eq_iff_iff, pair_in, calm_in]
          exact ⟨Or.inr, fun h => h.resolve_left fun h => hx (by rw [h])⟩
        | inr i =>
          rw [Bool.eq_iff_iff, pair_down, calm_down]
          omega
      · intro i hi
        have := pair_down.1 hi
        exact calm_down.2 (by omega)
    have mid := (first.2.1.shown (o := o)).1
    rcases pair_in.1 mid with e | e
    · exact (Run.one (read := shown o r) first (e.trans sp.symm)).turn second
        (by rw [e, sq]; exact fun h => ne h.symm)
    · exact (Run.turn (read := shown o r) .stay first
        (by rw [e, sp]; exact fun h => ne h.symm)).still second (sq.trans e.symm)
  · -- The drop falls, and after that the plates are put in order.
    have lt : r p < r q := Nat.lt_of_le_of_ne (R.le m) back
    have le : r p ≤ r q := R.le m
    have second : Turn Z r (pair (d := d) r p q (r p)) (pair r p q (r q)) := by
      have top := R.small q
      refine legal_step first.2.1 (pair_legal R m le (Or.inr rfl))
        ⟨.inr ⟨r q - 1, by omega⟩, ?_, ?_⟩ ?_
      · have a : pair (d := d) r p q (r q) (.inr ⟨r q - 1, by omega⟩) = true :=
          pair_down.2 (Or.inr (by show r q - 1 + 1 = r q; omega))
        have b : pair (d := d) r p q (r p) (.inr ⟨r q - 1, by omega⟩) ≠ true := fun h => by
          have h : r q - 1 < r p ∨ r q - 1 + 1 = r p := pair_down.1 h
          omega
        rw [a]
        exact fun h => b h.symm
      · intro x hx
        cases x with
        | inl x => rw [Bool.eq_iff_iff, pair_in, pair_in]
        | inr i =>
          have ni : i.val ≠ r q - 1 := fun h => hx (congrArg Sum.inr (Fin.ext h))
          rw [Bool.eq_iff_iff, pair_down, pair_down]
          omega
      · intro i hi
        have := pair_down.1 hi
        exact pair_down.2 (by omega)
    have a := first.2.1.shown (o := o)
    have b := second.2.1.shown (o := o)
    rw [pair_level (Nat.le_refl _) (R.small p)] at a
    rw [pair_level le (R.small q)] at b
    have ea : shown o r (pair (d := d) r p q (r p)) = p :=
      (pair_in.1 a.1).resolve_right fun h => by rw [h] at a; exact back a.2.symm
    have eb : shown o r (pair (d := d) r p q (r q)) = q :=
      (pair_in.1 b.1).resolve_left fun h => by rw [h] at b; exact back b.2
    have last := settle (o := o) R.small second.2.1
    rw [eb] at last
    exact ((Run.one (read := shown o r) first (ea.trans sp.symm)).turn second
      (by rw [ea, eb]; exact fun h => ne h.symm)).trans last

/-- **Every solution can be played.** -/
theorem follow (R : Ranks Z d r) {k : Nat} (route : Z.Route p k q) :
    Run (Turn Z r) (shown o r) (calm (d := d) r p) k (calm r q) := by
  induction route with
  | stay => exact .stay
  | move _ m ih => exact ih.trans (cross R m)

/-- **The machine is the puzzle.** The plates stand for the positions, and there are `d` drops. Start
in any legal state and end in any settled one. -/
theorem machine_is (o : P) (R : Ranks Z d r) :
    Is (Turn Z r) (shown o r) (Legal (d := d) Z r) (Settled o Z r) Z where
  fits _ h := h.1
  shows p := ⟨calm r p, ⟨calm_legal R.small, fun i hi => calm_down.2
    (by rwa [calm_shown (o := o) R.small] at hi)⟩, calm_shown R.small⟩
  same k a b ha hb := by
    constructor
    · exact play_route
    · intro route
      have all := ((settle (o := o) R.small ha).trans (follow R route)).trans (unsettle R.small hb)
      rwa [Nat.zero_add, Nat.add_zero] at all

/-! ### Lifting the drops again -/

omit [Listed P] in
/-- A play under strict rules is a play under looser rules. -/
theorem run_mono {step step' : S → S → Prop} {read : S → P} {a b : S} {k : Nat}
    (h : ∀ a b, step a b → step' a b) (p : Run step read a k b) : Run step' read a k b := by
  induction p with
  | stay => exact .stay
  | still _ m e ih => exact .still ih (h _ _ m) e
  | turn _ m e ih => exact .turn ih (h _ _ m) e

/-- No house rule at all. -/
def Free (_ _ : I → Bool) : Prop := True

/-- **If the drops may be lifted again, the machine is the puzzle with every move made reversible.**
Then every legal state is as good as every other one. So lifting drops is the way to reset the
puzzle. -/
theorem lifted_is (o : P) (R : Ranks Z d r) :
    Is (Moves Free (Legal (d := d) Z r)) (shown o r) (Legal Z r) (Legal Z r) (both Z) where
  fits _ h := h
  shows p := ⟨calm r p, calm_legal R.small, calm_shown R.small⟩
  same k a b ha hb := by
    have up : ∀ s t : P ⊕ Fin d → Bool, Turn Z r s t → Moves Free (Legal Z r) s t :=
      fun _ _ m => ⟨m.1, m.2.1, m.2.2.1, trivial⟩
    have fair : ∀ s t : P ⊕ Fin d → Bool, Moves Free (Legal Z r) s t → Moves Free (Legal Z r) t s :=
      fun _ _ ⟨hs, ht, ⟨x, ne, rest⟩, _⟩ =>
        ⟨ht, hs, ⟨x, fun e => ne e.symm, fun j hj => (rest j hj).symm⟩, trivial⟩
    constructor
    · intro p
      clear hb
      induction p with
      | stay => exact .stay
      | still _ _ e ih => exact e ▸ ih
      | turn _ m e ih =>
        have h := (shown_any (o := o) m.1 m.2.1 m.2.2.1).resolve_left e
        exact .move ih ((Nat.le_total (level _) (level _)).imp h.1 h.2)
    · intro route
      have go : ∀ {k q}, (both Z).Route (shown o r a) k q →
          Run (Moves Free (Legal (d := d) Z r)) (shown o r) (calm r (shown o r a)) k
            (calm r q) := by
        intro k q route
        induction route with
        | stay => exact .stay
        | move _ m ih =>
          refine ih.trans ?_
          rcases m with m | m
          · exact run_mono up (cross R m)
          · exact Run.back fair (run_mono up (cross R m))
      have all := ((run_mono up (settle (o := o) R.small ha)).trans (go route)).trans
        (Run.back fair (run_mono up (settle (o := o) R.small hb)))
      rwa [Nat.zero_add, Nat.add_zero] at all

end crossing

end OneTimeParts
#print axioms OneTimeParts.machine_is


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I J V H K D : Type} {d : Nat}

/-! ### Short rules

`Faithful`, `Near` and `other_half` are taken over from `CompactMachine.lean`. -/

/-- Four facts about the hidden pieces. They show legal positions only, they show all of them, the
hidden settings of one position are joined by hidden moves, and the two ends of a move share a
setting. -/
structure Faithful (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, L x h → R x
  fill : ∀ x, R x → ∃ h, L x h
  joined : ∀ x h g, L x h → L x g → Play L x h 0 x g
  shared : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h

theorem route_finish {R : (V → Bool) → Prop} {x y : V → Bool} {k : Nat} (r : Route R x k y) :
    R y := by
  cases r <;> assumption

/-- The four facts make the machine the same puzzle. -/
theorem Faithful.same {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (good : Faithful R L) : SamePuzzle R L := by
  refine ⟨fun x => ⟨good.fill x, fun ⟨h, a⟩ => good.fit x h a⟩, ?_⟩
  intro k x h y g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (good.fit _ _ a)
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (good.fit _ _ ok)
  · intro r
    induction r generalizing g with
    | stay _ => exact good.joined _ _ _ a b
    | move r m rz ih =>
      obtain ⟨f, fy, fz⟩ := good.shared _ _ (route_finish r) rz m
      exact (Play.visible (ih f fy) m fz).trans (good.joined _ _ _ fz b)

/-- Two states that differ in at most one piece. -/
def Alone (s t : I → Bool) : Prop := ∀ i j, s i ≠ t i → s j ≠ t j → i = j

theorem alone_of_move {s t : I → Bool} (m : OneMove s t) : Alone s t := by
  obtain ⟨i, _, rest⟩ := m
  have only : ∀ j, s j ≠ t j → j = i := fun j ne =>
    Classical.byContradiction fun h => ne (rest j h).symm
  exact fun j k a b => (only j a).trans (only k b).symm

theorem holds_append {c e : Rule I} {s : I → Bool} : Holds (c ++ e) s ↔ Holds c s ∨ Holds e s := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact (List.mem_append.1 hl).imp (fun m => ⟨l, m, h⟩) fun m => ⟨l, m, h⟩
  · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
    · exact ⟨l, List.mem_append.2 (Or.inl hl), h⟩
    · exact ⟨l, List.mem_append.2 (Or.inr hl), h⟩

/-- **One move can't pass a rule from one half to the other.** If the rule holds before and after
the move, then one of its halves holds before and after. -/
theorem one_half {c e : Rule I} {s t : I → Bool} (sharp : Sharp (c ++ e)) (near : Alone s t)
    (hs : Holds (c ++ e) s) (ht : Holds (c ++ e) t) :
    (Holds c s ∧ Holds c t) ∨ (Holds e s ∧ Holds e t) := by
  have half : ∀ {l : I × Bool}, l ∈ c ++ e → s l.1 = l.2 → t l.1 = l.2 →
      (Holds c s ∧ Holds c t) ∨ (Holds e s ∧ Holds e t) := fun hl a b =>
    (List.mem_append.1 hl).imp (fun m => ⟨⟨_, m, a⟩, ⟨_, m, b⟩⟩) fun m => ⟨⟨_, m, a⟩, ⟨_, m, b⟩⟩
  obtain ⟨l, hl, el⟩ := hs
  obtain ⟨m, hm, em⟩ := ht
  by_cases a : t l.1 = l.2
  · exact half hl el a
  by_cases b : s m.1 = m.2
  · exact half hm b em
  exfalso
  have same : l.1 = m.1 := near _ _ (fun h => a (h.symm.trans el)) fun h => b (h.trans em)
  obtain ⟨i, x⟩ := l
  obtain ⟨j, y⟩ := m
  simp only at same el em a b
  subst same
  cases x <;> cases y
  · exact b el
  · exact sharp _ hm hl
  · exact sharp _ hl hm
  · exact b el

/-- The pieces that were there before. -/
def old : V ⊕ H → V ⊕ (H ⊕ Fin 1)
  | .inl v => .inl v
  | .inr h => .inr (.inl h)

/-- The new hidden piece. -/
def new : V ⊕ (H ⊕ Fin 1) := .inr (.inr 0)

/-- The same rule for the larger collection of pieces. -/
def lifted (c : Rule (V ⊕ H)) : Rule (V ⊕ (H ⊕ Fin 1)) := c.map fun l => (old l.1, l.2)

/-- A rule is cut into two. Either its first half holds or the new piece is on, and either its second
half holds or the new piece is off. -/
def cut (c e : Rule (V ⊕ H)) (F : List (Rule (V ⊕ H))) : List (Rule (V ⊕ (H ⊕ Fin 1))) :=
  (lifted c ++ [(new, true)]) :: ((new, false) :: lifted e) :: F.map lifted

/-- Hidden pieces and one more. -/
def more (h : H → Bool) (u : Bool) : H ⊕ Fin 1 → Bool
  | .inl i => h i
  | .inr _ => u

theorem more_eta (g : H ⊕ Fin 1 → Bool) : more (fun i => g (.inl i)) (g (.inr 0)) = g := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    have : i = 0 := Fin.ext (by omega)
    rw [this]
    rfl

theorem lifted_holds {c : Rule (V ⊕ H)} {x : V → Bool} {h : H → Bool} {u : Bool} :
    Holds (lifted c) (join x (more h u)) ↔ Holds c (join x h) := by
  have read : ∀ i : V ⊕ H, join x (more h u) (old i) = join x h i := fun i => by cases i <;> rfl
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact ⟨m, hm, (read _).symm.trans e⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, (read _).trans e⟩

theorem cut_iff {c e : Rule (V ⊕ H)} {F : List (Rule (V ⊕ H))} {x : V → Bool} {h : H → Bool}
    {u : Bool} : Written (cut c e F) x (more h u) ↔
      (Holds c (join x h) ∨ u = true) ∧ (u = false ∨ Holds e (join x h)) ∧ Written F x h := by
  have one : ∀ {b : Bool}, Holds [((new : V ⊕ (H ⊕ Fin 1)), b)] (join x (more h u)) ↔ u = b := by
    intro b
    constructor
    · rintro ⟨l, hl, e⟩
      rw [List.mem_singleton.1 hl] at e
      exact e
    · intro e
      exact ⟨_, List.mem_singleton.2 rfl, e⟩
  have second : Holds ((new, false) :: lifted e) (join x (more h u)) ↔
      u = false ∨ Holds e (join x h) := by
    rw [← List.singleton_append, holds_append, one, lifted_holds]
  have first : Holds (lifted c ++ [(new, true)]) (join x (more h u)) ↔
      Holds c (join x h) ∨ u = true := by
    rw [holds_append, one, lifted_holds]
  constructor
  · intro all
    refine ⟨first.1 (all _ (List.mem_cons_self _ _)),
      second.1 (all _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))), fun b hb => ?_⟩
    exact lifted_holds.1 (all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨b, hb, rfl⟩))))
  · intro ⟨a, b, rest⟩ f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact first.2 a
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact second.2 b
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact lifted_holds.2 (rest g hg)

theorem written_cons {c : Rule (V ⊕ H)} {F : List (Rule (V ⊕ H))} {x : V → Bool} {h : H → Bool} :
    Written (c :: F) x h ↔ Holds c (join x h) ∧ Written F x h := by
  constructor
  · intro all
    exact ⟨all c (List.mem_cons_self _ _), fun b hb => all b (List.mem_cons_of_mem _ hb)⟩
  · intro ⟨a, rest⟩ b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact a
    · exact rest b hb

/-- **Cutting a rule keeps the puzzle.** -/
theorem cut_faithful {R : (V → Bool) → Prop} {c e : Rule (V ⊕ H)} {F : List (Rule (V ⊕ H))}
    (sharp : Sharp (c ++ e)) (good : Faithful R (Written ((c ++ e) :: F))) :
    Faithful R (Written (cut c e F)) := by
  have down : ∀ {x h u}, Written (cut c e F) x (more h u) → Written ((c ++ e) :: F) x h := by
    intro x h u all
    obtain ⟨a, b, rest⟩ := cut_iff.1 all
    refine written_cons.2 ⟨holds_append.2 ?_, rest⟩
    rcases a with a | a
    · exact Or.inl a
    · exact Or.inr (b.resolve_left (by rw [a]; simp))
  have share : ∀ {x y h g}, Alone (join x h) (join y g) → Written ((c ++ e) :: F) x h →
      Written ((c ++ e) :: F) y g →
      ∃ u, Written (cut c e F) x (more h u) ∧ Written (cut c e F) y (more g u) := by
    intro x y h g near a b
    obtain ⟨a, ra⟩ := written_cons.1 a
    obtain ⟨b, rb⟩ := written_cons.1 b
    rcases one_half sharp near a b with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨false, cut_iff.2 ⟨Or.inl p, Or.inl rfl, ra⟩, cut_iff.2 ⟨Or.inl q, Or.inl rfl, rb⟩⟩
    · exact ⟨true, cut_iff.2 ⟨Or.inr rfl, Or.inr p, ra⟩, cut_iff.2 ⟨Or.inr rfl, Or.inr q, rb⟩⟩
  have self : ∀ s : V ⊕ H → Bool, Alone s s := fun s _ _ ne _ => absurd rfl ne
  have turn : ∀ {x h u v}, Written (cut c e F) x (more h u) → Written (cut c e F) x (more h v) →
      Play (Written (cut c e F)) x (more h u) 0 x (more h v) := by
    intro x h u v a b
    by_cases eq : v = u
    · rw [eq]
      exact .stay a
    · refine .hidden (.stay a) ⟨.inr 0, eq, fun j hj => ?_⟩ b
      cases j with
      | inl j => rfl
      | inr j => exact absurd (congrArg Sum.inr (Fin.ext (by omega))) hj
  have carry : ∀ {x h g k y}, Play (Written ((c ++ e) :: F)) x h k y g → k = 0 → ∀ u,
      Written (cut c e F) x (more h u) → ∃ v, Written (cut c e F) y (more g v) ∧
        Play (Written (cut c e F)) x (more h u) 0 y (more g v) := by
    intro x h g k y p
    induction p with
    | stay _ => exact fun _ u a => ⟨u, a, .stay a⟩
    | @hidden k y g g' before m ok ih =>
      intro zero u a
      obtain ⟨v, b, q⟩ := ih zero u a
      obtain ⟨i, ne, same⟩ := m
      have near : Alone (join y g) (join y g') := alone_of_move ⟨.inr i, ne, fun j hj => by
        cases j with
        | inl j => rfl
        | inr j => exact same j fun h => hj (by rw [h])⟩
      obtain ⟨w, one, two⟩ := share near before.finish ok
      refine ⟨w, two, .hidden (q.trans (turn b one)) ⟨.inl i, ne, fun j hj => ?_⟩ two⟩
      cases j with
      | inl j => exact same j fun h => hj (by rw [h])
      | inr j => rfl
    | visible _ _ _ _ => exact fun zero => absurd zero (Nat.succ_ne_zero _)
  constructor
  · intro x g a
    rw [← more_eta g] at a
    exact good.fit x _ (down a)
  · intro x rx
    obtain ⟨h, a⟩ := good.fill x rx
    obtain ⟨u, b, _⟩ := share (self _) a a
    exact ⟨_, b⟩
  · intro x g f a b
    rw [← more_eta g] at a ⊢
    rw [← more_eta f] at b ⊢
    obtain ⟨v, c, p⟩ := carry (good.joined x _ _ (down a) (down b)) rfl _ a
    exact p.trans (turn c b)
  · intro x y rx ry m
    obtain ⟨h, a, b⟩ := good.shared x y rx ry m
    obtain ⟨i, ne, same⟩ := m
    have near : Alone (join x h) (join y h) := alone_of_move ⟨.inl i, ne, fun j hj => by
      cases j with
      | inl j => exact same j fun h => hj (by rw [h])
      | inr j => rfl⟩
    obtain ⟨u, one, two⟩ := share near a b
    exact ⟨_, one, two⟩

/-- How many pieces the rules name beyond three, added up over all rules. -/
def excess : List (Rule I) → Nat
  | [] => 0
  | c :: F => (c.length - 3) + excess F

theorem excess_append : ∀ F G : List (Rule I), excess (F ++ G) = excess F + excess G
  | [], G => by simp [excess]
  | c :: F, G => by
    show _ + excess (F ++ G) = _ + _ + _
    rw [excess_append F G]
    omega

theorem excess_lifted : ∀ F : List (Rule (V ⊕ H)), excess (F.map lifted) = excess F
  | [] => rfl
  | c :: F => by
    show (lifted c).length - 3 + excess (F.map lifted) = _
    rw [excess_lifted F]
    simp [lifted, excess]

theorem lifted_sharp {c : Rule (V ⊕ H)} (h : Sharp c) : Sharp (lifted c) := by
  have inj : ∀ i j : V ⊕ H, old i = old j → i = j := by
    intro i j e
    cases i <;> cases j <;> simp [old] at e ⊢ <;> exact e
  intro i yes no
  obtain ⟨l, hl, e⟩ := List.mem_map.1 yes
  obtain ⟨m, hm, f⟩ := List.mem_map.1 no
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨f1, f2⟩ := Prod.mk.inj f
  have same := inj _ _ (e1.trans f1.symm)
  refine h l.1 ?_ ?_
  · rw [← e2]
    exact hl
  · rw [same, ← f2]
    exact hm

theorem new_lifted {c : Rule (V ⊕ H)} {b : Bool} : (new, b) ∉ lifted c := by
  intro h
  obtain ⟨l, _, e⟩ := List.mem_map.1 h
  have e := (Prod.mk.inj e).1
  obtain ⟨i, x⟩ := l
  cases i <;> simp [old, new] at e

theorem cut_sharp {c e : Rule (V ⊕ H)} {F : List (Rule (V ⊕ H))} (one : Sharp (c ++ e))
    (rest : ∀ b, b ∈ F → Sharp b) : ∀ b, b ∈ cut c e F → Sharp b := by
  have left : Sharp c := fun i a b =>
    one i (List.mem_append.2 (Or.inl a)) (List.mem_append.2 (Or.inl b))
  have right : Sharp e := fun i a b =>
    one i (List.mem_append.2 (Or.inr a)) (List.mem_append.2 (Or.inr b))
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · intro i yes no
    have no : (i, false) ∈ lifted c := (List.mem_append.1 no).resolve_right fun h => by simp at h
    rcases List.mem_append.1 yes with yes | yes
    · exact lifted_sharp left i yes no
    · have e : i = new := (Prod.mk.inj (List.mem_singleton.1 yes)).1
      rw [e] at no
      exact new_lifted no
  · rcases List.mem_cons.1 hb with rfl | hb
    · intro i yes no
      have yes : (i, true) ∈ lifted e := (List.mem_cons.1 yes).resolve_left fun h => by simp at h
      rcases List.mem_cons.1 no with no | no
      · have e : i = new := (Prod.mk.inj no).1
        rw [e] at yes
        exact new_lifted yes
      · exact lifted_sharp right i yes no
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      exact lifted_sharp (rest g hg)

/-- **Long rules can be replaced by rules on three pieces.** A rule on `m` pieces costs `m - 3`
hidden pieces and as many new rules. -/
theorem shorten {R : (V → Bool) → Prop} : ∀ (n : Nat) (H : Type) [Listed H]
    (F : List (Rule (V ⊕ H))), excess F = n → (∀ c, c ∈ F → Sharp c) → Faithful R (Written F) →
    ∃ (K : Type) (_ : Listed K) (G : List (Rule (V ⊕ K))), (∀ c, c ∈ G → c.length ≤ 3) ∧
      size K = size H + n ∧ G.length = F.length + n ∧ Faithful R (Written G)
  | 0, H, inst, F, zero, _, good => by
    refine ⟨H, inst, F, ?_, rfl, rfl, good⟩
    intro c hc
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
    rw [excess_append] at zero
    simp only [excess] at zero
    omega
  | n + 1, H, inst, F, more, sharp, good => by
    have long : ∃ c, c ∈ F ∧ 3 < c.length := by
      refine Classical.byContradiction fun no => ?_
      have all : ∀ G : List (Rule (V ⊕ H)), (∀ c, c ∈ G → c ∈ F) → excess G = 0 := by
        intro G
        induction G with
        | nil => exact fun _ => rfl
        | cons c G ih =>
          intro sub
          have a := ih fun b hb => sub b (List.mem_cons_of_mem _ hb)
          have b : ¬ 3 < c.length := fun h => no ⟨c, sub c (List.mem_cons_self _ _), h⟩
          simp only [excess]
          omega
      have := all F fun _ h => h
      omega
    obtain ⟨c, hc, len⟩ := long
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
    obtain ⟨a, b, e, rfl⟩ : ∃ a b e, c = [a, b] ++ e := by
      match c, len with
      | a :: b :: e, _ => exact ⟨a, b, e, rfl⟩
    have same : Written (s ++ ([a, b] ++ e) :: t) = Written (([a, b] ++ e) :: (s ++ t)) := by
      funext x h
      apply propext
      constructor <;> intro all f hf
      · refine all f ?_
        rcases List.mem_cons.1 hf with h | h
        · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl h)))
        · exact (List.mem_append.1 h).elim (fun h => List.mem_append.2 (Or.inl h)) fun h =>
            List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
      · refine all f ?_
        rcases List.mem_append.1 hf with h | h
        · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl h))
        · exact (List.mem_cons.1 h).elim (fun h => List.mem_cons.2 (Or.inl h)) fun h =>
            List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr h))
    rw [same] at good
    have rest : ∀ b, b ∈ s ++ t → Sharp b := fun b hb => sharp b
      ((List.mem_append.1 hb).elim (fun h => List.mem_append.2 (Or.inl h)) fun h =>
        List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))
    rw [excess_append] at more
    simp only [excess, List.length_append, List.length_cons, List.length_nil] at more len
    have fewer : excess (cut [a, b] e (s ++ t)) = n := by
      show 0 + ((lifted e).length + 1 - 3 + excess ((s ++ t).map lifted)) = n
      rw [excess_lifted, excess_append, show (lifted e).length = e.length from List.length_map _ _]
      omega
    obtain ⟨K, inst', G, short, sizeK, sizeG, good'⟩ := shorten n (H ⊕ Fin 1) _ fewer
      (cut_sharp (sharp _ hc) rest) (cut_faithful (sharp _ hc) good)
    refine ⟨K, inst', G, short, ?_, ?_, good'⟩
    · rw [sizeK, size_sum, size_fin]
      omega
    · rw [sizeG]
      simp only [cut, List.length_cons, List.length_map, List.length_append]
      omega

theorem excess_lift : ∀ F : List (Rule V), excess (F.map lift) = excess F
  | [] => rfl
  | c :: F => by
    show (lift c).length - 3 + excess (F.map lift) = _
    rw [excess_lift F]
    simp [lift, excess]

/-- **Every list of rules is the same puzzle as a list of short rules with hidden pieces.** -/
theorem short_rules (F : List (Rule V)) (sharp : ∀ c, c ∈ F → Sharp c) :
    ∃ (K : Type) (_ : Listed K) (G : List (Rule (V ⊕ K))), (∀ c, c ∈ G → c.length ≤ 3) ∧
      size K = excess F ∧ G.length = F.length + excess F ∧ SamePuzzle (Meets F) (Written G) := by
  have start : Faithful (Meets F) (Written (F.map lift)) := by
    refine ⟨fun x h a => lift_written.1 a, fun x a => ⟨fun e => e.elim, lift_written.2 a⟩, ?_, ?_⟩
    · intro x h g a _
      have e : g = h := funext fun e => e.elim
      rw [e]
      exact .stay a
    · exact fun x y a b _ => ⟨fun e => e.elim, lift_written.2 a, lift_written.2 b⟩
  have sharp' : ∀ c, c ∈ F.map lift → Sharp c := by
    intro c hc i yes no
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l, hl, e⟩ := List.mem_map.1 yes
    obtain ⟨m, hm, f⟩ := List.mem_map.1 no
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨f1, f2⟩ := Prod.mk.inj f
    have same : l.1 = m.1 := Sum.inl.inj (e1.trans f1.symm)
    refine sharp b hb l.1 ?_ ?_
    · rw [← e2]
      exact hl
    · rw [same, ← f2]
      exact hm
  obtain ⟨K, inst, G, short, sizeK, sizeG, good⟩ := shorten _ Empty _ rfl sharp' start
  rw [excess_lift] at sizeK sizeG
  refine ⟨K, inst, G, short, ?_, ?_, good.same⟩
  · rw [sizeK]
    exact Nat.zero_add _
  · rw [sizeG, List.length_map]

end OneTimeParts
#print axioms OneTimeParts.short_rules


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I J V H K D : Type} {d : Nat}

/-! ### The rules of the machine -/

/-- All pairs of entries of a list, each pair once. -/
def couples : List P → List (P × P)
  | [] => []
  | p :: l => l.map (fun q => (p, q)) ++ couples l

theorem couples_all : ∀ {l : List P} {a b : P}, a ∈ l → b ∈ l → a ≠ b →
    (a, b) ∈ couples l ∨ (b, a) ∈ couples l
  | [], _, _, ha, _, _ => absurd ha (List.not_mem_nil _)
  | p :: l, a, b, ha, hb, ne => by
    unfold couples
    rcases List.mem_cons.1 ha with ea | ha <;> rcases List.mem_cons.1 hb with eb | hb
    · exact absurd (ea.trans eb.symm) ne
    · rw [ea]
      exact Or.inl (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨b, hb, rfl⟩)))
    · rw [eb]
      exact Or.inr (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a, ha, rfl⟩)))
    · exact (couples_all ha hb ne).imp (fun h => List.mem_append.2 (Or.inr h))
        fun h => List.mem_append.2 (Or.inr h)

theorem couples_length : ∀ l : List P, 2 * (couples l).length = l.length * (l.length - 1)
  | [] => rfl
  | p :: l => by
    have ih := couples_length l
    simp only [couples, List.length_append, List.length_map, List.length_cons, Nat.mul_add, ih]
    cases l.length with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm (n + 1) n, ← Nat.add_mul, Nat.add_comm 2 n]

/-- The plates `p` and `q` may be in together. -/
def Fine (Z : Puzzle P) (r : P → Nat) (p q : P) : Prop := p = q ∨ r q < r p ∨ Z.move p q

open Classical in
/-- Two plates that may not be in together. One rule for each such pair. -/
noncomputable def apartRules [Listed P] (Z : Puzzle P) (r : P → Nat) (d : Nat) :
    List (Rule (P ⊕ Fin d)) :=
  ((couples Listed.all).filter fun x => decide ¬(Fine Z r x.1 x.2 ∧ Fine Z r x.2 x.1)).map
    fun x => [(.inl x.1, false), (.inl x.2, false)]

/-- The rule for the level `i`. Drop `i` is up, or a drop with a larger number is down, or a plate of
rank `i` is in. At level 0 the first choice is missing. -/
noncomputable def levelRule [Listed P] (r : P → Nat) (d i : Nat) : Rule (P ⊕ Fin d) :=
  ((fins d).filter fun j => decide (j.val + 1 = i)).map (fun j => (.inr j, false)) ++
    (((fins d).filter fun j => decide (i ≤ j.val)).map (fun j => (.inr j, true)) ++
      ((Listed.all : List P).filter fun p => decide (r p = i)).map fun p => (.inl p, true))

/-- **All rules of the machine.** -/
noncomputable def dropRules [Listed P] (Z : Puzzle P) (r : P → Nat) (d : Nat) :
    List (Rule (P ⊕ Fin d)) :=
  apartRules Z r d ++ (List.range (d + 1)).map (levelRule r d)

theorem holds_level [Listed P] {r : P → Nat} {i : Nat} {s : P ⊕ Fin d → Bool} :
    Holds (levelRule r d i) s ↔ (∃ j : Fin d, j.val + 1 = i ∧ s (.inr j) = false) ∨
      (∃ j : Fin d, i ≤ j.val ∧ s (.inr j) = true) ∨ ∃ p, r p = i ∧ s (.inl p) = true := by
  unfold levelRule
  rw [holds_append, holds_append]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨l, hl, e⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
      exact ⟨j, of_decide_eq_true (List.mem_filter.1 hj).2, e⟩
    · rintro ⟨j, hj, e⟩
      exact ⟨_, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨fins_complete _ j, decide_eq_true hj⟩, rfl⟩, e⟩
  · constructor
    · rintro ⟨l, hl, e⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
      exact ⟨j, of_decide_eq_true (List.mem_filter.1 hj).2, e⟩
    · rintro ⟨j, hj, e⟩
      exact ⟨_, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨fins_complete _ j, decide_eq_true hj⟩, rfl⟩, e⟩
  · constructor
    · rintro ⟨l, hl, e⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
      exact ⟨p, of_decide_eq_true (List.mem_filter.1 hp).2, e⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨_, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨Listed.complete p, decide_eq_true hp⟩, rfl⟩, e⟩

open Classical in
/-- **The rules say exactly which states are legal.** -/
theorem rules_legal [Listed P] (Z : Puzzle P) (r : P → Nat) :
    Meets (dropRules Z r d) = Legal (d := d) Z r := by
  funext s
  apply propext
  have has := top_zero (fun m => ∃ i : Fin d, i.val + 1 = m ∧ s (.inr i) = true) d
  have two : ∀ {p q : P}, Holds [((.inl p : P ⊕ Fin d), false), (.inl q, false)] s ↔
      (s (.inl p) = true → s (.inl q) = true → False) := by
    intro p q
    constructor
    · rintro ⟨l, hl, e⟩ hp hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · exact absurd (e.symm.trans hp) (by simp)
      · exact absurd (e.symm.trans hq) (by simp)
    · intro h
      cases hp : s (.inl p) with
      | false => exact ⟨_, List.mem_cons_self _ _, hp⟩
      | true =>
        cases hq : s (.inl q) with
        | false => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), hq⟩
        | true => exact absurd (h hp hq) not_false
  constructor
  · intro all
    constructor
    · intro p q hp hq ne le
      refine Classical.byContradiction fun no => ?_
      have use : ∀ x : P × P, x ∈ couples Listed.all →
          ¬(Fine Z r x.1 x.2 ∧ Fine Z r x.2 x.1) → s (.inl x.1) = true → s (.inl x.2) = true →
          False := fun x hx bad => two.1 (all _ (List.mem_append.2 (Or.inl (List.mem_map.2
            ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true bad⟩, rfl⟩))))
      have bad : ¬ Fine Z r p q := by
        rintro (h | h | h)
        · exact ne h
        · omega
        · exact no h
      rcases couples_all (Listed.complete p) (Listed.complete q) ne with h | h
      · exact use _ h (fun h => bad h.1) hp hq
      · exact use _ h (fun h => bad h.2) hq hp
    · have le : level s ≤ d := top_le _ _
      have h := holds_level.1 (all _ (List.mem_append.2 (Or.inr (List.mem_map.2
        ⟨level s, List.mem_range.2 (by omega), rfl⟩))))
      rcases h with ⟨j, e, off⟩ | ⟨j, le, on⟩ | ⟨p, e, on⟩
      · rcases has with h | ⟨i, ei, on⟩
        · have h : level s = 0 := h
          omega
        · have ei : i.val + 1 = level s := ei
          have : i = j := Fin.ext (by omega)
          rw [this, off] at on
          exact Bool.noConfusion on
      · have := le_level on
        omega
      · exact ⟨p, on, e⟩
  · intro a c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨⟨p, q⟩, hx, rfl⟩ := List.mem_map.1 hc
      refine two.2 fun hp hq => of_decide_eq_true (List.mem_filter.1 hx).2 ?_
      have fine : ∀ {p q}, s (.inl p) = true → s (.inl q) = true → Fine Z r p q := by
        intro p q hp hq
        by_cases e : p = q
        · exact Or.inl e
        · by_cases lt : r q < r p
          · exact Or.inr (Or.inl lt)
          · exact Or.inr (Or.inr (a.joined p q hp hq e (by omega)))
      exact ⟨fine hp hq, fine hq hp⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      have hi := List.mem_range.1 hi
      refine holds_level.2 ?_
      by_cases own : ∃ j : Fin d, j.val + 1 = i ∧ s (.inr j) = false
      · exact Or.inl own
      by_cases above : ∃ j : Fin d, i ≤ j.val ∧ s (.inr j) = true
      · exact Or.inr (Or.inl above)
      have lev : level s = i := by
        apply level_eq
        · intro j hj
          refine Classical.byContradiction fun h => above ⟨j, by omega, hj⟩
        · by_cases zero : i = 0
          · exact Or.inl zero
          · refine Or.inr ⟨⟨i - 1, by omega⟩, by show i - 1 + 1 = i; omega, ?_⟩
            refine Classical.byContradiction fun h => own ⟨⟨i - 1, by omega⟩, ?_, ?_⟩
            · show i - 1 + 1 = i
              omega
            · cases e : s (.inr ⟨i - 1, by omega⟩) with
              | false => rfl
              | true => exact absurd e h
      obtain ⟨p, on, e⟩ := a.here
      exact Or.inr (Or.inr ⟨p, e.trans lev, on⟩)

/-- No rule names a piece in both positions. -/
theorem rules_sharp [Listed P] (Z : Puzzle P) (r : P → Nat) :
    ∀ c, c ∈ dropRules Z r d → Sharp c := by
  intro c hc x yes no
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hc
    simp at yes
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
    unfold levelRule at yes no
    cases x with
    | inl p => simp at no
    | inr j =>
      simp at yes no
      omega

/-! ### The number of rules -/

/-- The sum of `f i` over all `i` below `m`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => total f m + f m

theorem total_add (f g : Nat → Nat) : ∀ m, total (fun i => f i + g i) m = total f m + total g m
  | 0 => rfl
  | m + 1 => by
    show total _ m + (f m + g m) = total f m + f m + (total g m + g m)
    rw [total_add f g m]
    omega

theorem total_one (k : Nat) : ∀ m, k < m → total (fun i => if k = i then 1 else 0) m = 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show total _ m + (if k = m then 1 else 0) = 1
    by_cases e : k = m
    · have none : ∀ n, n ≤ k → total (fun i => if k = i then 1 else 0) n = 0 := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih =>
          intro le
          show total _ n + (if k = n then 1 else 0) = 0
          rw [ih (by omega), if_neg (by omega)]
      rw [if_pos e, none m (by omega)]
    · rw [if_neg e, total_one k m (by omega)]

/-- Every entry of a list is counted once. -/
theorem total_filter (f : I → Nat) (m : Nat) : ∀ l : List I, (∀ i, i ∈ l → f i < m) →
    total (fun k => (l.filter fun i => decide (f i = k)).length) m = l.length
  | [], _ => by
    have none : ∀ m, total (fun _ => 0) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => exact ih
    exact none m
  | x :: l, h => by
    have ih := total_filter f m l fun i hi => h i (List.mem_cons_of_mem _ hi)
    have split : (fun k => ((x :: l).filter fun i => decide (f i = k)).length) =
        fun k => (l.filter fun i => decide (f i = k)).length + if f x = k then 1 else 0 := by
      funext k
      by_cases e : f x = k
      · rw [List.filter_cons_of_pos (p := fun i => decide (f i = k)) (decide_eq_true e), if_pos e]
        rfl
      · rw [List.filter_cons_of_neg (p := fun i => decide (f i = k)) (by simpa using e), if_neg e]
        rfl
    rw [split, total_add, ih, total_one _ _ (h x (List.mem_cons_self _ _)), List.length_cons]

theorem count_from : ∀ d i : Nat, ((fins d).filter fun j => decide (i ≤ j.val)).length = d - i
  | 0, i => by simp [fins]
  | d + 1, 0 => by
    rw [List.filter_eq_self.2 (by simp), fins_length]
    rfl
  | d + 1, i + 1 => by
    have ih := count_from d i
    show ((0 :: (fins d).map Fin.succ).filter fun j => decide (i + 1 ≤ j.val)).length = _
    rw [List.filter_cons_of_neg (by simp), List.filter_map, List.length_map]
    have e : ((fun j : Fin (d + 1) => decide (i + 1 ≤ j.val)) ∘ Fin.succ) =
        fun j : Fin d => decide (i ≤ j.val) := by
      funext j
      simp
    rw [e, ih]
    omega

theorem total_down (d : Nat) : ∀ m, m ≤ d + 1 →
    2 * total (fun i => d - i) m = m * (2 * d + 1 - m)
  | 0, _ => by simp [total]
  | m + 1, h => by
    have ih := total_down d m (by omega)
    show 2 * (total _ m + (d - m)) = _
    rw [Nat.mul_add, ih]
    obtain ⟨k, rfl⟩ : ∃ k, d = m + k := ⟨d - m, by omega⟩
    rw [show 2 * (m + k) + 1 - m = m + 2 * k + 1 by omega,
      show 2 * (m + k) + 1 - (m + 1) = m + 2 * k by omega, show m + k - m = k by omega]
    rw [Nat.add_mul, Nat.mul_add m (m + 2 * k) 1]
    omega

theorem level_lengths [Listed P] {r : P → Nat} (small : ∀ p, r p ≤ d) :
    2 * total (fun i => (levelRule r d i).length) (d + 1) = d * (d + 1) + 2 * d + 2 * size P := by
  have e : (fun i => (levelRule r d i).length) = fun i =>
      ((fins d).filter fun j => decide (j.val + 1 = i)).length +
        ((d - i) + ((Listed.all : List P).filter fun p => decide (r p = i)).length) := by
    funext i
    unfold levelRule
    simp only [List.length_append, List.length_map, count_from]
  rw [e, total_add, total_add]
  have a := total_filter (fun j : Fin d => j.val + 1) (d + 1) (fins d) fun j _ => by
    show j.val + 1 < d + 1
    omega
  have b := total_filter r (d + 1) (Listed.all : List P) fun p _ => by have := small p; omega
  have c := total_down d (d + 1) (Nat.le_refl _)
  have c' : 2 * d + 1 - (d + 1) = d := by omega
  rw [fins_length] at a
  rw [c', Nat.mul_comm] at c
  have a' : total (fun i => ((fins d).filter fun j => decide (j.val + 1 = i)).length) (d + 1) = d :=
    a
  have b' : total (fun i => ((Listed.all : List P).filter fun p => decide (r p = i)).length)
      (d + 1) = size P := b
  rw [a', b', Nat.mul_add, Nat.mul_add, Nat.mul_comm 2 (total _ _), c]
  rw [Nat.mul_comm (d + 1) d]
  omega

theorem rules_count [Listed P] (Z : Puzzle P) {r : P → Nat} (small : ∀ p, r p ≤ d) :
    2 * (dropRules Z r d).length ≤ size P * (size P - 1) + 2 * (d + 1) ∧
      2 * excess (dropRules Z r d) ≤ d * (d + 1) + 2 * d + 2 * size P := by
  constructor
  · have a := couples_length (Listed.all : List P)
    have b : (apartRules Z r d).length ≤ (couples (Listed.all : List P)).length := by
      unfold apartRules
      rw [List.length_map]
      exact List.length_filter_le _ _
    unfold dropRules
    rw [List.length_append, List.length_map, List.length_range]
    show _ ≤ (Listed.all : List P).length * ((Listed.all : List P).length - 1) + _
    omega
  · have zero : ∀ F : List (Rule (P ⊕ Fin d)), (∀ c, c ∈ F → c.length ≤ 2) → excess F = 0 := by
      intro F
      induction F with
      | nil => exact fun _ => rfl
      | cons c F ih =>
        intro h
        have := h c (List.mem_cons_self _ _)
        have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        simp only [excess]
        omega
    have short : excess (apartRules Z r d) = 0 := zero _ fun c hc => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hc
      exact Nat.le_refl _
    have sum : ∀ m, excess ((List.range m).map (levelRule r d)) ≤
        total (fun i => (levelRule r d i).length) m := by
      intro m
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ih =>
        rw [List.range_succ, List.map_append, excess_append]
        show _ + ((levelRule r d m).length - 3 + 0) ≤ total _ m + (levelRule r d m).length
        omega
    have := sum (d + 1)
    have := level_lengths small
    unfold dropRules
    rw [excess_append, short]
    omega

end OneTimeParts
#print axioms OneTimeParts.rules_count
#print axioms OneTimeParts.rules_legal


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I J V H K D : Type} {d : Nat}

/-! ### The box -/

/-- **A box with `d` drops is the puzzle `Z`.** It is a closed box of loose solid blocks that can be
made. The plates `pin i` are the drops. A drop never comes up again, and this is the only house rule.
The player slides one part at a time by one cube. Every full arrangement is a good start. The ends
that we compare are the arrangements in `ready`, and every full arrangement can be brought to one of
them without changing the shown position (`Is.readies`). -/
def DropBox (d : Nat) (Z : Puzzle P) : Prop :=
  ∃ (V : Type) (B : Box V) (_ : Listed B.Part) (lo hi : Place) (pin : Fin d → V)
    (read : (V → Bool) → P) (ready : (V → Bool) → Prop), B.Made lo hi ∧
      Is (Box.Slides B (Pins pin)) (fun a => read (B.look a)) B.Fits
        (fun a => B.Fits a ∧ ready (B.look a)) Z

/-- The drops of any box are one-time parts. -/
theorem pins_use {B : Box V} (pin : Fin d → V) :
    Uses (Box.Slides B (Pins pin)) fun (i : Fin d) a => B.look a (pin i) where
  stays h i := h.2.2.2 i
  pays {a b} h := by
    obtain ⟨fa, fb, ⟨p, move⟩, _⟩ := h
    by_cases back : Pins pin (B.look b) (B.look a)
    · exact Or.inl ⟨fb, fa, ⟨p, slide_symm move⟩, back⟩
    · refine Or.inr (Classical.byContradiction fun no => back fun i hi => ?_)
      cases e : B.look a (pin i) with
      | true => rfl
      | false => exact absurd ⟨i, e, hi⟩ no

/-- **The box for a puzzle with at most `d` one-way moves in a solution.** Let `N` be the number of
positions. The box has `N` plates, `d` drops, some hidden plates and one rod for each rule. That is
at most `N (N - 1) / 2 + 3 N + d ^ 2 + 5 d + 1` parts. Each part is one connected block, and the box
is put together from above after one level cut. If the drops may be lifted again, then the same box is
the puzzle with every move made reversible. -/
theorem drop_box [Listed P] (o : P) {Z : Puzzle P} (h : AtMost d Z) :
    ∃ (K : Type) (_ : Listed K) (G : List (Rule ((P ⊕ Fin d) ⊕ K)))
      (read : (P ⊕ Fin d → Bool) → P) (ready : (P ⊕ Fin d → Bool) → Prop),
      (∀ c, c ∈ G → c.length ≤ 3) ∧
      2 * size (box G).Part ≤ size P * (size P - 1) + 6 * size P + 2 * d * (d + 5) + 2 ∧
      (∃ lo hi, (box G).Made lo hi) ∧
      (∀ a, (box G).Fits a → (∀ p, Whole (piece G a p)) ∧ Lifts (piece G a) Piece.turn) ∧
      Is (Box.Slides (box G) (Pins Sum.inr)) (fun a => read ((box G).look a)) (box G).Fits
        (fun a => (box G).Fits a ∧ ready ((box G).look a)) Z ∧
      Is (Box.Slides (box G) Free) (fun a => read ((box G).look a)) (box G).Fits (box G).Fits
        (both Z) := by
  have R := ranks h
  obtain ⟨K, inst, G, short, sizeK, sizeG, same⟩ :=
    short_rules (dropRules Z (rank Z d) d) (rules_sharp Z (rank Z d))
  rw [rules_legal] at same
  obtain ⟨one, _, made, parts⟩ := rules_box G short same
  have machine := machine_is o R
  refine ⟨K, inst, G, shown o (rank Z d), Settled o Z (rank Z d), short, ?_, ⟨_, _, made⟩,
    fun a fits => box_opens short fits, ?_, ?_⟩
  · obtain ⟨a, b⟩ := rules_count Z R.small
    rw [parts, size_sum, size_fin, sizeK, sizeG]
    have e : 2 * d * (d + 5) = 2 * (d * (d + 1)) + 8 * d := by
      rw [Nat.mul_assoc, Nat.mul_add d d 5, Nat.mul_add d d 1]
      omega
    rw [e]
    omega
  · have refl : ∀ x : P ⊕ Fin d → Bool, Pins Sum.inr x x := fun _ _ h => h
    constructor
    · exact fun a ha => ha.1
    · intro p
      obtain ⟨s, hs, e⟩ := machine.shows p
      obtain ⟨a, fits, reads⟩ := (one.positions s).1 hs.1
      have look : (box G).look a = s := look_of reads
      exact ⟨a, ⟨fits, by rw [look]; exact hs⟩, by rw [look]; exact e⟩
    · intro k a b ha hb
      exact (slides_iff one refl ha hb.1).trans
        (machine.same k _ _ (look_legal one ha).2 hb.2)
  · have free := lifted_is o R
    constructor
    · exact fun a ha => ha
    · intro p
      obtain ⟨s, hs, e⟩ := free.shows p
      obtain ⟨a, fits, reads⟩ := (one.positions s).1 hs
      exact ⟨a, fits, by rw [look_of reads]; exact e⟩
    · intro k a b ha hb
      exact (slides_iff one (fun _ => trivial) ha hb).trans
        (free.same k _ _ (look_legal one ha).2 (look_legal one hb).2)

/-- **How many drops a puzzle needs.** A finite puzzle is a box with `d` drops exactly when no
solution has more than `d` one-way moves. So the fewest drops are the most one-way moves in one
solution. -/
theorem drops_iff [Listed P] (o : P) (Z : Puzzle P) (d : Nat) : DropBox d Z ↔ AtMost d Z := by
  constructor
  · rintro ⟨V, B, _, lo, hi, pin, read, ready, _, same⟩
    exact drops_needed (pins_use pin) same
  · intro h
    obtain ⟨K, _, G, read, ready, _, _, ⟨lo, hi, made⟩, _, same, _⟩ := drop_box o h
    exact ⟨P ⊕ Fin d, box G, inferInstance, lo, hi, Sum.inr, read, ready, made, same⟩

/-- **Drops are enough exactly for the puzzles that never return.** A finite puzzle is a box with
finitely many drops if and only if no one-way move lies on a closed solution. -/
theorem some_drops_iff [Listed P] (o : P) (Z : Puzzle P) : (∃ d, DropBox d Z) ↔ ¬ Returns Z :=
  ⟨fun ⟨d, h⟩ back => no_bound back d ((drops_iff o Z d).1 h),
    fun h => ⟨_, (drops_iff o Z _).2 (bound_of_finite h)⟩⟩

/-! ### Three kinds of puzzles -/

/-- The box of `OneLatch.lean` with its latch is the puzzle `Z`. -/
def LatchBox (Z : Puzzle P) : Prop :=
  ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool),
    Becomes Latch σ name Z

theorem AtMost.mono {Z : Puzzle P} {e : Nat} (h : AtMost d Z) (le : d ≤ e) : AtMost e Z :=
  fun p m q r => Nat.le_trans (h p m q r) le

/-- **Every finite puzzle is of exactly one of three kinds.** The first kind has no one-way move, and
a box without any one-way part is enough. The second kind has one-way moves, but none of them lies on
a closed solution. Then drops are enough, and the fewest drops are the number `d`, the most one-way
moves in one solution. The third kind returns after a one-way move. Then no number of drops is
enough, and one latch is. -/
theorem three_kinds [Listed P] (o : P) (Z : Puzzle P) :
    (Z.Undoable ∧ ¬ Returns Z ∧ DropBox 0 Z) ∨
    (¬ Z.Undoable ∧ ¬ Returns Z ∧
      ∃ d, 0 < d ∧ (∃ p q, Final Z.move p d q) ∧ ∀ e, DropBox e Z ↔ d ≤ e) ∨
    (¬ Z.Undoable ∧ Returns Z ∧ (∀ d, ¬ DropBox d Z) ∧ LatchBox Z) := by
  by_cases undo : Z.Undoable
  · exact Or.inl ⟨undo, fun ⟨p, q, _, go, no, _⟩ => no (undo p q go),
      (drops_iff o Z 0).2 (none_iff.2 undo)⟩
  by_cases back : Returns Z
  · obtain ⟨n, name, σ, _, latch⟩ := every_puzzle o Z
    exact Or.inr (Or.inr ⟨undo, back, fun d h => no_bound back d ((drops_iff o Z d).1 h),
      ⟨n, name, σ, latch⟩⟩)
  refine Or.inr (Or.inl ⟨undo, back, ?_⟩)
  -- The largest number of one-way moves in a solution.
  have bound := bound_of_finite back
  obtain ⟨d, hd⟩ : ∃ d, d = top (fun m => ∃ p q, Final Z.move p m q) (size P - 1) := ⟨_, rfl⟩
  have has : ∃ p q, Final Z.move p d q := by
    rw [hd]
    exact top_has (Q := fun m => ∃ p q, Final Z.move p m q) ⟨o, o, .stay⟩ _
  have most : AtMost d Z := fun p m q r => by
    rw [hd]
    exact top_max (bound p m q r) ⟨p, q, r⟩
  refine ⟨d, ?_, has, fun e => ?_⟩
  · refine Nat.pos_of_ne_zero fun zero => undo (none_iff.1 (zero ▸ most))
  · rw [drops_iff o]
    exact ⟨fun h => let ⟨p, q, r⟩ := has; h p d q r, fun le => most.mono le⟩

end OneTimeParts
#print axioms OneTimeParts.drops_iff
#print axioms OneTimeParts.some_drops_iff
#print axioms OneTimeParts.three_kinds


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I J V H K D : Type} {d : Nat}

/-! ### Floors -/

/-- **Floors.** No solution has more than `d` one-way moves exactly when the positions can be put on
the floors `0` to `d` of a house as follows. A move that can be taken back stays on its floor, and
a one-way move is a trapdoor to a lower floor. -/
theorem floors_iff {Z : Puzzle P} : AtMost d Z ↔ ∃ floor : P → Nat, (∀ p, floor p ≤ d) ∧
    (∀ p q, Z.move p q → Z.move q p → floor q = floor p) ∧
    (∀ p q, Z.move p q → ¬ Z.move q p → floor q < floor p) := by
  constructor
  · intro h
    have R := ranks h
    refine ⟨fun p => d - rank Z d p, fun p => Nat.sub_le _ _, fun p q go back => ?_,
      fun p q go no => ?_⟩
    · show d - rank Z d q = d - rank Z d p
      rw [R.flat go back]
    · have := R.climbs go no
      have := R.small q
      show d - rank Z d q < d - rank Z d p
      omega
  · rintro ⟨floor, small, flat, falls⟩ p m q r
    have main : ∀ {m q}, Final Z.move p m q → m + floor q ≤ floor p := by
      intro m q r
      induction r with
      | stay => omega
      | free _ go back ih =>
        have := flat _ _ go back
        omega
      | final _ go no ih =>
        have := falls _ _ go no
        omega
    have := main r
    have := small p
    omega

/-- A puzzle in which every move leads to a lower floor is one-way without return. -/
theorem all_fall {Z : Puzzle P} (floor : P → Nat) (small : ∀ p, floor p ≤ d)
    (falls : ∀ p q, Z.move p q → floor q < floor p) : AtMost d Z :=
  floors_iff.2 ⟨floor, small, fun p q go back => by
    have := falls p q go
    have := falls q p back
    omega, fun p q go _ => falls p q go⟩

/-- The machine may jam, and it has finitely many one-time parts. Then no one-way move that can be
reached from the start lies on a closed solution. -/
theorem never_enough {step : S → S → Prop} {read : S → P} {gone : Fin d → S → Bool}
    (h : Uses step gone) {a : S} {Z : Puzzle P} (same : Tracks step read a Z) {k l : Nat} {p q : P}
    (reach : Z.Route (read a) k p) (go : Z.move p q) (no : ¬ Z.move q p) : ¬ Z.Route q l p := by
  intro back
  obtain ⟨m₀, r₀⟩ := final_of_route reach
  obtain ⟨m, r⟩ := final_of_route back
  have many : ∀ n, ∃ m, n ≤ m ∧ Final Z.move (read a) m p := by
    intro n
    induction n with
    | zero => exact ⟨m₀, Nat.zero_le _, r₀⟩
    | succ n ih =>
      obtain ⟨i, le, t⟩ := ih
      exact ⟨i + 1 + m, by omega, (t.final go no).trans r⟩
  obtain ⟨i, le, t⟩ := many (d + 1)
  have := drops_needed_weak h same t
  omega

/-- The fewest drops, when the largest number of one-way moves is known. -/
theorem fewest [Listed P] (o : P) {Z : Puzzle P} (most : AtMost d Z) {p q : P}
    (r : Final Z.move p d q) (e : Nat) : DropBox e Z ↔ d ≤ e := by
  rw [drops_iff o]
  exact ⟨fun h => h p d q r, most.mono⟩

/-- A puzzle that returns is a box with one latch, and with drops alone it is not. -/
theorem needs_latch [Listed P] (o : P) {Z : Puzzle P} (h : Returns Z) :
    (∀ d, ¬ DropBox d Z) ∧ LatchBox Z := by
  obtain ⟨n, name, σ, _, latch⟩ := every_puzzle o Z
  exact ⟨fun d b => no_bound h d ((drops_iff o Z d).1 b), n, name, σ, latch⟩

/-! ### Example: dominoes -/

/-- A row of `n` dominoes. Each one knocks over the next one. The position is the number of dominoes
that have fallen. -/
def Dominoes (n : Nat) : Puzzle (Fin (n + 1)) where
  move i j := j.val = i.val + 1
  changes i h := by omega

/-- **A row of `n` dominoes needs exactly `n` drops.** It has `n + 1` positions, so the bound in
`bound_of_finite` is reached. -/
theorem dominoes (n e : Nat) : DropBox e (Dominoes n) ↔ n ≤ e := by
  have most : AtMost n (Dominoes n) := all_fall (fun i => n - i.val) (fun i => Nat.sub_le _ _)
    fun i j (h : j.val = i.val + 1) => by
      show n - j.val < n - i.val
      omega
  have run : ∀ m (h : m < n + 1), Final (Dominoes n).move 0 m ⟨m, h⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => .stay
    | succ m ih =>
      exact fun h => .final (ih (by omega)) rfl fun (e : m = m + 1 + 1) => by omega
  exact fewest 0 most (run n (Nat.lt_succ_self n)) e

/-- The same row, and when all dominoes have fallen the player sets all of them up again in one
move. There are at least two dominoes. With two dominoes this is a ring of three one-way moves. -/
def Again (n : Nat) : Puzzle (Fin (n + 3)) where
  move i j := j.val = i.val + 1 ∨ (i.val = n + 2 ∧ j.val = 0)
  changes i h := by omega

/-- **Dominoes that are set up again need a latch.** No number of drops is enough. -/
theorem dominoes_again (n : Nat) : (∀ d, ¬ DropBox d (Again n)) ∧ LatchBox (Again n) := by
  refine needs_latch 0 ?_
  have run : ∀ m (h : m < n + 3), (Again n).Route 0 m ⟨m, h⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => .stay
    | succ m ih => exact fun h => .move (ih (by omega)) (Or.inl rfl)
  refine ⟨⟨n + 2, by omega⟩, 0, n + 2, Or.inr ⟨rfl, rfl⟩, ?_, run _ _⟩
  rintro (h | ⟨h, _⟩)
  · have h : n + 2 = 0 + 1 := h
    omega
  · have h : 0 = n + 2 := h
    omega

/-! ### Example: a breaking seal -/

/-- A take-apart puzzle with a paper seal. While the seal is whole the moves of `Z` are possible. In
the positions in `A` the player can break the seal. After that the moves of `Y` are possible. -/
def Sealed (Z Y : Puzzle P) (A : P → Prop) : Puzzle (P × Bool) where
  move a b := (a.2 = false ∧ b.2 = false ∧ Z.move a.1 b.1) ∨
    (a.2 = true ∧ b.2 = true ∧ Y.move a.1 b.1) ∨
    (a.2 = false ∧ b.2 = true ∧ b.1 = a.1 ∧ A a.1)
  changes := by
    rintro ⟨p, b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, k, _⟩)
    · exact Z.changes _ h
    · exact Y.changes _ h
    · exact absurd (h.symm.trans k) (by simp)

instance [Listed H] [Listed K] : Listed (H × K) :=
  ⟨Listed.all.bind fun h => Listed.all.map fun k => (h, k), fun (h, k) =>
    List.mem_bind.2 ⟨h, Listed.complete h, List.mem_map.2 ⟨k, Listed.complete k, rfl⟩⟩⟩

instance : Listed Bool := ⟨[false, true], by intro b; cases b <;> simp⟩

/-- **A seal that breaks is exactly one drop.** Before and after it every move can be taken back. -/
theorem breaking_seal [Listed P] {Z Y : Puzzle P} {A : P → Prop} (hz : Z.Undoable) (hy : Y.Undoable)
    {p : P} (hp : A p) (e : Nat) : DropBox e (Sealed Z Y A) ↔ 1 ≤ e := by
  have most : AtMost 1 (Sealed Z Y A) := by
    refine floors_iff.2 ⟨fun a => if a.2 then 0 else 1, fun a => ?_, ?_, ?_⟩
    · show (if a.2 then 0 else 1) ≤ 1
      split <;> omega
    · rintro ⟨p, a⟩ ⟨q, b⟩ go back
      cases a <;> cases b <;> simp [Sealed] at go back ⊢
    · rintro ⟨p, a⟩ ⟨q, b⟩ go no
      cases a <;> cases b <;> simp [Sealed] at go no ⊢
      · exact no (hz _ _ go)
      · exact no (hy _ _ go)
  refine fewest (p, false) most (p := (p, false)) (q := (p, true)) (.final .stay ?_ ?_) e
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hp⟩)
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by simp)

/-! ### Example: a coin maze with a trapdoor -/

theorem first_move {Z : Puzzle P} {a b c : P} {k : Nat} (go : Z.move a b) (r : Z.Route b k c) :
    Z.Route a (k + 1) c := by
  induction r with
  | stay => exact .move .stay go
  | move _ m ih => exact .move ih m

/-- The maze `Z` with one more way, a trapdoor from `p` to `q`. -/
def Trapdoor (Z : Puzzle P) (p q : P) (ne : p ≠ q) : Puzzle P where
  move a b := Z.move a b ∨ (a = p ∧ b = q)
  changes a h := h.elim (Z.changes a) fun h => ne (h.1.symm.trans h.2)

/-- **One trapdoor in a maze.** In the rest of the maze every move can be taken back. If no way leads
from the lower end of the trapdoor back to the upper end, then the maze needs exactly one drop. If
there is a way back, then no number of drops is enough, and one latch is. -/
theorem trapdoor [Listed P] {Z : Puzzle P} (hz : Z.Undoable) {p q : P} (ne : p ≠ q)
    (new : ¬ Z.move p q) :
    ((∀ k, ¬ Z.Route q k p) → ∀ e, DropBox e (Trapdoor Z p q ne) ↔ 1 ≤ e) ∧
    (∀ k, Z.Route q k p →
      (∀ d, ¬ DropBox d (Trapdoor Z p q ne)) ∧ LatchBox (Trapdoor Z p q ne)) := by
  have go : (Trapdoor Z p q ne).move p q := Or.inr ⟨rfl, rfl⟩
  have no : ¬ (Trapdoor Z p q ne).move q p := by
    rintro (h | ⟨h, _⟩)
    · exact new (hz _ _ h)
    · exact ne h.symm
  constructor
  · intro apart
    refine fewest p (floors_iff.2 ?_) (.final .stay go no)
    have up : ∀ a, ∃ n, n ≤ 1 ∧ (n = 1 ↔ ∃ k, Z.Route a k p) := fun a =>
      (Classical.em (∃ k, Z.Route a k p)).elim
        (fun h => ⟨1, Nat.le_refl _, fun _ => h, fun _ => rfl⟩)
        fun h => ⟨0, Nat.zero_le _, fun e => absurd e (by omega), fun r => absurd r h⟩
    obtain ⟨floor, hf⟩ := Classical.axiomOfChoice up
    have flat : ∀ a b, Z.move a b → floor b = floor a := by
      intro a b m
      have one : floor a = 1 ↔ floor b = 1 := by
        rw [(hf a).2, (hf b).2]
        exact ⟨fun ⟨k, r⟩ => ⟨k + 1, first_move (hz _ _ m) r⟩,
          fun ⟨k, r⟩ => ⟨k + 1, first_move m r⟩⟩
      have := (hf a).1
      have := (hf b).1
      omega
    refine ⟨floor, fun a => (hf a).1, ?_, ?_⟩
    · rintro a b (m | ⟨rfl, rfl⟩) back
      · exact flat a b m
      · exact absurd back no
    · rintro a b (m | ⟨rfl, rfl⟩) one
      · exact absurd (Or.inl (hz _ _ m)) one
      · have high : floor a = 1 := (hf a).2.2 ⟨0, .stay⟩
        have low : floor b ≠ 1 := fun e => let ⟨k, r⟩ := (hf b).2.1 e; apart k r
        have := (hf b).1
        omega
  · intro k r
    have keep : ∀ {a b : P} {m : Nat}, Z.Route a m b → (Trapdoor Z p q ne).Route a m b := by
      intro a b m r
      induction r with
      | stay => exact .stay
      | move _ m ih => exact .move ih (Or.inl m)
    exact needs_latch p ⟨p, q, k, go, no, keep r⟩

end OneTimeParts
#print axioms OneTimeParts.floors_iff
#print axioms OneTimeParts.never_enough
#print axioms OneTimeParts.dominoes
#print axioms OneTimeParts.dominoes_again
#print axioms OneTimeParts.breaking_seal
#print axioms OneTimeParts.trapdoor


namespace OneTimeParts
open PlatesOnRods OneLatch

variable {S P I J V H K D : Type} {d : Nat}

/-! ### Example: peg solitaire -/

/-- The number of pegs on a board with `n` holes. -/
def pegs {n : Nat} (s : Fin n → Bool) : Nat := (fins n).countP s

theorem pegs_succ {n : Nat} (s : Fin (n + 1) → Bool) :
    pegs s = (if s 0 = true then 1 else 0) + pegs fun i => s i.succ := by
  show List.countP s (0 :: (fins n).map Fin.succ) = _
  rw [List.countP_cons, List.countP_map, Nat.add_comm]
  rfl

/-- One more peg. -/
theorem one_more : ∀ {n : Nat} {s t : Fin n → Bool} (i : Fin n), s i = false → t i = true →
    (∀ j, j ≠ i → s j = t j) → pegs t = pegs s + 1
  | 0, _, _, i, _, _, _ => i.elim0
  | n + 1, s, t, i, hs, ht, rest => by
    rw [pegs_succ, pegs_succ]
    cases i using Fin.cases with
    | zero =>
      have e : (fun i : Fin n => s i.succ) = fun i => t i.succ :=
        funext fun j => rest _ (Fin.succ_ne_zero j)
      rw [hs, ht, e]
      simp
      omega
    | succ i =>
      have := one_more (s := fun i => s i.succ) (t := fun i => t i.succ) i hs ht
        fun j hj => rest _ fun e => hj (Fin.succ_inj.1 e)
      rw [this, rest 0 (Fin.succ_ne_zero i).symm]
      omega

theorem pegs_le {n : Nat} (s : Fin n → Bool) : pegs s ≤ n := by
  have h := List.countP_le_length s (l := fins n)
  rwa [fins_length] at h

/-- The same pegs, but a peg is put into the hole `i` or taken out of it. -/
def put {n : Nat} (s : Fin n → Bool) (i : Fin n) (b : Bool) (j : Fin n) : Bool :=
  if j = i then b else s j

theorem put_out {n : Nat} {s : Fin n → Bool} {i : Fin n} (h : s i = true) :
    pegs s = pegs (put s i false) + 1 :=
  one_more i (if_pos rfl) h fun _ hj => if_neg hj

theorem put_in {n : Nat} {s : Fin n → Bool} {i : Fin n} (h : s i = false) :
    pegs (put s i true) = pegs s + 1 :=
  one_more i h (if_pos rfl) fun _ hj => (if_neg hj).symm

/-- The peg in `a` jumps over the peg in `b` into `c`, and the peg in `b` is taken away. -/
def jump {n : Nat} (s : Fin n → Bool) (a b c : Fin n) : Fin n → Bool :=
  put (put (put s a false) b false) c true

/-- Peg solitaire on any board with `n` holes. `line a b c` says that a peg can jump from `a` over `b`
into `c`. A position is a set of holes with pegs. -/
def Solitaire {n : Nat} (line : Fin n → Fin n → Fin n → Prop) : Puzzle (Fin n → Bool) where
  move s t := ∃ a b c, line a b c ∧ a ≠ b ∧ s a = true ∧ s b = true ∧ s c = false ∧ t = jump s a b c
  changes := by
    rintro s ⟨a, b, c, _, _, _, _, empty, e⟩
    have h := congrFun e c
    simp only [jump, put, if_pos] at h
    rw [empty] at h
    exact Bool.noConfusion h

/-- A jump removes one peg. Before it one hole is empty, and after it one peg is left. -/
theorem jump_pegs {n : Nat} {line : Fin n → Fin n → Fin n → Prop} {s t : Fin n → Bool}
    (h : (Solitaire line).move s t) : pegs s = pegs t + 1 ∧ pegs s + 1 ≤ n ∧ 1 ≤ pegs t := by
  obtain ⟨a, b, c, _, ne, ha, hb, hc, rfl⟩ := h
  have ca : c ≠ a := fun e => by rw [e, ha] at hc; exact Bool.noConfusion hc
  have cb : c ≠ b := fun e => by rw [e, hb] at hc; exact Bool.noConfusion hc
  have b1 : put s a false b = true := (if_neg ne.symm).trans hb
  have c1 : put (put s a false) b false c = false := (if_neg cb).trans ((if_neg ca).trans hc)
  have h1 := put_out ha
  have h2 := put_out b1
  have h3 := put_in c1
  have h4 := put_in hc
  have h5 := pegs_le (put s c true)
  show pegs s = pegs (put (put (put s a false) b false) c true) + 1 ∧ _ ∧
    1 ≤ pegs (put (put (put s a false) b false) c true)
  omega

/-- **Every jump is one-way, and the pegs count the jumps.** -/
theorem jumps {n : Nat} {line : Fin n → Fin n → Fin n → Prop} {s t : Fin n → Bool} {m : Nat}
    (r : Final (Solitaire line).move s m t) :
    m + pegs t = pegs s ∧ (m = 0 ∨ (pegs s + 1 ≤ n ∧ 1 ≤ pegs t)) := by
  induction r with
  | stay => exact ⟨Nat.zero_add _, Or.inl rfl⟩
  | free _ go back _ =>
    have := (jump_pegs go).1
    have := (jump_pegs back).1
    omega
  | final _ go _ ih =>
    have := jump_pegs go
    omega

/-- **Peg solitaire never needs more than `n - 2` drops on a board with `n` holes.** -/
theorem solitaire_most {n : Nat} (line : Fin n → Fin n → Fin n → Prop) :
    AtMost (n - 2) (Solitaire line) := by
  intro p m q r
  have := jumps r
  omega

/-- All positions of `n` holes. -/
def boards : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (boards n).bind fun s =>
    [fun i => i.cases false s, fun i => i.cases true s]

theorem boards_complete : ∀ (n : Nat) (s : Fin n → Bool), s ∈ boards n
  | 0, s => by
    rw [show s = fun _ => false from funext fun i => i.elim0]
    exact List.mem_cons_self _ _
  | n + 1, s => by
    refine List.mem_bind.2 ⟨fun i => s i.succ, boards_complete n _, ?_⟩
    have e : ∀ b, s 0 = b → s = fun i => i.cases b fun i => s i.succ := by
      intro b h
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ i => rfl
    cases h : s 0 with
    | false => exact (e _ h) ▸ List.mem_cons_self _ _
    | true => exact (e _ h) ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _)

instance (n : Nat) : Listed (Fin n → Bool) := ⟨boards n, boards_complete n⟩

/-- The place of a hole on the English board with 33 holes. The holes are counted row by row. The
rows have 3, 3, 7, 7, 7, 3 and 3 holes. -/
def place (i : Nat) : Nat × Nat :=
  if i < 6 then (i / 3, i % 3 + 2)
  else if i < 27 then ((i - 6) / 7 + 2, (i - 6) % 7)
  else ((i - 27) / 3 + 5, (i - 27) % 3 + 2)

/-- Three numbers in order, up or down. -/
def inOrder (a b c : Nat) : Bool := (a + 1 == b && b + 1 == c) || (c + 1 == b && b + 1 == a)

/-- Three holes of the English board in a line, next to each other. -/
def english (a b c : Fin 33) : Bool :=
  let (r, u) := place a
  let (s, v) := place b
  let (t, w) := place c
  (r == s && s == t && inOrder u v w) || (u == v && v == w && inOrder r s t)

/-- Checks a list of jumps. -/
def good {n : Nat} (line : Fin n → Fin n → Fin n → Bool) :
    (Fin n → Bool) → List (Fin n × Fin n × Fin n) → Bool
  | _, [] => true
  | s, (a, b, c) :: l => line a b c && !decide (a = b) && s a && s b && !s c &&
      good line (jump s a b c) l

theorem good_final {n : Nat} (line : Fin n → Fin n → Fin n → Bool) :
    ∀ (l : List (Fin n × Fin n × Fin n)) (s : Fin n → Bool), good line s l = true →
      ∃ t, Final (Solitaire fun a b c => line a b c = true).move s l.length t
  | [], s, _ => ⟨s, .stay⟩
  | (a, b, c) :: l, s, h => by
    simp only [good, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨hl, ne⟩, ha⟩, hb⟩, hc⟩, rest⟩ := h
    obtain ⟨t, r⟩ := good_final line l _ rest
    have go : (Solitaire fun a b c => line a b c = true).move s (jump s a b c) :=
      ⟨a, b, c, hl, ne, ha, hb, hc, rfl⟩
    have first := (Final.final .stay go fun back => by
      have := (jump_pegs go).1
      have := (jump_pegs back).1
      omega).trans r
    refine ⟨t, ?_⟩
    rwa [List.length_cons, Nat.add_comm, ← Nat.zero_add 1]

/-- A solution of the English board. All holes but the middle one have pegs at the start. -/
def solution : List (Fin 33 × Fin 33 × Fin 33) :=
  [(4, 9, 16), (7, 8, 9), (0, 3, 8), (2, 1, 0), (9, 8, 7), (6, 7, 8), (10, 5, 2), (12, 11, 10),
    (15, 8, 3), (0, 3, 8), (13, 14, 15), (15, 8, 3), (17, 16, 15), (19, 18, 17), (17, 10, 5),
    (2, 5, 10), (22, 15, 8), (3, 8, 15), (20, 21, 22), (23, 22, 21), (29, 24, 17), (26, 25, 24),
    (30, 27, 22), (15, 22, 27), (32, 31, 30), (30, 27, 22), (21, 22, 23), (23, 24, 25),
    (10, 17, 24), (25, 24, 23), (28, 23, 16)]

/-- Peg solitaire on the English board. -/
def English : Puzzle (Fin 33 → Bool) := Solitaire fun a b c => english a b c = true

set_option maxRecDepth 100000 in
theorem solution_good : good english (fun i => !decide (i = 16)) solution = true := by decide

/-- **Peg solitaire on the English board needs exactly 31 drops.** The classical solution from 32 pegs
to one peg has 31 jumps, each jump is one-way, and no game on this board is longer. -/
theorem english_board (e : Nat) : DropBox e English ↔ 31 ≤ e := by
  obtain ⟨t, r⟩ := good_final english solution _ solution_good
  exact fewest (fun _ => false) (solitaire_most _) r e

end OneTimeParts
#print axioms OneTimeParts.jumps
#print axioms OneTimeParts.solitaire_most
#print axioms OneTimeParts.english_board
