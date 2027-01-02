-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One knob and a few snapping parts play every finite puzzle.

Prepend `Motion.lean`.

The player has one knob and turns it up or down. Inside there are parts with two places, down and
up. A part snaps up when the knob has come far enough, and it snaps back later, when the knob has
gone back far enough. So it remembers something (a hysteresis element, or hysteron). Parts can be
joined by springs. A part that is up then makes it easier or harder for another part to snap.

What is proved:

* `one_knob`. Take two-place snapping parts, join them in pairs by springs and drive all of them
  with one knob. Such machines can do exactly what finite mechanisms can do, no more and no less.
* `every_puzzle`. Every finite puzzle with N positions, also with one-way moves, is such a machine
  with at most 3 N (N + 2) parts. The number of moves is the same. The player chooses a move by how
  far the knob is turned up before it is turned back.
* `loud_knob`. Now forbid hidden snaps. Every snap has to change what is seen, and each notch of the
  knob has one outcome. Then one knob plays exactly the finite puzzles in which no position has more
  than two moves and every position leads to one with at most one move. Six parts for each position
  are enough.
* `stroke_counter`. At most 6 m parts count full strokes of the knob from 0 to m - 1 and then
  begin again.
* `return_point` and `ends_decide`. If parts only help each other, going back to a turning point
  brings back the whole pose. Only the two ends of a tour count (return point memory).
* `no_counting`. So parts that only help each other can't count strokes. Some have to hinder others.
* `occurs_iff`, `all_occur_iff`, `chain_occurs_iff`. For parts without springs: which poses come up,
  when all 2^n of them do, and when only n + 1 do.

How the machine works. Each place of the plan has one part, and exactly one of these is up at rest.
Between a place and its next place sits a go-between. When the knob comes far enough, four snaps
follow by themselves. The go-between snaps up, the old part is pushed down, the new part snaps up
and the go-between is pushed down. At every moment exactly one part wants to snap, so no race can
spoil
it (`Plan.avalanche`). The springs push equally in both directions, as real springs do. The energy
comes from the hand on the knob. The knob pushes some parts up and others down when it is raised, as
a lever with two arms does.

What was known. Return point memory for helping parts is due to Sethna, Dahmen and others,
Hysteresis and hierarchies (1993, https://arxiv.org/abs/cond-mat/9210018).
Terzi and Mungan (2020, https://arxiv.org/abs/2001.08486) count the poses of independent parts. The
number is that of the increasing subsequences of a permutation made from the thresholds. Parts that
count strokes were found by Keim and Paulsen (2021, https://arxiv.org/abs/2101.01240). Meulblok and
van Hecke (2025, https://arxiv.org/abs/2505.09517) report that a period of two strokes or more needs
at least three parts, and at least four if the links are mutual. There the knob pushes all parts the
same way, and here some are pushed the other way. Sima and
Orponen (2001, https://doi.org/10.1162/089976600300014791) show for symmetric analog neural networks
that an outside clock is enough for universal computing. The knob plays the part of that clock. No
earlier source for `one_knob`, `every_puzzle` or `loud_knob` was found in a short search.

What is not covered. Forces are ideal whole numbers. Many of them are large and the differences that
matter are small, so a real machine has to be built with care. Snaps are instant and have no swing.
Parts are not shown as solids. At the start the machine rests in a pose from a given list. For one
start position from which all others can be reached, one pose is enough. The numbers of parts are
upper bounds. They are not claimed to be the least.
-/

namespace OneKnob
open Motion

variable {P V X : Type}

/-! ### Snapping parts under one knob -/

/-- Which parts are up. -/
abbrev Pose (V : Type) := V → Bool

/-- Snapping parts under one knob. `rises h s i` says that the part `i`, when it is down, snaps up
if the knob is at `h` and the parts stand as in `s`. `falls h s i` says that it snaps down when it
is up. -/
structure Snaps (V : Type) where
  rises : Int → Pose V → V → Prop
  falls : Int → Pose V → V → Prop

/-- One part snaps while the knob rests at `h`. -/
def Snaps.Snap (S : Snaps V) (h : Int) (s t : Pose V) : Prop :=
  ∃ i, (∀ j, j ≠ i → t j = s j) ∧
    ((s i = false ∧ t i = true ∧ S.rises h s i) ∨ (s i = true ∧ t i = false ∧ S.falls h s i))

/-- Parts snap one after the other while the knob rests at `h`, in any order. -/
inductive Snaps.Run (S : Snaps V) (h : Int) (s : Pose V) : Pose V → Prop
  | rest : S.Run h s s
  | snap {t u} : S.Run h s t → S.Snap h t u → S.Run h s u

/-- No part wants to snap. -/
def Snaps.Still (S : Snaps V) (h : Int) (s : Pose V) : Prop :=
  ∀ i, (s i = false → ¬ S.rises h s i) ∧ (s i = true → ¬ S.falls h s i)

theorem Snaps.Still.no_snap {S : Snaps V} {h : Int} {s t : Pose V} (q : S.Still h s) :
    ¬ S.Snap h s t := by
  intro ⟨i, _, c⟩
  rcases c with ⟨a, _, r⟩ | ⟨a, _, r⟩
  · exact (q i).1 a r
  · exact (q i).2 a r

theorem Snaps.Run.head {S : Snaps V} {h : Int} {s t : Pose V} (r : S.Run h s t) :
    t = s ∨ ∃ u, S.Snap h s u ∧ S.Run h u t := by
  induction r with
  | rest => exact .inl rfl
  | @snap t u _ c ih =>
    rcases ih with rfl | ⟨v, a, b⟩
    · exact .inr ⟨u, c, .rest⟩
    · exact .inr ⟨v, a, .snap b c⟩

theorem Snaps.Run.trans {S : Snaps V} {h : Int} {s t u : Pose V} (a : S.Run h s t)
    (b : S.Run h t u) : S.Run h s u := by
  induction b with
  | rest => exact a
  | snap _ c ih => exact .snap ih c

/-- A pose at rest stays. -/
theorem Snaps.Still.stays {S : Snaps V} {h : Int} {s t : Pose V} (q : S.Still h s)
    (r : S.Run h s t) : t = s := by
  rcases r.head with e | ⟨_, c, _⟩
  · exact e
  · exact absurd c q.no_snap

/-- The knob is turned to and fro and stays between `a` and `b`. After each turn the parts snap
until all rest. A turn may be as small or as large as the player likes. -/
inductive Snaps.Tour (S : Snaps V) (a b : Int) (h : Int) (s : Pose V) : Int → Pose V → Prop
  | rest : S.Tour a b h s h s
  | turn {g g' t u} : S.Tour a b h s g t → a ≤ g' → g' ≤ b → S.Run g' t u → S.Still g' u →
      S.Tour a b h s g' u

theorem Snaps.Tour.trans {S : Snaps V} {a b h g k : Int} {s t u : Pose V}
    (x : S.Tour a b h s g t) (y : S.Tour a b g t k u) : S.Tour a b h s k u := by
  induction y with
  | rest => exact x
  | turn _ l m r q ih => exact .turn ih l m r q

/-! ### Parts that help each other forget -/

/-- Every part that is up in `s` is up in `t`. -/
def Below (s t : Pose V) : Prop := ∀ i, s i = true → t i = true

/-- **Parts that only help each other.** A higher knob and more parts up make it easier for every
part to snap up and harder to snap down. -/
structure Snaps.Helping (S : Snaps V) : Prop where
  rises : ∀ {h g s t i}, h ≤ g → Below s t → S.rises h s i → S.rises g t i
  falls : ∀ {h g s t i}, h ≤ g → Below s t → S.falls g t i → S.falls h s i

/-- No passing from below. -/
theorem Snaps.Helping.under {S : Snaps V} (H : S.Helping) {h g : Int} {s s' t : Pose V}
    (le : h ≤ g) (b : Below s t) (q : S.Still g t) (r : S.Run h s s') : Below s' t := by
  induction r with
  | rest => exact b
  | @snap u v _ c ih =>
    obtain ⟨i, same, c⟩ := c
    intro j hj
    by_cases e : j = i
    · subst e
      rcases c with ⟨_, _, r⟩ | ⟨_, x, _⟩
      · cases y : t j
        · exact absurd (H.rises le ih r) ((q j).1 y)
        · rfl
      · rw [x] at hj; cases hj
    · exact ih j (by rw [← same j e]; exact hj)

/-- No passing from above. -/
theorem Snaps.Helping.over {S : Snaps V} (H : S.Helping) {h g : Int} {s t t' : Pose V}
    (le : h ≤ g) (b : Below s t) (q : S.Still h s) (r : S.Run g t t') : Below s t' := by
  induction r with
  | rest => exact b
  | @snap u v _ c ih =>
    obtain ⟨i, same, c⟩ := c
    intro j hj
    by_cases e : j = i
    · subst e
      rcases c with ⟨_, x, _⟩ | ⟨_, _, r⟩
      · exact x
      · exact absurd (H.falls le ih r) ((q j).2 hj)
    · rw [same j e]; exact ih j hj

theorem Snaps.Helping.tour_over {S : Snaps V} (H : S.Helping) {a b g : Int} {s t : Pose V}
    (q : S.Still a s) (w : S.Tour a b a s g t) : Below s t := by
  induction w with
  | rest => exact fun _ h => h
  | turn _ l _ r _ ih => exact H.over l ih q r

theorem Snaps.Helping.tour_under {S : Snaps V} (H : S.Helping) {a b g h : Int} {s t z : Pose V}
    (q : S.Still b z) (x : Below s z) (w : S.Tour a b h s g t) : Below t z := by
  induction w with
  | rest => exact x
  | turn _ _ m r _ ih => exact H.under m ih q r

theorem Snaps.Tour.still {S : Snaps V} {a b h g : Int} {s t : Pose V} (q : S.Still h s)
    (w : S.Tour a b h s g t) : S.Still g t := by
  cases w with
  | rest => exact q
  | turn _ _ _ _ z => exact z

theorem Below.antisymm {s t : Pose V} (a : Below s t) (b : Below t s) : s = t := by
  funext i
  cases x : s i <;> cases y : t i <;> first | rfl | skip
  · rw [b i y] at x; cases x
  · rw [a i x] at y; cases y

/-- **Only the two ends of the tour count.** Take parts that only help each other, at rest with
the knob at `a`. Turn the knob to and fro between `a` and `b` in any way and end at `b`. The parts
then always stand in the same pose, whatever the way and whatever the order of the snaps. -/
theorem ends_decide {S : Snaps V} (H : S.Helping) {a b : Int} {s t t' : Pose V}
    (q : S.Still a s) (w : S.Tour a b a s b t) (w' : S.Tour a b a s b t') : t = t' :=
  Below.antisymm (H.tour_under (w'.still q) (H.tour_over q w') w)
    (H.tour_under (w.still q) (H.tour_over q w) w')

/-- The same with the knob coming down to the lower end. -/
theorem ends_decide_down {S : Snaps V} (H : S.Helping) {a b : Int} {s t t' : Pose V}
    (q : S.Still b s) (w : S.Tour a b b s a t) (w' : S.Tour a b b s a t') : t = t' := by
  have low : ∀ {g u}, S.Tour a b b s g u → Below u s := fun x =>
    H.tour_under q (fun _ h => h) x
  have high : ∀ {g u z}, S.Still a z → Below z s → S.Tour a b b s g u → Below z u := by
    intro g u z qz bz x
    induction x with
    | rest => exact bz
    | turn _ l _ r _ ih => exact H.over l ih qz r
  exact Below.antisymm (high (w.still q) (low w) w') (high (w'.still q) (low w') w)

/-- **Return point memory.** The knob came up from `a` and turned back at `b`. Whatever is done
between `a` and `b`, as soon as the knob is at `b` again every part stands as it stood there. -/
theorem return_point {S : Snaps V} (H : S.Helping) {a b : Int} {s t u : Pose V}
    (q : S.Still a s) (w : S.Tour a b a s b t) (x : S.Tour a b b t b u) : u = t :=
  (ends_decide H q w (w.trans x)).symm

/-- **Parts that only help each other can't count strokes.** From the first stroke on, every
further stroke between the same two ends does the same. -/
theorem no_counting {S : Snaps V} (H : S.Helping) {a b : Int} {s t s₁ t₁ s₂ : Pose V}
    (q : S.Still a s) (u₀ : S.Tour a b a s b t) (d₀ : S.Tour a b b t a s₁)
    (u₁ : S.Tour a b a s₁ b t₁) (d₁ : S.Tour a b b t₁ a s₂) : t₁ = t ∧ s₂ = s₁ := by
  have e := return_point H q u₀ (d₀.trans u₁)
  subst e
  exact ⟨rfl, ends_decide_down H (u₀.still q) d₁ d₀⟩

/-! ### Parts that don't know of each other -/

/-- Independent snapping parts. The part `i` snaps up when the knob reaches `hi i` and down when it
comes back to `lo i`. -/
def alone (lo hi : V → Int) : Snaps V := ⟨fun h _ i => hi i ≤ h, fun h _ i => h ≤ lo i⟩

theorem alone_helping (lo hi : V → Int) : (alone lo hi).Helping :=
  ⟨fun l _ r => Int.le_trans r l, fun l _ r => Int.le_trans l r⟩

/-- Where the independent parts stand after the knob has come to `g`. -/
noncomputable def after (lo hi : V → Int) (g : Int) (s : Pose V) : Pose V := fun i =>
  open Classical in if g ≤ lo i then false else if hi i ≤ g then true else s i

theorem after_still {lo hi : V → Int} (gap : ∀ i, lo i < hi i) (g : Int) (s : Pose V) :
    (alone lo hi).Still g (after lo hi g s) := by
  intro i
  have := gap i
  constructor <;> intro e r <;> simp only [after, alone] at e r <;> split at e
  · omega
  · simp [r] at e
  · cases e
  · omega

open Classical in
theorem after_run {lo hi : V → Int} (gap : ∀ i, lo i < hi i) {l : List V} (all : ∀ i, i ∈ l)
    (g : Int) (s : Pose V) : (alone lo hi).Run g s (after lo hi g s) := by
  have key : ∀ l : List V, (alone lo hi).Run g s
      (fun i => if i ∈ l then after lo hi g s i else s i) := by
    intro l
    induction l with
    | nil => simpa using Snaps.Run.rest
    | cons a l ih =>
      have same : ∀ j, j ≠ a → (if j ∈ a :: l then after lo hi g s j else s j) =
          (if j ∈ l then after lo hi g s j else s j) := by
        intro j ne; simp [ne]
      by_cases e : (if a ∈ l then after lo hi g s a else s a) = after lo hi g s a
      · have : (fun i => if i ∈ a :: l then after lo hi g s i else s i) =
            (fun i => if i ∈ l then after lo hi g s i else s i) := by
          funext j
          by_cases ne : j = a
          · subst ne; simp [e]
          · exact same j ne
        rw [this]; exact ih
      · have al : a ∉ l := fun x => e (by simp [x])
        refine .snap ih ⟨a, same, ?_⟩
        simp only [al, if_false, List.mem_cons, true_or, if_true] at e ⊢
        have := gap a
        simp only [after, alone] at e ⊢
        by_cases x : g ≤ lo a
        · simp only [x, if_true] at e ⊢
          exact .inr ⟨by cases h : s a <;> simp_all, trivial, trivial⟩
        · by_cases y : hi a ≤ g
          · simp only [x, y, if_true, if_false] at e ⊢
            exact .inl ⟨by cases h : s a <;> simp_all, trivial, trivial⟩
          · simp [x, y] at e
  have := key l
  simpa [all] using this

/-- A part keeps its place while the knob is strictly between its two thresholds. -/
theorem alone_keeps {lo hi : V → Int} {g : Int} {s t : Pose V} {i : V}
    (r : (alone lo hi).Run g s t) (a : lo i < g) (b : g < hi i) : t i = s i := by
  induction r with
  | rest => rfl
  | snap _ c ih =>
    obtain ⟨j, same, c⟩ := c
    by_cases e : i = j
    · subst e
      rcases c with ⟨_, _, r⟩ | ⟨_, _, r⟩ <;> simp only [alone] at r <;> omega
    · rw [same i e, ih]

/-- The pose `s` comes up at some time. At the start all parts are down and the knob is below all
thresholds. -/
def Occurs (lo hi : V → Int) (s : Pose V) : Prop :=
  ∃ a b g, (∀ i, a < lo i) ∧ (alone lo hi).Tour a b a (fun _ => false) g s

private theorem least_of {l : List V} {Q : V → Prop} (f : V → Int) (ex : ∃ i, i ∈ l ∧ Q i) :
    ∃ i, i ∈ l ∧ Q i ∧ ∀ j, j ∈ l → Q j → f i ≤ f j := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := ex; cases h
  | cons a l ih =>
    by_cases h : ∃ i, i ∈ l ∧ Q i
    · obtain ⟨i, m, q, le⟩ := ih h
      by_cases c : Q a ∧ f a ≤ f i
      · refine ⟨a, List.mem_cons_self _ _, c.1, fun j mj qj => ?_⟩
        rcases List.mem_cons.1 mj with rfl | mj
        · exact Int.le_refl _
        · exact Int.le_trans c.2 (le j mj qj)
      · refine ⟨i, List.mem_cons_of_mem _ m, q, fun j mj qj => ?_⟩
        rcases List.mem_cons.1 mj with rfl | mj
        · have := not_and.1 c qj; omega
        · exact le j mj qj
    · obtain ⟨i, m, q⟩ := ex
      rcases List.mem_cons.1 m with rfl | m
      · refine ⟨i, List.mem_cons_self _ _, q, fun j mj qj => ?_⟩
        rcases List.mem_cons.1 mj with rfl | mj
        · exact Int.le_refl _
        · exact absurd ⟨j, mj, qj⟩ h
      · exact absurd ⟨i, m, q⟩ h

open Classical in
/-- Every pose that respects the order is reached by smaller and smaller swings. `W` holds the
parts that are still to be settled. All of them are up. -/
private theorem reach_down {lo hi : V → Int} (gap : ∀ i, lo i < hi i) {l : List V}
    (all : ∀ i, i ∈ l) {a b : Int} (ha : ∀ i, a < lo i) (hb : ∀ i, hi i < b) {S : Pose V}
    (down : ∀ i j, lo j ≤ lo i → hi j ≤ hi i → S i = true → S j = true) :
    ∀ (n : Nat) (W : List V), W.length ≤ n → ∀ (h : Int) (s : Pose V),
      (∀ i, i ∉ W → s i = S i) → (∀ i, i ∈ W → s i = true) →
      (∀ i, i ∉ W → S i = true → ∀ j, j ∈ W → lo i < lo j) →
      (∀ i, i ∉ W → S i = false → ∀ j, j ∈ W → hi j < hi i) →
      ∃ g, (alone lo hi).Tour a b h s g S := by
  intro n
  induction n with
  | zero =>
    intro W len h s out _ _ _
    have : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have : s = S := funext fun i => out i (List.not_mem_nil _)
    subst this
    exact ⟨h, .rest⟩
  | succ n ih =>
    intro W len h s out up low high
    by_cases ex : ∃ j, j ∈ W ∧ S j = false
    case neg =>
      have : s = S := funext fun i => by
        by_cases m : i ∈ W
        · rw [up i m]
          cases e : S i
          · exact absurd ⟨i, m, e⟩ ex
          · rfl
        · exact out i m
      subst this
      exact ⟨h, .rest⟩
    case pos =>
      obtain ⟨j, mj, Sj, le⟩ := least_of lo ex
      have step1 : (alone lo hi).Tour a b h s (lo j) (after lo hi (lo j) s) :=
        .turn .rest (by have := ha j; omega) (by have := gap j; have := hb j; omega)
          (after_run gap all _ _) (after_still gap _ _)
      have inW : ∀ i, i ∈ W → after lo hi (lo j) s i = if lo j ≤ lo i then false else true := by
        intro i m
        simp [after, up i m]
      have outW : ∀ i, i ∉ W → after lo hi (lo j) s i = S i := by
        intro i m
        have gj := gap j
        cases e : S i
        · have := high i m e j mj
          have : ¬ hi i ≤ lo j := by omega
          simp [after, out i m, e, this]
        · have := low i m e j mj
          have : ¬ lo j ≤ lo i := by omega
          simp [after, out i m, e, this]
      by_cases ex' : ∃ i, i ∈ W ∧ (S i = true ∧ lo j ≤ lo i)
      case neg =>
        have e : after lo hi (lo j) s = S := funext fun i => by
          by_cases m : i ∈ W
          · rw [inW i m]
            cases e : S i
            · simp [le i m e]
            · have : ¬ lo j ≤ lo i := fun x => ex' ⟨i, m, e, x⟩
              simp [this]
          · exact outW i m
        rw [e] at step1
        exact ⟨_, step1⟩
      case pos =>
        obtain ⟨i, mi, ⟨Si, li⟩, top⟩ := least_of (fun i => - hi i) ex'
        have past : hi i < hi j := by
          refine Int.not_le.1 fun x => ?_
          rw [down i j li x Si] at Sj; cases Sj
        have step2 := Snaps.Tour.turn step1 (by have := ha i; have := gap i; omega)
          (by have := hb i; omega) (after_run gap all (hi i) _) (after_still gap (hi i) _)
        have gi := gap i
        let W' := W.filter fun k => decide (lo j ≤ lo k ∧ hi k ≤ hi i)
        have mem : ∀ k, k ∈ W' ↔ k ∈ W ∧ (lo j ≤ lo k ∧ hi k ≤ hi i) := fun k => by
          simp [W', List.mem_filter]
        have short : W'.length ≤ n := by
          have sub : W'.length < W.length := by
            have le := List.length_filter_le (fun k => decide (lo j ≤ lo k ∧ hi k ≤ hi i)) W
            refine Nat.lt_of_le_of_ne le fun e => ?_
            have := List.filter_length_eq_length.1 e j mj
            simp at this
            omega
          omega
        have outW' : ∀ k, k ∈ W → k ∉ W' →
            (S k = true ∧ lo k < lo j) ∨ (S k = false ∧ lo j ≤ lo k ∧ hi i < hi k) := by
          intro k m m'
          by_cases x : lo j ≤ lo k
          · have y : ¬ hi k ≤ hi i := fun y => m' ((mem k).2 ⟨m, x, y⟩)
            refine .inr ⟨?_, x, by omega⟩
            cases e : S k
            · rfl
            · have := top k m ⟨e, x⟩; omega
          · refine .inl ⟨?_, by omega⟩
            cases e : S k
            · exact absurd (le k m e) x
            · rfl
        refine (ih W' short (hi i) (after lo hi (hi i) (after lo hi (lo j) s)) ?_ ?_ ?_ ?_).elim
          fun g w => ⟨g, step2.trans w⟩
        · intro k m'
          by_cases m : k ∈ W
          · rcases outW' k m m' with ⟨e, x⟩ | ⟨e, x, y⟩
            · have a1 : ¬ lo j ≤ lo k := by omega
              have a2 : ¬ hi i ≤ lo k := by omega
              rw [after, inW k m]; simp [a1, a2, e]
            · have a2 : ¬ hi k ≤ hi i := by omega
              rw [after, inW k m]; simp [x, a2, e]
          · rw [after, outW k m]
            cases e : S k
            · have := high k m e i mi
              have : ¬ hi k ≤ hi i := by omega
              simp [this]
            · have := low k m e i mi
              have : ¬ hi i ≤ lo k := by omega
              simp [this]
        · intro k m'
          have ⟨_, _, y⟩ := (mem k).1 m'
          have := gap k
          have : ¬ hi i ≤ lo k := by omega
          simp [after, this, y]
        · intro k m' e q mq
          have ⟨mq, x, y⟩ := (mem q).1 mq
          by_cases m : k ∈ W
          · rcases outW' k m m' with ⟨_, x⟩ | ⟨e', _⟩
            · omega
            · rw [e] at e'; cases e'
          · exact low k m e q mq
        · intro k m' e q mq
          have ⟨mq, x, y⟩ := (mem q).1 mq
          by_cases m : k ∈ W
          · rcases outW' k m m' with ⟨e', _⟩ | ⟨_, _, _⟩
            · rw [e] at e'; cases e'
            · omega
          · exact high k m e q mq

private theorem below_all (f : V → Int) : ∀ l : List V, ∃ a, ∀ i, i ∈ l → a < f i
  | [] => ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | x :: l => by
    obtain ⟨a, h⟩ := below_all f l
    by_cases c : a < f x
    · exact ⟨a, fun i m => by
        rcases List.mem_cons.1 m with rfl | m
        · exact c
        · exact h i m⟩
    · exact ⟨f x - 1, fun i m => by
        rcases List.mem_cons.1 m with rfl | m
        · omega
        · have := h i m; omega⟩

/-- **Which poses can occur with independent parts.** A part `j` is easier than `i` if it snaps up
no later and down no earlier. A pose comes up at some time exactly when, with every part that is
up, all easier parts are up too. -/
theorem occurs_iff {lo hi : V → Int} (gap : ∀ i, lo i < hi i) {l : List V} (all : ∀ i, i ∈ l)
    {s : Pose V} :
    Occurs lo hi s ↔ ∀ i j, lo j ≤ lo i → hi j ≤ hi i → s i = true → s j = true := by
  constructor
  · intro ⟨a, b, g, _, w⟩
    induction w with
    | rest => intro i j _ _ h; cases h
    | @turn _ g' t u _ _ _ r q ih =>
      intro i j x y h
      cases e : u j
      · exfalso
        have p := (q i).2 h
        have p' := (q j).1 e
        simp only [alone] at p p'
        have ki := alone_keeps r (i := i) (by omega) (by omega)
        have kj := alone_keeps r (i := j) (by omega) (by omega)
        have := ih i j x y (by rw [← ki]; exact h)
        rw [← kj, e] at this; cases this
      · rfl
  · intro down
    obtain ⟨a, ha⟩ := below_all lo l
    obtain ⟨b', hb⟩ := below_all (fun i => - hi i) l
    have hb : ∀ i, hi i < - b' := fun i => by have := hb i (all i); omega
    have full : after lo hi (- b') (fun _ => false) = fun _ => true := funext fun i => by
      have := gap i; have := hb i
      have a1 : ¬ - b' ≤ lo i := by omega
      have a2 : hi i ≤ - b' := by omega
      simp [after, a1, a2]
    by_cases le : a ≤ - b'
    · have first := Snaps.Tour.turn (a := a) (b := - b') (.rest (h := a)) le (Int.le_refl _)
        (after_run gap all (- b') fun _ => false) (after_still gap _ _)
      rw [full] at first
      obtain ⟨g, w⟩ := reach_down gap all (fun i => ha i (all i)) hb down l.length l
        (Nat.le_refl _) (- b') (fun _ => true) (fun i m => absurd (all i) m) (fun _ _ => rfl)
        (fun i m => absurd (all i) m) (fun i m => absurd (all i) m)
      exact ⟨a, - b', g, fun i => ha i (all i), first.trans w⟩
    · have : s = fun _ => false := funext fun i => by
        have := gap i; have := hb i; have := ha i (all i); omega
      subst this
      exact ⟨a, a, a, fun i => ha i (all i), .rest⟩

/-- **When all poses occur.** All `2 ^ n` poses of `n` independent parts come up exactly when the
thresholds are strictly nested in pairs: of two parts, the one that snaps up sooner also snaps down
sooner. -/
theorem all_occur_iff {lo hi : V → Int} (gap : ∀ i, lo i < hi i) {l : List V}
    (all : ∀ i, i ∈ l) :
    (∀ s, Occurs lo hi s) ↔ ∀ i j, i ≠ j → lo j ≤ lo i → hi i < hi j := by
  constructor
  · intro h i j ne x
    refine Int.not_le.1 fun y => ?_
    have := (occurs_iff gap all).1 (h fun k => open Classical in decide (k = i)) i j x y
      (by simp)
    simp at this
    exact ne this.symm
  · intro h s
    refine (occurs_iff gap all).2 fun i j x y e => ?_
    by_cases c : i = j
    · rw [← c]; exact e
    · have := h i j c x; omega

/-- **When only `n + 1` poses occur.** Let the parts snap up in the order 0, 1, 2 and so on and
snap down in the opposite order. Then the poses that occur are those in which the first `k` parts
are up, for some `k`. -/
theorem chain_occurs_iff {n : Nat} {lo hi : Fin n → Int} (gap : ∀ i, lo i < hi i)
    (order : ∀ i j, i ≤ j → lo i ≤ lo j ∧ hi i ≤ hi j) {l : List (Fin n)} (all : ∀ i, i ∈ l)
    {s : Pose (Fin n)} (strict : ∀ i j, i < j → lo i < lo j) :
    Occurs lo hi s ↔ ∃ k, k ≤ n ∧ ∀ i, s i = true ↔ i.val < k := by
  rw [occurs_iff gap all]
  constructor
  · intro h
    have key : ∀ m, m ≤ n → (∃ k, k ≤ m ∧ ∀ i : Fin n, i.val < m → (s i = true ↔ i.val < k)) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨0, Nat.le_refl _, fun i x => absurd x (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro le
        obtain ⟨k, lk, hk⟩ := ih (by omega)
        cases e : s ⟨m, by omega⟩
        · refine ⟨k, by omega, fun i x => ?_⟩
          by_cases c : i.val = m
          · have : i = ⟨m, by omega⟩ := Fin.ext c
            rw [this]
            simp only [e, Bool.false_eq_true, false_iff]; omega
          · exact hk i (by omega)
        · refine ⟨m + 1, Nat.le_refl _, fun i x => ⟨fun _ => x, fun _ => ?_⟩⟩
          have o := order i ⟨m, by omega⟩ (by show i.val ≤ m; omega)
          exact h _ i o.1 o.2 e
    obtain ⟨k, a, b⟩ := key n (Nat.le_refl _)
    exact ⟨k, a, fun i => b i i.isLt⟩
  · intro ⟨k, _, h⟩ i j x _ e
    have a := (h i).1 e
    refine (h j).2 ?_
    have : j ≤ i := Fin.not_lt.1 fun c => by have := strict i j c; omega
    exact Nat.lt_of_le_of_lt this a


/-! ### A knob as a mechanism -/

/-- What can come up. At the start the knob is at `0` and the parts rest in a pose from `start`.
Then the knob is turned one notch at a time between its two stops, and after every notch the parts
snap until all rest. -/
inductive Snaps.Comes (S : Snaps V) (low top : Int) (start : Pose V → Prop) : Int → Pose V → Prop
  | begin {s} : start s → low ≤ 0 → 0 ≤ top → S.Still 0 s → S.Comes low top start 0 s
  | notch {h g s t} : S.Comes low top start h s → (g = h + 1 ∨ g = h - 1) → low ≤ g → g ≤ top →
      S.Run g s t → S.Still g t → S.Comes low top start g t

/-- **Snapping parts under one knob as a mechanism.** The player turns the knob notch by notch and
sees the parts through `see`. -/
def Snaps.mech (S : Snaps V) (low top : Int) (start : Pose V → Prop) (see : Pose V → P) :
    Mech P where
  State := { x : Int × Pose V // S.Comes low top start x.1 x.2 }
  step a b := (b.1.1 = a.1.1 + 1 ∨ b.1.1 = a.1.1 - 1) ∧ low ≤ b.1.1 ∧ b.1.1 ≤ top ∧
    S.Run b.1.1 a.1.2 b.1.2 ∧ S.Still b.1.1 b.1.2
  look a := see a.1.2

/-! ### Parts joined by springs -/

/-- The sum of `f` over a list. -/
def total (f : V → Int) : List V → Int
  | [] => 0
  | i :: l => f i + total f l

/-- **Two-place snapping parts joined in pairs by springs.** The knob pushes every part with the
same strength, up if `arm i` is true and down if not. A part `j` that is up pushes `i` with the
force `bond i j`, and `i` pushes back with the same force. The part `i` snaps up when the force on
it reaches `hi i` and snaps down when the force has dropped to `lo i`. -/
structure Springs (V : Type) where
  parts : List V
  once : parts.Nodup
  complete : ∀ i, i ∈ parts
  arm : V → Bool
  bond : V → V → Int
  back : ∀ i j, bond i j = bond j i
  free : ∀ i, bond i i = 0
  lo : V → Int
  hi : V → Int
  gap : ∀ i, lo i < hi i

/-- The push of the knob at height `h` on parts of the kind `b`. -/
def push (b : Bool) (h : Int) : Int := if b then h else -h

/-- The force on the part `i`. -/
def Springs.force (S : Springs V) (h : Int) (s : Pose V) (i : V) : Int :=
  push (S.arm i) h + total (fun j => if s j = true then S.bond i j else 0) S.parts

/-- Parts on springs are snapping parts. -/
def Springs.snaps (S : Springs V) : Snaps V :=
  ⟨fun h s i => S.hi i ≤ S.force h s i, fun h s i => S.force h s i ≤ S.lo i⟩

theorem total_none {f : V → Int} : ∀ {l : List V}, (∀ j, j ∈ l → f j = 0) → total f l = 0
  | [], _ => rfl
  | i :: l, h => by
    rw [total, h i (List.mem_cons_self _ _), total_none fun j m => h j (List.mem_cons_of_mem _ m)]
    rfl

theorem total_one {f : V → Int} {x : V} : ∀ {l : List V}, l.Nodup → x ∈ l →
    (∀ j, j ≠ x → f j = 0) → total f l = f x
  | i :: l, nd, m, h => by
    have ⟨ni, nd⟩ := List.pairwise_cons.1 nd
    by_cases e : i = x
    · subst e
      rw [total, total_none fun j m => h j (fun e => ni j m e.symm)]; omega
    · rw [total, h i e, total_one nd ((List.mem_cons.1 m).resolve_left fun y => e y.symm) h]; omega

theorem total_add {f g : V → Int} : ∀ l : List V,
    total (fun i => f i + g i) l = total f l + total g l
  | [] => rfl
  | i :: l => by simp only [total, total_add l]; omega

open Classical in
/-- Only the parts `x` and `y` are up. -/
noncomputable def two (x y : V) : Pose V := fun i => decide (i = x ∨ i = y)

theorem two_iff {x y i : V} : two x y i = true ↔ i = x ∨ i = y := by simp [two]
theorem two_not {x y i : V} : two x y i = false ↔ i ≠ x ∧ i ≠ y := by simp [two, not_or]

theorem force_one (S : Springs V) (h : Int) (x i : V) :
    S.force h (two x x) i = push (S.arm i) h + S.bond i x := by
  have : total (fun j => if two x x j = true then S.bond i j else 0) S.parts = S.bond i x := by
    rw [total_one S.once (S.complete x)]
    · simp [two]
    · intro j ne; simp [two, ne]
  rw [Springs.force, this]

theorem force_two (S : Springs V) (h : Int) {x y : V} (ne : x ≠ y) (i : V) :
    S.force h (two x y) i = push (S.arm i) h + (S.bond i x + S.bond i y) := by
  have : (fun j => if two x y j = true then S.bond i j else 0) =
      fun j => (if two x x j = true then S.bond i j else 0) +
        (if two y y j = true then S.bond i j else 0) := by
    funext j
    by_cases a : j = x <;> by_cases b : j = y
    · exact absurd (a.symm.trans b) ne
    · simp [two, a, ne]
    · simp [two, b, ne.symm]
    · simp [two, a, b]
  have sum : ∀ x, total (fun j => if two x x j = true then S.bond i j else 0) S.parts =
      S.bond i x := by
    intro x
    rw [total_one S.once (S.complete x)]
    · simp [two]
    · intro j ne; simp [two, ne]
  rw [Springs.force, this, total_add, sum, sum]

/-! ### A plan with two commands -/

/-- A plan for the knob. Every place has at most one next place for turning up (`true`) and one for
turning down (`false`). Nobody can turn up for ever or down for ever, and this is what `rank` says.
The `side` of a place tells by which command it is entered. -/
structure Plan (X : Type) where
  places : List X
  once : places.Nodup
  complete : ∀ x, x ∈ places
  next : Bool → X → Option X
  side : X → Bool
  enter : ∀ {t x y}, next t x = some y → side y = t
  rank : Bool → X → Nat
  less : ∀ {t x y}, next t x = some y → rank t y < rank t x
  most : Nat
  bound : ∀ t x, rank t x ≤ most

/-- The plan as a mechanism. -/
def Plan.mech (N : Plan X) (see : X → P) : Mech P := ⟨X, fun x y => ∃ t, N.next t x = some y, see⟩

namespace Plan
variable (N : Plan X)

/-- The parts. A place has one part, and it has a go-between for each of the two commands. -/
abbrev Part (X : Type) := X ⊕ (X × Bool)

def g : Int := N.most + 1
def R : Int := 10 * ((N.most + 1) * (N.most + 1)) + 10
/-- The push that makes the go-between of `x` for the command `t` snap. -/
def trip (t : Bool) (x : X) : Int := N.R - N.rank t x
def high (x : X) : Int := 2 * N.g * N.rank (N.side x) x - 3 * N.R
def hi : Part X → Int
  | .inl x => N.high x
  | .inr (x, t) => match N.next t x with
    | none => 0
    | some y => N.high y + N.g
def lo : Part X → Int
  | .inl x => N.high x - 1
  | .inr (x, t) => match N.next t x with
    | none => -1
    | some y => N.high y

open Classical in
/-- The spring between the part of `z` and the go-between of `x` for the command `t`. -/
noncomputable def link (z x : X) (t : Bool) : Int :=
  match N.next t x with
  | none => - (20 * N.R)
  | some y => if z = x then N.high y + N.g - N.trip t x
    else if z = y then N.high y - N.trip t x else - (20 * N.R)

open Classical in
noncomputable def bond : Part X → Part X → Int
  | .inl z, .inr (x, t) => N.link z x t
  | .inr (x, t), .inl z => N.link z x t
  | .inl x, .inl z => if x = z then 0 else - (20 * N.R)
  | .inr r, .inr q => if r = q then 0 else - (20 * N.R)

theorem gpos : 0 < N.g := by unfold g; omega
theorem Rbig : 10 * (N.g * N.g) + 10 = N.R := by unfold R g; simp

theorem high_le (x : X) : N.high x ≤ 2 * (N.g * N.g) - 3 * N.R := by
  unfold high
  have a : (N.rank (N.side x) x : Int) ≤ N.g := by
    have := N.bound (N.side x) x; unfold g; omega
  have := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ 2 * N.g by have := N.gpos; omega)
  rw [Int.mul_assoc 2 N.g N.g] at this
  omega

theorem high_ge (x : X) : - 3 * N.R ≤ N.high x := by
  unfold high
  have := Int.mul_nonneg (show 0 ≤ 2 * N.g by have := N.gpos; omega)
    (show (0:Int) ≤ N.rank (N.side x) x by omega)
  omega

/-- Along one command the thresholds go down by `2 * g` at least. -/
theorem high_less {t : Bool} {x y : X} (e : N.next t x = some y) (sx : N.side x = t) :
    N.high y + 2 * N.g ≤ N.high x := by
  unfold high
  rw [N.enter e, sx]
  have : (N.rank t y : Int) + 1 ≤ N.rank t x := by have := N.less e; omega
  have := Int.mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * N.g by have := N.gpos; omega)
  rw [Int.mul_add] at this
  omega

theorem trip_bounds (t : Bool) (x : X) : N.R - N.g < N.trip t x ∧ N.trip t x ≤ N.R := by
  have := N.bound t x
  unfold trip g; omega

theorem square : N.g ≤ N.g * N.g := by
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ N.g by have := N.gpos; omega)
    (show 0 ≤ N.g by have := N.gpos; omega)
  omega

end Plan

theorem nodup_map {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  refine List.pairwise_map.2 (h.imp fun ne e => ne (inj _ _ e))

/-- The parts of a plan in one list. -/
def Plan.list (N : Plan X) : List (Plan.Part X) :=
  N.places.map .inl ++ (N.places.map (fun x => .inr (x, true)) ++
    N.places.map (fun x => .inr (x, false)))

theorem Plan.list_length (N : Plan X) : N.list.length = 3 * N.places.length := by
  simp [Plan.list]; omega

/-- **The springs that play a plan.** -/
noncomputable def Plan.springs (N : Plan X) : Springs (Plan.Part X) where
  parts := N.list
  once := by
    refine List.pairwise_append.2 ⟨nodup_map (fun a b e => by injection e) N.once,
      List.pairwise_append.2 ⟨nodup_map (fun a b e => by injection e with e; injection e) N.once,
        nodup_map (fun a b e => by injection e with e; injection e) N.once, ?_⟩, ?_⟩
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      injection e with e; injection e with _ e; cases e
    · intro a ha b hb e
      simp only [List.mem_map, List.mem_append] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      rcases hb with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> cases e
  complete := by
    intro i
    rcases i with x | ⟨x, t⟩
    · simp [Plan.list, N.complete]
    · cases t <;> simp [Plan.list, N.complete]
  arm
    | .inl x => N.side x
    | .inr (_, t) => t
  bond := N.bond
  back := by
    intro i j
    rcases i with x | ⟨x, t⟩ <;> rcases j with y | ⟨y, t'⟩
    · by_cases c : x = y
      · rw [c]
      · simp only [Plan.bond, if_neg c, if_neg fun e : y = x => c e.symm]
    · rfl
    · rfl
    · by_cases c : (x, t) = (y, t')
      · rw [c]
      · simp only [Plan.bond, if_neg c, if_neg fun e : (y, t') = (x, t) => c e.symm]
  free := by
    intro i
    rcases i with x | ⟨x, t⟩ <;> simp [Plan.bond]
  lo := N.lo
  hi := N.hi
  gap := by
    intro i
    rcases i with x | ⟨x, t⟩
    · show N.high x - 1 < N.high x; omega
    · show N.lo (.inr (x, t)) < N.hi (.inr (x, t))
      have := N.gpos
      simp only [Plan.lo, Plan.hi]
      split <;> omega

/-! ### One turn of the knob sets off four snaps in a fixed order -/

/-- Exactly the part `i` wants to snap. -/
theorem snap_only {S : Snaps V} {h : Int} {s s' : Pose V} {i : V}
    (rest : ∀ j, j ≠ i → (s j = false → ¬ S.rises h s j) ∧ (s j = true → ¬ S.falls h s j))
    (same : ∀ j, j ≠ i → s' j = s j)
    (move : (s i = false ∧ s' i = true ∧ S.rises h s i) ∨
      (s i = true ∧ s' i = false ∧ S.falls h s i)) :
    S.Snap h s s' ∧ ∀ t, S.Snap h s t → t = s' := by
  refine ⟨⟨i, same, move⟩, fun t ⟨j, sj, m⟩ => ?_⟩
  by_cases e : j = i
  · subst e
    funext k
    by_cases c : k = j
    · subst c
      rcases m with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases move with ⟨a', b', _⟩ | ⟨a', b', _⟩ <;>
        simp_all
    · rw [sj k c, same k c]
  · rcases m with ⟨a, _, r⟩ | ⟨a, _, r⟩
    · exact absurd r ((rest j e).1 a)
    · exact absurd r ((rest j e).2 a)

theorem follow {S : Snaps V} {h : Int} {s s' t : Pose V}
    (only : S.Snap h s s' ∧ ∀ t, S.Snap h s t → t = s') (r : S.Run h s t) (q : S.Still h t) :
    S.Run h s' t := by
  rcases r.head with e | ⟨u, c, r⟩
  · subst e; exact absurd only.1 q.no_snap
  · rw [← only.2 u c]; exact r

namespace Plan
variable {N : Plan X}

/-- Only the part of the place `x` is up. -/
noncomputable def at_ (x : X) : Pose (Part X) := two (.inl x) (.inl x)

theorem at_inj {x y : X} (e : at_ x = at_ y) : x = y := by
  have : at_ y (.inl x) = true := by rw [← e]; simp [at_, two]
  have := two_iff.1 this
  simpa using this

theorem push_le {b : Bool} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) :
    - N.R ≤ push b h ∧ push b h ≤ N.R := by
  cases b <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega

theorem push_same (b t : Bool) (h : Int) :
    (b = t ∧ push b h = push t h) ∨ (b = !t ∧ push b h = - push t h) := by
  cases b <;> cases t <;> simp [push]

theorem hi_ge (i : Part X) : - 3 * N.R ≤ N.hi i := by
  have := N.gpos; have := N.Rbig; have := N.square
  rcases i with x | ⟨x, t⟩
  · exact N.high_ge x
  · simp only [hi]
    split
    · omega
    · rename_i y _; have := N.high_ge y; omega

theorem link_le (z x : X) (t : Bool) : N.link z x t ≤ 0 := by
  have := N.gpos; have := N.Rbig; have := N.square
  have := N.trip_bounds t x
  unfold link
  split
  · omega
  · rename_i y _
    have := N.high_le y
    split
    · omega
    · split <;> omega

theorem bond_le (i j : Part X) : N.bond i j ≤ 0 := by
  have := N.gpos; have := N.Rbig; have := N.square
  rcases i with x | ⟨x, t⟩ <;> rcases j with y | ⟨y, t'⟩ <;> simp only [bond]
  · split <;> omega
  · exact N.link_le ..
  · exact N.link_le ..
  · split <;> omega

theorem bond_place {x z : X} (ne : z ≠ x) : N.bond (.inl z) (.inl x) = - (20 * N.R) := by
  simp [bond, ne]

theorem bond_relay {r q : X × Bool} (ne : r ≠ q) : N.bond (.inr r) (.inr q) = - (20 * N.R) := by
  simp [bond, ne]

/-- A part with a hard stop from a part that is up stays down. -/
theorem quiet {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) {i : Part X} {b c : Int}
    (hb : b = - (20 * N.R)) (hc : c ≤ 0) : ¬ N.hi i ≤ push (N.springs.arm i) h + (b + c) := by
  have := N.gpos; have := N.Rbig; have := N.square
  have := (N.push_le (b := N.springs.arm i) l m).2
  have := N.hi_ge i
  omega

theorem link_self {x y : X} {t : Bool} (e : N.next t x = some y) :
    N.link x x t = N.high y + N.g - N.trip t x := by simp [link, e]

theorem ne_next {x y : X} {t : Bool} (e : N.next t x = some y) : y ≠ x := by
  intro c; subst c; exact Nat.lt_irrefl _ (N.less e)

theorem link_next {x y : X} {t : Bool} (e : N.next t x = some y) :
    N.link y x t = N.high y - N.trip t x := by simp [link, e, ne_next e]

theorem link_far {z x : X} {t : Bool} (a : z ≠ x) (b : N.next t x ≠ some z) :
    N.link z x t = - (20 * N.R) := by
  unfold link
  split
  · rfl
  · rename_i y e
    have : z ≠ y := fun c => b (by rw [e, c])
    simp [a, this]

/-- With only the part of `x` up, a part rests unless it is a go-between of `x` for which the knob
has come far enough. -/
theorem calm {x : X} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) (i : Part X)
    (early : ∀ t y, i = .inr (x, t) → N.next t x = some y → push t h < N.trip t x) :
    (at_ x i = false → ¬ N.springs.snaps.rises h (at_ x) i) ∧
      (at_ x i = true → ¬ N.springs.snaps.falls h (at_ x) i) := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  show (_ → ¬ N.hi i ≤ N.springs.force h (at_ x) i) ∧ (_ → ¬ N.springs.force h (at_ x) i ≤ N.lo i)
  rw [at_, force_one]
  constructor
  · intro down
    have ne := (two_not.1 down).1
    have zero : ∀ b : Int, push (N.springs.arm i) h + b = push (N.springs.arm i) h + (b + 0) := by
      intro b; omega
    rw [zero]
    rcases i with z | ⟨z, t⟩
    · exact quiet l m (bond_place fun e => ne (by rw [e])) (Int.le_refl _)
    · show ¬ N.hi (.inr (z, t)) ≤ push t h + (N.link x z t + 0)
      have p := N.push_le (b := t) l m
      by_cases zx : x = z
      · subst zx
        cases e : N.next t x with
        | none => exact quiet l m (i := .inr (x, t)) (by simp [link, e]) (Int.le_refl _)
        | some y =>
          rw [link_self e]
          have := early t y rfl e
          simp only [hi, e]; omega
      · by_cases e : N.next t z = some x
        · rw [link_next e]
          have := N.trip_bounds t z
          simp only [hi, e]; omega
        · exact quiet l m (i := .inr (z, t)) (link_far zx e) (Int.le_refl _)
  · intro up
    have e : i = .inl x := by simpa using two_iff.1 up
    subst e
    have p := N.push_le (b := N.side x) l m
    have := N.high_le x
    show ¬ push (N.side x) h + N.springs.bond (.inl x) (.inl x) ≤ N.high x - 1
    rw [N.springs.free]; omega

/-- As long as the knob has not come far enough for a go-between of `x`, all parts rest. -/
theorem still_at {x : X} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R)
    (early : ∀ t y, N.next t x = some y → push t h < N.trip t x) :
    N.springs.snaps.Still h (at_ x) :=
  fun i => calm l m i fun t y _ => early t y

/-- **The avalanche.** When the knob comes far enough for the command `t` at the place `x`, its
go-between snaps up, the part of `x` snaps down, the part of the next place `y` snaps up and the
go-between snaps down. Nothing else can happen. -/
theorem avalanche {x y : X} {t : Bool} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R)
    (e : N.next t x = some y) (p : push t h = N.trip t x) :
    N.springs.snaps.Run h (at_ x) (at_ y) ∧
      ∀ u, N.springs.snaps.Run h (at_ x) u → N.springs.snaps.Still h u → u = at_ y := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  have T := N.trip_bounds t x
  have Hy := N.high_le y
  have Hx := N.high_ge x
  have yx := ne_next e
  have hir : N.hi (.inr (x, t)) = N.high y + N.g := by simp [hi, e]
  have lor : N.lo (.inr (x, t)) = N.high y := by simp [lo, e]
  have falls_x : push (N.side x) h + N.link x x t ≤ N.high x - 1 := by
    rw [link_self e]
    rcases push_same (N.side x) t h with ⟨a, b⟩ | ⟨_, b⟩
    · have := N.high_less e a; omega
    · omega
  have relay_ne : ∀ {q : X × Bool}, q ≠ (x, t) → ∀ c : Int, c ≤ 0 →
      ¬ N.hi (.inr q) ≤ push (N.springs.arm (.inr q)) h + (c + N.bond (.inr q) (.inr (x, t))) := by
    intro q ne c hc
    have := quiet l m (i := .inr q) (bond_relay (N := N) ne) hc
    rw [Int.add_comm c]; exact this
  have rx : (Sum.inr (x, t) : Part X) ≠ .inl x := by simp
  have ry : (Sum.inr (x, t) : Part X) ≠ .inl y := by simp
  have s0 : N.springs.snaps.Snap h (at_ x) (two (.inl x) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (at_ x) u → u = two (.inl x) (.inr (x, t)) := by
    refine snap_only (i := .inr (x, t)) ?_ ?_ ?_
    · intro j ne
      refine calm l m j fun t' z c e' => ?_
      rcases push_same t' t h with ⟨a, _⟩ | ⟨_, b⟩
      · subst a; exact absurd c ne
      · have := N.trip_bounds t' x; omega
    · intro j ne; simp [at_, two, ne]
    · refine .inl ⟨by simp [at_, two], by simp [two], ?_⟩
      show N.hi (.inr (x, t)) ≤ N.springs.force h (at_ x) (.inr (x, t))
      rw [at_, force_one, hir]
      show N.high y + N.g ≤ push t h + N.link x x t
      rw [link_self e]; omega
  have s1 : N.springs.snaps.Snap h (two (.inl x) (.inr (x, t))) (two (.inr (x, t)) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inl x) (.inr (x, t))) u →
        u = two (.inr (x, t)) (.inr (x, t)) := by
    refine snap_only (i := .inl x) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_two _ _ rx.symm]
      constructor
      · intro down
        have ⟨_, nr⟩ := two_not.1 down
        rcases j with z | q
        · exact quiet l m (bond_place (N := N) fun c => ne (by rw [c]))
            (N.bond_le (.inl z) (.inr (x, t)))
        · exact relay_ne (q := q) (fun c => nr (by rw [c])) _ (N.bond_le (.inr q) (.inl x))
      · intro up
        have c : j = .inr (x, t) := (two_iff.1 up).resolve_left ne
        subst c
        rw [lor, N.springs.free]
        show ¬ push t h + (N.link x x t + 0) ≤ _
        rw [link_self e]; omega
    · intro j ne; simp [two, ne]
    · refine .inr ⟨by simp [two], by simp [two], ?_⟩
      show N.springs.force h _ _ ≤ N.high x - 1
      rw [force_two _ _ rx.symm, N.springs.free]
      show push (N.side x) h + (0 + N.link x x t) ≤ _
      omega
  have s2 : N.springs.snaps.Snap h (two (.inr (x, t)) (.inr (x, t)))
        (two (.inl y) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inr (x, t)) (.inr (x, t))) u →
        u = two (.inl y) (.inr (x, t)) := by
    refine snap_only (i := .inl y) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_one]
      constructor
      · intro down
        have nr := (two_not.1 down).1
        rcases j with z | q
        · by_cases zx : z = x
          · subst zx
            show ¬ N.high z ≤ push (N.side z) h + N.link z z t
            omega
          · have far := link_far (N := N) (t := t) zx
              (fun c => ne (by rw [e] at c; injection c with c; rw [c]))
            have := quiet l m (i := .inl z) (b := N.link z x t) far (Int.le_refl _)
            rw [Int.add_zero] at this; exact this
        · have := relay_ne (q := q) (fun c => nr (by rw [c])) 0 (Int.le_refl _)
          rw [Int.zero_add] at this; exact this
      · intro up
        have c : j = .inr (x, t) := by simpa using two_iff.1 up
        subst c
        rw [lor, N.springs.free]
        show ¬ push t h + 0 ≤ _
        omega
    · intro j ne; simp [two, ne]
    · refine .inl ⟨by simp [two], by simp [two], ?_⟩
      show N.high y ≤ N.springs.force h _ _
      rw [force_one]
      show _ ≤ push (N.side y) h + N.link y x t
      rw [link_next e, N.enter e]; omega
  have s3 : N.springs.snaps.Snap h (two (.inl y) (.inr (x, t))) (at_ y) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inl y) (.inr (x, t))) u → u = at_ y := by
    refine snap_only (i := .inr (x, t)) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_two _ _ ry.symm]
      constructor
      · intro down
        have ⟨ny, _⟩ := two_not.1 down
        rcases j with z | q
        · exact quiet l m (bond_place (N := N) fun c => ny (by rw [c]))
            (N.bond_le (.inl z) (.inr (x, t)))
        · exact relay_ne (q := q) (fun c => ne (by rw [c])) _ (N.bond_le (.inr q) (.inl y))
      · intro up
        have c : j = .inl y := (two_iff.1 up).resolve_right ne
        subst c
        rw [N.springs.free]
        show ¬ push (N.side y) h + (0 + N.link y x t) ≤ N.high y - 1
        rw [link_next e, N.enter e]; omega
    · intro j ne; simp [at_, two, ne]
    · refine .inr ⟨by simp [two], by simp [at_, two], ?_⟩
      show N.springs.force h _ (.inr (x, t)) ≤ N.lo (.inr (x, t))
      rw [force_two _ _ ry.symm, N.springs.free, lor]
      show push t h + (N.link y x t + 0) ≤ _
      rw [link_next e]; omega
  have rest : N.springs.snaps.Still h (at_ y) := by
    refine still_at l m fun t' z e' => ?_
    rcases push_same t' t h with ⟨a, b⟩ | ⟨_, b⟩
    · subst a
      have := N.less e
      rw [p]; unfold trip; omega
    · have := N.trip_bounds t' y; omega
  refine ⟨.snap (.snap (.snap (.snap .rest s0.1) s1.1) s2.1) s3.1, fun u r q => ?_⟩
  exact rest.stays (follow s3 (follow s2 (follow s1 (follow s0 r q) q) q) q)

end Plan

namespace Plan
variable {N : Plan X}

/-- The knob is not yet far enough for any command at `x`. -/
def Early (N : Plan X) (h : Int) (x : X) : Prop :=
  - N.R ≤ h ∧ h ≤ N.R ∧ ∀ t y, N.next t x = some y → push t h < N.trip t x

/-- One notch further nothing happens, or the plan goes one place further. -/
theorem notch {h g : Int} {x : X} (e : N.Early h x) (n : g = h + 1 ∨ g = h - 1)
    (l : - N.R ≤ g) (m : g ≤ N.R) :
    N.Early g x ∨ ∃ t y, N.next t x = some y ∧ push t g = N.trip t x := by
  by_cases c : ∃ t y, N.next t x = some y ∧ push t g = N.trip t x
  · exact .inr c
  · refine .inl ⟨l, m, fun t y a => ?_⟩
    have := e.2.2 t y a
    have : push t g ≤ push t h + 1 := by
      cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega
    have : push t g ≠ N.trip t x := fun b => c ⟨t, y, a, b⟩
    omega

theorem early_next {g : Int} {x y : X} {t : Bool} (l : - N.R ≤ g) (m : g ≤ N.R)
    (e : N.next t x = some y) (p : push t g = N.trip t x) : N.Early g y := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  have T := N.trip_bounds t x
  refine ⟨l, m, fun t' z e' => ?_⟩
  rcases push_same t' t g with ⟨a, b⟩ | ⟨_, b⟩
  · subst a
    have := N.less e
    rw [p]; unfold trip; omega
  · have := N.trip_bounds t' y; omega

/-- At the start the part of one place is up. -/
def Start (s : Pose (Part X)) : Prop := ∃ x, s = at_ x

theorem R_pos : 0 < N.R := by
  have := N.Rbig; have := N.square; have := N.gpos; omega

theorem early_zero (x : X) : N.Early 0 x := by
  have := N.R_pos
  refine ⟨by omega, by omega, fun t y _ => ?_⟩
  have := N.trip_bounds t x; have := N.Rbig; have := N.square; have := N.gpos
  cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega

theorem comes_at {h : Int} {s : Pose (Part X)} (c : N.springs.snaps.Comes (- N.R) N.R Start h s) :
    ∃ x, s = at_ x ∧ N.Early h x := by
  induction c with
  | begin st _ _ _ => obtain ⟨x, e⟩ := st; exact ⟨x, e, early_zero x⟩
  | notch _ n l m r q ih =>
    obtain ⟨x, e, a⟩ := ih
    subst e
    rcases notch a n l m with b | ⟨t, y, e, p⟩
    · exact ⟨x, (still_at l m b.2.2).stays r, b⟩
    · exact ⟨y, (avalanche l m e p).2 _ r q, early_next l m e p⟩

/-- The knob machine of a plan. -/
noncomputable def machine (N : Plan X) (see : Pose (Part X) → P) : Mech P :=
  N.springs.snaps.mech (- N.R) N.R Start see

theorem state_at {see : Pose (Part X) → P} (a : (N.machine see).State) :
    ∃ x, a.1.2 = at_ x ∧ N.Early a.1.1 x := comes_at a.2

theorem early_of {see : Pose (Part X) → P} {a : (N.machine see).State} {x : X}
    (e : a.1.2 = at_ x) : N.Early a.1.1 x := by
  obtain ⟨y, e', b⟩ := state_at a
  rw [at_inj (e.symm.trans e')]; exact b

/-- What one notch does. -/
theorem outcome {see : Pose (Part X) → P} {a b : (N.machine see).State} {x : X}
    (e : a.1.2 = at_ x) (s : (N.machine see).step a b) :
    (N.Early b.1.1 x ∧ b.1.2 = at_ x) ∨
      ∃ t y, N.next t x = some y ∧ push t b.1.1 = N.trip t x ∧ b.1.2 = at_ y := by
  obtain ⟨n, l, m, r, q⟩ := s
  have r : N.springs.snaps.Run b.1.1 (at_ x) b.1.2 := by rw [← e]; exact r
  rcases notch (early_of e) n l m with c | ⟨t, y, e', p⟩
  · exact .inl ⟨c, (still_at l m c.2.2).stays r⟩
  · exact .inr ⟨t, y, e', p, (avalanche l m e' p).2 _ r q⟩

/-- Every notch can be made. -/
theorem can_turn {see : Pose (Part X) → P} (a : (N.machine see).State) {g : Int}
    (n : g = a.1.1 + 1 ∨ g = a.1.1 - 1) (l : - N.R ≤ g) (m : g ≤ N.R) :
    ∃ b, (N.machine see).step a b ∧ b.1.1 = g := by
  obtain ⟨x, e, early⟩ := state_at a
  rcases notch early n l m with c | ⟨t, y, e', p⟩
  · have r : N.springs.snaps.Run g a.1.2 (at_ x) := by rw [e]; exact .rest
    have q := still_at l m c.2.2
    exact ⟨⟨(g, at_ x), .notch a.2 n l m r q⟩, ⟨n, l, m, r, q⟩, rfl⟩
  · have r : N.springs.snaps.Run g a.1.2 (at_ y) := by rw [e]; exact (avalanche l m e' p).1
    have q := still_at l m (early_next l m e' p).2.2
    exact ⟨⟨(g, at_ y), .notch a.2 n l m r q⟩, ⟨n, l, m, r, q⟩, rfl⟩

theorem toward {see : Pose (Part X) → P} {a : (N.machine see).State} {x : X} {t : Bool}
    (e : a.1.2 = at_ x) (far : push t a.1.1 < N.trip t x) :
    ∃ b, (N.machine see).step a b ∧ push t b.1.1 = push t a.1.1 + 1 := by
  have T := N.trip_bounds t x
  have ⟨l, m, _⟩ := early_of e
  have := N.push_le (b := t) l m
  cases t
  · simp only [push, if_false, Bool.false_eq_true] at *
    obtain ⟨b, s, c⟩ := can_turn a (g := a.1.1 - 1) (.inr rfl) (by omega) (by omega)
    exact ⟨b, s, by omega⟩
  · simp only [push, if_true] at *
    obtain ⟨b, s, c⟩ := can_turn a (g := a.1.1 + 1) (.inl rfl) (by omega) (by omega)
    exact ⟨b, s, by omega⟩

/-- The knob can be turned until the command works, and nothing is seen before. -/
theorem reaches {see : Pose (Part X) → P} {x y : X} {t : Bool} (e' : N.next t x = some y) :
    ∀ (n : Nat) (a : (N.machine see).State), a.1.2 = at_ x → push t a.1.1 + n + 1 = N.trip t x →
      ∃ b c, (N.machine see).Play a 0 b ∧ b.1.2 = at_ x ∧ (N.machine see).step b c ∧
        c.1.2 = at_ y
  | 0, a, e, d => by
    obtain ⟨c, s, p⟩ := toward (t := t) e (by omega)
    refine ⟨a, c, .stay, e, s, ?_⟩
    rcases outcome e s with ⟨b, _⟩ | ⟨t', z, a, b, f⟩
    · have := b.2.2 t y e'; omega
    · rcases push_same t' t c.1.1 with ⟨u, _⟩ | ⟨_, u⟩
      · subst u; rw [e'] at a; injection a with a; rw [f, a]
      · have := N.trip_bounds t' x; have := N.trip_bounds t x
        have := N.Rbig; have := N.square; have := N.gpos; omega
  | n + 1, a, e, d => by
    obtain ⟨c, s, p⟩ := toward (t := t) e (by omega)
    have f : c.1.2 = at_ x := by
      rcases outcome e s with ⟨_, b⟩ | ⟨t', z, w, b, f⟩
      · exact b
      · exfalso
        rcases push_same t' t c.1.1 with ⟨u, _⟩ | ⟨v, _⟩
        · subst u; omega
        · have := (early_of e).2.2 t' z w
          have : push t' c.1.1 = push t' a.1.1 - 1 := by
            subst v; revert p
            cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true, Bool.not_true,
              Bool.not_false] <;> intros <;> omega
          omega
    obtain ⟨b, c', q, r⟩ := reaches e' n c f (by omega)
    have first : (N.machine see).Play a 0 c := .still .stay s (by
      show see c.1.2 = see a.1.2; rw [e, f])
    exact ⟨b, c', first.trans q, r⟩

/-- **The knob machine plays the plan.** -/
theorem machine_plays (N : Plan X) {look : X → P} {see : Pose (Part X) → P}
    (shown : ∀ x, see (at_ x) = look x) : Alike (N.machine see) (N.mech look) := by
  refine ⟨fun a x => a.1.2 = at_ x, Match.of_steps ?_ ?_ ?_, ?_, ?_⟩
  · intro a x e
    show look x = see a.1.2
    rw [e, shown]
  · intro a x b e s
    have la : (N.machine see).look a = look x := by show see a.1.2 = _; rw [e, shown]
    rcases outcome e s with ⟨_, f⟩ | ⟨t, y, e', _, f⟩
    · have lb : (N.machine see).look b = look x := by show see b.1.2 = _; rw [f, shown]
      exact ⟨0, x, .stay, f, fun _ => rfl, fun c => absurd (lb.trans la.symm) c⟩
    · have lb : (N.machine see).look b = look y := by show see b.1.2 = _; rw [f, shown]
      obtain ⟨k, p, c⟩ := Mech.Play.one (M := N.mech look) (a := x) (b := y) ⟨t, e'⟩
      refine ⟨k, y, p, f, ?_, ?_⟩ <;> intro d <;> rw [la, lb] at d
      · rcases c with c | c
        · exact c.1
        · exact absurd d c.2
      · rcases c with c | c
        · exact absurd c.2 d
        · exact c.1
  · intro a x y e ⟨t, e'⟩
    have far := (early_of e).2.2 t y e'
    have nat := Int.toNat_of_nonneg (show 0 ≤ N.trip t x - push t a.1.1 - 1 by omega)
    obtain ⟨b, c, p, eb, s, ec⟩ := reaches e' (N.trip t x - push t a.1.1 - 1).toNat a e (by omega)
    have lb : (N.machine see).look b = look x := by show see b.1.2 = _; rw [eb, shown]
    have lc : (N.machine see).look c = look y := by show see c.1.2 = _; rw [ec, shown]
    obtain ⟨k, q, d⟩ := Mech.Play.one s
    rw [lb, lc] at d
    refine ⟨0 + k, c, p.trans q, ec, ?_, ?_⟩ <;> intro f <;> rw [Nat.zero_add]
    · rcases d with d | d
      · exact d.1
      · exact absurd f d.2
    · rcases d with d | d
      · exact absurd d.2 f
      · exact d.1
  · intro a
    obtain ⟨x, e, _⟩ := state_at a
    exact ⟨x, e⟩
  · intro x
    have z := N.early_zero x
    exact ⟨⟨(0, at_ x), .begin ⟨x, rfl⟩ z.1 z.2.1 (still_at z.1 z.2.1 z.2.2)⟩, rfl⟩

end Plan

/-! ### Every finite mechanism is such a machine -/

/-- A list without repetitions that has the same members. -/
theorem once_each : ∀ l : List X, ∃ l' : List X, l'.Nodup ∧ (∀ x, x ∈ l → x ∈ l') ∧
    l'.length ≤ l.length
  | [] => ⟨[], List.Pairwise.nil, fun _ h => h, Nat.le_refl _⟩
  | a :: l => by
    obtain ⟨l', nd, sub, le⟩ := once_each l
    by_cases m : a ∈ l'
    · refine ⟨l', nd, fun x h => ?_, Nat.le_succ_of_le le⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact m
      · exact sub x h
    · refine ⟨a :: l', List.pairwise_cons.2 ⟨fun b h e => m (by rw [e]; exact h), nd⟩,
        fun x h => ?_, Nat.succ_le_succ le⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (sub x h)

/-- All pairs from two lists. -/
def pairs {Y : Type} : List X → List Y → List (X × Y)
  | [], _ => []
  | a :: l, m => m.map (fun b => (a, b)) ++ pairs l m

theorem pairs_mem {Y : Type} {m : List Y} {x : X} {y : Y} (hy : y ∈ m) :
    ∀ {l : List X}, x ∈ l → (x, y) ∈ pairs l m
  | a :: l, h => by
    rw [pairs]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    · exact List.mem_append_right _ (pairs_mem hy h)

theorem pairs_length {Y : Type} (m : List Y) : ∀ l : List X,
    (pairs l m).length = l.length * m.length
  | [] => by simp [pairs]
  | a :: l => by
    simp only [pairs, List.length_append, List.length_map, pairs_length m l, List.length_cons]
    rw [Nat.add_mul]; omega

/-- All numbers below `n`. -/
def below : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (below n).map fun i => ⟨i.val, by omega⟩

theorem below_mem : ∀ {n : Nat} (i : Fin n), i ∈ below n
  | n + 1, i => by
    by_cases c : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext c
      rw [this]; exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i.val, by omega⟩, below_mem _, rfl⟩)

theorem below_length : ∀ n : Nat, (below n).length = n
  | 0 => rfl
  | n + 1 => by simp [below, below_length n]

section dial

variable (F : Mech P) [fin : Listed F.State]

/-- A state of the mechanism together with a level of the knob. -/
abbrev Dial := F.State × Fin (size F.State + 2)

open Classical in
/-- Turning up goes to the next level. Turning down from the level `k` makes the step to the state
number `k - 1` if there is one, and always goes back to level 0. -/
noncomputable def dialNext (t : Bool) (x : Dial F) : Option (Dial F) :=
  if t then (if h : x.2.val + 1 < size F.State + 2 then some (x.1, ⟨x.2.val + 1, h⟩) else none)
  else if x.2.val = 0 then none
  else if h : ∃ l : x.2.val - 1 < size F.State, F.step x.1 (fin.all[x.2.val - 1]'l) then
    some (fin.all[x.2.val - 1]'h.1, 0) else some (x.1, 0)

theorem dial_cases {t : Bool} {x y : Dial F} (e : dialNext F t x = some y) :
    (t = true ∧ y.1 = x.1 ∧ y.2.val = x.2.val + 1) ∨
      (t = false ∧ x.2.val ≠ 0 ∧ y.2.val = 0 ∧ (y.1 = x.1 ∨ F.step x.1 y.1)) := by
  cases t <;> simp only [dialNext, if_true, if_false, Bool.false_eq_true] at e
  · refine .inr ⟨rfl, ?_⟩
    split at e
    · cases e
    · rename_i nz
      refine ⟨nz, ?_⟩
      split at e
      · rename_i h
        injection e with e; subst e; exact ⟨rfl, .inr h.2⟩
      · injection e with e; subst e; exact ⟨rfl, .inl rfl⟩
  · refine .inl ⟨rfl, ?_⟩
    split at e
    · injection e with e; subst e; exact ⟨rfl, rfl⟩
    · cases e

theorem dial_plan : ∃ N : Plan (Dial F), N.next = dialNext F ∧
    N.places.length ≤ size F.State * (size F.State + 2) := by
  obtain ⟨l, nd, sub, le⟩ := once_each (pairs fin.all (below (size F.State + 2)))
  rw [pairs_length, below_length] at le
  refine ⟨⟨l, nd, fun x => sub _ (pairs_mem (below_mem x.2) (fin.complete x.1)), dialNext F,
    fun x => decide (x.2.val ≠ 0), ?_,
    fun t x => if t then size F.State + 1 - x.2.val else if x.2.val = 0 then 0 else 1, ?_,
    size F.State + 1, ?_⟩, rfl, le⟩
  · intro t x y e
    rcases dial_cases F e with ⟨a, _, b⟩ | ⟨a, _, b, _⟩ <;> subst a <;> simp [b]
  · intro t x y e
    have := y.2.isLt
    rcases dial_cases F e with ⟨a, _, b⟩ | ⟨a, c, b, _⟩ <;> subst a
    · simp only [if_true]; omega
    · simp [b, c]
  · intro t x
    cases t <;> simp only [if_true, if_false, Bool.false_eq_true]
    · split <;> omega
    · omega

variable {F} in
theorem dial_plays {N : Plan (Dial F)} (e : N.next = dialNext F) :
    Alike F (N.mech fun x => F.look x.1) := by
  -- turning up is not seen
  have up : ∀ (n : Nat) (x : Dial F) (k : Fin (size F.State + 2)), x.2.val + n = k.val →
      (N.mech fun x => F.look x.1).Play x 0 (x.1, k) := by
    intro n
    induction n with
    | zero =>
      intro x k h
      have : x = (x.1, k) := Prod.ext rfl (Fin.ext h)
      rw [← this]; exact .stay
    | succ n ih =>
      intro x k h
      have lt : x.2.val + 1 < size F.State + 2 := by omega
      have s : (N.mech fun x => F.look x.1).step x (x.1, ⟨x.2.val + 1, lt⟩) :=
        ⟨true, by rw [e]; simp [dialNext, lt]⟩
      exact (Mech.Play.still (M := N.mech fun x => F.look x.1) .stay s rfl).trans
        (ih (x.1, ⟨x.2.val + 1, lt⟩) k (by show x.2.val + 1 + n = _; omega))
  have down : ∀ p : F.State,
      (N.mech fun x => F.look x.1).step (p, ⟨size F.State + 1, by omega⟩) (p, 0) := by
    intro p
    refine ⟨false, ?_⟩
    rw [e]
    have : ¬ ∃ l : size F.State + 1 - 1 < size F.State,
        F.step p (fin.all[size F.State + 1 - 1]'l) := fun ⟨l, _⟩ => by omega
    simp only [dialNext, if_false, Bool.false_eq_true, dif_neg this]
    simp
  refine ⟨fun p x => p = x.1, Match.of_steps ?_ ?_ ?_, fun p => ⟨(p, 0), rfl⟩,
    fun x => ⟨x.1, rfl⟩⟩
  · intro p x r; rw [r]; rfl
  · intro p x q r s
    subst r
    obtain ⟨i, lt, get⟩ := List.getElem_of_mem (fin.complete q)
    have lt' : i < size F.State := lt
    have a := up (size F.State + 1 - x.2.val) x ⟨size F.State + 1, by omega⟩
      (by have := x.2.isLt; show _ = size F.State + 1; omega)
    have b := Mech.Play.still a (down x.1) rfl
    have c := b.trans (up (i + 1) (x.1, 0) ⟨i + 1, by omega⟩ (by show 0 + (i + 1) = i + 1; omega))
    have d : (N.mech fun x => F.look x.1).step (x.1, ⟨i + 1, by omega⟩) (q, 0) := by
      refine ⟨false, ?_⟩
      rw [e]
      have : ∃ l : i + 1 - 1 < size F.State, F.step x.1 (fin.all[i + 1 - 1]'l) :=
        ⟨by omega, by simpa [get] using s⟩
      simp only [dialNext, if_false, Bool.false_eq_true, dif_pos this]
      simp [get]
    obtain ⟨k, p, w⟩ := Mech.Play.one d
    refine ⟨0 + 0 + k, (q, 0), c.trans p, rfl, ?_, ?_⟩ <;> intro f
    · rcases w with w | w
      · omega
      · exact absurd f w.2
    · rcases w with w | w
      · exact absurd w.2 f
      · omega
  · intro p x y r ⟨t, s⟩
    subst r
    rw [e] at s
    have silent : y.1 = x.1 → ∃ k s', F.Play x.1 k s' ∧ s' = y.1 ∧
        (F.look y.1 = F.look x.1 → k = 0) ∧ (F.look y.1 ≠ F.look x.1 → k = 1) := fun h =>
      ⟨0, x.1, .stay, h.symm, fun _ => rfl, fun c => absurd (by rw [h]) c⟩
    rcases dial_cases F s with ⟨_, h, _⟩ | ⟨_, _, _, h | h⟩
    · exact silent h
    · exact silent h
    · obtain ⟨k, p, w⟩ := Mech.Play.one h
      refine ⟨k, y.1, p, rfl, ?_, ?_⟩ <;> intro f
      · rcases w with w | w
        · exact w.1
        · exact absurd f w.2
      · rcases w with w | w
        · exact absurd w.2 f
        · exact w.1

end dial

open Classical in
/-- **One knob plays every finite mechanism.** Let a mechanism have `N` states and any steps, also
one-way steps. There are at most `3 N (N + 2)` two-place snapping parts, joined in pairs by
springs, such that turning one knob up and down does exactly the same. What is seen is a reading of
the parts. -/
theorem knob_plays_finite [Nonempty P] (F : Mech P) [fin : Listed F.State] :
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.parts.length ≤ 3 * (size F.State * (size F.State + 2)) ∧
        Alike F (S.snaps.mech (- top) top start see) := by
  obtain ⟨N, e, le⟩ := dial_plan F
  let see : Pose (Plan.Part (Dial F)) → P := fun s =>
    if h : ∃ x, s = Plan.at_ x then F.look h.choose.1 else Classical.choice inferInstance
  have shown : ∀ x, see (Plan.at_ x) = F.look x.1 := by
    intro x
    have h : ∃ y, Plan.at_ x = Plan.at_ y := ⟨x, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, ← Plan.at_inj h.choose_spec]
  refine ⟨_, N.springs, N.R, Plan.Start, see, ?_, (dial_plays e).trans (N.machine_plays shown).symm⟩
  show N.list.length ≤ _
  rw [N.list_length]; omega

/-! ### And nothing more -/

open Classical in
theorem all_poses : ∀ l : List V, ∃ L : List (Pose V), ∀ s : Pose V, ∃ t, t ∈ L ∧
    ∀ i, i ∈ l → t i = s i
  | [] => ⟨[fun _ => false], fun _ => ⟨_, List.mem_cons_self _ _, fun _ h => nomatch h⟩⟩
  | a :: l => by
    obtain ⟨L, h⟩ := all_poses l
    refine ⟨L.map (fun t i => if i = a then true else t i) ++
      L.map (fun t i => if i = a then false else t i), fun s => ?_⟩
    obtain ⟨t, m, e⟩ := h s
    refine ⟨fun i => if i = a then s a else t i, ?_, ?_⟩
    · cases c : s a
      · exact List.mem_append_right _ (List.mem_map.2 ⟨t, m, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨t, m, rfl⟩)
    · intro i mi
      by_cases c : i = a
      · simp [c]
      · simp only [c, if_false]
        exact e i ((List.mem_cons.1 mi).resolve_left c)

theorem comes_range {S : Snaps V} {low top h : Int} {start : Pose V → Prop} {s : Pose V}
    (c : S.Comes low top start h s) : low ≤ h ∧ h ≤ top := by
  cases c with
  | begin _ a b _ => exact ⟨a, b⟩
  | notch _ _ a b _ _ => exact ⟨a, b⟩

open Classical in
/-- **Finitely many snapping parts under a knob with two stops are a finite mechanism**, whatever
makes them snap. -/
theorem knob_small (S : Snaps V) {l : List V} (all : ∀ i, i ∈ l) (low top : Int)
    (start : Pose V → Prop) (see : Pose V → P) : (S.mech low top start see).Small := by
  obtain ⟨L, h⟩ := all_poses l
  let H := (below (top - low + 1).toNat).map fun i => low + (i.val : Int)
  let A := (pairs H L).filterMap fun x =>
    if c : S.Comes low top start x.1 x.2 then
      some (⟨x, c⟩ : (S.mech low top start see).State) else none
  refine ⟨S.mech low top start see, ⟨⟨A, fun a => ?_⟩⟩, .refl _⟩
  obtain ⟨⟨g, s⟩, c⟩ := a
  have r := comes_range c
  refine List.mem_filterMap.2 ⟨(g, s), pairs_mem ?_ ?_, ?_⟩
  · obtain ⟨t, m, e⟩ := h s
    have : t = s := funext fun i => e i (all i)
    rw [← this]; exact m
  · refine List.mem_map.2 ⟨⟨(g - low).toNat, ?_⟩, below_mem _, ?_⟩
    · have a := r.1; have b := r.2; simp only at a b ⊢
      have := Int.toNat_of_nonneg (show 0 ≤ g - low by omega)
      have := Int.toNat_of_nonneg (show 0 ≤ top - low + 1 by omega)
      omega
    · have a := r.1; simp only at a ⊢
      have := Int.toNat_of_nonneg (show 0 ≤ g - low by omega)
      omega
  · have c' : S.Comes low top start (g, s).1 (g, s).2 := c
    rw [dif_pos c']

/-- **What one knob can play.** A mechanism is like finitely many snapping parts, joined in pairs by
springs and driven by one knob, exactly when it is like a finite one. -/
theorem one_knob [Nonempty P] (M : Mech P) : M.Small ↔
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      Alike M (S.snaps.mech (- top) top start see) := by
  constructor
  · intro ⟨F, ⟨fin⟩, a⟩
    obtain ⟨V, S, top, start, see, _, b⟩ := knob_plays_finite F
    exact ⟨V, S, top, start, see, a.trans b⟩
  · intro ⟨V, S, top, start, see, a⟩
    exact .of_alike a (knob_small S.snaps S.complete _ _ _ _)

/-- **One knob plays every finite puzzle**, also with one-way moves, with the same number of
moves. -/
theorem every_puzzle [Nonempty P] [fin : Listed P] (Z : Puzzle P) :
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.parts.length ≤ 3 * (size P * (size P + 2)) ∧
        (S.snaps.mech (- top) top start see).Is Z := by
  obtain ⟨V, S, top, start, see, le, a⟩ := @knob_plays_finite P _ Z.mech fin
  exact ⟨V, S, top, start, see, le, Mech.is_iff.2 a.symm⟩


/-! ### When every snap is seen -/

/-- Every notch can be made and has one outcome only. -/
def Snaps.Sure (S : Snaps V) (low top : Int) (start : Pose V → Prop) : Prop :=
  ∀ h s g, S.Comes low top start h s → (g = h + 1 ∨ g = h - 1) → low ≤ g → g ≤ top →
    ∃ t, S.Run g s t ∧ S.Still g t ∧ ∀ u, S.Run g s u → S.Still g u → u = t

/-- Whenever something snaps, what is seen changes. -/
def Snaps.Loud (S : Snaps V) (low top : Int) (start : Pose V → Prop) (see : Pose V → P) : Prop :=
  ∀ a b : (S.mech low top start see).State, (S.mech low top start see).step a b →
    b.1.2 ≠ a.1.2 → see b.1.2 ≠ see a.1.2

section necessary

variable {S : Snaps V} {low top : Int} {start : Pose V → Prop} {see : Pose V → P}

theorem comes_still {h : Int} {s : Pose V} (c : S.Comes low top start h s) : S.Still h s := by
  cases c with
  | begin _ _ _ q => exact q
  | notch _ _ _ _ _ q => exact q

theorem quiet_way (loud : S.Loud low top start see) {a b : (S.mech low top start see).State}
    {k : Nat} (p : (S.mech low top start see).Play a k b) (z : k = 0) :
    b.1.2 = a.1.2 ∧ ∀ h, (a.1.1 ≤ h ∧ h ≤ b.1.1) ∨ (b.1.1 ≤ h ∧ h ≤ a.1.1) → S.Still h a.1.2 := by
  have rest : ∀ c : (S.mech low top start see).State, S.Still c.1.1 c.1.2 := by
    intro c
    exact comes_still c.2
  induction p with
  | stay =>
    refine ⟨rfl, fun h r => ?_⟩
    have : h = a.1.1 := by omega
    rw [this]; exact rest a
  | @still k b c _ s e ih =>
    obtain ⟨e', r⟩ := ih z
    have same : c.1.2 = b.1.2 := Classical.byContradiction fun n => loud b c s n e
    refine ⟨same.trans e', fun h i => ?_⟩
    have n := s.1
    by_cases x : h = c.1.1
    · rw [x, ← e', ← same]; exact rest c
    · exact r h (by omega)
  | turn => cases z

theorem one_turn {M : Mech P} {a c : M.State} {k : Nat} (p : M.Play a k c) (one : k = 1) :
    ∃ b d, M.Play a 0 b ∧ M.step b d ∧ M.look d ≠ M.look b ∧ M.look c = M.look d := by
  induction p with
  | stay => cases one
  | still _ _ e ih =>
    obtain ⟨b, d, x, y, z, w⟩ := ih one
    exact ⟨b, d, x, y, z, e.trans w⟩
  | @turn k b c p s n _ =>
    have : k = 0 := by omega
    subst this
    exact ⟨b, c, p, s, n, rfl⟩

/-- Two turns in the same direction show the same. -/
theorem same_way (sure : S.Sure low top start) (loud : S.Loud low top start see)
    {a b d b' d' : (S.mech low top start see).State} {δ : Int} (unit : δ = 1 ∨ δ = -1)
    (p : (S.mech low top start see).Play a 0 b) (s : (S.mech low top start see).step b d)
    (n : (S.mech low top start see).look d ≠ (S.mech low top start see).look b)
    (p' : (S.mech low top start see).Play a 0 b') (s' : (S.mech low top start see).step b' d')
    (n' : (S.mech low top start see).look d' ≠ (S.mech low top start see).look b')
    (h : d.1.1 = b.1.1 + δ) (h' : d'.1.1 = b'.1.1 + δ) : d.1.2 = d'.1.2 := by
  obtain ⟨e, r⟩ := quiet_way loud p rfl
  obtain ⟨e', r'⟩ := quiet_way loud p' rfl
  have no : ∀ {b d : (S.mech low top start see).State}, (S.mech low top start see).step b d →
      (S.mech low top start see).look d ≠ (S.mech low top start see).look b →
      ¬ S.Still d.1.1 b.1.2 := by
    intro b d s n q
    exact n (by show see d.1.2 = see b.1.2; rw [q.stays s.2.2.2.1])
  have N := no s n
  have N' := no s' n'
  rw [e] at N; rw [e'] at N'
  by_cases c : b.1.1 = b'.1.1
  · obtain ⟨t, _, _, u⟩ := sure _ _ d.1.1 b.2 s.1 s.2.1 s.2.2.1
    have y := s'.2.2.2
    rw [show d'.1.1 = d.1.1 by omega, e', ← e] at y
    rw [u _ s.2.2.2.1 s.2.2.2.2, u _ y.1 y.2]
  · exfalso
    have all : ∀ h, (b.1.1 ≤ h ∧ h ≤ b'.1.1) ∨ (b'.1.1 ≤ h ∧ h ≤ b.1.1) → S.Still h a.1.2 := by
      intro h i
      by_cases x : (a.1.1 ≤ h ∧ h ≤ b.1.1) ∨ (b.1.1 ≤ h ∧ h ≤ a.1.1)
      · exact r h x
      · exact r' h (by omega)
    by_cases x : (b.1.1 ≤ d.1.1 ∧ d.1.1 ≤ b'.1.1) ∨ (b'.1.1 ≤ d.1.1 ∧ d.1.1 ≤ b.1.1)
    · exact N (all _ x)
    · exact N' (all _ (by omega))

theorem climb (sure : S.Sure low top start) : ∀ (n : Nat) (a : (S.mech low top start see).State),
    a.1.1 + n = top → ∃ k b, (S.mech low top start see).Play a k b ∧ b.1.1 = top
  | 0, a, e => ⟨0, a, .stay, by omega⟩
  | n + 1, a, e => by
    have l := (comes_range a.2).1
    obtain ⟨t, r, q, _⟩ := sure _ _ (a.1.1 + 1) a.2 (.inl rfl) (by omega) (by omega)
    let c : (S.mech low top start see).State :=
      ⟨(a.1.1 + 1, t), .notch a.2 (.inl rfl) (by omega) (by omega) r q⟩
    have s : (S.mech low top start see).step a c :=
      ⟨.inl rfl, by show low ≤ a.1.1 + 1; omega, by show a.1.1 + 1 ≤ top; omega, r, q⟩
    obtain ⟨k, p, _⟩ := Mech.Play.one s
    obtain ⟨k', b, p', h⟩ := climb sure n c (by show a.1.1 + 1 + n = top; omega)
    exact ⟨k + k', b, p.trans p', h⟩

end necessary

theorem first_move {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    (k = 0 ∧ p = q) ∨ ∃ j m, k = j + 1 ∧ Z.move p m ∧ Z.Route m j q := by
  induction r with
  | stay => exact .inl ⟨rfl, rfl⟩
  | @move k q r _ m ih =>
    rcases ih with ⟨e, f⟩ | ⟨j, n, e, f, g⟩
    · subst f; exact .inr ⟨k, r, rfl, m, by rw [e]; exact .stay⟩
    · exact .inr ⟨k, n, rfl, f, by rw [e]; exact .move g m⟩

/-- At most one move leads on from `q`. -/
def Narrow (Z : Puzzle P) (q : P) : Prop := ∀ r r', Z.move q r → Z.move q r' → r = r'

theorem least_number {Q : Nat → Prop} (ex : ∃ n, Q n) : ∃ n, Q n ∧ ∀ m, m < n → ¬ Q m := by
  obtain ⟨n, h⟩ := ex
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases c : ∃ m, m < n ∧ Q m
    · obtain ⟨m, l, q⟩ := c; exact ih m l q
    · exact ⟨n, h, fun m l q => c ⟨m, l, q⟩⟩

theorem most_of (f : X → Nat) : ∀ l : List X, ∃ M, ∀ x, x ∈ l → f x ≤ M
  | [] => ⟨0, by intro _ h; cases h⟩
  | a :: l => by
    obtain ⟨M, h⟩ := most_of f l
    refine ⟨M + f a, fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h x m; omega

open Classical in
/-- The plan for a puzzle with at most two moves everywhere and a narrow place in reach. Every
position is there twice. In one copy turning up leads to the next narrow place, in the other one
turning down does. -/
theorem narrow_plan [fin : Listed P] (Z : Puzzle P)
    (two : ∀ p a b c, Z.move p a → Z.move p b → Z.move p c → a = b ∨ a = c ∨ b = c)
    (out : ∀ p, ∃ k q, Z.Route p k q ∧ Narrow Z q) :
    ∃ N : Plan (P × Bool), N.places.length ≤ 2 * size P ∧
      (∀ {t x y}, N.next t x = some y → Z.move x.1 y.1) ∧
      ∀ x q, Z.move x.1 q → ∃ t c, N.next t x = some (q, c) := by
  have far : ∀ p, ∃ n, (∃ q, Z.Route p n q ∧ Narrow Z q) ∧
      ∀ m, m < n → ¬ ∃ q, Z.Route p m q ∧ Narrow Z q := fun p => least_number (out p)
  let α : P → Nat := fun p => (far p).choose
  have hα : ∀ p, _ := fun p => (far p).choose_spec
  have split : ∀ p, ∃ so : Option P × Option P,
      (∀ q, so.1 = some q → Z.move p q ∧ α q < α p) ∧ (∀ q, so.2 = some q → Z.move p q) ∧
        ∀ q, Z.move p q → so.1 = some q ∨ so.2 = some q := by
    intro p
    obtain ⟨⟨q, r, nq⟩, _⟩ := hα p
    rcases first_move r with ⟨_, e⟩ | ⟨j, m, e, mv, r'⟩
    · subst e
      by_cases c : ∃ q, Z.move p q
      · obtain ⟨q, mq⟩ := c
        refine ⟨(none, some q), (by intro _ h; cases h), fun q' h => ?_, fun q' h => ?_⟩
        · injection h with h; rw [← h]; exact mq
        · exact .inr (by rw [nq _ _ mq h])
      · exact ⟨(none, none), (by intro _ h; cases h), (by intro _ h; cases h),
          fun q' h => absurd ⟨q', h⟩ c⟩
    · have less : α m < α p := by
        refine Nat.lt_of_le_of_lt (Nat.not_lt.1 fun l => (hα m).2 j l ⟨q, r', nq⟩) ?_
        show j < (far p).choose
        omega
      by_cases c : ∃ q, Z.move p q ∧ q ≠ m
      · obtain ⟨q', mq, ne⟩ := c
        refine ⟨(some m, some q'), fun a h => ?_, fun a h => ?_, fun a h => ?_⟩
        · injection h with h; rw [← h]; exact ⟨mv, less⟩
        · injection h with h; rw [← h]; exact mq
        · rcases two p a m q' h mv mq with h | h | h
          · exact .inl (by rw [h])
          · exact .inr (by rw [h])
          · exact absurd h.symm ne
      · refine ⟨(some m, none), fun a h => ?_, (by intro _ h; cases h), fun a h => .inl ?_⟩
        · injection h with h; rw [← h]; exact ⟨mv, less⟩
        · rw [Classical.byContradiction fun n => c ⟨a, h, fun e => n e.symm⟩]
  let so : P → Option P × Option P := fun p => (split p).choose
  have hs : ∀ p, _ := fun p => (split p).choose_spec
  obtain ⟨M, hM⟩ := most_of α fin.all
  let next : Bool → P × Bool → Option (P × Bool) := fun t x =>
    (if t = x.2 then (so x.1).1 else (so x.1).2).map fun q => (q, t)
  let rank : Bool → P × Bool → Nat := fun t x =>
    if t = x.2 then α x.1 else 1 + match (so x.1).2 with
      | none => 0
      | some q => α q
  have nextE : ∀ {t x y}, next t x = some y → y.2 = t ∧
      (if t = x.2 then (so x.1).1 else (so x.1).2) = some y.1 := by
    intro t x y h
    obtain ⟨q, a, b⟩ := Option.map_eq_some'.1 h
    subst b; exact ⟨rfl, a⟩
  obtain ⟨l, nd, sub, le⟩ := once_each (pairs fin.all [true, false])
  rw [pairs_length] at le
  refine ⟨⟨l, nd, fun x => sub _ (pairs_mem (by cases x.2 <;> simp) (fin.complete x.1)), next,
    fun x => x.2, fun h => (nextE h).1, rank, ?_, M + 1, ?_⟩, ?_, ?_, ?_⟩
  · intro t x y h
    obtain ⟨a, b⟩ := nextE h
    show (if t = y.2 then _ else _) < (if t = x.2 then _ else _)
    rw [if_pos a.symm]
    by_cases c : t = x.2
    · rw [if_pos c] at b ⊢
      exact ((hs x.1).1 _ b).2
    · rw [if_neg c] at b ⊢
      rw [b]; show α y.1 < 1 + α y.1; omega
  · intro t x
    show (if t = x.2 then _ else _) ≤ _
    split
    · have := hM x.1 (fin.complete _); omega
    · split
      · omega
      · rename_i q _; have := hM q (fin.complete _); omega
  · show l.length ≤ _
    have : fin.all.length * [true, false].length = 2 * size P := Nat.mul_comm _ _
    omega
  · intro t x y h
    have b := (nextE h).2
    by_cases c : t = x.2
    · rw [if_pos c] at b; exact ((hs x.1).1 _ b).1
    · rw [if_neg c] at b; exact (hs x.1).2.1 _ b
  · intro x q h
    rcases (hs x.1).2.2 q h with a | a
    · refine ⟨x.2, x.2, ?_⟩
      show Option.map _ (if x.2 = x.2 then _ else _) = _
      rw [if_pos rfl]; show Option.map _ (split x.1).choose.1 = _; rw [a]; rfl
    · refine ⟨!x.2, !x.2, ?_⟩
      show Option.map _ (if (!x.2) = x.2 then _ else _) = _
      rw [if_neg (by cases x.2 <;> simp)]
      show Option.map _ (split x.1).choose.2 = _; rw [a]; rfl

theorem Plan.sure (N : Plan X) : N.springs.snaps.Sure (- N.R) N.R Plan.Start := by
  intro h s g c n l m
  obtain ⟨x, e, a⟩ := Plan.comes_at c
  subst e
  rcases Plan.notch a n l m with b | ⟨t, y, e, p⟩
  · exact ⟨_, .rest, Plan.still_at l m b.2.2, fun u r _ => (Plan.still_at l m b.2.2).stays r⟩
  · exact ⟨_, (Plan.avalanche l m e p).1, Plan.still_at l m (Plan.early_next l m e p).2.2,
      (Plan.avalanche l m e p).2⟩

open Classical in
/-- **One knob without silent snaps.** Ask that every notch can be made and has one outcome, and
that what is seen changes whenever something snaps. Then one knob plays exactly the finite puzzles
with two properties. No position has more than two moves. From every position one can come to a
position with at most one move. At most six parts for each position are enough. -/
theorem loud_knob [Nonempty P] [fin : Listed P] (Z : Puzzle P) :
    (∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.snaps.Sure (- top) top start ∧ S.snaps.Loud (- top) top start see ∧
        S.parts.length ≤ 6 * size P ∧ (S.snaps.mech (- top) top start see).Is Z) ↔
    (∀ p a b c, Z.move p a → Z.move p b → Z.move p c → a = b ∨ a = c ∨ b = c) ∧
      ∀ p, ∃ k q, Z.Route p k q ∧ Narrow Z q := by
  constructor
  · intro ⟨V, S, top, start, see, sure, loud, _, is⟩
    have turns : ∀ (s : (S.snaps.mech (- top) top start see).State) q,
        Z.move ((S.snaps.mech (- top) top start see).look s) q → ∃ b d,
          (S.snaps.mech (- top) top start see).Play s 0 b ∧
          (S.snaps.mech (- top) top start see).step b d ∧
          (S.snaps.mech (- top) top start see).look d ≠
            (S.snaps.mech (- top) top start see).look b ∧ see d.1.2 = q := by
      intro s q m
      obtain ⟨t, p, e⟩ := (is.same s 1 q).2 (.move .stay m)
      obtain ⟨b, d, x, y, z, w⟩ := one_turn p rfl
      exact ⟨b, d, x, y, z, w.symm.trans e⟩
    constructor
    · intro p a b c ma mb mc
      obtain ⟨s, e⟩ := is.shows p
      subst e
      obtain ⟨a1, a2, pa, sa, na, ea⟩ := turns s a ma
      obtain ⟨b1, b2, pb, sb, nb, eb⟩ := turns s b mb
      obtain ⟨c1, c2, pc, sc, nc, ec⟩ := turns s c mc
      have up := @same_way P V S.snaps (- top) top start see sure loud s
      subst ea; subst eb; subst ec
      rcases sa.1 with ha | ha <;> rcases sb.1 with hb | hb <;> rcases sc.1 with hc | hc
      · exact .inl (by rw [up (δ := 1) (.inl rfl) pa sa na pb sb nb ha hb])
      · exact .inl (by rw [up (δ := 1) (.inl rfl) pa sa na pb sb nb ha hb])
      · exact .inr (.inl (by rw [up (δ := 1) (.inl rfl) pa sa na pc sc nc ha hc]))
      · exact .inr (.inr (by rw [up (δ := -1) (.inr rfl) pb sb nb pc sc nc (by omega)
          (by omega)]))
      · exact .inr (.inr (by rw [up (δ := 1) (.inl rfl) pb sb nb pc sc nc hb hc]))
      · exact .inr (.inl (by rw [up (δ := -1) (.inr rfl) pa sa na pc sc nc (by omega)
          (by omega)]))
      · exact .inl (by rw [up (δ := -1) (.inr rfl) pa sa na pb sb nb (by omega)
          (by omega)])
      · exact .inl (by rw [up (δ := -1) (.inr rfl) pa sa na pb sb nb (by omega)
          (by omega)])
    · intro p
      obtain ⟨s, e⟩ := is.shows p
      subst e
      have r := comes_range s.2
      obtain ⟨k, b, pl, h⟩ := climb sure (see := see) (top - s.1.1).toNat s (by
        have := Int.toNat_of_nonneg (show 0 ≤ top - s.1.1 by omega); omega)
      refine ⟨k, _, (is.same s k _).1 ⟨b, pl, rfl⟩, fun q q' m m' => ?_⟩
      obtain ⟨a1, a2, pa, sa, na, ea⟩ := turns b q m
      obtain ⟨b1, b2, pb, sb, nb, eb⟩ := turns b q' m'
      have down : ∀ {a1 a2}, (S.snaps.mech (- top) top start see).Play b 0 a1 →
          (S.snaps.mech (- top) top start see).step a1 a2 →
          (S.snaps.mech (- top) top start see).look a2 ≠
            (S.snaps.mech (- top) top start see).look a1 → a2.1.1 = a1.1.1 + -1 := by
        intro a1 a2 pa sa na
        rcases sa.1 with ha | ha
        · exfalso
          obtain ⟨e, r⟩ := quiet_way loud pa rfl
          have q := r a2.1.1 (.inr ⟨by omega, by have := sa.2.2.1; omega⟩)
          rw [← e] at q
          exact na (by show see a2.1.2 = see a1.1.2; rw [q.stays sa.2.2.2.1])
        · exact ha
      rw [← ea, ← eb, same_way sure loud (.inr rfl) pa sa na pb sb nb (down pa sa na)
        (down pb sb nb)]
  · intro ⟨two, out⟩
    obtain ⟨N, len, mv, all⟩ := narrow_plan Z two out
    let see : Pose (Plan.Part (P × Bool)) → P := fun s =>
      if h : ∃ x, s = Plan.at_ x then h.choose.1 else Classical.choice inferInstance
    have shown : ∀ x : P × Bool, see (Plan.at_ x) = x.1 := by
      intro x
      have h : ∃ y, Plan.at_ x = Plan.at_ y := ⟨x, rfl⟩
      show dite _ _ _ = _
      rw [dif_pos h, ← Plan.at_inj h.choose_spec]
    refine ⟨_, N.springs, N.R, Plan.Start, see, N.sure, ?_, ?_, ?_⟩
    · intro a b s ne
      obtain ⟨x, e, _⟩ := Plan.state_at (N := N) a
      rcases Plan.outcome e s with ⟨_, f⟩ | ⟨t, y, e', _, f⟩
      · exact absurd (f.trans e.symm) ne
      · rw [e, f, shown, shown]
        intro c
        have := mv e'
        rw [c] at this
        exact Z.changes _ this
    · show N.list.length ≤ _
      rw [N.list_length]; omega
    · refine Mech.is_iff.2 ((N.machine_plays (look := fun x => x.1) shown).trans ?_)
      refine ⟨fun x p => x.1 = p, Match.of_steps (fun r => r.symm) ?_ ?_, fun x => ⟨_, rfl⟩,
        fun p => ⟨(p, true), rfl⟩⟩
      · intro x p y r ⟨t, e⟩
        subst r
        have m := mv e
        have ne : y.1 ≠ x.1 := fun c => by rw [c] at m; exact Z.changes _ m
        exact ⟨1, y.1, .turn (M := Z.mech) .stay m ne, rfl, fun c => absurd c ne, fun _ => rfl⟩
      · intro x p q r m
        subst r
        obtain ⟨t, c, e⟩ := all x q m
        have ne : q ≠ x.1 := fun c => by
          have m : Z.move x.1 q := m
          rw [c] at m; exact Z.changes _ m
        exact ⟨1, (q, c), .turn (M := N.mech fun x => x.1) .stay ⟨t, e⟩ ne, rfl,
          fun c => absurd c ne, fun _ => rfl⟩


/-! ### Counting strokes -/

/-- The knob goes from `h` straight to `g` in notches of `δ`, and after every notch the parts snap
until all rest. -/
inductive Snaps.Sweep (S : Snaps V) (δ : Int) (h : Int) (s : Pose V) : Int → Pose V → Prop
  | rest : S.Sweep δ h s h s
  | notch {g t u} : S.Sweep δ h s g t → S.Run (g + δ) t u → S.Still (g + δ) u →
      S.Sweep δ h s (g + δ) u

/-- One full stroke. The knob goes from the lower stop up to the upper stop and back. -/
def Snaps.Stroke (S : Snaps V) (low top : Int) (s u : Pose V) : Prop :=
  ∃ t, S.Sweep 1 low s top t ∧ S.Sweep (-1) top t low u

variable {m : Nat}

/-- One more, and after the last number comes 0. -/
def up1 (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def countNext : Bool → Fin m × Bool → Option (Fin m × Bool)
  | true, (i, false) => some (i, true)
  | false, (i, true) => some (up1 i, false)
  | _, _ => none

theorem count_plan (m : Nat) : ∃ N : Plan (Fin m × Bool), N.next = countNext ∧
    N.places.length ≤ 2 * m := by
  obtain ⟨l, nd, sub, le⟩ := once_each (pairs (below m) [true, false])
  rw [pairs_length, below_length] at le
  refine ⟨⟨l, nd, fun x => sub _ (pairs_mem (by cases x.2 <;> simp) (below_mem x.1)), countNext,
    fun x => x.2, ?_, fun t x => if t = x.2 then 0 else 1, ?_, 1, ?_⟩, rfl, ?_⟩
  · intro t x y e
    obtain ⟨i, b⟩ := x
    cases t <;> cases b <;> simp [countNext] at e <;> rw [← e]
  · intro t x y e
    obtain ⟨i, b⟩ := x
    cases t <;> cases b <;> simp [countNext] at e <;> rw [← e] <;> simp
  · intro t x; show (if t = x.2 then 0 else 1) ≤ 1; split <;> omega
  · have : m * [true, false].length = 2 * m := Nat.mul_comm _ _
    show l.length ≤ _; omega

section count

variable {N : Plan (Fin m × Bool)} (e : N.next = countNext)

include e

theorem sweep_up {i : Fin m} {h g : Int} {t : Pose (Plan.Part (Fin m × Bool))}
    (z : N.Early h (i, false)) (w : N.springs.snaps.Sweep 1 h (Plan.at_ (i, false)) g t) :
    g ≤ N.R → ∃ b, t = Plan.at_ (i, b) ∧ N.Early g (i, b) := by
  have low := z.1
  have ge : ∀ {g t}, N.springs.snaps.Sweep 1 h (Plan.at_ (i, false)) g t → h ≤ g := by
    intro g t w
    induction w with
    | rest => exact Int.le_refl _
    | notch _ _ _ ih => omega
  induction w with
  | rest => exact fun _ => ⟨false, rfl, z⟩
  | @notch g t u w r q ih =>
    intro le
    obtain ⟨b, a, y⟩ := ih (by omega)
    subst a
    have := ge w
    rcases Plan.notch y (.inl rfl) (by omega) le with c | ⟨t', x, n, p⟩
    · exact ⟨b, (Plan.still_at c.1 c.2.1 c.2.2).stays r, c⟩
    · have E := Plan.early_next (by omega) le n p
      have U := (Plan.avalanche (by omega) le n p).2 _ r q
      have early := y.2.2 t' x n
      rw [e] at n
      cases t' <;> cases b <;> simp [countNext] at n
      · simp only [push, if_false, Bool.false_eq_true] at p early; omega
      · subst n; exact ⟨true, U, E⟩

theorem sweep_down {i : Fin m} {h g : Int} {t : Pose (Plan.Part (Fin m × Bool))}
    (z : N.Early h (i, true)) (w : N.springs.snaps.Sweep (-1) h (Plan.at_ (i, true)) g t) :
    - N.R ≤ g → ∃ x, (x = (i, true) ∨ x = (up1 i, false)) ∧ t = Plan.at_ x ∧ N.Early g x := by
  have high := z.2.1
  have ge : ∀ {g t}, N.springs.snaps.Sweep (-1) h (Plan.at_ (i, true)) g t → g ≤ h := by
    intro g t w
    induction w with
    | rest => exact Int.le_refl _
    | notch _ _ _ ih => omega
  induction w with
  | rest => exact fun _ => ⟨_, .inl rfl, rfl, z⟩
  | @notch g t u w r q ih =>
    intro le
    obtain ⟨b, o, a, y⟩ := ih (by omega)
    subst a
    have := ge w
    rcases Plan.notch y (.inr rfl) le (by omega) with c | ⟨t', x, n, p⟩
    · exact ⟨b, o, (Plan.still_at c.1 c.2.1 c.2.2).stays r, c⟩
    · have E := Plan.early_next le (by omega) n p
      have U := (Plan.avalanche le (by omega) n p).2 _ r q
      have early := y.2.2 t' x n
      have p : push t' (g + -1) = N.trip t' b := p
      rw [e] at n
      cases t'
      · rcases o with o | o <;> subst o <;> simp [countNext] at n
        subst n; exact ⟨_, .inr rfl, U, E⟩
      · simp only [push, if_true] at p early; omega

theorem ends {x : Fin m × Bool} :
    (N.Early N.R x → x.2 = true) ∧ (N.Early (- N.R) x → x.2 = false) := by
  obtain ⟨i, b⟩ := x
  constructor <;> intro z <;> cases b <;> first | rfl | exfalso
  · have := z.2.2 true (i, true) (by rw [e]; rfl)
    have := N.trip_bounds true (i, false)
    simp only [push, if_true] at *; omega
  · have := z.2.2 false (up1 i, false) (by rw [e]; rfl)
    have := N.trip_bounds false (i, true)
    simp only [push, if_false, Bool.false_eq_true] at *; omega

omit e in
theorem can_sweep {δ : Int} (unit : δ = 1 ∨ δ = -1) : ∀ (n : Nat) {h : Int}
    {s : Pose (Plan.Part (Fin m × Bool))} {x}, s = Plan.at_ x → N.Early h x →
      - N.R ≤ h + δ * n → h + δ * n ≤ N.R → ∃ t, N.springs.snaps.Sweep δ h s (h + δ * n) t := by
  have key : ∀ (n : Nat) {h : Int} {x}, N.Early h x → - N.R ≤ h + δ * n → h + δ * n ≤ N.R →
      ∃ y, N.Early (h + δ * n) y ∧
        N.springs.snaps.Sweep δ h (Plan.at_ x) (h + δ * n) (Plan.at_ y) := by
    intro n
    induction n with
    | zero => intro h x z _ _; simp only [Int.Nat.cast_ofNat_Int, Int.mul_zero, Int.add_zero]
              exact ⟨x, by simpa using z, by simpa using Snaps.Sweep.rest⟩
    | succ n ih =>
      intro h x z l k
      have l0 := z.1; have k0 := z.2.1
      have eq : h + δ * ((n + 1 : Nat) : Int) = h + δ * n + δ := by
        rcases unit with u | u <;> subst u <;> omega
      rw [eq] at l k ⊢
      obtain ⟨y, E, w⟩ := ih z (by rcases unit with u | u <;> subst u <;> omega)
        (by rcases unit with u | u <;> subst u <;> omega)
      rcases Plan.notch E (g := h + δ * n + δ) (by omega) l k with c | ⟨t', x', n', p⟩
      · exact ⟨y, c, .notch w .rest (Plan.still_at l k c.2.2)⟩
      · have E' := Plan.early_next l k n' p
        exact ⟨x', E', .notch w (Plan.avalanche l k n' p).1 (Plan.still_at l k E'.2.2)⟩
  intro n h s x a z l k
  subst a
  obtain ⟨y, _, w⟩ := key n z l k
  exact ⟨_, w⟩

end count

open Classical in
/-- **A few snaps count the strokes.** For every `m` there are at most `6 m` snapping parts on
springs with a reading from 0 to `m - 1`. At the lower stop there is a resting pose for every
number. From there a full stroke can be made, and every full stroke ends in the resting pose of the
next number. After `m - 1` comes 0. -/
theorem stroke_counter (m : Nat) (pos : 0 < m) :
    ∃ (V : Type) (S : Springs V) (top : Int) (rest : Fin m → Pose V) (see : Pose V → Fin m),
      S.parts.length ≤ 6 * m ∧ 0 < top ∧ ∀ i, see (rest i) = i ∧ S.snaps.Still (- top) (rest i) ∧
        (∃ u, S.snaps.Stroke (- top) top (rest i) u) ∧
        ∀ u, S.snaps.Stroke (- top) top (rest i) u → u = rest (up1 i) := by
  obtain ⟨N, e, le⟩ := count_plan m
  have Rp := N.R_pos
  have start : ∀ i, N.Early (- N.R) (i, false) := by
    intro i
    refine ⟨Int.le_refl _, by omega, fun t y a => ?_⟩
    rw [e] at a
    cases t <;> simp [countNext] at a
    have := N.trip_bounds true (i, false)
    have := N.Rbig; have := N.square; have := N.gpos
    simp only [push, if_true]; omega
  refine ⟨_, N.springs, N.R, fun i => Plan.at_ (i, false), fun s =>
    if h : ∃ x, s = Plan.at_ x then h.choose.1 else ⟨0, pos⟩, ?_, Rp, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · show N.list.length ≤ _; rw [N.list_length]; omega
  · have h : ∃ y, Plan.at_ (i, false) = Plan.at_ y := ⟨_, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, ← Plan.at_inj h.choose_spec]
  · exact Plan.still_at (start i).1 (start i).2.1 (start i).2.2
  · have nat := Int.toNat_of_nonneg (show 0 ≤ 2 * N.R by omega)
    obtain ⟨t, w⟩ := can_sweep (.inl rfl) (2 * N.R).toNat rfl (start i) (by omega) (by omega)
    rw [nat, show - N.R + 1 * (2 * N.R) = N.R by omega] at w
    obtain ⟨b, a, z⟩ := sweep_up e (start i) w (Int.le_refl _)
    obtain ⟨u, w'⟩ := can_sweep (.inr rfl) (2 * N.R).toNat a z (by omega) (by omega)
    rw [nat, show N.R + -1 * (2 * N.R) = - N.R by omega] at w'
    exact ⟨u, t, w, w'⟩
  · intro u ⟨t, w, w'⟩
    obtain ⟨b, a, z⟩ := sweep_up e (start i) w (Int.le_refl _)
    have := (ends e).1 z
    simp only at this; subst this; subst a
    obtain ⟨x, o, a, z'⟩ := sweep_down e z w' (Int.le_refl _)
    have f := (ends e).2 z'
    rcases o with o | o <;> subst o
    · cases f
    · exact a

/-- **A pose that rests at both stops is not moved by a stroke.** Here a pose that rests at both
stops also rests in between, as it does for parts on springs. So a counter up to `m > 1` needs `m`
poses at the lower stop and `m` other ones at the upper stop. -/
theorem no_double {S : Snaps V} {low top : Int} {s t u : Pose V} (len : low ≤ top)
    (single : ∀ h s, S.Still low s → S.Still top s → low ≤ h → h ≤ top → S.Still h s)
    (lower : S.Still low s) (upper : S.Still top s) (w : S.Stroke low top s u) : u = s := by
  have all := fun h => single h s lower upper
  obtain ⟨t, a, b⟩ := w
  have up : ∀ {g t}, S.Sweep 1 low s g t → low ≤ g ∧ (g ≤ top → t = s) := by
    intro g t w
    induction w with
    | rest => exact ⟨Int.le_refl _, fun _ => rfl⟩
    | @notch g t u _ r _ ih =>
      refine ⟨by omega, fun le => ?_⟩
      have := ih.2 (by omega)
      subst this
      exact (all _ (by omega) le).stays r
  have e := (up a).2 (Int.le_refl _)
  subst e
  have down : ∀ {g u}, S.Sweep (-1) top t g u → g ≤ top ∧ (low ≤ g → u = t) := by
    intro g t w
    induction w with
    | rest => exact ⟨Int.le_refl _, fun _ => rfl⟩
    | @notch g t u _ r _ ih =>
      refine ⟨by omega, fun le => ?_⟩
      have := ih.2 (by omega)
      subst this
      exact (all _ le (by omega)).stays r
  exact (down b).2 (Int.le_refl _)

end OneKnob

#print axioms OneKnob.return_point
#print axioms OneKnob.no_counting
#print axioms OneKnob.occurs_iff
#print axioms OneKnob.all_occur_iff
#print axioms OneKnob.chain_occurs_iff
#print axioms OneKnob.one_knob
#print axioms OneKnob.every_puzzle
#print axioms OneKnob.knob_plays_finite
#print axioms OneKnob.loud_knob
#print axioms OneKnob.stroke_counter
#print axioms OneKnob.no_double
