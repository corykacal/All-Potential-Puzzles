-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace OneKnob
open Motion

variable {P V : Type}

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

end OneKnob

#print axioms OneKnob.return_point
#print axioms OneKnob.no_counting
#print axioms OneKnob.occurs_iff
#print axioms OneKnob.all_occur_iff
#print axioms OneKnob.chain_occurs_iff
