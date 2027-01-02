-- WORK IN PROGRESS: 0 sorry left
-- Open: counts of steps, wheels, loops, header.
import GridMotion
import PairGates
namespace CrossbarGrid
open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le neg neg_neg neg_le neg_zero neg_shift)

variable {I K T : Type}

/-! ### Small facts about the line -/

theorem lt_trans [Continuum T] {r s t : T} (h : lt r s) (i : lt s t) : lt r t :=
  lt_of_lt_le h (le_of_lt i)

theorem lt_mark [Line T] {m n : Int} (h : m < n) : lt (mark m : T) (mark n) := fun c => by
  have := whole_mono c
  rw [whole_mark, whole_mark] at this
  omega

theorem le_mark [Line T] {m n : Int} : le (mark m : T) (mark n) ↔ m ≤ n :=
  ⟨fun h => Int.not_lt.1 fun c => lt_mark c h, mark_le⟩

theorem mark_lt [Line T] {m n : Int} : lt (mark m : T) (mark n) ↔ m < n :=
  ⟨fun h => Int.not_le.1 fun c => h (mark_le c), lt_mark⟩

theorem below_next [Line T] (t : T) : lt t (mark (whole t + 1)) := fun c => by
  have := whole_mono c
  rw [whole_mark] at this
  omega

/-! ### Tracks, places and walks -/

/-- A point of a track. A track `some m` runs from place 0 to place `m`. A track `none` has no
ends. -/
def On [Line T] (track : Option Nat) (x : T) : Prop :=
  ∀ m, track = some m → le zero x ∧ le x (mark m)

/-- A place of a track. -/
def Seat (track : Option Nat) (a : Int) : Prop := ∀ m, track = some m → 0 ≤ a ∧ a ≤ m

/-- Sliders with forbidden patterns. A pattern names some of the sliders and one place for each of
them. -/
structure Board (K I : Type) where
  track : I → Option Nat
  part : K → I → Prop
  place : K → I → Int

/-- A legal grid pose. Every slider is at a place of its track and no pattern is complete. -/
def Board.Good (B : Board K I) (g : I → Int) : Prop :=
  (∀ i, Seat (B.track i) (g i)) ∧ ∀ k, ¬ ∀ i, B.part k i → g i = B.place k i

/-- A pose between places. `F k` is the set of poses in which the pattern `k` collides. -/
def Board.Free [Line T] (B : Board K I) (F : K → (I → T) → Prop) (x : I → T) : Prop :=
  (∀ i, On (B.track i) (x i)) ∧ ∀ k, ¬ F k x

/-- Slider `i` moves by one place and the others rest. -/
def Turn (i : I) (g h : I → Int) : Prop := (h i = g i + 1 ∨ g i = h i + 1) ∧ ∀ j, j ≠ i → h j = g j

/-- A walk of `n` whole steps through the poses in `G`. -/
inductive Steps (G : (I → Int) → Prop) (g : I → Int) : Nat → (I → Int) → Prop
  | stay : G g → Steps G g 0 g
  | step {n h k i} : Steps G g n h → Turn i h k → G k → Steps G g (n + 1) k

/-- A continuous motion from `x` to `y` through the poses in `X`. All sliders may move at once. -/
def Motion [Line T] (X : (I → T) → Prop) (x y : I → T) : Prop :=
  ∃ path : T → I → T, (∀ i, Continuous fun t => path t i) ∧ (∀ t, X (path t)) ∧
    ∃ s e, path s = x ∧ path e = y

/-- A grid pose on the line. -/
def spot [Line T] (g : I → Int) : I → T := fun i => mark (g i)

theorem Turn.symm {i : I} {g h : I → Int} (t : Turn i g h) : Turn i h g :=
  ⟨t.1.symm, fun j ne => (t.2 j ne).symm⟩

theorem Steps.first {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} (w : Steps G g n h) : G g := by
  induction w with
  | stay ok => exact ok
  | step _ _ _ ih => exact ih

theorem Steps.last {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} : Steps G g n h → G h
  | .stay ok => ok
  | .step _ _ ok => ok

theorem Steps.trans {G : (I → Int) → Prop} {g h k : I → Int} {m n : Nat} (u : Steps G g m h)
    (v : Steps G h n k) : Steps G g (m + n) k := by
  induction v with
  | stay _ => exact u
  | step _ t ok ih => exact .step ih t ok

theorem Steps.symm {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} (u : Steps G g n h) :
    Steps G h n g := by
  induction u with
  | stay ok => exact .stay ok
  | step w t ok ih =>
    have := (Steps.step (.stay ok) t.symm w.last).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at this

/-! ### Rounding at pivots -/

/-- One pivot strictly inside every cell of every track. -/
def Pivots [Line T] (c : I → Int → T) : Prop :=
  ∀ i k, lt (mark k) (c i k) ∧ lt (c i k) (mark (k + 1))

/-- `a` is the place to which `t` is rounded. A point that sits on a pivot has two such places. -/
def Near1 [Line T] (c : Int → T) (t : T) (a : Int) : Prop := le (c (a - 1)) t ∧ le t (c a)

/-- `g` is a rounding of the pose `x`. -/
def Rounds [Line T] (c : I → Int → T) (x : I → T) (g : I → Int) : Prop :=
  ∀ i, Near1 (c i) (x i) (g i)

section
variable [Continuum T] {c : Int → T} (hc : ∀ k, lt (mark k) (c k) ∧ lt (c k) (mark (k + 1)))
include hc

theorem pivot_le {a b : Int} : le (c a) (c b) ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.1 fun l => ?_
    exact lt_trans (lt_of_lt_le (hc b).2 (mark_le (by omega : b + 1 ≤ a))) (hc a).1 h
  · intro h
    by_cases e : a = b
    · subst e
      exact le_self _
    · exact le_of_lt (lt_trans (lt_of_lt_le (hc a).2 (mark_le (by omega : a + 1 ≤ b))) (hc b).1)

theorem near_exists (t : T) : ∃ a, Near1 c t a := by
  by_cases h : le t (c (whole t))
  · refine ⟨whole t, ?_, h⟩
    have := lt_of_lt_le (hc (whole t - 1)).2 (mark_le (by omega : whole t - 1 + 1 ≤ whole t))
    exact le_trans (le_of_lt this) (floor_le t)
  · refine ⟨whole t + 1, ?_, ?_⟩
    · rw [Int.add_sub_cancel]
      exact le_of_lt h
    · exact le_of_lt (lt_trans (below_next t) (hc _).1)

theorem near_mark {a b : Int} : Near1 c (mark a) b ↔ b = a := by
  constructor
  · rintro ⟨h, h'⟩
    have u := mark_lt.1 (lt_of_lt_le (hc (b - 1)).1 h)
    have v := mark_lt.1 (lt_of_le_lt h' (hc b).2)
    omega
  · rintro rfl
    refine ⟨?_, le_of_lt (hc b).1⟩
    have := (hc (b - 1)).2
    rw [Int.sub_add_cancel] at this
    exact le_of_lt this

theorem near_close {t : T} {a b : Int} (h : Near1 c t a) (h' : Near1 c t b) : a ≤ b + 1 := by
  have := (pivot_le hc).1 (le_trans h.1 h'.2)
  omega

theorem near_range {t : T} {a : Int} (h : Near1 c t a) :
    lt (mark (a - 1)) t ∧ lt t (mark (a + 1)) :=
  ⟨lt_of_lt_le (hc (a - 1)).1 h.1, lt_of_le_lt h.2 (hc a).2⟩

theorem near_seat {track : Option Nat} {t : T} {a : Int} (on : On track t) (h : Near1 c t a) :
    Seat track a := by
  intro m e
  obtain ⟨u, v⟩ := on m e
  obtain ⟨l, r⟩ := near_range hc h
  rw [← mark_zero] at u
  have := mark_lt.1 (lt_of_le_lt u r)
  have := mark_lt.1 (lt_of_lt_le l v)
  omega

/-- Shortly before and after the time `t` a moving point has no roundings that it does not have at
the time `t`. -/
theorem near_around {f : T → T} (cf : Continuous f) (t : T) :
    Around t fun w => ∀ a, Near1 c (f w) a → Near1 c (f t) a := by
  have low := floor_le (f t)
  have high := below_next (f t)
  generalize whole (f t) = k at low high
  obtain ⟨b, hb, hb'⟩ : ∃ b, lt (f t) (c b) ∧ le (c (b - 1)) (f t) := by
    by_cases h : lt (f t) (c k)
    · refine ⟨k, h, le_trans (le_of_lt ?_) low⟩
      have := (hc (k - 1)).2
      rwa [Int.sub_add_cancel] at this
    · refine ⟨k + 1, lt_trans high (hc _).1, ?_⟩
      rw [Int.add_sub_cancel]
      exact Classical.byContradiction h
  obtain ⟨a, ha, ha'⟩ : ∃ a, lt (c a) (f t) ∧ le (f t) (c (a + 1)) := by
    by_cases h : lt (c k) (f t)
    · exact ⟨k, h, le_of_lt (lt_trans high (hc _).1)⟩
    · refine ⟨k - 1, lt_of_lt_le ?_ low, ?_⟩
      · have := (hc (k - 1)).2
        rwa [Int.sub_add_cancel] at this
      · rw [Int.sub_add_cancel]
        exact Classical.byContradiction h
  refine (((cf t _).1 ha).and ((cf t _).2 hb)).mono fun w q v h => ⟨?_, ?_⟩
  · have : ¬ b ≤ v - 1 := fun l => lt_of_le_lt h.1 q.2 ((pivot_le hc).2 l)
    exact le_trans ((pivot_le hc).2 (by omega)) hb'
  · have : ¬ v ≤ a := fun l => lt_of_lt_le q.1 h.2 ((pivot_le hc).2 l)
    exact le_trans ha' ((pivot_le hc).2 (by omega))

end

/-! ### Two roundings of one pose -/

open Classical in
/-- The pose in which the sliders in `l` stand as in `h` and the others as in `g`. -/
noncomputable def blend (g h : I → Int) (l : List I) : I → Int := fun i => if i ∈ l then h i else g i

theorem blend_rule {Q : I → Int → Prop} {g h : I → Int} (a : ∀ i, Q i (g i)) (b : ∀ i, Q i (h i))
    (l : List I) (i : I) : Q i (blend g h l i) := by
  unfold blend
  by_cases m : i ∈ l
  · rw [if_pos m]
    exact b i
  · rw [if_neg m]
    exact a i

/-- Two poses that differ by at most one place for every slider are joined by at most one step for
every slider, if all mixtures of the two are good. -/
theorem blend_steps {G : (I → Int) → Prop} {g h : I → Int}
    (near : ∀ i, g i ≤ h i + 1 ∧ h i ≤ g i + 1) :
    ∀ l : List I, (∀ l' : List I, G (blend g h l')) →
      ∃ n, n ≤ l.length ∧ Steps G g n (blend g h l)
  | [], ok => by
    have e : blend g h [] = g := by
      funext i
      simp [blend]
    refine ⟨0, Nat.le_refl _, ?_⟩
    have := ok []
    rw [e] at this ⊢
    exact .stay this
  | i :: l, ok => by
    obtain ⟨n, le, w⟩ := blend_steps near l ok
    have other : ∀ j, j ≠ i → blend g h (i :: l) j = blend g h l j := by
      intro j ne
      unfold blend
      by_cases m : j ∈ l
      · rw [if_pos m, if_pos (List.mem_cons_of_mem i m)]
      · rw [if_neg m, if_neg fun c => (List.mem_cons.1 c).elim ne m]
    have here : blend g h (i :: l) i = h i := if_pos (List.mem_cons_self i l)
    by_cases same : blend g h l i = h i
    · have e : blend g h (i :: l) = blend g h l := by
        funext j
        by_cases c : j = i
        · rw [c, here, same]
        · exact other j c
      rw [e]
      exact ⟨n, Nat.le_succ_of_le le, w⟩
    · refine ⟨n + 1, Nat.succ_le_succ le, .step w (i := i) ⟨?_, other⟩ (ok _)⟩
      have : blend g h l i = g i := by
        unfold blend at same ⊢
        by_cases m : i ∈ l
        · rw [if_pos m] at same
          exact absurd rfl same
        · exact if_neg m
      rw [this] at same
      rw [here, this]
      have := near i
      omega

theorem blend_all {g h : I → Int} {sliders : List I} (all : ∀ i, i ∈ sliders) :
    blend g h sliders = h := by
  funext i
  exact if_pos (all i)

/-- What a rule about rounding has to give: every rounding of a pose in `X` is a grid pose in
`G`. -/
def Safe [Line T] (c : I → Int → T) (X : (I → T) → Prop) (G : (I → Int) → Prop) : Prop :=
  ∀ x g, X x → Rounds c x g → G g

theorem rounds_steps [Continuum T] {c : I → Int → T} (hc : Pivots c) {X : (I → T) → Prop}
    {G : (I → Int) → Prop} (safe : Safe c X G) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x : I → T} (ok : X x) {g h : I → Int} (hg : Rounds c x g) (hh : Rounds c x h) :
    ∃ n, n ≤ sliders.length ∧ Steps G g n h := by
  have w := blend_steps (G := G) (g := g) (h := h)
    (fun i => ⟨near_close (hc i) (hg i) (hh i), near_close (hc i) (hh i) (hg i)⟩) sliders
    (fun l => safe x _ ok fun i => blend_rule (Q := fun i a => Near1 (c i) (x i) a) hg hh l i)
  rwa [blend_all all] at w

theorem rounds_exists [Continuum T] {c : I → Int → T} (hc : Pivots c) (x : I → T) :
    ∃ g, Rounds c x g :=
  ⟨fun i => Classical.choose (near_exists (hc i) (x i)),
    fun i => Classical.choose_spec (near_exists (hc i) (x i))⟩

theorem rounds_spot [Continuum T] {c : I → Int → T} (hc : Pivots c) {g h : I → Int} :
    Rounds c (spot g) h ↔ h = g :=
  ⟨fun r => funext fun i => (near_mark (hc i)).1 (r i), fun e i => (near_mark (hc i)).2 (by rw [e])⟩

/-- **Motion gives steps.** A continuous motion joins only poses whose roundings are joined by whole
steps. -/
theorem motion_steps [Continuum T] {c : I → Int → T} (hc : Pivots c) {X : (I → T) → Prop}
    {G : (I → Int) → Prop} (safe : Safe c X G) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x y : I → T} (m : Motion X x y) {g h : I → Int} (hg : Rounds c x g) (hh : Rounds c y h) :
    ∃ n, Steps G g n h := by
  obtain ⟨path, cont, ok, s, e, rfl, rfl⟩ := m
  have loc : ∀ t, Around t fun w => ∀ g, Rounds c (path w) g → Rounds c (path t) g := fun t =>
    (Around.all (fun i => near_around (hc i) (cont i) t) sliders).mono
      fun w q g r i => q i (all i) _ (r i)
  have key := never_changes (C := fun t => ∃ v, Rounds c (path t) v ∧ ∃ n, Steps G g n v)
    (fun t => (loc t).mono fun w q => ⟨fun ⟨v, r, j⟩ => ⟨v, q v r, j⟩, fun ⟨v, r, n, j⟩ => by
      obtain ⟨u, ru⟩ := rounds_exists hc (path w)
      obtain ⟨k, _, i⟩ := rounds_steps hc safe all (ok t) r (q u ru)
      exact ⟨u, ru, n + k, j.trans i⟩⟩) (s := s) (e := e)
    ⟨g, hg, 0, .stay (safe _ _ (ok s) hg)⟩
  obtain ⟨v, r, n, j⟩ := key
  obtain ⟨k, _, i⟩ := rounds_steps hc safe all (ok e) r hh
  exact ⟨n + k, j.trans i⟩

/-! ### Motions can be joined -/

/-- A motion that rests at `x` up to the time zero and at `y` from the time `n` on. -/
def Run [Line T] (X : (I → T) → Prop) (x : I → T) (n : Nat) (y : I → T) : Prop :=
  ∃ path : T → I → T, (∀ i, Continuous fun t => path t i) ∧ (∀ t, X (path t)) ∧
    (∀ t, le t zero → path t = x) ∧ ∀ t, le (mark n) t → path t = y

theorem Run.motion [Line T] {X : (I → T) → Prop} {x y : I → T} {n : Nat} (u : Run X x n y) :
    Motion X x y :=
  let ⟨path, cont, ok, low, high⟩ := u
  ⟨path, cont, ok, zero, mark n, low _ (le_self _), high _ (le_self _)⟩

theorem Run.stay [Line T] {X : (I → T) → Prop} {x : I → T} (ok : X x) : Run X x 0 x :=
  ⟨fun _ => x, fun _ => continuous_const _, fun _ => ok, fun _ _ => rfl, fun _ _ => rfl⟩

open Classical in
theorem Run.trans [Continuum T] {X : (I → T) → Prop} {x y z : I → T} {m n : Nat}
    (u : Run X x m y) (v : Run X y n z) : Run X x (m + n) z := by
  obtain ⟨f, cf, okf, lf, rf⟩ := u
  obtain ⟨g, cg, okg, lg, rg⟩ := v
  have back : shift (mark m : T) (-m) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  have past : ∀ t : T, le (mark (m + n : Nat)) t → le (mark n) (shift t (-m)) := fun t h => by
    have := shift_mono (-m) h
    rwa [shift_mark, (by omega : ((m + n : Nat) : Int) + -(m : Int) = n)] at this
  let path : T → I → T := fun t i => if le t (mark m) then f t i else g (shift t (-m)) i
  have early : ∀ t, le t (mark m) → path t = f t := fun t h => funext fun i => if_pos h
  have late : ∀ t, ¬ le t (mark m) → path t = g (shift t (-m)) := fun t h =>
    funext fun i => if_neg h
  refine ⟨path, fun i => paste (cf i) ((cg i).comp (continuous_shift _)) ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · show f (mark m) i = g (shift (mark m) (-m)) i
    rw [back, rf _ (le_self _), lg _ (le_self _)]
  · by_cases i : le t (mark m)
    · rw [early t i]
      exact okf t
    · rw [late t i]
      exact okg _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · by_cases i : le t (mark m)
    · rw [early t i, rf t (le_trans (mark_le (by omega)) h), ← lg zero (le_self _)]
      refine rg _ (le_trans (past t h) ?_)
      rw [← back]
      exact shift_mono _ i
    · rw [late t i]
      exact rg _ (past t h)

theorem Run.symm [Continuum T] {X : (I → T) → Prop} {x y : I → T} {n : Nat} (u : Run X x n y) :
    Run X y n x := by
  obtain ⟨f, cf, ok, low, high⟩ := u
  refine ⟨fun t => f (shift (neg t) n), fun i =>
    (cf i).comp ((continuous_shift _).comp continuous_neg), fun t => ok _,
    fun t h => high _ ?_, fun t h => low _ ?_⟩
  · have := shift_mono n (neg_le h)
    rwa [neg_zero] at this
  · have := shift_mono n (neg_le h)
    rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this

/-- What a rule has to give for the way back: on a whole step between good poses nothing
collides. -/
def Open [Line T] (X : (I → T) → Prop) (G : (I → Int) → Prop) : Prop :=
  ∀ i g h (x : I → T), G g → G h → Turn i g h → (∀ j, j ≠ i → x j = mark (g j)) →
    ((le (mark (g i)) (x i) ∧ le (x i) (mark (h i))) ∨
      (le (mark (h i)) (x i) ∧ le (x i) (mark (g i)))) → X x

open Classical in
/-- **Steps give motion.** A walk of whole steps is a continuous motion that takes one unit of time
for each step. -/
theorem steps_run [Continuum T] {X : (I → T) → Prop} {G : (I → Int) → Prop} (free : Open X G)
    (rest : ∀ g, G g → X (spot g)) {g h : I → Int} {n : Nat} (w : Steps G g n h) :
    Run X (spot g) n (spot h) := by
  induction w with
  | stay ok => exact .stay (rest _ ok)
  | @step n h k i w t ok ih =>
    refine ih.trans (n := 1) ?_
    obtain ⟨e, unit, move⟩ : ∃ e : Int, (e = 1 ∨ e = -1) ∧ k i = h i + e :=
      t.1.elim (fun c => ⟨1, .inl rfl, c⟩) fun c => ⟨-1, .inr rfl, by omega⟩
    obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) unit
    let path : T → I → T := fun s j => if j = i then shift (θ s) (h i) else mark (h j)
    have here : ∀ s, path s i = shift (θ s) (h i) := fun _ => if_pos rfl
    have other : ∀ s j, j ≠ i → path s j = mark (h j) := fun _ _ c => if_neg c
    refine ⟨path, fun j => ?_, fun s => ?_, fun s c => ?_, fun s c => ?_⟩
    · by_cases c : j = i
      · simp only [path, if_pos c]
        exact (continuous_shift _).comp cont
      · simp only [path, if_neg c]
        exact continuous_const _
    · refine free i h k (path s) w.last ok t (other s) ?_
      rw [here, move, Int.add_comm (h i) e, ← shift_mark, ← Int.zero_add (h i), ← shift_mark,
        mark_zero, Int.zero_add]
      exact (mid s).imp (fun c => ⟨shift_mono _ c.1, shift_mono _ c.2⟩)
        fun c => ⟨shift_mono _ c.1, shift_mono _ c.2⟩
    · funext j
      by_cases d : j = i
      · rw [d, here, low s c]
        show shift zero (h i) = mark (h i)
        rfl
      · exact other s j d
    · funext j
      by_cases d : j = i
      · rw [d, here, high s c, shift_mark]
        show mark _ = mark (k i)
        rw [move, Int.add_comm]
      · rw [other s j d]
        show mark _ = mark (k j)
        rw [t.2 j d]

/-! ### Collision sets of any shape -/

/-- A walk of whole steps is a motion, if a pattern collides only with poses that are less than one
place away from all its places. -/
theorem shapes_run [Continuum T] (B : Board K I) {F : K → (I → T) → Prop}
    (outer : ∀ k x, F k x → ∀ i, B.part k i →
      lt (mark (B.place k i - 1)) (x i) ∧ lt (x i) (mark (B.place k i + 1)))
    {g h : I → Int} {n : Nat} (w : Steps B.Good g n h) : Run (B.Free F) (spot g) n (spot h) := by
  have free : Open (B.Free F) B.Good := by
    intro i g h x ok ok' t other mid
    refine ⟨fun j m e => ?_, fun k hit => ?_⟩
    · by_cases c : j = i
      · subst c
        have a := ok.1 j m e
        have b := ok'.1 j m e
        rw [← mark_zero]
        exact mid.elim (fun q => ⟨le_trans (mark_le a.1) q.1, le_trans q.2 (mark_le b.2)⟩)
          fun q => ⟨le_trans (mark_le b.1) q.1, le_trans q.2 (mark_le a.2)⟩
      · rw [other j c, ← mark_zero]
        exact ⟨mark_le (ok.1 j m e).1, mark_le (ok.1 j m e).2⟩
    · have near := outer k x hit
      have rest : ∀ j, j ≠ i → B.part k j → g j = B.place k j := fun j c p => by
        have := near j p
        rw [other j c] at this
        have := mark_lt.1 this.1
        have := mark_lt.1 (near j p |>.2 |> fun q => by rwa [other j c] at q)
        omega
      by_cases p : B.part k i
      · have q := near i p
        have one := t.1
        have : g i = B.place k i ∨ h i = B.place k i := by
          rcases mid with m | m
          · have := mark_lt.1 (lt_of_lt_le q.1 m.2)
            have := mark_lt.1 (lt_of_le_lt m.1 q.2)
            have := le_mark.1 (le_trans m.1 m.2)
            omega
          · have := mark_lt.1 (lt_of_lt_le q.1 m.2)
            have := mark_lt.1 (lt_of_le_lt m.1 q.2)
            have := le_mark.1 (le_trans m.1 m.2)
            omega
        rcases this with e | e
        · exact ok.2 k fun j pj => by
            by_cases c : j = i
            · rw [c]; exact e
            · exact rest j c pj
        · exact ok'.2 k fun j pj => by
            by_cases c : j = i
            · rw [c]; exact e
            · rw [t.2 j c]
              exact rest j c pj
      · exact ok.2 k fun j pj => rest j (fun c => p (c ▸ pj)) pj
  have still : ∀ g, B.Good g → B.Free F (spot g) := fun g ok => by
    refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
    · rw [← mark_zero]
      exact ⟨mark_le (ok.1 i m e).1, mark_le (ok.1 i m e).2⟩
    · have q := outer k _ hit i p
      have := mark_lt.1 q.1
      have := mark_lt.1 q.2
      omega
  exact steps_run free still w

/-- **Steps are enough for collision sets of any shape.** -/
theorem shapes_iff_steps [Continuum T] {sliders : List I} (all : ∀ i, i ∈ sliders)
    (B : Board K I) {F : K → (I → T) → Prop} {c : I → Int → T} (pivots : Pivots c)
    (inner : ∀ k x, (∀ i, On (B.track i) (x i)) →
      (∀ i, B.part k i → le (c i (B.place k i - 1)) (x i) ∧ le (x i) (c i (B.place k i))) → F k x)
    (outer : ∀ k x, F k x → ∀ i, B.part k i →
      lt (mark (B.place k i - 1)) (x i) ∧ lt (x i) (mark (B.place k i + 1)))
    {g h : I → Int} :
    Motion (B.Free F) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h := by
  have safe : Safe c (B.Free F) B.Good := fun x g ok r =>
    ⟨fun i => near_seat (pivots i) (ok.1 i) (r i), fun k hit => ok.2 k (inner k x ok.1 fun i p => by
      rw [← hit i p]
      exact r i)⟩
  exact ⟨fun m => motion_steps pivots safe all m ((rounds_spot pivots).2 rfl)
    ((rounds_spot pivots).2 rfl), fun ⟨_, w⟩ => (shapes_run B outer w).motion⟩

/-! ### Bumps of unequal width -/

/-- The bumps of a pattern collide when every slider of the pattern is strictly between the ends
`lo` and `hi` of its bump. -/
def Hit [Line T] (B : Board K I) (lo hi : K → I → T) (k : K) (x : I → T) : Prop :=
  ∀ i, B.part k i → lt (lo k i) (x i) ∧ lt (x i) (hi k i)

/-- The bumps and a pivot in every cell. A bump reaches past the pivot on both sides and stops at
the neighboring places at the latest. -/
structure Fit [Line T] (B : Board K I) (lo hi : K → I → T) (c : I → Int → T) : Prop where
  pivots : Pivots c
  low : ∀ k i, B.part k i → lt (lo k i) (c i (B.place k i - 1))
  high : ∀ k i, B.part k i → lt (c i (B.place k i)) (hi k i)
  below : ∀ k i, B.part k i → le (mark (B.place k i - 1)) (lo k i)
  above : ∀ k i, B.part k i → le (hi k i) (mark (B.place k i + 1))

section
variable [Continuum T] {B : Board K I} {lo hi : K → I → T} {c : I → Int → T}

theorem Fit.iff_steps (fit : Fit B lo hi c) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {g h : I → Int} :
    Motion (B.Free (Hit B lo hi)) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h :=
  shapes_iff_steps all B fit.pivots
    (fun k _ _ near i p => ⟨lt_of_lt_le (fit.low k i p) (near i p).1,
      lt_of_le_lt (near i p).2 (fit.high k i p)⟩)
    (fun k _ hit i p => ⟨lt_of_le_lt (fit.below k i p) (hit i p).1,
      lt_of_lt_le (hit i p).2 (fit.above k i p)⟩)

theorem Fit.safe (fit : Fit B lo hi c) : Safe c (B.Free (Hit B lo hi)) B.Good := fun x _ ok r =>
  ⟨fun i => near_seat (fit.pivots i) (ok.1 i) (r i), fun k hit => ok.2 k fun i p => by
    have q := r i
    rw [hit i p] at q
    exact ⟨lt_of_lt_le (fit.low k i p) q.1, lt_of_le_lt q.2 (fit.high k i p)⟩⟩

/-- `y` lies between `x` and the grid pose `g` for every slider. -/
def Toward (x : I → T) (g : I → Int) (y : I → T) : Prop :=
  ∀ i, (le (x i) (y i) ∧ le (y i) (mark (g i))) ∨ (le (mark (g i)) (y i) ∧ le (y i) (x i))

/-- A pose stays free while every slider goes straight to the place to which it is rounded. -/
theorem Fit.toward (fit : Fit B lo hi c) {x y : I → T} {g : I → Int}
    (ok : B.Free (Hit B lo hi) x) (r : Rounds c x g)
    (mid : Toward x g y) : B.Free (Hit B lo hi) y := by
  refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
  · have a := ok.1 i m e
    have b := near_seat (fit.pivots i) (ok.1 i) (r i) m e
    have b1 : le (zero : T) (mark (g i)) := by
      rw [← mark_zero]
      exact mark_le b.1
    exact (mid i).elim (fun q => ⟨le_trans a.1 q.1, le_trans q.2 (mark_le b.2)⟩)
      fun q => ⟨le_trans b1 q.1, le_trans q.2 a.2⟩
  · have h := hit i p
    have q := r i
    constructor
    · intro l
      -- `x i` is not above the bump's low end, so the slider is rounded to a smaller place
      have s : g i ≤ B.place k i - 1 := by
        have := mt (pivot_le (fit.pivots i)).2
          (lt_of_le_lt (le_trans q.1 l) (fit.low k i p))
        omega
      rcases mid i with m | m
      · exact h.1 (le_trans (le_trans m.2 (mark_le s)) (fit.below k i p))
      · exact h.1 (le_trans m.2 l)
    · intro l
      have s : B.place k i + 1 ≤ g i := by
        have := mt (pivot_le (fit.pivots i)).2
          (lt_of_lt_le (fit.high k i p) (le_trans l q.2))
        omega
      rcases mid i with m | m
      · exact h.2 (le_trans l m.1)
      · exact h.2 (le_trans (le_trans (fit.above k i p) (mark_le s)) m.1)

open Classical in
/-- The higher of two points. -/
noncomputable def upper (s t : T) : T := if le s t then t else s

theorem upper_le (s t : T) : le s (upper s t) ∧ le t (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rw [if_pos c]
    exact ⟨c, le_self _⟩
  · rw [if_neg c]
    exact ⟨le_self _, le_of_lt c⟩

theorem lower_le (s t : T) : le (lower s t) s ∧ le (lower s t) t := by
  unfold lower
  by_cases c : le s t
  · rw [if_pos c]
    exact ⟨le_self _, c⟩
  · rw [if_neg c]
    exact ⟨le_of_lt c, le_self _⟩

theorem upper_pick {Q : T → Prop} {s t : T} (a : Q s) (b : Q t) : Q (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rwa [if_pos c]
  · rwa [if_neg c]

theorem lower_pick {Q : T → Prop} {s t : T} (a : Q s) (b : Q t) : Q (lower s t) := by
  unfold lower
  by_cases c : le s t
  · rwa [if_pos c]
  · rwa [if_neg c]

open Classical in
/-- All sliders go straight to a grid pose that is less than one place away. -/
theorem straight_run {X : (I → T) → Prop} {x : I → T} {g : I → Int}
    (near : ∀ i, lt (mark (g i - 1)) (x i) ∧ lt (x i) (mark (g i + 1)))
    (ok : ∀ y, Toward x g y → X y) : Run X x 1 (spot g) := by
  obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) (e := 1) (Or.inl rfl)
  have mid : ∀ t, le zero (θ t) ∧ le (θ t) (mark 1) := fun t => (mid t).elim id fun c =>
    absurd (le_trans c.1 c.2) (by rw [← mark_zero]; exact lt_mark (by omega))
  let up (i : I) (t : T) : T := upper (shift (θ t) (g i - 1)) (x i)
  let down (i : I) (t : T) : T := lower (shift (neg (θ t)) (g i + 1)) (x i)
  have s0 : ∀ n : Int, shift (zero : T) n = mark n := fun _ => rfl
  have s1 : ∀ n : Int, shift (mark 1 : T) (n - 1) = mark n := fun n => by
    rw [shift_mark]; congr 1; omega
  have s2 : ∀ n : Int, shift (mark (-1) : T) (n + 1) = mark n := fun n => by
    rw [shift_mark]; congr 1; omega
  have c1 : ∀ a : T, Continuous fun w => upper w a := fun a =>
    paste (continuous_const _) continuous_id rfl
  have c2 : ∀ a : T, Continuous fun w => lower w a := fun a =>
    paste continuous_id (continuous_const _) rfl
  refine ⟨fun t i => if le (x i) (mark (g i)) then up i t else down i t, fun i => ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · by_cases a : le (x i) (mark (g i))
    · simp only [if_pos a]
      exact (c1 _).comp ((continuous_shift _).comp cont)
    · simp only [if_neg a]
      exact (c2 _).comp ((continuous_shift _).comp (continuous_neg.comp cont))
  · refine ok _ fun i => ?_
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      refine Or.inl ⟨(upper_le _ _).2, upper_pick (Q := fun z => le z (mark (g i))) ?_ a⟩
      rw [← s1 (g i)]
      exact shift_mono _ (mid t).2
    · rw [if_neg a]
      refine Or.inr ⟨lower_pick (Q := fun z => le (mark (g i)) z) ?_ (le_of_lt a), (lower_le _ _).2⟩
      rw [← s2 (g i), ← neg_mark]
      exact shift_mono _ (neg_le (mid t).2)
  · funext i
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      show upper _ _ = _
      rw [low t h, s0]
      exact if_pos (le_of_lt (near i).1)
    · rw [if_neg a]
      show lower _ _ = _
      rw [low t h, neg_zero, s0]
      exact if_neg (near i).2
  · funext i
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      show upper _ _ = mark _
      rw [high t h, s1]
      by_cases b : le (mark (g i)) (x i)
      · rw [antisymm a b]
        exact ite_self _
      · exact if_neg b
    · rw [if_neg a]
      show lower _ _ = mark _
      rw [high t h, neg_mark, s2]
      exact if_pos (le_of_lt a)

/-- A walk of whole steps is a motion. -/
theorem Fit.steps_run (fit : Fit B lo hi c) {g h : I → Int} {n : Nat} (w : Steps B.Good g n h) :
    Run (B.Free (Hit B lo hi)) (spot g) n (spot h) :=
  shapes_run B (fun k _ hit i p => ⟨lt_of_le_lt (fit.below k i p) (hit i p).1,
      lt_of_lt_le (hit i p).2 (fit.above k i p)⟩) w

/-- **Every free pose can go straight to a good grid pose.** -/
theorem Fit.settle (fit : Fit B lo hi c) {x : I → T} {g : I → Int}
    (ok : B.Free (Hit B lo hi) x) (r : Rounds c x g) :
    Run (B.Free (Hit B lo hi)) x 1 (spot g) :=
  straight_run (fun i => near_range (fit.pivots i) (r i)) fun _ mid => fit.toward ok r mid

/-- **All grid poses that a free pose can reach are joined by steps.** -/
theorem Fit.settle_one (fit : Fit B lo hi c) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x : I → T} {g h : I → Int} (a : Motion (B.Free (Hit B lo hi)) x (spot g))
    (b : Motion (B.Free (Hit B lo hi)) x (spot h)) : ∃ n, Steps B.Good g n h := by
  obtain ⟨v, r⟩ := rounds_exists fit.pivots x
  obtain ⟨m, u⟩ := motion_steps fit.pivots fit.safe all a r ((rounds_spot fit.pivots).2 rfl)
  obtain ⟨n, w⟩ := motion_steps fit.pivots fit.safe all b r ((rounds_spot fit.pivots).2 rfl)
  exact ⟨m + n, u.symm.trans w⟩

/-- A grid pose is free exactly when it is good. -/
theorem Fit.spot_free (fit : Fit B lo hi c) {g : I → Int} :
    B.Free (Hit B lo hi) (spot g) ↔ B.Good g := by
  refine ⟨fun ok => fit.safe _ _ ok ((rounds_spot fit.pivots).2 rfl), fun ok => ?_⟩
  refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
  · rw [← mark_zero]
    exact ⟨mark_le (ok.1 i m e).1, mark_le (ok.1 i m e).2⟩
  · have q := hit i p
    have := mark_lt.1 (lt_of_le_lt (fit.below k i p) q.1)
    have := mark_lt.1 (lt_of_lt_le q.2 (fit.above k i p))
    omega

end

/-! ### Opposing bumps overlap -/

section
variable [Continuum T]

/-- A finite list of points and another one to the right of it leave room for a point in
between. -/
theorem room {l r : T} (h : lt l r) : ∀ A B : List T, (∀ a, a ∈ A → lt a r) → (∀ b, b ∈ B → lt l b) →
    (∀ a b, a ∈ A → b ∈ B → lt a b) →
    ∃ c, lt l c ∧ lt c r ∧ (∀ a, a ∈ A → lt a c) ∧ ∀ b, b ∈ B → lt c b := by
  have top : ∀ (l : T) (A : List T), ∃ m, le l m ∧ (∀ a, a ∈ A → le a m) ∧ (m = l ∨ m ∈ A) := by
    intro l A
    induction A with
    | nil => exact ⟨l, le_self _, fun _ m => (nomatch m), .inl rfl⟩
    | cons a A ih =>
      obtain ⟨m, h, i, e⟩ := ih
      rcases total a m with c | c
      · exact ⟨m, h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ c) (i b),
          e.imp id (List.mem_cons_of_mem a)⟩
      · exact ⟨a, le_trans h c, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ le_self _)
          fun q => le_trans (i b q) c, .inr (List.mem_cons_self a A)⟩
  have bottom : ∀ (r : T) (A : List T), ∃ m, le m r ∧ (∀ a, a ∈ A → le m a) ∧ (m = r ∨ m ∈ A) := by
    intro r A
    induction A with
    | nil => exact ⟨r, le_self _, fun _ m => (nomatch m), .inl rfl⟩
    | cons a A ih =>
      obtain ⟨m, h, i, e⟩ := ih
      rcases total m a with c | c
      · exact ⟨m, h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ c) (i b),
          e.imp id (List.mem_cons_of_mem a)⟩
      · exact ⟨a, le_trans c h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ le_self _)
          fun q => le_trans c (i b q), .inr (List.mem_cons_self a A)⟩
  intro A B hA hB hAB
  obtain ⟨m, lm, am, em⟩ := top l A
  obtain ⟨n, nr, nb, en⟩ := bottom r B
  have mn : lt m n := by
    rcases em with rfl | hm <;> rcases en with rfl | hn
    · exact h
    · exact hB n hn
    · exact hA m hm
    · exact hAB m n hm hn
  obtain ⟨c, mc, cn⟩ := dense mn
  exact ⟨c, lt_of_le_lt lm mc, lt_of_lt_le cn nr, fun a q => lt_of_le_lt (am a q) mc,
    fun b q => lt_of_lt_le cn (nb b q)⟩

/-- Bumps that may all have different widths. Each bump contains its own place and no other place,
and two bumps of one slider at neighboring places overlap. -/
structure Bumps (B : Board K I) (lo hi : K → I → T) : Prop where
  low : ∀ k i, B.part k i → lt (lo k i) (mark (B.place k i))
  high : ∀ k i, B.part k i → lt (mark (B.place k i)) (hi k i)
  below : ∀ k i, B.part k i → le (mark (B.place k i - 1)) (lo k i)
  above : ∀ k i, B.part k i → le (hi k i) (mark (B.place k i + 1))
  overlap : ∀ k k' i, B.part k i → B.part k' i → B.place k' i = B.place k i + 1 → lt (lo k' i) (hi k i)

open Classical in
/-- With finitely many patterns overlap is enough for a common pivot in every cell. -/
theorem Bumps.fit {B : Board K I} {lo hi : K → I → T} (b : Bumps B lo hi) {patterns : List K}
    (all : ∀ k, k ∈ patterns) : ∃ c, Fit B lo hi c := by
  have one : ∀ i n, ∃ c, lt (mark n) c ∧ lt c (mark (n + 1)) ∧
      (∀ k, B.part k i → B.place k i = n + 1 → lt (lo k i) c) ∧
      ∀ k, B.part k i → B.place k i = n → lt c (hi k i) := by
    intro i n
    obtain ⟨c, h1, h2, h3, h4⟩ := room (T := T) (l := mark n) (r := mark (n + 1)) (lt_mark (by omega))
      ((patterns.filter fun k => decide (B.part k i ∧ B.place k i = n + 1)).map (lo · i))
      ((patterns.filter fun k => decide (B.part k i ∧ B.place k i = n)).map (hi · i))
      (by
        intro a q
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        rw [← e]
        exact b.low k i p)
      (by
        intro a q
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        rw [← e]
        exact b.high k i p)
      (by
        intro u v q q'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 q'
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        obtain ⟨p', e'⟩ := of_decide_eq_true (List.mem_filter.1 hk').2
        exact b.overlap k' k i p' p (by omega))
    refine ⟨c, h1, h2, fun k p e => h3 _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨all k, ?_⟩, rfl⟩),
      fun k p e => h4 _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨all k, ?_⟩, rfl⟩)⟩
    · exact decide_eq_true ⟨p, e⟩
    · exact decide_eq_true ⟨p, e⟩
  refine ⟨fun i n => Classical.choose (one i n), fun i n => ?_, fun k i p => ?_, fun k i p => ?_,
    b.below, b.above⟩
  · have := Classical.choose_spec (one i n)
    exact ⟨this.1, this.2.1⟩
  · exact (Classical.choose_spec (one i (B.place k i - 1))).2.2.1 k p (by omega)
  · exact (Classical.choose_spec (one i (B.place k i))).2.2.2 k p rfl

/-- **Steps are enough for bumps of unequal width, if opposing bumps overlap.** -/
theorem bumps_iff_steps {B : Board K I} {lo hi : K → I → T} (b : Bumps B lo hi) {patterns : List K}
    (allk : ∀ k, k ∈ patterns) {sliders : List I} (all : ∀ i, i ∈ sliders) {g h : I → Int} :
    Motion (B.Free (Hit B lo hi)) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h :=
  let ⟨_, fit⟩ := b.fit allk
  fit.iff_steps all

/-! ### One common radius -/

/-- The distance from `x` to the place `a` is less than `r`. -/
def Close (r x : T) (a : Int) : Prop := lt (shift (neg r) a) x ∧ lt x (shift r a)

/-- The radius is more than one half and at most one. Here `1/2 < r` is written as `1 - r < r`. -/
def InRange (r : T) : Prop := lt (shift (neg r) 1) r ∧ le r (mark 1)

theorem shift_lt {s t : T} (n : Int) (h : lt s t) : lt (shift s n) (shift t n) := fun c => h (by
  have := shift_mono (-n) c
  rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, shift_zero] at this)

theorem neg_mark_le {r : T} (h : le r (mark 1)) : le (mark (-1)) (neg r) := by
  rw [← neg_mark]
  exact neg_le h

/-- Bumps of radius `r` around the places. Any number `c` with `1 - r < c < r` gives a pivot in
every cell. -/
theorem InRange.fit {r c : T} (ok : InRange r) (h : lt (shift (neg r) 1) c) (h' : lt c r)
    (B : Board K I) : Fit B (fun k i => shift (neg r) (B.place k i))
      (fun k i => shift r (B.place k i)) (fun _ k => shift c k) := by
  have z : le (zero : T) (shift (neg r) 1) := by
    have := shift_mono 1 (neg_mark_le ok.2)
    rwa [shift_mark, Int.add_left_neg, mark_zero] at this
  refine ⟨fun _ k => ⟨?_, ?_⟩, fun k i _ => ?_, fun k i _ => ?_,
    fun k i _ => ?_, fun k i _ => ?_⟩
  · exact shift_lt k (lt_of_le_lt z h)
  · have := shift_lt k (lt_of_lt_le h' ok.2)
    rwa [shift_mark, Int.add_comm] at this
  · show lt (shift (neg r) (B.place k i)) (shift c (B.place k i - 1))
    have := shift_lt (B.place k i - 1) h
    rwa [shift_shift, (by omega : 1 + (B.place k i - 1) = B.place k i)] at this
  · exact shift_lt _ h'
  · show le (mark (B.place k i - 1)) (shift (neg r) (B.place k i))
    have := shift_mono (B.place k i) (neg_mark_le ok.2)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  · show le (shift r (B.place k i)) (mark (B.place k i + 1))
    have := shift_mono (B.place k i) ok.2
    rwa [shift_mark, Int.add_comm] at this

end

/-! ### The machines of `PairGates.lean` -/

open PairGates (Machine)

/-- The bars of the machine `M` between their places. Every bar is somewhere on its track from 0 to
its last place. For every pair of places that the rules forbid, not both bars are closer than `r` to
these places. -/
structure Fits [Continuum T] (M : Machine I) (r : T) (x : I → T) : Prop where
  track : ∀ i, le zero (x i) ∧ le (x i) (mark (M.top i))
  apart : ∀ i j, i ≠ j → ∀ a b : Nat, ¬ M.ok i j a b → ¬ (Close r (x i) a ∧ Close r (x j) b)

/-- The bars stand at the places `p`. -/
def at' [Line T] (p : I → Nat) : I → T := fun i => mark (p i)

/-- A forbidden pair of places of two different bars. -/
structure Clash (M : Machine I) where
  i : I
  j : I
  a : Nat
  b : Nat
  ne : i ≠ j
  bad : ¬ M.ok i j a b

open Classical in
/-- The rules of a machine as patterns. -/
noncomputable def board (M : Machine I) : Board (Clash M) I where
  track i := some (M.top i)
  part k m := m = k.i ∨ m = k.j
  place k m := if m = k.i then k.a else k.b

section
variable [Continuum T] {M : Machine I} {r : T} {p q : I → Nat}

theorem fits_free {x : I → T} : Fits M r x ↔
    (board M).Free (Hit (board M) (fun k i => shift (neg r) ((board M).place k i))
      (fun k i => shift r ((board M).place k i))) x := by
  have first : ∀ k : Clash M, (board M).place k k.i = k.a := fun k => if_pos rfl
  have second : ∀ k : Clash M, (board M).place k k.j = k.b := fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    refine ⟨fun i m e => ?_, fun k hit => ok.apart k.i k.j k.ne k.a k.b k.bad ⟨?_, ?_⟩⟩
    · cases e
      exact ok.track i
    · have : Close r (x k.i) ((board M).place k k.i) := hit k.i (.inl rfl)
      rwa [first] at this
    · have : Close r (x k.j) ((board M).place k k.j) := hit k.j (.inr rfl)
      rwa [second] at this
  · intro ok
    refine ⟨fun i => ok.1 i _ rfl, fun i j ne a b bad hit => ok.2 ⟨i, j, a, b, ne, bad⟩ fun m e => ?_⟩
    rcases e with e | e
    · have e : m = i := e
      subst e
      show Close r (x m) ((board M).place ⟨m, j, a, b, ne, bad⟩ m)
      rw [first ⟨m, j, a, b, ne, bad⟩]
      exact hit.1
    · have e : m = j := e
      subst e
      show Close r (x m) ((board M).place ⟨i, m, a, b, ne, bad⟩ m)
      rw [second ⟨i, m, a, b, ne, bad⟩]
      exact hit.2

theorem legal_good : (board M).Good (fun i => (p i : Int)) ↔ M.Legal p := by
  have first : ∀ k : Clash M, (board M).place k k.i = k.a := fun k => if_pos rfl
  have second : ∀ k : Clash M, (board M).place k k.j = k.b := fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    refine ⟨fun i => Int.ofNat_le.1 (ok.1 i _ rfl).2, fun i j ne => ?_⟩
    refine Classical.byContradiction fun bad => ok.2 ⟨i, j, p i, p j, ne, bad⟩ fun m e => ?_
    rcases e with e | e
    · have e : m = i := e
      subst e
      exact (first ⟨m, j, p m, p j, ne, bad⟩).symm
    · have e : m = j := e
      subst e
      exact (second ⟨i, m, p i, p m, ne, bad⟩).symm
  · intro ok
    refine ⟨fun i m e => ?_, fun k hit => k.bad ?_⟩
    · cases e
      exact ⟨Int.ofNat_nonneg _, Int.ofNat_le.2 (ok.low i)⟩
    · have a := hit k.i (.inl rfl)
      have b := hit k.j (.inr rfl)
      rw [first] at a
      rw [second] at b
      have := ok.fit k.i k.j k.ne
      rwa [Int.ofNat.inj a, Int.ofNat.inj b] at this

/-- Legal steps of the machine are steps through good grid poses. -/
theorem steps_machine (lp : M.Legal p) : (∃ n, Steps (board M).Good (fun i => (p i : Int)) n
    (fun i => (q i : Int))) ↔ PairGates.Steps M p q := by
  constructor
  · rintro ⟨n, w⟩
    have key : ∀ {n h}, Steps (board M).Good (fun i => (p i : Int)) n h →
        ∀ q : I → Nat, h = (fun i => (q i : Int)) → PairGates.Steps M p q := by
      intro n h w
      have join : ∀ {a b c : I → Nat}, PairGates.Steps M a b → PairGates.Steps M b c →
          PairGates.Steps M a c := by
        intro a b c u v
        induction u with
        | stop => exact v
        | slide la lb s _ ih => exact .slide la lb s (ih v)
      induction w with
      | stay _ =>
        intro q e
        have : p = q := funext fun i => Int.ofNat.inj (congrFun e i)
        exact this ▸ .stop p
      | @step n h k i w t ok ih =>
        intro q e
        subst e
        have nat : h = fun i => ((h i).toNat : Int) := funext fun i =>
          (Int.toNat_of_nonneg (w.last.1 i _ rfl).1).symm
        have lh := w.last
        rw [nat] at lh
        refine join (ih _ nat) (.slide (legal_good.1 lh) (legal_good.1 ok) (i := i) ⟨?_, ?_⟩ (.stop q))
        · have := t.1
          have := congrFun nat i
          simp only at *
          omega
        · intro j ne
          have a := t.2 j ne
          have b := congrFun nat j
          simp only at a b
          omega
    exact key w q rfl
  · intro w
    induction w with
    | stop => exact ⟨0, .stay (legal_good.2 lp)⟩
    | @slide p q r i _ lq s _ ih =>
      obtain ⟨n, w⟩ := ih lq
      refine ⟨1 + n, (Steps.step (.stay (legal_good.2 lp)) (i := i) ⟨?_, fun j ne => ?_⟩
        (legal_good.2 lq)).trans w⟩
      · have := s.one
        simp only
        omega
      · simp only
        rw [s.rest j ne]

/-- **Sliding freely and moving one bar by one place join the same grid poses.** The bars can move
all at once, at any speeds and along all real positions. -/
theorem slide_iff_steps (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars) (lp : M.Legal p) :
    Motion (Fits M r) (at' p) (at' q) ↔ PairGates.Steps M p q := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  have fit := ok.fit h h' (board M)
  have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
  rw [e, ← steps_machine lp]
  exact fit.iff_steps all

end

open PairGates (Machine)

/-! ### Poses between the places -/

/-- Every bar is closer than `r` to its place in `p`. -/
def Seated [Continuum T] (r : T) (x : I → T) (p : I → Nat) : Prop := ∀ i, Close r (x i) (p i)

section
variable [Continuum T] {M : Machine I} {r : T} {p q : I → Nat} {x y : I → T}

/-- Closeness to the place `a`, seen from a point `y` on the way from `x` to the place `p`. -/
theorem close_back (one : le r (mark 1)) {s t : T} {p a : Int} (near : Close r s p)
    (mid : (le s t ∧ le t (mark p)) ∨ (le (mark p) t ∧ le t s)) (c : Close r t a) : Close r s a := by
  have up : ∀ n : Int, le (shift r n) (mark (n + 1)) := fun n => by
    have := shift_mono n one
    rwa [shift_mark, Int.add_comm] at this
  have down : ∀ n : Int, le (mark (n - 1)) (shift (neg r) n) := fun n => by
    have := shift_mono n (neg_mark_le one)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  rcases mid with m | m
  · -- the bar moves up to `p`
    have a1 : a ≤ p := by
      have := mark_lt.1 (lt_of_le_lt (down a) (lt_of_lt_le c.1 m.2))
      omega
    exact ⟨lt_of_le_lt (shift_le _ a1) near.1, lt_of_le_lt m.1 c.2⟩
  · have a1 : p ≤ a := by
      have := mark_lt.1 (lt_of_lt_le (lt_of_le_lt m.1 c.2) (up a))
      omega
    exact ⟨lt_of_lt_le c.1 m.2, lt_of_lt_le near.2 (shift_le _ a1)⟩

theorem close_near (one : le r (mark 1)) {s : T} {a : Int} (c : Close r s a) :
    lt (mark (a - 1)) s ∧ lt s (mark (a + 1)) := by
  constructor
  · refine lt_of_le_lt ?_ c.1
    have := shift_mono a (neg_mark_le one)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  · refine lt_of_lt_le c.2 ?_
    have := shift_mono a one
    rwa [shift_mark, Int.add_comm] at this

/-- **If every bar of an allowed pose is closer than `r` to a place, then these places are a legal
grid pose, and all bars can go there at once on straight ways.** -/
theorem slide_home (one : le r (mark 1)) (ok : Fits M r x) (near : Seated r x p) :
    M.Legal p ∧ Run (Fits M r) x 1 (at' p) := by
  have lp : M.Legal p := by
    refine ⟨fun i => ?_, fun i j ne => Classical.byContradiction fun bad =>
      ok.apart i j ne _ _ bad ⟨near i, near j⟩⟩
    have := mark_lt.1 (lt_of_lt_le (close_near one (near i)).1 (ok.track i).2)
    omega
  refine ⟨lp, straight_run (g := fun i => (p i : Int)) (fun i => close_near one (near i))
    fun y mid => ⟨fun i => ?_, fun i j ne a b bad c => ok.apart i j ne a b bad
      ⟨close_back one (near i) (mid i) c.1, close_back one (near j) (mid j) c.2⟩⟩⟩
  have t := ok.track i
  have l : le (zero : T) (mark (p i)) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  have u : le (mark (p i) : T) (mark (M.top i)) := mark_le (Int.ofNat_le.2 (lp.low i))
  exact (mid i).elim (fun m => ⟨le_trans t.1 m.1, le_trans m.2 u⟩)
    fun m => ⟨le_trans l m.1, le_trans m.2 t.2⟩

/-- A place to which a bar is rounded is closer than `r`. -/
theorem near_seat_close {c : T} (h : lt (shift (neg r) 1) c) (h' : lt c r) {s : T} {a : Int}
    (near : Near1 (fun k => shift c k) s a) : Close r s a := by
  refine ⟨lt_of_lt_le ?_ near.1, lt_of_le_lt near.2 (shift_lt a h')⟩
  have := shift_lt (a - 1) h
  rwa [shift_shift, (by omega : 1 + (a - 1) = a)] at this

theorem close_nat (one : le r (mark 1)) {track : Nat} {s : T} {a : Int}
    (on : le zero s ∧ le s (mark track)) (c : Close r s a) : 0 ≤ a ∧ a ≤ track := by
  have n := close_near one c
  rw [← mark_zero] at on
  have := mark_lt.1 (lt_of_le_lt on.1 n.2)
  have := mark_lt.1 (lt_of_lt_le n.1 on.2)
  omega

/-- **If the radius is more than one half, then every bar of an allowed pose is closer than `r` to
one of its places.** -/
theorem seat_exists (ok : InRange r) (fit : Fits M r x) : ∃ p, Seated r x p := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  obtain ⟨g, near⟩ := rounds_exists (ok.fit h h' (board M)).pivots x
  refine ⟨fun i => (g i).toNat, fun i => ?_⟩
  have near := near_seat_close h h' (near i)
  rw [Int.toNat_of_nonneg (close_nat ok.2 (fit.track i) near).1]
  exact near

/-- Any two choices of near places are joined by steps. -/
theorem seated_steps (one : le r (mark 1)) {bars : List I} (all : ∀ i, i ∈ bars)
    (fit : Fits M r x) (near : Seated r x p) (near' : Seated r x q) : PairGates.Steps M p q := by
  have good : ∀ g : I → Int, (∀ i, Close r (x i) (g i)) → (board M).Good g := by
    intro g c
    have e : g = fun i => ((g i).toNat : Int) := funext fun i =>
      (Int.toNat_of_nonneg (close_nat one (fit.track i) (c i)).1).symm
    rw [e]
    refine legal_good.2 (slide_home one fit fun i => ?_).1
    rw [← congrFun e i]
    exact c i
  have gap : ∀ {s : T} {a b : Int}, Close r s a → Close r s b → a ≤ b + 1 := fun c d => by
    have := mark_lt.1 (lt_trans (close_near one c).1 (close_near one d).2)
    omega
  obtain ⟨n, _, w⟩ := blend_steps (G := (board M).Good) (g := fun i => (p i : Int))
    (h := fun i => (q i : Int)) (fun i => ⟨gap (near i) (near' i), gap (near' i) (near i)⟩) bars
    fun l => good _ fun i => blend_rule (Q := fun i a => Close r (x i) a) near near' l i
  rw [blend_all all] at w
  exact (steps_machine (slide_home one fit near).1).1 ⟨n, w⟩

theorem machine_steps_trans {a b c : I → Nat} (u : PairGates.Steps M a b)
    (v : PairGates.Steps M b c) : PairGates.Steps M a c := by
  induction u with
  | stop => exact v
  | slide la lb s _ ih => exact .slide la lb s (ih v)

/-- Steps are a continuous motion. -/
theorem steps_slide (ok : InRange r) (lp : M.Legal p) (w : PairGates.Steps M p q) :
    ∃ n, Run (Fits M r) (at' p) n (at' q) := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  have fit := ok.fit h h' (board M)
  have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
  obtain ⟨n, w⟩ := (steps_machine lp).2 w
  rw [e]
  exact ⟨n, fit.steps_run w⟩

/-- **The same for poses between the places.** Let `x` and `y` be allowed poses. Round every bar of
`x` to a place closer than `r`, and do the same for `y`. A continuous motion joins `x` and `y`
exactly when whole steps join the two rounded poses. -/
theorem slide_iff_rounded (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars)
    (fx : Fits M r x) (fy : Fits M r y) (near : Seated r x p) (near' : Seated r y q) :
    Motion (Fits M r) x y ↔ PairGates.Steps M p q := by
  constructor
  · intro m
    obtain ⟨c, h, h'⟩ := dense ok.1
    have fit := ok.fit h h' (board M)
    have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
    obtain ⟨g, rg⟩ := rounds_exists fit.pivots x
    obtain ⟨k, rk⟩ := rounds_exists fit.pivots y
    have nat : ∀ {z : I → T} {g : I → Int}, Fits M r z →
        Rounds (fun _ k => shift c k) z g → g = fun i => ((g i).toNat : Int) := fun fz rz =>
      funext fun i => (Int.toNat_of_nonneg
        (close_nat ok.2 (fz.track i) (near_seat_close h h' (rz i))).1).symm
    have sg : Seated r x fun i => (g i).toNat := fun i => by
      rw [← congrFun (nat fx rg) i]
      exact near_seat_close h h' (rg i)
    have sk : Seated r y fun i => (k i).toNat := fun i => by
      rw [← congrFun (nat fy rk) i]
      exact near_seat_close h h' (rk i)
    rw [e] at m
    obtain ⟨n, w⟩ := motion_steps fit.pivots fit.safe all m rg rk
    rw [nat fx rg, nat fy rk] at w
    have mid := (steps_machine (slide_home ok.2 fx sg).1).1 ⟨n, w⟩
    exact machine_steps_trans (seated_steps ok.2 all fx near sg)
      (machine_steps_trans mid (seated_steps ok.2 all fy sk near'))
  · intro w
    obtain ⟨lp, a⟩ := slide_home ok.2 fx near
    obtain ⟨_, b⟩ := slide_home ok.2 fy near'
    obtain ⟨n, m⟩ := steps_slide ok lp w
    exact ((a.trans m).trans b.symm).motion

/-- A legal grid pose is an allowed pose, and the other way round. -/
theorem fits_at (ok : InRange r) : Fits M r (at' p) ↔ M.Legal p := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  rw [fits_free, ← legal_good]
  exact (ok.fit h h' (board M)).spot_free

/-- **A machine that realizes a rule by whole steps also realizes it with free sliding.** One pose
can slide to another exactly when the rule on paper has a walk between their readings. -/
theorem slide_iff_rule {V : Type} {d : PairGates.View V I} {A : (V → Bool) → Prop}
    (exact' : PairGates.Realizes M d A) (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars)
    (lp : M.Legal p) (lq : M.Legal q) :
    Motion (Fits M r) (at' p) (at' q) ↔
      ∃ w, PairGates.Walk (PairGates.bits A) (d.read p) w (d.read q) := by
  rw [slide_iff_steps ok all lp, PairGates.steps_play d]
  exact exact'.reach lp lq

end

open PairGates (Machine)

/-! ### Outside the range -/

/-- The pose of two bars. Bar `false` is at `a` and bar `true` is at `b`. -/
def duo {S : Type} (a b : S) : Bool → S := fun i => cond i b a

/-- Two bars with the places 0, 1 and 0, 1, 2. The second bar may never be at its middle place. -/
def fence : Machine Bool where
  top := duo 1 2
  ok i _ a b := cond i (a ≠ 1) (b ≠ 1)

/-- Two bars with the places 0 to `2 m` and 0, 1. The first bar cannot be at its middle place while
the second is at 0. -/
def wall (m : Nat) : Machine Bool where
  top := duo (2 * m) 1
  ok i _ a b := cond i (¬ (a = 0 ∧ b = m)) (¬ (a = m ∧ b = 0))

theorem fence_legal {p : Bool → Nat} : fence.Legal p ↔ p false ≤ 1 ∧ p true ≤ 2 ∧ p true ≠ 1 := by
  constructor
  · intro ok
    exact ⟨ok.low false, ok.low true, ok.fit true false (by decide)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun i => by cases i <;> assumption, fun i j ne => ?_⟩
    cases i <;> cases j
    · exact absurd rfl ne
    · exact c
    · exact c
    · exact absurd rfl ne

/-- Whole steps do not pass the fence. -/
theorem fence_shut : ¬ PairGates.Steps fence (duo 0 0) (duo 0 2) := by
  have key : ∀ {p q}, PairGates.Steps fence p q → p true = 0 → q true = 0 := by
    intro p q w
    induction w with
    | stop => exact id
    | @slide p q r i _ lq s _ ih =>
      intro z
      refine ih ?_
      have := (fence_legal.1 lq).2.2
      by_cases e : true = i
      · have := s.one
        rw [← e] at this
        omega
      · rw [s.rest true e, z]
  intro w
  exact absurd (key w rfl) (by decide)

section
variable [Continuum T] {r : T}

theorem fits_duo {M : Machine Bool} {x : Bool → T} (a : le zero (x false)) (b : le zero (x true))
    (a' : le (x false) (mark (M.top false))) (b' : le (x true) (mark (M.top true)))
    (h : ∀ a b : Nat, ¬ M.ok false true a b ∨ ¬ M.ok true false b a →
      ¬ (Close r (x false) a ∧ Close r (x true) b)) : Fits M r x := by
  refine ⟨fun i => by cases i <;> exact ⟨by assumption, by assumption⟩, fun i j ne u v bad c => ?_⟩
  cases i <;> cases j
  · exact ne rfl
  · exact h u v (.inl bad) c
  · exact h v u (.inr bad) ⟨c.2, c.1⟩
  · exact ne rfl

/-- Two bars that follow one hand. -/
theorem duo_run {X : (Bool → T) → Prop} {f g : T → T} (cf : Continuous f) (cg : Continuous g)
    (ok : ∀ s, le zero s → le s (mark 1) → X (duo (f s) (g s))) :
    Run X (duo (f zero) (g zero)) 1 (duo (f (mark 1)) (g (mark 1))) := by
  obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) (e := 1) (Or.inl rfl)
  have mid : ∀ t, le zero (θ t) ∧ le (θ t) (mark 1) := fun t => (mid t).elim id fun c =>
    absurd (le_trans c.1 c.2) (by rw [← mark_zero]; exact lt_mark (by omega))
  refine ⟨fun t => duo (f (θ t)) (g (θ t)), fun i => ?_, fun t => ok _ (mid t).1 (mid t).2,
    fun t h => by dsimp only; rw [low t h], fun t h => by dsimp only; rw [high t h]⟩
  cases i
  · exact cf.comp cont
  · exact cg.comp cont

/-- **With a radius of at most one half sliding passes the fence.** The first bar stops between its
places, where it meets no stud. -/
theorem fence_open (small : le r (shift (neg r) 1)) :
    Motion (Fits fence r) (at' (duo 0 0)) (at' (duo 0 2)) := by
  have zo : ∀ {m n : Int}, m ≤ n → le (mark m : T) (mark n) := fun h => mark_le h
  have neg_up : le r zero → le zero (neg r) := fun h => by
    have := neg_le h
    rwa [neg_zero] at this
  have neg_down : le zero r → le (neg r) zero := fun h => by
    have := neg_le h
    rwa [neg_zero] at this
  -- the place between the places
  obtain ⟨c, c0, c1, clear⟩ : ∃ c : T, le zero c ∧ le c (mark 1) ∧ ∀ a : Nat, ¬ Close r c a := by
    by_cases h : le r zero
    · refine ⟨zero, le_self _, by rw [← mark_zero]; exact zo (by omega), fun a k => k.1 ?_⟩
      refine le_trans ?_ (shift_mono a (neg_up h))
      show le zero (mark (a : Int) : T)
      rw [← mark_zero]
      exact zo (by omega)
    · have h' : le zero r := le_of_lt h
      refine ⟨r, h', le_trans small (shift_mono 1 (neg_down h')), fun a k => ?_⟩
      by_cases z : a = 0
      · subst z
        exact k.2 (by rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]; exact le_self r)
      · exact k.1 (le_trans small (shift_le _ (by omega)))
  have low : ¬ Close r (mark 0) 1 := fun k => k.1 (by
    by_cases h : le r zero
    · refine le_trans ?_ (shift_mono 1 (neg_up h))
      exact zo (by omega)
    · rw [mark_zero]
      exact le_trans (le_of_lt h) small)
  have high : ¬ Close r (mark 2) 1 := fun k => by
    have big : lt (mark 1) r := fun q => k.2 (by
      have := shift_mono 1 q
      rwa [shift_mark] at this)
    have q : le (neg r) (mark (-1)) := by
      rw [← neg_mark]
      exact neg_le (le_of_lt big)
    have := le_trans small (shift_mono 1 q)
    rw [shift_mark] at this
    exact big (le_trans this (zo (by omega)))
  have fits : ∀ a b : T, le zero a → le a (mark 1) → le zero b → le b (mark 2) →
      ((∀ n : Nat, ¬ Close r a n) ∨ ¬ Close r b 1) → Fits fence r (duo a b) := by
    intro a b a0 a1 b0 b2 or
    refine fits_duo a0 b0 a1 b2 fun u v bad k => ?_
    have e : v = 1 := Classical.byContradiction fun ne =>
      bad.elim (fun n => n ne) fun n => n ne
    subst e
    exact or.elim (fun n => n u k.1) fun n => n k.2
  have up : ∀ b : T, le zero b → le b (mark 2) → ¬ Close r b 1 →
      Run (Fits fence r) (duo zero b) 1 (duo c b) := by
    intro b b0 b2 far
    have := duo_run (X := Fits fence r) (f := fun s => lower s c) (g := fun _ => b)
      (paste continuous_id (continuous_const _) rfl) (continuous_const _)
      fun s s0 s1 => fits _ _ (lower_pick (Q := fun z => le zero z) s0 c0)
        (le_trans (lower_le _ _).1 s1) b0 b2 (.inr far)
    have e0 : lower zero c = (zero : T) := if_pos c0
    have e1 : lower (mark 1) c = c := by
      unfold lower
      by_cases k : le (mark 1) c
      · rw [if_pos k]
        exact antisymm k c1
      · exact if_neg k
    dsimp only at this
    rwa [e0, e1] at this
  have over : Run (Fits fence r) (duo c (mark 0)) 1 (duo c (mark 1)) := by
    have := duo_run (X := Fits fence r) (f := fun _ => c) (g := fun s => s)
      (continuous_const _) continuous_id
      fun s s0 s1 => fits _ _ c0 c1 s0 (le_trans s1 (zo (by omega))) (.inl clear)
    rwa [← mark_zero] at this
  have over' : Run (Fits fence r) (duo c (mark 1)) 1 (duo c (mark 2)) := by
    have := duo_run (X := Fits fence r) (f := fun _ => c) (g := fun s => shift s 1)
      (continuous_const _) (continuous_shift _)
      fun s s0 s1 => fits _ _ c0 c1 (le_trans (by
        show le zero (mark 1)
        rw [← mark_zero]
        exact zo (by omega)) (shift_mono 1 s0)) (by
        have := shift_mono 1 s1
        rwa [shift_mark] at this) (.inl clear)
    dsimp only at this
    rwa [shift_mark] at this
  have z0 : le (zero : T) (mark 0) := by rw [← mark_zero]; exact le_self _
  have z2 : le (zero : T) (mark 2) := by rw [← mark_zero]; exact zo (by omega)
  have all := (((up _ z0 (zo (by omega)) low).trans over).trans over').trans
    (up _ z2 (le_self _) high).symm
  have e : ∀ b : Nat, (at' (duo 0 b) : Bool → T) = duo zero (mark b) := fun b => by
    funext i
    cases i
    · exact mark_zero
    · rfl
  rw [e, e]
  exact all.motion

theorem wall_legal {m : Nat} {p : Bool → Nat} : (wall m).Legal p ↔
    p false ≤ 2 * m ∧ p true ≤ 1 ∧ ¬ (p false = m ∧ p true = 0) := by
  constructor
  · intro ok
    exact ⟨ok.low false, ok.low true, ok.fit false true (by decide)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun i => by cases i <;> assumption, fun i j ne => ?_⟩
    cases i <;> cases j
    · exact absurd rfl ne
    · exact c
    · exact fun d => c ⟨d.2, d.1⟩
    · exact absurd rfl ne

/-- Whole steps lead around the stud of the wall. -/
theorem wall_steps {m : Nat} (pos : 0 < m) :
    PairGates.Steps (wall m) (duo 0 0) (duo (2 * m) 0) := by
  have climb : ∀ n, n ≤ 2 * m → PairGates.Steps (wall m) (duo 0 1) (duo n 1) := by
    intro n
    induction n with
    | zero => exact fun _ => .stop _
    | succ n ih =>
      intro le
      refine machine_steps_trans (ih (by omega)) (.slide (i := false) (wall_legal.2 ?_)
        (wall_legal.2 ?_) ⟨.inl rfl, fun j ne => ?_⟩ (.stop _))
      · exact ⟨Nat.le_of_succ_le le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
      · exact ⟨le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
      · cases j
        · exact absurd rfl ne
        · rfl
  have flip : ∀ n, n ≤ 2 * m → n ≠ m → PairGates.Steps (wall m) (duo n 0) (duo n 1) ∧
      PairGates.Steps (wall m) (duo n 1) (duo n 0) := by
    intro n le ne
    have l0 : (wall m).Legal (duo n 0) := wall_legal.2 ⟨le, Nat.zero_le 1, fun c => ne c.1⟩
    have l1 : (wall m).Legal (duo n 1) :=
      wall_legal.2 ⟨le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
    have s : PairGates.Slide true (duo n 0) (duo n 1) := ⟨.inl rfl, fun j ne => by
      cases j
      · rfl
      · exact absurd rfl ne⟩
    exact ⟨.slide l0 l1 s (.stop _), .slide l1 l0 s.back (.stop _)⟩
  exact machine_steps_trans (flip 0 (by omega) (by omega)).1
    (machine_steps_trans (climb _ (Nat.le_refl _)) (flip (2 * m) (Nat.le_refl _) (by omega)).2)

/-- **With a radius of more than one the stud cannot be passed.** -/
theorem wall_shut (big : lt (mark 1) r) {m : Nat} (far : lt r (mark m)) :
    ¬ Motion (Fits (wall m) r) (at' (duo 0 0)) (at' (duo (2 * m) 0)) := by
  rintro ⟨path, cont, ok, s, e, hs, he⟩
  have neg0 : lt (neg r) zero := fun q => by
    have := neg_le q
    rw [neg_neg, neg_zero, ← mark_zero] at this
    exact lt_mark (by omega) (le_trans (le_of_lt big) this)
  have dry : ∀ t, ¬ Close r (path t false) m := fun t k => by
    refine (ok t).apart false true (by decide) m 0 (fun n => n ⟨rfl, rfl⟩) ⟨k, ?_, ?_⟩
    · rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]
      exact lt_of_lt_le neg0 ((ok t).track true).1
    · rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]
      exact lt_of_le_lt ((ok t).track true).2 big
  have wide : lt (shift (neg r) m) (shift r m) := shift_lt _ (lt_trans neg0 (fun q => by
    rw [← mark_zero] at q
    exact lt_mark (by omega) (le_trans (le_of_lt big) q)))
  have loc : ∀ t, Around t fun w => le (path w false) (shift (neg r) m) ↔
      le (path t false) (shift (neg r) m) := by
    intro t
    by_cases h : le (path t false) (shift (neg r) m)
    · exact ((cont false t _).2 (lt_of_le_lt h wide)).mono fun w c =>
        ⟨fun _ => h, fun _ => Classical.byContradiction fun n => dry w ⟨n, c⟩⟩
    · exact ((cont false t _).1 h).mono fun w c => ⟨fun n => absurd n c, fun n => absurd n h⟩
  have start : le (path s false) (shift (neg r) m) := by
    rw [hs]
    show le (mark 0) _
    have := shift_mono m (neg_le (le_of_lt far))
    rwa [neg_mark, shift_mark, Int.add_left_neg] at this
  have goal := never_changes loc (e := e) start
  rw [he] at goal
  have q : lt (shift (neg r) m) (shift zero m) := shift_lt _ neg0
  exact lt_of_lt_le q (mark_le (by show (m : Int) ≤ ((2 * m : Nat) : Int); omega)) goal

/-- **The range of the radius is exact.** Sliding and whole steps join the same grid poses in every
machine exactly when the radius is more than one half and at most one. Two bars are enough to see
this. -/
theorem radius_exact : InRange r ↔ ∀ (M : Machine Bool) (p q : Bool → Nat), M.Legal p → M.Legal q →
    (Motion (Fits M r) (at' p) (at' q) ↔ PairGates.Steps M p q) := by
  constructor
  · exact fun ok M p q lp _ => slide_iff_steps ok (bars := [false, true])
      (fun i => by cases i <;> decide) lp
  · intro all
    constructor
    · intro small
      exact fence_shut ((all fence _ _ (fence_legal.2 (by decide)) (fence_legal.2 (by decide))).1
        (fence_open small))
    · refine Classical.byContradiction fun big => ?_
      have w := whole_mono (le_of_lt big)
      rw [whole_mark] at w
      have far : lt r (mark ((whole r + 1).toNat : Nat)) := by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ whole r + 1)]
        exact below_next r
      have pos : 0 < (whole r + 1).toNat := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ whole r + 1)
        omega
      refine wall_shut big far ((all (wall _) _ _ (wall_legal.2 ?_) (wall_legal.2 ?_)).2
        (wall_steps pos))
      · exact ⟨Nat.zero_le _, Nat.zero_le _, fun c => by have : 0 = _ := c.1; omega⟩
      · exact ⟨Nat.le_refl _, Nat.zero_le _, fun c => by have : 2 * _ = _ := c.1; omega⟩

end

/-! ### Fractions as a radius -/

theorem frac_le_frac {a b : Int} {e : Nat} : le (Real.frac a e) (Real.frac b e) ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.1 fun c => ?_
    have := h b e (Int.mul_lt_mul_of_pos_right c (by omega : (0 : Int) < e + 1))
    exact Int.lt_irrefl _ this
  · intro h n d (c : n * ((e : Int) + 1) < a * (d + 1))
    show n * ((e : Int) + 1) < b * (d + 1)
    exact Int.lt_of_lt_of_le c (Int.mul_le_mul_of_nonneg_right h (by omega))

theorem frac_one (e : Nat) : (mark 1 : Real) = Real.frac (e + 1) e := Real.ext (by
  funext n d
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have h : (n - 1 * (d + 1)) * ((0 : Nat) + 1) < 0 * (d + 1) := h
    show n * ((e : Int) + 1) < (e + 1) * (d + 1)
    rw [Int.mul_comm (e + 1 : Int)]
    exact Int.mul_lt_mul_of_pos_right (by omega) (by omega)
  · have h : n * ((e : Int) + 1) < (e + 1) * (d + 1) := h
    show (n - 1 * (d + 1)) * ((0 : Nat) + 1) < 0 * (d + 1)
    rw [Int.mul_comm (e + 1 : Int)] at h
    have := Int.lt_of_mul_lt_mul_right h (by omega)
    omega)

theorem one_sub_frac (k : Int) (e : Nat) :
    (shift (neg (Real.frac k e)) 1 : Real) = Real.frac (e + 1 - k) e := Real.ext (by
  funext n d
  have key : (n - 1 * (d + 1)) * ((e : Int) + 1) < -k * (d + 1) ↔
      n * ((e : Int) + 1) < (e + 1 - k) * (d + 1) := by
    rw [Int.one_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.mul_comm (d + 1 : Int)]
    omega
  refine propext (Iff.trans ⟨?_, fun h => ?_⟩ key)
  · rintro ⟨m, c, i, j⟩
    have j : ¬ m * ((e : Int) + 1) < k * (c + 1) := j
    refine Int.not_le.1 fun q => j ?_
    have := frac_lt q i
    rw [Int.neg_mul, Int.neg_mul] at this
    omega
  · exact ⟨k, e, h, Int.lt_irrefl _⟩)

/-- For a fraction of a pitch the range is read off the numerator and the denominator. -/
theorem in_range_frac (k : Int) (e : Nat) :
    InRange (Real.frac k e) ↔ (e : Int) + 1 < 2 * k ∧ k ≤ e + 1 := by
  unfold InRange lt
  rw [one_sub_frac, frac_one e, frac_le_frac, frac_le_frac]
  omega

end CrossbarGrid
