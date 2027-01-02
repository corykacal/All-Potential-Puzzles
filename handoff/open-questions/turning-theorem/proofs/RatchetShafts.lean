-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Shafts that only turn, one of them with a ratchet, play every finite puzzle.

Prepend `GridMotion.lean`, `UniversalPuzzle.lean`, `CrossedShafts.lean` and `OneRatchet.lean`, in
this order. The file is complete. What is written only is listed at the end.

CrossedShafts.lean builds a box in which every part is a straight shaft with flat fans, and every
shaft turns in its own fixed bearing. Such a box plays exactly the finite puzzles whose moves can be
reversed. OneRatchet.lean shows for a machine of counted stops that one ratchet is enough for all
one-way moves. This file puts the two together. Take the box of crossed shafts and give one shaft a
ratchet wheel with one tooth, and a pawl that falls behind it. Then the box plays every finite
puzzle, one-way moves included, and shortest solutions keep their length.

What is proved:

* `motion_iff_play`. Take any box of crossed shafts and one of its switch shafts with three places or
  more. Let the pawl fall in the border between place 0 and place 1. A motion is continuous, and all
  shafts may turn at once. The law of the pawl (`Pawl`) is this: once the shaft has reached the angle
  of the step, it never goes below it again, and the same after every whole turn. Between two such
  angles the shaft turns both ways. Take two poses in which nothing overlaps, and settings that they
  show. There is a motion from one to the other that obeys the pawl and changes the picture exactly
  `k` times if and only if the rules have a play with exactly `k` changes in which the ratcheted
  switch never goes back from place 1 to place 0. In both poses the ratcheted shaft must not stand
  exactly at the step.
* `always_seen` and `observer_exists`. Every pose shows a setting. Every continuous motion that obeys
  the pawl has an observer who changes his record finitely often, one switch at a time, and who never
  has to write that the ratcheted switch went back over the step. So the word "play" above leaves
  nothing out. The law of the pawl is used here. As in CrossedShafts.lean the number `k` belongs to
  the record: in another border the observer may write back and forth, but no record has fewer changes
  than a shortest solution.
* `solids_iff_play`. The same for shafts and fans with thickness, as sets of points in space.
* `every_puzzle` and `real_puzzle`. **For every finite puzzle there is a plan of such a box, so that
  every solid box with this plan is the puzzle.** A move may change many parts at once, and it may be
  one-way. Every position is shown. Between any two poses there is a motion with exactly `k` changes
  of the picture exactly when the puzzle has a solution with exactly `k` moves. The box has one
  ratcheted shaft with three places and one tooth, `4 n + 2 g + 2` shafts with two places, and
  `6 n + 3 g + 3` shafts for the rules. Here the positions are words of `n` bits and `g` is the number
  of gates of a circuit that knows the moves. `real_puzzle` is the same for the real numbers.
* `plan_possible`. The plan asks for nothing impossible.

How the proof works. The step lies in a border, where the fans allow what both places allow. So the
observer can change his record exactly when the pawl falls. Forward nothing changes against
CrossedShafts.lean, because a shaft that turns to a place never turns back on the way (`sweep`). Only
two moves turn the ratcheted shaft back: a legal step over another border, and the last turn from a
place to the given end pose. Both stay between two falls of the pawl (`Easy`). The plays of the box
are then the plays of the machine of OneRatchet.lean with a ratchet of three stops that steps back
freely over every border but the first (`play_iff`).

What is written only. That a wheel with one tooth and a springy pawl obey `Pawl`, and that the pawl
touches no other part, is in research/universal/one_ratchet.md. That sectors of a disc have the
properties of `Shapes` is in research/universal/crossed_shafts.md. What is not covered: a pawl that
falls late or can be lifted, and bearings that shake together with the pawl.

Without the pawl no box of turning parts can have a one-way move: `undoable_of_turning` of
CrossedShafts.lean.

Nearest earlier results: the two files above, and `OneLatch.lean`, where sliding plates with one latch
do the same. Earlier sources outside this project are named in one_ratchet.md.
-/

namespace RatchetShafts

open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le neg neg_neg neg_le neg_zero neg_shift)
open CrossedShafts

variable {T J X P I R V : Type}

/-! ### The pawl -/

/-- **The law of the pawl.** The step of the ratchet passes the pawl at the angle `τ` and again after
every whole turn of `N` units. Once the shaft `j₀` has reached such an angle, it never goes below
it again. Between two such angles it turns both ways. With `free` the shaft stays on one side of all
these angles, at every time, and this also holds when the motion runs backward. -/
def Pawl [Line T] (free : Prop) (N τ : Int) (j₀ : J) (path : T → J → T) : Prop :=
  ∀ (m : Int) t t', (le t t' ∨ free) → le (mark (τ + N * m)) (path t j₀) →
    le (mark (τ + N * m)) (path t' j₀)

/-- A continuous motion of all shafts from the pose `a` to the pose `b` in which the ratcheted shaft
`j₀` obeys the pawl. An observer starts with the record `x` and ends with the record `y`, and his
picture changes `k` times. This is `Motion` of CrossedShafts.lean together with the pawl. -/
def Motion [Line T] (N τ : Int) (j₀ : J) (fits : (J → T) → Prop) (shows : (J → T) → X → Prop)
    (near : X → X → Prop) (read : X → P) (a : J → T) (x : X) (k : Nat) (b : J → T) (y : X) : Prop :=
  ∃ (path : T → J → T) (s e : T), (∀ j, Continuous fun t => path t j) ∧ (∀ t, fits (path t)) ∧
    Pawl False N τ j₀ path ∧ Same N (path s) a ∧ Same N (path e) b ∧
    Watch shows near read path s x k e y

section run

variable [Continuum T] {free : Prop} {N τ : Int} {j₀ : J}
  {fits : (J → T) → Prop} {shows : (J → T) → X → Prop} {near : X → X → Prop}
  {read : X → P} {a b c : J → T} {x y z : X} {k m : Nat}

/-- A motion with the pawl that rests before it starts and after it ends. -/
def Run (free : Prop) (N τ : Int) (j₀ : J) (fits : (J → T) → Prop) (shows : (J → T) → X → Prop)
    (near : X → X → Prop) (read : X → P) (a : J → T) (x : X) (k : Nat) (b : J → T) (y : X) : Prop :=
  ∃ (n : Nat) (path : T → J → T), (∀ j, Continuous fun t => path t j) ∧ (∀ t, fits (path t)) ∧
    (∀ t, le t zero → path t = a) ∧ (∀ t, le (mark n) t → path t = b) ∧
    Watch shows near read path zero x k (mark n) y ∧ Pawl free N τ j₀ path

theorem Run.motion {b' : J → T} (r : Run free N τ j₀ fits shows near read a x k b y)
    (e : Same N b b') : Motion N τ j₀ fits shows near read a x k b' y := by
  obtain ⟨n, path, cont, ok, low, high, w, p⟩ := r
  refine ⟨path, zero, mark n, cont, ok, fun m t t' h => p m t t' (.inl (h.resolve_right id)),
    ?_, ?_, w⟩
  · rw [low _ (le_self _)]
    exact same_self N a
  · rwa [high _ (le_self _)]

theorem Run.rest (ok : fits a) (h : shows a x) : Run free N τ j₀ fits shows near read a x 0 a x :=
  ⟨0, fun _ => a, fun j => continuous_const _, fun _ => ok, fun _ _ => rfl, fun _ _ => rfl, by
    have : (mark ((0 : Nat) : Int) : T) = zero := mark_zero
    rw [this]
    exact .start h, fun _ _ _ _ => id⟩

theorem Run.weaker (r : Run free N τ j₀ fits shows near read a x k b y) :
    Run False N τ j₀ fits shows near read a x k b y := by
  obtain ⟨n, path, cont, ok, low, high, w, p⟩ := r
  exact ⟨n, path, cont, ok, low, high, w, fun m t t' h => p m t t' (.inl (h.resolve_right id))⟩

theorem Run.still (r : Run free N τ j₀ fits shows near read a x k b y) (n : near y z)
    (h : shows b z) (e : read z = read y) : Run free N τ j₀ fits shows near read a x k b z := by
  obtain ⟨n', path, cont, ok, low, high, w, p⟩ := r
  exact ⟨n', path, cont, ok, low, high, .still w n (by rwa [high _ (le_self _)]) e, p⟩

theorem Run.turn (r : Run free N τ j₀ fits shows near read a x k b y) (n : near y z)
    (h : shows b z) (e : read z ≠ read y) :
    Run free N τ j₀ fits shows near read a x (k + 1) b z := by
  obtain ⟨n', path, cont, ok, low, high, w, p⟩ := r
  exact ⟨n', path, cont, ok, low, high, .turn w n (by rwa [high _ (le_self _)]) e, p⟩

theorem Run.finish (r : Run free N τ j₀ fits shows near read a x k b y) : fits b ∧ shows b y := by
  obtain ⟨n, path, _, ok, _, high, w, _⟩ := r
  have := w.ends
  rw [high _ (le_self _)] at this
  exact ⟨high _ (le_self _) ▸ ok _, this⟩

open Classical in
theorem Run.trans (r : Run free N τ j₀ fits shows near read a x k b y)
    (r' : Run free N τ j₀ fits shows near read b y m c z) :
    Run free N τ j₀ fits shows near read a x (k + m) c z := by
  obtain ⟨i, f, cf, okf, lf, rf, wf, pf⟩ := r
  obtain ⟨n, g, cg, okg, lg, rg, wg, pg⟩ := r'
  have fb : f (mark i) = b := rf _ (le_self _)
  have gb : g zero = b := lg _ (le_self _)
  have back : shift (mark i : T) (-i) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  let path : T → J → T := fun t j => if le t (mark i) then f t j else g (shift t (-i)) j
  have early : ∀ t, le t (mark i) → path t = f t := fun t h => funext fun j => if_pos h
  have late : ∀ t, le (mark i) t → path t = g (shift t (-i)) := fun t h => by
    by_cases c : le t (mark i)
    · rw [early t c, antisymm c h, back, fb, gb]
    · exact funext fun j => if_neg c
  have sum : (mark ((i + n : Nat) : Int) : T) = shift (mark n) i := by
    rw [shift_mark]
    congr 1
    omega
  refine ⟨i + n, path, fun j => paste (cf j) ((cg j).comp (continuous_shift _)) ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_, ?_, fun q t t' h hm => ?_⟩
  · show f (mark i) j = g (shift (mark i) (-i)) j
    rw [back, fb, gb]
  · rcases total t (mark i) with c | c
    · rw [early t c]
      exact okf t
    · rw [late t c]
      exact okg _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · have past : le (mark i) t := le_trans (mark_le (by omega)) h
    rw [late t past]
    refine rg _ ?_
    rw [sum] at h
    have := shift_mono (-i) h
    rwa [shift_back] at this
  · have one := wf.congr (path' := path) fun v _ h => (early v h).symm
    have two := wg.later i
    have e : shift (zero : T) i = mark i := rfl
    rw [e, ← sum] at two
    exact one.trans (two.congr fun v h _ => (late v h).symm)
  · -- Both parts obey the pawl, and they meet at the pose `b`.
    have zero_le : ∀ {v : T}, le (mark i) v → le zero (shift v (-i)) := fun {v} c => by
      have := shift_mono (-i) c
      rwa [back] at this
    rcases total t (mark i) with c | c <;> rcases total t' (mark i) with c' | c'
    · rw [early _ c] at hm
      rw [early _ c']
      exact pf q _ _ h hm
    · rw [early _ c] at hm
      rw [late _ c']
      have := pf q t (mark i) (.inl c) hm
      rw [fb, ← gb] at this
      exact pg q _ _ (.inl (zero_le c')) this
    · rw [late _ c] at hm
      rw [early _ c']
      rcases h with h | h
      · have e : t = t' := antisymm h (le_trans c' c)
        have e' : t = mark i := antisymm (le_trans h c') c
        rw [e', back, gb, ← fb] at hm
        rwa [← e, e']
      · have := pg q _ zero (.inr h) hm
        rw [gb, ← fb] at this
        exact pf q _ _ (.inr h) this
    · rw [late _ c] at hm
      rw [late _ c']
      exact pg q _ _ (h.imp (shift_mono _) id) hm

/-- A motion in which the ratcheted shaft stays between two passes runs backward. -/
theorem Run.symm (sym : ∀ x y, near x y → near y x)
    (r : Run True N τ j₀ fits shows near read a x k b y) :
    Run True N τ j₀ fits shows near read b y k a x := by
  obtain ⟨n, path, cont, ok, low, high, w, p⟩ := r
  obtain ⟨n', path', cont', ok', low', high', w', e⟩ : ∃ (n' : Nat) (path' : T → J → T),
      (∀ j, Continuous fun t => path' t j) ∧ (∀ t, fits (path' t)) ∧
      (∀ t, le t zero → path' t = b) ∧ (∀ t, le (mark n') t → path' t = a) ∧
      Watch shows near read path' zero y k (mark n') x ∧ ∀ t, ∃ u, path' t = path u := by
    have turn : ∀ v : T, neg (shift v (-(n : Int))) = shift (neg v) n := fun v => by
      rw [neg_shift, Int.neg_neg]
    refine ⟨n, fun t => path (neg (shift t (-(n : Int)))), fun j => ?_, fun t => ok _, fun t h => ?_,
      fun t h => ?_, ?_, fun t => ⟨_, rfl⟩⟩
    · exact (cont j).comp (continuous_neg.comp (continuous_shift _))
    · refine high _ ?_
      have := shift_mono n (neg_le h)
      rw [neg_zero] at this
      rw [turn]
      exact this
    · refine low _ ?_
      have := shift_mono n (neg_le h)
      rw [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this
      rw [turn]
      exact this
    · have := (w.back sym).later n
      rw [neg_mark, neg_zero, shift_mark, Int.add_left_neg, mark_zero] at this
      exact this
  refine ⟨n', path', cont', ok', low', high', w', fun m t t' _ h => ?_⟩
  obtain ⟨u, hu⟩ := e t
  obtain ⟨u', hu'⟩ := e t'
  rw [hu] at h
  rw [hu']
  exact p m u u' (.inr trivial) h

end run

/-! ### Turning one shaft straight to a mark -/

section carry

variable [Continuum T] {free : Prop} {N τ : Int} {j₀ : J}
  {fits : (J → T) → Prop} {shows : (J → T) → X → Prop} {near : X → X → Prop}
  {read : X → P} {x : X}

/-- The ratcheted shaft may turn straight from `s` to `p`: it goes forward, or it passes no place where
the pawl falls. -/
def Easy (free : Prop) (N τ : Int) (s : T) (p : Int) : Prop :=
  (¬ free ∧ le s (mark p)) ∨ ∀ m : Int, (le (mark (τ + N * m)) s ↔ τ + N * m ≤ p)

open Classical in
/-- A shaft can turn from any angle straight to any mark, and it never turns back on the way. This is
`sweep` of CrossedShafts.lean with one more property. -/
theorem sweep (s : T) (p : Int) : ∃ (n : Nat) (θ : T → T), Continuous θ ∧
    (∀ t, Amid (θ t) s (mark p)) ∧ (∀ t, le t zero → θ t = s) ∧
    (∀ t, le (mark n) t → θ t = mark p) ∧
    (le s (mark p) → ∀ t t', le t t' → le (θ t) (θ t')) := by
  have down : ∀ (s : T) (p : Int), le (mark p) s → ∃ (n : Nat) (θ : T → T), Continuous θ ∧
      (∀ t, le (mark p) (θ t) ∧ le (θ t) s) ∧ (∀ t, le t zero → θ t = s) ∧
      (∀ t, le (mark n) t → θ t = mark p) ∧ ∀ t t', le t t' → le (θ t') (θ t) := by
    intro s p h
    have hp := whole_mono h
    rw [whole_mark] at hp
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ whole s + 1 - p)
    have o : le (zero : T) (mark n) := by
      rw [← mark_zero]
      exact mark_le (by omega)
    let clamp : T → T := fun t => if le t zero then zero else if le t (mark n) then t else mark n
    have cc : Continuous clamp :=
      paste (continuous_const _) (paste continuous_id (continuous_const _) rfl) (if_pos o).symm
    have most : ∀ t, le (clamp t) (mark n) := fun t => by
      by_cases a : le t zero
      · rw [show clamp t = zero from if_pos a]
        exact o
      · by_cases b : le t (mark n)
        · rw [show clamp t = t from (if_neg a).trans (if_pos b)]
          exact b
        · rw [show clamp t = mark n from (if_neg a).trans (if_neg b)]
          exact le_self _
    have least : ∀ t, le zero (clamp t) := fun t => by
      by_cases a : le t zero
      · rw [show clamp t = zero from if_pos a]
        exact le_self _
      · by_cases b : le t (mark n)
        · rw [show clamp t = t from (if_neg a).trans (if_pos b)]
          exact le_of_lt a
        · rw [show clamp t = mark n from (if_neg a).trans (if_neg b)]
          exact o
    have mono : ∀ t t', le t t' → le (clamp t) (clamp t') := fun t t' i => by
      by_cases a : le t zero
      · rw [show clamp t = zero from if_pos a]
        exact least t'
      · have a' : ¬ le t' zero := fun c => a (le_trans i c)
        by_cases b' : le t' (mark n)
        · rw [show clamp t' = t' from (if_neg a').trans (if_pos b'),
            show clamp t = t from (if_neg a).trans (if_pos (le_trans i b'))]
          exact i
        · rw [show clamp t' = mark n from (if_neg a').trans (if_neg b')]
          exact most t
    have low : ∀ u : T, le (lower u s) s := fun u => by
      unfold lower
      by_cases c : le u s
      · rw [if_pos c]
        exact c
      · rw [if_neg c]
        exact le_self _
    have lower_mono : ∀ u v : T, le u v → le (lower u s) (lower v s) := fun u v i => by
      by_cases c : le v s
      · have c' := le_trans i c
        unfold lower
        rw [if_pos c, if_pos c']
        exact i
      · rw [show lower v s = s from if_neg c]
        exact low u
    refine ⟨n, fun t => lower (shift (neg (clamp t)) (whole s + 1)) s, ?_, fun t => ⟨?_, low _⟩,
      fun t a => ?_, fun t a => ?_, fun t t' i => ?_⟩
    · have c : Continuous fun w => lower w s := paste continuous_id (continuous_const _) rfl
      exact c.comp ((continuous_shift _).comp (continuous_neg.comp cc))
    · have b := shift_mono (whole s + 1) (neg_le (most t))
      rw [neg_mark, shift_mark, show -(n : Int) + (whole s + 1) = p by omega] at b
      show le (mark p) (lower _ s)
      unfold lower
      by_cases c : le (shift (neg (clamp t)) (whole s + 1)) s
      · rw [if_pos c]
        exact b
      · rw [if_neg c]
        exact h
    · show lower (shift (neg (clamp t)) (whole s + 1)) s = s
      rw [show clamp t = zero from if_pos a, neg_zero]
      exact if_neg (below_next s)
    · have b : ¬ le t zero := fun c => by
        have c : le (mark n) (mark 0 : T) := by
          rw [mark_zero]
          exact le_trans a c
        have := mark_iff.1 c
        omega
      have e : clamp t = mark n := by
        by_cases c : le t (mark n)
        · rw [show clamp t = t from (if_neg b).trans (if_pos c)]
          exact antisymm c a
        · exact (if_neg b).trans (if_neg c)
      show lower (shift (neg (clamp t)) (whole s + 1)) s = mark p
      rw [e, neg_mark, shift_mark, show -(n : Int) + (whole s + 1) = p by omega]
      exact if_pos h
    · exact lower_mono _ _ (shift_mono _ (neg_le (mono t t' i)))
  by_cases h : le s (mark p)
  · have h' := neg_le h
    rw [neg_mark] at h'
    obtain ⟨n, θ, a, b, c, d, e⟩ := down (neg s) (-p) h'
    refine ⟨n, fun t => neg (θ t), continuous_neg.comp a, fun t => .inl ⟨?_, ?_⟩, fun t i => ?_,
      fun t i => ?_, fun _ t t' i => neg_le (e t t' i)⟩
    · have := neg_le (b t).2
      rwa [neg_neg] at this
    · have := neg_le (b t).1
      rwa [neg_mark, Int.neg_neg] at this
    · dsimp only
      rw [c t i, neg_neg]
    · dsimp only
      rw [d t i, neg_mark, Int.neg_neg]
  · obtain ⟨n, θ, a, b, c, d, _⟩ := down s p ((total _ _).resolve_left h)
    exact ⟨n, θ, a, fun t => .inr (b t), c, d, fun i => absurd i h⟩

/-- One shaft turns and the others rest. -/
theorem one_turn {c : J → T} {j : J} {p : Int} (easy : j = j₀ → Easy free N τ (c j) p)
    (ok : ∀ u, Amid u (c j) (mark p) → fits (put c j u) ∧ shows (put c j u) x) :
    Run free N τ j₀ fits shows near read c x 0 (put c j (mark p)) x := by
  obtain ⟨n, θ, cont, mid, low, high, up⟩ := sweep (c j) p
  have o : le (zero : T) (mark n) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  refine ⟨n, fun t => put c j (θ t), fun i => ?_, fun t => (ok _ (mid t)).1, fun t h => ?_,
    fun t h => ?_, .wait (.start (ok _ (mid _)).2) o fun v _ _ => (ok _ (mid v)).2,
    fun m t t' h hm => ?_⟩
  · by_cases h : i = j
    · subst h
      simp only [put_same]
      exact cont
    · simp only [put_other _ _ h]
      exact continuous_const _
  · dsimp only
    rw [low t h, put_self]
  · dsimp only
    rw [high t h]
  · by_cases e : j₀ = j
    · subst e
      simp only [put_same] at hm ⊢
      rcases easy rfl with ⟨nf, go⟩ | side
      · exact le_trans hm (up go t t' (h.resolve_right nf))
      · rcases mid t with ⟨_, b⟩ | ⟨_, b⟩
        · have b := mark_iff.1 (le_trans hm b)
          rcases mid t' with ⟨a', _⟩ | ⟨a', _⟩
          · exact le_trans ((side m).2 b) a'
          · exact le_trans (mark_le b) a'
        · have b := le_trans hm b
          rcases mid t' with ⟨a', _⟩ | ⟨a', _⟩
          · exact le_trans b a'
          · exact le_trans (mark_le ((side m).1 b)) a'
    · simp only [put_other _ _ e] at hm ⊢
      exact hm

open Classical in
/-- All shafts turn to their marks, one after the other. -/
theorem carry {js : List J} (all : ∀ j, j ∈ js) {c : J → T} {p : J → Int} (fc : fits c)
    (sc : shows c x) (easy : Easy free N τ (c j₀) (p j₀))
    (step : ∀ d j u, fits d → shows d x → (∀ i, d i = c i ∨ d i = mark (p i)) → d j = c j →
      Amid u (c j) (mark (p j)) → fits (put d j u) ∧ shows (put d j u) x) :
    Run free N τ j₀ fits shows near read c x 0 (fun j => mark (p j)) x := by
  let mix : List J → J → T := fun l j => if j ∈ l then mark (p j) else c j
  have go : ∀ l, Run free N τ j₀ fits shows near read c x 0 (mix l) x := by
    intro l
    induction l with
    | nil =>
      have e : mix [] = c := funext fun j => if_neg (List.not_mem_nil _)
      rw [e]
      exact .rest fc sc
    | cons j l ih =>
      by_cases h : j ∈ l
      · have e : mix (j :: l) = mix l := funext fun i => by
          by_cases hi : i ∈ l
          · exact (if_pos (List.mem_cons_of_mem _ hi)).trans (if_pos hi).symm
          · refine (if_neg fun c => ?_).trans (if_neg hi).symm
            rcases List.mem_cons.1 c with rfl | c
            · exact hi h
            · exact hi c
        rw [e]
        exact ih
      · have e : mix (j :: l) = put (mix l) j (mark (p j)) := funext fun i => by
          by_cases hi : i = j
          · subst hi
            rw [put_same]
            exact if_pos (List.mem_cons_self _ _)
          · rw [put_other _ _ hi]
            by_cases hl : i ∈ l
            · exact (if_pos (List.mem_cons_of_mem _ hl)).trans (if_pos hl).symm
            · exact (if_neg fun c => (List.mem_cons.1 c).elim hi hl).trans (if_neg hl).symm
        have at_j : mix l j = c j := if_neg h
        rw [e]
        refine ih.trans (one_turn (fun e => ?_) fun u hu => ?_)
        · rw [at_j, e]
          exact easy
        · rw [at_j] at hu
          exact step _ j u ih.finish.1 ih.finish.2 (fun i => by
            by_cases hi : i ∈ l
            · exact .inr (if_pos hi)
            · exact .inl (if_neg hi)) at_j hu
  have e : mix js = fun j => mark (p j) := funext fun j => if_pos (all j)
  rw [← e]
  exact go js

end carry

/-! ### The ratcheted shaft in the box of crossed shafts -/

/-- The angle of the step lies in the border between place 0 and place 1 of switch shaft `i₀`, where
the fans allow what both places allow. This shaft has three places or more. -/
structure Toothed {B : Box I R V} (W : Widths B) (i₀ : I) (τ : Int) : Prop where
  three : 3 ≤ B.places i₀
  low : B.space i₀ - W.switch_in i₀ ≤ τ
  high : τ ≤ W.switch_in i₀

/-- The shaft at the angle `u` is on the same side of every pass as the place `v`. -/
def Side [Line T] (B : Box I R V) (i₀ : I) (τ v : Int) (u : T) : Prop :=
  ∀ m : Int, (v ≤ B.places i₀ * m → le u (mark (τ + B.turn * m))) ∧
    (B.places i₀ * m + 1 ≤ v → le (mark (τ + B.turn * m)) u)

/-- The setting `x` is shown by a pose. This is `Shows` of CrossedShafts.lean, but the ratcheted
shaft shows a place only from the side of the step where the place is. Exactly at the step it shows
both. -/
def Seen [Line T] {B : Box I R V} (W : Widths B) (i₀ : I) (τ : Int) (a : I ⊕ R → T) (x : I → V) :
    Prop :=
  ∀ i, ∃ v, Within (W.switch_in i) (v * B.space i) (a (.inl i)) ∧ B.name i v = x i ∧
    (i = i₀ → Side B i₀ τ v (a (.inl i)))

/-- The change from `x` to `y` is not the step back from place 1 to place 0 of the ratcheted
switch. -/
def Forward (B : Box I R V) (i₀ : I) (x y : I → V) : Prop :=
  ¬ (x i₀ = B.name i₀ 1 ∧ y i₀ = B.name i₀ 0)

/-- The observer changes one switch at a time, and he never writes that the ratcheted shaft went
back over the step. -/
def Ahead (B : Box I R V) (i₀ : I) (x y : I → V) : Prop := Single x y ∧ Forward B i₀ x y

/-- A play of the puzzle in which the ratcheted switch never goes back from place 1 to place 0. All
other moves of `Box.Walk` are allowed. The number counts the changes of the picture. -/
inductive Play (B : Box I R V) (i₀ : I) (read : (I → V) → P) (x : I → V) : Nat → (I → V) → Prop
  | stay : B.Legal x → Play B i₀ read x 0 x
  | still {k y z} : Play B i₀ read x k y → B.Near y z → Forward B i₀ y z → B.Legal z →
      read z = read y → Play B i₀ read x k z
  | turn {k y z} : Play B i₀ read x k y → B.Near y z → Forward B i₀ y z → B.Legal z →
      read z ≠ read y → Play B i₀ read x (k + 1) z

section ratchet

variable [Continuum T] {B : Box I R V} {W : Widths B} {C : Contacts B W T} {read : (I → V) → P}
  {i₀ : I} {τ : Int}

theorem Toothed.small (h : Toothed W i₀ τ) : 0 < τ ∧ τ < B.space i₀ := by
  have := h.low
  have := h.high
  have := W.switch_grow i₀
  have := W.switch_clear i₀
  omega

theorem turn_mul (B : Box I R V) (i : I) (m : Int) :
    B.turn * m = B.places i * m * B.space i := by
  rw [← B.round i, Int.mul_right_comm]

/-- Which places are behind the `m`-th pass. -/
theorem pass_le (h : Toothed W i₀ τ) {m v : Int} :
    τ + B.turn * m ≤ v * B.space i₀ ↔ B.places i₀ * m + 1 ≤ v := by
  have ⟨a, b⟩ := h.small
  have pos := B.space_pos i₀
  rw [turn_mul B i₀]
  constructor
  · intro c
    have := apart (d := 0) pos (show B.places i₀ * m * B.space i₀ < v * B.space i₀ + 0 * B.space i₀ by
      omega)
    omega
  · intro c
    have := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt pos)
    rw [Int.add_mul] at this
    omega

theorem side_rest (h : Toothed W i₀ τ) (v : Int) :
    Side B i₀ τ v (mark (v * B.space i₀) : T) := fun m => by
  refine ⟨fun c => mark_le ?_, fun c => mark_le ((pass_le h).2 c)⟩
  apply Classical.byContradiction
  intro no
  have := (pass_le h (m := m) (v := v)).1 (by omega)
  omega

theorem Side.amid {v : Int} {u p q : T} (h : Side B i₀ τ v p) (h' : Side B i₀ τ v q)
    (mid : Amid u p q) : Side B i₀ τ v u := fun m => by
  rcases mid with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨fun c => le_trans j ((h' m).1 c), fun c => le_trans ((h m).2 c) i⟩
  · exact ⟨fun c => le_trans j ((h m).1 c), fun c => le_trans ((h' m).2 c) i⟩

theorem Side.same {v v' : Int} {u : T} (h : Side B i₀ τ v u)
    (e : ∀ m, B.places i₀ * m + 1 ≤ v ↔ B.places i₀ * m + 1 ≤ v') : Side B i₀ τ v' u := fun m => by
  have := e m
  exact ⟨fun c => (h m).1 (by omega), fun c => (h m).2 (by omega)⟩

theorem Side.shift {v : Int} {u : T} (h : Side B i₀ τ v u) (n : Int) :
    Side B i₀ τ (v + B.places i₀ * n) (shift u (B.turn * n)) := fun m => by
  have e : ∀ c : Int, c * (m - n) = c * m - c * n := fun c => Int.mul_sub c m n
  have move : (mark (τ + B.turn * m) : T) = Line.shift (mark (τ + B.turn * (m - n))) (B.turn * n) := by
    rw [shift_mark, e]
    congr 1
    omega
  rw [move]
  have e := e (B.places i₀)
  exact ⟨fun c => shift_mono _ ((h (m - n)).1 (by omega)),
    fun c => shift_mono _ ((h (m - n)).2 (by omega))⟩

/-- A shaft that is not exactly at the step turns to the place that it shows without a pass. -/
theorem Side.easy {free : Prop} (h : Toothed W i₀ τ) {v : Int} {u : T} (s : Side B i₀ τ v u)
    (off : ∀ m : Int, u ≠ mark (τ + B.turn * m)) : Easy free B.turn τ u (v * B.space i₀) :=
  .inr fun m => by
    rw [pass_le h]
    constructor
    · intro c
      apply Classical.byContradiction
      intro no
      exact off m (antisymm ((s m).1 (by omega)) c)
    · exact (s m).2

theorem Seen.shows {a : I ⊕ R → T} {x : I → V} (h : Seen W i₀ τ a x) : Shows B W a x := fun i =>
  let ⟨v, hv, e, _⟩ := h i
  ⟨v, hv, e⟩

theorem seen_rest (h : Toothed W i₀ τ) {g : I → Int} {κ : R → Int} {x : I → V}
    (e : ∀ i, B.name i (g i) = x i) : Seen W i₀ τ (rest B g κ : I ⊕ R → T) x := fun i =>
  ⟨g i, within_mark.2 (by have := switch_pos W i; dsimp only; omega), e i, fun c => by
    subst c
    exact side_rest h _⟩

/-! ### Every motion with the pawl is a play -/

/-- The record of every observer is a play. -/
theorem watch_play {path : T → I ⊕ R → T} {s e : T} {x y : I → V} {k : Nat}
    (ok : ∀ t, C.Fits (path t)) (w : Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k e y) :
    Play B i₀ read x k y := by
  have core : ∀ t i r, ¬ (B.Spoils (W.switch_in i) i r (path t (.inl i)) ∧
      B.Asks W.rule_in i r (path t (.inr r))) := fun t i r h => ok t i r (C.inner h.1 h.2)
  induction w with
  | start h => exact .stay (shown_legal (core _) h.shows)
  | wait _ _ _ ih => exact ih
  | still w n h e ih =>
    exact .still ih (shown_near w.ends.shows h.shows n.1) n.2 (shown_legal (core _) h.shows) e
  | turn w n h e ih =>
    exact .turn ih (shown_near w.ends.shows h.shows n.1) n.2 (shown_legal (core _) h.shows) e

/-! ### Every play is a motion with the pawl -/

/-- Every pose that fits can be turned to the places that it shows. The ratcheted shaft must not
stand exactly at the step. It does not pass the step on this way. -/
theorem settle_to {free : Prop} {near : (I → V) → (I → V) → Prop} (tt : Toothed W i₀ τ) {js : List (I ⊕ R)} (all : ∀ j, j ∈ js)
    {a : I ⊕ R → T} (fa : C.Fits a) (off : ∀ m : Int, a (.inl i₀) ≠ mark (τ + B.turn * m))
    {g : I → Int} {κ : R → Int} {x : I → V}
    (hg : ∀ i, Within (W.switch_in i) (g i * B.space i) (a (.inl i))) (eg : ∀ i, B.name i (g i) = x i)
    (side : Side B i₀ τ (g i₀) (a (.inl i₀)))
    (hκ : ∀ r, Within W.rule_in (κ r * B.third) (a (.inr r))) :
    Run free B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) near read a x 0 (rest B g κ) x := by
  have sa : Seen W i₀ τ a x := fun i => ⟨g i, hg i, eg i, fun c => by subst c; exact side⟩
  refine carry (js := js) all fa sa (side.easy tt off) fun d j u fd sd _ at_j hu => ?_
  cases j with
  | inl i =>
    have other : ∀ r, put d (.inl i) u (.inr r) = d (.inr r) := fun r => put_other _ _ (by simp)
    constructor
    · intro i' r m
      rw [other] at m
      by_cases e : i' = i
      · subst e
        rw [put_same] at m
        have := C.ease_switch (hg i') hu m
        rw [← at_j] at this
        exact fd i' r this
      · rw [put_other _ _ (by simpa using e)] at m
        exact fd i' r m
    · intro i'
      by_cases e : i' = i
      · subst e
        rw [put_same]
        have := switch_pos W i'
        refine ⟨g i', hu.within (hg i') (within_mark.2 (by dsimp only; omega)), eg i', fun c => ?_⟩
        subst c
        exact side.amid (side_rest tt _) hu
      · rw [put_other _ _ (by simpa using e)]
        exact sd i'
  | inr r =>
    have other : ∀ i, put d (.inr r) u (.inl i) = d (.inl i) := fun i => put_other _ _ (by simp)
    constructor
    · intro i r' m
      rw [other] at m
      by_cases e : r' = r
      · subst e
        rw [put_same] at m
        have := C.ease_rule (hκ r') hu m
        rw [← at_j] at this
        exact fd i r' this
      · rw [put_other _ _ (by simpa using e)] at m
        exact fd i r' m
    · intro i
      rw [other]
      exact sd i

/-- The places that a pose shows, and the wishes that its rule shafts point at. -/
theorem places_of {a : I ⊕ R → T} (fa : C.Fits a) {x : I → V} (sa : Seen W i₀ τ a x) : ∃ g κ,
    (∀ i, Within (W.switch_in i) (g i * B.space i) (a (.inl i))) ∧ (∀ i, B.name i (g i) = x i) ∧
    Side B i₀ τ (g i₀) (a (.inl i₀)) ∧
    (∀ r, Within W.rule_in (κ r * B.third) (a (.inr r))) ∧ Good B g κ := by
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice sa
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice fun r =>
    near_place B.third_pos W.rule_cover (a (.inr r))
  refine ⟨g, κ, fun i => (hg i).1, fun i => (hg i).2.1, (hg i₀).2.2 rfl, hκ, fun r => ?_⟩
  obtain ⟨l, hl⟩ := wish_some (B.filled r) (κ r)
  exact ⟨l, hl, Classical.byContradiction fun no => fa l.1 r
    (C.inner ⟨g l.1, l, wish_mem hl, rfl, no, (hg l.1).1⟩ ⟨κ r, l, hl, rfl, hκ r⟩)⟩

/-- Rule shafts turn from any met wishes straight to any other met wishes. -/
theorem rule_turns (tt : Toothed W i₀ τ) {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {g : I → Int}
    {κ κt : R → Int} {x : I → V} (eg : ∀ i, B.name i (g i) = x i) (good : Good B g κ)
    (goal : Good B g κt) :
    ∃ κ', (∀ r, ∃ m : Int, κ' r = κt r + 3 * m) ∧ Good B g κ' ∧
      Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
        (rest B g κ : I ⊕ R → T) x 0 (rest B g κ') x := by
  let κ' : R → Int := fun r => κ r + ((κt r - κ r + 1) % 3 - 1)
  have back : ∀ r, ∃ m : Int, κ' r = κt r + 3 * m := fun r =>
    ⟨-((κt r - κ r + 1) / 3), by show κ r + ((κt r - κ r + 1) % 3 - 1) = _; omega⟩
  have good' : Good B g κ' := fun r => by
    obtain ⟨m, e⟩ := back r
    rw [show wish (B.rule r) (κ' r) = wish (B.rule r) (κt r) from wish_same (by omega)]
    exact goal r
  refine ⟨κ', back, good', carry (js := js) all (rest_fits good) (seen_rest tt eg)
    (.inl ⟨id, le_self _⟩) fun d j u _ _ mix _ hu => ?_⟩
  have mid : ∀ i, Amid (put d j u i) (rest B g κ i : T) (rest B g κ' i) := fun i => by
    by_cases e : i = j
    · subst e
      rw [put_same]
      exact hu
    · rw [put_other _ _ e]
      rcases mix i with h | h <;> rw [h]
      · exact .left
      · exact .right
  refine ⟨amid_fits (fun _ => by omega) (fun r => ?_) good good good' good' mid, fun i => ?_⟩
  · show κ r + _ ≤ _ ∧ _ ≤ κ r + _ + 1
    omega
  · have : put d j u (.inl i) = mark (g i * B.space i) := (mid (.inl i)).eq
    rw [this]
    exact seen_rest (κ := κ) tt eg i

open Classical in
/-- **One switch shaft turns to the next place.** If it is the ratcheted shaft and it turns back, then
it does not start from place 1. -/
theorem switch_turn (tt : Toothed W i₀ τ) {g : I → Int} {κ : R → Int} {x y : I → V} {i : I}
    {e : Int} (unit : e = 1 ∨ e = -1)
    (ahead : i = i₀ → e = -1 → ∀ m : Int, g i ≠ B.places i₀ * m + 1) (eg : ∀ j, B.name j (g j) = x j)
    (eg' : ∀ j, B.name j (if j = i then g i + e else g j) = y j) (one : Ahead B i₀ x y)
    (good : Good B g κ) (good' : Good B (fun j => if j = i then g i + e else g j) κ) :
    ∃ k, (read y = read x → k = 0) ∧ (read y ≠ read x → k = 1) ∧
      Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
        (rest B g κ : I ⊕ R → T) x k
        (rest B (fun j => if j = i then g i + e else g j) κ) y := by
  generalize hg' : (fun j => if j = i then g i + e else g j) = g' at good' ⊢
  have gi : g' i = g i + e := by rw [← hg']; exact if_pos rfl
  have gj : ∀ j, j ≠ i → g' j = g j := fun j h => by rw [← hg']; exact if_neg h
  replace eg' : ∀ j, B.name j (g' j) = y j := fun j => by rw [← eg' j, ← hg']
  have w0 := switch_pos W i
  have w1 := W.switch_cover i
  have w2 := W.switch_grow i
  have w3 := W.switch_clear i
  have step : g' i * B.space i = g i * B.space i + e * B.space i := by rw [gi, Int.add_mul]
  -- The angle at which the record changes. It is the step itself when the shaft passes the step.
  obtain ⟨m, between, near_old, near_new, side⟩ : ∃ m : Int,
      Amid (mark m : T) (mark (g i * B.space i)) (mark (g' i * B.space i)) ∧
      Within (W.switch_in i) (g i * B.space i) (mark m : T) ∧
      Within (W.switch_in i) (g' i * B.space i) (mark m : T) ∧
      (i = i₀ → Side B i₀ τ (g i) (mark m : T) ∧ Side B i₀ τ (g' i) (mark m : T) ∧
        Easy False B.turn τ (mark (g i * B.space i) : T) m ∧
        Easy False B.turn τ (mark m : T) (g' i * B.space i)) := by
    by_cases cross : i = i₀ ∧ e = 1 ∧ ∃ n : Int, g i = B.places i₀ * n
    · obtain ⟨rfl, rfl, n, hn⟩ := cross
      have ⟨_, t1⟩ := tt.small
      have low := tt.low
      have high := tt.high
      have en : B.turn * n = g i * B.space i := by rw [turn_mul B i, hn]
      have fwd : le (mark (g i * B.space i) : T) (mark (τ + B.turn * n)) ∧
          le (mark (τ + B.turn * n) : T) (mark (g' i * B.space i)) := by
        rw [step]
        exact ⟨mark_le (by omega), mark_le (by omega)⟩
      have pos := tt.three
      have ord : ∀ {a b : Int}, B.places i * a < B.places i * b + 1 → a ≤ b := fun {a b} c => by
        have : B.places i * a ≤ B.places i * b := by omega
        exact Int.le_of_mul_le_mul_left this (by omega)
      have mul : ∀ {a b : Int}, a ≤ b → B.turn * a ≤ B.turn * b := fun {a b} c =>
        Int.mul_le_mul_of_nonneg_left c (by
          rw [← B.thirds]
          have := B.third_pos
          omega)
      refine ⟨τ + B.turn * n, .inl fwd, within_mark.2 (by omega), within_mark.2 (by rw [step]; omega),
        fun _ => ⟨fun q => ⟨fun c => mark_le ?_, fun c => mark_le ?_⟩,
          fun q => ⟨fun c => mark_le ?_, fun c => mark_le ?_⟩, .inl ⟨id, fwd.1⟩, .inl ⟨id, fwd.2⟩⟩⟩
      · have := mul (ord (a := n) (b := q) (by omega))
        omega
      · have := mul (ord (a := q) (b := n) (by omega))
        omega
      · have := mul (ord (a := n) (b := q) (by omega))
        omega
      · have := mul (ord (a := q) (b := n) (by omega))
        omega
    · have between : Amid (mark (g i * B.space i + e * W.switch_in i) : T) (mark (g i * B.space i))
          (mark (g' i * B.space i)) := by
        rw [step]
        rcases unit with rfl | rfl
        · exact .inl ⟨mark_le (by omega), mark_le (by omega)⟩
        · exact .inr ⟨mark_le (by omega), mark_le (by omega)⟩
      refine ⟨g i * B.space i + e * W.switch_in i, between, within_mark.2 (by
        rcases unit with rfl | rfl <;> omega), within_mark.2 (by
        rw [step]
        rcases unit with rfl | rfl <;> omega), fun c => ?_⟩
      subst c
      have same : ∀ m, B.places i * m + 1 ≤ g i ↔ B.places i * m + 1 ≤ g' i := fun m => by
        rw [gi]
        rcases unit with rfl | rfl
        · have : g i ≠ B.places i * m := fun c => cross ⟨rfl, rfl, m, c⟩
          omega
        · have := ahead rfl rfl m
          omega
      have a := side_rest (T := T) tt (g i)
      have b := side_rest (T := T) tt (g' i)
      refine ⟨a.amid (b.same fun m => (same m).symm) between, (a.same same).amid b between, ?_, ?_⟩
      · refine .inr fun q => ?_
        rw [mark_iff, pass_le tt]
        constructor
        · intro c
          have h := (pass_le tt (v := g i)).2 c
          have h' := (pass_le tt (v := g' i)).2 ((same q).1 c)
          rcases between with ⟨u, _⟩ | ⟨u, _⟩
          · have := mark_iff.1 u
            omega
          · have := mark_iff.1 u
            omega
        · intro c
          rcases between with ⟨_, v⟩ | ⟨_, v⟩
          · have := mark_iff.1 v
            exact (same q).2 ((pass_le tt).1 (by omega))
          · have := mark_iff.1 v
            exact (pass_le tt).1 (by omega)
      · refine .inr fun q => ?_
        rw [mark_iff, pass_le tt]
        constructor
        · intro c
          rcases between with ⟨_, v⟩ | ⟨_, v⟩
          · have := mark_iff.1 v
            exact (pass_le tt).1 (by omega)
          · have := mark_iff.1 v
            exact (same q).1 ((pass_le tt).1 (by omega))
        · intro c
          have h := (pass_le tt (v := g' i)).2 c
          have h' := (pass_le tt (v := g i)).2 ((same q).2 c)
          rcases between with ⟨u, _⟩ | ⟨u, _⟩
          · have := mark_iff.1 u
            omega
          · have := mark_iff.1 u
            omega
  have fits : ∀ u : T, Amid u (mark (g i * B.space i)) (mark (g' i * B.space i)) →
      C.Fits (put (rest B g κ) (.inl i) u) := by
    intro u hu
    refine amid_fits (g := g) (g' := g') (fun j => ?_) (fun _ => by omega) good good' good good'
      fun j => ?_
    · by_cases h : j = i
      · subst h
        omega
      · rw [gj j h]
        omega
    · by_cases h : j = .inl i
      · subst h
        rw [put_same]
        exact hu
      · rw [put_other _ _ h]
        cases j with
        | inl j =>
          show Amid (mark (g j * _)) (mark (g j * _)) (mark (g' j * _))
          exact .left
        | inr r => exact .left
  have shows_old : ∀ u : T, Amid u (mark (g i * B.space i)) (mark m) →
      Seen W i₀ τ (put (rest B g κ) (.inl i) u) x := by
    intro u hu j
    by_cases h : j = i
    · subst h
      rw [put_same]
      refine ⟨g j, hu.within (within_mark.2 ⟨by omega, by omega⟩) near_old, eg j, fun c => ?_⟩
      have := (side c).1
      subst c
      exact (side_rest tt _).amid this hu
    · rw [put_other _ _ (by simpa using h)]
      exact seen_rest tt eg j
  have shows_new : ∀ u : T, Amid u (mark m) (mark (g' i * B.space i)) →
      Seen W i₀ τ (put (rest B g κ) (.inl i) u) y := by
    intro u hu j
    by_cases h : j = i
    · subst h
      rw [put_same]
      refine ⟨g' j, hu.within near_new (within_mark.2 (by omega)), eg' j, fun c => ?_⟩
      have := (side c).2.1
      subst c
      exact this.amid (side_rest tt _) hu
    · rw [put_other _ _ (by simpa using h)]
      have := seen_rest (T := T) (W := W) (κ := κ) tt eg' j
      have e : (rest B g' κ (.inl j) : T) = rest B g κ (.inl j) := by
        show mark (g' j * _) = mark (g j * _)
        rw [gj j h]
      rwa [e] at this
  have first : Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
      (rest B g κ : I ⊕ R → T) x 0 (put (rest B g κ) (.inl i) (mark m)) x :=
    one_turn (fun c => (side (Sum.inl.inj c)).2.2.1) fun u hu =>
      ⟨fits u (hu.shrink between), shows_old u hu⟩
  have last : Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
      (put (rest B g κ : I ⊕ R → T) (.inl i) (mark m)) y 0 (rest B g' κ) y := by
    have twice : ∀ u : T, put (put (rest B g κ) (.inl i) (mark m)) (.inl i) u =
        put (rest B g κ) (.inl i) u := fun u => funext fun j => by
      by_cases h : j = .inl i
      · subst h
        rw [put_same, put_same]
      · rw [put_other _ _ h, put_other _ _ h, put_other _ _ h]
    have final : put (rest B g κ) (.inl i) (mark (g' i * B.space i)) = (rest B g' κ : I ⊕ R → T) :=
      funext fun j => by
        by_cases h : j = .inl i
        · subst h
          rw [put_same]
          rfl
        · rw [put_other _ _ h]
          cases j with
          | inl j =>
            show mark (g j * _) = mark (g' j * _)
            rw [gj j (by simpa using h)]
          | inr r => rfl
    have := one_turn (free := False) (N := B.turn) (τ := τ) (j₀ := .inl i₀) (fits := C.Fits)
      (shows := Seen W i₀ τ) (near := Ahead B i₀) (read := read) (x := y)
      (c := put (rest B g κ : I ⊕ R → T) (.inl i) (mark m)) (j := .inl i) (p := g' i * B.space i)
      (fun c => by
        rw [put_same]
        exact (side (Sum.inl.inj c)).2.2.2) fun u hu => by
        rw [put_same] at hu
        rw [twice]
        exact ⟨fits u (hu.swap.shrink between.swap).swap, shows_new u hu⟩
    rwa [twice, final] at this
  by_cases h : read y = read x
  · refine ⟨0, fun _ => rfl, fun c => absurd h c, ?_⟩
    exact (first.still one (shows_new _ .left) h).trans last
  · refine ⟨1, fun c => absurd c h, fun _ => rfl, ?_⟩
    exact (first.turn one (shows_new _ .left) h).trans last

open Classical in
/-- **Every play is a motion with the pawl** from rest to rest, with the same number of changes. -/
theorem play_run (tt : Toothed W i₀ τ) {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {g : I → Int}
    {κ : R → Int} {x y : I → V} {k : Nat} (eg : ∀ i, B.name i (g i) = x i) (good : Good B g κ)
    (w : Play B i₀ read x k y) :
    ∃ g' κ', (∀ i, B.name i (g' i) = y i) ∧ Good B g' κ' ∧
      Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
        (rest B g κ : I ⊕ R → T) x k (rest B g' κ') y := by
  have step : ∀ {g : I → Int} {κ : R → Int} {y z : I → V}, (∀ i, B.name i (g i) = y i) →
      Good B g κ → B.Near y z → Forward B i₀ y z → B.Legal z → ∃ k, (read z = read y → k = 0) ∧
        (read z ≠ read y → k = 1) ∧ ∃ g' κ', (∀ i, B.name i (g' i) = z i) ∧ Good B g' κ' ∧
        Run False B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read
          (rest B g κ : I ⊕ R → T) y k (rest B g' κ') z := by
    intro g κ y z eg good near fwd lz
    obtain ⟨i, v, ev, next, ne, same⟩ := near
    have one : Ahead B i₀ y z := ⟨⟨i, ne, same⟩, fwd⟩
    have ly : B.Legal y := fun r => by
      obtain ⟨l, hl, ok⟩ := good r
      exact ⟨l, wish_mem hl, by rwa [eg] at ok⟩
    obtain ⟨κt, ht⟩ := Classical.axiomOfChoice fun r => shared_wish ly lz one.1 r
    have goal : Good B g κt := fun r => by
      obtain ⟨l, hl, a, _⟩ := ht r
      exact ⟨l, hl, by rwa [eg]⟩
    obtain ⟨κ', back, good', run⟩ :=
      rule_turns (W := W) (C := C) (read := read) tt all eg good goal
    obtain ⟨e, unit, ez⟩ : ∃ e : Int, (e = 1 ∨ e = -1) ∧ z i = B.name i (v + e) := by
      rcases next with h | h
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨-1, .inr rfl, h⟩
    obtain ⟨m, em⟩ := (B.name_same i v (g i)).1 (ev.symm.trans (eg i).symm)
    have ez' : B.name i (g i + e) = z i := by
      rw [ez]
      exact ((B.name_same i _ _).2 ⟨m, by rw [em]; omega⟩).symm
    have eg' : ∀ j, B.name j (if j = i then g i + e else g j) = z j := fun j => by
      by_cases h : j = i
      · subst h
        rw [if_pos rfl, ez']
      · rw [if_neg h, eg, same j h]
    have good'' : Good B (fun j => if j = i then g i + e else g j) κ' := fun r => by
      obtain ⟨l, hl, _, b⟩ := ht r
      obtain ⟨n, en⟩ := back r
      exact ⟨l, by rw [wish_same (show κ' r % 3 = κt r % 3 by omega), hl], by
        dsimp only
        rwa [eg']⟩
    have ahead : i = i₀ → e = -1 → ∀ m : Int, g i ≠ B.places i₀ * m + 1 := by
      rintro rfl rfl n hn
      refine fwd ⟨?_, ?_⟩
      · rw [← eg i, hn]
        exact ((B.name_same i _ _).2 ⟨n, by omega⟩).symm
      · rw [← ez', hn]
        exact ((B.name_same i _ _).2 ⟨n, by omega⟩).symm
    obtain ⟨k, a, b, run'⟩ :=
      switch_turn (W := W) (C := C) (read := read) tt unit ahead eg eg' one good' good''
    exact ⟨k, a, b, _, κ', eg', good'', by
      have := run.trans run'
      rwa [Nat.zero_add] at this⟩
  induction w with
  | stay _ => exact ⟨g, κ, eg, good, .rest (rest_fits good) (seen_rest tt eg)⟩
  | still _ near fwd legal e ih =>
    obtain ⟨g', κ', eg', good', run⟩ := ih
    obtain ⟨k', zero, _, g'', κ'', eg'', good'', run'⟩ := step eg' good' near fwd legal
    obtain rfl := zero e
    exact ⟨g'', κ'', eg'', good'', run.trans run'⟩
  | turn _ near fwd legal e ih =>
    obtain ⟨g', κ', eg', good', run⟩ := ih
    obtain ⟨k', _, one, g'', κ'', eg'', good'', run'⟩ := step eg' good' near fwd legal
    obtain rfl := one e
    exact ⟨g'', κ'', eg'', good'', run.trans run'⟩

/-- A watch in which nothing was written does not use the rule for changes. -/
theorem Run.silent {fits : (J → T) → Prop} {shows : (J → T) → X → Prop} {near : X → X → Prop}
    {read : X → P} {free : Prop} {N : Int} {j₀ : J} {a b : J → T} {x : X}
    (r : Run free N τ j₀ fits shows (fun _ _ => False) read a x 0 b x) :
    Run free N τ j₀ fits shows near read a x 0 b x := by
  obtain ⟨n, path, cont, ok, low, high, w, p⟩ := r
  refine ⟨n, path, cont, ok, low, high, ?_, p⟩
  have go : ∀ {k t y}, Watch shows (fun _ _ => False) read path zero x k t y →
      Watch shows near read path zero x k t y := by
    intro k t y w
    induction w with
    | start h => exact .start h
    | wait _ l s ih => exact .wait ih l s
    | still _ n _ _ _ => exact n.elim
    | turn _ n _ _ _ => exact n.elim
  exact go w

/-- **The box with one ratcheted shaft plays exactly the rules with one forbidden step.** Take two
poses that fit, in which the ratcheted shaft does not stand exactly at the step, and settings `x`
and `y` that they show. There is a continuous motion of all shafts that obeys the pawl and in which
the picture changes exactly `k` times, exactly when the puzzle has such a play. -/
theorem motion_iff_play (tt : Toothed W i₀ τ) {js : List (I ⊕ R)} (all : ∀ j, j ∈ js)
    (C : Contacts B W T) {a b : I ⊕ R → T} {x y : I → V} {k : Nat} (fa : C.Fits a)
    (sa : Seen W i₀ τ a x) (oa : ∀ m : Int, a (.inl i₀) ≠ mark (τ + B.turn * m)) (fb : C.Fits b)
    (sb : Seen W i₀ τ b y) (ob : ∀ m : Int, b (.inl i₀) ≠ mark (τ + B.turn * m)) :
    Motion B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (Ahead B i₀) read a x k b y ↔
      Play B i₀ read x k y := by
  constructor
  · rintro ⟨path, s, e, _, ok, _, _, _, w⟩
    exact watch_play ok w
  · intro w
    obtain ⟨g, κ, hg, eg, side, hκ, good⟩ := places_of fa sa
    have start := settle_to (free := False) (near := Ahead B i₀) (read := read) tt all fa oa hg eg
      side hκ
    obtain ⟨g', κ', eg', good', play⟩ := play_run (W := W) (C := C) tt all eg good w
    obtain ⟨gb, κb, hg, egb, side, hκ, goodb⟩ := places_of fb sb
    have goal : Good B g' κb := fun r => by
      obtain ⟨l, hl, ok⟩ := goodb r
      exact ⟨l, hl, by rwa [eg', ← egb]⟩
    obtain ⟨κ'', back, _, last⟩ := rule_turns (W := W) (C := C) (read := read) tt all eg' good' goal
    obtain ⟨m, hm⟩ := Classical.axiomOfChoice fun i =>
      (B.name_same i (gb i) (g' i)).1 ((egb i).trans (eg' i).symm)
    obtain ⟨n, hn⟩ := Classical.axiomOfChoice back
    let turns : I ⊕ R → Int := fun j => match j with | .inl i => m i | .inr r => n r
    let b' : I ⊕ R → T := fun j => shift (b j) (B.turn * turns j)
    have fb' : C.Fits b' := fun i r h => fb i r (C.whole _ _ h)
    have off : ∀ q : Int, b' (.inl i₀) ≠ mark (τ + B.turn * q) := fun q c => by
      refine ob (q - m i₀) ?_
      have := congrArg (fun u => shift u (-(B.turn * m i₀))) c
      simp only [b', turns, shift_back, shift_mark] at this
      rw [this, Int.mul_sub]
      congr 1
      omega
    have final : Run True B.turn τ (.inl i₀) C.Fits (Seen W i₀ τ) (fun _ _ => False) read b' y 0
        (rest B g' κ'') y := by
      refine settle_to tt all fb' off (fun i => ?_) eg' ?_ fun r => ?_
      · have := (hg i).shift (B.turn * m i)
        rwa [show gb i * B.space i + B.turn * m i = g' i * B.space i by
          rw [hm i, Int.add_mul, turn_mul B i]] at this
      · rw [hm i₀]
        exact side.shift (m i₀)
      · have := (hκ r).shift (B.turn * n r)
        rwa [show κb r * B.third + B.turn * n r = κ'' r * B.third by
          rw [hn r, Int.add_mul, ← B.thirds, Int.mul_right_comm]] at this
    have := (start.trans (play.trans last)).trans (final.symm fun _ _ => id).silent.weaker
    rw [Nat.zero_add, Nat.add_zero] at this
    refine this.motion fun j => ⟨-turns j, ?_⟩
    show b j = shift (shift (b j) (B.turn * turns j)) (B.turn * -turns j)
    rw [Int.mul_neg, shift_back]

/-! ### Every motion with the pawl has an observer -/

/-- **Every pose shows a setting**, also in the borders and at the step. -/
theorem always_seen (tt : Toothed W i₀ τ) (a : I ⊕ R → T) : ∃ x, Seen W i₀ τ a x := by
  suffices each : ∀ i, ∃ v, Within (W.switch_in i) (v * B.space i) (a (.inl i)) ∧
      (i = i₀ → Side B i₀ τ v (a (.inl i))) by
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice each
    exact ⟨fun i => B.name i (v i), fun i => ⟨v i, (hv i).1, rfl, (hv i).2⟩⟩
  intro i
  obtain ⟨v, low, up⟩ := near_place (B.space_pos i) (Int.le_of_lt (W.switch_cover i)) (a (.inl i))
  by_cases c : i = i₀
  · subst c
    generalize a (.inl i) = u at low up ⊢
    have pos := B.space_pos i
    have three := tt.three
    have t1 := tt.low
    have t2 := tt.high
    have turn_pos : 0 < B.turn := by
      rw [← B.thirds]
      have := B.third_pos
      omega
    -- The shaft is between the pass `n` and the next pass.
    obtain ⟨n, hn, hn'⟩ : ∃ n : Int, le (mark (τ + B.turn * n)) u ∧
        le u (mark (τ + B.turn * (n + 1))) := by
      refine ⟨(whole u - τ) / B.turn, le_trans (mark_le ?_) (floor_le u),
        le_trans (le_of_lt (below_next u)) (mark_le ?_)⟩
      · have := Int.mul_ediv_self_le (x := whole u - τ) (k := B.turn) (by omega)
        omega
      · have := Int.lt_mul_ediv_self_add (x := whole u - τ) turn_pos
        rw [Int.mul_add]
        omega
    have mul : ∀ {a b : Int}, a ≤ b → B.turn * a ≤ B.turn * b := fun c =>
      Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt turn_pos)
    have times : ∀ {a b : Int}, a ≤ b → a * B.space i ≤ b * B.space i := fun h =>
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt pos)
    have ord : ∀ {a b : Int}, B.places i * a < B.places i * b + 1 → a ≤ b := fun {a b} c => by
      have : B.places i * a ≤ B.places i * b := by omega
      exact Int.le_of_mul_le_mul_left this (by omega)
    have next : B.places i * (n + 1) = B.places i * n + B.places i := by
      rw [Int.mul_add, Int.mul_one]
    have side : ∀ {w : Int}, B.places i * n + 1 ≤ w → w ≤ B.places i * (n + 1) →
        Side B i τ w u := fun {w} h h' m =>
      ⟨fun c => le_trans hn' (mark_le (by
        have d := ord (a := n) (b := m) (by omega)
        have d' : n ≠ m := fun e => by
          subst e
          omega
        have := mul (show n + 1 ≤ m by omega)
        omega)),
      fun c => le_trans (mark_le (by
        have d := ord (a := m) (b := n + 1) (by omega)
        have d' : m ≠ n + 1 := fun e => by
          subst e
          omega
        have := mul (show m ≤ n by omega)
        omega)) hn⟩
    have e0 := turn_mul B i n
    have e1 := turn_mul B i (n + 1)
    by_cases h : v ≤ B.places i * n
    · have := times h
      refine ⟨B.places i * n + 1, ⟨le_trans (mark_le ?_) hn, le_trans up (mark_le ?_)⟩,
        fun _ => side (by omega) (by omega)⟩ <;> rw [Int.add_mul] <;> omega
    · by_cases h' : B.places i * (n + 1) ≤ v
      · have := times h'
        exact ⟨B.places i * (n + 1), ⟨le_trans (mark_le (by omega)) low,
          le_trans hn' (mark_le (by omega))⟩, fun _ => side (by omega) (by omega)⟩
      · exact ⟨v, ⟨low, up⟩, fun _ => side (by omega) (by omega)⟩
  · exact ⟨v, ⟨low, up⟩, fun c' => absurd c' c⟩

/-- A shaft that obeys the pawl reaches the step at one first moment. Before it the shaft is below
the step, and after it the shaft is never below. -/
theorem first_pass {f : T → T} (cont : Continuous f) {θ p w : T}
    (up : ∀ t t', le t t' → le θ (f t) → le θ (f t')) (low : ¬ le θ (f p)) (high : le θ (f w)) :
    ∃ c, le p c ∧ le c w ∧ f c = θ ∧ (∀ u, le u c → le (f u) θ) ∧ ∀ u, le c u → le θ (f u) := by
  have bound : ∀ v t, le θ (f v) → ¬ le θ (f t) → le t v := fun v t h n =>
    (total t v).resolve_right fun c => n (up _ _ c h)
  obtain ⟨c, above, least⟩ := Continuum.sup (fun t => ¬ le θ (f t)) ⟨p, low⟩
    ⟨w, fun t => bound w t high⟩
  have before : ∀ u, ¬ le c u → ¬ le θ (f u) := fun u h n =>
    h (least u fun t => bound u t n)
  have after : ∀ u, ¬ le u c → le θ (f u) := fun u h => Classical.byContradiction fun n => h (above u n)
  have at_least : le θ (f c) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨l, r, hl, hr, q⟩ := (cont c θ).2 no
    obtain ⟨u, cu, ur⟩ := dense hr
    exact q u (lt_of_lt_le hl (le_of_lt cu)) ur (after u cu)
  have at_most : le (f c) θ := by
    apply Classical.byContradiction
    intro no
    obtain ⟨l, r, hl, hr, q⟩ := (cont c θ).1 no
    obtain ⟨u, lu, uc⟩ := dense hl
    exact before u uc (le_of_lt (q u lu (lt_of_le_lt (le_of_lt uc) hr)))
  refine ⟨c, above p low, least w fun t => bound w t high, antisymm at_most at_least, fun u h => ?_,
    fun u h => up _ _ h at_least⟩
  by_cases h' : le c u
  · rw [antisymm h h']
    exact at_most
  · exact (total _ _).resolve_right (before u h')

theorem names_differ (tt : Toothed W i₀ τ) {m m' : Int} :
    B.name i₀ (B.places i₀ * m) ≠ B.name i₀ (B.places i₀ * m' + 1) := fun c => by
  obtain ⟨q, h⟩ := (B.name_same i₀ _ _).1 c
  have h3 := tt.three
  have e : B.places i₀ * (m + q - m') = 1 := by
    rw [Int.mul_sub, Int.mul_add]
    omega
  rcases (by omega : m + q - m' ≤ 0 ∨ 1 ≤ m + q - m') with d | d
  · have := Int.mul_le_mul_of_nonneg_left d (by omega : 0 ≤ B.places i₀)
    omega
  · have := Int.mul_le_mul_of_nonneg_left d (by omega : 0 ≤ B.places i₀)
    omega

open Classical in
/-- The observer can rewrite the record, one switch at a time, unless this needs the forbidden
change. -/
theorem rewrite_record {path : T → I ⊕ R → T} {s t : T} {x y z : I → V} {k : Nat}
    (tt : Toothed W i₀ τ) {is : List I} (all : ∀ i, i ∈ is)
    (w : Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k t y) (h : Seen W i₀ τ (path t) z)
    (fwd : Forward B i₀ y z) :
    ∃ k', Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k' t z := by
  let mix : List I → I → V := fun l i => if i ∈ l then z i else y i
  have shown : ∀ l, Seen W i₀ τ (path t) (mix l) := fun l i => by
    by_cases c : i ∈ l
    · rw [show mix l i = z i from if_pos c]
      exact h i
    · rw [show mix l i = y i from if_neg c]
      exact w.ends i
  have go : ∀ l, ∃ k', Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k' t (mix l) := by
    intro l
    induction l with
    | nil => exact ⟨k, by rwa [show mix [] = y from funext fun i => if_neg (List.not_mem_nil _)]⟩
    | cons i l ih =>
      obtain ⟨k', w'⟩ := ih
      by_cases c : mix (i :: l) i = mix l i
      · refine ⟨k', ?_⟩
        rwa [show mix (i :: l) = mix l from funext fun j => by
          by_cases e : j = i
          · rw [e]
            exact c
          · simp only [mix, List.mem_cons, e, false_or]]
      · have rest : ∀ j, j ≠ i → mix (i :: l) j = mix l j := fun j e => by
          simp only [mix, List.mem_cons, e, false_or]
        have one : Ahead B i₀ (mix l) (mix (i :: l)) := by
          refine ⟨⟨i, c, rest⟩, fun ⟨old, new⟩ => ?_⟩
          by_cases e : i₀ = i
          · subst e
            have hl : i₀ ∉ l := fun hl => c (by
              rw [show mix l i₀ = z i₀ from if_pos hl]
              exact if_pos (List.mem_cons_self _ _))
            rw [show mix l i₀ = y i₀ from if_neg hl] at old
            rw [show mix (i₀ :: l) i₀ = z i₀ from if_pos (List.mem_cons_self _ _)] at new
            exact fwd ⟨old, new⟩
          · rw [rest i₀ e, old] at new
            exact names_differ tt (m := 0) (m' := 0) (by simpa using new.symm)
        by_cases e : read (mix (i :: l)) = read (mix l)
        · exact ⟨k', .still w' one (shown _) e⟩
        · exact ⟨k' + 1, .turn w' one (shown _) e⟩
  obtain ⟨k', w'⟩ := go is
  exact ⟨k', by rwa [show mix is = z from funext fun i => if_pos (all i)] at w'⟩

/-- A pose that is not exactly at the step allows every change of the record. -/
theorem forward_of (tt : Toothed W i₀ τ) {a : I ⊕ R → T} {y z : I → V} (h : Seen W i₀ τ a y)
    (h' : Seen W i₀ τ a z)
    (off : ∀ m : Int, z i₀ = B.name i₀ 0 → a (.inl i₀) ≠ mark (τ + B.turn * m)) :
    Forward B i₀ y z := by
  rintro ⟨e, e'⟩
  obtain ⟨v, hv, ev, sv⟩ := h i₀
  obtain ⟨w, hw, ew, sw⟩ := h' i₀
  obtain ⟨m, rfl⟩ := (B.name_same i₀ 1 v).1 (ev.trans e).symm
  obtain ⟨m', rfl⟩ := (B.name_same i₀ 0 w).1 (ew.trans e').symm
  have pos := B.space_pos i₀
  have clear := W.switch_clear i₀
  have grow := W.switch_grow i₀
  have three := tt.three
  have ⟨p, q⟩ := hv.both hw
  have p := apart (d := 2) pos (show (1 + B.places i₀ * m) * B.space i₀ <
    (0 + B.places i₀ * m') * B.space i₀ + 2 * B.space i₀ by omega)
  have q := apart (d := 2) pos (show (0 + B.places i₀ * m') * B.space i₀ <
    (1 + B.places i₀ * m) * B.space i₀ + 2 * B.space i₀ by omega)
  have same : m' = m := by
    have mul := fun c : 1 ≤ m' - m =>
      Int.mul_le_mul_of_nonneg_left c (by omega : 0 ≤ B.places i₀)
    have mul' := fun c : m' - m ≤ -1 =>
      Int.mul_le_mul_of_nonneg_left c (by omega : 0 ≤ B.places i₀)
    rw [Int.mul_sub] at mul mul'
    apply Classical.byContradiction
    intro ne
    rcases (by omega : 1 ≤ m' - m ∨ m' - m ≤ -1) with c | c
    · have := mul c
      omega
    · have := mul' c
      omega
  subst same
  exact off m' e' (antisymm ((sw rfl m').1 (by omega)) ((sv rfl m').2 (by omega)))

open Classical in
/-- **Every continuous motion that obeys the pawl has an observer.** He never has to write that the
ratcheted shaft went back over the step. Here the law of the pawl is used. -/
theorem observer_exists {path : T → I ⊕ R → T} {s : T} {x : I → V} (tt : Toothed W i₀ τ)
    {is : List I} (all : ∀ i, i ∈ is) (cont : ∀ j, Continuous fun t => path t j)
    (pawl : Pawl False B.turn τ (.inl i₀) path) {e : T} (se : le s e)
    (sx : Seen W i₀ τ (path s) x) :
    ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k e y := by
  refine never_changes
    (C := fun t => le s t → ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k t y)
    (s := s) (e := e) (fun t => ?_) (fun _ => ⟨0, x, .start sx⟩) se
  have pos := B.space_pos i₀
  have clear := W.switch_clear i₀
  have grow := W.switch_grow i₀
  have ⟨_, small⟩ := tt.small
  have low := tt.low
  have high := tt.high
  have three := tt.three
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun i =>
    firm_place (B.space_pos i) (W.switch_cover i) (path t (.inl i))
  have near := Around.all (fun i => ((cont (.inl i) t _).1 (hv i).1).and ((cont (.inl i) t _).2 (hv i).2)) is
  obtain ⟨l, r, hl, hr, q⟩ := near
  have close : ∀ {w i}, lt l w → lt w r →
      Within (W.switch_in i) (v i * B.space i) (path w (.inl i)) := fun {w i} a b =>
    ⟨le_of_lt (q w a b i (all i)).1, le_of_lt (q w a b i (all i)).2⟩
  -- The record with the ratcheted shaft at the place `n` and all others at their firm places.
  let note : Int → I → V := fun n i => if i = i₀ then B.name i₀ n else B.name i (v i)
  have note_at : ∀ n, note n i₀ = B.name i₀ n := fun n => if_pos rfl
  have seen : ∀ {w n}, lt l w → lt w r → Within (W.switch_in i₀) (n * B.space i₀) (path w (.inl i₀)) →
      Side B i₀ τ n (path w (.inl i₀)) → Seen W i₀ τ (path w) (note n) := by
    intro w n a b h h' i
    by_cases c : i = i₀
    · subst c
      exact ⟨n, h, (note_at n).symm, fun _ => h'⟩
    · exact ⟨v i, close a b, (if_neg c).symm, fun c' => absurd c' c⟩
  have cmp : ∀ {w} (_ : Int) {c : Int}, lt l w → lt w r → (v i₀ * B.space i₀ + W.switch_in i₀ ≤ c →
      le (path w (.inl i₀)) (mark c)) ∧ (c ≤ v i₀ * B.space i₀ - W.switch_in i₀ →
      le (mark c) (path w (.inl i₀))) := fun _ c a b =>
    ⟨fun h => le_trans (close a b).2 (mark_le h), fun h => le_trans (mark_le h) (close a b).1⟩
  have times : ∀ a b : Int, a ≤ b → a * B.space i₀ ≤ b * B.space i₀ := fun a b h =>
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt pos)
  have around_place : ∀ m : Int, B.turn * m = B.places i₀ * m * B.space i₀ := turn_mul B i₀
  have more : ∀ {m m' : Int}, m + 1 ≤ m' → B.places i₀ * m + 3 ≤ B.places i₀ * m' := fun {m m'} h => by
    have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ B.places i₀)
    rw [Int.mul_add] at this
    omega
  have move : ∀ p w, lt l p → lt w r →
      (le s p → ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k p y) →
      le s w → ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k w y := by
    intro p w lp wr h sw
    have go : ∀ {c k y}, lt l c → le c w → Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k c y →
        ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k w y := by
      intro c k y lc cw m
      have inside : ∀ {u}, le c u → le u w → lt l u ∧ lt u r := fun cu uw =>
        ⟨lt_of_lt_le lc cu, lt_of_le_lt uw wr⟩
      by_cases border : ∃ n : Int, v i₀ = B.places i₀ * n ∨ v i₀ = B.places i₀ * n + 1
      · obtain ⟨n, hn⟩ := border
        have en := around_place n
        have v0 : v i₀ * B.space i₀ = B.turn * n ∨ v i₀ * B.space i₀ = B.turn * n + B.space i₀ := by
          rcases hn with hn | hn
          · exact .inl (by rw [hn, en])
          · exact .inr (by rw [hn, en, Int.add_mul]; omega)
        -- Below the pass the shaft shows the place before it.
        have below : ∀ {u}, le c u → le u w → le (path u (.inl i₀)) (mark (τ + B.turn * n)) →
            Seen W i₀ τ (path u) (note (B.places i₀ * n)) := by
          intro u cu uw hu
          have ⟨a, b⟩ := inside cu uw
          refine seen a b ⟨(cmp n a b).2 (by rw [← en]; omega), le_trans hu (mark_le (by
            rw [← en]
            omega))⟩ fun m => ⟨fun h => ?_, fun h => ?_⟩
          · rcases (by omega : m = n ∨ m + 1 ≤ n ∨ n + 1 ≤ m) with rfl | d | d
            · exact hu
            · have := more d
              omega
            · have := times _ _ (more d)
              rw [Int.add_mul] at this
              refine (cmp n a b).1 ?_
              rw [around_place m]
              omega
          · have d : m + 1 ≤ n := by
              apply Classical.byContradiction
              intro d
              have := Int.mul_le_mul_of_nonneg_left (show n ≤ m by omega) (by omega : 0 ≤ B.places i₀)
              omega
            have := times _ _ (more d)
            rw [Int.add_mul] at this
            refine (cmp n a b).2 ?_
            rw [around_place m]
            omega
        -- Above the pass it shows the place after it.
        have above : ∀ {u}, le c u → le u w → le (mark (τ + B.turn * n)) (path u (.inl i₀)) →
            Seen W i₀ τ (path u) (note (B.places i₀ * n + 1)) := by
          intro u cu uw hu
          have ⟨a, b⟩ := inside cu uw
          have e1 : (B.places i₀ * n + 1) * B.space i₀ = B.turn * n + B.space i₀ := by
            rw [Int.add_mul, ← en]
            omega
          refine seen a b ⟨le_trans (mark_le (by rw [e1]; omega)) hu, (cmp n a b).1 (by
            rw [e1]
            omega)⟩ fun m => ⟨fun h => ?_, fun h => ?_⟩
          · have d : n + 1 ≤ m := by
              apply Classical.byContradiction
              intro d
              have := Int.mul_le_mul_of_nonneg_left (show m ≤ n by omega) (by omega : 0 ≤ B.places i₀)
              omega
            have := times _ _ (more d)
            rw [Int.add_mul] at this
            refine (cmp n a b).1 ?_
            rw [around_place m]
            omega
          · rcases (by omega : m = n ∨ m + 1 ≤ n ∨ n + 1 ≤ m) with rfl | d | d
            · exact hu
            · have := times _ _ (more d)
              rw [Int.add_mul] at this
              refine (cmp n a b).2 ?_
              rw [around_place m]
              omega
            · have := more d
              omega
        by_cases hc : le (mark (τ + B.turn * n)) (path c (.inl i₀))
        · have all_above : ∀ u, le c u → le (mark (τ + B.turn * n)) (path u (.inl i₀)) := fun u cu =>
            pawl n c u (.inl cu) hc
          have here := above (le_self c) cw hc
          obtain ⟨k', m'⟩ := rewrite_record tt all m here (forward_of tt m.ends here fun _ e => by
            rw [note_at] at e
            exact absurd e.symm (by simpa using names_differ tt (m := 0) (m' := n)))
          exact ⟨k', _, .wait m' cw fun u a b => above a b (all_above u a)⟩
        · have hc' := (total (path c (.inl i₀)) (mark (τ + B.turn * n))).resolve_right hc
          have here := below (le_self c) cw hc'
          obtain ⟨k', m'⟩ := rewrite_record tt all m here (forward_of tt m.ends here fun m₁ _ e => by
            -- The shaft is near the pass `n`, so it is not at another pass.
            have i0 := (close (i := i₀) (inside (le_self c) cw).1 (inside (le_self c) cw).2)
            rw [e, within_mark] at i0
            rcases (by omega : m₁ = n ∨ m₁ + 1 ≤ n ∨ n + 1 ≤ m₁) with rfl | d | d
            · exact hc (by rw [e]; exact le_self _)
            · have := times _ _ (more d)
              rw [Int.add_mul, ← around_place, ← around_place] at this
              omega
            · have := times _ _ (more d)
              rw [Int.add_mul, ← around_place, ← around_place] at this
              omega)
          by_cases hw : le (mark (τ + B.turn * n)) (path w (.inl i₀))
          · obtain ⟨d, cd, dw, _, before, after⟩ := first_pass (cont (.inl i₀))
              (fun t t' h => pawl n t t' (.inl h)) hc hw
            have m'' := m'.wait cd fun u a b => below a (le_trans b dw) (before u b)
            have there := above cd dw (after d (le_self _))
            obtain ⟨k'', m₃⟩ := rewrite_record tt all m'' there fun ⟨old, _⟩ => by
              rw [note_at] at old
              exact names_differ tt (m' := 0) (by simpa using old)
            exact ⟨k'', _, m₃.wait dw fun u a b => above (le_trans cd a) b (after u a)⟩
          · refine ⟨k', _, m'.wait cw fun u a b => below a b ((total _ _).resolve_right fun h => hw ?_)⟩
            exact pawl n u w (.inl b) h
      · -- No pass is near, and the shaft keeps its place.
        have far : ∀ {u}, le c u → le u w → Seen W i₀ τ (path u) (note (v i₀)) := by
          intro u cu uw
          have ⟨a, b⟩ := inside cu uw
          refine seen a b (close a b) fun m => ⟨fun h => ?_, fun h => ?_⟩
          · have h1 : v i₀ ≠ B.places i₀ * m := fun c => border ⟨m, .inl c⟩
            have := times (v i₀ + 1) (B.places i₀ * m) (by omega)
            rw [Int.add_mul] at this
            refine (cmp m a b).1 ?_
            rw [around_place m]
            omega
          · have h1 : v i₀ ≠ B.places i₀ * m + 1 := fun c => border ⟨m, .inr c⟩
            have := times (B.places i₀ * m + 2) (v i₀) (by omega)
            rw [Int.add_mul] at this
            refine (cmp m a b).2 ?_
            rw [around_place m]
            omega
        have here := far (le_self c) cw
        obtain ⟨k', m'⟩ := rewrite_record tt all m here fun ⟨_, e⟩ => by
          rw [note_at] at e
          obtain ⟨n, hn⟩ := (B.name_same i₀ 0 (v i₀)).1 e.symm
          exact border ⟨n, .inl (by omega)⟩
        exact ⟨k', _, .wait m' cw fun u a b => far a b⟩
    rcases total p w with c | c
    · rcases total s p with d | d
      · obtain ⟨k, y, m⟩ := h d
        exact go lp c m
      · exact go (lt_of_lt_le lp d) sw (.start sx)
    · obtain ⟨k, y, m⟩ := h (le_trans sw c)
      exact m.cut w sw c
  exact ⟨l, r, hl, hr, fun w a b => ⟨move w t a hr, move t w hl b⟩⟩

end ratchet

/-- The ratcheted shaft does not stand exactly at the step. -/
def Off [Line T] (B : Box I R V) (i₀ : I) (τ : Int) (a : I ⊕ R → T) : Prop :=
  ∀ m : Int, a (.inl i₀) ≠ mark (τ + B.turn * m)

/-- The same for solid parts. -/
theorem solids_iff_play [Continuum T] {B : Box I R V} {W : Widths B} {read : (I → V) → P} {i₀ : I}
    {τ : Int} (tt : Toothed W i₀ τ) {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) (Q : Shapes B W T)
    {a b : I ⊕ R → T} {x y : I → V} {k : Nat} (fa : Q.Fits a) (sa : Seen W i₀ τ a x)
    (oa : Off B i₀ τ a) (fb : Q.Fits b) (sb : Seen W i₀ τ b y) (ob : Off B i₀ τ b) :
    Motion B.turn τ (.inl i₀) Q.Fits (Seen W i₀ τ) (Ahead B i₀) read a x k b y ↔
      Play B i₀ read x k y := by
  have e : Q.Fits = Q.contacts.Fits := funext fun a => propext (Q.fits_iff a)
  rw [e] at fa fb ⊢
  exact motion_iff_play tt all Q.contacts fa sa oa fb sb ob

/-! ### The machine of OneRatchet.lean as crossed shafts

The ratchet has the three places 0, 1, 2 and steps back freely over all borders but the one between
0 and 1. So one tooth is enough. -/

section joint

open OneRatchet (Choice Meets Steps Ratchet)

variable {K : Type}

theorem rest_three (v : Int) : ((v % 3).toNat : Int) = v % 3 := Int.toNat_of_nonneg (by omega)

/-- The stop of the ratcheted shaft at place `v`. -/
def stop (v : Int) : Fin 3 := ⟨(v % 3).toNat, by have := rest_three v; omega⟩

theorem stop_same {v w : Int} : stop v = stop w ↔ v % 3 = w % 3 := by
  have a := rest_three v
  have b := rest_three w
  unfold stop
  rw [Fin.mk.injEq]
  omega

theorem stop_val (e : Fin 3) : stop (e.val : Int) = e := by
  apply Fin.ext
  have := e.isLt
  have := rest_three e.val
  show ((e.val : Int) % 3).toNat = e.val
  omega

theorem stop_next (v : Int) : OneRatchet.turn (stop v) = stop (v + 1) := by
  apply Fin.ext
  have a := rest_three v
  have b := rest_three (v + 1)
  show (if (v % 3).toNat + 1 < 3 then (v % 3).toNat + 1 else 0) = ((v + 1) % 3).toNat
  split <;> omega

/-- The wish of a rule shaft for a choice. Switch `none` is the ratcheted shaft. -/
def wishOf : Choice (Fin 3) K → Option K × (Fin 3 ⊕ Bool → Prop)
  | .inl A => (none, fun v => ∃ e, v = .inl e ∧ A e = true)
  | .inr l => (some l.1, fun v => v = .inr l.2)

/-- What the joint asks of a list of rules. -/
structure Neat (F : List (List (Choice (Fin 3) K))) : Prop where
  filled : ∀ c, c ∈ F → c ≠ []
  short : ∀ c, c ∈ F → c.length ≤ 3
  single : ∀ c, c ∈ F → OneRatchet.Single c

/-- **The plan.** There is one ratcheted shaft with three places, a shaft with two places for every
piece, and a shaft for every rule. Angles are degrees. -/
def box (F : List (List (Choice (Fin 3) K))) (neat : Neat F) :
    Box (Option K) (Fin F.length) (Fin 3 ⊕ Bool) where
  turn := 360
  places := fun i => match i with | none => 3 | some _ => 2
  space := fun i => match i with | none => 120 | some _ => 180
  third := 120
  space_pos := fun i => match i with
    | none => show (0 : Int) < 120 by omega
    | some _ => show (0 : Int) < 180 by omega
  third_pos := by omega
  round := fun i => by cases i <;> rfl
  thirds := rfl
  name := fun i v => match i with | none => .inl (stop v) | some _ => .inr (decide (v % 2 = 1))
  name_same := fun i v w => by
    cases i with
    | none =>
      show (.inl (stop v) : Fin 3 ⊕ Bool) = .inl (stop w) ↔ ∃ m : Int, w = v + 3 * m
      rw [Sum.inl.injEq, stop_same]
      exact ⟨fun h => ⟨(w - v) / 3, by omega⟩, fun ⟨m, h⟩ => by omega⟩
    | some i =>
      show (.inr (decide (v % 2 = 1)) : Fin 3 ⊕ Bool) = .inr (decide (w % 2 = 1)) ↔
        ∃ m : Int, w = v + 2 * m
      rw [Sum.inr.injEq, decide_eq_decide]
      exact ⟨fun h => ⟨(w - v) / 2, by omega⟩, fun ⟨m, h⟩ => by omega⟩
  rule := fun r => (F.get r).map wishOf
  filled := fun r e => neat.filled _ (List.get_mem F r.1 r.2) (List.map_eq_nil.1 e)
  short := fun r => by
    rw [List.length_map]
    exact neat.short _ (List.get_mem F r.1 r.2)
  single := fun r l l' h h' e => by
    have s := neat.single _ (List.get_mem F r.1 r.2)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h'
    cases c with
    | inl A =>
      cases c' with
      | inl A' => rw [s.1 A A' hc hc']
      | inr l' => simp [wishOf] at e
    | inr l =>
      cases c' with
      | inl A' => simp [wishOf] at e
      | inr l' =>
        obtain ⟨i, v⟩ := l
        obtain ⟨j, w⟩ := l'
        simp only [wishOf, Option.some.injEq] at e
        subst e
        rw [s.2 i v w hc hc']

/-- The widths of its fans, in degrees. Rule shafts and the ratcheted shaft have the widths for three
places, and all other shafts the widths for two places of CrossedShafts.lean. -/
def widths (F : List (List (Choice (Fin 3) K))) (neat : Neat F) : Widths (box F neat) where
  rule_in := 85
  rule_out := 93
  switch_in := fun i => match i with | none => 85 | some _ => 130
  switch_out := fun i => match i with | none => 93 | some _ => 138
  rule_cover := show (120 : Int) ≤ 2 * 85 by omega
  rule_grow := by omega
  rule_clear := show (93 : Int) < 120 by omega
  switch_cover := fun i => match i with
    | none => show (120 : Int) < 2 * 85 by omega
    | some _ => show (180 : Int) < 2 * 130 by omega
  switch_grow := fun i => match i with
    | none => show (85 : Int) ≤ 93 by omega
    | some _ => show (130 : Int) ≤ 138 by omega
  switch_clear := fun i => match i with
    | none => show (93 : Int) < 120 by omega
    | some _ => show (138 : Int) < 180 by omega

/-- The step passes the pawl at 60 degrees, halfway between place 0 and place 1. -/
theorem toothed (F : List (List (Choice (Fin 3) K))) (neat : Neat F) :
    Toothed (widths F neat) none 60 :=
  ⟨show (3 : Int) ≤ 3 by omega, show (120 : Int) - 85 ≤ 60 by omega, show (60 : Int) ≤ 85 by omega⟩

/-- The setting of all shafts for a state of the machine. -/
def setting (s : Fin 3 × (K → Bool)) : Option K → Fin 3 ⊕ Bool
  | none => .inl s.1
  | some i => .inr (s.2 i)

/-- The state of the machine for a setting. -/
def state (x : Option K → Fin 3 ⊕ Bool) : Fin 3 × (K → Bool) :=
  (match x none with | .inl e => e | .inr _ => 0,
   fun i => match x (some i) with | .inl _ => false | .inr b => b)

theorem state_setting (s : Fin 3 × (K → Bool)) : state (setting s) = s := rfl

/-- The ratchet steps back freely over all borders but the first. -/
def Free (j : Fin 3) : Prop := j ≠ 0

variable {F : List (List (Choice (Fin 3) K))} {neat : Neat F}

/-- Every setting that a pose shows comes from a state. -/
theorem setting_state [Continuum T] {a : Option K ⊕ Fin F.length → T} {x : Option K → Fin 3 ⊕ Bool}
    (h : Seen (widths F neat) none 60 a x) : setting (state x) = x := by
  funext i
  obtain ⟨v, _, e, _⟩ := h i
  cases i with
  | none =>
    have e : .inl (stop v) = x none := e
    show Sum.inl (match x none with | .inl e => e | .inr _ => 0) = x none
    rw [← e]
  | some i =>
    have e : .inr (decide (v % 2 = 1)) = x (some i) := e
    show Sum.inr (match x (some i) with | .inl _ => false | .inr b => b) = x (some i)
    rw [← e]

theorem legal_iff {s : Fin 3 × (K → Bool)} : (box F neat).Legal (setting s) ↔ Meets F s.1 s.2 := by
  have met : ∀ l : Choice (Fin 3) K, (wishOf l).2 (setting s (wishOf l).1) ↔ l.Met s.1 s.2 := by
    intro l
    cases l with
    | inl A =>
      show (∃ e, (.inl s.1 : Fin 3 ⊕ Bool) = .inl e ∧ A e = true) ↔ A s.1 = true
      exact ⟨fun ⟨e, h, h'⟩ => by rwa [Sum.inl.inj h], fun h => ⟨_, rfl, h⟩⟩
    | inr l =>
      show (.inr (s.2 l.1) : Fin 3 ⊕ Bool) = .inr l.2 ↔ s.2 l.1 = l.2
      rw [Sum.inr.injEq]
  constructor
  · intro h c hc
    obtain ⟨r, rfl⟩ := List.get_of_mem hc
    obtain ⟨_, hl, e⟩ := h r
    obtain ⟨l, hm, rfl⟩ := List.mem_map.1 hl
    exact ⟨l, hm, (met l).1 e⟩
  · intro h r
    obtain ⟨l, hm, e⟩ := h _ (List.get_mem F r.1 r.2)
    exact ⟨_, List.mem_map.2 ⟨l, hm, rfl⟩, (met l).2 e⟩

/-- A move of the box is a step of the machine. -/
theorem move_iff {s t : Fin 3 × (K → Bool)} :
    (box F neat).Near (setting s) (setting t) ∧ Forward (box F neat) none (setting s) (setting t) ↔
      (t.1 = s.1 ∧ OneRatchet.OneMove s.2 t.2) ∨ (Ratchet Free s.1 t.1 ∧ t.2 = s.2) := by
  constructor
  · rintro ⟨⟨i, v, ev, next, ne, same⟩, fwd⟩
    cases i with
    | none =>
      refine .inr ⟨?_, funext fun i => Sum.inr.inj (same (some i) (by simp))⟩
      have ev : s.1 = stop v := Sum.inl.inj ev
      rcases next with h | h
      · have h : t.1 = stop (v + 1) := Sum.inl.inj h
        exact .inl (by rw [h, ev, stop_next])
      · have h : t.1 = stop (v - 1) := Sum.inl.inj h
        have e : s.1 = OneRatchet.turn t.1 := by rw [h, ev, stop_next, Int.sub_add_cancel]
        refine .inr ⟨e, fun z => fwd ⟨?_, ?_⟩⟩
        · show (.inl s.1 : Fin 3 ⊕ Bool) = .inl (stop 1)
          rw [e, z]
          rfl
        · show (.inl t.1 : Fin 3 ⊕ Bool) = .inl (stop 0)
          rw [z]
          rfl
    | some i =>
      refine .inl ⟨Sum.inl.inj (same none (by simp)), i, fun c => ne (congrArg Sum.inr c),
        fun j h => Sum.inr.inj (same (some j) (by simpa using h))⟩
  · rintro (⟨e, i, ne, same⟩ | ⟨go, e⟩)
    · refine ⟨⟨some i, if s.2 i then 1 else 0, ?_, .inl ?_, fun c => ne (Sum.inr.inj c), ?_⟩, ?_⟩
      · show (.inr (s.2 i) : Fin 3 ⊕ Bool) = .inr _
        cases s.2 i <;> rfl
      · show (.inr (t.2 i) : Fin 3 ⊕ Bool) = .inr _
        cases h : s.2 i <;> cases h' : t.2 i <;> first | rfl | exact absurd (h'.trans h.symm) ne
      · intro j h
        cases j with
        | none => exact congrArg Sum.inl e
        | some j => exact congrArg Sum.inr (same j fun c => h (by rw [c]))
      · rintro ⟨a, b⟩
        have a : s.1 = 1 := Sum.inl.inj a
        have b : t.1 = 0 := Sum.inl.inj b
        rw [e, a] at b
        exact absurd b (by decide)
    · have others : ∀ j, j ≠ none → setting t j = setting s j := by
        intro j h
        cases j with
        | none => exact absurd rfl h
        | some j => exact congrArg (fun f : K → Bool => (.inr (f j) : Fin 3 ⊕ Bool)) e
      have moves : ∀ j : Fin 3, OneRatchet.turn j ≠ j := by decide
      rcases go with go | ⟨go, free⟩
      · refine ⟨⟨none, s.1.val, ?_, .inl ?_, fun c => ?_, others⟩, ?_⟩
        · exact congrArg Sum.inl (stop_val _).symm
        · show (.inl t.1 : Fin 3 ⊕ Bool) = .inl (stop _)
          rw [go, ← stop_next, stop_val]
        · have c : t.1 = s.1 := Sum.inl.inj c
          exact moves _ (go.symm.trans c)
        · rintro ⟨a, b⟩
          have a : s.1 = 1 := Sum.inl.inj a
          have b : t.1 = 0 := Sum.inl.inj b
          rw [go, a] at b
          exact absurd b (by decide)
      · refine ⟨⟨none, t.1.val + 1, ?_, .inr ?_, fun c => ?_, others⟩, ?_⟩
        · show (.inl s.1 : Fin 3 ⊕ Bool) = .inl (stop _)
          rw [go, ← stop_next, stop_val]
        · show (.inl t.1 : Fin 3 ⊕ Bool) = .inl (stop _)
          rw [Int.add_sub_cancel, stop_val]
        · have c : t.1 = s.1 := Sum.inl.inj c
          exact moves _ (go.symm.trans c.symm)
        · rintro ⟨_, b⟩
          exact free (Sum.inl.inj b)

/-- The plays of the box are the plays of the machine. -/
theorem play_iff {rd : Fin 3 × (K → Bool) → P} {s t : Fin 3 × (K → Bool)} {k : Nat}
    (ok : Meets F s.1 s.2) :
    Play (box F neat) none (fun x => rd (state x)) (setting s) k (setting t) ↔
      OneRatchet.Watch (Steps (Ratchet Free) (Meets F)) (fun s => some (rd s)) s (rd s) k t (rd t) := by
  constructor
  · have go : ∀ {y}, Play (box F neat) none (fun x => rd (state x)) (setting s) k y →
        ∃ t, y = setting t ∧ Meets F t.1 t.2 ∧
        OneRatchet.Watch (Steps (Ratchet Free) (Meets F)) (fun s => some (rd s)) s (rd s) k t (rd t) := by
      have shape : ∀ {t : Fin 3 × (K → Bool)} {z}, (box F neat).Near (setting t) z →
          ∃ u, z = setting u := by
        rintro t z ⟨i, v, _, next, _, same⟩
        refine ⟨state z, funext fun j => ?_⟩
        by_cases h : j = i
        · subst h
          cases j with
          | none =>
            show z none = .inl (match z none with | .inl e => e | .inr _ => 0)
            rcases next with h | h <;> rw [h] <;> rfl
          | some j =>
            show z (some j) = .inr (match z (some j) with | .inl _ => false | .inr b => b)
            rcases next with h | h <;> rw [h] <;> rfl
        · have h := same j h
          cases j with
          | none =>
            show z none = .inl (match z none with | .inl e => e | .inr _ => 0)
            rw [h]
            rfl
          | some j =>
            show z (some j) = .inr (match z (some j) with | .inl _ => false | .inr b => b)
            rw [h]
            rfl
      intro y w
      induction w with
      | stay _ => exact ⟨s, rfl, ok, .stay⟩
      | still _ n f h e ih =>
        obtain ⟨t, rfl, lt, w⟩ := ih
        obtain ⟨u, rfl⟩ := shape n
        have e : rd u = rd t := e
        have lu := legal_iff.1 h
        have := OneRatchet.Watch.still w ⟨lt, lu, move_iff.1 ⟨n, f⟩⟩ (.inr (congrArg some e))
        exact ⟨u, rfl, lu, by rwa [e]⟩
      | turn _ n f h e ih =>
        obtain ⟨t, rfl, lt, w⟩ := ih
        obtain ⟨u, rfl⟩ := shape n
        have lu := legal_iff.1 h
        exact ⟨u, rfl, lu, .turn w ⟨lt, lu, move_iff.1 ⟨n, f⟩⟩ rfl e⟩
    intro w
    obtain ⟨t', e, _, w⟩ := go w
    obtain rfl : t = t' := congrArg state e
    exact w
  · have go : ∀ {t q}, OneRatchet.Watch (Steps (Ratchet Free) (Meets F)) (fun s => some (rd s)) s
        (rd s) k t q → q = rd t ∧
        Play (box F neat) none (fun x => rd (state x)) (setting s) k (setting t) := by
      intro t q w
      induction w with
      | stay => exact ⟨rfl, .stay (legal_iff.2 ok)⟩
      | still _ h e ih =>
        obtain ⟨rfl, w⟩ := ih
        have e : rd _ = rd _ := Option.some.inj (e.resolve_left (by simp))
        have m := move_iff (neat := neat).2 h.2.2
        exact ⟨e.symm, .still w m.1 m.2 (legal_iff.2 h.2.1) e⟩
      | turn _ h e ne ih =>
        obtain ⟨rfl, w⟩ := ih
        have e := Option.some.inj e
        subst e
        have m := move_iff (neat := neat).2 h.2.2
        exact ⟨rfl, .turn w m.1 m.2 (legal_iff.2 h.2.1) ne⟩
    exact fun w => (go w).2

/-- Every legal state is shown by a pose that fits. -/
theorem state_shown [Continuum T] (Q : Shapes (box F neat) (widths F neat) T)
    {s : Fin 3 × (K → Bool)} (ok : Meets F s.1 s.2) :
    ∃ a, Q.Fits a ∧ Off (box F neat) none 60 a ∧ Seen (widths F neat) none 60 a (setting s) := by
  let g : Option K → Int := fun i => match i with | none => s.1.val | some i => if s.2 i then 1 else 0
  have name : ∀ i, (box F neat).name i (g i) = setting s i := fun i => by
    cases i with
    | none => exact congrArg Sum.inl (stop_val _)
    | some i =>
      show (.inr (decide ((if s.2 i then (1 : Int) else 0) % 2 = 1)) : Fin 3 ⊕ Bool) = .inr (s.2 i)
      cases s.2 i <;> rfl
  have each : ∀ r, ∃ μ : Int, ∃ l, wish ((box F neat).rule r) μ = some l ∧
      l.2 ((box F neat).name l.1 (g l.1)) := fun r => by
    obtain ⟨l, hl, e⟩ := legal_iff (neat := neat).2 ok r
    obtain ⟨μ, hμ⟩ := wish_all ((box F neat).short r) hl
    exact ⟨μ, l, hμ, by rwa [name]⟩
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice each
  have good : Good (box F neat) g κ := hκ
  refine ⟨rest (box F neat) g κ, (Q.fits_iff _).2 (rest_fits (C := Q.contacts) good), fun m c => ?_,
    seen_rest (toothed F neat) name⟩
  have c : (mark ((s.1.val : Int) * 120) : T) = mark (60 + 360 * m) := c
  have a := mark_iff.1 (c ▸ le_self _ : le (mark ((s.1.val : Int) * 120) : T) (mark (60 + 360 * m)))
  have b := mark_iff.1 (c ▸ le_self _ : le (mark (60 + 360 * m) : T) (mark ((s.1.val : Int) * 120)))
  omega

/-- The plan asks for nothing impossible. This is only a test of the definition, with the flat needles
of CrossedShafts.lean in place of fans. -/
theorem plan_possible [Continuum T] [OneRatchet.Listed K] :
    Nonempty (Shapes (box F neat) (widths F neat) T) := by
  have : UniversalPuzzle.Listed (Option K) := ⟨none :: (OneRatchet.Listed.all : List K).map some,
    fun i => by
      cases i with
      | none => exact List.mem_cons_self _ _
      | some i =>
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, OneRatchet.Listed.complete i, rfl⟩)⟩
  obtain ⟨row, hr⟩ := numbered (K := Option K)
  exact ⟨needles _ _ row (fun r => (r.1 : Int)) hr fun r s e => Fin.ext (Int.ofNat_inj.1 e)⟩

end joint

/-! ### Every finite puzzle -/

open OneRatchet (Piece) in
/-- No rule of the machine is empty. -/
theorem rules_neat {n g : Nat} (C : OneRatchet.Circuit (Fin n ⊕ Fin n) g)
    (z : Fin 3 → OneRatchet.Zone) : Neat (OneRatchet.rules C z) := by
  refine ⟨fun c hc => ?_, OneRatchet.rules_small C z, OneRatchet.rules_single C z⟩
  simp only [OneRatchet.rules, OneRatchet.bitRules, OneRatchet.gateRules, List.mem_append,
    List.mem_bind, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (h | h | h) | ⟨i, _, h | h | h | h | h | h⟩ | ⟨k, _, h | h | h⟩ <;> subst h <;>
    exact List.cons_ne_nil _ _

/-- **The box is the puzzle `Z`.** `Is` lists what we ask of a box of solid shafts in which the shaft
`j₀` is ratcheted. Every position is shown by a pose that fits. Between any two poses that fit there
is a continuous motion that obeys the pawl and in which the picture changes exactly `k` times exactly
when the puzzle has a solution with exactly `k` moves. Every pose shows something, and every motion
that obeys the pawl has an observer. Here and above the ratcheted shaft does not start or end exactly at the step. -/
structure Is [Continuum T] {B : Box I R V} (W : Widths B) (i₀ : I) (τ : Int) (Q : Shapes B W T)
    (read : (I → V) → P) (Z : OneRatchet.Puzzle P) : Prop where
  shows : ∀ p, ∃ a x, Q.Fits a ∧ Off B i₀ τ a ∧ Seen W i₀ τ a x ∧ read x = p
  same : ∀ k a x b y, Q.Fits a → Off B i₀ τ a → Seen W i₀ τ a x → Q.Fits b → Off B i₀ τ b →
    Seen W i₀ τ b y → (Motion B.turn τ (.inl i₀) Q.Fits (Seen W i₀ τ) (Ahead B i₀) read a x k b y ↔
      Z.Route (read x) k (read y))
  seen : ∀ a : I ⊕ R → T, ∃ x, Seen W i₀ τ a x
  observed : ∀ (path : T → I ⊕ R → T) (s e : T) (x : I → V), (∀ j, Continuous fun t => path t j) →
    Pawl False B.turn τ (.inl i₀) path → le s e → Seen W i₀ τ (path s) x →
    ∃ k y, Watch (Seen W i₀ τ) (Ahead B i₀) read path s x k e y

open OneRatchet (Piece) in
/-- **Shafts that only turn, one of them with a pawl, play every finite puzzle.** Moves may be
one-way, and a move may change many parts at once. For every finite puzzle `Z` there are numbers `n`
and `g`, a list `F` of rules and a picture for every setting, so that every solid box with the plan
of these rules is the puzzle. The box has one ratcheted shaft, `4 n + 2 g + 2` shafts for the pieces
and `6 n + 3 g + 3` shafts for the rules. The pawl falls once in every turn of the ratcheted shaft,
60 degrees after place 0. -/
theorem every_puzzle (T : Type) [Continuum T] (P : Type) [OneRatchet.Listed P] (p0 : P)
    (Z : OneRatchet.Puzzle P) :
    ∃ (n g : Nat) (F : List (List (OneRatchet.Choice (Fin 3) (Piece n g)))) (neat : Neat F)
      (read : (Option (Piece n g) → Fin 3 ⊕ Bool) → P),
      F.length = 6 * n + 3 * g + 3 ∧ OneRatchet.size (Piece n g) = 4 * n + 2 * g + 2 ∧
      ∀ Q : Shapes (box F neat) (widths F neat) T, Is (widths F neat) none 60 Q read Z := by
  obtain ⟨n, g, C, name, tells, shows⟩ := OneRatchet.every_circuit p0 Z
  have no : ¬ OneRatchet.Ratchet Free (1 : Fin 3) 0 := by
    rintro (h | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact h rfl
  obtain ⟨rd, is⟩ := OneRatchet.one_step_plays (Go := OneRatchet.Ratchet Free) (d := 0) (e := 1)
    (OneRatchet.round_path id fun _ => .inl rfl) (.inl rfl) no tells shows
  have neat := rules_neat C fun i : Fin 3 => if i = 0 then .a else if i = 1 then .b else .c
  generalize hF : OneRatchet.rules C (fun i : Fin 3 => if i = 0 then .a else if i = 1 then .b else .c)
    = F at is neat
  refine ⟨n, g, F, neat, fun x => rd (state x).1 (state x).2, by rw [← hF, OneRatchet.rules_length],
    OneRatchet.pieces_count, fun Q => ⟨fun p => ?_, fun k a x b y fa oa sa fb ob sb => ?_,
    always_seen (toothed F neat), fun path s e x cont pawl se sx => ?_⟩⟩
  · obtain ⟨s, ok, e⟩ := is.shows p
    obtain ⟨a, fa, oa, sa⟩ := state_shown Q ok
    exact ⟨a, setting s, fa, oa, sa, e⟩
  · let all : List (Option (Piece n g) ⊕ Fin F.length) :=
      (none :: (OneRatchet.Listed.all : List (Piece n g)).map some).map .inl ++
        (OneRatchet.fins F.length).map .inr
    have complete : ∀ j, j ∈ all := fun j => by
      refine List.mem_append.2 ?_
      cases j with
      | inl i =>
        refine .inl (List.mem_map.2 ⟨i, ?_, rfl⟩)
        cases i with
        | none => exact List.mem_cons_self _ _
        | some i =>
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, OneRatchet.Listed.complete i, rfl⟩)
      | inr r => exact .inr (List.mem_map.2 ⟨r, OneRatchet.fins_complete _ r, rfl⟩)
    have legal : ∀ {c x}, Q.Fits c → Seen (widths F neat) none 60 c x →
        OneRatchet.Meets F (state x).1 (state x).2 := fun {c x} fc sc => by
      refine legal_iff (neat := neat).1 ?_
      rw [setting_state sc]
      exact shown_legal (fun i r h => (Q.fits_iff c).1 fc i r (Q.contacts.inner h.1 h.2)) sc.shows
    have h := play_iff (neat := neat) (rd := fun s => rd s.1 s.2) (s := state x) (t := state y)
      (k := k) (legal fa sa)
    rw [setting_state sa, setting_state sb] at h
    rw [solids_iff_play (toothed F neat) complete Q fa sa oa fb sb ob, h]
    exact is.same _ _ _ _ _ ⟨legal fa sa, rfl⟩ ⟨legal fb sb, rfl⟩
  · exact observer_exists (is := none :: (OneRatchet.Listed.all : List (Piece n g)).map some)
      (toothed F neat) (fun i => by
        cases i with
        | none => exact List.mem_cons_self _ _
        | some i =>
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, OneRatchet.Listed.complete i, rfl⟩))
      cont pawl se sx

/-- The same for real angles and real time, in degrees. -/
theorem real_puzzle (P : Type) [OneRatchet.Listed P] (p0 : P) (Z : OneRatchet.Puzzle P) :
    ∃ (n g : Nat) (F : List (List (OneRatchet.Choice (Fin 3) (OneRatchet.Piece n g))))
      (neat : Neat F) (read : (Option (OneRatchet.Piece n g) → Fin 3 ⊕ Bool) → P),
      F.length = 6 * n + 3 * g + 3 ∧ OneRatchet.size (OneRatchet.Piece n g) = 4 * n + 2 * g + 2 ∧
      ∀ Q : Shapes (box F neat) (widths F neat) GridMotion.Real,
        Is (widths F neat) none 60 Q read Z :=
  every_puzzle GridMotion.Real P p0 Z

end RatchetShafts

#print axioms RatchetShafts.motion_iff_play
#print axioms RatchetShafts.observer_exists
#print axioms RatchetShafts.always_seen
#print axioms RatchetShafts.solids_iff_play
#print axioms RatchetShafts.plan_possible
#print axioms RatchetShafts.every_puzzle
#print axioms RatchetShafts.real_puzzle
