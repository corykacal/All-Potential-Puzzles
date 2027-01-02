-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxReadings
import Lean.Elab.Tactic

/-!
Five labelled openings on any number of integer sliders with integer prices.
If two such boxes charge the same for every completed play of at most five
crossings and differ on some play, then one of them has at least six sliders
and the other at least four.

Each certificate below is a combination of word prices. On one slider and one
threshold it equals a positive constant when the threshold shows one of the
listed patterns and zero otherwise. Every word in it except 0 1 2 3 4 1 0 has
at most five letters. So the late difference forces the listed patterns. Two
patterns from different certificates never lie on the same slider.

See research/spaces/delayed_sliders.md. The matching pair is in DelayedPair.lean.
-/

namespace SixSliders
open BoxReadings BoxReadings.Reading

abbrev Label := Fin 5

/-- Closes a true Boolean equation e = true by Eq.refl true. The kernel
    alone evaluates e. No axiom is added. -/
elab "kernel_eval" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``true))

instance decWalk : (a : Label) → (w : List Label) → Decidable (walk a w)
  | _, [] => .isTrue trivial
  | a, b :: w => @instDecidableAnd (a ≠ b) (walk b w) _ (decWalk b w)

instance decReduced : (w : List Label) → Decidable (reduced w)
  | [] => .isTrue trivial
  | a :: w => decWalk a w

/-- A linear combination of the values of f on words. -/
def comb : List (Int × List Label) → (List Label → Nat) → Int
  | [], _ => 0
  | (c, w) :: cs, f => c * (f w : Int) + comb cs f

structure Cert where
  pats : List (List Reading)
  scale : Nat
  rest : List (Int × List Label)

/-- The only long word used. -/
def late : List Label := [0,1,2,3,4,1,0]

def pairCerts : List Cert := [
  ⟨[[H,N,N,L,L], [L,N,N,H,H]], 2,
    [(-1,[0,4,1]), (-1,[1,2,3]), (1,[0,1,2,3,0]), (1,[0,1,4,1,4]), (1,[0,1,4,3,2]),
     (-2,[0,2,1,0,4]), (1,[0,2,1,3,0]), (1,[0,2,1,4,0]), (-1,[0,3,2,1,3]), (-1,[0,4,1,2,3]),
     (1,[0,4,1,3,2]), (1,[0,4,2,1,0]), (-1,[1,2,1,3,0]), (2,[1,2,3,4,1]), (-1,[1,4,1,3,2]),
     (1,[3,1,2,1,3]), (-1,[3,1,2,4,0]), (2,[3,2,1,0,4]), (-1,[4,1,4,3,2])]⟩,
  ⟨[[H,N,L,N,L], [L,N,H,N,H]], 2,
    [(-1,[0,4,1]), (-1,[1,2,0]), (1,[0,1,2,1,2]), (1,[0,1,2,3,0]), (1,[0,1,4,1,4]),
     (1,[0,2,1,3,0]), (-1,[0,3,1,0,4]), (1,[0,3,1,4,0]), (1,[0,3,4,1,0]), (2,[1,2,3,4,1]),
     (-1,[1,4,1,3,2]), (-1,[2,0,1,3,0]), (-1,[2,1,2,3,0]), (1,[2,3,1,0,4]), (-1,[4,1,4,3,0]),
     (1,[4,3,1,0,2]), (-1,[4,3,1,2,1])]⟩,
  ⟨[[H,N,L,L,N], [L,N,H,H,N]], 1,
    [(-1,[0,3,4]), (-1,[0,1,4,0,2]), (1,[0,2,4,1,0]), (1,[0,3,4,1,0]), (1,[1,2,3,4,1]),
     (-1,[1,2,3,4,3]), (-1,[1,4,3,4,0]), (1,[2,0,4,1,3]), (-1,[3,1,4,2,0]), (1,[3,4,3,4,0]),
     (1,[4,3,2,1,0])]⟩,
  ⟨[[H,L,N,N,L], [L,H,N,N,H]], 2,
    [(-1,[0,4,1]), (-1,[3,2,0]), (2,[0,1,2,3,0]), (1,[0,1,4,1,4]), (1,[0,1,4,3,2]),
     (1,[0,3,2,4,0]), (1,[0,4,1,3,2]), (-1,[0,4,2,3,1]), (1,[0,4,3,2,0]), (-1,[1,2,3,4,0]),
     (2,[1,2,3,4,1]), (2,[1,3,2,0,4]), (-1,[1,3,2,3,0]), (-1,[1,4,1,3,2]), (-1,[2,0,3,2,1]),
     (1,[3,2,3,0,2]), (-2,[4,0,2,3,0]), (-1,[4,1,4,3,2])]⟩,
  ⟨[[H,L,N,L,N], [L,H,N,H,N]], 5,
    [(-1,[0,4,1]), (-1,[1,2,3]), (-1,[1,4,3]), (-2,[2,3,4]), (-3,[0,1,2,4,3]), (1,[0,1,4,1,4]),
     (-2,[0,1,4,2,3]), (4,[0,1,4,3,2]), (-2,[0,2,3,4,1]), (2,[0,2,4,1,0]), (-1,[0,2,4,3,1]),
     (-3,[0,3,2,3,4]), (3,[0,3,2,4,0]), (1,[0,4,1,3,2]), (-5,[0,4,2,0,1]), (3,[0,4,2,1,0]),
     (-1,[0,4,2,3,2]), (2,[0,4,3,2,0]), (-2,[1,2,3,4,0]), (5,[1,2,3,4,1]), (-3,[1,2,3,4,3]),
     (-1,[1,4,1,3,2]), (1,[3,2,3,2,1]), (2,[3,2,3,4,3]), (5,[3,4,2,0,1]), (-1,[4,1,4,3,2]),
     (5,[4,3,2,1,0]), (-1,[4,3,4,2,0]), (1,[4,3,4,3,1])]⟩,
  ⟨[[H,L,L,N,N], [L,H,H,N,N]], 1,
    [(-1,[0,3,4]), (-1,[0,2,3,4,1]), (1,[0,3,4,1,0]), (-1,[0,4,3,0,1]), (1,[0,4,3,2,0]),
     (1,[1,2,3,4,1]), (-1,[1,2,3,4,3]), (1,[2,4,3,0,1]), (-1,[3,0,3,4,2]), (1,[3,0,3,4,3]),
     (1,[4,3,2,1,0])]⟩]

def tripleCerts : List Cert := [
  ⟨[[H,N,N,N,L]], 3,
    [(1,[0,3,2]), (1,[0,4,1]), (1,[1,2,3]), (-3,[0,1,2,3,0]), (-1,[0,1,4,1,4]),
     (-2,[0,1,4,3,2]), (-1,[0,4,1,3,2]), (-2,[1,2,3,4,1]), (2,[1,3,2,3,0]), (-1,[1,3,2,3,2]),
     (-1,[1,3,2,4,1]), (1,[1,4,1,3,2]), (1,[1,4,2,3,2]), (1,[2,0,3,2,1]), (-1,[3,2,3,0,2]),
     (1,[4,1,4,3,2])]⟩,
  ⟨[[H,N,N,L,N]], 6,
    [(1,[0,2,0]), (1,[1,2,4]), (1,[1,3,2]), (3,[2,3,4]), (2,[0,1,2,4,3]), (4,[0,1,4,2,3]),
     (-6,[0,1,4,3,2]), (-4,[0,2,4,1,0]), (-2,[0,4,2,1,0]), (2,[1,2,4,2,0]), (-3,[1,3,2,4,1]),
     (-3,[1,3,4,2,1]), (1,[1,4,2,4,0]), (-1,[2,0,2,0,2]), (2,[2,0,2,4,1]), (2,[2,3,4,3,1]),
     (-1,[2,4,2,1,4]), (-1,[3,1,3,2,3]), (1,[3,1,3,4,2]), (-2,[3,2,3,4,3]), (1,[4,1,2,4,0]),
     (-1,[4,2,4,2,3]), (-6,[4,3,2,1,0]), (3,[4,3,2,3,1])]⟩,
  ⟨[[H,N,L,N,N]], 1,
    [(1,[0,3,4]), (-1,[0,3,4,1,0]), (-1,[1,2,3,4,1]), (1,[1,2,3,4,3]), (1,[1,4,3,4,0]),
     (-1,[3,4,3,4,0]), (-1,[4,3,2,1,0])]⟩,
  ⟨[[H,L,N,N,N]], 3,
    [(1,[0,4,1]), (1,[2,3,4]), (1,[3,2,0]), (-1,[0,1,4,1,4]), (-2,[0,1,4,3,2]), (1,[0,2,3,4,1]),
     (2,[0,3,2,3,4]), (-1,[0,3,2,4,0]), (-1,[0,4,1,3,2]), (1,[0,4,2,3,2]), (-2,[0,4,3,2,0]),
     (2,[1,2,3,4,0]), (-3,[1,2,3,4,1]), (1,[1,2,3,4,3]), (1,[1,4,1,3,2]), (-1,[2,3,2,3,0]),
     (-1,[3,2,3,4,3]), (1,[4,1,4,3,2]), (-3,[4,3,2,1,0])]⟩]

def shape (r : Label → Reading) : List Reading := [r 0, r 1, r 2, r 3, r 4]

def hit (c : Cert) (r : Label → Reading) : Nat := if shape r ∈ c.pats then 1 else 0

def highRuns (r : Label → Reading) (w : List Label) : Nat := runs false (forced (w.map r))

def pat (a b c d e : Reading) : Label → Reading
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem pat_eta (r : Label → Reading) : pat (r 0) (r 1) (r 2) (r 3) (r 4) = r := by
  funext i
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

def every (p : Reading → Bool) : Bool := p H && p L && p N

theorem every_spec {p : Reading → Bool} (h : every p = true) (r : Reading) : p r = true := by
  simp only [every, Bool.and_eq_true] at h
  cases r
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- The combination with the long word added at coefficient sign*scale. -/
def whole (sign : Int) (c : Cert) : List (Int × List Label) := (sign * c.scale, late) :: c.rest

def sound (sign : Int) (c : Cert) : Bool :=
  every fun a => every fun b => every fun x => every fun y => every fun z =>
    decide (comb (whole sign c) (highRuns (pat a b x y z)) = c.scale * hit c (pat a b x y z))

def brief (c : Cert) : Bool :=
  decide (0 < c.scale) && c.rest.all fun q =>
    decide (reduced q.2) && decide (q.2.length % 2 = 1) && decide (q.2.length ≤ 5)

theorem pairs_sound : pairCerts.all (sound (-1)) = true := by kernel_eval
theorem triples_sound : tripleCerts.all (sound 1) = true := by kernel_eval
theorem pairs_brief : pairCerts.all brief = true := by kernel_eval
theorem triples_brief : tripleCerts.all brief = true := by kernel_eval

theorem sound_spec {sign : Int} {c : Cert} (h : sound sign c = true) (r : Label → Reading) :
    comb (whole sign c) (highRuns r) = c.scale * hit c r := by
  have k := every_spec (every_spec (every_spec (every_spec (every_spec h
    (r 0)) (r 1)) (r 2)) (r 3)) (r 4)
  rw [pat_eta] at k
  exact of_decide_eq_true k

/-! Sum over the thresholds of a slider, then over the sliders. -/

theorem comb_zero (cs : List (Int × List Label)) : comb cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons q cs ih => obtain ⟨c, w⟩ := q; simp [comb, ih]

theorem comb_add (cs : List (Int × List Label)) (f g : List Label → Nat) :
    comb cs (fun w => f w + g w) = comb cs f + comb cs g := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    obtain ⟨c, w⟩ := q
    simp only [comb, ih, Int.ofNat_add, Int.mul_add]
    omega

theorem comb_mul (cs : List (Int × List Label)) (k : Nat) (f : List Label → Nat) :
    comb cs (fun w => k * f w) = k * comb cs f := by
  induction cs with
  | nil => simp [comb]
  | cons q cs ih =>
    obtain ⟨c, w⟩ := q
    simp only [comb, ih, Int.ofNat_mul, Int.mul_add]
    rw [Int.mul_left_comm]

theorem comb_sum (cs : List (Int × List Label)) (n : Nat) (f : Nat → List Label → Nat) (k : Nat)
    (h : Nat → Nat) (each : ∀ t, comb cs (f t) = (k : Int) * h t) :
    comb cs (fun w => sumBelow n (fun t => f t w)) = (k : Int) * sumBelow n h := by
  induction n with
  | zero => simpa [sumBelow] using comb_zero cs
  | succ n ih =>
    simp only [sumBelow]
    rw [comb_add, ih, each, Int.ofNat_add, Int.mul_add]

def view (s : Slider Label) (t : Nat) : Label → Reading := fun a => Window.read t (s.opening a)

theorem slider_runs (s : Slider Label) (w : List Label) :
    travel 0 (sample 0 (w.map s.opening)) = 2 * sumBelow s.ceiling (fun t => highRuns (view s t) w) := by
  have lim : ∀ b ∈ w.map s.opening, b.hi ≤ s.ceiling :=
    List.forall_mem_map.mpr (fun a _ => s.bounded a)
  rw [slider_cost _ _ lim]
  generalize s.ceiling = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow, ih]
    rw [← high_minus_bridges, List.map_map, Nat.mul_add]
    rfl

/-- Price times the number of unit cuts showing a listed pattern. -/
def score (c : Cert) : List (Slider Label) → Nat
  | [] => 0
  | s :: ss => s.price * sumBelow s.ceiling (fun t => hit c (view s t)) + score c ss

theorem comb_cost {sign : Int} {c : Cert} (h : sound sign c = true) (ss : List (Slider Label)) :
    comb (whole sign c) (handleCost ss) = 2 * c.scale * score c ss := by
  induction ss with
  | nil => exact (comb_zero _).trans (by simp [score])
  | cons s ss ih =>
    have e : handleCost (s :: ss) = fun w => (s.price * 2) *
        sumBelow s.ceiling (fun t => highRuns (view s t) w) + handleCost ss w := by
      funext w
      rw [handleCost, slider_runs, Nat.mul_assoc]
    rw [e, comb_add, comb_mul, ih,
      comb_sum _ _ _ c.scale (fun t => hit c (view s t)) (fun t => sound_spec h (view s t))]
    simp only [score, Int.ofNat_add, Int.ofNat_mul, Int.mul_add]
    congr 1
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rfl

/-- The same prices on completed plays of at most five crossings. -/
def EarlyAgree (ss tt : List (Slider Label)) : Prop :=
  ∀ w, reduced w → w.length % 2 = 1 → w.length ≤ 5 → handleCost ss w = handleCost tt w

theorem comb_congr (cs : List (Int × List Label)) (f g : List Label → Nat)
    (h : ∀ q ∈ cs, f q.2 = g q.2) : comb cs f = comb cs g := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    obtain ⟨c, w⟩ := q
    have a := h (c, w) (by simp)
    simp only at a
    simp only [comb, a, ih (fun q m => h q (List.mem_cons_of_mem _ m))]

theorem balance {sign : Int} {c : Cert} (h : sound sign c = true) (b : brief c = true)
    {ss tt : List (Slider Label)} (early : EarlyAgree ss tt) :
    sign * ((handleCost ss late : Int) - handleCost tt late) = 2 * ((score c ss : Int) - score c tt) := by
  have x := comb_cost h ss
  have y := comb_cost h tt
  simp only [brief, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at b
  have e : comb c.rest (handleCost ss) = comb c.rest (handleCost tt) :=
    comb_congr _ _ _ fun q m =>
      early q.2 (b.2 q m).1.1 (b.2 q m).1.2 (b.2 q m).2
  simp only [whole, comb, e] at x y
  have pos : (c.scale : Int) ≠ 0 := by have := b.1; omega
  apply Int.eq_of_mul_eq_mul_left pos
  have l : (c.scale : Int) * (sign * ((handleCost ss late : Int) - handleCost tt late)) =
      sign * c.scale * handleCost ss late - sign * c.scale * handleCost tt late := by
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm]
  have r : (c.scale : Int) * (2 * ((score c ss : Int) - score c tt)) =
      2 * c.scale * score c ss - 2 * c.scale * score c tt := by
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm]
  rw [l, r]
  omega

/-! A positive score needs a slider with a listed pattern. -/

def Shows (c : Cert) (s : Slider Label) : Prop := ∃ t, shape (view s t) ∈ c.pats

theorem shown_sum {n : Nat} {f : Nat → Nat} (h : 0 < sumBelow n f) : ∃ t, 0 < f t := by
  induction n with
  | zero => exact absurd h (by simp [sumBelow])
  | succ n ih =>
    by_cases k : 0 < f n
    · exact ⟨n, k⟩
    · exact ih (by simp only [sumBelow] at h; omega)

theorem shown {c : Cert} {ss : List (Slider Label)} (h : 0 < score c ss) : ∃ s ∈ ss, Shows c s := by
  induction ss with
  | nil => exact absurd h (by simp [score])
  | cons s ss ih =>
    by_cases k : 0 < score c ss
    · obtain ⟨u, m, v⟩ := ih k
      exact ⟨u, List.mem_cons_of_mem _ m, v⟩
    · have p : 0 < s.price * sumBelow s.ceiling (fun t => hit c (view s t)) := by
        simp only [score] at h; omega
      obtain ⟨t, ht⟩ := shown_sum (Nat.pos_of_mul_pos_left p)
      refine ⟨s, by simp, t, ?_⟩
      unfold hit at ht
      split at ht
      · assumption
      · omega

def rank : Reading → Nat
  | L => 0 | N => 1 | H => 2

def below : List Reading → List Reading → Bool
  | x :: xs, y :: ys => decide (rank x ≤ rank y) && below xs ys
  | _, _ => true

theorem rank_mono (b : Window) {t u : Nat} (h : t ≤ u) :
    rank (Window.read u b) ≤ rank (Window.read t b) := by
  have o := b.ordered
  unfold Window.read
  repeat' split
  all_goals first | (simp [rank]; done) | omega

theorem below_mono (s : Slider Label) {t u : Nat} (h : t ≤ u) :
    below (shape (view s u)) (shape (view s t)) = true := by
  simp [shape, below, view, rank_mono _ h]

/-- Patterns of two certificates never lie on one chain. -/
def apart (c d : Cert) : Bool :=
  c.pats.all fun p => d.pats.all fun q => !below p q && !below q p

theorem not_both {c d : Cert} (h : apart c d = true) (s : Slider Label) (x : Shows c s) :
    ¬ Shows d s := by
  intro y
  obtain ⟨t, x⟩ := x
  obtain ⟨u, y⟩ := y
  simp only [apart, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  have k := h _ x _ y
  rcases Nat.le_total t u with le | le
  · rw [below_mono s le] at k; exact absurd k.2 (by decide)
  · rw [below_mono s le] at k; exact absurd k.1 (by decide)

/-- Certificates that are pairwise apart need different sliders. -/
theorem count (cs : List Cert) (sep : cs.Pairwise (fun c d => apart c d = true))
    (ss : List (Slider Label)) (need : ∀ c ∈ cs, ∃ s ∈ ss, Shows c s) :
    cs.length ≤ ss.length := by
  induction ss generalizing cs with
  | nil =>
    cases cs with
    | nil => exact Nat.le_refl _
    | cons c cs => obtain ⟨s, m, _⟩ := need c (by simp); simp at m
  | cons s ss ih =>
    have drop : ∀ ds : List Cert, ds.Pairwise (fun c d => apart c d = true) →
        ∃ es : List Cert, es.Sublist ds ∧ ds.length ≤ es.length + 1 ∧ ∀ c ∈ es, ¬ Shows c s := by
      intro ds
      induction ds with
      | nil => intro _; exact ⟨[], .slnil, by simp, by simp⟩
      | cons d ds ihd =>
        intro p
        obtain ⟨p, q⟩ := List.pairwise_cons.mp p
        by_cases sh : Shows d s
        · exact ⟨ds, List.sublist_cons_self _ _, by simp, fun c m => not_both (p c m) s sh⟩
        · obtain ⟨es, a, b, c⟩ := ihd q
          refine ⟨d :: es, a.cons₂ _, by simp; omega, ?_⟩
          intro c' m
          rcases List.mem_cons.mp m with rfl | m
          · exact sh
          · exact c c' m
    obtain ⟨es, sub, len, no⟩ := drop cs sep
    have := ih es (sep.sublist sub) (by
      intro c m
      obtain ⟨u, mu, su⟩ := need c (sub.subset m)
      rcases List.mem_cons.mp mu with rfl | mu
      · exact absurd su (no c m)
      · exact ⟨u, mu, su⟩)
    simp only [List.length_cons]; omega

theorem pairs_apart : pairCerts.Pairwise (fun c d => apart c d = true) := by decide
theorem triples_apart : tripleCerts.Pairwise (fun c d => apart c d = true) := by decide

theorem directed {ss tt : List (Slider Label)} (early : EarlyAgree ss tt)
    (lt : handleCost ss late < handleCost tt late) : 6 ≤ ss.length ∧ 4 ≤ tt.length := by
  have a := List.all_eq_true.mp pairs_sound
  have b := List.all_eq_true.mp pairs_brief
  have c := List.all_eq_true.mp triples_sound
  have d := List.all_eq_true.mp triples_brief
  constructor
  · refine count pairCerts pairs_apart ss fun x m => shown ?_
    have := balance (a x m) (b x m) early
    omega
  · refine count tripleCerts triples_apart tt fun x m => shown ?_
    have := balance (c x m) (d x m) early
    omega

/-! Any late difference can be moved to the word 0 1 2 3 4 1 0 by renaming. -/

def others : Label → List Label
  | 0 => [1,2,3,4] | 1 => [0,2,3,4] | 2 => [0,1,3,4] | 3 => [0,1,2,4] | 4 => [0,1,2,3]

def rename (a : Label) : Label → Label
  | 0 => a
  | 1 => (others a).getD 0 0 | 2 => (others a).getD 1 0
  | 3 => (others a).getD 2 0 | 4 => (others a).getD 3 0

theorem rename_ne : ∀ a i j : Label, i ≠ j → rename a i ≠ rename a j := by decide

def relabel (a : Label) (s : Slider Label) : Slider Label where
  opening i := s.opening (rename a i)
  ceiling := s.ceiling
  bounded i := s.bounded _
  price := s.price

theorem relabel_cost (a : Label) (ss : List (Slider Label)) (w : List Label) :
    handleCost (ss.map (relabel a)) w = handleCost ss (w.map (rename a)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, handleCost, ih, List.map_map]
    rfl

theorem walk_rename (a x : Label) (w : List Label) (h : walk x w) :
    walk (rename a x) (w.map (rename a)) := by
  induction w generalizing x with
  | nil => trivial
  | cons y w ih => exact ⟨rename_ne a x y h.1, ih y h.2⟩

theorem reduced_rename (a : Label) (w : List Label) (h : reduced w) :
    reduced (w.map (rename a)) := by
  cases w with
  | nil => trivial
  | cons x w => exact walk_rename a x w h

theorem early_rename (a : Label) {ss tt : List (Slider Label)} (h : EarlyAgree ss tt) :
    EarlyAgree (ss.map (relabel a)) (tt.map (relabel a)) := by
  intro w r o l
  rw [relabel_cost, relabel_cost]
  exact h _ (reduced_rename a w r) (by simpa using o) (by simpa using l)

/-! If all five renamed long words agree, every word agrees. -/

theorem match_iff (p : Nat) (ss tt : List (Slider Label)) (w : List Label) :
    Match p ss tt w ↔ handleCost ss w = handleCost tt w := by
  unfold Match total; omega

def pick (a b c d e : Bool) : List Label :=
  [(0, a), (1, b), (2, c), (3, d), (4, e)].filterMap fun q => if q.2 then some q.1 else none

theorem mem_pick : ∀ (a b c d e : Bool) (i : Label),
    i ∈ pick a b c d e ↔ [a,b,c,d,e].getD i.val false = true := by decide

theorem pick_cases : ∀ (a b c d e : Bool) (i j : Label), i ∉ pick a b c d e → j ∉ pick a b c d e →
    (pick a b c d e).Nodup ∧ ((pick a b c d e).length ≤ 3 ∨
      (i = j ∧ pick a b c d e = others i)) := by decide

theorem canonical (s : List Label) : ∃ a b c d e : Bool, ∀ i, i ∈ s ↔ i ∈ pick a b c d e := by
  refine ⟨decide (0 ∈ s), decide (1 ∈ s), decide (2 ∈ s), decide (3 ∈ s), decide (4 ∈ s), ?_⟩
  intro i
  rw [mem_pick]
  match i with
  | 0 => simp | 1 => simp | 2 => simp
  | 3 => exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  | 4 => exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem short_list (t s : List Label) (uniq : t.Nodup) (inc : ∀ x ∈ t, x ∈ s) :
    t.length ≤ s.length := by
  induction t generalizing s with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨h, u⟩ := List.nodup_cons.mp uniq
    have inw := inc a (by simp)
    have pos : 0 < s.length := by cases s <;> simp_all
    have lt := ih (s.erase a) u fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun same => h (same ▸ hx))).mpr
        (inc x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase, if_pos inw] at lt
    simp only [List.length_cons]
    omega

/-- The probe word with endpoints i and j around a list of letters. -/
def ends (i j : Label) : List Label → List Label
  | [] => []
  | x :: xs => i :: (Table.inside x xs ++ [j])

theorem probe_reduced : ∀ (a b c d e : Bool) (i j : Label), i ∉ pick a b c d e → j ∉ pick a b c d e →
    ∀ x xs, pick a b c d e = x :: xs → reduced (i :: (Table.inside x xs ++ [j])) := by
  intro a b c d e i j hi hj x xs eq
  have all : ∀ (a b c d e : Bool) (i j : Label), i ∉ pick a b c d e → j ∉ pick a b c d e →
      reduced (ends i j (pick a b c d e)) ∨ pick a b c d e = [] := by decide
  have := all a b c d e i j hi hj
  rw [eq] at this
  exact this.resolve_right (by simp)

theorem all_agree {p : Nat} {ss tt : List (Slider Label)} (early : EarlyAgree ss tt)
    (long : ∀ a, handleCost ss (late.map (rename a)) = handleCost tt (late.map (rename a)))
    (w : List Label) : Match p ss tt w := by
  refine calibration ?_ ?_ ?_ ?_ w
  · intro a
    exact (match_iff ..).mpr (early [a] trivial rfl (by simp))
  · intro a b ne
    exact (match_iff ..).mpr (early [a,b,a] ⟨ne, Ne.symm ne, trivial⟩ (by simp) (by simp))
  · intro a b ne
    exact .inl ((match_iff ..).mpr
      (early [a,b,a,b,a] ⟨ne, Ne.symm ne, ne, Ne.symm ne, trivial⟩ (by simp) (by simp)))
  · intro i j s ne hi hj
    obtain ⟨a, b, c, d, e, same⟩ := canonical s
    have hi' := mt (same i).mpr hi
    have hj' := mt (same j).mpr hj
    have red := probe_reduced a b c d e i j hi' hj'
    obtain ⟨uniq, size⟩ := pick_cases a b c d e i j hi' hj'
    generalize pick a b c d e = t at *
    cases t with
    | nil =>
      cases s with
      | nil => contradiction
      | cons z zs => have bad := (same z).mp (by simp); simp at bad
    | cons x xs =>
      refine ⟨x, xs, uniq, short_list _ _ uniq fun y m => (same y).mpr m, same, .inl ?_⟩
      rw [match_iff]
      rcases size with small | ⟨rfl, full⟩
      · refine early _ (red x xs rfl) (Table.odd_probe i j x xs) ?_
        unfold Table.inside
        split <;> simp only [List.length_cons, List.length_append, List.length_nil] at * <;> omega
      · have key : i :: (Table.inside x xs ++ [i]) = late.map (rename i) := by
          have h : ∀ i : Label, ends i i (others i) = late.map (rename i) := by decide
          have := h i
          rw [← full] at this
          exact this
        rw [key]; exact long i

/-- Two five-opening boxes with any common rail price p. If they agree on
    every reduced odd word of length at most five and differ on some word,
    then one of them has at least six sliders and the other at least four.
    Separate openings and positive prices are not needed. -/
theorem six_and_four {p : Nat} {ss tt : List (Slider Label)}
    (early : ∀ w, reduced w → w.length % 2 = 1 → w.length ≤ 5 → Match p ss tt w)
    (differ : ∃ w, ¬ Match p ss tt w) :
    (6 ≤ ss.length ∧ 4 ≤ tt.length) ∨ (4 ≤ ss.length ∧ 6 ≤ tt.length) := by
  have e : EarlyAgree ss tt := fun w a b c => (match_iff p ss tt w).mp (early w a b c)
  by_cases long : ∀ a, handleCost ss (late.map (rename a)) = handleCost tt (late.map (rename a))
  · obtain ⟨w, no⟩ := differ
    exact absurd (all_agree e long w) no
  · obtain ⟨a, no⟩ := Classical.not_forall.mp long
    have e' := early_rename a e
    rcases Nat.lt_or_gt_of_ne no with lt | gt
    · have := directed e' (by rw [relabel_cost, relabel_cost]; exact lt)
      simp only [List.length_map] at this
      exact .inl this
    · have := directed (fun w a b c => (e' w a b c).symm) (by rw [relabel_cost, relabel_cost]; exact gt)
      simp only [List.length_map] at this
      exact .inr ⟨this.2, this.1⟩

end SixSliders
#print axioms SixSliders.six_and_four
