prelude
import Init

/-!
An interval constrains a slider at one crossing of a prescribed word.
A threshold sees a forced high, a forced low or a free bit. Hold its
previous bit when free. All threshold choices are simultaneously attained
by clamping the previous slider position into the next interval.

See research/observation/box_readings.md. The calibration and bounded_tests theorems
lift the run count to all sliders and recover every price from short odd
probes. The file uses nonnegative integers for positions and prices.
Common scales permit rational data. Continuous trajectories, the minimum
number of probes and the general lower bound on word length are separate.
Example.fifth verifies the concrete obstruction for two labels.
-/

namespace BoxReadings

inductive Reading where
  | H | L | N
  deriving DecidableEq

open Reading

def allowed : Reading → Bool → Prop
  | H, b => b = true
  | L, b => b = false
  | N, _ => True

def fits : List Reading → List Bool → Prop
  | [], [] => True
  | r :: rs, x :: xs => allowed r x ∧ fits rs xs
  | _, _ => False

def choose : Reading → Bool → Bool
  | H, _ => true
  | L, _ => false
  | N, b => b

def greedy : Bool → List Reading → List Bool
  | _, [] => []
  | b, r :: rs => choose r b :: greedy (choose r b) rs

def forced : List Reading → List Bool
  | [] => []
  | H :: rs => true :: forced rs
  | L :: rs => false :: forced rs
  | N :: rs => forced rs

def hop (a b : Bool) : Nat := if a = b then 0 else 1

/-- Include the final return to low. -/
def switches : Bool → List Bool → Nat
  | a, [] => hop a false
  | a, b :: bs => hop a b + switches b bs

theorem greedy_fits (p : Bool) (rs : List Reading) : fits rs (greedy p rs) := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨by cases r <;> simp [allowed, choose], ih _⟩

private theorem detour (p b : Bool) (xs : List Bool) :
    switches p xs ≤ hop p b + switches b xs := by
  cases xs with
  | nil => cases p <;> cases b <;> decide
  | cons x xs =>
    cases p <;> cases b <;> cases x <;> simp [hop, switches] <;> omega

theorem forced_lower (p : Bool) {rs : List Reading} {xs : List Bool} (ok : fits rs xs) :
    switches p (forced rs) ≤ switches p xs := by
  induction rs generalizing p xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons => contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨here, rest⟩ := ok
      cases r with
      | H =>
        have : x = true := here
        subst x
        exact Nat.add_le_add_left (ih true rest) _
      | L =>
        have : x = false := here
        subst x
        exact Nat.add_le_add_left (ih false rest) _
      | N =>
        exact Nat.le_trans (ih p rest) (detour p x xs)

theorem greedy_cost (p : Bool) (rs : List Reading) :
    switches p (greedy p rs) = switches p (forced rs) := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [forced, greedy, choose, switches, ih, hop]

/-- Each low-to-high transition starts a new run. -/
def runs : Bool → List Bool → Nat
  | _, [] => 0
  | false, true :: xs => 1 + runs true xs
  | _, x :: xs => runs x xs

/-- Each high followed immediately by another high contributes one pair. -/
def pairs : Bool → List Bool → Nat
  | _, [] => 0
  | true, true :: xs => 1 + pairs true xs
  | _, x :: xs => pairs x xs

def highs : List Reading → Nat
  | [] => 0
  | H :: rs => 1 + highs rs
  | _ :: rs => highs rs

theorem run_count (p : Bool) (rs : List Reading) :
    runs p (forced rs) + pairs p (forced rs) = highs rs := by
  induction rs generalizing p with
  | nil => cases p <;> rfl
  | cons r rs ih =>
    cases r <;> cases p <;> simp only [forced, runs, pairs, highs] <;>
      have h := ih true <;> have k := ih false <;> omega

theorem switch_count (p : Bool) (xs : List Bool) :
    switches p xs = 2 * runs p xs + p.toNat := by
  induction xs generalizing p with
  | nil => cases p <;> rfl
  | cons x xs ih =>
    cases p <;> cases x <;> simp [switches, runs, ih, hop] <;> omega

/-- Both ends low. An optimal path costs twice the number of high runs. -/
theorem minimum (rs : List Reading) :
    fits rs (greedy false rs) ∧
    switches false (greedy false rs) = 2 * runs false (forced rs) ∧
    ∀ xs, fits rs xs → switches false (greedy false rs) ≤ switches false xs := by
  refine ⟨greedy_fits _ _, ?_, ?_⟩
  · rw [greedy_cost, switch_count]
    rfl
  · intro xs ok
    rw [greedy_cost]
    exact forced_lower _ ok

/-- Look past all neutral readings to the next forced value. -/
def nextHigh : List Reading → Nat
  | [] => 0
  | H :: _ => 1
  | L :: _ => 0
  | N :: rs => nextHigh rs

/-- Count H N* H, allowing the end of one pair to start another. -/
def bridges : List Reading → Nat
  | [] => 0
  | H :: rs => nextHigh rs + bridges rs
  | _ :: rs => bridges rs

private theorem carry (rs : List Reading) :
    pairs true (forced rs) = nextHigh rs + pairs false (forced rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [forced, nextHigh, pairs, ih]

theorem bridge_pairs (rs : List Reading) :
    pairs false (forced rs) = bridges rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [forced, pairs, bridges, carry, ih]

theorem high_minus_bridges (rs : List Reading) :
    runs false (forced rs) = highs rs - bridges rs := by
  have h := run_count false rs
  rw [bridge_pairs] at h
  omega

/-! One slider sampled at the chosen window sequence. -/

structure Window where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi

def Window.clamp (w : Window) (a : Nat) := min w.hi (max w.lo a)

def Window.read (t : Nat) (w : Window) :=
  if t < w.lo then H else if w.hi ≤ t then L else N

def bit (t a : Nat) := decide (t < a)

def sample : Nat → List Window → List Nat
  | _, [] => []
  | a, w :: ws => w.clamp a :: sample (w.clamp a) ws

def legal : List Window → List Nat → Prop
  | [], [] => True
  | w :: ws, x :: xs => (w.lo ≤ x ∧ x ≤ w.hi) ∧ legal ws xs
  | _, _ => False

theorem sample_legal (a : Nat) (ws : List Window) : legal ws (sample a ws) := by
  induction ws generalizing a with
  | nil => trivial
  | cons w ws ih =>
    have h := w.ordered
    exact ⟨by unfold Window.clamp; omega, ih _⟩

theorem threshold_image (t : Nat) {ws : List Window} {xs : List Nat} (ok : legal ws xs) :
    fits (ws.map (Window.read t)) (xs.map (bit t)) := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨lo, hi⟩, rest⟩ := ok
      refine ⟨?_, ih rest⟩
      unfold Window.read
      split
      · simp [allowed, bit]; omega
      split <;> simp [allowed, bit] <;> omega

theorem threshold_clamp (t a : Nat) (w : Window) :
    bit t (w.clamp a) = choose (Window.read t w) (bit t a) := by
  have h := w.ordered
  unfold Window.read
  split
  · simp [choose, bit]; unfold Window.clamp; omega
  split
  · simp [choose, bit]; unfold Window.clamp; omega
  simp [choose, bit]
  unfold Window.clamp
  omega

theorem simultaneous (t a : Nat) (ws : List Window) :
    (sample a ws).map (bit t) = greedy (bit t a) (ws.map (Window.read t)) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    simp [sample, greedy, ih, threshold_clamp]

def dist (a b : Nat) := (a - b) + (b - a)

/-- Total variation through all chosen positions, ending with the reset to zero. -/
def travel : Nat → List Nat → Nat
  | a, [] => dist a 0
  | a, x :: xs => dist a x + travel x xs

def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

private theorem sumBelow_add (n : Nat) (f g : Nat → Nat) :
    sumBelow n (fun i => f i + g i) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; omega

private theorem sumBelow_mono {n : Nat} {f g : Nat → Nat} (le : ∀ i, f i ≤ g i) :
    sumBelow n f ≤ sumBelow n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (le n)

private theorem cut_distance (a b n : Nat) :
    sumBelow n (fun i => hop (bit i a) (bit i b)) = dist (min a n) (min b n) := by
  induction n with
  | zero => simp [sumBelow, dist]
  | succ n ih =>
    rw [sumBelow, ih]
    by_cases ha : n < a <;> by_cases hb : n < b <;>
      simp [dist, hop, bit, ha, hb] <;> omega

theorem coarea (n a : Nat) (xs : List Nat) (ha : a ≤ n) (hx : ∀ x ∈ xs, x ≤ n) :
    travel a xs = sumBelow n (fun t => switches (bit t a) (xs.map (bit t))) := by
  induction xs generalizing a with
  | nil =>
    have h := cut_distance a 0 n
    simpa [switches, travel, bit, Nat.min_eq_left ha] using h.symm
  | cons x xs ih =>
    have ⟨b, bs⟩ := List.forall_mem_cons.mp hx
    simp only [travel, List.map_cons, switches, sumBelow_add]
    rw [cut_distance, Nat.min_eq_left ha, Nat.min_eq_left b, ih x b bs]

private theorem positions_bounded (n : Nat) {ws : List Window} {xs : List Nat}
    (limit : ∀ w ∈ ws, w.hi ≤ n) (ok : legal ws xs) : ∀ x ∈ xs, x ≤ n := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons => contradiction
  | cons w ws ih =>
    obtain ⟨top, rest⟩ := List.forall_mem_cons.mp limit
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨_, hi⟩, ok⟩ := ok
      exact List.forall_mem_cons.mpr ⟨Nat.le_trans hi top, ih rest ok⟩

theorem slider_optimal (n : Nat) {ws : List Window} (limit : ∀ w ∈ ws, w.hi ≤ n)
    {xs : List Nat} (ok : legal ws xs) :
    travel 0 (sample 0 ws) ≤ travel 0 xs := by
  rw [coarea n 0 _ (Nat.zero_le _) (positions_bounded n limit (sample_legal 0 ws)),
      coarea n 0 _ (Nat.zero_le _) (positions_bounded n limit ok)]
  apply sumBelow_mono
  intro t
  rw [simultaneous, greedy_cost]
  exact forced_lower _ (threshold_image t ok)

theorem slider_cost (n : Nat) (ws : List Window) (limit : ∀ w ∈ ws, w.hi ≤ n) :
    travel 0 (sample 0 ws) =
      sumBelow n (fun t => 2 * (highs (ws.map (Window.read t)) -
        bridges (ws.map (Window.read t)))) := by
  rw [coarea n 0 _ (Nat.zero_le _) (positions_bounded n limit (sample_legal 0 ws))]
  apply congrArg (sumBelow n)
  funext t
  rw [simultaneous, greedy_cost, switch_count]
  have start : bit t 0 = false := by simp [bit]
  rw [start, high_minus_bridges]
  rfl

/-! Recover pair contributions by probing odd words. -/

universe u
variable {A : Type u}

/-- A pair contribution depends on the two endpoints and the set of
    strictly intervening labels. Any repeated endpoint inside kills it. -/
structure Table (A : Type u) where
  value : A → A → List A → Nat
  symm : ∀ a b w, value a b w = value b a w
  ext : ∀ a b s t, (∀ x, x ∈ s ↔ x ∈ t) → value a b s = value a b t
  skip : ∀ a b w, a ∈ w → value a b w = 0

namespace Table

variable (f g : Table A)

theorem skip_right (a b : A) (w : List A) (h : b ∈ w) : f.value a b w = 0 :=
  (f.symm a b w).trans (f.skip b a w h)

def fromLeft (a : A) : List A → List A → Nat
  | _, [] => 0
  | prev, b :: bs => f.value a b prev + fromLeft a (prev ++ [b]) bs

def saving : List A → Nat
  | [] => 0
  | a :: w => f.fromLeft a [] w + saving w

def Agree (w : List A) := f.saving w = g.saving w

private theorem snoc (a b : A) (xs w : List A) :
    f.fromLeft a xs (w ++ [b]) =
      f.fromLeft a xs w + f.value a b (xs ++ w) := by
  induction w generalizing xs with
  | nil => simp [fromLeft]
  | cons c w ih =>
    simp [fromLeft, ih (xs ++ [c]), Nat.add_assoc]

theorem difference (a b : A) (w : List A) :
    f.saving (a :: (w ++ [b])) + f.saving w =
      f.saving (a :: w) + f.saving (w ++ [b]) + f.value a b w := by
  rw [saving, saving, snoc, List.nil_append]
  omega

/-- Transitions separated by at most m-1 interior letters determine
    every word of length at most m+1. -/
private theorem short (m : Nat)
    (known : ∀ a b (w : List A), w.length < m → f.value a b w = g.value a b w)
    (w : List A) (size : w.length ≤ m + 1) : f.Agree g w := by
  unfold Agree
  have first : ∀ a (p s : List A), p.length + s.length ≤ m →
      f.fromLeft a p s = g.fromLeft a p s := by
    intro a p s
    induction s generalizing p with
    | nil => intro; rfl
    | cons x xs ih =>
      intro b
      simp only [List.length_cons] at b
      rw [fromLeft, fromLeft, known a x p (by omega), ih]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at size
    rw [saving, saving, ih (by omega), first x [] xs (by simp; omega)]

private theorem masked (m : Nat)
    (known : ∀ a b (w : List A), w.length < m → f.value a b w = g.value a b w)
    (a b : A) (w : List A) (size : w.length ≤ m) (hide : a ∈ w ∨ b ∈ w) :
    f.Agree g (a :: (w ++ [b])) := by
  have zero (t : Table A) : t.value a b w = 0 :=
    hide.elim (t.skip a b w) (t.skip_right a b w)
  have l := short f g m known (a :: w) (by simpa using size)
  have r := short f g m known (w ++ [b]) (by simpa using size)
  have h := short f g m known w (by omega)
  have s := difference f a b w
  have t := difference g a b w
  rw [zero] at s t
  unfold Agree at *
  omega

def inside (x : A) (xs : List A) :=
  if (x :: xs).length % 2 = 1 then x :: xs else x :: (xs ++ [x])

theorem odd_probe (a b x : A) (xs : List A) :
    (a :: (inside x xs ++ [b])).length % 2 = 1 := by
  unfold inside
  split <;> simp only [List.length_cons, List.length_append, List.length_nil] at * <;> omega

private theorem read_probe (m : Nat)
    (known : ∀ a b (w : List A), w.length < m → f.value a b w = g.value a b w)
    (a b x : A) (xs : List A) (size : (x :: xs).length ≤ m)
    (probe : f.Agree g (a :: (inside x xs ++ [b]))) :
    f.value a b (x :: xs) = g.value a b (x :: xs) := by
  have l : f.Agree g (a :: inside x xs) := by
    unfold inside
    split
    · exact short f g m known _ (by simpa using size)
    · exact masked f g m known a x (x :: xs) size (.inr (by simp))
  have r : f.Agree g (inside x xs ++ [b]) := by
    unfold inside
    split
    · exact short f g m known _ (by simpa using size)
    · exact masked f g m known x b (xs ++ [x]) (by simpa using size) (.inl (by simp))
  have h := short f g m known (inside x xs) (by unfold inside; split <;> simp_all <;> omega)
  have eq (t : Table A) : t.value a b (inside x xs) = t.value a b (x :: xs) := by
    apply t.ext
    intro z
    unfold inside
    split
    · rfl
    · simp [or_comm, or_left_comm, or_assoc]
  have s := difference f a b (inside x xs)
  have t := difference g a b (inside x xs)
  rw [eq] at s t
  unfold Agree at *
  omega

/-- Recover the empty interior interaction from the two returns and a
    five-letter alternation. No adjacent repeats occur when a ≠ b. -/
theorem adjacent (a b : A)
    (ab : f.Agree g [a,b,a]) (ba : f.Agree g [b,a,b]) (five : f.Agree g [a,b,a,b,a]) :
    f.value a b [] = g.value a b [] := by
  unfold Agree at *
  simp only [saving, fromLeft, List.nil_append, List.cons_append, Nat.add_zero,
    skip f a b [b,a] (by simp), skip f b a [a,b] (by simp), skip f a a [b,a,b] (by simp),
    skip g a b [b,a] (by simp), skip g b a [a,b] (by simp), skip g a a [b,a,b] (by simp),
    f.symm b a [], g.symm b a []] at ab ba five
  omega

/-- One orientation for each unordered pair and one listing of each
    intervening set suffice. The diagonal at empty interior equals
    the corresponding single-letter high count in threshold models. -/
structure Tests : Prop where
  single : ∀ a, f.value a a [] = g.value a a []
  three : ∀ a b, a ≠ b → f.Agree g [a,b,a]
  five : ∀ a b, a ≠ b → f.Agree g [a,b,a,b,a] ∨ f.Agree g [b,a,b,a,b]
  interior : ∀ a b (s : List A), s ≠ [] → a ∉ s → b ∉ s →
    ∃ x xs, (x :: xs).Nodup ∧ (x :: xs).length ≤ s.length ∧
      (∀ y, y ∈ s ↔ y ∈ x :: xs) ∧
      (f.Agree g (a :: (inside x xs ++ [b])) ∨ f.Agree g (b :: (inside x xs ++ [a])))

theorem recover (checks : f.Tests g) (a b : A) (w : List A) :
    f.value a b w = g.value a b w := by
  have aux : ∀ m : Nat, ∀ i j (s : List A), s.length < m → f.value i j s = g.value i j s := by
    intro m
    induction m with
    | zero => intro i j s h; omega
    | succ m ih =>
      intro i j s hs
      by_cases empty : s = []
      · subst s
        by_cases same : i = j
        · subst j; exact checks.single i
        have p := checks.three i j same
        have q := checks.three j i (Ne.symm same)
        rcases checks.five i j same with test | test
        · exact f.adjacent g i j p q test
        · rw [f.symm, g.symm]
          exact f.adjacent g j i q p test
      by_cases left : i ∈ s
      · rw [f.skip i j s left, g.skip i j s left]
      by_cases right : j ∈ s
      · rw [f.skip_right i j s right, g.skip_right i j s right]
      obtain ⟨x, xs, _, small, eq, test⟩ := checks.interior i j s empty left right
      rw [f.ext i j _ _ eq, g.ext i j _ _ eq]
      rcases test with t | t
      · exact read_probe f g m ih i j x xs (by omega) t
      · rw [f.symm, g.symm]
        exact read_probe f g m ih j i x xs (by omega) t
  exact aux (w.length+1) a b w (by omega)

theorem predict (checks : f.Tests g) (w : List A) : f.saving w = g.saving w :=
  short f g w.length (fun a b s _ => recover f g checks a b s) w (by omega)

/-- Count all single high events. For a single reading layer this is
    the diagonal value on an empty gap, summed over the word. -/
def singles : List A → Nat
  | [] => 0
  | x :: xs => f.value x x [] + singles xs

theorem same_singles (checks : f.Tests g) (w : List A) : f.singles w = g.singles w := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [singles, singles, checks.single, ih]

def layer (r : A → Reading) : Table A where
  value a b s := if r a = H ∧ r b = H ∧ (∀ y ∈ s, r y = N) then 1 else 0
  symm a b s := by simp [and_comm, and_left_comm]
  ext a b s t h := by simp [h]
  skip a b s h := by
    dsimp only
    split
    · next hit => have bad := hit.2.2 a h; rw [hit.1] at bad; contradiction
    · rfl

private theorem layer_left (r : A → Reading) (a : A) (p w : List A) :
    (layer r).fromLeft a p w =
      if r a = H ∧ (∀ y ∈ p, r y = N) then nextHigh (w.map r) else 0 := by
  induction w generalizing p with
  | nil => simp [fromLeft, nextHigh]
  | cons x xs ih =>
    rw [fromLeft, ih]
    have test : (∀ y ∈ p ++ [x], r y = N) ↔ (∀ y ∈ p, r y = N) ∧ r x = N :=
      List.forall_mem_append.trans (by simp)
    simp only [test]
    cases hit : r x <;> simp [layer, hit, nextHigh]

theorem layer_bridges (r : A → Reading) (w : List A) :
    (layer r).saving w = bridges (w.map r) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [saving, layer_left, ih]
    cases h : r x <;> simp [h, bridges]

theorem layer_highs (r : A → Reading) (w : List A) :
    (layer r).singles w = highs (w.map r) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [singles, ih]
    cases h : r x <;> simp [layer, h, highs]

def zero : Table A where
  value _ _ _ := 0
  symm _ _ _ := rfl
  ext _ _ _ _ _ := rfl
  skip _ _ _ _ := rfl

def plus : Table A where
  value a b w := f.value a b w + g.value a b w
  symm a b w := by dsimp only; rw [f.symm a b w, g.symm a b w]
  ext a b s t h := by dsimp only; rw [f.ext a b s t h, g.ext a b s t h]
  skip a b w h := by dsimp only; rw [f.skip a b w h, g.skip a b w h]

private theorem sum_left (a : A) (p w : List A) :
    (f.plus g).fromLeft a p w = f.fromLeft a p w + g.fromLeft a p w := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [fromLeft, fromLeft, fromLeft, ih]
    simp only [plus]; omega

theorem sum_saving (w : List A) :
    (f.plus g).saving w = f.saving w + g.saving w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [saving, saving, saving, sum_left, ih]; omega

theorem sum_singles (w : List A) :
    (f.plus g).singles w = f.singles w + g.singles w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [singles, singles, singles, ih]
    simp only [plus]; omega

private theorem zero_left (a : A) (p w : List A) :
    (zero : Table A).fromLeft a p w = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih => rw [fromLeft, ih]; rfl

theorem zero_saving (w : List A) : zero.saving w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [saving, zero_left, ih]

theorem zero_singles (w : List A) : zero.singles w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [singles, ih]; rfl

/-- Layers have unit weight. Thus the table entries are half the
    coefficients that appear in the total travel saving formula. -/
def slider (u : A → Window) : Nat → Table A
  | 0 => zero
  | n+1 => (slider u n).plus (layer (Window.read n ∘ u))

private theorem integrated (u : A → Window) (n : Nat) (w : List A) :
    sumBelow n (fun t => 2 * (highs ((w.map u).map (Window.read t)) -
      bridges ((w.map u).map (Window.read t)))) +
      2*(slider u n).saving w = 2*(slider u n).singles w := by
  induction n with
  | zero => rw [slider, zero_saving, zero_singles]; rfl
  | succ n ih =>
    rw [sumBelow, slider, sum_saving, sum_singles, layer_bridges, layer_highs]
    have h := run_count false ((w.map u).map (Window.read n))
    rw [bridge_pairs] at h
    rw [List.map_map] at h
    simp only [List.map_map] at ih ⊢
    omega

theorem slider_identity (u : A → Window) (n : Nat) (limit : ∀ a, (u a).hi ≤ n) (w : List A) :
    travel 0 (sample 0 (w.map u)) + 2*(slider u n).saving w = 2*(slider u n).singles w := by
  have h : ∀ b ∈ w.map u, b.hi ≤ n :=
    List.forall_mem_map.mpr (fun a _ => limit a)
  rw [slider_cost n _ h]
  exact integrated u n w

end Table

/-- One physical slider with an integer price on one meter. -/
structure Slider (A : Type u) where
  opening : A → Window
  ceiling : Nat
  bounded : ∀ a, (opening a).hi ≤ ceiling
  price : Nat

namespace Slider

def table (s : Slider A) : Nat → Table A
  | 0 => Table.zero
  | n+1 => (table s n).plus (Table.slider s.opening s.ceiling)

theorem cost (s : Slider A) (k : Nat) (w : List A) :
    k*travel 0 (sample 0 (w.map s.opening)) + 2*(s.table k).saving w =
    2*(s.table k).singles w := by
  induction k with
  | zero => rw [table, Table.zero_saving, Table.zero_singles, Nat.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, table, Table.sum_saving, Table.sum_singles]
    have h := Table.slider_identity s.opening s.ceiling s.bounded w
    omega

end Slider

def aggregate : List (Slider A) → Table A
  | [] => Table.zero
  | s :: ss => (s.table s.price).plus (aggregate ss)

def handleCost : List (Slider A) → List A → Nat
  | [], _ => 0
  | s :: ss, w => s.price * travel 0 (sample 0 (w.map s.opening)) + handleCost ss w

theorem accounting (ss : List (Slider A)) (w : List A) :
    handleCost ss w + 2*(aggregate ss).saving w = 2*(aggregate ss).singles w := by
  induction ss with
  | nil => rw [handleCost, aggregate, Table.zero_saving, Table.zero_singles]
  | cons s ss ih =>
    rw [handleCost, aggregate, Table.sum_saving, Table.sum_singles]
    have h := s.cost s.price w
    omega

def total (p : Nat) (ss : List (Slider A)) (w : List A) := (w.length+2)*p + handleCost ss w

/-- The same known rail price p is used in both experiments. -/
def Match (p : Nat) (ss tt : List (Slider A)) (w : List A) := total p ss w = total p tt w

private theorem single {p : Nat} {ss tt : List (Slider A)} (a : A)
    (equal : Match p ss tt [a]) :
    (aggregate ss).value a a [] = (aggregate tt).value a a [] := by
  have h := accounting ss [a]
  have k := accounting tt [a]
  simp only [Table.saving, Table.fromLeft, Table.singles, Nat.add_zero] at h k
  unfold Match total at equal
  omega

private theorem same {p : Nat} {ss tt : List (Slider A)}
    (singles : ∀ a, Match p ss tt [a]) (w : List A) :
    Match p ss tt w ↔ (aggregate ss).Agree (aggregate tt) w := by
  have l : (aggregate ss).singles w = (aggregate tt).singles w := by
    induction w with
    | nil => rfl
    | cons x xs ih => rw [Table.singles, Table.singles, single x (singles x), ih]
  have h := accounting ss w
  have k := accounting tt w
  unfold Match total Table.Agree
  omega

/-- Matching singletons, directed triples, a five-pass orientation per pair,
    and one padded ordering per nonempty intervening set and unordered
    endpoint pair gives agreement on the price formula for every word. -/
theorem calibration {p : Nat} {ss tt : List (Slider A)}
    (one : ∀ a, Match p ss tt [a])
    (three : ∀ a b, a ≠ b → Match p ss tt [a,b,a])
    (five : ∀ a b, a ≠ b → Match p ss tt [a,b,a,b,a] ∨ Match p ss tt [b,a,b,a,b])
    (probe : ∀ a b (s : List A), s ≠ [] → a ∉ s → b ∉ s →
      ∃ x xs, (x :: xs).Nodup ∧ (x :: xs).length ≤ s.length ∧
        (∀ y, y ∈ s ↔ y ∈ x :: xs) ∧
        (Match p ss tt (a :: (Table.inside x xs ++ [b])) ∨
         Match p ss tt (b :: (Table.inside x xs ++ [a]))))
    (w : List A) : Match p ss tt w := by
  have tests : (aggregate ss).Tests (aggregate tt) := by
    refine ⟨fun a => single a (one a), fun a b h => (same one _).mp (three a b h), ?_, ?_⟩
    · intro a b h
      exact (five a b h).imp (same one _).mp (same one _).mp
    · intro a b s ne na nb
      obtain ⟨x,xs,uniq,short,eq,t⟩ := probe a b s ne na nb
      exact ⟨x,xs,uniq,short,eq,t.imp (same one _).mp (same one _).mp⟩
  exact (same one w).mpr (Table.predict _ _ tests w)


/-! A bounded odd-word test implies calibrated prices at every length. -/

def walk (a : A) : List A → Prop
  | [] => True
  | b :: w => a ≠ b ∧ walk b w

def reduced : List A → Prop
  | [] => True
  | a :: w => walk a w

private theorem walk_simple (a b : A) (s : List A) (uniq : s.Nodup) (ha : a ∉ s) (hb : b ∉ s)
    (ends : s ≠ [] ∨ a ≠ b) : walk a (s ++ [b]) := by
  induction s generalizing a with
  | nil => exact ⟨ends.resolve_left (by simp), trivial⟩
  | cons x xs ih =>
    obtain ⟨left, rest⟩ := List.nodup_cons.mp uniq
    simp only [List.mem_cons, not_or] at ha hb
    exact ⟨ha.1, ih x rest left hb.2 (.inr (Ne.symm hb.1))⟩

private theorem walk_join (a b : A) (s t : List A)
    (l : walk a (s ++ [b])) (r : walk b t) : walk a (s ++ (b :: t)) := by
  induction s generalizing a with
  | nil => exact ⟨l.1, r⟩
  | cons x xs ih => exact ⟨l.1, ih x l.2⟩

private theorem clean_probe (a b x : A) (xs : List A) (uniq : (x :: xs).Nodup)
    (ha : a ∉ x :: xs) (hb : b ∉ x :: xs) :
    reduced (a :: (Table.inside x xs ++ [b])) := by
  unfold Table.inside
  split
  · exact walk_simple a b (x :: xs) uniq ha hb (.inl (by simp))
  next h =>
    obtain ⟨first, rest⟩ := List.nodup_cons.mp uniq
    simp only [List.mem_cons, not_or] at ha hb
    have ne : xs ≠ [] := by intro eq; subst xs; contradiction
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    exact ⟨ha.1, walk_join x x xs [b]
      (walk_simple x x xs rest first first (.inl ne)) ⟨Ne.symm hb.1, trivial⟩⟩

private theorem shrink [DecidableEq A] (w : List A) :
    ∃ s : List A, s.Nodup ∧ s.length ≤ w.length ∧ (∀ x, x ∈ w ↔ x ∈ s) := by
  induction w with
  | nil => exact ⟨[], by simp⟩
  | cons x w ih =>
    obtain ⟨s, ok, small, eq⟩ := ih
    by_cases h : x ∈ s
    · refine ⟨s, ok, by simp; omega, ?_⟩
      intro y
      rw [List.mem_cons, eq]
      exact ⟨fun p => p.elim (fun e => e ▸ h) id, Or.inr⟩
    · exact ⟨x :: s, List.nodup_cons.mpr ⟨h, ok⟩, by simpa using small, by simp [eq]⟩

private theorem length_cap [DecidableEq A] (s w : List A) (uniq : s.Nodup)
    (inc : ∀ x ∈ s, x ∈ w) : s.length ≤ w.length := by
  induction s generalizing w with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨h, u⟩ := List.nodup_cons.mp uniq
    have inw := inc a (by simp)
    have pos : 0 < w.length := by cases w <;> simp_all
    have lt := ih (w.erase a) u (fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun same => h (same ▸ hx))).mpr
        (inc x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase, if_pos inw] at lt
    simp only [List.length_cons]
    omega

def horizon (k : Nat) : Nat := max 5 (k+1+k%2)

/-- A cover by k letters suffices. For k ≥ 2 the upper bound is
    max 5 (k + 1 + k%2). Only reduced odd readings are hypotheses. -/
theorem bounded_tests [DecidableEq A] {p : Nat} {ss tt : List (Slider A)}
    (labels : List A) (cover : ∀ a, a ∈ labels)
    (measured : ∀ w, reduced w → w.length % 2 = 1 → w.length ≤ horizon labels.length →
      Match p ss tt w) (w : List A) : Match p ss tt w := by
  have h : 5 ≤ horizon labels.length := Nat.le_max_left _ _
  refine calibration ?_ ?_ ?_ ?_ w
  · intro a
    exact measured [a] trivial rfl (by simp; omega)
  · intro a b ne
    exact measured [a,b,a] ⟨ne, Ne.symm ne, trivial⟩ (by simp) (by simp; omega)
  · intro a b ne
    exact .inl (measured [a,b,a,b,a] ⟨ne, Ne.symm ne, ne, Ne.symm ne, trivial⟩ (by simp) h)
  · intro a b s ne ha hb
    obtain ⟨t, uniq, small, eq⟩ := shrink s
    cases t with
    | nil =>
      cases s with
      | nil => contradiction
      | cons z zs => have impossible := eq z; simp at impossible
    | cons x xs =>
      have left := mt (eq a).mpr ha
      have right := mt (eq b).mpr hb
      have bound := length_cap (a :: x :: xs) labels (List.nodup_cons.mpr ⟨left, uniq⟩)
        (fun y _ => cover y)
      refine ⟨x, xs, uniq, small, eq, .inl (measured _
        (clean_probe a b x xs uniq left right) (Table.odd_probe a b x xs) ?_)⟩
      unfold horizon Table.inside
      split <;> simp only [List.length_cons, List.length_append, List.length_nil] at * <;> omega

/-- A list of position lists, indexed first by slider, then by crossing. -/
def feasible (w : List A) : List (Slider A) → List (List Nat) → Prop
  | [], [] => True
  | s :: ss, x :: xs => legal (w.map s.opening) x ∧ feasible w ss xs
  | _, _ => False

def spent : List (Slider A) → List (List Nat) → Nat
  | s :: ss, x :: xs => s.price*travel 0 x + spent ss xs
  | _, _ => 0

/-- The clamped position traces have least summed handle travel. -/
theorem box_optimal (ss : List (Slider A)) (w : List A) :
    (∃ xs, feasible w ss xs ∧ spent ss xs = handleCost ss w) ∧
    ∀ xs, feasible w ss xs → handleCost ss w ≤ spent ss xs := by
  induction ss with
  | nil =>
    exact ⟨⟨[], trivial, rfl⟩, fun _ _ => Nat.zero_le _⟩
  | cons s ss ih =>
    obtain ⟨⟨ys, good, exactCost⟩, lower⟩ := ih
    constructor
    · refine ⟨sample 0 (w.map s.opening) :: ys, ⟨sample_legal _ _, good⟩, ?_⟩
      rw [spent, exactCost, handleCost]
    · intro xs ok
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨here, rest⟩ := ok
        have lim : ∀ b ∈ w.map s.opening, b.hi ≤ s.ceiling :=
          List.forall_mem_map.mpr (fun a _ => s.bounded a)
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (slider_optimal s.ceiling lim here))
          (lower xs rest)

/-! A concrete two-channel witness for the five-letter test. -/

namespace Example

private def channel (a b : Window) (p : a.hi ≤ 4) (q : b.hi ≤ 4) : Slider Bool where
  opening t := if t then b else a
  ceiling := 4
  bounded t := by cases t; exact p; exact q
  price := 1

def selector := channel ⟨1,2,by decide⟩ ⟨3,4,by decide⟩ (by decide) (by decide)

def left := [selector,
  channel ⟨2,3,by decide⟩ ⟨0,1,by decide⟩ (by decide) (by decide),
  channel ⟨0,1,by decide⟩ ⟨2,3,by decide⟩ (by decide) (by decide),
  channel ⟨1,2,by decide⟩ ⟨1,2,by decide⟩ (by decide) (by decide)]

def right := [selector,
  channel ⟨3,4,by decide⟩ ⟨0,4,by decide⟩ (by decide) (by decide),
  channel ⟨0,4,by decide⟩ ⟨3,4,by decide⟩ (by decide) (by decide),
  channel ⟨0,4,by decide⟩ ⟨0,4,by decide⟩ (by decide) (by decide)]

theorem fifth :
    Match 1 left right [false] ∧ Match 1 left right [true] ∧
    Match 1 left right [false,true,false] ∧ Match 1 left right [true,false,true] ∧
    total 1 left [false,true,false,true,false] = 31 ∧
    total 1 right [false,true,false,true,false] = 27 := by
  unfold Match
  decide

end Example

end BoxReadings
