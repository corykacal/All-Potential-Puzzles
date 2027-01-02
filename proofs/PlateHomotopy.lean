import SlidingPlates

/-!
# A continuous inverse up to homotopy for the plate reading

All distances use the Dedekind real line of GridMotion. For a plate value x,
send the middle third onto the unit interval, clipping both ends. Only a literal
in the last third of its travel may pull a rod toward its corner. Move the plates
first, then the rods vertically, then horizontally. The three stages work even
when the available part of a rod square has a missing corner.

The final theorem gives both maps, their two homotopies and continuity in all
coordinates jointly. It uses the translation-only, zero-trim solids.
-/

namespace PlateHomotopy
open SlidingPlates PlatesOnRods GridMotion GridMotion.Line GridMotion.Continuum
noncomputable section

variable {I J V H : Type}

/-! ## Continuous real readings

A filter on any index set specifies which conditions hold eventually. Continuity
means preserving convergence along all such filters. For the product spaces
below convergence is coordinatewise. The maps are defined on ambient coordinates
and are required to preserve the legal subspaces.
-/

structure Filter (J : Type) where
  ev : (J → Prop) → Prop
  all : ∀ {p}, (∀ j, p j) → ev p
  both : ∀ {p q}, ev p → ev q → ev fun j => p j ∧ q j
  mono : ∀ {p q}, ev p → (∀ j, p j → q j) → ev q

def Tend (D : Filter J) (x : J → Real) (a : Real) : Prop :=
  ∀ b, (lt b a → D.ev fun j => lt b (x j)) ∧ (lt a b → D.ev fun j => lt (x j) b)

variable {D : Filter J} {x y : J → Real} {a b : Real}

theorem tend_const (a : Real) : Tend D (fun _ => a) a :=
  fun _ => ⟨fun h => D.all fun _ => h, fun h => D.all fun _ => h⟩

theorem Tend.map {f : Real → Real} (h : Tend D x a) (c : Continuous f) :
    Tend D (fun j => f (x j)) (f a) := by
  have near {Q} : Around a Q → D.ev (fun j => Q (x j)) := by
    rintro ⟨l, r, hl, hr, w⟩
    exact D.mono (D.both ((h l).1 hl) ((h r).2 hr)) fun j t => w _ t.1 t.2
  exact fun u => ⟨fun b => near ((c a u).1 b), fun b => near ((c a u).2 b)⟩

theorem Tend.shifted (h : Tend D x a) (k : Int) :
    Tend D (fun j => shift (x j) k) (shift a k) := h.map (continuous_shift k)

theorem Tend.negative (h : Tend D x a) :
    Tend D (fun j => neg (x j)) (neg a) := h.map continuous_neg

def high (s t : Real) := neg (lower (neg s) (neg t))

theorem low_left (h : le a b) : lower a b = a := if_pos h

theorem low_right (h : le b a) : lower a b = b := by
  by_cases w : le a b
  · exact (low_left w).trans (antisymm w h)
  · exact if_neg w

theorem high_left (h : le b a) : high a b = a := by
  rw [high, low_left (neg_le h), neg_neg]

theorem high_right (h : le a b) : high a b = b := by
  rw [high, low_right (neg_le h), neg_neg]

theorem low_le_left (a b : Real) : le (lower a b) a := by
  rcases total a b with h | h
  · rw [low_left h]; exact le_self _
  · rwa [low_right h]

theorem low_le_right (a b : Real) : le (lower a b) b := by
  rcases total a b with h | h
  · rwa [low_left h]
  · rw [low_right h]; exact le_self _

theorem Tend.low (h : Tend D x a) (k : Tend D y b) :
    Tend D (fun j => lower (x j) (y j)) (lower a b) := by
  intro c
  constructor
  · intro m
    refine D.mono (D.both ((h c).1 (lt_of_lt_le m (low_le_left a b)))
      ((k c).1 (lt_of_lt_le m (low_le_right a b)))) ?_
    intro j i
    dsimp only
    rcases total (x j) (y j) with e | e
    · rw [low_left e]; exact i.1
    · rw [low_right e]; exact i.2
  · intro m
    rcases total a b with e | e
    · rw [low_left e] at m
      exact D.mono ((h c).2 m) fun _ i => lt_of_le_lt (low_le_left _ _) i
    · rw [low_right e] at m
      exact D.mono ((k c).2 m) fun _ i => lt_of_le_lt (low_le_right _ _) i

theorem Tend.top (h : Tend D x a) (k : Tend D y b) :
    Tend D (fun j => high (x j) (y j)) (high a b) := (h.negative.low k.negative).negative


/-- The denominator used to test n / (d+1) < 3r in a cut for r. -/
def three (d : Nat) := 3 * d + 2

theorem three_den (d : Nat) : (three d : Int) + 1 = 3 * (d + 1 : Int) := by
  unfold three
  omega

def triple (r : Real) : Real where
  below n d := r.below n (three d)
  down {m n c d} h i := r.down (by
    rw [three_den, three_den, Int.mul_left_comm m, Int.mul_left_comm n]
    omega) i
  up {n d} h := by
    obtain ⟨m, c, i, j⟩ := r.up h
    refine ⟨3*m, c, ?_, r.down ?_ j⟩
    · rw [three_den, ← Int.mul_assoc, Int.mul_comm m] at i
      exact i
    · rw [three_den, ← Int.mul_assoc m, Int.mul_comm m]
      exact Int.le_refl _
  some := by
    obtain ⟨n, d, h⟩ := r.some
    exact ⟨3*n, d, r.down (by
      rw [three_den, ← Int.mul_assoc n, Int.mul_comm n]
      exact Int.le_refl _) h⟩
  bound := by
    obtain ⟨n, d, h⟩ := r.bound
    exact ⟨3*n, d, fun e => h (r.down (by
      rw [three_den, ← Int.mul_assoc n, Int.mul_comm n]
      exact Int.le_refl _) e)⟩

def third (r : Real) : Real where
  below n d := r.below (3*n) d
  down {m n c d} h i := r.down (by
    rw [Int.mul_assoc, Int.mul_assoc]
    omega) i
  up {n d} h := by
    obtain ⟨m, c, i, j⟩ := r.up h
    refine ⟨m, three c, ?_, r.down ?_ j⟩
    · rw [three_den, ← Int.mul_assoc n, Int.mul_comm n]
      exact i
    · rw [three_den, ← Int.mul_assoc m, Int.mul_comm m]
      exact Int.le_refl _
  some := by
    obtain ⟨n, d, h⟩ := r.some
    exact ⟨n, three d, r.down (by
      rw [three_den, ← Int.mul_assoc n, Int.mul_comm n]
      exact Int.le_refl _) h⟩
  bound := by
    obtain ⟨n, d, h⟩ := r.bound
    exact ⟨n, three d, fun e => h (r.down (by
      rw [three_den, ← Int.mul_assoc n, Int.mul_comm n]
      exact Int.le_refl _) e)⟩

theorem thirds (r : Real) :
    third (triple r) = r ∧ triple (third r) = r := by
  have eq : ∀ n d, r.below (3*n) (three d) = r.below n d := by
    intro n d
    refine propext ⟨fun h => r.down ?_ h, fun h => r.down ?_ h⟩ <;>
      rw [three_den, ← Int.mul_assoc n, Int.mul_comm n] <;> exact Int.le_refl _
  exact ⟨Real.ext (funext fun n => funext (eq n)), Real.ext (funext fun n => funext (eq n))⟩

theorem Tend.triples (h : Tend D x a) : Tend D (fun j => triple (x j)) (triple a) := by
  have mono : ∀ {r s}, le r s → le (triple r) (triple s) :=
    fun {_ _} i n d k => i n (three d) k
  have back : ∀ {r s}, le (triple r) (triple s) → le r s := by
    intro r s i
    have e : le (third (triple r)) (third (triple s)) := fun n d k => i (3*n) d k
    rwa [(thirds _).1, (thirds _).1] at e
  intro t
  rw [← (thirds t).2]
  exact ⟨fun u => D.mono ((h (third t)).1 fun k => u (mono k)) fun _ v i => v (back i),
    fun u => D.mono ((h (third t)).2 fun k => u (mono k)) fun _ v i => v (back i)⟩

theorem triple_mark (k : Int) : triple (mark k) = mark (3*k) := by
  apply Real.ext
  funext n d
  apply propext
  change ((n - k * ((three d : Int) + 1)) * ((0 : Nat) + 1) < 0 * ((three d : Int) + 1)) ↔
    ((n - 3*k * ((d : Int) + 1)) * ((0 : Nat) + 1) < 0 * ((d : Int) + 1))
  rw [three_den, ← Int.mul_assoc k, Int.mul_comm k]
  omega


/-! ## The plate and rod readings -/

def clip (s : Real) := high (mark 0) (lower s (mark 1))

theorem Tend.clipped (h : Tend D x a) : Tend D (fun j => clip (x j)) (clip a) :=
  (tend_const _).top (h.low (tend_const _))

theorem clip_low (h : le a (mark 0)) : clip a = mark 0 :=
  high_left (le_trans (low_le_left _ _) h)

theorem clip_high (h : le (mark 1) a) : clip a = mark 1 := by
  rw [clip, low_right h, high_right (mark_le (by decide : (0 : Int) ≤ 1))]

theorem clip_stroke (s : Real) : Stroke (clip s) := by
  rcases total (mark 0) s with h | h
  · rcases total s (mark 1) with g | g
    · rw [clip, low_left g, high_right h]
      exact ⟨h,g⟩
    · rw [clip_high g]
      exact stop_stroke true
  · rw [clip_low h]
    exact stop_stroke false

/-- Plate readings below 1/3 or above 2/3 move to their nearer stop. -/
def seat (s : Real) := clip (shift (triple s) (-1))

/-- A literal pulls on a rod only in the last third before its true stop. -/
def pull (s : Real) (desired : Bool) :=
  if desired then clip (shift (triple s) (-2)) else clip (shift (neg (triple s)) 1)

theorem Tend.seated (h : Tend D x a) : Tend D (fun j => seat (x j)) (seat a) :=
  (h.triples.shifted _).clipped

theorem Tend.pulled (h : Tend D x a) (d : Bool) :
    Tend D (fun j => pull (x j) d) (pull a d) := by
  cases d
  · exact (h.triples.negative.shifted _).clipped
  · exact (h.triples.shifted _).clipped

theorem seat_stop (d : Bool) : seat (stopAt d) = stopAt d := by
  cases d
  · change clip (shift (triple (mark 0)) (-1)) = mark 0
    rw [triple_mark, shift_mark]
    exact clip_low (mark_le (by decide))
  · change clip (shift (triple (mark 1)) (-1)) = mark 1
    rw [triple_mark, shift_mark]
    exact clip_high (mark_le (by decide))

theorem pull_stop (d : Bool) : pull (stopAt d) d = mark 1 := by
  cases d
  · change clip (shift (neg (triple (mark 0))) 1) = mark 1
    rw [triple_mark, neg_mark, shift_mark]
    exact clip_high (mark_le (by decide))
  · change clip (shift (triple (mark 1)) (-2)) = mark 1
    rw [triple_mark, shift_mark]
    exact clip_high (mark_le (by decide))

theorem pulls_pin (s : Real) (d : Bool) (h : pull s d ≠ mark 0) : seat s = stopAt d := by
  cases d
  · rcases total (triple s) (mark 1) with e | e
    · have z := shift_mono (-1) e
      rw [shift_mark] at z
      exact clip_low z
    · have z := shift_mono 1 (neg_le e)
      rw [neg_mark, shift_mark] at z
      exact absurd (clip_low z) h
  · rcases total (triple s) (mark 2) with e | e
    · have z := shift_mono (-2) e
      rw [shift_mark] at z
      exact absurd (clip_low z) h
    · have z := shift_mono (-1) e
      rw [shift_mark] at z
      exact clip_high z

def signal (c : Rule I) (k : Nat) (z : I → Real) : Real :=
  match choice c k with
  | some l => pull (z l.1) l.2
  | none => mark 0

theorem signal_stroke (c : Rule I) (k : Nat) (z : I → Real) : Stroke (signal c k z) := by
  unfold signal
  split
  · unfold pull
    split <;> exact clip_stroke _
  · exact stop_stroke false

theorem tend_signal {z : I → Real} {u : J → I → Real} (c : Rule I) (k : Nat)
    (h : ∀ i, Tend D (fun j => u j i) (z i)) :
    Tend D (fun j => signal c k (u j)) (signal c k z) := by
  unfold signal
  cases choice c k with
  | some l => exact (h l.1).pulled l.2
  | none => exact tend_const _

variable {z : I → Real} {c : Rule I} {k : Nat}

theorem full_signal (h : Pinned c z k) : signal c k z = mark 1 := by
  obtain ⟨l, e, w⟩ := h
  simp only [signal, e, w, pull_stop]

theorem signal_pin (h : signal c k z ≠ mark 0) : Pinned c (seat ∘ z) k := by
  unfold signal at h
  split at h
  · rename_i l e
    exact ⟨l, e, pulls_pin _ _ h⟩
  · exact absurd rfl h


/-! ## An interpolation that fixes equal endpoints -/

/-- Move between a and b by sweeping a level up and its complement down.
The max with min(a,b) keeps the position fixed when a and b are equal. -/
def tween (t a b : Real) :=
  high (lower a b) (high (lower a (shift (neg t) 1)) (lower b t))

theorem Tend.tweened {u : J → Real} {t : Real} (ht : Tend D u t)
    (ha : Tend D x a) (hb : Tend D y b) :
    Tend D (fun j => tween (u j) (x j) (y j)) (tween t a b) :=
  (ha.low hb).top ((ha.low (ht.negative.shifted 1)).top (hb.low ht))

theorem tween_zero (ha : Stroke a) (hb : Stroke b) : tween (mark 0) a b = a := by
  have e : shift (neg (mark 0 : Real)) 1 = mark 1 := by rw [neg_mark, shift_mark]; rfl
  rw [tween, e, low_left ha.2, low_right hb.1, high_left ha.1, high_right (low_le_left _ _)]

theorem tween_one (ha : Stroke a) (hb : Stroke b) : tween (mark 1) a b = b := by
  have e : shift (neg (mark 1 : Real)) 1 = mark 0 := by rw [neg_mark, shift_mark]; rfl
  rw [tween, e, low_right ha.1, low_left hb.2, high_right hb.1, high_right (low_le_right _ _)]

theorem high_below {r : Real} (h : le a r) (k : le b r) : le (high a b) r := by
  rcases total a b with e | e
  · rwa [high_right e]
  · rwa [high_left e]

theorem tween_same (t a : Real) : tween t a a = a := by
  rw [tween, low_left (le_self a), high_left (high_below (low_le_left _ _) (low_le_left _ _))]

theorem tween_stroke (t : Real) (ha : Stroke a) (hb : Stroke b) : Stroke (tween t a b) := by
  have g : le (mark 0) (lower a b) := by
    rcases total a b with e | e
    · rw [low_left e]; exact ha.1
    · rw [low_right e]; exact hb.1
  have hi : ∀ x y : Real, le x (high x y) := by
    intro x y
    rcases total x y with e | e
    · rwa [high_right e]
    · rw [high_left e]; exact le_self _
  exact ⟨le_trans g (hi _ _), high_below (le_trans (low_le_left _ _) ha.2)
    (high_below (le_trans (low_le_left _ _) ha.2) (le_trans (low_le_left _ _) hb.2))⟩

theorem tween_corner {p : Bool} {t : Real} (h : Corner (tween t a b) p) :
    Corner a p ∨ Corner b p := by
  by_cases ea : a = stopAt (!p)
  · exact Or.inr fun eb => h (by rw [ea, eb, tween_same])
  · exact Or.inl ea

def back (t : Real) (z : I → Real) := fun i => tween t (z i) (seat (z i))

theorem back_fix (t : Real) {i : I} {d : Bool} (h : z i = stopAt d) :
    back t z i = stopAt d := by
  rw [back, h, seat_stop, tween_same]

theorem back_stroke (t : Real) (h : ∀ i, Stroke (z i)) (i : I) :
    Stroke (back t z i) := tween_stroke t (h i) (clip_stroke _)

theorem back_legal {G : List (Rule I)} (t : Real) (h : Cubes G z) :
    Cubes G (back t z) := by
  exact ⟨back_stroke t h.1, fun s hs => h.2 s fun i e => hs i (back_fix t e)⟩


/-! ## Three simultaneous sweeps -/

theorem seat_pin (h : Pinned c z k) : Pinned c (seat ∘ z) k := by
  obtain ⟨l, e, w⟩ := h
  exact ⟨l, e, by rw [Function.comp_apply, w, seat_stop]⟩

theorem choose_rod {G : List (Rule I)} (h : Cubes G z) (hc : c ∈ G)
    (small : c.length ≤ 3) :
    Safe c (seat ∘ z) (signal c 1 z) (signal c 2 z) := by
  obtain ⟨ne, some⟩ := Cubes.choice_on_face h hc small
  refine ⟨ne, fun sharp p q hp hq => ?_⟩
  cases q
  · cases p
    · rcases some sharp with w | w | w
      · exact seat_pin w
      · exact absurd (full_signal w) hp
      · exact absurd (full_signal w) hq
    · exact signal_pin hp
  · exact signal_pin hq

theorem change_plates (t : Real) (h : Safe c z a b) : Safe c (back t z) a b := by
  refine ⟨h.1, fun sh p q hp hq => ?_⟩
  obtain ⟨l, e, w⟩ := h.2 sh p q hp hq
  exact ⟨l, e, back_fix t w⟩

theorem change_height (t : Real) (h : Safe c z a b) :
    Safe c (seat ∘ z) a (tween t b (signal c 2 z)) := by
  refine ⟨h.1, fun sh p q hp hq => ?_⟩
  rcases tween_corner hq with old | new
  · exact seat_pin (h.2 sh p q hp old)
  · cases q with
    | true => exact signal_pin new
    | false =>
      have low : Corner b false := by
        intro top
        have yes : Corner b true := top ▸ stop_corner.mpr rfl
        exact new (full_signal (h.2 sh p true hp yes))
      exact seat_pin (h.2 sh p false hp low)

theorem change_across {u : Real} (t : Real) (h : Safe c z a b) (h' : Safe c z u b) :
    Safe c z (tween t a u) b := by
  refine ⟨h.1, fun sh p q hp hq => ?_⟩
  exact (tween_corner hp).elim (fun e => h.2 sh p q e hq) fun e => h'.2 sh p q e hq

variable {F : List (Rule (V ⊕ H))} {code : V ⊕ H → Nat} {N : Nat}

def row (F : List (Rule I)) (k : Nat) (z : I → Real) :=
  fun r : Fin F.length => signal (F.get r) k z

def lift (F : List (Rule I)) (z : I → Real) : Pose F Real :=
  makePose (F := F) (seat ∘ z) (row F 1 z) (row F 2 z)

def stage1 {G : List (Rule I)} (a : Pose G Real) (t : Real) : Pose G Real :=
  makePose (F := G) (back t (plates a)) (across a) (height a)

def stage2 {G : List (Rule I)} (a : Pose G Real) (t : Real) : Pose G Real :=
  makePose (F := G) (seat ∘ plates a) (across a)
    (fun r => tween t (height a r) (row G 2 (plates a) r))

def stage3 {G : List (Rule I)} (a : Pose G Real) (t : Real) : Pose G Real :=
  makePose (F := G) (seat ∘ plates a)
    (fun r => tween t (across a r) (row G 1 (plates a) r)) (row G 2 (plates a))

variable (inj : ∀ i j, code i = code j → i = j) (num : ∀ i, code i < N)
  (short : ∀ c, c ∈ F → c.length ≤ 3)

include inj num short in
theorem lift_legal {z : V ⊕ H → Real} (h : Cubes F z) : Fits code N F (lift F z) := by
  apply place_pose inj num short
  exact ⟨fun _ => clip_stroke _, fun r => signal_stroke _ _ _, fun r => signal_stroke _ _ _,
    fun r => choose_rod h (List.get_mem F r.val r.isLt) (short _ (List.get_mem F r.val r.isLt))⟩

include inj num short in
theorem stage1_legal {a : Pose F Real} (h : Fits code N F a) (t : Real) :
    Fits code N F (stage1 a t) := by
  have w := read_pose inj num short h
  exact place_pose inj num short
    ⟨back_stroke t w.plate, w.across, w.height, fun r => change_plates t (w.fits r)⟩

include inj num short in
theorem stage2_legal {a : Pose F Real} (h : Fits code N F a) (t : Real) :
    Fits code N F (stage2 a t) := by
  have w := read_pose inj num short h
  exact place_pose inj num short
    ⟨fun _ => clip_stroke _, w.across, fun r => tween_stroke t (w.height r) (signal_stroke _ _ _),
      fun r => change_height t (w.fits r)⟩

include inj num short in
theorem stage3_legal {a : Pose F Real} (h : Fits code N F a) (t : Real) :
    Fits code N F (stage3 a t) := by
  have w := read_pose inj num short h
  apply place_pose inj num short
  refine ⟨fun _ => clip_stroke _, fun r => tween_stroke t (w.across r) (signal_stroke _ _ _),
    fun _ => signal_stroke _ _ _, fun r => ?_⟩
  have e := change_height (mark 1) (w.fits r)
  rw [tween_one (w.height r) (signal_stroke _ _ _)] at e
  have member := List.get_mem F r.val r.isLt
  exact change_across t e (choose_rod w.project member (short _ member))


/-! ## One parameter for all three stages -/

def phaseAt (i : Int) (t : Real) := clip (shift (triple t) (-i))

theorem before_phase {i : Int} {t : Real} (h : le (triple t) (mark i)) :
    phaseAt i t = mark 0 := by
  have e := shift_mono (-i) h
  rw [shift_mark, Int.add_right_neg] at e
  exact clip_low e

theorem after_phase {i : Int} {t : Real} (h : le (mark (i+1)) (triple t)) :
    phaseAt i t = mark 1 := by
  have e := shift_mono (-i) h
  rw [shift_mark, show i + 1 + -i = 1 by omega] at e
  exact clip_high e

def sweep {G : List (Rule I)} (a : Pose G Real) (t : Real) : Pose G Real :=
  makePose (F := G) (back (phaseAt 0 t) (plates a))
    (fun r => tween (phaseAt 2 t) (across a r) (row G 1 (plates a) r))
    (fun r => tween (phaseAt 1 t) (height a r) (row G 2 (plates a) r))

theorem back_zero (h : ∀ i, Stroke (z i)) : back (mark 0) z = z :=
  funext fun i => tween_zero (h i) (clip_stroke _)

theorem back_one (h : ∀ i, Stroke (z i)) : back (mark 1) z = seat ∘ z :=
  funext fun i => tween_one (h i) (clip_stroke _)

include inj num short in
theorem sweep_legal {a : Pose F Real} (h : Fits code N F a) (t : Real) :
    Fits code N F (sweep a t) := by
  have w := read_pose inj num short h
  have start (i : Int) (b : le (triple t) (mark i)) (r : Fin F.length) (k : Nat) :
      tween (phaseAt i t) (across a r) (row F k (plates a) r) = across a r := by
    rw [before_phase b]
    exact tween_zero (w.across r) (signal_stroke _ _ _)
  rcases total (triple t) (mark 1) with early | middle
  · have h2 := start 2 (le_trans early (mark_le (by decide)))
    have h1 (r : Fin F.length) :
        tween (phaseAt 1 t) (height a r) (row F 2 (plates a) r) = height a r := by
      rw [before_phase early]
      exact tween_zero (w.height r) (signal_stroke _ _ _)
    unfold sweep
    simp only [h1, h2]
    exact stage1_legal inj num short h _
  have e0 : phaseAt 0 t = mark 1 := after_phase middle
  unfold sweep
  rw [e0, back_one w.plate]
  rcases total (triple t) (mark 2) with mid | late
  · simp only [start 2 mid]
    exact stage2_legal inj num short h _
  · have h1 (r : Fin F.length) :
        tween (phaseAt 1 t) (height a r) (row F 2 (plates a) r) = row F 2 (plates a) r := by
      rw [show phaseAt 1 t = mark 1 from after_phase late]
      exact tween_one (w.height r) (signal_stroke _ _ _)
    simp only [h1]
    exact stage3_legal inj num short h _

include inj num short in
theorem sweep_zero {a : Pose F Real} (h : Fits code N F a) : sweep a (mark 0) = a := by
  have w := read_pose inj num short h
  have ph (i : Int) (hi : 0 ≤ i) : phaseAt i (mark 0) = mark 0 :=
    before_phase (by rw [triple_mark]; exact mark_le (by omega))
  unfold sweep
  rw [ph 0 (by decide), ph 1 (by decide), ph 2 (by decide), back_zero w.plate]
  have r1 (r : Fin F.length) :=
    tween_zero (w.across r) (signal_stroke (F.get r) 1 (plates a))
  have r2 (r : Fin F.length) :=
    tween_zero (w.height r) (signal_stroke (F.get r) 2 (plates a))
  simp only [row, r1, r2]
  exact (confined inj num short h).1.symm

include inj num short in
theorem sweep_one {a : Pose F Real} (h : Fits code N F a) :
    sweep a (mark 1) = lift F (plates a) := by
  have w := read_pose inj num short h
  have ph (i : Int) (hi : i ≤ 2) : phaseAt i (mark 1) = mark 1 :=
    after_phase (by rw [triple_mark]; exact mark_le (by omega))
  unfold sweep
  rw [ph 0 (by decide), ph 1 (by decide), ph 2 (by decide), back_one w.plate]
  have r1 (r : Fin F.length) :=
    tween_one (w.across r) (signal_stroke (F.get r) 1 (plates a))
  have r2 (r : Fin F.length) :=
    tween_one (w.height r) (signal_stroke (F.get r) 2 (plates a))
  simp only [lift, row, r1, r2]
  rfl


/-! ## Joint continuity and the result -/

def BitsTend (D : Filter J) (x : J → I → Real) (z : I → Real) :=
  ∀ i, Tend D (fun j => x j i) (z i)

def PoseTend {G : List (Rule I)} (D : Filter J) (x : J → Pose G Real) (a : Pose G Real) :=
  ∀ p d, Tend D (fun j => x j p d) (a p d)

theorem PoseTend.read {G : List (Rule I)} {x : J → Pose G Real} {a : Pose G Real}
    (h : PoseTend D x a) : BitsTend D (fun j => plates (x j)) (plates a) :=
  fun i => h (some (.inl i)) .second

theorem tend_pose {G : List (Rule I)} {x : J → I → Real} {z : I → Real}
    {u v : J → Fin G.length → Real} {p q : Fin G.length → Real}
    (hx : BitsTend D x z) (hu : BitsTend D u p) (hv : BitsTend D v q) :
    PoseTend D (fun j => makePose (F := G) (x j) (u j) (v j)) (makePose (F := G) z p q) := by
  intro b d
  cases b with
  | none => exact tend_const _
  | some b =>
    cases b with
    | inl i => cases d <;> first | exact tend_const _ | exact hx i
    | inr r => cases d <;> first | exact tend_const _ | exact hu r | exact hv r

theorem tend_lift {G : List (Rule I)} {x : J → I → Real} {z : I → Real}
    (h : BitsTend D x z) : PoseTend D (fun j => lift G (x j)) (lift G z) :=
  tend_pose (fun i => (h i).seated) (fun _ => tend_signal _ _ h) (fun _ => tend_signal _ _ h)

theorem tend_back {x : J → I → Real} {z : I → Real} {u : J → Real} {t : Real}
    (h : BitsTend D x z) (ht : Tend D u t) :
    BitsTend D (fun j => back (u j) (x j)) (back t z) :=
  fun i => ht.tweened (h i) (h i).seated

theorem tend_sweep {G : List (Rule I)} {x : J → Pose G Real} {a : Pose G Real}
    {u : J → Real} {t : Real} (h : PoseTend D x a) (ht : Tend D u t) :
    PoseTend D (fun j => sweep (x j) (u j)) (sweep a t) := by
  have ph (i : Int) : Tend D (fun j => phaseAt i (u j)) (phaseAt i t) :=
    (ht.triples.shifted _).clipped
  exact tend_pose (tend_back h.read (ph 0))
    (fun r => (ph 2).tweened (h (some (.inr r)) .first) (tend_signal _ _ h.read))
    (fun r => (ph 1).tweened (h (some (.inr r)) .third) (tend_signal _ _ h.read))

/-- An inverse up to homotopy for the actual projection onto all plate coordinates.
Both homotopies use [0,1]. Continuity is proved on the ambient product spaces. -/
structure Inverse (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H)))
    (s : (V ⊕ H → Real) → Pose F Real)
    (B : Real → (V ⊕ H → Real) → V ⊕ H → Real)
    (K : Pose F Real → Real → Pose F Real) : Prop where
  project : ∀ a : Pose F Real, Fits code N F a → Cubes F (plates a)
  put : ∀ z : V ⊕ H → Real, Cubes F z → Fits code N F (s z)
  on_bits : ∀ z : V ⊕ H → Real, Cubes F z →
    B (mark 0) z = z ∧ B (mark 1) z = plates (s z) ∧ ∀ t, Stroke t → Cubes F (B t z)
  on_poses : ∀ a : Pose F Real, Fits code N F a →
    K a (mark 0) = a ∧ K a (mark 1) = s (plates a) ∧ ∀ t, Stroke t → Fits code N F (K a t)
  read_cont : ∀ {J : Type} {D : Filter J} {x a},
    PoseTend (G := F) D x a → BitsTend D (fun j => plates (x j)) (plates a)
  put_cont : ∀ {J : Type} {D : Filter J} {x z},
    BitsTend D x z → PoseTend D (fun j => s (x j)) (s z)
  bits_cont : ∀ {J : Type} {D : Filter J} {x z u t},
    BitsTend D x z → Tend D u t → BitsTend D (fun j => B (u j) (x j)) (B t z)
  poses_cont : ∀ {J : Type} {D : Filter J} {x a u t},
    PoseTend D x a → Tend D u t → PoseTend D (fun j => K (x j) (u j)) (K a t)

include inj num short in
/-- **The plate reading of the continuous solid box is a homotopy equivalence
onto the entire legal cubical complex.** -/
theorem plate_equivalence : Inverse code N F (lift F) back sweep where
  project := fun _ h => (read_pose inj num short h).project
  put := fun _ h => lift_legal inj num short h
  on_bits := fun _ h => ⟨back_zero h.1, back_one h.1, fun t _ => back_legal t h⟩
  on_poses := fun _ h => ⟨sweep_zero inj num short h, sweep_one inj num short h,
    fun t _ => sweep_legal inj num short h t⟩
  read_cont := fun h => h.read
  put_cont := fun h => tend_lift h
  bits_cont := fun h t => tend_back h t
  poses_cont := fun h t => tend_sweep h t

/-- Every plate already at a stop stays there during the entire homotopy. -/
theorem stop_fixed {G : List (Rule I)} {a : Pose G Real} (t : Real) {i : I} {d : Bool}
    (h : plates a i = stopAt d) : plates (sweep a t) i = stopAt d :=
  back_fix _ h

/-! ## Holding all plates still

The inverse above is continuous across different readings and slightly moves the
plates. For one fixed reading we can contract all of its rod choices in place.
-/

/-- Choose a safe corner on a row that can be reached by vertical motion
from every legal point of this rod square. -/
theorem common_row {G : List (Rule I)} (h : Cubes G z) (hc : c ∈ G)
    (small : c.length ≤ 3) :
    ∃ w : Bool × Bool, Safe c z (stopAt w.1) (stopAt w.2) ∧
      ∀ u v, Safe c z u v → Safe c z u (stopAt w.2) := by
  obtain ⟨ne, pinned⟩ := Cubes.choice_on_face h hc small
  by_cases ht : Sharp c → Pinned c z 2
  · have top (u : Real) : Safe c z u (stopAt true) := by
      refine ⟨ne, fun sh p q _ hq => ?_⟩
      rw [← stop_corner.mp hq]
      exact ht sh
    exact ⟨(false, true), top _, fun u _ _ => top u⟩
  · have sh : Sharp c := Classical.byContradiction fun no => ht fun a => absurd a no
    have down (u v : Real) (hv : Safe c z u v) : Safe c z u (stopAt false) := by
      have eq : v = stopAt false := Classical.byContradiction fun no =>
        ht fun s => hv.2 s _ true (some_corner u).choose_spec no
      exact eq ▸ hv
    rcases pinned sh with h0 | h1 | h2
    · refine ⟨(false, false), ⟨ne, fun _ p q hp hq => ?_⟩, down⟩
      rw [← stop_corner.mp hp, ← stop_corner.mp hq]
      exact h0
    · refine ⟨(true, false), ⟨ne, fun _ p q hp hq => ?_⟩, down⟩
      rw [← stop_corner.mp hp, ← stop_corner.mp hq]
      exact h1
    · exact absurd (fun _ => h2) ht

theorem to_corner {p q : Real} (target : Safe c z p q)
    (reach : ∀ u v, Safe c z u v → Safe c z u q) (hp : Stroke p) (hq : Stroke q)
    (ha : Stroke a) (hb : Stroke b) (old : Safe c z a b) (t : Real) :
    Safe c z (tween (phaseAt 1 t) a p) (tween (phaseAt 0 t) b q) := by
  have row := reach _ _ old
  rcases total (triple t) (mark 1) with e | e
  · rw [before_phase e, tween_zero ha hp]
    exact ⟨old.1, fun sh i j hi hj =>
      (tween_corner hj).elim (old.2 sh i j hi) (row.2 sh i j hi)⟩
  · rw [show phaseAt 0 t = mark 1 from after_phase e, tween_one hb hq]
    exact change_across _ row target

def settle {G : List (Rule I)} (z : I → Real) (w : Fin G.length → Bool × Bool)
    (a : Pose G Real) (t : Real) :=
  makePose (F := G) z
    (fun r => tween (phaseAt 1 t) (across a r) (stopAt (w r).1))
    (fun r => tween (phaseAt 0 t) (height a r) (stopAt (w r).2))

include inj num short in
/-- The reading is onto, and over every reading the possible arrangements
contract with the plates completely still. The center is fixed as well. -/
theorem fiber_contracts {z : V ⊕ H → Real} (h : Cubes F z) :
    ∃ (center : Pose F Real) (C : Pose F Real → Real → Pose F Real),
      Fits code N F center ∧ plates center = z ∧
      (∀ t, C center t = center) ∧
      (∀ a, Fits code N F a → plates a = z →
        C a (mark 0) = a ∧ C a (mark 1) = center ∧
        ∀ t, Stroke t → Fits code N F (C a t) ∧ plates (C a t) = z) ∧
      (∀ {J : Type} {D : Filter J} {x a u t},
        PoseTend D x a → Tend D u t → PoseTend D (fun j => C (x j) (u j)) (C a t)) := by
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun r : Fin F.length =>
    common_row h (List.get_mem F r.val r.isLt) (short _ (List.get_mem F r.val r.isLt))
  let m := makePose (F := F) z (fun r => stopAt (w r).1) (fun r => stopAt (w r).2)
  refine ⟨m, settle z w, place_pose inj num short
    ⟨h.1, fun _ => stop_stroke _, fun _ => stop_stroke _, fun r => (hw r).1⟩,
    rfl, ?_, ?_, ?_⟩
  · intro t
    simp only [m, settle, across, height, makePose, tween_same]
  · intro a ha e
    have v := read_pose inj num short ha
    rw [e] at v
    refine ⟨?_, ?_, fun t _ => ⟨?_, rfl⟩⟩
    · have ph (i : Int) (hi : 0 ≤ i) : phaseAt i (mark 0) = mark 0 :=
        before_phase (by rw [triple_mark]; exact mark_le (by omega))
      simp only [settle, ph 0 (by decide), ph 1 (by decide),
        fun r => tween_zero (v.across r) (stop_stroke (w r).1),
        fun r => tween_zero (v.height r) (stop_stroke (w r).2)]
      rw [← e]
      exact (confined inj num short ha).1.symm
    · have ph (i : Int) (hi : i ≤ 2) : phaseAt i (mark 1) = mark 1 :=
        after_phase (by rw [triple_mark]; exact mark_le (by omega))
      simp only [settle, m, ph 0 (by decide), ph 1 (by decide),
        fun r => tween_one (v.across r) (stop_stroke (w r).1),
        fun r => tween_one (v.height r) (stop_stroke (w r).2)]
    · exact place_pose inj num short
        ⟨h.1, fun r => tween_stroke _ (v.across r) (stop_stroke _),
          fun r => tween_stroke _ (v.height r) (stop_stroke _),
          fun r => to_corner (hw r).1 (hw r).2 (stop_stroke _) (stop_stroke _)
            (v.across r) (v.height r) (v.fits r) t⟩
  · intro J D x a u t p ht
    have ph (i : Int) : Tend D (fun j => phaseAt i (u j)) (phaseAt i t) :=
      (ht.triples.shifted _).clipped
    exact tend_pose (fun _ => tend_const _)
      (fun r => (ph 1).tweened (p (some (.inr r)) .first) (tend_const _))
      (fun r => (ph 0).tweened (p (some (.inr r)) .third) (tend_const _))

end
end PlateHomotopy
#print axioms PlateHomotopy.plate_equivalence
#print axioms PlateHomotopy.stop_fixed
#print axioms PlateHomotopy.fiber_contracts
