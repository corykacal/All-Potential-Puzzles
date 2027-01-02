import PlateHomotopy

/-!
# Solution classes in the solid box

A path between any two full arrangements includes its rod positions. Even when
those arrangements are different from the poses chosen by the homotopy inverse,
they stay fixed throughout a deformation. This file proves both directions of
the path comparison and realizes every plate path up to relative homotopy.

The two closed intervals of time used for the endpoints let the rods adjust.
During the middle interval of time, a sweep all the way to its end depends only
on the plates. The same construction works continuously for a family of paths.
-/

namespace PlatePaths
open GridMotion GridMotion.Line GridMotion.Continuum SlidingPlates PlatesOnRods PlateHomotopy
noncomputable section

variable {X I J V H : Type}

/-- A legal subset of a product space and convergence in the ambient space. -/
structure Region (X : Type) where
  legal : X → Prop
  tends : {J : Type} → Filter J → (J → X) → X → Prop

def plateSpace (F : List (Rule I)) : Region (I → Real) :=
  ⟨Cubes F, BitsTend⟩

def boxSpace (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) :
    Region (Pose F Real) := ⟨Fits code N F, PoseTend⟩

/-- We use continuous extensions to the whole time line. Only [0,1] is
tested for legality. Any continuous path on [0,1] extends by waiting. -/
structure Path (R : Region X) (a b : X) (p : Real → X) : Prop where
  start : p (mark 0) = a
  finish : p (mark 1) = b
  legal : ∀ t, Stroke t → R.legal (p t)
  cont : ∀ {J : Type} {D : Filter J} {x t}, Tend D x t → R.tends D (fun j => p (x j)) (p t)

/-- A continuous square. The first parameter compares the paths, the second
runs along them. The left and right endpoints are fixed separately. -/
def Same (R : Region X) (a b : X) (p q : Real → X) : Prop :=
  ∃ h : Real → Real → X,
    (∀ s, Stroke s → h s (mark 0) = a ∧ h s (mark 1) = b) ∧
    (∀ t, Stroke t → h (mark 0) t = p t ∧ h (mark 1) t = q t) ∧
    (∀ s t, Stroke s → Stroke t → R.legal (h s t)) ∧
    (∀ {J : Type} {D : Filter J} {x y s t}, Tend D x s → Tend D y t →
      R.tends D (fun j => h (x j) (y j)) (h s t))

theorem first : Stroke (mark 0 : Real) := stop_stroke false
theorem last : Stroke (mark 1 : Real) := stop_stroke true

/-- The middle third runs through the given path. The two end thirds keep
the time at an endpoint, increasing and then decreasing the sweep parameter. -/
def middle (t : Real) := phaseAt 1 t
def cap (t : Real) := lower (phaseAt 0 t) (shift (neg (phaseAt 2 t)) 1)

theorem ends (t : Real) :
    middle t = mark 0 ∨ middle t = mark 1 ∨ cap t = mark 1 := by
  rcases total (triple t) (mark 1) with l | l
  · exact .inl (before_phase l)
  rcases total (triple t) (mark 2) with r | r
  · right; right
    rw [cap, show phaseAt 0 t = mark 1 from after_phase l, before_phase r,
      neg_mark, shift_mark]
    exact low_left (le_self _)
  · exact .inr (.inl (after_phase r))

theorem middle_stop (b : Bool) : middle (stopAt b) = stopAt b := seat_stop b

theorem cap_zero : cap (mark 0) = mark 0 := by
  have h (i : Int) (w : 0 ≤ i) : phaseAt i (mark 0) = mark 0 :=
    before_phase (by rw [triple_mark]; exact mark_le (by omega))
  rw [cap, h 0 (by decide), h 2 (by decide), neg_mark, shift_mark]
  exact low_left (mark_le (by decide))

theorem cap_one : cap (mark 1) = mark 0 := by
  have h (i : Int) (w : i ≤ 2) : phaseAt i (mark 1) = mark 1 :=
    after_phase (by rw [triple_mark]; exact mark_le (by omega))
  rw [cap, h 0 (by decide), h 2 (by decide), neg_mark, shift_mark]
  exact low_right (mark_le (by decide))

theorem middle_stroke (t : Real) : Stroke (middle t) := clip_stroke _

variable {D : Filter J} {x y : J → Real} {s t : Real}

theorem tend_phase (h : Tend D x t) (i : Int) :
    Tend D (fun j => phaseAt i (x j)) (phaseAt i t) := (h.triples.shifted _).clipped

theorem tend_mid (h : Tend D x t) : Tend D (fun j => middle (x j)) (middle t) :=
  tend_phase h 1

theorem tend_cap (h : Tend D x t) : Tend D (fun j => cap (x j)) (cap t) :=
  (tend_phase h 0).low ((tend_phase h 2).negative.shifted 1)


theorem mid_zero : middle (mark 0) = mark 0 := middle_stop false
theorem mid_one : middle (mark 1) = mark 1 := middle_stop true

theorem cap_stroke (t : Real) : Stroke (cap t) := by
  have h : Stroke (phaseAt 0 t) := clip_stroke _
  have k : Stroke (phaseAt 2 t) := clip_stroke _
  have w := shift_mono 1 (neg_le k.2)
  rw [neg_mark, shift_mark] at w
  refine ⟨?_, le_trans (low_le_left _ _) h.2⟩
  rcases total (phaseAt 0 t) (shift (neg (phaseAt 2 t)) 1) with e | e
  · rw [cap, low_left e]; exact h.1
  · rw [cap, low_right e]; exact w

/-- Put a path on a shorter time interval while keeping its two endpoints. -/
def clock (u t : Real) := tween u t (middle t)
def depth (u t : Real) := lower u (cap t)

theorem clock_zero (u : Real) : clock u (mark 0) = mark 0 := by
  rw [clock, mid_zero, tween_same]

theorem clock_one (u : Real) : clock u (mark 1) = mark 1 := by
  rw [clock, mid_one, tween_same]

theorem clock_start (ht : Stroke t) : clock (mark 0) t = t :=
  tween_zero ht (middle_stroke t)

theorem clock_end (ht : Stroke t) : clock (mark 1) t = middle t :=
  tween_one ht (middle_stroke t)

theorem depth_start (t : Real) : depth (mark 0) t = mark 0 :=
  low_left (cap_stroke t).1

theorem depth_end (t : Real) : depth (mark 1) t = cap t :=
  low_right (cap_stroke t).2

theorem depth_zero (hs : Stroke s) : depth s (mark 0) = mark 0 := by
  rw [depth, cap_zero, low_right hs.1]

theorem depth_one (hs : Stroke s) : depth s (mark 1) = mark 0 := by
  rw [depth, cap_one, low_right hs.1]

theorem clock_stroke (u : Real) (ht : Stroke t) : Stroke (clock u t) :=
  tween_stroke u ht (middle_stroke t)

theorem tend_clock (h : Tend D x s) (k : Tend D y t) :
    Tend D (fun j => clock (x j) (y j)) (clock s t) := h.tweened k (tend_mid k)

theorem tend_depth (h : Tend D x s) (k : Tend D y t) :
    Tend D (fun j => depth (x j) (y j)) (depth s t) := h.low (tend_cap k)

/-! ## Sweeping from a possibly incompatible choice of rods -/

variable {F : List (Rule (V ⊕ H))} {code : V ⊕ H → Nat} {N : Nat}
  {a b : Pose F Real} {z : V ⊕ H → Real}
  (inj : ∀ i j, code i = code j → i = j) (num : ∀ i, code i < N)
  (short : ∀ c, c ∈ F → c.length ≤ 3)

/-- Auxiliary rod settings run from a to b while the plates read z. They may
be illegal in the interior. Only the result of the sweep is used there. -/
def fill {G : List (Rule I)} (a b : Pose G Real) (z : I → Real) (s : Real) : Pose G Real :=
  makePose (F := G) z (fun r => tween s (across a r) (across b r))
    (fun r => tween s (height a r) (height b r))

theorem tend_fill {G : List (Rule I)} {p q : J → Pose G Real} {a b : Pose G Real}
    {z : I → Real} {u : J → I → Real} (hp : PoseTend D p a) (hq : PoseTend D q b)
    (hz : BitsTend D u z) (h : Tend D x s) :
    PoseTend D (fun j => fill (p j) (q j) (u j) (x j)) (fill a b z s) :=
  tend_pose hz
    (fun r => h.tweened (hp (some (.inr r)) .first) (hq (some (.inr r)) .first))
    (fun r => h.tweened (hp (some (.inr r)) .third) (hq (some (.inr r)) .third))

include inj num short in
theorem fill_left (ha : Fits code N F a) (hb : Fits code N F b) :
    fill a b (plates a) (mark 0) = a := by
  have u := read_pose inj num short ha
  have v := read_pose inj num short hb
  have r1 r := tween_zero (u.across r) (v.across r)
  have r2 r := tween_zero (u.height r) (v.height r)
  simp only [fill, r1, r2]
  exact (confined inj num short ha).1.symm

include inj num short in
theorem fill_right (ha : Fits code N F a) (hb : Fits code N F b) :
    fill a b (plates b) (mark 1) = b := by
  have u := read_pose inj num short ha
  have v := read_pose inj num short hb
  have r1 r := tween_one (u.across r) (v.across r)
  have r2 r := tween_one (u.height r) (v.height r)
  simp only [fill, r1, r2]
  exact (confined inj num short hb).1.symm

include inj num short in
theorem fill_same (ha : Fits code N F a) (s : Real) :
    fill a a (plates a) s = a := by
  simp only [fill, tween_same]
  exact (confined inj num short ha).1.symm

include inj num short in
/-- At the end of a sweep the original rod coordinates are immaterial.
This equation does not require the auxiliary setting itself to fit. -/
theorem full_sweep (ha : Fits code N F a) (hb : Fits code N F b) (hz : Cubes F z) (s : Real) :
    sweep (fill a b z s) (mark 1) = lift F z := by
  have u := read_pose inj num short ha
  have v := read_pose inj num short hb
  have ph (i : Int) (hi : i ≤ 2) : phaseAt i (mark 1) = mark 1 :=
    after_phase (by rw [triple_mark]; exact mark_le (by omega))
  have r1 (r : Fin F.length) := tween_one (tween_stroke s (u.across r) (v.across r))
    (signal_stroke (F.get r) 1 z)
  have r2 (r : Fin F.length) := tween_one (tween_stroke s (u.height r) (v.height r))
    (signal_stroke (F.get r) 2 z)
  have P : plates (fill a b z s) = z := rfl
  unfold sweep
  rw [P, ph 0 (by decide), ph 1 (by decide), ph 2 (by decide), back_one hz.1]
  simp only [row, across, height, fill, makePose] at r1 r2 ⊢
  simp only [r1, r2]
  rfl

/-! ## Surjectivity on solution classes -/

def realize {G : List (Rule I)} (a b : Pose G Real) (p : Real → I → Real) (t : Real) :=
  sweep (fill a b (p (middle t)) (middle t)) (cap t)

include inj num short in
/-- Every continuous plate path has a representative between the two prescribed
solid arrangements. It need only agree up to a deformation fixing both ends. -/
theorem every_class (ha : Fits code N F a) (hb : Fits code N F b)
    {p : Real → V ⊕ H → Real} (hp : Path (plateSpace F) (plates a) (plates b) p) :
    Path (boxSpace code N F) a b (realize a b p) ∧
    Same (plateSpace F) (plates a) (plates b) p (plates ∘ realize a b p) := by
  constructor
  · constructor
    · rw [realize, mid_zero, hp.start, fill_left inj num short ha hb,
        cap_zero, sweep_zero inj num short ha]
    · rw [realize, mid_one, hp.finish, fill_right inj num short ha hb,
        cap_one, sweep_zero inj num short hb]
    · intro t _
      unfold realize
      rcases ends t with h | h | h
      · rw [h, hp.start, fill_left inj num short ha hb]
        exact sweep_legal inj num short ha _
      · rw [h, hp.finish, fill_right inj num short ha hb]
        exact sweep_legal inj num short hb _
      · have m : Cubes F (p (middle t)) := hp.legal _ (middle_stroke t)
        rw [h, full_sweep inj num short ha hb m]
        exact lift_legal inj num short m
    · intro J D u t h
      exact tend_sweep (tend_fill (fun _ _ => tend_const _) (fun _ _ => tend_const _)
        (hp.cont (tend_mid h)) (tend_mid h)) (tend_cap h)
  · refine ⟨fun s t => back (phaseAt 0 (depth s t)) (p (clock s t)), ?_, ?_, ?_, ?_⟩
    · intro s hs
      have e : phaseAt 0 (mark 0) = mark 0 :=
        before_phase (by rw [triple_mark]; exact le_self _)
      dsimp only
      rw [clock_zero, clock_one, depth_zero hs, depth_one hs, e,
        back_zero (show Cubes F _ from hp.legal _ first).1,
        back_zero (show Cubes F _ from hp.legal _ last).1]
      exact ⟨hp.start, hp.finish⟩
    · intro t ht
      have e : phaseAt 0 (mark 0) = mark 0 :=
        before_phase (by rw [triple_mark]; exact le_self _)
      dsimp only
      rw [depth_start, depth_end, e, clock_start ht, clock_end ht,
        back_zero (show Cubes F _ from hp.legal _ ht).1]
      exact ⟨rfl,rfl⟩
    · exact fun _ _ _ ht => back_legal _ (hp.legal _ (clock_stroke _ ht))
    · exact fun h k => tend_back (hp.cont (tend_clock h k)) (tend_phase (tend_depth h k) _)


/-! ## Detecting equality of solution classes -/

variable {p q : Real → Pose F Real}

include inj num short in
theorem read_path (hp : Path (boxSpace code N F) a b p) :
    Path (plateSpace F) (plates a) (plates b) (plates ∘ p) where
  start := congrArg plates hp.start
  finish := congrArg plates hp.finish
  legal := fun t ht => (read_pose inj num short (hp.legal t ht)).project
  cont := fun h => PoseTend.read (hp.cont h)

include inj num short in
theorem read_same (h : Same (boxSpace code N F) a b p q) :
    Same (plateSpace F) (plates a) (plates b) (plates ∘ p) (plates ∘ q) := by
  obtain ⟨f, e, d, l, c⟩ := h
  exact ⟨fun s t => plates (f s t),
    fun s hs => ⟨congrArg plates (e s hs).1, congrArg plates (e s hs).2⟩,
    fun t ht => ⟨congrArg plates (d t ht).1, congrArg plates (d t ht).2⟩,
    fun s t hs ht => (read_pose inj num short (l s t hs ht)).project,
    fun h k => PoseTend.read (c h k)⟩

/-- From a deformation of readings to a deformation of the full paths.
In the middle third of s we use the given square, with time for a sweep at
each end of each path. In the outer thirds we introduce and remove the pauses.
At the boundary the two given physical paths appear without reparametrization. -/
def restore {G : List (Rule I)} (p q : Real → Pose G Real) (f : Real → Real → I → Real)
    (s t : Real) : Pose G Real :=
  let v := clock (cap s) t
  sweep (fill (p v) (q v) (f (middle s) v) (middle s)) (depth (cap s) t)

include inj num short in
theorem path_classes (hp : Path (boxSpace code N F) a b p)
    (hq : Path (boxSpace code N F) a b q) :
    Same (boxSpace code N F) a b p q ↔
      Same (plateSpace F) (plates a) (plates b) (plates ∘ p) (plates ∘ q) := by
  refine ⟨read_same inj num short, ?_⟩
  rintro ⟨f, e, d, l, c⟩
  have A : Fits code N F a := hp.start ▸ hp.legal _ first
  have B : Fits code N F b := hp.finish ▸ hp.legal _ last
  have P (t) (ht : Stroke t) : Fits code N F (p t) := hp.legal t ht
  have Q (t) (ht : Stroke t) : Fits code N F (q t) := hq.legal t ht
  refine ⟨restore p q f, ?_, ?_, ?_, ?_⟩
  · intro s _
    obtain ⟨u,v⟩ := e _ (middle_stroke s)
    simp only [restore, clock_zero, clock_one, u, v, hp.start, hp.finish, hq.start, hq.finish,
      depth_zero (cap_stroke s), depth_one (cap_stroke s), fill_same inj num short A,
      fill_same inj num short B, sweep_zero inj num short A, sweep_zero inj num short B, and_self]
  · intro t ht
    obtain ⟨u,v⟩ := d _ ht
    simp only [Function.comp_apply] at u v
    simp only [restore, cap_zero, cap_one, mid_zero, mid_one, clock_start ht, depth_start, u, v,
      fill_left inj num short (P _ ht) (Q _ ht), fill_right inj num short (P _ ht) (Q _ ht),
      sweep_zero inj num short (P _ ht), sweep_zero inj num short (Q _ ht), and_self]
  · intro s t _ ht
    have ht' := clock_stroke (cap s) ht
    obtain ⟨u,v⟩ := d _ ht'
    simp only [Function.comp_apply] at u v
    dsimp only [restore]
    rcases ends s with m | m | m
    · rw [m, u, fill_left inj num short (P _ ht') (Q _ ht')]
      exact sweep_legal inj num short (P _ ht') _
    · rw [m, v, fill_right inj num short (P _ ht') (Q _ ht')]
      exact sweep_legal inj num short (Q _ ht') _
    · rw [m, clock_end ht, depth_end]
      rcases ends t with n | n | n
      · rw [n, hp.start, hq.start, (e _ (middle_stroke s)).1, fill_same inj num short A]
        exact sweep_legal inj num short A _
      · rw [n, hp.finish, hq.finish, (e _ (middle_stroke s)).2, fill_same inj num short B]
        exact sweep_legal inj num short B _
      · have Z : Cubes F (f (middle s) (middle t)) := l _ _ (middle_stroke s) (middle_stroke t)
        rw [n, full_sweep inj num short (P _ (middle_stroke t)) (Q _ (middle_stroke t)) Z]
        exact lift_legal inj num short Z
  · intro J D x y s t h k
    have v := tend_clock (tend_cap h) k
    exact tend_sweep (tend_fill (hp.cont v) (hq.cont v) (c (tend_mid h) v) (tend_mid h))
      (tend_depth (tend_cap h) k)


include inj num short in
/-- A based loop contracts exactly when its reading does. The basepoint
is an arbitrary legal arrangement, including its chosen rod positions. -/
theorem loop_contracts (hp : Path (boxSpace code N F) a a p) :
    Same (boxSpace code N F) a a p (fun _ => a) ↔
    Same (plateSpace F) (plates a) (plates a) (plates ∘ p) (fun _ => plates a) := by
  have A : Fits code N F a := hp.start ▸ hp.legal _ first
  have const : Path (boxSpace code N F) a a (fun _ => a) :=
    ⟨rfl, rfl, fun _ _ => A, fun _ _ _ => tend_const _⟩
  exact path_classes inj num short hp const

#print axioms read_path
#print axioms every_class
#print axioms path_classes
#print axioms loop_contracts

end
end PlatePaths
