import GridMotion
import PlatesOnRods

/-!
# Sliding plates and rods

The continuous legal space of the unit-cube box is itself cubical. The order of
the coordinates matters. A plate moves along the second axis. A rod moves along
the first and third axes. Rounding in a direction has to be shared by all parts
on that axis. This is enough to check any one literal against any one rod corner.

The wall is fixed. All translations are tested, simultaneous motion is allowed,
and touching is allowed. Turning and small gaps are separate questions.
-/

namespace SlidingPlates
open GridMotion GridMotion.Line GridMotion.Continuum PlatesOnRods

variable {T A P I V H : Type} [Continuum T]

/-! ## Unit cells on a continuous line -/

/-- Round down or up. -/
def snapTo (b : Bool) (t : T) : Int :=
  if b then -whole (neg t) else whole t

theorem snap_zero (b : Bool) : snapTo b (zero : T) = 0 := by
  cases b <;> simp [snapTo, neg_zero, whole_zero]

theorem snap_shift (b : Bool) (t : T) (k : Int) :
    snapTo b (shift t k) = snapTo b t + k := by
  cases b <;> simp [snapTo, neg_shift, whole_shift] <;> omega

theorem snap_mark (b : Bool) (k : Int) : snapTo b (mark k : T) = k := by
  rw [mark, snap_shift, snap_zero, Int.zero_add]

theorem snap_mono (b : Bool) {s t : T} (h : le s t) : snapTo b s ≤ snapTo b t := by
  cases b
  · exact whole_mono h
  · exact Int.neg_le_neg (whole_mono (neg_le h))

theorem lower_bound (t : T) : le (mark (snapTo false t)) t := floor_le t

theorem upper_bound (t : T) : le t (mark (snapTo true t)) := by
  have h := neg_le (show le (mark (whole (neg t))) (neg t) from floor_le (neg t))
  rw [neg_neg, neg_mark] at h
  exact h

theorem bounds_equal {t : T} {n : Int} (h : snapTo false t = n) (k : snapTo true t = n) :
    t = mark n :=
  antisymm (k ▸ upper_bound t) (h ▸ lower_bound t)

/-- A single rounding choice per axis preserves every integer separation on it. -/
theorem axis_clear {shape : P → (A → Int) → Prop} {a : P → A → T}
    (ok : Legal (solids shape) a) (which : A → Bool) :
    PlatesOnRods.Clear shape (fun p x => snapTo (which x) (a p x)) := by
  intro p q c d ne cp dq eq
  obtain ⟨x, lx | rx⟩ := legal_solids.mp ok p q c d ne cp dq
  · have h := snap_mono (which x) lx
    rw [snap_shift, snap_shift] at h
    have hq := eq x
    dsimp only at hq
    omega
  · have h := snap_mono (which x) rx
    rw [snap_shift, snap_shift] at h
    have hq := eq x
    dsimp only at hq
    omega

/-- Two overlapping open unit intervals have a common integer among the
floors and ceilings of their left ends. -/
theorem common_integer {s t : T} (h : ¬ le (shift s 1) t) (k : ¬ le (shift t 1) s) :
    ∃ a b, snapTo a s = snapTo b t := by
  have meet : ∀ u v : T, ¬ le (shift u 1) v → snapTo false v ≤ snapTo true u := by
    intro u v no
    refine Int.le_of_lt_add_one (Int.not_le.mp fun bad => no ?_)
    have up := shift_mono 1 (upper_bound u)
    rw [shift_mark] at up
    exact le_trans up (le_trans (mark_le bad) (lower_bound v))
  have tight : ∀ u : T, snapTo true u ≤ snapTo false u + 1 := by
    intro u
    have hu : le u (mark (snapTo false u + 1)) := by
      refine (total _ _).resolve_right fun b => ?_
      have z := snap_mono false b
      rw [snap_mark] at z
      omega
    have z := snap_mono true hu
    rwa [snap_mark] at z
  have := meet s t h
  have := meet t s k
  have := tight s
  have := tight t
  rcases Int.lt_trichotomy (snapTo false s) (snapTo false t) with e | e | e
  · exact ⟨true, false, by omega⟩
  · exact ⟨false, false, e⟩
  · exact ⟨false, true, by omega⟩

open Classical in
/-- All independently rounded corners being clear suffices for arbitrary cube solids.
The converse will use the special geometry of the plate box. -/
theorem legal_of_corners {shape : P → (A → Int) → Prop} {a : P → A → T}
    (ok : ∀ which : P → A → Bool, PlatesOnRods.Clear shape
      (fun p x => snapTo (which p x) (a p x))) : Legal (solids shape) a := by
  apply legal_solids.mpr
  intro p q c d ne cp dq
  refine Classical.byContradiction fun no => ?_
  have eq : ∀ x, ∃ v : Bool × Bool,
      snapTo v.1 (a p x) + c x = snapTo v.2 (a q x) + d x := by
    intro x
    obtain ⟨b, e, h⟩ := common_integer (s := shift (a p x) (c x)) (t := shift (a q x) (d x))
      (fun h => no ⟨x, .inl (by rwa [shift_shift] at h)⟩)
      (fun h => no ⟨x, .inr (by rwa [shift_shift] at h)⟩)
    rw [snap_shift, snap_shift] at h
    exact ⟨(b, e), h⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice eq
  apply ok (fun r x => if r = p then (v x).1 else (v x).2) p q c d ne cp dq
  intro x
  simpa only [if_pos rfl, if_neg (Ne.symm ne)] using hv x

/-! ## The cubical complex of the clauses -/

/-- One unit of travel. -/
def Stroke (t : T) : Prop := le (mark 0) t ∧ le t (mark 1)

def stopAt (b : Bool) : T := mark (bit b)

/-- One of the corners of the smallest face containing t. -/
def Corner (t : T) (b : Bool) : Prop := t ≠ stopAt (!b)

theorem stop_stroke (b : Bool) : Stroke (stopAt b : T) := by
  unfold Stroke stopAt
  have := bit_or b
  exact ⟨mark_le (by omega), mark_le (by omega)⟩

theorem stop_inj {a b : Bool} (h : (stopAt a : T) = stopAt b) : a = b := by
  have e := congrArg (snapTo false) h
  unfold stopAt at e
  rw [snap_mark, snap_mark] at e
  exact bit_inj e

theorem stop_corner {a b : Bool} : Corner (stopAt a : T) b ↔ a = b := by
  unfold Corner
  constructor
  · intro h
    cases a <;> cases b <;> first | rfl | exact absurd rfl h
  · rintro rfl h
    have := stop_inj h
    cases a <;> contradiction

theorem some_corner (t : T) : ∃ b, Corner t b := by
  by_cases ht : t = stopAt true
  · exact ⟨true, ht ▸ stop_corner.mpr rfl⟩
  · exact ⟨false, ht⟩

theorem stroke_of_snap {t : T} (h : ∀ d, snapTo d t = 0 ∨ snapTo d t = 1) : Stroke t := by
  have := h false
  have := h true
  exact ⟨le_trans (mark_le (by omega)) (lower_bound t),
    le_trans (upper_bound t) (mark_le (by omega))⟩

theorem snap_bit {t : T} (ht : Stroke t) (d : Bool) : ∃ b, snapTo d t = bit b := by
  have h := snap_mono d ht.1
  have k := snap_mono d ht.2
  rw [snap_mark] at h k
  exact ⟨_, bit_of (by omega)⟩

theorem corner_iff {t : T} (ht : Stroke t) (b : Bool) :
    Corner t b ↔ ∃ d, snapTo d t = bit b := by
  constructor
  · intro c
    refine Classical.byContradiction fun no => c (bounds_equal ?_ ?_)
    · obtain ⟨a, h⟩ := snap_bit ht false
      have ne : a ≠ b := fun e => no ⟨false, e ▸ h⟩
      cases a <;> cases b <;> first | contradiction | exact h
    · obtain ⟨a, h⟩ := snap_bit ht true
      have ne : a ≠ b := fun e => no ⟨true, e ▸ h⟩
      cases a <;> cases b <;> first | contradiction | exact h
  · rintro ⟨d, h⟩ e
    rw [e, stopAt, snap_mark] at h
    have := bit_inj h
    cases b <;> contradiction

/-- Literal k of c stays true on the entire plate face. -/
def Pinned (c : Rule I) (x : I → T) (k : Nat) : Prop :=
  ∃ l, choice c k = some l ∧ x l.1 = stopAt l.2

/-- Test every corner of one rod against a face of the plates. -/
def Safe (c : Rule I) (x : I → T) (u v : T) : Prop :=
  c ≠ [] ∧ (Sharp c → ∀ p q, Corner u p → Corner v q → Pinned c x (use (p, q)))

/-- The cubical space of all legal settings of the plates, including helper plates. -/
def Cubes (F : List (Rule I)) (x : I → T) : Prop :=
  (∀ i, Stroke (x i)) ∧ ∀ s, (∀ i, Corner (x i) (s i)) → Meets F s

/-- The same space with rods included. -/
structure WithRods (F : List (Rule I)) (x : I → T) (u v : Fin F.length → T) : Prop where
  plate : ∀ i, Stroke (x i)
  across : ∀ r, Stroke (u r)
  height : ∀ r, Stroke (v r)
  fits : ∀ r, Safe (F.get r) x (u r) (v r)

theorem Pinned.holds {x : I → T} {c : Rule I} {k : Nat} (h : Pinned c x k)
    {s : I → Bool} (hs : ∀ i, Corner (x i) (s i)) :
    ∃ l, choice c k = some l ∧ s l.1 = l.2 := by
  obtain ⟨l, hc, e⟩ := h
  have w := hs l.1
  rw [e, stop_corner] at w
  exact ⟨l, hc, w.symm⟩

theorem WithRods.project {F : List (Rule I)} {x : I → T} {u v}
    (a : WithRods F x u v) : Cubes F x := by
  refine ⟨a.plate, fun s hs c member => ?_⟩
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp member
  obtain ⟨p, hp⟩ := some_corner (u r)
  obtain ⟨q, hq⟩ := some_corner (v r)
  exact allowed_holds (w := (p,q)) ⟨(a.fits r).1,
    fun sharp => ((a.fits r).2 sharp p q hp hq).holds hs⟩


/-! ## The actual solid box -/

abbrev Pose (F : List (Rule I)) (T : Type) := Option (I ⊕ Fin F.length) → Axis → T

def makePose {F : List (Rule I)} (x : I → T) (u v : Fin F.length → T) : Pose F T
  | none, _ => zero
  | some (.inl i), .second => x i
  | some (.inr r), .first  => u r
  | some (.inr r), .third  => v r
  | _, _ => zero

def plates {F : List (Rule I)} (a : Pose F T) (i : I) := a (some (.inl i)) .second
def across {F : List (Rule I)} (a : Pose F T) (r : Fin F.length) := a (some (.inr r)) .first
def height {F : List (Rule I)} (a : Pose F T) (r : Fin F.length) := a (some (.inr r)) .third

variable {F : List (Rule (V ⊕ H))} {code : V ⊕ H → Nat} {N : Nat}

/-- No range or guide is imposed. Only the fixed wall and nonoverlap of interiors. -/
def Fits (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (a : Pose F T) : Prop :=
  (∀ x, a none x = zero) ∧ Legal (solids (build code N F).solid) a

variable (inj : ∀ i j, code i = code j → i = j) (num : ∀ i, code i < N)
  (short : ∀ c, c ∈ F → c.length ≤ 3)

include inj num short in
theorem rounded {a : Pose F T} (ha : Fits code N F a) (d : Axis → Bool) :
    ∃ s w, (fun p x => snapTo (d x) (a p x)) = grid (place s w) ∧ Seated F s w := by
  let b := fun p => (snapTo (d .first) (a (some p) .first),
    snapTo (d .second) (a (some p) .second), snapTo (d .third) (a (some p) .third))
  have eg : (fun p x => snapTo (d x) (a p x)) = grid b := by
    funext p x
    cases p with
    | none => rw [ha.1, snap_zero]; rfl
    | some p => cases x <;> rfl
  have h := (clear_iff (B := build code N F) (a := b)).mp
    (Eq.mp (congrArg (PlatesOnRods.Clear (build code N F).solid) eg) (axis_clear ha.2 d))
  obtain ⟨s, w, e, ok⟩ := (fits_iff inj num short b).mp h
  exact ⟨s, w, eg.trans (congrArg grid e), ok⟩

include inj num short in
theorem confined {a : Pose F T} (ha : Fits code N F a) :
    a = makePose (F := F) (plates a) (across a) (height a) ∧
    (∀ i, Stroke (plates a i)) ∧ (∀ r, Stroke (across a r)) ∧ (∀ r, Stroke (height a r)) := by
  have shape (d : Bool) := rounded inj num short ha (fun _ => d)
  constructor
  · funext p x
    cases p with
    | none => exact ha.1 x
    | some p =>
      have fixed (h : ∀ s w, grid (place (m := F.length) s w) (some p) x = 0) :
          a (some p) x = zero := by
        have z (d : Bool) : snapTo d (a (some p) x) = 0 := by
          obtain ⟨s, w, e, _⟩ := shape d
          exact (congrFun (congrFun e (some p)) x).trans (h s w)
        exact (bounds_equal (z false) (z true)).trans mark_zero
      cases p <;> cases x <;> first | rfl | exact fixed (fun _ _ => rfl)
  · refine ⟨fun i => stroke_of_snap fun d => ?_, fun r => stroke_of_snap fun d => ?_,
      fun r => stroke_of_snap fun d => ?_⟩
    · obtain ⟨s, w, e, _⟩ := shape d
      have h : snapTo d (plates a i) = bit (s i) :=
        congrFun (congrFun e (some (.inl i))) .second
      rw [h]
      exact bit_or _
    · obtain ⟨s, w, e, _⟩ := shape d
      have h : snapTo d (across a r) = bit (w r).1 :=
        congrFun (congrFun e (some (.inr r))) .first
      rw [h]
      exact bit_or _
    · obtain ⟨s, w, e, _⟩ := shape d
      have h : snapTo d (height a r) = bit (w r).2 :=
        congrFun (congrFun e (some (.inr r))) .third
      rw [h]
      exact bit_or _


include inj num short in
/-- For each rod choose its corner by rounding along the first and third axes.
Round the plates both down and up. The selected literal must be true both times. -/
theorem read_pose {a : Pose F T} (ha : Fits code N F a) :
    WithRods F (plates a) (across a) (height a) := by
  obtain ⟨_, hp, hu, hv⟩ := confined inj num short ha
  refine ⟨hp, hu, hv, fun r => ?_⟩
  constructor
  · obtain ⟨s, w, _, ok⟩ := rounded inj num short ha (fun _ => false)
    exact (ok r).1
  intro sharp p q cp cq
  obtain ⟨dx, hx⟩ := (corner_iff (hu r) p).mp cp
  obtain ⟨dz, hz⟩ := (corner_iff (hv r) q).mp cq
  have hit (dy : Bool) : ∃ l, choice (F.get r) (use (p, q)) = some l ∧
      snapTo dy (plates a l.1) = bit l.2 := by
    let d : Axis → Bool := fun x => match x with
      | .first => dx
      | .second => dy
      | .third => dz
    obtain ⟨s, w, e, ok⟩ := rounded inj num short ha d
    have wx : snapTo dx (across a r) = bit (w r).1 :=
      congrFun (congrFun e (some (.inr r))) .first
    have wz : snapTo dz (height a r) = bit (w r).2 :=
      congrFun (congrFun e (some (.inr r))) .third
    have eq : w r = (p, q) :=
      Prod.ext (bit_inj (wx.symm.trans hx)) (bit_inj (wz.symm.trans hz))
    have allow := ok r
    rw [eq] at allow
    obtain ⟨l, el, sl⟩ := allow.2 sharp
    refine ⟨l, el, ?_⟩
    rw [← sl]
    exact congrFun (congrFun e (some (.inl l.1))) .second
  obtain ⟨l, e, h⟩ := hit false
  obtain ⟨m, f, k⟩ := hit true
  have lm := Option.some.inj (e.symm.trans f)
  subst m
  exact ⟨l, e, bounds_equal h k⟩

include inj num short in
/-- Any corner now works, even with *independent* rounding for each part.
This proves the converse for arbitrary simultaneous translations. -/
theorem place_pose {x : V ⊕ H → T} {u v} (h : WithRods F x u v) :
    Fits code N F (makePose (F := F) x u v) := by
  refine ⟨fun _ => rfl, legal_of_corners fun d => ?_⟩
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice fun i =>
    snap_bit (h.plate i) (d (some (.inl i)) .second)
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice fun r =>
    snap_bit (h.across r) (d (some (.inr r)) .first)
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice fun r =>
    snap_bit (h.height r) (d (some (.inr r)) .third)
  let w := fun r => (p r, q r)
  have seats : Seated F s w := by
    intro r
    refine ⟨(h.fits r).1, fun sharp => ?_⟩
    have cp := (corner_iff (h.across r) (p r)).mpr ⟨_, hp r⟩
    have cq := (corner_iff (h.height r) (q r)).mpr ⟨_, hq r⟩
    exact ((h.fits r).2 sharp _ _ cp cq).holds
      (fun i => (corner_iff (h.plate i) (s i)).mpr ⟨_, hs i⟩)
  have eg : (fun a b => snapTo (d a b) (makePose (F := F) x u v a b)) =
      grid (place s w) := by
    funext a b
    cases a with
    | none => exact snap_zero _
    | some a =>
      cases a with
      | inl i => cases b <;> first | exact snap_zero _ | exact hs i
      | inr r => cases b <;> first | exact snap_zero _ | exact hp r | exact hq r
  exact Eq.mpr (congrArg (PlatesOnRods.Clear (build code N F).solid) eg)
    (clear_iff.mpr ((fits_iff inj num short _).mpr ⟨s, w, rfl, seats⟩))

include inj num short in
/-- Exact coordinates and tests for the whole continuous configuration space. -/
theorem sliding_iff (a : Pose F T) : Fits code N F a ↔
    a = makePose (F := F) (plates a) (across a) (height a) ∧
    WithRods F (plates a) (across a) (height a) := by
  refine ⟨fun h => ⟨(confined inj num short h).1, read_pose inj num short h⟩, ?_⟩
  rintro ⟨e, h⟩
  exact e.symm ▸ place_pose inj num short h


/-! ## A common witness on a face -/

open Classical in
theorem Cubes.choice_on_face {G : List (Rule I)} {x : I → T} (legal : Cubes G x)
    {c : Rule I} (hc : c ∈ G) (small : c.length ≤ 3) :
    c ≠ [] ∧ (Sharp c → Pinned c x 0 ∨ Pinned c x 1 ∨ Pinned c x 2) := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice fun i => some_corner (x i)
  have ne : c ≠ [] := by
    obtain ⟨l, hl, _⟩ := legal.2 s hs c hc
    rintro rfl
    exact List.not_mem_nil _ hl
  refine ⟨ne, fun sharp => ?_⟩
  -- Try to falsify every free literal of this clause at once.
  let bad := fun i => decide ((i, false) ∈ c)
  have wrong : ∀ i b, (i, b) ∈ c → bad i ≠ b := by
    intro i b h
    cases b with
    | false => simp [bad, h]
    | true => simp [bad, show (i, false) ∉ c from sharp i h]
  let chooseBit := fun i => if Corner (x i) (bad i) then bad i else s i
  have can (i : I) : Corner (x i) (chooseBit i) := by
    dsimp only [chooseBit]
    split
    · assumption
    · exact hs i
  obtain ⟨⟨i, b⟩, hi, hb⟩ := legal.2 chooseBit can c hc
  have pin : x i = stopAt b := by
    have nope : ¬ Corner (x i) (bad i) := by
      intro yes
      have eq : chooseBit i = b := hb
      rw [show chooseBit i = bad i from if_pos yes] at eq
      exact wrong i b hi eq
    have e : x i = stopAt (!(bad i)) := Classical.byContradiction nope
    have w := wrong i b hi
    cases h : bad i <;> cases b <;> simp [h] at w e <;> exact e
  rcases choice_all small hi with e | e | e
  · exact .inl ⟨_, e, pin⟩
  · exact .inr (.inl ⟨_, e, pin⟩)
  · exact .inr (.inr ⟨_, e, pin⟩)

end SlidingPlates
#print axioms SlidingPlates.sliding_iff
#print axioms SlidingPlates.Cubes.choice_on_face
