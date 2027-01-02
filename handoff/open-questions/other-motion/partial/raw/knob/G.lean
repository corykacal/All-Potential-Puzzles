-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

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
#print axioms OneKnob.stroke_counter
#print axioms OneKnob.no_double
