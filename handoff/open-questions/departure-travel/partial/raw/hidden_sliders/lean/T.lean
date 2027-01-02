-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Ten hidden sliders, tested only in pairs, cannot show a wrong reading.

A device has a pin, two visible outputs and ten hidden sliders. On each of two sides stand one
reader per output, one private bound per output and one bound shared by both outputs. `Model` lists
what the pauses of the readers have to satisfy, for settings, times, codes, readings and bound
places of any type. `Ref` describes the intended poses. During a pause of a reader its private
bound leaves first and returns last, and the shared bound moves the opposite way.

* `sound`: if every pair of sliders of a pose also occurs together in some intended pose, then the
  pin and both outputs are those of one setting at one time.
* `complete`: every setting at every time is shown by a legal pose.

Continuity of the play, compactness of the tests and the choice of the pauses are not treated.
See research/departure/shared_bounds.md.
-/

namespace SharedBounds

/-- Settings `S`, times `T`, reader codes `C`, readings `R` and bound places `V`.
The first Boolean names the side, the second the output. -/
structure Model where
  S : Type
  T : Type
  C : Type
  R : Type
  V : Type
  lt : V → V → Prop
  irrefl : ∀ v, ¬ lt v v
  trans : ∀ {u v w}, lt u v → lt v w → lt u w
  /-- the place where pin and bounds rest -/
  s : S → V
  sInj : ∀ {b c}, s b = s c → b = c
  /-- `code i o b t c`: reader `(i,o)` may rest at `c` in setting `b` at time `t` -/
  code : Bool → Bool → S → T → C → Prop
  codeEx : ∀ i o b t, ∃ c, code i o b t c
  /-- reader `(i,o)` pauses at time `t` of setting `b` -/
  cut : Bool → Bool → S → T → Prop
  /-- codes crossed during that pause -/
  gap : Bool → Bool → S → T → C → Prop
  /-- what output `o` shows -/
  rd : Bool → S → T → R
  codeS : ∀ {i o b c t u x}, code i o b t x → code i o c u x → b = c
  codeR : ∀ {i o b t u x}, code i o b t x → code i o b u x → rd o b t = rd o b u
  /-- a pause for output `o` is a single moment for both readers of `o` -/
  single : ∀ {i j o b t u x}, cut j o b t → code i o b t x → code i o b u x → t = u
  oneCut : ∀ {i j o p b t}, cut i o b t → cut j p b t → i = j ∧ o = p
  gapFree : ∀ {i o b t u x}, gap i o b t x → ¬ code i o b u x
  /-- the two readers of one output never pause at a common reading -/
  apart : ∀ {o b c t u}, cut false o b t → cut true o c u → rd o b t ≠ rd o c u

inductive Slider where
  | pin
  | out (o : Bool)
  | reader (i o : Bool)
  | own (i o : Bool)
  | shared (i : Bool)

variable (M : Model)

/-- Where a slider can stand. -/
def Place : Slider → Type
  | .pin => M.V
  | .out _ => M.R
  | .reader _ _ => M.C
  | .own _ _ => M.V
  | .shared _ => M.V

def Pose := (a : Slider) → Place M a

variable {M}

/-- `v` lies above the rest place of `b`, or below it. -/
def Off (up : Bool) (b : M.S) (v : M.V) : Prop :=
  if up then M.lt (M.s b) v else M.lt v (M.s b)

/-- Not the rest place of any setting. -/
def Open (v : M.V) : Prop := ∀ b, v ≠ M.s b

/-- The intended poses of setting `b` at time `t`. -/
def Ref (b : M.S) (t : M.T) (q : Pose M) : Prop :=
  q .pin = M.s b ∧ (∀ o, q (.out o) = M.rd o b t) ∧
  ((∀ i o, M.code i o b t (q (.reader i o)) ∧ q (.own i o) = M.s b ∧ q (.shared i) = M.s b) ∨
   ∃ i o, M.cut i o b t ∧
    (∀ j p, ¬ (j = i ∧ p = o) → M.code j p b t (q (.reader j p)) ∧ q (.own j p) = M.s b) ∧
    q (.shared (!i)) = M.s b ∧
    (q (.own i o) = M.s b ∨ Off o b (q (.own i o))) ∧
    (q (.shared i) = M.s b ∨ (Off (!o) b (q (.shared i)) ∧ Open (q (.own i o)))) ∧
    (M.code i o b t (q (.reader i o)) ∨
      (M.gap i o b t (q (.reader i o)) ∧ Open (q (.own i o)) ∧ Open (q (.shared i)))))

/-- Every pair of sliders of `q` passes its test. -/
def Legal (q : Pose M) : Prop :=
  ∀ a c, ∃ b t r, Ref b t r ∧ r a = q a ∧ r c = q c

/-! ### Reading off one intended pose -/

theorem ref_reader {b : M.S} {t : M.T} {r : Pose M} (h : Ref b t r) (i o : Bool) :
    M.code i o b t (r (.reader i o)) ∨
      (M.cut i o b t ∧ M.gap i o b t (r (.reader i o)) ∧ Open (r (.own i o)) ∧
        Open (r (.shared i))) := by
  obtain ⟨_, _, h | ⟨j, p, hc, hr, _, _, _, hx⟩⟩ := h
  · exact .inl (h i o).1
  · by_cases e : i = j ∧ o = p
    · obtain ⟨rfl, rfl⟩ := e
      exact hx.elim .inl fun h => .inr ⟨hc, h⟩
    · exact .inl (hr i o e).1

theorem ref_own {b : M.S} {t : M.T} {r : Pose M} (h : Ref b t r) (i o : Bool) :
    r (.own i o) = M.s b ∨ (M.cut i o b t ∧ Off o b (r (.own i o))) := by
  obtain ⟨_, _, h | ⟨j, p, hc, hr, _, ho, _, _⟩⟩ := h
  · exact .inl (h i o).2.1
  · by_cases e : i = j ∧ o = p
    · obtain ⟨rfl, rfl⟩ := e
      exact ho.elim .inl fun h => .inr ⟨hc, h⟩
    · exact .inl (hr i o e).2

theorem ref_shared {b : M.S} {t : M.T} {r : Pose M} (h : Ref b t r) (i : Bool) :
    r (.shared i) = M.s b ∨
      ∃ o, M.cut i o b t ∧ Off (!o) b (r (.shared i)) ∧ Open (r (.own i o)) := by
  obtain ⟨_, _, h | ⟨j, p, hc, _, hn, _, hs, _⟩⟩ := h
  · exact .inl (h i i).2.2
  · by_cases e : i = j
    · subst e
      exact hs.elim .inl fun h => .inr ⟨p, hc, h⟩
    · have : i = !j := by cases i <;> cases j <;> simp_all
      exact .inl (this ▸ hn)

/-! ### Signs of a pause in progress -/

/-- Slider `a` of `q` is seen only while reader `(i,o)` pauses. -/
def Tells (q : Pose M) (i o : Bool) (a : Slider) : Prop :=
  ∀ b t r, Ref b t r → r a = q a → M.cut i o b t

def Busy (q : Pose M) (i o : Bool) : Prop := ∃ a, Tells q i o a

/-- The code is a resting code of `b`, away from the pauses of its own reader. -/
def Calm (i o : Bool) (b : M.S) (x : M.C) : Prop :=
  (∃ t, M.code i o b t x) ∧ ∀ t, M.cut i o b t → ¬ M.code i o b t x

theorem busy_of_open {q : Pose M} {i o : Bool} (h : Open (q (.own i o))) : Busy q i o :=
  ⟨.own i o, fun b _ _ hr e => (ref_own hr i o).elim (fun h' => absurd (e ▸ h') (h b)) (·.1)⟩

theorem calm_of_idle {q : Pose M} {i o : Bool} (h : ¬ Busy q i o) :
    ∃ b, Calm i o b (q (.reader i o)) := by
  apply Classical.byContradiction
  intro hn
  refine h ⟨.reader i o, fun b t r hr e => ?_⟩
  rcases ref_reader hr i o with hc | hc
  · rw [e] at hc
    have : ¬ ∀ t, M.cut i o b t → ¬ M.code i o b t (q (.reader i o)) :=
      fun hh => hn ⟨b, ⟨t, hc⟩, hh⟩
    obtain ⟨u, hu⟩ := Classical.not_forall.1 this
    obtain ⟨hu, hcu⟩ := Classical.not_imp.1 hu
    have hcu := Classical.not_not.1 hcu
    exact M.single hu hcu hc ▸ hu
  · exact hc.1

theorem busy_unique {q : Pose M} (hq : Legal q) {i j o p : Bool}
    (h : Busy q i o) (k : Busy q j p) : i = j ∧ o = p := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc⟩ := k
  obtain ⟨b, t, r, hr, ea, ec⟩ := hq a c
  exact M.oneCut (ha b t r hr ea) (hc b t r hr ec)

theorem busy_reading {q : Pose M} (hq : Legal q) {i o : Bool} (h : Busy q i o) :
    ∃ b t, M.cut i o b t ∧ q (.out o) = M.rd o b t := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, t, r, hr, ea, ec⟩ := hq a (.out o)
  exact ⟨b, t, ha b t r hr ea, ec ▸ hr.2.1 o⟩

/-- `u` is at most `v`. -/
def Le (u v : M.V) : Prop := u = v ∨ M.lt u v

theorem Le.trans {u v w : M.V} (h : Le u v) (k : Le v w) : Le u w := by
  rcases h with rfl | h
  · exact k
  · rcases k with rfl | k
    · exact .inr h
    · exact .inr (M.trans h k)

theorem Le.antisymm {u v : M.V} (h : Le u v) (k : Le v u) : u = v := by
  rcases h with rfl | h
  · rfl
  · rcases k with rfl | k
    · rfl
    · exact absurd (M.trans h k) (M.irrefl _)

theorem pin_le {q : Pose M} (hq : Legal q) (i : Bool) : Le (q .pin) (q (.own i true)) := by
  obtain ⟨b, t, r, hr, ea, ec⟩ := hq .pin (.own i true)
  rw [← ea, ← ec, hr.1]
  exact (ref_own hr i true).elim (fun h => .inl h.symm) fun h => .inr (by simpa [Off] using h.2)

theorem le_pin {q : Pose M} (hq : Legal q) (i : Bool) : Le (q (.own i false)) (q .pin) := by
  obtain ⟨b, t, r, hr, ea, ec⟩ := hq .pin (.own i false)
  rw [← ea, ← ec, hr.1]
  exact (ref_own hr i false).elim (fun h => .inl h) fun h => .inr (by simpa [Off] using h.2)

/-- An open shared bound cannot hide which reader pauses. -/
theorem busy_of_shared {q : Pose M} (hq : Legal q) {i : Bool} (h : Open (q (.shared i))) :
    Busy q i true ∨ Busy q i false := by
  apply Classical.byContradiction
  intro hn
  have ht : ¬ Open (q (.own i true)) := fun k => hn (.inl (busy_of_open k))
  have hf : ¬ Open (q (.own i false)) := fun k => hn (.inr (busy_of_open k))
  have up : M.lt (q (.own i true)) (q (.shared i)) := by
    obtain ⟨b, t, r, hr, ea, ec⟩ := hq (.own i true) (.shared i)
    rcases ref_shared hr i with e | ⟨o, hc, ho, hp⟩
    · exact absurd (ec ▸ e) (h b)
    · cases o with
      | true => exact absurd (ea ▸ hp) ht
      | false =>
        rcases ref_own hr i true with e | e
        · rw [← ea, ← ec, e]; simpa [Off] using ho
        · exact absurd (M.oneCut hc e.1).2 (by simp)
  have down : M.lt (q (.shared i)) (q (.own i false)) := by
    obtain ⟨b, t, r, hr, ea, ec⟩ := hq (.own i false) (.shared i)
    rcases ref_shared hr i with e | ⟨o, hc, ho, hp⟩
    · exact absurd (ec ▸ e) (h b)
    · cases o with
      | false => exact absurd (ea ▸ hp) hf
      | true =>
        rcases ref_own hr i false with e | e
        · rw [← ea, ← ec, e]; simpa [Off] using ho
        · exact absurd (M.oneCut hc e.1).2 (by simp)
  rcases (le_pin hq i).trans (pin_le hq i) with e | e
  · exact M.irrefl _ (M.trans up (e ▸ down))
  · exact M.irrefl _ (M.trans up (M.trans down e))

theorem Calm.same {i o : Bool} {b c : M.S} {t : M.T} {x : M.C} (h : Calm i o b x)
    (k : M.code i o c t x) : c = b := by
  obtain ⟨⟨u, hu⟩, _⟩ := h
  exact M.codeS k hu

/-- On a side without a pause in progress both readers carry the pinned setting. -/
theorem idle_side {q : Pose M} (hq : Legal q) {i : Bool} (hi : ∀ o, ¬ Busy q i o) :
    ∃ b, q .pin = M.s b ∧ ∀ o, Calm i o b (q (.reader i o)) := by
  have hown : ∀ o, ¬ Open (q (.own i o)) := fun o k => hi o (busy_of_open k)
  have hsh : ¬ Open (q (.shared i)) := fun k =>
    (busy_of_shared hq k).elim (hi true) (hi false)
  have key : ∀ o b, Calm i o b (q (.reader i o)) → q (.own i o) = M.s b := by
    intro o b hb
    obtain ⟨c, t, r, hr, ea, ec⟩ := hq (.reader i o) (.own i o)
    rcases ref_reader hr i o with h | h
    · rw [ea] at h
      cases hb.same h
      rcases ref_own hr i o with e | e
      · exact ec ▸ e
      · exact absurd h (hb.2 t e.1)
    · exact absurd (ec ▸ h.2.2.1) (hown o)
  have mid : ∀ o b, Calm i o b (q (.reader i o)) →
      q (.shared i) = M.s b ∨ Off o b (q (.shared i)) := by
    intro o b hb
    obtain ⟨c, t, r, hr, ea, ec⟩ := hq (.reader i o) (.shared i)
    rcases ref_reader hr i o with h | h
    · rw [ea] at h
      cases hb.same h
      rcases ref_shared hr i with e | ⟨p, hc, hp, _⟩
      · exact .inl (ec ▸ e)
      · by_cases e : p = o
        · subst e; exact absurd h (hb.2 t hc)
        · have : (!p) = o := by cases p <;> cases o <;> simp_all
          rw [this, ec] at hp
          exact .inr hp
    · exact absurd (ec ▸ h.2.2.2) hsh
  obtain ⟨b, hb⟩ := calm_of_idle (hi true)
  obtain ⟨c, hc⟩ := calm_of_idle (hi false)
  have h1 : Le (q .pin) (M.s b) := key true b hb ▸ pin_le hq i
  have h2 : Le (M.s b) (q (.shared i)) :=
    (mid true b hb).elim (fun e => .inl e.symm) fun h => .inr (by simpa [Off] using h)
  have h3 : Le (q (.shared i)) (M.s c) :=
    (mid false c hc).elim (fun e => .inl e) fun h => .inr (by simpa [Off] using h)
  have h4 : Le (M.s c) (q .pin) := key false c hc ▸ le_pin hq i
  have e1 : q .pin = M.s b := h1.antisymm (h2.trans (h3.trans h4))
  have e2 : q .pin = M.s c := ((h1.trans h2).trans h3).antisymm h4
  cases M.sInj (e1.symm.trans e2)
  exact ⟨b, e1, fun o => by cases o <;> assumption⟩

/-- Two calm readers with the same setting rest together at one time. -/
theorem meet {q : Pose M} (hq : Legal q) {i j o p : Bool} {b : M.S}
    (h : Calm i o b (q (.reader i o))) (k : Calm j p b (q (.reader j p))) :
    ∃ t, M.code i o b t (q (.reader i o)) ∧ M.code j p b t (q (.reader j p)) := by
  by_cases e : i = j ∧ o = p
  · obtain ⟨rfl, rfl⟩ := e
    obtain ⟨t, ht⟩ := h.1
    exact ⟨t, ht, ht⟩
  obtain ⟨c, t, r, hr, ea, ec⟩ := hq (.reader i o) (.reader j p)
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨v, hv⟩ := k.1
  rcases ref_reader hr i o with h1 | h1 <;> rcases ref_reader hr j p with h2 | h2
  · rw [ea] at h1; rw [ec] at h2
    cases h.same h1
    exact ⟨t, h1, h2⟩
  · rw [ea] at h1; rw [ec] at h2
    cases h.same h1
    exact absurd hv (M.gapFree h2.2.1)
  · rw [ea] at h1; rw [ec] at h2
    cases k.same h2
    exact absurd hu (M.gapFree h1.2.1)
  · exact absurd (M.oneCut h1.1 h2.1) e

/-- A calm reader shows its own reading, or the output stands at a pause of that reader. -/
theorem shows_reading {q : Pose M} (hq : Legal q) {i o : Bool} {b : M.S} {t : M.T}
    (h : Calm i o b (q (.reader i o))) (ht : M.code i o b t (q (.reader i o))) :
    q (.out o) = M.rd o b t ∨ ∃ c u, M.cut i o c u ∧ q (.out o) = M.rd o c u := by
  obtain ⟨c, u, r, hr, ea, ec⟩ := hq (.reader i o) (.out o)
  rcases ref_reader hr i o with h1 | h1
  · rw [ea] at h1
    cases h.same h1
    exact .inl (by rw [← ec, hr.2.1 o, M.codeR h1 ht])
  · exact .inr ⟨c, u, h1.1, by rw [← ec, hr.2.1 o]⟩

theorem apart' {i : Bool} {o : Bool} {b c : M.S} {t u : M.T} (h : M.cut i o b t)
    (k : M.cut (!i) o c u) : M.rd o b t ≠ M.rd o c u := by
  cases i
  · exact M.apart h k
  · exact fun e => M.apart k h e.symm

/-- Both readers of one output, calm and with one setting, settle that output. -/
theorem settled {q : Pose M} (hq : Legal q) {i o : Bool} {b : M.S} {t : M.T}
    (h : Calm i o b (q (.reader i o))) (k : Calm (!i) o b (q (.reader (!i) o)))
    (ht : M.code (!i) o b t (q (.reader (!i) o))) : q (.out o) = M.rd o b t := by
  obtain ⟨u, hu, hv⟩ := meet hq h k
  rcases shows_reading hq k ht with e | ⟨c, v, hc, e⟩
  · exact e
  · rcases shows_reading hq h hu with e' | ⟨d, w, hd, e'⟩
    · rw [e', M.codeR hv ht]
    · exact absurd (e'.symm.trans e) (apart' hd hc)

/-- While reader `(i,o)` pauses, the two readers of the other output agree on the setting. -/
theorem partner {q : Pose M} (hq : Legal q) {i o p : Bool} {b c : M.S} (hp : o ≠ p)
    (hb : Busy q i o) (h : Calm i p c (q (.reader i p)))
    (k : Calm (!i) p b (q (.reader (!i) p))) : c = b := by
  obtain ⟨a, ha⟩ := hb
  have near : ∀ j d, Calm j p d (q (.reader j p)) →
      ∃ t, M.cut i o d t ∧ M.code j p d t (q (.reader j p)) := by
    intro j d hd
    obtain ⟨e, t, r, hr, ea, ec⟩ := hq a (.reader j p)
    have hc := ha e t r hr ea
    rcases ref_reader hr j p with h1 | h1
    · rw [ec] at h1
      cases hd.same h1
      exact ⟨t, hc, h1⟩
    · exact absurd (M.oneCut hc h1.1).2 hp
  obtain ⟨t, t1, t2⟩ := near i c h
  obtain ⟨u, u1, u2⟩ := near (!i) b k
  obtain ⟨d, v, r, hr, ea, ec⟩ := hq (.reader i p) (.reader (!i) p)
  rcases ref_reader hr i p with h1 | h1 <;> rcases ref_reader hr (!i) p with h2 | h2
  · rw [ea] at h1; rw [ec] at h2
    exact (h.same h1).symm.trans (k.same h2)
  · rw [ea] at h1
    cases h.same h1
    cases M.single h2.1 h1 t2
    exact absurd (M.oneCut t1 h2.1).2 hp
  · rw [ec] at h2
    cases k.same h2
    cases M.single h1.1 h2 u2
    exact absurd (M.oneCut u1 h1.1).2 hp
  · exact absurd (M.oneCut h1.1 h2.1).1 (by cases i <;> simp)

/-- A legal pose shows the pinned setting at one of its times. -/
theorem sound {q : Pose M} (hq : Legal q) :
    ∃ b t, q .pin = M.s b ∧ ∀ o, q (.out o) = M.rd o b t := by
  by_cases hb : ∃ i o, Busy q i o
  · obtain ⟨i, o, hb⟩ := hb
    have idle : ∀ p, ¬ Busy q (!i) p := fun p k =>
      absurd (busy_unique hq hb k).1 (by cases i <;> simp)
    obtain ⟨b, hpin, hcalm⟩ := idle_side hq idle
    obtain ⟨t, h1, h2⟩ := meet hq (hcalm true) (hcalm false)
    have hcode : ∀ p, M.code (!i) p b t (q (.reader (!i) p)) := fun p => by
      cases p <;> assumption
    refine ⟨b, t, hpin, fun p => ?_⟩
    by_cases e : o = p
    · subst e
      rcases shows_reading hq (hcalm o) (hcode o) with e | ⟨c, u, hc, e⟩
      · exact e
      · obtain ⟨d, v, hd, e'⟩ := busy_reading hq hb
        exact absurd (e'.symm.trans e) (apart' hd hc)
    · have hi : ¬ Busy q i p := fun k => e (busy_unique hq hb k).2
      obtain ⟨c, hc⟩ := calm_of_idle hi
      cases partner hq e hb hc (hcalm p)
      exact settled hq hc (hcalm p) (hcode p)
  · have idle : ∀ i o, ¬ Busy q i o := fun i o h => hb ⟨i, o, h⟩
    obtain ⟨b, hpin, hcalm⟩ := idle_side hq (idle true)
    obtain ⟨c, hpin', hcalm'⟩ := idle_side hq (idle false)
    cases M.sInj (hpin.symm.trans hpin')
    obtain ⟨t, h1, h2⟩ := meet hq (hcalm true) (hcalm false)
    refine ⟨b, t, hpin, fun p => ?_⟩
    exact settled (i := false) hq (hcalm' p) (hcalm p) (by cases p <;> assumption)

/-- Every setting is shown at every time. -/
theorem complete (b : M.S) (t : M.T) :
    ∃ q : Pose M, Legal q ∧ q .pin = M.s b ∧ ∀ o, q (.out o) = M.rd o b t := by
  let q : Pose M := fun
    | .pin => M.s b
    | .out o => M.rd o b t
    | .reader i o => Classical.choose (M.codeEx i o b t)
    | .own _ _ => M.s b
    | .shared _ => M.s b
  have h : Ref b t q :=
    ⟨rfl, fun _ => rfl, .inl fun i o => ⟨Classical.choose_spec (M.codeEx i o b t), rfl, rfl⟩⟩
  exact ⟨q, fun _ _ => ⟨b, t, q, h, rfl, rfl⟩, rfl, fun _ => rfl⟩

end SharedBounds
#print axioms SharedBounds.sound
#print axioms SharedBounds.complete
