-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Unfinished. Two parts of one draft: PaperStripsBend.lean, then PaperStripsCount.lean. They continue
proofs/PaperLayers.lean (prepend Motion.lean and PaperLayers.lean). The joined file has not been
accepted by Lean. The last finished run stopped at arithmetic steps (`omega`) in the first part,
about bends and heights, and a later run did not end. Read every statement here as a draft.
-/


namespace PaperLayers

open Motion (Listed)

/-! ### A strip that counts -/

/-- Heights of a folded strip with `c` creases and two long ends. -/
structure Flat (c : Nat) (h : Nat → Int) : Prop where
  apart : ∀ i j, i ≤ c → j ≤ c → i ≠ j → h i ≠ h j
  nest : ∀ i j, i < c → j < c → i ≠ j → i % 2 = j % 2 →
    ¬ (h i < h j ∧ h j < h (i + 1) ∧ h (i + 1) < h (j + 1)) ∧
    ¬ (h i < h (j + 1) ∧ h (j + 1) < h (i + 1) ∧ h (i + 1) < h j) ∧
    ¬ (h (i + 1) < h j ∧ h j < h i ∧ h i < h (j + 1)) ∧
    ¬ (h (i + 1) < h (j + 1) ∧ h (j + 1) < h i ∧ h i < h j)
  first : ∀ i, i < c → i % 2 = 1 →
    ¬ (h i < h 0 ∧ h 0 < h (i + 1)) ∧ ¬ (h (i + 1) < h 0 ∧ h 0 < h i)
  last : ∀ i, i < c → i % 2 = c % 2 →
    ¬ (h i < h c ∧ h c < h (i + 1)) ∧ ¬ (h (i + 1) < h c ∧ h c < h i)

theorem flat_of_state {c : Nat} (s : (strip c true).State) :
    ∃ h, Flat c h ∧ ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := by
  let h : Nat → Int := fun i => if hi : i ≤ c then s.height () (sq i hi) else 0
  have hh : ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := fun i hi => dif_pos hi
  have fold : ∀ i (hi : i < c), ∃ e : Bool, e.toNat = i % 2 ∧
      (strip c true).fold e (sq i (by omega)) (sq (i + 1) hi) := by
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · exact ⟨false, p.symm, .inl ⟨rfl, p⟩⟩
    · exact ⟨true, p.symm, .inl ⟨rfl, p⟩⟩
  have inj : ∀ {e f : Bool}, e.toNat = f.toNat → e = f := by
    intro e f
    cases e <;> cases f <;> simp
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, hh⟩
  · intro i j hi hj ne
    rw [hh i hi, hh j hj]
    exact s.apart () _ _ (mem_everyFin _) (mem_everyFin _) fun e => ne (congrArg Fin.val e)
  · intro i j hi hj _ p
    obtain ⟨e, he, fe⟩ := fold i hi
    obtain ⟨f, hf, ff⟩ := fold j hj
    cases inj (he.trans (p.trans hf.symm))
    have fe' := (strip c true).fold_back _ _ _ fe
    have ff' := (strip c true).fold_back _ _ _ ff
    rw [hh i (by omega), hh j (by omega), hh (i + 1) hi, hh (j + 1) hj]
    exact ⟨s.nest e _ _ _ _ fe ff, s.nest e _ _ _ _ fe ff', s.nest e _ _ _ _ fe' ff,
      s.nest e _ _ _ _ fe' ff'⟩
  · intro i hi p
    obtain ⟨e, he, fe⟩ := fold i hi
    rw [hh i (by omega), hh (i + 1) hi, hh 0 (by omega)]
    have t : (strip c true).through e (sq 0 (by omega)) := ⟨rfl, .inl ⟨rfl, he.trans p⟩⟩
    exact ⟨s.pass e _ _ _ fe t, s.pass e _ _ _ ((strip c true).fold_back _ _ _ fe) t⟩
  · intro i hi p
    obtain ⟨e, he, fe⟩ := fold i hi
    rw [hh i (by omega), hh (i + 1) hi, hh c (by omega)]
    have t : (strip c true).through e (sq c (by omega)) := ⟨rfl, .inr ⟨rfl, (he.trans p).symm⟩⟩
    exact ⟨s.pass e _ _ _ fe t, s.pass e _ _ _ ((strip c true).fold_back _ _ _ fe) t⟩

theorem state_of_flat {c : Nat} {h : Nat → Int} (f : Flat c h) :
    ∃ s : (strip c true).State, ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := by
  refine ⟨⟨fun _ a => h a.1, ?_, fun _ _ _ _ _ _ _ _ l => l, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro _ a b _ _ ne
    exact f.apart a.1 b.1 (by have := a.2; omega) (by have := b.2; omega) fun e => ne (Fin.ext e)
  · rintro e ⟨a, ha⟩ ⟨b, hb⟩ ⟨t, ht⟩ fe ⟨_, te⟩
    simp only [strip] at fe te
    rcases fe with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> rcases te with ⟨rfl, q⟩ | ⟨rfl, q⟩
    · exact (f.first a (by omega) (by omega)).1
    · exact (f.last a (by omega) (by omega)).1
    · exact (f.first b (by omega) (by omega)).2
    · exact (f.last b (by omega) (by omega)).2
  · rintro e ⟨a, ha⟩ ⟨b, hb⟩ ⟨u, hu⟩ ⟨v, hv⟩ fe ge
    simp only [strip] at fe ge
    have same : ∀ x y : Nat, h x < h y → x ≠ y := fun x y l e => by rw [e] at l; omega
    rcases fe with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> rcases ge with ⟨rfl, q⟩ | ⟨rfl, q⟩ <;> intro l <;>
      dsimp only at l
    · exact (f.nest a u (by omega) (by omega) (same _ _ l.1) (by omega)).1 l
    · exact (f.nest a v (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.1 l
    · exact (f.nest b u (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.2.1 l
    · exact (f.nest b v (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.2.2 l

/-- The sign of a height difference. -/
def sg (h : Nat → Int) (i j : Nat) : Int := if h i < h j then 1 else -1

/-- The sign of the border on which crease `i` lies. -/
def sd (i : Nat) (x : Int) : Int := if i % 2 = 0 then -x else x

/-- The turns of the strip at its first creases, added up. -/
def bend (h : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => bend h i + sd i (sg h i (i + 1))

/-- The turns of the line of sight from square `i` while the other end walks on from `i + 1`. -/
def row (h : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => row h i k + sd (i + 1 + k) (sg h i (i + 1 + k + 1) - sg h i (i + 1 + k))

theorem square {c : Nat} {h : Nat → Int} (f : Flat c h) {i j : Nat} (lt : i + 2 ≤ j) (hj : j < c)
    (p : i % 2 = j % 2) :
    sg h (i + 1) (j + 1) - sg h (i + 1) j - sg h i (j + 1) + sg h i j = 0 := by
  have n := f.nest i j (by omega) hj (by omega) p
  have n' := f.nest j i hj (by omega) (by omega) p.symm
  have a1 := f.apart i j (by omega) (by omega) (by omega)
  have a2 := f.apart i (j + 1) (by omega) (by omega) (by omega)
  have a3 := f.apart (i + 1) j (by omega) (by omega) (by omega)
  have a4 := f.apart (i + 1) (j + 1) (by omega) (by omega) (by omega)
  unfold sg
  split <;> split <;> split <;> split <;> omega

theorem shear {c : Nat} {h : Nat → Int} (f : Flat c h) (i : Nat) : ∀ k, i + 2 + k ≤ c →
    sd i (sg h i (i + 1)) + sd (i + 1) (sg h (i + 1) (i + 2)) + row h (i + 1) k - row h i (k + 1) =
      - sd i (sg h (i + 1) (i + 2 + k) - sg h i (i + 2 + k))
  | 0, _ => by
    simp only [row, sd, Nat.add_zero, show i + 1 + 1 = i + 2 from rfl]
    split <;> split <;> omega
  | k + 1, hk => by
    have ih := shear f i k (by omega)
    have e1 : i + 1 + 1 + k = i + 2 + k := by omega
    have e2 : i + 1 + (k + 1) = i + 2 + k := by omega
    have e3 : i + 2 + (k + 1) = i + 2 + k + 1 := by omega
    rw [show row h i (k + 1 + 1) = row h i (k + 1) +
      sd (i + 1 + (k + 1)) (sg h i (i + 1 + (k + 1) + 1) - sg h i (i + 1 + (k + 1))) from rfl,
      show row h (i + 1) (k + 1) = row h (i + 1) k +
      sd (i + 1 + 1 + k) (sg h (i + 1) (i + 1 + 1 + k + 1) - sg h (i + 1) (i + 1 + 1 + k)) from rfl,
      e1, e2, e3]
    have q := @square c h f i (i + 2 + k) (by omega) (by omega)
    generalize i + 2 + k = j at *
    simp only [sd] at ih ⊢
    by_cases p : i % 2 = j % 2
    · have q := q p
      split at ih <;> split at ih <;> split <;> split <;> omega
    · clear q
      split at ih <;> split at ih <;> split <;> split <;> omega

/-- The total turn is fixed by which long end is below. -/
theorem bend_eq {c : Nat} {h : Nat → Int} (f : Flat (c + 1) h) :
    bend h (c + 1) = if c % 2 = 0 then - sg h 0 (c + 1) else 0 := by
  have top : ∀ k, k ≤ c → row h 0 k = sg h 0 1 - sg h 0 (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [row]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have e : 0 + 1 + k = k + 1 := by omega
      simp only [row, e, ih, sd]
      split
      · omega
      · have l := f.first (k + 1) (by omega) (by omega)
        have a1 := f.apart 0 (k + 1) (by omega) (by omega) (by omega)
        have a2 := f.apart 0 (k + 1 + 1) (by omega) (by omega) (by omega)
        have : sg h 0 (k + 1 + 1) = sg h 0 (k + 1) := by
          unfold sg
          split <;> split <;> omega
        rw [this]
        omega
  have down : ∀ i, i ≤ c →
      2 * bend h i + sd i (sg h i (i + 1)) - sd 0 (sg h 0 1) + row h i (c - i) = row h 0 c - sd c (sg h i (c + 1) - sg h 0 (c + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : sd c (sg h 0 (c + 1) - sg h 0 (c + 1)) = 0 := by
        rw [Int.sub_self]; unfold sd; split <;> rfl
      rw [this]
      simp [bend]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have s := shear f i (c - (i + 1)) (by omega)
      rw [show c - (i + 1) + 1 = c - i by omega, show i + 2 + (c - (i + 1)) = c + 1 by omega] at s
      simp only [bend]
      have l := fun p => f.last i (by omega) p
      have a1 := f.apart i (c + 1) (by omega) (by omega) (by omega)
      have a2 := f.apart (i + 1) (c + 1) (by omega) (by omega) (by omega)
      have same : i % 2 ≠ c % 2 → sg h (i + 1) (c + 1) = sg h i (c + 1) := by
        intro p
        have l := l (by omega)
        unfold sg
        split <;> split <;> omega
      simp only [show i + 1 + 1 = i + 2 from rfl] at *
      generalize row h (i + 1) (c - (i + 1)) = r1 at *
      generalize row h i (c - i) = r2 at *
      generalize row h 0 c = r3 at *
      generalize sg h (i + 1) (c + 1) = x1 at *
      generalize sg h i (c + 1) = x2 at *
      generalize sg h 0 (c + 1) = x3 at *
      generalize sd (i + 1) (sg h (i + 1) (i + 2)) = y1 at *
      generalize sd i (sg h i (i + 1)) = y2 at *
      have key : sd i (x1 - x2) = sd c (x1 - x2) := by
        by_cases p : i % 2 = c % 2
        · simp only [sd, p]
        · rw [same p, Int.sub_self]
          simp [sd]
      rw [key] at s
      simp only [sd] at s ih ⊢
      split at s <;> split at ih <;> split <;> omega
  have h1 := down c (Nat.le_refl c)
  have h2 := top c (Nat.le_refl c)
  rw [Nat.sub_self, h2] at h1
  simp only [row, bend] at h1 ⊢
  simp only [sd] at h1 ⊢
  simp only [Nat.zero_mod, if_true] at h1
  split at h1 <;> rename_i p
  · simp only [if_pos p]; omega
  · simp only [if_neg p]; omega

/-- A crimp. Square `i` is replaced by three squares in a zigzag. -/
def grow (h : Nat → Int) (i : Nat) (u : Int) (m : Nat) : Int :=
  if m ≤ i then 3 * h m else if m = i + 1 then 3 * h i + u else
    3 * h (m - 2) + if m = i + 2 then 2 * u else 0

set_option maxHeartbeats 2000000 in
theorem grow_flat {c : Nat} {h : Nat → Int} (f : Flat c h) {i : Nat} (hi : i ≤ c) {u : Int}
    (hu : u = 1 ∨ u = -1) : Flat (c + 2) (grow h i u) := by
  -- where a square comes from
  have at_ : ∀ m, m ≤ c + 2 → (m ≤ i ∧ grow h i u m = 3 * h m) ∨
      (m = i + 1 ∧ grow h i u m = 3 * h i + u) ∨
      ∃ k, m = k + 2 ∧ i ≤ k ∧ k ≤ c ∧ ((k = i ∧ grow h i u m = 3 * h i + 2 * u) ∨
        (i < k ∧ grow h i u m = 3 * h k)) := by
    intro m hm
    unfold grow
    split
    · exact .inl ⟨by assumption, rfl⟩
    · split
      · exact .inr (.inl ⟨by assumption, rfl⟩)
      · refine .inr (.inr ⟨m - 2, by omega, by omega, by omega, ?_⟩)
        split
        · rename_i e
          refine .inl ⟨by omega, ?_⟩
          rw [show m - 2 = i by omega]
        · exact .inr ⟨by omega, by omega⟩
  -- where a crease comes from
  have crease : ∀ m, m < c + 2 → (m = i ∧ grow h i u m = 3 * h i ∧
        grow h i u (m + 1) = 3 * h i + u) ∨
      (m = i + 1 ∧ grow h i u m = 3 * h i + u ∧ grow h i u (m + 1) = 3 * h i + 2 * u) ∨
      ∃ k, k < c ∧ ((m = k ∧ k < i) ∨ (m = k + 2 ∧ i ≤ k)) ∧
        grow h i u (m + 1) = 3 * h (k + 1) ∧
        ((k = i ∧ grow h i u m = 3 * h k + 2 * u) ∨ grow h i u m = 3 * h k) := by
    intro m hm
    by_cases m1 : m = i
    · subst m1
      refine .inl ⟨rfl, by simp [grow], ?_⟩
      unfold grow
      rw [if_neg (by omega), if_pos rfl]
    · by_cases m2 : m = i + 1
      · subst m2
        refine .inr (.inl ⟨rfl, ?_, ?_⟩)
        · unfold grow
          rw [if_neg (by omega), if_pos rfl]
        · unfold grow
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          rfl
      · by_cases lt : m < i
        · refine .inr (.inr ⟨m, by omega, .inl ⟨rfl, lt⟩, ?_, .inr ?_⟩)
          · unfold grow; rw [if_pos (by omega)]
          · unfold grow; rw [if_pos (by omega)]
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          refine .inr (.inr ⟨k, by omega, .inr ⟨rfl, by omega⟩, ?_, ?_⟩)
          · unfold grow
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show k + 2 + 1 - 2 = k + 1 by omega]
            omega
          · by_cases e : k = i
            · refine .inl ⟨e, ?_⟩
              unfold grow
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              rfl
            · refine .inr ?_
              unfold grow
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              simp
  have near : ∀ k, k ≤ c → (k = i ∧ h k = h i) ∨ (k ≠ i ∧ h k ≠ h i) := by
    intro k hk
    by_cases e : k = i
    · exact .inl ⟨e, by rw [e]⟩
    · exact .inr ⟨e, f.apart k i hk hi e⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb ne
    rcases at_ a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨k, a1, a3, a4, a2⟩ <;>
      rcases at_ b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨l, b1, b3, b4, b2⟩
    · have := f.apart a b (by omega) (by omega) ne; omega
    · omega
    · have := near a (by omega); have := f.apart a l (by omega) b4; omega
    · omega
    · omega
    · omega
    · have := near b (by omega); have := f.apart b k (by omega) a4; omega
    · omega
    · have := f.apart k l a4 b4 (by omega); have := near k a4; have := near l b4; omega
  · intro a b ha hb ne p
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;>
      rcases crease b hb with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨l, hl, b1, b3, b2⟩ <;>
      rw [a3, b3]
    · omega
    · omega
    · have := near l (by omega); have := near (l + 1) hl; omega
    · omega
    · omega
    · have := near l (by omega); have := near (l + 1) hl; omega
    · have := near k (by omega); have := near (k + 1) hk; omega
    · have := near k (by omega); have := near (k + 1) hk; omega
    · have n := f.nest k l hk hl (by omega) (by omega)
      have := f.apart k l (by omega) (by omega) (by omega)
      have := f.apart k (l + 1) (by omega) (by omega) (by omega)
      have := f.apart (k + 1) l (by omega) (by omega) (by omega)
      have := f.apart (k + 1) (l + 1) (by omega) (by omega) (by omega)
      rcases a2 with ⟨_, a2⟩ | a2 <;> rcases b2 with ⟨_, b2⟩ | b2 <;> rw [a2, b2] <;> omega
  · intro a ha p
    have z : grow h i u 0 = 3 * h 0 := by simp [grow]
    have := near 0 (by omega)
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;> rw [a3, z]
    · omega
    · omega
    · have n := f.first k hk (by omega)
      have := f.apart k 0 (by omega) (by omega) (by omega)
      have := f.apart (k + 1) 0 (by omega) (by omega) (by omega)
      rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega
  · intro a ha p
    have z := at_ (c + 2) (Nat.le_refl _)
    have := near c (by omega)
    have z : (c = i ∧ grow h i u (c + 2) = 3 * h i + 2 * u) ∨
        (c ≠ i ∧ grow h i u (c + 2) = 3 * h c) := by
      rcases z with z | z | ⟨k, k1, _, _, k2⟩
      · omega
      · omega
      · have : k = c := by omega
        subst this
        omega
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;> rw [a3]
    · omega
    · omega
    · have n := f.last k hk (by omega)
      have := f.apart k c (by omega) (by omega) (by omega)
      have ap := f.apart (k + 1) c (by omega) (by omega)
      have := near k (by omega)
      have := near (k + 1) hk
      by_cases e : k + 1 = c
      · rw [e] at *
        rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega
      · have := ap e
        rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega

end PaperLayers
