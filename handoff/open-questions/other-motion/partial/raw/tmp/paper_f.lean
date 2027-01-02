-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PaperBase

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

namespace PaperLayers

open Motion (Listed)

/-- Says whether crease `i` is a valley, seen from the upper face of square 0. The paper is turned
over at every crease, so going up means valley and mountain in turn. -/
def valley (d : Nat → Bool) (i : Nat) : Bool := d i == decide (i % 2 = 0)

theorem bend_count {h : Nat → Int} {d : Nat → Bool} : ∀ c,
    (∀ i, i < c → (d i = true ↔ h i < h (i + 1))) →
    bend h c = (downs (valley d) c : Int) - ups (valley d) c
  | 0, _ => rfl
  | c + 1, hd => by
    have ih := bend_count c fun i hi => hd i (by omega)
    have t := hd c (by omega)
    simp only [bend, ih, ups, downs, valley, sd, sg]
    by_cases lt : h c < h (c + 1)
    · rw [if_pos lt, t.2 lt]
      by_cases p : c % 2 = 0 <;> simp [p] <;> omega
    · have e : d c = false := by
        cases e : d c
        · rfl
        · exact absurd (t.1 e) lt
      rw [if_neg lt, e]
      by_cases p : c % 2 = 0 <;> simp [p] <;> omega

theorem count_all (l : Nat → Bool) (c : Nat) : ups l c + downs l c = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [ups, downs]; cases l c <;> simp <;> omega

/-- The directions that are left when creases `i` and `i + 1` are taken out. -/
def drop2 (d : Nat → Bool) (i m : Nat) : Bool := if m < i then d m else d (m + 2)

theorem drop_count {d : Nat → Bool} {i : Nat} (ne : valley d i ≠ valley d (i + 1)) :
    ∀ k, ups (valley d) (i + k + 2) = ups (valley (drop2 d i)) (i + k) + 1 ∧
      downs (valley d) (i + k + 2) = downs (valley (drop2 d i)) (i + k) + 1
  | 0 => by
    have same : ∀ m, m ≤ i → ups (valley (drop2 d i)) m = ups (valley d) m ∧
        downs (valley (drop2 d i)) m = downs (valley d) m := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨rfl, rfl⟩
      | succ m ih =>
        intro hm
        have ih := ih (by omega)
        have : valley (drop2 d i) m = valley d m := by
          simp only [valley, drop2]
          rw [if_pos (by omega)]
        simp only [ups, downs, this, ih.1, ih.2, and_self]
    have := same i (Nat.le_refl i)
    simp only [Nat.add_zero, ups, downs, this.1, this.2]
    revert ne
    cases valley d i <;> cases valley d (i + 1) <;> simp
  | k + 1 => by
    have ih := drop_count ne k
    have : valley (drop2 d i) (i + k) = valley d (i + k + 2) := by
      simp only [valley, drop2]
      rw [if_neg (by omega), show (i + k + 2) % 2 = (i + k) % 2 by omega]
    rw [show i + (k + 1) + 2 = (i + k + 2) + 1 by omega, show i + (k + 1) = (i + k) + 1 by omega]
    have u1 : ∀ (l : Nat → Bool) n, ups l (n + 1) = ups l n + if l n then 1 else 0 := fun _ _ => rfl
    have u2 : ∀ (l : Nat → Bool) n, downs l (n + 1) = downs l n + if l n then 0 else 1 :=
      fun _ _ => rfl
    rw [u1, u1, u2, u2, ih.1, ih.2, this]
    omega

/-- Balanced directions always fold. -/
theorem balanced_flat : ∀ (n c : Nat), c ≤ n → ∀ d : Nat → Bool,
    ups (valley d) c ≤ downs (valley d) c + 1 → downs (valley d) c ≤ ups (valley d) c + 1 →
    ∃ h, Flat c h ∧ ∀ i, i < c → (d i = true ↔ h i < h (i + 1))
  | n, 0, _, d, _, _ => ⟨fun _ => 0, ⟨fun _ _ _ _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ => by omega, fun _ _ => by omega⟩, fun _ _ => by omega⟩
  | n, 1, _, d, _, _ => by
    refine ⟨fun i => if d 0 then (i : Int) else -(i : Int), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j _ _ _
      dsimp only
      split <;> omega
    · intro i j _ _ _; omega
    · intro i _ _; omega
    · intro i _ _; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      cases d 0 <;> simp
  | 0, c + 2, hn, _, _, _ => by omega
  | n + 1, c + 2, hn, d, h1, h2 => by
    -- two creases next to each other fold in different ways
    have pair : ∃ i, i + 1 < c + 2 ∧ valley d i ≠ valley d (i + 1) := by
      refine Classical.byContradiction fun no => ?_
      have same : ∀ i, i < c + 2 → valley d i = valley d 0 := by
        intro i
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          exact Classical.byContradiction fun ne => no ⟨i, hi, fun e => ne e.symm⟩
      have all := count_all (valley d) (c + 2)
      have none : ∀ m, m ≤ c + 2 → ups (valley d) m = (if valley d 0 then m else 0) := by
        intro m
        induction m with
        | zero => intro _; simp [ups]
        | succ m ih =>
          intro hm
          simp only [ups, ih (by omega), same m (by omega)]
          split <;> rfl
      have := none (c + 2) (Nat.le_refl _)
      split at this <;> omega
    obtain ⟨i, hi, ne⟩ := pair
    have cnt := drop_count ne (c - i)
    rw [show i + (c - i) = c by omega] at cnt
    obtain ⟨h, f, hd⟩ := balanced_flat n c (by omega) (drop2 d i) (by omega) (by omega)
    -- the two creases go the same way up or down
    have both : d (i + 1) = d i := by
      revert ne
      simp only [valley]
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · rw [p, show (i + 1) % 2 = 1 by omega]
        cases d i <;> cases d (i + 1) <;> simp
      · rw [p, show (i + 1) % 2 = 0 by omega]
        cases d i <;> cases d (i + 1) <;> simp
    have hu : (if d i then (1 : Int) else -1) = 1 ∨ (if d i then (1 : Int) else -1) = -1 := by
      cases d i <;> simp
    refine ⟨grow h i (if d i then 1 else -1), grow_flat f (by omega) hu, fun m hm => ?_⟩
    by_cases m1 : m = i
    · subst m1
      unfold grow
      rw [if_pos (Nat.le_refl _), if_neg (by omega), if_pos rfl]
      cases d m <;> simp <;> omega
    · by_cases m2 : m = i + 1
      · subst m2
        rw [both]
        unfold grow
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
        simp only [show i + 1 + 1 - 2 = i by omega]
        cases d i <;> simp <;> omega
      · by_cases lt : m < i
        · have := hd m (by omega)
          simp only [drop2, if_pos lt] at this
          rw [this]
          unfold grow
          rw [if_pos (by omega), if_pos (by omega)]
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          have := hd k (by omega)
          simp only [drop2, if_neg (show ¬ k < i by omega)] at this
          rw [this]
          have ap := f.apart k (k + 1) (by omega) (by omega) (by omega)
          unfold grow
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (show ¬ k + 2 + 1 = i + 2 by omega), show k + 2 - 2 = k by omega,
            show k + 2 + 1 - 2 = k + 1 by omega]
          split
          · cases d i <;> simp <;> omega
          · omega

/-- **A strip with two long ends counts.** Between the long ends lie equal short squares. Some fold
directions are possible exactly when the numbers of mountains and valleys are as equal as they can
be. They are equal for an even number of creases and differ by one for an odd number. -/
theorem balanced (c : Nat) (d : Nat → Bool) :
    (∃ s : (strip c true).State,
      ∀ i (h : i < c), d i = true ↔ s.Below (sq i (by omega)) (sq (i + 1) h)) ↔
    ups (valley d) c ≤ downs (valley d) c + 1 ∧ downs (valley d) c ≤ ups (valley d) c + 1 := by
  constructor
  · intro ⟨s, hd⟩
    obtain ⟨h, f, same⟩ := flat_of_state s
    have b := bend_count (h := h) (d := d) c fun i hi => by
      rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]
    cases c with
    | zero => exact ⟨by simp [ups, downs], by simp [ups, downs]⟩
    | succ c =>
      rw [bend_eq f] at b
      unfold sg at b
      split at b
      · split at b <;> omega
      · omega
  · intro ⟨h1, h2⟩
    obtain ⟨h, f, hd⟩ := balanced_flat c c (Nat.le_refl c) d h1 h2
    obtain ⟨s, same⟩ := state_of_flat f
    refine ⟨s, fun i hi => ?_⟩
    rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]

/-! ### What the strip saves -/

theorem ups_le {y : Nat → Bool} : ∀ (n : Nat) (l : List Nat),
    (∀ i, i < n → y i = true → i ∈ l) → ups y n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    simp only [ups]
    cases e : y n
    · have := ups_le n l fun i hi => h i (by omega)
      simpa using this
    · have m := h n (by omega) e
      have := ups_le n (l.erase n) fun i hi hy =>
        (List.mem_erase_of_ne (by omega)).2 (h i (by omega) hy)
      rw [List.length_erase_of_mem m] at this
      have := List.length_pos_of_mem m
      simp
      omega

theorem ups_off {y z : Nat → Bool} {i : Nat} (yi : y i = true) (zi : z i = false)
    (same : ∀ j, j ≠ i → z j = y j) :
    ∀ n, ups y n = ups z n + if i < n then 1 else 0
  | 0 => by simp [ups]
  | n + 1 => by
    have ih := ups_off yi zi same n
    simp only [ups, ih]
    by_cases e : n = i
    · subst e
      simp [yi, zi]
    · rw [same n e]
      have : i < n + 1 ↔ i < n := by omega
      simp only [this]
      omega

/-- Too many pieces are on. Some that are not named can be turned off. -/
theorem lower {m : Nat} (l : List Nat) (short : l.length ≤ m) : ∀ (k : Nat) (y : Nat → Bool),
    ups y (2 * m) = m + k → ∃ z, ups z (2 * m) = m ∧ ∀ i ∈ l, z i = y i
  | 0, y, h => ⟨y, h, fun _ _ => rfl⟩
  | k + 1, y, h => by
    have : ∃ i, i < 2 * m ∧ y i = true ∧ i ∉ l := by
      refine Classical.byContradiction fun no => ?_
      have := ups_le (y := y) (2 * m) l fun i hi hy =>
        Classical.byContradiction fun nm => no ⟨i, hi, hy, nm⟩
      omega
    obtain ⟨i, hi, hy, nm⟩ := this
    let w : Nat → Bool := fun j => if j = i then false else y j
    have cnt := ups_off (z := w) hy (by simp [w]) (fun j hj => by simp [w, hj]) (2 * m)
    rw [if_pos hi] at cnt
    obtain ⟨z, hz, same⟩ := lower l short k w (by omega)
    refine ⟨z, hz, fun j hj => ?_⟩
    have : j ≠ i := fun e => nm (e ▸ hj)
    rw [same j hj]
    simp [w, this]

/-- **Short rules can't count.** Take `2 m` pieces and only rules about at most `m` of them. If
every setting with exactly half of the pieces on obeys the rules, then every setting does. So the
rule of a strip with `2 m` creases is not any list of shorter rules, unless pieces are hidden. -/
theorem few_say_nothing {m : Nat} (G : Rule Nat → Prop) (short : ∀ c, G c → c.length ≤ m)
    (half : ∀ y, ups y (2 * m) = m → ∀ c, G c → Holds c y) : ∀ y c, G c → Holds c y := by
  intro y c hc
  have len : (c.map Prod.fst).length ≤ m := by rw [List.length_map]; exact short c hc
  have use : ∀ z, ups z (2 * m) = m → (∀ i ∈ c.map Prod.fst, z i = y i) → Holds c y := by
    intro z hz same
    obtain ⟨l, ml, e⟩ := half z hz c hc
    exact ⟨l, ml, by rw [← same l.1 (List.mem_map.2 ⟨l, ml, rfl⟩)]; exact e⟩
  by_cases many : m ≤ ups y (2 * m)
  · obtain ⟨z, hz, same⟩ := lower _ len (ups y (2 * m) - m) y (by omega)
    exact use z hz same
  · have turned : ∀ (y : Nat → Bool) n, ups (flip y) n = downs y n := by
      intro y n
      induction n with
      | zero => rfl
      | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
    have all := count_all y (2 * m)
    obtain ⟨z, hz, same⟩ := lower _ len (downs y (2 * m) - m) (flip y) (by rw [turned]; omega)
    refine use (flip z) ?_ fun i hi => ?_
    · have := count_all z (2 * m)
      rw [turned]
      omega
    · simp only [flip, same i hi, Bool.not_not]

/-- With rules on `m + 1` of the `2 m` pieces it can be said. Not all of them are on and not all of
them are off. -/
theorem half_iff {m : Nat} (y : Nat → Bool) : ups y (2 * m) = m ↔
    (∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < 2 * m) → l.length = m + 1 →
      (∃ i ∈ l, y i = false) ∧ ∃ i ∈ l, y i = true) := by
  have le : ∀ (y : Nat → Bool) (n : Nat), ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, i < n ∧ y i = true) ∧
      l.length = ups y n := by
    intro y n
    induction n with
    | zero => exact ⟨[], .nil, fun _ h => absurd h (List.not_mem_nil _), rfl⟩
    | succ n ih =>
      obtain ⟨l, nd, hl, len⟩ := ih
      cases e : y n
      · exact ⟨l, nd, fun i hi => ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩, by simp [ups, e, len]⟩
      · refine ⟨n :: l, List.nodup_cons.2 ⟨fun h => by have := (hl n h).1; omega, nd⟩,
          fun i hi => ?_, by simp [ups, e, len]⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨by omega, e⟩
        · exact ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩
  have ge : ∀ (n : Nat) (y : Nat → Bool) (l : List Nat), l.Nodup →
      (∀ i ∈ l, i < n ∧ y i = true) → l.length ≤ ups y n := by
    intro n
    induction n with
    | zero =>
      intro y l _ h
      cases l with
      | nil => exact Nat.zero_le _
      | cons a l => have := (h a (List.mem_cons_self _ _)).1; omega
    | succ n ih =>
      intro y l nd h
      by_cases m : n ∈ l
      · have := ih y (l.erase n) (nd.erase n) fun i hi => by
          have hi' := List.mem_of_mem_erase hi
          have ne : i ≠ n := fun e => by rw [e] at hi; exact nd.not_mem_erase hi
          exact ⟨by have := (h i hi').1; omega, (h i hi').2⟩
        rw [List.length_erase_of_mem m] at this
        simp only [ups, (h n m).2, if_true]
        omega
      · have := ih y l nd fun i hi => ⟨by
          have := (h i hi).1
          have ne : i ≠ n := fun e => m (e ▸ hi)
          omega, (h i hi).2⟩
        simp only [ups]
        omega
  have turned : ∀ n, ups (flip y) n = downs y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
  have all := count_all y (2 * m)
  constructor
  · intro h l nd hl len
    constructor
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) y l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · exact absurd ⟨i, hi, e⟩ no
        · rfl⟩
      omega
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) (flip y) l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · simp [flip, e]
        · exact absurd ⟨i, hi, e⟩ no⟩
      rw [turned] at this
      omega
  · intro h
    have cut : ∀ z : Nat → Bool, m < ups z (2 * m) → ∃ l : List Nat, l.Nodup ∧
        (∀ i ∈ l, i < 2 * m ∧ z i = true) ∧ l.length = m + 1 := by
      intro z hz
      obtain ⟨l, nd, hl, len⟩ := le z (2 * m)
      exact ⟨l.take (m + 1), nd.sublist (List.take_sublist _ _),
        fun i hi => hl i (List.mem_of_mem_take hi), by rw [List.length_take]; omega⟩
    refine Classical.byContradiction fun ne => ?_
    by_cases more : m < ups y (2 * m)
    · obtain ⟨l, nd, hl, len⟩ := cut y more
      obtain ⟨⟨i, hi, e⟩, _⟩ := h l nd (fun i hi => (hl i hi).1) len
      rw [(hl i hi).2] at e
      exact Bool.noConfusion e
    · obtain ⟨l, nd, hl, len⟩ := cut (flip y) (by rw [turned]; omega)
      obtain ⟨_, i, hi, e⟩ := h l nd (fun i hi => (hl i hi).1) len
      have := (hl i hi).2
      simp [flip, e] at this

/-! ### Folding adds nothing to sliding parts -/

/-- The orders of all pairs of faces. -/
noncomputable def Sheets.State.order {S : Sheets} (s : S.State) : S.Face × S.Face → Bool := fun q =>
  @decide (s.Below q.1 q.2) (Classical.propDecidable _)

theorem every_function {A : Type} : ∀ l : List A, ∃ L : List (A → Bool), ∀ f : A → Bool,
    ∃ g ∈ L, ∀ a ∈ l, g a = f a
  | [] => ⟨[fun _ => true], fun _ => ⟨_, List.mem_singleton.2 rfl, fun _ h =>
      absurd h (List.not_mem_nil _)⟩⟩
  | b :: l => by
    obtain ⟨L, hL⟩ := every_function l
    let set : Bool → (A → Bool) → A → Bool := fun v g a =>
      if @decide (a = b) (Classical.propDecidable _) then v else g a
    refine ⟨L.map (set true) ++ L.map (set false), fun f => ?_⟩
    obtain ⟨g, mg, hg⟩ := hL f
    refine ⟨set (f b) g, ?_, fun a ha => ?_⟩
    · cases f b
      · exact List.mem_append_right _ (List.mem_map.2 ⟨g, mg, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨g, mg, rfl⟩)
    · by_cases e : a = b
      · simp [set, e]
      · rcases List.mem_cons.1 ha with h | h
        · exact absurd h e
        · simp [set, e, hg a h]

/-- **Folding plays like a finite mechanism.** Take finitely many faces, and let any moves between
flat folded states be possible, as long as they and what the player sees depend on the layer orders
only. Then this mechanism plays like one with finitely many states. -/
theorem folding_small {P : Type} (S : Sheets) (fin : Nonempty (Listed S.Face))
    (move : (S.Face × S.Face → Bool) → (S.Face × S.Face → Bool) → Prop)
    (look : (S.Face × S.Face → Bool) → P) :
    Motion.Mech.Small ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩ := by
  obtain ⟨⟨F, hF⟩⟩ := fin
  let pairs := F.bind fun a => F.map fun b => (a, b)
  have hp : ∀ q : S.Face × S.Face, q ∈ pairs := fun q =>
    List.mem_bind.2 ⟨q.1, hF _, List.mem_map.2 ⟨q.2, hF _, rfl⟩⟩
  obtain ⟨L, hL⟩ := every_function pairs
  have full : ∀ f, f ∈ L := fun f => by
    obtain ⟨g, mg, e⟩ := hL f
    have : g = f := funext fun q => e q (hp q)
    exact this ▸ mg
  let T := { x : S.Face × S.Face → Bool // ∃ s : S.State, s.order = x }
  let pick : (S.Face × S.Face → Bool) → List T := fun x =>
    @dite _ (∃ s : S.State, s.order = x) (Classical.propDecidable _) (fun h => [⟨x, h⟩]) fun _ => []
  refine ⟨⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩, ⟨⟨L.bind pick, fun x => ?_⟩⟩,
    fun s x => s.order = x.1, Motion.Match.of_steps (fun r => by show look _ = look _; rw [r]) ?_ ?_,
    fun s => ⟨⟨s.order, s, rfl⟩, rfl⟩, fun x => x.2⟩
  · refine List.mem_bind.2 ⟨x.1, full _, ?_⟩
    simp only [pick]
    rw [dif_pos x.2]
    exact List.mem_singleton.2 rfl
  · intro s x s' r step
    let y : T := ⟨s'.order, s', rfl⟩
    have st : move x.1 y.1 := by rw [← r]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩) st
    refine ⟨k, y, p, rfl, fun e => ?_, fun e => ?_⟩
    · have e : look y.1 = look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look y.1 ≠ look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1
  · intro s x y r step
    obtain ⟨s', hs⟩ := y.2
    have st : move s.order s'.order := by rw [r, hs]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩) st
    refine ⟨k, s', p, hs, fun e => ?_, fun e => ?_⟩
    · have e : look s'.order = look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look s'.order ≠ look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1

end PaperLayers
