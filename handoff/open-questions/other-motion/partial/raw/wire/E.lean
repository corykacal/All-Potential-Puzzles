-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D
open Motion
namespace WirePuzzles
variable {P : Type} {n : Nat}

/-! ### No visible loop -/

/-- What is seen along the row `f` up to `m` never turns straight back: if the look leaves `a` for
`b` and later leaves `b`, it does not go to `a`. -/
def Onward {S : Type} (look : S → P) (m : Nat) (f : Nat → S) : Prop :=
  ∀ i j, i + 1 < j → j ≤ m → (∀ k, i < k → k < j → look (f k) = look (f (i + 1))) →
    look (f i) = look (f j) → look (f (i + 1)) = look (f i)

/-- A closed walk of plain rings that never visibly turns back shows nothing but its start. -/
theorem no_visible_loop (round : Nat → Nat → Bool) (look : Bar n → P) :
    ∀ (m : Nat) (f : Nat → Bar n), (∀ i, i < m → (rings n (plain round)).move (f i) (f (i + 1))) →
      f 0 = f m → Onward look m f → ∀ k, k ≤ m → look (f k) = look (f 0)
  | 0, f, _, _, _ => fun k le => by rw [Nat.le_zero.1 le]
  | m + 1, f, go, e, on => by
    by_cases turn : ∃ p, p + 2 ≤ m + 1 ∧ f (p + 2) = f p
    · obtain ⟨p, le, back⟩ := turn
      have mid : look (f (p + 1)) = look (f p) := on p (p + 2) (by omega) le
        (fun k a b => by rw [show k = p + 1 by omega]) (by rw [back])
      let g : Nat → Bar n := fun i => if i < p then f i else f (i + 2)
      have low : ∀ i, i ≤ p → g i = f i := by
        intro i le
        by_cases h : i < p
        · exact if_pos h
        · have : i = p := by omega
          subst this; exact (if_neg h).trans back
      have high : ∀ i, p ≤ i → g i = f (i + 2) := fun i le => if_neg (by omega)
      have ih := no_visible_loop round look (m - 1) g ?_ ?_ ?_
      · intro k kle
        have start : g 0 = f 0 := low 0 (by omega)
        rw [← start]
        by_cases a : k ≤ p
        · rw [← low k a]; exact ih k (by omega)
        · by_cases b : k = p + 1
          · rw [b, mid, ← low p (Nat.le_refl _)]; exact ih p (by omega)
          · have := ih (k - 2) (by omega)
            rwa [high (k - 2) (by omega), show k - 2 + 2 = k by omega] at this
      · intro i lt
        by_cases a : i < p
        · rw [low i (by omega), low (i + 1) a]; exact go i (by omega)
        · rw [high i (by omega), high (i + 1) (by omega)]; exact go (i + 2) (by omega)
      · rw [low 0 (by omega), high (m - 1) (by omega), show m - 1 + 2 = m + 1 by omega]; exact e
      · intro i j ij jm same ends
        by_cases a : j ≤ p
        · rw [low i (by omega), low (i + 1) (by omega)]
          refine on i j ij (by omega) (fun k x y => ?_) (by rwa [low i (by omega), low j a] at ends)
          have := same k x y
          rwa [low k (by omega), low (i + 1) (by omega)] at this
        · by_cases b : p ≤ i
          · rw [high i b, high (i + 1) (by omega)]
            have := on (i + 2) (j + 2) (by omega) (by omega) (fun k x y => by
              have := same (k - 2) (by omega) (by omega)
              rwa [high (k - 2) (by omega), high (i + 1) (by omega),
                show k - 2 + 2 = k by omega] at this)
              (by rwa [high i b, high j (by omega)] at ends)
            exact this
          · rw [low i (by omega), low (i + 1) (by omega)]
            refine on i (j + 2) (by omega) (by omega) (fun k x y => ?_)
              (by rwa [low i (by omega), high j (by omega)] at ends)
            by_cases c : k ≤ p
            · have := same k x (by omega)
              rwa [low k c, low (i + 1) (by omega)] at this
            · by_cases d : k = p + 1
              · have := same p (by omega) (by omega)
                rw [d, mid]
                rwa [low p (Nat.le_refl _), low (i + 1) (by omega)] at this
              · have := same (k - 2) (by omega) (by omega)
                rwa [high (k - 2) (by omega), low (i + 1) (by omega),
                  show k - 2 + 2 = k by omega] at this
    · exact absurd e (no_loop round n f 0 (m + 1) (by omega) (fun k _ lt => go k lt)
        fun k _ le h => turn ⟨k, le, h⟩)
  termination_by m => m
  decreasing_by omega

/-- A walk of `m` steps whose look before the last change was `b`. -/
structure Trip (M : Mech P) (b : P) (m : Nat) (f : Nat → M.State) : Prop where
  go : ∀ i, i < m → M.step (f i) (f (i + 1))
  on : Onward M.look m f
  old : ∀ i, i < m → (∀ k, i < k → k ≤ m → M.look (f k) = M.look (f m)) →
    M.look (f i) = M.look (f m) ∨ M.look (f i) = b

/-- The row `f` with the further state `c` after place `m`. -/
def more {S : Type} (f : Nat → S) (m : Nat) (c : S) : Nat → S := fun i => if i ≤ m then f i else c

theorem more_low {S : Type} (f : Nat → S) (m : Nat) (c : S) {i} (h : i ≤ m) : more f m c i = f i :=
  if_pos h
theorem more_top {S : Type} (f : Nat → S) (m : Nat) (c : S) : more f m c (m + 1) = c :=
  if_neg (by omega)

theorem Trip.still {M : Mech P} {b : P} {m f c} (t : Trip M b m f) (h : M.step (f m) c)
    (e : M.look c = M.look (f m)) : Trip M b (m + 1) (more f m c) := by
  have lo := fun {i} => more_low f m c (i := i)
  have hi := more_top f m c
  refine ⟨fun i lt => ?_, fun i j ij jm same ends => ?_, fun i lt same => ?_⟩
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _), hi]; exact h
    · rw [lo (by omega), lo (by omega)]; exact t.go i (by omega)
  · rw [lo (i := i) (by omega), lo (i := i + 1) (by omega)]
    have same' : ∀ k, i < k → k < j → M.look (f k) = M.look (f (i + 1)) := fun k x y => by
      have := same k x y
      rwa [lo (by omega), lo (by omega)] at this
    by_cases a : j ≤ m
    · exact t.on i j ij a same' (by rwa [lo (by omega), lo a] at ends)
    · have : j = m + 1 := by omega
      subst this
      rw [lo (by omega), hi, e] at ends
      rw [ends]
      exact (same' m (by omega) (by omega)).symm
  · rw [hi, lo (by omega), e]
    by_cases a : i = m
    · subst a; exact .inl rfl
    · refine t.old i (by omega) fun k x y => ?_
      have := same k x (by omega)
      rwa [lo y, hi, e] at this

theorem Trip.turn {M : Mech P} {b : P} {m f c} (t : Trip M b m f) (h : M.step (f m) c)
    (e : M.look c ≠ M.look (f m)) (new : M.look c ≠ b) :
    Trip M (M.look (f m)) (m + 1) (more f m c) := by
  have lo := fun {i} => more_low f m c (i := i)
  have hi := more_top f m c
  refine ⟨fun i lt => ?_, fun i j ij jm same ends => ?_, fun i lt same => ?_⟩
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _), hi]; exact h
    · rw [lo (by omega), lo (by omega)]; exact t.go i (by omega)
  · rw [lo (i := i) (by omega), lo (i := i + 1) (by omega)]
    have same' : ∀ k, i < k → k < j → M.look (f k) = M.look (f (i + 1)) := fun k x y => by
      have := same k x y
      rwa [lo (by omega), lo (by omega)] at this
    by_cases a : j ≤ m
    · exact t.on i j ij a same' (by rwa [lo (by omega), lo a] at ends)
    · have : j = m + 1 := by omega
      subst this
      rw [lo (by omega), hi] at ends
      rcases t.old i (by omega) (fun k x y => (same' k x (by omega)).trans
        (same' m (by omega) (by omega)).symm) with h | h
      · exact absurd (ends.symm.trans h) e
      · exact absurd (ends.symm.trans h) new
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _)]; exact .inr rfl
    · have := same m (by omega) (by omega)
      rw [lo (Nat.le_refl _), hi] at this
      exact absurd this.symm e

/-- A trip goes on along a play with one change, if the new look is not the one before. -/
theorem Trip.play {M : Mech P} {b : P} {m f} (t : Trip M b m f) {k y} (p : M.Play (f m) k y) :
    (k = 0 → ∃ m' f', m ≤ m' ∧ (∀ i, i ≤ m → f' i = f i) ∧ f' m' = y ∧ Trip M b m' f') ∧
    (k = 1 → M.look y ≠ b → ∃ m' f', m ≤ m' ∧ (∀ i, i ≤ m → f' i = f i) ∧ f' m' = y ∧
      Trip M (M.look (f m)) m' f') := by
  induction p with
  | stay => exact ⟨fun _ => ⟨m, f, Nat.le_refl _, fun _ _ => rfl, rfl, t⟩, fun h => by omega⟩
  | @still k y c _ h e ih =>
    refine ⟨fun z => ?_, fun o ne => ?_⟩
    · obtain ⟨m', f', le, a, rfl, t'⟩ := ih.1 z
      exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
        (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, t'.still h e⟩
    · obtain ⟨m', f', le, a, rfl, t'⟩ := ih.2 o (by rwa [← e])
      exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
        (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, t'.still h e⟩
  | @turn k y c q h e ih =>
    refine ⟨fun z => by omega, fun o ne => ?_⟩
    obtain ⟨m', f', le, a, rfl, t'⟩ := ih.1 (by omega)
    have same : M.look (f' m') = M.look (f m) := q.same (by omega)
    have := t'.turn h e ne
    rw [same] at this
    exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
      (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, this⟩

/-- Some walk in the puzzle goes on for ever without turning straight back. For a finite puzzle
this means that it has a loop. -/
def Endless (Z : Puzzle P) : Prop :=
  ∃ f : Nat → P, ∀ i, Z.move (f i) (f (i + 1)) ∧ f (i + 2) ≠ f i

/-- Plain rings play no puzzle with a loop. -/
theorem plain_no_endless {round : Nat → Nat → Bool} {look : Bar n → P} {Z : Puzzle P}
    (is : (wire n (plain round) look).Is Z) : ¬ Endless Z := by
  intro ⟨f, h⟩
  let M := wire n (plain round) look
  have next : ∀ (i : Nat) (s : M.State), M.look s = f i → ∃ t, M.Play s 1 t ∧ M.look t = f (i + 1) :=
    fun i s e => (is.same s 1 _).2 (e ▸ .move .stay (h i).1)
  obtain ⟨s₀, e₀⟩ := is.shows (f 0)
  let row : (i : Nat) → {s : M.State // M.look s = f i} := fun i =>
    Nat.rec ⟨s₀, e₀⟩ (fun i s => ⟨(next i s.1 s.2).choose, (next i s.1 s.2).choose_spec.2⟩) i
  have play : ∀ i, M.Play (row i).1 1 (row (i + 1)).1 :=
    fun i => (next i (row i).1 (row i).2).choose_spec.1
  obtain ⟨i, j, lt, _, e⟩ := two_share (bars n) (fun i => (row i).1) fun _ _ => bars_complete n _
  have build : ∀ d, ∃ m g, g 0 = (row i).1 ∧ g m = (row (i + 1 + d)).1 ∧
      Trip M (f (i + d)) m g ∧ ∃ k, k ≤ m ∧ M.look (g k) ≠ M.look (g 0) := by
    intro d
    induction d with
    | zero =>
      have t : Trip M (f i) 0 (fun _ => (row i).1) :=
        ⟨fun _ h => by omega, fun _ _ _ _ => by omega, fun _ h => by omega⟩
      have ne : f (i + 1) ≠ f i := fun e => Z.changes (f i) (by
        have := (h i).1; rwa [e] at this)
      obtain ⟨m, g, _, a, b, c⟩ := (t.play (play i)).2 rfl (by rw [(row (i + 1)).2]; exact ne)
      refine ⟨m, g, a 0 (Nat.le_refl _), b, by rwa [(row i).2] at c, m, Nat.le_refl _, ?_⟩
      rw [b, a 0 (Nat.le_refl _), (row (i + 1)).2, (row i).2]; exact ne
    | succ d ih =>
      obtain ⟨m, g, a, b, t, k, le, ne⟩ := ih
      have p := play (i + 1 + d)
      rw [← b] at p
      obtain ⟨m', g', le', a', b', c'⟩ := (t.play p).2 rfl (by
        have q := (h (i + d)).2
        rw [show i + d + 2 = i + 1 + d + 1 by omega] at q
        rw [(row _).2]; exact q)
      refine ⟨m', g', (a' 0 (by omega)).trans a, b', ?_, k, by omega, ?_⟩
      · rwa [b, (row _).2, show i + 1 + d = i + (d + 1) by omega] at c'
      · rwa [a' k le, a' 0 (by omega)]
  obtain ⟨m, g, a, b, t, k, le, ne⟩ := build (j - (i + 1))
  rw [show i + 1 + (j - (i + 1)) = j by omega] at b
  exact ne (no_visible_loop round look m g t.go (a.trans (e.trans b.symm)) t.on k le)
end WirePuzzles
