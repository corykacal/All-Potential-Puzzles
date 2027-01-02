-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LongPlays
set_option autoImplicit false

namespace OrderLock

open PairGates LongPlays

variable {I : Type} [DecidableEq I]

/-- How many of the first `t` steps belong to slider `i`. The list of steps is `w 0, w 1, ...`. -/
def done (w : Nat → I) : Nat → I → Nat
  | 0, _ => 0
  | t+1, i => done w t i + if w t = i then 1 else 0

/-- The order lock for the first `L` steps of the list. Slider `i` has one place more than it has
steps. Two sliders touch only where their steps follow each other in the list: step `t + 1` cannot
be made before step `t`. -/
def lock (w : Nat → I) (L : Nat) : Machine I where
  top i := done w L i
  ok i j x y := ∀ t, t + 1 < L → w t = i → w (t+1) = j → done w (t+1) j < y → done w t i < x

variable {w : Nat → I} {L : Nat} {p q : I → Nat}

theorem done_succ (w : Nat → I) (t : Nat) (i : I) :
    done w (t+1) i = done w t i + if w t = i then 1 else 0 := rfl

theorem done_self (w : Nat → I) (t : Nat) : done w (t+1) (w t) = done w t (w t) + 1 := by
  rw [done_succ, if_pos rfl]

theorem done_other {t : Nat} {i : I} (h : w t ≠ i) : done w (t+1) i = done w t i := by
  rw [done_succ, if_neg h, Nat.add_zero]

theorem done_mono {a : Nat} {i : I} : ∀ b, a ≤ b → done w a i ≤ done w b i
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | b+1, h => by
    by_cases e : a = b + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (done_mono b (by omega)) (Nat.le_add_right _ _)

/-- Between two times with a count in between there is the step that makes it. -/
theorem find_step {a x : Nat} {i : I} (h : done w a i ≤ x) : ∀ b, x < done w b i →
    ∃ t, a ≤ t ∧ t < b ∧ w t = i ∧ done w t i = x
  | 0, lt => absurd lt (Nat.not_lt_zero _)
  | b+1, lt => by
    by_cases k : x < done w b i
    · obtain ⟨t, u, v, r⟩ := find_step h b k
      exact ⟨t, u, by omega, r⟩
    · by_cases e : w b = i
      · rw [done_succ, if_pos e] at lt
        refine ⟨b, ?_, by omega, e, by omega⟩
        apply Classical.byContradiction
        intro c
        have := done_mono (w := w) (i := i) (a := b + 1) a (by omega)
        rw [done_succ, if_pos e] at this
        omega
      · rw [done_other e] at lt; exact absurd lt k

/-- Step `t` has been made. -/
def Made (w : Nat → I) (p : I → Nat) (t : Nat) : Prop := done w t (w t) < p (w t)

theorem made_back (l : (lock w L).Legal p) {t : Nat} (h : t + 1 < L) (m : Made w p (t+1)) :
    Made w p t := by
  by_cases e : w t = w (t+1)
  · unfold Made at m ⊢
    rw [← e] at m
    rw [done_self] at m
    omega
  · exact l.fit (w t) (w (t+1)) e t h rfl rfl m

theorem made_all (l : (lock w L).Legal p) {t : Nat} : ∀ d, t + d < L → Made w p (t+d) → Made w p t
  | 0, _, m => m
  | d+1, h, m => made_all l d (by omega) (made_back l h m)

/-- The steps that have been made are the first `T`. -/
theorem made_prefix (l : (lock w L).Legal p) : ∀ n, n ≤ L →
    ∃ T, T ≤ n ∧ (∀ t, t < T → Made w p t) ∧ ∀ t, T ≤ t → t < n → ¬ Made w p t
  | 0, _ => ⟨0, Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h =>
      absurd h (Nat.not_lt_zero _)⟩
  | n+1, h => by
    by_cases m : Made w p n
    · refine ⟨n+1, Nat.le_refl _, ?_, fun t a b => absurd b (by omega)⟩
      intro t lt
      refine made_all l (n - t) (by omega) ?_
      rw [show t + (n - t) = n by omega]; exact m
    · obtain ⟨T, a, b, c⟩ := made_prefix l n (by omega)
      refine ⟨T, by omega, b, fun t u v => ?_⟩
      by_cases e : t = n
      · rw [e]; exact m
      · exact c t u (by omega)

/-- **Nothing but the order.** The legal poses are exactly the poses after the first `T` steps. -/
theorem legal_iff : (lock w L).Legal p ↔ ∃ T, T ≤ L ∧ p = done w T := by
  constructor
  · intro l
    obtain ⟨T, le, yes, no⟩ := made_prefix l L (Nat.le_refl L)
    refine ⟨T, le, ?_⟩
    funext i
    have top : p i ≤ done w L i := l.low i
    apply Nat.le_antisymm
    · apply Classical.byContradiction
      intro more
      obtain ⟨t, a, b, c, d⟩ := find_step (w := w) (Nat.le_refl (done w T i)) L (by omega)
      apply no t a b
      unfold Made
      rw [c, d]; omega
    · apply Classical.byContradiction
      intro less
      obtain ⟨t, _, b, c, d⟩ := find_step (w := w) (i := i) (a := 0) (Nat.zero_le (p i)) T (by omega)
      have := yes t b
      unfold Made at this
      rw [c, d] at this
      exact Nat.lt_irrefl _ this
  · rintro ⟨T, le, rfl⟩
    constructor
    · intro i; exact done_mono L le
    · intro i j _ t _ hi hj m
      have : t + 1 < T := by
        apply Classical.byContradiction
        intro k
        have := done_mono (w := w) (i := j) (a := T) (t+1) (by omega)
        omega
      have := done_mono (w := w) (i := i) (a := t+1) T (by omega)
      rw [← hi, done_self] at this
      rw [← hi]; omega

/-- Different times show different poses, and one slide leads exactly to the next or to the last
time. -/
theorem slide_iff {a b : Nat} :
    (∃ i, Slide i (done w a) (done w b)) ↔ b = a + 1 ∨ a = b + 1 := by
  have up : ∀ a, Slide (w a) (done w a) (done w (a+1)) := fun a =>
    ⟨.inl (done_self w a), fun j ne => done_other (Ne.symm ne)⟩
  have key : ∀ {a b i}, a < b → Slide i (done w a) (done w b) → b = a + 1 := by
    intro a b i lt s
    apply Classical.byContradiction
    intro ne
    have here : ∀ t, a ≤ t → t < b → w t = i := by
      intro t h k
      apply Classical.byContradiction
      intro off
      have := s.rest _ off
      have x := done_mono (w := w) (i := w t) t h
      have y := done_mono (w := w) (i := w t) (a := t+1) b k
      rw [done_self] at y
      omega
    have h0 := here a (Nat.le_refl a) lt
    have h1 := here (a+1) (by omega) (by omega)
    have x := done_mono (w := w) (i := i) (a := a + 1 + 1) b (by omega)
    rw [done_succ, if_pos h1, done_succ, if_pos h0] at x
    have := s.one
    omega
  constructor
  · rintro ⟨i, s⟩
    by_cases lt : a < b
    · exact .inl (key lt s)
    · by_cases gt : b < a
      · exact .inr (key gt s.back)
      · have : a = b := by omega
        rw [this] at s
        have := s.one
        omega
  · rintro (h | h)
    · rw [h]; exact ⟨_, up a⟩
    · rw [h]; exact ⟨_, (up b).back⟩

theorem time_unique : ∀ {a b}, done w a = done w b → a = b := by
  have key : ∀ {a b}, a < b → done w a ≠ done w b := by
    intro a b lt e
    have x := done_mono (w := w) (i := w a) (a := a + 1) b lt
    rw [done_self, ← e] at x
    omega
  intro a b e
  apply Classical.byContradiction
  intro ne
  by_cases lt : a < b
  · exact key lt e
  · exact key (by omega) e.symm

/-- Every play from time `a` is a walk on the numbers, so it cannot be shorter than the gap. -/
theorem play_gap {m : Nat} (h : Moves (lock w L) p m q) : ∀ {a b}, p = done w a → q = done w b →
    b ≤ a + m ∧ a ≤ b + m := by
  induction h with
  | stop => intro a b x y; have := time_unique (x.symm.trans y); omega
  | @slide p r q i m _ lr s _ ih =>
    intro a b x y
    obtain ⟨c, _, e⟩ := legal_iff.1 lr
    have := ih e y
    rw [x, e] at s
    have := slide_iff.1 ⟨i, s⟩
    omega

theorem play_up (a : Nat) : ∀ d, a + d ≤ L → Moves (lock w L) (done w a) d (done w (a+d))
  | 0, _ => .stop _
  | d+1, h => by
    refine (play_up a d (by omega)).join (.slide (i := w (a+d)) ?_ ?_ ?_ (.stop _))
    · exact legal_iff.2 ⟨a+d, by omega, rfl⟩
    · exact legal_iff.2 ⟨a+d+1, by omega, rfl⟩
    · exact ⟨.inl (done_self w _), fun j ne => done_other (Ne.symm ne)⟩

/-- **The exact number of moves.** From the pose after `a` steps to the pose after `b ≥ a` steps
the shortest play has `b - a` moves. From start to end these are the `L` steps of the list. -/
theorem lock_moves {a b : Nat} (ab : a ≤ b) (le : b ≤ L) :
    Distance (lock w L) (done w a) (done w b) (b - a) := by
  constructor
  · have := play_up (w := w) (L := L) a (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at this
  · intro m h
    have := play_gap h rfl rfl
    omega

/-- **The first `L` steps in this order and no other.** -/
theorem order_lock (w : Nat → I) (L : Nat) :
    (∀ p, (lock w L).Legal p ↔ ∃ T, T ≤ L ∧ p = done w T) ∧
    (∀ a b, (∃ i, Slide i (done w a) (done w b)) ↔ b = a + 1 ∨ a = b + 1) ∧
    Distance (lock w L) (done w 0) (done w L) L :=
  ⟨fun _ => legal_iff, fun _ _ => slide_iff, by
    have := lock_moves (w := w) (Nat.zero_le L) (Nat.le_refl L)
    rwa [Nat.sub_zero] at this⟩

/-! ## The fewest contacts -/

/-- Two sliders touch if some of their places exclude each other. -/
def Touch (M : Machine I) (i j : I) : Prop :=
  ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ ¬ (M.ok i j x y ∧ M.ok j i y x)

/-- **Every contact of the order lock is needed.** Take any machine with contacts between pairs of
the same sliders whose legal poses are those of the order. Then the sliders of any two steps that
follow each other touch. -/
theorem contacts_needed {M : Machine I} (same : ∀ p, M.Legal p ↔ ∃ T, T ≤ L ∧ p = done w T)
    {t : Nat} (h : t + 1 < L) (ne : w t ≠ w (t+1)) : Touch M (w t) (w (t+1)) := by
  -- step `t + 1` made before step `t`
  let early : I → Nat := fun i => if i = w (t+1) then done w (t+2) i else done w t i
  have new : early (w (t+1)) = done w (t+1) (w (t+1)) + 1 := by
    show (if _ then _ else _) = _
    rw [if_pos rfl]; exact done_self w (t+1)
  have old : ∀ i, i ≠ w (t+1) → early i = done w t i := fun i e => if_neg e
  have before := (same _).2 ⟨t, by omega, rfl⟩
  have after := (same _).2 ⟨t+2, by omega, rfl⟩
  have near : ∀ i, i ≠ w t → early i = done w (t+2) i := by
    intro i e
    by_cases k : i = w (t+1)
    · rw [k]; show (if _ then _ else _) = _; rw [if_pos rfl]
    · rw [old i k, done_other (Ne.symm k), done_other (Ne.symm e)]
  apply Classical.byContradiction
  intro no
  have fits : ∀ x y, x ≤ M.top (w t) → y ≤ M.top (w (t+1)) →
      M.ok (w t) (w (t+1)) x y ∧ M.ok (w (t+1)) (w t) y x := by
    intro x y hx hy
    apply Classical.byContradiction
    intro bad
    exact no ⟨x, y, hx, hy, bad⟩
  have low : ∀ i, early i ≤ M.top i := by
    intro i
    by_cases k : i = w (t+1)
    · rw [near i (by rw [k]; exact Ne.symm ne)]; exact after.low i
    · rw [old i k]; exact before.low i
  have legal : M.Legal early := by
    refine ⟨low, ?_⟩
    intro i j ij
    by_cases a : i = w (t+1)
    · by_cases b : j = w t
      · subst a; subst b
        exact (fits _ _ (low _) (low _)).2
      · rw [near i (by rw [a]; exact Ne.symm ne), near j b]; exact after.fit i j ij
    · by_cases b : j = w (t+1)
      · by_cases c : i = w t
        · subst b; subst c
          exact (fits _ _ (low _) (low _)).1
        · rw [near i c, near j (by rw [b]; exact Ne.symm ne)]; exact after.fit i j ij
      · rw [old i a, old j b]; exact before.fit i j ij
  obtain ⟨T, _, e⟩ := (same _).1 legal
  have one := congrFun e (w (t+1))
  rw [new] at one
  have two := congrFun e (w t)
  rw [old _ ne] at two
  by_cases k : T ≤ t + 1
  · have := done_mono (w := w) (i := w (t+1)) (t+1) k
    omega
  · have := done_mono (w := w) (i := w t) (a := t+1) T (by omega)
    rw [done_self] at this
    omega

/-- The order lock has no contacts beyond those that `contacts_needed` forces. -/
theorem no_spare_contacts {i j : I} (h : Touch (lock w L) i j) :
    ∃ t, t + 1 < L ∧ ((w t = i ∧ w (t+1) = j) ∨ (w t = j ∧ w (t+1) = i)) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨x, y, _, _, bad⟩ := h
  exact bad ⟨fun t h a b => absurd ⟨t, h, .inl ⟨a, b⟩⟩ none,
    fun t h a b => absurd ⟨t, h, .inr ⟨a, b⟩⟩ none⟩

/-! ## In, then out in the same order -/

/-- The sliders `0, 1, ..., n` take turns. -/
def turns (n : Nat) (t : Nat) : Fin (n+1) := ⟨t % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- If `n + 1` sliders go in one after the other and come out in the same order, then the last
slider has to touch the first. In the opposite order neighbours alone would do. -/
theorem queue_closes {n r : Nat} (two : 1 ≤ n) (rounds : n + 2 ≤ r) {M : Machine (Fin (n+1))}
    (same : ∀ p, M.Legal p ↔ ∃ T, T ≤ r ∧ p = done (turns n) T) :
    Touch M ⟨n, Nat.lt_succ_self n⟩ ⟨0, Nat.succ_pos n⟩ := by
  have a : turns n n = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_self n))
  have b : turns n (n+1) = ⟨0, Nat.succ_pos n⟩ := Fin.ext (Nat.mod_self (n+1))
  have := contacts_needed same (t := n) (by omega) (by
    rw [a, b]; intro e; have := congrArg Fin.val e; simp at this; omega)
  rwa [a, b] at this

end OrderLock
