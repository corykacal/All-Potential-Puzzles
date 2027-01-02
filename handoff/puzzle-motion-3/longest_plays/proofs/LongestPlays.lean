-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import ShortPlays
/-!
The longest shortest play of bars that object only in pairs.

* `longest_play`: with at most g+1 places per bar, g at least 2, every shortest play of n bars has
  at most 2g^n - 2 moves.
* `three_exact`: with three places per bar 2(2^n-1) is the largest distance. The rings reach it.

A cell names one gap for every bar. The cell of a time holds the gaps that the bars crossed last.
`close`: a play stays straight between a time and every pose in its cell. `missed`: a turn at an
inner place points to a cell that the play never has. `three`: no cell is pointed to three times.
See research/longest_plays.md.
-/

namespace LongestPlays

open PairGates LongPlays ShortPlays

/-! ## Counting -/

theorem gap_symm (f h : Nat → Nat) : ∀ n, gap n f h = gap n h f
  | 0 => rfl
  | n+1 => by
    unfold gap
    rw [gap_symm f h n]
    by_cases e : f n = h n
    · rw [if_pos e,if_pos e.symm]
    · rw [if_neg e,if_neg (Ne.symm e)]

theorem gap_stay {f g h : Nat → Nat} {i : Nat} : ∀ n, (∀ j, j < n → j ≠ i → h j = f j) →
    h i ≠ g i → gap n f g ≤ gap n h g
  | 0, _, _ => Nat.le_refl _
  | n+1, e, ne => by
    by_cases k : n = i
    · have : gap n f g = gap n h g := gap_same n fun j hj => (e j (by omega) (by omega)).symm
      subst k
      unfold gap
      rw [this,if_neg ne]
      split <;> omega
    · have := gap_stay (g := g) n (fun j hj ne => e j (by omega) ne) ne
      unfold gap
      rw [e n (by omega) k]
      omega

/-- If every member of a finite set has an arrow into the set, then some nonempty part has an
arrow onto each of its members. -/
theorem core {n : Nat} (A : Fin n → Fin n → Prop) : ∀ d (f : Fin n → Nat),
    gap n (ext f) (fun _ => 0) = d → (∃ i, f i ≠ 0) →
    (∀ i, f i ≠ 0 → ∃ j, f j ≠ 0 ∧ A i j) →
    ∃ T : Fin n → Prop, (∀ i, T i → f i ≠ 0) ∧ (∃ i, T i) ∧ ∀ j, T j → ∃ i, T i ∧ A i j
  | 0, f, z, some, _ => by
    obtain ⟨i,ne⟩ := some
    have := gap_zero n z i.val i.isLt
    rw [ext_fin] at this
    exact absurd this ne
  | d+1, f, z, some, out => by
    by_cases all : ∀ j, f j ≠ 0 → ∃ i, f i ≠ 0 ∧ A i j
    · exact ⟨fun i => f i ≠ 0,fun _ h => h,some,all⟩
    · have : ∃ l, f l ≠ 0 ∧ ∀ i, f i ≠ 0 → ¬ A i l := by
        apply Classical.byContradiction
        intro none
        apply all
        intro j hj
        apply Classical.byContradiction
        intro no
        exact none ⟨j,hj,fun i hi a => no ⟨i,hi,a⟩⟩
      obtain ⟨l,hl,no⟩ := this
      have drop := gap_drop (f := ext f) (g := fun _ => 0) (h := ext (put l 0 f)) n l.isLt
        (fun j hj h => by
          rw [ext_lt _ hj,ext_lt _ hj]
          exact put_other (fun e => h (congrArg Fin.val e)) _ _)
        (by rw [ext_fin]; exact hl) (by rw [ext_fin,put_same])
      have keep : ∀ j, f j ≠ 0 → j ≠ l → put l 0 f j ≠ 0 := by
        intro j hj ne; rw [put_other ne]; exact hj
      have less : ∀ j, put l 0 f j ≠ 0 → f j ≠ 0 := by
        intro j hj z
        by_cases e : j = l
        · subst e; exact hj (put_same _ _ _)
        · rw [put_other e] at hj; exact hj z
      have out' : ∀ i, f i ≠ 0 → ∃ j, put l 0 f j ≠ 0 ∧ A i j := by
        intro i hi
        obtain ⟨j,hj,a⟩ := out i hi
        exact ⟨j,keep j hj (fun e => no i hi (e ▸ a)),a⟩
      obtain ⟨j,hj,_⟩ := out' l hl
      obtain ⟨T,sub,ne,inn⟩ := core A d (put l 0 f) (by omega) ⟨j,hj⟩
        (fun i hi => out' i (less i hi))
      exact ⟨T,fun i h => less i (sub i h),ne,inn⟩

/-! ## Shortest plays -/

/-- A play that is as short as possible between any two of its poses. -/
structure Short {n : Nat} (M : Machine (Fin n)) (m : Nat) (P : Nat → Fin n → Nat) : Prop where
  track : Track M m P
  least : ∀ t u k, t ≤ u → u ≤ m → Moves M (P t) k (P u) → u - t ≤ k

theorem short_of_distance {n d : Nat} {M : Machine (Fin n)} {p q : Fin n → Nat}
    (lp : M.Legal p) (h : Distance M p q d) : ∃ P, Short M d P := by
  obtain ⟨P,tr,a,b⟩ := moves_track h.1 lp
  refine ⟨P,tr,fun t u k tu um mid => ?_⟩
  have one := tr.part t 0 (by omega)
  have two := tr.part (d-u) u (by omega)
  rw [Nat.zero_add,a] at one
  rw [show u + (d-u) = d by omega,b] at two
  have := h.2 _ ((one.join mid).join two)
  omega

section
variable {n : Nat} {M : Machine (Fin n)} {P : Nat → Fin n → Nat} {m g : Nat}

/-- Between `a` and `b` the play has no more steps than bars that differ. -/
def Straight (P : Nat → Fin n → Nat) (a b : Nat) : Prop := b - a ≤ gap n (ext (P a)) (ext (P b))

theorem step_gap (tr : Track M m P) {w : Nat} (h : w < m) (q : Nat → Nat) :
    gap n (ext (P w)) q ≤ gap n (ext (P (w+1))) q + 1 := by
  obtain ⟨i,s⟩ := tr.step w h
  refine gap_step (i := i.val) n fun j hj ne => ?_
  rw [ext_lt _ hj,ext_lt _ hj]
  exact s.rest _ (fun e => ne (congrArg Fin.val e))

theorem gap_end (tr : Track M m P) {b : Nat} (bm : b ≤ m) : ∀ k w, w + k = b →
    gap n (ext (P w)) (ext (P b)) ≤ k
  | 0, w, h => by rw [show w = b by omega,gap_self]; exact Nat.le_refl _
  | k+1, w, h => by
    have := gap_end tr bm k (w+1) (by omega)
    have := step_gap tr (w := w) (by omega) (ext (P b))
    omega

theorem gap_start (tr : Track M m P) {a b : Nat} (bm : b ≤ m) : ∀ k, a + k ≤ b →
    gap n (ext (P a)) (ext (P b)) ≤ k + gap n (ext (P (a+k))) (ext (P b))
  | 0, _ => by rw [Nat.zero_add]; exact Nat.le_refl _
  | k+1, h => by
    have := gap_start tr bm k (by omega)
    have := step_gap tr (w := a+k) (by omega) (ext (P b))
    rw [show a + (k+1) = a+k+1 by omega]
    omega

theorem arrives (tr : Track M m P) {a b : Nat} (bm : b ≤ m) (st : Straight P a b) {w : Nat}
    (aw : a ≤ w) (wb : w < b) {i : Fin n} (mv : P (w+1) i ≠ P w i) : P (w+1) i = P b i := by
  apply Classical.byContradiction
  intro ne
  have one := gap_start tr bm (w-a) (a := a) (by omega)
  rw [show a + (w-a) = w by omega] at one
  have two := gap_end tr bm (b-(w+1)) (w+1) (by omega)
  have rest := (tr.one (by omega) mv).2
  have stay := gap_stay (f := ext (P w)) (g := ext (P b)) (h := ext (P (w+1))) (i := i.val) n
    (fun j hj ne => by
      rw [ext_lt _ hj,ext_lt _ hj]; exact rest _ (fun e => ne (congrArg Fin.val e)))
    (by rw [ext_fin,ext_fin]; exact ne)
  unfold Straight at st
  omega

theorem between (tr : Track M m P) {a b : Nat} (bm : b ≤ m) (st : Straight P a b) (i : Fin n) :
    ∀ k, a + k ≤ b → P (a+k) i = P a i ∨ P (a+k) i = P b i
  | 0, _ => .inl rfl
  | k+1, h => by
    by_cases e : P (a+k+1) i = P (a+k) i
    · rw [show a + (k+1) = a+k+1 by omega,e]
      exact between tr bm st i k (by omega)
    · exact .inr (arrives tr bm st (by omega) (by omega) e)

theorem leaves (tr : Track M m P) {a b : Nat} (bm : b ≤ m) (st : Straight P a b) {w : Nat}
    (aw : a ≤ w) (wb : w < b) {i : Fin n} (mv : P (w+1) i ≠ P w i) : P w i = P a i := by
  have one := arrives tr bm st aw wb mv
  have := between tr bm st i (w-a) (by omega)
  rw [show a + (w-a) = w by omega] at this
  refine this.resolve_right fun e => mv ?_
  rw [one,e]

/-- A set of bars that blocks itself cannot be explained by the gaps crossed last. -/
theorem escape (tr : Track M m P) {t u : Nat} (pos : 0 < g) (low : ∀ i, M.top i ≤ g)
    (tm : t ≤ m) (um : u ≤ m) {S : Fin n → Prop} (some : ∃ i, S i)
    (diff : ∀ i, S i → P t i ≠ P u i)
    (on : ∀ i, S i → P u i = last P g m i t ∨ P u i = last P g m i t + 1) :
    ∃ i, S i ∧ ∀ j, S j → j ≠ i →
      M.ok i j (P u i) (P t j) ∧ M.ok j i (P t j) (P u i) := by
  have ends : ∀ i, S i → (P t i = last P g m i t ∧ P u i = last P g m i t + 1) ∨
      (P t i = last P g m i t + 1 ∧ P u i = last P g m i t) := by
    intro i si
    have a := (last_ends tr pos low i t tm).2
    have b := on i si
    have d := diff i si
    omega
  cases last_time (P := P) S t with
  | inr h =>
    obtain ⟨s,i,lt,si,mv,rest⟩ := h
    have keep : ∀ j, S j → P t j = P (s+1) j ∧ last P g m j t = last P g m j (s+1) := by
      intro j sj
      have := rest_keeps (P := P) (g := g) (m := m) j (t-(s+1)) (s+1)
        fun b hb hk => rest b (by omega) (by omega) j sj
      rwa [show s+1+(t-(s+1)) = t by omega] at this
    have one := tr.one (by omega) mv
    have gapi : last P g m i t = min (P s i) (P (s+1) i) := by
      rw [(keep i si).2]
      show (if P (s+1) i = P s i then _ else _) = _
      rw [if_neg mv]
    have qi : P s i = P u i := by
      have := ends i si
      have := (keep i si).1
      have := one.1
      omega
    refine ⟨i,si,fun j sj ne => ?_⟩
    have pj : P s j = P t j := by rw [(keep j sj).1]; exact (one.2 j ne).symm
    have leg := tr.legal s (by omega)
    rw [← qi,← pj]
    exact ⟨leg.fit i j (Ne.symm ne),leg.fit j i ne⟩
  | inl none =>
    obtain ⟨i,si⟩ := some
    have tu : t < u := by
      apply Classical.byContradiction
      intro no
      have := (rest_keeps (P := P) (g := g) (m := m) i (t-u) u
        fun b _ hk => none b (by omega) i si).1
      rw [show u+(t-u) = t by omega] at this
      exact diff i si this
    obtain ⟨s,i,ls,lt,si,mv,rest⟩ := first_time (P := P) S (u-t) t
      ⟨i,si,by rw [show t+(u-t) = u by omega]; exact Ne.symm (diff i si)⟩
    have keep : ∀ j, S j → P s j = P t j := by
      intro j sj
      have := (rest_keeps (P := P) (g := g) (m := m) j (s-t) t
        fun b hb hk => rest b hb (by omega) j sj).1
      rwa [show t+(s-t) = s by omega] at this
    have start := (rest_keeps (P := P) (g := g) (m := m) i t 0
      fun b _ hk => none b (by omega) i si).2
    rw [Nat.zero_add] at start
    have gapi : last P g m i t = min (P s i) (P (s+1) i) := by
      rw [start]
      show first P g i m 0 = _
      refine first_move i m 0 s (Nat.zero_le _) (by omega) (fun a _ ha => ?_) mv
      by_cases h : a < t
      · exact none a h i si
      · exact rest a (by omega) ha i si
    have one := tr.one (by omega) mv
    have qi : P (s+1) i = P u i := by
      have := ends i si
      have := keep i si
      have := one.1
      omega
    refine ⟨i,si,fun j sj ne => ?_⟩
    have pj : P (s+1) j = P t j := by rw [one.2 j ne]; exact keep j sj
    have leg := tr.legal (s+1) (by omega)
    rw [← qi,← pj]
    exact ⟨leg.fit i j (Ne.symm ne),leg.fit j i ne⟩

theorem loose_straight (sh : Short M m P) {t u : Nat} (tm : t ≤ m) (um : u ≤ m)
    (near : ∀ i, P t i = P u i ∨ P u i = P t i + 1 ∨ P t i = P u i + 1)
    (free : Loose M (P t) (P u)) : Straight P (min t u) (max t u) := by
  have play := loose_play (p := P t) (sh.track.legal u um) near free _ (P t)
    (sh.track.legal t tm) (fun _ => .inr rfl) rfl
  unfold Straight
  by_cases h : t ≤ u
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    exact sh.least t u _ h um play
  · have h : u ≤ t := by omega
    rw [Nat.min_eq_right h,Nat.max_eq_left h,gap_symm]
    exact sh.least u t _ h tm play.back

/-- A play goes straight between a time and every pose in the cell of this time. -/
theorem close (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u : Nat}
    (tm : t ≤ m) (um : u ≤ m)
    (on : ∀ i, P u i = last P g m i t ∨ P u i = last P g m i t + 1) :
    Straight P (min t u) (max t u) :=
  loose_straight sh tm um
    (fun i => by
      have a := (last_ends sh.track pos low i t tm).2
      have b := on i
      omega)
    fun _ some diff => escape sh.track pos low tm um some diff fun i _ => on i

/-- Equal cells at two times hold at all times between. -/
theorem constant (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {a b : Nat}
    (ab : a ≤ b) (bm : b ≤ m) (same : ∀ i, last P g m i a = last P g m i b) :
    ∀ k, a + k ≤ b → ∀ i, last P g m i (a+k) = last P g m i a
  | 0, _, _ => rfl
  | k+1, h, i => by
    have ih := constant sh pos low ab bm same k (by omega) i
    have st := close sh pos low (t := a) (u := b) (by omega) bm (fun i => by
      rw [same i]; exact (last_ends sh.track pos low i b bm).2)
    rw [Nat.min_eq_left ab,Nat.max_eq_right ab] at st
    rw [show a + (k+1) = a+k+1 by omega]
    show (if P (a+k+1) i = P (a+k) i then last P g m i (a+k) else _) = _
    by_cases e : P (a+k+1) i = P (a+k) i
    · rw [if_pos e]; exact ih
    · rw [if_neg e]
      have one := arrives sh.track bm st (by omega) (by omega) e
      have two := leaves sh.track bm st (by omega) (by omega) e
      have x := (last_ends sh.track pos low i a (by omega)).2
      have y := (last_ends sh.track pos low i b bm).2
      have z := same i
      omega

end

end LongestPlays
