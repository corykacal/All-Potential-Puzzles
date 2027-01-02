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
See research/bars/longest_plays.md.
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
  | 0, f, z, ex, _ => by
    obtain ⟨i,ne⟩ := ex
    have := gap_zero n z i.val i.isLt
    rw [ext_fin] at this
    exact absurd this ne
  | d+1, f, z, ex, out => by
    by_cases all : ∀ j, f j ≠ 0 → ∃ i, f i ≠ 0 ∧ A i j
    · exact ⟨fun i => f i ≠ 0,fun _ h => h,ex,all⟩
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
    have := gap_start (a := a) tr bm k (by omega)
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
    · exact .inr (arrives tr bm st (w := a+k) (by omega) (by omega) e)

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
      have one := arrives sh.track bm st (w := a+k) (by omega) (by omega) e
      have two := leaves sh.track bm st (w := a+k) (by omega) (by omega) e
      have x := (last_ends sh.track pos low i a (by omega)).2
      have y := (last_ends sh.track pos low i b bm).2
      have z := same i
      omega

theorem last_move {t : Nat} {i : Fin n} (mv : P (t+1) i ≠ P t i) :
    last P g m i (t+1) = min (P t i) (P (t+1) i) := by
  show (if P (t+1) i = P t i then _ else _) = _
  rw [if_neg mv]

theorem last_rest {t : Nat} {i : Fin n} (e : P (t+1) i = P t i) :
    last P g m i (t+1) = last P g m i t := by
  show (if P (t+1) i = P t i then _ else _) = _
  rw [if_pos e]

/-! ## Turns -/

/-- At time `s` bar `i` stands at an inner place and does not go on through the other gap. -/
def Turn (P : Nat → Fin n → Nat) (g m s : Nat) (i : Fin n) : Prop :=
  0 < P s i ∧ P s i < g ∧ ∀ w, s ≤ w → w < m → (∀ a, s ≤ a → a < w → P (a+1) i = P a i) →
    P (w+1) i ≠ P w i → min (P w i) (P (w+1) i) = last P g m i s

/-- The cell of time `s` with the other gap at the place of bar `i`. -/
def flip (P : Nat → Fin n → Nat) (g m s : Nat) (i j : Fin n) : Nat :=
  if j = i then 2 * P s i - 1 - last P g m i s else last P g m j s

theorem flip_other {s : Nat} {i j : Fin n} (h : j ≠ i) :
    flip P g m s i j = last P g m j s := if_neg h

theorem flip_self {s : Nat} {i : Fin n} :
    flip P g m s i i = 2 * P s i - 1 - last P g m i s := if_pos rfl

theorem flip_turn (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s : Nat}
    (sm : s ≤ m) {i : Fin n} (tn : Turn P g m s i) :
    (P s i = last P g m i s ∧ flip P g m s i i + 1 = P s i) ∨
      (P s i = last P g m i s + 1 ∧ flip P g m s i i = P s i) := by
  have a := (last_ends tr pos low i s sm).2
  have b := tn.1
  rw [flip_self]
  omega

theorem flip_on (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s : Nat}
    (sm : s ≤ m) {i : Fin n} (tn : Turn P g m s i) (j : Fin n) :
    P s j = flip P g m s i j ∨ P s j = flip P g m s i j + 1 := by
  by_cases h : j = i
  · subst h
    have := flip_turn tr pos low sm tn
    omega
  · rw [flip_other h]; exact (last_ends tr pos low j s sm).2

theorem flip_lt (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s : Nat}
    (sm : s ≤ m) {i : Fin n} (tn : Turn P g m s i) (j : Fin n) : flip P g m s i j < g := by
  by_cases h : j = i
  · subst h
    have := flip_turn tr pos low sm tn
    have := tn.2.1
    omega
  · rw [flip_other h]; exact (last_ends tr pos low j s sm).1

theorem flip_ne (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s : Nat}
    (sm : s ≤ m) {i : Fin n} (tn : Turn P g m s i) : flip P g m s i i ≠ last P g m i s := by
  have := flip_turn tr pos low sm tn
  omega

theorem first_hit (i : Fin n) : ∀ k s, (∃ a, s ≤ a ∧ a < s + k ∧ P (a+1) i ≠ P a i) →
    ∃ w, s ≤ w ∧ w < s + k ∧ P (w+1) i ≠ P w i ∧ ∀ a, s ≤ a → a < w → P (a+1) i = P a i
  | 0, s, h => by obtain ⟨a,h,k,_⟩ := h; omega
  | k+1, s, h => by
    by_cases e : P (s+1) i = P s i
    · obtain ⟨a,ha,hb,mv⟩ := h
      have : a ≠ s := fun x => mv (by rw [x]; exact e)
      obtain ⟨w,hw,hk,mw,rest⟩ := first_hit i k (s+1) ⟨a,by omega,by omega,mv⟩
      refine ⟨w,by omega,by omega,mw,fun b hb hc => ?_⟩
      by_cases x : b = s
      · rw [x]; exact e
      · exact rest b (by omega) hc
    · exact ⟨s,Nat.le_refl _,by omega,e,fun b hb hc => absurd hb (by omega)⟩

/-- If the play goes straight from a turn to a pose in the flipped cell, or from there to the
turn, then the bar rests in between. -/
theorem turn_rests (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s u : Nat}
    (sm : s ≤ m) (um : u ≤ m) {i : Fin n} (tn : Turn P g m s i)
    (st : Straight P (min s u) (max s u))
    (on : P u i = flip P g m s i i ∨ P u i = flip P g m s i i + 1) :
    (∀ a, min s u ≤ a → a < max s u → P (a+1) i = P a i) ∧
      last P g m i u = last P g m i s := by
  have fl := flip_turn tr pos low sm tn
  by_cases h : s ≤ u
  · rw [Nat.min_eq_left h,Nat.max_eq_right h] at st ⊢
    have still : ∀ a, s ≤ a → a < u → P (a+1) i = P a i := by
      intro a ha hb
      apply Classical.byContradiction
      intro mv
      obtain ⟨w,hw,hk,mw,rest⟩ := first_hit (P := P) i (u-s) s ⟨a,ha,by omega,mv⟩
      have gapi := tn.2.2 w hw (by omega) rest mw
      have keep := (rest_keeps (P := P) (g := g) (m := m) i (w-s) s
        fun b hb hk => rest b hb (by omega)).1
      rw [show s+(w-s) = w by omega] at keep
      have to := arrives tr um st (w := w) hw (by omega) mw
      have one := (tr.one (by omega) mw).1
      omega
    refine ⟨still,?_⟩
    have keep := (rest_keeps (P := P) (g := g) (m := m) i (u-s) s
      fun b hb hk => still b hb (by omega)).2
    rwa [show s+(u-s) = u by omega] at keep
  · have h : u ≤ s := by omega
    rw [Nat.min_eq_right h,Nat.max_eq_left h] at st ⊢
    have still : ∀ a, u ≤ a → a < s → P (a+1) i = P a i := by
      cases last_time (P := P) (fun j => j = i) s with
      | inl none => exact fun a _ hb => none a hb i rfl
      | inr h =>
        obtain ⟨w,j,lt,e,mw,rest⟩ := h
        replace e : j = i := e
        subst e
        intro a ha hb
        by_cases k : w < a
        · exact rest a k hb j rfl
        · have keep := rest_keeps (P := P) (g := g) (m := m) j (s-(w+1)) (w+1)
            fun b hb hk => rest b (by omega) (by omega) j rfl
          rw [show w+1+(s-(w+1)) = s by omega,last_move mw] at keep
          have from' := leaves tr sm st (w := w) (by omega) lt mw
          have one := (tr.one (by omega) mw).1
          have := keep.2
          omega
    refine ⟨still,?_⟩
    have keep := (rest_keeps (P := P) (g := g) (m := m) i (s-u) u
      fun b hb hk => still b hb (by omega)).2
    rw [show u+(s-u) = s by omega] at keep
    exact keep.symm

/-- The cell to which a turn points is never the cell of a time. -/
theorem missed (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s t : Nat}
    (sm : s ≤ m) (tm : t ≤ m) {i : Fin n} (tn : Turn P g m s i)
    (same : ∀ j, last P g m j t = flip P g m s i j) : False := by
  have st := close sh pos low (t := t) (u := s) tm sm fun j => by
    rw [same j]; exact flip_on sh.track pos low sm tn j
  rw [Nat.min_comm t s,Nat.max_comm t s] at st
  have rest := (turn_rests sh.track pos low sm tm tn st (by
    have := (last_ends sh.track pos low i t tm).2
    rwa [same i] at this)).2
  exact flip_ne sh.track pos low sm tn (by rw [← same i,rest])

/-! ## Charges -/

/-- The step from `t` begins or ends the turn of bar `i` at time `s`. -/
structure Charge (P : Nat → Fin n → Nat) (g m t s : Nat) (i : Fin n) : Prop where
  inside : t < m
  move : P (t+1) i ≠ P t i
  time : s = t ∨ s = t+1
  turn : Turn P g m s i

theorem Charge.le {t s : Nat} {i : Fin n} (a : Charge P g m t s i) : s ≤ m := by
  have := a.inside
  have := a.time
  omega

theorem apart_lt (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t s t' s' : Nat}
    {i : Fin n} (a : Charge P g m t s i) (b : Charge P g m t' s' i)
    (eq : ∀ j, flip P g m s i j = flip P g m s' i j)
    (still : ∀ a, min s s' ≤ a → a < max s s' → P (a+1) i = P a i) (lt : t < t') : False := by
  have ta := a.time
  have tb := b.time
  have hs : s = t+1 := by
    cases ta with
    | inl h => exact absurd (still t (by omega) (by omega)) a.move
    | inr h => exact h
  have hs' : s' = t' := by
    cases tb with
    | inl h => exact h
    | inr h => exact absurd (still t' (by omega) (by omega)) b.move
  subst hs
  subst hs'
  have back := b.turn.2.2 s' (Nat.le_refl _) b.inside (fun a h k => absurd h (by omega)) b.move
  have keep := rest_keeps (P := P) (g := g) (m := m) i (s'-(t+1)) (t+1)
    fun c hc hk => still c (by omega) (by omega)
  rw [show t+1+(s'-(t+1)) = s' by omega] at keep
  have restb := (sh.track.one b.inside b.move).2
  have resta := (sh.track.one a.inside a.move).2
  have cell : ∀ j, last P g m j (s'+1) = last P g m j (t+1) := by
    intro j
    by_cases h : j = i
    · subst h; rw [last_move b.move,back]; exact keep.2
    · have := eq j
      rw [flip_other h,flip_other h] at this
      rw [last_rest (restb j h),this]
  have st := close sh pos low (t := s'+1) (u := t) (by have := b.inside; omega)
    (by have := a.inside; omega) fun j => by
      rw [cell j]
      by_cases h : j = i
      · subst h
        rw [last_move a.move]
        have := (sh.track.one a.inside a.move).1
        omega
      · rw [last_rest (resta j h)]
        exact (last_ends sh.track pos low j t (by have := a.inside; omega)).2
  rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)] at st
  have bm : s'+1 ≤ m := b.inside
  have y := leaves sh.track bm st (w := s') (by omega) (by omega) b.move
  exact a.move (by rw [← keep.1,y])

/-- Two charges of one cell are not joined by a straight play. -/
theorem tight (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t s t' s' : Nat}
    {i i' : Fin n} (a : Charge P g m t s i) (b : Charge P g m t' s' i')
    (eq : ∀ j, flip P g m s i j = flip P g m s' i' j) (ne : t ≠ t') :
    ¬ Loose M (P s) (P s') := by
  intro free
  have st := loose_straight sh a.le b.le (fun j => by
    have x := flip_on sh.track pos low a.le a.turn j
    have y := flip_on sh.track pos low b.le b.turn j
    rw [← eq j] at y
    omega) free
  have r := turn_rests sh.track pos low a.le b.le a.turn st (by
    rw [eq i]; exact flip_on sh.track pos low b.le b.turn i)
  have same : i = i' := by
    apply Classical.byContradiction
    intro d
    have x := eq i
    rw [flip_other d,r.2] at x
    exact flip_ne sh.track pos low a.le a.turn x
  subst same
  cases Nat.lt_or_gt_of_ne ne with
  | inl h => exact apart_lt sh pos low a b eq r.1 h
  | inr h =>
    exact apart_lt sh pos low b a (fun j => (eq j).symm)
      (by rw [Nat.min_comm s' s,Nat.max_comm s' s]; exact r.1) h

/-- A set that blocks itself on the way from a turn contains the turning bar. -/
theorem must (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {s u : Nat} {i : Fin n}
    (sm : s ≤ m) (um : u ≤ m)
    (on : ∀ j, P u j = flip P g m s i j ∨ P u j = flip P g m s i j + 1)
    {S : Fin n → Prop} (some : ∃ j, S j) (diff : ∀ j, S j → P s j ≠ P u j)
    (stuck : ∀ j, S j → ∃ l, S l ∧ l ≠ j ∧
      ¬ (M.ok j l (P u j) (P s l) ∧ M.ok l j (P s l) (P u j))) : S i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,sj,all⟩ := escape tr pos low sm um some diff fun j sj => by
    have := on j
    rwa [flip_other fun e => no (by rw [← e]; exact sj)] at this
  obtain ⟨l,sl,ne,bad⟩ := stuck j sj
  exact bad (all l sl ne)

theorem stuck_set {p q : Fin n → Nat} (h : ¬ Loose M p q) :
    ∃ S : Fin n → Prop, (∃ i, S i) ∧ (∀ i, S i → p i ≠ q i) ∧
      ∀ j, S j → ∃ l, S l ∧ l ≠ j ∧ ¬ (M.ok j l (q j) (p l) ∧ M.ok l j (p l) (q j)) := by
  apply Classical.byContradiction
  intro none
  apply h
  intro S some diff
  apply Classical.byContradiction
  intro no
  refine none ⟨S,some,diff,fun j sj => ?_⟩
  apply Classical.byContradiction
  intro no'
  refine no ⟨j,sj,fun l sl ne => ?_⟩
  apply Classical.byContradiction
  intro bad
  exact no' ⟨l,sl,ne,bad⟩

theorem mark (S : Fin n → Prop) : ∃ f : Fin n → Nat, ∀ j, f j ≠ 0 ↔ S j := by
  have key : ∀ j, ∃ v : Nat, v ≠ 0 ↔ S j := fun j => by
    by_cases h : S j
    · exact ⟨1,fun _ => h,fun _ => by omega⟩
    · exact ⟨0,fun e => absurd rfl e,fun e => absurd e h⟩
  exact ⟨fun j => Classical.choose (key j),fun j => Classical.choose_spec (key j)⟩

/-- No cell is charged by three steps. -/
theorem three (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g)
    {t1 s1 t2 s2 t3 s3 : Nat} {i1 i2 i3 : Fin n} (a : Charge P g m t1 s1 i1)
    (b : Charge P g m t2 s2 i2) (c : Charge P g m t3 s3 i3)
    (ab : ∀ j, flip P g m s1 i1 j = flip P g m s2 i2 j)
    (ac : ∀ j, flip P g m s1 i1 j = flip P g m s3 i3 j)
    (n12 : t1 ≠ t2) (n13 : t1 ≠ t3) (n23 : t2 ≠ t3) : False := by
  have o1 := flip_on sh.track pos low a.le a.turn
  have o2 : ∀ j, P s2 j = flip P g m s1 i1 j ∨ P s2 j = flip P g m s1 i1 j + 1 :=
    fun j => by rw [ab j]; exact flip_on sh.track pos low b.le b.turn j
  have o3 : ∀ j, P s3 j = flip P g m s1 i1 j ∨ P s3 j = flip P g m s1 i1 j + 1 :=
    fun j => by rw [ac j]; exact flip_on sh.track pos low c.le c.turn j
  have d13 : P s1 i1 ≠ P s3 i1 := by
    obtain ⟨S,some,diff,stuck⟩ := stuck_set (tight sh pos low a c ac n13)
    exact diff i1 (must sh.track pos low a.le c.le o3 some diff stuck)
  have d23 : P s2 i2 ≠ P s3 i2 := by
    obtain ⟨S,some,diff,stuck⟩ := stuck_set
      (tight sh pos low b c (fun j => (ab j).symm.trans (ac j)) n23)
    exact diff i2 (must sh.track pos low b.le c.le (fun j => by rw [← ab j]; exact o3 j)
      some diff stuck)
  obtain ⟨S,some,diff,stuck⟩ := stuck_set (tight sh pos low a b ab n12)
  have s1i : S i1 := must sh.track pos low a.le b.le o2 some diff stuck
  obtain ⟨f,hf⟩ := mark fun j => S j ∧ P s3 j = P s2 j
  have other : ∀ j, S j → P s3 j ≠ P s1 j → P s3 j = P s2 j := by
    intro j sj ne
    have := diff j sj
    have := o1 j
    have := o2 j
    have := o3 j
    omega
  have start : f i1 ≠ 0 := (hf i1).2 ⟨s1i,other i1 s1i (Ne.symm d13)⟩
  obtain ⟨T,sub,tn,inn⟩ := core (fun j l => l ≠ j ∧
      ¬ (M.ok j l (P s2 j) (P s1 l) ∧ M.ok l j (P s1 l) (P s2 j))) _ f rfl ⟨i1,start⟩ (by
    intro j hj
    obtain ⟨sj,ej⟩ := (hf j).1 hj
    obtain ⟨l,sl,ne,bad⟩ := stuck j sj
    refine ⟨l,(hf l).2 ⟨sl,other l sl fun e => bad ?_⟩,ne,bad⟩
    have leg := sh.track.legal s3 c.le
    rw [← ej,← e]
    exact ⟨leg.fit j l (Ne.symm ne),leg.fit l j ne⟩)
  have t2 : T i2 := must sh.track pos low b.le a.le (fun j => by rw [← ab j]; exact o1 j) tn
    (fun j tj => Ne.symm (diff j ((hf j).1 (sub j tj)).1)) fun l tl => by
      obtain ⟨j,tj,ne,bad⟩ := inn l tl
      exact ⟨j,tj,Ne.symm ne,fun h => bad ⟨h.2,h.1⟩⟩
  exact d23 ((hf i2).1 (sub i2 t2)).2.symm

/-! ## The account -/

/-- The step from `t` leads to a new cell. -/
def Enters (P : Nat → Fin n → Nat) (g m t : Nat) : Prop :=
  t < m ∧ ∃ i, last P g m i (t+1) ≠ last P g m i t

/-- The step from `t` is entered under the cell `x`. With `b = 0` it leads to this cell. With
`b = 1` the next move of the same bar does. With `b = 2` it charges the cell. -/
def Entry (P : Nat → Fin n → Nat) (g m t : Nat) (x : Fin n → Nat) (b : Nat) : Prop :=
  (b = 0 ∧ Enters P g m t ∧ ∀ j, last P g m j (t+1) = x j) ∨
  (b = 1 ∧ ∃ i w, P (t+1) i ≠ P t i ∧ t < w ∧
    (∀ a, t+1 ≤ a → a < w → P (a+1) i = P a i) ∧ P (w+1) i ≠ P w i ∧ Enters P g m w ∧
    ∀ j, last P g m j (w+1) = x j) ∨
  (b = 2 ∧ ∃ s i, Charge P g m t s i ∧ ∀ j, flip P g m s i j = x j)

theorem entry (tr : Track M m P) (two : 2 ≤ g) (low : ∀ i, M.top i ≤ g) {t : Nat} (tm : t < m) :
    ∃ x b, Entry P g m t x b := by
  obtain ⟨i,sl⟩ := tr.step t tm
  have one := sl.one
  have mv : P (t+1) i ≠ P t i := by omega
  by_cases e : last P g m i (t+1) = last P g m i t
  · by_cases inn : 0 < P t i ∧ P t i < g
    · refine ⟨flip P g m t i,2,.inr (.inr ⟨rfl,t,i,⟨tm,mv,.inl rfl,inn.1,inn.2,?_⟩,fun _ => rfl⟩)⟩
      intro w tw wm rest mw
      have : t = w := by
        apply Classical.byContradiction
        intro ne
        exact mv (rest t (Nat.le_refl _) (by omega))
      subst this
      rw [← last_move (g := g) (m := m) mv,e]
    · have a := (tr.legal t (by omega)).low i
      have b := (tr.legal (t+1) (by omega)).low i
      have c := low i
      by_cases tn : Turn P g m (t+1) i
      · exact ⟨flip P g m (t+1) i,2,.inr (.inr ⟨rfl,t+1,i,⟨tm,mv,.inr rfl,tn⟩,fun _ => rfl⟩)⟩
      · have : ∃ w, t+1 ≤ w ∧ w < m ∧ (∀ a, t+1 ≤ a → a < w → P (a+1) i = P a i) ∧
            P (w+1) i ≠ P w i ∧ min (P w i) (P (w+1) i) ≠ last P g m i (t+1) := by
          apply Classical.byContradiction
          intro none
          apply tn
          refine ⟨by omega,by omega,fun w h k rest mw => ?_⟩
          apply Classical.byContradiction
          intro ne
          exact none ⟨w,h,k,rest,mw,ne⟩
        obtain ⟨w,h,k,rest,mw,ne⟩ := this
        have keep := (rest_keeps (P := P) (g := g) (m := m) i (w-(t+1)) (t+1)
          fun b hb hk => rest b hb (by omega)).2
        rw [show t+1+(w-(t+1)) = w by omega] at keep
        exact ⟨fun j => last P g m j (w+1),1,.inr (.inl ⟨rfl,i,w,mv,by omega,rest,mw,
          ⟨k,i,by rw [last_move mw,keep]; exact ne⟩,fun _ => rfl⟩)⟩
  · exact ⟨fun j => last P g m j (t+1),0,.inl ⟨rfl,⟨tm,i,e⟩,fun _ => rfl⟩⟩

theorem new_cell (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {a t : Nat}
    (h : Enters P g m t) (le : a ≤ t) (same : ∀ i, last P g m i a = last P g m i (t+1)) :
    False := by
  obtain ⟨tm,i,ne⟩ := h
  have := constant sh pos low (a := a) (b := t+1) (by omega) tm same (t-a) (by omega) i
  rw [show a+(t-a) = t by omega] at this
  exact ne (by rw [← same i,this])

theorem enters_once (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u : Nat}
    (a : Enters P g m t) (b : Enters P g m u)
    (same : ∀ i, last P g m i (t+1) = last P g m i (u+1)) : t = u := by
  apply Classical.byContradiction
  intro ne
  cases Nat.lt_or_gt_of_ne ne with
  | inl h => exact new_cell sh pos low b h same
  | inr h => exact new_cell sh pos low a h fun i => (same i).symm

theorem entry_once (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u b : Nat}
    {x : Fin n → Nat} (small : b < 2) (a : Entry P g m t x b) (c : Entry P g m u x b) :
    t = u := by
  rcases a with ⟨ha,ea,xa⟩ | ⟨ha,i,w,mt,tw,rt,mw,ea,xa⟩ | ⟨ha,_⟩
  · rcases c with ⟨_,ec,xc⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
    · exact enters_once sh pos low ea ec fun i => (xa i).trans (xc i).symm
    · omega
    · omega
  · rcases c with ⟨hc,_⟩ | ⟨_,k,v,mu,uv,ru,mv,ec,xc⟩ | ⟨hc,_⟩
    · omega
    · have same := enters_once sh pos low ea ec fun i => (xa i).trans (xc i).symm
      subst same
      have bar : k = i := by
        apply Classical.byContradiction
        intro ne
        exact mv ((sh.track.one ea.1 mw).2 k ne)
      subst bar
      apply Classical.byContradiction
      intro ne
      cases Nat.lt_or_gt_of_ne ne with
      | inl h => exact mu (rt u h uv)
      | inr h => exact mt (ru t h tw)
    · omega
  · omega

theorem entry_lt (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t b : Nat}
    {x : Fin n → Nat} (a : Entry P g m t x b) (j : Fin n) : x j < g := by
  rcases a with ⟨_,ea,xa⟩ | ⟨_,_,w,_,_,_,_,ea,xa⟩ | ⟨_,s,i,ch,xa⟩
  · rw [← xa j]; exact (last_ends tr pos low j (t+1) ea.1).1
  · rw [← xa j]; exact (last_ends tr pos low j (w+1) ea.1).1
  · rw [← xa j]; exact flip_lt tr pos low ch.le ch.turn j

/-- A charged cell is not the cell of a time. -/
theorem entry_apart (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u b : Nat}
    {x : Fin n → Nat} (small : b < 2) (a : Entry P g m t x b) (c : Entry P g m u x 2) :
    False := by
  rcases c with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨_,s,i,ch,xc⟩
  · omega
  · omega
  · rcases a with ⟨_,ea,xa⟩ | ⟨_,_,w,_,_,_,_,ea,xa⟩ | ⟨ha,_⟩
    · exact missed sh pos low ch.le (t := t+1) ea.1 ch.turn fun j => (xa j).trans (xc j).symm
    · exact missed sh pos low ch.le (t := w+1) ea.1 ch.turn fun j => (xa j).trans (xc j).symm
    · omega

/-- The first cell has no entry. -/
theorem entry_first (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t b : Nat}
    {x : Fin n → Nat} (a : Entry P g m t x b) (first : ∀ j, last P g m j 0 = x j) : False := by
  rcases a with ⟨_,ea,xa⟩ | ⟨_,_,w,_,_,_,_,ea,xa⟩ | ⟨_,s,i,ch,xa⟩
  · exact new_cell sh pos low ea (Nat.zero_le _) fun j => (first j).trans (xa j).symm
  · exact new_cell sh pos low ea (Nat.zero_le _) fun j => (first j).trans (xa j).symm
  · exact missed sh pos low ch.le (Nat.zero_le _) ch.turn fun j => (first j).trans (xa j).symm

theorem entry_three (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u v : Nat}
    {x : Fin n → Nat} (a : Entry P g m t x 2) (b : Entry P g m u x 2) (c : Entry P g m v x 2)
    (tu : t < u) (uv : u < v) : False := by
  rcases a with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,s1,i1,ca,xa⟩
  · omega
  · omega
  rcases b with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,s2,i2,cb,xb⟩
  · omega
  · omega
  rcases c with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,s3,i3,cc,xc⟩
  · omega
  · omega
  exact three sh pos low ca cb cc (fun j => (xa j).trans (xb j).symm)
    (fun j => (xa j).trans (xc j).symm) (by omega) (by omega) (by omega)

/-- The number of a step: twice the number of its cell, and one more for a second entry. -/
def Number (P : Nat → Fin n → Nat) (g m t v : Nat) : Prop :=
  ∃ x b, Entry P g m t x b ∧
    ((b < 2 ∧ v = 2 * code g n (ext x) + b) ∨
     (b = 2 ∧ (∃ u, u < t ∧ Entry P g m u x 2) ∧ v = 2 * code g n (ext x) + 1) ∨
     (b = 2 ∧ (¬ ∃ u, u < t ∧ Entry P g m u x 2) ∧ v = 2 * code g n (ext x)))

/-- Whatever the kind of entry, the number of a step is twice that of its cell or one more. -/
theorem number_cell {v c b : Nat} {A B : Prop} (h : (b < 2 ∧ v = 2 * c + b) ∨
    (b = 2 ∧ A ∧ v = 2 * c + 1) ∨ (b = 2 ∧ B ∧ v = 2 * c)) : v = 2 * c ∨ v = 2 * c + 1 := by
  rcases h with ⟨h,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩
  · omega
  · exact .inr e
  · exact .inl e

theorem half {a b v : Nat} (h : v = 2 * a ∨ v = 2 * a + 1) (k : v = 2 * b ∨ v = 2 * b + 1) :
    a = b := by omega

theorem number (tr : Track M m P) (two : 2 ≤ g) (low : ∀ i, M.top i ≤ g) {t : Nat} (tm : t < m) :
    ∃ v, Number P g m t v := by
  obtain ⟨x,b,e⟩ := entry tr two low tm
  by_cases h : b < 2
  · exact ⟨_,x,b,e,.inl ⟨h,rfl⟩⟩
  · have hb : b = 2 := by
      rcases e with ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ <;> omega
    by_cases k : ∃ u, u < t ∧ Entry P g m u x 2
    · exact ⟨_,x,b,e,.inr (.inl ⟨hb,k,rfl⟩)⟩
    · exact ⟨_,x,b,e,.inr (.inr ⟨hb,k,rfl⟩)⟩

theorem ext_digit {x : Fin n → Nat} (h : ∀ j, x j < g) : ∀ j, j < n → ext x j < g :=
  fun j hj => by rw [ext_lt _ hj]; exact h _

theorem same_cell {x y : Fin n → Nat} (hx : ∀ j, x j < g) (hy : ∀ j, y j < g)
    (e : code g n (ext x) = code g n (ext y)) : x = y := by
  funext j
  have := code_inj n (ext_digit hx) (ext_digit hy) e j.val j.isLt
  rwa [ext_fin,ext_fin] at this

theorem number_once (sh : Short M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u v : Nat}
    (a : Number P g m t v) (c : Number P g m u v) : t = u := by
  obtain ⟨x,b,ea,ha⟩ := a
  obtain ⟨y,d,ec,hc⟩ := c
  have cells := half (number_cell ha) (number_cell hc)
  have := same_cell (entry_lt sh.track pos low ea) (entry_lt sh.track pos low ec) cells
  subst this
  rcases ha with ⟨hb,va⟩ | ⟨hb,old,va⟩ | ⟨hb,old,va⟩
  · rcases hc with ⟨hd,vc⟩ | ⟨hd,_,_⟩ | ⟨hd,_,_⟩
    · have : b = d := by omega
      subst this
      exact entry_once sh pos low hb ea ec
    · subst hd; exact (entry_apart sh pos low hb ea ec).elim
    · subst hd; exact (entry_apart sh pos low hb ea ec).elim
  · subst hb
    rcases hc with ⟨hd,_⟩ | ⟨hd,old',_⟩ | ⟨_,_,vc⟩
    · exact (entry_apart sh pos low hd ec ea).elim
    · subst hd
      obtain ⟨r,rt,er⟩ := old
      obtain ⟨s,su,es⟩ := old'
      apply Classical.byContradiction
      intro ne
      cases Nat.lt_or_gt_of_ne ne with
      | inl h => exact entry_three sh pos low er ea ec rt h
      | inr h => exact entry_three sh pos low es ec ea su h
    · omega
  · subst hb
    rcases hc with ⟨hd,_⟩ | ⟨_,_,vc⟩ | ⟨hd,old',_⟩
    · exact (entry_apart sh pos low hd ec ea).elim
    · omega
    · subst hd
      apply Classical.byContradiction
      intro ne
      cases Nat.lt_or_gt_of_ne ne with
      | inl h => exact old' ⟨t,h,ea⟩
      | inr h => exact old ⟨u,h,ec⟩

/-- A shortest play of `m` moves leaves two places free in the account of `2g^n` places. -/
theorem short_bound (sh : Short M m P) (two : 2 ≤ g) (low : ∀ i, M.top i ≤ g) :
    m + 2 ≤ 2 * g^n := by
  have pos : 0 < g := by omega
  apply Classical.byContradiction
  intro big
  let z : Nat := code g n (ext fun j => last P g m j 0)
  have hz : z < g^n := code_lt n (ext_digit fun j => (last_ends sh.track pos low j 0 (by omega)).1)
  have pick : ∀ t, ∃ v, (t < m → Number P g m t v) ∧ (¬ t < m → v = 2 * z + (t - m)) := by
    intro t
    by_cases h : t < m
    · obtain ⟨v,hv⟩ := number sh.track two low h
      exact ⟨v,fun _ => hv,fun k => absurd h k⟩
    · exact ⟨_,fun k => absurd k h,fun _ => rfl⟩
  have small : ∀ t v, Number P g m t v → v < 2 * g^n ∧ v ≠ 2 * z ∧ v ≠ 2 * z + 1 := by
    intro t v h
    obtain ⟨x,b,e,hv⟩ := h
    replace hv := number_cell hv
    have lx := entry_lt sh.track pos low e
    have cx := code_lt n (ext_digit lx)
    have : code g n (ext x) ≠ z := by
      intro eq
      have := same_cell lx (fun j => (last_ends sh.track pos low j 0 (by omega)).1) eq
      exact entry_first sh pos low e fun j => by rw [this]
    omega
  obtain ⟨a,b,ab,hb,same⟩ := pigeon (2 * g^n) (fun t => Classical.choose (pick t)) (by
    intro t ht
    show Classical.choose (pick t) < _
    have h := Classical.choose_spec (pick t)
    by_cases k : t < m
    · exact (small t _ (h.1 k)).1
    · rw [h.2 k]; omega)
  have ha := Classical.choose_spec (pick a)
  have hc := Classical.choose_spec (pick b)
  replace same : Classical.choose (pick a) = Classical.choose (pick b) := same
  rw [← same] at hc
  by_cases ka : a < m
  · by_cases kb : b < m
    · have := number_once sh pos low (ha.1 ka) (hc.1 kb)
      omega
    · have x := small a _ (ha.1 ka)
      have y := hc.2 kb
      omega
  · have x := ha.2 ka
    have y := hc.2 (by omega)
    omega

end

/-! ## The theorem -/

/-- With at most `g+1` places per bar and `g` at least 2, every shortest play of `n` bars has at
most `2g^n-2` moves. -/
theorem longest_play {n g d : Nat} (M : Machine (Fin n)) (two : 2 ≤ g) (low : ∀ i, M.top i ≤ g)
    {p q : Fin n → Nat} (lp : M.Legal p) (h : Distance M p q d) : d + 2 ≤ 2 * g^n := by
  obtain ⟨P,sh⟩ := short_of_distance lp h
  exact short_bound sh two low

/-- With three places per bar the largest distance is exactly `2(2^n-1)`. -/
theorem three_exact (n : Nat) :
    (∀ (M : Machine (Fin n)) (p q : Fin n → Nat) (d : Nat), (∀ i, M.top i ≤ 2) → M.Legal p →
      Distance M p q d → d ≤ 2 * (2^n - 1)) ∧
    ∃ (M : Machine (Fin n)) (p q : Fin n → Nat), (∀ i, M.top i ≤ 2) ∧ M.Legal p ∧
      Distance M p q (2 * (2^n - 1)) :=
  ⟨fun M p q d low lp h => by have := longest_play M (Nat.le_refl 2) low lp h; omega,
    rings n,allOut n,lastIn n,fun _ => Nat.le_refl 2,allOut_legal,rings_length n⟩

end LongestPlays
