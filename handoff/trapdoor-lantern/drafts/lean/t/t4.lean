-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace LooseLantern

variable {K M : Nat}

/-! ### The lantern -/

/-- The parts that move: one wheel on each of `K` floors, wheel 0 on top, and `M` bars. -/
inductive Part (K M : Nat)
  | wheel (i : Fin K)
  | bar (j : Fin M)
  deriving DecidableEq

/-- Where every part stands. A wheel that has gone once around counts on. -/
abbrev Places (K M : Nat) := Part K M → Int

/-- The drawing of a lantern. -/
structure Lantern (K M : Nat) where
  /-- Stations in one full turn of a wheel. -/
  round : Nat
  /-- The highest stop of each bar. The lowest is 0. -/
  top : Fin M → Nat
  /-- Wheel `i` at station `w` would run into bar `j` at stop `b`. -/
  clash : Fin K → Fin M → Int → Int → Prop
  /-- Station of the hole in wheel `i` while the wheel stands at 0. -/
  hole : Fin K → Int
  /-- Station of the door in the base. -/
  door : Int

/-- Rules of play. They say which places fit and when the marble can leave floor `f`. -/
structure Rules (K M : Nat) where
  fits : Places K M → Prop
  falls : Places K M → Nat → Prop

/-- Where the hole of floor `f` is when a station is `N` ticks wide. Below the last floor it is the
door. -/
def Lantern.out (L : Lantern K M) (N : Nat) (x : Places K M) (f : Nat) : Int :=
  if h : f < K then x (.wheel ⟨f, h⟩) + L.hole ⟨f, h⟩ * N else L.door * N

/-- **Play at stations.** No wheel meets a bar at a forbidden crossing. The marble falls when two
holes stand exactly one above the other. -/
def Lantern.stations (L : Lantern K M) : Rules K M where
  fits s := (∀ j, 0 ≤ s (.bar j) ∧ s (.bar j) ≤ L.top j) ∧
    ∀ i j, ¬ L.clash i j (s (.wheel i) % L.round) (s (.bar j))
  falls s f := ∃ turns : Int, L.out 1 s f = L.out 1 s (f + 1) + turns * L.round

/-- **Loose play.** A part may stop at any tick. There are `N` ticks from one station to the next.
A forbidden crossing blocks every place where the wheel is less than `A` ticks and the bar less
than `B` ticks away from it. The marble may fall to the next wheel as soon as the holes are within
`D` ticks, and out of the door within `E`. -/
def Lantern.loose (L : Lantern K M) (N A B D E : Nat) : Rules K M where
  fits x := (∀ j, 0 ≤ x (.bar j) ∧ x (.bar j) ≤ L.top j * N) ∧
    ∀ i j w b, L.clash i j (w % L.round) b →
      ¬ ((x (.wheel i) - w * N).natAbs < A ∧ (x (.bar j) - b * N).natAbs < B)
  falls x f := ∃ turns : Int,
    (L.out N x f - L.out N x (f + 1) - turns * L.round * N).natAbs ≤ if f + 1 < K then D else E

/-- The same places counted in ticks. -/
def ticks (N : Nat) (s : Places K M) : Places K M := fun p => s p * N

/-! ### Plays -/

/-- One unit forward or back. -/
def step (up : Bool) : Int := if up then 1 else -1

/-- Part `p` moves one unit and every other part stays. -/
def Moves (p : Part K M) (up : Bool) (x y : Places K M) : Prop :=
  y p = x p + step up ∧ ∀ q, q ≠ p → y q = x q

/-- A play with one hand, from places `x` with the marble on floor `f`. The number counts hand
moves. One hand move takes one part in one direction as far as the hand likes. The entry after the
number is the part the hand holds and the direction. The marble falls on its way or later. When
`eager` is set it never waits: nothing moves while the marble can still fall. -/
inductive Play (R : Rules K M) (eager : Prop) (x : Places K M) (f : Nat) :
    Nat → Option (Part K M × Bool) → Places K M → Nat → Prop
  | start : R.fits x → Play R eager x f 0 none x f
  | push {k held y g p up z} : Play R eager x f k held y g → (eager → g < K → ¬ R.falls y g) →
      Moves p up y z → R.fits z → Play R eager x f (k + 1) (some (p, up)) z g
  | on {k y g p up z} : Play R eager x f k (some (p, up)) y g → (eager → g < K → ¬ R.falls y g) →
      Moves p up y z → R.fits z → Play R eager x f k (some (p, up)) z g
  | fall {k held y g} : Play R eager x f k held y g → g < K → R.falls y g →
      Play R eager x f k held y (g + 1)

/-- A play with any number of hands. All parts may move at once, each by at most one tick from one
moment to the next. -/
inductive Together (R : Rules K M) (x : Places K M) (f : Nat) : Places K M → Nat → Prop
  | start : R.fits x → Together R x f x f
  | move {y g z} : Together R x f y g → (∀ p, (z p - y p).natAbs ≤ 1) → R.fits z →
      Together R x f z g
  | fall {y g} : Together R x f y g → g < K → R.falls y g → Together R x f y (g + 1)

/-- The marble gets from the top floor out of the door with at most `k` hand moves. -/
def Out (R : Rules K M) (eager : Prop) (x : Places K M) (k : Nat) : Prop :=
  ∃ m held y, m ≤ k ∧ Play R eager x 0 m held y K

/-! ### Ticks and stations -/

section Ticks

variable {N : Nat} {a b z : Int}

theorem less_of_ticks (h : a * N < b * N) : a < b :=
  Int.lt_of_mul_lt_mul_right h (Int.ofNat_nonneg N)

/-- Two stations less than one station apart are the same. -/
theorem station_eq (h : a * N < b * N + N) (h' : b * N < a * N + N) : a = b := by
  have one : a < b + 1 := less_of_ticks (N := N) (by rw [Int.add_mul]; omega)
  have two : b < a + 1 := less_of_ticks (N := N) (by rw [Int.add_mul]; omega)
  omega

/-- Rounding down. -/
theorem floor_spec (pos : 0 < N) (z : Int) : z / N * N ≤ z ∧ z < z / N * N + N := by
  have h := Int.ediv_add_emod' z N
  have low := Int.emod_nonneg z (b := N) (by omega)
  have high := Int.emod_lt_of_pos z (b := N) (by omega)
  omega

theorem floor_eq (h : a * N ≤ z) (h' : z < a * N + N) : z / N = a := by
  have := floor_spec (N := N) (by omega) z
  exact station_eq (N := N) (by omega) (by omega)

/-- If fewer than `n` whole numbers are spoiled, one of any `n` in a row is not. -/
theorem unspoiled (low : Int) : ∀ (n : Nat) (l : List Int), l.length < n →
    ∃ c, low ≤ c ∧ c < low + n ∧ c ∉ l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    by_cases last : low + n ∈ l
    · have short := List.length_erase_of_mem last
      have some := List.length_pos_of_mem last
      obtain ⟨c, c1, c2, c3⟩ := unspoiled low n (l.erase (low + n)) (by omega)
      exact ⟨c, c1, by omega, fun cl => c3 ((List.mem_erase_of_ne (by omega)).2 cl)⟩
    · exact ⟨low + n, by omega, by omega, last⟩

/-- Places `d` ticks apart go to the same station, except for `d` of the shifts. -/
theorem same_floor (pos : 0 < N) (y : Int) (d : Nat) : ∃ l : List Int, l.length = d ∧
    ∀ c : Int, 0 ≤ c → c < N → c ∉ l → (y + d + c) / N = (y + c) / N := by
  refine ⟨(List.range d).map fun i : Nat => (-y - ((i : Int) + 1)) % (N : Int), by simp,
    fun c c0 c1 free => ?_⟩
  have h := floor_spec pos (y + c)
  apply floor_eq (by omega)
  apply Classical.byContradiction
  intro far
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ (y + c) / N * N + N - y - c - 1 by omega)
  apply free
  refine List.mem_map.2 ⟨i, List.mem_range.2 (by omega), ?_⟩
  have e : -y - ((i : Int) + 1) = c + (-((y + c) / N) - 1) * N := by
    rw [Int.sub_mul, Int.neg_mul]
    omega
  rw [e, Int.add_mul_emod_self, Int.emod_eq_of_lt c0 c1]

end Ticks
/-! ### Rounding a loose lantern to stations -/

/-- Every part. -/
def parts (K M : Nat) : List (Part K M) :=
  ((List.range K).filterMap fun i => if h : i < K then some (.wheel ⟨i, h⟩) else none) ++
    (List.range M).filterMap fun j => if h : j < M then some (.bar ⟨j, h⟩) else none

theorem mem_parts : ∀ p : Part K M, p ∈ parts K M
  | .wheel i => List.mem_append.2 (.inl (List.mem_filterMap.2
      ⟨i.val, List.mem_range.2 i.isLt, by rw [dif_pos i.isLt]⟩))
  | .bar j => List.mem_append.2 (.inr (List.mem_filterMap.2
      ⟨j.val, List.mem_range.2 j.isLt, by rw [dif_pos j.isLt]⟩))

/-- How close a part must be to a station to be caught by a crossing there. -/
def reach (A B : Nat) : Part K M → Nat
  | .wheel _ => A
  | .bar _ => B

/-- Every part is caught by the station that `s` gives it. -/
def Near (N A B : Nat) (x s : Places K M) : Prop :=
  ∀ p, (x p - s p * N).natAbs < reach A B p

section Rounding

variable {L : Lantern K M} {N A B D E : Nat} {x y s t u v : Places K M} {f g : Nat}

/-- Stations near a loose lantern that fits also fit. -/
theorem fits_near (bars' : B ≤ N) (fit : (L.loose N A B D E).fits x) (h : Near N A B x s) :
    L.stations.fits s := by
  refine ⟨fun j => ?_, fun i j c => fit.2 i j _ _ c ⟨h (.wheel i), h (.bar j)⟩⟩
  have r := fit.1 j
  have c : (x (.bar j) - s (.bar j) * N).natAbs < B := h (.bar j)
  constructor
  · have : -1 < s (.bar j) := less_of_ticks (N := N) (by omega)
    omega
  · have : s (.bar j) < L.top j + 1 := less_of_ticks (N := N) (by rw [Int.add_mul]; omega)
    omega

/-- Some play from `s` and floor `f` leads to `t` and floor `g`. -/
def Leads (L : Lantern K M) (s : Places K M) (f : Nat) (t : Places K M) (g : Nat) : Prop :=
  ∃ k held, Play L.stations False s f k held t g

/-- The places `u` with part `p` put at station `c`. -/
def put (u : Places K M) (p : Part K M) (c : Int) : Places K M := fun q => if q = p then c else u q

theorem Leads.put (h : Leads L s f u g) (p : Part K M) (c : Int) (close : (c - u p).natAbs ≤ 1)
    (fit : L.stations.fits (put u p c)) : Leads L s f (put u p c) g := by
  obtain ⟨k, held, play⟩ := h
  have rest : ∀ q, q ≠ p → LooseLantern.put u p c q = u q := fun q qp => if_neg qp
  have self : LooseLantern.put u p c p = c := if_pos rfl
  have cases : c = u p ∨ c = u p + 1 ∨ c = u p - 1 := by omega
  rcases cases with e | e | e
  · have same : LooseLantern.put u p c = u := by
      funext q
      by_cases qp : q = p
      · rw [qp, self, e]
      · exact rest q qp
    rw [same]
    exact ⟨k, held, play⟩
  · exact ⟨k + 1, some (p, true), .push play (fun no => no.elim) ⟨by rw [self, e]; rfl, rest⟩ fit⟩
  · exact ⟨k + 1, some (p, false), .push play (fun no => no.elim) ⟨by rw [self, e]; rfl, rest⟩ fit⟩

/-- All stations near one loose position lead to each other, one part at a time. -/
theorem Leads.near (wheels' : A ≤ N) (bars' : B ≤ N) (fit : (L.loose N A B D E).fits x)
    (h : Leads L s f u g) (nu : Near N A B x u) (nv : Near N A B x v) : Leads L s f v g := by
  have small : ∀ p : Part K M, reach A B p ≤ N := by
    intro p
    cases p <;> assumption
  have go : ∀ (l : List (Part K M)) (u : Places K M), Leads L s f u g → Near N A B x u →
      (∀ p, p ∉ l → v p = u p) → Leads L s f v g := by
    intro l
    induction l with
    | nil =>
      intro u h _ same
      rw [show v = u from funext fun p => same p (List.not_mem_nil p)]
      exact h
    | cons p l ih =>
      intro u h nu same
      have nw : Near N A B x (LooseLantern.put u p (v p)) := by
        intro q
        unfold LooseLantern.put
        split
        · rename_i qp; rw [qp]; exact nv p
        · exact nu q
      have a := nu p
      have b := nv p
      have c := small p
      have one : v p < u p + 2 := less_of_ticks (N := N) (by rw [Int.add_mul]; omega)
      have two : u p < v p + 2 := less_of_ticks (N := N) (by rw [Int.add_mul]; omega)
      refine ih _ (h.put p (v p) (by omega) (fits_near bars' fit nw)) nw fun q ql => ?_
      unfold LooseLantern.put
      split
      · rename_i qp; rw [qp]
      · rename_i qp
        exact same q fun m => (List.mem_cons.1 m).elim qp ql
  exact go (parts K M) u h nu fun p no => (no (mem_parts p)).elim

/-- When every part moves by at most one tick, some stations are near before and after. -/
theorem near_both (wheels : N + 1 < 2 * A) (wheels' : A ≤ N) (bars : N + 1 < 2 * B) (bars' : B ≤ N)
    (small : ∀ p, (y p - x p).natAbs ≤ 1) : ∃ u, Near N A B x u ∧ Near N A B y u := by
  have wide : ∀ p : Part K M, N + 1 < 2 * reach A B p := by
    intro p
    cases p <;> assumption
  have le : ∀ p : Part K M, reach A B p ≤ N := by
    intro p
    cases p <;> assumption
  have each : ∀ p, ∃ c : Int, (x p - c * N).natAbs < reach A B p ∧
      (y p - c * N).natAbs < reach A B p := by
    intro p
    have a := small p
    have b := wide p
    have pos : 0 < N := by have := le p; omega
    by_cases up : x p ≤ y p
    · have h := floor_spec pos (x p + (N + 1 - reach A B p))
      exact ⟨(x p + (N + 1 - reach A B p)) / N, by omega, by omega⟩
    · have h := floor_spec pos (y p + (N + 1 - reach A B p))
      exact ⟨(y p + (N + 1 - reach A B p)) / N, by omega, by omega⟩
  exact ⟨fun p => Classical.choose (each p), fun p => (Classical.choose_spec (each p)).1,
    fun p => (Classical.choose_spec (each p)).2⟩

/-- Every wheel goes `c` ticks forward and then back to the last station. Every bar does the same
with `B - 1` ticks. -/
def rounded (N B : Nat) (c : Int) (x : Places K M) : Places K M
  | .wheel i => (x (.wheel i) + c) / N
  | .bar j => (x (.bar j) + (B - 1 : Int)) / N

/-- The ticks that part `p` goes forward before it is rounded. -/
def shift (B : Nat) (c : Int) : Part K M → Int
  | .wheel _ => c
  | .bar _ => B - 1

theorem rounded_eq (c : Int) (x : Places K M) (p : Part K M) :
    rounded N B c x p = (x p + shift B c p) / N := by
  cases p <;> rfl

theorem rounded_near (pos : 0 < N) (bars : N < 2 * B) {c : Int}
    (low : (N : Int) - A ≤ c) (high : c < A) : Near N A B x (rounded N B c x) := by
  intro p
  rw [rounded_eq]
  have h := floor_spec pos (x p + shift B c p)
  cases p <;> simp only [shift, reach] at h ⊢ <;> omega

/-- The shifts at which a fall is no longer seen at the stations are few. -/
theorem few_spoiled (pos : 0 < N) (wheels' : A ≤ N)
    (fl : (L.loose N A B D E).falls x g) (hg : g < K) :
    ∃ l : List Int, l.length ≤ (if g + 1 < K then D else E - (N - A)) ∧
      ∀ c : Int, (N : Int) - A ≤ c → c < A → c ∉ l → L.stations.falls (rounded N B c x) g := by
  obtain ⟨n, h⟩ := fl
  by_cases next : g + 1 < K
  · rw [if_pos next] at h ⊢
    simp only [Lantern.out, dif_pos hg, dif_pos next] at h
    generalize hw : x (.wheel ⟨g, hg⟩) = w at h
    generalize hv : x (.wheel ⟨g + 1, next⟩) = v at h
    -- it is enough that both wheels round alike
    have enough : ∀ c : Int,
        (v + (w + L.hole ⟨g, hg⟩ * N - (v + L.hole ⟨g + 1, next⟩ * N) - n * L.round * N) + c) / N
          = (v + c) / N → L.stations.falls (rounded N B c x) g := by
      intro c e
      refine ⟨n, ?_⟩
      simp only [Lantern.out, dif_pos hg, dif_pos next, rounded, hw, hv]
      have s := floor_spec pos
        (v + (w + L.hole ⟨g, hg⟩ * N - (v + L.hole ⟨g + 1, next⟩ * N) - n * L.round * N) + c)
      rw [e] at s
      have r : (w + c) / N = (v + c) / N + (L.hole ⟨g + 1, next⟩ + n * L.round - L.hole ⟨g, hg⟩) :=
        by
          apply floor_eq <;> rw [Int.add_mul, Int.sub_mul, Int.add_mul] <;> omega
      rw [r]
      omega
    generalize w + L.hole ⟨g, hg⟩ * N - (v + L.hole ⟨g + 1, next⟩ * N) - n * L.round * N = d
      at h enough
    by_cases sign : 0 ≤ d
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le sign
      obtain ⟨l, len, ok⟩ := same_floor pos v m
      exact ⟨l, by omega, fun c c0 c1 free => enough c (ok c (by omega) (by omega) free)⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
      obtain ⟨l, len, ok⟩ := same_floor pos (v + d) m
      refine ⟨l, by omega, fun c c0 c1 free => enough c ?_⟩
      have e := ok c (by omega) (by omega) free
      rw [show v + d + (m : Int) = v by omega] at e
      exact e.symm
  · rw [if_neg next] at h ⊢
    simp only [Lantern.out, dif_pos hg, dif_neg next] at h
    generalize hw : x (.wheel ⟨g, hg⟩) = w at h
    have enough : ∀ c : Int,
        0 ≤ w + L.hole ⟨g, hg⟩ * N - L.door * N - n * L.round * N + c →
        w + L.hole ⟨g, hg⟩ * N - L.door * N - n * L.round * N + c < N →
        L.stations.falls (rounded N B c x) g := by
      intro c a b
      refine ⟨n, ?_⟩
      simp only [Lantern.out, dif_pos hg, dif_neg next, rounded, hw]
      have r : (w + c) / N = L.door + n * L.round - L.hole ⟨g, hg⟩ := by
        apply floor_eq <;> rw [Int.sub_mul, Int.add_mul] <;> omega
      rw [r]
      omega
    generalize w + L.hole ⟨g, hg⟩ * N - L.door * N - n * L.round * N = d at h enough
    by_cases sign : 0 ≤ d
    · refine ⟨(List.range (E - (N - A))).map fun i : Nat => (A : Int) - 1 - i, by simp,
        fun c c0 c1 free => enough c (by omega) ?_⟩
      apply Classical.byContradiction
      intro far
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (A : Int) - 1 - c by omega)
      exact free (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), by omega⟩)
    · refine ⟨(List.range (E - (N - A))).map fun i : Nat => (N : Int) - A + i, by simp,
        fun c c0 c1 free => enough c ?_ (by omega)⟩
      apply Classical.byContradiction
      intro far
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - ((N : Int) - A) by omega)
      exact free (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), by omega⟩)

/-- Ticks of stations round to the stations. -/
theorem near_ticks (wheels' : A ≤ N) (bars' : B ≤ N) (h : Near N A B (ticks N s) u) : u = s := by
  funext p
  have a := h p
  have b : reach A B p ≤ N := by cases p <;> assumption
  simp only [ticks] at a
  exact station_eq (N := N) (by omega) (by omega)

end Rounding

/-! ### Any number of hands -/

/-- Every station near a loose play is reached at stations, with the marble on the same floor. -/
theorem follow_together {L : Lantern K M} {N A B D E : Nat}
    (wheels : N + 1 < 2 * A) (wheels' : A ≤ N) (bars : N + 1 < 2 * B) (bars' : B ≤ N)
    (drop : D + N < 2 * A) (door : E < A) {s y : Places K M} {f g : Nat}
    (play : Together (L.loose N A B D E) (ticks N s) f y g) :
    (L.loose N A B D E).fits y ∧ ∀ u, Near N A B y u → Leads L s f u g := by
  have pos : 0 < N := by omega
  induction play with
  | start fit =>
    refine ⟨fit, fun u h => ?_⟩
    have e := near_ticks wheels' bars' h
    rw [e] at h ⊢
    exact ⟨0, none, .start (fits_near bars' fit h)⟩
  | @move y g z _ small fit ih =>
    refine ⟨fit, fun u h => ?_⟩
    obtain ⟨c, c1, c2⟩ := near_both wheels wheels' bars bars' small
    exact (ih.2 c c1).near wheels' bars' fit c2 h
  | @fall y g _ hg fl ih =>
    refine ⟨ih.1, fun u h => ?_⟩
    obtain ⟨l, len, ok⟩ := few_spoiled pos wheels' fl hg
    obtain ⟨c, c0, c1, free⟩ := unspoiled ((N : Int) - A) (2 * A - N) l (by split at len <;> omega)
    have close : Near N A B y (rounded N B c y) :=
      rounded_near pos (by omega) c0 (by omega)
    obtain ⟨k, held, play⟩ := ih.2 _ close
    have down : Leads L s f (rounded N B c y) (g + 1) :=
      ⟨k, held, .fall play hg (ok c c0 (by omega) free)⟩
    exact down.near wheels' bars' ih.1 close h

/-! ### One hand -/

/-- So many shifts at most are spoiled by the falls from the top floor down to floor `g`. -/
def spoiled (K D X : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 => spoiled K D X g + if g + 1 < K then D else X

theorem spoiled_before {K D X : Nat} : ∀ g, g < K → spoiled K D X g = g * D
  | 0, _ => by simp [spoiled]
  | g + 1, h => by rw [spoiled, if_pos h, spoiled_before g (by omega), Nat.succ_mul]

theorem spoiled_all (K D X : Nat) : spoiled K D X K ≤ (K - 1) * D + X := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [spoiled, if_neg (by omega), spoiled_before k (by omega), Nat.add_sub_cancel]
    exact Nat.le_refl _

/-- While a part moves by one tick its station stays or moves by one. -/
theorem rounded_step {N B : Nat} (pos : 0 < N) {y z : Places K M} {p : Part K M} {up : Bool}
    (c : Int) (m : Moves p up y z) :
    rounded N B c z = rounded N B c y ∨ Moves p up (rounded N B c y) (rounded N B c z) := by
  have rest : ∀ q, q ≠ p → rounded N B c z q = rounded N B c y q := by
    intro q qp
    rw [rounded_eq, rounded_eq, m.2 q qp]
  have a := floor_spec pos (y p + shift B c p)
  have b := floor_spec pos (z p + shift B c p)
  have e := m.1
  have self : rounded N B c z p = rounded N B c y p ∨
      rounded N B c z p = rounded N B c y p + step up := by
    rw [rounded_eq, rounded_eq]
    generalize (y p + shift B c p) / N = i at a ⊢
    generalize (z p + shift B c p) / N = j at b ⊢
    have one : j < i + 2 := less_of_ticks (N := N) (by
      rw [Int.add_mul]; cases up <;> simp only [step] at e <;> simp at e <;> omega)
    have two : i < j + 2 := less_of_ticks (N := N) (by
      rw [Int.add_mul]; cases up <;> simp only [step] at e <;> simp at e <;> omega)
    cases up
    · have : j < i + 1 := less_of_ticks (N := N) (by
        rw [Int.add_mul]; simp only [step] at e; simp at e; omega)
      simp only [step]; simp; omega
    · have : i < j + 1 := less_of_ticks (N := N) (by
        rw [Int.add_mul]; simp only [step] at e; simp at e; omega)
      simp only [step]; simp; omega
  rcases self with same | on
  · left
    funext q
    by_cases qp : q = p
    · rw [qp]; exact same
    · exact rest q qp
  · exact .inr ⟨on, rest⟩

/-- Except for few shifts, the rounded lantern follows a loose play with no more hand moves. -/
theorem follow {L : Lantern K M} {N A B D E : Nat} (wheels : N < 2 * A) (wheels' : A ≤ N)
    (bars : N < 2 * B) (bars' : B ≤ N) {s y : Places K M} {f g k : Nat} {held}
    (play : Play (L.loose N A B D E) False (ticks N s) f k held y g) :
    (L.loose N A B D E).fits y ∧ ∃ l : List Int,
      l.length + spoiled K D (E - (N - A)) f ≤ spoiled K D (E - (N - A)) g ∧
      ∀ c : Int, (N : Int) - A ≤ c → c < A → c ∉ l → ∃ m now,
        Play L.stations False s f m now (rounded N B c y) g ∧ (m < k ∨ m = k ∧ now = held) := by
  have pos : 0 < N := by omega
  induction play with
  | start fit =>
    refine ⟨fit, [], by simp, fun c c0 c1 _ => ⟨0, none, ?_, .inr ⟨rfl, rfl⟩⟩⟩
    have close := rounded_near (x := ticks N s) pos bars c0 c1
    have e := near_ticks wheels' bars' close
    rw [e] at close ⊢
    exact .start (fits_near bars' fit close)
  | @push k held y g p up z _ _ move fit ih =>
    obtain ⟨_, l, len, ok⟩ := ih
    refine ⟨fit, l, len, fun c c0 c1 free => ?_⟩
    obtain ⟨m, now, play, count⟩ := ok c c0 c1 free
    rcases rounded_step (B := B) pos c move with e | moved
    · rw [e]; exact ⟨m, now, play, by omega⟩
    · have fit' := fits_near bars' fit (rounded_near (x := z) pos bars c0 c1)
      refine ⟨m + 1, _, .push play (fun no => no.elim) moved fit', ?_⟩
      by_cases e : m = k
      · exact .inr ⟨by omega, rfl⟩
      · exact .inl (by omega)
  | @on k y g p up z _ _ move fit ih =>
    obtain ⟨_, l, len, ok⟩ := ih
    refine ⟨fit, l, len, fun c c0 c1 free => ?_⟩
    obtain ⟨m, now, play, count⟩ := ok c c0 c1 free
    rcases rounded_step (B := B) pos c move with e | moved
    · rw [e]; exact ⟨m, now, play, count⟩
    · have fit' := fits_near bars' fit (rounded_near (x := z) pos bars c0 c1)
      rcases count with less | ⟨rfl, rfl⟩
      · refine ⟨m + 1, _, .push play (fun no => no.elim) moved fit', ?_⟩
        by_cases e : m + 1 = k
        · exact .inr ⟨e, rfl⟩
        · exact .inl (by omega)
      · exact ⟨m, _, .on play (fun no => no.elim) moved fit', .inr ⟨rfl, rfl⟩⟩
  | @fall k held y g _ hg fl ih =>
    obtain ⟨fit, l, len, ok⟩ := ih
    obtain ⟨l', len', ok'⟩ := few_spoiled pos wheels' fl hg
    refine ⟨fit, l ++ l', by rw [List.length_append, spoiled]; omega, fun c c0 c1 free => ?_⟩
    obtain ⟨m, now, play, count⟩ := ok c c0 c1 fun h => free (List.mem_append.2 (.inl h))
    exact ⟨m, now, .fall play hg (ok' c c0 c1 fun h => free (List.mem_append.2 (.inr h))), count⟩

/-! ### A marble that never waits -/

section Eager

variable {R : Rules K M} {x y : Places K M} {f g k : Nat} {held : Option (Part K M × Bool)}

theorem Play.patient {e : Prop} (p : Play R e x f k held y g) : Play R False x f k held y g := by
  induction p with
  | start h => exact .start h
  | push _ _ m h ih => exact .push ih (fun no => no.elim) m h
  | on _ _ m h ih => exact .on ih (fun no => no.elim) m h
  | fall _ h fl ih => exact .fall ih h fl

/-- The marble falls as far as it can. -/
theorem Play.sink {e : Prop} : ∀ (n : Nat) {g : Nat}, K - g ≤ n → Play R e x f k held y g →
    ∃ g', g ≤ g' ∧ Play R e x f k held y g' ∧ (g' < K → ¬ R.falls y g')
  | 0, g, h, p => ⟨g, Nat.le_refl _, p, fun no => by omega⟩
  | n + 1, g, h, p => by
    by_cases more : g < K ∧ R.falls y g
    · obtain ⟨g', a, b, c⟩ := Play.sink n (by omega) (Play.fall p more.1 more.2)
      exact ⟨g', by omega, b, c⟩
    · exact ⟨g, Nat.le_refl _, p, fun lt fl => more ⟨lt, fl⟩⟩

/-- Waiting never helps the marble. -/
theorem Play.eager (p : Play R False x f k held y g) :
    ∃ g', g ≤ g' ∧ Play R True x f k held y g' ∧ (g' < K → ¬ R.falls y g') := by
  induction p with
  | start h => exact Play.sink K (by omega) (.start h)
  | push _ _ m h ih =>
    obtain ⟨g', a, b, c⟩ := ih
    obtain ⟨g'', a', b', c'⟩ := Play.sink K (by omega) (.push b (fun _ => c) m h)
    exact ⟨g'', by omega, b', c'⟩
  | on _ _ m h ih =>
    obtain ⟨g', a, b, c⟩ := ih
    obtain ⟨g'', a', b', c'⟩ := Play.sink K (by omega) (.on b (fun _ => c) m h)
    exact ⟨g'', by omega, b', c'⟩
  | @fall k held y g _ h fl ih =>
    obtain ⟨g', a, b, c⟩ := ih
    refine ⟨g', ?_, b, c⟩
    by_cases same : g' = g
    · rw [same] at c; exact (c h fl).elim
    · omega

theorem Play.floor {e : Prop} (p : Play R e x f k held y g) (h : f ≤ K) : g ≤ K := by
  induction p with
  | start _ => exact h
  | push _ _ _ _ ih => exact ih
  | on _ _ _ _ ih => exact ih
  | fall _ lt _ _ => exact lt

/-- Whether the marble waits or not makes no difference to getting it out. -/
theorem out_eager (e e' : Prop) (h : Out R e x k) : Out R e' x k := by
  obtain ⟨m, held, y, le, p⟩ := h
  obtain ⟨g, a, b, _⟩ := p.patient.eager
  have top := b.floor (Nat.zero_le K)
  rw [show g = K by omega] at b
  refine ⟨m, held, y, le, ?_⟩
  clear a top p
  -- an eager play is a play under either rule
  have any : ∀ {k held y g}, Play R True x 0 k held y g → Play R e' x 0 k held y g := by
    intro k held y g p
    induction p with
    | start h => exact .start h
    | push _ r m h ih => exact .push ih (fun _ => r trivial) m h
    | on _ r m h ih => exact .on ih (fun _ => r trivial) m h
    | fall _ h fl ih => exact .fall ih h fl
  exact any b

end Eager
end LooseLantern
