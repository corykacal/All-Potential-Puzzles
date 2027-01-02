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
end LooseLantern
