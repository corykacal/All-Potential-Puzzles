-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## What a person pays -/

theorem Tour.snoc {F : List (Rule I)} {s t u : I → Bool} {l : List I} {i : I} (h : Tour F s l t)
    (change : u i ≠ t i) (rest : ∀ j, j ≠ i → u j = t j) (ok : Meets F u) :
    Tour F s (l ++ [i]) u := by
  induction h with
  | stay m => exact .move m change rest (.stay ok)
  | move m c r _ ih => exact .move m c r (ih change rest)

/-- A solution of the written puzzle is a tour with the same number of moves. -/
theorem route_tour {F : List (Rule I)} {s t : I → Bool} {k : Nat} (h : Route (Meets F) s k t) :
    ∃ l, l.length = k ∧ Tour F s l t := by
  induction h with
  | stay m => exact ⟨[], rfl, .stay m⟩
  | move _ one m ih =>
    obtain ⟨l, e, tour⟩ := ih
    obtain ⟨i, change, rest⟩ := one
    exact ⟨l ++ [i], by simp [e], tour.snoc change rest m⟩

theorem work_le {F : List (Rule I)} {d : Nat} (each : ∀ i, named F i ≤ d) (l : List I) :
    work F l ≤ d * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have := each i
    simp only [work, List.length_cons, Nat.mul_succ]
    omega

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- **Two hidden pushes for every rule that names the moved piece.** Take any tour of the pieces
and any places of the rods at its start. The box has a run with the same moves of the pieces. Before
each move it pushes only rods whose rules name the moved piece, and each of them at most twice. So
the pushes of the rods are at most twice the number `work`, which adds up over the moves how many
rules name the moved piece. Over a long tour three quarters are enough instead of two, apart from
five quarters for every rule. -/
theorem few_pushes (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : V ⊕ H → Bool} {l : List (V ⊕ H)}
    (tour : Tour F s l t) {w : Fin F.length → Bool × Bool} (ok : Seated F s w) :
    ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ Blocks F L l ∧
      rods L ≤ 2 * work F l ∧ 4 * rods L ≤ 3 * work F l + 5 * F.length := by
  obtain ⟨L, v, run, _, blocks, bound⟩ := tour_run inj lt small tour w ok
  refine ⟨L, v, run, blocks, ?_, ?_⟩
  · rw [rods_sum, ← hits_sum, ← sum_mul]
    exact sum_le fun r => (bound r).1
  · have five : 5 * F.length = sum F.length fun _ => 5 := by rw [sum_same, Nat.mul_comm]
    rw [rods_sum, ← hits_sum, ← sum_mul, ← sum_mul, five, ← sum_add]
    refine sum_le fun r => ?_
    have h := (bound r).2
    have g := debt_le (F.get r) s (w r)
    omega

/-- **All pushes of a solution.** Every piece is in at most `d` rules, and the written puzzle has a
solution with `k` moves. Then the box has a solution with the same `k` moves and at most
`(2 * d + 1) * k` pushes in all. Four times the number of pushes is also at most
`(3 * d + 4) * k` plus five for every rule. -/
theorem few_pushes_each (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {d : Nat} (each : ∀ i, named F i ≤ d)
    {s t : V ⊕ H → Bool} {k : Nat} (route : Route (Meets F) s k t)
    {w : Fin F.length → Bool × Bool} (ok : Seated F s w) :
    ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ (moves L).length = k ∧
      L.length ≤ (2 * d + 1) * k ∧ 4 * L.length ≤ (3 * d + 4) * k + 5 * F.length := by
  obtain ⟨l, e, tour⟩ := route_tour route
  obtain ⟨L, v, run, blocks, two, most⟩ := few_pushes inj lt small tour ok
  have h := work_le each l
  have g := length_moves L
  rw [blocks.moves_eq] at g
  rw [e] at h g
  have a : (2 * d + 1) * k = 2 * (d * k) + k := by rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  have b : (3 * d + 4) * k = 3 * (d * k) + 4 * k := by rw [Nat.add_mul, Nat.mul_assoc]
  refine ⟨L, v, run, by rw [blocks.moves_eq, e], ?_, ?_⟩
  · rw [a]
    omega
  · rw [b]
    omega

end Box
