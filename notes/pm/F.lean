-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ### Dials whose positions show the distance are also meters that show it -/

section Positions

variable {V : Type u} {W : Type v} {G : Region V} {R : Region W}

/-- All dials together turn at most c for each step of a walk. -/
theorem turning_le {K c : Nat} {g : Nat → V → Int}
    (edge : ∀ a b, G.Adj a b → total K (fun i => (g i a - g i b).natAbs) ≤ c) {x y : V}
    (p : Walk G x y) : total K (fun i => travel (g i) p) ≤ c * size p := by
  induction p with
  | stay _ => simp only [travel, total_zero]; omega
  | @step a b z h p ih =>
    simp only [travel, size, total_add, Nat.mul_add, Nat.mul_one]
    have := edge a b h
    omega

/-- On a shortest walk every dial turns in one direction only. -/
theorem one_direction {K c : Nat} {g : Nat → V → Int}
    (edge : ∀ a b, G.Adj a b → total K (fun i => (g i a - g i b).natAbs) ≤ c) {x y : V}
    (p : Walk G x y) (sum : total K (fun i => (g i x - g i y).natAbs) = c * size p) :
    ∀ i, i < K → travel (g i) p = (g i x - g i y).natAbs := by
  have low : ∀ i, i < K → (g i x - g i y).natAbs ≤ travel (g i) p :=
    fun i _ => gap_le_travel p
  have up := turning_le edge p
  intro i hi
  have := total_tight low (by omega) i hi
  omega

/-- The least turning of a meter between two seats is at most its turning along any walk
between them, when every step of the walk can be made without turning back. -/
theorem least_le_steps (sc : SimplyConnected R) {f : W → Int} {seat : V → W}
    (side : ∀ a b, G.Adj a b → D R f (seat a) (seat b) ≤ (f (seat a) - f (seat b)).natAbs)
    {x y : V} (p : Walk G x y) :
    D R f (seat x) (seat y) ≤ travel (fun a => f (seat a)) p := by
  induction p with
  | stay a => exact Nat.le_trans (D_le (.stay (seat a))) (Nat.le_refl _)
  | @step a b z h p ih =>
    obtain ⟨p₁, e₁⟩ := D_attained (f := f) sc (seat a) (seat b)
    obtain ⟨p₂, e₂⟩ := D_attained (f := f) sc (seat b) (seat z)
    have := D_le (f := f) (p₁.append p₂)
    rw [travel_append] at this
    have := side a b h
    simp only [travel]
    omega

/-- If the positions of the dials show the distance between two places, then so does each dial
judged by its own least turning. The way in which the holes are filled does not matter. -/
theorem positions_give_meters (sc : SimplyConnected R) {K c : Nat} (f : Nat → W → Int)
    (seat : V → W)
    (side : ∀ i a b, G.Adj a b →
      D R (f i) (seat a) (seat b) ≤ (f i (seat a) - f i (seat b)).natAbs)
    (edge : ∀ a b, G.Adj a b → total K (fun i => (f i (seat a) - f i (seat b)).natAbs) ≤ c)
    {x y : V} (p : Walk G x y)
    (sum : total K (fun i => (f i (seat x) - f i (seat y)).natAbs) = c * size p) :
    ∀ i, i < K → D R (f i) (seat x) (seat y) = (f i (seat x) - f i (seat y)).natAbs := by
  intro i hi
  have up := least_le_steps sc (side i) p
  have e := one_direction (g := fun i a => f i (seat a)) edge p sum i hi
  obtain ⟨q, hq⟩ := D_attained (f := f i) sc (seat x) (seat y)
  have low := gap_le_travel (f := f i) q
  simp only at e
  omega

/-- Which dials show the distance by their positions. In a graph without loops, K dials do so
at scale c exactly when every step turns them by c in all and no shortest walk turns any of
them back. -/
theorem dials_show_distance_iff (loopless : ∀ a, ¬ G.Adj a a) (d : V → V → Nat)
    (least : ∀ x y (p : Walk G x y), d x y ≤ size p)
    (attained : ∀ x y, ∃ p : Walk G x y, size p = d x y) (K c : Nat) (g : Nat → V → Int) :
    (∀ x y, total K (fun i => (g i x - g i y).natAbs) = c * d x y) ↔
      (∀ a b, G.Adj a b → total K (fun i => (g i a - g i b).natAbs) = c) ∧
      (∀ x y (p : Walk G x y), size p = d x y →
        ∀ i, i < K → travel (g i) p = (g i x - g i y).natAbs) := by
  have one : ∀ a b, G.Adj a b → d a b = 1 := by
    intro a b h
    have u : d a b ≤ 1 := least a b (.step h (.stay b))
    obtain ⟨p, hp⟩ := attained a b
    cases p with
    | stay _ => exact (loopless a h).elim
    | step h' q => simp only [size] at hp; omega
  constructor
  · intro all
    have edge : ∀ a b, G.Adj a b → total K (fun i => (g i a - g i b).natAbs) = c := by
      intro a b h; rw [all, one a b h, Nat.mul_one]
    refine ⟨edge, ?_⟩
    intro x y p hp
    exact one_direction (fun a b h => Nat.le_of_eq (edge a b h)) p (by rw [all, hp])
  · rintro ⟨edge, mono⟩ x y
    obtain ⟨p, hp⟩ := attained x y
    rw [← hp, ← total_congr (mono x y p hp)]
    clear hp mono
    induction p with
    | stay _ => simp only [travel, size, total_zero]; omega
    | @step a b z h p ih =>
      simp only [travel, size, total_add, Nat.mul_add, Nat.mul_one, ih, edge a b h]
      omega

end Positions
