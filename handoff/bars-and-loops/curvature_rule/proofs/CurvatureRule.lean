/-!
# A rule has no Borromean corner exactly when its complex is nonpositively curved

A rule on switches `ι` is a set `R` of settings `ι → Bool`.  The cubical complex of `R` has a cube
at the setting `v` in the directions `S` when every setting obtained from `v` by changing some of the
switches in `S` is allowed.  The link of `v` is the simplicial complex whose simplices are these sets
of directions.  A cubical complex is nonpositively curved exactly when all its links are flag
(Gromov), which is the property `Flag` below.

A Borromean corner consists of three switches and fixed values of all others such that exactly seven
of the eight settings of the three are allowed.

* `flag_iff_no_corner`   all links are flag exactly when there is no Borromean corner
* `cross_fills`          the settings where two switches can be changed together are closed under
                         every change that keeps each of the two switches free
* `seven_allowed`        the rule on seven switches with 38 settings has no Borromean corner
-/

namespace CurvatureRule

variable {ι : Type} [DecidableEq ι]

/-- Change one switch. -/
def flip (v : ι → Bool) (i : ι) : ι → Bool := fun j => if j = i then !(v j) else v j

/-- Change all switches of a list, one after the other. -/
def flips (v : ι → Bool) : List ι → (ι → Bool)
  | [] => v
  | i :: l => flip (flips v l) i

/-- Changing two switches in either order gives the same setting. -/
theorem flip_comm (v : ι → Bool) (i j : ι) : flip (flip v i) j = flip (flip v j) i := by
  funext k
  by_cases hi : k = i
  · by_cases hj : k = j
    · simp only [flip, if_pos hi, if_pos hj]
    · simp only [flip, if_pos hi, if_neg hj]
  · by_cases hj : k = j
    · simp only [flip, if_neg hi, if_pos hj]
    · simp only [flip, if_neg hi, if_neg hj]

/-- Changing a switch twice restores the setting. -/
theorem flip_flip (v : ι → Bool) (i : ι) : flip (flip v i) i = v := by
  funext k
  by_cases hi : k = i <;> simp [flip, hi]

/-- The setting `v` is a corner of a cube of `R` in the directions `S`. -/
def Cube (R : (ι → Bool) → Prop) (v : ι → Bool) (S : List ι) : Prop :=
  ∀ T : List ι, T.Sublist S → R (flips v T)

/-- Every two directions of `S` span a square at `v`.  For a single direction this is an edge. -/
def Pairs (R : (ι → Bool) → Prop) (v : ι → Bool) (S : List ι) : Prop :=
  (∀ i, i ∈ S → R (flip v i)) ∧
    ∀ i j, i ∈ S → j ∈ S → i ≠ j → R (flip (flip v i) j)

/-- All links are flag: directions that span squares in pairs span a cube together. -/
def Flag (R : (ι → Bool) → Prop) : Prop :=
  ∀ v, R v → ∀ S : List ι, S.Nodup → Pairs R v S → Cube R v S

/-- Seven of eight: all settings around `v` in three directions are allowed except the opposite one. -/
def Corner (R : (ι → Bool) → Prop) : Prop :=
  ∃ v i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    R v ∧ R (flip v i) ∧ R (flip v j) ∧ R (flip v k) ∧
    R (flip (flip v i) j) ∧ R (flip (flip v i) k) ∧ R (flip (flip v j) k) ∧
    ¬ R (flip (flip (flip v i) j) k)

theorem Pairs.sub {R : (ι → Bool) → Prop} {v : ι → Bool} {S T : List ι}
    (h : Pairs R v S) (s : ∀ i, i ∈ T → i ∈ S) : Pairs R v T :=
  ⟨fun i hi => h.1 i (s i hi), fun i j hi hj e => h.2 i j (s i hi) (s j hj) e⟩

/-- Without a Borromean corner, directions that span squares in pairs lead to an allowed setting. -/
theorem reach {R : (ι → Bool) → Prop} (hR : ¬ Corner R) {v : ι → Bool} (hv : R v) :
    ∀ (m : Nat) (S : List ι), S.length ≤ m → S.Nodup → Pairs R v S → R (flips v S) := by
  intro m
  induction m with
  | zero =>
    intro S hl _ _
    cases S with
    | nil => exact hv
    | cons a l => simp at hl
  | succ m ih =>
    intro S hl hn hp
    match S, hl, hn, hp with
    | [], _, _, _ => exact hv
    | [i], _, _, hp => exact hp.1 i (by simp)
    | [i, j], _, hn, hp =>
      have e : j ≠ i := by
        intro e; simp [e] at hn
      exact hp.2 j i (by simp) (by simp) e
    | i :: j :: k :: l, hl, hn, hp =>
      have hn' := hn
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
      obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl, hll⟩ := hn'
      have hl' : l.length + 3 ≤ m + 1 := by simpa using hl
      -- the seven settings around `flips v l`
      have a0 : R (flips v l) := ih l (by omega) hll (hp.sub (by intro x hx; simp [hx]))
      have a1 : R (flips v (i :: l)) :=
        ih (i :: l) (by simp; omega) (by simp [hil, hll]) (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h <;> simp [h]))
      have a2 : R (flips v (j :: l)) :=
        ih (j :: l) (by simp; omega) (by simp [hjl, hll]) (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h <;> simp [h]))
      have a3 : R (flips v (k :: l)) :=
        ih (k :: l) (by simp; omega) (by simp [hkl, hll]) (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h <;> simp [h]))
      have a12 : R (flips v (j :: i :: l)) :=
        ih (j :: i :: l) (by simp; omega) (by simp [hil, hjl, hll, Ne.symm hij])
          (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      have a13 : R (flips v (k :: i :: l)) :=
        ih (k :: i :: l) (by simp; omega) (by simp [hil, hkl, hll, Ne.symm hik])
          (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      have a23 : R (flips v (k :: j :: l)) :=
        ih (k :: j :: l) (by simp; omega) (by simp [hjl, hkl, hll, Ne.symm hjk])
          (hp.sub (by intro x hx; simp at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      have key : flips v (i :: j :: k :: l) = flip (flip (flip (flips v l) i) j) k := by
        show flip (flip (flip (flips v l) k) j) i = _
        rw [flip_comm (flips v l) k j, flip_comm (flip (flips v l) j) k i, flip_comm (flips v l) j i]
      rw [key]
      exact Classical.byContradiction fun h =>
        hR ⟨flips v l, i, j, k, hij, hik, hjk, a0, a1, a2, a3, a12, a13, a23, h⟩

/-- All links of the complex of a rule are flag exactly when the rule has no Borromean corner. -/
theorem flag_iff_no_corner (R : (ι → Bool) → Prop) : Flag R ↔ ¬ Corner R := by
  constructor
  · rintro hF ⟨v, i, j, k, hij, hik, hjk, h0, h1, h2, h3, h12, h13, h23, h⟩
    have h21 : R (flip (flip v j) i) := by rw [flip_comm]; exact h12
    have h31 : R (flip (flip v k) i) := by rw [flip_comm]; exact h13
    have h32 : R (flip (flip v k) j) := by rw [flip_comm]; exact h23
    have c := hF v h0 [k, j, i] (by simp [hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk])
      (by
        constructor
        · intro x hx
          simp at hx
          rcases hx with e | e | e <;> subst e <;> assumption
        · intro x y hx hy e
          simp at hx hy
          rcases hx with e1 | e1 | e1 <;> rcases hy with e2 | e2 | e2 <;> subst e1 <;> subst e2 <;>
            first
            | exact absurd rfl e
            | assumption)
    exact h (c [k, j, i] (List.Sublist.refl _))
  · intro hR v hv S hn hp T hT
    exact reach hR hv T.length T (Nat.le_refl _) (hT.nodup hn) (hp.sub fun i hi => hT.subset hi)

/-- Where two switches can be changed together, they still can after the change of a third switch
that leaves each of the two free.  So the filled places form whole components of the places where
both switches are free. -/
theorem cross_fills {R : (ι → Bool) → Prop} (hR : ¬ Corner R) {v : ι → Bool} {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : R v) (h1 : R (flip v i)) (h2 : R (flip v j)) (h12 : R (flip (flip v i) j))
    (h3 : R (flip v k)) (h13 : R (flip (flip v k) i)) (h23 : R (flip (flip v k) j)) :
    R (flip (flip (flip v k) i) j) := by
  have e1 : flip (flip v k) i = flip (flip v i) k := flip_comm v k i
  have e2 : flip (flip v k) j = flip (flip v j) k := flip_comm v k j
  have e : flip (flip (flip v k) i) j = flip (flip (flip v i) j) k := by
    rw [e1, flip_comm (flip v i) k j]
  rw [e]
  rw [e1] at h13
  rw [e2] at h23
  exact Classical.byContradiction fun h => hR ⟨v, i, j, k, hij, hik, hjk, h0, h1, h2, h3, h12, h13, h23, h⟩

/-! ### The rule on seven switches

Settings are numbers below 128, switch `i` is the bit `2 ^ i`.  The first five switches walk on a
three by three board with a bridge, switches 5 and 6 are the two gates of the note. -/

/-- The 38 allowed settings. -/
def sevenList : List Nat :=
  [1, 5, 6, 9, 10, 11, 14, 20, 21, 22, 24, 26, 28, 30, 33, 37, 38, 41, 42, 43, 52, 53, 54, 56, 58, 65, 69, 70, 73, 74, 75, 78, 84, 85, 88, 92, 102, 120]

/-- The same set as a bit mask. -/
def seven : Nat := 1329233071706960544884193454747307618

/-- Is the setting `v` allowed? -/
def on (v : Nat) : Bool := (seven >>> v) % 2 == 1

/-- Three different switches. -/
def triples : List (Nat × Nat × Nat) :=
  (List.range 7).bind fun i => (List.range i).bind fun j => (List.range j).map fun k => (2 ^ i, 2 ^ j, 2 ^ k)

/-- Around `v` the three switches show exactly the seven settings other than the opposite one. -/
def cornerAt (v : Nat) (t : Nat × Nat × Nat) : Bool :=
  on v && on (v ^^^ t.1) && on (v ^^^ t.2.1) && on (v ^^^ t.2.2) &&
    on (v ^^^ t.1 ^^^ t.2.1) && on (v ^^^ t.1 ^^^ t.2.2) && on (v ^^^ t.2.1 ^^^ t.2.2) &&
    !on (v ^^^ t.1 ^^^ t.2.1 ^^^ t.2.2)

/-- The mask has exactly the listed settings. -/
theorem seven_list : (List.range 128).filter on = sevenList := by decide

/-- The rule on seven switches has no Borromean corner. -/
theorem seven_allowed : ((List.range 128).all fun v => triples.all fun t => !cornerAt v t) = true := by
  decide

end CurvatureRule
