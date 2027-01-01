prelude
import Init

/-!
Binary orders in coordinates supplied by the first entries.

The caller supplies the basis and its coordinates. A list of coordinate
indices represents a functional by XOR, counting multiplicity. A rank row
must put a requested positive entry strictly before every entry where that
functional vanishes. The proof starts after the choice of basis. It does
not prove that the first entries span, or formalize any topological step.

The obstruction uses only one- and two-coordinate masks. Passing these
tests guarantees that the same rows already work for every mask. We
also construct strict ranks directly from laminarity.
-/
namespace FlatOrders

variable {I V : Type}
abbrev Supports (I V : Type) := V → I → Bool
abbrev Rows (I V : Type) := I → V → Nat

def Included (s : Supports I V) (v w : V) := ∀ i, s v i = true → s w i = true

def Laminar (s : Supports I V) :=
  ∀ v w i, s v i = true → s w i = true → Included s v w ∨ Included s w v

def Unit (s : Supports I V) (first : I → V) :=
  ∀ i j, s (first i) j = true ↔ i = j

def Leads (r : Rows I V) (first : I → V) := ∀ i v, r i (first i) ≤ r i v

def Odd (s : Supports I V) (l : List I) (v : V) := (l.filter (s v)).length % 2 = 1

def Covers (s : Supports I V) (r : Rows I V) :=
  ∀ l v, Odd s l v → ∃ i, ∀ w, ¬ Odd s l w → r i v < r i w

def Short (s : Supports I V) (r : Rows I V) :=
  ∀ l : List I, l.length ≤ 2 → ∀ v, Odd s l v → ∃ i, ∀ w, ¬ Odd s l w → r i v < r i w

variable {s : Supports I V} {r : Rows I V} {first : I → V}

theorem single (s : Supports I V) (v : V) (i : I) :
    Odd s [i] v ↔ s v i = true := by
  cases hi : s v i <;> simp [Odd,hi]

theorem pair (s : Supports I V) (v : V) (i j : I) :
    Odd s [i,j] v ↔ s v i ≠ s v j := by
  cases hi : s v i <;> cases hj : s v j <;> simp [Odd,hi,hj]

theorem positive_first (lead : Leads r first) (cover : Short s r)
    {l : List I} {v : V} (h : Odd s l v) (size : l.length ≤ 2) :
    ∃ i, Odd s l (first i) ∧ ∀ w, ¬ Odd s l w → r i v < r i w := by
  obtain ⟨i, hi⟩ := cover l size v h
  refine ⟨i, ?_, hi⟩
  apply Classical.byContradiction
  intro bad
  exact Nat.not_lt_of_ge (lead i v) (hi (first i) bad)

theorem coordinate (unit : Unit s first) (lead : Leads r first) (cover : Short s r)
    {i : I} {v w : V} (hv : s v i = true) (hw : ¬ s w i = true) :
    r i v < r i w := by
  obtain ⟨j, hj, h⟩ := positive_first lead cover ((single _ _ _).mpr hv) (by simp)
  have eq := (unit j i).mp ((single _ _ _).mp hj)
  subst j
  exact h w (fun bad => hw ((single _ _ _).mp bad))

/-- An extra coordinate of w forces v ahead in every shared row. -/
theorem pair_forces (unit : Unit s first) (lead : Leads r first) (cover : Short s r)
    {i j : I} {v w : V} (vi : s v i = true) (wi : s w i = true)
    (vj : ¬ s v j = true) (wj : s w j = true) : r i v < r i w := by
  have pos := (pair s v i j).mpr (by rw [vi]; exact Ne.symm vj)
  have neg : ¬ Odd s [i,j] w := by rw [pair,wi,wj]; simp
  obtain ⟨k,hk,h⟩ := positive_first lead cover pos (by simp)
  have lt := h w neg
  by_cases eq : k = i
  · subst k; exact lt
  have miss : s (first k) i = false := by
    rw [← Bool.not_eq_true]
    exact fun e => eq ((unit k i).mp e)
  have hit : s (first k) j = true := by
    rw [pair] at hk
    rw [miss] at hk
    cases b : s (first k) j with
    | false => exact False.elim (hk b.symm)
    | true => rfl
  have ke := (unit k j).mp hit
  subst k
  exact False.elim (Nat.lt_asymm lt (coordinate unit lead cover wj vj))

theorem necessary (unit : Unit s first) (lead : Leads r first) (cover : Short s r) :
    Laminar s := by
  intro v w i vi wi
  by_cases h : Included s v w
  · exact Or.inl h
  right
  intro j wj
  apply Classical.byContradiction
  intro vj
  have vw := pair_forces unit lead cover vi wi vj wj
  apply h
  intro k vk
  apply Classical.byContradiction
  intro wk
  exact Nat.lt_asymm vw (pair_forces unit lead cover wi vi wk vk)

theorem split_length (l : List I) (p : I → Bool) :
    (l.filter p).length + (l.filter (fun i => !(p i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i <;> simp [h] <;> omega

/-- An odd list cannot be covered by laminar supports each having even
    intersection with it. Drop a redundant first support, or remove all
    its elements while preserving the parity condition on the others. -/
theorem uncovered (lam : Laminar s) (obs : List V) (l : List I)
    (odd : l.length % 2 = 1) (even : ∀ w, w ∈ obs → ¬ Odd s l w) :
    ∃ i, i ∈ l ∧ ∀ w, w ∈ obs → ¬ s w i = true := by
  induction obs generalizing l with
  | nil =>
    cases l with
    | nil => simp at odd
    | cons i l => exact ⟨i, by simp, by simp⟩
  | cons v tail ih =>
    have et : ∀ w, w ∈ tail → ¬ Odd s l w := fun w hw => even w (by simp [hw])
    by_cases sub : ∃ w, w ∈ tail ∧ Included s v w
    · obtain ⟨w,hw,vw⟩ := sub
      obtain ⟨i,hi,avoid⟩ := ih l odd et
      refine ⟨i,hi,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact fun hit => avoid w hw (vw i hit)
      · exact avoid t h
    · let rest := l.filter (fun i => !(s v i))
      have rd : rest.length % 2 = 1 := by
        have e := even v (by simp)
        unfold Odd at e
        have := split_length l (s v)
        dsimp [rest]
        omega
      have re : ∀ w, w ∈ tail → ¬ Odd s rest w := by
        intro w hw
        by_cases share : ∃ j, s v j = true ∧ s w j = true
        · obtain ⟨j,vj,wj⟩ := share
          rcases lam v w j vj wj with vw | wv
          · exact False.elim (sub ⟨w,hw,vw⟩)
          have empty : rest.filter (s w) = [] := by
            apply List.filter_eq_nil.mpr
            intro i hi hit
            have no := (List.mem_filter.mp hi).2
            simp [wv i hit] at no
          simp [Odd,empty]
        · have same : rest.filter (s w) = l.filter (s w) := by
            dsimp only [rest]
            rw [List.filter_filter]
            apply List.filter_congr
            intro j _
            cases vj : s v j <;> cases wj : s w j <;> simp
            exact share ⟨j,vj,wj⟩
          unfold Odd
          rw [same]
          exact et w hw
      obtain ⟨i,hi,avoid⟩ := ih rest rd re
      obtain ⟨ili,no⟩ := List.mem_filter.mp hi
      refine ⟨i,ili,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact fun hit => by simp [hit] at no
      · exact avoid t h

theorem descent (lam : Laminar s) (vertices : List V) (all : ∀ v, v ∈ vertices)
    (l : List I) (v : V) (positive : Odd s l v) :
    ∃ i, s v i = true ∧ ∀ w, Included s w v → s w i = true → Odd s l w := by
  let _ := Classical.propDecidable
  let obs := vertices.filter (fun w => decide (Included s w v ∧ ¬ Odd s l w))
  have even : ∀ w, w ∈ obs → ¬ Odd s (l.filter (s v)) w := by
    intro w hw
    have ⟨sub,neg⟩ := of_decide_eq_true (List.mem_filter.mp hw).2
    have same : (l.filter (s v)).filter (s w) = l.filter (s w) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro j _
      cases h : s w j with
      | false => simp
      | true => simp [sub j h]
    unfold Odd
    rw [same]
    exact neg
  obtain ⟨i,hi,avoid⟩ := uncovered lam obs _ positive even
  refine ⟨i,(List.mem_filter.mp hi).2,?_⟩
  intro w sub hit
  apply Classical.byContradiction
  intro neg
  exact avoid w (List.mem_filter.mpr ⟨all w,decide_eq_true ⟨sub,neg⟩⟩) hit

/-- Rows containing a coordinate come first, in order of support size.
    Missing entries are last. Any bounded injective tag breaks ties. -/
def block (s : Supports I V) (axes : List I) (i : I) (v : V) :=
  if s v i then (axes.filter (s v)).length else axes.length + 1

def order (s : Supports I V) (axes : List I) (tag : V → Nat) (base : Nat) : Rows I V :=
  fun i v => block s axes i v * base + tag v

theorem strict_size (axes : List I) (full : ∀ i, i ∈ axes) {v w : V}
    (sub : Included s v w) (strict : ¬ Included s w v) :
    (axes.filter (s v)).length < (axes.filter (s w)).length := by
  have h : (axes.filter (s v)).Sublist (axes.filter (s w)) := by
    have same : (axes.filter (s w)).filter (s v) = axes.filter (s v) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      cases hit : s v i with
      | false => simp
      | true => simp [sub i hit]
    rw [← same]
    exact List.filter_sublist _
  apply Nat.lt_of_not_ge
  intro bad
  have eq := h.eq_of_length_le bad
  apply strict
  intro i hi
  have hw := List.mem_filter.mpr (show i ∈ axes ∧ s w i = true from ⟨full i,hi⟩)
  rw [← eq] at hw
  exact (List.mem_filter.mp hw).2

variable {axes : List I} {tag : V → Nat} {base : Nat}

theorem block_order (small : ∀ v, tag v < base) {i : I} {v w : V}
    (lt : block s axes i v < block s axes i w) :
    order s axes tag base i v < order s axes tag base i w := by
  have h := Nat.mul_le_mul_right base (show (block s axes i v).succ ≤ block s axes i w from lt)
  rw [Nat.succ_mul] at h
  have t := small v
  unfold order
  omega

theorem distinct (s : Supports I V) (axes : List I) (small : ∀ v, tag v < base)
    (inj : ∀ v w, tag v = tag w → v = w) (i : I) (v w : V)
    (eq : order s axes tag base i v = order s axes tag base i w) : v = w := by
  have h1 : ¬ block s axes i v < block s axes i w := fun lt =>
    (Nat.ne_of_lt (block_order small lt)) eq
  have h2 : ¬ block s axes i w < block s axes i v := fun lt =>
    (Nat.ne_of_lt (block_order small lt)) eq.symm
  have h : block s axes i v = block s axes i w := by omega
  unfold order at eq
  rw [h] at eq
  exact inj v w (Nat.add_left_cancel eq)

theorem sufficient (vertices : List V) (all : ∀ v, v ∈ vertices) (full : ∀ i, i ∈ axes)
    (small : ∀ v, tag v < base) (lam : Laminar s) :
    Covers s (order s axes tag base) := by
  intro l v pos
  obtain ⟨i,vi,down⟩ := descent lam vertices all l v pos
  refine ⟨i,?_⟩
  intro w neg
  apply block_order small
  unfold block
  rw [if_pos vi]
  by_cases wi : s w i = true
  · rw [if_pos wi]
    have strict : ¬ Included s w v := fun sub => neg (down w sub wi)
    exact strict_size axes full ((lam v w i vi wi).resolve_right strict) strict
  · rw [if_neg wi]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem basis_leads (unit : Unit s first)
    (unique : ∀ v w, Included s v w → Included s w v → v = w)
    (full : ∀ i, i ∈ axes) (small : ∀ v, tag v < base) :
    Leads (order s axes tag base) first := by
  intro i v
  by_cases eq : first i = v
  · rw [eq]
    exact Nat.le_refl _
  apply Nat.le_of_lt
  apply block_order small
  unfold block
  rw [if_pos ((unit i i).mpr rfl)]
  by_cases vi : s v i = true
  · rw [if_pos vi]
    have sub : Included s (first i) v := by
      intro j hj
      rw [← (unit i j).mp hj]
      exact vi
    exact strict_size axes full sub (fun rev => eq (unique _ _ sub rev))
  · rw [if_neg vi]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem characterization (unit : Unit s first)
    (unique : ∀ v w, Included s v w → Included s w v → v = w)
    (vertices : List V) (all : ∀ v, v ∈ vertices) (full : ∀ i, i ∈ axes)
    (small : ∀ v, tag v < base) (inj : ∀ v w, tag v = tag w → v = w) :
    (∃ rows : Rows I V, Leads rows first ∧ Covers s rows ∧
      ∀ i v w, rows i v = rows i w → v = w) ↔ Laminar s := by
  constructor
  · rintro ⟨rows, lead, cover, _⟩
    exact necessary unit lead (fun l _ => cover l)
  · intro lam
    exact ⟨order s axes tag base, basis_leads unit unique full small,
      sufficient vertices all full small lam, distinct s axes small inj⟩

/-- A sufficient finite test for existence with these first entries.
    It certifies a possibly different family of full orders. -/
theorem short_upgrade (unit : Unit s first) (lead : Leads r first)
    (short : Short s r)
    (unique : ∀ v w, Included s v w → Included s w v → v = w)
    (vertices : List V) (all : ∀ v, v ∈ vertices) (full : ∀ i, i ∈ axes)
    (small : ∀ v, tag v < base) (inj : ∀ v w, tag v = tag w → v = w) :
    ∃ rows : Rows I V, Leads rows first ∧ Covers s rows ∧
      ∀ i v w, rows i v = rows i w → v = w :=
  (characterization unit unique vertices all full small inj).mpr (necessary unit lead short)

/-- In fact the original rows already pass every test. The first
    separating coordinate of a strict superset forces the needed order. -/
theorem same_rows (unit : Unit s first) (lead : Leads r first) (short : Short s r)
    (vertices : List V) (all : ∀ v, v ∈ vertices) : Covers s r := by
  have lam := necessary unit lead short
  intro l v pos
  obtain ⟨i,vi,down⟩ := descent lam vertices all l v pos
  refine ⟨i,?_⟩
  intro w neg
  by_cases wi : s w i = true
  · apply Classical.byContradiction
    intro fail
    apply neg
    apply down w _ wi
    intro j wj
    apply Classical.byContradiction
    intro miss
    exact fail (pair_forces unit lead short vi wi miss wj)
  · exact coordinate unit lead short vi wi

end FlatOrders
