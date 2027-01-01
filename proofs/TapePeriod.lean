/-!
Prepend TapeSupport.lean. Use the same fourteen occurrences on a square
torus of side 6*n, with addresses 6*i+3. Indices range over all integers.
The modular identities hold even at n = 0 (Lean takes z % 0 = z).
The finite table and canonical representative statements assume n > 0.
-/
namespace TapePeriod
open TapeSupport (Occ site wrap)

def mark (i : Int) := 6*i+3

def probe (n t s : Int) (p : Occ) : Int × Int :=
  wrap (6*n) (site (mark t) (mark s) p)

def Home (n t s : Int) (p : Occ) : Prop :=
  s%n = t%n ∧ (p = .horizL2 ∨ p = .vertR1)

def Same (n t s u : Int) (p q : Occ) : Prop :=
  (p = q ∧ s%n = u%n) ∨ (Home n t s p ∧ Home n t u q)

theorem mark_iff (n s u : Int) : mark s % (6*n) = mark u % (6*n) ↔ s%n = u%n := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero
    (m := s) (k := u),show mark s - mark u = 6*(s-u) by unfold mark; omega,
    Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 6)]
  omega

theorem shifted_iff (n s u a : Int) :
    (mark s - a) % (6*n) = (mark u - a) % (6*n) ↔ s%n = u%n := by
  rw [← mark_iff n s u,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_emod_iff_emod_sub_eq_zero (m := mark s) (k := mark u),
    show mark s - a - (mark u - a) = mark s - mark u by omega]

theorem diff_zero (n s u : Int) : (mark s - mark u) % (6*n) = 0 ↔ s%n = u%n :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.symm.trans (mark_iff n s u)

theorem same_slot (n t s u : Int) (p : Occ) :
    probe n t s p = probe n t u p ↔ s%n = u%n := by
  cases p <;> simp [probe,site,wrap,mark_iff,shifted_iff]

def signature (p : Occ) := wrap 6 (site 3 3 p)

theorem reduce_six (n t s : Int) (p : Occ) : wrap 6 (probe n t s p) = signature p := by
  simp only [signature,probe,wrap,Int.emod_emod_of_dvd _ (Int.dvd_mul_right 6 n)]
  cases p <;> simp only [site,mark,Prod.mk.injEq,and_true,true_and] <;> omega

theorem signature_collision (p q : Occ) :
    signature p = signature q ↔ p = q ∨
      (p = .horizL2 ∧ q = .vertR1) ∨ (p = .vertR1 ∧ q = .horizL2) := by
  cases p <;> cases q <;> decide

theorem torus_origin (n t s : Int) (p : Occ) :
    probe n t s p = (0,0) ↔ Home n t s p := by
  constructor
  · intro h
    have z := reduce_six n t s p
    rw [h] at z
    have kinds := (signature_collision p .horizL2).mp (z.symm.trans (by decide))
    simp at kinds
    rcases kinds with rfl|rfl <;> simp [probe,site,wrap,Home,diff_zero] at h ⊢ <;> exact h
  · rintro ⟨h,rfl|rfl⟩ <;> simp [probe,site,wrap,diff_zero,h]

theorem torus_collision (n t s u : Int) (p q : Occ) :
    probe n t s p = probe n t u q ↔ Same n t s u p q := by
  constructor
  · intro h
    have eq := (reduce_six n t s p).symm.trans
      ((congrArg (wrap 6) h).trans (reduce_six n t u q))
    rcases (signature_collision _ _).mp eq with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,(same_slot _ _ _ _ _).mp h⟩
    · simp [probe,site,wrap,diff_zero,eq_comm (a := (0:Int))] at h
      exact Or.inr ⟨⟨h.1,Or.inl rfl⟩,⟨h.2,Or.inr rfl⟩⟩
    · simp [probe,site,wrap,diff_zero,eq_comm (a := (0:Int))] at h
      exact Or.inr ⟨⟨h.2,Or.inr rfl⟩,⟨h.1,Or.inl rfl⟩⟩
  · rintro (⟨rfl,h⟩|⟨x,y⟩)
    · exact (same_slot _ _ _ _ _).mpr h
    · exact ((torus_origin _ _ _ _).mpr x).trans ((torus_origin _ _ _ _).mpr y).symm

theorem probe_period (n t v s : Int) (p : Occ) (same : t%n = v%n) :
    probe n t s p = probe n v s p := by
  have h := (mark_iff n t v).mpr same
  have neg : -mark t % (6*n) = -mark v % (6*n) := by
    rw [← Int.zero_sub,← Int.zero_sub (mark v),Int.sub_emod,Int.sub_emod (0) (mark v),h]
  have sub (a : Int) : (a - mark t) % (6*n) = (a - mark v) % (6*n) := by
    rw [Int.sub_emod,Int.sub_emod a (mark v),h]
  cases p <;> simp only [probe,site,wrap,Prod.mk.injEq,sub,neg,and_true,true_and]

theorem canonical (n t s : Int) (p : Occ) :
    probe n t s p = probe n (t%n) (s%n) p := by
  rw [probe_period _ t (t%n) _ _ (Int.emod_emod _ _).symm]
  exact (same_slot _ _ _ _ _).mpr (Int.emod_emod _ _).symm

theorem index_unique (n t s u : Int) (p q : Occ) (eq : probe n t s p = probe n t u q) :
    s%n = u%n := by
  rcases (torus_collision _ _ _ _ _ _).mp eq with same|⟨a,b⟩
  · exact same.2
  · exact a.1.trans b.1.symm

theorem finite_collision {n s u : Int} (t : Int) (p q : Occ)
    (hs : 0 ≤ s ∧ s < n) (hu : 0 ≤ u ∧ u < n) :
    probe n t s p = probe n t u q ↔ TapeSupport.Same (t%n) s u p q := by
  rw [torus_collision]
  simp only [Same,Home,TapeSupport.Same,TapeSupport.Home,
    Int.emod_eq_of_lt hs.1 hs.2,Int.emod_eq_of_lt hu.1 hu.2]

theorem finite_origin {n s : Int} (t : Int) (p : Occ) (hs : 0 ≤ s ∧ s < n) :
    probe n t s p = (0,0) ↔ TapeSupport.Home (t%n) s p := by
  rw [torus_origin]
  simp only [Home,TapeSupport.Home,Int.emod_eq_of_lt hs.1 hs.2]

theorem active_index {n : Int} (hn : 0 < n) (t : Int) :
    (0 ≤ t%n ∧ t%n < n) ∧
    (∀ p, probe n t (t%n) p = (0,0) ↔ p = .horizL2 ∨ p = .vertR1) := by
  refine ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn⟩,?_⟩
  intro p
  rw [torus_origin]
  simp [Home,Int.emod_emod]

/-- Separation condition at a single address s for probe t, allowing
    only the two designated occurrences to share a site. -/
def Separates (m d a : Int) : Prop :=
  ∀ i j : Int, ∀ p q : Occ,
    wrap m (site (d*i+a) (d*j+a) p) = wrap m (site (d*i+a) (d*j+a) q) →
    p = q ∨ (p = .horizL2 ∧ q = .vertR1) ∨ (p = .vertR1 ∧ q = .horizL2)

theorem stride_six (n : Int) : Separates (6*n) 6 3 := by
  intro i j p q h
  exact (signature_collision _ _).mp ((reduce_six n i j p).symm.trans
    ((congrArg (wrap 6) h).trans (reduce_six n i j q)))

/-- Every smaller positive stride has a forbidden exact collision.
    The period and wrap modulus are irrelevant to these witnesses. -/
theorem stride_lower {m d a : Int} (pos : 0 < d) (ok : Separates m d a) : 6 ≤ d := by
  have avoid (i : Int) : d*i+a ≠ 0 ∧ d*i+a ≠ 1 ∧ d*i+a ≠ 2 ∧ d*i+a ≠ -1 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      have e := ok i i .initL1 .horizL1 (by rw [h]; rfl)
      exact absurd e (by decide)
    · intro h
      have e := ok i i .initL3 .horizL1 (by rw [h]; rfl)
      exact absurd e (by decide)
    · intro h
      have e := ok i i .initR2 .horizL1 (by rw [h]; rfl)
      exact absurd e (by decide)
    · intro h
      have e := ok i i .initL2 .vertR2 (by rw [h]; rfl)
      exact absurd e (by decide)
  have r := Int.emod_add_ediv a d
  have lo := Int.emod_nonneg a (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos a pos
  let i := -(a/d)
  have hi0 : d*i+a = a%d := by
    rw [show i = -(a/d) by rfl,Int.mul_neg]
    omega
  have hi1 : d*(i-1)+a = a%d-d := by rw [Int.mul_sub,Int.mul_one]; omega
  have k := avoid i
  have l := avoid (i-1)
  by_cases enough : 6 ≤ d
  · exact enough
  have h3 : d*i+a = 3 := by omega
  have hn2 : d*(i-1)+a = -2 := by omega
  have e := ok i (i-1) .horizR1 .vertL2 (by rw [h3,hn2]; rfl)
  exact absurd e (by decide)

end TapePeriod
