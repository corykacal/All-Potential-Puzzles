import Init

/-!
The fourteen tape occurrences indexed by class and position are disjoint
except for two specified visits to the origin. All arithmetic uses Int.
The same classification holds on a square torus of side 6*n+6.
-/
namespace TapeSupport

def Allowed (n s : Int) := 5 ≤ s ∧ s ≤ 3*n+2 ∧ s % 3 = 2

inductive Occ
  | initL1 | initL2 | initL3
  | initR1 | initR2 | initR3
  | horizL1 | horizL2
  | horizR1 | horizR2
  | vertL1 | vertL2
  | vertR1 | vertR2
  deriving DecidableEq

def site (t s : Int) : Occ → Int × Int
  | .initL1 => (s,1)
  | .initL2 => (s,0)
  | .initL3 => (s-1,1)
  | .initR1 => (0,s)
  | .initR2 => (0,s-1)
  | .initR3 => (-1,s)
  | .horizL1 => (s-t,1)
  | .horizL2 => (s-t,0)
  | .horizR1 => (-t,s)
  | .horizR2 => (-t,s-1)
  | .vertL1 => (s,1-t)
  | .vertL2 => (s-1,1-t)
  | .vertR1 => (0,s-t)
  | .vertR2 => (-1,s-t)

def Home (t s : Int) (p : Occ) : Prop :=
  s = t ∧ (p = .horizL2 ∨ p = .vertR1)

def Same (t s u : Int) (p q : Occ) : Prop :=
  (p = q ∧ s = u) ∨ (Home t s p ∧ Home t u q)

variable {n t s u : Int}

theorem origin (ht : Allowed n t) (hs : Allowed n s) (p : Occ) :
    site t s p = (0,0) ↔ Home t s p := by
  unfold Allowed at ht hs
  cases p <;> simp [site,Home] <;> omega

theorem integer_collision (ht : Allowed n t) (hs : Allowed n s) (hu : Allowed n u)
    (p q : Occ) : site t s p = site t u q ↔ Same t s u p q := by
  constructor
  · intro h
    unfold Allowed at ht hs hu
    cases p <;> cases q <;> simp only [site,Prod.mk.injEq] at h <;>
      first | omega | (simp [Same,Home]; omega)
  · rintro (⟨rfl,rfl⟩|⟨left,right⟩)
    · rfl
    · exact ((origin ht hs p).mpr left).trans ((origin ht hu q).mpr right).symm

def Box (n : Int) (k : Int × Int) : Prop :=
  -(3*n+2) ≤ k.1 ∧ k.1 ≤ 3*n+2 ∧ -(3*n+2) ≤ k.2 ∧ k.2 ≤ 3*n+2

def wrap (m : Int) (k : Int × Int) : Int × Int := (k.1 % m, k.2 % m)

theorem site_bounds (ht : Allowed n t) (hs : Allowed n s) (p : Occ) :
    Box n (site t s p) := by
  unfold Allowed at ht hs
  cases p <;> simp only [site,Box] <;> omega

/-- A common shift puts both coordinates in the canonical interval. -/
theorem coord_injective {m x y : Int} (wide : 6*n+4 < m)
    (lx : -(3*n+2) ≤ x) (ux : x ≤ 3*n+2)
    (ly : -(3*n+2) ≤ y) (uy : y ≤ 3*n+2)
    (h : x % m = y % m) : x = y := by
  have shifted (z : Int) (l : -(3*n+2) ≤ z) (r : z ≤ 3*n+2) :
      z + (3*n+2) = (z % m + (3*n+2) % m) % m := by
    rw [← Int.add_emod]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have eq := shifted x lx ux
  rw [h,← shifted y ly uy] at eq
  omega

theorem box_injective {m : Int} {k l : Int × Int} (wide : 6*n+4 < m)
    (hk : Box n k) (hl : Box n l) : wrap m k = wrap m l ↔ k = l := by
  constructor
  · intro eq
    simp only [wrap,Prod.mk.injEq] at eq
    exact Prod.ext (coord_injective wide hk.1 hk.2.1 hl.1 hl.2.1 eq.1)
      (coord_injective wide hk.2.2.1 hk.2.2.2 hl.2.2.1 hl.2.2.2 eq.2)
  · exact congrArg _

theorem no_wrap (ht : Allowed n t) (hs : Allowed n s) (hu : Allowed n u) (p q : Occ) :
    wrap (6*n+6) (site t s p) = wrap (6*n+6) (site t u q) ↔ site t s p = site t u q :=
  box_injective (by omega) (site_bounds ht hs p) (site_bounds ht hu q)

theorem torus_collision (ht : Allowed n t) (hs : Allowed n s) (hu : Allowed n u)
    (p q : Occ) :
    wrap (6*n+6) (site t s p) = wrap (6*n+6) (site t u q) ↔ Same t s u p q :=
  (no_wrap ht hs hu p q).trans (integer_collision ht hs hu p q)

theorem torus_origin (ht : Allowed n t) (hs : Allowed n s) (p : Occ) :
    wrap (6*n+6) (site t s p) = (0,0) ↔ Home t s p := by
  have h0 : Box n (0,0) := by
    unfold Allowed at ht
    simp only [Box]
    omega
  have test := box_injective (m := 6*n+6) (by omega) (site_bounds ht hs p) h0
  rw [origin ht hs] at test
  simpa only [wrap,Int.zero_emod] using test

/-- Index i from zero, so the first address is 5. -/
def address (i : Nat) : Int := 3*(i : Int)+5

theorem address_iff : Allowed n s ↔ ∃ i : Nat, (i : Int) < n ∧ address i = s := by
  unfold Allowed address
  constructor
  · intro h
    refine ⟨((s-5)/3).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · rintro ⟨i,hi,h⟩
    omega

theorem address_injective {i j : Nat} (h : address i = address j) : i = j := by
  unfold address at h
  omega

/-- Keep all occurrences except the duplicate right vertical visit at home. -/
def Kept (t s : Int) (p : Occ) : Prop := s ≠ t ∨ p ≠ .vertR1

theorem support_unique (ht : Allowed n t) (hs : Allowed n s) (hu : Allowed n u)
    {p q : Occ} (kp : Kept t s p) (kq : Kept t u q) :
    wrap (6*n+6) (site t s p) = wrap (6*n+6) (site t u q) ↔ p = q ∧ s = u := by
  rw [torus_collision ht hs hu]
  constructor
  · rintro (e|⟨⟨rfl,hp⟩,⟨rfl,hq⟩⟩)
    · exact e
    · have pL := hp.resolve_right (kp.resolve_left (by simp))
      have qL := hq.resolve_right (kq.resolve_left (by simp))
      exact ⟨pL.trans qL.symm,rfl⟩
  · exact Or.inl

theorem support_complete (ht : Allowed n t) (hs : Allowed n s) (p : Occ) :
    ∃ q, Kept t s q ∧ wrap (6*n+6) (site t s q) = wrap (6*n+6) (site t s p) := by
  by_cases kp : Kept t s p
  · exact ⟨p,kp,rfl⟩
  · simp [Kept] at kp
    rcases kp with ⟨rfl,rfl⟩
    exact ⟨.horizL2,Or.inr (by decide),(torus_collision ht hs hs _ _).mpr
      (Or.inr ⟨⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩⟩)⟩

end TapeSupport
