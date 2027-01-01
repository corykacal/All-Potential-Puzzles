prelude
import Init

/-!
Greedy embedding of an ordered sequence of station visits in a tape.
The argument order is always (word, tape, positions). Positions start at zero.
Each match consumes one tape position, even for repeated station names.
-/

namespace Greedy

universe u

variable {A : Type u} {w t : List A} {p q : List Nat} {x : A}

def bump (p : List Nat) := p.map Nat.succ

/-- All subsequence choices, with the actual selected positions retained. -/
inductive Picks : List A → List A → List Nat → Prop where
  | nil : Picks [] [] []
  | skip (y : A) {w t p} : Picks w t p → Picks w (y :: t) (bump p)
  | take (x : A) {w t p} : Picks w t p → Picks (x :: w) (x :: t) (0 :: bump p)

/-- The leftmost rule may skip only while the next station differs. -/
inductive First : List A → List A → List Nat → Prop where
  | done (t : List A) : First [] t []
  | skip {x y : A} {w t p} : x ≠ y → First (x :: w) t p →
      First (x :: w) (y :: t) (bump p)
  | take (x : A) {w t p} : First w t p → First (x :: w) (x :: t) (0 :: bump p)

theorem empty (t : List A) : Picks [] t [] := by
  induction t with
  | nil => exact .nil
  | cons a _ ih => exact .skip a ih

theorem empty_positions (h : Picks [] t p) : p = [] := by
  induction t generalizing p with
  | nil => cases h; rfl
  | cons _ _ ih =>
    cases h with
    | skip _ h => rw [ih h]; rfl

theorem First.picks (h : First w t p) : Picks w t p := by
  induction h with
  | done t => exact empty t
  | skip _ _ ih => exact .skip _ ih
  | take a _ ih => exact .take a ih

theorem subsequence : List.Sublist w t ↔ ∃ p, Picks w t p := by
  constructor
  · intro h
    induction h with
    | slnil => exact ⟨[], .nil⟩
    | cons a _ ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨_, .skip a h⟩
    | cons₂ a _ ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨_, .take a h⟩
  · intro h
    obtain ⟨p,h⟩ := h
    induction h with
    | nil => exact .slnil
    | skip a _ ih => exact .cons a ih
    | take a _ ih => exact .cons₂ a ih

theorem drop_first (h : Picks (x :: w) t p) :
    ∃ i q, p = i :: q ∧ Picks w t q := by
  induction t generalizing p with
  | nil => cases h
  | cons y t ih =>
    cases h with
    | take _ f => exact ⟨0, _, rfl, .skip _ f⟩
    | skip _ f =>
      obtain ⟨i,q,rfl,hq⟩ := ih f
      exact ⟨i+1, bump q, rfl, .skip _ hq⟩

theorem Picks.length (h : Picks w t p) : p.length = w.length := by
  induction h with
  | nil => rfl
  | skip _ _ ih => simp [bump,ih]
  | take _ _ ih => simp [bump,ih]

theorem Picks.in_range (h : Picks w t p) : ∀ i ∈ p, i < t.length := by
  induction h with
  | nil => simp
  | skip _ _ ih =>
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Nat.succ_lt_succ (ih j hj)
  | take _ _ ih =>
    intro i hi
    cases List.mem_cons.mp hi with
    | inl e => subst i; simp
    | inr hs =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
      exact Nat.succ_lt_succ (ih j hj)

theorem bump_strict (h : p.Pairwise (· < ·)) : (bump p).Pairwise (· < ·) := by
  induction p with
  | nil => simp [bump]
  | cons a p ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact Nat.succ_lt_succ (lt i hi)

theorem Picks.strict (h : Picks w t p) : p.Pairwise (· < ·) := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact bump_strict ih
  | take _ _ ih =>
    refine List.pairwise_cons.mpr ⟨?_,bump_strict ih⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.zero_lt_succ _

def read (t : List A) (p : List Nat) := p.map (fun i => t[i]?)

theorem read_bump (x : A) (t : List A) (p : List Nat) :
    read (x :: t) (bump p) = read t p := by
  simp [read,bump,List.map_map,Function.comp_def]

theorem read_take (x : A) (t : List A) (p : List Nat) :
    read (x :: t) (0 :: bump p) = some x :: read t p := by
  simp [read,bump,List.map_map,Function.comp_def]

theorem Picks.reads (h : Picks w t p) : read t p = w.map some := by
  induction h with
  | nil => rfl
  | skip _ _ ih => rw [read_bump,ih]
  | take a _ ih => rw [read_take,ih]; rfl

theorem unbump (positive : ∀ i ∈ p, 0 < i) : ∃ q, p = bump q := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons i p ih =>
    obtain ⟨q,rfl⟩ := ih (fun j h => positive j (List.mem_cons_of_mem _ h))
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 (positive 0 (by simp)))
    | succ i => exact ⟨i :: q,rfl⟩

theorem unbump_strict (h : (bump p).Pairwise (· < ·)) : p.Pairwise (· < ·) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
    intro i hi
    exact Nat.lt_of_succ_lt_succ (lt (i+1) (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem from_positions (strict : p.Pairwise (· < ·))
    (labels : read t p = w.map some) : Picks w t p := by
  induction t generalizing w p with
  | nil =>
    cases p with
    | nil =>
      cases w with
      | nil => exact .nil
      | cons => cases labels
    | cons => cases w <;> simp [read] at labels
  | cons a t ih =>
    cases p with
    | nil =>
      cases w with
      | nil => exact empty _
      | cons => cases labels
    | cons i p =>
      obtain ⟨lt,_⟩ := List.pairwise_cons.mp strict
      obtain ⟨q,rfl⟩ := unbump (p := p) (fun j hj => Nat.lt_of_le_of_lt (Nat.zero_le i) (lt j hj))
      cases i with
      | zero =>
        rw [read_take] at labels
        cases w with
        | nil => cases labels
        | cons y w =>
          simp only [List.map_cons,List.cons.injEq,Option.some.injEq] at labels
          obtain ⟨rfl,labels⟩ := labels
          exact .take _ (ih (unbump_strict (List.pairwise_cons.mp strict).2) labels)
      | succ i =>
        change read (a :: t) (bump (i :: q)) = _ at labels
        rw [read_bump] at labels
        exact .skip _ (ih (unbump_strict (p := i :: q) strict) labels)

/-- Successful reads also exclude out-of-range indices. -/
theorem positions_iff : Picks w t p ↔
    p.Pairwise (· < ·) ∧ read t p = w.map some :=
  ⟨fun h => ⟨h.strict,h.reads⟩,fun h => from_positions h.1 h.2⟩

theorem embedding_iff : List.Sublist w t ↔
    ∃ p, p.Pairwise (· < ·) ∧ read t p = w.map some := by
  constructor
  · intro h
    obtain ⟨p,ok⟩ := subsequence.mp h
    exact ⟨p,positions_iff.mp ok⟩
  · intro h
    obtain ⟨p,ok⟩ := h
    exact subsequence.mpr ⟨p,positions_iff.mpr ok⟩

/-- Coordinatewise order on equal-length position lists. -/
inductive NoLater : List Nat → List Nat → Prop where
  | nil : NoLater [] []
  | cons {i j p q} : i ≤ j → NoLater p q → NoLater (i :: p) (j :: q)

theorem NoLater.shift (h : NoLater p q) : NoLater (bump p) (bump q) := by
  induction h with
  | nil => exact .nil
  | cons le _ ih => exact .cons (Nat.succ_le_succ le) ih

/-- Advancing the first selected position to the first available copy
never forces a later position for any remaining visit. -/
theorem dominates [DecidableEq A] (h : Picks w t p) : ∃ q, First w t q ∧ NoLater q p := by
  induction t generalizing w p with
  | nil =>
    cases h
    exact ⟨[],.done _,.nil⟩
  | cons y t ih =>
    cases w with
    | nil =>
      rw [empty_positions h]
      exact ⟨[],.done _,.nil⟩
    | cons a w =>
      cases h with
      | take _ f =>
        obtain ⟨q,first,le⟩ := ih f
        exact ⟨_,.take _ first,.cons (Nat.le_refl _) le.shift⟩
      | skip _ f =>
        by_cases eq : a = y
        · subst y
          obtain ⟨i,r,rfl,rest⟩ := drop_first f
          obtain ⟨q,first,le⟩ := ih rest
          exact ⟨_,.take _ first,.cons (Nat.zero_le _) le.shift⟩
        · obtain ⟨q,first,le⟩ := ih f
          exact ⟨_,.skip eq first,le.shift⟩

theorem First.unique (h : First w t p) (g : First w t q) : p = q := by
  induction h generalizing q with
  | done => cases g; rfl
  | skip ne _ ih =>
    cases g with
    | skip _ f => rw [ih f]
    | take => exact False.elim (ne rfl)
  | take _ _ ih =>
    cases g with
    | skip ne _ => exact False.elim (ne rfl)
    | take _ f => rw [ih f]

theorem First.earliest [DecidableEq A] (h : First w t p) (g : Picks w t q) : NoLater p q := by
  obtain ⟨r,first,le⟩ := dominates g
  rw [h.unique first]
  exact le

theorem unique_first [DecidableEq A] : List.Sublist w t ↔
    ∃ p, First w t p ∧ (∀ q, First w t q → p = q) ∧
      (∀ q, Picks w t q → NoLater p q) := by
  constructor
  · intro h
    obtain ⟨q,g⟩ := subsequence.mp h
    obtain ⟨p,f,_⟩ := dominates g
    exact ⟨p,f,fun _ => f.unique,fun _ => f.earliest⟩
  · intro h
    obtain ⟨p,f,_⟩ := h
    exact subsequence.mpr ⟨p,f.picks⟩

section Algorithm

variable [DecidableEq A]

def scan : List A → List A → Option (List Nat)
  | [], _ => some []
  | _ :: _, [] => none
  | x :: w, y :: t =>
    if x = y then (scan w t).map (fun p => 0 :: bump p)
    else (scan (x :: w) t).map bump

theorem First.computes (h : First w t p) : scan w t = some p := by
  induction h with
  | done => simp [scan]
  | take _ _ ih => simp [scan,ih]
  | skip ne _ ih => simp [scan,ne,ih]

theorem sound (h : scan w t = some p) : First w t p := by
  induction t generalizing w p with
  | nil =>
    cases w with
    | nil => simp [scan] at h; subst p; exact .done _
    | cons => simp [scan] at h
  | cons y t ih =>
    cases w with
    | nil => simp [scan] at h; subst p; exact .done _
    | cons a w =>
      by_cases eq : a = y
      · subst y
        cases tail : scan w t with
        | none => simp [scan,tail] at h
        | some q =>
          simp [scan,tail] at h
          subst p
          exact .take _ (ih tail)
      · cases tail : scan (a :: w) t with
        | none => simp [scan,eq,tail] at h
        | some q =>
          simp [scan,eq,tail] at h
          subst p
          exact .skip eq (ih tail)

theorem scan_iff : (∃ p, scan w t = some p) ↔ List.Sublist w t := by
  constructor
  · intro h
    obtain ⟨p,ok⟩ := h
    exact subsequence.mpr ⟨p,(sound ok).picks⟩
  · intro h
    obtain ⟨p,f,_⟩ := unique_first.mp h
    exact ⟨p,f.computes⟩

theorem output (h : scan w t = some p) :
    p.length = w.length ∧ p.Pairwise (· < ·) ∧ (∀ i ∈ p, i < t.length) ∧
    read t p = w.map some ∧ (∀ q, Picks w t q → NoLater p q) := by
  have f := sound h
  exact ⟨f.picks.length,f.picks.strict,f.picks.in_range,f.picks.reads,fun _ => f.earliest⟩

/-- A single common tape supports a whole family with the same local rule.
No ordering or finiteness assumption is made about the family. -/
theorem common (family : List A → Prop) (t : List A) :
    (∀ w, family w → List.Sublist w t) ↔
    ∀ w, family w → ∃ p, scan w t = some p ∧ First w t p ∧
      (∀ q, First w t q → p = q) ∧
      (∀ q, q.Pairwise (· < ·) → read t q = w.map some → NoLater p q) := by
  constructor
  · intro all w member
    obtain ⟨p,first,unique,earliest⟩ := unique_first.mp (all w member)
    exact ⟨p,first.computes,first,unique,fun q lt ok => earliest q (from_positions lt ok)⟩
  · intro all w member
    obtain ⟨p,ok,_⟩ := all w member
    exact scan_iff.mp ⟨p,ok⟩

end Algorithm

/-- Uniqueness concerns the rule. Without it a single station visit
can already have two different embeddings. -/
theorem repeated (a : A) :
    Picks [a] [a,a] [0] ∧ Picks [a] [a,a] [1] ∧ First [a] [a,a] [0] :=
  ⟨.take a (.skip a .nil), .skip a (.take a .nil), .take a (.done _)⟩

end Greedy
