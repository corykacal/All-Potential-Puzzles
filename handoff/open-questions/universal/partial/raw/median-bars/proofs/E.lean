-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBD

namespace MedianBars

open PairGates CornerContacts

universe u v w x

section

/-- A list of all bars of a machine with `m` triples and `h` relays. -/
def crew (m h : Nat) : List ((Fin m × Fin 3) ⊕ Fin h) :=
  ((fins m).bind fun q => (fins 3).map fun a => .inl (q,a)) ++ (fins h).map .inr

theorem crew_all {m h : Nat} (k : (Fin m × Fin 3) ⊕ Fin h) : k ∈ crew m h := by
  unfold crew
  rw [List.mem_append]
  cases k with
  | inl k =>
    exact .inl (List.mem_bind.mpr ⟨k.1,fins_all _,List.mem_map.mpr ⟨k.2,fins_all _,rfl⟩⟩)
  | inr s => exact .inr (List.mem_map.mpr ⟨s,fins_all s,rfl⟩)

/-- Exactly the bars `a` and `b` are on. -/
def pairOn {m : Nat} (a b : Fin m × Fin 3) : Fin m × Fin 3 → Nat :=
  fun j => if j = a ∨ j = b then 1 else 0

theorem pairOn_legal {m : Nat} {a b : Fin m × Fin 3} (h : a = b ∨ a.1 ≠ b.1) :
    (triples m).Legal (pairOn a b) := by
  rw [triples_legal]
  refine ⟨fun k => by unfold pairOn; split <;> omega,fun q x y ne hit => ?_⟩
  have on : ∀ k, 1 ≤ pairOn a b k → k = a ∨ k = b := by
    intro k h
    unfold pairOn at h
    by_cases e : k = a ∨ k = b
    · exact e
    · rw [if_neg e] at h; omega
  have diff : (q,x) ≠ (q,y) := fun e => ne (Prod.mk.inj e).2
  rcases on _ hit.1 with e | e <;> rcases on _ hit.2 with f | f
  · exact diff (e.trans f.symm)
  · rcases h with h | h
    · exact diff (e.trans (h.trans f.symm))
    · rw [← e,← f] at h; exact h rfl
  · rcases h with h | h
    · exact diff (e.trans (h.symm.trans f.symm))
    · rw [← e,← f] at h; exact h rfl
  · exact diff (e.trans f.symm)

theorem pairOn_left {m : Nat} (a b : Fin m × Fin 3) : pairOn a b a = 1 := if_pos (.inl rfl)
theorem pairOn_right {m : Nat} (a b : Fin m × Fin 3) : pairOn a b b = 1 := if_pos (.inr rfl)

theorem two_alike (f : Fin 3 → Bool) : ∃ a b, a ≠ b ∧ f a = f b := by
  by_cases h : f 0 = f 1
  · exact ⟨0,1,by decide,h⟩
  by_cases k : f 0 = f 2
  · exact ⟨0,2,by decide,k⟩
  refine ⟨1,2,by decide,?_⟩
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> simp_all

/-- The one relay of a triple is low while bar 0 is on and high while bar 1 is on. -/
def tripleLow (m h : Nat) (s : Fin h) (k : Fin m × Fin 3) (_ : Side) : Nat :=
  if k.1.val = s.val ∧ k.2 = 1 then 1 else 0

def tripleHigh (m h : Nat) (s : Fin h) (k : Fin m × Fin 3) (_ : Side) : Nat :=
  if k.1.val = s.val ∧ k.2 = 0 then 0 else 1

theorem triple_plan {m h : Nat} (le : m ≤ h) : Plan (H := Fin h) (tripleList m) (fun _ => 1)
    (fun k => decide (k.2 = 2)) (fun _ => true) (fun _ => 1) (tripleLow m h) (tripleHigh m h) where
  fits s i g := by unfold tripleLow; split <;> omega
  meets := by
    intro s i g j k _ _ ni nj ⟨x,y,lx,ly,st,hx,hy⟩
    have up : ∀ {i g}, Names (tripleList m) i g → g = on := by
      intro i g ⟨c,mem,e⟩
      obtain ⟨q,h⟩ := triple_mem.mp mem
      rcases h with h | h | h <;> subst h <;> rcases e with e | e <;> exact e.2.symm
    have e1 := up ni
    have e2 := up nj
    subst e1 e2
    unfold tripleLow tripleHigh
    by_cases a : i.1.val = s.val ∧ i.2 = 1
    · by_cases b : j.1.val = s.val ∧ j.2 = 0
      · exfalso
        have same : i.1 = j.1 := Fin.ext (a.1.trans b.1.symm)
        have ei : i = (i.1,1) := Prod.ext rfl a.2
        have ej : j = (i.1,0) := Prod.ext same.symm b.2
        rw [ei] at hx
        rw [ej] at hy
        have hx : 1 ≤ x (i.1,1) := hx
        have hy : 1 ≤ y (i.1,0) := hy
        have tx := (triples_legal.mp lx).2 i.1 1 0 (by decide)
        have ty := (triples_legal.mp ly).2 i.1 1 0 (by decide)
        rcases st with e | ⟨k,sl⟩
        · rw [e] at tx hx; exact tx ⟨hx,hy⟩
        · by_cases f : (i.1,(1 : Fin 3)) = k
          · have := sl.rest (i.1,0) (fun g => by
              have := (Prod.mk.inj (g.trans f.symm)).2
              exact absurd this (by decide))
            omega
          · have := sl.rest (i.1,1) f
            omega
      · rw [if_neg b]; split <;> omega
    · rw [if_neg a]; omega
  settles := by
    intro c mem _ same
    obtain ⟨q,h⟩ := triple_mem.mp mem
    rcases h with h | h | h
    · subst h
      refine ⟨⟨q.val,Nat.lt_of_lt_of_le q.isLt le⟩,(show true ≠ decide ((0 : Fin 3) = 2) by decide),.inl ?_⟩
      show tripleHigh m h _ (q,0) on < tripleLow m h _ (q,1) on
      unfold tripleLow tripleHigh
      rw [if_pos ⟨rfl,rfl⟩,if_pos ⟨rfl,rfl⟩]; omega
    · subst h
      exact absurd (show decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) from same) (by decide)
    · subst h
      exact absurd (show decide ((1 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) from same) (by decide)

/-- **The count is sharp.** Take `m` triples of bars, at most one of each on. Bars in two directions
with `h` relay bars and corner contacts show exactly this if and only if there is a relay for every
triple, for the best choice of directions. -/
theorem triples_count (m h : Nat) :
    (∃ (dir : Fin m × Fin 3 → Bool) (across : Fin h → Bool) (M : Machine ((Fin m × Fin 3) ⊕ Fin h)),
      OnlyCorners M ∧ Crossing M (both dir across) ∧ Carries M (triples m)) ↔ m ≤ h := by
  constructor
  · intro ⟨dir,across,M,only,cross,ex⟩
    have two := fun q => two_alike fun a => dir (q,a)
    let a := fun q => Classical.choose (two q)
    have ha : ∀ q, ∃ b, a q ≠ b ∧ dir (q,a q) = dir (q,b) := fun q => Classical.choose_spec (two q)
    let b := fun q => Classical.choose (ha q)
    have hb : ∀ q, a q ≠ b q ∧ dir (q,a q) = dir (q,b q) := fun q => Classical.choose_spec (ha q)
    have up : ∀ {q r : Fin m} (x y : Fin 3), q ≠ r → ∃ p, (triples m).Legal p ∧
        on.has (p (q,x)) ∧ on.has (p (r,y)) := fun {q r} x y ne =>
      ⟨pairOn (q,x) (r,y),pairOn_legal (.inr ne),
        Nat.le_of_eq (pairOn_left _ _).symm,Nat.le_of_eq (pairOn_right _ _).symm⟩
    refine relays_at_least crew_all only cross ex (fun q => apart (q,a q) (q,b q))
      (fun q e => (hb q).1 (Prod.mk.inj e).2)
      (fun q p lp hit => (triples_legal.mp lp).2 q _ _ (hb q).1 hit) (fun q => ?_)
      (fun q => (hb q).2)
      (fun q r ne => ⟨up _ _ ne,up _ _ ne,up _ _ ne,up _ _ ne⟩)
    refine ⟨pairOn (q,a q) (q,a q),pairOn (q,b q) (q,b q),pairOn_legal (.inl rfl),
      pairOn_legal (.inl rfl),Nat.le_of_eq (pairOn_left _ _).symm,
      Nat.le_of_eq (pairOn_left _ _).symm,fun l li lj => ?_⟩
    unfold pairOn
    rw [if_neg (fun h => h.elim li li),if_neg (fun h => h.elim lj lj)]
  · intro le
    obtain ⟨all,nd,sub⟩ := no_repeats (crew m h)
    exact ⟨_,_,_,relays_corners,relays_crossing,
      (triple_plan le).carries nd fun k => sub k (crew_all k)⟩

end

end MedianBars
