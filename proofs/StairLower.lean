/-!
A lower bound for every deletion-tolerant script for Z (XY)^r Z.
Prepend StairUpper.lean. The alphabet is Nat, with Z=0, X=1, Y=2.
Unused commands are allowed. No geometry is assumed.
-/
namespace StairLower
open StairUpper
variable {u v w : List Nat} {r k : Nat}

theorem erase (a k : Nat) (w : List Nat) :
    ∃ v : List Nat, v.Sublist w ∧ w.length ≤ v.length + k ∧ v.count a = w.count a - k := by
  induction w generalizing k with
  | nil => exact ⟨[], .refl _, by simp, by simp⟩
  | cons b w ih =>
    by_cases eq : b = a
    · subst b
      cases k with
      | zero => exact ⟨_, .refl _, by simp, by simp⟩
      | succ k =>
        obtain ⟨v,h,l,c⟩ := ih k
        exact ⟨v,h.cons _,by simp; omega,by simp [List.count_cons,c]⟩
    · obtain ⟨v,h,l,c⟩ := ih k
      exact ⟨b::v,h.cons₂ b,by simp; omega,by simp [List.count_cons,eq,c]⟩

theorem split_gate (w : List Nat) (hk : k < w.count 0) :
    ∃ a b : List Nat, w = a ++ (0::b) ∧ b.count 0 = k := by
  induction w with
  | nil => simp at hk
  | cons x w ih =>
    by_cases h : k < w.count 0
    · obtain ⟨a,b,e,hb⟩ := ih h
      exact ⟨x::a,b,by simp [e],hb⟩
    · rw [List.count_cons] at hk
      split at hk
      · rename_i hx
        simp at hx
        exact ⟨[],w,by simp [hx],by omega⟩
      · omega

theorem trim (h : (0::w).Sublist (u++v)) (e : u.count 0 = 0) :
    (0::w).Sublist v := by
  obtain ⟨a,b,eq,sub,hb⟩ := List.sublist_append_iff.mp h
  cases a with
  | nil => rw [eq]; exact hb
  | cons x a =>
    have hx : x = 0 := by simpa using (congrArg List.head? eq).symm
    subst x
    have le := sub.count_le 0
    simp [List.count_cons,e] at le

theorem counts (r : Nat) :
    (pattern r).count 0 = 2 ∧ (pattern r).count 1 = r ∧ (pattern r).count 2 = r := by
  have h : (pairs r).count 0 = 0 ∧ (pairs r).count 1 = r ∧ (pairs r).count 2 = r := by
    induction r with
    | zero => simp [pairs]
    | succ r ih => simp [pairs,List.count_cons,ih.1,ih.2.1,ih.2.2]
  simp [pattern,List.count_cons,List.count_append,h.1,h.2.1,h.2.2]

theorem quota (h : Safe r k w) (a : Nat) (pos : 0 < (pattern r).count a) :
    (pattern r).count a + k ≤ w.count a := by
  obtain ⟨v,hv,l,c⟩ := erase a k w
  have := (h _ hv l).count_le a
  omega

theorem fit (w : List Nat) : w.count 0 + w.count 1 + w.count 2 ≤ w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.length_cons,List.count_cons,beq_iff_eq]
    split <;> split <;> split <;> omega

theorem revcount (w : List Nat) (x : Nat) : w.reverse.count x = w.count x := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.count_append,List.count_cons,ih]

theorem left_cost (h : Safe r k (u ++ (0 :: v))) (e : v.count 0 = k) :
    r ≤ u.count 1 := by
  obtain ⟨b,sub,l,c⟩ := erase 0 k v
  have good := h _ ((List.Sublist.refl u).append (sub.cons₂ 0))
    (by simp only [List.length_append,List.length_cons]; omega)
  have back : (0 :: (pairs r).reverse ++ [0]).Sublist
      (b.reverse ++ (0 :: u.reverse)) := by
    simpa [pattern,List.append_assoc] using good.reverse
  have clear : b.reverse.count 0 = 0 := by rw [revcount,c,e,Nat.sub_self]
  have cut := (trim back clear).count_le 1
  have eq := (counts r).2.1
  simp [List.count_cons,List.count_append,pattern,revcount] at eq cut
  omega

theorem right_cost (h : Safe r k (u ++ (0 :: v))) (p : 0 < r)
    (e : u.count 0 ≤ k) : r + (k - u.count 0) ≤ v.count 1 := by
  obtain ⟨a,sa,la,ca⟩ := erase 0 (u.count 0) u
  obtain ⟨b,sb,lb,cb⟩ := erase 1 (k-u.count 0) v
  have good := h _ (sa.append (sb.cons₂ 0))
    (by simp only [List.length_append,List.length_cons]; omega)
  have cut := (trim good (by omega)).count_le 1
  change (pattern r).count 1 ≤ (0::b).count 1 at cut
  rw [(counts r).2.1] at cut
  simp [List.count_cons] at cut
  omega

theorem lower (h : Safe r k w) (p : 0 < r) :
    2*r + 2 + 3*k + min k (r-1) ≤ w.length := by
  have ⟨nz,nx,ny⟩ := counts r
  have dz := quota h 0 (by omega)
  have dx := quota h 1 (by omega)
  have dy := quota h 2 (by omega)
  have room := fit w
  obtain ⟨a,b,eq,e⟩ := split_gate (k:=k) w (by omega)
  by_cases few : a.count 0 ≤ k
  · rw [eq] at h
    have x := left_cost h e
    have y := right_cost h p few
    have zero : w.count 0 = a.count 0 + (k+1) := by
      simp [eq,List.count_append,List.count_cons,e]
    have one : w.count 1 = a.count 1 + b.count 1 := by
      simp [eq,List.count_append,List.count_cons]
    omega
  · have zero : w.count 0 = a.count 0 + (k+1) := by
      simp [eq,List.count_append,List.count_cons,e]
    omega
/-- Both attainment and exclusion of every strictly shorter script. -/
theorem optimum (r k : Nat) (p : 1 ≤ r) :
    Safe r k (script r k) ∧ (script r k).length = 2*r + 2 + 3*k + min k (r-1) ∧
      ∀ v, Safe r k v → (script r k).length ≤ v.length := by
  refine ⟨script_safe r k p, script_length r k p, ?_⟩
  intro v h
  rw [script_length r k p]
  exact lower h p

end StairLower
