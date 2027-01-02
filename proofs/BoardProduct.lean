/-!
Independent boards on one table, for research/tilt/corner_slope.md. Append to
CornerSlope.lean and check with Lean 4.12 and --stdin.

Every command belongs to one board and moves only that board. One keeper
may drop k calls from the whole script. The script is safe exactly when
the calls of each board form a script which is safe against all k losses
by itself. So the least lengths add, for any finite family of boards, with
no assumption on the boards and no shared clock.
-/
namespace BoardProduct
open CornerSlope

variable {I : Type}

def total (n : I → Nat) : List I → Nat
  | [] => 0
  | i::l => n i + total n l

theorem total_le {m n : I → Nat} (h : ∀ i, m i ≤ n i) (l : List I) : total m l ≤ total n l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (h i) ih

theorem total_same {m n : I → Nat} {l : List I} (h : ∀ i ∈ l, m i = n i) :
    total m l = total n l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total,total,h i (List.mem_cons_self _ _),
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

variable [DecidableEq I] {S C : I → Type}
variable {f : ∀ i, S i → C i → S i} {goal z : ∀ i, S i} {k : Nat}

abbrev Call (C : I → Type) := (i : I) × C i

/-- A call changes one coordinate by the rule of its own board. -/
def step (f : ∀ i, S i → C i → S i) (z : ∀ i, S i) (a : Call C) : ∀ i, S i :=
  fun i => if h : a.1 = i then h ▸ f a.1 (z a.1) a.2 else z i

/-- The calls addressed to board i, in order. -/
def on (i : I) : List (Call C) → List (C i)
  | [] => []
  | a::w => if h : a.1 = i then (h ▸ a.2) :: on i w else on i w

theorem on_self (i : I) (c : C i) (w : List (Call C)) : on i (⟨i,c⟩::w) = c :: on i w := by
  simp [on]

theorem on_other {i j : I} (ne : j ≠ i) (c : C j) (w : List (Call C)) :
    on i (⟨j,c⟩::w) = on i w := by
  simp [on,ne]

theorem on_append (i : I) (u v : List (Call C)) : on i (u ++ v) = on i u ++ on i v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨j,c⟩ := a
    by_cases e : j = i
    · subst e
      rw [List.cons_append,on_self,on_self,ih,List.cons_append]
    rw [List.cons_append,on_other e,on_other e,ih]

theorem run_on (w : List (Call C)) (z : ∀ i, S i) (i : I) :
    run (step f) z w i = run (f i) (z i) (on i w) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j,c⟩ := a
    rw [run,ih]
    by_cases e : j = i
    · subst e
      rw [on_self,run]
      simp [step]
    rw [on_other e]
    simp [step,e]

theorem on_sublist {v w : List (Call C)} (h : v.Sublist w) (i : I) :
    (on i v).Sublist (on i w) ∧ (on i w).length + v.length ≤ (on i v).length + w.length := by
  induction h with
  | slnil => exact ⟨.slnil,Nat.le_refl _⟩
  | cons a _ ih =>
    obtain ⟨j,c⟩ := a
    by_cases e : j = i
    · subst e
      rw [on_self]
      exact ⟨ih.1.cons _,by simp only [List.length_cons]; omega⟩
    rw [on_other e]
    exact ⟨ih.1,by simp only [List.length_cons]; omega⟩
  | cons₂ a _ ih =>
    obtain ⟨j,c⟩ := a
    by_cases e : j = i
    · subst e
      rw [on_self,on_self]
      exact ⟨ih.1.cons₂ _,by simp only [List.length_cons]; omega⟩
    rw [on_other e,on_other e]
    exact ⟨ih.1,by simp only [List.length_cons]; omega⟩

/-- Losses on one board can be realized without touching the others. -/
theorem lift (i : I) {w : List (Call C)} {u : List (C i)} (h : u.Sublist (on i w)) :
    ∃ v : List (Call C), v.Sublist w ∧ on i v = u ∧
      w.length + u.length = v.length + (on i w).length := by
  induction w generalizing u with
  | nil =>
    exact ⟨[],.slnil,(List.sublist_nil.mp h).symm,by rw [List.sublist_nil.mp h]; rfl⟩
  | cons a w ih =>
    obtain ⟨j,c⟩ := a
    by_cases e : j = i
    · subst e
      rw [on_self] at h ⊢
      rcases List.sublist_cons_iff.mp h with g|⟨r,rfl,g⟩
      · obtain ⟨v,s,t,l⟩ := ih g
        exact ⟨v,s.cons _,t,by simp only [List.length_cons]; omega⟩
      obtain ⟨v,s,t,l⟩ := ih g
      exact ⟨⟨j,c⟩::v,s.cons₂ _,by rw [on_self,t],by simp only [List.length_cons]; omega⟩
    rw [on_other e] at h ⊢
    obtain ⟨v,s,t,l⟩ := ih h
    exact ⟨⟨j,c⟩::v,s.cons₂ _,by rw [on_other e,t],by simp only [List.length_cons]; omega⟩

/-- Every board separately has to survive the whole budget. -/
theorem robust_iff (w : List (Call C)) :
    Robust (step f) goal k w ↔ ∀ i, Robust (f i) (goal i) k (on i w) := by
  constructor
  · intro h i x u sub len
    obtain ⟨v,s,t,l⟩ := lift i sub
    have e := congrFun (h (fun j => if h : i = j then h ▸ x else goal j) v s (by omega)) i
    rw [run_on,t] at e
    simpa using e
  intro h z v sub len
  funext i
  obtain ⟨s,l⟩ := on_sublist sub i
  rw [run_on]
  exact h i (z i) _ s (by omega)

/-! ## The least lengths add -/

/-- One more call adds one to exactly one summand. -/
theorem total_succ {m n : I → Nat} {i : I} {l : List I} (nd : l.Nodup) (hi : i ∈ l)
    (at_i : n i = m i + 1) (off : ∀ j, j ≠ i → n j = m j) : total n l = total m l + 1 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [total,total]
    by_cases e : j = i
    · subst e
      rw [at_i,total_same fun r hr => off r fun e => no (e ▸ hr)]
      omega
    have := ih nd ((List.mem_cons.mp hi).resolve_left fun h => e h.symm)
    rw [off j e,this]
    omega

/-- Every index occurs once in all, so the boards share out the calls. -/
theorem length_total {all : List I} (nd : all.Nodup) (every : ∀ i, i ∈ all)
    (w : List (Call C)) : w.length = total (fun i => (on i w).length) all := by
  induction w with
  | nil =>
    have zero : ∀ l : List I, total (fun i => (on i ([] : List (Call C))).length) l = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [total,ih]; rfl
    exact (zero _).symm
  | cons a w ih =>
    obtain ⟨i,c⟩ := a
    rw [total_succ (i:=i) (m:=fun j => (on j w).length) nd (every i)
      (by rw [on_self]; rfl) (fun j ne => by rw [on_other fun e => ne e.symm]),← ih]
    rfl

/-- Play the script of each board in turn. -/
def serial (w : ∀ i, List (C i)) : List I → List (Call C)
  | [] => []
  | i::l => (w i).map (fun c => ⟨i,c⟩) ++ serial w l

theorem on_block (i : I) (u : List (C i)) : on i (u.map fun c => (⟨i,c⟩ : Call C)) = u := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [List.map_cons,on_self,ih]

theorem off_block {i j : I} (ne : j ≠ i) (u : List (C j)) :
    on i (u.map fun c => (⟨j,c⟩ : Call C)) = [] := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [List.map_cons,on_other ne,ih]

theorem on_serial (w : ∀ i, List (C i)) {l : List I} (nd : l.Nodup) (i : I) :
    on i (serial w l) = if i ∈ l then w i else [] := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [serial,on_append,ih nd]
    by_cases e : j = i
    · subst e
      rw [on_block,if_neg no,if_pos (List.mem_cons_self _ _),List.append_nil]
    rw [off_block e,List.nil_append]
    by_cases m : i ∈ l
    · rw [if_pos m,if_pos (List.mem_cons_of_mem _ m)]
    rw [if_neg m,if_neg fun h => m ((List.mem_cons.mp h).resolve_left fun h => e h.symm)]

/-- Any scripts for the separate boards combine, in any case one after the other. -/
theorem combine {all : List I} (nd : all.Nodup) (every : ∀ i, i ∈ all)
    (w : ∀ i, List (C i)) (h : ∀ i, Robust (f i) (goal i) k (w i)) :
    Robust (step f) goal k (serial w all) ∧
      (serial w all).length = total (fun i => (w i).length) all := by
  have e : ∀ i, on i (serial w all) = w i := fun i => by
    rw [on_serial w nd i,if_pos (every i)]
  refine ⟨(robust_iff _).mpr fun i => by rw [e i]; exact h i,?_⟩
  rw [length_total nd every]
  simp only [e]

/-- The price of a finite family of boards is the sum of the prices. -/
theorem shortest_sum {all : List I} (nd : all.Nodup) (every : ∀ i, i ∈ all) {n : I → Nat}
    (h : ∀ i, Shortest (f i) (goal i) k (n i)) :
    Shortest (step f) goal k (total n all) := by
  have pick : ∀ i, ∃ w, Robust (f i) (goal i) k w ∧ w.length = n i := fun i => (h i).1
  let w := fun i => Classical.choose (pick i)
  have good := fun i => Classical.choose_spec (pick i)
  constructor
  · obtain ⟨r,l⟩ := combine nd every w fun i => (good i).1
    refine ⟨_,r,l.trans ?_⟩
    exact total_same fun i _ => (good i).2
  intro v hv
  rw [length_total nd every v]
  exact total_le (fun i => (h i).2 _ ((robust_iff v).mp hv i)) all

/-- Conversely a safe script for the family contains a shortest one for
each board, so a shortest length of the family always splits this way. -/
theorem shortest_split {all : List I} (nd : all.Nodup) (every : ∀ i, i ∈ all) {m : Nat}
    (h : Shortest (step f) goal k m) :
    ∃ n : I → Nat, (∀ i, Shortest (f i) (goal i) k (n i)) ∧ m = total n all := by
  obtain ⟨⟨w,rob,len⟩,least⟩ := h
  have each := (robust_iff w).mp rob
  have some_least : ∀ i, ∃ n, Shortest (f i) (goal i) k n := by
    intro i
    suffices ∀ l, (∃ u, Robust (f i) (goal i) k u ∧ u.length ≤ l) →
        ∃ n, Shortest (f i) (goal i) k n from this _ ⟨_,each i,Nat.le_refl _⟩
    intro l
    induction l with
    | zero =>
      rintro ⟨u,r,e⟩
      exact ⟨0,⟨u,r,by omega⟩,fun _ _ => Nat.zero_le _⟩
    | succ l ih =>
      intro up
      by_cases e : ∃ u, Robust (f i) (goal i) k u ∧ u.length ≤ l
      · exact ih e
      obtain ⟨u,r,le⟩ := up
      have big : ∀ v, Robust (f i) (goal i) k v → l+1 ≤ v.length := by
        intro v hv
        by_cases s : v.length ≤ l
        · exact (e ⟨v,hv,s⟩).elim
        omega
      exact ⟨l+1,⟨u,r,Nat.le_antisymm le (big u r)⟩,big⟩
  let n := fun i => Classical.choose (some_least i)
  have hn := fun i => Classical.choose_spec (some_least i)
  refine ⟨n,hn,?_⟩
  obtain ⟨⟨v,rv,lv⟩,low⟩ := shortest_sum nd every hn
  have a := least v rv
  have b := low w rob
  exact Nat.le_antisymm (by rw [lv] at a; exact a) (by rw [len] at b; exact b)

end BoardProduct
