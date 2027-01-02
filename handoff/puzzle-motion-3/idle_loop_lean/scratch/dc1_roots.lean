-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `Unwind.lean` and `IdleLoop.lean`.
-/

namespace DoubleCrossing

open Unwind IdleLoop

/-! ## Roots of two-part plays -/

section Roots

variable {α : Type} {ind : α → α → Prop}

/-- Leaving out letters can be done before or after exchanges. -/
theorem swap_sub {u v : List α} (h : Swap ind u v) : ∀ {u' : List α}, u'.Sublist u →
    ∃ v', v'.Sublist v ∧ Swap ind u' v' := by
  induction h with
  | refl w => exact fun s => ⟨_, s, .refl _⟩
  | head a _ ih =>
    intro u' s
    cases s with
    | cons _ s => obtain ⟨v', h1, h2⟩ := ih s; exact ⟨v', .cons _ h1, h2⟩
    | cons₂ _ s => obtain ⟨v', h1, h2⟩ := ih s; exact ⟨a :: v', .cons₂ _ h1, .head a h2⟩
  | @swap a b w h =>
    intro u' s
    cases s with
    | cons _ s =>
      cases s with
      | cons _ s => exact ⟨_, .cons _ (.cons _ s), .refl _⟩
      | cons₂ _ s => exact ⟨_, .cons₂ _ (.cons _ s), .refl _⟩
    | cons₂ _ s =>
      cases s with
      | cons _ s => exact ⟨_, .cons _ (.cons₂ _ s), .refl _⟩
      | cons₂ _ s => exact ⟨_, .cons₂ _ (.cons₂ _ s), .swap _ h⟩
  | trans _ _ h k =>
    intro u' s
    obtain ⟨v', h1, h2⟩ := h s
    obtain ⟨w', k1, k2⟩ := k h1
    exact ⟨w', k1, h2.trans k2⟩

variable [DecidableRel ind] [DecidableEq α]

/-- A letter that is not found either meets an obstacle or is independent of everything. -/
theorem pull_cases {a : α} : ∀ {x : List α}, pull ind a x = none →
    (∀ y, pull ind a (x ++ y) = none) ∨ ∀ b, b ∈ x → ind a b
  | [], _ => Or.inr fun _ h => (List.not_mem_nil _ h).elim
  | b :: x, h => by
    by_cases e : b = a
    · subst e; rw [pull_same] at h; cases h
    · by_cases k : ind a b
      · rw [pull_pass _ e k] at h
        have h' : pull ind a x = none := by
          cases t : pull ind a x with
          | none => rfl
          | some _ => rw [t] at h; cases h
        rcases pull_cases h' with c | c
        · exact Or.inl fun y => by rw [List.cons_append, pull_pass _ e k, c y]; rfl
        · refine Or.inr fun d m => ?_
          cases m with
          | head => exact k
          | tail _ m => exact c d m
      · exact Or.inl fun y => by rw [List.cons_append]; exact pull_stop _ e k

theorem pull_over (I : Indep ind) {a : α} : ∀ {x : List α}, (∀ b, b ∈ x → ind a b) → ∀ y : List α,
    pull ind a (x ++ y) = (pull ind a y).map (x ++ ·)
  | [], _, y => by
    show pull ind a y = (pull ind a y).map fun z => [] ++ z
    cases pull ind a y <;> rfl
  | b :: x, h, y => by
    have k := h b (List.mem_cons_self _ _)
    rw [List.cons_append, pull_pass _ (I.ne k) k,
      pull_over I (fun c m => h c (List.mem_cons_of_mem _ m)) y]
    cases pull ind a y <;> rfl

/-- What cannot be reached behind one copy of `c` cannot be reached behind two. -/
theorem pull_double (I : Indep ind) {a : α} {c q : List α} (h : pull ind a (c ++ q) = none) :
    pull ind a (c ++ (c ++ q)) = none := by
  rcases pull_cases (pull_append_none h) with k | k
  · exact k _
  · rw [pull_over I k, h]; rfl

end Roots

section Powers

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- **Doubling.** If `p c q` is tight and `c c` is tight, then `p c c q` is tight. -/
theorem tight_double (I : Indep com) {c q : List (G × Bool)} (cc : Tight com (c ++ c)) :
    ∀ {p : List (G × Bool)}, Tight com (p ++ (c ++ q)) → Tight com (p ++ (c ++ (c ++ q)))
  | s :: p, h => by
    refine ⟨?_, tight_double I cc h.2⟩
    have h1 : pull (free com) (inv s) (p ++ (c ++ q)) = none := h.1
    show pull (free com) (inv s) (p ++ (c ++ (c ++ q))) = none
    rcases pull_cases (pull_append_none h1) with k | k
    · exact k _
    · have J := free_indep I
      rw [pull_over J k] at h1 ⊢
      have h2 : pull (free com) (inv s) (c ++ q) = none := by
        cases t : pull (free com) (inv s) (c ++ q) with
        | none => rfl
        | some _ => rw [t] at h1; cases h1
      rw [pull_double J h2]; rfl
  | [], h => by
    have main : ∀ c1 c2 : List (G × Bool), c = c1 ++ c2 → Tight com (c2 ++ (c ++ q)) := by
      intro c1 c2
      induction c2 generalizing c1 with
      | nil => exact fun _ => h
      | cons s c2 ih =>
        intro e
        refine ⟨?_, ih (c1 ++ [s]) (by rw [e, List.append_assoc]; rfl)⟩
        have h1 : Tight com (c1 ++ (s :: (c2 ++ c))) := by
          have : c ++ c = c1 ++ (s :: (c2 ++ c)) := by
            conv => lhs; arg 1; rw [e]
            rw [List.append_assoc]; rfl
          rwa [this] at cc
        have h2 : pull (free com) (inv s) (c2 ++ c) = none := (Clear.right h1).1
        show pull (free com) (inv s) (c2 ++ (c ++ q)) = none
        rcases pull_cases h2 with k | k
        · rw [← List.append_assoc]; exact k q
        · have m : s ∈ c2 ++ c := List.mem_append_right _ (by rw [e]; simp)
          exact (I.irrefl s.1 (k s m)).elim
    exact main [] c rfl

/-- **Turning a play around its middle.** Every tight play is, up to exchanges, `u` and then `c`
and then `u` backwards, where `c` can be repeated without cancelling. -/
theorem middle (I : Indep com) : ∀ (n : Nat) {w : List (G × Bool)}, w.length ≤ n → Tight com w →
    ∃ u c, Swap (free com) w (u ++ (c ++ back u)) ∧ Tight com (c ++ c)
  | n, w, le, h => by
    have J := free_indep I
    obtain ⟨a, b, c, h1, h2, h3⟩ := meet I h h
    rcases List.eq_nil_or_concat c with e | ⟨c, x, e⟩
    · subst e
      refine ⟨[], w, by rw [List.nil_append]; simpa [back] using Swap.refl (ind := free com) w, ?_⟩
      have s : Swap (free com) (a ++ b) (w ++ w) := by
        have k1 := (h1.symm J).append_right w
        have k2 := (h2.symm J).append_left a
        rw [List.append_nil] at k1
        exact k2.trans k1
      exact Tight.swap I s h3
    · rw [List.concat_eq_append] at e
      subst e
      match n, le with
      | 0, le =>
        have := h1.length
        simp at this; omega
      | n + 1, le =>
        rw [back_append] at h2
        have p1 := pull_same (ind := free com) (inv x) (back c ++ b)
        obtain ⟨v1, p2, _⟩ := pull_some J ((h2.symm J).trans h1)
          (show pull (free com) (inv x) (back [x] ++ back c ++ b) = some (back c ++ b) from p1)
        rw [← List.append_assoc] at p2
        cases t : pull (free com) (inv x) (a ++ c) with
        | none =>
          obtain ⟨_, y', k, _⟩ := pull_beyond p2 t
          rw [pull_stop [] (fun e => inv_ne x e.symm) (fun f => I.irrefl x.1 f)] at k
          cases k
        | some v =>
          have s1 : Swap (free com) w (inv x :: (v ++ [x])) := by
            have := (pull_swap J t).append_right [x]
            rw [← List.append_assoc] at h1
            exact h1.trans this
          have t1 := Tight.swap I s1 h
          have len := s1.length
          simp at len
          obtain ⟨u, d, s2, s3⟩ := middle I n (w := v) (by omega) (Clear.left t1.2)
          refine ⟨inv x :: u, d, s1.trans ?_, s3⟩
          rw [back_cons, inv_inv]
          have := (s2.append_right [x]).head (inv x)
          simpa only [List.append_assoc, List.cons_append] using this

/-- `n` rounds of `c` between `u` and `u` backwards. -/
theorem same_rounds (I : Indep com) {w u c : List (G × Bool)} (h : Same com w (u ++ (c ++ back u))) :
    ∀ n, Same com (again n w) (u ++ (again n c ++ back u))
  | 0 => (same_back u).symm
  | n + 1 => by
    have ih := same_rounds I h n
    have h1 := (h.append_right (again n w)).trans (ih.append_left _)
    have h2 := ((back_same (com := com) u).append_right (again n c ++ back u)).append_left (u ++ c)
    have e1 : again (n + 1) w = w ++ again n w := rfl
    have e2 : again (n + 1) c = c ++ again n c := rfl
    rw [e1, e2]
    refine h1.trans ?_
    simpa only [List.append_assoc, List.nil_append] using h2

theorem tight_rounds (I : Indep com) {u c : List (G × Bool)} (cc : Tight com (c ++ c))
    (h : Tight com (u ++ (c ++ back u))) : ∀ n, Tight com (u ++ (c ++ (again n c ++ back u)))
  | 0 => h
  | n + 1 => by
    have := tight_double I cc (tight_rounds I cc h n)
    have e : again (n + 1) c = c ++ again n c := rfl
    rw [e, List.append_assoc]; exact this

/-- **Roots.** Let `n` rounds of a play be of the kind of a play with steps at the places `P` and
then steps at the places `Q`. Then the same holds for every smaller number of rounds. -/
theorem root_split (I : Indep com) {P Q : G → Prop} {w s t : List (G × Bool)} {m n : Nat}
    (le : m ≤ n) (h : Same com (again n w) (s ++ t)) (hs : ∀ e, e ∈ s → P e.1)
    (ht : ∀ e, e ∈ t → Q e.1) : ∃ s' t', Swap (free com) (unwind com (again m w)) (s' ++ t') ∧
      (∀ e, e ∈ s' → P e.1) ∧ ∀ e, e ∈ t' → Q e.1 := by
  match m, n, le with
  | 0, _, _ => exact ⟨[], [], .refl _, fun _ h => (List.not_mem_nil _ h).elim,
      fun _ h => (List.not_mem_nil _ h).elim⟩
  | m + 1, n + 1, le =>
    have J := free_indep I
    obtain ⟨u, c, h1, cc⟩ := middle I _ (Nat.le_refl _) (unwind_tight I w)
    have tw := Tight.swap I h1 (unwind_tight I w)
    have sw := (unwind_same I w).trans h1.same
    have e : ∀ k, u ++ (again (k + 1) c ++ back u) = u ++ (c ++ (again k c ++ back u)) := by
      intro k
      have : again (k + 1) c = c ++ again k c := rfl
      rw [this, List.append_assoc]
    have tn := tight_rounds I cc tw n
    have tm := tight_rounds I cc tw m
    -- the tight form of the whole is an exchange of a short form of `s` and `t`
    obtain ⟨a, b, d, k1, k2, k3⟩ := meet I (unwind_tight I t) (unwind_tight I s)
    have s1 : Same com (s ++ t) (a ++ b) := by
      have t1 := (((unwind_same I s).trans k1.same).append_right t).trans
        (((unwind_same I t).trans k2.same).append_left (a ++ d))
      have t3 := ((same_back (com := com) d).append_right b).append_left a
      refine t1.trans ?_
      simpa only [List.append_assoc, List.nil_append] using t3
    have s2 : Swap (free com) (u ++ (c ++ (again n c ++ back u))) (a ++ b) := by
      have t1 := (same_rounds I sw (n + 1)).symm.trans (h.trans s1)
      rw [e n] at t1
      have t2 := unwind_congr I t1
      rwa [Tight.unwind tn, Tight.unwind k3] at t2
    have sub : (u ++ (c ++ (again m c ++ back u))).Sublist (u ++ (c ++ (again n c ++ back u))) := by
      refine (List.Sublist.refl u).append ((List.Sublist.refl c).append ?_)
      refine List.Sublist.append ?_ (List.Sublist.refl _)
      have : ∀ m n : Nat, m ≤ n → (again m c).Sublist (again n c) := by
        intro m n le
        induction n generalizing m with
        | zero => have : m = 0 := by omega
                  subst this; exact List.Sublist.refl _
        | succ n ih =>
          cases m with
          | zero => exact List.nil_sublist _
          | succ m => exact (List.Sublist.refl c).append (ih m (by omega))
      exact this m n (by omega)
    obtain ⟨v, v1, v2⟩ := swap_sub s2 sub
    obtain ⟨s', t', e1, e2, e3⟩ := List.sublist_append_iff.1 v1
    subst e1
    refine ⟨s', t', ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have t1 := same_rounds I sw (m + 1)
      rw [e m] at t1
      have t2 := unwind_congr I t1
      rw [Tight.unwind tm] at t2
      exact t2.trans v2
    · exact hs x (mem_unwind I ((k1.mem x).2 (List.mem_append_left _ (e2.subset hx))))
    · exact ht x (mem_unwind I ((k2.mem x).2 (List.mem_append_right _ (e3.subset hx))))

end Powers

end DoubleCrossing
