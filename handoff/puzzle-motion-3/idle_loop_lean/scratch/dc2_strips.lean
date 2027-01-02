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

omit [DecidableRel com] [DecidableEq G] in
/-- `n` rounds of `c` between `u` and `u` backwards. -/
theorem same_rounds {w u c : List (G × Bool)} (h : Same com w (u ++ (c ++ back u))) :
    ∀ n, Same com (again n w) (u ++ (again n c ++ back u))
  | 0 => (same_back u).symm
  | n + 1 => by
    have ih := same_rounds h n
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
      have t1 := (same_rounds sw (n + 1)).symm.trans (h.trans s1)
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
    · have t1 := same_rounds sw (m + 1)
      rw [e m] at t1
      have t2 := unwind_congr I t1
      rw [Tight.unwind tm] at t2
      exact t2.trans v2
    · exact hs x (mem_unwind I ((k1.mem x).2 (List.mem_append_left _ (e2.subset hx))))
    · exact ht x (mem_unwind I ((k2.mem x).2 (List.mem_append_right _ (e3.subset hx))))

end Powers

/-! ## What plays show -/

section Plays

variable {I V E J : Type} {M : Machine I V E} {S : Panel J I V} {A : (J → Bool) → Prop}
variable {p q r p1 q1 : I → V} {a b : Letter I E} {u v w : List (Letter I E)}
variable {l l' m : List (J → Bool)} {s t : J → Bool} {x y j : J}

/-- The step `a` changes the switch `x`. This depends on the gap of `a` alone. -/
def Cuts (M : Machine I V E) (S : Panel J I V) (x : J) (a : Letter I E) : Prop :=
  S.part x = a.1.1 ∧ S.on x (M.source a) ≠ S.on x (M.target a)

theorem cuts_inv : Cuts M S x (inv a) ↔ Cuts M S x a := by
  unfold Cuts
  rw [source_inv, target_inv]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

theorem cuts_gap (e : a.1 = b.1) (h : Cuts M S x a) : Cuts M S x b := by
  obtain ⟨g, d⟩ := a
  obtain ⟨g', d'⟩ := b
  cases e
  cases d <;> cases d' <;> first | exact h | exact cuts_inv.1 h

/-- A step changes the switch `x` exactly when its gap cuts `x`. -/
theorem step_cuts (h : M.Step p a q) : S.read p x ≠ S.read q x ↔ Cuts M S x a := by
  constructor
  · intro n
    have e : S.part x = a.1.1 := Classical.byContradiction fun t =>
      n (by show S.on x (p _) = S.on x (q _); rw [h.rest _ t])
    refine ⟨e, ?_⟩
    have n' : S.on x (p (S.part x)) ≠ S.on x (q (S.part x)) := n
    rwa [e, h.start, h.stop] at n'
  · rintro ⟨e, n⟩
    show S.on x (p (S.part x)) ≠ S.on x (q (S.part x))
    rwa [e, h.start, h.stop]

theorem step_hidden (h : M.Step p a q) : S.read q = S.read p ↔ ∀ x, ¬ Cuts M S x a :=
  ⟨fun e x c => (step_cuts h).2 c (by rw [e]), fun c => funext fun x =>
    Classical.byContradiction fun n => c x ((step_cuts h).1 fun e => n e.symm)⟩

theorem shows_of_play (S : Panel J I V) (h : M.Play p w q) : ∃ l, Shows M S p w l q := by
  induction h with
  | stop h => exact ⟨[], .stop h⟩
  | @move p q r a w h s _ ih =>
    obtain ⟨l, k⟩ := ih
    by_cases e : S.read q = S.read p
    · exact ⟨l, .hidden h s e k⟩
    · exact ⟨_, .visible h s e k⟩

theorem shows_unique (h : Shows M S p w l q) : ∀ {l' r}, Shows M S p w l' r → l = l' := by
  induction h with
  | stop _ => intro l' r k; cases k; rfl
  | hidden _ s e _ ih =>
    intro l' r k
    cases k with
    | hidden _ s' _ k => rw [← s.unique s'] at k; exact ih k
    | visible _ s' e' _ => rw [← s.unique s'] at e'; exact (e' e).elim
  | visible _ s e _ ih =>
    intro l' r k
    cases k with
    | hidden _ s' e' _ => rw [← s.unique s'] at e'; exact (e e').elim
    | visible _ s' _ k => rw [← s.unique s'] at k ⊢; rw [ih k]

/-- A list of settings read backwards, from the last one to the setting before the first. -/
def turned : (J → Bool) → List (J → Bool) → List (J → Bool)
  | _, [] => []
  | s, t :: l => turned t l ++ [s]

theorem shows_back (h : Shows M S p w l q) : Shows M S q (back w) (turned (S.read p) l) p := by
  induction h with
  | stop h => exact .stop h
  | @hidden p q r a w l h s e k ih =>
    rw [back_cons, ← e]
    have := ih.append (.hidden k.play.first s.inv e.symm (.stop h))
    rwa [List.append_nil] at this
  | @visible p q r a w l h s e k ih =>
    rw [back_cons]
    exact ih.append (.visible k.play.first s.inv (Ne.symm e) (.stop h))

theorem walk_turned (h : Walk A s l t) : Slide A s (l ++ turned s l) [] := by
  induction h with
  | stop _ => exact .refl _ _
  | @move s t r l j _ f w ih =>
    have ht : A t := by cases w <;> assumption
    have := Slide.cons (s := s) ht f (ih.right [s])
    rw [List.append_assoc] at this
    exact this.trans (.back _ ht f)

/-- Every walk through allowed settings is shown by some play between any two poses that show its
ends. -/
theorem lift_walk (h : Exact M S A) (k : Walk A s l t) : ∀ {p q}, M.Legal p → S.read p = s →
    M.Legal q → S.read q = t → ∃ w, Shows M S p w l q := by
  induction k with
  | stop _ => exact fun lp ep lq eq => h.joined lp lq (ep.trans eq.symm)
  | move _ f k ih =>
    intro p q lp ep lq eq
    obtain ⟨w, o, h1, h2, h3⟩ := h.go lp ep (by cases k <;> assumption) f
    obtain ⟨w', h4⟩ := ih h2 h3 lq eq
    exact ⟨_, h1.append h4⟩

/-- Along a play that never changes `x` no step cuts `x`. -/
theorem no_cuts (h : Shows M S p w l q) : (∀ t, t ∈ l → t x = S.read p x) →
    ∀ a, a ∈ w → ¬ Cuts M S x a := by
  induction h with
  | stop _ => exact fun _ a m => (List.not_mem_nil _ m).elim
  | hidden _ s e _ ih =>
    intro k a m
    cases m with
    | head => exact (step_hidden s).1 e x
    | tail _ m => exact ih (fun t ht => (k t ht).trans (by rw [e])) a m
  | visible _ s _ _ ih =>
    intro k a m
    have e' := k _ (List.mem_cons_self _ _)
    cases m with
    | head => exact fun c => (step_cuts s).2 c e'.symm
    | tail _ m => exact ih (fun t ht => (k t (List.mem_cons_of_mem _ ht)).trans e'.symm) a m

/-- A step that is independent of a play can be made at its end when it can be made at its
start. -/
theorem carry (h : M.Play p w q) : ∀ {p1}, M.Step p a p1 → M.Legal p1 →
    (∀ e, e ∈ w → M.com a.1 e.1) → ∃ q1, M.Step q a q1 ∧ M.Legal q1 := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  induction h with
  | stop _ => intro p1 s l _; exact ⟨_, s, l⟩
  | @move p q r b w lp s k ih =>
    intro p1 s1 l1 c
    have play : M.Play p1 [inv a, b] q := .move l1 s1.inv (.move lp s (.stop k.first))
    have play' := (play.swap (.swap (ind := free M.com) (a := inv a) (b := b) []
      (c b (List.mem_cons_self _ _)))).1
    cases play' with
    | move _ _ play' =>
      cases play' with
      | move l2 s2 play' =>
        cases play' with
        | stop _ =>
          have s3 := s2.inv
          rw [inv_inv] at s3
          exact ih s3 l2 fun e m => c e (List.mem_cons_of_mem _ m)

variable [DecidableEq J]

theorem turn_twice : turn (turn s [x]) [x] = s := by
  funext i
  by_cases e : i = x <;> simp [turn, e]

theorem turn_two (xy : x ≠ y) : turn (turn s [x]) [y] = turn s [x, y] := by
  funext i
  by_cases e : i = x
  · subst e; simp [turn, xy]
  · by_cases f : i = y
    · subst f; simp [turn, e]
    · simp [turn, e, f]

theorem flip_one : Flip x s (turn s [x]) :=
  ⟨by simp [turn], fun i e => by simp [turn, e]⟩

theorem flip_eq (f : Flip x s t) : t = turn s [x] := by
  funext i
  by_cases e : i = x
  · subst e
    have := f.1
    simp only [turn, List.mem_singleton, if_true]
    cases h1 : s i <;> cases h2 : t i <;> simp_all
  · simp only [turn, List.mem_singleton, if_neg e]; exact (f.2 i e).symm

/-- When the switches sit on different parts, a step that cuts `x` turns `x` over and nothing
else. -/
theorem step_turn (one : ∀ i j, S.part i = S.part j → i = j) (h : M.Step p a q)
    (c : Cuts M S x a) : S.read q = turn (S.read p) [x] := by
  refine flip_eq ⟨(step_cuts h).2 c, fun i ne => Classical.byContradiction fun n => ne ?_⟩
  exact one i x (((step_cuts h).1 n).1.trans c.1.symm)

end Plays

/-! ## Walking beside a switch that stays free -/

section Strips

variable {I V E J : Type} [DecidableEq J] {M : Machine I V E} {S : Panel J I V}
variable {A : (J → Bool) → Prop} {p q r p1 q1 : I → V} {a b : Letter I E}
variable {u v w : List (Letter I E)} {l l' m : List (J → Bool)} {s t : J → Bool} {x y j : J}

/-- From `s` along the walk `l` the switch `x` is never changed and can be changed all the time. -/
def Open (A : (J → Bool) → Prop) (x : J) (s : J → Bool) (l : List (J → Bool)) : Prop :=
  ∀ t, t ∈ s :: l → t x = s x ∧ A (turn t [x])

theorem Open.tail (h : Open A x s (t :: l)) : Open A x t l := fun r m =>
  ⟨(h r (List.mem_cons_of_mem _ m)).1.trans (h t (.tail _ (.head _))).1.symm,
    (h r (List.mem_cons_of_mem _ m)).2⟩

theorem flip_side {i : J} (f : Flip i s t) (e : t x = s x) : i ≠ x ∧
    Flip i (turn s [x]) (turn t [x]) := by
  have n : i ≠ x := fun e' => f.1 (by rw [e']; exact e.symm)
  refine ⟨n, ?_, fun k hk => ?_⟩
  · simp only [turn, List.mem_singleton, if_neg n]; exact f.1
  · simp only [turn, List.mem_singleton]; rw [f.2 k hk]

/-- The same walk with the switch `x` turned over. -/
theorem side_walk (h : Walk A s l t) : Open A x s l →
    Walk A (turn s [x]) (l.map fun r => turn r [x]) (turn t [x]) := by
  induction h with
  | stop _ => exact fun o => .stop (o _ (.head _)).2
  | move _ f _ ih =>
    intro o
    exact .move (o _ (.head _)).2 (flip_side f (o _ (.tail _ (.head _))).1).2 (ih o.tail)

/-- Changing `x`, walking beside it and changing it back is of the kind of the walk. -/
theorem side_slide (h : Walk A s l t) : Open A x s l →
    Slide A s (turn s [x] :: (l.map (fun r => turn r [x]) ++ [t])) l := by
  induction h with
  | stop _ => exact fun o => .back [] (o _ (.head _)).2 flip_one
  | @move s t r l i _ f w ih =>
    intro o
    have ht : A t := by cases w <;> assumption
    have k := flip_side f (o _ (.tail _ (.head _))).1
    have h1 := ih o.tail
    have s1 : Slide A s (turn s [x] :: turn t [x] :: (l.map (fun r => turn r [x]) ++ [r]))
        (t :: turn t [x] :: (l.map (fun r => turn r [x]) ++ [r])) :=
      .square _ k.1.symm (o _ (.head _)).2 ht (o _ (.tail _ (.head _))).2 flip_one k.2 f flip_one
    exact s1.trans (.cons ht f h1)

/-- The machine hides a loop: some closed play cannot be shrunk to waiting, although the settings
that it shows can. -/
def Hides (M : Machine I V E) (S : Panel J I V) (A : (J → Bool) → Prop) : Prop :=
  ∃ p w l, Shows M S p w l p ∧ Slide A (S.read p) l [] ∧ ¬ M.Deform p w []

theorem shrinks (n : ¬ Hides M S A) (h : Shows M S p w l p) (k : Slide A (S.read p) l []) :
    M.Deform p w [] := Classical.byContradiction fun d => n ⟨p, w, l, h, k, d⟩

variable [DecidableEq I] [DecidableEq E] [DecidableRel M.com]

/-- **One label.** Let a play that shrinks change the switch `x` exactly twice. Then the second
change undoes the first one, and everything in between unwinds to steps independent of it. -/
theorem one_label (h : Same M.com (a :: (u ++ b :: v)) []) (ca : Cuts M S x a)
    (hu : ∀ e, e ∈ u → ¬ Cuts M S x e) (hv : ∀ e, e ∈ v → ¬ Cuts M S x e) :
    b = inv a ∧ ∀ e, e ∈ unwind M.com u → M.com a.1 e.1 := by
  have J := com_indep M
  have s : Same M.com (u ++ b :: v) [inv a] := by
    have k1 := Same.cancel (com := M.com) (inv a) (u ++ b :: v)
    rw [inv_inv] at k1
    exact k1.symm.trans (.head (inv a) h)
  have m : inv a ∈ u ++ b :: v := by
    have k := (unwind_congr J s).mem (inv a)
    exact mem_unwind J (k.2 (List.mem_cons_self _ _))
  have e : b = inv a := by
    rcases List.mem_append.1 m with m | m
    · exact (hu _ m (cuts_inv.2 ca)).elim
    · cases m with
      | head => rfl
      | tail _ m => exact (hv _ m (cuts_inv.2 ca)).elim
  subst e
  exact ⟨rfl, strip J h (fun e m k => hu e m (cuts_gap k.symm ca))
    fun e m k => hv e m (cuts_gap k.symm ca)⟩

/-- **The strip of a switch.** Let a play show a walk along which the switch `x` stays free. Let
`a` and `b` be steps that change `x` at its two ends. In a machine that hides no loop these are
the same step, and the play unwinds to steps independent of it. -/
theorem strip_label (one : ∀ i j, S.part i = S.part j → i = j) (ex : Exact M S A)
    (n : ¬ Hides M S A) (k : Walk A s l t) (o : Open A x s l) (ep : S.read p = s)
    (h : Shows M S p w l q) (ha : M.Step p a p1) (la : M.Legal p1) (ca : Cuts M S x a)
    (hb : M.Step q b q1) (lb : M.Legal q1) (cb : Cuts M S x b) :
    b = a ∧ ∀ e, e ∈ unwind M.com w → M.com a.1 e.1 := by
  have J := com_indep M
  have eq : S.read q = t := by
    have k1 := h.end_read
    have : ∀ {s l t}, Walk A s l t → t = l.getLastD s := by
      intro s l t k
      induction k with
      | stop _ => rfl
      | move _ _ _ ih => rw [ih, List.getLastD_cons]
    rw [k1, ep]; exact (this k).symm
  have r1 : S.read p1 = turn s [x] := by rw [step_turn one ha ca, ep]
  have r2 : S.read q1 = turn t [x] := by rw [step_turn one hb cb, eq]
  obtain ⟨u, hu⟩ := lift_walk ex (side_walk k o) la r1 lb r2
  have ne1 : S.read p1 ≠ S.read p := fun e => (step_cuts ha).2 ca (by rw [e])
  have ne2 : S.read q ≠ S.read q1 := fun e => (step_cuts hb).2 cb (by rw [e])
  have whole : Shows M S p (a :: (u ++ inv b :: back w))
      (S.read p1 :: (l.map (fun r => turn r [x]) ++ S.read q :: turned (S.read p) l)) p :=
    .visible h.play.first ha ne1 (hu.append (.visible lb hb.inv ne2 (shows_back h)))
  have sl : Slide A (S.read p)
      (S.read p1 :: (l.map (fun r => turn r [x]) ++ S.read q :: turned (S.read p) l)) [] := by
    rw [r1, eq, ep]
    have h1 := (side_slide k o).right (turned s l)
    have h2 := h1.trans (walk_turned k)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2
  have sm := (shrinks n whole sl).same h.play.first
  have cu : ∀ e, e ∈ u → ¬ Cuts M S x e := no_cuts hu (by
    intro r hr
    obtain ⟨r', h1, h2⟩ := List.mem_map.1 hr
    have h3 := (o r' (List.mem_cons_of_mem _ h1)).1
    rw [← h2, r1]
    simp only [turn, List.mem_singleton, if_true]; rw [h3])
  have cw : ∀ e, e ∈ back w → ¬ Cuts M S x e := by
    intro e he c
    refine no_cuts h (fun r hr => ?_) _ (mem_back.1 he) (cuts_inv.2 c)
    rw [ep]; exact (o r (List.mem_cons_of_mem _ hr)).1
  obtain ⟨e1, e2⟩ := one_label sm ca cu cw
  have e3 : b = a := by have := congrArg inv e1; rwa [inv_inv, inv_inv] at this
  subst e3
  refine ⟨rfl, ?_⟩
  -- `w` is of the kind of the unwinding of `u`
  have s1 : Same M.com (b :: (u ++ [inv b])) w := by
    have h1 := sm.append_right w
    have h2 := (back_same (com := M.com) w).append_left (b :: (u ++ [inv b]))
    rw [List.append_nil] at h2
    refine h2.symm.trans ?_
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
  have s2 : Same M.com (b :: (u ++ [inv b])) (unwind M.com u) := by
    have h1 : Same M.com (b :: (u ++ [inv b])) (b :: (unwind M.com u ++ [inv b])) :=
      .head b ((unwind_same J u).append_right _)
    have h2 := (Swap.through (ind := free M.com) (a := b) (unwind M.com u) [inv b]
      (fun e m => e2 e m)).same
    have h3 := (Same.cancel (com := M.com) b []).append_left (unwind M.com u)
    rw [List.append_nil] at h3
    exact h1.trans (h2.trans h3)
  have s3 := unwind_congr J (s1.symm.trans s2)
  rw [Tight.unwind (unwind_tight J u)] at s3
  exact fun e m => e2 e ((s3.mem e).1 m)

end Strips

end DoubleCrossing
