-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Two gates on one bridge. A second reason why a machine hides a loop.

Prepend `CurvatureRule.lean`, `Unwind.lean` and `IdleLoop.lean`, in this order.

The machines are those of `IdleLoop.lean`. Parts sit on any tracks, rules concern one or two parts,
and switches are read off parts. Here different switches sit on different parts. A machine that is
exact for a rule hides a loop (`Hides`) when some closed play cannot be shrunk to waiting although
the settings that it shows can. `idle_loop` gives one cause, a corner with seven of its eight
settings. This file gives another one. The proof compares lists of steps and uses no geometry.

* `root_split`: let `n` rounds of a play be of the kind of steps at places `P` followed by steps at
  places `Q`. Then every smaller number of rounds is of such a kind as well.
* `strip_label`: if no loop is hidden, then along a walk beside a free switch the switch is always
  changed by the same step, and the walk can be played with steps independent of it.
* `square_pose`: if no loop is hidden, two switches that can be changed together at a setting can
  be changed from one pose by independent steps.
* `no_double_crossing`: let an exact machine hide no loop. Let `m` rounds of a closed walk `z` from
  `s` be of the kind of a walk beside the free switch `x` to a setting `t` and a walk beside the free
  switch `y` back to `s`, where both can be changed together at `s` and at `t`. Then every smaller
  number of rounds of `z` is also of the kind of such a pair of walks. Nothing is assumed about
  corners.
* `bridge_hides`, `seven_no_corner`: the rule on seven switches with 38 settings has no corner with
  seven of eight settings, and every exact machine for it hides a loop.

That an exact machine for the rule on seven switches exists is `bars_exist` in
`DoubleCrossingBars.lean`. It is not proved that corners and double crossings are the only causes, or
that seven is the least number of switches. See research/universal/curvature_rule.md.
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

omit [DecidableEq J] in
theorem shrinks (n : ¬ Hides M S A) (h : Shows M S p w l p) (k : Slide A (S.read p) l []) :
    M.Deform p w [] := Classical.byContradiction fun d => n ⟨p, w, l, h, k, d⟩

variable [DecidableEq I] [DecidableEq E] [DecidableRel M.com]

omit [DecidableEq J] in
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

/-! ## No double crossing -/

section Crossing

variable {I V E J : Type} [DecidableEq J] {M : Machine I V E} {S : Panel J I V}
variable {A : (J → Bool) → Prop} {p q r p1 p2 q1 : I → V} {a b : Letter I E}
variable {u v w : List (Letter I E)} {l l' : List (J → Bool)} {s t : J → Bool} {x y : J}

omit [DecidableEq J] in
theorem one_cut (one : ∀ i j, S.part i = S.part j → i = j) (h : Cuts M S x a)
    (k : Cuts M S y a) : x = y := one _ _ (h.1.trans k.1.symm)

/-- **The square.** Where two switches can be changed together, a machine that hides no loop has a
pose at which both can be changed, by independent steps. -/
theorem square_pose (one : ∀ i j, S.part i = S.part j → i = j) (ex : Exact M S A)
    (n : ¬ Hides M S A) (xy : x ≠ y) (h0 : A s) (hx : A (turn s [x])) (hy : A (turn s [y]))
    (hxy : A (turn s [x, y])) : ∃ p a b p1 p2, M.Legal p ∧ S.read p = s ∧
      M.Step p a p1 ∧ M.Legal p1 ∧ Cuts M S x a ∧ M.Step p b p2 ∧ M.Legal p2 ∧ Cuts M S y b ∧
      M.com a.1 b.1 := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  have J := com_indep M
  have f1 : Flip x s (turn s [x]) := flip_one
  have f2 : Flip y (turn s [x]) (turn s [x, y]) := by rw [← turn_two xy]; exact flip_one
  have f3 : Flip x (turn s [y]) (turn s [x, y]) := by
    have e : turn (turn s [y]) [x] = turn s [x, y] := by
      rw [turn_two xy.symm]; funext i; simp [turn, or_comm]
    rw [← e]; exact flip_one
  have f4 : Flip y s (turn s [y]) := flip_one
  obtain ⟨P1, a, Q1, l1, s1, k1, e1, g1⟩ := ex.flips h0 hx f1
  obtain ⟨P2, b, Q2, l2, s2, k2, e2, g2⟩ := ex.flips hx hxy f2
  obtain ⟨P3, a', Q3, l3, s3, k3, e3, g3⟩ := ex.flips hxy hy f3.symm
  obtain ⟨P4, b', Q4, l4, s4, k4, e4, g4⟩ := ex.flips hy h0 f4.symm
  obtain ⟨w1, hw1⟩ := ex.joined k1 l2 (g1.trans e2.symm)
  obtain ⟨w2, hw2⟩ := ex.joined k2 l3 (g2.trans e3.symm)
  obtain ⟨w3, hw3⟩ := ex.joined k3 l4 (g3.trans e4.symm)
  obtain ⟨w4, hw4⟩ := ex.joined k4 l1 (g4.trans e1.symm)
  have d1 : S.read P1 x ≠ S.read Q1 x := by rw [e1, g1]; exact f1.1
  have d2 : S.read P2 y ≠ S.read Q2 y := by rw [e2, g2]; exact f2.1
  have d3 : S.read P3 x ≠ S.read Q3 x := by rw [e3, g3]; exact f3.symm.1
  have d4 : S.read P4 y ≠ S.read Q4 y := by rw [e4, g4]; exact f4.symm.1
  have ca := (step_cuts s1).1 d1
  have cb := (step_cuts s2).1 d2
  have cb' := (step_cuts s4).1 d4
  have whole := Shows.visible l1 s1 (fun e => d1 (by rw [e])) (hw1.append
    (.visible l2 s2 (fun e => d2 (by rw [e])) (hw2.append
      (.visible l3 s3 (fun e => d3 (by rw [e])) (hw3.append
        (.visible l4 s4 (fun e => d4 (by rw [e])) hw4))))))
  have sl : Slide A (S.read P1) (S.read Q1 :: ([] ++ S.read Q2 :: ([] ++ S.read Q3 ::
      ([] ++ [S.read Q4])))) [] := by
    rw [e1, g1, g2, g3, g4]
    exact (Slide.square [turn s [y], s] xy hx hy hxy f1 f2 f4 f3).trans
      ((Slide.cons hy f4 (.back [s] hxy f3)).trans (.back [] hy f4))
  have sm := (shrinks n whole sl).same l1
  have nx : ∀ {p w q}, Shows M S p w [] q → ∀ x e, e ∈ w → ¬ Cuts M S x e := fun h x =>
    no_cuts h fun _ m => (List.not_mem_nil _ m).elim
  have nb : ¬ Cuts M S x b := fun c => xy (one_cut one c cb)
  have nb' : ¬ Cuts M S x b' := fun c => xy (one_cut one c cb')
  have out : ∀ {u v : List (Letter I E)} {b}, (∀ e, e ∈ u → ¬ Cuts M S x e) → ¬ Cuts M S x b →
      (∀ e, e ∈ v → ¬ Cuts M S x e) → ∀ e, e ∈ u ++ b :: v → ¬ Cuts M S x e := by
    intro u v b h1 h2 h3 e m
    rcases List.mem_append.1 m with m | m
    · exact h1 e m
    · cases m with
      | head => exact h2
      | tail _ m => exact h3 e m
  obtain ⟨-, in1⟩ := one_label (u := w1 ++ b :: w2) (b := a') (v := w3 ++ b' :: w4)
    (by simpa only [List.append_assoc, List.cons_append] using sm) ca
    (out (nx hw1 x) nb (nx hw2 x)) (out (nx hw3 x) nb' (nx hw4 x))
  have av : ∀ {p w q}, Shows M S p w [] q → Avoids b.1 w := fun h e m k =>
    nx h y e m (cuts_gap k.symm cb)
  obtain ⟨bU, b1, b2, b3, b4, b5⟩ := turning J (unwind_tight J _)
    (unwind_same J (w1 ++ b :: w2)) (av hw1) (av hw2)
  have cab : M.com a.1 b.1 := in1 b bU
  -- the turning point shows the same setting
  have reg := hw1.inside (c := turn s [x]) (D := fun _ => True) (by
    intro t ht j _
    rw [g1] at ht
    rw [List.mem_singleton.1 ht])
  have reg2 := (swap_within b3 (unwind_within reg.back)).back
  rw [back_back] at reg2
  obtain ⟨m, m1, m2⟩ := reg2.split
  have rm : S.read m = turn s [x] :=
    funext fun j => like_iff.1 (within_legal.1 m1.last).2 j trivial
  obtain ⟨p, t1, lp⟩ := carry (play_of_within m1) s1.inv l1 (fun e h => in1 e (b4 e h))
  obtain ⟨m', t2, lm'⟩ := carry (play_of_within m2).back s2 k2
    (fun e h => b5 (inv e) (mem_back.1 h))
  have lm : M.Legal m := (within_legal.1 m1.last).1
  obtain ⟨p2, t3, lp2⟩ := carry (.move lm t1 (.stop lp)) t2 lm' (fun e h => by
    rw [List.mem_singleton.1 h]; exact J.symm cab)
  have t4 := t1.inv
  rw [inv_inv] at t4
  refine ⟨p, a, b, m, p2, lp, ?_, t4, lm, ca, t3, lp2, cb, cab⟩
  rw [step_turn one t1 (cuts_inv.2 ca), rm, turn_twice]

/-- Along a play of steps that are independent of `a` the switch that `a` changes stays free. -/
theorem open_along (one : ∀ i j, S.part i = S.part j → i = j)
    (sound : ∀ p, M.Legal p → A (S.read p)) (h : Shows M S p w l q) :
    ∀ {p1}, M.Step p a p1 → M.Legal p1 → Cuts M S x a → (∀ e, e ∈ w → M.com a.1 e.1) →
      Open A x (S.read p) l := by
  have here : ∀ {p p1}, M.Step p a p1 → M.Legal p1 → Cuts M S x a →
      A (turn (S.read p) [x]) := fun s l c => by rw [← step_turn one s c]; exact sound _ l
  induction h with
  | stop _ =>
    intro p1 s l c _ t m
    rw [List.mem_singleton.1 m]; exact ⟨rfl, here s l c⟩
  | hidden lp s e k ih =>
    intro p1 s1 l1 c i
    obtain ⟨q1, s2, l2⟩ := carry (.move lp s (.stop k.play.first)) s1 l1 (fun _ m => by
      rw [List.mem_singleton.1 m]; exact i _ (List.mem_cons_self _ _))
    rw [← e]; exact ih s2 l2 c fun e m => i e (List.mem_cons_of_mem _ m)
  | @visible p q r b w l lp s _ k ih =>
    intro p1 s1 l1 c i
    have ib := i b (List.mem_cons_self _ _)
    obtain ⟨q1, s2, l2⟩ := carry (.move lp s (.stop k.play.first)) s1 l1 (fun _ m => by
      rw [List.mem_singleton.1 m]; exact ib)
    have h1 := ih s2 l2 c fun e m => i e (List.mem_cons_of_mem _ m)
    have h2 : S.read q x = S.read p x := by
      show S.on x (q (S.part x)) = S.on x (p (S.part x))
      rw [s.rest _ (by rw [c.1]; exact ib.1)]
    intro t m
    cases m with
    | head => exact ⟨rfl, here s1 l1 c⟩
    | tail _ m => exact ⟨(h1 t m).1.trans h2, (h1 t m).2⟩

/-- **Reading a deformation.** Two plays of one kind show walks of one kind. -/
theorem deform_slide (one : ∀ i j, S.part i = S.part j → i = j)
    (sound : ∀ p, M.Legal p → A (S.read p)) (h : M.Deform p u v) : ∀ {l l' q r},
    Shows M S p u l q → Shows M S p v l' r → Slide A (S.read p) l l' := by
  have vis : ∀ {p q a}, M.Step p a q → S.read q ≠ S.read p →
      ∃ j, Cuts M S j a ∧ Flip j (S.read p) (S.read q) := by
    intro p q a s n
    have : ∃ j, Cuts M S j a := Classical.byContradiction fun t =>
      n ((step_hidden s).2 fun j c => t ⟨j, c⟩)
    obtain ⟨j, c⟩ := this
    exact ⟨j, c, by rw [step_turn one s c]; exact flip_one⟩
  induction h with
  | refl _ _ => intro l l' q r h k; rw [shows_unique h k]; exact .refl _ _
  | symm _ ih => intro l l' q r h k; exact (ih k h).symm
  | trans d _ ih1 ih2 =>
    intro l l' q r h k
    obtain ⟨m, hm⟩ := shows_of_play S ((d.play q).1 h.play)
    exact (ih1 h hm).trans (ih2 hm k)
  | cons lq s _ ih =>
    intro l l' o r h k
    cases h with
    | hidden _ s1 e1 h =>
      cases k with
      | hidden _ s2 e2 k =>
        rw [← s.unique s1] at h e1
        rw [← s.unique s2] at k
        rw [← e1]; exact ih h k
      | visible _ s2 e2 k => rw [← s1.unique s2] at e2; exact (e2 e1).elim
    | visible _ s1 e1 h =>
      cases k with
      | hidden _ s2 e2 k => rw [← s1.unique s2] at e2; exact (e1 e2).elim
      | visible _ s2 e2 k =>
        rw [← s.unique s1] at h e1 ⊢
        rw [← s.unique s2] at k ⊢
        obtain ⟨j, _, f⟩ := vis s e1
        exact .cons (sound _ lq) f (ih h k)
  | @back p q a w lq s =>
    intro l l' o r h k
    cases h with
    | hidden _ s1 e1 h =>
      rw [← s.unique s1] at h e1
      cases h with
      | hidden _ s2 e2 h =>
        rw [← s.inv.unique s2] at h; rw [shows_unique h k]; exact .refl _ _
      | visible _ s2 e2 h => rw [← s.inv.unique s2] at e2; exact (e2 e1.symm).elim
    | visible _ s1 e1 h =>
      rw [← s.unique s1] at h e1 ⊢
      cases h with
      | hidden _ s2 e2 h => rw [← s.inv.unique s2] at e2; exact (e1 e2.symm).elim
      | visible _ s2 e2 h =>
        rw [← s.inv.unique s2] at h ⊢
        rw [shows_unique h k]
        obtain ⟨j, _, f⟩ := vis s e1
        exact .back _ (sound _ lq) f
  | @square p q r o a b w n lq lr lo s1 s2 s3 s4 =>
    intro l l' o' r' h k
    have split : ∀ {p a q w l r}, M.Step p a q → Shows M S p (a :: w) l r →
        (S.read q = S.read p ∧ Shows M S q w l r) ∨
        (S.read q ≠ S.read p ∧ ∃ m, l = S.read q :: m ∧ Shows M S q w m r) := by
      intro p a q w l r s h
      cases h with
      | hidden _ s' e h => rw [← s.unique s'] at h e; exact Or.inl ⟨e, h⟩
      | visible _ s' e h =>
        rw [← s.unique s'] at h e ⊢; exact Or.inr ⟨e, _, rfl, h⟩
    rcases split s1 h with ⟨e1, h⟩ | ⟨e1, m1, c1, h⟩
    · have e4 := (step_hidden s4).2 ((step_hidden s1).1 e1)
      rcases split s2 h with ⟨e2, h⟩ | ⟨e2, m2, c2, h⟩
      · have e3 := (step_hidden s3).2 ((step_hidden s2).1 e2)
        rcases split s3 k with ⟨_, k⟩ | ⟨e, _⟩
        · rcases split s4 k with ⟨_, k⟩ | ⟨e, _⟩
          · rw [shows_unique h k]; exact .refl _ _
          · exact (e e4).elim
        · exact (e e3).elim
      · rcases split s3 k with ⟨e, k⟩ | ⟨_, m3, c3, k⟩
        · exact (e2 ((step_hidden s2).2 ((step_hidden s3).1 e))).elim
        · rcases split s4 k with ⟨_, k⟩ | ⟨e, _⟩
          · rw [c2, c3, shows_unique h k, e4]; exact .refl _ _
          · exact (e e4).elim
    · have e4 : S.read r ≠ S.read o := fun e => e1 ((step_hidden s1).2 ((step_hidden s4).1 e))
      rcases split s2 h with ⟨e2, h⟩ | ⟨e2, m2, c2, h⟩
      · have e3 := (step_hidden s3).2 ((step_hidden s2).1 e2)
        rcases split s3 k with ⟨_, k⟩ | ⟨e, _⟩
        · rcases split s4 k with ⟨e, _⟩ | ⟨_, m4, c4, k⟩
          · exact (e4 e).elim
          · rw [c1, c4, shows_unique h k, e2]; exact .refl _ _
        · exact (e e3).elim
      · have e3 : S.read o ≠ S.read p := fun e => e2 ((step_hidden s2).2 ((step_hidden s3).1 e))
        rcases split s3 k with ⟨e, _⟩ | ⟨_, m3, c3, k⟩
        · exact (e3 e).elim
        · rcases split s4 k with ⟨e, _⟩ | ⟨_, m4, c4, k⟩
          · exact (e4 e).elim
          · obtain ⟨i, g1, f1⟩ := vis s1 e1
            obtain ⟨j, g2, f2⟩ := vis s2 e2
            obtain ⟨j', g3, f3⟩ := vis s3 e3
            obtain ⟨i', g4, f4⟩ := vis s4 e4
            have ei := one_cut one g4 g1
            have ej := one_cut one g3 g2
            subst ei
            subst ej
            rw [c1, c2, c3, c4, shows_unique h k]
            exact .square _ (fun e => n (by rw [← g4.1, ← g3.1, e])) (sound _ lq) (sound _ lo)
              (sound _ lr) f1 f2 f3 f4

/-- `n` rounds of a closed walk. -/
def lap {β : Type} : Nat → List β → List β
  | 0, _ => []
  | n + 1, l => l ++ lap n l

omit [DecidableEq J] in
theorem lap_shows (h : Shows M S p w l p) : ∀ n, Shows M S p (again n w) (lap n l) p
  | 0 => .stop h.play.first
  | n + 1 => h.append (lap_shows h n)

/-- **No double crossing.** Let a machine with rules on one or two parts be exact for a rule and hide
no loop. Let the switches `x` and `y` be changeable together at the settings `s` and `t`. Let `h` be
a walk from `s` to `t` beside `x`, and let `k` be a walk from `t` back to `s` beside `y`. If `h`
followed by `k` is of the kind of `m` rounds of a closed walk `z`, then every smaller number `i` of
rounds of `z` is also of the kind of such a pair of walks, with a turning point `r` at which both
switches can be changed together. -/
theorem no_double_crossing (one : ∀ i j, S.part i = S.part j → i = j) (ex : Exact M S A)
    (n : ¬ Hides M S A) (xy : x ≠ y)
    (sx : A (turn s [x])) (sy : A (turn s [y])) (sxy : A (turn s [x, y]))
    (tx : A (turn t [x])) (ty : A (turn t [y])) (txy : A (turn t [x, y]))
    {h k z : List (J → Bool)} (wh : Walk A s h t) (oh : Open A x s h) (wk : Walk A t k s)
    (ok : Open A y t k) (wz : Walk A s z s) {m i : Nat} (le : i ≤ m)
    (e : Slide A s (lap m z) (h ++ k)) :
    ∃ r h' k', Walk A s h' r ∧ Open A x s h' ∧ Walk A r k' s ∧ Open A y r k' ∧
      A (turn r [x, y]) ∧ Slide A s (lap i z) (h' ++ k') := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  have J := com_indep M
  have sound : ∀ p, M.Legal p → A (S.read p) := fun _ l => ex.sound l
  have As : A s := by cases wh <;> assumption
  have At : A t := by cases wk <;> assumption
  obtain ⟨p, a, b, pa, pb, lp, ep, ta, la, ca, tb, lb, cb, cab⟩ :=
    square_pose one ex n xy As sx sy sxy
  obtain ⟨q, a', b', qa, qb, lq, eq, ta', la', ca', tb', lb', cb', _⟩ :=
    square_pose one ex n xy At tx ty txy
  obtain ⟨gh, hh⟩ := lift_walk ex wh lp ep lq eq
  obtain ⟨gk, hk⟩ := lift_walk ex wk lq eq lp ep
  obtain ⟨gz, hz⟩ := lift_walk ex wz lp ep lp ep
  obtain ⟨e1, i1⟩ := strip_label one ex n wh oh ep hh ta la ca ta' la' ca'
  obtain ⟨e2, i2⟩ := strip_label one ex n wk ok eq hk tb' lb' cb' tb lb cb
  subst e1
  subst e2
  have both := hh.append hk
  have whole := (lap_shows hz m).append (shows_back both)
  have sl : Slide A (S.read p) (lap m z ++ turned (S.read p) (h ++ k)) [] := by
    have e' : Slide A (S.read p) (lap m z) (h ++ k) := by rw [ep]; exact e
    exact (e'.right _).trans (walk_turned (both.walk one sound))
  have sm := (shrinks n whole sl).same lp
  have s1 : Same M.com (again m gz) (unwind M.com gh ++ unwind M.com gk) := by
    have h1 := sm.append_right (gh ++ gk)
    have h2 := (back_same (com := M.com) (gh ++ gk)).append_left (again m gz)
    rw [List.append_nil] at h2
    rw [List.append_assoc] at h1
    have h3 := h2.symm.trans h1
    rw [List.nil_append] at h3
    exact h3.trans (((unwind_same J gh).append_right gk).trans
      ((unwind_same J gk).append_left (unwind M.com gh)))
  obtain ⟨s', t', sw, hs, ht⟩ := root_split J (P := fun g => M.com a'.1 g)
    (Q := fun g => M.com b.1 g) le s1 i1 i2
  have lz := lap_shows hz i
  obtain ⟨u1, u2⟩ := lz.play.unwind
  obtain ⟨v1, v2⟩ := u1.swap sw
  obtain ⟨o, k1, k2⟩ := v1.split
  obtain ⟨h', sh⟩ := shows_of_play S k1
  obtain ⟨k', sk⟩ := shows_of_play S k2
  obtain ⟨oa, oa1, oa2⟩ := carry k1 ta la hs
  obtain ⟨ob, ob1, ob2⟩ := carry k2.back tb lb (fun e m => ht (inv e) (mem_back.1 m))
  obtain ⟨oc, oc1, oc2⟩ := carry (.move k1.last oa1 (.stop oa2)) ob1 ob2 (fun e m => by
    rw [List.mem_singleton.1 m]; exact J.symm cab)
  refine ⟨S.read o, h', k', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ep]; exact sh.walk one sound
  · rw [← ep]; exact open_along one sound sh ta la ca hs
  · have := sk.walk one sound; rwa [ep] at this
  · exact open_along one sound sk ob1 ob2 cb ht
  · rw [← turn_two xy, ← step_turn one oa1 ca, ← step_turn one oc1 cb]; exact sound _ oc2
  · rw [← ep]; exact deform_slide one sound (u2.trans v2).deform lz (sh.append sk)

end Crossing

/-! ## Two gates on one bridge

The rule on seven switches of `CurvatureRule.lean`. Settings are written as numbers below 128, and
the switch `i` is the bit `2 ^ i`. Switches 0 to 4 give the place of a token, switches 5 and 6 are
two gates. -/

section Bridge

/-- The number of a setting. -/
def code (s : Fin 7 → Bool) : Nat :=
  (s 0).toNat + 2 * (s 1).toNat + 4 * (s 2).toNat + 8 * (s 3).toNat + 16 * (s 4).toNat +
    32 * (s 5).toNat + 64 * (s 6).toNat

/-- The setting with a given number. -/
def place (n : Nat) : Fin 7 → Bool := fun i => n.testBit i.val

/-- The rule with 38 allowed settings. -/
def Seven (s : Fin 7 → Bool) : Prop := CurvatureRule.on (code s) = true

theorem code_lt (s : Fin 7 → Bool) : code s < 128 := by
  unfold code
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have h0 := h (s 0)
  have h1 := h (s 1)
  have h2 := h (s 2)
  have h3 := h (s 3)
  have h4 := h (s 4)
  have h5 := h (s 5)
  have h6 := h (s 6)
  omega

theorem code_turn (s : Fin 7 → Bool) (i : Fin 7) : code (turn s [i]) = code s ^^^ 2 ^ i.val := by
  unfold code
  match i with
  | 0 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 1 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 2 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 3 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 4 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 5 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide
  | 6 => simp [turn]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
         generalize s 3 = d; generalize s 4 = e; generalize s 5 = f; generalize s 6 = g
         revert a b c d e f g; decide

/-- How often a change of setting crosses the bridge from place 5 to place 1. -/
def over (a b : Nat) : Int :=
  if a % 32 = 5 ∧ b % 32 = 1 then 1 else if a % 32 = 1 ∧ b % 32 = 5 then -1 else 0

/-- The number of crossings of the bridge in a walk, counted with direction. -/
def winds : (Fin 7 → Bool) → List (Fin 7 → Bool) → Int
  | _, [] => 0
  | s, t :: l => over (code s) (code t) + winds t l

def squareOk (v i j : Nat) : Bool :=
  i == j || !(CurvatureRule.on v && CurvatureRule.on (v ^^^ 2 ^ i) && CurvatureRule.on (v ^^^ 2 ^ j)
    && CurvatureRule.on (v ^^^ 2 ^ i ^^^ 2 ^ j)) ||
    over v (v ^^^ 2 ^ i) + over (v ^^^ 2 ^ i) (v ^^^ 2 ^ i ^^^ 2 ^ j) ==
      over v (v ^^^ 2 ^ j) + over (v ^^^ 2 ^ j) (v ^^^ 2 ^ i ^^^ 2 ^ j)

theorem squares_ok : ((List.range 128).all fun v => (List.range 7).all fun i =>
    (List.range 7).all fun j => squareOk v i j) = true := by decide

theorem over_back (a b : Nat) : over a b + over b a = 0 := by
  unfold over
  split <;> split <;> first | omega | (split <;> omega) | (split <;> split <;> omega)

theorem code_flip {s t : Fin 7 → Bool} {i : Fin 7} (f : Flip i s t) :
    code t = code s ^^^ 2 ^ i.val := by rw [flip_eq f, code_turn]

theorem square_over {s t u r : Fin 7 → Bool} {i j : Fin 7} (n : i ≠ j) (hs : Seven s)
    (ht : Seven t) (hu : Seven u) (hr : Seven r) (f1 : Flip i s t) (f2 : Flip j t r)
    (f3 : Flip j s u) (f4 : Flip i u r) :
    over (code s) (code t) + over (code t) (code r) =
      over (code s) (code u) + over (code u) (code r) := by
  have c1 := code_flip f1
  have c2 := code_flip f2
  have c3 := code_flip f3
  have c4 := code_flip f4
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 squares_ok (code s)
    (List.mem_range.2 (code_lt s))) i.val (List.mem_range.2 i.isLt)) j.val
    (List.mem_range.2 j.isLt)
  have n' : (i.val == j.val) = false := by
    rw [beq_eq_false_iff_ne]; exact fun e => n (Fin.ext e)
  unfold Seven at hs ht hu hr
  rw [c1] at ht
  rw [c3] at hu
  rw [c2, c1] at hr
  simp only [squareOk, n', hs, ht, hu, hr, Bool.and_self, Bool.not_true, Bool.false_or,
    beq_iff_eq] at h
  have c5 : code r = code s ^^^ 2 ^ i.val ^^^ 2 ^ j.val := by rw [c2, c1]
  rw [c5, c1, c3]; exact h

/-- The number of crossings does not change when a walk is deformed. -/
theorem winds_slide {s : Fin 7 → Bool} {l m : List (Fin 7 → Bool)} (h : Slide Seven s l m) :
    Seven s → winds s l = winds s m := by
  induction h with
  | refl _ _ => exact fun _ => rfl
  | symm _ ih => exact fun a => (ih a).symm
  | trans _ _ h k => exact fun a => (h a).trans (k a)
  | cons ht _ _ ih => intro _; simp only [winds, ih ht]
  | @back s t _ l _ _ =>
    intro _
    have := over_back (code s) (code t)
    simp only [winds]; omega
  | square _ n ht hu hr f1 f2 f3 f4 =>
    intro a
    have := square_over n a ht hu hr f1 f2 f3 f4
    simp only [winds]; omega

theorem winds_append {s t : Fin 7 → Bool} {l m : List (Fin 7 → Bool)} (h : Walk Seven s l t) :
    winds s (l ++ m) = winds s l + winds t m := by
  induction h with
  | stop _ => simp [winds]
  | @move s t r l _ _ _ _ ih =>
    show over (code s) (code t) + winds t (l ++ m) = over (code s) (code t) + winds t l + winds r m
    rw [ih, Int.add_assoc]

theorem walk_last {A : (Fin 7 → Bool) → Prop} {s t : Fin 7 → Bool} {l : List (Fin 7 → Bool)}
    (h : Walk A s l t) : t ∈ s :: l := by
  induction h with
  | stop _ => exact .head _
  | move _ _ _ ih => exact .tail _ ih

/-- On which side of the bridge a place beside gate 5, or beside gate 6, lies. -/
def side (g : Nat) (v : Nat) : Int :=
  if (if g = 5 then [1, 9, 11, 10, 26, 24] else [1, 9, 11, 10, 14, 6]).contains (v % 32) then 1
  else 0

def stripOk (g v i : Nat) : Bool :=
  i == g || !(CurvatureRule.on v && v / 2 ^ g % 2 == 0 && CurvatureRule.on (v ^^^ 2 ^ g) &&
    CurvatureRule.on (v ^^^ 2 ^ i) && CurvatureRule.on (v ^^^ 2 ^ i ^^^ 2 ^ g)) ||
    over v (v ^^^ 2 ^ i) == side g (v ^^^ 2 ^ i) - side g v

theorem strips_ok : ([5, 6].all fun g => (List.range 128).all fun v => (List.range 7).all fun i =>
    stripOk g v i) = true := by decide

theorem gate_bit (s : Fin 7 → Bool) (g : Fin 7) (hg : g = 5 ∨ g = 6) (h : s g = false) :
    code s / 2 ^ g.val % 2 = 0 := by
  have b : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have h0 := b (s 0)
  have h1 := b (s 1)
  have h2 := b (s 2)
  have h3 := b (s 3)
  have h4 := b (s 4)
  have h5 := b (s 5)
  rcases hg with e | e <;> subst e
  · show code s / 32 % 2 = 0
    unfold code; rw [h]; simp only [Bool.toNat_false]; omega
  · show code s / 64 % 2 = 0
    unfold code; rw [h]; simp only [Bool.toNat_false]; omega

/-- Beside an open gate the number of crossings depends on the ends of the walk alone. -/
theorem winds_open {g : Fin 7} (hg : g = 5 ∨ g = 6) {s t : Fin 7 → Bool}
    {l : List (Fin 7 → Bool)} (h : Walk Seven s l t) : Open Seven g s l → s g = false →
    winds s l = side g.val (code t) - side g.val (code s) := by
  induction h with
  | stop _ => intro _ _; simp only [winds]; omega
  | @move s t r l i hs f w ih =>
    intro o e
    have ot := o t (.tail _ (.head _))
    have ht : Seven t := by cases w <;> assumption
    have ih' := ih o.tail (ot.1.trans e)
    have k := flip_side f ot.1
    have mem : g.val ∈ [5, 6] := by rcases hg with e | e <;> subst e <;> decide
    have c := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 strips_ok g.val mem)
      (code s) (List.mem_range.2 (code_lt s))) i.val (List.mem_range.2 i.isLt)
    have n' : (i.val == g.val) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => k.1 (Fin.ext e)
    have a1 := (o s (.head _)).2
    have a2 := ot.2
    have g0 : (code s / 2 ^ g.val % 2 == 0) = true := by rw [gate_bit s g hg e]; rfl
    unfold Seven at hs ht a1 a2
    rw [code_turn] at a1 a2
    have cf := code_flip f
    rw [cf] at ht a2
    simp only [stripOk, n', hs, ht, a1, a2, g0, Bool.and_self, Bool.not_true, Bool.false_or,
      beq_iff_eq] at c
    rw [← cf] at c
    simp only [winds, ih']; omega

theorem both_ok : ((List.range 128).all fun v => !(CurvatureRule.on v && v / 32 == 0 &&
    CurvatureRule.on (v ^^^ 2 ^ 5 ^^^ 2 ^ 6)) || v == 6 || v == 24) = true := by decide

/-- Both gates can be open at two places only. -/
theorem both_open {r : Fin 7 → Bool} (h : Seven r) (h5 : r 5 = false) (h6 : r 6 = false)
    (k : Seven (turn r [5, 6])) : code r = 6 ∨ code r = 24 := by
  have c := List.all_eq_true.1 both_ok (code r) (List.mem_range.2 (code_lt r))
  rw [← turn_two (by decide)] at k
  unfold Seven at h k
  rw [code_turn, code_turn] at k
  have g0 : (code r / 32 == 0) = true := by
    have a := gate_bit r 5 (Or.inl rfl) h5
    have b := gate_bit r 6 (Or.inr rfl) h6
    have c := code_lt r
    have a' : code r / 32 % 2 = 0 := a
    have b' : code r / 64 % 2 = 0 := b
    rw [beq_iff_eq]; omega
  have k' : CurvatureRule.on (code r ^^^ 2 ^ 5 ^^^ 2 ^ 6) = true := k
  simp only [h, k', g0, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at c
  exact c

/-! ### The walks -/

theorem code_place {v : Nat} (h : v < 128) : code (place v) = v := by
  have : ∀ v : Fin 128, code (place v.val) = v.val := by decide
  exact this ⟨v, h⟩

theorem place_turn {v : Nat} (i : Fin 7) : place (v ^^^ 2 ^ i.val) = turn (place v) [i] := by
  funext j
  simp only [place, turn, List.mem_singleton, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : j = i
  · subst e; simp
  · have : ¬ i.val = j.val := fun h => e (Fin.ext h.symm)
    simp [e, this]

/-- The settings on a walk from `v`, given by the switches that are changed. -/
def trail : Nat → List (Fin 7) → List (Fin 7 → Bool)
  | _, [] => []
  | v, i :: l => place (v ^^^ 2 ^ i.val) :: trail (v ^^^ 2 ^ i.val) l

def halt : Nat → List (Fin 7) → Nat
  | v, [] => v
  | v, i :: l => halt (v ^^^ 2 ^ i.val) l

def goes : Nat → List (Fin 7) → Bool
  | v, [] => CurvatureRule.on v && decide (v < 128)
  | v, i :: l => CurvatureRule.on v && decide (v < 128) && goes (v ^^^ 2 ^ i.val) l

theorem seven_place {v : Nat} (h : (CurvatureRule.on v && decide (v < 128)) = true) :
    Seven (place v) := by
  rw [Bool.and_eq_true] at h
  unfold Seven; rw [code_place (of_decide_eq_true h.2)]; exact h.1

theorem walk_trail : ∀ (l : List (Fin 7)) (v : Nat), goes v l = true →
    Walk Seven (place v) (trail v l) (place (halt v l))
  | [], _, h => .stop (seven_place h)
  | i :: l, v, h => by
    simp only [goes, Bool.and_eq_true] at h
    refine .move (j := i) (seven_place (by simp only [Bool.and_eq_true]; exact h.1)) ?_
      (walk_trail l _ h.2)
    rw [place_turn]; exact flip_one

def opens (g : Fin 7) : Nat → List (Fin 7) → Bool
  | v, [] => !v.testBit g.val && CurvatureRule.on (v ^^^ 2 ^ g.val) && decide (v < 128)
  | v, i :: l => !v.testBit g.val && CurvatureRule.on (v ^^^ 2 ^ g.val) && decide (v < 128) &&
      opens g (v ^^^ 2 ^ i.val) l

theorem open_trail (g : Fin 7) : ∀ (l : List (Fin 7)) (v : Nat), opens g v l = true →
    ∀ t, t ∈ place v :: trail v l → t g = false ∧ Seven (turn t [g]) := by
  have here : ∀ v, (!v.testBit g.val && CurvatureRule.on (v ^^^ 2 ^ g.val) &&
      decide (v < 128)) = true → place v g = false ∧ Seven (turn (place v) [g]) := by
    intro v h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1, ?_⟩
    unfold Seven; rw [code_turn, code_place (of_decide_eq_true h.2)]; exact h.1.2
  intro l
  induction l with
  | nil => intro v h t m; rw [List.mem_singleton.1 m]; exact here v h
  | cons i l ih =>
    intro v h t m
    simp only [opens, Bool.and_eq_true] at h
    cases m with
    | head => exact here v (by simp only [Bool.and_eq_true]; exact h.1)
    | tail _ m => exact ih _ h.2 t m

theorem open_of {g : Fin 7} {l : List (Fin 7)} {v : Nat} (h : opens g v l = true) :
    Open Seven g (place v) (trail v l) := fun t m =>
  ⟨(open_trail g l v h t m).1.trans (open_trail g l v h _ (.head _)).1.symm,
    (open_trail g l v h t m).2⟩

theorem flip_at (v : Nat) (i : Fin 7) : Flip i (place v) (place (v ^^^ 2 ^ i.val)) := by
  rw [place_turn]; exact flip_one

/-- Once around the loop from the place 6, over the bridge. -/
def round : List (Fin 7) := [4, 1, 0, 4, 2, 3, 1, 0, 2, 3]
/-- From the place 6 to the place 24 beside gate 5, over the bridge. -/
def out : List (Fin 7) := [4, 1, 0, 4, 2, 3, 1, 0, 4, 1]
/-- From the place 24 back to the place 6 beside gate 6, over the bridge. -/
def home' : List (Fin 7) := [2, 3, 0, 4, 2, 3, 1, 0, 2, 3]

/-- Two rounds are of the kind of the way out and the way home. -/
theorem two_rounds : Slide Seven (place 6) (lap 2 (trail 6 round)) (trail 6 out ++ trail 24 home') := by
  have ok : ∀ v, (CurvatureRule.on v && decide (v < 128)) = true → Seven (place v) :=
    fun _ => seven_place
  have start : Walk Seven (place 6) (trail 6 [4, 1, 0, 4, 2, 3, 1, 0]) (place 10) :=
    walk_trail _ 6 (by decide)
  have rest : ∀ R : List (Fin 7 → Bool),
      Slide Seven (place 10) (place 14 :: place 6 :: place 22 :: place 20 :: R)
        (place 26 :: place 24 :: place 28 :: place 20 :: R) := by
    intro R
    have a6 := ok 6 (by decide)
    have a14 := ok 14 (by decide)
    have a20 := ok 20 (by decide)
    have a22 := ok 22 (by decide)
    have a24 := ok 24 (by decide)
    have a26 := ok 26 (by decide)
    have a28 := ok 28 (by decide)
    have a30 := ok 30 (by decide)
    have s1 : Slide Seven (place 10) (place 14 :: place 6 :: place 22 :: place 20 :: R)
        (place 14 :: place 30 :: place 22 :: place 20 :: R) :=
      .cons a14 (flip_at 10 2) (.square _ (i := 3) (j := 4) (by decide) a6 a30 a22
        (flip_at 14 3) (flip_at 6 4) (flip_at 14 4) (flip_at 30 3))
    have s2 : Slide Seven (place 10) (place 14 :: place 30 :: place 22 :: place 20 :: R)
        (place 26 :: place 30 :: place 22 :: place 20 :: R) :=
      .square _ (i := 2) (j := 4) (by decide) a14 a26 a30
        (flip_at 10 2) (flip_at 14 4) (flip_at 10 4) (flip_at 26 2)
    have s3 : Slide Seven (place 10) (place 26 :: place 30 :: place 22 :: place 20 :: R)
        (place 26 :: place 30 :: place 28 :: place 20 :: R) :=
      .cons a26 (flip_at 10 4) (.cons a30 (flip_at 26 2) (.square _ (i := 3) (j := 1) (by decide)
        a22 a28 a20 (flip_at 30 3) (flip_at 22 1) (flip_at 30 1) (flip_at 28 3)))
    have s4 : Slide Seven (place 10) (place 26 :: place 30 :: place 28 :: place 20 :: R)
        (place 26 :: place 24 :: place 28 :: place 20 :: R) :=
      .cons a26 (flip_at 10 4) (.square _ (i := 2) (j := 1) (by decide) a30 a24 a28
        (flip_at 26 2) (flip_at 30 1) (flip_at 26 1) (flip_at 24 2))
    exact s1.trans (s2.trans (s3.trans s4))
  exact Slide.left start (rest (trail 20 [0, 4, 2, 3, 1, 0, 2, 3]))

/-- **Two gates on one bridge.** Every machine with rules on one or two parts that is exact for this
rule on seven switches hides a loop. -/
theorem bridge_hides {I V E : Type} {M : Machine I V E} {S : Panel (Fin 7) I V}
    (one : ∀ i j, S.part i = S.part j → i = j) (ex : Exact M S Seven) : Hides M S Seven := by
  refine Classical.byContradiction fun n => ?_
  have at6 : Seven (turn (place 6) [5]) ∧ Seven (turn (place 6) [6]) ∧
      Seven (turn (place 6) [5, 6]) := by
    rw [← turn_two (by decide)]
    unfold Seven
    rw [code_turn, code_turn, code_turn, code_turn, code_place (by decide)]
    exact ⟨by decide, by decide, by decide⟩
  have at24 : Seven (turn (place 24) [5]) ∧ Seven (turn (place 24) [6]) ∧
      Seven (turn (place 24) [5, 6]) := by
    rw [← turn_two (by decide)]
    unfold Seven
    rw [code_turn, code_turn, code_turn, code_turn, code_place (by decide)]
    exact ⟨by decide, by decide, by decide⟩
  obtain ⟨r, h', k', wh, oh, wk, ok, both, sl⟩ := no_double_crossing one ex n (x := 5) (y := 6)
    (s := place 6) (t := place 24) (by decide) at6.1 at6.2.1 at6.2.2 at24.1 at24.2.1 at24.2.2
    (h := trail 6 out) (k := trail 24 home') (z := trail 6 round)
    (walk_trail out 6 (by decide)) (open_of (by decide)) (walk_trail home' 24 (by decide))
    (open_of (by decide)) (walk_trail round 6 (by decide)) (m := 2) (i := 1) (by decide) two_rounds
  have w0 : winds (place 6) (lap 1 (trail 6 round)) = 1 := by decide
  have hr5 : r 5 = false := (oh r (walk_last wh)).1.trans (by decide)
  have hr6 : r 6 = false := (ok _ (walk_last wk)).1.symm.trans (by decide)
  have hr : Seven r := by cases wk <;> assumption
  have w1 := winds_slide sl (seven_place (by decide))
  rw [winds_append wh, winds_open (Or.inl rfl) wh oh (by decide),
    winds_open (Or.inr rfl) wk ok hr6, w0, code_place (by decide)] at w1
  rcases both_open hr hr5 hr6 both with e | e <;> rw [e] at w1 <;> revert w1 <;> decide

/-! ### The rule has no corner with seven of eight settings -/

def cornerFree (v i j k : Nat) : Bool :=
  CurvatureRule.on v || !(CurvatureRule.on (v ^^^ 2 ^ i) && CurvatureRule.on (v ^^^ 2 ^ j) &&
    CurvatureRule.on (v ^^^ 2 ^ k) && CurvatureRule.on (v ^^^ 2 ^ i ^^^ 2 ^ j) &&
    CurvatureRule.on (v ^^^ 2 ^ j ^^^ 2 ^ k) && CurvatureRule.on (v ^^^ 2 ^ i ^^^ 2 ^ k) &&
    CurvatureRule.on (v ^^^ 2 ^ i ^^^ 2 ^ j ^^^ 2 ^ k))

theorem corners_free : ((List.range 128).all fun v => (List.range 7).all fun i =>
    (List.range i).all fun j => (List.range j).all fun k => cornerFree v i j k) = true := by decide

theorem corner_swap {J : Type} {A : (J → Bool) → Prop} {c : J → Bool} {x y z : J}
    (h : Corner A c x y z) : Corner A c y x z :=
  ⟨h.xy.symm, h.zx.symm, h.yz.symm, fun s k => h.seven s fun j a b => k j b a⟩

theorem corner_turn {J : Type} {A : (J → Bool) → Prop} {c : J → Bool} {x y z : J}
    (h : Corner A c x y z) : Corner A c y z x :=
  ⟨h.yz, h.zx, h.xy, fun s k => h.seven s fun j a b d => k j b d a⟩

theorem no_corner_sorted {c : Fin 7 → Bool} {x y z : Fin 7} (xy : y < x) (yz : z < y) :
    ¬ Corner Seven c x y z := by
  intro h
  have ne := h.xy
  have nf := h.yz
  have ng := h.zx
  have a1 : Seven (turn c [x]) := h.allowed (j := x) (by simp) (by simp)
  have a2 : Seven (turn c [y]) := h.allowed (j := y) (by simp) (by simp)
  have a3 : Seven (turn c [z]) := h.allowed (j := z) (by simp) (by simp)
  have a4 : Seven (turn (turn c [x]) [y]) := by
    rw [turn_two ne]; exact h.allowed (j := x) (by simp) (by simp)
  have a5 : Seven (turn (turn c [y]) [z]) := by
    rw [turn_two nf]; exact h.allowed (j := y) (by simp) (by simp)
  have a6 : Seven (turn (turn c [x]) [z]) := by
    rw [turn_two ng.symm]; exact h.allowed (j := x) (by simp) (by simp)
  have a7 : Seven (turn (turn (turn c [x]) [y]) [z]) := by
    have e : turn (turn (turn c [x]) [y]) [z] = turn c [x, y, z] := by
      rw [turn_two ne]; funext i
      by_cases e1 : i = z
      · subst e1; simp [turn, ng, nf.symm]
      · simp [turn, e1]
    rw [e]; exact h.allowed (j := x) (by simp) (by simp)
  have a0 : CurvatureRule.on (code c) = false := by
    have := h.never
    unfold Seven at this
    cases t : CurvatureRule.on (code c) with
    | false => rfl
    | true => exact (this t).elim
  unfold Seven at a1 a2 a3 a4 a5 a6 a7
  simp only [code_turn] at a1 a2 a3 a4 a5 a6 a7
  have c := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    corners_free (code c) (List.mem_range.2 (code_lt c))) x.val (List.mem_range.2 x.isLt)) y.val
    (List.mem_range.2 xy)) z.val (List.mem_range.2 yz)
  simp only [cornerFree, a0, a1, a2, a3, a4, a5, a6, a7, Bool.and_self, Bool.not_true,
    Bool.or_false] at c
  cases c

/-- No three switches show exactly seven of their eight settings while the others are fixed. -/
theorem seven_no_corner (c : Fin 7 → Bool) (x y z : Fin 7) : ¬ Corner Seven c x y z := by
  intro h
  have xy : x.val ≠ y.val := fun e => h.xy (Fin.ext e)
  have yz : y.val ≠ z.val := fun e => h.yz (Fin.ext e)
  have zx : z.val ≠ x.val := fun e => h.zx (Fin.ext e)
  have n1 : ¬ (y.val < x.val ∧ z.val < y.val) := fun k => no_corner_sorted k.1 k.2 h
  have n2 : ¬ (x.val < y.val ∧ z.val < x.val) := fun k =>
    no_corner_sorted k.1 k.2 (corner_swap h)
  have n3 : ¬ (z.val < y.val ∧ x.val < z.val) := fun k =>
    no_corner_sorted k.1 k.2 (corner_turn h)
  have n4 : ¬ (x.val < z.val ∧ y.val < x.val) := fun k =>
    no_corner_sorted k.1 k.2 (corner_turn (corner_turn h))
  have n5 : ¬ (y.val < z.val ∧ x.val < y.val) := fun k =>
    no_corner_sorted k.1 k.2 (corner_swap (corner_turn h))
  have n6 : ¬ (z.val < x.val ∧ y.val < z.val) := fun k =>
    no_corner_sorted k.1 k.2 (corner_swap (corner_turn (corner_turn h)))
  omega

end Bridge

end DoubleCrossing
