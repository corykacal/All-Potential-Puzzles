-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Many hands: plays in which several parts move at once.

Prepend `Unwind.lean`.

A round moves several parts by one step each, where every two of these steps can be made in either
order from the present pose. The machine is the one of `Unwind.lean`: any number of parts on any
tracks, and arbitrary rules on single parts and on pairs.

* `round_iff`, `round_any_order`: in a round the steps can be made in every order, and a round is
  the same as a legal list of steps whose letters are independent of each other.
* `quickest`: `greedy` puts the unwound play into rounds. The result is legal and of the same kind
  as the given play, and it is at once shortest in steps and shortest in rounds.
* `greedy_rule`: every round of it makes exactly those steps of the rest of the shortest play that
  can be made first.
* `rounds_are_chains`: the number of rounds is the greatest number of steps in the shortest play
  of which each disturbs the next.
* `extra_steps_never_help`: every play in rounds can be thinned to a shortest play of its kind, by
  leaving out steps and keeping the rounds. This holds for every number of hands.
* `with_hands`: with `h + 1` hands a kind needs at most `(steps + h * rounds) / (h + 1)` rounds.
* `corners_middle`, `together_cube`, `together_fastest`: on straight bars whose contacts block only
  corners, all helpful steps that are legal now can be made in one round, and doing so in every
  round is fastest among all plays of all kinds. This part does not use `Unwind.lean`.

See research/bars/many_hands.md.
-/

namespace ManyHands

open Unwind List

/-! ## Words in rounds -/

section Words

variable {α : Type} {ind : α → α → Prop}

/-- A list of steps of which each disturbs the next. -/
inductive Chain (ind : α → α → Prop) : List α → Prop
  | nil : Chain ind []
  | one (a) : Chain ind [a]
  | cons {a b c} : ¬ ind a b → Chain ind (b :: c) → Chain ind (a :: b :: c)

theorem Chain.tail {a : α} {c : List α} (h : Chain ind (a :: c)) : Chain ind c := by
  cases h with
  | one => exact .nil
  | cons _ h => exact h

/-- Exchanges keep every chain of a play. -/
theorem Chain.swap {u v : List α} (h : Swap ind u v) :
    ∀ {c : List α}, Chain ind c → c <+ u → c <+ v := by
  induction h with
  | refl _ => exact fun _ s => s
  | head a _ ih =>
    intro c k s
    cases s with
    | cons _ s => exact .cons _ (ih k s)
    | cons₂ _ s => exact .cons₂ _ (ih k.tail s)
  | swap w h =>
    intro c k s
    cases s with
    | cons _ s =>
      cases s with
      | cons _ s => exact .cons _ (.cons _ s)
      | cons₂ _ s => exact .cons₂ _ (.cons _ s)
    | cons₂ _ s =>
      cases s with
      | cons _ s => exact .cons _ (.cons₂ _ s)
      | cons₂ _ s =>
        cases k with
        | cons n _ => exact absurd h n
  | trans _ _ h k => exact fun c s => k c (h c s)

theorem skip {b : α} {c w : List α} : ∀ {r : List α}, b ∉ r → b :: c <+ r ++ w → b :: c <+ w
  | [], _, h => h
  | a :: r, n, h => by
    rw [List.cons_append] at h
    cases h with
    | cons _ h => exact skip (fun m => n (List.mem_cons_of_mem _ m)) h
    | cons₂ _ _ => exact absurd (List.mem_cons_self _ _) n

/-- A round holds at most one step of a chain. -/
theorem chain_round {w : List α} : ∀ {r c : List α}, r.Pairwise ind → Chain ind c → c <+ r ++ w →
    ∃ c', Chain ind c' ∧ c' <+ w ∧ c.length ≤ c'.length + 1
  | [], c, _, k, s => ⟨c, k, s, Nat.le_succ _⟩
  | a :: r, c, p, k, s => by
    rw [List.cons_append] at s
    cases s with
    | cons _ s => exact chain_round (List.pairwise_cons.1 p).2 k s
    | @cons₂ c' _ _ s =>
      refine ⟨c', k.tail, ?_, Nat.le_refl _⟩
      cases k with
      | one => exact List.nil_sublist _
      | cons n _ => exact skip (fun m => n ((List.pairwise_cons.1 p).1 _ m)) s

/-- **A chain needs as many rounds as it has steps.** -/
theorem chain_le : ∀ {R : List (List α)} {c : List α}, (∀ r, r ∈ R → r.Pairwise ind) →
    Chain ind c → c <+ R.join → c.length ≤ R.length
  | [], c, _, _, s => by
    have := s.length_le
    simpa using this
  | r :: R, c, p, k, s => by
    obtain ⟨c', k', s', l⟩ := chain_round (p r (List.mem_cons_self _ _)) k s
    have := chain_le (fun r m => p r (List.mem_cons_of_mem _ m)) k' s'
    simp only [List.length_cons]; omega

/-- The rounds are not empty, the steps of a round are independent of each other, and every step
of a later round is disturbed by a step of the round before. -/
inductive Packed (ind : α → α → Prop) : List (List α) → Prop
  | nil : Packed ind []
  | one {r} : r ≠ [] → r.Pairwise ind → Packed ind [r]
  | cons {r s R} : r ≠ [] → r.Pairwise ind → (∀ x, x ∈ s → ∃ y, y ∈ r ∧ ¬ ind y x) →
      Packed ind (s :: R) → Packed ind (r :: s :: R)

theorem Packed.even {R : List (List α)} (h : Packed ind R) : ∀ r, r ∈ R → r.Pairwise ind := by
  induction h with
  | nil => intro r m; cases m
  | one _ p => intro r m; rw [List.mem_singleton] at m; rw [m]; exact p
  | cons _ p _ _ ih =>
    intro r m
    rcases List.mem_cons.1 m with e | m
    · rw [e]; exact p
    · exact ih r m

theorem Packed.tail {r : List α} {R : List (List α)} (h : Packed ind (r :: R)) : Packed ind R := by
  cases h with
  | one => exact .nil
  | cons _ _ _ h => exact h

theorem Packed.right {R : List (List α)} : ∀ {A : List (List α)}, Packed ind (A ++ R) →
    Packed ind R
  | [], h => h
  | _ :: _, h => Packed.right (Packed.tail h)

/-- Packed rounds hold a chain with one step from each of them. -/
theorem Packed.chain {R : List (List α)} (h : Packed ind R) : ∀ r S, R = r :: S →
    ∃ a c, a ∈ r ∧ Chain ind (a :: c) ∧ a :: c <+ R.join ∧ (a :: c).length = R.length := by
  induction h with
  | nil => intro r S e; cases e
  | @one r n _ =>
    intro r' S e
    cases e
    cases r with
    | nil => exact absurd rfl n
    | cons a r =>
      exact ⟨a, [], List.mem_cons_self _ _, .one a,
        List.cons_sublist_cons.2 (List.nil_sublist _), rfl⟩
  | @cons r s R _ _ d _ ih =>
    intro r' S e
    cases e
    obtain ⟨b, c, m, k, l, z⟩ := ih s R rfl
    obtain ⟨y, my, hy⟩ := d b m
    refine ⟨y, b :: c, my, .cons hy k, ?_, by simp only [List.length_cons] at z ⊢; omega⟩
    exact (List.singleton_sublist.2 my).append l

/-- The longest chain of packed rounds has as many steps as there are rounds. -/
theorem Packed.chains {R : List (List α)} (h : Packed ind R) :
    (∃ c, Chain ind c ∧ c <+ R.join ∧ c.length = R.length) ∧
      ∀ c, Chain ind c → c <+ R.join → c.length ≤ R.length := by
  refine ⟨?_, fun c k s => chain_le h.even k s⟩
  cases R with
  | nil => exact ⟨[], .nil, List.nil_sublist _, rfl⟩
  | cons r S =>
    obtain ⟨a, c, _, k, s, l⟩ := h.chain r S rfl
    exact ⟨a :: c, k, s, l⟩

/-- Any step of a round can be made first. -/
theorem round_front (J : Indep ind) {a : α} : ∀ {r : List α}, r.Pairwise ind → a ∈ r →
    ∃ r', Swap ind r (a :: r')
  | [], _, m => by cases m
  | b :: r, p, m => by
    have q := List.pairwise_cons.1 p
    rcases List.mem_cons.1 m with e | m
    · subst e; exact ⟨r, .refl _⟩
    · obtain ⟨r', h⟩ := round_front J q.2 m
      exact ⟨b :: r', .trans (.head b h) (.swap r' (q.1 a m))⟩

/-- The steps of a round can be put in any order. -/
theorem round_perm (J : Indep ind) {r s : List α} (h : r.Perm s) : r.Pairwise ind →
    Swap ind r s ∧ s.Pairwise ind := by
  induction h with
  | nil => exact fun p => ⟨.refl _, p⟩
  | cons x h ih =>
    intro p
    have q := List.pairwise_cons.1 p
    obtain ⟨a, b⟩ := ih q.2
    exact ⟨.head x a, List.pairwise_cons.2 ⟨fun y m => q.1 y (h.mem_iff.2 m), b⟩⟩
  | swap x y l =>
    intro p
    have q := List.pairwise_cons.1 p
    have t := List.pairwise_cons.1 q.2
    have c := q.1 x (List.mem_cons_self _ _)
    refine ⟨.swap l c, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2
      ⟨fun z m => q.1 z (List.mem_cons_of_mem _ m), t.2⟩⟩⟩
    intro z m
    rcases List.mem_cons.1 m with e | m
    · subst e; exact J.symm c
    · exact t.1 z m
  | trans _ _ h k =>
    intro p
    obtain ⟨a, b⟩ := h p
    obtain ⟨c, d⟩ := k b
    exact ⟨a.trans c, d⟩

theorem even_snoc {r : List α} {x : α} (p : r.Pairwise ind) (h : ∀ b, b ∈ r → ind b x) :
    (r ++ [x]).Pairwise ind := by
  rw [List.pairwise_append]
  refine ⟨p, List.pairwise_singleton _ _, fun a m b n => ?_⟩
  rw [List.mem_singleton] at n
  rw [n]; exact h a m

variable [DecidableRel ind]

/-- Put one more step behind a play in rounds, as early as possible. -/
def place (ind : α → α → Prop) [DecidableRel ind] (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | r :: R => if ∀ b, b ∈ r ++ R.join → ind b x then (r ++ [x]) :: R else r :: place ind x R

/-- The greedy play in rounds: every step is made as early as possible. -/
def greedy (ind : α → α → Prop) [DecidableRel ind] (w : List α) : List (List α) :=
  w.foldl (fun R x => place ind x R) []

theorem place_packed (x : α) {R : List (List α)} (h : Packed ind R) :
    Packed ind (place ind x R) := by
  have blocked : ∀ {r s : List α}, ¬ (∀ b, b ∈ r ++ s → ind b x) → (∀ b, b ∈ s → ind b x) →
      ∃ y, y ∈ r ∧ ¬ ind y x := by
    intro r s n k
    apply Classical.byContradiction
    intro z
    refine n fun b m => ?_
    rcases List.mem_append.1 m with m | m
    · exact Classical.byContradiction fun t => z ⟨b, m, t⟩
    · exact k b m
  induction h with
  | nil => exact .one (List.cons_ne_nil _ _) (List.pairwise_singleton _ _)
  | @one r n p =>
    simp only [place]
    split
    · rename_i k
      exact .one (by simp) (even_snoc p fun b m => k b (List.mem_append_left _ m))
    · rename_i k
      refine .cons n p (fun y m => ?_) (.one (List.cons_ne_nil _ _) (List.pairwise_singleton _ _))
      rw [List.mem_singleton] at m
      rw [m]; exact blocked k (fun b m => by cases m)
  | @cons r s R n p d q ih =>
    rw [place]
    split
    · rename_i k
      refine .cons (by simp) (even_snoc p fun b m => k b (List.mem_append_left _ m))
        (fun y m => ?_) q
      obtain ⟨z, a, b⟩ := d y m
      exact ⟨z, List.mem_append_left _ a, b⟩
    · rename_i k
      rw [place] at ih ⊢
      by_cases t : ∀ b, b ∈ s ++ R.join → ind b x
      · rw [if_pos t] at ih ⊢
        refine .cons n p (fun y m => ?_) ih
        rcases List.mem_append.1 m with m | m
        · exact d y m
        · rw [List.mem_singleton] at m
          rw [m]; exact blocked k t
      · rw [if_neg t] at ih ⊢
        exact .cons n p d ih

theorem place_swap (J : Indep ind) (x : α) : ∀ R : List (List α),
    Swap ind (R.join ++ [x]) (place ind x R).join
  | [] => .refl _
  | r :: R => by
    rw [place]
    split
    · rename_i k
      have h := Swap.through (ind := ind) (a := x) R.join [] fun b m =>
        J.symm (k b (List.mem_append_right _ m))
      rw [List.append_nil] at h
      have := (h.symm J).append_left r
      simpa only [List.join, List.append_assoc, List.singleton_append] using this
    · have := (place_swap J x R).append_left r
      simpa only [List.join, List.append_assoc] using this

theorem greedy_from (J : Indep ind) : ∀ (w : List α) {R : List (List α)}, Packed ind R →
    Packed ind (w.foldl (fun R x => place ind x R) R) ∧
      Swap ind (R.join ++ w) (w.foldl (fun R x => place ind x R) R).join
  | [], R, h => ⟨h, by rw [List.append_nil]; exact .refl _⟩
  | x :: w, R, h => by
    obtain ⟨a, b⟩ := greedy_from J w (place_packed x h)
    refine ⟨a, .trans ?_ b⟩
    have := (place_swap J x R).append_right w
    rwa [List.append_assoc] at this

theorem greedy_packed (J : Indep ind) (w : List α) : Packed ind (greedy ind w) :=
  (greedy_from J w .nil).1

theorem greedy_swap (J : Indep ind) (w : List α) : Swap ind w (greedy ind w).join :=
  (greedy_from J w .nil).2

variable [DecidableEq α]

theorem pull_enters (a : α) : ∀ {r w v : List α}, a ∉ r → pull ind a (r ++ w) = some v →
    (∀ b, b ∈ r → ind a b) ∧ ∃ v', pull ind a w = some v'
  | [], _, v, _, h => ⟨fun _ m => (by cases m), v, h⟩
  | b :: r, w, v, n, h => by
    have e : b ≠ a := fun e => n (by rw [e]; exact List.mem_cons_self _ _)
    rw [List.cons_append] at h
    by_cases k : ind a b
    · rw [pull_pass _ e k] at h
      cases t : pull ind a (r ++ w) with
      | none => rw [t] at h; cases h
      | some u =>
        obtain ⟨x, y⟩ := pull_enters a (fun m => n (List.mem_cons_of_mem _ m)) t
        refine ⟨fun c m => ?_, y⟩
        rcases List.mem_cons.1 m with e | m
        · rw [e]; exact k
        · exact x c m
    · rw [pull_stop _ e k] at h; cases h

/-- **The greedy rule.** The first of the packed rounds makes exactly the steps that can be made
first. -/
theorem Packed.first (J : Indep ind) {a : α} {R : List (List α)} (h : Packed ind R) :
    ∀ {r S}, R = r :: S → (a ∈ r ↔ ∃ v, Swap ind R.join (a :: v)) := by
  have main : ∀ {r S v}, R = r :: S → pull ind a R.join = some v → a ∈ r := by
    induction h with
    | nil => intro r S v e; cases e
    | @one r _ _ =>
      intro r' S v e k
      cases e
      have := pull_mem J k
      simpa using this
    | @cons r s R _ _ d _ ih =>
      intro r' S v e k
      cases e
      apply Classical.byContradiction
      intro z
      obtain ⟨x, v', y⟩ := pull_enters a z k
      obtain ⟨b, m, t⟩ := d a (ih rfl y)
      exact t (J.symm (x b m))
  intro r S e
  constructor
  · intro m
    obtain ⟨r', k⟩ := round_front J (h.even r (by rw [e]; exact List.mem_cons_self _ _)) m
    rw [e]; exact ⟨r' ++ S.join, k.append_right S.join⟩
  · rintro ⟨v, k⟩
    obtain ⟨v', t, _⟩ := pull_some J (k.symm J) (pull_same a v)
    exact main e t

end Words

/-! ## Leaving steps out, and a limit on the number of hands -/

section Hands

variable {α : Type} {ind : α → α → Prop}

/-- `S` comes from the rounds `R` by leaving out steps. The number of rounds stays. -/
inductive Thin : List (List α) → List (List α) → Prop
  | nil : Thin [] []
  | cons {s r S R} : s <+ r → Thin S R → Thin (s :: S) (r :: R)

theorem Thin.length {S R : List (List α)} (h : Thin S R) : S.length = R.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem Thin.even {S R : List (List α)} (h : Thin S R) :
    (∀ r, r ∈ R → r.Pairwise ind) → ∀ s, s ∈ S → s.Pairwise ind := by
  induction h with
  | nil => intro _ s m; cases m
  | cons k _ ih =>
    intro p s m
    rcases List.mem_cons.1 m with e | m
    · rw [e]; exact (p _ (List.mem_cons_self _ _)).sublist k
    · exact ih (fun r m => p r (List.mem_cons_of_mem _ m)) s m

/-- No round gets larger, so the same number of hands is enough. -/
theorem Thin.size {S R : List (List α)} (h : Thin S R) {n : Nat} :
    (∀ r, r ∈ R → r.length ≤ n) → ∀ s, s ∈ S → s.length ≤ n := by
  induction h with
  | nil => intro _ s m; cases m
  | cons k _ ih =>
    intro p s m
    rcases List.mem_cons.1 m with e | m
    · rw [e]; exact Nat.le_trans k.length_le (p _ (List.mem_cons_self _ _))
    · exact ih (fun r m => p r (List.mem_cons_of_mem _ m)) s m

theorem thin_of_sublist : ∀ {R : List (List α)} {s : List α}, s <+ R.join →
    ∃ S, Thin S R ∧ S.join = s
  | [], s, h => ⟨[], .nil, (List.sublist_nil.1 h).symm⟩
  | r :: R, s, h => by
    obtain ⟨a, b, e, h1, h2⟩ := List.sublist_append_iff.1 h
    obtain ⟨S, t, j⟩ := thin_of_sublist h2
    exact ⟨a :: S, .cons h1 t, by rw [e, ← j]; rfl⟩

/-- Cut a round into smaller ones with at most `h + 1` steps each. -/
def cut (h : Nat) : List α → List (List α)
  | [] => []
  | a :: r => (a :: r.take h) :: cut h (r.drop h)
  termination_by r => r.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem cut_spec (h : Nat) : ∀ (n : Nat) (r : List α), r.length ≤ n →
    (cut h r).join = r ∧ (∀ s, s ∈ cut h r → s <+ r ∧ s.length ≤ h + 1) ∧
      (h + 1) * (cut h r).length ≤ r.length + h
  | _, [], _ => by
    rw [cut]
    exact ⟨rfl, (fun s m => by cases m), by simp⟩
  | 0, a :: r, l => by simp at l
  | n + 1, a :: r, l => by
    rw [List.length_cons] at l
    obtain ⟨x, y, z⟩ := cut_spec h n (r.drop h) (by rw [List.length_drop]; omega)
    rw [cut]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.join, x, List.cons_append, List.take_append_drop]
    · intro s m
      rcases List.mem_cons.1 m with e | m
      · rw [e]
        refine ⟨.cons₂ _ (List.take_sublist _ _), ?_⟩
        rw [List.length_cons, List.length_take]; omega
      · exact ⟨((y s m).1.trans (List.drop_sublist _ _)).trans (List.sublist_cons_self _ _),
          (y s m).2⟩
    · rw [List.length_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      by_cases k : r.length ≤ h
      · have e : r.drop h = [] := List.drop_eq_nil_of_le k
        rw [e, cut]
        simp only [List.length_nil, Nat.mul_zero]; omega
      · rw [List.length_drop] at z
        omega

/-- **A limit on the number of hands.** With at most `h + 1` steps in a round, the steps and the
rounds together bound the number of rounds. -/
theorem few_hands (h : Nat) : ∀ {R : List (List α)}, (∀ r, r ∈ R → r.Pairwise ind) →
    ∃ S : List (List α), S.join = R.join ∧
      (∀ s, s ∈ S → s.Pairwise ind ∧ s.length ≤ h + 1) ∧
      (h + 1) * S.length ≤ R.join.length + h * R.length
  | [], _ => ⟨[], rfl, (fun s m => by cases m), by simp⟩
  | r :: R, p => by
    obtain ⟨S, a, b, c⟩ := few_hands h (R := R) fun r m => p r (List.mem_cons_of_mem _ m)
    obtain ⟨x, y, z⟩ := cut_spec h r.length r (Nat.le_refl _)
    refine ⟨cut h r ++ S, ?_, ?_, ?_⟩
    · rw [List.join_append, x, a]; rfl
    · intro s m
      rcases List.mem_append.1 m with m | m
      · exact ⟨(p r (List.mem_cons_self _ _)).sublist (y s m).1, (y s m).2⟩
      · exact b s m
    · rw [List.length_append, Nat.mul_add, List.join, List.length_append, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega

theorem join_le {n : Nat} : ∀ {R : List (List α)}, (∀ r, r ∈ R → r.length ≤ n) →
    R.join.length ≤ n * R.length
  | [], _ => by simp
  | r :: R, p => by
    have := join_le (R := R) fun r m => p r (List.mem_cons_of_mem _ m)
    have := p r (List.mem_cons_self _ _)
    rw [List.join, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- One hand: every word is a play in rounds of one step. -/
theorem ones : ∀ w : List α, ∃ R : List (List α), R.join = w ∧ R.length = w.length ∧
    ∀ r, r ∈ R → r.Pairwise ind ∧ r.length ≤ 1
  | [] => ⟨[], rfl, rfl, fun r m => by cases m⟩
  | a :: w => by
    obtain ⟨R, x, y, z⟩ := ones w
    refine ⟨[a] :: R, by rw [List.join, x]; rfl, by simp only [List.length_cons, y], ?_⟩
    intro r m
    rcases List.mem_cons.1 m with e | m
    · rw [e]; exact ⟨List.pairwise_singleton _ _, Nat.le_refl _⟩
    · exact z r m

theorem pull_sublist [DecidableRel ind] [DecidableEq α] {a : α} : ∀ {w v : List α},
    pull ind a w = some v → v <+ w
  | [], _, h => by simp [pull] at h
  | b :: w, v, h => by
    by_cases e : b = a
    · subst e
      rw [pull_same] at h
      cases h; exact List.sublist_cons_self _ _
    · by_cases k : ind a b
      · rw [pull_pass w e k] at h
        cases t : pull ind a w with
        | none => rw [t] at h; cases h
        | some u => rw [t] at h; cases h; exact .cons₂ _ (pull_sublist t)
      · rw [pull_stop w e k] at h; cases h

end Hands

section Letters

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- Unwinding leaves out steps and then exchanges the others. -/
theorem unwind_part (J : Indep com) : ∀ w : List (G × Bool),
    ∃ s, s <+ w ∧ Swap (free com) (unwind com w) s
  | [] => ⟨[], List.nil_sublist _, .refl _⟩
  | a :: w => by
    obtain ⟨s, h, k⟩ := unwind_part J w
    rw [unwind_cons]
    cases t : pull (free com) (inv a) (unwind com w) with
    | none => rw [push_none t]; exact ⟨a :: s, .cons₂ _ h, .head a k⟩
    | some u =>
      rw [push_some t]
      obtain ⟨u', t', l⟩ := pull_some (free_indep J) k t
      exact ⟨u', .cons _ ((pull_sublist t').trans h), l⟩

/-- Steps that are left out never save a round. -/
theorem thin_to_shortest (J : Indep com) {u : List (G × Bool)} {R : List (List (G × Bool))}
    (p : ∀ r, r ∈ R → r.Pairwise (free com)) (h : Same com u R.join) :
    ∃ S, Thin S R ∧ (∀ s, s ∈ S → s.Pairwise (free com)) ∧
      Swap (free com) (unwind com u) S.join := by
  obtain ⟨s, a, b⟩ := unwind_part J R.join
  obtain ⟨S, t, e⟩ := thin_of_sublist a
  exact ⟨S, t, t.even p, by rw [e]; exact (unwind_congr J h).trans b⟩

/-- **The greedy play is the quickest of its kind.** -/
theorem greedy_least (J : Indep com) {u : List (G × Bool)} {R : List (List (G × Bool))}
    (p : ∀ r, r ∈ R → r.Pairwise (free com)) (h : Same com u R.join) :
    (greedy (free com) (unwind com u)).length ≤ R.length := by
  have I := free_indep J
  obtain ⟨S, t, q, k⟩ := thin_to_shortest J p h
  obtain ⟨⟨c, x, y, z⟩, _⟩ := (greedy_packed I (unwind com u)).chains
  rw [← z, ← t.length]
  exact chain_le q x (x.swap (((greedy_swap I _).symm I).trans k) y)

end Letters

/-! ## Machines -/

section Machines

variable {I V E : Type} {M : Machine I V E} {p q : I → V} {r w : List (Letter I E)}
  {R : List (List (Letter I E))}

/-- The steps `a` and `b` of different parts can be made from `p` in either order, and all four
poses are legal. -/
def Either (M : Machine I V E) (p : I → V) (a b : Letter I E) : Prop :=
  a.1.1 ≠ b.1.1 ∧ ∃ s t u, M.Legal s ∧ M.Legal t ∧ M.Legal u ∧
    M.Step p a s ∧ M.Step s b t ∧ M.Step p b u ∧ M.Step u a t

/-- One round: several parts move by one step each, and every two of the steps can be made in
either order from the present pose. -/
structure Round (M : Machine I V E) (p : I → V) (r : List (Letter I E)) (q : I → V) : Prop where
  play : M.Play p r q
  pairs : r.Pairwise (Either M p)

/-- A play in rounds. -/
inductive Crew (M : Machine I V E) : (I → V) → List (List (Letter I E)) → (I → V) → Prop
  | stop {p} : M.Legal p → Crew M p [] p
  | move {p q t r R} : Round M p r q → Crew M q R t → Crew M p (r :: R) t

variable [DecidableEq I]

theorem either_pairs : ∀ {r : List (Letter I E)} {p q : I → V}, M.Play p r q →
    r.Pairwise (free M.com) → r.Pairwise (Either M p)
  | [], _, _, _, _ => .nil
  | a :: r, p, q, h, k => by
    have J := free_indep (com_indep M)
    have l := List.pairwise_cons.1 k
    refine List.pairwise_cons.2 ⟨fun b m => ?_, ?_⟩
    · obtain ⟨r', x⟩ := round_front J l.2 m
      have c := l.1 b m
      cases (h.swap (.head a x)).1 with
      | move hp s h =>
        cases h with
        | move hs t h =>
          obtain ⟨u, y⟩ := (corner_iff c.1 hp hs h.first s t).2 c
          exact ⟨c.1, _, _, u, hs, h.first, y.1, s, t, y.2⟩
    · have x := Swap.through (ind := free M.com) (a := a) r [] l.1
      rw [List.append_nil] at x
      obtain ⟨m, y, _⟩ := (h.swap x).1.split
      exact either_pairs y l.2

/-- **Rounds are seen in the letters.** -/
theorem round_iff : Round M p r q ↔ M.Play p r q ∧ r.Pairwise (free M.com) := by
  constructor
  · intro h
    refine ⟨h.play, h.pairs.imp ?_⟩
    rintro a b ⟨n, s, t, u, hs, ht, hu, h1, h2, h3, h4⟩
    exact (corner_iff n h.play.first hs ht h1 h2).1 ⟨u, hu, h3, h4⟩
  · rintro ⟨h, k⟩
    exact ⟨h, either_pairs h k⟩

/-- **All the poses in between are legal.** The steps of a round can be made one after the other in
every order. -/
theorem round_any_order (h : Round M p r q) {s : List (Letter I E)} (e : r.Perm s) :
    Round M p s q := by
  obtain ⟨a, b⟩ := round_iff.1 h
  obtain ⟨c, d⟩ := round_perm (free_indep (com_indep M)) e b
  exact round_iff.2 ⟨(a.swap c).1, d⟩

theorem crew_iff : ∀ {R : List (List (Letter I E))} {p : I → V},
    Crew M p R q ↔ M.Play p R.join q ∧ ∀ r, r ∈ R → r.Pairwise (free M.com)
  | [], p => by
    constructor
    · intro h; cases h with
      | stop h => exact ⟨.stop h, fun r m => by cases m⟩
    · rintro ⟨h, _⟩; cases h with
      | stop h => exact .stop h
  | r :: R, p => by
    constructor
    · intro h
      cases h with
      | move h k =>
        obtain ⟨a, b⟩ := crew_iff.1 k
        have c := round_iff.1 h
        refine ⟨c.1.append a, fun s m => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · rw [e]; exact c.2
        · exact b s m
    · rintro ⟨h, k⟩
      obtain ⟨m, a, b⟩ := Machine.Play.split (u := r) h
      exact .move (round_iff.2 ⟨a, k r (List.mem_cons_self _ _)⟩)
        (crew_iff.2 ⟨b, fun s m => k s (List.mem_cons_of_mem _ m)⟩)

variable [DecidableEq E] [DecidableRel M.com]

/-- The quickest play of the kind of `w`: unwind it and make every step as early as possible. -/
def quick (M : Machine I V E) [DecidableRel M.com] (w : List (Letter I E)) :
    List (List (Letter I E)) := greedy (free M.com) (unwind M.com w)

/-- **Shortest in steps and in rounds at once.** Take any play `w`. The play `quick M w` in rounds
is legal, has the same ends and is of the same kind. No play of this kind has fewer steps, and no
play of this kind in rounds has fewer rounds. -/
theorem quickest (h : M.Play p w q) :
    Crew M p (quick M w) q ∧ M.Deform p w (quick M w).join ∧
      (∀ v, M.Deform p w v → (quick M w).join.length ≤ v.length) ∧
      ∀ S t, Crew M p S t → M.Deform p w S.join → (quick M w).length ≤ S.length := by
  have J := free_indep (com_indep M)
  have g := greedy_swap J (unwind M.com w)
  obtain ⟨a, b⟩ := h.unwind
  obtain ⟨c, d⟩ := a.swap g
  refine ⟨crew_iff.2 ⟨c, (greedy_packed J _).even⟩, (b.trans d).deform, ?_, ?_⟩
  · intro v k
    exact g.length ▸ shortest h v k
  · intro S t k l
    exact greedy_least (com_indep M) (crew_iff.1 k).2 (l.same h.first)

/-- **The greedy rule.** After the rounds `A` of the quickest play the next round makes a step
exactly when the rest of the play can be exchanged so that it begins with this step. -/
theorem greedy_rule {A B : List (List (Letter I E))} (e : quick M w = A ++ r :: B)
    (a : Letter I E) : a ∈ r ↔ ∃ v, Swap (free M.com) (r ++ B.join) (a :: v) := by
  have J := free_indep (com_indep M)
  have k : Packed (free M.com) (r :: B) :=
    Packed.right (A := A) (e ▸ greedy_packed J (unwind M.com w))
  exact k.first J rfl

/-- **The number of rounds.** It is the greatest number of steps in a shortest play, each of which
disturbs the next. Here `v` is any shortest play of the kind. -/
theorem rounds_are_chains (h : M.Play p w q) {v : List (Letter I E)} (d : M.Deform p w v)
    (least : v.length ≤ (unwind M.com w).length) :
    (∃ c, Chain (free M.com) c ∧ c <+ v ∧ c.length = (quick M w).length) ∧
      ∀ c, Chain (free M.com) c → c <+ v → c.length ≤ (quick M w).length := by
  have I' := com_indep M
  have J := free_indep I'
  have s := d.same h.first
  have g := greedy_swap J (unwind M.com w)
  have e : unwind M.com v = v := unwind_eq I'
    (Nat.le_antisymm (unwind_le I' v) (by rw [← (unwind_congr I' s).length]; exact least))
  have k : Swap (free M.com) (quick M w).join v :=
    (g.symm J).trans (e ▸ unwind_congr I' s)
  obtain ⟨⟨c, x, y, z⟩, t⟩ := (greedy_packed J (unwind M.com w)).chains
  exact ⟨⟨c, x, x.swap k y, z⟩, fun c x y => t c x (x.swap (k.symm J) y)⟩

/-- **Extra steps never save a round, whatever the number of hands.** Every play in rounds can be
thinned to a shortest play of its kind: steps are left out, the number of rounds stays, and no
round gets larger. -/
theorem extra_steps_never_help (h : Crew M p R q) :
    ∃ S, Crew M p S q ∧ Thin S R ∧ M.Deform p R.join S.join ∧
      ∀ v, M.Deform p R.join v → S.join.length ≤ v.length := by
  obtain ⟨a, b⟩ := crew_iff.1 h
  obtain ⟨S, t, e, k⟩ := thin_to_shortest (com_indep M) b (.refl _)
  obtain ⟨c, d⟩ := a.unwind
  obtain ⟨x, y⟩ := c.swap k
  refine ⟨S, crew_iff.2 ⟨x, e⟩, t, (d.trans y).deform, fun v l => ?_⟩
  rw [← k.length]
  exact shortest a v l

/-- **With `h + 1` hands.** Some shortest play of the kind needs at most
`(steps + h * rounds) / (h + 1)` rounds with at most `h + 1` steps each, where `steps` and `rounds`
are the least numbers for the kind with unlimited hands. -/
theorem with_hands (k : M.Play p w q) (h : Nat) :
    ∃ S, Crew M p S q ∧ S.join = (quick M w).join ∧ (∀ s, s ∈ S → s.length ≤ h + 1) ∧
      (h + 1) * S.length ≤ (quick M w).join.length + h * (quick M w).length := by
  obtain ⟨a, b⟩ := crew_iff.1 (quickest k).1
  obtain ⟨S, x, y, z⟩ := few_hands h b
  exact ⟨S, crew_iff.2 ⟨x ▸ a, fun s m => (y s m).1⟩, x, fun s m => (y s m).2, z⟩

end Machines

/-! ## Contacts that block only corners

Bars on straight tracks with whole numbers as places. `L` is the set of legal poses. Only one
property is used: the median of three legal poses, taken bar by bar, is legal. Contacts that each
block a corner of the positions of two bars have it. Then all helpful steps can be made in the same
round, and doing so at every turn is fastest among all plays, also among those with detours. -/

section Corners

variable {I : Type}

/-- The middle one of three numbers. -/
def mid (a b c : Int) : Int := max (min a b) (min (max a b) c)

/-- The set of legal poses contains all medians. -/
def Middle (L : (I → Int) → Prop) : Prop :=
  ∀ x y z, L x → L y → L z → L fun i => mid (x i) (y i) (z i)

/-- The side of `a` that contains `a` itself: at or above it, or at or below it. -/
def beyond (up : Bool) (a x : Int) : Prop := if up then a ≤ x else x ≤ a

/-- A contact that blocks a corner: bar `i` beyond `a` together with bar `j` beyond `b`. -/
structure Corner (I : Type) where
  i : I
  j : I
  a : Int
  b : Int
  up : Bool
  vp : Bool

/-- The poses that meet none of the contacts. -/
def avoids (C : Corner I → Prop) (x : I → Int) : Prop :=
  ∀ c, C c → ¬ (beyond c.up c.a (x c.i) ∧ beyond c.vp c.b (x c.j))

theorem mid_beyond {u : Bool} {a x y z : Int} (h : beyond u a (mid x y z)) :
    (beyond u a x ∧ beyond u a y) ∨ (beyond u a x ∧ beyond u a z) ∨
      (beyond u a y ∧ beyond u a z) := by
  cases u <;> simp only [beyond, mid, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> omega

/-- Contacts that block corners keep medians. -/
theorem corners_middle (C : Corner I → Prop) : Middle (avoids C) := by
  intro x y z hx hy hz c m h
  have hx := hx c m
  have hy := hy c m
  have hz := hz c m
  rcases mid_beyond h.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases mid_beyond h.2 with ⟨d, e⟩ | ⟨d, e⟩ | ⟨d, e⟩ <;>
    first | exact hx ⟨by assumption, by assumption⟩ | exact hy ⟨by assumption, by assumption⟩ |
      exact hz ⟨by assumption, by assumption⟩

/-- One round of bars: every bar stays or moves by one place, and all poses in between are legal,
whichever bars move first. -/
def Cube (L : (I → Int) → Prop) (p q : I → Int) : Prop :=
  (∀ i, q i = p i ∨ q i = p i + 1 ∨ q i = p i - 1) ∧
    ∀ m : I → Int, (∀ i, m i = p i ∨ m i = q i) → L m

/-- `Lasts L k p t`: some play of `k` rounds leads from `p` to `t`. -/
inductive Lasts (L : (I → Int) → Prop) : Nat → (I → Int) → (I → Int) → Prop
  | zero {p} : L p → Lasts L 0 p p
  | succ {k p q t} : Cube L p q → Lasts L k q t → Lasts L (k + 1) p t

/-- One place nearer to `g`. -/
def toward (x g : Int) : Int := if x < g then x + 1 else if g < x then x - 1 else x

/-- Only bar `i` makes its step toward `t`. -/
def alone [DecidableEq I] (t p : I → Int) (i : I) : I → Int :=
  fun j => if j = i then toward (p i) (t i) else p j

open Classical in
/-- All helpful steps at once: every bar whose step toward `t` is legal now makes it. -/
noncomputable def together (L : (I → Int) → Prop) (t p : I → Int) : I → Int :=
  fun i => if L (alone t p i) then toward (p i) (t i) else p i

variable {L : (I → Int) → Prop} {p q t : I → Int}

open Classical in
/-- The poses between `p` and `together` are legal. -/
theorem together_cube (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) (hp : L p) (ht : L t) :
    Cube L p (together L t p) := by
  constructor
  · intro i
    unfold together toward
    split
    · split
      · omega
      · split <;> omega
    · omega
  · intro m h
    have key : ∀ l : List I, L fun i => if i ∈ l then m i else p i := by
      intro l
      induction l with
      | nil => simpa using hp
      | cons i l ih =>
        by_cases e : m i = p i
        · have : (fun j => if j ∈ i :: l then m j else p j) = fun j => if j ∈ l then m j else p j := by
            funext j
            by_cases f : j = i
            · subst f; simp [e]
            · simp [f]
          rw [this]; exact ih
        · have g : m i = together L t p i := (h i).resolve_left e
          have a : L (alone t p i) := by
            apply Classical.byContradiction
            intro n
            simp only [together, if_neg n] at g
            exact e g
          have g' : m i = toward (p i) (t i) := by
            simpa only [together, if_pos a] using g
          have : (fun j => if j ∈ i :: l then m j else p j) =
              fun j => mid (if j ∈ l then m j else p j) (alone t p i j) (t j) := by
            funext j
            by_cases f : j = i
            · subst f
              have : mid (if j ∈ l then m j else p j) (toward (p j) (t j)) (t j) = m j := by
                rw [g']
                unfold toward mid
                split <;> split <;> omega
              simp [alone, this]
            · have n : m j = p j ∨ m j = toward (p j) (t j) := by
                rcases h j with h | h
                · exact Or.inl h
                · unfold together at h
                  split at h
                  · exact Or.inr h
                  · exact Or.inl h
              have : mid (if j ∈ l then m j else p j) (p j) (t j) = if j ∈ l then m j else p j := by
                unfold toward at n
                unfold mid
                split
                · rcases n with n | n
                  · omega
                  · split at n
                    · omega
                    · split at n <;> omega
                · omega
              simp [alone, f, this]
          rw [this]
          exact K _ _ _ ih a ht
    have := key all
    simpa only [full, if_true] using this

theorem Cube.first (h : Cube L p q) : L p := h.2 p fun _ => Or.inl rfl
theorem Cube.last (h : Cube L p q) : L q := h.2 q fun _ => Or.inr rfl

theorem Lasts.ends {k : Nat} (h : Lasts L k p t) : L p ∧ L t := by
  induction h with
  | zero h => exact ⟨h, h⟩
  | succ c _ ih => exact ⟨c.first, ih.2⟩

open Classical in
/-- Medians with two fixed legal poses turn rounds into rounds. -/
theorem Cube.fold (K : Middle L) {a : I → Int} (ha : L a) (ht : L t) (h : Cube L p q) :
    Cube L (fun i => mid (p i) (a i) (t i)) fun i => mid (q i) (a i) (t i) := by
  constructor
  · intro i
    have := h.1 i
    simp only [mid]; omega
  · intro m k
    have := K _ _ _ (h.2 (fun i => if m i = mid (p i) (a i) (t i) then p i else q i)
      fun i => by by_cases e : m i = mid (p i) (a i) (t i) <;> simp [e]) ha ht
    have e : (fun i => mid (if m i = mid (p i) (a i) (t i) then p i else q i) (a i) (t i)) = m := by
      funext i
      by_cases e : m i = mid (p i) (a i) (t i)
      · rw [if_pos e, ← e]
      · rw [if_neg e]; exact ((k i).resolve_left e).symm
    rwa [e] at this

theorem Lasts.fold (K : Middle L) {a g : I → Int} (ha : L a) (hg : L g) {k : Nat}
    (h : Lasts L k p t) :
    Lasts L k (fun i => mid (p i) (a i) (g i)) fun i => mid (t i) (a i) (g i) := by
  induction h with
  | zero h => exact .zero (K _ _ _ h ha hg)
  | succ c _ ih => exact .succ (c.fold K ha hg) ih

open Classical in
/-- After one round of all helpful steps at most one round less is needed. -/
theorem together_saves (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) {k : Nat}
    (h : Lasts L (k + 1) p t) : Lasts L k (together L t p) t := by
  obtain ⟨hp, ht⟩ := h.ends
  have c := together_cube all full K hp ht
  cases h with
  | @succ _ _ q _ d h =>
    have f := h.fold K c.last ht
    have e1 : (fun i => mid (q i) (together L t p i) (t i)) = together L t p := by
      funext i
      have s := d.1 i
      have a : q i = toward (p i) (t i) → L (alone t p i) := fun e =>
        d.2 _ fun j => by
          by_cases f : j = i
          · subst f; right; simp [alone, e]
          · left; simp [alone, f]
      by_cases l : L (alone t p i)
      · simp only [together, if_pos l]
        unfold toward mid
        split
        · omega
        · split <;> omega
      · simp only [together, if_neg l]
        have n : q i ≠ toward (p i) (t i) := fun e => l (a e)
        unfold toward at n
        unfold mid
        split at n
        · omega
        · split at n <;> omega
    have e2 : (fun i => mid (t i) (together L t p i) (t i)) = t := by
      funext i; unfold mid; omega
    rwa [e1, e2] at f

/-- The pose after `k` rounds of all helpful steps. -/
noncomputable def after (L : (I → Int) → Prop) (t : I → Int) : Nat → (I → Int) → (I → Int)
  | 0, p => p
  | k + 1, p => after L t k (together L t p)

/-- **All helpful steps at once is fastest.** If some play of `k` rounds leads from `p` to `t`, with
any steps and any detours, then `k` rounds of all helpful steps do so. -/
theorem together_fastest (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) : ∀ {k : Nat}
    {p : I → Int}, Lasts L k p t → after L t k p = t ∧ Lasts L k p (after L t k p)
  | 0, p, h => by cases h with | zero h => exact ⟨rfl, .zero h⟩
  | k + 1, p, h => by
    obtain ⟨hp, ht⟩ := h.ends
    obtain ⟨a, b⟩ := together_fastest all full K (together_saves all full K h)
    exact ⟨a, .succ (together_cube all full K hp ht) b⟩

open Classical in
/-- No bar ever moves away from its goal, so these plays also have the fewest steps. -/
theorem together_helps (i : I) : together L t p i = p i ∨ together L t p i = toward (p i) (t i) := by
  unfold together
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

end Corners

end ManyHands
