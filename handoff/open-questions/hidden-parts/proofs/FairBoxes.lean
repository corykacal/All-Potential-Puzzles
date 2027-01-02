-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
Prepend `HiddenDefs.lean`.

Fair trick boxes: boxes with traps in which careful play always works.

A trick box has hidden parts. The player pushes knobs, and a push works or is blocked. A trap is a
push after which the goal can't be reached any more. A box is fair when some plan surely reaches the
goal, whatever the hidden parts are like among all the cases that the player can't tell apart at the
start. This file says how to test a finite box, which clues it needs, and which rules of design
make it fair.

What is proved:

* `fair_iff`, `not_sure_iff`. The test. Go through the sets of states that the player can't tell
  apart. A set is good when it lies inside the goal, or when some push leaves only good sets after
  every answer. The box is fair exactly when the sets of starts that look alike are good. If not, a
  family of sets in which the player is caught proves it.
* `test_right`, `test_iff`. The test as a program. For a box with N states it is right after
  2^N rounds. Round n finds the sets from which n pushes are enough, so it also gives the fewest
  pushes.
* `never_spoiled`. The player can surely win after every play, even a careless one, exactly when no
  trap can be reached. So a box with traps can be fair only to careful players.
* `warned`, `traps_marked`. The warning rule. If the look before a push tells whether it is a trap,
  the box is fair. One list of at most N * D pushes serves all starts when the player leaves out
  the pushes that the look warns of.
* `fair_iff_no_stuck`, `careful_never_spoils`. Suppose that the player feels blocked pushes and that
  every push that is no trap can be taken back. Then the box is fair exactly when no set of starts
  that look alike is stuck. Stuck means that careful pushes give the same answers for all states of
  the set and do not win. In such a box careful play in any order never spoils anything.
* `windows_iff`. In the same boxes a choice of windows is enough exactly when every stuck set has a
  window among them that tells two of its states apart.
* `all_or_nothing`. It is not enough to look at pairs of states. There is a box in which every set of
  starts but the full one is harmless.
* `paint_enough`, `paint_needed`. With m pushes, m colours behind one window are always enough, and
  some boxes need m.
* `growth`, `growth_no_trap`. If nothing found is ever lost and finds never block a push, there is no
  trap, and no push makes the rest longer.
* `trap_competes`, `no_compete_no_trap`. Every trap is a wrong choice between two pushes that compete
  on a winning way. Without competing pushes there is no trap, also when tools are used up.
* `order_run`, `list_serves`. With silent blocks, a fixed list of pushes serves all tool boxes on the
  same parts exactly when it contains every order of the parts.
* `tries_needed`, `tries_enough`. With felt blocks 1 + 2 + ... + n pushes find all n parts of every
  tool box, and no plan does better.
* `half_way`. Drop with a warning. If every one-way push can first be made half way, warns there when
  the full push would be a trap, and can be taken back, then the box is fair.

How the proofs work. A plan for a set of states is the same as a proof that the set is good. The
program stops in time because every round that finds something adds one of 2^N sets. One list serves
many starts because one appends a way to the goal for one start after the other. Two pushes that do
not compete can be exchanged, and this carries a win past a wrong push.

What was known. The test is the usual search through sets of possible states for games with hidden
states. Boxes in which finds are never lost are the antimatroids of B. Korte, L. Lovasz and
R. Schrader, Greedoids, 1991. Pushes that do not compete are the persistent systems of R. M. Keller
and of L. H. Landweber and E. L. Robertson, 1978. The lists that contain every order are
https://oeis.org/A062714. The box without traps is the subject of the file on hidden play, and only
what is needed is proved here again. For the stuck sets, the windows and the half way rule in this
form no earlier result was found in a short search.

What is not covered. Boxes have finitely many states, except where a list of starts is given. Nothing
is said about the force of a push, about chance, or about parts that move on their own. How hard it
is to find the fewest windows is in the note and not in this file.
-/
namespace FairBoxes

open HiddenPlay

variable {S M O A : Type}

/-! ### A. The test for a fair box -/

/-- The states that are still possible after the push `m` and the answer `a`. -/
def after (B : Hidden S M O) (answer : M → S → A) (m : M) (a : A) (K : S → Prop) : S → Prop :=
  fun t => ∃ s, K s ∧ answer m s = a ∧ B.step m s = t

/-- The player can surely win when all he knows is that the state lies in `K`. Either every state
in `K` is at the goal, or there is a push after which he can surely win whatever the answer is. -/
inductive Sure (B : Hidden S M O) (answer : M → S → A) (goal : S → Prop) : (S → Prop) → Prop where
  | done {K : S → Prop} : (∀ s, K s → goal s) → Sure B answer goal K
  | push {K : S → Prop} (m : M) :
      (∀ a, Sure B answer goal (after B answer m a K)) → Sure B answer goal K

/-- A box is fair when some plan reaches the goal from every state in `start`. -/
def Fair (B : Hidden S M O) (answer : M → S → A) (start goal : S → Prop) : Prop :=
  ∃ f, Wins B answer start goal f

variable {B : Hidden S M O} {answer : M → S → A} {start goal : S → Prop}

/-- `Sure` says exactly that one plan wins from all states in `K`. -/
theorem sure_iff {K : S → Prop} :
    Sure B answer goal K ↔ ∃ p : Plan M A, ∀ s, K s → goal (p.last B answer s) := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨.stop, h⟩
    | push m _ ih =>
      obtain ⟨next, hn⟩ := Classical.axiomOfChoice ih
      exact ⟨.push m next, fun s hs => hn _ _ ⟨s, hs, rfl, rfl⟩⟩
  · rintro ⟨p, h⟩
    induction p generalizing K with
    | stop => exact .done h
    | push m next ih =>
      refine .push m fun a => ih a ?_
      rintro t ⟨s, hs, rfl, rfl⟩
      exact h s hs

/-- **The fairness test.** A box is fair exactly when the player can surely win from every set of
starts that look alike. -/
theorem fair_iff : Fair B answer start goal ↔
    ∀ o, Sure B answer goal (fun s => start s ∧ B.see s = o) := by
  constructor
  · rintro ⟨f, h⟩ o
    exact sure_iff.2 ⟨f o, fun s hs => by have := h s hs.1; rw [hs.2] at this; exact this⟩
  · intro h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun o => sure_iff.1 (h o)
    exact ⟨f, fun s hs => hf _ s ⟨hs, rfl⟩⟩

/-- A family of sets of states that keeps the player from winning. No set of the family lies inside
the goal, and after every push some answer leads to a set of the family again. -/
def Hopeless (B : Hidden S M O) (answer : M → S → A) (goal : S → Prop)
    (F : (S → Prop) → Prop) : Prop :=
  ∀ K, F K → (∃ s, K s ∧ ¬ goal s) ∧ ∀ m, ∃ a, F (after B answer m a K)

/-- **The proof of failure.** There is no sure win from `K` exactly when `K` lies in a hopeless
family. -/
theorem not_sure_iff {K : S → Prop} :
    ¬ Sure B answer goal K ↔ ∃ F, Hopeless B answer goal F ∧ F K := by
  constructor
  · intro h
    refine ⟨fun K => ¬ Sure B answer goal K, fun K hK => ⟨?_, fun m => ?_⟩, h⟩
    · exact Classical.byContradiction fun no => hK (.done fun s hs =>
        Classical.byContradiction fun ng => no ⟨s, hs, ng⟩)
    · exact Classical.byContradiction fun no => hK (.push m fun a =>
        Classical.byContradiction fun ng => no ⟨a, ng⟩)
  · rintro ⟨F, hF, hK⟩ h
    induction h with
    | done h => obtain ⟨⟨s, hs, ng⟩, _⟩ := hF _ hK; exact ng (h s hs)
    | push m _ ih => obtain ⟨a, ha⟩ := (hF _ hK).2 m; exact ih a ha

/-- Knowing more never hurts. -/
theorem Sure.mono {K C : S → Prop} (h : Sure B answer goal K) (sub : ∀ s, C s → K s) :
    Sure B answer goal C := by
  obtain ⟨p, hp⟩ := sure_iff.1 h
  exact sure_iff.2 ⟨p, fun s hs => hp s (sub s hs)⟩

/-! ### The test as a program, with its running time in rounds -/

section Program

variable [DecidableEq S] [DecidableEq A]
variable (B) (answer) (goalB : S → Bool) (states : List S) (pushes : List M) (answers : List A)

/-- `after` for sets that are given by a yes or no for every state. -/
def afterB (m : M) (a : A) (K : S → Bool) : S → Bool := fun t =>
  states.any fun s => K s && (decide (answer m s = a) && decide (B.step m s = t))

/-- Can the player surely win with at most `n` pushes? -/
def test : Nat → (S → Bool) → Bool
  | 0, K => states.all fun s => !K s || goalB s
  | n+1, K => (states.all fun s => !K s || goalB s) ||
      pushes.any fun m => answers.all fun a => test n (afterB B answer states m a K)

variable {B answer goalB states pushes answers}
variable (hS : ∀ s, s ∈ states) (hM : ∀ m, m ∈ pushes) (hA : ∀ a, a ∈ answers)

include hS in
omit [DecidableEq S] in
theorem done_iff {K : S → Bool} :
    (states.all fun s => !K s || goalB s) = true ↔ ∀ s, K s = true → goalB s = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hs
    cases h s (hS s) with
    | inl h => rw [hs] at h; cases h
    | inr h => exact h
  · intro h s _
    cases e : K s with
    | false => exact .inl rfl
    | true => exact .inr (h s e)

include hS in
theorem afterB_iff {m : M} {a : A} {K : S → Bool} {t : S} :
    afterB B answer states m a K t = true ↔ after B answer m a (fun s => K s = true) t := by
  simp only [afterB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, hS s, h⟩⟩

include hS hM hA in
/-- After `n` rounds the program has found exactly the sets from which some plan surely wins with
at most `n` pushes. So it also finds the fewest pushes. -/
theorem test_iff (n : Nat) (K : S → Bool) :
    test B answer goalB states pushes answers n K = true ↔
      ∃ p : Plan M A, ∀ s, K s = true →
        goalB (p.last B answer s) = true ∧ p.cost B answer s ≤ n := by
  induction n generalizing K with
  | zero =>
    rw [test, done_iff hS]
    constructor
    · exact fun h => ⟨.stop, fun s hs => ⟨h s hs, Nat.le_refl _⟩⟩
    · rintro ⟨p, h⟩ s hs
      cases p with
      | stop => exact (h s hs).1
      | push m next => exact absurd (h s hs).2 (by simp [Plan.cost])
  | succ n ih =>
    rw [test, Bool.or_eq_true, done_iff hS]
    simp only [List.any_eq_true, List.all_eq_true]
    constructor
    · rintro (h | ⟨m, _, h⟩)
      · exact ⟨.stop, fun s hs => ⟨h s hs, Nat.zero_le _⟩⟩
      · obtain ⟨next, hn⟩ := Classical.axiomOfChoice fun a => (ih _).1 (h a (hA a))
        refine ⟨.push m next, fun s hs => ?_⟩
        have := hn (answer m s) (B.step m s) ((afterB_iff hS).2 ⟨s, hs, rfl, rfl⟩)
        exact ⟨this.1, Nat.succ_le_succ this.2⟩
    · rintro ⟨p, h⟩
      cases p with
      | stop => exact .inl fun s hs => (h s hs).1
      | push m next =>
        refine .inr ⟨m, hM m, fun a _ => (ih _).2 ⟨next a, fun t ht => ?_⟩⟩
        obtain ⟨s, hs, rfl, rfl⟩ := (afterB_iff hS).1 ht
        exact ⟨(h s hs).1, Nat.le_of_succ_le_succ (h s hs).2⟩

/-- All parts of a list, as lists. There are `2 ^ length` of them. -/
def parts : List S → List (List S)
  | [] => [[]]
  | s :: l => parts l ++ (parts l).map (s :: ·)

omit [DecidableEq S] in
theorem parts_length : ∀ l : List S, (parts l).length = 2 ^ l.length
  | [] => rfl
  | s :: l => by
    simp only [parts, List.length_append, List.length_map, parts_length l, List.length_cons,
      Nat.pow_succ]
    omega

omit [DecidableEq S] in
theorem filter_parts (K : S → Bool) : ∀ l : List S, l.filter K ∈ parts l
  | [] => List.mem_singleton.2 rfl
  | s :: l => by
    have h := filter_parts K l
    cases e : K s with
    | true =>
      rw [List.filter_cons_of_pos e]
      exact List.mem_append.2 (.inr (List.mem_map.2 ⟨_, h, rfl⟩))
    | false =>
      rw [List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]
      exact List.mem_append.2 (.inl h)

theorem count_le {X : Type} {p q : X → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List X, (l.filter p).length ≤ (l.filter q).length ∧
      ((l.filter p).length = (l.filter q).length → ∀ x ∈ l, p x = q x)
  | [] => ⟨Nat.le_refl _, fun _ _ h => nomatch h⟩
  | x :: l => by
    have ih := count_le h l
    cases ep : p x with
    | true =>
      have eq := h x ep
      rw [List.filter_cons_of_pos ep, List.filter_cons_of_pos eq]
      refine ⟨Nat.succ_le_succ ih.1, fun e y hy => ?_⟩
      cases List.mem_cons.1 hy with
      | inl e => rw [e, ep, eq]
      | inr hy => exact ih.2 (Nat.succ.inj e) y hy
    | false =>
      rw [List.filter_cons_of_neg (by rw [ep]; exact Bool.false_ne_true)]
      cases eq : q x with
      | true =>
        rw [List.filter_cons_of_pos eq]
        refine ⟨Nat.le_succ_of_le ih.1, fun e => absurd ih.1 ?_⟩
        rw [e]
        exact Nat.not_succ_le_self _
      | false =>
        rw [List.filter_cons_of_neg (by rw [eq]; exact Bool.false_ne_true)]
        refine ⟨ih.1, fun e y hy => ?_⟩
        cases List.mem_cons.1 hy with
        | inl e => rw [e, ep, eq]
        | inr hy => exact ih.2 e y hy

theorem test_step (n : Nat) (K : S → Bool)
    (h : test B answer goalB states pushes answers n K = true) :
    test B answer goalB states pushes answers (n+1) K = true := by
  induction n generalizing K with
  | zero => rw [test, Bool.or_eq_true]; exact .inl h
  | succ n ih =>
    rw [test, Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    simp only [List.any_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨m, hm, h⟩ := h
    exact ⟨m, hm, fun a ha => ih _ (h a ha)⟩

/-- Once a round finds nothing new, no later round does. -/
theorem test_stable {n : Nat} (h : ∀ K, test B answer goalB states pushes answers (n+1) K =
      test B answer goalB states pushes answers n K) (k : Nat) (K : S → Bool) :
    test B answer goalB states pushes answers (n+k) K =
      test B answer goalB states pushes answers n K := by
  have next : ∀ k K, test B answer goalB states pushes answers (n+k+1) K =
      test B answer goalB states pushes answers (n+k) K := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro K
      have e : (fun m => answers.all fun a => test B answer goalB states pushes answers (n+k+1)
            (afterB B answer states m a K)) =
          fun m => answers.all fun a => test B answer goalB states pushes answers (n+k)
            (afterB B answer states m a K) := by
        funext m
        congr 1
        funext a
        exact ih _
      show test B answer goalB states pushes answers (n+k+1+1) K =
        test B answer goalB states pushes answers (n+k+1) K
      rw [test, e, ← test]
  induction k with
  | zero => rfl
  | succ k ih => exact (next k K).trans ih

include hS in
/-- At most `2 ^ N` rounds find something new, when the box has `N` states. -/
theorem test_enough (k : Nat) (K : S → Bool) :
    test B answer goalB states pushes answers (2 ^ states.length + k) K =
      test B answer goalB states pushes answers (2 ^ states.length) K := by
  let W (n : Nat) (l : List S) := test B answer goalB states pushes answers n fun s => decide (s ∈ l)
  let c (n : Nat) := ((parts states).filter (W n)).length
  have small : ∀ n, c n ≤ 2 ^ states.length := fun n => by
    rw [← parts_length]; exact List.length_filter_le _ _
  have same : ∀ n, c n = c (n+1) → ∀ K, test B answer goalB states pushes answers (n+1) K =
      test B answer goalB states pushes answers n K := by
    intro n e K
    have h := (count_le (p := W n) (q := W (n+1)) (fun l => test_step n _) (parts states)).2 e _
      (filter_parts K states)
    have eK : (fun s => decide (s ∈ states.filter K)) = K := by
      funext s
      cases e : K s with
      | true => exact decide_eq_true (List.mem_filter.2 ⟨hS s, e⟩)
      | false => exact decide_eq_false fun h => by rw [(List.mem_filter.1 h).2] at e; cases e
    simp only [W] at h
    rw [eK] at h
    exact h.symm
  have key : ∀ n, (∃ j, j < n ∧ ∀ K, test B answer goalB states pushes answers (j+1) K =
      test B answer goalB states pushes answers j K) ∨ n ≤ c n := by
    intro n
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with ⟨j, hj, h⟩ | h
      · exact .inl ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · have le := (count_le (p := W n) (q := W (n+1)) (fun l => test_step n _) (parts states)).1
        rcases Nat.lt_or_eq_of_le le with lt | e
        · exact .inr (Nat.lt_of_le_of_lt h lt)
        · exact .inl ⟨n, Nat.lt_succ_self _, same n e⟩
  rcases key (2 ^ states.length + 1) with ⟨j, hj, h⟩ | h
  · have h1 := test_stable h (2 ^ states.length - j + k) K
    have h2 := test_stable h (2 ^ states.length - j) K
    have le := Nat.le_of_lt_succ hj
    rw [show j + (2 ^ states.length - j + k) = 2 ^ states.length + k by omega] at h1
    rw [show j + (2 ^ states.length - j) = 2 ^ states.length by omega] at h2
    rw [h1, h2]
  · exact absurd (Nat.le_trans h (small _)) (Nat.not_succ_le_self _)

include hS hM hA in
/-- **The test is right.** For a box with `N` states the program with `2 ^ N` rounds says yes
exactly when the player can surely win. -/
theorem test_right (K : S → Bool) :
    test B answer goalB states pushes answers (2 ^ states.length) K = true ↔
      Sure B answer (fun s => goalB s = true) (fun s => K s = true) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (test_iff hS hM hA _ _).1 h
    exact sure_iff.2 ⟨p, fun s hs => (hp s hs).1⟩
  · intro h
    have : ∀ K' : S → Prop, Sure B answer (fun s => goalB s = true) K' → ∀ K : S → Bool,
        (∀ s, K s = true → K' s) → ∃ n, test B answer goalB states pushes answers n K = true := by
      intro K' h
      induction h with
      | done h => exact fun K e => ⟨0, (done_iff hS).2 fun s hs => h s (e s hs)⟩
      | push m _ ih =>
        intro K e
        have h1 : ∀ a, ∃ n, test B answer goalB states pushes answers n
            (afterB B answer states m a K) = true := fun a => ih a _ fun t ht => by
          obtain ⟨s, hs, h⟩ := (afterB_iff hS).1 ht
          exact ⟨s, e s hs, h⟩
        have up : ∀ n k K, test B answer goalB states pushes answers n K = true →
            test B answer goalB states pushes answers (n+k) K = true := by
          intro n k K h
          induction k with
          | zero => exact h
          | succ k ih => exact test_step _ _ ih
        have h2 : ∀ l : List A, ∃ n, ∀ a ∈ l, test B answer goalB states pushes answers n
            (afterB B answer states m a K) = true := by
          intro l
          induction l with
          | nil => exact ⟨0, fun _ h => nomatch h⟩
          | cons a l ihl =>
            obtain ⟨n, hn⟩ := ihl
            obtain ⟨k, hk⟩ := h1 a
            refine ⟨n+k, fun b hb => ?_⟩
            cases List.mem_cons.1 hb with
            | inl e => rw [e, Nat.add_comm]; exact up _ _ _ hk
            | inr hb => exact up _ _ _ (hn b hb)
        obtain ⟨n, hn⟩ := h2 answers
        refine ⟨n+1, ?_⟩
        rw [test, Bool.or_eq_true]
        refine .inr ?_
        simp only [List.any_eq_true, List.all_eq_true]
        exact ⟨m, hM m, hn⟩
    obtain ⟨n, hn⟩ := this _ h K fun _ h => h
    have up : ∀ k, test B answer goalB states pushes answers (n+k) K = true := by
      intro k
      induction k with
      | zero => exact hn
      | succ k ih => exact test_step _ _ ih
    rw [← test_enough hS n, Nat.add_comm]
    exact up _

end Program

/-! ### B. Careful play when the look warns -/

/-- From this state the goal can be reached with at most `n` pushes. -/
def Within (B : Hidden S M O) (goal : S → Prop) (n : Nat) (s : S) : Prop :=
  ∃ w : List M, w.length ≤ n ∧ goal (B.run w s)

/-- The goal can still be reached. -/
def Alive (B : Hidden S M O) (goal : S → Prop) (s : S) : Prop := ∃ w : List M, goal (B.run w s)

/-- This push spoils the box: the goal could be reached before and can't be reached after it. -/
def Trap (B : Hidden S M O) (goal : S → Prop) (m : M) (s : S) : Prop :=
  Alive B goal s ∧ ¬ Alive B goal (B.step m s)

theorem alive_back {m : M} {s : S} (h : Alive B goal (B.step m s)) : Alive B goal s := by
  obtain ⟨w, hw⟩ := h; exact ⟨m :: w, hw⟩

/-- The state after a list of pushes when `next m s` is the state after one push. -/
def runs (next : M → S → S) : List M → S → S
  | [], s => s
  | m :: w, s => runs next w (next m s)

theorem runs_append (next : M → S → S) : ∀ (u v : List M) (s : S),
    runs next (u ++ v) s = runs next v (runs next u s)
  | [], _, _ => rfl
  | m :: u, v, s => runs_append next u v (next m s)

theorem run_append (B : Hidden S M O) : ∀ (u v : List M) (s : S),
    B.run (u ++ v) s = B.run v (B.run u s)
  | [], _, _ => rfl
  | m :: u, v, s => run_append B u v (B.step m s)

/-- One list for all starts. If good states stay good and each of them can reach the goal with `D`
pushes, then one list passes through the goal from every state of a given list. -/
theorem collect {next : M → S → S} {Good : S → Prop} {D : Nat}
    (keep : ∀ m s, Good s → Good (next m s))
    (reach : ∀ s, Good s → ∃ w : List M, w.length ≤ D ∧ goal (runs next w s)) :
    ∀ L : List S, (∀ s ∈ L, Good s) → ∃ w : List M, w.length ≤ L.length * D ∧
      ∀ s ∈ L, ∃ u v, w = u ++ v ∧ goal (runs next u s)
  | [], _ => ⟨[], Nat.zero_le _, fun _ h => nomatch h⟩
  | s :: L, h => by
    obtain ⟨w, hw, all⟩ := collect keep reach L fun t ht => h t (.tail _ ht)
    have good : ∀ (w : List M) t, Good t → Good (runs next w t) := by
      intro w
      induction w with
      | nil => exact fun _ h => h
      | cons m _ ih => exact fun t ht => ih _ (keep m t ht)
    obtain ⟨v, hv, g⟩ := reach _ (good w s (h s (.head _)))
    refine ⟨w ++ v, ?_, fun t ht => ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]; exact Nat.add_le_add hw hv
    · cases ht with
      | head => exact ⟨w ++ v, [], (List.append_nil _).symm, by rw [runs_append]; exact g⟩
      | tail _ ht =>
        obtain ⟨u, v', e, g⟩ := all t ht
        exact ⟨u, v' ++ v, by rw [e, List.append_assoc], g⟩

/-- Follow a list, leave out every push that the look warns of, and stop when the goal is seen. -/
def follow (look : A → O) (seen : O → Bool) (skip : O → M → Bool) : List M → O → Plan M A
  | [], _ => .stop
  | m :: w, o => if seen o then .stop else if skip o m then follow look seen skip w o else
      .push m fun a => follow look seen skip w (look a)

/-- **The warning rule.** Call some states good. At a good state the look warns of every push that
leads out of the good states, and the other pushes are enough to reach the goal with at most `D`
of them. Then one list of at most `N * D` pushes wins from all `N` starts, when the player leaves
out the pushes that the look warns of. Blocked pushes may be silent. -/
theorem warned {look : A → O} (hlook : ∀ m s, look (answer m s) = B.see (B.step m s))
    {seen : O → Bool} {skip : O → M → Bool} {Good : S → Prop} {D : Nat}
    (hseen : ∀ s, seen (B.see s) = true ↔ goal s)
    (keep : ∀ m s, Good s → skip (B.see s) m = false → Good (B.step m s))
    (reach : ∀ s, Good s → ∃ w : List M, w.length ≤ D ∧
      goal (runs (fun m s => if skip (B.see s) m then s else B.step m s) w s))
    (L : List S) (hL : ∀ s ∈ L, Good s) :
    ∃ w : List M, w.length ≤ L.length * D ∧ ∀ s ∈ L,
      goal ((follow look seen skip w (B.see s)).last B answer s) ∧
      (follow look seen skip w (B.see s)).cost B answer s ≤ w.length := by
  obtain ⟨w, hw, all⟩ := collect (next := fun m s => if skip (B.see s) m then s else B.step m s)
    (Good := Good) (goal := goal) (D := D) (by
      intro m s h
      show Good (if _ then _ else _)
      cases e : skip (B.see s) m with
      | true => exact h
      | false => exact keep m s h e) reach L hL
  refine ⟨w, hw, fun s hs => ?_⟩
  obtain ⟨u, v, e, g⟩ := all s hs
  clear all hs
  rw [e]
  clear e hw w
  induction u generalizing s with
  | nil =>
    have : ∀ v : List M, follow look seen skip v (B.see s) = (.stop : Plan M A) := by
      intro v
      cases v with
      | nil => rfl
      | cons m v => rw [follow, if_pos ((hseen s).2 g)]
    rw [List.nil_append, this]
    exact ⟨g, Nat.zero_le _⟩
  | cons m u ih =>
    rw [List.cons_append, follow]
    by_cases h1 : seen (B.see s) = true
    · rw [if_pos h1]; exact ⟨(hseen s).1 h1, Nat.zero_le _⟩
    · rw [if_neg h1]
      by_cases h2 : skip (B.see s) m = true
      · rw [if_pos h2]
        have g' := g
        simp only [runs, if_pos h2] at g'
        exact ⟨(ih s g').1, Nat.le_succ_of_le (ih s g').2⟩
      · rw [if_neg h2]
        have g' := g
        simp only [runs, if_neg h2] at g'
        have := ih _ g'
        simp only [Plan.last, Plan.cost, hlook]
        exact ⟨this.1, Nat.succ_le_succ this.2⟩

/-- The special case in which the look warns exactly of the traps. -/
theorem traps_marked {look : A → O} (hlook : ∀ m s, look (answer m s) = B.see (B.step m s))
    {seen : O → Bool} {skip : O → M → Bool} {D : Nat}
    (hseen : ∀ s, seen (B.see s) = true ↔ goal s)
    (marks : ∀ m s, Alive B goal s → (skip (B.see s) m = true ↔ Trap B goal m s))
    (short : ∀ s, Alive B goal s → Within B goal D s)
    (L : List S) (hL : ∀ s ∈ L, Alive B goal s) :
    ∃ w : List M, w.length ≤ L.length * D ∧ ∀ s ∈ L,
      goal ((follow look seen skip w (B.see s)).last B answer s) ∧
      (follow look seen skip w (B.see s)).cost B answer s ≤ w.length := by
  refine warned hlook hseen (Good := Alive B goal) (fun m s h e => ?_) (fun s h => ?_) L hL
  · exact Classical.byContradiction fun no => by
      rw [(marks m s h).2 ⟨h, no⟩] at e; cases e
  · obtain ⟨w, hw, g⟩ := short s h
    refine ⟨w, hw, ?_⟩
    clear hw h
    induction w generalizing s with
    | nil => exact g
    | cons m w ih =>
      have e : ¬ skip (B.see s) m = true := fun e =>
        ((marks m s ⟨_, g⟩).1 e).2 ⟨w, g⟩
      simp only [runs, if_neg e]
      exact ih _ g

/-- The box without a reachable trap. -/
def NoTrap (B : Hidden S M O) (start goal : S → Prop) : Prop :=
  ∀ w s, start s → Alive B goal (B.run w s)

/-- All answers during a list of pushes. -/
def hist (B : Hidden S M O) (answer : M → S → A) : List M → S → List A
  | [], _ => []
  | m :: w, s => answer m s :: hist B answer w (B.step m s)

/-- The states that are still possible after the pushes `w`, when `s` was the start. -/
def possible (B : Hidden S M O) (answer : M → S → A) (start : S → Prop) (w : List M) (s : S) :
    S → Prop :=
  fun t => ∃ r, start r ∧ B.see r = B.see s ∧ hist B answer w r = hist B answer w s ∧ B.run w r = t

open Classical in
/-- **Never spoiled means no trap.** After every play, however careless, the player can still surely
win if and only if no trap can be reached. So a box with traps can at best be fair to careful
players. (That a box without traps is fair is the main theorem on hidden boxes. It is proved here
again in a few lines so that the file can be read alone.) -/
theorem never_spoiled {look : A → O} (hlook : ∀ m s, look (answer m s) = B.see (B.step m s))
    {seen : O → Bool} (hseen : ∀ s, seen (B.see s) = true ↔ goal s)
    (states : List S) (hS : ∀ s, s ∈ states) :
    (∀ w s, start s → Sure B answer goal (possible B answer start w s)) ↔
      NoTrap B start goal := by
  have alive : ∀ (p : Plan M A) t, goal (p.last B answer t) → Alive B goal t := by
    intro p
    induction p with
    | stop => exact fun t h => ⟨[], h⟩
    | push m next ih => exact fun t h => alive_back (ih _ _ h)
  constructor
  · intro h w s hs
    obtain ⟨p, hp⟩ := sure_iff.1 (h w s hs)
    exact alive p _ (hp _ ⟨s, hs, rfl, rfl, rfl⟩)
  · intro h w s _
    let Good : S → Prop := fun t => ∃ r v, start r ∧ B.run v r = t
    have good : ∀ t, Good t → Alive B goal t := by
      rintro t ⟨r, v, hr, rfl⟩; exact h v r hr
    have bound : ∀ l : List S, ∃ D, ∀ t ∈ l, Good t → Within B goal D t := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons t l ih =>
        obtain ⟨D, hD⟩ := ih
        by_cases ht : Good t
        · obtain ⟨v, hv⟩ := good t ht
          refine ⟨D + v.length, fun x hx gx => ?_⟩
          cases hx with
          | head => exact ⟨v, Nat.le_add_left _ _, hv⟩
          | tail _ hx =>
            obtain ⟨u, hu, g⟩ := hD x hx gx
            exact ⟨u, Nat.le_trans hu (Nat.le_add_right _ _), g⟩
        · refine ⟨D, fun x hx gx => ?_⟩
          cases hx with
          | head => exact absurd gx ht
          | tail _ hx => exact hD x hx gx
    obtain ⟨D, hD⟩ := bound states
    obtain ⟨v, _, all⟩ := warned hlook hseen (skip := fun _ _ => false) (Good := Good) (D := D)
      (by
        rintro m t ⟨r, v, hr, rfl⟩ _
        exact ⟨r, v ++ [m], hr, by rw [run_append]; rfl⟩)
      (by
        intro t ht
        obtain ⟨u, hu, g⟩ := hD t (hS t) ht
        refine ⟨u, hu, ?_⟩
        clear hu ht
        induction u generalizing t with
        | nil => exact g
        | cons m u ih => exact ih _ g)
      (states.filter fun t => decide (Good t)) (by
        intro t ht; exact of_decide_eq_true (List.mem_filter.1 ht).2)
    have same : ∀ (w : List M) r r', B.see r = B.see r' → hist B answer w r = hist B answer w r' →
        B.see (B.run w r) = B.see (B.run w r') := by
      intro w
      induction w with
      | nil => exact fun _ _ h _ => h
      | cons m w ih =>
        intro r r' _ e
        have e1 : answer m r = answer m r' := (List.cons.inj e).1
        exact ih _ _ (by rw [← hlook, ← hlook, e1]) (List.cons.inj e).2
    refine sure_iff.2 ⟨follow look seen (fun _ _ => false) v (B.see (B.run w s)), ?_⟩
    rintro t ⟨r, hr, e1, e2, rfl⟩
    rw [← same w r s e1 e2]
    exact (all _ (List.mem_filter.2 ⟨hS _, decide_eq_true ⟨r, w, hr, rfl⟩⟩)).1

/-! ### C. Stuck sets -/

/-- No push of the list leads to a state from which the goal can't be reached. -/
def Careful (B : Hidden S M O) (goal : S → Prop) : List M → S → Prop
  | [], _ => True
  | m :: w, s => Alive B goal (B.step m s) ∧ Careful B goal w (B.step m s)

/-- A set of states is stuck when careful play tells the player nothing and does not win. Every list
of pushes that is careful for all states of the set gives the same answers for all of them and
leaves one of them away from the goal. -/
def Stuck (B : Hidden S M O) (answer : M → S → A) (goal : S → Prop) (C : S → Prop) : Prop :=
  (∃ s, C s) ∧ ∀ w, (∀ s, C s → Careful B goal w s) →
    (∀ s t, C s → C t → hist B answer w s = hist B answer w t) ∧ ∃ s, C s ∧ ¬ goal (B.run w s)

/-- All states of the set look the same. -/
def Alike (B : Hidden S M O) (C : S → Prop) : Prop := ∀ s t, C s → C t → B.see s = B.see t

/-- Every push that is not a trap can be taken back. The final push into the goal is excepted. -/
def TakeBack (B : Hidden S M O) (goal : S → Prop) : Prop :=
  ∃ back : M → M, ∀ m s t, B.go m s = some t → Alive B goal t → ¬ goal t → B.go (back m) t = some s

theorem alive_of_sure {K : S → Prop} (h : Sure B answer goal K) : ∀ s, K s → Alive B goal s := by
  induction h with
  | done h => exact fun s hs => ⟨[], h s hs⟩
  | push m _ ih => exact fun s hs => alive_back (ih _ _ ⟨s, hs, rfl, rfl⟩)

/-- From a stuck set there is no sure win. This needs no further condition. -/
theorem stuck_not_sure {K : S → Prop} (h : Sure B answer goal K) : ¬ Stuck B answer goal K := by
  induction h with
  | done h => rintro ⟨_, hw⟩; obtain ⟨_, s, hs, ng⟩ := hw [] fun _ _ => trivial; exact ng (h s hs)
  | push m h ih =>
    rintro ⟨⟨s0, h0⟩, hw⟩
    have safe : ∀ s, _ → Alive B goal (B.step m s) := fun s hs =>
      alive_of_sure (h _) _ ⟨s, hs, rfl, rfl⟩
    have same : ∀ s, _ → answer m s = answer m s0 := fun s hs =>
      (List.cons.inj ((hw [m] fun s hs => ⟨safe s hs, trivial⟩).1 s s0 hs h0)).1
    refine ih (answer m s0) ⟨⟨_, s0, h0, rfl, rfl⟩, fun w careful => ?_⟩
    obtain ⟨e, s, hs, ng⟩ := hw (m :: w) fun s hs =>
      ⟨safe s hs, careful _ ⟨s, hs, same s hs, rfl⟩⟩
    refine ⟨?_, _, ⟨s, hs, same s hs, rfl⟩, ng⟩
    rintro _ _ ⟨s, hs, _, rfl⟩ ⟨t, ht, _, rfl⟩
    exact (List.cons.inj (e s t hs ht)).2

/-- If a careful push leads a set into a stuck set with one answer, the set was stuck before. -/
theorem stuck_back (back : TakeBack B goal) (vis : ∀ s t, B.see s = B.see t → goal s → goal t)
    {C : S → Prop} {m : M} {a : Bool × O} (one : ∀ s, C s → B.feel m s = a)
    (safe : ∀ s, C s → Alive B goal (B.step m s))
    (h : Stuck B B.feel goal (after B B.feel m a C)) : Stuck B B.feel goal C := by
  obtain ⟨⟨_, s0, h0, _, _⟩, hw⟩ := h
  have none_goal : ∀ s, C s → ¬ goal (B.step m s) := by
    intro s hs g
    obtain ⟨_, _, ⟨t, ht, _, rfl⟩, ng⟩ := hw [] fun _ _ => trivial
    refine ng (vis _ _ ?_ g)
    have := (one s hs).trans (one t ht).symm
    exact (Prod.mk.inj this).2
  refine ⟨⟨s0, h0⟩, fun w careful => ?_⟩
  cases ha : a.1 with
  | false =>
    have stay : ∀ s, C s → B.step m s = s := by
      intro s hs
      have : (B.go m s).isSome = false := by rw [← ha, ← one s hs]; rfl
      cases e : B.go m s with
      | none => simp only [Hidden.step, e, Option.getD]
      | some t => rw [e] at this; cases this
    have := hw w (by rintro _ ⟨s, hs, _, rfl⟩; rw [stay s hs]; exact careful s hs)
    refine ⟨fun s t hs ht => this.1 s t ⟨s, hs, one s hs, stay s hs⟩ ⟨t, ht, one t ht, stay t ht⟩, ?_⟩
    obtain ⟨_, _, ⟨s, hs, _, rfl⟩, ng⟩ := this
    rw [stay s hs] at ng
    exact ⟨s, hs, ng⟩
  | true =>
    obtain ⟨bk, hb⟩ := back
    have home : ∀ s, C s → B.go (bk m) (B.step m s) = some s := by
      intro s hs
      have : (B.go m s).isSome = true := by rw [← ha, ← one s hs]; rfl
      cases e : B.go m s with
      | none => rw [e] at this; cases this
      | some t =>
        have et : B.step m s = t := by simp only [Hidden.step, e, Option.getD]
        rw [et]
        exact hb m s t e (et ▸ safe s hs) (et ▸ none_goal s hs)
    have home' : ∀ s, C s → B.step (bk m) (B.step m s) = s := by
      intro s hs; rw [Hidden.step, home s hs]; rfl
    have := hw (bk m :: w) (by
      rintro _ ⟨s, hs, _, rfl⟩
      rw [Careful, home' s hs]
      exact ⟨alive_back (safe s hs), careful s hs⟩)
    constructor
    · intro s t hs ht
      have e := (List.cons.inj (this.1 _ _ ⟨s, hs, one s hs, rfl⟩ ⟨t, ht, one t ht, rfl⟩)).2
      rw [home' s hs, home' t ht] at e
      exact e
    · obtain ⟨_, _, ⟨s, hs, _, rfl⟩, ng⟩ := this
      rw [Hidden.run, home' s hs] at ng
      exact ⟨s, hs, ng⟩

/-- Nothing stuck inside a set, then nothing stuck after a careful push. So careful play in any
order never spoils a fair box. -/
theorem unstuck_after (back : TakeBack B goal) (vis : ∀ s t, B.see s = B.see t → goal s → goal t)
    {K : S → Prop} (free : ∀ C : S → Prop, (∀ s, C s → K s) → ¬ Stuck B B.feel goal C)
    (m : M) (safe : ∀ s, K s → Alive B goal (B.step m s)) (a : Bool × O) :
    ∀ C : S → Prop, (∀ s, C s → after B B.feel m a K s) → ¬ Stuck B B.feel goal C := by
  intro C sub stuck
  refine free (fun s => K s ∧ B.feel m s = a ∧ C (B.step m s)) (fun s hs => hs.1)
    (stuck_back back vis (m := m) (a := a) (fun s hs => hs.2.1) (fun s hs => safe s hs.1) ?_)
  have e : after B B.feel m a (fun s => K s ∧ B.feel m s = a ∧ C (B.step m s)) = C := by
    funext t
    refine propext ⟨?_, fun ht => ?_⟩
    · rintro ⟨s, ⟨_, _, hs⟩, _, rfl⟩; exact hs
    · obtain ⟨s, hs, e, rfl⟩ := sub t ht
      exact ⟨s, ⟨hs, e, ht⟩, e, rfl⟩
  rw [e]; exact stuck

open Classical in
theorem unstuck_sure (back : TakeBack B goal) (vis : ∀ s t, B.see s = B.see t → goal s → goal t)
    (n : Nat) : ∀ L : List S, L.length ≤ n →
    (∀ C : S → Prop, (∀ s, C s → s ∈ L) → ¬ Stuck B B.feel goal C) →
    Sure B B.feel goal (fun s => s ∈ L) := by
  induction n with
  | zero =>
    intro L hL _
    cases L with
    | nil => exact .done fun _ h => nomatch h
    | cons s L => exact absurd hL (Nat.not_succ_le_zero _)
  | succ n outer =>
    intro L hL free
    by_cases ne : ∃ s, s ∈ L
    case neg => exact .done fun s hs => absurd ⟨s, hs⟩ ne
    have : ∃ w, (∀ s, s ∈ L → Careful B goal w s) ∧
        ((∃ s t, s ∈ L ∧ t ∈ L ∧ hist B B.feel w s ≠ hist B B.feel w t) ∨
          ∀ s, s ∈ L → goal (B.run w s)) := by
      refine Classical.byContradiction fun no => free (· ∈ L) (fun _ h => h) ⟨ne, fun w careful => ?_⟩
      constructor
      · exact fun s t hs ht => Classical.byContradiction fun d =>
          no ⟨w, careful, .inl ⟨s, t, hs, ht, d⟩⟩
      · refine Classical.byContradiction fun d => no ⟨w, careful, .inr fun s hs => ?_⟩
        exact Classical.byContradiction fun ng => d ⟨s, hs, ng⟩
    obtain ⟨w, careful, good⟩ := this
    clear ne
    induction w generalizing L with
    | nil =>
      refine .done fun s hs => ?_
      rcases good with ⟨_, _, _, _, d⟩ | g
      · exact absurd rfl d
      · exact g s hs
    | cons m w inner =>
      refine .push m fun a => ?_
      let F := L.filter fun s => decide (B.feel m s = a)
      let L' := F.map (B.step m)
      have mem : ∀ t, after B B.feel m a (fun s => s ∈ L) t ↔ t ∈ L' := by
        intro t
        constructor
        · rintro ⟨s, hs, e, rfl⟩
          exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, decide_eq_true e⟩, rfl⟩
        · intro ht
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
          exact ⟨s, (List.mem_filter.1 hs).1, of_decide_eq_true (List.mem_filter.1 hs).2, rfl⟩
      have free' : ∀ C : S → Prop, (∀ s, C s → s ∈ L') → ¬ Stuck B B.feel goal C :=
        fun C hC => unstuck_after back vis free m (fun s hs => (careful s hs).1) a C
          fun s hs => (mem s).2 (hC s hs)
      have e : after B B.feel m a (fun s => s ∈ L) = fun s => s ∈ L' :=
        funext fun t => propext (mem t)
      rw [e]
      have len : L'.length = F.length := List.length_map _ _
      have le : F.length ≤ L.length := List.length_filter_le _ _
      by_cases lt : F.length < L.length
      · exact outer L' (by omega) free'
      · have all : ∀ s ∈ L, B.feel m s = a := by
          have h := (count_le (p := fun s => decide (B.feel m s = a)) (q := fun _ => true)
            (fun _ _ => rfl) L).2 (by
              rw [List.filter_eq_self.2 fun _ _ => rfl]
              exact Nat.le_antisymm le (Nat.le_of_not_lt lt))
          exact fun s hs => of_decide_eq_true (h s hs)
        refine inner L' (by omega) free' ?_ ?_
        · intro t ht
          obtain ⟨s, hs, _, rfl⟩ := (mem t).2 ht
          exact (careful s hs).2
        · rcases good with ⟨s, t, hs, ht, d⟩ | g
          · refine .inl ⟨_, _, (mem _).1 ⟨s, hs, all s hs, rfl⟩, (mem _).1 ⟨t, ht, all t ht, rfl⟩, ?_⟩
            intro e
            exact d (by rw [hist, hist, all s hs, all t ht, e])
          · refine .inr fun t ht => ?_
            obtain ⟨s, hs, _, rfl⟩ := (mem t).2 ht
            exact g s hs

open Classical in
/-- **Stuck sets decide.** The player feels blocked pushes, sees the goal, and every push that is not
a trap can be taken back. Then the box is fair exactly when no set of starts that look alike is
stuck. -/
theorem fair_iff_no_stuck (back : TakeBack B goal)
    (vis : ∀ s t, B.see s = B.see t → goal s → goal t)
    (L : List S) (hL : ∀ s, start s → s ∈ L) :
    Fair B B.feel start goal ↔
      ∀ C : S → Prop, (∀ s, C s → start s) → Alike B C → ¬ Stuck B B.feel goal C := by
  rw [fair_iff]
  constructor
  · intro h C sub alike stuck
    obtain ⟨s0, h0⟩ := stuck.1
    exact stuck_not_sure ((h (B.see s0)).mono fun s hs => ⟨sub s hs, alike s s0 hs h0⟩) stuck
  · intro h o
    have := unstuck_sure back vis _ (L.filter fun s => decide (start s ∧ B.see s = o))
      (Nat.le_refl _) (fun C hC => h C
        (fun s hs => (of_decide_eq_true (List.mem_filter.1 (hC s hs)).2 : _ ∧ _).1)
        (fun s t hs ht =>
          (of_decide_eq_true (List.mem_filter.1 (hC s hs)).2 : _ ∧ _).2.trans
          (of_decide_eq_true (List.mem_filter.1 (hC t ht)).2 : _ ∧ _).2.symm))
    exact this.mono fun s hs => List.mem_filter.2 ⟨hL s hs.1, decide_eq_true hs⟩

open Classical in
/-- **Careful play never spoils.** In such a box, after a push that is surely no trap, the player can
still surely win, whatever the answer was. So no strategy is needed beyond care. -/
theorem careful_never_spoils (back : TakeBack B goal)
    (vis : ∀ s t, B.see s = B.see t → goal s → goal t) (L : List S)
    (h : Sure B B.feel goal (fun s => s ∈ L)) (m : M)
    (safe : ∀ s ∈ L, Alive B goal (B.step m s)) (a : Bool × O) :
    Sure B B.feel goal (after B B.feel m a fun s => s ∈ L) := by
  have free := unstuck_after back vis (K := fun s => s ∈ L)
    (fun C sub stuck => stuck_not_sure (h.mono sub) stuck) m safe a
  have mem : ∀ t, after B B.feel m a (fun s => s ∈ L) t →
      t ∈ (L.filter fun s => decide (B.feel m s = a)).map (B.step m) := by
    rintro _ ⟨s, hs, e, rfl⟩
    exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, decide_eq_true e⟩, rfl⟩
  refine (unstuck_sure back vis _ _ (Nat.le_refl _) fun C hC => free C fun t ht => ?_).mono mem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (hC t ht)
  exact ⟨s, (List.mem_filter.1 hs).1, of_decide_eq_true (List.mem_filter.1 hs).2, rfl⟩

/-! ### D. Windows -/

/-- The box with some windows added. Window `i` shows whether `win i` holds. Only the windows in `W`
are cut into the wall. -/
def withWindows {I : Type} (B : Hidden S M O) (win : I → S → Prop) (W : I → Prop) :
    Hidden S M (O × (I → Prop)) where
  go := B.go
  see s := (B.see s, fun i => W i ∧ win i s)

/-- Window `i` can tell two states of `C` apart after some careful pushes. -/
def Splits {I : Type} (B : Hidden S M O) (goal : S → Prop) (win : I → S → Prop) (i : I)
    (C : S → Prop) : Prop :=
  ∃ w, (∀ s, C s → Careful B goal w s) ∧
    ∃ s t, C s ∧ C t ∧ win i (B.run w s) ∧ ¬ win i (B.run w t)

section Windows

variable {I : Type} {win : I → S → Prop} {W : I → Prop}

theorem windows_run : ∀ (w : List M) (s : S), (withWindows B win W).run w s = B.run w s
  | [], _ => rfl
  | m :: w, s => windows_run w (B.step m s)

theorem windows_alive {s : S} : Alive (withWindows B win W) goal s ↔ Alive B goal s :=
  exists_congr fun w => by rw [windows_run]

theorem windows_careful : ∀ (w : List M) (s : S),
    Careful (withWindows B win W) goal w s ↔ Careful B goal w s
  | [], _ => Iff.rfl
  | m :: w, s => and_congr windows_alive (windows_careful w (B.step m s))

/-- Equal answers with windows are equal answers without them and equal windows all the way. -/
theorem windows_hist : ∀ (w : List M) (s t : S), (∀ i, W i → (win i s ↔ win i t)) →
    (hist (withWindows B win W) (withWindows B win W).feel w s =
        hist (withWindows B win W) (withWindows B win W).feel w t ↔
      hist B B.feel w s = hist B B.feel w t ∧
        ∀ u v, w = u ++ v → ∀ i, W i → (win i (B.run u s) ↔ win i (B.run u t)))
  | [], s, t, h => by
    refine ⟨fun _ => ⟨rfl, fun u v e i hi => ?_⟩, fun _ => rfl⟩
    cases u with
    | nil => exact h i hi
    | cons m u => cases e
  | m :: w, s, t, h => by
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      obtain ⟨e5, e6⟩ := Prod.mk.inj e4
      have win' : ∀ i, W i → (win i (B.step m s) ↔ win i (B.step m t)) := fun i hi => by
        have := (iff_of_eq (congrFun e6 i))
        exact ⟨fun h => (this.1 ⟨hi, h⟩).2, fun h => (this.2 ⟨hi, h⟩).2⟩
      obtain ⟨e7, e8⟩ := (windows_hist w _ _ win').1 e2
      refine ⟨?_, fun u v e i hi => ?_⟩
      · rw [hist, hist, e7]
        congr 1
        exact Prod.ext e3 e5
      · cases u with
        | nil => exact h i hi
        | cons m' u =>
          have e9 := (List.cons.inj e).2
          have e10 := (List.cons.inj e).1
          subst e10
          exact e8 u v e9 i hi
    · rintro ⟨e, all⟩
      obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨e3, e5⟩ := Prod.mk.inj e1
      have win' : ∀ i, W i → (win i (B.step m s) ↔ win i (B.step m t)) := fun i hi =>
        all [m] w rfl i hi
      have e7 := (windows_hist w _ _ win').2 ⟨e2, fun u v e i hi =>
        all (m :: u) v (by rw [e]; rfl) i hi⟩
      have e6 : (fun i => W i ∧ win i (B.step m s)) = fun i => W i ∧ win i (B.step m t) :=
        funext fun i => propext (and_congr_right fun hi => win' i hi)
      show _ :: _ = _ :: _
      congr 1
      exact Prod.ext e3 (Prod.ext e5 e6)

theorem careful_prefix : ∀ (u v : List M) (s : S), Careful B goal (u ++ v) s → Careful B goal u s
  | [], _, _, _ => trivial
  | _ :: u, v, _, h => ⟨h.1, careful_prefix u v _ h.2⟩

/-- **Which windows make the box fair.** The conditions are as in `fair_iff_no_stuck`. A choice of
windows makes the box fair exactly when it contains, for every stuck set of starts that look alike,
a window that can tell two of its states apart. So the fewest windows are a smallest hitting set. -/
theorem windows_iff (back : TakeBack B goal)
    (vis : ∀ s t, B.see s = B.see t → goal s → goal t)
    (L : List S) (hL : ∀ s, start s → s ∈ L) :
    Fair (withWindows B win W) (withWindows B win W).feel start goal ↔
      ∀ C : S → Prop, (∀ s, C s → start s) → Alike B C → Stuck B B.feel goal C →
        ∃ i, W i ∧ Splits B goal win i C := by
  have back' : TakeBack (withWindows B win W) goal := by
    obtain ⟨bk, h⟩ := back
    exact ⟨bk, fun m s t e a => h m s t e (windows_alive.1 a)⟩
  have vis' : ∀ s t, (withWindows B win W).see s = (withWindows B win W).see t → goal s → goal t :=
    fun s t e => vis s t (Prod.mk.inj e).1
  rw [fair_iff_no_stuck back' vis' L hL]
  constructor
  · intro h C sub alike stuck
    refine Classical.byContradiction fun no => ?_
    have quiet : ∀ w, (∀ s, C s → Careful B goal w s) → ∀ s t, C s → C t → ∀ i, W i →
        (win i (B.run w s) ↔ win i (B.run w t)) := by
      intro w careful s t hs ht i hi
      constructor
      · exact fun a => Classical.byContradiction fun b => no ⟨i, hi, w, careful, s, t, hs, ht, a, b⟩
      · exact fun a => Classical.byContradiction fun b => no ⟨i, hi, w, careful, t, s, ht, hs, a, b⟩
    have start' := quiet [] fun _ _ => trivial
    refine h C sub (fun s t hs ht => Prod.ext (alike s t hs ht) (funext fun i =>
      propext (and_congr_right fun hi => start' s t hs ht i hi))) ⟨stuck.1, fun w careful => ?_⟩
    have careful' : ∀ s, C s → Careful B goal w s := fun s hs => (windows_careful w s).1 (careful s hs)
    obtain ⟨e, s, hs, ng⟩ := stuck.2 w careful'
    refine ⟨fun s t hs ht => (windows_hist w s t (start' s t hs ht)).2 ⟨e s t hs ht, ?_⟩,
      s, hs, by rw [windows_run]; exact ng⟩
    intro u v e
    exact quiet u (fun s hs => careful_prefix u v s (e ▸ careful' s hs)) s t hs ht
  · intro h C sub alike stuck
    have start' : ∀ s t, C s → C t → ∀ i, W i → (win i s ↔ win i t) := by
      intro s t hs ht i hi
      have := iff_of_eq (congrFun (Prod.mk.inj (alike s t hs ht)).2 i)
      exact ⟨fun h => (this.1 ⟨hi, h⟩).2, fun h => (this.2 ⟨hi, h⟩).2⟩
    have hist' : ∀ w, (∀ s, C s → Careful B goal w s) → ∀ s t, C s → C t → _ :=
      fun w careful s t hs ht => (windows_hist (B := B) (win := win) (W := W) w s t
        (start' s t hs ht)).1 ((stuck.2 w fun s hs => (windows_careful w s).2 (careful s hs)).1
          s t hs ht)
    obtain ⟨i, hi, w, careful, s, t, hs, ht, a, b⟩ := h C sub
      (fun s t hs ht => (Prod.mk.inj (alike s t hs ht)).1)
      ⟨stuck.1, fun w careful => ⟨fun s t hs ht => (hist' w careful s t hs ht).1, by
        obtain ⟨s, hs, ng⟩ := (stuck.2 w fun s hs => (windows_careful w s).2 (careful s hs)).2
        exact ⟨s, hs, by rw [windows_run] at ng; exact ng⟩⟩⟩
    exact b (((hist' w careful s t hs ht).2 w [] (List.append_nil _).symm i hi).1 a)

end Windows

/-! ### E. Boxes in which finds are never lost -/

theorem run_mono {le : S → S → Prop} (mono : ∀ m s t, le s t → le (B.step m s) (B.step m t)) :
    ∀ (w : List M) (s t : S), le s t → le (B.run w s) (B.run w t)
  | [], _, _, h => h
  | m :: w, _, _, h => run_mono mono w _ _ (mono m _ _ h)

/-- **The growth rule.** Read `le s t` as "in `t` at least as much is found as in `s`". Suppose that no
push loses anything, that more finds never spoil the effect of a push, and that more finds never
spoil the goal. Then the same list that wins now still wins after any push. So there is no trap, and
no push, clever or silly, makes the rest longer. -/
theorem growth {le : S → S → Prop} (gain : ∀ m s, le s (B.step m s))
    (mono : ∀ m s t, le s t → le (B.step m s) (B.step m t))
    (up : ∀ s t, le s t → goal s → goal t) (w : List M) (s : S) (win : goal (B.run w s)) (m : M) :
    goal (B.run w (B.step m s)) :=
  up _ _ (run_mono mono w _ _ (gain m s)) win

theorem growth_no_trap {le : S → S → Prop} (gain : ∀ m s, le s (B.step m s))
    (mono : ∀ m s t, le s t → le (B.step m s) (B.step m t))
    (up : ∀ s t, le s t → goal s → goal t) (m : M) (s : S) : ¬ Trap B goal m s :=
  fun ⟨⟨w, hw⟩, no⟩ => no ⟨w, growth gain mono up w s hw m⟩

/-- Two different pushes compete at a state: both work there, but they can't be made one after the
other in both orders with the same result. -/
def Compete (B : Hidden S M O) (m m' : M) (s : S) : Prop :=
  m ≠ m' ∧ ∃ t t', B.go m s = some t ∧ B.go m' s = some t' ∧
    ¬ ∃ z, B.go m t' = some z ∧ B.go m' t = some z

theorem step_some {m : M} {s t : S} (h : B.go m s = some t) : B.step m s = t := by
  rw [Hidden.step, h]; rfl

theorem step_none {m : M} {s : S} (h : B.go m s = none) : B.step m s = s := by
  rw [Hidden.step, h]; rfl

/-- **Every trap is a wrong choice between two competing pushes.** Suppose that pushes after the win
do not spoil the win. If `w` wins from `s` and `m` is a trap there, then somewhere on the way `w` the
push `m` and the next push of `w` compete. -/
theorem trap_competes (stay : ∀ m s, goal s → goal (B.step m s)) {m : M} :
    ∀ (w : List M) (s : S), goal (B.run w s) → ¬ Alive B goal (B.step m s) →
      ∃ u m' v, w = u ++ m' :: v ∧ Compete B m m' (B.run u s)
  | [], s, win, dead => absurd ⟨[], stay m s win⟩ dead
  | m' :: w, s, win, dead => by
    have dead' : ¬ Alive B goal (B.step m (B.step m' s)) →
        ∃ u m'' v, m' :: w = u ++ m'' :: v ∧ Compete B m m'' (B.run u s) := fun d => by
      obtain ⟨u, m'', v, e, c⟩ := trap_competes stay w (B.step m' s) win d
      exact ⟨m' :: u, m'', v, by rw [e]; rfl, c⟩
    cases e : B.go m s with
    | none => rw [step_none e] at dead; exact absurd ⟨m' :: w, win⟩ dead
    | some t =>
      cases e' : B.go m' s with
      | none => exact dead' (by rw [step_none e']; exact dead)
      | some t' =>
        by_cases same : m = m'
        · subst same; exact absurd ⟨w, win⟩ dead
        · by_cases swap : ∃ z, B.go m t' = some z ∧ B.go m' t = some z
          · obtain ⟨z, h1, h2⟩ := swap
            refine dead' ?_
            rw [step_some e', step_some h1]
            intro a
            rw [step_some e] at dead
            exact dead (alive_back (m := m') (by rw [step_some h2]; exact a))
          · exact ⟨[], m', w, rfl, same, t, t', e, e', swap⟩

/-- **No competing pushes, no trap.** This covers tools that are used up, as long as each tool has
only one use. -/
theorem no_compete_no_trap (stay : ∀ m s, goal s → goal (B.step m s))
    (free : ∀ m m' s, ¬ Compete B m m' s) (m : M) (s : S) : ¬ Trap B goal m s := by
  rintro ⟨⟨w, hw⟩, dead⟩
  obtain ⟨u, m', v, _, c⟩ := trap_competes stay w s hw dead
  exact free _ _ _ c

/-- Without competing pushes no push makes the rest longer. -/
theorem no_compete_no_delay (stay : ∀ m s, goal s → goal (B.step m s))
    (free : ∀ m m' s, ¬ Compete B m m' s) (m : M) (n : Nat) : ∀ s, Within B goal n s →
      Within B goal n (B.step m s) := by
  have key : ∀ (w : List M) s, goal (B.run w s) →
      ∃ v : List M, v.length ≤ w.length ∧ goal (B.run v (B.step m s)) := by
    intro w
    induction w with
    | nil => exact fun s h => ⟨[], Nat.le_refl _, stay m s h⟩
    | cons m' w ih =>
      intro s win
      cases e : B.go m s with
      | none => exact ⟨m' :: w, Nat.le_refl _, by rw [step_none e]; exact win⟩
      | some t =>
        cases e' : B.go m' s with
        | none =>
          have win' : goal (B.run w s) := by
            have := win; rw [Hidden.run, step_none e'] at this; exact this
          obtain ⟨v, hv, g⟩ := ih s win'
          exact ⟨v, Nat.le_succ_of_le hv, g⟩
        | some t' =>
          rcases Classical.em (m = m') with same | same
          · subst same; exact ⟨w, Nat.le_succ _, win⟩
          · obtain ⟨z, h1, h2⟩ := Classical.byContradiction fun no =>
              free m m' s ⟨same, t, t', e, e', no⟩
            have win' : goal (B.run w t') := by
              have := win; rw [Hidden.run, step_some e'] at this; exact this
            obtain ⟨v, hv, g⟩ := ih t' win'
            rw [step_some h1] at g
            exact ⟨m' :: v, Nat.succ_le_succ hv, by
              rw [Hidden.run, step_some e, step_some h2]; exact g⟩
  rintro s ⟨w, hw, g⟩
  obtain ⟨v, hv, g⟩ := key w s g
  exact ⟨v, Nat.le_trans hv hw, g⟩

/-! ### F. Tool boxes: how many tries -/

section Tools

variable {X : Type}

open Classical in
/-- A tool box. The state is the set of parts found so far. Part `x` comes free when `opens x` holds
for the set of found parts. All found parts can be seen. -/
noncomputable def toolBox (opens : X → (X → Prop) → Prop) : Hidden (X → Prop) X (X → Prop) where
  go x F := if ¬ F x ∧ opens x F then some (fun y => F y ∨ y = x) else none
  see F := F

/-- More found parts never block anything. -/
def Grows (opens : X → (X → Prop) → Prop) : Prop :=
  ∀ x F G, (∀ y, F y → G y) → opens x F → opens x G

variable {opens : X → (X → Prop) → Prop}

theorem tool_open {x : X} {F : X → Prop} (h : ¬ F x) (o : opens x F) :
    (toolBox opens).go x F = some fun y => F y ∨ y = x := if_pos ⟨h, o⟩

theorem tool_shut {x : X} {F : X → Prop} (h : ¬ (¬ F x ∧ opens x F)) :
    (toolBox opens).go x F = none := if_neg h

theorem tool_step {x y : X} {F : X → Prop} :
    (toolBox opens).step x F y ↔ F y ∨ (y = x ∧ opens x F) := by
  rcases Classical.em (¬ F x ∧ opens x F) with h | h
  · rw [step_some (tool_open h.1 h.2)]
    exact or_congr_right ⟨fun e => ⟨e, h.2⟩, fun e => e.1⟩
  · rw [step_none (tool_shut h)]
    refine ⟨.inl, fun h' => h'.elim id fun ⟨e, o⟩ => ?_⟩
    exact Classical.byContradiction fun n => h ⟨e ▸ n, o⟩

theorem tool_grow {x : X} {F G : X → Prop} (g : Grows opens) (le : ∀ y, F y → G y) :
    ∀ y, (toolBox opens).step x F y → (toolBox opens).step x G y := by
  intro y h
  rw [tool_step] at h ⊢
  exact h.imp (le y) fun ⟨e, o⟩ => ⟨e, g x F G le o⟩

theorem tool_run_grow (g : Grows opens) : ∀ (w : List X) {F G : X → Prop}, (∀ y, F y → G y) →
    ∀ y, (toolBox opens).run w F y → (toolBox opens).run w G y
  | [], _, _, le => le
  | _ :: w, _, _, le => tool_run_grow g w (tool_grow g le)

/-- A longer list finds at least as much. -/
theorem tool_sublist (g : Grows opens) {l w : List X} (h : l.Sublist w) : ∀ {F : X → Prop} (y),
    (toolBox opens).run l F y → (toolBox opens).run w F y := by
  induction h with
  | slnil => exact fun _ h => h
  | cons x _ ih =>
    intro F y h
    exact ih y (tool_run_grow g _ (fun y hy => tool_step.2 (.inl hy)) y h)
  | cons₂ x _ ih => exact fun y h => ih y h

/-- All parts can be found. -/
def Full (F : X → Prop) : Prop := ∀ x, F x

/-- A tool box never has a trap. -/
theorem tool_no_trap (g : Grows opens) (x : X) (F : X → Prop) : ¬ Trap (toolBox opens) Full x F :=
  growth_no_trap (B := toolBox opens) (goal := Full) (le := fun F G => ∀ y, F y → G y)
    (fun _ _ _ hy => tool_step.2 (.inl hy)) (fun _ s t h => tool_grow (F := s) (G := t) g h)
    (fun _ _ h f x => h x (f x)) x F

/-- The box in which the parts come free in one fixed order. The state is the list of the parts
that are still to be found. The player sees how many they are. -/
def orderBox [DecidableEq X] : Hidden (List X) X Nat where
  go x l := match l with
    | [] => none
    | y :: l => if x = y then some l else none
  see l := l.length

/-- A fixed list empties the box of one order exactly when it contains that order. -/
theorem order_run [DecidableEq X] : ∀ (w l : List X), orderBox.run w l = [] ↔ l.Sublist w
  | [], l => by
    show l = [] ↔ _
    exact ⟨fun h => h ▸ .slnil, fun h => List.sublist_nil.1 h⟩
  | x :: w, [] => by
    show orderBox.run w [] = [] ↔ _
    exact ⟨fun _ => List.nil_sublist _, fun _ => (order_run w []).2 (List.nil_sublist _)⟩
  | x :: w, y :: l => by
    by_cases e : x = y
    · subst e
      have h : orderBox.step x (x :: l) = l := by
        simp only [Hidden.step, orderBox, if_pos rfl, Option.getD]
      show orderBox.run w (orderBox.step x (x :: l)) = [] ↔ _
      rw [h, order_run w l]
      exact ⟨fun h => h.cons₂ _, List.Sublist.of_cons_cons⟩
    · have h : orderBox.step x (y :: l) = y :: l := by
        simp only [Hidden.step, orderBox, if_neg e, Option.getD]
      show orderBox.run w (orderBox.step x (y :: l)) = [] ↔ _
      rw [h, order_run w (y :: l)]
      refine ⟨fun h => h.cons _, fun h => ?_⟩
      cases h with
      | cons _ h => exact h
      | cons₂ _ _ => exact absurd rfl e

/-- A tool box whose parts can all be found by the list `l` is emptied by every list that contains
`l`. Together with `order_run`: a fixed list serves all tool boxes on the same parts exactly when it
contains all orders of the parts. -/
theorem list_serves (g : Grows opens) {l w : List X} {F : X → Prop} (h : l.Sublist w)
    (full : Full ((toolBox opens).run l F)) : Full ((toolBox opens).run w F) :=
  fun y => tool_sublist g h y (full y)

/-- The sum 1 + 2 + ... + n. -/
def tri : Nat → Nat
  | 0 => 0
  | n+1 => n + 1 + tri n

/-- `l` is an order of the parts in `U`. -/
def Order (U l : List X) : Prop := l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ U

theorem not_order_nil {x : X} {U : List X} (h : x ∈ U) : ¬ Order U [] := fun o => nomatch (o.2 x).2 h

variable [DecidableEq X]

theorem erase_len {x : X} {U : List X} (h : x ∈ U) : (U.erase x).length + 1 = U.length := by
  have := List.length_erase_of_mem h
  have := List.length_pos_of_mem h
  omega

/-- The main step of the lower bound. `U` are the parts still to be found, without repetition, and
`R` are those which were not tried since the last find. All orders that begin in `R` are possible. -/
theorem tries_step (answer : X → List X → A)
    (blocked : ∀ x y y' (l l' : List X), y ≠ x → y' ≠ x → l.length = l'.length →
      answer x (y :: l) = answer x (y' :: l'))
    (opened : ∀ x (l l' : List X), l.length = l'.length → answer x (x :: l) = answer x (x :: l'))
    (p : Plan X A) : ∀ (U R : List X), U.Nodup → R.Nodup → (∀ x ∈ R, x ∈ U) → R ≠ [] →
      (∀ l, Order U l → (∃ x l', l = x :: l' ∧ x ∈ R) → p.last orderBox answer l = []) →
      ∃ l, Order U l ∧ (∃ x l', l = x :: l' ∧ x ∈ R) ∧
        R.length + tri (U.length - 1) ≤ p.cost orderBox answer l := by
  have len : ∀ {U l l' : List X}, U.Nodup → Order U l → Order U l' → l.length = l'.length := by
    intro U l l' _ h h'
    have : ∀ (l l' : List X), l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length := by
      intro l
      induction l with
      | nil => exact fun _ _ _ => Nat.zero_le _
      | cons x l ih =>
        intro l' nd sub
        have hx := sub x (.head _)
        have nd' := List.nodup_cons.1 nd
        have := ih (l'.erase x) nd'.2 fun y hy =>
          (List.mem_erase_of_ne fun e => nd'.1 (by rw [← e]; exact hy)).2 (sub y (.tail _ hy))
        rw [List.length_cons, ← erase_len hx]
        exact Nat.succ_le_succ this
    exact Nat.le_antisymm (this _ _ h.1 fun x hx => (h'.2 x).2 ((h.2 x).1 hx))
      (this _ _ h'.1 fun x hx => (h.2 x).2 ((h'.2 x).1 hx))
  have front : ∀ {U : List X} {x : X}, U.Nodup → x ∈ U → Order U (x :: U.erase x) := by
    intro U x nd hx
    refine ⟨List.nodup_cons.2 ⟨fun h => (List.Nodup.mem_erase_iff nd).1 h |>.1 rfl, nd.erase x⟩, ?_⟩
    intro y
    rw [List.mem_cons, List.Nodup.mem_erase_iff nd]
    constructor
    · rintro (rfl | h)
      · exact hx
      · exact h.2
    · intro h
      by_cases e : y = x
      · exact .inl e
      · exact .inr ⟨e, h⟩
  induction p with
  | stop =>
    intro U R ndU _ sub ne win
    cases R with
    | nil => exact absurd rfl ne
    | cons x R =>
      have := win _ (front ndU (sub x (.head _))) ⟨x, _, rfl, .head _⟩
      cases this
  | push x next ih =>
    intro U R ndU ndR sub ne win
    -- the last untried part comes free, or the push is blocked
    by_cases last : R = [x]
    · subst last
      have hx := sub x (.head _)
      have step : ∀ l, orderBox.step x (x :: l) = l := fun l => by
        simp only [Hidden.step, orderBox, if_pos rfl, Option.getD]
      by_cases one : U.erase x = []
      · refine ⟨_, front ndU hx, ⟨x, _, rfl, .head _⟩, ?_⟩
        have : U.length = 1 := by rw [← erase_len hx, one]; rfl
        rw [this]
        exact Nat.succ_le_succ (Nat.zero_le _)
      · obtain ⟨l, hl, _, cost⟩ := ih (answer x (x :: U.erase x)) (U.erase x) (U.erase x)
          (ndU.erase x) (ndU.erase x) (fun _ h => h) one (by
            intro l hl _
            have o : Order U (x :: l) := by
              refine ⟨List.nodup_cons.2 ⟨fun h => ?_, hl.1⟩, fun y => ?_⟩
              · exact ((List.Nodup.mem_erase_iff ndU).1 ((hl.2 x).1 h)).1 rfl
              · rw [List.mem_cons, hl.2, ← List.mem_cons, (front ndU hx).2]
            have := win _ o ⟨x, l, rfl, .head _⟩
            rw [Plan.last, step, opened x l (U.erase x) (len (ndU.erase x) hl
              ⟨ndU.erase x, fun _ => Iff.rfl⟩)] at this
            exact this)
        have o : Order U (x :: l) := by
          refine ⟨List.nodup_cons.2 ⟨fun h => ?_, hl.1⟩, fun y => ?_⟩
          · exact ((List.Nodup.mem_erase_iff ndU).1 ((hl.2 x).1 h)).1 rfl
          · rw [List.mem_cons, hl.2, ← List.mem_cons, (front ndU hx).2]
        refine ⟨x :: l, o, ⟨x, l, rfl, .head _⟩, ?_⟩
        rw [Plan.cost, step, opened x l (U.erase x) (len (ndU.erase x) hl
              ⟨ndU.erase x, fun _ => Iff.rfl⟩)]
        have e := erase_len hx
        have : tri (U.length - 1) = (U.erase x).length + tri ((U.erase x).length - 1) := by
          rw [← e, Nat.add_sub_cancel]
          cases h : (U.erase x).length with
          | zero => exact absurd (List.length_eq_zero.1 h) one
          | succ n => rfl
        rw [this, List.length_singleton]
        omega
    · -- all orders that begin with another untried part give the same answer
      have rest : R.erase x ≠ [] := by
        intro e
        cases R with
        | nil => exact ne rfl
        | cons y R =>
          by_cases h : x ∈ y :: R
          · have := erase_len h
            rw [e] at this
            have h0 : R = [] := List.length_eq_zero.1 (Nat.succ.inj this).symm
            subst h0
            cases List.mem_singleton.1 h
            exact last rfl
          · rw [List.erase_of_not_mem h] at e; cases e
      cases hR : R.erase x with
      | nil => exact absurd hR rest
      | cons y0 R0 =>
        have my : y0 ∈ R.erase x := hR ▸ List.mem_cons_self _ _
        have hy := (List.Nodup.mem_erase_iff ndR).1 my
        have step : ∀ y l, y ≠ x → orderBox.step x (y :: l) = y :: l := fun y l h => by
          simp only [Hidden.step, orderBox, if_neg (Ne.symm h), Option.getD]
        have f0 := front ndU (sub y0 hy.2)
        have same : ∀ y l, y ∈ R.erase x → Order U (y :: l) →
            answer x (y :: l) = answer x (y0 :: U.erase y0) := by
          intro y l h o
          exact blocked x y y0 l _ ((List.Nodup.mem_erase_iff ndR).1 h).1 hy.1
            (Nat.succ.inj (len ndU o f0))
        obtain ⟨l, hl, ⟨y, l', e, hyR⟩, cost⟩ := ih (answer x (y0 :: U.erase y0)) U (R.erase x) ndU
          (ndR.erase x) (fun z hz => sub z ((List.Nodup.mem_erase_iff ndR).1 hz).2) rest (by
            rintro _ hl ⟨y, l', rfl, hyR⟩
            have h := (List.Nodup.mem_erase_iff ndR).1 hyR
            have := win _ hl ⟨y, l', rfl, h.2⟩
            rw [Plan.last, step y l' h.1, same y l' hyR hl] at this
            exact this)
        subst e
        have h := (List.Nodup.mem_erase_iff ndR).1 hyR
        refine ⟨_, hl, ⟨y, l', rfl, h.2⟩, ?_⟩
        rw [Plan.cost, step y l' h.1, same y l' hyR hl]
        have : R.length ≤ (R.erase x).length + 1 := by
          by_cases hx : x ∈ R
          · rw [erase_len hx]; exact Nat.le_refl _
          · rw [List.erase_of_not_mem hx]; exact Nat.le_succ _
        omega

/-- **The tries are needed.** Take `n` parts that come free in an order that nobody tells the player.
Every plan that always finds all parts needs at least 1 + 2 + ... + n pushes for some order. The
player feels blocked pushes and sees how many parts are free. -/
theorem tries_needed (U : List X) (nd : U.Nodup) (p : Plan X (Bool × Nat))
    (win : ∀ l, Order U l → p.last orderBox orderBox.feel l = []) :
    ∃ l, Order U l ∧ tri U.length ≤ p.cost orderBox orderBox.feel l := by
  cases e : U with
  | nil => exact ⟨[], ⟨.nil, fun _ => Iff.rfl⟩, Nat.zero_le _⟩
  | cons x V =>
    rw [← e]
    obtain ⟨l, hl, _, h⟩ := tries_step orderBox.feel (by
        intro x y y' l l' h h' e
        simp only [Hidden.feel, Hidden.step, orderBox, if_neg (Ne.symm h), if_neg (Ne.symm h'),
          Option.getD, Option.isSome, List.length_cons, e]) (by
        intro x l l' e
        simp only [Hidden.feel, Hidden.step, orderBox, if_pos rfl, Option.getD, Option.isSome, e])
      p U U nd nd (fun _ h => h) (by rw [e]; exact List.cons_ne_nil _ _) (fun l hl _ => win l hl)
    refine ⟨l, hl, ?_⟩
    have : tri U.length = U.length + tri (U.length - 1) := by rw [e]; rfl
    rw [this]; exact h

/-- The plan "try every part that is not yet found, and after each find begin again". `rest` was not
tried since the last find, `done` was tried in vain. -/
def hunt {O' : Type} : Nat → List X → List X → Plan X (Bool × O')
  | 0, _, _ => .stop
  | _+1, [], _ => .stop
  | n+1, x :: rest, tried =>
    .push x fun a => if a.1 then hunt n (tried ++ rest) [] else hunt n rest (x :: tried)

omit [DecidableEq X] in
theorem stuck_full {F : X → Prop} (shut : ∀ x, ¬ F x → ¬ opens x F) :
    ∀ w : List X, (toolBox opens).run w F = F
  | [] => rfl
  | x :: w => by
    have : (toolBox opens).step x F = F := step_none (tool_shut fun h => shut x h.1 h.2)
    rw [Hidden.run, this]; exact stuck_full shut w

omit [DecidableEq X] in
theorem hunt_wins (g : Grows opens) : ∀ (n : Nat) (rest tried : List X) (F : X → Prop),
    rest.length + tri (rest.length + tried.length - 1) ≤ n →
    (∀ x, F x ∨ x ∈ rest ∨ x ∈ tried) → (∀ x ∈ tried, ¬ opens x F) → (∀ x, x ∈ rest ∨ x ∈ tried → ¬ F x) →
    rest.Nodup → tried.Nodup → (∀ x ∈ rest, x ∉ tried) → Alive (toolBox opens) Full F →
    Full ((hunt n rest tried).last (toolBox opens) (toolBox opens).feel F) ∧
    (hunt n rest tried).cost (toolBox opens) (toolBox opens).feel F ≤ n := by
  have empty : ∀ (tried : List X) (F : X → Prop), (∀ x, F x ∨ x ∈ ([] : List X) ∨ x ∈ tried) →
      (∀ x ∈ tried, ¬ opens x F) → Alive (toolBox opens) Full F → Full F := by
    rintro tried F all shut ⟨w, hw⟩
    rw [stuck_full (fun x hx => shut x ((all x).elim (absurd · hx) fun h => h.elim
      (nomatch ·) id)) w] at hw
    exact hw
  intro n
  induction n with
  | zero =>
    intro rest tried F le all shut _ _ _ _ alive
    cases rest with
    | nil => exact ⟨empty tried F all shut alive, Nat.zero_le _⟩
    | cons x rest => simp only [List.length_cons] at le; omega
  | succ n ih =>
    intro rest tried F le all shut fresh nd1 nd2 apart alive
    cases rest with
    | nil => exact ⟨empty tried F all shut alive, Nat.zero_le _⟩
    | cons x rest =>
      have nx := fresh x (.inl (.head _))
      rcases Classical.em (opens x F) with o | o
      · have e := tool_open nx o
        have f : ((toolBox opens).feel x F).1 = true := by rw [Hidden.feel, e]; rfl
        rw [hunt, Plan.last, Plan.cost, if_pos f, step_some e]
        have alive' : Alive (toolBox opens) Full (fun y => F y ∨ y = x) := by
          rw [← step_some e]
          exact Classical.byContradiction fun no => tool_no_trap g x F ⟨alive, no⟩
        have nd1' := List.nodup_cons.1 nd1
        have := ih (tried ++ rest) [] _ (by
            simp only [List.length_cons, List.length_append, List.length_nil] at le ⊢
            have h : tri (rest.length + tried.length) ≤
                n - rest.length := by
              rw [show rest.length + 1 + tried.length - 1 = rest.length + tried.length by omega] at le
              omega
            cases k : rest.length + tried.length with
            | zero =>
              rw [show tried.length + rest.length = 0 by omega]
              exact Nat.zero_le _
            | succ k' =>
              rw [k, tri] at h
              rw [show tried.length + rest.length = k' + 1 by omega]
              show k' + 1 + tri k' ≤ n
              omega)
          (fun y => (all y).elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => by
            cases h with
            | head => exact .inl (.inr rfl)
            | tail _ h => exact .inr (.inl (List.mem_append.2 (.inr h)))) fun h =>
              .inr (.inl (List.mem_append.2 (.inl h))))
          (fun _ h => nomatch h) (fun y hy => by
            rintro (h | rfl)
            · rcases hy with hy | hy
              · exact fresh y ((List.mem_append.1 hy).elim .inr fun h => .inl (.tail _ h)) h
              · cases hy
            · rcases hy with hy | hy
              · exact (List.mem_append.1 hy).elim (apart y (.head _)) nd1'.1
              · cases hy)
          (List.pairwise_append.2 ⟨nd2, nd1'.2, fun y h1 z h2 e =>
            apart z (.tail _ h2) (by rw [← e]; exact h1)⟩) .nil
          (fun _ _ h => nomatch h) alive'
        exact ⟨this.1, Nat.succ_le_succ this.2⟩
      · have e := tool_shut (F := F) fun h => o h.2
        have f : ¬ ((toolBox opens).feel x F).1 = true := by rw [Hidden.feel, e]; exact Bool.false_ne_true
        rw [hunt, Plan.last, Plan.cost, if_neg f, step_none e]
        have := ih rest (x :: tried) F (by
            simp only [List.length_cons] at le ⊢
            rw [show rest.length + (tried.length + 1) - 1 = rest.length + 1 + tried.length - 1 by omega]
            omega)
          (fun y => (all y).imp id fun h => h.elim (fun h => by
            cases h with
            | head => exact .inr (.head _)
            | tail _ h => exact .inl h) fun h => .inr (.tail _ h))
          (fun y hy => by
            cases hy with
            | head => exact o
            | tail _ h => exact shut y h) (fun y hy => by
            rcases hy with hy | hy
            · exact fresh y (.inl (.tail _ hy))
            · cases hy with
              | head => exact nx
              | tail _ h => exact fresh y (.inr h))
          (List.nodup_cons.1 nd1).2 (List.nodup_cons.2 ⟨apart x (.head _), nd2⟩)
          (fun y hy h => by
            cases h with
            | head => exact (List.nodup_cons.1 nd1).1 hy
            | tail _ h => exact apart y (.tail _ hy) h) alive
        exact ⟨this.1, Nat.succ_le_succ this.2⟩

omit [DecidableEq X] in
/-- **The tries are enough.** In every tool box with the parts `U`, all of which can be found, the
plan `hunt` finds all parts with at most 1 + 2 + ... + n pushes. -/
theorem tries_enough (g : Grows opens) (U : List X) (nd : U.Nodup) (all : ∀ x, x ∈ U)
    (can : Alive (toolBox opens) Full fun _ => False) :
    Full ((hunt (tri U.length) U []).last (toolBox opens) (toolBox opens).feel fun _ => False) ∧
    (hunt (tri U.length) U []).cost (toolBox opens) (toolBox opens).feel (fun _ => False) ≤
      tri U.length := by
  refine hunt_wins g _ U [] _ ?_ (fun x => .inr (.inl (all x))) (fun _ h => nomatch h)
    (fun _ _ h => h) nd .nil (fun _ _ h => nomatch h) can
  cases U.length with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_refl _

end Tools

/-! ### G. Drops that give a warning -/

variable {P : Type}

/-- Follow a list of main pushes. Every main push is first made half way. If the look there warns,
it is taken back. Otherwise it is finished. Stop when the goal is seen. -/
def halfWay (look : A → O) (seen warns : O → Bool) (half fin back : P → M) : List P → O → Plan M A
  | [], _ => .stop
  | m :: w, o => if seen o then .stop else .push (half m) fun a =>
      if warns (look a) then .push (back m) fun a => halfWay look seen warns half fin back w (look a)
      else .push (fin m) fun a => halfWay look seen warns half fin back w (look a)

/-- **Drop with a warning.** `P` are the main pushes, like a full push of one knob, and
`drop m s` is where the main push `m` leads from the state `s`. The
states of rest in `Good` are those from which the player should go on. Every main push can first be
made half way. There the look tells whether the full push would leave the good states. From half way
the push can be taken back, and then the box is as before, or it can be finished. If every good
state is at most `D` main pushes away from the goal, then one list of at most `N * D` main pushes
wins from all `N` starts. Each of them costs two pushes. Blocked pushes may be silent, and apart
from the warnings and the goal nothing has to be seen. -/
theorem half_way {look : A → O} (hlook : ∀ m s, look (answer m s) = B.see (B.step m s))
    {seen warns : O → Bool} {half fin back : P → M} {drop : P → S → S} {Good : S → Prop} {D : Nat}
    (hseen : ∀ s, Good s → (seen (B.see s) = true ↔ goal s))
    (warn : ∀ m s, Good s → (warns (B.see (B.step (half m) s)) = true ↔ ¬ Good (drop m s)))
    (undo : ∀ m s, Good s → ¬ Good (drop m s) → B.step (back m) (B.step (half m) s) = s)
    (done : ∀ m s, Good s → Good (drop m s) → B.step (fin m) (B.step (half m) s) = drop m s)
    (reach : ∀ s, Good s → ∃ w : List P, w.length ≤ D ∧ goal (runs drop w s) ∧
      ∀ u v, w = u ++ v → Good (runs drop u s))
    (L : List S) (hL : ∀ s ∈ L, Good s) :
    ∃ w : List P, w.length ≤ L.length * D ∧ ∀ s ∈ L,
      goal ((halfWay look seen warns half fin back w (B.see s)).last B answer s) ∧
      (halfWay look seen warns half fin back w (B.see s)).cost B answer s ≤ 2 * w.length := by
  let next : P → S → S := fun m s => @ite _ (Good (drop m s)) (Classical.propDecidable _) (drop m s) s
  have next_yes : ∀ {m s}, Good (drop m s) → next m s = drop m s := fun h => if_pos h
  have next_no : ∀ {m s}, ¬ Good (drop m s) → next m s = s := fun h => if_neg h
  have keep : ∀ m s, Good s → Good (next m s) := by
    intro m s h
    rcases Classical.em (Good (drop m s)) with g | g
    · rw [next_yes g]; exact g
    · rw [next_no g]; exact h
  obtain ⟨w, hw, all⟩ := collect (next := next) (Good := Good) (goal := goal) (D := D) keep (by
      intro s h
      obtain ⟨w, hw, g, good⟩ := reach s h
      refine ⟨w, hw, ?_⟩
      clear hw
      induction w generalizing s with
      | nil => exact g
      | cons m w ih =>
        have h1 : Good (drop m s) := good [m] w rfl
        rw [runs, next_yes h1]
        exact ih _ h1 g fun u v e => good (m :: u) v (by rw [e]; rfl)) L hL
  refine ⟨w, hw, fun s hs => ?_⟩
  obtain ⟨u, v, e, g⟩ := all s hs
  have good := hL s hs
  clear all hs
  rw [e]
  clear e hw w
  induction u generalizing s with
  | nil =>
    have : ∀ v : List P, halfWay look seen warns half fin back v (B.see s) =
        (.stop : Plan M A) := by
      intro v
      cases v with
      | nil => rfl
      | cons m v => rw [halfWay, if_pos ((hseen s good).2 g)]
    rw [List.nil_append, this]
    exact ⟨g, Nat.zero_le _⟩
  | cons m u ih =>
    rw [List.cons_append, halfWay]
    by_cases h1 : seen (B.see s) = true
    · rw [if_pos h1]; exact ⟨(hseen s good).1 h1, Nat.zero_le _⟩
    · rw [if_neg h1]
      have g' : goal (runs next u (next m s)) := g
      have ih := ih (next m s) g' (keep m s good)
      rw [Plan.last, Plan.cost]
      rcases Classical.em (Good (drop m s)) with h2 | h2
      · have no : ¬ warns (look (answer (half m) s)) = true := by
          rw [hlook]; exact fun h => (warn m s good).1 h h2
        rw [if_neg no, Plan.last, Plan.cost, hlook, done m s good h2]
        rw [next_yes h2] at ih
        refine ⟨ih.1, ?_⟩
        rw [List.length_cons]
        have := ih.2
        omega
      · have yes : warns (look (answer (half m) s)) = true := by
          rw [hlook]; exact (warn m s good).2 h2
        rw [if_pos yes, Plan.last, Plan.cost, hlook, undo m s good h2]
        rw [next_no h2] at ih
        refine ⟨ih.1, ?_⟩
        rw [List.length_cons]
        have := ih.2
        omega

/-! ### H. How many colours a window needs -/

/-- The box with a painted spot behind a window. `paint s` is the colour seen in the state `s`. -/
def painted {C : Type} (B : Hidden S M O) (paint : S → C) : Hidden S M (O × C) where
  go := B.go
  see s := (B.see s, paint s)

/-- A plan that always does what the colour says. -/
def obey (seen : O → Bool) : Nat → O × M → Plan M (Bool × O × M)
  | 0, _ => .stop
  | n+1, o => if seen o.1 then .stop else .push o.2 fun a => obey seen n a.2

theorem painted_step {C : Type} {paint : S → C} {m : M} {s : S} :
    (painted B paint).step m s = B.step m s := rfl

/-- **One colour for each push is enough.** If the goal can be seen, the states can be painted with
the names of the pushes so that the player wins from every state in which this is possible at all,
and by a shortest way. -/
theorem paint_enough [Inhabited M] {seen : O → Bool} (hseen : ∀ s, seen (B.see s) = true ↔ goal s) :
    ∃ paint : S → M, ∀ n s, Within B goal n s →
      goal ((obey seen n ((painted B paint).see s)).last (painted B paint)
        (painted B paint).feel s) ∧
      (obey seen n ((painted B paint).see s)).cost (painted B paint)
        (painted B paint).feel s ≤ n := by
  have good : ∀ s, ∃ m, ∀ n, Within B goal (n+1) s → ¬ goal s →
      (∀ k, Within B goal k s → n+1 ≤ k) → Within B goal n (B.step m s) := by
    intro s
    rcases Classical.em (∃ n, Within B goal (n+1) s ∧ ¬ goal s ∧
      ∀ k, Within B goal k s → n+1 ≤ k) with ⟨n, ⟨w, hw, g⟩, ng, least⟩ | no
    · cases w with
      | nil => exact absurd g ng
      | cons m w =>
        refine ⟨m, fun n' h' _ least' => ?_⟩
        have : n' = n := by
          have h1 := least _ h'
          have h2 := least' _ ⟨m :: w, hw, g⟩
          omega
        subst this
        exact ⟨w, Nat.le_of_succ_le_succ hw, g⟩
    · exact ⟨default, fun n h ng least => absurd ⟨n, h, ng, least⟩ no⟩
  obtain ⟨paint, hp⟩ := Classical.axiomOfChoice good
  refine ⟨paint, fun n => ?_⟩
  induction n with
  | zero =>
    rintro s ⟨w, hw, g⟩
    cases w with
    | nil => exact ⟨g, Nat.le_refl _⟩
    | cons _ _ => exact absurd hw (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro s h
    rw [obey]
    by_cases h1 : seen ((painted B paint).see s).1 = true
    · rw [if_pos h1]; exact ⟨(hseen s).1 h1, Nat.zero_le _⟩
    · rw [if_neg h1]
      have ng : ¬ goal s := fun g => h1 ((hseen s).2 g)
      have next : Within B goal n (B.step (paint s) s) := by
        -- take the least distance
        have : ∀ k, k ≤ n+1 → Within B goal k s → Within B goal n (B.step (paint s) s) := by
          intro k
          induction k with
          | zero =>
            rintro _ ⟨w, hw, g⟩
            cases w with
            | nil => exact absurd g ng
            | cons _ _ => exact absurd hw (Nat.not_succ_le_zero _)
          | succ k ihk =>
            intro hk hw
            rcases Classical.em (∀ j, Within B goal j s → k+1 ≤ j) with least | no
            · obtain ⟨v, hv, g⟩ := hp s k hw ng least
              exact ⟨v, by omega, g⟩
            · have : ∃ j, Within B goal j s ∧ j < k+1 := Classical.byContradiction fun no' =>
                no fun j hj => Classical.byContradiction fun lt =>
                  no' ⟨j, hj, Nat.lt_of_not_le lt⟩
              obtain ⟨j, ⟨w, hw', g⟩, lt⟩ := this
              exact ihk (by omega) ⟨w, by omega, g⟩
        exact this _ (Nat.le_refl _) h
      have := ih _ next
      exact ⟨this.1, Nat.succ_le_succ this.2⟩

/-- The states of the box with `m` starts: the starts, and the two ends. -/
inductive Spot (M : Type) where
  | hole : M → Spot M
  | won : Spot M
  | lost : Spot M

/-- A box with one right push for every start. All starts look alike and every other push is a
trap. -/
def oneChance [DecidableEq M] : Hidden (Spot M) M Bool where
  go m s := match s with
    | .hole i => some (if m = i then .won else .lost)
    | _ => none
  see s := match s with
    | .won => true
    | _ => false

/-- **Fewer colours can fail.** In this box no two starts may have the same colour. So with `m` pushes
it needs `m` colours, which is also the number of its starts. -/
theorem paint_needed [DecidableEq M] {C : Type} (paint : Spot M → C)
    (fair : Fair (painted oneChance paint) (painted oneChance paint).feel
      (fun s => ∃ i, s = .hole i) (fun s => s = .won)) (i j : M)
    (same : paint (.hole i) = paint (.hole j)) : i = j := by
  obtain ⟨f, hf⟩ := fair
  have hi := hf (.hole i) ⟨i, rfl⟩
  have hj := hf (.hole j) ⟨j, rfl⟩
  have e : (painted oneChance paint).see (.hole i) = (painted oneChance paint).see (.hole j) :=
    Prod.ext rfl same
  rw [← e] at hj
  have lost : ∀ p : Plan M (Bool × Bool × C),
      p.last (painted oneChance paint) (painted oneChance paint).feel .lost = .lost := by
    intro p
    induction p with
    | stop => rfl
    | push m _ ih => exact ih _
  have only : ∀ (m k : M) (next : Bool × Bool × C → Plan M (Bool × Bool × C)),
      (Plan.push m next).last (painted oneChance paint) (painted oneChance paint).feel (.hole k) =
        .won → m = k := by
    intro m k next h
    refine Classical.byContradiction fun ne => ?_
    have e : (painted oneChance paint).step m (.hole k) = .lost := by
      simp only [Hidden.step, painted, oneChance, if_neg ne, Option.getD]
    rw [Plan.last, e, lost] at h
    cases h
  cases h : f ((painted oneChance paint).see (.hole i)) with
  | stop => rw [h] at hi; cases hi
  | push m next =>
    rw [h] at hi hj
    exact (only m i next hi).symm.trans (only m j next hj)

/-! ### I. Pairs of states are not enough -/

/-- A box in which the push `m` is a trap at the start `m` and wins at every other start. -/
def oneBad [DecidableEq M] : Hidden (Spot M) M Bool where
  go m s := match s with
    | .hole i => some (if m = i then .lost else .won)
    | _ => none
  see s := match s with
    | .won => true
    | _ => false

/-- **Clues about pairs are not enough.** In this box the player wins surely as soon as he can rule
out a single start. If he can rule out none, he can't win surely, however many starts there are. -/
theorem all_or_nothing [DecidableEq M] (K : M → Prop) (some_start : ∃ i, K i) :
    Sure (oneBad (M := M)) oneBad.feel (fun s => s = .won) (fun s => ∃ i, K i ∧ s = .hole i) ↔
      ∃ m, ¬ K m := by
  constructor
  · intro h
    refine Classical.byContradiction fun no => ?_
    have all : ∀ m, K m := fun m => Classical.byContradiction fun h => no ⟨m, h⟩
    obtain ⟨p, hp⟩ := sure_iff.1 h
    have lost : ∀ p : Plan M (Bool × Bool), p.last oneBad oneBad.feel .lost = .lost := by
      intro p
      induction p with
      | stop => rfl
      | push m next ih => exact ih _
    cases p with
    | stop => obtain ⟨i, hi⟩ := some_start; cases hp _ ⟨i, hi, rfl⟩
    | push m _ =>
      have := hp _ ⟨m, all m, rfl⟩
      have e : oneBad.step m (.hole m) = .lost := by
        show (if m = m then Spot.lost else Spot.won) = Spot.lost
        exact if_pos rfl
      rw [Plan.last, e, lost] at this
      cases this
  · rintro ⟨m, hm⟩
    refine .push m fun a => .done ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, rfl⟩
    have ne : ¬ m = i := fun e => hm (by rw [e]; exact hi)
    simp only [Hidden.step, oneBad, if_neg ne, Option.getD]

end FairBoxes

#print axioms FairBoxes.fair_iff
#print axioms FairBoxes.not_sure_iff
#print axioms FairBoxes.test_iff
#print axioms FairBoxes.test_right
#print axioms FairBoxes.warned
#print axioms FairBoxes.traps_marked
#print axioms FairBoxes.never_spoiled
#print axioms FairBoxes.fair_iff_no_stuck
#print axioms FairBoxes.careful_never_spoils
#print axioms FairBoxes.windows_iff
#print axioms FairBoxes.growth
#print axioms FairBoxes.trap_competes
#print axioms FairBoxes.no_compete_no_trap
#print axioms FairBoxes.no_compete_no_delay
#print axioms FairBoxes.order_run
#print axioms FairBoxes.list_serves
#print axioms FairBoxes.tries_needed
#print axioms FairBoxes.tries_enough
#print axioms FairBoxes.half_way
#print axioms FairBoxes.paint_enough
#print axioms FairBoxes.paint_needed
#print axioms FairBoxes.all_or_nothing
