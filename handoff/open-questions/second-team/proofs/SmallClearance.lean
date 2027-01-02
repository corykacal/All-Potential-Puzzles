-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
For small gaps a puzzle has the plays of its tight version. Finite version.

Take finitely many poses and steps between them. Think of a fine grid of poses, with turned poses
included. `S n` is the set of poses that are legal when the gap is the n-th one in a list of gaps that
get smaller and smaller. A smaller gap allows fewer poses. A pose is tight if it is legal for every
gap in the list.

What is proved:

* `settles`. From some gap on, the legal poses are exactly the tight poses.
* `small_clearance`. From some gap on, the following holds for every set `A` of poses that contains
  all tight poses and only poses that are legal at this gap. Two poses are joined by `k` steps in `A`
  exactly when they are joined by `k` steps through tight poses. The set `A` can be the legal poses
  of a rough print, whose parts are a little smaller than the tight ones in an uneven way.
* `no_finite_bound`. The gap has to depend on the puzzle. For every n there is a puzzle with two poses
  in which the first n gaps of the list still allow a step that the tight puzzle forbids.

What this is not. The full statement about all poses in space is Theorem 2 of
small_clearance_limit.md. There the legal poses at a positive gap are never just the tight ones, and
the proof is about deformations. This file covers only a fixed finite set of poses. It does not know
solids, angles or distances.
-/

namespace SmallClearance

variable {X : Type}

/-- Two poses are joined by exactly `k` steps, and all poses on the way lie in `A`. -/
inductive Joined (E : X → X → Prop) (A : X → Prop) (x : X) : Nat → X → Prop
  | stay : A x → Joined E A x 0 x
  | step {k y z} : Joined E A x k y → E y z → A z → Joined E A x (k + 1) z

/-- A larger set of poses joins more. -/
theorem Joined.mono {E : X → X → Prop} {A B : X → Prop} (sub : ∀ x, A x → B x) {x y : X} {k : Nat}
    (j : Joined E A x k y) : Joined E B x k y := by
  induction j with
  | stay a => exact .stay (sub _ a)
  | step _ e a ih => exact .step ih e (sub _ a)

/-- The pose is legal for every gap. -/
def Tight (S : Nat → X → Prop) (x : X) : Prop := ∀ n, S n x

theorem shrink {S : Nat → X → Prop} (smaller : ∀ n x, S (n + 1) x → S n x) {m n : Nat}
    (h : m ≤ n) {x : X} (s : S n x) : S m x := by
  induction h with
  | refl => exact s
  | step _ ih => exact ih (smaller _ _ s)

/-- From some gap on only tight poses of the list `l` are legal. -/
theorem settles_on {S : Nat → X → Prop} (smaller : ∀ n x, S (n + 1) x → S n x) :
    ∀ l : List X, ∃ n, ∀ x, x ∈ l → S n x → Tight S x
  | [] => ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨n, hn⟩ := settles_on smaller l
    by_cases t : Tight S a
    · refine ⟨n, fun x h s => ?_⟩
      cases List.mem_cons.mp h with
      | inl e => exact e ▸ t
      | inr h => exact hn x h s
    · obtain ⟨m, hm⟩ := Classical.not_forall.mp t
      refine ⟨max m n, fun x h s => ?_⟩
      cases List.mem_cons.mp h with
      | inl e =>
        subst e
        exact absurd (shrink smaller (Nat.le_max_left m n) s) hm
      | inr h => exact hn x h (shrink smaller (Nat.le_max_right m n) s)

/-- **From some gap on the legal poses are the tight poses.** -/
theorem settles {S : Nat → X → Prop} (smaller : ∀ n x, S (n + 1) x → S n x) {poses : List X}
    (all : ∀ x, x ∈ poses) : ∃ m, ∀ n, m ≤ n → ∀ x, S n x ↔ Tight S x := by
  obtain ⟨m, hm⟩ := settles_on smaller poses
  exact ⟨m, fun n h x => ⟨fun s => hm x (all x) (shrink smaller h s), fun t => t n⟩⟩

/-- **From some gap on every print plays like the tight puzzle**, with the same numbers of steps. -/
theorem small_clearance {S : Nat → X → Prop} (smaller : ∀ n x, S (n + 1) x → S n x)
    {poses : List X} (all : ∀ x, x ∈ poses) (E : X → X → Prop) :
    ∃ m, ∀ n, m ≤ n → ∀ A : X → Prop, (∀ x, Tight S x → A x) → (∀ x, A x → S n x) →
      ∀ x k y, Joined E A x k y ↔ Joined E (Tight S) x k y := by
  obtain ⟨m, hm⟩ := settles smaller all
  exact ⟨m, fun n h A lower upper x k y =>
    ⟨Joined.mono fun z a => (hm n h z).mp (upper z a), Joined.mono lower⟩⟩

/-- **No list of gaps is fine enough for all puzzles.** For every `n` there is a puzzle with two poses
whose first `n` gaps allow a step between tight and other poses that the tight puzzle forbids. -/
theorem no_finite_bound (n : Nat) : ∃ S : Nat → Bool → Prop, (∀ m x, S (m + 1) x → S m x) ∧
    (∀ m, m < n → Joined (fun _ _ => True) (S m) false 1 true) ∧
    ¬ ∃ k, Joined (fun _ _ => True) (Tight S) false k true := by
  refine ⟨fun m x => x = false ∨ m < n, fun m x h => ?_, fun m h => ?_, ?_⟩
  · cases h with
    | inl h => exact .inl h
    | inr h => exact .inr (by omega)
  · exact .step (.stay (.inl rfl)) trivial (.inr h)
  · intro ⟨k, j⟩
    have last : Tight (fun m x => x = false ∨ m < n) true := by
      cases j with
      | step _ _ t => exact t
    cases last n with
    | inl h => exact Bool.noConfusion h
    | inr h => exact absurd h (Nat.lt_irrefl n)

-- `#print axioms` gives [propext, Classical.choice, Quot.sound] for `small_clearance`.

end SmallClearance
