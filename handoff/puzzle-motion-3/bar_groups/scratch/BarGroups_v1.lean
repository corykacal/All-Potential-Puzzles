-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
Cosets that meet in pairs, and closed plays that split.

Part 1. A group with commuting idempotent endomorphisms (retractions). Cosets of their images
that meet in pairs have a common element (`pairs_suffice`). It is the only one when the retractions
together kill everything (`only_one`).
Part 2. Parts that each stand at one place. A list of steps that can be played twice in a row is closed
(`twice_closed`, `rounds_closed`), and when two lists without a common part together are closed,
each of them is (`split_closed`).
-/
namespace BarGroups

/-- A group, written out. -/
structure Grp (Q : Type) where
  mul : Q → Q → Q
  one : Q
  inv : Q → Q
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Commuting idempotent endomorphisms, one for each index. -/
structure Retractions {Q : Type} (G : Grp Q) (I : Type) where
  r : I → Q → Q
  hom : ∀ i a b, r i (G.mul a b) = G.mul (r i a) (r i b)
  idem : ∀ i a, r i (r i a) = r i a
  comm : ∀ i j a, r i (r j a) = r j (r i a)

variable {Q I : Type} {G : Grp Q}

theorem Grp.cancel (G : Grp Q) {a b c : Q} (h : G.mul a b = G.mul a c) : b = c := by
  have := congrArg (G.mul (G.inv a)) h
  rwa [← G.assoc, ← G.assoc, G.inv_mul, G.one_mul, G.one_mul] at this

namespace Retractions
variable (R : Retractions G I)

theorem map_one (i : I) : R.r i G.one = G.one := by
  apply G.cancel (a := R.r i G.one)
  rw [← R.hom, G.one_mul, G.mul_one]

theorem map_inv (i : I) (a : Q) : R.r i (G.inv a) = G.inv (R.r i a) := by
  apply G.cancel (a := R.r i a)
  rw [← R.hom, G.mul_inv, G.mul_inv, R.map_one]

/-- `x` lies in the coset of `c` for the image of retraction `i`. -/
def In (i : I) (c x : Q) : Prop := ∃ y, x = G.mul c (R.r i y)

/-- Projection onto this coset. -/
def proj (i : I) (c x : Q) : Q := G.mul c (G.mul (G.inv (R.r i c)) (R.r i x))

theorem proj_in (i : I) (c x : Q) : R.In i c (R.proj i c x) :=
  ⟨G.mul (G.inv c) x, by rw [R.hom, R.map_inv]; rfl⟩

theorem proj_fix {i : I} {c x : Q} (h : R.In i c x) : R.proj i c x = x := by
  obtain ⟨y, rfl⟩ := h
  unfold proj
  rw [R.hom, R.idem, ← G.assoc (G.inv _), G.inv_mul, G.one_mul]

/-- The projection is the retraction moved to any point of the coset. -/
theorem proj_at {i : I} {c p : Q} (h : R.In i c p) (x : Q) :
    R.proj i c x = G.mul p (R.r i (G.mul (G.inv p) x)) := by
  obtain ⟨y, rfl⟩ := h
  unfold proj
  have e : R.r i (G.mul (G.inv (G.mul c (R.r i y))) x)
      = G.mul (G.inv (R.r i y)) (G.mul (G.inv (R.r i c)) (R.r i x)) := by
    rw [R.hom, R.map_inv, R.hom, R.idem]
    apply G.cancel (a := G.mul (R.r i c) (R.r i y))
    rw [← G.assoc, G.mul_inv, G.one_mul, G.assoc, ← G.assoc (R.r i y), G.mul_inv, G.one_mul,
      ← G.assoc, G.mul_inv, G.one_mul]
  rw [e, G.assoc, ← G.assoc (R.r i y), G.mul_inv, G.one_mul]

/-- Two cosets that meet have commuting projections. -/
theorem proj_comm {i j : I} {c d p : Q} (hi : R.In i c p) (hj : R.In j d p) (x : Q) :
    R.proj i c (R.proj j d x) = R.proj j d (R.proj i c x) := by
  rw [R.proj_at hi, R.proj_at hj, R.proj_at hj, R.proj_at hi]
  rw [← G.assoc (G.inv p), G.inv_mul, G.one_mul, ← G.assoc (G.inv p), G.inv_mul, G.one_mul, R.comm]

/-- **Cosets that meet in pairs have a common element.** -/
theorem pairs_suffice (L : List (I × Q))
    (h : ∀ a, a ∈ L → ∀ b, b ∈ L → ∃ p, R.In a.1 a.2 p ∧ R.In b.1 b.2 p) :
    ∃ p, ∀ a, a ∈ L → R.In a.1 a.2 p := by
  suffices H : ∀ L : List (I × Q),
      (∀ a, a ∈ L → ∀ b, b ∈ L → ∃ p, R.In a.1 a.2 p ∧ R.In b.1 b.2 p) →
      ∀ x, ∀ a, a ∈ L → R.In a.1 a.2 (L.foldr (fun a y => R.proj a.1 a.2 y) x) from
    ⟨_, H L h G.one⟩
  intro L
  induction L with
  | nil => intro _ _ a ha; cases ha
  | cons b L ih =>
    intro h x a ha
    have hL := ih (fun a ha c hc => h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)) x
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact R.proj_in _ _ _
    · obtain ⟨p, hb, hp⟩ := h b (List.mem_cons_self _ _) a (List.mem_cons_of_mem _ ha)
      have e := R.proj_comm hb hp (L.foldr (fun a y => R.proj a.1 a.2 y) x)
      rw [R.proj_fix (hL a ha)] at e
      rw [e]
      exact R.proj_in _ _ _

/-- What all retractions of a list together do. -/
def all (L : List I) (x : Q) : Q := L.foldr (fun i y => R.r i y) x

theorem all_hom (L : List I) (a b : Q) : R.all L (G.mul a b) = G.mul (R.all L a) (R.all L b) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [all, List.foldr_cons] at ih ⊢; rw [ih, R.hom]

/-- **The common element is unique** when the retractions together send everything to one. -/
theorem only_one (L : List (I × Q)) (kill : ∀ x, R.all (L.map (·.1)) x = G.one) {p q : Q}
    (hp : ∀ a, a ∈ L → R.In a.1 a.2 p) (hq : ∀ a, a ∈ L → R.In a.1 a.2 q) : p = q := by
  have fix : ∀ a, a ∈ L → R.r a.1 (G.mul (G.inv p) q) = G.mul (G.inv p) q := by
    intro a ha
    have h := R.proj_at (hp a ha) q
    rw [R.proj_fix (hq a ha)] at h
    apply G.cancel (a := p)
    rw [← h, ← G.assoc, G.mul_inv, G.one_mul]
  have : ∀ M : List (I × Q), (∀ a, a ∈ M → a ∈ L) →
      R.all (M.map (·.1)) (G.mul (G.inv p) q) = G.mul (G.inv p) q := by
    intro M
    induction M with
    | nil => intro _; rfl
    | cons b M ih =>
      intro hM
      have := ih (fun a ha => hM a (List.mem_cons_of_mem _ ha))
      simp only [all, List.map_cons, List.foldr_cons] at this ⊢
      rw [this, fix b (hM b (List.mem_cons_self _ _))]
  have e := this L (fun _ h => h)
  rw [kill] at e
  apply G.cancel (a := G.inv p)
  rw [G.inv_mul, e]

end Retractions

/-! ### Closed plays -/

variable {Part Place : Type} [DecidableEq Part]

/-- A step takes a part from one place to another. -/
structure Step (Part Place : Type) where
  part : Part
  source : Place
  target : Place

/-- `Plays p w q`: the list of steps `w` can be played from pose `p` and ends in `q`. Every step starts
where its part stands. Rules between parts are not needed here. -/
inductive Plays : (Part → Place) → List (Step Part Place) → (Part → Place) → Prop
  | nil (p) : Plays p [] p
  | cons {p q : Part → Place} {s : Step Part Place} {w} (h : p s.part = s.source)
      (t : Plays (fun i => if i = s.part then s.target else p i) w q) : Plays p (s :: w) q

omit [DecidableEq Part] in
theorem first_step [DecidableEq Part] {p q : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) (i : Part) :
    ((∀ s, s ∈ w → s.part ≠ i) ∧ q i = p i) ∨
    ∃ a, p i = a ∧ ∀ p' q', Plays p' w q' → p' i = a := by
  induction h with
  | nil p => exact .inl ⟨fun _ h => (by cases h), rfl⟩
  | @cons p q s w h t ih =>
    by_cases e : i = s.part
    · refine .inr ⟨s.source, e ▸ h, ?_⟩
      intro p' q' h'
      cases h' with
      | cons h' _ => exact e ▸ h'
    · rcases ih with ⟨no, same⟩ | ⟨a, ha, all⟩
      · refine .inl ⟨?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact fun h => e h.symm
          · exact no u hu
        · rw [same]; exact if_neg e
      · refine .inr ⟨a, (if_neg e).symm.trans ha, ?_⟩
        intro p' q' h'
        cases h' with
        | cons h' t' =>
          exact (if_neg e).symm.trans (all _ _ t')

/-- **A list of steps that can be played twice in a row is closed.** -/
theorem twice_closed {p q r : Part → Place} {w : List (Step Part Place)}
    (h : Plays p w q) (h' : Plays q w r) : q = p := by
  funext i
  rcases first_step h i with ⟨_, e⟩ | ⟨a, ha, all⟩
  · exact e
  · rw [all _ _ h', ha]

theorem plays_append {p q : Part → Place} {u v : List (Step Part Place)} (h : Plays p (u ++ v) q) :
    ∃ m, Plays p u m ∧ Plays m v q := by
  induction u generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons s u ih =>
    cases h with
    | cons h t =>
      obtain ⟨m, a, b⟩ := ih t
      exact ⟨m, .cons h a, b⟩

theorem plays_end {p q r : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) (h' : Plays p w r) : q = r := by
  induction h with
  | nil p => cases h'; rfl
  | cons _ _ ih => cases h' with | cons _ t' => exact ih t'

/-- `n` rounds of `w`. -/
def rounds (w : List (Step Part Place)) : Nat → List (Step Part Place)
  | 0 => []
  | n + 1 => w ++ rounds w n

/-- **If some number of rounds brings every part back, one round does.** -/
theorem rounds_closed {p : Part → Place} {w : List (Step Part Place)} (n : Nat)
    (h : Plays p (rounds w (n + 1)) p) : Plays p w p := by
  obtain ⟨q, a, b⟩ := plays_append h
  cases n with
  | zero => cases b; exact a
  | succ n =>
    obtain ⟨_, c, _⟩ := plays_append b
    have := twice_closed a c
    subst this
    exact a

theorem not_moved {p q : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) {i : Part}
    (no : ∀ s, s ∈ w → s.part ≠ i) : q i = p i := by
  induction h with
  | nil p => rfl
  | @cons p q s w h t ih =>
    rw [ih (fun u hu => no u (List.mem_cons_of_mem _ hu))]
    exact if_neg (fun e => no s (List.mem_cons_self _ _) e.symm)

/-- **If two lists of steps have no part in common and bring every part back together, each does alone.** -/
theorem split_closed {p : Part → Place} {u v : List (Step Part Place)}
    (apart : ∀ s, s ∈ u → ∀ t, t ∈ v → s.part ≠ t.part) (h : Plays p (u ++ v) p) :
    Plays p u p ∧ Plays p v p := by
  obtain ⟨m, a, b⟩ := plays_append h
  have : m = p := by
    funext i
    by_cases hi : ∃ s, s ∈ u ∧ s.part = i
    · obtain ⟨s, hs, rfl⟩ := hi
      exact (not_moved b (fun t ht e => apart s hs t ht e.symm)).symm
    · exact not_moved a (fun s hs e => hi ⟨s, hs, e⟩)
  subst this
  exact ⟨a, b⟩

end BarGroups
