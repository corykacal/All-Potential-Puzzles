-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import L1
namespace RailsBoard
open PairGates (Machine Slide)
open StepGraphs (Play Path Tree Graph Place Reading)

/-! ## Graphs that arise when edges are contracted -/

section
variable {X V : Type}
open Classical

/-- The pair is in the list, in one of the two orders. -/
def Near (E : List (X × X)) (a b : X) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

theorem Near.symm {E : List (X × X)} {a b : X} (h : Near E a b) : Near E b a := Or.symm h

/-- `b` is reached from `a` along edges whose ends have the same name. -/
inductive Tied (N : X → X → Prop) (f : X → V) : X → X → Prop
  | here (a) : Tied N f a a
  | step {a b c} : N a b → f a = f b → Tied N f b c → Tied N f a c

theorem Tied.trans {N : X → X → Prop} {f : X → V} {a b c : X} (h : Tied N f a b)
    (k : Tied N f b c) : Tied N f a c := by
  induction h with
  | here _ => exact k
  | step n e _ ih => exact .step n e (ih k)

theorem Tied.back {N : X → X → Prop} (sym : ∀ {a b}, N a b → N b a) {f : X → V} {a b : X}
    (h : Tied N f a b) : Tied N f b a := by
  induction h with
  | here _ => exact .here _
  | step n e _ ih => exact ih.trans (.step (sym n) e.symm (.here _))

theorem Tied.name {N : X → X → Prop} {f : X → V} {a b : X} (h : Tied N f a b) : f a = f b := by
  induction h with
  | here _ => rfl
  | step _ e _ ih => exact e.trans ih

theorem Tied.map {N N' : X → X → Prop} {f : X → V} (g : X → X)
    (one : ∀ {a b}, N a b → f a = f b → Tied N' f (g a) (g b)) {a b : X} (h : Tied N f a b) :
    Tied N' f (g a) (g b) := by
  induction h with
  | here _ => exact .here _
  | step n e _ ih => exact (one n e).trans ih

/-- The graph `G` arises from the points `P` and the edges `N`. Every point gets the name of a
    vertex of `G`. Points with one name hang together, an edge between different names is an edge of
    `G`, and every edge of `G` comes from one. -/
structure Arises (P : List X) (N : X → X → Prop) (G : V → V → Prop) (f : X → V) : Prop where
  ends : ∀ {a b}, N a b → a ∈ P
  sound : ∀ {a b}, N a b → f a ≠ f b → G (f a) (f b)
  full : ∀ {i j}, G i j → ∃ a b, N a b ∧ f a = i ∧ f b = j
  tied : ∀ {a b}, a ∈ P → b ∈ P → f a = f b → Tied N f a b

/-- A graph without loops in which every vertex has at least three neighbours. -/
structure Thick (G : V → V → Prop) : Prop where
  sym : ∀ {i j}, G i j → G j i
  irr : ∀ i, ¬ G i i
  three : ∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G i a ∧ G i b ∧ G i c

/-- A point with at most two neighbours is tied to one of them. -/
theorem Arises.tie {P : List X} {N : X → X → Prop} {G : V → V → Prop} {f : X → V}
    (h : Arises P N G f) (th : Thick G) {v : X} (hv : v ∈ P) (l : List X)
    (nb : ∀ b, N v b → b ∈ l) (short : l.length ≤ 2) : ∃ u, N v u ∧ u ≠ v ∧ f v = f u := by
  refine Classical.byContradiction fun no => ?_
  have alone : ∀ {a}, a ∈ P → f v = f a → a = v := by
    intro a ha e
    suffices ∀ {b a}, Tied N f b a → b = v → a = v from this (h.tied hv ha e) rfl
    intro b a t
    induction t with
    | here _ => exact id
    | step n e' _ ih =>
      rintro rfl
      refine ih (Classical.byContradiction fun ne => no ⟨_, n, ne, e'⟩)
  have near : ∀ {j}, G (f v) j → j ∈ l.map f := by
    intro j g
    obtain ⟨a, b, n, e1, e2⟩ := h.full g
    have := alone (h.ends n) e1.symm
    subst this
    exact e2 ▸ List.mem_map_of_mem f (nb _ n)
  obtain ⟨a, b, c, ab, ac, bc, ga, gb, gc⟩ := th.three (f v)
  have := inject id [a, b, c] (l.map f)
    (by simp [ab, ac, bc])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact near ga
      · exact near gb
      · exact near gc)
    (fun _ _ _ _ e => e)
  rw [List.length_map] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- Move the edges at `v` to a neighbour `u` with the same name and remove `v`. -/
theorem Arises.contract {P : List X} {N N' : X → X → Prop} {G : V → V → Prop} {f : X → V}
    (h : Arises P N G f) (th : Thick G) (nd : P.Nodup) {u v : X} (hu : u ∈ P) (ne : u ≠ v)
    (e : f v = f u) (sym : ∀ {a b}, N a b → N b a) (sym' : ∀ {a b}, N' a b → N' b a)
    (loop : ¬ N v v)
    (old : ∀ {a b}, N' a b → (N a b ∧ a ≠ v ∧ b ≠ v) ∨ (a = u ∧ N v b) ∨ (b = u ∧ N v a))
    (keep : ∀ {a b}, N a b → a ≠ v → b ≠ v → N' a b)
    (move : ∀ {b}, N v b → b = u ∨ N' u b) : Arises (P.erase v) N' G f := by
  have inP : ∀ {a}, a ∈ P.erase v ↔ a ≠ v ∧ a ∈ P := fun {a} => nd.mem_erase_iff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b n
    rcases old n with ⟨n, a', _⟩ | ⟨rfl, _⟩ | ⟨rfl, n⟩
    · exact inP.mpr ⟨a', h.ends n⟩
    · exact inP.mpr ⟨ne, hu⟩
    · exact inP.mpr ⟨fun e => loop (e ▸ n), h.ends (sym n)⟩
  · intro a b n d
    rcases old n with ⟨n, _, _⟩ | ⟨rfl, n⟩ | ⟨rfl, n⟩
    · exact h.sound n d
    · rw [← e] at d ⊢; exact h.sound n d
    · rw [← e] at d ⊢; exact h.sound (sym n) d
  · intro i j g
    obtain ⟨a, b, n, rfl, rfl⟩ := h.full g
    have d : f a ≠ f b := fun e => th.irr _ (e ▸ g)
    by_cases a' : a = v
    · subst a'
      rcases move n with rfl | n
      · exact absurd e d
      · exact ⟨u, b, n, e.symm, rfl⟩
    · by_cases b' : b = v
      · subst b'
        rcases move (sym n) with rfl | n
        · exact absurd e.symm d
        · exact ⟨a, u, sym' n, rfl, e.symm⟩
      · exact ⟨a, b, keep n a' b', rfl, rfl⟩
  · intro a b ha hb d
    obtain ⟨a', ha⟩ := inP.mp ha
    obtain ⟨b', hb⟩ := inP.mp hb
    have := Tied.map (N' := N') (fun x => if x = v then u else x) ?_ (h.tied ha hb d)
    · simpa only [if_neg a', if_neg b'] using this
    · intro x y n d
      show Tied N' f (if x = v then u else x) (if y = v then u else y)
      by_cases x' : x = v
      · subst x'
        have y' : y ≠ x := fun e => loop (e ▸ n)
        rw [if_pos rfl, if_neg y']
        rcases move n with rfl | n
        · exact .here _
        · exact .step n (e.symm.trans d) (.here _)
      · rw [if_neg x']
        by_cases y' : y = v
        · subst y'
          rw [if_pos rfl]
          rcases move (sym n) with rfl | n
          · exact .here _
          · exact .step (sym' n) (d.trans e) (.here _)
        · rw [if_neg y']
          exact .step (keep n x' y') d (.here _)

/-! ### Degrees -/

/-- What one edge adds to the neighbours of `v`. A loop counts twice. -/
noncomputable def part (v : X) (e : X × X) : List X :=
  (if e.1 = v then [e.2] else []) ++ (if e.2 = v then [e.1] else [])

noncomputable def nbrs (v : X) (E : List (X × X)) : List X := E.bind (part v)

/-- The edges that do not end at `v`. -/
noncomputable def away (v : X) (E : List (X × X)) : List (X × X) :=
  E.filter fun e => decide (e.1 ≠ v ∧ e.2 ≠ v)

theorem mem_part {v b : X} {e : X × X} : b ∈ part v e ↔ (v, b) = e ∨ (b, v) = e := by
  obtain ⟨x, y⟩ := e
  unfold part
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i k; exact Or.inl (Prod.ext k.symm (List.mem_singleton.mp h))
      · exact absurd h (List.not_mem_nil _)
    · split at h
      · rename_i k; exact Or.inr (Prod.ext (List.mem_singleton.mp h) k.symm)
      · exact absurd h (List.not_mem_nil _)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl (by rw [if_pos rfl]; exact List.mem_singleton.mpr rfl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr (by rw [if_pos rfl]; exact List.mem_singleton.mpr rfl)

theorem mem_nbrs {v b : X} {E : List (X × X)} : b ∈ nbrs v E ↔ Near E v b := by
  unfold nbrs Near
  rw [List.mem_bind]
  constructor
  · rintro ⟨e, h, k⟩
    rcases mem_part.mp k with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, mem_part.mpr (Or.inl rfl)⟩
    · exact ⟨_, h, mem_part.mpr (Or.inr rfl)⟩

theorem near_away {v a b : X} {E : List (X × X)} :
    Near (away v E) a b ↔ Near E a b ∧ a ≠ v ∧ b ≠ v := by
  unfold Near away
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h, a, b⟩ | ⟨h, a, b⟩)
    · exact ⟨Or.inl h, a, b⟩
    · exact ⟨Or.inr h, b, a⟩
  · rintro ⟨h | h, a, b⟩
    · exact Or.inl ⟨h, a, b⟩
    · exact Or.inr ⟨h, b, a⟩

theorem away_length {v : X} : ∀ {E : List (X × X)}, ¬ Near E v v →
    E.length = (away v E).length + (nbrs v E).length := by
  intro E
  induction E with
  | nil => intro _; rfl
  | cons e E ih =>
    intro h
    have ih := ih fun k => h (k.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    have no : ¬ (e.1 = v ∧ e.2 = v) := fun k => h (Or.inl (by
      have : (v, v) = e := Prod.ext k.1.symm k.2.symm
      rw [this]; exact List.mem_cons_self _ _))
    unfold nbrs at ih ⊢
    rw [List.bind_cons, List.length_append]
    unfold away at ih ⊢
    by_cases a : e.1 = v
    · have b : e.2 ≠ v := fun b => no ⟨a, b⟩
      rw [List.filter_cons_of_neg (by simp [a])]
      simp only [part, if_pos a, if_neg b, List.length_append, List.length_cons, List.length_nil]
      omega
    · by_cases b : e.2 = v
      · rw [List.filter_cons_of_neg (by simp [b])]
        simp only [part, if_neg a, if_pos b, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [List.filter_cons_of_pos (by simp [a, b])]
        simp only [part, if_neg a, if_neg b, List.length_append, List.length_cons, List.length_nil]
        omega

/-- A loop at `v` is worth two, so with another neighbour there are at least three entries. -/
theorem loop_long {v u : X} (ne : u ≠ v) : ∀ {E : List (X × X)}, Near E v v →
    2 ≤ (nbrs v E).length ∧ (Near E v u → 3 ≤ (nbrs v E).length) := by
  intro E
  induction E with
  | nil => intro h; exact absurd h (by simp [Near])
  | cons e E ih =>
    intro h
    have len : (nbrs v (e :: E)).length = (part v e).length + (nbrs v E).length := by
      unfold nbrs; rw [List.bind_cons, List.length_append]
    rw [len]
    by_cases l : e = (v, v)
    · have two : (part v e).length = 2 := by rw [l]; simp [part]
      refine ⟨by omega, fun k => ?_⟩
      have k : Near E v u := by
        rcases k with k | k <;> rcases List.mem_cons.mp k with k | k
        · rw [l] at k; exact absurd (Prod.ext_iff.mp k).2 ne
        · exact Or.inl k
        · rw [l] at k; exact absurd (Prod.ext_iff.mp k).1 ne
        · exact Or.inr k
      have := List.length_pos_of_mem (mem_nbrs.mpr k)
      omega
    · have h : Near E v v := by
        rcases h with h | h <;> exact Or.inl ((List.mem_cons.mp h).resolve_left (Ne.symm l))
      obtain ⟨a, b⟩ := ih h
      refine ⟨by omega, fun k => ?_⟩
      by_cases k' : Near E v u
      · have := b k'; omega
      · have : u ∈ part v e := by
          refine mem_part.mpr ?_
          rcases k with k | k <;> rcases List.mem_cons.mp k with k | k
          · exact Or.inl k
          · exact absurd (Or.inl k) k'
          · exact Or.inr k
          · exact absurd (Or.inr k) k'
        have := List.length_pos_of_mem this
        omega

theorem total_add (w z : X → Nat) (l : List X) :
    total (fun x => w x + z x) l = total w l + total z l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih]; omega

theorem total_indicator (x : X) (l : List X) (nd : l.Nodup) :
    total (fun v => if x = v then 1 else 0) l ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp nd
    by_cases e : x = y
    · subst e
      have : ∀ m : List X, x ∉ m → total (fun v => if x = v then 1 else 0) m = 0 := by
        intro m
        induction m with
        | nil => intro _; rfl
        | cons z m ih =>
          intro h
          have h1 : x ≠ z := fun e => h (e ▸ List.mem_cons_self _ _)
          have h2 := ih fun k => h (List.mem_cons_of_mem _ k)
          simp only [total, if_neg h1, h2]
      simp only [total, if_pos, this l a]; exact Nat.le_refl _
    · simp only [total, if_neg e]; have := ih b; omega

/-- All degrees together are at most twice the number of edges. -/
theorem handshake (P : List X) (nd : P.Nodup) (E : List (X × X)) :
    total (fun v => (nbrs v E).length) P ≤ 2 * E.length := by
  induction E with
  | nil =>
    have := total_le (fun v => (nbrs v ([] : List (X × X))).length) 0 P fun _ _ => Nat.le_refl _
    simpa using this
  | cons e E ih =>
    have len : (fun v => (nbrs v (e :: E)).length) =
        fun v => ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) + (nbrs v E).length := by
      funext v
      unfold nbrs
      rw [List.bind_cons, List.length_append, part, List.length_append]
      by_cases a : e.1 = v <;> by_cases b : e.2 = v <;> simp [a, b]
    rw [len, total_add, total_add, List.length_cons]
    have := total_indicator e.1 P nd
    have := total_indicator e.2 P nd
    omega

theorem total_ge (w : X → Nat) (c : Nat) (l : List X) (h : ∀ x ∈ l, c ≤ w x) :
    c * l.length ≤ total w l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := h x (List.mem_cons_self _ _)
    have b := ih fun y k => h y (List.mem_cons_of_mem _ k)
    simp only [total, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

/-- **Dead ends and chains do not matter.** All thick graphs that arise from a list of points and
    edges also arise from one reduced list in which every point has degree at least three. The
    difference between the numbers of edges and points stays the same. -/
theorem reduce : ∀ (k : Nat) (P : List X) (E : List (X × X)), P.length = k → P.Nodup →
    (∃ (G : V → V → Prop) (f : X → V), Thick G ∧ Arises P (Near E) G f) →
    ∃ (P' : List X) (E' : List (X × X)), E'.length + P.length = E.length + P'.length ∧
      3 * P'.length ≤ 2 * E'.length ∧
      ∀ G : V → V → Prop, Thick G → (∃ f : X → V, Arises P (Near E) G f) →
        ∃ f : X → V, Arises P' (Near E') G f := by
  intro k
  induction k with
  | zero =>
    intro P E h _ _
    have : P = [] := List.length_eq_zero.mp h
    subst this
    exact ⟨[], E, rfl, Nat.zero_le _, fun _ _ h => h⟩
  | succ k ih =>
    intro P E h nd some
    rcases Classical.em (∃ v ∈ P, (nbrs v E).length ≤ 2) with low | low
    case inr =>
      refine ⟨P, E, rfl, ?_, fun _ _ h => h⟩
      refine Nat.le_trans (total_ge (fun v => (nbrs v E).length) 3 P fun v hv => ?_)
        (handshake P nd E)
      exact Nat.lt_of_not_le fun l => low ⟨v, hv, l⟩
    obtain ⟨v, hv, short⟩ := low
    -- one reduced list for all graphs
    suffices ∃ E' : List (X × X), E'.length + 1 = E.length ∧
        ∀ G : V → V → Prop, Thick G → (∃ f : X → V, Arises P (Near E) G f) →
          ∃ f : X → V, Arises (P.erase v) (Near E') G f by
      obtain ⟨E', len, all⟩ := this
      have lp : (P.erase v).length = k := by rw [List.length_erase_of_mem hv, h]; rfl
      obtain ⟨G, f, th, a⟩ := some
      obtain ⟨f', a'⟩ := all G th ⟨f, a⟩
      obtain ⟨P'', E'', l1, l2, l3⟩ := ih (P.erase v) E' lp (nd.erase v) ⟨G, f', th, a'⟩
      exact ⟨P'', E'', by omega, l2, fun G th h => l3 G th (all G th h)⟩
    have tie : ∀ {G : V → V → Prop} {f : X → V}, Thick G → Arises P (Near E) G f →
        ∃ u, Near E v u ∧ u ≠ v ∧ f v = f u := fun th a =>
      a.tie th hv (nbrs v E) (fun b n => mem_nbrs.mpr n) short
    obtain ⟨G0, f0, th0, a0⟩ := some
    obtain ⟨u0, n0, ne0, -⟩ := tie th0 a0
    have loop : ¬ Near E v v := fun l => by have := (loop_long ne0 l).2 n0; omega
    have len := away_length loop
    have pos := List.length_pos_of_mem (mem_nbrs.mpr n0)
    match hl : nbrs v E, short, len, pos with
    | [], _, _, pos => exact absurd pos (Nat.lt_irrefl _)
    | [u], _, len, _ =>
      -- a dead end
      refine ⟨away v E, len.symm, fun G th ⟨f, a⟩ => ?_⟩
      have only : ∀ {b}, Near E v b → b = u := fun n => by
        have := mem_nbrs.mpr n; rw [hl] at this; exact List.mem_singleton.mp this
      obtain ⟨w, n, ne, e⟩ := tie th a
      have := only n
      subst this
      exact ⟨f, a.contract th nd (a.ends n.symm) ne e Near.symm Near.symm loop
        (fun n => Or.inl (near_away.mp n)) (fun n a b => near_away.mpr ⟨n, a, b⟩)
        (fun n => Or.inl (only n))⟩
    | [u, w], _, len, _ =>
      -- a point inside a chain
      have both : ∀ {b}, Near E v b ↔ b = u ∨ b = w := by
        intro b
        rw [← mem_nbrs, hl]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨(u, w) :: away v E, by simp only [List.length_cons, List.length_nil] at len ⊢; omega,
        fun G th ⟨f, a⟩ => ?_⟩
      obtain ⟨x, n, ne, e⟩ := tie th a
      have near : ∀ {a b}, Near ((u, w) :: away v E) a b ↔
          (Near E a b ∧ a ≠ v ∧ b ≠ v) ∨ (a = u ∧ b = w) ∨ (b = u ∧ a = w) := by
        intro a b
        rw [← near_away]
        unfold Near
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
      have nu : Near E v u := both.mpr (Or.inl rfl)
      have nw : Near E v w := both.mpr (Or.inr rfl)
      refine ⟨f, a.contract th nd (a.ends n.symm) ne e Near.symm Near.symm loop ?_
        (fun n a b => near.mpr (Or.inl ⟨n, a, b⟩)) ?_⟩
      · intro c d h
        rcases near.mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · rcases both.mp n with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, nw⟩)
          · exact Or.inr (Or.inr ⟨rfl, nu⟩)
        · rcases both.mp n with rfl | rfl
          · exact Or.inr (Or.inr ⟨rfl, nw⟩)
          · exact Or.inr (Or.inl ⟨rfl, nu⟩)
      · intro b h
        rcases both.mp n with rfl | rfl <;> rcases both.mp h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (near.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (near.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inl rfl
    | _ :: _ :: _ :: _, short, _, _ =>
      simp only [List.length_cons] at short; omega

end
end RailsBoard
