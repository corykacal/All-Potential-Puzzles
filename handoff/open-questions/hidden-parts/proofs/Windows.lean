-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`.

What small windows show of a puzzle whose inside is hidden.

Two states are alike when no list of pushes ever shows a difference between them. What is proved,
for finite puzzles in which every push can be taken back and blocked pushes are felt:

* `coarsest` and `same_plan`. Alike is the coarsest grouping that fits the looks and the pushes, and
  no plan tells alike states apart.
* `way_back`. The way back to the first state is known from the answers.
* `one_list`. With p different looks and at most p + e states that are pairwise not alike, one fixed
  list of at most e * e pushes finds the state up to alike. `one_list_free` has e (e + 1) / 2 for
  puzzles that never block.
* `wins_iff`. The player can surely stop in the goal exactly when for every possible start s one list
  of pushes leads every possible start alike to s into the goal. The goal need not be visible.

For general machines the bound n (n - 1) / 2 is classical (Moore 1956, Gill, Hibbard). The results on
places, orbits and windows in the note `research/observation/windows_on_turns.md` are not in this
file.
-/

namespace Windows

open HiddenPlay

variable {S M O : Type}

/-! ### Counting with lists -/

open Classical in
theorem pigeon {X Y : Type} (E : X → Y → Prop) : ∀ (Z : List X) (L : List Y),
    Z.Pairwise (fun a b => ∀ l, E a l → E b l → False) → (∀ z, z ∈ Z → ∃ l, l ∈ L ∧ E z l) →
    Z.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | z :: Z, L, apart, cover => by
    obtain ⟨l, hl, e⟩ := cover z (List.mem_cons_self _ _)
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem hl
    have p := List.pairwise_cons.1 apart
    have h := pigeon E Z (L1 ++ L2) p.2 fun y hy => by
      obtain ⟨k, hk, ek⟩ := cover y (List.mem_cons_of_mem _ hy)
      refine ⟨k, ?_, ek⟩
      rw [hL] at hk
      rcases List.mem_append.1 hk with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with h | h
        · exact (p.1 y hy l e (h ▸ ek)).elim
        · exact List.mem_append_right _ h
    rw [hL]
    simp only [List.length_append, List.length_cons] at h ⊢
    omega

theorem nodup_le {X : Type} {Z L : List X} (n : Z.Nodup) (h : ∀ z, z ∈ Z → z ∈ L) :
    Z.length ≤ L.length :=
  pigeon (fun a b => a = b) Z L (n.imp fun ne l a b => ne (a.trans b.symm)) fun z hz =>
    ⟨z, h z hz, rfl⟩

theorem nodup_map {X Y : Type} {f : X → Y} : ∀ {Z : List X}, Z.Nodup →
    (∀ a b, a ∈ Z → b ∈ Z → f a = f b → a = b) → (Z.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | z :: Z, n, inj => by
    have p := List.pairwise_cons.1 n
    refine List.pairwise_cons.2 ⟨fun y hy e => ?_, nodup_map p.2 fun a b ha hb =>
      inj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 hy
    exact p.1 x hx (inj z x (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hx) (e.trans ex.symm))

/-- A map of a finite collection into itself that keeps different things apart hits everything. -/
theorem onto {X : Type} (all : List X) (full : ∀ x, x ∈ all) (f : X → X)
    (inj : ∀ a b, f a = f b → a = b) (z : X) : ∃ y, f y = z := by
  refine Classical.byContradiction fun no => ?_
  have long : ∀ n : Nat, ∃ L : List X, L.Nodup ∧ L.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], List.Pairwise.nil, rfl⟩
    | succ n ih =>
      obtain ⟨L, h, e⟩ := ih
      refine ⟨z :: L.map f, List.pairwise_cons.2 ⟨fun y hy e => ?_, nodup_map h fun a b _ _ =>
        inj a b⟩, by simp [e]⟩
      obtain ⟨x, _, ex⟩ := List.mem_map.1 hy
      exact no ⟨x, ex.trans e.symm⟩
  obtain ⟨L, h, e⟩ := long (all.length + 1)
  have := nodup_le h fun x _ => full x
  omega

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, pm⟩ := c
      exact ih m hm pm
    · exact ⟨n, hn, fun m hm pm => c ⟨m, hm, pm⟩⟩

/-! ### What the player hears and sees -/

/-- All answers of the box to a list of pushes. Each answer says whether the push worked and what
the windows show afterwards. -/
def hears (B : Hidden S M O) : List M → S → List (Bool × O)
  | [], _ => []
  | m :: w, s => B.feel m s :: hears B w (B.step m s)

/-- Two states are alike if they show the same now and no list of pushes ever gives different
answers. -/
def Alike (B : Hidden S M O) (s t : S) : Prop :=
  B.see s = B.see t ∧ ∀ w, hears B w s = hears B w t

/-- No push is ever blocked. -/
def Free (B : Hidden S M O) : Prop := ∀ m s, ∃ t, B.go m s = some t

/-- Every state can be reached from every state. -/
def Connected (B : Hidden S M O) : Prop := ∀ s t, ∃ w, B.run w s = t

section Basics

variable {B : Hidden S M O}

theorem run_append : ∀ (u v : List M) (s : S), B.run (u ++ v) s = B.run v (B.run u s)
  | [], _, _ => rfl
  | m :: u, v, s => run_append u v (B.step m s)

theorem hears_append : ∀ (u v : List M) (s : S),
    hears B (u ++ v) s = hears B u s ++ hears B v (B.run u s)
  | [], _, _ => rfl
  | m :: u, v, s => by
    show B.feel m s :: hears B (u ++ v) _ = _
    rw [hears_append u v]; rfl

theorem hears_length : ∀ (w : List M) (s : S), (hears B w s).length = w.length
  | [], _ => rfl
  | m :: w, s => congrArg (· + 1) (hears_length w (B.step m s))

theorem hears_split {u v : List M} {s t : S} (h : hears B (u ++ v) s = hears B (u ++ v) t) :
    hears B u s = hears B u t ∧ hears B v (B.run u s) = hears B v (B.run u t) := by
  rw [hears_append, hears_append] at h
  exact List.append_inj h ((hears_length u s).trans (hears_length u t).symm)

theorem alike_refl (s : S) : Alike B s s := ⟨rfl, fun _ => rfl⟩

theorem Alike.symm {s t : S} (h : Alike B s t) : Alike B t s := ⟨h.1.symm, fun w => (h.2 w).symm⟩

theorem Alike.trans {s t u : S} (h : Alike B s t) (k : Alike B t u) : Alike B s u :=
  ⟨h.1.trans k.1, fun w => (h.2 w).trans (k.2 w)⟩

theorem see_run : ∀ (w : List M) {s t : S}, B.see s = B.see t → hears B w s = hears B w t →
    B.see (B.run w s) = B.see (B.run w t)
  | [], _, _, h, _ => h
  | m :: w, s, t, _, k => by
    have a := (List.cons.inj k).1
    exact see_run w (congrArg Prod.snd a) (List.cons.inj k).2

/-- Pushes keep alike states alike. -/
theorem Alike.run {s t : S} (h : Alike B s t) (w : List M) : Alike B (B.run w s) (B.run w t) :=
  ⟨see_run w h.1 (h.2 w), fun v => (hears_split (h.2 (w ++ v))).2⟩

/-- **Alike is the coarsest grouping.** Take any grouping of the states such that states in one
group show the same, have the same blocked pushes, and are pushed into one group. Then states in one
group are alike. `Alike` is such a grouping itself. -/
theorem coarsest {R : S → S → Prop} (look : ∀ s t, R s t → B.see s = B.see t)
    (stop : ∀ m s t, R s t → (B.go m s).isSome = (B.go m t).isSome)
    (keep : ∀ m s t, R s t → R (B.step m s) (B.step m t)) {s t : S} (h : R s t) :
    Alike B s t := by
  refine ⟨look s t h, fun w => ?_⟩
  induction w generalizing s t with
  | nil => rfl
  | cons m w ih =>
    show B.feel m s :: _ = B.feel m t :: _
    rw [ih (keep m s t h)]
    have : B.feel m s = B.feel m t := Prod.ext (stop m s t h) (look _ _ (keep m s t h))
    rw [this]

theorem Alike.stop {s t : S} (h : Alike B s t) (m : M) :
    (B.go m s).isSome = (B.go m t).isSome :=
  congrArg Prod.fst (List.cons.inj (h.2 [m])).1

/-- **No plan tells alike states apart.** From two alike states every plan makes the same pushes
and stops in alike states. -/
theorem same_plan {s t : S} (h : Alike B s t) : ∀ p : Plan M (Bool × O),
    ∃ w, p.last B B.feel s = B.run w s ∧ p.last B B.feel t = B.run w t := by
  intro p
  induction p generalizing s t with
  | stop => exact ⟨[], rfl, rfl⟩
  | push m next ih =>
    obtain ⟨w, a, b⟩ := ih (B.feel m s) (h.run [m])
    refine ⟨m :: w, a, ?_⟩
    have e : B.feel m s = B.feel m t := (List.cons.inj (h.2 [m])).1
    show (next (B.feel m t)).last B B.feel (B.step m t) = _
    rw [← e]
    exact b

/-- In a reversible puzzle the way back is known from the answers. -/
theorem way_back (rev : B.Reversible) : ∀ (w : List M) (s : S), ∃ v : List M,
    v.length ≤ w.length ∧ ∀ t, hears B w s = hears B w t → B.run v (B.run w t) = t
  | [], _ => ⟨[], Nat.le_refl _, fun _ _ => rfl⟩
  | m :: w, s => by
    obtain ⟨back, hb⟩ := rev
    obtain ⟨v, len, hv⟩ := way_back ⟨back, hb⟩ w (B.step m s)
    cases hs : B.go m s with
    | none =>
      refine ⟨v, Nat.le_succ_of_le len, fun t h => ?_⟩
      have e : (B.go m s).isSome = (B.go m t).isSome := congrArg Prod.fst (List.cons.inj h).1
      have i : B.step m t = t := by
        unfold Hidden.step
        cases ht : B.go m t with
        | none => rfl
        | some x => rw [hs, ht] at e; cases e
      have := hv _ (List.cons.inj h).2
      show B.run v (B.run w (B.step m t)) = t
      rw [this, i]
    | some x =>
      refine ⟨v ++ [back m], by simp; omega, fun t h => ?_⟩
      have e : (B.go m s).isSome = (B.go m t).isSome := congrArg Prod.fst (List.cons.inj h).1
      cases ht : B.go m t with
      | none => rw [hs, ht] at e; cases e
      | some y =>
        have i : B.step m t = y := by unfold Hidden.step; rw [ht]; rfl
        have := hv _ (List.cons.inj h).2
        show B.run (v ++ [back m]) (B.run w (B.step m t)) = t
        rw [run_append, this, i]
        show (B.go (back m) y).getD y = t
        rw [hb m t y ht]; rfl

theorem alike_back (rev : B.Reversible) {w : List M} {s t : S} (h : hears B w s = hears B w t)
    (k : Alike B (B.run w s) (B.run w t)) : Alike B s t := by
  obtain ⟨v, _, hv⟩ := way_back rev w s
  have := k.run v
  rwa [hv s rfl, hv t h] at this

end Basics

/-! ### Short lists tell states apart -/

section Short

variable {B : Hidden S M O}

/-- Lists of at most `k` pushes give no difference. -/
def Near (B : Hidden S M O) (k : Nat) (s t : S) : Prop :=
  B.see s = B.see t ∧ ∀ w : List M, w.length ≤ k → hears B w s = hears B w t

theorem Near.symm {k : Nat} {s t : S} (h : Near B k s t) : Near B k t s :=
  ⟨h.1.symm, fun w l => (h.2 w l).symm⟩

theorem Near.trans {k : Nat} {s t u : S} (h : Near B k s t) (g : Near B k t u) : Near B k s u :=
  ⟨h.1.trans g.1, fun w l => (h.2 w l).trans (g.2 w l)⟩

theorem Near.down {k : Nat} {s t : S} (h : Near B (k + 1) s t) : Near B k s t :=
  ⟨h.1, fun w l => h.2 w (Nat.le_succ_of_le l)⟩

/-- If one more push never helps, then no list helps. -/
theorem stable {k : Nat} (h : ∀ x y, Near B k x y → Near B (k + 1) x y) {x y : S}
    (n : Near B k x y) : Alike B x y := by
  refine coarsest (R := Near B k) (fun _ _ h => h.1) (fun m s t g => ?_) (fun m s t g => ?_) n
  · exact congrArg Prod.fst (List.cons.inj ((h s t g).2 [m] (Nat.succ_le_succ (Nat.zero_le _)))).1
  · have g' := h s t g
    have a := (List.cons.inj (g'.2 [m] (Nat.succ_le_succ (Nat.zero_le _)))).1
    exact ⟨congrArg Prod.snd a, fun w l =>
      (List.cons.inj (g'.2 (m :: w) (Nat.succ_le_succ l))).2⟩

/-- Members of a list that are pairwise not related. -/
theorem same_member {X : Type} {R : X → X → Prop} (sym : ∀ a b, R a b → R b a) :
    ∀ {L : List X}, L.Pairwise (fun a b => ¬ R a b) → ∀ {a b}, a ∈ L → b ∈ L → R a b → a = b
  | [], _, _, _, h, _, _ => absurd h (List.not_mem_nil _)
  | x :: L, p, a, b, ha, hb, r => by
    have q := List.pairwise_cons.1 p
    rcases List.mem_cons.1 ha with e | ha
    · rcases List.mem_cons.1 hb with f | hb
      · rw [e, f]
      · exact (q.1 b hb (e ▸ r)).elim
    · rcases List.mem_cons.1 hb with f | hb
      · exact (q.1 a ha (sym _ _ (f ▸ r))).elim
      · exact same_member sym q.2 ha hb r

/-- A finer grouping that cuts one group has a longer list of states in different groups. -/
theorem finer {X : Type} {R Q : X → X → Prop} (Rs : ∀ a b, R a b → R b a)
    (Rt : ∀ a b c, R a b → R b c → R a c) (Qs : ∀ a b, Q a b → Q b a)
    (Qt : ∀ a b c, Q a b → Q b c → Q a c) (QR : ∀ a b, Q a b → R a b) {L : List X}
    (p : L.Pairwise fun a b => ¬ R a b) {x y : X} (r : R x y) (q : ¬ Q x y) :
    ∃ z, (z :: L).Pairwise fun a b => ¬ Q a b := by
  have p' : L.Pairwise fun a b => ¬ Q a b := p.imp fun n h => n (QR _ _ h)
  by_cases cx : ∃ a, a ∈ L ∧ Q x a
  · by_cases cy : ∃ b, b ∈ L ∧ Q y b
    · obtain ⟨a, ha, xa⟩ := cx
      obtain ⟨b, hb, yb⟩ := cy
      have ab : a = b := same_member Rs p ha hb
        (Rt _ _ _ (Rs _ _ (QR _ _ xa)) (Rt _ _ _ r (QR _ _ yb)))
      exact (q (Qt _ _ _ xa (Qs _ _ (ab ▸ yb)))).elim
    · exact ⟨y, List.pairwise_cons.2 ⟨fun b hb h => cy ⟨b, hb, h⟩, p'⟩⟩
  · exact ⟨x, List.pairwise_cons.2 ⟨fun b hb h => cx ⟨b, hb, h⟩, p'⟩⟩

/-- As long as `k` pushes do not show every difference, they cut the states into at least `p + k`
groups, where `p` is the number of different looks. -/
theorem many_groups {looks : List S} (apart : looks.Pairwise fun a b => B.see a ≠ B.see b) :
    ∀ {k : Nat} {s t : S}, Near B k s t → ¬ Alike B s t →
    ∃ L : List S, L.length = looks.length + k ∧ L.Pairwise fun a b => ¬ Near B k a b
  | 0, _, _, _, _ => ⟨looks, rfl, apart.imp fun n h => n h.1⟩
  | k + 1, s, t, n, na => by
    obtain ⟨L, len, p⟩ := many_groups apart n.down na
    by_cases c : ∀ x y, Near B k x y → Near B (k + 1) x y
    · exact (na (stable c n.down)).elim
    · obtain ⟨x, hx⟩ := Classical.not_forall.1 c
      obtain ⟨y, hy⟩ := Classical.not_forall.1 hx
      obtain ⟨r, q⟩ := Classical.not_imp.1 hy
      obtain ⟨z, hz⟩ := finer (R := Near B k) (Q := Near B (k + 1)) (fun _ _ h => h.symm)
        (fun _ _ _ h g => h.trans g) (fun _ _ h => h.symm) (fun _ _ _ h g => h.trans g)
        (fun _ _ h => h.down) p r q
      exact ⟨z :: L, by rw [List.length_cons, len]; rfl, hz⟩

/-- Two states that are not alike but show the same can be told apart by a short list. -/
theorem first_difference {s t : S} (e : B.see s = B.see t) (na : ¬ Alike B s t) :
    ∃ k, Near B k s t ∧ ¬ Near B (k + 1) s t := by
  have h : ∃ k, ¬ Near B k s t := by
    refine Classical.byContradiction fun no => na ⟨e, fun w => ?_⟩
    have := Classical.not_not.1 (not_exists.1 no w.length)
    exact this.2 w (Nat.le_refl _)
  obtain ⟨k, hk, small⟩ := least h
  cases k with
  | zero =>
    refine (hk ⟨e, fun w l => ?_⟩).elim
    rw [List.length_eq_zero.1 (Nat.le_zero.1 l)]; rfl
  | succ k => exact ⟨k, Classical.not_not.1 (small k (Nat.lt_succ_self k)), hk⟩

end Short

/-! ### One fixed list finds out everything that can be found out -/

section OneList

variable {B : Hidden S M O}

/-- The list `w` gives no difference between the two states. -/
def Same (B : Hidden S M O) (w : List M) (s t : S) : Prop :=
  B.see s = B.see t ∧ hears B w s = hears B w t

/-- After the list `w` the player knows the starting state up to alike. -/
def Learns (B : Hidden S M O) (w : List M) : Prop := ∀ s t, Same B w s t → Alike B s t

theorem not_learns {w : List M} (h : ¬ Learns B w) : ∃ s t, Same B w s t ∧ ¬ Alike B s t := by
  obtain ⟨s, h⟩ := Classical.not_forall.1 h
  obtain ⟨t, h⟩ := Classical.not_forall.1 h
  exact ⟨s, t, Classical.not_imp.1 h⟩

theorem longer {w u : List M} {L : List S} (p : L.Pairwise fun a b => ¬ Same B w a b) {s t : S}
    (r : Same B w s t) (q : hears B u (B.run w s) ≠ hears B u (B.run w t)) :
    ∃ z, (z :: L).Pairwise fun a b => ¬ Same B (w ++ u) a b :=
  finer (R := Same B w) (Q := Same B (w ++ u)) (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ _ _ h g => ⟨h.1.trans g.1, h.2.trans g.2⟩) (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ _ _ h g => ⟨h.1.trans g.1, h.2.trans g.2⟩) (fun _ _ h => ⟨h.1, (hears_split h.2).1⟩) p r
    fun h => q (hears_split h.2).2

theorem difference {k : Nat} {s t : S} (n : Near B k s t) (h : ¬ Near B (k + 1) s t) :
    ∃ u : List M, u.length ≤ k + 1 ∧ hears B u s ≠ hears B u t := by
  refine Classical.byContradiction fun no => h ⟨n.1, fun w l => ?_⟩
  exact Classical.not_not.1 fun ne => no ⟨w, l, ne⟩

/-- **One fixed list is enough, with blocked pushes.** The puzzle is reversible and the player
feels blocked pushes. There are `p` different looks, and no more than `p + e` states are pairwise
not alike. Then one list of at most `e * e` pushes lets the player find out the state up to
alike. -/
theorem one_list (rev : B.Reversible) {looks : List S}
    (apart : looks.Pairwise fun a b => B.see a ≠ B.see b) {e : Nat}
    (few : ∀ L : List S, L.Pairwise (fun a b => ¬ Alike B a b) → L.length ≤ looks.length + e) :
    ∃ w : List M, w.length ≤ e * e ∧ Learns B w := by
  have go : ∀ (d : Nat) (w : List M) (L : List S), L.Pairwise (fun a b => ¬ Same B w a b) →
      looks.length + e ≤ L.length + d →
      ∃ u : List M, u.length ≤ d * e ∧ Learns B (w ++ u) := by
    intro d
    induction d with
    | zero =>
      intro w L p h
      refine ⟨[], Nat.zero_le _, ?_⟩
      rw [List.append_nil]
      refine Classical.byContradiction fun c => ?_
      obtain ⟨s, t, r, na⟩ := not_learns c
      -- A list that is one longer would be too long.
      obtain ⟨z, hz⟩ := finer (R := Same B w) (Q := Alike B) (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)
        (fun _ _ _ h g => ⟨h.1.trans g.1, h.2.trans g.2⟩) (fun _ _ h => h.symm)
        (fun _ _ _ h g => h.trans g) (fun _ _ h => ⟨h.1, h.2 w⟩) p r na
      have := few _ hz
      rw [List.length_cons] at this
      omega
    | succ d ih =>
      intro w L p h
      by_cases c : Learns B w
      · exact ⟨[], Nat.zero_le _, by rw [List.append_nil]; exact c⟩
      · obtain ⟨s, t, r, na⟩ := not_learns c
        have na' : ¬ Alike B (B.run w s) (B.run w t) := fun a => na (alike_back rev r.2 a)
        obtain ⟨k, n, nn⟩ := first_difference (see_run w r.1 r.2) na'
        obtain ⟨L', len, p'⟩ := many_groups apart n na'
        obtain ⟨z, hz⟩ := finer (R := Near B k) (Q := Alike B) (fun _ _ h => h.symm)
          (fun _ _ _ h g => h.trans g) (fun _ _ h => h.symm) (fun _ _ _ h g => h.trans g)
          (fun _ _ h => ⟨h.1, fun w _ => h.2 w⟩) p' n na'
        have f := few _ hz
        rw [List.length_cons, len] at f
        obtain ⟨u, lu, hu⟩ := difference n nn
        obtain ⟨y, hy⟩ := longer p r hu
        obtain ⟨v, lv, hv⟩ := ih (w ++ u) (y :: L) hy (by rw [List.length_cons]; omega)
        refine ⟨u ++ v, ?_, by rw [← List.append_assoc]; exact hv⟩
        rw [List.length_append, Nat.succ_mul]
        omega
  obtain ⟨u, lu, hu⟩ := go e [] looks (apart.imp fun n h => n h.1) (Nat.le_refl _)
  exact ⟨u, lu, hu⟩

theorem step_onto (free : Free B) (rev : B.Reversible) (all : List S) (full : ∀ s, s ∈ all) :
    ∀ (w : List M) (z : S), ∃ y, B.run w y = z
  | [], z => ⟨z, rfl⟩
  | m :: w, z => by
    obtain ⟨y, hy⟩ := step_onto free rev all full w z
    obtain ⟨back, hb⟩ := rev
    obtain ⟨x, hx⟩ := onto all full (B.step m) (fun a b h => by
      obtain ⟨a', ha⟩ := free m a
      obtain ⟨b', hb'⟩ := free m b
      have ea : B.step m a = a' := by unfold Hidden.step; rw [ha]; rfl
      have eb : B.step m b = b' := by unfold Hidden.step; rw [hb']; rfl
      have e : a' = b' := by rw [← ea, ← eb, h]
      have h1 := hb m a a' ha
      have h2 := hb m b b' hb'
      rw [e, h2] at h1
      exact (Option.some.inj h1).symm) y
    exact ⟨x, by show B.run w (B.step m x) = z; rw [hx, hy]⟩

/-- **One fixed list is enough, sharper for puzzles that never block.** With `p` different looks
and at most `p + e` states that are pairwise not alike, one list of at most `e (e + 1) / 2` pushes
lets the player find out the state up to alike. -/
theorem one_list_free (free : Free B) (rev : B.Reversible) (all : List S) (full : ∀ s, s ∈ all)
    {looks : List S} (apart : looks.Pairwise fun a b => B.see a ≠ B.see b) {e : Nat}
    (few : ∀ L : List S, L.Pairwise (fun a b => ¬ Alike B a b) → L.length ≤ looks.length + e) :
    ∃ w : List M, 2 * w.length ≤ e * (e + 1) ∧ Learns B w := by
  have go : ∀ (d a : Nat) (w : List M) (L : List S), L.Pairwise (fun a b => ¬ Same B w a b) →
      L.length = looks.length + a → a + d = e + 1 →
      ∃ u : List M, 2 * u.length + a * (a + 1) ≤ e * (e + 1) ∧ Learns B (w ++ u) := by
    intro d
    induction d with
    | zero =>
      intro a w L p h1 h2
      have := few L (p.imp fun n h => n ⟨h.1, h.2 w⟩)
      omega
    | succ d ih =>
      intro a w L p h1 h2
      have ae : a ≤ e := by omega
      have mono : a * (a + 1) ≤ e * (e + 1) := Nat.mul_le_mul ae (Nat.succ_le_succ ae)
      by_cases c : Learns B w
      · exact ⟨[], by simpa using mono, by rw [List.append_nil]; exact c⟩
      · by_cases m : ∃ z, ∀ l, l ∈ L → ¬ Same B w z l
        · -- The list of states can be made longer without a push.
          obtain ⟨z, hz⟩ := m
          obtain ⟨u, lu, hu⟩ := ih (a + 1) w (z :: L) (List.pairwise_cons.2 ⟨hz, p⟩)
            (by rw [List.length_cons, h1]; rfl) (by omega)
          refine ⟨u, Nat.le_trans (Nat.add_le_add_left ?_ _) lu, hu⟩
          exact Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ (a + 1))
        · have cover : ∀ z, ∃ l, l ∈ L ∧ Same B w z l := fun z => by
            refine Classical.byContradiction fun no => m ⟨z, fun l hl h => no ⟨l, hl, h⟩⟩
          obtain ⟨s, t, r, na⟩ := not_learns c
          have na' : ¬ Alike B (B.run w s) (B.run w t) := fun a => na (alike_back rev r.2 a)
          -- Take a pair for which the next difference comes soonest.
          have some : ∃ k, ∃ s t, Same B w s t ∧ ¬ Near B (k + 1) (B.run w s) (B.run w t) := by
            obtain ⟨k, _, nn⟩ := first_difference (see_run w r.1 r.2) na'
            exact ⟨k, s, t, r, nn⟩
          obtain ⟨k, ⟨x, y, rx, nn⟩, small⟩ := least some
          have near : ∀ s t, Same B w s t → Near B k (B.run w s) (B.run w t) := by
            intro s t h
            cases k with
            | zero =>
              refine ⟨see_run w h.1 h.2, fun v l => ?_⟩
              rw [List.length_eq_zero.1 (Nat.le_zero.1 l)]; rfl
            | succ k =>
              exact Classical.not_not.1 fun no => small k (Nat.lt_succ_self k) ⟨s, t, h, no⟩
          obtain ⟨Z, len, pz⟩ := many_groups apart (near s t r) na'
          have count : Z.length ≤ L.length := by
            refine pigeon (fun z l => ∃ y, B.run w y = z ∧ Same B w y l) Z L
              (pz.imp fun n l h g => ?_) fun z _ => ?_
            · obtain ⟨y1, e1, s1⟩ := h
              obtain ⟨y2, e2, s2⟩ := g
              apply n
              rw [← e1, ← e2]
              exact near _ _ ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
            · obtain ⟨y, hy⟩ := step_onto free rev all full w z
              obtain ⟨l, hl, sl⟩ := cover y
              exact ⟨l, hl, y, hy, sl⟩
          obtain ⟨u, lu, hu⟩ := difference (near x y rx) nn
          obtain ⟨z, hz⟩ := longer p rx hu
          obtain ⟨v, lv, hv⟩ := ih (a + 1) (w ++ u) (z :: L) hz
            (by rw [List.length_cons, h1]; rfl) (by omega)
          refine ⟨u ++ v, ?_, by rw [← List.append_assoc]; exact hv⟩
          rw [List.length_append]
          have sq : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by
            rw [Nat.mul_comm a (a + 1), ← Nat.mul_comm (a + 1) 2, ← Nat.mul_add]
          rw [sq] at lv
          omega
  obtain ⟨u, lu, hu⟩ := go (e + 1) 0 [] looks (apart.imp fun n h => n h.1) rfl (by omega)
  exact ⟨u, by omega, hu⟩

/-- In a puzzle with at most `N` states at most `N` are pairwise not alike. -/
theorem few_states (all : List S) (full : ∀ s, s ∈ all) (L : List S)
    (p : L.Pairwise fun a b => ¬ Alike B a b) : L.length ≤ all.length :=
  nodup_le (show L.Pairwise (fun a b => a ≠ b) from
    p.imp fun n e => n (by subst e; exact alike_refl _)) fun s _ => full s

/-- Some list always finds the state up to alike. -/
theorem some_list (rev : B.Reversible) (all : List S) (full : ∀ s, s ∈ all) :
    ∃ w : List M, Learns B w := by
  obtain ⟨w, _, h⟩ := one_list (B := B) rev (looks := []) List.Pairwise.nil (e := all.length)
    fun L p => by have := few_states all full L p; simpa using this
  exact ⟨w, h⟩

end OneList

/-! ### When the goal can surely be reached -/

section Goal

variable {B : Hidden S M O}

/-- Make all pushes of a list, then go on in a way that depends on all answers. -/
def record {A : Type} : List M → (List A → Plan M A) → Plan M A
  | [], k => k []
  | m :: w, k => .push m fun a => record w fun as => k (a :: as)

theorem record_last : ∀ (w : List M) (k : List (Bool × O) → Plan M (Bool × O)) (s : S),
    (record w k).last B B.feel s = (k (hears B w s)).last B B.feel (B.run w s)
  | [], _, _ => rfl
  | m :: w, k, s => record_last w (fun as => k (B.feel m s :: as)) (B.step m s)

/-- A list of pushes as a plan that ignores all answers. -/
def blind {A : Type} (w : List M) : Plan M A := record w fun _ => .stop

theorem blind_last (w : List M) (s : S) : (blind w).last B B.feel s = B.run w s :=
  record_last w _ s

/-- **The exact law for reaching the goal.** The puzzle is reversible and has finitely many
states, and blocked pushes are felt. The starting state is any state in `start`. The goal need not
be visible. The player can surely stop in the goal exactly when for every possible start `s` there
is one list of pushes that leads every possible start alike to `s` into the goal. -/
theorem wins_iff (rev : B.Reversible) (all : List S) (full : ∀ s, s ∈ all)
    (start goal : S → Prop) :
    (∃ f, Wins B B.feel start goal f) ↔
      ∀ s, start s → ∃ w : List M, ∀ t, start t → Alike B s t → goal (B.run w t) := by
  constructor
  · rintro ⟨f, h⟩ s hs
    have both : ∀ (p : Plan M (Bool × O)) (s : S), ∃ v : List M, ∀ t, Alike B s t →
        p.last B B.feel t = B.run v t := by
      intro p
      induction p with
      | stop => exact fun _ => ⟨[], fun _ _ => rfl⟩
      | push m next ih =>
        intro s
        obtain ⟨v, hv⟩ := ih (B.feel m s) (B.step m s)
        refine ⟨m :: v, fun t a => ?_⟩
        have e : B.feel m s = B.feel m t := (List.cons.inj (a.2 [m])).1
        show (next (B.feel m t)).last B B.feel (B.step m t) = _
        rw [← e]
        exact hv _ (a.run [m])
    obtain ⟨v, hv⟩ := both (f (B.see s)) s
    refine ⟨v, fun t ht a => ?_⟩
    have g := h t ht
    rw [← a.1, hv t a] at g
    exact g
  · intro h
    obtain ⟨w, hw⟩ := some_list (B := B) rev all full
    haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let pick : O → List (Bool × O) → Plan M (Bool × O) := fun o as =>
      if c : ∃ s, start s ∧ B.see s = o ∧ hears B w s = as then
        blind ((way_back rev w c.choose).choose ++ (h c.choose c.choose_spec.1).choose)
      else .stop
    refine ⟨fun o => record w (pick o), fun s hs => ?_⟩
    rw [record_last]
    have c : ∃ x, start x ∧ B.see x = B.see s ∧ hears B w x = hears B w s := ⟨s, hs, rfl, rfl⟩
    show goal ((pick (B.see s) (hears B w s)).last B B.feel (B.run w s))
    have e : pick (B.see s) (hears B w s) =
        blind ((way_back rev w c.choose).choose ++ (h c.choose c.choose_spec.1).choose) :=
      dif_pos c
    rw [e, blind_last, run_append, (way_back rev w c.choose).choose_spec.2 s c.choose_spec.2.2]
    exact (h c.choose c.choose_spec.1).choose_spec s hs (hw _ _ c.choose_spec.2)

end Goal

end Windows

#print axioms Windows.coarsest
#print axioms Windows.same_plan
#print axioms Windows.way_back
#print axioms Windows.one_list
#print axioms Windows.one_list_free
#print axioms Windows.some_list
#print axioms Windows.wins_iff
