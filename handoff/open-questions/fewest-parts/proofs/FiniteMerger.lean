-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
**One travel reading can merge exactly `k` solution components into one.**

The maze has five levels 0, 1, 2, 3, 4. Only travel between levels is counted,
one unit per level. At level 2 the player is in a solid ring and has a winding
number. All other levels are rooms without a hole. Between levels 1 and 2 the
only way is a closed tube that runs `k` times around the ring. Between levels 2
and 3 the whole ring is open. Solutions go from level 1 to level 2.

A play is the list of visited levels, each with a winding number. The number is
zero away from level 2. Two plays are linked by these moves, in both directions:
* `spur`: insert a detour to a neighbouring level without winding there,
* `tube`: slide once along the tube, which changes the winding by `k`,
* `ring`: carry one turn of winding through the open ring to level 3, where it
  is lost.
Every play on the way respects the travel limit.

Results: with limit 0 there is no play. With limit 1 or 2 two plays are linked
exactly when their windings agree modulo `k`, and all `k` residues occur. With
limit 3 or more all plays are linked. See research/spaces/planar_mergers.md
for why these lists describe the real maze. That step is not part of this file.
-/

namespace FiniteMerger

/-- A visit: level and winding number. -/
abbrev Visit := Int × Int

/-- Lists of visits that end at level 2. Neighbouring visits differ by one level,
levels lie between 0 and 4, and there is winding only at level 2. -/
inductive Legal : List Visit → Prop
  | last (g : Int) : Legal [(2, g)]
  | step {u g v h : Int} {w : List Visit} (h0 : 0 ≤ u) (h4 : u ≤ 4) (hg : u ≠ 2 → g = 0)
      (near : v = u + 1 ∨ v = u - 1) (rest : Legal ((v, h) :: w)) :
      Legal ((u, g) :: (v, h) :: w)

/-- A play within limit `L`: from level 1 to level 2 with at most `L` crossings. -/
structure Play (L : Nat) (w : List Visit) : Prop where
  legal : Legal w
  start : ∃ t, w = (1, 0) :: t
  price : w.length ≤ L + 1

/-- One move. -/
inductive Move (k : Int) : List Visit → List Visit → Prop
  | spur (p q : List Visit) (u v a b : Int) :
      Move k (p ++ (u, a + b) :: q) (p ++ (u, a) :: (v, 0) :: (u, b) :: q)
  | tubeUp (p q : List Visit) (g : Int) :
      Move k (p ++ (1, 0) :: (2, g) :: q) (p ++ (1, 0) :: (2, g + k) :: q)
  | tubeDown (p q : List Visit) (g : Int) :
      Move k (p ++ (2, g) :: (1, 0) :: q) (p ++ (2, g + k) :: (1, 0) :: q)
  | ringUp (p q : List Visit) (g : Int) :
      Move k (p ++ (2, g) :: (3, 0) :: q) (p ++ (2, g + 1) :: (3, 0) :: q)
  | ringDown (p q : List Visit) (g : Int) :
      Move k (p ++ (3, 0) :: (2, g) :: q) (p ++ (3, 0) :: (2, g + 1) :: q)

/-- Linked within the limit `L`. -/
inductive Linked (k : Int) (L : Nat) : List Visit → List Visit → Prop
  | refl (w) : Linked k L w w
  | move {w x : List Visit} : Play L w → Play L x → Move k w x → Linked k L w x
  | symm {w x : List Visit} : Linked k L w x → Linked k L x w
  | trans {w x y : List Visit} : Linked k L w x → Linked k L x y → Linked k L w y

/-! ### Small limits -/

theorem no_play (w : List Visit) : ¬ Play 0 w := by
  intro h
  obtain ⟨t, rfl⟩ := h.start
  have hp := h.price
  cases h.legal with
  | step _ _ _ _ _ => simp at hp

theorem short_play {L : Nat} (hL : L ≤ 2) {w : List Visit} (h : Play L w) :
    ∃ g, w = [(1, 0), (2, g)] := by
  have hp := h.price
  have hl := h.legal
  obtain ⟨t, rfl⟩ := h.start
  cases hl with
  | step _ _ _ near rest =>
    cases rest with
    | last => exact ⟨_, rfl⟩
    | step _ _ _ near' rest' =>
      cases rest' with
      | last => omega
      | step _ _ _ _ _ => simp at hp; omega

/-- The winding at the end of a short play. -/
def winding (w : List Visit) : Int := (w.getLast?.map Prod.snd).getD 0

theorem short_move {k : Int} {g h : Int}
    (m : Move k [(1, 0), (2, g)] [(1, 0), (2, h)]) : h = g + k := by
  generalize hw : [((1 : Int), (0 : Int)), (2, g)] = w at m
  generalize hx : [((1 : Int), (0 : Int)), (2, h)] = x at m
  cases m with
  | spur p q u v a b =>
    have h1 := congrArg List.length hw
    have h2 := congrArg List.length hx
    simp at h1 h2
    omega
  | tubeUp p q a =>
    cases p with
    | nil => simp at hw hx; omega
    | cons c p => have := congrArg List.length hw; simp at this; omega
  | tubeDown p q a =>
    cases p with
    | nil => simp at hw
    | cons c p => have := congrArg List.length hw; simp at this; omega
  | ringUp p q a =>
    cases p with
    | nil => simp at hw
    | cons c p => have := congrArg List.length hw; simp at this; omega
  | ringDown p q a =>
    cases p with
    | nil => simp at hw
    | cons c p => have := congrArg List.length hw; simp at this; omega

theorem linked_residue {k : Int} {L : Nat} (hL : L ≤ 2) {w x : List Visit}
    (h : Linked k L w x) : winding w % k = winding x % k := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | move pw px m =>
    obtain ⟨g, rfl⟩ := short_play hL pw
    obtain ⟨h, rfl⟩ := short_play hL px
    have := short_move m
    subst this
    simp [winding, Int.add_emod_self]

theorem short_is_play {L : Nat} (hL : 1 ≤ L) (g : Int) : Play L [(1, 0), (2, g)] :=
  ⟨.step (by omega) (by omega) (fun _ => rfl) (Or.inl (by omega))
      (.last g), ⟨_, rfl⟩, by simp; omega⟩

theorem slide {k : Int} {L : Nat} (hL : 1 ≤ L) (g : Int) (n : Nat) :
    Linked k L [(1, 0), (2, g)] [(1, 0), (2, g + k * n)] := by
  induction n with
  | zero => simpa using Linked.refl _
  | succ n ih =>
    refine ih.trans (.move (short_is_play hL _) (short_is_play hL _) ?_)
    have := Move.tubeUp (k := k) [] [] (g + k * n)
    have e : g + k * ((n + 1 : Nat) : Int) = g + k * n + k := by
      rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]; omega
    rw [e]
    exact this

/-- **Limits one and two.** Plays are linked exactly when windings agree modulo `k`. -/
theorem separate {k : Int} {L : Nat} (h1 : 1 ≤ L) (h2 : L ≤ 2) (g h : Int) :
    Linked k L [(1, 0), (2, g)] [(1, 0), (2, h)] ↔ g % k = h % k := by
  constructor
  · intro l
    simpa [winding] using linked_residue h2 l
  · intro e
    obtain ⟨c, hc⟩ : k ∣ h - g := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm)
    rcases Int.le_total 0 c with hc0 | hc0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      have := slide (k := k) h1 g n
      rwa [show g + k * (n : Int) = h by omega] at this
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos hc0)
      have := slide (k := k) h1 h n
      have e2 : k * (n : Int) = -(k * c) := by rw [← hn, Int.mul_neg]
      rw [show h + k * (n : Int) = g by omega] at this
      exact this.symm

/-! ### Limit three and more -/

/-- With limit three the winding of the shortest play can be lost at level 3. -/
theorem erase {k : Int} {L : Nat} (hL : 3 ≤ L) (g : Int) :
    Linked k L [(1, 0), (2, g)] [(1, 0), (2, 0)] := by
  have long : ∀ a b : Int, Play L [(1, 0), (2, a), (3, 0), (2, b)] := fun a b =>
    ⟨.step (by omega) (by omega) (fun _ => rfl) (Or.inl (by omega))
      (.step (by omega) (by omega) (fun h => absurd rfl h) (Or.inl (by omega))
        (.step (by omega) (by omega) (fun _ => rfl) (Or.inr (by omega)) (.last b))),
      ⟨_, rfl⟩, by simp; omega⟩
  have open' : ∀ a : Int, Linked k L [(1, 0), (2, a)] [(1, 0), (2, a), (3, 0), (2, 0)] := by
    intro a
    have m := Move.spur (k := k) [(1, 0)] [] 2 3 a 0
    rw [Int.add_zero] at m
    exact .move (short_is_play (by omega) a) (long a 0) m
  have up : ∀ (n : Nat) (a : Int),
      Linked k L [(1, 0), (2, a), (3, 0), (2, 0)] [(1, 0), (2, a + n), (3, 0), (2, 0)] := by
    intro n a
    induction n with
    | zero => simpa using Linked.refl _
    | succ n ih =>
      refine ih.trans (.move (long _ _) (long _ _) ?_)
      have m := Move.ringUp (k := k) [(1, 0)] [(2, 0)] (a + n)
      rw [Int.ofNat_succ, ← Int.add_assoc]
      exact m
  have middle : Linked k L [(1, 0), (2, g), (3, 0), (2, 0)] [(1, 0), (2, 0), (3, 0), (2, 0)] := by
    rcases Int.le_total 0 g with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have := up n 0
      rw [Int.zero_add] at this
      exact this.symm
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos h)
      have := up n g
      rwa [show g + (n : Int) = 0 by omega] at this
  exact ((open' g).trans middle).trans (open' 0).symm

/-- All plays are linked to the plain one. -/
theorem all_linked {k : Int} {L : Nat} (hL : 3 ≤ L) :
    ∀ (n : Nat) (w : List Visit), w.length ≤ n → Play L w →
      Linked k L w [(1, 0), (2, 0)] := by
  intro n
  induction n with
  | zero =>
    intro w hn h
    obtain ⟨t, rfl⟩ := h.start
    simp at hn
  | succ n ih =>
    intro w hn h
    -- Removing a detour gives a shorter play.
    have cut : ∀ (p q : List Visit) (u v a b : Int),
        w = p ++ (u, a) :: (v, 0) :: (u, b) :: q →
        Legal (p ++ (u, a + b) :: q) → (∃ t, p ++ (u, a + b) :: q = (1, 0) :: t) →
        Linked k L w [(1, 0), (2, 0)] := by
      intro p q u v a b e hl hs
      subst e
      have hp := h.price
      have play : Play L (p ++ (u, a + b) :: q) := ⟨hl, hs, by simp at hp ⊢; omega⟩
      refine (Linked.symm (.move play h (.spur p q u v a b))).trans (ih _ ?_ play)
      simp at hn ⊢
      omega
    have hl := h.legal
    obtain ⟨t, rfl⟩ := h.start
    cases hl with
    | @step _ _ v1 h1 w1 _ _ _ n1 r1 =>
      have c1 : v1 = 2 ∨ v1 = 0 := by omega
      rcases c1 with rfl | rfl
      · -- Level 2 comes second.
        cases r1 with
        | last =>
          -- Lose the winding at level 3.
          exact erase hL _
        | @step _ _ v2 h2 w2 _ _ _ n2 r2 =>
          have c2 : v2 = 3 ∨ v2 = 1 := by omega
          rcases c2 with rfl | rfl
          · cases r2 with
            | @step _ _ v3 h3 w3 _ _ g2 n3 r3 =>
              obtain rfl : h2 = 0 := g2 (by omega)
              have c3 : v3 = 4 ∨ v3 = 2 := by omega
              rcases c3 with rfl | rfl
              · cases r3 with
                | @step _ _ v4 h4 w4 _ _ g3 n4 r4 =>
                  obtain rfl : h3 = 0 := g3 (by omega)
                  obtain rfl : v4 = 3 := by
                    cases r4 with
                    | last => omega
                    | step _ _ _ _ _ => omega
                  have g4 : h4 = 0 := by
                    cases r4 with
                    | step _ _ g _ _ => exact g (by omega)
                  subst g4
                  exact cut [(1, 0), (2, h1)] w4 3 4 0 0 rfl
                    (.step (by omega) (by omega) (fun _ => rfl) n1
                      (.step (by omega) (by omega) (fun h => absurd rfl h) n2 r4)) ⟨_, rfl⟩
              · refine cut [(1, 0)] w3 2 3 h1 h3 rfl
                  (.step (by omega) (by omega) (fun _ => rfl) n1 ?_) ⟨_, rfl⟩
                cases r3 with
                | last => exact .last _
                | step a b c d e => exact .step a b (fun h => absurd rfl h) d e
          · cases r2 with
            | @step _ _ v3 h3 w3 _ _ g2 n3 r3 =>
              obtain rfl : h2 = 0 := g2 (by omega)
              have c3 : v3 = 0 ∨ v3 = 2 := by omega
              rcases c3 with rfl | rfl
              · cases r3 with
                | @step _ _ v4 h4 w4 _ _ g3 n4 r4 =>
                  obtain rfl : h3 = 0 := g3 (by omega)
                  obtain rfl : v4 = 1 := by
                    cases r4 with
                    | last => omega
                    | step _ _ _ _ _ => omega
                  have g4 : h4 = 0 := by
                    cases r4 with
                    | step _ _ g _ _ => exact g (by omega)
                  subst g4
                  exact cut [(1, 0), (2, h1)] w4 1 0 0 0 rfl
                    (.step (by omega) (by omega) (fun _ => rfl) n1
                      (.step (by omega) (by omega) (fun h => absurd rfl h) n2 r4)) ⟨_, rfl⟩
              · refine cut [(1, 0)] w3 2 1 h1 h3 rfl
                  (.step (by omega) (by omega) (fun _ => rfl) n1 ?_) ⟨_, rfl⟩
                cases r3 with
                | last => exact .last _
                | step a b c d e => exact .step a b (fun h => absurd rfl h) d e
      · -- Level 0 comes second, so level 1 comes third.
        cases r1 with
        | @step _ _ v2 h2 w2 _ _ g1 n2 r2 =>
          obtain rfl : h1 = 0 := g1 (by omega)
          obtain rfl : v2 = 1 := by
            cases r2 with
            | last => omega
            | step _ _ _ _ _ => omega
          have g2 : h2 = 0 := by
            cases r2 with
            | step _ _ g _ _ => exact g (by omega)
          subst g2
          exact cut [] w2 1 0 0 0 rfl r2 ⟨_, rfl⟩

/-- **Limit three and more.** Any two plays are linked. -/
theorem merged {k : Int} {L : Nat} (hL : 3 ≤ L) {w x : List Visit}
    (hw : Play L w) (hx : Play L x) : Linked k L w x :=
  (all_linked hL _ w (Nat.le_refl _) hw).trans (all_linked hL _ x (Nat.le_refl _) hx).symm

/-- **The finite merger.** For `k > 0`, with limit one or two the residue of the
winding modulo `k` is a complete invariant with exactly the values `0, …, k-1`.
With limit three or more all plays are linked. -/
theorem finite_merger {k : Int} (hk : 0 < k) :
    (∀ w, ¬ Play 0 w) ∧
    (∀ L, 1 ≤ L → L ≤ 2 →
      (∀ w x, Play L w → Play L x → (Linked k L w x ↔ winding w % k = winding x % k)) ∧
      (∀ w, Play L w → 0 ≤ winding w % k ∧ winding w % k < k) ∧
      (∀ r, 0 ≤ r → r < k → ∃ w, Play L w ∧ winding w % k = r)) ∧
    (∀ L, 3 ≤ L → ∀ w x, Play L w → Play L x → Linked k L w x) := by
  refine ⟨no_play, fun L h1 h2 => ⟨?_, ?_, ?_⟩, fun L hL w x hw hx => merged hL hw hx⟩
  · intro w x hw hx
    obtain ⟨g, rfl⟩ := short_play h2 hw
    obtain ⟨h, rfl⟩ := short_play h2 hx
    simpa [winding] using separate (k := k) h1 h2 g h
  · intro w _
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩
  · intro r h0 hr
    exact ⟨_, short_is_play h1 r, by simpa [winding] using Int.emod_eq_of_lt h0 hr⟩

end FiniteMerger
