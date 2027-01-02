-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

/-! ### When every snap is seen -/

/-- Every notch can be made and has one outcome only. -/
def Snaps.Sure (S : Snaps V) (low top : Int) (start : Pose V → Prop) : Prop :=
  ∀ h s g, S.Comes low top start h s → (g = h + 1 ∨ g = h - 1) → low ≤ g → g ≤ top →
    ∃ t, S.Run g s t ∧ S.Still g t ∧ ∀ u, S.Run g s u → S.Still g u → u = t

/-- Whenever something snaps, what is seen changes. -/
def Snaps.Loud (S : Snaps V) (low top : Int) (start : Pose V → Prop) (see : Pose V → P) : Prop :=
  ∀ a b : (S.mech low top start see).State, (S.mech low top start see).step a b →
    b.1.2 ≠ a.1.2 → see b.1.2 ≠ see a.1.2

section necessary

variable {S : Snaps V} {low top : Int} {start : Pose V → Prop} {see : Pose V → P}

theorem comes_still {h : Int} {s : Pose V} (c : S.Comes low top start h s) : S.Still h s := by
  cases c with
  | begin _ _ _ q => exact q
  | notch _ _ _ _ _ q => exact q

theorem quiet_way (loud : S.Loud low top start see) {a b : (S.mech low top start see).State}
    {k : Nat} (p : (S.mech low top start see).Play a k b) (z : k = 0) :
    b.1.2 = a.1.2 ∧ ∀ h, (a.1.1 ≤ h ∧ h ≤ b.1.1) ∨ (b.1.1 ≤ h ∧ h ≤ a.1.1) → S.Still h a.1.2 := by
  have rest : ∀ c : (S.mech low top start see).State, S.Still c.1.1 c.1.2 := by
    intro c
    exact comes_still c.2
  induction p with
  | stay =>
    refine ⟨rfl, fun h r => ?_⟩
    have : h = a.1.1 := by omega
    rw [this]; exact rest a
  | @still k b c _ s e ih =>
    obtain ⟨e', r⟩ := ih z
    have same : c.1.2 = b.1.2 := Classical.byContradiction fun n => loud b c s n e
    refine ⟨same.trans e', fun h i => ?_⟩
    have n := s.1
    by_cases x : h = c.1.1
    · rw [x, ← e', ← same]; exact rest c
    · exact r h (by omega)
  | turn => cases z

theorem one_turn {M : Mech P} {a c : M.State} {k : Nat} (p : M.Play a k c) (one : k = 1) :
    ∃ b d, M.Play a 0 b ∧ M.step b d ∧ M.look d ≠ M.look b ∧ M.look c = M.look d := by
  induction p with
  | stay => cases one
  | still _ _ e ih =>
    obtain ⟨b, d, x, y, z, w⟩ := ih one
    exact ⟨b, d, x, y, z, e.trans w⟩
  | @turn k b c p s n _ =>
    have : k = 0 := by omega
    subst this
    exact ⟨b, c, p, s, n, rfl⟩

/-- Two turns in the same direction show the same. -/
theorem same_way (sure : S.Sure low top start) (loud : S.Loud low top start see)
    {a b d b' d' : (S.mech low top start see).State} {δ : Int} (unit : δ = 1 ∨ δ = -1)
    (p : (S.mech low top start see).Play a 0 b) (s : (S.mech low top start see).step b d)
    (n : (S.mech low top start see).look d ≠ (S.mech low top start see).look b)
    (p' : (S.mech low top start see).Play a 0 b') (s' : (S.mech low top start see).step b' d')
    (n' : (S.mech low top start see).look d' ≠ (S.mech low top start see).look b')
    (h : d.1.1 = b.1.1 + δ) (h' : d'.1.1 = b'.1.1 + δ) : d.1.2 = d'.1.2 := by
  obtain ⟨e, r⟩ := quiet_way loud p rfl
  obtain ⟨e', r'⟩ := quiet_way loud p' rfl
  have no : ∀ {b d : (S.mech low top start see).State}, (S.mech low top start see).step b d →
      (S.mech low top start see).look d ≠ (S.mech low top start see).look b →
      ¬ S.Still d.1.1 b.1.2 := by
    intro b d s n q
    exact n (by show see d.1.2 = see b.1.2; rw [q.stays s.2.2.2.1])
  have N := no s n
  have N' := no s' n'
  rw [e] at N; rw [e'] at N'
  by_cases c : b.1.1 = b'.1.1
  · obtain ⟨t, _, _, u⟩ := sure _ _ d.1.1 b.2 s.1 s.2.1 s.2.2.1
    have y := s'.2.2.2
    rw [show d'.1.1 = d.1.1 by omega, e', ← e] at y
    rw [u _ s.2.2.2.1 s.2.2.2.2, u _ y.1 y.2]
  · exfalso
    have all : ∀ h, (b.1.1 ≤ h ∧ h ≤ b'.1.1) ∨ (b'.1.1 ≤ h ∧ h ≤ b.1.1) → S.Still h a.1.2 := by
      intro h i
      by_cases x : (a.1.1 ≤ h ∧ h ≤ b.1.1) ∨ (b.1.1 ≤ h ∧ h ≤ a.1.1)
      · exact r h x
      · exact r' h (by omega)
    by_cases x : (b.1.1 ≤ d.1.1 ∧ d.1.1 ≤ b'.1.1) ∨ (b'.1.1 ≤ d.1.1 ∧ d.1.1 ≤ b.1.1)
    · exact N (all _ x)
    · exact N' (all _ (by omega))

theorem climb (sure : S.Sure low top start) : ∀ (n : Nat) (a : (S.mech low top start see).State),
    a.1.1 + n = top → ∃ k b, (S.mech low top start see).Play a k b ∧ b.1.1 = top
  | 0, a, e => ⟨0, a, .stay, by omega⟩
  | n + 1, a, e => by
    have l := (comes_range a.2).1
    obtain ⟨t, r, q, _⟩ := sure _ _ (a.1.1 + 1) a.2 (.inl rfl) (by omega) (by omega)
    let c : (S.mech low top start see).State :=
      ⟨(a.1.1 + 1, t), .notch a.2 (.inl rfl) (by omega) (by omega) r q⟩
    have s : (S.mech low top start see).step a c :=
      ⟨.inl rfl, by show low ≤ a.1.1 + 1; omega, by show a.1.1 + 1 ≤ top; omega, r, q⟩
    obtain ⟨k, p, _⟩ := Mech.Play.one s
    obtain ⟨k', b, p', h⟩ := climb sure n c (by show a.1.1 + 1 + n = top; omega)
    exact ⟨k + k', b, p.trans p', h⟩

end necessary

theorem first_move {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    (k = 0 ∧ p = q) ∨ ∃ j m, k = j + 1 ∧ Z.move p m ∧ Z.Route m j q := by
  induction r with
  | stay => exact .inl ⟨rfl, rfl⟩
  | @move k q r _ m ih =>
    rcases ih with ⟨e, f⟩ | ⟨j, n, e, f, g⟩
    · subst f; exact .inr ⟨k, r, rfl, m, by rw [e]; exact .stay⟩
    · exact .inr ⟨k, n, rfl, f, by rw [e]; exact .move g m⟩

/-- At most one move leads on from `q`. -/
def Narrow (Z : Puzzle P) (q : P) : Prop := ∀ r r', Z.move q r → Z.move q r' → r = r'

theorem least_number {Q : Nat → Prop} (ex : ∃ n, Q n) : ∃ n, Q n ∧ ∀ m, m < n → ¬ Q m := by
  obtain ⟨n, h⟩ := ex
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases c : ∃ m, m < n ∧ Q m
    · obtain ⟨m, l, q⟩ := c; exact ih m l q
    · exact ⟨n, h, fun m l q => c ⟨m, l, q⟩⟩

theorem most_of (f : X → Nat) : ∀ l : List X, ∃ M, ∀ x, x ∈ l → f x ≤ M
  | [] => ⟨0, by intro _ h; cases h⟩
  | a :: l => by
    obtain ⟨M, h⟩ := most_of f l
    refine ⟨M + f a, fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h x m; omega

open Classical in
/-- The plan for a puzzle with at most two moves everywhere and a narrow place in reach. Every
position is there twice. In one copy turning up leads to the next narrow place, in the other one
turning down does. -/
theorem narrow_plan [fin : Listed P] (Z : Puzzle P)
    (two : ∀ p a b c, Z.move p a → Z.move p b → Z.move p c → a = b ∨ a = c ∨ b = c)
    (out : ∀ p, ∃ k q, Z.Route p k q ∧ Narrow Z q) :
    ∃ N : Plan (P × Bool), N.places.length ≤ 2 * size P ∧
      (∀ {t x y}, N.next t x = some y → Z.move x.1 y.1) ∧
      ∀ x q, Z.move x.1 q → ∃ t c, N.next t x = some (q, c) := by
  have far : ∀ p, ∃ n, (∃ q, Z.Route p n q ∧ Narrow Z q) ∧
      ∀ m, m < n → ¬ ∃ q, Z.Route p m q ∧ Narrow Z q := fun p => least_number (out p)
  let α : P → Nat := fun p => (far p).choose
  have hα : ∀ p, _ := fun p => (far p).choose_spec
  have split : ∀ p, ∃ so : Option P × Option P,
      (∀ q, so.1 = some q → Z.move p q ∧ α q < α p) ∧ (∀ q, so.2 = some q → Z.move p q) ∧
        ∀ q, Z.move p q → so.1 = some q ∨ so.2 = some q := by
    intro p
    obtain ⟨⟨q, r, nq⟩, _⟩ := hα p
    rcases first_move r with ⟨_, e⟩ | ⟨j, m, e, mv, r'⟩
    · subst e
      by_cases c : ∃ q, Z.move p q
      · obtain ⟨q, mq⟩ := c
        refine ⟨(none, some q), (by intro _ h; cases h), fun q' h => ?_, fun q' h => ?_⟩
        · injection h with h; rw [← h]; exact mq
        · exact .inr (by rw [nq _ _ mq h])
      · exact ⟨(none, none), (by intro _ h; cases h), (by intro _ h; cases h),
          fun q' h => absurd ⟨q', h⟩ c⟩
    · have less : α m < α p := by
        refine Nat.lt_of_le_of_lt (Nat.not_lt.1 fun l => (hα m).2 j l ⟨q, r', nq⟩) ?_
        show j < (far p).choose
        omega
      by_cases c : ∃ q, Z.move p q ∧ q ≠ m
      · obtain ⟨q', mq, ne⟩ := c
        refine ⟨(some m, some q'), fun a h => ?_, fun a h => ?_, fun a h => ?_⟩
        · injection h with h; rw [← h]; exact ⟨mv, less⟩
        · injection h with h; rw [← h]; exact mq
        · rcases two p a m q' h mv mq with h | h | h
          · exact .inl (by rw [h])
          · exact .inr (by rw [h])
          · exact absurd h.symm ne
      · refine ⟨(some m, none), fun a h => ?_, (by intro _ h; cases h), fun a h => .inl ?_⟩
        · injection h with h; rw [← h]; exact ⟨mv, less⟩
        · rw [Classical.byContradiction fun n => c ⟨a, h, fun e => n e.symm⟩]
  let so : P → Option P × Option P := fun p => (split p).choose
  have hs : ∀ p, _ := fun p => (split p).choose_spec
  obtain ⟨M, hM⟩ := most_of α fin.all
  let next : Bool → P × Bool → Option (P × Bool) := fun t x =>
    (if t = x.2 then (so x.1).1 else (so x.1).2).map fun q => (q, t)
  let rank : Bool → P × Bool → Nat := fun t x =>
    if t = x.2 then α x.1 else 1 + match (so x.1).2 with
      | none => 0
      | some q => α q
  have nextE : ∀ {t x y}, next t x = some y → y.2 = t ∧
      (if t = x.2 then (so x.1).1 else (so x.1).2) = some y.1 := by
    intro t x y h
    obtain ⟨q, a, b⟩ := Option.map_eq_some'.1 h
    subst b; exact ⟨rfl, a⟩
  obtain ⟨l, nd, sub, le⟩ := once_each (pairs fin.all [true, false])
  rw [pairs_length] at le
  refine ⟨⟨l, nd, fun x => sub _ (pairs_mem (by cases x.2 <;> simp) (fin.complete x.1)), next,
    fun x => x.2, fun h => (nextE h).1, rank, ?_, M + 1, ?_⟩, ?_, ?_, ?_⟩
  · intro t x y h
    obtain ⟨a, b⟩ := nextE h
    show (if t = y.2 then _ else _) < (if t = x.2 then _ else _)
    rw [if_pos a.symm]
    by_cases c : t = x.2
    · rw [if_pos c] at b ⊢
      exact ((hs x.1).1 _ b).2
    · rw [if_neg c] at b ⊢
      rw [b]; show α y.1 < 1 + α y.1; omega
  · intro t x
    show (if t = x.2 then _ else _) ≤ _
    split
    · have := hM x.1 (fin.complete _); omega
    · split
      · omega
      · rename_i q _; have := hM q (fin.complete _); omega
  · show l.length ≤ _
    have : fin.all.length * [true, false].length = 2 * size P := Nat.mul_comm _ _
    omega
  · intro t x y h
    have b := (nextE h).2
    by_cases c : t = x.2
    · rw [if_pos c] at b; exact ((hs x.1).1 _ b).1
    · rw [if_neg c] at b; exact (hs x.1).2.1 _ b
  · intro x q h
    rcases (hs x.1).2.2 q h with a | a
    · refine ⟨x.2, x.2, ?_⟩
      show Option.map _ (if x.2 = x.2 then _ else _) = _
      rw [if_pos rfl]; show Option.map _ (split x.1).choose.1 = _; rw [a]; rfl
    · refine ⟨!x.2, !x.2, ?_⟩
      show Option.map _ (if (!x.2) = x.2 then _ else _) = _
      rw [if_neg (by cases x.2 <;> simp)]
      show Option.map _ (split x.1).choose.2 = _; rw [a]; rfl

theorem Plan.sure (N : Plan X) : N.springs.snaps.Sure (- N.R) N.R Plan.Start := by
  intro h s g c n l m
  obtain ⟨x, e, a⟩ := Plan.comes_at c
  subst e
  rcases Plan.notch a n l m with b | ⟨t, y, e, p⟩
  · exact ⟨_, .rest, Plan.still_at l m b.2.2, fun u r _ => (Plan.still_at l m b.2.2).stays r⟩
  · exact ⟨_, (Plan.avalanche l m e p).1, Plan.still_at l m (Plan.early_next l m e p).2.2,
      (Plan.avalanche l m e p).2⟩

open Classical in
/-- **One knob without silent snaps.** Ask that every notch can be made and has one outcome, and
that what is seen changes whenever something snaps. Then one knob plays exactly the finite puzzles
with two properties. No position has more than two moves. From every position one can come to a
position with at most one move. At most six parts for each position are enough. -/
theorem loud_knob [Nonempty P] [fin : Listed P] (Z : Puzzle P) :
    (∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.snaps.Sure (- top) top start ∧ S.snaps.Loud (- top) top start see ∧
        S.parts.length ≤ 6 * size P ∧ (S.snaps.mech (- top) top start see).Is Z) ↔
    (∀ p a b c, Z.move p a → Z.move p b → Z.move p c → a = b ∨ a = c ∨ b = c) ∧
      ∀ p, ∃ k q, Z.Route p k q ∧ Narrow Z q := by
  constructor
  · intro ⟨V, S, top, start, see, sure, loud, _, is⟩
    have turns : ∀ (s : (S.snaps.mech (- top) top start see).State) q,
        Z.move ((S.snaps.mech (- top) top start see).look s) q → ∃ b d,
          (S.snaps.mech (- top) top start see).Play s 0 b ∧
          (S.snaps.mech (- top) top start see).step b d ∧
          (S.snaps.mech (- top) top start see).look d ≠
            (S.snaps.mech (- top) top start see).look b ∧ see d.1.2 = q := by
      intro s q m
      obtain ⟨t, p, e⟩ := (is.same s 1 q).2 (.move .stay m)
      obtain ⟨b, d, x, y, z, w⟩ := one_turn p rfl
      exact ⟨b, d, x, y, z, w.symm.trans e⟩
    constructor
    · intro p a b c ma mb mc
      obtain ⟨s, e⟩ := is.shows p
      subst e
      obtain ⟨a1, a2, pa, sa, na, ea⟩ := turns s a ma
      obtain ⟨b1, b2, pb, sb, nb, eb⟩ := turns s b mb
      obtain ⟨c1, c2, pc, sc, nc, ec⟩ := turns s c mc
      have up := @same_way P V S.snaps (- top) top start see sure loud s
      subst ea; subst eb; subst ec
      rcases sa.1 with ha | ha <;> rcases sb.1 with hb | hb <;> rcases sc.1 with hc | hc
      · exact .inl (by rw [up (δ := 1) (.inl rfl) pa sa na pb sb nb ha hb])
      · exact .inl (by rw [up (δ := 1) (.inl rfl) pa sa na pb sb nb ha hb])
      · exact .inr (.inl (by rw [up (δ := 1) (.inl rfl) pa sa na pc sc nc ha hc]))
      · exact .inr (.inr (by rw [up (δ := -1) (.inr rfl) pb sb nb pc sc nc (by omega)
          (by omega)]))
      · exact .inr (.inr (by rw [up (δ := 1) (.inl rfl) pb sb nb pc sc nc hb hc]))
      · exact .inr (.inl (by rw [up (δ := -1) (.inr rfl) pa sa na pc sc nc (by omega)
          (by omega)]))
      · exact .inl (by rw [up (δ := -1) (.inr rfl) pa sa na pb sb nb (by omega)
          (by omega)])
      · exact .inl (by rw [up (δ := -1) (.inr rfl) pa sa na pb sb nb (by omega)
          (by omega)])
    · intro p
      obtain ⟨s, e⟩ := is.shows p
      subst e
      have r := comes_range s.2
      obtain ⟨k, b, pl, h⟩ := climb sure (see := see) (top - s.1.1).toNat s (by
        have := Int.toNat_of_nonneg (show 0 ≤ top - s.1.1 by omega); omega)
      refine ⟨k, _, (is.same s k _).1 ⟨b, pl, rfl⟩, fun q q' m m' => ?_⟩
      obtain ⟨a1, a2, pa, sa, na, ea⟩ := turns b q m
      obtain ⟨b1, b2, pb, sb, nb, eb⟩ := turns b q' m'
      have down : ∀ {a1 a2}, (S.snaps.mech (- top) top start see).Play b 0 a1 →
          (S.snaps.mech (- top) top start see).step a1 a2 →
          (S.snaps.mech (- top) top start see).look a2 ≠
            (S.snaps.mech (- top) top start see).look a1 → a2.1.1 = a1.1.1 + -1 := by
        intro a1 a2 pa sa na
        rcases sa.1 with ha | ha
        · exfalso
          obtain ⟨e, r⟩ := quiet_way loud pa rfl
          have q := r a2.1.1 (.inr ⟨by omega, by have := sa.2.2.1; omega⟩)
          rw [← e] at q
          exact na (by show see a2.1.2 = see a1.1.2; rw [q.stays sa.2.2.2.1])
        · exact ha
      rw [← ea, ← eb, same_way sure loud (.inr rfl) pa sa na pb sb nb (down pa sa na)
        (down pb sb nb)]
  · intro ⟨two, out⟩
    obtain ⟨N, len, mv, all⟩ := narrow_plan Z two out
    let see : Pose (Plan.Part (P × Bool)) → P := fun s =>
      if h : ∃ x, s = Plan.at_ x then h.choose.1 else Classical.choice inferInstance
    have shown : ∀ x : P × Bool, see (Plan.at_ x) = x.1 := by
      intro x
      have h : ∃ y, Plan.at_ x = Plan.at_ y := ⟨x, rfl⟩
      show dite _ _ _ = _
      rw [dif_pos h, ← Plan.at_inj h.choose_spec]
    refine ⟨_, N.springs, N.R, Plan.Start, see, N.sure, ?_, ?_, ?_⟩
    · intro a b s ne
      obtain ⟨x, e, _⟩ := Plan.state_at (N := N) a
      rcases Plan.outcome e s with ⟨_, f⟩ | ⟨t, y, e', _, f⟩
      · exact absurd (f.trans e.symm) ne
      · rw [e, f, shown, shown]
        intro c
        have := mv e'
        rw [c] at this
        exact Z.changes _ this
    · show N.list.length ≤ _
      rw [N.list_length]; omega
    · refine Mech.is_iff.2 ((N.machine_plays (look := fun x => x.1) shown).trans ?_)
      refine ⟨fun x p => x.1 = p, Match.of_steps (fun r => r.symm) ?_ ?_, fun x => ⟨_, rfl⟩,
        fun p => ⟨(p, true), rfl⟩⟩
      · intro x p y r ⟨t, e⟩
        subst r
        have m := mv e
        have ne : y.1 ≠ x.1 := fun c => by rw [c] at m; exact Z.changes _ m
        exact ⟨1, y.1, .turn (M := Z.mech) .stay m ne, rfl, fun c => absurd c ne, fun _ => rfl⟩
      · intro x p q r m
        subst r
        obtain ⟨t, c, e⟩ := all x q m
        have ne : q ≠ x.1 := fun c => by
          have m : Z.move x.1 q := m
          rw [c] at m; exact Z.changes _ m
        exact ⟨1, (q, c), .turn (M := N.mech fun x => x.1) .stay ⟨t, e⟩ ne, rfl,
          fun c => absurd c ne, fun _ => rfl⟩

end OneKnob
#print axioms OneKnob.loud_knob
