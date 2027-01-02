-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.


/-! ### One box, a puzzle for every number of hands -/

/-- The box for a whole row of puzzles. `(p, some a)` also shows `p`. The box has just come there by
a move for which `a` springs had to be held, and these springs are still caught. -/
def row (Z : Nat → Puzzle P) (n : Nat) : Kit P where
  Base := P × Option (Fin (n + 1))
  slide c d := match c.2, d.2 with
    | none, some a => (Z (a.val + 1)).move c.1 d.1
    | some _, none => d.1 = c.1
    | _, _ => False
  springs := n
  fits c f := match c.2 with
    | none => True
    | some a => ∀ i, i.val < a.val → f i = true
  look c _ := c.1

/-- **Exactly the growing rows.** Let there be a puzzle `Z h` for every number `h` of hands. There is
one box with `n` touchable sprung plates, one-way slides allowed, that is `Z h` for every player
with `h` hands, `h` from 1 on, exactly when
* every move for `h` hands is also a move for `h + 1` hands, and
* more than `n + 1` hands add nothing. -/
theorem hands_row (Z : Nat → Puzzle P) (n : Nat) :
    (∃ K : Kit P, K.springs = n ∧ ∀ h, 1 ≤ h → (K.mech h).Is (Z h)) ↔
      (∀ h, 1 ≤ h → ∀ p q, (Z h).move p q → (Z (h + 1)).move p q) ∧
      (∀ h, n + 1 ≤ h → ∀ p q, (Z h).move p q → (Z (n + 1)).move p q) := by
  constructor
  · rintro ⟨K, rfl, is⟩
    exact ⟨fun h one _ _ => more_hands (Nat.le_succ h) (is h one) (is (h + 1) (by omega)),
      fun h le _ _ => spare_hands (Nat.le_refl _) (is h (by omega)) (is _ (by omega))⟩
  · rintro ⟨grow, stop⟩
    have mono : ∀ h d p q, 1 ≤ h → (Z h).move p q → (Z (h + d)).move p q := by
      intro h d p q one m
      induction d with
      | zero => exact m
      | succ d ih => exact grow (h + d) (by omega) _ _ ih
    have blind : (row Z n).Blind := fun _ _ _ => rfl
    refine ⟨row Z n, rfl, fun h one => is_of (fun p => ⟨⟨(p, none), none_on _, none_on _, trivial,
      by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_⟩
    · intro a b s ne
      have ne : b.base.1 ≠ a.base.1 := ne
      show (Z h).move a.base.1 b.base.1
      cases s with
      | jump i _ _ _ h _ => exact absurd (by rw [h]) ne
      | grip i _ _ _ h _ => exact absurd (by rw [h]) ne
      | release _ _ h _ => exact absurd (by rw [h]) ne
      | push i _ _ _ h _ => exact absurd (by rw [h]) ne
      | slide calm free h1 h2 h3 =>
        obtain ⟨⟨p, oa⟩, fa, ga, oka, fewa⟩ := a
        obtain ⟨⟨q, ob⟩, fb, gb, okb, fewb⟩ := b
        cases oa with
        | some x =>
          cases ob with
          | some y => exact absurd h1 id
          | none => exact absurd h1 ne
        | none =>
          cases ob with
          | none => exact absurd h1 id
          | some x =>
            have m : (Z (x.val + 1)).move p q := h1
            have h2 : fb = fa := h2
            have okb : ∀ i : Fin n, i.val < x.val → fb i = true := okb
            have c := count_mono (f := upto n x.val) (g := ga) fun i hi => by
              cases e : ga i with
              | true => rfl
              | false =>
                have on := okb i (upto_on.1 hi)
                rw [h2] at on
                exact absurd ⟨on, trivial⟩ (calm i e)
            rw [count_upto (Nat.le_of_lt_succ x.isLt)] at c
            have free : count n ga + 1 ≤ h := free
            have e : x.val + 1 + (h - (x.val + 1)) = h := by omega
            have r := mono _ (h - (x.val + 1)) _ _ (by omega) m
            rwa [e] at r
    · intro a q m
      have m : (Z h).move a.base.1 q := m
      -- First the box comes to the plain arrangement of the same position.
      have home : ∃ b : (row Z n).State h, ((row Z n).mech h).Play a 0 b ∧
          b.base = (a.base.1, none) := by
        obtain ⟨b, p, e, no, calm⟩ := Kit.rests blind a
        cases o : b.base.2 with
        | none =>
          refine ⟨b, p, ?_⟩
          rw [← e, ← o]
          rfl
        | some x =>
          let c : (row Z n).State h := ⟨(b.base.1, none), b.pushed, b.held, trivial, b.few⟩
          have s : ((row Z n).mech h).step b c := by
            refine .slide calm (by rw [no, count_none]; exact one) ?_ rfl rfl
            show (row Z n).slide b.base (b.base.1, none)
            obtain ⟨bb, _, _, _, _⟩ := b
            obtain ⟨b1, b2⟩ := bb
            have o : b2 = some x := o
            subst o
            exact rfl
          refine ⟨c, p.still s rfl, ?_⟩
          show (b.base.1, none) = _
          rw [e]
      obtain ⟨b, p, e⟩ := home
      have fits : ∀ f, (row Z n).fits b.base f := fun f => by rw [e]; exact trivial
      -- The number of springs that have to be held.
      have ⟨x, xn, xh, mx⟩ : ∃ x, x ≤ n ∧ x + 1 ≤ h ∧ (Z (x + 1)).move a.base.1 q := by
        by_cases c : n + 1 ≤ h
        · exact ⟨n, Nat.le_refl n, c, stop h c _ _ m⟩
        · refine ⟨h - 1, by omega, by omega, ?_⟩
          rw [Nat.sub_add_cancel one]
          exact m
      have p' := Kit.press_all blind b fits (k := x) xn (by omega)
      let c : (row Z n).State h := ⟨(q, some ⟨x, Nat.lt_succ_of_le xn⟩), upto n x, upto n x,
        fun _ hi => upto_on.2 hi, by
          show count n (upto n x) ≤ h
          rw [count_upto xn]; omega⟩
      refine ⟨c, (p.trans p').turn (.slide Kit.calm_upto ?_ ?_ rfl rfl) fun y => ?_, rfl⟩
      · show count n (upto n x) + 1 ≤ h
        rw [count_upto xn]; exact xh
      · show (row Z n).slide b.base _
        rw [e]
        exact mx
      · have y : q = b.base.1 := y
        rw [e] at y
        have y : q = a.base.1 := y
        rw [← y] at mx
        exact (Z (x + 1)).changes _ mx

/-! ### A finite box stays finite -/

/-- All settings of `n` plates. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (settings n).bind fun f => [fun i => Fin.cases false f i, fun i => Fin.cases true f i]

theorem mem_settings : ∀ (n : Nat) (f : Fin n → Bool), f ∈ settings n
  | 0, f => by
    have : f = fun _ => false := funext fun i => i.elim0
    rw [this]
    exact List.mem_singleton.2 rfl
  | n + 1, f => by
    refine List.mem_bind.2 ⟨fun i => f i.succ, mem_settings n _, ?_⟩
    have : f = fun i => Fin.cases (f 0) (fun i => f i.succ) i := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases e : f 0 with
    | false => rw [e] at this; exact List.mem_cons.2 (.inl this)
    | true =>
      rw [e] at this
      exact List.mem_cons.2 (.inr (List.mem_singleton.2 this))

open Classical in
/-- **Springs and hands add no new mechanism.** If the other parts of the box have finitely many
arrangements, then the box in the hands of a player has finitely many states. -/
theorem stays_small (K : Kit P) (l : Listed K.Base) (h : Nat) : (K.mech h).Small := by
  refine ⟨K.mech h, ⟨⟨l.all.bind fun c => (settings K.springs).bind fun f =>
    (settings K.springs).filterMap fun g =>
      if x : K.fits c f ∧ count K.springs g ≤ h then some ⟨c, f, g, x.1, x.2⟩ else none, ?_⟩⟩,
    Alike.refl _⟩
  intro a
  refine List.mem_bind.2 ⟨a.base, l.complete _, List.mem_bind.2 ⟨a.pushed, mem_settings _ _,
    List.mem_filterMap.2 ⟨a.held, mem_settings _ _, ?_⟩⟩⟩
  rw [dif_pos ⟨a.ok, a.few⟩]
  rfl

/-! ### Parts that settle by themselves -/

/-- One self-move after the other. -/
inductive Selfs {S : Type} (auto : S → S → Prop) (a : S) : S → Prop
  | stay : Selfs auto a a
  | more {b c} : Selfs auto a b → auto b c → Selfs auto a c

/-- Nothing moves by itself. -/
def AtRest {S : Type} (auto : S → S → Prop) (a : S) : Prop := ∀ b, ¬ auto a b

/-- The mechanism with parts that move by themselves. They are faster than the player, who can act
only when they are at rest. -/
def eager (M : Mech P) (auto : M.State → M.State → Prop) : Mech P :=
  ⟨M.State, fun a b => auto a b ∨ (AtRest auto a ∧ M.step a b), M.look⟩

/-- The mechanism that has only the states at rest. One step is a step of the player together with
all that then happens by itself. -/
def rested (M : Mech P) (auto : M.State → M.State → Prop) : Mech P :=
  ⟨{ a // AtRest auto a }, fun a b => ∃ c, M.step a.1 c ∧ Selfs auto c b.1, fun a => M.look a.1⟩

section settle

variable {M : Mech P} {auto : M.State → M.State → Prop}

theorem Selfs.look (calm : ∀ a b, auto a b → M.look b = M.look a) {a b : M.State}
    (s : Selfs auto a b) : M.look b = M.look a := by
  induction s with
  | stay => rfl
  | more _ x ih => exact (calm _ _ x).trans ih

theorem Selfs.play (calm : ∀ a b, auto a b → M.look b = M.look a) {a b : M.State}
    (s : Selfs auto a b) : (eager M auto).Play a 0 b := by
  induction s with
  | stay => exact .stay
  | more _ x ih => exact ih.still (.inl x) (calm _ _ x)

theorem Selfs.first {S : Type} {auto : S → S → Prop} {a b c : S} (x : auto a b)
    (s : Selfs auto b c) : Selfs auto a c := by
  induction s with
  | stay => exact .more .stay x
  | more _ y ih => exact .more ih y

/-- If settling always ends, every state has an outcome. -/
theorem outcome {S : Type} {auto : S → S → Prop} (ends : WellFounded fun b a => auto a b) (a : S) :
    ∃ b, Selfs auto a b ∧ AtRest auto b := by
  induction a using ends.induction with
  | h a ih =>
    by_cases c : AtRest auto a
    · exact ⟨a, .stay, c⟩
    · obtain ⟨b, hb⟩ := Classical.not_forall.1 c
      obtain ⟨d, s, r⟩ := ih b (Classical.not_not.1 hb)
      exact ⟨d, .first (Classical.not_not.1 hb) s, r⟩

/-- **Settling with one outcome adds nothing.** Some parts move by themselves as soon as they can.
Suppose that this always ends, that it has one outcome from every state, and that it is not seen.
Then the mechanism plays like the one that has only the states at rest. -/
theorem settling (ends : WellFounded fun b a => auto a b)
    (one : ∀ a b c, Selfs auto a b → AtRest auto b → Selfs auto a c → AtRest auto c → b = c)
    (calm : ∀ a b, auto a b → M.look b = M.look a) : Alike (eager M auto) (rested M auto) := by
  refine ⟨fun a b => Selfs auto a b.1, Match.of_steps (fun r => r.look calm) ?_ ?_, fun a => ?_,
    fun b => ⟨b.1, .stay⟩⟩
  · rintro a ⟨b, rest⟩ c r (s | ⟨rest', s⟩)
    · -- A self-move leaves the outcome alone.
      obtain ⟨d, s', rest'⟩ := outcome ends c
      cases one _ _ _ r rest (.first s s') rest'
      exact ⟨0, ⟨b, rest⟩, .stay, s', fun _ => rfl, fun ne => absurd (calm _ _ s) ne⟩
    · cases one _ _ _ r rest .stay rest'
      obtain ⟨d, s', rest''⟩ := outcome ends c
      obtain ⟨k, p, o⟩ := Mech.Play.one (M := rested M auto) (a := ⟨b, rest⟩) (b := ⟨d, rest''⟩)
        ⟨c, s, s'⟩
      have e : (rested M auto).look ⟨d, rest''⟩ = M.look c := s'.look calm
      rw [e] at o
      exact ⟨k, _, p, s', fun x => (o.resolve_right fun y => y.2 x).1,
        fun x => (o.resolve_left fun y => x y.2).1⟩
  · rintro a ⟨b, rest⟩ ⟨d, rest'⟩ r ⟨c, s, s'⟩
    have back : (eager M auto).Play a 0 b := r.play calm
    have step : (eager M auto).step b c := .inr ⟨rest, s⟩
    obtain ⟨k, p, o⟩ := Mech.Play.one step
    have e : (rested M auto).look ⟨d, rest'⟩ = M.look c := s'.look calm
    have q := (back.trans p).trans (s'.play calm)
    refine ⟨k, d, by simpa using q, .stay, fun x => ?_, fun x => ?_⟩
    · rw [e] at x
      exact (o.resolve_right fun y => y.2 x).1
    · rw [e] at x
      exact (o.resolve_left fun y => x y.2).1
  · obtain ⟨b, s, rest⟩ := outcome ends a
    exact ⟨⟨b, rest⟩, s⟩

end settle

end SpringHands

#print axioms SpringHands.hands_and_springs
#print axioms SpringHands.loads_both
#print axioms SpringHands.hands_row
#print axioms SpringHands.stays_small
#print axioms SpringHands.settling
