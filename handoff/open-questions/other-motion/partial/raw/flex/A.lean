-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace FlexiblePart

open Motion

/-! ### The strip and its moves -/

/-- Change one entry. -/
def put {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

theorem put_self {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) : put f i (f i) = f := by
  funext j; unfold put; split <;> simp_all

theorem put_put {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (a b : α) :
    put (put f i a) i b = put f i b := by
  funext j; unfold put; split <;> rfl

theorem put_at {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (a : α) : put f i a i = a := by
  simp [put]

/-- A strip that passes `n` plates in a row. Each plate has places in `A`. The strip has `n + 1`
sites, one before each plate and one after the last plate, and at each site it has a bend in `W`.
The gate at plate `i` says which bends before and after the plate go with which place of the plate.
The two ends may be clamped or free. -/
structure Strip (n : Nat) (A W : Type) where
  first : W → Prop
  gate : Fin n → W → A → W → Prop
  last : W → Prop

variable {n : Nat} {A W : Type}

/-- The strip with the bends `s` fits the plates at `p`. -/
structure Strip.Fits (S : Strip n A W) (p : Fin n → A) (s : Fin (n + 1) → W) : Prop where
  first : S.first (s 0)
  gate : ∀ i : Fin n, S.gate i (s i.castSucc) (p i) (s i.succ)
  last : S.last (s (Fin.last n))

/-- The strip has some shape that fits the plates at `p`. -/
def Strip.Accepts (S : Strip n A W) (p : Fin n → A) : Prop := ∃ s, S.Fits p s

/-- The strip shows the rule `L`. Exactly the legal settings of the plates leave room for it. -/
def Strip.Shows (S : Strip n A W) (L : (Fin n → A) → Prop) : Prop := ∀ p, S.Accepts p ↔ L p

/-- The mechanism made of the plates and the strip. In one step one plate goes to a next place while
the strip rests, or the strip changes its bend at one site while the plates rest. Only the plates
are seen. -/
def Strip.mech (near : A → A → Prop) (L : (Fin n → A) → Prop) (S : Strip n A W)
    (sound : ∀ p, S.Accepts p → L p) : Mech { p // L p } where
  State := { x : (Fin n → A) × (Fin (n + 1) → W) // S.Fits x.1 x.2 }
  step x y := (∃ i a, near (x.1.1 i) a ∧ y.1.1 = put x.1.1 i a ∧ y.1.2 = x.1.2) ∨
    (y.1.1 = x.1.1 ∧ ∃ j w, y.1.2 = put x.1.2 j w)
  look x := ⟨x.1.1, sound _ ⟨_, x.2⟩⟩

/-- The puzzle of a rule. The positions are the legal settings, and a move takes one plate to a
next place. -/
def settings (near : A → A → Prop) (L : (Fin n → A) → Prop) : Puzzle { p // L p } where
  move p q := ∃ i a, near (p.1 i) a ∧ a ≠ p.1 i ∧ q.1 = put p.1 i a
  changes p := by
    rintro ⟨i, a, _, ne, e⟩
    exact ne (by rw [e, put_at])

/-- **The strip plays the rule `L`.** It shows exactly the legal settings, and from every shape of
the strip exactly the plays of the puzzle are possible, with the same number of plate moves. -/
def Strip.Plays (near : A → A → Prop) (S : Strip n A W) (L : (Fin n → A) → Prop) : Prop :=
  ∃ sound : ∀ p, S.Accepts p → L p, (S.mech near L sound).Is (settings near L)

theorem Strip.Plays.shows {near : A → A → Prop} {S : Strip n A W} {L : (Fin n → A) → Prop}
    (h : S.Plays near L) : S.Shows L := by
  obtain ⟨sound, h⟩ := h
  refine fun p => ⟨sound p, fun l => ?_⟩
  obtain ⟨s, e⟩ := h.shows ⟨p, l⟩
  have e : s.1.1 = p := congrArg Subtype.val e
  exact ⟨s.1.2, e ▸ s.2⟩

/-- Every step of the strip and the plates can be taken back. -/
theorem Strip.fair {near : A → A → Prop} (sym : ∀ a b, near a b → near b a)
    {L : (Fin n → A) → Prop} (S : Strip n A W) (sound : ∀ p, S.Accepts p → L p) :
    (S.mech near L sound).Fair := by
  rintro ⟨⟨p, s⟩, x⟩ ⟨⟨q, t⟩, y⟩ (⟨i, a, h, e, e'⟩ | ⟨e, j, w, e'⟩)
  · refine .inl ⟨i, p i, ?_, ?_, e'.symm⟩
    · show near (q i) (p i)
      have e : q = put p i a := e
      rw [e, put_at]; exact sym _ _ h
    · show p = put q i (p i)
      have e : q = put p i a := e
      rw [e, put_put, put_self]
  · refine .inr ⟨e.symm, j, s j, ?_⟩
    show s = put t j (s j)
    have e' : t = put s j w := e'
    rw [e', put_put, put_self]

/-- The strip goes from one shape to another one, one bend at a time, while the plates rest. -/
inductive Strip.Bends (S : Strip n A W) (p : Fin n → A) (s : Fin (n + 1) → W) :
    (Fin (n + 1) → W) → Prop
  | rest : S.Bends p s s
  | bend {t} (j w) : S.Bends p s t → S.Fits p (put t j w) → S.Bends p s (put t j w)

section bends

variable {S : Strip n A W} {p : Fin n → A} {s t u : Fin (n + 1) → W}

theorem Strip.Bends.fits (x : S.Fits p s) (h : S.Bends p s t) : S.Fits p t := by
  cases h with
  | rest => exact x
  | bend _ _ _ y => exact y

theorem Strip.Bends.trans (h : S.Bends p s t) (h' : S.Bends p t u) : S.Bends p s u := by
  induction h' with
  | rest => exact h
  | bend j w _ x ih => exact .bend j w ih x

theorem Strip.Bends.symm (x : S.Fits p s) (h : S.Bends p s t) : S.Bends p t s := by
  induction h with
  | rest => exact .rest
  | @bend t j w h _ ih =>
    have e : put (put t j w) j (t j) = t := by rw [put_put, put_self]
    have q : S.Bends p (put t j w) (put (put t j w) j (t j)) :=
      .bend j (t j) .rest (e.symm ▸ h.fits x)
    rw [e] at q
    exact q.trans ih

/-- **Sweep.** Two shapes fit the same plates. If at every plate the second one fits before the
plate and the first one after it, then the strip gets from one to the other site by site. -/
theorem Strip.sweep (x : S.Fits p s) (y : S.Fits p t)
    (mix : ∀ i : Fin n, S.gate i (t i.castSucc) (p i) (s i.succ)) : S.Bends p s t := by
  let mid : Nat → Fin (n + 1) → W := fun k j => if j.val < k then t j else s j
  have good : ∀ k, S.Fits p (mid k) := by
    intro k
    refine ⟨?_, fun i => ?_, ?_⟩
    · show S.first (if _ then _ else _)
      split
      · exact y.first
      · exact x.first
    · show S.gate i (if i.val < k then _ else _) (p i) (if i.val + 1 < k then _ else _)
      split <;> split
      · exact y.gate i
      · exact mix i
      · omega
      · exact x.gate i
    · show S.last (if _ then _ else _)
      split
      · exact y.last
      · exact x.last
  have run : ∀ k, k ≤ n + 1 → S.Bends p s (mid k) := by
    intro k
    induction k with
    | zero => intro _; exact .rest
    | succ k ih =>
      intro le
      have e : mid (k + 1) = put (mid k) ⟨k, le⟩ (t ⟨k, le⟩) := by
        funext j
        show (if j.val < k + 1 then t j else s j) = if j = ⟨k, le⟩ then t ⟨k, le⟩ else
          if j.val < k then t j else s j
        by_cases h : j = ⟨k, le⟩
        · simp [h]
        · have : j.val ≠ k := fun h' => h (Fin.ext h')
          rw [if_neg h]
          by_cases h' : j.val < k
          · rw [if_pos h', if_pos (by omega)]
          · rw [if_neg h', if_neg (by omega)]
      rw [e]
      exact .bend _ _ (ih (by omega)) (e ▸ good (k + 1))
  have e : mid (n + 1) = t := funext fun j => if_pos j.isLt
  exact e ▸ run (n + 1) (Nat.le_refl _)

theorem Strip.Bends.play {near : A → A → Prop} {L : (Fin n → A) → Prop}
    (sound : ∀ p, S.Accepts p → L p) (x : S.Fits p s) (h : S.Bends p s t) (y : S.Fits p t) :
    (S.mech near L sound).Play ⟨(p, s), x⟩ 0 ⟨(p, t), y⟩ := by
  induction h with
  | rest => exact .stay
  | bend j w h _ ih => exact .still (ih (h.fits x)) (.inr ⟨rfl, j, w, rfl⟩) rfl

end bends

/-- **When a strip plays its rule.** It is enough that before every legal plate move the strip can
bend out of the way, from every shape that it may have. -/
theorem Strip.plays_of {near : A → A → Prop} {S : Strip n A W} {L : (Fin n → A) → Prop}
    (shows_ : S.Shows L)
    (way : ∀ p i a s, S.Fits p s → near (p i) a → a ≠ p i → L (put p i a) →
      ∃ t, S.Bends p s t ∧ S.Fits (put p i a) t) : S.Plays near L := by
  refine ⟨fun p => (shows_ p).1, fun p => ?_, fun s k q => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨s, x⟩ := (shows_ p.1).2 p.2
    exact ⟨⟨(p.1, s), x⟩, rfl⟩
  · rintro ⟨t, h, rfl⟩
    induction h with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | @turn k b c _ h ne ih =>
      refine .move ih ?_
      rcases h with ⟨i, a, h, e, _⟩ | ⟨e, _⟩
      · refine ⟨i, a, h, fun e' => ne (Subtype.ext ?_), e⟩
        show c.1.1 = b.1.1
        rw [e, e']; exact put_self b.1.1 i
      · exact absurd (Subtype.ext e) ne
  · induction h with
    | stay => exact ⟨s, .stay, rfl⟩
    | @move k q r _ m ih =>
      obtain ⟨⟨⟨p, s'⟩, x⟩, h, rfl⟩ := ih
      obtain ⟨i, a, h', ne, e⟩ := m
      have e : r.1 = put p i a := e
      obtain ⟨t, b, y⟩ := way p i a s' x h' ne (e ▸ r.2)
      have z := b.fits x
      refine ⟨⟨(put p i a, t), y⟩, .turn (h.trans (b.play _ x z)) (.inl ⟨i, a, h', rfl, rfl⟩) ?_,
        Subtype.ext e.symm⟩
      intro w
      have w : put p i a = p := congrArg Subtype.val w
      exact ne (by have := congrFun w i; rwa [put_at] at this)

/-- While a plate moves the strip rests. So for every legal move of the puzzle there is one shape
that fits before and after it. -/
theorem Strip.Plays.rests {near : A → A → Prop} {S : Strip n A W} {L : (Fin n → A) → Prop}
    (h : S.Plays near L) {p : Fin n → A} {i : Fin n} {a : A} (l : L p) (l' : L (put p i a))
    (h' : near (p i) a) (ne : a ≠ p i) : ∃ s, S.Fits p s ∧ S.Fits (put p i a) s := by
  obtain ⟨sound, h⟩ := h
  obtain ⟨s, e⟩ := h.shows ⟨p, l⟩
  obtain ⟨t, k, e'⟩ := (h.same s 1 ⟨put p i a, l'⟩).2 (by
    rw [e]; exact .move .stay ⟨i, a, h', ne, rfl⟩)
  have key : ∀ k t, (S.mech near L sound).Play s k t → k = 1 →
      ∃ b c, (S.mech near L sound).step b c ∧ (S.mech near L sound).look b = ⟨p, l⟩ ∧
        (S.mech near L sound).look c = (S.mech near L sound).look t ∧
        (S.mech near L sound).look c ≠ (S.mech near L sound).look b := by
    intro k t h
    induction h with
    | stay => intro h; cases h
    | still _ _ e ih => intro o; rw [e]; exact ih o
    | @turn k b c h st ne _ =>
      intro o
      exact ⟨b, c, st, (h.same (by omega)).trans e, rfl, ne⟩
  obtain ⟨⟨⟨p', s'⟩, x⟩, ⟨⟨q', t'⟩, y⟩, st, e1, e2, d⟩ := key _ _ k rfl
  have e1 : p' = p := congrArg Subtype.val e1
  have e2 : q' = put p i a := congrArg Subtype.val (e2.trans e')
  subst e1; subst e2
  rcases st with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
  · have e : t' = s' := e
    subst e
    exact ⟨t', x, y⟩
  · exact absurd (Subtype.ext e) d

/-! ### From w bends to w times w bends -/

section square

variable {w : Nat}

/-- A pair of bends is read as one claim about a set `T` of bends. If the first one is not larger,
it claims that both are in `T`. Otherwise it claims that at least one of them is. -/
def Holds (T : Fin w → Prop) (c : Fin w × Fin w) : Prop :=
  if c.1 ≤ c.2 then T c.1 ∧ T c.2 else T c.1 ∨ T c.2

/-- The bends after plate `i` that are possible when those before it are in `T`. -/
def Strip.next (S : Strip n A (Fin w)) (i : Fin n) (a : A) (T : Fin w → Prop) : Fin w → Prop :=
  fun v => ∃ u, T u ∧ S.gate i u a v

/-- **The squared strip.** Its bends are pairs of old bends, read as claims. Two claims fit a plate
when the first one implies the second one, whatever the set of possible bends is. -/
def Strip.square (S : Strip n A (Fin w)) : Strip n A (Fin w × Fin w) where
  first c := Holds S.first c
  gate i c a d := ∀ T, Holds T c → Holds (S.next i a T) d
  last c := ∀ T, Holds T c → ∃ v, T v ∧ S.last v

def one (v : Fin w) : Fin w × Fin w := (v, v)
def both (u v : Fin w) : Fin w × Fin w := if u ≤ v then (u, v) else (v, u)
def either (u v : Fin w) : Fin w × Fin w := if u ≤ v then (v, u) else (u, v)

theorem holds_one {T : Fin w → Prop} {v : Fin w} : Holds T (one v) ↔ T v := by
  simp [Holds, one]

theorem holds_both {T : Fin w → Prop} {u v : Fin w} : Holds T (both u v) ↔ T u ∧ T v := by
  unfold both
  split
  · rename_i h; simp [Holds, h]
  · rename_i h
    have h : v ≤ u := by simp only [Fin.le_def] at *; omega
    simp [Holds, h, and_comm]

theorem holds_either {T : Fin w → Prop} {u v : Fin w} : Holds T (either u v) ↔ T u ∨ T v := by
  unfold either
  split
  · rename_i h
    by_cases h' : v ≤ u
    · have : u = v := Fin.le_antisymm h h'
      subst this; simp [Holds]
    · simp [Holds, h', or_comm]
  · rename_i h; simp [Holds, h]

theorem Holds.mono {T U : Fin w → Prop} {c : Fin w × Fin w} (h : Holds T c)
    (sub : ∀ v, (v = c.1 ∨ v = c.2) → T v → U v) : Holds U c := by
  unfold Holds at *
  split
  · rename_i le; rw [if_pos le] at h
    exact ⟨sub _ (.inl rfl) h.1, sub _ (.inr rfl) h.2⟩
  · rename_i le; rw [if_neg le] at h
    exact h.imp (sub _ (.inl rfl)) (sub _ (.inr rfl))

variable {S : Strip n A (Fin w)} {p : Fin n → A}

theorem one_fits {s : Fin (n + 1) → Fin w} (x : S.Fits p s) :
    S.square.Fits p fun j => one (s j) :=
  ⟨holds_one.2 x.first, fun i _ h => holds_one.2 ⟨_, holds_one.1 h, x.gate i⟩,
    fun _ h => ⟨_, holds_one.1 h, x.last⟩⟩

/-- In every shape of the squared strip there is a shape of the old strip that uses at each site
one of the two bends named there. -/
theorem inside {c : Fin (n + 1) → Fin w × Fin w} (x : S.square.Fits p c) :
    ∃ t, S.Fits p t ∧ ∀ j, t j = (c j).1 ∨ t j = (c j).2 := by
  have reach : ∀ k (h : k < n + 1), Holds (fun v => ∃ t : Fin (n + 1) → Fin w, S.first (t 0) ∧
      (∀ i : Fin n, i.val < k → S.gate i (t i.castSucc) (p i) (t i.succ)) ∧
      (∀ j : Fin (n + 1), j.val ≤ k → t j = (c j).1 ∨ t j = (c j).2) ∧ t ⟨k, h⟩ = v)
      (c ⟨k, h⟩) := by
    intro k
    induction k with
    | zero =>
      intro h
      refine Holds.mono (T := S.first) x.first fun v part f => ?_
      refine ⟨fun _ => v, f, fun i l => absurd l (Nat.not_lt_zero _), fun j l => ?_, rfl⟩
      have : j = ⟨0, h⟩ := Fin.ext (by simp only; omega)
      rw [this]; exact part
    | succ k ih =>
      intro h
      have st := x.gate ⟨k, by omega⟩ _ (ih (by omega))
      refine Holds.mono st fun v part m => ?_
      obtain ⟨u, ⟨t, f, g, q, e⟩, m⟩ := m
      refine ⟨put t ⟨k + 1, h⟩ v, ?_, fun i l => ?_, fun j l => ?_, put_at _ _ _⟩
      · rw [show put t ⟨k + 1, h⟩ v 0 = t 0 from if_neg (by
          intro z; have := congrArg Fin.val z; simp at this)]
        exact f
      · have a : put t ⟨k + 1, h⟩ v i.castSucc = t i.castSucc := if_neg (by
          intro z; have := congrArg Fin.val z; simp at this; omega)
        rw [a]
        by_cases z : i.val = k
        · have b : i = ⟨k, by omega⟩ := Fin.ext z
          rw [b]
          have b : put t ⟨k + 1, h⟩ v (Fin.succ ⟨k, by omega⟩) = v := put_at _ _ _
          rw [b]
          have e : t (Fin.castSucc ⟨k, by omega⟩) = u := e
          rw [e]; exact m
        · have b : put t ⟨k + 1, h⟩ v i.succ = t i.succ := if_neg (by
            intro y; have := congrArg Fin.val y; simp at this; omega)
          rw [b]; exact g i (by omega)
      · by_cases z : j = ⟨k + 1, h⟩
        · rw [z, put_at]; exact part
        · rw [show put t ⟨k + 1, h⟩ v j = t j from if_neg z]
          refine q j ?_
          have : j.val ≠ k + 1 := fun y => z (Fin.ext y)
          omega
  obtain ⟨v, ⟨t, f, g, q, e⟩, l⟩ := x.last _ (reach n (Nat.lt_succ_self n))
  refine ⟨t, ⟨f, fun i => g i i.isLt, ?_⟩, fun j => q j (by omega)⟩
  rw [show t (Fin.last n) = v from e]; exact l

/-- The squared strip shows the same rule. -/
theorem square_accepts : S.square.Accepts p ↔ S.Accepts p :=
  ⟨fun ⟨_, x⟩ => let ⟨t, y, _⟩ := inside x; ⟨t, y⟩, fun ⟨_, x⟩ => ⟨_, one_fits x⟩⟩

/-- If each claim of one shape implies the claim of the other one, the strip gets from one to the
other and back. -/
theorem implied {c d : Fin (n + 1) → Fin w × Fin w} (x : S.square.Fits p c)
    (y : S.square.Fits p d) (le : ∀ j T, Holds T (c j) → Holds T (d j)) :
    S.square.Bends p c d ∧ S.square.Bends p d c := by
  have h : S.square.Bends p d c := Strip.sweep y x fun i T h => le _ _ (x.gate i T h)
  exact ⟨h.symm y, h⟩

/-- Every shape of the squared strip can be bent into a shape of the old one. -/
theorem to_one {c : Fin (n + 1) → Fin w × Fin w} (x : S.square.Fits p c) :
    ∃ t, S.Fits p t ∧ S.square.Bends p c fun j => one (t j) := by
  obtain ⟨t, y, part⟩ := inside x
  refine ⟨t, y, ?_⟩
  let d : Fin (n + 1) → Fin w × Fin w := fun j => if (c j).1 ≤ (c j).2 then one (t j) else c j
  have cd : ∀ j T, Holds T (c j) → Holds T (d j) := by
    intro j T h
    show Holds T (if _ then _ else _)
    split
    · rename_i le
      rw [holds_one]
      unfold Holds at h
      rw [if_pos le] at h
      rcases part j with e | e <;> rw [e]
      · exact h.1
      · exact h.2
    · exact h
  have td : ∀ j T, Holds T (one (t j)) → Holds T (d j) := by
    intro j T h
    show Holds T (if _ then _ else _)
    split
    · exact h
    · rename_i le
      unfold Holds
      rw [if_neg le]
      rw [holds_one] at h
      rcases part j with e | e <;> rw [e] at h
      · exact .inl h
      · exact .inr h
  have o := one_fits y
  have z : S.square.Fits p d := by
    refine ⟨cd _ _ x.first, fun i T h => ?_, fun T h => ?_⟩
    · by_cases le : (c i.castSucc).1 ≤ (c i.castSucc).2
      · have e : d i.castSucc = one (t i.castSucc) := if_pos le
        rw [e] at h
        exact td _ _ (o.gate i T h)
      · have e : d i.castSucc = c i.castSucc := if_neg le
        rw [e] at h
        exact cd _ _ (x.gate i T h)
    · by_cases le : (c (Fin.last n)).1 ≤ (c (Fin.last n)).2
      · have e : d (Fin.last n) = one (t (Fin.last n)) := if_pos le
        rw [e] at h
        exact o.last T h
      · have e : d (Fin.last n) = c (Fin.last n) := if_neg le
        rw [e] at h
        exact x.last T h
  exact (implied x z cd).1.trans (implied o z td).2

/-- Two shapes of the old strip fit before and after a plate move. Then the squared strip has one
shape that fits both times, and it can be bent into it. -/
theorem common {i : Fin n} {a : A} {s t : Fin (n + 1) → Fin w} (x : S.Fits p s)
    (y : S.Fits (put p i a) t) : ∃ d, S.square.Bends p (fun j => one (s j)) d ∧
      S.square.Fits (put p i a) d := by
  have same : ∀ j : Fin n, j ≠ i → put p i a j = p j := fun j h => if_neg h
  let b : Fin (n + 1) → Fin w × Fin w := fun j =>
    if j.val ≤ i.val then both (s j) (t j) else one (s j)
  let d : Fin (n + 1) → Fin w × Fin w := fun j =>
    if j.val ≤ i.val then both (s j) (t j) else either (s j) (t j)
  have b1 : ∀ j : Fin (n + 1), j.val ≤ i.val → b j = both (s j) (t j) := fun j h => if_pos h
  have b2 : ∀ j : Fin (n + 1), ¬ j.val ≤ i.val → b j = one (s j) := fun j h => if_neg h
  have d1 : ∀ j : Fin (n + 1), j.val ≤ i.val → d j = both (s j) (t j) := fun j h => if_pos h
  have d2 : ∀ j : Fin (n + 1), ¬ j.val ≤ i.val → d j = either (s j) (t j) := fun j h => if_neg h
  have vc : ∀ j : Fin n, j.castSucc.val = j.val := fun _ => rfl
  have vs : ∀ j : Fin n, j.succ.val = j.val + 1 := fun _ => Fin.val_succ _
  have lastval : ¬ (Fin.last n).val ≤ i.val := by have := i.isLt; simp only [Fin.val_last]; omega
  have fb : S.square.Fits p b := by
    refine ⟨?_, fun j T h => ?_, fun T h => ?_⟩
    · show Holds S.first (b 0)
      rw [b1 0 (Nat.zero_le _), holds_both]; exact ⟨x.first, y.first⟩
    · by_cases l : j.val < i.val
      · rw [b1 _ (by rw [vc]; omega), holds_both] at h
        rw [b1 _ (by rw [vs]; omega), holds_both]
        refine ⟨⟨_, h.1, x.gate j⟩, _, h.2, ?_⟩
        have := y.gate j
        rwa [same j (fun e => by rw [e] at l; omega)] at this
      · rw [b2 _ (by rw [vs]; omega), holds_one]
        refine ⟨_, ?_, x.gate j⟩
        by_cases l' : j.val ≤ i.val
        · rw [b1 _ (by rw [vc]; omega), holds_both] at h; exact h.1
        · rw [b2 _ (by rw [vc]; omega), holds_one] at h; exact h
    · rw [b2 _ lastval, holds_one] at h; exact ⟨_, h, x.last⟩
  have fd : ∀ q : Fin n → A, (q = p ∨ q = put p i a) → S.square.Fits q d := by
    intro q or
    have off : ∀ j : Fin n, j ≠ i → S.gate j (s j.castSucc) (q j) (s j.succ) ∧
        S.gate j (t j.castSucc) (q j) (t j.succ) := by
      intro j ne
      have g := x.gate j
      have g' := y.gate j
      rw [same j ne] at g'
      rcases or with e | e <;> subst e
      · exact ⟨g, g'⟩
      · rw [same j ne]; exact ⟨g, g'⟩
    refine ⟨?_, fun j T h => ?_, fun T h => ?_⟩
    · show Holds S.first (d 0)
      rw [d1 0 (Nat.zero_le _), holds_both]; exact ⟨x.first, y.first⟩
    · by_cases e : j = i
      · subst e
        rw [d1 _ (Nat.le_refl _), holds_both] at h
        rw [d2 _ (by rw [vs]; omega), holds_either]
        rcases or with e | e <;> subst e
        · exact .inl ⟨_, h.1, x.gate j⟩
        · exact .inr ⟨_, h.2, y.gate j⟩
      · have ⟨g, g'⟩ := off j e
        have e : j.val ≠ i.val := fun h => e (Fin.ext h)
        by_cases l : j.val < i.val
        · rw [d1 _ (by rw [vc]; omega), holds_both] at h
          rw [d1 _ (by rw [vs]; omega), holds_both]
          exact ⟨⟨_, h.1, g⟩, _, h.2, g'⟩
        · rw [d2 _ (by rw [vc]; omega), holds_either] at h
          rw [d2 _ (by rw [vs]; omega), holds_either]
          exact h.imp (fun h => ⟨_, h, g⟩) fun h => ⟨_, h, g'⟩
    · rw [d2 _ lastval, holds_either] at h
      rcases h with h | h
      · exact ⟨_, h, x.last⟩
      · exact ⟨_, h, y.last⟩
  refine ⟨d, (implied fb (one_fits x) ?_).2.trans (implied fb (fd p (.inl rfl)) ?_).1,
    fd _ (.inr rfl)⟩
  · intro j T h
    rw [holds_one]
    by_cases l : j.val ≤ i.val
    · rw [b1 _ l, holds_both] at h; exact h.1
    · rw [b2 _ l, holds_one] at h; exact h
  · intro j T h
    by_cases l : j.val ≤ i.val
    · rw [b1 _ l] at h; rw [d1 _ l]; exact h
    · rw [b2 _ l, holds_one] at h; rw [d2 _ l, holds_either]; exact .inl h

/-- **Showing a rule with w bends, playing it with w times w.** If a strip with `w` bends at each
site shows a rule, then a strip with `w * w` bends at each site plays it. Every legal plate move is
possible after some bending, from every shape of the strip, and nothing else is possible. -/
theorem square_plays (near : A → A → Prop) {L : (Fin n → A) → Prop} (h : S.Shows L) :
    S.square.Plays near L := by
  refine Strip.plays_of (fun p => square_accepts.trans (h p)) ?_
  intro p i a c x _ _ l
  obtain ⟨s, y, b⟩ := to_one x
  obtain ⟨t, z⟩ := (h _).2 l
  obtain ⟨d, b', z'⟩ := common y z
  exact ⟨d, b.trans b', z'⟩

end square

/-! ### No fewer are enough -/

/-- A card that names one or two of `w` things. -/
def Names {w : Nat} (c : Fin w × Fin w) (v : Fin w) : Prop := v = c.1 ∨ v = c.2

/-- Two plates, each with one place for every card. They are legal when their cards share a name. -/
def Share (w : Nat) (p : Fin 2 → Fin w × Fin w) : Prop := ∃ v, Names (p 0) v ∧ Names (p 1) v

/-- The strip for this rule. Between the plates its bend is the shared name. -/
def shareStrip (w : Nat) : Strip 2 (Fin w × Fin w) (Fin w) where
  first _ := True
  gate i u c v := if i = 0 then Names c v else Names c u
  last _ := True

theorem share_shows (w : Nat) : (shareStrip w).Shows (Share w) := by
  intro p
  constructor
  · intro ⟨s, x⟩
    have a := x.gate 0
    have b := x.gate 1
    simp only [shareStrip] at a b
    exact ⟨s 1, a, b⟩
  · intro ⟨v, a, b⟩
    refine ⟨fun _ => v, trivial, fun i => ?_, trivial⟩
    match i with
    | 0 => exact a
    | 1 => exact b

/-- Cut the strip between two plates and join the front of one setting to the back of another. -/
theorem splice {A W : Type} {S : Strip 2 A W} {p q : Fin 2 → A} {s t : Fin 3 → W}
    (x : S.Fits p s) (y : S.Fits q t) (e : s 1 = t 1) :
    S.Accepts fun i => if i = 0 then p 0 else q 1 := by
  refine ⟨fun j => if j = 0 then s 0 else t j, x.first, fun i => ?_, y.last⟩
  match i with
  | 0 => have := x.gate 0; rw [show s (Fin.succ 0) = t 1 from e] at this; exact this
  | 1 => exact y.gate 1

/-- **The square is exact.** A strip with `w` bends shows the rule `Share w`. Every strip that plays
it has a different bend for each of the `w * w` pairs. -/
theorem square_needed {w : Nat} {W : Type} {S : Strip 2 (Fin w × Fin w) W}
    (h : S.Plays (fun _ _ => True) (Share w)) :
    ∃ f : Fin w × Fin w → W, ∀ c d, f c = f d → c = d := by
  -- For each pair a bend that two settings have in common.
  let P : (Fin w × Fin w) → (Fin w × Fin w) → Fin 2 → Fin w × Fin w :=
    fun a b i => if i = 0 then a else b
  have acc : ∀ a b, S.Accepts (P a b) → ∃ v, Names a v ∧ Names b v := fun a b x => (h.shows _).1 x
  have find : ∀ c : Fin w × Fin w, ∃ s : Fin 3 → W,
      (c.1 = c.2 → S.Fits (P c c) s) ∧
      (c.1 < c.2 → S.Fits (P (one c.1) c) s ∧ S.Fits (P (one c.2) c) s) ∧
      (c.2 < c.1 → S.Fits (P c (one c.1)) s ∧ S.Fits (P c (one c.2)) s) := by
    intro c
    rcases Nat.lt_trichotomy c.1.val c.2.val with l | e | l
    · have e0 : put (P (one c.1) c) 0 (one c.2) = P (one c.2) c := by
        funext i; match i with
        | 0 => rfl
        | 1 => rfl
      obtain ⟨s, x, y⟩ := h.rests (p := P (one c.1) c) (i := 0) (a := one c.2)
        ⟨c.1, .inl rfl, .inl rfl⟩ (by rw [e0]; exact ⟨c.2, .inl rfl, .inr rfl⟩) trivial (by
          intro e; have e : c.2 = c.1 := congrArg Prod.fst e
          rw [e] at l; omega)
      rw [e0] at y
      refine ⟨s, fun e => ?_, fun _ => ⟨x, y⟩, fun (l' : c.2.val < c.1.val) => ?_⟩
      · rw [e] at l; omega
      · omega
    · obtain ⟨s, x⟩ := (h.shows (P c c)).2 ⟨c.1, .inl rfl, .inl rfl⟩
      refine ⟨s, fun _ => x, fun (l : c.1.val < c.2.val) => ?_,
        fun (l : c.2.val < c.1.val) => ?_⟩
      · omega
      · omega
    · have e0 : put (P c (one c.1)) 1 (one c.2) = P c (one c.2) := by
        funext i; match i with
        | 0 => rfl
        | 1 => rfl
      obtain ⟨s, x, y⟩ := h.rests (p := P c (one c.1)) (i := 1) (a := one c.2)
        ⟨c.1, .inl rfl, .inl rfl⟩ (by rw [e0]; exact ⟨c.2, .inr rfl, .inl rfl⟩) trivial (by
          intro e; have e : c.2 = c.1 := congrArg Prod.fst e
          rw [e] at l; omega)
      rw [e0] at y
      refine ⟨s, fun e => ?_, fun (l' : c.1.val < c.2.val) => ?_, fun _ => ⟨x, y⟩⟩
      · rw [e] at l; omega
      · omega
  -- What the front of one and the back of the other have in common.
  have cross : ∀ {a b a' b' : Fin w × Fin w} {s t}, S.Fits (P a b) s → S.Fits (P a' b') t →
      s 1 = t 1 → a.1.val = b'.1.val ∨ a.1.val = b'.2.val ∨ a.2.val = b'.1.val ∨
        a.2.val = b'.2.val := by
    intro a b a' b' s t x y e
    obtain ⟨v, x | x, y | y⟩ := acc _ _ (splice x y e)
    · exact .inl (congrArg _ (x.symm.trans y))
    · exact .inr (.inl (congrArg _ (x.symm.trans y)))
    · exact .inr (.inr (.inl (congrArg _ (x.symm.trans y))))
    · exact .inr (.inr (.inr (congrArg _ (x.symm.trans y))))
  refine ⟨fun c => (find c).choose 1, fun c d e => ?_⟩
  have e : (find c).choose 1 = (find d).choose 1 := e
  obtain ⟨c0, c1, c2⟩ := (find c).choose_spec
  obtain ⟨d0, d1, d2⟩ := (find d).choose_spec
  generalize (find c).choose = s at *
  generalize (find d).choose = t at *
  have same : c.1.val = d.1.val ∧ c.2.val = d.2.val := by
    rcases Nat.lt_trichotomy c.1.val c.2.val with l | l | l <;>
      rcases Nat.lt_trichotomy d.1.val d.2.val with l' | l' | l'
    · have h1 := cross (c1 l).1 (d1 l').1 e
      have h2 := cross (c1 l).2 (d1 l').1 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (c1 l).1 (d0 (Fin.ext l')) e
      have h2 := cross (c1 l).2 (d0 (Fin.ext l')) e
      simp only [one] at h1 h2; omega
    · have h1 := cross (c1 l).1 (d2 l').1 e
      have h2 := cross (c1 l).2 (d2 l').1 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (d1 l').1 (c0 (Fin.ext l)) e.symm
      have h2 := cross (d1 l').2 (c0 (Fin.ext l)) e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (c0 (Fin.ext l)) (d0 (Fin.ext l')) e
      omega
    · have h1 := cross (c0 (Fin.ext l)) (d2 l').1 e
      have h2 := cross (c0 (Fin.ext l)) (d2 l').2 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (d1 l').1 (c2 l).1 e.symm
      have h2 := cross (d1 l').2 (c2 l).1 e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (d0 (Fin.ext l')) (c2 l).1 e.symm
      have h2 := cross (d0 (Fin.ext l')) (c2 l).2 e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (c2 l).1 (d2 l').1 e
      have h2 := cross (c2 l).1 (d2 l').2 e
      have h3 := cross (d2 l').1 (c2 l).1 e.symm
      simp only [one] at h1 h2 h3; omega
  exact Prod.ext (Fin.ext same.1) (Fin.ext same.2)

end FlexiblePart
