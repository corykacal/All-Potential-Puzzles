-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What does a kind of motion add to a puzzle? The common language.

Check with `lean proofs/Motion.lean`. Lean 4.12.0, no other library.

A mechanism is anything that can be played with: states, steps from one state to the next, and what
the player sees. The states may be anything. They can be arrangements of blocks, shapes of a string,
places of a ball or folded papers, and there may be infinitely many of them. Nothing is said about
why a step is possible. So solid parts, strings, springs, gravity and magnets are all mechanisms,
and they can be compared.

Two mechanisms are `Alike` when whatever is done with one of them can be done with the other one.
The player sees the same and the number of changes of what is seen is the same. This also covers
what is still possible later, so hidden states count as soon as they matter.

`M.Small` says that `M` is like a mechanism with finitely many states. The states of `M` itself may
still be infinitely many, such as all places of a loose part. `M.Fair` says that every step can be
taken back.
-/

namespace Motion

variable {P : Type}

/-- Something that can be played with. -/
structure Mech (P : Type) where
  State : Type
  step : State → State → Prop
  look : State → P

/-- A play from `a`. The number counts how often the look changes. -/
inductive Mech.Play (M : Mech P) (a : M.State) : Nat → M.State → Prop
  | stay : M.Play a 0 a
  | still {k b c} : M.Play a k b → M.step b c → M.look c = M.look b → M.Play a k c
  | turn {k b c} : M.Play a k b → M.step b c → M.look c ≠ M.look b → M.Play a (k + 1) c

/-- Every step can be taken back. -/
def Mech.Fair (M : Mech P) : Prop := ∀ a b, M.step a b → M.step b a

section play

variable {M : Mech P} {a b c : M.State} {k m : Nat}

theorem Mech.Play.trans (p : M.Play a k b) (q : M.Play b m c) : M.Play a (k + m) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- A single step is a play with at most one change. -/
theorem Mech.Play.one (h : M.step a b) : ∃ k, M.Play a k b ∧
    ((k = 0 ∧ M.look b = M.look a) ∨ (k = 1 ∧ M.look b ≠ M.look a)) := by
  by_cases e : M.look b = M.look a
  · exact ⟨0, .still .stay h e, .inl ⟨rfl, e⟩⟩
  · exact ⟨1, .turn .stay h e, .inr ⟨rfl, e⟩⟩

/-- Where every step can be taken back, every play can be. -/
theorem Mech.Play.back (fair : M.Fair) (p : M.Play a k b) : M.Play b k a := by
  induction p with
  | stay => exact .stay
  | @still k b c _ h e ih =>
    have q := (Mech.Play.still (M := M) .stay (fair _ _ h) e.symm).trans ih
    rwa [Nat.zero_add] at q
  | @turn k b c _ h e ih =>
    have q := (Mech.Play.turn (M := M) .stay (fair _ _ h) fun x => e x.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- A play without a change ends with the same look. -/
theorem Mech.Play.same (p : M.Play a k b) (zero : k = 0) : M.look b = M.look a := by
  induction p with
  | stay => rfl
  | still _ _ e ih => exact e.trans (ih zero)
  | turn => exact absurd zero (Nat.succ_ne_zero _)

end play

/-! ### Mechanisms that play alike -/

/-- `rel s t` says that the state `s` of `M` matches the state `t` of `N`. Matching states look the
same, and every play from one of them is answered by a play from the other one with the same number
of changes that ends in matching states again. -/
structure Match (M N : Mech P) (rel : M.State → N.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → N.look t = M.look s
  forth : ∀ {s t k s'}, rel s t → M.Play s k s' → ∃ t', N.Play t k t' ∧ rel s' t'
  back : ∀ {s t k t'}, rel s t → N.Play t k t' → ∃ s', M.Play s k s' ∧ rel s' t'

/-- It is enough to answer single steps. -/
theorem Match.of_steps {M N : Mech P} {rel : M.State → N.State → Prop}
    (look : ∀ {s t}, rel s t → N.look t = M.look s)
    (forth : ∀ {s t s'}, rel s t → M.step s s' →
      ∃ k t', N.Play t k t' ∧ rel s' t' ∧ (M.look s' = M.look s → k = 0) ∧
        (M.look s' ≠ M.look s → k = 1))
    (back : ∀ {s t t'}, rel s t → N.step t t' →
      ∃ k s', M.Play s k s' ∧ rel s' t' ∧ (N.look t' = N.look t → k = 0) ∧
        (N.look t' ≠ N.look t → k = 1)) : Match M N rel := by
  refine ⟨look, ?_, ?_⟩
  · intro s t k s' r p
    induction p with
    | stay => exact ⟨t, .stay, r⟩
    | still _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', zero, _⟩ := forth r h
      cases zero e
      exact ⟨v, q.trans q', r'⟩
    | turn _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', _, one⟩ := forth r h
      cases one e
      exact ⟨v, q.trans q', r'⟩
  · intro s t k t' r p
    induction p with
    | stay => exact ⟨s, .stay, r⟩
    | still _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', zero, _⟩ := back r h
      cases zero e
      exact ⟨v, q.trans q', r'⟩
    | turn _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', _, one⟩ := back r h
      cases one e
      exact ⟨v, q.trans q', r'⟩

theorem Match.symm {M N : Mech P} {rel : M.State → N.State → Prop} (h : Match M N rel) :
    Match N M fun t s => rel s t :=
  ⟨fun r => (h.look r).symm, fun r p => h.back r p, fun r p => h.forth r p⟩

theorem Match.trans {L M N : Mech P} {r : L.State → M.State → Prop} {r' : M.State → N.State → Prop}
    (h : Match L M r) (h' : Match M N r') : Match L N fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨?_, ?_, ?_⟩
  · intro s u ⟨t, a, b⟩
    exact (h'.look b).trans (h.look a)
  · intro s u k s' ⟨t, a, b⟩ p
    obtain ⟨t', q, a'⟩ := h.forth a p
    obtain ⟨u', q', b'⟩ := h'.forth b q
    exact ⟨u', q', t', a', b'⟩
  · intro s u k u' ⟨t, a, b⟩ p
    obtain ⟨t', q, b'⟩ := h'.back b p
    obtain ⟨s', q', a'⟩ := h.back a q
    exact ⟨s', q', t', a', b'⟩

/-- **Whatever is done with one can be done with the other.** Every state of each has a matching
state of the other. -/
def Alike (M N : Mech P) : Prop :=
  ∃ rel, Match M N rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

theorem Alike.refl (M : Mech P) : Alike M M :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    fun s => ⟨s, rfl⟩, fun s => ⟨s, rfl⟩⟩

theorem Alike.symm {M N : Mech P} : Alike M N → Alike N M
  | ⟨_, h, l, r⟩ => ⟨_, h.symm, r, l⟩

theorem Alike.trans {L M N : Mech P} : Alike L M → Alike M N → Alike L N
  | ⟨_, h, l, r⟩, ⟨_, h', l', r'⟩ =>
    ⟨_, h.trans h', fun s => let ⟨t, a⟩ := l s; let ⟨u, b⟩ := l' t; ⟨u, t, a, b⟩,
      fun u => let ⟨t, b⟩ := r' u; let ⟨s, a⟩ := r t; ⟨s, t, a, b⟩⟩

/-- Two states of one mechanism that no play can tell apart. -/
def Twins (M : Mech P) (s t : M.State) : Prop := ∃ rel, Match M M rel ∧ rel s t

/-! ### Puzzles -/

/-- A puzzle is a collection of positions with moves between them. A move may be one-way. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- A puzzle is a mechanism that shows everything. -/
def Puzzle.mech (Z : Puzzle P) : Mech P := ⟨P, Z.move, id⟩

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Z.Route p 0 p
  | move {k q r} : Z.Route p k q → Z.move q r → Z.Route p (k + 1) r

theorem Puzzle.play_iff {Z : Puzzle P} {p q : P} {k : Nat} :
    Z.mech.Play p k q ↔ Z.Route p k q := by
  constructor <;> intro h
  · induction h with
    | stay => exact .stay
    | still _ m e => exact absurd (show Z.move _ _ from m) (by
        have e : _ = _ := e
        simp only [Puzzle.mech, id] at e
        rw [e]; exact Z.changes _)
    | turn _ m _ ih => exact .move ih m
  · induction h with
    | stay => exact .stay
    | @move k q r _ m ih =>
      exact .turn ih m fun e => Z.changes q (by
        have e : r = q := e
        rw [e] at m; exact m)

/-- The mechanism `M` is the puzzle `Z`. It shows every position, and from every state the plays
with `k` changes lead to the positions that the puzzle reaches with `k` moves. -/
structure Mech.Is (M : Mech P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, M.look s = p
  same : ∀ s k q, (∃ t, M.Play s k t ∧ M.look t = q) ↔ Z.Route (M.look s) k q

/-- Being a puzzle is the same as being like it. -/
theorem Mech.is_iff {M : Mech P} {Z : Puzzle P} : M.Is Z ↔ Alike M Z.mech := by
  constructor
  · intro h
    refine ⟨fun s p => p = M.look s, ⟨fun r => r, ?_, ?_⟩, fun s => ⟨_, rfl⟩, fun p => ?_⟩
    · intro s p k s' r p'
      refine ⟨M.look s', ?_, rfl⟩
      rw [r]
      exact Puzzle.play_iff.2 ((h.same s k _).1 ⟨s', p', rfl⟩)
    · intro s p k q r p'
      rw [r] at p'
      obtain ⟨t, a, b⟩ := (h.same s k q).2 (Puzzle.play_iff.1 p')
      exact ⟨t, a, b.symm⟩
    · obtain ⟨s, e⟩ := h.shows p
      exact ⟨s, e.symm⟩
  · intro ⟨rel, h, l, r⟩
    have see : ∀ {s p}, rel s p → p = M.look s := fun a => h.look a
    refine ⟨fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
    · obtain ⟨s, a⟩ := r p
      exact ⟨s, (see a).symm⟩
    · intro ⟨t, p, e⟩
      obtain ⟨u, a⟩ := l s
      obtain ⟨v, q', b⟩ := h.forth a p
      have q' := Puzzle.play_iff.1 q'
      rw [see a, see b, e] at q'
      exact q'
    · intro route
      obtain ⟨u, a⟩ := l s
      rw [← see a] at route
      obtain ⟨t, p, b⟩ := h.back a (Puzzle.play_iff.2 route)
      exact ⟨t, p, (see b).symm⟩

/-! ### Finitely many states -/

/-- A type with a list of all its members. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The length of the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

/-- The mechanism plays like one with finitely many states. -/
def Mech.Small (M : Mech P) : Prop := ∃ F : Mech P, Nonempty (Listed F.State) ∧ Alike M F

theorem Mech.Small.of_alike {M N : Mech P} (h : Alike M N) : N.Small → M.Small
  | ⟨F, l, a⟩ => ⟨F, l, h.trans a⟩

/-- Of more things than there are places, two share a place. -/
theorem two_share {α : Type} : ∀ (l : List α) (f : Nat → α), (∀ i, i ≤ l.length → f i ∈ l) →
    ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j
  | [], f, h => absurd (h 0 (Nat.le_refl _)) (List.not_mem_nil _)
  | a :: l, f, h => by
    by_cases last : ∃ i, i < l.length + 1 ∧ f i = f (l.length + 1)
    · obtain ⟨i, lt, e⟩ := last
      exact ⟨i, l.length + 1, lt, Nat.le_refl _, e⟩
    · obtain ⟨s, t, e⟩ := List.append_of_mem (h (l.length + 1) (Nat.le_refl _))
      have len : (s ++ t).length = l.length := by
        have := congrArg List.length e
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      obtain ⟨i, j, lt, le, same⟩ := two_share (s ++ t) f (by
        intro i hi
        have m := h i (by simp only [List.length_cons]; omega)
        rw [e] at m
        rcases List.mem_append.1 m with m | m
        · exact List.mem_append_left _ m
        · rcases List.mem_cons.1 m with m | m
          · exact absurd ⟨i, by omega, m⟩ last
          · exact List.mem_append_right _ m)
      exact ⟨i, j, lt, by simp only [List.length_cons]; omega, same⟩
  termination_by l => l.length
  decreasing_by
    simp only [List.length_append, List.length_cons] at len ⊢
    omega

/-- **How to show that no finite mechanism is enough.** In a small mechanism every infinite row of
states contains two that no play can tell apart. -/
theorem Mech.Small.twins {M : Mech P} (small : M.Small) (f : Nat → M.State) :
    ∃ i j, i < j ∧ Twins M (f i) (f j) := by
  obtain ⟨F, ⟨fin⟩, rel, h, l, _⟩ := small
  obtain ⟨i, j, lt, _, e⟩ := two_share fin.all (fun i => (l (f i)).choose) fun _ _ => fin.complete _
  refine ⟨i, j, lt, _, h.trans h.symm, (l (f i)).choose, (l (f i)).choose_spec, ?_⟩
  have e : (l (f i)).choose = (l (f j)).choose := e
  rw [e]
  exact (l (f j)).choose_spec

end Motion

#print axioms Motion.Mech.is_iff
#print axioms Motion.Mech.Small.twins
/-!
One flexible part against many rigid parts.

Prepend `Motion.lean`.

A bendy strip lies in a channel and passes n plates in a row. Before the first plate, between
neighbors and after the last plate the strip has one of finitely many bends. At each plate the
shape of the plate decides which bend before it goes with which bend after it. The plates are seen
and the strip is hidden. In one step one plate moves while the strip rests, or the strip changes its
bend at one site while the plates rest.

What is proved:

* `square_plays`. If some strip with w bends at each site fits exactly the legal settings of a rule,
  then some strip with w * w bends plays the rule. Before every legal plate move the strip can bend
  out of the way, one site at a time, from every shape that it may have. Nothing else is possible.
* `square_needed`, `square_least`. For every w there is a rule on two plates for which w bends are
  enough to fit exactly the legal settings and w * w bends are needed to play it. So the square can't
  be improved.
* `playable`. A family of rules on longer and longer rows of plates is played by strips with a
  bounded number of bends at each site exactly when the number of kinds of pasts is bounded. Two
  settings of the plates before a cut are of the same kind when they allow the same settings after
  the cut.
* `Strip.fair` and `Strip.small`. Every step can be taken back and the strip plays like a finite
  mechanism. So it adds no puzzle to loose sliding blocks. It can only save parts.
* `groups_plays`, `rigid_price` and `rigid_price_apart`. The plates stand in k groups of r, and in
  each group at least one plate has to be on. One strip with four bends at each site plays this rule
  for every k. Hidden rigid parts number at least k times the logarithm of r / 2 to the base q when
  each of them has at most q places. If the plates don't touch each other it is the logarithm of r.
* `hidden_price` and `fewest_states`. A law for all mechanisms. Count the states that look the same
  and that some play can tell apart. Hidden parts with q places each need q ^ m to be at least this
  number. The least number of states of a finite double is the number of all states that some play
  can tell apart, and it is reached.

How the square works. A pair of bends u, v is read as a claim about the plates before this site:
"both u and v are possible here" or "u or v is possible here". Each of the two kinds needs a bend
for every two different u, v, and each single bend stays. That makes w * w. Suppose plate i has to
move, the old strip has the shape s before the move and the shape t after it. Sweep along the strip
and write "s and t" at every site before plate i. Then write "s or t" at every site after it. This
shape fits before the move and after it. A similar sweep leads from any shape to an old shape.

What was known. Myhill and Nerode characterized the sets of words that a finite automaton accepts
by counting kinds of pasts. Wrochna, Reconfiguration in bounded bandwidth and treedepth
(https://arxiv.org/abs/1405.0847), Theorem 3, shows that changing one letter at a time in a walk on
a fixed graph can be as hard as any puzzle. So a strip taken as it is may have shapes that it can't
leave, and the square removes this trouble. Merging states that no play can tell apart is the usual
way to make a machine least.

What is not covered. Bends are ideal. A change from one bend to another one at one site is a single
step, also when w is large, and nothing is said about the force or about intermediate shapes. The
gate at a plate may be any relation between two bends and a place, and no shape is given for it.
The bounds for rigid parts count places and not contacts, and they hold for parts that only exclude
each other in pairs. Thickness, friction and sheets that bend in two directions are not covered.
-/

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

/-! ### Counting -/

/-- Different things need different places. -/
theorem room_for {a b : Nat} (f : Fin a → Fin b) (inj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨i, j, l, le, e⟩ := two_share (List.range b)
    (fun i => if h : i < a then (f ⟨i, h⟩).val else 0) (by
      intro i le
      rw [List.length_range] at le
      show (if h : i < a then (f ⟨i, h⟩).val else 0) ∈ _
      rw [dif_pos (by omega), List.mem_range]
      exact (f _).isLt)
  rw [List.length_range] at le
  have e : (if h : i < a then (f ⟨i, h⟩).val else 0) =
    if h : j < a then (f ⟨j, h⟩).val else 0 := e
  rw [dif_pos (show i < a by omega), dif_pos (show j < a by omega)] at e
  have := congrArg Fin.val (inj _ _ (Fin.ext e))
  simp only at this
  omega

/-- The places of `m` parts with `q` places each have `q ^ m` numbers. -/
theorem numbers (q : Nat) : ∀ m, ∃ f : (Fin m → Fin q) → Fin (q ^ m), ∀ x y, f x = f y → x = y
  | 0 => ⟨fun _ => ⟨0, Nat.one_pos⟩, fun _ _ _ => funext fun i => i.elim0⟩
  | m + 1 => by
    obtain ⟨f, inj⟩ := numbers q m
    refine ⟨fun x => ⟨(f fun i => x i.succ).val * q + (x 0).val, ?_⟩, fun x y e => ?_⟩
    · have a := (f fun i => x i.succ).isLt
      have b := (x 0).isLt
      have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this
      rw [Nat.pow_succ]; omega
    · have e := congrArg Fin.val e
      simp only at e
      have qpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
      rw [Nat.mul_comm _ q, Nat.mul_comm _ q] at e
      have e1 := congrArg (fun z => z % q) e
      have e2 := congrArg (fun z => z / q) e
      simp only at e1 e2
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (x 0).isLt,
        Nat.mod_eq_of_lt (y 0).isLt] at e1
      rw [Nat.mul_add_div qpos, Nat.mul_add_div qpos,
        Nat.div_eq_of_lt (x 0).isLt, Nat.div_eq_of_lt (y 0).isLt] at e2
      have t := inj _ _ (Fin.ext (by simpa using e2))
      funext i
      match i with
      | ⟨0, _⟩ => exact Fin.ext e1
      | ⟨j + 1, h⟩ => exact congrFun t ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Every number below `r ^ k` names a row of `k` things out of `r`. -/
theorem rows (r : Nat) : ∀ k, ∃ f : Fin (r ^ k) → Fin k → Fin r, ∀ x y, f x = f y → x = y
  | 0 => ⟨fun _ i => i.elim0, fun x y _ => Fin.ext (by
      have := x.isLt; have := y.isLt; simp only [Nat.pow_zero] at *; omega)⟩
  | k + 1 => by
    obtain ⟨f, inj⟩ := rows r k
    have pos : Fin (r ^ (k + 1)) → 0 < r := fun x => by
      rcases Nat.eq_zero_or_pos r with e | e
      · subst e
        have := x.isLt
        have z : 0 ^ (k + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_zero]
        omega
      · exact e
    refine ⟨fun x i => if h : i.val = 0 then ⟨x.val % r, Nat.mod_lt _ (pos x)⟩ else
      f ⟨x.val / r, Nat.div_lt_of_lt_mul (by
        exact Nat.lt_of_lt_of_eq x.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩
        ⟨i.val - 1, by omega⟩,
      fun x y e => ?_⟩
    have a := congrFun e ⟨0, by omega⟩
    simp only [dite_true, Fin.mk.injEq] at a
    have b := inj _ _ (funext fun i => by
      have := congrFun e ⟨i.val + 1, by omega⟩
      simpa using this)
    have b := congrArg Fin.val b
    simp only at b
    apply Fin.ext
    rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod y.val r, a, b]

/-- The same as a number. A strip with `b` bends at each site that plays the rule `Share w` has `b`
at least `w * w`. -/
theorem square_least {w b : Nat} {S : Strip 2 (Fin w × Fin w) (Fin b)}
    (h : S.Plays (fun _ _ => True) (Share w)) : w * w ≤ b := by
  obtain ⟨f, inj⟩ := square_needed h
  have pos : Fin (w * w) → 0 < w := fun x => by
    rcases Nat.eq_zero_or_pos w with e | e
    · subst e; exact absurd x.isLt (by omega)
    · exact e
  refine room_for (fun x : Fin (w * w) => f (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩,
    ⟨x.val % w, Nat.mod_lt _ (pos x)⟩)) fun x y e => ?_
  have e := inj _ _ e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  apply Fin.ext
  rw [← Nat.div_add_mod x.val w, ← Nat.div_add_mod y.val w, e.1, e.2]

/-! ### Which families of rules a strip can follow -/

section pasts

variable {n : Nat} {A : Type}

/-- The setting `p` before the cut `i` and the setting `q` after it. -/
def front (i : Nat) (p q : Fin n → A) : Fin n → A := fun j => if j.val < i then p j else q j

/-- At the cut `i` the plates before it have the same effect in `p` and in `p'`. Whatever comes
after the cut, both are legal or none of them is. -/
def SamePast (L : (Fin n → A) → Prop) (i : Nat) (p p' : Fin n → A) : Prop :=
  ∀ q, L (front i p q) ↔ L (front i p' q)

/-- At every cut there are at most `k` kinds of pasts. -/
def FewPasts (L : (Fin n → A) → Prop) (k : Nat) : Prop :=
  ∀ i, i < n + 1 → ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' → SamePast L i p p'

/-- A strip with `w` bends leaves at most `2 ^ w` kinds of pasts. -/
theorem few_pasts {w : Nat} {S : Strip n A (Fin w)} {L : (Fin n → A) → Prop} (h : S.Shows L) :
    FewPasts L (2 ^ w) := by
  intro i le
  let Reach : (Fin n → A) → Fin w → Prop := fun p v => ∃ s : Fin (n + 1) → Fin w, S.first (s 0) ∧
    (∀ j : Fin n, j.val < i → S.gate j (s j.castSucc) (p j) (s j.succ)) ∧ s ⟨i, le⟩ = v
  obtain ⟨num, inj⟩ := numbers 2 w
  let bits : (Fin n → A) → Fin w → Fin 2 := fun p v =>
    open Classical in if Reach p v then 1 else 0
  have half : ∀ p p' q, (∀ v, Reach p v → Reach p' v) → L (front i p q) → L (front i p' q) := by
    intro p p' q sub l
    obtain ⟨s, x⟩ := (h _).2 l
    obtain ⟨t, f, g, e⟩ := sub (s ⟨i, le⟩) ⟨s, x.first, fun j lt => by
      have := x.gate j
      rwa [show front i p q j = p j from if_pos lt] at this, rfl⟩
    refine (h _).1 ⟨fun j => if j.val < i then t j else s j, ?_, fun j => ?_, ?_⟩
    · show S.first (if 0 < i then _ else _)
      split
      · exact f
      · exact x.first
    · have y := x.gate j
      show S.gate j (if j.val < i then _ else _) (if j.val < i then _ else _)
        (if j.val + 1 < i then _ else _)
      by_cases lt : j.val < i
      · rw [if_pos lt, if_pos lt]
        have z := g j lt
        split
        · exact z
        · have : j.succ = ⟨i, le⟩ := Fin.ext (by rw [Fin.val_succ]; simp only; omega)
          rw [this] at z ⊢
          rw [← e]; exact z
      · rw [if_neg lt, if_neg lt, if_neg (by omega)]
        rwa [show front i p q j = q j from if_neg lt] at y
    · show S.last (if n < i then _ else _)
      rw [if_neg (by omega)]
      exact x.last
  refine ⟨fun p => num (bits p), fun p p' e q => ?_⟩
  have e := inj _ _ e
  have same : ∀ v, Reach p v ↔ Reach p' v := by
    intro v
    have e := congrFun e v
    simp only [bits] at e
    by_cases a : Reach p v <;> by_cases b : Reach p' v <;> simp_all
  exact ⟨half _ _ _ fun v => (same v).1, half _ _ _ fun v => (same v).2⟩

/-- With at most `k` kinds of pasts a strip with `k` bends shows the rule. Its bend remembers the
kind of the past. -/
theorem pasts_enough {k : Nat} {L : (Fin n → A) → Prop} (h : FewPasts L k) :
    ∃ S : Strip n A (Fin k), S.Shows L := by
  have h : ∀ i : Fin (n + 1), ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' →
      SamePast L i.val p p' := fun i => h i.val i.isLt
  let f : Fin (n + 1) → (Fin n → A) → Fin k := fun i => (h i).choose
  have hf : ∀ i p p', f i p = f i p' → SamePast L i.val p p' := fun i => (h i).choose_spec
  refine ⟨⟨fun c => ∃ p, f 0 p = c, fun i c a c' => ∃ p, f i.castSucc p = c ∧ p i = a ∧
    f i.succ p = c', fun c => ∃ p, f (Fin.last n) p = c ∧ L p⟩, fun p => ⟨?_, fun l => ?_⟩⟩
  · intro ⟨s, x⟩
    have inv : ∀ i (lt : i < n + 1) q, f ⟨i, lt⟩ q = s ⟨i, lt⟩ → SamePast L i q p := by
      intro i
      induction i with
      | zero =>
        intro _ q _ r
        have : front 0 q r = front 0 p r := by funext j; simp [front]
        rw [this]
      | succ i ih =>
        intro lt q e r
        obtain ⟨p', a, b, c⟩ := x.gate ⟨i, by omega⟩
        have one := ih (by omega) p' a
        have two := hf ⟨i + 1, lt⟩ q p' (e.trans c.symm) r
        refine two.trans ?_
        have move : ∀ u : Fin n → A, u ⟨i, by omega⟩ = p ⟨i, by omega⟩ →
            front (i + 1) u r = front i u (put r ⟨i, by omega⟩ (p ⟨i, by omega⟩)) := by
          intro u eu
          funext j
          simp only [front, put]
          by_cases z : j = ⟨i, by omega⟩
          · subst z; simp [eu]
          · have : j.val ≠ i := fun y => z (Fin.ext y)
            rw [if_neg z]
            by_cases y : j.val < i
            · rw [if_pos y, if_pos (by omega)]
            · rw [if_neg y, if_neg (by omega)]
        show L (front (i + 1) p' r) ↔ L (front (i + 1) p r)
        rw [move p' b, move p rfl]
        exact one _
    obtain ⟨q, e, l⟩ := x.last
    have all : ∀ u r : Fin n → A, front n u r = u := fun u r => funext fun j => if_pos j.isLt
    have := (inv n (Nat.lt_succ_self n) q e p).1 (by rw [all]; exact l)
    rwa [all] at this
  · exact ⟨fun i => f i p, ⟨p, rfl⟩, fun i => ⟨p, rfl, rfl, rfl⟩, p, rfl, l⟩

/-- **Which rules can a strip play?** Take a list of rules, each with its own number of plates.
There is one number of bends that lets strips play all of them exactly when there is one number that
bounds the kinds of pasts in all of them. -/
theorem playable {I : Type} (size_ : I → Nat) (L : ∀ i, (Fin (size_ i) → A) → Prop)
    (near : A → A → Prop) :
    (∃ w, ∀ i, ∃ S : Strip (size_ i) A (Fin w × Fin w), S.Plays near (L i)) ↔
      ∃ k, ∀ i, FewPasts (L i) k := by
  constructor
  · intro ⟨w, h⟩
    refine ⟨2 ^ (w * w), fun i => ?_⟩
    obtain ⟨S, h⟩ := h i
    obtain ⟨num, unnum⟩ : ∃ num : Fin w × Fin w → Fin (w * w), ∃ back : Fin (w * w) → Fin w × Fin w,
        ∀ c, back (num c) = c := by
      refine ⟨fun c => ⟨c.1.val * w + c.2.val, ?_⟩, fun x => ?_, fun c => ?_⟩
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c.1.isLt)
        rw [Nat.succ_mul] at this
        have := c.2.isLt; omega
      · have pos : 0 < w := by
          rcases Nat.eq_zero_or_pos w with e | e
          · subst e; exact absurd x.isLt (by omega)
          · exact e
        exact (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩, ⟨x.val % w, Nat.mod_lt _ pos⟩)
      · have pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
        have a : (c.1.val * w + c.2.val) / w = c.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt c.2.isLt]; rfl
        have b : (c.1.val * w + c.2.val) % w = c.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]
        exact Prod.ext (Fin.ext a) (Fin.ext b)
    obtain ⟨back, inv⟩ := unnum
    let T : Strip (size_ i) A (Fin (w * w)) := ⟨fun c => S.first (back c),
      fun j c a d => S.gate j (back c) a (back d), fun c => S.last (back c)⟩
    refine few_pasts (S := T) fun p => Iff.trans ?_ (h.shows p)
    constructor
    · intro ⟨s, x⟩
      exact ⟨fun j => back (s j), x.first, x.gate, x.last⟩
    · intro ⟨s, x⟩
      refine ⟨fun j => num (s j), ?_, fun j => ?_, ?_⟩
      · show S.first (back (num _)); rw [inv]; exact x.first
      · show S.gate j (back (num _)) _ (back (num _)); rw [inv, inv]; exact x.gate j
      · show S.last (back (num _)); rw [inv]; exact x.last
  · intro ⟨k, h⟩
    exact ⟨k, fun i => let ⟨_, s⟩ := pasts_enough (h i); ⟨_, square_plays near s⟩⟩

end pasts

/-! ### The general law for hidden parts -/

section law

variable {P : Type}

theorem Twins.refl (M : Mech P) (s : M.State) : Twins M s s :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    rfl⟩

theorem Twins.symm {M : Mech P} {s t : M.State} : Twins M s t → Twins M t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem Twins.trans {M : Mech P} {s t u : M.State} : Twins M s t → Twins M t u → Twins M s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', t, r, r'⟩

/-- If plays without a visible change lead from one state to the other and back, they are twins. -/
theorem twins_of_still {M : Mech P} {s t : M.State} (a : M.Play s 0 t) (b : M.Play t 0 s) :
    Twins M s t := by
  refine ⟨fun x y => M.Play x 0 y ∧ M.Play y 0 x, ⟨fun r => r.1.same rfl, ?_, ?_⟩, a, b⟩
  · intro x y k z r p
    have := r.2.trans p
    rw [Nat.zero_add] at this
    exact ⟨z, this, .stay, .stay⟩
  · intro x y k z r p
    have := r.1.trans p
    rw [Nat.zero_add] at this
    exact ⟨z, this, .stay, .stay⟩

/-- **The fewest hidden parts.** Let `M` have `u` states that look the same and of which no two are
twins. Let `N` do exactly the same as `M`, and let its state be given by what is seen and the places
of `m` hidden parts with at most `q` places each. Then `u` is at most `q ^ m`. -/
theorem hidden_price {M N : Mech P} (alike : Alike M N) {u m q : Nat} (f : Fin u → M.State)
    (look : ∀ i j, M.look (f i) = M.look (f j)) (apart : ∀ i j, Twins M (f i) (f j) → i = j)
    (hidden : N.State → Fin m → Fin q)
    (all : ∀ s t, N.look s = N.look t → hidden s = hidden t → s = t) : u ≤ q ^ m := by
  obtain ⟨rel, h, l, _⟩ := alike
  obtain ⟨num, inj⟩ := numbers q m
  refine room_for (fun i => num (hidden (l (f i)).choose)) fun i j e => apart i j ?_
  have a := (l (f i)).choose_spec
  have b := (l (f j)).choose_spec
  have e := all _ _ (((h.look a).trans (look i j)).trans (h.look b).symm) (inj _ _ e)
  rw [← e] at b
  exact ⟨_, h.trans h.symm, _, a, b⟩

/-- All twins of a state put together. -/
def merged (M : Mech P) : Mech P where
  State := Quot (Twins M)
  step x y := ∃ s t, Quot.mk _ s = x ∧ Quot.mk _ t = y ∧ M.step s t
  look := Quot.lift M.look fun _ _ ⟨_, h, r⟩ => (h.look r).symm

theorem merged_twins {M : Mech P} {s t : M.State}
    (e : Quot.mk (Twins M) s = Quot.mk (Twins M) t) : Twins M s t := by
  have h := congrArg (Quot.lift (fun x => Twins M s x) fun a b ab =>
    propext ⟨fun h => Twins.trans h ab, fun h => Twins.trans h (Twins.symm ab)⟩) e
  exact cast h (Twins.refl M s)

theorem merged_match (M : Mech P) :
    Match M (merged M) fun s x => Quot.mk _ s = x := by
  refine Match.of_steps (fun r => by rw [← r]; rfl) ?_ ?_
  · intro s x s' r h
    subst r
    obtain ⟨k, p, e⟩ := Mech.Play.one (M := merged M) (a := Quot.mk _ s) (b := Quot.mk _ s')
      ⟨s, s', rfl, rfl, h⟩
    refine ⟨k, _, p, rfl, fun z => ?_, fun z => ?_⟩
    · rcases e with e | e
      · exact e.1
      · exact absurd z e.2
    · rcases e with e | e
      · exact absurd e.2 z
      · exact e.1
  · intro s x y r ⟨a, b, ea, eb, h⟩
    subst r
    obtain ⟨rel, w, r⟩ := merged_twins ea
    obtain ⟨k, p, e⟩ := Mech.Play.one h
    obtain ⟨t, p', r'⟩ := w.forth r p
    have la : M.look a = M.look s := (w.look r).symm
    have lb : (merged M).look y = M.look b := by rw [← eb]; rfl
    refine ⟨k, t, p', ?_, fun z => ?_, fun z => ?_⟩
    · rw [← eb]; exact (Quot.sound ⟨rel, w, r'⟩).symm
    · have z : (merged M).look y = M.look s := z
      rcases e with e | e
      · exact e.1
      · exact absurd (by rw [← lb, z, la]) e.2
    · have z : (merged M).look y ≠ M.look s := z
      rcases e with e | e
      · exact absurd (by rw [lb, e.2, la]) z
      · exact e.1

theorem merged_alike (M : Mech P) : Alike M (merged M) :=
  ⟨_, merged_match M, fun s => ⟨_, rfl⟩, fun x => Quot.inductionOn x fun s => ⟨s, rfl⟩⟩

/-- In the merged mechanism only equal states are twins. -/
theorem merged_apart {M : Mech P} (x y : (merged M).State) : Twins (merged M) x y → x = y := by
  refine Quot.inductionOn x fun s => Quot.inductionOn y fun t => ?_
  rintro ⟨rel, h, r⟩
  have m := merged_match M
  exact Quot.sound ⟨_, (m.trans h).trans m.symm, _, ⟨_, rfl, r⟩, rfl⟩

/-- The same list without repetitions. -/
theorem no_repeats {α : Type} : ∀ l : List α, ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l → a ∈ l'
  | [] => ⟨[], List.nodup_nil, fun _ h => h⟩
  | a :: l => by
    obtain ⟨l', n, h⟩ := no_repeats l
    by_cases m : a ∈ l'
    · exact ⟨l', n, fun b hb => by
        rcases List.mem_cons.1 hb with e | e
        · rw [e]; exact m
        · exact h b e⟩
    · exact ⟨a :: l', List.nodup_cons.2 ⟨m, n⟩, fun b hb => by
        rcases List.mem_cons.1 hb with e | e
        · rw [e]; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (h b e)⟩

/-- **The fewest states.** A mechanism that plays like a finite one has a finite double without
twins, and nothing that does the same has fewer states. So the least number of states is the number
of kinds of states that some play can tell apart. -/
theorem fewest_states {M : Mech P} (small : M.Small) :
    ∃ (F : Mech P) (l : List F.State), Alike M F ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧
      (∀ x y, Twins F x y → x = y) ∧
      ∀ (G : Mech P) (g : List G.State), Alike M G → (∀ x, x ∈ g) → l.length ≤ g.length := by
  obtain ⟨N, ⟨fin⟩, alike⟩ := small
  obtain ⟨l, n, h⟩ := no_repeats (fin.all.map fun s => (Quot.mk (Twins N) s))
  have full : ∀ x : (merged N).State, x ∈ l := fun x => Quot.inductionOn x fun s =>
    h _ (List.mem_map.2 ⟨s, fin.complete s, rfl⟩)
  refine ⟨merged N, l, alike.trans (merged_alike N), n, full, merged_apart, ?_⟩
  intro G g a whole
  obtain ⟨rel, w, left, _⟩ := (alike.trans (merged_alike N)).symm.trans a
  apply Nat.le_of_not_lt
  intro lt
  have pos : 0 < l.length := by omega
  let at_ : Nat → (merged N).State := fun i => if h : i < l.length then l[i] else l[0]
  obtain ⟨i, j, ij, le, e⟩ := two_share g (fun i => (left (at_ i)).choose) fun _ _ => whole _
  have e : (left (at_ i)).choose = (left (at_ j)).choose := e
  have a := (left (at_ i)).choose_spec
  have b := (left (at_ j)).choose_spec
  rw [← e] at b
  have same := merged_apart _ _ ⟨_, w.trans w.symm, _, a, b⟩
  have hi : at_ i = l[i]'(by omega) := dif_pos _
  have hj : at_ j = l[j]'(by omega) := dif_pos _
  rw [hi, hj] at same
  exact List.pairwise_iff_getElem.1 n i j (by omega) (by omega) ij same

end law

/-! ### A strip is a finite mechanism -/

/-- All rows of `n` members. -/
theorem list_rows {α : Type} (l : List α) (h : ∀ a, a ∈ l) :
    ∀ n, ∃ r : List (Fin n → α), ∀ f, f ∈ r
  | 0 => ⟨[fun i => i.elim0], fun f => List.mem_singleton.2 (funext fun i => i.elim0)⟩
  | n + 1 => by
    obtain ⟨r, g⟩ := list_rows l h n
    refine ⟨l.bind fun a => r.map fun f => fun i : Fin (n + 1) =>
      if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩, fun f => ?_⟩
    refine List.mem_bind.2 ⟨f 0, h _, List.mem_map.2 ⟨fun i => f i.succ, g _, ?_⟩⟩
    funext i
    split
    · rename_i z; exact congrArg f (Fin.ext z.symm)
    · rename_i z; exact congrArg f (Fin.ext (by simp; omega))

/-- **One strip adds no puzzle.** With finitely many places and bends the strip and the plates play
like a finite mechanism, and with `fair` every step can be taken back. So loose solid blocks without
a latch can do the same. -/
theorem Strip.small {n : Nat} {A W : Type} (near : A → A → Prop) {L : (Fin n → A) → Prop}
    (S : Strip n A W) (sound : ∀ p, S.Accepts p → L p) (la : List A) (ha : ∀ a, a ∈ la)
    (lw : List W) (hw : ∀ v, v ∈ lw) : (S.mech near L sound).Small := by
  obtain ⟨r, hr⟩ := list_rows la ha n
  obtain ⟨t, ht⟩ := list_rows lw hw (n + 1)
  let keep : (Fin n → A) × (Fin (n + 1) → W) → Option (S.mech near L sound).State := fun x =>
    open Classical in if h : S.Fits x.1 x.2 then some ⟨x, h⟩ else none
  refine ⟨S.mech near L sound, ⟨⟨(r.bind fun p => t.map fun s => (p, s)).filterMap keep, ?_⟩⟩,
    Alike.refl _⟩
  intro ⟨⟨p, s⟩, x⟩
  refine List.mem_filterMap.2 ⟨(p, s), ?_, dif_pos x⟩
  exact List.mem_bind.2 ⟨p, hr p, List.mem_map.2 ⟨s, ht s, rfl⟩⟩

/-! ### One strip against many rigid parts -/

/-- The plate number `c` of group `g`, when `k` groups of `r` plates stand in one row. -/
def cell {k r : Nat} (g : Fin k) (c : Fin r) : Fin (k * r) :=
  ⟨g.val * r + c.val, by
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
    rw [Nat.succ_mul] at this
    have := c.isLt; omega⟩

/-- In every group at least one plate is on. -/
def Groups (k r : Nat) (p : Fin (k * r) → Bool) : Prop :=
  ∀ g : Fin k, ∃ c : Fin r, p (cell g c) = true

/-- Its strip. The bend 1 means that a plate of the present group is on. -/
def groupStrip (k r : Nat) : Strip (k * r) Bool (Fin 2) where
  first b := b = 0
  gate i b a b' := if (i.val + 1) % r = 0 then (b = 1 ∨ a = true) ∧ b' = 0
    else (b' = 1 ↔ (b = 1 ∨ a = true))
  last _ := True

/-- Where a plate stands in its group. -/
theorem place {r c : Nat} (g : Nat) (h : c < r) : (g * r + c) % r = c ∧ (g * r + c) / r = g := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem in_row {k r : Nat} (g : Fin k) : g.val * r + r ≤ k * r := by
  have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
  rwa [Nat.succ_mul] at this

theorem groups_shows {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).Shows (Groups k r) := by
  intro p
  constructor
  · intro ⟨s, x⟩ g
    have top := in_row (r := r) g
    have start : s ⟨g.val * r, by omega⟩ = 0 := by
      by_cases z : g.val * r = 0
      · have : (⟨g.val * r, by omega⟩ : Fin (k * r + 1)) = 0 := Fin.ext z
        rw [this]; exact x.first
      · have q := x.gate ⟨g.val * r - 1, by omega⟩
        have e : g.val * r - 1 + 1 = g.val * r := by omega
        simp only [groupStrip, e, Nat.mul_mod_left, if_true, Fin.succ_mk] at q
        exact q.2
    have inv : ∀ c (h : c < r), s ⟨g.val * r + c, by omega⟩ = 1 →
        ∃ d : Fin r, p (cell g d) = true := by
      intro c
      induction c with
      | zero => intro _ h; rw [show s ⟨g.val * r + 0, _⟩ = 0 from start] at h; cases h
      | succ c ih =>
        intro h o
        have q := x.gate ⟨g.val * r + c, by omega⟩
        have e : ¬ (g.val * r + c + 1) % r = 0 := by rw [Nat.add_assoc, (place _ h).1]; omega
        simp only [groupStrip, if_neg e, Fin.succ_mk, Fin.castSucc_mk] at q
        rcases q.1 o with q | q
        · exact ih (by omega) q
        · exact ⟨⟨c, by omega⟩, q⟩
    have q := x.gate ⟨g.val * r + (r - 1), by omega⟩
    have e : (g.val * r + (r - 1) + 1) % r = 0 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel rpos, ← Nat.succ_mul, Nat.mul_mod_left]
    simp only [groupStrip, if_pos e, Fin.castSucc_mk] at q
    rcases q.1 with q | q
    · exact inv _ (by omega) q
    · exact ⟨⟨r - 1, by omega⟩, q⟩
  · intro l
    let on : Nat → Prop := fun i => ∃ h : i < k * r, p ⟨i, h⟩ = true
    let seen : Nat → Prop := fun j => ∃ c, c < j % r ∧ on (j / r * r + c)
    refine ⟨fun j => open Classical in if seen j.val then 1 else 0, ?_, fun i => ?_, trivial⟩
    · show (if seen 0 then (1 : Fin 2) else 0) = 0
      refine if_neg ?_
      intro ⟨c, h, _⟩
      rw [Nat.zero_mod] at h; omega
    · have bit : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 1 ↔ seen j := by
        intro j; split <;> simp_all
      have bit0 : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 0 ↔ ¬ seen j := by
        intro j; split <;> simp_all
      have c := Nat.mod_lt i.val rpos
      have d := Nat.div_add_mod i.val r
      rw [Nat.mul_comm] at d
      have gk : i.val / r < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm _ _))
      have on_i : on (i.val / r * r + i.val % r) ↔ p i = true := by
        rw [d]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
      show if (i.val + 1) % r = 0 then (_ = 1 ∨ _) ∧ _ = 0 else (_ = 1 ↔ (_ = 1 ∨ _))
      simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [bit, bit, bit0]
      by_cases last : i.val % r + 1 = r
      · have e : (i.val + 1) % r = 0 := by
          rw [← d, Nat.add_assoc, last, ← Nat.succ_mul, Nat.mul_mod_left]
        rw [if_pos e]
        refine ⟨?_, fun ⟨c, h, _⟩ => by rw [e] at h; omega⟩
        obtain ⟨c, h⟩ := l ⟨i.val / r, gk⟩
        have h : on (i.val / r * r + c.val) := ⟨_, h⟩
        by_cases z : c.val = i.val % r
        · rw [z] at h; exact .inr (on_i.1 h)
        · exact .inl ⟨c.val, by omega, h⟩
      · have t := place (i.val / r) (show i.val % r + 1 < r by omega)
        rw [← Nat.add_assoc, d] at t
        rw [if_neg (by omega)]
        show (∃ c, c < (i.val + 1) % r ∧ on ((i.val + 1) / r * r + c)) ↔ _
        rw [t.1, t.2]
        constructor
        · intro ⟨c, h, o⟩
          by_cases z : c = i.val % r
          · rw [z] at o; exact .inr (on_i.1 o)
          · exact .inl ⟨c, by omega, o⟩
        · rintro (⟨c, h, o⟩ | h)
          · exact ⟨c, by omega, o⟩
          · exact ⟨_, Nat.lt_succ_self _, on_i.2 h⟩

/-- **One strip for all groups.** A strip with four bends at each site plays this rule, however many
groups there are. -/
theorem groups_plays {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).square.Plays (fun _ _ => True) (Groups k r) :=
  square_plays _ (groups_shows k rpos)

/-- Visible plates with two places and `m` hidden rigid parts with `q` places each. Rigid parts only
keep each other out of a place, so a position is legal when every two parts get along. -/
structure Rigid (n m q : Nat) where
  seen : Fin n → Fin n → Bool → Bool → Prop
  mixed : Fin n → Fin m → Bool → Fin q → Prop
  hidden : Fin m → Fin m → Fin q → Fin q → Prop

structure Rigid.Fits {n m q : Nat} (R : Rigid n m q) (p : Fin n → Bool) (h : Fin m → Fin q) :
    Prop where
  seen : ∀ i j, R.seen i j (p i) (p j)
  mixed : ∀ i j, R.mixed i j (p i) (h j)
  hidden : ∀ i j, R.hidden i j (h i) (h j)

def Rigid.Shows {n m q : Nat} (R : Rigid n m q) (L : (Fin n → Bool) → Prop) : Prop :=
  ∀ p, (∃ h, R.Fits p h) ↔ L p

open Classical in
/-- The setting with just one plate on in each group. -/
noncomputable def single {k r : Nat} (f : Fin k → Fin r) (i : Fin (k * r)) : Bool :=
  decide (∃ g, i = cell g (f g))

theorem single_cell {k r : Nat} (f : Fin k → Fin r) (g : Fin k) (c : Fin r) :
    single f (cell g c) = true ↔ f g = c := by
  simp only [single, decide_eq_true_eq]
  constructor
  · intro ⟨g', e⟩
    have e := congrArg Fin.val e
    have e : g.val * r + c.val = g'.val * r + (f g').val := e
    have a := place g.val c.isLt
    have b := place g'.val (f g').isLt
    rw [e] at a
    have : g = g' := Fin.ext (a.2.symm.trans b.2)
    subst this
    exact Fin.ext (b.1.symm.trans a.1)
  · intro e; exact ⟨g, by rw [e]⟩

theorem single_legal {k r : Nat} (f : Fin k → Fin r) : Groups k r (single f) :=
  fun g => ⟨f g, (single_cell f g _).2 rfl⟩

/-- Three settings that go with the same hidden position can be joined by majority vote. -/
theorem vote {n m q : Nat} {R : Rigid n m q} {a b c : Fin n → Bool} {h : Fin m → Fin q}
    (x : R.Fits a h) (y : R.Fits b h) (z : R.Fits c h) :
    R.Fits (fun i => (a i && b i) || (a i && c i) || (b i && c i)) h := by
  refine ⟨fun i j => ?_, fun i j => ?_, x.hidden⟩
  · have x := x.seen i j
    have y := y.seen i j
    have z := z.seen i j
    show R.seen i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;> cases a j <;> cases b j <;> cases c j <;>
      intro x y z <;> first | exact x | exact y | exact z
  · have x := x.mixed i j
    have y := y.mixed i j
    have z := z.mixed i j
    show R.mixed i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;>
      intro x y z <;> first | exact x | exact y | exact z

/-- **Rigid parts pay for every group.** If `m` hidden rigid parts with `q` places each enforce "at
least one of `r`" in each of `k` groups, then `r ^ k` is at most `2 ^ k * q ^ m`. So `m` is at least
`k` times the logarithm of `r / 2` to the base `q`. The plates may also touch each other. -/
theorem rigid_price {k r m q : Nat} {R : Rigid (k * r) m q} (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ 2 ^ k * q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f =>
    (shows_ _).2 (single_legal f)
  let H : (Fin k → Fin r) → Fin m → Fin q := fun f => (pick f).choose
  have fits : ∀ f, R.Fits (single f) (H f) := fun f => (pick f).choose_spec
  have most : ∀ a b c g, H a = H b → H a = H c → a g ≠ b g → a g ≠ c g → b g = c g := by
    intro a b c g ab ac n1 n2
    apply Classical.byContradiction
    intro n3
    obtain ⟨d, v⟩ := (shows_ _).1 ⟨_, vote (fits a) (ab ▸ fits b) (ac ▸ fits c)⟩ g
    simp only [Bool.or_eq_true, Bool.and_eq_true, single_cell] at v
    rcases v with (⟨u, v⟩ | ⟨u, v⟩) | ⟨u, v⟩
    · exact n1 (u.trans v.symm)
    · exact n2 (u.trans v.symm)
    · exact n3 (u.trans v.symm)
  have again : ∃ rep : (Fin k → Fin r) → Fin k → Fin r,
      (∀ f, H (rep f) = H f) ∧ ∀ f g, H f = H g → rep f = rep g := by
    have ex : ∀ f, ∃ g, H g = H f := fun f => ⟨f, rfl⟩
    refine ⟨fun f => (ex f).choose, fun f => (ex f).choose_spec, fun f g e => ?_⟩
    have : ∀ h h' (x : ∃ g, H g = h) (y : ∃ g, H g = h'), h = h' → x.choose = y.choose := by
      intro h h' x y e; subst e; rfl
    exact this _ _ _ _ e
  obtain ⟨rep, r1, r2⟩ := again
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨two, i2⟩ := numbers 2 k
  obtain ⟨row, i3⟩ := rows r k
  let bits : (Fin k → Fin r) → Fin k → Fin 2 := fun f g => if f g = rep f g then 0 else 1
  have inj : ∀ a b, H a = H b → bits a = bits b → a = b := by
    intro a b h e
    funext g
    have e := congrFun e g
    have t := r2 _ _ h
    simp only [bits, ← t] at e
    by_cases x : a g = rep a g
    · rw [if_pos x] at e
      by_cases y : b g = rep a g
      · rw [x, y]
      · rw [if_neg y] at e; cases e
    · rw [if_neg x] at e
      by_cases y : b g = rep a g
      · rw [if_pos y] at e; cases e
      · exact most (rep a) a b g (r1 a) ((r1 a).trans h) (fun z => x z.symm) fun z => y z.symm
  refine room_for (fun i => ⟨(two (bits (row i))).val * q ^ m + (num (H (row i))).val, ?_⟩) ?_
  · have a := Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt (two (bits (row i))).isLt)
    rw [Nat.succ_mul] at a
    have := (num (H (row i))).isLt
    omega
  · intro x y e
    have e := congrArg Fin.val e
    simp only at e
    have a := place (two (bits (row x))).val (num (H (row x))).isLt
    have b := place (two (bits (row y))).val (num (H (row y))).isLt
    rw [e] at a
    exact i3 _ _ (inj _ _ (i1 _ _ (Fin.ext (a.1.symm.trans b.1)))
      (i2 _ _ (Fin.ext (a.2.symm.trans b.2))))

/-- **One hidden part for each group, if the plates don't touch each other.** Then `r ^ k` is at
most `q ^ m`. With as many places as plates in a group (`q = r`) the strip replaces `k` parts. -/
theorem rigid_price_apart {k r m q : Nat} {R : Rigid (k * r) m q}
    (free : ∀ i j, i ≠ j → ∀ a b, R.seen i j a b) (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f =>
    (shows_ _).2 (single_legal f)
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨row, i3⟩ := rows r k
  refine room_for (fun i => num (pick (row i)).choose) fun x y e => i3 _ _ ?_
  have e := i1 _ _ e
  have a := (pick (row x)).choose_spec
  have b := (pick (row y)).choose_spec
  rw [← e] at b
  funext g
  apply Classical.byContradiction
  intro ne
  -- Take a plate off as soon as one of the two settings has it off.
  have part : ∀ i, (single (row x) i && single (row y) i) = single (row x) i ∨
      (single (row x) i && single (row y) i) = single (row y) i := by
    intro i; cases single (row x) i <;> cases single (row y) i <;> simp
  obtain ⟨d, v⟩ := (shows_ fun i => single (row x) i && single (row y) i).1
    ⟨_, fun i j => by
      by_cases z : i = j
      · subst z
        show R.seen i i _ _
        rcases part i with w | w <;> rw [w]
        · exact a.seen i i
        · exact b.seen i i
      · exact free i j z _ _, fun i j => by
      show R.mixed i j _ _
      rcases part i with w | w <;> rw [w]
      · exact a.mixed i j
      · exact b.mixed i j, a.hidden⟩ g
  simp only [Bool.and_eq_true, single_cell] at v
  exact ne (v.1.trans v.2.symm)

end FlexiblePart

#print axioms FlexiblePart.square_plays
#print axioms FlexiblePart.square_needed
#print axioms FlexiblePart.square_least
#print axioms FlexiblePart.playable
#print axioms FlexiblePart.Strip.small
#print axioms FlexiblePart.Strip.fair
#print axioms FlexiblePart.hidden_price
#print axioms FlexiblePart.fewest_states
#print axioms FlexiblePart.groups_plays
#print axioms FlexiblePart.rigid_price
#print axioms FlexiblePart.rigid_price_apart
