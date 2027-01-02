-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `CompactMachine.lean` and `LoopsKept.lean`.

A small machine keeps every loop of a puzzle, also when two independent moves may be swapped.

The puzzle. It has n pieces with two places each and a set of legal positions. A move takes one
piece to its other place. A solution is a row of moves. Two solutions with the same ends are of the
same kind when small changes lead from one to the other. There are two small changes. A move that
is undone at once may be put in or left out. Two moves of different pieces in a row may be done in
the other order when all four positions are legal.

The machine. It adds hidden pieces, and only the n pieces of the puzzle are read. It keeps three
written copies of a proof that the visible position is legal, and one switch for each copy. At
least one switch is on. A copy that is switched on must be correct. Two copies that are switched on
must be nested in the order of the copies. A copy that is switched off can be rewritten freely.

A written proof names a face of the cube of positions. The face has dimension at most two, all its
corners are legal, and it contains the visible position. So a circuit that recognises the legal
positions is used four times in each copy, once for each corner. No test for larger faces is needed.

What is proved.

* `circuit_keeps_loops`. Let a circuit of g NAND gates recognise the legal positions of n pieces.
  The machine has 48 n + 24 g + 15 hidden pieces and 84 n + 48 g + 25 rules. Each rule names at
  most three pieces and asks that one of them is in the place it gives. The machine has the same
  solutions and the same loops as the puzzle, in the sense of `SameLoops` in LoopsKept.lean. This
  means: the machine shows the legal positions and no others. Every play of the machine shows a
  solution. Every solution can be played between any two states that show its ends, with no extra
  visible move. Two plays with the same ends are of the same kind exactly when the solutions that
  they show are of the same kind.
* `circuit_three_parts`. Exactly 84 n + 48 g + 13 of these rules name three pieces. The other twelve
  name two.
* `circuit_plates_and_rods`. The same with conditions about two parts at a time. A plate has two
  places. A rod has two places in each of two directions. Every condition is about one plate and
  one rod. There are the n plates of the puzzle, 48 n + 24 g + 15 hidden plates and 84 n + 48 g + 25
  rods.
* `any_rules_keep_loops` and `any_plates_and_rods`. The same for every puzzle that is written by f
  rules on at most three pieces with hidden pieces W, which may jam. If t of the rules name three
  pieces, there are 48 n + 24 |W| + 12 t + 15 hidden pieces and
  84 n + 12 f + 24 |W| + 12 t + 13 rules.
* `hidden_joined` and `every_flip`. Two consequences in words. Hidden moves join any two states that
  show the same position. Every legal move can be played from every state that shows its start,
  after some hidden moves.
* `three_copies`. The general reason. It holds for all written proofs, whatever they look like, that
  satisfy the six conditions in `Proofs`. The hidden moves over one position join all its states
  and make no loops (`one_class`).
* `cut_keeps`. Only the rules that name more than three pieces have to be cut in two.
* `two_copies_fail` and `two_faces_fail`. Two copies are not enough. As soon as three different
  correct proofs for one position are nested, two copies have a round trip of hidden moves that
  cannot be shrunk. A legal square gives such proofs: the position, an edge and the square.

How the proof works. Look at the states over one position. Copy 0 is the one with the smallest
face. In the set A copy 0 is off, or it holds the smallest face, which is the position itself. In
the set B copy 0 holds a correct proof and could be switched on. Every move stays in A or stays in
B. In A all pieces can be put to rest in one fixed order: the pieces of copy 0, then its switch,
then the other switches, then the other copies. So walks in A make no loops (`falls_flat`), and the
same order works in B as long as copy 0 does not change. It cannot change there, because correct
proofs never differ in one piece. Two states of B that also lie in A are joined inside both sets,
because then the other two copies can take turns (`off_joined`). This is where the third copy is
needed. So the whole set has no loops (`glue_flat`). The same argument applies to the proofs that
are correct at both ends of a move. Then `same_loops` in LoopsKept.lean gives the theorem.

For two copies there is a counter that no small change can alter (`turns_keep`). It counts how
often the switch of the smaller face moves while one fixed pair of different faces is written down.
One round trip of hidden moves changes this counter by one.

What is not covered. The theorems are about loops. That m copies keep the whole shape when m is at
least the dimension plus one is proved in words in research/universal/compact_compiler.md, and this
file does not touch holes of higher dimension. Hidden moves are not counted. The numbers of pieces
and rules are those of this machine and are not claimed to be least. The number of pieces is the
length of the list `Listed.all`, as in CompactMachine.lean. The file is about logic. It builds no
solid parts. Two copies are excluded for this kind of machine only.

Related work. The machine is the one of Theorem 2 in research/universal/compact_compiler.md with
three copies, where loops need faces of dimension two only. The two-copy machine for solutions and
distances is in CompactMachine.lean. NoIdleLoops.lean keeps the loops of puzzles in which swapping
two moves does not count as the same solution. Gopalan, Kolaitis, Maneva and Papadimitriou, The
connectivity of Boolean satisfiability (https://arxiv.org/abs/cs/0609072), define when rules with
hidden variables keep connections. Schnider and Weber, A topological version of Schaefer's
dichotomy theorem (https://arxiv.org/abs/2307.03446), cut long clauses without changing the shape.
That three layers are enough for loops has the same reason as the fact that the fundamental group of
a complex needs its corners, edges and triangles only.
-/

namespace ThreeCopies

open LoopsKept

variable {I V D : Type}

/-! ### Walking straight to a fixed state -/

/-- Put the pieces of the list in their places in `r`, one after the other. -/
noncomputable def straight (r : I → Bool) : List I → (I → Bool) → List (I → Bool)
  | [], _ => []
  | i :: l, s =>
    open Classical in
    if s i = r i then straight r l s else put s i (r i) :: straight r l (put s i (r i))

/-- In the set `Q` the pieces of the list can be put in their places in `r` one after the other.
Each time all pieces outside the rest of the list are already in place. -/
def Falls (Q : (I → Bool) → Prop) (r : I → Bool) : List I → Prop
  | [] => True
  | i :: l => (∀ s, Q s → (∀ j, s j ≠ r j → j ∈ i :: l) → s i ≠ r i → Q (put s i (r i))) ∧
      Falls Q r l

theorem falls_append {Q : (I → Bool) → Prop} {r : I → Bool} {k : List I} (fk : Falls Q r k) :
    ∀ l : List I, (∀ i, i ∈ l → ∀ s, Q s → (∀ j, s j ≠ r j → j ∈ l ∨ j ∈ k) → s i ≠ r i →
      Q (put s i (r i))) → Falls Q r (l ++ k)
  | [], _ => fk
  | i :: l, h => by
    refine ⟨fun s qs cover ne => h i (List.mem_cons_self _ _) s qs (fun j hj => ?_) ne,
      falls_append fk l fun i' hi s qs cover ne => h i' (List.mem_cons_of_mem _ hi) s qs
        (fun j hj => (cover j hj).imp_left (List.mem_cons_of_mem _)) ne⟩
    rcases List.mem_cons.1 (cover j hj) with e | e
    · exact Or.inl (e ▸ List.mem_cons_self _ _)
    · exact (List.mem_append.1 e).imp_left (List.mem_cons_of_mem _)

section Straight

variable {L Q : (I → Bool) → Prop} {r s t : I → Bool}

theorem put_rest {i : I} {l : List I} (cover : ∀ j, s j ≠ r j → j ∈ i :: l) :
    ∀ j, put s i (r i) j ≠ r j → j ∈ l := by
  intro j hj
  by_cases e : j = i
  · rw [e, put_same] at hj
    exact absurd rfl hj
  · rw [put_other s _ e] at hj
    exact (List.mem_cons.1 (cover j hj)).resolve_left e

theorem skip_rest {i : I} {l : List I} (cover : ∀ j, s j ≠ r j → j ∈ i :: l) (h : s i = r i) :
    ∀ j, s j ≠ r j → j ∈ l := fun j hj =>
  (List.mem_cons.1 (cover j hj)).resolve_left fun e => hj (e ▸ h)

theorem straight_skip {i : I} (l : List I) (h : s i = r i) :
    straight r (i :: l) s = straight r l s := if_pos h

theorem straight_put {i : I} (l : List I) (h : s i ≠ r i) :
    straight r (i :: l) s = put s i (r i) :: straight r l (put s i (r i)) := if_neg h

/-- The straight walk ends at `r` and stays in `Q`. -/
theorem straight_walk : ∀ (l : List I) {s : I → Bool}, Falls Q r l →
    Q s → (∀ j, s j ≠ r j → j ∈ l) → Walk Q s (straight r l s) r
  | [], s, _, qs, cover => by
    have e : s = r := funext fun j => Classical.byContradiction fun h =>
      absurd (cover j h) (List.not_mem_nil j)
    rw [← e]
    exact .stop qs
  | i :: l, s, falls, qs, cover => by
    by_cases h : s i = r i
    · rw [straight_skip l h]
      exact straight_walk l falls.2 qs (skip_rest cover h)
    · rw [straight_put l h]
      exact .move qs ⟨i, put_flip fun e => h e.symm⟩
        (straight_walk l falls.2 (falls.1 s qs cover h) (put_rest cover))

/-- **One step does not matter.** When `s` and `t` differ in one piece, the straight walk from `s`
deforms into the step to `t` followed by the straight walk from `t`. -/
theorem straight_step (legal : ∀ s, Q s → L s) : ∀ (l : List I) {s t : I → Bool}, Falls Q r l →
    Q s → Q t → (∀ j, s j ≠ r j → j ∈ l) → (∀ j, t j ≠ r j → j ∈ l) → OneMove s t →
    Deform L s (straight r l s) (t :: straight r l t)
  | [], s, t, _, _, _, cs, ct, m => by
    obtain ⟨k, hk, _⟩ := m
    have es : s k = r k := Classical.byContradiction fun h => absurd (cs k h) (List.not_mem_nil k)
    have et : t k = r k := Classical.byContradiction fun h => absurd (ct k h) (List.not_mem_nil k)
    exact absurd (et.trans es.symm) hk
  | i :: l, s, t, falls, qs, qt, cs, ct, m => by
    have m' := m
    obtain ⟨k, hk, rest⟩ := m
    by_cases ki : k = i
    · subst ki
      by_cases h : s k = r k
      · have h' : t k ≠ r k := fun e => hk (e.trans h.symm)
        have e : put t k (r k) = s := by
          funext j
          by_cases jk : j = k
          · rw [jk, put_same]; exact h.symm
          · rw [put_other t _ jk]; exact rest j jk
        rw [straight_skip l h, straight_put l h', e]
        exact (Deform.back _ (legal t qt) m').symm
      · have h' : t k = r k := by
          revert hk h
          cases s k <;> cases t k <;> cases r k <;> simp
        have e : put s k (r k) = t := by
          funext j
          by_cases jk : j = k
          · rw [jk, put_same]; exact h'.symm
          · rw [put_other s _ jk]; exact (rest j jk).symm
        rw [straight_skip l h', straight_put l h, e]
        exact .refl _ _
    · have same : t i = s i := rest i fun e => ki e.symm
      by_cases h : s i = r i
      · rw [straight_skip l h, straight_skip l (same.trans h)]
        exact straight_step legal l falls.2 qs qt (skip_rest cs h) (skip_rest ct (same.trans h)) m'
      · have h' : t i ≠ r i := fun e => h (same.symm.trans e)
        have qs' := falls.1 s qs cs h
        have qt' := falls.1 t qt ct h'
        have f : Flip k (put s i (r i)) (put t i (r i)) := by
          refine ⟨by rw [put_other t _ ki, put_other s _ ki]; exact hk, fun j jk => ?_⟩
          by_cases ji : j = i
          · rw [ji, put_same, put_same]
          · rw [put_other t _ ji, put_other s _ ji]; exact rest j jk
        have ih := straight_step legal l falls.2 qs' qt' (put_rest cs) (put_rest ct) ⟨k, f⟩
        rw [straight_put l h, straight_put l h']
        exact (Deform.cons (legal _ qs') ⟨i, put_flip fun e => h e.symm⟩ ih).trans
          (.square _ (fun e => ki e.symm) (legal _ qs') (legal _ qt') (legal _ qt)
            (put_flip fun e => h e.symm) f ⟨hk, rest⟩ (put_flip fun e => h' e.symm))

/-- If all pieces can be put in place one after the other, all walks in `Q` with the same ends
deform into each other. -/
theorem falls_flat (legal : ∀ s, Q s → L s) {l : List I} (falls : Falls Q r l)
    (cover : ∀ s, Q s → ∀ j, s j ≠ r j → j ∈ l) {a b : List (I → Bool)} (h : Walk Q s a t)
    (k : Walk Q s b t) : Deform L s a b := by
  have pull : ∀ {s t a}, Walk Q s a t → Deform L s (straight r l s) (a ++ straight r l t) := by
    intro s t a w
    induction w with
    | stop _ => exact .refl _ _
    | move qs m w ih =>
      exact (straight_step legal l falls qs w.first (cover _ qs) (cover _ w.first) m).trans
        (.cons (legal _ w.first) m ih)
  have both := (pull h).symm.trans (pull k)
  have down := (straight_walk l falls h.last (cover _ h.last)).mono legal
  obtain ⟨c, _, e, _⟩ := down.reverse
  have h1 := Deform.left (h.mono legal) e
  have h2 := Deform.left (k.mono legal) e
  have h3 := both.right c
  rw [List.append_assoc, List.append_assoc] at h3
  rw [List.append_nil] at h1 h2
  exact (h1.symm.trans h3).trans h2

theorem falls_joined {l : List I} (falls : Falls Q r l)
    (cover : ∀ s, Q s → ∀ j, s j ≠ r j → j ∈ l) (qs : Q s) (qt : Q t) : ∃ a, Walk Q s a t := by
  obtain ⟨c, w, _, _⟩ := (straight_walk l falls qt (cover _ qt)).reverse
  exact ⟨_, (straight_walk l falls qs (cover _ qs)).append w⟩

end Straight

/-! ### Two sets without loops that meet in connected pieces -/

/-- Let every move of `S` stay in `A` or stay in `B`. Let walks in `A` and walks in `B` make no
loops. Whenever a walk in `B` joins two states of `A`, let some walk in both sets join them. Then
every walk between states of `A` deforms into a walk in `A`. -/
theorem glue {S A B : (I → Bool) → Prop} (AS : ∀ s, A s → S s)
    (cover : ∀ s t, S s → S t → OneMove s t → (A s ∧ A t) ∨ (B s ∧ B t))
    (flatB : ∀ {s t a b}, Walk B s a t → Walk B s b t → Deform S s a b)
    (meet : ∀ {s t a}, Walk B s a t → A s → A t → ∃ b, Walk (fun u => A u ∧ B u) s b t)
    {c t : I → Bool} {a : List (I → Bool)} (w : Walk S c a t) : A t →
    (A c → ∃ b, Walk A c b t ∧ Deform S c a b) ∧
    (∀ s p, A s → Walk B s p c → ∃ b, Walk A s b t ∧ Deform S s (p ++ a) b) := by
  induction w with
  | stop _ =>
    intro ht
    refine ⟨fun hc => ⟨[], .stop hc, .refl _ _⟩, fun s p hs wp => ?_⟩
    obtain ⟨b, wb⟩ := meet wp hs ht
    refine ⟨b, wb.mono fun _ h => h.1, ?_⟩
    rw [List.append_nil]
    exact flatB wp (wb.mono fun _ h => h.2)
  | @move c c' t a' hc m w ih =>
    intro ht
    have ih := ih ht
    rcases cover c c' hc w.first m with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨b, wb, db⟩ := ih.1 h'
      have first : Walk A c (c' :: b) t := .move h m wb
      have same : Deform S c (c' :: a') (c' :: b) := .cons w.first m db
      refine ⟨fun _ => ⟨_, first, same⟩, fun s p hs wp => ?_⟩
      obtain ⟨q, wq⟩ := meet wp hs h
      have wq' : Walk A s q c := wq.mono fun _ h => h.1
      refine ⟨q ++ (c' :: b), wq'.append first, ?_⟩
      exact ((flatB wp (wq.mono fun _ h => h.2)).right _).trans
        (Deform.left (wq'.mono AS) same)
    · refine ⟨fun hA => ih.2 c [c'] hA (.move h m (.stop h')), fun s p hs wp => ?_⟩
      have := ih.2 s (p ++ [c']) hs (wp.append (.move h m (.stop h')))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- Under the conditions of `glue` the whole set has no loops, when walks in `A` make no loops
and every state can walk to `A`. -/
theorem glue_flat {S A B : (I → Bool) → Prop} (AS : ∀ s, A s → S s)
    (cover : ∀ s t, S s → S t → OneMove s t → (A s ∧ A t) ∨ (B s ∧ B t))
    (flatA : ∀ {s t a b}, Walk A s a t → Walk A s b t → Deform S s a b)
    (flatB : ∀ {s t a b}, Walk B s a t → Walk B s b t → Deform S s a b)
    (meet : ∀ {s t a}, Walk B s a t → A s → A t → ∃ b, Walk (fun u => A u ∧ B u) s b t)
    (home : ∀ s, S s → ∃ t a, A t ∧ Walk S s a t)
    {s t : I → Bool} {a b : List (I → Bool)} (h : Walk S s a t) (k : Walk S s b t) :
    Deform S s a b := by
  refine same_of_closed (fun {x a} w => ?_) h k
  obtain ⟨z, c, hz, wc⟩ := home x w.first
  obtain ⟨c', wc', e1, _⟩ := wc.reverse
  have loop : Walk S z (c' ++ (a ++ c)) z := wc'.append (w.append wc)
  obtain ⟨b, wb, db⟩ := (glue AS cover flatB meet loop hz).1 hz
  have none : Deform S z (c' ++ (a ++ c)) [] := db.trans (flatA wb (.stop hz))
  have h1 : Deform S x (c ++ ((c' ++ (a ++ c)) ++ c')) (c ++ ([] ++ c')) :=
    Deform.left wc (none.right c')
  have h2 : Deform S x (c ++ ((c' ++ (a ++ c)) ++ c')) a := by
    have p1 : Deform S x ((c ++ c') ++ (a ++ (c ++ c'))) ([] ++ (a ++ (c ++ c'))) := e1.right _
    have p2 : Deform S x (a ++ (c ++ c')) (a ++ []) := Deform.left w e1
    have p3 := p1.trans p2
    simpa only [List.append_assoc, List.nil_append, List.append_nil] using p3
  exact (h2.symm.trans h1).trans e1

/-! ### The machine with three copies -/

/-- The hidden pieces: a switch for each copy and the pieces of each copy. -/
abbrev Hid (D : Type) := Fin 3 ⊕ (Fin 3 × D)

/-- What is written in copy `c`. -/
def copy (h : Hid D → Bool) (c : Fin 3) : D → Bool := fun d => h (.inr (c, d))

/-- At least one switch is on. A copy that is switched on is correct. Two copies that are switched
on are nested in the order of the copies. -/
structure Three (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (h : Hid D → Bool) : Prop where
  some : ∃ c, h (.inl c) = true
  good : ∀ c, h (.inl c) = true → Good (copy h c)
  nest : ∀ c c', c < c' → h (.inl c) = true → h (.inl c') = true → Le (copy h c) (copy h c')

section Copies

variable {Good : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop}
variable {h s t : Hid D → Bool} {p q e : D → Bool} {c : Fin 3} {K : Prop}

/-- The states in which copy 0 may be switched on with `p` in it. If `K` holds, then `p` is
already there. -/
structure Room (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop) (K : Prop)
    (p : D → Bool) (h : Hid D → Bool) : Prop where
  legal : Three Good Le h
  low : h (.inl 0) = true → copy h 0 = p
  above : ∀ c, 0 < c → h (.inl c) = true → Le p (copy h c)
  fixed : K → copy h 0 = p

theorem copy_put_bit {c c' : Fin 3} (n : c' ≠ c) (d : D) (b : Bool) :
    copy (put h (.inr (c, d)) b) c' = copy h c' :=
  funext fun d' => put_other h b (by simp [n])

theorem copy_put_switch (c c' : Fin 3) (b : Bool) : copy (put h (.inl c) b) c' = copy h c' :=
  funext fun d => put_other h b (by simp)

/-- A copy that is switched off can be rewritten. -/
theorem room_bit (a : Room Good Le K p h) (off : h (.inl c) = false) (nk : c = 0 → ¬ K) (d : D)
    (b : Bool) : Room Good Le K p (put h (.inr (c, d)) b) := by
  have sw : ∀ c', put h (.inr (c, d)) b (.inl c') = h (.inl c') := fun c' => put_other h b (by simp)
  have on : ∀ {c'}, put h (.inr (c, d)) b (.inl c') = true → h (.inl c') = true ∧ c' ≠ c := by
    intro c' k
    rw [sw] at k
    exact ⟨k, fun e => by rw [e, off] at k; exact Bool.noConfusion k⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨c', k⟩ := a.legal.some
    exact ⟨c', (sw c').trans k⟩
  · intro c' k
    rw [copy_put_bit (on k).2]
    exact a.legal.good c' (on k).1
  · intro c' c'' l k k'
    rw [copy_put_bit (on k).2, copy_put_bit (on k').2]
    exact a.legal.nest c' c'' l (on k).1 (on k').1
  · intro k
    rw [copy_put_bit (on k).2]
    exact a.low (on k).1
  · intro c' l k
    rw [copy_put_bit (on k).2]
    exact a.above c' l (on k).1
  · intro k
    rw [copy_put_bit fun e => nk e.symm k]
    exact a.fixed k

/-- While copy 0 is on the others can be switched off. -/
theorem room_off (a : Room Good Le K p h) (on : h (.inl 0) = true) (n : c ≠ 0) :
    Room Good Le K p (put h (.inl c) false) := by
  have sw : ∀ {c'}, put h (.inl c) false (.inl c') = true → h (.inl c') = true := by
    intro c' k
    by_cases e : c' = c
    · rw [e, put_same] at k; exact Bool.noConfusion k
    · rw [put_other h _ (by simp [e])] at k; exact k
  refine ⟨⟨⟨0, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [put_other h _ (by simp [n.symm])]; exact on
  · intro c' k; rw [copy_put_switch]; exact a.legal.good c' (sw k)
  · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
    exact a.legal.nest c' c'' l (sw k) (sw k')
  · intro k; rw [copy_put_switch]; exact a.low (sw k)
  · intro c' l k; rw [copy_put_switch]; exact a.above c' l (sw k)
  · intro k; rw [copy_put_switch]; exact a.fixed k

/-- When `p` is in copy 0 this copy can be switched on. -/
theorem room_on (a : Room Good Le K p h) (gp : Good p) (e : copy h 0 = p) :
    Room Good Le K p (put h (.inl 0) true) := by
  have sw : ∀ {c'}, c' ≠ 0 → put h (.inl 0) true (.inl c') = h (.inl c') :=
    fun n => put_other h _ (by simp [n])
  refine ⟨⟨⟨0, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c' k; rw [copy_put_switch]
    by_cases z : c' = 0
    · rw [z, e]; exact gp
    · exact a.legal.good c' ((sw z).symm.trans k)
  · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
    have z'' : c'' ≠ 0 := fun z => by rw [z] at l; exact absurd l (Fin.not_lt_zero c')
    have k'' := (sw z'').symm.trans k'
    by_cases z : c' = 0
    · rw [z, e]; exact a.above c'' (z ▸ l) k''
    · exact a.legal.nest c' c'' l ((sw z).symm.trans k) k''
  · intro _; rw [copy_put_switch]; exact e
  · intro c' l k; rw [copy_put_switch]
    exact a.above c' l
      ((sw fun z => by rw [z] at l; exact absurd l (Fin.not_lt_zero 0)).symm.trans k)
  · intro _; rw [copy_put_switch]; exact e

/-- The state of rest. Copy 0 is on, the others are off, and `p` is in every copy. -/
def rest (p : D → Bool) : Hid D → Bool
  | .inl c => decide (c = 0)
  | .inr (_, d) => p d

/-- The pieces of copy `c`. -/
def bits [Listed D] (c : Fin 3) : List (Hid D) := (Listed.all : List D).map fun d => .inr (c, d)

theorem mem_bits [Listed D] {c : Fin 3} {i : Hid D} : i ∈ bits c ↔ ∃ d, i = .inr (c, d) :=
  ⟨fun h => let ⟨d, _, e⟩ := List.mem_map.1 h; ⟨d, e.symm⟩,
    fun ⟨d, e⟩ => List.mem_map.2 ⟨d, Listed.complete d, e.symm⟩⟩

/-- The order in which the pieces are put to rest. -/
def order (D : Type) [Listed D] : List (Hid D) :=
  bits 0 ++ ([.inl 0] ++ ([.inl 1, .inl 2] ++ (bits 1 ++ (bits 2 ++ []))))

theorem fin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem last_two : ∀ c c' : Fin 3, c < c' → c ≠ 0 → c = 1 ∧ c' = 2 := by decide

theorem mem_order [Listed D] (i : Hid D) : i ∈ order D := by
  simp only [order, List.mem_append, mem_bits, List.mem_cons, List.mem_nil_iff, or_false]
  rcases i with c | ⟨c, d⟩ <;> rcases fin3 c with e | e | e <;> subst e
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (.inl rfl)))
  · exact .inr (.inr (.inl (.inr rfl)))
  · exact .inl ⟨d, rfl⟩
  · exact .inr (.inr (.inr (.inl ⟨d, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨d, rfl⟩)))

theorem room_falls [Listed D] (gp : Good p) : Falls (Room Good Le K p) (rest p) (order D) := by
  have sit : ∀ {s : Hid D → Bool} {c : Fin 3}, ¬ s (.inl c) ≠ rest p (.inl c) →
      s (.inl c) = decide (c = 0) := fun h => Classical.byContradiction h
  have none : Falls (Room Good Le K p) (rest p) [] := trivial
  refine falls_append (falls_append (falls_append (falls_append (falls_append none _ ?_) _ ?_) _
    ?_) _ ?_) _ ?_
  · intro i hi s a cover _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    have off : s (.inl 2) = false := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    rw [e]
    exact room_bit a off (by simp) d _
  · intro i hi s a cover _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    have off : s (.inl 1) = false := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    rw [e]
    exact room_bit a off (by simp) d _
  · intro i hi s a cover _
    have on : s (.inl 0) = true := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e <;> rw [e]
    · exact room_off a on (by simp)
    · exact room_off a on (by simp)
  · intro i hi s a cover _
    rw [List.mem_singleton.1 hi]
    refine room_on a gp (funext fun d => Classical.byContradiction fun k => ?_)
    have := cover (.inr (0, d)) k
    simp [mem_bits] at this
  · intro i hi s a _ ne
    obtain ⟨d, e⟩ := mem_bits.1 hi
    subst e
    have nk : ¬ K := fun k => ne (congrFun (a.fixed k) d)
    have off : s (.inl 0) = false := by
      cases k : s (.inl 0) with
      | false => rfl
      | true => exact absurd (congrFun (a.low k) d) ne
    exact room_bit a off (fun _ => nk) d _

theorem room_flat [Listed D] (gp : Good p) {a b : List (Hid D → Bool)}
    (w : Walk (Room Good Le K p) s a t) (v : Walk (Room Good Le K p) s b t) :
    Deform (Three Good Le) s a b :=
  falls_flat (fun _ k => k.legal) (room_falls gp) (fun _ _ j _ => mem_order j) w v

theorem room_joined [Listed D] (gp : Good p) (hs : Room Good Le K p s) (ht : Room Good Le K p t) :
    ∃ a, Walk (Room Good Le K p) s a t :=
  falls_joined (room_falls gp) (fun _ _ j _ => mem_order j) hs ht

/-! ### Two copies are connected

Copy 0 is off and holds `p`. The other two copies hold proofs above `p`. -/

/-- Copy 0 is off and holds `p`, and what the other copies show is above `p`. -/
structure Off (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (p : D → Bool) (h : Hid D → Bool) : Prop where
  legal : Three Good Le h
  off : h (.inl 0) = false
  above : ∀ c, 0 < c → h (.inl c) = true → Le p (copy h c)
  fixed : copy h 0 = p

/-- The state `h` with `q` written in copy `c`. -/
def fill (h : Hid D → Bool) (c : Fin 3) (q : D → Bool) : Hid D → Bool
  | .inl c' => h (.inl c')
  | .inr (c', d) => if c' = c then q d else h (.inr (c', d))

theorem fill_same : copy (fill h c q) c = q := funext fun _ => if_pos rfl

theorem fill_other {c' : Fin 3} (n : c' ≠ c) : copy (fill h c q) c' = copy h c' :=
  funext fun _ => if_neg n

/-- Hidden moves can write anything in a copy, if all ways to fill this copy are legal. -/
theorem rewrite [Listed D] {S : (Hid D → Bool) → Prop} (c : Fin 3) (q : D → Bool)
    (ok : ∀ k : Hid D → Bool, (∀ c', k (.inl c') = h (.inl c')) →
      (∀ c', c' ≠ c → copy k c' = copy h c') → S k) : ∃ a, Walk S h a (fill h c q) := by
  let Q : (Hid D → Bool) → Prop := fun k => (∀ c', k (.inl c') = h (.inl c')) ∧
    ∀ c', c' ≠ c → copy k c' = copy h c'
  have falls : Falls Q (fill h c q) (bits c ++ []) := by
    refine falls_append (show Falls Q (fill h c q) [] from trivial) _ ?_
    intro i hi s a _ _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    rw [e]
    exact ⟨fun c' => (put_other s _ (by simp)).trans (a.1 c'),
      fun c' n => (copy_put_bit n d _).trans (a.2 c' n)⟩
  have w : Walk Q h _ (fill h c q) := straight_walk _ falls ⟨fun _ => rfl, fun _ _ => rfl⟩ (by
    intro j hj
    rw [List.append_nil]
    rcases j with c' | ⟨c', d⟩
    · exact absurd rfl hj
    · by_cases n : c' = c
      · exact mem_bits.2 ⟨d, by rw [n]⟩
      · exact absurd (if_neg n).symm hj)
  exact ⟨_, w.mono fun k a => ok k a.1 a.2⟩

theorem off_fill (a : Off Good Le p h) (off : h (.inl c) = false) (pos : c ≠ 0)
    (k : Hid D → Bool) (sw : ∀ c', k (.inl c') = h (.inl c'))
    (same : ∀ c', c' ≠ c → copy k c' = copy h c') : Off Good Le p k := by
  have on : ∀ {c'}, k (.inl c') = true → h (.inl c') = true ∧ c' ≠ c := by
    intro c' k
    rw [sw] at k
    exact ⟨k, fun e => by rw [e, off] at k; exact Bool.noConfusion k⟩
  refine ⟨⟨?_, ?_, ?_⟩, (sw 0).trans a.off, ?_, (same 0 pos.symm).trans a.fixed⟩
  · obtain ⟨c', k⟩ := a.legal.some
    exact ⟨c', (sw c').trans k⟩
  · intro c' k
    rw [same c' (on k).2]
    exact a.legal.good c' (on k).1
  · intro c' c'' l k k'
    rw [same c' (on k).2, same c'' (on k').2]
    exact a.legal.nest c' c'' l (on k).1 (on k').1
  · intro c' l k
    rw [same c' (on k).2]
    exact a.above c' l (on k).1

/-- Copy 1 is on, the other copies are off, and `p` is in every copy. -/
def door (p : D → Bool) : Hid D → Bool
  | .inl c => decide (c = 1)
  | .inr (_, d) => p d

theorem flip_switch {b : Bool} (n : b ≠ h (.inl c)) : OneMove h (put h (.inl c) b) :=
  ⟨_, put_flip n⟩

/-- First case. Copy 1 is off. Write `p` in it, switch it on, switch copy 2 off and write `p`. -/
theorem off_first [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (a : Off Good Le p h)
    (o1 : h (.inl 1) = false) : ∃ w, Walk (Off Good Le p) h w (door p) := by
  have o2 : h (.inl 2) = true := by
    obtain ⟨c, k⟩ := a.legal.some
    rcases fin3 c with e | e | e <;> rw [e] at k
    · rw [a.off] at k; exact Bool.noConfusion k
    · rw [o1] at k; exact Bool.noConfusion k
    · exact k
  obtain ⟨w1, k1⟩ := rewrite (S := Off Good Le p) 1 p (off_fill a o1 (by simp))
  have a1 := k1.last
  have b1 : fill h 1 p (.inl 1) = false := o1
  have c1 : copy (fill h 1 p) 1 = p := fill_same
  -- switch copy 1 on
  have a2 : Off Good Le p (put (fill h 1 p) (.inl 1) true) := by
    have sw : ∀ {c'}, c' ≠ 1 → put (fill h 1 p) (.inl 1) true (.inl c') = fill h 1 p (.inl c') :=
      fun n => put_other _ _ (by simp [n])
    refine ⟨⟨⟨1, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro c' k; rw [copy_put_switch]
      by_cases z : c' = 1
      · rw [z, c1]; exact gp
      · exact a1.legal.good c' ((sw z).symm.trans k)
    · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
      have n0 : c' ≠ 0 := fun z => by
        rw [z, sw (by simp), a1.off] at k; exact Bool.noConfusion k
      have e' := last_two c' c'' l n0
      rw [e'.1, e'.2, c1]
      rw [e'.2, sw (by simp)] at k'
      exact a1.above 2 (by decide) k'
    · rw [sw (by simp)]; exact a1.off
    · intro c' l k; rw [copy_put_switch]
      by_cases z : c' = 1
      · rw [z, c1]; exact self p gp
      · exact a1.above c' l ((sw z).symm.trans k)
    · rw [copy_put_switch]; exact a1.fixed
  have m2 : OneMove (fill h 1 p) (put (fill h 1 p) (.inl 1) true) :=
    flip_switch (by rw [b1]; simp)
  generalize hk : put (fill h 1 p) (.inl 1) true = k at a2 m2
  have k1on : k (.inl 1) = true := by rw [← hk]; exact put_same _ _ _
  have k2on : k (.inl 2) = true := by rw [← hk, put_other _ _ (by simp)]; exact o2
  have kcopy : copy k 1 = p := by rw [← hk, copy_put_switch]; exact c1
  -- switch copy 2 off
  have a3 : Off Good Le p (put k (.inl 2) false) := by
    have sw : ∀ {c'}, put k (.inl 2) false (.inl c') = true → k (.inl c') = true := by
      intro c' j
      by_cases e : c' = 2
      · rw [e, put_same] at j; exact Bool.noConfusion j
      · rw [put_other k _ (by simp [e])] at j; exact j
    refine ⟨⟨⟨1, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [put_other k _ (by simp)]; exact k1on
    · intro c' j; rw [copy_put_switch]; exact a2.legal.good c' (sw j)
    · intro c' c'' l j j'; rw [copy_put_switch, copy_put_switch]
      exact a2.legal.nest c' c'' l (sw j) (sw j')
    · rw [put_other k _ (by simp)]; exact a2.off
    · intro c' l j; rw [copy_put_switch]; exact a2.above c' l (sw j)
    · rw [copy_put_switch]; exact a2.fixed
  have m3 : OneMove k (put k (.inl 2) false) := flip_switch (by rw [k2on]; simp)
  obtain ⟨w4, k4⟩ := rewrite (S := Off Good Le p) 2 p
    (off_fill a3 (put_same _ _ _) (by simp))
  have last : fill (put k (.inl 2) false) 2 p = door p := by
    funext i
    rcases i with c | ⟨c, d⟩
    · show put k (.inl 2) false (.inl c) = decide (c = 1)
      rcases fin3 c with e | e | e <;> rw [e]
      · rw [put_other k _ (by simp), a2.off]; rfl
      · rw [put_other k _ (by simp), k1on]; rfl
      · rw [put_same]; rfl
    · rcases fin3 c with e | e | e <;> rw [e]
      · exact congrFun a3.fixed d
      · show put k (.inl 2) false (.inr (1, d)) = p d
        rw [put_other k _ (by simp)]; exact congrFun kcopy d
      · exact congrFun fill_same d
  rw [last] at k4
  exact ⟨_, k1.append (.move a1 m2 (.move a2 m3 k4))⟩

/-- From every state there is a walk to the door. -/
theorem off_door [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (a : Off Good Le p h) :
    ∃ w, Walk (Off Good Le p) h w (door p) := by
  -- Second case. Copies 1 and 2 are both on. Switch copy 1 off.
  have second : ∀ {h : Hid D → Bool}, Off Good Le p h → h (.inl 1) = true → h (.inl 2) = true →
      ∃ w, Walk (Off Good Le p) h w (door p) := by
    intro h a o1 o2
    have sw : ∀ {c'}, put h (.inl 1) false (.inl c') = true → h (.inl c') = true := by
      intro c' j
      by_cases e : c' = 1
      · rw [e, put_same] at j; exact Bool.noConfusion j
      · rw [put_other h _ (by simp [e])] at j; exact j
    have a1 : Off Good Le p (put h (.inl 1) false) := by
      refine ⟨⟨⟨2, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [put_other h _ (by simp)]; exact o2
      · intro c' j; rw [copy_put_switch]; exact a.legal.good c' (sw j)
      · intro c' c'' l j j'; rw [copy_put_switch, copy_put_switch]
        exact a.legal.nest c' c'' l (sw j) (sw j')
      · rw [put_other h _ (by simp)]; exact a.off
      · intro c' l j; rw [copy_put_switch]; exact a.above c' l (sw j)
      · rw [copy_put_switch]; exact a.fixed
    obtain ⟨w, k⟩ := off_first gp self a1 (put_same _ _ _)
    exact ⟨_, .move a (flip_switch (by rw [o1]; simp)) k⟩
  cases o1 : h (.inl 1) with
  | false => exact off_first gp self a o1
  | true =>
    cases o2 : h (.inl 2) with
    | true => exact second a o1 o2
    | false =>
      -- Third case. Only copy 1 is on. Copy it to copy 2 and switch copy 2 on.
      obtain ⟨w1, k1⟩ := rewrite (S := Off Good Le p) 2 (copy h 1) (off_fill a o2 (by simp))
      have a1 := k1.last
      have c2 : copy (fill h 2 (copy h 1)) 2 = copy h 1 := fill_same
      have c1 : copy (fill h 2 (copy h 1)) 1 = copy h 1 := fill_other (by simp)
      have g1 := a.legal.good 1 o1
      have sw : ∀ {c'}, c' ≠ 2 → put (fill h 2 (copy h 1)) (.inl 2) true (.inl c') =
          fill h 2 (copy h 1) (.inl c') := fun n => put_other _ _ (by simp [n])
      have a2 : Off Good Le p (put (fill h 2 (copy h 1)) (.inl 2) true) := by
        refine ⟨⟨⟨2, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
        · intro c' k; rw [copy_put_switch]
          by_cases z : c' = 2
          · rw [z, c2]; exact g1
          · exact a1.legal.good c' ((sw z).symm.trans k)
        · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
          have n0 : c' ≠ 0 := fun z => by
            rw [z, sw (by simp), a1.off] at k; exact Bool.noConfusion k
          have e' := last_two c' c'' l n0
          rw [e'.1, e'.2, c1, c2]
          exact self _ g1
        · rw [sw (by simp)]; exact a1.off
        · intro c' l k; rw [copy_put_switch]
          by_cases z : c' = 2
          · rw [z, c2]; exact a.above 1 (by decide) o1
          · exact a1.above c' l ((sw z).symm.trans k)
        · rw [copy_put_switch]; exact a1.fixed
      obtain ⟨w, k⟩ := second a2 (by rw [sw (by simp)]; exact o1) (put_same _ _ _)
      have b2 : fill h 2 (copy h 1) (.inl 2) = false := o2
      exact ⟨_, k1.append (.move a1 (flip_switch (by rw [b2]; simp)) k)⟩

theorem off_joined [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (hs : Off Good Le p s)
    (ht : Off Good Le p t) : ∃ w, Walk (Off Good Le p) s w t := by
  obtain ⟨a, wa⟩ := off_door gp self hs
  obtain ⟨b, wb⟩ := off_door gp self ht
  obtain ⟨c, wc, _, _⟩ := wb.reverse
  exact ⟨_, wa.append wc⟩

/-! ### Three copies are connected and have no loops -/

/-- Copy 0 holds a correct proof and may be switched on. -/
def Lies (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (h : Hid D → Bool) : Prop :=
  Three Good Le h ∧ Good (copy h 0) ∧ ∀ c, 0 < c → h (.inl c) = true → Le (copy h 0) (copy h c)

theorem copy_move (m : OneMove s t) (c : Fin 3) :
    copy t c = copy s c ∨ OneMove (copy s c) (copy t c) := by
  obtain ⟨i, n, o⟩ := m
  by_cases h : ∃ d, i = .inr (c, d)
  · obtain ⟨d, e⟩ := h
    subst e
    exact Or.inr ⟨d, n, fun d' k => o _ (by simp [k])⟩
  · exact Or.inl (funext fun d => o _ fun e => h ⟨d, e.symm⟩)

/-- A correct proof in copy 0 cannot change as long as it may be switched on. -/
theorem lies_room (apart : ∀ p q, Good p → Good q → ¬ OneMove p q) {a : List (Hid D → Bool)}
    (w : Walk (Lies Good Le) s a t) : Walk (Room Good Le True (copy s 0)) s a t := by
  have room : ∀ {u}, Lies Good Le u → ∀ {p}, copy u 0 = p → Room Good Le True p u := by
    intro u a p e
    subst e
    exact ⟨a.1, fun _ => rfl, a.2.2, fun _ => rfl⟩
  induction w with
  | stop a => exact .stop (room a rfl)
  | move a m w ih =>
    have e := (copy_move m 0).resolve_right (apart _ _ a.2.1 w.first.2.1)
    rw [e] at ih
    exact .move (room a rfl) m ih

/-- **Three copies make one class.** Let correct proofs never differ in one piece. Let every
correct proof be above itself, and let `e` be a correct proof below all others. Then hidden moves
join any two states of the machine with three copies, and hidden moves with the same ends deform
into each other. -/
theorem one_class [Listed D] (apart : ∀ p q, Good p → Good q → ¬ OneMove p q)
    (self : ∀ p, Good p → Le p p) (ge : Good e) (least : ∀ p, Good p → Le e p) :
    (∀ {s t}, Three Good Le s → Three Good Le t → ∃ a, Walk (Three Good Le) s a t) ∧
    (∀ {s t a b}, Walk (Three Good Le) s a t → Walk (Three Good Le) s b t →
      Deform (Three Good Le) s a b) := by
  have inA : ∀ {u}, Three Good Le u → u (.inl 0) = false → Room Good Le False e u := by
    intro u a off
    exact ⟨a, fun on => by rw [off] at on; exact Bool.noConfusion on,
      fun c _ on => least _ (a.good c on), False.elim⟩
  have inB : ∀ {u}, Three Good Le u → u (.inl 0) = true → Lies Good Le u := fun a on =>
    ⟨a, a.good 0 on, fun c l k => a.nest 0 c l on k⟩
  have beside : ∀ {s t : Hid D → Bool}, OneMove s t → s (.inl 0) = true → t (.inl 0) = false →
      (∀ c, 0 < c → t (.inl c) = s (.inl c)) ∧ ∀ c, copy t c = copy s c := by
    intro s t m on off
    obtain ⟨i, n, o⟩ := m
    have e : .inl 0 = i := Classical.byContradiction fun k => by
      have := o (.inl 0) k
      rw [on, off] at this
      exact Bool.noConfusion this
    subst e
    refine ⟨fun c l => o _ fun e => ?_, fun c => funext fun d => o _ (by simp)⟩
    rw [Sum.inl.inj e] at l
    exact absurd l (Fin.not_lt_zero 0)
  have cover : ∀ s t, Three Good Le s → Three Good Le t → OneMove s t →
      (Room Good Le False e s ∧ Room Good Le False e t) ∨ (Lies Good Le s ∧ Lies Good Le t) := by
    intro s t hs ht m
    cases s0 : s (.inl 0) with
    | true =>
      refine Or.inr ⟨inB hs s0, ?_⟩
      cases t0 : t (.inl 0) with
      | true => exact inB ht t0
      | false =>
        obtain ⟨b1, b2⟩ := beside m s0 t0
        have bs := inB hs s0
        refine ⟨ht, by rw [b2]; exact bs.2.1, fun c l on => ?_⟩
        rw [b2, b2]
        exact bs.2.2 c l ((b1 c l).symm.trans on)
    | false =>
      cases t0 : t (.inl 0) with
      | true =>
        refine Or.inr ⟨?_, inB ht t0⟩
        obtain ⟨b1, b2⟩ := beside m.symm t0 s0
        have bt := inB ht t0
        refine ⟨hs, by rw [b2]; exact bt.2.1, fun c l on => ?_⟩
        rw [b2, b2]
        exact bt.2.2 c l ((b1 c l).symm.trans on)
      | false => exact Or.inl ⟨inA hs s0, inA ht t0⟩
  have meet : ∀ {s t a}, Walk (Lies Good Le) s a t → Room Good Le False e s →
      Room Good Le False e t →
      ∃ b, Walk (fun u => Room Good Le False e u ∧ Lies Good Le u) s b t := by
    intro s t a w hs ht
    have r := lies_room apart w
    by_cases pe : copy s 0 = e
    · refine ⟨a, r.mono fun u k => ?_⟩
      have ce := (k.fixed trivial).trans pe
      refine ⟨⟨k.legal, fun _ => ce, fun c l on => pe ▸ k.above c l on, False.elim⟩,
        k.legal, ?_, ?_⟩
      · rw [ce]; exact ge
      · intro c l on; rw [ce]; exact pe ▸ k.above c l on
    · have gs := w.first.2.1
      have os : Off Good Le (copy s 0) s := by
        refine ⟨hs.legal, ?_, w.first.2.2, rfl⟩
        cases k : s (.inl 0) with
        | false => rfl
        | true => exact absurd (hs.low k) pe
      have ct := r.last.fixed trivial
      have ot : Off Good Le (copy s 0) t := by
        refine ⟨ht.legal, ?_, r.last.above, ct⟩
        cases k : t (.inl 0) with
        | false => rfl
        | true => exact absurd (ct.symm.trans (ht.low k)) pe
      obtain ⟨b, wb⟩ := off_joined gs self os ot
      refine ⟨b, wb.mono fun u k => ⟨inA k.legal k.off, k.legal, ?_, ?_⟩⟩
      · rw [k.fixed]; exact gs
      · intro c l on; rw [k.fixed]; exact k.above c l on
  have home : ∀ s, Three Good Le s →
      ∃ t a, Room Good Le False e t ∧ Walk (Three Good Le) s a t := by
    intro s hs
    cases s0 : s (.inl 0) with
    | false => exact ⟨s, [], inA hs s0, .stop hs⟩
    | true =>
      have gs := hs.good 0 s0
      let m : Hid D → Bool := fun i => match i with
        | .inl c => decide (c ≠ 2)
        | .inr (_, d) => copy s 0 d
      have rm : Room Good Le True (copy s 0) m :=
        ⟨⟨⟨0, rfl⟩, fun _ _ => gs, fun _ _ _ _ _ => self _ gs⟩, fun _ => rfl,
          fun _ _ _ => self _ gs, fun _ => rfl⟩
      obtain ⟨a, w⟩ := room_joined gs (⟨hs, fun _ => rfl, fun c l on => hs.nest 0 c l s0 on,
        fun _ => rfl⟩ : Room Good Le True (copy s 0) s) rm
      have ld : Three Good Le (door (copy s 0)) :=
        ⟨⟨1, rfl⟩, fun _ _ => gs, fun _ _ _ _ _ => self _ gs⟩
      have step : OneMove m (door (copy s 0)) := by
        refine ⟨.inl 0, by simp [m, door], fun j n => ?_⟩
        rcases j with c | ⟨c, d⟩
        · rcases fin3 c with e | e | e <;> subst e
          · exact absurd rfl n
          · rfl
          · rfl
        · rfl
      exact ⟨_, _, inA ld rfl, (w.mono fun _ k => k.legal).append (.move rm.legal step (.stop ld))⟩
  constructor
  · intro s t hs ht
    obtain ⟨s', a, as', wa⟩ := home s hs
    obtain ⟨t', b, bt', wb⟩ := home t ht
    obtain ⟨c, wc⟩ := room_joined ge as' bt'
    obtain ⟨b', wb', _, _⟩ := wb.reverse
    exact ⟨_, wa.append ((wc.mono fun _ k => k.legal).append wb')⟩
  · intro s t a b wa wb
    exact glue_flat (A := Room Good Le False e) (B := Lies Good Le) (fun _ k => k.legal) cover
      (fun h k => room_flat ge h k)
      (fun h k => room_flat h.first.2.1 (lies_room apart h) (lies_room apart k)) meet home wa wb

end Copies

/-! ### The machine plays the puzzle with its loops -/

/-- What the written proofs must satisfy. `Good x d` says that `d` is a correct proof for the
visible position `x`. `Le d d'` says that `d'` is correct wherever `d` is, as for two faces of
which the first lies in the second.

* `accept`: a correct proof exists only for a legal position.
* `apart`: two correct proofs for one position never differ in just one piece.
* `self`: every correct proof is above itself.
* `point`: every legal position has a correct proof below all its correct proofs.
* `edge`: every legal move has a proof that is correct before and after the move and lies below
  all proofs of this kind.
* `square`: every legal square has a proof that is correct at its four corners. -/
structure Proofs (R : (V → Bool) → Prop) (Good : (V → Bool) → (D → Bool) → Prop)
    (Le : (D → Bool) → (D → Bool) → Prop) : Prop where
  accept : ∀ x d, Good x d → R x
  apart : ∀ x p q, Good x p → Good x q → ¬ OneMove p q
  self : ∀ x p, Good x p → Le p p
  point : ∀ x, R x → ∃ e, Good x e ∧ ∀ d, Good x d → Le e d
  edge : ∀ x y, R x → R y → OneMove x y →
    ∃ e, (Good x e ∧ Good y e) ∧ ∀ d, Good x d ∧ Good y d → Le e d
  square : ∀ x y z u i j, i ≠ j → R x → R y → R z → R u → Flip i x y → Flip j y z →
    Flip j x u → Flip i u z → ∃ d, Good x d ∧ Good y d ∧ Good z d ∧ Good u d

theorem three_both {G G' : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop}
    (h : Hid D → Bool) : Three (fun d => G d ∧ G' d) Le h ↔ Three G Le h ∧ Three G' Le h :=
  ⟨fun a => ⟨⟨a.some, fun c k => (a.good c k).1, a.nest⟩,
      ⟨a.some, fun c k => (a.good c k).2, a.nest⟩⟩,
    fun ⟨a, b⟩ => ⟨a.some, fun c k => ⟨a.good c k, b.good c k⟩, a.nest⟩⟩

/-- All switches are on and every copy holds `d`. -/
def full (d : D → Bool) : Hid D → Bool
  | .inl _ => true
  | .inr (_, i) => d i

theorem three_full {G : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop} {d : D → Bool}
    (g : G d) (self : Le d d) : Three G Le (full d) :=
  ⟨⟨0, rfl⟩, fun _ _ => g, fun _ _ _ _ _ => self⟩

/-- The hidden pieces of the machine with three copies keep the loops. -/
theorem three_tight [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    {Le : (D → Bool) → (D → Bool) → Prop} (P : Proofs R Good Le) :
    Tight R fun x => Three (Good x) Le where
  fit x _ a := by
    obtain ⟨c, k⟩ := a.some
    exact P.accept x _ (a.good c k)
  fill x r := by
    obtain ⟨e, g, _⟩ := P.point x r
    exact ⟨full e, three_full g (P.self x e g)⟩
  joined x h g a b := by
    obtain ⟨c, k⟩ := a.some
    obtain ⟨e, ge, least⟩ := P.point x (P.accept x _ (a.good c k))
    exact (one_class (P.apart x) (P.self x) ge least).1 a b
  flat x h g a b wa wb := by
    obtain ⟨c, k⟩ := wa.first.some
    obtain ⟨e, ge, least⟩ := P.point x (P.accept x _ (wa.first.good c k))
    exact (one_class (P.apart x) (P.self x) ge least).2 wa wb
  edge x y rx ry m := by
    obtain ⟨e, ⟨gx, gy⟩, _⟩ := P.edge x y rx ry m
    exact ⟨full e, three_full gx (P.self x e gx), three_full gy (P.self x e gx)⟩
  edge_joined x y h g m a b := by
    obtain ⟨c, k⟩ := a.1.some
    obtain ⟨e, ge, least⟩ := P.edge x y (P.accept x _ (a.1.good c k))
      (P.accept y _ (a.2.good c k)) m
    obtain ⟨w, hw⟩ := (one_class (Good := fun d => Good x d ∧ Good y d) (Le := Le)
      (fun p q gp gq => P.apart x p q gp.1 gq.1) (fun p gp => P.self x p gp.1) ge least).1
      ((three_both h).2 a) ((three_both g).2 b)
    exact ⟨w, hw.mono fun k => (three_both k).1⟩
  square x y z u i j n rx ry rz ru f g f' g' := by
    obtain ⟨d, gx, gy, gz, gu⟩ := P.square x y z u i j n rx ry rz ru f g f' g'
    have self := P.self x d gx
    exact ⟨full d, three_full gx self, three_full gy self, three_full gz self, three_full gu self⟩

/-- **Three copies keep the loops.** Let written proofs be as in `Proofs`. Then the machine with
three copies shows exactly the legal positions. Every solution can be played between any two
states that show its ends, with no extra visible move. Two plays with the same ends deform into
each other exactly when the solutions that they show do. -/
theorem three_copies [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    {Le : (D → Bool) → (D → Bool) → Prop} (P : Proofs R Good Le) :
    SameLoops Sum.inl R (Full fun x => Three (Good x) Le) := same_loops (three_tight P)

/-- Hidden moves join any two states that show the same position. -/
theorem hidden_joined {e : V → I} {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    (A : SameLoops e R S) {s t : I → Bool} (hs : S s) (ht : S t) (h : look e s = look e t) :
    ∃ a, Walk S s a t ∧ seen e s a = [] :=
  A.lift hs ht (by rw [h]; exact .stop (A.fit t ht))

/-- Every legal move can be played from every state that shows its start, after hidden moves. -/
theorem every_flip {e : V → I} {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    (A : SameLoops e R S) {s : I → Bool} {y : V → Bool} (hs : S s) (ry : R y)
    (m : OneMove (look e s) y) : ∃ a t, look e t = y ∧ Walk S s a t ∧ seen e s a = [y] := by
  obtain ⟨t, ht, et⟩ := A.fill y ry
  obtain ⟨a, w, k⟩ := A.lift hs ht (w := [y]) (by rw [et]; exact .move (A.fit s hs) m (.stop ry))
  exact ⟨a, t, et, w, k⟩

/-! ### Written faces of dimension at most two

The puzzle is given by rules `F` on `n` visible pieces and hidden pieces `W`, for instance by a
circuit with one hidden piece for each gate. A written proof names two settings. The settings
between them form a face. Two counters make sure that each of the two settings has at most one
piece up that the other has down. So the face has dimension at most two, and its corners are the
two settings, the setting `low` where both are up and the setting `high` where one is up. All four
corners are checked against the rules. -/

section Faces

open CompactMachine (Rule Meets Readable Clean)

variable {n : Nat} {W : Type} {F : List (Rule (Fin n ⊕ W))} {x y z u p q : Fin n → Bool}

/-- The pieces of one written proof. The two settings are `mid false` and `mid true`. The counters
with `twin = true` repeat the others. -/
inductive Sheet (n : Nat) (W : Type)
  | low (v : Fin n)
  | high (v : Fin n)
  | mid (side : Bool) (v : Fin n)
  | count (twin side : Bool) (j : Fin (n + 1))
  | work (corner : Fin 4) (w : W)

/-- The four corners. -/
def corner : Fin 4 → Fin n → Sheet n W
  | 0, v => .low v
  | 1, v => .mid false v
  | 2, v => .mid true v
  | 3, v => .high v

/-- What a correct proof `d` for the position `x` has to satisfy. -/
structure Checked (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Sheet n W → Bool) :
    Prop where
  above : ∀ v, d (.low v) = true → x v = true
  below : ∀ v, x v = true → d (.high v) = true
  under : ∀ b v, d (.low v) = true → d (.mid b v) = true
  both : ∀ v, d (.mid false v) = true → d (.mid true v) = true → d (.low v) = true
  over : ∀ b v, d (.mid b v) = true → d (.high v) = true
  either : ∀ v, d (.high v) = true → d (.mid false v) = true ∨ d (.mid true v) = true
  keeps : ∀ b (v : Fin n), d (.count false b v.castSucc) = true → d (.count false b v.succ) = true
  marks : ∀ b v, d (.mid b v) = true → d (.mid (!b) v) = true ∨
    d (.count false b v.succ) = true
  once : ∀ b v, d (.count false b v.castSucc) = true → d (.mid b v) = true →
    d (.mid (!b) v) = true
  counts : ∀ b j, d (.count false b j) = d (.count true b j)
  passes : ∀ k, Meets F (CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w))

/-- The face of `d` lies in the face of `d'`. -/
def Inside (d d' : Sheet n W → Bool) : Prop :=
  ∀ v, (d' (.low v) = true → d (.low v) = true) ∧ (d (.high v) = true → d' (.high v) = true)

/-- Once a counter is up it stays up. -/
theorem stays_up {d : Sheet n W → Bool} (ok : Checked F x d) {b : Bool} {i : Nat} (hi : i < n + 1)
    (up : d (.count false b ⟨i, hi⟩) = true) :
    ∀ k (hk : i + k < n + 1), d (.count false b ⟨i + k, hk⟩) = true
  | 0, _ => up
  | k + 1, hk => by
    have small : i + k < n := by omega
    exact ok.keeps b ⟨i + k, small⟩ (stays_up ok hi up k (by omega))

/-- Each of the two settings has at most one piece up that the other has down. -/
theorem one_mark {d : Sheet n W → Bool} (ok : Checked F x d) {b : Bool} {i j : Fin n}
    (hi : d (.mid b i) = true) (li : d (.mid (!b) i) = false)
    (hj : d (.mid b j) = true) (lj : d (.mid (!b) j) = false) : i = j := by
  have no : ∀ a c : Fin n, a.val < c.val → d (.mid b a) = true →
      d (.mid (!b) a) = false → d (.mid b c) = true →
      d (.mid (!b) c) = false → False := by
    intro a c ac ha la hc lc
    have up := (ok.marks b a ha).resolve_left (by rw [la]; simp)
    have far := stays_up ok (i := a.val + 1) (by omega) up (c.val - (a.val + 1)) (by omega)
    have e : (⟨a.val + 1 + (c.val - (a.val + 1)), by omega⟩ : Fin (n + 1)) = c.castSucc := by
      apply Fin.ext
      show a.val + 1 + (c.val - (a.val + 1)) = c.val
      omega
    rw [e] at far
    have := ok.once b c far hc
    rw [lc] at this
    exact Bool.noConfusion this
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (no i j h hi li hj lj).elim
  · exact h
  · exact (no j i h hj lj hi li).elim

/-- A position in a checked face is one of its corners, so it is legal. -/
theorem checked_accept {d : Sheet n W → Bool} (ok : Checked F x d) : Readable F x := by
  have side : ∀ b, (∀ v, d (.mid b v) = true → d (.mid (!b) v) = false → x v = true) ∨
      (∀ v, d (.mid b v) = true → d (.mid (!b) v) = false → x v = false) := by
    intro b
    by_cases h : ∃ v, d (.mid b v) = true ∧ d (.mid (!b) v) = false ∧ x v = true
    · obtain ⟨v, h1, h2, h3⟩ := h
      exact Or.inl fun u k1 k2 => by rw [one_mark ok k1 k2 h1 h2]; exact h3
    · refine Or.inr fun u k1 k2 => ?_
      cases e : x u with
      | false => rfl
      | true => exact absurd ⟨u, k1, k2, e⟩ h
  have is : ∀ k, (∀ v, d (corner k v) = x v) → Readable F x := by
    intro k e
    have := ok.passes k
    rw [show (fun v => d (corner k v)) = x from funext e] at this
    exact ⟨_, this⟩
  rcases side false with h | h <;> rcases side true with h' | h'
  · refine is 3 fun v => ?_
    have h : d (.mid false v) = true → d (.mid true v) = false → x v = true := h v
    have h' : d (.mid true v) = true → d (.mid false v) = false → x v = true := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.high v) = x v
    revert h h' a b c e
    cases d (.mid false v) <;> cases d (.mid true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 1 fun v => ?_
    have h : d (.mid false v) = true → d (.mid true v) = false → x v = true := h v
    have h' : d (.mid true v) = true → d (.mid false v) = false → x v = false := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.mid false v) = x v
    revert h h' a b c e
    cases d (.mid false v) <;> cases d (.mid true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 2 fun v => ?_
    have h : d (.mid false v) = true → d (.mid true v) = false → x v = false := h v
    have h' : d (.mid true v) = true → d (.mid false v) = false → x v = true := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.mid true v) = x v
    revert h h' a b c e
    cases d (.mid false v) <;> cases d (.mid true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 0 fun v => ?_
    have h : d (.mid false v) = true → d (.mid true v) = false → x v = false := h v
    have h' : d (.mid true v) = true → d (.mid false v) = false → x v = false := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.low v) = x v
    revert h h' a b c e
    cases d (.mid false v) <;> cases d (.mid true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp

/-- The four corners of the face between `p` and `q`. -/
def four (p q : Fin n → Bool) : Fin 4 → Fin n → Bool
  | 0, v => p v && q v
  | 1, v => p v
  | 2, v => q v
  | 3, v => p v || q v

/-- The setting `p` for `side = false` and the setting `q` for `side = true`. -/
def pair (p q : Fin n → Bool) : Bool → Fin n → Bool
  | false => p
  | true => q

open Classical in
/-- The face between `p` and `q` can be written down, when its corners are legal and each of the
two settings has at most one piece up that the other has down. -/
theorem write_face (one : ∀ b u v, pair p q b u = true → pair p q (!b) u = false →
      pair p q b v = true → pair p q (!b) v = false → u = v)
    (legal : ∀ k, Readable F (four p q k)) : ∃ d : Sheet n W → Bool,
      (∀ v, d (.low v) = (p v && q v)) ∧ (∀ v, d (.high v) = (p v || q v)) ∧
      ∀ x : Fin n → Bool, (∀ v, p v = true → q v = true → x v = true) →
        (∀ v, x v = true → p v = true ∨ q v = true) → Checked F x d := by
  let w : Fin 4 → W → Bool := fun k => (legal k).choose
  have hw : ∀ k, Meets F (CompactMachine.join (four p q k) (w k)) := fun k => (legal k).choose_spec
  let d : Sheet n W → Bool := fun i => match i with
    | .low v => p v && q v
    | .high v => p v || q v
    | .mid b v => pair p q b v
    | .count _ b j => decide (∃ v : Fin n, v.val < j.val ∧ pair p q b v = true ∧
        pair p q (!b) v = false)
    | .work k i => w k i
  refine ⟨d, fun _ => rfl, fun _ => rfl, fun x h1 h2 => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro v h
    have h : (p v && q v) = true := h
    rw [Bool.and_eq_true] at h
    exact h1 v h.1 h.2
  · intro v h
    show (p v || q v) = true
    rw [Bool.or_eq_true]
    exact h2 v h
  · intro b v h
    have h : (p v && q v) = true := h
    rw [Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro v h h'
    show (p v && q v) = true
    rw [Bool.and_eq_true]
    exact ⟨h, h'⟩
  · intro b v h
    show (p v || q v) = true
    rw [Bool.or_eq_true]
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · intro v h
    have h : (p v || q v) = true := h
    rw [Bool.or_eq_true] at h
    exact h
  · intro b v h
    obtain ⟨u, l, k⟩ := of_decide_eq_true h
    have l : u.val < v.val := l
    exact decide_eq_true ⟨u, show u.val < v.val + 1 by omega, k⟩
  · intro b v h
    cases e : pair p q (!b) v with
    | true => exact Or.inl e
    | false => exact Or.inr (decide_eq_true ⟨v, show v.val < v.val + 1 by omega, h, e⟩)
  · intro b v h h'
    obtain ⟨u, l, k1, k2⟩ := of_decide_eq_true h
    have l : u.val < v.val := l
    cases e : pair p q (!b) v with
    | true => exact e
    | false =>
      have := one b u v k1 k2 h' e
      rw [this] at l
      exact absurd l (Nat.lt_irrefl _)
  · intro k
    have : (fun v => d (corner k v)) = four p q k := by
      funext v
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    rw [this]
    exact hw k

/-- No two hidden settings that pass the rules at one position differ in just one piece. This is
so for a circuit, because its gates have only one right value. -/
def Firm (F : List (Rule (Fin n ⊕ W))) : Prop :=
  ∀ x w w', Meets F (CompactMachine.join x w) → Meets F (CompactMachine.join x w') → ¬ OneMove w w'

/-- Two correct proofs for one position never differ in just one piece. -/
theorem checked_apart (firm : Firm F) {a b : Sheet n W → Bool} (ha : Checked F x a)
    (hb : Checked F x b) : ¬ OneMove a b := by
  intro ⟨i, ne, o⟩
  have mids : (∀ c v, i ≠ .mid c v) → ∀ c v, b (.mid c v) = a (.mid c v) :=
    fun h c v => o _ fun e => h c v e.symm
  cases i with
  | low v =>
    have m := mids (by simp)
    apply ne
    have a1 := ha.under false v
    have a2 := ha.under true v
    have a3 := ha.both v
    have b1 := hb.under false v
    have b2 := hb.under true v
    have b3 := hb.both v
    rw [m] at b1 b2 b3
    rw [m] at b3
    revert a1 a2 a3 b1 b2 b3
    cases a (.low v) <;> cases b (.low v) <;> cases a (.mid false v) <;>
      cases a (.mid true v) <;> simp
  | high v =>
    have m := mids (by simp)
    apply ne
    have a1 := ha.over false v
    have a2 := ha.over true v
    have a3 := ha.either v
    have b1 := hb.over false v
    have b2 := hb.over true v
    have b3 := hb.either v
    rw [m] at b1 b2 b3
    rw [m] at b3
    revert a1 a2 a3 b1 b2 b3
    cases a (.high v) <;> cases b (.high v) <;> cases a (.mid false v) <;>
      cases a (.mid true v) <;> simp
  | mid c v =>
    apply ne
    have l : b (.low v) = a (.low v) := o _ (by simp)
    have h : b (.high v) = a (.high v) := o _ (by simp)
    have m : b (.mid (!c) v) = a (.mid (!c) v) := o _ (by cases c <;> simp)
    have a1 := ha.under c v
    have a2 := ha.over c v
    have b1 := hb.under c v
    have b2 := hb.over c v
    have a3 : a (.mid c v) = true → a (.mid (!c) v) = true → a (.low v) = true := by
      cases c
      · exact ha.both v
      · exact fun h h' => ha.both v h' h
    have b3 : b (.mid c v) = true → b (.mid (!c) v) = true → b (.low v) = true := by
      cases c
      · exact hb.both v
      · exact fun h h' => hb.both v h' h
    have a4 : a (.high v) = true → a (.mid c v) = true ∨ a (.mid (!c) v) = true := by
      cases c
      · exact ha.either v
      · exact fun h => (ha.either v h).symm
    have b4 : b (.high v) = true → b (.mid c v) = true ∨ b (.mid (!c) v) = true := by
      cases c
      · exact hb.either v
      · exact fun h => (hb.either v h).symm
    rw [l] at b1 b3
    rw [h] at b2 b4
    rw [m] at b3 b4
    revert a1 a2 a3 a4 b1 b2 b3 b4
    cases a (.mid c v) <;> cases b (.mid c v) <;> cases a (.mid (!c) v) <;> cases a (.low v) <;>
      cases a (.high v) <;> simp
  | count t c j =>
    have h := o (.count (!t) c j) (by cases t <;> simp)
    have ea := ha.counts c j
    have eb := hb.counts c j
    cases t
    · exact ne (eb.trans (h.trans ea.symm))
    · exact ne (eb.symm.trans (h.trans ea))
  | work k w =>
    have same : (fun v => b (corner k v)) = fun v => a (corner k v) := by
      funext v
      match k with
      | 0 => exact o _ (by simp [corner])
      | 1 => exact o _ (by simp [corner])
      | 2 => exact o _ (by simp [corner])
      | 3 => exact o _ (by simp [corner])
    have pb := hb.passes k
    rw [same] at pb
    exact firm _ _ _ (ha.passes k) pb ⟨w, ne, fun w' n' => o _ (by simp [n'])⟩

theorem not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

/-- The face of a single position. -/
theorem point_face (rx : Readable F x) : ∃ d : Sheet n W → Bool, (∀ v, d (.low v) = (x v && x v)) ∧
    (∀ v, d (.high v) = (x v || x v)) ∧ Checked F x d := by
  obtain ⟨d, lo, hi, good⟩ := write_face (F := F) (p := x) (q := x)
    (by intro b u v h1 h2; cases b <;> exact absurd (h1.symm.trans h2) (by simp))
    (by
      intro k
      have : four x x k = x := by
        funext v
        match k with
        | 0 => exact Bool.and_self _
        | 1 => rfl
        | 2 => rfl
        | 3 => exact Bool.or_self _
      rw [this]; exact rx)
  exact ⟨d, lo, hi, good x (fun _ h _ => h) (fun _ h => Or.inl h)⟩

/-- The face of a legal move. -/
theorem edge_face (rx : Readable F x) (ry : Readable F y) (m : OneMove x y) :
    ∃ d : Sheet n W → Bool, (∀ v, d (.low v) = (x v && y v)) ∧
      (∀ v, d (.high v) = (x v || y v)) ∧ Checked F x d ∧ Checked F y d := by
  obtain ⟨i, _, o⟩ := m
  have only : ∀ b u, pair x y b u = true → pair x y (!b) u = false → u = i := by
    intro b u h1 h2
    refine Classical.byContradiction fun n => ?_
    have e := o u n
    cases b
    · have h1 : x u = true := h1
      have h2 : y u = false := h2
      rw [e, h1] at h2; exact Bool.noConfusion h2
    · have h1 : y u = true := h1
      have h2 : x u = false := h2
      rw [e, h2] at h1; exact Bool.noConfusion h1
  obtain ⟨d, lo, hi, good⟩ := write_face (F := F) (p := x) (q := y)
    (fun b u v h1 h2 h3 h4 => (only b u h1 h2).trans (only b v h3 h4).symm)
    (by
      intro k
      match k with
      | 1 => exact rx
      | 2 => exact ry
      | 0 =>
        cases xi : x i with
        | true =>
          have : four x y 0 = y := funext fun v => by
            show (x v && y v) = y v
            by_cases e : v = i
            · rw [e, xi, Bool.true_and]
            · rw [o v e, Bool.and_self]
          rw [this]; exact ry
        | false =>
          have : four x y 0 = x := funext fun v => by
            show (x v && y v) = x v
            by_cases e : v = i
            · rw [e, xi, Bool.false_and]
            · rw [o v e, Bool.and_self]
          rw [this]; exact rx
      | 3 =>
        cases xi : x i with
        | true =>
          have : four x y 3 = x := funext fun v => by
            show (x v || y v) = x v
            by_cases e : v = i
            · rw [e, xi, Bool.true_or]
            · rw [o v e, Bool.or_self]
          rw [this]; exact rx
        | false =>
          have : four x y 3 = y := funext fun v => by
            show (x v || y v) = y v
            by_cases e : v = i
            · rw [e, xi, Bool.false_or]
            · rw [o v e, Bool.or_self]
          rw [this]; exact ry)
  exact ⟨d, lo, hi, good x (fun _ h _ => h) (fun _ h => Or.inl h),
    good y (fun _ _ h => h) (fun _ h => Or.inr h)⟩

/-- Written faces are proofs in the sense of `Proofs`. -/
theorem faces_proofs (firm : Firm F) : Proofs (Readable F) (Checked F) Inside where
  accept _ _ ok := checked_accept ok
  apart _ _ _ ha hb := checked_apart firm ha hb
  self _ _ _ := fun _ => ⟨id, id⟩
  point x rx := by
    obtain ⟨d, lo, hi, good⟩ := point_face rx
    refine ⟨d, good, fun d' ok v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [lo, ok.above v h]; rfl
    · rw [hi, Bool.or_self] at h
      exact ok.below v h
  edge x y rx ry m := by
    obtain ⟨d, lo, hi, gx, gy⟩ := edge_face rx ry m
    refine ⟨d, ⟨gx, gy⟩, fun d' ok v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [lo, ok.1.above v h, ok.2.above v h]; rfl
    · rw [hi, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ok.1.below v h
      · exact ok.2.below v h
  square x y z u i j ij rx ry rz ru f g f' _ := by
    have ji : j ≠ i := fun e => ij e.symm
    have yi := not_of_ne f.1
    have yj := f.2 j ji
    have yv := f.2
    have uj := not_of_ne f'.1
    have ui := f'.2 i ij
    have uv := f'.2
    have zi : z i = !x i := (g.2 i ij).trans yi
    have zj : z j = !x j := by rw [not_of_ne g.1, yj]
    have zv : ∀ v, v ≠ i → v ≠ j → z v = x v := fun v h1 h2 => (g.2 v h2).trans (f.2 v h1)
    have cases3 : ∀ {P : Fin n → Prop}, P i → P j → (∀ v, v ≠ i → v ≠ j → P v) → ∀ v, P v := by
      intro P pi pj pv v
      by_cases e : v = i
      · rw [e]; exact pi
      · by_cases e' : v = j
        · rw [e']; exact pj
        · exact pv v e e'
    -- It is enough to name the two middle corners.
    have done : ∀ p q : Fin n → Bool, Readable F p → Readable F q →
        (Readable F fun v => p v && q v) → (Readable F fun v => p v || q v) →
        p i = (!q i) → p j = (!q j) → p i = (!p j) → (∀ v, v ≠ i → v ≠ j → p v = x v) →
        (∀ v, v ≠ i → v ≠ j → q v = x v) →
        ∃ d, Checked F x d ∧ Checked F y d ∧ Checked F z d ∧ Checked F u d := by
      intro p q rp rq rl rh ei ej ep pv qv
      obtain ⟨d, _, _, good⟩ := write_face (F := F) (p := p) (q := q)
        (by
          have only : ∀ b v, pair p q b v = true → pair p q (!b) v = false →
              (v = i ∧ p i = !b) ∨ (v = j ∧ p i = b) := by
            intro b
            refine cases3 ?_ ?_ ?_
            · intro h1 h2
              refine Or.inl ⟨rfl, ?_⟩
              cases b
              · exact h1
              · exact h2
            · intro h1 h2
              refine Or.inr ⟨rfl, ?_⟩
              rw [ep]
              cases b
              · have h1 : p j = true := h1
                rw [h1]; rfl
              · have h2 : p j = false := h2
                rw [h2]; rfl
            · intro v n1 n2 h1 h2
              have a := pv v n1 n2
              have b' := qv v n1 n2
              cases b
              · have h1 : p v = true := h1
                have h2 : q v = false := h2
                rw [h1] at a; rw [h2, ← a] at b'; exact Bool.noConfusion b'
              · have h1 : q v = true := h1
                have h2 : p v = false := h2
                rw [h2] at a; rw [h1, ← a] at b'; exact Bool.noConfusion b'
          intro b v w h1 h2 h3 h4
          rcases only b v h1 h2 with ⟨e, k⟩ | ⟨e, k⟩ <;>
            rcases only b w h3 h4 with ⟨e', k'⟩ | ⟨e', k'⟩
          · exact e.trans e'.symm
          · rw [k] at k'; cases b <;> exact Bool.noConfusion k'
          · rw [k] at k'; cases b <;> exact Bool.noConfusion k'
          · exact e.trans e'.symm)
        (by
          intro k
          match k with
          | 0 => exact rl
          | 1 => exact rp
          | 2 => exact rq
          | 3 => exact rh)
      have fits : ∀ t : Fin n → Bool, (∀ v, v ≠ i → v ≠ j → t v = x v) → Checked F t d := by
        intro t tv
        refine good t (cases3 ?_ ?_ ?_) (cases3 ?_ ?_ ?_)
        · intro h1 h2; rw [ei, h2] at h1; exact Bool.noConfusion h1
        · intro h1 h2; rw [ej, h2] at h1; exact Bool.noConfusion h1
        · intro v n1 n2 h1 _; rw [tv v n1 n2, ← pv v n1 n2]; exact h1
        · intro _; rw [ei]; cases q i <;> simp
        · intro _; rw [ej]; cases q j <;> simp
        · intro v n1 n2 h; rw [pv v n1 n2, ← tv v n1 n2]; exact Or.inl h
      exact ⟨d, fits x fun _ _ _ => rfl, fits y fun v n1 _ => yv v n1, fits z zv,
        fits u fun v _ n2 => uv v n2⟩
    have swap : ∀ {a b : Fin n → Bool}, (∀ v, a v = b v) → Readable F b → Readable F a :=
      fun h r => by rw [funext h]; exact r
    cases xi : x i <;> cases xj : x j
    · refine done y u ry ru (swap ?_ rx) (swap ?_ rz) ?_ ?_ ?_ (fun v n1 _ => yv v n1)
        fun v _ n2 => uv v n2
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, xi]
        · simp [yj, uj, xj]
        · simp [yv v n1, uv v n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, zi, xi]
        · simp [yj, uj, zj, xj]
        · simp [yv v n1, uv v n2, zv v n1 n2]
      · simp [yi, ui]
      · simp [yj, uj]
      · simp [yi, yj, xi, xj]
    · refine done x z rx rz (swap ?_ ru) (swap ?_ ry) ?_ ?_ ?_ (fun _ _ _ => rfl) zv
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, ui, xi]
        · simp [zj, uj, xj]
        · simp [zv v n1 n2, uv v n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, yi, xi]
        · simp [zj, yj, xj]
        · simp [zv v n1 n2, yv v n1]
      · simp [zi]
      · simp [zj]
      · simp [xi, xj]
    · refine done x z rx rz (swap ?_ ry) (swap ?_ ru) ?_ ?_ ?_ (fun _ _ _ => rfl) zv
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, yi, xi]
        · simp [zj, yj, xj]
        · simp [zv v n1 n2, yv v n1]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, ui, xi]
        · simp [zj, uj, xj]
        · simp [zv v n1 n2, uv v n2]
      · simp [zi]
      · simp [zj]
      · simp [xi, xj]
    · refine done y u ry ru (swap ?_ rz) (swap ?_ rx) ?_ ?_ ?_ (fun v n1 _ => yv v n1)
        fun v _ n2 => uv v n2
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, zi, xi]
        · simp [yj, uj, zj, xj]
        · simp [yv v n1, uv v n2, zv v n1 n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, xi]
        · simp [yj, uj, xj]
        · simp [yv v n1, uv v n2]
      · simp [yi, ui]
      · simp [yj, uj]
      · simp [yi, yj, xi, xj]

end Faces

/-! ### Counting pieces and rules -/

/-- The number of pieces in the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance {A B : Type} [Listed A] [Listed B] : Listed (A ⊕ B) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, fun a => by
    cases a <;> simp [Listed.complete]⟩

theorem size_sum {A B : Type} [Listed A] [Listed B] : size (A ⊕ B) = size A + size B := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (A ⊕ B)).length = _
  simp [size]

theorem length_bind {α β : Type} {f : α → List β} {m : Nat} (h : ∀ a, (f a).length = m) :
    ∀ l : List α, (l.bind f).length = m * l.length
  | [] => rfl
  | a :: l => by
    rw [List.bind_cons, List.length_append, h, length_bind h l, List.length_cons, Nat.mul_succ]
    omega

theorem count_bind {α β : Type} {f : α → List β} {t : β → Bool} {m : Nat}
    (h : ∀ a, (f a).countP t = m) : ∀ l : List α, (l.bind f).countP t = m * l.length
  | [] => rfl
  | a :: l => by
    rw [List.bind_cons, List.countP_append, h, count_bind h l, List.length_cons, Nat.mul_succ]
    omega

theorem size_times {A B : Type} [Listed A] [Listed B] : size (A × B) = size B * size A := by
  show ((Listed.all : List A).bind fun j => (Listed.all : List B).map fun k => (j, k)).length = _
  exact length_bind (fun a => by rw [List.length_map]; rfl) _

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

theorem size_bool : size Bool = 2 := rfl

/-! ### Cutting only the long rules -/

section Cut

open CompactMachine (Rule Meets Clean rename)

variable {G F : List (Rule I)} {s : I → Bool}

theorem meets_cons {c : Rule I} : Meets (c :: G) s ↔ CompactMachine.Holds c s ∧ Meets G s :=
  List.forall_mem_cons

theorem meets_nil : Meets ([] : List (Rule I)) s ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => absurd h (List.not_mem_nil _)⟩

theorem meets_all {α : Type} [Listed α] {f : α → List (Rule I)} :
    Meets ((Listed.all : List α).bind f) s ↔ ∀ a, Meets (f a) s :=
  ⟨fun h a c hc => h c (List.mem_bind.2 ⟨a, Listed.complete a, hc⟩), fun h c hc =>
    let ⟨a, _, k⟩ := List.mem_bind.1 hc
    h a c k⟩

/-- Hidden pieces that keep the loops still do so when the visible pieces obey further rules. -/
theorem also {H : Type} {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (T : Tight R L) (P : (V → Bool) → Prop) :
    Tight (fun x => P x ∧ R x) fun x h => P x ∧ L x h where
  fit x h a := ⟨a.1, T.fit x h a.2⟩
  fill x r := let ⟨h, k⟩ := T.fill x r.2; ⟨h, r.1, k⟩
  joined x h g a b := let ⟨w, k⟩ := T.joined x h g a.2 b.2; ⟨w, k.mono fun _ l => ⟨a.1, l⟩⟩
  flat x h g a b k l := by
    have up : ∀ {h a b}, P x → Deform (L x) h a b → Deform (fun h => P x ∧ L x h) h a b := by
      intro h a b px d
      induction d with
      | refl _ _ => exact .refl _ _
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | cons o m _ ih => exact .cons ⟨px, o⟩ m ih
      | back _ o m => exact .back _ ⟨px, o⟩ m
      | square _ n o1 o2 o3 f g f' g' =>
        exact .square _ n ⟨px, o1⟩ ⟨px, o2⟩ ⟨px, o3⟩ f g f' g'
    exact up k.first.1 (T.flat x h g a b (k.mono fun _ o => o.2) (l.mono fun _ o => o.2))
  edge x y rx ry m := let ⟨h, a, b⟩ := T.edge x y rx.2 ry.2 m; ⟨h, ⟨rx.1, a⟩, ry.1, b⟩
  edge_joined x y h g m a b :=
    let ⟨w, k⟩ := T.edge_joined x y h g m ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩
    ⟨w, k.mono fun _ l => ⟨⟨a.1.1, l.1⟩, a.2.1, l.2⟩⟩
  square x y z u i j n rx ry rz ru f g f' g' :=
    let ⟨h, a, b, c, d⟩ := T.square x y z u i j n rx.2 ry.2 rz.2 ru.2 f g f' g'
    ⟨h, ⟨rx.1, a⟩, ⟨ry.1, b⟩, ⟨rz.1, c⟩, ru.1, d⟩

/-- The rule names more than three pieces. -/
def long (c : Rule I) : Bool := decide (3 < c.length)

/-- One new piece for each long rule. -/
abbrev Long (G : List (Rule I)) := {c : Rule I // c ∈ G.filter long}

instance (G : List (Rule I)) : Listed (Long G) := ⟨(G.filter long).attach, List.mem_attach _⟩

/-- The two halves of a long rule. -/
def half (G : List (Rule I)) (c : Long G) (k : Fin 2) : List (I × Bool) :=
  if k = 0 then c.1.take 2 else c.1.drop 2

/-- The first two choices, or the new piece is up. -/
def front (G : List (Rule I)) (c : Long G) : Rule (I ⊕ Long G × Fin 1) :=
  (.inr (c, 0), true) :: rename .inl (half G c 0)

/-- The other choices, or the new piece is down. -/
def back (G : List (Rule I)) (c : Long G) : Rule (I ⊕ Long G × Fin 1) :=
  (.inr (c, 0), false) :: rename .inl (half G c 1)

/-- Cut every long rule into two rules. Short rules stay. -/
def cut (G : List (Rule I)) : List (Rule (I ⊕ Long G × Fin 1)) :=
  (G.filter fun c => !long c).map (rename .inl) ++
    ((Listed.all : List (Long G)).map (front G) ++ (Listed.all : List (Long G)).map (back G))

theorem cut_width (small : ∀ c, c ∈ G → c.length ≤ 4) : ∀ c, c ∈ cut G → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 ha).2
    rw [← e]
    simp only [long, Bool.not_eq_true', decide_eq_false_iff_not] at this
    simp only [rename, List.length_map]
    omega
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨a, _, e⟩ := List.mem_map.1 h
      rw [← e]
      simp only [front, half, rename, if_true, List.length_cons, List.length_map, List.length_take]
      omega
    · obtain ⟨a, _, e⟩ := List.mem_map.1 h
      have := small a.1 (List.mem_filter.1 a.2).1
      rw [← e]
      simp only [back, half, rename, if_neg (show ¬ (1 : Fin 2) = 0 by decide), List.length_cons,
        List.length_map, List.length_drop]
      omega

theorem size_long (G : List (Rule I)) : size (Long G × Fin 1) = G.countP long := by
  rw [size_times, size_fin, Nat.one_mul, List.countP_eq_length_filter]
  show (G.filter long).attach.length = _
  rw [List.length_attach]

theorem cut_length (G : List (Rule I)) : (cut G).length = G.length + G.countP long := by
  have e : (Listed.all : List (Long G)).length = G.countP long := by
    show (G.filter long).attach.length = _
    rw [List.length_attach, List.countP_eq_length_filter]
  have s : G.length = G.countP long + (G.filter fun c => !long c).length := by
    rw [← List.countP_eq_length_filter, List.length_eq_countP_add_countP long]
    congr 1
    exact List.countP_congr fun c _ => by simp
  simp only [cut, List.length_append, List.length_map, e]
  omega

/-- **Cutting long rules keeps the loops.** -/
theorem cut_keeps (sharp : ∀ c, c ∈ G → 3 < c.length → CompactMachine.Sharp c) :
    SameLoops Sum.inl (Meets G) (Meets (cut G)) := by
  have S : LoopsKept.Sharp (half G) := by
    intro c v k k' h h'
    have inside : ∀ {b : Bool} {k : Fin 2}, (v, b) ∈ half G c k → (v, b) ∈ c.1 := by
      intro b k h
      unfold half at h
      split at h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    have m := List.mem_filter.1 c.2
    exact sharp c.1 m.1 (of_decide_eq_true m.2) v (inside h) (inside h')
  have T := also (chain_pointer.tight S) (Meets (G.filter fun c => !long c))
  have e1 : (fun x => Meets (G.filter fun c => !long c) x ∧ Written (half G) x) = Meets G := by
    funext x
    have two : ∀ c : Long G,
        (∃ k, LoopsKept.Holds (half G) x c k) ↔ CompactMachine.Holds c.1 x := by
      intro c
      rw [CompactMachine.cut]
      constructor
      · intro ⟨k, l, hl, e⟩
        unfold half at hl
        split at hl
        · exact Or.inl ⟨l, hl, e⟩
        · exact Or.inr ⟨l, hl, e⟩
      · intro h
        rcases h with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    apply propext
    constructor
    · intro ⟨a, b⟩ c hc
      cases l : long c with
      | true => exact (two ⟨c, List.mem_filter.2 ⟨hc, l⟩⟩).1 (b _)
      | false => exact a c (List.mem_filter.2 ⟨hc, by rw [l]; rfl⟩)
    · intro h
      exact ⟨fun c hc => h c (List.mem_filter.1 hc).1,
        fun c => (two c).2 (h c.1 (List.mem_filter.1 c.2).1)⟩
  have e2 : (Full fun x z => Meets (G.filter fun c => !long c) x ∧
      Chain (LoopsKept.Holds (half G) x) z) = Meets (cut G) := by
    funext t
    apply propext
    unfold cut
    rw [CompactMachine.meets_append, CompactMachine.meets_append, CompactMachine.meets_rename,
      CompactMachine.meets_map, CompactMachine.meets_map]
    have f1 : ∀ c : Long G, CompactMachine.Holds (front G c) t ↔
        (t (.inr (c, 0)) = true ∨ LoopsKept.Holds (half G) (look .inl t) c 0) := by
      intro c
      unfold front
      rw [CompactMachine.holds_cons, CompactMachine.holds_rename]
      exact Iff.rfl
    have f2 : ∀ c : Long G, CompactMachine.Holds (back G c) t ↔
        (t (.inr (c, 0)) = false ∨ LoopsKept.Holds (half G) (look .inl t) c 1) := by
      intro c
      unfold back
      rw [CompactMachine.holds_cons, CompactMachine.holds_rename]
      exact Iff.rfl
    constructor
    · intro ⟨a, b⟩
      refine ⟨a, fun c _ => (f1 c).2 ?_, fun c _ => (f2 c).2 ?_⟩
      · rcases b c 0 rfl with h | h
        · exact Or.inr h
        · exact Or.inl h
      · cases e : t (.inr (c, 0)) with
        | false => exact Or.inl rfl
        | true =>
          rcases b c 1 e with h | h
          · exact Or.inr h
          · exact Bool.noConfusion h
    · intro ⟨a, b, d⟩
      refine ⟨a, fun c k => ?_⟩
      match k with
      | 0 => exact fun _ => ((f1 c).1 (b c (Listed.complete c))).symm
      | 1 =>
        intro h
        have h : t (.inr (c, 0)) = true := h
        rcases (f2 c).1 (d c (Listed.complete c)) with e | e
        · rw [h] at e; exact Bool.noConfusion e
        · exact Or.inl e
  exact e1 ▸ e2 ▸ same_loops T

end Cut

/-! ### The machine as a list of short rules -/

section Machine

open CompactMachine (Rule Meets Readable Clean rename)

variable {n : Nat} {W : Type} {F : List (Rule (Fin n ⊕ W))}

instance [Listed W] : Listed (Sheet n W) where
  all := (Listed.all.map .low ++ Listed.all.map .high) ++
    (((Listed.all : List (Bool × Fin n)).map fun i => .mid i.1 i.2) ++
    (((Listed.all : List (Bool × Bool × Fin (n + 1))).map fun i => .count i.1 i.2.1 i.2.2) ++
      (Listed.all : List (Fin 4 × W)).map fun i => .work i.1 i.2))
  complete i := by
    simp only [List.mem_append, List.mem_map]
    cases i with
    | low v => exact .inl (.inl ⟨v, Listed.complete v, rfl⟩)
    | high v => exact .inl (.inr ⟨v, Listed.complete v, rfl⟩)
    | mid b v => exact .inr (.inl ⟨(b, v), Listed.complete _, rfl⟩)
    | count t b j => exact .inr (.inr (.inl ⟨(t, b, j), Listed.complete _, rfl⟩))
    | work k w => exact .inr (.inr (.inr ⟨(k, w), Listed.complete _, rfl⟩))

theorem size_sheet [Listed W] : size (Sheet n W) = 8 * n + 4 + 4 * size W := by
  have b := @size_times Bool (Fin n) _ _
  have c := @size_times Bool (Bool × Fin (n + 1)) _ _
  have d := @size_times Bool (Fin (n + 1)) _ _
  have e := @size_times (Fin 4) W _ _
  rw [size_bool] at b c d
  rw [size_fin] at b d e
  have f : size (Sheet n W) = (size (Fin n) + size (Fin n)) + (size (Bool × Fin n) +
      (size (Bool × Bool × Fin (n + 1)) + size (Fin 4 × W))) := by
    show (List.length _) = _
    simp only [Listed.all, List.length_append, List.length_map, size]
  rw [f, b, c, d, e, size_fin]
  omega

theorem size_hid [Listed W] : size (Hid (Sheet n W)) = 24 * n + 12 * size W + 15 := by
  have a := @size_times (Fin 3) (Sheet n W) _ _
  rw [size_fin] at a
  rw [size_sum, size_fin, a, size_sheet]
  omega

/-- A visible piece. -/
def see (v : Fin n) : Fin n ⊕ Sheet n W := .inl v

/-- Read a corner in place of the visible position. -/
def aim (k : Fin 4) : Fin n ⊕ W → Fin n ⊕ Sheet n W
  | .inl v => .inr (corner k v)
  | .inr w => .inr (.work k w)

/-- Eight rules for each visible piece that name two pieces each. -/
def easy (v : Fin n) : List (Rule (Fin n ⊕ Sheet n W)) :=
  [[(.inr (.low v), false), (see v, true)], [(see v, false), (.inr (.high v), true)]] ++
    (Listed.all : List Bool).bind fun b =>
      [[(.inr (.low v), false), (.inr (.mid b v), true)],
       [(.inr (.mid b v), false), (.inr (.high v), true)],
       [(.inr (.count false b v.castSucc), false), (.inr (.count false b v.succ), true)]]

/-- The repeated counters agree. -/
def agree (j : Fin (n + 1)) : List (Rule (Fin n ⊕ Sheet n W)) :=
  (Listed.all : List Bool).bind fun b =>
    [[(.inr (.count false b j), false), (.inr (.count true b j), true)],
     [(.inr (.count false b j), true), (.inr (.count true b j), false)]]

/-- Six rules for each visible piece that name three pieces each. -/
def hard (v : Fin n) : List (Rule (Fin n ⊕ Sheet n W)) :=
  [[(.inr (.mid false v), false), (.inr (.mid true v), false), (.inr (.low v), true)],
   [(.inr (.high v), false), (.inr (.mid false v), true), (.inr (.mid true v), true)]] ++
    (Listed.all : List Bool).bind fun b =>
      [[(.inr (.mid b v), false), (.inr (.mid (!b) v), true),
        (.inr (.count false b v.succ), true)],
       [(.inr (.count false b v.castSucc), false), (.inr (.mid b v), false),
        (.inr (.mid (!b) v), true)]]

/-- All rules for one written proof. -/
def sheetRules (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Sheet n W)) :=
  (Listed.all : List (Fin n)).bind easy ++ ((Listed.all : List (Fin (n + 1))).bind agree ++
    ((Listed.all : List (Fin n)).bind hard ++
      (Listed.all : List (Fin 4)).bind fun k => F.map (rename (aim k))))

theorem or_two {a b : Bool} : (a = false ∨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

theorem or_same {a b : Bool} : ((a = false ∨ b = true) ∧ (a = true ∨ b = false)) ↔ a = b := by
  cases a <;> cases b <;> simp

theorem or_and {a b c : Bool} :
    (a = false ∨ b = false ∨ c = true) ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> simp

theorem or_or {a b c : Bool} :
    (a = false ∨ b = true ∨ c = true) ↔ (a = true → b = true ∨ c = true) := by
  cases a <;> cases b <;> cases c <;> simp

/-- The rules for one written proof say what they should. -/
theorem sheet_iff (x : Fin n → Bool) (d : Sheet n W → Bool) :
    Meets (sheetRules F) (join x d) ↔ Checked F x d := by
  have e1 : ∀ v, Meets (easy (W := W) v) (join x d) ↔
      ((d (.low v) = true → x v = true) ∧ (x v = true → d (.high v) = true)) ∧
      ∀ b, (d (.low v) = true → d (.mid b v) = true) ∧
        (d (.mid b v) = true → d (.high v) = true) ∧
        (d (.count false b v.castSucc) = true → d (.count false b v.succ) = true) := by
    intro v
    unfold easy
    rw [CompactMachine.meets_append, meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    refine and_congr (and_congr or_two or_two) (forall_congr' fun b => ?_)
    exact and_congr or_two (and_congr or_two or_two)
  have e2 : ∀ j, Meets (agree (W := W) (n := n) j) (join x d) ↔
      ∀ b, d (.count false b j) = d (.count true b j) := by
    intro j
    unfold agree
    rw [meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    exact forall_congr' fun b => or_same
  have e3 : ∀ v, Meets (hard (W := W) v) (join x d) ↔
      ((d (.mid false v) = true → d (.mid true v) = true → d (.low v) = true) ∧
        (d (.high v) = true → d (.mid false v) = true ∨ d (.mid true v) = true)) ∧
      ∀ b, (d (.mid b v) = true → d (.mid (!b) v) = true ∨
          d (.count false b v.succ) = true) ∧
        (d (.count false b v.castSucc) = true → d (.mid b v) = true →
          d (.mid (!b) v) = true) := by
    intro v
    unfold hard
    rw [CompactMachine.meets_append, meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    exact and_congr (and_congr or_and or_or) (forall_congr' fun b => and_congr or_or or_and)
  have e4 : ∀ k, Meets (F.map (rename (aim k))) (join x d) ↔
      Meets F (CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w)) := by
    intro k
    rw [CompactMachine.meets_rename]
    have : (fun i => join x d (aim k i)) =
        CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w) := by
      funext i
      cases i <;> rfl
    rw [this]
  unfold sheetRules
  rw [CompactMachine.meets_append, CompactMachine.meets_append, CompactMachine.meets_append,
    meets_all, meets_all, meets_all, meets_all]
  constructor
  · intro ⟨a, b, c, e⟩
    have a := fun v => (e1 v).1 (a v)
    have b := fun j => (e2 j).1 (b j)
    have c := fun v => (e3 v).1 (c v)
    exact ⟨fun v => (a v).1.1, fun v => (a v).1.2, fun b v => ((a v).2 b).1, fun v => (c v).1.1,
      fun b v => ((a v).2 b).2.1, fun v => (c v).1.2, fun b v => ((a v).2 b).2.2,
      fun b v => ((c v).2 b).1, fun b v => ((c v).2 b).2, fun i j => b j i, fun k => (e4 k).1 (e k)⟩
  · intro h
    exact ⟨fun v => (e1 v).2
        ⟨⟨h.above v, h.below v⟩, fun b => ⟨h.under b v, h.over b v, h.keeps b v⟩⟩,
      fun j => (e2 j).2 fun b => h.counts b j,
      fun v => (e3 v).2 ⟨⟨h.both v, h.either v⟩, fun b => ⟨h.marks b v, h.once b v⟩⟩,
      fun k => (e4 k).2 (h.passes k)⟩

/-- Name the pieces of copy `c`. -/
def place (c : Fin 3) : Fin n ⊕ Sheet n W → Fin n ⊕ Hid (Sheet n W)
  | .inl v => .inl v
  | .inr d => .inr (.inr (c, d))

/-- A rule for copy `c`, which applies only while that copy is on. -/
def guarded (c : Fin 3) (r : Rule (Fin n ⊕ Sheet n W)) : Rule (Fin n ⊕ Hid (Sheet n W)) :=
  (.inr (.inl c), false) :: rename (place c) r

/-- While copies `c` and `c'` are on, the face of `c` lies in the face of `c'`. -/
def nested (v : Fin n) (c c' : Fin 3) : List (Rule (Fin n ⊕ Hid (Sheet n W))) :=
  [[(.inr (.inl c), false), (.inr (.inl c'), false), (.inr (.inr (c', .low v)), false),
    (.inr (.inr (c, .low v)), true)],
   [(.inr (.inl c), false), (.inr (.inl c'), false), (.inr (.inr (c, .high v)), false),
    (.inr (.inr (c', .high v)), true)]]

/-- All rules of the machine with three copies. -/
def threeRules (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Hid (Sheet n W))) :=
  [(.inr (.inl 0), true), (.inr (.inl 1), true), (.inr (.inl 2), true)] ::
    (((Listed.all : List (Fin 3)).bind fun c => (sheetRules F).map (guarded c)) ++
      (Listed.all : List (Fin n)).bind fun v => nested v 0 1 ++ (nested v 0 2 ++ nested v 1 2))

theorem guard_iff {c : Fin 3} {G : List (Rule (Fin n ⊕ Sheet n W))}
    {s : Fin n ⊕ Hid (Sheet n W) → Bool} :
    Meets (G.map (guarded c)) s ↔
      (s (.inr (.inl c)) = true → Meets G (join (look .inl s) (copy (look .inr s) c))) := by
  have read : (fun i => s (place c i)) = join (look .inl s) (copy (look .inr s) c) := by
    funext i
    cases i <;> rfl
  rw [CompactMachine.meets_map, ← read]
  constructor
  · intro all on r hr
    rcases CompactMachine.holds_cons.1 (all r hr) with e | e
    · have e : s (.inr (.inl c)) = false := e
      rw [on] at e; exact Bool.noConfusion e
    · exact CompactMachine.holds_rename.1 e
  · intro all r hr
    apply CompactMachine.holds_cons.2
    cases on : s (.inr (.inl c)) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (CompactMachine.holds_rename.2 (all on r hr))

/-- The rules say exactly what the machine with three copies needs. -/
theorem three_iff : Meets (threeRules F) = Full fun x => Three (Checked F x) Inside := by
  funext s
  apply propext
  have nest : ∀ v c c', Meets (nested (W := W) v c c') s ↔
      (s (.inr (.inl c)) = true → s (.inr (.inl c')) = true →
        ((s (.inr (.inr (c', .low v))) = true → s (.inr (.inr (c, .low v))) = true) ∧
         (s (.inr (.inr (c, .high v))) = true → s (.inr (.inr (c', .high v))) = true))) := by
    intro v c c'
    unfold nested
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    cases s (.inr (.inl c)) <;> cases s (.inr (.inl c')) <;> simp [or_two]
  unfold threeRules
  rw [meets_cons, CompactMachine.meets_append, meets_all, meets_all]
  simp only [CompactMachine.holds_cons, CompactMachine.holds_nil, or_false, guard_iff, sheet_iff,
    CompactMachine.meets_append, nest]
  constructor
  · intro ⟨a, b, c⟩
    refine ⟨?_, b, ?_⟩
    · rcases a with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · intro i j l hi hj v
      rcases fin3 i with e | e | e <;> rcases fin3 j with e' | e' | e' <;> subst e <;> subst e'
      · exact absurd l (by decide)
      · exact (c v).1 hi hj
      · exact (c v).2.1 hi hj
      · exact absurd l (by decide)
      · exact absurd l (by decide)
      · exact (c v).2.2 hi hj
      · exact absurd l (by decide)
      · exact absurd l (by decide)
      · exact absurd l (by decide)
  · intro h
    refine ⟨?_, h.good, fun v => ⟨fun a b => h.nest 0 1 (by decide) a b v,
      fun a b => h.nest 0 2 (by decide) a b v, fun a b => h.nest 1 2 (by decide) a b v⟩⟩
    obtain ⟨c, k⟩ := h.some
    rcases fin3 c with e | e | e <;> subst e
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)

/-- The rule names more than two pieces. -/
def wide (c : Rule I) : Bool := decide (2 < c.length)

theorem easy_short {v : Fin n} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ easy v) :
    r.length = 2 ∧ CompactMachine.Sharp r := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp [see] at yes no <;>
      rw [yes] at no <;> simp at no
  · obtain ⟨b, _, h⟩ := List.mem_bind.1 h
    have ne := CompactMachine.castSucc_ne v
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;>
      simp at yes no <;> rw [yes] at no <;> simp at no
    exact ne no

theorem agree_short {j : Fin (n + 1)} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ agree j) :
    r.length = 2 ∧ CompactMachine.Sharp r := by
  obtain ⟨b, _, h⟩ := List.mem_bind.1 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp at yes no <;>
    rw [yes] at no <;> simp at no

theorem hard_three {v : Fin n} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ hard v) :
    r.length = 3 ∧ CompactMachine.Sharp r := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp at yes no
    · rw [yes] at no; simp at no
    · rw [no] at yes; simp at yes
  · obtain ⟨b, _, h⟩ := List.mem_bind.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp at yes no
    · rw [no] at yes; cases b <;> simp at yes
    · rw [yes] at no; cases b <;> simp at no

theorem aim_one (k : Fin 4) (i j : Fin n ⊕ W) (e : aim k i = aim k j) : i = j := by
  have c : ∀ v v' : Fin n, corner (W := W) k v = corner k v' → v = v' := by
    intro v v' h
    match k with
    | 0 => simpa [corner] using h
    | 1 => simpa [corner] using h
    | 2 => simpa [corner] using h
    | 3 => simpa [corner] using h
  have d : ∀ (v : Fin n) (w : W), corner k v ≠ .work k w := by
    intro v w h
    match k with
    | 0 => simp [corner] at h
    | 1 => simp [corner] at h
    | 2 => simp [corner] at h
    | 3 => simp [corner] at h
  cases i with
  | inl v => cases j with
    | inl v' => rw [c v v' (Sum.inr.inj e)]
    | inr w => exact absurd (Sum.inr.inj e) (d v w)
  | inr w => cases j with
    | inl v => exact absurd (Sum.inr.inj e).symm (d v w)
    | inr w' =>
      have := Sum.inr.inj e
      simp only [Sheet.work.injEq, true_and] at this
      rw [this]

theorem place_one (c : Fin 3) (i j : Fin n ⊕ Sheet n W) (e : place c i = place c j) : i = j := by
  cases i <;> cases j <;> simp [place] at e ⊢ <;> exact e

/-- What is known about each rule of the machine. -/
theorem three_mem {c : Rule (Fin n ⊕ Hid (Sheet n W))} (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (h : c ∈ threeRules F) :
    c.length ≤ 4 ∧ c ≠ [] ∧ CompactMachine.Sharp c := by
  rcases List.mem_cons.1 h with e | h
  · rw [e]; exact ⟨by simp, by simp, fun i _ no => by simp at no⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, h⟩ := List.mem_bind.1 h
    obtain ⟨r, hr, e⟩ := List.mem_map.1 h
    have len : c.length = r.length + 1 := by rw [← e]; simp [guarded, rename]
    have some : c ≠ [] := fun k => by rw [k] at len; simp at len
    have up : CompactMachine.Sharp r → CompactMachine.Sharp c := fun k => by
      rw [← e]
      exact CompactMachine.sharp_cons (fun j => by cases j <;> simp [place]) (place_one i) k
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := easy_short h
      exact ⟨by omega, some, up this.2⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := agree_short h
      exact ⟨by omega, some, up this.2⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := hard_three h
      exact ⟨by omega, some, up this.2⟩
    · obtain ⟨k, _, h⟩ := List.mem_bind.1 h
      obtain ⟨q, hq, e'⟩ := List.mem_map.1 h
      have l : r.length = q.length := by rw [← e']; simp [rename]
      have := small q hq
      exact ⟨by omega, some, up (by
        rw [← e']; exact CompactMachine.sharp_rename (aim_one k) (clean q hq))⟩
  · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
    have one : ∀ i j : Fin 3, i ≠ j → c ∈ nested v i j → c.length = 4 ∧ CompactMachine.Sharp c := by
      intro i j ij h
      simp only [nested, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun p yes no => ?_⟩ <;> simp at yes no
      · rw [yes] at no; simp at no; exact ij no
      · rw [yes] at no; simp at no; exact ij no.symm
    have all : c.length = 4 ∧ CompactMachine.Sharp c := by
      rcases List.mem_append.1 h with h | h
      · exact one 0 1 (by decide) h
      rcases List.mem_append.1 h with h | h
      · exact one 0 2 (by decide) h
      · exact one 1 2 (by decide) h
    exact ⟨by omega, fun k => by rw [k] at all; simp at all, all.2⟩

theorem sheet_length : (sheetRules F).length = 18 * n + 4 * F.length + 4 := by
  have a := length_bind (f := easy (n := n) (W := W)) (m := 8) (fun _ => rfl) Listed.all
  have b := length_bind (f := agree (n := n) (W := W)) (m := 4) (fun _ => rfl) Listed.all
  have c := length_bind (f := hard (n := n) (W := W)) (m := 6) (fun _ => rfl) Listed.all
  have d := length_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (m := F.length)
    (fun _ => List.length_map _ _) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e2 : (Listed.all : List (Fin (n + 1))).length = n + 1 := fins_length _
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.length_append, a, b, c, d, e1, e2, e3]
  omega

theorem sheet_wide : (sheetRules F).countP wide = 6 * n + 4 * F.countP wide := by
  have a := count_bind (f := easy (n := n) (W := W)) (t := wide) (m := 0) (fun _ => rfl) Listed.all
  have b := count_bind (f := agree (n := n) (W := W)) (t := wide) (m := 0) (fun _ => rfl) Listed.all
  have c := count_bind (f := hard (n := n) (W := W)) (t := wide) (m := 6) (fun _ => rfl) Listed.all
  have d := count_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (t := wide)
    (m := F.countP wide) (fun k => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, rename]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.countP_append, a, b, c, d, e1, e3]
  omega

theorem three_length : (threeRules F).length = 60 * n + 12 * F.length + 13 := by
  have a := length_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c))
    (m := (sheetRules F).length) (fun _ => List.length_map _ _) Listed.all
  have b := length_bind
    (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (m := 6) (fun _ => by simp [nested]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  simp only [threeRules, List.length_cons, List.length_append, a, b, e1, e3, sheet_length]
  omega

theorem three_long : (threeRules F).countP long = 24 * n + 12 * F.countP wide := by
  have a := count_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c)) (t := long)
    (m := (sheetRules F).countP wide) (fun c => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, long, guarded, rename]; omega) Listed.all
  have b := count_bind
    (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (t := long) (m := 6) (fun _ => by simp [nested, long]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  have first : long [((.inr (.inl 0) : Fin n ⊕ Hid (Sheet n W)), true), (.inr (.inl 1), true),
    (.inr (.inl 2), true)] = false := rfl
  rw [threeRules, List.countP_cons_of_neg _ _ (by rw [first]; simp), List.countP_append, a, b, e1,
    e3, sheet_wide]
  omega

/-- The hidden pieces of the finished machine. -/
abbrev Inner (F : List (Rule (Fin n ⊕ W))) := Hid (Sheet n W) ⊕ Long (threeRules F) × Fin 1

/-- The machine has three groups of pieces. Here the hidden ones are put together. -/
def group {A B C : Type} : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

/-- The rules of the finished machine. -/
def machine (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Inner F)) :=
  (cut (threeRules F)).map (rename group)

theorem group_one {A B C : Type} (i j : (A ⊕ B) ⊕ C) (e : group i = group j) : i = j := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [group] at e ⊢ <;> exact e

/-- The other direction of `group`. -/
def split {A B C : Type} : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C
  | .inl a => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr c) => .inr c

/-- New names for the pieces change nothing. -/
theorem renamed {A B : Type} (f : A → B) (g : B → A) (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a)
    {S : (A → Bool) → Prop} : SameLoops f S fun s => S (look f s) := by
  have one : ∀ {i j}, f i = f j → i = j := fun {i j} e => by rw [← gf i, ← gf j, e]
  have two : ∀ {i j}, g i = g j → i = j := fun {i j} e => by rw [← fg i, ← fg j, e]
  have flip : ∀ {i s t}, Flip i s t → Flip (g i) (look f s) (look f t) := by
    intro i s t h
    refine ⟨by show t (f (g i)) ≠ s (f (g i)); rw [fg]; exact h.1, fun j n => h.2 _ fun e => n ?_⟩
    rw [← e, gf]
  have move : ∀ {s t}, OneMove s t → OneMove (look f s) (look f t) := fun ⟨i, h⟩ => ⟨g i, flip h⟩
  have lookg : ∀ s : B → Bool, look g (look f s) = s := fun s => funext fun b => congrArg s (fg b)
  have lookf : ∀ s : A → Bool, look f (look g s) = s := fun s => funext fun a => congrArg s (gf a)
  have flip' : ∀ {i} {s t : A → Bool}, Flip i s t → Flip (f i) (look g s) (look g t) := by
    intro i s t h
    refine ⟨by show t (g (f i)) ≠ s (g (f i)); rw [gf]; exact h.1, fun j n => h.2 _ fun e => n ?_⟩
    rw [← e, fg]
  have all : ∀ {T : (B → Bool) → Prop} {s a t}, Walk T s a t → seen f s a = a.map (look f) := by
    intro T s a t w
    induction w with
    | stop _ => rfl
    | move _ m _ ih => rw [seen_new (move m).ne, ih]; rfl
  have up : ∀ {s a t}, Walk S s a t →
      Walk (fun s => S (look f s)) (look g s) (a.map (look g)) (look g t) := by
    intro s a t w
    induction w with
    | stop o => exact .stop (by show S (look f (look g _)); rw [lookf]; exact o)
    | move o m _ ih =>
      obtain ⟨i, h⟩ := m
      exact .move (by show S (look f (look g _)); rw [lookf]; exact o) ⟨f i, flip' h⟩ ih
  have back : ∀ a : List (B → Bool), (a.map (look f)).map (look g) = a := by
    intro a
    rw [List.map_map]
    exact (List.map_congr_left fun s _ => lookg s).trans (List.map_id _)
  have down : ∀ {s a b}, Deform (fun s => S (look f s)) s a b →
      Deform S (look f s) (a.map (look f)) (b.map (look f)) := by
    intro s a b d
    induction d with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons o m _ ih => exact .cons o (move m) ih
    | back _ o m => exact .back _ o (move m)
    | square _ n o1 o2 o3 h1 h2 h3 h4 =>
      exact .square _ (fun e => n (two e)) o1 o2 o3 (flip h1) (flip h2) (flip h3) (flip h4)
  have rise : ∀ {s a b}, Deform S s a b →
      Deform (fun s => S (look f s)) (look g s) (a.map (look g)) (b.map (look g)) := by
    have ok : ∀ {s}, S s → S (look f (look g s)) := fun h => by rw [lookf]; exact h
    intro s a b d
    induction d with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons o m _ ih => obtain ⟨i, h⟩ := m; exact .cons (ok o) ⟨f i, flip' h⟩ ih
    | back _ o m => obtain ⟨i, h⟩ := m; exact .back _ (ok o) ⟨f i, flip' h⟩
    | square _ n o1 o2 o3 h1 h2 h3 h4 =>
      exact .square _ (fun e => n (one e)) (ok o1) (ok o2) (ok o3) (flip' h1) (flip' h2) (flip' h3)
        (flip' h4)
  refine ⟨fun _ h => h,
    fun x h => ⟨look g x, by show S (look f (look g x)); rw [lookf]; exact h, lookf x⟩,
    fun {s a t} w => ?_, fun {s t w} _ _ k => ?_, fun {s t a b} h k => ?_⟩
  · rw [all w]
    induction w with
    | stop o => exact .stop o
    | move o m _ ih => exact .move o (move m) ih
  · have u := up k
    rw [lookg, lookg] at u
    refine ⟨_, u, ?_⟩
    rw [all u, List.map_map]
    exact (List.map_congr_left fun s _ => lookf s).trans (List.map_id _)
  · rw [all h, all k]
    refine ⟨down, fun d => ?_⟩
    have r := rise d
    rw [lookg, back, back] at r
    exact r

/-- **A small machine keeps the loops.** Take `n` visible pieces, hidden pieces `W` and rules `F`
that name three pieces at most, such that no two hidden settings over one position differ in just
one piece. There is a machine whose rules also name three pieces at most, with the same solutions
and the same loops. If `t` of the rules name three pieces, the machine has
`48 n + 12 |W| + 12 t + 15` hidden pieces and `84 n + 12 |F| + 12 t + 13` rules. -/
theorem short_rules_keep_loops [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (firm : Firm F) :
    SameLoops Sum.inl (Readable F) (Meets (machine F)) ∧
    (∀ c, c ∈ machine F → c.length ≤ 3) ∧
    (machine F).length = 84 * n + 12 * F.length + 12 * F.countP wide + 13 ∧
    size (Inner F) = 48 * n + 12 * size W + 12 * F.countP wide + 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a := three_copies (faces_proofs firm)
    rw [← three_iff] at a
    have b := cut_keeps fun c hc _ => (three_mem clean small hc).2.2
    have c := renamed (S := Meets (cut (threeRules F))) group split
      (fun i => by rcases i with i | i | i <;> rfl) fun i => by rcases i with (i | i) | i <;> rfl
    have e : (fun s => Meets (cut (threeRules F)) (look group s)) = Meets (machine F) := by
      funext s
      apply propext
      unfold machine
      rw [CompactMachine.meets_rename]
      exact Iff.rfl
    rw [e] at c
    exact (a.comp b).comp c
  · intro c hc
    obtain ⟨r, hr, e⟩ := List.mem_map.1 hc
    rw [← e]
    simp only [rename, List.length_map]
    exact cut_width (fun c hc => (three_mem clean small hc).1) r hr
  · show ((cut (threeRules F)).map (rename group)).length = _
    rw [List.length_map, cut_length, three_length, three_long]
    omega
  · rw [size_sum, size_hid, size_long, three_long]
    omega

/-! ### Rules whose hidden pieces may jam -/

/-- The first copy of a hidden piece. -/
def first : Fin n ⊕ W → Fin n ⊕ Bool × W
  | .inl v => .inl v
  | .inr w => .inr (false, w)

/-- Write every hidden piece twice. Then no correct hidden setting turns into another one by moving
one piece. -/
def twice [Listed W] (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Bool × W)) :=
  F.map (rename first) ++ (Listed.all : List W).bind fun w =>
    [[(.inr (false, w), false), (.inr (true, w), true)],
     [(.inr (false, w), true), (.inr (true, w), false)]]

theorem twice_iff [Listed W] {x : Fin n → Bool} {h : Bool × W → Bool} :
    Meets (twice F) (CompactMachine.join x h) ↔
      Meets F (CompactMachine.join x fun w => h (false, w)) ∧ ∀ w, h (false, w) = h (true, w) := by
  unfold twice
  rw [CompactMachine.meets_append, CompactMachine.meets_rename, meets_all]
  have e : (fun i => CompactMachine.join x h (first i)) =
      CompactMachine.join x fun w => h (false, w) := by
    funext i
    cases i <;> rfl
  rw [e]
  refine and_congr Iff.rfl (forall_congr' fun w => ?_)
  simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
    and_true]
  exact or_same

theorem twice_reads [Listed W] : Readable (twice F) = Readable F := by
  funext x
  apply propext
  constructor
  · intro ⟨h, ok⟩
    exact ⟨_, (twice_iff.1 ok).1⟩
  · intro ⟨h, ok⟩
    exact ⟨fun i => h i.2, twice_iff.2 ⟨ok, fun _ => rfl⟩⟩

theorem twice_firm [Listed W] : Firm (twice F) := by
  intro x h h' a b ⟨⟨t, w⟩, ne, o⟩
  have ea := (twice_iff.1 a).2 w
  have eb := (twice_iff.1 b).2 w
  have k := o (!t, w) (by cases t <;> simp)
  cases t
  · exact ne (eb.trans (k.trans ea.symm))
  · exact ne (eb.symm.trans (k.trans ea))

theorem twice_clean [Listed W] (clean : Clean F) : Clean (twice F) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨r, hr, e⟩ := List.mem_map.1 h
    rw [← e]
    refine CompactMachine.sharp_rename (fun i j e => ?_) (clean r hr)
    cases i <;> cases j <;> simp [first] at e ⊢ <;> exact e
  · obtain ⟨w, _, h⟩ := List.mem_bind.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> intro i yes no <;> simp at yes no <;> rw [yes] at no <;>
      simp at no

theorem twice_small [Listed W] (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ twice F → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨r, hr, e⟩ := List.mem_map.1 h
    rw [← e]
    simpa [rename] using small r hr
  · obtain ⟨w, _, h⟩ := List.mem_bind.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> simp

theorem twice_length [Listed W] : (twice F).length = F.length + 2 * size W := by
  have a := length_bind (f := fun w : W => [[((.inr (false, w) : Fin n ⊕ Bool × W), false),
    (.inr (true, w), true)], [(.inr (false, w), true), (.inr (true, w), false)]]) (m := 2)
    (fun _ => rfl) Listed.all
  rw [twice, List.length_append, List.length_map, a]
  rfl

theorem twice_wide [Listed W] : (twice F).countP wide = F.countP wide := by
  have a := count_bind (f := fun w : W => [[((.inr (false, w) : Fin n ⊕ Bool × W), false),
    (.inr (true, w), true)], [(.inr (false, w), true), (.inr (true, w), false)]])
    (t := wide) (m := 0) (fun _ => rfl) Listed.all
  rw [twice, List.countP_append, List.countP_map, a, Nat.zero_mul, Nat.add_zero]
  exact List.countP_congr fun r _ => by simp [wide, rename]

/-- **Every puzzle written by short rules.** Take any rules `F` that name three pieces at most, with
hidden pieces `W` that may jam. The positions that can be read from `F` form a puzzle. If `t` of the
rules name three pieces, this puzzle has a machine with `48 n + 24 |W| + 12 t + 15` hidden pieces
and `84 n + 12 |F| + 24 |W| + 12 t + 13` rules on at most three pieces, with the same solutions and
the same loops. -/
theorem any_rules_keep_loops [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) :
    SameLoops Sum.inl (Readable F) (Meets (machine (twice F))) ∧
    (∀ c, c ∈ machine (twice F) → c.length ≤ 3) ∧
    (machine (twice F)).length =
      84 * n + 12 * F.length + 24 * size W + 12 * F.countP wide + 13 ∧
    size (Inner (twice F)) = 48 * n + 24 * size W + 12 * F.countP wide + 15 := by
  obtain ⟨a, b, c, d⟩ := short_rules_keep_loops (twice F) (twice_clean clean) (twice_small small)
    twice_firm
  have two := @size_times Bool W _ _
  rw [size_bool] at two
  rw [twice_reads] at a
  rw [twice_length, twice_wide] at c
  rw [twice_wide, two] at d
  exact ⟨a, b, by omega, by omega⟩

/-- No rule of the machine is empty, and none asks for both places of one piece. -/
theorem machine_clean (clean : Clean F) (small : ∀ c, c ∈ F → c.length ≤ 3)
    {c : Rule (Fin n ⊕ Inner F)} (h : c ∈ machine F) : c ≠ [] ∧ CompactMachine.Sharp c := by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h
  have ok : r ≠ [] ∧ CompactMachine.Sharp r := by
    have inl : ∀ i j : Fin n ⊕ Hid (Sheet n W),
        (Sum.inl i : _ ⊕ Long (threeRules F) × Fin 1) = .inl j → i = j := fun i j h => Sum.inl.inj h
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      obtain ⟨_, a, b⟩ := three_mem clean small (List.mem_filter.1 hq).1
      rw [← e]
      exact ⟨fun k => a (List.map_eq_nil.1 k), CompactMachine.sharp_rename inl b⟩
    · have part : ∀ (q : Long (threeRules F)) k b,
          CompactMachine.Sharp ((.inr (q, 0), b) :: rename .inl (half (threeRules F) q k) :
            Rule ((Fin n ⊕ Hid (Sheet n W)) ⊕ Long (threeRules F) × Fin 1)) := by
        intro q k b
        refine CompactMachine.sharp_cons (fun i => by simp) inl ?_
        have a := (three_mem clean small (List.mem_filter.1 q.2).1).2.2
        intro i yes no
        unfold half at yes no
        by_cases z : k = 0
        · rw [if_pos z] at yes no
          exact a i (List.mem_of_mem_take yes) (List.mem_of_mem_take no)
        · rw [if_neg z] at yes no
          exact a i (List.mem_of_mem_drop yes) (List.mem_of_mem_drop no)
      rcases List.mem_append.1 h with h | h
      · obtain ⟨q, _, e⟩ := List.mem_map.1 h
        rw [← e]
        exact ⟨by simp [front], part q 0 true⟩
      · obtain ⟨q, _, e⟩ := List.mem_map.1 h
        rw [← e]
        exact ⟨by simp [back], part q 1 false⟩
  rw [← e]
  exact ⟨fun k => ok.1 (List.map_eq_nil.1 k), CompactMachine.sharp_rename group_one ok.2⟩

/-! ### Plates and rods

A rod has two places in each of two directions. Each rule gets one rod, and each place of the rod
stands for one choice of the rule. So every condition is about one plate and one rod. -/

/-- The choice `k` of a rule. A rule with fewer choices repeats its first one. -/
def choice (c : Rule I) (h : c ≠ []) (k : Fin 3) : I × Bool := (c[k.val]?).getD (c.head h)

theorem choice_mem (c : Rule I) (h : c ≠ []) (k : Fin 3) : choice c h k ∈ c := by
  unfold choice
  by_cases hi : k.val < c.length
  · rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem c k.val hi
  · rw [List.getElem?_eq_none (by omega)]
    exact List.head_mem h

theorem choice_all {c : Rule I} (h : c ≠ []) (small : c.length ≤ 3) {l : I × Bool} (m : l ∈ c) :
    ∃ k, choice c h k = l := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
  refine ⟨⟨i, by omega⟩, ?_⟩
  unfold choice
  rw [List.getElem?_eq_getElem hi, e]
  rfl

/-- Every list of clean rules on at most three pieces is a machine of plates and rods with the
same solutions and the same loops. There is one plate for each piece and one rod for each rule. -/
theorem rules_rods (G : List (Rule I)) (ok : ∀ c, c ∈ G → c ≠ [] ∧ CompactMachine.Sharp c)
    (small : ∀ c, c ∈ G → c.length ≤ 3) :
    ∃ fits : I → Fin G.length → Bool → Bool → Bool → Prop,
      SameLoops Sum.inl (Meets G) fun s => ∀ plate rod,
        fits plate rod (s (.inl plate)) (s (.inr (rod, false))) (s (.inr (rod, true))) := by
  have mem : ∀ r : Fin G.length, G[r.val] ∈ G := fun r => List.getElem_mem G r.val r.isLt
  let L : Fin G.length → Fin 3 → I × Bool := fun r => choice G[r.val] (ok _ (mem r)).1
  refine ⟨fun plate rod b p q => (L rod (pick p q)).1 = plate → b = (L rod (pick p q)).2, ?_⟩
  have rods := rods_keep_loops L (by
    intro r k k' e
    have m := choice_mem G[r.val] (ok _ (mem r)).1 k
    have m' := choice_mem G[r.val] (ok _ (mem r)).1 k'
    have sharp := (ok _ (mem r)).2
    have hk : L r k = ((L r k).1, (L r k).2) := rfl
    have hk' : L r k' = ((L r k).1, (L r k').2) := by rw [e]
    have m : ((L r k).1, (L r k).2) ∈ G[r.val] := hk ▸ m
    have m' : ((L r k).1, (L r k').2) ∈ G[r.val] := hk' ▸ m'
    revert m m'
    cases (L r k).2 <;> cases (L r k').2 <;> intro m m'
    · rfl
    · exact (sharp _ m' m).elim
    · exact (sharp _ m m').elim
    · rfl)
  have e1 : (fun x : I → Bool => ∀ r, ∃ k, x (L r k).1 = (L r k).2) = Meets G := by
    funext x
    apply propext
    constructor
    · intro h c hc
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
      obtain ⟨k, hk⟩ := h ⟨i, hi⟩
      exact ⟨_, e ▸ choice_mem G[i] (ok _ (mem ⟨i, hi⟩)).1 k, hk⟩
    · intro h r
      obtain ⟨l, hl, e⟩ := h _ (mem r)
      obtain ⟨k, hk⟩ := choice_all (ok _ (mem r)).1 (small _ (mem r)) hl
      exact ⟨k, by show x (choice _ _ k).1 = (choice _ _ k).2; rw [hk]; exact e⟩
  have e2 : Full (Rods L) = fun s => ∀ plate rod,
      (L rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).1 = plate →
        s (.inl plate) = (L rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).2 :=
    funext fun s => propext ⟨fun h plate rod e => e ▸ h rod, fun h rod => h _ rod rfl⟩
  rw [e1, e2] at rods
  exact rods

/-! ### Circuits -/

open CompactMachine (Circuit wire)

variable {g : Nat}

/-- The hidden pieces of a circuit have only one right setting. -/
theorem wiring_value (C : Circuit n g) {x : Fin n → Bool} {h : Fin g → Bool}
    (ok : Meets C.wiring (CompactMachine.join x h)) : h = C.gate x := by
  have b : ∀ k, h k = !(CompactMachine.join x h (wire k (C.left k)) &&
      CompactMachine.join x h (wire k (C.right k))) := fun k =>
    (CompactMachine.gate_rules_iff C x h k).1 fun c hc => ok c (List.mem_cons_of_mem _
      (List.mem_bind.2 ⟨k, CompactMachine.fins_complete g k, hc⟩))
  have same : ∀ m (k : Fin g), k.val < m → h k = C.gate x k := by
    intro m
    induction m with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro k hk
      have read : ∀ w : Fin n ⊕ Fin k.val, CompactMachine.join x h (wire k w) =
          CompactMachine.join x (C.gate x) (wire k w) := by
        intro w
        cases w with
        | inl i => rfl
        | inr j => exact ih ⟨j.val, _⟩ (by have := j.isLt; show j.val < m; omega)
      rw [b k, C.gate_eq x k, read, read]
  exact funext fun k => same (k.val + 1) k (Nat.lt_succ_self _)

theorem wiring_firm (C : Circuit n g) : Firm C.wiring := by
  intro x w w' h h' m
  rw [wiring_value C h, wiring_value C h'] at m
  exact m.ne rfl

theorem wiring_wide (C : Circuit n g) : C.wiring.countP wide = g := by
  have a := count_bind (f := CompactMachine.gateRules C) (t := wide) (m := 1) (fun _ => rfl)
    (CompactMachine.fins g)
  unfold Circuit.wiring
  rw [List.countP_cons_of_neg _ _ (by simp [wide]), a, CompactMachine.fins_length, Nat.one_mul]

/-- **The circuit of the rule alone is enough.** Let a circuit of `g` NAND gates recognise the
legal positions of `n` pieces. There is a machine whose rules name three pieces at most, with the
same solutions and the same loops, where two independent moves may be swapped. It has
`48 n + 24 g + 15` hidden pieces and `84 n + 48 g + 25` rules. -/
theorem circuit_keeps_loops (C : Circuit n g) :
    SameLoops Sum.inl C.Accepts (Meets (machine C.wiring)) ∧
    (∀ c, c ∈ machine C.wiring → c.length ≤ 3) ∧
    (machine C.wiring).length = 84 * n + 48 * g + 25 ∧
    size (Inner C.wiring) = 48 * n + 24 * g + 15 := by
  obtain ⟨a, b, c, d⟩ := short_rules_keep_loops C.wiring (CompactMachine.wiring_clean C)
    (CompactMachine.wiring_width C) (wiring_firm C)
  rw [CompactMachine.wiring_reads] at a
  rw [CompactMachine.wiring_count, wiring_wide] at c
  rw [size_fin, wiring_wide] at d
  exact ⟨a, b, by omega, by omega⟩

/-- **Contacts between two parts at a time.** Let a circuit of `g` NAND gates recognise the legal
positions of `n` pieces. There is a machine of plates with two places and rods with two places in
each of two directions, in which every condition is about one plate and one rod, with the same
solutions and the same loops as the puzzle. It has the `n` plates of the puzzle, `48 n + 24 g + 15`
hidden plates and `84 n + 48 g + 25` rods. -/
theorem circuit_plates_and_rods (C : Circuit n g) :
    (∃ fits : Fin n ⊕ Inner C.wiring → Fin (machine C.wiring).length → Bool → Bool → Bool → Prop,
      SameLoops (fun i => Sum.inl (Sum.inl i)) C.Accepts fun s => ∀ plate rod,
        fits plate rod (s (.inl plate)) (s (.inr (rod, false))) (s (.inr (rod, true)))) ∧
    size (Inner C.wiring) = 48 * n + 24 * g + 15 ∧
    (machine C.wiring).length = 84 * n + 48 * g + 25 := by
  obtain ⟨a, b, c, d⟩ := circuit_keeps_loops C
  obtain ⟨fits, r⟩ := rules_rods (machine C.wiring) (fun _ h => machine_clean
    (CompactMachine.wiring_clean C) (CompactMachine.wiring_width C) h) b
  exact ⟨⟨fits, a.comp r⟩, d, c⟩

/-- The same for every puzzle written by short rules, whose hidden pieces may jam. -/
theorem any_plates_and_rods [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) :
    (∃ fits : Fin n ⊕ Inner (twice F) → Fin (machine (twice F)).length → Bool → Bool → Bool → Prop,
      SameLoops (fun i => Sum.inl (Sum.inl i)) (Readable F) fun s => ∀ plate rod,
        fits plate rod (s (.inl plate)) (s (.inr (rod, false))) (s (.inr (rod, true)))) ∧
    size (Inner (twice F)) = 48 * n + 24 * size W + 12 * F.countP wide + 15 ∧
    (machine (twice F)).length =
      84 * n + 12 * F.length + 24 * size W + 12 * F.countP wide + 13 := by
  obtain ⟨a, b, c, d⟩ := any_rules_keep_loops F clean small
  obtain ⟨fits, r⟩ := rules_rods (machine (twice F)) (fun _ h => machine_clean
    (twice_clean clean) (twice_small small) h) b
  exact ⟨⟨fits, a.comp r⟩, d, c⟩

/-! ### How many rules name three pieces -/

/-- A rule that names at least two pieces. -/
def more (c : Rule I) : Bool := decide (1 < c.length)

theorem sheet_more : (sheetRules F).countP more = 18 * n + 4 * F.countP more + 4 := by
  have a := count_bind (f := easy (n := n) (W := W)) (t := more) (m := 8) (fun _ => rfl) Listed.all
  have b := count_bind (f := agree (n := n) (W := W)) (t := more) (m := 4) (fun _ => rfl) Listed.all
  have c := count_bind (f := hard (n := n) (W := W)) (t := more) (m := 6) (fun _ => rfl) Listed.all
  have d := count_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (t := more)
    (m := F.countP more) (fun k => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [more, rename]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e2 : (Listed.all : List (Fin (n + 1))).length = n + 1 := fins_length _
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.countP_append, a, b, c, d, e1, e2, e3]
  omega

theorem three_wide : (threeRules F).countP wide = 60 * n + 12 * F.countP more + 13 := by
  have a := count_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c)) (t := wide)
    (m := (sheetRules F).countP more) (fun c => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, more, guarded, rename]; omega) Listed.all
  have b := count_bind
    (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (t := wide) (m := 6) (fun _ => by simp [nested, wide]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  have first : wide [((.inr (.inl 0) : Fin n ⊕ Hid (Sheet n W)), true), (.inr (.inl 1), true),
    (.inr (.inl 2), true)] = true := rfl
  rw [threeRules, List.countP_cons_of_pos _ _ first, List.countP_append, a, b, e1, e3, sheet_more]
  omega

/-- Cutting a long rule gives two rules on three pieces at least. -/
theorem cut_wide (G : List (Rule I)) : (cut G).countP wide = G.countP wide + G.countP long := by
  have e : (Listed.all : List (Long G)).length = G.countP long := by
    show (G.filter long).attach.length = _
    rw [List.length_attach, List.countP_eq_length_filter]
  have big : ∀ c : Long G, 3 < c.1.length := fun c => by
    simpa [long] using (List.mem_filter.1 c.2).2
  have a : ((Listed.all : List (Long G)).map (front G)).countP wide = G.countP long := by
    rw [← e, ← List.length_map (as := Listed.all) (front G)]
    refine (List.countP_eq_length _).2 fun r h => ?_
    obtain ⟨c, _, k⟩ := List.mem_map.1 h
    have := big c
    rw [← k]
    simp only [wide, front, half, rename, if_true, List.length_cons, List.length_map,
      List.length_take, decide_eq_true_eq]
    omega
  have b : ((Listed.all : List (Long G)).map (back G)).countP wide = G.countP long := by
    rw [← e, ← List.length_map (as := Listed.all) (back G)]
    refine (List.countP_eq_length _).2 fun r h => ?_
    obtain ⟨c, _, k⟩ := List.mem_map.1 h
    have := big c
    rw [← k]
    simp only [wide, back, half, rename, if_neg (show ¬ (1 : Fin 2) = 0 by decide),
      List.length_cons, List.length_map, List.length_drop, decide_eq_true_eq]
    omega
  have c : ∀ G : List (Rule I),
      (G.filter fun c => !long c).countP wide + G.countP long = G.countP wide := by
    intro G
    induction G with
    | nil => rfl
    | cons r G ih =>
      by_cases l : 3 < r.length
      · have l1 : long r = true := decide_eq_true l
        have l2 : wide r = true := decide_eq_true (by omega)
        rw [List.filter_cons_of_neg (by simp [l1]), List.countP_cons_of_pos long G l1,
          List.countP_cons_of_pos wide G l2]
        omega
      · have l1 : long r = false := decide_eq_false l
        have l3 : ¬ long r = true := by simp [l1]
        rw [List.filter_cons_of_pos (by simp [l1]), List.countP_cons_of_neg long G l3]
        by_cases w : wide r = true
        · rw [List.countP_cons_of_pos _ _ w, List.countP_cons_of_pos _ _ w]
          omega
        · rw [List.countP_cons_of_neg _ _ w, List.countP_cons_of_neg _ _ w]
          exact ih
  have d : ((G.filter fun c => !long c).map (rename (Sum.inl : I → I ⊕ Long G × Fin 1))).countP wide
      = (G.filter fun c => !long c).countP wide := by
    rw [List.countP_map]
    exact List.countP_congr fun r _ => by simp [wide, rename]
  have := c G
  rw [cut, List.countP_append, List.countP_append, a, b, d]
  omega

theorem machine_wide :
    (machine F).countP wide = 84 * n + 12 * F.countP more + 12 * F.countP wide + 13 := by
  have a : (machine F).countP wide = (cut (threeRules F)).countP wide := by
    rw [machine, List.countP_map]
    exact List.countP_congr fun r _ => by simp [wide, rename]
  rw [a, cut_wide, three_wide, three_long]
  omega

/-- In the machine of a circuit `84 n + 48 g + 13` rules name three pieces. The other twelve name
fewer. So this many contacts between three parts are enough when every part has two places. -/
theorem circuit_three_parts (C : Circuit n g) :
    (machine C.wiring).countP wide = 84 * n + 48 * g + 13 := by
  have a := count_bind (f := CompactMachine.gateRules C) (t := more) (m := 3) (fun _ => rfl)
    (CompactMachine.fins g)
  have b : C.wiring.countP more = 3 * g := by
    unfold Circuit.wiring
    rw [List.countP_cons_of_neg _ _ (by simp [more]), a, CompactMachine.fins_length]
  rw [machine_wide, b, wiring_wide]
  omega

end Machine

/-! ### Two copies are not enough -/

section TwoCopies

/-- The machine with two copies. Copy `false` lies in copy `true`. -/
structure Two (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (h : Bool ⊕ Bool × D → Bool) : Prop where
  some : ∃ c, h (.inl c) = true
  good : ∀ c, h (.inl c) = true → Good fun d => h (.inr (c, d))
  nest : h (.inl false) = true → h (.inl true) = true →
    Le (fun d => h (.inr (false, d))) fun d => h (.inr (true, d))

/-- All pieces of the machine with two copies. -/
abbrev All (V D : Type) := V ⊕ (Bool ⊕ Bool × D)

variable {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
variable {Le : (D → Bool) → (D → Bool) → Prop} {b c : D → Bool} {s t : All V D → Bool}

/-- Copy `true` is on with `c` in it, and copy `false` holds `b`. -/
def Near (b c : D → Bool) (s : All V D → Bool) : Prop :=
  s (.inr (.inl true)) = true ∧ (fun d => s (.inr (.inr (false, d)))) = b ∧
    (fun d => s (.inr (.inr (true, d)))) = c

/-- The switch of copy `false` as a number. -/
def val (s : All V D → Bool) : Int := if s (.inr (.inl false)) = true then 1 else 0

open Classical in
/-- A step counts when the switch of copy `false` moves while `b` and `c` are in the copies. -/
noncomputable def turn (b c : D → Bool) (s t : All V D → Bool) : Int :=
  if Near b c s ∧ Near b c t then val t - val s else 0

/-- All steps of a walk together. -/
noncomputable def turns (b c : D → Bool) : (All V D → Bool) → List (All V D → Bool) → Int
  | _, [] => 0
  | s, t :: a => turn b c s t + turns b c t a

theorem turn_still (h : t (.inr (.inl false)) = s (.inr (.inl false))) : turn b c s t = 0 := by
  unfold turn val
  rw [h]
  split <;> omega

theorem turn_back (s t : All V D → Bool) : turn b c s t + turn b c t s = 0 := by
  unfold turn
  by_cases h : Near b c s ∧ Near b c t
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; omega
  · rw [if_neg h, if_neg fun k => h ⟨k.2, k.1⟩]; rfl

/-- When the switch of copy `false` can move on both sides of another move, then both sides look
alike. -/
theorem near_side (apart : ∀ x p q, Good x p → Good x q → ¬ OneMove p q)
    {x y z u : All V D → Bool} {j : All V D} (sx : Full (fun x => Two (Good x) Le) x)
    (sy : Full (fun x => Two (Good x) Le) y) (sz : Full (fun x => Two (Good x) Le) z)
    (su : Full (fun x => Two (Good x) Le) u) (f : Flip (.inr (.inl false)) x y) (g : Flip j y z)
    (f' : Flip j x u) (nj : .inr (.inl false) ≠ j) (h : Near b c x) : Near b c u := by
  have swy := f.1
  have zu : z (.inr (.inl false)) = y (.inr (.inl false)) := g.2 _ nj
  have ux : u (.inr (.inl false)) = x (.inr (.inl false)) := f'.2 _ nj
  rcases j with v | c' | ⟨c', d⟩
  · exact ⟨(f'.2 _ (by simp)).trans h.1, (funext fun d => f'.2 _ (by simp)).trans h.2.1,
      (funext fun d => f'.2 _ (by simp)).trans h.2.2⟩
  · cases c' with
    | false => exact absurd rfl nj
    | true =>
      exfalso
      have yt : y (.inr (.inl true)) = true := (f.2 _ (by simp)).trans h.1
      have ut : u (.inr (.inl true)) ≠ true := fun e => f'.1 (e.trans h.1.symm)
      have zt : z (.inr (.inl true)) ≠ true := fun e => g.1 (e.trans yt.symm)
      have one : ∀ {k : All V D → Bool}, Full (fun x => Two (Good x) Le) k →
          k (.inr (.inl true)) ≠ true → k (.inr (.inl false)) = true := by
        intro k a n
        obtain ⟨e, he⟩ := a.some
        cases e with
        | false => exact he
        | true => exact absurd he n
      have a := one su ut
      have b' := one sz zt
      rw [ux] at a
      rw [zu] at b'
      exact swy (b'.trans a.symm)
  · exfalso
    have move : ∀ {k k' : All V D → Bool}, Full (fun x => Two (Good x) Le) k →
        Full (fun x => Two (Good x) Le) k' → Flip (.inr (.inr (c', d))) k k' →
        k (.inr (.inl c')) = true → False := by
      intro k k' a a' m on
      have vis : look .inl k' = look (Sum.inl : V → All V D) k := funext fun v => m.2 _ (by simp)
      have g1 := a.good c' on
      have g2 := a'.good c' ((m.2 (.inr (.inl c')) (by simp)).trans on)
      rw [vis] at g2
      exact apart _ _ _ g1 g2 ⟨d, m.1, fun d' n => m.2 _ (by simp [n])⟩
    cases c' with
    | true => exact move sx su f' h.1
    | false =>
      cases e : x (.inr (.inl false)) with
      | true => exact move sx su f' e
      | false =>
        refine move sy sz g ?_
        rw [e] at swy
        exact not_of_ne swy

/-- The number of turns is the same for plays that deform into each other. -/
theorem turns_keep (apart : ∀ x p q, Good x p → Good x q → ¬ OneMove p q) {x : All V D → Bool}
    {a a' : List (All V D → Bool)} (d : Deform (Full fun x => Two (Good x) Le) x a a') :
    Full (fun x => Two (Good x) Le) x → turns b c x a = turns b c x a' := by
  induction d with
  | refl _ _ => exact fun _ => rfl
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons o _ _ ih => exact fun _ => by simp only [turns, ih o]
  | @back x y a _ _ =>
    intro _
    have := turn_back (b := b) (c := c) x y
    simp only [turns]
    omega
  | @square x y z u i j a n oy oz ou f g f' g' =>
    intro ox
    have main : ∀ {x y z u : All V D → Bool} {j : All V D}, Full (fun x => Two (Good x) Le) x →
        Full (fun x => Two (Good x) Le) y → Full (fun x => Two (Good x) Le) z →
        Full (fun x => Two (Good x) Le) u → Flip (.inr (.inl false)) x y → Flip j y z →
        Flip j x u → Flip (.inr (.inl false)) u z → .inr (.inl false) ≠ j →
        turn b c x y + turn b c y z = turn b c x u + turn b c u z := by
      intro x y z u j ox oy oz ou f g f' g' n
      have e1 := g.2 (.inr (.inl false)) n
      have e2 := f'.2 (.inr (.inl false)) n
      rw [turn_still (b := b) (c := c) e1, turn_still (b := b) (c := c) e2]
      have same : ∀ {k k' : All V D → Bool}, Flip (.inr (.inl false)) k k' →
          (Near b c k ↔ Near b c k') := by
        intro k k' m
        have a1 := m.2 (.inr (.inl true)) (by simp)
        have a2 : (fun d => k' (.inr (.inr (false, d)))) = fun d => k (.inr (.inr (false, d))) :=
          funext fun d => m.2 _ (by simp)
        have a3 : (fun d => k' (.inr (.inr (true, d)))) = fun d => k (.inr (.inr (true, d))) :=
          funext fun d => m.2 _ (by simp)
        unfold Near
        rw [a1, a2, a3]
      have sides : Near b c x ↔ Near b c u :=
        ⟨near_side apart ox oy oz ou f g f' n, near_side apart ou oz oy ox g' g.symm f'.symm n⟩
      unfold turn val
      rw [← same f, ← same g', ← sides, e1, e2]
      by_cases h : Near b c x <;> simp [h]
    have step : turn b c x y + turn b c y z = turn b c x u + turn b c u z := by
      by_cases hi : i = .inr (.inl false)
      · subst hi
        exact main ox oy oz ou f g f' g' n
      · by_cases hj : j = .inr (.inl false)
        · subst hj
          exact (main ox ou oz oy f' g' f g fun e => hi e.symm).symm
        · have q : ∀ {k k' : All V D → Bool} {i}, i ≠ .inr (.inl false) → Flip i k k' →
              turn b c k k' = 0 := fun hi m => turn_still (m.2 _ fun e => hi e.symm)
          rw [q hi f, q hj g, q hj f', q hi g']
    simp only [turns]
    omega

theorem turns_append {x y : All V D → Bool} {S : (All V D → Bool) → Prop}
    {a : List (All V D → Bool)} (w : Walk S x a y) (a' : List (All V D → Bool)) :
    turns b c x (a ++ a') = turns b c x a + turns b c y a' := by
  induction w with
  | stop _ => simp [turns]
  | @move x y z l _ _ _ ih =>
    show turn b c x y + turns b c y (l ++ a') = turn b c x y + turns b c y l + turns b c z a'
    rw [ih]
    omega

theorem turns_quiet {Q : (All V D → Bool) → Prop} {v : Bool}
    (h : ∀ k, Q k → k (.inr (.inl false)) = v) {x y : All V D → Bool}
    {a : List (All V D → Bool)} (w : Walk Q x a y) : turns b c x a = 0 := by
  induction w with
  | stop _ => rfl
  | move o _ w ih =>
    simp only [turns]
    rw [turn_still ((h _ w.first).trans (h _ o).symm), ih]; rfl

/-- The state with the switches `f` and `t`, with `p` in copy `false` and `q` in copy `true`. -/
def state (x : V → Bool) (f t : Bool) (p q : D → Bool) : All V D → Bool
  | .inl v => x v
  | .inr (.inl false) => f
  | .inr (.inl true) => t
  | .inr (.inr (false, d)) => p d
  | .inr (.inr (true, d)) => q d

/-- **Two copies are not enough.** Let three different correct proofs for one position be nested.
Then some hidden moves of the machine with two copies go around a loop that cannot be shrunk. So
this machine does not have the loops of the puzzle. -/
theorem two_copies_fail [Listed D] (apart : ∀ x p q, Good x p → Good x q → ¬ OneMove p q)
    {x : V → Bool} {a b c : D → Bool} (ga : Good x a) (gb : Good x b) (gc : Good x c)
    (ab : Le a b) (ac : Le a c) (bc : Le b c) (bb : Le b b) (nab : a ≠ b) (nbc : b ≠ c) :
    ¬ SameLoops Sum.inl R (Full fun x => Two (Good x) Le) := by
  intro same
  let S : (All V D → Bool) → Prop := fun k =>
    Full (fun x => Two (Good x) Le) k ∧ look Sum.inl k = x
  have both : ∀ {p q}, Good x p → Good x q → Le p q → S (state x true true p q) := by
    intro p q gp gq l
    exact ⟨⟨⟨true, rfl⟩, fun c _ => by cases c; exact gp; exact gq, fun _ _ => l⟩, rfl⟩
  have up : ∀ {p q}, Good x q → S (state x false true p q) := by
    intro p q gq
    refine ⟨⟨⟨true, rfl⟩, fun c k => ?_, fun k => Bool.noConfusion k⟩, rfl⟩
    cases c with
    | false => exact Bool.noConfusion k
    | true => exact gq
  have down : ∀ {p q}, Good x p → S (state x true false p q) := by
    intro p q gp
    refine ⟨⟨⟨false, rfl⟩, fun c k => ?_, fun _ k => Bool.noConfusion k⟩, rfl⟩
    cases c with
    | false => exact gp
    | true => exact Bool.noConfusion k
  have sw0 : ∀ {f f' t p q}, f' ≠ f → OneMove (state (D := D) x f t p q) (state x f' t p q) := by
    intro f f' t p q n
    refine ⟨.inr (.inl false), n, fun j k => ?_⟩
    rcases j with v | c | ⟨c, d⟩
    · rfl
    · cases c with
      | false => exact absurd rfl k
      | true => rfl
    · cases c <;> rfl
  have sw1 : ∀ {f t t' p q}, t' ≠ t → OneMove (state (D := D) x f t p q) (state x f t' p q) := by
    intro f t t' p q n
    refine ⟨.inr (.inl true), n, fun j k => ?_⟩
    rcases j with v | c | ⟨c, d⟩
    · rfl
    · cases c with
      | true => exact absurd rfl k
      | false => rfl
    · cases c <;> rfl
  -- write something else in a copy that is off
  have pen : ∀ (i : Bool) {h r : All V D → Bool}, (∀ j, (∀ d, j ≠ .inr (.inr (i, d))) → r j = h j) →
      (∀ k : All V D → Bool, (∀ j, (∀ d, j ≠ .inr (.inr (i, d))) → k j = h j) → S k) →
      ∃ w, Walk S h w r ∧ turns b c h w = 0 := by
    intro i h r hr ok
    let Q : (All V D → Bool) → Prop := fun k => ∀ j, (∀ d, j ≠ .inr (.inr (i, d))) → k j = h j
    let l : List (All V D) := (Listed.all : List D).map fun d => .inr (.inr (i, d))
    have falls : Falls Q r (l ++ []) := by
      refine falls_append (show Falls Q r [] from trivial) _ ?_
      intro p hp s qs _ _ j hj
      obtain ⟨d, _, e⟩ := List.mem_map.1 hp
      rw [put_other s _ (by rw [← e]; exact hj d)]
      exact qs j hj
    have w := straight_walk (s := h) _ falls (fun _ _ => rfl) (by
      intro j hj
      rw [List.append_nil]
      refine Classical.byContradiction fun n => hj (hr j fun d e => n ?_).symm
      exact List.mem_map.2 ⟨d, Listed.complete d, e.symm⟩)
    exact ⟨_, w.mono ok, turns_quiet (fun k qk => qk _ (by simp)) w⟩
  have pen0 : ∀ {p p' q}, Good x q →
      ∃ w, Walk S (state x false true p q) w (state x false true p' q) ∧
        turns b c (state x false true p q) w = 0 := by
    intro p p' q gq
    refine pen false (fun j hj => ?_) fun k hk => ?_
    · rcases j with v | c | ⟨c, d⟩
      · rfl
      · cases c <;> rfl
      · cases c with
        | false => exact absurd rfl (hj d)
        | true => rfl
    · have e : k = state x false true (fun d => k (.inr (.inr (false, d)))) q := by
        funext j
        rcases j with v | c | ⟨c, d⟩
        · exact hk _ (by simp)
        · cases c <;> exact hk _ (by simp)
        · cases c with
          | false => rfl
          | true => exact hk _ (by simp)
      rw [e]; exact up gq
  have pen1 : ∀ {p q q'}, Good x p →
      ∃ w, Walk S (state x true false p q) w (state x true false p q') ∧
        turns b c (state x true false p q) w = 0 := by
    intro p q q' gp
    refine pen true (fun j hj => ?_) fun k hk => ?_
    · rcases j with v | c | ⟨c, d⟩
      · rfl
      · cases c <;> rfl
      · cases c with
        | true => exact absurd rfl (hj d)
        | false => rfl
    · have e : k = state x true false p (fun d => k (.inr (.inr (true, d)))) := by
        funext j
        rcases j with v | c | ⟨c, d⟩
        · exact hk _ (by simp)
        · cases c <;> exact hk _ (by simp)
        · cases c with
          | true => rfl
          | false => exact hk _ (by simp)
      rw [e]; exact down gp
  obtain ⟨w1, k1, e1⟩ := pen0 (p := b) (p' := a) (q := b) gb
  obtain ⟨w2, k2, e2⟩ := pen1 (p := a) (q := b) (q' := c) ga
  obtain ⟨w3, k3, e3⟩ := pen0 (p := a) (p' := b) (q := c) gc
  obtain ⟨w4, k4, e4⟩ := pen1 (p := b) (q := c) (q' := b) gb
  -- the loop
  let s0 := state x true true b b
  have h4 : Walk S (state x true false b c) (w4 ++ [s0]) s0 :=
    k4.append (.move (down gb) (sw1 (by simp)) (.stop (both gb gb bb)))
  have h3 : Walk S (state x false true a c)
      (w3 ++ state x true true b c :: state x true false b c :: (w4 ++ [s0])) s0 :=
    k3.append (.move (up gc) (sw0 (by simp)) (.move (both gb gc bc) (sw1 (by simp)) h4))
  have h2 : Walk S (state x true false a b) (w2 ++ state x true true a c ::
      state x false true a c :: (w3 ++ state x true true b c :: state x true false b c ::
        (w4 ++ [s0]))) s0 :=
    k2.append (.move (down ga) (sw1 (by simp)) (.move (both ga gc ac) (sw0 (by simp)) h3))
  have h1 : Walk S s0 (state x false true b b :: (w1 ++ state x true true a b ::
      state x true false a b :: (w2 ++ state x true true a c :: state x false true a c ::
        (w3 ++ state x true true b c :: state x true false b c :: (w4 ++ [s0]))))) s0 :=
    .move (both gb gb bb) (sw0 (by simp)) (k1.append (.move (up gb) (sw0 (by simp))
      (.move (both ga gb ab) (sw1 (by simp)) h2)))
  -- it shows nothing, but it turns once
  have none : ∀ {k l m}, Walk S k l m → seen Sum.inl k l = [] := by
    intro k l m w
    induction w with
    | stop _ => rfl
    | move o _ w ih => rw [seen_same (w.first.2.trans o.2.symm), ih]
  have shrink := (same.loops (h1.mono fun _ k => k.1) (.stop h1.first.1)).2 (by
    rw [none h1]; exact .refl _ _)
  have count := turns_keep (b := b) (c := c) apart shrink h1.first.1
  have off : ∀ {f f' p q}, ¬ (p = b ∧ q = c) →
      turn b c (state x f true p q) (state x f' true p q) = 0 := by
    intro f f' p q n
    exact if_neg fun k => n ⟨k.1.2.1, k.1.2.2⟩
  have one : turn b c (state x false true b c) (state x true true b c) = 1 := by
    have k : ∀ f, Near b c (state x f true b c) := fun _ => ⟨rfl, rfl, rfl⟩
    unfold turn
    rw [if_pos ⟨k _, k _⟩]
    rfl
  have still : ∀ {f t t' p q}, turn b c (state x f t p q) (state x f t' p q) = 0 :=
    fun {f t t' p q} => turn_still rfl
  simp only [turns] at count
  rw [turns_append k1, e1, turns, turns, turns_append k2, e2, turns, turns, turns_append k3, e3,
    turns, turns, turns_append k4, e4, turns, turns, off fun k => nbc k.2, off fun k => nbc k.2,
    still, still, off fun k => nab k.1, one, still, still] at count
  exact absurd count (by decide)

open CompactMachine (Rule Readable) in
/-- **Two copies fail for written faces.** If the puzzle has a legal square, then two copies with
written faces of dimension at most two do not have its loops. -/
theorem two_faces_fail {n : Nat} {W : Type} [Listed W] {F : List (Rule (Fin n ⊕ W))} (firm : Firm F)
    {x y z u : Fin n → Bool} {i j : Fin n} (ij : i ≠ j) (rx : Readable F x) (ry : Readable F y)
    (rz : Readable F z) (ru : Readable F u) (f : Flip i x y) (g : Flip j y z) (f' : Flip j x u)
    (g' : Flip i u z) :
    ¬ SameLoops Sum.inl (Readable F) (Full fun x => Two (Checked F x) Inside) := by
  have P := faces_proofs firm
  obtain ⟨a, ga, la⟩ := P.point x rx
  obtain ⟨b, ⟨gb, gb'⟩, lb⟩ := P.edge x y rx ry ⟨i, f⟩
  obtain ⟨c, gc, gc', _, gu⟩ := P.square x y z u i j ij rx ry rz ru f g f' g'
  refine two_copies_fail (apart := P.apart) ga gb gc (la b gb) (la c gc) (lb c ⟨gc, gc'⟩)
    (P.self x b gb) ?_ ?_
  · intro e
    obtain ⟨d, lo, hi, gd⟩ := point_face rx
    have l := la d gd i
    have ay : Checked F y a := e ▸ gb'
    have h1 : x i = true → y i = true := fun h => ay.above i (l.1 (by rw [lo, h]; rfl))
    have h2 : y i = true → x i = true := fun h => by
      have := l.2 (ay.below i h)
      rw [hi, Bool.or_self] at this
      exact this
    have := f.1
    revert h1 h2 this
    cases x i <;> cases y i <;> simp
  · intro e
    obtain ⟨d, lo, hi, gd, gd'⟩ := edge_face rx ry ⟨i, f⟩
    have l := lb d ⟨gd, gd'⟩ j
    have bu : Checked F u b := e ▸ gu
    have yj : y j = x j := f.2 j fun e => ij e.symm
    have h1 : x j = true → u j = true := fun h => bu.above j (l.1 (by rw [lo, yj, h]; rfl))
    have h2 : u j = true → x j = true := fun h => by
      have := l.2 (bu.below j h)
      rw [hi, yj, Bool.or_self] at this
      exact this
    have := f'.1
    revert h1 h2 this
    cases x j <;> cases u j <;> simp

end TwoCopies

end ThreeCopies
