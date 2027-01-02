-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Never an idle press -/

section doors

open Classical

/-- The place of `q` in a list, counted from 0. -/
noncomputable def pos : List P → P → Nat
  | [], _ => 0
  | a :: l, q => if q = a then 0 else pos l q + 1

/-- Entry number `i` of a list, or `d` if the list is too short. -/
def nth : List P → Nat → P → P
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, i + 1, d => nth l i d

theorem pos_lt : ∀ {l : List P} {q : P}, q ∈ l → pos l q < l.length
  | a :: l, q, h => by
    by_cases e : q = a
    · simp [pos, e]
    · have := pos_lt ((List.mem_cons.1 h).resolve_left e)
      simp only [pos, if_neg e, List.length_cons]
      omega

theorem nth_pos : ∀ {l : List P} {q : P} (d : P), q ∈ l → nth l (pos l q) d = q
  | a :: l, q, d, h => by
    by_cases e : q = a
    · simp [pos, e, nth]
    · simp only [pos, if_neg e, nth]
      exact nth_pos d ((List.mem_cons.1 h).resolve_left e)

theorem nth_mem : ∀ {l : List P} {i : Nat} (d : P), i < l.length → nth l i d ∈ l
  | a :: l, 0, _, _ => List.mem_cons_self _ _
  | _ :: l, i + 1, d, h => List.mem_cons_of_mem _ (nth_mem d (by simpa using h))

theorem pos_nth : ∀ {l : List P} {i : Nat} (d : P), l.Nodup → i < l.length → pos l (nth l i d) = i
  | a :: l, 0, _, _, _ => by simp [nth, pos]
  | a :: l, i + 1, d, nd, h => by
    have nd' := List.nodup_cons.1 nd
    have hi : i < l.length := by simpa using h
    have ne : nth l i d ≠ a := fun e => nd'.1 (e ▸ nth_mem d hi)
    simp only [nth, pos, if_neg ne, pos_nth d nd'.2 hi]

/-- Door number `i` after door `q`, going round. -/
noncomputable def turn (l : List P) (i : Nat) (q : P) : P :=
  nth l ((pos l q + i) % l.length) q

noncomputable def turnBack (l : List P) (i : Nat) (q : P) : P :=
  nth l ((pos l q + (l.length - i % l.length)) % l.length) q

theorem turn_mem {l : List P} {q : P} (i : Nat) (h : q ∈ l) : turn l i q ∈ l :=
  nth_mem _ (Nat.mod_lt _ (List.length_pos_of_mem h))

theorem turnBack_mem {l : List P} {q : P} (i : Nat) (h : q ∈ l) : turnBack l i q ∈ l :=
  nth_mem _ (Nat.mod_lt _ (List.length_pos_of_mem h))

theorem around (a i m : Nat) (h : a < m) :
    ((a + i) % m + (m - i % m)) % m = a ∧ ((a + (m - i % m)) % m + i) % m = a := by
  have hm : 0 < m := by omega
  have hi := Nat.mod_lt i hm
  have e : i = m * (i / m) + i % m := (Nat.div_add_mod i m).symm
  constructor
  · rw [Nat.mod_add_mod]
    have : a + i + (m - i % m) = a + m * (i / m + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.mod_add_mod]
    have : a + (m - i % m) + i = a + m * (i / m + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem back_turn {l : List P} {q : P} (nd : l.Nodup) (i : Nat) (h : q ∈ l) :
    turnBack l i (turn l i q) = q := by
  have hm := List.length_pos_of_mem h
  unfold turnBack
  rw [show pos l (turn l i q) = (pos l q + i) % l.length from pos_nth q nd (Nat.mod_lt _ hm),
    (around _ i _ (pos_lt h)).1]
  exact nth_pos _ h

theorem turn_back {l : List P} {q : P} (nd : l.Nodup) (i : Nat) (h : q ∈ l) :
    turn l i (turnBack l i q) = q := by
  have hm := List.length_pos_of_mem h
  unfold turn
  rw [show pos l (turnBack l i q) = (pos l q + (l.length - i % l.length)) % l.length from
    pos_nth q nd (Nat.mod_lt _ hm), (around _ i _ (pos_lt h)).2]
  exact nth_pos _ h

/-- From any door every door is reached by one turn of fewer than `l.length` doors. -/
theorem turn_onto {l : List P} {q r : P} (hq : q ∈ l) (hr : r ∈ l) :
    ∃ i, i < l.length ∧ turn l i q = r := by
  have h1 := pos_lt hq
  have h2 := pos_lt hr
  have hm : 0 < l.length := by omega
  refine ⟨(pos l r + (l.length - pos l q)) % l.length, Nat.mod_lt _ hm, ?_⟩
  unfold turn
  rw [Nat.add_mod_mod, show pos l q + (pos l r + (l.length - pos l q)) = pos l r + l.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  exact nth_pos _ hr

/-- Every move can be undone by one move. -/
def Puzzle.Undoable (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- No position has more than `k` different moves. -/
def Puzzle.Width (Z : Puzzle P) (k : Nat) : Prop :=
  ∀ p, ∀ l : List P, l.Nodup → (∀ q, q ∈ l → Z.move p q) → l.length ≤ k

noncomputable def exits (L : Listing P) (Z : Puzzle P) (p : P) : List P :=
  L.all.filter fun q => decide (Z.move p q)

theorem exits_mem {L : Listing P} {Z : Puzzle P} {p q : P} : q ∈ exits L Z p ↔ Z.move p q :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.1 h).2,
    fun h => List.mem_filter.2 ⟨L.mem q, decide_eq_true h⟩⟩

theorem exits_nodup (L : Listing P) (Z : Puzzle P) (p : P) : (exits L Z p).Nodup :=
  L.nodup.sublist (List.filter_sublist _)

/-- A position of the never idle box: where the walker stands and through which door he came. -/
def Arrival (Z : Puzzle P) : Type := { a : P × P // Z.move a.1 a.2 }

/-- **The walker's buttons.** Button `b` says: count `b` doors on from the door through which you
came, and go through. -/
noncomputable def walker (L : Listing P) (Z : Puzzle P) (rev : Z.Undoable) (k : Nat) :
    Twisty (Arrival Z) k where
  press b a := ⟨(turn (exits L Z a.1.1) b.val a.1.2, a.1.1),
    rev _ _ (exits_mem.1 (turn_mem _ (exits_mem.2 a.2)))⟩
  undo b a := ⟨(a.1.2, turnBack (exits L Z a.1.2) b.val a.1.1),
    exits_mem.1 (turnBack_mem _ (exits_mem.2 (rev _ _ a.2)))⟩
  undo_press b a := Subtype.ext (Prod.ext rfl
    (back_turn (exits_nodup L Z _) b.val (exits_mem.2 a.2)))
  press_undo b a := Subtype.ext (Prod.ext
    (turn_back (exits_nodup L Z _) b.val (exits_mem.2 (rev _ _ a.2))) rfl)

/-- All pairs of entries of two lists. -/
def pairs (l m : List P) : List (P × P) := l.bind fun p => m.map (Prod.mk p)

theorem pairs_nodup {m : List P} (hm : m.Nodup) : ∀ {l : List P}, l.Nodup → (pairs l m).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, hl => by
    have hl' := List.nodup_cons.1 hl
    refine nodup_join (l := m.map (Prod.mk a)) (m := pairs l m)
      (nodup_map (fun x y e => (Prod.mk.inj e).2) hm) (pairs_nodup hm hl'.2) fun c h1 h2 => ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨p, hp, h⟩ := List.mem_bind.1 h2
    obtain ⟨y, _, e⟩ := List.mem_map.1 h
    exact hl'.1 ((Prod.mk.inj e).1 ▸ hp)

/-- The members of a list with a property, as a list of members of the subtype. -/
noncomputable def sub {Y : Type} (p : Y → Prop) : List Y → List { y // p y }
  | [] => []
  | a :: l => if h : p a then ⟨a, h⟩ :: sub p l else sub p l

theorem sub_mem {Y : Type} {p : Y → Prop} : ∀ {l : List Y} {y : { y // p y }}, y ∈ sub p l ↔ y.1 ∈ l
  | [], y => by simp [sub]
  | a :: l, y => by
    by_cases h : p a
    · simp only [sub, dif_pos h, List.mem_cons, sub_mem (l := l)]
      exact ⟨fun h => h.imp (congrArg Subtype.val) id, fun h => h.imp Subtype.ext id⟩
    · simp only [sub, dif_neg h, List.mem_cons, sub_mem (l := l)]
      exact ⟨Or.inr, fun e => e.resolve_left fun e => h (e ▸ y.2)⟩

theorem sub_nodup {Y : Type} {p : Y → Prop} : ∀ {l : List Y}, l.Nodup → (sub p l).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, hl => by
    have hl' := List.nodup_cons.1 hl
    by_cases h : p a
    · simp only [sub, dif_pos h, List.nodup_cons, sub_mem]
      exact ⟨hl'.1, sub_nodup hl'.2⟩
    · simp only [sub, dif_neg h]
      exact sub_nodup hl'.2

theorem sub_length {Y : Type} {p : Y → Prop} : ∀ l : List Y,
    (sub p l).length = (l.filter fun y => decide (p y)).length
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [sub, h, sub_length l]

/-- The number of moves of a finite puzzle. A move and its undoing count as two. -/
noncomputable def moves (L : Listing P) (Z : Puzzle P) : Nat :=
  ((pairs L.all L.all).filter fun a => decide (Z.move a.1 a.2)).length

noncomputable def arrivals (L : Listing P) (Z : Puzzle P) : Listing (Arrival Z) where
  all := sub (fun a : P × P => Z.move a.1 a.2) (pairs L.all L.all)
  nodup := sub_nodup (pairs_nodup L.nodup L.nodup)
  mem a := sub_mem.2 (List.mem_bind.2 ⟨a.1.1, L.mem _, List.mem_map.2 ⟨a.1.2, L.mem _, rfl⟩⟩)

end doors

/-- **Every reversible puzzle is a box of buttons that are always possible, never idle and
undoable, and the greatest number of moves at one position is the exact number of buttons.**
Take a finite puzzle whose moves can be undone and in which every position has a move. Let `k` be a
number. Two things are equivalent. First, no position has more than `k` moves. Second, there is a
finite box with `k` buttons and a reading, such that every press is possible in every position and
can be undone, every press is a move of the puzzle and changes the reading, and every move of the
puzzle is one press away. The box can be taken with one position for every move. -/
theorem buttons_exact (L : Listing P) (Z : Puzzle P) (rev : Z.Undoable)
    (changes : ∀ p, ¬ Z.move p p) (busy : ∀ p, ∃ q, Z.move p q) (k : Nat) :
    (Z.Width k → ∃ (X : Type) (L' : Listing X) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      L'.all.length = moves L Z ∧ (∀ p, ∃ x, r x = p) ∧ (∀ b x, r (B.press b x) ≠ r x) ∧
      Fair (B.puzzle s g) Z fun x p => r x = p) ∧
    ((∃ (X : Type) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      (∀ p, ∃ x, r x = p) ∧ Fair (B.puzzle s g) Z fun x p => r x = p) → Z.Width k) := by
  constructor
  · intro wide
    obtain ⟨q0, h0⟩ := busy Z.start
    refine ⟨Arrival Z, arrivals L Z, walker L Z rev k, ⟨(Z.start, q0), h0⟩,
      fun a => Z.goal a.1.1, fun a => a.1.1, sub_length _, fun p => ?_, fun b a e => ?_,
      rfl, fun a p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · obtain ⟨q, h⟩ := busy p
      exact ⟨⟨(p, q), h⟩, rfl⟩
    · have h := ((walker L Z rev k).press b a).2
      have e2 : ((walker L Z rev k).press b a).1.1 = ((walker L Z rev k).press b a).1.2 := e
      rw [e2] at h
      exact changes _ h
    · rintro a p _ rfl ⟨b, rfl⟩
      exact ⟨_, rev _ _ ((walker L Z rev k).press b a).2, rfl⟩
    · rintro a p p' rfl m
      obtain ⟨i, hi, e⟩ := turn_onto (exits_mem (L := L).2 a.2) (exits_mem (L := L).2 m)
      have hk : i < k := Nat.lt_of_lt_of_le hi
        (wide a.1.1 _ (exits_nodup L Z _) fun q h => exits_mem.1 h)
      exact ⟨(walker L Z rev k).press ⟨i, hk⟩ a, ⟨_, rfl⟩, e⟩
  · rintro ⟨X, B, s, g, r, onto, F⟩ p l nd all
    obtain ⟨x, hx⟩ := onto p
    have := nodup_le (m := (fins k).map fun b => r (B.press b x)) nd fun q hq => by
      obtain ⟨_, ⟨b, rfl⟩, e⟩ := F.back x p q hx (all q hq)
      exact List.mem_map.2 ⟨b, fins_mem b, e⟩
    rwa [List.length_map, fins_length] at this
