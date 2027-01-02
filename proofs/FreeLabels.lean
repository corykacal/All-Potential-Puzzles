/-!
What a new label on the window can do for a puzzle box.

Prepend `UniversalPuzzle.lean` and `SwitchCount.lean`.

`SwitchCount.lean` shows that a box for all puzzles on N positions needs N (N - 1) / 2 switches.
This holds when each setting of the switches comes with one reading, so that the window means the
same for every puzzle with that setting. Here the label may be exchanged together with the puzzle.
The label is the list that tells which position every state of the pieces shows.

What a puzzle player should take away. One box without any switch is every connected puzzle with N
positions. Nothing inside changes, only the label is new. For puzzles that fall into separate parts
the box also needs a few switches, and they only have to tell the number of parts. For 8 positions 3
switches are enough, instead of 28. So the knowledge about the puzzle sits in the switches or in the
label.

What is proved:

* `one_machine`. For N at least 1 there is one machine, without switches and with rules that name at
  most three pieces each, that is every connected puzzle on N positions whose moves can be undone,
  each with its own label.
* `free_labels`. For N at least 1, a box with n two-position switches that is every puzzle on N
  positions whose moves can be undone, each with its own setting and its own label, exists if and
  only if N is at most 2^n.
* `labels_need_switches` is the lower bound, for any machine and any legal states.
* `merge` is the tool. When a puzzle comes from another one by merging positions along routes, every
  machine for the first puzzle is a machine for the merged one with a new label.

How the proofs work. The machine plays an atlas, made for puzzles with c parts. The atlas has a page
for every puzzle on N positions, and on a page one moves as in its puzzle. On a page whose puzzle
has c parts, the parts are numbered and every part has one door. On every other page each place is a
door with number 0. A door leads to every door with the same number. The label for a puzzle shows
the position on the page of this puzzle. On all other pages it shows the door of the part one is in.
So the player can turn pages, but the window does not show it. For the lower bound, a setting fixes
into how many parts the legal states fall, and there are puzzles on N positions with 1, 2, 3 and up
to N parts.

What is not covered. The atlas has N · 2^(N (N - 1) / 2) places. So this machine is much larger than
the box with switches in `SwitchCount.lean`, and its exact size is not given here. Whether a small
machine can do the same is not answered in this file. The label has to look at many pieces at once,
and nothing is said about how to build such a window.
-/

namespace FreeLabels

open UniversalPuzzle SwitchCount

variable {I J K P S V X : Type}

/-! ### Routes -/

theorem route_trans {Z : Puzzle P} {p q r : P} {k l : Nat} (a : Z.Route p k q)
    (b : Z.Route q l r) : Z.Route p (k + l) r := by
  induction b with
  | stay => exact a
  | move _ m ih => exact .move ih m

/-- When moves can be undone, a route can be walked backwards. -/
theorem route_back {Z : Puzzle P} (undo : Z.Undoable) {p q : P} {k : Nat} (a : Z.Route p k q) :
    Z.Route q k p := by
  induction a with
  | stay => exact .stay
  | @move k q r _ m ih =>
    have h := route_trans (.move .stay (undo _ _ m)) ih
    rw [show 0 + 1 + k = k + 1 by omega] at h
    exact h

/-- A route on which the label `ρ` never changes. -/
inductive Quiet (W : Puzzle X) (ρ : X → P) (u : X) : Nat → X → Prop
  | stay : Quiet W ρ u 0 u
  | move {j v w} : Quiet W ρ u j v → W.move v w → ρ w = ρ v → Quiet W ρ u (j + 1) w

/-! ### Merging positions -/

/-- A play that changes the reading at most once, seen through a coarser label. -/
theorem coarse {L : (I → Bool) → Prop} {read : (I → Bool) → X} (ρ : X → P) {s t : I → Bool}
    {k m : Nat} (p : Play L read s k m t) :
    (k = 0 → read t = read s ∧ Play L (fun s => ρ (read s)) s 0 m t) ∧
    (k = 1 → (ρ (read t) = ρ (read s) → Play L (fun s => ρ (read s)) s 0 m t) ∧
      (ρ (read t) ≠ ρ (read s) → Play L (fun s => ρ (read s)) s 1 m t)) := by
  induction p with
  | stay a => exact ⟨fun _ => ⟨rfl, .stay a⟩, fun h => absurd h (by decide)⟩
  | @still k m t u _ a b c ih =>
    have c' : ρ (read u) = ρ (read t) := congrArg ρ c
    constructor
    · intro h
      obtain ⟨e, q⟩ := ih.1 h
      exact ⟨c.trans e, .still q a b c'⟩
    · intro h
      obtain ⟨q0, q1⟩ := ih.2 h
      exact ⟨fun e => .still (q0 (c'.symm.trans e)) a b c',
        fun ne => .still (q1 fun e => ne (c'.trans e)) a b c'⟩
  | @turn k m t u _ a b _ ih =>
    constructor
    · intro h
      exact absurd h (Nat.succ_ne_zero k)
    · intro h
      have k0 : k = 0 := by omega
      obtain ⟨e, q⟩ := ih.1 k0
      have e' : ρ (read t) = ρ (read s) := congrArg ρ e
      exact ⟨fun eq => .still q a b (eq.trans e'.symm),
        fun ne => .turn q a b fun eq => ne (eq.trans e')⟩

/-- **Merging positions only needs a new label.** A machine plays the puzzle `W`. Another puzzle `Z`
comes from `W` by merging positions: the label `ρ` says which position of `Z` a position of `W`
becomes. Every move of `W` stays inside one merged position or becomes a move of `Z`. Every
position `p` of `Z` has a home `lift p` in `W`, the homes are joined like the positions of `Z`, and
from every position of `W` a route leads home on which the label does not change. Then the same
machine with the new label is the puzzle `Z`. -/
theorem merge {L : (I → Bool) → Prop} {read : (I → Bool) → X} {W : Puzzle X} {d : Nat}
    (T : Plays L read W d) {Z : Puzzle P} (ρ : X → P) (lift : P → X) (over : ∀ p, ρ (lift p) = p)
    (down : ∀ u v, W.move u v → ρ u = ρ v ∨ Z.move (ρ u) (ρ v))
    (up : ∀ p q, Z.move p q → W.move (lift p) (lift q)) (D : Nat)
    (home : ∀ u, ∃ j, j ≤ D ∧ Quiet W ρ u j (lift (ρ u))) :
    Plays L (fun s => ρ (read s)) Z ((2 * D + 2) * (4 * d)) := by
  -- One move of `W` between any two states that show its ends.
  have step : ∀ s t, L s → L t → W.move (read s) (read t) → ∃ m, m ≤ 4 * d ∧
      (ρ (read t) = ρ (read s) → Play L (fun s => ρ (read s)) s 0 m t) ∧
      (ρ (read t) ≠ ρ (read s) → Play L (fun s => ρ (read s)) s 1 m t) := by
    intro s t ls lt h
    obtain ⟨m, hm, play⟩ := T.quick 1 s t ls lt (.move .stay h)
    exact ⟨m, hm, (coarse ρ play).2 rfl⟩
  -- A quiet route can be played without any change of the label.
  have quiet : ∀ {u v j}, Quiet W ρ u j v → ∀ s t, L s → L t → read s = u → read t = v →
      ∃ m, m ≤ (j + 1) * (4 * d) ∧ Play L (fun s => ρ (read s)) s 0 m t := by
    intro u v j q
    induction q with
    | stay =>
      intro s t ls lt rs rt
      have same : W.Route (read s) 0 (read t) := by rw [rs, rt]; exact .stay
      obtain ⟨m, hm, play⟩ := T.quick 0 s t ls lt same
      exact ⟨m, by omega, ((coarse ρ play).1 rfl).2⟩
    | @move j v w _ h e ih =>
      intro s t ls lt rs rt
      obtain ⟨t', lt', rt'⟩ := T.shows v
      obtain ⟨m1, h1, p1⟩ := ih s t' ls lt' rs rt'
      obtain ⟨m2, h2, p2, _⟩ := step t' t lt' lt (by rw [rt', rt]; exact h)
      have p2 := p2 (by rw [rt', rt]; exact e)
      refine ⟨m1 + m2, ?_, p1.trans p2⟩
      rw [Nat.succ_mul]
      omega
  -- A route of `Z` can be played from home to home.
  have follow : ∀ {p k q}, Z.Route p k q → ∀ s, L s → read s = lift p →
      ∃ t m, L t ∧ read t = lift q ∧ m ≤ k * (4 * d) ∧ Play L (fun s => ρ (read s)) s k m t := by
    intro p k q r
    induction r with
    | stay => exact fun s ls rs => ⟨s, 0, ls, rs, Nat.zero_le _, .stay ls⟩
    | @move k q r _ h ih =>
      intro s ls rs
      obtain ⟨t, m, lt, rt, hm, play⟩ := ih s ls rs
      obtain ⟨t', lt', rt'⟩ := T.shows (lift r)
      obtain ⟨m', hm', _, p'⟩ := step t t' lt lt' (by rw [rt, rt']; exact up q r h)
      have p' := p' (by
        rw [rt, rt', over, over]
        intro e
        exact Z.changes q (e ▸ h))
      refine ⟨t', m + m', lt', rt', ?_, play.trans p'⟩
      rw [Nat.succ_mul]
      omega
  have complete : ∀ k s t, L s → L t → Z.Route (ρ (read s)) k (ρ (read t)) →
      ∃ m, m ≤ (k + 3) * ((2 * D + 2) * (4 * d)) ∧
        Play L (fun s => ρ (read s)) s k m t := by
    intro k s t ls lt route
    obtain ⟨j1, h1, q1⟩ := home (read s)
    obtain ⟨j2, h2, q2⟩ := home (read t)
    obtain ⟨s', ls', rs'⟩ := T.shows (lift (ρ (read s)))
    obtain ⟨m1, hm1, p1⟩ := quiet q1 s s' ls ls' rfl rs'
    obtain ⟨t', m2, lt', rt', hm2, p2⟩ := follow route s' ls' rs'
    obtain ⟨m3, hm3, p3⟩ := quiet q2 t t' lt lt' rfl rt'
    have all := (p1.trans p2).trans p3.symm
    rw [Nat.zero_add, Nat.add_zero] at all
    refine ⟨_, ?_, all⟩
    have b1 := Nat.mul_le_mul_right (4 * d) (Nat.succ_le_succ h1)
    have b2 := Nat.mul_le_mul_right (4 * d) (Nat.succ_le_succ h2)
    have e : (D + 1) * (4 * d) + k * (4 * d) + (D + 1) * (4 * d) =
        (D + 1 + k + (D + 1)) * (4 * d) := by
      rw [Nat.add_mul (D + 1 + k) (D + 1), Nat.add_mul (D + 1) k]
    have c : D + 1 + k + (D + 1) ≤ (k + 3) * (2 * D + 2) := by
      have c1 : k * 1 ≤ k * (2 * D + 2) := Nat.mul_le_mul_left k (by omega)
      rw [Nat.add_mul]
      omega
    have last := Nat.mul_le_mul_right (4 * d) c
    rw [← e, Nat.mul_assoc] at last
    have b1' : (j1 + 1) * (4 * d) ≤ (D + 1) * (4 * d) := b1
    have b2' : (j2 + 1) * (4 * d) ≤ (D + 1) * (4 * d) := b2
    omega
  have sound : ∀ {k m s t}, Play L (fun s => ρ (read s)) s k m t →
      Z.Route (ρ (read s)) k (ρ (read t)) := by
    intro k m s t play
    induction play with
    | stay _ => exact .stay
    | @still k _ t u _ _ _ r ih =>
      have r' : ρ (read u) = ρ (read t) := r
      rw [r']
      exact ih
    | @turn k _ t u p a b r ih =>
      have r' : ρ (read u) ≠ ρ (read t) := r
      have ne : read u ≠ read t := fun e => r' (congrArg ρ e)
      have one := (T.same 1 t u p.finish b).1 ⟨_, .turn (.stay p.finish) a b ne⟩
      have h : W.move (read t) (read u) := by
        cases one with
        | move r0 h =>
          cases r0 with
          | stay => exact h
      refine .move ih ?_
      rcases down _ _ h with e | e
      · exact absurd e.symm r'
      · exact e
  refine ⟨?_, ?_, complete⟩
  · intro p
    obtain ⟨s, ls, rs⟩ := T.shows (lift p)
    exact ⟨s, ls, by show ρ (read s) = p; rw [rs, over]⟩
  · intro k s t ls lt
    exact ⟨fun ⟨_, play⟩ => sound play, fun route =>
      let ⟨m, _, play⟩ := complete k s t ls lt route
      ⟨m, play⟩⟩

/-! ### The parts of a puzzle -/

open Classical in
/-- The parts of a puzzle can be numbered: two positions of the list have the same number exactly
when a route joins them, and no number is left out. -/
theorem number_parts {Z : Puzzle P} (undo : Z.Undoable) : ∀ l : List P,
    ∃ (c : Nat) (part : P → Nat), c ≤ l.length ∧ (∀ p, p ∈ l → part p < c) ∧
      (∀ i, i < c → ∃ p, p ∈ l ∧ part p = i) ∧
      ∀ p q, p ∈ l → q ∈ l → (part p = part q ↔ ∃ k, Z.Route p k q)
  | [] => ⟨0, fun _ => 0, Nat.le_refl _, fun _ h => absurd h (List.not_mem_nil _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨c, part, len, below, onto, joined⟩ := number_parts undo l
    by_cases old : ∃ b, b ∈ l ∧ ∃ k, Z.Route a k b
    · -- The new position belongs to a part that has a number already.
      obtain ⟨b, hb, k, ab⟩ := old
      have keep : ∀ p, p ∈ l → (if p = a then part b else part p) = part p := by
        intro p hp
        by_cases e : p = a
        · rw [if_pos e]
          subst e
          exact ((joined p b hp hb).2 ⟨k, ab⟩).symm
        · rw [if_neg e]
      have twin : ∀ p, p ∈ a :: l → ∃ p', p' ∈ l ∧ (if p = a then part b else part p) = part p' ∧
          ∃ k, Z.Route p k p' := by
        intro p hp
        by_cases e : p = a
        · rw [if_pos e]
          subst e
          exact ⟨b, hb, rfl, k, ab⟩
        · rw [if_neg e]
          exact ⟨p, (List.mem_cons.1 hp).resolve_left e, rfl, 0, .stay⟩
      refine ⟨c, fun p => if p = a then part b else part p,
        Nat.le_succ_of_le len, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨p', hp', e, _⟩ := twin p hp
        show (if p = a then part b else part p) < c
        rw [e]
        exact below p' hp'
      · intro i hi
        obtain ⟨p, hp, e⟩ := onto i hi
        exact ⟨p, List.mem_cons_of_mem _ hp, (keep p hp).trans e⟩
      · intro p q hp hq
        obtain ⟨p', hp', ep, kp, rp⟩ := twin p hp
        obtain ⟨q', hq', eq, kq, rq⟩ := twin q hq
        show (if p = a then part b else part p) = (if q = a then part b else part q) ↔ _
        rw [ep, eq, joined p' q' hp' hq']
        constructor
        · intro ⟨j, r⟩
          exact ⟨_, route_trans (route_trans rp r) (route_back undo rq)⟩
        · intro ⟨j, r⟩
          exact ⟨_, route_trans (route_trans (route_back undo rp) r) rq⟩
    · -- The new position starts a new part.
      have new : ∀ p, p ∈ l → p ≠ a := fun p hp e => old ⟨a, e ▸ hp, 0, .stay⟩
      have at_a : (if a = a then c else part a) = c := if_pos rfl
      have at_l : ∀ p, p ∈ l → (if p = a then c else part p) = part p := fun p hp =>
        if_neg (new p hp)
      refine ⟨c + 1, fun p => if p = a then c else part p, Nat.succ_le_succ len, ?_, ?_, ?_⟩
      · intro p hp
        show (if p = a then c else part p) < c + 1
        rcases List.mem_cons.1 hp with e | e
        · rw [e, at_a]; exact Nat.lt_succ_self c
        · rw [at_l p e]; exact Nat.lt_succ_of_lt (below p e)
      · intro i hi
        by_cases e : i = c
        · exact ⟨a, List.mem_cons_self _ _, at_a.trans e.symm⟩
        · obtain ⟨p, hp, h⟩ := onto i (by omega)
          exact ⟨p, List.mem_cons_of_mem _ hp, (at_l p hp).trans h⟩
      · intro p q hp hq
        show (if p = a then c else part p) = (if q = a then c else part q) ↔ _
        rcases List.mem_cons.1 hp with e | e
        · rcases List.mem_cons.1 hq with f | f
          · rw [e, f]
            exact ⟨fun _ => ⟨0, .stay⟩, fun _ => rfl⟩
          · rw [e, at_a, at_l q f]
            constructor
            · intro h
              exact absurd (below q f) (by omega)
            · intro ⟨k, r⟩
              exact absurd ⟨q, f, k, r⟩ old
        · rcases List.mem_cons.1 hq with f | f
          · rw [f, at_a, at_l p e]
            constructor
            · intro h
              exact absurd (below p e) (by omega)
            · intro ⟨k, r⟩
              exact absurd ⟨p, e, k, route_back undo r⟩ old
          · rw [at_l p e, at_l q f]
            exact joined p q e f

/-- Numbers for the parts of a puzzle on `N` positions, and one chosen position in every part. -/
structure Parts {N : Nat} (Z : Puzzle (Fin N)) where
  count : Nat
  part : Fin N → Nat
  base : Nat → Fin N
  count_le : count ≤ N
  below : ∀ p, part p < count
  base_part : ∀ i, i < count → part (base i) = i
  joined : ∀ p q, part p = part q ↔ ∃ k, Z.Route p k q

open Classical in
theorem parts_exist {N : Nat} (hN : 0 < N) {Z : Puzzle (Fin N)} (undo : Z.Undoable) :
    Nonempty (Parts Z) := by
  obtain ⟨c, part, len, below, onto, joined⟩ := number_parts undo (fins N)
  rw [fins_length] at len
  have all := fins_complete N
  refine ⟨⟨c, part, fun i => if h : ∃ p, part p = i then Classical.choose h else ⟨0, hN⟩, len,
    fun p => below p (all p), ?_, fun p q => joined p q (all p) (all q)⟩⟩
  intro i hi
  obtain ⟨p, _, e⟩ := onto i hi
  have h : ∃ p, part p = i := ⟨p, e⟩
  show part (if h : ∃ p, part p = i then Classical.choose h else ⟨0, hN⟩) = i
  rw [dif_pos h]
  exact Classical.choose_spec h

/-! ### One atlas for all puzzles with equally many parts -/

/-- A page of the atlas is a setting `y` with one switch for every pair of positions. A place is a
page together with a position. -/
abbrev Place (N : Nat) := (Fin (pairs N) → Bool) × Fin N

noncomputable instance placeListed (N : Nat) : Listed (Place N) where
  all := (settings (fins (pairs N))).bind fun y => (fins N).map fun p => (y, p)
  complete u := List.mem_bind.2 ⟨u.1, mem_settings _ _ fun i _ => fins_complete _ i,
    List.mem_map.2 ⟨u.2, fins_complete _ _, rfl⟩⟩

section Atlas

variable {N : Nat} (parts : (y : Fin (pairs N) → Bool) → Parts (wired N y)) (c : Nat)

/-- The number of the part in which a place lies. All places on pages whose puzzle does not have
`c` parts count as part 0. -/
def room (u : Place N) : Nat := if (parts u.1).count = c then (parts u.1).part u.2 else 0

/-- The doors are the chosen positions of the parts. On a page whose puzzle does not have `c` parts
every place is a door. -/
def Door (u : Place N) : Prop :=
  (parts u.1).count = c → (parts u.1).base ((parts u.1).part u.2) = u.2

/-- The atlas for puzzles with `c` parts. On every page one can move as in the puzzle on that page.
And one can go from any door to any other door with the same part number, on whichever page it
is. -/
def atlas : Puzzle (Place N) where
  move u v := u ≠ v ∧ ((u.1 = v.1 ∧ (wired N u.1).move u.2 v.2) ∨
    (Door parts c u ∧ Door parts c v ∧ room parts c u = room parts c v))
  changes _ h := h.1 rfl

theorem atlas_undoable : (atlas parts c).Undoable := by
  intro u v ⟨ne, h⟩
  refine ⟨fun e => ne e.symm, ?_⟩
  rcases h with ⟨e, m⟩ | ⟨a, b, r⟩
  · refine Or.inl ⟨e.symm, ?_⟩
    rw [← e]
    exact wired_undoable N _ _ _ m
  · exact Or.inr ⟨b, a, r.symm⟩

theorem bound {A : Type} {f : A → Nat → Prop} (h : ∀ a, ∃ j, f a j) : ∀ l : List A,
    ∃ D, ∀ a, a ∈ l → ∃ j, j ≤ D ∧ f a j
  | [] => ⟨0, fun _ ha => absurd ha (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨D, hD⟩ := bound h l
    obtain ⟨i, hi⟩ := h a
    refine ⟨max i D, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with e | e
    · rw [e]
      exact ⟨i, Nat.le_max_left _ _, hi⟩
    · obtain ⟨j, hj, fj⟩ := hD b e
      exact ⟨j, Nat.le_trans hj (Nat.le_max_right _ _), fj⟩

open Classical in
/-- **Every page of the atlas is one label.** A machine that plays the atlas for puzzles with `c`
parts is every puzzle with `c` parts, each with its own label. -/
theorem atlas_page {L : (I → Bool) → Prop} {read : (I → Bool) → Place N} {d : Nat}
    (T : Plays L read (atlas parts c) d) (z : Fin (pairs N) → Bool) (hz : (parts z).count = c) :
    ∃ (label : (I → Bool) → Fin N) (e : Nat), Plays L label (wired N z) e := by
  -- The label shows the position on the page `z`, and on other pages the door of the same part.
  let ρ : Place N → Fin N := fun u =>
    if u.1 = z then u.2 else (parts z).base (room parts c u)
  have on : ∀ p, ρ (z, p) = p := fun p => if_pos rfl
  have off : ∀ {y p}, y ≠ z → ρ (y, p) = (parts z).base (room parts c (y, p)) := fun h => if_neg h
  have room_z : ∀ p, room parts c (z, p) = (parts z).part p := fun p => if_pos hz
  have room_lt : ∀ u, room parts c u < (parts z).count := by
    intro u
    unfold room
    by_cases g : (parts u.1).count = c
    · rw [if_pos g, hz, ← g]
      exact (parts u.1).below _
    · rw [if_neg g]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((parts z).below u.2)
  -- On every door the label is the door of `z` with the same number.
  have at_door : ∀ u, Door parts c u → ρ u = (parts z).base (room parts c u) := by
    intro u hu
    by_cases e : u.1 = z
    · have e' : u = (z, u.2) := by rw [← e]
      have hu' := hu (by rw [e]; exact hz)
      rw [e] at hu'
      rw [e', on, room_z]
      exact hu'.symm
    · exact if_neg e
  have inside : ∀ {y p q}, (wired N y).move p q → room parts c (y, p) = room parts c (y, q) := by
    intro y p q m
    unfold room
    by_cases g : (parts y).count = c
    · rw [if_pos g, if_pos g]
      exact ((parts y).joined p q).2 ⟨1, .move .stay m⟩
    · rw [if_neg g, if_neg g]
  have down : ∀ u v, (atlas parts c).move u v → ρ u = ρ v ∨ (wired N z).move (ρ u) (ρ v) := by
    intro u v ⟨_, h⟩
    rcases h with ⟨e, m⟩ | ⟨hu, hv, r⟩
    · obtain ⟨y, p⟩ := u
      obtain ⟨y', q⟩ := v
      have e' : y = y' := e
      subst e'
      by_cases yz : y = z
      · subst yz
        rw [on, on]
        exact Or.inr m
      · rw [off yz, off yz, inside m]
        exact Or.inl rfl
    · exact Or.inl (by rw [at_door u hu, at_door v hv, r])
  have up : ∀ p q, (wired N z).move p q → (atlas parts c).move (z, p) (z, q) := by
    intro p q m
    refine ⟨fun e => ?_, Or.inl ⟨rfl, m⟩⟩
    exact m.1 (congrArg Prod.snd e)
  -- The doors of the page `z`.
  have door_z : ∀ i, i < (parts z).count → Door parts c (z, (parts z).base i) := by
    intro i hi _
    show (parts z).base ((parts z).part ((parts z).base i)) = (parts z).base i
    rw [(parts z).base_part i hi]
  have home : ∀ u, ∃ j, Quiet (atlas parts c) ρ u j (z, ρ u) := by
    intro u
    by_cases e : u.1 = z
    · have e' : (z, ρ u) = u := by
        show (z, if u.1 = z then u.2 else (parts z).base (room parts c u)) = u
        rw [if_pos e, ← e]
      rw [e']
      exact ⟨0, .stay⟩
    · obtain ⟨y, p⟩ := u
      have yz : y ≠ z := e
      -- From a door one step leads to the page `z`.
      have last : ∀ q, Door parts c (y, q) → room parts c (y, q) = room parts c (y, p) →
          (atlas parts c).move (y, q) (z, ρ (y, p)) ∧ ρ (z, ρ (y, p)) = ρ (y, q) := by
        intro q hq r
        have goal : ρ (y, p) = (parts z).base (room parts c (y, p)) := off yz
        have lt := room_lt (y, p)
        constructor
        · refine ⟨fun e => yz (congrArg Prod.fst e), Or.inr ⟨hq, ?_, ?_⟩⟩
          · rw [goal]
            exact door_z _ lt
          · rw [r, room_z, goal, (parts z).base_part _ lt]
        · rw [on, goal, off yz, r]
      by_cases g : (parts y).count = c
      · -- Walk to the door of the part, then step to the page `z`.
        have hb := (parts y).base_part ((parts y).part p) ((parts y).below p)
        obtain ⟨k, route⟩ := ((parts y).joined p ((parts y).base ((parts y).part p))).1 hb.symm
        have walk : ∀ {k q}, (wired N y).Route p k q →
            Quiet (atlas parts c) ρ (y, p) k (y, q) := by
          intro k q route
          induction route with
          | stay => exact .stay
          | @move k q r _ m ih =>
            refine .move ih ⟨fun e => m.1 (congrArg Prod.snd e), Or.inl ⟨rfl, m⟩⟩ ?_
            rw [off yz, off yz, inside m]
        have door : Door parts c (y, (parts y).base ((parts y).part p)) := by
          intro _
          show (parts y).base ((parts y).part ((parts y).base ((parts y).part p))) = _
          rw [hb]
        have same : room parts c (y, (parts y).base ((parts y).part p)) =
            room parts c (y, p) := by
          unfold room
          rw [if_pos g, if_pos g]
          exact hb
        obtain ⟨m, e⟩ := last _ door same
        exact ⟨k + 1, .move (walk route) m e⟩
      · obtain ⟨m, e⟩ := last p (fun h => absurd h g) rfl
        exact ⟨0 + 1, .move .stay m e⟩
  obtain ⟨D, hD⟩ := bound home Listed.all
  exact ⟨fun s => ρ (read s), _, merge T ρ (fun p => (z, p)) on down up D fun u =>
    hD u (Listed.complete u)⟩

end Atlas

/-! ### The main theorems -/

/-- Every position can be reached from every other position. -/
def Connected (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- **One machine is every connected puzzle.** Let `N` be at least 1. There is one machine without
any switch, with rules that name at most three pieces each, that is every connected puzzle on `N`
positions whose moves can be undone. Only the label changes, which tells what position every state
shows. -/
theorem one_machine (N : Nat) (hN : 0 < N) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)), Short F ∧
      ∀ Z : Puzzle (Fin N), Z.Undoable → Connected Z →
        ∃ (label : (K → Bool) → Fin N) (d : Nat), Plays (Meets F) label Z d := by
  let parts : (y : Fin (pairs N) → Bool) → Parts (wired N y) := fun y =>
    Classical.choice (parts_exist hN (wired_undoable N y))
  obtain ⟨K, listed, F, read, d, short, plays⟩ :=
    (machine_iff_undoable (Place N) (fun _ => false, ⟨0, hN⟩) (atlas parts 1)).1
      (atlas_undoable parts 1)
  refine ⟨K, listed, F, short, fun Z undo conn => ?_⟩
  obtain ⟨z, hz⟩ := wired_all (Nat.le_refl _) Z undo
  subst hz
  have one : (parts z).count = 1 := by
    have b0 := (parts z).below ⟨0, hN⟩
    apply Classical.byContradiction
    intro ne
    have two : 1 < (parts z).count := by omega
    have h0 := (parts z).base_part 0 (by omega)
    have h1 := (parts z).base_part 1 two
    have same := ((parts z).joined ((parts z).base 0) ((parts z).base 1)).2 (conn _ _)
    omega
  exact atlas_page parts 1 plays z one

/-- The puzzle in which the positions `0` to `i` are joined with each other and every other position
stands alone. -/
def clump (N i : Nat) : Puzzle (Fin N) where
  move p q := p ≠ q ∧ p.val ≤ i ∧ q.val ≤ i
  changes _ h := h.1 rfl

theorem clump_undoable (N i : Nat) : (clump N i).Undoable :=
  fun _ _ h => ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩

theorem clump_route {N i k : Nat} {p q : Fin N} (r : (clump N i).Route p k q) :
    p = q ∨ (p.val ≤ i ∧ q.val ≤ i) := by
  induction r with
  | stay => exact Or.inl rfl
  | move _ m ih =>
    rcases ih with e | e
    · exact Or.inr ⟨e ▸ m.2.1, m.2.2⟩
    · exact Or.inr ⟨e.1, m.2.2⟩

/-- A play is a play for every other label as well. -/
theorem reread {L : (I → Bool) → Prop} {read : (I → Bool) → P} (label : (I → Bool) → V)
    {s t : I → Bool} {k m : Nat} (p : Play L read s k m t) : ∃ k', Play L label s k' m t := by
  induction p with
  | stay a => exact ⟨0, .stay a⟩
  | @still _ _ t u _ a b _ ih =>
    obtain ⟨k', q⟩ := ih
    by_cases e : label u = label t
    · exact ⟨k', .still q a b e⟩
    · exact ⟨k' + 1, .turn q a b e⟩
  | @turn _ _ t u _ a b _ ih =>
    obtain ⟨k', q⟩ := ih
    by_cases e : label u = label t
    · exact ⟨k', .still q a b e⟩
    · exact ⟨k' + 1, .turn q a b e⟩

/-- No machine is both `clump N i` and `clump N j`, whatever the two labels are. The first puzzle
has more parts than the second. -/
theorem clump_differ {N i j : Nat} (ij : i < j) (jN : j < N) {L : (I → Bool) → Prop}
    {read label : (I → Bool) → Fin N} {d e : Nat} (T : Plays L read (clump N i) d)
    (U : Plays L label (clump N j) e) : False := by
  -- One state for every position from `i` on.
  have pick : ∀ x, ∃ s, L s ∧ (x < N - i → (read s).val = i + x) := by
    intro x
    by_cases h : x < N - i
    · obtain ⟨s, ls, rs⟩ := T.shows ⟨i + x, by omega⟩
      exact ⟨s, ls, fun _ => congrArg Fin.val rs⟩
    · obtain ⟨s, ls, _⟩ := T.shows ⟨0, by omega⟩
      exact ⟨s, ls, fun h' => absurd h' h⟩
  -- States for different positions are never joined, so their labels lie in different parts.
  have le := pigeonhole
    (fits := fun x b => x < N - i ∧ ∃ s, L s ∧ (read s).val = i + x ∧ max (label s).val j = j + b)
    (by
      intro x x' b ⟨_, s, ls, rs, bs⟩ ⟨_, t, lt, rt, bt⟩
      have route : ∃ k, (clump N j).Route (label s) k (label t) := by
        by_cases same : label s = label t
        · exact ⟨0, same ▸ .stay⟩
        · have ne : (label s).val ≠ (label t).val := fun e => same (Fin.ext e)
          exact ⟨0 + 1, .move .stay ⟨same, by omega, by omega⟩⟩
      obtain ⟨k, r⟩ := route
      obtain ⟨m, play⟩ := (U.same k s t ls lt).2 r
      obtain ⟨k', play'⟩ := reread read play
      rcases clump_route ((T.same k' s t ls lt).1 ⟨m, play'⟩) with e | e
      · have := congrArg Fin.val e
        omega
      · omega)
    (List.range (N - i)) (List.range (N - j)) (List.nodup_range _) (by
      intro x hx
      have hx' := List.mem_range.1 hx
      obtain ⟨s, ls, rs⟩ := pick x
      have lab := (label s).isLt
      exact ⟨max (label s).val j - j, List.mem_range.2 (by omega), hx', s, ls, rs hx', by omega⟩)
  rw [List.length_range, List.length_range] at le
  omega

/-- **Switches are needed even with free labels.** Take any machine with switches and any legal
states for each setting. The label may be chosen anew for every puzzle. If every puzzle on `N`
positions whose moves can be undone is played with some setting and some label, then `N` is at most
`2 ^ n`, where `n` is the number of switches. -/
theorem labels_need_switches (N : Nat) [Listed S] (L : (S → Bool) → (I → Bool) → Prop)
    (plays : ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ (σ : S → Bool) (label : (I → Bool) → Fin N)
      (d : Nat), Plays (L σ) label Z d) : N ≤ 2 ^ size S := by
  have le := pigeonhole
    (fits := fun i σ => i < N ∧ ∃ (label : (I → Bool) → Fin N) (d : Nat),
      Plays (L σ) label (clump N i) d)
    (by
      intro i j σ ⟨hi, r, d, T⟩ ⟨hj, r', d', U⟩
      by_cases a : i < j
      · exact (clump_differ a hj T U).elim
      · by_cases b : j < i
        · exact (clump_differ b hi U T).elim
        · omega)
    (List.range N) (settings Listed.all) (List.nodup_range N) (by
      intro i hi
      obtain ⟨σ, label, d, h⟩ := plays (clump N i) (clump_undoable N i)
      exact ⟨σ, mem_settings _ _ fun s _ => Listed.complete s, List.mem_range.1 hi, label, d, h⟩)
  rw [List.length_range, settings_length] at le
  exact le

open Classical in
/-- **The exact number of switches with free labels.** Let `N` be at least 1. The label on the
window may be chosen anew for every puzzle. A box with `n` two-position switches that is every
puzzle on `N` positions whose moves can be undone exists if and only if `N` is at most `2 ^ n`. The
switches only tell how many parts the puzzle has. -/
theorem free_labels (N n : Nat) (hN : 0 < N) :
    (∃ (K : Type) (_ : Listed K) (F : List (Rule (Fin n ⊕ K))), Short F ∧
      ∀ Z : Puzzle (Fin N), Z.Undoable → ∃ (σ : Fin n → Bool) (label : (K → Bool) → Fin N)
        (d : Nat), Plays (Setting F σ) label Z d) ↔ N ≤ 2 ^ n := by
  constructor
  · intro ⟨K, _, F, _, plays⟩
    have h := labels_need_switches N (Setting F) plays
    rw [size_fin] at h
    exact h
  · intro h
    let parts : (y : Fin (pairs N) → Bool) → Parts (wired N y) := fun y =>
      Classical.choice (parts_exist hN (wired_undoable N y))
    -- The switches give the number of parts, less one, in binary digits.
    let number : (Fin n → Bool) → Nat := fun σ =>
      if c : ∃ i : Fin (2 ^ n), bits n i = σ then (Classical.choose c).val else 0
    obtain ⟨K, listed, F, read, d, short, plays⟩ := box_for_family
      (S := Fin n) (⟨fun _ => false, ⟨0, hN⟩⟩ : Place N)
      (fun σ => atlas parts (number σ + 1)) fun σ => atlas_undoable parts _
    refine ⟨K, listed, F, short, fun Z undo => ?_⟩
    obtain ⟨z, hz⟩ := wired_all (Nat.le_refl _) Z undo
    subst hz
    have some_part := (parts z).below ⟨0, hN⟩
    have few := (parts z).count_le
    have lt : (parts z).count - 1 < 2 ^ n := by omega
    have c : ∃ i : Fin (2 ^ n), bits n i = bits n ⟨(parts z).count - 1, lt⟩ := ⟨_, rfl⟩
    have num : number (bits n ⟨(parts z).count - 1, lt⟩) = (parts z).count - 1 := by
      have e : number (bits n ⟨(parts z).count - 1, lt⟩) = (Classical.choose c).val := dif_pos c
      rw [e, bits_inj n (Classical.choose_spec c)]
    obtain ⟨label, e, h⟩ := atlas_page parts _ (plays (bits n ⟨(parts z).count - 1, lt⟩)) z
      (by rw [num]; omega)
    exact ⟨_, label, e, h⟩

end FreeLabels

#print axioms FreeLabels.merge
#print axioms FreeLabels.one_machine
#print axioms FreeLabels.labels_need_switches
#print axioms FreeLabels.free_labels
