-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace TakeApart
open Motion

variable {n : Nat}

/-! ### The box of a lawful puzzle -/

/-- Collection number `r`, read from the binary digits of `r`. -/
def pick : (n : Nat) → Nat → Out (Fin n)
  | 0, _ => fun i => i.elim0
  | n + 1, r => fun i => Fin.cases (r % 2 == 1) (fun i => pick n (r / 2) i) i

theorem pick_onto : ∀ {n : Nat} (S : Out (Fin n)), ∃ r, r < 2 ^ n ∧ pick n r = S
  | 0, _ => ⟨0, Nat.one_pos, funext fun i => i.elim0⟩
  | n + 1, S => by
    obtain ⟨r, lt, e⟩ := pick_onto fun i => S i.succ
    refine ⟨2 * r + if S 0 then 1 else 0, by rw [Nat.pow_succ]; split <;> omega,
      funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · show ((2 * r + if S 0 then 1 else 0) % 2 == 1) = S 0
      cases S 0
      · have : (2 * r + 0) % 2 = 0 := by omega
        simp [this]
      · have : (2 * r + 1) % 2 = 1 := by omega
        simp [this]
    · show pick n ((2 * r + if S 0 then 1 else 0) / 2) i = S i.succ
      have : (2 * r + if S 0 then 1 else 0) / 2 = r := by split <;> omega
      rw [this, e]

/-- The lane of bar `l` for collection number `r`. -/
def lane (n : Nat) (l : Fin n) (r : Nat) : Int := 2 * ((2 ^ n * l.val + r : Nat) : Int)

theorem lane_in (l : Fin n) {r : Nat} (h : r < 2 ^ n) :
    0 ≤ lane n l r ∧ lane n l r ≤ 2 * ((2 ^ n * n : Nat) : Int) := by
  have : 2 ^ n * (l.val + 1) ≤ 2 ^ n * n := Nat.mul_le_mul_left _ l.isLt
  rw [Nat.mul_succ] at this
  unfold lane
  omega

theorem lane_inj {l l' : Fin n} {r r' : Nat} (h : r < 2 ^ n) (h' : r' < 2 ^ n)
    (e : lane n l r = lane n l' r') : l = l' ∧ r = r' := by
  have e : 2 ^ n * l.val + r = 2 ^ n * l'.val + r' := by unfold lane at e; omega
  have q := congrArg (· / 2 ^ n) e
  simp only [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt h, Nat.div_eq_of_lt h',
    Nat.add_zero] at q
  refine ⟨Fin.ext q, ?_⟩
  rw [q] at e
  omega

/-- The plan of a puzzle. Bar `l` has one lane for every collection. The bars of this collection
have a tooth in the lane. The lane is shut if the puzzle doesn't let part `l` leave then. -/
def planOf (Z : Puzzle (Out (Fin n))) : Plan n where
  long := 2 * ((2 ^ n * n : Nat) : Int) + 1
  play := 2 * ((2 ^ n - 1 : Nat) : Int)
  pin i := lane n i 0
  tooth i x := ∃ l r, r < 2 ^ n ∧ x = lane n l r ∧ i ≠ l ∧ pick n r i = true
  shut x := ∃ l r, r < 2 ^ n ∧ x = lane n l r ∧
    ¬ (pick n r l = false ∧ Z.move (pick n r) (add (pick n r) l))
  long_pos := by omega
  play_pos := by omega
  pin_even i := by show lane n i 0 % 2 = 0; unfold lane; omega
  pin_in i := by
    have := lane_in i (Nat.two_pow_pos n)
    show 0 ≤ lane n i 0 ∧ lane n i 0 ≤ _
    omega
  tooth_even i x := by
    intro ⟨l, r, _, e, _⟩
    unfold lane at e; omega
  tooth_in i x := by
    intro ⟨l, r, h, e, _⟩
    have := lane_in l h
    omega

theorem plan_leaves {Z : Puzzle (Out (Fin n))} (law : Lawful Z) {S : Out (Fin n)} {j : Fin n}
    (c : S j = false) : (planOf Z).Leaves S j ↔ Z.move S (add S j) := by
  have pos := Nat.two_pow_pos n
  have shift : ∀ r : Nat, lane n j 0 + 2 * (r : Int) = lane n j r := fun r => by
    unfold lane; omega
  rw [leaves_iff]
  constructor
  · intro ⟨s, h0, h1, h2, open', free⟩
    have h1 : s ≤ 2 * ((2 ^ n - 1 : Nat) : Int) := h1
    obtain ⟨r, e⟩ : ∃ r : Nat, s = 2 * (r : Int) := ⟨(s / 2).toNat, by
      have := Int.toNat_of_nonneg (show 0 ≤ s / 2 by omega)
      omega⟩
    subst e
    have lt : r < 2 ^ n := by omega
    have e : (planOf Z).pin j + 2 * (r : Int) = lane n j r := shift r
    rw [e] at open' free
    have ok : pick n r j = false ∧ Z.move (pick n r) (add (pick n r) j) :=
      Classical.byContradiction fun h => open' ⟨j, r, lt, rfl, h⟩
    have sub : Sub (pick n r) S := fun i t => by
      by_cases ij : i = j
      · rw [ij, ok.1] at t; cases t
      · cases o : S i
        · exact absurd ⟨j, r, lt, rfl, ij, t⟩ (free i ij o)
        · rfl
    have e1 : plus (pick n r) S = S := by rw [plus_comm]; exact plus_eq sub
    have e2 : plus (add (pick n r) j) S = add S j := by
      funext i
      have := congrFun e1 i
      simp only [plus, add] at this ⊢
      cases a : S i <;> cases b : pick n r i <;> simp_all
    have := law.more _ _ S ok.2 (by
      rw [e1, e2]; intro e
      have := congrFun e j
      simp [add, c] at this)
    rwa [e1, e2] at this
  · intro m
    obtain ⟨r, lt, e⟩ := pick_onto S
    have e' : (planOf Z).pin j + 2 * (r : Int) = lane n j r := shift r
    refine ⟨2 * (r : Int), by omega, ?_, by omega, ?_, ?_⟩
    · show _ ≤ 2 * ((2 ^ n - 1 : Nat) : Int)
      omega
    · rw [e']
      intro ⟨l, r', lt', same, no⟩
      obtain ⟨a, b⟩ := lane_inj lt lt' same
      subst a; subst b
      rw [e] at no
      exact no ⟨c, m⟩
    · rw [e']
      intro i _ o ⟨l, r', lt', same, _, t⟩
      obtain ⟨a, b⟩ := lane_inj lt lt' same
      subst b
      rw [e, o] at t; cases t

/-- Whether bar `j` can come out doesn't depend on where `j` is noted. -/
theorem leaves_same {D : Plan n} {S S' : Out (Fin n)} {j : Fin n} (d : ∀ i, i ≠ j → S' i = S i) :
    D.Leaves S j → D.Leaves S' j := by
  rw [leaves_iff, leaves_iff]
  exact fun ⟨s, h0, h1, h2, h3, h4⟩ => ⟨s, h0, h1, h2, h3, fun i ne o => h4 i ne (d i ne ▸ o)⟩

/-- **The box plays the puzzle.** -/
theorem plan_is {Z : Puzzle (Out (Fin n))} (law : Lawful Z) (single : Single Z) :
    (planOf Z).mech.Is Z := by
  have up : ∀ {S S' : Out (Fin n)} {j}, Differ j S S' → S j = false → S' = add S j := by
    intro S S' j d c
    funext i
    by_cases e : i = j
    · subst e; simp [add, (sub_of_differ d c).2]
    · simp [add, e, d.2 i e]
  have iff : ∀ S S', (planOf Z).mech.step S S' ↔ Z.move S S' := by
    intro S S'
    have one : ∀ {S S' : Out (Fin n)} {j}, Differ j S S' → S j = false →
        ((planOf Z).Leaves S j ↔ Z.move S S') := fun d c => by
      rw [up d c]; exact plan_leaves law c
    have two : ∀ {j}, Differ j S S' → ((planOf Z).Leaves S j ↔ Z.move S S') := by
      intro j d
      cases c : S j
      · exact one d c
      · have c' : S' j = false := by
          have := d.1; rw [c] at this
          cases e : S' j <;> simp_all
        have d' : Differ j S' S := ⟨fun e => d.1 e.symm, fun i h => (d.2 i h).symm⟩
        exact ⟨fun l => law.back _ _ ((one d' c').1 (leaves_same d.2 l)),
          fun m => leaves_same d'.2 ((one d' c').2 (law.back _ _ m))⟩
    constructor
    · intro ⟨j, d, l⟩; exact (two d).1 l
    · intro m
      obtain ⟨j, d⟩ := single _ _ m
      exact ⟨j, d, (two d).2 m⟩
  have : (planOf Z).mech = Z.mech := by
    unfold Plan.mech Puzzle.mech
    have e : (planOf Z).mech.step = Z.move := funext fun S => funext fun S' => propext (iff S S')
    exact congrArg (fun st => (⟨Out (Fin n), st, id⟩ : Mech (Out (Fin n)))) e
  rw [this]
  exact Mech.is_iff.2 (Alike.refl _)

/-- Bars in such a box only block. -/
def Plan.blocks (D : Plan n) : Blocks D.mech where
  take T S := plus S T
  look _ _ := rfl
  gone _ _ h := plus_eq h
  step T S S' := by
    intro ⟨j, d, l⟩
    by_cases e : plus S T = plus S' T
    · exact .inl e
    · refine .inr ⟨j, ⟨fun e' => e (funext fun i => ?_), fun i ne => ?_⟩, ?_⟩
      · by_cases ij : i = j
        · rw [ij]; exact e'.symm
        · simp [plus, d.2 i ij]
      · simp [plus, d.2 i ne]
      · rw [leaves_iff] at l ⊢
        obtain ⟨s, h0, h1, h2, h3, h4⟩ := l
        refine ⟨s, h0, h1, h2, h3, fun i ne o => h4 i ne ?_⟩
        cases c : S i
        · rfl
        · simp [plus, c] at o

theorem Plan.fair (D : Plan n) : D.mech.Fair := fun _ _ ⟨j, d, l⟩ =>
  ⟨j, ⟨fun e => d.1 e.symm, fun i h => (d.2 i h).symm⟩, leaves_same d.2 l⟩

/-! ### Every part is one piece -/

/-- A way through the cubes of a solid, from cube to neighboring cube. -/
inductive Way (s : Solid) (a b c : Int) : Int → Int → Int → Prop
  | here : s a b c → Way s a b c a b c
  | next {x y z x' y' z'} : Way s a b c x y z →
      (((x' = x + 1 ∨ x' = x - 1) ∧ y' = y ∧ z' = z) ∨
       (x' = x ∧ (y' = y + 1 ∨ y' = y - 1) ∧ z' = z) ∨
       (x' = x ∧ y' = y ∧ (z' = z + 1 ∨ z' = z - 1))) →
      s x' y' z' → Way s a b c x' y' z'

/-- The solid is one connected piece. -/
def OnePiece (s : Solid) : Prop := ∃ a b c, s a b c ∧ ∀ x y z, s x y z → Way s a b c x y z

section pieces

variable {s : Solid} {a b c : Int}

theorem way_x {x x' y z : Int} (w : Way s a b c x y z)
    (h : ∀ t, (x ≤ t ∧ t ≤ x') ∨ (x' ≤ t ∧ t ≤ x) → s t y z) : Way s a b c x' y z :=
  along (fun t => Way s a b c t y z) (fun t => s t y z) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem way_y {x y y' z : Int} (w : Way s a b c x y z)
    (h : ∀ t, (y ≤ t ∧ t ≤ y') ∨ (y' ≤ t ∧ t ≤ y) → s x t z) : Way s a b c x y' z :=
  along (fun t => Way s a b c x t z) (fun t => s x t z) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem way_z {x y z z' : Int} (w : Way s a b c x y z)
    (h : ∀ t, (z ≤ t ∧ t ≤ z') ∨ (z' ≤ t ∧ t ≤ z) → s x y t) : Way s a b c x y z' :=
  along (fun t => Way s a b c x y t) (fun t => s x y t) (fun _ r c => .next r (by omega) c)
    (fun _ r c => .next r (by omega) c) w h

theorem bar_piece (D : Plan n) (i : Fin n) : OnePiece (D.bar i) := by
  have l := D.long_pos
  have core : ∀ x, 0 ≤ x → x ≤ D.long → D.bar i x 0 i.val := fun x h0 h1 =>
    ⟨rfl, .inl ⟨rfl, h0, h1⟩⟩
  refine ⟨0, 0, i.val, core 0 (by omega) (by omega), fun x y z h => ?_⟩
  have to : ∀ x, 0 ≤ x → x ≤ D.long → Way (D.bar i) 0 0 i.val x 0 i.val := fun x h0 h1 =>
    way_x (.here (core 0 (by omega) (by omega))) fun t _ => core t (by omega) (by omega)
  have ⟨hz, h'⟩ := h
  subst hz
  rcases h' with ⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, t⟩
  · exact to x h0 h1
  · exact .next (to _ (D.pin_in i).1 (D.pin_in i).2) (by omega) h
  · exact .next (to _ (D.tooth_in i x t).1 (D.tooth_in i x t).2) (by omega) h

theorem box_piece (D : Plan n) : OnePiece D.box := by
  have l := D.long_pos
  have p := D.play_pos
  have back : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n → D.box x (-5) z :=
    fun x z _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inl rfl))⟩
  have toBack : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n →
      Way D.box (-1) (-5) (-2) x (-5) z := fun x z h0 h1 h2 h3 =>
    way_x (way_z (.here (back _ _ (by omega) (by omega) (by omega) (by omega)))
      fun t _ => back _ _ (by omega) (by omega) (by omega) (by omega))
      fun t _ => back _ _ (by omega) (by omega) (by omega) (by omega)
  have floor : ∀ x y : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -5 ≤ y → y ≤ 4 → D.box x y (-2) :=
    fun x y _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inr (.inl rfl))))⟩
  have front : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n → D.box x 4 z :=
    fun x z _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inl rfl)))⟩
  have toFront : ∀ x z : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -2 ≤ z → z ≤ n →
      Way D.box (-1) (-5) (-2) x 4 z := fun x z h0 h1 h2 h3 =>
    way_z (way_y (toBack x (-2) h0 h1 (by omega) (by omega))
      fun t _ => floor _ _ h0 h1 (by omega) (by omega))
      fun t _ => front _ _ h0 h1 (by omega) (by omega)
  have roof : ∀ x y : Int, -1 ≤ x → x ≤ D.long + D.play + 1 → -5 ≤ y → y ≤ 0 → D.box x y n :=
    fun x y _ _ _ _ => .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by omega⟩)))))⟩
  have toRoof : ∀ x : Int, -1 ≤ x → x ≤ D.long + D.play + 1 →
      Way D.box (-1) (-5) (-2) x 0 n := fun x h0 h1 =>
    way_y (toBack x n h0 h1 (by omega) (by omega)) fun t _ => roof _ _ h0 h1 (by omega) (by omega)
  refine ⟨-1, -5, -2, back _ _ (by omega) (by omega) (by omega) (by omega), fun x y z h => ?_⟩
  have h' := h
  rcases h' with ⟨x0, x1, y0, y1, z0, z1, c⟩ | ⟨rfl, rfl, x0, x1, _⟩
  · rcases c with e | e | e | e | e | ⟨e, y2⟩ | ⟨e, z2, o⟩ | ⟨e, o⟩
    · exact way_y (toBack x z x0 x1 z0 z1) fun t _ =>
        .inl ⟨x0, x1, by omega, by omega, z0, z1, .inl e⟩
    · exact way_y (toBack x z x0 x1 z0 z1) fun t _ =>
        .inl ⟨x0, x1, by omega, by omega, z0, z1, .inr (.inl e)⟩
    · subst e; exact toBack x z x0 x1 z0 z1
    · subst e; exact toFront x z x0 x1 z0 z1
    · subst e
      exact way_y (toBack x _ x0 x1 z0 z1) fun t _ => floor _ _ x0 x1 (by omega) (by omega)
    · subst e
      exact way_y (toBack x _ x0 x1 z0 z1) fun t _ => roof _ _ x0 x1 (by omega) (by omega)
    · subst e
      have slat : ∀ t : Int, 0 ≤ t → t ≤ n → D.box x 1 t := fun t _ _ =>
        .inl ⟨x0, x1, by omega, by omega, by omega, by omega,
          .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, o⟩))))))⟩
      exact way_z (.next (toRoof x x0 x1) (by omega) (slat n (by omega) (by omega)))
        fun t _ => slat t (by omega) (by omega)
    · subst e; exact .next (toFront x z x0 x1 z0 z1) (by omega) h
  · exact .next (toRoof x (by omega) (by omega)) (by omega) h

end pieces

/-! ### The theorem -/

/-- **Exactly the lawful puzzles.** Take a puzzle on the sets of parts that are out, where a move
takes out one of `n` parts or puts one back. These three say the same.

1. The puzzle keeps the law: moves can be taken back, and they stay possible when more parts are out.
2. Some loose parts in some space show this puzzle. Any shapes, motions, inner places and hidden
   parts are allowed.
3. A box with `n` straight bars shows it. The box and every bar are connected solids made of unit
   cubes, and the bars slide. They all fit in at home. One bar moves at a time, all the way. -/
theorem take_apart_iff (Z : Puzzle (Out (Fin n))) (single : Single Z) :
    (Lawful Z ↔ ∃ K : Kit (Fin n), K.mech.Is Z) ∧
    (Lawful Z ↔ ∃ D : Plan n, OnePiece D.box ∧ (∀ i, OnePiece (D.bar i)) ∧
      (∀ S i, D.Room S i 0 0 0) ∧ D.mech.Is Z) :=
  ⟨⟨fun law => ⟨pairKit Z law, pair_is single⟩, fun ⟨_, h⟩ => kit_lawful h⟩,
    ⟨fun law => ⟨planOf Z, box_piece _, bar_piece _, fun _ _ => home_room, plan_is law single⟩,
      fun ⟨D, _, _, _, h⟩ => lawful_of_blocks D.blocks D.fair h⟩⟩

/-! ### A part that helps -/

/-- A key and a bolt. The bolt has a place halfway. It gets there only while the key is out. From
there it comes out only while the key is in, because the key pushes it. -/
def helper : Mech (Out Bool) where
  State := Bool × Fin 3
  step a b := (a.2 = b.2 ∧ a.1 ≠ b.1) ∨
    (a.1 = true ∧ b.1 = true ∧ ((a.2 = 0 ∧ b.2 = 1) ∨ (a.2 = 1 ∧ b.2 = 0))) ∨
    (a.1 = false ∧ b.1 = false ∧ ((a.2 = 1 ∧ b.2 = 2) ∨ (a.2 = 2 ∧ b.2 = 1)))
  look a i := if i then a.2 == 2 else a.1

/-- **With a helper a part must go back in.** Every step of `helper` can be taken back, and the bolt
comes out with three moves. But once the key is out, the bolt can't come out unless the key goes back
in. So `never_back` needs parts that only block. -/
theorem must_go_back : helper.Fair ∧ helper.Play (false, 0) 3 (false, 2) ∧
    ∀ k t, (stayOut helper fun i => !i).Play (true, 0) k t → helper.look t true = false := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    rcases h with h | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact .inl ⟨h.1.symm, h.2.symm⟩
    · exact .inr (.inl ⟨h2, h1, h.symm.imp And.symm And.symm⟩)
    · exact .inr (.inr ⟨h2, h1, h.symm.imp And.symm And.symm⟩)
  · have a : helper.Play (false, 0) 1 (true, 0) :=
      .turn .stay (.inl ⟨rfl, by decide⟩) fun e => by simpa [helper] using congrFun e false
    have b : helper.Play (false, 0) 1 (true, 1) :=
      .still a (.inr (.inl ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)) (by funext i; cases i <;> rfl)
    have c : helper.Play (false, 0) 2 (false, 1) :=
      .turn b (.inl ⟨rfl, by decide⟩) fun e => by simpa [helper] using congrFun e false
    exact .turn c (.inr (.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩)) fun e => by
      have := congrFun e true
      revert this; decide
  · have key : ∀ k (t : Bool × Fin 3), (stayOut helper fun i => !i).Play (true, 0) k t →
        t.1 = true ∧ t.2 ≠ 2 := by
      intro k t p
      have step : ∀ b c : Bool × Fin 3, (stayOut helper fun i => !i).step b c →
          b.1 = true ∧ b.2 ≠ 2 → c.1 = true ∧ c.2 ≠ 2 := by
        intro b c ⟨h, _, o⟩ ⟨b1, b2⟩
        have c1 : c.1 = true := o false rfl
        refine ⟨c1, ?_⟩
        rcases h with h | ⟨_, _, h⟩ | ⟨h, _⟩
        · exact h.1 ▸ b2
        · rcases h with h | h <;> rw [h.2] <;> decide
        · rw [b1] at h; cases h
      induction p with
      | stay => exact ⟨rfl, by decide⟩
      | still _ h _ ih => exact step _ _ h ih
      | turn _ h _ ih => exact step _ _ h ih
    intro k t p
    have := (key k t p).2
    show (t.2 == 2) = false
    simpa using this

end TakeApart

#print axioms TakeApart.take_apart_iff
#print axioms TakeApart.never_back
#print axioms TakeApart.only_in
#print axioms TakeApart.out_first
#print axioms TakeApart.short
#print axioms TakeApart.no_wrong_move
#print axioms TakeApart.union_families
#print axioms TakeApart.single_families
#print axioms TakeApart.must_go_back
