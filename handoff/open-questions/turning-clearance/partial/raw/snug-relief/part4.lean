-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Every part is one piece -/

/-- Two cubes that share a face. -/
def Near (b c : Cell) : Prop := ∃ x, (c x = b x + 1 ∨ c x = b x - 1) ∧ ∀ y, y ≠ x → c y = b y

/-- A way from cube to cube inside a solid. -/
inductive Way (S : Solid) (a : Cell) : Cell → Prop
  | stay : S a → Way S a a
  | step {b c} : Way S a b → Near b c → S c → Way S a c

/-- The solid is one connected piece. -/
def Whole (S : Solid) : Prop := (∃ a, S a) ∧ ∀ a b, S a → S b → Way S a b

theorem Way.start {S : Solid} {a b : Cell} (w : Way S a b) : S a := by
  induction w with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Way.trans {S : Solid} {a b c : Cell} (v : Way S a b) (w : Way S b c) : Way S a c := by
  induction w with
  | stay => exact v
  | step _ n h ih => exact .step ih n h

theorem near_symm {b c : Cell} (h : Near b c) : Near c b := by
  obtain ⟨x, e, rest⟩ := h
  exact ⟨x, by omega, fun y ne => (rest y ne).symm⟩

theorem Way.symm {S : Solid} {a b : Cell} (w : Way S a b) : Way S b a := by
  induction w with
  | stay h => exact .stay h
  | step v n h ih => exact (Way.step (.stay h) (near_symm n) (by
      cases v with
      | stay h => exact h
      | step _ _ h => exact h)).trans ih

theorem whole_of {S : Solid} (c : Cell) (hc : S c) (h : ∀ a, S a → Way S a c) : Whole S :=
  ⟨⟨c, hc⟩, fun a b ha hb => (h a ha).trans (h b hb).symm⟩

/-- The cube with its number on the axis `x` changed to `t`. -/
def put (c : Cell) (x : Axis) (t : Int) : Cell := fun y => if y = x then t else c y

theorem put_same (c : Cell) (x : Axis) (t : Int) : put c x t x = t := if_pos rfl

theorem put_other (c : Cell) {x y : Axis} (t : Int) (h : y ≠ x) : put c x t y = c y := if_neg h

/-- A straight way. -/
theorem run {S : Solid} (c : Cell) (x : Axis) (t : Int)
    (h : ∀ s, (c x ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ c x) → S (put c x s)) : Way S c (put c x t) := by
  have self : put c x (c x) = c := funext fun y => by
    by_cases e : y = x
    · subst e; exact put_same _ _ _
    · exact put_other _ _ e
  have up : ∀ k : Nat, ∀ s, (s = c x + k ∨ s = c x - k) →
      (∀ r, (c x ≤ r ∧ r ≤ s) ∨ (s ≤ r ∧ r ≤ c x) → S (put c x r)) → Way S c (put c x s) := by
    intro k
    induction k with
    | zero =>
      intro s e h
      have e : s = c x := by omega
      subst e
      have := h _ (.inl ⟨Int.le_refl _, Int.le_refl _⟩)
      rw [self] at this ⊢
      exact .stay this
    | succ k ih =>
      intro s e h
      rcases e with e | e
      · refine .step (ih (s - 1) (.inl (by omega)) fun r q => h r (by omega)) ⟨x, .inl ?_, ?_⟩
          (h s (by omega))
        · rw [put_same, put_same]; omega
        · intro y ne; rw [put_other _ _ ne, put_other _ _ ne]
      · refine .step (ih (s + 1) (.inr (by omega)) fun r q => h r (by omega)) ⟨x, .inr ?_, ?_⟩
          (h s (by omega))
        · rw [put_same, put_same]; omega
        · intro y ne; rw [put_other _ _ ne, put_other _ _ ne]
  exact up (t - c x).natAbs t (by omega) h

theorem turn_u (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c F t) ↔ S t (c (next F)) (c (next (next F))) := by
  unfold turn
  rw [put_same, put_other _ _ (next_ne F), put_other _ _ (next_next_ne F)]

theorem turn_v (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c (next F) t) ↔ S (c F) t (c (next (next F))) := by
  unfold turn
  rw [put_same, put_other _ _ (next_ne F).symm, put_other _ _ (next_ne (next F))]

theorem turn_w (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c (next (next F)) t) ↔ S (c F) (c (next F)) t := by
  unfold turn
  rw [put_same, put_other _ _ (next_next_ne F).symm, put_other _ _ (next_ne (next F)).symm]

theorem put_three (F : Axis) (c : Cell) (u v w : Int) :
    put (put (put c (next (next F)) w) F u) (next F) v = spot F u v w := by
  funext x
  rcases every F x with e | e | e <;> subst e
  · rw [put_other _ _ (next_ne _).symm, put_same, spot_u]
  · rw [put_same, spot_v]
  · rw [put_other _ _ (next_ne _), put_other _ _ (next_next_ne _), put_same, spot_w]

/-- From every cube of a body there is a way to one cube on its keel. -/
theorem body_way (F : Axis) (i : Fin B.m) (c : Cell) (h : turn F (B.body F i) c) :
    Way (turn F (B.body F i)) c (spot F 0 (B.e + band i) (-1 - band i)) := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  have one : ∀ s, (c (next (next F)) ≤ s ∧ s ≤ -1 - band i) ∨
      (-1 - band i ≤ s ∧ s ≤ c (next (next F))) →
      turn F (B.body F i) (put c (next (next F)) s) := by
    intro s hs
    refine (turn_w _ _ _ _).2 ?_
    rcases h with ⟨⟨_, _, _, _, _, _⟩, free⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨j, s', t, _, _, _, _, hc, _, _, _, _⟩
    · by_cases e : s = c (next (next F))
      · rw [e]
        exact .inl ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption⟩, free⟩
      · exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          fun k => by omega⟩
    · exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
    · by_cases e : 0 ≤ s
      · exact .inr (.inr ⟨j, s', t, by omega, by omega, by omega, by omega, hc, by omega, by omega,
          by omega, by omega⟩)
      · have := band_low j
        have := band_high j
        exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have facts : -B.D ≤ c F ∧ c F < B.T ∧ 3 ≤ c (next F) ∧ c (next F) ≤ B.e + band i + B.n := by
    rcases h with ⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨j, _, _, _, _, _, _, _, _, _, _, _⟩
    · omega
    · omega
    · have := band_low j
      have := band_high j
      omega
  have shelf : ∀ u v, -B.D ≤ u → u < B.T → 3 ≤ v → v ≤ B.e + band i + B.n →
      B.body F i u v (-1 - band i) := fun u v _ _ _ _ =>
    .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun k => by omega⟩
  refine ((run c _ _ one).trans (run _ F 0 fun s hs => ?_)).trans ?_
  · rw [put_other _ _ (next_next_ne F).symm] at hs
    refine (turn_u _ _ _ _).2 ?_
    rw [put_same, put_other _ _ (next_ne (next F)).symm]
    exact shelf _ _ (by omega) (by omega) (by omega) (by omega)
  · rw [← put_three F c]
    refine run _ (next F) _ fun s hs => ?_
    rw [put_other _ _ (next_ne F), put_other _ _ (next_ne (next F)).symm] at hs
    refine (turn_v _ _ _ _).2 ?_
    rw [put_same, put_other _ _ (next_next_ne F), put_same]
    exact shelf _ _ (by omega) (by omega) (by omega) (by omega)

theorem keel (F : Axis) (i : Fin B.m) :
    turn F (B.body F i) (spot F 0 (B.e + band i) (-1 - band i)) := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  unfold turn
  rw [spot_u, spot_v, spot_w]
  exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun k => by omega⟩

theorem Way.mono {S S' : Solid} (h : ∀ c, S c → S' c) {a b : Cell} (w : Way S a b) :
    Way S' a b := by
  induction w with
  | stay c => exact .stay (h _ c)
  | step _ n c ih => exact .step ih n (h _ c)

theorem frame_whole : Whole B.frame := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have pos : 0 ≤ B.R := Int.mul_nonneg (by omega) (by omega)
  have corner : ∀ F, spot F B.X B.X B.X = fun _ => B.X := fun F => funext fun x => by
    unfold spot
    split
    · rfl
    · split <;> rfl
  have root : B.wall B.X B.X B.X := ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun i h => by
      have := band_high i
      omega⟩
  refine whole_of (fun _ => B.X) ⟨.x, root⟩ ?_
  · intro c ⟨F, h⟩
    refine Way.mono (S := turn F B.wall) (fun c h => ⟨F, h⟩) ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, free⟩ := h
    have high : ∀ u w, B.X ≤ u → u < B.T → -B.D ≤ w → w < B.T → B.wall u B.X w :=
      fun u w _ _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by
        have := band_high i
        omega⟩
    by_cases low : c (next F) = 2
    · -- below the slits: first up to the corner height, then across
      rw [← corner F, ← put_three F c]
      have one : Way (turn F B.wall) c (put c (next (next F)) B.X) := by
        refine run c _ _ fun s hs => (turn_w _ _ _ _).2 ?_
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by omega⟩
      have tall : ∀ u v, B.X ≤ u → u < B.T → 2 ≤ v → v < B.T → B.wall u v B.X :=
        fun u v _ _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by
          have := band_low i
          omega⟩
      refine (one.trans (run _ F B.X fun s hs => ?_)).trans ?_
      · rw [put_other _ _ (next_next_ne F).symm] at hs
        refine (turn_u _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne (next F)).symm]
        exact tall _ _ (by omega) (by omega) (by omega) (by omega)
      · refine run _ (next F) _ fun s hs => ?_
        rw [put_other _ _ (next_ne F), put_other _ _ (next_ne (next F)).symm] at hs
        refine (turn_v _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_next_ne F), put_same]
        exact tall _ _ (by omega) (by omega) (by omega) (by omega)
    · -- beside the slits: first out along the rows, or between two rows
      have one : Way (turn F B.wall) c (put c (next F) B.X) := by
        refine run c _ _ fun s hs => (turn_v _ _ _ _).2 ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => ?_⟩
        have := band_high i
        have := free i
        omega
      have shape : put (put (put c (next F) B.X) (next (next F)) B.X) F B.X = fun _ => B.X := by
        funext x
        rcases every F x with e | e | e <;> subst e
        · exact put_same _ _ _
        · rw [put_other _ _ (next_ne _), put_other _ _ (next_ne _).symm, put_same]
        · rw [put_other _ _ (next_next_ne _), put_same]
      refine (one.trans (run _ (next (next F)) B.X fun s hs => ?_)).trans ?_
      · rw [put_other _ _ (next_ne (next F))] at hs
        refine (turn_w _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne F).symm]
        exact high _ _ (by omega) (by omega) (by omega) (by omega)
      · have last := run (S := turn F B.wall)
          (put (put c (next F) B.X) (next (next F)) B.X) F B.X fun s hs => by
            rw [put_other _ _ (next_next_ne F).symm, put_other _ _ (next_ne F).symm] at hs
            refine (turn_u _ _ _ _).2 ?_
            rw [put_same, put_other _ _ (next_ne (next F)).symm, put_same]
            exact high _ _ (by omega) (by omega) (by omega) (by omega)
        rwa [shape] at last

/-- **The frame, every plate and every plate without fingers are one piece each.** -/
theorem parts_whole : (∀ p, Whole (B.solid p)) ∧ ∀ p, Whole (B.bare p) := by
  have bare : ∀ F i, Whole (turn F (B.body F i)) := fun F i =>
    whole_of _ (keel F i) (body_way F i)
  refine ⟨fun p => ?_, fun p => ?_⟩
  · cases p with
    | frame => exact frame_whole
    | plate F i =>
      refine whole_of (S := turn F (B.plate F i)) _ (.inl (keel F i)) fun c h => ?_
      have sub : ∀ c, turn F (B.body F i) c → turn F (B.plate F i) c := fun c h => .inl h
      rcases h with h | ⟨k, h⟩
      · exact (body_way F i c h).mono sub
      · obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
        have low := band_low i
        have top := band_high k
        have lowk := band_low k
        obtain ⟨h1, h2, h3, h4⟩ := h
        have one : Way (turn F (B.plate F i)) c (put c (next F) (B.e + band i)) :=
          run c _ _ fun s hs => (turn_v _ _ _ _).2 (.inr ⟨k, h1, by omega, by omega, h4⟩)
        have keel' : turn F (B.body F i)
            (put (put c (next F) (B.e + band i)) (next (next F)) (-1 - band i)) := by
          refine (turn_w _ _ _ _).2 ?_
          rw [put_same, put_other _ _ (next_ne F).symm]
          exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            fun k => by omega⟩
        refine (one.trans (run _ (next (next F)) (-1 - band i) fun s hs => ?_)).trans
          ((body_way F i _ keel').mono sub)
        rw [put_other _ _ (next_ne (next F))] at hs
        refine (turn_w _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne F).symm]
        by_cases e : s = -2 - band i
        · exact .inr ⟨k, h1, by omega, by omega, e⟩
        · exact .inl (.inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            fun k => by omega⟩)
  · cases p with
    | frame => exact frame_whole
    | plate F i => exact bare F i

/-! ### Plates in one piece lock each other -/

/-- One plate of every family, without the frame. -/
def Design.trio (pick : Axis → Fin B.m) : Axis → Solid := fun F => turn F (B.plate F (pick F))

/-- The finger of every plate sits in a pocket: the four places around it are closed. -/
def Pocket (pick : Axis → Fin B.m) (a : Axis → Int) : Prop :=
  ∀ F, ∀ e, e = 1 ∨ e = -1 →
    B.Closed F (pick F) (pick (next F)) (a F + e) (a (next F)) ∧
    B.Closed F (pick F) (pick (next F)) (a F) (a (next F) + e)

/-- A step along one of the two directions of a field, between two plates in a pocket. -/
theorem pocket_hits {pick : Axis → Fin B.m} {a : Axis → Int} (ra : ∀ F, 0 ≤ a F ∧ a F < B.n)
    (pocket : Pocket pick a) {g : Axis → Cell} {F : Axis} {v : Cell} {p q : Int}
    (step : (p = 1 ∨ p = -1) ∧ q = 0 ∨ p = 0 ∧ (q = 1 ∨ q = -1))
    (h : ∀ y, g F y = shift F (a F + p) q y + v y)
    (h' : ∀ y, g (next F) y = shift (next F) (a (next F)) 0 y + v y) : ¬ Clear (B.trio pick) g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have l1 := band_low (pick F)
  have l2 := band_low (pick (next F))
  have r1 := ra F
  have r2 := ra (next F)
  intro free
  have hu := h F
  have hv := h (next F)
  have hw := h (next (next F))
  have hu' := h' F
  have hv' := h' (next F)
  have hw' := h' (next (next F))
  rw [shift_u] at hu hv'
  rw [shift_v] at hv hw'
  rw [shift_w] at hw
  have z := shift_w (next F) (a (next F)) 0
  rw [next_thrice] at z
  rw [z] at hu'
  refine free F (next F) (spot F (-2 - band (pick (next F)) - a F - p)
    (B.e + band (pick F) + a (next F) - q) 1)
    (spot F (-2 - band (pick (next F))) (B.e + band (pick F)) 1) (next_ne F).symm ?_ ?_ ?_
  · show B.plate F (pick F) _ _ _
    rw [spot_u, spot_v, spot_w]
    refine .inl (.inr (.inr ⟨pick (next F), a F + p, a (next F) - q, by omega, by omega, by omega,
      by omega, ?_, by omega, by omega, by omega, by omega⟩))
    rcases step with ⟨e, e'⟩ | ⟨e', e⟩
    · subst e'
      rw [Int.sub_zero]
      exact (pocket F p e).1
    · subst e'
      rw [Int.add_zero, Int.sub_eq_add_neg]
      exact (pocket F (-q) (by omega)).2
  · show B.plate (next F) (pick (next F)) _ _ _
    rw [next_thrice, spot_u, spot_v, spot_w]
    exact .inr ⟨pick F, by omega, by omega, by omega, by omega⟩
  · intro y
    rcases every F y with e | e | e <;> subst e
    · rw [spot_u, spot_u]; omega
    · rw [spot_v, spot_v]; omega
    · rw [spot_w, spot_w]; omega

/-- **Plates in one piece cannot be put together around pockets.** Take one finished plate of each
family, without any frame, and let every finger sit in a pocket. Then no slides, of one plate or of
two at once, ever change how the three plates lie to each other. All three can only move as one. -/
theorem trio_locked {pick : Axis → Fin B.m} {a : Axis → Int} (ra : ∀ F, 0 ≤ a F ∧ a F < B.n)
    (pocket : Pocket pick a) {k : Nat} {g : Axis → Cell}
    (w : Walk (B.trio pick) (fun _ => True) (fun F => shift F (a F) 0) k g) :
    ∃ v : Cell, ∀ F y, g F y = shift F (a F) 0 y + v y := by
  induction w with
  | stay => exact ⟨fun _ => 0, fun F y => (Int.add_zero _).symm⟩
  | @step n g h _ st free ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨S, x, e, he, _, _, go, rest⟩ := st
    have decide : ∀ F, Decidable (S F) := fun F => Classical.propDecidable _
    have moves : ∀ F y, h F y = g F y + if y = x then (if S F then e else 0) else 0 := by
      intro F y
      by_cases c : y = x
      · subst c
        rw [if_pos rfl]
        by_cases s : S F
        · rw [if_pos s]; exact go F s
        · rw [if_neg s, Int.add_zero]; exact rest F y fun s' => (s s').elim
      · rw [if_neg c, Int.add_zero]
        exact rest F y fun _ => c
    -- two neighbours in the ring cannot part along the two directions of their field
    have pair : ∀ F, x = F ∨ x = next F → (S F ↔ S (next F)) := by
      intro F hx
      refine Classical.byContradiction fun no => ?_
      -- the shift of the second plate becomes the common one
      let t : Int := if S (next F) then e else 0
      let d : Int := (if S F then e else 0) - t
      have hd : d = 1 ∨ d = -1 := by
        show (if S F then e else 0) - (if S (next F) then e else 0) = 1 ∨
          (if S F then e else 0) - (if S (next F) then e else 0) = -1
        by_cases s : S F <;> by_cases s' : S (next F)
        · exact (no ⟨fun _ => s', fun _ => s⟩).elim
        · rw [if_pos s, if_neg s']; omega
        · rw [if_neg s, if_pos s']; omega
        · exact (no ⟨fun c => (s c).elim, fun c => (s' c).elim⟩).elim
      have both : ∀ y, h (next F) y = shift (next F) (a (next F)) 0 y +
          (v y + if y = x then t else 0) := by
        intro y
        rw [moves, hv]
        show _ + _ + (if y = x then t else 0) = _
        omega
      have first : ∀ y, h F y = shift F (a F) 0 y + (if y = x then d else 0) +
          (v y + if y = x then t else 0) := by
        intro y
        rw [moves, hv]
        by_cases c : y = x
        · rw [if_pos c, if_pos c, if_pos c]
          show _ = _ + ((if S F then e else 0) - t) + _
          omega
        · rw [if_neg c, if_neg c, if_neg c]
          omega
      rcases hx with c | c
      · refine pocket_hits (F := F) (p := d) (q := 0) (v := fun y => v y + if y = x then t else 0)
          ra pocket (.inl ⟨hd, rfl⟩) (fun y => ?_) both free
        rw [first]
        congr 1
        rcases every F y with q | q | q <;> subst q
        · rw [shift_u, shift_u, if_pos c.symm]
        · rw [shift_v, shift_v, if_neg (c ▸ next_ne F), Int.add_zero]
        · rw [shift_w, shift_w, if_neg (c ▸ next_next_ne F), Int.add_zero]
      · refine pocket_hits (F := F) (p := 0) (q := d) (v := fun y => v y + if y = x then t else 0)
          ra pocket (.inr ⟨rfl, hd⟩) (fun y => ?_) both free
        rw [first]
        congr 1
        rcases every F y with q | q | q <;> subst q
        · rw [shift_u, shift_u, if_neg (c ▸ (next_ne _).symm)]
        · rw [shift_v, shift_v, if_pos c.symm, Int.zero_add]
        · rw [shift_w, shift_w, if_neg (c ▸ next_ne (next F)), Int.add_zero]
    have all : ∀ F, S F ↔ S x := by
      intro F
      have one := pair x (.inl rfl)
      have two := pair (next (next x)) (.inr (next_thrice x).symm)
      rw [next_thrice] at two
      rcases every x F with c | c | c <;> subst c
      · exact Iff.rfl
      · exact one.symm
      · exact two
    refine ⟨fun y => v y + if y = x then (if S x then e else 0) else 0, fun F y => ?_⟩
    rw [moves, hv]
    have : (if S F then e else 0) = (if S x then e else 0) := by
      by_cases s : S x
      · rw [if_pos s, if_pos ((all F).2 s)]
      · rw [if_neg s, if_neg fun c => s ((all F).1 c)]
    rw [this]
    show _ = _ + (v y + if y = x then (if S x then e else 0) else 0)
    omega

/-- Such pockets exist. Let every table allow only the two stops `0` and `0`. Then the finished
plates fit at the stops `0`, and no slides can bring them there or take them apart. -/
theorem pocket_example (B : Design) (stops : 0 < B.n) (i : Fin B.m)
    (only : ∀ F i j s t, B.bad F i j s t ↔ ¬ (s = 0 ∧ t = 0)) :
    Clear (B.trio fun _ => i) (fun F => shift F 0 0) ∧
    ∀ k g, Walk (B.trio fun _ => i) (fun _ => True) (fun F => shift F 0 0) k g →
      ∃ v : Cell, ∀ F y, g F y = shift F 0 0 y + v y := by
  constructor
  · have r : InRange (B := B) fun _ _ => 0 := fun F i => ⟨Int.le_refl 0, Int.ofNat_lt.2 stops⟩
    have fit := (fits_iff r).2 fun F i j c => (only _ _ _ _ _).1 c ⟨rfl, rfl⟩
    intro F G c d ne hc hd
    exact fit (.plate F i) (.plate G i) c d (fun e => ne (Part.plate.inj e).1) hc hd
  · intro k g w
    refine trio_locked (a := fun _ => 0) (fun _ => ⟨Int.le_refl 0, Int.ofNat_lt.2 stops⟩) (fun F e he => ?_) w
    exact ⟨.inr (.inr (.inr (.inr ((only _ _ _ _ _).2 fun c => by
        have : (0 : Int) + e = 0 := c.1
        omega)))),
      .inr (.inr (.inr (.inr ((only _ _ _ _ _).2 fun c => by
        have : (0 : Int) + e = 0 := c.2
        omega))))⟩
