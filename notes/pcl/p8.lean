-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ## The theorem for every list of rules -/

/-- The room is closed. It lies inside a solid block and does not reach the surface of the block.
The walls around it are one piece. A flat cut divides them into a lower and an upper half, and each
half is one piece as well. -/
def Boxed (N : Nat) (room : Cells) : Prop :=
  (∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N) ∧
    OnePiece (Walls N room) ∧ OnePiece (Layer N room (-N) 0) ∧ OnePiece (Layer N room 1 N)

/-- The bar lies level. All of it is shifted by `X` cells along the tray, and both of its ends are
at the same height `h`, which is 0 or 1. -/
def Level {n : Nat} (a : Part n → Place) : Prop :=
  ∃ X h : Int, (h = 0 ∨ h = 1) ∧ a .bar = ⟨X, 0, h⟩

/-- Every slider stands exactly at its place `x i`. -/
def Stands {n : Nat} (a : Part n → Place) (x : Fin n → Nat) : Prop :=
  ∀ i, a (.slider i) = ⟨0, 2 * (x i : Int), 0⟩

theorem Stands.shown {n : Nat} {a : Part n → Place} {x : Fin n → Nat} (h : Stands a x) :
    shown a = x := by
  funext i
  show ((a (.slider i)).y / 2).toNat = x i
  rw [h i]
  show (2 * (x i : Int) / 2).toNat = x i
  rw [show 2 * (x i : Int) / 2 = x i by omega]
  rfl

section Theorem

variable {n : Nat}

/-- What is proved about one tray with one card, in one place. -/
theorem tray_works (T : Tray n) (on : Fin T.E → Prop) {N : Nat}
    (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) :
    (∀ a, Legal T.room (T.shape on) a → Level a ∧ (∀ i, shown a i < T.m i) ∧
      ∃ b, LevelPlay T.room (T.shape on) a 0 b ∧ Stands b (shown a)) ∧
    (∀ x : Fin n → Nat, (∀ i, x i < T.m i) → ∃ a, Legal T.room (T.shape on) a ∧ Stands a x) ∧
    (∀ a b k, Legal T.room (T.shape on) a → Legal T.room (T.shape on) b →
      (LevelPlay T.room (T.shape on) a k b ↔ Route (T.Moves on) (shown a) k (shown b))) ∧
    ∀ a, Legal T.room (T.shape on) a → ∀ gap : Nat, ∃ far,
      Spread (kit N T.room (T.shape on)) gap far ∧
      Steps (kit N T.room (T.shape on)) far (closed a) := by
  refine ⟨fun a l => ?_, fun x hx => ⟨arr (home x), ok_legal (home_ok hx), fun i => rfl⟩,
    fun a b k la lb => T.plays on la lb k, fun a l gap => tray_opens hN l gap⟩
  obtain ⟨t, ok, rfl⟩ := (legal_iff a).1 l
  have hh : t.h = 0 ∨ t.h = 1 := by rcases ok.held with h | h <;> omega
  exact ⟨⟨t.X, t.h, hh, rfl⟩, reads_lt ok, arr (home (reads t)),
    (to_home ok).play (.stay l), fun i => rfl⟩

/-- Finitely many numbers have a common bound. -/
theorem bounded : ∀ {n : Nat} (m : Fin n → Nat), ∃ M, ∀ i, m i ≤ M
  | 0, _ => ⟨0, fun i => i.elim0⟩
  | n + 1, m => by
    obtain ⟨M, h⟩ := bounded fun i => m i.succ
    refine ⟨max (m 0) M, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h j) (Nat.le_max_right _ _)

/-- The tray for a list of rules. The sliders lie side by side, and each of them has `4 M` rows. -/
def build (m : Fin n → Nat) (M : Nat) (rules : List (Rule n)) (pos : ∀ i, 0 < m i)
    (le : ∀ i, m i ≤ M) (inside : ∀ e, e ∈ rules → e.low + 1 < m e.who) : Tray n where
  m := m
  E := rules.length
  rule := rules.get
  row := fun i => 4 * (M : Int) * i.val + 2 * M
  top := 4 * (M : Int) * n
  pos := pos
  inside := fun j => inside _ (List.get_mem _ _ _)
  low := fun i => by
    have := le i
    have : 0 ≤ 4 * (M : Int) * i.val := Int.mul_nonneg (by omega) (by omega)
    show 2 * (m i : Int) ≤ 4 * (M : Int) * i.val + 2 * M
    omega
  high := fun i => by
    have := le i
    have := UniversalBox.stride (S := 4 * (M : Int)) (by omega) (show (i.val : Int) < n by omega)
    show 4 * (M : Int) * i.val + 2 * M + 2 * (m i : Int) ≤ 4 * (M : Int) * n
    omega
  apart := fun i j ij => by
    have := le i
    have := le j
    have := UniversalBox.stride (S := 4 * (M : Int)) (by omega)
      (show (i.val : Int) < j.val by omega)
    show 4 * (M : Int) * i.val + 2 * M + 2 * (m i : Int) + 2 * (m j : Int) ≤
      4 * (M : Int) * j.val + 2 * M
    omega
  top0 := Int.mul_nonneg (by omega) (by omega)

/-- **One tray for a list of rules, one card for each choice among them.** -/
theorem punched_rules (m : Fin n → Nat) (pos : ∀ i, 0 < m i) (rules : List (Rule n))
    (inside : ∀ e, e ∈ rules → e.low + 1 < m e.who) :
    ∃ (N : Nat) (room : Cells) (sliders : Fin n → Cells) (bar : Cells),
      Boxed N room ∧ (∀ i, OnePiece (sliders i)) ∧ OnePiece bar ∧
      ∀ on : Rule n → Prop, ∃ card : Cells, OnePiece card ∧
        (∀ a, Legal room (parts sliders bar card) a → Level a ∧ (∀ i, shown a i < m i) ∧
          ∃ b, LevelPlay room (parts sliders bar card) a 0 b ∧ Stands b (shown a)) ∧
        (∀ x : Fin n → Nat, (∀ i, x i < m i) →
          ∃ a, Legal room (parts sliders bar card) a ∧ Stands a x) ∧
        (∀ a b k, Legal room (parts sliders bar card) a → Legal room (parts sliders bar card) b →
          (LevelPlay room (parts sliders bar card) a k b ↔
            Route (fun x y => ∃ e, e ∈ rules ∧ on e ∧ e.Joins x y) (shown a) k (shown b))) ∧
        ∀ a, Legal room (parts sliders bar card) a → ∀ gap : Nat, ∃ far,
          Spread (kit N room (parts sliders bar card)) gap far ∧
          Steps (kit N room (parts sliders bar card)) far (closed a) := by
  obtain ⟨M, le⟩ := bounded m
  have ht := (build m M rules pos le inside).top0
  obtain ⟨N, hN⟩ : ∃ N : Nat, 3 * ((build m M rules pos le inside).E : Int) + n +
      (build m M rules pos le inside).top + 5 ≤ N :=
    ⟨(3 * ((build m M rules pos le inside).E : Int) + n +
      (build m M rules pos le inside).top + 5).toNat, Int.self_le_toNat _⟩
  refine ⟨N, (build m M rules pos le inside).room, (build m M rules pos le inside).slider,
    (build m M rules pos le inside).bar,
    ⟨fun x y z h => ?_, walls_piece hN, base_piece hN, cover_piece hN⟩, slider_piece, bar_piece,
    fun on => ⟨(build m M rules pos le inside).card fun j => on (rules.get j), card_piece, ?_⟩⟩
  · have := room_bound h
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := tray_works (build m M rules pos le inside)
      (fun j => on (rules.get j)) hN
    refine ⟨h1, h2, fun a b k la lb => ?_, h4⟩
    have same : (build m M rules pos le inside).Moves (fun j => on (rules.get j)) =
        fun x y => ∃ e, e ∈ rules ∧ on e ∧ e.Joins x y := by
      funext x y
      refine propext ⟨fun ⟨j, oj, hj⟩ => ⟨_, List.get_mem _ _ _, oj, hj⟩, fun ⟨e, me, oe, he⟩ => ?_⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem me
      exact ⟨j, oe, he⟩
    rw [← same]
    exact h3 a b k la lb

end Theorem
