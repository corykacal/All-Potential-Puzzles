-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PunchedCard
import UniversalBox
namespace PunchedCard
open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece Walls Layer Clear
  Steps Spread Over Low lifted lift_all lifted_spread OneMove bit bit_cases bit_inj fins
  fins_complete positions positions_complete)

/-! ## Putting the tray together -/

/-- The solids on the table: the two halves of the walls and the loose parts. -/
inductive Piece (n : Nat) where
  | base
  | cover
  | part (p : Part n)

/-- The shapes of the solids. The two halves of the walls meet at one flat cut. -/
def kit {n : Nat} (N : Nat) (room : Cells) (shape : Part n → Cells) : Piece n → Cells
  | .base => Layer N room (-N) 0
  | .cover => Layer N room 1 N
  | .part p => shape p

/-- The closed tray with its parts at the places `a`. -/
def closed {n : Nat} (a : Part n → Place) : Piece n → Place
  | .part p => a p
  | _ => ⟨0, 0, 0⟩

/-- The order in which the solids go together. -/
def rank {n : Nat} : Piece n → Int
  | .base => 0
  | .part (.slider i) => 1 + i.val
  | .part .card => n + 1
  | .part .bar => n + 2
  | .cover => n + 3

theorem rank_inj {n : Nat} : ∀ p q : Piece n, rank p = rank q → p = q := by
  intro p q h
  rcases p with _ | _ | (i | _ | _) <;> rcases q with _ | _ | (j | _ | _) <;>
    simp only [rank] at h <;> first | rfl | (exfalso; omega) | skip
  have : i = j := Fin.ext (by omega)
  rw [this]

theorem rank_pos {n : Nat} (p : Piece n) : 0 ≤ rank p ∧ rank p ≤ n + 3 := by
  rcases p with _ | _ | (i | _ | _) <;> simp only [rank] <;> omega

section Assembly

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop} {N : Nat}

/-- Parts that fit in the room do not touch the walls. -/
theorem layer_apart {room C : Cells} {lo hi : Int} {p : Place} (fit : Fits room C p) :
    Apart (Layer N room lo hi) ⟨0, 0, 0⟩ C p := by
  intro x y z w c
  have := fit _ _ _ c
  simp only [Int.sub_add_cancel] at this
  simp only [Int.sub_zero] at w
  exact w.1.2 this

/-- Solids of the closed tray share no cell. -/
theorem closed_clear {room : Cells} {C : Part n → Cells} {a : Part n → Place}
    (l : Legal room C a) : Clear (kit N room C) (closed a) := by
  have halves : Apart (Layer N room (-N) 0) ⟨0, 0, 0⟩ (Layer N room 1 N) ⟨0, 0, 0⟩ := by
    intro x y z w w'
    have := w.2
    have := w'.2
    omega
  intro p q pq
  rcases p with _ | _ | p <;> rcases q with _ | _ | q
  · exact absurd rfl pq
  · exact halves
  · exact layer_apart (l.1 q)
  · exact halves.symm
  · exact absurd rfl pq
  · exact layer_apart (l.1 q)
  · exact (layer_apart (l.1 p)).symm
  · exact (layer_apart (l.1 p)).symm
  · exact l.2 p q fun e => pq (congrArg _ e)

/-- Every part inside the room can be lifted off the lower half. -/
theorem over_base {C : Cells} {p : Place} (fit : Fits T.room C p) :
    Over C p (Layer N T.room (-N) 0) ⟨0, 0, 0⟩ := by
  intro m m0 x y z c w
  simp only at c w
  have f := fit _ _ _ c
  have b := room_floor f
  obtain ⟨⟨_, no⟩, _, z1⟩ := w
  have e : z - (p.z + m) + p.z = z := by omega
  rw [e, Int.sub_add_cancel, Int.sub_add_cancel] at f
  simp only [Int.sub_zero] at no
  exact no f

/-- The upper half can be lifted off every part, because the chamber is a plain box. -/
theorem cover_over {C : Cells} {p : Place} (fit : Fits T.room C p) :
    Over (Layer N T.room 1 N) ⟨0, 0, 0⟩ C p := by
  intro m m0 x y z w c
  have f := fit _ _ _ c
  rw [Int.sub_add_cancel, Int.sub_add_cancel, Int.sub_add_cancel] at f
  simp only [Int.sub_zero] at w
  have z1 := w.2.1
  have := room_up f (by omega)
  exact w.1.2 (.inr (.inr ⟨z1, by omega, this.2.2⟩))

theorem bar_low {x y z : Int} (h : T.bar x y z) : 0 ≤ z := by
  rcases h with h | h | ⟨_, _, h | h⟩ <;> omega

/-- A raised bar can be lifted off the sliders. -/
theorem bar_over_slider {t : State n} (ok : Ok T on t) (up : t.h = 1) (i : Fin n) :
    Over T.bar ⟨t.X, 0, t.h⟩ (T.slider i) ⟨0, t.o i, 0⟩ := by
  intro m m0
  by_cases e : m = 0
  · have := (ok_legal ok).2 .bar (.slider i) (fun h => by cases h)
    rw [e, Int.add_zero]
    exact this
  · intro x y z c s
    have := bar_low c
    have := slider_rows (ok.o0 i) (ok.o1 i) s
    simp only at *
    omega

/-- A raised bar can be lifted off the card. -/
theorem bar_over_card {t : State n} (up : t.h = 1) :
    Over T.bar ⟨t.X, 0, t.h⟩ (T.card on) ⟨0, 0, 0⟩ := by
  intro m m0 x y z c s
  have := bar_low c
  have := s.1
  simp only at *
  omega

/-- From an arrangement with a raised bar the tray comes apart, one solid at a time. -/
theorem comes_apart {t : State n} (ok : Ok T on t) (up : t.h = 1)
    (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) (gap : Nat) :
    ∃ far, Spread (kit N T.room (T.shape on)) gap far ∧
      Steps (kit N T.room (T.shape on)) (closed (arr t)) far := by
  have ht := T.top0
  have l := ok_legal ok
  have low : Low N (kit N T.room (T.shape on)) (closed (arr t)) := by
    intro p x y z h
    rcases p with _ | _ | p
    · have := h.2
      simp only [closed]
      omega
    · have := h.2
      simp only [closed]
      omega
    · have := room_floor (l.1 p x y z h)
      simp only [closed]
      omega
  have over : ∀ p q : Piece n, 1 ≤ rank p → rank p < 1 + ((n + 3 : Nat) : Int) → rank q < rank p →
      Over (kit N T.room (T.shape on) p) (closed (arr t) p) (kit N T.room (T.shape on) q)
        (closed (arr t) q) := by
    intro p q hp _ hq
    rcases p with _ | _ | p
    · simp only [rank] at hp
      omega
    · rcases q with _ | _ | q
      · intro m m0 x y z w w'
        have w := w.2
        have w' := w'.2
        simp only [closed] at w w'
        omega
      · omega
      · exact cover_over (l.1 q)
    · rcases q with _ | _ | q
      · exact over_base (l.1 p)
      · have := (rank_pos (Piece.part p)).2
        rcases p with i | _ | _ <;> simp only [rank] at hq <;> omega
      · rcases p with i | _ | _ <;> rcases q with j | _ | _ <;> simp only [rank] at hq
        · have ij : i ≠ j := fun e => by rw [e] at hq; omega
          exact fun m _ => sliders_apart ij (ok.o0 i) (ok.o1 i) (ok.o0 j) (ok.o1 j) (0 + m) 0
        · omega
        · omega
        · exact bar_over_slider ok up j
        · omega
        · exact bar_over_card up
        · exact fun m _ => (slider_card (ok.o0 j) (ok.o1 j) (0 + m)).symm
        · omega
        · omega
  have all := lift_all (S := 2 * (N : Int) + gap + 1) (t := 1) rank_inj low (by omega) (by omega)
    (by omega) (n + 3) (fun p q pq _ _ => closed_clear l p q pq) over
  have top : lifted rank (2 * (N : Int) + gap + 1) (closed (arr t)) (1 + ((n + 3 : Nat) : Int)) =
      closed (arr t) := by
    funext p
    have := (rank_pos p).2
    exact if_neg (by omega)
  rw [top] at all
  exact ⟨_, lifted_spread gap rank_inj low (by omega) fun p => (rank_pos p).1, all⟩

/-- A quiet walk moves single parts of the closed tray. -/
theorem Quiet.steps {t u : State n} (h : Quiet T on t u) :
    Steps (kit N T.room (T.shape on)) (closed (arr t)) (closed (arr u)) := by
  induction h with
  | start ok => exact .start (closed_clear (ok_legal ok))
  | step _ near ok _ ih =>
    obtain ⟨p, face, same⟩ := near
    refine ih.slide (.part p) face (fun q hq => ?_) (closed_clear (ok_legal ok))
    rcases q with _ | _ | q
    · rfl
    · rfl
    · exact same q fun e => hq (congrArg _ e)

/-- The tray with any arrangement inside can be put together from solids that lie as far apart as
we like. -/
theorem tray_opens (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) {a : Part n → Place}
    (l : Legal T.room (T.shape on) a) (gap : Nat) :
    ∃ far, Spread (kit N T.room (T.shape on)) gap far ∧
      Steps (kit N T.room (T.shape on)) far (closed a) := by
  obtain ⟨t, ok, rfl⟩ := (legal_iff a).1 l
  have q := to_home ok
  obtain ⟨far, apart, way⟩ := comes_apart q.finish rfl hN gap
  exact ⟨far, apart, (q.steps.trans way).symm⟩

end Assembly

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
end PunchedCard
