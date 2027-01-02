-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace PaperLayers

open Motion (Listed)

/-! ### Two pieces per rule are not enough -/

/-- Visible and hidden pieces side by side. -/
def join {V H : Type} (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The value that two of three settings share. -/
def most {I : Type} (x y z : I → Bool) (i : I) : Bool :=
  (x i && y i) || (y i && z i) || (z i && x i)

/-- A rule about at most two pieces that holds for three settings holds for their majority. -/
theorem most_holds {I : Type} {x y z : I → Bool} : ∀ {c : Rule I}, c.length ≤ 2 →
    Holds c x → Holds c y → Holds c z → Holds c (most x y z)
  | [], _, ⟨_, m, _⟩, _, _ => absurd m (List.not_mem_nil _)
  | [(i, u)], _, hx, hy, hz => by
    simp only [Holds, List.mem_singleton, exists_eq_left] at *
    simp [most, hx, hy, hz]
  | [(i, u), (j, v)], _, hx, hy, hz => by
    simp only [Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at *
    simp only [most]
    revert hx hy hz
    cases u <;> cases v <;> cases x i <;> cases y i <;> cases z i <;> cases x j <;> cases y j <;>
      cases z j <;> simp
  | _ :: _ :: _ :: _, h, _, _, _ => by simp at h

/-- Three loose squares in one stack. -/
def loose : Sheets where
  Face := Fin 3
  Place := Unit
  Border := Empty
  faces _ := [0, 1, 2]
  side e := e.elim
  fold e := e.elim
  through e := e.elim
  fold_here e := e.elim
  fold_back e := e.elim
  fold_two e := e.elim
  fold_one e := e.elim
  through_here e := e.elim
  through_free e := e.elim

/-- The order of three squares after `r` times taking the lowest one and putting it on top. -/
def cut (r : Fin 3) (q : Fin 3 × Fin 3) : Bool := decide ((q.1 + r).1 < (q.2 + r).1)

/-- **Rules on pairs of pieces are not enough.** Already for three loose squares in a stack no
list of rules on at most two pieces each says which orders are possible, also with any number of
hidden pieces. -/
theorem two_not_enough : ¬ ∃ (H : Type) (G : Rule ((Fin 3 × Fin 3) ⊕ H) → Prop),
    (∀ c, G c → c.length ≤ 2) ∧ ∀ x : Fin 3 × Fin 3 → Bool, loose.Named x →
      ((∃ s : loose.State, ∀ a b, loose.Overlap a b → (x (a, b) = true ↔ s.Below a b)) ↔
        ∃ h, ∀ c, G c → Holds c (join x h)) := by
  intro ⟨H, G, short, same⟩
  have named : ∀ r, loose.Named (cut r) := by
    intro r a b ⟨ne, _⟩
    have : ∀ r a b : Fin 3, a ≠ b → cut r (b, a) = !cut r (a, b) := by decide
    exact this r a b ne
  have good : ∀ r, ∃ h, ∀ c, G c → Holds c (join (cut r) h) := by
    intro r
    refine (same _ (named r)).1 ((folded_iff loose _ (named r)).2 fun c law => ?_)
    cases law with
    | circle p a b c _ _ _ ab bc ca =>
      rw [holds_three]
      have : ∀ r a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
          ¬ (cut r (a, b) = true ∧ cut r (b, c) = true ∧ cut r (c, a) = true) := by decide
      exact this r a b c ab bc ca
    | pass e => exact e.elim
    | nest e => exact e.elim
  obtain ⟨h0, g0⟩ := good 0
  obtain ⟨h1, g1⟩ := good 1
  obtain ⟨h2, g2⟩ := good 2
  have nm : loose.Named (most (cut 0) (cut 1) (cut 2)) := by
    intro a b ⟨ne, _⟩
    have : ∀ a b : Fin 3, a ≠ b → most (cut 0) (cut 1) (cut 2) (b, a) =
      !most (cut 0) (cut 1) (cut 2) (a, b) := by decide
    exact this a b ne
  have three : loose.Law [(((0 : Fin 3), (1 : Fin 3)), false), (((1 : Fin 3), (2 : Fin 3)), false),
      (((2 : Fin 3), (0 : Fin 3)), false)] :=
    .circle () (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by simp [loose]) (by simp [loose])
      (by simp [loose]) (by show (0 : Fin 3) ≠ 1; decide) (by show (1 : Fin 3) ≠ 2; decide)
      (by show (2 : Fin 3) ≠ 0; decide)
  have bad := (folded_iff loose _ nm).1 ((same _ nm).2 ⟨most h0 h1 h2, fun c hc => by
    have h := most_holds (short c hc) (g0 c hc) (g1 c hc) (g2 c hc)
    have e : most (join (cut 0) h0) (join (cut 1) h1) (join (cut 2) h2) =
        join (most (cut 0) (cut 1) (cut 2)) (most h0 h1 h2) := by
      funext i
      cases i <;> rfl
    rwa [e] at h⟩) _ three
  rw [holds_three] at bad
  exact bad (by decide)

/-! ### What layers can enforce -/

/-- Every piece is turned to its other position. -/
def flip {V : Type} (y : V → Bool) : V → Bool := fun v => !y v

theorem flip_flip {V : Type} (y : V → Bool) : flip (flip y) = y := by
  funext v
  simp [flip]

/-- Finitely many faces, places and borders. -/
def Sheets.Finite (S : Sheets) : Prop :=
  Nonempty (Listed S.Face) ∧ Nonempty (Listed S.Place) ∧ Nonempty (Listed S.Border)

/-- Some pairs of faces are looked at. The settings of these pairs that occur in flat folded
states are exactly the settings that `R` allows. -/
def Sheets.Shows {V : Type} (S : Sheets) (a b : V → S.Face) (R : (V → Bool) → Prop) : Prop :=
  (∀ v, S.Overlap (a v) (b v)) ∧
    ∀ y, R y ↔ ∃ s : S.State, ∀ v, y v = true ↔ s.Below (a v) (b v)

/-- The folded sheets are turned over. -/
def Sheets.State.turn {S : Sheets} (s : S.State) : S.State where
  height p a := - s.height p a
  apart p a b ha hb ne e := s.apart p a b ha hb ne (by dsimp only at e; omega)
  agree p q a b pa pb qa qb lt := by
    have := s.agree p q b a pb pa qb qa (by dsimp only at lt; omega)
    dsimp only
    omega
  pass e a b c f t h := s.pass e b a c (S.fold_back _ _ _ f) t (by dsimp only at h; omega)
  nest e a b c d f g h := s.nest e d c b a (S.fold_back _ _ _ g) (S.fold_back _ _ _ f)
    (by dsimp only at h; omega)

theorem Sheets.State.turn_below {S : Sheets} (s : S.State) {a b : S.Face} (o : S.Overlap a b) :
    s.turn.Below a b ↔ ¬ s.Below a b := by
  rw [← s.below_turn o]
  obtain ⟨_, p, ha, hb⟩ := o
  rw [s.turn.below_iff ha hb, s.below_iff hb ha]
  simp only [Sheets.State.turn]
  omega

/-- One direction. Turning the paper over turns every pair. -/
theorem Sheets.Shows.turned {V : Type} {S : Sheets} {a b : V → S.Face} {R : (V → Bool) → Prop}
    (h : S.Shows a b R) (y : V → Bool) (r : R y) : R (flip y) := by
  obtain ⟨s, same⟩ := (h.2 y).1 r
  refine (h.2 _).2 ⟨s.turn, fun v => ?_⟩
  rw [s.turn_below (h.1 v), ← same v]
  cases e : y v <;> simp [flip, e]

/-! The other direction needs a drawing. First the heights in one ring of layers. -/

/-- A walk that goes up by `D` and down by `U`. -/
def walk (l : Nat → Bool) (D U : Int) : Nat → Int
  | 0 => 0
  | i + 1 => walk l D U i + if l i then D else -U

def ups (l : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => ups l i + if l i then 1 else 0

def downs (l : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => downs l i + if l i then 0 else 1

theorem walk_eq (l : Nat → Bool) (D U : Int) (i : Nat) :
    walk l D U i = D * ups l i - U * downs l i := by
  induction i with
  | zero => simp [walk, ups, downs]
  | succ i ih =>
    simp only [walk, ups, downs, ih]
    cases l i <;> simp [Int.mul_add] <;> omega

theorem ups_pos {l : Nat → Bool} {m i : Nat} (h : i < m) (e : l i = true) : 0 < ups l m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [ups]
    by_cases c : i = m
    · rw [← c, e]; simp
    · have := ih (by omega); omega

theorem downs_pos {l : Nat → Bool} {m i : Nat} (h : i < m) (e : l i = false) : 0 < downs l m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [downs]
    by_cases c : i = m
    · rw [← c, e]; simp
    · have := ih (by omega); omega

/-- The next number on a circle with `m` numbers. -/
def nx (m i : Nat) : Nat := if i + 1 = m then 0 else i + 1

/-- `m` layers have heights with any wanted ups and downs around the circle, unless all are up or
all are down. -/
theorem ring_heights {m : Nat} (two : 2 ≤ m) (l : Nat → Bool) (u : ∃ i, i < m ∧ l i = true)
    (d : ∃ i, i < m ∧ l i = false) : ∃ g : Nat → Int,
      (∀ i j, i < m → j < m → i ≠ j → g i ≠ g j) ∧
      ∀ i, i < m → (g i < g (nx m i) ↔ l i = true) := by
  obtain ⟨_, hu, eu⟩ := u
  obtain ⟨_, hd, ed⟩ := d
  have up := ups_pos hu eu
  have dp := downs_pos hd ed
  generalize hU : ups l m = U at up
  generalize hD : downs l m = D at dp
  have close : walk l D U m = 0 := by
    rw [walk_eq, hU, hD, Int.mul_comm]
    omega
  have big : ∀ X : Nat, 0 < X → (m : Int) ≤ m * X := by
    intro X hX
    have := Nat.mul_le_mul_left m hX
    rw [Nat.mul_one] at this
    exact_mod_cast this
  have bU := big U up
  have bD := big D dp
  have next : ∀ i, (m : Int) * walk l D U (i + 1) =
      m * walk l D U i + if l i then (m : Int) * D else - (m * U) := by
    intro i
    simp only [walk, Int.mul_add]
    cases l i <;> simp [Int.mul_neg]
  refine ⟨fun i => m * walk l D U i + i, fun i j hi hj ne e => ne ?_, fun i _ => ?_⟩
  · have e : (m : Int) * walk l D U i + i = m * walk l D U j + j := e
    have r : ∀ {k : Nat} {w : Int}, k < m → (m * w + k) % m = k := by
      intro k w _
      rw [Int.add_comm, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have := r (w := walk l D U i) hi
    rw [e, r hj] at this
    omega
  · show (m : Int) * walk l D U i + i < m * walk l D U (nx m i) + (nx m i : Nat) ↔ _
    have n := next i
    unfold nx
    split
    · rename_i h
      rw [h, close] at n
      simp only [walk, Int.mul_zero] at n ⊢
      cases e : l i <;> simp only [e, if_true] at n ⊢ <;> simp at n ⊢ <;> omega
    · cases e : l i <;> simp only [e, if_true] at n ⊢ <;> simp at n ⊢ <;> omega

end PaperLayers
