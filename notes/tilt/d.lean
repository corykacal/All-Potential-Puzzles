-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Weight alone wears out -/

/-- The hand pushes the listed plates in turn, each by one cube. Before, between and after the
pushes hidden parts fall along the directions in `D`, any number of times. -/
def Under (B : Box V) (D : List Place) :
    List (V × Place) → (B.Part → Place) → (B.Part → Place) → Prop
  | [], a, b => Reach (Falls B D) a b
  | (v, d) :: l, a, b => ∃ c e, Reach (Falls B D) a c ∧ Moved d (B.shown v) c e ∧ B.Fits e ∧
      Under B D l e b

/-- The same without any fall. -/
def Still (B : Box V) : List (V × Place) → (B.Part → Place) → (B.Part → Place) → Prop
  | [], a, b => b = a
  | (v, d) :: l, a, b => ∃ c, Moved d (B.shown v) a c ∧ B.Fits c ∧ Still B l c b

/-- A number that drops with every fall and does not change with a push, such as the sum of the
heights of all hidden parts. -/
structure Height (B : Box V) (D : List Place) (high : (B.Part → Place) → Nat) : Prop where
  falls : ∀ a b, Falls B D a b → high b < high a
  pushes : ∀ a b v d, Moved d (B.shown v) a b → high b = high a

/-- The list `l`, `N` times in a row. -/
def rounds : Nat → List (V × Place) → List (V × Place)
  | 0, _ => []
  | N + 1, l => l ++ rounds N l

/-- Plate `v` goes out by `m` cubes along `d` and comes back. -/
def outBack (v : V) (d : Place) (m : Nat) : List (V × Place) :=
  List.replicate m (v, d) ++ List.replicate m (v, (-d.1, -d.2.1, -d.2.2))

theorem under_append {B : Box V} {D : List Place} : ∀ {l l' : List (V × Place)}
    {a b : B.Part → Place}, Under B D (l ++ l') a b → ∃ c, Under B D l a c ∧ Under B D l' c b
  | [], _, a, _, h => ⟨a, .stay, h⟩
  | (_, _) :: _, _, _, _, ⟨c, e, r, move, ok, h⟩ => by
    obtain ⟨f, h1, h2⟩ := under_append h
    exact ⟨f, ⟨c, e, r, move, ok, h1⟩, h2⟩

theorem still_append {B : Box V} : ∀ {l l' : List (V × Place)} {a b : B.Part → Place},
    Still B (l ++ l') a b → ∃ c, Still B l a c ∧ Still B l' c b
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | (_, _) :: _, _, _, _, ⟨c, move, ok, h⟩ => by
    obtain ⟨f, h1, h2⟩ := still_append h
    exact ⟨f, ⟨c, move, ok, h1⟩, h2⟩

theorem still_pushed {B : Box V} {v : V} {d : Place} : ∀ {m : Nat} {a b : B.Part → Place},
    Still B (List.replicate m (v, d)) a b → Pushed B v d m a b
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨c, move, ok, h⟩ => ⟨c, move, ok, still_pushed h⟩

theorem reach_high {B : Box V} {D : List Place} {high : (B.Part → Place) → Nat}
    (H : Height B D high) {a b : B.Part → Place} (r : Reach (Falls B D) a b) :
    b = a ∨ high b < high a := by
  induction r with
  | stay => exact .inl rfl
  | go _ s ih =>
    have := H.falls _ _ s
    rcases ih with e | h
    · subst e
      exact .inr this
    · exact .inr (by omega)

theorem under_high {B : Box V} {D : List Place} {high : (B.Part → Place) → Nat}
    (H : Height B D high) : ∀ {l : List (V × Place)} {a b : B.Part → Place},
    Under B D l a b → Still B l a b ∨ high b < high a
  | [], _, _, h => reach_high H h
  | (v, d) :: _, a, b, ⟨c, e, r, move, ok, h⟩ => by
    have same := H.pushes _ _ _ _ move
    rcases reach_high H r with e' | low
    · subst e'
      rcases under_high H h with still | low
      · exact .inl ⟨e, move, ok, still⟩
      · exact .inr (by omega)
    · have : high b ≤ high e := by
        rcases under_high H h with still | low
        · have : ∀ {l : List (V × Place)} {a b : B.Part → Place}, Still B l a b →
              high b = high a := by
            intro l
            induction l with
            | nil => intro a b h; cases h; rfl
            | cons x l ih =>
              intro a b h
              obtain ⟨c, move, _, h⟩ := h
              rw [ih h, H.pushes _ _ _ _ move]
          exact Nat.le_of_eq (this still)
        · omega
      exact .inr (by omega)

/-- Falls do not move the shown plates. -/
theorem reach_plates {B : Box V} {D : List Place} {a b : B.Part → Place}
    (r : Reach (Falls B D) a b) (v : V) : b (B.shown v) = a (B.shown v) := by
  induction r with
  | stay => rfl
  | go _ s ih =>
    obtain ⟨p, d, hid, _, move, _⟩ := s
    exact (move.2 _ (hid v)).trans ih

theorem under_plates {B : Box V} {D : List Place} {v : V} {d : Place} :
    ∀ {m : Nat} {a b : B.Part → Place}, Under B D (List.replicate m (v, d)) a b →
      ((b (B.shown v)).1 = (a (B.shown v)).1 + m * d.1 ∧
        (b (B.shown v)).2.1 = (a (B.shown v)).2.1 + m * d.2.1 ∧
        (b (B.shown v)).2.2 = (a (B.shown v)).2.2 + m * d.2.2) ∧
      ∀ u, B.shown u ≠ B.shown v → b (B.shown u) = a (B.shown u)
  | 0, _, _, h => by
    refine ⟨?_, fun u _ => reach_plates h u⟩
    rw [reach_plates h v]
    simp
  | m + 1, a, _, ⟨c, e, r, move, _, h⟩ => by
    obtain ⟨⟨h1, h2, h3⟩, rest⟩ := under_plates h
    refine ⟨?_, fun u ne => (rest u ne).trans ((move.2 _ ne).trans (reach_plates r u))⟩
    rw [move.1, reach_plates r v] at h1 h2 h3
    simp only at h1 h2 h3
    have e : ∀ x : Int, ((m + 1 : Nat) : Int) * x = m * x + x := fun x => by
      rw [Int.ofNat_succ, Int.add_mul, Int.one_mul]
    rw [e, e, e]
    omega

/-- Out and back leaves all plates where they were. -/
theorem outBack_plates {B : Box V} {D : List Place} {v : V} {d : Place} {m : Nat}
    {a b : B.Part → Place} (h : Under B D (outBack v d m) a b) (u : V) :
    b (B.shown u) = a (B.shown u) := by
  obtain ⟨c, h1, h2⟩ := under_append h
  obtain ⟨⟨p1, p2, p3⟩, rest⟩ := under_plates h1
  obtain ⟨⟨q1, q2, q3⟩, rest'⟩ := under_plates h2
  by_cases e : B.shown u = B.shown v
  · rw [e]
    simp only [Int.mul_neg] at q1 q2 q3
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · exact (rest' u e).trans (rest u e)

theorem under_play {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {a₀ : B.Part → Place} : ∀ {l : List (V × Place)}, (∀ x, x ∈ l → OneCube x.2) →
    ∀ {k : Nat} {a b : B.Part → Place}, B.Play a₀ k a → Under B D l a b → ∃ m, B.Play a₀ m b
  | [], _, k, _, _, p, h => ⟨k, falls_play ones p h⟩
  | x :: _, one, _, _, _, p, ⟨c, e, r, move, ok, h⟩ =>
    under_play ones (fun y hy => one y (List.mem_cons_of_mem _ hy))
      (.visible (falls_play ones p r) (moved_slide (one x (List.mem_cons_self _ _)) move) ok) h

/-- If a round leaves the plates where they were and is played more often than the height, then
one round goes without any fall. -/
theorem quiet_round {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {high : (B.Part → Place) → Nat} (H : Height B D high) {a₀ : B.Part → Place}
    {l : List (V × Place)} (one : ∀ x, x ∈ l → OneCube x.2)
    (back : ∀ a b, Under B D l a b → ∀ u, b (B.shown u) = a (B.shown u)) :
    ∀ (N : Nat) {k : Nat} {a b : B.Part → Place}, B.Play a₀ k a → high a < N →
      Under B D (rounds N l) a b →
      ∃ m c d, B.Play a₀ m c ∧ (∀ u, c (B.shown u) = a (B.shown u)) ∧ Still B l c d
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, k, a, b, p, h, u => by
    obtain ⟨c, h1, h2⟩ := under_append u
    rcases under_high H h1 with still | low
    · exact ⟨k, a, c, p, fun _ => rfl, still⟩
    · obtain ⟨m, pc⟩ := under_play ones one p h1
      obtain ⟨m', c', d, p', same, still⟩ := quiet_round ones H one back N pc (by omega) h2
      exact ⟨m', c', d, p', fun u => (same u).trans (back _ _ h1 u), still⟩

theorem oneCube_neg {d : Place} (h : OneCube d) : OneCube (-d.1, -d.2.1, -d.2.2) := by
  unfold OneCube Near at h ⊢
  simp only at h ⊢
  omega

theorem outBack_one {v : V} {d : Place} (one : OneCube d) {m : Nat} :
    ∀ x, x ∈ outBack v d m → OneCube x.2 := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]
    exact one
  · rw [List.eq_of_mem_replicate h]
    exact oneCube_neg one

/-- **Weight alone wears out.** Hidden parts only fall, and every fall lowers the number `high`.
The player pushes plate `i` out and back and then plate `j` out and back, again and again. If that
works more often than `high` says, then from the same position of the plates both of them can be
out at the same time. -/
theorem constant_weight {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {high : (B.Part → Place) → Nat} (H : Height B D high) {a₀ a b : B.Part → Place} {k : Nat}
    (p : B.Play a₀ k a) {i j : V} (ne : B.shown j ≠ B.shown i) (rooms : Rooms B a₀ i j)
    {d e : Place} (one : OneCube d) (one' : OneCube e) {m l N : Nat} (often : high a < N)
    (u : Under B D (rounds N (outBack i d m ++ outBack j e l)) a b) :
    ∃ n c f g, B.Play a₀ n c ∧ (∀ v, c (B.shown v) = a (B.shown v)) ∧ Pushed B i d m c f ∧
      Pushed B j e l f g := by
  obtain ⟨n, c, z, pc, same, still⟩ := quiet_round ones H (a₀ := a₀)
    (l := outBack i d m ++ outBack j e l)
    (fun x h => (List.mem_append.mp h).elim (outBack_one one x) (outBack_one one' x))
    (fun a b h u => by
      obtain ⟨c, h1, h2⟩ := under_append h
      exact (outBack_plates h2 u).trans (outBack_plates h1 u)) N p often u
  obtain ⟨c', s1, s2⟩ := still_append still
  obtain ⟨f, t1, t2⟩ := still_append s1
  obtain ⟨g, t3, -⟩ := still_append s2
  have p1 := still_pushed t1
  have p2 := still_pushed t2
  have p3 := still_pushed t3
  have home : c' = c := by
    funext q
    by_cases e : q = B.shown i
    · subst e
      obtain ⟨h1, h2, h3⟩ := pushed_place p1
      obtain ⟨k1, k2, k3⟩ := pushed_place p2
      simp only [Int.mul_neg] at k1 k2 k3
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · exact (pushed_rest p2 q e).trans (pushed_rest p1 q e)
  rw [home] at p3
  obtain ⟨g', h, -⟩ := both_out ne rooms one one' pc p1 p3
  exact ⟨n, c, f, g', pc, same, p1, h⟩

