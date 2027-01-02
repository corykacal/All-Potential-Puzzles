-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The maze of research/universal/ball_cage.md, written out as a set of points, for every
number of states and edges. Coordinates are integers in the unit 1/(20N) for an arbitrary
positive N, so every rational point is covered by some N.

`slab` and `band` are the equal-slice statements behind move (a) of the note. `euclid` shows
that the Euclidean ball has the properties used. `level` and `lane` say where a ball of
radius 1 can be: within 1/4 of one level in front of the back corridors, and within 1/20 of
the middle of one lane behind the grooves, where a level in front of the back corridors is an
end of that edge. The stem, the moves, turning, trays, continuity and path spaces are not
stated here.
-/
namespace BallMaze

/-- Edge `e` joins state `i e` to the higher state `j e`. -/
structure Graph where
  n : Int
  m : Int
  i : Int → Int
  j : Int → Int
  ends : ∀ e, 1 ≤ e → e ≤ m → 1 ≤ i e ∧ i e < j e ∧ j e ≤ n

variable (G : Graph) (N : Int)

def Groove (s x y z : Int) : Prop :=
  1 ≤ s ∧ s ≤ G.n ∧ -40*N < x ∧ x < 21*N ∧ -21*N < y ∧ y < 80*(N*G.m) + 101*N ∧
    80*(N*s) - 21*N < z ∧ z < 80*(N*s) + 21*N

def Tunnel (e s x y z : Int) : Prop :=
  0 < x ∧ x < 240*N ∧ 80*(N*e) - 21*N < y ∧ y < 80*(N*e) + 21*N ∧
    80*(N*s) - 21*N < z ∧ z < 80*(N*s) + 21*N

def Corridor (e x y z : Int) : Prop :=
  220*N < x ∧ x < 300*N ∧ 80*(N*e) - 21*N < y ∧ y < 80*(N*e) + 21*N ∧
    80*(N*G.i e) - 21*N < z ∧ z < 80*(N*G.j e) + 21*N

def Slit (e x y z : Int) : Prop :=
  -40*N < x ∧ x < 240*N ∧ 80*(N*e) - 12*N < y ∧ y < 80*(N*e) + 12*N ∧
    80*(N*G.i e) < z ∧ z < 80*(N*G.j e)

/-- The part of the block that is removed behind its front pocket. -/
def Hollow (x y z : Int) : Prop :=
  (∃ s, Groove G N s x y z) ∨ ∃ e, 1 ≤ e ∧ e ≤ G.m ∧
    (Tunnel N e (G.i e) x y z ∨ Tunnel N e (G.j e) x y z ∨ Corridor G N e x y z ∨ Slit G N e x y z)

variable {G : Graph} {N : Int}

theorem gap (N0 : 0 < N) {s t : Int} (h : s < t) : N*s + N ≤ N*t := by
  have := Int.mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega) (Int.le_of_lt N0)
  rw [Int.mul_add, Int.mul_one] at this; exact this

theorem le_of_near (N0 : 0 < N) {s t : Int} (h : N*s < N*t + N) : s ≤ t := by
  by_cases c : t < s
  · have := gap N0 c; omega
  · omega

theorem mono (N0 : 0 < N) {s t : Int} (h : s ≤ t) : N*s ≤ N*t :=
  Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt N0)

/-! ### Equal slices -/

/-- All heights within `h` of a level have the same horizontal slice. -/
theorem slab (N0 : 0 < N) {s x y z z' : Int}
    (a : 80*(N*s) - 21*N < z) (b : z < 80*(N*s) + 21*N)
    (a' : 80*(N*s) - 21*N < z') (b' : z' < 80*(N*s) + 21*N)
    (H : Hollow G N x y z) : Hollow G N x y z' := by
  rcases H with ⟨t, t1, tn, g⟩ | ⟨e, e1, em, H⟩
  · have p := le_of_near N0 (show N*s < N*t + N by omega)
    have q := le_of_near N0 (show N*t < N*s + N by omega)
    have : t = s := by omega
    subst this
    exact .inl ⟨t, t1, tn, by omega⟩
  · obtain ⟨i1, ij, jn⟩ := G.ends e e1 em
    have ey := mono N0 e1
    have ey' := mono N0 em
    rw [Int.mul_one] at ey
    rcases H with g | g | g | g
    · have p := le_of_near N0 (show N*s < N*G.i e + N by unfold Tunnel at g; omega)
      have q := le_of_near N0 (show N*G.i e < N*s + N by unfold Tunnel at g; omega)
      have : s = G.i e := by omega
      subst this
      exact .inr ⟨e, e1, em, .inl (by unfold Tunnel at *; omega)⟩
    · have p := le_of_near N0 (show N*s < N*G.j e + N by unfold Tunnel at g; omega)
      have q := le_of_near N0 (show N*G.j e < N*s + N by unfold Tunnel at g; omega)
      have : s = G.j e := by omega
      subst this
      exact .inr ⟨e, e1, em, .inr (.inl (by unfold Tunnel at *; omega))⟩
    · unfold Corridor at g
      have p := mono N0 (le_of_near N0 (show N*s < N*G.j e + N by omega))
      have q := mono N0 (le_of_near N0 (show N*G.i e < N*s + N by omega))
      exact .inr ⟨e, e1, em, .inr (.inr (.inl (by unfold Corridor; omega)))⟩
    · unfold Slit at g
      have p := le_of_near N0 (show N*s < N*G.j e + N by omega)
      have q := le_of_near N0 (show N*G.i e < N*s + N by omega)
      by_cases front : x < 21*N
      · exact .inl ⟨s, by omega, by omega, by omega⟩
      · by_cases lo : s = G.i e
        · subst lo; exact .inr ⟨e, e1, em, .inl (by unfold Tunnel; omega)⟩
        · by_cases hi : s = G.j e
          · subst hi; exact .inr ⟨e, e1, em, .inr (.inl (by unfold Tunnel; omega))⟩
          · have := gap N0 (show s < G.j e by omega)
            have := gap N0 (show G.i e < s by omega)
            exact .inr ⟨e, e1, em, .inr (.inr (.inr (by unfold Slit; omega)))⟩

/-- All heights between the slabs of two neighboring levels have the same slice. -/
theorem band (N0 : 0 < N) {s x y z z' : Int}
    (a : 80*(N*s) + 21*N ≤ z) (b : z ≤ 80*(N*s) + 59*N)
    (a' : 80*(N*s) + 21*N ≤ z') (b' : z' ≤ 80*(N*s) + 59*N)
    (H : Hollow G N x y z) : Hollow G N x y z' := by
  have off : ∀ t, 80*(N*t) - 21*N < z → z < 80*(N*t) + 21*N → False := by
    intro t p q
    by_cases c : t ≤ s
    · have := mono N0 c; omega
    · have := gap N0 (show s < t by omega); omega
  rcases H with ⟨t, _, _, g⟩ | ⟨e, e1, em, H⟩
  · exact (off t (by omega) (by omega)).elim
  · rcases H with g | g | g | g
    · exact (off (G.i e) (by unfold Tunnel at g; omega) (by unfold Tunnel at g; omega)).elim
    · exact (off (G.j e) (by unfold Tunnel at g; omega) (by unfold Tunnel at g; omega)).elim
    · unfold Corridor at g
      have q := mono N0 (le_of_near N0 (show N*G.i e < N*s + N by omega))
      have p : s < G.j e := by
        by_cases c : G.j e ≤ s
        · have := mono N0 c; omega
        · omega
      have p := gap N0 p
      exact .inr ⟨e, e1, em, .inr (.inr (.inl (by unfold Corridor; omega)))⟩
    · unfold Slit at g
      have q := mono N0 (le_of_near N0 (show N*G.i e < N*s + N by omega))
      have p : s < G.j e := by
        by_cases c : G.j e ≤ s
        · have := mono N0 c; omega
        · omega
      have p := gap N0 p
      exact .inr ⟨e, e1, em, .inr (.inr (.inr (by unfold Slit; omega)))⟩

/-! ### Balls -/

/-- What is used of the open ball of radius 1, that is `20N`. -/
structure Ball (N : Int) (B : Int → Int → Int → Prop) : Prop where
  round : ∀ a b c a' b' c', B a b c → a'.natAbs ≤ a.natAbs → b'.natAbs ≤ b.natAbs →
    c'.natAbs ≤ c.natAbs → B a' b' c'
  size : ∀ a b c, B a b c → a.natAbs < 20*N ∧ b.natAbs < 20*N ∧ c.natAbs < 20*N
  long : B 0 (20*N-1) 0
  wide : ∀ c : Int, c.natAbs < 16*N → B 0 (12*N) c

theorem sq_mono {a b : Int} (h : a.natAbs ≤ b.natAbs) : a*a ≤ b*b := by
  have := Nat.mul_le_mul h h
  rw [← Int.natAbs_mul_self (a := a), ← Int.natAbs_mul_self (a := b)]
  exact Int.ofNat_le.mpr this

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  rw [← Int.natAbs_mul_self (a := a)]; exact Int.ofNat_nonneg _

/-- The Euclidean ball qualifies. -/
theorem euclid (N0 : 0 < N) : Ball N (fun a b c => a*a + b*b + c*c < 400*(N*N)) := by
  have sq : ∀ k x : Int, (k*N)*(x*N) = (k*x)*(N*N) := by
    intro k x; simp [Int.mul_assoc, Int.mul_left_comm]
  have small : ∀ x : Int, x*x < 400*(N*N) → (x.natAbs : Int) < 20*N := by
    intro x hx
    by_cases c : 20*N ≤ x.natAbs
    · have := sq_mono (a := 20*N) (b := x) (by omega)
      rw [sq] at this; omega
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c a' b' c' h p q r
    have := sq_mono p; have := sq_mono q; have := sq_mono r
    show _ < _; have h : a*a + b*b + c*c < 400*(N*N) := h; omega
  · intro a b c h
    have h : a*a + b*b + c*c < 400*(N*N) := h
    have := sq_nonneg a; have := sq_nonneg b; have := sq_nonneg c
    exact ⟨small a (by omega), small b (by omega), small c (by omega)⟩
  · show 0*0 + (20*N-1)*(20*N-1) + 0*0 < 400*(N*N)
    have : (20*N-1)*(20*N-1) = 400*(N*N) - 40*N + 1 := by
      rw [Int.sub_mul, Int.mul_sub, sq]; omega
    omega
  · intro c h
    show 0*0 + (12*N)*(12*N) + c*c < 400*(N*N)
    have a := sq_mono (a := c) (b := 16*N-1) (by omega)
    have b : (16*N-1)*(16*N-1) = 256*(N*N) - 32*N + 1 := by
      rw [Int.sub_mul, Int.mul_sub, sq]; omega
    rw [sq]; omega

variable {B : Int → Int → Int → Prop}

/-- Every point of the ball about `(x,y,z)` lies in the hollow. -/
def Fits (G : Graph) (N : Int) (B : Int → Int → Int → Prop) (x y z : Int) : Prop :=
  ∀ a b c, B a b c → Hollow G N (x+a) (y+b) (z+c)

theorem Ball.center (h : Ball N B) : B 0 0 0 :=
  h.round _ _ _ 0 0 0 h.long (Nat.le_refl _) (by omega) (Nat.le_refl _)

/-- Every point of the hollow near a level belongs to an existing state. -/
theorem state (N0 : 0 < N) {s x y z : Int} (H : Hollow G N x y z)
    (a : 80*(N*s) - 21*N < z) (b : z < 80*(N*s) + 21*N) : 1 ≤ s ∧ s ≤ G.n := by
  rcases H with ⟨t, t1, tn, g⟩ | ⟨e, e1, em, H⟩
  · have p := le_of_near N0 (show N*s < N*t + N by omega)
    have q := le_of_near N0 (show N*t < N*s + N by omega)
    omega
  · obtain ⟨i1, ij, jn⟩ := G.ends e e1 em
    have ij' := gap N0 ij
    have p := le_of_near N0 (show N*s < N*G.j e + N by
      rcases H with g | g | g | g <;> simp only [Tunnel, Corridor, Slit] at g <;> omega)
    have q := le_of_near N0 (show N*G.i e < N*s + N by
      rcases H with g | g | g | g <;> simp only [Tunnel, Corridor, Slit] at g <;> omega)
    omega

/-- In front of the back corridors a fitting ball is within 1/4 of one level. -/
theorem level (N0 : 0 < N) (ball : Ball N B) {x y z : Int} (fit : Fits G N B x y z)
    (front : x ≤ 220*N) : ∃ s, 1 ≤ s ∧ s ≤ G.n ∧ 80*(N*s) - 5*N ≤ z ∧ z ≤ 80*(N*s) + 5*N := by
  have pos : 0 < 80*N := by omega
  have d := Int.emod_add_ediv z (80*N)
  have r0 := Int.emod_nonneg z (show 80*N ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos z pos
  rw [Int.mul_assoc] at d
  generalize z / (80*N) = s at *
  generalize z % (80*N) = r at *
  have mid := fit 0 0 0 ball.center
  simp only [Int.add_zero] at mid
  by_cases lo : r ≤ 5*N
  · have := state N0 (s := s) mid (by omega) (by omega)
    exact ⟨s, by omega, by omega, by omega, by omega⟩
  by_cases hi : 75*N ≤ r
  · have e : N*(s+1) = N*s + N := by rw [Int.mul_add, Int.mul_one]
    have := state N0 (s := s+1) mid (by omega) (by omega)
    exact ⟨s+1, by omega, by omega, by omega, by omega⟩
  exfalso
  have ⟨c, c1, c2, c3⟩ : ∃ c : Int, c.natAbs < 16*N ∧ 21*N ≤ r + c ∧ r + c ≤ 59*N := by
    by_cases p : r < 21*N
    · exact ⟨21*N - r, by omega, by omega, by omega⟩
    by_cases q : 59*N < r
    · exact ⟨59*N - r, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩
  have thin : ∀ b, Hollow G N (x+0) (y+b) (z+c) →
      ∃ e, 80*(N*e) - 12*N < y+b ∧ y+b < 80*(N*e) + 12*N := by
    intro b H
    have off : ∀ t, 80*(N*t) - 21*N < z+c → z+c < 80*(N*t) + 21*N → False := by
      intro t p q
      by_cases c : t ≤ s
      · have := mono N0 c; omega
      · have := gap N0 (show s < t by omega); omega
    rcases H with ⟨t, _, _, g⟩ | ⟨e, _, _, g | g | g | g⟩
    · exact (off t (by omega) (by omega)).elim
    · exact (off (G.i e) (by unfold Tunnel at g; omega) (by unfold Tunnel at g; omega)).elim
    · exact (off (G.j e) (by unfold Tunnel at g; omega) (by unfold Tunnel at g; omega)).elim
    · unfold Corridor at g; omega
    · unfold Slit at g; exact ⟨e, by omega, by omega⟩
  have w := ball.wide c c1
  have ⟨e, e1, e2⟩ := thin _ (fit _ _ _ w)
  have ⟨f, f1, f2⟩ := thin _ (fit 0 (-(12*N)) c
    (ball.round _ _ _ _ _ _ w (Nat.le_refl _) (by omega) (Nat.le_refl _)))
  by_cases ef : e ≤ f
  · have := mono N0 ef; omega
  · have g := gap N0 (show f < e by omega)
    have ⟨k, k1, k2⟩ := thin 0 (fit 0 0 c
      (ball.round _ _ _ _ _ _ w (Nat.le_refl _) (by omega) (Nat.le_refl _)))
    by_cases kf : k ≤ f
    · have := mono N0 kf; omega
    · have := gap N0 (show f < k by omega)
      omega

/-- Behind the grooves a fitting ball is within 1/20 of the middle of one lane, and its
height is between the two ends of that edge, up to 1/20. -/
theorem lane (N0 : 0 < N) (ball : Ball N B) {x y z : Int} (fit : Fits G N B x y z)
    (back : 21*N ≤ x) : ∃ e, 1 ≤ e ∧ e ≤ G.m ∧ 80*(N*e) - N ≤ y ∧ y ≤ 80*(N*e) + N ∧
      Hollow G N x y z ∧
      (220*N < x ∨ ∀ s, 80*(N*s) - 5*N ≤ z → z ≤ 80*(N*s) + 5*N → s = G.i e ∨ s = G.j e) := by
  have mid := fit 0 0 0 ball.center
  have up := fit _ _ _ ball.long
  have down := fit 0 (-(20*N-1)) 0
    (ball.round _ _ _ _ _ _ ball.long (Nat.le_refl _) (by omega) (Nat.le_refl _))
  simp only [Int.add_zero] at mid up down
  have inlane : ∀ b, Hollow G N x b z → ∃ e, 1 ≤ e ∧ e ≤ G.m ∧
      80*(N*e) - 21*N < b ∧ b < 80*(N*e) + 21*N := by
    intro b H
    rcases H with ⟨t, _, _, g⟩ | ⟨e, e1, em, H⟩
    · omega
    · exact ⟨e, e1, em, by
        rcases H with g | g | g | g <;> simp only [Tunnel, Corridor, Slit] at g <;> omega⟩
  have ⟨e, e1, em, p, q⟩ := inlane _ mid
  have ⟨f, _, _, f1, f2⟩ := inlane _ up
  have ⟨g, _, _, g1, g2⟩ := inlane _ down
  have hf : f = e := by
    have := le_of_near N0 (show N*f < N*e + N by omega)
    have := le_of_near N0 (show N*e < N*f + N by omega)
    omega
  have hg : g = e := by
    have := le_of_near N0 (show N*g < N*e + N by omega)
    have := le_of_near N0 (show N*e < N*g + N by omega)
    omega
  subst hf; subst hg
  refine ⟨_, e1, em, by omega, by omega, mid, ?_⟩
  by_cases far : 220*N < x
  · exact .inl far
  refine .inr fun s s1 s2 => ?_
  rcases up with ⟨t, _, _, h⟩ | ⟨k, _, _, H⟩
  · omega
  · have same : 80*(N*k) - 21*N < y + (20*N-1) ∧ y + (20*N-1) < 80*(N*k) + 21*N := by
      rcases H with h | h | h | h <;> simp only [Tunnel, Corridor, Slit] at h <;> omega
    have hk : k = g := by
      have := le_of_near N0 (show N*k < N*g + N by omega)
      have := le_of_near N0 (show N*g < N*k + N by omega)
      omega
    subst hk
    rcases H with h | h | h | h
    · unfold Tunnel at h
      have := le_of_near N0 (show N*s < N*G.i k + N by omega)
      have := le_of_near N0 (show N*G.i k < N*s + N by omega)
      exact .inl (by omega)
    · unfold Tunnel at h
      have := le_of_near N0 (show N*s < N*G.j k + N by omega)
      have := le_of_near N0 (show N*G.j k < N*s + N by omega)
      exact .inr (by omega)
    · unfold Corridor at h; omega
    · unfold Slit at h; omega

#print axioms BallMaze.slab
#print axioms BallMaze.band
#print axioms BallMaze.euclid
#print axioms BallMaze.level
#print axioms BallMaze.lane
