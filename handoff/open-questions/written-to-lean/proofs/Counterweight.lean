-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The clip game of Counterweight on two rings of any lengths.

The board has a Start, a Hub, a Goal and two rings of p and q core stations. Every core station has
a spoke to the Hub. A lap around the first ring moves a clip up by p, one notch for each ring row. A
lap around the second ring moves it down by q. The clip must stay on a scale from 0 to C. The player
enters through the gate, makes at least one lap, and may leave for the Goal when the clip is at 0.
The cost is the number of rows crossed. Below g is the greatest common divisor of p and q.

* `least_scale`: the Goal can be reached exactly if C is at least p+q-g.
* `exact_cost`: then the fewest crossings are 2+2(pq+p+q)/g, whatever C is.
* `every_length`: every play that reaches the Goal has 2 crossings for the gate and the exit, and
  between them a multiple of 2(pq+p+q)/g crossings.
* `forced`: if C is also below p+q, every play is a repetition of one fixed block between the gate
  and the exit. `one_of_each_length`: so the shortest play is the only one of its length.
* `shortest_count`: if p+q+(k-1)g <= C < p+q+kg, where k >= 1 and kg is at most p and at most q,
  there are exactly 2^(k-1) shortest plays.
* `sixteen_and_sixty_four`, `one_notch_less`: two rings of five cost 16 crossings and rings of three
  and seven cost 64, each with one shortest play on the scale 0 to 9. On the scale 0 to 8 only the
  second sheet becomes impossible.
* `two_triangles`, `one_six_cycle`, `three_and_seven_counts`: the other small examples.
* `quadratic_gap`: for odd m >= 5 two rings of m cost 2m+6, and rings of m-2 and m+2 cost
  2m^2+4m-6, which needs the whole scale 0 to 2m-1.
* `step_row`, `first_return`: every step of the game crosses one row of the board, and a lap ends at
  the first return to the station where it began.

What the words mean. `Row p q` lists the rows of the board. `Step p q C` is one crossing under the
rules, and `Success p q C L` says that L is the list of the states that a play from Start to Goal
enters. So the length of L is the number of crossings, and two plays count as different if they
cross different rows. `price p q` is the cost above.

Not covered: that both sheets have the same cost for covering every row and the same counts of
walks, the referee who sees one bit per crossing, the smallest number of changed rows, and every
statement about a built board. The player keeps to the rules of the clip. The board does not
enforce them.

See research/puzzles/overlays.md.
-/

namespace Counterweight

/-! ## Whole numbers -/

/-- For positive `a` and `b` some multiple of `a` is `gcd a b` short of a multiple of `b`, and the
other way around. -/
theorem short_by_gcd : ∀ k a b : Nat, a + b ≤ k → 0 < a → 0 < b →
    (∃ u v, u * a + Nat.gcd a b = v * b) ∧ (∃ u v, u * b + Nat.gcd a b = v * a) := by
  intro k
  induction k with
  | zero => intro a b h ha; omega
  | succ k ih =>
    intro a b h ha hb
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · obtain ⟨⟨u,v,h1⟩,⟨u',v',h2⟩⟩ := ih a (b-a) (by omega) ha (by omega)
      have e : b = (b - a) + 1 * a := by omega
      have g : Nat.gcd a (b - a) = Nat.gcd a b := by
        conv => rhs; rw [e]
        exact (Nat.gcd_add_mul_self a (b-a) 1).symm
      rw [g] at h1 h2
      refine ⟨⟨u+v,v,?_⟩,⟨u',v'+u',?_⟩⟩
      · have : v * b = v * (b-a) + v * a := by rw [← Nat.mul_add]; congr 1; omega
        rw [Nat.add_mul]; omega
      · have : u' * b = u' * (b-a) + u' * a := by rw [← Nat.mul_add]; congr 1; omega
        rw [Nat.add_mul]; omega
    · subst hab
      exact ⟨⟨0,1,by simp⟩,⟨0,1,by simp⟩⟩
    · obtain ⟨⟨u,v,h1⟩,⟨u',v',h2⟩⟩ := ih (a-b) b (by omega) (by omega) hb
      have e : a = (a - b) + 1 * b := by omega
      have g : Nat.gcd (a - b) b = Nat.gcd a b := by
        rw [Nat.gcd_comm, Nat.gcd_comm a b]
        conv => rhs; rw [e]
        exact (Nat.gcd_add_mul_self b (a-b) 1).symm
      rw [g] at h1 h2
      refine ⟨⟨u,v+u,?_⟩,⟨u'+v',v',?_⟩⟩
      · have : u * a = u * (a-b) + u * b := by rw [← Nat.mul_add]; congr 1; omega
        rw [Nat.add_mul]; omega
      · have : v' * a = v' * (a-b) + v' * b := by rw [← Nat.mul_add]; congr 1; omega
        rw [Nat.add_mul]; omega

/-- The two lengths with their common divisor taken out. -/
structure Split (p q g P Q : Nat) : Prop where
  p_eq : p = P * g
  q_eq : q = Q * g
  gcd_eq : Nat.gcd p q = g
  g_pos : 0 < g
  P_pos : 0 < P
  Q_pos : 0 < Q

theorem split {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    Split p q (Nat.gcd p q) (p / Nat.gcd p q) (q / Nat.gcd p q) where
  p_eq := (Nat.div_mul_cancel (Nat.gcd_dvd_left p q)).symm
  q_eq := (Nat.div_mul_cancel (Nat.gcd_dvd_right p q)).symm
  gcd_eq := rfl
  g_pos := Nat.gcd_pos_of_pos_left q hp
  P_pos := Nat.div_gcd_pos_of_pos_left q hp
  Q_pos := Nat.div_gcd_pos_of_pos_right p hq

section
variable {p q g P Q : Nat}

theorem Split.sum (s : Split p q g P Q) : p + q = (P + Q) * g := by
  rw [Nat.add_mul, ← s.p_eq, ← s.q_eq]

/-- `x` laps of length `p` balance `y` laps of length `q` only in the proportion `Q : P`. -/
theorem Split.ratio (s : Split p q g P Q) {x y : Nat} (h : x * p = y * q) :
    ∃ a, x = a * Q ∧ y = a * P := by
  have h1 : q ∣ x * g := by
    rw [← s.gcd_eq, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd ⟨y, by rw [h, Nat.mul_comm]⟩ ⟨x, by rw [Nat.mul_comm]⟩
  rw [s.q_eq] at h1
  obtain ⟨a,ha⟩ := Nat.dvd_of_mul_dvd_mul_right s.g_pos h1
  refine ⟨a, by rw [ha, Nat.mul_comm], ?_⟩
  subst ha
  have hq : 0 < q := by rw [s.q_eq]; exact Nat.mul_pos s.Q_pos s.g_pos
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [← h]
  calc Q * a * p = a * P * (Q * g) := by rw [s.p_eq]; ac_rfl
    _ = a * P * q := by rw [← s.q_eq]

/-- Fewer than `P + Q` laps of length `p` reach every multiple of `g`, here the last one. -/
theorem Split.last_residue (s : Split p q g P Q) :
    ∃ u m, u < P + Q ∧ u * p + g = m * (p + q) := by
  have hp : 0 < p := by rw [s.p_eq]; exact Nat.mul_pos s.P_pos s.g_pos
  obtain ⟨u,m,h⟩ := (short_by_gcd _ p (p+q) (Nat.le_refl _) hp (by omega)).1
  have g1 : Nat.gcd p (p+q) = g := by
    have := Nat.gcd_add_mul_self p q 1
    rw [Nat.one_mul, Nat.add_comm q p] at this
    rw [this, s.gcd_eq]
  rw [g1] at h
  have hN : 0 < P + Q := by have := s.P_pos; omega
  have e := Nat.div_add_mod u (P+Q)
  have turn : (P + Q) * (u / (P+Q)) * p = (u / (P+Q) * P) * (p+q) := by
    rw [s.sum, s.p_eq]; ac_rfl
  refine ⟨u % (P+Q), m - u / (P+Q) * P, Nat.mod_lt _ hN, ?_⟩
  rw [← e, Nat.add_mul, turn] at h
  rw [Nat.mul_sub_right_distrib]; omega

theorem Split.period (s : Split p q g P Q) : (P + Q) * p = P * (p + q) := by
  rw [s.sum]; conv => lhs; rw [s.p_eq]
  ac_rfl

/-- The cost of one block, `2(pq+p+q)/g`. -/
theorem Split.cost (s : Split p q g P Q) :
    Q * (p + 2) + P * (q + 2) = 2 * ((p * q + p + q) / g) := by
  have e : p * q + p + q = (P * q + P + Q) * g := by
    rw [Nat.add_mul, Nat.add_mul, ← s.p_eq, ← s.q_eq, Nat.mul_right_comm, ← s.p_eq]
  have c : Q * p = P * q := by rw [s.p_eq, s.q_eq]; ac_rfl
  rw [e, Nat.mul_div_cancel _ s.g_pos, Nat.mul_add, Nat.mul_add, c]; omega

end

/-! ## Laps and the balance -/

/-- Laps taken in order, from balance `b` to balance `c` on a scale from 0 to `C`. `true` earns a
lap of length `p`, `false` spends a lap of length `q`. -/
def Run (p q C : Nat) : Nat → List Bool → Nat → Prop
  | b, [], c => b = c
  | b, true :: l, c => b + p ≤ C ∧ Run p q C (b+p) l c
  | b, false :: l, c => q ≤ b ∧ Run p q C (b-q) l c

instance : ∀ (b : Nat) (l : List Bool) (c : Nat), Decidable (Run p q C b l c)
  | b, [], c => inferInstanceAs (Decidable (b = c))
  | b, true :: l, c =>
    have := instDecidableRun (p := p) (q := q) (C := C) (b+p) l c
    inferInstanceAs (Decidable (_ ∧ _))
  | b, false :: l, c =>
    have := instDecidableRun (p := p) (q := q) (C := C) (b-q) l c
    inferInstanceAs (Decidable (_ ∧ _))

/-- How many laps earn, and how many spend. -/
def earns : List Bool → Nat
  | [] => 0
  | a :: l => (if a then 1 else 0) + earns l
def spends : List Bool → Nat
  | [] => 0
  | a :: l => (if a then 0 else 1) + spends l

section
variable {p q C b c d g P Q : Nat} {l l' : List Bool}

theorem earns_spends (l : List Bool) : earns l + spends l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [earns, spends] <;> omega

theorem Run.count : ∀ {l : List Bool} {b : Nat}, Run p q C b l c →
    b + earns l * p = c + spends l * q
  | [], b, h => by simp [Run] at h; simp [earns, spends, h]
  | true :: l, b, h => by
    have := Run.count h.2
    simp only [earns, spends, if_true, Nat.add_mul, Nat.one_mul, Nat.zero_mul] at *; omega
  | false :: l, b, h => by
    have := Run.count h.2
    have := h.1
    simp [earns, spends, Nat.add_mul, Nat.one_mul, Nat.zero_mul] at *; omega

theorem Run.split : ∀ {l : List Bool} {b : Nat}, Run p q C b (l ++ l') c ↔
    ∃ d, Run p q C b l d ∧ Run p q C d l' c
  | [], b => by simp [Run]
  | true :: l, b => by
    show _ ∧ Run p q C _ (l ++ l') c ↔ _
    rw [Run.split (l := l)]
    simp only [Run, and_assoc, exists_and_left]
  | false :: l, b => by
    show _ ∧ Run p q C _ (l ++ l') c ↔ _
    rw [Run.split (l := l)]
    simp only [Run, and_assoc, exists_and_left]

theorem Run.top : ∀ {l : List Bool} {b : Nat}, Run p q C b l c → b ≤ C → c ≤ C
  | [], b, h, hb => by simp [Run] at h; omega
  | true :: l, b, h, _ => Run.top h.2 h.1
  | false :: l, b, h, hb => Run.top h.2 (by omega)

/-- The balance modulo `p + q` depends on the number of laps only. -/
theorem Run.residue (h : Run p q C b l c) : b + l.length * p = c + spends l * (p + q) := by
  have h1 := h.count
  rw [← earns_spends l, Nat.add_mul, Nat.mul_add]; omega

/-- A nonempty list of laps that returns to zero uses `Q` and `P` laps, or a multiple. -/
theorem Run.closed (s : Split p q g P Q) (h : Run p q C 0 l 0) :
    ∃ a, earns l = a * Q ∧ spends l = a * P ∧ l.length = a * (P + Q) := by
  have h1 := h.count
  obtain ⟨a,h2,h3⟩ := s.ratio (x := earns l) (y := spends l) (by omega)
  exact ⟨a,h2,h3, by rw [← earns_spends, h2, h3, Nat.mul_add, Nat.add_comm]⟩

/-- Every success needs a scale that reaches at least `p + q - g`. -/
theorem Run.scale (s : Split p q g P Q) (h : Run p q C 0 l 0) (hl : l ≠ []) : p + q - g ≤ C := by
  obtain ⟨a,-,-,h3⟩ := h.closed s
  obtain ⟨u,m,hu,hm⟩ := s.last_residue
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at h3; exact absurd h3 hl
    · exact h0
  have hlen : u ≤ l.length := by
    have : 1 * (P + Q) ≤ a * (P + Q) := Nat.mul_le_mul_right _ ha
    omega
  rw [← List.take_append_drop u l] at h
  obtain ⟨d,h1,-⟩ := Run.split.mp h
  have r := h1.residue
  rw [List.length_take, Nat.min_eq_left hlen] at r
  have top := h1.top (Nat.zero_le _)
  -- `d + g` is a positive multiple of `p + q`
  have : d + g = (m - spends (l.take u)) * (p + q) := by rw [Nat.mul_sub_right_distrib]; omega
  have pos := s.g_pos
  have : 0 < m - spends (l.take u) := by
    rcases Nat.eq_zero_or_pos (m - spends (l.take u)) with h0 | h0
    · rw [h0] at this; omega
    · exact h0
  have : 1 * (p+q) ≤ (m - spends (l.take u)) * (p + q) := Nat.mul_le_mul_right _ this
  omega

end

/-! ## The forced route -/

/-- The laps of the route that keeps the balance below `p + q`, `k` laps from balance `b`: earn while
this stays below `p + q`, otherwise spend. -/
def canon (p q : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | b, k+1 => if b + p < p + q then true :: canon p q (b+p) k else false :: canon p q (b-q) k

section
variable {p q C b c d g P Q : Nat} {l l' : List Bool}

theorem canon_length : ∀ (k b : Nat), (canon p q b k).length = k
  | 0, _ => rfl
  | k+1, b => by
    simp only [canon]; split <;> simp [canon_length k]

/-- Below `p + q` there is only one legal lap from each balance. -/
theorem Run.forced (hC : C < p + q) : ∀ {l : List Bool} {b : Nat}, Run p q C b l c → b ≤ C →
    l = canon p q b l.length
  | [], _, _, _ => rfl
  | true :: l, b, h, _ => by
    have h1 := h.1
    have := Run.forced hC h.2 h1
    simp only [List.length_cons, canon]
    rw [if_pos (by omega), ← this]
  | false :: l, b, h, hb => by
    have h1 := h.1
    have := Run.forced hC h.2 (by omega)
    simp only [List.length_cons, canon]
    rw [if_neg (by omega), ← this]

/-- The forced route is legal on every scale that reaches `p + q - g`. -/
theorem canon_run (s : Split p q g P Q) (hC : p + q - g ≤ C) : ∀ k b, g ∣ b → b < p + q →
    ∃ c, c < p + q ∧ Run p q C b (canon p q b k) c
  | 0, b, _, hb => ⟨b,hb,rfl⟩
  | k+1, b, hg, hb => by
    have gp : g ∣ p := ⟨P, by rw [Nat.mul_comm]; exact s.p_eq⟩
    have gq : g ∣ q := ⟨Q, by rw [Nat.mul_comm]; exact s.q_eq⟩
    simp only [canon]
    split
    · rename_i h
      obtain ⟨c,h1,h2⟩ := canon_run s hC k (b+p) (Nat.dvd_add hg gp) h
      refine ⟨c,h1,?_,h2⟩
      have : g ∣ (p + q) - (b + p) := Nat.dvd_sub (by omega) (Nat.dvd_add gp gq) (Nat.dvd_add hg gp)
      have := Nat.le_of_dvd (by omega) this
      omega
    · rename_i h
      obtain ⟨c,h1,h2⟩ := canon_run s hC k (b-q) (Nat.dvd_sub (by omega) hg gq) (by omega)
      exact ⟨c,h1,by omega,h2⟩

/-- The `P + Q` laps of one block. -/
def block (p q : Nat) : List Bool := canon p q 0 ((p + q) / Nat.gcd p q)

theorem Split.block_eq (s : Split p q g P Q) : block p q = canon p q 0 (P + Q) := by
  rw [block, s.gcd_eq, s.sum, Nat.mul_div_cancel _ s.g_pos]

theorem block_run (s : Split p q g P Q) (hC : p + q - g ≤ C) : Run p q C 0 (block p q) 0 := by
  rw [s.block_eq]
  have hp : 0 < p := by rw [s.p_eq]; exact Nat.mul_pos s.P_pos s.g_pos
  obtain ⟨c,h1,h2⟩ := canon_run s hC (P+Q) 0 (Nat.dvd_zero _) (by omega)
  have r := h2.residue
  rw [canon_length, s.period] at r
  have : c = (P - spends (canon p q 0 (P+Q))) * (p+q) := by rw [Nat.mul_sub_right_distrib]; omega
  have : c = 0 := by
    rcases Nat.eq_zero_or_pos (P - spends (canon p q 0 (P+Q))) with h0 | h0
    · rw [h0] at this; omega
    · have : 1 * (p+q) ≤ (P - spends (canon p q 0 (P+Q))) * (p + q) := Nat.mul_le_mul_right _ h0
      omega
  subst this; exact h2

/-- The block `a` times. -/
def repeated (a : Nat) (l : List Bool) : List Bool := (List.replicate a l).join

theorem repeated_succ (a : Nat) (l : List Bool) : repeated (a+1) l = l ++ repeated a l := rfl

theorem repeated_run (h : Run p q C 0 l 0) : ∀ a, Run p q C 0 (repeated a l) 0
  | 0 => rfl
  | a+1 => by rw [repeated_succ]; exact Run.split.mpr ⟨0,h,repeated_run h a⟩

theorem repeated_length (l : List Bool) : ∀ a, (repeated a l).length = a * l.length
  | 0 => by simp [repeated]
  | a+1 => by rw [repeated_succ, List.length_append, repeated_length l a, Nat.add_mul]; omega

/-- Below `p + q` the closed lists of laps are exactly the repetitions of one block. -/
theorem closed_iff (s : Split p q g P Q) (h1 : p + q - g ≤ C) (h2 : C < p + q) :
    Run p q C 0 l 0 ↔ ∃ a, l = repeated a (block p q) := by
  constructor
  · intro h
    obtain ⟨a,-,-,h3⟩ := h.closed s
    refine ⟨a,?_⟩
    have b := repeated_run (block_run s h1) a
    have e : (repeated a (block p q)).length = l.length := by
      rw [repeated_length, h3, s.block_eq, canon_length]
    rw [h.forced h2 (Nat.zero_le _), b.forced h2 (Nat.zero_le _), e]
  · rintro ⟨a,rfl⟩
    exact repeated_run (block_run s h1) a

end

/-! ## The board and the game, one crossing at a time -/

/-- The stations. The core stations are numbered from 0, so `core 0` is the letter A. -/
inductive Station where
  | start
  | hub
  | goal
  | core (i : Nat)
deriving DecidableEq, Repr

/-- The rows of the sheet whose core stations form a ring of `p` and then a ring of `q`. Every core
station has a spoke to the Hub. A row may be crossed in both directions. -/
inductive Row (p q : Nat) : Station → Station → Prop where
  | gate : Row p q .start .hub
  | exit : Row p q .hub .goal
  | spoke (i) : i < p + q → Row p q .hub (.core i)
  | first (i) : i < p → Row p q (.core i) (.core ((i+1) % p))
  | second (i) : i < q → Row p q (.core (p+i)) (.core (p + (i+1) % q))

/-- Where the player is. `hub played clip` is the Hub, with a mark that says whether a lap has been
made. `earn i clip` is the station after `i` ring rows of a lap that earns, `spend i clip` the
station after `i` ring rows of a lap that spends. `clip` is the place of the clip. -/
inductive State where
  | start
  | hub (played : Bool) (clip : Nat)
  | earn (i clip : Nat)
  | spend (i clip : Nat)
  | goal
deriving DecidableEq, Repr

/-- The station on the board. An earning lap starts at A and goes to B first. A spending lap starts
at the last core station and goes to the one before it first. -/
def State.station (p q : Nat) : State → Station
  | .start => .start
  | .hub _ _ => .hub
  | .earn i _ => .core (i % p)
  | .spend i _ => .core (p + (q - 1 - i % q))
  | .goal => .goal

/-- One crossing under the rules, with the clip on a scale from 0 to `C`. -/
inductive Step (p q C : Nat) : State → State → Prop where
  | gate : Step p q C .start (.hub false 0)
  | toFirst (f b) : Step p q C (.hub f b) (.earn 0 b)
  | earn (i b) : i < p → b + 1 ≤ C → Step p q C (.earn i b) (.earn (i+1) (b+1))
  | fromFirst (b) : Step p q C (.earn p b) (.hub true b)
  | toSecond (f b) : Step p q C (.hub f b) (.spend 0 b)
  | spend (i b) : i < q → Step p q C (.spend i (b+1)) (.spend (i+1) b)
  | fromSecond (b) : Step p q C (.spend q b) (.hub true b)
  | exit : Step p q C (.hub true 0) .goal

/-- A play, with the list of the states it enters. Its length is the number of crossings. -/
inductive Play (p q C : Nat) : State → List State → State → Prop where
  | stop (s) : Play p q C s [] s
  | cross {s t u l} : Step p q C s t → Play p q C t l u → Play p q C s (t :: l) u

/-- A play from Start to Goal. -/
def Success (p q C : Nat) (L : List State) : Prop := Play p q C .start L .goal

section
variable {p q C b c : Nat}

/-- Every step of the game crosses exactly one row of the board. -/
theorem step_row (hp : 0 < p) (hq : 0 < q) {s t : State} (h : Step p q C s t) :
    Row p q (s.station p q) (t.station p q) ∨ Row p q (t.station p q) (s.station p q) := by
  cases h with
  | gate => exact .inl .gate
  | exit => exact .inl .exit
  | toFirst => exact .inl (.spoke _ (by rw [Nat.zero_mod]; omega))
  | fromFirst => exact .inr (.spoke _ (by rw [Nat.mod_self]; omega))
  | toSecond => exact .inl (.spoke _ (by omega))
  | fromSecond => exact .inr (.spoke _ (by omega))
  | earn i b hi =>
    left
    have := Row.first (p := p) (q := q) i hi
    simpa [State.station, Nat.mod_eq_of_lt hi] using this
  | spend i b hi =>
    right
    have h1 : i % q = i := Nat.mod_eq_of_lt hi
    rcases Nat.lt_or_ge (i+1) q with h2 | h2
    · have := Row.second (p := p) (q := q) (q - 1 - (i+1)) (by omega)
      have e : q - 1 - (i + 1) + 1 = q - 1 - i := by omega
      rw [e, Nat.mod_eq_of_lt (show q - 1 - i < q by omega)] at this
      simpa only [State.station, h1, Nat.mod_eq_of_lt h2] using this
    · have h3 : i + 1 = q := by omega
      have := Row.second (p := p) (q := q) (q - 1) (by omega)
      have e : q - 1 + 1 = q := by omega
      rw [e, Nat.mod_self] at this
      have e2 : q - 1 - i = 0 := by omega
      simpa only [State.station, h1, h3, Nat.mod_self, e2, Nat.sub_zero] using this

/-- A lap ends at the first return to the station where it began. -/
theorem first_return {i : Nat} (h0 : 0 < i) :
    (i < p → (State.earn i b).station p q ≠ (State.earn 0 b).station p q) ∧
    (i < q → (State.spend i b).station p q ≠ (State.spend 0 b).station p q) ∧
    (State.earn p b).station p q = (State.earn 0 b).station p q ∧
    (State.spend q b).station p q = (State.spend 0 b).station p q := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · simp only [State.station, Nat.mod_eq_of_lt h, Nat.zero_mod, ne_eq, Station.core.injEq]; omega
  · simp only [State.station, Nat.mod_eq_of_lt h, Nat.zero_mod, ne_eq, Station.core.injEq]; omega
  · simp [State.station]
  · simp [State.station]

/-! ## From laps to crossings -/

/-- The states after the ring rows `i+1, ..., i+k` of an earning lap, and of a spending lap. -/
def up : Nat → Nat → Nat → List State
  | _, _, 0 => []
  | i, b, k+1 => .earn (i+1) (b+1) :: up (i+1) (b+1) k
def down : Nat → Nat → Nat → List State
  | _, _, 0 => []
  | i, b, k+1 => .spend (i+1) (b-1) :: down (i+1) (b-1) k

/-- The states that a list of laps enters, from balance `b` at the Hub. -/
def body (p q : Nat) : Nat → List Bool → List State
  | _, [] => []
  | b, true :: l => .earn 0 b :: (up 0 b p ++ .hub true (b+p) :: body p q (b+p) l)
  | b, false :: l => .spend 0 b :: (down 0 b q ++ .hub true (b-q) :: body p q (b-q) l)

theorem up_length : ∀ k i b, (up i b k).length = k
  | 0, _, _ => rfl
  | k+1, i, b => by simp [up, up_length k]
theorem down_length : ∀ k i b, (down i b k).length = k
  | 0, _, _ => rfl
  | k+1, i, b => by simp [down, down_length k]

theorem body_length : ∀ (l : List Bool) b,
    (body p q b l).length = earns l * (p+2) + spends l * (q+2)
  | [], _ => by simp [body, earns, spends]
  | true :: l, b => by
    simp [body, earns, spends, up_length, body_length l, Nat.add_mul]; omega
  | false :: l, b => by
    simp [body, earns, spends, down_length, body_length l, Nat.add_mul]; omega

theorem body_append : ∀ {l l' : List Bool} {b : Nat}, Run p q C b l c →
    body p q b (l ++ l') = body p q b l ++ body p q c l'
  | [], l', b, h => by simp [Run] at h; simp [body, h]
  | true :: l, l', b, h => by
    have := body_append (l' := l') h.2
    simp [body, this]
  | false :: l, l', b, h => by
    have := body_append (l' := l') h.2
    simp [body, this]

theorem up_play : ∀ k i b {L}, i + k = p → (0 < k → b + k ≤ C) →
    (Play p q C (.earn i b) L .goal ↔
      ∃ L', L = up i b k ++ .hub true (b+k) :: L' ∧ Play p q C (.hub true (b+k)) L' .goal)
  | 0, i, b, L, hi, _ => by
    constructor
    · intro h
      cases h with
      | cross s h =>
        cases s with
        | earn => omega
        | fromFirst => exact ⟨_,rfl,h⟩
    · rintro ⟨L',rfl,h⟩
      have : i = p := by omega
      subst this
      exact .cross (.fromFirst _) h
  | k+1, i, b, L, hi, hb => by
    have ih := fun {L} => up_play k (i+1) (b+1) (L := L) (by omega) (by omega)
    have e : b + 1 + k = b + (k + 1) := by omega
    rw [e] at ih
    constructor
    · intro h
      cases h with
      | cross s h =>
        cases s with
        | earn =>
          obtain ⟨L',rfl,h'⟩ := ih.mp h
          exact ⟨L',rfl,h'⟩
        | fromFirst => omega
    · rintro ⟨L',rfl,h⟩
      exact .cross (.earn _ _ (by omega) (by omega)) (ih.mpr ⟨L',rfl,h⟩)

theorem up_scale : ∀ k i b {L}, i + k = p → 0 < k → Play p q C (.earn i b) L .goal → b + k ≤ C
  | k+1, i, b, L, hi, _, h => by
    cases h with
    | cross s h =>
      cases s with
      | fromFirst => omega
      | earn _ _ _ h1 =>
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · omega
        · have := up_scale k (i+1) (b+1) (by omega) h0 h; omega

theorem down_play : ∀ k i b {L}, i + k = q → k ≤ b →
    (Play p q C (.spend i b) L .goal ↔
      ∃ L', L = down i b k ++ .hub true (b-k) :: L' ∧ Play p q C (.hub true (b-k)) L' .goal)
  | 0, i, b, L, hi, _ => by
    constructor
    · intro h
      cases h with
      | cross s h =>
        cases s with
        | spend => omega
        | fromSecond => exact ⟨_,rfl,h⟩
    · rintro ⟨L',rfl,h⟩
      have : i = q := by omega
      subst this
      exact .cross (.fromSecond _) h
  | k+1, i, b+1, L, hi, hb => by
    have ih := fun {L} => down_play k (i+1) b (L := L) (by omega) (by omega)
    have e : b + 1 - (k + 1) = b - k := by omega
    rw [e]
    constructor
    · intro h
      cases h with
      | cross s h =>
        cases s with
        | spend =>
          obtain ⟨L',rfl,h'⟩ := ih.mp h
          exact ⟨L',rfl,h'⟩
        | fromSecond => omega
    · rintro ⟨L',rfl,h⟩
      exact .cross (.spend _ _ (by omega)) (ih.mpr ⟨L',rfl,h⟩)

theorem down_scale : ∀ k i b {L}, i + k = q → Play p q C (.spend i b) L .goal → k ≤ b
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k+1, i, b, L, hi, h => by
    cases h with
    | cross s h =>
      cases s with
      | fromSecond => omega
      | spend _ b' _ => have := down_scale k (i+1) b' (by omega) h; omega

/-- The plays from the Hub to Goal are exactly the lists of laps that bring the clip to zero. -/
theorem hub_play (hp : 0 < p) : ∀ n f b L, L.length ≤ n → (Play p q C (.hub f b) L .goal ↔
    ∃ l, Run p q C b l 0 ∧ (f = false → l ≠ []) ∧ L = body p q b l ++ [.goal]) := by
  intro n
  induction n with
  | zero =>
    intro f b L hL
    have : L = [] := List.length_eq_zero.mp (by omega)
    subst this
    constructor
    · intro h; cases h
    · rintro ⟨l,-,-,h⟩; simp at h
  | succ n ih =>
    intro f b L hL
    constructor
    · intro h
      cases h with
      | cross s h =>
        cases s with
        | exit =>
          cases h with
          | stop => exact ⟨[],rfl,by simp,rfl⟩
          | cross s => cases s
        | toFirst =>
          have h1 := up_scale p 0 b (by omega) hp h
          obtain ⟨L',rfl,h'⟩ := (up_play p 0 b (by omega) (fun _ => h1)).mp h
          simp only [List.length_cons, List.length_append] at hL
          obtain ⟨l,h2,-,rfl⟩ := (ih true (b+p) L' (by omega)).mp h'
          exact ⟨true :: l, ⟨h1,h2⟩, by simp, by simp [body]⟩
        | toSecond =>
          have h1 := down_scale q 0 b (by omega) h
          obtain ⟨L',rfl,h'⟩ := (down_play q 0 b (by omega) h1).mp h
          simp only [List.length_cons, List.length_append] at hL
          obtain ⟨l,h2,-,rfl⟩ := (ih true (b-q) L' (by omega)).mp h'
          exact ⟨false :: l, ⟨h1,h2⟩, by simp, by simp [body]⟩
    · rintro ⟨l,h1,h2,rfl⟩
      match l, h1, h2 with
      | [], h1, h2 =>
        cases f with
        | false => exact absurd rfl (h2 rfl)
        | true =>
          simp only [Run] at h1; subst h1
          exact .cross .exit (.stop _)
      | true :: l, h1, _ =>
        have e : body p q b (true :: l) ++ [State.goal] =
            .earn 0 b :: (up 0 b p ++ .hub true (b+p) :: (body p q (b+p) l ++ [State.goal])) := by
          simp [body]
        rw [e] at hL ⊢
        simp only [List.length_cons, List.length_append] at hL
        exact .cross (.toFirst _ _) ((up_play p 0 b (by omega) (fun _ => h1.1)).mpr ⟨_,rfl,
          (ih true _ _ (by simp only [List.length_append, List.length_cons]; omega)).mpr
            ⟨l,h1.2,by simp,rfl⟩⟩)
      | false :: l, h1, _ =>
        have e : body p q b (false :: l) ++ [State.goal] =
            .spend 0 b :: (down 0 b q ++ .hub true (b-q) :: (body p q (b-q) l ++ [State.goal])) := by
          simp [body]
        rw [e] at hL ⊢
        simp only [List.length_cons, List.length_append] at hL
        exact .cross (.toSecond _ _) ((down_play q 0 b (by omega) h1.1).mpr ⟨_,rfl,
          (ih true _ _ (by simp only [List.length_append, List.length_cons]; omega)).mpr
            ⟨l,h1.2,by simp,rfl⟩⟩)

/-- A success is a nonempty list of laps that returns to zero, between the gate and the exit. -/
theorem success_iff (hp : 0 < p) {L : List State} : Success p q C L ↔
    ∃ l, Run p q C 0 l 0 ∧ l ≠ [] ∧ L = .hub false 0 :: (body p q 0 l ++ [.goal]) := by
  constructor
  · intro h
    cases h with
    | cross s h =>
      cases s
      obtain ⟨l,h1,h2,rfl⟩ := (hub_play hp _ _ _ _ (Nat.le_refl _)).mp h
      exact ⟨l,h1,h2 rfl,rfl⟩
  · rintro ⟨l,h1,h2,rfl⟩
    exact .cross .gate ((hub_play hp _ _ _ _ (Nat.le_refl _)).mpr ⟨l,h1,fun _ => h2,rfl⟩)

end

/-! ## The main theorems -/

section
variable {p q C : Nat}

/-- The fewest crossings, with the gate and the exit. -/
def price (p q : Nat) : Nat := 2 + 2 * ((p * q + p + q) / Nat.gcd p q)

theorem success_length {l : List Bool} (h : Run p q C 0 l 0) {g P Q : Nat} (s : Split p q g P Q) :
    ∃ a, l.length = a * (P + Q) ∧
      (State.hub false 0 :: (body p q 0 l ++ [.goal])).length =
        2 + a * (2 * ((p * q + p + q) / g)) := by
  obtain ⟨a,h1,h2,h3⟩ := h.closed s
  refine ⟨a,h3,?_⟩
  simp only [List.length_cons, List.length_append, body_length, h1, h2, List.length_nil]
  rw [← s.cost, Nat.mul_add a, ← Nat.mul_assoc a, ← Nat.mul_assoc a]; omega

/-- **The least scale.** The goal can be reached exactly if the scale goes up to `p + q - g` or
further, where `g` is the greatest common divisor of `p` and `q`. -/
theorem least_scale (hp : 0 < p) (hq : 0 < q) :
    (∃ L, Success p q C L) ↔ p + q - Nat.gcd p q ≤ C := by
  have s := split hp hq
  constructor
  · rintro ⟨L,h⟩
    obtain ⟨l,h1,h2,-⟩ := (success_iff hp).mp h
    exact h1.scale s h2
  · intro h
    refine ⟨_,(success_iff hp).mpr ⟨block p q,block_run s h,?_,rfl⟩⟩
    intro e
    have e := congrArg List.length e
    rw [s.block_eq, canon_length, List.length_nil] at e
    have := s.P_pos
    have := s.Q_pos
    omega

/-- Every success has `price p q` crossings or more, on every scale. The number of crossings between
the gate and the exit is a multiple of the least one. -/
theorem every_length (hp : 0 < p) (hq : 0 < q) {L : List State} (h : Success p q C L) :
    ∃ a, 0 < a ∧ L.length = 2 + a * (2 * ((p * q + p + q) / Nat.gcd p q)) := by
  obtain ⟨l,h1,h2,rfl⟩ := (success_iff hp).mp h
  obtain ⟨a,h3,h4⟩ := success_length h1 (split hp hq)
  refine ⟨a,?_,h4⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp at h3; exact absurd h3 h2
  · exact h0

/-- **The exact cost.** On every scale that allows a success, the fewest crossings are
`2 + 2(pq + p + q)/g`. -/
theorem exact_cost (hp : 0 < p) (hq : 0 < q) (hC : p + q - Nat.gcd p q ≤ C) :
    (∃ L, Success p q C L ∧ L.length = price p q) ∧
    ∀ L, Success p q C L → price p q ≤ L.length := by
  have s := split hp hq
  constructor
  · have b := block_run s hC
    obtain ⟨a,h1,h2⟩ := success_length b s
    have pos : 0 < p / Nat.gcd p q + q / Nat.gcd p q := by have := s.P_pos; have := s.Q_pos; omega
    have ha : a = 1 := by
      rw [s.block_eq, canon_length] at h1
      apply Nat.eq_of_mul_eq_mul_right pos
      omega
    refine ⟨_,(success_iff hp).mpr ⟨_,b,?_,rfl⟩,by rw [h2, ha, price, Nat.one_mul]⟩
    intro e
    rw [e, ha] at h1
    simp only [List.length_nil] at h1; omega
  · intro L h
    obtain ⟨a,ha,h2⟩ := every_length hp hq h
    have := Nat.mul_le_mul_right (2 * ((p * q + p + q) / Nat.gcd p q)) ha
    rw [h2, price]; omega

/-- The crossings of one block of the forced route. -/
def blockBody (p q : Nat) : List State := body p q 0 (block p q)

theorem body_repeated {l : List Bool} (h : Run p q C 0 l 0) :
    ∀ a, body p q 0 (repeated a l) = (List.replicate a (body p q 0 l)).join
  | 0 => rfl
  | a+1 => by
    rw [repeated_succ, body_append h, body_repeated h a]; rfl

/-- **The forced route.** On a scale that ends at `p + q - g` or later but before `p + q`, the
successes are the repetitions of one block between the gate and the exit, and nothing else. -/
theorem forced (hp : 0 < p) (hq : 0 < q) (h1 : p + q - Nat.gcd p q ≤ C) (h2 : C < p + q)
    (L : List State) : Success p q C L ↔
      ∃ a, 0 < a ∧ L = .hub false 0 :: ((List.replicate a (blockBody p q)).join ++ [.goal]) := by
  have s := split hp hq
  have b := block_run s h1
  rw [success_iff hp]
  constructor
  · rintro ⟨l,h3,h4,rfl⟩
    obtain ⟨a,rfl⟩ := (closed_iff s h1 h2).mp h3
    refine ⟨a,?_,by rw [body_repeated b]; rfl⟩
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; exact absurd rfl h4
    · exact h0
  · rintro ⟨a,ha,rfl⟩
    refine ⟨repeated a (block p q),repeated_run b a,?_,by rw [body_repeated b]; rfl⟩
    intro e
    have := congrArg List.length e
    rw [repeated_length, s.block_eq, canon_length] at this
    simp only [List.length_nil] at this
    have := Nat.mul_pos ha (show 0 < p / Nat.gcd p q + q / Nat.gcd p q by have := s.P_pos; have := s.Q_pos; omega)
    omega

/-- On these scales there is exactly one success with a given number of crossings, in particular
exactly one shortest. -/
theorem one_of_each_length (hp : 0 < p) (hq : 0 < q) (h2 : C < p + q) {L L' : List State}
    (h : Success p q C L) (h' : Success p q C L') (e : L.length = L'.length) : L = L' := by
  have s := split hp hq
  obtain ⟨l,h3,-,rfl⟩ := (success_iff hp).mp h
  obtain ⟨l',h4,-,rfl⟩ := (success_iff hp).mp h'
  obtain ⟨a,h5,h6⟩ := success_length h3 s
  obtain ⟨a',h7,h8⟩ := success_length h4 s
  have pos : 0 < 2 * ((p * q + p + q) / Nat.gcd p q) := by
    rw [← s.cost]; have := Nat.mul_pos s.P_pos (show 0 < q + 2 by omega); omega
  have : a = a' := Nat.eq_of_mul_eq_mul_right pos (by omega)
  have : l = l' := by rw [h3.forced h2 (Nat.zero_le _), h4.forced h2 (Nat.zero_le _), h5, h7, this]
  rw [this]

end

/-! ## The examples of the note -/

/-- Two rings of five against rings of three and seven on the scale 0 to 9. Both have exactly one
shortest success, with 16 and with 64 crossings. -/
theorem sixteen_and_sixty_four :
    (∃ L, Success 5 5 9 L ∧ L.length = 16 ∧ ∀ L', Success 5 5 9 L' → L' = L ∨ 16 < L'.length) ∧
    (∃ L, Success 3 7 9 L ∧ L.length = 64 ∧ ∀ L', Success 3 7 9 L' → L' = L ∨ 64 < L'.length) := by
  constructor
  · obtain ⟨⟨L,h1,h2⟩,h3⟩ := exact_cost (p := 5) (q := 5) (C := 9) (by decide) (by decide) (by decide)
    have e : price 5 5 = 16 := by decide
    rw [e] at h2 h3
    refine ⟨L,h1,h2,fun L' h => ?_⟩
    have := h3 L' h
    rcases Nat.lt_or_ge 16 L'.length with h4 | h4
    · exact .inr h4
    · exact .inl (one_of_each_length (by decide) (by decide) (by decide) h h1 (by omega))
  · obtain ⟨⟨L,h1,h2⟩,h3⟩ := exact_cost (p := 3) (q := 7) (C := 9) (by decide) (by decide) (by decide)
    have e : price 3 7 = 64 := by decide
    rw [e] at h2 h3
    refine ⟨L,h1,h2,fun L' h => ?_⟩
    have := h3 L' h
    rcases Nat.lt_or_ge 64 L'.length with h4 | h4
    · exact .inr h4
    · exact .inl (one_of_each_length (by decide) (by decide) (by decide) h h1 (by omega))

/-- One notch less, the scale 0 to 8, stops only the second sheet. -/
theorem one_notch_less :
    (∃ L, Success 5 5 8 L ∧ L.length = 16) ∧ ¬ ∃ L, Success 3 7 8 L := by
  constructor
  · have := (exact_cost (p := 5) (q := 5) (C := 8) (by decide) (by decide) (by decide)).1
    exact this
  · rw [least_scale (by decide) (by decide)]; decide

/-- The two triangles of the six-station sheets cost 12 crossings on the scale 0 to 5. -/
theorem two_triangles : (∃ L, Success 3 3 5 L ∧ L.length = 12) ∧
    ∀ L, Success 3 3 5 L → 12 ≤ L.length :=
  exact_cost (p := 3) (q := 3) (C := 5) (by decide) (by decide) (by decide)

/-- The rules look only at the lengths of the two laps. So laps of length six from both anchors also
describe one ring of six that holds both anchors. It has no success on the scale 0 to 5, and it
costs 18 crossings on the scale 0 to 6. -/
theorem one_six_cycle : (¬ ∃ L, Success 6 6 5 L) ∧ (∃ L, Success 6 6 6 L ∧ L.length = 18) ∧
    ∀ L, Success 6 6 6 L → 18 ≤ L.length := by
  refine ⟨?_,exact_cost (p := 6) (q := 6) (C := 6) (by decide) (by decide) (by decide)⟩
  rw [least_scale (by decide) (by decide)]; decide

/-- For odd `m ≥ 5` and the scale 0 to `2m-1`, two rings of `m` cost `2m+6` crossings and rings of
`m-2` and `m+2` cost `2m²+4m-6`. -/
theorem quadratic_gap {m : Nat} (h5 : 5 ≤ m) (odd : m % 2 = 1) :
    price m m = 2 * m + 6 ∧ price (m-2) (m+2) + 6 = 2 * (m * m) + 4 * m ∧
    m + m - Nat.gcd m m ≤ 2 * m - 1 ∧ (m - 2) + (m + 2) - Nat.gcd (m-2) (m+2) = 2 * m - 1 := by
  have g : Nat.gcd (m-2) (m+2) = 1 := by
    have h1 := Nat.gcd_dvd_left (m-2) (m+2)
    have h2 := Nat.gcd_dvd_right (m-2) (m+2)
    have h3 : Nat.gcd (m-2) (m+2) ∣ 4 := by
      have := Nat.dvd_sub (by omega) h2 h1
      have e : m + 2 - (m - 2) = 4 := by omega
      rwa [e] at this
    have h4 := Nat.le_of_dvd (by decide) h3
    generalize Nat.gcd (m-2) (m+2) = d at h1 h3 h4
    obtain ⟨c,hc⟩ := h1
    have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simp at h3
    · rfl
    · omega
    · exact absurd h3 (by decide)
    · omega
  refine ⟨?_,?_,?_,?_⟩
  · have e : m * m + m + m = (m + 2) * m := by rw [Nat.add_mul]; omega
    rw [price, Nat.gcd_self, e, Nat.mul_div_cancel _ (by omega)]; omega
  · rw [price, g, Nat.div_one]
    obtain ⟨n,rfl⟩ : ∃ n, m = n + 2 := ⟨m-2,by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : n * (n + 2 + 2) = n * n + 4 * n := by rw [Nat.add_assoc, Nat.mul_add]; omega
    have e2 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
      rw [Nat.mul_add, Nat.add_mul]; omega
    rw [e1, e2]; omega
  · rw [Nat.gcd_self]; omega
  · rw [g]; omega

/-! ## Longer scales: the number of shortest plays -/

/-- All lists of `m` laps that lead from balance `b` to zero. -/
def all (p q C : Nat) : Nat → Nat → List (List Bool)
  | b, 0 => if b = 0 then [[]] else []
  | b, m+1 => (if b + p ≤ C then (all p q C (b+p) m).map (true :: ·) else []) ++
      (if q ≤ b then (all p q C (b-q) m).map (false :: ·) else [])

/-- How many numbers below `n` satisfy `f`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt f n + if f n then 1 else 0

section
variable {p q C b c g P Q k : Nat}

theorem mem_all : ∀ (m b : Nat) (l : List Bool),
    l ∈ all p q C b m ↔ l.length = m ∧ Run p q C b l 0
  | 0, b, l => by
    cases l with
    | nil => by_cases h : b = 0 <;> simp [all, Run, h]
    | cons a l => by_cases h : b = 0 <;> simp [all, h]
  | m+1, b, l => by
    have h1 := mem_all m (b+p)
    have h2 := mem_all m (b-q)
    rw [all, List.mem_append]
    cases l with
    | nil => constructor
             · rintro (h | h)
               · split at h <;> simp at h
               · split at h <;> simp at h
             · rintro ⟨h,-⟩; simp at h
    | cons a l =>
      cases a with
      | true =>
        constructor
        · rintro (h | h)
          · split at h
            · rename_i hb
              simp only [List.mem_map, List.cons.injEq, true_and, exists_eq_right] at h
              have := (h1 l).mp h
              exact ⟨by simp [this.1], hb, this.2⟩
            · simp at h
          · split at h <;> simp at h
        · rintro ⟨h,hb,hr⟩
          left
          rw [if_pos hb]
          exact List.mem_map.mpr ⟨l,(h1 l).mpr ⟨by simpa using h,hr⟩,rfl⟩
      | false =>
        constructor
        · rintro (h | h)
          · split at h <;> simp at h
          · split at h
            · rename_i hb
              simp only [List.mem_map, List.cons.injEq, true_and, exists_eq_right] at h
              have := (h2 l).mp h
              exact ⟨by simp [this.1], hb, this.2⟩
            · simp at h
        · rintro ⟨h,hb,hr⟩
          right
          rw [if_pos hb]
          exact List.mem_map.mpr ⟨l,(h2 l).mpr ⟨by simpa using h,hr⟩,rfl⟩

theorem nodup_cons_map {a : Bool} {Ls : List (List Bool)} (h : Ls.Nodup) :
    (Ls.map (a :: ·)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun h e => h (by simpa using e)

theorem nodup_all : ∀ m b : Nat, (all p q C b m).Nodup
  | 0, b => by rw [all]; split <;> simp
  | m+1, b => by
    rw [all, List.Nodup, List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · split
      · exact nodup_cons_map (nodup_all m _)
      · simp
    · split
      · exact nodup_cons_map (nodup_all m _)
      · simp
    · rintro l h1 _ h2 rfl
      split at h1
      · split at h2
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h1
          obtain ⟨_,_,h⟩ := List.mem_map.mp h2
          simp at h
        · simp at h2
      · simp at h1

/-! ### Every residue occurs once -/

theorem le_cancel {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [Nat.mul_comm a, Nat.mul_comm b] at h
  exact Nat.le_of_mul_le_mul_left h hc

/-- The balance after `j` laps, modulo `p + q`. -/
def res (p q j : Nat) : Nat := j * p % (p + q)

theorem res_succ (hp : 0 < p) (j : Nat) :
    res p q (j+1) = if res p q j + p < p + q then res p q j + p else res p q j - q := by
  have hn : 0 < p + q := by omega
  have h := Nat.mod_lt (j * p) hn
  rw [res, res, Nat.add_mul, Nat.one_mul, Nat.add_mod]
  rw [show p % (p+q) = if q = 0 then 0 else p by
    split
    · rename_i h0; subst h0; simp
    · exact Nat.mod_eq_of_lt (by omega)]
  split
  · rename_i h0; subst h0; split
    · omega
    · simp
  · split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem res_dvd (s : Split p q g P Q) (j : Nat) : g ∣ res p q j := by
  have gp : g ∣ p := ⟨P, by rw [Nat.mul_comm]; exact s.p_eq⟩
  have gq : g ∣ q := ⟨Q, by rw [Nat.mul_comm]; exact s.q_eq⟩
  rw [res]
  exact (Nat.dvd_mod_iff (Nat.dvd_add gp gq)).mpr (Nat.dvd_trans gp (Nat.dvd_mul_left p j))

/-- Within one period different times have different residues. -/
theorem res_inj (s : Split p q g P Q) {i j : Nat} (hij : i ≤ j) (hj : j < P + Q)
    (h : res p q i = res p q j) : i = j := by
  have e1 := Nat.div_add_mod (i * p) (p+q)
  have e2 := Nat.div_add_mod (j * p) (p+q)
  rw [res, res] at h
  rw [h] at e1
  have hm : i * p ≤ j * p := Nat.mul_le_mul_right _ hij
  have hp : 0 < p := by rw [s.p_eq]; exact Nat.mul_pos s.P_pos s.g_pos
  generalize i * p / (p+q) = u at e1
  generalize j * p / (p+q) = v at e2
  have h3 : (j - i) * p = (v - u) * p + (v - u) * q := by
    rw [← Nat.mul_add, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm v,
      Nat.mul_comm u]; omega
  have h4 : v - u ≤ j - i := by
    apply le_cancel hp; omega
  obtain ⟨a,h5,h6⟩ := s.ratio (x := (j - i) - (v - u)) (y := v - u)
    (by rw [Nat.mul_sub_right_distrib]; omega)
  have h7 : j - i = a * (P + Q) := by rw [Nat.mul_add]; omega
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; omega
  · have : 1 * (P + Q) ≤ a * (P + Q) := Nat.mul_le_mul_right _ h0
    omega

/-- Every multiple of `g` below `p + q` is a residue. -/
theorem res_onto (s : Split p q g P Q) {t : Nat} (ht : t < P + Q) :
    ∃ i, i < P + Q ∧ res p q i = t * g := by
  obtain ⟨u,m,hu,hm⟩ := s.last_residue
  have hN : 0 < P + Q := by omega
  refine ⟨(P + Q - t) * u % (P + Q), Nat.mod_lt _ hN, ?_⟩
  have e := Nat.div_add_mod ((P + Q - t) * u) (P + Q)
  generalize (P + Q - t) * u % (P + Q) = r at e ⊢
  generalize (P + Q - t) * u / (P + Q) = w at e
  -- the time `(P+Q-t) * u` has the residue `-(P+Q-t) * g = t * g`
  have h1 : r * p + w * P * (p + q) + (P + Q - t) * g = (P + Q - t) * m * (p + q) := by
    have h2 : (P + Q - t) * u * p + (P + Q - t) * g = (P + Q - t) * m * (p + q) := by
      rw [Nat.mul_assoc, ← Nat.mul_add, hm, Nat.mul_assoc]
    rw [← e, Nat.add_mul] at h2
    have h3 : (P + Q) * w * p = w * P * (p + q) := by
      rw [Nat.mul_right_comm, s.period]; ac_rfl
    omega
  have h4 : (P + Q - t) * g + t * g = p + q := by
    rw [← Nat.add_mul, s.sum]; congr 1; omega
  have h5 : r * p + (w * P + 1) * (p + q) = t * g + (P + Q - t) * m * (p + q) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h6 := congrArg (· % (p + q)) h5
  simp only [Nat.add_mul_mod_self_right] at h6
  rw [res, h6]
  apply Nat.mod_eq_of_lt
  rw [s.sum]; exact Nat.mul_lt_mul_of_pos_right ht s.g_pos

theorem cnt_split (f : Nat → Nat) (k : Nat) : ∀ n,
    cnt (fun i => decide (f i < k+1)) n = cnt (fun i => decide (f i < k)) n +
      cnt (fun i => decide (f i = k)) n
  | 0 => rfl
  | n+1 => by
    simp only [cnt, cnt_split f k n, decide_eq_true_eq]
    rcases Nat.lt_trichotomy (f n) k with h | h | h
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; omega
    · rw [if_pos (by omega), if_neg (by omega), if_pos h]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

theorem cnt_none {f : Nat → Bool} : ∀ {n}, (∀ i, i < n → f i = false) → cnt f n = 0
  | 0, _ => rfl
  | n+1, h => by
    rw [cnt, cnt_none (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem cnt_one {f : Nat → Bool} : ∀ {n i}, i < n → f i = true →
    (∀ j, j < n → f j = true → j = i) → cnt f n = 1
  | n+1, i, hi, h, u => by
    rw [cnt]
    by_cases e : f n = true
    · have h0 := u n (by omega) e
      rw [if_pos e, cnt_none]
      intro j hj
      cases hf : f j with
      | false => rfl
      | true => have := u j (by omega) hf; omega
    · rw [if_neg e, cnt_one (i := i) _ h fun j hj => u j (by omega)]
      have : i ≠ n := fun h0 => e (h0 ▸ h)
      omega

/-- In one period exactly `k` times have a residue below `k * g`. -/
theorem cnt_res (s : Split p q g P Q) : ∀ k, k ≤ P + Q →
    cnt (fun i => decide (res p q i / g < k)) (P + Q) = k
  | 0, _ => cnt_none (by simp)
  | k+1, hk => by
    rw [cnt_split (fun i => res p q i / g) k, cnt_res s k (by omega)]
    obtain ⟨i,h1,h2⟩ := res_onto s (t := k) (by omega)
    have hi : res p q i / g = k := by rw [h2, Nat.mul_div_cancel _ s.g_pos]
    rw [cnt_one h1 (by simpa using hi)]
    intro j hj h
    have h3 : res p q j / g = k := by simpa using h
    have h4 : res p q j = res p q i := by
      rw [← Nat.div_mul_cancel (res_dvd s j), h3, h2]
    rcases Nat.le_total i j with h5 | h5
    · exact (res_inj s h5 hj h4.symm).symm
    · exact res_inj s h5 h1 h4

/-! ### Independent choices -/

/-- The number of later times before the last with two possible balances: after `j` laps, with `m`
laps to come. -/
def free (p q g k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, j => (if 0 < m ∧ res p q (j+1) / g < k then 1 else 0) + free p q g k m (j+1)

theorem free_cnt (p q g k : Nat) : ∀ m j, free p q g k (m+1) j +
    cnt (fun i => decide (res p q i / g < k)) (j+1) =
      cnt (fun i => decide (res p q i / g < k)) (j+1+m)
  | 0, j => by simp [free]
  | m+1, j => by
    have ih := free_cnt p q g k m (j+1)
    rw [show j + 1 + 1 + m = j + 1 + (m+1) by omega] at ih
    rw [← ih, free]
    conv => rhs; rw [cnt]
    simp only [Nat.zero_lt_succ, true_and, decide_eq_true_eq]; omega

/-- From the balance that belongs to time `j`, on either level, the number of ways to come back to
zero at the end of the period. -/
theorem all_length (s : Split p q g P Q) (hkp : k * g ≤ p) (hkq : k * g ≤ q)
    (h1 : p + q + k * g ≤ C + g) (h2 : C < p + q + k * g) (hk : 0 < k) : ∀ m j b,
    j + m = P + Q → (b = res p q j ∨ (b = res p q j + (p + q) ∧ b ≤ C ∧ 0 < m)) →
    (all p q C b m).length = 2 ^ free p q g k m j := by
  have hp : 0 < p := by rw [s.p_eq]; exact Nat.mul_pos s.P_pos s.g_pos
  have hkg : 1 * g ≤ k * g := Nat.mul_le_mul_right _ hk
  have last : res p q (P + Q) = 0 := by rw [res, s.period, Nat.mul_mod_left]
  have low : ∀ i, res p q i / g < k ↔ res p q i < k * g := fun i => Nat.div_lt_iff_lt_mul s.g_pos
  have low' : ∀ i, res p q i < k * g → res p q i + g ≤ k * g := by
    intro i hi
    obtain ⟨c,hc⟩ := res_dvd s i
    rw [hc, Nat.mul_comm g c] at hi ⊢
    have := Nat.lt_of_mul_lt_mul_right hi
    have := Nat.mul_le_mul_right g (show c + 1 ≤ k by omega)
    rw [Nat.add_mul] at this; omega
  intro m
  induction m with
  | zero =>
    intro j b hj hb
    have : j = P + Q := by omega
    subst this
    rcases hb with rfl | ⟨-,-,h⟩
    · rw [last]; rfl
    · omega
  | succ m ih =>
    intro j b hj hb
    have next := res_succ (q := q) hp j
    have ihl := ih (j+1) (res p q (j+1)) (by omega) (.inl rfl)
    rw [all, free]
    rcases hb with rfl | ⟨rfl,hb,-⟩
    · by_cases hc : res p q j + p < p + q
      · -- the only lap earns
        rw [if_pos hc] at next
        rw [if_pos (by omega), if_neg (by omega), List.append_nil, List.length_map, ← next, ihl,
          if_neg (by rw [low]; omega), Nat.zero_add]
      · rw [if_neg hc] at next
        have e : res p q j + p = res p q (j+1) + (p + q) := by omega
        rw [if_pos (show q ≤ res p q j by omega), List.length_append, List.length_map, ← next, ihl]
        by_cases hd : res p q (j+1) < k * g
        · have := low' _ hd
          rw [if_pos (by omega), List.length_map, e]
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0
            rw [if_neg (by omega), all, if_neg (by omega)]
            simp [free]
          · rw [ih (j+1) _ (by omega) (.inr ⟨rfl,by omega,h0⟩), if_pos ⟨h0,(low _).mpr hd⟩,
              Nat.add_comm 1, Nat.pow_succ]; omega
        · rw [if_neg (by omega), if_neg (by rw [low]; omega)]; simp
    · -- on the upper level the only lap spends
      have h3 : res p q j < k * g := by omega
      rw [if_pos (by omega)] at next
      have e : res p q j + (p + q) - q = res p q (j+1) := by omega
      rw [if_neg (by omega), if_pos (by omega), List.nil_append, List.length_map, e, ihl,
        if_neg (by rw [low]; omega), Nat.zero_add]

/-! ### From laps to plays -/

theorem append_left_length {A : Type} {a b c d : List A} (h : a ++ b = c ++ d)
    (e : a.length = c.length) : b = d := (List.append_inj h e).2

theorem body_inj : ∀ {l l' : List Bool} {b : Nat}, body p q b l = body p q b l' → l = l'
  | [], [], _, _ => rfl
  | [], true :: _, _, h => by simp [body] at h
  | [], false :: _, _, h => by simp [body] at h
  | true :: _, [], _, h => by simp [body] at h
  | false :: _, [], _, h => by simp [body] at h
  | true :: _, false :: _, _, h => by simp [body] at h
  | false :: _, true :: _, _, h => by simp [body] at h
  | true :: l, true :: l', b, h => by
    simp only [body, List.cons.injEq, true_and] at h
    have := append_left_length h rfl
    simp only [List.cons.injEq, true_and] at this
    rw [body_inj this]
  | false :: l, false :: l', b, h => by
    simp only [body, List.cons.injEq, true_and] at h
    have := append_left_length h rfl
    simp only [List.cons.injEq, true_and] at this
    rw [body_inj this]

theorem Split.shortest_count (s : Split p q g P Q) (hk : 0 < k) (hkp : k * g ≤ p)
    (hkq : k * g ≤ q) (h1 : p + q + (k - 1) * g ≤ C) (h2 : C < p + q + k * g) :
    ∃ Ls : List (List State), Ls.Nodup ∧ Ls.length = 2 ^ (k-1) ∧
      ∀ L, L ∈ Ls ↔ Success p q C L ∧ L.length = price p q := by
  have hp : 0 < p := by rw [s.p_eq]; exact Nat.mul_pos s.P_pos s.g_pos
  have hN : 0 < P + Q := by have := s.P_pos; omega
  have hk1 : k * g = (k-1) * g + g := by
    conv => lhs; rw [show k = k - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
  have one : 0 < 2 * ((p * q + p + q) / g) := by
    rw [← s.cost]; have := Nat.mul_pos s.P_pos (show 0 < q + 2 by omega); omega
  refine ⟨(all p q C 0 (P+Q)).map fun l => .hub false 0 :: (body p q 0 l ++ [.goal]),?_,?_,?_⟩
  · rw [List.Nodup, List.pairwise_map]
    refine (nodup_all (P+Q) 0).imp fun h e => h ?_
    simp only [List.cons.injEq, true_and] at e
    exact body_inj (List.append_inj_left' e rfl)
  · rw [List.length_map, all_length s hkp hkq (by omega) h2 hk (P+Q) 0 0 (by omega)
      (.inl (by simp [res]))]
    congr 1
    obtain ⟨m,hm⟩ : ∃ m, P + Q = m + 1 := ⟨P+Q-1,by omega⟩
    have h3 := free_cnt p q g k m 0
    have h4 := cnt_res s k (by
      have : k * g ≤ P * g := by rw [← s.p_eq]; exact hkp
      have := le_cancel s.g_pos this
      omega)
    rw [show 0 + 1 + m = P + Q by omega, h4] at h3
    have h5 : cnt (fun i => decide (res p q i / g < k)) (0+1) = 1 := by
      simp [cnt, res, hk]
    rw [hm]; omega
  · intro L
    rw [List.mem_map]
    have pr : price p q = 2 + 2 * ((p * q + p + q) / g) := by rw [price, s.gcd_eq]
    constructor
    · rintro ⟨l,h,rfl⟩
      obtain ⟨h3,h4⟩ := (mem_all _ _ _).mp h
      refine ⟨(success_iff hp).mpr ⟨l,h4,?_,rfl⟩,?_⟩
      · rintro rfl; simp at h3; omega
      · obtain ⟨a,h5,h6⟩ := success_length h4 s
        have : a = 1 := Nat.eq_of_mul_eq_mul_right hN (by omega)
        rw [h6, this, pr, Nat.one_mul]
    · rintro ⟨h,h3⟩
      obtain ⟨l,h4,-,rfl⟩ := (success_iff hp).mp h
      obtain ⟨a,h5,h6⟩ := success_length h4 s
      have : a = 1 := Nat.eq_of_mul_eq_mul_right one (by omega)
      exact ⟨l,(mem_all _ _ _).mpr ⟨by rw [h5, this, Nat.one_mul],h4⟩,rfl⟩

/-- **The number of shortest plays.** Let `g` be the greatest common divisor and let the scale end
at `p + q + (k-1)g` or up to `g - 1` later, where `k ≥ 1` and `kg` is at most `p` and at most `q`.
Then there are exactly `2^(k-1)` shortest successes. -/
theorem shortest_count (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hkp : k * Nat.gcd p q ≤ p)
    (hkq : k * Nat.gcd p q ≤ q) (h1 : p + q + (k - 1) * Nat.gcd p q ≤ C)
    (h2 : C < p + q + k * Nat.gcd p q) :
    ∃ Ls : List (List State), Ls.Nodup ∧ Ls.length = 2 ^ (k-1) ∧
      ∀ L, L ∈ Ls ↔ Success p q C L ∧ L.length = price p q :=
  (split hp hq).shortest_count hk hkp hkq h1 h2

end

/-- Rings of three and seven have 1, 2 and 4 shortest successes on scales that end at 10, 11 and 12.
All have 64 crossings. -/
theorem three_and_seven_counts {k C : Nat} (h : (k = 1 ∧ C = 10) ∨ (k = 2 ∧ C = 11) ∨ (k = 3 ∧ C = 12)) :
    ∃ Ls : List (List State), Ls.Nodup ∧ Ls.length = 2 ^ (k-1) ∧
      ∀ L, L ∈ Ls ↔ Success 3 7 C L ∧ L.length = 64 := by
  have g : Nat.gcd 3 7 = 1 := by decide
  have e : price 3 7 = 64 := by decide
  rw [← e]
  apply shortest_count <;> (try rw [g]) <;> omega

end Counterweight
