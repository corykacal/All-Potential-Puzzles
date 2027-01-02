import HiddenWork
namespace HiddenWork
section Rods
open PlatesOnRods
variable {V H I : Type}
/-! ## The numbers are reached -/

/-- Two places of a rod that are one cube apart differ in one of the two bits. -/
theorem near_hop {w v : Bool × Bool} (h : PlatesOnRods.Near (bit w.1, 0, bit w.2)
    (bit v.1, 0, bit v.2)) : Hop w v := by
  obtain ⟨a, b⟩ := w
  obtain ⟨c, d⟩ := v
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [PlatesOnRods.Near, bit, Hop]

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- One push of the box is a move of one piece, or a hop of one rod. -/
theorem one_push {p : (V ⊕ H) ⊕ Fin F.length} {s t : V ⊕ H → Bool} {w v : Fin F.length → Bool × Bool}
    (h : Slide p (place s w) (place t v)) :
    (∃ i, p = .inl i ∧ t i ≠ s i ∧ (∀ j, j ≠ i → t j = s j) ∧ v = w) ∨
      ∃ q, p = .inr q ∧ t = s ∧ Hop (w q) (v q) ∧ ∀ r, r ≠ q → v r = w r := by
  have same : ∀ r, place t v (.inr r) = place s w (.inr r) → v r = w r := by
    intro r e
    have a := congrArg Prod.fst e
    have b := congrArg (fun d : Place => d.2.2) e
    exact Prod.ext (bit_inj a) (bit_inj b)
  cases p with
  | inl i =>
    obtain ⟨change, rest⟩ := slide_plate h
    exact .inl ⟨i, rfl, change, rest, funext fun r => same r (h.2 _ (fun e => by cases e))⟩
  | inr q =>
    exact .inr ⟨q, rfl, slide_rod h, near_hop h.1, fun r ne =>
      same r (h.2 _ fun e => ne (Sum.inr.inj e))⟩

/-- Whatever a person does, a rod is pushed at least as often as it has to go. `far` measures how far
a place is from the goal, and no hop brings the rod nearer by more than one. -/
theorem far_rod (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {far : Bool × Bool → Nat}
    (one : ∀ w v, Hop w v → far w ≤ far v + 1) {a b : (V ⊕ H) ⊕ Fin F.length → Place}
    {L : List ((V ⊕ H) ⊕ Fin F.length)} (run : Run (build code N F) a L b) (r : Fin F.length) :
    ∀ s w, a = place s w → ∃ t v, b = place t v ∧ Seated F t v ∧ far (w r) ≤ far (v r) + pushed r L := by
  induction run with
  | @stay a fits =>
    intro s w e
    obtain ⟨t, v, e', ok⟩ := (fits_iff inj lt small a).1 fits
    have same : v = w := by
      funext q
      have h := congrFun (e'.symm.trans e) (.inr q)
      exact Prod.ext (bit_inj (congrArg Prod.fst h)) (bit_inj (congrArg (fun d : Place => d.2.2) h))
    exact ⟨t, v, e', ok, by rw [same]; exact Nat.le_add_right _ _⟩
  | @push a b c p L _ slide run ih =>
    intro s w e
    obtain ⟨t, v, e', _⟩ := (fits_iff inj lt small b).1 run.start
    obtain ⟨u, x, e'', ok, h⟩ := ih t v e'
    refine ⟨u, x, e'', ok, ?_⟩
    rw [e, e'] at slide
    rcases one_push slide with ⟨i, rfl, _, _, same⟩ | ⟨q, rfl, _, hop, rest⟩
    · rw [← same]
      exact h
    · show far (w r) ≤ far (x r) + ((if q = r then 1 else 0) + pushed r L)
      by_cases g : q = r
      · have := one _ _ hop
        rw [if_pos g, ← g]
        rw [← g] at h
        omega
      · rw [if_neg g, ← rest r fun e => g e.symm]
        omega

end Box

/-! ### Three pieces, at least one of them on -/

/-- At least one of the three pieces is on. -/
def some_on : Rule (Fin 3 ⊕ Empty) := [(.inl 0, true), (.inl 1, true), (.inl 2, true)]

/-- The three positions of the pieces in the eight phases of the example. -/
def phase : Nat → Bool × Bool × Bool
  | 0 => (false, true, true)
  | 1 => (false, true, false)
  | 2 => (false, true, true)
  | 3 => (false, false, true)
  | 4 => (true, false, true)
  | 5 => (true, false, false)
  | 6 => (true, false, true)
  | _ => (false, false, true)

/-- The position after `n` moves. -/
def posn (n : Nat) : Fin 3 ⊕ Empty → Bool
  | .inl 0 => (phase (n % 8)).1
  | .inl 1 => (phase (n % 8)).2.1
  | .inl 2 => (phase (n % 8)).2.2

/-- The piece that moves in each phase. -/
def turn : Nat → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | _ => 1

/-- The moves of the example: `k` moves after the first `n` moves. -/
def cycle (n : Nat) : Nat → List (Fin 3 ⊕ Empty)
  | 0 => []
  | k + 1 => .inl (turn (n % 8)) :: cycle (n + 1) k

theorem cycle_length : ∀ n k, (cycle n k).length = k
  | _, 0 => rfl
  | n, k + 1 => congrArg (· + 1) (cycle_length (n + 1) k)

/-- Each piece has its own plate. -/
def code3 : Fin 3 ⊕ Empty → Nat
  | .inl i => i.val

/-- The rule allows this place in this phase. -/
def open3 (k : Nat) (w : Bool × Bool) : Bool :=
  at3 (phase k).1 (phase k).2.1 (phase k).2.2 w

theorem posn_allowed (n : Nat) (w : Bool × Bool) :
    Allowed some_on (posn n) w ↔ open3 (n % 8) w = true := by
  have sharp : Sharp some_on := by
    intro i _ h
    simp [some_on] at h
  rw [allowed_met sharp (by simp [some_on])]
  have e : ∀ k : Fin 3, met some_on (posn n) k.val = posn n (.inl k) := by
    intro k
    match k with
    | 0 => exact beq_true _
    | 1 => exact beq_true _
    | 2 => exact beq_true _
  show at3 (met some_on (posn n) (0 : Fin 3).val) (met some_on (posn n) (1 : Fin 3).val)
    (met some_on (posn n) (2 : Fin 3).val) w = true ↔ _
  rw [e, e, e]
  rfl

/-- Each move turns the piece that `turn` names, and no other. -/
theorem posn_step (n : Nat) : posn (n + 1) (.inl (turn (n % 8))) ≠ posn n (.inl (turn (n % 8))) ∧
    ∀ j, j ≠ .inl (turn (n % 8)) → posn (n + 1) j = posn n j := by
  have small : ∀ k : Fin 8, ∀ j : Fin 3,
      (j = turn k.val → posn (k.val + 1) (.inl j) ≠ posn k.val (.inl j)) ∧
      (j ≠ turn k.val → posn (k.val + 1) (.inl j) = posn k.val (.inl j)) := by decide
  have up : ∀ j, posn (n + 1) j = posn (n % 8 + 1) j := by
    intro j
    have e : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    match j with
    | .inl 0 => show (phase _).1 = (phase _).1; rw [e]
    | .inl 1 => show (phase _).2.1 = (phase _).2.1; rw [e]
    | .inl 2 => show (phase _).2.2 = (phase _).2.2; rw [e]
  have at8 : ∀ j, posn n j = posn (n % 8) j := by
    intro j
    have e : n % 8 = n % 8 % 8 := by omega
    match j with
    | .inl 0 => show (phase _).1 = (phase _).1; rw [← e]
    | .inl 1 => show (phase _).2.1 = (phase _).2.1; rw [← e]
    | .inl 2 => show (phase _).2.2 = (phase _).2.2; rw [← e]
  have lt : n % 8 < 8 := Nat.mod_lt _ (by omega)
  constructor
  · rw [up, at8]
    exact (small ⟨n % 8, lt⟩ _).1 rfl
  · intro j ne
    rw [up, at8]
    match j with
    | .inl j => exact (small ⟨n % 8, lt⟩ j).2 fun e => ne (congrArg Sum.inl e)

/-- The position has to be one that `s` turns into. -/
theorem posn_next {n : Nat} {i : Fin 3 ⊕ Empty} {t : Fin 3 ⊕ Empty → Bool}
    (e : i = .inl (turn (n % 8))) (change : t i ≠ posn n i) (rest : ∀ j, j ≠ i → t j = posn n j) :
    t = posn (n + 1) := by
  obtain ⟨a, b⟩ := posn_step n
  funext j
  by_cases h : j = i
  · rw [h]
    rw [← e] at a
    revert change a
    cases t i <;> cases posn n i <;> cases posn (n + 1) i <;> simp
  · rw [rest j h, b j (e ▸ h)]

/-- How many pushes a rod has made when it is at a place in a phase. -/
def paid : Nat → Bool × Bool → Nat
  | 0, (true, false) => 2
  | 0, (false, true) => 0
  | 0, _ => 1
  | 1, _ => 2
  | 2, (true, false) => 2
  | 2, (false, true) => 4
  | 2, _ => 3
  | 3, (false, true) => 4
  | 3, _ => 3
  | 4, (false, false) => 5
  | 4, (false, true) => 4
  | 4, _ => 3
  | 5, _ => 5
  | 6, (false, false) => 5
  | 6, (false, true) => 6
  | 6, _ => 7
  | _, (false, true) => 6
  | _, _ => 7

/-- The pushes that a rod has made at least after `n` moves, when it is at place `w`. Eight moves
cost six pushes. -/
def toll (n : Nat) (w : Bool × Bool) : Nat := 6 * (n / 8) + paid (n % 8) w

theorem toll_hop {n : Nat} {w v : Bool × Bool} (hw : open3 (n % 8) w = true)
    (hv : open3 (n % 8) v = true) (h : Hop w v) : toll n v ≤ toll n w + 1 := by
  have all : ∀ k : Fin 8, ∀ a b c d : Bool, open3 k.val (a, b) = true → open3 k.val (c, d) = true →
      ((c ≠ a ∧ d = b) ∨ (c = a ∧ d ≠ b)) → paid k.val (c, d) ≤ paid k.val (a, b) + 1 := by decide
  have : paid (n % 8) v ≤ paid (n % 8) w + 1 :=
    all ⟨n % 8, Nat.mod_lt _ (by omega)⟩ w.1 w.2 v.1 v.2 hw hv h
  unfold toll
  omega

theorem toll_move {n : Nat} {w : Bool × Bool} (hw : open3 (n % 8) w = true)
    (hv : open3 ((n + 1) % 8) w = true) : toll (n + 1) w ≤ toll n w := by
  have all : ∀ k : Fin 7, ∀ a b : Bool, open3 k.val (a, b) = true →
      open3 (k.val + 1) (a, b) = true → paid (k.val + 1) (a, b) ≤ paid k.val (a, b) := by decide
  have last : ∀ a b : Bool, open3 7 (a, b) = true → open3 0 (a, b) = true →
      6 + paid 0 (a, b) ≤ paid 7 (a, b) := by decide
  unfold toll
  by_cases h : n % 8 < 7
  · have e : (n + 1) % 8 = n % 8 + 1 := by omega
    have f : (n + 1) / 8 = n / 8 := by omega
    rw [e] at hv
    have := all ⟨n % 8, h⟩ w.1 w.2 hw hv
    rw [e, f]
    exact Nat.add_le_add_left this _
  · have e : (n + 1) % 8 = 0 := by omega
    have f : (n + 1) / 8 = n / 8 + 1 := by omega
    have g : n % 8 = 7 := by omega
    rw [e] at hv
    rw [g] at hw
    have := last w.1 w.2 hw hv
    rw [e, f, g]
    show 6 * (n / 8 + 1) + paid 0 (w.1, w.2) ≤ 6 * (n / 8) + paid 7 (w.1, w.2)
    omega

theorem toll_four (j : Nat) (w : Bool × Bool) : 3 * j + 2 ≤ toll (4 * j + 1) w := by
  have a : ∀ w, paid 1 w = 2 := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  have b : ∀ w, paid 5 w = 5 := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  unfold toll
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have e : (4 * j + 1) % 8 = 1 := by omega
    rw [e, a]
    omega
  · have e : (4 * j + 1) % 8 = 5 := by omega
    rw [e, b]
    omega

/-- The same rule `d` times. -/
def copies (d : Nat) : List (Rule (Fin 3 ⊕ Empty)) := List.replicate d some_on

theorem copies_length (d : Nat) : (copies d).length = d := List.length_replicate d _

theorem copies_get {d : Nat} (r : Fin (copies d).length) : (copies d).get r = some_on :=
  List.eq_of_mem_replicate (List.get_mem (copies d) r.val r.isLt)

theorem code3_inj : ∀ i j, code3 i = code3 j → i = j
  | .inl _, .inl _, h => congrArg Sum.inl (Fin.ext h)

theorem code3_lt : ∀ i, code3 i < 3
  | .inl i => i.isLt

theorem copies_small {d : Nat} : ∀ c, c ∈ copies d → c.length ≤ 3 := by
  intro c h
  rw [List.eq_of_mem_replicate h]
  exact Nat.le_refl 3

theorem named_copies (d : Nat) (i : Fin 3 ⊕ Empty) : named (copies d) i = d := by
  have e : ∀ r : Fin (copies d).length, Names ((copies d).get r) i := by
    intro r
    rw [copies_get]
    match i with
    | .inl 0 => exact ⟨true, by simp [some_on]⟩
    | .inl 1 => exact ⟨true, by simp [some_on]⟩
    | .inl 2 => exact ⟨true, by simp [some_on]⟩
  unfold named
  simp only [e, if_true, sum_same, copies_length, Nat.mul_one]

theorem work_copies (d : Nat) (l : List (Fin 3 ⊕ Empty)) : work (copies d) l = d * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [work, named_copies, ih, List.length_cons, Nat.mul_succ]
    omega

theorem posn_meets {d : Nat} (n : Nat) : Meets (copies d) (posn n) := by
  intro c h
  rw [List.eq_of_mem_replicate h]
  have all : ∀ k : Fin 8, (phase k.val).1 = true ∨ (phase k.val).2.1 = true ∨
      (phase k.val).2.2 = true := by decide
  rcases all ⟨n % 8, Nat.mod_lt _ (by omega)⟩ with h | h | h
  · exact ⟨(.inl 0, true), by simp [some_on], h⟩
  · exact ⟨(.inl 1, true), by simp [some_on], h⟩
  · exact ⟨(.inl 2, true), by simp [some_on], h⟩

/-- The example is a tour of legal positions. -/
theorem cycle_tour {d : Nat} : ∀ n k, Tour (copies d) (posn n) (cycle n k) (posn (n + k))
  | n, 0 => .stay (posn_meets n)
  | n, k + 1 => by
    have := cycle_tour (d := d) (n + 1) k
    rw [Nat.add_right_comm] at this
    exact .move (posn_meets n) (posn_step n).1 (posn_step n).2 this

theorem start_seated {d : Nat} : Seated (copies d) (posn 0) fun _ => (false, true) := by
  intro r
  show Allowed ((copies d).get r) _ _
  rw [copies_get, posn_allowed]
  rfl

/-- In every run with the moves of the example, every rod pays the toll. -/
theorem toll_run {d : Nat} {a b : (Fin 3 ⊕ Empty) ⊕ Fin (copies d).length → Place}
    {L : List ((Fin 3 ⊕ Empty) ⊕ Fin (copies d).length)}
    (run : Run (build code3 3 (copies d)) a L b) (r : Fin (copies d).length) :
    ∀ n k w, a = place (posn n) w → moves L = cycle n k →
      ∃ v, b = place (posn (n + k)) v ∧ toll (n + k) (v r) ≤ toll n (w r) + pushed r L := by
  have opens : ∀ {n w}, (build code3 3 (copies d)).Fits (place (posn n) w) →
      open3 (n % 8) (w r) = true := by
    intro n w h
    obtain ⟨t, v, e, ok⟩ := (fits_iff code3_inj code3_lt copies_small _).1 h
    have same : w r = v r := by
      have h := congrFun e (.inr r)
      exact Prod.ext (bit_inj (congrArg Prod.fst h)) (bit_inj (congrArg (fun d : Place => d.2.2) h))
    have g := ok r
    rw [← same, ← place_pieces e] at g
    have g : Allowed ((copies d).get r) (posn n) (w r) := g
    rw [copies_get, posn_allowed] at g
    exact g
  induction run with
  | @stay a _ =>
    intro n k w e m
    match k, m with
    | 0, _ => exact ⟨w, e, Nat.le_add_right _ _⟩
  | @push a b c p L fits slide run ih =>
    intro n k w e m
    obtain ⟨t, v, e', _⟩ := (fits_iff code3_inj code3_lt copies_small b).1 run.start
    have fits' := run.start
    rw [e, e'] at slide
    rw [e] at fits
    rw [e'] at fits'
    rcases one_push slide with ⟨i, rfl, change, rest, same⟩ | ⟨q, rfl, same, hop, rest⟩
    · match k, m with
      | k + 1, m =>
        injection m with m0 m1
        have next := posn_next m0 change rest
        rw [next] at e' fits'
        obtain ⟨x, e'', h⟩ := ih (n + 1) k v e' m1
        rw [Nat.add_right_comm] at e'' h
        refine ⟨x, e'', Nat.le_trans h ?_⟩
        rw [same] at fits' ⊢
        exact Nat.add_le_add_right (toll_move (opens fits) (opens fits')) _
    · rw [same] at e' fits'
      obtain ⟨x, e'', h⟩ := ih n k v e' m
      refine ⟨x, e'', Nat.le_trans h ?_⟩
      show toll n (v r) + pushed r L ≤ toll n (w r) + ((if q = r then 1 else 0) + pushed r L)
      by_cases g : q = r
      · rw [g] at hop
        have := toll_hop (opens fits) (opens fits') hop
        rw [if_pos g]
        omega
      · rw [if_neg g, rest r fun e => g e.symm]
        omega

/-- **Three quarters of a push are needed.** Three pieces, at least one of them on, and this rule is
written `d` times. Every piece is in `d` rules. For the tour `cycle` with `4 * j + 1` moves the box
needs exactly `d * (3 * j + 2)` hidden pushes, which is the bound of `few_pushes`. -/
theorem three_quarters (d j : Nat) :
    (∃ L v, Run (build code3 3 (copies d)) (place (posn 0) fun _ => (false, true)) L
      (place (posn (4 * j + 1)) v) ∧ moves L = cycle 0 (4 * j + 1) ∧ rods L = d * (3 * j + 2)) ∧
    ∀ L b, Run (build code3 3 (copies d)) (place (posn 0) fun _ => (false, true)) L b →
      moves L = cycle 0 (4 * j + 1) → d * (3 * j + 2) ≤ rods L := by
  have least : ∀ L b, Run (build code3 3 (copies d)) (place (posn 0) fun _ => (false, true)) L b →
      moves L = cycle 0 (4 * j + 1) → d * (3 * j + 2) ≤ rods L := by
    intro L b run m
    have e : d * (3 * j + 2) = sum (copies d).length fun _ => 3 * j + 2 := by
      rw [sum_same, copies_length]
    rw [e, rods_sum]
    refine sum_le fun r => ?_
    obtain ⟨v, _, h⟩ := toll_run run r 0 (4 * j + 1) _ rfl m
    have g := toll_four j (v r)
    rw [Nat.zero_add] at h
    have z : toll 0 (false, true) = 0 := rfl
    rw [z] at h
    omega
  refine ⟨?_, least⟩
  have tour := cycle_tour (d := d) 0 (4 * j + 1)
  rw [Nat.zero_add] at tour
  obtain ⟨L, v, run, blocks, _, most⟩ := few_pushes code3_inj code3_lt copies_small tour start_seated
  have m := blocks.moves_eq
  have h := least L _ run m
  have len := copies_length d
  rw [work_copies, cycle_length] at most
  refine ⟨L, v, run, m, Nat.le_antisymm ?_ h⟩
  have a : d * (4 * j + 1) = 4 * (d * j) + d := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_one]
  have b : d * (3 * j + 2) = 3 * (d * j) + 2 * d := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm d 2]
  rw [a] at most
  rw [b]
  omega

/-- Every run of the box is a tour of the pieces. -/
theorem run_tour {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}
    (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {a b : (V ⊕ H) ⊕ Fin F.length → Place}
    {L : List ((V ⊕ H) ⊕ Fin F.length)} (run : Run (build code N F) a L b) :
    ∀ s w, a = place s w → ∃ t v, b = place t v ∧ Seated F t v ∧ Tour F s (moves L) t := by
  induction run with
  | @stay a fits =>
    intro s w e
    obtain ⟨t, v, e', ok⟩ := (fits_iff inj lt small a).1 fits
    have same := place_pieces (e.symm.trans e')
    rw [same]
    exact ⟨t, v, e', ok, .stay (seated_meets ok)⟩
  | @push a b c p L fits slide run ih =>
    intro s w e
    obtain ⟨s', w', e0, ok⟩ := (fits_iff inj lt small a).1 fits
    have same := place_pieces (e.symm.trans e0)
    have legal : Meets F s := same ▸ seated_meets ok
    obtain ⟨t, v, e', _⟩ := (fits_iff inj lt small b).1 run.start
    obtain ⟨u, x, e'', ok', tour⟩ := ih t v e'
    rw [e, e'] at slide
    refine ⟨u, x, e'', ok', ?_⟩
    rcases one_push slide with ⟨i, rfl, change, rest, _⟩ | ⟨q, rfl, same, _, _⟩
    · exact .move legal change rest tour
    · rw [same] at tour
      exact tour

/-- **Two pushes for a rule are needed.** The same pieces and rules. The goal is one move away, and
every piece is in `d` rules. Every solution takes at least `2 * d + 1` pushes, whatever its moves
are. This is the bound of `few_pushes_each`. -/
theorem two_needed (d : Nat) {L : List ((Fin 3 ⊕ Empty) ⊕ Fin (copies d).length)}
    {v : Fin (copies d).length → Bool × Bool}
    (run : Run (build code3 3 (copies d)) (place (posn 0) fun _ => (false, true)) L
      (place (posn 1) v)) : 2 * d + 1 ≤ L.length := by
  have moved : 1 ≤ (moves L).length := by
    obtain ⟨t, x, e, _, tour⟩ := run_tour code3_inj code3_lt copies_small run _ _ rfl
    have same := place_pieces e
    rw [← same] at tour
    cases m : moves L with
    | nil =>
      rw [m] at tour
      generalize hs : posn 0 = s at tour
      generalize ht : posn 1 = t' at tour
      cases tour with
      | stay _ =>
        have := congrFun (hs.trans ht.symm) (.inl 2)
        exact absurd this (by decide)
    | cons i l => exact Nat.succ_le_succ (Nat.zero_le _)
  have e : d * 2 = sum (copies d).length fun _ => 2 := by rw [sum_same, copies_length]
  have hidden : d * 2 ≤ rods L := by
    rw [e, rods_sum]
    refine sum_le fun r => ?_
    let far : Bool × Bool → Nat := fun w => (if w.1 then 0 else 1) + if w.2 then 1 else 0
    have one : ∀ w v, Hop w v → far w ≤ far v + 1 := by
      have all : ∀ a b c d : Bool, ((c ≠ a ∧ d = b) ∨ (c = a ∧ d ≠ b)) →
          ((if a then 0 else 1) + if b then 1 else 0) ≤
            ((if c then 0 else 1) + if d then 1 else 0) + 1 := by decide
      exact fun w v h => all w.1 w.2 v.1 v.2 h
    obtain ⟨t, x, e, ok, h⟩ := far_rod code3_inj code3_lt copies_small one run r _ _ rfl
    have at_goal : far (x r) = 0 := by
      have g := ok r
      rw [← place_pieces e] at g
      have g : Allowed ((copies d).get r) (posn 1) (x r) := g
      rw [copies_get, posn_allowed] at g
      have all : ∀ a b : Bool, open3 1 (a, b) = true →
          ((if a then 0 else 1) + if b then 1 else 0) = 0 := by decide
      exact all (x r).1 (x r).2 g
    have z : far (false, true) = 2 := rfl
    rw [at_goal, z] at h
    omega
  rw [length_moves]
  omega

end Rods
end HiddenWork
