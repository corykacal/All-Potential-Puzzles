-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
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
