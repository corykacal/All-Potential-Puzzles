-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## All rods -/

/-- A sum over the rods. -/
def sum : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f 0 + sum m fun r => f r.succ

theorem sum_le : ∀ {m : Nat} {f g : Fin m → Nat}, (∀ r, f r ≤ g r) → sum m f ≤ sum m g
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, _, h => Nat.add_le_add (h 0) (sum_le fun r => h r.succ)

theorem sum_add : ∀ {m : Nat} (f g : Fin m → Nat),
    (sum m fun r => f r + g r) = sum m f + sum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    have := sum_add (fun r => f r.succ) fun r => g r.succ
    simp only [sum, this]
    omega

theorem sum_mul (a : Nat) : ∀ {m : Nat} (f : Fin m → Nat), (sum m fun r => a * f r) = a * sum m f
  | 0, _ => rfl
  | m + 1, f => by
    have := sum_mul a fun r => f r.succ
    simp only [sum, this, Nat.mul_add]

theorem sum_same (a : Nat) : ∀ {m : Nat}, (sum m fun _ => a) = m * a
  | 0 => by simp [sum]
  | m + 1 => by
    have := sum_same a (m := m)
    simp only [sum, this, Nat.succ_mul]
    omega

theorem sum_one : ∀ {m : Nat} (q : Fin m), (sum m fun r => if q = r then 1 else 0) = 1
  | m + 1, ⟨0, h⟩ => by
    have e : (fun r : Fin m => if (⟨0, h⟩ : Fin (m + 1)) = r.succ then 1 else 0) = fun _ => 0 := by
      funext r
      exact if_neg fun e => by have := congrArg Fin.val e; simp at this
    have f : (if (⟨0, h⟩ : Fin (m + 1)) = 0 then 1 else 0) = 1 := if_pos rfl
    simp only [sum, e, f, sum_same]
    omega
  | m + 1, ⟨k + 1, h⟩ => by
    have e : (fun r : Fin m => if (⟨k + 1, h⟩ : Fin (m + 1)) = r.succ then 1 else 0) =
        fun r => if (⟨k, Nat.lt_of_succ_lt_succ h⟩ : Fin m) = r then 1 else 0 := by
      funext r
      congr 1
      simp [Fin.ext_iff]
    have f : (if (⟨k + 1, h⟩ : Fin (m + 1)) = 0 then 1 else 0) = 0 :=
      if_neg fun e => by have := congrArg Fin.val e; simp at this
    simp only [sum, e, f, sum_one]

/-- The pushes of all rods together. -/
theorem rods_sum {m : Nat} (l : List (I ⊕ Fin m)) : rods l = sum m fun r => pushed r l := by
  induction l with
  | nil => simp [rods, pushed, sum_same]
  | cons p l ih =>
    cases p with
    | inl _ => exact ih
    | inr q =>
      show 1 + rods l = sum m fun r => (if q = r then 1 else 0) + pushed r l
      rw [sum_add, sum_one, ih]

open Classical in
/-- How many rules name a piece. -/
noncomputable def named (F : List (Rule I)) (i : I) : Nat :=
  sum F.length fun r => if Names (F.get r) i then 1 else 0

/-- The number of rules that name the moved piece, added up over the moves. -/
noncomputable def work (F : List (Rule I)) : List I → Nat
  | [] => 0
  | i :: l => named F i + work F l

open Classical in
theorem hits_sum (F : List (Rule I)) (l : List I) :
    (sum F.length fun r => hits (F.get r) l) = work F l := by
  induction l with
  | nil => exact sum_same 0
  | cons i l ih =>
    show (sum F.length fun r => (if Names (F.get r) i then 1 else 0) + hits (F.get r) l) = _
    rw [sum_add, ih]
    rfl

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- One rod goes to another place. -/
theorem one_rod (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s : V ⊕ H → Bool} (r : Fin F.length)
    {x y : Bool × Bool} {k : Nat} (p : Hops (Allowed (F.get r) s) x k y) :
    ∀ w, Seated F s w → w r = x →
      ∃ P, Run (build code N F) (place s w) P (place s (put w r y)) ∧ moves P = [] ∧
        pushed r P = k ∧ ∀ q, q ≠ r → pushed q P = 0 := by
  have fits : ∀ w, Seated F s w → (build code N F).Fits (place s w) := fun w ok =>
    (fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩
  induction p with
  | @stay x _ =>
    intro w ok e
    have same : put w r x = w := by
      funext q
      by_cases h : q = r
      · rw [h, put_same, e]
      · exact put_other w x h
    rw [same]
    exact ⟨[], .stay (fits w ok), rfl, rfl, fun _ _ => rfl⟩
  | @hop x u y k _ j p ih =>
    intro w ok e
    have ok' : Seated F s (put w r u) := by
      intro q
      by_cases h : q = r
      · rw [h, put_same]
        exact p.start
      · rw [put_other w u h]
        exact ok q
    obtain ⟨P, run, none, one, other⟩ := ih (put w r u) ok' (put_same w r u)
    have twice : put (put w r u) r y = put w r y := by
      funext q
      by_cases h : q = r
      · rw [h, put_same, put_same]
      · rw [put_other _ _ h, put_other _ _ h, put_other _ _ h]
    rw [twice] at run
    refine ⟨.inr r :: P, .push (fits w ok) ?_ run, none, ?_, fun q h => ?_⟩
    · constructor
      · show PlatesOnRods.Near (bit (w r).1, 0, bit (w r).2)
          (bit (put w r u r).1, 0, bit (put w r u r).2)
        rw [put_same, e]
        exact hop_near j
      · intro q hq
        cases q with
        | inl _ => rfl
        | inr t =>
          have ne : t ≠ r := fun e => hq (congrArg Sum.inr e)
          show (bit (put w r u t).1, (0 : Int), bit (put w r u t).2) = (bit (w t).1, 0, bit (w t).2)
          rw [put_other _ _ ne]
    · show (if r = r then 1 else 0) + pushed r P = k + 1
      rw [if_pos rfl, one]
      omega
    · show (if r = q then 1 else 0) + pushed q P = 0
      rw [if_neg fun e => h e.symm, other q h]

/-- All rods go to other places, one rod after the other. -/
theorem all_rods (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s : V ⊕ H → Bool} {w v : Fin F.length → Bool × Bool}
    {k : Fin F.length → Nat} (ok : Seated F s w)
    (p : ∀ r, Hops (Allowed (F.get r) s) (w r) (k r) (v r)) :
    ∃ P, Run (build code N F) (place s w) P (place s v) ∧ moves P = [] ∧ ∀ r, pushed r P = k r := by
  have go : ∀ m, m ≤ F.length → ∃ P, Run (build code N F) (place s w) P
      (place s fun r => if r.val < m then v r else w r) ∧ moves P = [] ∧
      ∀ r, pushed r P = if r.val < m then k r else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : (fun r : Fin F.length => if r.val < 0 then v r else w r) = w := by
        funext r
        exact if_neg (Nat.not_lt_zero _)
      rw [e]
      exact ⟨[], .stay ((fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩), rfl, fun r =>
        (if_neg (Nat.not_lt_zero _)).symm⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, run, none, count⟩ := ih (by omega)
      let r : Fin F.length := ⟨m, hm⟩
      have seat : Seated F s fun r => if r.val < m then v r else w r := by
        intro q
        show Allowed _ _ (if q.val < m then v q else w q)
        split
        · exact (p q).stop
        · exact ok q
      obtain ⟨Q, run', none', one, other⟩ := one_rod inj lt small r (p r) _ seat
        (if_neg (Nat.lt_irrefl m))
      have e : put (fun r => if r.val < m then v r else w r) r (v r) =
          fun r => if r.val < m + 1 then v r else w r := by
        funext q
        by_cases h : q = r
        · rw [h, put_same]
          exact (if_pos (Nat.lt_succ_self m)).symm
        · rw [put_other _ _ h]
          have : q.val ≠ m := fun e => h (Fin.ext e)
          by_cases g : q.val < m
          · rw [if_pos g, if_pos (by omega)]
          · rw [if_neg g, if_neg (by omega)]
      rw [e] at run'
      refine ⟨P ++ Q, run.trans run', by rw [moves_append, none, none']; rfl, fun q => ?_⟩
      rw [pushed_append, count]
      by_cases h : q = r
      · rw [h, one, if_neg (Nat.lt_irrefl m), if_pos (Nat.lt_succ_self m), Nat.zero_add]
      · rw [other q h, Nat.add_zero]
        have : q.val ≠ m := fun e => h (Fin.ext e)
        by_cases g : q.val < m
        · rw [if_pos g, if_pos (by omega)]
        · rw [if_neg g, if_neg (by omega)]
  obtain ⟨P, run, none, count⟩ := go F.length (Nat.le_refl _)
  have e : (fun r : Fin F.length => if r.val < F.length then v r else w r) = v := by
    funext r
    exact if_pos r.isLt
  rw [e] at run
  exact ⟨P, run, none, fun r => by rw [count, if_pos r.isLt]⟩

/-- The run that a tour gives, with one count for every rod. -/
theorem tour_run (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : V ⊕ H → Bool} {l : List (V ⊕ H)}
    (tour : Tour F s l t) :
    ∀ w, Seated F s w → ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ Seated F t v ∧
      Blocks F L l ∧ ∀ r, pushed r L ≤ 2 * hits (F.get r) l ∧
        4 * pushed r L + debt (F.get r) t (v r) ≤ 3 * hits (F.get r) l + debt (F.get r) s (w r) := by
  induction tour with
  | @stay s _ =>
    intro w ok
    exact ⟨[], w, .stay ((fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩), ok, .none, fun r =>
      ⟨Nat.zero_le _, by show 4 * 0 + _ ≤ 3 * 0 + _; omega⟩⟩
  | @move s t u i l _ change rest tour ih =>
    intro w ok
    have step : ∀ r, ∃ k v, Hops (Allowed (F.get r) s) (w r) k v ∧ Allowed (F.get r) t v ∧ k ≤ 2 ∧
        (k ≠ 0 → Names (F.get r) i) ∧
        4 * k + debt (F.get r) t v ≤ 3 * hits (F.get r) [i] + debt (F.get r) s (w r) := fun r =>
      rod_step (small _ (List.get_mem F r.val r.isLt)) change rest
        (tour.start _ (List.get_mem F r.val r.isLt)) (ok r)
    obtain ⟨k, step⟩ := Classical.skolem.1 step
    obtain ⟨v, step⟩ := Classical.skolem.1 step
    obtain ⟨P, run, none, count⟩ := all_rods inj lt small ok fun r => (step r).1
    obtain ⟨L, x, run', seat, blocks, bound⟩ := ih v fun r => (step r).2.1
    have mid : (build code N F).Fits (place s v) :=
      (fits_iff inj lt small _).2 ⟨s, v, rfl, fun r => (step r).1.stop⟩
    refine ⟨P ++ .inl i :: L, x, run.trans (.push mid (plate_slides v change rest) run'), seat,
      .block none (fun r h => (step r).2.2.2.1 (by rw [← count]; exact h))
        (fun r => by rw [count]; exact (step r).2.2.1) blocks, fun r => ?_⟩
    have e : pushed r (P ++ .inl i :: L) = k r + pushed r L := by
      rw [pushed_append, count]
      rfl
    have f : hits (F.get r) (i :: l) = hits (F.get r) [i] + hits (F.get r) l := by
      simp only [hits, Nat.add_zero]
    have g : k r ≤ 2 * hits (F.get r) [i] := by
      by_cases h : k r = 0
      · omega
      · rw [hits_one ((step r).2.2.2.1 h)]
        exact (step r).2.2.1
    have b := bound r
    have d := (step r).2.2.2.2
    rw [e, f]
    omega

end Box
