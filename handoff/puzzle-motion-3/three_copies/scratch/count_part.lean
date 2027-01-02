-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### How many rules name three pieces -/

/-- A rule that names at least two pieces. -/
def more (c : Rule I) : Bool := decide (1 < c.length)

theorem sheet_more : (sheetRules F).countP more = 18 * n + 4 * F.countP more + 4 := by
  have a := count_bind (f := easy (n := n) (W := W)) (t := more) (m := 8) (fun _ => rfl) Listed.all
  have b := count_bind (f := agree (n := n) (W := W)) (t := more) (m := 4) (fun _ => rfl) Listed.all
  have c := count_bind (f := hard (n := n) (W := W)) (t := more) (m := 6) (fun _ => rfl) Listed.all
  have d := count_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (t := more)
    (m := F.countP more) (fun k => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [more, rename]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e2 : (Listed.all : List (Fin (n + 1))).length = n + 1 := fins_length _
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.countP_append, a, b, c, d, e1, e2, e3]
  omega

theorem three_wide : (threeRules F).countP wide = 60 * n + 12 * F.countP more + 13 := by
  have a := count_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c)) (t := wide)
    (m := (sheetRules F).countP more) (fun c => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, more, guarded, rename]; omega) Listed.all
  have b := count_bind
    (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (t := wide) (m := 6) (fun _ => by simp [nested, wide]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  have first : wide [((.inr (.inl 0) : Fin n ⊕ Hid (Sheet n W)), true), (.inr (.inl 1), true),
    (.inr (.inl 2), true)] = true := rfl
  rw [threeRules, List.countP_cons_of_pos _ _ first, List.countP_append, a, b, e1, e3, sheet_more]
  omega

/-- Cutting a long rule gives two rules on three pieces at least. -/
theorem cut_wide (G : List (Rule I)) : (cut G).countP wide = G.countP wide + G.countP long := by
  have e : (Listed.all : List (Long G)).length = G.countP long := by
    show (G.filter long).attach.length = _
    rw [List.length_attach, List.countP_eq_length_filter]
  have big : ∀ c : Long G, 3 < c.1.length := fun c => by
    simpa [long] using (List.mem_filter.1 c.2).2
  have a : ((Listed.all : List (Long G)).map (front G)).countP wide = G.countP long := by
    rw [← e, ← List.length_map (as := Listed.all) (front G)]
    refine (List.countP_eq_length _).2 fun r h => ?_
    obtain ⟨c, _, k⟩ := List.mem_map.1 h
    have := big c
    rw [← k]
    simp only [wide, front, half, rename, if_true, List.length_cons, List.length_map,
      List.length_take, decide_eq_true_eq]
    omega
  have b : ((Listed.all : List (Long G)).map (back G)).countP wide = G.countP long := by
    rw [← e, ← List.length_map (as := Listed.all) (back G)]
    refine (List.countP_eq_length _).2 fun r h => ?_
    obtain ⟨c, _, k⟩ := List.mem_map.1 h
    have := big c
    rw [← k]
    simp only [wide, back, half, rename, if_neg (show ¬ (1 : Fin 2) = 0 by decide),
      List.length_cons, List.length_map, List.length_drop, decide_eq_true_eq]
    omega
  have c : ∀ G : List (Rule I),
      (G.filter fun c => !long c).countP wide + G.countP long = G.countP wide := by
    intro G
    induction G with
    | nil => rfl
    | cons r G ih =>
      by_cases l : 3 < r.length
      · have l1 : long r = true := decide_eq_true l
        have l2 : wide r = true := decide_eq_true (by omega)
        rw [List.filter_cons_of_neg (by simp [l1]), List.countP_cons_of_pos long G l1,
          List.countP_cons_of_pos wide G l2]
        omega
      · have l1 : long r = false := decide_eq_false l
        have l3 : ¬ long r = true := by simp [l1]
        rw [List.filter_cons_of_pos (by simp [l1]), List.countP_cons_of_neg long G l3]
        by_cases w : wide r = true
        · rw [List.countP_cons_of_pos _ _ w, List.countP_cons_of_pos _ _ w]
          omega
        · rw [List.countP_cons_of_neg _ _ w, List.countP_cons_of_neg _ _ w]
          exact ih
  have d : ((G.filter fun c => !long c).map (rename (Sum.inl : I → I ⊕ Long G × Fin 1))).countP wide
      = (G.filter fun c => !long c).countP wide := by
    rw [List.countP_map]
    exact List.countP_congr fun r _ => by simp [wide, rename]
  have := c G
  rw [cut, List.countP_append, List.countP_append, a, b, d]
  omega

theorem machine_wide :
    (machine F).countP wide = 84 * n + 12 * F.countP more + 12 * F.countP wide + 13 := by
  have a : (machine F).countP wide = (cut (threeRules F)).countP wide := by
    rw [machine, List.countP_map]
    exact List.countP_congr fun r _ => by simp [wide, rename]
  rw [a, cut_wide, three_wide, three_long]
  omega

/-- In the machine of a circuit `84 n + 48 g + 13` rules name three pieces. The other twelve name
fewer. So this many contacts between three parts are enough when every part has one direction. -/
theorem circuit_three_parts (C : Circuit n g) :
    (machine C.wiring).countP wide = 84 * n + 48 * g + 13 := by
  have a := count_bind (f := CompactMachine.gateRules C) (t := more) (m := 3) (fun _ => rfl)
    (CompactMachine.fins g)
  have b : C.wiring.countP more = 3 * g := by
    unfold Circuit.wiring
    rw [List.countP_cons_of_neg _ _ (by simp [more]), a, CompactMachine.fins_length]
  rw [machine_wide, b, wiring_wide]
  omega

