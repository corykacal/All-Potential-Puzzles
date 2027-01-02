/-!
# Which Night Line rules need the largest edit

Prepend NightLine.lean and NightGap.lean. Every click costs one. `Width F n w` says that `w` is the
least number for which edits of at most `w` clicks connect all shortest scripts of the rule `F` on
`n` rows.

* `Crit F p` states the three conditions on `p + 7` rows. Lists name the centered rows from the last
  one up. `width_iff` proves that the width is `2 ^ (p + 4)` exactly under these conditions.
* `apart` is the lower bound. Scripts to the two tied parked sets part when at least
  `2 ^ (p + 3) - 1` clicks remain. `crit_link` applies it on both sides of the last crossing.
* `narrow` is the other direction. Edits of `2 ^ (p + 4) - 2` clicks connect every other rule.
* `far_exact` gives a rule with three centers and exactly two shortest scripts.
* `width_exact` is the largest width on every number of rows. It is 0 through four rows, 2 on five
  and six rows and `2 ^ (n - 3)` from seven rows on.
-/

namespace NightReach
open NightLine NightLine.Pos NightGap

variable {F : List Nat → Prop} {D a P : Nat → Int} {G H : Board → Prop}

/-! ### Parked sets -/

theorem conf_ext : ∀ {x y : Conf}, x.rows = y.rows → x.set = y.set → x = y
  | .nil, y, r, _ => by rw [rows_zero (T := y) r.symm]
  | .one, y, r, e => by
      rcases rows_one (T := y) r.symm with rfl | rfl
      · rfl
      · simp [Conf.set] at e
  | .skip x, .nil, r, _ => by simp [Conf.rows] at r
  | .skip x, .one, r, e => by
      have : x = .nil := rows_zero (by simpa [Conf.rows] using r)
      subst this
      simp [Conf.set] at e
  | .skip x, .skip y, r, e => by
      rw [conf_ext (x := x) (y := y) (by simpa [Conf.rows] using r) e]
  | .skip x, .park y, r, e => by
      have := Conf.set_bound x (y.rows + 2) (by
        have e : x.set = (y.rows + 2) :: y.set := e
        rw [e]; simp)
      simp [Conf.rows] at r
      omega
  | .park x, .nil, r, _ => by simp [Conf.rows] at r
  | .park x, .one, r, _ => by simp [Conf.rows] at r
  | .park x, .skip y, r, e => by
      have := Conf.set_bound y (x.rows + 2) (by
        have e : (x.rows + 2) :: x.set = y.set := e
        rw [← e]; simp)
      simp [Conf.rows] at r
      omega
  | .park x, .park y, r, e => by
      rw [conf_ext (x := x) (y := y) (by simpa [Conf.rows] using r)
        (by simp [Conf.set] at e; exact e.2)]

/-- The parked sets of the example. -/
def solo (d : Nat) : Conf := skips d .one
def two (p : Nat) : Conf := skips p (.park .nil)
def deep (p : Nat) : Conf := .park (.home (p + 1))
def outer (p : Nat) : Conf := .park (solo (p + 2))
def inner (p : Nat) : Conf := .skip (.park (two p))

@[simp] theorem solo_rows (d : Nat) : (solo d).rows = d + 1 := by
  simp [solo, skips_rows, Conf.rows]; omega
@[simp] theorem solo_set (d : Nat) : (solo d).set = [1] := by simp [solo, skips_set, Conf.set]
@[simp] theorem two_rows (p : Nat) : (two p).rows = p + 2 := by
  simp [two, skips_rows, Conf.rows]; omega
@[simp] theorem two_set (p : Nat) : (two p).set = [2] := by
  simp [two, skips_set, Conf.set, Conf.rows]
@[simp] theorem deep_rows (p : Nat) : (deep p).rows = p + 3 := by
  simp [deep, Conf.rows, Conf.home_rows]
@[simp] theorem deep_set (p : Nat) : (deep p).set = [p + 3] := by
  simp [deep, Conf.set, Conf.home_rows, Conf.home_set]
@[simp] theorem outer_rows (p : Nat) : (outer p).rows = p + 5 := by
  show (solo (p + 2)).rows + 2 = p + 5
  rw [solo_rows]
@[simp] theorem outer_set (p : Nat) : (outer p).set = [p + 5, 1] := by
  show ((solo (p + 2)).rows + 2) :: (solo (p + 2)).set = [p + 5, 1]
  rw [solo_rows, solo_set]
@[simp] theorem inner_rows (p : Nat) : (inner p).rows = p + 5 := by
  show (two p).rows + 2 + 1 = p + 5
  rw [two_rows]
@[simp] theorem inner_set (p : Nat) : (inner p).set = [p + 4, 2] := by
  show ((two p).rows + 2) :: (two p).set = [p + 4, 2]
  rw [two_rows, two_set]

@[simp] theorem solo_val (law : Law F unit D a P) (d : Nat) : (solo d).val a = 1 := by
  simp [solo, skips_val, Conf.val, worth_one law]
@[simp] theorem two_val (p : Nat) : (two p).val a = a 2 := by
  simp [two, skips_val, Conf.val, Conf.rows]
@[simp] theorem deep_val (p : Nat) : (deep p).val a = a (p + 3) := by
  simp [deep, Conf.val, Conf.home_rows, Conf.home_val]
@[simp] theorem outer_val (law : Law F unit D a P) (p : Nat) : (outer p).val a = a (p + 5) + 1 := by
  show a ((solo (p + 2)).rows + 2) + (solo (p + 2)).val a = a (p + 5) + 1
  rw [solo_rows, solo_val law]
@[simp] theorem inner_val (p : Nat) : (inner p).val a = a (p + 4) + a 2 := by
  show a ((two p).rows + 2) + (two p).val a = a (p + 4) + a 2
  rw [two_rows, two_val]

theorem pow_two (p : Nat) : (2 : Int) ^ (p + 2) = 4 * 2 ^ p := by
  rw [Int.pow_succ, Int.pow_succ]; omega
theorem pow_three (p : Nat) : (2 : Int) ^ (p + 3) = 8 * 2 ^ p := by
  rw [Int.pow_succ, pow_two]; omega
theorem pow_four (p : Nat) : (2 : Int) ^ (p + 4) = 16 * 2 ^ p := by
  rw [Int.pow_succ, pow_three]; omega

/-! ### Which rules reach the maximum -/

/-- The criterion on `p + 7` rows. Lists name the centered rows from the last one up. -/
structure Crit (F : List Nat → Prop) (p : Nat) : Prop where
  alone : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ p + 3 → ¬ F [j, i]
  pair : F [p + 5, p + 3]
  first : F [p + 7, p + 5, 1]
  second : F [p + 7, p + 4, 2]
  top : ∀ t, 2 ≤ t → t ≤ p + 3 → ¬ F [p + 7, p + 5, t]
  next : ∀ t, 3 ≤ t → t ≤ p + 2 → ¬ F [p + 7, p + 4, t]

/-- The numbers of the example, for every rule without pairs in the first rows. -/
theorem flat_numbers (h : Rule F) (law : Law F unit D a P) {p : Nat} (e : short D (p + 3) = 0) :
    D (p + 3) = 2 ^ (p + 4) - 2 ∧ D (p + 2) = 2 ^ (p + 3) - 2 ∧ a 2 = 3 ∧
      a (p + 3) = 2 ^ (p + 3) - 1 := by
  have e2 := short_below h law e (m := p + 2) (by omega)
  have e0 := short_below h law e (m := 2) (by omega)
  have g : a (p + 3) = D (p + 3) - D (p + 2) - 1 := worth law (p + 2)
  have g2 : a 2 = D 2 - D 1 - 1 := worth law 1
  have d1 := price_one law
  unfold short at e e2 e0
  have e1 : (2 : Int) ^ (p + 3 + 1) = 2 ^ (p + 4) := rfl
  have e3 : (2 : Int) ^ (p + 2 + 1) = 2 ^ (p + 3) := rfl
  omega

theorem set_gap : ∀ (T : Conf) {i k : Nat} {s : List Nat}, T.set = i :: k :: s → k + 2 ≤ i
  | .nil, _, _, _, e => by simp [Conf.set] at e
  | .one, _, _, _, e => by simp [Conf.set] at e
  | .skip x, _, _, _, e => set_gap x e
  | .park x, i, k, s, e => by
      simp [Conf.set] at e
      have := Conf.set_bound x k (by rw [e.2]; simp)
      omega

/-- In rows without allowed pairs a parked set has at most one row. -/
theorem flat_set (h : Rule F) {k : Nat} (alone : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ k → ¬ F [j, i])
    {T : Conf} (r : T.rows ≤ k) (f : F T.set) : T.set = [] ∨ ∃ t, 1 ≤ t ∧ t ≤ T.rows ∧
      T.set = [t] := by
  match e : T.set with
  | [] => exact .inl rfl
  | [t] =>
    have := Conf.set_bound T t (by rw [e]; simp)
    exact .inr ⟨t, this.1, this.2, rfl⟩
  | i :: j :: s =>
    have g := set_gap T e
    have b1 := Conf.set_bound T i (by rw [e]; simp)
    have b2 := Conf.set_bound T j (by rw [e]; simp)
    exact (alone j i b2.1 g (by omega) (h.sub (by simp) (e ▸ f))).elim

section
variable {p : Nat} (h : Rule F) (law : Law F unit D a P) (K : Crit F p)
include h law K

theorem crit_peak {j : Nat} (le : j ≤ p + 1) : P (j + 2) = 0 := by
  obtain ⟨T, rT, fT, vT⟩ := law.eq j
  have v := Conf.val_of_set a T
  match e : T.set with
  | [] => rw [e] at v; simp at v; omega
  | i :: s =>
    have b := Conf.set_bound T i (by rw [e]; simp)
    exact (K.alone i (j + 2) b.1 (by omega) (by omega) (h.sub (by simp) (e ▸ fT))).elim

theorem crit_short : ∀ m, m ≤ p + 3 → short D m = 0
  | 0, _ => short_zero law
  | 1, _ => by rw [short_step law, short_zero law, law.one]; rfl
  | m + 2, le => by
      rw [short_step law, crit_short (m + 1) (by omega)]
      have : P (m + 1 + 1) = 0 := crit_peak h law K (by omega)
      rw [this]; rfl

theorem crit_five : P (p + 5) = a (p + 3) := by
  have e := crit_short h law K (p + 3) (by omega)
  have v := flat_numbers h law e
  obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 3)
  have b := half h law (h.tail fT)
  rw [rT] at b
  have vT : T.val a = P (p + 5) := vT
  have le := law.le (deep p) (by rw [deep_rows, deep_set]; exact K.pair)
  rw [deep_val, deep_rows] at le
  have q3 := pow_three p
  have q4 := pow_four p
  omega

theorem crit_gap : a (p + 5) = a (p + 4) + 2 := by
  have g1 : a (p + 5) = D (p + 5) - D (p + 4) - 1 := worth law (p + 4)
  have q1 : D (p + 5) = 2 * (1 + D (p + 4) - P (p + 5)) := price law (p + 4)
  have g2 : a (p + 4) = D (p + 4) - D (p + 3) - 1 := worth law (p + 3)
  have t2 := crit_five h law K
  have v := flat_numbers h law (crit_short h law K (p + 3) (by omega))
  have q3 := pow_three p
  have q4 := pow_four p
  omega

/-- The two tied sets and nothing else. -/
theorem crit_last : P (p + 7) = a (p + 5) + 1 ∧ ∀ T : Conf, T.rows = p + 5 →
    F ((p + 7) :: T.set) → T.val a = P (p + 7) → T = outer p ∨ T = inner p := by
  have v := flat_numbers h law (crit_short h law K (p + 3) (by omega))
  have gap := crit_gap h law K
  have le := law.le (outer p) (by rw [outer_rows, outer_set]; exact K.first)
  rw [outer_val law, outer_rows] at le
  have le : a (p + 5) + 1 ≤ P (p + 7) := le
  have one := worth_one law
  have up : a (p + 3) + 2 ≤ a (p + 4) := worth_up h law (p + 2)
  have q3 := pow_three p
  have q4 := pow_four p
  have pick : ∀ T : Conf, T.rows = p + 5 → F ((p + 7) :: T.set) → T.val a = P (p + 7) →
      T = outer p ∨ T = inner p := by
    intro T r f w
    have flat : ∀ {x : Conf}, x.rows ≤ p + 3 → F x.set → x.set = [] ∨ ∃ t, 1 ≤ t ∧ t ≤ x.rows ∧
        x.set = [t] := fun r f => flat_set h K.alone r f
    cases T with
    | nil => simp [Conf.rows] at r
    | one => simp [Conf.rows] at r
    | park x =>
      have rx : x.rows = p + 3 := by simp [Conf.rows] at r; omega
      have f : F ((p + 7) :: (p + 5) :: x.set) := by simpa [Conf.set, rx] using f
      have w : a (p + 5) + x.val a = P (p + 7) := by simpa [Conf.val, rx] using w
      have s := Conf.val_of_set a x
      rcases flat (by omega) (h.tail (h.tail f)) with e | ⟨t, t1, t2, e⟩
      · rw [e] at s; simp at s; omega
      · by_cases z : t = 1
        · subst z
          exact .inl (conf_ext (by rw [outer_rows]; exact r) (by
            rw [outer_set]; simp [Conf.set, rx, e]))
        · exact (K.top t (by omega) (by omega) (by rw [e] at f; exact f)).elim
    | skip y =>
      cases y with
      | nil => simp [Conf.rows] at r
      | one => simp [Conf.rows] at r
      | park z =>
        have rz : z.rows = p + 2 := by simp [Conf.rows] at r; omega
        have f : F ((p + 7) :: (p + 4) :: z.set) := by simpa [Conf.set, rz] using f
        have w : a (p + 4) + z.val a = P (p + 7) := by simpa [Conf.val, rz] using w
        have s := Conf.val_of_set a z
        rcases flat (by omega) (h.tail (h.tail f)) with e | ⟨t, t1, t2, e⟩
        · rw [e] at s; simp at s; omega
        · by_cases z1 : t = 1
          · subst z1; rw [e] at s; simp at s; omega
          · by_cases z2 : t = 2
            · subst z2
              exact .inr (conf_ext (by rw [inner_rows]; exact r) (by
                rw [inner_set]; simp [Conf.set, rz, e]))
            · exact (K.next t (by omega) (by omega) (by rw [e] at f; exact f)).elim
      | skip z =>
        have rz : z.rows = p + 3 := by simp [Conf.rows] at r; omega
        have b := half h law (T := z) (h.tail f)
        have w : z.val a = P (p + 7) := w
        rw [rz] at b
        omega
  obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 5)
  refine ⟨?_, pick⟩
  have vT : T.val a = P (p + 7) := vT
  rcases pick T rT fT vT with e | e
  · rw [e, outer_val law] at vT; omega
  · rw [e, inner_val] at vT; omega

end

/-! ### How long two such scripts can agree -/

/-- The first click of a higher row splits a word in only one way. -/
theorem first_high : ∀ {u v : List Click} {i i' : Click} {r r' : List Click} {m : Nat},
    Below m u → Below m v → m < i.1 → m < i'.1 → u ++ i :: r = v ++ i' :: r' →
    u = v ∧ i = i' ∧ r = r'
  | [], [], _, _, _, _, _, _, _, _, _, e => by simp at e; exact ⟨rfl, e⟩
  | [], c :: v, i, i', r, r', m, _, bv, hi, _, e => by
      simp at e
      have := bv c (by simp)
      rw [← e.1] at this
      omega
  | c :: u, [], i, i', r, r', m, bu, _, _, hi, e => by
      simp at e
      have := bu c (by simp)
      rw [e.1] at this
      omega
  | c :: u, c' :: v, i, i', r, r', m, bu, bv, hi, hi', e => by
      simp at e
      obtain ⟨e1, e2, e3⟩ := first_high (u := u) (v := v) (fun i k => bu i (by simp [k]))
        (fun i k => bv i (by simp [k])) hi hi' e.2
      exact ⟨by rw [e.1, e1], e2, e3⟩

/-- A word on rows up to `m`, then one or two clicks to the right on row `m + 1`. -/
def Head (m : Nat) (q : List Click) : Prop :=
  ∃ w, Below m w ∧ (q = w ++ [(m + 1, true)] ∨ q = w ++ [(m + 1, true), (m + 1, true)])

/-- What follows such a word starts below, so the word can be recovered. -/
theorem head_same {m : Nat} {q q' : List Click} {i i' : Click} {r r' : List Click} (A : Head m q)
    (A' : Head m q') (hi : i.1 ≤ m) (hi' : i'.1 ≤ m) (e : q ++ i :: r = q' ++ i' :: r') :
    q = q' ∧ i :: r = i' :: r' := by
  obtain ⟨w, b, rfl | rfl⟩ := A <;> obtain ⟨w', b', rfl | rfl⟩ := A'
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    obtain ⟨e1, _, e3⟩ := first_high b b' (by simp) (by simp) e
    exact ⟨by rw [e1], e3⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    obtain ⟨_, _, e3⟩ := first_high b b' (by simp) (by simp) e
    simp only [List.cons.injEq] at e3
    rw [e3.1] at hi; simp at hi; omega
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    obtain ⟨_, _, e3⟩ := first_high b b' (by simp) (by simp) e
    simp only [List.cons.injEq] at e3
    rw [← e3.1] at hi'; simp at hi'; omega
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    obtain ⟨e1, _, e3⟩ := first_high b b' (by simp) (by simp) e
    simp only [List.cons.injEq, true_and] at e3
    exact ⟨by rw [e1], by simpa using e3⟩

/-- The same when the next click is hidden behind a lower word. -/
theorem head_word {m : Nat} {q q' u u' : List Click} {i i' : Click} {r r' : List Click}
    (A : Head m q) (A' : Head m q') (bu : Below m u) (bu' : Below m u') (hi : i.1 ≤ m)
    (hi' : i'.1 ≤ m) (e : q ++ (u ++ i :: r) = q' ++ (u' ++ i' :: r')) :
    u ++ i :: r = u' ++ i' :: r' := by
  have start : ∀ {u r : List Click} {i : Click}, Below m u → i.1 ≤ m → ∃ c s, c.1 ≤ m ∧
      u ++ i :: r = c :: s := by
    intro u r i b hi
    cases u with
    | nil => exact ⟨i, r, hi, rfl⟩
    | cons c u => exact ⟨c, _, b c (by simp), rfl⟩
  obtain ⟨c, s, hc, e1⟩ := start (r := r) bu hi
  obtain ⟨c', s', hc', e2⟩ := start (r := r') bu' hi'
  rw [e1, e2] at e ⊢
  exact (head_same A A' hc hc' e).2

/-- Every shortest transfer crosses or releases the last row and then continues below. -/
theorem Up.head (h : Rule F) (law : Law F unit D a P) {S B : Conf} {j : Nat} {z : List Click}
    (rS : S.rows = j + 2) (Z : Up F D a S B z) : ∃ (Q : Conf) (q v : List Click),
      Q.rows = j ∧ Head (j + 1) q ∧ Down F D a Q B v ∧ z = q ++ v := by
  cases S with
  | nil => simp [Conf.rows] at rS
  | one => simp [Conf.rows] at rS
  | skip x =>
    have rx : x.rows = j + 1 := by simpa [Conf.rows] using rS
    obtain ⟨T, w, v, rT, _, _, W, V, rfl⟩ := Z.skip_cases h law rx
    have b := W.below
    rw [rx] at b
    exact ⟨T, w ++ [(j + 2, true), (j + 2, true)], v, rT, ⟨w, b, .inr rfl⟩, V, by simp⟩
  | park x =>
    have rx : x.rows = j := by simpa [Conf.rows] using rS
    obtain ⟨T, w, v, rT, _, _, _, W, V, rfl⟩ := Z.park_cases h law
    have b := W.within
    simp [rx] at b
    exact ⟨T, w ++ [(j + 2, true)], v, by omega, ⟨w, b, .inl rfl⟩, V, by simp [rx]⟩

section
variable {p : Nat} (h : Rule F) (law : Law F unit D a P) (K : Crit F p)
include h law K

/-- Only the row two below may be parked at the crossing of row `p + 5`. -/
theorem crit_deep {T : Conf} (r : T.rows = p + 3) (f : F ((p + 5) :: T.set))
    (v : T.val a = P (p + 5)) : T = deep p := by
  have top := crit_five h law K
  have q3 : 1 ≤ a (p + 3) := worth_pos h law (p + 2)
  have w := Conf.val_of_set a T
  rcases flat_set h K.alone (T := T) (by omega) (h.tail f) with s | ⟨t, t1, t2, s⟩
  · rw [s] at w; simp at w; omega
  · rw [s] at w
    simp at w
    have t3 : t = p + 3 := by
      by_cases lt : t < p + 3
      · have up : ∀ i, 1 ≤ i → a i + 2 ≤ a (i + 1) := fun i l => by
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          exact worth_up h law m
        have mono : ∀ d, a t + 2 * d ≤ a (t + d) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have := up (t + d) (by omega)
            have e : a (t + (d + 1)) = a (t + d + 1) := rfl
            rw [e]
            omega
        have := mono (p + 3 - t)
        rw [show t + (p + 3 - t) = p + 3 by omega] at this
        omega
      · omega
    exact conf_ext (by rw [r, deep_rows]) (by rw [s, deep_set, t3])

omit law in
theorem crit_none {T : Conf} {j : Nat} (le : j ≤ p + 1) (r : T.rows = j)
    (f : F ((j + 2) :: T.set)) : T = .home j := by
  have s : T.set = [] := by
    match e : T.set with
    | [] => rfl
    | i :: s =>
      have b := Conf.set_bound T i (by rw [e]; simp)
      exact (K.alone i (j + 2) b.1 (by omega) (by omega) (h.sub (by simp) (e ▸ f))).elim
  exact conf_ext (by rw [r, Conf.home_rows]) (by rw [s, Conf.home_set])

/-- The last stretch to the first parked set. -/
theorem crit_way {Q : Conf} {v : List Click} (V : Down F D a Q (solo (p + 2)) v) :
    ∃ u μ : List Click, Below (p + 2) u ∧ v = u ++ (p + 3, false) :: (p + 3, false) :: μ ∧
      (μ.length : Int) + 3 = 2 ^ (p + 3) := by
  have U : Up F D a (.skip (solo (p + 1))) Q (back v) := V.undo
  obtain ⟨T, w, z, rT, fT, _, W, Z, e⟩ := U.skip_cases h law (solo_rows (p + 1))
  have eT := crit_none h K (Nat.le_refl _) rT fT
  subst eT
  have rQ : Q.rows = p + 2 := by have := V.rows; rw [solo_rows] at this; omega
  have b := Z.undo.below
  rw [rQ] at b
  refine ⟨back z, back w, b, ?_, ?_⟩
  · have := congrArg back e
    simpa [back_append, back_cons, turn] using this
  · have l := W.2
    have n := flat_numbers h law (crit_short h law K (p + 3) (by omega))
    rw [solo_rows, solo_val law, Conf.home_val] at l
    have l : (w.length : Int) = D (p + 2) - 1 - 0 := l
    rw [back_length]
    omega

/-- The last stretch to the second one. -/
theorem crit_path {Q : Conf} {v : List Click} (V : Down F D a Q (deep p) v) :
    ∃ u : List Click, Below (p + 2) u ∧ v = u ++ [(p + 3, false)] := by
  have U : Up F D a (.park (.home (p + 1))) Q (back v) := V.undo
  obtain ⟨T, w, z, rT, fT, l, _, _, Z, e⟩ := U.park_cases h law
  rw [Conf.home_rows] at rT fT e
  have eT := crit_none h K (Nat.le_refl _) rT fT
  subst eT
  have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  have rQ : Q.rows = p + 2 := by have := V.rows; rw [deep_rows] at this; omega
  have b := Z.undo.below
  rw [rQ] at b
  refine ⟨back z, b, ?_⟩
  have := congrArg back e
  simpa [back_append, back_cons, turn] using this

end

theorem wait_solo {x T : Conf} {w : List Click} (h : Wait F a x w T) (e : x.set = [1]) :
    T.set = [1] := by
  cases h with
  | stay => exact e
  | add d => simp [skips_set, Conf.set] at e
  | deep d W _ => simp [skips_set, Conf.set] at e

theorem long_start {c r x y : List Click} (e : c ++ r = x ++ y) (l : r.length ≤ y.length) :
    ∃ t, c = x ++ t := by
  rcases List.append_eq_append_iff.1 e with ⟨t, rfl, rfl⟩ | ⟨t, rfl, _⟩
  · have : t = [] := List.eq_nil_of_length_eq_zero (by simp at l; omega)
    subst this
    exact ⟨[], by simp⟩
  · exact ⟨t, rfl⟩

section
variable {p : Nat} (h : Rule F) (law : Law F unit D a P) (K : Crit F p)
include h law K

/-- **Scripts to the two tied sets part early.** At least `2 ^ (p + 3) - 1` clicks remain. -/
theorem apart {u v c r r' : List Click} (U : Up F D a (.home (p + 6)) (outer p) u)
    (V : Up F D a (.home (p + 6)) (inner p) v) (eu : u = c ++ r) (ev : v = c ++ r') :
    (2 : Int) ^ (p + 3) ≤ r.length + 1 := by
  -- the script to the first set
  obtain ⟨T, w, z, rT, _, _, W, Z, e1⟩ := Up.skip_cases h law (Conf.home_rows (p + 5)) U
  have Z' : Up F D a (.park (solo (p + 2))) T (back z) := Z.undo
  obtain ⟨T2, w2, v2, rT2, _, l2, sh, _, V2, e2⟩ := Z'.park_cases h law
  have s2 := wait_solo sh (solo_set _)
  obtain rfl : T2 = solo (p + 2) := conf_ext rT2 (by rw [s2, solo_set])
  have : w2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  have ez : z = back v2 ++ [(p + 5, false)] := by
    have := congrArg back e2
    rw [solo_rows] at this
    simpa [back_append, back_cons, turn] using this
  obtain ⟨Q, q, v3, _, hq, DQ, e3⟩ := Up.head h law (S := T) (j := p + 2) rT V2.undo
  obtain ⟨u1, μ, b1, e4, lμ⟩ := crit_way h law K DQ
  -- the script to the second set
  obtain ⟨T', w', z', rT', _, _, W', Y, f1⟩ := Up.skip_cases h law (Conf.home_rows (p + 5)) V
  have Y' : Up F D a (.skip (.park (two p))) T' (back z') := Y.undo
  obtain ⟨T3, w3, v3', rT3, fT3, vT3, _, V3, f2⟩ := Y'.skip_cases h law (j := p + 3)
    (by simp [Conf.rows])
  obtain rfl := crit_deep h law K rT3 fT3 vT3
  have fz : z' = back v3' ++ (p + 5, false) :: (p + 5, false) :: back w3 := by
    have := congrArg back f2
    simpa [back_append, back_cons, turn] using this
  obtain ⟨Q', q', v4, _, hq', DQ', f3⟩ := Up.head h law (S := T') (j := p + 2) rT' V3.undo
  obtain ⟨u2, b2, f4⟩ := crit_path h law K DQ'
  -- a longer common start would make the second script repeat row `p + 3`
  by_cases far : (2 : Int) ^ (p + 3) ≤ r.length + 1
  · exact far
  exfalso
  have e : c ++ r = (w ++ (p + 6, true) :: (p + 6, true) :: (q ++ (u1 ++
      [(p + 3, false), (p + 3, false)]))) ++ (μ ++ [(p + 5, false)]) := by
    rw [← eu, e1, ez, e3, e4]; simp
  obtain ⟨t, rfl⟩ := long_start e (by simp; omega)
  have f : w ++ (p + 6, true) :: ((p + 6, true) :: (q ++ (u1 ++ (p + 3, false) ::
      ((p + 3, false) :: (t ++ r'))))) = w' ++ (p + 6, true) :: ((p + 6, true) :: (q' ++ (u2 ++
      (p + 3, false) :: ((p + 5, false) :: (p + 5, false) :: back w3)))) := by
    have : v = w' ++ (p + 6, true) :: ((p + 6, true) :: (q' ++ (u2 ++
      (p + 3, false) :: ((p + 5, false) :: (p + 5, false) :: back w3)))) := by
      rw [f1, fz, f3, f4]; simp
    rw [← this, ev]; simp
  have b := W.below
  have b' := W'.below
  rw [Conf.home_rows] at b b'
  obtain ⟨_, _, g⟩ := first_high b b' (by simp) (by simp) f
  simp only [List.cons.injEq, true_and] at g
  have g := head_word hq hq' (fun i k => Nat.le_succ_of_le (b1 i k))
    (fun i k => Nat.le_succ_of_le (b2 i k)) (by simp) (by simp) g
  obtain ⟨_, _, g⟩ := first_high b1 b2 (by simp) (by simp) g
  simp at g

theorem crit_same {u v : List Click} (U : Up F D a (.home (p + 6)) (outer p) u)
    (V : Up F D a (.home (p + 6)) (inner p) v) : u.length = v.length := by
  have l1 := U.2
  have l2 := V.2
  have n := flat_numbers h law (crit_short h law K (p + 3) (by omega))
  have g := crit_gap h law K
  rw [outer_val law] at l1
  rw [inner_val] at l2
  omega

theorem crit_side {u v s R R' x x' : List Click} (U : Up F D a (.home (p + 6)) (outer p) u)
    (V : Up F D a (.home (p + 6)) (inner p) v) (e : u ++ R = s ++ x) (e' : v ++ R' = s ++ x') :
    (s.length : Int) + 2 ^ (p + 3) ≤ u.length + 1 := by
  have l := crit_same h law K U V
  have ne : u ≠ v := fun z => by
    have := apart h law K (c := u) (r := []) (r' := []) U V (by simp) (by simp [z])
    have := pow_three p
    have := two_pow_pos p
    simp at *
    omega
  rcases List.append_eq_append_iff.1 e with ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
  · rcases List.append_eq_append_iff.1 e' with ⟨t', f, _⟩ | ⟨t', f, _⟩
    · exact absurd (List.append_inj_left f l) ne
    · have : t = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length f
        simp at this; omega)
      have : t' = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length f
        simp at this; omega)
      simp_all
  · rcases List.append_eq_append_iff.1 e' with ⟨t', f, _⟩ | ⟨t', f, _⟩
    · have : t = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length f
        simp at this l; omega)
      have : t' = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length f
        simp at this l; omega)
      simp_all
    · have := apart h law K U V rfl f
      simp; omega

/-- One edit between scripts with different sets at the last crossing covers both stretches. -/
theorem crit_near {u u' v v' : List Click} {i : Click} {k : Nat}
    (U : Up F D a (.home (p + 6)) (outer p) u) (U' : Up F D a (.home (p + 6)) (outer p) u')
    (V : Up F D a (.home (p + 6)) (inner p) v) (V' : Up F D a (.home (p + 6)) (inner p) v')
    (n : Near k (u ++ i :: i :: back u') (v ++ i :: i :: back v')) : 2 ^ (p + 4) ≤ k := by
  obtain ⟨s, x, y, t, e, e', _, l⟩ := n
  have h1 := crit_side h law K (s := s) (x := x ++ t) (x' := y ++ t) U V (by simpa using e)
    (by simpa using e')
  have h2 := crit_side h law K (s := back t) (R := turn i :: turn i :: back u)
    (R' := turn i :: turn i :: back v) (x := back x ++ back s) (x' := back y ++ back s) U' V'
    (by have := congrArg back e; simpa [back_append, back_cons] using this)
    (by have := congrArg back e'; simpa [back_append, back_cons] using this)
  have same : u.length = u'.length := by have := U.2; have := U'.2; omega
  have t := congrArg List.length e
  simp at t h2
  have c := cast_pow (p + 4)
  have q3 := pow_three p
  have q4 := pow_four p
  omega

end

/-- Scripts that park `T` while the last row of `p + 7` passes the center. -/
def Via (F : List Nat → Prop) (D a : Nat → Int) (p : Nat) (T : Conf) (w : List Click) : Prop :=
  ∃ y z, Up F D a (.home (p + 6)) T y ∧ Up F D a (.home (p + 6)) T z ∧
    w = y ++ (p + 7, true) :: (p + 7, true) :: back z

section
variable {p : Nat} (h : Rule F) (law : Law F unit D a P) (K : Crit F p)
include h law K

theorem via_split {w : List Click} (W : Shortest F (p + 7) w) :
    Via F D a p (outer p) w ∨ Via F D a p (inner p) w := by
  obtain ⟨T, y, z, rT, fT, vT, Y, Z, rfl⟩ :=
    Up.skip_cases h law (Conf.home_rows (p + 6)) ((shortest_iff h law (p + 6) _).1 W)
  rcases (crit_last h law K).2 T rT fT vT with rfl | rfl
  · exact .inl ⟨y, back z, Y, Z.undo, by simp⟩
  · exact .inr ⟨y, back z, Y, Z.undo, by simp⟩

theorem crit_link {k : Nat} {u v : List Click} (L : Link k (Shortest F (p + 7)) u v)
    (U : Via F D a p (outer p) u) (V : Via F D a p (inner p) v) : 2 ^ (p + 4) ≤ k := by
  have step : ∀ {u v : List Click}, Via F D a p (outer p) u → Via F D a p (inner p) v →
      Near k u v → 2 ^ (p + 4) ≤ k := by
    rintro _ _ ⟨y, z, Y, Z, rfl⟩ ⟨y', z', Y', Z', rfl⟩ n
    exact crit_near h law K Y Z Y' Z' n
  induction L with
  | @refl u _ => exact step U V ⟨u, [], [], [], by simp, by simp, rfl, Nat.zero_le _⟩
  | step _ n L ih =>
    rcases via_split h law K L.first with M | M
    · exact ih M V
    · exact step U M n

/-- Both parked sets occur in shortest scripts. -/
theorem crit_two : ∃ u v, Shortest F (p + 7) u ∧ Shortest F (p + 7) v ∧
    Via F D a p (outer p) u ∧ Via F D a p (inner p) v := by
  have top := (crit_last h law K).1
  have n := flat_numbers h law (crit_short h law K (p + 3) (by omega))
  have g := crit_gap h law K
  have f0 : F (Conf.home (p + 6)).set := by simpa [Conf.home_set] using h.nil
  have f1 : F ((p + 5 + 2) :: (outer p).set) := by rw [outer_set]; exact K.first
  have f2 : F ((p + 5 + 2) :: (inner p).set) := by rw [inner_set]; exact K.second
  have v1 : (outer p).val a = P (p + 5 + 2) := by rw [outer_val law]; exact top.symm
  have v2 : (inner p).val a = P (p + 5 + 2) := by
    have t : P (p + 5 + 2) = a (p + 5) + 1 := top
    rw [inner_val]; omega
  obtain ⟨u, U⟩ := up_exists h law (A := .home (p + 6)) (B := outer p)
    (by rw [Conf.home_rows, outer_rows]) f0 (h.tail f1)
  obtain ⟨v, V⟩ := up_exists h law (A := .home (p + 6)) (B := inner p)
    (by rw [Conf.home_rows, inner_rows]) f0 (h.tail f2)
  have U' := Up.cross law (x := .home (p + 6)) (outer_rows p) f1 v1 U U.undo
  have V' := Up.cross law (x := .home (p + 6)) (inner_rows p) f2 v2 V V.undo
  exact ⟨_, _, (shortest_iff h law (p + 6) _).2 U', (shortest_iff h law (p + 6) _).2 V',
    ⟨u, u, U, U, rfl⟩, ⟨v, v, V, V, rfl⟩⟩

end

/-! ### Every other rule needs less -/

theorem tie_once_sharp (h : Rule F) (law : Law F unit D a P) {x y : Conf} {j : Nat}
    (j1 : 1 ≤ j) (rx : x.rows = j + 1) (ry : y.rows = x.rows + 1)
    (fx : F ((x.rows + 2) :: x.set)) (fy : F y.set) (e : a (x.rows + 2) + x.val a = y.val a) :
    Fork F D a (.skip y) (.park x) (2 ^ x.rows - 2) ∨ ∃ W : Conf, W.rows = x.rows ∧
      F ((x.rows + 2) :: W.set) ∧ W.val a = P (x.rows + 2) ∧ Tight D a P j x W := by
  have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
  have q : D (x.rows + 2) = 2 * (1 + D (x.rows + 1) - P (x.rows + 2)) := price law (x.rows + 1)
  have le : x.val a ≤ P (x.rows + 2) := law.le x fx
  have b := half h law fy
  rw [ry] at b
  have pos : 1 ≤ a (x.rows + 2) := worth_pos h law (x.rows + 1)
  have less : x.val a < P (x.rows + 2) := by omega
  obtain ⟨T, rT, fT, vT⟩ := law.eq x.rows
  rcases small_sharp h law (U := x) (W := T) rx (by omega) (h.tail fx) (h.tail fT) (by omega)
      (fun z => crowded h law (X := y) (by omega) fy (by
        have e' : a (x.rows + 2) = a (j + 3) := by rw [rx]
        omega)) with S | S
  · left
    have p1 : (2 : Int) ^ (j + 1) = 2 ^ j * 2 := Int.pow_succ 2 j
    have p0 := two_pow_pos j
    have big : (4 : Int) ≤ 2 ^ (j + 1) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := two_pow_pos i
      have : (2 : Int) ^ (i + 1) = 2 ^ i * 2 := Int.pow_succ 2 i
      omega
    have K := S.rise h law (by omega) (by omega) (h.tail fT)
    exact (K.enter h law rT ry fT vT fy fx).le (by rw [rx]; omega)
  · exact .inr ⟨T, rT, fT, vT, S.1⟩

/-- The pair of parked sets that may need the whole bound on `p + 5` rows. -/
def Pair (F : List Nat → Prop) (D a P : Nat → Int) (p : Nat) (T T' : Conf) : Prop :=
  ∃ x y W : Conf, T = .park x ∧ T' = .skip y ∧ W.rows = p + 3 ∧ F ((p + 5) :: W.set) ∧
    W.val a = P (p + 5) ∧ Tight D a P (p + 2) x W

theorem tie_sharp (h : Rule F) (law : Law F unit D a P) {p : Nat} {T T' : Conf}
    (rT : T.rows = p + 5) (rT' : T'.rows = p + 5) (fT : F T.set) (fT' : F T'.set)
    (v : T.val a = T'.val a) (ne : T ≠ T') :
    (∃ R : Int, 0 ≤ R ∧ R + 2 ≤ 2 ^ (p + 3) ∧ Fork F D a T T' R) ∨
      Pair F D a P p T T' ∨ Pair F D a P p T' T := by
  have q0 := two_pow_pos p
  have q3 := pow_three p
  have q4 := pow_four p
  cases T with
  | nil => simp [Conf.rows] at rT
  | one => simp [Conf.rows] at rT
  | skip x =>
    have rx : x.rows = p + 4 := by simpa [Conf.rows] using rT
    cases T' with
    | nil => simp [Conf.rows] at rT'
    | one => simp [Conf.rows] at rT'
    | skip y =>
      obtain ⟨R, pos, l, K⟩ := tie h law (p + 4) x y rx (by simpa [Conf.rows] using rT') fT fT' v
        (fun e => ne (by rw [e]))
      exact .inl ⟨R, pos, by omega, K.skip h law rx⟩
    | park y =>
      have ry : y.rows = p + 3 := by simpa [Conf.rows] using rT'
      rcases tie_once_sharp h law (x := y) (y := x) (j := p + 2) (by omega) ry (by omega) fT' fT v.symm with
        K | ⟨W, rW, fW, vW, S⟩
      · rw [ry] at K
        exact .inl ⟨_, by omega, by omega, K⟩
      · rw [ry] at rW fW vW
        exact .inr (.inr ⟨y, x, W, rfl, rfl, rW, fW, vW, S⟩)
  | park x =>
    have rx : x.rows = p + 3 := by simpa [Conf.rows] using rT
    cases T' with
    | nil => simp [Conf.rows] at rT'
    | one => simp [Conf.rows] at rT'
    | skip y =>
      have ry : y.rows = p + 4 := by simpa [Conf.rows] using rT'
      rcases tie_once_sharp h law (x := x) (y := y) (j := p + 2) (by omega) rx (by omega) fT fT' v with
        K | ⟨W, rW, fW, vW, S⟩
      · rw [rx] at K
        exact .inl ⟨_, by omega, by omega, K.swap (by simp [Conf.rows]; omega) v.symm⟩
      · rw [rx] at rW fW vW
        exact .inr (.inl ⟨x, y, W, rfl, rfl, rW, fW, vW, S⟩)
    | park y =>
      have ry : y.rows = x.rows := by simp [Conf.rows] at rT'; omega
      obtain ⟨R, pos, l, K⟩ := tie h law x.rows x y rfl ry (h.tail fT) (h.tail fT')
        (by simp only [Conf.val, ry] at v; omega) (fun e => ne (by rw [e]))
      rw [rx] at l
      exact .inl ⟨R + 1, by omega, by omega, (K.rise h law ry pos (h.tail fT)).park law fT fT'⟩

/-- Parked values on boards where nothing has been saved. -/
theorem flat_val (h : Rule F) (law : Law F unit D a P) : ∀ S : Conf, short D S.rows = 0 →
    F S.set → (S.set = [] ∧ S.val a = 0) ∨ (S.set = [1] ∧ S.val a = 1) ∨
      (S.set = [2] ∧ S.val a = 3) ∨ 7 ≤ S.val a
  | .nil, _, _ => .inl ⟨rfl, rfl⟩
  | .one, _, _ => .inr (.inl ⟨rfl, worth_one law⟩)
  | .skip x, e, f => flat_val h law x (short_below h law e (Nat.le_succ _)) f
  | .park x, e, f => by
      have e : short D (x.rows + 1 + 1) = 0 := e
      have s := short_step law (x.rows + 1)
      have n := short_nonneg h law (x.rows + 1)
      have n' := peak_nonneg h law (x.rows + 1)
      have le : x.val a ≤ P (x.rows + 1 + 1) := law.le x f
      have vx := val_nonneg h law x
      have e1 := short_below h law e (m := x.rows + 1) (by omega)
      have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
      have val : (Conf.park x).val a = a (x.rows + 2) + x.val a := rfl
      have z : x.val a = 0 := by omega
      rcases flat_val h law x (short_below h law e (by omega)) (h.tail f) with
        ⟨k, _⟩ | ⟨_, k⟩ | ⟨_, k⟩ | k
      · unfold short at e e1
        have e : 2 ^ (x.rows + 1 + 1 + 1) - 2 - D (x.rows + 2) = 0 := e
        match r : x.rows with
        | 0 =>
          rw [r] at e e1 g
          have set : (Conf.park x).set = [2] := by simp [Conf.set, k, r]
          have val : (Conf.park x).val a = a 2 + x.val a := by rw [val, r]
          have g : a 2 = D (0 + 2) - D (0 + 1) - 1 := g
          exact .inr (.inr (.inl ⟨set, by omega⟩))
        | i + 1 =>
          rw [r] at e e1 g val
          have q0 := two_pow_pos i
          exact .inr (.inr (.inr (by omega)))
      all_goals omega

theorem worth_ge (h : Rule F) (law : Law F unit D a P) : ∀ m : Nat, 2 * (m : Int) + 1 ≤ a (m + 1)
  | 0 => by rw [worth_one law]; simp
  | m + 1 => by
      have := worth_ge h law m
      have := worth_up h law m
      have e : a (m + 1 + 1) = a (m + 2) := rfl
      rw [e]
      omega

theorem lone_val {m i : Nat} (l : 1 ≤ i) (r : i ≤ m) : (lone m i).val a = a i := by
  rw [Conf.val_of_set, lone_set m i l r]
  simp

/-- **Only the criterion produces such a pair.** -/
theorem crit_of_pair (h : Rule F) (law : Law F unit D a P) {p : Nat} {T T' : Conf}
    (K : Pair F D a P p T T') (rT : T.rows = p + 5) (rT' : T'.rows = p + 5)
    (fT : F ((p + 7) :: T.set)) (fT' : F ((p + 7) :: T'.set)) (vT : T.val a = P (p + 7))
    (vT' : T'.val a = P (p + 7)) : Crit F p := by
  obtain ⟨x, y, W, rfl, rfl, rW, fW, vW, one, e2, top3, W', rfl, zW⟩ := K
  have rx : x.rows = p + 3 := by simpa [Conf.rows] using rT
  have ry : y.rows = p + 4 := by simpa [Conf.rows] using rT'
  have rW' : W'.rows = p + 1 := by simpa [Conf.rows] using rW
  have q3 := pow_three p
  have q4 := pow_four p
  have top3 : P (p + 3) ≤ 1 := top3
  have pn : 0 ≤ P (p + 3) := peak_nonneg h law (p + 2)
  have s3 : short D (p + 3) = 2 * short D (p + 2) + 2 * P (p + 3) := short_step law (p + 2)
  have d3 : short D (p + 3) = 2 ^ (p + 4) - 2 - D (p + 3) := rfl
  have d2 : short D (p + 2) = 2 ^ (p + 3) - 2 - D (p + 2) := rfl
  have g3 : a (p + 3) = D (p + 3) - D (p + 2) - 1 := worth law (p + 2)
  have g4 : a (p + 4) = D (p + 4) - D (p + 3) - 1 := worth law (p + 3)
  have g5 : a (p + 5) = D (p + 5) - D (p + 4) - 1 := worth law (p + 4)
  have r5 : D (p + 5) = 2 * (1 + D (p + 4) - P (p + 5)) := price law (p + 4)
  have up : a (p + 3) + 2 ≤ a (p + 4) := worth_up h law (p + 2)
  have vW : a (p + 3) + W'.val a = P (p + 5) := by
    have : (Conf.park W').val a = a (W'.rows + 2) + W'.val a := rfl
    rw [← vW, this, rW']
  have vT : a (p + 5) + x.val a = P (p + 7) := by
    have : (Conf.park x).val a = a (x.rows + 2) + x.val a := rfl
    rw [← vT, this, rx]
  have vT' : y.val a = P (p + 7) := vT'
  have fx : F ((p + 7) :: (p + 5) :: x.set) := by simpa [Conf.set, rx] using fT
  have fy : F ((p + 7) :: y.set) := fT'
  have fW : F ((p + 5) :: (p + 3) :: W'.set) := by simpa [Conf.set, rW'] using fW
  have second : P (p + 3) = 0 ∧ F [p + 7, p + 4, 2] := by
    cases y with
    | nil => simp [Conf.rows] at ry
    | one => simp [Conf.rows] at ry
    | park z =>
      have rz : z.rows = p + 2 := by simpa [Conf.rows] using ry
      have val : a (p + 4) + z.val a = P (p + 7) := by
        have : (Conf.park z).val a = a (z.rows + 2) + z.val a := rfl
        rw [← vT', this, rz]
      have fz : F ((p + 7) :: (p + 4) :: z.set) := by simpa [Conf.set, rz] using fy
      rcases flat_val h law z (by rw [rz]; exact e2) (h.tail (h.tail fz)) with
        ⟨_, k⟩ | ⟨_, k⟩ | ⟨s, k⟩ | k
      · omega
      · omega
      · exact ⟨by omega, s ▸ fz⟩
      · omega
    | skip z =>
      have rz : z.rows = p + 3 := by simpa [Conf.rows] using ry
      have b := half h law (T := z) (h.tail fy)
      rw [rz] at b
      have val : z.val a = P (p + 7) := vT'
      omega
  have e3 : short D (p + 3) = 0 := by omega
  have first : F [p + 7, p + 5, 1] := by
    rcases flat_val h law x (by rw [rx]; exact e3) (h.tail (h.tail fx)) with
      ⟨_, k⟩ | ⟨s, _⟩ | ⟨_, k⟩ | k
    · omega
    · exact s ▸ fx
    · omega
    · omega
  refine ⟨fun i j i1 ij jp f => ?_, h.sub (by simp) fW, first, second.2, fun t t2 tp f => ?_,
    fun t t3 tp f => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have le := law.le (lone m i) (by rw [lone_rows, lone_set m i i1 (by omega)]; exact f)
    rw [lone_rows, lone_val i1 (by omega)] at le
    have e := short_below h law e3 (m := m + 2) (by omega)
    have s : short D (m + 2) = 2 * short D (m + 1) + 2 * P (m + 2) := short_step law (m + 1)
    have := short_nonneg h law (m + 1)
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have := worth_pos h law i
    omega
  · have le := law.le (.park (lone (p + 3) t)) (by
      simpa [Conf.rows, Conf.set, lone_rows, lone_set (p + 3) t (by omega) tp] using f)
    have v : (Conf.park (lone (p + 3) t)).val a = a (p + 5) + a t := by
      show a ((lone (p + 3) t).rows + 2) + _ = _
      rw [lone_rows, lone_val (by omega) tp]
    have r : (Conf.park (lone (p + 3) t)).rows + 2 = p + 7 := by simp [Conf.rows, lone_rows]
    rw [v, r] at le
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have := worth_ge h law i
    omega
  · have le := law.le (.skip (.park (lone (p + 2) t))) (by
      simpa [Conf.rows, Conf.set, lone_rows, lone_set (p + 2) t (by omega) tp] using f)
    have v : (Conf.skip (.park (lone (p + 2) t))).val a = a (p + 4) + a t := by
      show a ((lone (p + 2) t).rows + 2) + _ = _
      rw [lone_rows, lone_val (by omega) tp]
    have r : (Conf.skip (.park (lone (p + 2) t))).rows + 2 = p + 7 := by
      simp [Conf.rows, lone_rows]
    rw [v, r] at le
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have := worth_ge h law i
    omega

/-- **Without the three conditions shorter edits suffice.** -/
theorem narrow (h : Rule F) {p : Nat} (no : ¬ Crit F p) {u v : List Click}
    (U : Shortest F (p + 7) u) (V : Shortest F (p + 7) v) :
    Link (2 ^ (p + 4) - 2) (Shortest F (p + 7)) u v := by
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  have f0 : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  have c3 := cast_pow (p + 3)
  have c4 := cast_pow (p + 4)
  have q0 := two_pow_pos p
  have q3 := pow_three p
  have q4 := pow_four p
  have U := (shortest_iff h law (p + 6) u).1 U
  have V := (shortest_iff h law (p + 6) v).1 V
  refine link_shortest h law ?_
  have rx : (Conf.home (p + 6)).rows = p + 5 + 1 := Conf.home_rows _
  have wide : room (p + 5 + 1) ≤ 2 ^ (p + 4) - 2 := by
    unfold room
    have e : p + 5 + 1 - 3 = p + 3 := by omega
    rw [e]
    omega
  obtain ⟨T, w, z, rT, fT, vT, W, Z, rfl⟩ := Up.skip_cases h law rx U
  obtain ⟨T', w', z', rT', fT', vT', W', Z', rfl⟩ := Up.skip_cases h law rx V
  have same : ∀ {T : Conf} {w w' z z' : List Click}, T.rows = p + 5 → F ((p + 5 + 2) :: T.set) →
      T.val a = P (p + 5 + 2) → Up F D a (.home (p + 6)) T w → Up F D a (.home (p + 6)) T w' →
      Down F D a T (.home (p + 6)) z → Down F D a T (.home (p + 6)) z' →
      Link (2 ^ (p + 4) - 2) (Up F D a (.home (p + 7)) (.home (p + 6)))
        (w ++ (p + 5 + 2, true) :: (p + 5 + 2, true) :: z)
        (w' ++ (p + 5 + 2, true) :: (p + 5 + 2, true) :: z') := by
    intro T w w' z z' rT fT vT W W' Z Z'
    have join : ∀ q q', Up F D a (.home (p + 6)) T q → Up F D a (.home (p + 6)) T q' →
        Link (room (p + 5 + 1)) (Up F D a (.home (p + 6)) T) q q' := fun q q' Q Q' =>
      joined h law _ _ T q q' rx (f0 _) (h.tail fT) Q Q'
    exact (through law rT fT vT (join w w' W W') (Link.down _ join Z Z')).wider wide
  by_cases e : T = T'
  · subst e
    exact same rT fT vT W W' Z Z'
  have v : T.val a = T'.val a := vT.trans vT'.symm
  rcases tie_sharp h law rT rT' (h.tail fT) (h.tail fT') v e with ⟨R, pos, l, K⟩ | K | K
  · obtain ⟨q, q', y, y', Q, Q', Y, Y', n⟩ := bridge_of h law (k := 2 ^ (p + 4) - 2) rx rx
      (f0 (p + 6)) (f0 (p + 6)) rT rT' (h.tail fT) v pos K (by omega)
    have one := same rT fT vT W Q Z Y
    have two := same rT' fT' vT' Q' W' Y' Z'
    exact one.trans (.step one.last n two)
  · exact (no (crit_of_pair h law K rT rT' fT fT' vT vT')).elim
  · exact (no (crit_of_pair h law K rT' rT fT' fT vT' vT)).elim

/-- The least `w` for which edits of at most `w` clicks connect all shortest scripts. -/
def Width (F : List Nat → Prop) (n w : Nat) : Prop :=
  (∀ u v, Shortest F n u → Shortest F n v → Link w (Shortest F n) u v) ∧
    ∀ k, (∀ u v, Shortest F n u → Shortest F n v → Link k (Shortest F n) u v) → w ≤ k

/-- **Which rules reach the maximum.** On `p + 7` rows the width is `2 ^ (p + 4)` exactly under the
three conditions, and otherwise it is at most `2 ^ (p + 4) - 2`. -/
theorem width_iff (h : Rule F) (p : Nat) : Width F (p + 7) (2 ^ (p + 4)) ↔ Crit F p := by
  have pos : 2 ^ 1 ≤ 2 ^ (p + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro W
    by_cases K : Crit F p
    · exact K
    · have := W.2 _ (fun u v U V => narrow h K U V)
      omega
  · intro K
    obtain ⟨D, a, P, law⟩ := law_exists h unit
    obtain ⟨u, v, U, V, M, N⟩ := crit_two h law K
    refine ⟨fun u v U V => (widest h U V).wider ?_, fun k L => crit_link h law K (L u v U V) M N⟩
    unfold room
    rw [show p + 7 - 3 = p + 4 by omega]
    omega

/-! ### A rule with exactly two shortest scripts -/

/-- On `n = p + 7` rows, the groups `{1, n-2, n}`, `{2, n-3, n}` and `{n-4, n-2}`. -/
def Far (p : Nat) (s : List Nat) : Prop :=
  s.length ≤ 1 ∨ s.Sublist [p + 7, p + 5, 1] ∨ s.Sublist [p + 7, p + 4, 2] ∨
    s.Sublist [p + 5, p + 3]

theorem far_rule (p : Nat) : Rule (Far p) where
  single _ := .inl (Nat.le_refl _)
  sub := by
    rintro s t h (f | f | f | f)
    · exact .inl (Nat.le_trans h.length_le f)
    · exact .inr (.inl (h.trans f))
    · exact .inr (.inr (.inl (h.trans f)))
    · exact .inr (.inr (.inr (h.trans f)))

theorem far_three {p : Nat} {s : List Nat} (f : Far p s) : s.length ≤ 3 := by
  rcases f with f | f | f | f
  · omega
  · exact f.length_le
  · exact f.length_le
  · exact Nat.le_trans f.length_le (by simp)

theorem head_cases {b c : Nat} {s l : List Nat} (f : (b :: s).Sublist (c :: l)) :
    (b = c ∧ s.Sublist l) ∨ (b :: s).Sublist l := by
  rcases List.sublist_cons_iff.1 f with f | ⟨r, e, f⟩
  · exact .inr f
  · injection e with e1 e2
    subst e2
    exact .inl ⟨e1, f⟩

theorem sub_one {b : Nat} {s : List Nat} (f : s.Sublist [b]) : s = [] ∨ s = [b] := by
  rcases List.sublist_cons_iff.1 f with f | ⟨r, e, f⟩
  · exact .inl (List.sublist_nil.1 f)
  · rw [List.sublist_nil.1 f] at e; exact .inr e

theorem sub_two {b c : Nat} {s : List Nat} (f : s.Sublist [b, c]) :
    s = [] ∨ s = [c] ∨ s = [b] ∨ s = [b, c] := by
  rcases List.sublist_cons_iff.1 f with f | ⟨r, e, f⟩
  · rcases sub_one f with f | f
    · exact .inl f
    · exact .inr (.inl f)
  · rcases sub_one f with f | f <;> subst f
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))

/-- The possible companions of a centered row below row 1. -/
theorem far_cases {p j : Nat} {s : List Nat} (f : Far p ((j + 2) :: s)) : s = [] ∨
    (j = p + 5 ∧ (s = [1] ∨ s = [p + 5] ∨ s = [p + 5, 1])) ∨
    (j = p + 5 ∧ (s = [2] ∨ s = [p + 4] ∨ s = [p + 4, 2])) ∨
    (j = p + 3 ∧ (s = [1] ∨ s = [p + 3])) ∨ (j = p + 2 ∧ s = [2]) := by
  rcases f with f | f | f | f
  · exact .inl (List.eq_nil_of_length_eq_zero (by simp at f; simp [f]))
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_two f with f | f
      · exact .inl f
      · exact .inr (.inl ⟨by omega, f⟩)
    · rcases head_cases f with ⟨e, f⟩ | f
      · rcases sub_one f with f | f
        · exact .inl f
        · exact .inr (.inr (.inr (.inl ⟨by omega, .inl f⟩)))
      · rcases head_cases f with ⟨_, f⟩ | f
        · exact .inl (List.sublist_nil.1 f)
        · simp at f
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_two f with f | f
      · exact .inl f
      · exact .inr (.inr (.inl ⟨by omega, f⟩))
    · rcases head_cases f with ⟨e, f⟩ | f
      · rcases sub_one f with f | f
        · exact .inl f
        · exact .inr (.inr (.inr (.inr ⟨by omega, f⟩)))
      · rcases head_cases f with ⟨_, f⟩ | f
        · exact .inl (List.sublist_nil.1 f)
        · simp at f
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_one f with f | f
      · exact .inl f
      · exact .inr (.inr (.inr (.inl ⟨by omega, .inr f⟩)))
    · rcases head_cases f with ⟨_, f⟩ | f
      · exact .inl (List.sublist_nil.1 f)
      · simp at f

/-- This rule meets the criterion. -/
theorem far_crit (p : Nat) : Crit (Far p) p where
  alone i j i1 ij jp f := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rcases far_cases f with e | e | e | e | e <;> first | (simp at e; done) | omega
  pair := .inr (.inr (.inr (List.Sublist.refl _)))
  first := .inr (.inl (List.Sublist.refl _))
  second := .inr (.inr (.inl (List.Sublist.refl _)))
  top t t2 _ f := by
    rcases far_cases (j := p + 5) f with e | e | e | e | e <;> simp at e <;> omega
  next t t3 _ f := by
    rcases far_cases (j := p + 5) f with e | e | e | e | e <;> simp at e <;> omega

theorem far_none {p : Nat} {T : Conf} (rT : T.rows = p + 4) (f : Far p ((p + 6) :: T.set)) :
    T = .home (p + 4) := by
  have : T.set = [] := by
    rcases far_cases (j := p + 4) f with e | e | e | e | e <;> first | exact e | omega
  exact conf_ext (by rw [rT, Conf.home_rows]) (by rw [this, Conf.home_set])

/-- At most one shortest script. -/
def One (F : List Nat → Prop) (D a : Nat → Int) (A B : Conf) : Prop :=
  ∀ u u', Up F D a A B u → Up F D a A B u' → u = u'

theorem One.down {A B : Conf} (o : One F D a A B) {v v' : List Click} (V : Down F D a B A v)
    (V' : Down F D a B A v') : v = v' := by
  have := congrArg back (o _ _ V.undo V'.undo)
  simpa using this

theorem one_skip (h : Rule F) (law : Law F unit D a P) {x S B : Conf} {j : Nat}
    (rx : x.rows = j + 1) (only : ∀ T : Conf, T.rows = j → F ((j + 2) :: T.set) →
      T.val a = P (j + 2) → T = S) (K : One F D a x S) (K' : One F D a B S) :
    One F D a (.skip x) B := by
  intro u u' U U'
  obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ := U.skip_cases h law rx
  obtain ⟨T', w', v', rT', fT', vT', W', V', rfl⟩ := U'.skip_cases h law rx
  obtain rfl := only T rT fT vT
  obtain rfl := only T' rT' fT' vT'
  rw [K _ _ W W', K'.down V V']

theorem one_park (h : Rule F) (law : Law F unit D a P) {x B : Conf}
    (only : ∀ (T : Conf) (w : List Click), T.rows = x.rows → F ((x.rows + 2) :: T.set) →
      x.val a < T.val a → ¬ Wait F a x w T) (K : One F D a B x) : One F D a (.park x) B := by
  have still : ∀ u, Up F D a (.park x) B u → ∃ v, Down F D a x B v ∧
      u = (x.rows + 2, true) :: v := by
    intro u U
    obtain ⟨T, w, v, rT, fT, l, sh, _, V, rfl⟩ := U.park_cases h law
    by_cases lt : x.val a < T.val a
    · exact (only T w rT fT lt sh).elim
    · have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl := sh.same e
      subst e
      exact ⟨v, V, rfl⟩
  intro u u' U U'
  obtain ⟨v, V, rfl⟩ := still u U
  obtain ⟨v', V', rfl⟩ := still u' U'
  rw [K.down V V']

section
variable {p : Nat} (law : Law (Far p) unit D a P)
include law

theorem far_four : P (p + 4) = 3 ∧ ∀ T : Conf, T.rows = p + 2 → Far p ((p + 4) :: T.set) →
    T.val a = P (p + 4) → T = two p := by
  have a2 := (flat_numbers (far_rule p) law
    (crit_short (far_rule p) law (far_crit p) (p + 3) (by omega))).2.2.1
  have le := law.le (two p) (by
    simp only [two_rows, two_set]
    exact .inr (.inr (.inl (List.sublist_cons_self _ _))))
  rw [two_val, a2, two_rows] at le
  have le : 3 ≤ P (p + 4) := le
  have pick : ∀ T : Conf, T.rows = p + 2 → Far p ((p + 4) :: T.set) →
      T.val a = P (p + 4) → T = two p := by
    intro T r f v
    rcases far_cases (j := p + 2) f with e | e | e | e | e
    · have w := Conf.val_of_set a T
      rw [e] at w
      simp at w
      omega
    · omega
    · omega
    · omega
    · exact conf_ext (by rw [r, two_rows]) (by rw [e.2, two_set])
  obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 2)
  have e := pick T rT fT vT
  rw [e, two_val, a2] at vT
  exact ⟨vT.symm, pick⟩

theorem one_low : ∀ m, m ≤ p + 3 → ∀ A B : Conf, A.rows = m → One (Far p) D a A B := by
  have h := far_rule p
  have K := far_crit p
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro le A B r
  cases A with
  | nil => intro u u' U; have := U.rows; simp [Conf.rows] at this
  | one => exact fun u u' U U' => tiny_eq law (A := .one) rfl U U'
  | skip x =>
    match k : x.rows with
    | 0 => exact fun u u' U U' => tiny_eq law (by simp [Conf.rows, k]) U U'
    | j + 1 =>
      have em : m = j + 2 := by simp [Conf.rows, k] at r; omega
      intro u u' U U'
      have rB : B.rows = j + 1 := by have := U.rows; simp [Conf.rows, k] at this; omega
      exact one_skip h law k (S := .home j) (fun T rT fT _ => crit_none h K (by omega) rT fT)
        (ih (j + 1) (by omega) (by omega) x _ k) (ih (j + 1) (by omega) (by omega) B _ rB)
        u u' U U'
  | park x =>
    have em : m = x.rows + 2 := by simp [Conf.rows] at r; omega
    intro u u' U U'
    have rB : B.rows = x.rows + 1 := by have := U.rows; simp [Conf.rows] at this; omega
    have ex : x = .home x.rows := crit_none h K (by omega) rfl U.left_ok
    refine one_park h law (fun T w rT fT lt _ => ?_)
      (ih (x.rows + 1) (by omega) (by omega) B x rB) u u' U U'
    have eT := crit_none h K (by omega) rT fT
    rw [eT, ex, Conf.home_val, Conf.home_val] at lt
    omega

theorem one_four (B : Conf) (rB : B.rows = p + 3) :
    One (Far p) D a (.home (p + 4)) B :=
  one_skip (far_rule p) law (S := two p) (Conf.home_rows (p + 3)) (far_four law).2
    (one_low law (p + 3) (by omega) _ _ (Conf.home_rows _))
    (one_low law (p + 3) (by omega) _ _ rB)

theorem one_held (B : Conf) (rB : B.rows = p + 3) :
    One (Far p) D a (.park (two p)) B := by
  have a2 := (flat_numbers (far_rule p) law
    (crit_short (far_rule p) law (far_crit p) (p + 3) (by omega))).2.2.1
  refine one_park (far_rule p) law (fun T w rT fT lt _ => ?_)
    (one_low law (p + 3) (by omega) _ _ rB)
  rw [two_rows] at rT fT
  rw [two_val, a2] at lt
  have le := law.le T (by rw [rT]; exact fT)
  rw [rT] at le
  have le : T.val a ≤ P (p + 4) := le
  rw [(far_four law).1] at le
  omega

theorem far_deep : ∀ T : Conf, T.rows = p + 3 → Far p ((p + 3 + 2) :: T.set) →
    T.val a = P (p + 3 + 2) → T = deep p := fun _ r f v =>
  crit_deep (far_rule p) law (far_crit p) r f v

theorem one_five : One (Far p) D a (.home (p + 5)) (.home (p + 4)) :=
  one_skip (far_rule p) law (S := deep p) (Conf.home_rows (p + 4)) (far_deep law)
    (one_four law _ (deep_rows p)) (one_four law _ (deep_rows p))

theorem one_outer : One (Far p) D a (outer p) (.home (p + 4)) := by
  refine one_park (far_rule p) law (fun T w rT _ lt sh => ?_) (one_four law _ (solo_rows _))
  have e := wait_solo sh (solo_set _)
  rw [conf_ext (x := T) (y := solo (p + 2)) rT (by rw [e, solo_set])] at lt
  omega

theorem one_inner : One (Far p) D a (inner p) (.home (p + 4)) :=
  one_skip (far_rule p) law (S := deep p) (by show (two p).rows + 2 = _; rw [two_rows])
    (far_deep law) (one_held law _ (deep_rows p)) (one_four law _ (deep_rows p))

theorem one_six (B : Conf) (K : One (Far p) D a B (.home (p + 4))) :
    One (Far p) D a (.home (p + 6)) B :=
  one_skip (far_rule p) law (S := .home (p + 4)) (Conf.home_rows (p + 5))
    (fun _ rT fT _ => far_none rT fT) (one_five law) K

end

theorem Via.same {p : Nat} {T : Conf} {w w' : List Click} (o : One F D a (.home (p + 6)) T)
    (M : Via F D a p T w) (N : Via F D a p T w') : w = w' := by
  obtain ⟨y, z, Y, Z, rfl⟩ := M
  obtain ⟨y', z', Y', Z', rfl⟩ := N
  rw [o _ _ Y Y', o _ _ Z Z']

/-- **Three washers reach the bound.** On `p + 7` rows this rule has exactly two shortest scripts,
and an edit between them needs `2 ^ (p + 4)` clicks. -/
theorem far_exact (p : Nat) : ∃ u v : List Click, Shortest (Far p) (p + 7) u ∧
    Shortest (Far p) (p + 7) v ∧ (∀ w, Shortest (Far p) (p + 7) w → w = u ∨ w = v) ∧
    (u.length : Int) = 10 * 2 ^ (p + 4) - 34 ∧
    ∀ k, Link k (Shortest (Far p) (p + 7)) u v ↔ 2 ^ (p + 4) ≤ k := by
  have h := far_rule p
  have K := far_crit p
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  obtain ⟨u, v, U, V, M, N⟩ := crit_two h law K
  refine ⟨u, v, U, V, fun w W => ?_, ?_, fun k => ⟨fun L => crit_link h law K L M N,
    fun le => ((width_iff h p).2 K |>.1 u v U V).wider le⟩⟩
  · rcases via_split h law K W with S | S
    · exact .inl (S.same (one_six law _ (one_outer law)) M)
    · exact .inr (S.same (one_six law _ (one_inner law)) N)
  · have len := ((shortest_iff h law (p + 6) u).1 U).2
    have q7 : D (p + 7) = 2 * (1 + D (p + 6) - P (p + 7)) := price law (p + 6)
    have q6 : D (p + 6) = 2 * (1 + D (p + 5) - P (p + 6)) := price law (p + 5)
    have q5 : D (p + 5) = 2 * (1 + D (p + 4) - P (p + 5)) := price law (p + 4)
    have q4 : D (p + 4) = 2 * (1 + D (p + 3) - P (p + 4)) := price law (p + 3)
    have g5 : a (p + 5) = D (p + 5) - D (p + 4) - 1 := worth law (p + 4)
    have t4 := (far_four law).1
    have t5 := crit_five h law K
    have t6 : P (p + 6) = 0 := by
      obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 4)
      have vT : T.val a = P (p + 6) := vT
      rw [← vT, far_none rT fT, Conf.home_val]
    have t7 := (crit_last h law K).1
    have n := flat_numbers h law (crit_short h law K (p + 3) (by omega))
    rw [Conf.home_rows, Conf.home_val, Conf.home_val] at len
    have len : (u.length : Int) = D (p + 7) - 0 - 0 := len
    have e3 := pow_three p
    have e4 := pow_four p
    omega

/-! ### Five and six rows -/

/-- The groups `{1, 3}` and `{3, 5}`. -/
def Duo (s : List Nat) : Prop := s.length ≤ 1 ∨ s.Sublist [3, 1] ∨ s.Sublist [5, 3]

theorem duo_rule : Rule Duo where
  single _ := .inl (Nat.le_refl _)
  sub := by
    rintro s t h (f | f | f)
    · exact .inl (Nat.le_trans h.length_le f)
    · exact .inr (.inl (h.trans f))
    · exact .inr (.inr (h.trans f))

theorem duo_three {s : List Nat} (f : Duo s) : s.length ≤ 3 := by
  rcases f with f | f | f
  · omega
  · exact Nat.le_trans f.length_le (by simp)
  · exact Nat.le_trans f.length_le (by simp)

theorem duo_cases {j : Nat} {s : List Nat} (f : Duo ((j + 2) :: s)) :
    s = [] ∨ (j = 1 ∧ s = [1]) ∨ (j = 3 ∧ s = [3]) := by
  rcases f with f | f | f
  · exact .inl (List.eq_nil_of_length_eq_zero (by simp at f; simp [f]))
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_one f with f | f
      · exact .inl f
      · exact .inr (.inl ⟨by omega, f⟩)
    · rcases head_cases f with ⟨e, _⟩ | f
      · omega
      · simp at f
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_one f with f | f
      · exact .inl f
      · exact .inr (.inr ⟨by omega, f⟩)
    · rcases head_cases f with ⟨_, f⟩ | f
      · exact .inl (List.sublist_nil.1 f)
      · simp at f

/-- Rows 4 and 6 cross the center alone. -/
theorem duo_alone {D a P : Nat → Int} (law : Law Duo unit D a P) {j : Nat} (ne : j ≠ 1 ∧ j ≠ 3) :
    (Conf.home j).val a = P (j + 2) := by
  obtain ⟨T, _, fT, vT⟩ := law.eq j
  have e : T.set = [] := by
    rcases duo_cases fT with e | e | e
    · exact e
    · exact absurd e.1 ne.1
    · exact absurd e.1 ne.2
  have v := Conf.val_of_set a T
  rw [e] at v
  simp at v
  rw [Conf.home_val, ← vT, v]

theorem duo_words : ∃ (D a P : Nat → Int), Law Duo unit D a P ∧ ∃ u u', u ≠ u' ∧
    Up Duo D a (.home 5) (.home 4) u ∧ Up Duo D a (.home 5) (.home 4) u' := by
  have h := duo_rule
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  refine ⟨D, a, P, law, ?_⟩
  have f0 : ∀ m, Duo (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  have f3 : Duo [3] := h.single 3
  have f31 : Duo [3, 1] := .inr (.inl (List.Sublist.refl _))
  have f53 : Duo [5, 3] := .inr (.inr (List.Sublist.refl _))
  have val : (Conf.park (.home 1)).val a = a 3 := by simp [Conf.val, Conf.home_rows, Conf.home_val]
  have pos : 1 ≤ a 3 := worth_pos h law 2
  -- row 5 is crossed beside row 3
  have top5 : a 3 = P (3 + 2) := by
    obtain ⟨T, _, fT, vT⟩ := law.eq 3
    have le := law.le (.park (.home 1)) f53
    rw [val] at le
    have le : a 3 ≤ P (3 + 2) := le
    have v := Conf.val_of_set a T
    rcases duo_cases fT with e | e | e
    · rw [e] at v; simp at v; omega
    · omega
    · rw [e.2] at v; simp at v; omega
  have top4 := duo_alone law (j := 2) (by omega)
  obtain ⟨x, X⟩ := down_exists h law (A := .home 2) (B := .home 1) rfl (f0 2) (f0 1)
  obtain ⟨y, Y⟩ := down_exists h law (A := .home 2) (B := .one) rfl (f0 2) (h.single 1)
  obtain ⟨z, Z⟩ := up_exists h law (A := .home 3) (B := .home 2) rfl (f0 3) (f0 2)
  -- release row 3 first, or let row 1 enter first
  have one := Up.free law (x := .home 1) f3 X
  have hold : Run (fun r => Ok Duo (C :: r)) (R :: (Conf.home 1).board) [(1, true)]
      (R :: Conf.one.board) := by
    refine .one (ok_held (.home 1) f3) (.up R (.here (x := L) (y := C) [] rfl)) ?_
    exact ok_held .one f31
  have two := Up.hold law (x := .home 1) (T := .one) rfl hold
    (by simp [Conf.val, worth_one law, Conf.home_val]) Y
  have one := Up.cross law (x := .home 3) (T := .home 2) (j := 2) rfl (h.single 4) top4 Z one.undo
  have two := Up.cross law (x := .home 3) (T := .home 2) (j := 2) rfl (h.single 4) top4 Z two.undo
  obtain ⟨q, Q⟩ := down_exists h law (A := .home 4) (B := .park (.home 1)) rfl (f0 4) f3
  have one := Up.cross law (x := .home 4) (T := .park (.home 1)) (j := 3) rfl f53 (val.trans top5) one Q
  have two := Up.cross law (x := .home 4) (T := .park (.home 1)) (j := 3) rfl f53 (val.trans top5) two Q
  refine ⟨_, _, fun e => ?_, one, two⟩
  simp [back_append, back_cons] at e
  have := congrArg List.reverse e
  simp [turn] at this

theorem duo_six : ∃ u u', u ≠ u' ∧ Shortest Duo 6 u ∧ Shortest Duo 6 u' := by
  have h := duo_rule
  obtain ⟨D, a, P, law, u, u', ne, U, U'⟩ := duo_words
  have top := duo_alone law (j := 4) (by omega)
  have one := Up.cross law (x := .home 5) (T := .home 4) (j := 4) rfl (h.single 6) top U U.undo
  have two := Up.cross law (x := .home 5) (T := .home 4) (j := 4) rfl (h.single 6) top U' U.undo
  exact ⟨_, _, fun e => ne (List.append_cancel_right e), (shortest_iff h law 5 _).2 one,
    (shortest_iff h law 5 _).2 two⟩

/-! ### The exact maximum -/

/-- The largest width on `n` rows. -/
def largest (n : Nat) : Nat := if n ≤ 4 then 0 else if n ≤ 6 then 2 else 2 ^ (n - 3)

/-- **The exact maximum.** On `n` rows edits of at most `largest n` clicks connect all shortest
scripts of every rule, and some rule with at most three centers has exactly this width. -/
theorem width_exact (n : Nat) :
    (∀ F : List Nat → Prop, Rule F → ∀ u v, Shortest F n u → Shortest F n v →
      Link (largest n) (Shortest F n) u v) ∧
    ∃ F : List Nat → Prop, Rule F ∧ (∀ s, F s → s.length ≤ 3) ∧ Width F n (largest n) := by
  have all : ∀ F : List Nat → Prop, Rule F → ∀ u v, Shortest F n u → Shortest F n v →
      Link (largest n) (Shortest F n) u v := by
    intro F h u v U V
    unfold largest
    split
    · obtain rfl := four h (by assumption) U V
      exact .refl U
    · split
      · exact six h (by assumption) U V
      · refine (widest h U V).wider ?_
        unfold room
        have : 2 ^ 1 ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  refine ⟨all, ?_⟩
  by_cases small : n ≤ 4
  · refine ⟨Duo, duo_rule, fun _ => duo_three, all Duo duo_rule, fun k _ => ?_⟩
    simp [largest, small]
  by_cases mid : n ≤ 6
  · obtain ⟨u, v, ne, U, V⟩ : ∃ u v, u ≠ v ∧ Shortest Duo n u ∧ Shortest Duo n v := by
      have : n = 5 ∨ n = 6 := by omega
      rcases this with rfl | rfl
      · obtain ⟨D, a, P, law, u, u', ne, U, U'⟩ := duo_words
        exact ⟨u, u', ne, (shortest_iff duo_rule law 4 _).2 U,
          (shortest_iff duo_rule law 4 _).2 U'⟩
      · exact duo_six
    refine ⟨Duo, duo_rule, fun _ => duo_three, all Duo duo_rule, fun k K => ?_⟩
    by_cases lt : k < 2
    · exact absurd (link_one lt (K u v U V)) ne
    · simp [largest, small, mid]; omega
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 7 := ⟨n - 7, by omega⟩
    have e : largest (p + 7) = 2 ^ (p + 4) := by
      unfold largest
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
    rw [e]
    exact ⟨Far p, far_rule p, fun _ => far_three, (width_iff (far_rule p) p).2 (far_crit p)⟩

end NightReach
