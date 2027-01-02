-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## One rod -/

/-- The choice that the rod looks at in a place. -/
def at3 (m0 m1 m2 : Bool) (w : Bool × Bool) : Bool := if w.2 then m2 else if w.1 then m1 else m0

/-- The debt of a rod in quarters of a push. `e01` says that choices `0` and `1` are equal, and so
on. `m0`, `m1` and `m2` say which choices are met. -/
def table (e01 e02 e12 m0 m1 m2 : Bool) (w : Bool × Bool) : Nat :=
  match e01, e02, e12 with
  | true, true, _ => 0
  | true, false, _ => if m0 && m2 then 1 else 0
  | false, true, _ => match m0, m1, w with
    | true, true, (false, true) => 5
    | true, true, _ => 1
    | true, false, (false, true) => 2
    | _, _, _ => 0
  | false, false, true => match m0, m1, w with
    | true, true, (true, true) => 5
    | true, true, _ => 1
    | false, true, (true, true) => 2
    | _, _, _ => 0
  | false, false, false => match m0, m1, m2, w with
    | false, false, true, _ => 2
    | true, true, false, _ => 1
    | true, false, true, (false, false) => 3
    | true, false, true, (false, true) => 1
    | true, false, true, (true, true) => 5
    | false, true, true, (true, false) => 3
    | false, true, true, (true, true) => 1
    | false, true, true, (false, true) => 5
    | true, true, true, (_, false) => 4
    | true, true, true, (_, true) => 2
    | _, _, _, _ => 0

theorem table_le : ∀ e01 e02 e12 m0 m1 m2 a b, table e01 e02 e12 m0 m1 m2 (a, b) ≤ 5 := by decide

/-- One move of a piece, seen from one rod. `f0`, `f1` and `f2` say which choices name the piece.
The rod stays, or it is pushed once, or it is pushed twice. -/
def plan (e01 e02 e12 f0 f1 f2 m0 m1 m2 a b : Bool) : Bool :=
  let on := at3 m0 m1 m2
  let on' := at3 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  let old := table e01 e02 e12 m0 m1 m2 (a, b) + if f0 || f1 || f2 then 3 else 0
  let new := table e01 e02 e12 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  (on' (a, b) && decide (new (a, b) ≤ old)) ||
  (on (!a, b) && on' (!a, b) && decide (4 + new (!a, b) ≤ old)) ||
  (on (a, !b) && on' (a, !b) && decide (4 + new (a, !b) ≤ old)) ||
  (on (!a, b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old)) ||
  (on (a, !b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old))

/-- What the ties between the choices say. -/
def ties (e01 e02 e12 f0 f1 f2 m0 m1 m2 : Bool) : Bool :=
  (!e01 || (f0 == f1 && m0 == m1)) && (!e02 || (f0 == f2 && m0 == m2)) &&
  (!e12 || (f1 == f2 && m1 == m2)) && (!(f0 && f1) || e01) && (!(f0 && f2) || e02) &&
  (!(f1 && f2) || e12) && (!(e01 && e02) || e12) && (!(e01 && e12) || e02) && (!(e02 && e12) || e01)

set_option maxRecDepth 100000 in
/-- All cases of one move, checked one by one. -/
theorem plan_ok : ∀ e01 e02 e12 f0 f1 f2 m0 m1 m2 a b,
    (!ties e01 e02 e12 f0 f1 f2 m0 m1 m2 || !at3 m0 m1 m2 (a, b) ||
      !((xor m0 f0) || (xor m1 f1) || (xor m2 f2)) ||
      plan e01 e02 e12 f0 f1 f2 m0 m1 m2 a b) = true := by
  decide

/-- A rod goes from a place to another place with exactly `k` pushes, and every place on the way
is in `A`. -/
inductive Hops (A : Bool × Bool → Prop) : Bool × Bool → Nat → Bool × Bool → Prop
  | stay {w} : A w → Hops A w 0 w
  | hop {w u v k} : A w → Hop w u → Hops A u k v → Hops A w (k + 1) v

theorem Hops.start {A : Bool × Bool → Prop} {w v : Bool × Bool} {k : Nat} (h : Hops A w k v) :
    A w := by
  cases h <;> assumption

theorem Hops.stop {A : Bool × Bool → Prop} {w v : Bool × Bool} {k : Nat} (h : Hops A w k v) :
    A v := by
  induction h with
  | stay h => exact h
  | hop _ _ _ ih => exact ih

/-- Choice `k` of the rule is met. -/
def met (c : Rule I) (s : I → Bool) (k : Nat) : Bool :=
  match choice c k with
  | some l => s l.1 == l.2
  | none => false

theorem met_iff {c : Rule I} {s : I → Bool} {k : Nat} :
    met c s k = true ↔ ∃ l, choice c k = some l ∧ s l.1 = l.2 := by
  unfold met
  cases choice c k with
  | none => simp
  | some l => simp

theorem allowed_met {c : Rule I} (sharp : Sharp c) (ne : c ≠ []) {s : I → Bool}
    (w : Bool × Bool) :
    Allowed c s w ↔ at3 (met c s 0) (met c s 1) (met c s 2) w = true := by
  have e : at3 (met c s 0) (met c s 1) (met c s 2) w = met c s (use w) := by
    unfold at3 use
    cases w.2 <;> cases w.1 <;> rfl
  rw [e, met_iff]
  exact ⟨fun h => h.2 sharp, fun h => ⟨ne, fun _ => h⟩⟩

open Classical in
/-- Choice `k` of the rule names piece `i`. -/
noncomputable def tag (c : Rule I) (i : I) (k : Nat) : Bool := decide (∃ b, choice c k = some (i, b))

open Classical in
/-- Two choices of the rule are equal. -/
noncomputable def tie (c : Rule I) (j k : Nat) : Bool := decide (choice c j = choice c k)

theorem tag_iff {c : Rule I} {i : I} {k : Nat} :
    tag c i k = true ↔ ∃ b, choice c k = some (i, b) := by
  simp only [tag, decide_eq_true_eq]

theorem tie_iff {c : Rule I} {j k : Nat} : tie c j k = true ↔ choice c j = choice c k := by
  simp only [tie, decide_eq_true_eq]

theorem tag_none {c : Rule I} {i : I} (h : ¬ Names c i) (k : Nat) : tag c i k = false := by
  cases e : tag c i k with
  | false => rfl
  | true =>
    obtain ⟨b, hb⟩ := tag_iff.1 e
    exact (h ⟨b, choice_mem hb⟩).elim

open Classical in
/-- The debt of the rod of rule `c`. A rule that names a piece in both positions has no debt. -/
noncomputable def debt (c : Rule I) (s : I → Bool) (w : Bool × Bool) : Nat :=
  if Sharp c then table (tie c 0 1) (tie c 0 2) (tie c 1 2) (met c s 0) (met c s 1) (met c s 2) w
  else 0

theorem debt_le (c : Rule I) (s : I → Bool) (w : Bool × Bool) : debt c s w ≤ 5 := by
  unfold debt
  split
  · exact table_le _ _ _ _ _ _ _ _
  · omega

/-- A move of piece `i` changes exactly the choices that name `i`. -/
theorem met_move {c : Rule I} (ne : c ≠ []) {s t : I → Bool} {i : I} (change : t i ≠ s i)
    (rest : ∀ j, j ≠ i → t j = s j) {k : Nat} (hk : k ≤ 2) :
    met c t k = xor (met c s k) (tag c i k) := by
  obtain ⟨⟨j, b⟩, h⟩ := choice_some ne hk
  have ms : met c s k = (s j == b) := by unfold met; rw [h]
  have mt : met c t k = (t j == b) := by unfold met; rw [h]
  rw [ms, mt]
  by_cases e : j = i
  · rw [tag_iff.2 ⟨b, by rw [h, e]⟩, e]
    revert change
    cases s i <;> cases t i <;> cases b <;> simp
  · have : tag c i k = false := by
      cases g : tag c i k with
      | false => rfl
      | true =>
        obtain ⟨d, hd⟩ := tag_iff.1 g
        rw [h] at hd
        injection hd with hd
        exact (e (congrArg Prod.fst hd)).elim
    rw [this, rest j e, Bool.xor_false]

theorem or_of {e x : Bool} (h : e = true → x = true) : (!e || x) = true := by
  cases e <;> simp_all

theorem or_of_two {e f x : Bool} (h : e = true → f = true → x = true) :
    (!(e && f) || x) = true := by
  cases e <;> cases f <;> simp_all

/-- The choices of a sharp rule satisfy the ties. -/
theorem ties_ok {c : Rule I} (sharp : Sharp c) (i : I) (s : I → Bool) :
    ties (tie c 0 1) (tie c 0 2) (tie c 1 2) (tag c i 0) (tag c i 1) (tag c i 2)
      (met c s 0) (met c s 1) (met c s 2) = true := by
  have same : ∀ j k, tie c j k = true →
      (tag c i j == tag c i k && met c s j == met c s k) = true := by
    intro j k h
    have h := tie_iff.1 h
    unfold tag met
    rw [h]
    simp
  have both : ∀ j k, tag c i j = true → tag c i k = true → tie c j k = true := by
    intro j k hj hk
    obtain ⟨b, hb⟩ := tag_iff.1 hj
    obtain ⟨d, hd⟩ := tag_iff.1 hk
    refine tie_iff.2 ?_
    rw [hb, hd]
    have mb := choice_mem hb
    have md := choice_mem hd
    cases b <;> cases d
    · rfl
    · exact (sharp i md mb).elim
    · exact (sharp i mb md).elim
    · rfl
  unfold ties
  simp only [Bool.and_eq_true (_ && _), Bool.and_eq_true (!_ || _)]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨or_of (same 0 1), or_of (same 0 2)⟩, or_of (same 1 2)⟩, or_of_two (both 0 1)⟩,
    or_of_two (both 0 2)⟩, or_of_two (both 1 2)⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).symm.trans (tie_iff.1 g))⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).trans (tie_iff.1 g))⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).trans (tie_iff.1 g).symm)⟩

theorem Hops.imp {A B : Bool × Bool → Prop} (h : ∀ w, A w → B w) {w v : Bool × Bool} {k : Nat}
    (p : Hops A w k v) : Hops B w k v := by
  induction p with
  | stay a => exact .stay (h _ a)
  | hop a j _ ih => exact .hop (h _ a) j ih

/-- The plan, carried out. -/
theorem plan_use {e01 e02 e12 f0 f1 f2 m0 m1 m2 n0 n1 n2 a b : Bool}
    (tie : ties e01 e02 e12 f0 f1 f2 m0 m1 m2 = true) (h0 : n0 = xor m0 f0) (h1 : n1 = xor m1 f1)
    (h2 : n2 = xor m2 f2) (on : at3 m0 m1 m2 (a, b) = true) (one : (n0 || n1 || n2) = true)
    (f : (f0 || f1 || f2) = true) :
    ∃ k v, Hops (fun u => at3 m0 m1 m2 u = true) (a, b) k v ∧ at3 n0 n1 n2 v = true ∧ k ≤ 2 ∧
      4 * k + table e01 e02 e12 n0 n1 n2 v ≤ 3 + table e01 e02 e12 m0 m1 m2 (a, b) := by
  have all := plan_ok e01 e02 e12 f0 f1 f2 m0 m1 m2 a b
  rw [tie, on, ← h0, ← h1, ← h2, one] at all
  have all : plan e01 e02 e12 f0 f1 f2 m0 m1 m2 a b = true := by simpa using all
  unfold plan at all
  rw [← h0, ← h1, ← h2, f] at all
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, if_true] at all
  have x : ∀ b : Bool, (!b) ≠ b := by decide
  rcases all with (((⟨p, q⟩ | ⟨⟨p, p'⟩, q⟩) | ⟨⟨p, p'⟩, q⟩) | ⟨⟨⟨p, r⟩, p'⟩, q⟩) | ⟨⟨⟨p, r⟩, p'⟩, q⟩
  · exact ⟨0, _, .stay on, p, by omega, by omega⟩
  · exact ⟨1, (!a, b), .hop (u := (!a, b)) on (.inl ⟨x a, rfl⟩) (.stay p), p', by omega, by omega⟩
  · exact ⟨1, (a, !b), .hop (u := (a, !b)) on (.inr ⟨rfl, x b⟩) (.stay p), p', by omega, by omega⟩
  · exact ⟨2, (!a, !b), .hop (u := (!a, b)) on (.inl ⟨x a, rfl⟩)
      (.hop (u := (!a, !b)) p (.inr ⟨rfl, x b⟩) (.stay r)), p', by omega, by omega⟩
  · exact ⟨2, (!a, !b), .hop (u := (a, !b)) on (.inr ⟨rfl, x b⟩)
      (.hop (u := (!a, !b)) p (.inl ⟨x a, rfl⟩) (.stay r)), p', by omega, by omega⟩

theorem hits_one {c : Rule I} {i : I} (h : Names c i) : hits c [i] = 1 := by
  simp [hits, h]

/-- **One rod and one move.** Before a move of piece `i` the rod of rule `c` is pushed at most
twice, and not at all when the rule does not name `i`. Four times the number of pushes is at most
three plus what the debt goes down. -/
theorem rod_step {c : Rule I} (small : c.length ≤ 3) {s t : I → Bool} {i : I}
    (change : t i ≠ s i) (rest : ∀ j, j ≠ i → t j = s j) (ht : Holds c t) {w : Bool × Bool}
    (ok : Allowed c s w) :
    ∃ k v, Hops (Allowed c s) w k v ∧ Allowed c t v ∧ k ≤ 2 ∧ (k ≠ 0 → Names c i) ∧
      4 * k + debt c t v ≤ 3 * hits c [i] + debt c s w := by
  have ne := ok.1
  have hm := fun k hk => met_move (c := c) ne change rest (k := k) hk
  by_cases sharp : Sharp c
  · have old : ∀ v, Allowed c s v ↔ at3 (met c s 0) (met c s 1) (met c s 2) v = true :=
      allowed_met sharp ne
    have new : ∀ v, Allowed c t v ↔ at3 (met c t 0) (met c t 1) (met c t 2) v = true :=
      allowed_met sharp ne
    by_cases named : Names c i
    · have f : (tag c i 0 || tag c i 1 || tag c i 2) = true := by
        obtain ⟨b, hb⟩ := named
        simp only [Bool.or_eq_true]
        rcases choice_all small hb with h | h | h
        · exact .inl (.inl (tag_iff.2 ⟨b, h⟩))
        · exact .inl (.inr (tag_iff.2 ⟨b, h⟩))
        · exact .inr (tag_iff.2 ⟨b, h⟩)
      have one : (met c t 0 || met c t 1 || met c t 2) = true := by
        obtain ⟨l, hl, e⟩ := ht
        simp only [Bool.or_eq_true]
        rcases choice_all small hl with h | h | h
        · exact .inl (.inl (met_iff.2 ⟨l, h, e⟩))
        · exact .inl (.inr (met_iff.2 ⟨l, h, e⟩))
        · exact .inr (met_iff.2 ⟨l, h, e⟩)
      obtain ⟨k, v, p, q, h, g⟩ := plan_use (a := w.1) (b := w.2) (ties_ok sharp i s)
        (hm 0 (by omega)) (hm 1 (by omega)) (hm 2 (by omega)) ((old w).1 ok) one f
      refine ⟨k, v, p.imp fun u => (old u).2, (new v).2 q, h, fun _ => named, ?_⟩
      rw [hits_one named]
      unfold debt
      rw [if_pos sharp, if_pos sharp]
      exact g
    · have same : ∀ k, k ≤ 2 → met c t k = met c s k := fun k hk => by
        rw [hm k hk, tag_none named, Bool.xor_false]
      refine ⟨0, w, .stay ok, ?_, by omega, fun h => absurd rfl h, ?_⟩
      · rw [new, same 0 (by omega), same 1 (by omega), same 2 (by omega)]
        exact (old w).1 ok
      · unfold debt
        rw [if_pos sharp, if_pos sharp, same 0 (by omega), same 1 (by omega), same 2 (by omega)]
        omega
  · refine ⟨0, w, .stay ok, ⟨ne, fun h => absurd h sharp⟩, by omega, fun h => absurd rfl h, ?_⟩
    unfold debt
    rw [if_neg sharp, if_neg sharp]
    omega
