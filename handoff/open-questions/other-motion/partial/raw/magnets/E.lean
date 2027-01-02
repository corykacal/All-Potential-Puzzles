-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D
namespace Magnets
variable {n k : Nat}

/-! ### Odd or even -/

/-- The number of plates that are in. -/
def count (x : Fin n → Bool) : Int := sum fun j => bit (x j)

/-- The last magnet of the chain is on exactly when the number of plates that are in is odd. -/
def Chain.Odd (C : Chain n (k + 1)) : Prop :=
  ∀ x m, C.Shows x m → (m (Fin.last k) = true ↔ count x % 2 = 1)

theorem count_bounds : ∀ {n : Nat} (x : Fin n → Bool), 0 ≤ count x ∧ count x ≤ n
  | 0, _ => ⟨Int.le_refl _, Int.le_refl _⟩
  | n + 1, x => by
    have h := count_bounds fun i => x i.succ
    have a := bit_nonneg (x 0)
    have b := bit_le (x 0)
    have e : count x = bit (x 0) + count fun i => x i.succ := rfl
    rw [e]
    omega

/-- The sum over the places before `t`. -/
def before (f : Fin k → Int) (t : Nat) : Int := sum fun j => if j.val < t then f j else 0

theorem before_zero (f : Fin k → Int) : before f 0 = 0 := by
  have e : (fun j : Fin k => if j.val < 0 then f j else 0) = fun _ => 0 := by
    funext j; rw [if_neg (by omega)]
  unfold before
  rw [e, sum_zero]

theorem before_succ (f : Fin k → Int) (i : Fin k) : before f (i.val + 1) = before f i.val + f i := by
  unfold before
  rw [sum_change (f := fun j : Fin k => if j.val < i.val then f j else 0) i fun j hj => by
    have : j.val ≠ i.val := fun e => hj (Fin.ext e)
    show _ = if j.val < i.val then f j else 0
    by_cases h : j.val < i.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]]
  rw [if_pos (by omega), if_neg (by omega)]
  omega

/-- The chain that takes off the largest powers of two first. -/
def halver (n k : Nat) : Chain n (k + 1) where
  pull _ _ := 1
  link _ j := -2 ^ (k - j.val)
  goal i := 2 ^ (k - i.val)

theorem halver_push (x : Fin n → Bool) (m : Fin (k + 1) → Bool) (i : Fin (k + 1)) :
    (halver n k).push x m i =
      count x - before (fun j => 2 ^ (k - j.val) * bit (m j)) i.val := by
  unfold Chain.push before count
  rw [Int.sub_eq_add_neg, ← sum_neg]
  congr 2
  · funext j; show 1 * _ = _; rw [Int.one_mul]
  · funext j
    show (if j.val < i.val then -2 ^ (k - j.val) * bit (m j) else 0) = _
    split
    · rw [Int.neg_mul]
    · rfl

theorem halver_odd (small : n < 2 ^ (k + 1)) : (halver n k).Odd := by
  intro x m shows'
  let f : Fin (k + 1) → Int := fun j => 2 ^ (k - j.val) * bit (m j)
  have go : ∀ t, t ≤ k → 0 ≤ count x - before f t ∧ count x - before f t < 2 ^ (k + 1 - t) ∧
      (count x - before f t) % 2 = count x % 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have b := count_bounds x
      have c : (n : Int) < 2 ^ (k + 1) := by
        have := Int.ofNat_lt.2 small
        rw [Int.natCast_pow] at this
        exact this
      rw [before_zero, Int.sub_zero]
      exact ⟨b.1, by rw [Nat.sub_zero]; omega, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, b, c⟩ := ih (by omega)
      let i : Fin (k + 1) := ⟨t, by omega⟩
      have h := shows' i
      rw [halver_push] at h
      have h : m i = true ↔ 2 ^ (k - t) ≤ count x - before f t := h
      have s : before f (t + 1) = before f t + 2 ^ (k - t) * bit (m i) := before_succ f i
      have p : (2 : Int) ^ (k + 1 - t) = 2 ^ (k - t) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      have p' : (2 : Int) ^ (k - t) = 2 ^ (k - (t + 1)) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      have e : k + 1 - (t + 1) = k - t := by omega
      rw [s, e]
      rw [p] at b
      cases c' : m i with
      | true =>
        have h := h.1 c'
        simp only [bit, if_true, Int.mul_one]
        omega
      | false =>
        have h : ¬ 2 ^ (k - t) ≤ count x - before f t := fun q => by
          rw [h.2 q] at c'; exact absurd c' (by decide)
        simp [bit]
        omega
  obtain ⟨a, b, c⟩ := go k (Nat.le_refl _)
  have h := shows' (Fin.last k)
  rw [halver_push] at h
  have h : m (Fin.last k) = true ↔ 2 ^ (k - k) ≤ count x - before f k := h
  rw [Nat.sub_self] at h
  have e : k + 1 - k = 1 := by omega
  rw [e] at b
  have b : count x - before f k < 2 := b
  have h : m (Fin.last k) = true ↔ 1 ≤ count x - before f k := h
  rw [h]
  omega

/-! #### No chain can do with fewer -/

/-- One plate is put in the place `b`. -/
def put (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else x j

theorem put_self (x : Fin n → Bool) (i : Fin n) (b : Bool) : put x i b i = b := if_pos rfl

theorem put_other (x : Fin n → Bool) {i j : Fin n} (b : Bool) (h : j ≠ i) : put x i b j = x j :=
  if_neg h

/-- The push of the plates. -/
def weigh (a : Fin n → Int) (x : Fin n → Bool) : Int := sum fun j => a j * bit (x j)

theorem weigh_put (a : Fin n → Int) (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    weigh a (put x i b) = weigh a x + (a i * bit b - a i * bit (x i)) := by
  unfold weigh
  rw [sum_change (f := fun j => a j * bit (x j)) i fun j hj => by rw [put_other x b hj], put_self]

/-- `x` and `z` agree on all plates that are not free. -/
def Agree (free : List (Fin n)) (z x : Fin n → Bool) : Prop := ∀ j, j ∉ free → x j = z j

/-- What the halving gives: half of the free plates can be held such that the others can't bring
the push below `V`, and they can be held such that the others can't bring it above `V`. -/
def Halved (a : Fin n → Int) (free : List (Fin n)) (z : Fin n → Bool) : Prop :=
  ∃ (rest : List (Fin n)) (high low : Fin n → Bool) (V : Int), rest.Nodup ∧
    (∀ j, j ∈ rest → j ∈ free) ∧ free.length ≤ 2 * rest.length + 1 ∧ Agree free z high ∧
    Agree free z low ∧ (∀ x, Agree rest high x → V ≤ weigh a x) ∧
    ∀ x, Agree rest low x → weigh a x ≤ V

theorem some_or (c : Int) (b : Bool) : c * bit b = 0 ∨ c * bit b = c := by
  cases b <;> simp [bit]

/-- Two more plates. The heavier one is held and the lighter one stays free. -/
theorem halve_two {a : Fin n → Int} {free : List (Fin n)} {z : Fin n → Bool} (h : Halved a free z)
    {i j : Fin n} {more : List (Fin n)} (ne : i ≠ j) (hi : i ∉ free) (hj : j ∉ free)
    (heavy : (a j).natAbs ≤ (a i).natAbs) (sub : ∀ l, l ∈ more ↔ l = i ∨ l = j ∨ l ∈ free)
    (len : more.length = free.length + 2) : Halved a more z := by
  obtain ⟨rest, high, low, V, nd, inside, long, hz, lz, up, down⟩ := h
  have irest : i ∉ rest := fun h => hi (inside i h)
  have jrest : j ∉ rest := fun h => hj (inside j h)
  -- the state with both plates put back
  have back : ∀ (w x : Fin n → Bool) (b : Bool), Agree free z w → Agree (j :: rest) (put w i b) x →
      Agree rest w (put (put x i (z i)) j (z j)) ∧ x i = b := by
    intro w x b wz hx
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases lj : l = j
      · rw [lj, put_self, wz j hj]
      · rw [put_other _ _ lj]
        by_cases li : l = i
        · rw [li, put_self, wz i hi]
        · rw [put_other _ _ li, hx l (by simp [lj, hl]), put_other _ _ li]
    · rw [hx i (by simp [ne, irest]), put_self]
  have change : ∀ x, weigh a (put (put x i (z i)) j (z j)) = weigh a x +
      (a i * bit (z i) - a i * bit (x i)) + (a j * bit (z j) - a j * bit (x j)) := by
    intro x
    rw [weigh_put, weigh_put, put_other _ _ (Ne.symm ne)]
  have agree : ∀ (w : Fin n → Bool) b, Agree free z w → Agree more z (put w i b) := by
    intro w b wz l hl
    have hl := fun c => hl ((sub l).2 c)
    rw [put_other _ _ fun e => hl (.inl e)]
    exact wz l fun c => hl (.inr (.inr c))
  refine ⟨j :: rest, put high i (decide (0 < a i)), put low i (decide (a i < 0)),
    V - a i * bit (z i) - a j * bit (z j) + (if 0 < a i then a i else 0) +
      (if 0 < a j then 0 else a j), List.nodup_cons.2 ⟨jrest, nd⟩, ?_, ?_, agree _ _ hz,
      agree _ _ lz, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.1 hl with e | e
    · exact (sub l).2 (.inr (.inl e))
    · exact (sub l).2 (.inr (.inr (inside l e)))
  · rw [List.length_cons]; omega
  · intro x hx
    obtain ⟨ag, xi⟩ := back _ _ _ hz hx
    have u := up _ ag
    rw [change, xi] at u
    generalize a i * bit (z i) = p at u ⊢
    generalize a j * bit (z j) = q at u ⊢
    have w := some_or (a j) (x j)
    generalize a j * bit (x j) = r at u w
    by_cases c : 0 < a i <;> by_cases d : 0 < a j <;> simp [bit, c, d] at u ⊢ <;> omega
  · intro x hx
    obtain ⟨ag, xi⟩ := back _ _ _ lz hx
    have u := down _ ag
    rw [change, xi] at u
    generalize a i * bit (z i) = p at u ⊢
    generalize a j * bit (z j) = q at u ⊢
    have w := some_or (a j) (x j)
    generalize a j * bit (x j) = r at u w
    by_cases c : 0 < a i <;> by_cases c' : a i < 0 <;> by_cases d : 0 < a j <;>
      simp [bit, c, c', d] at u ⊢ <;> omega

theorem agree_nil {z x : Fin n → Bool} (h : Agree [] z x) : x = z :=
  funext fun j => h j (List.not_mem_nil j)

theorem halve (a : Fin n → Int) (z : Fin n → Bool) :
    ∀ free : List (Fin n), free.Nodup → Halved a free z
  | [], _ => ⟨[], z, z, weigh a z, List.nodup_nil, fun _ h => h, by simp, fun _ _ => rfl,
      fun _ _ => rfl, fun x h => by rw [agree_nil h]; exact Int.le_refl _,
      fun x h => by rw [agree_nil h]; exact Int.le_refl _⟩
  | [i], _ => by
    have ag : ∀ b, Agree [i] z (put z i b) := fun b j hj => put_other _ _ (by simpa using hj)
    refine ⟨[], put z i (decide (0 < a i)), put z i (decide (a i < 0)),
      weigh a (put z i (decide (0 < a i))), List.nodup_nil, by simp, by simp, ag _, ag _,
      fun x h => by rw [agree_nil h]; exact Int.le_refl _, fun x h => ?_⟩
    rw [agree_nil h, weigh_put, weigh_put]
    by_cases c : 0 < a i <;> by_cases c' : a i < 0 <;> simp [bit, c, c'] <;> omega
  | i :: j :: free, nd => by
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    have ih := halve a z free nd
    have ne : i ≠ j := fun e => hi (by rw [e]; exact List.mem_cons_self _ _)
    have hi : i ∉ free := fun h => hi (List.mem_cons_of_mem _ h)
    by_cases heavy : (a j).natAbs ≤ (a i).natAbs
    · exact halve_two ih ne hi hj heavy (fun l => by simp) rfl
    · exact halve_two ih ne.symm hj hi (by omega)
        (fun l => by simp only [List.mem_cons]; exact or_left_comm) rfl

/-- All plates in a list. -/
def places : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (places n).map Fin.succ

theorem places_length : ∀ n, (places n).length = n
  | 0 => rfl
  | n + 1 => by rw [places, List.length_cons, List.length_map, places_length]

theorem places_nodup : ∀ n, (places n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero j e
    · refine List.pairwise_map.2 ((places_nodup n).imp fun h e => h (Fin.succ_inj.1 e))

/-- Every magnet costs at most half of the free plates. -/
theorem Chain.stuck (C : Chain n k) : ∀ t, t ≤ k → ∃ (free : List (Fin n)) (z : Fin n → Bool)
    (v : Fin k → Bool), free.Nodup ∧ n + 1 ≤ (free.length + 1) * 2 ^ t ∧
      ∀ x m, Agree free z x → C.Shows x m → ∀ i : Fin k, i.val < t → m i = v i := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨places n, all false, all false, places_nodup n, by rw [places_length]; simp,
      fun _ _ _ _ i hi => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨free, z, v, nd, long, fixed⟩ := ih (by omega)
    let g : Fin k := ⟨t, by omega⟩
    obtain ⟨rest, high, low, V, nd', inside, half, hz, lz, up, down⟩ := halve (C.pull g) z free nd
    let c : Int := sum fun j => if j.val < g.val then C.link g j * bit (v j) else 0
    have back : ∀ w x, Agree free z w → Agree rest w x → Agree free z x := fun w x wz h j hj =>
      (h j fun c => hj (inside j c)).trans (wz j hj)
    have value : ∀ x m, Agree free z x → C.Shows x m → C.push x m g = weigh (C.pull g) x + c :=
      fun x m hx hm => C.push_early x g fun j hj => fixed x m hx hm j hj
    have size : n + 1 ≤ (rest.length + 1) * 2 ^ (t + 1) := by
      have : (free.length + 1) * 2 ^ t ≤ ((rest.length + 1) * 2) * 2 ^ t :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t), ← Nat.mul_assoc]
      omega
    have finish : ∀ (w : Fin n → Bool) (b : Bool), Agree free z w →
        (∀ x m, Agree rest w x → C.Shows x m → m g = b) →
        ∃ (free : List (Fin n)) (z : Fin n → Bool) (v : Fin k → Bool), free.Nodup ∧
          n + 1 ≤ (free.length + 1) * 2 ^ (t + 1) ∧
          ∀ x m, Agree free z x → C.Shows x m → ∀ i : Fin k, i.val < t + 1 → m i = v i := by
      intro w b wz h
      refine ⟨rest, w, fun i => if i.val < t then v i else b, nd', size, fun x m hx hm i hi => ?_⟩
      by_cases lt : i.val < t
      · show _ = if i.val < t then v i else b
        rw [if_pos lt]
        exact fixed x m (back _ _ wz hx) hm i lt
      · show _ = if i.val < t then v i else b
        rw [if_neg lt]
        have e : i = g := Fin.ext (by show i.val = t; omega)
        rw [e]
        exact h x m hx hm
    by_cases c' : C.goal g ≤ V + c
    · refine finish high true hz fun x m hx hm => (hm g).2 ?_
      rw [value x m (back _ _ hz hx) hm]
      have := up x hx
      omega
    · refine finish low false lz fun x m hx hm => ?_
      cases e : m g with
      | false => rfl
      | true =>
        have h := (hm g).1 e
        rw [value x m (back _ _ lz hx) hm] at h
        have := down x hx
        omega

theorem Chain.Odd.small {C : Chain n (k + 1)} (odd : C.Odd) : n < 2 ^ (k + 1) := by
  obtain ⟨free, z, v, _, long, fixed⟩ := C.stuck (k + 1) (Nat.le_refl _)
  cases free with
  | nil => simp at long; omega
  | cons i free =>
    exfalso
    obtain ⟨m, hm, _⟩ := C.settles z
    obtain ⟨m', hm', _⟩ := C.settles (put z i (!z i))
    have e := fixed z m (fun _ _ => rfl) hm (Fin.last k) (by simp)
    have e' := fixed _ m' (fun j hj => put_other _ _ fun e => hj (by simp [e])) hm' (Fin.last k)
      (by simp)
    have a := odd z m hm
    have b := odd _ m' hm'
    have one : count (put z i (!z i)) = count z + (1 - 2 * bit (z i)) := by
      have := weigh_put (fun _ => 1) z i (!z i)
      unfold weigh at this
      simp only [Int.one_mul] at this
      unfold count
      rw [this, bit_flip]
      omega
    rw [e] at a
    rw [e', a, one] at b
    cases z i <;> simp [bit] at b <;> omega

/-- **Counting plates with magnets.** A chain of `k + 1` magnets whose last magnet shows whether an
odd number of `n` plates is in exists exactly when `n` is smaller than `2 ^ (k + 1)`. -/
theorem odd_iff : (∃ C : Chain n (k + 1), C.Odd) ↔ n < 2 ^ (k + 1) :=
  ⟨fun ⟨_, odd⟩ => odd.small, fun h => ⟨_, halver_odd h⟩⟩

/-- The same as a board on which every push works both ways. From every state and in every order
the magnets settle such that the last one shows odd or even. -/
theorem odd_board (h : n < 2 ^ (k + 1)) : ∃ B : Board n (k + 1), ∀ x s c m, B.Settle x s c m →
    B.Rest x m → (m (Fin.last k) = true ↔ count x % 2 = 1) :=
  ⟨(halver n k).board, fun x _ _ m _ r => halver_odd h x m ((Chain.rest_iff _ x m).1 r)⟩

end Magnets
#print axioms Magnets.Chain.rest_iff
#print axioms Magnets.Chain.settles
#print axioms Magnets.odd_iff
#print axioms Magnets.odd_board
