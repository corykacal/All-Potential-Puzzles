-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B
namespace WeighPour
open Motion Scale

/-! ### Balances against rods -/

variable {I : Type}

/-- A seesaw. The plates in `parts` lie on it while they are on. A plate with a positive weight
lies on the left and one with a negative weight on the right. A stop at the beam allows the setting
as long as the left side is not heavier by more than `limit`. -/
structure Balance (I : Type) where
  parts : List I
  weight : I → Int
  limit : Int

/-- The weight of the plates that are on. -/
def weigh (w : I → Int) (s : I → Bool) : List I → Int
  | [] => 0
  | i :: l => (if s i then w i else 0) + weigh w s l

def Balance.Allows (b : Balance I) (s : I → Bool) : Prop := weigh b.weight s b.parts ≤ b.limit

/-- A rod is a list of plates with one place each. It forbids the settings in which every plate of
the list is at its place. It may look at any number of plates. -/
abbrev Rod (I : Type) := List (I × Bool)

def Rod.Forbids (r : Rod I) (s : I → Bool) : Prop := ∀ a, a ∈ r → s a.1 = a.2

/-- If two settings together use each plate as often as two others, they weigh the same. -/
theorem weigh_pair (w : I → Int) {s t u v : I → Bool}
    (h : ∀ x, (s x = u x ∧ t x = v x) ∨ (s x = v x ∧ t x = u x)) :
    ∀ l, weigh w s l + weigh w t l = weigh w u l + weigh w v l
  | [] => rfl
  | i :: l => by
    have ih := weigh_pair w h l
    simp only [weigh]
    rcases h i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> omega

/-- **A lower bound for balances.** Take `m` forbidden settings. Suppose that any two of them can be
rearranged, plate by plate, into two allowed settings. Then `m` balances are needed. -/
theorem balances_needed {R : (I → Bool) → Prop} (bs : List (Balance I))
    (same : ∀ s, (∀ b, b ∈ bs → b.Allows s) ↔ R s) {m : Nat} (u : Nat → I → Bool)
    (bad : ∀ k, k < m → ¬ R (u k))
    (mix : ∀ i j, i < j → j < m → ∃ s t, R s ∧ R t ∧
      ∀ x, (s x = u i x ∧ t x = u j x) ∨ (s x = u j x ∧ t x = u i x)) : m ≤ bs.length := by
  apply Nat.le_of_not_lt
  intro lt
  have pick : ∀ k, k < m → ∃ b, b ∈ bs ∧ ¬ b.Allows (u k) := by
    intro k hk
    apply Classical.byContradiction
    intro no
    exact bad k hk ((same _).1 fun b hb => Classical.byContradiction fun c => no ⟨b, hb, c⟩)
  let f : Nat → Balance I := fun k => if h : k < m then (pick k h).choose else ⟨[], fun _ => 0, 0⟩
  have hf : ∀ k, k < m → f k ∈ bs ∧ ¬ (f k).Allows (u k) := by
    intro k hk
    show (if h : k < m then (pick k h).choose else _) ∈ bs ∧ _
    have e : f k = (pick k hk).choose := dif_pos hk
    rw [dif_pos hk, e]
    exact (pick k hk).choose_spec
  obtain ⟨i, j, ij, le, e⟩ := two_share bs f fun k hk => (hf k (by omega)).1
  obtain ⟨s, t, hs, ht, h⟩ := mix i j ij (by omega)
  have a := (hf i (by omega)).2
  have b := (hf j (by omega)).2
  rw [← e] at b
  have c := (same s).2 hs (f i) (hf i (by omega)).1
  have d := (same t).2 ht (f i) (hf i (by omega)).1
  have sum := weigh_pair (f i).weight h (f i).parts
  unfold Balance.Allows at a b c d
  omega

/-- **A lower bound for rods.** Here one allowed mixture of every two settings is enough. -/
theorem rods_needed {R : (I → Bool) → Prop} (rs : List (Rod I))
    (same : ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ R s) {m : Nat} (u : Nat → I → Bool)
    (bad : ∀ k, k < m → ¬ R (u k))
    (mix : ∀ i j, i < j → j < m → ∃ s, R s ∧ ∀ x, s x = u i x ∨ s x = u j x) :
    m ≤ rs.length := by
  apply Nat.le_of_not_lt
  intro lt
  have pick : ∀ k, k < m → ∃ r, r ∈ rs ∧ r.Forbids (u k) := by
    intro k hk
    apply Classical.byContradiction
    intro no
    exact bad k hk ((same _).1 fun r hr c => no ⟨r, hr, c⟩)
  let f : Nat → Rod I := fun k => if h : k < m then (pick k h).choose else []
  have hf : ∀ k, k < m → f k ∈ rs ∧ (f k).Forbids (u k) := by
    intro k hk
    have e : f k = (pick k hk).choose := dif_pos hk
    rw [e]
    exact (pick k hk).choose_spec
  obtain ⟨i, j, ij, le, e⟩ := two_share rs f fun k hk => (hf k (by omega)).1
  obtain ⟨s, hs, h⟩ := mix i j ij (by omega)
  refine (same s).2 hs (f i) (hf i (by omega)).1 fun a ha => ?_
  rcases h a.1 with h | h <;> rw [h]
  · exact (hf i (by omega)).2 a ha
  · exact (hf j (by omega)).2 a (e ▸ ha)

/-! #### Numbers on plates -/

/-- The number that a row of plates shows. The plates weigh 1, 2, 4, 8 and so on. -/
def num : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + 2 * num n fun i => f i.succ

/-- The row of plates that shows the number `k`. -/
def bits (k : Nat) {n : Nat} (i : Fin n) : Bool := k.testBit i.val

theorem bits_zero (k : Nat) {n : Nat} : bits k (0 : Fin (n + 1)) = decide (k % 2 = 1) := by
  show k.testBit 0 = _
  rw [Nat.testBit_zero]

theorem bits_succ (k : Nat) {n : Nat} (i : Fin n) : bits k i.succ = bits (k / 2) i := by
  show k.testBit (i.val + 1) = _
  rw [Nat.testBit_succ]
  rfl

theorem num_bits : ∀ (n k : Nat), k < 2 ^ n → num n (bits k) = k
  | 0, k, h => by
    have : k < 1 := h
    show 0 = k
    omega
  | n + 1, k, h => by
    have e : (fun i : Fin n => bits k i.succ) = bits (k / 2) := funext (bits_succ k)
    have := Nat.pow_succ 2 n
    unfold num
    rw [e, num_bits n (k / 2) (by omega), bits_zero]
    by_cases c : k % 2 = 1 <;> simp [c] <;> omega

theorem num_lt : ∀ (n : Nat) (f : Fin n → Bool), num n f < 2 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, f => by
    have := num_lt n fun i => f i.succ
    have := Nat.pow_succ 2 n
    unfold num
    split <;> omega

theorem bits_num : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), bits (num n f) i = f i
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [bits_zero]
      unfold num
      cases f 0 <;> simp <;> omega
    · rw [bits_succ, ← bits_num n (fun i => f i.succ) i]
      congr 1
      rw [num]
      split <;> omega

/-- More plates show a larger number. -/
theorem num_mono (n : Nat) : ∀ {f g : Fin n → Bool}, (∀ i, f i = true → g i = true) →
    num n f ≤ num n g := by
  induction n with
  | zero => exact fun _ => Nat.le_refl _
  | succ n ih =>
    intro f g h
    have := ih (f := fun i => f i.succ) (g := fun i => g i.succ) fun i => h i.succ
    have a := h 0
    unfold num
    cases c : f 0
    · simp
      split <;> omega
    · rw [a c]
      simp
      omega

/-! #### Comparing two numbers -/

/-- The left row shows at most as much as the right row. -/
def AtMost (n : Nat) (s : Bool × Fin n → Bool) : Prop :=
  num n (fun i => s (true, i)) ≤ num n fun i => s (false, i)

def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem mem_fins : ∀ {n : Nat} (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases (List.mem_cons_self _ _) (fun i => ?_) i
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)

theorem weigh_append (w : I → Int) (s : I → Bool) (l' : List I) :
    ∀ l, weigh w s (l ++ l') = weigh w s l + weigh w s l'
  | [] => by simp [weigh]
  | i :: l => by
    show _ + weigh w s (l ++ l') = _ + weigh w s l + _
    rw [weigh_append w s l' l]
    omega

theorem weigh_map {J : Type} (w : I → Int) (s : I → Bool) (g : J → I) :
    ∀ l, weigh w s (l.map g) = weigh (fun j => w (g j)) (fun j => s (g j)) l
  | [] => rfl
  | j :: l => by
    show _ + weigh w s (l.map g) = _
    rw [weigh_map w s g l]
    rfl

theorem weigh_num : ∀ (n : Nat) (c : Int) (f : Fin n → Bool),
    weigh (fun i : Fin n => c * ((2 ^ i.val : Nat) : Int)) f (fins n) = c * (num n f : Int)
  | 0, c, _ => by simp [fins, weigh, num]
  | n + 1, c, f => by
    have e : (fun j : Fin n => c * ((2 ^ j.succ.val : Nat) : Int)) =
        fun j : Fin n => (c * 2) * ((2 ^ j.val : Nat) : Int) := by
      funext j
      rw [show j.succ.val = j.val + 1 from rfl, Nat.pow_succ, Nat.mul_comm, Int.ofNat_mul,
        Int.mul_assoc]
      rfl
    unfold fins weigh num
    rw [weigh_map, e, weigh_num n (c * 2), Int.ofNat_add, Int.ofNat_mul, Int.mul_add,
      ← Int.mul_assoc]
    cases f 0 <;> simp

/-- The seesaw with the weights 1, 2, 4, 8 on both sides. -/
def scales (n : Nat) : Balance (Bool × Fin n) where
  parts := (fins n).map (fun i => (true, i)) ++ (fins n).map fun i => (false, i)
  weight x := (if x.1 then 1 else -1) * ((2 ^ x.2.val : Nat) : Int)
  limit := 0

theorem scales_allow (n : Nat) (s : Bool × Fin n → Bool) : (scales n).Allows s ↔ AtMost n s := by
  unfold Balance.Allows AtMost scales
  simp only
  rw [weigh_append, weigh_map, weigh_map]
  have a := weigh_num n 1 fun i => s (true, i)
  have b := weigh_num n (-1) fun i => s (false, i)
  simp only [if_true] at a ⊢
  rw [a]
  simp only [Bool.false_eq_true, if_false]
  rw [b]
  omega

/-- The rod for the number `k` stops a left row that contains the plates of `k`, while the right row
has no plate outside `k - 1`. -/
def compareRod (n k : Nat) : Rod (Bool × Fin n) :=
  ((fins n).filter fun i => bits k i).map (fun i => ((true, i), true)) ++
    ((fins n).filter fun i => !bits (k - 1) i).map fun i => ((false, i), false)

theorem compareRod_iff {n k : Nat} {s : Bool × Fin n → Bool} : (compareRod n k).Forbids s ↔
    (∀ i, bits k i = true → s (true, i) = true) ∧
      ∀ i, s (false, i) = true → bits (k - 1) i = true := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exact h ((true, i), true) (List.mem_append_left _ (List.mem_map.2
        ⟨i, List.mem_filter.2 ⟨mem_fins i, hi⟩, rfl⟩))
    · cases c : bits (k - 1) i with
      | true => rfl
      | false =>
        have := h ((false, i), false) (List.mem_append_right _ (List.mem_map.2
          ⟨i, List.mem_filter.2 ⟨mem_fins i, by simp [c]⟩, rfl⟩))
        simp only at this
        rw [this] at hi
        exact absurd hi (by decide)
  · intro ⟨h, h'⟩ a ha
    rcases List.mem_append.1 ha with m | m
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      subst e
      exact h i (List.mem_filter.1 hi).2
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      subst e
      have c := (List.mem_filter.1 hi).2
      show s (false, i) = false
      cases d : s (false, i) with
      | false => rfl
      | true =>
        rw [h' i d] at c
        exact absurd c (by decide)

/-- A larger number always has a witness. -/
theorem witness : ∀ (n : Nat) (x y : Fin n → Bool), num n y < num n x → ∃ k, 0 < k ∧ k < 2 ^ n ∧
    (∀ i, bits k i = true → x i = true) ∧ ∀ i, y i = true → bits (k - 1) i = true
  | 0, _, _, h => absurd h (by simp [num])
  | n + 1, x, y, h => by
    have _pow := Nat.pow_succ 2 n
    by_cases c : num n (fun i => y i.succ) < num n fun i => x i.succ
    · obtain ⟨k, pos, lt, hx, hy⟩ := witness n _ _ c
      refine ⟨2 * k, by omega, by omega, fun i => ?_, fun i => ?_⟩
      · refine Fin.cases (fun h => ?_) (fun i h => ?_) i
        · rw [bits_zero] at h
          exact absurd (of_decide_eq_true h) (by omega)
        · rw [bits_succ, show 2 * k / 2 = k by omega] at h
          exact hx i h
      · refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
        · rw [bits_zero]
          exact decide_eq_true (by omega)
        · rw [bits_succ, show (2 * k - 1) / 2 = k - 1 by omega]
          exact hy i h
    · have lt := num_lt (n + 1) x
      have hx := bits_num (n + 1) x
      have hy := bits_num (n + 1) y
      have e : num (n + 1) y = num (n + 1) x - 1 := by
        have small : (if x 0 then 1 else 0 : Nat) ≤ 1 := by split <;> decide
        unfold num at h ⊢
        omega
      refine ⟨num (n + 1) x, Nat.lt_of_le_of_lt (Nat.zero_le _) h, lt, fun i h => ?_, fun i h => ?_⟩
      · rwa [hx] at h
      · rw [← e, hy]
        exact h

/-- **One seesaw does the work of `2 ^ n - 1` rods.** Two rows of `n` plates show two numbers, and
the left one shall be at most the right one. One balance does this. Rods do it too, `2 ^ n - 1` of
them, and with fewer rods it is impossible, however many plates a rod looks at. No hidden pieces
are allowed here. -/
theorem compare (n : Nat) :
    (∃ b : Balance (Bool × Fin n), ∀ s, b.Allows s ↔ AtMost n s) ∧
    (∃ rs : List (Rod (Bool × Fin n)), rs.length = 2 ^ n - 1 ∧
      ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ AtMost n s) ∧
    ∀ rs : List (Rod (Bool × Fin n)), (∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ AtMost n s) →
      2 ^ n - 1 ≤ rs.length := by
  refine ⟨⟨scales n, scales_allow n⟩, ⟨(List.range (2 ^ n - 1)).map fun k => compareRod n (k + 1),
    by rw [List.length_map, List.length_range], fun s => ⟨fun h => ?_, fun h r hr f => ?_⟩⟩,
    fun rs same => ?_⟩
  · apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k, pos, hk, hx, hy⟩ := witness n _ _ lt
    refine h (compareRod n k) (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩)
      (compareRod_iff.2 ⟨hx, hy⟩)
    rw [show k - 1 + 1 = k by omega]
  · obtain ⟨k, hk, e⟩ := List.mem_map.1 hr
    have hk := List.mem_range.1 hk
    subst e
    obtain ⟨hx, hy⟩ := compareRod_iff.1 f
    have a := num_mono n hx
    have b := num_mono n hy
    rw [num_bits n _ (by omega)] at a b
    unfold AtMost at h
    omega
  · let u : Nat → Bool × Fin n → Bool := fun k x => if x.1 then bits (k + 1) x.2 else bits k x.2
    refine rods_needed rs same u (fun k hk h => ?_) fun i j ij hj => ?_
    · have h : num n (fun i => bits (k + 1) i) ≤ num n fun i => bits k i := h
      rw [num_bits n _ (by omega), num_bits n _ (by omega)] at h
      omega
    · refine ⟨fun x => if x.1 then bits (i + 1) x.2 && bits (j + 1) x.2
        else bits i x.2 || bits j x.2, ?_, ?_⟩
      · have a : num n (fun x => bits (i + 1) x && bits (j + 1) x) ≤ num n (bits (i + 1)) :=
          num_mono n fun x h => ((Bool.and_eq_true _ _).mp h).1
        have b : num n (bits j) ≤ num n fun x => bits i x || bits j x :=
          num_mono n fun x h => by rw [h, Bool.or_true]
        rw [num_bits n _ (by omega)] at a b
        exact Nat.le_trans a (Nat.le_trans (by omega) b)
      · intro ⟨r, x⟩
        cases r
        · show (bits i x || bits j x) = bits i x ∨ (bits i x || bits j x) = bits j x
          cases bits i x <;> cases bits j x <;> decide
        · show (bits (i + 1) x && bits (j + 1) x) = bits (i + 1) x ∨
            (bits (i + 1) x && bits (j + 1) x) = bits (j + 1) x
          cases bits (i + 1) x <;> cases bits (j + 1) x <;> decide

/-! #### An even number of plates -/

/-- The number of plates that are on is odd. -/
def odd : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (odd n fun i => f i.succ)

/-- One plate is moved. -/
def flip {n : Nat} (i : Fin n) (f : Fin n → Bool) (x : Fin n) : Bool := if x = i then !f x else f x

theorem odd_flip : ∀ {n : Nat} (i : Fin n) (f : Fin n → Bool), odd n (flip i f) = !odd n f
  | 0, i, _ => i.elim0
  | n + 1, i, f => by
    refine Fin.cases ?_ (fun i => ?_) i
    · have e : (fun j : Fin n => flip 0 f j.succ) = fun j => f j.succ :=
        funext fun j => if_neg (Fin.succ_ne_zero j)
      unfold odd
      rw [e, show flip 0 f 0 = !f 0 from if_pos rfl]
      cases f 0 <;> cases odd n (fun j => f j.succ) <;> rfl
    · have e : (fun j : Fin n => flip i.succ f j.succ) = flip i fun j => f j.succ := by
        funext j
        unfold flip
        by_cases h : j = i
        · rw [if_pos h, if_pos (congrArg Fin.succ h)]
        · rw [if_neg h, if_neg fun e => h (Fin.succ_inj.1 e)]
      unfold odd
      rw [e, odd_flip i, show flip i.succ f 0 = f 0 from if_neg (Fin.succ_ne_zero i).symm]
      cases f 0 <;> cases odd n (fun j => f j.succ) <;> rfl

/-- The `k`-th setting with an odd number. The first plate is put where it makes the number odd. -/
def oddOne (n k : Nat) : Fin (n + 1) → Bool := Fin.cases (!odd n (bits k)) (bits k)

theorem oddOne_odd (n k : Nat) : odd (n + 1) (oddOne n k) = true := by
  show xor (!odd n (bits k)) (odd n (bits k)) = true
  cases odd n (bits k) <;> rfl

/-- A rod that forbids a single setting. -/
def single {n : Nat} (f : Fin n → Bool) : Rod (Fin n) := (fins n).map fun i => (i, f i)

theorem single_iff {n : Nat} {f s : Fin n → Bool} : (single f).Forbids s ↔ s = f := by
  constructor
  · exact fun h => funext fun i => h (i, f i) (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
  · rintro rfl a ha
    obtain ⟨i, _, e⟩ := List.mem_map.1 ha
    subst e
    rfl

/-- **For an even number a seesaw is no better than a rod.** An even number of `n + 1` plates shall
be on. Then `2 ^ n` balances are needed when all of them have to allow the setting. And `2 ^ n` rods
are enough. -/
theorem even_rule (n : Nat) :
    (∀ bs : List (Balance (Fin (n + 1))),
      (∀ s, (∀ b, b ∈ bs → b.Allows s) ↔ odd (n + 1) s = false) → 2 ^ n ≤ bs.length) ∧
    ∃ rs : List (Rod (Fin (n + 1))), rs.length = 2 ^ n ∧
      ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ odd (n + 1) s = false := by
  refine ⟨fun bs same => balances_needed bs same (oddOne n)
    (fun k _ h => by rw [oddOne_odd] at h; exact absurd h (by decide)) fun i j ij hj => ?_,
    (List.range (2 ^ n)).map fun k => single (oddOne n k),
    by rw [List.length_map, List.length_range], fun s => ⟨fun h => ?_, fun h r hr f => ?_⟩⟩
  · -- The two settings differ at some plate. That plate is moved in both.
    obtain ⟨x, hx⟩ : ∃ x : Fin n, bits i x ≠ bits j x := by
      apply Classical.byContradiction
      intro no
      have e : (bits i : Fin n → Bool) = bits j :=
        funext fun x => Classical.byContradiction fun h => no ⟨x, h⟩
      have a := num_bits n i (by omega)
      rw [e, num_bits n j hj] at a
      omega
    have hx : oddOne n i x.succ ≠ oddOne n j x.succ := hx
    refine ⟨flip x.succ (oddOne n i), flip x.succ (oddOne n j), by rw [odd_flip, oddOne_odd]; rfl,
      by rw [odd_flip, oddOne_odd]; rfl, fun y => ?_⟩
    unfold flip
    by_cases h : y = x.succ
    · subst h
      rw [if_pos rfl, if_pos rfl]
      right
      revert hx
      cases oddOne n i x.succ <;> cases oddOne n j x.succ <;> decide
    · rw [if_neg h, if_neg h]
      exact .inl ⟨rfl, rfl⟩
  · cases c : odd (n + 1) s with
    | false => rfl
    | true =>
      exfalso
      have tail : (fun i : Fin n => s i.succ) = bits (num n fun i => s i.succ) :=
        funext fun i => (bits_num n (fun i : Fin n => s i.succ) i).symm
      refine h _ (List.mem_map.2 ⟨num n fun i => s i.succ, List.mem_range.2 (num_lt n _), rfl⟩)
        (single_iff.2 (funext fun i => ?_))
      refine Fin.cases ?_ (fun i => ?_) i
      · show s 0 = !odd n (bits _)
        rw [← tail]
        unfold odd at c
        revert c
        cases s 0 <;> cases odd n (fun i => s i.succ) <;> decide
      · exact (bits_num n (fun i : Fin n => s i.succ) i).symm
  · obtain ⟨k, _, e⟩ := List.mem_map.1 hr
    subst e
    rw [single_iff.1 f, oddOne_odd] at h
    exact absurd h (by decide)

/-! ### A beam with a dead zone -/

section beam
variable {W : Type} (touch : W → W → Prop) (load : W → Int) (low high : Int)

/-- Where the beam comes to rest. It falls to the left (`true`) when the load is at least `high` and
to the right when it is below `low`. In between it stays where it was. -/
def rest (d : Int) (before : Bool) : Bool :=
  if high ≤ d then true else if d < low then false else before

/-- A beam with its weights. The player moves the weights by steps of `touch`. The beam then falls
at once. States in which the beam would still fall are left out. Everything can be seen. -/
def beam : Mech (W × Bool) where
  State := { s : W × Bool // rest low high (load s.1) s.2 = s.2 }
  step s t := touch s.1.1 t.1.1 ∧ t.1.2 = rest low high (load t.1.1) s.1.2
  look s := s.1

/-- The load is too small to move the beam either way. -/
def Dead (x : W) : Prop := low ≤ load x ∧ load x < high

/-- **When a beam is one-way.** The weights themselves can be moved both ways. Then every step of
the beam can be taken back exactly when no single step of the player leads out of the dead zone. -/
theorem beam_fair (sym : ∀ x y, touch x y → touch y x) :
    (beam touch load low high).Fair ↔
      ∀ x y, touch x y → Dead load low high x → Dead load low high y := by
  have keep : ∀ x b, Dead load low high x → rest low high (load x) b = b := by
    intro x b ⟨h, h'⟩
    unfold rest
    rw [if_neg (by omega), if_neg (by omega)]
  have firm : ∀ x b c, ¬ Dead load low high x →
      rest low high (load x) b = rest low high (load x) c := by
    intro x b c h
    unfold Dead at h
    unfold rest
    by_cases a : high ≤ load x
    · rw [if_pos a, if_pos a]
    · rw [if_neg a, if_neg a, if_pos (by omega), if_pos (by omega)]
  constructor
  · intro fair x y t dx
    apply Classical.byContradiction
    intro dy
    -- Before the step the beam lies on the side to which it will not fall.
    let c := rest low high (load y) true
    have back := fair ⟨(x, !c), keep x _ dx⟩
      ⟨(y, c), firm y _ _ dy⟩ ⟨t, firm y _ _ dy⟩
    have e : (!c) = rest low high (load x) c := back.2
    rw [keep x _ dx] at e
    revert e
    cases c <;> decide
  · intro stay ⟨⟨x, b⟩, hx⟩ ⟨⟨y, c⟩, hy⟩ ⟨t, e⟩
    refine ⟨sym _ _ t, ?_⟩
    show b = rest low high (load x) c
    have hx : rest low high (load x) b = b := hx
    have e : c = rest low high (load y) b := e
    by_cases dx : Dead load low high x
    · rw [keep y _ (stay x y t dx)] at e
      rw [keep x _ dx, e]
    · rw [firm x c b dx, hx]

/-- **Without a dead zone the beam has no memory.** It lies to the left exactly when the load is at
least `low`, and every step can be taken back. -/
theorem no_memory (sym : ∀ x y, touch x y → touch y x) :
    (beam touch load low low).Fair ∧
      ∀ s : (beam touch load low low).State, (s.1.2 = true ↔ low ≤ load s.1.1) := by
  refine ⟨(beam_fair touch load low low sym).2
    fun x y _ h => absurd h.1 (Int.not_le.2 h.2), fun ⟨⟨x, b⟩, h⟩ => ?_⟩
  have h : rest low low (load x) b = b := h
  show b = true ↔ low ≤ load x
  unfold rest at h
  by_cases c : low ≤ load x
  · rw [if_pos c] at h
    exact ⟨fun _ => c, fun _ => h.symm⟩
  · rw [if_neg c, if_pos (by omega)] at h
    rw [← h]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h c⟩

/-- With finitely many settings of the weights a beam is like a finite mechanism. -/
theorem beam_small (weights : Listed W) : (beam touch load low high).Small :=
  ⟨_, ⟨listedOf ((weights.all).bind fun x => [(x, true), (x, false)]) fun ⟨x, b⟩ _ => by
    rw [List.mem_bind]
    exact ⟨x, weights.complete x, by cases b <;> simp⟩⟩, .refl _⟩

end beam

/-- The places of one weight of the player. -/
inductive Spot | left | table | right
  deriving DecidableEq

/-- The weight is carried between the table and a pan. -/
def carried (x y : Spot) : Prop := x ≠ y ∧ (x = .table ∨ y = .table)

def pull : Spot → Int
  | .left => 1
  | .table => 0
  | .right => -1

/-- One weight and a beam that stays while the load is zero. -/
def rocker : Mech (Spot × Bool) := beam carried pull 0 1

/-- **One beam and one weight are a latch.** The moves are exactly these. From the table the weight
goes to the left pan and then the beam lies to the left. It goes to the right pan and then the beam
lies to the right. Taken back to the table it leaves the beam as it is. So the beam leaves the left
only through the weight in the right pan. -/
theorem rocker_moves (s t : rocker.State) : rocker.step s t ↔
    (s.1.1 = .table ∧ (t.1 = (.left, true) ∨ t.1 = (.right, false))) ∨
      (s.1.1 ≠ .table ∧ t.1 = (.table, s.1.2)) := by
  obtain ⟨⟨x, b⟩, hx⟩ := s
  obtain ⟨⟨y, c⟩, hy⟩ := t
  show (carried x y ∧ c = rest 0 1 (pull y) b) ↔ (x = .table ∧ ((y, c) = _ ∨ (y, c) = _)) ∨
    (x ≠ .table ∧ (y, c) = (.table, b))
  unfold carried
  cases x <;> cases y <;> cases b <;> cases c <;> decide

/-- A latch is not reversible. -/
theorem rocker_one_way : ¬ rocker.Fair := by
  intro fair
  have h := (beam_fair carried pull 0 1 (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)).1 fair
    .table .left ⟨by decide, .inl rfl⟩ ⟨by decide, by decide⟩
  exact absurd h.2 (by decide)

end WeighPour

#print axioms WeighPour.balances_needed
#print axioms WeighPour.rods_needed
#print axioms WeighPour.compare
#print axioms WeighPour.even_rule
#print axioms WeighPour.beam_fair
#print axioms WeighPour.no_memory
#print axioms WeighPour.beam_small
#print axioms WeighPour.rocker_moves
#print axioms WeighPour.rocker_one_way
