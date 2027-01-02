-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The counting core of research/travel/frame_exact.md, Step 3.

Discs grow in whole steps around charges and merge. A disc with nonzero charge
pays `G (t+1) - G t` when it grows from radius `t` to `t+1`. Here `G` is
concave and `G 0 = 0`. Merging adds radii, charges and payments. Then at level
`t` the payments add up to at least those of full pieces of size `t` and one
remainder. The last theorem bounds the payments of one disc that grows to
radius `n` and may skip some radii by jumps.

Every statement about `G` here is a linear inequality with whole coefficients
between its values on a grid. Spheres, areas, flows and the limit of fine
grids are not covered.
-/
namespace DiscPieces

/-- Starts at zero, and later steps gain no more than earlier ones. -/
structure Concave (G : Nat → Int) : Prop where
  zero : G 0 = 0
  step : ∀ n, G (n+2) - G (n+1) ≤ G (n+1) - G n

variable {G : Nat → Int}

theorem Concave.slope (h : Concave G) (a k : Nat) :
    G (a+k+1) - G (a+k) ≤ G (a+1) - G a := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    have := h.step (a+k)
    have e1 : a + (k+1) + 1 = a + k + 2 := by omega
    have e2 : a + (k+1) = a + k + 1 := by omega
    rw [e1, e2]; omega

/-- The same increase of radius pays less at a larger radius. -/
theorem Concave.shift (h : Concave G) (a k c : Nat) :
    G (a+k+c) - G (a+k) ≤ G (a+c) - G a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have := h.slope (a+c) k
    have e1 : a + k + (c+1) = a + c + k + 1 := by omega
    have e2 : a + k + c = a + c + k := by omega
    have e3 : a + (c+1) = a + c + 1 := by omega
    rw [e1, e3]; rw [e2] at ih; omega

theorem Concave.sub (h : Concave G) (x y : Nat) : G (x+y) ≤ G x + G y := by
  have := h.shift 0 x y
  have z := h.zero
  simp only [Nat.zero_add] at this
  omega

/-- Full pieces of size `t` and one remainder. -/
def least (G : Nat → Int) (t l : Nat) : Int := (l / t : Nat) * G t + G (l % t)

theorem least_zero (h : Concave G) (t : Nat) : least G t 0 = 0 := by
  simp [least, h.zero]

theorem div_mod {t l q r : Nat} (hr : r < t) (e : l = r + t * q) :
    l / t = q ∧ l % t = r := by
  subst e
  have ht : 0 < t := by omega
  rw [Nat.add_mul_div_left _ _ ht, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem le_of_eq {a b : Int} (e : a = b) : a ≤ b := e ▸ Int.le_refl _

/-- One more piece of size at most `t`. -/
theorem least_add (h : Concave G) {t y : Nat} (ht : 0 < t) (hy : y ≤ t) (l : Nat) :
    least G t (l+y) ≤ least G t l + G y := by
  have hr := Nat.mod_lt l ht
  have hl := Nat.div_add_mod l t
  have hm : t * (l / t + 1) = t * (l / t) + t := Nat.mul_succ _ _
  by_cases c : l % t + y < t
  · have q : (l+y) / t = l / t ∧ (l+y) % t = l % t + y :=
      div_mod c (by omega)
    have := h.sub (l % t) y
    unfold least; rw [q.1, q.2]; omega
  · have q : (l+y) / t = l / t + 1 ∧ (l+y) % t = l % t + y - t :=
      div_mod (by omega) (by omega)
    have s := h.shift (l % t + y - t) (t - y) (t - l % t)
    have e1 : l % t + y - t + (t - y) + (t - l % t) = t + (l % t - l % t) := by omega
    have e2 : l % t + y - t + (t - y) = l % t := by omega
    have e3 : l % t + y - t + (t - l % t) = y := by omega
    rw [e1, e2, e3, Nat.sub_self, Nat.add_zero] at s
    unfold least; rw [q.1, q.2, Int.ofNat_add, Int.add_mul]
    simp only [Int.Nat.cast_ofNat_Int, Int.one_mul]
    omega

/-- Total payment of a list of pieces. -/
def pay (G : Nat → Int) : List Nat → Int
  | [] => 0
  | y :: ys => G y + pay G ys

def total : List Nat → Nat
  | [] => 0
  | y :: ys => y + total ys

theorem pay_append (xs ys : List Nat) : pay G (xs ++ ys) = pay G xs + pay G ys := by
  induction xs with
  | nil => simp [pay]
  | cons x xs ih =>
    show G x + pay G (xs ++ ys) = _
    rw [ih]; simp only [pay]; omega

theorem total_append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    show x + total (xs ++ ys) = _
    rw [ih]; simp only [total]; omega

theorem pay_add (h : Concave G) {t : Nat} (ht : 0 < t) (ys : List Nat)
    (hy : ∀ y ∈ ys, y ≤ t) (l : Nat) :
    least G t (l + total ys) ≤ least G t l + pay G ys := by
  induction ys generalizing l with
  | nil => exact le_of_eq (by simp [total, pay])
  | cons y ys ih =>
    have a := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (l + y)
    have b := least_add h ht (hy y (List.mem_cons_self _ _)) l
    simp only [total, pay]; rw [← Nat.add_assoc]; omega

/-- Among all ways to cut `total ys` into pieces of size at most `t`, full
pieces and one remainder pay least. -/
theorem pieces (h : Concave G) {t : Nat} (ht : 0 < t) (ys : List Nat)
    (hy : ∀ y ∈ ys, y ≤ t) : least G t (total ys) ≤ pay G ys := by
  have := pay_add h ht ys hy 0
  rw [least_zero h, Nat.zero_add] at this; omega

theorem one_piece (h : Concave G) (ys : List Nat) : G (total ys) ≤ pay G ys := by
  induction ys with
  | nil => exact le_of_eq h.zero
  | cons y ys ih =>
    have := h.sub y (total ys)
    simp only [total, pay]; omega

/-- Allowing larger pieces can only lower the least payment. -/
theorem least_level (h : Concave G) {s t : Nat} (hs : 0 < s) (st : s ≤ t) (l : Nat) :
    least G t l ≤ least G s l := by
  have hr := Nat.mod_lt l hs
  have T : ∀ n, total (List.replicate n s ++ [l % s]) = s * n + l % s := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have e : s * (n+1) = s * n + s := Nat.mul_succ s n
      show s + total (List.replicate n s ++ [l % s]) = _
      rw [ih, e]; omega
  have P : ∀ n : Nat, pay G (List.replicate n s ++ [l % s]) = (n : Int) * G s + G (l % s) := by
    intro n
    induction n with
    | zero => simp [pay]
    | succ n ih =>
      have e : ((n+1 : Nat) : Int) * G s = (n : Int) * G s + G s := by
        rw [Int.ofNat_add, Int.add_mul]; simp
      show G s + pay G (List.replicate n s ++ [l % s]) = _
      rw [ih, e]; omega
  have := pieces h (Nat.lt_of_lt_of_le hs st) (List.replicate (l / s) s ++ [l % s]) (by
    intro y hy
    rcases List.mem_append.1 hy with a | a
    · rw [List.eq_of_mem_replicate a]; exact st
    · rw [List.mem_singleton.1 a]; omega)
  rw [T, P, Nat.div_add_mod] at this
  exact this

/-- Radius, charge and payment so far. -/
structure Disc where
  r : Nat
  q : Int
  p : Int

def join (a b : Disc) : Disc := ⟨a.r + b.r, a.q + b.q, a.p + b.p⟩

/-- Discs of nonzero charge and radius exactly `t` grow by one step. -/
def lift (G : Nat → Int) (t : Nat) (d : Disc) : Disc :=
  if d.q ≠ 0 ∧ d.r = t then ⟨t+1, d.q, d.p + (G (t+1) - G t)⟩ else d

/-- Everything that growing and merging can produce at level `t`. -/
inductive Reach (G : Nat → Int) : Nat → List Disc → Prop
  | start (l) : (∀ d ∈ l, d.r = 0 ∧ d.p = 0) → Reach G 0 l
  | order {t l k} : Reach G t l → l.Perm k → Reach G t k
  | merge {t a b l} : Reach G t (a :: b :: l) → Reach G t (join a b :: l)
  | grow {t l} : Reach G t l → Reach G (t+1) (l.map (lift G t))

def Good (G : Nat → Int) (t : Nat) (d : Disc) : Prop :=
  (∃ ys, (∀ y ∈ ys, y ≤ t) ∧ total ys = d.r ∧ pay G ys ≤ d.p) ∧ (d.q ≠ 0 → t ≤ d.r)

theorem Good.join {t : Nat} {a b : Disc} (ha : Good G t a) (hb : Good G t b) :
    Good G t (join a b) := by
  obtain ⟨⟨xs, x1, x2, x3⟩, x4⟩ := ha
  obtain ⟨⟨ys, y1, y2, y3⟩, y4⟩ := hb
  refine ⟨⟨xs ++ ys, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with c | c
    · exact x1 y c
    · exact y1 y c
  · rw [total_append]; simp only [DiscPieces.join]; omega
  · rw [pay_append]; simp only [DiscPieces.join]; omega
  · intro hq
    simp only [DiscPieces.join] at hq ⊢
    by_cases c : a.q = 0
    · have := y4 (by omega)
      omega
    · have := x4 c
      omega

theorem Good.lift (h : Concave G) {t : Nat} {d : Disc} (hd : Good G t d) :
    Good G (t+1) (lift G t d) := by
  obtain ⟨⟨ys, y1, y2, y3⟩, y4⟩ := hd
  unfold DiscPieces.lift
  by_cases c : d.q ≠ 0 ∧ d.r = t
  · rw [if_pos c]
    have := one_piece h ys
    rw [y2, c.2] at this
    exact ⟨⟨[t+1], by simp, by simp [total], by simp only [pay]; omega⟩,
      fun _ => Nat.le_refl _⟩
  · rw [if_neg c]
    refine ⟨⟨ys, fun y hy => Nat.le_succ_of_le (y1 y hy), y2, y3⟩, fun hq => ?_⟩
    have := y4 hq
    have : d.r ≠ t := fun e => c ⟨hq, e⟩
    omega

theorem Reach.good (h : Concave G) {t : Nat} {l : List Disc} (hl : Reach G t l) :
    ∀ d ∈ l, Good G t d := by
  induction hl with
  | start l h0 =>
    intro d hd
    have := h0 d hd
    exact ⟨⟨[], by simp, by simp [total, this.1], by simp [pay, this.2]⟩,
      fun _ => Nat.zero_le _⟩
  | order _ p ih => exact fun d hd => ih d (p.mem_iff.2 hd)
  | merge _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with e | hd
    · rw [e]
      exact (ih _ (by simp)).join (ih _ (by simp))
    · exact ih d (by simp [hd])
  | grow _ ih =>
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact (ih e he).lift h

def radii : List Disc → Nat
  | [] => 0
  | d :: l => d.r + radii l

def paid : List Disc → Int
  | [] => 0
  | d :: l => d.p + paid l

/-- At level `t` all discs together have paid at least full pieces of size `t`
and one remainder, cut from the sum of all radii. -/
theorem paid_least (h : Concave G) {t : Nat} (ht : 0 < t) {l : List Disc}
    (hl : Reach G t l) : least G t (radii l) ≤ paid l := by
  have key : ∀ (l : List Disc), (∀ d ∈ l, Good G t d) → ∀ x,
      least G t (x + radii l) ≤ least G t x + paid l := by
    intro l
    induction l with
    | nil => intro _ x; exact le_of_eq (by simp [radii, paid])
    | cons d l ih =>
      intro hg x
      obtain ⟨⟨ys, y1, y2, y3⟩, _⟩ := hg d (by simp)
      have a := ih (fun e he => hg e (by simp [he])) (x + d.r)
      have b := pay_add h ht ys y1 x
      rw [y2] at b
      simp only [radii, paid]; rw [← Nat.add_assoc]; omega
  have := key l (hl.good h) 0
  rw [least_zero h, Nat.zero_add] at this; omega

/-- While two discs carry charge, the radii add up to at least twice the level. -/
theorem two_live (h : Concave G) {t : Nat} {a b : Disc} {l : List Disc}
    (hl : Reach G t (a :: b :: l)) (ha : a.q ≠ 0) (hb : b.q ≠ 0) :
    2 * t ≤ radii (a :: b :: l) := by
  have x := (hl.good h a (by simp)).2 ha
  have y := (hl.good h b (by simp)).2 hb
  simp only [radii]; omega

/-- With two charged discs and radii adding up to `2 * s`, at least two pieces
of size `s` have been paid. This is the bound used in the first case. -/
theorem paid_two (h : Concave G) {t s : Nat} (ht : 0 < t) {a b : Disc} {l : List Disc}
    (hl : Reach G t (a :: b :: l)) (ha : a.q ≠ 0) (hb : b.q ≠ 0)
    (hs : radii (a :: b :: l) = 2 * s) : 2 * G s ≤ paid (a :: b :: l) := by
  have x := two_live h hl ha hb
  have y := paid_least h ht hl
  have z := least_level h ht (show t ≤ s by omega) (2 * s)
  have e1 : 2 * s / s = 2 := Nat.mul_div_cancel _ (by omega)
  have e2 : 2 * s % s = 0 := Nat.mul_mod_left _ _
  rw [hs] at y
  rw [least, e1, e2, h.zero] at z
  have : ((2 : Nat) : Int) * G s = 2 * G s := rfl
  omega

/-- Payments of the radii below `n` that are really grown through. -/
def grown (S : Nat → Bool) (k : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => grown S k n + if S n then k n else 0

/-- How many radii below `n` are skipped. -/
def skipped (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => skipped S n + if S n then 0 else 1

/-- Sum of `k` over `n` consecutive radii starting at `m`. -/
def run (k : Nat → Int) (m : Nat) : Nat → Int
  | 0 => 0
  | n+1 => run k m n + k (m+n)

theorem run_shift {k : Nat → Int} (hk : ∀ n, k (n+1) ≤ k n) (m n : Nat) :
    run k (m+1) n ≤ run k m n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have := hk (m+n)
    have e : m + 1 + n = m + n + 1 := by omega
    simp only [run, e]; omega

theorem run_mono {k : Nat → Int} (hk : ∀ n, k (n+1) ≤ k n) (m c n : Nat) :
    run k (m+c) n ≤ run k m n := by
  induction c with
  | zero => exact Int.le_refl _
  | succ c ih => exact Int.le_trans (run_shift hk (m+c) n) ih

theorem skipped_le (S : Nat → Bool) (n : Nat) : skipped S n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [skipped]; split <;> omega

/-- If the rate `k` falls with the radius, skipping the first radii is cheapest. -/
theorem jumps {k : Nat → Int} (hk : ∀ n, k (n+1) ≤ k n) (S : Nat → Bool) (n : Nat) :
    run k (skipped S n) (n - skipped S n) ≤ grown S k n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have le := skipped_le S n
    by_cases c : S n = true
    · have e : n + 1 - skipped S n = (n - skipped S n) + 1 := by omega
      have f : skipped S n + (n - skipped S n) = n := by omega
      simp only [skipped, grown, c, if_true, Nat.add_zero, e, run, f]; omega
    · have e : n + 1 - (skipped S n + 1) = n - skipped S n := by omega
      have := run_shift hk (skipped S n) (n - skipped S n)
      simp only [skipped, grown, c, if_false, e]
      simp; omega

end DiscPieces
