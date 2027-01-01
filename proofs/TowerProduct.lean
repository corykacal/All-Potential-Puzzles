import Init

/-!
Global accounting for the pair/triple tower theorem.

Inputs are local inequalities for squared energies (the sums of squares
of the current path counts). TowerNorm proves the central numerical
estimates. Here a step may instead be supplied in reversed orientation,
including the final contraction to the scalar count. The caller must
justify those estimates, the decomposition into segments at singleton
layers, and the count and state inequalities for the original language.

All comparisons below are on naturals with denominators cleared.
-/

namespace TowerProduct

variable {d h p q x y z u v w k : Nat}

/-- d commands, exponent p for the squared B factor, exponent q for
the saving 199/200. A block carries input energy x to output energy y. -/
def Energy (d p q x y : Nat) :=
  y * 200^q * 20^p ≤ 199^q * 2^d * 27^p * x

theorem Energy.chain {a b c : Nat} (first : Energy d p q x y)
    (second : Energy a b c y z) : Energy (d+a) (p+b) (q+c) x z := by
  unfold Energy at *
  have h := Nat.le_trans (Nat.mul_le_mul_right (200^q * 20^p) second)
    (by
      rw [Nat.mul_assoc _ y _, ← Nat.mul_assoc y]
      exact Nat.mul_le_mul_left _ first)
  simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- One or two transitions at a segment boundary. u is the width
where the group meets the interior. h counts the extra states strictly
inside this boundary group, excluding that common layer. -/
inductive End : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | single {x y : Nat} (bound : y ≤ 2*x) : End 2 1 0 0 x y
  | paired {r u x y : Nat} (large : 3 ≤ r) (width : 2 ≤ u)
      (bound : Energy 2 (2*r+u-5) 4 x y) : End u 2 (r-1) 4 x y

theorem End.pack (e : End u d h q x y) :
    2*d ≤ q+2 ∧ ∃ p, p+d+1 = 2*h+u ∧ Energy d p q x y := by
  cases e with
  | single bound => exact ⟨by decide, 0, by decide, by simpa [Energy] using bound⟩
  | paired large width bound => exact ⟨by decide, _, by omega, bound⟩

/-- An inner sequence including both boundary layers. The zero-step
case is the shared layer of two adjoining endpoint groups. h counts
each layer's width minus one, including the shared layer just once. -/
inductive Inside : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | stay {u x : Nat} (width : 2 ≤ u) : Inside u u 0 (u-1) x x
  | step {u v w d h x y z : Nat} (path : Inside u v d h x y) (width : 2 ≤ w)
      (bound : Energy 1 (v+w-3) 2 y z) : Inside u w (d+1) (h+(w-1)) x z

theorem Inside.pack (path : Inside u v d h x y) :
    2 ≤ v ∧ ∃ p, p+d+u+v = 2*h+2 ∧ Energy d p (2*d) x y := by
  induction path with
  | stay width => exact ⟨width, 0, by omega, by simp [Energy]⟩
  | step _ width bound ih =>
    obtain ⟨hv, p, hp, chain⟩ := ih
    have product := chain.chain bound
    rw [← Nat.mul_succ 2] at product
    exact ⟨width, _, by omega, product⟩

/-- The integer comparison with an optional extra exponent for stability. -/
def Score (d h k q : Nat) :=
  9^d * 4^h * k^10 * 200^(5*q) ≤ 64^d * 81^h * 199^(5*q)

def Tight (d h k : Nat) := 9^d * 4^h * k^10 = 64^d * 81^h

private theorem rotate (a b c : Nat) : (a^b)^c = (a^c)^b := by
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

private theorem fifth (e : Energy d p q 1 (k^2)) :
    k^10 * 200^(5*q) * 2^p ≤ 199^(5*q) * 32^d * 9^p := by
  unfold Energy at e
  rw [Nat.mul_one] at e
  have f := Nat.pow_le_pow_left e 5
  simp only [Nat.mul_pow] at f
  rw [← Nat.pow_mul k, ← Nat.pow_mul 200, ← Nat.pow_mul 199, Nat.mul_comm q,
    rotate 2 d, rotate 20 p, rotate 27 p] at f
  have b := Nat.pow_le_pow_left (show 2*27^5 ≤ 9*20^5 by decide) p
  rw [Nat.mul_pow, Nat.mul_pow] at b
  have head := Nat.mul_le_mul_left (2^p) f
  have tail := Nat.mul_le_mul_left (199^(5*q) * 32^d) b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (20^5)^p from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc _ (9^p), Nat.mul_comm _ ((20^5)^p)] at tail
  apply Nat.le_trans _ tail
  rw [show 2*5 = 10 by decide, show 2^5 = 32 by decide] at head
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using head

theorem energy_score (width : p+d = 2*h) (e : Energy d p q 1 (k^2)) :
    Score d h k q := by
  have f := Nat.mul_le_mul_right (2^d * 9^d) (fifth e)
  have h2 : 4^h = 2^p * 2^d := by
    rw [← Nat.pow_add, width, Nat.pow_mul]
  have h9 : 81^h = 9^p * 9^d := by
    rw [← Nat.pow_add, width, Nat.pow_mul]
  have h64 : 64^d = 32^d * 2^d := by rw [← Nat.mul_pow]
  unfold Score
  rw [h2, h9, h64]
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using f

theorem Score.join {a b c r : Nat} (s : Score d h k q) (t : Score a b c r) :
    Score (d+a) (h+b) (k*c) (q+r) := by
  unfold Score at *
  rw [Nat.mul_add 5]
  simpa only [Nat.pow_add, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using Nat.mul_le_mul s t

theorem Score.weaken {r : Nat} (s : Score d h k q) (small : r ≤ q) :
    Score d h k r := by
  have e : 5*q = 5*r + 5*(q-r) := by omega
  unfold Score at s ⊢
  rw [e, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at s
  have n := Nat.le_trans s (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show 199 ≤ 200 by decide) (5*(q-r))))
  rw [Nat.mul_comm _ (200^_), Nat.mul_comm _ (200^(5*(q-r)))] at n
  exact Nat.le_of_mul_le_mul_left n (Nat.pow_pos (by decide))

/-- Long segments save at every command except possibly one at each
end. A loss exponent equal to the segment length is therefore safe. -/
theorem long_score {a b c i j l : Nat} (first : End u a b c 1 x)
    (inside : Inside u v d h x y) (last : End v i j l y (k^2))
    (long : 4 ≤ a+d+i) : Score (a+d+i) (b+h+j) k (a+d+i) := by
  obtain ⟨hc, p₁, hp₁, f⟩ := first.pack
  obtain ⟨_, p₂, hp₂, m⟩ := inside.pack
  obtain ⟨hl, p₃, hp₃, t⟩ := last.pack
  have bound := (f.chain m).chain t
  exact (energy_score (by omega) bound).weaken (by omega)

structure Block where
  steps : Nat
  extra : Nat
  count : Nat
  deriving DecidableEq

def pair : Block := ⟨2, 1, 2⟩
def triple : Block := ⟨3, 4, 6⟩

def Perfect (b : Block) := b = pair ∨ b = triple

def loss (b : Block) := if b = pair then 0 else if b = triple then 0 else b.steps

theorem loss_le (b : Block) : loss b ≤ b.steps := by
  unfold loss
  split <;> first | exact Nat.zero_le _ | split <;> omega

/-- For a short nonoptimal triple, s is the sum of the two interior
widths. Its Energy premise is exactly the numerical three-step margin.
Long segments list the two boundary estimates and all internal steps. -/
inductive Verified : Block → Prop
  | forced : Verified ⟨1, 0, 1⟩
  | two : Verified pair
  | three : Verified triple
  | short {s k : Nat} (size : 4 ≤ s) (margin : Energy 3 (2*s-7) 6 1 (k^2)) :
      Verified ⟨3, s-2, k⟩
  | long {u v a b c d h i j l x y k : Nat}
      (first : End u a b c 1 x) (inside : Inside u v d h x y)
      (last : End v i j l y (k^2)) (length : 4 ≤ a+d+i) :
      Verified ⟨a+d+i, b+h+j, k⟩

theorem Verified.positive {b : Block} (ok : Verified b) : 0 < b.steps := by
  cases ok with
  | long _ _ _ h => exact Nat.lt_of_lt_of_le (by decide) h
  | _ => simp [pair, triple]

theorem Verified.zero {b : Block} (ok : Verified b) : loss b = 0 ↔ Perfect b := by
  have hp := ok.positive
  unfold loss Perfect
  split
  · simp_all
  · split
    · simp_all
    · simp_all [Nat.ne_of_gt hp]

theorem Verified.score {b : Block} (ok : Verified b) :
    Score b.steps b.extra b.count (loss b) := by
  cases ok with
  | forced | two | three => unfold Score; decide
  | short size margin =>
    apply Score.weaken (energy_score _ margin)
    · exact Nat.le_trans (loss_le _) (show 3 ≤ 6 by decide)
    · dsimp; omega
  | long f m t h => exact (long_score f m t h).weaken (loss_le _)

def add (f : Block → Nat) : List Block → Nat
  | [] => 0
  | b :: bs => f b + add f bs

def paths : List Block → Nat
  | [] => 1
  | b :: bs => b.count * paths bs

def checked (bs : List Block) := ∀ b ∈ bs, Verified b
def tower (bs : List Block) := ∀ b ∈ bs, Perfect b
def depth := add Block.steps
def extra := add Block.extra
def outside := add loss
def pairs := add (fun b => if b = pair then 1 else 0)
def triples := add (fun b => if b = triple then 1 else 0)

variable {bs : List Block}

theorem product (ok : checked bs) :
    Score (depth bs) (extra bs) (paths bs) (outside bs) := by
  induction bs with
  | nil => unfold Score; decide
  | cons b bs ih =>
    exact (ok b (by simp)).score.join (ih (fun t ht => ok t (by simp [ht])))

theorem zero_iff (ok : checked bs) : outside bs = 0 ↔ tower bs := by
  induction bs with
  | nil => simp [outside, add, tower]
  | cons b bs ih =>
    have h := (ok b (by simp)).zero
    have t := ih (fun v hv => ok v (by simp [hv]))
    change loss b + outside bs = 0 ↔ _
    rw [show loss b + outside bs = 0 ↔ loss b = 0 ∧ outside bs = 0 by omega, h, t]
    simp [tower]

theorem tower_totals (perfect : tower bs) :
    depth bs = 2*pairs bs + 3*triples bs ∧
    extra bs = pairs bs + 4*triples bs ∧
    paths bs = 2^(pairs bs)*6^(triples bs) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨d₀, h₀, k₀⟩ := ih (fun t ht => perfect t (by simp [ht]))
    rcases perfect b (by simp) with rfl | rfl
    · change 2 + depth bs = 2*(1+pairs bs) + 3*(0+triples bs) ∧
        1 + extra bs = (1+pairs bs) + 4*(0+triples bs) ∧
        2 * paths bs = 2^(1+pairs bs)*6^(0+triples bs)
      exact ⟨by omega, by omega, by simp [k₀, Nat.pow_add, Nat.mul_assoc]⟩
    · change 3 + depth bs = 2*(0+pairs bs) + 3*(1+triples bs) ∧
        4 + extra bs = (0+pairs bs) + 4*(1+triples bs) ∧
        6 * paths bs = 2^(0+pairs bs)*6^(1+triples bs)
      exact ⟨by omega, by omega, by simp [k₀, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]⟩

theorem Tight.join {a b c : Nat} (s : Tight d h k) (t : Tight a b c) :
    Tight (d+a) (h+b) (k*c) := by
  unfold Tight at *
  have e := (congrArg (fun z => z*(9^a * 4^b * c^10)) s).trans
    (congrArg (fun z => 64^d * 81^h * z) t)
  simpa only [Nat.pow_add, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using e

theorem Tight.repeat_block (s : Tight d h k) (n : Nat) : Tight (d*n) (h*n) (k^n) := by
  induction n with
  | zero => unfold Tight; simp
  | succ n ih =>
    rw [Nat.mul_succ d, Nat.mul_succ h, Nat.pow_succ]
    exact ih.join s

theorem sharp (a b : Nat) : Tight (2*a+3*b) (a+4*b) (2^a*6^b) := by
  have p : Tight 2 1 2 := by unfold Tight; decide
  have t : Tight 3 4 6 := by unfold Tight; decide
  simpa only [Nat.one_mul] using (p.repeat_block a).join (t.repeat_block b)

theorem tower_tight (perfect : tower bs) : Tight (depth bs) (extra bs) (paths bs) := by
  obtain ⟨hd, hh, hk⟩ := tower_totals perfect
  rw [hd, hh, hk]
  exact sharp _ _

private theorem pow_strict {a b n : Nat} (h : a < b) (hn : 0 < n) : a^n < b^n := by
  cases n with
  | zero => contradiction
  | succ i =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have bb : 0 < b := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt h) i))
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos bb))

theorem Score.plain (s : Score d h k q) : 9^d * 4^h * k^10 ≤ 64^d * 81^h := by
  simpa only [Score, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] using s.weaken (Nat.zero_le q)

theorem Score.fewer (s : Score d h k q) (f : w ≤ k) : Score d h w q := by
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))) s

theorem Score.zero (s : Score d h k q) (t : Tight d h k) : q = 0 := by
  by_cases small : q = 0
  · exact small
  unfold Tight at t
  unfold Score at s
  rw [t] at s
  have pos : 0 < 64^d * 81^h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hr := Nat.le_of_mul_le_mul_left s pos
  have hlt : 199^(5*q) < 200^(5*q) := pow_strict (by decide) (by omega)
  omega

theorem Score.optimal {n : Nat} (s : Score d h k q) (t : Tight d h n) : k ≤ n := by
  have hs := s.plain
  unfold Tight at t
  rw [← t] at hs
  have pos : 0 < 9^d * 4^h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hr := Nat.le_of_mul_le_mul_left hs pos
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_le_of_lt (pow_strict h (by decide)) hr

/-- Spare states can be recorded as additional loss. -/
theorem padding (n : Nat) : Score 0 n 1 n := by
  induction n with
  | zero => unfold Score; decide
  | succ n ih =>
    have c : Score 0 1 1 1 := by unfold Score; decide
    exact ih.join c

theorem stability (ok : checked bs) (space : extra bs ≤ h) (words : k ≤ paths bs) :
    Score (depth bs) h k (outside bs + (h-extra bs)) := by
  have h' := ((product ok).fewer words).join (padding (h-extra bs))
  rw [Nat.add_sub_of_le space, Nat.mul_one] at h'
  exact h'

theorem global_bound (ok : checked bs) (space : extra bs ≤ h) (words : k ≤ paths bs) :
    9^(depth bs) * 4^h * k^10 ≤ 64^(depth bs) * 81^h :=
  (stability ok space words).plain

theorem equality_iff (ok : checked bs) (space : extra bs ≤ h) (words : k ≤ paths bs) :
    Tight (depth bs) h k ↔ tower bs ∧ extra bs = h ∧ paths bs = k := by
  constructor
  · intro hit
    have lossless := (stability ok space words).zero hit
    have exactSpace : extra bs = h := by omega
    have optimal := (stability ok space (Nat.le_refl (paths bs))).optimal hit
    exact ⟨(zero_iff ok).mp (by omega), exactSpace, Nat.le_antisymm optimal words⟩
  · rintro ⟨perfect, rfl, rfl⟩
    exact tower_tight perfect

/-- The length-three combinatorics gives at most two words per first
or last letter and at most three in a two-by-two layer. The final
premise has the exact input/output form of TowerNorm.three_margin. -/
theorem verify_three (left : 2 ≤ u) (right : 2 ≤ v) (byFirst : k ≤ 2*u)
    (byLast : k ≤ 2*v) (rectangle : u = 2 → v = 2 → k ≤ 3)
    (margin : ∀ s n : Nat, 4 ≤ s → n ≤ s → (s ≤ 6 → n < s) →
      n^2 * 200^6 * 20^(2*s-7) < 8*199^6 * 27^(2*s-7)) :
    Verified ⟨3, u+v-2, k⟩ := by
  by_cases exactCase : k = 6 ∧ u = 3 ∧ v = 3
  · obtain ⟨rfl, rfl, rfl⟩ := exactCase
    exact Verified.three
  refine Verified.short (by omega) ?_
  have m := margin (u+v) k (by omega) (by omega) (by omega)
  unfold Energy
  rw [Nat.mul_one, Nat.mul_comm (199^6)]
  exact Nat.le_of_lt m

/-- The actual size budget can be given in states including the root. -/
theorem mixed_bound (a b : Nat) (ok : checked bs)
    (length : depth bs = 2*a+3*b)
    (room : 1 + depth bs + extra bs ≤ 1 + 3*a+7*b)
    (words : k ≤ paths bs) : k ≤ 2^a*6^b := by
  have t := sharp a b
  rw [← length] at t
  exact (stability ok (by omega) words).optimal t

theorem mixed_equality (a b : Nat) (ok : checked bs)
    (length : depth bs = 2*a+3*b)
    (room : 1 + depth bs + extra bs ≤ 1 + 3*a+7*b)
    (words : k ≤ paths bs) :
    k = 2^a*6^b ↔ tower bs ∧ pairs bs = a ∧ triples bs = b ∧
      1 + depth bs + extra bs = 1 + 3*a+7*b ∧ paths bs = k := by
  constructor
  · intro hit
    have t := sharp a b
    rw [← length, ← hit] at t
    obtain ⟨good, space, allWords⟩ := (equality_iff ok (by omega) words).mp t
    obtain ⟨d₀, h₀, _⟩ := tower_totals good
    exact ⟨good, by omega, by omega, by omega, allWords⟩
  · rintro ⟨perfect, rfl, rfl, _, rfl⟩
    exact (tower_totals perfect).2.2

/-! Local language rigidity. A pair price can take values in any type.
The equality hypotheses below express fixed segment prices after
cancelling a common first or last command. -/

namespace Language

variable {A T P : Type}

private theorem card [DecidableEq T] (xs ys : List T) (unique : xs.Nodup)
    (inc : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp unique
    have hm := inc i (by simp)
    have hpos := List.length_pos.mpr (List.ne_nil_of_mem hm)
    have bound := ih (ys.erase i) nd (fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj))).mpr
        (inc j (List.mem_cons_of_mem i hj)))
    rw [List.length_erase_of_mem hm] at bound
    rw [List.length_cons]
    omega

private theorem exhaustive [DecidableEq T] (xs ys : List T) (unique : xs.Nodup)
    (inc : ∀ i ∈ xs, i ∈ ys) (full : ys.length ≤ xs.length) :
    ∀ t, t ∈ ys ↔ t ∈ xs := by
  intro t
  refine ⟨?_, inc t⟩
  intro hit
  by_cases known : t ∈ xs
  · exact known
  have aux : ∀ i ∈ t :: xs, i ∈ ys := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact hit
    · exact inc i h
  have h := card _ _ (List.nodup_cons.mpr ⟨known, unique⟩) aux
  rw [List.length_cons] at h
  omega

def Sidon (value : A → A → P) :=
  ∀ a b c d, value a b = value c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

variable [DecidableEq A] {value : A → A → P}

theorem both_orders (sidon : Sidon value) {ws : List (A × A)}
    (uniq : ws.Nodup) (two : ws.length = 2)
    (same : ∀ i ∈ ws, ∀ j ∈ ws, value i.1 i.2 = value j.1 j.2) :
    ∃ a b, a ≠ b ∧ ∀ t, t ∈ ws ↔ t ∈ [(a,b),(b,a)] := by
  obtain ⟨⟨a,b⟩, ha⟩ := List.exists_mem_of_length_pos (show 0 < ws.length by omega)
  have inc : ∀ i ∈ ws, i ∈ [(a,b),(b,a)] := by
    rintro ⟨x,y⟩ h
    rcases sidon x y a b (same _ h _ ha) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have diff : a ≠ b := by
    intro eq
    subst b
    have inc' : ∀ i ∈ ws, i ∈ [(a,a)] := by simpa using inc
    have h := card _ _ uniq inc'
    simp [two] at h
  exact ⟨a, b, diff, fun t => (exhaustive _ _ uniq inc (by simp [two]) t).symm⟩

def Determined (ws : List T) (key : T → A) (swap : T → T) :=
  ∀ i ∈ ws, ∀ j ∈ ws, key j = key i → j = i ∨ j = swap i

private theorem cover {ws : List T} {key : T → A} {swap : T → T}
    (rigid : Determined ws key swap) (keys : List A) :
    ∃ ys : List T, ys.length ≤ 2*keys.length ∧
      ∀ i ∈ ws, key i ∈ keys → i ∈ ys := by
  induction keys with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a keys ih =>
    obtain ⟨ys, size, inc⟩ := ih
    by_cases found : ∃ i ∈ ws, key i = a
    · obtain ⟨i, hi, rfl⟩ := found
      refine ⟨i :: swap i :: ys, by simp only [List.length_cons]; omega, ?_⟩
      intro j hj hit
      rcases List.mem_cons.mp hit with eq | rest
      · rcases rigid i hi j hj eq with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inc _ hj rest))
    · refine ⟨ys, by simp only [List.length_cons]; omega, ?_⟩
      intro j hj hit
      rcases List.mem_cons.mp hit with eq | rest
      · exact False.elim (found ⟨_, hj, eq⟩)
      · exact inc _ hj rest

theorem swap_closed [DecidableEq T] {ws : List T} {key : T → A} {swap : T → T}
    (rigid : Determined ws key swap) (keys : List A)
    (listed : ∀ i ∈ ws, key i ∈ keys) (uniq : ws.Nodup)
    (sat : 2*keys.length ≤ ws.length) :
    ∀ i ∈ ws, swap i ≠ i ∧ swap i ∈ ws := by
  intro i hi
  obtain ⟨ys, size, inc⟩ := cover rigid (keys.erase (key i))
  have keyPos := List.length_pos.mpr (List.ne_nil_of_mem (listed i hi))
  rw [List.length_erase_of_mem (listed i hi)] at size
  by_cases good : swap i ≠ i ∧ swap i ∈ ws
  · exact good
  have all : ∀ j ∈ ws, j ∈ i :: ys := by
    intro j hj
    by_cases eq : key j = key i
    · rcases rigid i hi j hj eq with rfl | rfl
      · simp
      · by_cases yes : swap i = i
        · simp [yes]
        · exact False.elim (good ⟨yes, hj⟩)
    · exact List.mem_cons_of_mem _ (inc j hj ((List.mem_erase_of_ne eq).mpr (listed j hj)))
  have h := card _ _ uniq all
  rw [List.length_cons] at h
  omega

abbrev Word (A : Type) := A × A × A

def swap12 (i : Word A) : Word A := (i.2.1, i.1, i.2.2)
def swap23 (i : Word A) : Word A := (i.1, i.2.2, i.2.1)
def six (a b c : A) : List (Word A) :=
  [(a,b,c), (b,a,c), (a,c,b), (c,a,b), (b,c,a), (c,b,a)]

variable {ws : List (Word A)}

def CommonPrice (ws : List (Word A)) (value : A → A → P) :=
  (∀ a b c d e, (a,b,c) ∈ ws → (a,d,e) ∈ ws → value b c = value d e) ∧
  (∀ a b c d e, (a,b,c) ∈ ws → (d,e,c) ∈ ws → value a b = value d e)

omit [DecidableEq A] in
theorem determine_ends (sidon : Sidon value) (equal : CommonPrice ws value) :
    Determined ws (fun t => t.1) swap23 ∧ Determined ws (fun t => t.2.2) swap12 := by
  constructor
  · rintro ⟨a,b,c⟩ hi ⟨d,e,f⟩ hj same
    change d = a at same
    subst d
    rcases sidon _ _ _ _ (equal.1 _ _ _ _ _ hi hj) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨a,b,c⟩ hi ⟨d,e,f⟩ hj same
    change f = c at same
    subst f
    rcases sidon _ _ _ _ (equal.2 _ _ _ _ _ hi hj) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem three_counts (sidon : Sidon value) (equal : CommonPrice ws value)
    (uniq : ws.Nodup) (first last : List A)
    (start : ∀ i ∈ ws, i.1 ∈ first) (finish : ∀ i ∈ ws, i.2.2 ∈ last) :
    ws.length ≤ 2*first.length ∧ ws.length ≤ 2*last.length := by
  obtain ⟨l, r⟩ := determine_ends sidon equal
  obtain ⟨ys, sy, hy⟩ := cover l first
  obtain ⟨zs, sz, hz⟩ := cover r last
  exact ⟨Nat.le_trans (card ws ys uniq (fun i hi => hy i hi (start i hi))) sy,
    Nat.le_trans (card ws zs uniq (fun i hi => hz i hi (finish i hi))) sz⟩

theorem saturated_six (sidon : Sidon value) (equal : CommonPrice ws value)
    (uniq : ws.Nodup) (first last : List A)
    (start : ∀ i ∈ ws, i.1 ∈ first) (finish : ∀ i ∈ ws, i.2.2 ∈ last)
    (positive : 0 < ws.length) (sat : first.length + last.length ≤ ws.length) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (six a b c).Nodup ∧
      ∀ t ∈ six a b c, t ∈ ws := by
  obtain ⟨hl, hr⟩ := three_counts sidon equal uniq first last start finish
  obtain ⟨l, r⟩ := determine_ends sidon equal
  have second := swap_closed l first start uniq (by omega)
  have firstTwo := swap_closed r last finish uniq (by omega)
  obtain ⟨⟨a,b,c⟩, abc⟩ := List.exists_mem_of_length_pos (show 0 < ws.length by omega)
  have bac : (b,a,c) ∈ ws := (firstTwo _ abc).2
  have acb : (a,c,b) ∈ ws := (second _ abc).2
  have cab : (c,a,b) ∈ ws := (firstTwo _ acb).2
  have bca : (b,c,a) ∈ ws := (second _ bac).2
  have cba : (c,b,a) ∈ ws := (firstTwo _ bca).2
  have ab : a ≠ b := by intro e; subst b; exact (firstTwo _ abc).1 rfl
  have bc : b ≠ c := by intro e; subst c; exact (second _ abc).1 rfl
  have ac : a ≠ c := by intro e; subst c; exact (second _ bac).1 rfl
  have distinct : (six a b c).Nodup := by
    simp [six, List.nodup_cons, ab, bc, ac, Ne.symm ab, Ne.symm bc, Ne.symm ac]
  have inc : ∀ i ∈ six a b c, i ∈ ws := by
    simp [six, abc, bac, acb, cab, bca, cba]
  exact ⟨a, b, c, ab, bc, ac, distinct, inc⟩

theorem all_permutations (sidon : Sidon value) (equal : CommonPrice ws value)
    (uniq : ws.Nodup) (first last : List A)
    (start : ∀ i ∈ ws, i.1 ∈ first) (finish : ∀ i ∈ ws, i.2.2 ∈ last)
    (left : first.length ≤ 3) (right : last.length ≤ 3) (full : ws.length = 6) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∀ t, t ∈ ws ↔ t ∈ six a b c := by
  obtain ⟨a, b, c, ab, bc, ac, distinct, inc⟩ :=
    saturated_six sidon equal uniq first last start finish (by omega) (by omega)
  exact ⟨a, b, c, ab, bc, ac, exhaustive _ _ distinct inc (by simp [six, full])⟩

theorem three_segment (sidon : Sidon value) (equal : CommonPrice ws value)
    (uniq : ws.Nodup) (first last : List A)
    (start : ∀ i ∈ ws, i.1 ∈ first) (finish : ∀ i ∈ ws, i.2.2 ∈ last)
    (left : 2 ≤ first.length) (right : 2 ≤ last.length)
    (margin : ∀ s n : Nat, 4 ≤ s → n ≤ s → (s ≤ 6 → n < s) →
      n^2 * 200^6 * 20^(2*s-7) < 8*199^6 * 27^(2*s-7)) :
    Verified ⟨3, first.length+last.length-2, ws.length⟩ ∧
    (Perfect ⟨3, first.length+last.length-2, ws.length⟩ →
      ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∀ t, t ∈ ws ↔ t ∈ six a b c) := by
  obtain ⟨hl, hr⟩ := three_counts sidon equal uniq first last start finish
  constructor
  · refine verify_three left right hl hr ?_ margin
    intro hf he
    by_cases low : ws.length ≤ 3
    · exact low
    obtain ⟨a, b, c, _, _, _, nd, inc⟩ :=
      saturated_six sidon equal uniq first last start finish (by omega) (by omega)
    have h := card _ _ nd inc
    simp only [six, List.length_cons, List.length_nil] at h
    omega
  · intro perfect
    simp [Perfect, pair, triple] at perfect
    exact all_permutations sidon equal uniq first last start finish (by omega) (by omega) (by omega)

end Language

theorem strict_mixed (a b : Nat) (ok : checked bs)
    (length : depth bs = 2*a+3*b)
    (room : 1 + depth bs + extra bs < 1 + 3*a+7*b)
    (words : k ≤ paths bs) : k < 2^a*6^b := by
  have le := mixed_bound a b ok length (Nat.le_of_lt room) words
  apply Nat.lt_of_le_of_ne le
  intro e
  have info := (mixed_equality a b ok length (Nat.le_of_lt room) words).mp e
  exact Nat.ne_of_lt room info.2.2.2.1

/-- A concrete list of optimal block statistics at every mixed budget. -/
theorem assemble (a b : Nat) :
    ∃ bs, checked bs ∧ tower bs ∧ pairs bs = a ∧ triples bs = b := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨[], by simp [checked], by simp [tower], rfl, rfl⟩
    | succ b ih =>
      obtain ⟨bs, cert, good, hp, ht⟩ := ih
      refine ⟨triple :: bs, ?_, ?_, ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨Verified.three, cert⟩
      · exact List.forall_mem_cons.mpr ⟨Or.inr rfl, good⟩
      · change 0 + pairs bs = 0
        omega
      · change 1 + triples bs = _
        omega
  | succ a ih =>
    obtain ⟨bs, cert, good, hp, ht⟩ := ih
    refine ⟨pair :: bs, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨Verified.two, cert⟩
    · exact List.forall_mem_cons.mpr ⟨Or.inl rfl, good⟩
    · change 1 + pairs bs = _
      omega
    · change 0 + triples bs = _
      omega

theorem frontier (a b : Nat) :
    ∃ bs, checked bs ∧ depth bs = 2*a+3*b ∧
      1 + depth bs + extra bs = 1+3*a+7*b ∧ paths bs = 2^a*6^b := by
  obtain ⟨bs, cert, good, hp, ht⟩ := assemble a b
  obtain ⟨hd, hh, hk⟩ := tower_totals good
  rw [hp, ht] at hd hh hk
  exact ⟨bs, cert, hd, by omega, hk⟩

theorem seven_commands (ok : checked bs) (length : depth bs = 7)
    (words : 24 ≤ paths bs) : 14 ≤ 1 + depth bs + extra bs := by
  apply Nat.le_of_not_lt
  intro smaller
  have h := strict_mixed 2 1 ok length smaller words
  exact Nat.lt_irrefl 24 h

end TowerProduct
