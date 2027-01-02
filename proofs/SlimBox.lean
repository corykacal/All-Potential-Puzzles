/-!
A slim box for all puzzles with a simple move test, and why no box can be much slimmer.

Prepend `UniversalPuzzle.lean` and `CircuitBox.lean`.

The box in `CircuitBox.lean` has a switch for every gate and every wire that this gate might read.
For a move test with g gates that is more than g^2 switches. This file gets along with about g log g
switches, and it proves that this order cannot be improved.

What a puzzle player should take away. One box can be every puzzle of a given size. Its switches are
set once, and then every solution can be played move for move, from every state of the hidden
pieces. The bound for the box is the bound of `small_machine` for a single such puzzle times a
constant and a logarithm. For the number of switches the logarithm cannot be avoided, because there
are so many puzzles and every one of them needs a setting of its own.

What is proved:

* `one_slim_box`. For all n and g there is one box that plays every puzzle with a move test of at
  most g gates on pictures of n bits. Let N = 2 n + 3 g + 1 and M = N (log N + 1), where the
  logarithm has base two and is rounded down. The box has at most 6 M switches, 49 M pieces and 110 M
  rules that name at most three pieces each. Playing means the same as in `UniversalPuzzle.lean`,
  with exact numbers of moves. A solution with k moves takes at most 96 (k + 3) M moves of pieces.
* `slim_box`. The same with exact numbers, and for every circuit. For n = 144 and g = 12135, the
  numbers of the Rubik's Cube in `CircuitBox.lean`, the formulas give 3145728 switches and 23629945
  pieces, while `circuit_box` needs 154248274 switches and 1388271442 pieces. The `sticker_box` is
  smaller than both, but it plays nothing but sticker puzzles.
* `switches_needed`. Take any box at all, with any legal states and any fixed reading. Suppose that
  it can be every puzzle with 2 m stickers in two colors and one turn that swaps places in pairs.
  Then it has at least as many settings as there are permutations of m things, so it has at least
  log (m!) switches.
* `order_of_switches`. Both bounds for the same puzzles. Let m = 2^(e + 1). For move tests of at most
  14 m + 6 gates on pictures of 2 m bits there is a box with 384 (e + 7) 2^e switches, and every box
  has at least e 2^e switches.
* `slim_universal`. The part that has nothing to do with puzzles. If 2^(d + 1) is at least 3 g + 1
  plus the number of inputs, one circuit with 15 (d + 1) 2^d + g gates and 6 (d + 1) 2^d switches
  computes whatever any circuit with at most g gates computes.

How it works. The heart is a tape (`tape`). At every step it first shows a value, and then a new
value is written on it. A list of orders says at which step which earlier value has to be shown. No
value is ordered twice. For every list of orders the switches can be set in advance so that the tape
obeys, whatever the values are (`serve`). The steps are taken in blocks of two, and two tapes of half
the length lie below. Each block writes one of its two values on each of the lower tapes, and gets
one value back from each of them. Two colors decide which value goes where. The two values that a
block writes get different colors, the two values that it shows get different colors, and every order
joins equal colors. This is possible because the blocks and the orders form paths and rings
(`two_colors`).

The given circuit runs on this tape (`act`). First the inputs are written, one after another. Then
every gate takes three steps. It is shown its first wire and writes the value again. It is shown its
second wire and writes the value again. Then it writes its own value. So every value is handed on
from one reader to the next, and no value is ordered twice. The last step shows the answer.

For the lower bound, every permutation of m things gives a puzzle with one turn, and different
permutations give different puzzles. A box with a fixed setting is at most one puzzle
(`plays_unique`). So there must be at least m! settings.

The theorem about circuits is due to Valiant (Universal Circuits, STOC 1976,
https://doi.org/10.1145/800113.803649). Halving with two colors is his method, as described in
Section 3.1 of Liu, Yu, Zhao, Zhang, Liu and Hu (CRYPTO 2021,
https://iacr.org/archive/crypto2021/12826030/12826030.pdf). Valiant's paper itself was not consulted.
There, values with more than two readers are first treated with extra copying gates. Here they are
handed on. The lower bound is the usual counting argument.

Not covered. The constants are not the best possible. The two bounds in `order_of_switches` differ by
the factor 384 (e + 7) / e. The lower bound is about switches, not about pieces or rules. The file is
about logic only and says nothing about solid parts.
-/

namespace SlimBox

open UniversalPuzzle CircuitBox

variable {A J V P β I S : Type} {g : Nat}

/-! ### Two colors -/

/-- The color of a port. Every block `k` has the two ports `(k, false)` and `(k, true)`, and they
always have different colors. -/
def hue (f : β → Bool) (x : β × Bool) : Bool := xor (f x.1) x.2

/-- Some ports are joined in pairs, and no port is in two pairs. Then the ports can be colored with
two colors so that joined ports have different colors, and the two ports of a block as well. -/
theorem two_colors : ∀ (l : List β) (B : β × Bool → β × Bool → Prop),
    (∀ x y, B x y → x.1 ∈ l) → (∀ x y, B x y → B y x) → (∀ x y z, B x y → B x z → y = z) →
    (∀ x, ¬ B x x) → ∃ f : β → Bool, ∀ x y, B x y → hue f x ≠ hue f y
  | [], B, mem, _, _, _ => ⟨fun _ => false, fun x y h => absurd (mem x y h) (List.not_mem_nil _)⟩
  | k :: l, B, mem, symm, one, irr => by
    open Classical in
    -- Remove the block `k` and join the two partners of its ports.
    obtain ⟨f, hf⟩ := two_colors l
      (fun x y => x.1 ≠ k ∧ y.1 ≠ k ∧ (B x y ∨ ∃ s, B x (k, s) ∧ B y (k, !s)))
      (by
        intro x y ⟨hx, _, h⟩
        rcases h with h | ⟨s, h, _⟩
        · exact (List.mem_cons.1 (mem _ _ h)).resolve_left hx
        · exact (List.mem_cons.1 (mem _ _ h)).resolve_left hx)
      (by
        intro x y ⟨hx, hy, h⟩
        refine ⟨hy, hx, ?_⟩
        rcases h with h | ⟨s, h1, h2⟩
        · exact Or.inl (symm _ _ h)
        · exact Or.inr ⟨!s, h2, by rw [Bool.not_not]; exact h1⟩)
      (by
        intro x y z ⟨_, hy, h⟩ ⟨_, hz, h'⟩
        rcases h with h | ⟨s, h1, h2⟩
        · rcases h' with h' | ⟨s', h1', _⟩
          · exact one _ _ _ h h'
          · exact absurd (congrArg Prod.fst (one _ _ _ h h1')) hy
        · rcases h' with h' | ⟨s', h1', h2'⟩
          · exact absurd (congrArg Prod.fst (one _ _ _ h' h1)) hz
          · have e : s = s' := congrArg Prod.snd (one _ _ _ h1 h1')
            rw [← e] at h2'
            exact one _ _ _ (symm _ _ h2) (symm _ _ h2'))
      (by
        intro x ⟨_, _, h⟩
        rcases h with h | ⟨s, h1, h2⟩
        · exact irr _ h
        · have e : s = !s := congrArg Prod.snd (one _ _ _ h1 h2)
          cases s <;> exact Bool.noConfusion e)
    -- The color of the block `k` follows from one of its partners.
    have key : ∃ c : Bool, ∀ x s, x.1 ≠ k → B x (k, s) → hue f x ≠ xor c s := by
      by_cases h : ∃ x s, x.1 ≠ k ∧ B x (k, s)
      · obtain ⟨x, s, hx, h⟩ := h
        refine ⟨xor (!(hue f x)) s, fun y r hy h' => ?_⟩
        by_cases e : r = s
        · rw [e] at h' ⊢
          have xy : x = y := one _ _ _ (symm _ _ h) (symm _ _ h')
          rw [← xy]
          cases hue f x <;> cases s <;> simp
        · have e' : r = !s := by cases r <;> cases s <;> simp at e ⊢
          rw [e'] at h' ⊢
          have ne := hf x y ⟨hx, hy, Or.inr ⟨s, h, h'⟩⟩
          revert ne
          cases hue f x <;> cases hue f y <;> cases s <;> simp
      · exact ⟨false, fun x s hx h' => absurd ⟨x, s, hx, h'⟩ h⟩
    obtain ⟨c, hc⟩ := key
    have new : ∀ s, hue (fun i => if i = k then c else f i) (k, s) = xor c s := by
      intro s
      show xor (if k = k then c else f k) s = _
      rw [if_pos rfl]
    have old : ∀ x : β × Bool, x.1 ≠ k → hue (fun i => if i = k then c else f i) x = hue f x := by
      intro x hx
      show xor (if x.1 = k then c else f x.1) x.2 = _
      rw [if_neg hx]
      rfl
    refine ⟨fun i => if i = k then c else f i, fun x y h => ?_⟩
    by_cases hx : x.1 = k
    · have ex : x = (k, x.2) := by rw [← hx]
      rw [ex] at h ⊢
      by_cases hy : y.1 = k
      · have ey : y = (k, y.2) := by rw [← hy]
        rw [ey] at h ⊢
        rw [new, new]
        intro e
        have e2 : x.2 = y.2 := by
          revert e
          cases c <;> cases x.2 <;> cases y.2 <;> simp
        rw [e2] at h
        exact irr _ h
      · rw [new, old y hy]
        exact (hc y x.2 hy (symm _ _ h)).symm
    · by_cases hy : y.1 = k
      · have ey : y = (k, y.2) := by rw [← hy]
        rw [ey] at h ⊢
        rw [new, old x hx]
        exact hc x y.2 hx h
      · rw [old x hx, old y hy]
        exact hf x y ⟨hx, hy, Or.inl h⟩

/-! ### Orders for a tape -/

/-- A list of orders for a tape with `n` steps. `D t u` says: show at step `t` what was written at
step `u`. Nothing is shown before it is written. Every step shows at most one thing, and everything
that is written is shown at most once. -/
structure Orders (D : Nat → Nat → Prop) (n : Nat) : Prop where
  before : ∀ t u, D t u → u < t
  bound : ∀ t u, D t u → t < n
  one : ∀ t u v, D t u → D t v → u = v
  once : ∀ t u v, D t u → D v u → t = v

/-- The two steps `2 i` and `2 i + 1` have different colors. -/
def tint (f : Nat → Bool) (t : Nat) : Bool := xor (f (t / 2)) (t % 2 == 1)

theorem tint_even (f : Nat → Bool) (i : Nat) : tint f (2 * i) = f i := by
  unfold tint
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
  cases f i <;> rfl

theorem tint_odd (f : Nat → Bool) (i : Nat) : tint f (2 * i + 1) = !f i := by
  unfold tint
  rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
  cases f i <;> rfl

/-- Every step gets a color for showing and a color for writing, so that each order joins two steps
with the same color. -/
theorem tints {D : Nat → Nat → Prop} {m : Nat} (o : Orders D (2 * m)) :
    ∃ f h : Nat → Bool, ∀ t u, D t u → tint f t = tint h u := by
  have half : ∀ {a b : Nat}, a / 2 = b / 2 → (a % 2 == 1) = (b % 2 == 1) → a = b := by
    intro a b h1 h2
    have h3 : a % 2 = 1 ↔ b % 2 = 1 := by
      rw [← beq_iff_eq (a % 2) 1, ← beq_iff_eq (b % 2) 1, h2]
    omega
  let port : Bool → Nat → (Bool × Nat) × Bool := fun c t => ((c, t / 2), t % 2 == 1)
  have inj : ∀ {c d t u}, port c t = port d u → c = d ∧ t = u := by
    intro c d t u e
    have h1 : c = d := congrArg (fun x => x.1.1) e
    have h2 : t / 2 = u / 2 := congrArg (fun x => x.1.2) e
    have h3 : (t % 2 == 1) = (u % 2 == 1) := congrArg (fun x => x.2) e
    exact ⟨h1, half h2 h3⟩
  obtain ⟨F, hF⟩ := two_colors
    ((List.range m).map (Prod.mk false) ++ (List.range m).map (Prod.mk true))
    (fun x y => ∃ t u, D t u ∧
      ((x = port false t ∧ y = port true u) ∨ (x = port true u ∧ y = port false t)))
    (by
      intro x y ⟨t, u, d, h⟩
      have ht := o.bound t u d
      have hu := o.before t u d
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        exact List.mem_append.2 (Or.inl (List.mem_map.2
          ⟨t / 2, List.mem_range.2 (by omega), rfl⟩))
      · rw [h]
        exact List.mem_append.2 (Or.inr (List.mem_map.2
          ⟨u / 2, List.mem_range.2 (by omega), rfl⟩)))
    (fun x y ⟨t, u, d, h⟩ => ⟨t, u, d, h.symm.imp And.symm And.symm⟩)
    (by
      intro x y z ⟨t, u, d, h⟩ ⟨t', u', d', h'⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h' with ⟨h1', h2'⟩ | ⟨h1', _⟩
        · have e := (inj (h1.symm.trans h1')).2
          subst e
          rw [h2, h2', o.one _ _ _ d d']
        · exact Bool.noConfusion (inj (h1.symm.trans h1')).1
      · rcases h' with ⟨h1', _⟩ | ⟨h1', h2'⟩
        · exact Bool.noConfusion (inj (h1.symm.trans h1')).1
        · have e := (inj (h1.symm.trans h1')).2
          subst e
          rw [h2, h2', o.once _ _ _ d d'])
    (by
      intro x ⟨t, u, _, h⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Bool.noConfusion (inj (h1.symm.trans h2)).1
      · exact Bool.noConfusion (inj (h1.symm.trans h2)).1)
  refine ⟨fun i => F (false, i), fun i => !F (true, i), fun t u d => ?_⟩
  have h : xor (F (false, t / 2)) (t % 2 == 1) ≠ xor (F (true, u / 2)) (u % 2 == 1) :=
    hF _ _ ⟨t, u, d, Or.inl ⟨rfl, rfl⟩⟩
  show xor (F (false, t / 2)) (t % 2 == 1) = xor (!F (true, u / 2)) (u % 2 == 1)
  revert h
  cases F (false, t / 2) <;> cases (t % 2 == 1) <;> cases F (true, u / 2) <;>
    cases (u % 2 == 1) <;> simp

/-! ### The tape -/

/-- A signal is a value that depends on the inputs and the switches. -/
abbrev Sig (A : Type) := (A → Bool) → Bool

/-- Two signals, each behind a switch of its own. -/
def mixer (p q : A) (f h : Sig A) : Sig A := fun z => (z p && f z) || (z q && h z)

/-- The six switches of a block of two steps. -/
inductive Knob
  | take (b : Bool)
  | jump (b : Bool)
  | send (b : Bool)

instance : Listed Knob where
  all := [.take false, .take true, .jump false, .jump true, .send false, .send true]
  complete k := by cases k <;> rename_i b <;> cases b <;> simp

/-- The switches of a tape with `2 ^ d` steps. The steps form blocks of two. Every block has six
switches, and two tapes of half the length lie below. -/
def Knobs : Nat → Type
  | 0 => Empty
  | d + 1 => (Knob × Fin (2 ^ d)) ⊕ (Bool × Knobs d)

def knobs : (d : Nat) → Listed (Knobs d)
  | 0 => inferInstanceAs (Listed Empty)
  | d + 1 =>
    have := knobs d
    inferInstanceAs (Listed ((Knob × Fin (2 ^ d)) ⊕ (Bool × Knobs d)))

instance (d : Nat) : Listed (Knobs d) := knobs d

/-- A tape with `2 ^ d` steps has `2 ^ (d - 1)` blocks on each of its `d` levels. -/
theorem half_steps : ∀ d : Nat, (d + 1) * 2 ^ d = 2 * (d * 2 ^ (d - 1)) + 2 ^ d
  | 0 => rfl
  | d + 1 => by
    have a : (d + 1 + 1) * 2 ^ (d + 1) = (d + 1) * 2 ^ (d + 1) + 2 ^ (d + 1) := Nat.succ_mul _ _
    have b : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have c : (d + 1) * (2 * 2 ^ d) = 2 * ((d + 1) * 2 ^ d) := Nat.mul_left_comm _ _ _
    rw [a, Nat.add_sub_cancel, b, c]

theorem size_knobs : ∀ d : Nat, size (Knobs d) = 6 * (d * 2 ^ (d - 1))
  | 0 => rfl
  | d + 1 => by
    have ih := size_knobs d
    have e : size (Knobs (d + 1)) = 6 * 2 ^ d + 2 * size (Knobs d) := by
      have h : size (Knobs (d + 1)) = size ((Knob × Fin (2 ^ d)) ⊕ (Bool × Knobs d)) := rfl
      have k : size Knob = 6 := rfl
      rw [h, size_sum, size_two, size_prod, size_fin, k]
    rw [e, ih, Nat.add_sub_cancel, half_steps]
    omega

/-- The switch `k` of the block `i`. -/
def knobAt {d : Nat} (sw : Knobs (d + 1) → A) (k : Knob) (i : Nat) : A :=
  sw (.inl (k, ⟨i % 2 ^ d, Nat.mod_lt _ (Nat.pos_pow_of_pos d (by decide))⟩))

/-- The switches of one of the two lower tapes. -/
def below {d : Nat} (sw : Knobs (d + 1) → A) (b : Bool) : Knobs d → A := fun k => sw (.inr (b, k))

/-- What a block writes on the lower tape `b`: one of its own two signals. -/
def sent {d : Nat} (sw : Knobs (d + 1) → A) (s : Nat → Sig A) (b : Bool) (j : Nat) : Sig A :=
  mixer (knobAt sw (.send b) j) (knobAt sw (.send !b) j) (s (2 * j)) (s (2 * j + 1))

/-- What the tape shows at step `t` when the signals `s` are written on it. The even step of a block
shows what one of the lower tapes shows. The odd step shows what the other lower tape shows, or the
signal that was written just before. -/
def tape (off : A) : (d : Nat) → (Knobs d → A) → (Nat → Sig A) → Nat → Sig A
  | 0, _, _, _ => fun z => z off
  | d + 1, sw, s, t =>
    if t % 2 = 0 then
      mixer (knobAt sw (.take false) (t / 2)) (knobAt sw (.take true) (t / 2))
        (tape off d (below sw false) (sent sw s false) (t / 2))
        (tape off d (below sw true) (sent sw s true) (t / 2))
    else
      mixer (knobAt sw (.jump true) (t / 2)) (knobAt sw (.jump false) (t / 2)) (s (2 * (t / 2)))
        (mixer (knobAt sw (.take true) (t / 2)) (knobAt sw (.take false) (t / 2))
          (tape off d (below sw false) (sent sw s false) (t / 2))
          (tape off d (below sw true) (sent sw s true) (t / 2)))

theorem tape_even (off : A) {d : Nat} (sw : Knobs (d + 1) → A) (s : Nat → Sig A) (i : Nat) :
    tape off (d + 1) sw s (2 * i) =
      mixer (knobAt sw (.take false) i) (knobAt sw (.take true) i)
        (tape off d (below sw false) (sent sw s false) i)
        (tape off d (below sw true) (sent sw s true) i) := by
  show (if 2 * i % 2 = 0 then _ else _) = _
  rw [if_pos (by omega), show 2 * i / 2 = i by omega]

theorem tape_odd (off : A) {d : Nat} (sw : Knobs (d + 1) → A) (s : Nat → Sig A) (i : Nat) :
    tape off (d + 1) sw s (2 * i + 1) =
      mixer (knobAt sw (.jump true) i) (knobAt sw (.jump false) i) (s (2 * i))
        (mixer (knobAt sw (.take true) i) (knobAt sw (.take false) i)
          (tape off d (below sw false) (sent sw s false) i)
          (tape off d (below sw true) (sent sw s true) i)) := by
  show (if (2 * i + 1) % 2 = 0 then _ else _) = _
  rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

/-- What is shown depends only on what was written before. -/
theorem tape_causal (off : A) : ∀ (d : Nat) (sw : Knobs d → A) (s s' : Nat → Sig A) (t : Nat),
    (∀ u, u < t → s u = s' u) → tape off d sw s t = tape off d sw s' t
  | 0, _, _, _, _, _ => rfl
  | d + 1, sw, s, s', t, h => by
    have low : ∀ b i, 2 * i ≤ t →
        tape off d (below sw b) (sent sw s b) i = tape off d (below sw b) (sent sw s' b) i := by
      intro b i hi
      refine tape_causal off d _ _ _ i fun j hj => ?_
      unfold sent
      rw [h (2 * j) (by omega), h (2 * j + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have ht : t = 2 * (t / 2) := by omega
      rw [ht, tape_even, tape_even, low false _ (by omega), low true _ (by omega)]
    · have ht : t = 2 * (t / 2) + 1 := by omega
      rw [ht, tape_odd, tape_odd, low false _ (by omega), low true _ (by omega),
        h (2 * (t / 2)) (by omega)]

theorem tint_inj {f : Nat → Bool} {t u : Nat} (h : t / 2 = u / 2) (e : tint f t = tint f u) :
    t = u := by
  unfold tint at e
  rw [h] at e
  have e' : (t % 2 == 1) = (u % 2 == 1) := by
    revert e
    cases f (u / 2) <;> cases (t % 2 == 1) <;> cases (u % 2 == 1) <;> simp
  have h3 : t % 2 = 1 ↔ u % 2 = 1 := by
    rw [← beq_iff_eq (t % 2) 1, ← beq_iff_eq (u % 2) 1, e']
  omega

open Classical in
/-- **A tape can serve every list of orders.** The switches are set once, and then it works for all
signals. -/
theorem serve (off : A) : ∀ (d : Nat) (sw : Knobs d → A) (D : Nat → Nat → Prop), Orders D (2 ^ d) →
    ∃ σ : Knobs d → Bool, ∀ z : A → Bool, (∀ k, z (sw k) = σ k) →
      ∀ s t u, D t u → tape off d sw s t z = s u z
  | 0, _, D, o => ⟨fun e => e.elim, fun _ _ _ t u h => by
      have a := o.before t u h
      have b := o.bound t u h
      omega⟩
  | d + 1, sw, D, o => by
    have o' : Orders D (2 * 2 ^ d) := by
      have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [e] at o
      exact o
    obtain ⟨f, h, color⟩ := tints o'
    -- The orders between different blocks go to the lower tape with their color.
    have lower : ∀ b, Orders (fun i j => ∃ t u, D t u ∧ t / 2 = i ∧ u / 2 = j ∧ j < i ∧ tint f t = b)
        (2 ^ d) := by
      intro b
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j ⟨_, _, _, _, _, h, _⟩
        exact h
      · intro i j ⟨t, u, h, e, _⟩
        have := o'.bound t u h
        omega
      · intro i j k ⟨t, u, h1, e1, e2, _, c⟩ ⟨t', u', h1', e1', e2', _, c'⟩
        have e := tint_inj (e1.trans e1'.symm) (c.trans c'.symm)
        subst e
        rw [← e2, ← e2', o'.one _ _ _ h1 h1']
      · intro i j k ⟨t, u, h1, e1, e2, _, c⟩ ⟨t', u', h1', e1', e2', _, c'⟩
        have e := tint_inj (f := h) (e2.trans e2'.symm)
          ((color _ _ h1).symm.trans (c.trans (c'.symm.trans (color _ _ h1'))))
        subst e
        rw [← e1, ← e1', o'.once _ _ _ h1 h1']
    obtain ⟨σ0, h0⟩ := serve off d (below sw false) _ (lower false)
    obtain ⟨σ1, h1⟩ := serve off d (below sw true) _ (lower true)
    refine ⟨fun k =>
      match k with
      | .inl (.take b, i) => f i.val == b
      | .inl (.jump b, i) => decide (D (2 * i.val + 1) (2 * i.val)) == b
      | .inl (.send b, i) => h i.val == b
      | .inr (false, k) => σ0 k
      | .inr (true, k) => σ1 k, fun z hz s t u order => ?_⟩
    have small : ∀ i, i < 2 ^ d → i % 2 ^ d = i := fun i hi => Nat.mod_eq_of_lt hi
    have take : ∀ b i, i < 2 ^ d → z (knobAt sw (.take b) i) = (f i == b) := by
      intro b i hi
      refine (hz _).trans ?_
      show (f (i % 2 ^ d) == b) = _
      rw [small i hi]
    have jump : ∀ b i, i < 2 ^ d →
        z (knobAt sw (.jump b) i) = (decide (D (2 * i + 1) (2 * i)) == b) := by
      intro b i hi
      refine (hz _).trans ?_
      show (decide (D (2 * (i % 2 ^ d) + 1) (2 * (i % 2 ^ d))) == b) = _
      rw [small i hi]
    have send : ∀ b i, i < 2 ^ d → z (knobAt sw (.send b) i) = (h i == b) := by
      intro b i hi
      refine (hz _).trans ?_
      show (h (i % 2 ^ d) == b) = _
      rw [small i hi]
    -- What the lower tapes show.
    have low : ∀ b, b = tint f t → u / 2 < t / 2 →
        tape off d (below sw b) (sent sw s b) (t / 2) z = s u z := by
      intro b hb lt
      have ht := o'.bound t u order
      have get : tape off d (below sw b) (sent sw s b) (t / 2) z = sent sw s b (u / 2) z := by
        cases b with
        | false => exact h0 z (fun k => hz (.inr (false, k))) _ _ _ ⟨t, u, order, rfl, rfl, lt, hb.symm⟩
        | true => exact h1 z (fun k => hz (.inr (true, k))) _ _ _ ⟨t, u, order, rfl, rfl, lt, hb.symm⟩
      rw [get]
      have c := hb.trans (color t u order)
      show (z (knobAt sw (.send b) (u / 2)) && s (2 * (u / 2)) z ||
        z (knobAt sw (.send !b) (u / 2)) && s (2 * (u / 2) + 1) z) = _
      rw [send _ _ (by omega), send _ _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one u with e | e
      · have hu : 2 * (u / 2) = u := by omega
        rw [← hu, tint_even] at c
        rw [hu, c]
        cases h (u / 2) <;> cases s u z <;> simp
      · have hu : 2 * (u / 2) + 1 = u := by omega
        rw [← hu, tint_odd] at c
        rw [hu, c]
        cases h (u / 2) <;> cases s u z <;> simp
    have lt := o'.before t u order
    have bd := o'.bound t u order
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have ht : t = 2 * (t / 2) := by omega
      have c : tint f t = f (t / 2) := by rw [ht, tint_even, ← ht]
      have get := low (f (t / 2)) c.symm (by omega)
      rw [ht, tape_even]
      show (z (knobAt sw (.take false) (t / 2)) && tape off d (below sw false) (sent sw s false) (t / 2) z ||
        z (knobAt sw (.take true) (t / 2)) && tape off d (below sw true) (sent sw s true) (t / 2) z) = _
      rw [take _ _ (by omega), take _ _ (by omega)]
      revert get
      cases f (t / 2) with
      | false => intro get; rw [get]; simp
      | true => intro get; rw [get]; simp
    · have ht : t = 2 * (t / 2) + 1 := by omega
      have c : tint f t = !f (t / 2) := by rw [ht, tint_odd, ← ht]
      rw [ht, tape_odd]
      show (z (knobAt sw (.jump true) (t / 2)) && s (2 * (t / 2)) z ||
        z (knobAt sw (.jump false) (t / 2)) &&
        (z (knobAt sw (.take true) (t / 2)) && tape off d (below sw false) (sent sw s false) (t / 2) z ||
        z (knobAt sw (.take false) (t / 2)) && tape off d (below sw true) (sent sw s true) (t / 2) z)) = _
      rw [jump _ _ (by omega), jump _ _ (by omega), take _ _ (by omega), take _ _ (by omega)]
      by_cases j : D (2 * (t / 2) + 1) (2 * (t / 2))
      · have eu : u = 2 * (t / 2) := o'.one _ _ _ order (by rw [← ht] at j; exact j)
        rw [decide_eq_true j, ← eu]
        simp
      · have ne : u ≠ 2 * (t / 2) := by
          intro e'
          rw [← ht, ← e'] at j
          exact j order
        have get := low (!f (t / 2)) c.symm (by omega)
        rw [decide_eq_false j]
        revert get
        cases f (t / 2) with
        | false => intro get; rw [show (!false) = true from rfl] at get; rw [get]; simp
        | true => intro get; rw [show (!true) = false from rfl] at get; rw [get]; simp

/-! ### Gates for the tape -/

theorem mixer_gates (C : Gates A g) (p q : A) {f h : Sig A} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates A (g + 3), (∀ e, C.Has e → D.Has e) ∧ D.Has (mixer p q f h) := by
  obtain ⟨D1, k1, n1⟩ := grow C (has_input C p) hf
  obtain ⟨D2, k2, n2⟩ := grow D1 (has_input D1 q) (k1 _ hh)
  obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ n1) n2
  refine ⟨D3, fun e he => k3 _ (k2 _ (k1 _ he)), has_eq n3 fun z => ?_⟩
  show _ = ((z p && f z) || (z q && h z))
  cases z p <;> cases f z <;> cases z q <;> cases h z <;> rfl

/-- The circuit has all inner signals of the tape that belong to the steps before `t`. -/
def Known (off : A) : (d : Nat) → (Knobs d → A) → (Nat → Sig A) → Nat → {g : Nat} → Gates A g → Prop
  | 0, _, _, _, _, _ => True
  | d + 1, sw, s, t, _, C =>
    (∀ b, Known off d (below sw b) (sent sw s b) ((t + 1) / 2) C) ∧
    (∀ b i, i < (t + 1) / 2 → C.Has (tape off d (below sw b) (sent sw s b) i)) ∧
    ∀ b j, j + 1 < (t + 1) / 2 → C.Has (sent sw s b j)

theorem known_keep (off : A) : ∀ (d : Nat) (sw : Knobs d → A) (s : Nat → Sig A) (t : Nat)
    {g g' : Nat} (C : Gates A g) (D : Gates A g'), (∀ e, C.Has e → D.Has e) →
    Known off d sw s t C → Known off d sw s t D
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | d + 1, _, _, _, _, _, C, D, k, h =>
    ⟨fun b => known_keep off d _ _ _ C D k (h.1 b), fun b i hi => k _ (h.2.1 b i hi),
      fun b j hj => k _ (h.2.2 b j hj)⟩

theorem known_zero (off : A) (C : Gates A g) : ∀ (d : Nat) (sw : Knobs d → A) (s : Nat → Sig A),
    Known off d sw s 0 C
  | 0, _, _ => trivial
  | d + 1, _, _ =>
    ⟨fun _ => known_zero off C d _ _, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The number of gates for the steps before `t`. -/
def spent : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, t => 2 * spent d ((t + 1) / 2) + 9 * ((t + 1) / 2) + 6 * (t / 2)

theorem spent_mono : ∀ (d : Nat) {t u : Nat}, t ≤ u → spent d t ≤ spent d u
  | 0, _, _, _ => Nat.le_refl 0
  | d + 1, t, u, h => by
    have ih := spent_mono d (t := (t + 1) / 2) (u := (u + 1) / 2) (by omega)
    show 2 * spent d ((t + 1) / 2) + 9 * ((t + 1) / 2) + 6 * (t / 2) ≤
      2 * spent d ((u + 1) / 2) + 9 * ((u + 1) / 2) + 6 * (u / 2)
    omega

theorem spent_all : ∀ d : Nat, spent d (2 ^ d) = 15 * (d * 2 ^ (d - 1))
  | 0 => rfl
  | d + 1 => by
    have ih := spent_all d
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    show 2 * spent d ((2 ^ (d + 1) + 1) / 2) + 9 * ((2 ^ (d + 1) + 1) / 2) + 6 * (2 ^ (d + 1) / 2) = _
    rw [e, show (2 * 2 ^ d + 1) / 2 = 2 ^ d by omega, show 2 * 2 ^ d / 2 = 2 ^ d by omega, ih,
      Nat.add_sub_cancel, half_steps]
    omega

/-- One more step of the tape. -/
theorem tape_step (off : A) : ∀ (d : Nat) (sw : Knobs d → A) (s : Nat → Sig A) (t : Nat) {g : Nat}
    (C : Gates A g), Known off d sw s t C → (∀ u, u < t → C.Has (s u)) →
    ∃ (G : Nat) (D : Gates A G), G + spent d t ≤ g + spent d (t + 1) ∧ (∀ e, C.Has e → D.Has e) ∧
      Known off d sw s (t + 1) D ∧ D.Has (tape off d sw s t)
  | 0, _, _, _, g, C, _, _ => ⟨g, C, Nat.le_refl _, fun _ h => h, trivial, has_input C off⟩
  | d + 1, sw, s, t, g, C, known, old => by
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · obtain ⟨i, hi⟩ : ∃ i, t = 2 * i := ⟨t / 2, by omega⟩
      subst hi
      have a : (2 * i + 1) / 2 = i := by omega
      have b : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      have c : 2 * i / 2 = i := by omega
      obtain ⟨kn, shows, sends⟩ := known
      rw [a] at shows sends
      have kn' : ∀ b, Known off d (below sw b) (sent sw s b) i C := fun b => by
        have := kn b
        rw [a] at this
        exact this
      -- First pass on what the last block has written.
      have pass : ∃ (G : Nat) (D : Gates A G), G ≤ g + 6 ∧ (∀ e, C.Has e → D.Has e) ∧
          ∀ b j, j < i → D.Has (sent sw s b j) := by
        cases i with
        | zero => exact ⟨g, C, by omega, fun _ h => h, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ i =>
          have s0 := old (2 * i) (by omega)
          have s1 := old (2 * i + 1) (by omega)
          obtain ⟨D1, k1, n1⟩ := mixer_gates C (knobAt sw (.send false) i) (knobAt sw (.send true) i) s0 s1
          obtain ⟨D2, k2, n2⟩ := mixer_gates D1 (knobAt sw (.send true) i) (knobAt sw (.send false) i)
            (k1 _ s0) (k1 _ s1)
          refine ⟨_, D2, Nat.le_refl _, fun e he => k2 _ (k1 _ he), fun b' j hj => ?_⟩
          by_cases ji : j = i
          · rw [ji]
            cases b' with
            | false => exact k2 _ n1
            | true => exact n2
          · exact k2 _ (k1 _ (sends b' j (by omega)))
      obtain ⟨g1, D1, e1, k1, n1⟩ := pass
      obtain ⟨g2, D2, e2, k2, kn2, n2⟩ := tape_step off d (below sw false) (sent sw s false) i D1
        (known_keep off d _ _ _ _ _ k1 (kn' false)) (n1 false)
      obtain ⟨g3, D3, e3, k3, kn3, n3⟩ := tape_step off d (below sw true) (sent sw s true) i D2
        (known_keep off d _ _ _ _ _ (fun e he => k2 _ (k1 _ he)) (kn' true))
        fun j hj => k2 _ (n1 true j hj)
      obtain ⟨D4, k4, n4⟩ := mixer_gates D3 (knobAt sw (.take false) i) (knobAt sw (.take true) i)
        (k3 _ n2) n3
      refine ⟨g3 + 3, D4, ?_, fun e he => k4 _ (k3 _ (k2 _ (k1 _ he))), ⟨?_, ?_, ?_⟩, ?_⟩
      · show g3 + 3 + (2 * spent d ((2 * i + 1) / 2) + 9 * ((2 * i + 1) / 2) + 6 * (2 * i / 2)) ≤
          g + (2 * spent d ((2 * i + 1 + 1) / 2) + 9 * ((2 * i + 1 + 1) / 2) + 6 * ((2 * i + 1) / 2))
        rw [a, b, c]
        omega
      · intro b'
        rw [b]
        cases b' with
        | false => exact known_keep off d _ _ _ _ _ (fun e he => k4 _ (k3 _ he)) kn2
        | true => exact known_keep off d _ _ _ _ _ k4 kn3
      · intro b' j hj
        rw [b] at hj
        by_cases ji : j = i
        · rw [ji]
          cases b' with
          | false => exact k4 _ (k3 _ n2)
          | true => exact k4 _ n3
        · exact k4 _ (k3 _ (k2 _ (k1 _ (shows b' j (by omega)))))
      · intro b' j hj
        rw [b] at hj
        exact k4 _ (k3 _ (k2 _ (n1 b' j (by omega))))
      · rw [tape_even]
        exact n4
    · obtain ⟨i, hi⟩ : ∃ i, t = 2 * i + 1 := ⟨t / 2, by omega⟩
      subst hi
      have a : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      have b : (2 * i + 1 + 1 + 1) / 2 = i + 1 := by omega
      have c : (2 * i + 1) / 2 = i := by omega
      obtain ⟨kn, shows, sends⟩ := known
      rw [a] at shows sends
      have kn' : ∀ b, Known off d (below sw b) (sent sw s b) (i + 1) C := fun b => by
        have := kn b
        rw [a] at this
        exact this
      obtain ⟨D1, k1, n1⟩ := mixer_gates C (knobAt sw (.take true) i) (knobAt sw (.take false) i)
        (shows false i (by omega)) (shows true i (by omega))
      obtain ⟨D2, k2, n2⟩ := mixer_gates D1 (knobAt sw (.jump true) i) (knobAt sw (.jump false) i)
        (k1 _ (old (2 * i) (by omega))) n1
      have k : ∀ e, C.Has e → D2.Has e := fun e he => k2 _ (k1 _ he)
      refine ⟨_, D2, ?_, k, ⟨?_, ?_, ?_⟩, ?_⟩
      · show g + 3 + 3 + (2 * spent d ((2 * i + 1 + 1) / 2) + 9 * ((2 * i + 1 + 1) / 2) +
          6 * ((2 * i + 1) / 2)) ≤ g + (2 * spent d ((2 * i + 1 + 1 + 1) / 2) +
          9 * ((2 * i + 1 + 1 + 1) / 2) + 6 * ((2 * i + 1 + 1) / 2))
        rw [a, b, c]
        omega
      · intro b'
        rw [b]
        exact known_keep off d _ _ _ _ _ k (kn' b')
      · intro b' j hj
        rw [b] at hj
        exact k _ (shows b' j hj)
      · intro b' j hj
        rw [b] at hj
        exact k _ (sends b' j hj)
      · rw [tape_odd]
        exact n2

/-! ### A circuit that runs on the tape -/

/-- A sequence can be defined step by step when every step looks only at earlier steps. -/
theorem step_by_step {X : Type} (x0 : X) {F : (Nat → X) → Nat → X}
    (h : ∀ s s' t, (∀ u, u < t → s u = s' u) → F s t = F s' t) : ∃ s, ∀ t, s t = F s t := by
  let s : Nat → X := WellFounded.fix Nat.lt_wfRel.wf
    fun t earlier => F (fun u => if h : u < t then earlier u h else x0) t
  refine ⟨s, fun t => ?_⟩
  have e : s t = F (fun u => if _ : u < t then s u else x0) t := WellFounded.fix_eq _ _ _
  refine e.trans (h _ _ _ fun u hu => ?_)
  show (if _ : u < t then s u else x0) = s u
  rw [dif_pos hu]

/-- What is written on the tape. First the `m` inputs, one after another. Then every gate has three
steps. In the first two steps it reads its two wires and writes them again for later users. In the
third step it writes its own value. -/
def act (off : A) (d : Nat) (sw : Knobs d → A) (m : Nat) (x : Nat → A) (s : Nat → Sig A) (t : Nat) :
    Sig A :=
  if t < m then fun z => z (x t)
  else if (t - m) % 3 = 2 then fun z => !(s (t - 2) z && s (t - 1) z)
  else tape off d sw s t

theorem act_causal (off : A) (d : Nat) (sw : Knobs d → A) (m : Nat) (x : Nat → A)
    (s s' : Nat → Sig A) (t : Nat) (h : ∀ u, u < t → s u = s' u) :
    act off d sw m x s t = act off d sw m x s' t := by
  unfold act
  by_cases h1 : t < m
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (t - m) % 3 = 2
    · rw [if_pos h2, if_pos h2, h (t - 2) (by omega), h (t - 1) (by omega)]
    · rw [if_neg h2, if_neg h2, tape_causal off d sw s s' t h]

/-- Gates for the whole run. -/
theorem run_gates (off : A) (d : Nat) (sw : Knobs d → A) (m : Nat) (x : Nat → A) (s : Nat → Sig A)
    (hs : ∀ t, s t = act off d sw m x s t) : ∀ t, ∃ (G : Nat) (D : Gates A G),
      G ≤ spent d t + (t - m) / 3 ∧ Known off d sw s t D ∧ ∀ u, u < t → D.Has (s u)
  | 0 => ⟨0, .none, Nat.zero_le _, known_zero off _ d sw s, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1 => by
    obtain ⟨g1, D1, e1, kn1, n1⟩ := run_gates off d sw m x s hs t
    obtain ⟨g2, D2, e2, k2, kn2, n2⟩ := tape_step off d sw s t D1 kn1 n1
    have mono : (t - m) / 3 ≤ (t + 1 - m) / 3 := by omega
    have all : ∀ {G : Nat} (D : Gates A G), (∀ e, D2.Has e → D.Has e) → D.Has (s t) →
        ∀ u, u < t + 1 → D.Has (s u) := by
      intro G D k now u hu
      by_cases e : u = t
      · rw [e]; exact now
      · exact k _ (k2 _ (n1 u (by omega)))
    by_cases h1 : t < m
    · refine ⟨g2, D2, by omega, kn2, all D2 (fun _ h => h) ?_⟩
      rw [hs t]
      unfold act
      rw [if_pos h1]
      exact has_input D2 (x t)
    · by_cases h2 : (t - m) % 3 = 2
      · obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ (n1 (t - 2) (by omega))) (k2 _ (n1 (t - 1) (by omega)))
        refine ⟨g2 + 1, D3, by omega, known_keep off d _ _ _ _ _ k3 kn2, all D3 k3 ?_⟩
        rw [hs t]
        unfold act
        rw [if_neg h1, if_pos h2]
        exact n3
      · refine ⟨g2, D2, by omega, kn2, all D2 (fun _ h => h) ?_⟩
        rw [hs t]
        unfold act
        rw [if_neg h1, if_neg h2]
        exact n2

/-- A gate reads earlier gates only. -/
theorem reads_before : ∀ {g : Nat} (C : Gates J g) (k i : Fin g),
    (C.left k = .inr i → i.val < k.val) ∧ (C.right k = .inr i → i.val < k.val)
  | 0, .none, k, _ => k.elim0
  | g + 1, .add C a b, k, i => by
    have low : ∀ {w : J ⊕ Fin g}, up w = .inr i → ∃ j : Fin g, w = .inr j ∧ j.val = i.val := by
      intro w e
      cases w with
      | inl j => exact Sum.noConfusion e
      | inr j => exact ⟨j, rfl, congrArg Fin.val (Sum.inr.inj e)⟩
    by_cases hk : k.val < g
    · have ih := reads_before C ⟨k.val, hk⟩
      have l : (C.add a b).left k = up (C.left ⟨k.val, hk⟩) := by
        show up (if h : k.val < g then C.left ⟨k.val, h⟩ else a) = _
        rw [dif_pos hk]
      have r : (C.add a b).right k = up (C.right ⟨k.val, hk⟩) := by
        show up (if h : k.val < g then C.right ⟨k.val, h⟩ else b) = _
        rw [dif_pos hk]
      rw [l, r]
      constructor
      · intro e
        obtain ⟨j, hj, ji⟩ := low e
        rw [← ji]
        exact (ih j).1 hj
      · intro e
        obtain ⟨j, hj, ji⟩ := low e
        rw [← ji]
        exact (ih j).2 hj
    · have l : (C.add a b).left k = up a := by
        show up (if h : k.val < g then C.left ⟨k.val, h⟩ else a) = _
        rw [dif_neg hk]
      have r : (C.add a b).right k = up b := by
        show up (if h : k.val < g then C.right ⟨k.val, h⟩ else b) = _
        rw [dif_neg hk]
      rw [l, r]
      constructor
      · intro e
        obtain ⟨j, _, ji⟩ := low e
        have := j.isLt
        omega
      · intro e
        obtain ⟨j, _, ji⟩ := low e
        have := j.isLt
        omega

/-- The last step before `t` with a given property. -/
theorem last_step {p : Nat → Prop} : ∀ {t u : Nat}, u < t → p u →
    ∃ v, v < t ∧ p v ∧ ∀ i, v < i → i < t → ¬ p i
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | t + 1, u, h, hu => by
    by_cases pt : p t
    · exact ⟨t, Nat.lt_succ_self t, pt, fun i h1 h2 => by omega⟩
    · have ne : u ≠ t := fun e => pt (e ▸ hu)
      obtain ⟨v, hv, pv, no⟩ := last_step (p := p) (t := t) (u := u) (by omega) hu
      refine ⟨v, by omega, pv, fun i h1 h2 => ?_⟩
      by_cases e : i = t
      · rw [e]; exact pt
      · exact no i h1 (by omega)

/-- The wire whose value is on the tape at step `t`. The last step shows the answer. -/
def label (l : List J) (C : Gates J g) (out : J ⊕ Fin g) (t : Nat) : Option (J ⊕ Fin g) :=
  if h : t < l.length then some (.inl (l.get ⟨t, h⟩))
  else if h : (t - l.length) / 3 < g then
    if (t - l.length) % 3 = 0 then some (C.left ⟨(t - l.length) / 3, h⟩)
    else if (t - l.length) % 3 = 1 then some (C.right ⟨(t - l.length) / 3, h⟩)
    else some (.inr ⟨(t - l.length) / 3, h⟩)
  else if t = l.length + 3 * g then some out
  else none

section Run

variable {l : List J} {C : Gates J g} {out : J ⊕ Fin g}

theorem label_input {t : Nat} (h : t < l.length) :
    label l C out t = some (.inl (l.get ⟨t, h⟩)) := dif_pos h

theorem label_left (k : Fin g) : label l C out (l.length + 3 * k.val) = some (C.left k) := by
  have a : (l.length + 3 * k.val - l.length) / 3 = k.val := by omega
  unfold label
  rw [dif_neg (by omega), dif_pos (by rw [a]; exact k.isLt), if_pos (by omega)]
  exact congrArg (fun i => some (C.left i)) (Fin.ext a)

theorem label_right (k : Fin g) : label l C out (l.length + 3 * k.val + 1) = some (C.right k) := by
  have a : (l.length + 3 * k.val + 1 - l.length) / 3 = k.val := by omega
  unfold label
  rw [dif_neg (by omega), dif_pos (by rw [a]; exact k.isLt), if_neg (by omega), if_pos (by omega)]
  exact congrArg (fun i => some (C.right i)) (Fin.ext a)

theorem label_gate (k : Fin g) : label l C out (l.length + 3 * k.val + 2) = some (.inr k) := by
  have a : (l.length + 3 * k.val + 2 - l.length) / 3 = k.val := by omega
  unfold label
  rw [dif_neg (by omega), dif_pos (by rw [a]; exact k.isLt), if_neg (by omega), if_neg (by omega)]
  exact congrArg (fun i => some (Sum.inr i)) (Fin.ext a)

theorem label_out : label l C out (l.length + 3 * g) = some out := by
  unfold label
  rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl]

/-- Every step with a label is an input step, one of the three steps of a gate, or the last step. -/
theorem label_cases {t : Nat} (h : label l C out t ≠ none) :
    t < l.length ∨ (∃ k : Fin g, t = l.length + 3 * k.val ∨ t = l.length + 3 * k.val + 1 ∨
      t = l.length + 3 * k.val + 2) ∨ t = l.length + 3 * g := by
  by_cases h1 : t < l.length
  · exact Or.inl h1
  · by_cases h2 : (t - l.length) / 3 < g
    · refine Or.inr (Or.inl ⟨⟨(t - l.length) / 3, h2⟩, ?_⟩)
      show t = l.length + 3 * ((t - l.length) / 3) ∨ t = l.length + 3 * ((t - l.length) / 3) + 1 ∨
        t = l.length + 3 * ((t - l.length) / 3) + 2
      omega
    · by_cases h3 : t = l.length + 3 * g
      · exact Or.inr (Or.inr h3)
      · refine absurd ?_ h
        unfold label
        rw [dif_neg h1, dif_neg h2, if_neg h3]

/-- The orders for a given circuit. A step that needs the value of a wire gets it from the last step
at which this value was written. -/
def handed (l : List J) (C : Gates J g) (out : J ⊕ Fin g) (t u : Nat) : Prop :=
  u < t ∧ label l C out t ≠ none ∧ label l C out u = label l C out t ∧
    ∀ v, u < v → v < t → label l C out v ≠ label l C out t

theorem handed_orders {n : Nat} (room : l.length + 3 * g + 1 ≤ n) :
    Orders (handed l C out) n where
  before _ _ h := h.1
  bound t _ h := by
    rcases label_cases h.2.1 with h | ⟨k, h⟩ | h
    · omega
    · have := k.isLt
      omega
    · omega
  one t u v h h' := by
    rcases Nat.lt_trichotomy u v with lt | e | lt
    · exact absurd h'.2.2.1 (h.2.2.2 v lt h'.1)
    · exact e
    · exact absurd h.2.2.1 (h'.2.2.2 u lt h.1)
  once t u v h h' := by
    have e : label l C out t = label l C out v := h.2.2.1.symm.trans h'.2.2.1
    rcases Nat.lt_trichotomy t v with lt | e' | lt
    · exact absurd e (h'.2.2.2 t h.1 lt)
    · exact e'
    · exact absurd e.symm (h.2.2.2 v h'.1 lt)

/-- Every wire has been written before it is needed. -/
theorem handed_exists (all : ∀ j, j ∈ l) {t : Nat} (late : l.length ≤ t) {w : J ⊕ Fin g}
    (ht : label l C out t = some w) (early : ∀ k, w = .inr k → l.length + 3 * k.val + 2 < t) :
    ∃ u, handed l C out t u := by
  have source : ∃ u, u < t ∧ label l C out u = label l C out t := by
    rw [ht]
    cases w with
    | inl j =>
      obtain ⟨i, hi⟩ := List.get_of_mem (all j)
      refine ⟨i.val, Nat.lt_of_lt_of_le i.isLt late, ?_⟩
      rw [label_input i.isLt]
      exact congrArg (fun j => some (Sum.inl j)) hi
    | inr k => exact ⟨_, early k rfl, label_gate k⟩
  obtain ⟨u, hu, e⟩ := source
  obtain ⟨v, hv, pv, no⟩ := last_step (p := fun u => label l C out u = label l C out t) hu e
  exact ⟨v, hv, by rw [ht]; exact Option.noConfusion, pv, no⟩

/-- Every step writes the value of its wire. -/
theorem run_right (off : A) (d : Nat) (sw : Knobs d → A) (inp : J → A) (x : Nat → A)
    (hx : ∀ i : Fin l.length, x i.val = inp (l.get i)) (all : ∀ j, j ∈ l) (s : Nat → Sig A)
    (hs : ∀ t, s t = act off d sw l.length x s t) (z : A → Bool)
    (served : ∀ t u, handed l C out t u → tape off d sw s t z = s u z) :
    ∀ t w, label l C out t = some w →
      s t z = join (fun j => z (inp j)) (C.value fun j => z (inp j)) w := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro w hw
    -- A step that only reads.
    have reads : l.length ≤ t → (t - l.length) % 3 ≠ 2 →
        (∀ k, w = .inr k → l.length + 3 * k.val + 2 < t) →
        s t z = join (fun j => z (inp j)) (C.value fun j => z (inp j)) w := by
      intro late no early
      obtain ⟨u, hu⟩ := handed_exists all late hw early
      have e : s t = tape off d sw s t := by
        rw [hs t]
        unfold act
        rw [if_neg (by omega), if_neg no]
      rw [show s t z = tape off d sw s t z from congrFun e z, served t u hu]
      exact ih u hu.1 w (hu.2.2.1.trans hw)
    have some : label l C out t ≠ none := by rw [hw]; exact Option.noConfusion
    rcases label_cases some with h | ⟨k, h | h | h⟩ | h
    · rw [label_input h] at hw
      rw [← Option.some.inj hw, hs t]
      unfold act
      rw [if_pos h]
      exact congrArg z (hx ⟨t, h⟩)
    · refine reads (by omega) (by omega) fun i hi => ?_
      rw [h, label_left] at hw
      have := (reads_before C k i).1 ((Option.some.inj hw).trans hi)
      omega
    · refine reads (by omega) (by omega) fun i hi => ?_
      rw [h, label_right] at hw
      have := (reads_before C k i).2 ((Option.some.inj hw).trans hi)
      omega
    · have a := ih (l.length + 3 * k.val) (by omega) _ (label_left k)
      have b := ih (l.length + 3 * k.val + 1) (by omega) _ (label_right k)
      rw [h, label_gate] at hw
      rw [← Option.some.inj hw, hs t]
      unfold act
      rw [if_neg (by omega), if_pos (by omega), show t - 2 = l.length + 3 * k.val by omega,
        show t - 1 = l.length + 3 * k.val + 1 by omega]
      show (!(s _ z && s _ z)) = C.value (fun j => z (inp j)) k
      rw [a, b]
      exact ((gates_eq C (fun j => z (inp j)) _).2 rfl k).symm
    · refine reads (by omega) (by omega) fun i _ => ?_
      have := i.isLt
      omega

end Run

/-! ### The slim box -/

/-- **One circuit of almost linear size computes what every small circuit computes.** Its inputs are
the inputs of the small circuit and the switches of a tape with `2 ^ (d + 1)` steps. There must be
one step for every input, three steps for every gate and one step for the answer. -/
theorem slim_universal [Listed J] (g d : Nat) (room : size J + 3 * g + 1 ≤ 2 ^ (d + 1)) (inp : J → A)
    (sw : Knobs (d + 1) → A) :
    ∃ (U : Gates A (15 * ((d + 1) * 2 ^ d) + g)) (w : A ⊕ Fin (15 * ((d + 1) * 2 ^ d) + g)),
      ∀ g', g' ≤ g → ∀ (C : Gates J g') (out : J ⊕ Fin g'), ∃ σ : Knobs (d + 1) → Bool,
        ∀ z : A → Bool, (∀ s, z (sw s) = σ s) →
          join z (U.value z) w = join (fun j => z (inp j)) (C.value fun j => z (inp j)) out := by
  -- The tape needs some signal at its lowest level. Any switch will do.
  let off : A := knobAt sw (.take false) 0
  let l : List J := Listed.all
  let x : Nat → A := fun i => if h : i < l.length then inp (l.get ⟨i, h⟩) else off
  have hx : ∀ i : Fin l.length, x i.val = inp (l.get i) := fun i => dif_pos i.isLt
  obtain ⟨s, hs⟩ := step_by_step (fun _ => false) (act_causal off (d + 1) sw l.length x)
  obtain ⟨G, D, hG, _, has⟩ := run_gates off (d + 1) sw l.length x s hs (l.length + 3 * g + 1)
  obtain ⟨w0, hw0⟩ := has (l.length + 3 * g) (Nat.lt_succ_self _)
  have room' : l.length + 3 * g + 1 ≤ 2 ^ (d + 1) := room
  have le : G ≤ 15 * ((d + 1) * 2 ^ d) + g := by
    have a := spent_mono (d + 1) room'
    have b : spent (d + 1) (2 ^ (d + 1)) = 15 * ((d + 1) * 2 ^ d) := spent_all (d + 1)
    have c : (l.length + 3 * g + 1 - l.length) / 3 = g := by omega
    rw [c] at hG
    rw [b] at a
    omega
  have padded : ∀ T, G ≤ T → ∃ (U : Gates A T) (w : A ⊕ Fin T), ∀ z,
      join z (U.value z) w = join z (D.value z) w0 := by
    intro T h
    obtain ⟨p, hp⟩ := Nat.le.dest h
    subst hp
    exact pad p D w0
  obtain ⟨U, w, hU⟩ := padded _ le
  refine ⟨U, w, fun g' small C out => ?_⟩
  obtain ⟨q, hq⟩ := Nat.le.dest small
  subst hq
  obtain ⟨E, o, same⟩ := pad q C out
  obtain ⟨σ, hσ⟩ := serve off (d + 1) sw (handed l E o) (handed_orders room')
  refine ⟨σ, fun z hz => ?_⟩
  rw [hU, hw0, ← same]
  exact run_right off (d + 1) sw inp x hx Listed.complete s hs z (fun t u h => hσ z hz s t u h)
    (l.length + 3 * (g' + q)) o label_out

/-- **A slim box.** Pictures have `n` bits, and `2 ^ (d + 1)` is at least `2 n + 3 g + 1`. Let `B` be
`(d + 1) 2 ^ d`. There is one box with `6 B` switches, `45 B + 4 n + 3 g + 4` pieces and
`105 B + 10 n + 7 g + 3` rules that name at most three pieces each. For every circuit with at most
`g` gates there is a setting of the switches with which the box is the machine of this circuit. -/
theorem slim_box (V : Type) [Listed V] (n g d : Nat) (hn : size V = n)
    (room : 2 * n + 3 * g + 1 ≤ 2 ^ (d + 1)) :
    ∃ F : List (Rule (Knobs (d + 1) ⊕ Piece V (15 * ((d + 1) * 2 ^ d) + g))),
      Short F ∧
      size (Knobs (d + 1)) = 6 * ((d + 1) * 2 ^ d) ∧
      size (Piece V (15 * ((d + 1) * 2 ^ d) + g)) = 45 * ((d + 1) * 2 ^ d) + 4 * n + 3 * g + 4 ∧
      F.length = 105 * ((d + 1) * 2 ^ d) + 10 * n + 7 * g + 3 ∧
      ∀ g', g' ≤ g → ∀ (C : Gates (Input V Empty) g') (out : Input V Empty ⊕ Fin g'),
        ∃ σ : Knobs (d + 1) → Bool,
          ∀ (P : Type) (Z : Puzzle P) (pos : (V → Bool) → P),
            Right C out (fun e => e.elim) pos Z →
            ((Z.Undoable ∧ ∀ p, ∃ x, pos x = p) ↔
              Plays (Setting F σ) (fun s => pos (shown s)) Z
                (90 * ((d + 1) * 2 ^ d) + 4 * n + 6 * g + 6)) := by
  obtain ⟨U, w, h⟩ := slim_universal (J := Input V Empty) g d (by rw [size_bits, hn]; exact room)
    (bits : Input V Empty → Input V (Knobs (d + 1))) .inr
  refine ⟨rules U w, rules_short U w, size_knobs (d + 1), ?_, ?_, ?_⟩
  · rw [size_piece, hn]
    omega
  · rw [rules_count, hn]
    omega
  · intro g' le C out
    obtain ⟨σ, hσ⟩ := h g' le C out
    refine ⟨σ, fun P Z pos right => ?_⟩
    have e : 90 * ((d + 1) * 2 ^ d) + 4 * n + 6 * g + 6 =
        4 * size V + 6 * (15 * ((d + 1) * 2 ^ d) + g) + 6 := by
      rw [hn]
      omega
    rw [e]
    exact box_plays hσ right

/-- A machine that plays a puzzle quickly also plays it slowly enough for any larger bound. -/
theorem plays_mono {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {d d' : Nat}
    (a : Plays L read Z d) (h : d ≤ d') : Plays L read Z d' where
  shows := a.shows
  same := a.same
  quick k s t ls lt r :=
    let ⟨m, hm, p⟩ := a.quick k s t ls lt r
    ⟨m, Nat.le_trans hm (Nat.mul_le_mul_left _ h), p⟩

/-- **One slim box plays every puzzle with a simple move test.** Write `N = 2 n + 3 g + 1` and
`M = N (log N + 1)`, where the logarithm has base two and is rounded down. The box has at most `6 M`
switches, `49 M` pieces and `110 M` rules that name at most three pieces each. For every puzzle
with a move test of at most `g` gates on pictures of `n` bits the switches can be set once so that
the box is this puzzle. -/
theorem one_slim_box (n g : Nat) :
    ∃ (S K : Type) (_ : Listed S) (_ : Listed K) (F : List (Rule (S ⊕ K)))
      (read : (K → Bool) → Fin n → Bool),
      Short F ∧
      size S ≤ 6 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      size K ≤ 49 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      F.length ≤ 110 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Simple n g Z pos →
        ∃ σ : S → Bool, Plays (Setting F σ) (fun s => pos (read s)) Z
          (96 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 3 * g + 1 := ⟨_, rfl⟩
  rw [← hN]
  have room : 2 * n + 3 * g + 1 ≤ 2 ^ (N.log2 + 1) := by
    rw [← hN]
    exact Nat.le_of_lt Nat.lt_log2_self
  have B : (N.log2 + 1) * 2 ^ N.log2 ≤ N * (N.log2 + 1) := by
    rw [Nat.mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have M : N ≤ N * (N.log2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨F, short, hS, hK, hF, play⟩ := slim_box (Fin n) n g N.log2 size_fin room
  refine ⟨_, _, inferInstance, inferInstance, F, shown, short, ?_, ?_, ?_, ?_⟩
  · rw [hS]; omega
  · rw [hK]; omega
  · rw [hF]; omega
  · intro P Z pos simple
    obtain ⟨g', le, C, out, right⟩ := simple.test
    obtain ⟨σ, hσ⟩ := play g' le C out
    exact ⟨σ, plays_mono ((hσ P Z pos right).1 ⟨simple.undo, simple.onto⟩) (by omega)⟩

/-! ### Counting -/

/-- There is no room for more than `b` different numbers below `b`. -/
theorem pigeons : ∀ (a b : Nat) (f : Nat → Nat), (∀ i, i < a → f i < b) →
    (∀ i j, i < a → j < a → f i = f j → i = j) → a ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, small, _ => absurd (small 0 (Nat.succ_pos a)) (Nat.not_lt_zero _)
  | a + 1, b + 1, f, small, inj => by
    refine Nat.succ_le_succ (pigeons a b (fun i => if f i = b then f a else f i) ?_ ?_)
    · intro i hi
      have h1 := small i (by omega)
      have h2 := small a (by omega)
      show (if f i = b then f a else f i) < b
      by_cases e : f i = b
      · rw [if_pos e]
        have ne : f a ≠ b := fun e' => by
          have := inj i a (by omega) (by omega) (e.trans e'.symm)
          omega
        omega
      · rw [if_neg e]
        omega
    · intro i j hi hj e
      have e' : (if f i = b then f a else f i) = if f j = b then f a else f j := e
      by_cases h1 : f i = b
      · by_cases h2 : f j = b
        · exact inj i j (by omega) (by omega) (h1.trans h2.symm)
        · rw [if_pos h1, if_neg h2] at e'
          have := inj a j (by omega) (by omega) e'
          omega
      · by_cases h2 : f j = b
        · rw [if_neg h1, if_pos h2] at e'
          have := inj i a (by omega) (by omega) e'
          omega
        · rw [if_neg h1, if_neg h2] at e'
          exact inj i j (by omega) (by omega) e'

/-- The positions of the switches in the list, read as a binary number. -/
def code (σ : S → Bool) : List S → Nat
  | [] => 0
  | a :: l => 2 * code σ l + (σ a).toNat

theorem code_lt (σ : S → Bool) : ∀ l : List S, code σ l < 2 ^ l.length
  | [] => Nat.one_pos
  | a :: l => by
    have ih := code_lt σ l
    have b : (σ a).toNat ≤ 1 := by cases σ a <;> decide
    show 2 * code σ l + (σ a).toNat < 2 ^ (l.length + 1)
    rw [Nat.pow_succ]
    omega

theorem code_inj {σ τ : S → Bool} : ∀ l : List S, code σ l = code τ l → ∀ a, a ∈ l → σ a = τ a
  | [], _, _, h => absurd h (List.not_mem_nil _)
  | c :: l, e, a, h => by
    have e' : 2 * code σ l + (σ c).toNat = 2 * code τ l + (τ c).toNat := e
    have b1 : (σ c).toNat ≤ 1 := by cases σ c <;> decide
    have b2 : (τ c).toNat ≤ 1 := by cases τ c <;> decide
    rcases List.mem_cons.1 h with h | h
    · subst h
      have b : (σ a).toNat = (τ a).toNat := by omega
      revert b
      cases σ a <;> cases τ a <;> simp
    · exact code_inj l (by omega) a h

/-- `b` switches have at most `2 ^ b` settings. -/
theorem settings [Listed S] (a : Nat) (f : Nat → S → Bool)
    (inj : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ 2 ^ size S :=
  pigeons a _ (fun i => code (f i) Listed.all) (fun i _ => code_lt (f i) Listed.all)
    fun i j hi hj e => inj i j hi hj (funext fun s => code_inj Listed.all e s (Listed.complete s))

/-- The product of the numbers from `1` to `m`. -/
def factorial : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * factorial m

theorem factorial_pos : ∀ m, 0 < factorial m
  | 0 => Nat.one_pos
  | m + 1 => Nat.mul_pos (Nat.succ_pos m) (factorial_pos m)

/-- A list of permutations of the numbers below `m`, numbered from `0` to `factorial m - 1`. The
number `m` goes to `i / factorial m`, which swaps places with `m`. -/
def perm : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | m + 1, i, x =>
    if x = m then i / factorial m
    else if perm m (i % factorial m) x = i / factorial m then m
    else perm m (i % factorial m) x

/-- The inverse permutations. -/
def back : Nat → Nat → Nat → Nat
  | 0, _, y => y
  | m + 1, i, y =>
    if y = i / factorial m then m
    else if y = m then back m (i % factorial m) (i / factorial m)
    else back m (i % factorial m) y

theorem top_lt {m i : Nat} (h : i < factorial (m + 1)) : i / factorial m < m + 1 :=
  (Nat.div_lt_iff_lt_mul (factorial_pos m)).2 h

theorem rest_lt (m i : Nat) : i % factorial m < factorial m := Nat.mod_lt _ (factorial_pos m)

theorem perm_lt : ∀ (m i x : Nat), i < factorial m → x < m → perm m i x < m
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, x, hi, hx => by
    have a := top_lt hi
    show (if x = m then i / factorial m else if perm m (i % factorial m) x = i / factorial m then m
      else perm m (i % factorial m) x) < m + 1
    by_cases e : x = m
    · rw [if_pos e]; exact a
    · rw [if_neg e]
      have b := perm_lt m (i % factorial m) x (rest_lt m i) (by omega)
      split <;> omega

theorem back_lt : ∀ (m i y : Nat), i < factorial m → y < m → back m i y < m
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, y, hi, hy => by
    have a := top_lt hi
    show (if y = i / factorial m then m else if y = m then back m (i % factorial m) (i / factorial m)
      else back m (i % factorial m) y) < m + 1
    by_cases e : y = i / factorial m
    · rw [if_pos e]; omega
    · rw [if_neg e]
      by_cases e' : y = m
      · rw [if_pos e']
        have b := back_lt m (i % factorial m) (i / factorial m) (rest_lt m i) (by omega)
        omega
      · rw [if_neg e']
        have b := back_lt m (i % factorial m) y (rest_lt m i) (by omega)
        omega

theorem back_perm : ∀ (m i x : Nat), i < factorial m → x < m → back m i (perm m i x) = x
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, x, _, hx => by
    have r := rest_lt m i
    show back (m + 1) i (if x = m then i / factorial m
      else if perm m (i % factorial m) x = i / factorial m then m
      else perm m (i % factorial m) x) = x
    by_cases e : x = m
    · rw [if_pos e]
      show (if i / factorial m = i / factorial m then m else _) = x
      rw [if_pos rfl, e]
    · rw [if_neg e]
      have b := perm_lt m (i % factorial m) x r (by omega)
      have ih := back_perm m (i % factorial m) x r (by omega)
      by_cases e' : perm m (i % factorial m) x = i / factorial m
      · rw [if_pos e']
        show (if m = i / factorial m then m else if m = m then
          back m (i % factorial m) (i / factorial m) else _) = x
        rw [if_neg (by omega), if_pos rfl, ← e', ih]
      · rw [if_neg e']
        show (if perm m (i % factorial m) x = i / factorial m then m
          else if perm m (i % factorial m) x = m then _
          else back m (i % factorial m) (perm m (i % factorial m) x)) = x
        rw [if_neg e', if_neg (by omega), ih]

theorem perm_back : ∀ (m i y : Nat), i < factorial m → y < m → perm m i (back m i y) = y
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, y, hi, hy => by
    have a := top_lt hi
    have r := rest_lt m i
    show perm (m + 1) i (if y = i / factorial m then m
      else if y = m then back m (i % factorial m) (i / factorial m)
      else back m (i % factorial m) y) = y
    by_cases e : y = i / factorial m
    · rw [if_pos e]
      show (if m = m then i / factorial m else _) = y
      rw [if_pos rfl, e]
    · rw [if_neg e]
      by_cases e' : y = m
      · rw [if_pos e']
        have b := back_lt m (i % factorial m) (i / factorial m) r (by omega)
        have ih := perm_back m (i % factorial m) (i / factorial m) r (by omega)
        show (if back m (i % factorial m) (i / factorial m) = m then _
          else if perm m (i % factorial m) (back m (i % factorial m) (i / factorial m)) =
            i / factorial m then m else _) = y
        rw [if_neg (by omega), if_pos ih, e']
      · rw [if_neg e']
        have b := back_lt m (i % factorial m) y r (by omega)
        have ih := perm_back m (i % factorial m) y r (by omega)
        show (if back m (i % factorial m) y = m then _
          else if perm m (i % factorial m) (back m (i % factorial m) y) = i / factorial m then _
          else perm m (i % factorial m) (back m (i % factorial m) y)) = y
        rw [if_neg (by omega), ih, if_neg e]

/-- Different numbers give different permutations. -/
theorem perm_inj : ∀ (m i j : Nat), i < factorial m → j < factorial m →
    (∀ x, x < m → perm m i x = perm m j x) → i = j
  | 0, i, j, hi, hj, _ => by
    have hi' : i < 1 := hi
    have hj' : j < 1 := hj
    omega
  | m + 1, i, j, _, _, h => by
    have top : i / factorial m = j / factorial m := by
      have e := h m (Nat.lt_succ_self m)
      have e1 : perm (m + 1) i m = i / factorial m := if_pos rfl
      have e2 : perm (m + 1) j m = j / factorial m := if_pos rfl
      rw [← e1, ← e2, e]
    have rest : i % factorial m = j % factorial m := by
      refine perm_inj m _ _ (rest_lt m i) (rest_lt m j) fun x hx => ?_
      have e := h x (by omega)
      have b1 := perm_lt m (i % factorial m) x (rest_lt m i) hx
      have b2 := perm_lt m (j % factorial m) x (rest_lt m j) hx
      have e1 : perm (m + 1) i x = if perm m (i % factorial m) x = i / factorial m then m
          else perm m (i % factorial m) x := if_neg (by omega)
      have e2 : perm (m + 1) j x = if perm m (j % factorial m) x = j / factorial m then m
          else perm m (j % factorial m) x := if_neg (by omega)
      rw [e1, e2, top] at e
      by_cases c1 : perm m (i % factorial m) x = j / factorial m
      · by_cases c2 : perm m (j % factorial m) x = j / factorial m
        · rw [c1, c2]
        · rw [if_pos c1, if_neg c2] at e
          omega
      · by_cases c2 : perm m (j % factorial m) x = j / factorial m
        · rw [if_neg c1, if_pos c2] at e
          omega
        · rw [if_neg c1, if_neg c2] at e
          exact e
    rw [← Nat.div_add_mod i (factorial m), ← Nat.div_add_mod j (factorial m), top, rest]

/-! ### How many switches every box needs -/

/-- A turn of `2 m` stickers. It swaps the first `m` places in pairs with the last `m` places, and
the number `i` says which place goes with which. -/
def swap (m : Nat) (i : Fin (factorial m)) (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.val < m then ⟨m + perm m i.val x.val, by have := perm_lt m _ _ i.isLt h; omega⟩
  else ⟨back m i.val (x.val - m), by
    have := back_lt m i.val (x.val - m) i.isLt (by have := x.isLt; omega)
    omega⟩

theorem swap_low {m : Nat} (i : Fin (factorial m)) {x : Fin (2 * m)} (h : x.val < m) :
    (swap m i x).val = m + perm m i.val x.val := by
  unfold swap
  rw [dif_pos h]

theorem swap_high {m : Nat} (i : Fin (factorial m)) {x : Fin (2 * m)} (h : ¬ x.val < m) :
    (swap m i x).val = back m i.val (x.val - m) := by
  unfold swap
  rw [dif_neg h]

theorem swap_swap {m : Nat} (i : Fin (factorial m)) (x : Fin (2 * m)) : swap m i (swap m i x) = x := by
  apply Fin.ext
  by_cases h : x.val < m
  · have e := swap_low i h
    rw [swap_high i (by omega), e, Nat.add_sub_cancel_left, back_perm m _ _ i.isLt h]
  · have e := swap_high i h
    have lt := back_lt m i.val (x.val - m) i.isLt (by omega)
    rw [swap_low i (by omega), e, perm_back m _ _ i.isLt (by omega)]
    omega

/-- A machine is at most one puzzle. -/
theorem plays_unique {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z Z' : Puzzle P} {d d' : Nat}
    (a : Plays L read Z d) (b : Plays L read Z' d') {p q : P} (h : Z.move p q) : Z'.move p q := by
  obtain ⟨s, ls, rs⟩ := a.shows p
  obtain ⟨t, lt, rt⟩ := a.shows q
  have go : Z.Route (read s) 1 (read t) := by
    rw [rs, rt]
    exact .move .stay h
  have go' := (b.same 1 s t ls lt).1 ((a.same 1 s t ls lt).2 go)
  rw [rs, rt] at go'
  cases go' with
  | move r h =>
    cases r with
    | stay => exact h

/-- **Few switches are not enough.** Take any box at all. It has switches, some set of legal states
for every setting of the switches, and a fixed reading that shows pictures of `2 m` bits. Suppose
that for every sticker puzzle with one turn that swaps places in pairs there is a setting with which
the box is this puzzle. Then the box has at least as many settings as there are permutations of `m`
things. -/
theorem switches_needed (m : Nat) [Listed S] (L : (S → Bool) → (I → Bool) → Prop)
    (read : (I → Bool) → Fin (2 * m) → Bool)
    (all : ∀ t : Fin (2 * m) → Fin (2 * m), (∀ v, t (t v) = v) →
      ∃ σ d, Plays (L σ) read (stickers [t]) d) : factorial m ≤ 2 ^ size S := by
  open Classical in
  let setting : Nat → S → Bool := fun i =>
    if h : i < factorial m then Classical.choose (all _ (swap_swap ⟨i, h⟩)) else fun _ => false
  have good : ∀ i (h : i < factorial m), ∃ d, Plays (L (setting i)) read (stickers [swap m ⟨i, h⟩]) d := by
    intro i h
    have e : setting i = Classical.choose (all _ (swap_swap ⟨i, h⟩)) := dif_pos h
    rw [e]
    exact Classical.choose_spec (all _ (swap_swap ⟨i, h⟩))
  refine settings _ setting fun i j hi hj e => ?_
  obtain ⟨d, a⟩ := good i hi
  obtain ⟨d', b⟩ := good j hj
  rw [e] at a
  refine perm_inj m i j hi hj fun x hx => ?_
  let v : Fin (2 * m) := ⟨x, by omega⟩
  -- Light only the place that the first turn swaps with `v`. One move of the first puzzle brings the
  -- light to `v`, so one move of the second puzzle does it too.
  have step : (stickers [swap m ⟨i, hi⟩]).move (fun u => decide (u = swap m ⟨i, hi⟩ v))
      fun u => decide (swap m ⟨i, hi⟩ u = swap m ⟨i, hi⟩ v) := by
    refine ⟨fun same => ?_, swap m ⟨i, hi⟩, List.mem_cons_self _ _, fun _ => rfl⟩
    have h := congrFun same v
    have yes : decide (swap m ⟨i, hi⟩ v = swap m ⟨i, hi⟩ v) = true := decide_eq_true rfl
    have eq : v = swap m ⟨i, hi⟩ v := of_decide_eq_true (h.trans yes)
    have val := congrArg Fin.val eq
    rw [swap_low ⟨i, hi⟩ (x := v) hx] at val
    have : v.val = x := rfl
    omega
  obtain ⟨_, t, ht, h⟩ := plays_unique a b step
  have tj : t = swap m ⟨j, hj⟩ := by
    rcases List.mem_cons.1 ht with h | h
    · exact h
    · exact absurd h (List.not_mem_nil _)
  subst tj
  have yes : decide (swap m ⟨i, hi⟩ v = swap m ⟨i, hi⟩ v) = true := decide_eq_true rfl
  have eq : swap m ⟨j, hj⟩ v = swap m ⟨i, hi⟩ v := of_decide_eq_true ((h v).symm.trans yes)
  have val := congrArg Fin.val eq
  rw [swap_low ⟨i, hi⟩ (x := v) hx, swap_low ⟨j, hj⟩ (x := v) hx] at val
  have val' : m + perm m j x = m + perm m i x := val
  omega

/-- A box for all puzzles with a move test of at most `g` gates on pictures of `n` bits. The legal
states are `L σ` when the switches are at `σ`, and a state shows the picture `read s`. For every such
puzzle there is a setting of the switches with which the box is this puzzle. -/
def Box (n g : Nat) (L : (S → Bool) → (I → Bool) → Prop) (read : (I → Bool) → Fin n → Bool) : Prop :=
  ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Simple n g Z pos →
    ∃ σ d, Plays (L σ) (fun s => pos (read s)) Z d

theorem factorial_big (a : Nat) : ∀ b : Nat, a ^ b ≤ factorial (a + b)
  | 0 => factorial_pos a
  | b + 1 => by
    have ih := factorial_big a b
    show a ^ b * a ≤ (a + b + 1) * factorial (a + b)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

/-- **The right order for the number of switches.** Let `m = 2 ^ (e + 1)`. Consider all puzzles with
a move test of at most `14 m + 6` gates on pictures of `2 m` bits. There is a box for them with
`384 (e + 7) 2 ^ e` switches and rules on at most three pieces. Every box for them, whatever its
legal states and its reading are, has at least `e 2 ^ e` switches. So up to a constant factor the
number of switches is the size of the puzzles times its logarithm. -/
theorem order_of_switches (e : Nat) :
    (∃ (S K : Type) (_ : Listed S) (_ : Listed K) (F : List (Rule (S ⊕ K)))
      (read : (K → Bool) → Fin (2 * 2 ^ (e + 1)) → Bool),
      Short F ∧ size S = 384 * ((e + 7) * 2 ^ e) ∧
      Box (2 * 2 ^ (e + 1)) (14 * 2 ^ (e + 1) + 6) (Setting F) read) ∧
    ∀ (S I : Type) (_ : Listed S) (L : (S → Bool) → (I → Bool) → Prop)
      (read : (I → Bool) → Fin (2 * 2 ^ (e + 1)) → Bool),
      Box (2 * 2 ^ (e + 1)) (14 * 2 ^ (e + 1) + 6) L read → e * 2 ^ e ≤ size S := by
  have two : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
  have pos : 0 < 2 ^ e := Nat.pos_pow_of_pos e (by decide)
  constructor
  · have big : 2 ^ (e + 6) = 64 * 2 ^ e := by rw [Nat.pow_add, Nat.mul_comm]
    have big' : 2 ^ (e + 6 + 1) = 128 * 2 ^ e := by rw [Nat.pow_succ, big]; omega
    obtain ⟨F, short, hS, _, _, play⟩ := slim_box (Fin (2 * 2 ^ (e + 1))) _
      (14 * 2 ^ (e + 1) + 6) (e + 6) size_fin (by rw [big', two]; omega)
    refine ⟨_, _, inferInstance, inferInstance, F, shown, short, ?_, ?_⟩
    · rw [hS, big, Nat.mul_left_comm (e + 6 + 1)]
      show 6 * (64 * ((e + 7) * 2 ^ e)) = _
      omega
    · intro P Z pos simple
      obtain ⟨g', le, C, out, right⟩ := simple.test
      obtain ⟨σ, hσ⟩ := play g' le C out
      exact ⟨σ, _, (hσ P Z pos right).1 ⟨simple.undo, simple.onto⟩⟩
  · intro S I _ L read box
    have need : factorial (2 ^ (e + 1)) ≤ 2 ^ size S := by
      refine switches_needed (2 ^ (e + 1)) L read fun t tt => ?_
      refine box _ (stickers [t]) id ?_
      have h := stickers_simple (n := 2 * 2 ^ (e + 1)) ⟨0, by rw [two]; omega⟩ [t] fun u hu => by
        refine ⟨t, List.mem_cons_self _ _, fun v => ?_⟩
        rcases List.mem_cons.1 hu with h | h
        · rw [h]; exact tt v
        · exact absurd h (List.not_mem_nil _)
      have count : [t].length * (7 * (2 * 2 ^ (e + 1)) + 3) + 3 = 14 * 2 ^ (e + 1) + 6 := by
        rw [List.length_singleton]
        omega
      rw [count] at h
      exact h
    have many := factorial_big (2 ^ e) (2 ^ e)
    rw [← Nat.pow_mul, ← two] at many
    exact (Nat.pow_le_pow_iff_right (by decide)).1 (Nat.le_trans many need)

end SlimBox

#print axioms SlimBox.slim_universal
#print axioms SlimBox.slim_box
#print axioms SlimBox.one_slim_box
#print axioms SlimBox.switches_needed
#print axioms SlimBox.order_of_switches
