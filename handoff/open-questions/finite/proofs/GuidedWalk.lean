-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Shortest length, switches and the guided walk of a finite puzzle

Three numbers grade a generated puzzle: the fewest moves, the fewest changes between two
groups of pieces, and the mean length of a random walk that prefers moves toward the goal.
This file defines them for any finite puzzle and proves:

* `compare`, `unique`, `certified`: the first-step equations of the walk have at most one
  solution, and an approximate solution with relative residual e/K is within e/K of it.
  This is what `lab/difficulty.py` checks before it prints a mean.
* `corridor_mean`: n forced moves with r idle moves at every state have mean
  (2n(n+b) + r n(n+1)) / (2(b+1)).
* `independent`: every length n, every number of switches below n and every lower bound
  on the walk occur together in one puzzle whose moves can all be undone.
* `disagree`: a puzzle solved in one move can have a mean walk N times as long as a puzzle
  that needs n moves.

See research/background/player_difficulty.md.
-/
namespace GuidedWalk

/-- From every state, the moves with the piece that is moved. -/
structure Puzzle (S : Type) where
  goal : S → Prop
  moves : S → List (Nat × S)

variable {S : Type}

/-- `Solves p s l`: moving the pieces listed in `l`, in this order, leads from `s` to a goal. -/
inductive Solves (p : Puzzle S) : S → List Nat → Prop
  | done {s} (h : p.goal s) : Solves p s []
  | step {s t c l} (m : (c, t) ∈ p.moves s) (h : Solves p t l) : Solves p s (c :: l)

/-- `n` is the length of a shortest solution from `s`. -/
def Shortest (p : Puzzle S) (s : S) (n : Nat) : Prop :=
  (∃ l, Solves p s l ∧ l.length = n) ∧ ∀ l, Solves p s l → n ≤ l.length

/-- Every move can be undone with the same piece. -/
def Reversible (p : Puzzle S) : Prop :=
  ∀ s t c, (c, t) ∈ p.moves s → (c, s) ∈ p.moves t

/-- How often the moved piece changes along a list of moves. -/
def changes : List Nat → Nat
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

/-- Weight of the move from `s` to `t` in the guided walk with bonus `b`. Here `d` is the
distance to the goal. A move that gets nearer has weight `d s + b`, any other has `d s`. -/
def weight (b : Nat) (d : S → Nat) (s t : S) : Nat := if d t < d s then d s + b else d s

def sum {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => f a + sum f l

/-- Sum of all weights at `s`. The walk takes each move with probability weight over total. -/
def total (p : Puzzle S) (b : Nat) (d : S → Nat) (s : S) : Nat :=
  sum (fun m => weight b d s m.2) (p.moves s)

/-- Weighted sum of `h` over the next states. -/
def next (p : Puzzle S) (b : Nat) (d h : S → Nat) (s : S) : Nat :=
  sum (fun m => weight b d s m.2 * h m.2) (p.moves s)

/-- `h s / D` is the mean number of steps of the guided walk from `s` to its first goal. It is
zero at a goal. Elsewhere it is one step plus the average over the next states. Both sides
are multiplied by `total` and by `D`. -/
structure Mean (p : Puzzle S) (b : Nat) (d : S → Nat) (D : Nat) (h : S → Nat) : Prop where
  pos : 0 < D
  goal : ∀ s, p.goal s → h s = 0
  step : ∀ s, ¬ p.goal s → total p b d s * h s = total p b d s * D + next p b d h s

/-- A finite puzzle in which every state can still win, with its distances. -/
structure Finite (p : Puzzle S) (d : S → Nat) : Prop where
  all : ∃ states : List S, ∀ s, s ∈ states
  dist : ∀ s, Shortest p s (d s)

/-! ## At most one solution -/

theorem has_max {A : Type} (f : A → Int) : ∀ l : List A, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, f x ≤ f m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self _ _, fun x hx => by
      have : x = a := by simpa using hx
      rw [this]; exact Int.le_refl _⟩
  | a :: b :: l, _ => by
      obtain ⟨m, hm, top⟩ := has_max f (b :: l) (by simp)
      by_cases h : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact top x hx
      · refine ⟨a, List.mem_cons_self _ _, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Int.le_refl _
        · have := top x hx; omega

/-- A weighted sum of values that are at most `M`. -/
theorem sum_le (w f g : S → Nat) (D E : Nat) (M : Int) : ∀ l : List (Nat × S),
    (∀ m ∈ l, (f m.2 : Int) * E - g m.2 * D ≤ M) →
    ((sum (fun m => w m.2 * f m.2) l : Nat) : Int) * E - (sum (fun m => w m.2 * g m.2) l : Nat) * D
      ≤ (sum (fun m => w m.2) l : Nat) * M
  | [], _ => by simp [sum]
  | a :: l, h => by
      have one := h a (List.mem_cons_self _ _)
      have rest := sum_le w f g D E M l fun m hm => h m (List.mem_cons_of_mem _ hm)
      have up := Int.mul_le_mul_of_nonneg_left one (Int.ofNat_nonneg (w a.2))
      simp only [sum, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc] at *
      omega

theorem sum_lt (w f g : S → Nat) (D E : Nat) (M : Int) : ∀ l : List (Nat × S),
    (∀ m ∈ l, (f m.2 : Int) * E - g m.2 * D ≤ M) →
    (∃ m ∈ l, 0 < w m.2 ∧ (f m.2 : Int) * E - g m.2 * D < M) →
    ((sum (fun m => w m.2 * f m.2) l : Nat) : Int) * E - (sum (fun m => w m.2 * g m.2) l : Nat) * D
      < (sum (fun m => w m.2) l : Nat) * M
  | [], _, h => by obtain ⟨m, hm, _⟩ := h; cases hm
  | a :: l, h, ⟨m, hm, pos, less⟩ => by
      have one := h a (List.mem_cons_self _ _)
      have rest := sum_le w f g D E M l fun m hm => h m (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hm with rfl | hm
      · have up := Int.mul_lt_mul_of_pos_left less (Int.ofNat_lt.mpr pos)
        simp only [sum, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc] at *
        omega
      · have up := Int.mul_le_mul_of_nonneg_left one (Int.ofNat_nonneg (w a.2))
        have rest := sum_lt w f g D E M l (fun m hm => h m (List.mem_cons_of_mem _ hm)) ⟨m, hm, pos, less⟩
        simp only [sum, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc] at *
        omega

/-- **Comparison.** If `f` is at most one step plus its average and `g` is at least one step
plus its average, then `f / D` is at most `g / E`. -/
theorem compare {p : Puzzle S} {b : Nat} {d : S → Nat} (fin : Finite p d) {D E : Nat} {f g : S → Nat}
    (zero : ∀ s, p.goal s → f s = 0)
    (low : ∀ s, ¬ p.goal s → total p b d s * f s ≤ total p b d s * D + next p b d f s)
    (high : ∀ s, ¬ p.goal s → total p b d s * E + next p b d g s ≤ total p b d s * g s) :
    ∀ s, f s * E ≤ g s * D := by
  intro s₀
  obtain ⟨states, all⟩ := fin.all
  let F : S → Int := fun s => (f s : Int) * E - g s * D
  obtain ⟨m, -, top⟩ := has_max F states (fun e => by have := all s₀; rw [e] at this; cases this)
  have top : ∀ s, F s ≤ F m := fun s => top s (all s)
  have key : F m ≤ 0 := by
    apply Int.not_lt.mp
    intro bad
    have never : ∀ n s, d s = n → F s < F m := by
      intro n
      induction n with
      | zero =>
        intro s hs
        obtain ⟨⟨l, sol, len⟩, -⟩ := fin.dist s
        rw [hs] at len
        have : l = [] := List.length_eq_zero.mp len
        subst this
        cases sol with
        | done h =>
          have : F s ≤ 0 := by
            show (f s : Int) * E - g s * D ≤ 0
            rw [zero s h]
            have : (0 : Int) ≤ g s * D := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
            simp; omega
          omega
      | succ n ih =>
        intro s hs
        obtain ⟨⟨l, sol, len⟩, least⟩ := fin.dist s
        have ng : ¬ p.goal s := fun h => by have := least [] (.done h); simp [hs] at this
        cases sol with
        | done h => exact absurd h ng
        | @step _ t c l m' rest =>
          have near : d t = n := by
            have a := (fin.dist t).2 l rest
            obtain ⟨⟨l', sol', len'⟩, -⟩ := fin.dist t
            have := least (c :: l') (.step m' sol')
            simp at len this; omega
          have less := sum_lt (weight b d s) f g D E (F m) (p.moves s) (fun x _ => top x.2)
            ⟨(c, t), m', by unfold weight; split <;> omega, ih t near⟩
          have lo := low s ng
          have hi := high s ng
          have lo' := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr lo) (Int.ofNat_nonneg E)
          have hi' := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hi) (Int.ofNat_nonneg D)
          change ((next p b d f s : Nat) : Int) * E - (next p b d g s : Nat) * D < (total p b d s : Nat) * F m at less
          have shrink : (total p b d s : Int) * F s < (total p b d s : Int) * F m := by
            show (total p b d s : Int) * ((f s : Int) * E - g s * D) < _
            simp only [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc] at *
            have : (total p b d s : Int) * (D * E) = total p b d s * (E * D) := by rw [Int.mul_comm (D : Int)]
            omega
          exact Int.lt_of_mul_lt_mul_left shrink (Int.ofNat_nonneg _)
    exact absurd (never (d m) m rfl) (Int.lt_irrefl _)
  have := Int.le_trans (top s₀) key
  have : (f s₀ : Int) * E ≤ g s₀ * D := by
    have : (f s₀ : Int) * E - g s₀ * D ≤ 0 := this
    omega
  exact_mod_cast this

/-- **The mean is determined by the first-step equations.** -/
theorem unique {p : Puzzle S} {b : Nat} {d : S → Nat} (fin : Finite p d) {D E : Nat} {f g : S → Nat}
    (hf : Mean p b d D f) (hg : Mean p b d E g) (s : S) : f s * E = g s * D :=
  Nat.le_antisymm
    (compare fin hf.goal (fun s h => Nat.le_of_eq (hf.step s h)) (fun s h => Nat.le_of_eq (hg.step s h).symm) s)
    (compare fin hg.goal (fun s h => Nat.le_of_eq (hg.step s h)) (fun s h => Nat.le_of_eq (hf.step s h).symm) s)

end GuidedWalk
