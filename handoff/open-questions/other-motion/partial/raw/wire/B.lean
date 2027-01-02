-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
open Motion
namespace WirePuzzles

variable {P : Type} {n : Nat}

/-- Which rings are on the bar. -/
abbrev Bar (n : Nat) := Fin n → Bool

/-- Ring `i` goes on the bar or comes off it. -/
def turn (s : Bar n) (i : Fin n) : Bar n := fun j => if j = i then !s j else s j

/-- The rings before ring `i` show one of its patterns. -/
def Free (ways : Nat → List (Nat → Bool)) (s : Bar n) (i : Fin n) : Prop :=
  ∃ w, w ∈ ways i.1 ∧ ∀ j : Fin n, j.1 < i.1 → s j = w j.1

theorem turn_ne (s : Bar n) (i : Fin n) : turn s i ≠ s := by
  intro e
  have := congrFun e i
  simp only [turn, if_true] at this
  cases h : s i <;> rw [h] at this <;> exact absurd this (by decide)

/-- The puzzle whose positions are all settings of `n` rings. A move takes one ring on or off. -/
def rings (n : Nat) (ways : Nat → List (Nat → Bool)) : Puzzle (Bar n) where
  move s t := ∃ i, Free ways s i ∧ t = turn s i
  changes s := fun ⟨i, _, e⟩ => turn_ne s i e.symm

/-- The rings as a mechanism. The player sees `look`. -/
def wire (n : Nat) (ways : Nat → List (Nat → Bool)) (look : Bar n → P) : Mech P :=
  ⟨Bar n, (rings n ways).move, look⟩

/-- Plain rings. `round i j` says that ring `i` goes round the post of ring `j`. Then ring `i`
passes the bar exactly when the earlier rings on the bar are those whose posts it goes round. -/
def plain (round : Nat → Nat → Bool) : Nat → List (Nat → Bool) := fun i => [round i]

theorem turn_turn (s : Bar n) (i : Fin n) : turn (turn s i) i = s := by
  funext j
  by_cases h : j = i <;> simp [turn, h]

theorem rings_fair {ways} {s t : Bar n} : (rings n ways).move s t → (rings n ways).move t s := by
  intro ⟨i, ⟨w, mem, h⟩, e⟩
  subst e
  refine ⟨i, ⟨w, mem, fun j lt => ?_⟩, (turn_turn s i).symm⟩
  have ne : j ≠ i := fun e => by rw [e] at lt; exact Nat.lt_irrefl _ lt
  simp only [turn, if_neg ne]
  exact h j lt

theorem wire_fair (n : Nat) (ways) (look : Bar n → P) : (wire n ways look).Fair :=
  fun _ _ h => rings_fair h

/-! ### One ring more -/

def cut (s : Bar (n + 1)) : Bar n := fun i => s i.castSucc
def put (s : Bar n) (b : Bool) : Bar (n + 1) := fun i => if h : i.1 < n then s ⟨i.1, h⟩ else b
/-- The last ring. -/
def top (s : Bar (n + 1)) : Bool := s (Fin.last n)

@[simp] theorem cut_put (s : Bar n) (b : Bool) : cut (put s b) = s := by
  funext i; simp [cut, put]
@[simp] theorem top_put (s : Bar n) (b : Bool) : top (put s b) = b := by
  simp [top, put]
theorem put_cut (s : Bar (n + 1)) : put (cut s) (top s) = s := by
  funext i
  by_cases h : i.1 < n
  · simp [put, cut, h, Fin.castSucc, Fin.castAdd, Fin.castLE]
  · have : i = Fin.last n := Fin.ext (by simp; omega)
    subst this; simp [put, top]

theorem same_bar {s t : Bar (n + 1)} (a : cut s = cut t) (b : top s = top t) : s = t := by
  rw [← put_cut s, ← put_cut t, a, b]

/-- The first `n` values of a pattern. -/
def read (n : Nat) (w : Nat → Bool) : Bar n := fun i => w i.1

/-- **A move of `n + 1` rings** is a move of the first `n`, or the last ring moves while the
others show one of its patterns. -/
theorem move_iff {ways} {s t : Bar (n + 1)} : (rings (n + 1) ways).move s t ↔
    (top s = top t ∧ (rings n ways).move (cut s) (cut t)) ∨
      (cut s = cut t ∧ top t = !top s ∧ ∃ w, w ∈ ways n ∧ cut s = read n w) := by
  constructor
  · intro ⟨i, ⟨w, mem, h⟩, e⟩
    subst e
    by_cases lt : i.1 < n
    · left
      have ne : Fin.last n ≠ i := fun e => by rw [← e] at lt; simp at lt
      refine ⟨by simp [top, turn, ne], ⟨i.1, lt⟩, ⟨w, mem, fun j lt' => h j.castSucc lt'⟩, ?_⟩
      funext j
      simp only [cut, turn, Fin.ext_iff, Fin.coe_castSucc]
    · right
      have e : i = Fin.last n := Fin.ext (by simp; omega)
      subst e
      refine ⟨?_, by simp [top, turn], w, mem, ?_⟩
      · funext j
        have : j.castSucc ≠ Fin.last n := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        simp [cut, turn, this]
      · funext j
        exact h j.castSucc (by simp)
  · rintro (⟨a, i, ⟨w, mem, h⟩, e⟩ | ⟨a, b, w, mem, h⟩)
    · refine ⟨i.castSucc, ⟨w, mem, fun j lt => ?_⟩, same_bar ?_ ?_⟩
      · have lt' : j.1 < i.1 := lt
        exact h ⟨j.1, by omega⟩ lt'
      · rw [e]; funext j
        simp only [cut, turn, Fin.ext_iff, Fin.coe_castSucc]
      · have : Fin.last n ≠ i.castSucc := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        rw [← a]; simp [top, turn, this]
    · refine ⟨Fin.last n, ⟨w, mem, fun j lt => ?_⟩, same_bar ?_ ?_⟩
      · exact congrFun h ⟨j.1, lt⟩
      · rw [← a]; funext j
        have : j.castSucc ≠ Fin.last n := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        simp [cut, turn, this]
      · rw [b]; simp [top, turn]

theorem bar_zero (s t : Bar 0) : s = t := funext fun i => i.elim0

/-- All settings of `n` rings. -/
def bars : (n : Nat) → List (Bar n)
  | 0 => [fun i => i.elim0]
  | n + 1 => (bars n).map (put · false) ++ (bars n).map (put · true)

theorem bars_complete : (n : Nat) → ∀ s : Bar n, s ∈ bars n
  | 0, s => by rw [bar_zero s]; exact List.mem_singleton.2 rfl
  | n + 1, s => by
    have h := bars_complete n (cut s)
    rw [← put_cut s]
    cases top s
    · exact List.mem_append_left _ (List.mem_map_of_mem _ h)
    · exact List.mem_append_right _ (List.mem_map_of_mem _ h)

theorem bars_length : (n : Nat) → (bars n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [bars, bars_length n, Nat.pow_succ]; omega

instance : Listed (Bar n) := ⟨bars n, bars_complete n⟩

/-- **Rings add nothing that loose blocks can't do.** They play like a finite mechanism, and every
move can be taken back. -/
theorem wire_small (n : Nat) (ways) (look : Bar n → P) : (wire n ways look).Small :=
  ⟨wire n ways look, ⟨inferInstanceAs (Listed (Bar n))⟩, Alike.refl _⟩

end WirePuzzles
#print axioms WirePuzzles.wire_small
#check @WirePuzzles.move_iff
example : (1:Nat) = 2 := rfl
