/-!
Boards side by side with any prescribed switch times, for
research/tilt/corner_slope.md. Append to CornerSlope.lean, CornerBlock.lean,
LatticeBoard.lean, PlanarBoard.lean, BypassBoard.lean and
BoardProduct.lean, in this order, and check with Lean 4.12 and --stdin.

Take a list T of m numbers. Board i is the Bypass board with forward price
T i + 3 and has its own four calls. All beads start in unknown cells, and
one keeper may drop k calls from the whole script. Each further loss costs
two calls on every board, and a third one on each board with k below T i.
-/
namespace SwitchTimes
open LatticeBoard BypassBoard

variable {m : Nat} (T : Fin m → Nat)

def table (i : Fin m) := (bypass (T i+3)).step
def home (i : Fin m) := (bypass (T i+3)).home

def cost (k : Nat) : Nat := BoardProduct.total (fun i => min (3*(k+1)) (T i+3+2*k)) (every m)

/-- The cheapest script for all boards together has exactly this length. -/
theorem exact (k : Nat) :
    CornerSlope.Shortest (BoardProduct.step (table T)) (home T) k (cost T k) :=
  BoardProduct.shortest_sum (every_nodup m) mem_every fun i =>
    BypassBoard.price (Nat.le_add_left 3 (T i)) k

def waiting (k : Nat) : Nat := ((every m).filter fun i => decide (k < T i)).length

theorem increment (k : Nat) : cost T (k+1) = cost T k + 2*m + waiting T k := by
  have all : ∀ l : List (Fin m),
      BoardProduct.total (fun i => min (3*(k+1+1)) (T i+3+2*(k+1))) l =
      BoardProduct.total (fun i => min (3*(k+1)) (T i+3+2*k)) l + 2*l.length +
        (l.filter fun i => decide (k < T i)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [BoardProduct.total,BoardProduct.total,ih,List.length_cons]
      by_cases h : k < T i
      · rw [List.filter_cons_of_pos (by simpa using h),List.length_cons]
        omega
      rw [List.filter_cons_of_neg (by simpa using h)]
      omega
  have := all (every m)
  rwa [every_length] at this

end SwitchTimes
