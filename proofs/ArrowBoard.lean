import PairGates
import PairBoard
import ArrowChain
/-!
A board for every graph without any hidden bar. Each side is an arrow chain, so a graph on n
vertices needs 2n bars with at most four positions each. All contacts are between pairs.
-/

namespace PairGates

section
variable {n : Nat} {G : Fin n → Fin n → Prop} {i j : Fin n} {p q : Bool × Fin n → Nat}

/-- Two arrow chains with a post at every pair of different vertices without an edge. -/
def arrowBoard (n : Nat) (G : Fin n → Fin n → Prop) : Machine (Bool × Fin n) :=
  facing (fun _ => arrows n) (heads n) fun v w => ¬(v = w ∨ G v w)

/-- **A board without hidden bars for every graph.** -/
theorem arrow_board (pos : 0 < n) (G : Fin n → Fin n → Prop) :
    Realizes (arrowBoard n G) (double (heads n)) (Board G) :=
  facing_board fun _ => arrows_exact pos

theorem arrow_board_short (l : Bool × Fin n) : (arrowBoard n G).top l ≤ 3 := arrows_short l.2

/-- The board connects two vertices exactly when the graph does. -/
theorem arrow_board_reach (sym : ∀ x y, G x y → G y x) (lp : (arrowBoard n G).Legal p)
    (lq : (arrowBoard n G).Legal q) (hp : (double (heads n)).read p = diag i)
    (hq : (double (heads n)).read q = diag j) :
    Steps (arrowBoard n G) p q ↔ ∃ m, Hop G i j m := by
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [steps_play (double (heads n)),(arrow_board pos G).reach lp lq,hp,hq]
  exact board_connected sym i j

/-- Between poses over different vertices at distance m the least number of switches is 2m+2. -/
theorem arrow_board_price (sym : ∀ x y, G x y → G y x) (lp : (arrowBoard n G).Legal p)
    (lq : (arrowBoard n G).Legal q) (hp : (double (heads n)).read p = diag i)
    (hq : (double (heads n)).read q = diag j) (ne : i ≠ j) (N : Nat) :
    Least (fun k => ∃ w, Play ((arrowBoard n G).play (double (heads n))) p w q ∧ w.length = k) N ↔
      ∃ m, Least (Hop G i j) m ∧ N = 2*m+2 := by
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [(arrow_board pos G).distance lp lq N,hp,hq]
  exact board_distance sym ne N

end

end PairGates
