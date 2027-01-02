-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Two cell models whose square operations need an extra station

A cell is an increasing list of stations with a word. The empty word is the base cell.
Otherwise the word holds `p - 1` bits, not all zero, on the first `p` stations of the
list, and the remaining stations, at least one, sit at the tip of a suspension.
`cells m n` lists the cells on `m` stations whose words have at most `n` ones. This is
the colored model of the suspension of real projective `n`-space.

The theorems give explicit cycles and evaluate on them the cochain formulas of the
Pontryagin square (five stations) and of a Steenrod square (six stations). The values
are nonzero. That these formulas vanish on every board with fewer stations, and that
the model has the stated homotopy type, is proved in the note and not here.
-/

namespace SquareStations

abbrev Cell := List Nat × List Nat

/-- Bits between kept positions: sums modulo two of the bits that are merged. -/
def merge (word : List Nat) : List Nat → List Nat
  | a :: b :: rest => (((word.drop a).take (b - a)).foldl (· + ·) 0) % 2 :: merge word (b :: rest)
  | _ => []

/-- Keep the listed positions of a cell. -/
def restrict (c : Cell) (keep : List Nat) : Cell :=
  let low := keep.filter (· < c.2.length + 1)
  let bits := merge c.2 low
  (keep.map fun j => c.1.getD j 0,
    if bits.any (· != 0) && low.length < keep.length then bits else [])

def drop (c : Cell) (j : Nat) : Cell :=
  restrict c ((List.range c.1.length).filter (· != j))

def sign (j : Nat) : Int := if j % 2 = 0 then 1 else -1

def total (l : List Int) : Int := l.foldl (· + ·) 0

def coboundary (u : Cell → Int) (c : Cell) : Int :=
  total ((List.range c.1.length).map fun j => sign j * u (drop c j))

def interval (a b : Nat) : List Nat := (List.range (b - a)).map (· + a)

/-- The cup product of a cochain of degree `p` with another cochain. -/
def cup (u : Cell → Int) (p : Nat) (v : Cell → Int) (c : Cell) : Int :=
  u (restrict c (interval 0 (p + 1))) * v (restrict c (interval p c.1.length))

/-- Steenrod's cup-one product of cochains of degrees `p` and `q`. -/
def cupOne (u : Cell → Int) (p : Nat) (v : Cell → Int) (q : Nat) (c : Cell) : Int :=
  total ((List.range p).map fun i => sign ((p - i) * (q + 1)) *
    u (restrict c (interval 0 (i + 1) ++ interval (i + q) c.1.length)) *
    v (restrict c (interval i (i + q + 1))))

/-- The cochain of the Pontryagin square of a class of degree two. -/
def pontryagin (u : Cell → Int) (c : Cell) : Int :=
  cup u 2 u c + cupOne u 2 (coboundary u) 3 c

def words : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (words k).bind fun w => [0 :: w, 1 :: w]

def faces : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | _, 0, _ + 1 => []
  | a, m + 1, k + 1 => (faces (a + 1) m k).map (a :: ·) ++ faces (a + 1) m (k + 1)

/-- All cells on `k` of the `m` stations with at most `n` ones in the word. -/
def cells (m n k : Nat) : List Cell :=
  (faces 0 m k).bind fun f => (f, []) ::
    (((List.range (k - 2)).bind fun p => words (p + 1)).filter fun w =>
      let s := w.foldl (· + ·) 0
      0 < s && s ≤ n).map fun w => (f, w)

/-- The generator in degree two counts the triangles with the word `1`. -/
def gen (c : Cell) : Int := if c.2 = [1] then 1 else 0

def pairing (z : List (Int × Cell)) (u : Cell → Int) : Int :=
  total (z.map fun t => t.1 * u t.2)

/-- The coefficient of the cell `c` in the boundary of the chain `z`. -/
def boundaryAt (z : List (Int × Cell)) (c : Cell) : Int :=
  pairing z (coboundary fun x => if x = c then 1 else 0)

def five : List Nat := [0, 1, 2, 3, 4]
def six : List Nat := [0, 1, 2, 3, 4, 5]

/-- An integral cycle carrying the top class of the five-station model. -/
def cycleFive : List (Int × Cell) :=
  [(1, five, []), (-1, five, [0, 0, 1]), (1, five, [0, 1, 0]), (-1, five, [0, 1, 1]), (-1, five, [1, 0, 0]),
   (1, five, [1, 0, 1]), (-1, five, [1, 1, 0]), (1, five, [1, 1, 1])]

/-- A cycle modulo two carrying the top class of the six-station model. -/
def cycleSix : List (Int × Cell) :=
  [(1, six, []), (1, six, [0, 0, 0, 1]), (1, six, [0, 0, 1, 0]), (1, six, [0, 0, 1, 1]), (1, six, [0, 1, 0, 0]),
   (1, six, [0, 1, 0, 1]), (1, six, [0, 1, 1, 0]), (1, six, [0, 1, 1, 1]), (1, six, [1, 0, 0, 0]),
   (1, six, [1, 0, 0, 1]), (1, six, [1, 0, 1, 0]), (1, six, [1, 0, 1, 1]), (1, six, [1, 1, 0, 0]),
   (1, six, [1, 1, 0, 1]), (1, six, [1, 1, 1, 0]), (1, six, [1, 1, 1, 1])]

/-- Every facet of a listed cell is listed, in the five-station model and for the top
cells of the six-station model. The five-station model has 5, 10, 20, 25 and 12 cells. -/
theorem models_closed :
    (∀ k ∈ [2, 3, 4, 5], ∀ c ∈ cells 5 3 k, ∀ j ∈ List.range k, drop c j ∈ cells 5 3 (k - 1)) ∧
    (∀ c ∈ cells 6 4 6, ∀ j ∈ List.range 6, drop c j ∈ cells 6 4 5) ∧
    (cells 5 3 1).length = 5 ∧ (cells 5 3 2).length = 10 ∧ (cells 5 3 3).length = 20 ∧
    (cells 5 3 4).length = 25 ∧ (cells 5 3 5).length = 12 :=
  of_decide_eq_true (Eq.refl true)

/-- On five stations there is an integral 4-cycle and an integral lift of a class modulo
two whose ordinary square is even on the cycle, while its Pontryagin square is two
modulo four. -/
theorem pontryagin_survives :
    (∀ c ∈ cells 5 3 4, boundaryAt cycleFive c = 0) ∧
    (∀ c ∈ cells 5 3 4, coboundary gen c % 2 = 0) ∧
    pairing cycleFive (cup gen 2 gen) % 2 = 0 ∧
    pairing cycleFive (pontryagin gen) % 4 = 2 :=
  of_decide_eq_true (Eq.refl true)

/-- Half the coboundary of the generator, the cochain of its Bockstein. -/
def bockstein (c : Cell) : Int := coboundary gen c / 2

/-- On six stations there is a 5-cycle modulo two on which the second Steenrod square
of the Bockstein of the generator is odd. -/
theorem steenrod_survives :
    (∀ c ∈ cells 6 4 5, boundaryAt cycleSix c % 2 = 0) ∧
    (∀ c ∈ cells 6 4 4, coboundary gen c % 2 = 0) ∧
    pairing cycleSix (cupOne bockstein 3 bockstein 3) % 2 = 1 :=
  of_decide_eq_true (Eq.refl true)

end SquareStations

#print axioms SquareStations.pontryagin_survives
#print axioms SquareStations.steenrod_survives
#print axioms SquareStations.models_closed
