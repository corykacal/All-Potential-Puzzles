-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
axiom pawl_place (hi : 0 ≤ i ∧ i < D.plates) (ne : i ≠ j) (d : Place)
    (h : ∀ x y z, Covers (pawlShape D i j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1)

axiom lifter_place (hi : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (lifterShape D j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1)

