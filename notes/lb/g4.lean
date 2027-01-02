-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-- The box of a list of rules with the chamber for the plates `l` and `b`. -/
def latched (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Box V :=
  addOn (build code N F) (chamberRoom (plan code N F) (code l) (code b))
    (pawlShape (plan code N F) (code l) (code b)) (lifterShape (plan code N F) (code b))

/-- **The general lemma, as a statement.** In the box with the chamber the pawl and the lifter have
two places each, the pawl keeps the plate `l` and the lifter needs the plate `b`, and the old parts
have exactly their old places. -/
def ChamberWorks (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Prop :=
  Keeps (build code N F).Fits (latched code N F l b).Fits (.inl l) (.inl b)
