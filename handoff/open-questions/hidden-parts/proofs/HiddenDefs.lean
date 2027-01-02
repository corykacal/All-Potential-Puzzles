-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Shared definitions for puzzles with hidden parts. Put this file in front of `BlindLists.lean`,
`FairBoxes.lean`, `HiddenBox.lean`, `LearnLayout.lean`, `PriceOfHiding.lean`, `ShakenBox.lean`,
`WallsByTouch.lean` and `Windows.lean`. It proves nothing by itself.
-/

namespace HiddenPlay

/-- A puzzle in a closed box. `S` are its states: the arrangement of the parts and also everything
that never moves, like hidden walls. `M` are the pushes, `O` is what can be seen from outside. -/
structure Hidden (S M O : Type) where
  /-- The state after a push. `none` means that the push is blocked. -/
  go : M → S → Option S
  /-- What the player sees while the box is in this state. -/
  see : S → O

variable {S M O A : Type}

/-- The state after a push. A blocked push changes nothing. -/
def Hidden.step (B : Hidden S M O) (m : M) (s : S) : S := (B.go m s).getD s

/-- The state after a list of pushes. -/
def Hidden.run (B : Hidden S M O) : List M → S → S
  | [], s => s
  | m :: w, s => B.run w (B.step m s)

/-- The answer of the box to a push when the player **feels** whether the push was blocked. -/
def Hidden.feel (B : Hidden S M O) (m : M) (s : S) : Bool × O :=
  ((B.go m s).isSome, B.see (B.step m s))

/-- The answer of the box when a blocked push is **silent**. -/
def Hidden.hush (B : Hidden S M O) (m : M) (s : S) : O := B.see (B.step m s)

/-- Every push can be taken back by another push. -/
def Hidden.Reversible (B : Hidden S M O) : Prop :=
  ∃ back : M → M, ∀ m s t, B.go m s = some t → B.go (back m) t = some s

/-- A plan of the player: stop, or push and go on in a way that may depend on the answer. -/
inductive Plan (M A : Type) where
  | stop : Plan M A
  | push : M → (A → Plan M A) → Plan M A

/-- The state in which the plan stops. `answer` is `B.feel` or `B.hush`. -/
def Plan.last (B : Hidden S M O) (answer : M → S → A) : Plan M A → S → S
  | .stop, s => s
  | .push m next, s => (next (answer m s)).last B answer (B.step m s)

/-- The number of pushes, blocked ones included. -/
def Plan.cost (B : Hidden S M O) (answer : M → S → A) : Plan M A → S → Nat
  | .stop, _ => 0
  | .push m next, s => (next (answer m s)).cost B answer (B.step m s) + 1

/-- The player first looks at the box and then follows a plan. The plan ends at the goal from every
state in `start`. -/
def Wins (B : Hidden S M O) (answer : M → S → A) (start goal : S → Prop) (f : O → Plan M A) : Prop :=
  ∀ s, start s → goal ((f (B.see s)).last B answer s)

end HiddenPlay
