-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import OneLatch
import SlimBox

/-!
How to check it: OneLatch.lean, CircuitBox.lean and SlimBox.lean have no import lines of their own.
Compile copies of them whose first line is `import PlatesOnRods`, `import UniversalPuzzle` and
`import CircuitBox`, and then this file.

The switches of a solid box can rest while everything else plays.

`PlatesOnRods.lean` turns every list of short rules into a closed box of loose solid blocks.
`SlimBox.lean` has one list of short rules with switches that is every puzzle with a simple move
test, each with its own setting of the switches. This file joins the two.

What is proved:

* `switches_rest`. Take any list of rules on switches and other pieces, and any setting of the
  switches with which the list is a puzzle. In the solid box of the list leave the switch plates
  where the setting puts them. Then the other plates and the rods play exactly this puzzle, from
  every full arrangement to every other, with the same numbers of moves.
* `one_solid_box`. Let N = 2 n + 3 g + 1 and M = N (log N + 1), where the logarithm has base two and
  is rounded down. One closed box with at most 165 M loose parts is every puzzle with a move test of
  at most g gates on pictures of n bits, each with its own setting of the switch plates.

That the switch plates rest is a house rule. Nothing in the box holds them. The player can push
them during play, and then the box is another puzzle. Parts slide by whole cubes and never turn.
-/

namespace RestingSwitches
open PlatesOnRods OneLatch

variable {S K P : Type}

/-- The house rule: the switch plates stay where they are. -/
def Rest (x y : S ⊕ K → Bool) : Prop := ∀ s, y (.inl s) = x (.inl s)

/-- The pieces that are not switches. -/
def inner (x : S ⊕ K → Bool) : K → Bool := fun k => x (.inr k)

/-- The switches stand as `σ` says. -/
def At (σ : S → Bool) (x : S ⊕ K → Bool) : Prop := ∀ s, x (.inl s) = σ s

theorem at_join {σ : S → Bool} {x : S ⊕ K → Bool} (h : At σ x) : join σ (inner x) = x := by
  funext i
  cases i with
  | inl s => exact (h s).symm
  | inr k => rfl

/-- While the switches rest, the list plays like the list with the switches filled in. -/
theorem rest_turns {L : (S ⊕ K → Bool) → Prop} {σ : S → Bool} {read : (K → Bool) → P}
    {x y : S ⊕ K → Bool} {k : Nat} (hx : At σ x) (hy : At σ y) (lx : L x) :
    Run (Moves Rest L) (fun z => read (inner z)) x k y ↔
      ∃ m, Turns (fun h => L (join σ h)) read (inner x) k m (inner y) := by
  constructor
  · intro p
    have all : ∀ z j, Run (Moves Rest L) (fun z => read (inner z)) x j z →
        At σ z ∧ ∃ m, Turns (fun h => L (join σ h)) read (inner x) j m (inner z) := by
      intro z j q
      have one : ∀ {b c : S ⊕ K → Bool}, At σ b → Moves Rest L b c →
          At σ c ∧ OneMove (inner b) (inner c) ∧ L (join σ (inner c)) := by
        intro b c hb ⟨_, lc, ⟨i, ne, still⟩, rest⟩
        have hc : At σ c := fun s => (rest s).trans (hb s)
        refine ⟨hc, ?_, by rw [at_join hc]; exact lc⟩
        cases i with
        | inl s => exact absurd (rest s) ne
        | inr e => exact ⟨e, ne, fun j hj => still _ fun h => hj (Sum.inr.inj h)⟩
      induction q with
      | stay => exact ⟨hx, 0, .stay (by rw [at_join hx]; exact lx)⟩
      | still _ step e ih =>
        obtain ⟨hb, m, t⟩ := ih
        obtain ⟨hc, move, ok⟩ := one hb step
        exact ⟨hc, _, .still t move ok e⟩
      | turn _ step e ih =>
        obtain ⟨hb, m, t⟩ := ih
        obtain ⟨hc, move, ok⟩ := one hb step
        exact ⟨hc, _, .turn t move ok e⟩
    exact (all y k p).2
  · rintro ⟨m, t⟩
    have all : ∀ h j m, Turns (fun h => L (join σ h)) read (inner x) j m h →
        Run (Moves Rest L) (fun z => read (inner z)) x j (join σ h) := by
      intro h j m q
      have one : ∀ {b c : K → Bool}, L (join σ b) → L (join σ c) → OneMove b c →
          Moves Rest L (join σ b) (join σ c) := by
        intro b c lb lc ⟨i, ne, still⟩
        refine ⟨lb, lc, ⟨.inr i, ne, fun j hj => ?_⟩, fun _ => rfl⟩
        cases j with
        | inl _ => rfl
        | inr j => exact still j fun e => hj (e ▸ rfl)
      induction q with
      | stay _ => rw [at_join hx]; exact .stay
      | still before move ok e ih => exact .still ih (one before.finish ok move) e
      | turn before move ok e ih => exact .turn ih (one before.finish ok move) e
    have h := all _ _ _ t
    rwa [at_join hy] at h

/-- The box fits together and its switch plates stand as `σ` says. -/
def Ready (B : Box (S ⊕ K)) (σ : S → Bool) (a : B.Part → Place) : Prop := B.Fits a ∧ At σ (B.look a)

/-- The box is the puzzle `Z` as long as its switch plates rest at `σ`. Every position can be shown.
Between any two such arrangements there is a play in which the switch plates rest and the reading
changes exactly `k` times exactly when the puzzle has a solution with `k` moves. -/
structure Becomes (B : Box (S ⊕ K)) (σ : S → Bool) (read : (K → Bool) → P) (Z : Puzzle P) :
    Prop where
  shows : ∀ p, ∃ a, Ready B σ a ∧ read (inner (B.look a)) = p
  same : ∀ k a b, Ready B σ a → Ready B σ b →
    (Run (Box.Slides B Rest) (fun a => read (inner (B.look a))) a k b ↔
      Z.Route (read (inner (B.look a))) k (read (inner (B.look b))))

/-- **The switches can rest.** -/
theorem switches_rest [Listed S] [Listed K] (F : List (Rule (S ⊕ K)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (σ : S → Bool) {read : (K → Bool) → P} {Z : Puzzle P}
    (machine : Machine (fun h => Meets F (join σ h)) read Z) :
    Becomes (box (F.map lift)) σ read Z := by
  have short : ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact small d hd
  have same := (rules_box (F.map lift) short (lift_same F)).1
  constructor
  · intro p
    obtain ⟨h, ok, e⟩ := machine.shows p
    obtain ⟨a, fa, ra⟩ := (same.positions (join σ h)).mp ok
    have l := look_of ra
    exact ⟨a, ⟨fa, fun s => by rw [l]; rfl⟩, by rw [l]; exact e⟩
  · intro k a b ⟨fa, ha⟩ ⟨fb, hb⟩
    have la := (look_legal same fa).2
    have lb := (look_legal same fb).2
    have h := slides_iff (law := Rest) (read := fun z => read (inner z)) (k := k) same
      (fun _ _ => rfl) fa fb
    refine h.trans ((rest_turns ha hb la).trans (machine.same k _ _ ?_ ?_))
    · show Meets F (join σ _); rw [at_join ha]; exact la
    · show Meets F (join σ _); rw [at_join hb]; exact lb

/-! ### One box for all puzzles -/

/-- `PlatesOnRods.lean` has its own copy of the word `Listed`. -/
def listed {A : Type} (l : UniversalPuzzle.Listed A) : Listed A := ⟨l.all, l.complete⟩

def puzzle (Z : UniversalPuzzle.Puzzle P) : Puzzle P := ⟨Z.move, Z.changes⟩

theorem route_iff {Z : UniversalPuzzle.Puzzle P} {p q : P} {k : Nat} :
    (puzzle Z).Route p k q ↔ Z.Route p k q := by
  constructor <;> intro r
  · induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m
  · induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m

theorem turns_iff_play {I : Type} {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool}
    {k m : Nat} : Turns L read s k m t ↔ UniversalPuzzle.Play L read s k m t := by
  constructor <;> intro r
  · induction r with
    | stay h => exact .stay h
    | still _ a b c ih => exact .still ih a b c
    | turn _ a b c ih => exact .turn ih a b c
  · induction r with
    | stay h => exact .stay h
    | still _ a b c ih => exact .still ih a b c
    | turn _ a b c ih => exact .turn ih a b c

theorem join_eq (σ : S → Bool) (h : K → Bool) : UniversalPuzzle.join σ h = join σ h := by
  funext i; cases i <;> rfl

/-- **One small solid box for all puzzles.** The box is closed, every part is one connected block,
and it has at most `165 M` loose parts. For every puzzle with a move test of at most `g` gates on
pictures of `n` bits the switch plates can be set such that the box is this puzzle while they rest. -/
theorem one_solid_box (n g : Nat) :
    ∃ (S K : Type) (B : Box (S ⊕ K)) (parts : Listed B.Part) (lo hi : Place)
      (read : (K → Bool) → Fin n → Bool),
      B.Made lo hi ∧
      @size B.Part parts ≤ 165 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      ∀ (P : Type) (Z : UniversalPuzzle.Puzzle P) (pos : (Fin n → Bool) → P),
        CircuitBox.Simple n g Z pos →
          ∃ σ : S → Bool, Becomes B σ (fun h => pos (read h)) (puzzle Z) := by
  obtain ⟨S, K, lS, lK, F, read, short, hS, hK, hF, play⟩ := SlimBox.one_slim_box n g
  let _ : Listed S := listed lS
  let _ : Listed K := listed lK
  have small : ∀ c, c ∈ F → c.length ≤ 3 := short
  have short' : ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact small d hd
  obtain ⟨_, _, made, count⟩ := rules_box (F.map lift) short' (lift_same F)
  refine ⟨S, K, box (F.map lift), inferInstance, _, _, read, made, ?_, ?_⟩
  · rw [count, size_sum, List.length_map]
    have a : size S = UniversalPuzzle.size S := rfl
    have b : size K = UniversalPuzzle.size K := rfl
    have c : size Empty = 0 := rfl
    rw [a, b, c]
    omega
  · intro P Z pos simple
    obtain ⟨σ, plays⟩ := play P Z pos simple
    have e : (fun h => Meets F (join σ h)) = UniversalPuzzle.Setting F σ := by
      funext h
      show Meets F (join σ h) = UniversalPuzzle.Meets F (UniversalPuzzle.join σ h)
      rw [join_eq]; rfl
    have m : Machine (UniversalPuzzle.Setting F σ) (fun h => pos (read h)) (puzzle Z) :=
      ⟨plays.shows, fun k s t ls lt =>
        (exists_congr fun _ => turns_iff_play).trans ((plays.same k s t ls lt).trans route_iff.symm)⟩
    exact ⟨σ, switches_rest F small σ
      (Eq.mpr (congrArg (fun L => Machine L (fun h => pos (read h)) (puzzle Z)) e) m)⟩

end RestingSwitches

#print axioms RestingSwitches.switches_rest
#print axioms RestingSwitches.one_solid_box
