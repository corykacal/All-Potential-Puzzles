/-!
Plates and rods keep the loops of a puzzle.

Every puzzle can be rebuilt from parts that only get in each other's way two at a time. The new
machine has the same solutions and the same loops.

The puzzle. It has n pieces with two places each, and any set of positions may be the legal one.
A move takes one piece to its other place. The position is legal before and after the move.

Loops. A loop is a round trip of the puzzle. Two round trips count as the same when one can be
deformed into the other in steps. A step cancels a move and its undo, or puts such a pair in, or
swaps two moves in a row of different pieces when all four positions are legal. So loops up to
deformation are the fundamental group of the space of positions with every legal square filled in.
A puzzle has no loops when every round trip deforms to standing still.

The machine. It has plates with two places and rods that slide in two directions. A rod has two
places in each direction, so four places in all. Each condition is about one plate and one rod.
The n plates of the puzzle are visible. All other parts are hidden and their moves are free.

What is proved:

* `every_puzzle_keeps_loops`. Every set of legal positions has such a machine, with n + 1 hidden
  plates and n + 2 rods for each illegal position. The machine shows exactly the legal positions.
  Every solution can be played between any two states of the machine that show its ends, with no
  extra visible move. Two plays with the same ends deform into each other exactly when the
  solutions that they show do.
* `SameLoops.solutions`. A play with k visible moves exists exactly when the puzzle has a solution
  with k moves.
* `rods_keep_loops`. Take rules that name three literals each. A literal asks for one piece to be
  in one place, and no rule asks for both places of one piece. Every rule gets one rod. Each place
  of the rod stands for a literal, and the rod can only be there when the literal is true. This
  machine has the same solutions and the same loops as the puzzle that the rules write.
* `split_keeps_loops`. A long rule can be cut into blocks that are linked by hidden pieces. This
  keeps the solutions and the loops as well.
* `no_loops` and `pairs_major`. If every part has two places and every condition is about two
  parts, then the machine has no loops.
* `two_places_fail`. That is why a rod has more than two places. Three pieces that are never all
  in the same place have a loop. No machine of the kind in `pairs_major` has the same loops.
* `same_loops`. This is the general reason. Hidden parts keep the loops when three things hold.
  Over each legal position there is a hidden setting, hidden moves join any two settings, and these
  moves make no loops. Over each legal move some setting fits both ends, and hidden moves that fit
  both ends join any two such settings. Over each legal square some setting fits all four corners.
* `SameLoops.comp`. Machines can be built on machines.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean
satisfiability (2006, https://arxiv.org/abs/cs/0609072), Section 3, say when rules with hidden
variables express a set of positions faithfully. Every legal position has a hidden setting, its
settings are connected, and neighbours share one. These are `fit`, `fill`, `joined` and `edge` in
`Tight`. The conditions `flat`, `edge_joined` and `square` are added here for the loops.

It is a classical idea that a map keeps the loops when the part over each point is connected and
has no loops. See Smale, A Vietoris mapping theorem for homotopy (1957,
https://doi.org/10.1090/S0002-9939-1957-0087106-9), Quillen, Homotopy properties of the poset of
nontrivial p-subgroups of a group (1978, https://doi.org/10.1016/0001-8708(78)90058-0), and
Björner, Nerves, fibers and homotopy groups (2003,
https://doi.org/10.1016/S0097-3165(03)00015-3). `same_loops` proves the version for puzzles by
moves alone.

Schnider and Weber, A topological version of Schaefer's dichotomy theorem (2023,
https://arxiv.org/abs/2307.03446), prove that cutting a long clause into short ones keeps the
shape of the space of solutions, and that this space has trivial homology when each clause has two
literals. The connected parts of a set that is closed under majority are median graphs. Median
graphs are the edges of CAT(0) cube complexes, and these have no loops. See Chepoi, Graphs of some
CAT(0) complexes (2000, https://doi.org/10.1006/aama.1999.0677), and Roller, Poc sets, median
algebras and group actions (1998, https://arxiv.org/abs/1607.07747). `no_loops` is a proof by moves
alone.

In this repository, `homotopy` in StepGraphs.lean keeps the loops for puzzles that are graphs, so
without squares. The notes compact_compiler.md and triangle_selector.md prove in words that
cutting rules and parts that slide in two directions keep the whole shape. The entry `idle_loop` in
index/theorems.md says that parts with one direction each and contacts between two parts always
have a loop of their own for the rule that at least one of three pieces is on. So some part needs a
second direction. We know of no earlier proof of `every_puzzle_keeps_loops`.

Which loops occur. This paragraph is not proved in Lean. Let K be a finite simplicial complex. Take
one piece for each corner of K, and call a position legal when the pieces that are on are the
corners of a face of K. At least one piece must be on. The legal squares and cubes then form the
cubical subdivision of K, which has the shape of K (Schnider and Weber, Section 2, after Blass and
Holsztyński). Every finitely presented group is the fundamental group of such a K. So every
finitely presented group is the group of loops of a machine of plates and rods.

Not covered. This file is about logic. It builds no solid parts and says nothing about guides,
clearance or friction. PlatesOnRods.lean builds solid blocks that follow rules of this kind, but
the two files are not joined. The theorems are about loops and not about holes of higher dimension.
The number of parts follows the number of illegal positions or the length of the given rules, and
not the size of a circuit. CompactMachine.lean has small machines for small circuits, but it says
nothing about their loops. Hidden moves are not counted.
-/

namespace LoopsKept

variable {I J K M V H P Q : Type}

/-! ### Positions, moves, walks and loops

Every piece has two places. A position says for each piece in which place it is. -/

/-- The piece `i` changes its place and every other piece stays. -/
def Flip (i : I) (x y : I → Bool) : Prop := y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A walk through legal positions. The list holds the positions after the first one. -/
inductive Walk (S : (I → Bool) → Prop) : (I → Bool) → List (I → Bool) → (I → Bool) → Prop
  | stop {x} : S x → Walk S x [] x
  | move {x y z a} : S x → OneMove x y → Walk S y a z → Walk S x (y :: a) z

/-- Two walks from `x` deform into each other. There are two ways to change a walk. A move and
its undo may be cancelled or put in. Two moves of different pieces in a row may be swapped
when all four positions are legal. A walk that comes back to its start is a loop, and loops up
to deformation are the fundamental group of the space of positions. -/
inductive Deform (S : (I → Bool) → Prop) :
    (I → Bool) → List (I → Bool) → List (I → Bool) → Prop
  | refl (x a) : Deform S x a a
  | symm {x a b} : Deform S x a b → Deform S x b a
  | trans {x a b c} : Deform S x a b → Deform S x b c → Deform S x a c
  | cons {x y a b} : S y → OneMove x y → Deform S y a b → Deform S x (y :: a) (y :: b)
  | back {x y} (a) : S y → OneMove x y → Deform S x (y :: x :: a) a
  | square {x y z u i j} (a) : i ≠ j → S y → S z → S u → Flip i x y → Flip j y z →
      Flip j x u → Flip i u z → Deform S x (y :: z :: a) (u :: z :: a)

/-- What the pieces `e v` of a machine show when the machine is in the state `s`. -/
def look (e : V → I) (s : I → Bool) : V → Bool := fun v => s (e v)

open Classical in
/-- What a walk of the machine shows. Moves that change nothing visible are left out. -/
noncomputable def seen (e : V → I) : (I → Bool) → List (I → Bool) → List (V → Bool)
  | _, [] => []
  | s, t :: a => if look e t = look e s then seen e t a else look e t :: seen e t a

/-- The machine `S` has the same solutions and the same loops as the puzzle `R`. The piece `v`
of the puzzle is the piece `e v` of the machine.

* `fit` and `fill`: the machine shows the legal positions and no others.
* `play`: every walk of the machine shows a walk of the puzzle.
* `lift`: every walk of the puzzle can be played between any two states of the machine that
  show its ends, without any extra visible move.
* `loops`: two walks of the machine with the same ends deform into each other exactly when the
  walks that they show do. -/
structure SameLoops (e : V → I) (R : (V → Bool) → Prop) (S : (I → Bool) → Prop) : Prop where
  fit : ∀ s, S s → R (look e s)
  fill : ∀ x, R x → ∃ s, S s ∧ look e s = x
  play : ∀ {s a t}, Walk S s a t → Walk R (look e s) (seen e s a) (look e t)
  lift : ∀ {s t w}, S s → S t → Walk R (look e s) w (look e t) → ∃ a, Walk S s a t ∧ seen e s a = w
  loops : ∀ {s t a b}, Walk S s a t → Walk S s b t →
    (Deform S s a b ↔ Deform R (look e s) (seen e s a) (seen e s b))

/-! ### Walks -/

section Walks

variable {S T : (I → Bool) → Prop} {x y z : I → Bool} {a b c : List (I → Bool)} {i : I}

theorem Flip.symm (h : Flip i x y) : Flip i y x :=
  ⟨fun e => h.1 e.symm, fun j n => (h.2 j n).symm⟩

theorem OneMove.symm (h : OneMove x y) : OneMove y x :=
  let ⟨i, k⟩ := h
  ⟨i, Flip.symm k⟩

theorem OneMove.ne (h : OneMove x y) : y ≠ x := fun e =>
  let ⟨i, a, _⟩ := h
  a (congrFun e i)

theorem Walk.first (h : Walk S x a y) : S x := by
  cases h <;> assumption

theorem Walk.last (h : Walk S x a y) : S y := by
  induction h with
  | stop ok => exact ok
  | move _ _ _ ih => exact ih

theorem Walk.append (h : Walk S x a y) (k : Walk S y b z) : Walk S x (a ++ b) z := by
  induction h with
  | stop _ => exact k
  | move ok m _ ih => exact .move ok m (ih k)

theorem Walk.mono (f : ∀ x, S x → T x) (h : Walk S x a y) : Walk T x a y := by
  induction h with
  | stop ok => exact .stop (f _ ok)
  | move ok m _ ih => exact .move (f _ ok) m ih

/-- The same walk can be put in front of both sides of a deformation. -/
theorem Deform.left (h : Walk S x a y) (k : Deform S y b c) : Deform S x (a ++ b) (a ++ c) := by
  induction h with
  | stop _ => exact k
  | move _ m w ih => exact .cons w.first m (ih k)

/-- The same walk can be put behind both sides of a deformation. -/
theorem Deform.right (c : List (I → Bool)) (h : Deform S x a b) :
    Deform S x (a ++ c) (b ++ c) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih => exact .cons ok m ih
  | back _ ok m => exact .back _ ok m
  | square _ n oy oz ou f g f' g' => exact .square _ n oy oz ou f g f' g'

/-- A deformation keeps the end of a walk. -/
theorem Deform.walk (h : Deform S x a b) : ∀ y, Walk S x a y ↔ Walk S x b y := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun y => (ih y).symm
  | trans _ _ ih1 ih2 => exact fun y => (ih1 y).trans (ih2 y)
  | cons _ _ _ ih =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).1 w)
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).2 w)
  | back a oy m =>
    intro y
    constructor
    · intro w
      cases w with
      | move _ _ w =>
        cases w with
        | move _ _ w => exact w
    · intro w
      exact .move w.first m (.move oy m.symm w)
  | square a _ oy _ ou f g f' g' =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f'⟩ (.move ou ⟨_, g'⟩ w)
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f⟩ (.move oy ⟨_, g⟩ w)

/-- Every walk can be walked back. -/
theorem Walk.reverse (h : Walk S x a y) :
    ∃ b, Walk S y b x ∧ Deform S x (a ++ b) [] ∧ Deform S y (b ++ a) [] := by
  induction h with
  | stop ok => exact ⟨[], .stop ok, .refl _ _, .refl _ _⟩
  | @move c x e a ok m w ih =>
    obtain ⟨b, r, s, t⟩ := ih
    have step : Walk S x [c] c := .move w.first m.symm (.stop ok)
    refine ⟨b ++ [c], r.append step, ?_, ?_⟩
    · have := (Deform.cons w.first m (s.right [c])).trans (.back [] w.first m)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using this
    · have := (Deform.left r (Deform.back a ok m.symm)).trans t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- If every walk that returns to its start can be deformed to nothing, then any two walks with
the same ends deform into each other. -/
theorem same_of_closed (closed : ∀ {x a}, Walk S x a x → Deform S x a [])
    (h : Walk S x a y) (k : Walk S x b y) : Deform S x a b := by
  obtain ⟨b', r, _, t⟩ := k.reverse
  have h1 : Deform S x (a ++ (b' ++ b)) a := by
    simpa only [List.append_nil] using Deform.left h t
  have h2 : Deform S x (a ++ (b' ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (closed (h.append r)).right b
  exact h1.symm.trans h2

end Walks

/-! ### Step 1. Rules about two pieces leave no loops -/

/-- A list of every piece. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The value that at least two of the three have. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- With any three positions the set also contains their majority. -/
def Major (S : (I → Bool) → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → S fun i => maj (x i) (y i) (z i)

theorem maj_pair {C : Bool → Bool → Prop} {a b c a' b' c' : Bool}
    (h : C a a') (k : C b b') (l : C c c') : C (maj a b c) (maj a' b' c') := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    first | exact h | exact k | exact l

/-- Rules that look at two pieces each, whatever they say, give a set that is closed under
majority. -/
theorem pairs_major (C : J → Bool → Bool → Prop) (p q : J → I) :
    Major fun s : I → Bool => ∀ j, C j (s (p j)) (s (q j)) :=
  fun _ _ _ hx hy hz j => maj_pair (hx j) (hy j) (hz j)

/-- The number of listed pieces at which `y` differs from `o`. -/
def gap (o y : I → Bool) : List I → Nat
  | [] => 0
  | i :: l => (if y i = o i then 0 else 1) + gap o y l

theorem gap_le {o m y : I → Bool} (h : ∀ i, m i = o i ∨ m i = y i) :
    ∀ l, gap o m l ≤ gap o y l
  | [] => Nat.le_refl _
  | i :: l => by
    have ih := gap_le h l
    simp only [gap]
    rcases h i with e | e
    · rw [if_pos e]; omega
    · rw [e]; omega

theorem gap_lt {o m y : I → Bool} (h : ∀ i, m i = o i ∨ m i = y i) {i : I} (a : m i = o i)
    (b : y i ≠ o i) : ∀ l, i ∈ l → gap o m l < gap o y l
  | [], k => absurd k (List.not_mem_nil _)
  | j :: l, k => by
    have le := gap_le h l
    simp only [gap]
    rcases List.mem_cons.1 k with e | k
    · subst e
      rw [if_pos a, if_neg b]; omega
    · have lt := gap_lt h a b l k
      rcases h j with e | e
      · rw [if_pos e]; omega
      · rw [e]; omega

/-- How far a walk strays from `o`, added up over all its positions. -/
def weight [Listed I] (o : I → Bool) : List (I → Bool) → Nat
  | [] => 0
  | y :: a => 1 + gap o y Listed.all + weight o a

/-- A walk that ends at `o` and starts with a move away from `o` can be pulled closer to `o`.
Somewhere it turns round. There two moves either cancel or can be swapped, because the majority
of the two neighbours and `o` is the fourth corner of the square. -/
theorem lower [Listed I] {S : (I → Bool) → Prop} (M : Major S) {o : I → Bool} :
    ∀ (a : List (I → Bool)) (x y : I → Bool) (i : I), Flip i x y → x i = o i →
      Walk S x (y :: a) o →
      ∃ b, Walk S x b o ∧ Deform S x (y :: a) b ∧ weight o b < weight o (y :: a)
  | [], x, y, i, f, e, w => by
    cases w with
    | move _ _ w => cases w; exact absurd e.symm f.1
  | r :: a, x, y, i, f, e, w => by
    cases w with
    | move sx m w =>
      have sy := w.first
      by_cases away : ∃ j, Flip j y r ∧ y j = o j
      · obtain ⟨j, g, far⟩ := away
        obtain ⟨b, h1, h2, h3⟩ := lower M a y r j g far w
        exact ⟨y :: b, .move sx m h1, .cons sy m h2, by simp only [weight] at h3 ⊢; omega⟩
      · cases w with
        | move _ m' w1 =>
          obtain ⟨j, g⟩ := m'
          have yj : y j ≠ o j := fun e => away ⟨j, g, e⟩
          have rj : r j = o j := by
            have := g.1
            revert this yj
            cases r j <;> cases y j <;> cases o j <;> simp
          by_cases ij : i = j
          · subst ij
            have rx : r = x := funext fun k => by
              by_cases ki : k = i
              · rw [ki, rj, e]
              · rw [g.2 k ki, f.2 k ki]
            subst rx
            exact ⟨a, w1, .back a sy m, by simp only [weight]; omega⟩
          · have sr := w1.first
            have ji : j ≠ i := fun h => ij h.symm
            have xj : x j = y j := (f.2 j ji).symm
            have xr : x i ≠ r i := fun h => f.1 (by rw [h, g.2 i ij])
            -- the fourth corner of the square
            have sm : S fun k => maj (x k) (r k) (o k) := M x r o sx sr w1.last
            have mi : maj (x i) (r i) (o i) = o i := by
              rw [e]; cases r i <;> cases o i <;> rfl
            have mj : maj (x j) (r j) (o j) = o j := by
              rw [rj]; cases x j <;> cases o j <;> rfl
            have mk : ∀ k, k ≠ i → k ≠ j → maj (x k) (r k) (o k) = y k := by
              intro k ki kj
              rw [g.2 k kj, ← f.2 k ki]; cases y k <;> cases o k <;> rfl
            have f' : Flip j x fun k => maj (x k) (r k) (o k) := by
              refine ⟨fun h => yj ?_, fun k kj => ?_⟩
              · rw [← xj, ← mj]; exact h.symm
              · by_cases ki : k = i
                · subst ki; exact mi.trans e.symm
                · exact (mk k ki kj).trans (f.2 k ki)
            have g' : Flip i (fun k => maj (x k) (r k) (o k)) r := by
              refine ⟨fun h => xr ?_, fun k ki => ?_⟩
              · rw [e, ← mi]; exact h.symm
              · by_cases kj : k = j
                · subst kj; exact rj.trans mj.symm
                · exact (g.2 k kj).trans (mk k ki kj).symm
            have near : gap o (fun k => maj (x k) (r k) (o k)) Listed.all < gap o y Listed.all := by
              refine gap_lt (i := i) (fun k => ?_) mi (fun h => f.1 (h.trans e.symm)) _
                (Listed.complete i)
              by_cases ki : k = i
              · subst ki; exact Or.inl mi
              · by_cases kj : k = j
                · subst kj; exact Or.inl mj
                · exact Or.inr (mk k ki kj)
            exact ⟨(fun k => maj (x k) (r k) (o k)) :: r :: a,
              .move sx ⟨j, f'⟩ (.move sm ⟨i, g'⟩ w1),
              .square a ij sy sr sm f g f' g', by simp only [weight]; omega⟩

theorem closed_loops [Listed I] {S : (I → Bool) → Prop} (M : Major S) :
    ∀ (n : Nat) (o : I → Bool) (a : List (I → Bool)), weight o a < n → Walk S o a o →
      Deform S o a []
  | 0, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | _ + 1, _, [], _, _ => .refl _ _
  | n + 1, o, y :: a, lt, w => by
    have step : ∃ i, Flip i o y := by
      cases w with
      | move _ m _ => exact m
    obtain ⟨i, f⟩ := step
    obtain ⟨b, h1, h2, h3⟩ := lower M a o y i f rfl w
    exact h2.trans (closed_loops M n o b (by omega) h1)

/-- **No loops.** Let a set of positions contain the majority of any three of its members. Then
any two walks in it with the same ends deform into each other. -/
theorem no_loops [Listed I] {S : (I → Bool) → Prop} (M : Major S) {x y : I → Bool}
    {a b : List (I → Bool)} (h : Walk S x a y) (k : Walk S x b y) : Deform S x a b :=
  same_of_closed (fun w => closed_loops M _ _ _ (Nat.lt_succ_self _) w) h k

/-! ### What a walk shows, and machines built on machines -/

section Seen

variable {e : V → I} {s t : I → Bool}

theorem seen_same (h : look e t = look e s) (a : List (I → Bool)) :
    seen e s (t :: a) = seen e t a := by
  simp only [seen, if_pos h]

theorem seen_new (h : look e t ≠ look e s) (a : List (I → Bool)) :
    seen e s (t :: a) = look e t :: seen e t a := by
  simp only [seen, if_neg h]

/-- One walk after another shows one walk after another. So `seen` respects the product of loops.
With `lift` and `loops` of `SameLoops` this says that the machine and the puzzle have the same
fundamental group. -/
theorem seen_append {S : (I → Bool) → Prop} {x y : I → Bool} {a : List (I → Bool)}
    (w : Walk S x a y) (b : List (I → Bool)) :
    seen e x (a ++ b) = seen e x a ++ seen e y b := by
  induction w with
  | stop _ => rfl
  | @move x y z a _ _ _ ih =>
    by_cases h : look e y = look e x
    · rw [List.cons_append, seen_same h, seen_same h, ih]
    · rw [List.cons_append, seen_new h, seen_new h, ih, List.cons_append]

theorem seen_comp (e : V → I) (f : I → M) : ∀ (a : List (M → Bool)) (s : M → Bool),
    seen (fun v => f (e v)) s a = seen e (look f s) (seen f s a)
  | [], _ => rfl
  | t :: a, s => by
    have ih := seen_comp e f a t
    by_cases h : look f t = look f s
    · have k : look (fun v => f (e v)) t = look (fun v => f (e v)) s := congrArg (look e) h
      rw [seen_same h, seen_same k, ih, h]
    · rw [seen_new h]
      by_cases k : look (fun v => f (e v)) t = look (fun v => f (e v)) s
      · rw [seen_same k, ih]
        exact (seen_same (e := e) (s := look f s) (t := look f t) k _).symm
      · rw [seen_new k, ih]
        exact (seen_new (e := e) (s := look f s) (t := look f t) k _).symm

/-- A machine for a machine for a puzzle is a machine for the puzzle. -/
theorem SameLoops.comp {f : I → M} {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    {T : (M → Bool) → Prop} (A : SameLoops e R S) (B : SameLoops f S T) :
    SameLoops (fun v => f (e v)) R T where
  fit s h := A.fit _ (B.fit s h)
  fill x h := by
    obtain ⟨s, hs, es⟩ := A.fill x h
    obtain ⟨t, ht, et⟩ := B.fill s hs
    exact ⟨t, ht, by rw [← es, ← et]; rfl⟩
  play h := by
    rw [seen_comp]
    exact A.play (B.play h)
  lift hs ht w := by
    obtain ⟨a, ha, ea⟩ := A.lift (B.fit _ hs) (B.fit _ ht) w
    obtain ⟨b, hb, eb⟩ := B.lift hs ht ha
    exact ⟨b, hb, by rw [seen_comp, eb, ea]⟩
  loops h k := by
    rw [seen_comp e f, seen_comp e f]
    exact (B.loops h k).trans (A.loops (B.play h) (B.play k))

/-- **The same solutions.** Between any two states of the machine there is a play with exactly
`k` visible moves exactly when the puzzle has a solution with `k` moves. -/
theorem SameLoops.solutions {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    (A : SameLoops e R S) (hs : S s) (ht : S t) (k : Nat) :
    (∃ a, Walk S s a t ∧ (seen e s a).length = k) ↔
      ∃ w, Walk R (look e s) w (look e t) ∧ w.length = k := by
  constructor
  · intro ⟨a, h, n⟩
    exact ⟨_, A.play h, n⟩
  · intro ⟨w, h, n⟩
    obtain ⟨a, k, q⟩ := A.lift hs ht h
    exact ⟨a, k, by rw [q, n]⟩

end Seen

/-! ### Machines with visible and hidden pieces -/

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The states of the machine in which visible position and hidden setting fit together. -/
def Full (L : (V → Bool) → (H → Bool) → Prop) (s : V ⊕ H → Bool) : Prop :=
  L (look .inl s) (look .inr s)

section Machines

variable {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool} {h g : H → Bool}
  {a b c : List (H → Bool)}

theorem join_look (s : V ⊕ H → Bool) : join (look .inl s) (look .inr s) = s := by
  funext i
  cases i <;> rfl

theorem Flip.hidden {i : H} (x : V → Bool) (f : Flip i h g) :
    Flip (.inr i) (join x h) (join x g) := by
  refine ⟨f.1, fun j n => ?_⟩
  cases j with
  | inl _ => rfl
  | inr j => exact f.2 j fun e => n (congrArg _ e)

theorem Flip.visible {v : V} (h : H → Bool) (f : Flip v x y) :
    Flip (.inl v) (join x h) (join y h) := by
  refine ⟨f.1, fun j n => ?_⟩
  cases j with
  | inl j => exact f.2 j fun e => n (congrArg _ e)
  | inr _ => rfl

theorem OneMove.visible (h : H → Bool) (m : OneMove x y) : OneMove (join x h) (join y h) := by
  obtain ⟨v, f⟩ := m
  exact ⟨.inl v, Flip.visible h f⟩

/-- A move of the machine moves a hidden piece or a visible one. -/
theorem step_cases {s t : V ⊕ H → Bool} (m : OneMove s t) :
    (look .inl t = look .inl s ∧ OneMove (look .inr s) (look .inr t)) ∨
    (look .inr t = look .inr s ∧ OneMove (look .inl s) (look .inl t)) := by
  obtain ⟨i, a, b⟩ := m
  cases i with
  | inl v =>
    exact Or.inr ⟨funext fun i => b (.inr i) (by simp), v, a,
      fun j n => b (.inl j) fun e => n (Sum.inl.inj e)⟩
  | inr i =>
    exact Or.inl ⟨funext fun v => b (.inl v) (by simp), i, a,
      fun j n => b (.inr j) fun e => n (Sum.inr.inj e)⟩

/-- Hidden moves over one visible position are moves of the machine. -/
theorem Walk.inside (w : Walk (L x) h a g) :
    Walk (Full L) (join x h) (a.map (join x)) (join x g) := by
  induction w with
  | stop ok => exact .stop ok
  | move ok m _ ih =>
    obtain ⟨i, f⟩ := m
    exact .move ok ⟨.inr i, Flip.hidden x f⟩ ih

theorem Deform.inside (d : Deform (L x) h a b) :
    Deform (Full L) (join x h) (a.map (join x)) (b.map (join x)) := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih =>
    obtain ⟨i, f⟩ := m
    exact .cons ok ⟨.inr i, Flip.hidden x f⟩ ih
  | back _ ok m =>
    obtain ⟨i, f⟩ := m
    exact .back _ ok ⟨.inr i, Flip.hidden x f⟩
  | square _ n oy oz ou f g f' g' =>
    exact .square _ (fun e => n (Sum.inr.inj e)) oy oz ou (f.hidden x) (g.hidden x)
      (f'.hidden x) (g'.hidden x)

/-- Hidden moves show nothing. -/
theorem seen_inside (w : Walk (L x) h a g) (b : List (V ⊕ H → Bool)) :
    seen .inl (join x h) (a.map (join x) ++ b) = seen .inl (join x g) b := by
  induction w with
  | stop _ => rfl
  | @move h k g a _ _ _ ih =>
    exact (seen_same (e := Sum.inl) (s := join x h) (t := join x k) rfl _).trans ih

/-- A visible move can be made before or after a row of hidden moves, when all of them are
possible on both sides. -/
theorem slide {v : V} (f : Flip v x y) (w : Walk (fun k => L x k ∧ L y k) h a g)
    (b : List (V ⊕ H → Bool)) :
    Deform (Full L) (join x h) (join y h :: (a.map (join y) ++ b))
      (a.map (join x) ++ join y g :: b) := by
  induction w with
  | stop _ => exact .refl _ _
  | @move h k g a ok m w ih =>
    obtain ⟨i, c⟩ := m
    have okk := w.first
    refine Deform.trans (.square (y := join y h) (z := join y k) (u := join x k) (i := .inl v)
      (j := .inr i) (a.map (join y) ++ b) (by simp) ok.2 okk.2 okk.1 (f.visible h)
      (Flip.hidden y c) (Flip.hidden x c) (f.visible k)) ?_
    exact .cons (y := join x k) okk.1 ⟨.inr i, Flip.hidden x c⟩ ih

/-- A walk that shows nothing stays over one visible position. -/
theorem quiet {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)} (w : Walk (Full L) s a t) :
    seen .inl s a = [] → look .inl t = look .inl s ∧ ∃ c, a = c.map (join (look .inl s)) ∧
      Walk (L (look .inl s)) (look .inr s) c (look .inr t) := by
  induction w with
  | stop ok => exact fun _ => ⟨rfl, [], rfl, .stop ok⟩
  | @move s r t a ok m _ ih =>
    intro e
    rcases step_cases m with ⟨p, q⟩ | ⟨_, q⟩
    · rw [seen_same p] at e
      obtain ⟨u, c, k, l⟩ := ih e
      rw [p] at u k l
      refine ⟨u, look .inr r :: c, ?_, .move ok q l⟩
      rw [k, List.map_cons, ← p, join_look]
    · rw [seen_new q.ne] at e
      exact absurd e (List.cons_ne_nil _ _)

/-- Cut a walk at its first visible move. -/
theorem crossing {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)} (w : Walk (Full L) s a t) :
    ∀ {y w}, seen .inl s a = y :: w → OneMove (look .inl s) y ∧ ∃ c g b,
      a = c.map (join (look .inl s)) ++ join y g :: b ∧
      Walk (L (look .inl s)) (look .inr s) c g ∧ L y g ∧ Walk (Full L) (join y g) b t ∧
      seen .inl (join y g) b = w := by
  induction w with
  | stop _ => intro y w e; exact absurd e (List.cons_ne_nil _ _).symm
  | @move s r t a ok m w ih =>
    intro y u e
    rcases step_cases m with ⟨p, q⟩ | ⟨p, q⟩
    · rw [seen_same p] at e
      obtain ⟨o, c, g, b, k1, k2, k3, k4, k5⟩ := ih e
      rw [p] at o k1 k2
      refine ⟨o, look .inr r :: c, g, b, ?_, .move ok q k2, k3, k4, k5⟩
      rw [k1, List.map_cons, List.cons_append, ← p, join_look]
    · rw [seen_new q.ne] at e
      injection e with e1 e2
      subst e1
      have jr : join (look .inl r) (look .inr s) = r := by rw [← p, join_look]
      refine ⟨q, [], look Sum.inr s, a, ?_, .stop ok, ?_, ?_, ?_⟩
      · rw [jr]; rfl
      · rw [← p]; exact w.first
      · rw [jr]; exact w
      · rw [jr]; exact e2

end Machines

/-! ### Step 2. When hidden pieces keep the loops -/

/-- What the hidden pieces must satisfy.

* Over every legal position there is a hidden setting, hidden moves join any two of them, and
  hidden moves make no loops of their own.
* Over every legal move the settings that fit before and after it are joined to each other by
  hidden moves that fit before and after it, and there is at least one.
* Over every legal square some setting fits at all four corners. -/
structure Tight (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, L x h → R x
  fill : ∀ x, R x → ∃ h, L x h
  joined : ∀ x h g, L x h → L x g → ∃ a, Walk (L x) h a g
  flat : ∀ x h g a b, Walk (L x) h a g → Walk (L x) h b g → Deform (L x) h a b
  edge : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h
  edge_joined : ∀ x y h g, OneMove x y → L x h ∧ L y h → L x g ∧ L y g →
    ∃ a, Walk (fun k => L x k ∧ L y k) h a g
  square : ∀ x y z u i j, i ≠ j → R x → R y → R z → R u → Flip i x y → Flip j y z →
    Flip j x u → Flip i u z → ∃ h, L x h ∧ L y h ∧ L z h ∧ L u h

section Main

variable {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}

/-- The place of the first visible move can be changed at will. -/
theorem Tight.recross (T : Tight R L) {x y : V → Bool} {h g : H → Bool} {t : V ⊕ H → Bool}
    {a : List (V ⊕ H → Bool)} {c : List (H → Bool)} {w : List (V → Bool)}
    (d : Walk (L x) h c g) (ok : L y g) (k : Walk (Full L) (join x h) a t)
    (e : seen .inl (join x h) a = y :: w) :
    ∃ b, Walk (Full L) (join y g) b t ∧ seen .inl (join y g) b = w ∧
      Deform (Full L) (join x h) a (c.map (join x) ++ join y g :: b) := by
  obtain ⟨m, c', g', b', rfl, k1, k2, k3, k4⟩ := crossing k e
  have k1 : Walk (L x) h c' g' := k1
  obtain ⟨v, f⟩ := (show OneMove x y from m)
  obtain ⟨r, q⟩ := T.edge_joined x y g g' ⟨v, f⟩ ⟨d.last, ok⟩ ⟨k1.last, k2⟩
  have qx : Walk (L x) g r g' := q.mono fun _ o => o.1
  have qy : Walk (L y) g r g' := q.mono fun _ o => o.2
  refine ⟨r.map (join y) ++ b', qy.inside.append k3, (seen_inside qy b').trans k4, ?_⟩
  have h1 : Deform (Full L) (join x h) (c'.map (join x) ++ join y g' :: b')
      ((c ++ r).map (join x) ++ join y g' :: b') :=
    (T.flat x h g' _ _ k1 (d.append qx)).inside.right _
  have h2 : Deform (Full L) (join x h) (c.map (join x) ++ (r.map (join x) ++ join y g' :: b'))
      (c.map (join x) ++ join y g :: (r.map (join y) ++ b')) :=
    Deform.left d.inside (slide f q b').symm
  rw [List.map_append, List.append_assoc] at h1
  exact h1.trans h2

/-- Two walks of the machine with the same ends that show the same deform into each other. -/
theorem Tight.alike (T : Tight R L) : ∀ (w : List (V → Bool)) {x : V → Bool} {h : H → Bool}
    {t : V ⊕ H → Bool} {a b : List (V ⊕ H → Bool)}, Walk (Full L) (join x h) a t →
    Walk (Full L) (join x h) b t → seen .inl (join x h) a = w → seen .inl (join x h) b = w →
    Deform (Full L) (join x h) a b
  | [], x, h, t, a, b, k, l, e, f => by
    obtain ⟨_, c, rfl, k1⟩ := quiet k e
    obtain ⟨_, d, rfl, l1⟩ := quiet l f
    exact (T.flat x h _ c d k1 l1).inside
  | y :: w, x, h, t, a, b, k, l, e, f => by
    obtain ⟨m, c, g, a', rfl, k1, k2, k3, k4⟩ := crossing k e
    have k1 : Walk (L x) h c g := k1
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    have m : OneMove x y := m
    have rest : Deform (Full L) (join x g) (join y g :: a') (join y g :: b') :=
      .cons (S := Full L) k2 (m.visible g) (T.alike w k3 l1 k4 l2)
    exact (Deform.left k1.inside rest).trans l3.symm

/-- Every walk of the puzzle can be played between any two states of the machine. -/
theorem Tight.lifts (T : Tight R L) {x y : V → Bool} {w : List (V → Bool)} (k : Walk R x w y) :
    ∀ {h g}, L x h → L y g → ∃ a, Walk (Full L) (join x h) a (join y g) ∧
      seen .inl (join x h) a = w := by
  induction k with
  | @stop x _ =>
    intro h g ok ok'
    obtain ⟨a, q⟩ := T.joined x h g ok ok'
    have s := seen_inside q []
    rw [List.append_nil] at s
    exact ⟨_, q.inside, s⟩
  | @move x y z w ok m k ih =>
    intro h g oh og
    obtain ⟨r, r1, r2⟩ := T.edge x y ok k.first m
    obtain ⟨c, q⟩ := T.joined x h r oh r1
    obtain ⟨b, k1, k2⟩ := ih r2 og
    refine ⟨c.map (join x) ++ join y r :: b, q.inside.append (.move r1 (m.visible r) k1),
      (seen_inside q _).trans ?_⟩
    rw [seen_new (e := Sum.inl) (s := join x r) (t := join y r) m.ne, k2]
    rfl

/-- Walks of the machine show walks of the puzzle. -/
theorem Tight.shows (T : Tight R L) {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)}
    (w : Walk (Full L) s a t) : Walk R (look .inl s) (seen .inl s a) (look .inl t) := by
  induction w with
  | stop ok => exact .stop (T.fit _ _ ok)
  | move ok m _ ih =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, ← p]; exact ih
    · rw [seen_new q.ne]; exact .move (T.fit _ _ ok) q ih

/-- A deformation in the machine shows a deformation in the puzzle. -/
theorem Tight.down (T : Tight R L) {s : V ⊕ H → Bool} {a b : List (V ⊕ H → Bool)}
    (d : Deform (Full L) s a b) : Deform R (look .inl s) (seen .inl s a) (seen .inl s b) := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, seen_same p, ← p]; exact ih
    · rw [seen_new q.ne, seen_new q.ne]; exact .cons (T.fit _ _ ok) q ih
  | @back s t a ok m =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, seen_same p.symm]; exact .refl _ _
    · rw [seen_new q.ne, seen_new q.ne.symm]; exact .back _ (T.fit _ _ ok) q
  | @square s t r u i j a n oy oz ou f g f' g' =>
    have hid : ∀ {i : H} {s t : V ⊕ H → Bool}, Flip (.inr i) s t → look .inl t = look .inl s :=
      fun f => funext fun v => f.2 (.inl v) (by simp)
    have vis : ∀ {v : V} {s t : V ⊕ H → Bool}, Flip (.inl v) s t →
        Flip v (look .inl s) (look .inl t) :=
      fun f => ⟨f.1, fun j n => f.2 (.inl j) fun e => n (Sum.inl.inj e)⟩
    cases i with
    | inl i =>
      have f1 := vis f
      have g1 := vis g'
      cases j with
      | inl j =>
        have f2 := vis f'
        have g2 := vis g
        rw [seen_new (OneMove.ne ⟨_, f1⟩), seen_new (OneMove.ne ⟨_, g2⟩),
          seen_new (OneMove.ne ⟨_, f2⟩), seen_new (OneMove.ne ⟨_, g1⟩)]
        exact .square _ (fun e => n (congrArg _ e)) (T.fit _ _ oy) (T.fit _ _ oz) (T.fit _ _ ou)
          f1 g2 f2 g1
      | inr j =>
        rw [seen_new (OneMove.ne ⟨_, f1⟩), seen_same (hid g), seen_same (hid f'),
          seen_new (OneMove.ne ⟨_, g1⟩), hid g]
        exact .refl _ _
    | inr i =>
      cases j with
      | inl j =>
        have f2 := vis f'
        have g2 := vis g
        rw [seen_same (hid f), seen_new (OneMove.ne ⟨_, g2⟩), seen_new (OneMove.ne ⟨_, f2⟩),
          seen_same (hid g'), hid g']
        exact .refl _ _
      | inr j =>
        rw [seen_same (hid f), seen_same (hid g), seen_same (hid f'), seen_same (hid g')]
        exact .refl _ _

/-- A deformation in the puzzle can be played in the machine. -/
theorem Tight.up (T : Tight R L) {x : V → Bool} {w w' : List (V → Bool)} (d : Deform R x w w') :
    ∀ {h t a b}, Walk (Full L) (join x h) a t → Walk (Full L) (join x h) b t →
      seen .inl (join x h) a = w → seen .inl (join x h) b = w' →
      Deform (Full L) (join x h) a b := by
  induction d with
  | refl x w => intro h t a b k l e f; exact T.alike w k l e f
  | symm _ ih => intro h t a b k l e f; exact (ih l k f e).symm
  | @trans x w1 w2 w3 d1 _ ih1 ih2 =>
    intro h t a b k l e f
    have walk : Walk R x w2 (look .inl t) := (d1.walk _).1 (e ▸ T.shows k)
    obtain ⟨c, q1, q2⟩ := T.lifts walk k.first (show L (look .inl t) (look .inr t) from k.last)
    rw [join_look] at q1
    exact (ih1 k q1 e q2).trans (ih2 q1 l q2 f)
  | @cons x y w w' _ m _ ih =>
    intro h t a b k l e f
    obtain ⟨_, c, g, a', rfl, k1, k2, k3, k4⟩ := crossing k e
    have k1 : Walk (L x) h c g := k1
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    have rest : Deform (Full L) (join x g) (join y g :: a') (join y g :: b') :=
      .cons (S := Full L) k2 (m.visible g) (ih k3 l1 k4 l2)
    exact (Deform.left k1.inside rest).trans l3.symm
  | @back x y w oy m =>
    intro h t a b k l e f
    have ox := T.fit _ _ k.first
    -- choose a setting that fits before and after the move, and do both moves there
    obtain ⟨g, g1, g2⟩ := T.edge x y ox oy m
    obtain ⟨c, q⟩ := T.joined x h g k.first g1
    obtain ⟨a1, k1, k2, k3⟩ := T.recross q g2 k e
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop g2) g1 k1 k2
    have l3 : Deform (Full L) (join y g) a1 (join x g :: a2) := l3
    have h1 : Deform (Full L) (join x h) a (c.map (join x) ++ a2) :=
      k3.trans (Deform.left q.inside
        ((Deform.cons (S := Full L) (y := join y g) g2 (m.visible g) l3).trans
          (.back (S := Full L) (y := join y g) a2 g2 (m.visible g))))
    exact h1.trans (T.alike w (q.inside.append l1) l ((seen_inside q a2).trans l2) f)
  | @square x y z u i j w n oy oz ou f g f' g' =>
    intro h t a b k l e e'
    have ox := T.fit _ _ k.first
    -- choose a setting that fits at all four corners, and go round the square there
    obtain ⟨r, r1, r2, r3, r4⟩ := T.square x y z u i j n ox oy oz ou f g f' g'
    obtain ⟨c, q⟩ := T.joined x h r k.first r1
    obtain ⟨a1, k1, k2, k3⟩ := T.recross q r2 k e
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop r2) r3 k1 k2
    have l3 : Deform (Full L) (join y r) a1 (join z r :: a2) := l3
    have h1 : Deform (Full L) (join x h) a (c.map (join x) ++ join u r :: join z r :: a2) :=
      k3.trans (Deform.left q.inside
        ((Deform.cons (S := Full L) (y := join y r) r2 (OneMove.visible r ⟨i, f⟩) l3).trans
          (.square (S := Full L) (y := join y r) (z := join z r) (u := join u r) (i := .inl i)
            (j := .inl j) a2 (fun e => n (Sum.inl.inj e)) r2 r3 r4 (f.visible r) (g.visible r)
            (f'.visible r) (g'.visible r))))
    have way : Walk (Full L) (join x r) (join u r :: join z r :: a2) t :=
      .move (S := Full L) r1 (OneMove.visible r ⟨j, f'⟩)
        (.move (S := Full L) r4 (OneMove.visible r ⟨i, g'⟩) l1)
    refine h1.trans (T.alike _ (q.inside.append way) l ((seen_inside q _).trans ?_) e')
    rw [seen_new (e := Sum.inl) (s := join x r) (t := join u r) (OneMove.ne ⟨_, f'⟩),
      seen_new (e := Sum.inl) (s := join u r) (t := join z r) (OneMove.ne ⟨_, g'⟩), l2]
    rfl

/-- **The same loops.** If the hidden pieces are tight, then every walk of the puzzle can be
played between any two states of the machine, and two walks of the machine with the same ends
deform into each other exactly when the walks that they show do. -/
theorem same_loops (T : Tight R L) : SameLoops Sum.inl R (Full L) where
  fit _ ok := T.fit _ _ ok
  fill x ok := by
    obtain ⟨h, k⟩ := T.fill x ok
    exact ⟨join x h, k, rfl⟩
  play w := T.shows w
  lift {s t w} hs ht k := by
    obtain ⟨a, k1, k2⟩ := T.lifts k hs ht
    rw [join_look] at k1 k2
    rw [join_look] at k1
    exact ⟨a, k1, k2⟩
  loops {s t a b} h k := by
    refine ⟨T.down, fun d => ?_⟩
    have up := T.up d (h := look .inr s) (t := t) (a := a) (b := b)
    rw [join_look] at up
    exact up h k rfl rfl

end Main

/-! ### Rules, and hidden pieces that point at a block that holds -/

/-- Block `k` of rule `j` holds at `x` when one of its literals is true. The literal `(v, b)`
asks for the piece `v` to be in the place `b`. -/
def Holds (rule : J → K → List (V × Bool)) (x : V → Bool) (j : J) (k : K) : Prop :=
  ∃ l, l ∈ rule j k ∧ x l.1 = l.2

/-- The puzzle written by the rules. In every rule some block holds. -/
def Written (rule : J → K → List (V × Bool)) (x : V → Bool) : Prop :=
  ∀ j, ∃ k, Holds rule x j k

/-- No rule asks for both places of one piece. Such a rule would say nothing. -/
def Sharp (rule : J → K → List (V × Bool)) : Prop :=
  ∀ j v k k', (v, true) ∈ rule j k → (v, false) ∉ rule j k'

theorem bool_eq {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

section Rules

variable {rule : J → K → List (V × Bool)} {x y z u : V → Bool}

theorem Sharp.spare (S : Sharp rule) (j : J) (v : V) : ∃ b, ∀ k, (v, b) ∉ rule j k := by
  by_cases h : ∃ k, (v, true) ∈ rule j k
  · obtain ⟨k, h⟩ := h
    exact ⟨false, fun k' => S j v k k' h⟩
  · exact ⟨true, fun k h' => h ⟨k, h'⟩⟩

/-- Let the pieces in `F` stand where the rule does not ask for them. Then a block that holds
does not need them, so it still holds when they move. -/
theorem still {F : V → Prop} (ok : Written rule x) (j : J)
    (f : ∀ v, F v → ∀ k, (v, x v) ∉ rule j k) :
    ∃ k, ∀ y, (∀ v, ¬ F v → y v = x v) → Holds rule y j k := by
  obtain ⟨k, l, hl, e⟩ := ok j
  refine ⟨k, fun y h => ⟨l, hl, ?_⟩⟩
  rw [h l.1 fun m => f l.1 m k (by rw [e]; exact hl), e]

/-- One block of each rule holds before and after a legal move. -/
theorem common_edge (S : Sharp rule) (hx : Written rule x) (hy : Written rule y)
    (m : OneMove x y) (j : J) : ∃ k, Holds rule x j k ∧ Holds rule y j k := by
  obtain ⟨v, n, o⟩ := m
  obtain ⟨b, hb⟩ := S.spare j v
  by_cases h : x v = b
  · obtain ⟨k, hk⟩ := still (F := fun u => u = v) hx j fun u e k => by rw [e, h]; exact hb k
    exact ⟨k, hk x fun _ _ => rfl, hk y fun u e => o u e⟩
  · have h' : y v = b := bool_eq n fun e => h e.symm
    obtain ⟨k, hk⟩ := still (F := fun u => u = v) hy j fun u e k => by rw [e, h']; exact hb k
    exact ⟨k, hk x fun u e => (o u e).symm, hk y fun _ _ => rfl⟩

/-- One block of each rule holds at all four corners of a legal square. -/
theorem common_square (S : Sharp rule) {i j : V} (n : i ≠ j) (hx : Written rule x)
    (hy : Written rule y) (hz : Written rule z) (hu : Written rule u) (f : Flip i x y)
    (g : Flip j y z) (f' : Flip j x u) (r : J) :
    ∃ k, Holds rule x r k ∧ Holds rule y r k ∧ Holds rule z r k ∧ Holds rule u r k := by
  obtain ⟨b, hb⟩ := S.spare r i
  obtain ⟨c, hc⟩ := S.spare r j
  have ji : j ≠ i := fun e => n e.symm
  -- at some corner both moving pieces stand where the rule does not ask for them
  have corner : ∃ p, Written rule p ∧ p i = b ∧ p j = c ∧ ∀ v, v ≠ i → v ≠ j → p v = x v := by
    by_cases h1 : x i = b
    · by_cases h2 : x j = c
      · exact ⟨x, hx, h1, h2, fun _ _ _ => rfl⟩
      · exact ⟨u, hu, (f'.2 i n).trans h1, bool_eq f'.1 fun e => h2 e.symm,
          fun v _ hj => f'.2 v hj⟩
    · have yi : y i = b := bool_eq f.1 fun e => h1 e.symm
      by_cases h2 : x j = c
      · exact ⟨y, hy, yi, (f.2 j ji).trans h2, fun v hi _ => f.2 v hi⟩
      · exact ⟨z, hz, (g.2 i n).trans yi, bool_eq g.1 fun e => h2 ((f.2 j ji).symm.trans e.symm),
          fun v hi hj => (g.2 v hj).trans (f.2 v hi)⟩
  obtain ⟨p, hp, ei, ej, q⟩ := corner
  obtain ⟨k, hk⟩ := still (F := fun v => v = i ∨ v = j) hp r (by
    intro v h k
    rcases h with e | e
    · rw [e, ei]; exact hb k
    · rw [e, ej]; exact hc k)
  refine ⟨k, hk x fun v h => ?_, hk y fun v h => ?_, hk z fun v h => ?_, hk u fun v h => ?_⟩
  all_goals
    have hi : v ≠ i := fun e => h (.inl e)
    have hj : v ≠ j := fun e => h (.inr e)
  · exact (q v hi hj).symm
  · exact (f.2 v hi).trans (q v hi hj).symm
  · exact ((g.2 v hj).trans (f.2 v hi)).trans (q v hi hj).symm
  · exact (f'.2 v hj).trans (q v hi hj).symm

end Rules

/-- Hidden pieces that point at a block that holds, for every rule. `T j k` says that block `k`
of rule `j` holds. `ok T h` says that the hidden setting `h` is allowed then. -/
structure Pointer (ok : (J → K → Prop) → (H → Bool) → Prop) : Prop where
  fit : ∀ T h, ok T h → ∀ j, ∃ k, T j k
  fill : ∀ T : J → K → Prop, (∀ j, ∃ k, T j k) → ∃ h, ok T h
  joined : ∀ T h g, ok T h → ok T g → ∃ a, Walk (ok T) h a g
  major : ∀ T, Major (ok T)
  both : ∀ T U h, ok (fun j k => T j k ∧ U j k) h ↔ ok T h ∧ ok U h

/-- Hidden pieces of this kind are tight. -/
theorem Pointer.tight [Listed H] {ok : (J → K → Prop) → (H → Bool) → Prop} (P : Pointer ok)
    {rule : J → K → List (V × Bool)} (S : Sharp rule) :
    Tight (Written rule) fun x => ok (Holds rule x) where
  fit _ h := P.fit _ h
  fill _ := P.fill _
  joined _ := P.joined _
  flat _ _ _ _ _ k l := no_loops (P.major _) k l
  edge x y hx hy m := by
    obtain ⟨h, k⟩ := P.fill _ (common_edge S hx hy m)
    exact ⟨h, (P.both _ _ h).1 k⟩
  edge_joined x y h g _ a b := by
    obtain ⟨c, w⟩ := P.joined _ h g ((P.both _ _ h).2 a) ((P.both _ _ g).2 b)
    exact ⟨c, w.mono fun k => (P.both _ _ k).1⟩
  square x y z u i j n hx hy hz hu f g f' _ := by
    obtain ⟨h, k⟩ := P.fill _ (common_square S n hx hy hz hu f g f')
    have k1 := (P.both _ _ h).1 k
    have k2 := (P.both _ _ h).1 k1.2
    exact ⟨h, k1.1, k2.1, (P.both _ _ h).1 k2.2⟩

/-! ### Joining hidden settings by short walks -/

theorem gap_comm (o y : I → Bool) : ∀ l, gap o y l = gap y o l
  | [] => rfl
  | i :: l => by simp only [gap, gap_comm o y l, eq_comm (a := y i)]

/-- Let one of any two different members of `S` have a legal move toward the other. Then walks
in `S` join all its members. -/
theorem reach [Listed H] {S : (H → Bool) → Prop}
    (step : ∀ h g, S h → S g → h ≠ g → ∃ i k, h i ≠ g i ∧ S k ∧ (Flip i h k ∨ Flip i g k)) :
    ∀ (n : Nat) (h g : H → Bool), gap h g Listed.all < n → S h → S g → ∃ a, Walk S h a g
  | 0, _, _, lt, _, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, h, g, lt, hh, hg => by
    by_cases e : h = g
    · exact ⟨[], e ▸ .stop hh⟩
    · obtain ⟨i, k, d, s, f | f⟩ := step h g hh hg e
      · have ki : k i = g i := bool_eq f.1 fun z => d z.symm
        have less : gap g k Listed.all < gap g h Listed.all := by
          refine gap_lt (i := i) (fun j => ?_) ki d _ (Listed.complete i)
          by_cases ji : j = i
          · rw [ji]; exact Or.inl ki
          · exact Or.inr (f.2 j ji)
        rw [gap_comm g k, gap_comm g h] at less
        obtain ⟨a, w⟩ := reach step n k g (by omega) s hg
        exact ⟨k :: a, .move hh ⟨i, f⟩ w⟩
      · have ki : k i = h i := bool_eq f.1 d
        have less : gap h k Listed.all < gap h g Listed.all := by
          refine gap_lt (i := i) (fun j => ?_) ki (fun z => d z.symm) _ (Listed.complete i)
          by_cases ji : j = i
          · rw [ji]; exact Or.inl ki
          · exact Or.inr (f.2 j ji)
        obtain ⟨a, w⟩ := reach step n h k (by omega) hh s
        exact ⟨a ++ [g], w.append (.move s ⟨i, f.symm⟩ (.stop hg))⟩

open Classical in
/-- The hidden setting `h` with the piece `i` put in the place `b`. -/
noncomputable def put (h : H → Bool) (i : H) (b : Bool) : H → Bool :=
  fun j => if j = i then b else h j

theorem put_same (h : H → Bool) (i : H) (b : Bool) : put h i b i = b := if_pos rfl

theorem put_other (h : H → Bool) {i j : H} (b : Bool) (n : j ≠ i) : put h i b j = h j := if_neg n

theorem put_flip {h : H → Bool} {i : H} {b : Bool} (n : b ≠ h i) : Flip i h (put h i b) :=
  ⟨by rw [put_same]; exact n, fun _ k => put_other h b k⟩

theorem differ {h g : H → Bool} (n : h ≠ g) : ∃ i, h i ≠ g i :=
  Classical.byContradiction fun no => n (funext fun i =>
    Classical.byContradiction fun k => no ⟨i, k⟩)

instance : Listed Bool := ⟨[false, true], fun a => by cases a <;> simp⟩

instance [Listed J] [Listed K] : Listed (J × K) where
  all := (Listed.all : List J).bind fun j => (Listed.all : List K).map fun k => (j, k)
  complete := fun (j, k) =>
    List.mem_bind.2 ⟨j, Listed.complete j, List.mem_map.2 ⟨k, Listed.complete k, rfl⟩⟩

/-! ### Step 3. Rods

Every rule names three literals and gets one rod. A rod has two hidden bits, so it has four
places. In each place it stands for one literal of its rule, and it can only be there when that
literal is true. So each condition is about one rod and one visible piece. -/

/-- The number of the literal for which a rod in the place `(p, q)` stands. -/
def pick (p q : Bool) : Fin 3 := if q then 2 else if p then 1 else 0

/-- Every rod stands for a literal that is true. -/
def Aim (T : Q → Fin 3 → Prop) (h : Q × Bool → Bool) : Prop :=
  ∀ r, T r (pick (h (r, false)) (h (r, true)))

theorem aim_put {T : Q → Fin 3 → Prop} {h : Q × Bool → Bool} (ok : Aim T h) (r : Q) (c b : Bool)
    (t : T r (pick (put h (r, c) b (r, false)) (put h (r, c) b (r, true)))) :
    Aim T (put h (r, c) b) := by
  intro s
  by_cases e : s = r
  · rw [e]; exact t
  · rw [put_other h b fun z => e (congrArg Prod.fst z),
      put_other h b fun z => e (congrArg Prod.fst z)]
    exact ok s

theorem rod_pointer [Listed Q] : Pointer (Aim : (Q → Fin 3 → Prop) → (Q × Bool → Bool) → Prop) where
  fit _ _ ok r := ⟨_, ok r⟩
  fill T some := by
    have spot : ∀ r, ∃ w : Bool × Bool, T r (pick w.1 w.2) := by
      intro r
      obtain ⟨k, t⟩ := some r
      match k, t with
      | 0, t => exact ⟨(false, false), t⟩
      | 1, t => exact ⟨(true, false), t⟩
      | 2, t => exact ⟨(false, true), t⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice spot
    exact ⟨fun | (r, false) => (w r).1 | (r, true) => (w r).2, hw⟩
  joined T h g hh hg := by
    refine reach ?_ _ h g (Nat.lt_succ_self _) hh hg
    clear hh hg h g
    intro h g hh hg n
    obtain ⟨⟨r, c⟩, n⟩ := differ n
    by_cases q : h (r, true) = g (r, true)
    · -- the rods agree in `q`, so they differ in `p`, and `p` can move at once
      cases c with
      | true => exact absurd q n
      | false =>
        refine ⟨(r, false), put h (r, false) (g (r, false)), n, aim_put hh r _ _ ?_,
          .inl (put_flip fun z => n z.symm)⟩
        rw [put_same, put_other h _ (by simp), q]
        exact hg r
    · -- one of the rods has `q = 1`, so literal 2 is true and the other rod can go there
      cases e : g (r, true) with
      | true =>
        have two := hg r
        rw [e] at two q
        refine ⟨(r, true), put h (r, true) true, by rw [e]; exact q, aim_put hh r _ _ ?_,
          .inl (put_flip fun z => q z.symm)⟩
        rw [put_same]
        exact two
      | false =>
        rw [e] at q
        have q' : h (r, true) = true := by revert q; cases h (r, true) <;> simp
        have two := hh r
        rw [q'] at two
        refine ⟨(r, true), put g (r, true) true, by rw [e]; exact q, aim_put hg r _ _ ?_,
          .inr (put_flip (by rw [e]; simp))⟩
        rw [put_same]
        exact two
  major T := pairs_major (fun r a b => T r (pick a b)) (fun r => (r, false)) fun r => (r, true)
  both _ _ _ := ⟨fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩, fun h r => ⟨h.1 r, h.2 r⟩⟩

/-- The rod machine for the rules `G`. Every rod stands for a literal that is true. -/
def Rods (G : Q → Fin 3 → V × Bool) (x : V → Bool) (h : Q × Bool → Bool) : Prop :=
  ∀ r, x (G r (pick (h (r, false)) (h (r, true)))).1 = (G r (pick (h (r, false)) (h (r, true)))).2

/-- **Rods keep the loops.** Let every rule name three literals, and let no rule ask for both
places of one piece. Then the rod machine has the same solutions and the same loops as the
puzzle that the rules write. -/
theorem rods_keep_loops [Listed Q] (G : Q → Fin 3 → V × Bool)
    (sharp : ∀ r k k', (G r k).1 = (G r k').1 → (G r k).2 = (G r k').2) :
    SameLoops Sum.inl (fun x => ∀ r, ∃ k, x (G r k).1 = (G r k).2) (Full (Rods G)) := by
  have S : Sharp fun r k => [G r k] := by
    intro r v k k' h h'
    have e := List.mem_singleton.1 h
    have e' := List.mem_singleton.1 h'
    have := sharp r k k' (by rw [← e, ← e'])
    rw [← e, ← e'] at this
    exact Bool.noConfusion this
  have same : ∀ x r k, Holds (fun r k => [G r k]) x r k = (x (G r k).1 = (G r k).2) :=
    fun x r k => propext ⟨fun ⟨l, m, e⟩ => by rw [List.mem_singleton.1 m] at e; exact e,
      fun e => ⟨_, List.mem_singleton.2 rfl, e⟩⟩
  have puzzle : Written (fun r k => [G r k]) = fun x => ∀ r, ∃ k, x (G r k).1 = (G r k).2 := by
    funext x; simp only [Written, same]
  have machine : (fun x => Aim (Holds (fun r k => [G r k]) x)) = Rods G := by
    funext x h; simp only [Aim, Rods, same]
  exact puzzle ▸ machine ▸ same_loops (rod_pointer.tight S)

/-! ### Step 4. Splitting a long rule

Cut a long rule into `m + 1` blocks. Hidden pieces `z 0, ..., z (m - 1)` link the blocks.
The short rules are

    block 0 or z 0,   not z 0 or block 1 or z 1,   ...,   not z (m - 1) or block m.

Each of them names at most two hidden pieces. -/

/-- The links of one rule read as signals. Signal 0 is always on, signal `k + 1` is the hidden
piece `k`, and every signal after the last hidden piece is off. -/
def on {m : Nat} (z : Fin m → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => if h : k < m then z ⟨k, h⟩ else false

/-- If signal `k` is on, then block `k` holds or signal `k + 1` is on. -/
def Chain {m : Nat} (T : J → Fin (m + 1) → Prop) (z : J × Fin m → Bool) : Prop :=
  ∀ j (k : Fin (m + 1)), on (fun i => z (j, i)) k.val = true →
    T j k ∨ on (fun i => z (j, i)) (k.val + 1) = true

section Chains

variable {m : Nat} {T : J → Fin (m + 1) → Prop}

theorem on_end (z : Fin m → Bool) {k : Nat} (h : m < k) : on z k = false := by
  cases k with
  | zero => omega
  | succ k => exact dif_neg (by omega)

theorem on_maj (x y z : Fin m → Bool) (k : Nat) :
    on (fun i => maj (x i) (y i) (z i)) k = maj (on x k) (on y k) (on z k) := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < m
    · simp only [on, dif_pos h]
    · simp only [on, dif_neg h]; rfl

/-- Going along two different rows of signals, there is a last place where they differ. -/
theorem last_difference (x y : Fin m → Bool) : ∀ (d k : Nat), k + d = m + 1 → on x k ≠ on y k →
    ∃ i, on x i ≠ on y i ∧ on x (i + 1) = on y (i + 1)
  | 0, k, e, n => absurd ((on_end x (by omega)).trans (on_end y (by omega)).symm) n
  | d + 1, k, e, n => by
    by_cases q : on x (k + 1) = on y (k + 1)
    · exact ⟨k, n, q⟩
    · exact last_difference x y d (k + 1) (by omega) q

theorem on_put (h : J × Fin m → Bool) (j : J) (e : Fin m) (k : Nat) :
    on (fun i => put h (j, e) true (j, i)) k =
      if k = e.val + 1 then true else on (fun i => h (j, i)) k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases q : k < m
    · simp only [on, dif_pos q]
      by_cases ke : k = e.val
      · subst ke
        rw [if_pos rfl]; exact put_same _ _ _
      · rw [if_neg (by omega)]
        exact put_other _ _ fun z => ke (congrArg (fun w => w.2.val) z)
    · have := e.isLt
      simp only [on, dif_neg q]
      rw [if_neg (by omega)]

/-- A link can be switched on when it is on in another allowed setting that agrees with this one
in the next signal. -/
theorem switch_on {h g : J × Fin m → Bool} (hh : Chain T h) (hg : Chain T g) (j : J) (e : Fin m)
    (now : on (fun i => g (j, i)) (e.val + 1) = true)
    (next : on (fun i => h (j, i)) (e.val + 1 + 1) = on (fun i => g (j, i)) (e.val + 1 + 1)) :
    Chain T (put h (j, e) true) := by
  intro r k o
  by_cases rj : r = j
  · subst rj
    rw [on_put] at o ⊢
    by_cases k1 : k.val = e.val + 1
    · rw [k1, if_neg (by omega), next]
      have := hg r k
      rw [k1] at this
      exact this now
    · rw [if_neg k1] at o
      by_cases k2 : k.val + 1 = e.val + 1
      · rw [if_pos k2]; exact Or.inr rfl
      · rw [if_neg k2]; exact hh r k o
  · have row : (fun i => put h (j, e) true (r, i)) = fun i => h (r, i) :=
      funext fun i => put_other h true fun z => rj (congrArg Prod.fst z)
    rw [row] at o ⊢
    exact hh r k o

theorem chain_pointer [Listed J] [Listed (Fin m)] :
    Pointer (Chain : (J → Fin (m + 1) → Prop) → (J × Fin m → Bool) → Prop) where
  fit T h ok j := by
    refine Classical.byContradiction fun no => ?_
    -- without a block that holds all signals would be on, also the last one
    have all : ∀ k, k ≤ m + 1 → on (fun i => h (j, i)) k = true := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro le
        rcases ok j ⟨k, by omega⟩ (ih (by omega)) with t | t
        · exact absurd ⟨_, t⟩ no
        · exact t
    have last := all (m + 1) (Nat.le_refl _)
    rw [on_end _ (Nat.lt_succ_self m)] at last
    exact Bool.noConfusion last
  fill T some := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice some
    refine ⟨fun (j, i) => decide (i.val < (f j).val), ?_⟩
    -- signal `k` is on up to the chosen block
    have up : ∀ j k, on (fun i : Fin m => decide (i.val < (f j).val)) k = true ↔
        k ≤ (f j).val := by
      intro j k
      have := (f j).isLt
      cases k with
      | zero => simp [on]
      | succ k =>
        by_cases q : k < m
        · simp only [on, dif_pos q, decide_eq_true_eq]; omega
        · simp only [on, dif_neg q]
          constructor
          · intro z; exact Bool.noConfusion z
          · intro z; omega
    intro j k o
    have le := (up j k.val).1 o
    by_cases e : k.val = (f j).val
    · rw [Fin.ext e]; exact Or.inl (hf j)
    · exact Or.inr ((up j (k.val + 1)).2 (by omega))
  joined T h g hh hg := by
    refine reach ?_ _ h g (Nat.lt_succ_self _) hh hg
    clear hh hg h g
    intro h g hh hg n
    obtain ⟨⟨j, c⟩, n⟩ := differ n
    have lt := c.isLt
    have start : on (fun i => h (j, i)) (c.val + 1) ≠ on (fun i => g (j, i)) (c.val + 1) := by
      simp only [on, dif_pos lt]; exact n
    obtain ⟨i, d, next⟩ := last_difference _ _ (m - c.val) (c.val + 1) (by omega) start
    cases i with
    | zero => exact absurd rfl d
    | succ e =>
      have em : e < m := Classical.byContradiction fun no =>
        d ((on_end _ (by omega)).trans (on_end _ (by omega)).symm)
      have here : ∀ z : J × Fin m → Bool, on (fun i => z (j, i)) (e + 1) = z (j, ⟨e, em⟩) :=
        fun z => dif_pos em
      have d' : h (j, ⟨e, em⟩) ≠ g (j, ⟨e, em⟩) := by rw [← here h, ← here g]; exact d
      refine ⟨(j, ⟨e, em⟩), ?_⟩
      cases q : g (j, ⟨e, em⟩) with
      | true =>
        rw [q] at d'
        exact ⟨_, d', switch_on hh hg j ⟨e, em⟩ ((here g).trans q) next,
          .inl (put_flip fun z => d' z.symm)⟩
      | false =>
        rw [q] at d'
        have q' : h (j, ⟨e, em⟩) = true := by revert d'; cases h (j, ⟨e, em⟩) <;> simp
        exact ⟨_, d', switch_on hg hh j ⟨e, em⟩ ((here h).trans q') next.symm,
          .inr (put_flip (by rw [q]; simp))⟩
  major T := by
    intro x y z hx hy hz j k
    rw [on_maj (fun i => x (j, i)) (fun i => y (j, i)) fun i => z (j, i),
      on_maj (fun i => x (j, i)) (fun i => y (j, i)) fun i => z (j, i)]
    exact maj_pair (C := fun a b => a = true → T j k ∨ b = true) (hx j k) (hy j k) (hz j k)
  both T U z := by
    refine ⟨fun h => ⟨fun j k o => (h j k o).imp And.left id,
      fun j k o => (h j k o).imp And.right id⟩, fun h j k o => ?_⟩
    rcases h.1 j k o with t | t
    · rcases h.2 j k o with u | u
      · exact Or.inl ⟨t, u⟩
      · exact Or.inr u
    · exact Or.inr t

end Chains

/-- All numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · simp only [fins, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, fins_complete n j, rfl⟩

instance {n : Nat} : Listed (Fin n) := ⟨fins n, fins_complete n⟩

/-- **Splitting keeps the loops.** Let no rule ask for both places of one piece. Link the blocks
of every rule by a chain of hidden pieces. The new machine has the same solutions and the same
loops as the puzzle that the long rules write. -/
theorem split_keeps_loops [Listed J] {m : Nat} (rule : J → Fin (m + 1) → List (V × Bool))
    (S : Sharp rule) : SameLoops Sum.inl (Written rule) (Full fun x => Chain (Holds rule x)) :=
  same_loops (chain_pointer.tight S)

/-! ### Step 5. Every puzzle

Let `R` be any set of legal positions of `n` pieces. Every illegal position `p` gives one long
rule: some piece is not where `p` has it. Cut this rule into `n + 2` blocks. The first and the
last block are empty, and block `k + 1` holds the literal of piece `k`. Then every short rule
has at most three literals, and it gets one rod. -/

/-- The illegal positions. -/
abbrev Bad {n : Nat} (R : (Fin n → Bool) → Prop) : Type := {p : Fin n → Bool // ¬ R p}

/-- Every position of `n` pieces. -/
def positions : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (positions n).bind fun p =>
      [fun i => Fin.cases (motive := fun _ => Bool) false p i,
       fun i => Fin.cases (motive := fun _ => Bool) true p i]

theorem positions_complete : ∀ (n : Nat) (p : Fin n → Bool), p ∈ positions n
  | 0, p => by
    have e : p = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | n + 1, p => by
    refine List.mem_bind.2 ⟨fun i => p i.succ, positions_complete n _, ?_⟩
    have e : p = fun i => Fin.cases (motive := fun _ => Bool) (p 0) (fun i => p i.succ) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : p 0 with
    | false => rw [h] at e; rw [e]; exact List.mem_cons_self _ _
    | true =>
      rw [h] at e; rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

open Classical in
noncomputable instance {n : Nat} (R : (Fin n → Bool) → Prop) : Listed (Bad R) where
  all := (positions n).filterMap fun p => if h : R p then none else some ⟨p, h⟩
  complete := fun ⟨p, h⟩ =>
    List.mem_filterMap.2 ⟨p, positions_complete n p, dif_neg h⟩

section Every

variable {n : Nat} {R : (Fin n → Bool) → Prop}

/-- The blocks of the long rule against the position `p`. -/
def against (p : Fin n → Bool) : Fin (n + 2) → List (Fin n × Bool)
  | ⟨0, _⟩ => []
  | ⟨k + 1, _⟩ => if h : k < n then [(⟨k, h⟩, !p ⟨k, h⟩)] else []

theorem against_mem {p : Fin n → Bool} {k : Fin (n + 2)} {l : Fin n × Bool}
    (h : l ∈ against p k) : l.2 = !p l.1 := by
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => exact absurd h (List.not_mem_nil _)
  | succ k =>
    by_cases q : k < n
    · simp only [against, dif_pos q, List.mem_singleton] at h
      rw [h]
    · simp only [against, dif_neg q] at h
      exact absurd h (List.not_mem_nil _)

theorem against_sharp : Sharp fun p : Bad R => against p.1 := by
  intro p v k k' h h'
  have a := against_mem h
  have b := against_mem h'
  rw [← a] at b
  exact Bool.noConfusion b

/-- The long rules against all illegal positions write the puzzle. -/
theorem against_written (x : Fin n → Bool) :
    Written (fun p : Bad R => against p.1) x ↔ R x := by
  constructor
  · intro h
    refine Classical.byContradiction fun no => ?_
    obtain ⟨k, l, m, e⟩ := h ⟨x, no⟩
    have f : l.2 = !x l.1 := against_mem m
    rw [e] at f
    revert f
    cases l.2 <;> simp
  · intro ok p
    obtain ⟨i, d⟩ := differ fun e : x = p.1 => p.2 (e ▸ ok)
    refine ⟨⟨i.val + 1, by omega⟩, (i, !p.1 i), ?_, ?_⟩
    · simp only [against, dif_pos i.isLt, List.mem_singleton]
    · show x i = !p.1 i
      revert d
      cases x i <;> cases p.1 i <;> simp

/-- The three literals for which the rod `(p, k)` can stand. They name links of the rule against
`p` and at most one piece of the puzzle. -/
def literal : Bad R × Fin (n + 2) → Fin 3 → (Fin n ⊕ Bad R × Fin (n + 1)) × Bool
  | (p, ⟨0, _⟩) => fun _ => (.inr (p, ⟨0, Nat.succ_pos n⟩), true)
  | (p, ⟨k + 1, _⟩) =>
    if h : k < n then fun
      | 0 => (.inr (p, ⟨k, Nat.lt_succ_of_lt h⟩), false)
      | 1 => (.inl ⟨k, h⟩, !p.1 ⟨k, h⟩)
      | 2 => (.inr (p, ⟨k + 1, Nat.succ_lt_succ h⟩), true)
    else fun _ => (.inr (p, ⟨n, Nat.lt_succ_self n⟩), false)

theorem three {P : Fin 3 → Prop} : (∃ t, P t) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · intro ⟨t, h⟩
    match t, h with
    | 0, h => exact Or.inl h
    | 1, h => exact Or.inr (Or.inl h)
    | 2, h => exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h <;> exact ⟨_, h⟩

theorem literal_sharp (r : Bad R × Fin (n + 2)) (t t' : Fin 3)
    (e : (literal r t).1 = (literal r t').1) : (literal r t).2 = (literal r t').2 := by
  obtain ⟨p, k, hk⟩ := r
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < n
    · simp only [literal, dif_pos h] at e ⊢
      match t, t' with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => simp at e
      | 1, 0 => simp at e
      | 1, 2 => simp at e
      | 2, 1 => simp at e
      | 0, 2 => simp at e
      | 2, 0 => simp at e
    · simp only [literal, dif_neg h]

/-- The short rules, written with three literals each, say the same as the chains. -/
theorem literal_chain (s : Fin n ⊕ Bad R × Fin (n + 1) → Bool) :
    (∀ r, ∃ t, s (literal r t).1 = (literal r t).2) ↔
      Full (fun x => Chain (Holds (fun p : Bad R => against p.1) x)) s := by
  have one : ∀ (p : Bad R) (k : Fin (n + 2)),
      (∃ t, s (literal (p, k) t).1 = (literal (p, k) t).2) ↔
        (on (fun i => look .inr s (p, i)) k.val = true →
          Holds (fun p : Bad R => against p.1) (look .inl s) p k ∨
            on (fun i => look .inr s (p, i)) (k.val + 1) = true) := by
    intro p ⟨k, hk⟩
    rw [three]
    cases k with
    | zero =>
      simp only [literal, on, Holds, against, look, or_self, dif_pos (Nat.succ_pos n)]
      simp
    | succ k =>
      by_cases h : k < n
      · simp only [literal, on, Holds, against, look, dif_pos h, dif_pos (Nat.lt_succ_of_lt h),
          dif_pos (Nat.succ_lt_succ h)]
        cases s (.inr (p, ⟨k, Nat.lt_succ_of_lt h⟩)) <;> simp
      · have e : k = n := by omega
        subst e
        simp only [literal, on, Holds, against, look, dif_neg h, dif_pos (Nat.lt_succ_self k),
          dif_neg (Nat.lt_irrefl (k + 1))]
        simp
  exact ⟨fun h p k => (one p k).1 (h (p, k)), fun h r => (one r.1 r.2).2 (h r.1 r.2)⟩

end Every

/-- **Every puzzle keeps its loops.** Let `R` be any set of legal positions of `n` pieces. There
is a machine of plates and rods that has the same solutions and the same loops. It has the `n`
plates of the puzzle, `n + 1` hidden plates and `n + 2` rods for each illegal position. A plate
has two places and a rod has two bits, so four places. Each condition is about one plate and one
rod. -/
theorem every_puzzle_keeps_loops {n : Nat} (R : (Fin n → Bool) → Prop) :
    ∃ fits : Fin n ⊕ Bad R × Fin (n + 1) → Bad R × Fin (n + 2) → Bool → Bool → Bool → Prop,
      SameLoops (fun i => Sum.inl (Sum.inl i)) R fun s =>
        ∀ plate rod,
          fits plate rod (s (.inl plate)) (s (.inr (rod, false))) (s (.inr (rod, true))) := by
  refine ⟨fun plate rod b p q => (literal rod (pick p q)).1 = plate →
    b = (literal rod (pick p q)).2, ?_⟩
  have long := split_keeps_loops (fun p : Bad R => against p.1) against_sharp
  have rods := rods_keep_loops (literal (R := R)) literal_sharp
  have e1 : Written (fun p : Bad R => against p.1) = R :=
    funext fun x => propext (against_written x)
  have e2 : (fun s => ∀ r, ∃ t, s (literal (R := R) r t).1 = (literal r t).2) =
      Full fun x => Chain (Holds (fun p : Bad R => against p.1) x) :=
    funext fun s => propext (literal_chain s)
  rw [e1] at long
  rw [e2] at rods
  have all := long.comp rods
  have e3 : Full (Rods (literal (R := R))) = fun s => ∀ plate rod,
      (literal rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).1 = plate →
        s (.inl plate) = (literal rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).2 :=
    funext fun s => propext ⟨fun h plate rod e => e ▸ h rod, fun h rod => h _ rod rfl⟩
  rw [e3] at all
  exact all

/-! ### Two places are not enough

A rod has four places. Suppose that every part of a machine has only two places and every
condition is about two parts. By step 1 this machine has no loops, so it can only serve a puzzle
without loops. Three pieces that are never all in the same place are a puzzle with a loop. The six
legal positions form a ring, and no square of the ring is legal. -/

/-- A machine without loops only serves puzzles without loops. -/
theorem two_places_lose_loops [Listed I] {e : V → I} {R : (V → Bool) → Prop}
    {S : (I → Bool) → Prop} (M : Major S) (A : SameLoops e R S) {x y : V → Bool}
    {a b : List (V → Bool)} (h : Walk R x a y) (k : Walk R x b y) : Deform R x a b := by
  obtain ⟨s, hs, rfl⟩ := A.fill x h.first
  obtain ⟨t, ht, rfl⟩ := A.fill y h.last
  obtain ⟨a', ha, rfl⟩ := A.lift hs ht h
  obtain ⟨b', hb, rfl⟩ := A.lift hs ht k
  exact (A.loops ha hb).1 (no_loops M ha hb)

/-- Three pieces that are never all in the same place. -/
def Mixed (x : Fin 3 → Bool) : Prop := ¬ (x 0 = x 1 ∧ x 1 = x 2)

theorem third : ∀ {i j : Fin 3}, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ x, Mixed x → ¬ (x i = x k ∧ x j = x k)
  | 0, 0, n | 1, 1, n | 2, 2, n => absurd rfl n
  | 0, 1, _ | 1, 0, _ => ⟨2, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩
  | 0, 2, _ | 2, 0, _ => ⟨1, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩
  | 1, 2, _ | 2, 1, _ => ⟨0, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩

/-- Every square has an illegal corner. -/
theorem no_square {x y z u : Fin 3 → Bool} {i j : Fin 3} (n : i ≠ j) (f : Flip i x y)
    (g : Flip j y z) (f' : Flip j x u) (g' : Flip i u z) (hx : Mixed x) (hy : Mixed y)
    (hz : Mixed z) (hu : Mixed u) : False := by
  obtain ⟨k, ki, kj, alike⟩ := third n
  have yk := f.2 k ki
  have uk := f'.2 k kj
  have zk := (g.2 k kj).trans yk
  have yj := f.2 j n.symm
  have ui := f'.2 i n
  have zi := g.2 i n
  have zj := g'.2 j n.symm
  by_cases a : x i = x k
  · by_cases b : x j = x k
    · exact alike x hx ⟨a, b⟩
    · exact alike u hu ⟨by rw [ui, uk, a], by rw [uk]; exact bool_eq f'.1 fun e => b e.symm⟩
  · have yi : y i = x k := bool_eq f.1 fun e => a e.symm
    by_cases b : x j = x k
    · exact alike y hy ⟨by rw [yi, yk], by rw [yj, yk, b]⟩
    · exact alike z hz ⟨by rw [zi, zk, yi],
        by rw [zj, zk]; exact bool_eq f'.1 fun e => b e.symm⟩

/-- How often piece 0 is switched on while piece 1 is on, less how often it is switched off. -/
def turns : (Fin 3 → Bool) → List (Fin 3 → Bool) → Int
  | _, [] => 0
  | x, y :: a =>
    (if x 1 && y 1 then (if y 0 then 1 else 0) - (if x 0 then 1 else 0) else 0) + turns y a

theorem turns_keep {x : Fin 3 → Bool} {a b : List (Fin 3 → Bool)} (d : Deform Mixed x a b) :
    Mixed x → turns x a = turns x b := by
  induction d with
  | refl _ _ => exact fun _ => rfl
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons ok _ _ ih => intro _; simp only [turns, ih ok]
  | @back x y a _ _ =>
    intro _
    simp only [turns]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> simp <;> omega
  | square _ n oy oz ou f g f' g' => exact fun h => (no_square n f g f' g' h oy oz ou).elim

/-- The position with the given places. -/
def spot (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

/-- The round trip through all six legal positions. -/
theorem ring : Walk Mixed (spot true false false)
    [spot true true false, spot false true false, spot false true true, spot false false true,
      spot true false true, spot true false false] (spot true false false) := by
  have m0 : ∀ a b c, OneMove (spot a b c) (spot (!a) b c) := fun a b c =>
    ⟨0, by cases a <;> simp [spot], fun | 0, n => absurd rfl n | 1, _ => rfl | 2, _ => rfl⟩
  have m1 : ∀ a b c, OneMove (spot a b c) (spot a (!b) c) := fun a b c =>
    ⟨1, by cases b <;> simp [spot], fun | 0, _ => rfl | 1, n => absurd rfl n | 2, _ => rfl⟩
  have m2 : ∀ a b c, OneMove (spot a b c) (spot a b (!c)) := fun a b c =>
    ⟨2, by cases c <;> simp [spot], fun | 0, _ => rfl | 1, _ => rfl | 2, n => absurd rfl n⟩
  have ok : ∀ a b c, ¬ (a = b ∧ b = c) → Mixed (spot a b c) := fun _ _ _ h => h
  exact .move (ok _ _ _ (by decide)) (m1 _ _ _) <| .move (ok _ _ _ (by decide)) (m0 _ _ _) <|
    .move (ok _ _ _ (by decide)) (m2 _ _ _) <| .move (ok _ _ _ (by decide)) (m1 _ _ _) <|
    .move (ok _ _ _ (by decide)) (m0 _ _ _) <| .move (ok _ _ _ (by decide)) (m2 _ _ _) <|
    .stop (ok _ _ _ (by decide))

/-- **Two places are not enough.** Three pieces that are never all in the same place have a round
trip that does not deform to nothing. No machine of finitely many parts with two places each and
with conditions about two parts each has the same loops. -/
theorem two_places_fail [Listed I] (C : J → Bool → Bool → Prop) (p q : J → I) (e : Fin 3 → I) :
    ¬ SameLoops e Mixed fun s => ∀ j, C j (s (p j)) (s (q j)) := by
  intro A
  have d := two_places_lose_loops (pairs_major C p q) A ring (.stop ring.first)
  exact absurd (turns_keep d ring.first) (by decide)

end LoopsKept

#print axioms LoopsKept.every_puzzle_keeps_loops
#print axioms LoopsKept.SameLoops.solutions
#print axioms LoopsKept.rods_keep_loops
#print axioms LoopsKept.split_keeps_loops
#print axioms LoopsKept.same_loops
#print axioms LoopsKept.no_loops
#print axioms LoopsKept.two_places_fail
