/-!
Prepend `UniversalPuzzle.lean`, `NoIdleLoops.lean` and `LoopsKept.lean`.

Small machines of plates and rods with exactly the loops of the puzzle.

A plate has two places. A rod slides in two directions and has two places in each of them, so it has
four places in all. Parts only get in each other's way two at a time, and always one plate and one
rod. Each rod touches at most three plates. This file shows that such parts are enough for every
finite reversible puzzle, that the number of parts follows the size of a circuit that describes the
puzzle, and that the hidden parts add no loops of their own.

Loops. Two plays with the same ends count as the same when small changes lead from one to the other.
A move that is taken back at once may be inserted or deleted. Two moves in a row of different parts
may be done in the other order when all four states are legal. A loop is a play that comes back to
its start and cannot be changed into standing still.

What a puzzle player can take away. You may shift hidden parts for as long as you like. When you
come back to the same arrangement and no visible move was made, you have gone around nothing, and
your play can be shrunk to standing still. If you cannot shrink a round trip, then it goes around
something in the puzzle itself. And hidden parts never cost you a visible move. Every solution can
be played, move by move, from every arrangement of the hidden parts to every other one.

There are two kinds of puzzles in this file.

* The puzzle is a map of positions and moves, and nothing else is given. Then a loop of the puzzle
  is a round trip that is not trivial after all moves that are taken back at once are deleted. Here
  the machine is called exact. The word is defined in `NoIdleLoops.Exact`. Every position is shown.
  Every play shows a solution. Every solution is shown, with exactly its moves, by a play between
  any two arrangements that show its ends. Two plays with the same ends can be changed into each
  other if and only if the solutions that they show agree after all moves that are taken back at
  once are deleted.
* The puzzle consists of n visible plates, one of them moves at a time, and some sets of places are
  legal. Here two moves of different plates are independent when all four positions are legal. Then
  the puzzle has squares of its own, and a round trip around such a square is trivial. This is the
  notion `LoopsKept.SameLoops`.

What is proved. Let g be the number of NAND gates of the given circuit.

* `small_rods`. The positions are shown by pictures of n bits. The circuit tells of two pictures
  whether the first shows a position, whether the second does, and whether they are joined by a
  move. For every reversible puzzle there is an exact machine with 28 n + 3 g + 37 plates and 66 n +
  7 g + 80 rods.
* `small_rods_pictures`. When every picture shows a position of its own, 19 n + 3 g + 19 plates and
  45 n + 7 g + 38 rods are enough.
* `one_box_rods`. Take N positions. One box with a switch for every ordered pair of positions, with
  12 N² + 88 N + 46 further plates and 28 N² + 206 N + 101 rods, is an exact machine for every
  reversible puzzle on these positions. Each switch says whether the puzzle has this move.
* `rods_iff_reversible`. A finite puzzle has an exact machine of plates and rods if and only if it
  is reversible.
* `circuit_keeps_loops` and `bits_keep_loops`. The second kind of puzzle. The circuit tells which
  positions of the n visible plates are legal. Then 36 g + 195 n + 120 hidden plates and 84 g + 447
  n + 277 rods give a machine with the same solutions and the same loops. So the squares of
  independent moves of the puzzle are kept, and there are no others.
* `circuit_rules`. The same with rules that name at most three pieces each in place of rods.
* `rods_for_rules`, `rods_for_plain_rules` and `short_rules_keep_loops`. Any rules that name at most
  three pieces each can be replaced by rods, one rod for each rule. A rule may name fewer pieces,
  and it may name both places of one piece.
* `three_sheets` and `copies_flat`. The reason for the second part, see below.

How the first part works. `NoIdleLoops.small_exact` gives a machine with rules that name at most
three pieces. A rule is a list of choices, and one of them has to be true. Its rod has one stop for
each choice, and it can stand there only while the choice is true. The third stop uses two of the
four places. A rule with fewer choices uses a choice twice. A rule that always holds gets a rod
without contacts. Rods follow every walk of the plates and add no loops (`same_rods`), and a machine
that is built on an exact machine in this way is exact (`transfer`).

How the second part works. It uses the three conditions of `LoopsKept.same_loops`. Over every
position the hidden parts must be connected and must have no loops. Over the two ends of a legal
move, and over the four corners of a legal square, they need a common setting. A hidden sheet
carries two pictures a and b and the gates of a circuit. The sheet says yes when a and b differ in
at most one place in each direction, and when a, b, their common part and their union are all legal.
It accepts a visible position that lies between the common part and the union. These are just the
corners of one legal square, or the ends of one legal move, or one position. So one sheet serves a
whole square. But there are many good sheets for one position, and they are far apart. Therefore the
machine has three sheets, each with a switch, and at least one switch is on. A sheet that is off may
be rewritten. Two sheets would connect everything, but they can leave loops. With three sheets, one
can always be on while the other two change, and every loop can be filled (`copies_flat`). This is
the same reason why a join of three nonempty spaces is connected and has no loops.

What was known. P. Gopalan, P. Kolaitis, E. Maneva and C. Papadimitriou, The connectivity of Boolean
satisfiability, https://arxiv.org/abs/cs/0609072, Section 3, say when rules with hidden variables
keep the connected parts and the neighbours of a set of positions. P. Schnider and S. Weber, A
topological version of Schaefer's dichotomy theorem, https://arxiv.org/abs/2307.03446, use the same
space of legal positions, legal squares and legal cubes. They prove that rules on at most three
pieces can take the shape of any closed and bounded semi-algebraic set up to homotopy (see Theorem
1.13). Of both papers only the statements were read. In these statements the visible moves are not
counted, and the number of parts is not bounded by the size of a circuit. That a join of spaces has
fewer holes than its parts is classical, see J. Milnor, Construction of universal bundles II (1956),
https://doi.org/10.2307/1970012. A targeted search found no published version of the theorems above.

What is not covered. The file builds no solid blocks and says nothing about guides, clearance or
friction. It speaks of loops and not of holes of higher dimension. The machines of the second part
come without a bound for the number of hidden moves. In the first part a play of k visible moves
needs at most (k + 3) d moves in all, where d is about 2 m q for m = 104 n + 12 g + 144 and q rods.
This is a product and not a linear bound. The two kinds of puzzles are not joined. A theorem for a
map of positions and moves together with any chosen list of independent squares is open here. The
numbers of parts are upper bounds and nobody has tried to make them least.
-/

namespace SmallLoops

open UniversalPuzzle NoIdleLoops

variable {D H I K M P Q S V : Type} {g : Nat}

/-! ### One notion of deformation

`NoIdleLoops` and `LoopsKept` describe walks and deformations in slightly different words. Both mean
the same. -/

theorem walk_iff {L : (I → Bool) → Prop} {s t : I → Bool} {l : List (I → Bool)} :
    LoopsKept.Walk L s l t ↔ Walk L s l t := by
  constructor
  · intro h
    induction h with
    | stop ok => exact .stay ok
    | move ok m _ ih => exact .step ok m ih
  · intro h
    induction h with
    | stay ok => exact .stop ok
    | step ok m _ ih => exact .move ok m ih

theorem flip_flip (s : I → Bool) (i : I) : LoopsKept.Flip i s (flip s i) := by
  refine ⟨?_, fun j h => put_other s _ h⟩
  show put s i (!s i) i ≠ s i
  rw [put_same]
  cases s i <;> simp

theorem deform_iff {L : (I → Bool) → Prop} {s : I → Bool} {l m : List (I → Bool)} :
    LoopsKept.Deform L s l m ↔ Deform L s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons ok m _ ih => exact .later ok m ih
    | back a ok m => exact .back a ok m
    | square a _ oy oz ou f g f' g' =>
      exact .square a oy ou oz ⟨_, f⟩ ⟨_, g⟩ ⟨_, f'⟩ ⟨_, g'⟩
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later ok m _ ih => exact .cons ok m ih
    | back a ok m => exact .back a ok m
    | square l la lb lt sa at' sb bt =>
      rcases square_kinds sa at' sb bt with e | e | ⟨i, j, ij, ea, eb, et, et'⟩
      · rw [e]; exact .refl _ _
      · subst e
        exact (LoopsKept.Deform.back l la sa).trans (LoopsKept.Deform.back l lb sb).symm
      · subst ea eb
        refine .square l ij la lt lb (flip_flip _ i) ?_ (flip_flip _ j) ?_
        · rw [et]; exact flip_flip _ j
        · rw [et']; exact flip_flip _ i

/-! ### Exact machines on top of exact machines -/

section Transfer

variable {L : (K → Bool) → Prop} {T : (M → Bool) → Prop} {e : K → M} {read : (K → Bool) → P}
variable {Z : Puzzle P} {d c : Nat}

/-- A walk of the new machine shows the same solution as the walk that it shows in the old one. -/
theorem solution_seen (read : (K → Bool) → P) (e : K → M) : ∀ (l : List (M → Bool)) (s : M → Bool),
    solution (fun s => read (LoopsKept.look e s)) s l =
      solution read (LoopsKept.look e s) (LoopsKept.seen e s l)
  | [], _ => rfl
  | t :: l, s => by
    have ih := solution_seen read e l t
    show shows read (LoopsKept.look e s) (LoopsKept.look e t) ++ solution _ t l = _
    rw [ih]
    by_cases h : LoopsKept.look e t = LoopsKept.look e s
    · rw [LoopsKept.seen_same h, shows_same (congrArg read h), h]
      rfl
    · rw [LoopsKept.seen_new h]
      rfl

/-- **Exact machines can be rebuilt.** Let a machine be exact for a puzzle. Take a second machine
that has the same solutions and the same loops as the first one. Then the second machine is exact
for the puzzle as well. -/
theorem transfer (A : LoopsKept.SameLoops e L T) (E : Exact L read Z d) {d' : Nat}
    (full : ∀ {s t w}, T s → T t → Solution Z (read (LoopsKept.look e s)) w
        (read (LoopsKept.look e t)) →
      ∃ l, Walk T s l t ∧ solution (fun s => read (LoopsKept.look e s)) s l = w ∧
        l.length ≤ (w.length + 3) * d') :
    Exact T (fun s => read (LoopsKept.look e s)) Z d' where
  shown p := by
    obtain ⟨x, hx, ex⟩ := E.shown p
    obtain ⟨s, hs, es⟩ := A.fill x hx
    exact ⟨s, hs, by rw [es]; exact ex⟩
  sound h := by
    rw [solution_seen]
    exact E.sound (walk_iff.1 (A.play (walk_iff.2 h)))
  full := full
  loops h k := by
    have h' := walk_iff.2 h
    have k' := walk_iff.2 k
    rw [solution_seen, solution_seen, ← deform_iff, A.loops h' k', deform_iff]
    exact E.loops (walk_iff.1 (A.play h')) (walk_iff.1 (A.play k'))

end Transfer

/-! ### Rods that ask for plates -/

/-- In each of its stops a rod asks for one plate to be in one place, or for nothing at all. -/
def Asks (o : Option (I × Bool)) (x : I → Bool) : Prop := ∀ l, o = some l → x l.1 = l.2

/-- No rod asks for both places of one plate. -/
def Fair (G : Q → Fin 3 → Option (I × Bool)) : Prop :=
  ∀ r k k' i, G r k = some (i, true) → G r k' ≠ some (i, false)

section Fair

variable {G : Q → Fin 3 → Option (I × Bool)} {x y z u : I → Bool}

theorem Fair.spare (F : Fair G) (r : Q) (i : I) : ∃ b, ∀ k, G r k ≠ some (i, b) := by
  by_cases h : ∃ k, G r k = some (i, true)
  · obtain ⟨k, h⟩ := h
    exact ⟨false, fun k' => F r k k' i h⟩
  · exact ⟨true, fun k h' => h ⟨k, h'⟩⟩

/-- Let the plates in `M` stand where the rod never asks for them. Then a stop that is free stays
free when these plates move. -/
theorem asks_still {o : Fin 3 → Option (I × Bool)} {p : I → Bool} (M : I → Prop)
    (still : ∀ i, M i → ∀ k, o k ≠ some (i, p i)) (ok : ∃ k, Asks (o k) p) :
    ∃ k, ∀ y, (∀ i, ¬ M i → y i = p i) → Asks (o k) y := by
  obtain ⟨k, h⟩ := ok
  refine ⟨k, fun y same l hl => ?_⟩
  have e := h l hl
  have no : ¬ M l.1 := fun m => still l.1 m k (by rw [e]; exact hl)
  rw [same _ no, e]

/-- Some stop of each rod is free before and after a legal move. -/
theorem asks_edge (F : Fair G) (m : LoopsKept.OneMove x y) (r : Q) (hx : ∃ k, Asks (G r k) x)
    (hy : ∃ k, Asks (G r k) y) : ∃ k, Asks (G r k) x ∧ Asks (G r k) y := by
  obtain ⟨v, n, o⟩ := m
  obtain ⟨b, hb⟩ := F.spare r v
  by_cases h : x v = b
  · obtain ⟨k, hk⟩ := asks_still (fun u => u = v) (fun u e k => by rw [e, h]; exact hb k) hx
    exact ⟨k, hk x fun _ _ => rfl, hk y fun u e => o u e⟩
  · have h' : y v = b := LoopsKept.bool_eq n fun e => h e.symm
    obtain ⟨k, hk⟩ := asks_still (fun u => u = v) (fun u e k => by rw [e, h']; exact hb k) hy
    exact ⟨k, hk x fun u e => (o u e).symm, hk y fun _ _ => rfl⟩

/-- Some stop of each rod is free at all four corners of a legal square. -/
theorem asks_square (F : Fair G) {i j : I} (n : i ≠ j) (r : Q) (hx : ∃ k, Asks (G r k) x)
    (hy : ∃ k, Asks (G r k) y) (hz : ∃ k, Asks (G r k) z) (hu : ∃ k, Asks (G r k) u)
    (f : LoopsKept.Flip i x y) (g : LoopsKept.Flip j y z) (f' : LoopsKept.Flip j x u) :
    ∃ k, Asks (G r k) x ∧ Asks (G r k) y ∧ Asks (G r k) z ∧ Asks (G r k) u := by
  obtain ⟨b, hb⟩ := F.spare r i
  obtain ⟨c, hc⟩ := F.spare r j
  have ji : j ≠ i := fun e => n e.symm
  -- at some corner both moving plates stand where the rod never asks for them
  have corner : ∃ p, (∃ k, Asks (G r k) p) ∧ p i = b ∧ p j = c ∧
      ∀ v, v ≠ i → v ≠ j → p v = x v := by
    by_cases h1 : x i = b
    · by_cases h2 : x j = c
      · exact ⟨x, hx, h1, h2, fun _ _ _ => rfl⟩
      · exact ⟨u, hu, (f'.2 i n).trans h1, LoopsKept.bool_eq f'.1 fun e => h2 e.symm,
          fun v _ hj => f'.2 v hj⟩
    · have yi : y i = b := LoopsKept.bool_eq f.1 fun e => h1 e.symm
      by_cases h2 : x j = c
      · exact ⟨y, hy, yi, (f.2 j ji).trans h2, fun v hi _ => f.2 v hi⟩
      · exact ⟨z, hz, (g.2 i n).trans yi,
          LoopsKept.bool_eq g.1 fun e => h2 ((f.2 j ji).symm.trans e.symm),
          fun v hi hj => (g.2 v hj).trans (f.2 v hi)⟩
  obtain ⟨p, hp, ei, ej, q⟩ := corner
  obtain ⟨k, hk⟩ := asks_still (fun v => v = i ∨ v = j) (by
    intro v h k
    rcases h with e | e
    · rw [e, ei]; exact hb k
    · rw [e, ej]; exact hc k) hp
  refine ⟨k, hk x fun v h => ?_, hk y fun v h => ?_, hk z fun v h => ?_, hk u fun v h => ?_⟩
  all_goals
    have hi : v ≠ i := fun e => h (.inl e)
    have hj : v ≠ j := fun e => h (.inr e)
  · exact (q v hi hj).symm
  · exact (f.2 v hi).trans (q v hi hj).symm
  · exact ((g.2 v hj).trans (f.2 v hi)).trans (q v hi hj).symm
  · exact (f'.2 v hj).trans (q v hi hj).symm

end Fair

/-! ### How far the rods have to move -/

/-- The sum of the numbers `f a` for the members `a` of a list. -/
def add (f : Q → Nat) : List Q → Nat
  | [] => 0
  | a :: l => f a + add f l

theorem add_le {f f' : Q → Nat} (h : ∀ a, f a ≤ f' a) : ∀ l, add f l ≤ add f' l
  | [] => Nat.le_refl _
  | a :: l => Nat.add_le_add (h a) (add_le h l)

theorem add_plus (f f' : Q → Nat) : ∀ l, add (fun a => f a + f' a) l = add f l + add f' l
  | [] => rfl
  | a :: l => by
    have ih := add_plus f f' l
    show f a + f' a + add _ l = f a + add f l + (f' a + add f' l)
    rw [ih]
    omega

theorem add_const (n : Nat) : ∀ l : List Q, add (fun _ => n) l = n * l.length
  | [] => rfl
  | _ :: l => by
    show n + add _ l = n * (l.length + 1)
    rw [add_const n l, Nat.mul_succ, Nat.add_comm]

open Classical in
/-- Whether the rod `r` stands differently in the two settings. -/
noncomputable def apart (h g : Q × Bool → Bool) (r : Q) : Nat :=
  if h (r, false) = g (r, false) ∧ h (r, true) = g (r, true) then 0 else 1

section Turning

variable {T : Q → Fin 3 → Prop} {h g : Q × Bool → Bool}

/-- A rod goes from one free stop to another one in at most two slides. -/
theorem turn_one (ok : LoopsKept.Aim T h) (hg : LoopsKept.Aim T g) (r : Q) :
    ∃ a h', LoopsKept.Walk (LoopsKept.Aim T) h a h' ∧ (∀ c, h' (r, c) = g (r, c)) ∧
      (∀ s c, s ≠ r → h' (s, c) = h (s, c)) ∧ a.length ≤ 2 * apart h g r := by
  have ne : ∀ {s : Q} {c b : Bool}, s ≠ r → (s, c) ≠ (r, b) := fun n e => n (congrArg Prod.fst e)
  have step : ∀ (h : Q × Bool → Bool) (c : Bool), LoopsKept.Aim T h → h (r, c) ≠ g (r, c) →
      LoopsKept.Aim T (LoopsKept.put h (r, c) (g (r, c))) →
      LoopsKept.Walk (LoopsKept.Aim T) h [LoopsKept.put h (r, c) (g (r, c))]
        (LoopsKept.put h (r, c) (g (r, c))) := fun h c a n b =>
    .move a ⟨_, LoopsKept.put_flip fun e => n e.symm⟩ (.stop b)
  have tg := hg r
  have th := ok r
  by_cases p : h (r, false) = g (r, false)
  · by_cases q : h (r, true) = g (r, true)
    · exact ⟨[], h, .stop ok, fun c => by cases c <;> assumption, fun _ _ _ => rfl, Nat.zero_le _⟩
    · have e : apart h g r = 1 := if_neg fun e => q e.2
      refine ⟨_, _, step h true ok q (LoopsKept.aim_put ok r _ _ ?_), ?_, ?_,
        by rw [e]; exact Nat.le_succ 1⟩
      · rw [LoopsKept.put_same, LoopsKept.put_other h _ (by simp), p]; exact tg
      · intro c
        cases c with
        | false => rw [LoopsKept.put_other h _ (by simp)]; exact p
        | true => exact LoopsKept.put_same _ _ _
      · exact fun s c n => LoopsKept.put_other h _ (ne n)
  · have e : apart h g r = 1 := if_neg fun e => p e.1
    by_cases q : h (r, true) = g (r, true)
    · refine ⟨_, _, step h false ok p (LoopsKept.aim_put ok r _ _ ?_), ?_, ?_,
        by rw [e]; exact Nat.le_succ 1⟩
      · rw [LoopsKept.put_same, LoopsKept.put_other h _ (by simp), q]; exact tg
      · intro c
        cases c with
        | false => exact LoopsKept.put_same _ _ _
        | true => rw [LoopsKept.put_other h _ (by simp)]; exact q
      · exact fun s c n => LoopsKept.put_other h _ (ne n)
    · -- Both directions differ. One of the two stops is the third one, which has two places.
      have go : ∀ c d : Bool, c ≠ d →
          LoopsKept.Aim T (LoopsKept.put h (r, c) (g (r, c))) →
          ∃ a h', LoopsKept.Walk (LoopsKept.Aim T) h a h' ∧ (∀ c, h' (r, c) = g (r, c)) ∧
            (∀ s c, s ≠ r → h' (s, c) = h (s, c)) ∧ a.length ≤ 2 * apart h g r := by
        intro c d cd mid
        have dc : (r, d) ≠ (r, c) := fun e => cd (congrArg Prod.snd e).symm
        have hc : h (r, c) ≠ g (r, c) := by cases c <;> assumption
        have hd : h (r, d) ≠ g (r, d) := by cases d <;> assumption
        have here : LoopsKept.put h (r, c) (g (r, c)) (r, d) ≠ g (r, d) := by
          rw [LoopsKept.put_other h _ dc]; exact hd
        have all : ∀ b, LoopsKept.put (LoopsKept.put h (r, c) (g (r, c))) (r, d) (g (r, d)) (r, b) =
            g (r, b) := by
          intro b
          by_cases bd : b = d
          · rw [bd, LoopsKept.put_same]
          · have bc : b = c := by
              revert bd cd
              cases b <;> cases c <;> cases d <;> simp
            rw [bc, LoopsKept.put_other _ _ dc.symm, LoopsKept.put_same]
        have last : LoopsKept.Aim T
            (LoopsKept.put (LoopsKept.put h (r, c) (g (r, c))) (r, d) (g (r, d))) := by
          refine LoopsKept.aim_put mid r _ _ ?_
          rw [all, all]
          exact tg
        refine ⟨_, _, (step h c ok hc mid).append (step _ d mid here last), all, ?_,
          by rw [e]; exact Nat.le_refl _⟩
        intro s b n
        rw [LoopsKept.put_other _ _ (ne n), LoopsKept.put_other _ _ (ne n)]
      cases z : h (r, true) with
      | true =>
        refine go false true (by simp) (LoopsKept.aim_put ok r _ _ ?_)
        rw [LoopsKept.put_same, LoopsKept.put_other h _ (by simp), z]
        rw [z] at th
        exact th
      | false =>
        have z' : g (r, true) = true := by
          rw [z] at q
          revert q
          cases g (r, true) <;> simp
        refine go true false (by simp) (LoopsKept.aim_put ok r _ _ ?_)
        rw [LoopsKept.put_same, z']
        rw [z'] at tg
        exact tg

theorem apart_same {h g : Q × Bool → Bool} {r : Q} (e : ∀ c, h (r, c) = g (r, c)) :
    apart h g r = 0 := if_pos ⟨e _, e _⟩

/-- Rods go from one setting to another one in at most two slides for each rod that stands
differently. -/
theorem turn_all (hg : LoopsKept.Aim T g) : ∀ (l : List Q) (h : Q × Bool → Bool),
    LoopsKept.Aim T h → (∀ r, r ∉ l → ∀ c, h (r, c) = g (r, c)) →
    ∃ a, LoopsKept.Walk (LoopsKept.Aim T) h a g ∧ a.length ≤ 2 * add (apart h g) l
  | [], h, ok, same => by
    have e : h = g := funext fun ⟨r, c⟩ => same r (List.not_mem_nil _) c
    exact ⟨[], e ▸ .stop ok, Nat.zero_le _⟩
  | r :: l, h, ok, same => by
    obtain ⟨a, h', w, e1, e2, n⟩ := turn_one ok hg r
    obtain ⟨b, w', n'⟩ := turn_all hg l h' w.last fun s hs c => by
      by_cases sr : s = r
      · rw [sr]; exact e1 c
      · rw [e2 s c sr]
        exact same s (fun m => (List.mem_cons.1 m).elim sr hs) c
    refine ⟨a ++ b, w.append w', ?_⟩
    have less : add (apart h' g) l ≤ add (apart h g) l := by
      refine add_le (fun s => ?_) l
      by_cases sr : s = r
      · rw [sr, apart_same e1]; exact Nat.zero_le _
      · unfold apart
        rw [e2 s _ sr, e2 s _ sr]
        exact Nat.le_refl _
    rw [List.length_append]
    show _ ≤ 2 * (apart h g r + add (apart h g) l)
    omega

end Turning

/-! ### Machines of plates and rods -/

/-- **Plates and rods.** The places of the plates are `x`. A rod `r` slides in two directions and
has two places in each of them, `h (r, false)` and `h (r, true)`. So it has four places. The table
`fits` says for one plate and one rod in which places they do not run into each other. A state is
legal when every plate fits every rod. Nothing is asked of two plates or of two rods. -/
def Clear (fits : I → Q → Bool → Bool → Bool → Prop) (x : I → Bool) (h : Q × Bool → Bool) : Prop :=
  ∀ plate rod, fits plate rod (x plate) (h (rod, false)) (h (rod, true))

/-- Every rod touches at most three plates. -/
def Slim (fits : I → Q → Bool → Bool → Bool → Prop) : Prop :=
  ∀ rod, ∃ near : List I, near.length ≤ 3 ∧ ∀ plate, plate ∉ near → ∀ b p q, fits plate rod b p q

/-- The table of rods that ask for plates. -/
def asking (G : Q → Fin 3 → Option (I × Bool)) (plate : I) (rod : Q) (b p q : Bool) : Prop :=
  ∀ l, G rod (LoopsKept.pick p q) = some l → l.1 = plate → b = l.2

theorem asking_slim (G : Q → Fin 3 → Option (I × Bool)) : Slim (asking G) := by
  intro r
  refine ⟨([0, 1, 2] : List (Fin 3)).filterMap fun k => (G r k).map Prod.fst,
    List.length_filterMap_le _ _, fun plate no b p q l hl e => (no ?_).elim⟩
  have all : ∀ k : Fin 3, k ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  exact List.mem_filterMap.2 ⟨_, all _, by rw [hl]; exact congrArg some e⟩

theorem clear_iff {G : Q → Fin 3 → Option (I × Bool)} {x : I → Bool} {h : Q × Bool → Bool} :
    Clear (asking G) x h ↔ LoopsKept.Aim (fun r k => Asks (G r k) x) h :=
  ⟨fun c r l hl => c l.1 r l hl rfl, fun c plate r l hl e => by rw [← e]; exact c r l hl⟩

section Lift

variable {G : Q → Fin 3 → Option (I × Bool)} {full : (K → Bool) → I → Bool} {place : K → I}

open Classical in
/-- Whether a move of the plates concerns the rod `r`. -/
noncomputable def stir (G : Q → Fin 3 → Option (I × Bool)) (x y : I → Bool) (r : Q) : Nat :=
  if ∃ k l, G r k = some l ∧ y l.1 ≠ x l.1 then 1 else 0

/-- How many moves of a walk concern the rod `r`. -/
noncomputable def stirs (G : Q → Fin 3 → Option (I × Bool)) (full : (K → Bool) → I → Bool)
    (r : Q) : (K → Bool) → List (K → Bool) → Nat
  | _, [] => 0
  | x, y :: w => stir G (full x) (full y) r + stirs G full r y w

theorem stir_le (x y : I → Bool) (r : Q) : stir G x y r ≤ 1 := by
  unfold stir
  split <;> omega

theorem stirs_le (r : Q) : ∀ (w : List (K → Bool)) (x : K → Bool),
    stirs G full r x w ≤ w.length
  | [], _ => Nat.le_refl _
  | y :: w, x => by
    have h1 := stir_le (G := G) (full x) (full y) r
    have h2 := stirs_le r w y
    show stir G (full x) (full y) r + stirs G full r y w ≤ w.length + 1
    omega

/-- A free place of the rod for every free stop. -/
theorem stop_place (k : Fin 3) : ∃ w : Bool × Bool, LoopsKept.pick w.1 w.2 = k := by
  match k with
  | 0 => exact ⟨(false, false), rfl⟩
  | 1 => exact ⟨(true, false), rfl⟩
  | 2 => exact ⟨(false, true), rfl⟩

/-- Before a legal move only the rods that it concerns have to make room. -/
theorem make_room (F : Fair G) {x y : I → Bool} (m : LoopsKept.OneMove x y)
    (hy : ∀ r, ∃ k, Asks (G r k) y) {h : Q × Bool → Bool} (ok : Clear (asking G) x h) :
    ∃ g, Clear (asking G) x g ∧ Clear (asking G) y g ∧ ∀ r, apart h g r ≤ stir G x y r := by
  have ok := clear_iff.1 ok
  have spot : ∀ r, ∃ w : Bool × Bool, Asks (G r (LoopsKept.pick w.1 w.2)) x ∧
      Asks (G r (LoopsKept.pick w.1 w.2)) y ∧
      (stir G x y r = 0 → h (r, false) = w.1 ∧ h (r, true) = w.2) := by
    intro r
    by_cases c : ∃ k l, G r k = some l ∧ y l.1 ≠ x l.1
    · obtain ⟨k, kx, ky⟩ := asks_edge F m r ⟨_, ok r⟩ (hy r)
      obtain ⟨w, e⟩ := stop_place k
      refine ⟨w, by rw [e]; exact kx, by rw [e]; exact ky, fun z => ?_⟩
      rw [stir, if_pos c] at z
      exact absurd z (by simp)
    · refine ⟨(h (r, false), h (r, true)), ok r, fun l hl => ?_, fun _ => ⟨rfl, rfl⟩⟩
      have e : y l.1 = x l.1 := Classical.byContradiction fun n => c ⟨_, l, hl, n⟩
      rw [e]
      exact ok r l hl
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice spot
  refine ⟨fun | (r, false) => (w r).1 | (r, true) => (w r).2, clear_iff.2 fun r => (hw r).1,
    clear_iff.2 fun r => (hw r).2.1, fun r => ?_⟩
  by_cases z : stir G x y r = 0
  · have e := (hw r).2.2 z
    have : apart h (fun | (r, false) => (w r).1 | (r, true) => (w r).2) r = 0 := if_pos e
    rw [this]
    exact Nat.zero_le _
  · refine Nat.le_trans ?_ (Nat.pos_of_ne_zero z)
    unfold apart
    split <;> omega

/-- **The rods follow every walk of the plates.** The number of slides is at most the number of
moves of the plates, two slides for each time that a rod has to make room, and two slides for each
rod at the end. -/
theorem lift_rods [Listed Q] (F : Fair G)
    (one : ∀ {x y}, LoopsKept.OneMove x y → LoopsKept.OneMove (full x) (full y))
    {R : (K → Bool) → Prop} (legal : ∀ x, R x → ∀ r, ∃ k, Asks (G r k) (full x))
    {x y : K → Bool} {w : List (K → Bool)} (k : LoopsKept.Walk R x w y) :
    ∀ {h g}, Clear (asking G) (full x) h → Clear (asking G) (full y) g →
      ∃ a, LoopsKept.Walk (LoopsKept.Full fun x => Clear (asking G) (full x))
          (LoopsKept.join x h) a (LoopsKept.join y g) ∧
        LoopsKept.seen .inl (LoopsKept.join x h) a = w ∧
        a.length ≤ w.length + 2 * add (fun r => stirs G full r x w) Listed.all + 2 * size Q := by
  have rest : ∀ {x : K → Bool} {h g : Q × Bool → Bool}, Clear (asking G) (full x) h →
      Clear (asking G) (full x) g → ∃ a, LoopsKept.Walk (Clear (asking G) (full x)) h a g ∧
        a.length ≤ 2 * add (apart h g) Listed.all := by
    intro x h g ch cg
    obtain ⟨a, wa, n⟩ := turn_all (clear_iff.1 cg) Listed.all h (clear_iff.1 ch)
      fun r no => absurd (Listed.complete r) no
    exact ⟨a, wa.mono fun _ => clear_iff.2, n⟩
  induction k with
  | @stop x _ =>
    intro h g ch cg
    obtain ⟨a, wa, n⟩ := rest ch cg
    have s := LoopsKept.seen_inside (L := fun x => Clear (asking G) (full x)) wa []
    rw [List.append_nil] at s
    refine ⟨_, wa.inside (L := fun x => Clear (asking G) (full x)), s, ?_⟩
    have le : add (apart h g) Listed.all ≤ add (fun _ : Q => 1) Listed.all := by
      refine add_le (fun r => ?_) _
      unfold apart
      split <;> omega
    rw [add_const] at le
    rw [List.length_map]
    show _ ≤ 0 + _ + 2 * (Listed.all : List Q).length
    omega
  | @move x y z w _ m k ih =>
    intro h g ch cg
    obtain ⟨f, fx, fy, near⟩ := make_room F (one m) (legal _ k.first) ch
    obtain ⟨a, wa, n⟩ := rest ch fx
    obtain ⟨b, wb, sb, n'⟩ := ih fy cg
    refine ⟨a.map (LoopsKept.join x) ++ LoopsKept.join y f :: b,
      (wa.inside (L := fun x => Clear (asking G) (full x))).append
        (.move fx (m.visible f) wb), ?_, ?_⟩
    · refine (LoopsKept.seen_inside (L := fun x => Clear (asking G) (full x)) wa _).trans ?_
      rw [LoopsKept.seen_new (e := Sum.inl) (s := LoopsKept.join x f) (t := LoopsKept.join y f)
        m.ne, sb]
      rfl
    · have le := add_le near Listed.all
      have split := add_plus (fun r => stir G (full x) (full y) r)
        (fun r => stirs G full r y w) Listed.all
      rw [List.length_append, List.length_map, List.length_cons, List.length_cons]
      show _ ≤ w.length + 1 + 2 * add (fun r => stir G (full x) (full y) r +
        stirs G full r y w) Listed.all + _
      rw [split]
      have n'' : a.length ≤ 2 * add (fun r => stir G (full x) (full y) r) Listed.all :=
        Nat.le_trans n (Nat.mul_le_mul_left 2 le)
      omega

end Lift

/-- The places of the plates in a state of the machine. -/
def plates (s : K ⊕ Q × Bool → Bool) : K → Bool := fun k => s (.inl k)

/-- The places of the rods in a state of the machine. -/
def rods (s : K ⊕ Q × Bool → Bool) : Q × Bool → Bool := fun r => s (.inr r)

/-- The machine with the table `fits`. All plates and all rods move. -/
def Machine (fits : K → Q → Bool → Bool → Bool → Prop) (s : K ⊕ Q × Bool → Bool) : Prop :=
  Clear fits (plates s) (rods s)

/-- The box with the table `fits` and with switches. The switches are plates as well. They are set
to `σ` and do not move during play. -/
def Box (fits : S ⊕ K → Q → Bool → Bool → Bool → Prop) (σ : S → Bool) (s : K ⊕ Q × Bool → Bool) :
    Prop :=
  Clear fits (join σ (plates s)) (rods s)

section Rods

variable {G : Q → Fin 3 → Option (I × Bool)} {full : (K → Bool) → I → Bool} {place : K → I}

/-- **Rods keep the solutions and the loops.** The plates `K` move. The function `full` tells where
all plates are, also those that are held. -/
theorem same_rods [Listed Q] (F : Fair G)
    (one : ∀ {i x y}, LoopsKept.Flip i x y → LoopsKept.Flip (place i) (full x) (full y))
    (inj : ∀ i j, place i = place j → i = j) :
    LoopsKept.SameLoops Sum.inl (fun x => ∀ r, ∃ k, Asks (G r k) (full x))
      (LoopsKept.Full fun x => Clear (asking G) (full x)) := by
  letI : LoopsKept.Listed Q := ⟨Listed.all, Listed.complete⟩
  have e : (fun x => Clear (asking G) (full x)) =
      fun x => LoopsKept.Aim (fun r k => Asks (G r k) (full x)) :=
    funext fun x => funext fun h => propext clear_iff
  have R := LoopsKept.rod_pointer (Q := Q)
  rw [e]
  refine LoopsKept.same_loops ⟨fun _ h => R.fit _ h, fun _ => R.fill _, fun _ => R.joined _,
    fun _ _ _ _ _ k l => LoopsKept.no_loops (R.major _) k l, ?_, ?_, ?_⟩
  · intro x y hx hy ⟨i, m⟩
    obtain ⟨h, k⟩ := R.fill _ fun r => asks_edge F ⟨_, one m⟩ r (hx r) (hy r)
    exact ⟨h, (R.both _ _ h).1 k⟩
  · intro x y h g _ a b
    obtain ⟨c, w⟩ := R.joined _ h g ((R.both _ _ h).2 a) ((R.both _ _ g).2 b)
    exact ⟨c, w.mono fun k => (R.both _ _ k).1⟩
  · intro x y z u i j n hx hy hz hu f g f' _
    obtain ⟨h, k⟩ := R.fill _ fun r => asks_square F (fun e => n (inj _ _ e)) r (hx r) (hy r)
      (hz r) (hu r) (one f) (one g) (one f')
    have k1 := (R.both _ _ h).1 k
    have k2 := (R.both _ _ h).1 k1.2
    exact ⟨h, k1.1, k2.1, (R.both _ _ h).1 k2.2⟩

/-- **Rods make an exact machine from an exact machine.** Let every rule name at most three pieces.
Let every solution be played such that no rule is concerned by more than `(k + 3) c` moves, where
`k` is the number of moves of the solution. Then the machine with one rod for each rule is exact. -/
theorem rods_exact [Listed Q] (F : Fair G)
    (one : ∀ {i x y}, LoopsKept.Flip i x y → LoopsKept.Flip (place i) (full x) (full y))
    (inj : ∀ i j, place i = place j → i = j) {read : (K → Bool) → P} {Z : Puzzle P} {d c : Nat}
    (E : Exact (fun x => ∀ r, ∃ k, Asks (G r k) (full x)) read Z d)
    (even : ∀ {s t w}, (∀ r, ∃ k, Asks (G r k) (full s)) → (∀ r, ∃ k, Asks (G r k) (full t)) →
      Solution Z (read s) w (read t) → ∃ l, Walk (fun x => ∀ r, ∃ k, Asks (G r k) (full x)) s l t ∧
        solution read s l = w ∧ l.length ≤ (w.length + 3) * d ∧
        ∀ r, stirs G full r s l ≤ (w.length + 3) * c) :
    Exact (fun s : K ⊕ Q × Bool → Bool => Clear (asking G) (full (plates s)) (rods s))
      (fun s => read (plates s)) Z (d + (2 * c + 1) * size Q) := by
  have A := same_rods F one inj
  refine transfer A E ?_
  intro s t w hs ht sol
  obtain ⟨l, walk, shows, short, few⟩ := even (A.fit s hs) (A.fit t ht) sol
  obtain ⟨a, wa, sa, n⟩ := lift_rods (full := full) F (fun ⟨_, m⟩ => ⟨_, one m⟩)
    (R := fun x => ∀ r, ∃ k, Asks (G r k) (full x)) (fun _ h => h) (walk_iff.2 walk)
    (h := LoopsKept.look Sum.inr s) (g := LoopsKept.look Sum.inr t) hs ht
  rw [LoopsKept.join_look, LoopsKept.join_look] at wa
  rw [LoopsKept.join_look] at sa
  refine ⟨a, walk_iff.1 wa, by rw [solution_seen, sa]; exact shows, Nat.le_trans n ?_⟩
  have le := add_le few Listed.all
  rw [add_const] at le
  have le' : 2 * add (fun r => stirs G full r (LoopsKept.look Sum.inl s) l) Listed.all ≤
      (w.length + 3) * (2 * c * size Q) := by
    have h := Nat.mul_le_mul_left 2 le
    have e : 2 * ((w.length + 3) * c * (Listed.all : List Q).length) =
        (w.length + 3) * (2 * c * size Q) := by
      show 2 * ((w.length + 3) * c * size Q) = _
      rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_assoc 2 c]
    rw [e] at h
    exact h
  have last : 2 * size Q ≤ (w.length + 3) * size Q := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add, Nat.add_mul (2 * c), Nat.mul_add, Nat.one_mul]
  omega

end Rods

/-! ### Every list of short rules is a set of rods -/

/-- A rule that names one piece in both places always holds. -/
def Void (c : Rule I) : Prop := ∃ i, (i, true) ∈ c ∧ (i, false) ∈ c

open Classical in
/-- What the rod of the rule `c` asks for in its stop `k`. It asks for the choice number `k` of the
rule, or for the first choice again when there are fewer choices. The rod of a rule that always
holds asks for nothing. -/
noncomputable def stop (c : Rule I) (k : Fin 3) : Option (I × Bool) :=
  if Void c then none else
    match c.get? k.val with
    | some l => some l
    | none => c.head?

theorem stop_mem {c : Rule I} {k : Fin 3} {l : I × Bool} (h : stop c k = some l) :
    ¬ Void c ∧ l ∈ c := by
  unfold stop at h
  by_cases e : Void c
  · rw [if_pos e] at h
    exact Option.noConfusion h
  · rw [if_neg e] at h
    refine ⟨e, ?_⟩
    cases g : c.get? k.val with
    | some m =>
      rw [g] at h
      cases h
      exact List.get?_mem g
    | none =>
      rw [g] at h
      cases c with
      | nil => exact Option.noConfusion h
      | cons m c =>
        cases h
        exact List.mem_cons_self _ _

/-- The rule holds exactly when some stop of its rod is free. -/
theorem stop_holds {c : Rule I} (short : c.length ≤ 3) (ne : c ≠ []) (x : I → Bool) :
    Holds c x ↔ ∃ k, Asks (stop c k) x := by
  constructor
  · intro ⟨l, hl, e⟩
    by_cases i : Void c
    · exact ⟨0, fun m hm => absurd i (stop_mem hm).1⟩
    · obtain ⟨n, hn⟩ := List.mem_iff_get?.1 hl
      have lt : n < c.length := (List.get?_eq_some.1 hn).1
      refine ⟨⟨n, by omega⟩, fun m hm => ?_⟩
      unfold stop at hm
      rw [if_neg i, hn] at hm
      cases hm
      exact e
  · intro ⟨k, h⟩
    by_cases i : Void c
    · obtain ⟨j, t, f⟩ := i
      cases v : x j with
      | true => exact ⟨_, t, v⟩
      | false => exact ⟨_, f, v⟩
    · cases e : stop c k with
      | some l => exact ⟨l, (stop_mem e).2, h l e⟩
      | none =>
        unfold stop at e
        rw [if_neg i] at e
        cases g : c.get? k.val with
        | some m => rw [g] at e; exact Option.noConfusion e
        | none =>
          rw [g] at e
          cases c with
          | nil => exact absurd rfl ne
          | cons m c => exact Option.noConfusion e

instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

/-- The rods of a list of rules. -/
noncomputable def rodsOf (F : List (Rule I)) (r : Fin F.length) : Fin 3 → Option (I × Bool) :=
  stop (F.get r)

theorem rodsOf_fair (F : List (Rule I)) : Fair (rodsOf F) := by
  intro r k k' i h h'
  have a := stop_mem h
  have b := stop_mem h'
  exact a.1 ⟨i, a.2, b.2⟩

theorem rodsOf_meets {F : List (Rule I)} (short : Short F) (ne : ∀ c, c ∈ F → c ≠ [])
    (x : I → Bool) : Meets F x ↔ ∀ r, ∃ k, Asks (rodsOf F r k) x := by
  constructor
  · intro all r
    have m := List.get_mem F r.1 r.2
    exact (stop_holds (short _ m) (ne _ m) x).1 (all _ m)
  · intro all c hc
    obtain ⟨r, e⟩ := List.mem_iff_get.1 hc
    have h := all r
    unfold rodsOf at h
    rw [e] at h
    exact (stop_holds (short c hc) (ne c hc) x).2 h

/-! ### From rules to rods -/

/-- A rule without choices never holds, so a machine with such a rule shows nothing. -/
theorem no_empty_rule {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat}
    (E : Exact L read Z d) : ∃ s, L s := by
  obtain ⟨s, h, _⟩ := E.shown (read fun _ => false)
  exact ⟨s, h⟩

theorem not_nil {F : List (Rule I)} {x : I → Bool} (h : Meets F x) : ∀ c, c ∈ F → c ≠ [] := by
  intro c hc e
  obtain ⟨l, hl, _⟩ := h c hc
  rw [e] at hl
  exact absurd hl (List.not_mem_nil _)

/-- **Every exact machine with short rules is an exact machine of plates and rods.** The box has
the plates of the machine and one rod for each rule. It depends on the rules alone. For every
setting of the switches that makes the rules exact for a puzzle, the box is exact for this puzzle,
and the plates are read as before. -/
theorem rods_for_rules (F : List (Rule (S ⊕ K))) (short : Short F) :
    ∃ fits : S ⊕ K → Fin F.length → Bool → Bool → Bool → Prop, Slim fits ∧
      ∀ (P : Type) (read : (K → Bool) → P) (Z : Puzzle P) (d : Nat) (σ : S → Bool),
        Exact (Setting F σ) read Z d →
        Exact (Box fits σ) (fun s => read (plates s)) Z (d + (2 * d + 1) * F.length) := by
  refine ⟨asking (rodsOf F), asking_slim _, fun P read Z d σ E => ?_⟩
  obtain ⟨s, hs⟩ := no_empty_rule E
  have e : Setting F σ = fun x => ∀ r, ∃ k, Asks (rodsOf F r k) (join σ x) :=
    funext fun x => propext (rodsOf_meets short (not_nil hs) _)
  rw [e] at E
  have h := rods_exact (full := join σ) (place := Sum.inr) (c := d) (rodsOf_fair F)
    (fun {i x y} f => ⟨f.1, fun j n => by
      cases j with
      | inl _ => rfl
      | inr j => exact f.2 j fun e => n (congrArg _ e)⟩)
    (fun _ _ => Sum.inr.inj) E
    (fun hs ht sol => by
      obtain ⟨l, w, a, b⟩ := E.full hs ht sol
      exact ⟨l, w, a, b, fun r => Nat.le_trans (stirs_le r l _) b⟩)
  rw [size_fin] at h
  exact h

/-- The same without switches. -/
theorem rods_for_plain_rules (F : List (Rule K)) (short : Short F) :
    ∃ fits : K → Fin F.length → Bool → Bool → Bool → Prop, Slim fits ∧
      ∀ (P : Type) (read : (K → Bool) → P) (Z : Puzzle P) (d : Nat), Exact (Meets F) read Z d →
        Exact (Machine fits) (fun s => read (plates s)) Z (d + (2 * d + 1) * F.length) := by
  refine ⟨asking (rodsOf F), asking_slim _, fun P read Z d E => ?_⟩
  obtain ⟨s, hs⟩ := no_empty_rule E
  have e : Meets F = fun x => ∀ r, ∃ k, Asks (rodsOf F r k) x :=
    funext fun x => propext (rodsOf_meets short (not_nil hs) _)
  rw [e] at E
  have h := rods_exact (full := fun x => x) (place := fun i => i) (c := d) (rodsOf_fair F)
    (fun f => f) (fun _ _ e => e) E
    (fun hs ht sol => by
      obtain ⟨l, w, a, b⟩ := E.full hs ht sol
      exact ⟨l, w, a, b, fun r => Nat.le_trans (stirs_le r l _) b⟩)
  rw [size_fin] at h
  exact h

/-- **Rods in place of short rules.** Take any rules that name at least one and at most three pieces
each. The machine with one rod for each rule has the same solutions and the same loops as the
machine that follows the rules. -/
theorem short_rules_keep_loops (F : List (Rule K)) (short : Short F) (ne : ∀ c, c ∈ F → c ≠ []) :
    ∃ fits : K → Fin F.length → Bool → Bool → Bool → Prop, Slim fits ∧
      LoopsKept.SameLoops Sum.inl (Meets F) (Machine fits) := by
  refine ⟨asking (rodsOf F), asking_slim _, ?_⟩
  have e : Meets F = fun x => ∀ r, ∃ k, Asks (rodsOf F r k) x :=
    funext fun x => propext (rodsOf_meets short ne x)
  rw [e]
  exact same_rods (full := fun x => x) (place := fun i => i) (rodsOf_fair F) (fun f => f)
    fun _ _ e => e

/-! ### The first part: maps of positions and moves -/

/-- **A small machine of plates and rods with exactly the solutions and the loops of the puzzle.**
The positions of a puzzle are shown by pictures of `size V` bits. Some pictures may show no
position. A circuit of `g` NAND gates tells of any two pictures whether the first shows a position,
whether the second does, and whether the two positions are joined by a move. The puzzle is
reversible. Then a machine of `28 size V + 3 g + 37` plates and `66 size V + 7 g + 80` rods has
exactly the solutions and exactly the loops of the puzzle. -/
theorem small_rods [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (start : P)
    (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : Gates (Input V Empty) g) (a b c : Input V Empty ⊕ Fin g)
    (ha : ∀ x y, Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q → (Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K Q : Type) (_ : Listed K) (_ : Listed Q) (fits : K → Q → Bool → Bool → Bool → Prop)
      (read : (K → Bool) → P), Slim fits ∧
      size K = 28 * size V + 3 * g + 37 ∧ size Q = 66 * size V + 7 * g + 80 ∧
      Exact (Machine fits) (fun s => read (plates s)) Z ((104 * size V + 12 * g + 144) +
        (2 * (104 * size V + 12 * g + 144) + 1) * (66 * size V + 7 * g + 80)) := by
  obtain ⟨K, lk, F, read, short, len, count, E⟩ := small_exact undo start main inj C a b c ha hb hc
  obtain ⟨fits, slim, all⟩ := rods_for_plain_rules F short
  have same : ∀ m : Nat, m + (2 * m + 1) * F.length =
      m + (2 * m + 1) * (66 * size V + 7 * g + 80) := fun m => by rw [len]
  exact ⟨K, Fin F.length, lk, inferInstance, fits, read, slim, count, by rw [size_fin, len],
    same _ ▸ all P read Z _ E⟩

/-- **A small machine of plates and rods for puzzles on pictures.** Every picture of `size V` bits
shows a position of its own. A circuit of `g` gates tells of any two different pictures whether they
are joined by a move. The puzzle is reversible. Then `19 size V + 3 g + 19` plates and
`45 size V + 7 g + 38` rods are enough. -/
theorem small_rods_pictures [Listed V] {Z : Puzzle P} (undo : Z.Undoable)
    {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p) (inj : ∀ x y, pos x = pos y → x = y)
    (C : Gates (Input V Empty) g) (out : Input V Empty ⊕ Fin g)
    (right : Right C out (fun e => e.elim) pos Z) :
    ∃ (K Q : Type) (_ : Listed K) (_ : Listed Q) (fits : K → Q → Bool → Bool → Bool → Prop)
      (read : (K → Bool) → P), Slim fits ∧
      size K = 19 * size V + 3 * g + 19 ∧ size Q = 45 * size V + 7 * g + 38 ∧
      Exact (Machine fits) (fun s => read (plates s)) Z ((68 * size V + 12 * g + 72) +
        (2 * (68 * size V + 12 * g + 72) + 1) * (45 * size V + 7 * g + 38)) := by
  obtain ⟨K, lk, F, read, short, len, count, E⟩ := small_exact_pictures undo onto inj C out right
  obtain ⟨fits, slim, all⟩ := rods_for_plain_rules F short
  have same : ∀ m : Nat, m + (2 * m + 1) * F.length =
      m + (2 * m + 1) * (45 * size V + 7 * g + 38) := fun m => by rw [len]
  exact ⟨K, Fin F.length, lk, inferInstance, fits, read, slim, count, by rw [size_fin, len],
    same _ ▸ all P read Z _ E⟩

/-- **One box of plates and rods for all puzzles with the same positions.** Fix `N` positions, each
named once. There is one box with a switch for every ordered pair of positions, with
`12 N² + 88 N + 46` further plates and `28 N² + 206 N + 101` rods. Take any reversible puzzle on
these positions, and put the switch of every pair on or off according to whether the puzzle has this
move. From then on the box has exactly the solutions and exactly the loops of this puzzle. -/
theorem one_box_rods (P : Type) [Listed P] (nodup : (Listed.all : List P).Nodup) (start : P) :
    ∃ (K Q : Type) (_ : Listed K) (_ : Listed Q)
      (fits : (P × P) ⊕ K → Q → Bool → Bool → Bool → Prop) (read : (K → Bool) → P),
      Slim fits ∧ size K = 12 * (size P * size P) + 88 * size P + 46 ∧
      size Q = 28 * (size P * size P) + 206 * size P + 101 ∧
      ∀ (Z : Puzzle P) (σ : P × P → Bool), Z.Undoable → (∀ p q, σ (p, q) = true ↔ Z.move p q) →
        Exact (Box fits σ) (fun s => read (plates s)) Z
          ((48 * (size P * size P) + 344 * size P + 180) +
            (2 * (48 * (size P * size P) + 344 * size P + 180) + 1) *
              (28 * (size P * size P) + 206 * size P + 101)) := by
  obtain ⟨K, lk, F, read, short, len, count, E⟩ := one_box_exact P nodup start
  obtain ⟨fits, slim, all⟩ := rods_for_rules F short
  have same : ∀ m : Nat, m + (2 * m + 1) * F.length =
      m + (2 * m + 1) * (28 * (size P * size P) + 206 * size P + 101) := fun m => by rw [len]
  exact ⟨K, Fin F.length, lk, inferInstance, fits, read, slim, count, by rw [size_fin, len],
    fun Z σ undo set => same _ ▸ all P read Z _ σ (E Z σ undo set)⟩

/-- **Exactly the reversible puzzles are exact machines of plates and rods.** Take any puzzle with
finitely many positions. If it is reversible, some machine of plates and rods has exactly its
solutions and exactly its loops, and each rod touches at most three plates. If some move has no way
back, there is no such machine. -/
theorem rods_iff_reversible (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K Q : Type) (_ : Listed K) (_ : Listed Q)
      (fits : K → Q → Bool → Bool → Bool → Prop) (read : (K → Bool) → P) (d : Nat),
      Slim fits ∧ Exact (Machine fits) (fun s => read (plates s)) Z d := by
  constructor
  · intro undo
    obtain ⟨K, lk, F, read, d, short, E⟩ := (exact_iff_undoable P start Z).1 undo
    obtain ⟨fits, slim, all⟩ := rods_for_plain_rules F short
    exact ⟨K, Fin F.length, lk, inferInstance, fits, read, _, slim, all P read Z _ E⟩
  · intro ⟨_, _, _, _, _, _, _, _, E⟩
    exact undoable_of_plays E.plays

/-! ### Walking home -/

section Home

variable {L : (I → Bool) → Prop} {home : (I → Bool) → List (I → Bool)} {s t : I → Bool}
  {l m : List (I → Bool)}

/-- If the way home absorbs every step, then it absorbs every walk. -/
theorem absorb_walk (step : ∀ s t, L s → L t → OneMove s t → Deform L s (home s) (t :: home t))
    (h : Walk L s l t) : Deform L s (home s) (l ++ home t) := by
  induction h with
  | stay _ => exact .refl _ _
  | @step s a t l ls sa q ih => exact (step s a ls q.first sa).trans (.later q.first sa ih)

/-- Then any two walks with the same ends deform into each other. -/
theorem absorb_same {b : I → Bool} (walk : ∀ s, L s → Walk L s (home s) b)
    (step : ∀ s t, L s → L t → OneMove s t → Deform L s (home s) (t :: home t))
    (h : Walk L s l t) (k : Walk L s m t) : Deform L s l m :=
  Deform.cancel (walk t h.last) ((absorb_walk step h).symm.trans (absorb_walk step k)) h k

end Home

/-! ### One sheet with a switch -/

/-- A sheet has pieces `D` and a switch. While the switch is on the sheet must be good. At all times
it must be safe. -/
def Sheet (Safe Good : (D → Bool) → Prop) (u : Option D → Bool) : Prop :=
  Safe (fun i => u (some i)) ∧ (u none = true → Good fun i => u (some i))

/-- Safety survives when pieces are switched off. -/
def Down (Safe : (D → Bool) → Prop) : Prop :=
  ∀ d e : D → Bool, (∀ i, e i = true → d i = true) → Safe d → Safe e

section One

variable {Safe Good : (D → Bool) → Prop} {u v : Option D → Bool} {a b : List (Option D → Bool)}

/-- First the switch is turned off, and then all other pieces. -/
def fall (D : Type) [Listed D] : List (Option D) := none :: Listed.all.map some

theorem sheet_falls (down : Down Safe) : ∀ l : List D,
    Falls (Sheet Safe Good) (fun _ => false) (l.map some)
  | [] => trivial
  | i :: l => by
    refine ⟨?_, sheet_falls down l⟩
    intro s h cover _
    have switch : s none = false := by
      refine Classical.byContradiction fun e => ?_
      obtain ⟨_, _, e⟩ := List.mem_map.1 (show none ∈ (i :: l).map some from cover none e)
      exact Option.noConfusion e
    refine ⟨down _ _ (fun j e => ?_) h.1, fun e => ?_⟩
    · have e : put s (some i) false (some j) = true := e
      by_cases c : some j = some i
      · rw [c, put_same] at e
        exact Bool.noConfusion e
      · rw [put_other s _ c] at e
        exact e
    · rw [put_other s _ (by simp), switch] at e
      exact Bool.noConfusion e

theorem fall_falls [Listed D] (down : Down Safe) :
    Falls (Sheet Safe Good) (fun _ => false) (fall D) := by
  refine ⟨?_, sheet_falls down _⟩
  intro s h _ _
  have same : ∀ i : D, put s none false (some i) = s (some i) := fun i => put_other s _ (by simp)
  have same' : (fun i : D => put s none false (some i)) = fun i => s (some i) := funext same
  refine ⟨?_, fun e => ?_⟩
  · rw [same']; exact h.1
  · rw [put_same] at e
    exact Bool.noConfusion e

theorem fall_cover [Listed D] (s : Option D → Bool) :
    ∀ j, s j ≠ (fun _ => false) j → j ∈ fall D := by
  intro j _
  cases j with
  | none => exact List.mem_cons_self _ _
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, Listed.complete i, rfl⟩)

/-- Any two walks of a sheet with the same ends deform into each other. -/
theorem sheet_flat [Listed D] (down : Down Safe) (h : Walk (Sheet Safe Good) u a v)
    (k : Walk (Sheet Safe Good) u b v) : Deform (Sheet Safe Good) u a b :=
  absorb_same (home := straight (fun _ => false) (fall D)) (b := fun _ => false)
    (fun s hs => straight_walk (fun _ h => h) _ (fall_falls down) hs (fall_cover s))
    (fun s t hs ht m => straight_step (fun _ h => h) _ (fall_falls down) hs ht (fall_cover s)
      (fall_cover t) m) h k

/-- Any two states of a sheet are joined by a walk. -/
theorem sheet_joined [Listed D] (down : Down Safe) (hu : Sheet Safe Good u)
    (hv : Sheet Safe Good v) : ∃ a, Walk (Sheet Safe Good) u a v := by
  have h1 := straight_walk (L := Sheet Safe Good) (fun _ h => h) _ (fall_falls down) hu
    (fall_cover u)
  have h2 := straight_walk (L := Sheet Safe Good) (fun _ h => h) _ (fall_falls down) hv
    (fall_cover v)
  exact ⟨_, h1.append h2.rev⟩

end One

/-! ### Three copies leave no loops

Three sheets lie side by side, and at least one of them is on. Each sheet alone has no loops. While
one sheet is on, the other two can be rewritten at will. So every walk can be led through a state
in which all sheets are on and carry the same text. -/

section Three

variable {E : Type} {L : (I → Bool) → Prop} {C B : (E → Bool) → Prop}

/-- Walks of two different sheets can be played in either order. -/
theorem commute {A : (E → Bool) → Prop} (S : (E → Bool) → (E → Bool) → I → Bool)
    (m1 : ∀ {x x'} y, OneMove x x' → OneMove (S x y) (S x' y))
    (m2 : ∀ x {y y'}, OneMove y y' → OneMove (S x y) (S x y'))
    (legal : ∀ x y, A x → C y → L (S x y)) {u u' v v' : E → Bool} {a b : List (E → Bool)}
    (ha : Walk A u a u') (hb : Walk C v b v') :
    Deform L (S u v) (a.map (fun x => S x v) ++ b.map (S u'))
      (b.map (S u) ++ a.map fun x => S x v') := by
  -- first one step of the first sheet against a whole walk of the second one
  have slide : ∀ {x x' y y' b}, A x → A x' → OneMove x x' → Walk C y b y' →
      Deform L (S x y) (S x' y :: b.map (S x')) (b.map (S x) ++ [S x' y']) := by
    intro x x' y y' b hx hx' m hb
    induction hb with
    | stay _ => exact .refl _ _
    | @step v y t b hv n hb ih =>
      have hy := hb.first
      exact (Deform.square (b.map (S x')) (legal _ _ hx' hv) (legal _ _ hx hy) (legal _ _ hx' hy)
        (m1 v m) (m2 x' n) (m2 x n) (m1 y m)).trans (.later (legal _ _ hx hy) (m2 x n) ih)
  induction ha with
  | stay _ =>
    show Deform L _ (b.map _) (b.map _ ++ [])
    rw [List.append_nil]
    exact .refl _ _
  | @step u x t a hu m ha ih =>
    have hx := ha.first
    have h1 := Deform.later (legal _ _ hx hb.first) (m1 v m) ih
    have h2 := (slide hu hx m hb).right (a.map fun x => S x v')
    rw [List.append_assoc] at h2
    exact h1.trans h2

/-- A walk of one sheet inside the whole machine. -/
theorem put_walk {A : (E → Bool) → Prop} {f : (E → Bool) → I → Bool}
    (m : ∀ {x x'}, OneMove x x' → OneMove (f x) (f x')) (legal : ∀ x, A x → L (f x))
    {u v : E → Bool} {a : List (E → Bool)} (h : Walk A u a v) : Walk L (f u) (a.map f) (f v) := by
  induction h with
  | stay h => exact .stay (legal _ h)
  | step h n _ ih => exact .step (legal _ h) (m n) ih

/-- A deformation inside one sheet is a deformation of the whole machine. -/
theorem put_deform {A : (E → Bool) → Prop} {f : (E → Bool) → I → Bool}
    (m : ∀ {x x'}, OneMove x x' → OneMove (f x) (f x')) (legal : ∀ x, A x → L (f x))
    {u : E → Bool} {a b : List (E → Bool)} (h : Deform A u a b) :
    Deform L (f u) (a.map f) (b.map f) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later h n _ ih => exact .later (legal _ h) (m n) ih
  | back l h n => exact .back _ (legal _ h) (m n)
  | square l h1 h2 h3 a b c d =>
    exact .square _ (legal _ h1) (legal _ h2) (legal _ h3) (m a) (m b) (m c) (m d)

/-- Three sheets as one state. A state is legal when each sheet is allowed and one of them is on. -/
structure Trio (L : (I → Bool) → Prop) (C B : (E → Bool) → Prop)
    (S : (E → Bool) → (E → Bool) → (E → Bool) → I → Bool) : Prop where
  on : ∀ u, B u → C u
  legal : ∀ u v w, C u → C v → C w → B u ∨ B v ∨ B w → L (S u v w)
  one : ∀ {u u'} v w, OneMove u u' → OneMove (S u v w) (S u' v w)
  two : ∀ u {v v'} w, OneMove v v' → OneMove (S u v w) (S u v' w)
  three : ∀ u v {w w'}, OneMove w w' → OneMove (S u v w) (S u v w')

/-- The way home while the first sheet is on. The second sheet and the third sheet are rewritten to
the text `o`, and then the first one is. -/
def way (S : (E → Bool) → (E → Bool) → (E → Bool) → I → Bool)
    (T : (E → Bool) → List (E → Bool)) (o u v w : E → Bool) : List (I → Bool) :=
  (T v).map (fun y => S u y w) ++ ((T w).map (fun z => S u o z) ++ (T u).map fun x => S x o o)

variable {S : (E → Bool) → (E → Bool) → (E → Bool) → I → Bool} {T : (E → Bool) → List (E → Bool)}
  {o u v w : E → Bool}

theorem Trio.swap12 (X : Trio L C B S) : Trio L C B fun v u w => S u v w :=
  ⟨X.on, fun _ _ _ a b c d => X.legal _ _ _ b a c (by
    rcases d with d | d | d
    · exact Or.inr (Or.inl d)
    · exact Or.inl d
    · exact Or.inr (Or.inr d)),
    fun _ _ m => X.two _ _ m, fun _ _ _ _ m => X.one _ _ m, fun _ _ _ _ m => X.three _ _ m⟩

theorem Trio.swap23 (X : Trio L C B S) : Trio L C B fun u w v => S u v w :=
  ⟨X.on, fun _ _ _ a b c d => X.legal _ _ _ a c b (by
    rcases d with d | d | d
    · exact Or.inl d
    · exact Or.inr (Or.inr d)
    · exact Or.inr (Or.inl d)),
    fun _ _ m => X.one _ _ m, fun _ _ _ _ m => X.three _ _ m,
    fun _ _ _ _ m => X.two _ _ m⟩

section Ways

variable (X : Trio L C B S) (walk : ∀ u, C u → Walk C u (T u) o)

include X walk

theorem way_walk (bo : B o) (hu : B u) (hv : C v) (hw : C w) : Walk L (S u v w) (way S T o u v w)
    (S o o o) := by
  have co := X.on _ bo
  have cu := X.on _ hu
  exact (put_walk (f := fun y => S u y w) (X.two _ _)
      (fun y hy => X.legal _ _ _ cu hy hw (Or.inl hu)) (walk v hv)).append
    ((put_walk (f := fun z => S u o z) (X.three _ _)
      (fun z hz => X.legal _ _ _ cu co hz (Or.inl hu)) (walk w hw)).append
    (put_walk (f := fun x => S x o o) (X.one _ _)
      (fun x hx => X.legal _ _ _ hx co co (Or.inr (Or.inl bo))) (walk u cu)))

/-- The other two sheets may be rewritten in either order. -/
theorem way_swap (hu : B u) (hv : C v) (hw : C w) : Deform L (S u v w) (way S T o u v w)
    (way (fun u w v => S u v w) T o u w v) := by
  have cu := X.on _ hu
  have h := (commute (fun y z => S u y z) (fun _ m => X.two _ _ m) (fun _ _ _ m => X.three _ _ m)
    (fun y z hy hz => X.legal _ _ _ cu hy hz (Or.inl hu)) (walk v hv) (walk w hw)).right
    ((T u).map fun x => S x o o)
  rw [List.append_assoc, List.append_assoc] at h
  exact h

/-- While the first and the second sheet are both on, the ways home through them are the same. -/
theorem way_change (bo : B o) (hu : B u) (hv : B v) (hw : C w) :
    Deform L (S u v w) (way S T o u v w) (way (fun v u w => S u v w) T o v u w) := by
  have cu := X.on _ hu
  have cv := X.on _ hv
  have co := X.on _ bo
  refine (way_swap X walk hu cv hw).trans (.trans ?_ (way_swap X.swap12 walk hv cu hw).symm)
  refine Deform.left (put_walk (f := fun z => S u v z) (X.three _ _)
    (fun z hz => X.legal _ _ _ cu cv hz (Or.inl hu)) (walk w hw)) ?_
  exact (commute (fun x y => S x y o) (fun _ m => X.one _ _ m) (fun _ _ _ m => X.two _ _ m)
    (fun x y hx hy => X.legal _ _ _ hx hy co (Or.inr (Or.inr bo))) (walk u cu) (walk v cv)).symm

variable (flat : ∀ {u v a b}, Walk C u a v → Walk C u b v → Deform C u a b)

include flat

theorem way_second {v' : E → Bool} (hu : B u) (hv : C v) (hv' : C v') (hw : C w)
    (m : OneMove v v') :
    Deform L (S u v w) (way S T o u v w) (S u v' w :: way S T o u v' w) := by
  have cu := X.on _ hu
  exact (put_deform (f := fun y => S u y w) (X.two _ _)
    (fun y hy => X.legal _ _ _ cu hy hw (Or.inl hu))
    (flat (walk v hv) (.step hv m (walk v' hv')))).right _

theorem way_third {w' : E → Bool} (hu : B u) (hv : C v) (hw : C w) (hw' : C w')
    (m : OneMove w w') :
    Deform L (S u v w) (way S T o u v w) (S u v w' :: way S T o u v w') :=
  (way_swap X walk hu hv hw).trans
    ((way_second X.swap23 walk flat hu hw hw' hv m).trans
      (.later (X.legal _ _ _ (X.on _ hu) hv hw' (Or.inl hu)) (X.three _ _ m)
        (way_swap X walk hu hv hw').symm))

theorem way_first {u' : E → Bool} (bo : B o) (hu : B u) (hu' : B u') (hv : C v) (hw : C w)
    (m : OneMove u u') :
    Deform L (S u v w) (way S T o u v w) (S u' v w :: way S T o u' v w) := by
  have cu := X.on _ hu
  have cu' := X.on _ hu'
  have co := X.on _ bo
  have step : Walk B u [u'] u' := .step hu m (.stay hu')
  have h1 := commute (fun x y => S x y w) (fun _ m => X.one _ _ m) (fun _ _ _ m => X.two _ _ m)
    (fun x y hx hy => X.legal _ _ _ (X.on _ hx) hy hw (Or.inl hx)) step (walk v hv)
  have h2 := commute (fun x z => S x o z) (fun _ m => X.one _ _ m) (fun _ _ _ m => X.three _ _ m)
    (fun x z hx hz => X.legal _ _ _ (X.on _ hx) co hz (Or.inl hx)) step (walk w hw)
  have h3 := put_deform (L := L) (f := fun x => S x o o) (X.one _ _)
    (fun x hx => X.legal _ _ _ hx co co (Or.inr (Or.inl bo)))
    (flat (walk u cu) (.step cu m (walk u' cu')))
  have w1 := put_walk (L := L) (f := fun y => S u y w) (X.two _ _)
    (fun y hy => X.legal _ _ _ cu hy hw (Or.inl hu)) (walk v hv)
  have w2 := put_walk (L := L) (f := fun z => S u o z) (X.three _ _)
    (fun z hz => X.legal _ _ _ cu co hz (Or.inl hu)) (walk w hw)
  have k1 := h1.right ((T w).map (fun z => S u' o z) ++ (T u').map fun x => S x o o)
  have k2 := Deform.left w1 (h2.right ((T u').map fun x => S x o o))
  have k3 := Deform.left w1 (Deform.left w2 h3)
  simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append] at k1 k2 k3
  exact k3.trans (k2.symm.trans k1.symm)

end Ways

end Three

section Copies

variable {E : Type} {C B : (E → Bool) → Prop} {h g : Fin 3 × E → Bool}
  {a b : List (Fin 3 × E → Bool)}

/-- The state with three given sheets. -/
def trio (u v w : E → Bool) : Fin 3 × E → Bool
  | (0, e) => u e
  | (1, e) => v e
  | (2, e) => w e

/-- The sheet number `c` of a state. -/
def part (h : Fin 3 × E → Bool) (c : Fin 3) : E → Bool := fun e => h (c, e)

/-- Three sheets. Each of them is allowed and at least one is on. -/
def Copies (C B : (E → Bool) → Prop) (h : Fin 3 × E → Bool) : Prop :=
  (∃ c, B (part h c)) ∧ ∀ c, C (part h c)

theorem trio_part (h : Fin 3 × E → Bool) : trio (part h 0) (part h 1) (part h 2) = h := by
  funext ⟨c, e⟩
  match c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem copies_trio (on : ∀ u, B u → C u) : Trio (Copies C B) C B trio where
  on := on
  legal u v w hu hv hw k := by
    refine ⟨?_, fun c => ?_⟩
    · rcases k with k | k | k
      · exact ⟨0, k⟩
      · exact ⟨1, k⟩
      · exact ⟨2, k⟩
    · match c with
      | 0 => exact hu
      | 1 => exact hv
      | 2 => exact hw
  one v w m := by
    obtain ⟨i, n, r⟩ := m
    refine ⟨(0, i), n, fun ⟨c, j⟩ k => ?_⟩
    match c with
    | 0 => exact r j fun e => k (by rw [e])
    | 1 => rfl
    | 2 => rfl
  two u _ _ w m := by
    obtain ⟨i, n, r⟩ := m
    refine ⟨(1, i), n, fun ⟨c, j⟩ k => ?_⟩
    match c with
    | 0 => rfl
    | 1 => exact r j fun e => k (by rw [e])
    | 2 => rfl
  three u v _ _ m := by
    obtain ⟨i, n, r⟩ := m
    refine ⟨(2, i), n, fun ⟨c, j⟩ k => ?_⟩
    match c with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact r j fun e => k (by rw [e])

/-- A step moves one piece of one sheet. -/
theorem copies_step (m : OneMove h g) :
    ∃ c, OneMove (part h c) (part g c) ∧ ∀ d, d ≠ c → part g d = part h d := by
  obtain ⟨⟨c, i⟩, n, r⟩ := m
  exact ⟨c, ⟨i, n, fun j k => r _ fun e => k (congrArg Prod.snd e)⟩,
    fun d k => funext fun e => r _ fun e => k (congrArg Prod.fst e)⟩

/-- The way home through the sheet `c`. -/
def through (T : (E → Bool) → List (E → Bool)) (o : E → Bool) (h : Fin 3 × E → Bool) :
    Fin 3 → List (Fin 3 × E → Bool)
  | 0 => way trio T o (part h 0) (part h 1) (part h 2)
  | 1 => way (fun v u w => trio u v w) T o (part h 1) (part h 0) (part h 2)
  | 2 => way (fun w u v => trio u v w) T o (part h 2) (part h 0) (part h 1)

variable {T : (E → Bool) → List (E → Bool)} {o : E → Bool} (on : ∀ u, B u → C u)
  (walk : ∀ u, C u → Walk C u (T u) o) (bo : B o)

include on walk bo

theorem through_walk (k : Copies C B h) (c : Fin 3) (hc : B (part h c)) :
    Walk (Copies C B) h (through T o h c) (trio o o o) := by
  have X := copies_trio (C := C) (B := B) on
  have e := trio_part h
  have a := k.2
  match c, hc with
  | 0, hc =>
    have w := way_walk X walk bo hc (a 1) (a 2)
    rw [e] at w
    exact w
  | 1, hc =>
    have w := way_walk X.swap12 walk bo hc (a 0) (a 2)
    rw [e] at w
    exact w
  | 2, hc =>
    have w := way_walk X.swap23.swap12 walk bo hc (a 0) (a 1)
    rw [e] at w
    exact w

theorem through_same (k : Copies C B h) (c d : Fin 3) (hc : B (part h c)) (hd : B (part h d)) :
    Deform (Copies C B) h (through T o h c) (through T o h d) := by
  have X := copies_trio (C := C) (B := B) on
  have e := trio_part h
  have a := k.2
  have h01 : B (part h 0) → B (part h 1) →
      Deform (Copies C B) h (through T o h 0) (through T o h 1) := by
    intro h0 h1
    have w := way_change X walk bo h0 h1 (a 2)
    rw [e] at w
    exact w
  have h02 : B (part h 0) → B (part h 2) →
      Deform (Copies C B) h (through T o h 0) (through T o h 2) := by
    intro h0 h2
    have w := (way_swap X walk h0 (a 1) (a 2)).trans (way_change X.swap23 walk bo h0 h2 (a 1))
    rw [e] at w
    exact w
  have h12 : B (part h 1) → B (part h 2) →
      Deform (Copies C B) h (through T o h 1) (through T o h 2) := by
    intro h1 h2
    have w := ((way_swap X.swap12 walk h1 (a 0) (a 2)).trans
      (way_change X.swap12.swap23 walk bo h1 h2 (a 0))).trans
      (way_swap X.swap23.swap12 walk h2 (a 0) (a 1)).symm
    rw [e] at w
    exact w
  match c, d, hc, hd with
  | 0, 0, _, _ => exact .refl _ _
  | 1, 1, _, _ => exact .refl _ _
  | 2, 2, _, _ => exact .refl _ _
  | 0, 1, p, q => exact h01 p q
  | 1, 0, p, q => exact (h01 q p).symm
  | 0, 2, p, q => exact h02 p q
  | 2, 0, p, q => exact (h02 q p).symm
  | 1, 2, p, q => exact h12 p q
  | 2, 1, p, q => exact (h12 q p).symm

theorem through_step (flat : ∀ {u v a b}, Walk C u a v → Walk C u b v → Deform C u a b)
    (k : Copies C B h) (k' : Copies C B g) (m : OneMove h g) (c : Fin 3) (hc : B (part h c))
    (gc : B (part g c)) : Deform (Copies C B) h (through T o h c) (g :: through T o g c) := by
  have X := copies_trio (C := C) (B := B) on
  have e := trio_part h
  have f := trio_part g
  have a := k.2
  have a' := k'.2
  obtain ⟨d, n, r⟩ := copies_step m
  match c, d, hc, gc, n, r with
  | 0, 0, hc, gc, n, r =>
    have w := way_first X walk flat bo hc gc (a 1) (a 2) n
    rw [← r 1 (by decide), ← r 2 (by decide), f, r 1 (by decide), r 2 (by decide), e] at w
    show Deform _ _ _ (g :: way trio T o
      (part g 0) (part g 1) (part g 2))
    rw [r 1 (by decide), r 2 (by decide)]
    exact w
  | 0, 1, hc, _, n, r =>
    have w := way_second X walk flat hc (a 1) (a' 1) (a 2) n
    have q : trio (part h 0) (part g 1) (part h 2) = g := by
      rw [← r 0 (by decide), ← r 2 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way trio T o
      (part g 0) (part g 1) (part g 2))
    rw [r 0 (by decide), r 2 (by decide)]
    exact w
  | 0, 2, hc, _, n, r =>
    have w := way_third X walk flat hc (a 1) (a 2) (a' 2) n
    have q : trio (part h 0) (part h 1) (part g 2) = g := by
      rw [← r 0 (by decide), ← r 1 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way trio T o
      (part g 0) (part g 1) (part g 2))
    rw [r 0 (by decide), r 1 (by decide)]
    exact w
  | 1, 1, hc, gc, n, r =>
    have w := way_first X.swap12 walk flat bo hc gc (a 0) (a 2) n
    have q : trio (part h 0) (part g 1) (part h 2) = g := by
      rw [← r 0 (by decide), ← r 2 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun v u w => trio u v w) T o
      (part g 1) (part g 0) (part g 2))
    rw [r 0 (by decide), r 2 (by decide)]
    exact w
  | 1, 0, hc, _, n, r =>
    have w := way_second X.swap12 walk flat hc (a 0) (a' 0) (a 2) n
    have q : trio (part g 0) (part h 1) (part h 2) = g := by
      rw [← r 1 (by decide), ← r 2 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun v u w => trio u v w) T o
      (part g 1) (part g 0) (part g 2))
    rw [r 1 (by decide), r 2 (by decide)]
    exact w
  | 1, 2, hc, _, n, r =>
    have w := way_third X.swap12 walk flat hc (a 0) (a 2) (a' 2) n
    have q : trio (part h 0) (part h 1) (part g 2) = g := by
      rw [← r 0 (by decide), ← r 1 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun v u w => trio u v w) T o
      (part g 1) (part g 0) (part g 2))
    rw [r 0 (by decide), r 1 (by decide)]
    exact w
  | 2, 2, hc, gc, n, r =>
    have w := way_first X.swap23.swap12 walk flat bo hc gc (a 0) (a 1) n
    have q : trio (part h 0) (part h 1) (part g 2) = g := by
      rw [← r 0 (by decide), ← r 1 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun w u v => trio u v w) T o
      (part g 2) (part g 0) (part g 1))
    rw [r 0 (by decide), r 1 (by decide)]
    exact w
  | 2, 0, hc, _, n, r =>
    have w := way_second X.swap23.swap12 walk flat hc (a 0) (a' 0) (a 1) n
    have q : trio (part g 0) (part h 1) (part h 2) = g := by
      rw [← r 1 (by decide), ← r 2 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun w u v => trio u v w) T o
      (part g 2) (part g 0) (part g 1))
    rw [r 1 (by decide), r 2 (by decide)]
    exact w
  | 2, 1, hc, _, n, r =>
    have w := way_third X.swap23.swap12 walk flat hc (a 0) (a 1) (a' 1) n
    have q : trio (part h 0) (part g 1) (part h 2) = g := by
      rw [← r 0 (by decide), ← r 2 (by decide), f]
    rw [q, e] at w
    show Deform _ _ _ (g :: way (fun w u v => trio u v w) T o
      (part g 2) (part g 0) (part g 1))
    rw [r 0 (by decide), r 2 (by decide)]
    exact w

end Copies

/-- Some sheet is on before and after every step. -/
theorem common_on {E : Type} {C B : (E → Bool) → Prop} {h g : Fin 3 × E → Bool}
    (k : Copies C B h) (k' : Copies C B g) (m : OneMove h g) :
    ∃ c, B (part h c) ∧ B (part g c) := by
  obtain ⟨d, _, r⟩ := copies_step m
  obtain ⟨c, hc⟩ := k.1
  obtain ⟨c', gc⟩ := k'.1
  by_cases e : c = d
  · by_cases e' : c' = d
    · exact ⟨d, e ▸ hc, e' ▸ gc⟩
    · exact ⟨c', by rw [← r c' e']; exact gc, gc⟩
  · exact ⟨c, hc, by rw [r c e]; exact hc⟩

/-- **Three copies leave no loops.** Let any two walks of one sheet with the same ends deform into
each other, and let walks join any two states of one sheet. Then the same is true for three sheets
of which at least one is on. Nothing is asked of the texts of a sheet that is on. -/
theorem copies_flat {E : Type} {C B : (E → Bool) → Prop} (on : ∀ u, B u → C u)
    (joined : ∀ u v, C u → C v → ∃ a, Walk C u a v)
    (flat : ∀ {u v a b}, Walk C u a v → Walk C u b v → Deform C u a b)
    {h g : Fin 3 × E → Bool} {a b : List (Fin 3 × E → Bool)} (ha : Walk (Copies C B) h a g)
    (hb : Walk (Copies C B) h b g) : Deform (Copies C B) h a b := by
  obtain ⟨c, bo⟩ := ha.first.1
  have pick : ∀ u, ∃ a, C u → Walk C u a (part h c) := by
    intro u
    by_cases k : C u
    · obtain ⟨a, w⟩ := joined u _ k (on _ bo)
      exact ⟨a, fun _ => w⟩
    · exact ⟨[], fun k' => absurd k' k⟩
  obtain ⟨T, walk⟩ := Classical.axiomOfChoice pick
  have lamp : ∀ s, ∃ c, Copies C B s → B (part s c) := by
    intro s
    by_cases k : Copies C B s
    · obtain ⟨c, hc⟩ := k.1
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun k' => absurd k' k⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice lamp
  refine absorb_same (home := fun s => through T (part h c) s (f s))
    (fun s hs => through_walk on walk bo hs _ (hf s hs)) ?_ ha hb
  intro s t hs ht m
  obtain ⟨d, h1, h2⟩ := common_on hs ht m
  exact (through_same on walk bo hs _ d (hf s hs) h1).trans
    ((through_step on walk bo flat hs ht m d h1 h2).trans
      (.later ht m (through_same on walk bo ht d _ h2 (hf t ht))))

/-- Any two states of three sheets are joined by a walk. -/
theorem copies_joined {E : Type} {C B : (E → Bool) → Prop} (on : ∀ u, B u → C u)
    (joined : ∀ u v, C u → C v → ∃ a, Walk C u a v) {h g : Fin 3 × E → Bool}
    (hh : Copies C B h) (hg : Copies C B g) : ∃ a, Walk (Copies C B) h a g := by
  obtain ⟨c, bo⟩ := hh.1
  obtain ⟨d, hd⟩ := hg.1
  have pick : ∀ u, ∃ a, C u → Walk C u a (part h c) := by
    intro u
    by_cases k : C u
    · obtain ⟨a, w⟩ := joined u _ k (on _ bo)
      exact ⟨a, fun _ => w⟩
    · exact ⟨[], fun k' => absurd k' k⟩
  obtain ⟨T, walk⟩ := Classical.axiomOfChoice pick
  exact ⟨_, (through_walk on walk bo hh c bo).append (through_walk on walk bo hg d hd).rev⟩

/-! ### A checker on three sheets -/

section Checker

variable {Safe Good Good' : (D → Bool) → Prop} {h : Fin 3 × Option D → Bool}

/-- Three sheets with one switch each. At least one switch is on. A sheet whose switch is on is
good, and all sheets are safe. -/
def Trust (Safe Good : (D → Bool) → Prop) (h : Fin 3 × Option D → Bool) : Prop :=
  (∃ c, h (c, none) = true) ∧ ∀ c, Sheet Safe Good (part h c)

/-- The sheets that are on. -/
def Lit (Safe Good : (D → Bool) → Prop) (u : Option D → Bool) : Prop :=
  u none = true ∧ Sheet Safe Good u

theorem trust_copies : Trust Safe Good = Copies (Sheet Safe Good) (Lit Safe Good) := by
  funext h
  refine propext ⟨fun ⟨⟨c, a⟩, b⟩ => ⟨⟨c, a, b c⟩, b⟩, fun ⟨⟨c, a⟩, b⟩ => ⟨⟨c, a.1⟩, b⟩⟩

theorem trust_flat [Listed D] (down : Down Safe) {g : Fin 3 × Option D → Bool}
    {a b : List (Fin 3 × Option D → Bool)} (ha : Walk (Trust Safe Good) h a g)
    (hb : Walk (Trust Safe Good) h b g) : Deform (Trust Safe Good) h a b := by
  rw [trust_copies] at ha hb ⊢
  exact copies_flat (fun _ k => k.2) (fun _ _ => sheet_joined down) (sheet_flat down) ha hb

theorem trust_joined [Listed D] (down : Down Safe) {g : Fin 3 × Option D → Bool}
    (hh : Trust Safe Good h) (hg : Trust Safe Good g) :
    ∃ a, Walk (Trust Safe Good) h a g := by
  rw [trust_copies] at hh hg ⊢
  exact copies_joined (fun _ k => k.2) (fun _ _ => sheet_joined down) hh hg

theorem trust_both : Trust Safe (fun d => Good d ∧ Good' d) h ↔
    Trust Safe Good h ∧ Trust Safe Good' h :=
  ⟨fun ⟨a, b⟩ => ⟨⟨a, fun c => ⟨(b c).1, fun o => ((b c).2 o).1⟩⟩,
    ⟨a, fun c => ⟨(b c).1, fun o => ((b c).2 o).2⟩⟩⟩,
    fun ⟨⟨a, b⟩, ⟨_, b'⟩⟩ => ⟨a, fun c => ⟨(b c).1, fun o => ⟨(b c).2 o, (b' c).2 o⟩⟩⟩⟩

/-- Three copies of the same text, all on. -/
def thrice (d : D → Bool) : Fin 3 × Option D → Bool
  | (_, none) => true
  | (_, some i) => d i

theorem trust_thrice {d : D → Bool} (safe : Safe d) (good : Good d) :
    Trust Safe Good (thrice d) := ⟨⟨0, rfl⟩, fun _ => ⟨safe, fun _ => good⟩⟩

/-- **Three sheets keep the solutions and the loops.** A sheet `d` can be good for a position `x`.
Only legal positions have good sheets. Every legal position has one, both ends of a legal move have
one in common, and so do the four corners of a legal square. Then the machine with three sheets has
the same solutions and the same loops as the puzzle. The good sheets of one position need not be
connected to each other. -/
theorem three_sheets [Listed D] (down : Down Safe) {R : (V → Bool) → Prop}
    {Good : (V → Bool) → (D → Bool) → Prop} (safe : ∀ x d, Good x d → Safe d)
    (accept : ∀ x d, Good x d → R x) (still : ∀ x, R x → ∃ d, Good x d)
    (edge : ∀ x y, R x → R y → OneMove x y → ∃ d, Good x d ∧ Good y d)
    (square : ∀ x y z u i j, i ≠ j → R x → R y → R z → R u → LoopsKept.Flip i x y →
      LoopsKept.Flip j y z → LoopsKept.Flip j x u → LoopsKept.Flip i u z →
      ∃ d, Good x d ∧ Good y d ∧ Good z d ∧ Good u d) :
    LoopsKept.SameLoops Sum.inl R (LoopsKept.Full fun x => Trust Safe (Good x)) := by
  refine LoopsKept.same_loops ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h ⟨⟨c, on⟩, all⟩
    exact accept x _ ((all c).2 on)
  · intro x hx
    obtain ⟨d, g⟩ := still x hx
    exact ⟨_, trust_thrice (safe x d g) g⟩
  · intro x h g hh hg
    obtain ⟨a, w⟩ := trust_joined down hh hg
    exact ⟨a, walk_iff.2 w⟩
  · intro x h g a b ha hb
    exact deform_iff.2 (trust_flat down (walk_iff.1 ha) (walk_iff.1 hb))
  · intro x y hx hy m
    obtain ⟨d, g, g'⟩ := edge x y hx hy m
    exact ⟨_, trust_thrice (safe x d g) g, trust_thrice (safe x d g) g'⟩
  · intro x y h g _ a b
    obtain ⟨c, w⟩ := trust_joined down (trust_both.2 a) (trust_both.2 b)
    exact ⟨c, (walk_iff.2 w).mono fun _ => trust_both.1⟩
  · intro x y z u i j n hx hy hz hu f g f' g'
    obtain ⟨d, a, b, c, e⟩ := square x y z u i j n hx hy hz hu f g f' g'
    have s := safe x d a
    exact ⟨_, trust_thrice s a, trust_thrice s b, trust_thrice s c, trust_thrice s e⟩

end Checker

/-! ### A sheet that runs a circuit -/

/-- The pieces of a sheet: the inputs of a circuit, and for every gate its value and the two values
that it has read. -/
inductive Leaf (J : Type) (n : Nat)
  | input (j : J)
  | value (k : Fin n)
  | left (k : Fin n)
  | right (k : Fin n)

section Leaf

variable {J : Type} {n : Nat}

/-- The wire `w` as it is written on the sheet. -/
def reads (d : Leaf J n → Bool) (w : J ⊕ Fin n) : Bool :=
  join (fun j => d (.input j)) (fun k => d (.value k)) w

/-- No gate says yes after it has read yes twice. This is asked of every sheet at all times. -/
def Mild (d : Leaf J n → Bool) : Prop :=
  ∀ k, d (.value k) = true → d (.left k) = true → d (.right k) = true → False

theorem mild_down : Down (Mild : (Leaf J n → Bool) → Prop) :=
  fun _ _ le ok k a b c => ok k (le _ a) (le _ b) (le _ c)

/-- The sheet is filled in correctly, the circuit says yes, and the position `x` lies between the
two pictures that the wires `lo` and `hi` carry. -/
structure Runs (E : Gates J n) (out : J ⊕ Fin n) (lo hi : V → J ⊕ Fin n) (x : V → Bool)
    (d : Leaf J n → Bool) : Prop where
  never : Mild d
  one : ∀ k, d (.value k) = true ∨ d (.left k) = true
  two : ∀ k, d (.value k) = true ∨ d (.right k) = true
  first : ∀ k, d (.left k) = reads d (E.left k)
  second : ∀ k, d (.right k) = reads d (E.right k)
  yes : reads d out = true
  low : ∀ v, reads d (lo v) = true → x v = true
  high : ∀ v, x v = true → reads d (hi v) = true

variable {E : Gates J n} {out : J ⊕ Fin n} {lo hi : V → J ⊕ Fin n} {x : V → Bool}

theorem Runs.values {d : Leaf J n → Bool} (r : Runs E out lo hi x d) :
    reads d = join (fun j => d (.input j)) (E.value fun j => d (.input j)) := by
  have e : (fun k => d (.value k)) = E.value fun j => d (.input j) := by
    apply (gates_eq E _ _).1
    intro k
    have h1 := r.one k
    have h2 := r.two k
    have h3 := r.never k
    have h4 := r.first k
    have h5 := r.second k
    unfold reads at h4 h5
    rw [← h4, ← h5]
    revert h1 h2 h3
    cases d (.value k) <;> cases d (.left k) <;> cases d (.right k) <;> simp
  funext w
  unfold reads
  rw [e]

/-- The sheet with the inputs `m`, filled in correctly. -/
def fillIn (E : Gates J n) (m : J → Bool) : Leaf J n → Bool
  | .input j => m j
  | .value k => E.value m k
  | .left k => join m (E.value m) (E.left k)
  | .right k => join m (E.value m) (E.right k)

theorem fillIn_runs {m : J → Bool} (yes : join m (E.value m) out = true)
    (low : ∀ v, join m (E.value m) (lo v) = true → x v = true)
    (high : ∀ v, x v = true → join m (E.value m) (hi v) = true) :
    Runs E out lo hi x (fillIn E m) := by
  have gate : ∀ k, fillIn E m (.value k) =
      !(fillIn E m (.left k) && fillIn E m (.right k)) := (gates_eq E m (E.value m)).2 rfl
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun _ => rfl, fun _ => rfl, yes, low, high⟩ <;>
  · rw [gate k]
    cases fillIn E m (.left k) <;> cases fillIn E m (.right k) <;> simp

/-! #### The rules of the three sheets -/

/-- All pieces: the visible ones and the three sheets. -/
abbrev Whole (V J : Type) (n : Nat) := V ⊕ Fin 3 × Option (Leaf J n)

/-- The piece of the sheet `c` that carries a wire. -/
def wire (V : Type) (c : Fin 3) : J ⊕ Fin n → Whole V J n
  | .inl j => .inr (c, some (.input j))
  | .inr k => .inr (c, some (.value k))

/-- Seven rules for each gate of the sheet `c`. -/
def gateRules (V : Type) (E : Gates J n) (c : Fin 3) (k : Fin n) : List (Rule (Whole V J n)) :=
  [(.inr (c, some (.value k)), false), (.inr (c, some (.left k)), false),
    (.inr (c, some (.right k)), false)] ::
  [(.inr (c, none), false), (.inr (c, some (.value k)), true), (.inr (c, some (.left k)), true)] ::
  [(.inr (c, none), false), (.inr (c, some (.value k)), true), (.inr (c, some (.right k)), true)] ::
  (orEqual (.inr (c, none), false) (.inr (c, some (.left k))) (wire V c (E.left k)) ++
  orEqual (.inr (c, none), false) (.inr (c, some (.right k))) (wire V c (E.right k)))

/-- Two rules for each visible piece and the sheet `c`. -/
def viewRules (lo hi : V → J ⊕ Fin n) (c : Fin 3) (v : V) : List (Rule (Whole V J n)) :=
  [[(.inr (c, none), false), (wire V c (lo v), false), (.inl v, true)],
   [(.inr (c, none), false), (.inl v, false), (wire V c (hi v), true)]]

/-- All rules for the sheet `c`. -/
def sheetRules [Listed V] (E : Gates J n) (out : J ⊕ Fin n) (lo hi : V → J ⊕ Fin n) (c : Fin 3) :
    List (Rule (Whole V J n)) :=
  [(.inr (c, none), false), (.inr (c, none), false), (wire V c out, true)] ::
    ((Listed.all : List V).bind (viewRules lo hi c) ++ (fins n).bind (gateRules V E c))

/-- All rules of the machine. -/
def sheets [Listed V] (E : Gates J n) (out : J ⊕ Fin n) (lo hi : V → J ⊕ Fin n) :
    List (Rule (Whole V J n)) :=
  [(.inr (0, none), true), (.inr (1, none), true), (.inr (2, none), true)] ::
    (fins 3).bind (sheetRules E out lo hi)

theorem sheets_short [Listed V] : Short (sheets E out lo hi) := by
  refine short_cons (Nat.le_refl 3) (short_bind fun c => short_cons (Nat.le_refl 3)
    (short_append (short_bind fun v => ?_) (short_bind fun k => ?_)))
  · exact short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3) short_nil)
  · exact short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3)
      (short_append (short_orEqual _ _ _) (short_orEqual _ _ _))))

theorem sheets_count [Listed V] : (sheets E out lo hi).length = 6 * size V + 21 * n + 4 := by
  have one : ∀ c, (sheetRules E out lo hi c).length = 2 * size V + 7 * n + 1 := by
    intro c
    have a := length_bind (f := viewRules (n := n) lo hi c) (n := 2) Listed.all fun _ => rfl
    have b := length_bind (f := gateRules V E c) (n := 7) (fins n) fun _ => rfl
    rw [fins_length] at b
    unfold sheetRules
    rw [List.length_cons, List.length_append, a, b]
    rfl
  have a := length_bind (fins 3) one
  rw [fins_length] at a
  unfold sheets
  rw [List.length_cons, a]
  omega

theorem wire_reads (x : V → Bool) (h : Fin 3 × Option (Leaf J n) → Bool) (c : Fin 3)
    (w : J ⊕ Fin n) : join x h (wire V c w) = reads (fun i => part h c (some i)) w := by
  cases w <;> rfl

theorem by_switch {b : Bool} {p : Prop} : (b = false ∨ p) ↔ (b = true → p) := by
  cases b <;> simp

/-- The rules say exactly what the three sheets need. -/
theorem sheets_iff [Listed V] (x : V → Bool) (h : Fin 3 × Option (Leaf J n) → Bool) :
    Meets (sheets E out lo hi) (join x h) ↔ Trust Mild (Runs E out lo hi x) h := by
  have one : ∀ c, Meets (sheetRules E out lo hi c) (join x h) ↔
      Sheet Mild (Runs E out lo hi x) (part h c) := by
    intro c
    have bits : Meets ((Listed.all : List V).bind (viewRules (n := n) lo hi c)) (join x h) ↔ ∀ v,
        (part h c none = false ∨ reads (fun i => part h c (some i)) (lo v) = false ∨ x v = true) ∧
        (part h c none = false ∨ x v = false ∨
          reads (fun i => part h c (some i)) (hi v) = true) := by
      rw [meets_bind]
      constructor
      · intro a v
        have b := a v (Listed.complete v)
        simp only [viewRules, meets_cons, holds_three, wire_reads] at b
        exact ⟨b.1, b.2.1⟩
      · intro a v _
        simp only [viewRules, meets_cons, holds_three, wire_reads]
        exact ⟨(a v).1, (a v).2, meets_nil⟩
    have gates : Meets ((fins n).bind (gateRules V E c)) (join x h) ↔ ∀ k,
        (part h c (some (.value k)) = false ∨ part h c (some (.left k)) = false ∨
          part h c (some (.right k)) = false) ∧
        (part h c none = false ∨ part h c (some (.value k)) = true ∨
          part h c (some (.left k)) = true) ∧
        (part h c none = false ∨ part h c (some (.value k)) = true ∨
          part h c (some (.right k)) = true) ∧
        (part h c none = false ∨
          part h c (some (.left k)) = reads (fun i => part h c (some i)) (E.left k)) ∧
        (part h c none = false ∨
          part h c (some (.right k)) = reads (fun i => part h c (some i)) (E.right k)) := by
      rw [meets_bind]
      constructor
      · intro a k
        have b := a k (fins_complete n k)
        simp only [gateRules, meets_cons, meets_append, meets_orEqual, holds_three,
          wire_reads] at b
        exact b
      · intro a k _
        simp only [gateRules, meets_cons, meets_append, meets_orEqual, holds_three, wire_reads]
        exact a k
    unfold sheetRules
    rw [meets_cons, meets_append, bits, gates, holds_three]
    simp only [wire_reads]
    constructor
    · intro ⟨h1, h2, h3⟩
      have h1' : part h c none = false ∨ part h c none = false ∨
        reads (fun i => part h c (some i)) out = true := h1
      have mild : Mild fun i => part h c (some i) := by
        intro k a b e
        have a : part h c (some (.value k)) = true := a
        have b : part h c (some (.left k)) = true := b
        have e : part h c (some (.right k)) = true := e
        have := (h3 k).1
        rw [a, b, e] at this
        simp at this
      refine ⟨mild, fun on => ?_⟩
      refine ⟨mild, fun k => by_switch.1 (h3 k).2.1 on, fun k => by_switch.1 (h3 k).2.2.1 on,
        fun k => by_switch.1 (h3 k).2.2.2.1 on, fun k => by_switch.1 (h3 k).2.2.2.2 on,
        by_switch.1 (by_switch.1 h1' on) on, fun v => by_switch.1 (by_switch.1 (h2 v).1 on),
        fun v => by_switch.1 (by_switch.1 (h2 v).2 on)⟩
    · intro ⟨mild, good⟩
      refine ⟨by_switch.2 fun on => Or.inr (good on).yes, fun v => ⟨by_switch.2 fun on =>
        by_switch.2 ((good on).low v), by_switch.2 fun on => by_switch.2 ((good on).high v)⟩,
        fun k => ⟨?_, by_switch.2 fun on => (good on).one k, by_switch.2 fun on => (good on).two k,
          by_switch.2 fun on => (good on).first k, by_switch.2 fun on => (good on).second k⟩⟩
      have m : part h c (some (.value k)) = true → part h c (some (.left k)) = true →
        part h c (some (.right k)) = true → False := mild k
      revert m
      cases part h c (some (.value k)) <;> cases part h c (some (.left k)) <;>
        cases part h c (some (.right k)) <;> simp
  unfold sheets
  rw [meets_cons, holds_three, meets_bind]
  constructor
  · intro ⟨a, b⟩
    refine ⟨?_, fun c => (one c).1 (b c (fins_complete 3 c))⟩
    rcases a with a | a | a
    · exact ⟨0, a⟩
    · exact ⟨1, a⟩
    · exact ⟨2, a⟩
  · intro ⟨⟨c, a⟩, b⟩
    refine ⟨?_, fun c _ => (one c).2 (b c)⟩
    match c, a with
    | 0, a => exact Or.inl a
    | 1, a => exact Or.inr (Or.inl a)
    | 2, a => exact Or.inr (Or.inr a)

end Leaf

/-! ### A circuit for the sheet -/

section Circuit

variable {J : Type} {n g : Nat}

/-- A wire of a longer circuit is an old wire or the last gate. -/
theorem old_or_last (w : J ⊕ Fin (g + 1)) : (∃ u, w = up u) ∨ w = .inr (Fin.last g) := by
  cases w with
  | inl j => exact Or.inl ⟨.inl j, rfl⟩
  | inr k =>
    by_cases h : k.val < g
    · exact Or.inl ⟨.inr ⟨k.val, h⟩, rfl⟩
    · exact Or.inr (congrArg Sum.inr (Fin.ext (by have := k.isLt; show k.val = g; omega)))

/-- A circuit can read wires of another circuit in place of its inputs. -/
theorem plug (f : V → (J → Bool) → Bool) : ∀ {g : Nat} (C : Gates V g) {n : Nat} (D : Gates J n),
    (∀ v, D.Has (f v)) → ∃ (n' : Nat) (D' : Gates J n'), n' = n + g ∧ (∀ e, D.Has e → D'.Has e) ∧
      ∀ w, D'.Has fun z => join (fun v => f v z) (C.value fun v => f v z) w
  | 0, .none, n, D, h => ⟨n, D, rfl, fun _ h => h, fun w => by
      cases w with
      | inl v => exact h v
      | inr k => exact k.elim0⟩
  | g + 1, .add C a b, n, D, h => by
    obtain ⟨n1, D1, e1, k1, all⟩ := plug f C D h
    obtain ⟨D2, k2, new⟩ := grow D1 (all a) (all b)
    refine ⟨n1 + 1, D2, by omega, fun e he => k2 _ (k1 _ he), fun w => ?_⟩
    rcases old_or_last w with ⟨u, e⟩ | e
    · refine Eq.mp (congrArg D2.Has (funext fun z => ?_)) (k2 _ (all u))
      rw [e, join_up, value_up]
    · refine Eq.mp (congrArg D2.Has (funext fun z => ?_)) new
      rw [e]
      exact (value_new C a b _).symm

/-- All are off. -/
def dark : List V → (V → Bool) → Bool
  | [], _ => true
  | v :: l, x => !x v && dark l x

/-- At most one is on. -/
def few : List V → (V → Bool) → Bool
  | [], _ => true
  | v :: l, x => bif x v then dark l x else few l x

theorem dark_iff : ∀ (l : List V) (x : V → Bool),
    dark l x = true ↔ ∀ v, v ∈ l → x v = false
  | [], _ => ⟨fun _ _ h => absurd h (List.not_mem_nil _), fun _ => rfl⟩
  | v :: l, x => by
    have e : dark (v :: l) x = true ↔ x v = false ∧ dark l x = true := by
      show (!x v && dark l x) = true ↔ _
      cases x v <;> simp
    rw [e, dark_iff l x]
    constructor
    · intro ⟨a, b⟩ u hu
      rcases List.mem_cons.1 hu with h | h
      · exact h ▸ a
      · exact b u h
    · intro a
      exact ⟨a v (List.mem_cons_self _ _), fun u hu => a u (List.mem_cons_of_mem _ hu)⟩

/-- If at most one is on, then all that are on are the same. -/
theorem few_same : ∀ (l : List V) {x : V → Bool}, few l x = true → ∀ u v, u ∈ l → v ∈ l →
    x u = true → x v = true → u = v
  | [], _, _, _, _, h, _, _, _ => absurd h (List.not_mem_nil _)
  | a :: l, x, h, u, v, hu, hv, xu, xv => by
    have h : (bif x a then dark l x else few l x) = true := h
    cases xa : x a with
    | true =>
      rw [xa, cond_true, dark_iff] at h
      have at_a : ∀ w, w ∈ a :: l → x w = true → w = a := by
        intro w hw xw
        rcases List.mem_cons.1 hw with e | e
        · exact e
        · rw [h w e] at xw
          exact Bool.noConfusion xw
      rw [at_a u hu xu, at_a v hv xv]
    | false =>
      rw [xa, cond_false] at h
      have in_l : ∀ w, w ∈ a :: l → x w = true → w ∈ l := by
        intro w hw xw
        rcases List.mem_cons.1 hw with e | e
        · rw [e, xa] at xw
          exact Bool.noConfusion xw
        · exact e
      exact few_same l h u v (in_l u hu xu) (in_l v hv xv) xu xv

/-- If any two places that are on are the same, then at most one is on. Here the list names every
place once. -/
theorem few_of : ∀ (l : List V) {x : V → Bool}, l.Nodup →
    (∀ u v, x u = true → x v = true → u = v) → few l x = true
  | [], _, _, _ => rfl
  | a :: l, x, nd, h => by
    show (bif x a then dark l x else few l x) = true
    have nd := List.nodup_cons.1 nd
    cases xa : x a with
    | true =>
      rw [cond_true, dark_iff]
      intro v hv
      cases xv : x v with
      | false => rfl
      | true => exact absurd (h a v xa xv ▸ hv) nd.1
    | false => exact few_of l nd.2 h

/-- Six gates for every place tell whether at most one place is on. -/
theorem few_circuit (f : V → (J → Bool) → Bool) : ∀ (l : List V) {n : Nat} (D : Gates J n),
    (∀ v, D.Has (f v)) → D.Has (fun _ => true) →
    ∃ (n' : Nat) (D' : Gates J n'), n' = n + 6 * l.length ∧ (∀ e, D.Has e → D'.Has e) ∧
      (D'.Has fun z => dark l fun v => f v z) ∧ D'.Has fun z => few l fun v => f v z
  | [], n, D, _, t => ⟨n, D, rfl, fun _ h => h, t, t⟩
  | v :: l, n, D, h, t => by
    obtain ⟨n1, D0, e0, k0, n0, m0⟩ := few_circuit f l D h t
    have hx := k0 _ (h v)
    obtain ⟨D1, k1, n1⟩ := grow D0 hx hx
    obtain ⟨D2, k2, n2⟩ := grow D1 n1 (k1 _ n0)
    obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
    obtain ⟨D4, k4, n4⟩ := grow D3 (k3 _ (k2 _ (k1 _ hx))) (k3 _ (k2 _ (k1 _ n0)))
    obtain ⟨D5, k5, n5⟩ := grow D4 (k4 _ (k3 _ (k2 _ n1))) (k4 _ (k3 _ (k2 _ (k1 _ m0))))
    obtain ⟨D6, k6, n6⟩ := grow D5 (k5 _ n4) n5
    refine ⟨_, D6, by rw [List.length_cons]; omega,
      fun e he => k6 _ (k5 _ (k4 _ (k3 _ (k2 _ (k1 _ (k0 _ he)))))), ?_, ?_⟩
    · refine Eq.mp (congrArg D6.Has (funext fun z => ?_)) (k6 _ (k5 _ (k4 _ n3)))
      show _ = (!f v z && dark l _)
      cases f v z <;> cases dark l (fun q => f q z) <;> rfl
    · refine Eq.mp (congrArg D6.Has (funext fun z => ?_)) n6
      show _ = bif f v z then dark l _ else few l _
      cases f v z <;> cases dark l (fun q => f q z) <;> cases few l (fun q => f q z) <;> rfl

/-- Nine gates for every place compare the two pictures on the sheet: on in both, on in the first
only, on in the second only, on in one of them. -/
theorem compare_circuit : ∀ (l : List V) {n : Nat} (D : Gates (Bool × V) n),
    ∃ (n' : Nat) (D' : Gates (Bool × V) n'), n' = n + 9 * l.length ∧ (∀ e, D.Has e → D'.Has e) ∧
      ∀ v, v ∈ l → (D'.Has fun z => z (false, v) && z (true, v)) ∧
        (D'.Has fun z => z (false, v) && !z (true, v)) ∧
        (D'.Has fun z => !z (false, v) && z (true, v)) ∧
        D'.Has fun z => z (false, v) || z (true, v)
  | [], n, D => ⟨n, D, rfl, fun _ h => h, fun _ h => absurd h (List.not_mem_nil _)⟩
  | v :: l, n, D => by
    obtain ⟨n1, D0, e0, k0, all⟩ := compare_circuit l D
    have hx := has_input D0 (false, v)
    have hy := has_input D0 (true, v)
    obtain ⟨D1, k1, n1⟩ := grow D0 hx hy
    obtain ⟨D2, k2, n2⟩ := grow D1 n1 n1
    obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ (k1 _ hx)) (k2 _ n1)
    obtain ⟨D4, k4, n4⟩ := grow D3 n3 n3
    obtain ⟨D5, k5, n5⟩ := grow D4 (k4 _ (k3 _ (k2 _ (k1 _ hy)))) (k4 _ (k3 _ (k2 _ n1)))
    obtain ⟨D6, k6, n6⟩ := grow D5 n5 n5
    obtain ⟨D7, k7, n7⟩ := grow D6 (k6 _ (k5 _ (k4 _ n3))) (k6 _ n5)
    obtain ⟨D8, k8, n8⟩ := grow D7 n7 n7
    obtain ⟨D9, k9, n9⟩ := grow D8 n8 (k8 _ (k7 _ (k6 _ (k5 _ (k4 _ (k3 _ (k2 _ n1)))))))
    have up8 : ∀ e, D2.Has e → D9.Has e := fun e he =>
      k9 _ (k8 _ (k7 _ (k6 _ (k5 _ (k4 _ (k3 _ he))))))
    have keep : ∀ e, D0.Has e → D9.Has e := fun e he => up8 _ (k2 _ (k1 _ he))
    refine ⟨_, D9, by rw [List.length_cons]; omega, fun e he => keep _ (k0 _ he), fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with e | e
    · subst e
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine Eq.mp (congrArg D9.Has (funext fun z => ?_)) (up8 _ n2)
        cases z (false, u) <;> cases z (true, u) <;> rfl
      · refine Eq.mp (congrArg D9.Has (funext fun z => ?_)) (k9 _ (k8 _ (k7 _ (k6 _ (k5 _ n4)))))
        cases z (false, u) <;> cases z (true, u) <;> rfl
      · refine Eq.mp (congrArg D9.Has (funext fun z => ?_)) (k9 _ (k8 _ (k7 _ n6)))
        cases z (false, u) <;> cases z (true, u) <;> rfl
      · refine Eq.mp (congrArg D9.Has (funext fun z => ?_)) n9
        cases z (false, u) <;> cases z (true, u) <;> rfl
    · have a := all u e
      exact ⟨keep _ a.1, keep _ a.2.1, keep _ a.2.2.1, keep _ a.2.2.2⟩

/-- The pictures `a` and `b` have at most one place that is on in `a` only and at most one that is
on in `b` only, and the four pictures between them are legal. -/
def Corners (R : (V → Bool) → Bool) (l : List V) (a b : V → Bool) : Bool :=
  (few l (fun v => a v && !b v) && few l (fun v => !a v && b v)) &&
    ((R a && R b) && (R (fun v => a v && b v) && R fun v => a v || b v))

/-- The circuit of the sheet. Four copies of the circuit for the legal positions, 21 gates for every
visible piece, and 13 more. -/
theorem corner_circuit [Listed V] (C : Gates V g) (out : V ⊕ Fin g) :
    ∃ (n : Nat) (E : Gates (Bool × V) n) (yes : (Bool × V) ⊕ Fin n)
      (lo hi : V → (Bool × V) ⊕ Fin n), n = 4 * g + 21 * size V + 13 ∧
      (∀ z, join z (E.value z) yes = Corners (fun x => join x (C.value x) out) Listed.all
        (fun v => z (false, v)) (fun v => z (true, v))) ∧
      (∀ v z, join z (E.value z) (lo v) = (z (false, v) && z (true, v))) ∧
      ∀ v z, join z (E.value z) (hi v) = (z (false, v) || z (true, v)) := by
  obtain ⟨n1, D1, e1, k1, all⟩ := compare_circuit (Listed.all : List V) Gates.none
  have all := fun v => all v (Listed.complete v)
  obtain ⟨n2, D2, e2, k2, r1⟩ := plug (fun v z => z (false, v)) C D1 fun v => has_input D1 _
  have r1 := r1 out
  obtain ⟨n3, D3, e3, k3, r2⟩ := plug (fun v z => z (true, v)) C D2 fun v => has_input D2 _
  have r2 := r2 out
  obtain ⟨n4, D4, e4, k4, r3⟩ := plug (fun v z => z (false, v) && z (true, v)) C D3
    fun v => k3 _ (k2 _ (all v).1)
  have r3 := r3 out
  obtain ⟨n5, D5, e5, k5, r4⟩ := plug (fun v z => z (false, v) || z (true, v)) C D4
    fun v => k4 _ (k3 _ (k2 _ (all v).2.2.2))
  have r4 := r4 out
  have u5 : ∀ e, D1.Has e → D5.Has e := fun e he => k5 _ (k4 _ (k3 _ (k2 _ he)))
  obtain ⟨D6, k6, t, _⟩ := constants D5 r4
  obtain ⟨n7, D7, e7, k7, _, f1⟩ := few_circuit (fun v z => z (false, v) && !z (true, v))
    Listed.all D6 (fun v => k6 _ (u5 _ (all v).2.1)) t
  obtain ⟨n8, D8, e8, k8, _, f2⟩ := few_circuit (fun v z => !z (false, v) && z (true, v))
    Listed.all D7 (fun v => k7 _ (k6 _ (u5 _ (all v).2.2.1))) (k7 _ t)
  have u8 : ∀ e, D5.Has e → D8.Has e := fun e he => k8 _ (k7 _ (k6 _ he))
  obtain ⟨A1, j1, a1⟩ := both D8 (k8 _ f1) f2
  obtain ⟨A2, j2, a2⟩ := both A1 (j1 _ (u8 _ (k5 _ (k4 _ (k3 _ r1)))))
    (j1 _ (u8 _ (k5 _ (k4 _ r2))))
  obtain ⟨A3, j3, a3⟩ := both A2 (j2 _ (j1 _ (u8 _ (k5 _ r3)))) (j2 _ (j1 _ (u8 _ r4)))
  obtain ⟨A4, j4, a4⟩ := both A3 (j3 _ a2) a3
  obtain ⟨A5, j5, a5⟩ := both A4 (j4 _ (j3 _ (j2 _ a1))) a4
  have last : ∀ e, D1.Has e → A5.Has e := fun e he =>
    j5 _ (j4 _ (j3 _ (j2 _ (j1 _ (u8 _ (u5 _ he))))))
  obtain ⟨yes, hy⟩ := a5
  have lows := fun v => last _ (all v).1
  have highs := fun v => last _ (all v).2.2.2
  refine ⟨_, A5, yes, fun v => Classical.choose (lows v), fun v => Classical.choose (highs v),
    ?_, hy, fun v => Classical.choose_spec (lows v), fun v => Classical.choose_spec (highs v)⟩
  have s : (Listed.all : List V).length = size V := rfl
  rw [s] at e1 e7 e8
  omega

end Circuit

/-! ### The second part: one visible plate moves at a time -/

section Final

theorem mem_map_of {A B : Type} (f : A → B) {l : List A} {a : A} (h : a ∈ l) : f a ∈ l.map f :=
  List.mem_map.2 ⟨a, h, rfl⟩

instance [Listed J] : Listed (Leaf J n) where
  all := Listed.all.map .input ++ ((fins n).map .value ++ ((fins n).map .left ++
    (fins n).map .right))
  complete i := by
    cases i with
    | input j => exact List.mem_append.2 (Or.inl (mem_map_of _ (Listed.complete j)))
    | value k => exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl
        (mem_map_of _ (fins_complete n k)))))
    | left k => exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
        (Or.inl (mem_map_of _ (fins_complete n k)))))))
    | right k => exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
        (Or.inr (mem_map_of _ (fins_complete n k)))))))

theorem size_leaf [Listed J] : size (Leaf J n) = size J + 3 * n := by
  show (Listed.all.map _ ++ _ : List (Leaf J n)).length = _
  simp only [List.length_append, List.length_map, fins_length]
  show size J + _ = _
  omega

instance [Listed V] : Listed (Bool × V) where
  all := Listed.all.map (fun v => (false, v)) ++ Listed.all.map fun v => (true, v)
  complete i := by
    obtain ⟨b, v⟩ := i
    cases b
    · exact List.mem_append.2 (Or.inl (mem_map_of _ (Listed.complete v)))
    · exact List.mem_append.2 (Or.inr (mem_map_of _ (Listed.complete v)))

theorem size_two [Listed V] : size (Bool × V) = 2 * size V := by
  show (Listed.all.map _ ++ _ : List (Bool × V)).length = _
  simp only [List.length_append, List.length_map]
  show size V + size V = _
  omega

instance [Listed D] : Listed (Fin 3 × Option D) where
  all := (fins 3).bind fun c => (c, none) :: Listed.all.map fun i => (c, some i)
  complete i := by
    obtain ⟨c, i⟩ := i
    refine List.mem_bind.2 ⟨c, fins_complete 3 c, ?_⟩
    cases i with
    | none => exact List.mem_cons_self _ _
    | some i => exact List.mem_cons_of_mem _ (mem_map_of _ (Listed.complete i))

theorem size_three [Listed D] : size (Fin 3 × Option D) = 3 * size D + 3 := by
  have a := length_bind (f := fun c : Fin 3 => ((c, none) :: Listed.all.map fun i => (c, some i) :
    List (Fin 3 × Option D))) (n := size D + 1) (fins 3) fun _ => by
      rw [List.length_cons, List.length_map]
      rfl
  rw [fins_length] at a
  have b : size (Fin 3 × Option D) = (size D + 1) * 3 := a
  omega

variable {g n : Nat} {R : (V → Bool) → Bool}

/-- If `x` lies between the two pictures on a sheet that says yes, then `x` is one of the four
corners. -/
theorem between [Listed V] {a b x : V → Bool} (yes : Corners R Listed.all a b = true)
    (low : ∀ v, (a v && b v) = true → x v = true) (high : ∀ v, x v = true → (a v || b v) = true) :
    R x = true := by
  unfold Corners at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨fa, fb⟩, ⟨ra, rb⟩, ⟨rl, rh⟩⟩ := yes
  -- At most one place is on in `f`. So `x` is constant on these places.
  have flat : ∀ f : V → Bool, few Listed.all f = true →
      (∀ v, f v = true → x v = true) ∨ ∀ v, f v = true → x v = false := by
    intro f hf
    by_cases e : ∃ v, f v = true ∧ x v = true
    · obtain ⟨v, fv, xv⟩ := e
      exact Or.inl fun u fu => few_same _ hf v u (Listed.complete v) (Listed.complete u) fv fu ▸ xv
    · refine Or.inr fun v fv => ?_
      cases xv : x v with
      | false => rfl
      | true => exact absurd ⟨v, fv, xv⟩ e
  rcases flat _ fa with p | p <;> rcases flat _ fb with q | q
  · have e : x = fun v => a v || b v := by
      funext v
      have h1 := low v
      have h2 := high v
      have h3 := p v
      have h4 := q v
      revert h1 h2 h3 h4
      cases x v <;> cases a v <;> cases b v <;> simp
    rw [e]; exact rh
  · have e : x = a := by
      funext v
      have h1 := low v
      have h2 := high v
      have h3 := p v
      have h4 := q v
      revert h1 h2 h3 h4
      cases x v <;> cases a v <;> cases b v <;> simp
    rw [e]; exact ra
  · have e : x = b := by
      funext v
      have h1 := low v
      have h2 := high v
      have h3 := p v
      have h4 := q v
      revert h1 h2 h3 h4
      cases x v <;> cases a v <;> cases b v <;> simp
    rw [e]; exact rb
  · have e : x = fun v => a v && b v := by
      funext v
      have h1 := low v
      have h2 := high v
      have h3 := p v
      have h4 := q v
      revert h1 h2 h3 h4
      cases x v <;> cases a v <;> cases b v <;> simp
    rw [e]; exact rl

/-- Two pictures that differ at one place in each direction can stand on a sheet. -/
theorem corners_of [Listed V] (nodup : (Listed.all : List V).Nodup) {a b : V → Bool} (i j : V)
    (ha : ∀ v, a v = true → b v = false → v = i) (hb : ∀ v, a v = false → b v = true → v = j)
    (ra : R a = true) (rb : R b = true) (rl : (R fun v => a v && b v) = true)
    (rh : (R fun v => a v || b v) = true) : Corners R Listed.all a b = true := by
  have fa : few Listed.all (fun v => a v && !b v) = true := by
    have one : ∀ v, (a v && !b v) = true → v = i := by
      intro v h
      have := ha v
      revert h this
      cases a v <;> cases b v <;> simp
    exact few_of _ nodup fun u v hu hv => (one u hu).trans (one v hv).symm
  have fb : few Listed.all (fun v => !a v && b v) = true := by
    have one : ∀ v, (!a v && b v) = true → v = j := by
      intro v h
      have := hb v
      revert h this
      cases a v <;> cases b v <;> simp
    exact few_of _ nodup fun u v hu hv => (one u hu).trans (one v hv).symm
  unfold Corners
  rw [fa, fb, ra, rb, rl, rh]
  rfl

/-- The same when the two other corners are given. -/
theorem corners_with [Listed V] (nodup : (Listed.all : List V).Nodup) {a b c e : V → Bool} (i j : V)
    (ha : ∀ v, a v = true → b v = false → v = i) (hb : ∀ v, a v = false → b v = true → v = j)
    (low : ∀ v, c v = (a v && b v)) (high : ∀ v, e v = (a v || b v))
    (ra : R a = true) (rb : R b = true) (rc : R c = true) (re : R e = true) :
    Corners R Listed.all a b = true :=
  corners_of nodup i j ha hb ra rb ((funext low : c = _) ▸ rc) ((funext high : e = _) ▸ re)

theorem is_not {a b : Bool} (h : b ≠ a) : b = !a := by
  revert h
  cases a <;> cases b <;> simp

/-- The four corners of a legal square lie between two pictures that can stand on a sheet. -/
theorem square_corners [Listed V] (nodup : (Listed.all : List V).Nodup) {x y z u : V → Bool}
    {i j : V} (ne : i ≠ j) (hx : R x = true) (hy : R y = true) (hz : R z = true) (hu : R u = true)
    (f : LoopsKept.Flip i x y) (f' : LoopsKept.Flip j y z) (k : LoopsKept.Flip j x u) :
    ∃ a b, Corners R Listed.all a b = true ∧ ∀ w, (w = x ∨ w = y ∨ w = z ∨ w = u) →
      (∀ v, (a v && b v) = true → w v = true) ∧ ∀ v, w v = true → (a v || b v) = true := by
  have yi := is_not f.1
  have yj := f.2 j fun e => ne e.symm
  have zj := is_not f'.1
  have zi := f'.2 i ne
  have uj := is_not k.1
  have ui := k.2 i ne
  rw [yi] at zi
  rw [yj] at zj
  have yr : ∀ v, v ≠ i → v ≠ j → y v = x v := fun v h _ => f.2 v h
  have ur : ∀ v, v ≠ i → v ≠ j → u v = x v := fun v _ h => k.2 v h
  have zr : ∀ v, v ≠ i → v ≠ j → z v = x v := fun v h h' => (f'.2 v h').trans (f.2 v h)
  have all : ∀ {p : V → Prop}, p i → p j → (∀ v, v ≠ i → v ≠ j → p v) → ∀ v, p v := by
    intro p pi pj pr v
    by_cases e : v = i
    · exact e ▸ pi
    · by_cases e' : v = j
      · exact e' ▸ pj
      · exact pr v e e'
  cases xi : x i <;> cases xj : x j <;> rw [xi] at yi zi ui <;> rw [xj] at yj zj uj
  · refine ⟨y, u, corners_with (c := x) (e := z) nodup i j ?_ ?_ ?_ ?_ hy hu hx hz, ?_⟩
    any_goals intro w hw; rcases hw with hw | hw | hw | hw <;> rw [hw] <;> constructor
    all_goals
      refine all ?_ ?_ fun v h h' => ?_
      · simp [*]
      · simp [*]
      · simp only [yr v h h', zr v h h', ur v h h']
        cases x v <;> simp
  · refine ⟨z, x, corners_with (c := u) (e := y) nodup i j ?_ ?_ ?_ ?_ hz hx hu hy, ?_⟩
    any_goals intro w hw; rcases hw with hw | hw | hw | hw <;> rw [hw] <;> constructor
    all_goals
      refine all ?_ ?_ fun v h h' => ?_
      · simp [*]
      · simp [*]
      · simp only [yr v h h', zr v h h', ur v h h']
        cases x v <;> simp
  · refine ⟨x, z, corners_with (c := y) (e := u) nodup i j ?_ ?_ ?_ ?_ hx hz hy hu, ?_⟩
    any_goals intro w hw; rcases hw with hw | hw | hw | hw <;> rw [hw] <;> constructor
    all_goals
      refine all ?_ ?_ fun v h h' => ?_
      · simp [*]
      · simp [*]
      · simp only [yr v h h', zr v h h', ur v h h']
        cases x v <;> simp
  · refine ⟨u, y, corners_with (c := z) (e := x) nodup i j ?_ ?_ ?_ ?_ hu hy hz hx, ?_⟩
    any_goals intro w hw; rcases hw with hw | hw | hw | hw <;> rw [hw] <;> constructor
    all_goals
      refine all ?_ ?_ fun v h h' => ?_
      · simp [*]
      · simp [*]
      · simp only [yr v h h', zr v h h', ur v h h']
        cases x v <;> simp

/-- Both ends of a legal move lie between two pictures that can stand on a sheet. -/
theorem edge_corners [Listed V] (nodup : (Listed.all : List V).Nodup) {x y : V → Bool} {i : V}
    (hx : R x = true) (hy : R y = true) (f : LoopsKept.Flip i x y) :
    Corners R Listed.all x y = true := by
  have yi := is_not f.1
  have out : ∀ v, x v ≠ y v → v = i := fun v h =>
    Classical.byContradiction fun e => h (f.2 v e).symm
  have ha : ∀ v, x v = true → y v = false → v = i := fun v a b => out v (by rw [a, b]; simp)
  have hb : ∀ v, x v = false → y v = true → v = i := fun v a b => out v (by rw [a, b]; simp)
  have at_i : ∀ v, v ≠ i → y v = x v := f.2
  cases xi : x i
  · refine corners_with (c := x) (e := y) nodup i i ha hb ?_ ?_ hx hy hx hy <;>
    · intro v
      by_cases e : v = i
      · subst e; simp [xi, yi]
      · simp [at_i v e]
  · refine corners_with (c := y) (e := x) nodup i i ha hb ?_ ?_ hx hy hy hx <;>
    · intro v
      by_cases e : v = i
      · subst e; simp [xi, yi]
      · simp [at_i v e]

/-- A legal picture can stand on a sheet twice. -/
theorem still_corners [Listed V] (nodup : (Listed.all : List V).Nodup) {x : V → Bool}
    (hx : R x = true) : Corners R Listed.all x x = true := by
  have e1 : (fun v => x v && x v) = x := funext fun v => by cases x v <;> rfl
  have e2 : (fun v => x v || x v) = x := funext fun v => by cases x v <;> rfl
  have f1 : few Listed.all (fun v => x v && !x v) = true :=
    few_of _ nodup fun u _ h => by revert h; cases x u <;> simp
  have f2 : few Listed.all (fun v => !x v && x v) = true :=
    few_of _ nodup fun u _ h => by revert h; cases x u <;> simp
  unfold Corners
  rw [e1, e2, f1, f2, hx]
  rfl

theorem sheets_no_empty [Listed V] {J : Type} {E : Gates J n} {out : J ⊕ Fin n}
    {lo hi : V → J ⊕ Fin n} : ∀ c, c ∈ sheets E out lo hi → c ≠ [] := by
  intro c hc e
  subst e
  unfold sheets sheetRules at hc
  rcases List.mem_cons.1 hc with h | h
  · exact List.noConfusion h
  obtain ⟨k, _, h⟩ := List.mem_bind.1 h
  rcases List.mem_cons.1 h with h | h
  · exact List.noConfusion h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
    simp [viewRules] at h
  · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
    simp [gateRules, orEqual] at h

/-- **Every circuit for the legal positions becomes a short list of short rules with the same
solutions and the same loops.** The visible pieces are `V`, each named once, and one of them moves
at a time. A circuit of `g` NAND gates tells which positions are legal. Then there are `36 g + 195
size V + 120` hidden pieces and `84 g + 447 size V + 277` rules that name at most three pieces each.
The visible pieces of this machine have the same solutions and the same loops as the puzzle. -/
theorem circuit_rules [Listed V] (nodup : (Listed.all : List V).Nodup) (C : Gates V g)
    (out : V ⊕ Fin g) :
    ∃ (H : Type) (_ : Listed H) (F : List (Rule (V ⊕ H))), Short F ∧ (∀ c, c ∈ F → c ≠ []) ∧
      size H = 36 * g + 195 * size V + 120 ∧ F.length = 84 * g + 447 * size V + 277 ∧
      LoopsKept.SameLoops Sum.inl (fun x => join x (C.value x) out = true) (Meets F) := by
  obtain ⟨n, E, yes, lo, hi, count, hyes, hlo, hhi⟩ := corner_circuit C out
  have good : ∀ (a b x : V → Bool),
      Corners (fun x => join x (C.value x) out) Listed.all a b = true →
      (∀ v, (a v && b v) = true → x v = true) → (∀ v, x v = true → (a v || b v) = true) →
      Runs E yes lo hi x (fillIn E fun j => bif j.1 then b j.2 else a j.2) := by
    intro a b x c low high
    refine fillIn_runs ?_ ?_ ?_
    · rw [hyes]; exact c
    · intro v h
      rw [hlo] at h
      exact low v h
    · intro v h
      rw [hhi]
      exact high v h
  have A := three_sheets (Good := Runs E yes lo hi) mild_down
    (R := fun x => join x (C.value x) out = true) (fun _ _ r => r.never)
    (fun x d r => by
      have y := r.yes
      have l := r.low
      have h := r.high
      rw [r.values] at y l h
      simp only [hyes, hlo, hhi] at y l h
      exact between (R := fun x => join x (C.value x) out) y l h)
    (fun x hx => ⟨_, good x x x (still_corners nodup hx) (fun v => by cases x v <;> simp)
      fun v => by cases x v <;> simp⟩)
    (fun x y hx hy ⟨i, m⟩ =>
      ⟨_, good x y x (edge_corners nodup hx hy m) (fun v => by cases x v <;> simp)
        (fun v => by cases x v <;> simp),
        good x y y (edge_corners nodup hx hy m) (fun v => by cases y v <;> simp)
        fun v => by cases y v <;> simp⟩)
    (fun x y z u i j ne hx hy hz hu f f' k _ => by
      obtain ⟨a, b, c, all⟩ := square_corners
        (R := fun x => join x (C.value x) out) nodup ne hx hy hz hu f f' k
      have at_x := all x (Or.inl rfl)
      have at_y := all y (Or.inr (Or.inl rfl))
      have at_z := all z (Or.inr (Or.inr (Or.inl rfl)))
      have at_u := all u (Or.inr (Or.inr (Or.inr rfl)))
      exact ⟨_, good a b x c at_x.1 at_x.2, good a b y c at_y.1 at_y.2,
        good a b z c at_z.1 at_z.2, good a b u c at_u.1 at_u.2⟩)
  have e1 : LoopsKept.Full (fun x => Trust Mild (Runs E yes lo hi x)) =
      Meets (sheets E yes lo hi) := by
    funext s
    have j : join (LoopsKept.look .inl s) (LoopsKept.look .inr s) = s := by
      funext i
      cases i <;> rfl
    have h := sheets_iff (E := E) (out := yes) (lo := lo) (hi := hi)
      (LoopsKept.look .inl s) (LoopsKept.look .inr s)
    rw [j] at h
    exact propext h.symm
  rw [e1] at A
  refine ⟨Fin 3 × Option (Leaf (Bool × V) n), inferInstance, sheets E yes lo hi, sheets_short,
    sheets_no_empty, ?_, ?_, A⟩
  · rw [size_three, size_leaf, size_two, count]; omega
  · rw [sheets_count, count]; omega

/-- **Every circuit for the legal positions becomes a machine of plates and rods with the same
solutions and the same loops.** The visible plates are `V`, each named once, and one of them moves
at a time. A circuit of `g` NAND gates tells which positions are legal. Then there is a machine with
`36 g + 195 size V + 120` hidden plates and `84 g + 447 size V + 277` rods. Every contact is between
one plate and one rod, and each rod touches at most three plates. The machine shows exactly the
legal positions. Every solution can be played with exactly its moves between any two states of the
machine that show its ends. Two plays with the same ends deform into each other exactly when the
solutions that they show do. In the puzzle two moves of different plates may be done in the other
order when all four positions are legal. -/
theorem circuit_keeps_loops [Listed V] (nodup : (Listed.all : List V).Nodup) (C : Gates V g)
    (out : V ⊕ Fin g) :
    ∃ (H Q : Type) (_ : Listed H) (_ : Listed Q)
      (fits : V ⊕ H → Q → Bool → Bool → Bool → Prop), Slim fits ∧
      size H = 36 * g + 195 * size V + 120 ∧ size Q = 84 * g + 447 * size V + 277 ∧
      LoopsKept.SameLoops (fun v => .inl (.inl v)) (fun x => join x (C.value x) out = true)
        (Machine fits) := by
  obtain ⟨H, lh, F, short, ne, count, len, A⟩ := circuit_rules nodup C out
  obtain ⟨fits, slim, B⟩ := short_rules_keep_loops F short ne
  exact ⟨H, Fin F.length, lh, inferInstance, fits, slim, count, by rw [size_fin, len], A.comp B⟩

theorem fins_nodup : ∀ n : Nat, (fins n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero j e
    · exact List.Pairwise.map Fin.succ (fun _ _ ne e => ne (Fin.succ_inj.1 e)) (fins_nodup n)

/-- The same for `n` visible plates with the numbers `0` to `n - 1`. -/
theorem bits_keep_loops (C : Gates (Fin n) g) (out : Fin n ⊕ Fin g) :
    ∃ (H Q : Type) (_ : Listed H) (_ : Listed Q)
      (fits : Fin n ⊕ H → Q → Bool → Bool → Bool → Prop), Slim fits ∧
      size H = 36 * g + 195 * n + 120 ∧ size Q = 84 * g + 447 * n + 277 ∧
      LoopsKept.SameLoops (fun v => .inl (.inl v)) (fun x => join x (C.value x) out = true)
        (Machine fits) := by
  have h := circuit_keeps_loops (V := Fin n) (fins_nodup n) C out
  rw [size_fin] at h
  exact h

end Final

end SmallLoops

#print axioms SmallLoops.small_rods
#print axioms SmallLoops.small_rods_pictures
#print axioms SmallLoops.one_box_rods
#print axioms SmallLoops.rods_iff_reversible
#print axioms SmallLoops.rods_for_rules
#print axioms SmallLoops.short_rules_keep_loops
#print axioms SmallLoops.copies_flat
#print axioms SmallLoops.three_sheets
#print axioms SmallLoops.circuit_rules
#print axioms SmallLoops.circuit_keeps_loops
#print axioms SmallLoops.bits_keep_loops
