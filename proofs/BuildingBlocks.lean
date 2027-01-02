/-!
Plates, two kinds of rods and one latch make every puzzle.

Prepend `PlatesOnRods.lean` and then `OneLatch.lean`.

What a puzzle player should take away. Every puzzle is a map. It has positions, and moves lead from
one position to another. A move may change many parts at once, and it may be one-way, as when a ball
drops into a hole. This file shows that four raw mechanisms are enough to build every finite map of
this sort as a closed box of loose solid blocks.

* A *plate* has two places, in and out.
* A *blocker* is a rod that touches two plates. They are never both in.
* A *three-way rod* touches three plates. At least one of them is in.
* One *latch* in all. The latch plate goes in at any time, and it comes out only while the button
  plate is in. It works like the buckle of a seat belt.

Reversible puzzles don't even need the latch. There plates and the two kinds of rods are enough.

What is proved:

* `kit_of_four`. Take any puzzle with at most N positions, where N is 3 or more. Its moves may be
  reversible or not. There is a closed box for it in which every rod is a blocker or a three-way
  rod, and no rod touches a plate twice. The box has 2 N^2 + 13 N - 16 solid parts, less one for
  every step that the puzzle allows. It shows every position. Between any two full arrangements
  there is a play that changes the shown position exactly k times if and only if the puzzle has a
  solution with k moves. The latch is the only house rule, and its exact form does not matter.
  Without it the same box is the same puzzle with every move made reversible. So the latch can be
  left out exactly when all moves are reversible.
* `parts_list`. The box has 8 N - 8 plates, N^2 + 2 N - 4 three-way rods and N^2 + 3 N - 4 blockers,
  less one blocker for every step that the puzzle allows.
* `blockers_are_the_map`. The plates stand in two rows with one plate for every position in each
  row. Take two different positions u and v. There is a blocker between the plate u on the left and
  the plate v on the right exactly when the puzzle has no move from u to v. All other rods are the
  same for all puzzles with N positions. So the blockers between the rows are the map, and one
  blocker less is one move more.
* `every_puzzle` and `every_reversible`. Every finite puzzle is such a box with the latch. Every
  finite reversible puzzle is such a box without any house rule.
* `reversible_iff`. A finite puzzle is a box of plates with these two kinds of rods and no house
  rule exactly when its moves are reversible.
* `turnstile_box`. An example. A turnstile with three positions that turns one way only is a box
  with 16 plates, 11 blockers, 11 three-way rods and one latch.
* `two_kinds`. The same for puzzles that are written with rules. Take M rules about m plates, the
  hidden ones included, where every rule names one to three plates and says that one of them is in
  the place that the rule names. Then 2 m plates and at most m + M rods of the two kinds are the
  same puzzle with the same lengths of solutions. Here a rod may touch a plate twice.
* `Plays.goals`. The box has a solution exactly when the puzzle has one, the shortest solutions are
  equally long, and the box has no dead ends of its own.

How the map becomes a box. While the latch is out the left row shows the position, and while it is
in the right row shows it. To move from u to v, put in v in the right row and take u out there. This
works when no blocker joins u on the left and v on the right. Then push the latch in, and the box
shows v. `OneLatch.lean` explains how the button brings both rows together again. In that file the
map is set by switch plates. Here the switches are fixed for good, and a rule with a fixed switch is
either always met or it is a blocker (`fixed_iff`, `fixed_plays`).

How two kinds of rods say everything. Some rules ask that a plate is out. So every plate gets a
*shadow*, a second plate that is joined to it by a blocker. The shadow can be in only while its
plate is out. Then a three-way rod that asks for the shadow to be in asks for the plate to be out.

Why the shadows never get in the way (`kit_faithful`). While the other plates rest, every shadow
whose plate is out can go in, and this breaks no rod. So any two settings of the shadows are joined.
Now let a plate a move, and let its rule hold before and after. Then some plate other than a meets
the rule before and after, because the rule doesn't name a in both places. Put in the shadows of all
plates that are out before and after. Then every rod is satisfied during the move.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean
satisfiability (2006, https://arxiv.org/abs/cs/0609072), Theorem 2.7, show that many small sets of
rules can express every set of legal positions in such a way that hidden parts never get in the way.
Their Definition 3.1 is what `Faithful` says here. Schwerdtfeger, A computational trichotomy for
connectivity of Boolean satisfiability (2013, https://arxiv.org/abs/1312.4524), corrects the
condition on the sets. The pair of a blocker and a three-way rod meets both versions of it. So for
reversible puzzles in which a move takes one plate to its other place, it follows from their theorem
that the two kinds are enough, when rods may also touch fixed walls. Hearn and Demaine,
PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic
constraint logic model of computation (2005, https://arxiv.org/abs/cs/0205005), build sliding block
puzzles from a few small gadgets in order to show that they are hard. Here no walls are needed, the
parts are counted, moves may change many parts at once and may be one-way, and the lengths of all
solutions are kept. A targeted search found no source for this. That is not a proof that none
exists.

What is not covered. That no kind of rod can be left out is not proved here. Two rods of the same
kind do the same job, but they are not the same piece of wood. Their arms sit where their plates
are, and the plates have matching holes. The latch is a house rule, and a spring, a pawl or the
weight of the plate has to do it in a real box. Parts slide in whole steps here, and free sliding
with the latch rule is not treated. Nothing turns, friction is not treated, and the slides between
two moves are not counted. The number of parts follows the number of positions. This is far too much
for a puzzle such as the Rubik's Cube. There `two_kinds` helps, because it starts from the rules of
a puzzle and not from its positions.
-/

namespace BuildingBlocks
open PlatesOnRods OneLatch

variable {V H I J K P : Type} {n : Nat}

/-! ### The two kinds of rods -/

/-- **The two kinds of rods.** A rod keeps one rule about the plates that it touches. A *blocker*
says that two plates are never both in. A *three-way rod* says that one of three plates is in. -/
inductive Kind : Rule I → Prop
  | blocker (a b : I) : Kind [(a, false), (b, false)]
  | three (a b c : I) : Kind [(a, true), (b, true), (c, true)]

/-- The rod touches different plates. -/
def Apart (c : Rule I) : Prop := (c.map Prod.fst).Nodup

/-! ### Hidden plates that never get in the way -/

/-- The machine `M` has the plates of `L` and some more plates. These four facts say that the new
plates change nothing about the puzzle. -/
structure Faithful (L : (I → Bool) → Prop) (M : (I → Bool) → (K → Bool) → Prop) : Prop where
  /-- The old plates stand as they may. -/
  fit : ∀ s h, M s h → L s
  /-- The old plates can stand in every way that they may. -/
  fill : ∀ s, L s → ∃ h, M s h
  /-- While the old plates rest, the new ones can go from every setting to every other one. -/
  joined : ∀ s h g, M s h → M s g → Play M s h 0 s g
  /-- When one old plate moves, some setting of the new ones fits before and after. -/
  shared : ∀ s t, L s → L t → OneMove s t → ∃ h, M s h ∧ M t h

section faithful

variable {L : (I → Bool) → Prop} {M : (I → Bool) → (K → Bool) → Prop} {s t : I → Bool}
  {h g : K → Bool} {k : Nat}

/-- The four facts make the machine the same puzzle. Compare `Faithful.same` of
`CompactMachine.lean`. -/
theorem Faithful.same (good : Faithful L M) : SamePuzzle L M := by
  have finish : ∀ {s t : I → Bool} {k : Nat}, Route L s k t → L t := by
    intro s t k r
    cases r <;> assumption
  refine ⟨fun x => ⟨good.fill x, fun ⟨h, a⟩ => good.fit x h a⟩, ?_⟩
  intro k x h y g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (good.fit _ _ a)
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (good.fit _ _ ok)
  · intro r
    induction r generalizing g with
    | stay _ => exact good.joined _ _ _ a b
    | move r m rz ih =>
      obtain ⟨f, fy, fz⟩ := good.shared _ _ (finish r) rz m
      exact (Play.visible (ih f fy) m fz).trans (good.joined _ _ _ fz b)

/-- Without visible moves the visible plates stay where they are. -/
theorem play_zero (p : Play M s h k t g) (zero : k = 0) : t = s := by
  induction p with
  | stay _ => rfl
  | hidden _ _ _ ih => exact ih zero
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- At the moment of a visible move the hidden plates rest. -/
theorem play_one (p : Play M s h k t g) (one : k = 1) : ∃ f, M s f ∧ M t f := by
  induction p with
  | stay _ => exact absurd one (by decide)
  | hidden _ _ _ ih => exact ih one
  | @visible k y g z p _ ok _ =>
    have e := play_zero p (by omega)
    exact ⟨g, e ▸ p.finish, ok⟩

/-- The four facts hold for every machine that is the same puzzle. -/
theorem faithful_of (same : SamePuzzle L M) : Faithful L M where
  fit s h ok := (same.positions s).2 ⟨h, ok⟩
  fill s ok := (same.positions s).1 ok
  joined s h g a b := (same.solutions 0 s h s g a b).2 (.stay ((same.positions s).2 ⟨h, a⟩))
  shared s t a b m := by
    obtain ⟨h, hs⟩ := (same.positions s).1 a
    obtain ⟨g, gt⟩ := (same.positions t).1 b
    exact play_one ((same.solutions 1 s h t g hs gt).2 (.move (.stay a) m b)) rfl

theorem Faithful.congr (good : Faithful L M) {N : (I → Bool) → (K → Bool) → Prop}
    (same : ∀ s h, N s h ↔ M s h) : Faithful L N := by
  have e : N = M := funext fun s => funext fun h => propext (same s h)
  rw [e]
  exact good

/-- A play without visible moves can be copied to a machine in which the same hidden moves are
possible. -/
theorem play_rest {N : (J → Bool) → (H → Bool) → Prop} {x : J → Bool} (w : (K → Bool) → H → Bool)
    (near : ∀ h g, OneMove h g → OneMove (w h) (w g)) (ok : ∀ h, M s h → N x (w h))
    (p : Play M s h k t g) (zero : k = 0) : Play N x (w h) 0 x (w g) := by
  induction p with
  | stay a => exact .stay (ok _ a)
  | hidden p m a ih =>
    have e := play_zero p zero
    rw [e] at a
    exact .hidden (ih zero) (near _ _ m) (ok _ a)
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- Some of the shown plates are fixed for good. -/
theorem Faithful.fix (good : Faithful L M) (f : (J → Bool) → I → Bool)
    (near : ∀ s t, OneMove s t → OneMove (f s) (f t)) :
    Faithful (fun s => L (f s)) fun s h => M (f s) h where
  fit _ _ ok := good.fit _ _ ok
  fill _ ok := good.fill _ ok
  joined _ h g a b := play_rest id (fun _ _ m => m) (fun _ c => c) (good.joined _ h g a b) rfl
  shared _ _ a b m := good.shared _ _ a b (near _ _ m)

end faithful

theorem move_shown {x y : V → Bool} (h : H → Bool) (m : OneMove x y) :
    OneMove (join x h) (join y h) := by
  obtain ⟨i, hi, same⟩ := m
  refine ⟨.inl i, hi, fun j hj => ?_⟩
  cases j with
  | inl j => exact same j fun e => hj (by rw [e])
  | inr j => rfl

theorem move_hidden (x : V → Bool) {h g : H → Bool} (m : OneMove h g) :
    OneMove (join x h) (join x g) := by
  obtain ⟨i, hi, same⟩ := m
  refine ⟨.inr i, hi, fun j hj => ?_⟩
  cases j with
  | inl j => rfl
  | inr j => exact same j fun e => hj (by rw [e])

/-- Hidden plates `H` and more hidden plates `K` are taken together. -/
def over (M : (V ⊕ H → Bool) → (K → Bool) → Prop) (x : V → Bool) (h : H ⊕ K → Bool) : Prop :=
  M (join x fun i => h (.inl i)) fun k => h (.inr k)

/-- **Hidden plates can be added in two rounds.** -/
theorem Faithful.over {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    {L' : (V ⊕ H → Bool) → Prop} {M : (V ⊕ H → Bool) → (K → Bool) → Prop} (low : Faithful R L)
    (high : Faithful L' M) (same : ∀ x h, L' (join x h) ↔ L x h) :
    Faithful R (over M) where
  fit x _ ok := low.fit x _ ((same _ _).1 (high.fit _ _ ok))
  fill x ok := by
    obtain ⟨h, a⟩ := low.fill x ok
    obtain ⟨k, b⟩ := high.fill (join x h) ((same _ _).2 a)
    exact ⟨join h k, b⟩
  joined x h g a b := by
    have rest : ∀ {h : H → Bool} {k l : K → Bool}, M (join x h) k → M (join x h) l →
        Play (BuildingBlocks.over M) x (join h k) 0 x (join h l) := fun a b =>
      play_rest (N := BuildingBlocks.over M) (join _) (fun _ _ m => move_hidden _ m)
        (fun _ c => c) (high.joined _ _ _ a b) rfl
    have go : ∀ {y m f}, Play L x (fun i => h (.inl i)) m y f → m = 0 → ∀ l, M (join x f) l →
        Play (BuildingBlocks.over M) x h 0 x (join f l) := by
      intro y m f p
      induction p with
      | stay _ =>
        intro _ l ok
        have q := rest a ok
        rwa [← join_eta] at q
      | @hidden m y f f' p move ok ih =>
        intro zero l okl
        have e := play_zero p zero
        rw [e] at ok
        have fine := p.finish
        rw [e] at fine
        obtain ⟨c, c1, c2⟩ := high.shared (join x f) (join x f') ((same _ _).2 fine)
          ((same _ _).2 ok) (move_hidden x move)
        have step : OneMove (join f c) (join f' c) := move_shown c move
        exact (Play.hidden (ih zero c c1) step c2).trans (rest c2 okl)
      | visible _ _ _ _ => exact fun zero => absurd zero (Nat.succ_ne_zero _)
    have p := go (low.joined x _ _ ((same _ _).1 (high.fit _ _ a)) ((same _ _).1 (high.fit _ _ b)))
      rfl _ b
    rwa [← join_eta] at p
  shared x y a b m := by
    obtain ⟨h, hx, hy⟩ := low.shared x y a b m
    obtain ⟨k, kx, ky⟩ := high.shared (join x h) (join y h) ((same _ _).2 hx) ((same _ _).2 hy)
      (move_shown h m)
    exact ⟨join h k, kx, ky⟩

/-! ### A shadow for every plate -/

/-- The plate `a` among all plates of the kit version. -/
def seat : V ⊕ H → V ⊕ (H ⊕ (V ⊕ H))
  | .inl v => .inl v
  | .inr i => .inr (.inl i)

/-- The shadow of the plate `a`. It can be in only while `a` is out. -/
def shade (a : V ⊕ H) : V ⊕ (H ⊕ (V ⊕ H)) := .inr (.inr a)

/-- The plate that is in when the choice `l` is met. If the choice asks for a plate to be in, it is
this plate. If it asks for a plate to be out, it is the shadow of the plate. -/
def watch (l : (V ⊕ H) × Bool) : V ⊕ (H ⊕ (V ⊕ H)) := if l.2 then seat l.1 else shade l.1

/-- The rod for a rule. If the rule says that two plates are never both in, then the rod is a
blocker. In all other cases it is a three-way rod. A short rule repeats its last choice. -/
def rod : Rule (V ⊕ H) → Rule (V ⊕ (H ⊕ (V ⊕ H)))
  | [(a, false), (b, false)] => [(seat a, false), (seat b, false)]
  | [a] => [(watch a, true), (watch a, true), (watch a, true)]
  | [a, b] => [(watch a, true), (watch b, true), (watch b, true)]
  | c => c.map fun l => (watch l, true)

/-- **The kit version of a list of rules.** There is one blocker for every plate and its shadow,
and there is one rod for every rule. -/
def kit [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : List (Rule (V ⊕ (H ⊕ (V ⊕ H)))) :=
  (Listed.all.map fun a => [(seat a, false), (shade a, false)]) ++ F.map rod

/-- A rule that can be met and that names at most three plates. -/
def Short (c : Rule I) : Prop := c ≠ [] ∧ c.length ≤ 3

theorem rod_cases {c : Rule (V ⊕ H)} (short : Short c) :
    (∃ a b, c = [(a, false), (b, false)] ∧ rod c = [(seat a, false), (seat b, false)]) ∨
      ∃ x y z, rod c = [(watch x, true), (watch y, true), (watch z, true)] ∧
        ∀ l, l ∈ c ↔ l = x ∨ l = y ∨ l = z := by
  match c, short with
  | [], h => exact absurd rfl h.1
  | [(a, b)], _ => exact Or.inr ⟨(a, b), (a, b), (a, b), by cases b <;> rfl, by simp⟩
  | [(a, false), (b, false)], _ => exact Or.inl ⟨a, b, rfl, rfl⟩
  | [(a, true), (b, c)], _ => exact Or.inr ⟨(a, true), (b, c), (b, c), rfl, by simp⟩
  | [(a, false), (b, true)], _ => exact Or.inr ⟨(a, false), (b, true), (b, true), rfl, by simp⟩
  | [(a, i), (b, j), c], _ =>
    exact Or.inr ⟨(a, i), (b, j), c, by cases i <;> cases j <;> rfl, by simp⟩
  | _ :: _ :: _ :: _ :: _, h => exact absurd h.2 (by simp)

/-- **Only two kinds of rods are used.** -/
theorem kit_kind [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} (short : ∀ c, c ∈ F → Short c) :
    ∀ c, c ∈ kit F → Kind c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h
    exact .blocker _ _
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    rcases rod_cases (short d hd) with ⟨a, b, _, e⟩ | ⟨x, y, z, e, _⟩
    · rw [e]
      exact .blocker _ _
    · rw [e]
      exact .three _ _ _

theorem Kind.small {c : Rule I} (h : Kind c) : c.length ≤ 3 := by
  cases h with
  | blocker => exact Nat.le_succ 2
  | three => exact Nat.le_refl 3

theorem kit_length [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) :
    (kit F).length = size V + size H + F.length := by
  show ((Listed.all.map _) ++ F.map _ : List _).length = _
  rw [List.length_append, List.length_map, List.length_map, ← size_sum]
  rfl

/-- The old plates stand as in `s` and the shadows as in `h`. -/
def wide (s h : V ⊕ H → Bool) : V ⊕ (H ⊕ (V ⊕ H)) → Bool :=
  join (fun v => s (.inl v)) (join (fun i => s (.inr i)) h)

section wide

variable {s t h g : V ⊕ H → Bool}

theorem wide_seat (a : V ⊕ H) : wide s h (seat a) = s a := by
  cases a <;> rfl

theorem wide_shade (a : V ⊕ H) : wide s h (shade a) = h a := rfl

theorem wide_watch {l : (V ⊕ H) × Bool} :
    wide s h (watch l) = true ↔ (l.2 = true ∧ s l.1 = true) ∨ (l.2 = false ∧ h l.1 = true) := by
  obtain ⟨a, b⟩ := l
  cases b with
  | true =>
    show wide s h (seat a) = true ↔ _
    rw [wide_seat]
    simp
  | false =>
    show h a = true ↔ _
    simp

theorem holds_pair {a b : I × Bool} {s : I → Bool} :
    Holds [a, b] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 := by
  simp [Holds]

theorem holds_triple {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 ∨ s c.1 = c.2 := by
  simp [Holds]

/-- The shadows obey their blockers. -/
def Clear (s h : V ⊕ H → Bool) : Prop := ∀ a, s a = true → h a = false

/-- A three-way rod that is satisfied shows a choice of its rule that is met. -/
theorem watch_met (clear : Clear s h) {l : (V ⊕ H) × Bool} (on : wide s h (watch l) = true) :
    s l.1 = l.2 := by
  rcases wide_watch.1 on with ⟨e, a⟩ | ⟨e, a⟩
  · rw [e, a]
  · rw [e]
    cases b : s l.1 with
    | false => rfl
    | true => exact absurd ((clear _ b).symm.trans a) (by simp)

/-- What the rods of the kit version say. -/
theorem kit_meets [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} :
    Meets (kit F) (wide s h) ↔ Clear s h ∧ ∀ c, c ∈ F → Holds (rod c) (wide s h) := by
  have one : ∀ a, Holds [(seat a, false), (shade a, false)] (wide s h) ↔
      (s a = true → h a = false) := by
    intro a
    rw [holds_pair, wide_seat, wide_shade]
    cases s a <;> simp
  constructor
  · intro all
    refine ⟨fun a => (one a).1 (all _ ?_), fun c hc => all _ ?_⟩
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨c, hc, rfl⟩))
  · intro ⟨clear, all⟩ c hc
    rcases List.mem_append.1 hc with m | m
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 m
      exact (one a).2 (clear a)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
      exact all d hd

/-- A rod is satisfied when some choice of its rule is met by the plates and their shadows. -/
theorem rod_met {c : Rule (V ⊕ H)} (short : Short c) {l : (V ⊕ H) × Bool} (hl : l ∈ c)
    (met : s l.1 = l.2) (on : l.2 = false → h l.1 = true) : Holds (rod c) (wide s h) := by
  have seen : wide s h (watch l) = true := by
    rw [wide_watch]
    cases e : l.2 with
    | true => exact Or.inl ⟨rfl, met.trans e⟩
    | false => exact Or.inr ⟨rfl, on e⟩
  rcases rod_cases short with ⟨a, b, rfl, e⟩ | ⟨x, y, z, e, mem⟩
  · rw [e, holds_pair, wide_seat, wide_seat]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl met
    · exact Or.inr met
  · rw [e, holds_triple]
    rcases (mem l).1 hl with rfl | rfl | rfl
    · exact Or.inl seen
    · exact Or.inr (Or.inl seen)
    · exact Or.inr (Or.inr seen)

/-- A rod that is satisfied keeps its rule. -/
theorem rod_keeps {c : Rule (V ⊕ H)} (short : Short c) (clear : Clear s h)
    (ok : Holds (rod c) (wide s h)) : Holds c s := by
  rcases rod_cases short with ⟨a, b, rfl, e⟩ | ⟨x, y, z, e, mem⟩
  · rw [e, holds_pair, wide_seat, wide_seat] at ok
    exact holds_pair.2 ok
  · rw [e, holds_triple] at ok
    rcases ok with a | a | a
    · exact ⟨x, (mem x).2 (Or.inl rfl), watch_met clear a⟩
    · exact ⟨y, (mem y).2 (Or.inr (Or.inl rfl)), watch_met clear a⟩
    · exact ⟨z, (mem z).2 (Or.inr (Or.inr rfl)), watch_met clear a⟩

/-- More shadows never hurt as long as the blockers allow them. -/
theorem rod_more {c : Rule (V ⊕ H)} (short : Short c) (more : ∀ a, h a = true → g a = true)
    (ok : Holds (rod c) (wide s h)) : Holds (rod c) (wide s g) := by
  have up : ∀ l, wide s h (watch l) = true → wide s g (watch l) = true := fun l on =>
    wide_watch.2 ((wide_watch.1 on).imp id fun a => ⟨a.1, more _ a.2⟩)
  rcases rod_cases short with ⟨a, b, rfl, e⟩ | ⟨x, y, z, e, _⟩
  · rw [e, holds_pair, wide_seat, wide_seat] at ok ⊢
    exact ok
  · rw [e, holds_triple] at ok ⊢
    exact ok.imp (up x) (Or.imp (up y) (up z))

/-- The shadows of the plates that are out and in the list `l` are put in. -/
noncomputable def raised (s h : V ⊕ H → Bool) (l : List (V ⊕ H)) (a : V ⊕ H) : Bool :=
  h a || (!s a && @decide (a ∈ l) (Classical.propDecidable _))

theorem raised_skip {a b : V ⊕ H} (l : List (V ⊕ H)) (hb : b ≠ a) :
    raised s h (a :: l) b = raised s h l b := by
  have e : (b ∈ a :: l) = (b ∈ l) := propext (by simp [hb])
  unfold raised
  rw [e]

/-- The shadows can be put in one after the other, and they can be taken out again. -/
theorem raise [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} (short : ∀ c, c ∈ F → Short c)
    (ok : Meets (kit F) (wide s h)) : ∀ l : List (V ⊕ H),
    Play (fun s h => Meets (kit F) (wide s h)) s h 0 s (raised s h l) ∧
      Play (fun s h => Meets (kit F) (wide s h)) s (raised s h l) 0 s h
  | [] => by
    have e : raised s h [] = h := by
      funext a
      simp [raised]
    rw [e]
    exact ⟨.stay ok, .stay ok⟩
  | a :: l => by
    obtain ⟨up, down⟩ := raise short ok l
    have fine : ∀ l, Meets (kit F) (wide s (raised s h l)) := by
      intro l
      obtain ⟨clear, all⟩ := kit_meets.1 ok
      refine kit_meets.2 ⟨fun a ha => ?_, fun c hc => rod_more (short c hc) ?_ (all c hc)⟩
      · simp [raised, ha, clear a ha]
      · intro a ha
        simp [raised, ha]
    by_cases h' : raised s h (a :: l) a = raised s h l a
    · have e : raised s h (a :: l) = raised s h l := by
        funext b
        by_cases hb : b = a
        · rw [hb, h']
        · exact raised_skip l hb
      rw [e]
      exact ⟨up, down⟩
    · have go : OneMove (raised s h l) (raised s h (a :: l)) :=
        ⟨a, h', fun b hb => raised_skip l hb⟩
      have back : OneMove (raised s h (a :: l)) (raised s h l) :=
        ⟨a, fun e => h' e.symm, fun b hb => (raised_skip l hb).symm⟩
      exact ⟨.hidden up go (fine _),
        (Play.hidden (.stay (fine _)) back (fine _)).trans down⟩

end wide

/-- **The shadows never get in the way.** -/
theorem kit_faithful [Listed V] [Listed H] {F : List (Rule (V ⊕ H))}
    (short : ∀ c, c ∈ F → Short c) (sharp : ∀ c, c ∈ F → Sharp c) :
    Faithful (Meets F) fun s h => Meets (kit F) (wide s h) where
  fit s h ok c hc := by
    obtain ⟨clear, all⟩ := kit_meets.1 ok
    exact rod_keeps (short c hc) clear (all c hc)
  fill s ok := by
    refine ⟨fun a => !s a, kit_meets.2 ⟨fun a ha => by simp [ha], fun c hc => ?_⟩⟩
    obtain ⟨l, hl, e⟩ := ok c hc
    exact rod_met (short c hc) hl e fun out => by simp [e, out]
  joined s h g a b := by
    have top : ∀ {h : V ⊕ H → Bool}, Meets (kit F) (wide s h) →
        raised s h Listed.all = fun a => !s a := by
      intro h ok
      funext a
      have clear := (kit_meets.1 ok).1 a
      cases e : s a with
      | false => simp [raised, e, Listed.complete]
      | true => simp [raised, e, clear e]
    have up := (raise short a Listed.all).1
    have down := (raise short b Listed.all).2
    rw [top a] at up
    rw [top b] at down
    exact up.trans down
  shared s t a b m := by
    obtain ⟨i, hi, same⟩ := m
    have both : ∀ c, c ∈ F → ∃ l, l ∈ c ∧ s l.1 = l.2 ∧ t l.1 = l.2 := by
      intro c hc
      obtain ⟨l, hl, el⟩ := a c hc
      by_cases ne : l.1 = i
      · obtain ⟨m, hm, em⟩ := b c hc
        by_cases ne' : m.1 = i
        · exfalso
          have out : m.2 ≠ l.2 := by
            rw [← em, ← el, ne, ne']
            exact hi
          obtain ⟨x, p⟩ := l
          obtain ⟨y, q⟩ := m
          simp only at ne ne' out
          subst ne ne'
          cases p <;> cases q
          · exact out rfl
          · exact sharp c hc _ hm hl
          · exact sharp c hc _ hl hm
          · exact out rfl
        · exact ⟨m, hm, (same _ ne').symm.trans em, em⟩
      · exact ⟨l, hl, el, (same _ ne).trans el⟩
    refine ⟨fun a => !s a && !t a, kit_meets.2 ⟨fun a ha => by simp [ha], fun c hc => ?_⟩,
      kit_meets.2 ⟨fun a ha => by simp [ha], fun c hc => ?_⟩⟩
    · obtain ⟨l, hl, e, e'⟩ := both c hc
      exact rod_met (short c hc) hl e fun out => by simp [e, e', out]
    · obtain ⟨l, hl, e, e'⟩ := both c hc
      exact rod_met (short c hc) hl e' fun out => by simp [e, e', out]

theorem written_kit [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} (x : V → Bool)
    (h : H ⊕ (V ⊕ H) → Bool) :
    Written (kit F) x h ↔ over (fun s h => Meets (kit F) (wide s h)) x h := by
  have e : wide (join x fun i => h (.inl i)) (fun k => h (.inr k)) = join x h := by
    show join x (join (fun i => h (.inl i)) fun k => h (.inr k)) = join x h
    rw [← join_eta]
  show Meets (kit F) (join x h) ↔ Meets (kit F) (wide _ _)
  rw [e]

/-- **Two kinds of rods say everything that short rules say.** Take a machine with hidden plates
that never get in the way. Then its kit version is a machine of the same sort for the same
puzzle. -/
theorem Faithful.kit [Listed V] [Listed H] {R : (V → Bool) → Prop} {F : List (Rule (V ⊕ H))}
    (good : Faithful R (Written F)) (short : ∀ c, c ∈ F → Short c) (sharp : ∀ c, c ∈ F → Sharp c) :
    Faithful R (Written (kit F)) :=
  (good.over (kit_faithful short sharp) fun _ _ => Iff.rfl).congr written_kit

/-- A rule that names a plate in both positions always holds. -/
theorem holds_blunt {c : Rule I} (blunt : ¬ Sharp c) (s : I → Bool) : Holds c s := by
  refine Classical.byContradiction fun no => blunt fun i a b => no ?_
  cases e : s i with
  | true => exact ⟨_, a, e⟩
  | false => exact ⟨_, b, e⟩

open Classical in
/-- The rules that say something. -/
noncomputable def telling (F : List (Rule I)) : List (Rule I) := F.filter fun c => decide (Sharp c)

theorem mem_telling {F : List (Rule I)} {c : Rule I} : c ∈ telling F ↔ c ∈ F ∧ Sharp c := by
  simp [telling, List.mem_filter]

theorem telling_meets {F : List (Rule I)} {s : I → Bool} : Meets (telling F) s ↔ Meets F s :=
  ⟨fun all c hc => Classical.byCases (fun h : Sharp c => all c (mem_telling.2 ⟨hc, h⟩))
    fun h => holds_blunt h s, fun all c hc => all c (mem_telling.1 hc).1⟩

/-- **Two kinds of rods are enough for every list of short rules.** Take a puzzle that is written
with rules about `m` plates, the hidden ones included. Every rule names one, two or three plates.
Then there is a closed box of loose solid blocks for the same puzzle in which every rod is a
blocker or a three-way rod. It has `2 m` plates and at most one rod for every plate and one for
every rule. -/
theorem two_kinds [Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (short : ∀ c, c ∈ F → Short c) (same : SamePuzzle R (Written F)) :
    ∃ G : List (Rule (V ⊕ (H ⊕ (V ⊕ H)))), (∀ c, c ∈ G → Kind c) ∧ (box G).Same R ∧
      (∃ lo hi, (box G).Made lo hi) ∧
      size (box G).Part ≤ 3 * (size V + size H) + F.length := by
  have less : ∀ c, c ∈ telling F → Short c := fun c hc => short c (mem_telling.1 hc).1
  have good : Faithful R (Written (kit (telling F))) :=
    ((faithful_of same).congr fun _ _ => telling_meets).kit less fun c hc => (mem_telling.1 hc).2
  have kind := kit_kind less
  obtain ⟨one, _, two, three⟩ := rules_box _ (fun c hc => (kind c hc).small) good.same
  refine ⟨_, kind, one, ⟨_, _, two⟩, ?_⟩
  have le : (telling F).length ≤ F.length := List.length_filter_le _ _
  rw [three, kit_length, size_sum, size_sum]
  omega

/-! ### The machine for one puzzle -/

/-- The plates that carry the puzzle. The positions are numbered from 0 to `n + 2`. There are two
rows with one plate for every position, a latch plate and a button plate. -/
inductive Plate (n : Nat)
  | left (u : Fin (n + 3))
  | right (v : Fin (n + 3))
  | latch
  | button

/-- The list of the plates that carry the puzzle. -/
instance : Listed (Plate n) :=
  ⟨(fins (n + 3)).map Plate.left ++ ((fins (n + 3)).map Plate.right ++
    [Plate.latch, Plate.button]), by
    intro x
    cases x <;> simp [fins_complete]⟩

theorem size_plate : size (Plate n) = 2 * n + 8 := by
  show ((fins (n + 3)).map Plate.left ++ ((fins (n + 3)).map Plate.right ++
    [Plate.latch, Plate.button])).length = _
  simp only [List.length_append, List.length_map, fins_length, List.length_cons, List.length_nil]
  omega

/-- The same plate in the machine with switches of `OneLatch.lean`. -/
def Plate.old : Plate n → Shown n
  | .left u => .left u
  | .right v => .right v
  | .latch => .latch
  | .button => .button

/-- The switches stand as in `σ` and are fixed for good. -/
def full (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) : Shown n → Bool
  | .switch u i => σ u i
  | .left u => s (.left u)
  | .right v => s (.right v)
  | .latch => s .latch
  | .button => s .button

/-- There is no move from `u` to the `i`-th other position. So the plate `u` of the left row and
this plate of the right row are never both in. -/
def gapRule (u : Fin (n + 3)) (i : Fin (n + 2)) : Rule (Plate n ⊕ Helper n) :=
  [(.inl (.left u), false), (.inl (.right (other u i)), false)]

/-- While the latch is out, two plates of the left row are never both in. -/
def leftOne (p : Fin (n + 3) × Fin (n + 3)) : Rule (Plate n ⊕ Helper n) :=
  [(.inl (.left p.1), false), (.inl (.left p.2), false), (.inl .latch, true)]

/-- While the latch is in, two plates of the right row are never both in. -/
def rightOne (p : Fin (n + 3) × Fin (n + 3)) : Rule (Plate n ⊕ Helper n) :=
  [(.inl (.right p.1), false), (.inl (.right p.2), false), (.inl .latch, false)]

/-- While the button is in, a plate of the right row is in only if the plate of the left row for
the same position is in. -/
def agree (v : Fin (n + 3)) : Rule (Plate n ⊕ Helper n) :=
  [(.inl .button, false), (.inl (.right v), false), (.inl (.left v), true)]

/-- Some plate of the left row is in. -/
def leftSome (i : Fin (n + 1)) : Rule (Plate n ⊕ Helper n) :=
  chain (fun u => .inl (.left u)) (fun i => .inr (.inl i)) i

/-- Some plate of the right row is in. -/
def rightSome (i : Fin (n + 1)) : Rule (Plate n ⊕ Helper n) :=
  chain (fun v => .inl (.right v)) (fun i => .inr (.inr i)) i

/-- The rules that depend on the puzzle. There is one for every step that is not allowed. -/
def gaps (σ : Fin (n + 3) → Fin (n + 2) → Bool) : List (Rule (Plate n ⊕ Helper n)) :=
  (fins (n + 3)).bind fun u => ((fins (n + 2)).filter fun i => !σ u i).map (gapRule u)

/-- The rules that are the same for all puzzles with `n + 3` positions. -/
def frame (n : Nat) : List (Rule (Plate n ⊕ Helper n)) :=
  (pairs (n + 3)).map leftOne ++ ((pairs (n + 3)).map rightOne ++
  ((fins (n + 3)).map agree ++ ((fins (n + 1)).map leftSome ++ (fins (n + 1)).map rightSome)))

theorem meets_append {F G : List (Rule I)} {s : I → Bool} :
    Meets (F ++ G) s ↔ Meets F s ∧ Meets G s :=
  ⟨fun all => ⟨fun c hc => all c (List.mem_append.2 (Or.inl hc)),
    fun c hc => all c (List.mem_append.2 (Or.inr hc))⟩,
    fun ⟨a, b⟩ c hc => (List.mem_append.1 hc).elim (a c) (b c)⟩

theorem meets_map {l : List J} {f : J → Rule I} {s : I → Bool} :
    Meets (l.map f) s ↔ ∀ x, x ∈ l → Holds (f x) s := by
  constructor
  · intro all x hx
    exact all _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  · intro all c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact all x hx

section machine

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s t : Plate n → Bool} {h : Helper n → Bool}

/-- **Fixed switches leave only rules about the other plates.** -/
theorem fixed_iff : Written (gaps σ ++ frame n) s h ↔ Written (rules n) (full σ s) h := by
  have gap : ∀ u i, (σ u i = false → Holds (gapRule u i) (join s h)) ↔
      Holds (linkRule u i) (join (full σ s) h) := by
    intro u i
    rw [gapRule, linkRule, holds_pair, holds_triple]
    show (σ u i = false → s (.left u) = false ∨ s (.right (other u i)) = false) ↔
      (s (.left u) = false ∨ s (.right (other u i)) = false ∨ σ u i = true)
    cases σ u i <;> simp
  have all : ∀ {m : Nat} {p : Fin m → Prop}, (∀ i, i ∈ fins m → p i) ↔ ∀ i, p i := fun {m p} =>
    ⟨fun h i => h i (fins_complete m i), fun h i _ => h i⟩
  unfold Written rules frame
  simp only [meets_append]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · constructor
    · intro hg c hc
      obtain ⟨u, _, hc⟩ := List.mem_bind.1 hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      refine (gap u i).1 fun off => hg _ (List.mem_bind.2 ⟨u, fins_complete _ u,
        List.mem_map.2 ⟨i, List.mem_filter.2 ⟨fins_complete _ i, ?_⟩, rfl⟩⟩)
      rw [off]
      rfl
    · intro hl c hc
      obtain ⟨u, _, hc⟩ := List.mem_bind.1 hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      refine (gap u i).2 (hl _ (List.mem_bind.2 ⟨u, fins_complete _ u,
        List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩⟩)) ?_
      have off := (List.mem_filter.1 hi).2
      cases e : σ u i with
      | false => rfl
      | true => simp [e] at off
  · rw [meets_map, meets_map]
    refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [leftOne, leftRule, holds_triple, holds_triple]
    exact Iff.rfl
  · rw [meets_map, meets_map]
    refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [rightOne, rightRule, holds_triple, holds_triple]
    exact Iff.rfl
  · rw [meets_map, meets_map]
    refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [agree, homeRule, holds_triple, holds_triple]
    exact Iff.rfl
  · rw [meets_map, meets_map, all, all]
    exact (chain_links (R := fun u => (.inl (.left u) : Plate n ⊕ Helper n))
      (M := fun i => .inr (.inl i))).trans
        (chain_links (R := fun u => (.inl (.left u) : Shown n ⊕ Helper n))
          (M := fun i => .inr (.inl i)) (s := join (full σ s) h)).symm
  · rw [meets_map, meets_map, all, all]
    exact (chain_links (R := fun v => (.inl (.right v) : Plate n ⊕ Helper n))
      (M := fun i => .inr (.inr i))).trans
        (chain_links (R := fun v => (.inl (.right v) : Shown n ⊕ Helper n))
          (M := fun i => .inr (.inr i)) (s := join (full σ s) h)).symm

theorem full_move (m : OneMove s t) : OneMove (full σ s) (full σ t) := by
  obtain ⟨x, hx, same⟩ := m
  refine ⟨x.old, ?_, fun y hy => ?_⟩
  · cases x <;> exact hx
  · cases y with
    | switch u i => rfl
    | left u => exact same _ fun e => hy (by rw [← e]; rfl)
    | right v => exact same _ fun e => hy (by rw [← e]; rfl)
    | latch => exact same _ fun e => hy (by rw [← e]; rfl)
    | button => exact same _ fun e => hy (by rw [← e]; rfl)

/-- The legal states of the machine for one puzzle. -/
def Stands (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) : Prop := Legal (full σ s)

/-- The rules of the machine for one puzzle never get in the way. -/
theorem fixed_faithful : Faithful (Stands σ) (Written (gaps σ ++ frame n)) :=
  ((faithful_of (rules_same (n := n))).fix (full σ) fun _ _ => full_move).congr fun _ _ => fixed_iff

end machine

/-! ### The rods of the box and their number -/

/-- **All rods of the box for one puzzle.** -/
def rods (σ : Fin (n + 3) → Fin (n + 2) → Bool) :
    List (Rule (Plate n ⊕ (Helper n ⊕ (Plate n ⊕ Helper n)))) := kit (gaps σ ++ frame n)

/-- The rule names different plates. It names three plates, or it says that two plates are never
both in. -/
def Neat (c : Rule I) : Prop :=
  Apart c ∧ (c.length = 3 ∨ ∃ a b, c = [(a, false), (b, false)])

theorem apart_pair {a b : I × Bool} : Apart [a, b] ↔ a.1 ≠ b.1 := by
  simp [Apart]

theorem apart_triple {a b c : I × Bool} :
    Apart [a, b, c] ↔ a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  simp [Apart, and_assoc]

theorem Apart.sharp : ∀ {c : Rule I}, Apart c → Sharp c
  | [], _, _, h, _ => absurd h (List.not_mem_nil _)
  | l :: c, apart, i, yes, no => by
    have apart : (l.1 :: c.map Prod.fst).Nodup := apart
    obtain ⟨out, rest⟩ := List.nodup_cons.1 apart
    rcases List.mem_cons.1 yes with e | yes
    · rcases List.mem_cons.1 no with e' | no
      · exact absurd (congrArg Prod.snd (e.trans e'.symm)) (by simp)
      · exact out (e ▸ List.mem_map.2 ⟨_, no, rfl⟩)
    · rcases List.mem_cons.1 no with e' | no
      · exact out (e' ▸ List.mem_map.2 ⟨_, yes, rfl⟩)
      · exact Apart.sharp (c := c) rest i yes no

theorem Neat.short {c : Rule I} (neat : Neat c) : Short c := by
  rcases neat.2 with h | ⟨a, b, rfl⟩
  · refine ⟨fun e => ?_, Nat.le_of_eq h⟩
    rw [e] at h
    exact absurd h (by simp)
  · exact ⟨by simp, by simp⟩

theorem seat_inj {a b : V ⊕ H} (e : seat a = seat b) : a = b := by
  cases a <;> cases b <;> simp_all [seat]

theorem seat_shade (a b : V ⊕ H) : seat a ≠ shade b := by
  cases a <;> simp [seat, shade]

theorem watch_inj {l m : (V ⊕ H) × Bool} (e : watch l = watch m) : l.1 = m.1 := by
  obtain ⟨a, i⟩ := l
  obtain ⟨b, j⟩ := m
  cases i <;> cases j
  · exact Sum.inr.inj (Sum.inr.inj e)
  · exact absurd e.symm (seat_shade _ _)
  · exact absurd e (seat_shade _ _)
  · exact seat_inj e

/-- The rod of a neat rule touches different plates. It is a blocker or a three-way rod with three
plates. -/
theorem rod_apart {c : Rule (V ⊕ H)} (neat : Neat c) :
    Apart (rod c) ∧ (rod c).length = c.length := by
  obtain ⟨apart, h | ⟨a, b, rfl⟩⟩ := neat
  · match c, h with
    | [x, y, z], _ =>
      obtain ⟨xy, xz, yz⟩ := apart_triple.1 apart
      have e : rod [x, y, z] = [(watch x, true), (watch y, true), (watch z, true)] := by
        obtain ⟨a, i⟩ := x
        obtain ⟨b, j⟩ := y
        cases i <;> cases j <;> rfl
      rw [e]
      exact ⟨apart_triple.2 ⟨fun h => xy (watch_inj h), fun h => xz (watch_inj h),
        fun h => yz (watch_inj h)⟩, rfl⟩
  · exact ⟨apart_pair.2 fun h => apart_pair.1 apart (seat_inj h), rfl⟩

theorem kit_apart [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} (neat : ∀ c, c ∈ F → Neat c) :
    ∀ c, c ∈ kit F → Apart c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h
    exact apart_pair.2 (seat_shade a a)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact (rod_apart (neat d hd)).1

theorem chain_apart {R : Fin (n + 3) → I} {M : Fin n → I} (ri : ∀ u v, R u = R v → u = v)
    (mi : ∀ i j, M i = M j → i = j) (rm : ∀ u i, R u ≠ M i) (i : Fin (n + 1)) :
    Apart (chain R M i) := by
  obtain ⟨i, hi⟩ := i
  have far : ∀ {a b : Nat} (ha : a < n + 3) (hb : b < n + 3), a ≠ b → R ⟨a, ha⟩ ≠ R ⟨b, hb⟩ :=
    fun _ _ ne e => ne (congrArg Fin.val (ri _ _ e))
  have up : ∀ i, (h : i < n) → carry R M (i + 1) = (M ⟨i, h⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_pos (show i + 1 - 1 < n from h)]
    rfl
  have top : ∀ i, ¬ i < n → carry R M (i + 1) = (R ⟨n + 2, by omega⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_neg (show ¬ i + 1 - 1 < n from h)]
  refine apart_triple.2 ?_
  simp only
  cases i with
  | zero =>
    have e : carry R M 0 = (R ⟨0, by omega⟩, false) := rfl
    rw [e]
    by_cases c : 0 < n
    · rw [up 0 c]
      exact ⟨far _ _ (by omega), rm _ _, rm _ _⟩
    · rw [top 0 c]
      exact ⟨far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)⟩
  | succ i =>
    have hi' : i < n := by omega
    rw [up i hi']
    by_cases c : i + 1 < n
    · rw [up _ c]
      exact ⟨fun e => rm _ _ e.symm,
        fun e => absurd (congrArg Fin.val (mi _ _ e)) (by simp only; omega), rm _ _⟩
    · rw [top _ c]
      exact ⟨fun e => rm _ _ e.symm, fun e => rm _ _ e.symm, far _ _ (by omega)⟩

theorem gaps_neat {σ : Fin (n + 3) → Fin (n + 2) → Bool} {c : Rule (Plate n ⊕ Helper n)}
    (hc : c ∈ gaps σ) : Apart c ∧ ∃ a b, c = [(a, false), (b, false)] := by
  obtain ⟨u, _, hc⟩ := List.mem_bind.1 hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
  exact ⟨apart_pair.2 (by simp), _, _, rfl⟩

theorem frame_neat {c : Rule (Plate n ⊕ Helper n)} (hc : c ∈ frame n) :
    Apart c ∧ c.length = 3 := by
  simp only [frame, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact ⟨apart_triple.2 ⟨by simpa using pairs_differ _ p hp, by simp, by simp⟩, rfl⟩
  · exact ⟨apart_triple.2 ⟨by simpa using pairs_differ _ p hp, by simp, by simp⟩, rfl⟩
  · exact ⟨apart_triple.2 ⟨by simp, by simp, by simp⟩, rfl⟩
  · exact ⟨chain_apart (by simp) (by simp) (by simp) i, rfl⟩
  · exact ⟨chain_apart (by simp) (by simp) (by simp) i, rfl⟩

theorem machine_neat {σ : Fin (n + 3) → Fin (n + 2) → Bool} :
    ∀ c, c ∈ gaps σ ++ frame n → Neat c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ⟨(gaps_neat h).1, Or.inr (gaps_neat h).2⟩
  · exact ⟨(frame_neat h).1, Or.inl (frame_neat h).2⟩

/-- **Every rod of the box is a blocker or a three-way rod, and it touches different plates.** -/
theorem rods_kind {σ : Fin (n + 3) → Fin (n + 2) → Bool} :
    ∀ c, c ∈ rods σ → Kind c ∧ Apart c := fun c hc =>
  ⟨kit_kind (fun c hc => (machine_neat c hc).short) c hc, kit_apart machine_neat c hc⟩

/-- The steps from one number to a different one that the switches `σ` allow. If every number stands
for a different position, then these are the moves of the puzzle. If two numbers stand for the same
position, then the steps between them are also in the list (`steps_iff`). -/
def links (σ : Fin (n + 3) → Fin (n + 2) → Bool) : List (Fin (n + 3) × Fin (n + 3)) :=
  (fins (n + 3)).bind fun u => ((fins (n + 2)).filter (σ u)).map fun i => (u, other u i)

theorem mem_links {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)} :
    (u, v) ∈ links σ ↔ u ≠ v ∧ Linked σ u v := by
  have inj : ∀ {i j : Fin (n + 2)}, other u i = other u j → i = j := by
    intro i j e
    have h := congrArg Fin.val e
    unfold other at h
    apply Fin.ext
    split at h <;> split at h <;> simp only at h <;> omega
  constructor
  · intro h
    obtain ⟨w, _, h⟩ := List.mem_bind.1 h
    obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨fun e => other_ne _ _ e.symm, fun j hj => ?_⟩
    rw [inj hj]
    exact (List.mem_filter.1 hi).2
  · intro ⟨ne, link⟩
    obtain ⟨i, rfl⟩ := other_onto ne
    exact List.mem_bind.2 ⟨u, fins_complete _ _, List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨fins_complete _ _, link i rfl⟩, rfl⟩⟩

theorem fins_nodup : ∀ m : Nat, (fins m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    show (0 :: (fins m).map Fin.succ).Nodup
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, _, e⟩ := List.mem_map.1 h
      exact absurd (congrArg Fin.val e) (by simp)
    · exact List.pairwise_map.2 ((fins_nodup m).imp fun ne e => ne (Fin.succ_inj.1 e))

/-- Every step is listed once. So the length of `links σ` is the number of steps. -/
theorem links_nodup {σ : Fin (n + 3) → Fin (n + 2) → Bool} : (links σ).Nodup := by
  refine List.pairwise_bind.2 ⟨fun u _ => ?_, (fins_nodup _).imp fun {u v} ne x hx y hy e => ?_⟩
  · refine List.pairwise_map.2 (((fins_nodup _).filter _).imp fun {i j} ne e => ne ?_)
    have h := congrArg Fin.val (Prod.mk.inj e).2
    unfold other at h
    apply Fin.ext
    split at h <;> split at h <;> simp only at h <;> omega
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
    exact ne (Prod.mk.inj e).1

theorem gaps_length (σ : Fin (n + 3) → Fin (n + 2) → Bool) :
    (gaps σ).length + (links σ).length = (n + 3) * (n + 2) := by
  have sum : ∀ l : List (Fin (n + 3)),
      (l.bind fun u => ((fins (n + 2)).filter fun i => !σ u i).map (gapRule u)).length +
        (l.bind fun u => ((fins (n + 2)).filter (σ u)).map fun i => (u, other u i)).length =
          l.length * (n + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      have h := split_length (σ u) (fins (n + 2))
      rw [fins_length] at h
      rw [List.bind_cons, List.bind_cons, List.length_append, List.length_append, List.length_map,
        List.length_map, List.length_cons, Nat.succ_mul]
      omega
  have h := sum (fins (n + 3))
  rw [fins_length] at h
  exact h

theorem frame_length : (frame n).length = (n + 3) * (n + 2) + 3 * n + 5 := by
  have h : 2 * (pairs (n + 3)).length = (n + 3) * (n + 2) := pairs_length (n + 2)
  simp only [frame, List.length_append, List.length_map, fins_length]
  omega

theorem only_these {l : List J} {p : J → Bool} (h : ∀ x, x ∈ l → p x = true) :
    (l.filter p).length = l.length := by
  rw [List.filter_eq_self.2 h]

theorem none_these {l : List J} {p : J → Bool} (h : ∀ x, x ∈ l → p x = false) :
    (l.filter p).length = 0 := by
  rw [List.filter_eq_nil.2 fun x hx => by simp [h x hx]]
  rfl

/-- **The parts list.** Let `N = n + 3`. The box has `8 N - 8` plates. It has `N ^ 2 + 3 N - 4`
blockers, less one for every step that the puzzle allows. It has `N ^ 2 + 2 N - 4` three-way
rods. -/
theorem parts_list (σ : Fin (n + 3) → Fin (n + 2) → Bool) :
    size (Plate n ⊕ (Helper n ⊕ (Plate n ⊕ Helper n))) = 8 * n + 16 ∧
    ((rods σ).filter fun c => c.length == 2).length + (links σ).length =
      (n + 3) * (n + 2) + 4 * n + 8 ∧
    ((rods σ).filter fun c => c.length == 3).length = (n + 3) * (n + 2) + 3 * n + 5 := by
  have helper : size (Helper n) = n + n := by rw [size_sum, size_fin]
  have total : size (Plate n ⊕ Helper n) = 4 * n + 8 := by
    rw [size_sum, size_plate, helper]
    omega
  have g := gaps_length σ
  have f := frame_length (n := n)
  have gap : ∀ c, c ∈ gaps σ → (rod c).length = 2 := fun c hc => by
    obtain ⟨_, a, b, rfl⟩ := gaps_neat hc
    rfl
  have fr : ∀ c, c ∈ frame n → (rod c).length = 3 := fun c hc =>
    (rod_apart ⟨(frame_neat hc).1, Or.inl (frame_neat hc).2⟩).2.trans (frame_neat hc).2
  refine ⟨?_, ?_, ?_⟩
  · rw [size_sum, size_sum, total, size_plate, helper]
    omega
  · have a : (((Listed.all : List (Plate n ⊕ Helper n)).map fun a =>
        ([(seat a, false), (shade a, false)] : Rule _)).filter
          fun c => c.length == 2).length = 4 * n + 8 := by
      rw [only_these, List.length_map]
      · exact total
      · intro c hc
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
        rfl
    have b : (((gaps σ).map rod).filter fun c => c.length == 2).length = (gaps σ).length := by
      rw [only_these, List.length_map]
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simp [gap d hd]
    have c : (((frame n).map rod).filter fun c => c.length == 2).length = 0 := by
      apply none_these
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simp [fr d hd]
    unfold rods kit
    rw [List.map_append, List.filter_append, List.filter_append, List.length_append,
      List.length_append, a, b, c]
    omega
  · have a : (((Listed.all : List (Plate n ⊕ Helper n)).map fun a =>
        ([(seat a, false), (shade a, false)] : Rule _)).filter
          fun c => c.length == 3).length = 0 := by
      apply none_these
      intro c hc
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
      rfl
    have b : (((gaps σ).map rod).filter fun c => c.length == 3).length = 0 := by
      apply none_these
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simp [gap d hd]
    have c : (((frame n).map rod).filter fun c => c.length == 3).length = (frame n).length := by
      rw [only_these, List.length_map]
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simp [fr d hd]
    unfold rods kit
    rw [List.map_append, List.filter_append, List.filter_append, List.length_append,
      List.length_append, a, b, c]
    omega

/-! ### The machine plays the puzzle -/

/-- The state of the plates that are not switches. -/
def strip (s : Shown n → Bool) (x : Plate n) : Bool := s x.old

theorem strip_full (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) :
    strip (full σ s) = s := by
  funext x
  cases x <;> rfl

theorem full_strip {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s : Shown n → Bool} (set : Set σ s) :
    full σ (strip s) = s := by
  funext x
  cases x with
  | switch u i => exact (set u i).symm
  | _ => rfl

/-- **The latch.** The only house rule. The latch plate goes in at any time. It comes out only while
the button plate is in. -/
def Catch (s t : Plate n → Bool) : Prop :=
  s .latch = true → t .latch = false → s .button = true

/-- **The wheel.** A stricter house rule. Latch and button are moved in one fixed order: latch in,
button in, latch out, button out. -/
def Turning (s t : Plate n → Bool) : Prop :=
  (t .latch, t .button) = (s .latch, s .button) ∨
    (t .latch, t .button) = next (s .latch, s .button)

/-- The wheel obeys the rule of the latch. -/
theorem turning_catch (s t : Plate n → Bool) (h : Turning s t) : Catch s t := by
  intro a b
  rcases h with h | h
  · rw [a, b] at h
    exact absurd (congrArg Prod.fst h) (by simp)
  · rw [a, b] at h
    cases c : s .button with
    | true => rfl
    | false =>
      rw [c] at h
      exact absurd (congrArg Prod.fst h) (by simp [next])

/-- No house rule at all. -/
def Free (_ _ : V → Bool) : Prop := True

/-- The position that the plates show. While the latch is out it is read from the left row, and
while the latch is in it is read from the right row. -/
def shown (name : Fin (n + 3) → P) (s : Plate n → Bool) : P :=
  name (if s .latch then first fun v => s (.right v) else first fun u => s (.left u))

theorem shown_full (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
    (s : Plate n → Bool) : reading name (full σ s) = shown name s := rfl

/-- The same house rule for the machine with switches, which rest. -/
def Rested (law : (Plate n → Bool) → (Plate n → Bool) → Prop) (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ law (strip s) (strip t)

section plays

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {law : (Plate n → Bool) → (Plate n → Bool) → Prop}
  {s t : Plate n → Bool} {name : Fin (n + 3) → P} {k : Nat}

theorem old_inj {y z : Plate n} (e : y.old = z.old) : y = z := by
  cases y <;> cases z <;> simp_all [Plate.old]

theorem strip_move {a b : Shown n → Bool} (m : OneMove a b) (kept : Kept a b) :
    OneMove (strip a) (strip b) := by
  obtain ⟨x, hx, same⟩ := m
  have find : ∀ y : Plate n, y.old = x → OneMove (strip a) (strip b) := by
    intro y e
    refine ⟨y, ?_, fun z hz => same _ fun h => hz ?_⟩
    · show b y.old ≠ a y.old
      rw [e]
      exact hx
    · exact old_inj (h.trans e.symm)
  cases x with
  | switch u i => exact absurd (kept u i) hx
  | left u => exact find (.left u) rfl
  | right v => exact find (.right v) rfl
  | latch => exact find .latch rfl
  | button => exact find .button rfl

/-- Plays of the machine for one puzzle are plays of the machine with switches in which the
switches rest. -/
theorem fixed_plays : Run (Moves law (Stands σ)) (shown name) s k t ↔
    Run (Moves (Rested law) Legal) (reading name) (full σ s) k (full σ t) := by
  constructor
  · intro p
    have up : ∀ {a b : Plate n → Bool}, Moves law (Stands σ) a b →
        Moves (Rested law) Legal (full σ a) (full σ b) := fun {a b} ⟨ha, hb, m, ok⟩ =>
      ⟨ha, hb, full_move m, fun _ _ => rfl, by rw [strip_full, strip_full]; exact ok⟩
    induction p with
    | stay => exact .stay
    | still _ h e ih => exact .still ih (up h) e
    | turn _ h e ih => exact .turn ih (up h) e
  · intro p
    have down : ∀ {z k}, Run (Moves (Rested law) Legal) (reading name) (full σ s) k z →
        Set σ z ∧ Run (Moves law (Stands σ)) (shown name) s k (strip z) := by
      intro z k p
      induction p with
      | stay =>
        rw [strip_full]
        exact ⟨fun _ _ => rfl, .stay⟩
      | @still k b c _ h e ih =>
        obtain ⟨set, r⟩ := ih
        obtain ⟨hb, hc, m, kept, ok⟩ := h
        have set' : Set σ c := fun u i => (kept u i).trans (set u i)
        refine ⟨set', .still r ⟨?_, ?_, strip_move m kept, ok⟩ ?_⟩
        · show Legal (full σ (strip b))
          rw [full_strip set]
          exact hb
        · show Legal (full σ (strip c))
          rw [full_strip set']
          exact hc
        · rw [← shown_full name σ, ← shown_full name σ, full_strip set, full_strip set']
          exact e
      | @turn k b c _ h e ih =>
        obtain ⟨set, r⟩ := ih
        obtain ⟨hb, hc, m, kept, ok⟩ := h
        have set' : Set σ c := fun u i => (kept u i).trans (set u i)
        refine ⟨set', .turn r ⟨?_, ?_, strip_move m kept, ok⟩ ?_⟩
        · show Legal (full σ (strip b))
          rw [full_strip set]
          exact hb
        · show Legal (full σ (strip c))
          rw [full_strip set']
          exact hc
        · rw [← shown_full name σ, ← shown_full name σ, full_strip set, full_strip set']
          exact e
    have q := (down p).2
    rwa [strip_full] at q

/-- A looser house rule allows all plays of a stricter one. -/
theorem run_loose {S : Type} {one two : S → S → Prop} {read : S → P} (le : ∀ a b, one a b → two a b)
    {a b : S} {k : Nat} (p : Run one read a k b) : Run two read a k b := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih (le _ _ h) e
  | turn _ h e ih => exact .turn ih (le _ _ h) e

/-- **With the latch the machine is the puzzle.** -/
theorem catch_plays (wheel : ∀ s t, Turning s t → law s t) (latch : ∀ s t, law s t → Catch s t)
    (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) (hs : Stands (code name Z) s)
    (ht : Stands (code name Z) t) :
    Run (Moves law (Stands (code name Z))) (shown name) s k t ↔
      Z.Route (shown name s) k (shown name t) :=
  fixed_plays.trans (latch_plays (law := Rested law) (fun _ _ h => ⟨h.1, wheel _ _ h.2⟩)
    (fun _ _ h => ⟨h.1, latch _ _ h.2⟩) onto Z hs ht (fun _ _ => rfl) (fun _ _ => rfl) k)

/-- **Without a house rule the machine is the puzzle with every move made reversible.** -/
theorem no_catch_plays (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P)
    (hs : Stands (code name Z) s) (ht : Stands (code name Z) t) :
    Run (Moves Free (Stands (code name Z))) (shown name) s k t ↔
      (both Z).Route (shown name s) k (shown name t) := by
  refine fixed_plays.trans (Iff.trans ⟨run_loose ?_, run_loose ?_⟩
    (free_plays onto Z hs ht (fun _ _ => rfl) (fun _ _ => rfl) k))
  · exact fun _ _ ⟨a, b, m, ok⟩ => ⟨a, b, m, ok.1⟩
  · exact fun _ _ ⟨a, b, m, ok⟩ => ⟨a, b, m, ok, trivial⟩

end plays

/-! ### The box -/

/-- **The box for one puzzle.** It has one plate for every plate of the machine, one shadow for each
of them, and the rods of `rods`. -/
noncomputable abbrev kitBox (σ : Fin (n + 3) → Fin (n + 2) → Bool) : Box (Plate n) := box (rods σ)

/-- **What it means that a box is a puzzle.** The box `B` has the house rule `law` about its shown
plates, and the player reads a position from them. The box shows every position. Between any two
full arrangements there is a play that changes the shown position exactly `k` times if and only if
the puzzle has a solution with `k` moves. -/
structure Plays (B : Box V) (law : (V → Bool) → (V → Bool) → Prop) (read : (V → Bool) → P)
    (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  same : ∀ k a b, B.Fits a → B.Fits b →
    (Run (Box.Slides B law) (fun a => read (B.look a)) a k b ↔
      Z.Route (read (B.look a)) k (read (B.look b)))

theorem rods_small {σ : Fin (n + 3) → Fin (n + 2) → Bool} : ∀ c, c ∈ rods σ → c.length ≤ 3 :=
  fun c hc => (rods_kind c hc).1.small

theorem rods_same {σ : Fin (n + 3) → Fin (n + 2) → Bool} :
    SamePuzzle (Stands σ) (Written (rods σ)) :=
  (fixed_faithful.kit (fun c hc => (machine_neat c hc).short)
    fun c hc => (machine_neat c hc).1.sharp).same

/-- From the machine to the box. -/
theorem box_plays {law : (Plate n → Bool) → (Plate n → Bool) → Prop} {name : Fin (n + 3) → P}
    {Z : Puzzle P} {σ : Fin (n + 3) → Fin (n + 2) → Bool} (refl : ∀ s, law s s)
    (onto : ∀ p, ∃ u, name u = p)
    (plays : ∀ {s t : Plate n → Bool}, Stands σ s → Stands σ t → ∀ k,
      (Run (Moves law (Stands σ)) (shown name) s k t ↔
        Z.Route (shown name s) k (shown name t))) :
    Plays (kitBox σ) law (shown name) Z := by
  have same := (rules_box (rods σ) rods_small rods_same).1
  constructor
  · intro p
    obtain ⟨u, hu⟩ := onto p
    have e : full σ (strip (calm σ u)) = calm σ u := full_strip fun _ _ => rfl
    have legal : Stands σ (strip (calm σ u)) := by
      show Legal (full σ _)
      rw [e]
      exact calm_legal σ u
    obtain ⟨a, fits, shows⟩ := (same.positions _).1 legal
    refine ⟨a, fits, ?_⟩
    rw [look_of shows, ← shown_full name σ, e]
    exact (congrArg name (calm_seen σ u)).trans hu
  · intro k a b fa fb
    exact (slides_iff same refl fa fb).trans
      (plays (look_legal same fa).2 (look_legal same fb).2 k)

/-- Without a house rule a play of the box is a play in the sense of `PlatesOnRods.lean`. -/
theorem plays_free {B : Box V} {read : (V → Bool) → P} {Z : Puzzle P} :
    Plays B Free read Z ↔ B.Plays read Z := by
  have same : ∀ {k a b}, B.Fits a → (Run (Box.Slides B Free) (fun a => read (B.look a)) a k b ↔
      B.Turns read a k b) := by
    intro k a b fa
    constructor
    · intro p
      induction p with
      | stay => exact .stay fa
      | still _ h e ih =>
        obtain ⟨_, fc, ⟨p, m⟩, _⟩ := h
        exact .still ih m fc e
      | turn _ h e ih =>
        obtain ⟨_, fc, ⟨p, m⟩, _⟩ := h
        exact .turn ih m fc e
    · intro p
      induction p with
      | stay _ => exact .stay
      | still q m fc e ih => exact .still ih ⟨q.finish, fc, ⟨_, m⟩, trivial⟩ e
      | turn q m fc e ih => exact .turn ih ⟨q.finish, fc, ⟨_, m⟩, trivial⟩ e
  exact ⟨fun h => ⟨h.shows, fun k a b fa fb => (same fa).symm.trans (h.same k a b fa fb)⟩,
    fun h => ⟨h.shows, fun k a b fa fb => (same fa).trans (h.same k a b fa fb)⟩⟩

/-- A box is one puzzle only. -/
theorem Plays.one {B : Box V} {law : (V → Bool) → (V → Bool) → Prop} {read : (V → Bool) → P}
    {Y Z : Puzzle P} (h : Plays B law read Y) (h' : Plays B law read Z) (p q : P)
    (m : Y.move p q) : Z.move p q := by
  obtain ⟨a, fa, rfl⟩ := h.shows p
  obtain ⟨b, fb, rfl⟩ := h.shows q
  have r := (h'.same 1 a b fa fb).1 ((h.same 1 a b fa fb).2 (.move .stay m))
  cases r with
  | move r m =>
    cases r
    exact m

/-- **The box is solved like the puzzle.** From any arrangement the box can reach a goal with
exactly `k` moves if and only if the puzzle can. So the box has a solution exactly when the puzzle
has one, the shortest solutions are equally long, and the box has no dead ends of its own. -/
theorem Plays.goals {B : Box V} {law : (V → Bool) → (V → Bool) → Prop} {read : (V → Bool) → P}
    {Z : Puzzle P} (h : Plays B law read Z) (goal : P → Prop) {a : B.Part → Place}
    (fa : B.Fits a) (k : Nat) :
    (∃ b, B.Fits b ∧ goal (read (B.look b)) ∧
      Run (Box.Slides B law) (fun a => read (B.look a)) a k b) ↔
      ∃ q, goal q ∧ Z.Route (read (B.look a)) k q := by
  constructor
  · intro ⟨b, fb, g, r⟩
    exact ⟨_, g, (h.same k a b fa fb).1 r⟩
  · intro ⟨q, g, r⟩
    obtain ⟨b, fb, rfl⟩ := h.shows q
    exact ⟨b, fb, g, (h.same k a b fa fb).2 r⟩

/-- The steps of the puzzle, each once. If different numbers have different names, then these are
the moves of the puzzle. -/
theorem steps_iff {name : Fin (n + 3) → P} {Z : Puzzle P} {u v : Fin (n + 3)} :
    (u, v) ∈ links (code name Z) ↔ u ≠ v ∧ (name u = name v ∨ Z.move (name u) (name v)) := by
  rw [mem_links, code_linked]

theorem box_size (σ : Fin (n + 3) → Fin (n + 2) → Bool) :
    size (kitBox σ).Part + (links σ).length = 2 * ((n + 3) * (n + 3)) + 13 * n + 23 := by
  have g := gaps_length σ
  have f := frame_length (n := n)
  have h : (n + 3) * (n + 3) = (n + 3) * (n + 2) + (n + 3) := Nat.mul_succ _ _
  have len : (rods σ).length = size (Plate n) + size (Helper n) + (gaps σ ++ frame n).length :=
    kit_length _
  rw [(rules_box (rods σ) rods_small rods_same).2.2.2, len, List.length_append, h]
  simp only [size_sum, size_plate, size_fin]
  omega

/-- **Plates, two kinds of rods and one latch make every puzzle.** Take any puzzle with at most
`N = n + 3` positions. Its moves may be reversible or not. There is one closed box of loose solid
blocks for it.
* Every rod is a blocker or a three-way rod, and it touches different plates.
* The box has `2 N ^ 2 + 13 N - 16` parts, less one for every step that the puzzle allows.
* The walls, the plates and the rods are connected blocks, and the box can be put together from
  above after one level cut.
* With the latch as the only house rule the box is the puzzle. The exact rule for the latch does not
  matter.
* Without any house rule the box is the puzzle with every move made reversible. So it is the puzzle
  itself exactly when all moves of the puzzle are reversible. -/
theorem kit_of_four (n : Nat) {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    (Z : Puzzle P) :
    (∀ c, c ∈ rods (code name Z) → Kind c ∧ Apart c) ∧
    size (kitBox (code name Z)).Part + (links (code name Z)).length =
      2 * ((n + 3) * (n + 3)) + 13 * n + 23 ∧
    (∃ lo hi, (kitBox (code name Z)).Made lo hi) ∧
    (∀ a, (kitBox (code name Z)).Fits a →
      (∀ p, Whole (piece (rods (code name Z)) a p)) ∧
        Lifts (piece (rods (code name Z)) a) Piece.turn) ∧
    (∀ law, (∀ s t, Turning s t → law s t) → (∀ s t, law s t → Catch s t) →
      Plays (kitBox (code name Z)) law (shown name) Z) ∧
    Plays (kitBox (code name Z)) Free (shown name) (both Z) ∧
    (Plays (kitBox (code name Z)) Free (shown name) Z ↔ Z.Undoable) := by
  have free : Plays (kitBox (code name Z)) Free (shown name) (both Z) :=
    box_plays (fun _ => trivial) onto fun hs ht _ => no_catch_plays onto Z hs ht
  refine ⟨rods_kind, box_size _, ⟨_, _, (rules_box _ rods_small rods_same).2.2.1⟩,
    fun _ fits => box_opens rods_small fits, fun law wheel latch => ?_, free, fun h => ?_,
    fun back => ?_⟩
  · exact box_plays (fun s => wheel s s (Or.inl rfl)) onto fun hs ht _ =>
      catch_plays wheel latch onto Z hs ht
  · exact fun p q m => free.one h q p (Or.inr m)
  · have same : both Z = Z := by
      obtain ⟨move, changes⟩ := Z
      have e : (fun p q => move p q ∨ move q p) = move := funext fun p => funext fun q =>
        propext ⟨fun h => h.elim id (back q p), Or.inl⟩
      simp only [both, e]
    rw [same] at free
    exact free

/-- Every finite type of positions can be numbered from 0 to `n + 2` with repetitions. -/
theorem numbered [Listed P] (p : P) : ∃ (n : Nat) (name : Fin (n + 3) → P),
    n = size P - 3 ∧ ∀ q, ∃ u, name u = q := by
  refine ⟨size P - 3, fun u => (Listed.all[u.val]?).getD p, rfl, fun q => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
  have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
  refine ⟨⟨i, by omega⟩, ?_⟩
  show (Listed.all[i]?).getD p = q
  rw [← List.get?_eq_getElem?, hi]
  rfl

/-- **Every finite puzzle is a closed box of plates with two kinds of rods and one latch.** -/
theorem every_puzzle [Listed P] (p : P) (Z : Puzzle P) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool),
      n = size P - 3 ∧ (∀ c, c ∈ rods σ → Kind c ∧ Apart c) ∧
      size (kitBox σ).Part ≤ 2 * ((n + 3) * (n + 3)) + 13 * n + 23 ∧
      Plays (kitBox σ) Catch (shown name) Z := by
  obtain ⟨n, name, hn, onto⟩ := numbered p
  have h := kit_of_four n onto Z
  exact ⟨n, name, code name Z, hn, h.1, by have := h.2.1; omega,
    h.2.2.2.2.1 Catch turning_catch fun _ _ h => h⟩

/-- **Every finite reversible puzzle is a closed box of plates with two kinds of rods and no house
rule.** The latch plate is a plate like all others, and it comes out at any time. -/
theorem every_reversible [Listed P] (p : P) (Z : Puzzle P) (back : Z.Undoable) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool),
      n = size P - 3 ∧ (∀ c, c ∈ rods σ → Kind c ∧ Apart c) ∧
      size (kitBox σ).Part ≤ 2 * ((n + 3) * (n + 3)) + 13 * n + 23 ∧
      (kitBox σ).Plays (shown name) Z := by
  obtain ⟨n, name, hn, onto⟩ := numbered p
  have h := kit_of_four n onto Z
  exact ⟨n, name, code name Z, hn, h.1, by have := h.2.1; omega,
    plays_free.1 (h.2.2.2.2.2.2.2 back)⟩

/-- **A finite puzzle is a box of plates with two kinds of rods and no house rule exactly when its
moves are reversible.** -/
theorem reversible_iff [Listed P] (p : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (V H : Type) (_ : Listed V) (_ : Listed H) (F : List (Rule (V ⊕ H)))
      (read : (V → Bool) → P), (∀ c, c ∈ F → Kind c ∧ Apart c) ∧ (box F).Plays read Z := by
  constructor
  · intro back
    obtain ⟨n, name, σ, _, kind, _, plays⟩ := every_reversible p Z back
    exact ⟨_, _, inferInstance, inferInstance, rods σ, shown name, kind, plays⟩
  · rintro ⟨_, _, _, _, _, _, _, plays⟩
    exact undoable_of_box plays

/-! ### How to read the box -/

/-- **The rods of the box, one family after the other.** The plate `seat a` is the plate `a` itself,
and `shade a` is its shadow.
* A blocker for every plate and its shadow is written in `kit`.
* A blocker joins the plate `u` on the left and another plate on the right if there is no step.
* One of these is in: the shadow of `u` on the left, the shadow of `v` on the left, the latch.
* One of these is in: the shadow of `u` on the right, the shadow of `v` on the right, the shadow of
  the latch.
* One of these is in: the shadow of the button, the shadow of `v` on the right, `v` on the left.

The other three-way rods are the two chains of `OneLatch.lean`. They keep some plate of each row
in. -/
theorem rods_written (u v : Fin (n + 3)) (i : Fin (n + 2)) :
    rod (gapRule u i) =
      [(seat (.inl (.left u)), false), (seat (.inl (.right (other u i))), false)] ∧
    rod (leftOne (u, v)) =
      [(shade (.inl (.left u)), true), (shade (.inl (.left v)), true), (seat (.inl .latch), true)] ∧
    rod (rightOne (u, v)) = [(shade (.inl (.right u)), true), (shade (.inl (.right v)), true),
      (shade (.inl .latch), true)] ∧
    rod (agree v) = [(shade (.inl .button), true), (shade (.inl (.right v)), true),
      (seat (.inl (.left v)), true)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The blockers between the two rows are the map of the puzzle.** Different numbers stand for
different positions. There is a blocker between the plate `u` on the left and another plate `v` on
the right exactly when the puzzle has no move from the position `u` to the position `v`. All other
rods are the same for all puzzles with the same number of positions. -/
theorem blockers_are_the_map {name : Fin (n + 3) → P} (inj : ∀ u v, name u = name v → u = v)
    (Z : Puzzle P) (u v : Fin (n + 3)) :
    [(seat (.inl (.left u)), false), (seat (.inl (.right v)), false)] ∈ rods (code name Z) ↔
      u ≠ v ∧ ¬ Z.move (name u) (name v) := by
  have open_iff : ∀ i, code name Z u i = false ↔ ¬ Z.move (name u) (name (other u i)) := by
    intro i
    simp only [code, decide_eq_false_iff_not, not_or]
    exact ⟨fun h => h.2, fun h => ⟨fun e => other_ne u i (inj _ _ e).symm, h⟩⟩
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, _, e⟩ := List.mem_map.1 h
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
      exact absurd e.2.symm (seat_shade _ _)
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 h
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨w, _, hc⟩ := List.mem_bind.1 hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        rw [(rods_written w w i).1] at e
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
        have eu := Plate.left.inj (Sum.inl.inj (seat_inj e.1))
        have ev := Plate.right.inj (Sum.inl.inj (seat_inj e.2))
        subst eu ev
        have off := (List.mem_filter.1 hi).2
        refine ⟨fun e => other_ne _ _ e.symm, (open_iff i).1 ?_⟩
        simpa using off
      · have three := (rod_apart ⟨(frame_neat hc).1, Or.inl (frame_neat hc).2⟩).2
        rw [e, (frame_neat hc).2] at three
        exact absurd three (by simp)
  · intro ⟨ne, no⟩
    obtain ⟨i, rfl⟩ := other_onto ne
    refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨gapRule u i, ?_, rfl⟩))
    refine List.mem_append.2 (Or.inl (List.mem_bind.2 ⟨u, fins_complete _ _, List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨fins_complete _ _, ?_⟩, rfl⟩⟩))
    rw [(open_iff i).2 no]
    rfl

/-- A small example. A turnstile has three positions and turns in one direction only. -/
def turnstile : Puzzle (Fin 3) where
  move p q := q.val = (p.val + 1) % 3
  changes := by decide

/-- **The turnstile is a box with 38 solid parts.** It has 16 plates, 11 blockers, 11 three-way rods
and one latch. -/
theorem turnstile_box : ∃ σ : Fin 3 → Fin 2 → Bool,
    size (kitBox (n := 0) σ).Part = 38 ∧
    ((rods (n := 0) σ).filter fun c => c.length == 2).length = 11 ∧
    ((rods (n := 0) σ).filter fun c => c.length == 3).length = 11 ∧
    Plays (kitBox (n := 0) σ) Catch (shown fun u => u) turnstile := by
  have onto : ∀ p : Fin 3, ∃ u : Fin (0 + 3), (fun u => u) u = p := fun p => ⟨p, rfl⟩
  have h := kit_of_four 0 onto turnstile
  have e : code (n := 0) (fun u => u) turnstile =
      fun u i => decide ((other u i).val = (u.val + 1) % 3) := by
    funext u i
    rw [Bool.eq_iff_iff]
    simp only [code, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun e => absurd e.symm (other_ne u i)) id, Or.inr⟩
  have steps : (links (code (n := 0) (fun u => u) turnstile)).length = 3 := by
    rw [e]
    decide
  have parts := parts_list (n := 0) (code (fun u => u) turnstile)
  rw [steps] at h parts
  exact ⟨_, by have := h.2.1; omega, by have := parts.2.1; omega, parts.2.2,
    h.2.2.2.2.1 Catch turning_catch fun _ _ h => h⟩

end BuildingBlocks

#print axioms BuildingBlocks.two_kinds
#print axioms BuildingBlocks.kit_of_four
#print axioms BuildingBlocks.parts_list
#print axioms BuildingBlocks.blockers_are_the_map
#print axioms BuildingBlocks.every_puzzle
#print axioms BuildingBlocks.every_reversible
#print axioms BuildingBlocks.reversible_iff
#print axioms BuildingBlocks.turnstile_box
