-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StepGraphs
import RelayCut
/-!
**Two rulers and a latch are any puzzle, also when the rulers are cut into short bars.**

A machine is a family of straight bars with rules between pairs, as in PairGates.lean. A puzzle is a
graph on `n` named states without loops and parallel moves, and every move can be undone. Here the
bars, their tracks and the reading stay the same for all puzzles. Only the contacts between pairs
of bars change.

* `three_bars`: two rulers with `3 n - 1` places each and a latch with three places are any given
  puzzle with `n` states.
* `many_bars`: for every number `N` from 3 to `6 n - 1` there are `N` bars with one reading for all
  that can be every puzzle with `n` states. The longest bar has at most `longest n N` places.
* `bars_times_places_upper`: in these machines `N` times the places of the longest bar is at most
  `24 n`, and at most `12 n + 8` if `N` is at most `2 n + 2`.
* `three_places`: `6 n - 1` bars with at most three places each can be every puzzle with `n` states.
* `label_law`: let `N` bars have at most `l` places each, and let each place carry one of `A` labels.
  The labels and the contacts may be new for each puzzle. The state follows from the labels by one
  fixed rule. If every puzzle with `n` states can be shown in this way, then `2 ^ (n - 1)` is at most
  `A * 2 ^ (N l)`. In other words `N l` is at least `n - 1 - log₂ A`. `label_law_bits` says it for
  labels of `a` bits: `N l` is at least `n - 1 - a`.

What the words mean.

* `IsPuzzle` is the strict sense, used for the machines. The legal poses split into one station for
  each state and one corridor for each move. Each of them is connected, and every loop of moves in
  it contracts over legal squares. One step joins a corridor to the station at each of its ends, and
  no other step leads from one of them to another. Every legal square stays in one of them. The
  station of a state is exactly the set of legal poses with its name. This is `Reading.Exact` of
  StepGraphs.lean, so the statements there about plays, neighbours and loops all apply.
* `Shows` is a weak sense, used for the lower bound, which makes the bound stronger. Two different
  states are joined by a move exactly when some play leads from one to the other and meets no third
  state. `IsPuzzle.shows` says that the strict sense implies the weak one.

How the proofs work. At latch 0 the first ruler shows the state and the second runs free, and at
latch 2 it is the other way around. Only marks let the latch through. So a pose with the latch in the
middle is a pair of marks, and it is either the middle of a station or a whole corridor. `Ruler`
lists what is needed of a ruler. It also fits a ruler that can stop halfway on some steps, with the
contacts of both ends. By RelayCut.lean such a ruler moves exactly like a row of short bars that take
turns. For the lower bound, different puzzles need different labels or tables of contacts, and both
are counted.

What is not covered. Loops of moves and squares are treated, but not the topological space of all
filled cubes. Loops and parallel moves of the puzzle, and the shorter machine with `4 n + 7` places,
are not treated. The bound for one reading without labels, `N l` at least `n`, is in
BarsTimesPlaces.lean. If every puzzle may choose its own stations freely, these bounds do not apply.
Nothing is said about solid bars. See research/bars/relay_bars.md.
-/

namespace RulersAndLatch

open PairGates
open StepGraphs (Simple Homotopic Path)
open RelayCut (Cut low high stand low_high low_zero low_stand low_cases stand_le halved relay spread
  merge spot spread_legal halved_legal merge_legal spread_merge merge_spread slide_merge spot_next
  top_cases front_cases)

/-! ## Puzzles, machines and readings -/

/-- A puzzle on `n` named states without loops and parallel moves. All moves can be undone. -/
structure Net (n : Nat) where
  move : Fin n → Fin n → Prop
  undo : ∀ {i j}, move i j → move j i
  irr : ∀ i, ¬ move i i

/-- The same puzzle as a graph in the sense of `StepGraphs`. Each pair of states with a move is one
edge. It runs from the smaller name to the larger one. -/
def Net.graph {n : Nat} (G : Net n) : StepGraphs.Graph where
  V := Fin n
  E := { e : Fin n × Fin n // e.1.val < e.2.val ∧ G.move e.1 e.2 }
  tail e := e.val.1
  head e := e.val.2

/-- A single step: one bar moves by one place and all other bars rest. -/
def Step {I : Type} (p q : I → Nat) : Prop := ∃ i, Slide i p q

theorem Step.symm {I : Type} {p q : I → Nat} (h : Step p q) : Step q p :=
  h.elim fun i s => ⟨i, s.back⟩

/-- A reading gives to every pose the name of a state, or no name. -/
abbrev Naming (I : Type) (n : Nat) := (I → Nat) → Option (Fin n)

/-- **The machine is the puzzle, and the reading names its states.** The legal poses split into one
station for each state and one corridor for each move. Every one of them is connected and simply
connected, one step joins a corridor to the station at each of its ends, and there are no other steps
between them. Every legal square of two moves stays in one of them. The station of `v` consists
of the legal poses with the name `v`. -/
def IsPuzzle {I : Type} {n : Nat} (M : Machine I) (read : Naming I n) (G : Net n) : Prop :=
  ∃ R : StepGraphs.Reading Step M.Legal G.graph, R.Exact ∧
    ∀ (v : Fin n) p, M.Legal p → (R.cells (.station v) p ↔ read p = some v)

/-- Some play leads from a pose with the name `i` to a pose with the name `j` and meets no pose
with a third name. -/
def Passage {I : Type} {n : Nat} (M : Machine I) (read : Naming I n) (i j : Fin n) : Prop :=
  ∃ p q, read p = some i ∧ read q = some j ∧
    StepGraphs.Path Step (fun x => M.Legal x ∧ ∀ w, read x = some w → w = i ∨ w = j) p q

/-- A much weaker demand than `IsPuzzle`: two different states have a direct passage exactly when
they are joined by a move. -/
def Shows {I : Type} {n : Nat} (M : Machine I) (read : Naming I n) (G : Net n) : Prop :=
  ∀ i j, i ≠ j → (G.move i j ↔ Passage M read i j)

theorem IsPuzzle.shows {I : Type} {n : Nat} {M : Machine I} {read : Naming I n} {G : Net n}
    (h : IsPuzzle M read G) : Shows M read G := by
  obtain ⟨R, ex, names⟩ := h
  intro i j ne
  have edge : G.move i j ↔ ∃ e : G.graph.E, (G.graph.tail e = i ∧ G.graph.head e = j) ∨
      (G.graph.tail e = j ∧ G.graph.head e = i) := by
    constructor
    · intro m
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact ⟨⟨(i, j), lt, m⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd (Fin.ext eq) ne
      · exact ⟨⟨(j, i), gt, G.undo m⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨e, _, m⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact m
      · exact G.undo m
  have sets : (fun x => M.Legal x ∧ ∀ w, R.cells (.station w) x → w = i ∨ w = j) =
      fun x => M.Legal x ∧ ∀ w, read x = some w → w = i ∨ w = j := by
    funext x
    refine propext ⟨fun h => ⟨h.1, fun w r => h.2 w ((names w x h.1).2 r)⟩,
      fun h => ⟨h.1, fun w r => h.2 w ((names w x h.1).1 r)⟩⟩
  constructor
  · intro m
    obtain ⟨p, hp⟩ := (ex.simple (.station i)).some
    obtain ⟨q, hq⟩ := (ex.simple (.station j)).some
    have path := (R.neighbours ex Step.symm hp hq).2 (Or.inr (edge.1 m))
    rw [sets] at path
    exact ⟨p, q, (names i p (R.legal hp)).1 hp, (names j q (R.legal hq)).1 hq, path⟩
  · rintro ⟨p, q, hp, hq, path⟩
    have lp : M.Legal p := by obtain ⟨_, a⟩ := path; exact a.first.1
    have lq : M.Legal q := by obtain ⟨_, a⟩ := path; exact a.last.1
    rw [← sets] at path
    rcases (R.neighbours ex Step.symm ((names i p lp).2 hp) ((names j q lq).2 hq)).1 path with e | e
    · exact absurd e ne
    · exact edge.2 e

/-! ## Counting -/

/-- Every entry of a list passes a test or fails it. -/
theorem split_length {C : Type} (t : C → Bool) : ∀ l : List C,
    (l.filter t).length + (l.filter fun c => !t c).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length t l
    cases h : t c
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp),
        List.length_cons, List.length_cons]
      omega

section
variable {S : Type} [DecidableEq S]

/-- Entry `a` is set to `c`. -/
def set {C : Type} (a : S) (c : C) (x : S → C) : S → C := fun s => if s = a then c else x s

open Classical in
/-- **Settings need names.** If different choices from a list without repetition have different
names, then a list with all the names has at least `2 ^ length` entries. -/
theorem names_needed : ∀ (l : List S), l.Nodup → ∀ {C : Type} (f : (S → Bool) → C) (all : List C),
    (∀ x y, (∀ s, x s = true → s ∈ l) → (∀ s, y s = true → s ∈ l) → f x = f y → x = y) →
    (∀ x, (∀ s, x s = true → s ∈ l) → f x ∈ all) → 2 ^ l.length ≤ all.length
  | [], _, _, f, all, _, mem => by
    have h := mem (fun _ => false) fun _ h => Bool.noConfusion h
    exact List.length_pos_of_mem h
  | a :: l, nodup, C, f, all, inj, mem => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    have off : ∀ x : S → Bool, (∀ s, x s = true → s ∈ l) → x a = false := by
      intro x hx
      cases h : x a with
      | false => rfl
      | true => exact absurd (hx a h) new
    have inside : ∀ x : S → Bool, (∀ s, x s = true → s ∈ l) →
        ∀ s, set a true x s = true → s ∈ a :: l := by
      intro x hx s hs
      unfold set at hs
      by_cases e : s = a
      · rw [e]; exact List.mem_cons_self _ _
      · rw [if_neg e] at hs; exact List.mem_cons_of_mem _ (hx s hs)
    have wide : ∀ x : S → Bool, (∀ s, x s = true → s ∈ l) → ∀ s, x s = true → s ∈ a :: l :=
      fun x hx s hs => List.mem_cons_of_mem _ (hx s hs)
    let t : C → Bool := fun c => decide (∃ x : S → Bool, (∀ s, x s = true → s ∈ l) ∧ f x = c)
    have h1 := names_needed l nodup f (all.filter t)
      (fun x y hx hy h => inj x y (wide x hx) (wide y hy) h)
      (fun x hx => List.mem_filter.2 ⟨mem x (wide x hx), decide_eq_true ⟨x, hx, rfl⟩⟩)
    have h2 := names_needed l nodup (fun x => f (set a true x)) (all.filter fun c => !t c)
      (fun x y hx hy h => by
        have e := inj _ _ (inside x hx) (inside y hy) h
        funext s
        by_cases c : s = a
        · rw [c, off x hx, off y hy]
        · have := congrFun e s
          unfold set at this
          rwa [if_neg c, if_neg c] at this)
      (fun x hx => List.mem_filter.2 ⟨mem _ (inside x hx), by
        have no : ¬ ∃ y : S → Bool, (∀ s, y s = true → s ∈ l) ∧ f y = f (set a true x) := by
          rintro ⟨y, hy, h⟩
          have e := congrFun (inj y _ (wide y hy) (inside x hx) h) a
          unfold set at e
          rw [if_pos rfl, off y hy] at e
          exact Bool.noConfusion e
        show (!decide (∃ y : S → Bool, (∀ s, y s = true → s ∈ l) ∧ f y = f (set a true x))) = true
        rw [decide_eq_false no]
        rfl⟩)
    have h3 := split_length t all
    rw [List.length_cons, Nat.pow_succ]
    omega

/-- All ways to choose an entry of `L` for each member of a list. Everywhere else the value
is `d`. -/
def choices {C : Type} (L : List C) (d : C) : List S → List (S → C)
  | [] => [fun _ => d]
  | a :: l => L.bind fun c => (choices L d l).map (set a c)

theorem bind_length {A B : Type} {f : A → List B} {k : Nat} (h : ∀ a, (f a).length = k) :
    ∀ L : List A, (L.bind f).length = L.length * k
  | [] => by simp
  | a :: L => by
    rw [List.bind_cons, List.length_append, h, bind_length h L, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem choices_length {C : Type} (L : List C) (d : C) : ∀ l : List S,
    (choices L d l).length = L.length ^ l.length
  | [] => rfl
  | a :: l => by
    unfold choices
    rw [bind_length (k := L.length ^ l.length) (fun c => by
      rw [List.length_map, choices_length L d l]), List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem mem_choices {C : Type} {L : List C} (every : ∀ c, c ∈ L) (d : C) : ∀ (l : List S) (x : S → C),
    (∀ s, s ∉ l → x s = d) → x ∈ choices L d l
  | [], x, h => by
    have e : x = fun _ => d := funext fun s => h s (List.not_mem_nil s)
    rw [e]; exact List.mem_cons_self _ _
  | a :: l, x, h => by
    refine List.mem_bind.2 ⟨x a, every _, List.mem_map.2 ⟨set a d x, ?_, ?_⟩⟩
    · refine mem_choices every d l _ fun s hs => ?_
      unfold set
      by_cases e : s = a
      · rw [if_pos e]
      · rw [if_neg e]; exact h s fun k => (List.mem_cons.1 k).elim e hs
    · funext s
      unfold set
      by_cases e : s = a
      · rw [if_pos e, e]
      · rw [if_neg e, if_neg e]

end

/-- All pairs `(i, j)` with `i < j < n`. -/
def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => pairs n ++ (List.range n).map fun i => (i, n)

theorem mem_pairs {i j : Nat} : ∀ {n : Nat}, (i, j) ∈ pairs n ↔ i < j ∧ j < n
  | 0 => by simp [pairs]
  | n + 1 => by
    have ih := mem_pairs (i := i) (j := j) (n := n)
    unfold pairs
    rw [List.mem_append, ih, List.mem_map]
    constructor
    · rintro (h | ⟨k, hk, e⟩)
      · omega
      · have := List.mem_range.1 hk
        cases e
        omega
    · intro h
      by_cases c : j < n
      · exact Or.inl ⟨h.1, c⟩
      · have e : j = n := by omega
        subst e
        exact Or.inr ⟨i, List.mem_range.2 h.1, rfl⟩

theorem pairs_nodup : ∀ n, (pairs n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    unfold pairs List.Nodup
    rw [List.pairwise_append]
    refine ⟨pairs_nodup n, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_range n).imp fun h e => h (congrArg Prod.fst e)
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' e
      have := mem_pairs.1 h
      obtain ⟨k, _, e'⟩ := List.mem_map.1 h'
      cases e'
      cases e
      omega

theorem pairs_length : ∀ n, 2 * (pairs n).length = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := pairs_length (n + 1)
    have e : (pairs (n + 2)).length = (pairs (n + 1)).length + (n + 1) := by
      show (pairs (n + 1) ++ (List.range (n + 1)).map fun i => (i, n + 1)).length = _
      rw [List.length_append, List.length_map, List.length_range]
    have e1 : n + 1 - 1 = n := rfl
    have e2 : n + 2 - 1 = n + 1 := rfl
    rw [e1] at ih
    rw [e, e2, Nat.mul_add, ih, Nat.mul_comm (n + 1) n, ← Nat.add_mul]

/-- The puzzle in which the chosen pairs are joined. -/
def chosen (n : Nat) (x : Nat × Nat → Bool) : Net n where
  move i j := (i.val < j.val ∧ x (i.val, j.val) = true) ∨ (j.val < i.val ∧ x (j.val, i.val) = true)
  undo h := h.symm
  irr i h := by omega

theorem chosen_inj {n : Nat} {x y : Nat × Nat → Bool} (hx : ∀ s, x s = true → s ∈ pairs n)
    (hy : ∀ s, y s = true → s ∈ pairs n)
    (h : ∀ i j, i ≠ j → ((chosen n x).move i j ↔ (chosen n y).move i j)) : x = y := by
  have go : ∀ {x y : Nat × Nat → Bool}, (∀ s, x s = true → s ∈ pairs n) →
      (∀ i j, i ≠ j → ((chosen n x).move i j ↔ (chosen n y).move i j)) →
      ∀ s, x s = true → y s = true := by
    intro x y hx h s hs
    obtain ⟨i, j⟩ := s
    have m := mem_pairs.1 (hx _ hs)
    have lt : i < n := by omega
    have k := (h ⟨i, lt⟩ ⟨j, m.2⟩ (fun e => by have := congrArg Fin.val e; simp only at this; omega)).1
      (Or.inl ⟨m.1, hs⟩)
    rcases k with k | k
    · exact k.2
    · exact absurd k.1 (by simp only; omega)
  funext s
  have a := go hx h s
  have b := go hy (fun i j ne => (h i j ne).symm) s
  cases p : x s <;> cases q : y s
  · rfl
  · exact (b q).symm.trans p |>.symm
  · exact p.symm.trans ((a p).symm.trans q |> fun e => by rw [p]; exact e)
  · rfl

/-! ## The contact table -/

/-- All places of contact: two bars `i < j` of `N` and a place below `l` on each. -/
def spots (N l : Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  (pairs N).bind fun e => (List.range l).bind fun a => (List.range l).map fun b => (e, (a, b))

theorem spots_length (N l : Nat) : (spots N l).length = (pairs N).length * (l * l) := by
  unfold spots
  refine bind_length (fun e => ?_) _
  rw [bind_length (k := l) (fun a => by rw [List.length_map, List.length_range]), List.length_range]

theorem mem_spots {N l i j a b : Nat} (h : i < j) (hj : j < N) (ha : a < l) (hb : b < l) :
    ((i, j), (a, b)) ∈ spots N l :=
  List.mem_bind.2 ⟨(i, j), mem_pairs.2 ⟨h, hj⟩, List.mem_bind.2 ⟨a, List.mem_range.2 ha,
    List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩⟩⟩

/-- The table of the contacts of `N` bars with at most `l` places each, written with bits. -/
noncomputable def table {N : Nat} (l : Nat) (ok : Fin N → Fin N → Nat → Nat → Prop) :
    (Nat × Nat) × (Nat × Nat) → Bool := fun s => @decide (s ∈ spots N l ∧
  ∃ (i j : Fin N), i.val = s.1.1 ∧ j.val = s.1.2 ∧ ok i j s.2.1 s.2.2 ∧ ok j i s.2.2 s.2.1)
  (Classical.propDecidable _)

theorem table_in {N l : Nat} {ok : Fin N → Fin N → Nat → Nat → Prop} {s} (h : s ∉ spots N l) :
    table l ok s = false :=
  @decide_eq_false _ (Classical.propDecidable _) fun k => h k.1

theorem table_iff {N l : Nat} {ok : Fin N → Fin N → Nat → Nat → Prop} {i j : Fin N} {a b : Nat}
    (h : i.val < j.val) (ha : a < l) (hb : b < l) :
    table l ok ((i.val, j.val), (a, b)) = true ↔ ok i j a b ∧ ok j i b a := by
  unfold table
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨_, i', j', e, f, k⟩
    have e : i' = i := Fin.ext e
    have f : j' = j := Fin.ext f
    rw [e, f] at k
    exact k
  · intro k
    exact ⟨mem_spots h j.isLt ha hb, i, j, rfl, rfl, k⟩

/-- Machines with the same bars and the same table have the same legal poses. -/
theorem same_table {N l : Nat} {top : Fin N → Nat} (short : ∀ i, top i + 1 ≤ l)
    {ok ok' : Fin N → Fin N → Nat → Nat → Prop} (h : table l ok = table l ok') (p : Fin N → Nat)
    (lp : (Machine.mk top ok).Legal p) : (Machine.mk top ok').Legal p := by
  have small : ∀ i, p i < l := fun i => by
    have a := lp.low i
    have b := short i
    have a : p i ≤ top i := a
    omega
  have up : ∀ i j : Fin N, i.val < j.val → ok' i j (p i) (p j) ∧ ok' j i (p j) (p i) := by
    intro i j lt
    have ne : i ≠ j := fun e => by rw [e] at lt; exact Nat.lt_irrefl _ lt
    have t := (table_iff (ok := ok) lt (small i) (small j)).2
      ⟨lp.fit i j ne, lp.fit j i (Ne.symm ne)⟩
    rw [h] at t
    exact (table_iff lt (small i) (small j)).1 t
  refine ⟨lp.low, fun i j ne => ?_⟩
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (up i j lt).1
  · exact absurd (Fin.ext eq) ne
  · exact (up j i gt).2

/-- All numbers below `A`. -/
def below (A : Nat) : List (Fin A) :=
  (List.range A).pmap Fin.mk fun _ h => List.mem_range.1 h

theorem below_length (A : Nat) : (below A).length = A := by
  unfold below; rw [List.length_pmap, List.length_range]

theorem mem_below {A : Nat} (c : Fin A) : c ∈ below A :=
  List.mem_pmap.2 ⟨c.val, List.mem_range.2 c.isLt, rfl⟩

/-! ## The law -/

/-- Same legal poses and same names, same puzzle. -/
theorem shows_one {I : Type} {n : Nat} {M M' : Machine I} {read : Naming I n} {G H : Net n}
    (legal : M.Legal = M'.Legal) (g : Shows M read G) (h : Shows M' read H) (i j : Fin n)
    (ne : i ≠ j) : G.move i j ↔ H.move i j := by
  rw [g i j ne, h i j ne]
  unfold Passage
  rw [legal]

/-- Same bars, labels and tables of contacts can show only one puzzle. So the tables count
the puzzles. -/
theorem count {n N l A : Nat} (top : Fin N → Nat) (short : ∀ i, top i + 1 ≤ l)
    (name : (Nat × Nat → Fin A) → Naming (Fin N) n) (d : Fin A) (slots : List (Nat × Nat))
    (all : ∀ G : Net n, ∃ ok lab, (∀ s, s ∉ slots → lab s = d) ∧
      Shows (Machine.mk top ok) (name lab) G) :
    2 ^ (pairs n).length ≤ 2 ^ ((pairs N).length * (l * l)) * A ^ slots.length := by
  have pick : ∀ x : Nat × Nat → Bool, ∃ c : ((Nat × Nat) × (Nat × Nat) → Bool) × (Nat × Nat → Fin A),
      c ∈ (choices [false, true] false (spots N l)).bind (fun t =>
        (choices (below A) d slots).map fun lab => (t, lab)) ∧
      ∃ ok, table l ok = c.1 ∧ Shows (Machine.mk top ok) (name c.2) (chosen n x) := by
    intro x
    obtain ⟨ok, lab, hl, h⟩ := all (chosen n x)
    refine ⟨(table l ok, lab), List.mem_bind.2 ⟨table l ok, ?_, List.mem_map.2 ⟨lab, ?_, rfl⟩⟩,
      ok, rfl, h⟩
    · exact mem_choices (fun c => by cases c <;> simp) _ _ _ fun s hs => table_in hs
    · exact mem_choices mem_below _ _ _ hl
  have h := names_needed (pairs n) (pairs_nodup n) (fun x => Classical.choose (pick x)) _
    (fun x y hx hy e => by
      obtain ⟨_, ok, t, s⟩ := Classical.choose_spec (pick x)
      obtain ⟨_, ok', t', s'⟩ := Classical.choose_spec (pick y)
      have e : Classical.choose (pick x) = Classical.choose (pick y) := e
      rw [e] at t s
      have tt : table l ok = table l ok' := t.trans t'.symm
      exact chosen_inj hx hy (shows_one (funext fun p => propext
        ⟨same_table short tt p, same_table short tt.symm p⟩) s s'))
    (fun x _ => (Classical.choose_spec (pick x)).1)
  rwa [bind_length (k := A ^ slots.length) (fun t => by
    rw [List.length_map, choices_length, below_length]), choices_length, spots_length] at h

theorem two_pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  (Nat.pow_le_pow_iff_right (by decide)).1 h

/-- Each of `N` bars with `l` places: squares of the product. -/
theorem square_split (N l : Nat) : N * (N - 1) * (l * l) + N * (l * l) = (N * l) * (N * l) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Nat.add_sub_cancel, ← Nat.add_mul, ← Nat.mul_succ]
    exact Nat.mul_mul_mul_comm _ _ _ _

/-- Two readings that agree on the legal poses show the same. -/
theorem shows_congr {I : Type} {n : Nat} {M : Machine I} {read read' : Naming I n} {G : Net n}
    (same : ∀ p, M.Legal p → read p = read' p) (h : Shows M read G) : Shows M read' G := by
  have go : ∀ {read read' : Naming I n}, (∀ p, M.Legal p → read p = read' p) →
      ∀ i j, Passage M read i j → Passage M read' i j := by
    intro read read' same i j
    rintro ⟨p, q, hp, hq, α, a⟩
    exact ⟨p, q, (same p a.first.1).symm.trans hp, (same q a.last.1).symm.trans hq, α,
      a.mono (fun x h => ⟨h.1, fun w r => h.2 w ((same x h.1).trans r)⟩) fun _ _ _ _ s => s⟩
  intro i j ne
  rw [h i j ne]
  exact ⟨go same i j, go (fun p l => (same p l).symm) i j⟩

/-- All places of `N` bars with `l` places each. -/
def places (N l : Nat) : List (Nat × Nat) :=
  (List.range N).bind fun i => (List.range l).map fun a => (i, a)

theorem places_length (N l : Nat) : (places N l).length = N * l := by
  unfold places
  rw [bind_length (k := l) (fun a => by rw [List.length_map, List.length_range]), List.length_range]

theorem mem_places {N l i a : Nat} (hi : i < N) (ha : a < l) : (i, a) ∈ places N l :=
  List.mem_bind.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩

/-- **Bars times places with printed labels.** Each place of each bar carries one of `A` labels. The
labels and the contacts may be changed for each puzzle, and the state follows from the labels of the
places where the bars stand, by one fixed rule. If every puzzle on `n` named states is shown in this
way, then `2 ^ (n - 1)` is at most `A * 2 ^ (N l)`. So `N l` is at least `n - 1 - log₂ A`. -/
theorem label_law {n N l A : Nat} (some : 0 < A) (top : Fin N → Nat) (short : ∀ i, top i + 1 ≤ l)
    (rule : (Fin N → Fin A) → Option (Fin n))
    (all : ∀ G : Net n, ∃ (ok : Fin N → Fin N → Nat → Nat → Prop) (label : Fin N → Nat → Fin A),
      Shows (Machine.mk top ok) (fun p => rule fun i => label i (p i)) G) :
    2 ^ (n - 1) ≤ A * 2 ^ (N * l) := by
  have h := count top short (fun lab p => rule fun i => lab (i.val, p i)) ⟨0, some⟩ (places N l) (by
    intro G
    obtain ⟨ok, label, h⟩ := all G
    refine ⟨ok, fun s => if h : s.1 < N ∧ s.2 < l then label ⟨s.1, h.1⟩ s.2 else ⟨0, some⟩, ?_, ?_⟩
    · intro s hs
      exact dif_neg fun k => hs (mem_places k.1 k.2)
    · refine shows_congr (fun p lp => ?_) h
      have e : (fun i => label i (p i)) = fun i : Fin N =>
          if h : i.val < N ∧ p i < l then label ⟨i.val, h.1⟩ (p i) else ⟨0, some⟩ := by
        funext i
        have a : p i ≤ top i := lp.low i
        have b := short i
        rw [dif_pos ⟨i.isLt, by omega⟩]
      exact congrArg rule e)
  rw [places_length] at h
  apply Classical.byContradiction
  intro no
  -- `A` is less than `2 ^ k` for the missing number `k` of bits
  have less : N * l < n - 1 := by
    apply Classical.byContradiction
    intro c
    have a : 2 ^ (n - 1) ≤ 2 ^ (N * l) := Nat.pow_le_pow_right (by decide) (by omega)
    have b : 1 * 2 ^ (N * l) ≤ A * 2 ^ (N * l) := Nat.mul_le_mul_right _ some
    omega
  obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + N * l := ⟨n - 1 - N * l, by omega⟩
  have bits : A ≤ 2 ^ k := by
    apply Classical.byContradiction
    intro c
    apply no
    rw [hk, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have all : 2 ^ (pairs n).length ≤ 2 ^ ((pairs N).length * (l * l) + k * (N * l)) := by
    rw [Nat.pow_add, Nat.pow_mul 2 k]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits _))
  have all := two_pow_le all
  have p1 := pairs_length n
  have p2 := pairs_length N
  have p3 := square_split N l
  have p4 : 2 * ((pairs N).length * (l * l)) = N * (N - 1) * (l * l) := by
    rw [← p2, Nat.mul_assoc]
  have p5 : n * (n - 1) = (k + N * l) * (k + N * l) + (k + N * l) := by
    have e : n = (k + N * l) + 1 := by omega
    have e' : n * (n - 1) = ((k + N * l) + 1) * (k + N * l) := by rw [← hk, ← show n - 1 + 1 = n by omega]; rfl
    rw [e', Nat.succ_mul]
  have p6 : (k + N * l) * (k + N * l) = k * k + k * (N * l) + (k * (N * l) + (N * l) * (N * l)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (N * l) k]
  omega

/-- The same with a number `a` of bits for the labels. -/
theorem label_law_bits {n N l A a : Nat} (some : 0 < A) (bits : A ≤ 2 ^ a) (top : Fin N → Nat)
    (short : ∀ i, top i + 1 ≤ l) (rule : (Fin N → Fin A) → Option (Fin n))
    (all : ∀ G : Net n, ∃ (ok : Fin N → Fin N → Nat → Nat → Prop) (label : Fin N → Nat → Fin A),
      Shows (Machine.mk top ok) (fun p => rule fun i => label i (p i)) G) :
    n - 1 - a ≤ N * l := by
  have h := label_law some top short rule all
  have h : 2 ^ (n - 1) ≤ 2 ^ (a + N * l) := by
    rw [Nat.pow_add]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ bits)
  have := two_pow_le h
  omega

/-! ## Sets of poses without holes -/

section
variable {X Y : Type} {adj : X → X → Prop} {adj' : Y → Y → Prop} {S : X → Prop} {T : Y → Prop}

/-- The standard play to a pose: first to the pose below it, then one step. -/
inductive Std (S : X → Prop) (r : X) (down : X → X) : X → List X → Prop
  | root : Std S r down r []
  | step {c γ} : c ≠ r → S c → Std S r down (down c) γ → Std S r down c (γ ++ [c])

theorem Std.same {r : X} {down : X → X} {c : X} {γ : List X} (h : Std S r down c γ) :
    ∀ {δ}, Std S r down c δ → γ = δ := by
  induction h with
  | root =>
    intro δ k
    cases k with
    | root => rfl
    | step ne _ _ => exact absurd rfl ne
  | step ne _ _ ih =>
    intro δ k
    cases k with
    | root => exact absurd rfl ne
    | step _ _ k => rw [ih k]

/-- **Sinking.** Every pose of `S` except the root has a pose below it in `S`, one step away. For
each step in `S`, one end lies below the other, or the poses below the two ends are also one step
apart. Then `S` is connected and every loop in it contracts. -/
theorem simple_of_down (sym : ∀ {a b}, adj a b → adj b a) (rank : X → Nat) (r : X) (hr : S r)
    (down : X → X) (low : ∀ {c}, S c → c ≠ r → S (down c) ∧ adj c (down c) ∧ rank (down c) < rank c)
    (pair : ∀ {c d}, S c → S d → adj c d → (c ≠ r ∧ d = down c) ∨ (d ≠ r ∧ c = down d) ∨
      (c ≠ r ∧ d ≠ r ∧ adj (down c) (down d))) : Simple adj S := by
  have every : ∀ n c, rank c ≤ n → S c → ∃ γ, Std S r down c γ := by
    intro n
    induction n with
    | zero =>
      intro c le hc
      by_cases e : c = r
      · rw [e]; exact ⟨_, .root⟩
      · have := (low hc e).2.2; omega
    | succ n ih =>
      intro c le hc
      by_cases e : c = r
      · rw [e]; exact ⟨_, .root⟩
      · obtain ⟨h1, _, h3⟩ := low hc e
        obtain ⟨γ, g⟩ := ih (down c) (by omega) h1
        exact ⟨_, .step e hc g⟩
  have sound : ∀ {c γ}, Std S r down c γ → StepGraphs.Play adj S r γ c := by
    intro c γ h
    induction h with
    | root => exact .stop hr
    | step ne hc _ ih => exact ih.append (.move ih.last (sym (low hc ne).2.1) (.stop hc))
  refine Simple.of_root sym r hr (Std S r down) sound (fun hc => every _ _ (Nat.le_refl _) hc)
    (fun g g' => by rw [g.same g']; exact .refl _ _) ?_
  have go : ∀ n c d γ, rank c ≤ n → Std S r down c γ → S d → adj c d →
      ∃ δ, Std S r down d δ ∧ Homotopic adj S r (γ ++ [d]) δ := by
    intro n
    induction n with
    | zero =>
      intro c d γ le g hd a
      have hc := (sound g).last
      rcases pair hc hd a with ⟨ne, _⟩ | ⟨ne, e⟩ | ⟨ne, _, _⟩
      · have := (low hc ne).2.2; omega
      · exact ⟨_, .step ne hd (e ▸ g), .refl _ _⟩
      · have := (low hc ne).2.2; omega
    | succ n ih =>
      intro c d γ le g hd a
      have hc := (sound g).last
      rcases pair hc hd a with ⟨ne, e⟩ | ⟨ne, e⟩ | ⟨ne, ne', b⟩
      · cases g with
        | root => exact absurd rfl ne
        | @step _ γ _ _ g =>
          rw [← e] at g
          refine ⟨γ, g, ?_⟩
          have := Homotopic.left (sound g) (Homotopic.back [] hc (sym a))
          rwa [List.append_nil, ← List.singleton_append, ← List.append_assoc] at this
      · exact ⟨_, .step ne hd (e ▸ g), .refl _ _⟩
      · cases g with
        | root => exact absurd rfl ne
        | @step _ γ _ _ g =>
          obtain ⟨_, h2, h3⟩ := low hc ne
          obtain ⟨k1, k2, _⟩ := low hd ne'
          obtain ⟨δ, g', h⟩ := ih (down c) (down d) γ (by omega) g k1 b
          refine ⟨_, .step ne' hd g', ?_⟩
          have sq := Homotopic.left (sound g)
            (Homotopic.square [] hc hd k1 (sym h2) a b (sym k2))
          have t := h.right [d]
          rw [List.append_assoc] at t ⊢
          exact sq.trans t
  exact fun {c d γ} g hd a => go _ c d γ (Nat.le_refl _) g hd a

theorem play_map (f : X → Y) (sets : ∀ x, S x → T (f x))
    (steps : ∀ x y, S x → S y → adj x y → adj' (f x) (f y)) {c d : X} {α : List X}
    (h : StepGraphs.Play adj S c α d) : StepGraphs.Play adj' T (f c) (α.map f) (f d) := by
  induction h with
  | stop h => exact .stop (sets _ h)
  | move h a k ih => exact .move (sets _ h) (steps _ _ h k.first a) ih

theorem homotopic_map (f : X → Y) (sets : ∀ x, S x → T (f x))
    (steps : ∀ x y, S x → S y → adj x y → adj' (f x) (f y)) {c : X} {α β : List X}
    (h : Homotopic adj S c α β) : S c → Homotopic adj' T (f c) (α.map f) (β.map f) := by
  induction h with
  | refl c α => intro _; exact .refl _ _
  | symm _ ih => intro p; exact (ih p).symm
  | trans _ _ ih1 ih2 => intro p; exact (ih1 p).trans (ih2 p)
  | cons pd a _ ih => intro p; exact .cons (sets _ pd) (steps _ _ p pd a) (ih pd)
  | back α pd a => intro p; exact .back _ (sets _ pd) (steps _ _ p pd a)
  | square α pd pe pf a b a' b' =>
    intro p
    exact .square _ (sets _ pd) (sets _ pe) (sets _ pf) (steps _ _ p pd a) (steps _ _ pd pe b)
      (steps _ _ p pf a') (steps _ _ pf pe b')

/-- Two sets that correspond to each other, steps included, are simple together. -/
theorem simple_map (f : X → Y) (g : Y → X) (sets : ∀ x, S x → T (f x)) (sets' : ∀ y, T y → S (g y))
    (round : ∀ y, T y → f (g y) = y) (steps : ∀ x y, S x → S y → adj x y → adj' (f x) (f y))
    (steps' : ∀ x y, T x → T y → adj' x y → adj (g x) (g y)) (h : Simple adj S) :
    Simple adj' T := by
  have there : ∀ {c α d}, StepGraphs.Play adj' T c α d → (α.map g).map f = α := by
    intro c α d k
    induction k with
    | stop _ => rfl
    | move _ _ k ih => rw [List.map_cons, List.map_cons, round _ k.first, ih]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.some
    exact ⟨f c, sets c hc⟩
  · intro c d hc hd
    obtain ⟨α, k⟩ := h.joined (sets' c hc) (sets' d hd)
    have := play_map f sets steps k
    rw [round c hc, round d hd] at this
    exact ⟨_, this⟩
  · intro c d α β k l
    have := homotopic_map f sets steps
      (h.same (play_map g sets' steps' k) (play_map g sets' steps' l)) (sets' c k.first)
    rwa [there k, there l, round c k.first] at this

/-- A set with a single pose. -/
theorem simple_single (irr : ∀ a, ¬ adj a a) (c : X) : Simple adj (fun x => x = c) := by
  refine ⟨⟨c, rfl⟩, fun hc hd => ?_, fun h k => ?_⟩
  · rw [hc, hd]; exact .here rfl
  · have none : ∀ {c' α d}, StepGraphs.Play adj (fun x => x = c) c' α d → α = [] := by
      intro c' α d h
      cases h with
      | stop _ => rfl
      | move p a q =>
        have q := q.first
        have p : c' = c := p
        have q : _ = c := q
        rw [p, q] at a
        exact absurd a (irr c)
    rw [none h, none k]
    exact .refl _ _

/-- A reading moves along a correspondence of the legal poses. -/
theorem reading_map {P : X → Prop} {Q : Y → Prop} {G : StepGraphs.Graph}
    (f : X → Y) (g : Y → X) (sets : ∀ x, P x → Q (f x)) (sets' : ∀ y, Q y → P (g y))
    (round : ∀ y, Q y → f (g y) = y) (round' : ∀ x, P x → g (f x) = x)
    (steps : ∀ x y, P x → P y → adj x y → adj' (f x) (f y))
    (steps' : ∀ x y, Q x → Q y → adj' x y → adj (g x) (g y))
    (R : StepGraphs.Reading adj P G) (ex : R.Exact) :
    ∃ R' : StepGraphs.Reading adj' Q G, R'.Exact ∧ ∀ q y, Q y → (R'.cells q y ↔ R.cells q (g y)) := by
  have li : ∀ e b, P (R.inner e b) := fun e b => R.legal (R.inner_mem e b)
  have lo : ∀ e b, P (R.outer e b) := fun e b => R.legal (R.outer_mem e b)
  refine ⟨{
    cells := fun q y => Q y ∧ R.cells q (g y)
    inner := fun e b => f (R.inner e b)
    outer := fun e b => f (R.outer e b)
    legal := fun h => h.1
    cover := fun h => (R.cover (sets' _ h)).elim fun q k => ⟨q, h, k⟩
    apart := fun h k => R.apart h.2 k.2
    inner_mem := fun e b => ⟨sets _ (li e b), by rw [round' _ (li e b)]; exact R.inner_mem e b⟩
    outer_mem := fun e b => ⟨sets _ (lo e b), by rw [round' _ (lo e b)]; exact R.outer_mem e b⟩
    mouth := fun e b => steps _ _ (li e b) (lo e b) (R.mouth e b)
    sound := ?_
    ends := ?_ }, ⟨?_, ?_⟩, fun q y h => ⟨fun k => k.2, fun k => ⟨h, k⟩⟩⟩
  · intro q r c d hc hd a
    rcases R.sound hc.2 hd.2 (steps' _ _ hc.1 hd.1 a) with h | ⟨e, b, h, k⟩ | ⟨e, b, h, k⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e, b, by show c = f _; rw [← h, round _ hc.1],
        by show d = f _; rw [← k, round _ hd.1]⟩)
    · exact Or.inr (Or.inr ⟨e, b, by show c = f _; rw [← h, round _ hc.1],
        by show d = f _; rw [← k, round _ hd.1]⟩)
  · rintro e ⟨h, k⟩
    have h := congrArg g h
    have k := congrArg g k
    rw [round' _ (li e true), round' _ (li e false)] at h
    rw [round' _ (lo e true), round' _ (lo e false)] at k
    exact R.ends e ⟨h, k⟩
  · intro q
    exact simple_map f g
      (fun x h => ⟨sets x (R.legal h), by rw [round' x (R.legal h)]; exact h⟩) (fun y h => h.2)
      (fun y h => round y h.1) (fun x y h k => steps x y (R.legal h) (R.legal k))
      (fun x y h k => steps' x y h.1 k.1) (ex.simple q)
  · intro c d e f' hc hd he hf a b a' b'
    rcases ex.square (sets' _ hc) (sets' _ hd) (sets' _ he) (sets' _ hf) (steps' _ _ hc hd a)
      (steps' _ _ hd he b) (steps' _ _ hc hf a') (steps' _ _ hf he b') with h | h | ⟨q, h1, h2, h3, h4⟩
    · exact Or.inl (by rw [← round _ hc, ← round _ he, h])
    · exact Or.inr (Or.inl (by rw [← round _ hd, ← round _ hf, h]))
    · exact Or.inr (Or.inr ⟨q, ⟨hc, h1⟩, ⟨hd, h2⟩, ⟨he, h3⟩, ⟨hf, h4⟩⟩)

end

/-! ## Two rulers and a latch -/

/-- A ruler for `n` states. At a *free* place the ruler alone can show its state. At a *held* place
it touches the held places of the other ruler. Each state has one mark, where the latch can pass, and
one base, where nothing touches. -/
structure Ruler (n : Nat) where
  last : Nat
  state : Nat → Nat
  free : Nat → Prop
  held : Nat → Prop
  mark : Nat → Nat
  base : Nat → Nat
  state_lt : ∀ {x}, x ≤ last → free x → state x < n
  mark_le : ∀ {i}, i < n → mark i ≤ last
  mark_free : ∀ {i}, i < n → free (mark i)
  mark_held : ∀ {i}, i < n → held (mark i)
  mark_state : ∀ {i}, i < n → state (mark i) = i
  base_le : ∀ {i}, i < n → base i ≤ last
  base_free : ∀ {i}, i < n → free (base i)
  base_open : ∀ {i}, i < n → ¬ held (base i)
  base_state : ∀ {i}, i < n → state (base i) = i
  one_base : ∀ {x}, x ≤ last → free x → ¬ held x → x = base (state x)
  down : ∀ {x}, x ≤ last → free x → held x → 0 < x ∧ free (x - 1) ∧ state (x - 1) = state x
  next : ∀ {x}, x + 1 ≤ last → free x → free (x + 1) → state (x + 1) = state x ∧ held (x + 1)

/-- The places of the first ruler, the second ruler and the latch. -/
structure Triple where
  u : Nat
  v : Nat
  w : Nat

/-- One of the three numbers changes by one. -/
def Near (c d : Triple) : Prop :=
  ((d.u = c.u + 1 ∨ c.u = d.u + 1) ∧ d.v = c.v ∧ d.w = c.w) ∨
  ((d.v = c.v + 1 ∨ c.v = d.v + 1) ∧ d.u = c.u ∧ d.w = c.w) ∨
  ((d.w = c.w + 1 ∨ c.w = d.w + 1) ∧ d.u = c.u ∧ d.v = c.v)

theorem Near.symm {c d : Triple} (h : Near c d) : Near d c := by unfold Near at *; omega

theorem Near.irr (c : Triple) : ¬ Near c c := by unfold Near; omega

theorem Triple.eq {c d : Triple} (h : c.u = d.u) (k : c.v = d.v) (l : c.w = d.w) : c = d := by
  cases c; cases d; cases h; cases k; cases l; rfl

/-- Two places of a ruler and a place of the other one, next to each other. -/
def Near2 (c d : Nat × Nat) : Prop :=
  ((d.1 = c.1 + 1 ∨ c.1 = d.1 + 1) ∧ d.2 = c.2) ∨ ((d.2 = c.2 + 1 ∨ c.2 = d.2 + 1) ∧ d.1 = c.1)

section
variable {n : Nat} (U V : Ruler n) (rel : Nat → Nat → Prop)

/-- The ruler `U` shows the state `i` and the ruler `V` runs as far as the contacts allow. -/
def Slab (i : Nat) (c : Nat × Nat) : Prop :=
  c.1 ≤ U.last ∧ c.2 ≤ V.last ∧ U.free c.1 ∧ U.state c.1 = i ∧
    (U.held c.1 → V.held c.2 → rel (U.state c.1) (V.state c.2))

open Classical in
theorem slab_simple {i : Nat} (hi : i < n) : Simple Near2 (Slab U V rel i) := by
  have base : ∀ {x}, x ≤ U.last → U.free x → U.state x = i → ¬ U.held x → x = U.base i :=
    fun h1 h2 h3 h4 => by rw [U.one_base h1 h2 h4, h3]
  refine simple_of_down (fun h => by unfold Near2 at *; omega) (fun c => c.1 + c.2) (U.base i, 0)
    ⟨U.base_le hi, Nat.zero_le _, U.base_free hi, U.base_state hi, fun h => absurd h (U.base_open hi)⟩
    (fun c => if U.held c.1 then (c.1 - 1, c.2) else (c.1, c.2 - 1)) ?_ ?_
  · rintro ⟨x, y⟩ ⟨h1, h2, h3, h4, h5⟩ ne
    simp only at h1 h2 h3 h4 h5
    by_cases h : U.held x
    · obtain ⟨d1, d2, d3⟩ := U.down h1 h3 h
      simp only [if_pos h]
      refine ⟨⟨by simp only; omega, h2, d2, d3.trans h4, fun _ k => ?_⟩, ?_, by omega⟩
      · simp only; rw [d3]; exact h5 h k
      · unfold Near2; simp only [true_and, and_true, or_true]; omega
    · have e := base h1 h3 h4 h
      have pos : 0 < y := by
        apply Nat.pos_of_ne_zero
        intro z
        exact ne (by rw [e, z])
      simp only [if_neg h]
      refine ⟨⟨h1, by simp only; omega, h3, h4, fun k => absurd k h⟩, ?_, by omega⟩
      unfold Near2; simp only [true_and, and_true, or_true]; omega
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩ a
    unfold Near2 at a
    simp only at h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 a
    have notBase : ∀ {z}, U.held z → ∀ y, ((z, y) : Nat × Nat) ≠ (U.base i, 0) := by
      intro z h y e
      have := congrArg Prod.fst e
      simp only at this
      rw [this] at h
      exact U.base_open hi h
    rcases a with ⟨e | e, f⟩ | ⟨e, f⟩
    · subst e; subst f
      have h := (U.next k1 h3 k3).2
      refine Or.inr (Or.inl ⟨notBase h _, ?_⟩)
      simp only [if_pos h, Nat.add_sub_cancel]
    · subst e; subst f
      have h := (U.next h1 k3 h3).2
      refine Or.inl ⟨notBase h _, ?_⟩
      simp only [if_pos h, Nat.add_sub_cancel]
    · subst f
      by_cases h : U.held x'
      · refine Or.inr (Or.inr ⟨notBase h _, notBase h _, ?_⟩)
        simp only [if_pos h]
        unfold Near2; simp only [true_and, and_true, or_true]; omega
      · simp only [if_neg h]
        rcases e with e | e
        · refine Or.inr (Or.inl ⟨fun k => ?_, by rw [e]; rfl⟩)
          have := congrArg Prod.snd k; simp only at this; omega
        · refine Or.inl ⟨fun k => ?_, by rw [e]; rfl⟩
          have := congrArg Prod.snd k; simp only at this; omega

/-- The legal poses. At latch 0 the first ruler shows the state and stands at a free place. At latch 2
the second one does. At latch 1 both stand at marks. Held places of both rulers meet only if their
states are related. -/
structure Legal (c : Triple) : Prop where
  lu : c.u ≤ U.last
  lv : c.v ≤ V.last
  lw : c.w ≤ 2
  low : c.w = 0 → U.free c.u
  high : c.w = 2 → V.free c.v
  mid : c.w = 1 → (∃ i, i < n ∧ c.u = U.mark i) ∧ ∃ j, j < n ∧ c.v = V.mark j
  meet : U.held c.u → V.held c.v → rel (U.state c.u) (V.state c.v)

variable {U V rel}

/-- Two marks are never next to each other. -/
theorem marks_apart {i j : Nat} (hi : i < n) (hj : j < n) : U.mark i ≠ U.mark j + 1 := by
  intro e
  have h := U.mark_le hi
  have f := U.mark_free hi
  have s := U.mark_state hi
  rw [e] at h f s
  have k := (U.next h (U.mark_free hj) f).1
  rw [s, U.mark_state hj] at k
  rw [k] at e
  omega

theorem mid_step {c d : Triple} (hc : Legal U V rel c) (hd : Legal U V rel d) (a : Near c d)
    (one : c.w = 1) : d.w ≠ 1 := by
  intro one'
  obtain ⟨⟨i, hi, e⟩, j, hj, f⟩ := hc.mid one
  obtain ⟨⟨i', hi', e'⟩, j', hj', f'⟩ := hd.mid one'
  rcases a with ⟨h | h, _⟩ | ⟨h | h, _⟩ | h
  · rw [e, e'] at h; exact marks_apart hi' hi h
  · rw [e, e'] at h; exact marks_apart hi hi' h
  · rw [f, f'] at h; exact marks_apart hj' hj h
  · rw [f, f'] at h; exact marks_apart hj hj' h
  · omega

/-- Two free places next to each other show the same state. -/
theorem free_step {x y : Nat} (hx : x ≤ U.last) (hy : y ≤ U.last) (fx : U.free x) (fy : U.free y)
    (a : y = x + 1 ∨ x = y + 1) : U.state x = U.state y := by
  rcases a with e | e
  · subst e; exact (U.next hy fx fy).1.symm
  · subst e; exact (U.next hx fy fx).1

end

/-- The pairs of states whose marks may meet: equal states, and one pair for each move. -/
def related {n : Nat} (G : Net n) (i j : Nat) : Prop :=
  i = j ∨ ∃ (hi : i < n) (hj : j < n), i < j ∧ G.move ⟨i, hi⟩ ⟨j, hj⟩

section
variable {n : Nat} {U V : Ruler n} {G : Net n}

/-- The state of a pose, or none in a corridor. -/
def shown (U V : Ruler n) (c : Triple) : Option Nat :=
  if c.w = 0 then some (U.state c.u) else if c.w = 2 then some (V.state c.v)
  else if U.state c.u = V.state c.v then some (U.state c.u) else none

/-- The pose in the middle of the move `(i, j)`. -/
def middle (U V : Ruler n) (i j w : Nat) : Triple := ⟨U.mark i, V.mark j, w⟩

theorem middle_legal {i j w : Nat} (hi : i < n) (hj : j < n) (hw : w ≤ 2) (r : related G i j) :
    Legal U V (related G) (middle U V i j w) where
  lu := U.mark_le hi
  lv := V.mark_le hj
  lw := hw
  low _ := U.mark_free hi
  high _ := V.mark_free hj
  mid _ := ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩
  meet _ _ := by show related G (U.state (U.mark i)) (V.state (V.mark j)); rwa [U.mark_state hi, V.mark_state hj]

/-- The poses of a place of the puzzle. -/
def cells (U V : Ruler n) (G : Net n) : StepGraphs.Place G.graph → Triple → Prop
  | .station v, c => Legal U V (related G) c ∧ shown U V c = some (Fin.val v)
  | .corridor e, c => c = middle U V e.val.1.val e.val.2.val 1

theorem station_iff {v : Fin n} {c : Triple} : cells U V G (.station v) c ↔
    Legal U V (related G) c ∧ ((c.w = 0 ∧ U.state c.u = v.val) ∨ (c.w = 2 ∧ V.state c.v = v.val) ∨
      (c.w = 1 ∧ U.state c.u = v.val ∧ V.state c.v = v.val)) := by
  show Legal U V (related G) c ∧ shown U V c = some v.val ↔ _
  refine and_congr_right fun h => ?_
  have hw := h.lw
  unfold shown
  split
  · simp only [Option.some.injEq]; omega
  · split
    · simp only [Option.some.injEq]; omega
    · split
      · simp only [Option.some.injEq]; omega
      · simp only [reduceCtorEq, false_iff]; omega

theorem corridor_state (e : G.graph.E) (w : Nat) :
    U.state (middle U V e.val.1.val e.val.2.val w).u = e.val.1.val ∧
    V.state (middle U V e.val.1.val e.val.2.val w).v = e.val.2.val :=
  ⟨U.mark_state e.val.1.isLt, V.mark_state e.val.2.isLt⟩

theorem edge_related (e : G.graph.E) : related G e.val.1.val e.val.2.val :=
  Or.inr ⟨e.val.1.isLt, e.val.2.isLt, e.property.1, e.property.2⟩

theorem cells_legal {q : StepGraphs.Place G.graph} {c : Triple} (h : cells U V G q c) :
    Legal U V (related G) c := by
  cases q with
  | station v => exact h.1
  | corridor e =>
    have h : c = _ := h
    rw [h]
    exact middle_legal e.val.1.isLt e.val.2.isLt (by omega) (edge_related e)

/-- The reading of two rulers and a latch. -/
def board (U V : Ruler n) (G : Net n) :
    StepGraphs.Reading Near (Legal U V (related G)) G.graph where
  cells := cells U V G
  inner e _ := middle U V e.val.1.val e.val.2.val 1
  outer e b := middle U V e.val.1.val e.val.2.val (if b then 2 else 0)
  legal := cells_legal
  cover := by
    intro c h
    have hw := h.lw
    by_cases w0 : c.w = 0
    · exact ⟨.station ⟨_, U.state_lt h.lu (h.low w0)⟩, station_iff.2 ⟨h, Or.inl ⟨w0, rfl⟩⟩⟩
    · by_cases w2 : c.w = 2
      · exact ⟨.station ⟨_, V.state_lt h.lv (h.high w2)⟩, station_iff.2 ⟨h, Or.inr (Or.inl ⟨w2, rfl⟩)⟩⟩
      · have w1 : c.w = 1 := by omega
        obtain ⟨⟨i, hi, eu⟩, j, hj, ev⟩ := h.mid w1
        have su : U.state c.u = i := by rw [eu, U.mark_state hi]
        have sv : V.state c.v = j := by rw [ev, V.mark_state hj]
        have r := h.meet (by rw [eu]; exact U.mark_held hi) (by rw [ev]; exact V.mark_held hj)
        rw [su, sv] at r
        rcases r with r | ⟨hi, hj, lt, m⟩
        · exact ⟨.station ⟨i, hi⟩, station_iff.2 ⟨h, Or.inr (Or.inr ⟨w1, su, sv.trans r.symm⟩)⟩⟩
        · exact ⟨.corridor ⟨(⟨i, hi⟩, ⟨j, hj⟩), lt, m⟩, Triple.eq eu ev w1⟩
  apart := by
    intro q r c h k
    cases q with
    | station v =>
      cases r with
      | station v' =>
        have := h.2.symm.trans k.2
        exact congrArg _ (Fin.ext (Option.some.inj this))
      | corridor e =>
        have h := (station_iff.1 h).2
        have k : c = _ := k
        have s := corridor_state (U := U) (V := V) e 1
        have lt := e.property.1
        rw [← k] at s
        have w : c.w = 1 := by rw [k]; rfl
        omega
    | corridor e =>
      cases r with
      | station v =>
        have h : c = _ := h
        have k := (station_iff.1 k).2
        have s := corridor_state (U := U) (V := V) e 1
        have lt := e.property.1
        rw [← h] at s
        have w : c.w = 1 := by rw [h]; rfl
        omega
      | corridor e' =>
        have h : c = _ := h
        have k : c = _ := k
        have s := corridor_state (U := U) (V := V) e 1
        have s' := corridor_state (U := U) (V := V) e' 1
        rw [← h] at s
        rw [← k] at s'
        have : e = e' := Subtype.ext (Prod.ext (Fin.ext (s.1.symm.trans s'.1))
          (Fin.ext (s.2.symm.trans s'.2)))
        rw [this]
  inner_mem _ _ := rfl
  outer_mem := by
    intro e b
    have s := fun w => corridor_state (U := U) (V := V) e w
    have l := fun w hw => middle_legal (U := U) (V := V) (w := w) e.val.1.isLt e.val.2.isLt hw
      (edge_related e)
    cases b with
    | false => exact station_iff.2 ⟨l 0 (by omega), Or.inl ⟨rfl, (s 0).1⟩⟩
    | true => exact station_iff.2 ⟨l 2 (by omega), Or.inr (Or.inl ⟨rfl, (s 2).2⟩)⟩
  mouth := by
    intro e b
    cases b
    · exact Or.inr (Or.inr ⟨Or.inr rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, rfl, rfl⟩)
  sound := by
    intro q r c d hc hd a
    have lc := cells_legal hc
    have ld := cells_legal hd
    have m1 := mid_step lc ld a
    have side : ∀ {v : Fin n} {e : G.graph.E} {c d : Triple}, cells U V G (.station v) c →
        cells U V G (.corridor e) d → Near c d → ∃ b : Bool, c = middle U V e.val.1.val e.val.2.val
          (if b then 2 else 0) := by
      intro v e c d hc hd a
      have m := mid_step (cells_legal hc) (cells_legal hd) a
      have lw := (cells_legal hc).lw
      have hd : d = _ := hd
      have w : d.w = 1 := by rw [hd]; rfl
      have eu : d.u = U.mark e.val.1.val := by rw [hd]; rfl
      have ev : d.v = V.mark e.val.2.val := by rw [hd]; rfl
      unfold Near at a
      by_cases z : c.w = 0
      · exact ⟨false, Triple.eq (by rw [show c.u = d.u by omega]; exact eu)
          (by rw [show c.v = d.v by omega]; exact ev) z⟩
      · exact ⟨true, Triple.eq (by rw [show c.u = d.u by omega]; exact eu)
          (by rw [show c.v = d.v by omega]; exact ev) (show c.w = 2 by omega)⟩
    cases q with
    | station v =>
      cases r with
      | station v' =>
        refine Or.inl (congrArg _ (Fin.ext ?_))
        have h := (station_iff.1 hc).2
        have k := (station_iff.1 hd).2
        unfold Near at a
        by_cases w0 : c.w = 0 ∧ d.w = 0
        · have s : U.state c.u = U.state d.u := by
            by_cases e : d.u = c.u
            · rw [e]
            · exact free_step lc.lu ld.lu (lc.low w0.1) (ld.low w0.2) (by omega)
          omega
        · by_cases w2 : c.w = 2 ∧ d.w = 2
          · have s : V.state c.v = V.state d.v := by
              by_cases e : d.v = c.v
              · rw [e]
              · exact free_step lc.lv ld.lv (lc.high w2.1) (ld.high w2.2) (by omega)
            omega
          · have lw := lc.lw
            have lw' := ld.lw
            have eu : d.u = c.u := by omega
            have ev : d.v = c.v := by omega
            rw [eu, ev] at k
            omega
      | corridor e =>
        obtain ⟨b, h⟩ := side hc hd a
        exact Or.inr (Or.inr ⟨e, b, h, hd⟩)
    | corridor e =>
      cases r with
      | station v =>
        obtain ⟨b, h⟩ := side hd hc a.symm
        exact Or.inr (Or.inl ⟨e, b, hc, h⟩)
      | corridor e' =>
        have hc : c = _ := hc
        have hd : d = _ := hd
        exact absurd (by rw [hd]; rfl) (m1 (by rw [hc]; rfl))
  ends := by
    rintro e ⟨_, h⟩
    exact absurd (congrArg Triple.w h) (by show ¬ (2 : Nat) = 0; decide)

end

section
variable {n : Nat} {U V : Ruler n} {G : Net n}

/-- A station is connected and every loop in it contracts. -/
theorem station_simple (v : Fin n) : Simple Near (cells U V G (.station v)) := by
  have hi := v.isLt
  let rel := related G
  have low : Simple Near (fun c => ∃ a b, c = ⟨a, b, 0⟩ ∧ Slab U V rel v.val (a, b)) := by
    refine simple_map (fun c : Nat × Nat => ⟨c.1, c.2, 0⟩) (fun c => (c.u, c.v))
      (fun c h => ⟨c.1, c.2, rfl, h⟩) ?_ ?_ ?_ ?_ (slab_simple U V rel hi)
    · rintro _ ⟨a, b, rfl, h⟩; exact h
    · rintro _ ⟨a, b, rfl, _⟩; rfl
    · intro x y _ _ a
      show Near ⟨x.1, x.2, 0⟩ ⟨y.1, y.2, 0⟩
      unfold Near2 at a; unfold Near; simp only [and_true]; omega
    · rintro _ _ ⟨a, b, rfl, _⟩ ⟨a', b', rfl, _⟩ s
      unfold Near at s; unfold Near2; simp only at s ⊢; omega
  have high : Simple Near (fun c => ∃ a b, c = ⟨b, a, 2⟩ ∧
      Slab V U (fun i j => rel j i) v.val (a, b)) := by
    refine simple_map (fun c : Nat × Nat => ⟨c.2, c.1, 2⟩) (fun c => (c.v, c.u))
      (fun c h => ⟨c.1, c.2, rfl, h⟩) ?_ ?_ ?_ ?_ (slab_simple V U _ hi)
    · rintro _ ⟨a, b, rfl, h⟩; exact h
    · rintro _ ⟨a, b, rfl, _⟩; rfl
    · intro x y _ _ a
      show Near ⟨x.2, x.1, 2⟩ ⟨y.2, y.1, 2⟩
      unfold Near2 at a; unfold Near; simp only [and_true]; omega
    · rintro _ _ ⟨a, b, rfl, _⟩ ⟨a', b', rfl, _⟩ s
      unfold Near at s; unfold Near2; simp only at s ⊢; omega
  have star := Simple.star (J := Bool) (A := fun c => c = middle U V v.val v.val 1)
    (B := fun b c => match b with
      | false => ∃ a b, c = ⟨a, b, 0⟩ ∧ Slab U V rel v.val (a, b)
      | true => ∃ a b, c = ⟨b, a, 2⟩ ∧ Slab V U (fun i j => rel j i) v.val (a, b))
    Near.symm (simple_single Near.irr _) (fun b => by cases b; exact low; exact high)
    (fun _ => middle U V v.val v.val 1) (fun b => middle U V v.val v.val (if b then 2 else 0))
    (fun _ => rfl) (by
      intro b
      cases b with
      | false =>
        exact ⟨_, _, rfl, U.mark_le hi, V.mark_le hi, U.mark_free hi, U.mark_state hi, fun _ _ => by
          show rel (U.state (U.mark v.val)) (V.state (V.mark v.val))
          rw [U.mark_state hi, V.mark_state hi]; exact Or.inl rfl⟩
      | true =>
        exact ⟨_, _, rfl, V.mark_le hi, U.mark_le hi, V.mark_free hi, V.mark_state hi, fun _ _ => by
          show rel (U.state (U.mark v.val)) (V.state (V.mark v.val))
          rw [U.mark_state hi, V.mark_state hi]; exact Or.inl rfl⟩)
    (by intro b; cases b <;> (unfold Near middle; simp))
    (by rintro b c rfl h
        cases b <;> obtain ⟨_, _, e, _⟩ := h <;> exact absurd (congrArg Triple.w e) (by simp [middle]))
    (by rintro b b' c h k
        cases b <;> cases b' <;> first | rfl | (
          obtain ⟨_, _, e, _⟩ := h; obtain ⟨_, _, e', _⟩ := k
          exact absurd (congrArg Triple.w (e.symm.trans e')) (by simp)))
    (by rintro b c d rfl h a
        refine ⟨rfl, ?_⟩
        cases b <;> obtain ⟨x, y, rfl, _⟩ := h <;> unfold Near middle at a <;> unfold middle <;>
          simp only at a <;> refine Triple.eq ?_ ?_ rfl <;> simp only <;> omega)
    (by rintro b b' c d h k a
        cases b <;> cases b' <;> first | rfl | (
          obtain ⟨_, _, rfl, _⟩ := h; obtain ⟨_, _, rfl, _⟩ := k
          unfold Near at a; simp only at a; omega))
  have e : cells U V G (.station v) = fun c => c = middle U V v.val v.val 1 ∨ ∃ b : Bool,
      (match b with
      | false => ∃ a b, c = ⟨a, b, 0⟩ ∧ Slab U V rel v.val (a, b)
      | true => ∃ a b, c = ⟨b, a, 2⟩ ∧ Slab V U (fun i j => rel j i) v.val (a, b)) := by
    funext c
    rw [station_iff]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨l, ⟨w, s⟩ | ⟨w, s⟩ | ⟨w, s, t⟩⟩
      · exact Or.inr ⟨false, c.u, c.v, Triple.eq rfl rfl w, l.lu, l.lv, l.low w, s, l.meet⟩
      · exact Or.inr ⟨true, c.v, c.u, Triple.eq rfl rfl w, l.lv, l.lu, l.high w, s,
          fun h k => l.meet k h⟩
      · obtain ⟨⟨i, hi, eu⟩, j, hj, ev⟩ := l.mid w
        rw [eu, U.mark_state hi] at s
        rw [ev, V.mark_state hj] at t
        exact Or.inl (Triple.eq (by rw [eu, s]; rfl) (by rw [ev, t]; rfl) w)
    · rintro (rfl | ⟨b, h⟩)
      · exact ⟨middle_legal hi hi (by omega) (Or.inl rfl),
          Or.inr (Or.inr ⟨rfl, U.mark_state hi, V.mark_state hi⟩)⟩
      · cases b with
        | false =>
          obtain ⟨a, b, rfl, h1, h2, h3, h4, h5⟩ := h
          exact ⟨⟨h1, h2, by simp, fun _ => h3, fun h => absurd h (by simp), fun h => absurd h (by simp),
            h5⟩, Or.inl ⟨rfl, h4⟩⟩
        | true =>
          obtain ⟨a, b, rfl, h1, h2, h3, h4, h5⟩ := h
          exact ⟨⟨h2, h1, by simp, fun h => absurd h (by simp), fun _ => h3, fun h => absurd h (by simp),
            fun h k => h5 k h⟩, Or.inr (Or.inl ⟨rfl, h4⟩)⟩
  rw [e]
  exact star

/-- A step changes the latch and keeps the rulers, or keeps the latch. -/
theorem near_latch {c d : Triple} (h : Near c d) :
    d.w = c.w ∨ (d.u = c.u ∧ d.v = c.v ∧ (d.w = c.w + 1 ∨ c.w = d.w + 1)) := by
  unfold Near at h; omega

theorem near_sides {c d : Triple} (h : Near c d) :
    (d.u = c.u ∨ d.u = c.u + 1 ∨ c.u = d.u + 1) ∧ (d.v = c.v ∨ d.v = c.v + 1 ∨ c.v = d.v + 1) := by
  unfold Near at h; omega

theorem same_first {x y : Triple} (hx : Legal U V (related G) x) (hy : Legal U V (related G) y)
    (s : Near x y) (h : x.w = 0) (k : y.w = 0) : U.state y.u = U.state x.u := by
  rcases (near_sides s).1 with z | z
  · rw [z]
  · exact (free_step hx.lu hy.lu (hx.low h) (hy.low k) z).symm

theorem same_second {x y : Triple} (hx : Legal U V (related G) x) (hy : Legal U V (related G) y)
    (s : Near x y) (h : x.w = 2) (k : y.w = 2) : V.state y.v = V.state x.v := by
  rcases (near_sides s).2 with z | z
  · rw [z]
  · exact (free_step hx.lv hy.lv (hx.high h) (hy.high k) z).symm

/-- A legal square keeps the latch at 0 or at 2. -/
theorem square_flat {c d e f : Triple} (hc : Legal U V (related G) c) (hd : Legal U V (related G) d)
    (he : Legal U V (related G) e) (hf : Legal U V (related G) f) (a : Near c d) (b : Near d e)
    (a' : Near c f) (b' : Near f e) (ce : c ≠ e) (df : d ≠ f) :
    (c.w = 0 ∨ c.w = 2) ∧ d.w = c.w ∧ e.w = c.w ∧ f.w = c.w := by
  have ce' : ¬ (c.u = e.u ∧ c.v = e.v ∧ c.w = e.w) := fun h => ce (Triple.eq h.1 h.2.1 h.2.2)
  have df' : ¬ (d.u = f.u ∧ d.v = f.v ∧ d.w = f.w) := fun h => df (Triple.eq h.1 h.2.1 h.2.2)
  have m1 := mid_step hc hd a
  have m2 := mid_step hd he b
  have m3 := mid_step hc hf a'
  have m4 := mid_step hf he b'
  have w1 := hc.lw
  have w2 := hd.lw
  have w3 := he.lw
  have w4 := hf.lw
  have s1 := near_latch a
  have s2 := near_latch b
  have s3 := near_latch a'
  have s4 := near_latch b'
  clear a b a' b' hc hd he hf ce df
  have c3 : c.w = 0 ∨ c.w = 1 ∨ c.w = 2 := by omega
  rcases s1 with s1 | s1 <;> rcases s3 with s3 | s3 <;> rcases c3 with c3 | c3 | c3 <;> omega

/-- **Two rulers and a latch are the puzzle.** Stations and corridors are connected, loops in them
contract, and legal squares do not leave them. -/
theorem board_exact : (board U V G).Exact := by
  constructor
  · intro q
    cases q with
    | station v => exact station_simple v
    | corridor e => exact simple_single Near.irr _
  · intro c d e f hc hd he hf a b a' b'
    by_cases ce : c = e
    · exact Or.inl ce
    by_cases df : d = f
    · exact Or.inr (Or.inl df)
    refine Or.inr (Or.inr ?_)
    obtain ⟨z | z, ed, ee, ef⟩ := square_flat hc hd he hf a b a' b' ce df
    · rw [z] at ed ee ef
      have s1 := same_first hc hd a z ed
      have s2 := (same_first hd he b ed ee).trans s1
      have s3 := same_first hc hf a' z ef
      exact ⟨.station ⟨_, U.state_lt hc.lu (hc.low z)⟩, station_iff.2 ⟨hc, Or.inl ⟨z, rfl⟩⟩,
        station_iff.2 ⟨hd, Or.inl ⟨ed, s1⟩⟩, station_iff.2 ⟨he, Or.inl ⟨ee, s2⟩⟩,
        station_iff.2 ⟨hf, Or.inl ⟨ef, s3⟩⟩⟩
    · rw [z] at ed ee ef
      have s1 := same_second hc hd a z ed
      have s2 := (same_second hd he b ed ee).trans s1
      have s3 := same_second hc hf a' z ef
      exact ⟨.station ⟨_, V.state_lt hc.lv (hc.high z)⟩, station_iff.2 ⟨hc, Or.inr (Or.inl ⟨z, rfl⟩)⟩,
        station_iff.2 ⟨hd, Or.inr (Or.inl ⟨ed, s1⟩)⟩, station_iff.2 ⟨he, Or.inr (Or.inl ⟨ee, s2⟩)⟩,
        station_iff.2 ⟨hf, Or.inr (Or.inl ⟨ef, s3⟩)⟩⟩
end

/-- Any machine whose legal poses correspond to those of two rulers and a latch, steps included, is
the puzzle. The reading does not depend on the puzzle. -/
theorem puzzle_of_board {I : Type} {n : Nat} {U V : Ruler n} {G : Net n} {M : Machine I}
    (f : Triple → I → Nat) (g : (I → Nat) → Triple)
    (sets : ∀ x, Legal U V (related G) x → M.Legal (f x))
    (sets' : ∀ y, M.Legal y → Legal U V (related G) (g y))
    (round : ∀ y, M.Legal y → f (g y) = y)
    (round' : ∀ x, Legal U V (related G) x → g (f x) = x)
    (steps : ∀ x y, Legal U V (related G) x → Legal U V (related G) y → Near x y → Step (f x) (f y))
    (steps' : ∀ x y, M.Legal x → M.Legal y → Step x y → Near (g x) (g y)) :
    IsPuzzle M (fun p => (shown U V (g p)).bind fun i => if h : i < n then some ⟨i, h⟩ else none) G := by
  obtain ⟨R, ex, same⟩ := reading_map f g sets sets' round round' steps steps' (board U V G) board_exact
  refine ⟨R, ex, fun v p lp => ?_⟩
  rw [same _ _ lp]
  show Legal U V (related G) (g p) ∧ shown U V (g p) = some v.val ↔ _
  have key : ∀ o : Option Nat,
      (o.bind fun i => if h : i < n then some (⟨i, h⟩ : Fin n) else none) = some v ↔
        o = some v.val := by
    intro o
    cases o with
    | none => simp
    | some i =>
      show (if h : i < n then some (⟨i, h⟩ : Fin n) else none) = some v ↔ _
      by_cases c : i < n
      · rw [dif_pos c, Option.some.injEq, Option.some.injEq, Fin.ext_iff]
      · rw [dif_neg c]
        have := v.isLt
        simp only [reduceCtorEq, Option.some.injEq, false_iff]
        omega
  exact ⟨fun h => (key _).2 h.2, fun h => ⟨sets' p lp, (key _).1 h⟩⟩

/-! ## A ruler with three places for each state -/

/-- State `i` has the places `3 i`, `3 i + 1` and `3 i + 2`. The last state has only two. The bar can
also stop halfway on the steps in `cut`. There it has the contacts of both ends. The middle place of a
state is its mark and the place before it is its base. -/
def ruler (n : Nat) (pos : 0 < n) (cut : Nat → Bool) : Ruler n where
  last := stand cut (3 * n - 2)
  state t := low cut t / 3
  free t := low cut t % 3 ≠ 2 ∧ high cut t % 3 ≠ 2
  held t := low cut t % 3 = 1 ∨ high cut t % 3 = 1
  mark i := stand cut (3 * i + 1)
  base i := stand cut (3 * i)
  state_lt := by
    intro t h _
    have a := stand_le.1 h
    have b := low_high (cut := cut) t
    show low cut t / 3 < n
    omega
  mark_le {i} h := by
    show stand cut (3 * i + 1) ≤ _
    exact stand_le.2 (by rw [(low_stand _).2]; omega)
  mark_free {i} _ := by
    show low cut (stand cut (3 * i + 1)) % 3 ≠ 2 ∧ high cut (stand cut (3 * i + 1)) % 3 ≠ 2
    rw [(low_stand _).1, (low_stand _).2]; omega
  mark_held {i} _ := by
    show low cut (stand cut (3 * i + 1)) % 3 = 1 ∨ _
    rw [(low_stand _).1]; omega
  mark_state {i} _ := by
    show low cut (stand cut (3 * i + 1)) / 3 = i
    rw [(low_stand _).1]; omega
  base_le {i} h := by
    show stand cut (3 * i) ≤ _
    exact stand_le.2 (by rw [(low_stand _).2]; omega)
  base_free {i} _ := by
    show low cut (stand cut (3 * i)) % 3 ≠ 2 ∧ high cut (stand cut (3 * i)) % 3 ≠ 2
    rw [(low_stand _).1, (low_stand _).2]; omega
  base_open {i} _ := by
    show ¬ (low cut (stand cut (3 * i)) % 3 = 1 ∨ high cut (stand cut (3 * i)) % 3 = 1)
    rw [(low_stand _).1, (low_stand _).2]; omega
  base_state {i} _ := by
    show low cut (stand cut (3 * i)) / 3 = i
    rw [(low_stand _).1]; omega
  one_base := by
    intro t _ f h
    have f : low cut t % 3 ≠ 2 ∧ high cut t % 3 ≠ 2 := f
    have h : ¬ (low cut t % 3 = 1 ∨ high cut t % 3 = 1) := h
    have b := low_high (cut := cut) t
    have e : low cut t = 3 * (low cut t / 3) := by omega
    rcases low_cases e with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h
    · omega
  down := by
    intro t _ f h
    have f : low cut t % 3 ≠ 2 ∧ high cut t % 3 ≠ 2 := f
    have h : low cut t % 3 = 1 ∨ high cut t % 3 = 1 := h
    cases t with
    | zero => have := low_zero (cut := cut); omega
    | succ t =>
      have s := RelayCut.next (cut := cut) t
      show 0 < t + 1 ∧ (low cut t % 3 ≠ 2 ∧ high cut t % 3 ≠ 2) ∧
        low cut t / 3 = low cut (t + 1) / 3
      rcases s with s | s | s <;> omega
  next := by
    intro t _ f f'
    have f : low cut t % 3 ≠ 2 ∧ high cut t % 3 ≠ 2 := f
    have f' : low cut (t + 1) % 3 ≠ 2 ∧ high cut (t + 1) % 3 ≠ 2 := f'
    have s := RelayCut.next (cut := cut) t
    show low cut (t + 1) / 3 = low cut t / 3 ∧ (low cut (t + 1) % 3 = 1 ∨ high cut (t + 1) % 3 = 1)
    rcases s with s | s | s <;> omega

/-! ## The machine with three bars -/

/-- The contacts at the places `a` and `b` of the rulers and `w` of the latch. -/
structure Fine {n : Nat} (G : Net n) (a b w : Nat) : Prop where
  la : a ≤ 3 * n - 2
  lb : b ≤ 3 * n - 2
  lw : w ≤ 2
  low : w = 0 → a % 3 ≠ 2
  high : w = 2 → b % 3 ≠ 2
  mid : w = 1 → a % 3 = 1 ∧ b % 3 = 1
  meet : a % 3 = 1 → b % 3 = 1 → related G (a / 3) (b / 3)

/-- **Two rulers and a latch.** Bars 0 and 1 are the rulers with the places 0 to `3 n - 2`. Bar 2 is
the latch with the places 0, 1 and 2. At latch 0 the first ruler keeps off the places `3 i + 2`. At
latch 2 the second one does. At latch 1 both are at marks `3 i + 1`. The marks of `i` and `j` may
meet only if `i = j`, or `i < j` and there is a move between them. -/
def threeBars {n : Nat} (G : Net n) : Machine (Fin 3) where
  top
    | 0 => 3 * n - 2
    | 1 => 3 * n - 2
    | 2 => 2
  ok
    | 0, 1 => fun a b => a % 3 = 1 → b % 3 = 1 → related G (a / 3) (b / 3)
    | 0, 2 => fun a w => (w = 0 → a % 3 ≠ 2) ∧ (w = 1 → a % 3 = 1)
    | 1, 2 => fun b w => (w = 2 → b % 3 ≠ 2) ∧ (w = 1 → b % 3 = 1)
    | _, _ => fun _ _ => True

theorem three_legal {n : Nat} {G : Net n} {p : Fin 3 → Nat} :
    (threeBars G).Legal p ↔ Fine G (p 0) (p 1) (p 2) := by
  constructor
  · intro h
    have h1 := h.fit 0 1 (by decide)
    have h2 := h.fit 0 2 (by decide)
    have h3 := h.fit 1 2 (by decide)
    exact ⟨h.low 0, h.low 1, h.low 2, h2.1, h3.1, fun w => ⟨h2.2 w, h3.2 w⟩, h1⟩
  · intro h
    constructor
    · intro i
      match i with
      | 0 => exact h.la
      | 1 => exact h.lb
      | 2 => exact h.lw
    · intro i j ne
      match i, j with
      | 0, 1 => exact h.meet
      | 0, 2 => exact ⟨h.low, fun w => (h.mid w).1⟩
      | 1, 2 => exact ⟨h.high, fun w => (h.mid w).2⟩
      | 0, 0 => trivial
      | 1, 0 => trivial
      | 1, 1 => trivial
      | 2, _ => trivial

section
variable {n : Nat} {pos : 0 < n} {cut cut' : Nat → Bool} {G : Net n}

/-- The rulers with half steps are legal exactly when both ends of every half step are. -/
theorem legal_iff_fine {c : Triple} :
    Legal (ruler n pos cut) (ruler n pos cut') (related G) c ↔
      ∀ a b, a = low cut c.u ∨ a = high cut c.u → b = low cut' c.v ∨ b = high cut' c.v →
        Fine G a b c.w := by
  have hu := low_high (cut := cut) c.u
  have hv := low_high (cut := cut') c.v
  constructor
  · intro h a b ha hb
    have l1 := stand_le.1 h.lu
    have l2 := stand_le.1 h.lv
    have f1 : c.w = 0 → low cut c.u % 3 ≠ 2 ∧ high cut c.u % 3 ≠ 2 := h.low
    have f2 : c.w = 2 → low cut' c.v % 3 ≠ 2 ∧ high cut' c.v % 3 ≠ 2 := h.high
    refine ⟨by omega, by omega, h.lw, fun w => ?_, fun w => ?_, fun w => ?_, fun x y => ?_⟩
    · have := f1 w
      rcases ha with rfl | rfl
      · exact this.1
      · exact this.2
    · have := f2 w
      rcases hb with rfl | rfl
      · exact this.1
      · exact this.2
    · obtain ⟨⟨i, _, e⟩, j, _, e'⟩ := h.mid w
      have e : c.u = stand cut (3 * i + 1) := e
      have e' : c.v = stand cut' (3 * j + 1) := e'
      rw [e, (low_stand _).1, (low_stand _).2] at ha
      rw [e', (low_stand _).1, (low_stand _).2] at hb
      omega
    · have m : related G (low cut c.u / 3) (low cut' c.v / 3) := h.meet
        (by show _ ∨ _; rcases ha with rfl | rfl; exact Or.inl x; exact Or.inr x)
        (by show _ ∨ _; rcases hb with rfl | rfl; exact Or.inl y; exact Or.inr y)
      have e1 : a / 3 = low cut c.u / 3 := by omega
      have e2 : b / 3 = low cut' c.v / 3 := by omega
      rw [e1, e2]; exact m
  · intro h
    have h1 := h _ _ (Or.inl rfl) (Or.inl rfl)
    have h2 := h _ _ (Or.inr rfl) (Or.inr rfl)
    have one : ∀ {cut : Nat → Bool} {t : Nat}, t ≤ stand cut (3 * n - 2) → low cut t % 3 = 1 →
        high cut t % 3 = 1 → ∃ i, i < n ∧ t = stand cut (3 * i + 1) := by
      intro cut t ht a b
      have l := stand_le.1 ht
      have k := low_high (cut := cut) t
      have e : low cut t = 3 * (low cut t / 3) + 1 := by omega
      refine ⟨low cut t / 3, by omega, ?_⟩
      rcases low_cases e with ⟨z, _⟩ | ⟨_, z, _⟩
      · exact z
      · omega
    have hlu : c.u ≤ stand cut (3 * n - 2) := stand_le.2 h2.la
    have hlv : c.v ≤ stand cut' (3 * n - 2) := stand_le.2 h2.lb
    refine ⟨hlu, hlv, h1.lw, fun w => ⟨h1.low w, h2.low w⟩, fun w => ⟨h1.high w, h2.high w⟩,
      fun w => ⟨one hlu (h1.mid w).1 (h2.mid w).1, one hlv (h1.mid w).2 (h2.mid w).2⟩, ?_⟩
    intro x y
    have x : low cut c.u % 3 = 1 ∨ high cut c.u % 3 = 1 := x
    have y : low cut' c.v % 3 = 1 ∨ high cut' c.v % 3 = 1 := y
    show related G (low cut c.u / 3) (low cut' c.v / 3)
    obtain ⟨a, ha, xa, ea⟩ : ∃ a, (a = low cut c.u ∨ a = high cut c.u) ∧ a % 3 = 1 ∧
        a / 3 = low cut c.u / 3 := by
      rcases x with x | x
      · exact ⟨_, Or.inl rfl, x, rfl⟩
      · exact ⟨_, Or.inr rfl, x, by omega⟩
    obtain ⟨b, hb, yb, eb⟩ : ∃ b, (b = low cut' c.v ∨ b = high cut' c.v) ∧ b % 3 = 1 ∧
        b / 3 = low cut' c.v / 3 := by
      rcases y with y | y
      · exact ⟨_, Or.inl rfl, y, rfl⟩
      · exact ⟨_, Or.inr rfl, y, by omega⟩
    rw [← ea, ← eb]
    exact (h a b ha hb).meet xa yb

/-- Three numbers as a pose of three bars. -/
def vec (c : Triple) : Fin 3 → Nat
  | 0 => c.u
  | 1 => c.v
  | 2 => c.w

/-- A pose of three bars as three numbers. -/
def tri (p : Fin 3 → Nat) : Triple := ⟨p 0, p 1, p 2⟩

theorem vec_tri (p : Fin 3 → Nat) : vec (tri p) = p := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem near_vec {c d : Triple} (h : Near c d) : ∃ i, Slide i (vec c) (vec d) := by
  rcases h with ⟨o, a, b⟩ | ⟨o, a, b⟩ | ⟨o, a, b⟩
  · refine ⟨0, o, fun j ne => ?_⟩
    match j with
    | 0 => exact absurd rfl ne
    | 1 => exact a
    | 2 => exact b
  · refine ⟨1, o, fun j ne => ?_⟩
    match j with
    | 0 => exact a
    | 1 => exact absurd rfl ne
    | 2 => exact b
  · refine ⟨2, o, fun j ne => ?_⟩
    match j with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact absurd rfl ne

theorem slide_tri {p q : Fin 3 → Nat} {i : Fin 3} (h : Slide i p q) : Near (tri p) (tri q) := by
  match i with
  | 0 => exact Or.inl ⟨h.one, h.rest 1 (by decide), h.rest 2 (by decide)⟩
  | 1 => exact Or.inr (Or.inl ⟨h.one, h.rest 0 (by decide), h.rest 2 (by decide)⟩)
  | 2 => exact Or.inr (Or.inr ⟨h.one, h.rest 0 (by decide), h.rest 1 (by decide)⟩)

end

/-- A bar without half steps. -/
def whole : Nat → Bool := fun _ => false

theorem low_whole (t : Nat) : low whole t = t ∧ high whole t = t := by
  have s : ∀ t, stand whole t = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => show stand whole t + 1 = t + 1; rw [ih]
  have := low_stand (cut := whole) t
  rwa [s t] at this

/-- The state that three bars show. At latch 0 the first ruler tells it, at latch 2 the second one. At
latch 1 they tell it if they agree, and otherwise the pose lies in a corridor. -/
def threeRead (n : Nat) : Naming (Fin 3) n := fun p =>
  (if p 2 = 0 then some (p 0 / 3) else if p 2 = 2 then some (p 1 / 3)
    else if p 0 / 3 = p 1 / 3 then some (p 0 / 3) else none).bind
      fun i => if h : i < n then some ⟨i, h⟩ else none

/-- **Theorem 1.** For every puzzle on `n` states without loops and parallel moves, the two rulers and
the latch are this puzzle, with one reading for all puzzles. -/
theorem three_bars {n : Nat} (pos : 0 < n) (G : Net n) : IsPuzzle (threeBars G) (threeRead n) G := by
  have fine : ∀ c : Triple, Legal (ruler n pos whole) (ruler n pos whole) (related G) c ↔
      Fine G c.u c.v c.w := by
    intro c
    rw [legal_iff_fine, (low_whole _).1, (low_whole _).2, (low_whole _).1, (low_whole _).2]
    constructor
    · intro h; exact h _ _ (Or.inl rfl) (Or.inl rfl)
    · intro h a b ha hb
      rw [ha.elim id id, hb.elim id id]; exact h
  have h := puzzle_of_board (U := ruler n pos whole) (V := ruler n pos whole) (G := G)
    (M := threeBars G) vec tri (fun c h => three_legal.2 ((fine c).1 h))
    (fun p h => (fine (tri p)).2 (three_legal.1 h)) (fun p _ => vec_tri p) (fun _ _ => rfl)
    (fun _ _ _ _ h => near_vec h) (fun _ _ _ _ h => h.elim fun _ s => slide_tri s)
  have e : (fun p => (shown (ruler n pos whole) (ruler n pos whole) (tri p)).bind fun i =>
      if h : i < n then some (⟨i, h⟩ : Fin n) else none) = threeRead n := by
    funext p
    unfold threeRead shown
    show (if p 2 = 0 then some (low whole (p 0) / 3) else if p 2 = 2 then some (low whole (p 1) / 3)
      else if low whole (p 0) / 3 = low whole (p 1) / 3 then some (low whole (p 0) / 3) else none).bind _ = _
    rw [(low_whole _).1, (low_whole _).1]
  rwa [e] at h

/-! ## Both rulers cut into bars that take turns -/

section
variable {I : Type} [DecidableEq I] {M : Machine I} {x : I} {c : Cut (M.top x)}

/-- One step of the bar with half steps is one step of one new bar. -/
theorem spread_slide {y y' : I → Nat} (ty : y x ≤ stand c.ends (M.top x))
    (ty' : y' x ≤ stand c.ends (M.top x)) {i : I} (h : Slide i y y') :
    ∃ k, Slide k (spread (x := x) c y) (spread c y') := by
  by_cases e : i = x
  · have up : ∀ {y y' : I → Nat}, y' x ≤ stand c.ends (M.top x) → y' x = y x + 1 →
        (∀ j, j ≠ x → y' j = y j) → ∃ k, Slide k (spread (x := x) c y) (spread c y') := by
      intro y y' ty' one rest
      obtain ⟨j, hj, a, b⟩ := spot_next c (t := y x) (by omega)
      refine ⟨.inr ⟨j, hj⟩, Or.inl ?_, fun k ne => ?_⟩
      · show spot c (y' x) j = spot c (y x) j + 1
        rw [one]; exact a
      · cases k with
        | inl k => exact rest k.1 k.2
        | inr l =>
          show spot c (y' x) l.1 = spot c (y x) l.1
          rw [one]
          exact b l.1 l.2 fun z => ne (congrArg Sum.inr (Fin.ext z))
    subst e
    rcases h.one with o | o
    · exact up ty' o h.rest
    · obtain ⟨k, s⟩ := up ty o fun j ne => (h.rest j ne).symm
      exact ⟨k, s.back⟩
  · refine ⟨.inl ⟨i, e⟩, h.one, fun k ne => ?_⟩
    cases k with
    | inl k => exact h.rest k.1 fun z => ne (congrArg Sum.inl (Subtype.ext z))
    | inr l =>
      show spot c (y' x) l.1 = spot c (y x) l.1
      rw [h.rest x (Ne.symm e)]

theorem spread_put {a : Nat} {y : I → Nat} {i : I} (e : i ≠ x) :
    put (Sum.inl ⟨i, e⟩) a (spread (x := x) c y) = spread c (put i a y) := by
  funext k
  cases k with
  | inl k =>
    show (if Sum.inl k = (Sum.inl ⟨i, e⟩ : { i // i ≠ x } ⊕ Fin c.pieces) then a else y k.1) =
      if k.1 = i then a else y k.1
    by_cases z : k.1 = i
    · rw [if_pos z, if_pos (congrArg Sum.inl (Subtype.ext z))]
    · rw [if_neg z, if_neg fun h => z (congrArg Subtype.val (Sum.inl.inj h))]
  | inr l =>
    show (if Sum.inr l = (Sum.inl ⟨i, e⟩ : { i // i ≠ x } ⊕ Fin c.pieces) then a else spot c (y x) l.1) =
      spot c (put i a y x) l.1
    rw [if_neg (by simp), put_other (Ne.symm e)]

theorem merge_put {a : Nat} {p : { i // i ≠ x } ⊕ Fin c.pieces → Nat} {i : I} (e : i ≠ x) :
    merge (x := x) c (put (Sum.inl ⟨i, e⟩) a p) = put i a (merge c p) := by
  funext k
  unfold merge
  by_cases z : k = x
  · rw [dif_pos z, put_other (by rw [z]; exact Ne.symm e), dif_pos z]
    refine RelayCut.sum_congr fun j hj => ?_
    rw [dif_pos hj, dif_pos hj, put_other (by simp)]
  · rw [dif_neg z]
    by_cases w : k = i
    · subst w; rw [put_same, put_same]
    · rw [put_other w, dif_neg z, put_other fun h => w (congrArg Subtype.val (Sum.inl.inj h))]

end

section
variable {n : Nat} (pos : 0 < n) (G : Net n) (c c' : Cut (3 * n - 2))

/-- The three bars with the first ruler cut. -/
def cutOne : Machine ({ i : Fin 3 // i ≠ 0 } ⊕ Fin c.pieces) := relay (threeBars G) 0 c

/-- The name of the second ruler among these bars. -/
def second : { i : Fin 3 // i ≠ 0 } ⊕ Fin c.pieces := .inl ⟨1, by decide⟩

/-- The bars after both cuts. -/
abbrev Team : Type := { i : { i : Fin 3 // i ≠ 0 } ⊕ Fin c.pieces // i ≠ second c } ⊕ Fin c'.pieces

/-- **The machine with short bars.** Both rulers are cut into pieces, and the pieces take turns. -/
def cutBoth : Machine (Team c c') := relay (cutOne G c) (second c) c'

/-- The stops of both rulers and the place of the latch. -/
def gather (p : Team c c' → Nat) : Triple :=
  tri (merge (x := (0 : Fin 3)) c (merge (x := second c) c' p))

/-- The pose of the short bars for two stops and a place of the latch. -/
def deal (t : Triple) : Team c c' → Nat :=
  spread (x := second c) c' (spread (x := (0 : Fin 3)) c (vec t))

theorem cutBoth_legal {y : { i : Fin 3 // i ≠ 0 } ⊕ Fin c.pieces → Nat}
    (h0 : merge (x := (0 : Fin 3)) c y 0 ≤ stand c.ends (3 * n - 2))
    (e : spread (x := (0 : Fin 3)) c (merge c y) = y) :
    (halved (cutOne G c) (second c) c'.ends).Legal y ↔
      Legal (ruler n pos c.ends) (ruler n pos c'.ends) (related G)
        (tri (merge (x := (0 : Fin 3)) c y)) := by
  have ne : (1 : Fin 3) ≠ 0 := by decide
  have part : ∀ b, (cutOne G c).Legal (put (second c) b y) ↔
      ∀ a, a = low c.ends (merge (x := (0 : Fin 3)) c y 0) ∨
        a = high c.ends (merge (x := (0 : Fin 3)) c y 0) → Fine G a b (merge (x := (0 : Fin 3)) c y 2) := by
    intro b
    have e' : put (second c) b y = spread (x := (0 : Fin 3)) c (put 1 b (merge c y)) := by
      have := spread_put (M := threeBars G) (x := (0 : Fin 3)) (c := c) (a := b) (y := merge c y) ne
      rw [e] at this
      exact this
    have z : put 1 b (merge (x := (0 : Fin 3)) c y) 0 = merge (x := (0 : Fin 3)) c y 0 :=
      put_other (Ne.symm ne) _ _
    have l := spread_legal (M := threeBars G) (x := (0 : Fin 3)) (c := c)
      (y := put 1 b (merge c y)) (by rw [z]; exact h0)
    rw [e']
    refine l.trans ?_
    rw [halved_legal, three_legal, three_legal, z]
    constructor
    · rintro ⟨h1, h2⟩ a (rfl | rfl)
      · exact h1
      · exact h2
    · intro h
      exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  have s : y (second c) = merge (x := (0 : Fin 3)) c y 1 := rfl
  rw [halved_legal, part, part, legal_iff_fine, s]
  constructor
  · rintro ⟨h1, h2⟩ a b ha (hb | hb)
    · rw [hb]; exact h1 a ha
    · rw [hb]; exact h2 a ha
  · intro h
    exact ⟨fun a ha => h a _ ha (Or.inl rfl), fun a ha => h a _ ha (Or.inr rfl)⟩

/-- The reading of the short bars. It does not depend on the puzzle. -/
def teamRead : Naming (Team c c') n := fun p =>
  (shown (ruler n pos c.ends) (ruler n pos c'.ends) (gather c c' p)).bind fun i =>
    if h : i < n then some ⟨i, h⟩ else none

theorem cutBoth_puzzle : IsPuzzle (cutBoth G c c') (teamRead pos c c') G := by
  have back : ∀ t : Triple, t.u ≤ stand c.ends (3 * n - 2) →
      merge (x := (0 : Fin 3)) c (spread c (vec t)) = vec t := fun t h =>
    merge_spread (M := threeBars G) (x := (0 : Fin 3)) (c := c) (y := vec t) h
  have back' : ∀ t : Triple, t.v ≤ stand c'.ends (3 * n - 2) →
      merge (x := second c) c' (deal c c' t) = spread (x := (0 : Fin 3)) c (vec t) := fun t h =>
    merge_spread (M := cutOne G c) (x := second c) (c := c') (y := spread c (vec t)) h
  have first : ∀ p, (cutBoth G c c').Legal p →
      merge (x := (0 : Fin 3)) c (merge (x := second c) c' p) 0 ≤ stand c.ends (3 * n - 2) ∧
      spread (x := (0 : Fin 3)) c (merge c (merge (x := second c) c' p)) =
        merge (x := second c) c' p := by
    intro p hp
    have ne : (1 : Fin 3) ≠ 0 := by decide
    have h := (halved_legal.1 (merge_legal (M := cutOne G c) hp)).1
    obtain ⟨a, b⟩ := spread_merge (M := threeBars G) (x := (0 : Fin 3)) (c := c) h
    have m : ∀ v, merge (x := (0 : Fin 3)) c (put (second c) v (merge (x := second c) c' p)) =
        put 1 v (merge c (merge (x := second c) c' p)) := fun v =>
      merge_put (M := threeBars G) (x := (0 : Fin 3)) (c := c) ne
    rw [m, put_other (Ne.symm ne)] at a
    refine ⟨a, funext fun k => ?_⟩
    cases k with
    | inl k => show merge (x := (0 : Fin 3)) c _ k.1 = _; exact dif_neg k.2
    | inr l =>
      have := congrFun b (.inr l)
      rw [put_other (by unfold second; simp)] at this
      refine Eq.trans ?_ this
      show spot c _ l.1 = spot c _ l.1
      rw [m, put_other (Ne.symm ne)]
  refine puzzle_of_board (deal c c') (gather c c') ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have b := back t ht.lu
    have e := (@cutBoth_legal n pos G c c' (spread (x := (0 : Fin 3)) c (vec t))
      (by rw [b]; exact ht.lu) (by rw [b])).2 (by rw [b]; exact ht)
    exact (spread_legal (M := cutOne G c) (x := second c) (c := c') ht.lv).2 e
  · intro p hp
    obtain ⟨a, b⟩ := first p hp
    exact (cutBoth_legal pos G c c' a b).1 (merge_legal (M := cutOne G c) hp)
  · intro p hp
    unfold deal gather
    rw [vec_tri, (first p hp).2]
    exact (spread_merge (M := cutOne G c) hp).2
  · intro t ht
    unfold gather
    rw [back' t ht.lv, back t ht.lu]
    rfl
  · intro t t' ht ht' a
    obtain ⟨i, s⟩ := near_vec a
    obtain ⟨k, s⟩ := spread_slide (M := threeBars G) (x := (0 : Fin 3)) (c := c) ht.lu ht'.lu s
    exact spread_slide (M := cutOne G c) (x := second c) (c := c') ht.lv ht'.lv s
  · rintro p q _ _ ⟨k, s⟩
    exact slide_tri (slide_merge (M := threeBars G) (x := (0 : Fin 3)) (c := c)
      (slide_merge (M := cutOne G c) (x := second c) (c := c') s))

end

/-! ## Numbering the bars -/

/-- The same machine with other names for the bars. -/
theorem puzzle_rename {I J : Type} {n : Nat} {M : Machine I} {read : Naming I n} {G : Net n}
    (f : I → J) (g : J → I) (gf : ∀ i, g (f i) = i) (fg : ∀ j, f (g j) = j)
    (h : IsPuzzle M read G) :
    IsPuzzle (Machine.mk (fun j => M.top (g j)) fun j k => M.ok (g j) (g k))
      (fun p => read fun i => p (f i)) G := by
  obtain ⟨R, ex, names⟩ := h
  have gi : ∀ {j k}, g j = g k → j = k := fun {j k} e => by rw [← fg j, e, fg]
  have fi : ∀ {i k}, f i = f k → i = k := fun {i k} e => by rw [← gf i, e, gf]
  have legal : ∀ p : J → Nat,
      (Machine.mk (fun j => M.top (g j)) fun j k => M.ok (g j) (g k)).Legal p →
      M.Legal fun i => p (f i) := by
    intro p l
    refine ⟨fun i => ?_, fun i k ne => ?_⟩
    · have a : p (f i) ≤ M.top (g (f i)) := l.low (f i)
      rwa [gf] at a
    · have a : M.ok (g (f i)) (g (f k)) (p (f i)) (p (f k)) := l.fit (f i) (f k) fun e => ne (fi e)
      rwa [gf, gf] at a
  obtain ⟨R', ex', same⟩ := reading_map (adj' := Step)
    (Q := (Machine.mk (fun j => M.top (g j)) fun j k => M.ok (g j) (g k)).Legal)
    (fun p j => p (g j)) (fun p i => p (f i))
    (fun p l => ⟨fun j => l.low (g j), fun j k ne => l.fit _ _ fun e => ne (gi e)⟩) legal
    (fun p _ => funext fun j => congrArg p (fg j)) (fun p _ => funext fun i => congrArg p (gf i))
    (fun p q _ _ ⟨i, s⟩ => ⟨f i, by
      refine ⟨?_, fun j ne => s.rest _ fun e => ne (by rw [← e, fg])⟩
      show q (g (f i)) = p (g (f i)) + 1 ∨ p (g (f i)) = q (g (f i)) + 1
      rw [gf]; exact s.one⟩)
    (fun p q _ _ ⟨j, s⟩ => ⟨g j, by
      refine ⟨?_, fun i ne => s.rest _ fun e => ne (by rw [← e, gf])⟩
      show q (f (g j)) = p (f (g j)) + 1 ∨ p (f (g j)) = q (f (g j)) + 1
      rw [fg]; exact s.one⟩) R ex
  refine ⟨R', ex', fun v p l => ?_⟩
  rw [same _ _ l]
  exact names v _ (legal p l)

/-! ## Any number of bars from 3 to 6 n - 1 -/

theorem div_mono {a b k : Nat} (hk : 0 < k) (h : a ≤ b) : a / k ≤ b / k := by
  rw [Nat.le_div_iff_mul_le hk]
  exact Nat.le_trans (Nat.div_mul_le_self a k) h

theorem div_anti {a k l : Nat} (hk : 0 < k) (h : k ≤ l) : a / l ≤ a / k := by
  rw [Nat.le_div_iff_mul_le hk]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.div_mul_le_self a l)

/-- Nearly equal pieces have at most `(m - 1) / k + 1` places, and none is empty. -/
theorem piece_size {m k : Nat} (hk : 0 < k) (le : k ≤ m) (j : Nat) :
    j * m / k < (j + 1) * m / k ∧ (j + 1) * m / k ≤ j * m / k + ((m - 1) / k + 1) := by
  have e : (j + 1) * m = j * m + m := Nat.succ_mul j m
  rw [e]
  constructor
  · have h : (j * m + k) / k = j * m / k + 1 := Nat.add_div_right _ hk
    have : (j * m + k) / k ≤ (j * m + m) / k := div_mono hk (by omega)
    omega
  · generalize j * m = a
    have h1 := Nat.div_add_mod a k
    have h2 := Nat.mod_lt a hk
    have h3 := Nat.div_add_mod (m - 1) k
    have h4 := Nat.mod_lt (m - 1) hk
    have h5 : k * (a / k + ((m - 1) / k + 1)) = k * (a / k) + k * ((m - 1) / k) + k := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have h6 : (a + m) / k < a / k + ((m - 1) / k + 1) + 1 := by
      rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm, Nat.mul_succ, h5]
      omega
    omega

/-- The track with the places 0 to `t` cut into `k` nearly equal pieces. -/
def evenly (t k : Nat) (hk : 0 < k) (le : k ≤ t + 1) : Cut t where
  pieces := k
  first j := j * (t + 1) / k
  zero := by show 0 * (t + 1) / k = 0; rw [Nat.zero_mul, Nat.zero_div]
  last := Nat.mul_div_cancel_left _ hk
  up j _ := (piece_size hk le j).1

theorem evenly_top {t k : Nat} (hk : 0 < k) (le : k ≤ t + 1) {j : Nat} (hj : j < k) :
    (k = 1 → (evenly t k hk le).top j + 1 ≤ t + 1) ∧
    (k = 2 → (evenly t k hk le).top j + 1 ≤ t / k + 2) ∧
    (evenly t k hk le).top j + 1 ≤ t / k + 3 := by
  have s := piece_size hk le j
  have s' : (evenly t k hk le).first (j + 1) - (evenly t k hk le).first j ≤ t / k + 1 := by
    show (j + 1) * (t + 1) / k - j * (t + 1) / k ≤ _
    have s := s.2
    rw [Nat.add_sub_cancel] at s
    omega
  have f := front_cases j
  have p : (evenly t k hk le).pieces = k := rfl
  have c := top_cases (evenly t k hk le) hj
  rw [p] at c
  refine ⟨fun one => ?_, fun two => ?_, ?_⟩
  · subst one
    rw [Nat.div_one] at s'
    omega
  · omega
  · omega

/-- The number of places of the longest bar when `N` bars share `n` states. -/
def longest (n N : Nat) : Nat :=
  if (N - 1) / 2 = 1 then max 3 (3 * n - 1) else (3 * n - 2) / ((N - 1) / 2) + 3

theorem longest_three (n : Nat) : longest n 3 = max 3 (3 * n - 1) := rfl

theorem longest_last {n : Nat} (h : 0 < n) : longest n (6 * n - 1) = 3 := by
  unfold longest
  have e : (6 * n - 1 - 1) / 2 = 3 * n - 1 := by omega
  rw [e]
  split
  · omega
  · rw [Nat.div_eq_of_lt (by omega)]

theorem longest_bound {n N : Nat} (hn : 0 < n) (h3 : 3 ≤ N) (hN : N ≤ 6 * n - 1) :
    N * longest n N ≤ 24 * n ∧ (N ≤ 2 * n + 2 → N * longest n N ≤ 12 * n + 8) := by
  unfold longest
  generalize hb : (N - 1) / 2 = b
  by_cases one : b = 1
  · rw [if_pos one]
    have : N = 3 ∨ N = 4 := by omega
    rcases this with e | e <;> subst e <;> omega
  · rw [if_neg one]
    have b2 : 2 ≤ b := by omega
    have bm : b ≤ 3 * n - 1 := by omega
    have q1 : b * ((3 * n - 2) / b) ≤ 3 * n - 2 := Nat.mul_div_le _ _
    generalize hq : (3 * n - 2) / b = q at q1
    have le : N * (q + 3) ≤ (2 * b + 2) * (q + 3) := Nat.mul_le_mul_right _ (by omega)
    have e : (2 * b + 2) * (q + 3) = 2 * (b * q) + 2 * q + 6 * b + 6 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    rw [e] at le
    constructor
    · by_cases z : q = 0
      · subst z; omega
      · -- `q + b ≤ q b + 1`
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have k : (b' + 1) * (q' + 1) = b' * q' + b' + q' + 1 := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        omega
    · intro small
      have bn : b ≤ n := by omega
      have k : q + 3 * b ≤ 3 * n + 3 := by
        obtain ⟨d, rfl⟩ : ∃ d, n = b + d := ⟨n - b, by omega⟩
        have lt : 3 * (b + d) - 2 < b * (3 * d + 4) := by
          have a : 2 * d ≤ b * d := Nat.mul_le_mul_right _ b2
          have c : b * (3 * d + 4) = 3 * (b * d) + 4 * b := by
            rw [Nat.mul_add, Nat.mul_left_comm]; omega
          omega
        have lt' : q < 3 * d + 4 := by
          rw [← hq, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm _ b]
          exact lt
        omega
      omega

section
variable {n : Nat} (c c' : Cut (3 * n - 2))

/-- The tracks of the bars do not depend on the puzzle. -/
theorem same_tracks (G H : Net n) : (cutBoth G c c').top = (cutBoth H c c').top := by
  funext k
  match k with
  | .inl ⟨.inl ⟨0, _⟩, _⟩ => rfl
  | .inl ⟨.inl ⟨1, _⟩, _⟩ => rfl
  | .inl ⟨.inl ⟨2, _⟩, _⟩ => rfl
  | .inl ⟨.inr _, _⟩ => rfl
  | .inr _ => rfl

/-- The latch has number 0. Then come the pieces of the first ruler and those of the second. -/
def toNumber : Team c c' → Fin (c.pieces + c'.pieces + 1)
  | .inl ⟨.inl _, _⟩ => ⟨0, by omega⟩
  | .inl ⟨.inr j, _⟩ => ⟨j.val + 1, by have := j.isLt; omega⟩
  | .inr j => ⟨c.pieces + j.val + 1, by have := j.isLt; omega⟩

def latch : Team c c' := .inl ⟨.inl ⟨2, by decide⟩, by
  unfold second; intro h
  exact absurd (congrArg Subtype.val (Sum.inl.inj h)) (by decide)⟩

def ofNumber (i : Fin (c.pieces + c'.pieces + 1)) : Team c c' :=
  if h : i.val = 0 then latch c c'
  else if h' : i.val - 1 < c.pieces then .inl ⟨.inr ⟨i.val - 1, h'⟩, by unfold second; simp⟩
  else .inr ⟨i.val - 1 - c.pieces, by have := i.isLt; omega⟩

theorem to_of (i : Fin (c.pieces + c'.pieces + 1)) : toNumber c c' (ofNumber c c' i) = i := by
  unfold ofNumber
  split
  · next h => exact Fin.ext h.symm
  · split
    · exact Fin.ext (show i.val - 1 + 1 = i.val by omega)
    · exact Fin.ext (show c.pieces + (i.val - 1 - c.pieces) + 1 = i.val by omega)

theorem of_to (k : Team c c') : ofNumber c c' (toNumber c c' k) = k := by
  match k with
  | .inl ⟨.inl ⟨i, h⟩, h'⟩ =>
    match i with
    | 0 => exact absurd rfl h
    | 1 => exact absurd rfl h'
    | 2 => rfl
  | .inl ⟨.inr j, _⟩ =>
    unfold ofNumber toNumber
    have := j.isLt
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, dite_false, this, dite_true]
  | .inr j =>
    unfold ofNumber toNumber
    have e : ¬ (c.pieces + j.val < c.pieces) := by omega
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, dite_false, e, Nat.add_sub_cancel_left]

end

/-- **Any number of bars from 3 to `6 n - 1`.** There are `N` bars with fixed tracks of at most
`longest n N` places and one reading. By a change of the contacts between pairs they are every puzzle
on `n` named states without loops and parallel moves. -/
theorem many_bars {n N : Nat} (hn : 0 < n) (h3 : 3 ≤ N) (hN : N ≤ 6 * n - 1) :
    ∃ (top : Fin N → Nat) (read : Naming (Fin N) n), (∀ i, top i + 1 ≤ longest n N) ∧
      ∀ G : Net n, ∃ ok, IsPuzzle (Machine.mk top ok) read G := by
  let c := evenly (3 * n - 2) (N / 2) (by omega) (by omega)
  let c' := evenly (3 * n - 2) ((N - 1) / 2) (by omega) (by omega)
  have size : c.pieces + c'.pieces + 1 = N := by
    show N / 2 + (N - 1) / 2 + 1 = N
    omega
  have main : ∃ (top : Fin (c.pieces + c'.pieces + 1) → Nat)
      (read : Naming (Fin (c.pieces + c'.pieces + 1)) n), (∀ i, top i + 1 ≤ longest n N) ∧
      ∀ G : Net n, ∃ ok, IsPuzzle (Machine.mk top ok) read G := by
    let empty : Net n := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩
    refine ⟨fun i => (cutBoth empty c c').top (ofNumber c c' i),
      fun p => teamRead hn c c' fun i => p (toNumber c c' i), fun i => ?_, fun G => ?_⟩
    · show (cutBoth empty c c').top (ofNumber c c' i) + 1 ≤ longest n N
      generalize ofNumber c c' i = k
      match k with
      | .inl ⟨.inl ⟨i, h⟩, h'⟩ =>
        match i with
        | 0 => exact absurd rfl h
        | 1 => exact absurd rfl h'
        | 2 =>
          show 3 ≤ longest n N
          unfold longest
          split
          · omega
          · exact Nat.le_add_left _ _
      | .inl ⟨.inr j, _⟩ =>
        show c.top j.val + 1 ≤ longest n N
        have t := evenly_top (t := 3 * n - 2) (k := N / 2) (by omega) (by omega) j.isLt
        have t : (N / 2 = 1 → c.top j.val + 1 ≤ 3 * n - 2 + 1) ∧
          (N / 2 = 2 → c.top j.val + 1 ≤ (3 * n - 2) / (N / 2) + 2) ∧
          c.top j.val + 1 ≤ (3 * n - 2) / (N / 2) + 3 := t
        unfold longest
        split
        · next h =>
          have : N / 2 = 1 ∨ N / 2 = 2 := by omega
          rcases this with e | e
          · have := t.1 e; omega
          · have := t.2.1 e
            rw [e] at this
            omega
        · next h =>
          have : (3 * n - 2) / (N / 2) ≤ (3 * n - 2) / ((N - 1) / 2) :=
            div_anti (by omega) (by omega)
          omega
      | .inr j =>
        show c'.top j.val + 1 ≤ longest n N
        have t := evenly_top (t := 3 * n - 2) (k := (N - 1) / 2) (by omega) (by omega) j.isLt
        have t : ((N - 1) / 2 = 1 → c'.top j.val + 1 ≤ 3 * n - 2 + 1) ∧
          ((N - 1) / 2 = 2 → c'.top j.val + 1 ≤ (3 * n - 2) / ((N - 1) / 2) + 2) ∧
          c'.top j.val + 1 ≤ (3 * n - 2) / ((N - 1) / 2) + 3 := t
        unfold longest
        split
        · next h => have := t.1 h; omega
        · exact t.2.2
    · rw [same_tracks c c' empty G]
      exact ⟨_, puzzle_rename (toNumber c c') (ofNumber c c') (of_to c c') (to_of c c')
        (cutBoth_puzzle hn G c c')⟩
  rw [size] at main
  exact main

/-- **Bars times places stays below `24 n`.** For every number `N` of bars from 3 to `6 n - 1` there are
`N` bars with at most `l` places each and one reading that can be every puzzle on `n` named states,
with `N l` at most `24 n`, and at most `12 n + 8` if `N` is at most `2 n + 2`. -/
theorem bars_times_places_upper {n N : Nat} (hn : 0 < n) (h3 : 3 ≤ N) (hN : N ≤ 6 * n - 1) :
    ∃ l, N * l ≤ 24 * n ∧ (N ≤ 2 * n + 2 → N * l ≤ 12 * n + 8) ∧
      ∃ (top : Fin N → Nat) (read : Naming (Fin N) n), (∀ i, top i + 1 ≤ l) ∧
        ∀ G : Net n, ∃ ok, IsPuzzle (Machine.mk top ok) read G :=
  ⟨longest n N, (longest_bound hn h3 hN).1, (longest_bound hn h3 hN).2, many_bars hn h3 hN⟩

/-- **Three places on a bar are enough.** `6 n - 1` bars with at most three places each and one reading
can be every puzzle on `n` named states. -/
theorem three_places {n : Nat} (hn : 0 < n) :
    ∃ (top : Fin (6 * n - 1) → Nat) (read : Naming (Fin (6 * n - 1)) n), (∀ i, top i + 1 ≤ 3) ∧
      ∀ G : Net n, ∃ ok, IsPuzzle (Machine.mk top ok) read G := by
  have h := many_bars hn (N := 6 * n - 1) (by omega) (by omega)
  rwa [longest_last hn] at h

end RulersAndLatch
