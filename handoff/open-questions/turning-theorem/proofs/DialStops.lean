-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Which in-between stops do dials need?

Prepend GridMotion.lean. This file uses its lines without gaps, its real numbers and its notion of
continuity.

Dials turn on separate fixed axles and get in each other's way in pairs. A player can turn them
smoothly, many at once and at any speeds. This file says when whole clicks capture every such motion,
which stops have to be added if they do not, and how many single turns replace a joint turn of parts
that mesh.

**The model.** A dial is given by its angle, counted along the unwound circle, so a full turn is a
shift by one unit. On each dial there are marks (`Rim`, and `dial` for marks that repeat after every
turn). They cut it into cells: the cell `2 k` is the mark `k` alone and the cell `2 k + 1` is the open
arc behind it. Two parts are in each other's way when their cells are listed in a table. The tables
that matter are those of `openArcs` and `closedArcs`. There every pair of parts has a list of meeting
places. At a meeting place the two parts collide when both are between two of their marks. With open
arcs touching is allowed, with closed arcs it is not. `legal_open` and `legal_closed` say in real
angles what the tables say in cells. Two thin upright walls along circles around two axles meet only
where the circles cross, so they give such tables. This step from solid walls to arcs is written in
research/universal/dial_stops.md and not in this file. A slider is a dial whose end stops are a fixed
neighbor that blocks everything beyond them.

**What is proved.**
* `turning_iff_steps`: a continuous motion with many dials turning at once joins two arrangements
  exactly when a finite walk joins their cells in which one dial at a time enters a neighboring cell.
  All this needs is that of two neighboring cells one blocks at least as much as the other (`Fair`).
  `open_fair` and `closed_fair` show this for all unions of arcs.
* `test_exact`: the test for clicks. From every cell of a dial one can turn in one direction to a click
  and meet only cells that block no more than the first cell. A kit of dials passes the test exactly
  when no dial is ever stuck between two clicks, in any machine made from any number of copies of
  these dials. Three dials are enough to show a failure (`stuck_three`). `one_turn` says that only the
  cells of one turn have to be tried. `test_iff_valleys` says that the test asks exactly for one click
  in every valley, a run of cells that block less than both neighbors.
* `clicks_capture` and `reach_clicks`: if the test is passed, then continuous motion and single turns
  from click to click join the same arrangements at clicks, and every arrangement can be turned to
  clicks.
* `pairs_not_enough`: three dials with two clicks each. Any two of them are captured by whole clicks.
  All three together are not: a continuous motion joins two arrangements at clicks, and in the first
  of them no dial can reach another click.
* `staircase` and `exact_turns`: parts that turn together while they mesh. If every arrangement is
  legal that lies between two neighboring ones of `Q + 1` arrangements on the way, then
  `(n - 1) Q + 1` single turns do the same for `n` parts. When `n` parts mesh with a play of one unit
  and turn from zero to a place beyond `Q - 1` and at most at `Q`, then this number is exact. The
  places are real numbers here, not grid points.
* `one_group`: for parts of any shape with any independent motions, every joint motion can be replaced
  by finitely many moves of single groups of parts that touch. This covers gears and noncircular cams.

**What is not covered.** Loose axles, friction, and collisions that need three parts at once. That a
motion with clearance `c` and travel `L` splits into `L / 2c` pieces as `staircase` wants them is
written only. So is the exact condition for two parts with curved rules, and the statement that clicks
keep the loops of the space.

**Nearest earlier results.** Coordination spaces of robots on fixed tracks (O'Donnell and Lozano-Pérez
1989; Ghrist and LaValle, SIAM J. Control Optim. 45, 2006, https://epubs.siam.org/doi/10.1137/040609860)
have the same pairwise obstacles and are studied there on a fine grid. Configuration spaces of
mechanisms with fixed axles were computed by Joskowicz and Sacks (Artificial Intelligence 51, 1991).
Replacing a value by one that leaves the neighbors more room is neighborhood substitution (Freuder,
AAAI 1991), and a graph in which everything folds this way is dismantlable (Brightwell and Winkler,
J. Combin. Theory B 78, 2000). No earlier source was found for the exact test, for the example with
three dials, or for the exact number of single turns. In the repository, crossbar_retract.md shrinks
the legal space onto whole positions when each collision set contains the box of half steps around one
pair of clicks.
-/

namespace DialStops

open GridMotion
open GridMotion.Line (le le_trans zero shift whole whole_mono whole_shift shift_mono shift_le
  shift_shift shift_zero)
open GridMotion.Continuum (total dense antisymm floor_le)

variable {P K T : Type}

/-! ### The cells of one dial -/

/-- The marked places on one dial, counted along the unwound circle. They go on forever in both
directions. On a real dial they repeat after one turn. -/
structure Rim (T : Type) [Continuum T] where
  edge : Int → T
  rise : ∀ k, lt (edge k) (edge (k + 1))
  low : ∀ t, ∃ k, le (edge k) t
  high : ∀ t, ∃ k, lt t (edge k)

/-- The cells of a dial. The even number `2 k` is the cell that holds only the mark `k`. The odd
number `2 k + 1` is the open arc between the marks `k` and `k + 1`. -/
def Rim.In [Continuum T] (m : Rim T) (c : Int) (t : T) : Prop :=
  (c % 2 = 0 ∧ t = m.edge (c / 2)) ∨
    (c % 2 = 1 ∧ lt (m.edge (c / 2)) t ∧ lt t (m.edge (c / 2 + 1)))

theorem lt_self [Line T] (t : T) : ¬ lt t t := fun h => h (le_self t)

theorem gap {i j : Int} (h : i < j) : ∃ n : Nat, j = i + n + 1 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j - i - 1)
  exact ⟨n, by omega⟩

theorem Rim.edge_lt [Continuum T] (m : Rim T) {i j : Int} (h : i < j) :
    lt (m.edge i) (m.edge j) := by
  obtain ⟨n, rfl⟩ := gap h
  clear h
  induction n with
  | zero => simpa using m.rise i
  | succ n ih =>
    refine lt_of_lt_le ih (le_of_lt ?_)
    have := m.rise (i + n + 1)
    rwa [show i + (n : Int) + 1 + 1 = i + ((n + 1 : Nat) : Int) + 1 by omega] at this

theorem Rim.edge_le [Continuum T] (m : Rim T) {i j : Int} (h : i ≤ j) :
    le (m.edge i) (m.edge j) := by
  rcases (by omega : i < j ∨ i = j) with h | rfl
  · exact le_of_lt (m.edge_lt h)
  · exact le_self _

theorem Rim.In.ge [Continuum T] {m : Rim T} {c : Int} {t : T} (h : m.In c t) :
    le (m.edge (c / 2)) t := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h, _⟩
  · exact le_self _
  · exact le_of_lt h

/-- Going forward never lowers the number of the cell. -/
theorem Rim.In.mono [Continuum T] {m : Rim T} {c d : Int} {s t : T} (h : m.In c s) (i : m.In d t)
    (st : le s t) : c ≤ d := by
  refine Int.not_lt.1 fun dc => ?_
  have far : ∀ j, j ≤ c / 2 → lt t (m.edge j) → False := fun j hj k =>
    k (le_trans (m.edge_le hj) (le_trans h.ge st))
  rcases i with ⟨d0, rfl⟩ | ⟨d1, _, k⟩
  · by_cases e : c / 2 = d / 2
    · rcases h with ⟨c0, _⟩ | ⟨_, h, _⟩
      · omega
      · rw [e] at h
        exact h st
    · exact far (c / 2) (Int.le_refl _) (m.edge_lt (by omega))
  · exact far _ (by omega) k

theorem Rim.In.unique [Continuum T] {m : Rim T} {c d : Int} {t : T} (h : m.In c t)
    (i : m.In d t) : c = d :=
  Int.le_antisymm (h.mono i (le_self t)) (i.mono h (le_self t))

theorem Rim.exists_cell [Continuum T] (m : Rim T) (t : T) : ∃ c, m.In c t := by
  obtain ⟨i, hi⟩ := m.low t
  obtain ⟨j, hj⟩ := m.high t
  have ij : i < j := Int.not_le.1 fun c => hj (le_trans (m.edge_le c) hi)
  obtain ⟨n, rfl⟩ := gap ij
  clear ij
  have : ∃ k, le (m.edge k) t ∧ lt t (m.edge (k + 1)) := by
    induction n with
    | zero => exact ⟨i, hi, by simpa using hj⟩
    | succ n ih =>
      by_cases c : lt t (m.edge (i + n + 1))
      · exact ih c
      · refine ⟨i + n + 1, Classical.byContradiction c, ?_⟩
        rwa [show i + (n : Int) + 1 + 1 = i + ((n + 1 : Nat) : Int) + 1 by omega]
  obtain ⟨k, a, b⟩ := this
  by_cases c : le t (m.edge k)
  · refine ⟨2 * k, Or.inl ⟨by omega, ?_⟩⟩
    rw [show 2 * k / 2 = k by omega]
    exact antisymm c a
  · refine ⟨2 * k + 1, Or.inr ⟨by omega, ?_⟩⟩
    rw [show (2 * k + 1) / 2 = k by omega]
    exact ⟨c, b⟩

/-- No cell is empty. -/
theorem Rim.In.some [Continuum T] (m : Rim T) (c : Int) : ∃ t, m.In c t := by
  rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with h | h
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨t, a, b⟩ := dense (m.rise (c / 2))
    exact ⟨t, Or.inr ⟨h, a, b⟩⟩

/-- The cell in which a place lies. -/
noncomputable def Rim.cell [Continuum T] (m : Rim T) (t : T) : Int :=
  Classical.choose (m.exists_cell t)

theorem Rim.cell_in [Continuum T] (m : Rim T) (t : T) : m.In (m.cell t) t :=
  Classical.choose_spec (m.exists_cell t)

theorem Rim.In.cell [Continuum T] {m : Rim T} {c : Int} {t : T} (h : m.In c t) : m.cell t = c :=
  (m.cell_in t).unique h

theorem Rim.cell_mono [Continuum T] (m : Rim T) {s t : T} (h : le s t) : m.cell s ≤ m.cell t :=
  (m.cell_in s).mono (m.cell_in t) h

theorem Rim.cell_edge [Continuum T] (m : Rim T) (k : Int) : m.cell (m.edge k) = 2 * k := by
  refine Rim.In.cell (Or.inl ⟨by omega, ?_⟩)
  rw [show 2 * k / 2 = k by omega]

/-- A place is beyond the mark `k` exactly when its cell is. -/
theorem Rim.beyond [Continuum T] (m : Rim T) {k : Int} {t : T} :
    lt (m.edge k) t ↔ 2 * k < m.cell t := by
  constructor
  · intro h
    have a := m.cell_mono (le_of_lt h)
    rw [m.cell_edge] at a
    refine Classical.byContradiction fun e => ?_
    have e : 2 * k = m.cell t := by omega
    have i := m.cell_in t
    rw [← e] at i
    rcases i with ⟨_, r⟩ | ⟨o, _⟩
    · rw [r, show 2 * k / 2 = k by omega] at h
      exact lt_self _ h
    · omega
  · intro h c
    have a := m.cell_mono c
    rw [m.cell_edge] at a
    omega

theorem Rim.short [Continuum T] (m : Rim T) {k : Int} {t : T} :
    lt t (m.edge k) ↔ m.cell t < 2 * k := by
  constructor
  · intro h
    have a := m.cell_mono (le_of_lt h)
    rw [m.cell_edge] at a
    refine Classical.byContradiction fun e => ?_
    have e : m.cell t = 2 * k := by omega
    have i := m.cell_in t
    rw [e] at i
    rcases i with ⟨_, r⟩ | ⟨o, _⟩
    · rw [r, show 2 * k / 2 = k by omega] at h
      exact lt_self _ h
    · omega
  · intro h c
    have a := m.cell_mono c
    rw [m.cell_edge] at a
    omega

/-- Within a short time a dial stays in its cell or enters a neighboring one. -/
theorem Rim.around [Continuum T] (m : Rim T) {f : T → T} (cf : Continuous f) (t : T) :
    Around t fun w => m.cell (f w) ≤ m.cell (f t) + 1 ∧ m.cell (f t) ≤ m.cell (f w) + 1 := by
  rcases (by omega : m.cell (f t) % 2 = 0 ∨ m.cell (f t) % 2 = 1) with h | h
  · have a : lt (m.edge (m.cell (f t) / 2 - 1)) (f t) := m.beyond.2 (by omega)
    have b : lt (f t) (m.edge (m.cell (f t) / 2 + 1)) := m.short.2 (by omega)
    refine (((cf t _).1 a).and ((cf t _).2 b)).mono fun w c => ?_
    have a := m.beyond.1 c.1
    have b := m.short.1 c.2
    omega
  · have a : lt (m.edge (m.cell (f t) / 2)) (f t) := m.beyond.2 (by omega)
    have b : lt (f t) (m.edge (m.cell (f t) / 2 + 1)) := m.short.2 (by omega)
    refine (((cf t _).1 a).and ((cf t _).2 b)).mono fun w c => ?_
    have a := m.beyond.1 c.1
    have b := m.short.1 c.2
    omega

/-! ### What blocks what -/

/-- A table says for two parts and a cell of each whether the two parts get in each other's way. -/
abbrev Table (P : Type) := P → P → Int → Int → Prop

/-- No two parts get in each other's way. -/
def Legal (B : Table P) (c : P → Int) : Prop := ∀ p q, p ≠ q → ¬ B p q (c p) (c q)

/-- Whatever the part `p` blocks in the cell `a`, it also blocks in the cell `b`. -/
def Under (B : Table P) (p : P) (a b : Int) : Prop := ∀ q y, B p q a y → B p q b y

/-- Blocking is mutual, and of two neighboring cells one blocks at least as much as the other.
`open_fair` and `closed_fair` show that unions of arcs have this property. -/
structure Fair (B : Table P) : Prop where
  sym : ∀ {p q a b}, B p q a b → B q p b a
  compare : ∀ p a, Under B p a (a + 1) ∨ Under B p (a + 1) a

theorem Under.refl {B : Table P} {p : P} {a : Int} : Under B p a a := fun _ _ h => h

theorem Under.trans {B : Table P} {p : P} {a b c : Int} (h : Under B p a b) (i : Under B p b c) :
    Under B p a c := fun q y k => i q y (h q y k)

/-- Parts that block less than in a legal arrangement are in a legal arrangement. -/
theorem Legal.under {B : Table P} (fair : Fair B) {c d : P → Int} (ok : Legal B c)
    (u : ∀ p, Under B p (d p) (c p)) : Legal B d := fun p q pq h =>
  ok p q pq (fair.sym (u q p _ (fair.sym (u p q _ h))))

/-! ### Walks from cell to cell -/

/-- A walk through legal arrangements of cells. In every step one part that is allowed to move
passes into a neighboring cell. All others stand still. -/
inductive Steps (B : Table P) (M : P → Prop) (c : P → Int) : (P → Int) → Prop
  | stay : Legal B c → Steps B M c c
  | step {d e p} : Steps B M c d → M p → (∀ q, q ≠ p → e q = d q) →
      (e p = d p + 1 ∨ e p = d p - 1) → Legal B e → Steps B M c e

theorem Steps.legal {B : Table P} {M : P → Prop} {c d : P → Int} : Steps B M c d → Legal B d
  | .stay ok => ok
  | .step _ _ _ _ ok => ok

theorem Steps.trans {B : Table P} {M : P → Prop} {c d e : P → Int} (h : Steps B M c d)
    (i : Steps B M d e) : Steps B M c e := by
  induction i with
  | stay _ => exact h
  | step _ m off go ok ih => exact .step ih m off go ok

theorem Steps.still {B : Table P} {M : P → Prop} {c d : P → Int} (h : Steps B M c d) {p : P}
    (np : ¬ M p) : d p = c p := by
  induction h with
  | stay _ => rfl
  | step _ m off _ _ ih => exact (off _ fun e => np (by rw [e]; exact m)).trans ih

open Classical in
/-- The arrangement `a` with the part `p` put at `x`. -/
noncomputable def put {V : Type} (a : P → V) (p : P) (x : V) : P → V :=
  fun q => if q = p then x else a q

theorem put_at {V : Type} (a : P → V) (p : P) (x : V) : put a p x p = x := if_pos rfl

theorem put_off {V : Type} (a : P → V) {p q : P} (x : V) (h : q ≠ p) : put a p x q = a q := if_neg h

theorem put_self {V : Type} (a : P → V) (p : P) : put a p (a p) = a := by
  funext q
  by_cases h : q = p
  · subst h
    exact put_at _ _ _
  · exact put_off _ _ h

theorem put_eq {V : Type} {a b : P → V} {p : P} (h : ∀ q, q ≠ p → b q = a q) : put a p (b p) = b := by
  funext q
  by_cases e : q = p
  · subst e
    exact put_at _ _ _
  · rw [put_off _ _ e, h q e]

theorem put_put {V : Type} (a : P → V) (p : P) (x y : V) : put (put a p x) p y = put a p y := by
  funext q
  by_cases e : q = p
  · subst e
    rw [put_at, put_at]
  · rw [put_off _ _ e, put_off _ _ e, put_off _ _ e]

open Classical in
/-- Parts go to neighboring cells one after the other, if none of them ever blocks more than it does
in one legal arrangement `u`. -/
theorem one_by_one {B : Table P} (fair : Fair B) {M : P → Prop} {c d u : P → Int} (ok : Legal B u)
    (cu : ∀ p, Under B p (c p) (u p)) (du : ∀ p, Under B p (d p) (u p))
    (near : ∀ p, d p ≤ c p + 1 ∧ c p ≤ d p + 1) (still : ∀ p, ¬ M p → d p = c p)
    {parts : List P} (all : ∀ p, p ∈ parts) : Steps B M c d := by
  let x : List P → P → Int := fun l p => if p ∈ l then d p else c p
  have legal : ∀ l, Legal B (x l) := fun l => ok.under fair fun p => by
    show Under B p (if p ∈ l then d p else c p) (u p)
    by_cases h : p ∈ l
    · rw [if_pos h]
      exact du p
    · rw [if_neg h]
      exact cu p
  have go : ∀ l, Steps B M c (x l) := by
    intro l
    induction l with
    | nil =>
      have e : x [] = c := by
        funext p
        exact if_neg (List.not_mem_nil p)
      have := legal []
      rw [e] at this ⊢
      exact .stay this
    | cons p l ih =>
      have off : ∀ q, q ≠ p → x (p :: l) q = x l q := fun q qp => by
        show (if q ∈ p :: l then d q else c q) = if q ∈ l then d q else c q
        by_cases h : q ∈ l
        · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
        · rw [if_neg h, if_neg fun i => (List.mem_cons.1 i).elim qp h]
      have at_ : x (p :: l) p = d p := if_pos (List.mem_cons_self _ _)
      have old : x l p = d p ∨ x l p = c p := by
        show (if p ∈ l then d p else c p) = d p ∨ (if p ∈ l then d p else c p) = c p
        by_cases h : p ∈ l
        · exact Or.inl (if_pos h)
        · exact Or.inr (if_neg h)
      by_cases e : x (p :: l) p = x l p
      · have : x (p :: l) = x l := by
          funext q
          by_cases qp : q = p
          · rw [qp, e]
          · exact off q qp
        rw [this]
        exact ih
      · refine .step ih (Classical.byContradiction fun np => e ?_) off ?_ (legal _)
        · rw [at_]
          rcases old with o | o
          · exact o.symm
          · rw [o, still p np]
        · rw [at_] at e ⊢
          have := near p
          rcases old with o | o <;> omega
  have e : x parts = d := by
    funext p
    exact if_pos (all p)
  exact e ▸ go parts

open Classical in
/-- **One part at a time.** If all parts change at once, each at most to a neighboring cell, the
change can be made one part after the other. First go the parts that then block less, and after them
the parts that then block more. -/
theorem split {B : Table P} (fair : Fair B) {M : P → Prop} {c d : P → Int} (okc : Legal B c)
    (okd : Legal B d) (near : ∀ p, d p ≤ c p + 1 ∧ c p ≤ d p + 1)
    (still : ∀ p, ¬ M p → d p = c p) {parts : List P} (all : ∀ p, p ∈ parts) : Steps B M c d := by
  have comp : ∀ p, Under B p (d p) (c p) ∨ Under B p (c p) (d p) := by
    intro p
    have := near p
    rcases (by omega : d p = c p ∨ d p = c p + 1 ∨ c p = d p + 1) with e | e | e
    · rw [e]
      exact Or.inl .refl
    · rw [e]
      exact (fair.compare p (c p)).symm
    · rw [e]
      exact fair.compare p (d p)
  let m : P → Int := fun p => if Under B p (d p) (c p) then d p else c p
  have mid : ∀ p, (m p = d p ∧ Under B p (d p) (c p)) ∨ (m p = c p ∧ Under B p (c p) (d p)) := by
    intro p
    by_cases h : Under B p (d p) (c p)
    · exact Or.inl ⟨if_pos h, h⟩
    · exact Or.inr ⟨if_neg h, (comp p).resolve_left h⟩
  refine (one_by_one (d := m) fair okc (fun p => .refl) (fun p => ?_) (fun p => ?_) (fun p np => ?_)
    all).trans (one_by_one fair okd (fun p => ?_) (fun p => .refl) (fun p => ?_) (fun p np => ?_) all)
  · rcases mid p with ⟨e, h⟩ | ⟨e, _⟩
    · rw [e]
      exact h
    · rw [e]
      exact .refl
  · have := near p
    rcases mid p with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  · have := still p np
    rcases mid p with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  · rcases mid p with ⟨e, _⟩ | ⟨e, h⟩
    · rw [e]
      exact .refl
    · rw [e]
      exact h
  · have := near p
    rcases mid p with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  · have := still p np
    rcases mid p with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

/-! ### Continuous turning -/

/-- The cells of all parts. -/
noncomputable def cells [Continuum T] (m : P → Rim T) (a : P → T) : P → Int :=
  fun p => (m p).cell (a p)

/-- A continuous motion from `a` to `b`. It gives every part a place at every time. All parts in `M`
can turn at once, at any speeds and in both directions. The parts outside `M` stand still. Every
arrangement on the way is legal. -/
def Turning [Continuum T] (m : P → Rim T) (B : Table P) (M : P → Prop) (a b : P → T) : Prop :=
  ∃ path : T → P → T, (∀ p, Continuous fun t => path t p) ∧ (∀ t, Legal B (cells m (path t))) ∧
    (∀ p, ¬ M p → ∀ t, path t p = a p) ∧ ∃ s e, path s = a ∧ path e = b

theorem Turning.steps [Continuum T] {m : P → Rim T} {B : Table P} (fair : Fair B) {M : P → Prop}
    {a b : P → T} {parts : List P} (all : ∀ p, p ∈ parts) (h : Turning m B M a b) :
    Steps B M (cells m a) (cells m b) := by
  obtain ⟨path, cont, ok, still, s, e, rfl, rfl⟩ := h
  have hold : ∀ p, ¬ M p → ∀ t w, cells m (path t) p = cells m (path w) p := fun p np t w => by
    show (m p).cell _ = (m p).cell _
    rw [still p np t, still p np w]
  refine never_changes (C := fun t => Steps B M (cells m (path s)) (cells m (path t)))
    (fun t => ?_) (.stay (ok s))
  refine (Around.all (fun p => (m p).around (cont p) t) parts).mono fun w c => ?_
  have c : ∀ p, _ := fun p => c p (all p)
  exact ⟨fun h => h.trans (split fair (ok w) (ok t) (fun p => (c p).symm)
      (fun p np => hold p np _ _) all),
    fun h => h.trans (split fair (ok t) (ok w) c (fun p np => hold p np _ _) all)⟩

/-- `x` lies between `a` and `b`, in one order or the other. The ends count. -/
def Mid [Line T] (a b x : T) : Prop := (le a x ∧ le x b) ∨ (le b x ∧ le x a)

theorem far [Continuum T] (x : T) : ∃ n : Nat, le (mark (-n : Int)) x ∧ le x (mark n) := by
  have a : le (mark (whole x)) x := floor_le x
  have b : le x (mark (whole x + 1)) := (total _ _).resolve_right fun c => by
    have := whole_mono c
    rw [whole_mark] at this
    omega
  exact ⟨(whole x).natAbs + 1, le_trans (mark_le (by omega)) a, le_trans b (mark_le (by omega))⟩

open Classical in
/-- A hand that rests at `x`, goes to `y` and rests there. -/
theorem go [Continuum T] (x y : T) : ∃ (n : Nat) (θ : T → T), Continuous θ ∧
    (∀ t, Mid x y (θ t)) ∧ (∀ t, le t zero → θ t = x) ∧ ∀ t, le (mark n) t → θ t = y := by
  have up : ∀ x y : T, le x y → ∃ (n : Nat) (θ : T → T), Continuous θ ∧
      (∀ t, le x (θ t) ∧ le (θ t) y) ∧ (∀ t, le t zero → θ t = x) ∧
      ∀ t, le (mark n) t → θ t = y := by
    intro x y xy
    obtain ⟨i, hi, _⟩ := far x
    obtain ⟨j, _, hj⟩ := far y
    let f : T → T := fun t => if le t x then x else if le t y then t else y
    have cf : Continuous f := paste (continuous_const _)
      (paste continuous_id (continuous_const _) rfl) (if_pos xy).symm
    have fm : ∀ t, le x (f t) ∧ le (f t) y := fun t => by
      show le x (if le t x then x else if le t y then t else y) ∧
        le (if le t x then x else if le t y then t else y) y
      by_cases a : le t x
      · rw [if_pos a]
        exact ⟨le_self _, xy⟩
      · rw [if_neg a]
        by_cases b : le t y
        · rw [if_pos b]
          exact ⟨le_of_lt a, b⟩
        · rw [if_neg b]
          exact ⟨xy, le_self _⟩
    refine ⟨i + j, fun t => f (shift t (-i)), cf.comp (continuous_shift _), fun t => fm _,
      fun t h => if_pos (le_trans ?_ hi), fun t h => ?_⟩
    · have := shift_mono (-i : Int) h
      exact this
    · have h : le (mark j) (shift t (-i)) := by
        have := shift_mono (-i : Int) h
        rwa [shift_mark, show ((i + j : Nat) : Int) + -i = j by omega] at this
      have h := le_trans hj h
      show (if le (shift t (-i)) x then x else if le (shift t (-i)) y then shift t (-i) else y) = y
      by_cases a : le (shift t (-i)) x
      · rw [if_pos a]
        exact antisymm xy (le_trans h a)
      · rw [if_neg a]
        by_cases b : le (shift t (-i)) y
        · rw [if_pos b]
          exact antisymm b h
        · rw [if_neg b]
  rcases total x y with h | h
  · obtain ⟨n, θ, c, mid, low, high⟩ := up x y h
    exact ⟨n, θ, c, fun t => Or.inl (mid t), low, high⟩
  · obtain ⟨n, θ, c, mid, low, high⟩ := up y x h
    refine ⟨n, fun t => θ (shift (Continuum.neg t) n),
      c.comp ((continuous_shift _).comp continuous_neg), fun t => Or.inr (mid _),
      fun t h => high _ ?_, fun t h => low _ ?_⟩
    · have := shift_mono n (Continuum.neg_le h)
      rwa [Continuum.neg_zero] at this
    · have := shift_mono n (Continuum.neg_le h)
      rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this

/-- A continuous motion that rests at `a` up to the time zero and at `b` from the time `n` on. -/
def Drive [Continuum T] (m : P → Rim T) (B : Table P) (M : P → Prop) (a : P → T) (n : Nat)
    (b : P → T) : Prop :=
  ∃ path : T → P → T, (∀ p, Continuous fun t => path t p) ∧ (∀ t, Legal B (cells m (path t))) ∧
    (∀ p, ¬ M p → ∀ t, path t p = a p) ∧ (∀ t, le t zero → path t = a) ∧
    ∀ t, le (mark n) t → path t = b

theorem Drive.turning [Continuum T] {m : P → Rim T} {B : Table P} {M : P → Prop} {a b : P → T}
    {n : Nat} (h : Drive m B M a n b) : Turning m B M a b :=
  let ⟨path, cont, ok, still, low, high⟩ := h
  ⟨path, cont, ok, still, zero, mark n, low _ (le_self _), high _ (le_self _)⟩

open Classical in
theorem Drive.trans [Continuum T] {m : P → Rim T} {B : Table P} {M : P → Prop} {a b c : P → T}
    {i j : Nat} (u : Drive m B M a i b) (v : Drive m B M b j c) : Drive m B M a (i + j) c := by
  obtain ⟨f, cf, okf, sf, lf, rf⟩ := u
  obtain ⟨g, cg, okg, sg, lg, rg⟩ := v
  have fb : f (mark i) = b := rf _ (le_self _)
  have gb : g zero = b := lg _ (le_self _)
  have back : shift (mark i : T) (-i) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  have past : ∀ t : T, le (mark (i + j : Nat)) t → le (mark j) (shift t (-i)) := fun t h => by
    have := shift_mono (-i) h
    rwa [shift_mark, (by omega : ((i + j : Nat) : Int) + -(i : Int) = j)] at this
  let path : T → P → T := fun t p => if le t (mark i) then f t p else g (shift t (-i)) p
  have early : ∀ t, le t (mark i) → path t = f t := fun t h => by
    funext p
    exact if_pos h
  have late : ∀ t, ¬ le t (mark i) → path t = g (shift t (-i)) := fun t h => by
    funext p
    exact if_neg h
  refine ⟨path, fun p => paste (cf p) ((cg p).comp (continuous_shift _)) ?_, fun t => ?_,
    fun p np t => ?_, fun t h => ?_, fun t h => ?_⟩
  · show f (mark i) p = g (shift (mark i) (-i)) p
    rw [back, fb, gb]
  · by_cases h : le t (mark i)
    · rw [early t h]
      exact okf t
    · rw [late t h]
      exact okg _
  · by_cases h : le t (mark i)
    · rw [early t h]
      exact sf p np t
    · rw [late t h, sg p np, ← fb]
      exact sf p np _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · by_cases k : le t (mark i)
    · rw [early t k, rf t (le_trans (mark_le (by omega)) h), ← gb]
      refine rg _ (le_trans (past t h) ?_)
      rw [← back]
      exact shift_mono _ k
    · rw [late t k]
      exact rg _ (past t h)

theorem cells_put [Continuum T] (m : P → Rim T) (a : P → T) (p : P) (x : T) :
    cells m (put a p x) = put (cells m a) p ((m p).cell x) := by
  funext q
  by_cases h : q = p
  · subst h
    show (m q).cell (put a q x q) = _
    rw [put_at, put_at]
  · show (m q).cell (put a p x q) = _
    rw [put_off _ _ h, put_off _ _ h]
    rfl

/-- One part turns from its place to the place `x`. All others stand still. -/
theorem drive_one [Continuum T] {m : P → Rim T} {B : Table P} {M : P → Prop} {a : P → T} {p : P}
    (mp : M p) {x : T} (ok : ∀ y, Mid (a p) x y → Legal B (put (cells m a) p ((m p).cell y))) :
    ∃ n, Drive m B M a n (put a p x) := by
  obtain ⟨n, θ, cont, mid, low, high⟩ := go (a p) x
  refine ⟨n, fun t => put a p (θ t), fun q => ?_, fun t => ?_, fun q nq t => ?_, fun t h => ?_,
    fun t h => ?_⟩
  · by_cases h : q = p
    · subst h
      simpa only [put_at] using cont
    · simpa only [put_off _ _ h] using continuous_const _
  · rw [cells_put]
    exact ok _ (mid t)
  · exact put_off _ _ fun e => nq (e ▸ mp)
  · show put a p (θ t) = a
    rw [low t h, put_self]
  · show put a p (θ t) = put a p x
    rw [high t h]

open Classical in
/-- Two arrangements in the same cells are joined, one part after the other. -/
theorem drive_same [Continuum T] {m : P → Rim T} {B : Table P} {M : P → Prop} {a b : P → T}
    (ok : Legal B (cells m a)) (same : cells m b = cells m a) (still : ∀ p, ¬ M p → b p = a p)
    {parts : List P} (all : ∀ p, p ∈ parts) : ∃ n, Drive m B M a n b := by
  let x : List P → P → T := fun l p => if p ∈ l then b p else a p
  have cx : ∀ l, cells m (x l) = cells m a := fun l => by
    funext p
    show (m p).cell (if p ∈ l then b p else a p) = _
    by_cases h : p ∈ l
    · rw [if_pos h]
      exact congrFun same p
    · rw [if_neg h]
      rfl
  have step : ∀ l, ∃ n, Drive m B M a n (x l) := by
    intro l
    induction l with
    | nil =>
      have e : x [] = a := by
        funext p
        exact if_neg (List.not_mem_nil p)
      rw [e]
      exact ⟨0, fun _ => a, fun p => continuous_const _, fun _ => ok, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl⟩
    | cons p l ih =>
      obtain ⟨n, d⟩ := ih
      have e : x (p :: l) = put (x l) p (b p) := by
        funext q
        by_cases qp : q = p
        · subst qp
          rw [put_at]
          exact if_pos (List.mem_cons_self _ _)
        · rw [put_off _ _ qp]
          show (if q ∈ p :: l then b q else a q) = if q ∈ l then b q else a q
          by_cases h : q ∈ l
          · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
          · rw [if_neg h, if_neg fun i => (List.mem_cons.1 i).elim qp h]
      by_cases mp : M p
      · obtain ⟨k, d'⟩ := drive_one (m := m) (B := B) (M := M) (a := x l) (x := b p) mp fun y hy => by
          have e₁ : (m p).cell (x l p) = (m p).cell (a p) := congrFun (cx l) p
          have e₂ : (m p).cell (b p) = (m p).cell (a p) := congrFun same p
          have : (m p).cell y = cells m (x l) p := by
            show _ = (m p).cell (x l p)
            rcases hy with ⟨u, v⟩ | ⟨u, v⟩ <;>
              · have u := (m p).cell_mono u
                have v := (m p).cell_mono v
                omega
          rw [this, put_self, cx]
          exact ok
        rw [e]
        exact ⟨_, d.trans d'⟩
      · refine ⟨n, ?_⟩
        rw [e]
        have : b p = x l p := by
          show b p = if p ∈ l then b p else a p
          by_cases h : p ∈ l
          · rw [if_pos h]
          · rw [if_neg h, still p mp]
        rw [this, put_self]
        exact d
  have e : x parts = b := by
    funext p
    exact if_pos (all p)
  exact e ▸ step parts

theorem Steps.drive [Continuum T] {m : P → Rim T} {B : Table P} {M : P → Prop} {a : P → T}
    {d : P → Int} {parts : List P} (all : ∀ p, p ∈ parts) (h : Steps B M (cells m a) d) :
    ∀ b, cells m b = d → (∀ p, ¬ M p → b p = a p) → ∃ n, Drive m B M a n b := by
  induction h with
  | stay ok => exact fun b e still => drive_same ok e still all
  | @step d e p w mp off go ok ih =>
    intro b eb still
    obtain ⟨y, hy⟩ := Rim.In.some (m p) (d p)
    have hy := hy.cell
    have cy : cells m (put b p y) = d := by
      rw [cells_put, hy, eb]
      exact put_eq fun q qp => (off q qp).symm
    obtain ⟨n, u⟩ := ih (put b p y) cy fun q nq => by
      rw [put_off _ _ fun e : q = p => nq (e ▸ mp)]
      exact still q nq
    obtain ⟨k, v⟩ := drive_one (m := m) (B := B) (M := M) (a := put b p y) (x := b p) mp fun z hz => by
      rw [cy]
      rw [put_at] at hz
      have bp : (m p).cell (b p) = e p := congrFun eb p
      have : (m p).cell z = d p ∨ (m p).cell z = e p := by
        rcases hz with ⟨u, v⟩ | ⟨u, v⟩ <;>
          · have u := (m p).cell_mono u
            have v := (m p).cell_mono v
            omega
      rcases this with r | r
      · rw [r, put_self]
        exact w.legal
      · rw [r, put_eq off]
        exact ok
    rw [put_put, put_self] at v
    exact ⟨_, u.trans v⟩

/-- **Turning is a walk from cell to cell, one dial at a time.** A continuous motion, with many
dials turning at once, joins two arrangements exactly when a walk joins their cells in which one dial
at a time enters a neighboring cell. -/
theorem turning_iff_steps [Continuum T] {parts : List P} (all : ∀ p, p ∈ parts) (m : P → Rim T)
    {B : Table P} (fair : Fair B) {M : P → Prop} {a b : P → T} :
    Turning m B M a b ↔ Steps B M (cells m a) (cells m b) ∧ ∀ p, ¬ M p → b p = a p := by
  constructor
  · intro h
    refine ⟨h.steps fair all, fun p np => ?_⟩
    obtain ⟨path, _, _, still, _, e, _, rfl⟩ := h
    exact still p np e
  · rintro ⟨w, still⟩
    obtain ⟨n, d⟩ := w.drive all b rfl still
    exact d.turning

/-! ### Unions of arcs -/

/-- One place where two parts meet. The part `p` has material there while it is between its marks
`l` and `r`, and the part `q` while it is between its marks `l'` and `r'`. -/
structure Meeting (P : Type) where
  p : P
  q : P
  l : Int
  r : Int
  l' : Int
  r' : Int

/-- Touching is allowed. Two parts are in each other's way when at some meeting place both are
strictly between their marks. -/
def openArcs (F : Meeting P → Prop) : Table P := fun p q a b => ∃ f, F f ∧
  ((f.p = p ∧ f.q = q ∧ 2 * f.l < a ∧ a < 2 * f.r ∧ 2 * f.l' < b ∧ b < 2 * f.r') ∨
    (f.p = q ∧ f.q = p ∧ 2 * f.l < b ∧ b < 2 * f.r ∧ 2 * f.l' < a ∧ a < 2 * f.r'))

/-- Touching is blocked. Two parts are in each other's way when at some meeting place both are
between their marks or at one of them. -/
def closedArcs (F : Meeting P → Prop) : Table P := fun p q a b => ∃ f, F f ∧
  ((f.p = p ∧ f.q = q ∧ 2 * f.l ≤ a ∧ a ≤ 2 * f.r ∧ 2 * f.l' ≤ b ∧ b ≤ 2 * f.r') ∨
    (f.p = q ∧ f.q = p ∧ 2 * f.l ≤ b ∧ b ≤ 2 * f.r ∧ 2 * f.l' ≤ a ∧ a ≤ 2 * f.r'))

/-- What `openArcs` says about real places. -/
theorem legal_open [Continuum T] {m : P → Rim T} {F : Meeting P → Prop} {a : P → T} :
    Legal (openArcs F) (cells m a) ↔ ∀ f, F f → f.p ≠ f.q →
      ¬ ((lt ((m f.p).edge f.l) (a f.p) ∧ lt (a f.p) ((m f.p).edge f.r)) ∧
        lt ((m f.q).edge f.l') (a f.q) ∧ lt (a f.q) ((m f.q).edge f.r')) := by
  constructor
  · rintro ok f hf ne ⟨⟨a₁, a₂⟩, a₃, a₄⟩
    exact ok _ _ ne ⟨f, hf, Or.inl ⟨rfl, rfl, (m _).beyond.1 a₁, (m _).short.1 a₂,
      (m _).beyond.1 a₃, (m _).short.1 a₄⟩⟩
  · rintro ok p q ne ⟨f, hf, ⟨rfl, rfl, a₁, a₂, a₃, a₄⟩ | ⟨rfl, rfl, a₁, a₂, a₃, a₄⟩⟩
    · exact ok f hf ne ⟨⟨(m _).beyond.2 a₁, (m _).short.2 a₂⟩, (m _).beyond.2 a₃, (m _).short.2 a₄⟩
    · exact ok f hf ne.symm
        ⟨⟨(m _).beyond.2 a₁, (m _).short.2 a₂⟩, (m _).beyond.2 a₃, (m _).short.2 a₄⟩

theorem Rim.from_ [Continuum T] (m : Rim T) {k : Int} {t : T} :
    le (m.edge k) t ↔ 2 * k ≤ m.cell t :=
  ⟨fun h => Int.not_lt.1 fun c => m.short.2 c h,
    fun h => Classical.byContradiction fun c => Int.not_lt.2 h (m.short.1 c)⟩

theorem Rim.upto [Continuum T] (m : Rim T) {k : Int} {t : T} :
    le t (m.edge k) ↔ m.cell t ≤ 2 * k :=
  ⟨fun h => Int.not_lt.1 fun c => m.beyond.2 c h,
    fun h => Classical.byContradiction fun c => Int.not_lt.2 h (m.beyond.1 c)⟩

/-- What `closedArcs` says about real places. -/
theorem legal_closed [Continuum T] {m : P → Rim T} {F : Meeting P → Prop} {a : P → T} :
    Legal (closedArcs F) (cells m a) ↔ ∀ f, F f → f.p ≠ f.q →
      ¬ ((le ((m f.p).edge f.l) (a f.p) ∧ le (a f.p) ((m f.p).edge f.r)) ∧
        le ((m f.q).edge f.l') (a f.q) ∧ le (a f.q) ((m f.q).edge f.r')) := by
  constructor
  · rintro ok f hf ne ⟨⟨a₁, a₂⟩, a₃, a₄⟩
    exact ok _ _ ne ⟨f, hf, Or.inl ⟨rfl, rfl, (m _).from_.1 a₁, (m _).upto.1 a₂,
      (m _).from_.1 a₃, (m _).upto.1 a₄⟩⟩
  · rintro ok p q ne ⟨f, hf, ⟨rfl, rfl, a₁, a₂, a₃, a₄⟩ | ⟨rfl, rfl, a₁, a₂, a₃, a₄⟩⟩
    · exact ok f hf ne ⟨⟨(m _).from_.2 a₁, (m _).upto.2 a₂⟩, (m _).from_.2 a₃, (m _).upto.2 a₄⟩
    · exact ok f hf ne.symm
        ⟨⟨(m _).from_.2 a₁, (m _).upto.2 a₂⟩, (m _).from_.2 a₃, (m _).upto.2 a₄⟩

/-- Unions of arcs without their ends can be compared: at a mark a part blocks at most what it
blocks beside the mark. -/
theorem open_fair (F : Meeting P → Prop) : Fair (openArcs F) where
  sym := fun ⟨f, hf, h⟩ => ⟨f, hf, h.symm⟩
  compare := fun p a => by
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with e | e
    · refine Or.inl fun q y ⟨f, hf, h⟩ => ⟨f, hf, ?_⟩
      rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, j, by omega⟩
      · exact Or.inr ⟨i, j, by omega⟩
    · refine Or.inr fun q y ⟨f, hf, h⟩ => ⟨f, hf, ?_⟩
      rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, j, by omega⟩
      · exact Or.inr ⟨i, j, by omega⟩

/-- Unions of arcs with their ends can be compared: at a mark a part blocks at least what it blocks
beside the mark. -/
theorem closed_fair (F : Meeting P → Prop) : Fair (closedArcs F) where
  sym := fun ⟨f, hf, h⟩ => ⟨f, hf, h.symm⟩
  compare := fun p a => by
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with e | e
    · refine Or.inr fun q y ⟨f, hf, h⟩ => ⟨f, hf, ?_⟩
      rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, j, by omega⟩
      · exact Or.inr ⟨i, j, by omega⟩
    · refine Or.inl fun q y ⟨f, hf, h⟩ => ⟨f, hf, ?_⟩
      rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, j, by omega⟩
      · exact Or.inr ⟨i, j, by omega⟩

/-! ### The test -/

/-- `x` is one of the cells from `a` to `b`, in one direction or the other. The ends count. -/
def Way (a b x : Int) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

/-- **The test.** From every cell of every dial one can turn in one direction to a click and meet
only cells that block no more than the cell at the start. -/
def Test (B : Table P) (click : P → Int → Prop) : Prop :=
  ∀ p a, ∃ w, click p w ∧ ∀ x, Way a w x → Under B p x a

/-- A kit is a table for kinds of dials. A machine has parts of these kinds, each kind as often as
you like. For every two parts we choose whether they meet or stand too far apart to meet. If they
meet, then as the table says for their kinds. -/
def machine (B : Table K) (kind : P → K) (meet : P → P → Prop) : Table P :=
  fun p q a b => meet p q ∧ B (kind p) (kind q) a b

theorem Under.machine {B : Table K} {kind : P → K} {meet : P → P → Prop} {p : P} {a b : Int}
    (h : Under B (kind p) a b) : Under (machine B kind meet) p a b :=
  fun q y ⟨m, i⟩ => ⟨m, h (kind q) y i⟩

theorem Fair.machine {B : Table K} (fair : Fair B) {kind : P → K} {meet : P → P → Prop}
    (sym : ∀ {p q}, meet p q → meet q p) : Fair (machine B kind meet) where
  sym := fun ⟨m, i⟩ => ⟨sym m, fair.sym i⟩
  compare := fun p a => (fair.compare (kind p) a).imp Under.machine Under.machine

/-- One part turns through several cells. -/
theorem sweep {B : Table P} {M : P → Prop} {c : P → Int} {p : P} (mp : M p) {w : Int}
    (ok : ∀ x, Way (c p) w x → Legal B (put c p x)) : Steps B M c (put c p w) := by
  have start : Steps B M c c := by
    have := ok (c p) (by unfold Way; omega)
    rw [put_self] at this
    exact .stay this
  have run : ∀ (e : Int), (e = 1 ∨ e = -1) → ∀ n : Nat,
      (∀ i : Nat, i ≤ n → Legal B (put c p (c p + e * i))) → Steps B M c (put c p (c p + e * n)) := by
    intro e unit n
    induction n with
    | zero =>
      intro _
      simpa [put_self] using start
    | succ n ih =>
      intro ok
      refine .step (ih fun i hi => ok i (by omega)) mp (fun q qp => ?_) ?_ (ok _ (Nat.le_refl _))
      · rw [put_off _ _ qp, put_off _ _ qp]
      · rw [put_at, put_at]
        rcases unit with rfl | rfl <;> omega
  rcases (by omega : c p ≤ w ∨ w ≤ c p) with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w - c p)
    have e : w = c p + 1 * n := by omega
    rw [e]
    exact run 1 (Or.inl rfl) n fun i hi => ok _ (by unfold Way; omega)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c p - w)
    have e : w = c p + -1 * n := by omega
    rw [e]
    exact run (-1) (Or.inr rfl) n fun i hi => ok _ (by unfold Way; omega)

/-- In the other direction: a walk of one part meets all cells on the way. -/
theorem Steps.meets {B : Table P} {p : P} {c d : P → Int} (h : Steps B (· = p) c d) :
    ∀ x, Way (c p) (d p) x → Legal B (put c p x) := by
  induction h with
  | stay ok =>
    intro x hx
    have : x = c p := by unfold Way at hx; omega
    rw [this, put_self]
    exact ok
  | @step d e q w mq off go ok ih =>
    intro x hx
    have mq : q = p := mq
    subst mq
    by_cases h : Way (c q) (d q) x
    · exact ih x h
    · have : x = e q := by unfold Way at hx h; omega
      rw [this, put_eq fun r hr => (off r hr).trans (w.still hr)]
      exact ok

/-- A part passes the test, so it can always be turned to a click by itself. -/
theorem to_click {B : Table P} (fair : Fair B) {click : P → Int → Prop} (test : Test B click)
    {c : P → Int} (ok : Legal B c) (p : P) :
    ∃ w, click p w ∧ ∀ x, Way (c p) w x → Legal B (put c p x) := by
  obtain ⟨w, hw, u⟩ := test p (c p)
  refine ⟨w, hw, fun x hx => ok.under fair fun q => ?_⟩
  by_cases h : q = p
  · subst h
    rw [put_at]
    exact u x hx
  · rw [put_off _ _ h]
    exact .refl

/-- If the test fails in one cell of one dial, then a machine of at most three dials has a legal
arrangement in which this dial cannot be turned to a click while the others stand still. -/
theorem stuck_three {B : Table K} (fair : Fair B) {click : K → Int → Prop} {k : K} {a : Int}
    (fail : ¬ ∃ w, click k w ∧ ∀ x, Way a w x → Under B k x a) :
    ∃ (kind : Fin 3 → K) (meet : Fin 3 → Fin 3 → Prop) (c : Fin 3 → Int),
      (∀ {p q}, meet p q → meet q p) ∧ kind 0 = k ∧ c 0 = a ∧ Legal (machine B kind meet) c ∧
      ∀ w, click k w → ¬ ∀ x, Way a w x → Legal (machine B kind meet) (put c 0 x) := by
  have side : ∀ e : Int, e = 1 ∨ e = -1 → ∃ (g : Prop) (j : K) (y : Int), (g → ¬ B k j a y) ∧
      ∀ n : Nat, click k (a + e * n) → g ∧ ∃ i : Nat, i ≤ n ∧ B k j (a + e * i) y := by
    intro e unit
    by_cases some : ∃ n : Nat, ¬ Under B k (a + e * n) a
    · obtain ⟨n, bad, least⟩ : ∃ n : Nat, ¬ Under B k (a + e * n) a ∧
          ∀ i : Nat, i < n → Under B k (a + e * i) a := by
        obtain ⟨n, hn⟩ := some
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases h : ∃ i : Nat, i < n ∧ ¬ Under B k (a + e * i) a
          · obtain ⟨i, hi, bi⟩ := h
            exact ih i hi bi
          · exact ⟨n, hn, fun i hi => Classical.byContradiction fun b => h ⟨i, hi, b⟩⟩
      obtain ⟨j, y, h₁, h₂⟩ : ∃ j y, B k j (a + e * n) y ∧ ¬ B k j a y :=
        Classical.byContradiction fun no => bad fun j y h =>
          Classical.byContradiction fun h' => no ⟨j, y, h, h'⟩
      refine ⟨True, j, y, fun _ => h₂, fun i hi => ⟨trivial, n, ?_, h₁⟩⟩
      refine Classical.byContradiction fun small => fail ⟨_, hi, fun x hx => ?_⟩
      obtain ⟨s, hs, rfl⟩ : ∃ s : Nat, s ≤ i ∧ x = a + e * s := by
        unfold Way at hx
        rcases unit with rfl | rfl
        · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - a)
          exact ⟨s, by omega, by omega⟩
        · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - x)
          exact ⟨s, by omega, by omega⟩
      exact least s (by omega)
    · refine ⟨False, k, 0, False.elim, fun n hn => (fail ⟨_, hn, fun x hx => ?_⟩).elim⟩
      obtain ⟨s, rfl⟩ : ∃ s : Nat, x = a + e * s := by
        unfold Way at hx
        rcases unit with rfl | rfl
        · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - a)
          exact ⟨s, by omega⟩
        · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - x)
          exact ⟨s, by omega⟩
      exact Classical.byContradiction fun b => some ⟨s, b⟩
  obtain ⟨g, j, y, free, hit⟩ := side 1 (Or.inl rfl)
  obtain ⟨g', j', y', free', hit'⟩ := side (-1) (Or.inr rfl)
  let kind : Fin 3 → K := fun p => if p = 0 then k else if p = 1 then j else j'
  let c : Fin 3 → Int := fun p => if p = 0 then a else if p = 1 then y else y'
  let meet : Fin 3 → Fin 3 → Prop := fun p q =>
    (g ∧ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) ∨ (g' ∧ ((p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0)))
  refine ⟨kind, meet, c, fun h => ?_, rfl, rfl, fun p q _ h => ?_, fun w hw ok => ?_⟩
  · rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
    · exact Or.inl ⟨hg, h.symm.imp And.symm And.symm⟩
    · exact Or.inr ⟨hg, h.symm.imp And.symm And.symm⟩
  · obtain ⟨⟨hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, b⟩ := h
    · exact free hg b
    · exact free hg (fair.sym b)
    · exact free' hg b
    · exact free' hg (fair.sym b)
  · rcases (by omega : a ≤ w ∨ w ≤ a) with h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w - a)
      obtain ⟨hg, i, hi, b⟩ := hit n (by rwa [show a + 1 * (n : Int) = w by omega])
      refine ok (a + 1 * i) (by unfold Way; omega) 0 1 (by decide) ⟨Or.inl ⟨hg, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rw [put_at, put_off _ _ (by decide)]
      exact b
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - w)
      obtain ⟨hg, i, hi, b⟩ := hit' n (by rwa [show a + -1 * (n : Int) = w by omega])
      refine ok (a + -1 * i) (by unfold Way; omega) 0 2 (by decide)
        ⟨Or.inr ⟨hg, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rw [put_at, put_off _ _ (by decide)]
      exact b

/-- **The test is exact.** A kit passes the test exactly when no dial can ever be stuck between two
clicks, in any machine made from the kit. That is, from every legal arrangement every dial can be
turned continuously to a click while all others stand still. -/
theorem test_exact [Continuum T] {B : Table K} (fair : Fair B) (m : K → Rim T)
    (click : K → Int → Prop) :
    Test B click ↔ ∀ (P : Type) (parts : List P), (∀ p, p ∈ parts) → ∀ (kind : P → K)
      (meet : P → P → Prop), (∀ {p q}, meet p q → meet q p) → ∀ a : P → T,
      Legal (machine B kind meet) (cells (fun p => m (kind p)) a) → ∀ p, ∃ b,
        Turning (fun p => m (kind p)) (machine B kind meet) (· = p) a b ∧
          click (kind p) ((m (kind p)).cell (b p)) := by
  constructor
  · intro test P parts all kind meet sym a ok p
    have mt : Test (machine B kind meet) fun p => click (kind p) := fun p a =>
      let ⟨w, hw, u⟩ := test (kind p) a
      ⟨w, hw, fun x hx => (u x hx).machine⟩
    obtain ⟨w, hw, u⟩ := to_click (fair.machine sym) mt ok p
    obtain ⟨y, hy⟩ := Rim.In.some (m (kind p)) w
    refine ⟨put a p y, (turning_iff_steps all _ (fair.machine sym)).2 ⟨?_, fun q h => put_off _ _ h⟩, ?_⟩
    · rw [cells_put, hy.cell]
      exact sweep (M := (· = p)) rfl u
    · rw [put_at, hy.cell]
      exact hw
  · intro free k a
    refine Classical.byContradiction fun fail => ?_
    obtain ⟨kind, meet, c, sym, hk, hc, ok, stuck⟩ := stuck_three fair fail
    have pick : ∀ p, ∃ t, (m (kind p)).In (c p) t := fun p => Rim.In.some _ _
    have cc : cells (fun p => m (kind p)) (fun p => Classical.choose (pick p)) = c := by
      funext p
      exact (Classical.choose_spec (pick p)).cell
    have all : ∀ p : Fin 3, p ∈ [(0 : Fin 3), 1, 2] := by decide
    obtain ⟨b, turn, hb⟩ := free (Fin 3) _ all kind meet sym _ (by rw [cc]; exact ok) 0
    have w := (turning_iff_steps all _ (fair.machine sym)).1 turn
    rw [cc] at w
    have r := w.1.meets
    rw [hc] at r
    rw [hk] at hb
    refine stuck _ hb ?_
    have e : cells (fun p => m (kind p)) b 0 = (m k).cell (b 0) := by
      show (m (kind 0)).cell (b 0) = _
      rw [hk]
    rw [e] at r
    exact r

/-! ### Clicks that pass the test capture every motion -/

/-- A walk from click to click. In every step one dial turns to the next click. All others stand at
clicks, and every arrangement on the way is legal. -/
inductive Clicks (B : Table P) (click : P → Int → Prop) (c : P → Int) : (P → Int) → Prop
  | stay : Legal B c → Clicks B click c c
  | turn {d e p} : Clicks B click c d → (∀ q, q ≠ p → e q = d q) → click p (e p) → e p ≠ d p →
      (∀ x, Way (d p) (e p) x → Legal B (put d p x)) →
      (∀ x, Way (d p) (e p) x → click p x → x = d p ∨ x = e p) → Clicks B click c e

theorem Clicks.legal {B : Table P} {click : P → Int → Prop} {c d : P → Int} :
    Clicks B click c d → Legal B d
  | .stay ok => ok
  | @Clicks.turn _ _ _ _ d e p _ off _ _ ok _ => by
    have := ok (e p) (by unfold Way; omega)
    rwa [put_eq off] at this

theorem Clicks.steps {B : Table P} {click : P → Int → Prop} {c d : P → Int}
    (h : Clicks B click c d) : Steps B (fun _ => True) c d := by
  induction h with
  | stay ok => exact .stay ok
  | turn _ off _ _ ok _ ih =>
    have := sweep (M := fun _ => True) trivial ok
    rw [put_eq off] at this
    exact ih.trans this

/-- A turn past several clicks is a sequence of turns to the next click. -/
theorem jump {B : Table P} {click : P → Int → Prop} {c : P → Int} {p : P} :
    ∀ (n : Nat) {d : P → Int} {w : Int}, (w - d p).natAbs ≤ n → Clicks B click c d → click p w →
      (∀ x, Way (d p) w x → Legal B (put d p x)) → Clicks B click c (put d p w) := by
  intro n
  induction n with
  | zero =>
    intro d w hn h _ _
    rw [show w = d p by omega, put_self]
    exact h
  | succ n ih =>
    intro d w hn h hw ok
    by_cases e : w = d p
    · rw [e, put_self]
      exact h
    by_cases mid : ∃ x, Way (d p) w x ∧ click p x ∧ x ≠ d p ∧ x ≠ w
    · obtain ⟨x, hx, kx, xd, xw⟩ := mid
      have one := ih (w := x) (by unfold Way at hx; omega) h kx
        fun y hy => ok y (by unfold Way at hx hy ⊢; omega)
      have two := ih (w := w) (by rw [put_at]; unfold Way at hx; omega) one hw fun y hy => by
        rw [put_put]
        rw [put_at] at hy
        exact ok y (by unfold Way at hx hy ⊢; omega)
      rwa [put_put] at two
    · refine .turn (p := p) h (fun q qp => put_off _ _ qp) ?_ ?_ ?_ ?_
      · rwa [put_at]
      · rwa [put_at]
      · rwa [put_at]
      · rw [put_at]
        exact fun x hx kx => Classical.byContradiction fun no =>
          mid ⟨x, hx, kx, fun e => no (Or.inl e), fun e => no (Or.inr e)⟩

/-- Rounding a walk from cell to cell to the clicks. -/
theorem Steps.clicks {B : Table P} (fair : Fair B) {click : P → Int → Prop} {M : P → Prop}
    {r : P → Int → Int} (kr : ∀ p a, click p (r p a))
    (ur : ∀ p a x, Way a (r p a) x → Under B p x a) {c d : P → Int} (h : Steps B M c d) :
    Clicks B click (fun p => r p (c p)) (fun p => r p (d p)) := by
  have round : ∀ {c : P → Int}, Legal B c → Legal B fun p => r p (c p) := fun ok =>
    ok.under fair fun p => ur p _ _ (by unfold Way; omega)
  induction h with
  | stay ok => exact .stay (round ok)
  | @step d e p w _ off go ok ih =>
    -- `u` is the arrangement, before or after the step, in which the part `p` blocks more
    obtain ⟨u, oku, offu, ud, ue⟩ : ∃ u, Legal B u ∧ (∀ q, q ≠ p → u q = d q) ∧
        Under B p (d p) (u p) ∧ Under B p (e p) (u p) := by
      have : Under B p (d p) (e p) ∨ Under B p (e p) (d p) := by
        rcases go with g | g
        · rw [g]
          exact fair.compare p (d p)
        · have := fair.compare p (e p)
          rw [show e p + 1 = d p by omega] at this
          exact this.symm
      rcases this with h | h
      · exact ⟨e, ok, off, h, .refl⟩
      · exact ⟨d, w.legal, fun _ _ => rfl, .refl, h⟩
    have := jump (p := p) (w := r p (e p)) _ (Nat.le_refl _) ih (kr p _) fun x hx => by
      refine oku.under fair fun q => ?_
      by_cases h : q = p
      · subst h
        rw [put_at]
        have : Way (d q) (r q (d q)) x ∨ Way (e q) (r q (e q)) x := by
          unfold Way at hx ⊢
          omega
        rcases this with h | h
        · exact (ur _ _ _ h).trans ud
        · exact (ur _ _ _ h).trans ue
      · rw [put_off _ _ h, offu q h]
        exact ur q _ _ (by unfold Way; omega)
    rwa [put_eq (b := fun q => r q (e q)) fun q qp => congrArg (r q) (off q qp)] at this

/-- **Clicks that pass the test capture every motion.** Between two arrangements at clicks there is
a continuous motion exactly when single turns from click to click lead from one to the other. -/
theorem clicks_capture [Continuum T] {parts : List P} (all : ∀ p, p ∈ parts) (m : P → Rim T)
    {B : Table P} (fair : Fair B) {click : P → Int → Prop} (test : Test B click) {a b : P → T}
    (ka : ∀ p, click p ((m p).cell (a p))) (kb : ∀ p, click p ((m p).cell (b p))) :
    Turning m B (fun _ => True) a b ↔ Clicks B click (cells m a) (cells m b) := by
  constructor
  · intro h
    have pick : ∀ p a, ∃ w, click p w ∧ (∀ x, Way a w x → Under B p x a) ∧ (click p a → w = a) := by
      intro p a
      by_cases k : click p a
      · exact ⟨a, k, fun x hx => (show x = a by unfold Way at hx; omega) ▸ .refl, fun _ => rfl⟩
      · obtain ⟨w, hw, u⟩ := test p a
        exact ⟨w, hw, u, fun c => (k c).elim⟩
    have spec := fun p a => Classical.choose_spec (pick p a)
    have w := (h.steps fair all).clicks fair (click := click)
      (r := fun p a => Classical.choose (pick p a)) (fun p a => (spec p a).1) fun p a => (spec p a).2.1
    have ea : (fun p => Classical.choose (pick p (cells m a p))) = cells m a :=
      funext fun p => (spec p _).2.2 (ka p)
    have eb : (fun p => Classical.choose (pick p (cells m b p))) = cells m b :=
      funext fun p => (spec p _).2.2 (kb p)
    rwa [ea, eb] at w
  · exact fun h => (turning_iff_steps all m fair).2 ⟨h.steps, fun p np => (np trivial).elim⟩

/-- Under the same condition every legal arrangement can be turned to clicks, one dial after the
other. -/
theorem reach_clicks [Continuum T] {parts : List P} (all : ∀ p, p ∈ parts) (m : P → Rim T)
    {B : Table P} (fair : Fair B) {click : P → Int → Prop} (test : Test B click) {a : P → T}
    (ok : Legal B (cells m a)) :
    ∃ b, Turning m B (fun _ => True) a b ∧ ∀ p, click p ((m p).cell (b p)) := by
  have go : ∀ l : List P, ∃ d, Steps B (fun _ => True) (cells m a) d ∧ ∀ p, p ∈ l → click p (d p) := by
    intro l
    induction l with
    | nil => exact ⟨_, .stay ok, fun p h => (List.not_mem_nil p h).elim⟩
    | cons p l ih =>
      obtain ⟨d, w, k⟩ := ih
      obtain ⟨x, kx, u⟩ := to_click fair test w.legal p
      refine ⟨put d p x, w.trans (sweep trivial u), fun q hq => ?_⟩
      by_cases h : q = p
      · subst h
        rwa [put_at]
      · rw [put_off _ _ h]
        exact k q ((List.mem_cons.1 hq).resolve_left h)
  obtain ⟨d, w, k⟩ := go parts
  have pick : ∀ p, ∃ t, (m p).In (d p) t := fun p => Rim.In.some _ _
  have e : cells m (fun p => Classical.choose (pick p)) = d := by
    funext p
    exact (Classical.choose_spec (pick p)).cell
  refine ⟨fun p => Classical.choose (pick p), (turning_iff_steps all m fair).2
    ⟨by rw [e]; exact w, fun p np => (np trivial).elim⟩, fun p => ?_⟩
  have := congrFun e p
  rw [show (m p).cell (Classical.choose (pick p)) = d p from this]
  exact k p (all p)

/-! ### Three dials of which every two are fine -/

/-- The marks at the whole places. With `n` marks in a turn the unit is the `n`-th part of a turn. -/
def even [Continuum T] : Rim T where
  edge := mark
  rise := fun k => by
    have := shift_up (mark k : T)
    rwa [shift_mark] at this
  low := fun t => ⟨whole t, floor_le t⟩
  high := fun t => ⟨whole t + 1, fun c => by
    have := whole_mono c
    rw [whole_mark] at this
    omega⟩

/-- Three dials with four marks each, so with eight cells in a turn. Each dial has two clicks. They
lie in the arcs 1 and 5.

The dial 0 meets the dials 1 and 2. In the closed arc of the cells 0, 1, 2 around its first click it
blocks the dial 1 everywhere except in the open arc 1. In the closed arc of the cells 4, 5, 6 around
its second click it blocks the dial 2 everywhere except in the open arc 1. In the gaps 3 and 7
between the two arcs it blocks nothing.

The dials 1 and 2 block each other unless at least one of them is in its open arc 5.

Touching counts as blocked. So every legal arrangement has room to spare on all sides. -/
def trio : Table (Fin 3) := fun p q a b =>
  (p = 0 ∧ q = 1 ∧ a % 8 ≤ 2 ∧ b % 8 ≠ 1) ∨ (p = 1 ∧ q = 0 ∧ b % 8 ≤ 2 ∧ a % 8 ≠ 1) ∨
  (p = 0 ∧ q = 2 ∧ 4 ≤ a % 8 ∧ a % 8 ≤ 6 ∧ b % 8 ≠ 1) ∨
  (p = 2 ∧ q = 0 ∧ 4 ≤ b % 8 ∧ b % 8 ≤ 6 ∧ a % 8 ≠ 1) ∨
  (p = 1 ∧ q = 2 ∧ a % 8 ≠ 5 ∧ b % 8 ≠ 5) ∨ (p = 2 ∧ q = 1 ∧ a % 8 ≠ 5 ∧ b % 8 ≠ 5)

/-- The two clicks in every turn. -/
def halves (_ : Fin 3) (w : Int) : Prop := w % 8 = 1 ∨ w % 8 = 5

/-- The same machine without the dial `r`. -/
def without (r : Fin 3) : Table {p : Fin 3 // p ≠ r} := fun p q => trio p.1 q.1

theorem trio_fair : Fair trio where
  sym := fun {p q a b} h => by
    unfold trio at h ⊢
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩))))
  compare := fun p a => by
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with e | e
    · refine Or.inr fun q y h => ?_
      unfold trio at h ⊢
      rcases h with h | h | h | h | h | h
      · exact Or.inl ⟨h.1, h.2.1, by omega, h.2.2.2⟩
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, by omega, h.2.2.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩))))
    · refine Or.inl fun q y h => ?_
      unfold trio at h ⊢
      rcases h with h | h | h | h | h | h
      · exact Or.inl ⟨h.1, h.2.1, by omega, h.2.2.2⟩
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, by omega, h.2.2.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩))))

theorem without_fair (r : Fin 3) : Fair (without r) where
  sym := fun h => trio_fair.sym h
  compare := fun p a => (trio_fair.compare p.1 a).imp (fun h q y i => h q.1 y i)
    fun h q y i => h q.1 y i

theorem trio_rows (a b : Int) :
    (trio 0 1 a b ↔ a % 8 ≤ 2 ∧ b % 8 ≠ 1) ∧ (trio 1 0 a b ↔ b % 8 ≤ 2 ∧ a % 8 ≠ 1) ∧
    (trio 0 2 a b ↔ 4 ≤ a % 8 ∧ a % 8 ≤ 6 ∧ b % 8 ≠ 1) ∧
    (trio 2 0 a b ↔ 4 ≤ b % 8 ∧ b % 8 ≤ 6 ∧ a % 8 ≠ 1) ∧
    (trio 1 2 a b ↔ a % 8 ≠ 5 ∧ b % 8 ≠ 5) ∧ (trio 2 1 a b ↔ a % 8 ≠ 5 ∧ b % 8 ≠ 5) ∧
    ∀ p, ¬ trio p p a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold trio
  all_goals simp
  intro p
  revert p
  have : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  intro p
  rcases this p with rfl | rfl | rfl <;> simp

theorem three : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide

/-- Without any one of the three dials the other two pass the test. -/
theorem without_test (r : Fin 3) : Test (without r) fun p => halves p.1 := by
  rintro ⟨p, pr⟩ a
  have pick : ∀ w, halves p w → (∀ x, Way a w x → ∀ q : Fin 3, q ≠ r → ∀ y, trio p q x y →
      trio p q a y) → ∃ w, halves p w ∧ ∀ x, Way a w x → Under (without r) ⟨p, pr⟩ x a :=
    fun w hw h => ⟨w, hw, fun x hx q y t => h x hx q.1 q.2 y t⟩
  rcases three p with rfl | rfl | rfl
  · rcases three r with rfl | rfl | rfl
    · exact absurd rfl pr
    · rcases (by omega : a % 8 ≤ 3 ∨ (4 ≤ a % 8 ∧ a % 8 ≤ 6) ∨ a % 8 = 7) with c | c | c
      · refine pick (a - a % 8 + 1) (by unfold halves; omega) fun x hx q qr y h => ?_
        rcases three q with rfl | rfl | rfl
        · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
        · exact absurd rfl qr
        · rw [(trio_rows _ _).2.2.1] at h ⊢
          unfold Way at hx
          omega
      · refine pick (a - a % 8 + 5) (by unfold halves; omega) fun x hx q qr y h => ?_
        rcases three q with rfl | rfl | rfl
        · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
        · exact absurd rfl qr
        · rw [(trio_rows _ _).2.2.1] at h ⊢
          unfold Way at hx
          omega
      · refine pick (a - a % 8 + 9) (by unfold halves; omega) fun x hx q qr y h => ?_
        rcases three q with rfl | rfl | rfl
        · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
        · exact absurd rfl qr
        · rw [(trio_rows _ _).2.2.1] at h ⊢
          unfold Way at hx
          omega
    · rcases (by omega : a % 8 ≤ 2 ∨ 3 ≤ a % 8) with c | c
      · refine pick (a - a % 8 + 1) (by unfold halves; omega) fun x hx q qr y h => ?_
        rcases three q with rfl | rfl | rfl
        · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
        · rw [(trio_rows _ _).1] at h ⊢
          unfold Way at hx
          omega
        · exact absurd rfl qr
      · refine pick (a - a % 8 + 5) (by unfold halves; omega) fun x hx q qr y h => ?_
        rcases three q with rfl | rfl | rfl
        · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
        · rw [(trio_rows _ _).1] at h ⊢
          unfold Way at hx
          omega
        · exact absurd rfl qr
  · rcases (by omega : a % 8 ≤ 1 ∨ 2 ≤ a % 8) with c | c
    · refine pick (a - a % 8 + 1) (by unfold halves; omega) fun x hx q _ y h => ?_
      rcases three q with rfl | rfl | rfl
      · rw [(trio_rows _ _).2.1] at h ⊢
        unfold Way at hx
        omega
      · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
      · rw [(trio_rows _ _).2.2.2.2.1] at h ⊢
        unfold Way at hx
        omega
    · refine pick (a - a % 8 + 5) (by unfold halves; omega) fun x hx q _ y h => ?_
      rcases three q with rfl | rfl | rfl
      · rw [(trio_rows _ _).2.1] at h ⊢
        unfold Way at hx
        omega
      · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
      · rw [(trio_rows _ _).2.2.2.2.1] at h ⊢
        unfold Way at hx
        omega
  · rcases (by omega : a % 8 ≤ 1 ∨ 2 ≤ a % 8) with c | c
    · refine pick (a - a % 8 + 1) (by unfold halves; omega) fun x hx q _ y h => ?_
      rcases three q with rfl | rfl | rfl
      · rw [(trio_rows _ _).2.2.2.1] at h ⊢
        unfold Way at hx
        omega
      · rw [(trio_rows _ _).2.2.2.2.2.1] at h ⊢
        unfold Way at hx
        omega
      · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim
    · refine pick (a - a % 8 + 5) (by unfold halves; omega) fun x hx q _ y h => ?_
      rcases three q with rfl | rfl | rfl
      · rw [(trio_rows _ _).2.2.2.1] at h ⊢
        unfold Way at hx
        omega
      · rw [(trio_rows _ _).2.2.2.2.2.1] at h ⊢
        unfold Way at hx
        omega
      · exact ((trio_rows _ _).2.2.2.2.2.2 _ h).elim

/-- Three cells as an arrangement of the trio. -/
def at3 (a b c : Int) : Fin 3 → Int := fun p => if p = 0 then a else if p = 1 then b else c

theorem legal_trio (a b c : Int) : Legal trio (at3 a b c) ↔
    ¬ (a % 8 ≤ 2 ∧ b % 8 ≠ 1) ∧ ¬ (4 ≤ a % 8 ∧ a % 8 ≤ 6 ∧ c % 8 ≠ 1) ∧
      ¬ (b % 8 ≠ 5 ∧ c % 8 ≠ 5) := by
  constructor
  · intro ok
    exact ⟨fun h => ok 0 1 (by decide) ((trio_rows a b).1.2 h),
      fun h => ok 0 2 (by decide) ((trio_rows a c).2.2.1.2 h),
      fun h => ok 1 2 (by decide) ((trio_rows b c).2.2.2.2.1.2 h)⟩
  · rintro ⟨h₁, h₂, h₃⟩ p q pq h
    rcases three p with rfl | rfl | rfl <;> rcases three q with rfl | rfl | rfl
    · exact pq rfl
    · exact h₁ ((trio_rows a b).1.1 h)
    · exact h₂ ((trio_rows a c).2.2.1.1 h)
    · exact h₁ ((trio_rows b a).2.1.1 h)
    · exact pq rfl
    · exact h₃ ((trio_rows b c).2.2.2.2.1.1 h)
    · exact h₂ ((trio_rows c a).2.2.2.1.1 h)
    · exact h₃ ((trio_rows c b).2.2.2.2.2.1.1 h).symm
    · exact pq rfl

theorem put_trio (a b c x : Int) : put (at3 a b c) 0 x = at3 x b c ∧
    put (at3 a b c) 1 x = at3 a x c ∧ put (at3 a b c) 2 x = at3 a b x := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext p
    rcases three p with rfl | rfl | rfl <;> simp [put, at3]

/-- The dial 0 waits in the gap between its clicks while the other two change places. -/
theorem trio_steps : Steps trio (fun _ => True) (at3 1 1 5) (at3 5 5 1) := by
  have s0 : ∀ {a b c : Int} (x : Int), Steps trio (fun _ => True) (at3 1 1 5) (at3 a b c) →
      (∀ y, Way a x y → Legal trio (at3 y b c)) →
      Steps trio (fun _ => True) (at3 1 1 5) (at3 x b c) := fun {a b c} x h ok => by
    have := sweep (B := trio) (M := fun _ => True) (c := at3 a b c) (p := 0) (w := x) trivial
      fun y hy => by rw [(put_trio a b c y).1]; exact ok y hy
    rw [(put_trio a b c x).1] at this
    exact h.trans this
  have s1 : ∀ {a b c : Int} (x : Int), Steps trio (fun _ => True) (at3 1 1 5) (at3 a b c) →
      (∀ y, Way b x y → Legal trio (at3 a y c)) →
      Steps trio (fun _ => True) (at3 1 1 5) (at3 a x c) := fun {a b c} x h ok => by
    have := sweep (B := trio) (M := fun _ => True) (c := at3 a b c) (p := 1) (w := x) trivial
      fun y hy => by rw [(put_trio a b c y).2.1]; exact ok y hy
    rw [(put_trio a b c x).2.1] at this
    exact h.trans this
  have s2 : ∀ {a b c : Int} (x : Int), Steps trio (fun _ => True) (at3 1 1 5) (at3 a b c) →
      (∀ y, Way c x y → Legal trio (at3 a b y)) →
      Steps trio (fun _ => True) (at3 1 1 5) (at3 a b x) := fun {a b c} x h ok => by
    have := sweep (B := trio) (M := fun _ => True) (c := at3 a b c) (p := 2) (w := x) trivial
      fun y hy => by rw [(put_trio a b c y).2.2]; exact ok y hy
    rw [(put_trio a b c x).2.2] at this
    exact h.trans this
  have i : Steps trio (fun _ => True) (at3 1 1 5) (at3 1 1 5) :=
    .stay ((legal_trio _ _ _).2 (by omega))
  refine s0 5 (s2 1 (s1 5 (s0 3 i fun y hy => ?_) fun y hy => ?_) fun y hy => ?_) fun y hy => ?_ <;>
  · unfold Way at hy
    rw [legal_trio]
    omega

/-- At the clicks nothing can turn. -/
theorem trio_frozen {d : Fin 3 → Int} (h : Clicks trio halves (at3 1 1 5) d) : d = at3 1 1 5 := by
  induction h with
  | stay _ => rfl
  | @turn d e p _ off k ne ok _ ih =>
    subst ih
    refine absurd ?_ ne
    unfold halves at k
    have far : ∀ x, Way (at3 1 1 5 p) (e p) x → Legal trio (put (at3 1 1 5) p x) := ok
    rcases three p with rfl | rfl | rfl
    · have v : at3 1 1 5 0 = 1 := rfl
      rw [v] at far ⊢
      refine Classical.byContradiction fun c => ?_
      by_cases up : 1 < e 0
      · have := far 4 (by unfold Way; omega)
        rw [(put_trio _ _ _ _).1, legal_trio] at this
        omega
      · have := far (-2) (by unfold Way; omega)
        rw [(put_trio _ _ _ _).1, legal_trio] at this
        omega
    · have v : at3 1 1 5 1 = 1 := rfl
      rw [v] at far ⊢
      refine Classical.byContradiction fun c => ?_
      by_cases up : 1 < e 1
      · have := far 2 (by unfold Way; omega)
        rw [(put_trio _ _ _ _).2.1, legal_trio] at this
        omega
      · have := far 0 (by unfold Way; omega)
        rw [(put_trio _ _ _ _).2.1, legal_trio] at this
        omega
    · have v : at3 1 1 5 2 = 5 := rfl
      rw [v] at far ⊢
      refine Classical.byContradiction fun c => ?_
      by_cases up : 5 < e 2
      · have := far 6 (by unfold Way; omega)
        rw [(put_trio _ _ _ _).2.2, legal_trio] at this
        omega
      · have := far 4 (by unfold Way; omega)
        rw [(put_trio _ _ _ _).2.2, legal_trio] at this
        omega

/-- **Pairs are not enough.** For every two of the three dials, two arrangements at clicks are joined
by a continuous motion exactly when single turns from click to click join them. For all three
together this is false: some continuous motion joins two arrangements at clicks, and from the first
of them no dial can turn to any other click. -/
theorem pairs_not_enough [Continuum T] :
    (∀ (r : Fin 3) (a b : {p : Fin 3 // p ≠ r} → T),
      (∀ p, halves p.1 (even.cell (a p))) → (∀ p, halves p.1 (even.cell (b p))) →
      (Turning (fun _ => even) (without r) (fun _ => True) a b ↔
        Clicks (without r) (fun p => halves p.1) (cells (fun _ => even) a)
          (cells (fun _ => even) b))) ∧
    ∃ a b : Fin 3 → T, (∀ p, halves p (even.cell (a p))) ∧ (∀ p, halves p (even.cell (b p))) ∧
      Turning (fun _ => even) trio (fun _ => True) a b ∧
      cells (fun _ => even) a ≠ cells (fun _ => even) b ∧
      ∀ d, Clicks trio halves (cells (fun _ => even) a) d → d = cells (fun _ => even) a := by
  constructor
  · intro r a b ka kb
    have all : ∀ p : {p : Fin 3 // p ≠ r}, p ∈ [(0 : Fin 3), 1, 2].attach.filterMap
        fun q => if h : q.1 ≠ r then some ⟨q.1, h⟩ else none := by
      rintro ⟨p, hp⟩
      rw [List.mem_filterMap]
      have : p ∈ [(0 : Fin 3), 1, 2] := by
        rcases three p with rfl | rfl | rfl <;> decide
      exact ⟨⟨p, this⟩, List.mem_attach _ _, by simp [hp]⟩
    exact clicks_capture all _ (without_fair r) (without_test r) ka kb
  · have pick : ∀ c : Fin 3 → Int, ∃ a : Fin 3 → T, cells (fun _ => even) a = c := fun c =>
      ⟨fun p => Classical.choose (Rim.In.some even (c p)), funext fun p =>
        (Classical.choose_spec (Rim.In.some even (c p))).cell⟩
    obtain ⟨a, ha⟩ := pick (at3 1 1 5)
    obtain ⟨b, hb⟩ := pick (at3 5 5 1)
    have all : ∀ p : Fin 3, p ∈ [(0 : Fin 3), 1, 2] := by decide
    refine ⟨a, b, fun p => ?_, fun p => ?_, (turning_iff_steps all _ trio_fair).2 ⟨?_, fun p np =>
      (np trivial).elim⟩, fun e => ?_, fun d h => ?_⟩
    · rw [show even.cell (a p) = at3 1 1 5 p from congrFun ha p]
      rcases three p with rfl | rfl | rfl <;> simp [at3, halves]
    · rw [show even.cell (b p) = at3 5 5 1 p from congrFun hb p]
      rcases three p with rfl | rfl | rfl <;> simp [at3, halves]
    · rw [ha, hb]
      exact trio_steps
    · rw [ha, hb] at e
      exact absurd (congrFun e 0) (by decide)
    · rw [ha] at h ⊢
      exact trio_frozen h

/-! ### Dials that mesh: the exact number of single turns -/

/-- A sequence of turns of single parts through arrangements that are legal by the rule `R`. In one
turn one part goes to a place `x` and meets only legal arrangements on the way. -/
inductive Turns [Line T] (R : (P → T) → Prop) (a : P → T) : Nat → (P → T) → Prop
  | stay : R a → Turns R a 0 a
  | turn {n b} (p : P) (x : T) : Turns R a n b → (∀ y, Mid (b p) x y → R (put b p y)) →
      Turns R a (n + 1) (put b p x)

theorem Turns.legal [Continuum T] {R : (P → T) → Prop} {a b : P → T} {n : Nat} :
    Turns R a n b → R b
  | .stay ok => ok
  | .turn _ x _ ok => ok x ((total _ _).elim (fun h => Or.inl ⟨h, le_self _⟩)
      fun h => Or.inr ⟨le_self _, h⟩)

theorem mid_start [Continuum T] (a b : T) : Mid a b a :=
  (total a b).imp (fun h => ⟨le_self _, h⟩) fun h => ⟨h, le_self _⟩

theorem mid_end [Continuum T] (a b : T) : Mid a b b :=
  (total a b).imp (fun h => ⟨h, le_self _⟩) fun h => ⟨le_self _, h⟩

/-- On a line every way from `a` to `c` stays on the way from `a` over `b` to `c`. -/
theorem mid_split [Continuum T] {a b c y : T} (h : Mid a c y) : Mid a b y ∨ Mid b c y := by
  rcases h with ⟨h, i⟩ | ⟨h, i⟩
  · rcases total y b with j | j
    · exact Or.inl (Or.inl ⟨h, j⟩)
    · exact Or.inr (Or.inl ⟨j, i⟩)
  · rcases total y b with j | j
    · exact Or.inr (Or.inr ⟨h, j⟩)
    · exact Or.inl (Or.inr ⟨j, i⟩)

theorem mid_inner [Continuum T] {a b x y : T} (h : Mid a b x) (i : Mid x b y) : Mid a b y := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases i with ⟨i, i'⟩ | ⟨i, i'⟩
  · exact Or.inl ⟨le_trans h i, i'⟩
  · exact Or.inl ⟨le_trans h (le_trans h' i), le_trans i' h'⟩
  · exact Or.inr ⟨le_trans h i, le_trans i' (le_trans h h')⟩
  · exact Or.inr ⟨i, le_trans i' h'⟩

open Classical in
/-- The parts in the list `l` go from their places in `x` to their places in `v`, one by one. -/
theorem turn_list [Continuum T] {R : (P → T) → Prop} {u v : P → T}
    (box : ∀ x, (∀ p, Mid (u p) (v p) (x p)) → R x) {a : P → T} {n : Nat} {x : P → T}
    (hx : ∀ p, Mid (u p) (v p) (x p)) (h : Turns R a n x) :
    ∀ l : List P, Turns R a (n + l.length) fun p => if p ∈ l then v p else x p
  | [] => by
    have : (fun p => if p ∈ ([] : List P) then v p else x p) = x := by
      funext p
      exact if_neg (List.not_mem_nil p)
    rw [this]
    exact h
  | q :: l => by
    have ih := turn_list box hx h l
    have e : (fun p => if p ∈ q :: l then v p else x p) =
        put (fun p => if p ∈ l then v p else x p) q (v q) := by
      funext p
      by_cases pq : p = q
      · subst pq
        rw [put_at, if_pos (List.mem_cons_self _ _)]
      · rw [put_off _ _ pq]
        by_cases h : p ∈ l
        · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
        · rw [if_neg h, if_neg fun i => (List.mem_cons.1 i).elim pq h]
    have inside : ∀ p, Mid (u p) (v p) (if p ∈ l then v p else x p) := fun p => by
      by_cases h : p ∈ l
      · rw [if_pos h]
        exact mid_end _ _
      · rw [if_neg h]
        exact hx p
    rw [e]
    refine .turn q (v q) ih fun y hy => box _ fun p => ?_
    by_cases pq : p = q
    · subst pq
      rw [put_at]
      exact mid_inner (inside p) hy
    · rw [put_off _ _ pq]
      exact inside p

open Classical in
/-- **Single turns follow a joint motion.** Let `w 0, w 1, ..., w Q` be arrangements on the way of a
joint motion of `n` parts, and let every arrangement be legal that lies between two neighboring ones
in each coordinate. Then `(n - 1) Q + 1` turns of single parts lead from the first to the last. The
part that turns last before a point `w k` also turns first after it, and two turns of one part in a
row are one turn. -/
theorem staircase [Continuum T] {R : (P → T) → Prop} {p₀ p₁ : P} {rest : List P}
    (all : ∀ p, p ∈ p₀ :: p₁ :: rest) (nodup : (p₀ :: p₁ :: rest).Nodup) (w : Nat → P → T) (Q : Nat)
    (box : ∀ k, k ≤ Q → ∀ x, (∀ p, Mid (w k p) (w (k + 1) p) (x p)) → R x) :
    Turns R (w 0) ((rest.length + 1) * (Q + 1) + 1) (w (Q + 1)) := by
  obtain ⟨m₀, n₁, _⟩ : p₀ ∉ p₁ :: rest ∧ p₁ ∉ rest ∧ rest.Nodup := by
    rw [List.nodup_cons, List.nodup_cons] at nodup
    exact nodup
  have ne : p₀ ≠ p₁ := fun e => m₀ (e ▸ List.mem_cons_self _ _)
  have n₀ : p₀ ∉ rest := fun h => m₀ (List.mem_cons_of_mem _ h)
  -- one piece of the motion, where `f` still has to finish the piece before and `g` stays behind
  have piece : ∀ (k : Nat) (f g : P), k ≤ Q → f ≠ g → f ∉ rest → g ∉ rest →
      (∀ p, p = f ∨ p = g ∨ p ∈ rest) → ∀ n, Turns R (w 0) n (put (w k) f (w (k - 1) f)) →
      Turns R (w 0) (n + (rest.length + 1)) (put (w (k + 1)) g (w k g)) := by
    intro k f g kQ fg fr gr cover n h
    have one : Turns R (w 0) (n + 1) (put (w k) f (w (k + 1) f)) := by
      have := Turns.turn f (w (k + 1) f) h fun y hy => by
        rw [put_put]
        rw [put_at] at hy
        have side : ∀ j, j ≤ Q → (∀ p, p ≠ f → Mid (w j p) (w (j + 1) p) (w k p)) →
            Mid (w j f) (w (j + 1) f) y → R (put (w k) f y) := fun j hj o hy =>
          box j hj _ fun p => by
            by_cases e : p = f
            · subst e
              rwa [put_at]
            · rw [put_off _ _ e]
              exact o p e
        rcases mid_split (b := w k f) hy with m | m
        · cases k with
          | zero => exact side 0 kQ (fun p _ => mid_start _ _) (by
              have : y = w 0 f := m.elim (fun m => antisymm m.2 m.1) fun m => antisymm m.2 m.1
              rw [this]
              exact mid_start _ _)
          | succ k => exact side k (by omega) (fun p _ => mid_end _ _) m
        · exact side k kQ (fun p _ => mid_start _ _) m
      rwa [put_put] at this
    have rest_ := turn_list (box k kQ) (x := put (w k) f (w (k + 1) f)) (fun p => by
      by_cases e : p = f
      · subst e
        rw [put_at]
        exact mid_end _ _
      · rw [put_off _ _ e]
        exact mid_start _ _) one rest
    have e : (fun p => if p ∈ rest then w (k + 1) p else put (w k) f (w (k + 1) f) p) =
        put (w (k + 1)) g (w k g) := by
      funext p
      rcases cover p with e | e | e
      · subst e
        rw [if_neg fr, put_at, put_off _ _ fg]
      · subst e
        rw [if_neg gr, put_at, put_off _ _ fg.symm]
      · rw [if_pos e, put_off _ _ fun c : p = g => gr (c ▸ e)]
    rw [e, show n + 1 + rest.length = n + (rest.length + 1) by omega] at rest_
    exact rest_
  have cover : ∀ p, p = p₀ ∨ p = p₁ ∨ p ∈ rest := fun p =>
    (List.mem_cons.1 (all p)).imp id fun h => List.mem_cons.1 h
  have run : ∀ k, k ≤ Q + 1 → ∃ f, Turns R (w 0) ((rest.length + 1) * k) (put (w k) f (w (k - 1) f)) ∧
      (f = p₀ ∨ f = p₁) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨p₀, ?_, Or.inl rfl⟩
      rw [Nat.mul_zero, show (0 : Nat) - 1 = 0 from rfl, put_self]
      exact .stay (box 0 (Nat.zero_le _) _ fun p => mid_start _ _)
    | succ k ih =>
      intro hk
      obtain ⟨f, h, e⟩ := ih (by omega)
      rw [Nat.mul_succ]
      rcases e with e | e
      · subst e
        exact ⟨p₁, piece k f p₁ (by omega) ne n₀ n₁ cover _ h, Or.inr rfl⟩
      · subst e
        exact ⟨p₀, piece k f p₀ (by omega) ne.symm n₁ n₀
          (fun p => (cover p).elim (fun h => Or.inr (Or.inl h)) fun h =>
            h.elim Or.inl fun h => Or.inr (Or.inr h)) _ h, Or.inl rfl⟩
  obtain ⟨f, h, _⟩ := run (Q + 1) (Nat.le_refl _)
  have := Turns.turn f (w (Q + 1) f) h fun y hy => by
    rw [put_put]
    rw [put_at] at hy
    refine box Q (Nat.le_refl _) _ fun p => ?_
    by_cases e : p = f
    · subst e
      rw [put_at]
      exact hy
    · rw [put_off _ _ e]
      exact mid_end _ _
  rwa [put_put, put_self] at this

/-- The rule of parts that mesh with play. No two coordinates differ by more than one unit. -/
def Meshed [Line T] (x : P → T) : Prop := ∀ p q, le (x p) (shift (x q) 1)

open Classical in
/-- The number of parts that are beyond the whole place `v`. -/
noncomputable def beyond [Line T] (x : P → T) (v : Nat) (l : List P) : Nat :=
  l.countP fun p => decide (lt (mark v) (x p))

open Classical in
theorem beyond_cons [Line T] (x : P → T) (v : Nat) (p : P) (l : List P) :
    (lt (mark v) (x p) ∧ beyond x v (p :: l) = beyond x v l + 1) ∨
      (¬ lt (mark v) (x p) ∧ beyond x v (p :: l) = beyond x v l) := by
  unfold beyond
  by_cases h : lt (mark v) (x p)
  · exact Or.inl ⟨h, List.countP_cons_of_pos _ _ (decide_eq_true h)⟩
  · exact Or.inr ⟨h, List.countP_cons_of_neg _ _ (by simpa using h)⟩

theorem beyond_put [Line T] (x : P → T) (v : Nat) (p : P) (y : T) :
    ∀ l : List P, l.Nodup → (p ∉ l → beyond (put x p y) v l = beyond x v l) ∧
      beyond (put x p y) v l ≤ beyond x v l + 1
  | [], _ => ⟨fun _ => rfl, Nat.le_succ _⟩
  | q :: l, nd => by
    rw [List.nodup_cons] at nd
    have ih := beyond_put x v p y l nd.2
    by_cases e : q = p
    · subst e
      have := ih.1 nd.1
      refine ⟨fun h => absurd (List.mem_cons_self _ _) h, ?_⟩
      rcases beyond_cons (put x q y) v q l with h | h <;> rcases beyond_cons x v q l with i | i <;> omega
    · have a := beyond_cons (put x p y) v q l
      have b := beyond_cons x v q l
      rw [put_off _ _ e] at a
      refine ⟨fun h => ?_, ?_⟩
      · have := ih.1 fun c => h (List.mem_cons_of_mem _ c)
        rcases a with a | a <;> rcases b with b | b
        · omega
        · exact absurd a.1 b.1
        · exact absurd b.1 a.1
        · omega
      · have := ih.2
        rcases a with a | a <;> rcases b with b | b
        · omega
        · exact absurd a.1 b.1
        · exact absurd b.1 a.1
        · omega

theorem beyond_most [Line T] (x : P → T) (v : Nat) (p : P) :
    ∀ l : List P, l.Nodup → (∀ q, q ∈ l → q ≠ p → lt (mark v) (x q)) →
      l.length ≤ beyond x v l + 1 ∧ (p ∉ l → l.length ≤ beyond x v l)
  | [], _, _ => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | q :: l, nd, h => by
    rw [List.nodup_cons] at nd
    have ih := beyond_most x v p l nd.2 fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [List.length_cons]
    by_cases e : q = p
    · subst e
      have := ih.2 nd.1
      refine ⟨?_, fun c => absurd (List.mem_cons_self _ _) c⟩
      rcases beyond_cons x v q l with i | i <;> omega
    · rcases beyond_cons x v q l with i | i
      · refine ⟨by omega, fun c => ?_⟩
        have := ih.2 fun d => c (List.mem_cons_of_mem _ d)
        omega
      · exact absurd (h q (List.mem_cons_self _ _) e) i.1

theorem beyond_none [Line T] (x : P → T) (v : Nat) :
    ∀ l : List P, beyond x v l = 0 ↔ ∀ q, q ∈ l → ¬ lt (mark v) (x q)
  | [] => ⟨fun _ q h => (List.not_mem_nil q h).elim, fun _ => rfl⟩
  | q :: l => by
    have ih := beyond_none x v l
    constructor
    · intro h r hr
      rcases beyond_cons x v q l with i | i
      · omega
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact i.1
        · exact ih.1 (by omega) r hr
    · intro h
      have := ih.2 fun r hr => h r (List.mem_cons_of_mem _ hr)
      rcases beyond_cons x v q l with i | i
      · exact absurd i.1 (h q (List.mem_cons_self _ _))
      · omega

/-- After `k` single turns at most `k - v (n - 1)` of the `n` parts are beyond the place `v`. -/
theorem slow [Continuum T] {parts : List P} (nd : parts.Nodup) {N : Nat}
    (len : parts.length = N + 1) {k : Nat} {x : P → T}
    (h : Turns Meshed (fun _ : P => (zero : T)) k x) :
    ∀ v : Nat, beyond x v parts = 0 ∨ beyond x v parts + v * N ≤ k := by
  induction h with
  | stay _ =>
    intro v
    refine Or.inl ((beyond_none _ _ _).2 fun q _ c => c ?_)
    rw [← mark_zero]
    exact mark_le (by omega)
  | @turn k x p y h ok ih =>
    intro v
    have legal := (Turns.turn p y h ok).legal
    have up := (beyond_put x v p y parts nd).2
    rcases ih v with z | z
    · by_cases big : v * N ≤ k
      · omega
      · refine Or.inl ((beyond_none _ _ _).2 ?_)
        cases v with
        | zero => omega
        | succ u =>
          by_cases N0 : N = 0
          · subst N0
            exact absurd (Nat.zero_le k) big
          rw [Nat.succ_mul] at big
          obtain ⟨q, qp, hq⟩ : ∃ q, q ≠ p ∧ ¬ lt (mark u) (x q) := by
            refine Classical.byContradiction fun no => ?_
            have := (beyond_most x u p parts nd fun q _ qp =>
              Classical.byContradiction fun c => no ⟨q, qp, c⟩).1
            have := ih u
            omega
          intro r hr c
          by_cases e : r = p
          · subst e
            have l := legal r q
            rw [put_off _ _ qp] at l
            refine c (le_trans l ?_)
            have := shift_mono 1 (Classical.byContradiction hq)
            rwa [shift_mark] at this
          · rw [put_off _ _ e] at c
            exact (beyond_none _ _ _).1 z r hr c
    · omega

/-- **The exact number of single turns.** `n` parts mesh, so that no two places differ by more than
one unit. All of them go from zero to the place `L`, and `L` lies beyond `Q` and at most at `Q + 1`.
Then `(n - 1)(Q + 1) + 1` turns of single parts are enough, and fewer are not. Both places and turns
are those of the whole line, not of a grid. -/
theorem exact_turns [Continuum T] {p₀ p₁ : P} {rest : List P}
    (all : ∀ p, p ∈ p₀ :: p₁ :: rest) (nodup : (p₀ :: p₁ :: rest).Nodup) {Q : Nat} {L : T}
    (low : lt (mark Q) L) (high : le L (mark (Q + 1 : Nat))) :
    Turns Meshed (fun _ : P => (zero : T)) ((rest.length + 1) * (Q + 1) + 1) (fun _ => L) ∧
      ∀ k, Turns Meshed (fun _ : P => (zero : T)) k (fun _ => L) →
        (rest.length + 1) * (Q + 1) + 1 ≤ k := by
  constructor
  · have mono : ∀ k : Nat, le (mark (k : Int) : T) (mark ((k + 1 : Nat) : Int)) := fun k =>
      mark_le (by omega)
    have next : ∀ k : Nat, (mark ((k + 1 : Nat) : Int) : T) = shift (mark (k : Int)) 1 := fun k => by
      rw [shift_mark]
      rfl
    have s := staircase (R := Meshed) all nodup
      (fun k _ => if k ≤ Q then (mark (k : Int) : T) else L) Q fun k hk x hx p q => by
        have e : (if k ≤ Q then (mark (k : Int) : T) else L) = mark k := if_pos hk
        have a : ∀ p, le (mark (k : Int)) (x p) ∧ le (x p) (mark ((k + 1 : Nat) : Int)) := by
          intro p
          have hp := hx p
          simp only [e] at hp
          have top : le (mark (k : Int)) (if k + 1 ≤ Q then (mark ((k + 1 : Nat) : Int) : T) else L) ∧
              le (if k + 1 ≤ Q then (mark ((k + 1 : Nat) : Int) : T) else L)
                (mark ((k + 1 : Nat) : Int)) := by
            by_cases c : k + 1 ≤ Q
            · rw [if_pos c]
              exact ⟨mono k, le_self _⟩
            · rw [if_neg c]
              have : k = Q := by omega
              subst this
              exact ⟨le_of_lt low, high⟩
          rcases hp with ⟨i, j⟩ | ⟨i, j⟩
          · exact ⟨i, le_trans j top.2⟩
          · exact ⟨le_trans top.1 i, le_trans j (mono k)⟩
        refine le_trans (a p).2 ?_
        rw [next]
        exact shift_mono 1 (a q).1
    have e0 : (fun _ : P => if 0 ≤ Q then (mark ((0 : Nat) : Int) : T) else L) = fun _ => zero := by
      funext _
      rw [if_pos (Nat.zero_le _)]
      exact mark_zero
    have e1 : (fun _ : P => if Q + 1 ≤ Q then (mark ((Q + 1 : Nat) : Int) : T) else L) =
        fun _ => L := by
      funext _
      exact if_neg (by omega)
    simp only [e0, e1] at s
    exact s
  · intro k h
    have len : (p₀ :: p₁ :: rest).length = (rest.length + 1) + 1 := rfl
    have some : beyond (fun _ : P => L) Q (p₀ :: p₁ :: rest) ≠ 0 := fun c =>
      (beyond_none _ _ _).1 c p₀ (List.mem_cons_self _ _) low
    have count : beyond (fun _ : P => L) Q (p₀ :: p₁ :: rest) = rest.length + 2 := by
      have every : ∀ l : List P, beyond (fun _ : P => L) Q l = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons q l ih =>
          rcases beyond_cons (fun _ : P => L) Q q l with i | i
          · rw [i.2, ih, List.length_cons]
          · exact absurd low i.1
      rw [every]
      rfl
    have := (slow nodup len h Q).resolve_left some
    rw [count, Nat.mul_comm] at this
    rw [Nat.mul_succ]
    omega

/-! ### Any other shapes: one touching group at a time -/

/-- At the time `t` the parts `p` and `q` have room: shortly before and after this time they do not
collide, even if the place of `p` is taken at one time and the place of `q` at another. -/
def Room [Line T] {V : Type} (F : P → P → V → V → Prop) (path : T → P → V) (t : T) (p q : P) : Prop :=
  ∃ l r, lt l t ∧ lt t r ∧ ∀ u w, lt l u → lt u r → lt l w → lt w r →
    ¬ F p q (path u p) (path w q) ∧ ¬ F q p (path w q) (path u p)

/-- The parts that hang together with the part `p` at the time `t`. Neighbors in this group have no
room between them. -/
inductive Group [Line T] {V : Type} (F : P → P → V → V → Prop) (path : T → P → V) (t : T) (p : P) :
    P → Prop
  | self : Group F path t p p
  | next {q r} : Group F path t p q → ¬ Room F path t q r ∨ ¬ Room F path t r q → Group F path t p r

theorem Group.symm [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V} {t : T}
    {p q : P} (h : Group F path t p q) : Group F path t q p := by
  have front : ∀ {a b c}, (¬ Room F path t a b ∨ ¬ Room F path t b a) → Group F path t b c →
      Group F path t a c := by
    intro a b c ab bc
    induction bc with
    | self => exact .next .self ab
    | next _ e ih => exact .next ih e
  induction h with
  | self => exact .self
  | next _ e ih => exact front e.symm ih

theorem Group.trans [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V} {t : T}
    {p q r : P} (h : Group F path t p q) (i : Group F path t q r) : Group F path t p r := by
  induction i with
  | self => exact h
  | next _ e ih => exact .next ih e

/-- A move of a single group. For some time `t` and some part `p`, the group of `p` at the time `t`
goes from its places at the time `u` to its places at the time `w` along the old motion. All other
parts stand still. Every arrangement on the way is legal. -/
def GroupMove [Line T] {V : Type} (F : P → P → V → V → Prop) (path : T → P → V) (x y : P → V) : Prop :=
  ∃ (t u w : T) (p : P), (∀ q, Group F path t p q → x q = path u q ∧ y q = path w q) ∧
    (∀ q, ¬ Group F path t p q → y q = x q) ∧
    ∀ v, Mid u w v → ∀ z : P → V, (∀ q, Group F path t p q → z q = path v q) →
      (∀ q, ¬ Group F path t p q → z q = x q) → ∀ q r, q ≠ r → ¬ F q r (z q) (z r)

/-- Finitely many moves of single groups. -/
inductive GroupMoves [Line T] {V : Type} (F : P → P → V → V → Prop) (path : T → P → V) (x : P → V) :
    (P → V) → Prop
  | stay : GroupMoves F path x x
  | move {y z} : GroupMoves F path x y → GroupMove F path y z → GroupMoves F path x z

theorem Mid.symm [Line T] {a b x : T} (h : Mid a b x) : Mid b a x := Or.symm h

theorem GroupMove.symm [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V}
    {x y : P → V} (h : GroupMove F path x y) : GroupMove F path y x :=
  let ⟨t, u, w, p, a, b, c⟩ := h
  ⟨t, w, u, p, fun q g => (a q g).symm, fun q g => (b q g).symm,
    fun v hv z z₁ z₂ => c v hv.symm z z₁ fun q g => (z₂ q g).trans (b q g)⟩

theorem GroupMoves.trans [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V}
    {x y z : P → V} (h : GroupMoves F path x y) (i : GroupMoves F path y z) :
    GroupMoves F path x z := by
  induction i with
  | stay => exact h
  | move _ m ih => exact .move ih m

theorem GroupMoves.symm [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V}
    {x y : P → V} (h : GroupMoves F path x y) : GroupMoves F path y x := by
  induction h with
  | stay => exact .stay
  | move _ m ih => exact (GroupMoves.move .stay m.symm).trans ih

open Classical in
/-- **One touching group at a time.** Finitely many parts move in any legal way, and only pairs
collide. The motion can be replaced by finitely many moves of single groups along the old motion.
Nothing is asked of the shapes or of the kind of motion. If at every time every two different parts
have room, then every move turns a single part. -/
theorem one_group [Continuum T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V}
    {parts : List P} (all : ∀ p, p ∈ parts)
    (legal : ∀ t p q, p ≠ q → ¬ F p q (path t p) (path t q)) (s e : T) :
    GroupMoves F path (path s) (path e) := by
  have near : ∀ t, Around t fun w => GroupMoves F path (path t) (path w) := by
    intro t
    -- a stretch of time that serves all pairs with room between them
    have pairs : ∃ l r, lt l t ∧ lt t r ∧ ∀ p q, Room F path t p q → ∀ u w, lt l u → lt u r →
        lt l w → lt w r → ¬ F p q (path u p) (path w q) ∧ ¬ F q p (path w q) (path u p) := by
      have one : ∀ p q, ∃ l r, lt l t ∧ lt t r ∧ (Room F path t p q → ∀ u w, lt l u → lt u r →
          lt l w → lt w r → ¬ F p q (path u p) (path w q) ∧ ¬ F q p (path w q) (path u p)) := by
        intro p q
        by_cases h : Room F path t p q
        · obtain ⟨l, r, hl, hr, k⟩ := h
          exact ⟨l, r, hl, hr, fun _ => k⟩
        · exact ⟨_, _, shift_down t, shift_up t, fun c => (h c).elim⟩
      -- for each pair, closeness to `t` means being between its two bounds
      have close : ∀ p q, Around t fun w => lt (Classical.choose (one p q)) w ∧
          lt w (Classical.choose (Classical.choose_spec (one p q))) := fun p q =>
        have h := Classical.choose_spec (Classical.choose_spec (one p q))
        ⟨_, _, h.1, h.2.1, fun w a b => ⟨a, b⟩⟩
      obtain ⟨l, r, hl, hr, k⟩ := Around.all (fun p => Around.all (fun q => close p q) parts) parts
      refine ⟨l, r, hl, hr, fun p q h u w a b c d => ?_⟩
      have hu := k u a b p (all p) q (all q)
      have hw := k w c d p (all p) q (all q)
      exact (Classical.choose_spec (Classical.choose_spec (one p q))).2.2 h u w hu.1 hu.2 hw.1 hw.2
    obtain ⟨l, r, hl, hr, k⟩ := pairs
    refine ⟨l, r, hl, hr, fun w lw wr => ?_⟩
    -- times that are constant on groups give legal arrangements
    have mixed : ∀ τ : P → T, (∀ q, lt l (τ q) ∧ lt (τ q) r) →
        (∀ q q', Group F path t q q' → τ q = τ q') →
        ∀ q q', q ≠ q' → ¬ F q q' (path (τ q) q) (path (τ q') q') := by
      intro τ inside const q q' ne
      by_cases g : Group F path t q q'
      · rw [const q q' g]
        exact legal _ q q' ne
      · have room : Room F path t q q' := Classical.byContradiction fun c => g (.next .self (Or.inl c))
        exact (k q q' room _ _ (inside q).1 (inside q).2 (inside q').1 (inside q').2).1
    let τ : List P → P → T := fun m q => if ∃ p, p ∈ m ∧ Group F path t p q then w else t
    have inside : ∀ m q, lt l (τ m q) ∧ lt (τ m q) r := fun m q => by
      show lt l (if _ then w else t) ∧ lt (if _ then w else t) r
      by_cases h : ∃ p, p ∈ m ∧ Group F path t p q
      · rw [if_pos h]
        exact ⟨lw, wr⟩
      · rw [if_neg h]
        exact ⟨hl, hr⟩
    have const : ∀ m q q', Group F path t q q' → τ m q = τ m q' := fun m q q' g => by
      show (if _ then w else t) = if _ then w else t
      by_cases h : ∃ p, p ∈ m ∧ Group F path t p q
      · rw [if_pos h, if_pos (let ⟨p, hp, i⟩ := h; ⟨p, hp, i.trans g⟩)]
      · rw [if_neg h, if_neg fun ⟨p, hp, i⟩ => h ⟨p, hp, i.trans g.symm⟩]
    have run : ∀ m, GroupMoves F path (path t) fun q => path (τ m q) q := by
      intro m
      induction m with
      | nil =>
        have : (fun q => path (τ [] q) q) = path t := by
          funext q
          show path (if _ then w else t) q = _
          rw [if_neg fun ⟨p, hp, _⟩ => List.not_mem_nil p hp]
        rw [this]
        exact .stay
      | cons p m ih =>
        by_cases old : ∃ p', p' ∈ m ∧ Group F path t p' p
        · have : τ (p :: m) = τ m := by
            funext q
            show (if _ then w else t) = if _ then w else t
            by_cases h : ∃ p, p ∈ m ∧ Group F path t p q
            · rw [if_pos h, if_pos (let ⟨a, b, c⟩ := h; ⟨a, List.mem_cons_of_mem _ b, c⟩)]
            · rw [if_neg h, if_neg fun ⟨a, b, c⟩ => h <| (List.mem_cons.1 b).elim
                (fun e => let ⟨p', x, y⟩ := old; ⟨p', x, y.trans (e ▸ c)⟩) fun b => ⟨a, b, c⟩]
          rw [this]
          exact ih
        · refine .move ih ⟨t, t, w, p, fun q g => ⟨?_, ?_⟩, fun q g => ?_, fun v hv z z₁ z₂ => ?_⟩
          · show path (if _ then w else t) q = path t q
            rw [if_neg fun ⟨p', a, b⟩ => old ⟨p', a, b.trans g.symm⟩]
          · show path (if _ then w else t) q = path w q
            rw [if_pos ⟨p, List.mem_cons_self _ _, g⟩]
          · show path (if _ then w else t) q = path (if _ then w else t) q
            by_cases h : ∃ p, p ∈ m ∧ Group F path t p q
            · rw [if_pos h, if_pos (let ⟨a, b, c⟩ := h; ⟨a, List.mem_cons_of_mem _ b, c⟩)]
            · rw [if_neg h, if_neg fun ⟨a, b, c⟩ => h <| (List.mem_cons.1 b).elim
                (fun e => (g (e ▸ c)).elim) fun b => ⟨a, b, c⟩]
          · have hv : lt l v ∧ lt v r := by
              rcases hv with ⟨a, b⟩ | ⟨a, b⟩
              · exact ⟨lt_of_lt_le hl a, lt_of_le_lt b wr⟩
              · exact ⟨lt_of_lt_le lw a, lt_of_le_lt b hr⟩
            let σ : P → T := fun q => if Group F path t p q then v else τ m q
            have e : z = fun q => path (σ q) q := by
              funext q
              show z q = path (if _ then v else τ m q) q
              by_cases g : Group F path t p q
              · rw [if_pos g, z₁ q g]
              · rw [if_neg g, z₂ q g]
            rw [e]
            refine mixed σ (fun q => ?_) fun q q' g => ?_
            · show lt l (if _ then v else τ m q) ∧ lt (if _ then v else τ m q) r
              by_cases g : Group F path t p q
              · rw [if_pos g]
                exact hv
              · rw [if_neg g]
                exact inside m q
            · show (if _ then v else τ m q) = if _ then v else τ m q'
              by_cases h : Group F path t p q
              · rw [if_pos h, if_pos (h.trans g)]
              · rw [if_neg h, if_neg fun c => h (c.trans g.symm), const m q q' g]
    have last : (fun q => path (τ parts q) q) = path w := by
      funext q
      show path (if _ then w else t) q = _
      rw [if_pos ⟨q, all q, .self⟩]
    have all_moved := run parts
    rwa [last] at all_moved
  exact never_changes (C := fun t => GroupMoves F path (path s) (path t))
    (fun t => (near t).mono fun w h => ⟨fun a => a.trans h.symm, fun a => a.trans h⟩) .stay

/-- If every two different parts have room, a group is a single part. -/
theorem alone [Line T] {V : Type} {F : P → P → V → V → Prop} {path : T → P → V} {t : T}
    (room : ∀ p q, p ≠ q → Room F path t p q) {p q : P} (h : Group F path t p q) : q = p := by
  induction h with
  | self => rfl
  | @next q r _ e ih =>
    subst ih
    exact Classical.byContradiction fun c => e.elim (fun e => e (room _ _ fun h => c h.symm))
      fun e => e (room _ _ c)

/-! ### Real dials: everything repeats after one turn -/

/-- The marks of a real dial. There are `n + 1` of them in every turn, and one turn is one unit. -/
def dial [Continuum T] (n : Nat) (edge : Int → T) (rise : ∀ k, lt (edge k) (edge (k + 1)))
    (again : ∀ k, edge (k + (n + 1)) = shift (edge k) 1) : Rim T where
  edge := edge
  rise := rise
  low := fun t => by
    have down : ∀ i : Nat, edge (-((n + 1) * i : Int)) = shift (edge 0) (-i) := by
      intro i
      induction i with
      | zero => simp [shift_zero]
      | succ i ih =>
        have := again (-((n + 1) * ((i + 1 : Nat) : Int)))
        rw [show -((n + 1) * ((i + 1 : Nat) : Int)) + ((n : Int) + 1) = -((n + 1) * (i : Int)) by
          rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
          omega, ih] at this
        have := congrArg (fun x => shift x (-1)) this
        simp only [shift_shift] at this
        rw [show (1 : Int) + -1 = 0 by omega, shift_zero] at this
        rw [← this, Int.ofNat_succ, Int.neg_add]
    refine ⟨-((n + 1) * (whole (edge 0) - whole t + 1).natAbs : Int), ?_⟩
    rw [down]
    refine (total _ _).resolve_right fun c => ?_
    have := whole_mono c
    rw [whole_shift] at this
    omega
  high := fun t => by
    have up : ∀ i : Nat, edge ((n + 1) * i : Int) = shift (edge 0) i := by
      intro i
      induction i with
      | zero => simp [shift_zero]
      | succ i ih =>
        have := again ((n + 1) * (i : Int))
        rw [ih, shift_shift] at this
        rw [Int.ofNat_succ, Int.mul_add, Int.mul_one, ← this]
    refine ⟨(n + 1) * (whole t - whole (edge 0) + 1).natAbs, fun c => ?_⟩
    rw [up] at c
    have := whole_mono c
    rw [whole_shift] at this
    omega

/-- The test is finite. If the table and the clicks of every dial repeat after `N p` cells, then it
is enough to start in the cells of one turn and to look for a click at most one turn away. -/
theorem one_turn {B : Table P} {click : P → Int → Prop} (N : P → Nat) (pos : ∀ p, 0 < N p)
    (tab : ∀ p q a y, B p q (a + N p) y ↔ B p q a y) (rep : ∀ p a, click p (a + N p) ↔ click p a) :
    Test B click ↔ ∀ p (a : Int), 0 ≤ a → a < N p →
      ∃ w : Int, a - N p ≤ w ∧ w ≤ a + N p ∧ click p w ∧ ∀ x, Way a w x → Under B p x a := by
  have tabs : ∀ p q y (i : Nat) a, B p q (a + N p * i) y ↔ B p q a y := by
    intro p q y i
    induction i with
    | zero => simp
    | succ i ih =>
      intro a
      rw [Int.ofNat_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, tab, ih]
  have reps : ∀ p (i : Nat) a, click p (a + N p * i) ↔ click p a := by
    intro p i
    induction i with
    | zero => simp
    | succ i ih =>
      intro a
      rw [Int.ofNat_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, rep, ih]
  have tabz : ∀ p q y (i : Int) a, B p q (a + N p * i) y ↔ B p q a y := by
    intro p q y i a
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · exact tabs p q y n a
    · have := tabs p q y n (a + N p * -(n : Int))
      rw [Int.mul_neg, Int.neg_add_cancel_right] at this
      rw [Int.mul_neg]
      exact this.symm
  have repz : ∀ p (i : Int) a, click p (a + N p * i) ↔ click p a := by
    intro p i a
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · exact reps p n a
    · have := reps p n (a + N p * -(n : Int))
      rw [Int.mul_neg, Int.neg_add_cancel_right] at this
      rw [Int.mul_neg]
      exact this.symm
  constructor
  · intro test p a _ _
    obtain ⟨w, hw, u⟩ := test p a
    have near : ∀ (m : Nat) (w : Int), (w - a).natAbs ≤ m → click p w →
        (∀ x, Way a w x → Under B p x a) → ∃ w : Int, a - N p ≤ w ∧ w ≤ a + N p ∧ click p w ∧
          ∀ x, Way a w x → Under B p x a := by
      have pp := pos p
      intro m
      induction m with
      | zero => exact fun w h k u => ⟨w, by omega, by omega, k, u⟩
      | succ m ih =>
        intro w h k u
        by_cases c : a - N p ≤ w ∧ w ≤ a + N p
        · exact ⟨w, c.1, c.2, k, u⟩
        · by_cases d : a ≤ w
          · refine ih (w - N p) (by omega) ?_ fun x hx => u x (by unfold Way at hx ⊢; omega)
            have := rep p (w - N p)
            rw [Int.sub_add_cancel] at this
            exact this.1 k
          · exact ih (w + N p) (by omega) ((rep p w).2 k) fun x hx =>
              u x (by unfold Way at hx ⊢; omega)
    exact near _ w (Nat.le_refl _) hw u
  · intro test p a
    have pp := pos p
    have e := Int.emod_add_ediv a (N p : Int)
    obtain ⟨w, _, _, k, u⟩ := test p (a % (N p : Int)) (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ (by omega))
    refine ⟨w + N p * (a / N p), (repz _ _ _).2 k, fun x hx q y h => ?_⟩
    have h' := u (x - N p * (a / N p)) (by unfold Way at hx ⊢; omega) q y (by
      rw [← tabz p q y (a / N p), Int.sub_add_cancel]
      exact h)
    rw [← tabz p q y (a / N p), e] at h'
    exact h'

/-! ### Valleys -/

/-- The cells from `lo` to `hi` block the same, and each of the two cells just outside blocks
something that they do not block. -/
def Valley (B : Table P) (p : P) (lo hi : Int) : Prop :=
  lo ≤ hi ∧ (∀ x, lo ≤ x → x ≤ hi → Under B p x lo ∧ Under B p lo x) ∧
    ¬ Under B p (lo - 1) lo ∧ ¬ Under B p (hi + 1) hi

/-- Between two cells that block more there is a valley. -/
theorem valley_inside {B : Table P} {p : P} : ∀ (n : Nat) (l r : Int), r - l ≤ n → l ≤ r →
    ¬ Under B p (l - 1) l → ¬ Under B p (r + 1) r → ∃ lo hi, l ≤ lo ∧ hi ≤ r ∧ Valley B p lo hi := by
  intro n
  induction n with
  | zero =>
    intro l r small lr left right
    have e : r = l := by omega
    subst e
    exact ⟨r, r, Int.le_refl _, Int.le_refl _, Int.le_refl _, fun x a b => by
      rw [show x = r by omega]
      exact ⟨.refl, .refl⟩, left, right⟩
  | succ n ih =>
    intro l r small lr left right
    by_cases flat : ∀ i : Nat, l + i < r →
        Under B p (l + i) (l + i + 1) ∧ Under B p (l + i + 1) (l + i)
    · refine ⟨l, r, Int.le_refl _, Int.le_refl _, lr, fun x a b => ?_, left, right⟩
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - l)
      have same : ∀ k : Nat, l + k ≤ r → Under B p (l + k) l ∧ Under B p l (l + k) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [show l + ((0 : Nat) : Int) = l by omega]
          exact ⟨.refl, .refl⟩
        | succ k ih =>
          intro h
          have a := ih (by omega)
          have b := flat k (by omega)
          rw [show l + ((k + 1 : Nat) : Int) = l + k + 1 by omega]
          exact ⟨b.2.trans a.1, a.2.trans b.1⟩
      have := same k (by omega)
      rwa [show l + (k : Int) = x by omega] at this
    · obtain ⟨i, hi, h⟩ : ∃ i : Nat, l + i < r ∧
          ¬ (Under B p (l + i) (l + i + 1) ∧ Under B p (l + i + 1) (l + i)) :=
        Classical.byContradiction fun no => flat fun i hi =>
          Classical.byContradiction fun h => no ⟨i, hi, h⟩
      by_cases u : Under B p (l + i) (l + i + 1)
      · obtain ⟨lo, hi', a, b, v⟩ := ih l (l + i) (by omega) (by omega) left fun c => h ⟨u, c⟩
        exact ⟨lo, hi', a, by omega, v⟩
      · obtain ⟨lo, hi', a, b, v⟩ := ih (l + i + 1) r (by omega) (by omega)
          (by rwa [show l + (i : Int) + 1 - 1 = l + i by omega]) right
        exact ⟨lo, hi', by omega, b, v⟩

theorem least {Q : Nat → Prop} (h : ∃ n, Q n) : ∃ n, Q n ∧ ∀ i, i < n → ¬ Q i := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ i, i < n ∧ Q i
    · obtain ⟨i, hi, q⟩ := c
      exact ih i hi q
    · exact ⟨n, hn, fun i hi q => c ⟨i, hi, q⟩⟩

/-- **The test asks for one click in every valley.** Every dial has clicks, and on the unwound circle
they go on forever in both directions. Then the clicks pass the test exactly when there is a click
in every valley of every dial. So the shortest safe list of stops has one stop for every valley. -/
theorem test_iff_valleys {B : Table P} {click : P → Int → Prop}
    (on : ∀ p a, (∃ w, a ≤ w ∧ click p w) ∧ ∃ w, w ≤ a ∧ click p w) :
    Test B click ↔ ∀ p lo hi, Valley B p lo hi → ∃ w, lo ≤ w ∧ w ≤ hi ∧ click p w := by
  constructor
  · rintro test p lo hi ⟨le, same, left, right⟩
    obtain ⟨w, k, u⟩ := test p lo
    by_cases a : w < lo
    · exact absurd (u (lo - 1) (by unfold Way; omega)) left
    · by_cases b : hi < w
      · exact absurd ((u (hi + 1) (by unfold Way; omega)).trans (same hi le (Int.le_refl _)).2) right
      · exact ⟨w, by omega, by omega, k⟩
  · intro full p a
    refine Classical.byContradiction fun fail => ?_
    have bad : ∀ w, click p w → ∃ x, Way a w x ∧ ¬ Under B p x a := fun w hw =>
      Classical.byContradiction fun no => fail ⟨w, hw, fun x hx =>
        Classical.byContradiction fun c => no ⟨x, hx, c⟩⟩
    obtain ⟨n, hn, before⟩ : ∃ n : Nat, ¬ Under B p (a + n) a ∧
        ∀ i : Nat, i < n → ¬ ¬ Under B p (a + i) a := by
      obtain ⟨w, aw, hw⟩ := (on p a).1
      obtain ⟨x, hx, h⟩ := bad w hw
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by unfold Way at hx; omega : 0 ≤ x - a)
      exact least (Q := fun n : Nat => ¬ Under B p (a + n) a)
        ⟨k, by
          show ¬ Under B p (a + (k : Int)) a
          rwa [show a + (k : Int) = x by omega]⟩
    obtain ⟨m, hm, after⟩ : ∃ n : Nat, ¬ Under B p (a - n) a ∧
        ∀ i : Nat, i < n → ¬ ¬ Under B p (a - i) a := by
      obtain ⟨w, aw, hw⟩ := (on p a).2
      obtain ⟨x, hx, h⟩ := bad w hw
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by unfold Way at hx; omega : 0 ≤ a - x)
      exact least (Q := fun n : Nat => ¬ Under B p (a - n) a)
        ⟨k, by
          show ¬ Under B p (a - (k : Int)) a
          rwa [show a - (k : Int) = x by omega]⟩
    have inside : ∀ x, a - m < x → x < a + n → Under B p x a := by
      intro x h i
      refine Classical.byContradiction fun c => ?_
      by_cases up : a ≤ x
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - a)
        exact before k (by omega) (by rwa [show a + (k : Int) = x by omega])
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - x)
        exact after k (by omega) (by rwa [show a - (k : Int) = x by omega])
    have n0 : n ≠ 0 := fun e => hn (by
      rw [e, show a + ((0 : Nat) : Int) = a by omega]
      exact .refl)
    have m0 : m ≠ 0 := fun e => hm (by
      rw [e, show a - ((0 : Nat) : Int) = a by omega]
      exact .refl)
    obtain ⟨lo, hi, h₁, h₂, v⟩ := valley_inside (B := B) (p := p) (n + m) (a - m + 1) (a + n - 1)
      (by omega) (by omega)
      (fun c => hm (by
        rw [show a - (m : Int) + 1 - 1 = a - m by omega] at c
        exact c.trans (inside _ (by omega) (by omega))))
      (fun c => hn (by
        rw [show a + (n : Int) - 1 + 1 = a + n by omega] at c
        exact c.trans (inside _ (by omega) (by omega))))
    obtain ⟨w, w₁, w₂, k⟩ := full p lo hi v
    exact fail ⟨w, k, fun x hx => inside x (by unfold Way at hx; omega) (by unfold Way at hx; omega)⟩

end DialStops

#print axioms DialStops.turning_iff_steps
#print axioms DialStops.legal_open
#print axioms DialStops.legal_closed
#print axioms DialStops.test_exact
#print axioms DialStops.test_iff_valleys
#print axioms DialStops.one_turn
#print axioms DialStops.clicks_capture
#print axioms DialStops.reach_clicks
#print axioms DialStops.pairs_not_enough
#print axioms DialStops.staircase
#print axioms DialStops.exact_turns
#print axioms DialStops.one_group
