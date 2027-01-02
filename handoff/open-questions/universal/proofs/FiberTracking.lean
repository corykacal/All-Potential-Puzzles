-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
prelude
import Init

/-!
One command from every hidden pose: the finite and algebraic parts of
research/universal/tracking_fibers.md and of tracking_fibers_review.md.

A device is a set of legal poses with a reading. Controls are the elements of
a group G that acts on the poses. Time is discrete: a request is a walk in a
graph on the readings, and a command is a walk in G, started at 1, whose single
steps are taken from a prescribed set. "Carries g A B" means g A = B, and
"Moves g A B" means that g A is contained in B.

* `tracking_criterion`, `always_onto`: Theorem 1 in discrete time.
* `onto_from_returns`: Lemma 1 with a closure operator in place of a topology.
  `onto_of_finite_order` applies it. `finite_incompressible` treats finite fibers.
* `feedback_no_gain`: watching the reading adds nothing to exact tracking.
* `pull_carries`, `pull_tracks`: every device comes from one on the group itself.
* `no_fixed_reading`, `common_model`: the step behind the Euler characteristic.
* `return_gives_setting`: exact return gives one setting for each reading.
* `doubled_tracks`, `doubled_no_section`: a dial that satisfies all hypotheses
  of the criterion and has no such setting.
* `gap_tracks`, `gap_not_translates`, `turning_steps`, `turning_resets`,
  `turning_no_section`: what fails for compressible fibers.
* `slit_no_command`, `slit_one_loss`: a random shift can serve each pose alone.
* The last part has the arithmetic of Theorems 3, 4, 5 and 6.

Nothing here is continuous. The topological steps are in the two notes.
-/

namespace FiberTracking

/-! ## Groups and actions -/

class Group (G : Type) extends Mul G, OfNat G 1 where
  inv : G → G
  assoc : ∀ x y z : G, x*y*z = x*(y*z)
  left : ∀ x : G, 1*x = x
  right : ∀ x : G, x*1 = x
  linv : ∀ x : G, inv x * x = 1
  rinv : ∀ x : G, x * inv x = 1

open Group

class Action (G M : Type) [Group G] where
  act : G → M → M
  one : ∀ p, act 1 p = p
  comp : ∀ g h p, act (g*h) p = act g (act h p)

open Action (act)

variable {G M K : Type} [Group G] [Action G M]

theorem undo (g : G) (p : M) : act (inv g) (act g p) = p := by
  rw [← Action.comp, linv, Action.one]

theorem redo (g : G) (p : M) : act g (act (inv g) p) = p := by
  rw [← Action.comp, rinv, Action.one]

theorem inv_unique {g h : G} (e : g*h = 1) : inv g = h := by
  have := congrArg (fun u => inv g * u) e
  simp only [← assoc, linv, left, right] at this
  exact this.symm

theorem inv_mul (g h : G) : inv (g*h) = inv h * inv g := by
  apply inv_unique
  rw [assoc, ← assoc h, rinv, left, rinv]

theorem inv_inv (g : G) : inv (inv g) = g := inv_unique (linv g)

theorem inv_one : inv (1 : G) = 1 := inv_unique (left 1)

def power (g : G) : Nat → G
  | 0 => 1
  | n+1 => power g n * g

/-- g A is contained in B. -/
def Moves (g : G) (A B : M → Prop) : Prop := ∀ p, A p → B (act g p)

/-- g A = B. -/
def Carries (g : G) (A B : M → Prop) : Prop := ∀ q, B q ↔ A (act (inv g) q)

theorem Carries.moves {g : G} {A B : M → Prop} (h : Carries g A B) : Moves g A B := by
  intro p a
  rw [h, undo]
  exact a

theorem Carries.back {g : G} {A B : M → Prop} (h : Carries g A B) :
    Carries (inv g) B A := by
  intro q
  rw [inv_inv, h, undo]

theorem Carries.trans {g k : G} {A B C : M → Prop} (h : Carries g A B)
    (e : Carries k B C) : Carries (k*g) A C := by
  intro q
  rw [e, h, inv_mul, Action.comp]

theorem Carries.refl (A : M → Prop) : Carries (1 : G) A A := by
  intro q
  rw [inv_one, Action.one]

theorem Moves.trans {g k : G} {A B C : M → Prop} (h : Moves g A B) (e : Moves k B C) :
    Moves (k*g) A C := by
  intro p a
  rw [Action.comp]
  exact e _ (h _ a)

/-- A fiber is incompressible when a shift into itself is onto. -/
def Incompressible (G : Type) [Group G] [Action G M] (A : M → Prop) : Prop :=
  ∀ g : G, Moves g A A → Carries g A A

theorem round_trip {g k : G} {A B : M → Prop} (inc : Incompressible G A)
    (out : Moves g A B) (home : Moves k B A) : Carries g A B := by
  have whole := inc (k*g) (out.trans home)
  intro q
  constructor
  · intro b
    have h := (whole (act k q)).mp (home q b)
    rw [inv_mul, Action.comp, undo] at h
    exact h
  · intro a
    have h := out _ a
    rw [redo] at h
    exact h

theorem Incompressible.carry {a : G} {A B : M → Prop} (inc : Incompressible G A)
    (h : Carries a A B) : Incompressible G B := by
  intro g m
  have inner : Moves (inv a * (g * a)) A A :=
    (h.moves.trans m).trans h.back.moves
  have c := inc _ inner
  have d := (h.back.trans c).trans h
  have e : a * (inv a * (g * a) * inv a) = g := by
    rw [← assoc, ← assoc a, rinv, left, assoc, rinv, right]
  rw [e] at d
  exact d

/-! ## When a fiber is incompressible

The algebraic heart of Lemma 1. A closure operator that commutes with the
action replaces the topology. "Returns g A" says that g⁻¹ a is a limit of
forward images g^n a. Compactness gives this in the note.
-/

structure Closure (G M : Type) [Group G] [Action G M] where
  cl : (M → Prop) → (M → Prop)
  inside : ∀ A p, A p → cl A p
  mono : ∀ A B : M → Prop, (∀ p, A p → B p) → ∀ p, cl A p → cl B p
  twice : ∀ A p, cl (cl A) p → cl A p
  shift : ∀ (g : G) (A : M → Prop) p, cl (fun q => A (act g q)) p ↔ cl A (act g p)

def Closed (T : Closure G M) (A : M → Prop) : Prop := ∀ p, T.cl A p → A p

def Returns (T : Closure G M) (g : G) (A : M → Prop) : Prop :=
  ∀ a, A a → T.cl (fun q => ∃ n, q = act (power g n) a) (act (inv g) a)

theorem moves_power {g : G} {A : M → Prop} (h : Moves g A A) (n : Nat) :
    Moves (power g n) A A := by
  induction n with
  | zero => intro p a; rw [power, Action.one]; exact a
  | succ n ih => exact h.trans ih

theorem closed_back {T : Closure G M} {g : G} {A : M → Prop} (c : Closed T A)
    (r : Returns T g A) (h : Moves g A A) : Moves (inv g) A A := by
  intro a ha
  apply c
  refine T.mono _ _ ?_ _ (r a ha)
  intro q hq
  obtain ⟨n, hn⟩ := hq
  rw [hn]
  exact moves_power h n a ha

theorem moves_closure {T : Closure G M} {g : G} {A : M → Prop} (h : Moves g A A) :
    Moves g (T.cl A) (T.cl A) := by
  intro p hp
  rw [← T.shift]
  exact T.mono _ _ h p hp

def rim (T : Closure G M) (A : M → Prop) : M → Prop := fun q => T.cl A q ∧ ¬ A q

/-- Lemma 1: closure first, then the missing rim with the inverse shift. -/
theorem onto_from_returns (T : Closure G M) {g : G} {A : M → Prop}
    (edge : Closed T (rim T A)) (r : Returns T g (T.cl A))
    (s : Returns T (inv g) (rim T A)) (h : Moves g A A) : Carries g A A := by
  have back : Moves (inv g) (T.cl A) (T.cl A) :=
    closed_back (T.twice A) r (moves_closure h)
  have rimBack : Moves (inv g) (rim T A) (rim T A) := by
    intro q hq
    refine ⟨back q hq.1, ?_⟩
    intro a
    have := h _ a
    rw [redo] at this
    exact hq.2 this
  have rimOn : Moves g (rim T A) (rim T A) := by
    have := closed_back edge s rimBack
    rw [inv_inv] at this
    exact this
  intro q
  constructor
  · intro a
    have c := back q (T.inside A q a)
    exact Classical.byContradiction fun no => by
      have := (rimOn _ ⟨c, no⟩).2
      rw [redo] at this
      exact this a
  · intro a
    have := h _ a
    rw [redo] at this
    exact this

/-- The closure that adds nothing. -/
def bare (G M : Type) [Group G] [Action G M] : Closure G M where
  cl A := A
  inside _ _ h := h
  mono _ _ h := h
  twice _ _ h := h
  shift _ _ _ := Iff.rfl

theorem power_comm (g : G) (n : Nat) : power g n * g = g * power g n := by
  induction n with
  | zero => rw [power, left, right]
  | succ n ih => rw [power, ih, assoc, ih]

theorem power_inv (g : G) (n : Nat) : power (inv g) n * power g n = 1 := by
  induction n with
  | zero => exact left 1
  | succ n ih =>
    rw [power, power, power_comm g, assoc, ← assoc (inv g), linv, left, ih]

/-- An application of Lemma 1: a shift of finite order that moves any set into
itself is onto. Here the returns are exact. -/
theorem onto_of_finite_order {g : G} {m : Nat} (order : power g (m+1) = 1)
    {A : M → Prop} (h : Moves g A A) : Carries g A A := by
  have one : inv g = power g m := by
    apply inv_unique; rw [← power_comm]; exact order
  have two : g = power (inv g) m := by
    have e := power_inv g m
    rw [← one] at e
    have := congrArg (fun u => u * g) e
    simp only [assoc, linv, right, left] at this
    exact this.symm
  apply onto_from_returns (bare G M) (fun _ k => k) _ _ h
  · intro a _
    exact ⟨m, by rw [one]⟩
  · intro a _
    exact ⟨m, by rw [inv_inv, ← two]⟩

/-- With finitely many poses in the list, some pose of an endless walk repeats. -/
theorem repeats (L : List M) : ∀ f : Nat → M, (∀ n, f n ∈ L) → ∃ i j, i < j ∧ f i = f j := by
  induction L with
  | nil => intro f h; exact absurd (h 0) (List.not_mem_nil _)
  | cons a L ih =>
    intro f h
    by_cases one : ∃ i, f i = a
    · obtain ⟨i, hi⟩ := one
      by_cases two : ∃ n, f (i+1+n) = a
      · obtain ⟨n, hn⟩ := two
        exact ⟨i, i+1+n, by omega, by rw [hi, hn]⟩
      · obtain ⟨j, k, lt, eq⟩ := ih (fun n => f (i+1+n)) (by
          intro n
          rcases List.mem_cons.mp (h (i+1+n)) with e | e
          · exact absurd ⟨n, e⟩ two
          · exact e)
        exact ⟨i+1+j, i+1+k, by omega, eq⟩
    · exact ih f (by
        intro n
        rcases List.mem_cons.mp (h n) with e | e
        · exact absurd ⟨n, e⟩ one
        · exact e)

theorem power_add (g : G) (n m : Nat) : power g (n+m) = power g n * power g m := by
  induction m with
  | zero => rw [power, right]; rfl
  | succ m ih => rw [Nat.add_succ, power, ih, power, assoc]

/-- A fiber with finitely many poses is incompressible. -/
theorem finite_incompressible {A : M → Prop} (L : List M) (fin : ∀ p, A p → p ∈ L) :
    Incompressible G A := by
  intro g h q
  constructor
  · intro a
    obtain ⟨i, j, lt, eq⟩ := repeats L (fun n => act (power g n) q)
      (fun n => fin _ (moves_power h n q a))
    have split : power g j = power g i * (power g (j-i-1) * g) := by
      have : j = i + (j-i-1+1) := by omega
      rw [this, power_add]
      have e : i + (j-i-1+1) - i - 1 = j-i-1 := by omega
      rw [e]; rfl
    have fixed : act (power g (j-i-1)) (act g q) = q := by
      have e := congrArg (act (inv (power g i))) eq
      simp only at e
      rw [undo, split, Action.comp, undo, Action.comp] at e
      exact e.symm
    have swap : power g (j-i-1) * g = g * power g (j-i-1) := by
      have one : power g 1 = g := by rw [power, power, left]
      have e := power_add g 1 (j-i-1)
      rw [Nat.add_comm, power, one] at e
      exact e
    have e : act (inv g) q = act (power g (j-i-1)) q := by
      have f : act g (act (power g (j-i-1)) q) = q := by
        rw [← Action.comp, ← swap, Action.comp]; exact fixed
      have := congrArg (act (inv g)) f
      rw [undo] at this
      exact this.symm
    rw [e]
    exact moves_power h _ q a
  · intro a
    have := h _ a
    rw [redo] at this
    exact this

/-! ## The tracking criterion -/

structure Device (M K : Type) where
  legal : M → Prop
  read : M → K
  onto : ∀ y, ∃ p, legal p ∧ read p = y

def Device.fiber (D : Device M K) (y : K) : M → Prop := fun p => D.legal p ∧ D.read p = y

/-- A walk on the readings. Waiting is allowed. -/
def Request (near : K → K → Prop) (c : Nat → K) : Prop :=
  ∀ t, c (t+1) = c t ∨ near (c t) (c (t+1))

/-- A walk in the group from 1 whose steps are allowed. -/
def Command (step : G → Prop) (g : Nat → G) : Prop :=
  g 0 = 1 ∧ ∀ t, step (g (t+1) * inv (g t))

/-- The command works from every hidden pose over the first reading. -/
def Tracks (D : Device M K) (c : Nat → K) (g : Nat → G) : Prop :=
  ∀ t p, D.fiber (c 0) p → D.fiber (c t) (act (g t) p)

/-- The command that a rule gives when it sees only the last two readings. -/
def play (rule : K → K → G) (c : Nat → K) : Nat → G
  | 0 => 1
  | t+1 => rule (c t) (c (t+1)) * play rule c t

structure Setting (K G : Type) [Group G] where
  near : K → K → Prop
  symm : ∀ y z, near y z → near z y
  joined : ∀ y z, ∃ c n, Request near c ∧ c 0 = y ∧ c n = z
  step : G → Prop
  rest : step 1

/-- One step out and then waiting. -/
def hop (y z : K) : Nat → K
  | 0 => y
  | _+1 => z

theorem hop_request {near : K → K → Prop} {y z : K} (h : near y z) :
    Request near (hop y z) := by
  intro t
  cases t with
  | zero => exact Or.inr h
  | succ t => exact Or.inl rfl

theorem translates (S : Setting K G) (D : Device M K) (o : K)
    (inc : Incompressible G (D.fiber o))
    (all : ∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g) (y : K) :
    ∃ a : G, Carries a (D.fiber o) (D.fiber y) := by
  obtain ⟨c, n, rc, c0, cn⟩ := S.joined o y
  obtain ⟨d, m, rd, d0, dm⟩ := S.joined y o
  obtain ⟨g, _, tg⟩ := all c rc
  obtain ⟨k, _, tk⟩ := all d rd
  have out := tg n
  have home := tk m
  rw [c0, cn] at out
  rw [d0, dm] at home
  exact ⟨g n, round_trip inc out home⟩

/-- Theorem 1 in discrete time. With one incompressible fiber the following say
the same. Every request has a command, chosen with the whole request known.
Neighbouring fibers are carried onto each other by one allowed step. One causal
rule works, and it always carries the first fiber onto the current one. -/
theorem tracking_criterion (S : Setting K G) (D : Device M K) (o : K)
    (inc : Incompressible G (D.fiber o)) :
    ((∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g) ↔
      ∀ y z, S.near y z → ∃ e : G, S.step e ∧ Carries e (D.fiber y) (D.fiber z)) ∧
    ((∀ y z, S.near y z → ∃ e : G, S.step e ∧ Carries e (D.fiber y) (D.fiber z)) ↔
      ∃ rule : K → K → G, ∀ c, Request S.near c → Command S.step (play rule c) ∧
        ∀ t, Carries (play rule c t) (D.fiber (c 0)) (D.fiber (c t))) := by
  have first : (∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g) →
      ∀ y z, S.near y z → ∃ e : G, S.step e ∧ Carries e (D.fiber y) (D.fiber z) := by
    intro all y z h
    obtain ⟨a, ha⟩ := translates S D o inc all y
    have incy := inc.carry ha
    obtain ⟨g, cg, tg⟩ := all _ (hop_request h)
    obtain ⟨k, _, tk⟩ := all _ (hop_request (S.symm _ _ h))
    refine ⟨g 1, ?_, round_trip incy (tg 1) (tk 1)⟩
    have := cg.2 0
    rw [cg.1, inv_one, right] at this
    exact this
  have second : (∀ y z, S.near y z → ∃ e : G, S.step e ∧ Carries e (D.fiber y) (D.fiber z)) →
      ∃ rule : K → K → G, ∀ c, Request S.near c → Command S.step (play rule c) ∧
        ∀ t, Carries (play rule c t) (D.fiber (c 0)) (D.fiber (c t)) := by
    intro edges
    have pick : ∀ y z, ∃ e : G, (z = y ∨ S.near y z) →
        S.step e ∧ Carries e (D.fiber y) (D.fiber z) := by
      intro y z
      by_cases h : z = y ∨ S.near y z
      · rcases h with h | h
        · subst h; exact ⟨1, fun _ => ⟨S.rest, Carries.refl _⟩⟩
        · obtain ⟨e, he⟩ := edges y z h; exact ⟨e, fun _ => he⟩
      · exact ⟨1, fun k => absurd k h⟩
    refine ⟨fun y z => Classical.choose (pick y z), ?_⟩
    intro c rc
    have good := fun t => Classical.choose_spec (pick (c t) (c (t+1))) (rc t)
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro t
      show S.step (Classical.choose (pick (c t) (c (t+1))) * play _ c t * inv (play _ c t))
      rw [assoc, rinv, right]
      exact (good t).1
    · intro t
      induction t with
      | zero => exact Carries.refl _
      | succ t ih => exact ih.trans (good t).2
  have third : (∃ rule : K → K → G, ∀ c, Request S.near c → Command S.step (play rule c) ∧
        ∀ t, Carries (play rule c t) (D.fiber (c 0)) (D.fiber (c t))) →
      (∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g) := by
    intro ⟨rule, h⟩ c rc
    exact ⟨play rule c, (h c rc).1, fun t => ((h c rc).2 t).moves⟩
  exact ⟨⟨first, fun h => third (second h)⟩, ⟨second, fun h => first (third h)⟩⟩

/-- On success every intermediate position already carries the whole first fiber
onto the current fiber, for any command and not only for the rule above. -/
theorem always_onto (S : Setting K G) (D : Device M K) (o : K)
    (inc : Incompressible G (D.fiber o))
    (all : ∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g)
    (c : Nat → K) (g : Nat → G) (tg : Tracks D c g) (t : Nat) :
    Carries (g t) (D.fiber (c 0)) (D.fiber (c t)) := by
  obtain ⟨a, ha⟩ := translates S D o inc all (c 0)
  obtain ⟨d, m, rd, d0, dm⟩ := S.joined (c t) (c 0)
  obtain ⟨k, _, tk⟩ := all d rd
  have home := tk m
  rw [d0, dm] at home
  exact round_trip (inc.carry ha) (tg t) home

/-! ## Feedback adds nothing to exact tracking -/

/-- A rule may look at the request and at the readings so far. If it tracks
exactly from every pose, its run on the request itself is one common command. -/
theorem feedback_no_gain (D : Device M K) (c : Nat → K)
    (rule : Nat → (Nat → K) → (Nat → K) → G) (run : M → Nat → G)
    (obey : ∀ p t, D.fiber (c 0) p → run p t = rule t c (fun s => D.read (act (run p s) p)))
    (exact_ : ∀ p t, D.fiber (c 0) p → D.fiber (c t) (act (run p t) p)) :
    Tracks D c (fun t => rule t c c) ∧
      ∀ p t, D.fiber (c 0) p → run p t = rule t c c := by
  have same : ∀ p t, D.fiber (c 0) p → run p t = rule t c c := by
    intro p t h
    have e : (fun s => D.read (act (run p s) p)) = c := by
      funext s
      exact (exact_ p s h).2
    rw [obey p t h, e]
  refine ⟨?_, same⟩
  intro t p h
  have := exact_ p t h
  rw [same p t h] at this
  exact this

/-! ## Only the group matters

A device on any pose space gives a device on the group itself with the same
readings. So the list of possible readings depends on G alone.
-/

instance self : Action G G where
  act g p := g*p
  one := left
  comp := assoc

def Device.pull (D : Device M K) (f : M) (reach : ∀ y, ∃ a : G, D.fiber y (act a f)) :
    Device G K where
  legal g := D.legal (act g f)
  read g := D.read (act g f)
  onto := reach

theorem pull_carries (D : Device M K) (f : M) (reach : ∀ y, ∃ a : G, D.fiber y (act a f))
    {a : G} {y z : K} (h : Carries a (D.fiber y) (D.fiber z)) :
    Carries (M := G) a ((D.pull f reach).fiber y) ((D.pull f reach).fiber z) := by
  intro g
  have := h (act g f)
  rw [← Action.comp] at this
  exact this

theorem pull_reach (D : Device M K) (o : K) (f : M) (hf : D.fiber o f)
    (h : ∀ y, ∃ a : G, Carries a (D.fiber o) (D.fiber y)) (y : K) :
    ∃ a : G, D.fiber y (act a f) := by
  obtain ⟨a, ha⟩ := h y
  exact ⟨a, ha.moves f hf⟩

theorem pull_tracks (D : Device M K) (f : M) (reach : ∀ y, ∃ a : G, D.fiber y (act a f))
    {c : Nat → K} {g : Nat → G} (h : Tracks D c g) : Tracks (D.pull f reach) c g := by
  intro t p hp
  have := h t _ hp
  rw [← Action.comp] at this
  exact this

/-! ## The step behind the Euler characteristic

Let a carry the fiber over o onto the fiber over y, and let u push one hidden
pose f out of the fiber over o. Then a u f is never over y. With one chosen a
for each y this gives a map of the readings to themselves without fixed point.
-/

theorem never_same (D : Device M K) {a u : G} {o y : K} {f : M}
    (h : Carries a (D.fiber o) (D.fiber y)) (out : ¬ D.fiber o (act u f)) :
    ¬ D.fiber y (act (a*u) f) := by
  intro bad
  rw [Action.comp] at bad
  have := (h _).mp bad
  rw [undo] at this
  exact out this

theorem no_fixed_reading (D : Device M K) {o : K} {f : M} {u : G} (s : K → G)
    (h : ∀ y, Carries (s y) (D.fiber o) (D.fiber y)) (out : ¬ D.fiber o (act u f))
    (legal : ∀ y, D.legal (act (s y * u) f)) (y : K) :
    D.read (act (s y * u) f) ≠ y := by
  intro e
  exact never_same D (h y) out ⟨legal y, e⟩

/-- Seen from the pose s(y), nearby readings z ≠ y never look like o. This gives
the tangent directions at every reading one common model. -/
theorem common_model (D : Device M K) {o : K} {f : M} (hf : D.fiber o f) (s : K → G)
    (h : ∀ y, Carries (s y) (D.fiber o) (D.fiber y)) (y z : K)
    (legal : D.legal (act (inv (s y) * s z) f)) :
    D.read (act (inv (s y) * s z) f) = o ↔ z = y := by
  constructor
  · intro e
    have a : D.fiber o (act (inv (s y) * s z) f) := ⟨legal, e⟩
    rw [Action.comp] at a
    have b := (h y _).mpr a
    have c := (h z).moves f hf
    exact c.2.symm.trans b.2
  · intro e
    subst e
    rw [linv, Action.one]
    exact hf.2

/-! ## Exact return

If one walk visits every reading and every hidden pose returns whenever the
reading does, then the positions of the command define one setting for each
reading. With an incompressible fiber this setting carries the whole first
fiber onto each fiber. This is the section used in the reset tests.
-/

theorem return_gives_setting (S : Setting K G) (D : Device M K) (o : K)
    (inc : Incompressible G (D.fiber o))
    (all : ∀ c, Request S.near c → ∃ g : Nat → G, Command S.step g ∧ Tracks D c g)
    (c : Nat → K) (g : Nat → G) (tg : Tracks D c g) (visits : ∀ y, ∃ t, c t = y)
    (back : ∀ t u, c t = c u → ∀ p, D.fiber (c 0) p → act (g t) p = act (g u) p) :
    ∃ s : K → G, (∀ y, Carries (s y) (D.fiber (c 0)) (D.fiber y)) ∧
      ∀ t p, D.fiber (c 0) p → act (g t) p = act (s (c t)) p := by
  refine ⟨fun y => g (Classical.choose (visits y)), ?_, ?_⟩
  · intro y
    have e := Classical.choose_spec (visits y)
    have h := always_onto S D o inc all c g tg (Classical.choose (visits y))
    rw [e] at h
    exact h
  · intro t p h
    exact back _ _ (Classical.choose_spec (visits (c t))).symm p h

/-! ## Whole numbers and wheels as groups -/

instance : Group Int where
  mul := (· + ·)
  ofNat := 0
  inv := (- ·)
  assoc := Int.add_assoc
  left := Int.zero_add
  right := Int.add_zero
  linv := Int.add_left_neg
  rinv := Int.add_right_neg

/-- The turns of a wheel with n+1 notches. -/
structure Wheel (n : Nat) where
  at_ : Fin (n+1)
deriving DecidableEq

theorem Wheel.same {n : Nat} {x y : Wheel n} (h : x.at_.val = y.at_.val) : x = y := by
  cases x; cases y; congr 1; exact Fin.ext h

set_option linter.unusedVariables false in
instance (n : Nat) : Group (Wheel n) where
  mul x y := ⟨⟨(x.at_.val + y.at_.val) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
  ofNat := ⟨⟨0, Nat.succ_pos n⟩⟩
  inv x := ⟨⟨(n+1 - x.at_.val) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
  assoc x y z := by
    apply Wheel.same
    show ((x.at_.val + y.at_.val) % (n+1) + z.at_.val) % (n+1) =
      (x.at_.val + (y.at_.val + z.at_.val) % (n+1)) % (n+1)
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  left x := by
    apply Wheel.same
    show (0 + x.at_.val) % (n+1) = x.at_.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt x.at_.isLt]
  right x := by
    apply Wheel.same
    show (x.at_.val + 0) % (n+1) = x.at_.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt x.at_.isLt]
  linv x := by
    apply Wheel.same
    show ((n+1 - x.at_.val) % (n+1) + x.at_.val) % (n+1) = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt x.at_.isLt), Nat.mod_self]
  rinv x := by
    apply Wheel.same
    show (x.at_.val + (n+1 - x.at_.val) % (n+1)) % (n+1) = 0
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt x.at_.isLt), Nat.mod_self]

set_option linter.unusedVariables false in
instance {A B : Type} [Group A] [Group B] : Group (A × B) where
  mul x y := (x.1*y.1, x.2*y.2)
  ofNat := (1, 1)
  inv x := (inv x.1, inv x.2)
  assoc x y z := Prod.ext (assoc _ _ _) (assoc _ _ _)
  left x := Prod.ext (left _) (left _)
  right x := Prod.ext (right _) (right _)
  linv x := Prod.ext (linv _) (linv _)
  rinv x := Prod.ext (rinv _) (rinv _)

/-! ## The doubled dial: all hypotheses hold

A wheel with eight notches is read modulo four, so opposite notches are the
hidden alternatives. One step turns by at most one notch. The criterion holds.
Returning every hidden pose on every revisit is impossible.
-/

def quarter (x : Wheel 7) : Wheel 3 := ⟨⟨x.at_.val % 4, Nat.mod_lt _ (by decide)⟩⟩
def w7 (k : Nat) (h : k < 8 := by decide) : Wheel 7 := ⟨⟨k, h⟩⟩
def w3 (k : Nat) (h : k < 4 := by decide) : Wheel 3 := ⟨⟨k, h⟩⟩

theorem wheel3 {P : Wheel 3 → Prop} (h : ∀ k : Fin 4, P ⟨k⟩) (x : Wheel 3) : P x := h x.at_
theorem wheel7 {P : Wheel 7 → Prop} (h : ∀ k : Fin 8, P ⟨k⟩) (x : Wheel 7) : P x := h x.at_

def doubled : Device (Wheel 7) (Wheel 3) where
  legal _ := True
  read := quarter
  onto := wheel3 (by intro k; exact ⟨⟨⟨k.val, by omega⟩⟩, trivial, Wheel.same (Nat.mod_eq_of_lt k.isLt)⟩)

def around (y : Wheel 3) : Nat → Wheel 3
  | 0 => y
  | t+1 => around y t * w3 1

theorem around_val (y : Wheel 3) (t : Nat) : (around y t).at_.val = (y.at_.val + t) % 4 := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt y.at_.isLt).symm
  | succ t ih =>
    show ((around y t).at_.val + 1) % 4 = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Turning by one notch either way, or resting. -/
def dialSetting : Setting (Wheel 3) (Wheel 7) where
  near y z := z = y * w3 1 ∨ y = z * w3 1
  symm _ _ h := h.symm
  joined y z := by
    refine ⟨around y, z.at_.val + 4 - y.at_.val, fun t => Or.inr (Or.inl rfl), rfl, ?_⟩
    apply Wheel.same
    rw [around_val]
    have a := y.at_.isLt
    have b := z.at_.isLt
    have e : y.at_.val + (z.at_.val + 4 - y.at_.val) = z.at_.val + 4 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt b]
  step e := e = 1 ∨ e = w7 1 ∨ e = w7 7
  rest := Or.inl rfl

theorem doubled_finite (y : Wheel 3) : Incompressible (Wheel 7) (doubled.fiber y) := by
  apply finite_incompressible ((List.range 8).map fun k => ⟨Fin.ofNat k⟩)
  intro p _
  exact wheel7 (P := fun p => p ∈ (List.range 8).map fun k => (⟨Fin.ofNat k⟩ : Wheel 7))
    (by decide) p

theorem doubled_steps (y z : Wheel 3) (h : dialSetting.near y z) :
    ∃ e : Wheel 7, dialSetting.step e ∧ Carries e (doubled.fiber y) (doubled.fiber z) := by
  rcases h with h | h
  · refine ⟨w7 1, Or.inr (Or.inl rfl), ?_⟩
    subst h
    intro q
    show (True ∧ _) ↔ (True ∧ _)
    simp only [true_and]
    revert q y
    exact wheel3 (fun k => wheel7 (by revert k; decide))
  · refine ⟨w7 7, Or.inr (Or.inr rfl), ?_⟩
    subst h
    intro q
    show (True ∧ _) ↔ (True ∧ _)
    simp only [true_and]
    revert q z
    exact wheel3 (fun k => wheel7 (by revert k; decide))

/-- The dial is tracked from every hidden pose by one causal rule. -/
theorem doubled_tracks : ∃ rule : Wheel 3 → Wheel 3 → Wheel 7,
    ∀ c, Request dialSetting.near c → Command dialSetting.step (play rule c) ∧
      ∀ t, Carries (play rule c t) (doubled.fiber (c 0)) (doubled.fiber (c t)) :=
  (tracking_criterion dialSetting doubled 1 (doubled_finite 1)).2.mp doubled_steps

/-- The fixed point free map of the readings exists here: y goes to y+1. -/
theorem doubled_moves_on (y : Wheel 3) :
    doubled.read (act ((⟨⟨y.at_.val, by omega⟩⟩ : Wheel 7) * w7 1) (1 : Wheel 7)) ≠ y := by
  refine no_fixed_reading doubled (o := 1) (f := (1 : Wheel 7)) (u := w7 1)
    (fun y : Wheel 3 => (⟨⟨y.at_.val, by omega⟩⟩ : Wheel 7)) ?_ ?_ ?_ y
  · intro y q
    show (True ∧ _) ↔ (True ∧ _)
    simp only [true_and]
    revert q y
    exact wheel3 (fun k => wheel7 (by revert k; decide))
  · intro h
    exact absurd h.2 (by decide)
  · intro _; trivial

/-- There is no setting for each reading that changes by allowed steps. -/
theorem doubled_no_section (s : Wheel 3 → Wheel 7)
    (over : ∀ y, quarter (s y) = y)
    (steps : ∀ y, dialSetting.step (s (y * w3 1) * inv (s y))) : False := by
  have a := steps (w3 0)
  have b := steps (w3 1)
  have c := steps (w3 2)
  have d := steps (w3 3)
  have e := over (w3 0)
  have f := over (w3 1)
  have g := over (w3 2)
  have h := over (w3 3)
  have r0 : w3 0 * w3 1 = w3 1 := rfl
  have r1 : w3 1 * w3 1 = w3 2 := rfl
  have r2 : w3 2 * w3 1 = w3 3 := rfl
  have r3 : w3 3 * w3 1 = w3 0 := rfl
  rw [r0] at a
  rw [r1] at b
  rw [r2] at c
  rw [r3] at d
  have step_up : ∀ x y : Wheel 7, ∀ k : Wheel 3, quarter y = k → quarter x = k * w3 1 →
      dialSetting.step (x * inv y) → x = y * w7 1 := by
    intro x y k hy hx hs
    subst hy
    replace hs : x * inv y = 1 ∨ x * inv y = w7 1 ∨ x * inv y = w7 7 := hs
    revert hx hs
    revert x y
    exact wheel7 (fun k => wheel7 (by revert k; decide))
  have a' := step_up _ _ _ e f a
  have b' := step_up _ _ _ f g b
  have c' := step_up _ _ _ g h c
  have d' := step_up _ _ _ h e d
  rw [c', b', a', assoc, assoc, assoc] at d'
  have := congrArg (fun u => inv (s (w3 0)) * u) d'
  simp only [← assoc, linv, left] at this
  exact absurd this (by decide)

/-! ## Two warnings about compressible fibers -/

def far : Wheel 1 := ⟨⟨1, by decide⟩⟩

theorem far_ne : far ≠ 1 := by decide

/-- Each fiber is carried into the other one, and they are not translates. This is
Example 2 in whole numbers. The pose set is not bounded. -/
def gap : Device (Wheel 1 × Int) (Wheel 1) where
  legal p := 0 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 ≠ 1)
  read p := p.1
  onto y := ⟨(y, 0), ⟨Int.le_refl 0, Or.inr (show (0 : Int) ≠ 1 by decide)⟩, rfl⟩

theorem self_act {A : Type} [Group A] (g p : A) : act g p = g * p := rfl

theorem gap_tracks (c : Nat → Wheel 1) :
    Tracks gap c (fun t => (c t * inv (c 0), if c t = c 0 then (0 : Int) else 2)) := by
  intro t p hp
  obtain ⟨⟨low, hole⟩, here⟩ := hp
  have rd : c t * inv (c 0) * p.1 = c t := by
    have : p.1 = c 0 := here
    rw [this, assoc, linv, right]
  refine ⟨⟨?_, ?_⟩, rd⟩
  · show 0 ≤ (if c t = c 0 then (0 : Int) else 2) + p.2
    split <;> omega
  · show c t * inv (c 0) * p.1 = 1 ∨ (if c t = c 0 then (0 : Int) else 2) + p.2 ≠ 1
    rw [rd]
    by_cases e : c t = c 0
    · rw [if_pos e, e]
      have : p.1 = c 0 := here
      rw [← this]
      rcases hole with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · rw [if_neg e]
      exact Or.inr (by omega)

theorem gap_not_translates (g : Wheel 1 × Int) :
    ¬ Carries g (gap.fiber 1) (gap.fiber far) := by
  intro h
  have a := (h (far, 0)).mp ⟨⟨Int.le_refl 0, Or.inr (show (0 : Int) ≠ 1 by decide)⟩, rfl⟩
  have b := h.moves (1, 0) ⟨⟨Int.le_refl 0, Or.inl rfl⟩, rfl⟩
  have c := h.moves (1, 1) ⟨⟨by decide, Or.inl rfl⟩, rfl⟩
  have a1 : 0 ≤ -g.2 + 0 := a.1.1
  have b1 : 0 ≤ g.2 + 0 := b.1.1
  have c1 : g.1 * 1 = far := c.2
  rcases c.1.2 with e | e
  · have e' : g.1 * 1 = 1 := e
    exact far_ne (c1.symm.trans e')
  · have e' : g.2 + 1 ≠ 1 := e
    omega

/-- The turning shape. Layer 0 allows two opposite notches that turn with the
reading, and every higher layer allows all notches. Raising is a control. -/
def turning : Device ((Wheel 3 × Wheel 7) × Int) (Wheel 3) where
  legal p := 0 ≤ p.2 ∧ (p.2 = 0 → quarter p.1.2 = p.1.1)
  read p := p.1.1
  onto := wheel3 (by
    intro k
    exact ⟨((⟨k⟩, ⟨⟨k.val, by omega⟩⟩), 0),
      ⟨Int.le_refl 0, fun _ => Wheel.same (Nat.mod_eq_of_lt k.isLt)⟩, rfl⟩)

def nudge {n : Nat} (x : Wheel (n+1)) : Prop :=
  x = 1 ∨ x = ⟨⟨1, by omega⟩⟩ ∨ x = ⟨⟨n+1, by omega⟩⟩

/-- Both wheels turn by at most one notch in a step. The height is free. -/
def turningStep (e : (Wheel 3 × Wheel 7) × Int) : Prop := nudge e.1.1 ∧ nudge e.1.2

theorem go_forth : ∀ y : Wheel 3, w3 1 * y = y * w3 1 := wheel3 (by decide)
theorem go_back : ∀ y : Wheel 3, w3 3 * (y * w3 1) = y := wheel3 (by decide)

/-- All fibers are translates, and neighbours are joined by one allowed step. -/
theorem turning_steps (y z : Wheel 3) (h : dialSetting.near y z) :
    ∃ e, turningStep e ∧ Carries e (turning.fiber y) (turning.fiber z) := by
  have base : ∀ (a : Wheel 3) (b : Wheel 7), quarter b = a →
      Carries (((a, b), 0) : (Wheel 3 × Wheel 7) × Int) (turning.fiber y)
        (turning.fiber (a*y)) := by
    intro a b hab q
    have shape : quarter q.1.2 = q.1.1 ↔
        quarter (inv b * q.1.2) = inv a * q.1.1 := by
      subst hab
      generalize q.1.2 = u
      generalize q.1.1 = v
      revert b u v
      exact wheel7 (fun k => wheel7 (fun l => wheel3 (by revert k l; decide)))
    have place : q.1.1 = a*y ↔ inv a * q.1.1 = y := by
      constructor
      · intro e; rw [e, ← assoc, linv, left]
      · intro e; rw [← e, ← assoc, rinv, left]
    show ((0 ≤ q.2 ∧ (q.2 = 0 → quarter q.1.2 = q.1.1)) ∧ q.1.1 = a*y) ↔
      ((0 ≤ -(0:Int) + q.2 ∧ (-(0:Int) + q.2 = 0 → quarter (inv b * q.1.2) = inv a * q.1.1)) ∧
        inv a * q.1.1 = y)
    have z0 : -(0:Int) + q.2 = q.2 := by omega
    rw [z0, place, shape]
  rcases h with h | h
  · refine ⟨((w3 1, w7 1), 0), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩, ?_⟩
    have := base (w3 1) (w7 1) rfl
    have e : w3 1 * y = z := (go_forth y).trans h.symm
    rw [e] at this
    exact this
  · refine ⟨((w3 3, w7 7), 0), ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩, ?_⟩
    have := base (w3 3) (w7 7) (by decide)
    have e : w3 3 * y = z := by rw [h]; exact go_back z
    rw [e] at this
    exact this

/-- A command that depends only on the first and the current reading. So every
hidden pose returns on every revisit. -/
def raise (c : Nat → Wheel 3) (t : Nat) : (Wheel 3 × Wheel 7) × Int :=
  ((c t * inv (c 0), 1), if c t = c 0 then 0 else 1)

theorem turning_resets (c : Nat → Wheel 3) (rc : Request dialSetting.near c) :
    Command turningStep (raise c) ∧ Tracks turning c (raise c) ∧
      ∀ t u, c t = c u → raise c t = raise c u := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show ((c 0 * inv (c 0), (1 : Wheel 7)), if c 0 = c 0 then (0 : Int) else 1) = 1
    rw [rinv, if_pos rfl]; rfl
  · intro t
    refine ⟨?_, Or.inl ?_⟩
    · show nudge (c (t+1) * inv (c 0) * inv (c t * inv (c 0)))
      have e : c (t+1) * inv (c 0) * inv (c t * inv (c 0)) = c (t+1) * inv (c t) := by
        rw [inv_mul, inv_inv, assoc, ← assoc (inv (c 0)), linv, left]
      rw [e]
      rcases rc t with h | h | h
      · rw [h, rinv]; exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rw [h]; generalize c t = y; revert y; exact wheel3 (by decide)
      · refine Or.inr (Or.inr ?_)
        rw [h]; generalize c (t+1) = y; revert y; exact wheel3 (by decide)
    · show (1 : Wheel 7) * inv 1 = 1
      rw [rinv]
  · intro t p hp
    obtain ⟨⟨low, flat⟩, here⟩ := hp
    have here' : p.1.1 = c 0 := here
    have rd : c t * inv (c 0) * p.1.1 = c t := by rw [here', assoc, linv, right]
    refine ⟨⟨?_, ?_⟩, rd⟩
    · show 0 ≤ (if c t = c 0 then (0 : Int) else 1) + p.2
      split <;> omega
    · show (if c t = c 0 then (0 : Int) else 1) + p.2 = 0 →
        quarter (1 * p.1.2) = c t * inv (c 0) * p.1.1
      rw [rd, left]
      by_cases e : c t = c 0
      · rw [if_pos e, e, ← here']
        intro z; exact flat (by omega)
      · rw [if_neg e]
        intro z; omega
  · intro t u e
    unfold raise
    rw [e]

/-- No choice of one setting for each reading moves by allowed steps and carries
the fibers onto each other. So for compressible fibers exact return does not
need the section that the reset test asks for. -/
theorem turning_no_section (s : Wheel 3 → (Wheel 3 × Wheel 7) × Int)
    (over : ∀ y, Carries (s y) (turning.fiber 1) (turning.fiber y))
    (steps : ∀ y, turningStep (s (y * w3 1) * inv (s y))) : False := by
  apply doubled_no_section (fun y => (s y).1.2)
  · intro y
    have a := (over y).moves ((1, 1), 0) ⟨⟨Int.le_refl 0, fun _ => rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Wheel 7, quarter u = y :=
      wheel3 (P := fun y => ∃ u : Wheel 7, quarter u = y)
        (fun k => ⟨⟨⟨k.val, by omega⟩⟩, Wheel.same (Nat.mod_eq_of_lt k.isLt)⟩) y
    have b := ((over y) ((y, u), 0)).mp ⟨⟨Int.le_refl 0, fun _ => hu⟩, rfl⟩
    have a1 : 0 ≤ (s y).2 + 0 := a.1.1
    have b1 : 0 ≤ -(s y).2 + 0 := b.1.1
    have a2 : (s y).2 + 0 = 0 → quarter ((s y).1.2 * 1) = (s y).1.1 * 1 := a.1.2
    have a3 : (s y).1.1 * 1 = y := a.2
    have := a2 (by omega)
    rw [right, a3] at this
    exact this
  · intro y
    exact (steps y).2

/-! ## A random shift can serve every pose separately -/

/-- Reading 1 has no slit. Over the other reading the pose x = 1 is missing. -/
def slit (n : Nat) : Device (Wheel 1 × Wheel (n+1)) (Wheel 1) where
  legal p := p.1 = 1 ∨ p.2 ≠ 1
  read p := p.1
  onto y := ⟨(y, ⟨⟨1, by omega⟩⟩), Or.inr (by
    intro h
    have := congrArg (fun x => x.at_.val) h
    exact absurd this (by show ¬ (1 = 0); decide)), rfl⟩

/-- No command works from every pose over the full fiber. -/
theorem slit_no_command (n : Nat) (g : Wheel 1 × Wheel (n+1)) :
    ¬ Moves g ((slit n).fiber 1) ((slit n).fiber far) := by
  intro h
  have a := h (1, inv g.2) ⟨Or.inl rfl, rfl⟩
  have r : g.1 * 1 = far := a.2
  rcases a.1 with e | e
  · have e' : g.1 * 1 = 1 := e
    exact far_ne (r.symm.trans e')
  · exact e (rinv g.2)

/-- Each pose is lost by exactly one of the n+2 shifts. So a uniformly random
shift, drawn after the pose is fixed, succeeds with probability 1 - 1/(n+2). -/
theorem slit_one_loss (n : Nat) (x d : Wheel (n+1)) :
    ¬ (slit n).fiber far (act ((far, d) : Wheel 1 × Wheel (n+1)) (1, x)) ↔ d = inv x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨Or.inr ?_, right far⟩
    intro e
    have e' : d * x = 1 := e
    have := congrArg (fun u => u * inv x) e'
    simp only [assoc, rinv, right, left] at this
    exact no this
  · intro e h
    subst e
    rcases h.1 with k | k
    · have k' : far * 1 = 1 := k
      rw [right] at k'
      exact far_ne k'
    · exact k (linv x)

/-! ## Arithmetic -/

theorem square_lt {a b : Int} (h : 0 ≤ a) (k : a < b) : a*a < b*b :=
  Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt k) h)
    (Int.mul_lt_mul_of_pos_right k (Int.lt_of_le_of_lt h k))

/-- Theorem 6, the legal probe. With hidden radius r/q between 1 and 2 and probe
height h = s/q below 3/2, the squared distance (r/q - h^2/3)^2 + h^2 lies strictly
between 1 and 4. Both sides are multiplied by 9 q^4. -/
theorem probe_legal {q r s : Int} (lo : q < r) (hi : r < 2*q) (s0 : 0 < s) (s1 : 2*s < 3*q) :
    9*((q*q)*(q*q)) < (3*(r*q) - s*s)*(3*(r*q) - s*s) + 9*((s*s)*(q*q)) ∧
    (3*(r*q) - s*s)*(3*(r*q) - s*s) + 9*((s*s)*(q*q)) < 36*((q*q)*(q*q)) := by
  have q0 : 0 < q := by omega
  have a : q*q < r*q := Int.mul_lt_mul_of_pos_right lo q0
  have b : r*q < 2*(q*q) := by
    have := Int.mul_lt_mul_of_pos_right hi q0
    rw [Int.mul_assoc] at this
    exact this
  have c := square_lt (a := 2*s) (b := 3*q) (by omega) s1
  have c' : 4*(s*s) < 9*(q*q) := by
    have e : 2*s*(2*s) = 4*(s*s) := by
      rw [Int.mul_assoc, Int.mul_left_comm s 2 s, ← Int.mul_assoc]; rfl
    have f : 3*q*(3*q) = 9*(q*q) := by
      rw [Int.mul_assoc, Int.mul_left_comm q 3 q, ← Int.mul_assoc]; rfl
    rw [e, f] at c; exact c
  have S0 : 0 < s*s := Int.mul_pos s0 s0
  generalize q*q = Q at *
  generalize s*s = S at *
  generalize r*q = A at *
  have low := square_lt (a := 3*Q - S) (b := 3*A - S) (by omega) (by omega)
  have high := square_lt (a := 3*A - S) (b := 6*Q - S) (by omega) (by omega)
  have l : (3*Q - S)*(3*Q - S) = 9*(Q*Q) - 6*(S*Q) + S*S := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm Q, Int.mul_left_comm S,
      Int.mul_comm Q S]
    omega
  have h : (6*Q - S)*(6*Q - S) = 36*(Q*Q) - 12*(S*Q) + S*S := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm Q, Int.mul_left_comm S,
      Int.mul_comm Q S]
    omega
  have SQ : 0 < S*Q := Int.mul_pos S0 (by omega)
  have SS : 0 < S*S := Int.mul_pos S0 S0
  have SSQ : S*S < 3*(S*Q) := by
    have := Int.mul_lt_mul_of_pos_left (show S < 3*Q by omega) S0
    rw [Int.mul_left_comm] at this
    exact this
  rw [l] at low
  rw [h] at high
  constructor <;> omega

/-- Theorem 6, the bound without feedback. If one shift (u,v) brings two hidden
radii r < r' within slope a/b of the vertical, their distance is at most 2av/b. -/
theorem radii_spread {a b r r' u v : Int} (one : b*(r'+u) ≤ a*v) (two : -(b*(r+u)) ≤ a*v) :
    b*(r'-r) ≤ 2*(a*v) := by
  have e : b*(r'-r) = b*(r'+u) - b*(r+u) := by rw [← Int.mul_sub]; congr 1; omega
  omega

/-- The Heisenberg reading. At the base point (C,S,0) the fiber shift (u,v,0)
gives x = C+u, y = S+v and twice the height z = Cv - Su = Cy - Sx. -/
theorem heisenberg_height (C S u v : Int) :
    C*v - S*u = C*(S+v) - S*(C+u) := by
  simp only [Int.mul_add, Int.mul_comm S C]
  omega

/-- The bracket of the group of maps p -> λp+v: (a,u),(b,v) gives (0, av-bu). -/
def scaleBracket {n : Nat} (x y : Int × (Fin n → Int)) : Int × (Fin n → Int) :=
  (0, fun i => x.1 * y.2 i - y.1 * x.2 i)

/-- It always lies in the span of the two elements. -/
theorem scale_span {n : Nat} (x y : Int × (Fin n → Int)) :
    scaleBracket x y = (x.1*y.1 - y.1*x.1, fun i => x.1*(y.2 i) - y.1*(x.2 i)) := by
  unfold scaleBracket
  rw [Int.mul_comm x.1 y.1, Int.sub_self]

/-- An alternating pairing, here the last coordinate of a bracket, along the small
circle C x + S y with velocity -S x + C y: it is (C^2+S^2) times its value on x, y. -/
theorem circle_twist (C S w : Int) : (C*C - S*(-S))*w = (C*C + S*S)*w := by
  rw [Int.mul_neg, Int.sub_neg]

/-- The tube of Theorem 4 has the dimension of the group. Twice dim SE(d+e) is
2(d+e) + (d+e)(d+e-1), and twice dim SO(k) is k(k-1). -/
theorem tube_dimension (d e : Int) :
    2*(d+e) + (d+e)*(d+e-1) = d*(d-1) + e*(e-1) + 2*(d + (e + d*e)) := by
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_comm e d]
  omega

/-! Euler characteristics -/

/-- Closed connected surfaces: g handles, or k+1 crosscaps. -/
inductive Surface
  | handles (g : Nat)
  | crosscaps (k : Nat)

def Surface.euler : Surface → Int
  | handles g => 2 - 2*g
  | crosscaps k => 2 - (k+1)

def Surface.orientable : Surface → Prop
  | handles _ => True
  | crosscaps _ => False

/-- Only the torus is orientable with Euler characteristic zero. -/
theorem only_torus (s : Surface) (o : s.orientable) (e : s.euler = 0) : s = .handles 1 := by
  cases s with
  | handles g =>
    have : g = 1 := by
      have e' : 2 - 2*(g : Int) = 0 := e
      omega
    rw [this]
  | crosscaps k => exact o.elim

/-- The alternating sum of a list of Betti numbers. -/
def euler : List Nat → Int
  | [] => 0
  | b :: l => b - euler l

/-- One class in degree 0 and one in every k-th degree after it, m times. -/
def projective (k : Nat) : Nat → List Nat
  | 0 => [1]
  | m+1 => 1 :: (List.replicate (k-1) 0 ++ projective k m)

theorem euler_zeros (n : Nat) (l : List Nat) :
    euler (List.replicate (2*n) 0 ++ l) = euler l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1) = 2*n+1+1 := by omega
    rw [e, List.replicate_succ, List.replicate_succ]
    show ((0 : Nat) : Int) - (((0 : Nat) : Int) - euler (List.replicate (2*n) 0 ++ l)) = euler l
    rw [ih]
    omega

/-- With classes only in multiples of an even degree the sum is m+1. The sphere
of dimension k is the case m = 1, the quaternionic projective spaces are k = 4
and the Cayley plane is k = 8, m = 2. -/
theorem euler_projective (j m : Nat) : euler (projective (2*j+2) m) = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 2*j+2-1 = 2*j+1 := by omega
    unfold projective
    rw [e, List.replicate_succ]
    show ((1 : Nat) : Int) - (((0 : Nat) : Int) -
      euler (List.replicate (2*j) 0 ++ projective (2*j+2) m)) = ((m+1 : Nat) : Int) + 1
    rw [euler_zeros, ih]
    omega

/-- Their second Betti number is zero once the degree is at least four. -/
theorem no_second (k m : Nat) (h : 4 ≤ k) : (projective k m)[2]?.getD 0 = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    obtain ⟨i, hi⟩ : ∃ i, k - 1 = i+1+1 := ⟨k-3, by omega⟩
    unfold projective
    rw [hi, List.replicate_succ, List.replicate_succ]
    simp

/-- The numbers used in Theorem 3: Euler characteristic not zero, b_2 zero. -/
theorem excluded_numbers (j m : Nat) :
    euler (projective (2*j+4) m) ≠ 0 ∧ (projective (2*j+4) m)[2]?.getD 0 = 0 := by
  refine ⟨?_, no_second _ _ (by omega)⟩
  have := euler_projective (j+1) m
  have e : 2*(j+1)+2 = 2*j+4 := by omega
  rw [e] at this
  rw [this]
  omega

end FiberTracking

#print axioms FiberTracking.tracking_criterion
#print axioms FiberTracking.always_onto
#print axioms FiberTracking.onto_from_returns
#print axioms FiberTracking.finite_incompressible
#print axioms FiberTracking.onto_of_finite_order
#print axioms FiberTracking.doubled_moves_on
#print axioms FiberTracking.radii_spread
#print axioms FiberTracking.heisenberg_height
#print axioms FiberTracking.scale_span
#print axioms FiberTracking.tube_dimension
#print axioms FiberTracking.feedback_no_gain
#print axioms FiberTracking.pull_carries
#print axioms FiberTracking.pull_tracks
#print axioms FiberTracking.no_fixed_reading
#print axioms FiberTracking.common_model
#print axioms FiberTracking.return_gives_setting
#print axioms FiberTracking.doubled_tracks
#print axioms FiberTracking.doubled_no_section
#print axioms FiberTracking.gap_tracks
#print axioms FiberTracking.gap_not_translates
#print axioms FiberTracking.turning_steps
#print axioms FiberTracking.turning_resets
#print axioms FiberTracking.turning_no_section
#print axioms FiberTracking.slit_no_command
#print axioms FiberTracking.slit_one_loss
#print axioms FiberTracking.probe_legal
#print axioms FiberTracking.only_torus
#print axioms FiberTracking.excluded_numbers
