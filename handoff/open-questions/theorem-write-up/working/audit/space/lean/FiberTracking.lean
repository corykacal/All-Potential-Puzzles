-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
prelude
import Init

/-!
One command from every hidden pose: the finite and algebraic parts of
research/universal/tracking_fibers.md and of its second reading.

A device is a set of legal poses with a reading. Controls are the elements of
a group G that acts on the poses. Time is discrete: a request is a walk in a
graph on the readings and a command is a walk in G, started at 1, whose single
steps are taken from a prescribed set. "Carries g A B" means g A = B and
"Moves g A B" means that g A is contained in B.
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

end FiberTracking
