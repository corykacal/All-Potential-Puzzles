prelude
import Init

/-!
How many independent resources are forced by connectivity observations?
A bottom level is adjoined to the tested grades. Budget coordinates can
use any totally preordered scale. The upper bound is an explicit budget
table with only zero and one entries and independent connecting edges.
The continuous realization of these observations remains external.
-/

namespace ResourceDimension

universe u v w z

variable {P : Type u} {X : Type v} {J : Type w} {D : Type z} [LE D]
variable {n m : Nat}

structure Pre (R : P → P → Prop) : Prop where
  refl : ∀ p, R p p
  trans : ∀ {p q r}, R p q → R q r → R p r

structure Scale (D : Type z) [LE D] : Prop where
  refl : ∀ a : D, a ≤ a
  trans : ∀ {a b c : D}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : D, a ≤ b ∨ b ≤ a

theorem nat_scale : Scale Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  total := Nat.le_total

def Below (a b : J → D) := ∀ j, a j ≤ b j

/-- Forcing comparisons is a statement about inclusions of positive
    observation sets. Mere separation of distinct grades is weaker. -/
def Detects (R : P → P → Prop) (probe : X → P → Prop) : Prop :=
  ∀ p q, (∀ x, probe x p → probe x q) → R p q

def Embeds (R : P → P → Prop) (B : P → J → D) : Prop :=
  ∀ p q, R p q ↔ Below (B p) (B q)

/-- A test uses one fixed pair of endpoints at every budget. -/
structure Measures (probe : X → P → Prop) (B : P → J → D) where
  connected : X → (J → D) → Prop
  persists : ∀ x a b, Below a b → connected x a → connected x b
  correct : ∀ x p, connected x (B p) ↔ probe x p

theorem reflection {R : P → P → Prop} {probe : X → P → Prop} {B : P → J → D}
    (detect : Detects R probe) (M : Measures probe B) {p q : P}
    (le : Below (B p) (B q)) : R p q := by
  apply detect p q
  intro x hit
  exact (M.correct x q).mp (M.persists x _ _ le ((M.correct x p).mpr hit))

theorem forced_embedding {R : P → P → Prop} {probe : X → P → Prop}
    {B : P → J → D} (detect : Detects R probe) (M : Measures probe B)
    (respects : ∀ p q, R p q → Below (B p) (B q)) : Embeds R B :=
  fun p q => ⟨respects p q,reflection detect M⟩

/-- none is the common bottom. At some p, the x test is positive iff
    R x p. At the bottom all tests are negative. -/
def Level (R : P → P → Prop) : Option P → Option P → Prop
  | none, _ => True
  | some _, none => False
  | some x, some p => R x p

def Principal (R : P → P → Prop) (x : P) (p : Option P) :=
  Level R (some x) p

theorem level_pre {R : P → P → Prop} (ord : Pre R) : Pre (Level R) := by
  constructor
  · intro p
    cases p with
    | none => trivial
    | some p => exact ord.refl p
  · intro p q r h k
    cases p <;> cases q <;> cases r <;> simp only [Level] at *
    all_goals first | trivial | contradiction | exact ord.trans h k

theorem principal_detects {R : P → P → Prop} (ord : Pre R) :
    Detects (Level R) (Principal R) := by
  intro p q implies
  cases p with
  | none => trivial
  | some x => exact implies x (ord.refl x)

theorem principal_embedding {R : P → P → Prop} (ord : Pre R)
    {B : Option P → J → D} (M : Measures (Principal R) B)
    (respects : ∀ p q, Level R p q → Below (B p) (B q)) :
    Embeds (Level R) B :=
  forced_embedding (principal_detects ord) M respects

/-- Transitive closure of legal steps, with waiting allowed. -/
inductive Walk {V : Type u} (edge : V → V → Prop) : V → V → Prop where
  | stay (a : V) : Walk edge a a
  | step {a b c : V} : Walk edge a b → edge b c → Walk edge a c

theorem walk_mono {V : Type u} {E F : V → V → Prop}
    (inc : ∀ a b, E a b → F a b) {a b : V} (w : Walk E a b) : Walk F a b := by
  induction w with
  | stay => exact .stay _
  | step _ hit ih => exact .step ih (inc _ _ hit)

def Edge (active : X → Prop) (a b : X × Bool) : Prop :=
  a.1 = b.1 ∧ (a.2 = b.2 ∨ active a.1)

theorem edge_trans {active : X → Prop} {a b c : X × Bool}
    (ab : Edge active a b) (bc : Edge active b c) : Edge active a c := by
  refine ⟨ab.1.trans bc.1,?_⟩
  cases ab.2 with
  | inr hit => exact Or.inr hit
  | inl same =>
    cases bc.2 with
    | inl eq => exact Or.inl (same.trans eq)
    | inr hit => exact Or.inr (ab.1.symm ▸ hit)

theorem walk_pair {active : X → Prop} {a b : X × Bool}
    (w : Walk (Edge active) a b) : Edge active a b := by
  induction w with
  | stay => exact ⟨rfl,Or.inl rfl⟩
  | step _ hit ih => exact edge_trans ih hit

theorem connected_iff (active : X → Prop) (x : X) :
    Walk (Edge active) (x,false) (x,true) ↔ active x := by
  constructor
  · intro w
    exact (walk_pair w).2.resolve_left (by simp)
  · intro h
    exact .step (.stay _) ⟨rfl,Or.inr h⟩

/-- Every embedding realizes the observations by a fixed graph of
    disjoint test pairs. Pair x receives the threshold B(some x). -/
def pair_model {R : P → P → Prop} {B : Option P → J → D}
    (scale : Scale D) (embed : Embeds (Level R) B) :
    Measures (Principal R) B where
  connected x b := Walk (Edge (fun y => Below (B (some y)) b)) (x,false) (x,true)
  persists := by
    intro x a b le w
    apply walk_mono _ w
    intro i k e
    exact ⟨e.1,e.2.imp id (fun h r => scale.trans (h r) (le r))⟩
  correct := by
    intro x p
    dsimp only
    rw [connected_iff]
    exact (embed _ _).symm

/-- The standard example on two antichains. -/
inductive S (n : Nat) where
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq

open S

def standard : S n → S n → Prop
  | a i, a j => i = j
  | b i, b j => i = j
  | a i, b j => i ≠ j
  | b _, a _ => False

theorem standard_pre (n : Nat) : Pre (@standard n) := by
  constructor
  · intro p
    cases p <;> rfl
  · intro p q r h k
    cases p <;> cases q <;> cases r <;> simp only [standard] at * <;> simp_all

/-- Assigning each demand a nonempty class of witnesses, with disjoint
    classes for different demands, requires at least as many witnesses. -/
theorem count (R : Fin n → Fin m → Prop)
    (has : ∀ i, ∃ r, R i r)
    (exclusive : ∀ i j r, i ≠ j → R i r → R j r → False) : n ≤ m := by
  have enough : ∀ k, k ≤ n → ∀ xs : List Nat,
      (∀ i : Fin n, i.val < k → ∀ r : Fin m, R i r → r.val ∈ xs) →
      k ≤ xs.length := by
    intro k
    induction k with
    | zero => intro _ xs _; exact Nat.zero_le _
    | succ k ih =>
      intro h xs covered
      let j : Fin n := ⟨k,h⟩
      obtain ⟨r,win⟩ := has j
      have mem : r.val ∈ xs := covered j (Nat.lt_succ_self k) r win
      have rest : k ≤ (xs.erase r.val).length := by
        apply ih (by omega)
        intro i hi s hs
        have distinct : s.val ≠ r.val := by
          intro eq
          have ne : i ≠ j := fun e =>
            Nat.lt_irrefl k (by rw [e] at hi; exact hi)
          exact exclusive i j r ne ((Fin.ext eq : s = r) ▸ hs) win
        exact (List.mem_erase_of_ne distinct).mpr (covered i (by omega) s hs)
      rw [List.length_erase_of_mem mem] at rest
      have pos := List.length_pos_of_mem mem
      omega
  have bound := enough n (Nat.le_refl _) (List.range m)
    (fun _ _ r _ => List.mem_range.mpr r.isLt)
  rw [List.length_range] at bound
  exact bound

theorem dimension_lower (scale : Scale D) {B : Option (S n) → Fin m → D}
    (embed : Embeds (Level standard) B) : n ≤ m := by
  apply count (fun i r => ¬ B (some (a i)) r ≤ B (some (b i)) r)
  · intro i
    apply Classical.not_forall.mp
    intro all
    exact ((embed (some (a i)) (some (b i))).mpr all) rfl
  · intro i j r diff first second
    have ij := (embed (some (a i)) (some (b j))).mp diff r
    have ji := (embed (some (a j)) (some (b i))).mp (Ne.symm diff) r
    cases scale.total (B (some (a i)) r) (B (some (a j)) r) with
    | inl le => exact first (scale.trans le ji)
    | inr le => exact second (scale.trans le ij)

theorem resource_lower (scale : Scale D) {B : Option (S n) → Fin m → D}
    (M : Measures (Principal standard) B)
    (respects : ∀ p q, Level standard p q → Below (B p) (B q)) : n ≤ m :=
  dimension_lower scale (principal_embedding (standard_pre n) M respects)

private theorem different (k : Nat) (h : k < n) {i : Fin n} (ne : i.val ≠ k) :
    (⟨k,h⟩ : Fin n) ≠ i := fun eq => ne (congrArg Fin.val eq.symm)

theorem third (h : 3 ≤ n) (i j : Fin n) :
    ∃ t : Fin n, t ≠ i ∧ t ≠ j := by
  by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩
  by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩
  exact ⟨⟨2,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩

/-- Singletons below, their complements above, and empty at bottom. -/
def bits : Option (S n) → Fin n → Nat
  | none, _ => 0
  | some (a i), t => if t = i then 1 else 0
  | some (b i), t => if t = i then 0 else 1

theorem bit_values (p : Option (S n)) (t : Fin n) : bits p t = 0 ∨ bits p t = 1 := by
  cases p with
  | none => exact Or.inl rfl
  | some p => cases p <;> simp only [bits] <;> split <;> simp

theorem bits_preserve {p q : Option (S n)} (h : Level standard p q) :
    Below (bits p) (bits q) := by
  intro t
  cases p with
  | none => exact Nat.zero_le _
  | some p =>
    cases q with
    | none => contradiction
    | some q =>
      cases p with
      | a i =>
        cases q with
        | a j =>
          have eq : i = j := h
          subst j
          exact Nat.le_refl _
        | b j =>
          have diff : i ≠ j := h
          by_cases same : t = i
          · subst t
            simp [bits,diff]
          · simp [bits,same]
      | b i =>
        cases q with
        | a j => contradiction
        | b j =>
          have eq : i = j := h
          subst j
          exact Nat.le_refl _

theorem bits_embed (h : 3 ≤ n) : Embeds (Level standard) (@bits n) := by
  intro p q
  refine ⟨bits_preserve,?_⟩
  intro le
  cases p with
  | none => trivial
  | some p =>
    cases p with
    | a i =>
      have high := le i
      cases q with
      | none => simp [bits] at high
      | some q =>
        cases q with
        | a j =>
          change i = j
          by_cases e : i = j
          · exact e
          · simp [bits,e] at high
        | b j =>
          change i ≠ j
          intro e
          subst j
          simp [bits] at high
    | b i =>
      cases q with
      | none =>
        obtain ⟨t,a,_⟩ := third h i i
        have impossible := le t
        simp [bits,a] at impossible
      | some q =>
        cases q with
        | a j =>
          obtain ⟨t,a,b⟩ := third h i j
          have impossible := le t
          simp [bits,a,b] at impossible
        | b j =>
          change i = j
          by_cases e : j = i
          · exact e.symm
          · have impossible := le j
            simp [bits,e] at impossible

def padded (p : Option (S n)) (t : Fin m) : Nat :=
  if h : t.val < n then bits p ⟨t.val,h⟩ else 0

theorem padded_embed (h : 3 ≤ n) (many : n ≤ m) :
    Embeds (Level standard) (padded (n := n) (m := m)) := by
  intro p q
  constructor
  · intro le t
    unfold padded
    split
    next small => exact bits_preserve le ⟨t.val,small⟩
    next _ => exact Nat.le_refl _
  · intro le
    apply (bits_embed h p q).mpr
    intro t
    have step := le ⟨t.val,Nat.lt_of_lt_of_le t.isLt many⟩
    simpa [padded,t.isLt] using step

theorem sharp (n m : Nat) (h : 3 ≤ n) :
    (∃ B : Option (S n) → Fin m → Nat,
      (∀ p q, Level standard p q → Below (B p) (B q)) ∧
      Nonempty (Measures (Principal standard) B)) ↔ n ≤ m := by
  constructor
  · intro e
    obtain ⟨B,respects,⟨M⟩⟩ := e
    exact resource_lower nat_scale M respects
  · intro many
    have emb := padded_embed h many
    exact ⟨padded,fun p q => (emb p q).mp,⟨pair_model nat_scale emb⟩⟩

section Terminals

variable {V : Type w}

structure Partition (E : V → V → Prop) : Prop where
  refl : ∀ x, E x x
  trans : ∀ {x y z}, E x y → E y z → E x z
  symm : ∀ {x y}, E x y → E y x

/-- The first k partitions each have a pair separated there but
    identified by every other one of those k partitions. -/
def Witnesses (E : Fin n → V → V → Prop) (k : Nat) (xs : List V) :=
  ∀ i : Fin n, i.val < k → ∃ x ∈ xs, ∃ y ∈ xs,
    ¬ E i x y ∧ ∀ j : Fin n, j.val < k → j ≠ i → E j x y

/-- Contract the last witness edge. Every earlier partition already
    identifies its endpoints, so every earlier witness survives. -/
theorem terminal_count [DecidableEq V] (E : Fin n → V → V → Prop)
    (equiv : ∀ i, Partition (E i)) (k : Nat) (small : k ≤ n)
    (xs : List V) (nonempty : 0 < xs.length) (w : Witnesses E k xs) :
    k + 1 ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact nonempty
  | succ k ih =>
    let last : Fin n := ⟨k,small⟩
    obtain ⟨u,hu,v,hv,apart,agree⟩ := w last (Nat.lt_succ_self _)
    have vu : v ≠ u := by
      intro e
      subst v
      exact apart ((equiv last).refl u)
    have stays : v ∈ xs.erase u := (List.mem_erase_of_ne vu).mpr hv
    have replace : ∀ x ∈ xs, ∃ z ∈ xs.erase u, ∀ j : Fin n, j.val < k → E j x z := by
      intro x mem
      by_cases e : x = u
      · subst x
        refine ⟨v,stays,?_⟩
        intro j before
        exact agree j (by omega) (fun e => Nat.lt_irrefl k (by rw [e] at before; exact before))
      · exact ⟨x,(List.mem_erase_of_ne e).mpr mem,fun j _ => (equiv j).refl x⟩
    have rest : Witnesses E k (xs.erase u) := by
      intro i hi
      obtain ⟨x,hx,y,hy,diff,other⟩ := w i (by omega)
      obtain ⟨s,hs,es⟩ := replace x hx
      obtain ⟨t,ht,et⟩ := replace y hy
      refine ⟨s,hs,t,ht,?_,?_⟩
      · intro joined
        exact diff ((equiv i).trans (es i hi)
          ((equiv i).trans joined ((equiv i).symm (et i hi))))
      · intro j hj ne
        exact (equiv j).trans ((equiv j).symm (es j hj))
          ((equiv j).trans (other j (by omega) ne) (et j hj))
    have bound := ih (by omega) (xs.erase u) (List.length_pos_of_mem stays) rest
    rw [List.length_erase_of_mem hu] at bound
    omega

/-- Equivalence relations on the same terminals at every level.
    Inclusion of their pairs must recover the level comparisons. -/
structure TerminalSystem (n : Nat) (V : Type w) where
  same : Option (S n) → V → V → Prop
  partitions : ∀ p, Partition (same p)
  order : ∀ p q, Level standard p q ↔ ∀ x y, same p x y → same q x y

theorem terminal_witnesses (M : TerminalSystem n V) (xs : List V)
    (all : ∀ x, x ∈ xs) :
    Witnesses (fun i => M.same (some (b i))) n xs := by
  intro i _
  have missing : ¬ ∀ x y, M.same (some (a i)) x y → M.same (some (b i)) x y := by
    intro inc
    exact ((M.order (some (a i)) (some (b i))).mpr inc) rfl
  obtain ⟨x,lost⟩ := Classical.not_forall.mp missing
  obtain ⟨y,bad⟩ := Classical.not_forall.mp lost
  have joined : M.same (some (a i)) x y := by
    apply Classical.byContradiction
    exact fun no => bad (fun h => False.elim (no h))
  exact ⟨x,all x,y,all y,fun eq => bad (fun _ => eq),
    fun j _ ne => (M.order (some (a i)) (some (b j))).mp (Ne.symm ne) x y joined⟩

theorem terminal_lower [DecidableEq V] (M : TerminalSystem n V) (pos : 0 < n)
    (xs : List V) (all : ∀ x, x ∈ xs) : n + 1 ≤ xs.length := by
  have w := terminal_witnesses M xs all
  obtain ⟨x,hx,_⟩ := w ⟨0,pos⟩ pos
  exact terminal_count _ (fun i => M.partitions (some (b i))) n (Nat.le_refl _)
    xs (List.length_pos_of_mem hx) w

/-- For the matching upper bound the terminals are a hub (none) and
    n leaves (some i). A leaf joins the hub when coordinate i is one. -/
def lit (budget : Fin n → Nat) : Option (Fin n) → Prop
  | none => True
  | some i => 1 ≤ budget i

def together (budget : Fin n → Nat) (x y : Option (Fin n)) :=
  x = y ∨ (lit budget x ∧ lit budget y)

theorem together_partition (budget : Fin n → Nat) : Partition (together budget) := by
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y z h k
    cases h with
    | inl eq => subst x; exact k
    | inr h =>
      cases k with
      | inl eq => subst z; exact Or.inr h
      | inr k => exact Or.inr ⟨h.1,k.2⟩
  · intro x y h
    exact h.elim (fun e => Or.inl e.symm) (fun both => Or.inr both.symm)

def Spoke (budget : Fin n → Nat) (x y : Option (Fin n)) :=
  (x = none ∨ y = none) ∧ lit budget x ∧ lit budget y

theorem spoke_iff {budget : Fin n → Nat} {x y : Option (Fin n)} :
    Walk (Spoke budget) x y ↔ together budget x y := by
  constructor
  · intro w
    induction w with
    | stay => exact Or.inl rfl
    | step _ edge prior =>
      exact (together_partition budget).trans prior (Or.inr edge.2)
  · intro h
    cases h with
    | inl eq => subst y; exact .stay _
    | inr both =>
      have first : Spoke budget x none := ⟨Or.inr rfl,both.1,True.intro⟩
      have last : Spoke budget none y := ⟨Or.inl rfl,True.intro,both.2⟩
      exact .step (.step (.stay x) first) last

theorem lit_mono {p q : Fin n → Nat} (below : Below p q)
    (x : Option (Fin n)) (on : lit p x) : lit q x := by
  cases x with
  | none => trivial
  | some i => exact Nat.le_trans on (below i)

theorem spoke_mono {p q : Fin n → Nat} (below : Below p q)
    {x y : Option (Fin n)} (path : Walk (Spoke p) x y) : Walk (Spoke q) x y := by
  apply walk_mono _ path
  intro i j e
  exact ⟨e.1,lit_mono below _ e.2.1,lit_mono below _ e.2.2⟩

def star (h : 3 ≤ n) : TerminalSystem n (Option (Fin n)) where
  same p := together (bits p)
  partitions p := together_partition _
  order := by
    intro p q
    constructor
    · intro le x y eq
      have step := bits_preserve le
      exact eq.imp id (fun both => ⟨lit_mono step _ both.1,lit_mono step _ both.2⟩)
    · intro inc
      apply (bits_embed h p q).mpr
      intro i
      cases bit_values p i with
      | inl off => rw [off]; exact Nat.zero_le _
      | inr on =>
        have lit_i : lit (bits p) (some i) := Nat.le_of_eq on.symm
        have joined := inc none (some i) (Or.inr ⟨True.intro,lit_i⟩)
        rw [on]
        exact (joined.resolve_left (by simp)).2

/-- All vertices of the hub-and-leaf graph, listed once each. -/
def leafList (n : Nat) : List (Fin n) :=
  (List.range n).pmap (P := fun i => i < n) (fun i h => ⟨i,h⟩)
    (fun _ mem => List.mem_range.mp mem)

def inventory (n : Nat) : List (Option (Fin n)) := none :: (leafList n).map some

theorem inventory_all (x : Option (Fin n)) : x ∈ inventory n := by
  cases x with
  | none => exact List.mem_cons.mpr (Or.inl rfl)
  | some i =>
    have hit : i ∈ leafList n :=
      List.mem_pmap.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,hit,rfl⟩))

theorem inventory_length (n : Nat) : (inventory n).length = n+1 := by
  simp [inventory,leafList]

structure Within (n m : Nat) where
  V : Type
  dec : DecidableEq V
  system : TerminalSystem n V
  terminals : List V
  all : ∀ x, x ∈ terminals
  cap : terminals.length ≤ m

theorem terminal_sharp (n m : Nat) (h : 3 ≤ n) :
    Nonempty (Within n m) ↔ n+1 ≤ m := by
  constructor
  · intro w
    obtain ⟨T⟩ := w
    let _ : DecidableEq T.V := T.dec
    exact Nat.le_trans (terminal_lower T.system (by omega) T.terminals T.all) T.cap
  · intro many
    exact ⟨⟨Option (Fin n),inferInstance,star h,inventory n,inventory_all,
      by rw [inventory_length]; exact many⟩⟩

end Terminals


section Dedicated

variable {V : Type w}

/-- Stronger requirement. Each grade has its own single pair,
    observed exactly at that grade and its successors. -/
def Dedicated (M : TerminalSystem n V) :=
  ∀ s : S n, ∃ x y, ∀ q : Option (S n), M.same q x y ↔ Principal standard s q

/-- Contract witness edges outside the first three partitions.
    Every original terminal has a surviving representative agreeing in
    those three, and the number of deletions is exact. -/
theorem compress [DecidableEq V] (E : Fin n → V → V → Prop)
    (equiv : ∀ i, Partition (E i)) {k : Nat} (hi : k ≤ n) (lo : 3 ≤ k)
    {xs : List V} (w : Witnesses E k xs) :
    ∃ ys : List V, ys.length + k = xs.length + 3 ∧
      ∀ x ∈ xs, ∃ y ∈ ys, ∀ r : Fin n, r.val < 3 → E r x y := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    by_cases small : k < 3
    · exact ⟨xs,by omega,fun x hx => ⟨x,hx,fun r _ => (equiv r).refl _⟩⟩
    let last : Fin n := ⟨k,hi⟩
    obtain ⟨u,hu,v,hv,apart,agree⟩ := w last (Nat.lt_succ_self _)
    have vu : v ≠ u := by
      intro e
      subst v
      exact apart ((equiv last).refl u)
    have stays : v ∈ xs.erase u := (List.mem_erase_of_ne vu).mpr hv
    have replace : ∀ x ∈ xs, ∃ z ∈ xs.erase u, ∀ j : Fin n, j.val < k → E j x z := by
      intro x mem
      by_cases e : x = u
      · subst x
        refine ⟨v,stays,?_⟩
        intro j before
        exact agree j (by omega) (fun e => Nat.lt_irrefl k (by rw [e] at before; exact before))
      · exact ⟨x,(List.mem_erase_of_ne e).mpr mem,fun j _ => (equiv j).refl x⟩
    have rest : Witnesses E k (xs.erase u) := by
      intro i ii
      obtain ⟨x,hx,y,hy,diff,other⟩ := w i (by omega)
      obtain ⟨s,hs,es⟩ := replace x hx
      obtain ⟨t,ht,et⟩ := replace y hy
      refine ⟨s,hs,t,ht,?_,?_⟩
      · intro joined
        exact diff ((equiv i).trans (es i ii)
          ((equiv i).trans joined ((equiv i).symm (et i ii))))
      · intro j hj ne
        exact (equiv j).trans ((equiv j).symm (es j hj))
          ((equiv j).trans (other j (by omega) ne) (et j hj))
    obtain ⟨ys,len,keep⟩ := ih (by omega) (by omega) rest
    refine ⟨ys,?_,?_⟩
    · rw [List.length_erase_of_mem hu] at len
      have pos := List.length_pos_of_mem hu
      omega
    · intro x hx
      obtain ⟨z,hz,hxz⟩ := replace x hx
      obtain ⟨y,hy,hzy⟩ := keep z hz
      exact ⟨y,hy,fun i ii => (equiv i).trans (hxz i (by omega)) (hzy i ii)⟩

def pairCodes (f : V → V → Nat) : List V → List Nat
  | [] => []
  | x :: xs => xs.map (f x) ++ pairCodes f xs

theorem pair_hit {x y : V} {xs : List V} {f : V → V → Nat} (sym : ∀ a b, f a b = f b a)
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : f x y ∈ pairCodes f xs := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [pairCodes,List.mem_append]
    cases List.mem_cons.mp hx with
    | inl eq =>
      subst z
      exact Or.inl (List.mem_map.mpr ⟨y,(List.mem_cons.mp hy).resolve_left (Ne.symm ne),rfl⟩)
    | inr x' =>
      cases List.mem_cons.mp hy with
      | inl eq => subst z; exact Or.inl (List.mem_map.mpr ⟨x,x',sym _ _⟩)
      | inr y' => exact Or.inr (ih x' y')

theorem pair_bound (f : V → V → Nat) {xs : List V} (h : xs.length ≤ 4) :
    (pairCodes f xs).length ≤ 6 := by
  cases xs with
  | nil => simp [pairCodes]
  | cons a xs =>
    cases xs with
    | nil => simp [pairCodes]
    | cons b xs =>
      cases xs with
      | nil => simp [pairCodes]
      | cons c xs =>
        cases xs with
        | nil => simp [pairCodes]
        | cons d xs =>
          cases xs with
          | nil => simp [pairCodes]
          | cons e xs => simp at h

noncomputable def sig3 (h : 4 ≤ n) (E : Fin n → Prop) : Nat := by
  have z : 0 < n := by omega
  have o : 1 < n := by omega
  have t : 2 < n := by omega
  let _ := Classical.propDecidable
  exact (if E ⟨0,z⟩ then 0 else 1) +
    (if E ⟨1,o⟩ then 0 else 2) + (if E ⟨2,t⟩ then 0 else 4)

theorem sig_congr {h : 4 ≤ n} {E F : Fin n → Prop}
    (eq : ∀ i : Fin n, i.val < 3 → (E i ↔ F i)) : sig3 h E = sig3 h F := by
  have a := eq ⟨0,by omega⟩ (by simp)
  have b := eq ⟨1,by omega⟩ (by simp)
  have c := eq ⟨2,by omega⟩ (by simp)
  simp [sig3]
  rw [propext a,propext b,propext c]

theorem patterns (h : 4 ≤ n) (t : Nat) (lt : t < 7) :
    ∃ s : S n, sig3 h (fun i => standard s (b i)) = t+1 := by
  have cases7 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases cases7 with e|e|e|e|e|e|e
  · exact ⟨a ⟨0,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨a ⟨1,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨b ⟨2,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨a ⟨2,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨b ⟨1,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨b ⟨0,by omega⟩,by simp [sig3,standard,e]⟩
  · exact ⟨b ⟨3,by omega⟩,by simp [sig3,standard,e]⟩


theorem covered (k : Nat) (xs : List Nat) (all : ∀ j < k, j ∈ xs) :
    k ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hit := all k (Nat.lt_succ_self _)
    have rest := ih (xs.erase k) (fun j lt =>
      (List.mem_erase_of_ne (Nat.ne_of_lt lt)).mpr (all j (by omega)))
    rw [List.length_erase_of_mem hit] at rest
    have pos := List.length_pos_of_mem hit
    omega

theorem dedicated_lower [DecidableEq V] (h : 4 ≤ n) {M : TerminalSystem n V}
    (ded : Dedicated M) (xs : List V) (all : ∀ x, x ∈ xs) : n+2 ≤ xs.length := by
  let E := fun i => M.same (some (b i))
  have eq : ∀ i, Partition (E i) := fun i => M.partitions _
  obtain ⟨ys,len,rep⟩ := compress E eq (Nat.le_refl n) (by omega)
    (terminal_witnesses M xs all)
  let f := fun x y => sig3 h (fun i => E i x y)
  have sym : ∀ x y, f x y = f y x :=
    fun x y => sig_congr (fun i _ => ⟨(eq i).symm,(eq i).symm⟩)
  have hits : ∀ t < 7, t ∈ (pairCodes f ys).map (fun r => r - 1) := by
    intro t lt
    obtain ⟨s,code⟩ := patterns h t lt
    obtain ⟨x,y,pair⟩ := ded s
    obtain ⟨u,hu,su⟩ := rep x (all x)
    obtain ⟨v,hv,sv⟩ := rep y (all y)
    have same : f u v = t+1 := by
      rw [← code]
      apply sig_congr
      intro i before
      apply Iff.trans _ (pair (some (b i)))
      constructor
      · intro uv
        exact (eq i).trans (su i before)
          ((eq i).trans uv ((eq i).symm (sv i before)))
      · intro xy
        exact (eq i).trans ((eq i).symm (su i before))
          ((eq i).trans xy (sv i before))
    have diff : u ≠ v := by
      intro e
      subst v
      have nil : f u u = 0 := by
        have yes (i : Fin n) : E i u u := (eq i).refl _
        simp [f,sig3,yes]
      omega
    exact List.mem_map.mpr ⟨_,pair_hit sym hu hv diff,by rw [same]; omega⟩
  have size := covered 7 _ hits
  rw [List.length_map] at size
  by_cases small : ys.length ≤ 4
  · have bound := pair_bound f small
    omega
  · omega

/-- Hub and leaves, plus a second hub. At aᵢ the first hub absorbs
    leaf i. At bᵢ it absorbs every other leaf and the second hub
    absorbs leaf i. The symbols are nested Options: none is the
    second hub, some none the first, and some (some i) leaf i. -/
abbrev TwoHub (n : Nat) := Option (Option (Fin n))

def color : Option (S n) → TwoHub n → TwoHub n
  | _, none => none
  | _, some none => some none
  | none, some (some i) => some (some i)
  | some (a j), some (some i) => if i = j then some none else some (some i)
  | some (b j), some (some i) => if i = j then none else some none

def test : S n → TwoHub n × TwoHub n
  | a i => (some none,some (some i))
  | b i => (none,some (some i))

theorem color_test (s : S n) (p : Option (S n)) :
    color p (test s).1 = color p (test s).2 ↔ Principal standard s p := by
  cases s <;> cases p with
  | none => simp [color,test,Principal,Level]
  | some p =>
    cases p <;> simp only [color,test,Principal,Level,standard] <;>
      split <;> simp_all

theorem coarsens {p q : Option (S n)} (le : Level standard p q)
    (x : TwoHub n) : color q (color p x) = color q x := by
  cases x with
  | none => simp [color]
  | some x =>
    cases x with
    | none => simp [color]
    | some t =>
      cases p with
      | none => simp [color]
      | some p =>
        cases q with
        | none => contradiction
        | some q =>
          cases p with
          | a i =>
            cases q with
            | a j =>
              have eq : i = j := le
              subst j
              by_cases h : t = i <;> simp [color,h]
            | b j =>
              have ne : i ≠ j := le
              by_cases h : t = i
              · subst t
                simp [color,ne]
              · simp [color,h]
          | b i =>
            cases q with
            | a j => contradiction
            | b j =>
              have eq : i = j := le
              subst j
              by_cases h : t = i <;> simp [color,h]

def two_hub (n : Nat) : TerminalSystem n (TwoHub n) where
  same p x y := color p x = color p y
  partitions _ := ⟨fun _ => rfl,fun h k => h.trans k,fun h => h.symm⟩
  order := by
    intro p q
    constructor
    · intro le x y same
      exact (coarsens le x).symm.trans ((congrArg (color q) same).trans (coarsens le y))
    · intro inc
      apply principal_detects (standard_pre n) p q
      intro s prior
      exact (color_test s q).mp (inc _ _ ((color_test s p).mpr prior))

theorem dedicated_upper (n : Nat) : Dedicated (two_hub n) :=
  fun s => ⟨(test s).1,(test s).2,fun q => color_test s q⟩

def double_inventory (n : Nat) : List (TwoHub n) := none :: (inventory n).map some

theorem double_all (x : TwoHub n) : x ∈ double_inventory n := by
  cases x with
  | none => exact List.mem_cons.mpr (Or.inl rfl)
  | some i => exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,inventory_all i,rfl⟩))

theorem dedicated_sharp (n m : Nat) (h : 4 ≤ n) :
    (∃ T : Within n m, Dedicated T.system) ↔ n+2 ≤ m := by
  constructor
  · intro e
    obtain ⟨T,ded⟩ := e
    let _ : DecidableEq T.V := T.dec
    exact Nat.le_trans (dedicated_lower h ded T.terminals T.all) T.cap
  · intro many
    have cap : (double_inventory n).length ≤ m := by
      simp [double_inventory,inventory_length]
      exact many
    exact ⟨⟨TwoHub n,inferInstance,two_hub n,double_inventory n,double_all,cap⟩,
      dedicated_upper n⟩

end Dedicated

end ResourceDimension
