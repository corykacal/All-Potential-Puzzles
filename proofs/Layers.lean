prelude
import Init

/-!
Directed edge records stopped at the first goal, and an undirected board
with copies at levels 0 through H. A price is charged for each traversal.
The lower layer and the original edge or padding station identify each row.
-/

namespace Layers

universe u v

structure Graph (S : Type u) (E : Type v) where
  src : E → S
  dst : E → S
  weight : E → Nat
  goal : S → Prop

variable {S : Type u} {E : Type v}

inductive Hit (G : Graph S E) : S → List E → Prop where
  | stop {x} : G.goal x → Hit G x []
  | take (e : E) {es} : ¬ G.goal (G.src e) → Hit G (G.dst e) es →
      Hit G (G.src e) (e :: es)

def cost (G : Graph S E) : List E → Nat
  | [] => 0
  | e :: es => G.weight e + cost G es

def Bounded (G : Graph S E) (H : Nat) (x : S) (es : List E) : Prop :=
  Hit G x es ∧ es.length ≤ H

inductive Row (S : Type u) (E : Type v) where
  | arc (e : E)
  | pad (x : S)

inductive Link (G : Graph S E) : S → Row S E → S → Prop where
  | arc (e : E) : ¬ G.goal (G.src e) → Link G (G.src e) (.arc e) (G.dst e)
  | pad {x} : G.goal x → Link G x (.pad x) x

inductive Dart (S : Type u) (E : Type v) where
  | up (j : Nat) (r : Row S E)
  | down (j : Nat) (r : Row S E)

/-- Board walks may traverse a row in either direction. A goal on the
top layer ends play immediately. Both constructors use the same Link. -/
inductive Walk (G : Graph S E) (H : Nat) : Nat → S → List (Dart S E) → Prop where
  | stop {x} : G.goal x → Walk G H H x []
  | up {j x y r t} : j < H → Link G x r y → Walk G H (j+1) y t →
      Walk G H j x (.up j r :: t)
  | down {j x y r t} : j < H → (j+1 = H → ¬ G.goal y) →
      Link G x r y → Walk G H j x t →
      Walk G H (j+1) y (.down j r :: t)

def load (G : Graph S E) : Row S E → Nat
  | .arc e => G.weight e
  | .pad _ => 0

def price (G : Graph S E) (K : Nat) : List (Dart S E) → Nat
  | [] => 0
  | .up _ r :: t | .down _ r :: t => K + load G r + price G K t

def Qualifies (G : Graph S E) (H K W : Nat) (x : S) (t : List (Dart S E)) : Prop :=
  Walk G H 0 x t ∧ price G K t ≤ H * (K + W)

def backs : List (Dart S E) → Nat
  | [] => 0
  | .up _ _ :: t => backs t
  | .down _ _ :: t => backs t + 1

/-- The unique padding suffix starts at layer j of the reached goal. -/
def pads (x : S) (j : Nat) : Nat → List (Dart S E)
  | 0 => []
  | n+1 => .up j (.pad x) :: pads x (j+1) n

def encode (G : Graph S E) (H j : Nat) (x : S) : List E → List (Dart S E)
  | [] => pads x j (H-j)
  | e :: es => .up j (.arc e) :: encode G H (j+1) (G.dst e) es

/-- Projection is used only after proving there are no reverse darts. -/
def decode : List (Dart S E) → List E
  | [] => []
  | .up _ (.arc e) :: t => e :: decode t
  | .up _ (.pad _) :: t | .down _ _ :: t => decode t

variable {G : Graph S E} {x : S} {H K W j : Nat}
variable {es : List E} {t : List (Dart S E)}

theorem at_goal (h : Hit G x es) (g : G.goal x) : es = [] := by
  cases h with
  | stop => rfl
  | take _ ng _ => exact False.elim (ng g)

theorem pad_walk (g : G.goal x) (n : Nat) (eq : j+n = H) :
    Walk G H j x (pads x j n) := by
  induction n generalizing j with
  | zero => simp at eq; subst j; exact Walk.stop g
  | succ n ih => exact Walk.up (by omega) (.pad g) (ih (by omega))

theorem encode_walk (h : Hit G x es) (bound : j + es.length ≤ H) :
    Walk G H j x (encode G H j x es) := by
  induction h generalizing j with
  | stop g =>
    simp only [List.length_nil] at bound
    exact pad_walk g (H-j) (by omega)
  | take e ng _ ih =>
    simp only [List.length_cons] at bound
    exact Walk.up (by omega) (.arc e ng) (ih (by omega))

theorem decode_pads (x : S) (j n : Nat) :
    decode (pads (E := E) x j n) = [] := by
  induction n generalizing j with
  | zero => rfl
  | succ _ ih => exact ih (j+1)

theorem decode_encode (G : Graph S E) (H j : Nat) (x : S) (es : List E) :
    decode (encode G H j x es) = es := by
  induction es generalizing j x with
  | nil => exact decode_pads _ _ _
  | cons _ _ ih => simp only [encode, decode, ih]

theorem project (h : Walk G H j x t) (forward : backs t = 0) :
    Hit G x (decode t) ∧ j + (decode t).length ≤ H ∧
    encode G H j x (decode t) = t := by
  induction h with
  | stop g =>
    refine ⟨Hit.stop g, ?_, ?_⟩
    · simp [decode]
    · simp [decode, encode, pads]
  | @up j a b r t bound edge _ ih =>
    obtain ⟨hit, len, restore⟩ := ih forward
    cases edge with
    | arc e ng =>
      refine ⟨Hit.take e ng hit, ?_, ?_⟩
      · simp only [decode, List.length_cons]
        omega
      · simp only [decode, encode, restore]
    | pad g =>
      have empty := at_goal hit g
      have next : H-j = (H-(j+1)) + 1 := by omega
      rw [empty] at restore
      refine ⟨hit, by simp only [decode]; omega, ?_⟩
      simp only [decode, empty, encode, next, pads]
      exact congrArg (List.cons _) restore
  | down => simp [backs] at forward

theorem balance (h : Walk G H j x t) : j + t.length = H + 2 * backs t := by
  induction h with
  | stop => simp [backs]
  | up _ _ _ ih => simp only [List.length_cons, backs]; omega
  | down _ _ _ _ ih => simp only [List.length_cons, backs]; omega

theorem lower (G : Graph S E) (K : Nat) (t : List (Dart S E)) :
    t.length * K ≤ price G K t := by
  induction t with
  | nil => simp [price]
  | cons d _ ih => cases d <;> simp only [List.length_cons, Nat.succ_mul, price] <;> omega

theorem no_reverse (h : Qualifies G H K W x t) (gap : H*W < 2*K) :
    backs t = 0 := by
  have count := balance h.1
  have cap := h.2
  rw [Nat.mul_add] at cap
  cases b : backs t with
  | zero => rfl
  | succ =>
    have len : H+2 ≤ t.length := by omega
    have bound := Nat.le_trans (Nat.mul_le_mul_right K len) (lower G K t)
    rw [Nat.add_mul] at bound
    omega

/-- Edges out of goals are never offered, so they need no bound. -/
def Capped (G : Graph S E) (W : Nat) : Prop :=
  ∀ e, ¬ G.goal (G.src e) → G.weight e ≤ W

theorem cost_bound (cap : Capped G W) (h : Hit G x es) :
    cost G es ≤ es.length * W := by
  induction h with
  | stop => simp [cost]
  | take e ng _ ih =>
    have edge := cap e ng
    simp only [cost, List.length_cons, Nat.succ_mul]
    omega

theorem price_pads (G : Graph S E) (K : Nat) (x : S) (j n : Nat) :
    price G K (pads x j n) = n*K := by
  induction n generalizing j with
  | zero => simp [price, pads]
  | succ _ ih => simp only [pads, price, load, ih, Nat.succ_mul]; omega

theorem price_encode (G : Graph S E) (K : Nat) (x : S)
    (bound : j + es.length ≤ H) :
    price G K (encode G H j x es) = (H-j)*K + cost G es := by
  induction es generalizing x j with
  | nil => simp [encode, price_pads, cost]
  | cons e es ih =>
    simp only [List.length_cons] at bound
    have tail : j+1+es.length ≤ H := by omega
    have split : H-j = (H-(j+1))+1 := by omega
    simp only [encode, price, load, cost, ih _ tail, split, Nat.succ_mul]
    omega

/-- The forward map respects the cap and shifts the score by exactly H*K. -/
theorem lift (cap : Capped G W) (h : Bounded G H x es) (K : Nat) :
    Qualifies G H K W x (encode G H 0 x es) ∧
    price G K (encode G H 0 x es) = H*K + cost G es := by
  have room : 0 + es.length ≤ H := by simpa using h.2
  have paid : price G K (encode G H 0 x es) = H*K + cost G es := by
    simpa using price_encode G K x room
  refine ⟨⟨encode_walk h.1 room, ?_⟩, paid⟩
  rw [paid, Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans (cost_bound cap h.1)
    (Nat.mul_le_mul_right W h.2)) _

/-- The backward map restores the whole row list, including the forced
goal-specific padding suffix. This direction needs no edge-weight bound. -/
theorem recover (gap : H*W < 2*K) (h : Qualifies G H K W x t) :
    Bounded G H x (decode t) ∧ encode G H 0 x (decode t) = t ∧
    price G K t = H*K + cost G (decode t) := by
  obtain ⟨hit, room, eq⟩ := project h.1 (no_reverse h gap)
  have paid := price_encode G K x room
  rw [eq, Nat.sub_zero] at paid
  exact ⟨⟨hit, by simpa using room⟩, eq, paid⟩

theorem unique_padding {u : List (Dart S E)} (gap : H*W < 2*K)
    (ht : Qualifies G H K W x t) (hu : Qualifies G H K W x u)
    (same : decode t = decode u) : t = u :=
  (recover gap ht).2.1.symm.trans
    ((congrArg (encode G H 0 x) same).trans (recover gap hu).2.1)

/-- Explicit inverses between the two sets of records at each exact price.
No quotient by labels, endpoint or price is taken. -/
def directed (G : Graph S E) (H : Nat) (x : S) (c : Nat) :=
  { es : List E // Bounded G H x es ∧ cost G es = c }

def board (G : Graph S E) (H K W : Nat) (x : S) (c : Nat) :=
  { t : List (Dart S E) // Qualifies G H K W x t ∧ price G K t = H*K + c }

variable {c : Nat}

def toBoard (cap : Capped G W) (K : Nat) (p : directed G H x c) :
    board G H K W x c :=
  ⟨encode G H 0 x p.val, (lift cap p.property.1 K).1,
    (lift cap p.property.1 K).2.trans (congrArg (H*K + ·) p.property.2)⟩

def toDirected (gap : H*W < 2*K) (p : board G H K W x c) :
    directed G H x c :=
  ⟨decode p.val, (recover gap p.property.1).1,
    Nat.add_left_cancel ((recover gap p.property.1).2.2.symm.trans p.property.2)⟩

theorem bijection (cap : Capped G W) (gap : H*W < 2*K) (x : S) (c : Nat) :
    (∀ p : directed G H x c, toDirected gap (toBoard cap K p) = p) ∧
    (∀ p : board G H K W x c, toBoard cap K (toDirected gap p) = p) := by
  constructor
  · intro p
    exact Subtype.ext (decode_encode G H 0 x p.val)
  · intro p
    exact Subtype.ext (recover gap p.property.1).2.1

def base (H W : Nat) := H*W / 2 + 1

theorem base_iff (H W K : Nat) : base H W ≤ K ↔ H*W < 2*K := by
  unfold base
  omega

theorem standard (cap : Capped G W) (H : Nat) (x : S) (c : Nat) :
    (∀ p : directed G H x c, toDirected ((base_iff H W (base H W)).mp (Nat.le_refl _))
      (toBoard cap (base H W) p) = p) ∧
    (∀ p : board G H (base H W) W x c, toBoard cap (base H W)
      (toDirected ((base_iff H W (base H W)).mp (Nat.le_refl _)) p) = p) :=
  bijection cap ((base_iff H W (base H W)).mp (Nat.le_refl _)) x c

namespace Obstruction

inductive Node where
  | start | sink | remote | goal

inductive Edge where
  | intoSink | across | finish | loop

def graph (W : Nat) : Graph Node Edge where
  src
    | .intoSink => .start
    | .across | .finish | .loop => .remote
  dst
    | .intoSink | .across => .sink
    | .finish => .goal
    | .loop => .remote
  weight
    | .loop => W
    | _ => 0
  goal x := x = .goal

theorem max_weight (W : Nat) :
    Capped (graph W) W ∧ (graph W).weight .loop = W := by
  refine ⟨?_, rfl⟩
  intro e _
  cases e <;> simp [graph]

theorem impossible {x : Node} {es : List Edge} (h : Hit (graph W) x es) :
    x ≠ .sink ∧ x ≠ .start := by
  induction h with
  | @stop y g =>
    change y = Node.goal at g
    subst y
    simp
  | take e _ _ ih =>
    cases e <;> simp [graph] at ih ⊢

/-- Horizon n+1. The second row runs from the sink back to the remote
station. The remote self-loop attains the weight bound but is never used. -/
def detour (n : Nat) : List (Dart Node Edge) :=
  .up 0 (.arc .intoSink) :: .down 0 (.arc .across) ::
  .up 0 (.arc .finish) :: pads .goal 1 n

theorem permitted (W n : Nat) :
    Walk (graph W) (n+1) 0 .start (detour n) := by
  have span : 0 < n+1 := Nat.zero_lt_succ _
  have unsealed : ¬ (graph W).goal .remote := by simp [graph]
  refine Walk.up span (Link.arc (G := graph W) Edge.intoSink (by simp [graph])) ?_
  refine Walk.down span (fun _ => by simp [graph]) (Link.arc (G := graph W) Edge.across unsealed) ?_
  exact Walk.up span (Link.arc (G := graph W) Edge.finish unsealed)
    (pad_walk (G := graph W) (x := Node.goal) rfl n (by omega))

theorem priced (W K n : Nat) :
    price (graph W) K (detour n) = (n+1+2)*K := by
  simp only [detour, price, load, price_pads, Nat.succ_mul]
  change K + 0 + (K + 0 + (K + 0 + n*K)) = _
  omega

theorem false_positive (n : Nat) (small : 2*K ≤ (n+1)*W) :
    Qualifies (graph W) (n+1) K W .start (detour n) ∧
    (∀ es, ¬ Hit (graph W) .start es) := by
  refine ⟨⟨permitted W n, ?_⟩, fun _ h => (impossible h).2 rfl⟩
  rw [priced, Nat.add_mul, Nat.mul_add]
  omega

end Obstruction

/-- Uniform sharpness for every positive horizon. Even preserving the
yes/no answer on all finite graphs needs at least this base. -/
theorem sharp (positive : 0 < H) (small : K < base H W) :
    Capped (Obstruction.graph W) W ∧
    (∃ t, Qualifies (Obstruction.graph W) H K W .start t) ∧
    (∀ es, ¬ Hit (Obstruction.graph W) .start es) := by
  have low : 2*K ≤ H*W := by
    have threshold := base_iff H W K
    omega
  cases H with
  | zero => omega
  | succ n =>
    have bad := Obstruction.false_positive n low
    exact ⟨(Obstruction.max_weight W).1, ⟨_, bad.1⟩, bad.2⟩

/-- The same threshold is necessary and sufficient even for the weaker
question of existence, quantified over all input graphs. -/
theorem universal (positive : 0 < H) :
    (∀ {S E : Type} (G : Graph S E) (x : S), Capped G W →
      ((∃ es, Bounded G H x es) ↔ ∃ t, Qualifies G H K W x t)) ↔
    base H W ≤ K := by
  constructor
  · intro all
    cases Nat.lt_or_ge K (base H W) with
    | inr ge => exact ge
    | inl small =>
      obtain ⟨cap, yes, no⟩ := sharp positive small
      obtain ⟨es, hit, _⟩ := (all _ _ cap).mpr yes
      exact False.elim (no es hit)
  · intro big S E G x cap
    have gap := (base_iff H W K).mp big
    constructor
    · intro someHit
      obtain ⟨es, h⟩ := someHit
      exact ⟨_, (lift cap h K).1⟩
    · intro someWalk
      obtain ⟨t, h⟩ := someWalk
      exact ⟨_, (recover gap h).1⟩

end Layers
