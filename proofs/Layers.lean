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

end Layers
