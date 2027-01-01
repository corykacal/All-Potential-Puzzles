prelude
import Init

/- Record counts in labelled walks with natural multiplicities. Multiple parallel
   exits are separate choices. A word is read in its given order. -/
namespace Counts

abbrev Row (S : Type) := List (S × Nat)

structure System (S L : Type) where
  stop : S → Nat
  row : S → L → Row S

variable {S T L C : Type}

def sum : Row S → (S → Nat) → Nat
  | [], _ => 0
  | (x,m)::xs, f => m*f x + sum xs f

def count (G : System S L) : List L → S → Nat
  | [], s => G.stop s
  | a::w, s => sum (G.row s a) (count G w)

section
variable [DecidableEq C]

def mass (xs : Row S) (p : S → C) (c : C) : Nat :=
  sum xs (fun s => if p s = c then 1 else 0)

def eraseClass (c : C) (f : C → Nat) : C → Nat :=
  fun d => if d = c then 0 else f d

theorem splitSum (xs : Row S) (p : S → C) (c : C) (f : C → Nat) :
    sum xs (fun s => f (p s)) =
      mass xs p c * f c + sum xs (fun s => eraseClass c f (p s)) := by
  unfold mass
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    obtain ⟨s,m⟩ := x
    simp only [sum, ih, Nat.add_mul]
    by_cases e : p s = c
    · simp [e,eraseClass,Nat.add_assoc]
    · simp [e,eraseClass,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sumCongr (xs : Row S) {f g : S → Nat}
    (h : ∀ s, f s = g s) : sum xs f = sum xs g := by
  rw [funext h]

/-- Equal mass in each class suffices for every continuation score depending
    only on that class. The list need only cover C, and can contain repeats. -/
theorem compareRows (xs : Row S) (ys : Row T) (p : S → C) (q : T → C)
    (classes : List C) (all : ∀ c, c ∈ classes)
    (e : ∀ c, mass xs p c = mass ys q c) (f : C → Nat) :
    sum xs (fun s => f (p s)) = sum ys (fun t => f (q t)) := by
  have support : ∀ c, c ∉ classes → f c = 0 := fun c h => False.elim (h (all c))
  clear all
  induction classes generalizing f with
  | nil =>
    have z : f = fun _ => 0 := funext fun c => support c (by simp)
    rw [z]
    have zero (U : Type) (zs : Row U) : sum zs (fun _ => 0) = 0 := by
      induction zs with
      | nil => rfl
      | cons m ms h => cases m; simp [sum,h]
    exact Eq.trans (zero S xs) (Eq.symm (zero T ys))
  | cons c cs ih =>
    have small : ∀ d, d ∉ cs → eraseClass c f d = 0 := by
      intro d h
      by_cases dEq : d = c
      · simp [eraseClass,dEq]
      · exact (if_neg dEq).trans (support d (by simp [dEq,h]))
    rw [splitSum xs p c f, splitSum ys q c f, e c, ih _ small]

/-- A common weighted partition of two systems. Taking one system to be the
    quotient and its labelling map to be identity gives ordinary compression. -/
structure Equitable (G : System S L) (H : System T L)
    (p : S → C) (q : T → C) : Prop where
  finalWeight : ∀ s t, p s = q t → G.stop s = H.stop t
  outgoing : ∀ s t, p s = q t → ∀ a c,
    mass (G.row s a) p c = mass (H.row t a) q c

end

section
variable [DecidableEq C]
variable {G : System S L} {H : System T L} {K : System C L}
variable {p : S → C} {q : T → C}

theorem quotient (classes : List C) (all : ∀ c, c ∈ classes)
    (g : Equitable G K p id) (w : List L) (s : S) :
    count G w s = count K w (p s) := by
  induction w generalizing s with
  | nil => exact g.finalWeight s (p s) rfl
  | cons a w ih =>
    have replace := sumCongr (G.row s a) (f := count G w)
        (g := fun x => count K w (p x)) ih
    exact replace.trans (compareRows _ _ p id classes all
      (g.outgoing s (p s) rfl a) (count K w))

theorem equivalent (classes : List C) (all : ∀ c, c ∈ classes)
    (g : Equitable G K p id) (h : Equitable H K q id)
    {s : S} {t : T} (same : p s = q t) (w : List L) :
    count G w s = count H w t := by
  rw [quotient classes all g w s, quotient classes all h w t, same]

/-- Initial distributions may be weighted as well. -/
theorem fromRows (classes : List C) (all : ∀ c, c ∈ classes)
    (g : Equitable G K p id) (h : Equitable H K q id)
    (xs : Row S) (ys : Row T) (same : ∀ c, mass xs p c = mass ys q c)
    (w : List L) :
    sum xs (count G w) = sum ys (count H w) := by
  have r := sumCongr xs (f := count G w) (g := fun x => count K w (p x))
    (quotient classes all g w)
  have t := sumCongr ys (f := count H w) (g := fun y => count K w (q y))
    (quotient classes all h w)
  exact r.trans ((compareRows xs ys p q classes all same (count K w)).trans t.symm)

end

namespace Rings

inductive Label where
  | hs | ht | spoke | ring
  deriving DecidableEq

inductive Site (V : Type) where
  | start | goal | hub | core (v : V)

inductive Block where
  | start | goal | hub | core
  deriving DecidableEq

variable {V U : Type}

def part : Site V → Block
  | .start => .start
  | .goal => .goal
  | .hub => .hub
  | .core _ => .core

/-- A ring system with two labelled choices of the same observable kind.
    Hub entry selects one listed vertex. If stopAtGoal is true the walk must
    terminate immediately on the first arrival at the goal. -/
def network (stopAtGoal : Bool) (vs : List V) (cw ccw : V → V) :
    System (Site V) Label where
  stop
    | .goal => 1
    | _ => 0
  row
    | .start, .hs => [(.hub,1)]
    | .goal, .ht => if stopAtGoal then [] else [(.hub,1)]
    | .hub, .hs => [(.start,1)]
    | .hub, .ht => [(.goal,1)]
    | .hub, .spoke => vs.map fun v => (.core v,1)
    | .core _, .spoke => [(.hub,1)]
    | .core v, .ring => [(.core (cw v),1),(.core (ccw v),1)]
    | _, _ => []

def small (stopAtGoal : Bool) (n : Nat) : System Block Label where
  stop
    | .goal => 1
    | _ => 0
  row
    | .start, .hs => [(.hub,1)]
    | .goal, .ht => if stopAtGoal then [] else [(.hub,1)]
    | .hub, .hs => [(.start,1)]
    | .hub, .ht => [(.goal,1)]
    | .hub, .spoke => [(.core,n)]
    | .core, .spoke => [(.hub,1)]
    | .core, .ring => [(.core,2)]
    | _, _ => []

theorem hubMass (vs : List V) (c : Block) :
    mass (vs.map (fun v => (Site.core v,1))) part c =
      mass [(Block.core,vs.length)] id c := by
  induction vs with
  | nil => simp [mass,sum]
  | cons v vs ih =>
    unfold mass at *
    simp only [List.map_cons,List.length_cons,sum,part,id,Nat.add_mul] at *
    rw [ih,Nat.add_comm]
    simp

theorem partition (z : Bool) (vs : List V) (cw ccw : V → V) :
    Equitable (network z vs cw ccw) (small z vs.length) part id := by
  constructor
  · intro s t e
    change part s = t at e
    subst t
    cases s <;> rfl
  · intro s t e a c
    change part s = t at e
    subst t
    cases s <;> cases a <;> try rfl
    all_goals first
      | exact hubMass vs c
      | cases z <;> rfl
      | cases c <;> rfl

def blocks := [Block.start, .goal, .hub, .core]

theorem same_records (z : Bool) (vs : List V) (us : List U)
    (cw ccw : V → V) (f g : U → U) (n : vs.length = us.length)
    (w : List Label) :
    count (network z vs cw ccw) w .start =
    count (network z us f g) w .start := by
  have h := partition z us f g
  rw [← n] at h
  exact equivalent blocks (by intro c; cases c <;> simp [blocks])
    (partition z vs cw ccw) h rfl w

namespace Six

inductive Vtx where
  | a | b | c | d | e | f
  deriving DecidableEq, BEq

open Vtx

def vertices : List Vtx := [a,b,c,d,e,f]

-- One hexagon when split is false. Triangles abc and def when it is true.
def forward (split : Bool) : Vtx → Vtx
  | a => b
  | b => c
  | c => if split then a else d
  | d => e
  | e => f
  | f => if split then d else a

def back (split : Bool) : Vtx → Vtx
  | a => if split then c else f
  | b => a
  | c => b
  | d => if split then f else c
  | e => d
  | f => e

def graph (split z : Bool) :=
  network z vertices (forward split) (back split)

theorem equality (z : Bool) (w : List Label) :
    count (graph false z) w .start = count (graph true z) w .start :=
  same_records z vertices vertices _ _ _ _ rfl w

/-- A deterministic observer remembers every core vertex reached.
    It never forbids a transition. Only the terminal weight changes. -/
def record (seen : List Vtx) : Site Vtx → List Vtx
  | .core v => v :: seen
  | _ => seen

def census (G : System (Site Vtx) Label) :
    System (Site Vtx × List Vtx) Label where
  stop s := if vertices.all (fun v => s.2.contains v) then G.stop s.1 else 0
  row s label := (G.row s.1 label).map fun edge =>
    ((edge.1, record s.2 edge.1), edge.2)

def word : List Label :=
  [.hs,.spoke,.ring,.ring,.ring,.ring,.ring,.spoke,.ht]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem separation (z : Bool) :
    count (graph false z) word .start = 192 ∧
    count (graph true z) word .start = 192 ∧
    count (census (graph false z)) word (.start,[]) = 12 ∧
    count (census (graph true z)) word (.start,[]) = 0 := by
  cases z <;> decide

/-- A fixed experiment enters the core three times and takes three ring
    steps per visit. The leaves and the intervening hub visits are forced. -/
structure Trip where
  first : Vtx
  mid : Vtx
  next : Vtx
  last : Vtx

def step (split : Bool) (u v : Vtx) : Prop :=
  forward split u = v ∨ back split u = v

theorem step_iff (z split : Bool) (u v : Vtx) :
    step split u v ↔ (Site.core v,1) ∈ (graph split z).row (.core u) .ring := by
  simp [graph, network, step, eq_comm]

def legal (split : Bool) (t : Trip) : Prop :=
  step split t.first t.mid ∧ step split t.mid t.next ∧ step split t.next t.last

def passes (x y : Vtx) (t : Trip) : Bool :=
  [(t.first,t.mid),(t.mid,t.next),(t.next,t.last)].any fun pair =>
    pair == (x,y) || pair == (y,x)

def covers (split : Bool) (r s t : Trip) : Prop :=
  legal split r ∧ legal split s ∧ legal split t ∧
  [r.first,r.last,s.first,s.last,t.first,t.last].Perm vertices ∧
  vertices.all (fun x => [r,s,t].any (passes x (forward split x))) = true

def side : Vtx → Bool
  | a | b | c => true
  | d | e | f => false

theorem stays (u v : Vtx) (h : step true u v) : side u = side v := by
  cases h with
  | inl h => rw [← h]; cases u <;> rfl
  | inr h => rw [← h]; cases u <;> rfl

theorem endpoints (t : Trip) (h : legal true t) : side t.first = side t.last :=
  (stays _ _ h.1).trans ((stays _ _ h.2.1).trans (stays _ _ h.2.2))

theorem edgeSeparation :
    (∃ r s t, covers false r s t) ∧ ¬ (∃ r s t, covers true r s t) := by
  constructor
  · refine ⟨⟨a,b,c,d⟩,⟨c,d,e,f⟩,⟨e,f,a,b⟩,?_⟩
    unfold covers legal step
    decide
  · rintro ⟨r,s,t,hr,hs,ht,h,_⟩
    have eq := h.countP_congr (p := side) (p' := side) (fun _ _ => rfl)
    have three : vertices.countP side = 3 := by decide
    rw [three] at eq
    simp only [List.countP_cons, List.countP_nil, endpoints _ hr,
      endpoints _ hs, endpoints _ ht] at eq
    omega

end Six
end Rings
end Counts
