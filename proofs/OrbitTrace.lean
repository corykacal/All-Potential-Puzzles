prelude
import Init

/-!
The occurrence argument of research/gates/orbit_gate.md. In a concrete device
`shrink` is multiplication by the discount and `emit b` includes both
the symbol's matrix and another discount. Hence each symbol consumes
three transfers. We allow an arbitrary state type with a distinguished
zero preserved by these operations.

The only local hypothesis is the forcing rule for at most one input.
The two-input case is unrestricted. Tests are read in both directions.
The proofs do not assume that a submitted word is a well-formed code.
They concern labelled discrete traces and do not formalize the geometric
optimization, price comparison or undecidability theorem.
-/

namespace OrbitTrace

universe u v
variable {B : Type u} {V : Type v}

inductive Label (B : Type u) where
  | S | A | X (b : B) | D

inductive Visit (B : Type u) (V : Type v) where
  | S | A (x : V) | X (b : B) (x : V) | D (x : V)

open Visit

def label : Visit B V → Label B
  | S => .S
  | A _ => .A
  | X b _ => .X b
  | D _ => .D

def blocks : List B → List (Label B)
  | [] => []
  | b :: bs => .A :: .X b :: .D :: blocks bs

def code (bs : List B) := Label.S :: blocks bs

theorem append_symbol (bs : List B) (b : B) :
    code (bs ++ [b]) = code bs ++ [.A,.X b,.D] := by
  have eq : blocks (bs ++ [b]) = blocks bs ++ [.A,.X b,.D] := by
    induction bs with
    | nil => rfl
    | cons c cs ih => exact congrArg (fun t => Label.A :: .X c :: .D :: t) ih
  exact congrArg (List.cons Label.S) eq

structure System (B : Type u) (V : Type v) where
  zero : V
  seed : V
  shrink : V → V
  emit : B → V → V
  shrink_zero : shrink zero = zero
  emit_zero : ∀ b, emit b zero = zero

namespace System

variable (F : System B V)

def step (x : V) (b : B) := F.emit b (F.shrink (F.shrink x))

def run (x : V) : List B → V
  | [] => x
  | b :: bs => run (F.step x b) bs

theorem run_append (x : V) (bs cs : List B) :
    F.run x (bs ++ cs) = F.run (F.run x bs) cs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b _ ih => exact ih _

def value : Visit B V → V
  | S => F.zero
  | A x | X _ x | D x => x

/-- The first argument is the destination occurrence. The neighbor
    can precede or follow it in time. -/
def incoming : Visit B V → Option (Visit B V) → Option V
  | A _, some S => some (F.shrink F.seed)
  | A _, some (D x) => some (F.shrink x)
  | X _ _, some (A x) => some (F.shrink x)
  | D _, some (X b x) => some (F.emit b x)
  | _, _ => none

def fromNeighbor (x : Visit B V) (y : Option (Visit B V)) :=
  (F.incoming x y).getD F.zero

/-- If either side has no input, the other side determines the value,
    defaulting to zero. At two incoming arrows both premises are false. -/
def Rule (l : Option (Visit B V)) (x : Visit B V) (r : Option (Visit B V)) :=
  (F.incoming x r = none → F.value x = F.fromNeighbor x l) ∧
  (F.incoming x l = none → F.value x = F.fromNeighbor x r)

def Chain (l : Option (Visit B V)) : List (Visit B V) → Prop
  | [] => True
  | x :: xs => F.Rule l x xs.head? ∧ Chain (some x) xs

def Forced := F.Chain none

theorem no_reverse {x y : Visit B V} (edge : F.incoming x (some y) ≠ none) :
    F.incoming y (some x) = none := by
  cases x <;> cases y <;> simp [incoming] at *

theorem source (l r : Option (Visit B V)) : F.Rule l S r := by
  cases l <;> cases r <;> simp [Rule, incoming, value, fromNeighbor]

theorem at_visit (pre : List (Visit B V)) (x : Visit B V) (post : List (Visit B V))
    (ok : F.Forced (pre ++ x :: post)) :
    F.Rule pre.reverse.head? x post.head? := by
  cases pre with
  | nil => exact ok.1
  | cons a pre =>
    have aux : ∀ ys (l : Visit B V), F.Chain (some l) (ys ++ x :: post) →
        F.Rule (l :: ys).reverse.head? x post.head? := by
      intro ys
      induction ys with
      | nil => exact fun _ h => h.1
      | cons b ys ih =>
        intro l h
        have step := ih b h.2
        have eq : (l :: b :: ys).reverse.head? = (b :: ys).reverse.head? := by
          rw [List.reverse_cons, List.reverse_cons]
          cases ys.reverse <;> rfl
        rw [eq]
        exact step
    exact aux pre a ok.2

theorem of_rules (back w : List (Visit B V))
    (all : ∀ pre x post, w = pre ++ x :: post →
      F.Rule (pre.reverse ++ back).head? x post.head?) :
    F.Chain back.head? w := by
  induction w generalizing back with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨all [] x xs rfl, ?_⟩
    apply ih (x :: back)
    intro pre a post eq
    have one := all (x :: pre) a post (congrArg (List.cons x) eq)
    rw [List.reverse_cons, List.append_assoc] at one
    exact one

variable {F} {w : List (Visit B V)}

theorem reverse (h : F.Forced w) : F.Forced w.reverse := by
  apply F.of_rules [] _
  intro pre x post eq
  have swap : w = post.reverse ++ x :: pre.reverse := by
    have r := congrArg List.reverse eq
    simpa [List.reverse_append, List.reverse_cons] using r
  rw [swap] at h
  have localRule := F.at_visit _ _ _ h
  rw [List.reverse_reverse] at localRule
  rw [List.append_nil]
  exact ⟨localRule.2,localRule.1⟩

variable (F)

/-- The recorded prefix consists of all labels strictly before this
    visit. It can have arbitrary junk before the last source. -/
def Explained (past : List (Label B)) : Visit B V → Prop
  | S => True
  | A x => x = F.zero ∨ ∃ pre bs, past = pre ++ code bs ∧
      x = F.shrink (F.run F.seed bs)
  | X _ x => x = F.zero ∨ ∃ pre bs, past = (pre ++ code bs) ++ [.A] ∧
      x = F.shrink (F.shrink (F.run F.seed bs))
  | D x => x = F.zero ∨ ∃ pre bs, bs ≠ [] ∧ past ++ [.D] = pre ++ code bs ∧
      x = F.run F.seed bs

theorem explain_zero (past : List (Label B)) (x : Visit B V) (zero : F.value x = F.zero) :
    F.Explained past x := by
  cases x <;> simp [value, Explained] at * <;> exact Or.inl zero

theorem extend_trace (past : List (Label B)) (x y : Visit B V)
    (previous : F.Explained past x) (edge : F.incoming y (some x) ≠ none)
    (msg : F.value y = F.fromNeighbor y (some x)) :
    F.Explained (past ++ [label x]) y := by
  cases x <;> cases y <;>
    simp only [incoming, ne_eq, not_true_eq_false] at edge <;> try contradiction
  all_goals simp only [Explained,label,value,fromNeighbor,incoming,Option.getD] at *
  · right
    exact ⟨past,[],rfl,msg⟩
  · rcases previous with eq | ⟨pre,bs,rfl,eq⟩
    · left; rw [msg,eq,F.shrink_zero]
    exact Or.inr ⟨pre,bs,rfl,by rw [msg,eq]⟩
  · rename_i b t z
    rcases previous with eq | ⟨pre,bs,rfl,eq⟩
    · left; rw [msg,eq,F.emit_zero]
    right
    refine ⟨pre,bs ++ [b],by simp,?_,?_⟩
    · rw [append_symbol]
      simp [List.append_assoc]
    rw [F.run_append,msg,eq]
    rfl
  · rcases previous with eq | ⟨pre,bs,_,shape,eq⟩
    · left; rw [msg,eq,F.shrink_zero]
    exact Or.inr ⟨pre,bs,shape,by rw [msg,eq]⟩

/-- Walk backwards in the actual occurrence list. If the next neighbor
    is silent, then each predecessor consulted has an outgoing arrow
    and cannot be a two-input sink. -/
theorem trace_prefix (back : List (Visit B V)) (x : Visit B V) (post : List (Visit B V))
    (ok : F.Forced (back.reverse ++ x :: post))
    (silent : F.incoming x post.head? = none) :
    F.Explained (back.reverse.map label) x := by
  induction back generalizing x post with
  | nil =>
    have msg := (F.at_visit _ _ _ ok).1 silent
    apply F.explain_zero
    cases x <;> exact msg
  | cons y back ih =>
    have msg := (F.at_visit _ _ _ ok).1 silent
    rw [List.reverse_reverse, List.head?_cons] at msg
    by_cases absent : F.incoming x (some y) = none
    · apply F.explain_zero
      rw [msg,fromNeighbor,absent]
      rfl
    rw [List.reverse_cons, List.append_assoc] at ok
    have previous := ih y (x :: post) ok (F.no_reverse absent)
    rw [List.reverse_cons, List.map_append]
    exact F.extend_trace _ _ _ previous absent msg

/-- The factor ends at exactly the specified test, in forward order. -/
theorem forward (pre post : List (Visit B V)) (x : V)
    (ok : F.Forced (pre ++ D x :: S :: post)) :
    x = F.zero ∨ ∃ front bs, bs ≠ [] ∧
      pre.map label ++ [.D] = front ++ code bs ∧ x = F.run F.seed bs := by
  have h := F.trace_prefix pre.reverse (D x) (S :: post)
  rw [List.reverse_reverse] at h
  exact h ok rfl

/-- Reversal of traversal order does not reverse a transfer arrow. -/
theorem backward (pre post : List (Visit B V)) (x : V)
    (ok : F.Forced (pre ++ S :: D x :: post)) :
    x = F.zero ∨ ∃ front bs, bs ≠ [] ∧
      post.reverse.map label ++ [.D] = front ++ code bs ∧ x = F.run F.seed bs := by
  have h := reverse ok
  rw [List.reverse_append,List.reverse_cons,List.reverse_cons] at h
  have eq : (post.reverse ++ [D x]) ++ [S] ++ pre.reverse =
      post.reverse ++ D x :: S :: pre.reverse := by
    simp [List.append_assoc]
  rw [eq] at h
  exact F.forward _ _ _ h

end System

/-- There is one observation for every adjacency of a detector and a
    source. The full list keeps multiplicity. -/
def pair : Visit B V → Visit B V → List V
  | D x, S => [x]
  | S, D x => [x]
  | _, _ => []

def reports : List (Visit B V) → List V
  | [] | [_] => []
  | x :: y :: rest => pair x y ++ reports (y :: rest)

theorem pair_cases {x y : Visit B V} {z : V} (h : z ∈ pair x y) :
    (x = D z ∧ y = S) ∨ (x = S ∧ y = D z) := by
  cases x <;> cases y <;> simp [pair] at * <;> simp [h]

theorem contact {w : List (Visit B V)} {z : V} (h : z ∈ reports w) :
    ∃ pre post, w = pre ++ D z :: S :: post ∨ w = pre ++ S :: D z :: post := by
  induction w with
  | nil => simp [reports] at h
  | cons x tail ih =>
    cases tail with
    | nil => simp [reports] at h
    | cons y rest =>
      rcases List.mem_append.mp h with hit | later
      · rcases pair_cases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨[],rest,Or.inl rfl⟩
        · exact ⟨[],rest,Or.inr rfl⟩
      obtain ⟨pre,post,shape⟩ := ih later
      exact ⟨x :: pre,post,shape.imp (congrArg (List.cons x)) (congrArg (List.cons x))⟩

namespace System

variable {F : System B V} {w : List (Visit B V)}

/-- A complete source-to-detector factor in one direction of the word. -/
def Contains (w : List (Visit B V)) (bs : List B) :=
  ∃ pre post, w.map label = (pre ++ code bs) ++ Label.S :: post

theorem decode {z : V} (ok : F.Forced w) (hit : z ∈ reports w) :
    z = F.zero ∨ ∃ bs, bs ≠ [] ∧ z = F.run F.seed bs ∧
      (Contains w bs ∨ Contains w.reverse bs) := by
  obtain ⟨pre,post,shape | shape⟩ := contact hit
  · subst w
    rcases F.forward _ _ _ ok with zero | ⟨front,bs,valid,eq,value⟩
    · exact Or.inl zero
    right
    refine ⟨bs,valid,value,Or.inl ⟨front,post.map label,?_⟩⟩
    rw [← eq]
    simp [List.append_assoc,label]
  subst w
  rcases F.backward _ _ _ ok with zero | ⟨front,bs,valid,eq,value⟩
  · exact Or.inl zero
  right
  refine ⟨bs,valid,value,Or.inr ⟨front,pre.reverse.map label,?_⟩⟩
  rw [← eq,List.reverse_append,List.reverse_cons,List.reverse_cons]
  simp [List.append_assoc,label]

variable (F)

/-- Fill the internal occurrences from an arbitrary initial state. -/
def pack (x : V) : List B → List (Visit B V)
  | [] => []
  | b :: bs => A (F.shrink x) :: X b (F.shrink (F.shrink x)) ::
      D (F.step x b) :: pack (F.step x b) bs

theorem pack_labels (x : V) (bs : List B) : (F.pack x bs).map label = blocks bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b _ ih => simp only [pack, List.map_cons, label, blocks, ih]

theorem pack_length (x : V) (bs : List B) : (F.pack x bs).length = 3 * bs.length := by
  induction bs generalizing x with
  | nil => rfl
  | cons b _ ih =>
    simp only [pack,List.length_cons,ih]
    omega

/-- The start of a symbol block is the source, interpreted as the seed,
    or the detector at the end of the previous block. -/
def Origin (x : V) (p : Visit B V) := (p = S ∧ x = F.seed) ∨ p = D x

theorem into_A {x : V} {p : Visit B V} (prior : F.Origin x p) (y : V) :
    F.incoming (A y) (some p) = some (F.shrink x) := by
  rcases prior with ⟨rfl,rfl⟩ | rfl <;> rfl

theorem pack_chain (bs : List B) {x : V} {p : Visit B V} (prior : F.Origin x p)
    {extra : List (Visit B V)} (ok : F.Chain (some S) extra) :
    F.Chain (some p) (F.pack x bs ++ S :: extra) := by
  induction bs generalizing x p with
  | nil => exact ⟨F.source _ _,ok⟩
  | cons b bs ih =>
    let u := F.shrink x
    let v := F.shrink u
    let z := F.step x b
    have no : F.incoming (D z) (F.pack z bs ++ S :: extra).head? = none := by
      cases bs <;> rfl
    have a : F.Rule (some p) (A u) (some (X b v)) := by
      unfold Rule fromNeighbor
      rw [F.into_A prior]
      exact ⟨fun _ => rfl,fun h => by contradiction⟩
    have last : F.Rule (some (X b v)) (D z) (F.pack z bs ++ S :: extra).head? := by
      simp [Rule,fromNeighbor,no,incoming,value,z,step,v,u]
    exact ⟨a, ⟨fun _ => rfl,fun h => by contradiction⟩,last,ih (p := D z) (x := z) (Or.inr rfl)⟩

theorem report_after_D (bs : List B) (x : V) (extra : List (Visit B V)) :
    reports (D x :: (F.pack x bs ++ S :: extra)) =
      F.run x bs :: reports (S :: extra) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b _ ih => exact ih (F.step x b)

theorem report_after_S (bs : List B) (ne : bs ≠ []) (extra : List (Visit B V)) :
    reports (S :: (F.pack F.seed bs ++ S :: extra)) =
      F.run F.seed bs :: reports (S :: extra) := by
  cases bs with
  | nil => contradiction
  | cons b bs => exact F.report_after_D bs (F.step F.seed b) extra

/-- Once a full block occurs between sources, all its internal values
    are mandatory in every solution of the local equations. -/
theorem read_block (bs : List B) {x : V} {p : Visit B V} (prior : F.Origin x p)
    (ws : List (Visit B V)) (ok : F.Chain (some p) ws)
    (post : List (Label B)) (shape : ws.map label = blocks bs ++ .S :: post) :
    ∃ extra, ws = F.pack x bs ++ S :: extra ∧ F.Chain (some S) extra ∧
      extra.map label = post := by
  induction bs generalizing x p ws with
  | nil =>
    cases ws with
    | nil => contradiction
    | cons y ys =>
      cases y <;> simp [label,blocks] at shape
      exact ⟨ys,rfl,ok.2,shape⟩
  | cons b bs ih =>
    cases ws with
    | nil => contradiction
    | cons a ws =>
      cases a <;> simp [label,blocks] at shape
      rename_i u
      cases ws with
      | nil => contradiction
      | cons t ws =>
        cases t <;> simp [label] at shape
        obtain ⟨rfl,shape⟩ := shape
        rename_i c v
        cases ws with
        | nil => contradiction
        | cons d ws =>
          cases d <;> simp [label] at shape
          rename_i z
          have left : u = F.shrink x := by
            have hu := ok.1.1 rfl
            unfold fromNeighbor at hu
            rw [F.into_A prior] at hu
            exact hu
          have middle : v = F.shrink u := ok.2.1.1 rfl
          have no : F.incoming (D z) ws.head? = none := by
            cases bs <;> cases ws with
            | nil => rfl
            | cons y ys => cases y <;> simp [label,blocks] at shape <;> rfl
          have right : z = F.emit c v := ok.2.2.1.1 no
          subst u; subst v; subst z
          obtain ⟨extra,eq,tail⟩ := ih (x := F.step x c) (p := D (F.step x c))
            (Or.inr rfl) ws ok.2.2.2 shape
          subst ws
          exact ⟨extra,rfl,tail⟩

end System

theorem keep_report {z : V} (x : Visit B V) (xs : List (Visit B V)) (hit : z ∈ reports xs) :
    z ∈ reports (x :: xs) := by
  cases xs with
  | nil => simp [reports] at hit
  | cons y ys => exact List.mem_append.mpr (Or.inr hit)

theorem keep_before {z : V} (pre w : List (Visit B V)) (hit : z ∈ reports w) :
    z ∈ reports (pre ++ w) := by
  induction pre with
  | nil => exact hit
  | cons x _ ih => exact keep_report x _ ih

theorem reverse_report {z : V} {w : List (Visit B V)} (h : z ∈ reports w) :
    z ∈ reports w.reverse := by
  obtain ⟨pre,post,eq | eq⟩ := contact h
  · subst w
    have e : (pre ++ D z :: S :: post).reverse =
        post.reverse ++ S :: D z :: pre.reverse := by
      simp [List.reverse_append,List.reverse_cons,List.append_assoc]
    rw [e]
    exact keep_before _ _ (List.Mem.head _)
  subst w
  have e : (pre ++ S :: D z :: post).reverse =
      post.reverse ++ D z :: S :: pre.reverse := by
    simp [List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [e]
  exact keep_before _ _ (List.Mem.head _)

namespace System

variable {F : System B V} {w : List (Visit B V)}

theorem read_factor (bs : List B) (ne : bs ≠ []) (pre post : List (Label B))
    {l : Option (Visit B V)} (ok : F.Chain l w)
    (shape : w.map label = (pre ++ code bs) ++ .S :: post) :
    F.run F.seed bs ∈ reports w := by
  induction pre generalizing l w with
  | nil =>
    cases w with
    | nil => contradiction
    | cons y ys =>
      change label y :: ys.map label = .S :: (blocks bs ++ .S :: post) at shape
      cases y <;> simp [label] at shape
      obtain ⟨extra,rfl,_⟩ := F.read_block bs (x := F.seed) (p := S)
        (Or.inl ⟨rfl,rfl⟩) ys ok.2 post shape
      rw [F.report_after_S bs ne]
      exact List.Mem.head _
  | cons a pre ih =>
    cases w with
    | nil => contradiction
    | cons y ys =>
      apply keep_report
      apply ih ok.2
      exact (List.cons.inj shape).2

theorem detect (ok : F.Forced w) {bs : List B} (ne : bs ≠ [])
    (present : Contains w bs ∨ Contains w.reverse bs) :
    F.run F.seed bs ∈ reports w := by
  rcases present with ⟨pre,post,shape⟩ | ⟨pre,post,shape⟩
  · exact read_factor bs ne pre post ok shape
  have h := reverse_report (read_factor bs ne pre post (reverse ok) shape)
  rwa [List.reverse_reverse] at h

/-- Outside the zero state the syntax and the detector list agree
    exactly, without requiring injective symbol actions. -/
theorem report_iff (ok : F.Forced w) (z : V) (active : z ≠ F.zero) :
    z ∈ reports w ↔ ∃ bs, bs ≠ [] ∧ z = F.run F.seed bs ∧
      (Contains w bs ∨ Contains w.reverse bs) := by
  constructor
  · exact fun hit => (decode ok hit).resolve_left active
  rintro ⟨bs,ne,rfl,present⟩
  exact detect ok ne present

end System

def Legal (prev : Label B) : List (Label B) → Prop
  | [] => True
  | x :: xs => prev ≠ x ∧ Legal x xs

def Reduced : List (Label B) → Prop
  | [] => True
  | x :: xs => Legal x xs

def Game (w : List (Label B)) := Reduced w ∧ w.length % 2 = 1

/-- Adjacent copies share one source. The first source is supplied
    by spell, and the last source belongs to the final copy. -/
def chunks (bs : List B) : Nat → List (Label B)
  | 0 => []
  | n+1 => blocks bs ++ .S :: chunks bs n

def spell (bs : List B) (n : Nat) := Label.S :: chunks bs n

theorem after_D (bs : List B) {rest : List (Label B)} (ok : Legal .S rest) :
    Legal .D (blocks bs ++ .S :: rest) := by
  induction bs with
  | nil => exact ⟨by simp,ok⟩
  | cons b _ ih => exact ⟨by simp,by simp,by simp,ih⟩

theorem spell_reduced (bs : List B) (ne : bs ≠ []) (n : Nat) : Reduced (spell bs n) := by
  change Legal .S (chunks bs n)
  induction n with
  | zero => trivial
  | succ n ih =>
    cases bs with
    | nil => contradiction
    | cons b bs => exact ⟨by simp,by simp,by simp,after_D bs ih⟩

theorem blocks_length (bs : List B) : (blocks bs).length = 3*bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [blocks,List.length_cons,ih]
    omega

theorem spell_length (bs : List B) (n : Nat) :
    (spell bs n).length = 1 + n * (3*bs.length + 1) := by
  have total : (chunks bs n).length = n * (3*bs.length + 1) := by
    induction n with
    | zero => simp [chunks]
    | succ n ih =>
      rw [chunks,List.length_append,List.length_cons,ih,blocks_length,Nat.succ_mul n]
      omega
  rw [spell, List.length_cons, total, Nat.add_comm]

theorem even_copies (bs : List B) (ne : bs ≠ []) (n : Nat) :
    Game (spell bs (2*n)) := by
  refine ⟨spell_reduced bs ne _, ?_⟩
  rw [spell_length,Nat.mul_assoc]
  omega

namespace System

variable (F : System B V)

def copies (bs : List B) : Nat → List (Visit B V)
  | 0 => []
  | n+1 => F.pack F.seed bs ++ S :: copies bs n

def witness (bs : List B) (n : Nat) : List (Visit B V) := S :: F.copies bs n

theorem witness_labels (bs : List B) (n : Nat) : (F.witness bs n).map label = spell bs n := by
  have eq : (F.copies bs n).map label = chunks bs n := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [copies,List.map_append,F.pack_labels,List.map_cons,ih]; rfl
  exact congrArg (List.cons Label.S) eq

theorem witness_forced (bs : List B) (n : Nat) : F.Forced (F.witness bs n) := by
  have ok : F.Chain (some S) (F.copies bs n) := by
    induction n with
    | zero => trivial
    | succ _ ih => exact F.pack_chain bs (p := S) (x := F.seed) (Or.inl ⟨rfl,rfl⟩) ih
  exact ⟨F.source _ _,ok⟩

theorem witness_unique (bs : List B) (n : Nat) {w : List (Visit B V)}
    (ok : F.Forced w) (shape : w.map label = spell bs n) : w = F.witness bs n := by
  have tail : ∀ xs, F.Chain (some S) xs → xs.map label = chunks bs n → xs = F.copies bs n := by
    clear shape
    induction n with
    | zero =>
      intro xs _ eq
      cases xs with
      | nil => rfl
      | cons => contradiction
    | succ n ih =>
      intro xs chain eq
      obtain ⟨extra,rfl,more,rest⟩ := F.read_block bs (x := F.seed) (p := S)
        (Or.inl ⟨rfl,rfl⟩) xs chain (chunks bs n) eq
      rw [ih _ more rest]
      rfl
  cases w with
  | nil => contradiction
  | cons x xs =>
    cases x <;> simp [label,spell] at shape
    exact congrArg (List.cons S) (tail _ ok.2 shape)

theorem exact_reports (bs : List B) (ne : bs ≠ []) (n : Nat) :
    reports (F.witness bs n) = List.replicate n (F.run F.seed bs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [witness,copies,F.report_after_S bs ne,List.replicate_succ]
    exact congrArg (List.cons _) ih

theorem repeated (bs : List B) (ne : bs ≠ []) (n : Nat) :
    Game (spell bs (2*n)) ∧
    (∃ w, F.Forced w ∧ w.map label = spell bs (2*n)) ∧
    (∀ w, F.Forced w → w.map label = spell bs (2*n) →
      reports w = List.replicate (2*n) (F.run F.seed bs)) := by
  refine ⟨even_copies bs ne n, ⟨_,F.witness_forced bs _,F.witness_labels bs _⟩,?_⟩
  intro w ok shape
  rw [F.witness_unique bs _ ok shape]
  exact F.exact_reports bs ne _

/-- Exact equivalence at the trace level. The predicate can test a
    strictly positive signed score, provided that zero cannot pass. -/
theorem equivalence (accept : V → Prop) (zero_off : ¬ accept F.zero) :
    (∃ w, Game (w.map label) ∧ F.Forced w ∧ ∃ z ∈ reports w, accept z) ↔
    (∃ bs, bs ≠ [] ∧ accept (F.run F.seed bs)) := by
  constructor
  · rintro ⟨w,_,ok,z,hit,pass⟩
    obtain ⟨bs,ne,rfl,_⟩ := (report_iff ok z (fun eq => zero_off (eq ▸ pass))).mp hit
    exact ⟨bs,ne,pass⟩
  rintro ⟨bs,ne,pass⟩
  obtain ⟨game,⟨w,ok,labels⟩,all⟩ := F.repeated bs ne 1
  refine ⟨w, labels.symm ▸ game, ok, F.run F.seed bs, ?_, pass⟩
  rw [all _ ok labels]
  exact List.Mem.head _

end System

/-- The smallest odd length that can accommodate a nonempty product
    of m symbols, counting the initial and final source. -/
def needed (m : Nat) := if m % 2 = 0 then 3*m + 3 else 3*m + 2

theorem needed_odd (m : Nat) : needed m % 2 = 1 := by
  unfold needed
  split <;> omega

namespace System

variable {F : System B V} {w : List (Visit B V)}

theorem contains_length {bs : List B} (present : Contains w bs) :
    3*bs.length + 2 ≤ w.length := by
  obtain ⟨pre,post,eq⟩ := present
  have size := congrArg List.length eq
  simp only [code,List.length_map,List.length_append,List.length_cons,blocks_length] at size
  omega

theorem lower_length {bs : List B} (game : Game (w.map label))
    (present : Contains w bs ∨ Contains w.reverse bs) : needed bs.length ≤ w.length := by
  have raw : 3*bs.length + 2 ≤ w.length := by
    rcases present with h | h
    · exact contains_length h
    simpa using contains_length h
  have odd := game.2
  rw [List.length_map] at odd
  unfold needed
  split <;> omega

variable (F)

/-- If the number of symbols is even, append A after the closing
    source. Otherwise the single coded occurrence is already odd. -/
theorem one_copy (bs : List B) (ne : bs ≠ []) :
    ∃ w, F.Forced w ∧ Game (w.map label) ∧ w.length = needed bs.length ∧
      reports w = [F.run F.seed bs] := by
  let extra : List (Visit B V) := if bs.length % 2 = 0 then [A (F.shrink F.seed)] else []
  let w := S :: (F.pack F.seed bs ++ S :: extra)
  have tail : F.Chain (some S) extra ∧ Legal Label.S (extra.map label) ∧ reports (S :: extra) = [] := by
    dsimp only [extra]
    split
    · exact ⟨⟨⟨fun _ => rfl,fun bad => by contradiction⟩,trivial⟩,
        ⟨by simp [label],trivial⟩,rfl⟩
    exact ⟨trivial,trivial,rfl⟩
  have len : w.length = needed bs.length := by
    dsimp only [w]
    rw [List.length_cons,List.length_append,F.pack_length,List.length_cons]
    dsimp only [needed,extra]
    split <;> simp <;> omega
  refine ⟨w,⟨F.source _ _,F.pack_chain bs (p := S) (x := F.seed) (Or.inl ⟨rfl,rfl⟩) tail.1⟩,
    ⟨?_,?_⟩,len,?_⟩
  · change Legal Label.S ((F.pack F.seed bs ++ S :: extra).map label)
    rw [List.map_append,F.pack_labels,List.map_cons]
    cases bs with
    | nil => contradiction
    | cons b rest => exact ⟨by simp,by simp,by simp,after_D rest tail.2.1⟩
  · rw [List.length_map,len]
    exact needed_odd _
  · exact (F.report_after_S bs ne extra).trans (congrArg (List.cons _) tail.2.2)

/-- Sharp conversion of a bounded search on named crossing words to
    a bounded search on source strings. Both implications use actual
    occurrence lists with their own values at every visit. -/
theorem length_iff (accept : V → Prop) (zero_off : ¬ accept F.zero) (limit : Nat) :
    (∃ w, Game (w.map label) ∧ F.Forced w ∧ w.length ≤ limit ∧ ∃ z ∈ reports w, accept z) ↔
    (∃ bs, bs ≠ [] ∧ needed bs.length ≤ limit ∧ accept (F.run F.seed bs)) := by
  constructor
  · rintro ⟨w,game,ok,bound,z,hit,pass⟩
    obtain ⟨bs,ne,rfl,present⟩ := (report_iff ok z (fun eq => zero_off (eq ▸ pass))).mp hit
    exact ⟨bs,ne,Nat.le_trans (lower_length game present) bound,pass⟩
  rintro ⟨bs,ne,bound,pass⟩
  obtain ⟨w,ok,game,len,report⟩ := F.one_copy bs ne
  exact ⟨w,game,ok,by rw [len]; exact bound,_,by rw [report]; exact List.Mem.head _,pass⟩

end System

/-! Solving the occurrence equations. At a collision, a chosen function
    combines the two incoming values. For the geometric model this is
    the coordinatewise maximum. The solver and its uniqueness proof
    work for any fixed function. -/

def attach (x : V) : Label B → Visit B V
  | .S => S
  | .A => A x
  | .X b => X b x
  | .D => D x

theorem attach_label (x : V) (l : Label B) : label (attach x l) = l := by
  cases l <;> rfl

namespace System

variable (F : System B V) (mix : V → V → V)

def combine : Option V → Option V → V
  | some x, some y => mix x y
  | some x, none | none, some x => x
  | none, none => F.zero

def Balanced (left : Option (Visit B V)) : List (Visit B V) → Prop
  | [] => True
  | x :: rest =>
      F.value x = F.combine mix (F.incoming x left) (F.incoming x rest.head?) ∧
      Balanced (some x) rest

theorem obeys (left : Option (Visit B V)) (w : List (Visit B V))
    (h : F.Balanced mix left w) : F.Chain left w := by
  induction w generalizing left with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨eq,tail⟩ := h
    refine ⟨⟨?_,?_⟩,ih _ tail⟩
    · intro silent
      rw [eq,silent,fromNeighbor]
      cases F.incoming x left <;> rfl
    intro silent
    rw [eq,silent,fromNeighbor]
    cases F.incoming x rest.head? <;> rfl

/-- What the first visit of a suffix would be if the left edge were
    absent. Its value can only influence the previous visit when that
    edge actually carries information towards the left. -/
def look : List (Label B) → Option (Visit B V)
  | [] => none
  | l :: ls => some (attach (F.fromNeighbor (attach F.zero l) (look ls)) l)

theorem input_tag (x y : V) (a : Label B) (left : Option (Visit B V)) :
    F.incoming (attach x a) left = F.incoming (attach y a) left := by
  cases a <;> cases left with
  | none => rfl
  | some v => cases v <;> rfl

theorem into_head (x : Visit B V) (left : Option (Visit B V)) :
    F.incoming (attach F.zero (label x)) left = F.incoming x left := by
  cases x <;> cases left with
  | none => rfl
  | some v => cases v <;> rfl

theorem tail_value (x : Visit B V) (rest : List (Visit B V))
    (h : F.Chain (some x) rest) :
    F.incoming x rest.head? = F.incoming x (F.look (rest.map label)) := by
  induction rest generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have rec := ih y h.2
    by_cases off : F.incoming y (some x) = none
    · have v := h.1.2 off
      unfold fromNeighbor at v
      rw [rec] at v
      rw [List.map_cons,look,fromNeighbor,F.into_head]
      have actual : attach (F.value y) (label y) = y := by cases y <;> rfl
      rw [← v, actual]
      rfl
    have eq := F.no_reverse off
    rw [List.head?_cons,eq,List.map_cons,look]
    symm
    apply F.no_reverse
    rw [F.input_tag _ F.zero,F.into_head]
    exact off

def fill (left : Option (Visit B V)) : List (Label B) → List (Visit B V)
  | [] => []
  | l :: ls =>
    let u := attach F.zero l
    let x := attach (F.combine mix (F.incoming u left) (F.incoming u (F.look ls))) l
    x :: fill (some x) ls

theorem solve (left : Option (Visit B V)) (ls : List (Label B)) :
    (F.fill mix left ls).map label = ls ∧ F.Balanced mix left (F.fill mix left ls) := by
  induction ls generalizing left with
  | nil => exact ⟨rfl,trivial⟩
  | cons l ls ih =>
    let u := attach F.zero l
    let z := F.combine mix (F.incoming u left) (F.incoming u (F.look ls))
    let x := attach z l
    let rest := F.fill mix (some x) ls
    have tail : rest.map label = ls ∧ F.Balanced mix (some x) rest := ih (some x)
    have eq := F.tail_value x rest (F.obeys mix _ _ tail.2)
    rw [tail.1] at eq
    change (x :: rest).map label = l :: ls ∧ F.Balanced mix left (x :: rest)
    refine ⟨?_,?_,tail.2⟩
    · rw [List.map_cons,tail.1,attach_label]
    rw [eq]
    change F.value (attach z l) = F.combine mix (F.incoming (attach z l) left)
      (F.incoming (attach z l) (F.look ls))
    rw [F.input_tag z F.zero, F.input_tag z F.zero]
    cases l with
    | S =>
      dsimp only [z,u,attach]
      cases left <;> cases F.look ls <;> rfl
    | _ => rfl

theorem unique_fill (left : Option (Visit B V)) (w : List (Visit B V))
    (ok : F.Balanced mix left w) :
    F.fill mix left (w.map label) = w := by
  induction w generalizing left with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨eq,h⟩ := ok
    rw [F.tail_value x xs (F.obeys mix _ _ h)] at eq
    have actual : attach (F.value x) (label x) = x := by cases x <;> rfl
    rw [List.map_cons,fill]
    simp only [F.into_head,← eq,actual,ih (some x) h]

theorem realized (ls : List (Label B)) :
    ∃ w, w.map label = ls ∧ F.Forced w ∧ F.Balanced mix none w := by
  obtain ⟨shape,ok⟩ := F.solve mix none ls
  exact ⟨_,shape,F.obeys mix _ _ ok,ok⟩

end System

namespace System

variable (F : System B V) (mix : V → V → V)

/-- The solution of the collision equations has the same sharp
    distinguishing length as the weaker local forcing rule. -/
theorem solved_length (accept : V → Prop) (zero_off : ¬ accept F.zero) (limit : Nat) :
    (∃ ls, Game ls ∧ ls.length ≤ limit ∧ ∃ z ∈ reports (F.fill mix none ls), accept z) ↔
    (∃ bs, bs ≠ [] ∧ needed bs.length ≤ limit ∧ accept (F.run F.seed bs)) := by
  constructor
  · rintro ⟨ls,game,bound,hit⟩
    obtain ⟨shape,balanced⟩ := F.solve mix none ls
    have ok := F.obeys mix _ _ balanced
    have len := congrArg List.length shape
    rw [List.length_map] at len
    exact (F.length_iff accept zero_off limit).mp
      ⟨_,shape.symm ▸ game,ok,by rw [len]; exact bound,hit⟩
  rintro ⟨bs,ne,bound,pass⟩
  obtain ⟨w,ok,game,len,hit⟩ := F.one_copy bs ne
  obtain ⟨shape,balanced⟩ := F.solve mix none (w.map label)
  have solved := F.obeys mix _ _ balanced
  have real : F.run F.seed bs ≠ F.zero := fun eq => zero_off (eq ▸ pass)
  obtain ⟨ys,pos,eq,occurs⟩ := (report_iff ok _ real).mp
    (show F.run F.seed bs ∈ reports w by rw [hit]; exact List.Mem.head _)
  have same : Contains (F.fill mix none (w.map label)) ys ∨
      Contains (F.fill mix none (w.map label)).reverse ys := by
    simpa only [Contains,List.map_reverse,shape] using occurs
  refine ⟨w.map label,game,?_,_,detect solved pos same,eq ▸ pass⟩
  rw [List.length_map,len]
  exact bound

/-- Each repeated code has exactly one detector contact per copy at
    the full product value, even after completing all collisions. -/
theorem solved_repetitions (bs : List B) (ne : bs ≠ []) (n : Nat) :
    reports (F.fill mix none (spell bs n)) = List.replicate n (F.run F.seed bs) := by
  obtain ⟨shape,balanced⟩ := F.solve mix none (spell bs n)
  rw [F.witness_unique bs n (F.obeys mix _ _ balanced) shape]
  exact F.exact_reports bs ne n

universe t
variable {U : Type t}

/-- The two local simulation laws suffice for the full discounted
    product formula. With probability rows, encode i x is the row x
    multiplied by the i-th power of the discount. -/
theorem discount (encode : Nat → U → V) (next : U → B → U)
    (link : ∀ i x, F.shrink (encode i x) = encode (i+1) x)
    (symbol : ∀ i x b, F.emit b (encode i x) = encode (i+1) (next x b))
    (bs : List B) (i : Nat) (x : U) :
    F.run (encode i x) bs = encode (i + 3*bs.length) (bs.foldl next x) := by
  induction bs generalizing i x with
  | nil => simp [run]
  | cons b bs ih =>
    rw [run,step,link,link,symbol,ih,List.foldl_cons,List.length_cons]
    have eq : i+1+1+1+3*bs.length = i+3*(bs.length+1) := by omega
    rw [eq]

/-- Lift the exact length threshold through a state representation that
    preserves acceptance under discounting. -/
theorem source_length (encode : Nat → U → V) (next : U → B → U)
    (link : ∀ i x, F.shrink (encode i x) = encode (i+1) x)
    (symbol : ∀ i x b, F.emit b (encode i x) = encode (i+1) (next x b))
    (start : U) (seed : F.seed = encode 0 start)
    (accept : V → Prop) (pass : U → Prop) (zero_off : ¬ accept F.zero)
    (preserved : ∀ i x, accept (encode i x) ↔ pass x) (limit : Nat) :
    (∃ ls, Game ls ∧ ls.length ≤ limit ∧ ∃ z ∈ reports (F.fill mix none ls), accept z) ↔
    (∃ bs, bs ≠ [] ∧ needed bs.length ≤ limit ∧ pass (List.foldl next start bs)) := by
  rw [F.solved_length mix accept zero_off limit]
  have eq (bs : List B) : accept (F.run F.seed bs) ↔ pass (bs.foldl next start) := by
    rw [seed, F.discount encode next link symbol, preserved]
  simp only [eq]

end System

end OrbitTrace
