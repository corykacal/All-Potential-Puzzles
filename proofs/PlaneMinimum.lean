/-!
The obstruction for a pair of six-vertex planes glued along 014.
A row may use any commutative associative additive price type. The only
cut property used is that two accepted scores and two rejected scores
cannot have the same sum. Nonnegativity is unnecessary for the lower bound.
-/
namespace PlaneMinimum
set_option synthInstance.maxSize 4096

inductive Cell | a | b | c | d | e | f | g | h | i
  deriving DecidableEq

abbrev Grid := Cell → Bool

def pack (a b c d e f g h i : Bool) : Grid
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f
  | .g => g
  | .h => h
  | .i => i

theorem unpack (g : Grid) : pack (g .a) (g .b) (g .c) (g .d) (g .e) (g .f) (g .g) (g .h) (g .i) = g := by
  funext x
  cases x <;> rfl

def total (g : Grid) : Nat :=
  (g .a).toNat + (g .b).toNat + (g .c).toNat + (g .d).toNat +
  (g .e).toNat + (g .f).toNat + (g .g).toNat + (g .h).toNat + (g .i).toNat

def transpose (g : Grid) := pack (g .a) (g .d) (g .g) (g .b) (g .e) (g .h) (g .c) (g .f) (g .i)

/-- Each implication forbids rejecting two demands together. -/
abbrev PlanePairs (g : Grid) : Prop :=
  (g .a = true → g .d = false) ∧
  (g .a = true → g .e = false) ∧
  (g .a = true → g .f = false) ∧
  (g .a = true → g .g = false) ∧
  (g .a = true → g .i = false) ∧
  (g .b = true → g .c = false) ∧
  (g .b = true → g .d = false) ∧
  (g .b = true → g .f = false) ∧
  (g .b = true → g .g = false) ∧
  (g .b = true → g .h = false) ∧
  (g .c = true → g .e = false) ∧
  (g .c = true → g .f = false) ∧
  (g .c = true → g .h = false) ∧
  (g .c = true → g .i = false) ∧
  (g .d = true → g .e = false) ∧
  (g .d = true → g .g = false) ∧
  (g .d = true → g .h = false) ∧
  (g .e = true → g .h = false) ∧
  (g .e = true → g .i = false) ∧
  (g .f = true → g .g = false) ∧
  (g .f = true → g .i = false) ∧
  (g .g = true → g .h = false) ∧
  (g .g = true → g .i = false) ∧
  (g .h = true → g .i = false)

abbrev Unanchored (g : Grid) : Prop :=
  g .a = false ∧ g .b = false ∧ g .c = false ∧ g .d = false ∧ g .e = false ∧ g .f = false

abbrev PlaneBudget (g : Grid) : Prop :=
  total g ≤ 2 ∧ (Unanchored g → total g ≤ 1)

set_option maxHeartbeats 3000000 in
theorem plane_budget (g : Grid) (h : PlanePairs g) : PlaneBudget g := by
  have check : ∀ a b c d e f g h i : Bool,
      let t := pack a b c d e f g h i
      PlanePairs t → PlaneBudget t := by decide
  rw [← unpack g] at h ⊢
  exact check _ _ _ _ _ _ _ _ _ h

abbrev CrossPairs (g : Grid) : Prop :=
  (g .a = true → g .e = false) ∧
  (g .a = true → g .f = false) ∧
  (g .a = true → g .h = false) ∧
  (g .a = true → g .i = false) ∧
  (g .b = true → g .d = false) ∧
  (g .b = true → g .f = false) ∧
  (g .b = true → g .g = false) ∧
  (g .b = true → g .i = false) ∧
  (g .c = true → g .d = false) ∧
  (g .c = true → g .e = false) ∧
  (g .c = true → g .g = false) ∧
  (g .c = true → g .h = false) ∧
  (g .d = true → g .h = false) ∧
  (g .d = true → g .i = false) ∧
  (g .e = true → g .g = false) ∧
  (g .e = true → g .i = false) ∧
  (g .f = true → g .g = false) ∧
  (g .f = true → g .h = false)

abbrev Only0 (g : Grid) : Prop :=
  g .d = false ∧ g .e = false ∧ g .f = false ∧ g .g = false ∧ g .h = false ∧ g .i = false

abbrev Only1 (g : Grid) : Prop :=
  g .a = false ∧ g .b = false ∧ g .c = false ∧ g .g = false ∧ g .h = false ∧ g .i = false

abbrev Only2 (g : Grid) : Prop :=
  g .a = false ∧ g .b = false ∧ g .c = false ∧ g .d = false ∧ g .e = false ∧ g .f = false

abbrev Single (g : Grid) : Prop := Only0 g ∨ Only1 g ∨ Only2 g

abbrev Full (g : Grid) : Prop :=
  (g .a = true ∧ g .b = true ∧ g .c = true) ∨
  (g .d = true ∧ g .e = true ∧ g .f = true) ∨
  (g .g = true ∧ g .h = true ∧ g .i = true)

abbrev CrossBudget (g : Grid) : Prop :=
  total g ≤ 3 ∧
  (Single g → Single (transpose g) → total g ≤ 1) ∧
  (total g = 3 → (Full g ∧ ¬Single (transpose g)) ∨
    (Full (transpose g) ∧ ¬Single g)) ∧
  (Full g → ¬Full (transpose g))

set_option maxHeartbeats 3000000 in
theorem cross_budget (g : Grid) (h : CrossPairs g) : CrossBudget g := by
  have check : ∀ a b c d e f g h i : Bool,
      let t := pack a b c d e f g h i
      CrossPairs t → CrossBudget t := by decide
  rw [← unpack g] at h ⊢
  exact check _ _ _ _ _ _ _ _ _ h

variable {G : Type} [Add G]

/-- For a threshold b, q x says that x exceeds b. -/
def Cut (q : G → Bool) : Prop :=
  ∀ {a b c d : G}, q a = false → q b = false → c+d = a+b → q c = true → q d = false

/-- An ordinary separating threshold in a strictly additive order suffices. -/
theorem additive_cut [LT G] {q : G → Bool}
    (irreflexive : ∀ a : G, ¬a<a)
    (increase : ∀ a b c d : G, a<c → b<d → a+b<c+d)
    (separates : ∀ a b, q a = false → q b = true → a<b) : Cut q := by
  intro a b c d h k eq r
  cases hd : q d with
  | false => rfl
  | true =>
    have less := increase a b c d (separates a c h r) (separates b d k hd)
    rw [eq] at less
    exact (irreflexive _ less).elim

theorem nat_cut (limit : Nat) : Cut (fun n => decide (n > limit)) := by
  intro a b c d h k eq r
  simp at h k r ⊢
  omega

/-- x,y,z are the shared vertices 0,1,4. The private vertices p,s,r
    are indexed by 2,3,5 in each copy. -/
structure Plane (q : G → Bool) (x y z p s r : G) : Prop where
  f014 : q (x+y+z) = false
  f015 : q (x+y+r) = false
  f023 : q (x+p+s) = false
  f025 : q (x+p+r) = false
  f034 : q (x+s+z) = false
  f123 : q (y+p+s) = false
  f124 : q (y+p+z) = false
  f135 : q (y+s+r) = false
  f245 : q (p+z+r) = false
  f345 : q (s+z+r) = false
  f02 : q (x+p) = false
  f03 : q (x+s) = false
  f05 : q (x+r) = false
  f12 : q (y+p) = false
  f13 : q (y+s) = false
  f15 : q (y+r) = false
  f24 : q (p+z) = false
  f34 : q (s+z) = false
  f45 : q (z+r) = false
  f23 : q (p+s) = false
  f25 : q (p+r) = false
  f35 : q (s+r) = false

def localGrid (q : G → Bool) (x y z p s r : G) :=
  pack (q (x+y+p)) (q (x+p+z)) (q (x+y+s)) (q (y+s+z))
    (q (x+z+r)) (q (y+z+r)) (q (x+s+r)) (q (y+p+r)) (q (p+s+z))

def cross (q : G → Bool) (p s r u v w : G) :=
  pack (q (p+u)) (q (p+v)) (q (p+w)) (q (s+u))
    (q (s+v)) (q (s+w)) (q (r+u)) (q (r+v)) (q (r+w))

variable [Std.Associative ((· + ·) : G → G → G)] [Std.Commutative ((· + ·) : G → G → G)]
variable {q : G → Bool} {x y z p s r u v w : G}

theorem plane_trades (h : Cut q) (P : Plane q x y z p s r) :
    PlanePairs (localGrid q x y z p s r) := by
  unfold PlanePairs localGrid
  dsimp only [pack]
  exact ⟨
    h P.f014 P.f123 (by ac_rfl),
    h P.f014 P.f025 (by ac_rfl),
    h P.f015 P.f124 (by ac_rfl),
    h P.f015 P.f023 (by ac_rfl),
    h P.f023 P.f124 (by ac_rfl),
    h P.f014 P.f023 (by ac_rfl),
    h P.f034 P.f124 (by ac_rfl),
    h P.f014 P.f245 (by ac_rfl),
    h P.f025 P.f034 (by ac_rfl),
    h P.f025 P.f124 (by ac_rfl),
    h P.f015 P.f034 (by ac_rfl),
    h P.f014 P.f135 (by ac_rfl),
    h P.f015 P.f123 (by ac_rfl),
    h P.f034 P.f123 (by ac_rfl),
    h P.f014 P.f345 (by ac_rfl),
    h P.f034 P.f135 (by ac_rfl),
    h P.f124 P.f135 (by ac_rfl),
    h P.f015 P.f245 (by ac_rfl),
    h P.f034 P.f245 (by ac_rfl),
    h P.f015 P.f345 (by ac_rfl),
    h P.f124 P.f345 (by ac_rfl),
    h P.f025 P.f135 (by ac_rfl),
    h P.f023 P.f345 (by ac_rfl),
    h P.f123 P.f245 (by ac_rfl)⟩

def Sub (g f : Grid) := ∀ ix, g ix = true → f ix = true

def crossWeight (p s r u v w : G) : Cell → G
  | .a => (p+u)
  | .b => (p+v)
  | .c => (p+w)
  | .d => (s+u)
  | .e => (s+v)
  | .f => (s+w)
  | .g => (r+u)
  | .h => (r+v)
  | .i => (r+w)

theorem crosses (h : Cut q) (P : Plane q x y z p s r)
    (Q : Plane q x y z u v w) {g : Grid} (sel : Sub g (cross q p s r u v w)) :
    CrossPairs g := by
  have get (ix : Cell) (witness : g ix = true) :
      q (crossWeight p s r u v w ix) = true := by
    cases ix <;> exact sel _ witness
  have sub {ix j : Cell} {a b : G} (ha : q a = false) (hb : q b = false)
      (eq : crossWeight p s r u v w ix + crossWeight p s r u v w j = a+b)
      (hi : g ix = true) : g j = false := by
    cases hj : g j with
    | false => rfl
    | true => exact (Bool.false_eq_true.mp ((h ha hb eq (get ix hi)).symm.trans (get j hj))).elim
  exact ⟨
    sub P.f23 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f23 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f23 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f23 Q.f35 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f35 (by simp only [crossWeight]; ac_rfl),
    sub P.f23 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f23 Q.f35 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f25 Q.f35 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f23 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f35 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f25 (by simp only [crossWeight]; ac_rfl),
    sub P.f35 Q.f35 (by simp only [crossWeight]; ac_rfl)⟩

/-- A selected crossing with an endpoint outside an anchor trades against
    a triangle on this plane and a public-private edge on the other. -/
theorem anchors (h : Cut q) (P : Plane q x y z p s r)
    (Q : Plane q x y z u v w) {g : Grid} (sel : Sub g (cross q p s r u v w))
    (hm : ¬Single g) : Unanchored (localGrid q x y z p s r) := by
  have ban {a b t : G} {j : Cell} (hit : q t = true) (ha : q a = false)
      (hb : q b = false) (eq : t + crossWeight p s r u v w j = a+b) : g j = false := by
    have block := h ha hb eq hit
    cases hj : g j with
    | false => rfl
    | true =>
      have wrong : q (crossWeight p s r u v w j) = true := by
        cases j <;> exact sel _ hj
      exact (Bool.false_eq_true.mp (block.symm.trans wrong)).elim
  have byHit {t : G} (showSingle : q t = true → Single g) : q t = false := by
    cases he : q t with
    | false => rfl
    | true => exact (hm (showSingle he)).elim
  unfold Unanchored localGrid
  dsimp only [pack]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply byHit
    intro hit
    left
    exact ⟨
        ban hit P.f023 Q.f12 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f13 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f15 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f12 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f13 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f15 (by simp only [crossWeight]; ac_rfl)⟩
  · apply byHit
    intro hit
    left
    exact ⟨
        ban hit P.f023 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f45 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f45 (by simp only [crossWeight]; ac_rfl)⟩
  · apply byHit
    intro hit
    right; left
    exact ⟨
        ban hit P.f023 Q.f12 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f13 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f023 Q.f15 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f02 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f03 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f05 (by simp only [crossWeight]; ac_rfl)⟩
  · apply byHit
    intro hit
    right; left
    exact ⟨
        ban hit P.f123 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f123 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f123 Q.f45 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f45 (by simp only [crossWeight]; ac_rfl)⟩
  · apply byHit
    intro hit
    right; right
    exact ⟨
        ban hit P.f025 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f025 Q.f45 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f345 Q.f02 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f345 Q.f03 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f345 Q.f05 (by simp only [crossWeight]; ac_rfl)⟩
  · apply byHit
    intro hit
    right; right
    exact ⟨
        ban hit P.f245 Q.f12 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f245 Q.f13 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f245 Q.f15 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f24 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f34 (by simp only [crossWeight]; ac_rfl),
        ban hit P.f135 Q.f45 (by simp only [crossWeight]; ac_rfl)⟩

omit [Std.Associative ((· + ·) : G → G → G)] in
theorem transpose_sub {g : Grid} (sel : Sub g (cross q p s r u v w)) :
    Sub (transpose g) (cross q u v w p s r) := by
  have swap : transpose (cross q p s r u v w) = cross q u v w p s r := by
    simp only [transpose,cross,pack,Std.Commutative.comm u p,Std.Commutative.comm v p,
      Std.Commutative.comm w p,Std.Commutative.comm u s,Std.Commutative.comm v s,
      Std.Commutative.comm w s,Std.Commutative.comm u r,Std.Commutative.comm v r,
      Std.Commutative.comm w r]
  rw [← swap]
  intro j he
  cases j <;> exact sel _ he

/-- Pay one for each selected crossing. A row has room for at most one
    crossing plus two units per missing local rejection. In a direction
    with no full line, a missing rejection only frees one unit. -/
theorem budget {g : Grid} {l r : Nat} (cert : CrossBudget g)
    (hl : l ≤ 2) (hr : r ≤ 2) (pl : ¬Single g → l ≤ 1)
    (pr : ¬Single (transpose g) → r ≤ 1) :
    (¬Full (transpose g) → total g + l + 2*r ≤ 7) ∧
    (¬Full g → total g + 2*l + r ≤ 7) := by
  obtain ⟨bound,tiny,large,_⟩ := cert
  have both : total g ≥ 2 → l ≤ 1 ∨ r ≤ 1 := by
    intro two
    rcases Decidable.em (Single g) with hs|hs
    · exact Or.inr (pr (fun ht => by have := tiny hs ht; omega))
    · exact Or.inl (pl hs)
  rcases Decidable.em (total g = 3) with top|top
  · rcases large top with ha|hb
    · have := pr ha.2
      exact ⟨fun _ => by omega, fun n => (n ha.1).elim⟩
    · have := pl hb.2
      exact ⟨fun n => (n hb.1).elim, fun _ => by omega⟩
  rcases Nat.lt_or_ge (total g) 2 with small|big
  · exact ⟨fun _ => by omega,fun _ => by omega⟩
  rcases both big with low|low <;> exact ⟨fun _ => by omega,fun _ => by omega⟩

/-- The nine prices of one row. a,b,c label the common triangle. -/
structure Row (G : Type) [Add G] where
  a : G
  b : G
  c : G
  l0 : G
  l1 : G
  l2 : G
  r0 : G
  r1 : G
  r2 : G
  reject : G → Bool
  cut : Cut reject
  leftOK : Plane reject a b c l0 l1 l2
  rightOK : Plane reject a b c r0 r1 r2

namespace Row

variable (T : Row G)

def left := localGrid T.reject T.a T.b T.c T.l0 T.l1 T.l2
def right := localGrid T.reject T.a T.b T.c T.r0 T.r1 T.r2
def grid := cross T.reject T.l0 T.l1 T.l2 T.r0 T.r1 T.r2

theorem row_budget {g : Grid} (h : Sub g T.grid) :
    (¬Full (transpose g) → total g + total T.left + 2*total T.right ≤ 7) ∧
    (¬Full g → total g + 2*total T.left + total T.right ≤ 7) := by
  have l := plane_budget T.left (plane_trades T.cut T.leftOK)
  have k := plane_budget T.right (plane_trades T.cut T.rightOK)
  exact budget (cross_budget g (crosses T.cut T.leftOK T.rightOK h)) l.1 k.1
    (fun hm => l.2 (anchors T.cut T.leftOK T.rightOK h hm))
    (fun hm => k.2 (anchors T.cut T.rightOK T.leftOK (transpose_sub h) hm))

end Row

abbrev Covers (L : Fin 5 → Grid) := ∀ j : Cell, ∃ n, L n j = true

def volume (L : Fin 5 → Grid) :=
  total (L 0) + total (L 1) + total (L 2) + total (L 3) + total (L 4)

theorem nine {L : Fin 5 → Grid} (h : Covers L) : 9 ≤ volume L := by
  have once (j : Cell) : 1 ≤ (L 0 j).toNat + (L 1 j).toNat + (L 2 j).toNat +
      (L 3 j).toNat + (L 4 j).toNat := by
    obtain ⟨n,yes⟩ := h j
    have cases5 : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases cases5 with rfl|rfl|rfl|rfl|rfl <;> rw [yes] <;> simp [Bool.toNat] <;> omega
  have ha := once .a
  have hb := once .b
  have hc := once .c
  have hd := once .d
  have he := once .e
  have hf := once .f
  have hg := once .g
  have hh := once .h
  have hi := once .i
  unfold volume total
  omega

def chosen (pick : Cell → Fin 5) (n : Fin 5) (j : Cell) := decide (pick j = n)

theorem choose {L : Fin 5 → Grid} (h : Covers L) :
    ∃ pick : Cell → Fin 5, ∀ n, Sub (chosen pick n) (L n) := by
  obtain ⟨pa,ha⟩ := h .a
  obtain ⟨pb,hb⟩ := h .b
  obtain ⟨pc,hc⟩ := h .c
  obtain ⟨pd,hd⟩ := h .d
  obtain ⟨pe,he⟩ := h .e
  obtain ⟨pf,hf⟩ := h .f
  obtain ⟨pg,hg⟩ := h .g
  obtain ⟨ph,hh⟩ := h .h
  obtain ⟨pi,hi⟩ := h .i
  let pick : Cell → Fin 5
    | .a => pa
    | .b => pb
    | .c => pc
    | .d => pd
    | .e => pe
    | .f => pf
    | .g => pg
    | .h => ph
    | .i => pi
  refine ⟨pick,?_⟩
  intro n j he
  have eq := of_decide_eq_true he
  subst n
  cases j <;> assumption

theorem crossing {g f : Grid} (a : Full g) (b : Full (transpose f)) :
    ∃ j, g j = true ∧ f j = true := by
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact ⟨.a,a.1,b.1⟩
  · exact ⟨.b,a.2.1,b.1⟩
  · exact ⟨.c,a.2.2,b.1⟩
  · exact ⟨.d,a.1,b.2.1⟩
  · exact ⟨.e,a.2.1,b.2.1⟩
  · exact ⟨.f,a.2.2,b.2.1⟩
  · exact ⟨.g,a.1,b.2.2⟩
  · exact ⟨.h,a.2.1,b.2.2⟩
  · exact ⟨.i,a.2.2,b.2.2⟩

/-- A full row of the grid meets every full column. We assigned each
    crossing to only one test, and one test cannot receive both. -/
theorem one_axis (pick : Cell → Fin 5) (h : ∀ n, CrossPairs (chosen pick n)) :
    (∀ n, ¬Full (chosen pick n)) ∨ (∀ n, ¬Full (transpose (chosen pick n))) := by
  have cases5 : (∃ n, Full (chosen pick n)) ∨ (∀ n, ¬Full (chosen pick n)) := by
    rcases Decidable.em (Full (chosen pick 0)) with hit|h0
    · exact Or.inl ⟨0,hit⟩
    rcases Decidable.em (Full (chosen pick 1)) with hit|h1
    · exact Or.inl ⟨1,hit⟩
    rcases Decidable.em (Full (chosen pick 2)) with hit|h2
    · exact Or.inl ⟨2,hit⟩
    rcases Decidable.em (Full (chosen pick 3)) with hit|h3
    · exact Or.inl ⟨3,hit⟩
    rcases Decidable.em (Full (chosen pick 4)) with hit|h4
    · exact Or.inl ⟨4,hit⟩
    right
    intro n
    have hn : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> assumption
  rcases cases5 with any|none
  · right
    obtain ⟨n,hn⟩ := any
    intro m hm
    obtain ⟨j,i1,i2⟩ := crossing hn hm
    have eq : n = m := (of_decide_eq_true i1).symm.trans (of_decide_eq_true i2)
    subst m
    exact (cross_budget _ (h n)).2.2.2 hn hm
  · exact Or.inl none

/-- The weighted count needs 36 units, but five rows supply only 35.
    No row has to reject the all-private triangles for this conclusion. -/
theorem five_impossible (T : Fin 5 → Row G)
    (hl : Covers (fun n => (T n).left))
    (hr : Covers (fun n => (T n).right))
    (hc : Covers (fun n => (T n).grid)) : False := by
  obtain ⟨pick,sel⟩ := choose hc
  have cov : Covers (chosen pick) := fun j => ⟨pick j,by simp [chosen]⟩
  have vl := nine hl
  have vr := nine hr
  have vc := nine cov
  simp only [volume] at vl vr vc
  have each (n : Fin 5) := (T n).row_budget (sel n)
  have cert (n : Fin 5) : CrossPairs (chosen pick n) :=
    crosses (T n).cut (T n).leftOK (T n).rightOK (sel n)
  rcases one_axis pick cert with a|b
  · have h0 := (each 0).2 (a 0)
    have h1 := (each 1).2 (a 1)
    have h2 := (each 2).2 (a 2)
    have h3 := (each 3).2 (a 3)
    have h4 := (each 4).2 (a 4)
    omega
  · have h0 := (each 0).1 (b 0)
    have h1 := (each 1).1 (b 1)
    have h2 := (each 2).1 (b 2)
    have h3 := (each 3).1 (b 3)
    have h4 := (each 4).1 (b 4)
    omega

/-- Cell a through i now index the numbered vertices 0 through 8.
    The support code is the sum of the corresponding powers of two. -/
def code (g : Grid) :=
  (g .a).toNat * 1 +
  (g .b).toNat * 2 +
  (g .c).toNat * 4 +
  (g .d).toNat * 8 +
  (g .e).toNat * 16 +
  (g .f).toNat * 32 +
  (g .g).toNat * 64 +
  (g .h).toNat * 128 +
  (g .i).toNat * 256

def mask (n : Nat) : Grid :=
  pack (n &&& 1 != 0)
    (n &&& 2 != 0)
    (n &&& 4 != 0)
    (n &&& 8 != 0)
    (n &&& 16 != 0)
    (n &&& 32 != 0)
    (n &&& 64 != 0)
    (n &&& 128 != 0)
    (n &&& 256 != 0)

/-- The nineteen maximal faces in this order:
    014 015 023 025 034 123 124 135 245 345
        018 067 068 047 167 146 178 468 478.
    A support fits a face when masking by that face leaves it fixed. -/
def legal (g : Grid) : Bool :=
  let n := code g
  (n &&& 19 == n) ||
  (n &&& 35 == n) ||
  (n &&& 13 == n) ||
  (n &&& 37 == n) ||
  (n &&& 25 == n) ||
  (n &&& 14 == n) ||
  (n &&& 22 == n) ||
  (n &&& 42 == n) ||
  (n &&& 52 == n) ||
  (n &&& 56 == n) ||
  (n &&& 259 == n) ||
  (n &&& 193 == n) ||
  (n &&& 321 == n) ||
  (n &&& 145 == n) ||
  (n &&& 194 == n) ||
  (n &&& 82 == n) ||
  (n &&& 386 == n) ||
  (n &&& 336 == n) ||
  (n &&& 400 == n)

variable [OfNat G 0] [Std.LawfulIdentity ((· + ·) : G → G → G) (0:G)]

structure Price (G : Type) [Add G] where
  w : Cell → G
  q : G → Bool
  cut : Cut q

namespace Price

def score (T : Price G) (g : Grid) : G :=
  (if g .a then T.w .a else 0) +
  (if g .b then T.w .b else 0) +
  (if g .c then T.w .c else 0) +
  (if g .d then T.w .d else 0) +
  (if g .e then T.w .e else 0) +
  (if g .f then T.w .f else 0) +
  (if g .g then T.w .g else 0) +
  (if g .h then T.w .h else 0) +
  (if g .i then T.w .i else 0)

def Exact {n : Nat} (T : Fin n → Price G) :=
  ∀ g, legal g = false ↔ ∃ j, (T j).q ((T j).score g) = true

omit [Std.Associative ((· + ·) : G → G → G)]
    [Std.Commutative ((· + ·) : G → G → G)]
    [Std.LawfulIdentity ((· + ·) : G → G → G) (0:G)] in
theorem passes {n : Nat} {T : Fin n → Price G} (h : Exact T) (j : Fin n)
    (g : Grid) (yes : legal g = true) : (T j).q ((T j).score g) = false := by
  cases k : (T j).q ((T j).score g) with
  | false => rfl
  | true => exact (Bool.false_eq_true.mp (((h g).mpr ⟨j,k⟩).symm.trans yes)).elim

private theorem transfer {α : Type} {c : α → Bool} {s t : α}
    (ok : c s = false) (eq : s=t) : c t = false := eq ▸ ok

local macro "faceCost " h:ident j:ident m:num : tactic =>
  `(tactic| (refine transfer (passes $h $j (mask $m) (by decide)) ?_
             simp [score,mask,pack,Std.LawfulIdentity.left_id,Std.LawfulIdentity.right_id] <;> ac_rfl))

/-- Pass the required legal faces from an exact representation to the
    weaker local problem. The two copies of 014 share its three prices. -/
def extract {n : Nat} {T : Fin n → Price G} (h : Exact T) (j : Fin n) : Row G where
  a := (T j).w .a
  b := (T j).w .b
  c := (T j).w .e
  l0 := (T j).w .c
  l1 := (T j).w .d
  l2 := (T j).w .f
  r0 := (T j).w .g
  r1 := (T j).w .h
  r2 := (T j).w .i
  reject := (T j).q
  cut := (T j).cut
  leftOK := by
    constructor
    · faceCost h j 19
    · faceCost h j 35
    · faceCost h j 13
    · faceCost h j 37
    · faceCost h j 25
    · faceCost h j 14
    · faceCost h j 22
    · faceCost h j 42
    · faceCost h j 52
    · faceCost h j 56
    · faceCost h j 5
    · faceCost h j 9
    · faceCost h j 33
    · faceCost h j 6
    · faceCost h j 10
    · faceCost h j 34
    · faceCost h j 20
    · faceCost h j 24
    · faceCost h j 48
    · faceCost h j 12
    · faceCost h j 36
    · faceCost h j 40
  rightOK := by
    constructor
    · faceCost h j 19
    · faceCost h j 259
    · faceCost h j 193
    · faceCost h j 321
    · faceCost h j 145
    · faceCost h j 194
    · faceCost h j 82
    · faceCost h j 386
    · faceCost h j 336
    · faceCost h j 400
    · faceCost h j 65
    · faceCost h j 129
    · faceCost h j 257
    · faceCost h j 66
    · faceCost h j 130
    · faceCost h j 258
    · faceCost h j 80
    · faceCost h j 144
    · faceCost h j 272
    · faceCost h j 192
    · faceCost h j 320
    · faceCost h j 384

omit [Std.Associative ((· + ·) : G → G → G)]
    [Std.Commutative ((· + ·) : G → G → G)]
    [Std.LawfulIdentity ((· + ·) : G → G → G) (0:G)] in
theorem forbidden {n : Nat} {T : Fin n → Price G} (h : Exact T) (g : Grid)
    (no : legal g = false) {f : Fin n → Bool} (eq : ∀ j, (T j).q ((T j).score g) = f j) :
    ∃ j, f j = true := by
  obtain ⟨j,k⟩ := (h g).mp no
  exact ⟨j,(eq j).symm.trans k⟩

local macro "mustFail " h:ident m:num : tactic =>
  `(tactic| (refine forbidden $h (mask $m) (by decide) ?_
             intro j
             simp only [Row.left,Row.right,Row.grid,extract,localGrid,cross,pack]
             apply congrArg
             simp [score,mask,pack,Std.LawfulIdentity.left_id,Std.LawfulIdentity.right_id] <;> ac_rfl))

theorem lower (T : Fin 5 → Price G) : ¬ Exact T := by
  intro h
  apply five_impossible (extract h)
  · intro ix
    cases ix
    · mustFail h 7
    · mustFail h 21
    · mustFail h 11
    · mustFail h 26
    · mustFail h 49
    · mustFail h 50
    · mustFail h 41
    · mustFail h 38
    · mustFail h 28
  · intro ix
    cases ix
    · mustFail h 67
    · mustFail h 81
    · mustFail h 131
    · mustFail h 146
    · mustFail h 273
    · mustFail h 274
    · mustFail h 385
    · mustFail h 322
    · mustFail h 208
  · intro ix
    cases ix
    · mustFail h 68
    · mustFail h 132
    · mustFail h 260
    · mustFail h 72
    · mustFail h 136
    · mustFail h 264
    · mustFail h 96
    · mustFail h 160
    · mustFail h 288

/-- Padding by repeated rows extends the lower bound to all smaller counts. -/
theorem at_least_six {n : Nat} (T : Fin n → Price G) (h : Exact T) : 6 ≤ n := by
  rcases Decidable.em (6 ≤ n) with good|good
  · exact good
  obtain ⟨u,_⟩ := (h (mask 7)).mp (by decide)
  let fill : Fin 5 → Fin n := fun j => if ok : j.val < n then ⟨j.val,ok⟩ else u
  apply False.elim
  apply lower (fun j => T (fill j))
  intro g
  rw [h g]
  constructor
  · rintro ⟨k,hk⟩
    let j : Fin 5 := ⟨k.val,by omega⟩
    have same : fill j = k := by simp [fill,j,k.isLt]
    exact ⟨j,by simpa only [same] using hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨fill k,hk⟩

end Price

def rowNat (base a b c d e f g h i : Nat) : Price Nat where
  w
    | .a => a
    | .b => b
    | .c => c
    | .d => d
    | .e => e
    | .f => f
    | .g => g
    | .h => h
    | .i => i
  q x := decide (x > base)
  cut := nat_cut base

def six (j : Fin 6) : Price Nat :=
  match j.val with
  | 0 => rowNat 8 4 3 2 2 1 0 4 0 0
  | 1 => rowNat 8 1 4 0 2 3 2 0 4 0
  | 2 => rowNat 8 3 1 2 0 4 2 0 0 4
  | 3 => rowNat 8 0 0 4 4 1 3 6 2 1
  | 4 => rowNat 6 1 0 2 3 0 3 0 5 1
  | _ => rowNat 6 0 1 3 2 0 3 1 0 5

def rejects (g : Grid) (j : Fin 6) := (six j).q ((six j).score g)

def allPass (g : Grid) :=
  !(rejects g 0 || rejects g 1 || rejects g 2 ||
    rejects g 3 || rejects g 4 || rejects g 5)

set_option maxHeartbeats 5000000 in
theorem six_test (g : Grid) : legal g = allPass g := by
  have check : ∀ a b c d e f g h i : Bool,
      let t := pack a b c d e f g h i
      legal t = allPass t := by decide
  rw [← unpack g]
  exact check _ _ _ _ _ _ _ _ _

theorem six_exact : Price.Exact six := by
  intro g
  rw [six_test]
  change allPass g = false ↔ ∃ j : Fin 6, rejects g j = true
  have one : ∀ a b c d e f : Bool, (!(a || b || c || d || e || f)) = false ↔
      ((((a = true ∨ b = true) ∨ c = true) ∨ d = true) ∨ e = true) ∨ f = true := by decide
  rw [allPass,one]
  constructor
  · intro h
    rcases h with ((((h|h)|h)|h)|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  · rintro ⟨j,h⟩
    have cases6 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]

/-- Exact threshold-row count on this fixed support problem, without
    including the horizontal controller of the motion model. -/
theorem nat_rows_iff (n : Nat) : (∃ T : Fin n → Price Nat, Price.Exact T) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨T,h⟩
    exact Price.at_least_six T h
  · intro big
    let fill : Fin n → Fin 6 := fun j => if ok : j.val < 6 then ⟨j.val,ok⟩ else 0
    refine ⟨fun j => six (fill j),?_⟩
    intro g
    rw [six_exact g]
    constructor
    · rintro ⟨k,hk⟩
      let j : Fin n := ⟨k.val,by omega⟩
      have same : fill j = k := by simp [fill,j,k.isLt]
      exact ⟨j,by simpa only [same] using hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨fill k,hk⟩

end PlaneMinimum
