prelude
import Init

/-!
Two ordered axes cannot extend the marked subdivided fork.
The two scales may be different totally preordered types.
-/

namespace ForkGap

universe u v w z

structure Axis (X : Type u) [LE X] : Prop where
  trans : ∀ {x y z : X}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : X, x ≤ y ∨ y ≤ x

variable {X : Type u} {Y : Type v} {I : Type w} [LE X] [LE Y]

def Below (a b : X × Y) := a.1 ≤ b.1 ∧ a.2 ≤ b.2

theorem via (A : Axis X) (B : Axis Y) {a b c : X × Y}
    (ab : Below a b) (bc : Below b c) : Below a c :=
  ⟨A.trans ab.1 bc.1,B.trans ab.2 bc.2⟩

theorem back {a b : X} (A : Axis X) (no : ¬ a ≤ b) : b ≤ a :=
  (A.total a b).resolve_left no

def flip (a : X × Y) : Y × X := (a.2,a.1)

theorem swap_below {a b : X × Y} : Below (flip a) (flip b) ↔ Below a b := by
  unfold Below
  exact and_comm

theorem sort_three (A : Axis X) (p : I → X) (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ l x r : I, l ≠ x ∧ l ≠ r ∧ x ≠ r ∧ p l ≤ p x ∧ p x ≤ p r := by
  cases A.total (p i) (p j) with
  | inl a =>
    cases A.total (p j) (p k) with
    | inl b => exact ⟨i,j,k,ij,ik,jk,a,b⟩
    | inr b =>
      cases A.total (p i) (p k) with
      | inl c => exact ⟨i,k,j,ik,ij,Ne.symm jk,c,b⟩
      | inr c => exact ⟨k,i,j,Ne.symm ik,Ne.symm jk,ij,c,a⟩
  | inr a =>
    cases A.total (p i) (p k) with
    | inl b => exact ⟨j,i,k,Ne.symm ij,jk,ik,a,b⟩
    | inr b =>
      cases A.total (p j) (p k) with
      | inl c => exact ⟨j,k,i,jk,Ne.symm ij,Ne.symm ik,c,b⟩
      | inr c => exact ⟨k,j,i,Ne.symm jk,Ne.symm ik,Ne.symm ij,c,a⟩

/-- The middle U goes from l to D, and L goes from l to T. -/
theorem squeeze (A : Axis X) (B : Axis Y) {l x r D T U L : X × Y}
    (lx : l.1 ≤ x.1) (xr : x.1 ≤ r.1)
    (lU : Below l U) (UD : Below U D) (xD : Below x D)
    (lL : Below l L) (LT : Below L T) (rT : Below r T)
    (no_lx : ¬ Below l x) (no_xU : ¬ Below x U)
    (no_UT : ¬ Below U T) (no_LD : ¬ Below L D) :
    Below x L := by
  have rev : x.2 ≤ l.2 := back B (fun h => no_lx ⟨lx,h⟩)
  have ux : U.1 ≤ x.1 := back A (fun h => no_xU ⟨h,B.trans rev lU.2⟩)
  have ut : U.1 ≤ T.1 := A.trans ux (A.trans xr rT.1)
  have tu : T.2 ≤ U.2 := back B (fun h => no_UT ⟨ut,h⟩)
  have ld : L.2 ≤ D.2 := B.trans LT.2 (B.trans tu UD.2)
  have dl : D.1 ≤ L.1 := back A (fun h => no_LD ⟨h,ld⟩)
  exact ⟨A.trans xD.1 dl,B.trans rev lL.2⟩

theorem sorted (A : Axis X) (B : Axis Y) {l x r D T E lD lT rT rE : X × Y}
    (lx : l.1 ≤ x.1) (xr : x.1 ≤ r.1)
    (ld : Below l lD) (dd : Below lD D) (xd : Below x D)
    (lt : Below l lT) (tt : Below lT T)
    (rt : Below r rT) (tt' : Below rT T)
    (re : Below r rE) (ee : Below rE E) (xe : Below x E)
    (nlx : ¬ Below l x) (nxr : ¬ Below x r) (nrx : ¬ Below r x)
    (nxd : ¬ Below x lD) (nxe : ¬ Below x rE)
    (ndt : ¬ Below lD T) (net : ¬ Below rE T)
    (ntd : ¬ Below lT D) (nte : ¬ Below rT E) :
    Below x lT ∧ Below x rT := by
  have rx2 : r.2 ≤ x.2 := back B (fun h => nxr ⟨xr,h⟩)
  have xl2 : x.2 ≤ l.2 := back B (fun h => nlx ⟨lx,h⟩)
  constructor
  · exact squeeze A B lx xr ld dd xd lt tt (via A B rt tt') nlx nxd ndt ntd
  · apply swap_below.mp
    exact squeeze B A (l := (flip r)) (x := (flip x)) (r := (flip l))
      (U := (flip rE)) (D := (flip E)) (L := (flip rT)) (T := (flip T))
      rx2 xl2 (swap_below.mpr re) (swap_below.mpr ee) (swap_below.mpr xe)
      (swap_below.mpr rt) (swap_below.mpr tt') (swap_below.mpr (via A B lt tt))
      (fun h => nrx (swap_below.mp h)) (fun h => nxe (swap_below.mp h))
      (fun h => net (swap_below.mp h)) (fun h => nte (swap_below.mp h))

/-- Top ij = top ji is the unique top supported by bottoms i,j.
    The middle ij lies on the approach from i, while ji starts at j.
    Unused diagonal values carry no conditions. -/
structure Layout (I : Type w) (X : Type u) (Y : Type v) [LE X] [LE Y] where
  low : I → X × Y
  mid : I → I → X × Y
  top : I → I → X × Y
  symmetric : ∀ i j, top i j = top j i
  start : ∀ i j, i ≠ j → Below (low i) (mid i j)
  finish : ∀ i j, i ≠ j → Below (mid i j) (top i j)

variable (P : Layout I X Y) (A : Axis X) (B : Axis Y)

def otherEnd (i j : I) (ne : i ≠ j) : Below (P.mid j i) (P.top i j) := by
  rw [P.symmetric]
  exact P.finish j i (Ne.symm ne)

/-- A commuting family on the coordinate order. Composition alone
    suffices, even without an identity law. -/
structure Maps (X : Type u) (Y : Type v) [LE X] [LE Y] where
  V : X × Y → Type z
  send : {p q : X × Y} → Below p q → V p → V q
  comp : ∀ {p q r} (h : Below p q) (k : Below q r) (l : Below p r) (x : V p),
    send k (send h x) = send l x

/-- At each of three bottoms, choose blank or one of its two incident
    tops. A middle has just a retention bit. A top adds a branch bit. -/
abbrev Mark (i : I) := Option {j : I // i ≠ j}

variable [DecidableEq I]

def retain {i : I} (j : I) : Mark i → Bool
  | none => false
  | some k => decide (k.val = j)

/-- A realization of the 3/2/4 diagram. Top codes are local to the
    ordered pair i,j. Branch false means i, true means j. We only
    require surjectivity in the middle and injectivity at the top. -/
structure Realizes (P : Layout I X Y) (M : Maps X Y) where
  low : ∀ i, Mark i → M.V (P.low i)
  mid : ∀ i j, i ≠ j → Bool → M.V (P.mid i j)
  top : ∀ i j, i ≠ j → Bool → Bool → M.V (P.top i j)
  cover : ∀ i j (n : i ≠ j) (z : M.V (P.mid i j)), ∃ t, mid i j n t = z
  distinct : ∀ i j (n : i ≠ j) a b c d,
    top i j n a b = top i j n c d → a = c ∧ b = d
  enter : ∀ i j (n : i ≠ j) w,
    M.send (P.start i j n) (low i w) = mid i j n (retain j w)
  exitLeft : ∀ i j (n : i ≠ j) t,
    M.send (P.finish i j n) (mid i j n t) = top i j n false t
  exitRight : ∀ i j (n : i ≠ j) t,
    M.send (otherEnd P i j n) (mid j i (Ne.symm n) t) = top i j n true t

namespace Realizes

variable {P : Layout I X Y} {M : Maps X Y} (F : Realizes P M)

include A B F

/-- A single occupied position cannot lie below both middle branches.
    Pushing it along the two routes would give one top element with
    incompatible branch bits. -/
theorem clash {i j : I} (ne : i ≠ j) {p : X × Y} (z : M.V p)
    (h : Below p (P.mid i j)) (k : Below p (P.mid j i)) : False := by
  have toTop := via A B h (P.finish i j ne)
  have eq := (M.comp h (P.finish i j ne) toTop z).trans
    (M.comp k (otherEnd P i j ne) toTop z).symm
  obtain ⟨a,ea⟩ := F.cover i j ne (M.send h z)
  obtain ⟨b,eb⟩ := F.cover j i (Ne.symm ne) (M.send k z)
  rw [← ea,← eb,F.exitLeft,F.exitRight] at eq
  have bad := (F.distinct i j ne _ _ _ _ eq).1
  contradiction

theorem no_foreign {i j : I} (ne : i ≠ j) :
    ¬ Below (P.low j) (P.mid i j) :=
  fun h => clash A B F ne (F.low j none) h (P.start j i (Ne.symm ne))

theorem no_bottom {i j : I} (ne : i ≠ j) :
    ¬ Below (P.low i) (P.low j) :=
  fun h => no_foreign A B F (Ne.symm ne) (via A B h (P.start j i (Ne.symm ne)))

/-- The marker of the other top k is erased on the route to j.
    A new continuation from this middle to top ik would make the
    marker indistinguishable from blank there, contrary to retention. -/
theorem no_other {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ Below (P.mid i j) (P.top i k) := by
  intro h
  let mark : Mark i := some ⟨k,ik⟩
  have gone : retain j mark = false := by simp [mark,retain,Ne.symm jk]
  have stays : retain k mark = true := by simp [mark,retain]
  have erased : M.send (P.start i j ij) (F.low i mark) =
      M.send (P.start i j ij) (F.low i none) := by
    rw [F.enter i j ij,F.enter i j ij,gone]
    rfl
  have toTop := via A B (P.start i k ik) (P.finish i k ik)
  have eq := congrArg (M.send h) erased
  rw [M.comp _ _ toTop,M.comp _ _ toTop] at eq
  have along (word : Mark i) :
      M.send toTop (F.low i word) = F.top i k ik false (retain k word) := by
    rw [← M.comp (P.start i k ik) (P.finish i k ik) toTop,F.enter i k ik,F.exitLeft i k ik]
  rw [along,along,stays] at eq
  have bad := (F.distinct i k ik _ _ _ _ eq).2
  change true = false at bad
  contradiction

/-- The two ordered coordinates alone sort the three bottoms.
    Every negative comparison is derived from the given marker maps. -/
theorem impossible (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  obtain ⟨l,x,r,lx,lr,xr,left,right⟩ := sort_three A (fun a => (P.low a).1) i j k ij ik jk
  have toD := via A B (P.start x l (Ne.symm lx)) (otherEnd P l x lx)
  have toE := via A B (P.start x r xr) (otherEnd P r x (Ne.symm xr))
  have net : ¬ Below (P.mid r x) (P.top l r) := by
    rw [P.symmetric l r]
    exact no_other A B F (Ne.symm xr) (Ne.symm lr) (Ne.symm lx)
  obtain ⟨u,v⟩ := sorted A B left right
    (P.start l x lx) (P.finish l x lx) toD
    (P.start l r lr) (P.finish l r lr)
    (P.start r l (Ne.symm lr)) (otherEnd P l r lr)
    (P.start r x (Ne.symm xr)) (P.finish r x (Ne.symm xr)) toE
    (no_bottom A B F lx) (no_bottom A B F xr) (no_bottom A B F (Ne.symm xr))
    (no_foreign A B F lx) (no_foreign A B F (Ne.symm xr))
    (no_other A B F lx lr xr) net
    (no_other A B F lr lx (Ne.symm xr)) (no_other A B F (Ne.symm lr) (Ne.symm xr) lx)
  exact clash A B F lr (F.low x none) u v

end Realizes

theorem no_two_axes (A : Axis X) (B : Axis Y) (P : Layout (Fin 3) X Y) (M : Maps X Y) :
    ¬ Nonempty (Realizes P M) := by
  intro has
  obtain ⟨F⟩ := has
  exact Realizes.impossible A B F 0 1 2 (by decide) (by decide) (by decide)

namespace Pointed

inductive Stage where
  | l | x | r | D | T | E | lD | xD | lT | rT | xE | rE
  deriving DecidableEq

open Stage

/-- Three-coordinate presentation of the given subdivision.
    All coordinates in both tables are multiplied by two. -/
def three : Stage → Nat × Nat × Nat
  | l => (2,0,0)
  | x => (0,2,0)
  | r => (0,0,2)
  | D => (2,2,0)
  | T => (2,0,2)
  | E => (0,2,2)
  | lD => (2,1,0)
  | xD => (1,2,0)
  | lT => (2,0,1)
  | rT => (1,0,2)
  | xE => (0,2,1)
  | rE => (0,1,2)

def two : Stage → Nat × Nat
  | l => (2,14)
  | x => (6,6)
  | r => (14,2)
  | D => (8,28)
  | T => (20,20)
  | E => (28,8)
  | lD => (4,24)
  | xD => (7,10)
  | lT => (12,16)
  | rT => (16,12)
  | xE => (10,7)
  | rE => (24,4)

def Old (p q : Stage) : Prop :=
  (three p).1 ≤ (three q).1 ∧ (three p).2.1 ≤ (three q).2.1 ∧ (three p).2.2 ≤ (three q).2.2

/-- Independently list the intended reflexive successor sets.
    This checks that the three-coordinate table has exactly the
    incidence order of three forks subdivided on every branch. -/
def successors : Stage → List Stage
  | l => [l,lD,lT,D,T]
  | x => [x,xD,xE,D,E]
  | r => [r,rT,rE,T,E]
  | D => [D]
  | T => [T]
  | E => [E]
  | lD => [lD,D]
  | xD => [xD,D]
  | lT => [lT,T]
  | rT => [rT,T]
  | xE => [xE,E]
  | rE => [rE,E]

set_option maxHeartbeats 2000000 in
theorem three_exact (p q : Stage) : Old p q ↔ q ∈ successors p := by
  unfold Old
  cases p <;> cases q <;> decide

def New (p q : Stage) : Prop := Below (two p) (two q)

def Source (p : Stage) := p = x ∨ p = xD ∨ p = xE
def Target (p : Stage) := p = T ∨ p = lT ∨ p = rT

def Safe (p q : Stage) : Prop :=
  (New p q ↔ Old p q ∨ (Source p ∧ Target q)) ∧
  (New p q → Source q → Source p) ∧
  (New p q → Target p → Target q) ∧
  (Source p → Target q → ¬ Old p q)

set_option maxHeartbeats 5000000 in
theorem table (p q : Stage) : Safe p q := by
  unfold Safe New Old Source Target Below
  cases p <;> cases q <;> decide

variable {p q s : Stage}

theorem preserve (h : Old p q) : New p q := (table p q).1.mpr (Or.inl h)

/-- Every old interval has the same intermediate stages in the two
    coordinate orders, including the endpoints. -/
theorem intervals (direct : Old p s) :
    New p q ∧ New q s ↔ Old p q ∧ Old q s := by
  constructor
  · intro path
    constructor
    · apply ((table p q).1.mp path.1).resolve_right
      intro extra
      exact (table p s).2.2.2 extra.1 ((table q s).2.2.1 path.2 extra.2) direct
    · apply ((table q s).1.mp path.2).resolve_right
      intro extra
      exact (table p s).2.2.2 ((table p q).2.1 path.1 extra.1) extra.2 direct
  · intro path
    exact ⟨preserve path.1,preserve path.2⟩

theorem old_refl (p : Stage) : Old p p :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem old_trans (h : Old p q) (k : Old q s) : Old p s :=
  ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2.1 k.2.1,Nat.le_trans h.2.2 k.2.2⟩

theorem new_refl (p : Stage) : New p p := preserve (old_refl p)

theorem new_trans (h : New p q) (k : New q s) : New p s :=
  ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2 k.2⟩

/-- A specified point in each fiber is preserved by every old map. -/
structure Diagram where
  V : Stage → Type z
  point : ∀ p, V p
  send : {p q : Stage} → Old p q → V p → V q
  ident : ∀ p (v : V p), send (old_refl p) v = v
  comp : ∀ {p q s} (h : Old p q) (k : Old q s) (v : V p),
    send k (send h v) = send (old_trans h k) v
  respects : ∀ {p q} (h : Old p q), send h (point p) = point q

instance oldDec (p q : Stage) : Decidable (Old p q) := by
  unfold Old
  infer_instance

namespace Diagram

variable (F : Diagram)

def extend (_ : New p q) (v : F.V p) : F.V q :=
  if old : Old p q then F.send old v else F.point q

theorem agrees (h : Old p q) (v : F.V p) :
    F.extend (preserve h) v = F.send h v := by
  simp [extend,h]

theorem extra (h : New p q) (no : ¬ Old p q) (v : F.V p) :
    F.extend h v = F.point q := by
  simp [extend,no]

theorem point_fixed (h : New p q) :
    F.extend h (F.point p) = F.point q := by
  by_cases old : Old p q
  · exact (F.agrees old _).trans (F.respects old)
  · exact F.extra h old _

theorem identity (p : Stage) (v : F.V p) : F.extend (new_refl p) v = v :=
  (F.agrees (old_refl p) v).trans (F.ident p v)

theorem commutes (h : New p q) (k : New q s) (v : F.V p) :
    F.extend k (F.extend h v) = F.extend (new_trans h k) v := by
  by_cases prior : Old p s
  · obtain ⟨a,b⟩ := (intervals prior).mp ⟨h,k⟩
    rw [F.agrees a,F.agrees b,F.agrees prior,F.comp]
  · rw [F.extra (new_trans h k) prior]
    by_cases first : Old p q
    · exact F.extra k (fun second => prior (old_trans first second)) _
    · rw [F.extra h first,F.point_fixed]

end Diagram

/-- The old marker game is a commuting diagram. A state consists of
    a corner of origin and either blank or a still reachable top. -/
def Alive (p : Stage) : Option Stage → Prop
  | none => True
  | some h => (h = D ∨ h = T ∨ h = E) ∧ Old p h

def Outcome (p : Stage) := {c : Stage × Option Stage //
  (c.1 = l ∨ c.1 = x ∨ c.1 = r) ∧ Old c.1 p ∧ Alive p c.2}

def keep (p : Stage) : Option Stage → Option Stage
  | none => none
  | some h => if Old p h then some h else none

theorem keep_alive (_ : Old p q) {m : Option Stage} (ok : Alive p m) :
    Alive q (keep q m) := by
  cases m with
  | none => trivial
  | some t =>
    by_cases reach : Old q t
    · rw [keep,if_pos reach]
      exact ⟨ok.1,reach⟩
    · rw [keep,if_neg reach]
      trivial

theorem keep_twice (h : Old q s) (m : Option Stage) :
    keep s (keep q m) = keep s m := by
  cases m with
  | none => rfl
  | some t =>
    by_cases old : Old q t
    · have kept : keep q (some t) = some t := if_pos old
      rw [kept]
    · have gone : ¬ Old s t := fun reach => old (old_trans h reach)
      simp [keep,old,gone]

def move (h : Old p q) (a : Outcome p) : Outcome q :=
  ⟨(a.val.1,keep q a.val.2),a.property.1,
    old_trans a.property.2.1 h,keep_alive h a.property.2.2⟩

theorem move_identity (v : Outcome p) : move (old_refl p) v = v := by
  apply Subtype.ext
  have eq : keep p v.val.2 = v.val.2 := by
    have ok := v.property.2.2
    cases e : v.val.2 with
    | none => rfl
    | some t =>
      rw [e] at ok
      exact if_pos ok.2
  change (v.val.1,keep p v.val.2) = v.val
  rw [eq]

theorem move_comp (h : Old p q) (k : Old q s) (v : Outcome p) :
    move k (move h v) = move (old_trans h k) v := by
  apply Subtype.ext
  change (v.val.1,keep s (keep q v.val.2)) = (v.val.1,keep s v.val.2)
  rw [keep_twice k]

end Pointed

end ForkGap
