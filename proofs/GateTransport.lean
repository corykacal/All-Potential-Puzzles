prelude
import Init

/-!
Transfer of a paired-label parity trade through staircase products.

A record has a gadget tag, an ordered list of paired product vertices,
and a fixed decoration (e.g. a suspension apex). Each gadget can have
a different decoder for its occurrences of the global label IDs. Only
records whose paired projection is a full transversal are changed.
The finite counts are for duplicate-free enumerations of these records.
The application to a wedge needs a faithful presentation of its faces,
with shared vertices counted only once. No topology is assumed or proved.
-/

namespace GateTransport

universe u v

structure Vertex where
  slot : Nat
  bit : Bool
  level : Nat
  deriving DecidableEq

def code (a : Vertex) := 2*a.slot + if a.bit then 1 else 0

/-- Strict lexicographic order on (paired base code, level). -/
def Lex (a b : Vertex) : Prop :=
  code a < code b ∨ (code a = code b ∧ a.level < b.level)

/-- A staircase chain is weakly increasing in both coordinates,
    with no repeated product vertex. -/
def Step (a b : Vertex) : Prop := Lex a b ∧ a.level ≤ b.level

def pattern (xs : List Vertex) := xs.map (fun a => (a.slot,a.level))

/-- Every pair occurs, no outside pair occurs, and all repeats with
    the same pair index have the one prescribed choice of label. -/
structure Fits (d : Nat) (xs : List Vertex) (w : Nat → Bool) : Prop where
  bounded : ∀ a ∈ xs, a.slot < d
  covers : ∀ i < d, ∃ a ∈ xs, a.slot = i
  consistent : ∀ a ∈ xs, a.bit = w a.slot

def Full (d : Nat) (xs : List Vertex) : Prop := ∃ w, Fits d xs w

/-- XOR over the d base choices, counting a repeated projection once. -/
def parity (w : Nat → Bool) : Nat → Bool
  | 0 => false
  | d+1 => if w d then !(parity w d) else parity w d

def turn (h : Nat) (w : Nat → Bool) (i : Nat) : Bool :=
  if i = h then !(w i) else w i

def toggle (h : Nat) (a : Vertex) : Vertex :=
  { a with bit := if a.slot = h then !a.bit else a.bit }

variable {a b : Vertex} {h d : Nat} {xs : List Vertex} {w : Nat → Bool}

theorem twice (h : Nat) (a : Vertex) : toggle h (toggle h a) = a := by
  by_cases e : a.slot = h
  · simp only [toggle,if_pos e,Bool.not_not]
  · simp only [toggle,if_neg e]

theorem map_twice (h : Nat) (xs : List Vertex) :
    (xs.map (toggle h)).map (toggle h) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,twice,ih]

theorem same_pattern (h : Nat) (xs : List Vertex) :
    pattern (xs.map (toggle h)) = pattern xs := by
  rw [pattern,pattern,List.map_map]
  rfl

theorem parity_turn (h : Nat) (w : Nat → Bool) (d : Nat) :
    parity (turn h w) d = if h < d then !(parity w d) else parity w d := by
  induction d with
  | zero => simp [parity]
  | succ d ih =>
    rw [parity,parity,ih,turn]
    by_cases e : d = h
    · subst d
      cases w h <;> simp
    · by_cases lt : h < d
      · have lt' : h < d+1 := by omega
        cases w d <;> simp [lt,lt',e]
      · have lt' : ¬ h < d+1 := by omega
        simp [lt,lt',e]

theorem fits_toggle (ok : Fits d xs w) (h : Nat) :
    Fits d (xs.map (toggle h)) (turn h w) := by
  constructor
  · intro a mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ok.bounded b hb
  · intro i hi
    obtain ⟨a,ha,eq⟩ := ok.covers i hi
    exact ⟨toggle h a,List.mem_map.mpr ⟨a,ha,rfl⟩,eq⟩
  · intro a mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    simp [toggle,turn,ok.consistent b hb]

theorem full_toggle (ok : Full d xs) (h : Nat) :
    Full d (xs.map (toggle h)) := by
  obtain ⟨w,fit⟩ := ok
  exact ⟨turn h w,fits_toggle fit h⟩

theorem code_lt (lt : a.slot < b.slot) : code a < code b := by
  unfold code
  split <;> split <;> omega

theorem equal_choices (ok : Fits d xs w) (ha : a ∈ xs) (hb : b ∈ xs)
    (e : a.slot = b.slot) : a.bit = b.bit := by
  rw [ok.consistent a ha,ok.consistent b hb,e]

theorem lex_toggle (ok : Fits d xs w) (ha : a ∈ xs) (hb : b ∈ xs)
    (h : Nat) (lex : Lex a b) : Lex (toggle h a) (toggle h b) := by
  by_cases eq : a.slot = b.slot
  · have bb := equal_choices ok ha hb eq
    have same : code a = code b := by simp [code,eq,bb]
    have same' : code (toggle h a) = code (toggle h b) := by
      simp [toggle,code,eq,bb]
    exact Or.inr ⟨same',(lex.resolve_left (by omega)).2⟩
  · have lt : a.slot < b.slot := by
      by_cases e : b.slot < a.slot
      · have rev := code_lt e
        unfold Lex at lex
        omega
      omega
    exact Or.inl (code_lt (a := toggle h a) (b := toggle h b) lt)

theorem stairs_toggle (ok : Fits d xs w) (stairs : xs.Pairwise Step) (h : Nat) :
    (xs.map (toggle h)).Pairwise Step := by
  apply List.pairwise_map.mpr
  exact stairs.imp_of_mem (fun ha hb e => ⟨lex_toggle ok ha hb h e.1,e.2⟩)

theorem covered (d : Nat) (xs : List Nat) (all : ∀ j < d, j ∈ xs) :
    d ≤ xs.length := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hit := all d (Nat.lt_succ_self _)
    have rest := ih (xs.erase d) (fun j lt =>
      (List.mem_erase_of_ne (Nat.ne_of_lt lt)).mpr (all j (by omega)))
    rw [List.length_erase_of_mem hit] at rest
    have pos : 0 < xs.length := List.length_pos_of_mem hit
    omega

variable {G : Type u} {L : Type v}

/-- The decoder can depend on the gadget tag. Even a global watched
    label shared by several gadgets consumes at most one slot per gadget. -/
structure Labels (G : Type u) (L : Type v) (d : Nat) where
  encode : G → Vertex → L
  decode : G → L → Nat
  slot : ∀ g a, a.slot < d → decode g (encode g a) = a.slot

variable {watch : List L} {lab : Labels G L d}

def Hidden (lab : Labels G L d) (watch : List L) (g : G) (h : Nat) : Prop :=
  ∀ z ∈ watch, lab.decode g z ≠ h

theorem missing (few : watch.length < d) (lab : Labels G L d) (g : G) :
    ∃ h, h < d ∧ Hidden lab watch g h := by
  have miss : ¬ ∀ j < d, j ∈ watch.map (lab.decode g) := by
    intro all
    have bound := covered d _ all
    rw [List.length_map] at bound
    omega
  obtain ⟨j,hj⟩ := Classical.not_forall.mp miss
  obtain ⟨lt,absent⟩ := Classical.not_forall.mp hj
  exact ⟨j,lt,fun z mem eq => absent (List.mem_map.mpr ⟨z,mem,eq⟩)⟩

structure Record (G : Type u) (L : Type v) where
  tag : G
  base : List Vertex
  fixed : List L
  deriving DecidableEq

def labels (lab : Labels G L d) (f : Record G L) : List L :=
  f.base.map (lab.encode f.tag) ++ f.fixed

def change (h : Nat) (f : Record G L) : Record G L :=
  { f with base := f.base.map (toggle h) }

theorem change_twice (h : Nat) (f : Record G L) :
    change h (change h f) = f := by simp only [change,map_twice]

def see [DecidableEq L] (watch : List L) (z : L) : Option L :=
  if z ∈ watch then some z else none

theorem see_toggle [DecidableEq L] {g : G} (small : h < d) (hide : Hidden lab watch g h)
    (a : Vertex) :
    see watch (lab.encode g (toggle h a)) = see watch (lab.encode g a) := by
  by_cases e : a.slot = h
  · have bound : a.slot < d := e.symm ▸ small
    have l : lab.encode g (toggle h a) ∉ watch :=
      fun hit => hide _ hit ((lab.slot g (toggle h a) bound).trans e)
    have r : lab.encode g a ∉ watch := fun hit => hide _ hit ((lab.slot _ _ bound).trans e)
    simp [see,l,r]
  · simp only [toggle,if_neg e]

theorem report_change [DecidableEq L] (f : Record G L)
    (small : h < d) (hide : Hidden lab watch f.tag h) :
    (labels lab (change h f)).map (see watch) = (labels lab f).map (see watch) := by
  unfold labels change
  simp only [List.map_append,List.map_map]
  have e : ∀ a : Vertex, see watch (lab.encode f.tag (toggle h a)) =
      see watch (lab.encode f.tag a) := see_toggle small hide
  simp only [Function.comp_def,e]

/-- Arbitrary staircase support tests on the projected slot-level list
    and the decoration. For example, the second projection can be
    required to be a face of a chosen triangulated circle. -/
abbrev Pattern (G : Type u) (L : Type v) :=
  G → List (Nat × Nat) → List L → Prop

def phase (rev : G → Bool) (g : G) (side : Bool) : Bool :=
  if rev g then !side else side

/-- The full-transversal branch is the only one affected by the choice
    of board. All nonfull records use the same arbitrary common rule. -/
def Legal (d : Nat) (rev : G → Bool) (pat : Pattern G L)
    (common : Record G L → Prop) (side : Bool) (f : Record G L) : Prop :=
  ((∃ w, Fits d f.base w ∧ parity w d = phase rev f.tag side) ∧
    f.base.Pairwise Step ∧ pat f.tag (pattern f.base) f.fixed) ∨
  (¬ Full d f.base ∧ common f)

/-- The slot coverage makes the parity independent of any values of a
    witness outside the finite prefix. -/
theorem unique_parity {v : Nat → Bool} (a : Fits d xs w) (b : Fits d xs v) :
    parity w d = parity v d := by
  have eq : ∀ i < d, w i = v i := by
    intro i lt
    obtain ⟨z,mem,rfl⟩ := a.covers i lt
    exact (a.consistent z mem).symm.trans (b.consistent z mem)
  have aux : ∀ n ≤ d, parity w n = parity v n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro le
      rw [parity,parity,eq n le,ih (by omega)]
  exact aux d (Nat.le_refl _)

theorem exclusive {f : Record G L} {side : Bool} {rev : G → Bool}
    {pat : Pattern G L} {common : Record G L → Prop} (full : Full d f.base)
    (one : Legal d rev pat common side f) :
    ¬ Legal d rev pat common (!side) f := by
  intro two
  obtain ⟨⟨w,a,p⟩,_⟩ := one.resolve_right (fun e => e.1 full)
  obtain ⟨⟨v,b,q⟩,_⟩ := two.resolve_right (fun e => e.1 full)
  have neq : phase rev f.tag side ≠ phase rev f.tag (!side) := by
    unfold phase
    cases rev f.tag <;> cases side <;> decide
  exact neq (p.symm.trans ((unique_parity a b).trans q))

noncomputable def exchange (d : Nat) (pick : G → Nat) (f : Record G L) :
    Record G L := by
  let _ := Classical.propDecidable
  exact if Full d f.base then change (pick f.tag) f else f

variable {f : Record G L} {pick : G → Nat} {side : Bool} {rev : G → Bool}
variable {pat : Pattern G L} {common : Record G L → Prop}

theorem exchange_full (ok : Full d f.base) :
    exchange d pick f = change (pick f.tag) f := by simp [exchange,ok]

theorem exchange_common (no : ¬ Full d f.base) :
    exchange d pick f = f := by simp [exchange,no]

theorem exchange_twice (d : Nat) (pick : G → Nat) (f : Record G L) :
    exchange d pick (exchange d pick f) = f := by
  by_cases full : Full d f.base
  · rw [exchange_full full]
    have again : Full d (change (pick f.tag) f).base := full_toggle full _
    rw [exchange_full again]
    exact change_twice _ f
  · rw [exchange_common full,exchange_common full]

theorem transport (small : ∀ g, pick g < d)
    (good : Legal d rev pat common side f) :
    Legal d rev pat common (!side) (exchange d pick f) := by
  cases good with
  | inr steady =>
    rw [exchange_common steady.1]
    exact Or.inr steady
  | inl moved =>
    obtain ⟨⟨w,fit,eq⟩,steps,ok⟩ := moved
    rw [exchange_full (pick := pick) (show Full d f.base from ⟨w,fit⟩)]
    left
    refine ⟨⟨turn (pick f.tag) w,fits_toggle fit _,?_⟩,stairs_toggle fit steps _,?_⟩
    · rw [parity_turn,if_pos (small f.tag),eq]
      simp only [change,phase]
      split <;> rfl
    · simp only [change,same_pattern]
      exact ok

theorem transport_iff (small : ∀ g, pick g < d) :
    Legal d rev pat common side f ↔
      Legal d rev pat common (!side) (exchange d pick f) := by
  constructor
  · exact transport small
  · intro other
    have back := transport small other
    rw [Bool.not_not,exchange_twice] at back
    exact back

/-- One involution on all presentations works for both board directions,
    every pattern, and every common rule. It preserves ordered observations
    of the global labels, hence also the total number of vertices. -/
theorem matching [DecidableEq L] (lab : Labels G L d) (few : watch.length < d) :
    ∃ T : Record G L → Record G L, ∀ f,
      T (T f) = f ∧
      (¬ Full d f.base → T f = f) ∧
      (T f).tag = f.tag ∧ (T f).fixed = f.fixed ∧
      pattern (T f).base = pattern f.base ∧
      (labels lab (T f)).length = (labels lab f).length ∧
      (labels lab (T f)).map (see watch) = (labels lab f).map (see watch) ∧
      ∀ rev pat common side,
        Legal d rev pat common side f ↔ Legal d rev pat common (!side) (T f) := by
  let pick : G → Nat := fun g => Classical.choose (missing few lab g)
  have spec (g : G) : pick g < d ∧ Hidden lab watch g (pick g) :=
    Classical.choose_spec (missing few lab g)
  refine ⟨exchange d pick,?_⟩
  intro f
  refine ⟨exchange_twice _ _ f,fun no => exchange_common no,?_⟩
  have flip : ∀ rev pat common side, Legal d rev pat common side f ↔
      Legal d rev pat common (!side) (exchange d pick f) :=
    fun _ _ _ _ => transport_iff (fun g => (spec g).1)
  by_cases full : Full d f.base
  · rw [exchange_full full] at flip ⊢
    exact ⟨rfl,rfl,same_pattern _ _,by simp [labels,change],
      report_change f (spec f.tag).1 (spec f.tag).2,flip⟩
  · rw [exchange_common full] at flip ⊢
    exact ⟨rfl,rfl,rfl,rfl,rfl,flip⟩

theorem visible_mem [DecidableEq L] {z : L} (hit : z ∈ watch) (ys : List L) :
    some z ∈ ys.map (see watch) ↔ z ∈ ys := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    unfold see at eq
    split at eq
    next => exact (Option.some.inj eq) ▸ ha
    next => contradiction
  · intro h
    exact List.mem_map.mpr ⟨z,h,by simp [see,hit]⟩

theorem perm_of_members {A : Type u} [DecidableEq A] {l r : List A}
    (dl : l.Nodup) (dr : r.Nodup) (same : ∀ a, a ∈ l ↔ a ∈ r) :
    l.Perm r := by
  have once (a : A) (xs : List A) (nd : xs.Nodup) :
      xs.count a = if a ∈ xs then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
      rw [List.count_cons,ih nodup]
      by_cases e : b = a
      · subst b
        simp [fresh]
      · simp [e,Ne.symm e]
  apply List.perm_iff_count.mpr
  intro a
  rw [once a l dl,once a r dr]
  simp only [same a]

def report [DecidableEq L] (lab : Labels G L d) (watch : List L) (f : Record G L) :=
  (labels lab f).map (see watch)

/-- Two complete, duplicate-free finite enumerations have equal
    observation multisets. The observations themselves may repeat. -/
theorem census [DecidableEq G] [DecidableEq L] (lab : Labels G L d)
    (few : watch.length < d) (left right : List (Record G L))
    (nl : left.Nodup) (nr : right.Nodup)
    (l : ∀ f, f ∈ left ↔ Legal d rev pat common side f)
    (r : ∀ f, f ∈ right ↔ Legal d rev pat common (!side) f) :
    (left.map (report lab watch)).Perm (right.map (report lab watch)) := by
  obtain ⟨T,matchT⟩ := matching lab few
  have invol (x : Record G L) : T (T x) = x := (matchT x).1
  have lift (x : Record G L) : x ∈ left ↔ T x ∈ right := by
    rw [l,r]
    exact (matchT x).2.2.2.2.2.2.2 rev pat common side
  have nd : (left.map T).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {_ _} _ _ ne eq =>
      ne (by simpa only [invol] using congrArg T eq)) nl
  have perm : (left.map T).Perm right := by
    apply perm_of_members nd nr
    intro f
    constructor
    · intro hit
      obtain ⟨g,mem,rfl⟩ := List.mem_map.mp hit
      exact (lift g).mp mem
    · intro hit
      exact List.mem_map.mpr ⟨T f,(lift (T f)).mpr (by rw [invol]; exact hit),invol f⟩
  have views := perm.map (report lab watch)
  have reorder : (left.map T).map (report lab watch) = left.map (report lab watch) := by
    rw [List.map_map]
    exact List.map_inj_left.mpr (fun f _ => (matchT f).2.2.2.2.2.2.1)
  rw [reorder] at views
  exact views

/-- For any Boolean test on the exposed labels and placeholders,
    including cardinality and tracked membership constraints, the number
    of passing records agrees. -/
theorem histogram [DecidableEq G] [DecidableEq L] (lab : Labels G L d)
    (few : watch.length < d) (left right : List (Record G L))
    (nl : left.Nodup) (nr : right.Nodup)
    (l : ∀ f, f ∈ left ↔ Legal d rev pat common side f)
    (r : ∀ f, f ∈ right ↔ Legal d rev pat common (!side) f)
    (test : List (Option L) → Bool) :
    ((left.map (report lab watch)).filter test).length =
    ((right.map (report lab watch)).filter test).length :=
  ((census lab few left right nl nr l r).filter test).length_eq

end GateTransport
