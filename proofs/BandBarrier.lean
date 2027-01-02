/-!
Fixed-cut peak barrier for research/words/band_locked.md.

Project a diagram onto the U and W lists and the sequence of meetings
between lists. Equal mixed crossings cancel in pairs. For lower bounds
we even allow every exchange of mixed neighbors incident with a common
strand provided the other two strands meet somewhere in that diagram.

Instead of proving normal forms for partially commutative words we use
a weaker invariant. On four strands group events by which perfect matching
of the two lists they use. In each run of one matching keep just the four
parities (two pairs, two over choices). An empty run disappears.
-/
namespace BandBarrier

/-- The two meeting pairs in a matching, each with its two signs. -/
abbrev Mask := Bool × Bool × Bool × Bool
def blank : Mask := (false,false,false,false)

structure Mark where
  side : Bool
  row : Bool
  over : Bool
deriving DecidableEq

def toggle (m : Mark) (b : Mask) : Mask :=
  match b, m.row, m.over with
  | (a,b,c,d),false,false => (!a,b,c,d)
  | (a,b,c,d),false,true => (a,!b,c,d)
  | (a,b,c,d),true,false => (a,b,!c,d)
  | (a,b,c,d),true,true => (a,b,c,!d)

def bits (r : Bool) (b : Mask) :=
  if r then b.2.2.1.toNat + b.2.2.2.toNat else b.1.toNat + b.2.1.toNat

theorem twice (m : Mark) (b : Mask) : toggle m (toggle m b) = b := by
  obtain ⟨_,i,j⟩ := m
  cases i <;> cases j <;> simp [toggle]

theorem commute (m n : Mark) (b : Mask) : toggle m (toggle n b) = toggle n (toggle m b) := by
  obtain ⟨_,i,j⟩ := m
  obtain ⟨_,k,l⟩ := n
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem cost (m : Mark) (r : Bool) (b : Mask) :
    bits r (toggle m b) ≤ bits r b + if r = m.row then 1 else 0 := by
  obtain ⟨_,i,j⟩ := m
  obtain ⟨a,b,c,d⟩ := b
  cases r <;> cases i <;> cases j <;> simp [bits,toggle] <;> try omega
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev Stack := List (Bool × Mask)

def Apart (s : Bool) : Stack → Prop
  | [] => True
  | (t,_)::_ => s ≠ t

def Clean : Stack → Prop
  | [] => True
  | (s,b)::u => b ≠ blank ∧ Apart s u ∧ Clean u

def unpack (s : Bool) : Stack → Mask × Stack
  | [] => (blank,[])
  | (t,b)::u => if s=t then (b,u) else (blank,(t,b)::u)

def pack (s : Bool) (b : Mask) (u : Stack) : Stack :=
  if b = blank then u else (s,b)::u

def push (m : Mark) (u : Stack) : Stack :=
  let p := unpack m.side u
  pack m.side (toggle m p.1) p.2

def mass (s r : Bool) : Stack → Nat
  | [] => 0
  | (t,b)::u => (if s=t then bits r b else 0) + mass s r u

variable {s r : Bool} {b : Mask} {u : Stack}

theorem unfold_top (s : Bool) (h : Clean u) :
    u = pack s (unpack s u).1 (unpack s u).2 ∧
    Apart s (unpack s u).2 ∧ Clean (unpack s u).2 := by
  cases u with
  | nil => exact ⟨rfl,True.intro,True.intro⟩
  | cons z u =>
    obtain ⟨t,b⟩ := z
    by_cases eq : s=t
    · subst t
      simpa only [unpack,if_true,pack,if_neg h.1,true_and] using h.2
    simp only [unpack,if_neg eq,pack,if_true]
    exact ⟨True.intro,eq,h⟩

theorem unpack_pack (b : Mask) (a : Apart s u) : unpack s (pack s b u) = (b,u) := by
  by_cases zero : b = blank
  · subst b
    cases u with
    | nil => rfl
    | cons z u =>
      obtain ⟨t,b⟩ := z
      simp only [pack,if_true,unpack,if_neg (show s ≠ t from a)]
  simp only [pack,if_neg zero,unpack,if_true]

theorem pushed (m : Mark) (h : Clean u) : Clean (push m u) := by
  obtain ⟨_,a,c⟩ := unfold_top m.side h
  simp only [push,pack]
  split
  · exact c
  exact ⟨by assumption,a,c⟩

theorem double (m : Mark) (h : Clean u) : push m (push m u) = u := by
  obtain ⟨eq,a,_⟩ := unfold_top m.side h
  simp only [push,unpack_pack _ a,twice]
  exact eq.symm

theorem independent (m n : Mark) (side : m.side = n.side) (h : Clean u) :
    push m (push n u) = push n (push m u) := by
  obtain ⟨_,a,_⟩ := unfold_top n.side h
  simp only [push,side,unpack_pack _ a,commute m n]

theorem mass_pack (s r t : Bool) (b : Mask) (u : Stack) :
    mass s r (pack t b u) = (if s=t then bits r b else 0) + mass s r u := by
  unfold pack
  split
  · subst b; cases r <;> simp [bits,blank]
  rfl

theorem charge (s r : Bool) (m : Mark) (h : Clean u) :
    mass s r (push m u) ≤ mass s r u + if s=m.side ∧ r=m.row then 1 else 0 := by
  have eq := congrArg (mass s r) (unfold_top m.side h).1
  simp only [push,mass_pack] at eq ⊢
  have := cost m r (unpack m.side u).1
  by_cases e : s = m.side <;> simp [e] at eq ⊢ <;> omega

/-! Physical mixed events. A row labels a member of A,Q and a column
    a member of P,B. The over bit is true when the row is above. -/
structure Cross where
  row : Nat
  col : Nat
  over : Bool
deriving DecidableEq

abbrev Word := List Cross

structure Pair where
  lo : Nat
  hi : Nat
  lt : lo < hi

def Pair.has (X : Pair) (i : Nat) := i = X.lo ∨ i = X.hi
instance (X : Pair) (i : Nat) : Decidable (X.has i) := inferInstanceAs (Decidable (_ ∨ _))

def Pair.key (X : Pair) (i : Nat) := decide (i = X.hi)
def Pair.gap (X : Pair) := X.hi - X.lo

theorem Pair.distinct (X : Pair) {i j : Nat} (a : X.has i) (b : X.has j)
    (eq : X.key i = X.key j) : i = j := by
  have := X.lt
  simp [Pair.key] at eq
  unfold Pair.has at *
  omega

def keep (X Y : Pair) (x : Cross) := X.has x.row ∧ Y.has x.col
instance (X Y : Pair) (x : Cross) : Decidable (keep X Y x) :=
  inferInstanceAs (Decidable (X.has x.row ∧ Y.has x.col))

def mark (X Y : Pair) (x : Cross) : Mark :=
  ⟨xor (X.key x.row) (Y.key x.col), X.key x.row, x.over⟩

def act (X Y : Pair) (x : Cross) (u : Stack) :=
  if keep X Y x then push (mark X Y x) u else u

def read (X Y : Pair) : Word → Stack
  | [] => []
  | x::w => act X Y x (read X Y w)

def meetings (i j : Nat) : Word → Nat
  | [] => 0
  | x::w => (if x.row = i ∧ x.col = j then 1 else 0) + meetings i j w

variable (X Y : Pair) {x y : Cross} {v w : Word} {i j : Nat}

theorem clean_read (w : Word) : Clean (read X Y w) := by
  induction w with
  | nil => exact True.intro
  | cons x w ih =>
    simp only [read,act]
    split
    · exact pushed _ ih
    exact ih

theorem preceding (l : Word) (h : read X Y v = read X Y w) :
    read X Y (l ++ v) = read X Y (l ++ w) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact congrArg (act X Y x) ih

theorem action_double (x : Cross) (h : Clean u) : act X Y x (act X Y x u) = u := by
  by_cases e : keep X Y x
  · simp [act,e,double _ h]
  simp [act,e]

theorem action_swap (h : Clean u) (compat : keep X Y x → keep X Y y →
    x.row ≠ y.row ∧ x.col ≠ y.col) :
    act X Y x (act X Y y u) = act X Y y (act X Y x u) := by
  by_cases a : keep X Y x
  · by_cases c : keep X Y y
    · simp only [act,if_pos a,if_pos c]
      apply independent _ _ _ h
      have r : X.key x.row ≠ X.key y.row := fun e =>
        (compat a c).1 (X.distinct a.1 c.1 e)
      have t : Y.key x.col ≠ Y.key y.col := fun e =>
        (compat a c).2 (Y.distinct a.2 c.2 e)
      unfold mark
      cases d : X.key x.row <;> cases e : X.key y.row <;>
        cases f : Y.key x.col <;> cases g : Y.key y.col <;>
        simp [d,e,f,g] at r t ⊢
    simp only [act,if_neg c]
  simp only [act,if_neg a]

theorem same_col (r s t : Bool) (e : xor r s = xor r t) : s = t := by
  cases r <;> cases s <;> cases t <;> simp_all

theorem load (a : X.has i) (c : Y.has j) (w : Word) :
    mass (xor (X.key i) (Y.key j)) (X.key i) (read X Y w) ≤ meetings i j w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    rw [read,meetings]
    by_cases hit : keep X Y x
    · simp only [act,if_pos hit]
      apply Nat.le_trans (charge _ _ _ (clean_read X Y w))
      split
      · rename_i eq
        have row := X.distinct a hit.1 eq.2
        have side : xor (X.key i) (Y.key j) = xor (X.key x.row) (Y.key x.col) := eq.1
        rw [row] at side
        have col := Y.distinct c hit.2 (same_col _ _ _ side)
        rw [if_pos ⟨row.symm,col.symm⟩]
        omega
      omega
    simp only [act,if_neg hit]
    omega

/-- The printed four-strand projection, up to independent exchanges.
    The two-bit labels are AP=00, AB=01, QP=10, QB=11. -/
def encoded (row col over : Bool) : Mark := ⟨xor row col,row,over⟩
def pq := encoded true false false
def qp := encoded true false true
def pa := encoded false false false
def qb := encoded true true true
def ab := encoded false true true
def ba := encoded false true false

def pattern : List Mark := [pq,qp,pa,qb,ab,ba,qb,pa,qp,pq,pa,qb,ba,ab,qb,pa]
def printed : Stack := pattern.foldr push []

theorem printed_mass (s r : Bool) : mass s r printed = 4 := by
  cases s <;> cases r <;> decide

theorem protected_pair (a : X.has i) (c : Y.has j) (ok : read X Y w = printed) :
    4 ≤ meetings i j w := by
  have h := load X Y a c w
  rw [ok,printed_mass] at h
  exact h

/-! Same-list projections replay adjacent swaps from the initial order.
The potential for distinct i<j is the truncated difference pos(j)-pos(i).
It changes by at most one per crossing and vanishes on one side of a
meeting. A closed replay reaching a meeting pays for both directions. -/

abbrev Order := Nat → Nat
abbrev Moves := List (Nat × Nat)

def Touch (X : Pair) (a b : Nat) := X.has a ∧ X.has b ∧ a ≠ b
def Seen (X : Pair) (m : Moves) := ∃ a b, (a,b) ∈ m ∧ Touch X a b

def Adjacent (f : Order) (a b : Nat) := f a + 1 = f b ∨ f b + 1 = f a
def swap (f : Order) (a b : Nat) (i : Nat) :=
  if i = a then f b else if i = b then f a else f i

inductive Replay : Order → Moves → Order → Prop
  | nil (f) : Replay f [] f
  | step {f g l a b} :
    Adjacent f a b → Replay (swap f a b) l g → Replay f ((a,b)::l) g

def height (X : Pair) (f : Order) := f X.hi - f X.lo

variable {f g : Order} {a b : Nat} {l : Moves}

theorem change (adj : Adjacent f a b) :
    height X f ≤ height X (swap f a b) + 1 ∧
    height X (swap f a b) ≤ height X f + 1 := by
  have := X.lt
  unfold Adjacent at adj
  unfold height swap
  split <;> repeat' split
  all_goals subst_vars; omega

theorem zero_side (hit : Touch X a b) :
    height X f = 0 ∨ height X (swap f a b) = 0 := by
  rcases hit with ⟨(rfl|rfl),(rfl|rfl),ne⟩ <;> try contradiction
  all_goals
    have e := Nat.ne_of_lt X.lt
    simp only [height,swap,if_true,if_neg e,if_neg (Ne.symm e)]
    omega

theorem variation (r : Replay f l g) : height X g ≤ height X f + l.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | step adj _ ih =>
    rw [List.length_cons]
    have := change X adj
    omega

theorem round_trip (r : Replay f l g) (hit : Seen X l) :
    height X f + height X g ≤ l.length := by
  induction r with
  | nil => simp [Seen] at hit
  | @step f g l a b adj rest ih =>
    rw [List.length_cons]
    have step := change X adj
    obtain ⟨u,v,mem,h⟩ := hit
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      have := variation X rest
      have := zero_side X (f := f) h
      omega
    have := ih ⟨u,v,tail,h⟩
    omega

theorem distance (r : Replay id l id) (hit : Seen X l) : 2*X.gap ≤ l.length := by
  have h := round_trip X r hit
  change X.gap + X.gap ≤ l.length at h
  omega

/-! Count all mixed events without assuming all indices are in range.
    Out-of-range entries can only weaken the lower bound. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_add (f g : Nat → Nat) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,sum,sum]; omega

theorem sum_const (a n : Nat) : sum (fun _ => a) n = a*n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Nat.mul_succ]

theorem sum_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sum_zero {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = 0) : sum f n = 0 := by
  have := sum_le (g := fun _ => 0) (fun i hi => Nat.le_of_eq (h i hi))
  rw [sum_const,Nat.zero_mul] at this
  omega

theorem single (a n : Nat) :
    sum (fun i => if a = i then 1 else 0) n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sum]
    by_cases eq : a=n
    · rw [sum_zero (by intro i hi; exact if_neg (by omega))]
      simp [eq]
    rw [if_neg eq]
    exact ih

def floorCount (u v : Nat) (w : Word) := ∀ i, i < u → ∀ j, j < v → 4 ≤ meetings i j w

theorem sum_meetings (u v : Nat) (w : Word) :
    sum (fun i => sum (fun j => meetings i j w) v) u ≤ w.length := by
  induction w with
  | nil => simp [meetings,sum_const]
  | cons x w ih =>
    simp only [meetings,sum_add,List.length_cons]
    have h : sum (fun i => sum (fun j => if x.row = i ∧ x.col = j then 1 else 0) v) u ≤ 1 := by
      refine Nat.le_trans (sum_le ?_) (single x.row u)
      intro i _
      by_cases eq : x.row = i
      · simpa only [eq,true_and,if_true] using single x.col v
      simp [eq,sum_const]
    omega

theorem baseline {u v : Nat} (floor : floorCount u v w) :
    4*u*v ≤ w.length := by
  have le : sum (fun _ => sum (fun _ => 4) v) u ≤
      sum (fun i => sum (fun j => meetings i j w) v) u :=
    sum_le (fun i hi => sum_le (fun j hj => floor i hi j hj))
  simp only [sum_const] at le
  rw [Nat.mul_right_comm 4 v] at le
  exact Nat.le_trans le (sum_meetings u v w)

/-! A relaxation of the elementary moves. The internal lists at each
frame must be genuine closed adjacent-swap replays in the fixed order.
A mixed swap can stand for a commutation or the two mixed events of a
triangle. Triangles entirely in one list leave the mixed sequence alone. -/
structure Diagram where
  rows : Moves
  cols : Moves
  word : Word
  rowReplay : Replay id rows id
  colReplay : Replay id cols id

def Diagram.size (D : Diagram) := D.word.length + D.rows.length + D.cols.length

def Linked (m : Moves) (x y : Nat) :=
  x ≠ y ∧ ((x,y) ∈ m ∨ (y,x) ∈ m)

theorem linked_seen (h : Linked l i j) (a : X.has i) (b : X.has j) : Seen X l := by
  rcases h with ⟨ne,h|h⟩
  · exact ⟨_,_,h,a,b,ne⟩
  exact ⟨_,_,h,b,a,Ne.symm ne⟩

inductive Edit (D E : Diagram) : Prop
  | same : D.word = E.word → Edit D E
  | insert (l r : Word) (x : Cross) :
    D.word = l ++ r → E.word = l ++ x::x::r → Edit D E
  | delete (l r : Word) (x : Cross) :
    D.word = l ++ x::x::r → E.word = l ++ r → Edit D E
  | exchange (l r : Word) (x y : Cross) :
    D.word = l ++ x::y::r → E.word = l ++ y::x::r →
    (x.row = y.row → Linked D.cols x.col y.col) →
    (x.col = y.col → Linked D.rows x.row y.row) → Edit D E

variable {D E : Diagram}

theorem untouched (e : Edit D E) (u : ¬ Seen X D.rows) (v : ¬ Seen Y D.cols) :
    read X Y D.word = read X Y E.word := by
  cases e with
  | same eq => rw [eq]
  | insert l r x a b =>
    rw [a,b]
    exact preceding X Y l (action_double X Y x (clean_read X Y r)).symm
  | delete l r x a b =>
    rw [a,b]
    exact preceding X Y l (action_double X Y x (clean_read X Y r))
  | exchange l r x y a b row col =>
    rw [a,b]
    refine preceding X Y l (action_swap X Y (clean_read X Y r) ?_)
    intro left right
    exact ⟨fun eq => v (linked_seen Y (row eq) left.2 right.2),
      fun eq => u (linked_seen X (col eq) left.1 right.1)⟩

/-- Every source frame belongs to F. F can express a budget, or
    membership in a particular recorded history. -/
inductive Play (F : Diagram → Prop) : Diagram → Diagram → Prop
  | stop (D) : Play F D D
  | next {D E G} : F D → Edit D E → Play F E G → Play F D G

variable {F : Diagram → Prop}

theorem conserved (p : Play F D E)
    (u : ∀ Z, F Z → ¬ Seen X Z.rows) (v : ∀ Z, F Z → ¬ Seen Y Z.cols) :
    read X Y D.word = read X Y E.word := by
  induction p with
  | stop => rfl
  | next ok e _ ih => exact (untouched X Y e (u _ ok) (v _ ok)).trans ih

structure Split where
  left : Nat
  right : Nat
  lp : 0 < left
  rp : 0 < right

def Split.size (U : Split) := U.left + U.right
def Split.thin (U : Split) := min U.left U.right
def Split.valid (U : Split) (X : Pair) :=
  X.lo < U.left ∧ U.left ≤ X.hi ∧ X.hi < U.size

theorem far (U : Split) (h : i < U.size) :
    ∃ X : Pair, U.valid X ∧ X.has i ∧ U.thin ≤ X.gap := by
  have := U.lp
  have := U.rp
  unfold Split.size at h
  by_cases first : i < U.left
  · refine ⟨⟨i,U.left+U.right-1,by omega⟩,?_,Or.inl rfl,?_⟩ <;>
      simp only [Split.valid,Split.size,Split.thin,Pair.gap] <;> omega
  exact ⟨⟨0,i,by omega⟩,⟨U.lp,by dsimp only; omega,h⟩,Or.inr rfl,by
    simp only [Pair.gap,Split.thin]; omega⟩

variable (U W : Split)

def base := 4*U.size*W.size

/-- The algebraic starting condition. Each projected crossing sequence
    need only have the printed signature. -/
def Printed (w : Word) := ∀ X Y, U.valid X → W.valid Y → read X Y w = printed

def Locked (w : Word) := ∀ X Y, U.valid X → W.valid Y →
    U.thin ≤ X.gap → W.thin ≤ Y.gap → read X Y w = printed

def Full (D : Diagram) := floorCount U.size W.size D.word

theorem lock_initial (h : Printed U W w) : Locked U W w :=
  fun X Y hx hy _ _ => h X Y hx hy

theorem no_deficit (h : Locked U W D.word) : Full U W D := by
  intro i hi j hj
  obtain ⟨X,valid,mem,le⟩ := far U hi
  obtain ⟨Y,valid',mem',le'⟩ := far W hj
  exact protected_pair X Y mem mem' (h X Y valid valid' le le')

theorem empty_deficit (h : E.word = []) : ¬ Full U W E := by
  intro all
  have := all 0 (Nat.lt_of_lt_of_le U.lp (Nat.le_add_right _ _))
    0 (Nat.lt_of_lt_of_le W.lp (Nat.le_add_right _ _))
  simp [h,meetings] at this

def Big (D : Diagram) :=
  (∃ X, U.valid X ∧ U.thin ≤ X.gap ∧ Seen X D.rows) ∨
  (∃ Y, W.valid Y ∧ W.thin ≤ Y.gap ∧ Seen Y D.cols)

/-- Strong contrapositive form of the first-deficit argument. Either
    every far rectangle stays protected to the end, or some earlier
    frame, still at full mixed counts, already contains a distant pair. -/
theorem first_deficit (p : Play F D E) (init : Locked U W D.word) :
    Locked U W E.word ∨ ∃ Z, F Z ∧ Full U W Z ∧ Big U W Z := by
  induction p with
  | stop => exact .inl init
  | @next D E G ok edit _ ih =>
    by_cases big : Big U W D
    · exact .inr ⟨D,ok,no_deficit U W init,big⟩
    apply ih
    intro X Y hx hy gx gy
    have absentU : ¬ Seen X D.rows := fun hit => big (.inl ⟨X,hx,gx,hit⟩)
    have absentW : ¬ Seen Y D.cols := fun hit => big (.inr ⟨Y,hy,gy,hit⟩)
    exact (untouched X Y edit absentU absentW).symm.trans (init X Y hx hy gx gy)

/-- Keep track of the side paying for the peak. -/
theorem source_of_peak (p : Play F D E) (init : Printed U W D.word) (lost : ¬ Full U W E) :
    ∃ Z, F Z ∧ Full U W Z ∧
      ((base U W + 2*U.thin ≤ Z.size ∧ ∃ X, U.valid X ∧ Seen X Z.rows) ∨
       (base U W + 2*W.thin ≤ Z.size ∧ ∃ Y, W.valid Y ∧ Seen Y Z.cols)) := by
  rcases first_deficit U W p (lock_initial U W init) with final | ⟨Z,ok,full,big⟩
  · exact (lost (no_deficit U W final)).elim
  have all : base U W ≤ Z.word.length := baseline full
  refine ⟨Z,ok,full,?_⟩
  unfold Diagram.size
  rcases big with ⟨X,v,le,seen⟩ | ⟨Y,v,le,seen⟩
  · have := distance X Z.rowReplay seen
    exact .inl ⟨by omega,X,v,seen⟩
  have := distance Y Z.colReplay seen
  exact .inr ⟨by omega,Y,v,seen⟩

theorem fixed_peak (p : Play F D E) (init : Printed U W D.word) (empty : E.word = []) :
    ∃ Z, F Z ∧ Full U W Z ∧ base U W + 2*min U.thin W.thin ≤ Z.size := by
  obtain ⟨Z,ok,full,d⟩ := source_of_peak U W p init (empty_deficit U W empty)
  exact ⟨Z,ok,full,by rcases d with h|h <;> omega⟩

theorem peak_budget {k : Nat} (p : Play (fun Z => Z.size ≤ base U W + k) D E)
    (init : Printed U W D.word) (empty : E.word = []) :
    2*min U.thin W.thin ≤ k := by
  obtain ⟨Z,ok,_,le⟩ := fixed_peak U W p init empty
  change Z.size ≤ base U W + k at ok
  omega

theorem crossing_cover (p : Play F D E) (init : Printed U W D.word) (empty : E.word = []) :
    (∀ X, U.valid X → ∃ Z, F Z ∧ Seen X Z.rows) ∨
    (∀ Y, W.valid Y → ∃ Z, F Z ∧ Seen Y Z.cols) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no Y hy
  apply Classical.byContradiction
  intro miss
  apply no
  intro X hx
  apply Classical.byContradiction
  intro absent
  have eq := conserved X Y p (fun Z ok hit => absent ⟨Z,ok,hit⟩) (fun Z ok hit => miss ⟨Z,ok,hit⟩)
  have le := protected_pair X Y (i := X.lo) (j := Y.lo) (.inl rfl) (.inl rfl)
    (eq.symm.trans (init X Y hx hy))
  simp [empty,meetings] at le


end BandBarrier

/-!
Bundle projections. A sweep can use *any* order of its constituent
crossings. Taking its ordered-pair multiset as the specification leaves
the physical scheduling of a legal sweep outside this proof.
-/
namespace BandBarrier

variable (U W : Split) (X Y : Pair)

def band (high : Bool) : List Nat :=
  if high then List.range' U.left U.right else List.range' 0 U.left

def pick (high : Bool) := if high then X.hi else X.lo

theorem one {xs : List Nat} {a : Nat} (nd : xs.Nodup) (h : ∀ j, j ∈ xs ↔ j = a) :
    xs = [a] := by
  have hit := (h a).mpr rfl
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have e := (h x).mp (List.mem_cons_self _ _)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have eq := (h y).mp (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      subst y
      exact ((List.nodup_cons.mp nd).1 (List.mem_cons_self _ _)).elim

theorem pick_band (v : U.valid X) (r : Bool) :
    (band U r).filter (fun a => decide (X.has a)) = [pick X r] := by
  apply one
  · apply List.Nodup.sublist (List.filter_sublist _)
    cases r <;> exact List.nodup_range' _ _
  intro j
  unfold Split.valid Split.size at v
  cases r <;> simp [band,pick,List.mem_range',Pair.has]
  · omega
  constructor
  · rintro ⟨⟨i,_h,e⟩,hit⟩
    omega
  intro e
  exact ⟨⟨j-U.left,by omega,by omega⟩,.inr e⟩

theorem key_pick (r : Bool) : X.key (pick X r) = r := by
  cases r <;> simp [Pair.key,pick,Nat.ne_of_lt X.lt]

def grid (rs cs : List Nat) (o : Bool) : Word :=
  rs.bind fun i => cs.map fun j => ⟨i,j,o⟩

def sweep (m : Mark) := grid (band U m.row) (band W (xor m.side m.row)) m.over

def project (w : Word) := w.filter fun x => decide (keep X Y x)

theorem grid_project (rs cs : List Nat) (o : Bool) :
    project X Y (grid rs cs o) =
      grid (rs.filter fun a => decide (X.has a)) (cs.filter fun b => decide (Y.has b)) o := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    unfold project grid at *
    rw [List.bind_cons,List.filter_append,ih,List.filter_map,List.filter_cons]
    by_cases hit : X.has i
    · simp [Function.comp_def,keep,hit,List.bind_cons]
    simp [Function.comp_def,keep,hit]

def marks (w : Word) := (project X Y w).map (mark X Y)

theorem sweep_mark (v : U.valid X) (z : W.valid Y) {m : Mark} {w : Word}
    (perm : w.Perm (sweep U W m)) : marks X Y w = [m] := by
  have eq : (project X Y w).Perm (project X Y (sweep U W m)) := perm.filter _
  rw [sweep,grid_project,pick_band U X v,pick_band W Y z] at eq
  unfold marks
  rw [List.perm_singleton.mp eq]
  have e : xor m.row (xor m.side m.row) = m.side := by
    cases m.row <;> cases m.side <;> decide
  simp [mark,key_pick,e]

theorem read_marks (w : Word) : read X Y w = (marks X Y w).foldr push [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hit : keep X Y x <;> simp [read,act,hit,ih,marks,project]

inductive Schedule : List Mark → Word → Prop
  | nil : Schedule [] []
  | cons {m ms l r} : List.Perm l (sweep U W m) → Schedule ms r → Schedule (m::ms) (l ++ r)

theorem scheduled_marks (v : U.valid X) (z : W.valid Y) {ms : List Mark} {w : Word}
    (sched : Schedule U W ms w) : marks X Y w = ms := by
  induction sched with
  | nil => rfl
  | cons perm _ ih =>
    have eq := sweep_mark U W X Y v z perm
    simp only [marks,project,List.filter_append,List.map_append] at eq ih ⊢
    rw [eq,ih]
    rfl

theorem start {w : Word} (sched : Schedule U W pattern w) : Printed U W w := by
  intro X Y v z
  rw [read_marks,scheduled_marks U W X Y v z sched]
  rfl

theorem grid_length (rs cs : List Nat) (o : Bool) :
    (grid rs cs o).length = rs.length * cs.length := by
  induction rs with
  | nil => simp [grid]
  | cons i rs ih =>
    simp only [grid,List.bind_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

def area : List Mark → Nat
  | [] => 0
  | m::ms => (band U m.row).length * (band W (xor m.side m.row)).length + area ms

theorem scheduled_length {ms : List Mark} {w : Word} (sched : Schedule U W ms w) :
    w.length = area U W ms := by
  induction sched with
  | nil => rfl
  | cons perm _ ih =>
    rw [List.length_append,perm.length_eq,ih,sweep,grid_length,area]

theorem start_length {w : Word} (sched : Schedule U W pattern w) : w.length = base U W := by
  rw [scheduled_length U W sched]
  simp [pattern,area,pq,qp,pa,qb,ab,ba,encoded,band,base,Split.size,Nat.mul_add,
    Nat.add_mul,Nat.mul_assoc]
  omega

/-! Price of same-list insertions. A pair is charged on each
change from absent to present in consecutive frames.
Reinserting an already visible pair need not be charged for this bound.
-/

theorem count {X Y : Type} {xs : List X} {ys : List Y} (R : X → Y → Prop) (nd : xs.Nodup)
    (cover : ∀ u ∈ xs, ∃ v ∈ ys, R u v)
    (sep : ∀ u u' v, R u v → R u' v → u = u') :
    xs.length ≤ ys.length := by
  letI := Classical.typeDecidableEq Y
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons u xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨v,hv,hit⟩ := cover u (List.mem_cons_self _ _)
    have goes (x : X) (hx : x ∈ xs) : ∃ y ∈ ys.erase v, R x y := by
      obtain ⟨y,hy,ok⟩ := cover x (List.mem_cons_of_mem _ hx)
      have ne : y ≠ v := fun eq => miss ((sep x u v (eq ▸ ok) hit) ▸ hx)
      exact ⟨y,(List.mem_erase_of_ne ne).mpr hy,ok⟩
    have le := ih nd goes
    have len := (List.perm_cons_erase hv).length_eq
    simp only [List.length_cons] at len ⊢
    omega

def Split.product (S : Split) := S.left*S.right

/-- The packed index of an unordered pair of labels from opposite bands. -/
def names (k : Nat) (e : Nat × Nat) :=
  min e.1 e.2 = k/U.right ∧ max e.1 e.2 = U.left + k%U.right

theorem cover_count {l : Moves} (covered : ∀ X, U.valid X → Seen X l) :
    U.product ≤ l.length := by
  have h : ∀ k ∈ List.range U.product, ∃ e ∈ l, names U k e := by
    intro k hk
    have lo : k/U.right < U.left := (Nat.div_lt_iff_lt_mul U.rp).mpr (List.mem_range.mp hk)
    have hi := Nat.mod_lt k U.rp
    let X : Pair := ⟨k/U.right,U.left+k%U.right,by omega⟩
    have v : U.valid X := ⟨lo,Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
    obtain ⟨a,b,mem,e⟩ := covered X v
    refine ⟨(a,b),mem,?_⟩
    simp only [Touch,Pair.has,X,names] at e ⊢
    omega
  have sep : ∀ i j e, names U i e → names U j e → i = j := by
    intro i j e a b
    have eq : i/U.right = j/U.right := a.1.symm.trans b.1
    have rem : i%U.right = j%U.right := Nat.add_left_cancel (a.2.symm.trans b.2)
    have id := Nat.div_add_mod i U.right
    rw [eq,rem,Nat.div_add_mod] at id
    exact id.symm
  simpa using count (names U) (List.nodup_range _) h sep

def Paid (r c : Moves) (D : Diagram) :=
  (∀ X, Seen X D.rows → Seen X r) ∧ (∀ Y, Seen Y D.cols → Seen Y c)

def Fresh (before after added : Moves) :=
  ∀ X, Seen X after → Seen X before ∨ Seen X added

/-- Record the paid pairs per step. Fresh only requires an entry
    for pairs newly visible across the step. A real single insertion
    supplies at most one entry total, swaps and deletions supply none. -/
inductive Ledger (F : Diagram → Prop) : Diagram → Diagram → Moves → Moves → Prop
  | stop (D) : Ledger F D D [] []
  | next {D E G x y r c} : F D → Edit D E →
      Fresh D.rows E.rows x → Fresh D.cols E.cols y →
      Ledger F E G r c → Ledger F D G (x ++ r) (y ++ c)

variable {r c r' c' : Moves} {F : Diagram → Prop} {D E : Diagram}

theorem seen_append {X : Pair} {l k : Moves} :
    Seen X (l ++ k) ↔ Seen X l ∨ Seen X k := by
  simp [Seen,List.mem_append,or_and_right,exists_or]

theorem paid_history (p : Ledger F D E r c)
    (init : Paid r' c' D) (rr : ∀ X, Seen X r → Seen X r')
    (cc : ∀ Y, Seen Y c → Seen Y c') :
    Play (fun Z => F Z ∧ Paid r' c' Z) D E := by
  induction p with
  | stop => exact .stop _
  | next ok edit row col _ ih =>
    refine .next ⟨ok,init⟩ edit (ih ⟨?_,?_⟩ ?_ ?_)
    · intro X hx
      exact (row X hx).elim (init.1 X) (fun hit => rr X (seen_append.mpr (.inl hit)))
    · intro Y hy
      exact (col Y hy).elim (init.2 Y) (fun hit => cc Y (seen_append.mpr (.inl hit)))
    · exact fun X hx => rr X (seen_append.mpr (.inr hx))
    · exact fun Y hy => cc Y (seen_append.mpr (.inr hy))

theorem paid_cover (p : Play (fun Z => F Z ∧ Paid r c Z) D E)
    (init : Printed U W D.word) (empty : E.word = []) :
    U.product ≤ r.length ∨ W.product ≤ c.length := by
  rcases crossing_cover U W p init empty with u | w
  · left
    apply cover_count
    intro X v
    obtain ⟨_,ok,hit⟩ := u X v
    exact ok.2.1 X hit
  right
  apply cover_count
  intro Y v
  obtain ⟨_,ok,hit⟩ := w Y v
  exact ok.2.2 Y hit

theorem seen_pos {X : Pair} (h : Seen X r) : 0 < r.length := by
  cases r with
  | nil => simp [Seen] at h
  | cons => exact Nat.succ_pos _

/-- Peak and insertion lower bounds together, including the extra
    peak forced by an insertion-optimal history. -/
theorem price {k : Nat} (p : Ledger (fun Z => Z.size ≤ base U W + k) D E r c)
    (sched : Schedule U W pattern D.word) (u : D.rows = []) (v : D.cols = [])
    (empty : E.word = []) :
    D.size = base U W ∧
    2*min U.thin W.thin ≤ k ∧ min U.product W.product ≤ r.length+c.length ∧
    (r.length+c.length ≤ min U.product W.product →
      ((U.product ≤ W.product ∧ 2*U.thin ≤ k) ∨
       (W.product ≤ U.product ∧ 2*W.thin ≤ k))) := by
  have init := start U W sched
  have hist := paid_history (r':=r) (c':=c) p (by simp [Paid,Seen,u,v])
    (fun _ h => h) (fun _ h => h)
  have bill := paid_cover U W hist init empty
  obtain ⟨Z,⟨ok,paid⟩,_,side⟩ := source_of_peak U W hist init (empty_deficit U W empty)
  change Z.size ≤ base U W + k at ok
  refine ⟨by simp [Diagram.size,u,v,start_length U W sched],?_,by omega,?_⟩
  · rcases side with h|h <;> omega
  intro cheap
  rcases side with ⟨hi,X,_,hit⟩|⟨hi,Y,_,hit⟩
  · have := seen_pos (paid.1 X hit)
    omega
  have := seen_pos (paid.2 Y hit)
  omega

/-! The actual first loss and an extremal witness for equal widths. -/

theorem first_loss (p : Play F D E) (lost : ¬ Full U W E) :
    ∃ G, ¬ Full U W G ∧ Play (fun Z => F Z ∧ Full U W Z) D G := by
  induction p with
  | stop => exact ⟨_,lost,.stop _⟩
  | @next D E G ok edit _ ih =>
    by_cases full : Full U W D
    · obtain ⟨H,h,tail⟩ := ih lost
      exact ⟨H,h,.next ⟨ok,full⟩ edit tail⟩
    exact ⟨D,full,.stop _⟩

def AllOpposite (S : Split) (f : Diagram → Moves) (i : Nat) :=
  ∀ X, S.valid X → X.has i → ∃ Z, F Z ∧ Full U W Z ∧ Seen X (f Z)

/-- Choose actual endpoints of a lost meeting in the first deficient
    frame. One endpoint has met its whole opposite band in full frames. -/
theorem endpoint (p : Play F D E) (init : Printed U W D.word) (lost : ¬ Full U W E) :
    ∃ G i j, Play (fun Z => F Z ∧ Full U W Z) D G ∧
      i < U.size ∧ j < W.size ∧ meetings i j G.word < 4 ∧
      (AllOpposite U W (F:=F) U Diagram.rows i ∨
       AllOpposite U W (F:=F) W Diagram.cols j) := by
  obtain ⟨G,deficit,hist⟩ := first_loss U W p lost
  apply Classical.byContradiction
  intro no
  apply deficit
  intro i hi j hj
  by_cases ge : 4 ≤ meetings i j G.word
  · exact ge
  apply False.elim
  apply no
  refine ⟨G,i,j,hist,hi,hj,by omega,?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro noRow Y vY memY
  apply Classical.byContradiction
  intro noCol
  apply noRow
  intro X vX memX
  apply Classical.byContradiction
  intro absent
  have eq := conserved X Y hist (fun Z ok hit => absent ⟨Z,ok.1,ok.2,hit⟩)
    (fun Z ok hit => noCol ⟨Z,ok.1,ok.2,hit⟩)
  exact ge (protected_pair X Y memX memY (eq.symm.trans (init X Y vX vY)))

def Split.boundary (S : Split) (i : Nat) := i+1 = S.left ∨ i = S.left

theorem boundary {i m : Nat} (l : U.left = m) (r : U.right = m) (hi : i < U.size)
    (le : ∀ X, U.valid X → X.has i → X.gap ≤ m) : U.boundary i := by
  unfold Split.size at hi
  unfold Split.boundary
  by_cases first : i < U.left
  · let X : Pair := ⟨i,U.left+U.right-1,by have := U.rp; omega⟩
    have := le X (by simp only [Split.valid,Split.size,X]; omega) (.inl rfl)
    simp only [Pair.gap,X] at this
    omega
  have := U.lp
  let X : Pair := ⟨0,i,by omega⟩
  have := le X (by simp only [Split.valid,Split.size,X]; omega) (.inr rfl)
  simp only [Pair.gap,X] at this
  omega

/-- At optimal peak in equal widths some endpoint on the boundary
    has met its entire opposite band. In a frame of its farthest
    meeting the entire surplus, exactly 2m events, is in that list.
    This consequence needs no bound on total insertions. -/
theorem boundary_witness {m : Nat} (a : U.left = m) (q : U.right = m)
    (p : W.left = m) (b : W.right = m)
    (game : Play F D E) (init : Printed U W D.word) (lost : ¬ Full U W E)
    (cap : ∀ Z, F Z → Z.size ≤ base U W + 2*m) :
    (∃ i, U.boundary i ∧ AllOpposite U W (F:=F) U Diagram.rows i ∧
      ∃ X Z, U.valid X ∧ X.has i ∧ X.gap = m ∧ Seen X Z.rows ∧
        F Z ∧ Full U W Z ∧ Z.rows.length = 2*m ∧ Z.cols = [] ∧ Z.word.length = base U W) ∨
    (∃ j, W.boundary j ∧ AllOpposite U W (F:=F) W Diagram.cols j ∧
      ∃ Y Z, W.valid Y ∧ Y.has j ∧ Y.gap = m ∧ Seen Y Z.cols ∧
        F Z ∧ Full U W Z ∧ Z.cols.length = 2*m ∧ Z.rows = [] ∧ Z.word.length = base U W) := by
  obtain ⟨_,i,j,_,hi,hj,_,side⟩ := endpoint U W game init lost
  rcases side with rows|cols
  · have le (X : Pair) (v : U.valid X) (h : X.has i) : X.gap ≤ m := by
      obtain ⟨Z,ok,full,seen⟩ := rows X v h
      have len : base U W ≤ Z.word.length := baseline full
      have := distance X Z.rowReplay seen
      have bound := cap Z ok
      unfold Diagram.size at bound
      omega
    obtain ⟨X,v,h,g⟩ := far U hi
    obtain ⟨Z,ok,full,seen⟩ := rows X v h
    have len : base U W ≤ Z.word.length := baseline full
    have := distance X Z.rowReplay seen
    have bound := cap Z ok
    unfold Diagram.size at bound
    unfold Split.thin at g
    refine .inl ⟨i,boundary U a q hi le,rows,X,Z,v,h,by omega,seen,ok,full,
      by omega,List.length_eq_zero.mp (by omega),by omega⟩
  have le (Y : Pair) (v : W.valid Y) (h : Y.has j) : Y.gap ≤ m := by
    obtain ⟨Z,ok,full,seen⟩ := cols Y v h
    have len : base U W ≤ Z.word.length := baseline full
    have := distance Y Z.colReplay seen
    have bound := cap Z ok
    unfold Diagram.size at bound
    omega
  obtain ⟨Y,v,h,g⟩ := far W hj
  obtain ⟨Z,ok,full,seen⟩ := cols Y v h
  have len : base U W ≤ Z.word.length := baseline full
  have := distance Y Z.colReplay seen
  have bound := cap Z ok
  unfold Diagram.size at bound
  unfold Split.thin at g
  exact .inr ⟨j,boundary W p b hj le,cols,Y,Z,v,h,by omega,seen,ok,full,
    by omega,List.length_eq_zero.mp (by omega),by omega⟩

/-- Even a partial play below threshold protects the far signatures. -/
theorem below_threshold (game : Play (fun Z => Z.size < base U W + 2*min U.thin W.thin) D E)
    (init : Printed U W D.word) : Locked U W E.word ∧ Full U W E := by
  rcases first_deficit U W game (lock_initial U W init) with h|⟨Z,ok,full,big⟩
  · exact ⟨h,no_deficit U W h⟩
  have len : base U W ≤ Z.word.length := baseline full
  change Z.word.length + Z.rows.length + Z.cols.length < base U W + 2*min U.thin W.thin at ok
  rcases big with ⟨X,_,g,seen⟩|⟨Y,_,g,seen⟩
  · have := distance X Z.rowReplay seen
    omega
  have := distance Y Z.colReplay seen
  omega

theorem scheduled_peak {k : Nat}
    (game : Play (fun Z => Z.size ≤ D.size + k) D E)
    (sched : Schedule U W pattern D.word) (u : D.rows = []) (v : D.cols = [])
    (empty : E.word = []) : 2*min U.thin W.thin ≤ k := by
  have size : D.size = base U W := by simp [Diagram.size,u,v,start_length U W sched]
  rw [size] at game
  exact peak_budget U W game (start U W sched) empty

/-- The unequal example. Every solution dominates one of the two
    stated price points in peak allowance and charged entries. -/
theorem example_prices {k : Nat}
    (sched : Schedule ⟨1,5,by decide,by decide⟩ ⟨2,2,by decide,by decide⟩ pattern D.word)
    (u : D.rows = []) (v : D.cols = [])
    (game : Ledger (fun Z => Z.size ≤ 96+k) D E r c) (empty : E.word = []) :
    (2 ≤ k ∧ 5 ≤ r.length+c.length) ∨ (4 ≤ k ∧ 4 ≤ r.length+c.length) := by
  obtain ⟨_,h,bill,opt⟩ := price ⟨1,5,by decide,by decide⟩ ⟨2,2,by decide,by decide⟩
    (k:=k) game sched u v empty
  change 2 ≤ k at h
  change 4 ≤ r.length+c.length at bill
  change r.length + c.length ≤ 4 → ((5 ≤ 4 ∧ 2 ≤ k) ∨ (4 ≤ 5 ∧ 4 ≤ k)) at opt
  omega

end BandBarrier
