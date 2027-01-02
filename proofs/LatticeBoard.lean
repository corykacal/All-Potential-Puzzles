/-!
The corner slope theorem for actual boards, research/tilt/corner_slope.md.
Append to CornerSlope.lean and check with Lean 4.12 and --stdin.

A board is a finite list of cells in an integer lattice with d axes. A call
names an axis and a direction. The bead slides from cell to cell until the
next cell is missing. CornerSlope.lean works with abstract commands. Here
its laws are derived from this rule alone, so the slope theorem is stated
for boards, with a test that reads coordinates and immediate neighbours.
-/
namespace LatticeBoard
open CornerSlope

/-! ## Lists -/

section Lists
variable {A : Type}

theorem filter_le {P Q : A → Bool} (l : List A) (sub : ∀ a, P a = true → Q a = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    by_cases p : P a = true
    · simp only [List.filter_cons,p,sub a p,if_true,List.length_cons]
      omega
    by_cases q : Q a = true <;> simp only [List.filter_cons,p,q,if_true,if_false,List.length_cons,
      Bool.false_eq_true] <;> omega

theorem filter_lt {P Q : A → Bool} {l : List A} {a : A} (sub : ∀ a, P a = true → Q a = true)
    (mem : a ∈ l) (yes : Q a = true) (no : P a = false) :
    (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    have le := filter_le l sub
    rcases List.mem_cons.mp mem with rfl|mem
    · simp only [List.filter_cons,yes,no,if_true,if_false,List.length_cons,Bool.false_eq_true]
      omega
    have lt := ih mem
    by_cases p : P b = true
    · simp only [List.filter_cons,p,sub b p,if_true,List.length_cons]
      omega
    by_cases q : Q b = true <;> simp only [List.filter_cons,p,q,if_true,if_false,List.length_cons,
      Bool.false_eq_true] <;> omega

variable [DecidableEq A]

/-- How often a call occurs. -/
def copies (a : A) (w : List A) := (w.filter fun b => decide (b = a)).length

theorem copies_self (a : A) (w : List A) : copies a (a::w) = copies a w + 1 := by
  rw [copies,List.filter_cons_of_pos (by simp)]
  rfl

theorem copies_other {a b : A} (ne : b ≠ a) (w : List A) : copies a (b::w) = copies a w := by
  rw [copies,List.filter_cons_of_neg (by simpa using ne)]
  rfl

theorem erased (a : A) (w : List A) :
    (w.filter fun b => decide (b ≠ a)).length + copies a w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases e : b = a
    · rw [e,copies_self,List.filter_cons_of_neg (by simp),List.length_cons]
      omega
    rw [copies_other e,List.filter_cons_of_pos (by simpa using e),List.length_cons,List.length_cons]
    omega

theorem kept {a b : A} (ne : b ≠ a) (w : List A) :
    copies b (w.filter fun c => decide (c ≠ a)) = copies b w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases e : c = a
    · rw [e,List.filter_cons_of_neg (by simp),copies_other (Ne.symm ne)]
      exact ih
    rw [List.filter_cons_of_pos (by simpa using e)]
    by_cases f : c = b
    · rw [f,copies_self,copies_self,ih]
    rw [copies_other f,copies_other f,ih]

/-- If each of several different calls occurs m times, the script is long. -/
theorem crowd {N : List A} (nd : N.Nodup) {w : List A} {m : Nat} (all : ∀ a ∈ N, m ≤ copies a w) :
    N.length*m ≤ w.length := by
  induction N generalizing w with
  | nil => simp
  | cons a N ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have rest := ih nd (w := w.filter fun b => decide (b ≠ a)) (by
      intro b hb
      have ne : b ≠ a := fun e => out (e ▸ hb)
      rw [kept ne]
      exact all b (List.mem_cons_of_mem _ hb))
    have one := all a (List.mem_cons_self _ _)
    have sum := erased a w
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- A call is needed when some start fails without it, whatever else is
played. Then losing every copy must cost more than the whole budget. -/
theorem quota {S : Type} {step : S → A → S} {goal : S} {k : Nat} {w : List A} {a : A}
    (h : Robust step goal k w) {x : S} (stuck : ∀ u, a ∉ u → run step x u ≠ goal) :
    k+1 ≤ copies a w := by
  apply Nat.lt_of_not_le
  intro few
  have sum := erased a w
  refine stuck (w.filter fun b => decide (b ≠ a)) ?_ (h x _ (List.filter_sublist _) (by omega))
  intro mem
  simpa using (List.mem_filter.mp mem).2
end Lists

/-! ## All axes, and sums over them -/

def every : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (every n).map Fin.succ

theorem mem_every {n : Nat} (i : Fin n) : i ∈ every n := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (ih i))

theorem every_length (n : Nat) : (every n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [every,List.length_cons,List.length_map,ih]

theorem map_nodup {A B : Type} {f : A → B} (inj : ∀ a b, f a = f b → a = b) {l : List A}
    (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨fun mem => ?_,ih nd⟩
    obtain ⟨b,hb,e⟩ := List.mem_map.mp mem
    exact out (inj b a e ▸ hb)

theorem every_nodup (n : Nat) : (every n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [every,List.nodup_cons]
    refine ⟨fun mem => ?_,map_nodup (fun _ _ e => Fin.succ_inj.mp e) ih⟩
    obtain ⟨b,_,e⟩ := List.mem_map.mp mem
    exact Fin.succ_ne_zero b e

def total {A : Type} (f : A → Nat) (l : List A) : Nat := (l.map f).foldr (· + ·) 0

theorem total_le {A : Type} {f g : A → Nat} (l : List A) (le : ∀ a, f a ≤ g a) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (le a) ih

theorem total_lt {A : Type} {f g : A → Nat} {l : List A} (le : ∀ a, f a ≤ g a) {a : A}
    (mem : a ∈ l) (lt : f a < g a) : total f l < total g l := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Nat.add_lt_add_of_lt_of_le lt (total_le l le)
    exact Nat.add_lt_add_of_le_of_lt (le b) (ih mem)

/-! ## Boards and full slides -/

abbrev Point (d : Nat) := Fin d → Int
/-- An axis and a direction. True increases the coordinate. -/
abbrev Call (d : Nat) := Fin d × Bool

variable {d : Nat} {c : Call d} {p q r : Point d} {i : Fin d}

instance : DecidableEq (Point d) := fun p q =>
  decidable_of_iff (∀ i, p i = q i) ⟨funext,fun h i => congrFun h i⟩

def unit (up : Bool) : Int := if up then 1 else -1

/-- The neighbouring point in the direction of a call. -/
def next (c : Call d) (p : Point d) : Point d :=
  fun i => if i = c.1 then p i + unit c.2 else p i

structure Board (d : Nat) where
  cells : List (Point d)
  goal : Point d
  inside : goal ∈ cells

/-- The bead moves one cell at a time and stops in front of a wall. -/
inductive Slides (B : Board d) (c : Call d) : Point d → Point d → Prop
  | stop {p} : next c p ∉ B.cells → Slides B c p p
  | move {p q} : next c p ∈ B.cells → Slides B c (next c p) q → Slides B c p q

/-- The second point lies strictly further in the direction of the call. -/
def Past (c : Call d) (p q : Point d) : Prop := if c.2 = true then p c.1 < q c.1 else q c.1 < p c.1

instance (c : Call d) (p q : Point d) : Decidable (Past c p q) := by
  unfold Past; exact inferInstance

theorem next_same (c : Call d) (p : Point d) : next c p c.1 = p c.1 + unit c.2 := if_pos rfl
theorem next_other (ne : i ≠ c.1) : next c p i = p i := if_neg ne

theorem past_next (c : Call d) (p : Point d) : Past c p (next c p) := by
  unfold Past
  rw [next_same]
  cases c.2 <;> simp only [unit,if_true,if_false,Bool.false_eq_true] <;> omega

theorem Past.trans (a : Past c p q) (b : Past c q r) : Past c p r := by
  unfold Past at *
  split at a <;> simp_all only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem past_irrefl (c : Call d) (p : Point d) : ¬ Past c p p := by
  unfold Past
  split <;> omega

variable {B : Board d}

theorem Slides.unique (a : Slides B c p q) (b : Slides B c p r) : q = r := by
  induction a with
  | stop h =>
    cases b with
    | stop => rfl
    | move g _ => exact absurd g h
  | move h _ ih =>
    cases b with
    | stop g => exact absurd h g
    | move _ b => exact ih b

theorem Slides.inside (a : Slides B c p q) (hp : p ∈ B.cells) : q ∈ B.cells := by
  induction a with
  | stop => exact hp
  | move h _ ih => exact ih h

theorem Slides.blocked (a : Slides B c p q) : next c q ∉ B.cells := by
  induction a with
  | stop h => exact h
  | move _ _ ih => exact ih

theorem Slides.other (a : Slides B c p q) (ne : i ≠ c.1) : q i = p i := by
  induction a with
  | stop => rfl
  | move _ _ ih => exact ih.trans (next_other ne)

theorem Slides.along (a : Slides B c p q) : q = p ∨ Past c p q := by
  induction a with
  | stop => exact .inl rfl
  | @move p q _ _ ih =>
    rcases ih with e|h
    · exact .inr (e ▸ past_next c p)
    exact .inr ((past_next c p).trans h)

/-- Every slide ends. The cells ahead of the bead run out. -/
def room (B : Board d) (c : Call d) (p : Point d) := (B.cells.filter fun q => decide (Past c p q)).length

theorem room_next (h : next c p ∈ B.cells) : room B c (next c p) < room B c p :=
  filter_lt (fun _ hq => decide_eq_true ((past_next c p).trans (of_decide_eq_true hq))) h
    (decide_eq_true (past_next c p)) (decide_eq_false (past_irrefl _ _))

def go (B : Board d) (c : Call d) : Nat → Point d → Point d
  | 0, p => p
  | n+1, p => if next c p ∈ B.cells then go B c n (next c p) else p

theorem go_slides (n : Nat) (p : Point d) (le : room B c p ≤ n) : Slides B c p (go B c n p) := by
  induction n generalizing p with
  | zero => exact .stop fun h => by have := room_next h; omega
  | succ n ih =>
    unfold go
    split
    · rename_i h
      exact .move h (ih _ (by have := room_next h; omega))
    · rename_i h
      exact .stop h

def slide (B : Board d) (c : Call d) (p : Point d) := go B c B.cells.length p

theorem slide_spec (B : Board d) (c : Call d) (p : Point d) : Slides B c p (slide B c p) :=
  go_slides _ p (List.length_filter_le _ _)

/-- The bead is always in a cell. -/
abbrev Board.Cell (B : Board d) := {p : Point d // p ∈ B.cells}

def Board.step (B : Board d) (x : B.Cell) (c : Call d) : B.Cell :=
  ⟨slide B c x.val,(slide_spec B c x.val).inside x.property⟩

def Board.home (B : Board d) : B.Cell := ⟨B.goal,B.inside⟩

/-- The move table of a board is the slide and nothing else. -/
theorem step_iff {x y : B.Cell} : B.step x c = y ↔ Slides B c x.val y.val :=
  ⟨fun e => e ▸ slide_spec B c x.val,fun h => Subtype.ext ((slide_spec B c x.val).unique h)⟩

theorem idle_iff {x : B.Cell} : B.step x c = x ↔ next c x.val ∉ B.cells := by
  rw [step_iff]
  exact ⟨fun h => h.blocked,.stop⟩

/-! ## Which calls are needed -/

/-- Some cell still has to move in the direction of the call. -/
def Needs (B : Board d) (c : Call d) := ∃ p ∈ B.cells, Past c p B.goal

def back (c : Call d) : Call d := (c.1,!c.2)

theorem past_back : Past (back c) p q ↔ Past c q p := by
  unfold Past back
  cases c.2 <;> simp

/-- No other call helps a bead which has to move in the direction of c. -/
theorem persist {e : Call d} (ne : e ≠ c) (low : Past c p B.goal) (h : Slides B e p q) :
    Past c q B.goal := by
  by_cases ax : e.1 = c.1
  · have dir : e.2 = !c.2 := by
      have : e.2 ≠ c.2 := fun h => ne (Prod.ext ax h)
      revert this
      cases e.2 <;> cases c.2 <;> simp
    have eq : e = back c := Prod.ext ax dir
    rcases h.along with same|far
    · exact same ▸ low
    exact (past_back.mp (eq ▸ far)).trans low
  have same : q c.1 = p c.1 := h.other (Ne.symm ax)
  unfold Past at *
  rw [same]
  exact low

theorem still {x : B.Cell} {u : List (Call d)} (miss : c ∉ u) (low : Past c x.val B.goal) :
    Past c (run B.step x u).val B.goal := by
  induction u generalizing x with
  | nil => exact low
  | cons e u ih =>
    have ne : e ≠ c := fun h => miss (h ▸ List.mem_cons_self _ _)
    exact ih (fun h => miss (List.mem_cons_of_mem _ h)) (persist ne low (slide_spec B e x.val))

theorem needed {k : Nat} {w : List (Call d)} (h : Robust B.step B.home k w) (n : Needs B c) :
    k+1 ≤ copies c w := by
  obtain ⟨p,hp,low⟩ := n
  let x : B.Cell := ⟨p,hp⟩
  refine quota h (x:=x) fun u miss e => ?_
  have := still (x:=x) miss low
  rw [e] at this
  exact past_irrefl _ _ this

/-- The axis matters. Two cells differ in this coordinate. -/
def Varies (B : Board d) (i : Fin d) := ∃ p ∈ B.cells, p i ≠ B.goal i

theorem varies_iff : Varies B i ↔ ∃ p ∈ B.cells, ∃ q ∈ B.cells, p i ≠ q i := by
  constructor
  · rintro ⟨p,hp,ne⟩
    exact ⟨p,hp,_,B.inside,ne⟩
  rintro ⟨p,hp,q,hq,ne⟩
  by_cases e : p i = B.goal i
  · exact ⟨q,hq,fun h => ne (e.trans h.symm)⟩
  exact ⟨p,hp,e⟩

/-- The direction towards the goal on one axis. -/
def Board.sign (B : Board d) (i : Fin d) : Bool := B.cells.any fun p => decide (p i < B.goal i)

def Board.calls (B : Board d) : List (Call d) := (every d).map fun i => (i,B.sign i)

theorem calls_length (B : Board d) : B.calls.length = d := by
  rw [Board.calls,List.length_map,every_length]

theorem mem_calls {c : Call d} : c ∈ B.calls ↔ c.2 = B.sign c.1 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  intro h
  exact List.mem_map.mpr ⟨c.1,mem_every _,Prod.ext rfl h.symm⟩

theorem calls_nodup (B : Board d) : B.calls.Nodup :=
  map_nodup (fun _ _ e => congrArg Prod.fst e) (every_nodup d)

theorem sign_true : B.sign i = true ↔ ∃ p ∈ B.cells, p i < B.goal i := by
  unfold Board.sign
  simp only [List.any_eq_true,decide_eq_true_eq]

theorem needs_sign (v : Varies B i) : Needs B (i,B.sign i) := by
  obtain ⟨p,hp,ne⟩ := v
  cases h : B.sign i with
  | true =>
    obtain ⟨q,hq,lt⟩ := sign_true.mp h
    exact ⟨q,hq,lt⟩
  | false =>
    refine ⟨p,hp,?_⟩
    have : ¬ p i < B.goal i := fun lt => by
      rw [sign_true.mpr ⟨p,hp,lt⟩] at h
      cases h
    show B.goal i < p i
    omega

/-- On every axis the goal has the largest or the smallest coordinate. -/
def AtCorner (B : Board d) :=
  ∀ i, (∀ p ∈ B.cells, p i ≤ B.goal i) ∨ ∀ p ∈ B.cells, B.goal i ≤ p i

theorem corner_iff : AtCorner B ↔ ∀ i, ¬ Needs B (i,!B.sign i) := by
  constructor
  · rintro h i ⟨p,hp,far⟩
    cases s : B.sign i with
    | true =>
      rw [s] at far
      have far : B.goal i < p i := far
      obtain ⟨q,hq,lt⟩ := sign_true.mp s
      rcases h i with le|le
      · have := le p hp; omega
      · have := le q hq; omega
    | false =>
      rw [s] at far
      rw [sign_true.mpr ⟨p,hp,far⟩] at s
      cases s
  intro h i
  cases s : B.sign i with
  | true =>
    refine .inl fun p hp => Int.not_lt.mp fun lt => h i ⟨p,hp,?_⟩
    rw [s]
    exact lt
  | false =>
    refine .inr fun p hp => Int.not_lt.mp fun lt => ?_
    rw [sign_true.mpr ⟨p,hp,lt⟩] at s
    cases s

/-- If the goal is not a corner, both directions are needed on some axis. -/
theorem not_corner {k : Nat} {w : List (Call d)} (vary : ∀ i, Varies B i) (no : ¬ AtCorner B)
    (h : Robust B.step B.home k w) : (d+1)*(k+1) ≤ w.length := by
  rw [corner_iff] at no
  obtain ⟨i,both⟩ := Classical.not_forall.mp no
  have both := Classical.not_not.mp both
  have out : (i,!B.sign i) ∉ B.calls := by
    rw [mem_calls]
    cases B.sign i <;> simp
  have := crowd (List.nodup_cons.mpr ⟨out,calls_nodup B⟩) (w:=w) (m:=k+1) (by
    intro c mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact needed h both
    have e : c = (c.1,B.sign c.1) := Prod.ext rfl (mem_calls.mp mem)
    rw [e]
    exact needed h (needs_sign (vary c.1)))
  rwa [List.length_cons,calls_length] at this

/-! ## A corner satisfies the abstract laws -/

theorem at_most (at' : AtCorner B) (a : c ∈ B.calls) (hp : p ∈ B.cells) : ¬ Past c B.goal p := by
  intro far
  refine corner_iff.mp at' c.1 ⟨p,hp,?_⟩
  rw [← mem_calls.mp a]
  exact past_back.mpr far

theorem settled (at' : AtCorner B) (a : c ∈ B.calls) (hp : p ∈ B.cells)
    (high : ¬ Past c p B.goal) : p c.1 = B.goal c.1 := by
  have one := at_most at' a hp
  unfold Past at one high
  split at one <;> simp_all only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem laws (vary : ∀ i, Varies B i) (at' : AtCorner B) :
    ∃ b : Corner B.step B.home B.calls, b.below = fun c x => Past c x.val B.goal := by
  refine ⟨⟨calls_nodup B,fun c x => Past c x.val B.goal,?_,?_,?_,?_⟩,rfl⟩
  · intro c mem
    have e : c = (c.1,B.sign c.1) := Prod.ext rfl (mem_calls.mp mem)
    obtain ⟨p,hp,low⟩ := needs_sign (vary c.1)
    exact ⟨⟨p,hp⟩,e ▸ low⟩
  · exact fun c _ x e ne low => persist ne low (slide_spec B e x.val)
  · intro c mem x high
    rw [idle_iff]
    intro open'
    refine at_most at' mem open' ?_
    have eq := settled at' mem x.property high
    have step := past_next c x.val
    unfold Past at *
    rwa [eq] at step
  · exact fun c _ => past_irrefl _ _

/-- Distance to the goal along the axes. -/
def far (B : Board d) (p : Point d) := total (fun i => (B.goal i-p i).natAbs) (every d)

def reach (B : Board d) := (B.cells.map (far B)).foldr max 0

theorem far_le {p : Point d} (hp : p ∈ B.cells) : far B p ≤ reach B := by
  have all : ∀ l : List (Point d), p ∈ l → far B p ≤ (l.map (far B)).foldr max 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons q l ih =>
      intro h
      rw [List.map_cons,List.foldr_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_max_left _ _
      exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact all _ hp

def descent (at' : AtCorner B) : Descent B.step B.calls (reach B) where
  rank x := far B x.val
  bound x := far_le x.property
  less := by
    intro c mem x moved
    have spec := slide_spec B c x.val
    have hit : Past c x.val (slide B c x.val) := by
      rcases spec.along with e|h
      · exact absurd (Subtype.ext e) moved
      exact h
    have cap := at_most at' mem (spec.inside x.property)
    have near : (B.goal c.1-slide B c x.val c.1).natAbs < (B.goal c.1-x.val c.1).natAbs := by
      unfold Past at hit cap
      split at hit <;> simp_all only [if_true,if_false,Bool.false_eq_true] <;> omega
    refine total_lt (fun i => ?_) (mem_every c.1) near
    by_cases e : i = c.1
    · rw [e]; exact Nat.le_of_lt near
    show (B.goal i-slide B c x.val i).natAbs ≤ _
    rw [spec.other e]
    exact Nat.le_refl _

/-- Another cell where every call towards the goal meets a wall. -/
def SecondSink (B : Board d) :=
  ∃ p ∈ B.cells, p ≠ B.goal ∧ ∀ i, next (i,B.sign i) p ∉ B.cells

theorem sink_iff : Sink B.step B.home B.calls ↔ SecondSink B := by
  constructor
  · rintro ⟨x,off,all⟩
    refine ⟨x.val,x.property,fun e => off (Subtype.ext e),fun i => ?_⟩
    exact idle_iff.mp (all _ (mem_calls.mpr rfl))
  rintro ⟨p,hp,off,all⟩
  refine ⟨⟨p,hp⟩,fun e => off (congrArg Subtype.val e),fun c mem => idle_iff.mpr ?_⟩
  have e : c = (c.1,B.sign c.1) := Prod.ext rfl (mem_calls.mp mem)
  rw [e]
  exact all _

/-! ## The slope theorem for boards -/

theorem at_least {k : Nat} {w : List (Call d)} (vary : ∀ i, Varies B i)
    (h : Robust B.step B.home k w) : d*(k+1) ≤ w.length := by
  have := crowd (calls_nodup B) (w:=w) (m:=k+1) (by
    intro c mem
    have e : c = (c.1,B.sign c.1) := Prod.ext rfl (mem_calls.mp mem)
    rw [e]
    exact needed h (needs_sign (vary c.1)))
  rwa [calls_length] at this

/-- The goal is a corner and no other cell blocks all calls towards it. -/
def Single (B : Board d) := AtCorner B ∧ ¬ SecondSink B

/-- The shortest script costs d*k+C for every large budget k. -/
theorem corner_price (vary : ∀ i, Varies B i) (one : Single B) :
    ∃ L : Nat → Nat, (∀ k, Shortest B.step B.home k (L k)) ∧
      ∃ K C, d ≤ C ∧ C ≤ d*reach B ∧ (∀ k, L k ≤ d*k+C) ∧ ∀ k, K ≤ k → L k = d*k+C := by
  obtain ⟨b,_⟩ := laws vary one.1
  rcases dichotomy b (descent one.1) with ⟨sink,_⟩|⟨_,L,best,K,C,lo,hi,all,late⟩
  · exact absurd (sink_iff.mp sink) one.2
  rw [calls_length] at hi
  simp only [calls_length] at all late
  refine ⟨L,best,K,C,?_,hi,all,late⟩
  obtain ⟨w,h,len⟩ := (best 0).1
  have := at_least vary h
  omega

/-- On every other board each extra lost call costs at least one more. -/
theorem other_price (vary : ∀ i, Varies B i) (no : ¬ Single B) {k : Nat} {w : List (Call d)}
    (h : Robust B.step B.home k w) : (d+1)*(k+1) ≤ w.length := by
  by_cases at' : AtCorner B
  · have sink : SecondSink B := Classical.byContradiction fun s => no ⟨at',s⟩
    obtain ⟨b,_⟩ := laws vary at'
    have := sink_lower b (sink_iff.mpr sink) h
    rwa [calls_length] at this
  exact not_corner vary at' h

theorem shortest_unique {k m n : Nat} (a : Shortest B.step B.home k m)
    (b : Shortest B.step B.home k n) : m = n := by
  obtain ⟨⟨u,hu,rfl⟩,left⟩ := a
  obtain ⟨⟨v,hv,rfl⟩,right⟩ := b
  exact Nat.le_antisymm (left v hv) (right u hu)

/-- The eventual price d*k+C occurs exactly for a corner with one sink. -/
theorem slope (vary : ∀ i, Varies B i) {L : Nat → Nat} (best : ∀ k, Shortest B.step B.home k (L k)) :
    (∃ K C, ∀ k, K ≤ k → L k = d*k+C) ↔ Single B := by
  constructor
  · rintro ⟨K,C,late⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨w,h,len⟩ := (best (K+C)).1
    have := other_price vary no h
    have := late (K+C) (Nat.le_add_right _ _)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ] at *
    omega
  intro one
  obtain ⟨M,right,K,C,_,_,_,late⟩ := corner_price vary one
  exact ⟨K,C,fun k le => (shortest_unique (best k) (right k)).trans (late k le)⟩

/-! ## Scripts that only move towards the goal -/

/-- A corner has such a script exactly when no other cell is stuck. -/
theorem forward_iff (vary : ∀ i, Varies B i) (at' : AtCorner B) :
    (∃ w, w ⊆ B.calls ∧ Robust B.step B.home 0 w) ↔ ¬ SecondSink B := by
  obtain ⟨b,_⟩ := laws vary at'
  constructor
  · rintro ⟨w,sub,h⟩ sink
    obtain ⟨x,off,all⟩ := sink_iff.mpr sink
    exact off ((fixed all sub).symm.trans (h x w (.refl _) (Nat.le_refl _)))
  exact fun live => ⟨_,rounds_sub _ _,upper b (descent at') (fun s => live (sink_iff.mp s)) 0⟩

/-! ## Two more calls for every loss, on any board

Here the goal may be any cell and the bead may start in any given set of
cells. This is the lower bound of research/tilt/tilt_chain.md. -/

theorem repeated (m : Nat) (x : B.Cell) (c : Call d) :
    run B.step x (List.replicate (m+1) c) = B.step x c := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show run B.step (B.step x c) (List.replicate (m+1) c) = _
    rw [ih]
    exact idle_iff.mpr (slide_spec B c x.val).blocked

/-- Any set of possible starts is allowed. The first hypothesis says that no
script of fewer than n calls works when nothing is lost. -/
theorem two_more_from (start : B.Cell → Prop) {n k : Nat} {w : List (Call d)} (large : 2 ≤ n)
    (least : ∀ u, (∀ x, start x → run B.step x u = B.home) → n ≤ u.length)
    (h : ∀ x, start x → Safe B.step B.home k x w) : n+2*k ≤ w.length := by
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨u,v,rfl,lu,lv⟩ : ∃ u v, w = u ++ v ∧ u.length ≤ n-2 ∧ v.length ≤ 2*k+1 :=
    ⟨w.take (n-2),w.drop (n-2),(List.take_append_drop _ _).symm,List.length_take_le _ _,by
      rw [List.length_drop]; omega⟩
  have off : ∃ x, start x ∧ run B.step x u ≠ B.home := by
    apply Classical.byContradiction
    intro none
    have := least u fun x hx => Classical.byContradiction fun ne => none ⟨x,hx,ne⟩
    omega
  obtain ⟨x,hx,off⟩ := off
  have dir : ∃ c, Past c (run B.step x u).val B.goal := by
    apply Classical.byContradiction
    intro none
    refine off (Subtype.ext (funext fun i => ?_))
    have a : ¬ (run B.step x u).val i < B.goal i := fun h => none ⟨(i,true),h⟩
    have b : ¬ B.goal i < (run B.step x u).val i := fun h => none ⟨(i,false),h⟩
    show (run B.step x u).val i = B.goal i
    omega
  obtain ⟨c,low⟩ := dir
  have sum := erased c v
  have many : k+1 ≤ copies c v := by
    apply Nat.lt_of_not_le
    intro few
    have win := h x hx (u ++ v.filter fun b => decide (b ≠ c))
      ((List.filter_sublist _).append_left _) (by rw [List.length_append,List.length_append]; omega)
    rw [run_append] at win
    have stuck := still (u:=v.filter fun b => decide (b ≠ c)) (fun mem => by
      simpa using (List.mem_filter.mp mem).2) low
    rw [win] at stuck
    exact past_irrefl _ _ stuck
  have only : (v.filter fun b => decide (b = c)) = List.replicate (copies c v) c :=
    List.eq_replicate.mpr ⟨rfl,fun b hb => by simpa using (List.mem_filter.mp hb).2⟩
  obtain ⟨m,hm⟩ : ∃ m, copies c v = m+1 := ⟨copies c v-1,by omega⟩
  have := least (u ++ [c]) fun y hy => by
    have win := h y hy (u ++ v.filter fun b => decide (b = c))
      ((List.filter_sublist _).append_left _) (by
        rw [List.length_append,List.length_append,only,List.length_replicate]
        omega)
    rw [run_append,only,hm,repeated] at win
    rw [run_append]
    exact win
  rw [List.length_append,List.length_singleton] at this
  omega

/-- The same bound when every cell is a possible start. -/
theorem two_more {n k : Nat} {w : List (Call d)} (large : 2 ≤ n)
    (least : ∀ u, Robust B.step B.home 0 u → n ≤ u.length)
    (h : Robust B.step B.home k w) : n+2*k ≤ w.length :=
  two_more_from (fun _ => True) large (fun u all => least u fun x r sub len => by
    rw [sub.eq_of_length_le len]
    exact all x trivial) fun x _ => h x

end LatticeBoard
