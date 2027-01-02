import sys
from tree import prove, show, minima
rows=[int(v,16) for v in open('twelve.txt').read().split()[1:]]
t=show(prove(rows,[(2,5)]))
# wrap the tree text
import textwrap
t='\n'.join('  '+l for l in textwrap.wrap(t,92))
B=r'''
/-! ### A checked case tree for forced comparisons

Orders on the stages `0, …, n-1` are given by rows. Bit `y` of row `x` tells
whether `x < y`. A fact `(k, x, y)` says that `x` comes before `y` in the first
list when `k` is true and in the second list otherwise. -/

abbrev Fact := Bool × Nat × Nat

inductive Tree where
  /-- `x` before `y` and `y` before `x` are both known. -/
  | clash (k : Bool) (x y : Nat)
  /-- Use an old comparison. -/
  | old (k : Bool) (x y : Nat) (t : Tree)
  /-- From `x` before `y` before `z`. -/
  | trans (k : Bool) (x y z : Nat) (t : Tree)
  /-- `x` and `y` may not be compared, so the other list reverses them. -/
  | flip (k : Bool) (x y : Nat) (t : Tree)
  /-- Try both orders of `x` and `y` in one list. -/
  | split (k : Bool) (x y : Nat) (l r : Tree)

def less (L : List Nat) (x y : Nat) : Bool := (L.getD x 0).testBit y

/-- `x` and `y` are unrelated and share an upper or a lower bound. -/
def bar (L : List Nat) (x y : Nat) : Bool :=
  !(less L x y) && !(less L y x) && (List.range L.length).any fun u =>
    (less L x u && less L y u) || (less L u x && less L u y)

/-- `E` lists the pairs that are assumed not to be compared. -/
def check (L : List Nat) (E : List (Nat × Nat)) : List Fact → Tree → Bool
  | K, .clash k x y => K.contains (k, x, y) && K.contains (k, y, x)
  | K, .old k x y t => less L x y && decide (x < L.length) && decide (y < L.length) &&
      check L E ((k, x, y) :: K) t
  | K, .trans k x y z t => K.contains (k, x, y) && K.contains (k, y, z) &&
      check L E ((k, x, z) :: K) t
  | K, .flip k x y t => K.contains (k, x, y) && decide (x ≠ y) && decide (x < L.length) &&
      decide (y < L.length) && (E.contains (x, y) || bar L x y) &&
      check L E ((!k, y, x) :: K) t
  | K, .split k x y l r => decide (x ≠ y) && decide (x < L.length) && decide (y < L.length) &&
      check L E ((k, x, y) :: K) l && check L E ((k, y, x) :: K) r

def side (f g : Nat → Nat) (k : Bool) : Nat → Nat := if k then f else g

def Holds (f g : Nat → Nat) (p : Fact) : Prop := side f g p.1 p.2.1 < side f g p.1 p.2.2

/-- The stages `0, …, n-1`. -/
def Upto (n : Nat) (x : Nat) : Prop := x < n

/-- The order given by rows. -/
def Rel (L : List Nat) (x y : Nat) : Prop := less L x y = true

theorem bar_sound {L : List Nat} {f g : Nat → Nat} (pl : Plane (Upto L.length) (Rel L) f g)
    {x y : Nat} (hx : x < L.length) (hy : y < L.length) (h : bar L x y = true) :
    ¬ Below f g x y := by
  intro b
  simp only [bar, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨n1, _⟩, u, hu, c⟩ := h
  have no : ¬ Rel L x y := by unfold Rel; rw [n1]; exact Bool.false_ne_true
  rcases c with ⟨xu, yu⟩ | ⟨ux, uy⟩
  · exact no (pl.inside x y u hx hy hu xu b (pl.keeps y u hy hu yu)).1
  · exact no (pl.inside u x y hu hx hy uy (pl.keeps u x hu hx ux) b).2

theorem check_sound {L : List Nat} {E : List (Nat × Nat)} {f g : Nat → Nat}
    (pl : Plane (Upto L.length) (Rel L) f g) (none : ∀ p, p ∈ E → ¬ Below f g p.1 p.2) :
    ∀ (t : Tree) (K : List Fact), check L E K t = true → (∀ p, p ∈ K → Holds f g p) → False := by
  have inj : ∀ k x y, x < L.length → y < L.length → x ≠ y → side f g k x ≠ side f g k y := by
    intro k x y hx hy ne h
    cases k
    · exact ne (pl.injg x y hx hy h)
    · exact ne (pl.injf x y hx hy h)
  have mem : ∀ {K : List Fact} {p : Fact}, K.contains p = true → (∀ p, p ∈ K → Holds f g p) →
      Holds f g p := fun h a => a _ (List.contains_iff_mem.1 h)
  have push : ∀ {K : List Fact} {p : Fact}, Holds f g p → (∀ p, p ∈ K → Holds f g p) →
      ∀ q, q ∈ p :: K → Holds f g q := by
    intro K p hp a q hq
    cases hq with
    | head => exact hp
    | tail _ h => exact a q h
  intro t
  induction t with
  | clash k x y =>
    intro K h a
    simp only [check, Bool.and_eq_true] at h
    exact Nat.lt_asymm (mem h.1 a) (mem h.2 a)
  | old k x y t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨l, hx⟩, hy⟩, c⟩ := h
    have b := pl.keeps x y hx hy l
    refine ih _ c (push ?_ a)
    cases k
    · exact b.2
    · exact b.1
  | trans k x y z t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true] at h
    exact ih _ h.2 (push (Nat.lt_trans (mem h.1.1 a) (mem h.1.2 a)) a)
  | flip k x y t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨m, ne⟩, hx⟩, hy⟩, c⟩, d⟩ := h
    have hk : side f g k x < side f g k y := mem m a
    have nb : ¬ Below f g x y := by
      rcases c with c | c
      · exact none (x, y) (List.contains_iff_mem.1 c)
      · exact bar_sound pl hx hy c
    refine ih _ d (push ?_ a)
    show side f g (!k) y < side f g (!k) x
    have i := inj (!k) x y hx hy ne
    cases k
    · have hk' : g x < g y := hk
      have i' : f x ≠ f y := i
      show f y < f x
      rcases Nat.lt_or_gt_of_ne i' with l | l
      · exact absurd ⟨l, hk'⟩ nb
      · exact l
    · have hk' : f x < f y := hk
      have i' : g x ≠ g y := i
      show g y < g x
      rcases Nat.lt_or_gt_of_ne i' with l | l
      · exact absurd ⟨hk', l⟩ nb
      · exact l
  | split k x y l r il ir =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ne, hx⟩, hy⟩, cl⟩, cr⟩ := h
    rcases Nat.lt_or_gt_of_ne (inj k x y hx hy ne) with s | s
    · exact il _ cl (push s a)
    · exact ir _ cr (push s a)

/-- An accepted tree proves that every plane compares one of the listed pairs. -/
theorem forced_sound {L : List Nat} {E : List (Nat × Nat)} {t : Tree}
    (h : check L E [] t = true) {f g : Nat → Nat}
    (pl : Plane (Upto L.length) (Rel L) f g) : ∃ p, p ∈ E ∧ Below f g p.1 p.2 :=
  Classical.byContradiction fun no => check_sound pl
    (fun p hp b => no ⟨p, hp, b⟩) t [] h (fun p hp => by cases hp)

/-! ### Checks on a list of rows -/

/-- No loops, closed under composition, and nothing outside `0, …, n-1`. -/
def strictly (L : List Nat) : Bool := (List.range L.length).all fun x =>
  decide (L.getD x 0 < 2 ^ L.length) && !(less L x x) &&
    (List.range L.length).all fun y => !(less L x y) || (L.getD y 0 &&& L.getD x 0) == L.getD y 0

theorem less_lt {L : List Nat} (h : strictly L = true) {x y : Nat} (l : Rel L x y) :
    x < L.length ∧ y < L.length := by
  have hx : x < L.length := by
    rcases Nat.lt_or_ge x L.length with q | q
    · exact q
    · unfold Rel less at l
      rw [List.getD_eq_default _ _ q, Nat.zero_testBit] at l
      cases l
  refine ⟨hx, ?_⟩
  have s := List.all_eq_true.1 h x (List.mem_range.2 hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  rcases Nat.lt_or_ge y L.length with q | q
  · exact q
  · have small : L.getD x 0 < 2 ^ y :=
      Nat.lt_of_lt_of_le s.1.1 (Nat.pow_le_pow_right (by decide) q)
    unfold Rel less at l
    rw [Nat.testBit_lt_two_pow small] at l
    cases l

theorem strict_of {L : List Nat} (h : strictly L = true) : Strict (Rel L) where
  irrefl x l := by
    have s := List.all_eq_true.1 h x (List.mem_range.2 (less_lt h l).1)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at s
    unfold Rel at l; rw [s.1.2] at l; cases l
  trans x y z l m := by
    have s := List.all_eq_true.1 h x (List.mem_range.2 (less_lt h l).1)
    simp only [Bool.and_eq_true] at s
    have t := List.all_eq_true.1 s.2 y (List.mem_range.2 (less_lt h l).2)
    unfold Rel at l m ⊢
    rw [l] at t
    have t' : L.getD y 0 &&& L.getD x 0 = L.getD y 0 := by simpa using t
    unfold less at m ⊢
    rw [← t', Nat.testBit_and, Bool.and_eq_true] at m
    exact m.2

/-- `a` and `b` are the two lists given as ranks of the stages. -/
def flat (L a b : List Nat) : Bool := (List.range L.length).all fun x =>
  (List.range L.length).all fun z =>
    let lo := fun x y => decide (a.getD x 0 < a.getD y 0) && decide (b.getD x 0 < b.getD y 0)
    (x == z || (a.getD x 0 != a.getD z 0 && b.getD x 0 != b.getD z 0)) &&
    (!(less L x z) || lo x z && (List.range L.length).all fun y =>
      !(lo x y && lo y z) || less L x y && less L y z)

theorem flat_sound {L a b : List Nat} (h : flat L a b = true) :
    Plane (Upto L.length) (Rel L) (a.getD · 0) (b.getD · 0) := by
  have at_ : ∀ x z, x < L.length → z < L.length → _ := fun x z hx hz =>
    List.all_eq_true.1 (List.all_eq_true.1 h x (List.mem_range.2 hx)) z (List.mem_range.2 hz)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not] at at_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy e
    rcases (at_ x y hx hy).1 with r | r
    · exact r
    · exact absurd e r.1
  · intro x y hx hy e
    rcases (at_ x y hx hy).1 with r | r
    · exact r
    · exact absurd e r.2
  · intro x y hx hy l
    rcases (at_ x y hx hy).2 with r | r
    · unfold Rel at l; rw [r] at l; cases l
    · exact r.1
  · intro x y z hx hy hz l p q
    rcases (at_ x z hx hz).2 with r | r
    · unfold Rel at l; rw [r] at l; cases l
    · rcases r.2 y hy with s | s
      · rcases s with s | s
        · rcases s with s | s
          · exact absurd p.1 s
          · exact absurd p.2 s
        · rcases s with s | s
          · exact absurd q.1 s
          · exact absurd q.2 s
      · exact s

/-- A stage that occurs in no row is minimal. -/
def lowest (L : List Nat) (x : Nat) : Bool := decide (x < L.length) &&
  (List.range L.length).all fun y => !(less L y x)

theorem lowest_sound {L : List Nat} {x : Nat} (h : lowest L x = true) :
    Minimal (Upto L.length) (Rel L) x := by
  simp only [lowest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  exact ⟨h.1, fun y hy l => by unfold Rel at l; rw [h.2 y hy] at l; cases l⟩

/-- Everything needed to recognize an exception in which `m` is always below `n`. -/
theorem exception_of {L a b : List Nat} {m n : Nat} {t : Tree}
    (h : (flat L a b && lowest L m && lowest L n && check L [(m, n)] [] t) = true) :
    Exception (Upto L.length) (Rel L) ∧
    ∀ f g, Plane (Upto L.length) (Rel L) f g → Below f g m n := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have all : ∀ f g, Plane (Upto L.length) (Rel L) f g → Below f g m n := by
    intro f g pl
    obtain ⟨p, hp, b⟩ := forced_sound h4 pl
    rw [List.mem_singleton.1 hp] at b
    exact b
  exact ⟨⟨⟨_, _, flat_sound h1⟩, fun ⟨f, g, pl, ap⟩ =>
    ap m n (lowest_sound h2) (lowest_sound h3) (all f g pl)⟩, all⟩

/-! ### The twelve stages

The stages `l W m U a n r b R Q H V` have the numbers `0, …, 11`. -/

def twelve : List Nat := [TWELVE]

/-- The ranks in the lists `l W m U a n r b R Q H V` and `r Q m V b n l R a W H U`. -/
def firstRank : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def secondRank : List Nat := [SECOND]

def twelveTree : Tree :=
TREE

theorem twelve_strict : Strict (Rel twelve) := strict_of (by decide)

/-- The order on twelve stages has a plane. In each of its planes the minimal
stage `m`, number 2, comes below the minimal stage `n`, number 5. -/
theorem twelve_forces : Exception (Upto 12) (Rel twelve) ∧
    ∀ f g, Plane (Upto 12) (Rel twelve) f g → Below f g 2 5 :=
  exception_of (L := twelve) (a := firstRank) (b := secondRank) (t := twelveTree) (by decide)

/-- From twelve stages on there are exceptions of every size. -/
theorem every_size (n : Nat) (h : 12 ≤ n) : Exception (Upto n) (Rel twelve) := by
  induction n, h using Nat.le_induction with
  | base => exact twelve_forces.1
  | succ n hn ih =>
    have big : ∀ x, Rel twelve x n → False := fun x l => by
      have := (less_lt (L := twelve) (by decide) l).2
      have e : twelve.length = 12 := rfl
      omega
    have big' : ∀ x, Rel twelve n x → False := fun x l => by
      have := (less_lt (L := twelve) (by decide) l).1
      have e : twelve.length = 12 := rfl
      omega
    have r := exception_pad ⟨List.range n, fun x hx => List.mem_range.2 hx⟩ ih (p := n)
      (Nat.lt_irrefl n) big big'
    have e : (fun x => Upto n x ∨ x = n) = Upto (n + 1) := by
      funext x; apply propext; unfold Upto; omega
    rwa [e] at r

end ComparableStarts
'''
F='lWmUanrbRQHV'; S='rQmVbnlRaWHU'
B=B.replace('TWELVE',', '.join(map(str,rows))).replace('SECOND',', '.join(str(S.index(c)) for c in F)).replace('TREE',t)
s=open('ComparableStarts.lean').read()
s=s[:s.index('\n/-! ### A checked case tree')] if '/-! ### A checked case tree' in s else s[:s.rindex('\nend ComparableStarts')]
open('ComparableStarts.lean','w').write(s+B)
