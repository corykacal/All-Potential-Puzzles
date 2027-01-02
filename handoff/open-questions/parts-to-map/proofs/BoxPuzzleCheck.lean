-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion
import Lean.Elab.Tactic.Basic

namespace BoxPuzzle

open Lean Elab Tactic in
/-- Proves `t = true` by asking the kernel to compute `t`. Nothing outside the kernel is trusted. -/
elab "by_kernel" : tactic => do
  let goal ← getMainGoal
  goal.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  replaceMainGoal []

open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le)

/-! ### Puzzles made of boxes -/

inductive Axis
  | X
  | Y
  | Z

def Axis.is : Axis → Axis → Bool
  | .X, .X => true
  | .Y, .Y => true
  | .Z, .Z => true
  | _, _ => false

theorem Axis.eq_of_is : ∀ {a b : Axis}, a.is b = true → a = b
  | .X, .X, _ => rfl
  | .Y, .Y, _ => rfl
  | .Z, .Z, _ => rfl

def axes : List Axis := [.X, .Y, .Z]

theorem mem_axes : ∀ a : Axis, a ∈ axes
  | .X => .head _
  | .Y => .tail _ (.head _)
  | .Z => .tail _ (.tail _ (.head _))

/-- A box with faces parallel to the axes, given by two opposite corners. -/
structure Box where
  x0 : Int
  y0 : Int
  z0 : Int
  x1 : Int
  y1 : Int
  z1 : Int

def Box.lo (b : Box) : Axis → Int
  | .X => b.x0
  | .Y => b.y0
  | .Z => b.z0

def Box.hi (b : Box) : Axis → Int
  | .X => b.x1
  | .Y => b.y1
  | .Z => b.z1

/-- A part is a union of boxes, drawn in a common frame. It is fixed or loose. -/
structure Part where
  fixed : Bool
  boxes : List Box

/-- The shift of every part along every axis. Parts are named by their place in the list. -/
abbrev Place (T : Type) := Nat → Axis → T

/-- A link says that one part stays at least `gap` units ahead of another along one axis. -/
abbrev Link := Bond Nat Axis

/-- Box `b` of part `i` and box `c` of part `j` are apart when one of these six links holds. Each
of them says that along one axis one of the boxes ends before the other begins. -/
def sides (i : Nat) (b : Box) (j : Nat) (c : Box) : List Link :=
  [⟨i, j, .X, b.x1 - c.x0⟩, ⟨j, i, .X, c.x1 - b.x0⟩, ⟨i, j, .Y, b.y1 - c.y0⟩,
    ⟨j, i, .Y, c.y1 - b.y0⟩, ⟨i, j, .Z, b.z1 - c.z0⟩, ⟨j, i, .Z, c.z1 - b.z0⟩]

/-- `b` is one of the boxes of part `i`. -/
def HasBox (parts : List Part) (i : Nat) (b : Box) : Prop :=
  ∃ p, parts.get? i = some p ∧ b ∈ p.boxes

/-- The rules of a puzzle. Any two boxes of different parts are apart. There can be further demands,
each a list of links of which one has to hold. They serve for statements such as "as long as the
slider stays inside". -/
def rules (parts : List Part) (also : List (List Link)) : Rules Nat Axis := fun D =>
  (∃ i j b c, i ≠ j ∧ HasBox parts i b ∧ HasBox parts j c ∧ D = (· ∈ sides i b j c)) ∨
    ∃ ls, ls ∈ also ∧ D = (· ∈ ls)

/-- The parts that may move. -/
def Loose (parts : List Part) (i : Nat) : Prop := ∃ p, parts.get? i = some p ∧ p.fixed = false

/-! ### What legal means -/

theorem holds_iff [Line T] {i j : Nat} {x : Axis} {m n : Int} {a : Place T} :
    (⟨i, j, x, m - n⟩ : Link).Holds a ↔ le (shift (a i x) m) (shift (a j x) n) :=
  (shift_le_shift _ _ _ _).symm

theorem side_apart [Line T] {i j : Nat} {b c : Box} {a : Place T} :
    (∃ l, l ∈ sides i b j c ∧ l.Holds a) ↔ ∃ x, le (shift (a i x) (b.hi x)) (shift (a j x) (c.lo x)) ∨
      le (shift (a j x) (c.hi x)) (shift (a i x) (b.lo x)) := by
  constructor
  · rintro ⟨l, m, h⟩
    simp only [sides, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.X, .inl (holds_iff.1 h)⟩
    · exact ⟨.X, .inr (holds_iff.1 h)⟩
    · exact ⟨.Y, .inl (holds_iff.1 h)⟩
    · exact ⟨.Y, .inr (holds_iff.1 h)⟩
    · exact ⟨.Z, .inl (holds_iff.1 h)⟩
    · exact ⟨.Z, .inr (holds_iff.1 h)⟩
  · rintro ⟨x | x | x, h | h⟩
    · exact ⟨_, .head _, holds_iff.2 h⟩
    · exact ⟨_, .tail _ (.head _), holds_iff.2 h⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), holds_iff.2 h⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), holds_iff.2 h⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), holds_iff.2 h⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), holds_iff.2 h⟩

/-- The point `q` of space lies strictly inside the box `b` of part `i`. -/
def Inside [Line T] (a : Place T) (i : Nat) (b : Box) (q : Axis → T) : Prop :=
  ∀ x, lt (shift (a i x) (b.lo x)) (q x) ∧ lt (q x) (shift (a i x) (b.hi x))

/-- **What legal means.** If every box has a positive size, then the rules ask exactly that no point
of space lies strictly inside two boxes of different parts. Faces may touch. -/
theorem legal_iff [Continuum T] {parts : List Part}
    (size : ∀ i b, HasBox parts i b → ∀ x, b.lo x < b.hi x) {a : Place T} :
    Legal (rules parts []) a ↔ ∀ i j b c, i ≠ j → HasBox parts i b → HasBox parts j c →
      ¬ ∃ q, Inside a i b q ∧ Inside a j c q := by
  constructor
  · rintro ok i j b c ne hb hc ⟨q, u, v⟩
    obtain ⟨x, h | h⟩ := side_apart.1 (ok _ (.inl ⟨i, j, b, c, ne, hb, hc, rfl⟩))
    · exact (u x).2 (le_trans h (le_of_lt (v x).1))
    · exact (v x).2 (le_trans h (le_of_lt (u x).1))
  · rintro no D (⟨i, j, b, c, ne, hb, hc, rfl⟩ | ⟨_, m, _⟩)
    · refine side_apart.2 (Classical.byContradiction fun far => no i j b c ne hb hc ?_)
      have mid : ∀ x, ∃ q, (lt (shift (a i x) (b.lo x)) q ∧ lt q (shift (a i x) (b.hi x))) ∧
          lt (shift (a j x) (c.lo x)) q ∧ lt q (shift (a j x) (c.hi x)) := by
        intro x
        have grow : ∀ (t : T) {m n : Int}, m < n → lt (shift t m) (shift t n) := by
          intro t m n h c
          have := whole_mono c
          rw [whole_shift, whole_shift] at this
          omega
        have bb := grow (a i x) (size i b hb x)
        have cc := grow (a j x) (size j c hc x)
        have bc : lt (shift (a j x) (c.lo x)) (shift (a i x) (b.hi x)) :=
          fun h => far ⟨x, .inl h⟩
        have cb : lt (shift (a i x) (b.lo x)) (shift (a j x) (c.hi x)) :=
          fun h => far ⟨x, .inr h⟩
        obtain ⟨m, m1, m2, m3, m4⟩ : ∃ m, le (shift (a i x) (b.lo x)) m ∧
            le (shift (a j x) (c.lo x)) m ∧ lt m (shift (a i x) (b.hi x)) ∧
            lt m (shift (a j x) (c.hi x)) :=
          (total (shift (a i x) (b.lo x)) (shift (a j x) (c.lo x))).elim
            (fun h => ⟨_, h, le_self _, bc, cc⟩) fun h => ⟨_, le_self _, h, bb, cb⟩
        obtain ⟨n, n1, n2, n3⟩ : ∃ n, le n (shift (a i x) (b.hi x)) ∧
            le n (shift (a j x) (c.hi x)) ∧ lt m n :=
          (total (shift (a i x) (b.hi x)) (shift (a j x) (c.hi x))).elim
            (fun h => ⟨_, le_self _, h, m3⟩) fun h => ⟨_, h, le_self _, m4⟩
        obtain ⟨q, q1, q2⟩ := dense n3
        exact ⟨q, ⟨lt_of_le_lt m1 q1, lt_of_lt_le q2 n1⟩, lt_of_le_lt m2 q1, lt_of_lt_le q2 n2⟩
      exact ⟨fun x => Classical.choose (mid x), fun x => (Classical.choose_spec (mid x)).1,
        fun x => (Classical.choose_spec (mid x)).2⟩
    · cases m

/-! ### Chains of links -/

/-- The whole number is not positive. -/
def low : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => true

theorem low_iff : ∀ {k : Int}, low k = true ↔ k ≤ 0
  | .ofNat n => by
    show Nat.beq n 0 = true ↔ _
    rw [Nat.beq_eq]
    show n = 0 ↔ (n : Int) ≤ 0
    omega
  | .negSucc n => ⟨fun _ => Int.le_of_lt (Int.negSucc_lt_zero n), fun _ => rfl⟩

/-- The listed links of `ctx` lead from part `p` to part `q` along the axis `x`, and their gaps add
up to at least `need`. -/
def chain (ctx : List Link) : List Nat → Nat → Nat → Axis → Int → Bool
  | [], p, q, _, need => Nat.beq p q && low need
  | i :: is, p, q, x, need =>
    match ctx.get? i with
    | some l => Nat.beq l.back p && (l.axis.is x && chain ctx is l.front q x (Int.sub need l.gap))
    | none => false

theorem chain_sound [Line T] {a : Place T} {ctx : List Link} (h : ∀ l, l ∈ ctx → l.Holds a) :
    ∀ (is : List Nat) (p q : Nat) (x : Axis) (need : Int), chain ctx is p q x need = true →
      le (shift (a p x) need) (a q x)
  | [], p, q, x, need, c => by
    simp only [chain, Bool.and_eq_true, Nat.beq_eq, low_iff] at c
    obtain ⟨rfl, c⟩ := c
    have := shift_le (a p x) c
    rwa [shift_zero] at this
  | i :: is, p, q, x, need, c => by
    unfold chain at c
    split at c
    · rename_i l e
      simp only [Bool.and_eq_true, Nat.beq_eq] at c
      obtain ⟨rfl, d, c⟩ := c
      have d := Axis.eq_of_is d
      subst d
      have u : le (shift (a l.back l.axis) l.gap) (a l.front l.axis) := h l (List.get?_mem e)
      have v := chain_sound h is _ _ _ _ c
      have w := le_trans (shift_mono (Int.sub need l.gap) u) v
      have e : l.gap + Int.sub need l.gap = need := by
        show l.gap + (need - l.gap) = need
        omega
      rwa [shift_shift, e] at w
    · cases c

/-- The link that says that `l` holds with nothing to spare or fails. -/
def rev (l : Link) : Link := ⟨l.front, l.back, l.axis, Int.neg l.gap⟩

theorem rev_of_not [Continuum T] {a : Place T} {l : Link} (h : ¬ l.Holds a) : (rev l).Holds a := by
  have u := shift_mono (-l.gap) ((total _ _).resolve_left h)
  rw [shift_shift, Int.add_right_neg, shift_zero] at u
  exact u

/-! ### Certificates -/

/-- Why a wall of the next room holds on the way out. It has room to spare at the time of passing,
or it follows from links that hold on the way out. -/
inductive Why
  | slack (path : List Nat)
  | kept (path : List Nat)

/-- A certificate that a legal motion inside a room can only leave it into listed rooms. It looks at a
time of passing, when the motion is still in the room, and at the way out just after it. Every link that
holds just after the time of passing also holds at the time of passing.
* `cut`: some links at the time of passing form a loop with a positive sum. This case is empty.
* `wall`: a link that was said to fail on the way out follows from links that hold there. This case
  is empty too.
* `enter`: the way out lies in a listed room.
* `split`: look at two boxes of two parts. One of six links holds.
* `also`: the same for a further demand.
* `turn`: on the way out a link holds or it fails.
* `lead`: a link that follows from links that hold on the way out.
* `kid`, `done`: one certificate for every link of a list. -/
inductive Tree
  | cut (p : Nat) (x : Axis) (path : List Nat)
  | wall (k : Nat) (path : List Nat)
  | enter (room : Nat) (whys : List Why)
  | split (i b j c : Nat) (kids : Tree)
  | also (k : Nat) (kids : Tree)
  | turn (l : Link) (yes no : Tree)
  | lead (l : Link) (path : List Nat) (next : Tree)
  | kid (first rest : Tree)
  | done

/-- Every wall of the next room holds on the way out. -/
def keeps (T W : List Link) : List Link → List Why → Bool
  | [], _ => true
  | _ :: _, [] => false
  | l :: ls, .slack p :: ps =>
    chain T p l.back l.front l.axis (Int.add l.gap 1) && keeps T W ls ps
  | l :: ls, .kept p :: ps => chain W p l.back l.front l.axis l.gap && keeps T W ls ps

def onlyTwo (parts : List Part) (i b j c : Nat) : Option (List Link) :=
  match parts.get? i, parts.get? j with
  | some p, some q =>
    match p.boxes.get? b, q.boxes.get? c with
    | some b, some c => bif Nat.beq i j then none else some (sides i b j c)
    | _, _ => none
  | _, _ => none

/-- Checks a certificate. `T` holds links that hold at the time of passing, `W` links that hold on the way
out and `X` links that fail there. With `some ls` the certificate has one branch for every link of
`ls`. -/
def check (parts : List Part) (also : List (List Link)) (rooms : List (List Link)) :
    Tree → Option (List Link) → List Link → List Link → List Link → Bool
  | .cut p x path, _, T, _, _ => chain T path p p x 1
  | .wall k path, _, _, W, X =>
    match X.get? k with
    | some f => chain W path f.back f.front f.axis f.gap
    | none => false
  | .enter s whys, _, T, W, _ =>
    match rooms.get? s with
    | some r => keeps T W r whys
    | none => false
  | .split i b j c kids, _, T, W, X =>
    match onlyTwo parts i b j c with
    | some ls => check parts also rooms kids (some ls) T W X
    | none => false
  | .also k kids, _, T, W, X =>
    match also.get? k with
    | some ls => check parts also rooms kids (some ls) T W X
    | none => false
  | .turn l yes no, _, T, W, X =>
    check parts also rooms yes none (l :: T) (l :: W) X &&
      check parts also rooms no none (rev l :: T) (rev l :: W) (l :: X)
  | .lead l path next, _, T, W, X =>
    chain W path l.back l.front l.axis l.gap && check parts also rooms next none (l :: T) (l :: W) X
  | .kid first rest, some (l :: ls), T, W, X =>
    check parts also rooms first none (l :: T) (l :: W) X &&
      check parts also rooms rest (some ls) T W X
  | .kid _ _, _, _, _, _ => false
  | .done, some [], _, _, _ => true
  | .done, _, _, _, _ => false

/-- Every listed link follows from `ctx`. -/
def follows (ctx : List Link) : List Link → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | l :: ls, p :: ps => chain ctx p l.back l.front l.axis l.gap && follows ctx ls ps

/-- The certificate of one room: some links that follow from its walls, and a tree. -/
structure Cert where
  known : List Link
  paths : List (List Nat)
  tree : Tree

/-- No way leads out of the room `walls` except into the listed rooms. -/
def closed (parts : List Part) (also : List (List Link)) (rooms : List (List Link))
    (walls : List Link) (c : Cert) : Bool :=
  follows walls c.known c.paths && check parts also rooms c.tree none c.known [] []

/-! ### The check is right -/

/-- The arrangement lies in the room: all walls of the room hold. -/
def In [Line T] (walls : List Link) (a : Place T) : Prop := ∀ l, l ∈ walls → l.Holds a

theorem follows_sound [Line T] {a : Place T} {ctx : List Link} (h : In ctx a) :
    ∀ (ls : List Link) (ps : List (List Nat)), follows ctx ls ps = true → In ls a
  | [], _, _ => fun _ m => nomatch m
  | l :: ls, p :: ps, c => by
    simp only [follows, Bool.and_eq_true] at c
    intro k m
    rcases List.mem_cons.1 m with rfl | m
    · exact chain_sound h _ _ _ _ _ c.1
    · exact follows_sound h ls ps c.2 k m

theorem onlyTwo_sound {parts : List Part} {i b j c : Nat} {ls : List Link}
    (h : onlyTwo parts i b j c = some ls) : ∃ b' c', i ≠ j ∧ HasBox parts i b' ∧
      HasBox parts j c' ∧ ls = sides i b' j c' := by
  unfold onlyTwo at h
  split at h
  · rename_i p q hp hq
    split at h
    · rename_i b' c' hb hc
      cases e : Nat.beq i j
      · rw [e] at h
        exact ⟨b', c', Nat.ne_of_beq_eq_false e, ⟨p, hp, List.get?_mem hb⟩, ⟨q, hq, List.get?_mem hc⟩,
          (Option.some.inj h).symm⟩
      · rw [e] at h
        cases h
    · cases h
  · cases h

/-- All parts named by the links of a list are in `ps`. -/
def Named (ps : List Nat) (ls : List Link) : Prop := ∀ l, l ∈ ls → l.back ∈ ps ∧ l.front ∈ ps

theorem keeps_sound [Continuum T] {ps : List Nat} {t w : Place T}
    (near : ∀ l : Link, l.back ∈ ps → l.front ∈ ps → l.Holds w → l.Holds t) {U W : List Link}
    (hU : In U t) (hW : In W w) : ∀ (ls : List Link) (ys : List Why), Named ps ls →
      keeps U W ls ys = true → In ls w
  | [], _, _, _ => fun _ m => nomatch m
  | l :: ls, .slack p :: ys, n, c => by
    simp only [keeps, Bool.and_eq_true] at c
    intro k m
    rcases List.mem_cons.1 m with rfl | m
    · refine Classical.byContradiction fun no => ?_
      have r : (rev k).Holds t := near _ (n k (.head _)).2 (n k (.head _)).1 (rev_of_not no)
      have r : le (shift (t k.front k.axis) (-k.gap)) (t k.back k.axis) := r
      have s : le (shift (t k.back k.axis) (k.gap + 1)) (t k.front k.axis) :=
        chain_sound hU _ _ _ _ _ c.1
      have s := le_trans (shift_mono (-k.gap) s) r
      rw [shift_shift, (by omega : k.gap + 1 + -k.gap = 1)] at s
      exact shift_up _ s
    · exact keeps_sound near hU hW ls ys (fun k m => n k (.tail _ m)) c.2 k m
  | l :: ls, .kept p :: ys, n, c => by
    simp only [keeps, Bool.and_eq_true] at c
    intro k m
    rcases List.mem_cons.1 m with rfl | m
    · exact chain_sound hW _ _ _ _ _ c.1
    · exact keeps_sound near hU hW ls ys (fun k m => n k (.tail _ m)) c.2 k m

theorem named_sides {ps : List Nat} {i j : Nat} (hi : i ∈ ps) (hj : j ∈ ps) (b c : Box) :
    Named ps (sides i b j c) := by
  intro l m
  simp only [sides, List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨hi, hj⟩ | exact ⟨hj, hi⟩

/-- The links that a certificate brings in by itself. -/
def Tree.links : Tree → List Link
  | .split _ _ _ _ kids => kids.links
  | .also _ kids => kids.links
  | .turn l yes no => l :: (yes.links ++ no.links)
  | .lead l _ next => l :: next.links
  | .kid first rest => first.links ++ rest.links
  | _ => []

theorem check_sound [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    {ps : List Nat} {t w : Place T}
    (near : ∀ l : Link, l.back ∈ ps → l.front ∈ ps → l.Holds w → l.Holds t)
    (np : ∀ i b, HasBox parts i b → i ∈ ps) (na : ∀ ls, ls ∈ also → Named ps ls)
    (nr : ∀ ls, ls ∈ rooms → Named ps ls) (ok : Legal (rules parts also) w) :
    ∀ (tree : Tree) (todo : Option (List Link)) (U W X : List Link), Named ps tree.links →
      In U t → In W w → (∀ l, l ∈ X → ¬ l.Holds w) → (∀ ls, todo = some ls → Named ps ls) →
      check parts also rooms tree todo U W X = true →
      (∃ r, r ∈ rooms ∧ In r w) ∨ ∃ ls, todo = some ls ∧ ∀ l, l ∈ ls → ¬ l.Holds w := by
  have push : ∀ {Q : Link → Prop} {l : Link} {ls : List Link}, Q l → (∀ k, k ∈ ls → Q k) →
      ∀ k, k ∈ l :: ls → Q k := fun h i k m => (List.mem_cons.1 m).elim (fun e => e ▸ h) (i k)
  intro tree
  induction tree with
  | cut p x path =>
    intro todo U W X _ hU _ _ _ c
    exact absurd (chain_sound hU _ _ _ _ _ c) (shift_up _)
  | wall k path =>
    intro todo U W X _ _ hW hX _ c
    unfold check at c
    split at c
    · rename_i f e
      exact absurd (chain_sound hW _ _ _ _ _ c) (hX f (List.get?_mem e))
    · cases c
  | enter s whys =>
    intro todo U W X _ hU hW _ _ c
    unfold check at c
    split at c
    · rename_i r e
      have m := List.get?_mem e
      exact .inl ⟨r, m, keeps_sound near hU hW r whys (nr r m) c⟩
    · cases c
  | split i b j d kids ih =>
    intro todo U W X nt hU hW hX _ c
    unfold check at c
    split at c
    · rename_i ls e
      obtain ⟨b', c', ne, hb, hc, rfl⟩ := onlyTwo_sound e
      refine .inl ((ih _ U W X nt hU hW hX (fun ls e => ?_) c).resolve_right ?_)
      · cases e
        exact named_sides (np _ _ hb) (np _ _ hc) b' c'
      · rintro ⟨_, e, no⟩
        cases e
        obtain ⟨l, m, h⟩ := ok _ (.inl ⟨i, j, b', c', ne, hb, hc, rfl⟩)
        exact no l m h
    · cases c
  | also k kids ih =>
    intro todo U W X nt hU hW hX _ c
    unfold check at c
    split at c
    · rename_i ls e
      have m := List.get?_mem e
      refine .inl ((ih _ U W X nt hU hW hX (fun ls' e => ?_) c).resolve_right ?_)
      · cases e
        exact na _ m
      · rintro ⟨_, e, no⟩
        cases e
        obtain ⟨l, m, h⟩ := ok _ (.inr ⟨_, m, rfl⟩)
        exact no l m h
    · cases c
  | turn l yes no ih ih' =>
    intro todo U W X nt hU hW hX _ c
    simp only [check, Bool.and_eq_true] at c
    have n := nt l (.head _)
    have ny : Named ps yes.links := fun k m => nt k (.tail _ (List.mem_append.2 (.inl m)))
    have nn : Named ps no.links := fun k m => nt k (.tail _ (List.mem_append.2 (.inr m)))
    by_cases h : l.Holds w
    · exact .inl ((ih none (l :: U) (l :: W) X ny (push (near l n.1 n.2 h) hU) (push h hW) hX
        (fun _ e => nomatch e) c.1).resolve_right fun ⟨_, e, _⟩ => nomatch e)
    · have r := rev_of_not h
      exact .inl ((ih' none (rev l :: U) (rev l :: W) (l :: X) nn (push (near _ n.2 n.1 r) hU)
        (push r hW) (push (Q := fun l => ¬ l.Holds w) h hX) (fun _ e => nomatch e) c.2).resolve_right
          fun ⟨_, e, _⟩ => nomatch e)
  | lead l path next ih =>
    intro todo U W X nt hU hW hX _ c
    simp only [check, Bool.and_eq_true] at c
    have n := nt l (.head _)
    have h : l.Holds w := chain_sound hW _ _ _ _ _ c.1
    exact .inl ((ih none (l :: U) (l :: W) X (fun k m => nt k (.tail _ m))
      (push (near l n.1 n.2 h) hU) (push h hW) hX (fun _ e => nomatch e) c.2).resolve_right
        fun ⟨_, e, _⟩ => nomatch e)
  | kid first rest ih ih' =>
    intro todo U W X nt hU hW hX n c
    have n1 : Named ps first.links := fun k m => nt k (List.mem_append.2 (.inl m))
    have n2 : Named ps rest.links := fun k m => nt k (List.mem_append.2 (.inr m))
    match todo, n, c with
    | none, _, c => cases c
    | some [], _, c => cases c
    | some (l :: ls), n, c =>
      simp only [check, Bool.and_eq_true] at c
      have n := n _ rfl
      by_cases h : l.Holds w
      · have h' := near l (n l (.head _)).1 (n l (.head _)).2 h
        exact .inl ((ih none (l :: U) (l :: W) X n1 (push h' hU) (push h hW) hX
          (fun _ e => nomatch e) c.1).resolve_right fun ⟨_, e, _⟩ => nomatch e)
      · refine (ih' (some ls) U W X n2 hU hW hX (fun _ e => ?_) c.2).imp id ?_
        · cases e
          exact fun k m => n k (.tail _ m)
        · rintro ⟨_, e, no⟩
          cases e
          exact ⟨_, rfl, push (Q := fun l => ¬ l.Holds w) h no⟩
  | done =>
    intro todo U W X _ _ _ _ _ c
    match todo, c with
    | none, c => cases c
    | some [], _ => exact .inr ⟨_, rfl, fun _ m => nomatch m⟩
    | some (_ :: _), c => cases c

/-- Every room of the list has a certificate. -/
def Closed (parts : List Part) (also rooms : List (List Link)) : Prop :=
  ∀ r, r ∈ rooms → ∃ c, closed parts also rooms r c = true

/-- **No motion leaves the listed rooms.** All parts may move at once, at any speeds, along the
whole line. Here the fixed parts may move too, if `M` allows it. -/
theorem stays [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    (shut : Closed parts also rooms) {M : Nat → Prop} {a b : Place T}
    (glide : Glide (rules parts also) M a b) (start : ∃ r, r ∈ rooms ∧ In r a) :
    ∃ r, r ∈ rooms ∧ In r b := by
  obtain ⟨path, cont, ok, -, s, e, rfl, rfl⟩ := glide
  let names : List Link → List Nat := fun ls => ls.bind fun l => [l.back, l.front]
  have named : ∀ ls : List Link, Named (names ls) ls := fun ls l m =>
    ⟨List.mem_bind.2 ⟨l, m, .head _⟩, List.mem_bind.2 ⟨l, m, .tail _ (.head _)⟩⟩
  have bonds : ∀ (ps : List Nat) t, Around t fun w => ∀ l : Link, l.back ∈ ps → l.front ∈ ps →
      l.Holds (path w) → l.Holds (path t) := fun ps t =>
    (Around.all (fun p => Around.all (fun q => Around.all (fun x =>
      around_bond (cont p x) (cont q x) t) axes) ps) ps).mono
      fun w near l hb hf h => near _ hb _ hf _ (mem_axes _) _ h
  refine never_changes (C := fun t => ∃ r, r ∈ rooms ∧ In r (path t)) (fun t => ?_) start
  by_cases h : ∃ r, r ∈ rooms ∧ In r (path t)
  · have h' := h
    obtain ⟨r, m, hr⟩ := h'
    obtain ⟨c, hc⟩ := shut r m
    simp only [closed, Bool.and_eq_true] at hc
    let ps : List Nat := List.range parts.length ++ (names c.tree.links ++
      (also.bind names ++ rooms.bind names))
    have np : ∀ i b, HasBox parts i b → i ∈ ps := fun i b ⟨p, h, _⟩ =>
      List.mem_append.2 (.inl (List.mem_range.2 (List.get?_eq_some.1 h).1))
    have up : ∀ {k}, k ∈ names c.tree.links ∨ (∃ ls, ls ∈ also ∧ k ∈ names ls) ∨
        (∃ ls, ls ∈ rooms ∧ k ∈ names ls) → k ∈ ps := fun h =>
      List.mem_append.2 (.inr (List.mem_append.2 (h.imp id fun h => List.mem_append.2
        (h.imp List.mem_bind.2 List.mem_bind.2))))
    have nt : Named ps c.tree.links := fun l h =>
      ⟨up (.inl (named _ l h).1), up (.inl (named _ l h).2)⟩
    have na : ∀ ls, ls ∈ also → Named ps ls := fun ls m l h =>
      ⟨up (.inr (.inl ⟨ls, m, (named ls l h).1⟩)), up (.inr (.inl ⟨ls, m, (named ls l h).2⟩))⟩
    have nr : ∀ ls, ls ∈ rooms → Named ps ls := fun ls m l h =>
      ⟨up (.inr (.inr ⟨ls, m, (named ls l h).1⟩)), up (.inr (.inr ⟨ls, m, (named ls l h).2⟩))⟩
    refine (bonds ps t).mono fun w near => ⟨fun _ => h, fun _ => ?_⟩
    exact (check_sound near np na nr (ok w) c.tree none c.known [] [] nt (follows_sound hr _ _ hc.1)
      (fun _ m => nomatch m) (fun _ m => nomatch m) (fun _ e => nomatch e) hc.2).resolve_right
        fun ⟨_, e, _⟩ => nomatch e
  · refine (bonds (rooms.bind names) t).mono fun w near => ⟨fun ⟨r, m, i⟩ => ?_, fun i => absurd i h⟩
    have up : ∀ {k}, k ∈ names r → k ∈ rooms.bind names := fun h => List.mem_bind.2 ⟨r, m, h⟩
    exact ⟨r, m, fun l k => near l (up (named r l k).1) (up (named r l k).2) (i l k)⟩

/-- **What can never happen.** If some links contradict every listed room, then no motion from the
start makes them all true. -/
theorem never [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    (shut : Closed parts also rooms) {goal : List Link}
    (miss : ∀ r, r ∈ rooms → ∃ p x path, chain (goal ++ r) path p p x 1 = true) {M : Nat → Prop}
    {a b : Place T} (glide : Glide (rules parts also) M a b) (start : ∃ r, r ∈ rooms ∧ In r a) :
    ¬ In goal b := by
  intro h
  obtain ⟨r, m, i⟩ := stays shut glide start
  obtain ⟨p, x, path, c⟩ := miss r m
  exact shift_up _ (chain_sound (a := b) (fun l m => (List.mem_append.1 m).elim (h l) (i l)) _ _ _ _ _ c)

/-- **What always holds.** If some links follow from every listed room, then they hold in every
arrangement that a motion from the start can reach. -/
theorem always [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    (shut : Closed parts also rooms) {cage : List Link}
    (hold : ∀ r, r ∈ rooms → ∃ paths, follows r cage paths = true) {M : Nat → Prop}
    {a b : Place T} (glide : Glide (rules parts also) M a b) (start : ∃ r, r ∈ rooms ∧ In r a) :
    In cage b := by
  obtain ⟨r, m, i⟩ := stays shut glide start
  obtain ⟨ps, c⟩ := hold r m
  exact follows_sound i _ _ c

/-! ### Motions between whole arrangements -/

section rides

variable {P A T : Type}

open Classical in
/-- A hand that rests at zero, moves to `n` and rests there. -/
theorem clock [Continuum T] (n : Nat) :
    ∃ θ : T → T, GridMotion.Continuous θ ∧ (∀ t, le zero (θ t)) ∧ (∀ t, le t zero → θ t = zero) ∧
      ∀ t, le (mark n) t → θ t = mark n := by
  have o : le (zero : T) (mark n) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  refine ⟨fun t => if le t zero then zero else if le t (mark n) then t else mark n,
    paste (continuous_const _) (paste continuous_id (continuous_const _) rfl) (if_pos o).symm,
    fun t => ?_, fun t h => if_pos h, fun t h => ?_⟩ <;> dsimp only <;> by_cases a : le t zero
  · rw [if_pos a]
    exact le_self _
  · rw [if_neg a]
    by_cases b : le t (mark n)
    · rw [if_pos b]
      exact le_of_lt a
    · rw [if_neg b]
      exact o
  · rw [if_pos a]
    exact antisymm o (le_trans h a)
  · rw [if_neg a]
    by_cases b : le t (mark n)
    · rw [if_pos b]
      exact antisymm b h
    · rw [if_neg b]

theorem mark_le_mark [Line T] {m n : Int} : le (mark m : T) (mark n) ↔ m ≤ n :=
  ⟨fun h => by
    have := whole_mono h
    rwa [whole_mark, whole_mark] at this, mark_le⟩

theorem lower_le [Continuum T] (u v : T) : le (lower u v) u ∧ le (lower u v) v := by
  unfold lower
  by_cases c : le u v
  · rw [if_pos c]
    exact ⟨le_self _, c⟩
  · rw [if_neg c]
    exact ⟨le_of_lt c, le_self _⟩

/-- All parts rise at the same speed, each until it reaches its place in `h`. -/
theorem rise [Continuum T] {R : Rules P A} {M : P → Prop} {m h : P → A → Int} {N : Nat}
    (up : ∀ p x, m p x ≤ h p x) (near : ∀ p x, h p x ≤ m p x + N) (joint : Joint R m h)
    (still : ∀ p, ¬ M p → m p = h p) : Ride R M (marks m : P → A → T) N (marks h) := by
  obtain ⟨θ, cont, pos, early, late⟩ := clock (T := T) N
  refine ⟨fun t p x => lower (shift (θ t) (m p x)) (mark (h p x)), fun p x => ?_, fun t D hD => ?_,
    fun p np t => ?_, fun t i => ?_, fun t i => ?_⟩
  · have c : GridMotion.Continuous fun w : T => lower w (mark (h p x)) :=
      paste continuous_id (continuous_const _) rfl
    exact c.comp ((continuous_shift _).comp cont)
  · obtain ⟨b, hb, u, v⟩ := joint D hD
    have u : m b.back b.axis + b.gap ≤ m b.front b.axis := u
    have v : h b.back b.axis + b.gap ≤ h b.front b.axis := v
    refine ⟨b, hb, ?_⟩
    show le (shift (lower (shift (θ t) (m b.back b.axis)) (mark (h b.back b.axis))) b.gap)
      (lower (shift (θ t) (m b.front b.axis)) (mark (h b.front b.axis)))
    have l := lower_le (shift (θ t) (m b.back b.axis)) (mark (h b.back b.axis))
    by_cases c : le (shift (θ t) (m b.front b.axis)) (mark (h b.front b.axis))
    · rw [show lower (shift (θ t) (m b.front b.axis)) (mark (h b.front b.axis)) = _ from if_pos c]
      refine le_trans (shift_mono _ l.1) ?_
      rw [shift_shift]
      exact shift_le _ u
    · rw [show lower (shift (θ t) (m b.front b.axis)) (mark (h b.front b.axis)) = _ from if_neg c]
      refine le_trans (shift_mono _ l.2) ?_
      rw [shift_mark]
      exact mark_le v
  · funext x
    have e : h p x = m p x := congrFun (still p np).symm x
    dsimp only
    rw [e]
    by_cases c : le (shift (θ t) (m p x)) (mark (m p x))
    · rw [show lower (shift (θ t) (m p x)) (mark (m p x)) = _ from if_pos c]
      exact antisymm c (shift_mono _ (pos t))
    · exact if_neg c
  · funext p x
    dsimp only
    rw [early t i]
    exact if_pos (mark_le (up p x))
  · funext p x
    dsimp only
    rw [late t i, shift_mark]
    have := near p x
    by_cases c : (N : Int) + m p x ≤ h p x
    · rw [show lower (mark (N + m p x)) (mark (h p x)) = mark (N + m p x) from if_pos (mark_le c)]
      exact congrArg mark (by omega)
    · exact if_neg fun d => c (mark_le_mark.1 d)

/-- Finitely many whole numbers have a common bound. -/
theorem bounded {ps : List P} {as : List A} (f : P → A → Int) :
    ∃ N : Nat, ∀ p, p ∈ ps → ∀ x, x ∈ as → f p x ≤ N := by
  have one : ∀ {I : Type} (g : I → Int) (l : List I), ∃ N : Nat, ∀ i, i ∈ l → g i ≤ N := by
    intro I g l
    induction l with
    | nil => exact ⟨0, fun _ m => nomatch m⟩
    | cons i l ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N + (g i).toNat, fun j m => ?_⟩
      have := Int.self_le_toNat (g i)
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · have := h j m
        omega
  have row : ∀ p, ∃ N : Nat, ∀ x, x ∈ as → f p x ≤ N := fun p => one (f p) as
  obtain ⟨N, h⟩ := one (fun p => ((Classical.choose (row p) : Nat) : Int)) ps
  exact ⟨N, fun p m x n => Int.le_trans (Classical.choose_spec (row p) x n) (h p m)⟩

/-- **A straight move.** If every demand is met by one link that holds in both of two whole
arrangements, then a motion joins them. All parts first sink to the lower of their two places and
then rise. -/
theorem move [Continuum T] {R : Rules P A} {M : P → Prop} {ps : List P} {as : List A}
    (movers : ∀ p, M p → p ∈ ps) (all : ∀ x, x ∈ as) {g h : P → A → Int} (joint : Joint R g h)
    (still : ∀ p, ¬ M p → g p = h p) : ∃ n, Ride R M (marks g : P → A → T) n (marks h) := by
  let m : P → A → Int := fun p x => min (g p x) (h p x)
  have low : ∀ p x, m p x ≤ g p x ∧ m p x ≤ h p x := fun p x => by
    show min (g p x) (h p x) ≤ g p x ∧ min (g p x) (h p x) ≤ h p x
    omega
  have sink : ∀ {b : Bond P A}, b.Holds g → b.Holds h → b.Holds m := fun {b} u v => by
    have u : g b.back b.axis + b.gap ≤ g b.front b.axis := u
    have v : h b.back b.axis + b.gap ≤ h b.front b.axis := v
    show min (g b.back b.axis) (h b.back b.axis) + b.gap ≤ min (g b.front b.axis) (h b.front b.axis)
    omega
  have seat : ∀ p, ¬ M p → m p = g p ∧ m p = h p := fun p np => by
    have e := still p np
    have : m p = g p := funext fun x => by
      show min (g p x) (h p x) = g p x
      rw [← e]
      omega
    exact ⟨this, this.trans e⟩
  have climb : ∀ k : P → A → Int, (∀ p x, m p x ≤ k p x) → (∀ p, ¬ M p → m p = k p) → Joint R m k →
      ∃ n, Ride R M (marks m : P → A → T) n (marks k) := by
    intro k up st jt
    obtain ⟨N, hN⟩ := bounded (ps := ps) (as := as) fun p x => k p x - m p x
    refine ⟨N, rise up (fun p x => ?_) jt st⟩
    by_cases i : M p
    · have := hN p (movers p i) x (all x)
      omega
    · rw [st p i]
      omega
  obtain ⟨n, u⟩ := climb g (fun p x => (low p x).1) (fun p np => (seat p np).1) fun D hD =>
    let ⟨b, hb, u, v⟩ := joint D hD; ⟨b, hb, sink u v, u⟩
  obtain ⟨k, v⟩ := climb h (fun p x => (low p x).2) (fun p np => (seat p np).2) fun D hD =>
    let ⟨b, hb, u, v⟩ := joint D hD; ⟨b, hb, sink u v, v⟩
  exact ⟨_, u.symm.trans v⟩

theorem rest [Continuum T] {R : Rules P A} {M : P → Prop} {a : P → A → T} (ok : Legal R a) :
    Ride R M a 0 a :=
  ⟨fun _ => a, fun _ _ => continuous_const _, fun _ => ok, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

end rides

/-! ### Rooms in which every arrangement is legal -/

/-- A gap along one axis between two parts, with the links it follows from. -/
abbrev Side := Option (Int × List Nat)

/-- What is known about how far part `j` is ahead of part `i` and the other way round. -/
structure Six where
  xf : Side
  xb : Side
  yf : Side
  yb : Side
  zf : Side
  zb : Side

/-- The gap is at least `need`. -/
def wide (need : Int) : Side → Bool
  | some (g, _) => low (Int.sub need g)
  | none => false

/-- The two boxes are apart by one of the six gaps. -/
def clear (b c : Box) (s : Six) : Bool :=
  wide (Int.sub b.x1 c.x0) s.xf || (wide (Int.sub c.x1 b.x0) s.xb ||
    (wide (Int.sub b.y1 c.y0) s.yf || (wide (Int.sub c.y1 b.y0) s.yb ||
      (wide (Int.sub b.z1 c.z0) s.zf || wide (Int.sub c.z1 b.z0) s.zb))))

/-- A test of gaps that is right for the links in `K`. -/
def Good (K : Link → Prop) (good : Nat → Nat → Axis → Side → Bool) : Prop :=
  ∀ i j x (g : Int) (p : List Nat) (n : Int), good i j x (some (g, p)) = true → n ≤ g → K ⟨i, j, x, n⟩

def six (good : Nat → Nat → Axis → Side → Bool) (i j : Nat) (s : Six) : Bool :=
  good i j .X s.xf && (good j i .X s.xb && (good i j .Y s.yf && (good j i .Y s.yb &&
    (good i j .Z s.zf && good j i .Z s.zb))))

theorem clear_sound {K : Link → Prop} {good : Nat → Nat → Axis → Side → Bool} (hg : Good K good)
    {i j : Nat} {s : Six} (h : six good i j s = true) {b c : Box} (u : clear b c s = true) :
    ∃ l, l ∈ sides i b j c ∧ K l := by
  simp only [six, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ {i j x n} {t : Side}, good i j x t = true → wide n t = true → K ⟨i, j, x, n⟩ := by
    intro i j x n t h w
    match t, h, w with
    | some (g, p), h, w =>
      have w := low_iff.1 w
      have w : n - g ≤ 0 := w
      exact hg i j x g p n h (by omega)
    | none, _, w => cases w
  simp only [clear, Bool.or_eq_true] at u
  rcases u with u | u | u | u | u | u
  · exact ⟨_, .head _, key h1 u⟩
  · exact ⟨_, .tail _ (.head _), key h2 u⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), key h3 u⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), key h4 u⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), key h5 u⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), key h6 u⟩

/-- Part `i` is apart from all the parts that come after it. -/
def row (good : Nat → Nat → Axis → Side → Bool) (i : Nat) (p : Part) :
    Nat → List Part → List Six → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | j, q :: qs, s :: ss => six good i j s &&
    (p.boxes.all (fun b => q.boxes.all fun c => clear b c s) && row good i p (Nat.succ j) qs ss)

/-- All parts are apart from each other. -/
def rows (good : Nat → Nat → Axis → Side → Bool) : Nat → List Part → List (List Six) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, p :: ps, ss :: sss => row good i p (Nat.succ i) ps ss && rows good (Nat.succ i) ps sss

theorem row_sound {K : Link → Prop} {good : Nat → Nat → Axis → Side → Bool} (hg : Good K good)
    {i : Nat} {p : Part} : ∀ (qs : List Part) (j : Nat) (ss : List Six),
      row good i p j qs ss = true → ∀ k q, qs.get? k = some q → ∀ b, b ∈ p.boxes → ∀ c, c ∈ q.boxes →
        ∃ l, l ∈ sides i b (j + k) c ∧ K l
  | [], _, _, _, _, _, e => nomatch e
  | q :: qs, j, s :: ss, h, k, q', e => by
    simp only [row, Bool.and_eq_true, List.all_eq_true] at h
    intro b hb c hc
    match k, e with
    | 0, e =>
      cases e
      exact clear_sound hg h.1 (h.2.1 b hb c hc)
    | k + 1, e =>
      have := row_sound hg qs (Nat.succ j) ss h.2.2 k q' e b hb c hc
      rwa [Nat.succ_add_eq_add_succ] at this

theorem rows_sound {K : Link → Prop} {good : Nat → Nat → Axis → Side → Bool} (hg : Good K good) :
    ∀ (ps : List Part) (i : Nat) (sss : List (List Six)), rows good i ps sss = true →
      ∀ m n p q, m < n → ps.get? m = some p → ps.get? n = some q → ∀ b, b ∈ p.boxes →
        ∀ c, c ∈ q.boxes → ∃ l, l ∈ sides (i + m) b (i + n) c ∧ K l
  | [], _, _, _, _, _, _, _, _, e, _ => nomatch e
  | p :: ps, i, ss :: sss, h, m, n, p', q, mn, e, e' => by
    simp only [rows, Bool.and_eq_true] at h
    intro b hb c hc
    match m, n, mn, e, e' with
    | 0, n + 1, _, e, e' =>
      cases e
      have := row_sound hg ps (Nat.succ i) ss h.1 n q e' b hb c hc
      rwa [Nat.succ_add_eq_add_succ] at this
    | m + 1, n + 1, mn, e, e' =>
      have := rows_sound hg ps (Nat.succ i) sss h.2 m n p' q (by omega) e e' b hb c hc
      rwa [Nat.succ_add_eq_add_succ, Nat.succ_add_eq_add_succ] at this

theorem sides_swap {i j : Nat} {b c : Box} {l : Link} (h : l ∈ sides i b j c) :
    l ∈ sides j c i b := by
  simp only [sides, List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
  rcases h with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- Every demand is met by a link in `K`. -/
def Firm (parts : List Part) (also : List (List Link)) (K : Link → Prop) : Prop :=
  ∀ D, rules parts also D → ∃ l, D l ∧ K l

theorem firm_of {parts : List Part} {also : List (List Link)} {K : Link → Prop}
    {good : Nat → Nat → Axis → Side → Bool} (hg : Good K good) {sss : List (List Six)}
    (h : rows good 0 parts sss = true) (k : ∀ ls, ls ∈ also → ∃ l, l ∈ ls ∧ K l) :
    Firm parts also K := by
  rintro D (⟨i, j, b, c, ne, ⟨p, hp, hb⟩, ⟨q, hq, hc⟩, rfl⟩ | ⟨ls, m, rfl⟩)
  · rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨l, m, hl⟩ := rows_sound hg parts 0 sss h i j p q lt hp hq b hb c hc
      rw [Nat.zero_add, Nat.zero_add] at m
      exact ⟨l, m, hl⟩
    · obtain ⟨l, m, hl⟩ := rows_sound hg parts 0 sss h j i q p lt hq hp c hc b hb
      rw [Nat.zero_add, Nat.zero_add] at m
      exact ⟨l, sides_swap m, hl⟩
  · exact k ls m

/-- The gap follows from the walls of the room. -/
def ledGap (walls : List Link) (i j : Nat) (x : Axis) : Side → Bool
  | some (g, p) => chain walls p i j x g
  | none => true

/-- The link follows from the walls of the room, whatever the line is. -/
def Led (walls : List Link) (l : Link) : Prop :=
  ∀ {T : Type} [Line T] (a : Place T), In walls a → l.Holds a

theorem led_good (walls : List Link) : Good (Led walls) (ledGap walls) :=
  fun _ _ _ g p n h ng _ _ a ha => le_trans (shift_le _ ng) (chain_sound (a := a) ha p _ _ _ g h)

/-- For every further demand, one link of it that follows from the walls. -/
def ledAlso (walls : List Link) : List (List Link) → List (Nat × List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | ls :: lss, (k, p) :: ks => (match ls.get? k with
    | some l => chain walls p l.back l.front l.axis l.gap
    | none => false) && ledAlso walls lss ks

theorem ledAlso_sound {walls : List Link} : ∀ (lss : List (List Link)) (ks : List (Nat × List Nat)),
    ledAlso walls lss ks = true → ∀ ls, ls ∈ lss → ∃ l, l ∈ ls ∧ Led walls l
  | [], _, _, _, m => nomatch m
  | ls :: lss, (k, p) :: ks, h, ls', m => by
    simp only [ledAlso, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · have h := h.1
      split at h
      · rename_i l e
        exact ⟨l, List.get?_mem e, fun a ha => chain_sound (a := a) ha _ _ _ _ _ h⟩
      · cases h
    · exact ledAlso_sound lss ks h.2 ls' m

/-- Every arrangement in the room is legal. -/
def legalRoom (parts : List Part) (also : List (List Link)) (walls : List Link)
    (sss : List (List Six)) (ks : List (Nat × List Nat)) : Bool :=
  rows (ledGap walls) 0 parts sss && ledAlso walls also ks

theorem legalRoom_sound {parts : List Part} {also : List (List Link)} {walls : List Link}
    {sss : List (List Six)} {ks : List (Nat × List Nat)}
    (h : legalRoom parts also walls sss ks = true) : Firm parts also (Led walls) := by
  simp only [legalRoom, Bool.and_eq_true] at h
  exact firm_of (led_good walls) h.1 (ledAlso_sound _ _ h.2)

/-! ### Stops -/

structure Spot where
  x : Int
  y : Int
  z : Int

def Spot.on (s : Spot) : Axis → Int
  | .X => s.x
  | .Y => s.y
  | .Z => s.z

/-- A whole arrangement is a list with one shift for every part. -/
abbrev Stop := List Spot

def Stop.at (s : Stop) : Place Int := fun p x =>
  match s.get? p with
  | some q => q.on x
  | none => 0

/-- The link holds at the stop. -/
def meets (s : Stop) (l : Link) : Bool :=
  low (Int.sub (Int.add (s.at l.back l.axis) l.gap) (s.at l.front l.axis))

theorem meets_sound {s : Stop} {l : Link} (h : meets s l = true) : l.Holds s.at := by
  have h : s.at l.back l.axis + l.gap - s.at l.front l.axis ≤ 0 := low_iff.1 h
  show s.at l.back l.axis + l.gap ≤ s.at l.front l.axis
  omega

/-- The stop lies in the room. -/
def within (s : Stop) (walls : List Link) : Bool := walls.all (meets s)

theorem within_sound {s : Stop} {walls : List Link} (h : within s walls = true) : In walls s.at :=
  fun l m => meets_sound (List.all_eq_true.1 h l m)

theorem within_marks [Line T] {s : Stop} {walls : List Link} (h : within s walls = true) :
    In walls (marks s.at : Place T) := fun l m => (within_sound h l m).marks

def sameSpot (a b : Spot) : Bool :=
  low (Int.sub a.x b.x) && (low (Int.sub b.x a.x) && (low (Int.sub a.y b.y) &&
    (low (Int.sub b.y a.y) && (low (Int.sub a.z b.z) && low (Int.sub b.z a.z)))))

/-- Both stops give a shift to every part, and the fixed parts have the same shift. -/
def still : List Part → Stop → Stop → Bool
  | [], [], [] => true
  | p :: ps, a :: s, b :: s' => (bif p.fixed then sameSpot a b else true) && still ps s s'
  | _, _, _ => false

theorem still_sound : ∀ (ps : List Part) (s s' : Stop), still ps s s' = true →
    ∀ i, ¬ Loose ps i → s.at i = s'.at i
  | [], [], [], _, _, _ => rfl
  | p :: ps, a :: s, b :: s', h, i, n => by
    simp only [still, Bool.and_eq_true] at h
    match i, n with
    | 0, n =>
      have f : p.fixed = true := by
        cases e : p.fixed
        · exact absurd ⟨p, rfl, e⟩ n
        · rfl
      have h := h.1
      simp only [f, cond_true, sameSpot, Bool.and_eq_true, low_iff] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have h1 : a.x - b.x ≤ 0 := h1
      have h2 : b.x - a.x ≤ 0 := h2
      have h3 : a.y - b.y ≤ 0 := h3
      have h4 : b.y - a.y ≤ 0 := h4
      have h5 : a.z - b.z ≤ 0 := h5
      have h6 : b.z - a.z ≤ 0 := h6
      funext x
      cases x
      · show a.x = b.x
        omega
      · show a.y = b.y
        omega
      · show a.z = b.z
        omega
    | i + 1, n => exact still_sound ps s s' h.2 i n

theorem loose_range {parts : List Part} (p : Nat) (h : Loose parts p) :
    p ∈ List.range parts.length :=
  let ⟨_, e, _⟩ := h
  List.mem_range.2 (List.get?_eq_some.1 e).1

/-! ### Routes -/

/-- The gap holds at both stops. -/
def bothGap (s s' : Stop) (i j : Nat) (x : Axis) : Side → Bool
  | some (g, _) => meets s ⟨i, j, x, g⟩ && meets s' ⟨i, j, x, g⟩
  | none => true

theorem both_good (s s' : Stop) :
    Good (fun l => l.Holds s.at ∧ l.Holds s'.at) (bothGap s s') := fun i j x g _ n h ng => by
  simp only [bothGap, Bool.and_eq_true] at h
  have u := meets_sound h.1
  have v := meets_sound h.2
  have u : s.at i x + g ≤ s.at j x := u
  have v : s'.at i x + g ≤ s'.at j x := v
  exact ⟨show s.at i x + n ≤ s.at j x by omega, show s'.at i x + n ≤ s'.at j x by omega⟩

/-- One straight move to the next stop: the stop, six gaps that hold before and after for every
two parts, and for every further demand one link that holds before and after. -/
structure Hop where
  stop : Stop
  gaps : List (List Six)
  picks : List Nat

def bothAlso (s s' : Stop) : List (List Link) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | ls :: lss, k :: ks => (match ls.get? k with
    | some l => meets s l && meets s' l
    | none => false) && bothAlso s s' lss ks

theorem bothAlso_sound {s s' : Stop} : ∀ (lss : List (List Link)) (ks : List Nat),
    bothAlso s s' lss ks = true →
      ∀ ls, ls ∈ lss → ∃ l, l ∈ ls ∧ l.Holds s.at ∧ l.Holds s'.at
  | [], _, _, _, m => nomatch m
  | ls :: lss, k :: ks, h, ls', m => by
    simp only [bothAlso, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · have h := h.1
      split at h
      · rename_i l e
        simp only [Bool.and_eq_true] at h
        exact ⟨l, List.get?_mem e, meets_sound h.1, meets_sound h.2⟩
      · cases h
    · exact bothAlso_sound lss ks h.2 ls' m

def hop (parts : List Part) (also : List (List Link)) (s : Stop) (h : Hop) : Bool :=
  still parts s h.stop && (rows (bothGap s h.stop) 0 parts h.gaps && bothAlso s h.stop also h.picks)

/-- The hops lead from the stop `s` to the stop `e`. -/
def route (parts : List Part) (also : List (List Link)) : Stop → List Hop → Bool
  | _, [] => true
  | s, h :: hs => hop parts also s h && route parts also h.stop hs

/-- The stop at the end of a route. -/
def finish : Stop → List Hop → Stop
  | s, [] => s
  | _, h :: hs => finish h.stop hs

theorem hop_ride [Continuum T] {parts : List Part} {also : List (List Link)} {s : Stop} {h : Hop}
    (c : hop parts also s h = true) :
    ∃ n, Ride (rules parts also) (Loose parts) (marks s.at : Place T) n (marks h.stop.at) := by
  simp only [hop, Bool.and_eq_true] at c
  refine move (ps := List.range parts.length) loose_range mem_axes ?_ (still_sound _ _ _ c.1)
  exact firm_of (both_good s h.stop) c.2.1 (bothAlso_sound _ _ c.2.2)

theorem route_ride [Continuum T] {parts : List Part} {also : List (List Link)} :
    ∀ (hs : List Hop) (s : Stop), hs ≠ [] → route parts also s hs = true →
      ∃ n, Ride (rules parts also) (Loose parts) (marks s.at : Place T) n (marks (finish s hs).at)
  | [], _, ne, _ => absurd rfl ne
  | h :: hs, s, _, c => by
    simp only [route, Bool.and_eq_true] at c
    obtain ⟨n, u⟩ := hop_ride (T := T) c.1
    cases hs with
    | nil => exact ⟨n, u⟩
    | cons h' hs =>
      obtain ⟨k, v⟩ := route_ride (T := T) (h' :: hs) h.stop (fun e => nomatch e) c.2
      exact ⟨n + k, u.trans v⟩

/-- **The route is a real motion.** -/
theorem opens [Continuum T] {parts : List Part} {also : List (List Link)} {s : Stop}
    {hs : List Hop} (ne : hs ≠ []) (c : route parts also s hs = true) {goal : List Link}
    (g : within (finish s hs) goal = true) :
    ∃ b : Place T, Glide (rules parts also) (Loose parts) (marks s.at) b ∧ In goal b :=
  let ⟨_, u⟩ := route_ride hs s ne c
  ⟨_, u.glide, within_marks g⟩

/-! ### The whole map -/

/-- Every room after the first shares a stop with an earlier room, and the fixed parts are home
there. `before` holds the earlier rooms. -/
def joined (parts : List Part) (start : Stop) :
    List (List Link) → List (List Link) → List (Nat × Stop) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | before, r :: rs, (k, s) :: ws => (match before.get? k with
    | some r' => within s r' && within s r
    | none => false) && (still parts start s && joined parts start (r :: before) rs ws)

/-- Two arrangements in a room in which all is legal are joined by a motion. -/
theorem room_ride [Continuum T] {parts : List Part} {also : List (List Link)} {r : List Link}
    (firm : Firm parts also (Led r)) {s : Stop} {b : Place T} (hs : In r s.at) (hb : In r b)
    (seat : ∀ p, ¬ Loose parts p → b p = marks s.at p) :
    ∃ n, Ride (rules parts also) (Loose parts) (marks s.at) n b := by
  have home : ∀ p, ¬ Loose parts p → s.at p = wholes b p := fun p np => by
    funext x
    show s.at p x = whole (b p x)
    rw [seat p np]
    exact (whole_mark _).symm
  obtain ⟨n, u⟩ := move (T := T) (R := rules parts also) (M := Loose parts) (g := s.at)
    (h := wholes b) (ps := List.range parts.length) loose_range mem_axes
    (fun D hD => let ⟨l, m, k⟩ := firm D hD; ⟨l, m, k _ hs, (k b hb).whole⟩) home
  have v := settle (M := Loose parts) (R := rules parts also) (a := b)
    (fun D hD => let ⟨l, m, k⟩ := firm D hD; ⟨l, m, k b hb⟩)
    fun p np => (seat p np).trans (congrArg (fun f => fun x => mark (f x)) (home p np))
  exact ⟨_, u.trans v.symm⟩

theorem joined_sound [Continuum T] {parts : List Part} {also : List (List Link)} {start : Stop} :
    ∀ (rs before : List (List Link)) (ws : List (Nat × Stop)),
      (∀ r, r ∈ before ∨ r ∈ rs → Firm parts also (Led r)) →
      (∀ r, r ∈ before → ∀ b : Place T, In r b → (∀ p, ¬ Loose parts p → b p = marks start.at p) →
        ∃ n, Ride (rules parts also) (Loose parts) (marks start.at) n b) →
      joined parts start before rs ws = true →
      ∀ r, r ∈ rs → ∀ b : Place T, In r b → (∀ p, ¬ Loose parts p → b p = marks start.at p) →
        ∃ n, Ride (rules parts also) (Loose parts) (marks start.at) n b
  | [], _, _, _, _, _, _, m, _, _, _ => nomatch m
  | r :: rs, before, (k, s) :: ws, firm, done, c, r', m, b, hb, seat => by
    simp only [joined, Bool.and_eq_true] at c
    obtain ⟨c, st, next⟩ := c
    have home := still_sound _ _ _ st
    have here : ∀ b : Place T, In r b → (∀ p, ¬ Loose parts p → b p = marks start.at p) →
        ∃ n, Ride (rules parts also) (Loose parts) (marks start.at) n b := by
      intro b hb seat
      split at c
      · rename_i r0 e
        simp only [Bool.and_eq_true] at c
        have same : ∀ p, ¬ Loose parts p → (marks start.at : Place T) p = marks s.at p :=
          fun p np => congrArg (fun f => fun x => mark (f x)) (home p np)
        obtain ⟨n, u⟩ := done r0 (List.get?_mem e) (marks s.at) (within_marks c.1)
          fun p np => (same p np).symm
        obtain ⟨n', v⟩ := room_ride (firm r (.inr (.head _))) (within_sound c.2) hb
          fun p np => (seat p np).trans (same p np)
        exact ⟨_, u.trans v⟩
      · cases c
    rcases List.mem_cons.1 m with rfl | m
    · exact here b hb seat
    · refine joined_sound rs (r :: before) ws (fun q h => firm q ?_) (fun q h => ?_) next r' m b hb
        seat
      · rcases h with h | h
        · exact (List.mem_cons.1 h).elim (fun e => .inr (e ▸ .head _)) .inl
        · exact .inr (.tail _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact here
        · exact done q h

/-- **The map is exact.** If every room has a certificate, holds only legal arrangements and is
joined to the room of the start, then a motion leads from the start to an arrangement exactly when
the arrangement lies in one of the rooms and the fixed parts are home. -/
theorem exact_map [Continuum T] {parts : List Part} {also : List (List Link)} {start : Stop}
    {first : List Link} {others : List (List Link)} {ws : List (Nat × Stop)}
    (shut : Closed parts also (first :: others))
    (firm : ∀ r, r ∈ first :: others → ∃ sss ks, legalRoom parts also r sss ks = true)
    (home : within start first = true) (join : joined parts start [first] others ws = true)
    (b : Place T) : Glide (rules parts also) (Loose parts) (marks start.at) b ↔
      (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ first :: others ∧ In r b := by
  have firm : ∀ r, r ∈ first :: others → Firm parts also (Led r) := fun r m =>
    let ⟨_, _, h⟩ := firm r m; legalRoom_sound h
  constructor
  · intro g
    refine ⟨fun p np => ?_, stays shut g ⟨first, .head _, within_marks home⟩⟩
    obtain ⟨path, _, _, st, _, e, _, rfl⟩ := g
    exact st p np e
  · rintro ⟨seat, r, m, hr⟩
    have base : ∀ r, r ∈ [first] → ∀ b : Place T, In r b →
        (∀ p, ¬ Loose parts p → b p = marks start.at p) →
        ∃ n, Ride (rules parts also) (Loose parts) (marks start.at) n b := by
      intro r m b hb seat
      cases List.mem_singleton.1 m
      exact room_ride (firm _ (.head _)) (within_sound home) hb seat
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨_, u⟩ := base _ (.head _) b hr seat
      exact u.glide
    · obtain ⟨_, u⟩ := joined_sound others [first] ws
        (fun q h => firm q (h.elim (fun h => List.mem_singleton.1 h ▸ .head _) (.tail _))) base join r m
          b hr seat
      exact u.glide


/-- The goal can be reached: one stop lies in a room of an exact map and meets the goal. -/
theorem reaches [Continuum T] {parts : List Part} {also rooms : List (List Link)} {start s : Stop}
    (map : ∀ b : Place T, Glide (rules parts also) (Loose parts) (marks start.at) b ↔
      (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b)
    {k : Nat} {r goal : List Link} (e : rooms.get? k = some r)
    (c : (still parts start s && (within s r && within s goal)) = true) :
    ∃ b : Place T, Glide (rules parts also) (Loose parts) (marks start.at) b ∧ In goal b := by
  simp only [Bool.and_eq_true] at c
  exact ⟨marks s.at, (map _).2 ⟨fun p np => congrArg (fun f => fun x => mark (f x))
    (still_sound _ _ _ c.1 p np).symm, r, List.get?_mem e, within_marks c.2.1⟩, within_marks c.2.2⟩

/-- Part `g` is at least `d` units away from every other part along some axis, beyond their places in
the drawing. -/
def Away [Line T] (parts : List Part) (d : Nat) (g : Nat) (b : Place T) : Prop :=
  ∀ j, j < parts.length → j ≠ g → ∃ x, le (shift (b j x) d) (b g x) ∨ le (shift (b g x) d) (b j x)

/-- Along some axis the two parts have different speeds. -/
def parting (v : Stop) (g j : Nat) : Bool :=
  Nat.beq j g || [Axis.X, .Y, .Z].any fun x => !(low (Int.sub (v.at g x) (v.at j x)) &&
    low (Int.sub (v.at j x) (v.at g x)))

/-- From the stop `s` all parts can go on for ever with the speeds `v`. They stay in the room `r`, and the
parts in `goal` part from all others. -/
def leaves (parts : List Part) (start s v : Stop) (r : List Link) (goal : List Nat) : Bool :=
  still parts start s && (still parts (parts.map fun _ => ⟨0, 0, 0⟩) v && (within s r &&
    (r.all (fun l => meets v ⟨l.back, l.front, l.axis, 0⟩) &&
      goal.all fun g => (List.range parts.length).all (parting v g))))

/-- **The goal parts come out.** They can get as far away from all other parts as one likes. -/
theorem escapes [Continuum T] {parts : List Part} {also rooms : List (List Link)} {start s v : Stop}
    (map : ∀ b : Place T, Glide (rules parts also) (Loose parts) (marks start.at) b ↔
      (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b)
    {k : Nat} {r : List Link} (e : rooms.get? k = some r) {goal : List Nat}
    (c : leaves parts start s v r goal = true) (d : Nat) :
    ∃ b : Place T, Glide (rules parts also) (Loose parts) (marks start.at) b ∧
      ∀ g, g ∈ goal → Away parts d g b := by
  simp only [leaves, Bool.and_eq_true, List.all_eq_true] at c
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  obtain ⟨m, hm⟩ := bounded (ps := goal) (as := List.range parts.length) fun g j =>
    ((s.at g .X - s.at j .X).natAbs + (s.at g .Y - s.at j .Y).natAbs +
      (s.at g .Z - s.at j .Z).natAbs : Nat)
  have zero : ∀ p x, Stop.at (parts.map fun _ => ⟨0, 0, 0⟩) p x = 0 := by
    intro p x
    unfold Stop.at
    rw [List.get?_eq_getElem?, List.getElem?_map]
    cases parts[p]? <;> cases x <;> rfl
  have mul : ∀ {a b : Int}, a ≤ b → a * (d + m : Nat) ≤ b * (d + m : Nat) := fun h =>
    Int.mul_le_mul_of_nonneg_right h (by omega)
  let f : Place Int := fun p x => s.at p x + v.at p x * (d + m : Nat)
  refine ⟨marks f, (map _).2 ⟨fun p np => ?_, r, List.get?_mem e, fun l i => ?_⟩, fun g hg j hj ne => ?_⟩
  · funext x
    have h1 := congrFun (still_sound _ _ _ c1 p np) x
    have h2 := congrFun (still_sound _ _ _ c2 p np) x
    rw [zero] at h2
    show mark (s.at p x + v.at p x * (d + m : Nat)) = mark (start.at p x)
    rw [← h2, Int.zero_mul, Int.add_zero, h1]
  · have u : s.at l.back l.axis + l.gap ≤ s.at l.front l.axis := within_sound c3 l i
    have w : v.at l.back l.axis + 0 ≤ v.at l.front l.axis := meets_sound (c4 l i)
    have w := mul (by omega : v.at l.back l.axis ≤ v.at l.front l.axis)
    have h : (⟨l.back, l.front, l.axis, l.gap⟩ : Link).Holds f := by
      show s.at l.back l.axis + v.at l.back l.axis * (d + m : Nat) + l.gap ≤
        s.at l.front l.axis + v.at l.front l.axis * (d + m : Nat)
      omega
    exact h.marks
  · have p := c5 g hg j (List.mem_range.2 hj)
    have near := hm g hg j (List.mem_range.2 hj)
    have near' : ∀ x, s.at g x - s.at j x ≤ m ∧ s.at j x - s.at g x ≤ m := by
      intro x
      cases x <;> constructor <;> omega
    have far : ∃ x, v.at j x + 1 ≤ v.at g x ∨ v.at g x + 1 ≤ v.at j x := by
      simp only [parting, Bool.or_eq_true, Nat.beq_eq, ne, false_or, List.any_eq_true] at p
      obtain ⟨x, _, p⟩ := p
      refine ⟨x, ?_⟩
      refine Classical.byContradiction fun no => ?_
      have a : low (Int.sub (v.at g x) (v.at j x)) = true :=
        low_iff.2 (show v.at g x - v.at j x ≤ 0 by omega)
      have b : low (Int.sub (v.at j x) (v.at g x)) = true :=
        low_iff.2 (show v.at j x - v.at g x ≤ 0 by omega)
      rw [a, b] at p
      cases p
    obtain ⟨x, h | h⟩ := far
    · refine ⟨x, .inl ?_⟩
      have w := mul h
      rw [Int.add_mul, Int.one_mul] at w
      show le (shift (mark (s.at j x + v.at j x * (d + m : Nat))) d)
        (mark (s.at g x + v.at g x * (d + m : Nat)))
      rw [shift_mark]
      have := near' x
      exact mark_le (by omega)
    · refine ⟨x, .inr ?_⟩
      have w := mul h
      rw [Int.add_mul, Int.one_mul] at w
      show le (shift (mark (s.at g x + v.at g x * (d + m : Nat))) d)
        (mark (s.at j x + v.at j x * (d + m : Nat)))
      rw [shift_mark]
      have := near' x
      exact mark_le (by omega)

/-! ### Which rooms touch -/

/-- Two rooms share a stop, or their walls contradict each other. -/
inductive Meet
  | touch (s : Stop)
  | apart (p : Nat) (x : Axis) (path : List Nat)

/-- The numbers in `nb` are the later rooms that touch the room `r`, in rising order. -/
def touchRow (parts : List Part) (start : Stop) (r : List Link) :
    Nat → List (List Link) → List Nat → List Meet → Bool
  | _, [], [], _ => true
  | j, q :: qs, n :: nb, .touch s :: ms => Nat.beq n j && (still parts start s && (within s r &&
      (within s q && touchRow parts start r (Nat.succ j) qs nb ms)))
  | j, q :: qs, nb, .apart p x path :: ms =>
      chain (r ++ q) path p p x 1 && touchRow parts start r (Nat.succ j) qs nb ms
  | _, _, _, _ => false

def touchRows (parts : List Part) (start : Stop) :
    Nat → List (List Link) → List (List Nat) → List (List Meet) → Bool
  | _, [], _, _ => true
  | i, r :: rs, nb :: nbs, ms :: mss =>
    touchRow parts start r (Nat.succ i) rs nb ms && touchRows parts start (Nat.succ i) rs nbs mss
  | _, _, _, _ => false

theorem touchRow_sound [Continuum T] {parts : List Part} {start : Stop} {r : List Link} :
    ∀ (qs : List (List Link)) (j : Nat) (nb : List Nat) (ms : List Meet),
      touchRow parts start r j qs nb ms = true → (∀ n, n ∈ nb → j ≤ n) ∧
        ∀ k q, qs.get? k = some q → ((∃ b : Place T, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧
          In r b ∧ In q b) ↔ j + k ∈ nb)
  | [], _, [], _, _ => ⟨fun _ m => (nomatch m), fun _ _ e => nomatch e⟩
  | q :: qs, j, n :: nb, .touch s :: ms, c => by
    simp only [touchRow, Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨rfl, c1, c2, c3, c⟩ := c
    have ⟨up, ih⟩ := touchRow_sound (T := T) qs (Nat.succ n) nb ms c
    refine ⟨fun m h => (List.mem_cons.1 h).elim (fun e => by omega) fun h => by
      have := up m h; omega, fun k q' e => ?_⟩
    match k, e with
    | 0, e =>
      cases e
      exact ⟨fun _ => .head _, fun _ => ⟨marks s.at, fun p np => congrArg (fun f => fun x => mark (f x))
        (still_sound _ _ _ c1 p np).symm, within_marks c2, within_marks c3⟩⟩
    | k + 1, e =>
      rw [ih k q' e, Nat.succ_add_eq_add_succ, List.mem_cons]
      exact ⟨.inr, fun h => h.resolve_left (by omega)⟩
  | q :: qs, j, nb, .apart p x path :: ms, c => by
    have c : (chain (r ++ q) path p p x 1 && touchRow parts start r (Nat.succ j) qs nb ms) = true := by
      cases nb <;> exact c
    simp only [Bool.and_eq_true] at c
    have ⟨up, ih⟩ := touchRow_sound (T := T) qs (Nat.succ j) nb ms c.2
    refine ⟨fun m h => by have := up m h; omega, fun k q' e => ?_⟩
    match k, e with
    | 0, e =>
      cases e
      refine ⟨fun ⟨b, _, u, v⟩ => absurd (chain_sound (a := b) (fun l m =>
        (List.mem_append.1 m).elim (u l) (v l)) _ _ _ _ _ c.1) (shift_up _), fun h => ?_⟩
      have := up _ h
      omega
    | k + 1, e => rw [ih k q' e, Nat.succ_add_eq_add_succ]
  | [], _, _ :: _, _, c => by simp [touchRow] at c
  | _ :: _, _, [], [], c => by simp [touchRow] at c
  | _ :: _, _, _ :: _, [], c => by simp [touchRow] at c
  | _ :: _, _, [], .touch _ :: _, c => by simp [touchRow] at c

/-- **The graph of the map.** Two rooms share an arrangement exactly when the list says so. In `nbs` stands
for every room the list of the later rooms that touch it. -/
theorem graph [Continuum T] {parts : List Part} {start : Stop} : ∀ (rooms : List (List Link)) (i : Nat)
    (nbs : List (List Nat)) (mss : List (List Meet)), touchRows parts start i rooms nbs mss = true →
      ∀ m n r q nb, m < n → rooms.get? m = some r → rooms.get? n = some q → nbs.get? m = some nb →
        ((∃ b : Place T, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔
          i + n ∈ nb)
  | [], _, _, _, _, _, _, _, _, _, _, e, _, _ => nomatch e
  | r :: rs, i, nb :: nbs, ms :: mss, c, m, n, r', q, nb', mn, e, e', e'' => by
    simp only [touchRows, Bool.and_eq_true] at c
    match m, n, mn, e, e', e'' with
    | 0, n + 1, _, e, e', e'' =>
      cases e
      cases e''
      rw [(touchRow_sound (T := T) rs (Nat.succ i) nb ms c.1).2 n q e', Nat.succ_add_eq_add_succ]
    | m + 1, n + 1, mn, e, e', e'' =>
      rw [graph (T := T) rs (Nat.succ i) nbs mss c.2 m n r' q nb' (by omega) e e' e'',
        Nat.succ_add_eq_add_succ]

/-! ### One check for the whole list -/

def closedAll (parts : List Part) (also rooms : List (List Link)) :
    List (List Link) → List Cert → Bool
  | [], _ => true
  | r :: rs, c :: cs => closed parts also rooms r c && closedAll parts also rooms rs cs
  | _ :: _, [] => false

theorem closedAll_sound {parts : List Part} {also rooms : List (List Link)} :
    ∀ {rs : List (List Link)} {cs : List Cert}, closedAll parts also rooms rs cs = true →
      ∀ r, r ∈ rs → ∃ c, closed parts also rooms r c = true
  | [], _, _, _, m => nomatch m
  | r :: rs, c :: cs, h, r', m => by
    simp only [closedAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨c, h.1⟩
    · exact closedAll_sound h.2 r' m

def legalAll (parts : List Part) (also : List (List Link)) :
    List (List Link) → List (List (List Six) × List (Nat × List Nat)) → Bool
  | [], _ => true
  | r :: rs, c :: cs => legalRoom parts also r c.1 c.2 && legalAll parts also rs cs
  | _ :: _, [] => false

theorem legalAll_sound {parts : List Part} {also : List (List Link)} :
    ∀ {rs : List (List Link)} {cs : List (List (List Six) × List (Nat × List Nat))},
      legalAll parts also rs cs = true → ∀ r, r ∈ rs → ∃ sss ks, legalRoom parts also r sss ks = true
  | [], _, _, _, m => nomatch m
  | r :: rs, c :: cs, h, r', m => by
    simp only [legalAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, _, h.1⟩
    · exact legalAll_sound h.2 r' m

def missAll (goal : List Link) : List (List Link) → List (Nat × Axis × List Nat) → Bool
  | [], _ => true
  | r :: rs, c :: cs => chain (goal ++ r) c.2.2 c.1 c.1 c.2.1 1 && missAll goal rs cs
  | _ :: _, [] => false

theorem missAll_sound {goal : List Link} :
    ∀ {rs : List (List Link)} {cs : List (Nat × Axis × List Nat)}, missAll goal rs cs = true →
      ∀ r, r ∈ rs → ∃ p x path, chain (goal ++ r) path p p x 1 = true
  | [], _, _, _, m => nomatch m
  | r :: rs, c :: cs, h, r', m => by
    simp only [missAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, _, _, h.1⟩
    · exact missAll_sound h.2 r' m

/-- Along every axis the parts `i` and `j` are at most `d` units away from their places in the drawing,
as seen from each other. -/
def Held [Line T] (i j d : Nat) (b : Place T) : Prop :=
  ∀ x, le (shift (b i x) (-(d : Int))) (b j x) ∧ le (shift (b j x) (-(d : Int))) (b i x)

def cage (i j d : Nat) : List Link :=
  [⟨i, j, .X, -(d : Int)⟩, ⟨j, i, .X, -(d : Int)⟩, ⟨i, j, .Y, -(d : Int)⟩, ⟨j, i, .Y, -(d : Int)⟩,
    ⟨i, j, .Z, -(d : Int)⟩, ⟨j, i, .Z, -(d : Int)⟩]

/-- In every room the part `g` is held by one of the parts in `js`, which the certificate names. -/
def heldAll (g : Nat) (js : List Nat) (d : Nat) :
    List (List Link) → List (Nat × List (List Nat)) → Bool
  | [], _ => true
  | r :: rs, (j, ps) :: cs =>
    js.any (Nat.beq j) && (follows r (cage g j d) ps && heldAll g js d rs cs)
  | _ :: _, [] => false

theorem held [Line T] {g d : Nat} {js : List Nat} {b : Place T} : ∀ {rs : List (List Link)}
    {cs : List (Nat × List (List Nat))}, heldAll g js d rs cs = true → (∃ r, r ∈ rs ∧ In r b) →
      ∃ j, j ∈ js ∧ Held g j d b
  | [], _, _, ⟨_, m, _⟩ => nomatch m
  | r :: rs, (j, ps) :: cs, h, ⟨r', m, i⟩ => by
    simp only [heldAll, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨_, mj, rfl⟩, h, next⟩ := h
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨j, mj, ?_⟩
      have c := follows_sound i _ _ h
      intro x
      cases x
      · exact ⟨c _ (.head _), c _ (.tail _ (.head _))⟩
      · exact ⟨c _ (.tail _ (.tail _ (.head _))), c _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
      · exact ⟨c _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
          c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    · exact held next ⟨r', m, i⟩

/-- **The part `g` never comes out.** In every arrangement that a motion can reach, one of the parts in
`js` holds it. So it is at most `d` units away from this part, along every axis. -/
theorem locked [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    (shut : Closed parts also rooms) {g d : Nat} {js : List Nat} {cs : List (Nat × List (List Nat))}
    (hold : heldAll g js d rooms cs = true) {start : Stop} {first : List Link}
    (e : rooms.get? 0 = some first) (home : within start first = true)
    {M : Nat → Prop} {b : Place T} (glide : Glide (rules parts also) M (marks start.at) b) :
    ∃ j, j ∈ js ∧ Held g j d b :=
  held hold (stays shut glide ⟨first, List.get?_mem e, within_marks home⟩)

/-- The same when one part holds it in every room. -/
theorem locked_by [Continuum T] {parts : List Part} {also rooms : List (List Link)}
    (shut : Closed parts also rooms) {g j d : Nat} {cs : List (Nat × List (List Nat))}
    (hold : heldAll g [j] d rooms cs = true) {start : Stop} {first : List Link}
    (e : rooms.get? 0 = some first) (home : within start first = true)
    {M : Nat → Prop} {b : Place T} (glide : Glide (rules parts also) M (marks start.at) b) :
    Held g j d b :=
  let ⟨_, m, h⟩ := locked shut hold e home glide
  List.mem_singleton.1 m ▸ h

/-! ### Use -/

#print axioms legal_iff
#print axioms never
#print axioms always
#print axioms opens
#print axioms exact_map
#print axioms reaches
#print axioms escapes
#print axioms graph
#print axioms locked

end BoxPuzzle
