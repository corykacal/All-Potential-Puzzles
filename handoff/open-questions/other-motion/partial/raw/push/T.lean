-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace LimitedPush
open Motion

variable {P W H : Type}

/-! ### Landscapes -/

/-- Heights are compared and nothing else. Whole numbers will do, and so do real numbers. -/
class Heights (H : Type) extends LE H where
  trans : ∀ {a b c : H}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : H, a ≤ b ∨ b ≤ a

instance : Heights Int where
  toLE := inferInstance
  trans := Int.le_trans
  total := Int.le_total

/-- **A springy landscape.** The places are all arrangements of the mechanism, of any kind and
number. The height is the energy that is stored in the springs there. The part rests in the wells
and nowhere else. Every way out of a well leads up, and every other place has a way down. -/
structure Springs (H W : Type) [Heights H] where
  Place : Type
  near : Place → Place → Prop
  symm : ∀ {x y}, near x y → near y x
  height : Place → H
  well : W → Place
  apart : ∀ {v w}, well v = well w → v = w
  low : ∀ w x, near (well w) x → ¬ height x ≤ height (well w)
  slides : ∀ x, (∀ w, x ≠ well w) → ∃ y, near x y ∧ ¬ height x ≤ height y

/-- A walk from `x` to `z`. All places between the two ends are `free` and at most `top` high. -/
inductive Thread {Place : Type} (near : Place → Place → Prop) (height : Place → H) [Heights H]
    (free : Place → Prop) (top : H) (x : Place) : Place → Prop
  | one {z} : near x z → Thread near height free top x z
  | more {y z} : Thread near height free top x y → free y → height y ≤ top → near y z →
      Thread near height free top x z

section thread

variable [Heights H] {Place : Type} {near : Place → Place → Prop} {height : Place → H}
  {free free' : Place → Prop} {top top' : H} {x y z : Place}

theorem Thread.after (h : near x y) (f : free y) (l : height y ≤ top)
    (t : Thread near height free top y z) : Thread near height free top x z := by
  induction t with
  | one n => exact .more (.one h) f l n
  | more _ f' l' n ih => exact .more ih f' l' n

theorem Thread.back (symm : ∀ {x y}, near x y → near y x)
    (t : Thread near height free top x y) : Thread near height free top y x := by
  induction t with
  | one n => exact .one (symm n)
  | more _ f l n ih => exact .after (symm n) f l ih

theorem Thread.join (t : Thread near height free top x y) (f : free y) (l : height y ≤ top)
    (u : Thread near height free top y z) : Thread near height free top x z := by
  induction u with
  | one n => exact .more t f l n
  | more _ f' l' n ih => exact .more ih f' l' n

theorem Thread.mono (t : Thread near height free top x y) (f : ∀ z, free z → free' z)
    (l : top ≤ top') : Thread near height free' top' x y := by
  induction t with
  | one n => exact .one n
  | more _ f' l' n ih => exact .more ih (f _ f') (Heights.trans l' l) n

end thread

namespace Springs

variable [Heights H]

/-- The places between the wells. -/
def Open (S : Springs H W) (x : S.Place) : Prop := ∀ w, x ≠ S.well w

/-- There is a way from one well to another one that is nowhere higher than `top`. It may lead
through other wells. -/
def Carry (S : Springs H W) (top : H) (v w : W) : Prop :=
  S.height (S.well v) ≤ top ∧ S.height (S.well w) ≤ top ∧
    Thread S.near S.height (fun _ => True) top (S.well v) (S.well w)

/-- The same for ways that meet no other well. -/
def Snap (S : Springs H W) (top : H) (v w : W) : Prop :=
  S.height (S.well v) ≤ top ∧ S.height (S.well w) ≤ top ∧
    Thread S.near S.height S.Open top (S.well v) (S.well w)

variable {S : Springs H W} {top top' : H} {u v w : W}

theorem Carry.back (h : S.Carry top v w) : S.Carry top w v := ⟨h.2.1, h.1, h.2.2.back S.symm⟩
theorem Snap.back (h : S.Snap top v w) : S.Snap top w v := ⟨h.2.1, h.1, h.2.2.back S.symm⟩

theorem Carry.mono (h : S.Carry top v w) (l : top ≤ top') : S.Carry top' v w :=
  ⟨Heights.trans h.1 l, Heights.trans h.2.1 l, h.2.2.mono (fun _ h => h) l⟩
theorem Snap.mono (h : S.Snap top v w) (l : top ≤ top') : S.Snap top' v w :=
  ⟨Heights.trans h.1 l, Heights.trans h.2.1 l, h.2.2.mono (fun _ h => h) l⟩

theorem Carry.join (h : S.Carry top u v) (k : S.Carry top v w) : S.Carry top u w :=
  ⟨h.1, k.2.1, h.2.2.join trivial h.2.1 k.2.2⟩

theorem Snap.carry (h : S.Snap top v w) : S.Carry top v w :=
  ⟨h.1, h.2.1, h.2.2.mono (fun _ _ => trivial) ((Heights.total top top).elim id id)⟩

end Springs

/-! ### Two kinds of puzzles -/

/-- `q` is `p` itself or one move away. -/
def Within (Z : Puzzle P) (p q : P) : Prop := q = p ∨ Z.move p q

/-- **Nested.** Take for every position the position itself and everything that is one move away.
Any two of these sets are disjoint, or one of them contains the other one. -/
def Nested (Z : Puzzle P) : Prop :=
  ∀ p q r, Within Z p r → Within Z q r →
    (∀ s, Within Z p s → Within Z q s) ∨ (∀ s, Within Z q s → Within Z p s)

/-- A move that has no move back. -/
def OneWay (Z : Puzzle P) (p q : P) : Prop := Z.move p q ∧ ¬ Z.move q p

/-- One step after the other, at least one. -/
inductive Trail (r : P → P → Prop) (p : P) : P → Prop
  | one {q} : r p q → Trail r p q
  | more {q s} : Trail r p q → r q s → Trail r p s

theorem Trail.join {r : P → P → Prop} {p q s : P} (t : Trail r p q) (u : Trail r q s) :
    Trail r p s := by
  induction u with
  | one h => exact .more t h
  | more _ h ih => exact .more ih h

theorem Trail.imp {r r' : P → P → Prop} (f : ∀ p q, r p q → r' p q) {p q : P}
    (t : Trail r p q) : Trail r' p q := by
  induction t with
  | one h => exact .one (f _ _ h)
  | more _ h ih => exact .more ih (f _ _ h)

/-- **Calm.** One-way moves alone never lead around a circle. -/
def Calm (Z : Puzzle P) : Prop := ∀ p, ¬ Trail (OneWay Z) p p

/-! ### What a limited hand can't do -/

section limits

variable [Heights H]

/-- Where the hand gets to from one well contains what it gets to from a well in there that is
not stronger. -/
theorem within_le {S : Springs H P} {top : P → H} {Z : Puzzle P}
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (top p) p q)) {p q r : P}
    (hp : Within Z p r) (hq : Within Z q r) (l : top p ≤ top q) :
    ∀ s, Within Z p s → Within Z q s := by
  have go : ∀ {p q}, Within Z p q → p ≠ q → S.Carry (top p) p q := fun h ne =>
    (same _ _ ne).1 (h.resolve_left fun e => ne e.symm)
  intro s hs
  by_cases e : q = s
  · exact Or.inl e.symm
  refine Or.inr ((same q s e).2 ?_)
  have first : q ≠ p → S.Carry (top q) q p := by
    intro ne
    by_cases a : q = r
    · subst a
      exact ((go hp fun e => ne e.symm).mono l).back
    · by_cases b : p = r
      · subst b; exact go hq a
      · exact (go hq a).join ((go hp b).mono l).back
  by_cases a : q = p
  · subst a; exact go hs e |>.mono l
  · by_cases b : p = s
    · subst b; exact first a
    · exact (first a).join ((go hs b).mono l)

/-- **A hand that carries the part plays nested puzzles only.** The landscape may have any number
of dimensions. The hand may even be stronger in some wells than in others. -/
theorem carried_nested (S : Springs H P) (top : P → H) (Z : Puzzle P)
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (top p) p q)) : Nested Z := fun p q _ hp hq =>
  (Heights.total (top p) (top q)).imp (within_le same hp hq) (within_le same hq hp)

/-- After a one-way snap the hand reaches less high than before. -/
theorem oneway_drop {S : Springs H W} {top : W → H} {v w : W} (there : S.Snap (top v) v w)
    (stuck : ¬ S.Snap (top w) w v) : ¬ top v ≤ top w := fun l => stuck (there.mono l).back

theorem trail_drop {r : P → P → Prop} {top : P → H} (drop : ∀ p q, r p q → ¬ top p ≤ top q)
    {p q : P} (t : Trail r p q) : ¬ top p ≤ top q := by
  induction t with
  | one h => exact drop _ _ h
  | @more q s _ h ih =>
    intro l
    exact ih (Heights.trans l ((Heights.total (top q) (top s)).resolve_left (drop _ _ h)))

/-- **A hand that snaps the part from well to well can't be driven around by one-way moves.** -/
theorem snapped_calm (S : Springs H P) (top : P → H) (Z : Puzzle P)
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Snap (top p) p q)) : Calm Z := by
  intro p t
  refine trail_drop (top := top) ?_ t ((Heights.total _ _).elim id id)
  intro p q ⟨a, b⟩
  have ne : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
  exact oneway_drop ((same p q ne).1 a) fun c => b ((same q p ne.symm).2 c)

end limits
end LimitedPush
#print axioms LimitedPush.snapped_calm
example : 1 = 2 := rfl
