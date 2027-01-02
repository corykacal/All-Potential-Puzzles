-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBE

namespace MedianBars

open PairGates CornerContacts

universe u v w x

/-! ## Trees: two relays are enough -/

section

/-- A finite rooted tree with `n` vertices besides the root. `par v` is the next vertex toward the
root, and `none` stands for the root. `dep` counts the vertices on the way. -/
structure Tree (n : Nat) where
  par : Fin n → Option (Fin n)
  dep : Fin n → Nat
  first : ∀ v, par v = none → dep v = 0
  next : ∀ v u, par v = some u → dep v = dep u + 1

variable {n : Nat} {T : Tree n}

/-- The edges of the tree. Each vertex besides the root is joined to its parent. -/
def Tree.adj (T : Tree n) (x y : Option (Fin n)) : Prop :=
  (∃ v, y = some v ∧ T.par v = x) ∨ (∃ v, x = some v ∧ T.par v = y)

/-- "Off" is place 0. -/
def off : Side := ⟨false,0⟩

open Classical in
/-- One bar with two places for each edge. Two edges that go up from one vertex are never both on,
and an edge is on only if the edge below it is on. -/
noncomputable def Tree.list (T : Tree n) : List (Corner (Fin n)) :=
  (fins n).bind fun v => (fins n).bind fun w =>
    (if v ≠ w ∧ T.par v = T.par w then [apart v w] else []) ++
    (if T.par v = some w then [⟨v,w,on,off⟩] else [])

noncomputable def Tree.bars (T : Tree n) : Machine (Fin n) := corners (fun _ => 1) T.list

theorem Tree.mem {c : Corner (Fin n)} : c ∈ T.list ↔
    (∃ v w, v ≠ w ∧ T.par v = T.par w ∧ c = apart v w) ∨
    ∃ v w, T.par v = some w ∧ c = ⟨v,w,on,off⟩ := by
  unfold Tree.list
  simp only [List.mem_bind,List.mem_append]
  constructor
  · intro ⟨v,_,w,_,h⟩
    rcases h with h | h
    · by_cases k : v ≠ w ∧ T.par v = T.par w
      · rw [if_pos k,List.mem_singleton] at h
        exact .inl ⟨v,w,k.1,k.2,h⟩
      · rw [if_neg k] at h; cases h
    · by_cases k : T.par v = some w
      · rw [if_pos k,List.mem_singleton] at h
        exact .inr ⟨v,w,k,h⟩
      · rw [if_neg k] at h; cases h
  · intro h
    rcases h with ⟨v,w,ne,e,h⟩ | ⟨v,w,e,h⟩
    · refine ⟨v,fins_all v,w,fins_all w,.inl ?_⟩
      rw [if_pos ⟨ne,e⟩,h]; exact List.mem_singleton.mpr rfl
    · refine ⟨v,fins_all v,w,fins_all w,.inr ?_⟩
      rw [if_pos e,h]; exact List.mem_singleton.mpr rfl

theorem Tree.legal {p : Fin n → Nat} : T.bars.Legal p ↔ (∀ v, p v ≤ 1) ∧
    (∀ v w, v ≠ w → T.par v = T.par w → ¬(1 ≤ p v ∧ 1 ≤ p w)) ∧
    ∀ v w, T.par v = some w → 1 ≤ p v → 1 ≤ p w := by
  unfold Tree.bars
  rw [corners_legal]
  constructor
  · intro ⟨low,h⟩
    refine ⟨low,fun v w off e => h (apart v w) (Tree.mem.mpr (.inl ⟨v,w,off,e,rfl⟩)) off,
      fun v w e hv => ?_⟩
    have ne : v ≠ w := fun k => by
      subst k; have := T.next _ _ e; omega
    have := h ⟨v,w,on,off⟩ (Tree.mem.mpr (.inr ⟨v,w,e,rfl⟩)) ne
    apply Classical.byContradiction
    intro k
    exact this ⟨hv,show p w ≤ 0 by omega⟩
  · intro ⟨low,h,k⟩
    refine ⟨low,fun c m _ hit => ?_⟩
    rcases Tree.mem.mp m with ⟨v,w,ne,e,f⟩ | ⟨v,w,e,f⟩ <;> subst f
    · exact h v w ne e hit
    · have a : 1 ≤ p v := hit.1
      have b : p w ≤ 0 := hit.2
      have := k v w e a
      omega

/-- The vertex `v` lies on the way from `w` to the root, or is `w`. -/
inductive Above (T : Tree n) (v : Fin n) : Fin n → Prop where
  | self : Above T v v
  | down {u w} : T.par w = some u → Above T v u → Above T v w

theorem Above.dep {v w : Fin n} (h : Above T v w) : T.dep v ≤ T.dep w := by
  induction h with
  | self => exact Nat.le_refl _
  | down e _ ih => have := T.next _ _ e; omega

theorem Above.same {v w : Fin n} (h : Above T v w) (e : T.dep v = T.dep w) : v = w := by
  cases h with
  | self => rfl
  | down k a => have := a.dep; have := T.next _ _ k; omega

theorem Above.trans {u v w : Fin n} (a : Above T u v) (b : Above T v w) : Above T u w := by
  induction b with
  | self => exact a
  | down e _ ih => exact .down e ih

theorem Above.up {v u w : Fin n} (h : Above T v w) (e : T.par v = some u) : Above T u w :=
  (Above.down e .self).trans h

/-- On the way to the root there is one vertex at every depth. -/
theorem above_at : ∀ d (w : Fin n), d ≤ T.dep w → ∃ v, Above T v w ∧ T.dep v = d := by
  intro d w
  generalize k : T.dep w = m
  induction m generalizing w with
  | zero => intro h; exact ⟨w,.self,by omega⟩
  | succ m ih =>
    intro h
    by_cases e : d = m+1
    · exact ⟨w,.self,by omega⟩
    · cases f : T.par w with
      | none => have := T.first w f; omega
      | some u =>
        have := T.next _ _ f
        obtain ⟨v,a,b⟩ := ih u (by omega) (by omega)
        exact ⟨v,.down f a,b⟩

/-- Two vertices above a third one are one above the other. -/
theorem above_line {u v w : Fin n} (a : Above T u w) (b : Above T v w) :
    Above T u v ∨ Above T v u := by
  induction a with
  | self => exact .inr b
  | @down t w e a ih =>
    cases b with
    | self => exact .inl (.down e a)
    | down f b => rw [e] at f; cases f; exact ih b

open Classical in
/-- The pose of a vertex. The edges on its way to the root are on. -/
noncomputable def mark (T : Tree n) : Option (Fin n) → Fin n → Nat
  | none, _ => 0
  | some w, v => if Above T v w then 1 else 0

open Classical in
theorem mark_eq (v w : Fin n) : mark T (some w) v = if Above T v w then 1 else 0 := rfl

theorem mark_some {v w : Fin n} : 1 ≤ mark T (some w) v ↔ Above T v w := by
  rw [mark_eq]
  by_cases h : Above T v w
  · rw [if_pos h]; exact ⟨fun _ => h,fun _ => Nat.le_refl _⟩
  · rw [if_neg h]; exact ⟨fun k => by omega,fun k => absurd k h⟩

theorem mark_le (x : Option (Fin n)) (v : Fin n) : mark T x v ≤ 1 := by
  cases x with
  | none => exact Nat.zero_le _
  | some w => rw [mark_eq]; split <;> omega

/-- Poses with places 0 and 1 agree when the same bars are on. -/
theorem same_on {p q : Fin n → Nat} (hp : ∀ v, p v ≤ 1) (hq : ∀ v, q v ≤ 1)
    (h : ∀ v, 1 ≤ p v ↔ 1 ≤ q v) : p = q := funext fun v => by
  have a := hp v
  have b := hq v
  have c := h v
  omega

theorem siblings {u v : Fin n} {w : Fin n} (a : Above T u w) (b : Above T v w)
    (e : T.par u = T.par v) : u = v := by
  have d : T.dep u = T.dep v := by
    cases f : T.par u with
    | none => rw [T.first u f,T.first v (e ▸ f)]
    | some t => rw [T.next u t f,T.next v t (e ▸ f)]
  rcases above_line a b with h | h
  · exact h.same d
  · exact (h.same d.symm).symm

theorem mark_legal (x : Option (Fin n)) : T.bars.Legal (mark T x) := by
  refine Tree.legal.mpr ⟨mark_le x,?_,?_⟩
  · intro v w ne e ⟨a,b⟩
    cases x with
    | none => exact absurd a (by show ¬1 ≤ 0; omega)
    | some t => exact ne (siblings (mark_some.mp a) (mark_some.mp b) e)
  · intro v w e a
    cases x with
    | none => exact absurd a (by show ¬1 ≤ 0; omega)
    | some t => exact mark_some.mpr ((mark_some.mp a).up e)

/-- Every legal pose is the pose of a vertex. -/
theorem legal_mark {p : Fin n → Nat} (h : T.bars.Legal p) : ∃ x, mark T x = p := by
  obtain ⟨low,sib,chain⟩ := Tree.legal.mp h
  by_cases some_on : ∃ v, 1 ≤ p v
  · -- the deepest edge that is on
    have cap : ∀ v, T.dep v ≤ total T.dep (fins n) := fun v => total_one (fins_all v)
    obtain ⟨v₀,h₀⟩ := some_on
    obtain ⟨d,⟨v,hv,e⟩,least⟩ := least_exists
      (P := fun d => ∃ v, 1 ≤ p v ∧ total T.dep (fins n) - T.dep v = d) ⟨_,v₀,h₀,rfl⟩
    have deep : ∀ w, 1 ≤ p w → T.dep w ≤ T.dep v := fun w hw => by
      have := least _ ⟨w,hw,rfl⟩
      have := cap w
      have := cap v
      omega
    have down : ∀ {w}, Above T w v → 1 ≤ p w := by
      have all : ∀ {w t}, Above T w t → 1 ≤ p t → 1 ≤ p w := by
        intro w t a
        induction a with
        | self => exact id
        | down e _ ih => exact fun ht => ih (chain _ _ e ht)
      exact fun {_} h => all h hv
    have one : ∀ d w a, T.dep w = d → T.dep a = d → 1 ≤ p w → 1 ≤ p a → a = w := by
      intro d
      induction d with
      | zero =>
        intro w a hw ha pw pa
        have none_of : ∀ t, T.dep t = 0 → T.par t = none := fun t ht => by
          cases f : T.par t with
          | none => rfl
          | some s => have := T.next _ _ f; omega
        apply Classical.byContradiction
        intro ne
        exact sib a w ne ((none_of a ha).trans (none_of w hw).symm) ⟨pa,pw⟩
      | succ d ih =>
        intro w a hw ha pw pa
        have some_of : ∀ t, T.dep t = d+1 → ∃ s, T.par t = some s := fun t ht => by
          cases f : T.par t with
          | none => have := T.first _ f; omega
          | some s => exact ⟨s,rfl⟩
        obtain ⟨s,es⟩ := some_of w hw
        obtain ⟨t,et⟩ := some_of a ha
        have ds := T.next _ _ es
        have dt := T.next _ _ et
        have st := ih s t (by omega) (by omega) (chain _ _ es pw) (chain _ _ et pa)
        apply Classical.byContradiction
        intro ne
        exact sib a w ne (by rw [et,es,st]) ⟨pa,pw⟩
    refine ⟨some v,same_on (mark_le _) low fun w => ⟨fun k => down (mark_some.mp k),fun k => ?_⟩⟩
    obtain ⟨a,ha,da⟩ := above_at (T.dep w) v (deep w k)
    have := one _ w a rfl da k (down ha)
    exact mark_some.mpr (this ▸ ha)
  · refine ⟨none,same_on (mark_le _) low fun w => ⟨fun k => ?_,fun k => absurd ⟨w,k⟩ some_on⟩⟩
    exact absurd k (by show ¬1 ≤ 0; omega)

theorem mark_inj {x y : Option (Fin n)} (h : mark T x = mark T y) : x = y := by
  have on_of : ∀ w, 1 ≤ mark T (some w) w := fun w => mark_some.mpr .self
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some w =>
      have := on_of w
      rw [← h] at this
      exact absurd this (by show ¬1 ≤ 0; omega)
  | some v =>
    cases y with
    | none =>
      have := on_of v
      rw [h] at this
      exact absurd this (by show ¬1 ≤ 0; omega)
    | some w =>
      have a := on_of v
      have b := on_of w
      rw [h] at a
      rw [← h] at b
      have a := mark_some.mp a
      have b := mark_some.mp b
      have := a.dep
      have := b.dep
      rw [a.same (by omega)]

theorem mark_slide (v : Fin n) : Slide v (mark T (T.par v)) (mark T (some v)) := by
  have a : mark T (some v) v = 1 :=
    Nat.le_antisymm (mark_le _ _) (mark_some.mpr .self)
  have b : mark T (T.par v) v = 0 := by
    cases e : T.par v with
    | none => rfl
    | some u =>
      have := mark_le (T := T) (some u) v
      apply Classical.byContradiction
      intro k
      have := (mark_some.mp (show 1 ≤ mark T (some u) v by omega)).dep
      have := T.next _ _ e
      omega
  refine ⟨.inl (by rw [a,b]),fun w ne => ?_⟩
  have iff : 1 ≤ mark T (some v) w ↔ 1 ≤ mark T (T.par v) w := by
    rw [mark_some]
    cases e : T.par v with
    | none =>
      refine ⟨fun h => ?_,fun h => absurd h (by show ¬1 ≤ 0; omega)⟩
      cases h with
      | self => exact absurd rfl ne
      | down f _ => rw [e] at f; cases f
    | some u =>
      rw [mark_some]
      refine ⟨fun h => ?_,fun h => .down e h⟩
      cases h with
      | self => exact absurd rfl ne
      | down f a => rw [e] at f; cases f; exact a
  have := mark_le (T := T) (some v) w
  have := mark_le (T := T) (T.par v) w
  omega

theorem slide_mark {x y : Option (Fin n)} {i : Fin n} (h : Slide i (mark T x) (mark T y))
    (up : mark T y i = mark T x i + 1) : y = some i ∧ T.par i = x := by
  have hy : y = some i := by
    cases y with
    | none => exact absurd up (by show 0 ≠ _; omega)
    | some w =>
      have a := mark_some.mp (show 1 ≤ mark T (some w) i by omega)
      by_cases e : w = i
      · rw [e]
      · exfalso
        have r := h.rest w e
        have s : 1 ≤ mark T (some w) w := mark_some.mpr .self
        rw [r] at s
        cases x with
        | none => exact absurd s (by show ¬1 ≤ 0; omega)
        | some t =>
          have := mark_some.mpr (a.trans (mark_some.mp s))
          have := mark_le (T := T) (some w) i
          omega
  subst hy
  refine ⟨rfl,mark_inj (T := T) (funext fun w => ?_)⟩
  have k := mark_slide (T := T) i
  by_cases e : w = i
  · subst e
    have := mark_le (T := T) (some w) w
    have := k.one
    have := mark_le (T := T) (T.par w) w
    omega
  · rw [← k.rest w e,h.rest w e]

/-- **The bars of a tree.** Legal poses are the vertices, once each, and steps are the edges. -/
theorem tree_bars (T : Tree n) : (∀ p, T.bars.Legal p ↔ ∃ x, mark T x = p) ∧
    (∀ x y, mark T x = mark T y → x = y) ∧
    ∀ x y, T.adj x y ↔ ∃ i, Slide i (mark T x) (mark T y) := by
  refine ⟨fun p => ⟨legal_mark,fun ⟨x,e⟩ => e ▸ mark_legal x⟩,fun x y => mark_inj,fun x y => ?_⟩
  constructor
  · intro h
    rcases h with ⟨v,e,f⟩ | ⟨v,e,f⟩
    · subst e f; exact ⟨v,mark_slide v⟩
    · subst e f; exact ⟨v,(mark_slide v).back⟩
  · intro ⟨i,h⟩
    rcases h.one with up | up
    · obtain ⟨a,b⟩ := slide_mark h up
      exact .inl ⟨i,a,b⟩
    · obtain ⟨a,b⟩ := slide_mark h.back up
      exact .inr ⟨i,a,b⟩

/-! ### Addresses -/

/-- An upper bound for all depths. -/
def Tree.tall (T : Tree n) : Nat := total T.dep (fins n)

/-- The address of a vertex starts with the address of its parent. -/
def address (T : Tree n) : Nat → Fin n → Nat
  | 0, v => v.val * n ^ (T.tall - T.dep v)
  | k+1, v => v.val * n ^ (T.tall - T.dep v) + match T.par v with
    | none => 0
    | some u => address T k u

/-- The branch above `v` has the addresses from `from' v` to `upto v`. -/
def from' (T : Tree n) (v : Fin n) : Nat := address T (T.dep v) v

def upto (T : Tree n) (v : Fin n) : Nat := from' T v + n ^ (T.tall - T.dep v) - 1

theorem from_root {v : Fin n} (e : T.par v = none) :
    from' T v = v.val * n ^ (T.tall - T.dep v) := by
  unfold from'
  have : ∀ k, k = 0 → address T k v = v.val * n ^ (T.tall - T.dep v) := by
    intro k h; subst h; rfl
  exact this _ (T.first v e)

theorem from_next {v u : Fin n} (e : T.par v = some u) :
    from' T v = v.val * n ^ (T.tall - T.dep v) + from' T u := by
  have : ∀ k m, k = m + 1 → address T k v =
      v.val * n ^ (T.tall - T.dep v) + match T.par v with
        | none => 0
        | some u => address T m u := by
    intro k m h; subst h; rfl
  have := this _ _ (T.next v u e)
  rw [e] at this
  exact this

theorem size_pos (v : Fin n) (k : Nat) : 1 ≤ n ^ k := Nat.pos_pow_of_pos _ (by
  have := v.isLt; omega)

/-- The addresses of a branch lie inside those of the branch below it. -/
theorem inside_step {v u : Fin n} (e : T.par v = some u) :
    from' T u ≤ from' T v ∧ upto T v ≤ upto T u := by
  have a := from_next e
  have d := T.next _ _ e
  have cap : T.dep v ≤ T.tall := total_one (fins_all v)
  have pow : n ^ (T.tall - T.dep u) = n ^ (T.tall - T.dep v) * n := by
    rw [show T.tall - T.dep u = (T.tall - T.dep v) + 1 by omega,Nat.pow_succ]
  have mul : (v.val + 1) * n ^ (T.tall - T.dep v) ≤ n ^ (T.tall - T.dep v) * n := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ v.isLt
  rw [Nat.add_mul] at mul
  have := size_pos v (T.tall - T.dep v)
  unfold upto
  omega

theorem inside_above {v w : Fin n} (h : Above T v w) :
    from' T v ≤ from' T w ∧ upto T w ≤ upto T v := by
  induction h with
  | self => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | down e _ ih => have := inside_step e; omega

theorem apart_siblings {v w : Fin n} (lt : v.val < w.val) (e : T.par v = T.par w) :
    upto T v < from' T w := by
  have d : T.dep v = T.dep w := by
    cases f : T.par v with
    | none => rw [T.first v f,T.first w (e ▸ f)]
    | some t => rw [T.next v t f,T.next w t (e ▸ f)]
  have mul : (v.val + 1) * n ^ (T.tall - T.dep v) ≤ w.val * n ^ (T.tall - T.dep v) :=
    Nat.mul_le_mul_right _ lt
  rw [Nat.add_mul] at mul
  have := size_pos v (T.tall - T.dep v)
  cases f : T.par v with
  | none =>
    have a := from_root f
    have b := from_root (T := T) (v := w) (e ▸ f)
    rw [← d] at b
    unfold upto; omega
  | some u =>
    have a := from_next f
    have b := from_next (T := T) (v := w) (e ▸ f)
    rw [← d] at b
    unfold upto; omega

/-- The highest address that is used. -/
def crown (T : Tree n) : Nat := total (fun v => from' T v + upto T v) (fins n)

/-- While edge `v` is on, each relay stays at an address of the branch above `v`. -/
def lower (T : Tree n) (_ : Bool) (v : Fin n) (g : Side) : Nat := if g.up then from' T v else 0
def higher (T : Tree n) (_ : Bool) (v : Fin n) (g : Side) : Nat := if g.up then upto T v else crown T

/-- The edges alternate between two directions on every way from the root. -/
def parity (T : Tree n) (v : Fin n) : Bool := decide (T.dep v % 2 = 0)

theorem tree_plan (T : Tree n) : Plan T.list (fun _ => 1) (parity T) (fun s : Bool => s)
    (fun _ => crown T) (lower T) (higher T) where
  fits s v g := by
    have : from' T v + upto T v ≤ crown T := total_one (f := fun v => from' T v + upto T v) (fins_all v)
    unfold lower; split <;> omega
  meets := by
    intro s v g w h _ _ nv nw ⟨x,y,lx,ly,st,hg,hh⟩
    have kind : ∀ {v g}, Names T.list v g → g = on ∨ g = off := by
      intro v g ⟨c,m,e⟩
      rcases Tree.mem.mp m with ⟨a,b,_,_,f⟩ | ⟨a,b,_,f⟩ <;> subst f <;>
        rcases e with ⟨_,e⟩ | ⟨_,e⟩ <;> subst e <;> first | exact .inl rfl | exact .inr rfl
    have cv : from' T v + upto T v ≤ crown T :=
      total_one (f := fun v => from' T v + upto T v) (fins_all v)
    rcases kind nv with a | a <;> subst a
    · rcases kind nw with b | b <;> subst b
      · -- both edges are on at the two ends of one step, so one is above the other
        show from' T v ≤ upto T w
        have hg : 1 ≤ x v := hg
        have hh : 1 ≤ y w := hh
        obtain ⟨a,ea⟩ := legal_mark lx
        obtain ⟨b,eb⟩ := legal_mark ly
        subst ea eb
        have line : Above T v w ∨ Above T w v := by
          have both_on : ∀ {z}, 1 ≤ mark T z v → 1 ≤ mark T z w → Above T v w ∨ Above T w v := by
            intro z p q
            cases z with
            | none => exact absurd p (by show ¬1 ≤ 0; omega)
            | some t => exact above_line (mark_some.mp p) (mark_some.mp q)
          rcases st with e | ⟨i,sl⟩
          · exact both_on hg (e ▸ hh)
          · by_cases e : v = i
            · by_cases f : w = i
              · rw [e,f]; exact .inl .self
              · exact both_on hg (by rw [← sl.rest w f]; exact hh)
            · exact both_on (by rw [sl.rest v e]; exact hg) hh
        have pv := size_pos v (T.tall - T.dep v)
        have pw := size_pos w (T.tall - T.dep w)
        rcases line with h | h
        · have := inside_above h
          unfold upto at *; omega
        · have := inside_above h
          unfold upto at *; omega
      · show from' T v ≤ crown T; omega
    · show 0 ≤ _; omega
  settles := by
    intro c m _ same
    have flip : ∀ b : Bool, (!b) ≠ b := by decide
    refine ⟨!(parity T c.i),flip _,?_⟩
    rcases Tree.mem.mp m with ⟨v,w,ne,e,f⟩ | ⟨v,w,e,f⟩ <;> subst f
    · show upto T v < from' T w ∨ upto T w < from' T v
      rcases Nat.lt_or_gt_of_ne (fun k => ne (Fin.ext k)) with h | h
      · exact .inl (apart_siblings h e)
      · exact .inr (apart_siblings h e.symm)
    · exfalso
      have same : decide (T.dep v % 2 = 0) = decide (T.dep w % 2 = 0) := same
      have d := T.next _ _ e
      have := decide_eq_decide.mp same
      omega

/-- **Two relays carry every finite tree.** One bar with two places for each edge, laid in two
directions, and two relay bars with corner contacts only, none between parallel bars. -/
theorem tree_two (T : Tree n) : ∃ (dir : Fin n → Bool) (across : Bool → Bool)
    (M : Machine (Fin n ⊕ Bool)), OnlyCorners M ∧ Crossing M (both dir across) ∧ Carries M T.bars := by
  obtain ⟨all,nd,sub⟩ := no_repeats ((fins n).map Sum.inl ++ [Sum.inr true,Sum.inr false])
  refine ⟨_,_,_,relays_corners,relays_crossing,(tree_plan T).carries nd fun k => sub k ?_⟩
  rw [List.mem_append]
  cases k with
  | inl v => exact .inl (List.mem_map.mpr ⟨v,fins_all v,rfl⟩)
  | inr b => exact .inr (by cases b <;> simp)

end

end MedianBars
