-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import HiddenTeams

namespace HiddenRiders
open PairGates

/-! ## Pieces that are carried by other pieces -/

section
variable {V H : Type}

/-- `Under seat a i`: piece `a` is piece `i` itself or carries it, directly or through others. -/
inductive Under (seat : H → Option (V ⊕ H)) (a : V ⊕ H) : V ⊕ H → Prop where
  | self : Under seat a a
  | up {h g} : seat h = some g → Under seat a g → Under seat a (.inr h)

/-- Switches `V` and hidden pieces `H`. Every piece has the places 0 to `top` on its track. The
track of a switch is fixed. The track of hidden piece `h` lies on the piece `seat h`, or is fixed
if `seat h` is `none`. No piece carries itself. `ok i j p` says that pieces `i` and `j` do not
collide in the pose `p`, and `ok i i p` that piece `i` does not meet the frame. By `seen` this
depends only on the places of the two pieces and of whatever carries them. -/
structure Rig (V H : Type) where
  top : V ⊕ H → Nat
  seat : H → Option (V ⊕ H)
  deep : H → Nat
  under : ∀ h g, seat h = some (.inr g) → deep g < deep h
  ok : V ⊕ H → V ⊕ H → (V ⊕ H → Nat) → Prop
  seen : ∀ i j p q, (∀ a, Under seat a i ∨ Under seat a j → p a = q a) → ok i j p → ok i j q

structure Rig.Legal (R : Rig V H) (p : V ⊕ H → Nat) : Prop where
  low : ∀ i, p i ≤ R.top i
  fit : ∀ i j, R.ok i j p

/-- Silent steps move one piece by one place and keep the reading of all switches. The other steps
turn one switch. -/
def Rig.play (R : Rig V H) (d : View V (V ⊕ H)) : System (V ⊕ H → Nat) V where
  legal := R.Legal
  quiet p q := R.Legal p ∧ R.Legal q ∧ (∃ i, Slide i p q) ∧ d.read p = d.read q
  event p v q := R.Legal p ∧ R.Legal q ∧ Slide (d.bar v) p q ∧
    d.on v (q (d.bar v)) ≠ d.on v (p (d.bar v))

/-- The rig is exact for "at least one switch is on". Every legal pose shows an allowed setting,
the hidden poses behind each allowed setting exist and are joined, and each single change between
allowed settings is possible. -/
def Fits (R : Rig V H) (on : V → Nat → Bool) : Prop :=
  Exact (R.play (switches H on)) (bits Some) (switches H on).read

/-- Nothing rides on a hidden piece. -/
def Flat (R : Rig V H) : Prop := ∀ h g, R.seat h ≠ some (.inr g)

/-- No two hidden pieces ever meet. -/
def Apart (R : Rig V H) : Prop := ∀ g h p, g ≠ h → R.ok (.inr g) (.inr h) p

/-- Switch `v` carries a hidden piece. -/
def Carries (R : Rig V H) (v : V) : Prop := ∃ h, R.seat h = some (.inl v)

theorem under_switch {seat : H → Option (V ⊕ H)} {a : V ⊕ H} {v : V} (h : Under seat a (.inl v)) :
    a = .inl v := by
  cases h; rfl

theorem under_flat {R : Rig V H} (f : Flat R) {a i : V ⊕ H} (h : Under R.seat a i) :
    a = i ∨ ∃ v, Carries R v ∧ a = .inl v := by
  cases h with
  | self => exact Or.inl rfl
  | @up h g e u =>
    cases g with
    | inl v => exact Or.inr ⟨v,⟨h,e⟩,under_switch u⟩
    | inr g => exact (f h g e).elim

variable {R : Rig V H} {on : V → Nat → Bool} {p q r : V ⊕ H → Nat}

theorem quiet_back (h : (R.play (switches H on)).quiet p q) : (R.play (switches H on)).quiet q p :=
  ⟨h.2.1,h.1,h.2.2.1.elim fun i s => ⟨i,s.back⟩,h.2.2.2.symm⟩

theorem slide_flip {v : V} (h : Slide (.inl v) p q) (ne : on v (q (.inl v)) ≠ on v (p (.inl v))) :
    Flip v ((switches H on).read p) ((switches H on).read q) :=
  ⟨ne,fun w nw => congrArg (on w) (h.rest (.inl w) fun e => nw (Sum.inl.inj e))⟩

/-- Exactness from its three conditions. It is enough to turn switches on. -/
theorem fits (sound : ∀ p, R.Legal p → Some ((switches H on).read p))
    (full : ∀ s, Some s → ∃ p, R.Legal p ∧ (switches H on).read p = s)
    (joined : ∀ p q, R.Legal p → R.Legal q → (switches H on).read p = (switches H on).read q →
      Drift (R.play (switches H on)) p q)
    (exits : ∀ s t v, Some s → Some t → Flip v s t → s v = false → ∃ p q, R.Legal p ∧ R.Legal q ∧
      (switches H on).read p = s ∧ (switches H on).read q = t ∧ Slide (.inl v) p q) :
    Fits R on where
  sound := sound _
  still h := h.2.2.2
  seen h := ⟨sound _ h.1,sound _ h.2.1,slide_flip h.2.2.1 h.2.2.2⟩
  full := full _
  joined lp lq e := joined _ _ lp lq e
  exits := by
    intro s v t ⟨as,at',f⟩
    cases k : s v with
    | false =>
      obtain ⟨p,q,lp,lq,hp,hq,m⟩ := exits s t v as at' f k
      refine ⟨p,q,lp,lq,hp,hq,lp,lq,m,?_⟩
      have := f.1
      rw [← hp,← hq] at this
      exact this
    | true =>
      have tv : t v = false := by
        have := f.1
        rw [k] at this
        cases h : t v with
        | false => rfl
        | true => exact absurd h this
      obtain ⟨p,q,lp,lq,hp,hq,m⟩ := exits t s v at' as f.back tv
      refine ⟨q,p,lq,lp,hq,hp,lq,lp,m.back,?_⟩
      have := f.1
      rw [← hp,← hq] at this
      exact this

/-- Every nonempty set of switches can be exactly the set of switches that are on. -/
theorem Fits.shown (h : Fits R on) (T : V → Prop) (ne : ∃ v, T v) :
    ∃ p, R.Legal p ∧ (∀ e, T e → on e (p (.inl e)) = true) ∧ ∀ e, ¬T e → on e (p (.inl e)) = false := by
  letI : DecidablePred T := fun _ => Classical.propDecidable _
  obtain ⟨v,hv⟩ := ne
  obtain ⟨p,lp,hp⟩ := h.full (s := fun e => decide (T e)) ⟨v,decide_eq_true hv⟩
  exact ⟨p,lp,fun e t => (congrFun hp e).trans (decide_eq_true t),
    fun e t => (congrFun hp e).trans (decide_eq_false t)⟩

/-- A switch with two places stands where its reading says. -/
theorem Fits.pinned (h : Fits R on) (two : ∀ v, R.top (.inl v) ≤ 1)
    (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j) {v : V} (lp : R.Legal p) (lq : R.Legal q)
    (e : on v (p (.inl v)) = on v (q (.inl v))) : p (.inl v) = q (.inl v) := by
  have : ∃ r, R.Legal r ∧ on v (r (.inl v)) ≠ on v (p (.inl v)) := by
    cases k : on v (p (.inl v)) with
    | false =>
      obtain ⟨r,lr,yes,_⟩ := h.shown (· = v) ⟨v,rfl⟩
      exact ⟨r,lr,by rw [yes v rfl]; decide⟩
    | true =>
      obtain ⟨l,lv,_⟩ := third v v
      obtain ⟨r,lr,_,no⟩ := h.shown (· = l) ⟨l,rfl⟩
      exact ⟨r,lr,by rw [no v (Ne.symm lv)]; decide⟩
  obtain ⟨r,lr,ne⟩ := this
  have a := lp.low (.inl v)
  have b := lq.low (.inl v)
  have c := lr.low (.inl v)
  have t := two v
  have x : r (.inl v) ≠ p (.inl v) := fun k => ne (by rw [k])
  have y : r (.inl v) ≠ q (.inl v) := fun k => ne (by rw [k,e])
  omega

/-! ## Holding the carrying switches off -/

/-- The switches that carry nothing. -/
abbrev Plain (R : Rig V H) := {v : V // ¬Carries R v}

def into (R : Rig V H) : Plain R ⊕ H → V ⊕ H
  | .inl v => .inl v.1
  | .inr h => .inr h

open Classical in
/-- The pose in which the carrying switches stand at `o`. -/
noncomputable def hold (R : Rig V H) (o : V → Nat) (p : Plain R ⊕ H → Nat) : V ⊕ H → Nat
  | .inl v => if h : Carries R v then o v else p (.inl ⟨v,h⟩)
  | .inr h => p (.inr h)

theorem hold_carry {o : V → Nat} {p : Plain R ⊕ H → Nat} {v : V} (h : Carries R v) :
    hold R o p (.inl v) = o v := dif_pos h

theorem hold_into {o : V → Nat} {p : Plain R ⊕ H → Nat} (i : Plain R ⊕ H) :
    hold R o p (into R i) = p i := by
  cases i with
  | inl v => exact dif_neg v.2
  | inr h => rfl

theorem into_or (i : V ⊕ H) : (∃ v, Carries R v ∧ i = .inl v) ∨ ∃ j, i = into R j := by
  cases i with
  | inl v =>
    by_cases h : Carries R v
    · exact Or.inl ⟨v,h,rfl⟩
    · exact Or.inr ⟨.inl ⟨v,h⟩,rfl⟩
  | inr h => exact Or.inr ⟨.inr h,rfl⟩

theorem into_inj {i j : Plain R ⊕ H} (h : into R i = into R j) : i = j := by
  cases i with
  | inl v => cases j with
    | inl w => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    | inr b => cases h
  | inr a => cases j with
    | inl w => cases h
    | inr b => exact congrArg Sum.inr (Sum.inr.inj h)

theorem hold_self {o : V → Nat} (h : ∀ v, Carries R v → p (.inl v) = o v) :
    hold R o (fun i => p (into R i)) = p := by
  funext i
  rcases into_or (R := R) i with ⟨v,c,e⟩ | ⟨j,e⟩
  · rw [e,hold_carry c,h v c]
  · rw [e,hold_into]

/-- With the carrying switches held at `o` every hidden piece runs on a fixed track. This is the
machine of those pieces and the other switches. -/
def held (R : Rig V H) (o : V → Nat) : Machine (Plain R ⊕ H) where
  top i := R.top (into R i)
  ok i j x y := ∀ p, p i = x → p j = y → ∀ a b,
    (a = into R i ∨ a = into R j ∨ ∃ v, Carries R v ∧ a = .inl v) →
    (b = into R i ∨ b = into R j ∨ ∃ v, Carries R v ∧ b = .inl v) → R.ok a b (hold R o p)

theorem held_legal (flat : Flat R) {o : V → Nat} (lo : ∀ v, Carries R v → o v ≤ R.top (.inl v))
    (other : ∀ i : Plain R ⊕ H, ∃ j, j ≠ i) {p : Plain R ⊕ H → Nat} :
    (held R o).Legal p ↔ R.Legal (hold R o p) := by
  constructor
  · intro g
    refine ⟨fun i => ?_,fun a b => ?_⟩
    · rcases into_or (R := R) i with ⟨v,c,e⟩ | ⟨j,e⟩
      · rw [e,hold_carry c]; exact lo v c
      · rw [e,hold_into]; exact g.low j
    · have : ∃ i j, i ≠ j ∧ (a = into R i ∨ a = into R j ∨ ∃ v, Carries R v ∧ a = .inl v) ∧
          (b = into R i ∨ b = into R j ∨ ∃ v, Carries R v ∧ b = .inl v) := by
        rcases into_or (R := R) a with c | ⟨i,e⟩
        · rcases into_or (R := R) b with c' | ⟨j,e'⟩
          · obtain ⟨i,_⟩ : ∃ _ : Plain R ⊕ H, True := by
              obtain ⟨v,⟨h,_⟩,_⟩ := c
              exact ⟨.inr h,trivial⟩
            obtain ⟨j,ne⟩ := other i
            exact ⟨j,i,ne,Or.inr (Or.inr c),Or.inr (Or.inr c')⟩
          · obtain ⟨i,ne⟩ := other j
            exact ⟨i,j,ne,Or.inr (Or.inr c),Or.inr (Or.inl e')⟩
        · rcases into_or (R := R) b with c' | ⟨j,e'⟩
          · obtain ⟨j,ne⟩ := other i
            exact ⟨j,i,ne,Or.inr (Or.inl e),Or.inr (Or.inr c')⟩
          · by_cases k : i = j
            · obtain ⟨l,ne⟩ := other i
              exact ⟨l,i,ne,Or.inr (Or.inl e),Or.inr (Or.inl (by rw [e',k]))⟩
            · exact ⟨i,j,k,Or.inl e,Or.inr (Or.inl e')⟩
      obtain ⟨i,j,ne,ha,hb⟩ := this
      exact g.fit i j ne p rfl rfl a b ha hb
  · intro g
    refine ⟨fun i => by have := g.low (into R i); rw [hold_into] at this; exact this,?_⟩
    intro i j _ q qi qj a b ha hb
    refine R.seen a b _ _ ?_ (g.fit a b)
    have near : ∀ c a, (a = into R i ∨ a = into R j ∨ ∃ v, Carries R v ∧ a = .inl v) →
        Under R.seat c a → hold R o p c = hold R o q c := by
      intro c a ha u
      have : c = into R i ∨ c = into R j ∨ ∃ v, Carries R v ∧ c = .inl v := by
        rcases under_flat flat u with e | e
        · rw [e]; exact ha
        · exact Or.inr (Or.inr e)
      rcases this with e | e | ⟨v,cv,e⟩
      · rw [e,hold_into,hold_into,qi]
      · rw [e,hold_into,hold_into,qj]
      · rw [e,hold_carry cv,hold_carry cv]
    intro c u
    exact u.elim (near c a ha) (near c b hb)

/-- Holding the carrying switches off leaves an exact machine on fixed tracks. -/
theorem held_exact (flat : Flat R) (h : Fits R on) (two : ∀ v, R.top (.inl v) ≤ 1)
    (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j) (other : ∀ i : Plain R ⊕ H, ∃ j, j ≠ i)
    (some : ∃ v, ¬Carries R v) :
    ∃ o, Realizes (held R o) (switches H fun v : Plain R => on v.1) Some := by
  obtain ⟨w,hw⟩ := some
  obtain ⟨z,lz,_,zo⟩ := h.shown (· = w) ⟨w,rfl⟩
  have zo : ∀ v, Carries R v → on v (z (.inl v)) = false := fun v c => zo v fun e => hw (e ▸ c)
  let o : V → Nat := fun v => z (.inl v)
  refine ⟨o,?_⟩
  have lo : ∀ v, Carries R v → o v ≤ R.top (.inl v) := fun v _ => lz.low _
  have legal : ∀ {p : Plain R ⊕ H → Nat}, (held R o).Legal p ↔ R.Legal (hold R o p) :=
    held_legal flat lo other
  have back : ∀ {p}, R.Legal p → (∀ v, Carries R v → on v (p (.inl v)) = false) →
      hold R o (fun i => p (into R i)) = p := fun lp off =>
    hold_self fun v c => h.pinned two third lp lz ((off v c).trans (zo v c).symm)
  have read : ∀ (p : Plain R ⊕ H → Nat) (v : Plain R),
      on v.1 (hold R o p (.inl v.1)) = on v.1 (p (.inl v)) := fun p v =>
    congrArg (on v.1) (hold_into (R := R) (o := o) (p := p) (.inl v))
  -- the setting of all switches that belongs to a setting of the plain ones
  letI : DecidablePred (Carries R) := fun _ => Classical.propDecidable _
  let wide : (Plain R → Bool) → V → Bool := fun s v => if c : Carries R v then false else s ⟨v,c⟩
  have wide_some : ∀ {s}, Some s → Some (wide s) := fun ⟨v,hv⟩ => ⟨v.1,(dif_neg v.2).trans hv⟩
  have wide_at : ∀ s (v : Plain R), wide s v.1 = s v := fun s v => dif_neg v.2
  have wide_off : ∀ s v, Carries R v → wide s v = false := fun s v c => dif_pos c
  have wide_flip : ∀ {v : Plain R} {s t}, Flip v s t → Flip v.1 (wide s) (wide t) := by
    intro v s t f
    refine ⟨by rw [wide_at,wide_at]; exact f.1,fun u ne => ?_⟩
    by_cases c : Carries R u
    · rw [wide_off _ u c,wide_off _ u c]
    · rw [wide_at s ⟨u,c⟩,wide_at t ⟨u,c⟩]
      exact f.2 _ fun e => ne (congrArg Subtype.val e)
  have down : ∀ {p s}, R.Legal p → (switches H on).read p = wide s →
      (held R o).Legal (fun i => p (into R i)) ∧
        (switches H fun v : Plain R => on v.1).read (fun i => p (into R i)) = s := by
    intro p s lp e
    have off : ∀ v, Carries R v → on v (p (.inl v)) = false := fun v c =>
      (congrFun e v).trans (wide_off s v c)
    refine ⟨legal.mpr (by rw [back lp off]; exact lp),?_⟩
    funext v
    exact (congrFun e v.1).trans (wide_at s v)
  refine realizes ?_ ?_ ?_ ?_
  · intro p lp
    obtain ⟨v,hv⟩ := h.sound (legal.mp lp)
    have hv : on v (hold R o p (.inl v)) = true := hv
    by_cases c : Carries R v
    · rw [hold_carry c] at hv
      exact Bool.noConfusion ((zo v c).symm.trans hv)
    · exact ⟨⟨v,c⟩,(read p ⟨v,c⟩).symm.trans hv⟩
  · intro s hs
    obtain ⟨p,lp,e⟩ := h.full (wide_some hs)
    exact ⟨_,down lp e⟩
  · intro p q lp lq e
    have same : (switches H on).read (hold R o p) = (switches H on).read (hold R o q) := by
      funext v
      show on v (hold R o p (.inl v)) = on v (hold R o q (.inl v))
      by_cases c : Carries R v
      · rw [hold_carry c,hold_carry c]
      · exact (read p ⟨v,c⟩).trans ((congrFun e ⟨v,c⟩).trans (read q ⟨v,c⟩).symm)
    have d := h.joined (legal.mp lp) (legal.mp lq) same
    have go : ∀ {a b}, Drift (R.play (switches H on)) a b →
        (∀ v, Carries R v → on v (a (.inl v)) = false) →
        Drift ((held R o).play (switches H fun v : Plain R => on v.1))
          (fun i => a (into R i)) (fun i => b (into R i)) := by
      intro a b d
      induction d with
      | stop => intro _; exact .stop _
      | @step a b c m _ ih =>
        intro off
        obtain ⟨la,lb,⟨i,sl⟩,e⟩ := m
        have off' : ∀ v, Carries R v → on v (b (.inl v)) = false := fun v c =>
          (congrFun e v).symm.trans (off v c)
        refine .step ⟨legal.mpr (by rw [back la off]; exact la),
          legal.mpr (by rw [back lb off']; exact lb),?_,?_⟩ (ih off')
        · rcases into_or (R := R) i with ⟨v,c,k⟩ | ⟨j,k⟩
          · exfalso
            have : a (.inl v) = b (.inl v) :=
              h.pinned two third la lb ((off v c).trans (off' v c).symm)
            have := sl.one
            rw [k] at this
            omega
          · refine ⟨j,⟨by have := sl.one; rw [k] at this; exact this,?_⟩⟩
            intro l ne
            exact sl.rest _ fun x => ne (into_inj (x.trans k))
        · funext v
          exact congrFun e v.1
    have := go d fun v c => by rw [hold_carry c]; exact zo v c
    have hp : (fun i => hold R o p (into R i)) = p := funext fun i => hold_into i
    have hq : (fun i => hold R o q (into R i)) = q := funext fun i => hold_into i
    rw [hp,hq] at this
    exact this
  · intro s t v hs ht f
    obtain ⟨p,q,lp,lq,ep,eq,_,_,sl,_⟩ := h.exits (l := v.1) ⟨wide_some hs,wide_some ht,wide_flip f⟩
    obtain ⟨a,b⟩ := down lp ep
    obtain ⟨c,d⟩ := down lq eq
    exact ⟨_,_,a,c,b,d,⟨sl.one,fun j ne => sl.rest _ fun x => ne (into_inj (i := j) (j := .inl v) x)⟩⟩

end
end HiddenRiders
