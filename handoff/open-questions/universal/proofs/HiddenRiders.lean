-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import HiddenThirds

/-!
Hidden pieces that ride on switches and never meet each other serve at most three switches.

`Rig` is a general model of pieces that carry pieces: each piece slides on the frame or on another
piece, and whether two pieces collide depends on their places and on the places of whatever carries
them. Results:

* `never_meet`: if nothing rides on a hidden piece and no two hidden pieces ever meet, a machine
  that is exact for "at least one of k switches is on" has k at most 3, whatever the number of
  hidden pieces.
* `flat_bound`: if nothing rides on a hidden piece, then k at least 4 forces 2k at most 5m for m
  hidden pieces. This is `two_fifths` of RidingPieces.lean in a second model with its own proof.
* `middle_exact`: the rider for three switches is such a machine, so `never_meet` is sharp.

See research/bars/riding_pieces.md and research/bars/riding_pieces_review.md.
-/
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
theorem only_zero (c : Fin 1) : c = 0 := Fin.ext (by omega)

/-! ## Bounds when nothing rides on a hidden piece -/

theorem third_of_list {V : Type} (l : List V) (nd : l.Nodup) (len : 3 ≤ l.length) :
    ∀ i j : V, ∃ k, k ≠ i ∧ k ≠ j := by
  intro i j
  apply Classical.byContradiction
  intro n
  have := length_le_of_nodup l [i,j] nd fun x _ => by
    by_cases a : x = i
    · rw [a]; exact List.mem_cons_self _ _
    · by_cases b : x = j
      · rw [b]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      · exact (n ⟨x,a,b⟩).elim
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem filter_split {T : Type} (f : T → Bool) : ∀ l : List T,
    (l.filter f).length + (l.filter fun x => !f x).length = l.length
  | [] => rfl
  | x :: l => by
    have := filter_split f l
    cases h : f x with
    | true => simp [List.filter_cons,h]; omega
    | false => simp [List.filter_cons,h]; omega

section
variable {k m : Nat} {R : Rig (Fin k) (Fin m)} {on : Fin k → Nat → Bool}

/-- At most m switches carry a piece, so at least k - m switches carry nothing. -/
theorem plain_list (R : Rig (Fin k) (Fin m)) :
    ∃ l : List (Plain R), l.Nodup ∧ k ≤ l.length + m := by
  letI : DecidablePred (Carries R) := fun _ => Classical.propDecidable _
  let yes := (every k).filter fun v => decide (Carries R v)
  let no := (every k).filter fun v => !decide (Carries R v)
  have sum : yes.length + no.length = k := (filter_split _ _).trans (every_length k)
  have few : yes.length ≤ m := by
    let seat : Fin m → Option (Fin k) := fun h => match R.seat h with
      | some (.inl v) => some v
      | _ => none
    have a := length_le_of_nodup yes ((every m).filterMap seat) (List.Pairwise.filter _ (every_once k))
      fun v hv => by
        have := (List.mem_filter.mp hv).2
        obtain ⟨h,e⟩ := of_decide_eq_true this
        refine List.mem_filterMap.mpr ⟨h,mem_every h,?_⟩
        show (match R.seat h with | some (.inl v) => some v | _ => none) = some v
        rw [e]
    have b := List.length_filterMap_le seat (every m)
    rw [every_length] at b
    omega
  have each : ∀ v, v ∈ no → ¬Carries R v := by
    intro v hv c
    have := (List.mem_filter.mp hv).2
    rw [decide_eq_true c] at this
    cases this
  refine ⟨no.pmap Subtype.mk each,?_,by rw [List.length_pmap]; omega⟩
  exact List.Pairwise.pmap (List.Pairwise.filter _ (every_once k)) _
    fun _ _ _ _ ne e => ne (congrArg Subtype.val e)

/-- **The count for riders on switches.** If nothing rides on a hidden piece and at least three
switches are left after the carrying ones, then twice the number of switches is at most five times
the number of hidden pieces. Hidden pieces on fixed tracks are counted too. -/
theorem flat_bound (flat : Flat R) (two : ∀ v, R.top (.inl v) ≤ 1) (h : Fits R on) :
    (3 ≤ k → 1 ≤ m) ∧ (4 ≤ k → 2*k ≤ 5*m) := by
  obtain ⟨l,nd,len⟩ := plain_list R
  have main : 3 ≤ k → 3 ≤ l.length → 2*l.length ≤ 3*m := by
    intro hk hl
    have third := third_of_list (every k) (every_once k) (by rw [every_length]; exact hk)
    have third' := third_of_list l nd hl
    have other : ∀ i : Plain R ⊕ Fin m, ∃ j, j ≠ i := by
      intro i
      cases i with
      | inl v => obtain ⟨w,a,_⟩ := third' v v; exact ⟨.inl w,fun e => a (Sum.inl.inj e)⟩
      | inr b =>
        have : ∃ v : Plain R, True := by
          cases l with
          | nil => simp at hl
          | cons v _ => exact ⟨v,trivial⟩
        obtain ⟨v,_⟩ := this
        exact ⟨.inl v,fun e => by cases e⟩
    have some : ∃ v, ¬Carries R v := by
      cases l with
      | nil => simp at hl
      | cons v _ => exact ⟨v.1,v.2⟩
    obtain ⟨o,e⟩ := held_exact flat h two third other some
    have := (exact_frame (M := held R o) (on := fun v : Plain R => on v.1) (fun v => two v.1) third' e).count
      third' l nd (every m) mem_every
    rw [every_length] at this
    exact this
  constructor <;> intro hk <;> by_cases hl : 3 ≤ l.length
  · have := main (by omega) hl; omega
  · omega
  · have := main (by omega) hl; omega
  · omega

end

/-! ## Hidden pieces that never meet -/

section
variable {V H : Type} {R : Rig V H} {on : V → Nat → Bool}

/-- The pieces of the rig that keeps only the hidden piece `h`. -/
def pick (h : H) : V ⊕ Fin 1 → V ⊕ H
  | .inl v => .inl v
  | .inr _ => .inr h

open Classical in
/-- The pose `P` with the switches and the piece `h` moved to `p`. -/
noncomputable def spread (h : H) (P : V ⊕ H → Nat) (p : V ⊕ Fin 1 → Nat) : V ⊕ H → Nat
  | .inl v => p (.inl v)
  | .inr b => if b = h then p (.inr 0) else P (.inr b)

theorem spread_pick {h : H} {P : V ⊕ H → Nat} {p : V ⊕ Fin 1 → Nat} (i : V ⊕ Fin 1) :
    spread h P p (pick h i) = p i := by
  cases i with
  | inl v => rfl
  | inr b => cases only_zero b; exact if_pos rfl

def sole (R : Rig V H) (h : H) : Option (V ⊕ Fin 1) :=
  match R.seat h with
  | some (.inl v) => some (.inl v)
  | _ => none

theorem sole_some {h : H} {g : V ⊕ Fin 1} (e : sole R h = some g) :
    ∃ v, g = .inl v ∧ R.seat h = some (.inl v) := by
  unfold sole at e
  cases k : R.seat h with
  | none => rw [k] at e; cases e
  | some x => cases x with
    | inl v => rw [k] at e; exact ⟨v,(Option.some.inj e).symm,rfl⟩
    | inr b => rw [k] at e; cases e

theorem under_pick (flat : Flat R) {h : H} {a : V ⊕ H} {i : V ⊕ Fin 1}
    (u : Under R.seat a (pick h i)) : ∃ b, a = pick h b ∧ Under (fun _ => sole R h) b i := by
  cases i with
  | inl v => exact ⟨.inl v,under_switch u,.self⟩
  | inr b =>
    cases u with
    | self => exact ⟨.inr b,rfl,.self⟩
    | @up _ g e u =>
      cases g with
      | inl v =>
        refine ⟨.inl v,under_switch u,.up (g := .inl v) ?_ .self⟩
        show sole R h = _
        unfold sole; rw [e]
      | inr g => exact (flat h g e).elim

/-- The rig that keeps only the hidden piece `h`. -/
noncomputable def alone (R : Rig V H) (flat : Flat R) (h : H) : Rig V (Fin 1) where
  top i := R.top (pick h i)
  seat _ := sole R h
  deep _ := 0
  under _ g e := by
    obtain ⟨v,k,_⟩ := sole_some e
    cases k
  ok i j p := R.ok (pick h i) (pick h j) (spread h (fun _ => 0) p)
  seen i j p q same g := by
    refine R.seen _ _ _ _ ?_ g
    intro a u
    have : ∃ b, a = pick h b ∧ p b = q b := by
      rcases u with u | u
      · obtain ⟨b,e,u⟩ := under_pick flat u; exact ⟨b,e,same b (Or.inl u)⟩
      · obtain ⟨b,e,u⟩ := under_pick flat u; exact ⟨b,e,same b (Or.inr u)⟩
    obtain ⟨b,e,k⟩ := this
    rw [e,spread_pick,spread_pick,k]

/-- Contacts of the kept pieces do not depend on the other hidden pieces. -/
theorem alone_ok (flat : Flat R) {h : H} {p : V ⊕ H → Nat} {q : V ⊕ Fin 1 → Nat} {i j : V ⊕ Fin 1}
    (e : ∀ b, p (pick h b) = q b) :
    (alone R flat h).ok i j q ↔ R.ok (pick h i) (pick h j) p := by
  have : ∀ a, (Under R.seat a (pick h i) ∨ Under R.seat a (pick h j)) →
      spread h (fun _ => 0) q a = p a := by
    intro a u
    have : ∃ b, a = pick h b := u.elim (fun u => (under_pick flat u).elim fun b k => ⟨b,k.1⟩)
      (fun u => (under_pick flat u).elim fun b k => ⟨b,k.1⟩)
    obtain ⟨b,k⟩ := this
    rw [k,spread_pick,e]
  exact ⟨R.seen _ _ _ _ this,R.seen _ _ _ _ fun a u => (this a u).symm⟩

theorem alone_legal (flat : Flat R) {h : H} {p : V ⊕ H → Nat} (lp : R.Legal p) :
    (alone R flat h).Legal (fun i => p (pick h i)) :=
  ⟨fun i => lp.low _,fun i j => (alone_ok flat fun _ => rfl).mpr (lp.fit _ _)⟩

theorem spread_legal (flat : Flat R) (apart : Apart R) {h : H} {P : V ⊕ H → Nat}
    {p : V ⊕ Fin 1 → Nat} (lP : R.Legal P) (lp : (alone R flat h).Legal p)
    (same : ∀ v, p (.inl v) = P (.inl v)) : R.Legal (spread h P p) := by
  have at_pick : ∀ i j, R.ok (pick h i) (pick h j) (spread h P p) := fun i j =>
    (alone_ok flat fun b => spread_pick b).mp (lp.fit i j)
  have far : ∀ {b}, b ≠ h → spread h P p (.inr b) = P (.inr b) := fun n => if_neg n
  have sees : ∀ {a i : V ⊕ H}, i ≠ .inr h → Under R.seat a i → spread h P p a = P a := by
    intro a i n u
    rcases under_flat flat u with e | ⟨v,_,e⟩
    · rw [e]
      cases i with
      | inl v => exact same v
      | inr b => exact far fun e => n (by rw [e])
    · rw [e]; exact same v
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · by_cases k : i = .inr h
    · rw [k]; exact (spread_pick (P := P) (.inr 0)).symm ▸ lp.low (.inr 0)
    · rw [sees k .self]; exact lP.low i
  · by_cases a : i = .inr h
    · subst a
      cases j with
      | inl v => exact at_pick (.inr 0) (.inl v)
      | inr b =>
        by_cases c : b = h
        · subst c; exact at_pick (.inr 0) (.inr 0)
        · exact apart _ _ _ (Ne.symm c)
    · by_cases b : j = .inr h
      · subst b
        cases i with
        | inl v => exact at_pick (.inl v) (.inr 0)
        | inr c => exact apart _ _ _ fun e => a (by rw [e])
      · exact R.seen _ _ _ _ (fun c u => (u.elim (sees a) (sees b)).symm) (lP.fit i j)

/-- **Hidden pieces that never meet are not enough.** If nothing rides on a hidden piece and no two
hidden pieces ever meet, then at most three switches are served, however many pieces there are. -/
theorem never_meet {k : Nat} {R : Rig (Fin k) H} {on : Fin k → Nat → Bool} (flat : Flat R)
    (apart : Apart R) (two : ∀ v, R.top (.inl v) ≤ 1) (h : Fits R on) : k ≤ 3 := by
  apply Classical.byContradiction
  intro big
  have third := third_of_list (every k) (every_once k) (by rw [every_length]; omega)
  have v0 : Fin k := ⟨0,by omega⟩
  -- one piece alone already excludes the setting in which all switches are off
  have single : ∃ b, ∀ p, (alone R flat b).Legal p → Some ((switches (Fin 1) on).read p) := by
    apply Classical.byContradiction
    intro none
    have each : ∀ b, ∃ p, (alone R flat b).Legal p ∧ ∀ v, on v (p (.inl v)) = false := by
      intro b
      apply Classical.byContradiction
      intro n
      apply none
      refine ⟨b,fun p lp => Classical.byContradiction fun c => n ⟨p,lp,fun v => ?_⟩⟩
      cases e : on v (p (.inl v)) with
      | false => rfl
      | true => exact (c ⟨v,e⟩).elim
    let z : Fin k ⊕ H → Nat := fun
      | .inl v => Classical.choose (h.shown (· = Classical.choose (third v v)) ⟨_,rfl⟩) (.inl v)
      | .inr b => Classical.choose (each b) (.inr 0)
    have zl : ∀ v, on v (z (.inl v)) = false ∧ ∃ r, R.Legal r ∧ z (.inl v) = r (.inl v) := by
      intro v
      have c := Classical.choose_spec (h.shown (· = Classical.choose (third v v)) ⟨_,rfl⟩)
      have d := Classical.choose_spec (third v v)
      exact ⟨c.2.2 v (Ne.symm d.1),_,c.1,rfl⟩
    have agree : ∀ {r}, R.Legal r → ∀ v, on v (r (.inl v)) = false → z (.inl v) = r (.inl v) := by
      intro r lr v e
      obtain ⟨a,r',lr',b⟩ := zl v
      rw [b] at a ⊢
      exact h.pinned two third lr' lr (a.trans e.symm)
    have some_legal : ∃ r, R.Legal r ∧ on v0 (r (.inl v0)) = true := by
      obtain ⟨r,lr,yes,_⟩ := h.shown (· = v0) ⟨v0,rfl⟩
      exact ⟨r,lr,yes v0 rfl⟩
    -- the switches of the lone pose stand where those of z stand
    have lone : ∀ b, ∀ i, z (pick b i) = Classical.choose (each b) i := by
      intro b i
      obtain ⟨lp,off⟩ := Classical.choose_spec (each b)
      cases i with
      | inr c => cases only_zero c; rfl
      | inl v =>
        obtain ⟨a,r,lr,e⟩ := zl v
        obtain ⟨r1,l1,yes,_⟩ := h.shown (· = v) ⟨v,rfl⟩
        have x := lp.low (.inl v)
        have t := two v
        have x : Classical.choose (each b) (.inl v) ≤ R.top (.inl v) := x
        have y := lr.low (.inl v)
        have w := l1.low (.inl v)
        have n1 : r1 (.inl v) ≠ z (.inl v) := fun e => by
          have := yes v rfl; rw [e,a] at this; cases this
        have n2 : r1 (.inl v) ≠ Classical.choose (each b) (.inl v) := fun e => by
          have := yes v rfl; rw [e,off v] at this; cases this
        rw [e] at n1
        show z (.inl v) = _
        rw [e]; omega
    have lz : R.Legal z := by
      refine ⟨fun i => ?_,fun i j => ?_⟩
      · cases i with
        | inl v => obtain ⟨_,r,lr,e⟩ := zl v; rw [e]; exact lr.low _
        | inr b => exact (Classical.choose_spec (each b)).1.low (.inr 0)
      · have near : ∀ b i j, R.ok (pick b i) (pick b j) z := fun b i j =>
          (alone_ok flat (lone b)).mp ((Classical.choose_spec (each b)).1.fit i j)
        cases i with
        | inl v => cases j with
          | inl w =>
            obtain ⟨l,lv,lw⟩ := third v w
            obtain ⟨r,lr,_,no⟩ := h.shown (· = l) ⟨l,rfl⟩
            refine R.seen _ _ _ _ ?_ (lr.fit (.inl v) (.inl w))
            intro a u
            rcases u with u | u <;> rw [under_switch u]
            · exact (agree lr v (no v (Ne.symm lv))).symm
            · exact (agree lr w (no w (Ne.symm lw))).symm
          | inr b => exact near b (.inl v) (.inr 0)
        | inr b => cases j with
          | inl w => exact near b (.inr 0) (.inl w)
          | inr c =>
            by_cases e : b = c
            · subst e; exact near b (.inr 0) (.inr 0)
            · exact apart _ _ _ e
    obtain ⟨v,hv⟩ := h.sound lz
    exact Bool.noConfusion ((zl v).1.symm.trans hv)
  obtain ⟨b,sound⟩ := single
  have fit : Fits (alone R flat b) on := by
    refine fits sound ?_ ?_ ?_
    · intro s hs
      obtain ⟨p,lp,e⟩ := h.full hs
      exact ⟨_,alone_legal flat lp,e⟩
    · intro p q lp lq e
      obtain ⟨P,lP,hP⟩ := h.full (sound p lp)
      have pin : ∀ {q : Fin k ⊕ Fin 1 → Nat}, (alone R flat b).Legal q →
          (switches (Fin 1) on).read q = (switches H on).read P → ∀ v, q (.inl v) = P (.inl v) := by
        intro q lq e v
        have : ∃ r, R.Legal r ∧ on v (r (.inl v)) ≠ on v (P (.inl v)) := by
          cases k : on v (P (.inl v)) with
          | false =>
            obtain ⟨r,lr,yes,_⟩ := h.shown (· = v) ⟨v,rfl⟩
            exact ⟨r,lr,by rw [yes v rfl]; decide⟩
          | true =>
            obtain ⟨l,lv,_⟩ := third v v
            obtain ⟨r,lr,_,no⟩ := h.shown (· = l) ⟨l,rfl⟩
            exact ⟨r,lr,by rw [no v (Ne.symm lv)]; decide⟩
        obtain ⟨r,lr,ne⟩ := this
        have e : on v (q (.inl v)) = on v (P (.inl v)) := congrFun e v
        have x : q (.inl v) ≤ R.top (.inl v) := lq.low (.inl v)
        have y := lP.low (.inl v)
        have w := lr.low (.inl v)
        have t := two v
        have n1 : r (.inl v) ≠ P (.inl v) := fun k => ne (by rw [k])
        have n2 : r (.inl v) ≠ q (.inl v) := fun k => ne (by rw [k,e])
        omega
      have d := h.joined (spread_legal flat apart lP lp (pin lp hP.symm))
        (spread_legal flat apart lP lq (pin lq (e.symm.trans hP.symm))) e
      have go : ∀ {x y}, Drift (R.play (switches H on)) x y →
          Drift ((alone R flat b).play (switches (Fin 1) on)) (fun i => x (pick b i))
            (fun i => y (pick b i)) := by
        intro x y d
        induction d with
        | stop => exact .stop _
        | @step x y w m _ ih =>
          obtain ⟨lx,ly,⟨i,sl⟩,e⟩ := m
          by_cases c : ∃ j, pick b j = i
          · obtain ⟨j,c⟩ := c
            subst c
            refine .step ⟨alone_legal flat lx,alone_legal flat ly,⟨j,sl.one,fun l ne => ?_⟩,e⟩ ih
            refine sl.rest _ fun k => ne ?_
            cases l with
            | inl v => cases j with
              | inl w => exact congrArg Sum.inl (Sum.inl.inj k)
              | inr c => cases k
            | inr c => cases j with
              | inl w => cases k
              | inr c' => cases only_zero c; cases only_zero c'; rfl
          · have : (fun i => y (pick b i)) = fun i => x (pick b i) :=
              funext fun l => sl.rest _ fun k => c ⟨l,k⟩
            rw [this] at ih
            exact ih
      have g := go d
      have hp : (fun i => spread b P p (pick b i)) = p := funext fun i => spread_pick i
      have hq : (fun i => spread b P q (pick b i)) = q := funext fun i => spread_pick i
      rw [hp,hq] at g
      exact g
    · intro s t v hs ht f _
      obtain ⟨p,q,lp,lq,ep,eq,_,_,sl,_⟩ := h.exits (l := v) ⟨hs,ht,f⟩
      refine ⟨_,_,alone_legal flat lp,alone_legal flat lq,ep,eq,sl.one,fun j ne => sl.rest _ fun k => ne ?_⟩
      cases j with
      | inl w => exact congrArg Sum.inl (Sum.inl.inj k)
      | inr c => cases k
  have flat' : Flat (alone R flat b) := by
    intro _ g e
    obtain ⟨v,k,_⟩ := sole_some e
    cases k
  have := (flat_bound flat' two fit).2 (by omega)
  omega

end

/-! ## The rider for three switches -/

/-- Switch 0 carries the rider. While it is off the rider needs switch 1 on at its place 0 and
switch 2 on at its place 1. While it is on the rider needs nothing. -/
def middle : Rig (Fin 3) (Fin 1) where
  top _ := 1
  seat _ := some (.inl 0)
  deep _ := 0
  under _ _ e := by cases e
  ok
    | .inl v, .inr r => fun p => p (.inl 0) = 1 ∨
        ((v = 1 → p (.inr r) = 0 → p (.inl v) = 1) ∧ (v = 2 → p (.inr r) = 1 → p (.inl v) = 1))
    | _, _ => fun _ => True
  seen i j p q same g := by
    cases i with
    | inr a => cases j <;> trivial
    | inl v => cases j with
      | inl w => trivial
      | inr r =>
        have a := same (.inl 0) (Or.inr (.up (g := .inl 0) rfl .self))
        have b := same (.inl v) (Or.inl .self)
        have c := same (.inr r) (Or.inr .self)
        show q (.inl 0) = 1 ∨ _
        rw [← a,← b,← c]; exact g

def isOn (_ : Fin 3) (a : Nat) : Bool := decide (a = 1)

theorem middle_legal {p : Fin 3 ⊕ Fin 1 → Nat} : middle.Legal p ↔ (∀ i, p i ≤ 1) ∧
    (p (.inl 0) = 1 ∨ ((p (.inr 0) = 0 → p (.inl 1) = 1) ∧ (p (.inr 0) = 1 → p (.inl 2) = 1))) := by
  constructor
  · intro l
    refine ⟨l.low,?_⟩
    rcases l.fit (.inl 1) (.inr 0) with a | a
    · exact Or.inl a
    · rcases l.fit (.inl 2) (.inr 0) with b | b
      · exact Or.inl b
      · exact Or.inr ⟨a.1 rfl,b.2 rfl⟩
  · intro ⟨low,h⟩
    refine ⟨low,fun i j => ?_⟩
    cases i with
    | inr a => cases j <;> trivial
    | inl v => cases j with
      | inl w => trivial
      | inr r =>
        cases only_zero r
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨fun e => by subst e; exact h.1,fun e => by subst e; exact h.2⟩

theorem middle_exact : Fits middle isOn := by
  have three : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  have on_iff : ∀ {p : Fin 3 ⊕ Fin 1 → Nat} {v}, (switches (Fin 1) isOn).read p v = true ↔ p (.inl v) = 1 :=
    fun {p v} => decide_eq_true_iff _
  -- the pose with setting `s` and the rider at `x`
  let pose : (Fin 3 → Bool) → Nat → Fin 3 ⊕ Fin 1 → Nat := fun s x i => match i with
    | .inl v => if s v = true then 1 else 0
    | .inr _ => x
  have pose_read : ∀ s x, (switches (Fin 1) isOn).read (pose s x) = s := by
    intro s x; funext v
    have all : ∀ b : Bool, decide ((if b = true then 1 else 0) = 1) = b := by decide
    exact all (s v)
  have pose_on : ∀ s x v, pose s x (.inl v) = 1 ↔ s v = true := by
    intro s x v
    show (if s v = true then 1 else 0) = 1 ↔ _
    cases s v <;> decide
  have pose_legal : ∀ s x, x ≤ 1 → (s 0 = true ∨ ((x = 0 → s 1 = true) ∧ (x = 1 → s 2 = true))) →
      middle.Legal (pose s x) := by
    intro s x hx h
    refine middle_legal.mpr ⟨fun i => ?_,?_⟩
    · cases i with
      | inl v => show (if s v = true then 1 else 0) ≤ 1; split <;> decide
      | inr _ => exact hx
    · rcases h with h | h
      · exact Or.inl ((pose_on s x 0).mpr h)
      · exact Or.inr ⟨fun e => (pose_on s x 1).mpr (h.1 e),fun e => (pose_on s x 2).mpr (h.2 e)⟩
  have place : ∀ s : Fin 3 → Bool, Some s → ∃ x, x ≤ 1 ∧ (s 0 = true ∨ ((x = 0 → s 1 = true) ∧ (x = 1 → s 2 = true))) := by
    intro s ⟨v,hv⟩
    rcases three v with e | e | e <;> subst e
    · exact ⟨0,by decide,Or.inl hv⟩
    · exact ⟨0,by decide,Or.inr ⟨fun _ => hv,fun e => by cases e⟩⟩
    · exact ⟨1,by decide,Or.inr ⟨(fun e => by cases e),fun _ => hv⟩⟩
  refine fits ?_ ?_ ?_ ?_
  · intro p lp
    obtain ⟨low,h⟩ := middle_legal.mp lp
    rcases h with h | h
    · exact ⟨0,on_iff.mpr h⟩
    · have := low (.inr 0)
      by_cases e : p (.inr 0) = 0
      · exact ⟨1,on_iff.mpr (h.1 e)⟩
      · exact ⟨2,on_iff.mpr (h.2 (by omega))⟩
  · intro s hs
    obtain ⟨x,hx,h⟩ := place s hs
    exact ⟨_,pose_legal s x hx h,pose_read s x⟩
  · intro p q lp lq e
    have same : ∀ v, p (.inl v) = q (.inl v) := by
      intro v
      have a := (middle_legal.mp lp).1 (.inl v)
      have b := (middle_legal.mp lq).1 (.inl v)
      have c : p (.inl v) = 1 ↔ q (.inl v) = 1 := by rw [← on_iff,← on_iff,e]
      by_cases k : p (.inl v) = 1
      · rw [k,c.mp k]
      · have := fun h => k (c.mpr h); omega
    have a := (middle_legal.mp lp).1 (.inr 0)
    have b := (middle_legal.mp lq).1 (.inr 0)
    by_cases k : p (.inr 0) = q (.inr 0)
    · have : p = q := by
        funext i
        cases i with
        | inl v => exact same v
        | inr r => cases only_zero r; exact k
      rw [this]; exact .stop _
    · refine .step ⟨lp,lq,⟨.inr 0,by omega,fun j ne => ?_⟩,e⟩ (.stop _)
      cases j with
      | inl v => exact (same v).symm
      | inr r => cases only_zero r; exact (ne rfl).elim
  · intro s t v hs _ f off
    obtain ⟨x,hx,h⟩ := place s hs
    have on : t v = true := by
      cases k : t v with
      | true => rfl
      | false => exact (f.1 (k.trans off.symm)).elim
    have up : ∀ w, s w = true → t w = true := by
      intro w hw
      by_cases e : w = v
      · rw [e]; exact on
      · rw [f.2 w e]; exact hw
    refine ⟨pose s x,pose t x,pose_legal s x hx h,pose_legal t x hx ?_,pose_read _ _,pose_read _ _,?_,?_⟩
    · rcases h with h | h
      · exact Or.inl (up 0 h)
      · exact Or.inr ⟨fun e => up 1 (h.1 e),fun e => up 2 (h.2 e)⟩
    · left
      show (if t v = true then 1 else 0) = (if s v = true then 1 else 0) + 1
      rw [on,off]; try rfl
    · intro j ne
      cases j with
      | inr r => rfl
      | inl w =>
        show (if t w = true then 1 else 0) = if s w = true then 1 else 0
        rw [f.2 w fun e => ne (by rw [e])]

/-- The rider for three switches rides on a switch, and there is no second hidden piece. -/
theorem middle_flat : Flat middle := fun _ _ e => by cases e
theorem middle_apart : Apart middle := fun _ _ _ _ => trivial

end HiddenRiders
#print axioms HiddenRiders.never_meet
#print axioms HiddenRiders.flat_bound
#print axioms HiddenRiders.middle_exact
