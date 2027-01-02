-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
/-!
A hidden bar with two positions is never needed.

Bars stand at 0, 1, ..., and every rule concerns two bars, as in PairGates.lean.

* `Without.fits`: after the bar `h` is taken out, a pose of the other bars is legal exactly when
  some position of `h` completes it to a legal pose.
* `remove_hidden`: if an exact machine has a hidden bar with at most two positions and at least two
  other bars, the machine without that bar is exact for the same rule and has the same other tracks.
* `one_other_bar`: with only one other bar this fails.
* `hold_off`: a visible bar whose off positions are its lowest ones can be held off.
* `fewer_bars`, `no_longer_lock`: a lock for "at least one is on" on k+1 bars without hidden parts
  and with at most two off positions on each bar gives one on k bars. So if k bars are impossible
  then every larger number is.

The index type `J` of the remaining bars is joined to `I` by a map `e` that misses only `h`.
`Machine`, `View`, `Realizes`, `Some` are those of PairGates.lean. See research/bars/or_bars.md.
-/

namespace HiddenBar

open PairGates

universe u u' v v'

section

variable {I : Type u} {J : Type u'} {V : Type v} {W : Type v'}

/-- `e` lists everything except `h`, each once. -/
structure Rest (h : I) (e : J → I) : Prop where
  inj : ∀ i j, e i = e j → i = j
  away : ∀ j, e j ≠ h
  all : ∀ i, i ≠ h → ∃ j, e j = i

/-- Bar `i` at `a` leaves the position `c` to the bar `h`. -/
def Leaves (M : Machine I) (h i : I) (a c : Nat) : Prop := M.ok i h a c ∧ M.ok h i c a

/-- The machine without the bar `h`. Two positions of other bars collide if they did before, or if
together they leave no position to `h`. This covers a position that leaves none by itself. -/
def without (M : Machine I) (h : I) (e : J → I) : Machine J where
  top j := M.top (e j)
  ok i j a b := M.ok (e i) (e j) a b ∧
    ∃ c, c ≤ M.top h ∧ Leaves M h (e i) a c ∧ Leaves M h (e j) b c

/-- A view of the remaining bars, seen as a view of all bars. It does not watch `h`. -/
def along (d : View V J) {h : I} {e : J → I} (r : Rest h e) : View V I where
  bar v := e (d.bar v)
  on := d.on
  apart v w k := d.apart v w (r.inj _ _ k)

/-- Every view that does not watch `h` arises in this way. -/
theorem hidden_view (d : View V I) {h : I} {e : J → I} (r : Rest h e)
    (hidden : ∀ v, d.bar v ≠ h) : ∃ d' : View V J, d = along d' r := by
  have spec := fun v => Classical.choose_spec (r.all _ (hidden v))
  refine ⟨⟨fun v => Classical.choose (r.all _ (hidden v)),d.on,fun v w k => d.apart v w ?_⟩,?_⟩
  · have k : Classical.choose (r.all _ (hidden v)) = Classical.choose (r.all _ (hidden w)) := k
    rw [← spec v,← spec w,k]
  · cases d with
    | mk bar on apart =>
      have : bar = fun v => e (Classical.choose (r.all _ (hidden v))) := funext fun v => (spec v).symm
      unfold along
      congr

variable {M : Machine I} {d : View V J} {h : I} {e : J → I} {p q : I → Nat} {x y : J → Nat}

/-- Forget the bar `h`. -/
def forget (e : J → I) (p : I → Nat) : J → Nat := fun j => p (e j)

theorem read_forget (r : Rest h e) (p : I → Nat) :
    d.read (forget e p) = (along d r).read p := rfl

theorem forget_legal (r : Rest h e) (lp : M.Legal p) : (without M h e).Legal (forget e p) where
  low j := lp.low (e j)
  fit i j ne := ⟨lp.fit _ _ fun k => ne (r.inj _ _ k),p h,lp.low h,
    ⟨lp.fit _ _ (r.away i),lp.fit _ _ (r.away i).symm⟩,
    ⟨lp.fit _ _ (r.away j),lp.fit _ _ (r.away j).symm⟩⟩

/-- **The poses that are left.** With at most two positions for `h` and at least two other bars, a
pose of the other bars is legal exactly when some position of `h` completes it. -/
theorem fits (r : Rest h e) (two : M.top h ≤ 1) (more : ∀ i : J, ∃ j, j ≠ i) :
    (without M h e).Legal x ↔ ∃ p, M.Legal p ∧ forget e p = x := by
  constructor
  · intro lx
    have some : ∃ c, c ≤ M.top h ∧ ∀ j, Leaves M h (e j) (x j) c := by
      apply Classical.byContradiction
      intro none
      have bad : ∀ c, c ≤ M.top h → ∃ j, ¬ Leaves M h (e j) (x j) c := fun c hc =>
        Classical.byContradiction fun n => none ⟨c,hc,fun j => Classical.byContradiction fun m =>
          n ⟨j,m⟩⟩
      obtain ⟨i,hi⟩ := bad 0 (Nat.zero_le _)
      have one : ∀ j, j ≠ i → M.top h = 1 ∧ Leaves M h (e i) (x i) 1 ∧
          Leaves M h (e j) (x j) 1 := by
        intro j ne
        obtain ⟨_,c,hc,a,b⟩ := lx.fit i j ne.symm
        have : c ≠ 0 := fun z => hi (z ▸ a)
        have : c = 1 := by omega
        subst this
        exact ⟨by omega,a,b⟩
      obtain ⟨k,hk⟩ := more i
      obtain ⟨t,li,_⟩ := one k hk
      obtain ⟨j,hj⟩ := bad 1 (by omega)
      by_cases same : j = i
      · exact hj (same ▸ li)
      · exact hj (one j same).2.2
    obtain ⟨c,hc,leave⟩ := some
    letI : DecidableEq I := Classical.typeDecidableEq I
    let p : I → Nat := fun i => if k : i = h then c else x (Classical.choose (r.all i k))
    have ph : p h = c := dif_pos rfl
    have pe : ∀ j, p (e j) = x j := by
      intro j
      show (if k : e j = h then c else x (Classical.choose (r.all (e j) k))) = x j
      rw [dif_neg (r.away j)]
      exact congrArg x (r.inj _ _ (Classical.choose_spec (r.all (e j) (r.away j))))
    refine ⟨p,⟨?_,?_⟩,funext pe⟩
    · intro i
      by_cases k : i = h
      · subst k; rw [ph]; exact hc
      · obtain ⟨j,rfl⟩ := r.all i k
        rw [pe]; exact lx.low j
    · intro i i' ne
      by_cases k : i = h
      · subst k
        obtain ⟨j,rfl⟩ := r.all i' (Ne.symm ne)
        rw [ph,pe]; exact (leave j).2
      · obtain ⟨j,rfl⟩ := r.all i k
        by_cases k' : i' = h
        · subst k'; rw [ph,pe]; exact (leave j).1
        · obtain ⟨j',rfl⟩ := r.all i' k'
          rw [pe,pe]
          exact (lx.fit j j' fun z => ne (congrArg e z)).1
  · rintro ⟨p,lp,rfl⟩
    exact forget_legal r lp

theorem forget_slide (r : Rest h e) {j : J} (s : Slide (e j) p q) :
    Slide j (forget e p) (forget e q) where
  one := s.one
  rest _ ne := s.rest _ fun k => ne (r.inj _ _ k)

/-- Silent steps stay silent steps, or disappear when they move the forgotten bar. -/
theorem forget_drift (r : Rest h e) (k : Drift (M.play (along d r)) p q) :
    Drift ((without M h e).play d) (forget e p) (forget e q) := by
  induction k with
  | stop p => exact .stop _
  | @step p t q s _ ih =>
    obtain ⟨lp,lt,⟨i,s⟩,same⟩ := s
    by_cases k : i = h
    · have : forget e p = forget e t := funext fun j => (s.rest _ fun z => r.away j (z.trans k)).symm
      rw [this]; exact ih
    · obtain ⟨j,rfl⟩ := r.all i k
      exact .step ⟨forget_legal r lp,forget_legal r lt,⟨j,forget_slide r s⟩,same⟩ ih

/-- **A hidden bar with two positions is never needed.** Let an exact machine have a hidden bar with
at most two positions and at least two other bars. The machine without this bar is exact for the
same rule. All other tracks are kept. -/
theorem remove_hidden {A : (V → Bool) → Prop} (r : Rest h e) (two : M.top h ≤ 1)
    (more : ∀ i : J, ∃ j, j ≠ i) (ex : Realizes M (along d r) A) :
    Realizes (without M h e) d A := by
  apply realizes
  · intro x lx
    obtain ⟨p,lp,rfl⟩ := (fits r two more).1 lx
    exact ex.sound lp
  · intro s hs
    obtain ⟨p,lp,hp⟩ := ex.full hs
    exact ⟨_,forget_legal r lp,hp⟩
  · intro x y lx ly eq
    obtain ⟨p,lp,rfl⟩ := (fits r two more).1 lx
    obtain ⟨q,lq,rfl⟩ := (fits r two more).1 ly
    exact forget_drift r (ex.joined lp lq eq)
  · intro s t v hs ht f
    obtain ⟨p,q,lp,lq,hp,hq,m⟩ := ex.exits (s := s) (l := v) (t := t) ⟨hs,ht,f⟩
    exact ⟨forget e p,forget e q,forget_legal r lp,forget_legal r lq,hp,hq,forget_slide r m.2.2.1⟩

/-- A visible bar and a hidden one, both with two positions. The visible bar collides with both
positions of the hidden one while it is off. -/
def pinned : Machine Bool where
  top _ := 1
  ok i j a b := (i = false → a = 1) ∧ (j = false → b = 1)

def onlyBar : View Unit Unit where
  bar v := v
  on _ a := decide (a = 1)
  apart _ _ _ := rfl

theorem rest_pinned : Rest true (fun _ : Unit => false) where
  inj _ _ _ := rfl
  away _ := Bool.noConfusion
  all i ne := ⟨(),by cases i; rfl; exact absurd rfl ne⟩

/-- **Two other bars are needed.** With a single other bar, rules between pairs cannot forbid a
position once the hidden bar is gone. This machine is exact for "the switch is on", and it is not
after the removal. -/
theorem one_other_bar : Realizes pinned (along onlyBar rest_pinned) Some ∧
    ¬ Realizes (without pinned true fun _ : Unit => false) onlyBar Some := by
  have legal : ∀ p, pinned.Legal p ↔ p false = 1 ∧ p true ≤ 1 := by
    intro p
    constructor
    · intro l
      exact ⟨(l.fit false true Bool.noConfusion).1 rfl,l.low true⟩
    · intro l
      refine ⟨fun i => ?_,fun i j _ => ⟨fun e => by subst e; exact l.1,fun e => by subst e; exact l.1⟩⟩
      cases i
      · exact Nat.le_of_eq l.1
      · exact l.2
  have on : ∀ p, p false = 1 → (along onlyBar rest_pinned).read p = fun _ => true := fun p h =>
    funext fun _ => decide_eq_true h
  constructor
  · apply realizes
    · intro p lp
      exact ⟨(),congrFun (on p ((legal p).1 lp).1) ()⟩
    · intro s hs
      refine ⟨fun _ => 1,(legal _).2 ⟨rfl,Nat.le_refl _⟩,(on _ rfl).trans (funext fun v => ?_)⟩
      obtain ⟨w,hw⟩ := hs
      exact hw.symm
    · intro p q lp lq eq
      have hp := (legal p).1 lp
      have hq := (legal q).1 lq
      by_cases same : p true = q true
      · have : p = q := by
          funext i
          cases i
          · exact hp.1.trans hq.1.symm
          · exact same
        subst this; exact .stop _
      · refine .step ⟨lp,lq,⟨true,⟨by omega,?_⟩⟩,eq⟩ (.stop _)
        intro j ne
        cases j
        · exact hq.1.trans hp.1.symm
        · exact absurd rfl ne
    · intro s t v hs ht f
      obtain ⟨w,hw⟩ := hs
      obtain ⟨w',hw'⟩ := ht
      exact absurd (hw'.trans hw.symm) f.1
  · intro ex
    have l : (without pinned true fun _ : Unit => false).Legal fun _ => 0 :=
      ⟨fun _ => Nat.zero_le _,fun i j ne => absurd rfl ne⟩
    obtain ⟨v,hv⟩ := ex.sound l
    cases hv

/-! ## Holding a visible bar off -/

/-- The bar `i` may use only its positions from 0 to `c`. -/
def shorten (M : Machine I) [DecidableEq I] (i : I) (c : Nat) : Machine I where
  top j := if j = i then min c (M.top i) else M.top j
  ok := M.ok

theorem shorten_legal [DecidableEq I] {i : I} {c : Nat} :
    (shorten M i c).Legal p ↔ M.Legal p ∧ p i ≤ c := by
  constructor
  · intro l
    have li : p i ≤ min c (M.top i) := by
      have : p i ≤ if i = i then min c (M.top i) else M.top i := l.low i
      rwa [if_pos rfl] at this
    refine ⟨⟨fun j => ?_,l.fit⟩,Nat.le_trans li (Nat.min_le_left _ _)⟩
    have : p j ≤ if j = i then min c (M.top i) else M.top j := l.low j
    by_cases k : j = i
    · subst k; exact Nat.le_trans li (Nat.min_le_right _ _)
    · rwa [if_neg k] at this
  · intro l
    refine ⟨fun j => ?_,l.1.fit⟩
    show p j ≤ if j = i then min c (M.top i) else M.top j
    by_cases k : j = i
    · subst k; rw [if_pos rfl]; exact Nat.le_min.2 ⟨l.2,l.1.low j⟩
    · rw [if_neg k]; exact l.1.low j

/-- Watch only the bars in `f`. -/
def watch (d : View V I) (f : W → V) (inj : ∀ v w, f v = f w → v = w) : View W I where
  bar w := d.bar (f w)
  on w := d.on (f w)
  apart _ _ k := inj _ _ (d.apart _ _ k)

/-- Hold the visible bar `v` off. Its off positions are 0 to `c`. What the other bars show is then
exactly the rule in which `v` is off. -/
theorem hold_off [DecidableEq I] {d : View V I} {A : (V → Bool) → Prop} {v : V} {f : W → V}
    (r : Rest v f) {c : Nat} (cut : ∀ a, d.on v a = false ↔ a ≤ c) (ex : Realizes M d A)
    (g : (W → Bool) → V → Bool) (gv : ∀ s, g s v = false) (gf : ∀ s w, g s (f w) = s w) :
    Realizes (shorten M (d.bar v) c) (watch d f r.inj) fun s => A (g s) := by
  have rd : ∀ p, p (d.bar v) ≤ c → d.read p = g ((watch d f r.inj).read p) := by
    intro p k
    funext w
    by_cases e : w = v
    · subst e; rw [gv]; exact (cut _).2 k
    · obtain ⟨u,rfl⟩ := r.all w e
      rw [gf]; rfl
  have back : ∀ p s, d.read p = g s → p (d.bar v) ≤ c ∧ (watch d f r.inj).read p = s := by
    intro p s k
    constructor
    · exact (cut _).1 ((congrFun k v).trans (gv s))
    · funext w
      exact (congrFun k (f w)).trans (gf s w)
  have drift : ∀ {p q}, Drift (M.play d) p q → p (d.bar v) ≤ c →
      Drift ((shorten M (d.bar v) c).play (watch d f r.inj)) p q := by
    intro p q k
    induction k with
    | stop p => exact fun _ => .stop _
    | @step p t q s _ ih =>
      intro low
      obtain ⟨lp,lt,s,same⟩ := s
      have low' : t (d.bar v) ≤ c := (cut _).1 ((congrFun same v).symm.trans ((cut _).2 low))
      exact .step ⟨shorten_legal.2 ⟨lp,low⟩,shorten_legal.2 ⟨lt,low'⟩,s,
        funext fun w => congrFun same (f w)⟩ (ih low')
  apply realizes
  · intro p lp
    obtain ⟨lp,low⟩ := shorten_legal.1 lp
    have := ex.sound lp
    show A _
    rwa [← rd p low]
  · intro s hs
    obtain ⟨p,lp,hp⟩ := ex.full (s := g s) hs
    obtain ⟨low,hp⟩ := back p s hp
    exact ⟨p,shorten_legal.2 ⟨lp,low⟩,hp⟩
  · intro p q lp lq eq
    obtain ⟨lp,low⟩ := shorten_legal.1 lp
    obtain ⟨lq,low'⟩ := shorten_legal.1 lq
    exact drift (ex.joined lp lq (by rw [rd p low,rd q low',eq])) low
  · intro s t w hs ht fl
    have fl' : Flip (f w) (g s) (g t) := by
      refine ⟨by rw [gf,gf]; exact fl.1,?_⟩
      intro u ne
      by_cases e : u = v
      · subst e; rw [gv,gv]
      · obtain ⟨u,rfl⟩ := r.all u e
        rw [gf,gf]; exact fl.2 u fun k => ne (congrArg f k)
    obtain ⟨p,q,lp,lq,hp,hq,m⟩ := ex.exits (s := g s) (l := f w) (t := g t) ⟨hs,ht,fl'⟩
    obtain ⟨low,hp⟩ := back p s hp
    obtain ⟨low',hq⟩ := back q t hq
    exact ⟨p,q,shorten_legal.2 ⟨lp,low⟩,shorten_legal.2 ⟨lq,low'⟩,hp,hq,m.2.2.1⟩

end

/-! ## Locks with at most two off positions on every bar -/

/-- Every bar is visible. Bar `i` is off at the positions 0 to `cut i` and on above. -/
def plain {k : Nat} (cut : Fin k → Nat) : View (Fin k) (Fin k) where
  bar i := i
  on i a := decide (cut i < a)
  apart _ _ h := h

/-- There is a lock for "at least one of k is on" on `k` bars, without hidden bars, in which every
bar has one or two off positions. The on parts may have any length. -/
def ShortLock (k : Nat) : Prop := ∃ (M : Machine (Fin k)) (cut : Fin k → Nat),
  (∀ i, cut i ≤ 1) ∧ Realizes M (plain cut) Some

theorem rest_succ (k : Nat) : Rest (0 : Fin (k+1)) (Fin.succ : Fin k → Fin (k+1)) where
  inj _ _ h := Fin.succ_inj.1 h
  away := Fin.succ_ne_zero
  all i ne := ⟨i.pred ne,Fin.succ_pred i ne⟩

/-- **One bar fewer.** -/
theorem fewer_bars {k : Nat} (two : 2 ≤ k) (h : ShortLock (k+1)) : ShortLock k := by
  obtain ⟨M,cut,small,ex⟩ := h
  have r := rest_succ k
  let g : (Fin k → Bool) → Fin (k+1) → Bool := fun s i => if e : i = 0 then false else s (i.pred e)
  have gv : ∀ s, g s 0 = false := fun _ => rfl
  have gf : ∀ s (w : Fin k), g s w.succ = s w := fun s w => by
    show (if e : w.succ = 0 then false else s (w.succ.pred e)) = s w
    rw [dif_neg (Fin.succ_ne_zero w),Fin.pred_succ]
  have held := hold_off (M := M) (d := plain cut) (v := 0) r (c := cut 0)
    (fun a => by show decide (cut 0 < a) = false ↔ _; simp) ex g gv gf
  have gone := remove_hidden (d := plain fun i => cut i.succ) r
    (by show (if (0 : Fin (k+1)) = 0 then min (cut 0) (M.top 0) else M.top 0) ≤ 1
        rw [if_pos rfl]; exact Nat.le_trans (Nat.min_le_left _ _) (small 0))
    (fun i => by
      by_cases z : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0,by omega⟩,fun e => z (by have := congrArg Fin.val e; simpa using this.symm)⟩)
    held
  have rule : (fun s => Some (g s)) = (Some : (Fin k → Bool) → Prop) := by
    funext s
    apply propext
    constructor
    · rintro ⟨i,hi⟩
      by_cases z : i = 0
      · subst z; cases hi
      · exact ⟨i.pred z,by have : g s i = true := hi; rwa [show g s i = s (i.pred z) from dif_neg z] at this⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.succ,(gf s i).trans hi⟩
  rw [rule] at gone
  exact ⟨_,fun i => cut i.succ,fun i => small _,gone⟩

/-- If no such lock exists for `k` bars, none exists for more. -/
theorem no_longer_lock {k n : Nat} (two : 2 ≤ k) (le : k ≤ n) (none : ¬ ShortLock k) :
    ¬ ShortLock n := by
  induction le with
  | refl => exact none
  | step le ih => exact fun h => ih (fewer_bars (Nat.le_trans two le) h)

end HiddenBar
