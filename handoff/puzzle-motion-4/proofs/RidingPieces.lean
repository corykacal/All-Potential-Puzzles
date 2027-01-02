-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import HiddenThirds
import HiddenTeams
import OneKey
/-!
Hidden pieces that ride. Switches with two places each shall show everything except "all off". How
many hidden pieces are needed when a hidden piece may sit on a switch or on another hidden piece?
See research/bars/riding_pieces.md.

A hidden piece has a row of own places. When its carrier moves it goes along and keeps its own
place. So a rule of a piece may see its own place, the places of the pieces below it and whether the
switch below it is on. Exact has the same meaning as in PairGates.lean.

* `least_riders`: on the room or on switches, one piece for three switches and 2k/5, rounded up, for
  k at least four.
* `least_upon`: on each other but not on switches, two pieces for three and four switches and three
  for every larger number.
* `least_stacked`: on switches and on each other, one, two and two pieces for three, four and five
  switches and three for every larger number.
* `least_along`: if every rule sees only room places, as when all riders move in the direction of
  their carriers, 2k/3, rounded up, as without riders.
* `trio`, `crew`, `chart`, `hands`: the machines.

The lower bounds rest on `Frame.count` in HiddenThirds.lean and on `no_drawing` in OneKey.lean. The
machine with 2k/5 pieces is built on `arms_exact` in HiddenTeams.lean.

Steps move one piece by one place. In `least_along` they may shift any number of hidden pieces at
once, each by at most one place. A stroke that carries a piece over several room places is covered
only in the note. Real shapes and loops of plays are not treated.
-/

namespace Riding
open PairGates

/-- Switches `V` with two places and hidden pieces `H`. `seat h` is the switch below the piece `h`,
directly or through other pieces. A rule of `h` with a switch sees hidden places, whether the seat
of `h` is on and whether the switch is on. A rule with the room is a rule with any switch that
ignores this switch. -/
structure Ride (V H : Type) where
  top : H → Nat
  seat : H → Option V
  meet : H → V → (H → Nat) → Bool → Bool → Prop
  touch : H → H → (H → Nat) → Bool → Bool → Prop
  pair : V → V → Bool → Bool → Prop

variable {V H : Type} {R : Ride V H} {A : (V → Bool) → Prop} {s t : V → Bool} {y z : H → Nat}

/-- Is the switch below the piece on? -/
def Ride.up (R : Ride V H) (s : V → Bool) (h : H) : Bool :=
  match R.seat h with
  | none => false
  | some v => s v

structure Ride.Legal (R : Ride V H) (s : V → Bool) (y : H → Nat) : Prop where
  low : ∀ h, y h ≤ R.top h
  meet : ∀ h v, R.meet h v y (R.up s h) (s v)
  touch : ∀ h g, h ≠ g → R.touch h g y (R.up s h) (R.up s g)
  pair : ∀ v w, v ≠ w → R.pair v w (s v) (s w)

/-- A hidden piece moves by one place, or one switch turns and everything on it goes along. -/
def Ride.play (R : Ride V H) : System ((V → Bool) × (H → Nat)) V where
  legal p := R.Legal p.1 p.2
  quiet p q := R.Legal p.1 p.2 ∧ R.Legal q.1 q.2 ∧ p.1 = q.1 ∧ ∃ h, Slide h p.2 q.2
  event p v q := R.Legal p.1 p.2 ∧ R.Legal q.1 q.2 ∧ Flip v p.1 q.1 ∧ q.2 = p.2

/-- The machine is exactly the rule `A`. -/
def Ride.Realizes (R : Ride V H) (A : (V → Bool) → Prop) : Prop :=
  Exact R.play (bits A) Prod.fst

theorem exact_of (sound : ∀ s y, R.Legal s y → A s) (full : ∀ s, A s → ∃ y, R.Legal s y)
    (joined : ∀ s y z, R.Legal s y → R.Legal s z → Drift R.play (s,y) (s,z))
    (exits : ∀ s t v, A s → A t → Flip v s t → ∃ y, R.Legal s y ∧ R.Legal t y) :
    R.Realizes A where
  sound := fun {p} lp => sound p.1 p.2 lp
  still := fun h => h.2.2.1
  seen := fun h => ⟨sound _ _ h.1,sound _ _ h.2.1,h.2.2.1⟩
  full := fun {s} h => let ⟨y,hy⟩ := full s h; ⟨(s,y),hy,rfl⟩
  joined := by
    intro p q lp lq e
    obtain ⟨s,y⟩ := p
    obtain ⟨t,z⟩ := q
    have e : s = t := e
    subst e
    exact joined s y z lp lq
  exits := by
    intro s v t h
    obtain ⟨y,a,b⟩ := exits s t v h.1 h.2.1 h.2.2
    exact ⟨(s,y),(t,y),a,b,rfl,rfl,a,b,h.2.2,rfl⟩

/-- If a switch that is on blocks nothing, every change can be made. -/
theorem exits_up (mono : ∀ s t y, (∀ v, s v = true → t v = true) → R.Legal s y → R.Legal t y)
    (full : ∀ s, A s → ∃ y, R.Legal s y) (s t : V → Bool) (v : V) (as : A s) (at' : A t)
    (f : Flip v s t) : ∃ y, R.Legal s y ∧ R.Legal t y := by
  cases k : s v with
  | false =>
    obtain ⟨y,hy⟩ := full s as
    refine ⟨y,hy,mono s t y (fun w hw => ?_) hy⟩
    by_cases e : w = v
    · rw [e,k] at hw; cases hw
    · rw [f.2 w e]; exact hw
  | true =>
    obtain ⟨y,hy⟩ := full t at'
    refine ⟨y,mono t s y (fun w hw => ?_) hy,hy⟩
    by_cases e : w = v
    · rw [e]; exact k
    · rw [← f.2 w e]; exact hw

/-! ## Three hidden pieces for every number of switches -/

/-- A base with two places carries two riders with `k` places. At base 0 rider 1 needs the switch at
its place, at base 1 rider 2 does. -/
def hands (k : Nat) : Ride (Fin k) (Fin 3) where
  top h := if h = 0 then 1 else k-1
  seat _ := none
  meet h v y _ b := (h = 1 → y 0 = 0 → y 1 = v.val → b = true) ∧
    (h = 2 → y 0 = 1 → y 2 = v.val → b = true)
  touch _ _ _ _ _ := True
  pair _ _ _ _ := True

variable {k : Nat}

theorem hands_legal {s : Fin k → Bool} {a b c : Nat} : (hands k).Legal s (triple a b c) ↔
    a ≤ 1 ∧ b ≤ k-1 ∧ c ≤ k-1 ∧ (a = 0 → ∀ v : Fin k, b = v.val → s v = true) ∧
      (a = 1 → ∀ v : Fin k, c = v.val → s v = true) := by
  constructor
  · intro l
    exact ⟨l.low 0,l.low 1,l.low 2,fun h v e => (l.meet 1 v).1 rfl h e,
      fun h v e => (l.meet 2 v).2 rfl h e⟩
  · intro ⟨h0,h1,h2,h3,h4⟩
    refine ⟨?_,fun h v => ⟨fun _ e f => h3 e v f,fun _ e f => h4 e v f⟩,
      fun _ _ _ => trivial,fun _ _ _ => trivial⟩
    intro h
    match h with
    | ⟨0,_⟩ => exact h0
    | ⟨1,_⟩ => exact h1
    | ⟨2,_⟩ => exact h2

theorem triple_self (y : Fin 3 → Nat) : y = triple (y 0) (y 1) (y 2) := by
  funext h
  match h with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl

/-- A piece that is free everywhere reaches every place. -/
theorem glide [DecidableEq H] {h : H} (n : Nat) (free : ∀ x, x ≤ n → R.Legal s (put h x y)) :
    ∀ a b, a ≤ n → b ≤ n → Drift R.play (s,put h a y) (s,put h b y) := by
  have sym : ∀ {p q}, R.play.quiet p q → R.play.quiet q p :=
    fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.imp fun _ => Slide.back⟩
  have zero : ∀ a, a ≤ n → Drift R.play (s,put h a y) (s,put h 0 y) := by
    intro a
    induction a with
    | zero => intro _; exact .stop _
    | succ a ih =>
      intro le
      exact Drift.step (q := (s,put h a y)) ⟨free _ le,free a (by omega),rfl,h,put_slide (Or.inr rfl) y⟩
        (ih (by omega))
  intro a b ha hb
  exact (zero a ha).join ((zero b hb).back sym)

/-- **Three hidden pieces are enough for every number of switches.** -/
theorem hands_exact (pos : 0 < k) : (hands k).Realizes Some := by
  have tp := triple_put
  have mono : ∀ s t y, (∀ v, s v = true → t v = true) → (hands k).Legal s y →
      (hands k).Legal t y := by
    intro s t y le l
    rw [triple_self y] at l ⊢
    obtain ⟨h0,h1,h2,h3,h4⟩ := hands_legal.mp l
    exact hands_legal.mpr ⟨h0,h1,h2,fun e v f => le v (h3 e v f),fun e v f => le v (h4 e v f)⟩
  have full : ∀ s : Fin k → Bool, Some s → ∃ y, (hands k).Legal s y := by
    intro s ⟨v,hv⟩
    refine ⟨triple 0 v.val 0,hands_legal.mpr ⟨by omega,by omega,by omega,fun _ w e => ?_,
      fun h => by cases h⟩⟩
    rw [← Fin.ext e]; exact hv
  refine exact_of ?_ full ?_ (exits_up mono full)
  · intro s y l
    rw [triple_self y] at l
    obtain ⟨h0,h1,h2,h3,h4⟩ := hands_legal.mp l
    by_cases e : y 0 = 0
    · exact ⟨⟨y 1,by omega⟩,h3 e _ rfl⟩
    · exact ⟨⟨y 2,by omega⟩,h4 (by omega) _ rfl⟩
  · intro s y z ly lz
    have sym : ∀ {p q}, (hands k).play.quiet p q → (hands k).play.quiet q p :=
      fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.imp fun _ => Slide.back⟩
    obtain ⟨v,hv⟩ : Some s := by
      rw [triple_self y] at ly
      obtain ⟨h0,h1,h2,h3,h4⟩ := hands_legal.mp ly
      by_cases e : y 0 = 0
      · exact ⟨⟨y 1,by omega⟩,h3 e _ rfl⟩
      · exact ⟨⟨y 2,by omega⟩,h4 (by omega) _ rfl⟩
    have at' : ∀ w : Fin k, v.val = w.val → s w = true := fun w e => by rw [← Fin.ext e]; exact hv
    -- everything can go to the pose with base 0 and both riders at `v`
    have home : ∀ y, (hands k).Legal s y → Drift (hands k).play (s,y) (s,triple 0 v.val v.val) := by
      intro y l
      rw [triple_self y] at l ⊢
      generalize y 0 = a at l ⊢
      generalize y 1 = b at l ⊢
      generalize y 2 = c at l ⊢
      obtain ⟨h0,h1,h2,h3,h4⟩ := hands_legal.mp l
      have left : ∀ b, b ≤ k-1 → Drift (hands k).play (s,triple 1 b v.val) (s,triple 1 v.val v.val) := by
        intro b hb
        have := glide (R := hands k) (s := s) (y := triple 1 b v.val) (h := 1) (k-1) (fun x hx => by
          rw [(tp 1 b v.val x).2.1]
          exact hands_legal.mpr ⟨by omega,hx,by omega,(fun h => by cases h),fun _ => at'⟩) b v.val hb (by omega)
        rw [(tp 1 b v.val b).2.1,(tp 1 b v.val v.val).2.1] at this
        exact this
      have right : ∀ b c, b ≤ k-1 → (∀ w : Fin k, b = w.val → s w = true) → c ≤ k-1 →
          Drift (hands k).play (s,triple 0 b c) (s,triple 0 b v.val) := by
        intro b c hb on hc
        have := glide (R := hands k) (s := s) (y := triple 0 b c) (h := 2) (k-1) (fun x hx => by
          rw [(tp 0 b c x).2.2]
          exact hands_legal.mpr ⟨by omega,hb,hx,fun _ => on,fun h => by cases h⟩) c v.val hc (by omega)
        rw [(tp 0 b c c).2.2,(tp 0 b c v.val).2.2] at this
        exact this
      have change : ∀ b c, b ≤ k-1 → c ≤ k-1 → (∀ w : Fin k, b = w.val → s w = true) →
          (∀ w : Fin k, c = w.val → s w = true) →
          (hands k).play.quiet (s,triple 0 b c) (s,triple 1 b c) := by
        intro b c hb hc ob oc
        have e0 := (tp 0 b c 0).1
        have e1 := (tp 0 b c 1).1
        refine ⟨hands_legal.mpr ⟨by omega,hb,hc,fun _ => ob,fun h => by cases h⟩,
          hands_legal.mpr ⟨by omega,hb,hc,(fun h => by cases h),fun _ => oc⟩,rfl,0,?_⟩
        show Slide 0 (triple 0 b c) (triple 1 b c)
        rw [← e0,← e1,e0]
        have := put_slide (i := (0 : Fin 3)) (a := 0) (b := 1) (Or.inl rfl) (triple 0 b c)
        rw [e0] at this
        exact this
      have last := Drift.step (sym (change v.val v.val (by omega) (by omega) at' at')) (.stop _)
      by_cases e : a = 0
      · subst e
        exact (right b c h1 (h3 rfl) h2).join
          (.step (change b v.val h1 (by omega) (h3 rfl) at') ((left b h1).join last))
      · have e : a = 1 := by omega
        subst e
        -- bring rider 1 to `v`, change the base, bring rider 2 to `v`
        have up := glide (R := hands k) (s := s) (y := triple 1 b c) (h := 1) (k-1) (fun x hx => by
          rw [(tp 1 b c x).2.1]
          exact hands_legal.mpr ⟨by omega,hx,h2,(fun h => by cases h),fun _ => h4 rfl⟩) b v.val h1 (by omega)
        rw [(tp 1 b c b).2.1,(tp 1 b c v.val).2.1] at up
        exact up.join (.step (sym (change v.val c (by omega) h2 at' (h4 rfl)))
          (right v.val c (by omega) at' h2))
    exact (home y ly).join ((home z lz).back sym)

/-! ## Facts about every exact machine -/

/-- Exactly the switches of `T` can be on, if there are any. -/
theorem shown (h : R.Realizes Some) (T : V → Prop) (ne : ∃ v, T v) :
    ∃ s y, R.Legal s y ∧ (∀ e, T e → s e = true) ∧ ∀ e, ¬T e → s e = false := by
  letI : DecidablePred T := fun _ => Classical.propDecidable _
  obtain ⟨v,hv⟩ := ne
  obtain ⟨⟨s,y⟩,lp,hp⟩ := h.full (s := fun e => decide (T e)) ⟨v,decide_eq_true hv⟩
  have hp : s = fun e => decide (T e) := hp
  exact ⟨s,y,lp,fun e t => by rw [hp]; exact decide_eq_true t,
    fun e t => by rw [hp]; exact decide_eq_false t⟩

/-- Two switches never exclude each other. -/
theorem pairs (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j) (h : R.Realizes Some) {v w : V}
    (ne : v ≠ w) (a b : Bool) : R.pair v w a b := by
  obtain ⟨l,lv,lw⟩ := third v w
  obtain ⟨s,y,g,yes,no⟩ := shown h (fun e => e = l ∨ (e = v ∧ a = true) ∨ (e = w ∧ b = true))
    ⟨l,Or.inl rfl⟩
  have hv : s v = a := by
    cases a with
    | true => exact yes v (Or.inr (Or.inl ⟨rfl,rfl⟩))
    | false => exact no v (fun c => by
        rcases c with c | ⟨_,c⟩ | ⟨c,_⟩
        · exact lv c.symm
        · cases c
        · exact ne c)
  have hw : s w = b := by
    cases b with
    | true => exact yes w (Or.inr (Or.inr ⟨rfl,rfl⟩))
    | false => exact no w (fun c => by
        rcases c with c | ⟨c,_⟩ | ⟨_,c⟩
        · exact lw c.symm
        · exact ne c.symm
        · cases c)
  have := g.pair v w ne
  rw [hv,hw] at this
  exact this

/-! ## Two hidden pieces serve at most five switches -/

/-- The places of two hidden pieces as a point of the plane grid. -/
def point (y : Fin 2 → Nat) : OneKey.Pt := (Int.ofNat (y 0),Int.ofNat (y 1))

theorem point_inj {y z : Fin 2 → Nat} (h : point y = point z) : y = z := by
  have h0 : Int.ofNat (y 0) = Int.ofNat (z 0) := congrArg Prod.fst h
  have h1 : Int.ofNat (y 1) = Int.ofNat (z 1) := congrArg Prod.snd h
  funext i
  match i with
  | ⟨0,_⟩ => exact Int.ofNat.inj h0
  | ⟨1,_⟩ => exact Int.ofNat.inj h1

theorem point_step {y z : Fin 2 → Nat} {i : Fin 2} (h : Slide i y z) :
    OneKey.Near (point y) (point z) := by
  have one := h.one
  have rest := h.rest
  unfold OneKey.Near point
  match i, one, rest with
  | ⟨0,_⟩, one, rest =>
    have e : z 1 = y 1 :=
      rest 1 (fun e => absurd (congrArg Fin.val e) (show (1 : Nat) ≠ 0 by decide))
    have one : z 0 = y 0 + 1 ∨ y 0 = z 0 + 1 := one
    simp only [Int.ofNat_eq_coe]
    omega
  | ⟨1,_⟩, one, rest =>
    have e : z 0 = y 0 :=
      rest 0 (fun e => absurd (congrArg Fin.val e) (show (0 : Nat) ≠ 1 by decide))
    have one : z 1 = y 1 + 1 ∨ y 1 = z 1 + 1 := one
    simp only [Int.ofNat_eq_coe]
    omega

theorem reach_back {B : OneKey.Pt → Prop} {p q : OneKey.Pt} (r : OneKey.Reach B p q) :
    OneKey.Reach B q p := by
  induction r with
  | stop a => exact .stop a
  | @step q r f n a ih =>
    have b : B q := by cases f <;> assumption
    have n' : OneKey.Near r q := by unfold OneKey.Near at n ⊢; omega
    exact (OneKey.Reach.step (.stop a) n' b).trans ih

/-- The points that are legal with at most the switches `i` and `j` on. -/
def Zone (R : Ride V (Fin 2)) (i j : V) (p : OneKey.Pt) : Prop :=
  ∃ s y, R.Legal s y ∧ (∀ e, s e = true → e = i ∨ e = j) ∧ p = point y

theorem drift_zone {R : Ride V (Fin 2)} {i j : V} {p q : (V → Bool) × (Fin 2 → Nat)}
    (d : Drift R.play p q) (lp : R.Legal p.1 p.2) (few : ∀ e, p.1 e = true → e = i ∨ e = j) :
    OneKey.Reach (Zone R i j) (point p.2) (point q.2) := by
  induction d with
  | stop p => exact .stop ⟨p.1,p.2,lp,few,rfl⟩
  | @step p q r h _ ih =>
    obtain ⟨_,lq,e,i',m⟩ := h
    have few' : ∀ e, q.1 e = true → e = i ∨ e = j := fun x hx => few x (by rw [e]; exact hx)
    exact (OneKey.Reach.step (.stop ⟨p.1,p.2,lp,few,rfl⟩) (point_step m)
      ⟨q.1,q.2,lq,few',rfl⟩).trans (ih lq few')

/-- From `only i` to `i and j` inside the zone. -/
theorem zone_half {R : Ride V (Fin 2)} (h : R.Realizes Some) {i j a b : V} (ij : i ≠ j)
    (ha : a = i ∨ a = j) (hb : b = i ∨ b = j) (ab : a ≠ b)
    {s t : V → Bool} {y z : Fin 2 → Nat} (ls : R.Legal s y) (lt : R.Legal t z)
    (hs : ∀ e, s e = true ↔ e = a) (ht : ∀ e, t e = true ↔ e = i ∨ e = j) :
    OneKey.Reach (Zone R i j) (point y) (point z) := by
  have cover : ∀ e, e = i ∨ e = j → e = a ∨ e = b := by
    intro e he
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases he with he | he <;> subst ha <;>
      subst he <;> first | exact Or.inl rfl | exact Or.inr hb.symm | exact (ab hb.symm).elim
  have f : Flip b s t := by
    refine ⟨?_,?_⟩
    · have h1 : t b = true := (ht b).mpr hb
      have h2 : s b ≠ true := fun e => ab ((hs b).mp e).symm
      rw [h1]; exact fun e => h2 e.symm
    · intro w ne
      by_cases e : w = a
      · rw [(hs w).mpr e,(ht w).mpr (e ▸ ha)]
      · have h1 : s w ≠ true := fun c => e ((hs w).mp c)
        have h2 : t w ≠ true := fun c => (cover w ((ht w).mp c)).elim e ne
        rw [Bool.eq_false_iff.mpr h1,Bool.eq_false_iff.mpr h2]
  obtain ⟨p,q,lp,lq,hp,hq,_,_,_,same⟩ :=
    h.exits (s := s) (l := b) (t := t) ⟨h.sound (p := (s,y)) ls,h.sound (p := (t,z)) lt,f⟩
  have hp : p.1 = s := hp
  have hq : q.1 = t := hq
  have d1 := drift_zone (i := i) (j := j) (h.joined (p := (s,y)) (q := p) ls lp hp.symm) ls
    (fun e he => by rw [(hs e).mp he]; exact ha)
  have d2 := drift_zone (i := i) (j := j) (h.joined (p := q) (q := (t,z)) lq lt hq) lq
    (fun e he => (ht e).mp (by rw [← hq]; exact he))
  rw [same] at d2
  exact d1.trans d2

/-- **Five switches besides the seat are too many for two hidden pieces.** Both pieces sit, directly
or one on the other, on the same switch `c`, or `c` is absent. Each rule may see both hidden places. -/
theorem no_five {R : Ride V (Fin 2)} (h : R.Realizes Some) (same : R.seat 0 = R.seat 1)
    (f : Fin 5 → V) (inj : ∀ i j, f i = f j → i = j) (off : ∀ i, R.seat 0 ≠ some (f i)) : False := by
  have third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j := by
    intro i j
    apply Classical.byContradiction
    intro n
    have all : ∀ x : Fin 5, f x = i ∨ f x = j := by
      intro x
      apply Classical.byContradiction
      intro c
      exact n ⟨f x,fun e => c (Or.inl e),fun e => c (Or.inr e)⟩
    have d : ∀ {x y : Fin 5}, x ≠ y → f x ≠ f y := fun ne e => ne (inj _ _ e)
    have h0 := all 0
    have h1 := all 1
    have h2 := all 2
    have d1 := @d 0 1 (by decide)
    have d2 := @d 0 2 (by decide)
    have d3 := @d 1 2 (by decide)
    rcases h0 with a | a <;> rcases h1 with b | b <;> rcases h2 with c | c <;>
      first | exact d1 (a.trans b.symm) | exact d2 (a.trans c.symm) | exact d3 (b.trans c.symm)
  have pick : ∀ i : Fin 5, ∃ y, ∃ s, R.Legal s y ∧ ∀ e, s e = true ↔ e = f i := by
    intro i
    obtain ⟨s,y,l,yes,no⟩ := shown h (· = f i) ⟨_,rfl⟩
    refine ⟨y,s,l,fun e => ⟨fun he => ?_,yes e⟩⟩
    apply Classical.byContradiction
    intro c
    rw [no e c] at he; cases he
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice pick
  refine OneKey.no_drawing (fun i => point (y i)) (fun i j => Zone R (f i) (f j)) ?_ ?_
  · intro i j lt
    have ne : f i ≠ f j := fun e => absurd (inj _ _ e) (Fin.ne_of_lt lt)
    obtain ⟨s,ls,hs⟩ := hy i
    obtain ⟨t,lt',ht⟩ := hy j
    obtain ⟨r,z,lr,yes,no⟩ := shown h (fun e => e = f i ∨ e = f j) ⟨_,Or.inl rfl⟩
    have hr : ∀ e, r e = true ↔ e = f i ∨ e = f j := by
      refine fun e => ⟨fun he => ?_,yes e⟩
      apply Classical.byContradiction
      intro c
      rw [no e c] at he; cases he
    have a := zone_half h ne (Or.inl rfl) (Or.inr rfl) ne ls lr hs hr
    have b := zone_half h ne (Or.inr rfl) (Or.inl rfl) (Ne.symm ne) lt' lr ht hr
    exact a.trans (reach_back b)
  · intro i j k l _ _ ik il jk jl p hp hq
    obtain ⟨s,y,ls,fs,es⟩ := hp
    obtain ⟨t,z,lt,ft,et⟩ := hq
    have e : y = z := point_inj (es.symm.trans et)
    subst e
    have apart : ∀ e, s e = true → t e = true → False := by
      intro e a b
      rcases fs e a with a | a <;> rcases ft e b with b | b
      · exact ik (inj _ _ (a.symm.trans b))
      · exact il (inj _ _ (a.symm.trans b))
      · exact jk (inj _ _ (a.symm.trans b))
      · exact jl (inj _ _ (a.symm.trans b))
    -- the seat is off in both poses
    have down : ∀ (s : V → Bool) i j, (∀ e, s e = true → e = f i ∨ e = f j) → ∀ h, R.up s h = false := by
      intro s i j fs h
      have seat : R.seat h = R.seat 0 := by
        match h with
        | ⟨0,_⟩ => rfl
        | ⟨1,_⟩ => exact same.symm
      unfold Ride.up
      rw [seat]
      cases c : R.seat 0 with
      | none => rfl
      | some v =>
        apply Bool.eq_false_iff.mpr
        intro on
        rcases fs v on with e | e
        · exact off i (by rw [c,e])
        · exact off j (by rw [c,e])
    have us := down s i j fs
    have ut := down t k l ft
    have uo := down (fun _ => false) i j (fun _ h => by cases h)
    have all : R.Legal (fun _ => false) y := by
      refine ⟨ls.low,?_,?_,fun v w ne => pairs third h ne _ _⟩
      · intro g v
        rw [uo g]
        by_cases c : s v = true
        · have d : t v = false := Bool.eq_false_iff.mpr fun d => apart v c d
          have := lt.meet g v
          rw [ut g,d] at this; exact this
        · have := ls.meet g v
          rw [us g,Bool.eq_false_iff.mpr c] at this; exact this
      · intro g g' ne
        have := ls.touch g g' ne
        rw [us g,us g'] at this
        rw [uo g,uo g']; exact this
    obtain ⟨v,hv⟩ := h.sound (p := (fun _ => false,y)) all
    cases hv

/-! ## Riding on switches: two fifths -/

/-- The rules of a piece see its own place only, not the places of other hidden pieces. So no hidden
piece rides on another. -/
structure Flat (R : Ride V H) : Prop where
  meet : ∀ h v y z c b, y h = z h → R.meet h v y c b → R.meet h v z c b
  touch : ∀ h g y z c d, y h = z h → y g = z g → R.touch h g y c d → R.touch h g z c d

/-- The switches that carry nothing. -/
def Plain (R : Ride V H) : Type := {v : V // ∀ h, R.seat h ≠ some v}

/-- The machine that remains when every switch that carries something is held off. All its rules are
rules for pairs on fixed tracks. -/
def rails (R : Ride V H) : PairGates.Machine (Plain R ⊕ H) where
  top
    | .inl _ => 1
    | .inr h => R.top h
  ok
    | .inr h, .inl v => fun x a => R.meet h v.1 (fun _ => x) false (decide (a = 1)) ∧
        ∀ c g, R.seat g = some c → R.meet h c (fun _ => x) false false
    | .inr h, .inr g => fun x y => ∀ z : H → Nat, z h = x → z g = y → R.touch h g z false false
    | _, _ => fun _ _ => True

def lamp (_ : Plain R) (a : Nat) : Bool := decide (a = 1)

/-- A setting of the plain switches with all seats off. -/
noncomputable def wide (R : Ride V H) (s : Plain R → Bool) (v : V) : Bool :=
  letI := Classical.propDecidable (∀ h, R.seat h ≠ some v)
  if h : ∀ h, R.seat h ≠ some v then s ⟨v,h⟩ else false

theorem wide_plain (s : Plain R → Bool) (v : Plain R) : wide R s v.1 = s v := by
  unfold wide; rw [dif_pos v.2]; rfl

theorem wide_seat (s : Plain R → Bool) {v : V} {h : H} (e : R.seat h = some v) :
    wide R s v = false := by
  unfold wide; rw [dif_neg (fun n => n h e)]

theorem wide_up (s : Plain R → Bool) (h : H) : R.up (wide R s) h = false := by
  unfold Ride.up
  cases e : R.seat h with
  | none => rfl
  | some v => exact wide_seat s e

/-- A pose of the smaller machine. -/
def stand (s : Plain R → Bool) (y : H → Nat) : Plain R ⊕ H → Nat
  | .inl v => if s v = true then 1 else 0
  | .inr h => y h

theorem stand_lamp (s : Plain R → Bool) (v : Plain R) (y : H → Nat) :
    decide (stand s y (.inl v) = 1) = s v := by
  show decide ((if s v = true then 1 else 0) = 1) = s v
  by_cases h : s v = true
  · exact (decide_eq_true (if_pos h)).trans h.symm
  · have : ¬(if s v = true then 1 else 0) = 1 := by rw [if_neg h]; decide
    exact (decide_eq_false this).trans (Bool.eq_false_iff.mpr h).symm

theorem stand_read (s : Plain R → Bool) (y : H → Nat) :
    (switches H lamp).read (stand s y) = s := funext fun v => stand_lamp s v y

theorem stand_self {p : Plain R ⊕ H → Nat} (l : (rails R).Legal p) :
    p = stand ((switches H lamp).read p) (fun h => p (.inr h)) := by
  funext i
  cases i with
  | inr h => rfl
  | inl v =>
    have le : p (.inl v) ≤ 1 := l.low (.inl v)
    show p (.inl v) = if decide (p (.inl v) = 1) = true then 1 else 0
    by_cases e : p (.inl v) = 1
    · rw [if_pos (decide_eq_true e)]; exact e
    · rw [if_neg (by rw [decide_eq_false e]; decide)]; omega

theorem rails_legal (flat : Flat R) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : R.Realizes Some) (v0 : Plain R) {s : Plain R → Bool} {y : H → Nat} :
    (rails R).Legal (stand s y) ↔ R.Legal (wide R s) y := by
  constructor
  · intro l
    refine ⟨fun h => l.low (.inr h),?_,?_,fun v w ne => pairs third h ne _ _⟩
    · intro g v
      rw [wide_up]
      by_cases c : ∀ h, R.seat h ≠ some v
      · have := (l.fit (.inr g) (.inl ⟨v,c⟩) (fun e => by cases e)).1
        rw [stand_lamp] at this
        rw [show wide R s v = s ⟨v,c⟩ from wide_plain s ⟨v,c⟩]
        exact flat.meet g v (fun _ => y g) y _ _ rfl this
      · obtain ⟨g',hg⟩ : ∃ g', R.seat g' = some v := by
          apply Classical.byContradiction
          intro n; exact c fun g' e => n ⟨g',e⟩
        rw [wide_seat s hg]
        exact flat.meet g v (fun _ => y g) y _ _ rfl
          ((l.fit (.inr g) (.inl v0) (fun e => by cases e)).2 v g' hg)
    · intro g g' ne
      rw [wide_up,wide_up]
      exact l.fit (.inr g) (.inr g') (fun e => ne (Sum.inr.inj e)) y rfl rfl
  · intro l
    refine ⟨?_,?_⟩
    · intro i
      cases i with
      | inl v => show (if s v = true then 1 else 0) ≤ 1; split <;> omega
      | inr g => exact l.low g
    · intro i j ne
      cases i with
      | inl v => cases j <;> trivial
      | inr g => cases j with
        | inl v =>
          refine ⟨?_,?_⟩
          · show R.meet g v.1 (fun _ => y g) false (decide (stand s y (.inl v) = 1))
            have := l.meet g v.1
            rw [wide_up,wide_plain] at this
            rw [stand_lamp]
            exact flat.meet g v.1 y _ _ _ rfl this
          · intro c g' e
            have := l.meet g c
            rw [wide_up,wide_seat s e] at this
            exact flat.meet g c y _ _ _ rfl this
        | inr g' =>
          intro z e e'
          have := l.touch g g' (fun c => ne (by rw [c]))
          rw [wide_up,wide_up] at this
          exact flat.touch g g' y z _ _ e.symm e'.symm this

theorem wide_some {s : Plain R → Bool} : Some (wide R s) ↔ Some s := by
  constructor
  · intro ⟨v,hv⟩
    by_cases c : ∀ h, R.seat h ≠ some v
    · exact ⟨⟨v,c⟩,by rw [← wide_plain s ⟨v,c⟩]; exact hv⟩
    · unfold wide at hv; rw [dif_neg c] at hv; cases hv
  · intro ⟨v,hv⟩; exact ⟨v.1,by rw [wide_plain]; exact hv⟩

/-- Holding the seats off leaves an exact machine with hidden pieces on rails. -/
theorem rails_exact (flat : Flat R) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : R.Realizes Some) (v0 : Plain R) : PairGates.Realizes (rails R) (switches H lamp) Some := by
  have legal := fun (s : Plain R → Bool) (y : H → Nat) => rails_legal (s := s) (y := y) flat third h v0
  have drift : ∀ (s : Plain R → Bool) {p q : (V → Bool) × (H → Nat)}, Drift R.play p q →
      R.Legal p.1 p.2 → p.1 = wide R s →
      Drift ((rails R).play (switches H lamp)) (stand s p.2) (stand s q.2) := by
    intro s p q d
    induction d with
    | stop => intro _ _; exact .stop _
    | @step p q r k _ ih =>
      intro lp e
      obtain ⟨_,lq,same,g,m⟩ := k
      have e' : q.1 = wide R s := same.symm.trans e
      refine .step ⟨(legal s p.2).mpr (e ▸ lp),(legal s q.2).mpr (e' ▸ lq),⟨.inr g,m.one,?_⟩,?_⟩
        (ih lq e')
      · intro j ne
        cases j with
        | inl v => rfl
        | inr g' => exact m.rest g' (fun c => ne (by rw [c]))
      · rw [stand_read,stand_read]
  refine PairGates.realizes ?_ ?_ ?_ ?_
  · intro p lp
    rw [stand_self lp] at lp
    exact wide_some.mp (h.sound (p := (_,_)) ((legal _ _).mp lp))
  · intro s hs
    obtain ⟨⟨s',y⟩,l,e⟩ := h.full (s := wide R s) (wide_some.mpr hs)
    have e : s' = wide R s := e
    subst e
    exact ⟨stand s y,(legal s y).mpr l,stand_read s y⟩
  · intro p q lp lq e
    have ep := stand_self lp
    have eq := stand_self lq
    rw [← e] at eq
    rw [ep] at lp
    rw [eq] at lq
    have a := (legal _ _).mp lp
    have b := (legal _ _).mp lq
    have := drift _ (h.joined (p := (_,_)) (q := (_,_)) a b rfl) a rfl
    rw [ep,eq]
    exact this
  · intro s t v hs ht f
    have g : Flip v.1 (wide R s) (wide R t) := by
      refine ⟨by rw [wide_plain,wide_plain]; exact f.1,fun w ne => ?_⟩
      by_cases c : ∀ h, R.seat h ≠ some w
      · rw [show wide R t w = t ⟨w,c⟩ from wide_plain t ⟨w,c⟩,
          show wide R s w = s ⟨w,c⟩ from wide_plain s ⟨w,c⟩]
        exact f.2 ⟨w,c⟩ (fun e => ne (congrArg Subtype.val e))
      · unfold wide; rw [dif_neg c,dif_neg c]
    obtain ⟨⟨s',y⟩,⟨t',z⟩,lp,lq,hp,hq,_,_,_,same⟩ :=
      h.exits (s := wide R s) (l := v.1) (t := wide R t) ⟨wide_some.mpr hs,wide_some.mpr ht,g⟩
    have hp : s' = wide R s := hp
    have hq : t' = wide R t := hq
    have same : z = y := same
    subst hp; subst hq; subst same
    refine ⟨stand s z,stand t z,(legal s z).mpr lp,(legal t z).mpr lq,stand_read s z,stand_read t z,?_,?_⟩
    · show (if t v = true then 1 else 0) = (if s v = true then 1 else 0) + 1 ∨
        (if s v = true then 1 else 0) = (if t v = true then 1 else 0) + 1
      have := f.1
      cases a : s v <;> cases b : t v <;> rw [a,b] at this <;> first | exact (this rfl).elim | simp
    · intro j ne
      cases j with
      | inr g => rfl
      | inl w =>
        show (if t w = true then 1 else 0) = if s w = true then 1 else 0
        rw [f.2 w (fun e => ne (by rw [e]; rfl))]

/-- The count for the switches that carry nothing. -/
theorem flat_count {k m : Nat} (third : ∀ i j : Fin k, ∃ l, l ≠ i ∧ l ≠ j) (R : Ride (Fin k) (Fin m))
    (flat : Flat R) (h : R.Realizes Some) (free : List (Fin k)) (once : free.Nodup)
    (isfree : ∀ v, v ∈ free → ∀ h, R.seat h ≠ some v) (big : 3 ≤ free.length) :
    2*free.length ≤ 3*m := by
  let plain : List (Plain R) := free.pmap Subtype.mk isfree
  have len : plain.length = free.length := List.length_pmap
  have nd : plain.Nodup := by
    exact List.Pairwise.pmap once _ fun _ _ _ _ ne e => ne (congrArg Subtype.val e)
  have third' : ∀ i j : Plain R, ∃ l, l ≠ i ∧ l ≠ j := by
    intro i j
    apply Classical.byContradiction
    intro n
    have := length_le_of_nodup plain [i,j] nd (by
      intro x _
      apply Classical.byContradiction
      intro c
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at c
      exact n ⟨x,c.1,c.2⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  have v0 : Plain R := by
    cases e : plain with
    | nil => rw [e] at len; simp only [List.length_nil] at len; omega
    | cons v _ => exact v
  have := (exact_frame (M := rails R) (fun _ => Nat.le_refl 1) third'
    (rails_exact flat third h v0)).count third' plain nd (every m) mem_every
  rw [len,every_length] at this
  omega

/-- **Two hidden pieces for every five switches.** Let hidden pieces slide on the room or on
switches, in any direction, so that a rule may see the place of a piece, of its carrier and of one
more part. If the machine is exact for "at least one of `k` switches is on" and `k` is at least
four, then `2k ≤ 5m`. -/
theorem two_fifths {k m : Nat} (four : 4 ≤ k) (R : Ride (Fin k) (Fin m)) (flat : Flat R)
    (h : R.Realizes Some) : 2*k ≤ 5*m := by
  have third : ∀ i j : Fin k, ∃ l, l ≠ i ∧ l ≠ j := by
    intro i j
    by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨⟨0,by omega⟩,fun e => a.1 (by rw [← e]),fun e => a.2 (by rw [← e])⟩
    by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
    · exact ⟨⟨1,by omega⟩,fun e => b.1 (by rw [← e]),fun e => b.2 (by rw [← e])⟩
    · refine ⟨⟨2,by omega⟩,fun e => ?_,fun e => ?_⟩
      · have : i.val = 2 := by rw [← e]
        omega
      · have : j.val = 2 := by rw [← e]
        omega
  letI : DecidablePred fun v : Fin k => ∀ h, R.seat h ≠ some v := fun _ => Classical.propDecidable _
  let free := (every k).filter fun v => decide (∀ h, R.seat h ≠ some v)
  have isfree : ∀ v, v ∈ free → ∀ h, R.seat h ≠ some v := fun v hv =>
    of_decide_eq_true (List.mem_filter.mp hv).2
  have count : k ≤ free.length + m := by
    have := length_le_of_nodup (every k) (free ++ (every m).filterMap R.seat) (every_once k) (by
      intro v _
      rw [List.mem_append]
      by_cases c : ∀ h, R.seat h ≠ some v
      · exact Or.inl (List.mem_filter.mpr ⟨mem_every v,decide_eq_true c⟩)
      · refine Or.inr (List.mem_filterMap.mpr ?_)
        apply Classical.byContradiction
        intro n
        exact c fun g e => n ⟨g,mem_every g,e⟩)
    rw [every_length,List.length_append] at this
    have le := List.length_filterMap_le R.seat (every m)
    rw [every_length] at le
    omega
  by_cases small : free.length ≤ 2
  · omega
  have := flat_count third R flat h free ((every_once k).filter _) isfree (by omega)
  omega

/-! ## The machine with two fifths -/

/-- The first `m+m/2` switches and the pieces form the two teams of `arms`. Each further switch
carries one piece, and while it is on this piece may stand at its top place N. -/
def crew (k m : Nat) : Ride (Fin k) (Fin m) where
  top b := peak m b.val
  seat b := if h : m + m/2 + b.val < k then some ⟨m + m/2 + b.val,h⟩ else none
  meet b v y c x := (v.val = b.val → y b = peak m b.val → c = true ∨ x = true) ∧
    (v.val = m + b.val/2 → v.val < m + m/2 → y b = 0 → x = true) ∧
    (y b = 0 → m + b.val/2 < m + m/2)
  touch b c y _ _ := (b.val%2 ≠ c.val%2 → y b = 1 → y c ≠ 1) ∧
    (b.val%2 = c.val%2 → y b + (2 - b.val/2) = 4 →
      (c.val/2 = b.val/2+1 → y c + (2 - c.val/2) ≠ 3) ∧ (c.val/2 = b.val/2+2 → y c ≠ 2))
  pair _ _ _ _ := True

theorem crew_flat (k m : Nat) : Flat (crew k m) where
  meet h v y z c b e l := by
    show (v.val = h.val → z h = peak m h.val → c = true ∨ b = true) ∧ _ ∧ _
    rw [← e]; exact l
  touch h g y z c d e f l := by
    show (h.val%2 ≠ g.val%2 → z h = 1 → z g ≠ 1) ∧ _
    rw [← e,← f]; exact l

section
variable {k m : Nat}

/-- The teams see whether a switch or the carrier that stands in for it is on. -/
def mix (le : m + m/2 ≤ k) (s : Fin k → Bool) (v : Fin (m + m/2)) : Bool :=
  s ⟨v.val,by omega⟩ || (if h : v.val < m ∧ m + m/2 + v.val < k then s ⟨m + m/2 + v.val,h.2⟩ else false)

theorem mix_low {le : m + m/2 ≤ k} {s : Fin k → Bool} {v : Fin (m + m/2)}
    (h : s ⟨v.val,by omega⟩ = true) : mix le s v = true := by unfold mix; rw [h]; rfl

theorem mix_high {le : m + m/2 ≤ k} {s : Fin k → Bool} {v : Fin (m + m/2)} (a : v.val < m)
    (b : m + m/2 + v.val < k) (h : s ⟨m + m/2 + v.val,b⟩ = true) : mix le s v = true := by
  unfold mix; rw [dif_pos ⟨a,b⟩,h,Bool.or_true]

theorem mix_cases {le : m + m/2 ≤ k} {s : Fin k → Bool} {v : Fin (m + m/2)}
    (h : mix le s v = true) : s ⟨v.val,by omega⟩ = true ∨
      ∃ (_ : v.val < m) (b : m + m/2 + v.val < k), s ⟨m + m/2 + v.val,b⟩ = true := by
  unfold mix at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact Or.inl h
  · by_cases c : v.val < m ∧ m + m/2 + v.val < k
    · rw [dif_pos c] at h; exact Or.inr ⟨c.1,c.2,h⟩
    · rw [dif_neg c] at h; cases h

theorem mix_some {le : m + m/2 ≤ k} (ge : k ≤ m + m/2 + m) {s : Fin k → Bool} :
    Some (mix le s) ↔ Some s := by
  constructor
  · intro ⟨v,hv⟩
    rcases mix_cases hv with h | ⟨_,_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  · intro ⟨v,hv⟩
    by_cases c : v.val < m + m/2
    · exact ⟨⟨v.val,c⟩,mix_low hv⟩
    · refine ⟨⟨v.val - (m + m/2),by omega⟩,mix_high (by show v.val - (m+m/2) < m; omega)
        (by show m + m/2 + (v.val - (m+m/2)) < k; omega) ?_⟩
      have e : (⟨m + m/2 + (v.val - (m + m/2)),by omega⟩ : Fin k) = v := Fin.ext (by
        show m + m/2 + (v.val - (m+m/2)) = v.val; omega)
      show s ⟨m + m/2 + (v.val - (m + m/2)),_⟩ = true
      rw [e]; exact hv

/-- A pose of the two teams. -/
def posed (s : Fin (m + m/2) → Bool) (y : Fin m → Nat) : Fin (m + m/2) ⊕ Fin m → Nat
  | .inl v => if s v = true then 1 else 0
  | .inr b => y b

theorem posed_read (s : Fin (m + m/2) → Bool) (y : Fin m → Nat) :
    (lights (m + m/2) m).read (posed s y) = s := by
  funext v
  show decide ((if s v = true then 1 else 0) = 1) = s v
  by_cases h : s v = true
  · exact (decide_eq_true (if_pos h)).trans h.symm
  · have : ¬(if s v = true then 1 else 0) = 1 := by rw [if_neg h]; decide
    exact (decide_eq_false this).trans (Bool.eq_false_iff.mpr h).symm

theorem posed_self {p : Fin (m + m/2) ⊕ Fin m → Nat} (l : (arms (m + m/2) m).Legal p)
    {s : Fin (m + m/2) → Bool} (e : (lights (m + m/2) m).read p = s) :
    p = posed s (fun b => p (.inr b)) := by
  funext i
  cases i with
  | inr b => rfl
  | inl v =>
    have le : p (.inl v) ≤ 1 := l.low (.inl v)
    have hv : decide (p (.inl v) = 1) = s v := congrFun e v
    show p (.inl v) = if s v = true then 1 else 0
    by_cases c : p (.inl v) = 1
    · rw [if_pos (hv.symm.trans (decide_eq_true c))]; exact c
    · rw [if_neg (by rw [← hv,decide_eq_false c]; decide)]; omega

theorem crew_up {s : Fin k → Bool} {b : Fin m} : (crew k m).up s b = true ↔
    ∃ h : m + m/2 + b.val < k, s ⟨m + m/2 + b.val,h⟩ = true := by
  by_cases c : m + m/2 + b.val < k
  · have seat : (crew k m).seat b = some ⟨m + m/2 + b.val,c⟩ := dif_pos c
    have e : (crew k m).up s b = s ⟨m + m/2 + b.val,c⟩ := by unfold Ride.up; rw [seat]
    rw [e]; exact ⟨fun h => ⟨c,h⟩,fun h => h.2⟩
  · have seat : (crew k m).seat b = none := dif_neg c
    have e : (crew k m).up s b = false := by unfold Ride.up; rw [seat]
    rw [e]; exact ⟨(fun h => by cases h),fun h => absurd h.1 c⟩

theorem crew_legal (le : m + m/2 ≤ k) {s : Fin k → Bool} {y : Fin m → Nat} :
    (crew k m).Legal s y ↔ (arms (m + m/2) m).Legal (posed (mix le s) y) := by
  constructor
  · intro l
    refine ⟨?_,?_⟩
    · intro i
      cases i with
      | inl v => show (if mix le s v = true then 1 else 0) ≤ 1; split <;> omega
      | inr b => exact l.low b
    · intro i j ne
      cases i with
      | inl v => cases j with
        | inl w => trivial
        | inr b =>
          have h := l.meet b ⟨v.val,by omega⟩
          refine ⟨h.2.2,fun a => ?_⟩
          have a : (if mix le s v = true then 1 else 0) = 0 := a
          have off : mix le s v ≠ true := fun c => by rw [if_pos c] at a; cases a
          refine ⟨fun e x => ?_,fun e x => ?_⟩
          · rcases h.1 e x with c | c
            · obtain ⟨lt,on⟩ := crew_up.mp c
              have same : (⟨m + m/2 + v.val,by omega⟩ : Fin k) = ⟨m + m/2 + b.val,lt⟩ :=
                Fin.ext (by show m + m/2 + v.val = m + m/2 + b.val; omega)
              exact off (mix_high (by omega) (by omega) (by rw [same]; exact on))
            · exact off (mix_low c)
          · exact off (mix_low (h.2.1 e v.isLt x))
      | inr b => cases j with
        | inl v => trivial
        | inr c => exact l.touch b c (fun e => ne (by rw [e]))
  · intro l
    have at' : ∀ v b, _ := fun v b => l.fit (.inl v) (.inr b) (fun e => by cases e)
    have on : ∀ v : Fin (m + m/2), mix le s v ≠ true → posed (m := m) (mix le s) y (.inl v) = 0 :=
      fun v c => if_neg c
    refine ⟨fun b => l.low (.inr b),fun b v => ⟨?_,?_,?_⟩,?_,fun _ _ _ => trivial⟩
    · intro e x
      apply Classical.byContradiction
      intro n
      have off : mix le s ⟨b.val,by omega⟩ ≠ true := by
        intro c
        rcases mix_cases c with c | ⟨_,lt,c⟩
        · have e' : v = ⟨b.val,by omega⟩ := Fin.ext e
          exact n (Or.inr (by rw [e']; exact c))
        · exact n (Or.inl (crew_up.mpr ⟨lt,c⟩))
      exact ((at' ⟨b.val,by omega⟩ b).2 (on _ off)).1 rfl x
    · intro e lt x
      apply Classical.byContradiction
      intro n
      have off : mix le s ⟨v.val,lt⟩ ≠ true := by
        intro c
        rcases mix_cases c with c | ⟨c,_,_⟩
        · exact n c
        · have c : v.val < m := c
          omega
      exact ((at' ⟨v.val,lt⟩ b).2 (on _ off)).2 e x
    · exact (at' ⟨b.val,by omega⟩ b).1
    · intro b c ne
      exact l.fit (.inr b) (.inr c) (fun e => ne (Sum.inr.inj e))

/-- **The machine is exact** for `k` switches whenever `m` is at least two and `k` lies between
`m+m/2` and `2m+m/2`. -/
theorem crew_exact (two : 2 ≤ m) (le : m + m/2 ≤ k) (ge : k ≤ m + m/2 + m) :
    (crew k m).Realizes Some := by
  have base : PairGates.Realizes (arms (m + m/2) m) (lights (m + m/2) m) Some :=
    arms_exact two (by omega) (by omega)
  have mono : ∀ s t y, (∀ v, s v = true → t v = true) → (crew k m).Legal s y →
      (crew k m).Legal t y := by
    intro s t y up l
    refine ⟨l.low,fun b v => ?_,l.touch,l.pair⟩
    have h := l.meet b v
    refine ⟨fun e x => (h.1 e x).elim (fun c => Or.inl ?_) fun c => Or.inr (up v c),
      fun e lt x => up v (h.2.1 e lt x),h.2.2⟩
    obtain ⟨lt,on⟩ := crew_up.mp c
    exact crew_up.mpr ⟨lt,up _ on⟩
  have full : ∀ s : Fin k → Bool, Some s → ∃ y, (crew k m).Legal s y := by
    intro s hs
    obtain ⟨p,lp,hp⟩ := base.full (s := mix le s) ((mix_some ge).mpr hs)
    have lp : (arms (m + m/2) m).Legal p := lp
    rw [posed_self lp hp] at lp
    exact ⟨_,(crew_legal le).mpr lp⟩
  refine exact_of ?_ full ?_ (exits_up mono full)
  · intro s y l
    have := base.sound (p := posed (mix le s) y) ((crew_legal le).mp l)
    have this : Some ((lights (m + m/2) m).read (posed (mix le s) y)) := this
    rw [posed_read] at this
    exact (mix_some ge).mp this
  · intro s y z ly lz
    have move : ∀ {p q}, Drift ((arms (m + m/2) m).play (lights (m + m/2) m)) p q →
        (arms (m + m/2) m).Legal p → (lights (m + m/2) m).read p = mix le s →
        Drift (crew k m).play (s,fun b => p (.inr b)) (s,fun b => q (.inr b)) := by
      intro p q d
      induction d with
      | stop => intro _ _; exact .stop _
      | @step p q r h _ ih =>
        intro lp e
        obtain ⟨_,lq,⟨i,sl⟩,same⟩ := h
        have e' := same.symm.trans e
        have a := posed_self lp e
        have b := posed_self lq e'
        refine Drift.step (q := (s,fun b => q (.inr b)))
          ⟨(crew_legal le).mpr (a ▸ lp),(crew_legal le).mpr (b ▸ lq),rfl,?_⟩ (ih lq e')
        cases i with
        | inl v =>
          exfalso
          have one := sl.one
          have h1 := congrFun a (.inl v)
          have h2 := congrFun b (.inl v)
          have h3 : p (.inl v) = q (.inl v) := h1.trans h2.symm
          omega
        | inr b => exact ⟨b,sl.one,fun c ne => sl.rest (.inr c) (fun x => ne (Sum.inr.inj x))⟩
    have l1 := (crew_legal le).mp ly
    have l2 := (crew_legal le).mp lz
    exact move (base.joined (p := posed (mix le s) y) (q := posed (mix le s) z) l1 l2
      ((posed_read _ _).trans (posed_read _ _).symm)) l1 (posed_read _ _)

end

/-! ## Hidden pieces on hidden pieces -/

/-- `e` is the piece `h` itself or lies below it. -/
inductive Under (on : H → Option H) : H → H → Prop where
  | self (h) : Under on h h
  | next {h g e} : on h = some g → Under on g e → Under on h e

/-- Every hidden piece sits on the room, on a switch or on one other hidden piece, and never on
itself through others. A rule of a piece sees its own place, the places of the pieces below it and
whether the switch at the bottom is on. -/
def Stacked (R : Ride V H) : Prop := ∃ (on : H → Option H) (rank : H → Nat),
  (∀ h g, on h = some g → rank g < rank h ∧ R.seat h = R.seat g) ∧
  (∀ h v y z c b, (∀ e, Under on h e → y e = z e) → R.meet h v y c b → R.meet h v z c b) ∧
  ∀ h g y z c d, (∀ e, Under on h e ∨ Under on g e → y e = z e) →
    R.touch h g y c d → R.touch h g z c d

theorem Flat.stacked (f : Flat R) : Stacked R :=
  ⟨fun _ => none,fun _ => 0,(fun _ _ e => by cases e),
    fun h v y z c b e => f.meet h v y z c b (e h (.self h)),
    fun h g y z c d e => f.touch h g y z c d (e h (Or.inl (.self h))) (e g (Or.inr (.self g)))⟩

theorem flat_one (R : Ride V (Fin 1)) : Flat R where
  meet h v y z c b e l := by
    have : y = z := funext fun g => by rw [Subsingleton.elim g h]; exact e
    rw [← this]; exact l
  touch h g y z c d e _ l := by
    have : y = z := funext fun g => by rw [Subsingleton.elim g h]; exact e
    rw [← this]; exact l

theorem third_switch {k : Nat} (three : 3 ≤ k) (i j : Fin k) : ∃ l, l ≠ i ∧ l ≠ j := by
  by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩,fun e => a.1 (by rw [← e]),fun e => a.2 (by rw [← e])⟩
  by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩,fun e => b.1 (by rw [← e]),fun e => b.2 (by rw [← e])⟩
  · refine ⟨⟨2,by omega⟩,fun e => ?_,fun e => ?_⟩
    · have : i.val = 2 := by rw [← e]
      omega
    · have : j.val = 2 := by rw [← e]
      omega

/-- Switches alone never do it. -/
theorem some_piece {k : Nat} (three : 3 ≤ k) (R : Ride (Fin k) (Fin 0)) : ¬R.Realizes Some := by
  intro h
  have l : R.Legal (fun _ => false) (fun i => i.elim0) :=
    ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun v w ne => pairs (third_switch three) h ne _ _⟩
  obtain ⟨v,hv⟩ := h.sound (p := (fun _ => false,fun i => i.elim0)) l
  cases hv

/-- One hidden piece, wherever it sits, serves at most three switches. -/
theorem one_piece {k : Nat} (R : Ride (Fin k) (Fin 1)) (h : R.Realizes Some) : k ≤ 3 := by
  apply Classical.byContradiction
  intro n
  have := two_fifths (by omega) R (flat_one R) h
  omega

/-- **Two hidden pieces serve at most five switches**, also when one rides on the other. -/
theorem two_pieces {k : Nat} (R : Ride (Fin k) (Fin 2)) (st : Stacked R) (h : R.Realizes Some) :
    k ≤ 5 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨on,rank,low,meet,touch⟩ := st
  by_cases same : R.seat 0 = R.seat 1
  · cases c : R.seat 0 with
    | none =>
      refine no_five h same (fun i => ⟨i.val,by omega⟩) (fun i j e => Fin.ext (Fin.mk.inj e)) ?_
      intro i e; rw [c] at e; cases e
    | some c' =>
      refine no_five h same (fun i => ⟨if i.val < c'.val then i.val else i.val+1,by split <;> omega⟩)
        (fun i j e => ?_) ?_
      · have e := Fin.mk.inj e
        apply Fin.ext
        by_cases a : i.val < c'.val <;> by_cases b : j.val < c'.val <;>
          simp only [a,b,if_true,if_false] at e <;> omega
      · intro i e
        rw [c] at e
        have e := congrArg Fin.val (Option.some.inj e)
        have e : c'.val = if i.val < c'.val then i.val else i.val+1 := e
        by_cases a : i.val < c'.val
        · rw [if_pos a] at e; omega
        · rw [if_neg a] at e; omega
  · have alone : ∀ h e, Under on h e → e = h := by
      intro h e u
      cases u with
      | self => rfl
      | @next _ g _ k _ =>
        exfalso
        obtain ⟨lt,eq⟩ := low h g k
        have ne : g ≠ h := fun e => Nat.lt_irrefl _ (e ▸ lt)
        match h, g, eq, ne with
        | ⟨0,_⟩, ⟨0,_⟩, _, ne => exact ne rfl
        | ⟨0,_⟩, ⟨1,_⟩, eq, _ => exact same eq
        | ⟨1,_⟩, ⟨0,_⟩, eq, _ => exact same eq.symm
        | ⟨1,_⟩, ⟨1,_⟩, _, ne => exact ne rfl
    have flat : Flat R := {
      meet := fun h v y z c b e => meet h v y z c b fun g u => by rw [alone h g u]; exact e
      touch := fun h g y z c d e f => touch h g y z c d fun x u => by
        rcases u with u | u
        · rw [alone h x u]; exact e
        · rw [alone g x u]; exact f }
    have := two_fifths (by omega) R flat h
    omega

/-- The lock for three switches. The middle switch carries a rider with two places. While it is off
the rider needs the first switch at place 0 and the last at place 1. -/
def trio : Ride (Fin 3) (Fin 1) where
  top _ := 1
  seat _ := some 1
  meet _ v y c b := c = true ∨ ((y 0 = 0 → v = 0 → b = true) ∧ (y 0 = 1 → v = 2 → b = true))
  touch _ _ _ _ _ := True
  pair _ _ _ _ := True

theorem trio_legal {s : Fin 3 → Bool} {y : Fin 1 → Nat} : trio.Legal s y ↔
    y 0 ≤ 1 ∧ (s 1 = true ∨ ((y 0 = 0 → s 0 = true) ∧ (y 0 = 1 → s 2 = true))) := by
  constructor
  · intro l
    refine ⟨l.low 0,?_⟩
    rcases l.meet 0 0 with a | a
    · exact Or.inl a
    · rcases l.meet 0 2 with b | b
      · exact Or.inl b
      · exact Or.inr ⟨fun e => a.1 e rfl,fun e => b.2 e rfl⟩
  · intro ⟨a,b⟩
    refine ⟨fun h => by rw [Subsingleton.elim h 0]; exact a,fun _ v => ?_,
      fun _ _ _ => trivial,fun _ _ _ => trivial⟩
    exact b.imp id fun b => ⟨fun e f => by rw [f]; exact b.1 e,fun e f => by rw [f]; exact b.2 e⟩

/-- **One rider is enough for three switches.** -/
theorem trio_exact : trio.Realizes Some := by
  have mono : ∀ s t y, (∀ v, s v = true → t v = true) → trio.Legal s y → trio.Legal t y := by
    intro s t y le l
    obtain ⟨a,b⟩ := trio_legal.mp l
    exact trio_legal.mpr ⟨a,b.imp (le 1) fun b => ⟨fun e => le 0 (b.1 e),fun e => le 2 (b.2 e)⟩⟩
  have full : ∀ s : Fin 3 → Bool, Some s → ∃ y, trio.Legal s y := by
    intro s ⟨v,hv⟩
    match v, hv with
    | ⟨0,_⟩, hv => exact ⟨fun _ => 0,trio_legal.mpr ⟨by decide,Or.inr ⟨fun _ => hv,fun e => by cases e⟩⟩⟩
    | ⟨1,_⟩, hv => exact ⟨fun _ => 0,trio_legal.mpr ⟨by decide,Or.inl hv⟩⟩
    | ⟨2,_⟩, hv => exact ⟨fun _ => 1,trio_legal.mpr ⟨by decide,Or.inr ⟨(fun e => by cases e),fun _ => hv⟩⟩⟩
  refine exact_of ?_ full ?_ (exits_up mono full)
  · intro s y l
    obtain ⟨a,b⟩ := trio_legal.mp l
    rcases b with b | b
    · exact ⟨1,b⟩
    · by_cases e : y 0 = 0
      · exact ⟨0,b.1 e⟩
      · exact ⟨2,b.2 (by omega)⟩
  · intro s y z ly lz
    have a := (trio_legal.mp ly).1
    have b := (trio_legal.mp lz).1
    by_cases e : y 0 = z 0
    · have : y = z := funext fun g => by rw [Subsingleton.elim g 0]; exact e
      rw [this]; exact .stop _
    · exact Drift.step (q := (s,z)) ⟨ly,lz,rfl,0,by show z 0 = y 0 + 1 ∨ y 0 = z 0 + 1; omega,
        fun g ne => (ne (Subsingleton.elim g 0)).elim⟩ (.stop _)

/-- **The least number of riders.** Hidden pieces slide on the room or on switches, and a rule may see
the place of a hidden piece and of its carrier. The least number of hidden pieces with which some
machine is exact for "at least one of `k` switches is on" is one for three switches and `2k/5`,
rounded up, for four or more. -/
theorem least_riders {k : Nat} (three : 3 ≤ k) :
    Least (fun m => ∃ R : Ride (Fin k) (Fin m), Flat R ∧ R.Realizes Some)
      (if k = 3 then 1 else (2*k+4)/5) := by
  by_cases a : k = 3
  · rw [if_pos a]
    subst a
    refine ⟨⟨trio,flat_one _,trio_exact⟩,fun m ⟨R,_,h⟩ => ?_⟩
    apply Classical.byContradiction
    intro n
    have e : m = 0 := by omega
    subst e
    exact some_piece three R h
  · rw [if_neg a]
    refine ⟨⟨crew k _,crew_flat k _,crew_exact (by omega) (by omega) (by omega)⟩,?_⟩
    intro m ⟨R,flat,h⟩
    have := two_fifths (by omega) R flat h
    omega

theorem hands_stacked (k : Nat) : Stacked (hands k) := by
  refine ⟨fun h => if h = 0 then none else some 0,fun h => h.val,?_,?_,fun _ _ _ _ _ _ _ _ => trivial⟩
  · intro h g e
    have e : (if h = 0 then none else some 0) = some g := e
    by_cases c : h = 0
    · rw [if_pos c] at e; cases e
    · rw [if_neg c] at e
      have e := Option.some.inj e
      subst e
      exact ⟨Nat.pos_of_ne_zero fun z => c (Fin.ext z),rfl⟩
  · intro h v y z c b same l
    have self := same h (.self h)
    by_cases c : h = 0
    · subst c
      exact ⟨(fun e => by cases e),fun e => by cases e⟩
    · have base := same 0 (.next (if_neg c) (.self 0))
      refine ⟨fun e a d => l.1 e (by rw [base]; exact a) ?_,fun e a d => l.2 e (by rw [base]; exact a) ?_⟩
      · subst e; rw [self]; exact d
      · subst e; rw [self]; exact d

/-- **Hidden pieces on switches and on each other.** The least number of hidden pieces for "at least
one of `k` switches is on" is one for three switches, two for four or five and three from six on. -/
theorem least_stacked {k : Nat} (three : 3 ≤ k) :
    Least (fun m => ∃ R : Ride (Fin k) (Fin m), Stacked R ∧ R.Realizes Some)
      (if k = 3 then 1 else if k ≤ 5 then 2 else 3) := by
  have more : ∀ m, (∃ R : Ride (Fin k) (Fin m), Stacked R ∧ R.Realizes Some) →
      1 ≤ m ∧ (m = 1 → k ≤ 3) ∧ (m = 2 → k ≤ 5) := by
    intro m ⟨R,st,h⟩
    refine ⟨?_,?_,?_⟩
    · apply Classical.byContradiction
      intro n
      have e : m = 0 := by omega
      subst e
      exact some_piece three R h
    · intro e; subst e; exact one_piece R h
    · intro e; subst e; exact two_pieces R st h
  by_cases a : k = 3
  · rw [if_pos a]
    subst a
    exact ⟨⟨trio,(flat_one _).stacked,trio_exact⟩,fun m h => (more m h).1⟩
  rw [if_neg a]
  by_cases b : k ≤ 5
  · rw [if_pos b]
    refine ⟨⟨crew k 2,(crew_flat k 2).stacked,crew_exact (by omega) (by omega) (by omega)⟩,?_⟩
    intro m h
    have := more m h
    omega
  · rw [if_neg b]
    refine ⟨⟨hands k,hands_stacked k,hands_exact (by omega)⟩,?_⟩
    intro m h
    have := more m h
    omega

/-! ## Riding along the carrier -/

section
variable {M : PairGates.Machine (V ⊕ H)} {on : V → Nat → Bool}

/-- All places are places in the room, and all rules are rules for pairs of them. A quiet step may
shift any number of hidden pieces at once, each by at most one place, as when a piece takes its
riders along. A switch may shift hidden pieces in the same way when it turns. -/
def loose (M : PairGates.Machine (V ⊕ H)) (on : V → Nat → Bool) : System (V ⊕ H → Nat) V where
  legal := M.Legal
  quiet p q := M.Legal p ∧ M.Legal q ∧ (switches H on).read p = (switches H on).read q ∧
    ∀ b, p (.inr b) ≤ q (.inr b) + 1 ∧ q (.inr b) ≤ p (.inr b) + 1
  event p v q := M.Legal p ∧ M.Legal q ∧ Flip v ((switches H on).read p) ((switches H on).read q) ∧
    ∀ b, p (.inr b) ≤ q (.inr b) + 1 ∧ q (.inr b) ≤ p (.inr b) + 1

def Loose (M : PairGates.Machine (V ⊕ H)) (on : V → Nat → Bool) : Prop :=
  Exact (loose M on) (bits Some) (switches H on).read

/-- No hidden piece skips a room place. -/
theorem loose_sweep {p q : V ⊕ H → Nat} (lp : M.Legal p) (h : Drift (loose M on) p q) (b : H) :
    ∀ x, (p (.inr b) ≤ x ∧ x ≤ q (.inr b)) ∨ (q (.inr b) ≤ x ∧ x ≤ p (.inr b)) →
      ∃ r, M.Legal r ∧ (switches H on).read r = (switches H on).read p ∧ r (.inr b) = x := by
  induction h with
  | stop p => intro x hx; exact ⟨p,lp,rfl,by omega⟩
  | @step p q r k _ ih =>
    intro x hx
    obtain ⟨_,lq,same,m⟩ := k
    by_cases e : p (.inr b) = x
    · exact ⟨p,lp,rfl,e⟩
    · have := m b
      obtain ⟨r,lr,hr,at'⟩ := ih lq x (by omega)
      exact ⟨r,lr,hr.trans same.symm,at'⟩

/-- Every nonempty set of switches can be exactly the set of switches that are on. -/
theorem loose_shown (h : Loose M on) (T : V → Prop) (ne : ∃ v, T v) :
    ∃ p, M.Legal p ∧ (∀ e, T e → (switches H on).read p e = true) ∧
      ∀ e, ¬T e → (switches H on).read p e = false := by
  letI : DecidablePred T := fun _ => Classical.propDecidable _
  obtain ⟨v,hv⟩ := ne
  obtain ⟨p,lp,hp⟩ := h.full (s := fun e => decide (T e)) ⟨v,decide_eq_true hv⟩
  exact ⟨p,lp,fun e t => (congrFun hp e).trans (decide_eq_true t),
    fun e t => (congrFun hp e).trans (decide_eq_false t)⟩

/-- A switch with two positions stands where its reading says. -/
theorem loose_pinned (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Loose M on) {p q : V ⊕ H → Nat} {v : V} (lp : M.Legal p)
    (lq : M.Legal q) (e : (switches H on).read p v = (switches H on).read q v) :
    p (.inl v) = q (.inl v) := by
  cases k : (switches H on).read p v with
  | false =>
    obtain ⟨r,lr,yes,_⟩ := loose_shown h (· = v) ⟨v,rfl⟩
    exact rigid (d := switches H on) (two v) lp lq lr e (by rw [yes v rfl,k]; decide)
  | true =>
    obtain ⟨l,lv,_⟩ := third v v
    obtain ⟨r,lr,_,no⟩ := loose_shown h (· = l) ⟨l,rfl⟩
    exact rigid (d := switches H on) (two v) lp lq lr e (by rw [no v (Ne.symm lv),k]; decide)

/-- A switch can be turned off in place unless it blocks a hidden bar. -/
theorem loose_turn_off (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Loose M on) {p : V ⊕ H → Nat} {i : V} (lp : M.Legal p)
    (free : ∀ b, ¬Blocks M on i b (p (.inr b))) :
    ∃ q, M.Legal q ∧ (switches H on).read q i = false ∧
      (∀ e, e ≠ i → (switches H on).read q e = (switches H on).read p e) ∧
      ∀ b, q (.inr b) = p (.inr b) := by
  letI : DecidableEq (V ⊕ H) := Classical.typeDecidableEq _
  obtain ⟨l,li,_⟩ := third i i
  obtain ⟨z,lz,_,zi⟩ := loose_shown h (· = l) ⟨l,rfl⟩
  have zi := zi i (Ne.symm li)
  have at' : ∀ {x}, M.Legal x → (switches H on).read x i = false → x (.inl i) = z (.inl i) :=
    fun lx hx => loose_pinned two third h lx lz (hx.trans zi.symm)
  refine ⟨put (.inl i) (z (.inl i)) p,legal_put lp (lz.low _) ?_,?_,?_,?_⟩
  · intro j ne
    -- each pair stands this way in some legal pose
    have pair : ∃ x, M.Legal x ∧ (switches H on).read x i = false ∧ x j = p j := by
      cases j with
      | inr b => exact Classical.byContradiction (free b)
      | inl w =>
        have wi : w ≠ i := fun e => ne (by rw [e])
        cases k : (switches H on).read p w with
        | true =>
          obtain ⟨x,lx,yes,no⟩ := loose_shown h (· = w) ⟨w,rfl⟩
          exact ⟨x,lx,no i (Ne.symm wi),loose_pinned two third h lx lp ((yes w rfl).trans k.symm)⟩
        | false =>
          obtain ⟨t,ti,tw⟩ := third i w
          obtain ⟨x,lx,_,no⟩ := loose_shown h (· = t) ⟨t,rfl⟩
          exact ⟨x,lx,no i (Ne.symm ti),
            loose_pinned two third h lx lp ((no w (Ne.symm tw)).trans k.symm)⟩
    obtain ⟨x,lx,hx,e⟩ := pair
    have a := lx.fit _ _ (Ne.symm ne)
    have b := lx.fit _ _ ne
    rw [at' lx hx,e] at a b
    exact ⟨a,b⟩
  · show on i (put (.inl i) _ p (.inl i)) = false
    rw [put_same]; exact zi
  · intro e ne
    show on e (put (.inl i) _ p (.inl e)) = on e (p (.inl e))
    rw [put_other (fun c => ne (Sum.inl.inj c))]
  · intro b
    exact put_other (fun c => by cases c) _ _

/-- While only two switches may be on, each hidden bar passes through all values in between. -/
theorem loose_between (h : Loose M on) {p q : V ⊕ H → Nat} {i j : V}
    (lp : M.Legal p) (lq : M.Legal q)
    (op : ∀ e, e ≠ i → e ≠ j → (switches H on).read p e = false)
    (oq : ∀ e, e ≠ i → e ≠ j → (switches H on).read q e = false) (b : H) (x : Nat)
    (lo : p (.inr b) ≤ x) (hi : x ≤ q (.inr b)) :
    ∃ r, M.Legal r ∧ (∀ e, e ≠ i → e ≠ j → (switches H on).read r e = false) ∧
      r (.inr b) = x := by
  obtain ⟨z,lz,yes,no⟩ := loose_shown h (fun e => e = i ∨ e = j) ⟨i,Or.inl rfl⟩
  have zo : ∀ e, e ≠ i → e ≠ j → (switches H on).read z e = false :=
    fun e a b => no e (fun c => c.elim a b)
  -- from any such pose to the one with both switches on
  have hub : ∀ p, M.Legal p → (∀ e, e ≠ i → e ≠ j → (switches H on).read p e = false) →
      (p (.inr b) ≤ x ∧ x ≤ z (.inr b)) ∨ (z (.inr b) ≤ x ∧ x ≤ p (.inr b)) →
      ∃ r, M.Legal r ∧ (∀ e, e ≠ i → e ≠ j → (switches H on).read r e = false) ∧
        r (.inr b) = x := by
    intro p lp op range
    by_cases same : (switches H on).read p = (switches H on).read z
    · obtain ⟨r,lr,hr,e⟩ := loose_sweep lp (h.joined lp lz same) b x range
      exact ⟨r,lr,fun e a c => by rw [hr]; exact op e a c,e⟩
    · have flip : ∃ v, Flip v ((switches H on).read p) ((switches H on).read z) := by
        have rest : ∀ v w, (∀ e, e ≠ v → e ≠ w → (switches H on).read p e = false) →
            (∀ e, e ≠ v → e ≠ w → (switches H on).read z e = false) →
            (switches H on).read z v = true → (switches H on).read z w = true →
            (switches H on).read p v = true → (switches H on).read p w = false →
            Flip w ((switches H on).read p) ((switches H on).read z) := by
          intro v w a c zv zw pv pw
          refine ⟨by rw [zw,pw]; decide,fun e ne => ?_⟩
          by_cases k : e = v
          · rw [k,zv,pv]
          · rw [a e k ne,c e k ne]
        have zi := yes i (Or.inl rfl)
        have zj := yes j (Or.inr rfl)
        cases pi : (switches H on).read p i with
        | true => cases pj : (switches H on).read p j with
          | true =>
            exfalso; apply same; funext e
            by_cases k : e = i
            · rw [k,pi,zi]
            by_cases g : e = j
            · rw [g,pj,zj]
            · rw [op e k g,zo e k g]
          | false => exact ⟨j,rest i j op zo zi zj pi pj⟩
        | false => cases pj : (switches H on).read p j with
          | true => exact ⟨i,rest j i (fun e a c => op e c a) (fun e a c => zo e c a) zj zi pj pi⟩
          | false =>
            obtain ⟨v,hv⟩ := h.sound lp
            by_cases k : v = i
            · rw [k,pi] at hv; cases hv
            by_cases g : v = j
            · rw [g,pj] at hv; cases hv
            · rw [op v k g] at hv; cases hv
      obtain ⟨v,f⟩ := flip
      obtain ⟨p1,q1,l1,l2,h1,h2,_,_,_,m⟩ := h.exits ⟨h.sound lp,h.sound lz,f⟩
      have e := m b
      by_cases k : (p (.inr b) ≤ x ∧ x ≤ p1 (.inr b)) ∨ (p1 (.inr b) ≤ x ∧ x ≤ p (.inr b))
      · obtain ⟨r,lr,hr,e⟩ := loose_sweep lp (h.joined lp l1 h1.symm) b x k
        exact ⟨r,lr,fun e a c => by rw [hr]; exact op e a c,e⟩
      · obtain ⟨r,lr,hr,e⟩ := loose_sweep l2 (h.joined l2 lz h2) b x (by omega)
        exact ⟨r,lr,fun e a c => by rw [hr,h2]; exact zo e a c,e⟩
  by_cases k : x ≤ z (.inr b)
  · exact hub p lp op (Or.inl ⟨lo,k⟩)
  · exact hub q lq oq (Or.inr ⟨by omega,hi⟩)

/-- An exact machine with two-position switches has all the properties used in the count. -/
theorem loose_exact_frame (two : ∀ v, M.top (.inl v) ≤ 1) (third : ∀ i j : V, ∃ l, l ≠ i ∧ l ≠ j)
    (h : Loose M on) : Frame V H (Poses M on) (Blocks M on) where
  start i := by
    obtain ⟨p,lp,_,no⟩ := loose_shown h (· = i) ⟨i,rfl⟩
    exact ⟨fun b => p (.inr b),p,lp,fun e ne _ => no e ne,fun _ => rfl⟩
  left j hp := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact ⟨p,lp,fun e ne _ => off e ne ne,e⟩
  right i hp := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact ⟨p,lp,fun e _ ne => off e ne ne,e⟩
  joined b x hp hq lo hi := by
    obtain ⟨p,lp,op,ep⟩ := hp
    obtain ⟨q,lq,oq,eq⟩ := hq
    rw [ep] at lo
    rw [eq] at hi
    obtain ⟨r,lr,off,er⟩ := loose_between h lp lq op oq b x lo hi
    exact ⟨fun b => r (.inr b),⟨r,lr,off,fun _ => rfl⟩,er⟩
  clear b ei ej hp s := by
    obtain ⟨p,lp,off,e⟩ := hp
    exact s ⟨p,lp,off _ ei ej,(e b).symm⟩
  stuck := by
    intro i r hp
    obtain ⟨p,lp,off,e⟩ := hp
    apply Classical.byContradiction
    intro n
    obtain ⟨q,lq,oi,oe,_⟩ := loose_turn_off two third h lp (fun b s => n ⟨b,by rw [e]; exact s⟩)
    obtain ⟨v,hv⟩ := h.sound lq
    by_cases k : v = i
    · rw [k] at hv; exact Bool.noConfusion (oi.symm.trans hv)
    · rw [oe v k,off v k k] at hv; cases hv
  turn := by
    intro i j r _ hp
    obtain ⟨p,lp,off,e⟩ := hp
    by_cases n : ∃ b, Blocks M on i b (p (.inr b))
    · obtain ⟨b,s⟩ := n
      exact Or.inr ⟨b,by rw [e]; exact s⟩
    · obtain ⟨q,lq,oi,oe,same⟩ := loose_turn_off two third h lp (fun b s => n ⟨b,s⟩)
      refine Or.inl ⟨q,lq,?_,fun b => (e b).trans (same b).symm⟩
      intro e ne _
      by_cases k : e = i
      · rw [k]; exact oi
      · rw [oe e k]; exact off e k ne

/-- Single steps are a special case. -/
theorem loose_of_realizes (h : PairGates.Realizes M (switches H on) Some) : Loose M on where
  sound := h.sound
  still k := k.2.2.1
  seen k := ⟨h.sound k.1,h.sound k.2.1,k.2.2.1⟩
  full := h.full
  joined := by
    intro p q lp lq e
    have d := h.joined lp lq e
    clear e lp lq
    induction d with
    | stop => exact .stop _
    | step k _ ih =>
      obtain ⟨a,b,⟨i,m⟩,e⟩ := k
      refine .step ⟨a,b,e,fun c => ?_⟩ ih
      by_cases g : i = .inr c
      · subst g; have := m.one; omega
      · have := m.rest (.inr c) (Ne.symm g); omega
  exits := by
    intro s v t k
    obtain ⟨p,q,lp,lq,hp,hq,e⟩ := h.exits k
    refine ⟨p,q,lp,lq,hp,hq,lp,lq,event_flip e,fun c => ?_⟩
    have : q (.inr c) = p (.inr c) := e.2.2.1.rest (.inr c) (fun x => by cases x)
    omega

end

/-- **Riding along the carrier gains nothing.** If all rules are rules for pairs of room places, the
least number of hidden pieces for "at least one of `k` switches is on" is `2k/3`, rounded up, also
when hidden pieces are carried along by other pieces and by switches, one place at a time. -/
theorem least_along {k : Nat} (three : 3 ≤ k) :
    Least (fun m => ∃ (M : PairGates.Machine (Fin k ⊕ Fin m)) (on : Fin k → Nat → Bool),
      (∀ v, M.top (.inl v) ≤ 1) ∧ Loose M on) ((2*k+2)/3) := by
  refine ⟨⟨arms k _,fun _ a => decide (a = 1),fun _ => Nat.le_refl 1,
    loose_of_realizes (arms_exact (by omega) (by omega) (by omega))⟩,?_⟩
  intro m ⟨M,on,two,h⟩
  have third := third_switch three
  have := (loose_exact_frame two third h).count third (every k) (every_once k) (every m) mem_every
  rw [every_length,every_length] at this
  omega

/-! ## Hidden pieces on hidden pieces, with nothing on a switch -/

/-- Four countries on nine squares. Every two have a common border. -/
def land : Nat → Nat → Nat
  | 0, _ => 0
  | 1, 0 => 1
  | 1, 1 => 3
  | 1, _ => 2
  | _, 2 => 2
  | _, _ => 1

/-- Piece 1 rides on piece 0. It needs the switch of the country of its square. -/
def chart : Ride (Fin 4) (Fin 2) where
  top _ := 2
  seat _ := none
  meet h v y _ b := h = 1 → land (y 0) (y 1) = v.val → b = true
  touch _ _ _ _ _ := True
  pair _ _ _ _ := True

def duo (p : Nat × Nat) : Fin 2 → Nat
  | 0 => p.1
  | 1 => p.2

theorem duo_self (y : Fin 2 → Nat) : y = duo (y 0,y 1) := by
  funext h
  match h with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl

theorem chart_legal {s : Fin 4 → Bool} {p : Nat × Nat} : chart.Legal s (duo p) ↔
    p.1 ≤ 2 ∧ p.2 ≤ 2 ∧ ∀ v : Fin 4, land p.1 p.2 = v.val → s v = true := by
  constructor
  · intro l
    exact ⟨l.low 0,l.low 1,fun v e => l.meet 1 v rfl e⟩
  · intro ⟨a,b,c⟩
    refine ⟨?_,fun _ v _ e => c v e,fun _ _ _ => trivial,fun _ _ _ => trivial⟩
    intro h
    match h with
    | ⟨0,_⟩ => exact a
    | ⟨1,_⟩ => exact b

/-- A square of the map in one of two countries. -/
def inside (i j : Nat) (p : Nat × Nat) : Bool :=
  decide (p.1 ≤ 2) && decide (p.2 ≤ 2) && (land p.1 p.2 == i || land p.1 p.2 == j)

def beside (p q : Nat × Nat) : Bool :=
  (p.1 == q.1 && (p.2+1 == q.2 || q.2+1 == p.2)) || (p.2 == q.2 && (p.1+1 == q.1 || q.1+1 == p.1))

/-- The list leads from `p` to `q` by steps to neighboring squares of two countries. -/
def leads (i j : Nat) (p : Nat × Nat) : List (Nat × Nat) → Nat × Nat → Bool
  | [], q => inside i j p && (p.1 == q.1 && p.2 == q.2)
  | r :: l, q => inside i j p && beside p r && leads i j r l q

theorem leads_inside {i j : Nat} {p q : Nat × Nat} {l : List (Nat × Nat)}
    (h : leads i j p l q = true) : inside i j p = true := by
  cases l with
  | nil => exact ((Bool.and_eq_true _ _).mp h).1
  | cons r l => exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1

theorem inside_legal {s : Fin 4 → Bool} {i j : Nat} (hi : ∀ v : Fin 4, i = v.val → s v = true)
    (hj : ∀ v : Fin 4, j = v.val → s v = true) {p : Nat × Nat} (h : inside i j p = true) :
    chart.Legal s (duo p) := by
  unfold inside at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine chart_legal.mpr ⟨h.1.1,h.1.2,fun v e => ?_⟩
  rcases h.2 with c | c
  · exact hi v (c.symm.trans e)
  · exact hj v (c.symm.trans e)

theorem leads_drift {s : Fin 4 → Bool} {i j : Nat} (hi : ∀ v : Fin 4, i = v.val → s v = true)
    (hj : ∀ v : Fin 4, j = v.val → s v = true) (q : Nat × Nat) : ∀ l p, leads i j p l q = true →
      Drift chart.play (s,duo p) (s,duo q) := by
  intro l
  induction l with
  | nil =>
    intro p h
    have h := ((Bool.and_eq_true _ _).mp h).2
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [show p = q from Prod.ext h.1 h.2]; exact .stop _
  | cons r l ih =>
    intro p h
    have a := (Bool.and_eq_true _ _).mp h
    have b := (Bool.and_eq_true _ _).mp a.1
    have n := b.2
    unfold beside at n
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at n
    refine Drift.step (q := (s,duo r)) ⟨inside_legal hi hj b.1,
      inside_legal hi hj (leads_inside a.2),rfl,?_⟩ (ih r a.2)
    rcases n with ⟨e,n⟩ | ⟨e,n⟩
    · refine ⟨1,by show r.2 = p.2 + 1 ∨ p.2 = r.2 + 1; omega,fun g ne => ?_⟩
      match g with
      | ⟨0,_⟩ => exact e.symm
      | ⟨1,_⟩ => exact (ne rfl).elim
    · refine ⟨0,by show r.1 = p.1 + 1 ∨ p.1 = r.1 + 1; omega,fun g ne => ?_⟩
      match g with
      | ⟨0,_⟩ => exact (ne rfl).elim
      | ⟨1,_⟩ => exact e.symm

def hub : Nat → Nat × Nat
  | 0 => (0,1)
  | 1 => (1,0)
  | 2 => (1,2)
  | _ => (1,1)

/-- The way from a square to the hub of a country. -/
def way : Nat → Nat → Nat → List (Nat × Nat)
  | 0, 0, 0 => [(0,1)]
  | 0, 0, 1 => [(1,0)]
  | 0, 0, 2 => [(0,1), (0,2), (1,2)]
  | 0, 0, 3 => [(0,1), (1,1)]
  | 0, 1, 1 => [(0,0), (1,0)]
  | 0, 1, 2 => [(0,2), (1,2)]
  | 0, 1, 3 => [(1,1)]
  | 0, 2, 0 => [(0,1)]
  | 0, 2, 1 => [(0,1), (0,0), (1,0)]
  | 0, 2, 2 => [(1,2)]
  | 0, 2, 3 => [(0,1), (1,1)]
  | 1, 0, 0 => [(0,0), (0,1)]
  | 1, 0, 2 => [(2,0), (2,1), (2,2), (1,2)]
  | 1, 0, 3 => [(1,1)]
  | 1, 1, 0 => [(0,1)]
  | 1, 1, 1 => [(1,0)]
  | 1, 1, 2 => [(1,2)]
  | 1, 2, 0 => [(0,2), (0,1)]
  | 1, 2, 1 => [(2,2), (2,1), (2,0), (1,0)]
  | 1, 2, 3 => [(1,1)]
  | 2, 0, 0 => [(1,0), (0,0), (0,1)]
  | 2, 0, 1 => [(1,0)]
  | 2, 0, 2 => [(2,1), (2,2), (1,2)]
  | 2, 0, 3 => [(2,1), (1,1)]
  | 2, 1, 0 => [(2,0), (1,0), (0,0), (0,1)]
  | 2, 1, 1 => [(2,0), (1,0)]
  | 2, 1, 2 => [(2,2), (1,2)]
  | 2, 1, 3 => [(1,1)]
  | 2, 2, 0 => [(1,2), (0,2), (0,1)]
  | 2, 2, 1 => [(2,1), (2,0), (1,0)]
  | 2, 2, 2 => [(1,2)]
  | 2, 2, 3 => [(1,2), (1,1)]
  | _, _, _ => []

theorem ways : ∀ a b : Fin 3, ∀ t : Fin 4,
    leads (land a.val b.val) t.val (a.val,b.val) (way a.val b.val t.val) (hub t.val) = true := by
  decide

theorem land_hub : ∀ t : Fin 4, land (hub t.val).1 (hub t.val).2 = t.val ∧ (hub t.val).1 ≤ 2 ∧
    (hub t.val).2 ≤ 2 := by decide

/-- **Two hidden pieces, one riding on the other, are enough for four switches.** -/
theorem chart_exact : chart.Realizes Some := by
  have small : ∀ a b, land a b < 4 := by
    intro a b
    unfold land; split <;> decide
  have full : ∀ s : Fin 4 → Bool, Some s → ∃ y, chart.Legal s y := by
    intro s ⟨v,hv⟩
    obtain ⟨e,a,b⟩ := land_hub v
    exact ⟨duo (hub v.val),chart_legal.mpr ⟨a,b,fun w e' => by rw [← Fin.ext (e.symm.trans e')]; exact hv⟩⟩
  have sound : ∀ s y, chart.Legal s y → Some s := by
    intro s y l
    rw [duo_self y] at l
    exact ⟨⟨_,small _ _⟩,(chart_legal.mp l).2.2 _ rfl⟩
  have mono : ∀ s t y, (∀ v, s v = true → t v = true) → chart.Legal s y → chart.Legal t y := by
    intro s t y le l
    rw [duo_self y] at l ⊢
    obtain ⟨a,b,c⟩ := chart_legal.mp l
    exact chart_legal.mpr ⟨a,b,fun v e => le v (c v e)⟩
  refine exact_of sound full ?_ (exits_up mono full)
  intro s y z ly lz
  have sym : ∀ {p q}, chart.play.quiet p q → chart.play.quiet q p :=
    fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.imp fun _ => Slide.back⟩
  obtain ⟨t,ht⟩ := sound s y ly
  have home : ∀ y, chart.Legal s y → Drift chart.play (s,y) (s,duo (hub t.val)) := by
    intro y l
    rw [duo_self y] at l ⊢
    obtain ⟨a,b,c⟩ := chart_legal.mp l
    exact leads_drift c (fun v e => by rw [← Fin.ext e]; exact ht) _ _ _
      (ways ⟨y 0,Nat.lt_succ_of_le a⟩ ⟨y 1,Nat.lt_succ_of_le b⟩ t)
  exact (home y ly).join ((home z lz).back sym)

theorem chart_stacked : Stacked chart := by
  refine ⟨fun h => if h = 1 then some 0 else none,fun h => h.val,?_,?_,fun _ _ _ _ _ _ _ _ => trivial⟩
  · intro h g e
    have e : (if h = 1 then some 0 else none) = some g := e
    by_cases c : h = 1
    · rw [if_pos c] at e
      rw [c,← Option.some.inj e]; exact ⟨by decide,rfl⟩
    · rw [if_neg c] at e; cases e
  · intro h v y z c b same l e
    subst e
    have l : land (y 0) (y 1) = v.val → b = true := l rfl
    rw [same 1 (.self 1),same 0 (.next (if_pos rfl) (.self 0))] at l
    exact l

/-- **Hidden pieces on each other, but not on switches.** The least number is two for three and four
switches and three from five on. -/
theorem least_upon {k : Nat} (three : 3 ≤ k) :
    Least (fun m => ∃ R : Ride (Fin k) (Fin m), (∀ h, R.seat h = none) ∧ Stacked R ∧ R.Realizes Some)
      (if k ≤ 4 then 2 else 3) := by
  have third := third_switch three
  have more : ∀ m, (∃ R : Ride (Fin k) (Fin m), (∀ h, R.seat h = none) ∧ Stacked R ∧
      R.Realizes Some) → 2 ≤ m ∧ (m = 2 → k ≤ 4) := by
    intro m ⟨R,bare,st,h⟩
    have off : ∀ (v : Fin k) h, R.seat h ≠ some v := fun v h e => by rw [bare h] at e; cases e
    refine ⟨?_,?_⟩
    · apply Classical.byContradiction
      intro n
      by_cases e : m = 0
      · subst e; exact some_piece three R h
      · have e : m = 1 := by omega
        subst e
        have := flat_count third R (flat_one R) h (every k) (every_once k) (fun v _ => off v)
          (by rw [every_length]; exact three)
        rw [every_length] at this
        omega
    · intro e; subst e
      apply Classical.byContradiction
      intro n
      exact no_five h ((bare 0).trans (bare 1).symm) (fun i => ⟨i.val,by omega⟩)
        (fun i j e => Fin.ext (Fin.mk.inj e)) (fun i => off _ 0)
  by_cases a : k ≤ 4
  · rw [if_pos a]
    refine ⟨?_,fun m h => (more m h).1⟩
    by_cases b : k = 3
    · subst b
      exact ⟨crew 3 2,fun h => dif_neg (by omega),(crew_flat 3 2).stacked,
        crew_exact (by decide) (by decide) (by decide)⟩
    · have b : k = 4 := by omega
      subst b
      exact ⟨chart,fun _ => rfl,chart_stacked,chart_exact⟩
  · rw [if_neg a]
    refine ⟨⟨hands k,fun _ => rfl,hands_stacked k,hands_exact (by omega)⟩,?_⟩
    intro m h
    have := more m h
    omega

end Riding
