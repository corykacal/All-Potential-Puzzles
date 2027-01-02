-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import HiddenThirds
import HiddenTeams
import OneKey
/-!
Hidden pieces that ride on switches or on each other. See research/bars/riding_pieces.md.

A hidden piece has a row of own places. It may sit on a switch or on another hidden piece. When its
carrier moves it goes along and keeps its own place. A rule of a piece may see its own place, the
places of the pieces below it and whether the switch below it is on.

* `least_riders`: if nothing rides on a hidden piece, the least number of hidden pieces for k switches
  is 2k/5 rounded up, for every k from four on.
* `least_stacked`: if hidden pieces may ride on each other, the least number is three for every k
  from six on.
* `hands_exact`, `hands_seated`: the machine with three pieces, two of them riding on the third.
* `no_five`: two pieces, one riding on the other, do not serve five switches besides their seat.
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
  let plain : List (Plain R) := free.pmap Subtype.mk isfree
  have len : plain.length = free.length := List.length_pmap
  have nd : plain.Nodup := by
    have : free.Nodup := (every_once k).filter _
    exact List.Pairwise.pmap this _ fun _ _ _ _ ne e => ne (congrArg Subtype.val e)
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
  rw [Bool.or_eq_true] at h
  rcases h with h | h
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
  · have e : (crew k m).seat b = some ⟨m + m/2 + b.val,c⟩ := dif_pos c
    unfold Ride.up; rw [e]; exact ⟨fun h => ⟨c,h⟩,fun h => h.2⟩
  · have e : (crew k m).seat b = none := dif_neg c
    unfold Ride.up; rw [e]; exact ⟨(fun h => by cases h),fun h => absurd h.1 c⟩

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
              have lt' : m + m/2 + v.val < k := by rw [e]; exact lt
              have same : (⟨m + m/2 + v.val,lt'⟩ : Fin k) = ⟨m + m/2 + b.val,lt⟩ :=
                Fin.ext (by show m + m/2 + v.val = m + m/2 + b.val; rw [e])
              exact off (mix_high (by rw [e]; exact b.isLt) lt' (by rw [same]; exact on))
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
        have lp' : (crew k m).Legal s (fun b => p (.inr b)) :=
          (crew_legal le).mpr (by rw [← a]; exact lp)
        have lq' : (crew k m).Legal s (fun b => q (.inr b)) :=
          (crew_legal le).mpr (by rw [← b]; exact lq)
        refine Drift.step (q := (s,fun b => q (.inr b))) ⟨lp',lq',rfl,?_⟩ (ih lq e')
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

/-- **The least number of riders.** Let `k` be at least four. Hidden pieces slide on the room or on
switches, and a rule may see the place of a hidden piece and of its carrier. The least number of
hidden pieces with which some machine is exact for "at least one of `k` switches is on" is `2k/5`,
rounded up. -/
theorem least_riders {k : Nat} (four : 4 ≤ k) :
    Least (fun m => ∃ R : Ride (Fin k) (Fin m), Flat R ∧ R.Realizes Some) ((2*k+4)/5) := by
  refine ⟨⟨crew k _,crew_flat k _,crew_exact (by omega) (by omega) (by omega)⟩,?_⟩
  intro m ⟨R,flat,h⟩
  have := two_fifths four R flat h
  omega

/-! ## Riding on each other: two pieces are too few for six switches -/

/-- `Below under g h`: piece `g` is `h` itself or carries it, directly or through others. -/
inductive Below {H : Type} (under : H → Option H) (g : H) : H → Prop where
  | self : Below under g g
  | up {h i} : under h = some i → Below under g i → Below under g h

/-- The hidden pieces are seated. `under h` is the hidden piece on which `h` rides, if there is one.
Then both sit on the same switch or on none. No piece carries itself. A rule sees the places of its
own pieces and of the pieces that carry them, and of no others. -/
structure Seated (R : Ride V H) : Prop where
  ex : ∃ (under : H → Option H) (deep : H → Nat),
    (∀ h g, under h = some g → deep g < deep h ∧ R.seat h = R.seat g) ∧
    (∀ h v y z c b, (∀ g, Below under g h → y g = z g) → R.meet h v y c b → R.meet h v z c b) ∧
    ∀ h i y z c d, (∀ g, Below under g h ∨ Below under g i → y g = z g) →
      R.touch h i y c d → R.touch h i z c d

/-- Pieces that ride on nothing hidden are seated. -/
theorem Flat.seated {R : Ride V H} (f : Flat R) : Seated R :=
  ⟨fun _ => none,fun _ => 0,(fun _ _ e => by cases e),
    fun h v y z c b e => f.meet h v y z c b (e h .self),
    fun h i y z c d e => f.touch h i y z c d (e h (Or.inl .self)) (e i (Or.inr .self))⟩

/-- The two hands ride on their base. -/
theorem hands_seated (k : Nat) : Seated (hands k) := by
  refine ⟨fun h => if h = 0 then none else some 0,fun h => if h = 0 then 0 else 1,?_,?_,?_⟩
  · intro h g e
    by_cases c : h = 0
    · subst c; cases e
    · have e : (some 0 : Option (Fin 3)) = some g := by rw [← e]; exact (if_neg c).symm
      cases e
      refine ⟨?_,rfl⟩
      show (if (0 : Fin 3) = 0 then 0 else 1) < if h = 0 then 0 else 1
      rw [if_pos rfl,if_neg c]; decide
  · intro h v y z c b e m
    have at' := e h .self
    refine ⟨fun a b' c' => ?_,fun a b' c' => ?_⟩
    · subst a
      have base := e 0 (.up (i := 0) rfl .self)
      exact m.1 rfl (base.trans b') (at'.trans c')
    · subst a
      have base := e 0 (.up (i := 0) rfl .self)
      exact m.2 rfl (base.trans b') (at'.trans c')
  · intro _ _ _ _ _ _ _ _; trivial

/-- Two seated pieces either ride on nothing hidden or sit on the same switch or on none. -/
theorem seated_two {R : Ride V (Fin 2)} (h : Seated R) : Flat R ∨ R.seat 0 = R.seat 1 := by
  obtain ⟨under,deep,order,meet,touch⟩ := h
  have two : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  cases e0 : under 0 with
  | some g =>
    have o := order 0 g e0
    rcases two g with e | e
    · rw [e] at o; omega
    · rw [e] at o; exact Or.inr o.2
  | none => cases e1 : under 1 with
    | some g =>
      have o := order 1 g e1
      rcases two g with e | e
      · rw [e] at o; exact Or.inr o.2.symm
      · rw [e] at o; omega
    | none =>
      have none : ∀ h, under h = none := fun h => (two h).elim (fun e => e ▸ e0) fun e => e ▸ e1
      have only : ∀ {g h}, Below under g h → g = h := by
        intro g h b
        cases b with
        | self => rfl
        | up e _ => rw [none] at e; cases e
      exact Or.inl ⟨fun h v y z c b e => meet h v y z c b fun g w => by rw [only w]; exact e,
        fun h i y z c d e f => touch h i y z c d fun g w => w.elim (fun w => by rw [only w]; exact e)
          fun w => by rw [only w]; exact f⟩

/-- **Three hidden pieces from six switches on.** Hidden pieces may slide on the room, on switches or
on each other. For six or more switches the least number with which some machine is exact for "at
least one switch is on" is three. -/
theorem least_stacked {k : Nat} (six : 6 ≤ k) :
    Least (fun m => ∃ R : Ride (Fin k) (Fin m), Seated R ∧ R.Realizes Some) 3 := by
  refine ⟨⟨hands k,hands_seated k,hands_exact (by omega)⟩,?_⟩
  intro m ⟨R,seated,h⟩
  apply Classical.byContradiction
  intro few
  have bound : Flat R → False := fun f => by have := two_fifths (by omega) R f h; omega
  by_cases two : m = 2
  · subst two
    rcases seated_two seated with f | same
    · exact bound f
    -- five switches besides the seat
    · cases e : R.seat 0 with
      | none =>
        refine no_five h same (fun i => ⟨i.val,by omega⟩) (fun i j x => ?_) (fun i x => ?_)
        · exact Fin.ext (congrArg (fun v : Fin k => v.val) x)
        · rw [e] at x; cases x
      | some c =>
        refine no_five h same (fun i => ⟨if i.val < c.val then i.val else i.val+1,by split <;> omega⟩)
          (fun i j x => ?_) (fun i x => ?_)
        · have x : (if i.val < c.val then i.val else i.val+1) =
            if j.val < c.val then j.val else j.val+1 := congrArg (fun v : Fin k => v.val) x
          apply Fin.ext
          by_cases a : i.val < c.val <;> by_cases b : j.val < c.val
          · rw [if_pos a,if_pos b] at x; exact x
          · rw [if_pos a,if_neg b] at x; omega
          · rw [if_neg a,if_pos b] at x; omega
          · rw [if_neg a,if_neg b] at x; omega
        · rw [e] at x
          have x := congrArg Fin.val (Option.some.inj x)
          have x : c.val = if i.val < c.val then i.val else i.val+1 := x
          by_cases a : i.val < c.val
          · rw [if_pos a] at x; omega
          · rw [if_neg a] at x; omega
  · -- at most one piece
    apply bound
    have one : ∀ g h : Fin m, g = h := fun g h => Fin.ext (by omega)
    have ext : ∀ {h : Fin m} {y z : Fin m → Nat}, y h = z h → y = z := fun {h y z} e => by
      funext g; rw [one g h]; exact e
    exact ⟨fun h v y z c b e l => by rw [← ext e]; exact l,
      fun h g y z c d e _ l => by rw [← ext e]; exact l⟩

end Riding
#print axioms Riding.hands_exact
#print axioms Riding.no_five
#print axioms Riding.two_fifths
#print axioms Riding.crew_exact
#print axioms Riding.least_riders
#print axioms Riding.least_stacked
