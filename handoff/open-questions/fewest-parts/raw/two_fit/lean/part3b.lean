-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## Two and three switches -/

section

/-- One window set of 32 cells for each of the 256 rules on three switches. A bit says that
two positions collide. Bar 0 has two positions, bars 1 and 2 have four. -/
def windows : Nat :=
  0x2001010040080100000003020001080000030020040906000003030400080840010a0600000c000800040b0000000c0001020e0008040e0000000f00201010002011110064181000201013023001180030031003b804180330001b042018180433080800201c1000300c110030001c0730081910300e140022100f00408010006281100044880000e0011102408118004483000244890800408b1104408818c0e2011400408c1000448c030040801c0040831c0044880c0040801f000000300030003100400831000000330200013800000330010c023a0300003b0c000038c010023500000c300800043b0000003c40000b340908063a0000003f020010800220118102401881030000830300008802001380034008890300008b0600188847100a8102001c8002001c832200100c46001b8003000c8803000f800000300000203101004438000000300302003108000033000304380a000033030400380840013a0600003c000800340b0000300c0000330c01102e980000300f100860601124a12130448840010c20a3138860081104a3200104aaaa0288578014886848835086951004ac601104ac23010860ac1104a32c0104a8ae010c23ae300000701130203100cc300000003033020011b80040b31020887504030000bb450028b00845b60a0044bc000c00303b0000303c40003b3402e0109d4044bb040400808004208181044088810400808346008108440083001c88068406e08189cc0000000c20018904008c800c00008b740088040c0003880d0c028a0400808f080160a004308091c0601851880160230a0341a84001a36009425aa94401a3230401a8a88823452080034c604401ae220e0301a844038b200c102c9c0401a0af0000c0000020c1010044c8000000c0030200c1080000c3003004c806088847804400c8004003c8060000cc000400c80b0888408c0002c10e0000cc0c0000cf000002d020406691400042d8210c0000b32200c1300000c3300af449980ab0419b440088300c0102ba0020dc100405aaaa080040bc0002d12e0110ee180022d00f000000c0002001c1004008c10600908307008088000003c0010806ca00c003c1ec0010400c1102c800000cc0040008cb000000cc001102cc27008d80000000cf000210e0002211c0004438c0000030c3223001d0003003d009c0728900142bd20e0210a8040308ea00030ce090116e40000030cc4000bb44000438ce00bb04cc2000d040002681e060449840000840e30300c0880100e3800144ea881108e7021500e808042689e85004ac606200d807000840ec1102e10e000488ee1100e00f0000f000002201f00040f8010000f003020001f80111e2881544ba800044fb000d50a09804010afa70008c700c00f00b000000fc000102fe1100fe0020000df7

/-- No two of three bars collide. -/
def clear (w a b c : Nat) : Bool :=
  !w.testBit (4*a+b) && !w.testBit (8+(4*a+c)) && !w.testBit (16+(4*b+c))

def below (k : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i r => f i && r) k

theorem below_spec {k : Nat} {f : Nat → Bool} (h : below k f = true) : ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have h' : (f k && below k f) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases e : i = k
    · rw [e]; exact h'.1
    · exact ih h'.2 i (by omega)

/-- The window set `w` passes all tests for the rule `r`. -/
def fine (w r : Nat) : Bool :=
  below 2 fun x => below 2 fun y => below 2 fun z =>
    (below 2 fun e => below 2 fun f => !clear w x (2*y+e) (2*z+f) || r.testBit (4*x+(2*y+z))) &&
    (!r.testBit (4*x+(2*y+z)) ||
      (clear w x (2*y) (2*z) || clear w x (2*y) (2*z+1) ||
       clear w x (2*y+1) (2*z) || clear w x (2*y+1) (2*z+1))) &&
    (!(clear w x (2*y) (2*z) && clear w x (2*y+1) (2*z+1)) ||
      (clear w x (2*y) (2*z+1) || clear w x (2*y+1) (2*z))) &&
    (!(clear w x (2*y) (2*z+1) && clear w x (2*y+1) (2*z)) ||
      (clear w x (2*y) (2*z) || clear w x (2*y+1) (2*z+1))) &&
    (!(r.testBit (2*y+z) && r.testBit (4+(2*y+z))) ||
      ((clear w 0 (2*y) (2*z) && clear w 1 (2*y) (2*z)) ||
       (clear w 0 (2*y) (2*z+1) && clear w 1 (2*y) (2*z+1)) ||
       (clear w 0 (2*y+1) (2*z) && clear w 1 (2*y+1) (2*z)) ||
       (clear w 0 (2*y+1) (2*z+1) && clear w 1 (2*y+1) (2*z+1)))) &&
    (!(r.testBit (4*x+z) && r.testBit (4*x+(2+z))) ||
      ((clear w x 1 (2*z) && clear w x 2 (2*z)) ||
       (clear w x 1 (2*z+1) && clear w x 2 (2*z+1)))) &&
    (!(r.testBit (4*x+2*y) && r.testBit (4*x+(2*y+1))) ||
      ((clear w x (2*y) 1 && clear w x (2*y) 2) ||
       (clear w x (2*y+1) 1 && clear w x (2*y+1) 2)))

theorem windows_fine : below 256 (fun r => fine (windows >>> (32*r)) r) = true := by
  decide

def pose3 (a b c : Nat) : Fin 3 → Nat
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨_,_⟩ => c

theorem pose3_eta (p : Fin 3 → Nat) : p = pose3 (p 0) (p 1) (p 2) := by
  funext j
  match j with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl

def set3 (x y z : Nat) : Fin 3 → Bool
  | ⟨0,_⟩ => decide (x = 1)
  | ⟨1,_⟩ => decide (y = 1)
  | ⟨_,_⟩ => decide (z = 1)

/-- Three bars with two, four and four positions and the windows `w`. -/
def trio (w : Nat) : Machine (Fin 3) where
  top
    | ⟨0,_⟩ => 1
    | ⟨_,_⟩ => 3
  ok
    | ⟨0,_⟩, ⟨1,_⟩, a, b => w.testBit (4*a+b) = false
    | ⟨0,_⟩, ⟨2,_⟩, a, b => w.testBit (8+(4*a+b)) = false
    | ⟨1,_⟩, ⟨2,_⟩, a, b => w.testBit (16+(4*a+b)) = false
    | _, _, _, _ => True

def cut3 : Fin 3 → Nat
  | ⟨0,_⟩ => 1
  | ⟨_,_⟩ => 2

def sees (n : Nat) (c : Fin n → Nat) : View (Fin n) (Fin n) where
  bar i := i
  on i a := decide (c i ≤ a)
  apart _ _ h := h

theorem trio_legal {w a b c : Nat} : (trio w).Legal (pose3 a b c) ↔
    (a ≤ 1 ∧ b ≤ 3 ∧ c ≤ 3) ∧ clear w a b c = true := by
  have e : clear w a b c = true ↔ w.testBit (4*a+b) = false ∧ w.testBit (8+(4*a+c)) = false ∧
      w.testBit (16+(4*b+c)) = false := by
    unfold clear
    cases w.testBit (4*a+b) <;> cases w.testBit (8+(4*a+c)) <;> cases w.testBit (16+(4*b+c)) <;>
      simp
  rw [e]
  constructor
  · intro h
    exact ⟨⟨h.low ⟨0,by omega⟩,h.low ⟨1,by omega⟩,h.low ⟨2,by omega⟩⟩,
      h.fit ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp),h.fit ⟨0,by omega⟩ ⟨2,by omega⟩ (by simp),
      h.fit ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp)⟩
  · rintro ⟨⟨h0,h1,h2⟩,k0,k1,k2⟩
    constructor
    · intro i
      match i with
      | ⟨0,_⟩ => exact h0
      | ⟨1,_⟩ => exact h1
      | ⟨2,_⟩ => exact h2
    · intro i j ne
      match i, j with
      | ⟨0,_⟩, ⟨1,_⟩ => exact k0
      | ⟨0,_⟩, ⟨2,_⟩ => exact k1
      | ⟨1,_⟩, ⟨2,_⟩ => exact k2
      | ⟨0,_⟩, ⟨0,_⟩ => exact absurd rfl ne
      | ⟨1,_⟩, ⟨1,_⟩ => exact absurd rfl ne
      | ⟨2,_⟩, ⟨2,_⟩ => exact absurd rfl ne
      | ⟨1,_⟩, ⟨0,_⟩ => trivial
      | ⟨2,_⟩, ⟨0,_⟩ => trivial
      | ⟨2,_⟩, ⟨1,_⟩ => trivial

theorem trio_read {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 3) (hc : c ≤ 3) :
    (sees 3 cut3).read (pose3 a b c) = set3 a (b/2) (c/2) := by
  funext j
  match j with
  | ⟨0,_⟩ => show decide (1 ≤ a) = decide (a = 1); rw [decide_eq_decide]; omega
  | ⟨1,_⟩ => show decide (2 ≤ b) = decide (b/2 = 1); rw [decide_eq_decide]; omega
  | ⟨2,_⟩ => show decide (2 ≤ c) = decide (c/2 = 1); rw [decide_eq_decide]; omega

theorem set3_inj {a b c x y z : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hx : x < 2)
    (hy : y < 2) (hz : z < 2) (h : set3 a b c = set3 x y z) : a = x ∧ b = y ∧ c = z := by
  have h0 : decide (a = 1) = decide (x = 1) := congrFun h ⟨0,by omega⟩
  have h1 : decide (b = 1) = decide (y = 1) := congrFun h ⟨1,by omega⟩
  have h2 : decide (c = 1) = decide (z = 1) := congrFun h ⟨2,by omega⟩
  rw [decide_eq_decide] at h0 h1 h2
  omega

theorem set3_onto (s : Fin 3 → Bool) : ∃ x y z, x < 2 ∧ y < 2 ∧ z < 2 ∧ s = set3 x y z := by
  have one : ∀ b : Bool, ∃ x, x < 2 ∧ b = decide (x = 1) := by
    intro b; cases b
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨1,by omega,rfl⟩
  obtain ⟨x,hx,ex⟩ := one (s ⟨0,by omega⟩)
  obtain ⟨y,hy,ey⟩ := one (s ⟨1,by omega⟩)
  obtain ⟨z,hz,ez⟩ := one (s ⟨2,by omega⟩)
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  funext j
  match j with
  | ⟨0,_⟩ => exact ex
  | ⟨1,_⟩ => exact ey
  | ⟨2,_⟩ => exact ez

theorem slide0 {a a' b c : Nat} (h : a' = a+1 ∨ a = a'+1) :
    Slide 0 (pose3 a b c) (pose3 a' b c) where
  one := h
  rest j ne := by
    match j with
    | ⟨0,_⟩ => exact absurd rfl ne
    | ⟨1,_⟩ => rfl
    | ⟨2,_⟩ => rfl

theorem slide1 {a b b' c : Nat} (h : b' = b+1 ∨ b = b'+1) :
    Slide 1 (pose3 a b c) (pose3 a b' c) where
  one := h
  rest j ne := by
    match j with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => exact absurd rfl ne
    | ⟨2,_⟩ => rfl

theorem slide2 {a b c c' : Nat} (h : c' = c+1 ∨ c = c'+1) :
    Slide 2 (pose3 a b c) (pose3 a b c') where
  one := h
  rest j ne := by
    match j with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => rfl
    | ⟨2,_⟩ => exact absurd rfl ne

theorem trio_word {a b c y z : Nat} (ha : a ≤ 1) (hb : b ≤ 3) (hc : c ≤ 3) (ey : b/2 = y)
    (ez : c/2 = z) : (sees 3 cut3).read (pose3 a b c) = set3 a y z := by
  rw [trio_read ha hb hc,ey,ez]

theorem then_or {p q r s : Bool} (h : (!(p && q) || (r || s)) = true) (hp : p = true)
    (hq : q = true) : r = true ∨ s = true := by
  subst hp; subst hq; simpa using h

/-- The tests of `fine` suffice. -/
theorem trio_exact (R : (Fin 3 → Bool) → Prop) : ∃ w, Realizes (trio w) (sees 3 cut3) R := by
  let g : Nat → Bool := fun i => @decide (R (set3 (i/4) (i/2%2) (i%2))) (Classical.propDecidable _)
  let r := code g 8
  have small : r < 256 := by
    apply Nat.lt_pow_two_of_testBit (n := 8)
    intro x hx
    show (code g 8).testBit x = false
    rw [code_bit]; simp; omega
  have rule : ∀ x y z, x < 2 → y < 2 → z < 2 →
      (r.testBit (4*x+(2*y+z)) = true ↔ R (set3 x y z)) := by
    intro x y z hx hy hz
    show (code g 8).testBit _ = true ↔ _
    rw [code_bit]
    have a : (4*x+(2*y+z))/4 = x := by omega
    have b : (4*x+(2*y+z))/2%2 = y := by omega
    have c : (4*x+(2*y+z))%2 = z := by omega
    have d : 4*x+(2*y+z) < 8 := by omega
    have e : g (4*x+(2*y+z)) = true ↔ R (set3 x y z) := by
      show @decide (R (set3 _ _ _)) (Classical.propDecidable _) = true ↔ _
      rw [a,b,c]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
    simp only [d,decide_True,Bool.true_and]
    exact e
  have test := below_spec windows_fine r small
  generalize windows >>> (32*r) = w at test
  refine ⟨w,?_⟩
  have test' : ∀ x y z, x < 2 → y < 2 → z < 2 → _ := fun x y z hx hy hz =>
    below_spec (below_spec (below_spec test x hx) y hy) z hz
  simp only [Bool.and_eq_true] at test'
  have legal : ∀ {a b c}, a ≤ 1 → b ≤ 3 → c ≤ 3 → clear w a b c = true →
      (trio w).Legal (pose3 a b c) := fun ha hb hc h => trio_legal.mpr ⟨⟨ha,hb,hc⟩,h⟩
  refine realizes ?_ ?_ ?_ (exits_up ?_)
  · intro p lp
    rw [pose3_eta p] at lp ⊢
    generalize p 0 = a at *; generalize p 1 = b at *; generalize p 2 = c at *
    obtain ⟨⟨ha,hb,hc⟩,h⟩ := trio_legal.mp lp
    rw [trio_read ha hb hc,← rule a (b/2) (c/2) (by omega) (by omega) (by omega)]
    have := below_spec (below_spec (test' a (b/2) (c/2) (by omega) (by omega)
      (by omega)).1.1.1.1.1.1 (b%2) (by omega)) (c%2) (by omega)
    rw [show 2*(b/2)+b%2 = b by omega,show 2*(c/2)+c%2 = c by omega,h] at this
    simpa using this
  · intro s hs
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := set3_onto s
    subst e
    have t := (test' x y z hx hy hz).1.1.1.1.1.2
    rw [(rule x y z hx hy hz).mpr hs] at t
    have : ∃ e f, e < 2 ∧ f < 2 ∧ clear w x (2*y+e) (2*z+f) = true := by
      simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true] at t
      rcases t with ((t | t) | t) | t
      · exact ⟨0,0,by omega,by omega,t⟩
      · exact ⟨0,1,by omega,by omega,t⟩
      · exact ⟨1,0,by omega,by omega,t⟩
      · exact ⟨1,1,by omega,by omega,t⟩
    obtain ⟨e,f,he,hf,h⟩ := this
    refine ⟨_,legal (by omega) (by omega) (by omega) h,?_⟩
    exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro p q lp lq e
    rw [pose3_eta p] at lp e ⊢
    rw [pose3_eta q] at lq e ⊢
    generalize p 0 = a at *; generalize p 1 = b at *; generalize p 2 = c at *
    generalize q 0 = x at *; generalize q 1 = y at *; generalize q 2 = z at *
    obtain ⟨⟨ha,hb,hc⟩,h⟩ := trio_legal.mp lp
    obtain ⟨⟨hx,hy,hz⟩,k⟩ := trio_legal.mp lq
    have e' := e
    rw [trio_read ha hb hc,trio_read hx hy hz] at e'
    obtain ⟨e0,e1,e2⟩ := set3_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) e'
    subst e0
    have s1 : ∀ {b b' c : Nat}, b ≤ 3 → b' ≤ 3 → c ≤ 3 → clear w a b c = true →
        clear w a b' c = true → b/2 = b'/2 →
        Drift ((trio w).play (sees 3 cut3)) (pose3 a b c) (pose3 a b' c) := by
      intro b b' c hb hb' hc h k e
      by_cases eq : b = b'
      · subst eq; exact .stop _
      · refine .step ⟨legal ha hb hc h,legal ha hb' hc k,⟨1,slide1 (by omega)⟩,?_⟩ (.stop _)
        rw [trio_read ha hb hc,trio_read ha hb' hc,e]
    have s2 : ∀ {b c c' : Nat}, b ≤ 3 → c ≤ 3 → c' ≤ 3 → clear w a b c = true →
        clear w a b c' = true → c/2 = c'/2 →
        Drift ((trio w).play (sees 3 cut3)) (pose3 a b c) (pose3 a b c') := by
      intro b c c' hb hc hc' h k e
      by_cases eq : c = c'
      · subst eq; exact .stop _
      · refine .step ⟨legal ha hb hc h,legal ha hb hc' k,⟨2,slide2 (by omega)⟩,?_⟩ (.stop _)
        rw [trio_read ha hb hc,trio_read ha hb hc',e]
    have mid : clear w a b z = true ∨ clear w a y c = true := by
      by_cases eb : b = y
      · rw [eb]; exact Or.inl k
      by_cases ec : c = z
      · rw [← ec]; exact Or.inl h
      have t := test' a (b/2) (c/2) (by omega) (by omega) (by omega)
      have t1 := t.1.1.1.1.2
      have t2 := t.1.1.1.2
      have cb : (b = 2*(b/2) ∧ y = 2*(b/2)+1) ∨ (b = 2*(b/2)+1 ∧ y = 2*(b/2)) := by omega
      have cc : (c = 2*(c/2) ∧ z = 2*(c/2)+1) ∨ (c = 2*(c/2)+1 ∧ z = 2*(c/2)) := by omega
      generalize b/2 = B at *
      generalize c/2 = C at *
      rcases cb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases cc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact then_or t1 h k
      · exact then_or t2 h k
      · exact (then_or t2 k h).symm
      · exact (then_or t1 k h).symm
    rcases mid with m | m
    · exact (s2 hb hc hz h m e2).join (s1 hb hy hz m k e1)
    · exact (s1 hb hy hc h m e1).join (s2 hy hc hz m k e2)
  · intro s t v hs ht f off
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := set3_onto s
    obtain ⟨x',y',z',hx',hy',hz',e'⟩ := set3_onto t
    subst e; subst e'
    have hr := (rule x y z hx hy hz).mpr hs
    have hr' := (rule x' y' z' hx' hy' hz').mpr ht
    match v with
    | ⟨0,_⟩ =>
      have o : decide (x = 1) = false := off
      have o' : decide (x' = 1) ≠ decide (x = 1) := f.1
      have o1 : decide (y' = 1) = decide (y = 1) := f.2 ⟨1,by omega⟩ (by simp)
      have o2 : decide (z' = 1) = decide (z = 1) := f.2 ⟨2,by omega⟩ (by simp)
      simp only [ne_eq,decide_eq_decide,decide_eq_false_iff_not] at o o' o1 o2
      obtain rfl : x = 0 := by omega
      obtain rfl : x' = 1 := by omega
      obtain rfl : y' = y := by omega
      obtain rfl : z' = z := by omega
      have t := (test' 0 y' z' (by omega) hy hz).1.1.2
      rw [show 4*0+(2*y'+z') = 2*y'+z' by omega] at hr
      rw [show 4*1+(2*y'+z') = 4+(2*y'+z') by omega] at hr'
      rw [hr,hr'] at t
      have : ∃ e f, e < 2 ∧ f < 2 ∧ clear w 0 (2*y'+e) (2*z'+f) = true ∧
          clear w 1 (2*y'+e) (2*z'+f) = true := by
        simp only [Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,
          Bool.and_eq_true] at t
        rcases t with ((t | t) | t) | t
        · exact ⟨0,0,by omega,by omega,t⟩
        · exact ⟨0,1,by omega,by omega,t⟩
        · exact ⟨1,0,by omega,by omega,t⟩
        · exact ⟨1,1,by omega,by omega,t⟩
      obtain ⟨e,f,he,hf,h,k⟩ := this
      refine ⟨_,_,legal (by omega) (by omega) (by omega) h,
        legal (by omega) (by omega) (by omega) k,?_,?_,slide0 (Or.inl rfl)⟩
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
    | ⟨1,_⟩ =>
      have o : decide (y = 1) = false := off
      have o' : decide (y' = 1) ≠ decide (y = 1) := f.1
      have o1 : decide (x' = 1) = decide (x = 1) := f.2 ⟨0,by omega⟩ (by simp)
      have o2 : decide (z' = 1) = decide (z = 1) := f.2 ⟨2,by omega⟩ (by simp)
      simp only [ne_eq,decide_eq_decide,decide_eq_false_iff_not] at o o' o1 o2
      obtain rfl : y = 0 := by omega
      obtain rfl : y' = 1 := by omega
      obtain rfl : x' = x := by omega
      obtain rfl : z' = z := by omega
      have t := (test' x' 0 z' hx (by omega) hz).1.2
      rw [show 4*x'+(2*0+z') = 4*x'+z' by omega] at hr
      rw [show 4*x'+(2*1+z') = 4*x'+(2+z') by omega] at hr'
      rw [hr,hr'] at t
      have : ∃ f, f < 2 ∧ clear w x' 1 (2*z'+f) = true ∧ clear w x' 2 (2*z'+f) = true := by
        simp only [Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,
          Bool.and_eq_true] at t
        rcases t with t | t
        · exact ⟨0,by omega,t⟩
        · exact ⟨1,by omega,t⟩
      obtain ⟨f,hf,h,k⟩ := this
      refine ⟨_,_,legal (by omega) (by omega) (by omega) h,
        legal (by omega) (by omega) (by omega) k,?_,?_,slide1 (Or.inl rfl)⟩
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
    | ⟨2,_⟩ =>
      have o : decide (z = 1) = false := off
      have o' : decide (z' = 1) ≠ decide (z = 1) := f.1
      have o1 : decide (x' = 1) = decide (x = 1) := f.2 ⟨0,by omega⟩ (by simp)
      have o2 : decide (y' = 1) = decide (y = 1) := f.2 ⟨1,by omega⟩ (by simp)
      simp only [ne_eq,decide_eq_decide,decide_eq_false_iff_not] at o o' o1 o2
      obtain rfl : z = 0 := by omega
      obtain rfl : z' = 1 := by omega
      obtain rfl : x' = x := by omega
      obtain rfl : y' = y := by omega
      have t := (test' x' y' 0 hx hy (by omega)).2
      rw [show 4*x'+(2*y'+0) = 4*x'+2*y' by omega] at hr
      rw [hr,hr'] at t
      have : ∃ f, f < 2 ∧ clear w x' (2*y'+f) 1 = true ∧ clear w x' (2*y'+f) 2 = true := by
        simp only [Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,
          Bool.and_eq_true] at t
        rcases t with t | t
        · exact ⟨0,by omega,t⟩
        · exact ⟨1,by omega,t⟩
      obtain ⟨f,hf,h,k⟩ := this
      refine ⟨_,_,legal (by omega) (by omega) (by omega) h,
        legal (by omega) (by omega) (by omega) k,?_,?_,slide2 (Or.inl rfl)⟩
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact trio_word (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Two bars with two positions. Each setting has one pose, which is blocked or not. -/
def duo (R : (Fin 2 → Bool) → Prop) : Machine (Fin 2) where
  top _ := 1
  ok
    | ⟨0,_⟩, ⟨1,_⟩, a, b => R fun j => if j = 0 then decide (1 ≤ a) else decide (1 ≤ b)
    | _, _, _, _ => True

theorem duo_exact (R : (Fin 2 → Bool) → Prop) :
    Realizes (duo R) (sees 2 fun _ => 1) R := by
  have cases2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have shown : ∀ p : Fin 2 → Nat, (sees 2 fun _ => 1).read p =
      fun j => if j = 0 then decide (1 ≤ p 0) else decide (1 ≤ p 1) := by
    intro p; funext j
    rcases cases2 j with e | e <;> subst e <;> rfl
  have legal : ∀ p, (duo R).Legal p ↔ (∀ j, p j ≤ 1) ∧ R ((sees 2 fun _ => 1).read p) := by
    intro p
    rw [shown]
    constructor
    · intro h; exact ⟨h.low,h.fit 0 1 (by decide)⟩
    · intro h
      refine ⟨h.1,?_⟩
      intro i j ne
      rcases cases2 i with e | e <;> rcases cases2 j with e' | e' <;> subst e <;> subst e'
      · exact absurd rfl ne
      · exact h.2
      · trivial
      · exact absurd rfl ne
  let at' : (Fin 2 → Bool) → Fin 2 → Nat := fun s j => if s j = true then 1 else 0
  have seen : ∀ s, (sees 2 fun _ => 1).read (at' s) = s := by
    intro s; funext j
    have one : ∀ b : Bool, decide (1 ≤ if b = true then 1 else 0) = b := by decide
    exact one (s j)
  have low : ∀ s j, at' s j ≤ 1 := by
    intro s j; show (if s j = true then 1 else 0) ≤ 1; split <;> omega
  have back : ∀ p, (∀ j, p j ≤ 1) → at' ((sees 2 fun _ => 1).read p) = p := by
    intro p h; funext j
    show (if decide (1 ≤ p j) = true then 1 else 0) = p j
    have := h j
    by_cases e : 1 ≤ p j
    · simp [e]; omega
    · simp [e]; omega
  refine realizes (fun p h => ((legal p).mp h).2)
    (fun s hs => ⟨at' s,(legal _).mpr ⟨low s,by rw [seen]; exact hs⟩,seen s⟩) ?_ ?_
  · intro p q lp lq e
    have : p = q := by
      rw [← back p lp.low,← back q lq.low,e]
    subst this; exact .stop _
  · intro s t v hs ht f
    refine ⟨at' s,at' t,(legal _).mpr ⟨low s,by rw [seen]; exact hs⟩,
      (legal _).mpr ⟨low t,by rw [seen]; exact ht⟩,seen s,seen t,?_,?_⟩
    · have h := f.1
      show (if t v = true then 1 else 0) = (if s v = true then 1 else 0) + 1 ∨
        (if s v = true then 1 else 0) = (if t v = true then 1 else 0) + 1
      revert h
      cases s v <;> cases t v <;> simp
    · intro j ne
      show (if t j = true then 1 else 0) = if s j = true then 1 else 0
      rw [f.2 j ne]

/-! ## Every rule on two or more switches -/

/-- **Every rule on `n ≥ 2` switches is realized exactly by `n` straight bars.** All bars are
visible, every track has one cut, and no track has more than `3n²·2ⁿ` positions. -/
theorem every_rule_bars {n : Nat} (hn : 2 ≤ n) (R : (Fin n → Bool) → Prop) :
    ∃ (M : Machine (Fin n)) (c : Fin n → Nat),
      (∀ i, 0 < c i ∧ c i ≤ M.top i ∧ M.top i < 3 * (n*n) * 2^n) ∧
      Realizes M (sees n c) R := by
  have h : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases h with rfl | rfl | h
  · refine ⟨duo R,fun _ => 1,?_,duo_exact R⟩
    intro _
    show 0 < 1 ∧ 1 ≤ 1 ∧ 1 < 3*(2*2)*2^2
    decide
  · obtain ⟨w,e⟩ := trio_exact R
    refine ⟨trio w,cut3,?_,e⟩
    intro i
    match i with
    | ⟨0,_⟩ => show 0 < 1 ∧ 1 ≤ 1 ∧ 1 < 3*(3*3)*2^3; decide
    | ⟨1,_⟩ => show 0 < 2 ∧ 2 ≤ 3 ∧ 3 < 3*(3*3)*2^3; decide
    | ⟨2,_⟩ => show 0 < 2 ∧ 2 ≤ 3 ∧ 3 < 3*(3*3)*2^3; decide
  · refine ⟨bars n _,fun _ => cut n,?_,bars_exact h R⟩
    intro _
    have pos : 0 < n := by omega
    have a := size_pos pos
    have b : 0 < cut n := Nat.mul_pos (len_pos pos) (Nat.pos_pow_of_pos _ (by omega))
    have c : cut n < size n := by
      unfold cut size
      exact Nat.mul_lt_mul_of_pos_left (pow_up (by omega)) (len_pos pos)
    have d : size n = 3 * (n*n) * 2^n := rfl
    show 0 < cut n ∧ cut n ≤ size n - 1 ∧ size n - 1 < 3 * (n*n) * 2^n
    omega

end
end EveryRuleBars
