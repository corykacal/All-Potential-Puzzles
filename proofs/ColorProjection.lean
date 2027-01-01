import Init

/-!
Two projections of the same pair of marked masses, allowing independent
rival labels and masses in the two witnesses. Heights and marks are scaled
by their common denominators, so the argument requires no division.
The only scalar assumptions are the displayed additive laws. They are
verified below for integer numerators. Real analysis, the realization of
the tests by solid parts, and the deformation argument are external.
-/
namespace ColorProjection

class Mass (M : Type) extends Add M, OfNat M 0 where
  scale : Int → M → M
  assoc : ∀ x y z : M, x + y + z = x + (y + z)
  comm : ∀ x y : M, x + y = y + x
  right : ∀ x : M, x + 0 = x
  cancel : ∀ {x y z : M}, x + z = y + z → x = y
  mul : ∀ a b x, scale a (scale b x) = scale (a*b) x
  dist : ∀ a x y, scale a (x+y) = scale a x + scale a y
  plus : ∀ a b x, scale (a+b) x = scale a x + scale b x
  one : ∀ x, scale 1 x = x
  zero : ∀ x, scale 0 x = 0
  faithful : ∀ {a b x}, x ≠ 0 → scale a x = scale b x → a = b

instance : Mass Int where
  scale := Int.mul
  assoc := Int.add_assoc
  comm := Int.add_comm
  right := Int.add_zero
  cancel := by intros; omega
  mul := fun a b x => (Int.mul_assoc a b x).symm
  dist := Int.mul_add
  plus := Int.add_mul
  one := Int.one_mul
  zero := Int.zero_mul
  faithful := fun nz eq => Int.eq_of_mul_eq_mul_right nz eq

open Mass
variable {M : Type} [Mass M]

theorem scale_zero (a : Int) : scale a (0 : M) = 0 := by
  rw [← zero (0 : M),mul,Int.mul_zero,zero]

theorem scaled_nonzero {a : Int} {x : M} (ha : a ≠ 0) (hx : x ≠ 0) :
    scale a x ≠ 0 := fun h => ha (faithful hx (h.trans (zero x).symm))

theorem shuffle (x y z w : M) : (x+y)+(z+w) = (x+z)+(y+w) := by
  rw [assoc,← assoc y,comm y z,assoc z,assoc]

theorem remove (a c : Int) (x : M) : scale (a-c) x + scale c x = scale a x := by
  rw [← plus,Int.sub_add_cancel]

structure View where
  i : Int
  j : Int
  k : Int

def height (c : View) (x y z : M) := scale c.i x + scale c.j y + scale c.k z

theorem height_split (c : View) (x y z : M) :
    height c x y z =
    (scale (c.i-c.k) x + scale (c.j-c.k) y) + scale c.k (x+y+z) := by
  rw [dist,dist,← assoc,shuffle,remove,remove]
  rfl

structure Pose (M : Type) where
  a : Int
  b : Int
  x : M
  y : M
  z : M

def Match (c : View) (p r : Pose M) : Prop :=
  scale p.a p.x = scale r.a r.x ∧ scale p.b p.y = scale r.b r.y ∧
  p.x + p.y + p.z = r.x + r.y + r.z ∧
  height c p.x p.y p.z = height c r.x r.y r.z

def U (p r : Pose M) := (p.a-r.a)*r.b
def V (p r : Pose M) := (p.b-r.b)*r.a

def Balance (x y : M) (u v : Int) := scale u x + scale v y = 0

theorem transport (a b t u : Int) (x x' : M) (h : scale a x = scale t x') :
    scale (b*((a-t)*u)) x + scale (t*u) (scale b x) = scale (t*u) (scale b x') := by
  have e (z : Int) : (z*u)*b = b*(z*u) := Int.mul_comm _ _
  rw [mul,mul,e,← plus,← Int.mul_add,← Int.add_mul,Int.sub_add_cancel,
    Int.mul_comm a u,Int.mul_comm t u,← mul,← mul,← mul,← mul,h]

theorem projected {c : View} {p r : Pose M} (h : Match c p r) :
    Balance p.x p.y ((c.i-c.k)*U p r) ((c.j-c.k)*V p r) := by
  rcases h with ⟨hx,hy,total,eq⟩
  rw [height_split,height_split,total] at eq
  have proj := cancel eq
  let a := c.i-c.k
  let b := c.j-c.k
  unfold Balance U V
  apply cancel (z := scale (r.a*r.b) (scale a p.x + scale b p.y))
  rw [comm (0 : M),right,dist,shuffle]
  rw [transport p.a a r.a r.b _ _ hx]
  rw [Int.mul_comm r.a r.b,transport p.b b r.b r.a _ _ hy,← dist,← proj,dist]

theorem amplify {x y : M} {u v : Int} (h : Balance x y u v) (k : Int) :
    Balance x y (k*u) (k*v) := by
  unfold Balance at *
  rw [← mul,← mul,← dist,h,scale_zero]

theorem eliminate {x y : M} {u v u' v' : Int} (hx : x ≠ 0)
    (h : Balance x y u v) (g : Balance x y u' v') : u'*v = v'*u := by
  have f := amplify h v'
  have s := amplify g v
  unfold Balance at f s
  rw [Int.mul_comm v v',Int.mul_comm v u'] at s
  exact faithful hx (cancel (s.trans f.symm))

theorem simultaneous_zero {x y : M} {u v : Int} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Balance x y u v) : u = 0 ↔ v = 0 := by
  unfold Balance at h
  constructor
  · intro e
    rw [e,zero,comm,right] at h
    exact faithful hy (h.trans (zero y).symm)
  · intro e
    rw [e,zero,right] at h
    exact faithful hx (h.trans (zero x).symm)

inductive Layout
  | pair12 | pair13 | pair23 | many

/-- The first three layouts read the omitted mass, then the shared
    weighted sum. The last uses the two pair-specific weighted sums.
    All heights use indices i, j, apex, in that order. -/
def first : Layout → View
  | .many => ⟨1,1,0⟩
  | _ => ⟨0,0,1⟩

def second (q : Nat) : Layout → View
  | .pair12 => ⟨q,1,0⟩
  | .pair13 => ⟨q,0,1⟩
  | .pair23 => ⟨1,0,q⟩
  | .many => ⟨1,q,0⟩

theorem first_balance {l : Layout} {p r : Pose M} (h : Match (first l) p r) :
    Balance p.x p.y (U p r) (V p r) := by
  have b := projected h
  cases l <;> first | (simpa [first] using b) | (simpa [first] using amplify b (-1))

/-- An equality of cross products, valid even before excluding zero
    factors. The two witness poses r and s need not be the same. -/
theorem cross {l : Layout} {q : Nat} {p r s : Pose M}
    (hx : p.x ≠ 0) (h : Match (first l) p r) (g : Match (second q l) p s) :
    ((second q l).i - (second q l).k)*(U p s * V p r) =
    ((second q l).j - (second q l).k)*(V p s * U p r) := by
  simpa only [Int.mul_assoc] using eliminate hx (first_balance h) (projected g)

/-- No small numerator and denominator can give this slope.
    Testing cross multiplication avoids choosing a reduced fraction. -/
def Clean (c : View) (k : Nat) : Prop :=
  ∀ x y : Int, x.natAbs ≤ k → y.natAbs ≤ k →
    (c.i-c.k)*x = (c.j-c.k)*y → x = 0 ∧ y = 0

theorem gap {k : Nat} {a x y : Int} (large : k < a.natAbs)
    (small : y.natAbs ≤ k) (e : a*x = y) : x = 0 ∧ y = 0 := by
  by_cases z : x = 0
  · rw [z,Int.mul_zero] at e
    exact ⟨z,e.symm⟩
  · have h := Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr z)
    rw [← Int.natAbs_mul,e] at h
    omega

theorem clean_second {q k : Nat} (large : k + 1 < q) (l : Layout) :
    Clean (second q l) k := by
  intro x y hx hy e
  cases l with
  | pair12 =>
    simp [second] at e
    exact gap (by omega) hy e
  | pair13 =>
    simp [second] at e
    have g := gap (by omega) (show (-y).natAbs ≤ k by omega) e
    omega
  | pair23 =>
    change (1-(q : Int))*x = (0-(q : Int))*y at e
    rw [Int.sub_mul,Int.sub_mul,Int.one_mul,Int.zero_mul] at e
    have eq : (q : Int)*(x-y) = x := by rw [Int.mul_sub]; omega
    have g := gap (by omega) hx eq
    omega
  | many =>
    simp [second] at e
    exact And.symm (gap (by omega) hx e.symm)

theorem clean_nonzero {c : View} {k : Nat} (hk : 1 ≤ k) (ok : Clean c k) :
    c.i-c.k ≠ 0 ∧ c.j-c.k ≠ 0 := by
  constructor
  · intro e
    have h := ok 1 0 (by omega) (by omega) (by simp [e])
    exact absurd h.1 (by decide)
  · intro e
    have h := ok 0 1 (by omega) (by omega) (by simp [e])
    exact absurd h.2 (by decide)

/-- Labels may be arbitrary integers in [lo,hi] with positive value.
    Primality is unnecessary for the projection argument. -/
def Bounded (lo hi : Nat) (p : Pose M) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ (lo : Int) ≤ p.a ∧ p.a ≤ (hi : Int) ∧
  (lo : Int) ≤ p.b ∧ p.b ≤ (hi : Int)

def limit (lo hi : Nat) := ((hi-lo)*hi)^2

omit [Mass M] in
theorem coeff_bounds {lo hi : Nat} {p r : Pose M} (hp : Bounded lo hi p)
    (hr : Bounded lo hi r) :
    (U p r).natAbs ≤ (hi-lo)*hi ∧ (V p r).natAbs ≤ (hi-lo)*hi := by
  unfold Bounded at hp hr
  simp only [U,V,Int.natAbs_mul]
  constructor <;> apply Nat.mul_le_mul <;> omega

omit [Mass M] in
theorem product_bounds {lo hi : Nat} {p r s : Pose M} (hp : Bounded lo hi p)
    (hr : Bounded lo hi r) (hs : Bounded lo hi s) :
    (U p s * V p r).natAbs ≤ limit lo hi ∧
    (V p s * U p r).natAbs ≤ limit lo hi := by
  obtain ⟨ur,vr⟩ := coeff_bounds hp hr
  obtain ⟨us,vs⟩ := coeff_bounds hp hs
  simp only [limit,Nat.pow_two,Int.natAbs_mul]
  exact ⟨Nat.mul_le_mul us vr,Nat.mul_le_mul vs ur⟩

theorem coarse_bound (P : Nat) : limit 0 P = P^4 := by
  simp only [limit,Nat.sub_zero,Nat.pow_two,Nat.pow_succ,Nat.pow_zero,
    Nat.one_mul,Nat.mul_assoc]

theorem cancel_scale {a : Int} {x y : M} (ha : a ≠ 0)
    (eq : scale a x = scale a y) : x = y := by
  have inverse (z : M) : z + scale (-1) z = 0 := by
    have add := plus 1 (-1) z
    rw [show (1 : Int)+ -1 = 0 by decide,zero,one] at add
    exact add.symm
  have h : scale a (x + scale (-1) y) = 0 := by
    rw [dist,mul,Int.mul_comm a (-1),← mul,eq,inverse]
  have h0 : x + scale (-1) y = 0 := by
    by_cases z : x + scale (-1) y = 0
    · exact z
    · exact False.elim (scaled_nonzero ha z h)
  exact cancel (h0.trans (inverse y).symm)

theorem recover {lo hi : Nat} {p r : Pose M} {c : View}
    (hr : Bounded lo hi r) (h : Match c p r)
    (u : U p r = 0) (v : V p r = 0) : p = r := by
  have ra : r.a ≠ 0 := Int.ne_of_gt hr.1
  have rb : r.b ≠ 0 := Int.ne_of_gt hr.2.1
  have ea := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp u).resolve_right rb)
  have eb := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp v).resolve_right ra)
  rcases h with ⟨hx,hy,tot,_⟩
  rw [ea] at hx
  rw [eb] at hy
  have ex := cancel_scale ra hx
  have ey := cancel_scale rb hy
  rw [ex,ey,comm _ p.z,comm _ r.z] at tot
  have ez := cancel tot
  cases p
  cases r
  cases ea
  cases eb
  cases ex
  cases ey
  cases ez
  rfl

/-- Stronger than exclusion of a forbidden pair: one of the two
    witnesses must be exactly the actual pose, including its masses. -/
theorem one_true_of_products {lo hi : Nat} {l : Layout} {c : View} {p r s : Pose M}
    (hr : Bounded lo hi r) (hs : Bounded lo hi s)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (h : Match (first l) p r) (g : Match c p s)
    (x0 : U p s * V p r = 0) (y0 : V p s * U p r = 0) : p = r ∨ p = s := by
  have both := simultaneous_zero hx hy (first_balance h)
  by_cases u : U p r = 0
  · exact Or.inl (recover hr h u (both.mp u))
  · have v : V p r ≠ 0 := fun z => u (both.mpr z)
    exact Or.inr (recover hs g ((Int.mul_eq_zero.mp x0).resolve_right v)
      ((Int.mul_eq_zero.mp y0).resolve_right u))

theorem one_true {lo hi : Nat} {l : Layout} {c : View} {p r s : Pose M}
    (ok : Clean c (limit lo hi)) (hp : Bounded lo hi p)
    (hr : Bounded lo hi r) (hs : Bounded lo hi s)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (h : Match (first l) p r) (g : Match c p s) : p = r ∨ p = s := by
  have eq : (c.i-c.k)*(U p s * V p r) = (c.j-c.k)*(V p s * U p r) := by
    simpa only [Int.mul_assoc] using eliminate hx (first_balance h) (projected g)
  obtain ⟨x,y⟩ := product_bounds hp hr hs
  obtain ⟨x0,y0⟩ := ok _ _ x y eq
  exact one_true_of_products hr hs hx hy h g x0 y0

theorem two_views {lo hi q : Nat} {l : Layout} {p r s : Pose M}
    (large : limit lo hi + 1 < q)
    (hp : Bounded lo hi p) (hr : Bounded lo hi r) (hs : Bounded lo hi s)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (h : Match (first l) p r) (g : Match (second q l) p s) : p = r ∨ p = s :=
  one_true (clean_second large l) hp hr hs hx hy h g

/-! Using two prime coefficients in place of a fourth power. -/

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_product {p : Nat} (hp : Prime p) {a b : Int}
    (h : (p : Int) ∣ a*b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_ofNat,Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs,Int.natAbs_ofNat]
  rcases hp.2 _ (Nat.gcd_dvd_left p a.natAbs) with eq | eq
  · right
    have d := Nat.dvd_gcd (Nat.dvd_mul_right p b.natAbs) h
    rw [Nat.gcd_mul_right,eq,Nat.one_mul] at d
    exact d
  · left
    rw [← eq]
    exact Nat.gcd_dvd_right _ _

theorem prime_distinct {p r : Nat} (hp : Prime p) (hr : Prime r) (ne : p ≠ r) :
    ¬ (p : Int) ∣ (r : Int) := by
  intro h
  rcases hr.2 p (Int.ofNat_dvd.mp h) with e|e
  · exact absurd e (by have := hp.1; omega)
  · exact ne e

def Avoids (p : Nat) (x : Int) : Prop := (p : Int) ∣ x → x = 0

theorem avoids_small {p : Nat} {x : Int} (h : x.natAbs < p) : Avoids p x := by
  intro dvd
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_ofNat] at dvd
  by_cases e : x = 0
  · exact e
  · have := Nat.le_of_dvd (Int.natAbs_pos.mpr e) dvd
    omega

theorem avoids_mul {p : Nat} {x y : Int} (hp : Prime p)
    (hx : Avoids p x) (hy : Avoids p y) : Avoids p (x*y) := by
  intro dvd
  rcases prime_product hp dvd with e|e
  · rw [hx e,Int.zero_mul]
  · rw [hy e,Int.mul_zero]

omit [Mass M] in
theorem avoids_coeff {lo hi m : Nat} {p r : Pose M} (hm : Prime m) (big : hi < m)
    (hp : Bounded lo hi p) (hr : Bounded lo hi r) :
    Avoids m (U p r) ∧ Avoids m (V p r) := by
  unfold Bounded at hp hr
  constructor <;> apply avoids_mul hm <;> apply avoids_small <;> omega

def primeView (m n : Nat) : Layout → View
  | .pair12 => ⟨m,n,0⟩
  | .pair13 => ⟨m,0,n⟩
  | .pair23 => ⟨n,0,m⟩
  | .many => ⟨1,m,0⟩

theorem prime_zero {m n : Nat} {x y : Int}
    (hm : Prime m) (hn : Prime n) (ne : m ≠ n)
    (avoid : Avoids m x) (h : (n : Int)*x = (m : Int)*y) :
    x = 0 ∧ y = 0 := by
  have d : (m : Int) ∣ (n : Int)*x := h.symm ▸ Int.dvd_mul_right (m : Int) y
  have eq := avoid ((prime_product hm d).resolve_left (prime_distinct hm hn ne))
  rw [eq,Int.mul_zero] at h
  exact ⟨eq,(Int.mul_eq_zero.mp h.symm).resolve_left (by have := hm.1; omega)⟩

theorem prime_shift {m n : Nat} {x y : Int}
    (hm : Prime m) (hn : Prime n) (ne : m ≠ n)
    (avoid : Avoids m x) (h : ((n : Int)-m)*x = (0-(m : Int))*y) :
    x = 0 ∧ y = 0 := by
  rw [Int.sub_mul,Int.sub_mul,Int.zero_mul] at h
  have e : (n : Int)*x = (m : Int)*(x-y) := by rw [Int.mul_sub]; omega
  have z := prime_zero hm hn ne avoid e
  omega

theorem prime_cross {m n : Nat} {x y : Int} {l : Layout}
    (hm : Prime m) (hn : Prime n) (ne : m ≠ n)
    (mx : Avoids m x) (nx : Avoids n x) (my : Avoids m y)
    (e : ((primeView m n l).i - (primeView m n l).k)*x =
         ((primeView m n l).j - (primeView m n l).k)*y) :
    x = 0 ∧ y = 0 := by
  cases l with
  | pair12 =>
    simp only [primeView,Int.sub_zero] at e
    exact (prime_zero hm hn ne my e.symm).symm
  | pair13 => exact prime_shift hn hm (Ne.symm ne) nx e
  | pair23 => exact prime_shift hm hn ne mx e
  | many =>
    simp only [primeView,Int.sub_zero,Int.one_mul] at e
    have z := mx ⟨y,e⟩
    rw [z] at e
    exact ⟨z,(Int.mul_eq_zero.mp e.symm).resolve_left (by have := hm.1; omega)⟩

theorem prime_views {lo hi m n : Nat} {l : Layout} {p r s : Pose M}
    (hm : Prime m) (hn : Prime n) (ne : m ≠ n) (lm : hi < m) (ln : hi < n)
    (hp : Bounded lo hi p) (hr : Bounded lo hi r) (hs : Bounded lo hi s)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (h : Match (first l) p r) (g : Match (primeView m n l) p s) :
    p = r ∨ p = s := by
  obtain ⟨rm,sm⟩ := avoids_coeff hm lm hp hr
  obtain ⟨_,sn⟩ := avoids_coeff hn ln hp hr
  obtain ⟨um,vm⟩ := avoids_coeff hm lm hp hs
  obtain ⟨un,_⟩ := avoids_coeff hn ln hp hs
  have eq := eliminate hx (first_balance h) (projected g)
  rw [Int.mul_assoc,Int.mul_assoc] at eq
  have zeroes := prime_cross (l := l) hm hn ne
    (avoids_mul hm um sm) (avoids_mul hn un sn) (avoids_mul hm vm rm) eq
  exact one_true_of_products hr hs hx hy h g zeroes.1 zeroes.2

/-! Quantify the union of candidate triangles and their faces. The
    supplied predicate valid can impose positivity, unit total, and the
    correct single-color marks. For active pairs it must bound the labels.
    At zero mass the corresponding unused label is immaterial. -/

def Joint (allowed : Int → Int → Prop) (p : Pose M) : Prop :=
  p.x = 0 ∨ p.y = 0 ∨ allowed p.a p.b

def Pass (valid : Pose M → Prop) (allowed : Int → Int → Prop)
    (c : View) (p : Pose M) : Prop :=
  ∃ r, valid r ∧ Joint allowed r ∧ Match c p r

def Bounds (lo hi : Nat) (valid : Pose M → Prop) : Prop :=
  ∀ r, valid r → r.x ≠ 0 → r.y ≠ 0 → Bounded lo hi r

theorem direct {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} (ok : valid p) (good : Joint allowed p) (c : View) :
    Pass valid allowed c p := ⟨p,ok,good,rfl,rfl,rfl,rfl⟩

theorem positive_witness {c : View} {p r : Pose M} {lo hi : Nat}
    (hp : Bounded lo hi p) (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (h : Match c p r) : r.x ≠ 0 ∧ r.y ≠ 0 := by
  constructor
  · intro eq
    exact scaled_nonzero (Int.ne_of_gt hp.1) hx
      (h.1.trans (by rw [eq,scale_zero]))
  · intro eq
    exact scaled_nonzero (Int.ne_of_gt hp.2.1) hy
      (h.2.1.trans (by rw [eq,scale_zero]))

theorem union_iff {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} {c d : View} {lo hi : Nat}
    (bounds : Bounds lo hi valid) (ok : valid p)
    (eliminateRivals : ∀ r s : Pose M, Bounded lo hi p → Bounded lo hi r →
      Bounded lo hi s → p.x ≠ 0 → p.y ≠ 0 → Match c p r → Match d p s →
      p = r ∨ p = s) :
    Pass valid allowed c p ∧ Pass valid allowed d p ↔ Joint allowed p := by
  constructor
  · rintro ⟨⟨r,vr,ar,hr⟩,⟨s,vs,as',hs⟩⟩
    by_cases hx : p.x = 0
    · exact Or.inl hx
    by_cases hy : p.y = 0
    · exact Or.inr (Or.inl hy)
    have bp := bounds p ok hx hy
    obtain ⟨rx,ry⟩ := positive_witness bp hx hy hr
    obtain ⟨sx,sy⟩ := positive_witness bp hx hy hs
    rcases eliminateRivals r s bp (bounds r vr rx ry) (bounds s vs sx sy)
        hx hy hr hs with e|e
    · exact e.symm ▸ ar
    · exact e.symm ▸ as'
  · exact fun good => ⟨direct ok good c,direct ok good d⟩

theorem projection_iff {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} {lo hi q : Nat} (l : Layout)
    (large : limit lo hi + 1 < q) (bounds : Bounds lo hi valid) (ok : valid p) :
    Pass valid allowed (first l) p ∧ Pass valid allowed (second q l) p ↔
    Joint allowed p :=
  union_iff bounds ok (fun _ _ => two_views large)

theorem paper_iff {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} {P q : Nat} (l : Layout)
    (large : P^4 + 1 < q) (bounds : Bounds 0 P valid) (ok : valid p) :
    Pass valid allowed (first l) p ∧ Pass valid allowed (second q l) p ↔
    Joint allowed p :=
  projection_iff l (by rw [coarse_bound]; exact large) bounds ok

theorem prime_iff {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} {lo hi m n : Nat} (l : Layout)
    (hm : Prime m) (hn : Prime n) (ne : m ≠ n) (lm : hi < m) (ln : hi < n)
    (bounds : Bounds lo hi valid) (ok : valid p) :
    Pass valid allowed (first l) p ∧ Pass valid allowed (primeView m n l) p ↔
    Joint allowed p :=
  union_iff bounds ok (fun _ _ => prime_views hm hn ne lm ln)

/-! A numerical false hit with common mass denominator 43. Here the
    labels 2,3 refer to A,B and 13,23 to AB,BC, respectively. -/

def actual : Pose Int := ⟨2,23,30,13,0⟩
def decoy : Pose Int := ⟨3,13,20,23,0⟩

def possible (p : Pose Int) : Prop :=
  (p.a = 2 ∨ p.a = 3) ∧ (p.b = 13 ∨ p.b = 23) ∧
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.x + p.y + p.z = 43

def related (a b : Int) := a = 3 ∨ b = 13

theorem example_bounds : Bounds 2 23 possible := by
  intro p h _ _
  unfold possible at h
  unfold Bounded
  omega

theorem single_false_hit :
    possible actual ∧ possible decoy ∧ ¬ Joint related actual ∧
    Match (first .pair12) actual decoy ∧ Pass possible related (first .pair12) actual := by
  have alt : possible decoy := by unfold possible; decide
  have eq : Match (first .pair12) actual decoy := by unfold Match; decide
  have good : Joint related decoy := by unfold Joint related; decide
  exact ⟨by unfold possible; decide,alt,by unfold Joint related; decide,eq,
    decoy,alt,good,eq⟩

theorem example_gap (c : View) :
    height c actual.x actual.y actual.z - height c decoy.x decoy.y decoy.z =
    10*(c.i-c.j) := by
  change c.i*30+c.j*13+c.k*0-(c.i*20+c.j*23+c.k*0) = _
  omega

theorem example_rejected {q : Nat} (large : limit 2 23 + 1 < q) :
    ¬ Pass possible related (second q .pair12) actual := by
  obtain ⟨ok,_,bad,_,hit⟩ := single_false_hit
  exact fun h => bad ((projection_iff _ large example_bounds ok).mp ⟨hit,h⟩)

theorem small_primes_reject : ¬ Pass possible related (primeView 29 31 .pair12) actual := by
  have prime_test (p : Nat) (lo : 1 < p)
      (check : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) : Prime p := by
    refine ⟨lo,?_⟩
    intro d h
    have hd := Nat.le_of_dvd (show 0 < p by omega) h
    exact check ⟨d,by omega⟩ h
  have hm := prime_test 29 (by decide) (by decide)
  have hn := prime_test 31 (by decide) (by decide)
  obtain ⟨ok,_,bad,_,hit⟩ := single_false_hit
  intro h
  exact bad ((prime_iff .pair12 hm hn (by decide) (by decide) (by decide)
    example_bounds ok).mp ⟨hit,h⟩)

/-- The construction for more colors only needs one prime coefficient. -/
theorem many_prime_iff {valid : Pose M → Prop} {allowed : Int → Int → Prop}
    {p : Pose M} {lo hi m : Nat}
    (hm : Prime m) (lm : hi < m) (bounds : Bounds lo hi valid) (ok : valid p) :
    Pass valid allowed (first .many) p ∧ Pass valid allowed (second m .many) p ↔
    Joint allowed p := by
  apply union_iff bounds ok
  intro r s hp hr hs hx hy h g
  have eq := cross hx h g
  simp only [second,Int.sub_zero,Int.one_mul] at eq
  have avoid := avoids_mul hm (avoids_coeff hm lm hp hs).1 (avoids_coeff hm lm hp hr).2
  have x0 := avoid ⟨_,eq⟩
  rw [x0] at eq
  have y0 := (Int.mul_eq_zero.mp eq.symm).resolve_left (by have := hm.1; omega)
  exact one_true_of_products hr hs hx hy h g x0 y0

/-- Different colors may reuse labels. Each needs injectivity only on
    its own vertices. At positive masses the accepted relation on labels
    is then exactly the desired relation on the two selected vertices. -/
def allowedLabels {I J : Type} (a : I → Int) (b : J → Int) (edge : I → J → Prop)
    (u v : Int) : Prop :=
  ∃ i j, edge i j ∧ a i = u ∧ b j = v

theorem labels_iff {I J : Type} {a : I → Int} {b : J → Int} {edge : I → J → Prop}
    (ia : ∀ i j, a i = a j → i = j) (ib : ∀ i j, b i = b j → i = j)
    (p : Pose M) (i : I) (j : J) (ha : p.a = a i) (hb : p.b = b j)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0) : Joint (allowedLabels a b edge) p ↔ edge i j := by
  constructor
  · rintro (zeroX|zeroY|⟨i',j',h,e,f⟩)
    · exact False.elim (hx zeroX)
    · exact False.elim (hy zeroY)
    · rw [← ia i' i (e.trans ha),← ib j' j (f.trans hb)]
      exact h
  · exact fun h => Or.inr (Or.inr ⟨i,j,h,ha.symm,hb.symm⟩)

/-! A family forcing a false hit for any nondegenerate single view.
    For the vertices and edges of a triangle, forbidden pairs form
    a permutation of a three-by-three array. Order the rows and columns
    by weighted labels, in opposite directions. -/

def StrictPair (f : Fin 3 → Fin 3) (i j k : Fin 3) :=
  (i < j ∧ f i < k) ∨ (j < i ∧ k < f i)

theorem permutation_witness (f : Fin 3 → Fin 3) (inj : ∀ i j, f i = f j → i = j) :
    ∃ i j k, StrictPair f i j k ∧ f j ≠ k := by
  by_cases top : f 0 = 2
  · by_cases bot : f 2 = 0
    · have mid : f 1 ≠ 0 := fun e => absurd (inj 1 2 (e.trans bot.symm)) (by decide)
      exact ⟨1,0,0,Or.inr ⟨by decide,by omega⟩,by omega⟩
    · exact ⟨2,0,0,Or.inr ⟨by decide,by omega⟩,by omega⟩
  · by_cases mid : f 1 = 2
    · exact ⟨0,2,2,Or.inl ⟨by decide,by omega⟩,
        fun e => absurd (inj 2 1 (e.trans mid.symm)) (by decide)⟩
    · exact ⟨0,1,2,Or.inl ⟨by decide,by omega⟩,mid⟩

theorem positive_balance {d e : Int} (opp : (d < 0 ∧ 0 < e) ∨ (e < 0 ∧ 0 < d)) :
    ∃ x y : Int, 0 < x ∧ 0 < y ∧ d*x + e*y = 0 := by
  rcases opp with h|h
  · exact ⟨e,-d,h.2,by omega,by rw [Int.mul_neg,Int.mul_comm e d]; omega⟩
  · exact ⟨-e,d,by omega,h.2,by rw [Int.mul_neg,Int.mul_comm e d]; omega⟩

/-- The two mass triples have equal totals. Dividing both triples by
    this positive total gives barycentric coordinates. -/
theorem fabricate_match (c : View) (a b r s x y : Int)
    (h : ((c.i-c.k)*a - (c.i-c.k)*r)*x + ((c.j-c.k)*b - (c.j-c.k)*s)*y = 0) :
    Match c (⟨a,b,r*x,s*y,a*x+b*y⟩ : Pose Int) ⟨r,s,a*x,b*y,r*x+s*y⟩ := by
  have total : r*x+s*y+(a*x+b*y) = a*x+b*y+(r*x+s*y) := Int.add_comm _ _
  refine ⟨?_,?_,total,?_⟩
  · change a*(r*x) = r*(a*x)
    ac_rfl
  · change b*(s*y) = s*(b*y)
    ac_rfl
  · change height c (r*x) (s*y) (a*x+b*y) = height c (a*x) (b*y) (r*x+s*y)
    rw [height_split,height_split,total]
    rw [Int.sub_mul _ _ x,Int.sub_mul _ _ y] at h
    simp only [Int.mul_assoc] at h
    apply congrArg (fun z : Int => z + scale c.k (a*x+b*y+(r*x+s*y)))
    change (c.i-c.k)*(r*x)+(c.j-c.k)*(s*y) = (c.i-c.k)*(a*x)+(c.j-c.k)*(b*y)
    omega

theorem triangle_obstruction (c : View) (a b : Fin 3 → Int)
    (positive : ∀ i, 0 < a i ∧ 0 < b i)
    (rows : ∀ i j, i < j → (c.i-c.k)*a i < (c.i-c.k)*a j)
    (cols : ∀ i j, i < j → (c.j-c.k)*b j < (c.j-c.k)*b i)
    (f : Fin 3 → Fin 3) (inj : ∀ i j, f i = f j → i = j) :
    ∃ i j k, f j ≠ k ∧ ∃ x y z x' y' z' : Int,
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      Match c (⟨a i,b (f i),x,y,z⟩ : Pose Int) ⟨a j,b k,x',y',z'⟩ := by
  obtain ⟨i,j,k,order,allowed⟩ := permutation_witness f inj
  let d := (c.i-c.k)*a i - (c.i-c.k)*a j
  let e := (c.j-c.k)*b (f i) - (c.j-c.k)*b k
  have opp : (d < 0 ∧ 0 < e) ∨ (e < 0 ∧ 0 < d) := by
    dsimp only [d,e]
    rcases order with ⟨u,v⟩|⟨u,v⟩
    · have h := rows i j u
      have g := cols _ _ v
      omega
    · have h := rows j i u
      have g := cols _ _ v
      omega
  obtain ⟨x,y,hx,hy,eq⟩ := positive_balance opp
  have ux := Int.mul_pos (positive j).1 hx
  have uy := Int.mul_pos (positive k).2 hy
  have vx := Int.mul_pos (positive i).1 hx
  have vy := Int.mul_pos (positive (f i)).2 hy
  exact ⟨i,j,k,allowed,a j*x,b k*y,a i*x+b (f i)*y,a i*x,b (f i)*y,a j*x+b k*y,
    ux,uy,by omega,vx,vy,by omega,fabricate_match c _ _ _ _ _ _ eq⟩

/-- If either coefficient equals the apex coefficient, change just
    that label and compensate with the corresponding mass. -/
theorem degenerate_obstruction (c : View) (a b : Fin 3 → Int)
    (positive : ∀ i, 0 < a i ∧ 0 < b i) (flat : c.i = c.k ∨ c.j = c.k)
    (f : Fin 3 → Fin 3) (inj : ∀ i j, f i = f j → i = j) :
    ∃ i j k, f j ≠ k ∧ ∃ x y z x' y' z' : Int,
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      Match c (⟨a i,b (f i),x,y,z⟩ : Pose Int) ⟨a j,b k,x',y',z'⟩ := by
  have different : f 0 ≠ f 1 := fun e => absurd (inj 0 1 e) (by decide)
  have sol : ∃ j k, f j ≠ k ∧
      ((c.i-c.k)*a 0 - (c.i-c.k)*a j)*1 +
      ((c.j-c.k)*b (f 0) - (c.j-c.k)*b k)*1 = 0 := by
    rcases flat with e|e
    · exact ⟨1,f 0,Ne.symm different,by simp [e]⟩
    · exact ⟨0,f 1,different,by simp [e]⟩
  obtain ⟨j,k,allowed,eq⟩ := sol
  have h := fabricate_match c (a 0) (b (f 0)) (a j) (b k) 1 1 eq
  simp only [Int.mul_one] at h
  have ux := (positive j).1
  have uy := (positive k).2
  have vx := (positive 0).1
  have vy := (positive (f 0)).2
  exact ⟨0,j,k,allowed,a j,b k,a 0+b (f 0),a 0,b (f 0),a j+b k,
    ux,uy,by omega,vx,vy,by omega,h⟩

end ColorProjection
