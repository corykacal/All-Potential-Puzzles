prelude
import Init

/-! Omission costs for lab/three_clocks.py. Distances count letters,
    each worth four tilts in that model. The input is a centered full
    residue and centered residues modulo the surviving products. The
    mapping from physical trays to residues is outside this file. -/

namespace ClockGap

def d (t : Int) := if 0 < t then 2*t-1 else -2*t
def centered (N t : Int) := -N < 2*t ∧ 2*t < N
def odd (n : Int) := ∃ h : Int, n = 2*h+1

structure Omit (n N T z : Int) : Prop where
  full : centered (n*N) T
  part : centered N z
  same : N ∣ T-z

variable {n N T z m a b c : Int}

private theorem multiples (hn : 0 < N) {v : Int} (dv : N ∣ v)
    {k : Int} (lo : -(N*(k+1)) < v) (hi : v < N*(k+1)) :
    -(N*k) ≤ v ∧ v ≤ N*k := by
  obtain ⟨u,rfl⟩ := dv
  have non : 0 ≤ N := by omega
  constructor
  · by_cases h : u ≤ -(k+1)
    · have bad := Int.mul_le_mul_of_nonneg_left h non
      rw [Int.mul_neg] at bad
      omega
    have good := Int.mul_le_mul_of_nonneg_left (show -k ≤ u by omega) non
    rw [Int.mul_neg] at good
    exact good
  · by_cases h : k+1 ≤ u
    · have bad := Int.mul_le_mul_of_nonneg_left h non
      omega
    exact Int.mul_le_mul_of_nonneg_left (by omega) non

theorem offset (hn : odd n) (hp : 0 < N) (o : Omit n N T z) :
    -((n-1)*N) ≤ 2*(T-z) ∧ 2*(T-z) ≤ (n-1)*N := by
  obtain ⟨k,rfl⟩ := hn
  obtain ⟨l,h⟩ := o.full
  obtain ⟨a,b⟩ := o.part
  rw [Int.add_mul, Int.mul_assoc, Int.one_mul] at l h
  have eq : N*(k+1) = k*N + N := by rw [Int.mul_add, Int.mul_one, Int.mul_comm N k]
  have m := multiples hp o.same (k := k) (by omega) (by omega)
  rw [Int.mul_comm N k] at m
  rw [Int.add_sub_cancel, Int.mul_assoc]
  omega

theorem gap (hn : odd n) (hp : 0 < N) (o : Omit n N T z) :
    d T - d z ≤ n*N - N := by
  have h := offset hn hp o
  rw [Int.sub_mul, Int.one_mul] at h
  unfold d
  split <;> split <;> omega

/-- Choose the omission with largest surviving product N. For any
    upper bound W on all omission costs the same gap bound holds. -/
theorem worst_gap (hn : odd n) (hp : 0 < N) (o : Omit n N T z)
    {W : Int} (worst : d z ≤ W) : d T - W ≤ n*N - N := by
  have := gap hn hp o
  omega

theorem unique (hp : 0 < N) (x : centered N a) (y : centered N b)
    (same : N ∣ a-b) : a = b := by
  unfold centered at x y
  have := multiples hp same (k := 0) (by simp only [Int.zero_add, Int.mul_one]; omega)
    (by simp only [Int.zero_add, Int.mul_one]; omega)
  rw [Int.mul_zero] at this
  omega

private theorem cancel_two (hn : odd n) {v : Int} (h : n ∣ 2*v) : n ∣ v := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨k,hk⟩ := h
  refine ⟨v-j*k, ?_⟩
  rw [Int.mul_sub, Int.mul_left_comm n j, ← hk, Int.mul_left_comm j 2]
  have eq := congrArg (fun x => x*v) hj
  change n*v = (2*j+1)*v at eq
  rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at eq
  omega

private theorem collapse {p q r : Int} (hp : 1 ≤ p) (hq : 0 < q) (hr : 0 < r)
    (op : odd p) (near : q = p+2 ∨ q = p+4)
    (o : Omit p (q*r) T z) (also : p*r ∣ T-z) : T = z := by
  obtain ⟨a,ha⟩ := o.same
  obtain ⟨b,hb⟩ := also
  have eq := ha.symm.trans hb
  rw [Int.mul_comm q r, Int.mul_assoc, Int.mul_comm p r, Int.mul_assoc] at eq
  have e := Int.eq_of_mul_eq_mul_left (show r ≠ 0 by omega) eq
  have dv : p ∣ a := by
    rcases near with h | h
    · rw [h, Int.add_mul] at e
      exact cancel_two op ⟨b-a, by rw [Int.mul_sub]; omega⟩
    · rw [h, Int.add_mul] at e
      apply cancel_two op
      exact cancel_two op ⟨b-a, by rw [Int.mul_sub]; omega⟩
  obtain ⟨k,hk⟩ := dv
  have pos := Int.mul_pos hq hr
  have size := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ q*r by omega)
  rw [Int.one_mul] at size
  have part := o.part
  unfold centered at part
  refine unique (by omega) o.full (by unfold centered; omega) ⟨k, ?_⟩
  rw [ha, hk, Int.mul_left_comm (q*r), Int.mul_assoc p (q*r)]

private theorem unit_multiple (hp : 0 < N) (dv : N ∣ a-b) (ne : a ≠ b)
    (lo : -2*N < a-b) (hi : a-b < 2*N) : a-b = N ∨ a-b = -N := by
  obtain ⟨k,eq⟩ := dv
  by_cases l : k ≤ -2
  · have := Int.mul_le_mul_of_nonneg_left l (show 0 ≤ N by omega)
    omega
  by_cases h : 2 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ N by omega)
    omega
  have casesK : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases casesK with h | h | h <;> rw [h] at eq <;> omega

def worst (a b c : Int) := max (d a) (max (d b) (d c))

/-- a,b,c omit m-2,m,m+2 respectively. A cheap a must be strictly
    inside [-m,m] because the middle tray is away from home. -/
theorem packing (hm : 5 ≤ m) (nonhome : ¬ m ∣ a)
    (ab : m+2 ∣ a-b) (ac : m ∣ a-c) (bc : m-2 ∣ b-c)
    (ne1 : a ≠ b) (ne2 : a ≠ c) :
    2*m+1 ≤ worst a b c := by
  by_cases h : 2*m+1 ≤ worst a b c
  · exact h
  have bounds : -m ≤ a ∧ a ≤ m ∧ -m ≤ b ∧ b ≤ m ∧ -m ≤ c ∧ c ≤ m := by
    unfold worst d at h
    split at h <;> split at h <;> split at h <;> omega
  have left : a ≠ -m := fun e => nonhome ⟨-1, by rw [e]; omega⟩
  have right : a ≠ m := fun e => nonhome ⟨1, by rw [e]; omega⟩
  have x := unit_multiple (by omega) ab ne1 (by omega) (by omega)
  have y := unit_multiple (by omega) ac ne2 (by omega) (by omega)
  have z := multiples (by omega) bc (k := 0) (by simp only [Int.zero_add, Int.mul_one]; omega)
    (by simp only [Int.zero_add, Int.mul_one]; omega)
  rw [Int.mul_zero] at z
  omega

structure Triple (m T a b c : Int) : Prop where
  left : Omit (m-2) (m*(m+2)) T a
  middle : Omit m ((m-2)*(m+2)) T b
  right : Omit (m+2) ((m-2)*m) T c

private theorem shared {r : Int} (u : r ∣ T-a) (v : r ∣ T-b) : r ∣ a-b := by
  rw [show a-b = (T-b)-(T-a) by omega]
  exact Int.dvd_sub v u

theorem omission_lower (hm : 5 ≤ m) (oddM : odd m)
    (t : Triple m T a b c) (nonhome : ¬ m ∣ T) (hard : worst a b c < d T) :
    2*m+1 ≤ worst a b c := by
  have op : odd (m-2) := by obtain ⟨k,h⟩ := oddM; exact ⟨k-1, by omega⟩
  have same := Int.dvd_trans (Int.dvd_mul_right _ _) t.left.same
  have nh : ¬ m ∣ a := by
    intro ha
    exact nonhome (by rw [show T = T-a+a by omega]; exact Int.dvd_add same ha)
  have ab := shared (Int.dvd_trans (Int.dvd_mul_left _ _) t.left.same)
    (Int.dvd_trans (Int.dvd_mul_left _ _) t.middle.same)
  have ac := shared same (Int.dvd_trans (Int.dvd_mul_left _ _) t.right.same)
  have bc := shared (Int.dvd_trans (Int.dvd_mul_right _ _) t.middle.same)
    (Int.dvd_trans (Int.dvd_mul_right _ _) t.right.same)
  have diff : T ≠ a := by
    unfold worst at hard
    intro eq
    rw [eq] at hard
    omega
  refine packing hm nh ab ac bc ?_ ?_
  · intro eq
    have both := t.middle.same
    rw [← eq] at both
    exact diff (collapse (by omega) (by omega) (by omega) op (Or.inl (by omega)) t.left both)
  · intro eq
    have both := t.right.same
    rw [← eq] at both
    have lhs := t.left
    rw [Int.mul_comm m (m+2)] at lhs
    exact diff (collapse (by omega) (by omega) (by omega) op (Or.inr (by omega)) lhs both)

def limit (m : Int) := (m-2)*(m*(m+2)) - m*(m+2)

theorem omission_upper (hm : 5 ≤ m) (oddM : odd m) (t : Triple m T a b c) :
    d T - worst a b c ≤ limit m := by
  obtain ⟨k,h⟩ := oddM
  have op : odd (m-2) := ⟨k-1, by omega⟩
  exact worst_gap op (Int.mul_pos (by omega) (by omega)) t.left (Int.le_max_left _ _)

/-- With m=2h+1 the full signed target is h*(m²-4)-1.
    The pads 2,1,2 encode residues -1,+1,-1. -/
def target (m h : Int) := h*((m-2)*(m+2))-1

variable {h : Int}

theorem target_offsets (oh : m = 2*h+1) :
    target m h - (m+1) = m*(m+2)*(h-1) ∧
    target m h - (-1) = (m-2)*(m+2)*h ∧
    target m h - (1-m) = (m-2)*m*(h+1) := by
  unfold target
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_comm h, Int.mul_right_comm (m-2) (m+2) h,
        Int.mul_right_comm m (m+2) (h-1)]
    have e : m*(h-1) = (m-2)*h-1 := by rw [Int.mul_sub, Int.sub_mul, Int.mul_one]; omega
    rw [e, Int.sub_mul _ 1, Int.one_mul]
    omega
  · rw [Int.mul_comm h]; omega
  · rw [Int.mul_comm h, Int.mul_assoc, Int.mul_assoc (m-2) m]
    have e : m*(h+1) = (m+2)*h+1 := by rw [Int.mul_add, Int.add_mul, Int.mul_one]; omega
    rw [e, Int.mul_add (m-2), Int.mul_one]
    omega

theorem target_pads (oh : m = 2*h+1) :
    (m-2 ∣ target m h + 1) ∧ (m ∣ target m h - 1) ∧ (m+2 ∣ target m h + 1) := by
  obtain ⟨a,b,_⟩ := target_offsets oh
  refine ⟨⟨(m+2)*h, ?_⟩, ⟨(m+2)*(h-1)+1, ?_⟩, ⟨(m-2)*h, ?_⟩⟩
  · rw [Int.mul_assoc] at b; omega
  · rw [Int.mul_assoc] at a
    rw [Int.mul_add, Int.mul_one]; omega
  · rw [Int.mul_comm (m-2), Int.mul_assoc] at b; omega

private theorem sizes (hm : 5 ≤ m) :
    2*(m+1) < m*(m+2) ∧ 2 < (m-2)*(m+2) ∧ 2*(m-1) < (m-2)*m := by
  have low := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  simp only [Int.sub_mul, Int.mul_add]
  omega

theorem target_center (hm : 5 ≤ m) (oh : m = 2*h+1) :
    0 < target m h ∧ centered (m*((m-2)*(m+2))) (target m h) := by
  have low := (sizes hm).2.1
  have hmul := Int.mul_le_mul_of_nonneg_right (show 1 ≤ h by omega)
      (show 0 ≤ (m-2)*(m+2) by omega)
  rw [Int.one_mul] at hmul
  have eq : m*((m-2)*(m+2)) = 2*(h*((m-2)*(m+2))) + (m-2)*(m+2) := by
    calc
      _ = (2*h+1)*((m-2)*(m+2)) := congrArg (fun k => k*((m-2)*(m+2))) oh
      _ = _ := by rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
  unfold centered target
  omega

theorem witness (hm : 5 ≤ m) (oh : m = 2*h+1) :
    Triple m (target m h) (m+1) (-1) (1-m) := by
  obtain ⟨a,b,c⟩ := target_offsets oh
  obtain ⟨x,y,z⟩ := sizes hm
  have full := (target_center hm oh).2
  refine ⟨⟨?_, by unfold centered; omega, h-1,a⟩, ⟨full, by unfold centered; omega,h,b⟩,
          ⟨?_, by unfold centered; omega,h+1,c⟩⟩
  · rw [Int.mul_left_comm]
    exact full
  · rw [Int.mul_comm (m+2), Int.mul_comm (m-2), Int.mul_assoc]
    exact full

private theorem unit_not_home (hp : 1 < n)
    (dv : n ∣ T+1 ∨ n ∣ T-1) : ¬ n ∣ T := by
  intro bad
  have one : n ∣ 1 := by
    rcases dv with h | h
    · have e := Int.dvd_sub h bad
      rw [show T+1-T = 1 by omega] at e
      exact e
    · have e := Int.dvd_sub bad h
      rw [show T-(T-1) = 1 by omega] at e
      exact e
  have small := multiples (by omega) one (k := 0)
    (by simp only [Int.zero_add, Int.mul_one]; omega)
    (by simp only [Int.zero_add, Int.mul_one]; omega)
  rw [Int.mul_zero] at small
  omega

theorem witness_nonhome (hm : 5 ≤ m) (oh : m = 2*h+1) :
    (¬ m-2 ∣ target m h) ∧ (¬ m ∣ target m h) ∧ (¬ m+2 ∣ target m h) := by
  obtain ⟨a,b,c⟩ := target_pads oh
  exact ⟨unit_not_home (by omega) (Or.inl a), unit_not_home (by omega) (Or.inr b),
         unit_not_home (by omega) (Or.inl c)⟩

theorem witness_gap (hm : 5 ≤ m) (oh : m = 2*h+1) :
    worst (m+1) (-1) (1-m) = 2*m+1 ∧
    d (target m h) - worst (m+1) (-1) (1-m) = limit m ∧
    worst (m+1) (-1) (1-m) < d (target m h) := by
  have best : worst (m+1) (-1) (1-m) = 2*m+1 := by
    unfold worst d
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    omega
  have diff := (target_offsets oh).1
  have N := (sizes hm).1
  have eq : limit m = 2*(m*(m+2)*(h-1)) := by
    unfold limit
    rw [Int.mul_comm (m-2), Int.mul_left_comm 2 (m*(m+2)), Int.mul_sub 2, Int.mul_one]
    have step : 2*h-2 = (m-2)-1 := by omega
    rw [step, Int.mul_sub _ (m-2), Int.mul_one]
  have pos := Int.mul_pos (show 0 < m*(m+2) by omega) (show 0 < h-1 by omega)
  rw [best, d, if_pos (target_center hm oh).1, eq]
  omega

theorem d_injective (eq : d a = d b) : a = b := by
  unfold d at eq
  split at eq <;> split at eq <;> omega

private theorem determined (hp : 0 < N) (x : Omit n N T a) (y : Omit n N T b) :
    a = b := unique hp x.part y.part (shared x.same y.same)

/-- Minimize worst omission cost first. Among ties maximize the full
    cost. There is just one optimal centered tuple. Only the middle
    tray is required to be nonhome in the comparison class. -/
theorem unique_optimum (hm : 5 ≤ m) (oh : m = 2*h+1)
    (t : Triple m T a b c) (nonhome : ¬ m ∣ T) (hard : worst a b c < d T) :
    2*m+1 < worst a b c ∨
      (worst a b c = 2*m+1 ∧
        (d T < d (target m h) ∨ (T = target m h ∧ a = m+1 ∧ b = -1 ∧ c = 1-m))) := by
  have od : odd m := ⟨h,oh⟩
  have lo := omission_lower hm od t nonhome hard
  have hi := omission_upper hm od t
  obtain ⟨w,e,_⟩ := witness_gap hm oh
  by_cases high : 2*m+1 < worst a b c
  · exact Or.inl high
  refine Or.inr ⟨by omega, ?_⟩
  by_cases cheaper : d T < d (target m h)
  · exact Or.inl cheaper
  have same : T = target m h := d_injective (by omega)
  subst T
  obtain ⟨x,y,z⟩ := sizes hm
  have win := witness hm oh
  exact Or.inr ⟨rfl, determined (by omega) t.left win.left,
    determined (by omega) t.middle win.middle, determined (by omega) t.right win.right⟩

/-- Put every tray on its last pad. For every surviving product N
    the signed representatives then have doubled values 1-n*N and
    1-N. All individual omission bounds are attained at once. -/
theorem last_pad (hn : odd n) (large : 0 < n) (hp : 0 < N)
    (full : 2*T = 1-n*N) (part : 2*z = 1-N) :
    Omit n N T z ∧ d T = n*N-1 ∧ d z = N-1 ∧ d T-d z = n*N-N := by
  have pos := Int.mul_pos large hp
  have dv : N ∣ T-z := by
    obtain ⟨k,h⟩ := hn
    refine ⟨-k, ?_⟩
    rw [h, Int.add_mul, Int.mul_assoc, Int.one_mul] at full
    rw [Int.mul_neg, Int.mul_comm N]
    omega
  refine ⟨⟨by unfold centered; omega, by unfold centered; omega, dv⟩, ?_⟩
  unfold d
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- For an arbitrary family choose an index j with largest surviving
    product N j. W is the worst omission cost. -/
theorem family_gap {I : Type} (sizes products partials : I → Int)
    (M T W : Int) (j : I)
    (o : ∀ i, Omit (sizes i) (products i) T (partials i))
    (pos : ∀ i, 0 < products i) (od : ∀ i, odd (sizes i))
    (factor : ∀ i, sizes i * products i = M)
    (bound : ∀ i, d (partials i) ≤ W) :
    d T - W ≤ M - products j := by
  have h := worst_gap (od j) (pos j) (o j) (bound j)
  rw [factor] at h
  exact h

theorem full_price (hm : 5 ≤ m) (oh : m = 2*h+1) :
    d (target m h) = (m-1)*(m*m-4)-3 := by
  rw [d, if_pos (target_center hm oh).1, target]
  have eq : (m-2)*(m+2) = m*m-4 := by simp only [Int.sub_mul, Int.mul_add]; omega
  rw [eq, show m-1 = 2*h by omega, Int.mul_assoc 2]
  omega

/-- If the largest surviving product H is less than twice the
    smallest N, a maximum-gap target must have 2W ≥ H-N. This
    certifies the start of the scan in closest_max_gap. -/
theorem scan_start {H W : Int} (hn : odd n) (oddN : odd N) (oddH : odd H)
    (hp : 0 < N) (close : H < 2*N) (low : Omit n N T z)
    (upper : d z ≤ W) (maximal : d T - W = n*N-H) :
    H-N ≤ 2*W := by
  obtain ⟨k,e⟩ := hn
  obtain ⟨x,hx⟩ := oddN
  obtain ⟨y,hy⟩ := oddH
  rw [e, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm k N] at maximal
  by_cases small : 2*W < H-N
  · have pos : 0 ≤ W := by unfold d at upper; split at upper <;> omega
    unfold d at maximal
    split at maximal
    · have eq : z = T-N*k := by
        apply unique hp low.part (by unfold centered; omega)
        exact shared low.same ⟨k,by omega⟩
      unfold d at upper
      rw [eq] at upper
      split at upper <;> omega
    · have eq : z = T+N*k := by
        apply unique hp low.part (by unfold centered; omega)
        exact shared low.same ⟨-k,by rw [Int.mul_neg]; omega⟩
      unfold d at upper
      rw [eq] at upper
      split at upper <;> omega
  · omega

/-- Conversely, every full residue at the scanned price has each
    omission cost ≤ W whenever its surviving product N satisfies
    H-N ≤ 2W. For N=H the matching lower bound follows from gap. -/
theorem scan_sound {H W : Int} (hn : odd n) (oddN : odd N)
    (hp : 0 < N) (high : N ≤ H) (span : H-N ≤ 2*W)
    (o : Omit n N T z) (price : d T - W = n*N-H) : d z ≤ W := by
  obtain ⟨k,e⟩ := hn
  obtain ⟨x,hx⟩ := oddN
  rw [e, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm k N] at price
  by_cases large : N ≤ W
  · have bounds := o.part
    unfold centered at bounds
    unfold d
    split <;> omega
  unfold d at price
  split at price
  · have eq : z = T-N*k := by
      apply unique hp o.part (by unfold centered; omega)
      exact shared o.same ⟨k, by omega⟩
    rw [eq, d]
    split <;> omega
  · have eq : z = T+N*k := by
      apply unique hp o.part (by unfold centered; omega)
      exact shared o.same ⟨-k, by rw [Int.mul_neg]; omega⟩
    rw [eq, d]
    split <;> omega

end ClockGap
