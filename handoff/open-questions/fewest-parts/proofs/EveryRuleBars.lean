-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates

/-!
Every rule on `n ≥ 2` switches is realized exactly by `n` straight bars that collide only in
pairs. Every bar is visible and its track has one cut. See research/bars/every_rule_bars.md.

A place of a bar names a setting, a switch `i` and sometimes another bar `k`. Two places may
occur together if they name the same setting, or the two ends of the same edge `i`, in nearly
the same mode, or if one of them calls the other bar and that bar lies between the two blocks
of its track that belong to the edge.

* `one_runner`: with four or more bars a legal pose has at most one bar that disagrees with others.
* `to_uniform`, `to_rest`: every legal pose leads silently to the rest pose of its setting.
* `bars_exact`: the machine is exact for every rule on `n ≥ 4` switches.
* `windows_fine`, `trio_exact`: three bars with 2, 4 and 4 positions serve all 256 rules on three
  switches. The windows are those of lab/pair_gates.py.
* `every_rule_bars`: every rule on `n ≥ 2` switches, with at most `3n²·2ⁿ` positions on a track.

A step moves one bar by one position. Real shapes are not treated.
-/

namespace EveryRuleBars

open PairGates

/-! ## Bit patterns -/

theorem div_mono {a b : Nat} (c : Nat) (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : 0 < c
  · exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_trans (Nat.div_mul_le_self a c) h)
  · have : c = 0 := by omega
    subst this; simp

theorem pow_up {i n : Nat} (h : i < n) : 2^i < 2^n := by
  have a : 2^(i+1) ≤ 2^n := Nat.pow_le_pow_right (by omega) h
  have b : 0 < 2^i := Nat.pos_pow_of_pos _ (by omega)
  rw [Nat.pow_succ] at a
  omega

/-- Exactly the switch `i` changes. -/
def flip (i s : Nat) : Nat := s ^^^ 2^i

/-- Exchange the bits `j` and `n-1`. -/
def sw (n j s : Nat) : Nat :=
  if s.testBit j = s.testBit (n-1) then s else (s ^^^ 2^j) ^^^ 2^(n-1)

theorem flip_bit (i s x : Nat) :
    (flip i s).testBit x = if x = i then !s.testBit x else s.testBit x := by
  unfold flip
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : x = i
  · simp [h]
  · have : ¬ i = x := fun e => h e.symm
    simp [h,this]

theorem flip_flip (i s : Nat) : flip i (flip i s) = s := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [flip_bit,flip_bit]
  by_cases h : x = i <;> simp [h]

theorem flip_lt {n i s : Nat} (hi : i < n) (hs : s < 2^n) : flip i s < 2^n :=
  Nat.xor_lt_two_pow hs (pow_up hi)

theorem flip_ne (i s : Nat) : flip i s ≠ s := by
  intro h
  have := congrArg (fun x => x.testBit i) h
  simp [flip_bit] at this

theorem flip_inj {i k s : Nat} (h : flip i s = flip k s) : i = k := by
  have := congrArg (fun x => x.testBit i) h
  simp only [flip_bit,if_true] at this
  by_cases e : i = k
  · exact e
  · rw [if_neg e] at this; simp at this

theorem sw_bit (n j s x : Nat) : (sw n j s).testBit x =
    if x = j then s.testBit (n-1) else if x = n-1 then s.testBit j else s.testBit x := by
  unfold sw
  by_cases e : s.testBit j = s.testBit (n-1)
  · rw [if_pos e]
    by_cases h : x = j
    · rw [if_pos h,h,e]
    · rw [if_neg h]
      by_cases k : x = n-1
      · rw [if_pos k,k,e]
      · rw [if_neg k]
  · rw [if_neg e]
    have ne : j ≠ n-1 := fun h => e (by rw [← h])
    rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_two_pow]
    by_cases h : x = j
    · subst h
      have ne' : ¬ n-1 = x := fun h => ne h.symm
      simp only [if_true,ne',decide_True,decide_False]
      revert e; cases s.testBit x <;> cases s.testBit (n-1) <;> simp
    · have h' : ¬ j = x := fun k => h k.symm
      rw [if_neg h]
      by_cases k : x = n-1
      · subst k
        simp only [if_true,h',decide_True,decide_False]
        revert e; cases s.testBit j <;> cases s.testBit (n-1) <;> simp
      · have k' : ¬ n-1 = x := fun h => k h.symm
        simp [k,h',k']

theorem sw_sw (n j s : Nat) : sw n j (sw n j s) = s := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [sw_bit,sw_bit,sw_bit,sw_bit]
  by_cases h : x = j
  · subst h
    by_cases k : n-1 = x <;> simp [k]
  · by_cases k : x = n-1
    · subst k; simp [h]
    · simp [h,k]

theorem sw_lt {n j s : Nat} (hj : j < n) (hs : s < 2^n) : sw n j s < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro x hx
  rw [sw_bit,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hx))

theorem high {n b : Nat} (hn : 0 < n) (hb : b < 2^n) :
    b.testBit (n-1) = decide (2^(n-1) ≤ b) := by
  rw [Nat.testBit_to_div_mod]
  have e : 2^n = 2^(n-1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have pos : 0 < 2^(n-1) := Nat.pos_pow_of_pos _ (by omega)
  by_cases h : 2^(n-1) ≤ b
  · have a : 1 ≤ b / 2^(n-1) := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have c : b / 2^(n-1) < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have : b / 2^(n-1) = 1 := by omega
    simp [h,this]
  · have : b / 2^(n-1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [h,this]

/-! ## Labels -/

/-- Number of modes in one block. -/
def len (n : Nat) : Nat := 3 * (n*n)

/-- The setting that bar `j` names at place `p`. -/
def lab (n j p : Nat) : Nat := sw n j (p / len n)

def mode (n p : Nat) : Nat := p % len n

def place (n j s m : Nat) : Nat := len n * sw n j s + m

/-- The switch whose edge a mode serves. -/
def dir (n m : Nat) : Nat := m / 3 / n

/-- The bar that a mode names. -/
def who (n m : Nat) : Nat := m / 3 % n

/-- The mode in which bar `k` may cross to the other end of the edge `i`. -/
def cen (n i k : Nat) : Nat := 3 * (n*i+k) + 1

theorem len_pos {n : Nat} (hn : 0 < n) : 0 < len n :=
  Nat.mul_pos (by omega) (Nat.mul_pos hn hn)

theorem dir_lt {n m : Nat} (hm : m < len n) : dir n m < n := by
  unfold dir
  apply Nat.div_lt_of_lt_mul
  unfold len at hm
  omega

theorem cen_lt {n i k : Nat} (hi : i < n) (hk : k < n) : cen n i k < len n := by
  have : n*(i+1) ≤ n*n := Nat.mul_le_mul_left n hi
  rw [Nat.mul_add] at this
  unfold cen len
  omega

theorem cen_dir {n i k : Nat} (hk : k < n) : dir n (cen n i k) = i := by
  unfold dir cen
  have : (3*(n*i+k)+1)/3 = n*i+k := by omega
  rw [this,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hk]; rfl

theorem cen_who {n i k : Nat} (hk : k < n) : who n (cen n i k) = k := by
  unfold who cen
  have : (3*(n*i+k)+1)/3 = n*i+k := by omega
  rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]

theorem cen_mod (n i k : Nat) : cen n i k % 3 = 1 := by unfold cen; omega

theorem dir_mono {n a b : Nat} (h : a ≤ b) : dir n a ≤ dir n b :=
  div_mono n (div_mono 3 h)

theorem place_blk {n j s m : Nat} (hm : m < len n) : place n j s m / len n = sw n j s := by
  unfold place
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hm]; rfl

theorem place_lab {n j s m : Nat} (hm : m < len n) : lab n j (place n j s m) = s := by
  unfold lab; rw [place_blk hm,sw_sw]

theorem place_mode {n j s m : Nat} (hm : m < len n) : mode n (place n j s m) = m := by
  unfold place mode
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hm]

theorem place_eta (n j p : Nat) : place n j (lab n j p) (mode n p) = p := by
  unfold place lab mode
  rw [sw_sw]; exact Nat.div_add_mod _ _

/-- Places on a track. -/
def size (n : Nat) : Nat := len n * 2^n

def cut (n : Nat) : Nat := len n * 2^(n-1)

theorem place_lt {n j s m : Nat} (hj : j < n) (hs : s < 2^n) (hm : m < len n) :
    place n j s m < size n := by
  have : len n * (sw n j s + 1) ≤ len n * 2^n := Nat.mul_le_mul_left _ (sw_lt hj hs)
  rw [Nat.mul_add] at this
  unfold place size
  omega

theorem blk_lt {n p : Nat} (hp : p < size n) : p / len n < 2^n := Nat.div_lt_of_lt_mul hp

theorem lab_lt {n j p : Nat} (hj : j < n) (hp : p < size n) : lab n j p < 2^n :=
  sw_lt hj (blk_lt hp)

theorem mode_lt {n : Nat} (hn : 0 < n) (p : Nat) : mode n p < len n := Nat.mod_lt _ (len_pos hn)

/-- The upper half of the track of bar `j` consists of the blocks with switch `j` on. -/
theorem lab_read {n j p : Nat} (hj : j < n) (hp : p < size n) :
    (lab n j p).testBit j = decide (cut n ≤ p) := by
  unfold lab
  rw [sw_bit,if_pos rfl,high (by omega) (blk_lt hp)]
  have : 2^(n-1) ≤ p / len n ↔ cut n ≤ p := by
    rw [Nat.le_div_iff_mul_le (len_pos (by omega)),Nat.mul_comm]; rfl
  simp only [this]

/-! ## Contacts -/

section
variable (n : Nat) (A : Nat → Prop)

def Near (m l : Nat) : Prop := m ≤ l+1 ∧ l ≤ m+1

/-- Two labels agree. -/
structure Same (s m t l : Nat) : Prop where
  left : A s
  right : A t
  near : Near m l
  link : s = t ∨ (dir n m = dir n l ∧ t = flip (dir n m) s)

/-- A label calls bar `k`. -/
structure Call (s m k : Nat) : Prop where
  left : A s
  right : A (flip (dir n m) s)
  speak : m % 3 = 1
  name : who n m = k

def Between (a x b : Nat) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

/-- A label calls bar `k`, and `q` lies between the two blocks of bar `k` that it names. -/
structure Free (s m k q : Nat) : Prop where
  call : Call n A s m k
  hull : Between (sw n k s) (q / len n) (sw n k (flip (dir n m) s))

def Ok (i j p q : Nat) : Prop :=
  Same n A (lab n i p) (mode n p) (lab n j q) (mode n q) ∨
  Free n A (lab n i p) (mode n p) j q ∨
  Free n A (lab n j q) (mode n q) i p

/-- `n` bars with equal tracks. -/
def bars : Machine (Fin n) where
  top _ := size n - 1
  ok i j p q := Ok n A i.val j.val p q

/-- Every bar is watched, and every track has one cut, in the middle. -/
def eyes : View (Fin n) (Fin n) where
  bar i := i
  on _ a := decide (cut n ≤ a)
  apart _ _ h := h

end

section
variable {n : Nat} {A : Nat → Prop}

theorem Same.symm {s m t l : Nat} (h : Same n A s m t l) : Same n A t l s m where
  left := h.right
  right := h.left
  near := ⟨h.near.2,h.near.1⟩
  link := by
    cases h.link with
    | inl e => exact Or.inl e.symm
    | inr e => exact Or.inr ⟨e.1.symm,by rw [← e.1,e.2,flip_flip]⟩

theorem Between.swap {a x b : Nat} (h : Between a x b) : Between b x a := Or.symm h

theorem Between.sub {a b c d x : Nat} (h : Between c x d) (hc : Between a c b)
    (hd : Between a d b) : Between a x b := by
  unfold Between at *; omega

theorem Free.turn {s m k q : Nat} (h : Free n A s m k q) :
    Free n A (flip (dir n m) s) m k q where
  call := ⟨h.call.right,by rw [flip_flip]; exact h.call.left,h.call.speak,h.call.name⟩
  hull := by rw [flip_flip]; exact h.hull.swap

/-- Two bars that agree with a third one never name different bars. -/
theorem one_name {s m t l u v a b : Nat} {x y : Nat} (h : Same n A s m t l)
    (k : Same n A s m u v) (ha : Call n A x l a) (hb : Call n A y v b) : a = b := by
  have e : l = v := by
    have := h.near; have := k.near; have := ha.speak; have := hb.speak
    unfold Near at *; omega
  rw [← ha.name,← hb.name,e]

theorem one_name' {s m t l x y a b : Nat} (h : Same n A s m t l)
    (ha : Call n A x m a) (hb : Call n A y l b) : a = b := by
  have e : m = l := by
    have := h.near; have := ha.speak; have := hb.speak
    unfold Near at *; omega
  rw [← ha.name,← hb.name,e]

/-! ## Legal poses have at most one runner -/

abbrev L (p : Fin n → Nat) (j : Fin n) : Nat := lab n j.val (p j)
abbrev Mo (p : Fin n → Nat) (j : Fin n) : Nat := mode n (p j)

def Ag (A : Nat → Prop) (p : Fin n → Nat) (i j : Fin n) : Prop :=
  Same n A (L p i) (Mo p i) (L p j) (Mo p j)
def Fr (A : Nat → Prop) (p : Fin n → Nat) (i j : Fin n) : Prop :=
  Free n A (L p i) (Mo p i) j.val (p j)

theorem fourth (hn : 4 ≤ n) (a b c : Fin n) : ∃ d : Fin n, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have : ∃ d, d < 4 ∧ d ≠ a.val ∧ d ≠ b.val ∧ d ≠ c.val := by
    by_cases h0 : 0 ≠ a.val ∧ 0 ≠ b.val ∧ 0 ≠ c.val
    · exact ⟨0,by omega,h0⟩
    by_cases h1 : 1 ≠ a.val ∧ 1 ≠ b.val ∧ 1 ≠ c.val
    · exact ⟨1,by omega,h1⟩
    by_cases h2 : 2 ≠ a.val ∧ 2 ≠ b.val ∧ 2 ≠ c.val
    · exact ⟨2,by omega,h2⟩
    exact ⟨3,by omega,by omega,by omega,by omega⟩
  obtain ⟨d,h,x,y,z⟩ := this
  exact ⟨⟨d,by omega⟩,fun e => x (congrArg Fin.val e),fun e => y (congrArg Fin.val e),
    fun e => z (congrArg Fin.val e)⟩

theorem split {p : Fin n → Nat} (lp : (bars n A).Legal p) {i j : Fin n} (ne : i ≠ j) :
    Ag A p i j ∨ Fr A p i j ∨ Fr A p j i := lp.fit i j ne

/-- Either all bars agree in pairs, or all bars except one runner do and one of them
calls the runner. -/
theorem one_runner (hn : 4 ≤ n) {p : Fin n → Nat} (lp : (bars n A).Legal p) :
    (∀ u v, u ≠ v → Ag A p u v) ∨
    ∃ k j, j ≠ k ∧ Fr A p j k ∧ ∀ u v, u ≠ v → u ≠ k → v ≠ k → Ag A p u v := by
  by_cases all : ∀ u v, u ≠ v → Ag A p u v
  · exact Or.inl all
  refine Or.inr ?_
  -- a calling pair
  have : ∃ j k, j ≠ k ∧ Fr A p j k := by
    apply Classical.byContradiction
    intro none
    apply all
    intro u v ne
    rcases split lp ne with h | h | h
    · exact h
    · exact absurd ⟨u,v,ne,h⟩ none
    · exact absurd ⟨v,u,ne.symm,h⟩ none
  obtain ⟨j,k,jk,fjk⟩ := this
  by_cases good : ∀ u v, u ≠ v → u ≠ k → v ≠ k → Ag A p u v
  · exact ⟨k,j,jk,fjk,good⟩
  -- a second calling pair that avoids `k`
  have : ∃ u v, u ≠ v ∧ u ≠ k ∧ v ≠ k ∧ Fr A p u v := by
    apply Classical.byContradiction
    intro none
    apply good
    intro u v ne uk vk
    rcases split lp ne with h | h | h
    · exact h
    · exact absurd ⟨u,v,ne,uk,vk,h⟩ none
    · exact absurd ⟨v,u,ne.symm,vk,uk,h⟩ none
  obtain ⟨u,v,uv,uk,vk,fuv⟩ := this
  -- a bar calls only one bar
  have single : ∀ {a b c : Fin n}, Fr A p a b → Fr A p a c → b = c := by
    intro a b c h1 h2
    exact Fin.ext (h1.call.name.symm.trans h2.call.name)
  have agree : ∀ {a b c d : Fin n}, Ag A p a b → Fr A p a c → Fr A p b d → c = d := by
    intro a b c d h h1 h2
    exact Fin.ext (one_name' h h1.call h2.call)
  have uj : u ≠ j := by
    intro e; subst e; exact vk (single fuv fjk)
  have vj : v = j := by
    apply Classical.byContradiction
    intro vj
    rcases split lp uj with h | h | h
    · exact vk (agree h fuv fjk)
    · exact vj (single fuv h)
    · exact uk (single h fjk)
  subst vj
  -- now `u` calls `v` and `v` calls `k`
  have others : ∀ l, l ≠ u → l ≠ v → l ≠ k → Ag A p l u ∧ Fr A p l v := by
    intro l lu lv lk
    rcases split lp lu with h | h | h
    · rcases split lp lv with g | g | g
      · exact absurd (Fin.ext (one_name h g fuv.call fjk.call)) vk
      · exact ⟨h,g⟩
      · exact absurd (single g fjk) lk
    · rcases split lp lv with g | g | g
      · exact absurd (agree g h fjk) uk
      · exact absurd (single g h) uv.symm
      · exact absurd (single g fjk) lk
    · exact absurd (single h fuv) lv
  refine ⟨v,u,uv,fuv,?_⟩
  have calls : ∀ l, l ≠ v → l ≠ k → Fr A p l v := by
    intro l lv lk
    by_cases lu : l = u
    · subst lu; exact fuv
    · exact (others l lu lv lk).2
  have base : ∀ a b, a ≠ b → a ≠ v → b ≠ v → a ≠ k → b ≠ k → Ag A p a b := by
    intro a b ab av bv ak bk
    rcases split lp ab with h | h | h
    · exact h
    · exact absurd (single h (calls a av ak)) bv
    · exact absurd (single h (calls b bv bk)) av
  obtain ⟨w,wu,wv,wk⟩ := fourth hn u v k
  have runner : ∀ a, a ≠ v → a ≠ k → Ag A p a k := by
    intro a av ak
    have two : ∃ b, b ≠ a ∧ b ≠ v ∧ b ≠ k := by
      by_cases e : a = u
      · exact ⟨w,fun h => wu (h.trans e),wv,wk⟩
      · exact ⟨u,fun h => e h.symm,uv,uk⟩
    obtain ⟨b,ba,bv,bk⟩ := two
    rcases split lp ak with h | h | h
    · exact h
    · exact absurd (single h (calls a av ak)) vk.symm
    · rcases split lp bk with g | g | g
      · exact absurd (agree g (calls b bv bk) h) av.symm
      · exact absurd (single g (calls b bv bk)) vk.symm
      · exact absurd (single g h) ba
  intro a b ab av bv
  by_cases ak : a = k
  · subst ak; exact (runner b bv ab.symm).symm
  · by_cases bk : b = k
    · subst bk; exact runner a av ak
    · exact base a b ab av bv ak bk

/-! ## Silent moves -/

theorem size_pos (hn : 0 < n) : 0 < size n :=
  Nat.mul_pos (len_pos hn) (Nat.pos_pow_of_pos _ (by omega))

theorem low (hn : 0 < n) {p : Fin n → Nat} (lp : (bars n A).Legal p) (j : Fin n) :
    p j < size n := by
  have := lp.low j
  have := size_pos hn
  simp only [bars] at *
  omega

/-- Poses with the same halves have the same reading. -/
theorem read_eq {p q : Fin n → Nat} (h : ∀ j, (cut n ≤ p j ↔ cut n ≤ q j)) :
    (eyes n).read p = (eyes n).read q := by
  funext j
  show decide (cut n ≤ p j) = decide (cut n ≤ q j)
  simp only [h j]

/-- One bar travels. -/
theorem travel {M : Machine (Fin n)} {p : Fin n → Nat} {k : Fin n} {y : Nat}
    (ok : ∀ x, Between (p k) x y → M.Legal (put k x p))
    (half : cut n ≤ p k ↔ cut n ≤ y) :
    Drift (M.play (eyes n)) p (put k y p) := by
  have one : ∀ {a b}, Between (p k) a y → Between (p k) b y → (b = a+1 ∨ a = b+1) →
      (M.play (eyes n)).quiet (put k a p) (put k b p) := by
    intro a b ha hb ab
    refine ⟨ok a ha,ok b hb,⟨k,put_slide ab p⟩,?_⟩
    apply read_eq
    intro j
    by_cases h : j = k
    · subst h; rw [put_same,put_same]; unfold Between at *; omega
    · rw [put_other h,put_other h]
  have up : ∀ d x, Between (p k) x y → x + d = y →
      Drift (M.play (eyes n)) (put k x p) (put k y p) := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = y := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between (p k) (x+1) y := by unfold Between at *; omega
      exact .step (one hx hx' (Or.inl rfl)) (ih (x+1) hx' (by omega))
  have down : ∀ d x, Between (p k) x y → x = y + d →
      Drift (M.play (eyes n)) (put k x p) (put k y p) := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = y := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between (p k) (x-1) y := by unfold Between at *; omega
      exact .step (one hx hx' (Or.inr (by omega))) (ih (x-1) hx' (by omega))
  have start : Between (p k) (p k) y := by unfold Between; omega
  have self := put_self k p
  by_cases h : p k ≤ y
  · have := up (y - p k) (p k) start (by omega)
    rwa [self] at this
  · have := down (p k - y) (p k) start (by omega)
    rwa [self] at this

/-- All bars shift by at most one, in any order. -/
theorem shift {M : Machine (Fin n)} {p q : Fin n → Nat}
    (near : ∀ j, Near (p j) (q j))
    (ok : ∀ r : Fin n → Nat, (∀ j, r j = p j ∨ r j = q j) → M.Legal r)
    (half : ∀ j, cut n ≤ p j ↔ cut n ≤ q j) :
    Drift (M.play (eyes n)) p q := by
  have main : ∀ l : List (Fin n), ∀ r : Fin n → Nat, (∀ j, r j = p j ∨ r j = q j) →
      (∀ j, r j = q j ∨ j ∈ l) → Drift (M.play (eyes n)) r q := by
    intro l
    induction l with
    | nil =>
      intro r _ h
      have : r = q := funext fun j => (h j).elim id (fun m => nomatch m)
      rw [this]; exact .stop _
    | cons k l ih =>
      intro r mix h
      have mix' : ∀ j, put k (q k) r j = p j ∨ put k (q k) r j = q j := by
        intro j
        by_cases e : j = k
        · subst e; rw [put_same]; exact Or.inr rfl
        · rw [put_other e]; exact mix j
      refine Drift.join ?_ (ih (put k (q k) r) mix' ?_)
      · apply travel
        · intro x hx
          apply ok
          intro j
          by_cases e : j = k
          · subst e; rw [put_same]
            have := near j; have := mix j
            unfold Near Between at *; omega
          · rw [put_other e]; exact mix j
        · rcases mix k with e | e
          · rw [e]; exact half k
          · rw [e]
      · intro j
        by_cases e : j = k
        · subst e; rw [put_same]; exact Or.inl rfl
        · rw [put_other e]
          rcases h j with g | g
          · exact Or.inl g
          · cases g with
            | head => exact absurd rfl e
            | tail _ g => exact Or.inr g
  exact main (every n) p (fun _ => Or.inl rfl) (fun j => Or.inr (mem_every j))

end

section
variable {n : Nat} {A : Nat → Prop}

/-! ## Uniform poses -/

/-- Bar `j` stands at setting `σ j`, and all bars are in the mode `m`. -/
def uni (σ : Fin n → Nat) (m : Nat) : Fin n → Nat := fun j => place n j.val (σ j) m

def Two (b i s : Nat) : Prop := s = b ∨ s = flip i b

theorem Ok.symm {i j p q : Nat} (h : Ok n A i j p q) : Ok n A j i q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem legal_of {p : Fin n → Nat} (small : ∀ j, p j < size n)
    (ok : ∀ u v, u ≠ v → Ok n A u.val v.val (p u) (p v)) : (bars n A).Legal p where
  low j := by have := small j; simp only [bars]; omega
  fit u v ne := ok u v ne

theorem ok_same {u v s t x y : Nat} (hx : x < len n) (hy : y < len n)
    (h : Same n A s x t y) : Ok n A u v (place n u s x) (place n v t y) := by
  refine Or.inl ?_
  rw [place_lab hx,place_lab hy,place_mode hx,place_mode hy]
  exact h

theorem same_two {b i s t m l : Nat} (hs : Two b i s) (ht : Two b i t) (as : A s) (at' : A t)
    (near : Near m l) (dm : dir n m = i) (dl : dir n l = i) : Same n A s m t l where
  left := as
  right := at'
  near := near
  link := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨dm.trans dl.symm,by rw [dm]⟩
    · exact Or.inr ⟨dm.trans dl.symm,by rw [dm,flip_flip]⟩
    · exact Or.inl rfl

theorem half_iff {j p q : Nat} (hj : j < n) (hp : p < size n) (hq : q < size n)
    (h : (lab n j p).testBit j = (lab n j q).testBit j) : cut n ≤ p ↔ cut n ≤ q := by
  rw [lab_read hj hp,lab_read hj hq] at h
  simpa using h

theorem half_place {j s t x y : Nat} (hj : j < n) (hs : s < 2^n) (ht : t < 2^n)
    (hx : x < len n) (hy : y < len n) (h : s.testBit j = t.testBit j) :
    cut n ≤ place n j s x ↔ cut n ≤ place n j t y :=
  half_iff hj (place_lt hj hs hx) (place_lt hj ht hy) (by rw [place_lab hx,place_lab hy]; exact h)

theorem near_place {j s x y : Nat} (h : Near x y) : Near (place n j s x) (place n j s y) := by
  unfold Near place at *; omega

/-- All bars change the mode together. -/
theorem retune {σ : Fin n → Nat} (hσ : ∀ j, σ j < 2^n) {m m' : Nat}
    (hm : m < len n) (hm' : m' < len n)
    (ok : ∀ x y, Between m x m' → Between m y m' → Near x y →
      ∀ u v, u ≠ v → Same n A (σ u) x (σ v) y) :
    Drift ((bars n A).play (eyes n)) (uni σ m) (uni σ m') := by
  have one : ∀ a b, Between m a m' → Between m b m' → Near a b →
      Drift ((bars n A).play (eyes n)) (uni σ a) (uni σ b) := by
    intro a b ha hb ab
    have la : a < len n := by unfold Between at ha; omega
    have lb : b < len n := by unfold Between at hb; omega
    apply shift
    · intro j; exact near_place ab
    · intro r hr
      have : ∀ j, ∃ x, Between m x m' ∧ (x = a ∨ x = b) ∧ r j = place n j.val (σ j) x := by
        intro j
        rcases hr j with h | h
        · exact ⟨a,ha,Or.inl rfl,h⟩
        · exact ⟨b,hb,Or.inr rfl,h⟩
      apply legal_of
      · intro j
        obtain ⟨x,hx,_,e⟩ := this j
        rw [e]; exact place_lt j.isLt (hσ j) (by unfold Between at hx; omega)
      · intro u v ne
        obtain ⟨x,hx,ex,e⟩ := this u
        obtain ⟨y,hy,ey,f⟩ := this v
        rw [e,f]
        refine ok_same (by unfold Between at hx; omega) (by unfold Between at hy; omega)
          (ok x y hx hy ?_ u v ne)
        unfold Near at *; omega
    · intro j; exact half_place j.isLt (hσ j) (hσ j) la lb rfl
  have up : ∀ d x, Between m x m' → x + d = m' →
      Drift ((bars n A).play (eyes n)) (uni σ x) (uni σ m') := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = m' := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between m (x+1) m' := by unfold Between at *; omega
      exact (one x (x+1) hx hx' (by unfold Near; omega)).join (ih (x+1) hx' (by omega))
  have down : ∀ d x, Between m x m' → x = m' + d →
      Drift ((bars n A).play (eyes n)) (uni σ x) (uni σ m') := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = m' := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between m (x-1) m' := by unfold Between at *; omega
      exact (one x (x-1) hx hx' (by unfold Near; omega)).join (ih (x-1) hx' (by omega))
  have start : Between m m m' := by unfold Between; omega
  by_cases h : m ≤ m'
  · exact up (m'-m) m start (by omega)
  · exact down (m-m') m start (by omega)

/-- While all others call bar `k`, it stands anywhere between the two blocks. -/
theorem run_legal (hA : ∀ s, A s → s < 2^n) {q σ : Fin n → Nat} {k : Fin n}
    {b c x : Nat} (hc : c < len n) (at' : ∀ l, l ≠ k → q l = place n l.val (σ l) c)
    (two : ∀ l, l ≠ k → Two b (dir n c) (σ l)) (ab : A b) (af : A (flip (dir n c) b))
    (speak : c % 3 = 1) (name : who n c = k.val) (hx : x < size n)
    (hull : Between (sw n k.val b) (x / len n) (sw n k.val (flip (dir n c) b))) :
    (bars n A).Legal (put k x q) := by
  have aσ : ∀ l, l ≠ k → A (σ l) := by
    intro l ne
    rcases two l ne with e | e <;> rw [e] <;> assumption
  have free : ∀ l, l ≠ k → Ok n A l.val k.val (q l) x := by
    intro l ne
    refine Or.inr (Or.inl ?_)
    rw [at' l ne,place_lab hc,place_mode hc]
    have f : Free n A b c k.val x := ⟨⟨ab,af,speak,name⟩,hull⟩
    rcases two l ne with e | e <;> rw [e]
    · exact f
    · exact f.turn
  apply legal_of
  · intro j
    by_cases e : j = k
    · subst e; rw [put_same]; exact hx
    · rw [put_other e,at' j e]; exact place_lt j.isLt (hA _ (aσ j e)) hc
  · intro u v ne
    by_cases eu : u = k
    · subst eu
      rw [put_same,put_other ne.symm]
      exact (free v ne.symm).symm
    · rw [put_other eu]
      by_cases ev : v = k
      · subst ev; rw [put_same]; exact free u eu
      · rw [put_other ev,at' u eu,at' v ev]
        exact ok_same hc hc (same_two (two u eu) (two v ev) (aσ u eu) (aσ v ev)
          (by unfold Near; omega) rfl rfl)

theorem between_div {x y b c k : Nat} (h : Between x y (place n k b c)) (hc : c < len n) :
    Between (x / len n) (y / len n) (sw n k b) := by
  rw [← place_blk (n := n) (j := k) (s := b) hc]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨div_mono _ h1,div_mono _ h2⟩
  · exact Or.inr ⟨div_mono _ h1,div_mono _ h2⟩

theorem same_self {s m : Nat} (h : A s) : Same n A s m s m :=
  ⟨h,h,by unfold Near; omega,Or.inl rfl⟩

/-- Two bars that agree with a third and with each other may take over its mode. -/
theorem center {s m t l u k x y : Nat} (ht : Same n A s m t l) (hu : Same n A s m u k)
    (tu : Same n A t l u k) (hx : x = l ∨ x = m) (hy : y = k ∨ y = m) : Same n A t x u y where
  left := tu.left
  right := tu.right
  near := by
    have := ht.near; have := hu.near; have := tu.near
    unfold Near at *; omega
  link := by
    rcases tu.link with e | ⟨d,e⟩
    · exact Or.inl e
    · refine Or.inr ?_
      have : dir n m = dir n l := by
        rcases ht.link with f | f
        · rcases hu.link with g | g
          · exact absurd (e.symm.trans (g.symm.trans f)) (flip_ne _ _)
          · exact g.1.trans d.symm
        · exact f.1
      have dx : dir n x = dir n l := by rcases hx with h | h <;> rw [h]; exact this
      have dy : dir n y = dir n l := by
        rcases hy with h | h
        · rw [h]; exact d.symm
        · rw [h]; exact this
      exact ⟨dx.trans dy.symm,by rw [dx]; exact e⟩

/-- Every legal pose drifts to a uniform one. -/
theorem to_uniform (hn : 4 ≤ n) (hA : ∀ s, A s → s < 2^n) {p : Fin n → Nat}
    (lp : (bars n A).Legal p) : ∃ (σ : Fin n → Nat) (m : Nat), m < len n ∧
      (∀ j, A (σ j)) ∧ (∀ u v, u ≠ v → Same n A (σ u) m (σ v) m) ∧
      Drift ((bars n A).play (eyes n)) p (uni σ m) := by
  have pos : 0 < n := by omega
  have small := low pos lp
  have modes : ∀ j : Fin n, Mo p j < len n := fun j => mode_lt pos _
  rcases one_runner hn lp with all | ⟨k,j,jk,f,others⟩
  · let z : Fin n := ⟨0,pos⟩
    have aL : ∀ j, A (L p j) := by
      intro j
      obtain ⟨d,dj,_,_⟩ := fourth hn j j j
      exact (all d j dj).right
    have base : ∀ j, Same n A (L p z) (Mo p z) (L p j) (Mo p j) := by
      intro j
      by_cases e : z = j
      · subst e; exact same_self (aL _)
      · exact all z j e
    refine ⟨L p,Mo p z,modes z,aL,?_,?_⟩
    · intro u v ne
      exact center (base u) (base v) (all u v ne) (Or.inr rfl) (Or.inr rfl)
    · have eta : ∀ j, p j = place n j.val (L p j) (Mo p j) := fun j => (place_eta _ _ _).symm
      apply shift
      · intro j
        have h : Near (p j) (place n j.val (L p j) (Mo p z)) := by
          have := near_place (n := n) (j := j.val) (s := L p j) (base j).symm.near
          rwa [← eta j] at this
        exact h
      · intro r hr
        have : ∀ j, ∃ x, (x = Mo p j ∨ x = Mo p z) ∧ r j = place n j.val (L p j) x := by
          intro j
          rcases hr j with h | h
          · exact ⟨_,Or.inl rfl,h.trans (eta j)⟩
          · exact ⟨_,Or.inr rfl,h⟩
        have bound : ∀ j x, (x = Mo p j ∨ x = Mo p z) → x < len n := by
          intro j x h; rcases h with h | h <;> rw [h] <;> exact modes _
        apply legal_of
        · intro j
          obtain ⟨x,hx,e⟩ := this j
          rw [e]; exact place_lt j.isLt (hA _ (aL j)) (bound j x hx)
        · intro u v ne
          obtain ⟨x,hx,e⟩ := this u
          obtain ⟨y,hy,g⟩ := this v
          rw [e,g]
          exact ok_same (bound u x hx) (bound v y hy) (center (base u) (base v) (all u v ne) hx hy)
      · intro j
        refine half_iff j.isLt (small j) (place_lt j.isLt (hA _ (aL j)) (modes z)) ?_
        show (L p j).testBit _ = _
        rw [show lab n j.val (uni (L p) (Mo p z) j) = L p j from place_lab (modes z)]
  · -- bar `j` calls the runner `k`
    have ab : A (L p j) := f.call.left
    have af : A (flip (dir n (Mo p j)) (L p j)) := f.call.right
    have hm : Mo p j < len n := modes j
    have base : ∀ l, l ≠ k → Same n A (L p j) (Mo p j) (L p l) (Mo p l) := by
      intro l lk
      by_cases e : j = l
      · subst e; exact same_self ab
      · exact others j l e jk lk
    have aL : ∀ l, l ≠ k → A (L p l) := fun l lk => (base l lk).right
    have two : ∀ l, l ≠ k → Two (L p j) (dir n (Mo p j)) (L p l) := by
      intro l lk
      rcases (base l lk).link with e | e
      · exact Or.inl e.symm
      · exact Or.inr e.2
    have eta : ∀ l, p l = place n l.val (L p l) (Mo p l) := fun l => (place_eta _ _ _).symm
    -- the side on which the runner stands
    obtain ⟨t,tt,half⟩ : ∃ t, Two (L p j) (dir n (Mo p j)) t ∧
        (L p k).testBit k.val = t.testBit k.val := by
      apply Classical.byContradiction
      intro none
      have h1 : (L p k).testBit k.val ≠ (L p j).testBit k.val :=
        fun e => none ⟨_,Or.inl rfl,e⟩
      have h2 : (L p k).testBit k.val ≠ (flip (dir n (Mo p j)) (L p j)).testBit k.val :=
        fun e => none ⟨_,Or.inr rfl,e⟩
      have g1 := sw_lt k.isLt (hA _ ab)
      have g2 := sw_lt k.isLt (hA _ af)
      have g3 := blk_lt (small k)
      have e1 := high pos g1
      have e2 := high pos g2
      have e3 := high pos g3
      rw [sw_bit] at e1 e2
      have e4 : (L p k).testBit k.val = ((p k) / len n).testBit (n-1) := by
        show (sw n k.val _).testBit _ = _
        rw [sw_bit,if_pos rfl]
      have b1 : (L p j).testBit k.val = decide (2^(n-1) ≤ sw n k.val (L p j)) := by
        rw [← e1]
        by_cases c : n-1 = k.val
        · rw [if_pos c,c]
        · rw [if_neg c,if_pos rfl]
      have b2 : (flip (dir n (Mo p j)) (L p j)).testBit k.val =
          decide (2^(n-1) ≤ sw n k.val (flip (dir n (Mo p j)) (L p j))) := by
        rw [← e2]
        by_cases c : n-1 = k.val
        · rw [if_pos c,c]
        · rw [if_neg c,if_pos rfl]
      rw [e4,e3] at h1 h2
      rw [b1] at h1
      rw [b2] at h2
      have hull := f.hull
      simp only [ne_eq,decide_eq_decide] at h1 h2
      unfold Between at hull
      omega
    have at' : A t := by rcases tt with e | e <;> rw [e] <;> assumption
    let q : Fin n → Nat := fun l => if l = k then p k else place n l.val (L p l) (Mo p j)
    have qk : q k = p k := if_pos rfl
    have ql : ∀ l, l ≠ k → q l = place n l.val (L p l) (Mo p j) := fun l lk => if_neg lk
    let σ : Fin n → Nat := fun l => if l = k then t else L p l
    have σk : σ k = t := if_pos rfl
    have σl : ∀ l, l ≠ k → σ l = L p l := fun l lk => if_neg lk
    have twoσ : ∀ l, Two (L p j) (dir n (Mo p j)) (σ l) := by
      intro l
      by_cases e : l = k
      · subst e; rw [σk]; exact tt
      · rw [σl l e]; exact two l e
    have aσ : ∀ l, A (σ l) := by
      intro l
      rcases twoσ l with e | e <;> rw [e] <;> assumption
    have first : Drift ((bars n A).play (eyes n)) p q := by
      apply shift
      · intro l
        by_cases e : l = k
        · subst e; rw [qk]; unfold Near; omega
        · rw [ql l e]
          have := near_place (n := n) (j := l.val) (s := L p l) (base l e).symm.near
          rwa [← eta l] at this
      · intro r hr
        have rk : r k = p k := by
          rcases hr k with h | h
          · exact h
          · exact h.trans qk
        have rl : ∀ l, l ≠ k → ∃ x, (x = Mo p l ∨ x = Mo p j) ∧
            r l = place n l.val (L p l) x := by
          intro l lk
          rcases hr l with h | h
          · exact ⟨_,Or.inl rfl,h.trans (eta l)⟩
          · exact ⟨_,Or.inr rfl,h.trans (ql l lk)⟩
        have bound : ∀ l x, (x = Mo p l ∨ x = Mo p j) → x < len n := by
          intro l x h; rcases h with h | h <;> rw [h] <;> exact modes _
        have free : ∀ l, l ≠ k → Ok n A l.val k.val (r l) (r k) := by
          intro l lk
          rw [rk]
          rcases hr l with h | h
          · rw [h]; exact lp.fit l k lk
          · rw [h,ql l lk]
            refine Or.inr (Or.inl ?_)
            rw [place_lab hm,place_mode hm]
            rcases two l lk with e | e <;> rw [e]
            · exact f
            · exact f.turn
        apply legal_of
        · intro l
          by_cases e : l = k
          · subst e; rw [rk]; exact small _
          · obtain ⟨x,hx,g⟩ := rl l e
            rw [g]; exact place_lt l.isLt (hA _ (aL l e)) (bound l x hx)
        · intro u v ne
          by_cases eu : u = k
          · subst eu; exact (free v ne.symm).symm
          · by_cases ev : v = k
            · subst ev; exact free u eu
            · obtain ⟨x,hx,g⟩ := rl u eu
              obtain ⟨y,hy,h⟩ := rl v ev
              rw [g,h]
              exact ok_same (bound u x hx) (bound v y hy)
                (center (base u eu) (base v ev) (others u v ne eu ev) hx hy)
      · intro l
        by_cases e : l = k
        · subst e; rw [qk]
        · rw [ql l e]
          refine half_iff l.isLt (small l) (place_lt l.isLt (hA _ (aL l e)) hm) ?_
          rw [place_lab hm]
    have second : Drift ((bars n A).play (eyes n)) q (put k (place n k.val t (Mo p j)) q) := by
      have hy := place_lt (n := n) k.isLt (hA _ at') hm
      apply travel
      · intro x hx
        rw [qk] at hx
        refine run_legal hA (b := L p j) hm ql two ab af f.call.speak f.call.name ?_ ?_
        · have := small k; unfold Between at hx; omega
        · refine Between.sub (between_div hx hm) f.hull ?_
          rcases tt with e | e <;> rw [e] <;> unfold Between <;> omega
      · rw [qk]
        refine half_iff k.isLt (small k) hy ?_
        rw [place_lab hm]; exact half
    have last : put k (place n k.val t (Mo p j)) q = uni σ (Mo p j) := by
      funext l
      by_cases e : l = k
      · subst e; rw [put_same]; show _ = place n _ (σ l) _; rw [σk]
      · rw [put_other e,ql l e]; show _ = place n _ (σ l) _; rw [σl l e]
    refine ⟨σ,Mo p j,hm,aσ,?_,first.join (last ▸ second)⟩
    intro u v _
    exact same_two (twoσ u) (twoσ v) (aσ u) (aσ v) (by unfold Near; omega) rfl rfl

/-! ## The reading of a uniform pose -/

def word (n s : Nat) : Fin n → Bool := fun j => s.testBit j.val

theorem uni_read {σ : Fin n → Nat} {m : Nat} (hm : m < len n) (hσ : ∀ j, σ j < 2^n) :
    (eyes n).read (uni σ m) = fun j => (σ j).testBit j.val := by
  funext j
  show decide (cut n ≤ place n j.val (σ j) m) = _
  rw [← lab_read j.isLt (place_lt j.isLt (hσ j) hm),place_lab hm]

/-- A uniform pose shows an allowed setting `a`, and every bar names `a` or its neighbor. -/
theorem uni_setting {σ : Fin n → Nat} {m : Nat} (hm : m < len n) (aσ : ∀ j, A (σ j))
    (same : ∀ u v, u ≠ v → Same n A (σ u) m (σ v) m) :
    ∃ a, A a ∧ (∀ j, Two a (dir n m) (σ j)) ∧ ∀ j, (σ j).testBit j.val = a.testBit j.val := by
  let i : Fin n := ⟨dir n m,dir_lt hm⟩
  have two : ∀ j, Two (σ i) (dir n m) (σ j) := by
    intro j
    by_cases e : i = j
    · subst e; exact Or.inl rfl
    · rcases (same i j e).link with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.2
  refine ⟨σ i,aσ i,two,?_⟩
  intro j
  by_cases e : j = i
  · rw [e]
  · rcases two j with h | h <;> rw [h]
    rw [flip_bit,if_neg (fun h => e (Fin.ext h))]

/-- Within one setting all uniform poses lead to one pose. -/
theorem to_rest (hn : 0 < n) (hA : ∀ s, A s → s < 2^n) {a i : Nat} (aa : A a)
    (hi : i < n) : ∀ (l : List (Fin n)) (σ : Fin n → Nat) (m : Nat), m < len n → dir n m = i →
      (∀ j, A (σ j)) → (∀ j, Two a i (σ j)) → (∀ j, (σ j).testBit j.val = a.testBit j.val) →
      (∀ j, σ j = a ∨ j ∈ l) →
      Drift ((bars n A).play (eyes n)) (uni σ m) (uni (fun _ => a) 0) := by
  intro l
  induction l with
  | nil =>
    intro σ m hm _ _ _ _ h
    have : σ = fun _ => a := funext fun j => (h j).elim id (fun m => nomatch m)
    subst this
    exact retune (fun _ => hA a aa) hm (len_pos hn)
      (fun x y _ _ near u v _ => ⟨aa,aa,near,Or.inl rfl⟩)
  | cons k l ih =>
    intro σ m hm dm aσ two half h
    by_cases e : σ k = a
    · refine ih σ m hm dm aσ two half ?_
      intro j
      rcases h j with g | g
      · exact Or.inl g
      · cases g with
        | head => exact Or.inl e
        | tail _ g => exact Or.inr g
    · have fk : σ k = flip i a := (two k).elim (fun g => absurd g e) id
      have af : A (flip i a) := fk ▸ aσ k
      have hc : cen n i k.val < len n := cen_lt hi k.isLt
      have dc : dir n (cen n i k.val) = i := cen_dir k.isLt
      have inside : ∀ x, Between m x (cen n i k.val) → dir n x = i := by
        intro x hx
        rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · have := dir_mono (n := n) h1; have := dir_mono (n := n) h2; omega
        · have := dir_mono (n := n) h1; have := dir_mono (n := n) h2; omega
      have tune := retune (A := A) (fun j => hA _ (aσ j)) hm hc (fun x y hx hy near u v _ =>
        same_two (two u) (two v) (aσ u) (aσ v) near (inside x hx) (inside y hy))
      refine tune.join ?_
      have go : Drift ((bars n A).play (eyes n)) (uni σ (cen n i k.val))
          (put k (place n k.val a (cen n i k.val)) (uni σ (cen n i k.val))) := by
        apply travel
        · intro x hx
          have s1 := place_lt (n := n) k.isLt (hA _ (aσ k)) hc
          have s2 := place_lt (n := n) k.isLt (hA _ aa) hc
          refine run_legal hA (σ := σ) (b := a) hc (fun _ _ => rfl)
            (fun j _ => by rw [dc]; exact two j) aa (by rw [dc]; exact af) (cen_mod _ _ _)
            (cen_who k.isLt) ?_ ?_
          · unfold Between uni at hx; omega
          · have := between_div hx hc
            rw [show uni σ (cen n i k.val) k / len n = sw n k.val (σ k) from place_blk hc,fk] at this
            rw [dc]; exact this.swap
        · exact half_place k.isLt (hA _ (aσ k)) (hA _ aa) hc hc (half k)
      refine go.join ?_
      let τ : Fin n → Nat := fun j => if j = k then a else σ j
      have τk : τ k = a := if_pos rfl
      have τj : ∀ j, j ≠ k → τ j = σ j := fun j ne => if_neg ne
      have eq : put k (place n k.val a (cen n i k.val)) (uni σ (cen n i k.val)) =
          uni τ (cen n i k.val) := by
        funext j
        by_cases e : j = k
        · subst e; rw [put_same]; show _ = place n _ (τ j) _; rw [τk]
        · rw [put_other e]; show place n _ (σ j) _ = place n _ (τ j) _; rw [τj j e]
      rw [eq]
      apply ih τ _ hc dc
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]; exact aa
        · rw [τj j e]; exact aσ j
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]; exact Or.inl rfl
        · rw [τj j e]; exact two j
      · intro j
        by_cases e : j = k
        · subst e; rw [τk]
        · rw [τj j e]; exact half j
      · intro j
        by_cases e : j = k
        · subst e; exact Or.inl τk
        · rw [τj j e]
          rcases h j with g | g
          · exact Or.inl g
          · cases g with
            | head => exact absurd rfl e
            | tail _ g => exact Or.inr g

theorem drift_read {M : Machine (Fin n)} {p q : Fin n → Nat}
    (h : Drift (M.play (eyes n)) p q) : (eyes n).read p = (eyes n).read q := by
  induction h with
  | stop => rfl
  | step k _ ih => exact k.2.2.2.trans ih

/-- Every legal pose drifts to the rest pose of an allowed setting. -/
theorem settle (hn : 4 ≤ n) (hA : ∀ s, A s → s < 2^n) {p : Fin n → Nat}
    (lp : (bars n A).Legal p) : ∃ a, A a ∧ (eyes n).read p = word n a ∧
      Drift ((bars n A).play (eyes n)) p (uni (fun _ => a) 0) := by
  have pos : 0 < n := by omega
  obtain ⟨σ,m,hm,aσ,same,d⟩ := to_uniform hn hA lp
  obtain ⟨a,aa,two,half⟩ := uni_setting hm aσ same
  have d' := d.join (to_rest pos hA aa (dir_lt hm) (every n) σ m hm rfl aσ two half
    (fun j => Or.inr (mem_every j)))
  refine ⟨a,aa,?_,d'⟩
  rw [drift_read d',uni_read (len_pos pos) (fun _ => hA a aa)]
  rfl

theorem word_inj {a b : Nat} (ha : a < 2^n) (hb : b < 2^n) (h : word n a = word n b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < n
  · exact congrFun h ⟨x,hx⟩
  · have le : 2^n ≤ 2^x := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

/-- The number with the given bits. -/
def code (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => code g k ^^^ (if g k then 2^k else 0)

theorem code_bit (g : Nat → Bool) (k x : Nat) :
    (code g k).testBit x = (decide (x < k) && g x) := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    unfold code
    rw [Nat.testBit_xor,ih]
    by_cases e : k = x
    · subst e
      have : k < k+1 := by omega
      cases h : g k <;> simp [h]
    · have a : (if g k then 2^k else 0).testBit x = false := by
        split
        · exact Nat.testBit_two_pow_of_ne e
        · exact Nat.zero_testBit x
      have b : decide (x < k+1) = decide (x < k) := by
        simp only [decide_eq_decide]; omega
      rw [a,b]; simp

theorem word_onto (s : Fin n → Bool) : ∃ a, a < 2^n ∧ word n a = s := by
  let g : Nat → Bool := fun x => if h : x < n then s ⟨x,h⟩ else false
  refine ⟨code g n,?_,?_⟩
  · apply Nat.lt_pow_two_of_testBit
    intro x hx
    rw [code_bit]; simp; omega
  · funext j
    show (code g n).testBit j.val = _
    rw [code_bit]
    have : j.val < n := j.isLt
    simp [g,this]

/-- The bar `v` crosses its cut. -/
theorem cross (hn : 0 < n) (hA : ∀ s, A s → s < 2^n) {a : Nat} {v : Fin n} (aa : A a)
    (af : A (flip v.val a)) (off : a.testBit v.val = false) {x : Nat}
    (hx : x + 1 = cut n ∨ x = cut n) :
    (bars n A).Legal (put v x (uni (fun _ => a) (cen n v.val v.val))) := by
  have hc : cen n v.val v.val < len n := cen_lt v.isLt v.isLt
  have dc : dir n (cen n v.val v.val) = v.val := cen_dir v.isLt
  have g1 := sw_lt v.isLt (hA _ aa)
  have g2 := sw_lt v.isLt (hA _ af)
  have e1 := high hn g1
  have e2 := high hn g2
  have b1 : sw n v.val a < 2^(n-1) := by
    have : (sw n v.val a).testBit (n-1) = a.testBit v.val := by
      rw [sw_bit]
      by_cases c : n-1 = v.val
      · rw [if_pos c,c]
      · rw [if_neg c,if_pos rfl]
    rw [this,off] at e1
    have := e1.symm
    simp at this; exact this
  have b2 : 2^(n-1) ≤ sw n v.val (flip v.val a) := by
    have : (sw n v.val (flip v.val a)).testBit (n-1) = (flip v.val a).testBit v.val := by
      rw [sw_bit]
      by_cases c : n-1 = v.val
      · rw [if_pos c,c]
      · rw [if_neg c,if_pos rfl]
    rw [this,flip_bit,if_pos rfl,off] at e2
    have := e2.symm
    simp at this; exact this
  have lp := len_pos hn
  have cs : cut n < size n := by
    unfold cut size
    exact Nat.mul_lt_mul_of_pos_left (pow_up (by omega)) lp
  refine run_legal hA (σ := fun _ => a) (b := a) hc (fun _ _ => rfl) (fun _ _ => Or.inl rfl) aa
    (by rw [dc]; exact af) (cen_mod _ _ _) (cen_who v.isLt) (by omega) ?_
  rw [dc]
  refine Or.inl ⟨?_,?_⟩
  · rw [Nat.le_div_iff_mul_le lp]
    have : (sw n v.val a + 1) * len n ≤ 2^(n-1) * len n := Nat.mul_le_mul_right _ b1
    rw [Nat.add_mul] at this
    unfold cut at hx
    rw [Nat.mul_comm (len n)] at hx
    omega
  · refine Nat.le_trans ?_ b2
    have : x / len n ≤ cut n / len n := div_mono _ (by omega)
    unfold cut at this
    rwa [Nat.mul_div_cancel_left _ lp] at this

/-- The machine is exact. -/
theorem bars_exact (hn : 4 ≤ n) (R : (Fin n → Bool) → Prop) :
    Realizes (bars n fun s => s < 2^n ∧ R (word n s)) (eyes n) R := by
  have pos : 0 < n := by omega
  have hA : ∀ s, (fun s => s < 2^n ∧ R (word n s)) s → s < 2^n := fun s h => h.1
  refine realizes ?_ ?_ ?_ (exits_up ?_)
  · intro p lp
    obtain ⟨a,aa,e,_⟩ := settle hn hA lp
    rw [e]; exact aa.2
  · intro s hs
    obtain ⟨a,ha,e⟩ := word_onto s
    subst e
    refine ⟨uni (fun _ => a) 0,?_,uni_read (len_pos pos) (fun _ => ha)⟩
    apply legal_of
    · intro j; exact place_lt j.isLt ha (len_pos pos)
    · intro u v _; exact ok_same (len_pos pos) (len_pos pos) (same_self ⟨ha,hs⟩)
  · intro p q lp lq e
    obtain ⟨a,aa,ea,da⟩ := settle hn hA lp
    obtain ⟨b,ab,eb,db⟩ := settle hn hA lq
    have : a = b := word_inj aa.1 ab.1 (ea.symm.trans (e.trans eb))
    subst this
    exact da.join (drift_back db)
  · intro s t v hs ht f off
    obtain ⟨a,ha,e⟩ := word_onto s
    subst e
    have et : word n (flip v.val a) = t := by
      funext j
      show (flip v.val a).testBit j.val = t j
      rw [flip_bit]
      by_cases e : j = v
      · subst e
        rw [if_pos rfl]
        have h := f.1
        have o : a.testBit j.val = false := off
        have h' : t j ≠ false := fun g => h (g.trans off.symm)
        rw [o]; cases g : t j
        · exact absurd g h'
        · rfl
      · rw [if_neg (fun h => e (Fin.ext h))]
        exact (f.2 j e).symm
    have hb := flip_lt v.isLt ha
    have off' : a.testBit v.val = false := off
    have cp : 0 < cut n := Nat.mul_pos (len_pos pos) (Nat.pos_pow_of_pos _ (by omega))
    have rest : ∀ x j, j ≠ v →
        decide (cut n ≤ put v x (uni (fun _ => a) (cen n v.val v.val)) j) = word n a j := by
      intro x j ne
      rw [put_other ne]
      have := lab_read (n := n) j.isLt (place_lt j.isLt ha (cen_lt (n := n) v.isLt v.isLt))
      rw [place_lab (cen_lt v.isLt v.isLt)] at this
      exact this.symm
    refine ⟨put v (cut n - 1) (uni (fun _ => a) (cen n v.val v.val)),
      put v (cut n) (uni (fun _ => a) (cen n v.val v.val)),
      cross pos hA ⟨ha,hs⟩ ⟨hb,et.symm ▸ ht⟩ off' (Or.inl (by omega)),
      cross pos hA ⟨ha,hs⟩ ⟨hb,et.symm ▸ ht⟩ off' (Or.inr rfl),?_,?_,
      put_slide (Or.inl (by omega)) _⟩
    · funext j
      show decide (cut n ≤ put v _ _ j) = _
      by_cases e : j = v
      · subst e; rw [put_same,off]
        simp; omega
      · exact rest _ j e
    · funext j
      show decide (cut n ≤ put v _ _ j) = _
      by_cases e : j = v
      · subst e; rw [put_same]
        have h' : t j ≠ false := fun g => f.1 (g.trans off.symm)
        cases g : t j
        · exact absurd g h'
        · simp
      · rw [rest _ j e]; exact (f.2 j e).symm

end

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
