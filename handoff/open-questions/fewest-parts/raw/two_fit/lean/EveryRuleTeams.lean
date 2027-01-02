-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import EveryRuleBars

/-!
Every rule on `n` switches is realized exactly by `n` straight bars whose tracks have at most
`12n²·2^⌈n/2⌉` positions. The number of positions needed for all rules grows at least like
`2^(n/2)/n`, so only the polynomial factor is open. See research/bars/every_rule_bars.md.

The bars form two teams of at least three. A bar names only the switches of its own team, a
segment and a mode. Windows between the teams carry the rule.

* `one_loose`: in a legal pose at most one bar disagrees with the others.
* `settle`: every legal pose leads silently to the rest pose of its setting.
* `crew_exact`: the machine is exact for every rule on `n ≥ 6` switches.
* `every_rule_short`: every rule on `n ≥ 2` switches, with the bound above.
-/

namespace EveryRuleTeams

open PairGates EveryRuleBars

/-! ## Moves for a view with any cuts -/

section
variable {n : Nat} {cu : Fin n → Nat}

theorem read_same {p q : Fin n → Nat} (h : ∀ j, (cu j ≤ p j ↔ cu j ≤ q j)) :
    (sees n cu).read p = (sees n cu).read q := by
  funext j
  show decide (cu j ≤ p j) = decide (cu j ≤ q j)
  simp only [h j]

theorem travel1 {M : Machine (Fin n)} {p : Fin n → Nat} {k : Fin n} {y : Nat}
    (ok : ∀ x, Between (p k) x y → M.Legal (put k x p))
    (half : cu k ≤ p k ↔ cu k ≤ y) :
    Drift (M.play (sees n cu)) p (put k y p) := by
  have one : ∀ {a b}, Between (p k) a y → Between (p k) b y → (b = a+1 ∨ a = b+1) →
      (M.play (sees n cu)).quiet (put k a p) (put k b p) := by
    intro a b ha hb ab
    refine ⟨ok a ha,ok b hb,⟨k,put_slide ab p⟩,?_⟩
    apply read_same
    intro j
    by_cases h : j = k
    · subst h; rw [put_same,put_same]; unfold Between at *; omega
    · rw [put_other h,put_other h]
  have up : ∀ d x, Between (p k) x y → x + d = y →
      Drift (M.play (sees n cu)) (put k x p) (put k y p) := by
    intro d
    induction d with
    | zero => intro x _ e; have : x = y := by omega
              subst this; exact .stop _
    | succ d ih =>
      intro x hx e
      have hx' : Between (p k) (x+1) y := by unfold Between at *; omega
      exact .step (one hx hx' (Or.inl rfl)) (ih (x+1) hx' (by omega))
  have down : ∀ d x, Between (p k) x y → x = y + d →
      Drift (M.play (sees n cu)) (put k x p) (put k y p) := by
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

theorem shift1 {M : Machine (Fin n)} {p q : Fin n → Nat}
    (near : ∀ j, Near (p j) (q j))
    (ok : ∀ r : Fin n → Nat, (∀ j, r j = p j ∨ r j = q j) → M.Legal r)
    (half : ∀ j, cu j ≤ p j ↔ cu j ≤ q j) :
    Drift (M.play (sees n cu)) p q := by
  have main : ∀ l : List (Fin n), ∀ r : Fin n → Nat, (∀ j, r j = p j ∨ r j = q j) →
      (∀ j, r j = q j ∨ j ∈ l) → Drift (M.play (sees n cu)) r q := by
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
      · apply travel1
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

theorem drift_same {M : Machine (Fin n)} {p q : Fin n → Nat}
    (h : Drift (M.play (sees n cu)) p q) : (sees n cu).read p = (sees n cu).read q := by
  induction h with
  | stop => rfl
  | step k _ ih => exact k.2.2.2.trans ih

/-- If every two bars agree or one calls the other, and calls are unique in the sense of the
hypotheses, then at most one bar disagrees with the others. -/
theorem runner_core (hn : 4 ≤ n) {Ag Fr : Fin n → Fin n → Prop}
    (sym : ∀ {a b}, Ag a b → Ag b a)
    (split : ∀ {a b}, a ≠ b → Ag a b ∨ Fr a b ∨ Fr b a)
    (single : ∀ {a b c}, Fr a b → Fr a c → b = c)
    (agree : ∀ {a b c d}, Ag a b → Fr a c → Fr b d → c = d)
    (far : ∀ {l a b c d}, Ag l a → Ag l b → Fr a c → Fr b d → c = d) :
    (∀ u v, u ≠ v → Ag u v) ∨
    ∃ k j, j ≠ k ∧ Fr j k ∧ ∀ u v, u ≠ v → u ≠ k → v ≠ k → Ag u v := by
  by_cases all : ∀ u v, u ≠ v → Ag u v
  · exact Or.inl all
  refine Or.inr ?_
  have : ∃ j k, j ≠ k ∧ Fr j k := by
    apply Classical.byContradiction
    intro none
    apply all
    intro u v ne
    rcases split ne with h | h | h
    · exact h
    · exact absurd ⟨u,v,ne,h⟩ none
    · exact absurd ⟨v,u,ne.symm,h⟩ none
  obtain ⟨j,k,jk,fjk⟩ := this
  by_cases good : ∀ u v, u ≠ v → u ≠ k → v ≠ k → Ag u v
  · exact ⟨k,j,jk,fjk,good⟩
  have : ∃ u v, u ≠ v ∧ u ≠ k ∧ v ≠ k ∧ Fr u v := by
    apply Classical.byContradiction
    intro none
    apply good
    intro u v ne uk vk
    rcases split ne with h | h | h
    · exact h
    · exact absurd ⟨u,v,ne,uk,vk,h⟩ none
    · exact absurd ⟨v,u,ne.symm,vk,uk,h⟩ none
  obtain ⟨u,v,uv,uk,vk,fuv⟩ := this
  have uj : u ≠ j := by
    intro e; subst e; exact vk (single fuv fjk)
  have vj : v = j := by
    apply Classical.byContradiction
    intro vj
    rcases split uj with h | h | h
    · exact vk (agree h fuv fjk)
    · exact vj (single fuv h)
    · exact uk (single h fjk)
  subst vj
  have others : ∀ l, l ≠ u → l ≠ v → l ≠ k → Ag l u ∧ Fr l v := by
    intro l lu lv lk
    rcases split lu with h | h | h
    · rcases split lv with g | g | g
      · exact absurd (far h g fuv fjk) vk
      · exact ⟨h,g⟩
      · exact absurd (single g fjk) lk
    · rcases split lv with g | g | g
      · exact absurd (agree g h fjk) uk
      · exact absurd (single g h) uv.symm
      · exact absurd (single g fjk) lk
    · exact absurd (single h fuv) lv
  refine ⟨v,u,uv,fuv,?_⟩
  have calls : ∀ l, l ≠ v → l ≠ k → Fr l v := by
    intro l lv lk
    by_cases lu : l = u
    · subst lu; exact fuv
    · exact (others l lu lv lk).2
  have base : ∀ a b, a ≠ b → a ≠ v → b ≠ v → a ≠ k → b ≠ k → Ag a b := by
    intro a b ab av bv ak bk
    rcases split ab with h | h | h
    · exact h
    · exact absurd (single h (calls a av ak)) bv
    · exact absurd (single h (calls b bv bk)) av
  obtain ⟨w,wu,wv,wk⟩ := fourth hn u v k
  have runner : ∀ a, a ≠ v → a ≠ k → Ag a k := by
    intro a av ak
    have two : ∃ b, b ≠ a ∧ b ≠ v ∧ b ≠ k := by
      by_cases e : a = u
      · exact ⟨w,fun h => wu (h.trans e),wv,wk⟩
      · exact ⟨u,fun h => e h.symm,uv,uk⟩
    obtain ⟨b,ba,bv,bk⟩ := two
    rcases split ak with h | h | h
    · exact h
    · exact absurd (single h (calls a av ak)) vk.symm
    · rcases split bk with g | g | g
      · exact absurd (agree g (calls b bv bk) h) av.symm
      · exact absurd (single g (calls b bv bk)) vk.symm
      · exact absurd (single g h) ba
  intro a b ab av bv
  by_cases ak : a = k
  · subst ak; exact sym (runner b bv ab.symm)
  · by_cases bk : b = k
    · subst bk; exact runner a av ak
    · exact base a b ab av bv ak bk

end

/-! ## Places -/

/-- Modes of one segment: `3n` for hops, `3n` for an edge. -/
def W (n : Nat) : Nat := 6*n

/-- What a place says: a setting of the own team, a segment and a mode. -/
structure Tag where
  a : Nat
  i : Nat
  e : Nat

def spot (n h j : Nat) (t : Tag) : Nat := W n * (n * sw h (j%h) t.a + t.i) + t.e

def blk (n p : Nat) : Nat := p / W n / n

def tag (n h j p : Nat) : Tag := ⟨sw h (j%h) (blk n p),p / W n % n,p % W n⟩

def room (n h : Nat) : Nat := W n * (n * 2^h)
def gate (n h : Nat) : Nat := W n * (n * 2^(h-1))

theorem spot_div {n h j : Nat} {t : Tag} (he : t.e < W n) :
    spot n h j t / W n = n * sw h (j%h) t.a + t.i := by
  unfold spot
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt he]; rfl

theorem spot_blk {n h j : Nat} {t : Tag} (he : t.e < W n) (hi : t.i < n) :
    blk n (spot n h j t) = sw h (j%h) t.a := by
  unfold blk
  rw [spot_div he,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi]; rfl

theorem spot_tag {n h j : Nat} {t : Tag} (he : t.e < W n) (hi : t.i < n) :
    tag n h j (spot n h j t) = t := by
  unfold tag
  rw [spot_blk he hi,sw_sw,spot_div he,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  have : spot n h j t % W n = t.e := by
    unfold spot; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt he]
  rw [this]

theorem tag_spot (n h j p : Nat) : spot n h j (tag n h j p) = p := by
  unfold spot tag blk
  rw [sw_sw,Nat.div_add_mod,Nat.div_add_mod]

theorem room_pos {n : Nat} (h : Nat) (hn : 0 < n) : 0 < room n h :=
  Nat.mul_pos (by unfold W; omega) (Nat.mul_pos hn (Nat.pos_pow_of_pos _ (by omega)))

theorem spot_lt {n h j : Nat} {t : Tag} (hh : 0 < h) (ha : t.a < 2^h) (he : t.e < W n)
    (hi : t.i < n) : spot n h j t < room n h := by
  have h1 : n * (sw h (j%h) t.a + 1) ≤ n * 2^h :=
    Nat.mul_le_mul_left _ (sw_lt (Nat.mod_lt _ hh) ha)
  have h2 : W n * (n * sw h (j%h) t.a + t.i + 1) ≤ W n * (n * 2^h) :=
    Nat.mul_le_mul_left _ (by rw [Nat.mul_add] at h1; omega)
  rw [Nat.mul_add (W n)] at h2
  unfold spot room
  omega

theorem blk_small {n h p : Nat} (hp : p < room n h) : blk n p < 2^h := by
  unfold blk
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hp)

theorem tag_a {n h j p : Nat} (hh : 0 < h) (hp : p < room n h) : (tag n h j p).a < 2^h :=
  sw_lt (Nat.mod_lt _ hh) (blk_small hp)

theorem tag_i {n : Nat} (h j p : Nat) (hn : 0 < n) : (tag n h j p).i < n := Nat.mod_lt _ hn

theorem tag_e {n : Nat} (h j p : Nat) (hn : 0 < n) : (tag n h j p).e < W n :=
  Nat.mod_lt _ (by unfold W; omega)

theorem gate_blk {n h p : Nat} (hn : 0 < n) : gate n h ≤ p ↔ 2^(h-1) ≤ blk n p := by
  unfold blk gate
  rw [Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le (by unfold W; omega)]
  rw [Nat.mul_comm (2^(h-1)),Nat.mul_comm (n * _)]

/-- The side of a place is the named state of the own switch. -/
theorem tag_side {n h j p : Nat} (hn : 0 < n) (hh : 0 < h) (hp : p < room n h) :
    (tag n h j p).a.testBit (j%h) = decide (gate n h ≤ p) := by
  show (sw h (j%h) (blk n p)).testBit (j%h) = _
  rw [sw_bit,if_pos rfl,high hh (blk_small hp)]
  simp only [gate_blk hn]

/-! ## The part of a setting that one team names -/

def part (h j s : Nat) : Nat := s / 2^(h*(j/h)) % 2^h

theorem part_bit (h j s x : Nat) :
    (part h j s).testBit x = (decide (x < h) && s.testBit (h*(j/h)+x)) := by
  unfold part
  rw [Nat.testBit_mod_two_pow,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem part_own {h : Nat} (hh : 0 < h) (j s : Nat) :
    (part h j s).testBit (j%h) = s.testBit j := by
  rw [part_bit,Nat.div_add_mod]
  simp [Nat.mod_lt j hh]

theorem part_lt (h j s : Nat) : part h j s < 2^h := Nat.mod_lt _ (Nat.pos_pow_of_pos _ (by omega))

theorem part_team {h j k : Nat} (e : j/h = k/h) (s : Nat) : part h j s = part h k s := by
  unfold part; rw [e]

theorem part_flip {h : Nat} (hh : 0 < h) (i j s : Nat) : part h j (flip i s) =
    if i/h = j/h then flip (i%h) (part h j s) else part h j s := by
  apply Nat.eq_of_testBit_eq
  intro x
  have spl := Nat.div_add_mod i h
  have small := Nat.mod_lt i hh
  by_cases hx : x < h
  · have key : h*(j/h)+x = i ↔ i/h = j/h ∧ x = i%h := by
      constructor
      · intro e
        have a : i/h = j/h := by
          rw [← e,Nat.mul_add_div hh,Nat.div_eq_of_lt hx]; rfl
        refine ⟨a,?_⟩
        rw [a] at spl; omega
      · rintro ⟨a,b⟩; rw [← a,b]; exact spl
    rw [part_bit,flip_bit]
    split
    · next e =>
      rw [if_pos (key.mp e).1,flip_bit,if_pos (key.mp e).2,part_bit]
      simp [hx]
    · next e =>
      split
      · next g =>
        rw [flip_bit,if_neg (fun q => e (key.mpr ⟨g,q⟩)),part_bit]
      · rw [part_bit]
  · rw [part_bit]
    split
    · rw [flip_bit,if_neg (by omega),part_bit]; simp [hx]
    · rw [part_bit]; simp [hx]

theorem part_ext {n h : Nat} (hh : 0 < h) (hn : n ≤ 2*h) {u v s t : Nat} (hu : u < n) (hv : v < n)
    (ne : u/h ≠ v/h) (hs : s < 2^n) (ht : t < 2^n) (eu : part h u s = part h u t)
    (ev : part h v s = part h v t) : s = t := by
  have two : ∀ x, x < n → x/h = 0 ∨ x/h = 1 := by
    intro x hx
    have : x/h < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < n
  · have a := two u hu; have b := two v hv; have c := two x hx
    rw [← part_own hh x s,← part_own hh x t]
    by_cases d : x/h = u/h
    · rw [part_team d,part_team d,eu]
    · have d : x/h = v/h := by omega
      rw [part_team d,part_team d,ev]
  · have le : 2^n ≤ 2^x := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht le)]

/-! ## Contacts -/

section
variable (n h : Nat) (A : Nat → Prop)

structure Close (x y : Tag) : Prop where
  near : Near x.e y.e
  seg : x.i = y.i ∨ (x.e < 3*n ∧ y.e < 3*n)

/-- Two bars of team `g` agree. -/
structure Mate (g : Nat) (x y : Tag) : Prop where
  close : Close n x y
  link : x.a = y.a ∨ (3*n ≤ x.e ∧ 3*n ≤ y.e ∧ x.i/h = g ∧ y.a = flip (x.i%h) x.a)

/-- Two bars of different teams agree. -/
structure Pair (u v : Nat) (x y : Tag) : Prop where
  close : Close n x y
  link : ∃ s, A s ∧ x.a = part h u s ∧ y.a = part h v s ∧
    (3*n ≤ x.e → A (flip x.i s)) ∧ (3*n ≤ y.e → A (flip y.i s))

def Sync (u v : Nat) (x y : Tag) : Prop :=
  (u/h = v/h → Mate n h (u/h) x y) ∧ (u/h ≠ v/h → Pair n h A u v x y)

/-- A place calls bar `k`. -/
structure Say (i e k : Nat) : Prop where
  speak : e % 3 = 1
  name : (e < 3*n ∧ e/3 = k) ∨ (3*n ≤ e ∧ e/3 = n+k ∧ k/h = i/h)

/-- Where the called bar `k` may stand, as its own team knows it. -/
structure Hull (k : Nat) (x : Tag) (q : Nat) : Prop where
  hop : x.e < 3*n → sw h (k%h) (blk n q) = x.a
  run : 3*n ≤ x.e → Between (sw h (k%h) x.a) (blk n q) (sw h (k%h) (flip (x.i%h) x.a))

def Free (u k : Nat) (x : Tag) (q : Nat) : Prop :=
  Say n h x.i x.e k ∧ (u/h = k/h → Hull n h k x q)

def Ok (u v p q : Nat) : Prop :=
  Sync n h A u v (tag n h u p) (tag n h v q) ∨ Free n h u v (tag n h u p) q ∨
  Free n h v u (tag n h v q) p

/-- `n` bars in two teams, with equal tracks. -/
def crew : Machine (Fin n) where
  top _ := room n h - 1
  ok u v p q := Ok n h A u.val v.val p q

end

/-- Enough bars in both teams. -/
structure Fair (n h : Nat) : Prop where
  first : 3 ≤ h
  second : h + 3 ≤ n
  both : n ≤ 2*h

section
variable {n h : Nat} {A : Nat → Prop}

theorem Close.symm {x y : Tag} (c : Close n x y) : Close n y x where
  near := ⟨c.near.2,c.near.1⟩
  seg := c.seg.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨e.2,e.1⟩)

theorem Mate.symm {g : Nat} {x y : Tag} (m : Mate n h g x y) : Mate n h g y x where
  close := m.close.symm
  link := by
    rcases m.link with e | ⟨a,b,c,d⟩
    · exact Or.inl e.symm
    · have : x.i = y.i := by have := m.close.seg; omega
      exact Or.inr ⟨b,a,this ▸ c,by rw [← this,d,flip_flip]⟩

theorem Sync.symm {u v : Nat} {x y : Tag} (s : Sync n h A u v x y) : Sync n h A v u y x := by
  constructor
  · intro e; exact e ▸ (s.1 e.symm).symm
  · intro ne
    obtain ⟨c,w,a,b,d,f,g⟩ := s.2 ne.symm
    exact ⟨c.symm,w,a,d,b,g,f⟩

theorem Sync.close {u v : Nat} {x y : Tag} (s : Sync n h A u v x y) : Close n x y := by
  by_cases e : u/h = v/h
  · exact (s.1 e).close
  · exact (s.2 e).close

theorem Ok.symm {u v p q : Nat} (o : Ok n h A u v p q) : Ok n h A v u q p := by
  rcases o with o | o | o
  · exact Or.inl o.symm
  · exact Or.inr (Or.inr o)
  · exact Or.inr (Or.inl o)

theorem say_one {i e k j f l : Nat} (s : Say n h i e k) (t : Say n h j f l)
    (near : e ≤ f+2 ∧ f ≤ e+2) (hn : 0 < n) (hk : k < n) (hl : l < n) : k = l := by
  have := s.speak; have := t.speak; have := s.name; have := t.name
  omega

theorem crew_low (hn : 0 < n) {p : Fin n → Nat} (lp : (crew n h A).Legal p) (j : Fin n) :
    p j < room n h := by
  have := lp.low j
  have := room_pos h hn
  simp only [crew] at *
  omega

theorem crew_of (hn : 0 < n) {p : Fin n → Nat} (small : ∀ j, p j < room n h)
    (ok : ∀ u v, u ≠ v → Ok n h A u.val v.val (p u) (p v)) : (crew n h A).Legal p where
  low j := by have := small j; simp only [crew]; omega
  fit u v ne := ok u v ne

/-- Another bar of the same team, different from two given ones. -/
theorem mate_of (f : Fair n h) (k x : Fin n) :
    ∃ u : Fin n, u ≠ k ∧ u ≠ x ∧ u.val/h = k.val/h := by
  have h1 := f.first; have h2 := f.second; have h3 := f.both
  have hk := k.isLt
  have pick : ∀ b, b + 3 ≤ n → (∀ y, b ≤ y → y < b+3 → y/h = k.val/h) →
      ∃ u : Fin n, u ≠ k ∧ u ≠ x ∧ u.val/h = k.val/h := by
    intro b hb team
    have : ∃ y, b ≤ y ∧ y < b+3 ∧ y ≠ k.val ∧ y ≠ x.val := by
      by_cases c0 : b ≠ k.val ∧ b ≠ x.val
      · exact ⟨b,by omega,by omega,c0⟩
      by_cases c1 : b+1 ≠ k.val ∧ b+1 ≠ x.val
      · exact ⟨b+1,by omega,by omega,c1⟩
      exact ⟨b+2,by omega,by omega,by omega,by omega⟩
    obtain ⟨y,y1,y2,y3,y4⟩ := this
    exact ⟨⟨y,by omega⟩,fun e => y3 (congrArg Fin.val e),fun e => y4 (congrArg Fin.val e),
      team y y1 y2⟩
  by_cases c : k.val < h
  · apply pick 0 (by omega)
    intro y _ hy
    rw [Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt c]
  · apply pick h (by omega)
    intro y y1 y2
    have a : ∀ z, h ≤ z → z < 2*h → z/h = 1 := by
      intro z z1 z2
      have : 1 ≤ z/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have : z/h < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    rw [a y y1 (by omega),a k.val (by omega) (by omega)]

/-- A bar of the other team, different from a given one. -/
theorem rival_of (f : Fair n h) (k x : Fin n) :
    ∃ u : Fin n, u ≠ x ∧ u.val/h ≠ k.val/h := by
  have h1 := f.first; have h2 := f.second; have h3 := f.both
  have hk := k.isLt
  have zero : ∀ z, z < h → z/h = 0 := fun z hz => Nat.div_eq_of_lt hz
  have pos : ∀ z, h ≤ z → 1 ≤ z/h := fun z hz => (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases c : k.val < h
  · obtain ⟨u,_,ux,e⟩ := mate_of f ⟨h,by omega⟩ x
    refine ⟨u,ux,?_⟩
    have := pos h (Nat.le_refl _)
    rw [e,zero _ c]
    show h/h ≠ 0
    omega
  · obtain ⟨u,_,ux,e⟩ := mate_of f ⟨0,by omega⟩ x
    refine ⟨u,ux,?_⟩
    have := pos _ (Nat.le_of_not_lt c)
    rw [e]
    show 0/h ≠ _
    rw [zero 0 (by omega)]
    omega

abbrev T (h : Nat) (p : Fin n → Nat) (u : Fin n) : Tag := tag n h u.val (p u)

/-- In a legal pose at most one bar disagrees with the others. It is called by some bar, and
some bar of its own team knows where it is. -/
theorem one_loose (f : Fair n h) {p : Fin n → Nat} (lp : (crew n h A).Legal p) :
    (∀ u v : Fin n, u ≠ v → Sync n h A u.val v.val (T h p u) (T h p v)) ∨
    ∃ k j m : Fin n, j ≠ k ∧ m ≠ k ∧ m.val/h = k.val/h ∧
      Say n h (T h p j).i (T h p j).e k.val ∧
      (∀ u v : Fin n, u ≠ v → u ≠ k → v ≠ k → Sync n h A u.val v.val (T h p u) (T h p v)) ∧
      (Free n h m.val k.val (T h p m) (p k) ∨ Sync n h A m.val k.val (T h p m) (T h p k)) := by
  have h1 := f.first; have h2 := f.second
  have pos : 0 < n := by omega
  have single : ∀ {a b c : Fin n}, Free n h a.val b.val (T h p a) (p b) →
      Free n h a.val c.val (T h p a) (p c) → b = c := by
    intro a b c x y
    exact Fin.ext (say_one x.1 y.1 (by omega) pos b.isLt c.isLt)
  have core := runner_core (n := n) (by omega)
    (Ag := fun u v => Sync n h A u.val v.val (T h p u) (T h p v))
    (Fr := fun u v => Free n h u.val v.val (T h p u) (p v))
    (fun s => s.symm) (fun ne => lp.fit _ _ ne) single
    (fun {a b c d} s x y => by
      have := s.close.near
      exact Fin.ext (say_one x.1 y.1 (by unfold Near at this; omega) pos c.isLt d.isLt))
    (fun {l a b c d} s t x y => by
      have := s.close.near; have := t.close.near
      exact Fin.ext (say_one x.1 y.1 (by unfold Near at *; omega) pos c.isLt d.isLt))
  rcases core with all | ⟨k,j,jk,c,others⟩
  · exact Or.inl all
  · refine Or.inr ?_
    obtain ⟨u,uk,_,tu⟩ := mate_of f k k
    obtain ⟨v,vk,vu,tv⟩ := mate_of f k u
    rcases lp.fit u k uk with s | s | s
    · exact ⟨k,j,u,jk,uk,tu,c.1,others,Or.inr s⟩
    · exact ⟨k,j,u,jk,uk,tu,c.1,others,Or.inl s⟩
    · rcases lp.fit v k vk with t | t | t
      · exact ⟨k,j,v,jk,vk,tv,c.1,others,Or.inr t⟩
      · exact ⟨k,j,v,jk,vk,tv,c.1,others,Or.inl t⟩
      · exact absurd (single t s) vu

/-! ## Taking over a mode -/

/-- Two bars that agree with a third one and with each other may take over its mode. -/
theorem takeover (f : Fair n h) (hA : ∀ s, A s → s < 2^n) {j u v : Fin n} {z x y : Tag}
    (zx : j = u ∧ z = x ∨ Sync n h A j.val u.val z x)
    (zy : j = v ∧ z = y ∨ Sync n h A j.val v.val z y)
    (xy : Sync n h A u.val v.val x y)
    (ux : 3*n ≤ x.e → 3*n ≤ z.e) (uy : 3*n ≤ y.e → 3*n ≤ z.e) {a b : Nat}
    (ha : a = x.e ∨ a = z.e) (hb : b = y.e ∨ b = z.e) :
    Sync n h A u.val v.val ⟨x.a,x.i,a⟩ ⟨y.a,y.i,b⟩ := by
  have cx : Close n z x := by
    rcases zx with ⟨_,e⟩ | s
    · subst e; exact ⟨by unfold Near; omega,Or.inl rfl⟩
    · exact s.close
  have cy : Close n z y := by
    rcases zy with ⟨_,e⟩ | s
    · subst e; exact ⟨by unfold Near; omega,Or.inl rfl⟩
    · exact s.close
  have c := xy.close
  have n1 := cx.near; have n2 := cy.near; have n3 := c.near
  have s1 := cx.seg; have s2 := cy.seg; have s3 := c.seg
  have close : Close n ⟨x.a,x.i,a⟩ ⟨y.a,y.i,b⟩ := by
    constructor
    · show Near a b; unfold Near at *; omega
    · show x.i = y.i ∨ (a < 3*n ∧ b < 3*n); omega
  constructor
  · intro e
    refine ⟨close,?_⟩
    rcases (xy.1 e).link with l | ⟨l1,l2,l3,l4⟩
    · exact Or.inl l
    · refine Or.inr ⟨?_,?_,l3,l4⟩
      · show 3*n ≤ a; have := ux l1; omega
      · show 3*n ≤ b; have := uy l2; omega
  · intro ne
    obtain ⟨_,s,as,e1,e2,e3,e4⟩ := xy.2 ne
    refine ⟨close,s,as,e1,e2,?_⟩
    -- the joint setting with the edge of the third bar
    have key : 3*n ≤ z.e → x.i = z.i ∧ y.i = z.i ∧ A (flip z.i s) := by
      intro hz
      have i1 : x.i = z.i := by omega
      have i2 : y.i = z.i := by omega
      refine ⟨i1,i2,?_⟩
      by_cases gx : 3*n ≤ x.e
      · rw [← i1]; exact e3 gx
      by_cases gy : 3*n ≤ y.e
      · rw [← i2]; exact e4 gy
      have sx : Sync n h A j.val u.val z x := by
        rcases zx with ⟨_,e⟩ | q
        · subst e; omega
        · exact q
      have sy : Sync n h A j.val v.val z y := by
        rcases zy with ⟨_,e⟩ | q
        · subst e; omega
        · exact q
      by_cases t : j.val/h = u.val/h
      · have l : z.a = x.a := by
          rcases (sx.1 t).link with l | l
          · exact l
          · omega
        obtain ⟨_,s',as',f1,f2,f3,_⟩ := sy.2 (t ▸ ne)
        have : s = s' := part_ext (by have := f.first; omega) f.both u.isLt v.isLt ne
          (hA _ as) (hA _ as') (by rw [← e1,← l,f1,part_team t]) (by rw [← e2,f2])
        subst this; exact f3 hz
      · obtain ⟨_,s',as',f1,f2,f3,_⟩ := sx.2 t
        have tv : j.val/h = v.val/h := by
          have two : ∀ w : Fin n, w.val/h < 2 := fun w =>
            Nat.div_lt_of_lt_mul (by have := f.both; have := w.isLt; omega)
          have := two j; have := two u; have := two v
          omega
        have l : z.a = y.a := by
          rcases (sy.1 tv).link with l | l
          · exact l
          · omega
        have : s = s' := part_ext (by have := f.first; omega) f.both u.isLt v.isLt ne
          (hA _ as) (hA _ as') (by rw [← e1,f2]) (by rw [← e2,← l,f1,part_team tv])
        subst this; exact f3 hz
    constructor
    · intro g
      have g : 3*n ≤ a := g
      show A (flip x.i s)
      have hz : 3*n ≤ z.e := by rcases ha with e | e <;> omega
      obtain ⟨i1,_,q⟩ := key hz
      rw [i1]; exact q
    · intro g
      have g : 3*n ≤ b := g
      show A (flip y.i s)
      have hz : 3*n ≤ z.e := by rcases hb with e | e <;> omega
      obtain ⟨_,i2,q⟩ := key hz
      rw [i2]; exact q

end
end EveryRuleTeams
