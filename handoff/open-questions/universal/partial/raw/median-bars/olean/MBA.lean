-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import CornerContacts

namespace MedianBars

open PairGates CornerContacts

universe u v w

section
variable {I : Type u} {A : (I → Nat) → Prop} {bars : List I}
variable {p q r a b : I → Nat} {i j l : I}

/-! ## Closest poses on two sides -/

theorem side_mid {s : Side} {x y z : Nat} (hx : s.has x) (hz : s.has z) : s.has (mid x y z) := by
  obtain ⟨t,c⟩ := s
  cases t <;> simp only [Side.has] at * <;> unfold mid <;> omega

theorem dist_symm (p q : I → Nat) (l : List I) : dist p q l = dist q p l := by
  unfold dist
  congr 1
  funext i
  unfold gap; omega

/-- The poses of `A` with bar `i` on side `s`. -/
def On (A : (I → Nat) → Prop) (i : I) (s : Side) (p : I → Nat) : Prop := A p ∧ s.has (p i)

/-- The poses `a` and `b` are as close as any pose of `P` is to any pose of `Q`. -/
structure Closest (bars : List I) (P Q : (I → Nat) → Prop) (a b : I → Nat) : Prop where
  left : P a
  right : Q b
  least : ∀ p q, P p → Q q → dist a b bars ≤ dist p q bars

theorem Closest.symm {P Q : (I → Nat) → Prop} (h : Closest bars P Q a b) : Closest bars Q P b a :=
  ⟨h.right,h.left,fun p q hp hq => by
    rw [dist_symm b a,dist_symm p q]; exact h.least q p hq hp⟩

theorem least_exists {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, Least P n := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,hm⟩ := k
      exact ih m lt hm
    · exact ⟨n,h,fun m hm => Nat.le_of_not_lt fun lt => k ⟨m,lt,hm⟩⟩

theorem closest_exists {P Q : (I → Nat) → Prop} (hp : ∃ p, P p) (hq : ∃ q, Q q) :
    ∃ a b, Closest bars P Q a b := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨n,⟨a,b,ha,hb,e⟩,least⟩ :=
    least_exists (P := fun n => ∃ a b, P a ∧ Q b ∧ dist a b bars = n) ⟨_,p,q,hp,hq,rfl⟩
  exact ⟨a,b,ha,hb,fun p q hp hq => by rw [e]; exact least _ ⟨p,q,hp,hq,rfl⟩⟩

/-- Every pose on the first side has `a` between itself and `b`, on every bar. -/
theorem Closest.gate (cl : Closed A) (every : ∀ i, i ∈ bars) {s : Side} {Q : (I → Nat) → Prop}
    (qa : ∀ q, Q q → A q) (h : Closest bars (On A i s) Q a b) (hp : On A i s p) (c : I) :
    Btw (b c) (a c) (p c) := by
  have mem : On A i s (median a b p) :=
    ⟨cl _ _ _ h.left.1 (qa _ h.right) hp.1,side_mid h.left.2 hp.2⟩
  have le := h.least _ _ mem h.right
  apply Classical.byContradiction
  intro bad
  have : dist (median a b p) b bars < dist a b bars := by
    refine total_lt (fun k => ?_) (i := c) ?_ bars (every c)
    · show gap (mid (a k) (b k) (p k)) (b k) ≤ gap (a k) (b k)
      unfold gap mid; omega
    · show gap (mid (a c) (b c) (p c)) (b c) < gap (a c) (b c)
      unfold Btw at bad
      unfold gap mid; omega
  omega

/-! ## Essential corners -/

/-- No pose of the set is in the corner. -/
def Avoids (A : (I → Nat) → Prop) (c : Corner I) : Prop := ∀ p, A p → ¬c.hits p

/-- The corner is avoided, and two poses of the set that are two steps apart lie on its two sides. -/
def Essential (A : (I → Nat) → Prop) (bars : List I) (c : Corner I) : Prop :=
  c.i ≠ c.j ∧ Avoids A c ∧ ∃ p q, On A c.i c.a p ∧ On A c.j c.b q ∧ dist p q bars = 2

theorem total_pair {f : I → Nat} {l : List I} (nd : l.Nodup) (hi : i ∈ l) (hj : j ∈ l)
    (ne : i ≠ j) : f i + f j ≤ total f l := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    have nd' := List.nodup_cons.mp nd
    have one : ∀ {m}, m ∈ l → f m ≤ total f l := by
      intro m hm
      clear ih hi hj nd nd'
      induction l with
      | nil => cases hm
      | cons k' l ih =>
        simp only [total]
        cases hm with
        | head => omega
        | tail _ hm => have := ih hm; omega
    simp only [total]
    cases hi with
    | head =>
      cases hj with
      | head => exact absurd rfl ne
      | tail _ hj => have := one hj; omega
    | tail _ hi =>
      cases hj with
      | head => have := one hi; omega
      | tail _ hj => have := ih nd'.2 hi hj; omega

open Classical in
theorem total_three {f : I → Nat} {l : List I} (nd : l.Nodup) {k : I} (hi : i ∈ l) (hj : j ∈ l)
    (hk : k ∈ l) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : f i + f j + f k ≤ total f l := by
  have h := total_pair (f := fun m => if m = k then 0 else f m) (l := l) nd hi hj ij
  simp only [if_neg ik,if_neg jk] at h
  have le : ∀ m, (if m = k then 0 else f m) ≤ f m := fun m => by split <;> omega
  have drop : total (fun m => if m = k then 0 else f m) l + f k ≤ total f l := by
    clear h nd hi hj
    induction l with
    | nil => cases hk
    | cons m l ih =>
      simp only [total]
      cases hk with
      | head =>
        have := total_le le l
        have e : (if k = k then 0 else f k) = 0 := if_pos rfl
        rw [e]; omega
      | tail _ hk =>
        have := ih hk
        have := le m
        omega
  omega

theorem gap_pos {x y : Nat} (h : x ≠ y) : 1 ≤ gap x y := by unfold gap; omega

/-- On the two sides of an essential corner there are poses that differ on its two bars only. -/
theorem Essential.near {c : Corner I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (h : Essential A bars c) : ∃ p q, On A c.i c.a p ∧ On A c.j c.b q ∧
      ∀ l, l ≠ c.i → l ≠ c.j → p l = q l := by
  obtain ⟨ne,av,p,q,hp,hq,two⟩ := h
  refine ⟨p,q,hp,hq,fun l li lj => ?_⟩
  apply Classical.byContradiction
  intro bad
  have ei : p c.i ≠ q c.i := fun e => av q hq.1 ⟨e ▸ hp.2,hq.2⟩
  have ej : p c.j ≠ q c.j := fun e => av p hp.1 ⟨hp.2,e ▸ hq.2⟩
  have := total_three (f := fun m => gap (p m) (q m)) nd (every c.i) (every c.j) (every l) ne
    (Ne.symm li) (Ne.symm lj)
  have a := gap_pos ei
  have b := gap_pos ej
  have c := gap_pos bad
  unfold dist at two
  simp only at this
  omega

open Classical in
/-- The bars of an essential corner have to touch. Any machine with rules on pairs of bars that has
the same legal poses has a rule between these two bars that blocks some pair of positions. -/
theorem must_touch {c : Corner I} {M : Machine I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (h : Essential M.Legal bars c) :
    ∃ x y, x ≤ M.top c.i ∧ y ≤ M.top c.j ∧ ¬(M.ok c.i c.j x y ∧ M.ok c.j c.i y x) := by
  obtain ⟨p,q,hp,hq,same⟩ := h.near nd every
  refine ⟨p c.i,q c.j,hp.1.low _,hq.1.low _,fun free => ?_⟩
  have bar : ∀ l, (l = c.j ∧ put c.j (q c.j) p l = q l) ∨ (l ≠ c.j ∧ put c.j (q c.j) p l = p l) := by
    intro l
    by_cases e : l = c.j
    · exact .inl ⟨e,by rw [e,put_same]⟩
    · exact .inr ⟨e,put_other e _ _⟩
  have legal : M.Legal (put c.j (q c.j) p) := by
    refine ⟨fun l => ?_,fun k l ne => ?_⟩
    · rcases bar l with e | e <;> rw [e.2]
      · exact hq.1.low l
      · exact hp.1.low l
    · rcases bar k with e | e <;> rcases bar l with f | f <;> rw [e.2,f.2]
      · exact absurd (e.1.trans f.1.symm) ne
      · by_cases g : l = c.i
        · rw [e.1,g]; exact free.2
        · rw [same l g f.1]; exact hq.1.fit k l ne
      · by_cases g : k = c.i
        · rw [f.1,g]; exact free.1
        · rw [same k g e.1]; exact hq.1.fit k l ne
      · exact hp.1.fit k l ne
  refine h.2.1 _ legal ⟨?_,?_⟩
  · rw [put_other h.1]; exact hp.2
  · rw [put_same]; exact hq.2

/-! ## The essential corners are enough -/

/-- Two closest poses on the two sides of an avoided corner. The first step toward the other pose
moves the bar of the corner and leaves its side. -/
theorem Closest.first (hel : Helped A) (jo : Joined A) (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    {c : Corner I} (av : Avoids A c)
    (h : Closest bars (On A c.i c.a) (On A c.j c.b) a b) :
    ∃ a', A a' ∧ Toward c.i a a' b ∧ dist a b bars = dist a' b bars + 1 := by
  have ne : a ≠ b := fun e => av a h.left.1 ⟨h.left.2,by rw [e]; exact h.right.2⟩
  obtain ⟨n,r⟩ := jo a b h.left.1 h.right.1
  obtain ⟨k,a',ha,tw⟩ := hel a b n r ne
  have drop := tw.drop nd (every k)
  have : k = c.i := by
    apply Classical.byContradiction
    intro off
    have same : a' c.i = a c.i := tw.slide.rest _ (Ne.symm off)
    have := h.least a' b ⟨ha,by rw [same]; exact h.left.2⟩ h.right
    omega
  subst this
  exact ⟨a',ha,tw,drop⟩

theorem side_not_both {s : Side} {x y z : Nat} (hx : s.has x) (hy : ¬s.has y) (lt : x < y)
    (hz : s.has z) : z < y := by
  obtain ⟨t,c⟩ := s
  cases t <;> simp only [Side.has] at * <;> omega

theorem side_not_both' {s : Side} {x y z : Nat} (hx : s.has x) (hy : ¬s.has y) (lt : y < x)
    (hz : s.has z) : y < z := by
  obtain ⟨t,c⟩ := s
  cases t <;> simp only [Side.has] at * <;> omega

theorem essential_hit (cl : Closed A) (jo : Joined A) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) : ∀ n (c : Corner I) a b, Avoids A c → c.i ≠ c.j → c.hits r →
      On A c.i c.a a → On A c.j c.b b → dist a b bars ≤ n →
      ∃ d, Essential A bars d ∧ d.hits r := by
  have hel := helped_of_closed cl
  intro n
  induction n with
  | zero =>
    intro c a b av ne _ ha hb le
    have := dist_zero (p := a) (q := b) (bars := bars) (by omega) c.i (every _)
    exact absurd ⟨this ▸ ha.2,hb.2⟩ (av b hb.1)
  | succ n ih =>
    intro c a₀ b₀ av ne hit ha₀ hb₀ le
    obtain ⟨a,b,h⟩ := closest_exists (bars := bars) ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩
    have le : dist a b bars ≤ n+1 := Nat.le_trans (h.least _ _ ha₀ hb₀) le
    have av' : Avoids A (⟨c.j,c.i,c.b,c.a⟩ : Corner I) := fun p hp k => av p hp ⟨k.2,k.1⟩
    obtain ⟨a',ha',ta,da⟩ := h.first hel jo nd every av
    obtain ⟨b',hb',tb,db⟩ := Closest.first (c := ⟨c.j,c.i,c.b,c.a⟩) hel jo nd every av' h.symm
    have outA : ¬c.a.has (a' c.i) := fun k => by
      have := h.least a' b ⟨ha',k⟩ h.right; omega
    have outB : ¬c.b.has (b' c.j) := fun k => by
      have := h.least a b' h.left ⟨hb',k⟩
      rw [dist_symm b a,dist_symm b' a] at db; omega
    by_cases two : ∀ l, a' l = b' l
    · -- two steps apart
      refine ⟨c,⟨ne,av,a,b,h.left,h.right,?_⟩,hit⟩
      have e : a' = b' := funext two
      have : dist b' a bars = 1 := by
        rw [← e,dist_symm]
        have := ta.drop nd (every _)
        have s := dist_slide nd (every _) ta.slide a'
        have z := dist_self a' bars
        have o := ta.slide.one
        unfold gap at s
        omega
      rw [dist_symm a b,db,this]
    · obtain ⟨l,ne'⟩ := Classical.not_forall.mp two
      -- how the four poses lie on bar l
      have al : (l ≠ c.i ∧ a' l = a l) ∨ l = c.i := by
        by_cases e : l = c.i
        · exact .inr e
        · exact .inl ⟨e,ta.slide.rest l e⟩
      have bl : (l ≠ c.j ∧ b' l = b l) ∨ l = c.j := by
        by_cases e : l = c.j
        · exact .inr e
        · exact .inl ⟨e,tb.slide.rest l e⟩
      have order : (a l ≤ a' l ∧ a' l < b' l ∧ b' l ≤ b l) ∨
          (b l ≤ b' l ∧ b' l < a' l ∧ a' l ≤ a l) := by
        have n1 := ta.nearer
        have o1 := ta.slide.one
        have n2 := tb.nearer
        have o2 := tb.slide.one
        rcases al with ⟨_,e⟩ | e
        · rcases bl with ⟨_,f⟩ | f
          · omega
          · subst f; unfold gap at n2; simp only at *; omega
        · rcases bl with ⟨_,f⟩ | f
          · subst e; unfold gap at n1; simp only at *; omega
          · exact absurd (e.symm.trans f) ne
      have gateA : ∀ p, On A c.i c.a p → Btw (b l) (a l) (p l) := fun p hp =>
        h.gate cl every (fun q hq => hq.1) hp l
      have gateB : ∀ p, On A c.j c.b p → Btw (a l) (b l) (p l) := fun p hp =>
        h.symm.gate cl every (fun q hq => hq.1) hp l
      have smallA : dist a' b bars ≤ n := by omega
      have smallB : dist a b' bars ≤ n := by
        rw [dist_symm b a,dist_symm b' a] at db; omega
      rcases order with o | o
      · by_cases k : r l ≤ a' l
        · have lj : l ≠ c.j := fun e => by
            subst e
            have a1 := (al.resolve_right (Ne.symm ne)).2
            have := side_not_both' (s := c.b) h.right.2 (y := a c.j)
              (fun z => av a h.left.1 ⟨h.left.2,z⟩) (by omega) hit.2
            omega
          refine ih ⟨l,c.j,⟨false,a' l⟩,c.b⟩ a' b (fun p hp z => ?_) lj ⟨k,hit.2⟩
            ⟨ha',Nat.le_refl _⟩ h.right smallA
          have := gateB p ⟨hp,z.2⟩
          have z : p l ≤ a' l := z.1
          unfold Btw at this; omega
        · have li : c.i ≠ l := fun e => by
            subst e
            have := side_not_both (s := c.a) h.left.2 outA (by
              have := ta.slide.one; omega) hit.1
            omega
          refine ih ⟨c.i,l,c.a,⟨true,a' l + 1⟩⟩ a b' (fun p hp z => ?_) li
            ⟨hit.1,by show a' l + 1 ≤ r l; omega⟩ h.left
            ⟨hb',by show a' l + 1 ≤ b' l; omega⟩ smallB
          have := gateA p ⟨hp,z.1⟩
          have z : a' l + 1 ≤ p l := z.2
          unfold Btw at this; omega
      · by_cases k : a' l ≤ r l
        · have lj : l ≠ c.j := fun e => by
            subst e
            have a1 := (al.resolve_right (Ne.symm ne)).2
            have := side_not_both (s := c.b) h.right.2 (y := a c.j)
              (fun z => av a h.left.1 ⟨h.left.2,z⟩) (by omega) hit.2
            omega
          refine ih ⟨l,c.j,⟨true,a' l⟩,c.b⟩ a' b (fun p hp z => ?_) lj ⟨k,hit.2⟩
            ⟨ha',Nat.le_refl _⟩ h.right smallA
          have := gateB p ⟨hp,z.2⟩
          have z : a' l ≤ p l := z.1
          unfold Btw at this; omega
        · have li : c.i ≠ l := fun e => by
            subst e
            have := side_not_both' (s := c.a) h.left.2 outA (by
              have := ta.slide.one; omega) hit.1
            omega
          refine ih ⟨c.i,l,c.a,⟨false,a' l - 1⟩⟩ a b' (fun p hp z => ?_) li
            ⟨hit.1,by show r l ≤ a' l - 1; omega⟩ h.left
            ⟨hb',by show b' l ≤ a' l - 1; omega⟩ smallB
          have := gateA p ⟨hp,z.1⟩
          have z : p l ≤ a' l - 1 := z.2
          unfold Btw at this; omega

/-- **The essential corners are enough.** Let a set of poses be closed under medians and joined by
single steps, and let every place of every track be used. A list of corners that the set avoids,
with every essential corner among them, has exactly this set of legal poses. -/
theorem essential_enough (cl : Closed A) (jo : Joined A) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) (some : ∃ p, A p) {top : I → Nat}
    (low : ∀ p, A p → ∀ i, p i ≤ top i) (used : ∀ i x, x ≤ top i → ∃ p, A p ∧ p i = x)
    {L : List (Corner I)} (av : ∀ c, c ∈ L → Avoids A c)
    (all : ∀ c, Essential A bars c → ∃ d, d ∈ L ∧ d.i ≠ d.j ∧ ∀ p, c.hits p → d.hits p) :
    (corners top L).Legal r ↔ A r := by
  rw [corners_legal]
  constructor
  · intro ⟨lr,ok⟩
    apply Classical.byContradiction
    intro out
    obtain ⟨i,j,s,t,ne,no⟩ := corner_cut every cl jo some (fun i => by
      obtain ⟨p,hp,e⟩ := used i (r i) (lr i)
      exact ⟨p,p,hp,hp,Nat.le_of_eq e,Nat.le_of_eq e.symm⟩) out
    obtain ⟨p,hp,e⟩ := used i (r i) (lr i)
    obtain ⟨q,hq,f⟩ := used j (r j) (lr j)
    obtain ⟨d,ess,hit⟩ := essential_hit (r := r) cl jo nd every _ ⟨i,j,⟨s,r i⟩,⟨t,r j⟩⟩ p q no ne
      ⟨Side.self _ _,Side.self _ _⟩ ⟨hp,e ▸ Side.self _ _⟩ ⟨hq,f ▸ Side.self _ _⟩ (Nat.le_refl _)
    obtain ⟨d',mem,ne',imp⟩ := all d ess
    exact ok d' mem ne' (imp r hit)
  · intro h
    exact ⟨low r h,fun c m _ => av c m r h⟩

end

end MedianBars
