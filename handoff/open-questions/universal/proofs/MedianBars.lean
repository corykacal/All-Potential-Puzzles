-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import CornerContacts
/-!
From a median graph to straight bars, and the bars in between that parallel bars need.

A corner contact forbids the poses with one bar at or beyond a place and another bar at or beyond a
place. `corners top L` is the machine with the corners in the list `L` (CornerContacts.lean).

* `builder`: write a median graph as poses at their exact distances. Every list of corners that no
  vertex meets and that has every essential corner in it gives bars whose legal poses are the
  vertices, once each, and whose steps are the edges. `poses_median` is the converse. A corner is
  essential if no vertex meets it and two vertices at distance two lie on its two sides.
* `must_touch`: the two bars of an essential corner touch in every machine with rules on pairs that
  has the same legal poses. `carried_iff`: so bars in given directions that touch only where they
  cross carry the graph exactly when essential corners join bars of different directions.
* `relay_iff`: with relay bars, hidden bars whose steps are silent, the graph is carried exactly when
  there is a schedule, a table of intervals of relay places. `relays_at_least`: one relay never
  settles two contacts that are free of each other. `relay_moves`: relay steps are extra.
  `visible_moves`: the number of visible moves between two poses stays what it is on the graph.
* `triples_count`: for m triples of bars with at most one bar of each on, exactly m relays are needed.
* `tree_bars`, `tree_two`: every finite tree is carried by bars in two directions with two relays.

`Carries` is `Exact` of PairGates.lean, so plays and least prices carry over as well. Lengths, widths
and clearances of the bars are not treated. See research/bars/median_bars.md.
-/

namespace MedianBars

open PairGates CornerContacts

universe u v w x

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
    intro c a b av _ _ ha hb le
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

section
variable {I : Type u} {A : (I → Nat) → Prop} {bars : List I}
variable {p q r a b : I → Nat} {i j l : I}

/-! ## From a median graph to bars -/

theorem total_one {f : I → Nat} {l : List I} (hi : i ∈ l) : f i ≤ total f l := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    simp only [total]
    cases hi with
    | head => omega
    | tail _ hi => have := ih hi; omega

theorem dist_of_slide (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Slide i p q) :
    dist p q bars = 1 := by
  have s := dist_slide nd (every i) h q
  have z := dist_self q bars
  have o := h.one
  unfold gap at s
  omega

theorem slide_of_dist (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : dist p q bars = 1) :
    ∃ i, Slide i p q := by
  have : ∃ i, p i ≠ q i := by
    apply Classical.byContradiction
    intro none
    have e : p = q := funext fun i => Classical.byContradiction fun ne => none ⟨i,ne⟩
    rw [e,dist_self] at h
    omega
  obtain ⟨i,ne⟩ := this
  refine ⟨i,?_,fun j off => ?_⟩
  · have le : gap (p i) (q i) ≤ dist p q bars :=
      total_one (f := fun m => gap (p m) (q m)) (every i)
    unfold gap at le
    omega
  · apply Classical.byContradiction
    intro bad
    have := total_pair (f := fun m => gap (p m) (q m)) nd (every j) (every i) off
    have a := gap_pos ne
    have b := gap_pos (Ne.symm bad)
    unfold dist at h
    simp only at this
    omega

variable {G : Type w} {adj : G → G → Prop} {φ : G → I → Nat}

/-- A walk of exactly `n` edges. -/
inductive Path (adj : G → G → Prop) : G → Nat → G → Prop where
  | stop (x) : Path adj x 0 x
  | step {x y z n} : adj x y → Path adj y n z → Path adj x (n+1) z

/-- The least number of edges between two vertices. -/
def Apart (adj : G → G → Prop) (x y : G) (n : Nat) : Prop := Least (fun k => Path adj x k y) n

/-- The vertex `m` lies on a shortest walk from `x` to `y`. -/
def OnWay (adj : G → G → Prop) (x m y : G) : Prop :=
  ∃ a b, Apart adj x m a ∧ Apart adj m y b ∧ Apart adj x y (a+b)

/-- Exactly one vertex lies on shortest walks between each two of any three vertices. -/
def IsMedian (adj : G → G → Prop) : Prop := ∀ x y z, ∃ m,
  (OnWay adj x m y ∧ OnWay adj y m z ∧ OnWay adj x m z) ∧
  ∀ m', OnWay adj x m' y → OnWay adj y m' z → OnWay adj x m' z → m' = m

/-- A simple graph whose vertices are poses. The distance of two vertices is the sum of the
distances of the bars, and every place of every bar is used. -/
structure Shown (adj : G → G → Prop) (φ : G → I → Nat) (bars : List I) (top : I → Nat) : Prop where
  simple : ∀ x, ¬adj x x
  far : ∀ x y, Apart adj x y (dist (φ x) (φ y) bars)
  low : ∀ x i, φ x i ≤ top i
  used : ∀ i a, a ≤ top i → ∃ x, φ x i = a

theorem apart_same {x y : G} {m n : Nat} (h : Apart adj x y m) (k : Apart adj x y n) : m = n :=
  Nat.le_antisymm (h.2 _ k.1) (k.2 _ h.1)

theorem Shown.adj_iff {top : I → Nat} (sh : Shown adj φ bars top) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) (x y : G) : adj x y ↔ ∃ i, Slide i (φ x) (φ y) := by
  constructor
  · intro h
    apply slide_of_dist nd every
    have one := (sh.far x y).2 1 (.step h (.stop y))
    have : dist (φ x) (φ y) bars ≠ 0 := by
      intro z
      have f := (sh.far x y).1
      rw [z] at f
      cases f
      exact sh.simple x h
    omega
  · intro ⟨i,h⟩
    have f := (sh.far x y).1
    rw [dist_of_slide nd every h] at f
    cases f with
    | step e t => cases t; exact e

theorem Shown.inj {top : I → Nat} (sh : Shown adj φ bars top) {x y : G} (e : φ x = φ y) :
    x = y := by
  have f := (sh.far x y).1
  rw [e,dist_self] at f
  cases f; rfl

theorem Shown.run {top : I → Nat} (sh : Shown adj φ bars top) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) {x y : G} {n : Nat} (h : Path adj x n y) :
    Run (fun p => ∃ x, φ x = p) (φ x) n (φ y) := by
  induction h with
  | stop x => exact .stop ⟨x,rfl⟩
  | step e _ ih =>
    obtain ⟨i,s⟩ := (sh.adj_iff nd every _ _).mp e
    exact .step ⟨_,rfl⟩ s ih

theorem Shown.closed {top : I → Nat} (sh : Shown adj φ bars top) (every : ∀ i, i ∈ bars)
    (md : IsMedian adj) : Closed (fun p => ∃ x, φ x = p) := by
  intro p q r ⟨x,ex⟩ ⟨y,ey⟩ ⟨z,ez⟩
  subst ex ey ez
  obtain ⟨m,⟨a,b,c⟩,_⟩ := md x y z
  have way : ∀ {x y}, OnWay adj x m y → ∀ i, Btw (φ x i) (φ m i) (φ y i) := by
    intro x y ⟨k,l,hk,hl,hs⟩ i
    have e1 := apart_same hk (sh.far _ _)
    have e2 := apart_same hl (sh.far _ _)
    have e3 := apart_same hs (sh.far _ _)
    exact (dist_add (φ x) (φ m) (φ y) bars).2.mp (by omega) i (every i)
  refine ⟨m,funext fun i => ?_⟩
  have a := way a i
  have b := way b i
  have c := way c i
  show φ m i = mid (φ x i) (φ y i) (φ z i)
  unfold Btw at a b c
  unfold mid; omega

/-- **The builder.** Take a median graph whose vertices are written as poses at their exact
distances. Any list of corners that no vertex meets, with every essential corner among them, gives
bars whose legal poses are the vertices, once each, and whose steps are the edges. -/
theorem builder {top : I → Nat} (sh : Shown adj φ bars top) (md : IsMedian adj) (x₀ : G)
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars) {L : List (Corner I)}
    (av : ∀ c, c ∈ L → ∀ x, ¬c.hits (φ x))
    (all : ∀ c, Essential (fun p => ∃ x, φ x = p) bars c →
      ∃ d, d ∈ L ∧ d.i ≠ d.j ∧ ∀ p, c.hits p → d.hits p) :
    (∀ r, (corners top L).Legal r ↔ ∃ x, φ x = r) ∧ (∀ x y, φ x = φ y → x = y) ∧
    ∀ x y, adj x y ↔ ∃ i, Slide i (φ x) (φ y) := by
  refine ⟨fun r => ?_,fun x y => sh.inj,sh.adj_iff nd every⟩
  refine essential_enough (sh.closed every md) ?_ nd every ⟨_,x₀,rfl⟩ ?_ ?_ ?_ all
  · intro p q ⟨x,ex⟩ ⟨y,ey⟩
    subst ex ey
    exact ⟨_,sh.run nd every (sh.far x y).1⟩
  · intro p ⟨x,ex⟩ i
    subst ex; exact sh.low x i
  · intro i a h
    obtain ⟨x,e⟩ := sh.used i a h
    exact ⟨_,⟨x,rfl⟩,e⟩
  · intro c m p ⟨x,ex⟩
    subst ex; exact av c m x

/-- Such a list exists as soon as there are two bars. -/
theorem builder_exists {top : I → Nat} (sh : Shown adj φ bars top) (md : IsMedian adj) (x₀ : G)
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (other : ∀ i : I, ∃ j, j ≠ i) :
    ∃ L : List (Corner I), ∀ r, (corners top L).Legal r ↔ ∃ x, φ x = r := by
  refine corners_of_closed every (sh.closed every md) ?_ ⟨_,x₀,rfl⟩ top ?_ other
  · intro p q ⟨x,ex⟩ ⟨y,ey⟩
    subst ex ey
    exact ⟨_,sh.run nd every (sh.far x y).1⟩
  · intro p ⟨x,ex⟩ i
    subst ex; exact sh.low x i

/-! ## Bars in given directions -/

/-- Two bars with the same direction never touch. -/
def Crossing {D : Type x} (M : Machine I) (dir : I → D) : Prop :=
  ∀ i j, i ≠ j → dir i = dir j → ∀ a b, a ≤ M.top i → b ≤ M.top j → M.ok i j a b

/-- **Bars without relays.** Let every corner of the list be essential. Some machine with rules on
pairs of bars, none between bars of one direction, has the same legal poses exactly when the two
bars of every corner have different directions. -/
theorem carried_iff {D : Type x} (dir : I → D) {top : I → Nat} {L : List (Corner I)}
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (ess : ∀ c, c ∈ L → Essential (corners top L).Legal bars c) :
    (∃ M : Machine I, (∀ p, M.Legal p ↔ (corners top L).Legal p) ∧ Crossing M dir) ↔
      ∀ c, c ∈ L → dir c.i ≠ dir c.j := by
  constructor
  · intro ⟨M,same,cr⟩ c m e
    have eq : (corners top L).Legal = M.Legal := funext fun p => propext (same p).symm
    obtain ⟨a,b,ha,hb,bad⟩ := must_touch (M := M) nd every (eq ▸ ess c m)
    exact bad ⟨cr _ _ (ess c m).1 e a b ha hb,cr _ _ (Ne.symm (ess c m).1) e.symm b a hb ha⟩
  · intro h
    refine ⟨corners top L,fun p => Iff.rfl,?_⟩
    intro i j _ e a b _ _
    intro c m ei ej
    exact absurd (by rw [ei,ej]; exact e) (h c m)

end

/-! ## The converse and an example -/

section
variable {I : Type u} {bars : List I} {M : Machine I}

/-- The graph of legal poses and steps. -/
def stepping (M : Machine I) (x y : {p // M.Legal p}) : Prop := ∃ i, Slide i x.1 y.1

theorem path_run {x y : {p // M.Legal p}} {n : Nat} :
    Path (stepping M) x n y ↔ Run M.Legal x.1 n y.1 := by
  constructor
  · intro h
    induction h with
    | stop x => exact .stop x.2
    | @step x _ _ _ e _ ih => obtain ⟨i,s⟩ := e; exact .step x.2 s ih
  · intro h
    obtain ⟨p,hp⟩ := x
    obtain ⟨q,hq⟩ := y
    simp only at h
    induction h with
    | stop _ => exact .stop _
    | step _ s a ih => exact .step (y := ⟨_,a.first⟩) ⟨_,s⟩ (ih a.first hq)

theorem apart_far {x y : {p // M.Legal p}} {n : Nat} :
    Apart (stepping M) x y n ↔ Far M.Legal x.1 y.1 n := by
  have e : (fun k => Path (stepping M) x k y) = fun k => Run M.Legal x.1 k y.1 :=
    funext fun k => propext path_run
  unfold Apart Far
  rw [e]

/-- **The converse.** If all contacts are corners, the legal poses are joined by steps and every place
is used, then the graph of poses is a median graph and every pose stands at its exact distance. -/
theorem poses_median (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (only : OnlyCorners M)
    (jo : Joined M.Legal) (used : ∀ i a, a ≤ M.top i → ∃ p, M.Legal p ∧ p i = a) :
    Shown (stepping M) (fun x => x.1) bars M.top ∧ IsMedian (stepping M) := by
  have cl := median_legal only
  refine ⟨⟨fun x ⟨i,s⟩ => ?_,fun x y => ?_,fun x i => x.2.low i,fun i a h => ?_⟩,fun x y z => ?_⟩
  · have := s.one; omega
  · obtain ⟨n,a⟩ := jo _ _ x.2 y.2
    exact apart_far.mpr ((far_iff nd every (helped_of_closed cl) a).mpr rfl)
  · obtain ⟨p,hp,e⟩ := used i a h
    exact ⟨⟨p,hp⟩,e⟩
  · obtain ⟨k,a⟩ := jo _ _ x.2 y.2
    obtain ⟨l,b⟩ := jo _ _ x.2 z.2
    obtain ⟨⟨u,v,w⟩,one⟩ := median_graph nd every cl a b
    have way : ∀ {x m y : {p // M.Legal p}},
        OnWay (stepping M) x m y ↔ Amid M.Legal x.1 m.1 y.1 := by
      intro x m y
      constructor <;> intro ⟨a,b,e,f,g⟩
      · exact ⟨a,b,apart_far.mp e,apart_far.mp f,apart_far.mp g⟩
      · exact ⟨a,b,apart_far.mpr e,apart_far.mpr f,apart_far.mpr g⟩
    refine ⟨⟨_,cl _ _ _ x.2 y.2 z.2⟩,⟨way.mpr u,way.mpr v,way.mpr w⟩,fun m a b c => ?_⟩
    exact Subtype.ext (one m.1 (way.mp a) (way.mp b) (way.mp c))

end

section

/-- Bar `true` has places 0, 1, 2 and bar `false` has places 0, 1. Bar `false` is at 1 only while
bar `true` is at 1. The poses are a star with three tips. -/
def starList : List (Corner Bool) :=
  [⟨true,false,⟨false,0⟩,⟨true,1⟩⟩,⟨true,false,⟨true,2⟩,⟨true,1⟩⟩]

def star : Machine Bool := corners (fun b => if b then 2 else 1) starList

theorem star_legal {a b : Nat} : star.Legal (duo b a) ↔ a ≤ 2 ∧ b ≤ 1 ∧ (b = 1 → a = 1) := by
  unfold star
  rw [corners_legal]
  constructor
  · intro ⟨low,h⟩
    have x := h ⟨true,false,⟨false,0⟩,⟨true,1⟩⟩ (by simp [starList]) (by decide)
    have y := h ⟨true,false,⟨true,2⟩,⟨true,1⟩⟩ (by simp [starList]) (by decide)
    have x : ¬(a ≤ 0 ∧ 1 ≤ b) := x
    have y : ¬(2 ≤ a ∧ 1 ≤ b) := y
    have p : a ≤ 2 := low true
    have q : b ≤ 1 := low false
    omega
  · intro ⟨p,q,r⟩
    refine ⟨fun i => by cases i; exact q; exact p,fun c m _ hit => ?_⟩
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m
    · have x : a ≤ 0 := hit.1
      have y : 1 ≤ b := hit.2
      omega
    · have x : 2 ≤ a := hit.1
      have y : 1 ≤ b := hit.2
      omega

/-- Both contacts of the star are essential. So its two bars have to cross. -/
theorem star_essential : ∀ c, c ∈ starList → Essential star.Legal [false,true] c := by
  have tip : ∀ a, (a = 0 ∨ a = 2) → star.Legal (duo 0 a) := fun a h =>
    star_legal.mpr ⟨by omega,by omega,by omega⟩
  have out : star.Legal (duo 1 1) := star_legal.mpr ⟨by omega,by omega,fun _ => rfl⟩
  intro c m
  refine ⟨?_,fun p lp => (corners_legal.mp lp).2 c m ?_,?_⟩
  all_goals
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m
  · decide
  · decide
  · decide
  · decide
  · exact ⟨duo 0 0,duo 1 1,⟨tip 0 (.inl rfl),Nat.le_refl 0⟩,⟨out,Nat.le_refl 1⟩,rfl⟩
  · exact ⟨duo 0 2,duo 1 1,⟨tip 2 (.inr rfl),Nat.le_refl 2⟩,⟨out,Nat.le_refl 1⟩,rfl⟩

theorem star_crosses (dir : Bool → Bool) :
    (∃ M : Machine Bool, (∀ p, M.Legal p ↔ star.Legal p) ∧ Crossing M dir) ↔
      dir true ≠ dir false := by
  refine (carried_iff dir (bars := [false,true]) (by decide) bool_every star_essential).trans ?_
  constructor
  · intro h; exact h _ (List.mem_cons_self _ _)
  · intro h c m
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m <;> exact h

end

section
variable {V : Type u} {H : Type v} {D : Type w}
variable {M : Machine (V ⊕ H)} {N : Machine V} {top : V → Nat} {L : List (Corner V)}
variable {dir : V → D} {across : H → D}

/-! ## Relay bars -/

/-- A function on visible bars and one on relay bars together. -/
def both {B : Type x} (f : V → B) (g : H → B) : V ⊕ H → B
  | .inl i => f i
  | .inr s => g s

/-- The places of the visible bars in a pose of the whole machine. -/
def seen (p : V ⊕ H → Nat) : V → Nat := fun i => p (.inl i)

/-- A machine with visible bars `V` and relay bars `H`. A step of a relay bar is silent. A step of a
visible bar is reported by the name of the bar. -/
def moves (M : Machine (V ⊕ H)) : System (V ⊕ H → Nat) V where
  legal := M.Legal
  quiet p q := M.Legal p ∧ M.Legal q ∧ ∃ s, Slide (.inr s) p q
  event p i q := M.Legal p ∧ M.Legal q ∧ Slide (.inl i) p q

/-- The graph of poses of the visible bars alone. -/
def puzzle (N : Machine V) : Rule (V → Nat) V where
  allowed := N.Legal
  change x i y := N.Legal x ∧ N.Legal y ∧ Slide i x y

/-- The machine `M` with relay bars shows exactly the poses and steps of `N`. Every legal pose shows
a legal pose of `N`, the poses over each one exist and are joined by relay steps alone, and every step
of `N` is one step of the same visible bar. -/
def Carries (M : Machine (V ⊕ H)) (N : Machine V) : Prop := Exact (moves M) (puzzle N) seen

/-- Relay `s` always stands lower while bar `i` is on side `a` than while bar `j` is on side `b`. -/
def Below (M : Machine (V ⊕ H)) (s : H) (i : V) (a : Side) (j : V) (b : Side) : Prop :=
  ∀ p q, M.Legal p → M.Legal q → a.has (seen p i) → b.has (seen q j) → p (.inr s) < q (.inr s)

/-- Two legal poses of `N` on the two sides of the corner that differ on its two bars only. -/
def Near (N : Machine V) (c : Corner V) : Prop :=
  ∃ x y, N.Legal x ∧ N.Legal y ∧ c.a.has (x c.i) ∧ c.b.has (y c.j) ∧
    ∀ l, l ≠ c.i → l ≠ c.j → x l = y l

open Classical in
/-- **Every contact between parallel bars uses a relay that crosses them.** -/
theorem relay_needed {all : List (V ⊕ H)} (every : ∀ k, k ∈ all) (only : OnlyCorners M)
    (cross : Crossing M (both dir across)) (ex : Carries M N) {c : Corner V} (ne : c.i ≠ c.j)
    (av : Avoids N.Legal c) (near : Near N c) (same : dir c.i = dir c.j) :
    ∃ s, across s ≠ dir c.i ∧ (Below M s c.i c.a c.j c.b ∨ Below M s c.j c.b c.i c.a) := by
  obtain ⟨x,y,lx,ly,hx,hy,eq⟩ := near
  obtain ⟨p₀,lp₀,ep⟩ := ex.full lx
  obtain ⟨q₀,lq₀,eq₀⟩ := ex.full ly
  have cl := median_legal only
  obtain ⟨a,b,h⟩ := closest_exists (bars := all) (P := On M.Legal (.inl c.i) c.a)
    (Q := On M.Legal (.inl c.j) c.b) ⟨p₀,lp₀,by rw [← ep] at hx; exact hx⟩
    ⟨q₀,lq₀,by rw [← eq₀] at hy; exact hy⟩
  have ga : ∀ p, M.Legal p → c.a.has (seen p c.i) → ∀ k, Btw (b k) (a k) (p k) :=
    fun p lp hp k => h.gate cl every (fun q hq => hq.1) ⟨lp,hp⟩ k
  have gb : ∀ q, M.Legal q → c.b.has (seen q c.j) → ∀ k, Btw (a k) (b k) (q k) :=
    fun q lq hq k => h.symm.gate cl every (fun q hq => hq.1) ⟨lq,hq⟩ k
  apply Classical.byContradiction
  intro none
  have rest : ∀ k, both dir across k ≠ dir c.i → a k = b k := by
    intro k hk
    apply Classical.byContradiction
    intro bad
    cases k with
    | inl l =>
      have li : l ≠ c.i := fun e => hk (by rw [e]; rfl)
      have lj : l ≠ c.j := fun e => hk (by rw [e]; exact same.symm)
      have u := ga p₀ lp₀ (by rw [← ep] at hx; exact hx) (.inl l)
      have v := gb q₀ lq₀ (by rw [← eq₀] at hy; exact hy) (.inl l)
      have e1 : p₀ (.inl l) = x l := congrFun ep l
      have e2 : q₀ (.inl l) = y l := congrFun eq₀ l
      have e3 := eq l li lj
      unfold Btw at u v; omega
    | inr s =>
      apply none
      refine ⟨s,hk,?_⟩
      by_cases lt : a (.inr s) < b (.inr s)
      · refine .inl fun p q lp lq hp hq => ?_
        have u := ga p lp hp (.inr s)
        have v := gb q lq hq (.inr s)
        unfold Btw at u v; omega
      · refine .inr fun q p lq lp hq hp => ?_
        have u := ga p lp hp (.inr s)
        have v := gb q lq hq (.inr s)
        unfold Btw at u v; omega
  -- exchange bar j alone
  let z : V ⊕ H → Nat := put (.inl c.j) (b (.inl c.j)) a
  have bar : ∀ k, (k = .inl c.j ∧ z k = b k) ∨ (k ≠ .inl c.j ∧ z k = a k) := by
    intro k
    by_cases e : k = .inl c.j
    · exact .inl ⟨e,by rw [e]; exact put_same _ _ _⟩
    · exact .inr ⟨e,put_other e _ _⟩
  have low : ∀ k, z k ≤ M.top k := by
    intro k
    rcases bar k with e | e <;> rw [e.2]
    · exact h.right.1.low k
    · exact h.left.1.low k
  have legal : M.Legal z := by
    refine ⟨low,fun k l kl => ?_⟩
    by_cases par : both dir across k = both dir across l
    · exact cross k l kl par _ _ (low k) (low l)
    · rcases bar k with e | e <;> rcases bar l with f | f
      · exact absurd (e.1.trans f.1.symm) kl
      · have : a l = b l := rest l fun g => par (by rw [e.1,g]; exact same.symm)
        rw [e.2,f.2,this]; exact h.right.1.fit k l kl
      · have : a k = b k := rest k fun g => par (by rw [f.1,g]; exact same)
        rw [e.2,f.2,this]; exact h.right.1.fit k l kl
      · rw [e.2,f.2]; exact h.left.1.fit k l kl
  refine av _ (ex.sound legal) ⟨?_,?_⟩
  · show c.a.has (z (.inl c.i))
    have : z (.inl c.i) = a (.inl c.i) := put_other (fun e => ne (Sum.inl.inj e)) _ _
    rw [this]; exact h.left.2
  · show c.b.has (z (.inl c.j))
    have : z (.inl c.j) = b (.inl c.j) := put_same _ _ _
    rw [this]; exact h.right.2

/-! ## Schedules for relay bars -/

/-- The side `g` of bar `i` occurs in a corner of the list. -/
def Names (L : List (Corner V)) (i : V) (g : Side) : Prop :=
  ∃ c, c ∈ L ∧ ((c.i = i ∧ c.a = g) ∨ (c.j = i ∧ c.b = g))

/-- Some pose shows both sides, or one step leads from a pose with the first to one with the second. -/
def Touch (A : (V → Nat) → Prop) (i : V) (g : Side) (j : V) (h : Side) : Prop :=
  ∃ x y, A x ∧ A y ∧ (x = y ∨ ∃ k, Slide k x y) ∧ g.has (x i) ∧ h.has (y j)

/-- A schedule for relay bars. Relay `s` has the places 0 to `rel s` and lies across the visible bars
of every direction other than `across s`. While bar `i` is on a named side `g`, relay `s` stays between
`lo s i g` and `hi s i g`. Sides that touch have intervals that meet, and for every corner between
parallel bars some relay across them has disjoint intervals for its two sides. -/
structure Plan (L : List (Corner V)) (top : V → Nat) (dir : V → D) (across : H → D) (rel : H → Nat)
    (lo hi : H → V → Side → Nat) : Prop where
  fits : ∀ s i g, lo s i g ≤ rel s
  meets : ∀ s i g j h, dir i ≠ across s → dir j ≠ across s → Names L i g → Names L j h →
    Touch (corners top L).Legal i g j h → lo s i g ≤ hi s j h
  settles : ∀ c, c ∈ L → c.i ≠ c.j → dir c.i = dir c.j → ∃ s, across s ≠ dir c.i ∧
    (hi s c.i c.a < lo s c.j c.b ∨ hi s c.j c.b < lo s c.i c.a)

/-- The machine of a schedule. Corners between crossing bars stay. Corners between parallel bars are
left out, and each relay bar only touches visible bars that it crosses. -/
def relays (L : List (Corner V)) (top : V → Nat) (dir : V → D) (across : H → D) (rel : H → Nat)
    (lo hi : H → V → Side → Nat) : Machine (V ⊕ H) where
  top := both top rel
  ok k l x y := match k, l with
    | .inl i, .inl j => dir i ≠ dir j → (corners top L).ok i j x y
    | .inl i, .inr s => dir i ≠ across s → ∀ g, Names L i g → g.has x → lo s i g ≤ y ∧ y ≤ hi s i g
    | .inr _, _ => True

variable {rel : H → Nat} {lo hi : H → V → Side → Nat} {p q : V ⊕ H → Nat}

theorem relays_legal : (relays L top dir across rel lo hi).Legal p ↔
    (∀ i, seen p i ≤ top i) ∧ (∀ s, p (.inr s) ≤ rel s) ∧
    (∀ c, c ∈ L → c.i ≠ c.j → dir c.i ≠ dir c.j → ¬c.hits (seen p)) ∧
    ∀ i s, dir i ≠ across s → ∀ g, Names L i g → g.has (seen p i) →
      lo s i g ≤ p (.inr s) ∧ p (.inr s) ≤ hi s i g := by
  constructor
  · intro h
    exact ⟨fun i => h.low (.inl i),fun s => h.low (.inr s),
      fun c m ne d => h.fit (.inl c.i) (.inl c.j) (fun e => ne (Sum.inl.inj e)) d c m rfl rfl,
      fun i s d g n hg => h.fit (.inl i) (.inr s) (fun e => by cases e) d g n hg⟩
  · intro ⟨a,b,c,d⟩
    refine ⟨fun k => ?_,fun k l ne => ?_⟩
    · cases k with
      | inl i => exact a i
      | inr s => exact b s
    · cases k with
      | inl i =>
        cases l with
        | inl j =>
          intro dd c' m ei ej hit
          subst ei ej
          exact c c' m (fun e => ne (by rw [e])) dd hit
        | inr s => exact fun dd g n hg => d i s dd g n hg
      | inr s => exact trivial

theorem relays_corners : OnlyCorners (relays L top dir across rel lo hi) := by
  intro k l ne x y hx hy bad
  cases k with
  | inl i =>
    cases l with
    | inl j =>
      have d : dir i ≠ dir j := fun e => bad fun d => absurd e d
      have bad' : ¬(corners top L).ok i j x y := fun h => bad fun _ => h
      obtain ⟨a,b,ha,hb,all⟩ := corners_only top L i j (fun e => ne (by rw [e])) x y hx hy bad'
      exact ⟨a,b,ha,hb,fun x' y' hx' hy' p q h => all x' y' hx' hy' p q (h d)⟩
    | inr s =>
      have : ∃ g, dir i ≠ across s ∧ Names L i g ∧ g.has x ∧ ¬(lo s i g ≤ y ∧ y ≤ hi s i g) := by
        apply Classical.byContradiction
        intro none
        apply bad
        intro d g n hg
        apply Classical.byContradiction
        intro k
        exact none ⟨g,d,n,hg,k⟩
      obtain ⟨g,d,n,hg,out⟩ := this
      by_cases low : y < lo s i g
      · refine ⟨g,⟨false,y⟩,hg,Nat.le_refl y,fun x' y' _ _ hx' hy' h => ?_⟩
        have := (h d g n hx').1
        have hy' : y' ≤ y := hy'
        omega
      · refine ⟨g,⟨true,y⟩,hg,Nat.le_refl y,fun x' y' _ _ hx' hy' h => ?_⟩
        have := (h d g n hx').2
        have hy' : y ≤ y' := hy'
        omega
  | inr s => exact absurd trivial bad

theorem relays_crossing : Crossing (relays L top dir across rel lo hi) (both dir across) := by
  intro k l _ e x y _ _
  cases k with
  | inl i =>
    cases l with
    | inl j => exact fun d => absurd e d
    | inr s => exact fun d => absurd e d
  | inr s => exact trivial

/-- Intervals on a line that meet in pairs have a common place. One place of each relay serves both
ends of a step. -/
theorem Plan.pick (P : Plan L top dir across rel lo hi) {x y : V → Nat}
    (lx : (corners top L).Legal x) (ly : (corners top L).Legal y)
    (st : x = y ∨ ∃ k, Slide k x y) :
    ∃ r : H → Nat, ∀ s, r s ≤ rel s ∧ ∀ i g, dir i ≠ across s → Names L i g →
      (g.has (x i) ∨ g.has (y i)) → lo s i g ≤ r s ∧ r s ≤ hi s i g := by
  have ts : y = x ∨ ∃ k, Slide k y x := by
    cases st with
    | inl e => exact .inl e.symm
    | inr e => obtain ⟨k,h⟩ := e; exact .inr ⟨k,h.back⟩
  have one : ∀ s, ∃ m, m ≤ rel s ∧ ∀ i g, dir i ≠ across s → Names L i g →
      (g.has (x i) ∨ g.has (y i)) → lo s i g ≤ m ∧ m ≤ hi s i g := by
    intro s
    obtain ⟨m,up,least⟩ := least_exists (P := fun m => ∀ i g, dir i ≠ across s → Names L i g →
      (g.has (x i) ∨ g.has (y i)) → lo s i g ≤ m) ⟨rel s,fun i g _ _ _ => P.fits s i g⟩
    refine ⟨m,least _ fun i g _ _ _ => P.fits s i g,fun j h dj nj hj => ⟨up j h dj nj hj,?_⟩⟩
    by_cases zero : m = 0
    · omega
    have : ∃ i g, dir i ≠ across s ∧ Names L i g ∧ (g.has (x i) ∨ g.has (y i)) ∧ m ≤ lo s i g := by
      apply Classical.byContradiction
      intro none
      have := least (m-1) fun i g di ni hi => by
        apply Classical.byContradiction
        intro k
        exact none ⟨i,g,di,ni,hi,by omega⟩
      omega
    obtain ⟨i,g,di,ni,hi',le⟩ := this
    refine Nat.le_trans le (P.meets s i g j h di dj ni nj ?_)
    rcases hi' with a | a <;> rcases hj with b | b
    · exact ⟨x,x,lx,lx,.inl rfl,a,b⟩
    · exact ⟨x,y,lx,ly,st,a,b⟩
    · exact ⟨y,x,ly,lx,ts,a,b⟩
    · exact ⟨y,y,ly,ly,.inl rfl,a,b⟩
  exact ⟨fun s => Classical.choose (one s),fun s => Classical.choose_spec (one s)⟩

open Classical in
theorem relays_joined {all : List (V ⊕ H)} (nd : all.Nodup) (every : ∀ k, k ∈ all) :
    ∀ n (p q : V ⊕ H → Nat), dist p q all = n → (relays L top dir across rel lo hi).Legal p →
      (relays L top dir across rel lo hi).Legal q → seen p = seen q →
      Drift (moves (relays L top dir across rel lo hi)) p q := by
  intro n
  induction n with
  | zero =>
    intro p q e _ _ _
    have : p = q := funext fun k => dist_zero e k (every k)
    rw [this]; exact .stop _
  | succ n ih =>
    intro p q e lp lq same
    have : ∃ k, p k ≠ q k := by
      apply Classical.byContradiction
      intro none
      have : p = q := funext fun k => Classical.byContradiction fun ne => none ⟨k,ne⟩
      rw [this,dist_self] at e
      omega
    obtain ⟨k,ne⟩ := this
    cases k with
    | inl i => exact absurd (congrFun same i) ne
    | inr s =>
      have tw := near_toward ne
      have keep : seen (near (.inr s) q p) = seen p :=
        funext fun i => tw.slide.rest (.inl i) (fun e => by cases e)
      have spot : ∀ t, near (.inr s) q p (.inr t) = p (.inr t) ∨ (t = s ∧
          Btw (p (.inr s)) (near (.inr s) q p (.inr s)) (q (.inr s))) := by
        intro t
        by_cases e : t = s
        · refine .inr ⟨e,?_⟩
          rw [near_self]; unfold Btw
          split <;> omega
        · exact .inl (tw.slide.rest _ fun f => e (Sum.inr.inj f))
      have a := relays_legal.mp lp
      have b := relays_legal.mp lq
      have legal : (relays L top dir across rel lo hi).Legal (near (.inr s) q p) := by
        rw [relays_legal,keep]
        refine ⟨a.1,fun t => ?_,a.2.2.1,fun i t d g n hg => ?_⟩
        · rcases spot t with f | ⟨f,g⟩
          · rw [f]; exact a.2.1 t
          · subst f
            have := a.2.1 t
            have := b.2.1 t
            unfold Btw at g; omega
        · have u := a.2.2.2 i t d g n hg
          have v := b.2.2.2 i t d g n (same ▸ hg)
          rcases spot t with f | ⟨f,g⟩
          · rw [f]; exact u
          · subst f
            unfold Btw at g; omega
      have drop := tw.drop nd (every _)
      exact .step ⟨lp,legal,s,tw.slide⟩ (ih _ q (by omega) legal lq (keep.trans same))

/-- **A schedule gives a machine.** -/
theorem Plan.carries {all : List (V ⊕ H)} (nd : all.Nodup) (every : ∀ k, k ∈ all)
    (P : Plan L top dir across rel lo hi) :
    Carries (relays L top dir across rel lo hi) (corners top L) where
  sound {p} lp := by
    have lp := relays_legal.mp lp
    refine corners_legal.mpr ⟨lp.1,fun c m ne hit => ?_⟩
    by_cases d : dir c.i = dir c.j
    · obtain ⟨s,ds,apart⟩ := P.settles c m ne d
      have u := lp.2.2.2 c.i s (Ne.symm ds) c.a ⟨c,m,.inl ⟨rfl,rfl⟩⟩ hit.1
      have v := lp.2.2.2 c.j s (fun e => ds (by rw [d]; exact e.symm)) c.b
        ⟨c,m,.inr ⟨rfl,rfl⟩⟩ hit.2
      omega
    · exact lp.2.2.1 c m ne d hit
  still {p q} h := by
    obtain ⟨_,_,s,sl⟩ := h
    exact funext fun i => (sl.rest (.inl i) (fun e => by cases e)).symm
  seen := by
    intro p i q ⟨lp,lq,sl⟩
    have sound : ∀ {p}, (relays L top dir across rel lo hi).Legal p →
        (corners top L).Legal (seen p) := by
      intro p lp
      have lp := relays_legal.mp lp
      refine corners_legal.mpr ⟨lp.1,fun c m ne hit => ?_⟩
      by_cases d : dir c.i = dir c.j
      · obtain ⟨s,ds,apart⟩ := P.settles c m ne d
        have u := lp.2.2.2 c.i s (Ne.symm ds) c.a ⟨c,m,.inl ⟨rfl,rfl⟩⟩ hit.1
        have v := lp.2.2.2 c.j s (fun e => ds (by rw [d]; exact e.symm)) c.b
          ⟨c,m,.inr ⟨rfl,rfl⟩⟩ hit.2
        omega
      · exact lp.2.2.1 c m ne d hit
    exact ⟨sound lp,sound lq,sl.one,fun j ne => sl.rest (.inl j) fun e => ne (Sum.inl.inj e)⟩
  full {x} lx := by
    obtain ⟨r,hr⟩ := P.pick lx lx (.inl rfl)
    refine ⟨both x r,relays_legal.mpr ⟨lx.low,fun s => (hr s).1,?_,?_⟩,rfl⟩
    · exact fun c m ne _ => (corners_legal.mp lx).2 c m ne
    · exact fun i s d g n hg => (hr s).2 i g d n (.inl hg)
  joined {p q} lp lq same := relays_joined nd every _ p q rfl lp lq same
  exits {x i y} h := by
    obtain ⟨lx,ly,sl⟩ := h
    obtain ⟨r,hr⟩ := P.pick lx ly (.inr ⟨i,sl⟩)
    have a : (relays L top dir across rel lo hi).Legal (both x r) :=
      relays_legal.mpr ⟨lx.low,fun s => (hr s).1,fun c m ne _ => (corners_legal.mp lx).2 c m ne,
        fun i s d g n hg => (hr s).2 i g d n (.inl hg)⟩
    have b : (relays L top dir across rel lo hi).Legal (both y r) :=
      relays_legal.mpr ⟨ly.low,fun s => (hr s).1,fun c m ne _ => (corners_legal.mp ly).2 c m ne,
        fun i s d g n hg => (hr s).2 i g d n (.inr hg)⟩
    refine ⟨both x r,both y r,a,b,rfl,rfl,a,b,sl.one,fun k ne => ?_⟩
    cases k with
    | inl j => exact sl.rest j fun e => ne (by rw [e])
    | inr s => rfl

end

section
variable {V : Type u} {H : Type v} {D : Type w}
variable {M : Machine (V ⊕ H)} {N : Machine V} {top : V → Nat} {L : List (Corner V)}
variable {dir : V → D} {across : H → D}

/-! ## Schedules are all there is -/

theorem bounds {P : Nat → Prop} {T : Nat} (h : ∀ n, P n → n ≤ T) :
    ∃ l u, l ≤ T ∧ (∀ n, P n → l ≤ n ∧ n ≤ u) ∧ ((∃ n, P n) → P l ∧ P u) := by
  by_cases some : ∃ n, P n
  · obtain ⟨l,hl,low⟩ := least_exists some
    obtain ⟨n,hn⟩ := some
    obtain ⟨d,⟨k,hk,e⟩,least⟩ := least_exists (P := fun d => ∃ k, P k ∧ T - k = d) ⟨_,n,hn,rfl⟩
    refine ⟨l,k,h l hl,fun m hm => ⟨low m hm,?_⟩,fun _ => ⟨hl,hk⟩⟩
    have := least _ ⟨m,hm,rfl⟩
    have := h m hm
    have := h k hk
    omega
  · exact ⟨0,0,Nat.zero_le _,fun n hn => absurd ⟨n,hn⟩ some,fun h => absurd h some⟩

/-- **Relays are schedules.** Let every corner of the list be between two bars and have a legal pose on
each side that differ on these two bars only. With the given directions, a machine with relay bars,
with corner contacts only and none between parallel bars, shows the poses and steps of the visible
bars exactly when there is a schedule. -/
theorem relay_iff {all : List (V ⊕ H)} (nd : all.Nodup) (every : ∀ k, k ∈ all)
    (tight : ∀ c, c ∈ L → c.i ≠ c.j ∧ Near (corners top L) c) :
    (∃ M : Machine (V ⊕ H), OnlyCorners M ∧ Crossing M (both dir across) ∧
      Carries M (corners top L)) ↔ ∃ rel lo hi, Plan L top dir across rel lo hi := by
  constructor
  · intro ⟨M,only,cross,ex⟩
    let P : H → V → Side → Nat → Prop := fun s i g n =>
      ∃ p, M.Legal p ∧ g.has (seen p i) ∧ p (.inr s) = n
    have ends : ∀ s i g, ∃ lu : Nat × Nat, lu.1 ≤ M.top (.inr s) ∧
        (∀ n, P s i g n → lu.1 ≤ n ∧ n ≤ lu.2) ∧ ((∃ n, P s i g n) → P s i g lu.1 ∧ P s i g lu.2) := by
      intro s i g
      obtain ⟨l,u,a,b,c⟩ := bounds (P := P s i g) (T := M.top (.inr s)) (by
        intro n ⟨p,lp,_,e⟩
        rw [← e]; exact lp.low _)
      exact ⟨(l,u),a,b,c⟩
    let E := fun s i g => Classical.choose (ends s i g)
    have hE : ∀ s i g, _ := fun s i g => Classical.choose_spec (ends s i g)
    refine ⟨fun s => M.top (.inr s),fun s i g => (E s i g).1,fun s i g => (E s i g).2,
      fun s i g => (hE s i g).1,?_,?_⟩
    · intro s i g j h _ _ _ _ ⟨x,y,lx,ly,st,hg,hh⟩
      have : ∃ p q, M.Legal p ∧ M.Legal q ∧ seen p = x ∧ seen q = y ∧ p (.inr s) = q (.inr s) := by
        rcases st with e | ⟨k,sl⟩
        · obtain ⟨p,lp,e'⟩ := ex.full lx
          exact ⟨p,p,lp,lp,e',e'.trans e,rfl⟩
        · obtain ⟨p,q,lp,lq,e1,e2,ev⟩ := ex.exits (s := x) (l := k) (t := y) ⟨lx,ly,sl⟩
          exact ⟨p,q,lp,lq,e1,e2,(ev.2.2.rest (.inr s) fun e => by cases e).symm⟩
      obtain ⟨p,q,lp,lq,e1,e2,e⟩ := this
      have a := ((hE s i g).2.1 _ ⟨p,lp,by rw [e1]; exact hg,rfl⟩).1
      have b := ((hE s j h).2.1 _ ⟨q,lq,by rw [e2]; exact hh,rfl⟩).2
      show (E s i g).1 ≤ (E s j h).2
      have a : (E s i g).1 ≤ p (.inr s) := a
      have b : q (.inr s) ≤ (E s j h).2 := b
      omega
    · intro c m ne same
      obtain ⟨_,near⟩ := tight c m
      obtain ⟨s,ds,low⟩ := relay_needed every only cross ex ne
        (fun p lp => (corners_legal.mp lp).2 c m ne) near same
      obtain ⟨x,y,lx,ly,hx,hy,_⟩ := near
      obtain ⟨p,lp,e1⟩ := ex.full lx
      obtain ⟨q,lq,e2⟩ := ex.full ly
      have a := (hE s c.i c.a).2.2 ⟨_,p,lp,by rw [e1]; exact hx,rfl⟩
      have b := (hE s c.j c.b).2.2 ⟨_,q,lq,by rw [e2]; exact hy,rfl⟩
      refine ⟨s,ds,?_⟩
      show (E s c.i c.a).2 < (E s c.j c.b).1 ∨ (E s c.j c.b).2 < (E s c.i c.a).1
      obtain ⟨⟨p1,l1,h1,v1⟩,⟨p2,l2,h2,v2⟩⟩ := a
      obtain ⟨⟨q1,k1,g1,w1⟩,⟨q2,k2,g2,w2⟩⟩ := b
      have v1 : p1 (.inr s) = (E s c.i c.a).1 := v1
      have v2 : p2 (.inr s) = (E s c.i c.a).2 := v2
      have w1 : q1 (.inr s) = (E s c.j c.b).1 := w1
      have w2 : q2 (.inr s) = (E s c.j c.b).2 := w2
      rcases low with low | low
      · have := low p2 q1 l2 k1 h2 g1
        omega
      · have := low q2 p1 k2 l1 g2 h1
        omega
  · intro ⟨rel,lo,hi,P⟩
    exact ⟨_,relays_corners,relays_crossing,P.carries nd every⟩

/-! ## Counting relays -/

theorem squeeze : ∀ (h m : Nat) (f : Nat → Nat), (∀ i, i < m → f i < h) →
    (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ h := by
  intro h
  induction h with
  | zero =>
    intro m f small _
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m => exact absurd (small 0 (by omega)) (by omega)
  | succ h ih =>
    intro m f small inj
    cases m with
    | zero => omega
    | succ m =>
      have := ih m (fun i => if f i = h then f m else f i) (fun i hi => by
        have a := small i (by omega)
        have b := small m (by omega)
        by_cases e : f i = h
        · simp only [if_pos e]
          have : f m ≠ h := fun k => by
            have := inj i m (by omega) (by omega) (e.trans k.symm); omega
          omega
        · simp only [if_neg e]; omega) (fun i j hi hj e => by
        have im : f i ≠ f m := fun k => by
          have := inj i m (by omega) (by omega) k; omega
        have jm : f j ≠ f m := fun k => by
          have := inj j m (by omega) (by omega) k; omega
        by_cases a : f i = h <;> by_cases b : f j = h
        · exact inj i j (by omega) (by omega) (a.trans b.symm)
        · simp only [if_pos a,if_neg b] at e; exact absurd e.symm jm
        · simp only [if_neg a,if_pos b] at e; exact absurd e im
        · simp only [if_neg a,if_neg b] at e; exact inj i j (by omega) (by omega) e)
      omega

theorem squeeze_fin {m h : Nat} (f : Fin m → Fin h) (inj : ∀ i j, f i = f j → i = j) : m ≤ h := by
  refine squeeze h m (fun i => if k : i < m then (f ⟨i,k⟩).val else 0) (fun i hi => ?_)
    (fun i j hi hj e => ?_)
  · simp only [dif_pos hi]; exact (f _).isLt
  · simp only [dif_pos hi,dif_pos hj] at e
    exact congrArg Fin.val (inj _ _ (Fin.ext e))

/-- Every side of the first corner occurs together with every side of the second in a legal pose. -/
def Free (N : Machine V) (c d : Corner V) : Prop :=
  (∃ x, N.Legal x ∧ c.a.has (x c.i) ∧ d.a.has (x d.i)) ∧
  (∃ x, N.Legal x ∧ c.a.has (x c.i) ∧ d.b.has (x d.j)) ∧
  (∃ x, N.Legal x ∧ c.b.has (x c.j) ∧ d.a.has (x d.i)) ∧
  (∃ x, N.Legal x ∧ c.b.has (x c.j) ∧ d.b.has (x d.j))

/-- **One relay never settles two free contacts.** If `m` contacts between parallel bars are free of
each other in pairs, at least `m` relay bars are needed. -/
theorem relays_at_least {m h : Nat} {across : Fin h → D} {M : Machine (V ⊕ Fin h)}
    {all : List (V ⊕ Fin h)} (every : ∀ k, k ∈ all) (only : OnlyCorners M)
    (cross : Crossing M (both dir across)) (ex : Carries M N) (c : Fin m → Corner V)
    (ne : ∀ q, (c q).i ≠ (c q).j) (av : ∀ q, Avoids N.Legal (c q)) (near : ∀ q, Near N (c q))
    (same : ∀ q, dir (c q).i = dir (c q).j) (free : ∀ q r, q ≠ r → Free N (c q) (c r)) : m ≤ h := by
  have pick := fun q => relay_needed every only cross ex (ne q) (av q) (near q) (same q)
  refine squeeze_fin (fun q => Classical.choose (pick q)) fun q r e => ?_
  apply Classical.byContradiction
  intro qr
  have hq := (Classical.choose_spec (pick q)).2
  have hr := (Classical.choose_spec (pick r)).2
  have e : Classical.choose (pick q) = Classical.choose (pick r) := e
  rw [← e] at hr
  obtain ⟨⟨x1,l1,a1,b1⟩,⟨x2,l2,a2,b2⟩,⟨x3,l3,a3,b3⟩,⟨x4,l4,a4,b4⟩⟩ := free q r qr
  obtain ⟨p1,k1,e1⟩ := ex.full l1
  obtain ⟨p2,k2,e2⟩ := ex.full l2
  obtain ⟨p3,k3,e3⟩ := ex.full l3
  obtain ⟨p4,k4,e4⟩ := ex.full l4
  rw [← e1] at a1 b1
  rw [← e2] at a2 b2
  rw [← e3] at a3 b3
  rw [← e4] at a4 b4
  rcases hq with hq | hq <;> rcases hr with hr | hr
  · have := hq p2 p3 k2 k3 a2 a3
    have := hr p3 p2 k3 k2 b3 b2
    omega
  · have := hq p1 p4 k1 k4 a1 a4
    have := hr p4 p1 k4 k1 b4 b1
    omega
  · have := hq p4 p1 k4 k1 a4 a1
    have := hr p1 p4 k1 k4 b1 b4
    omega
  · have := hq p3 p2 k3 k2 a3 a2
    have := hr p2 p3 k2 k3 b2 b3
    omega

/-- **Relay steps are extra.** To go from one side of a contact between parallel bars to the other
some relay bar has to move. -/
theorem relay_moves {all : List (V ⊕ H)} (every : ∀ k, k ∈ all) (only : OnlyCorners M)
    (cross : Crossing M (both dir across)) (ex : Carries M N) {c : Corner V} (ne : c.i ≠ c.j)
    (av : Avoids N.Legal c) (near : Near N c) (same : dir c.i = dir c.j) {p q : V ⊕ H → Nat}
    (lp : M.Legal p) (lq : M.Legal q) (hp : c.a.has (seen p c.i)) (hq : c.b.has (seen q c.j)) :
    ∃ s, p (.inr s) ≠ q (.inr s) := by
  obtain ⟨s,_,h⟩ := relay_needed every only cross ex ne av near same
  refine ⟨s,fun e => ?_⟩
  rcases h with h | h
  · have := h p q lp lq hp hq; omega
  · have := h q p lq lp hq hp; omega

/-- The least number of visible moves is the distance on the graph, whatever the relay bars do. -/
theorem visible_moves (ex : Carries M N) {p q : V ⊕ H → Nat} (lp : M.Legal p) (lq : M.Legal q)
    (n : Nat) : Least (fun k => ∃ x, Play (moves M) p x q ∧ x.length = k) n ↔
      Least (fun k => ∃ x, Walk (puzzle N) (seen p) x (seen q) ∧ x.length = k) n :=
  ex.distance lp lq n

end

/-! ## Triples of bars: the count is sharp -/

section

def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (fins n).map Fin.succ

theorem fins_all : ∀ {n : Nat} (i : Fin n), i ∈ fins n
  | n+1, ⟨0,_⟩ => List.mem_cons_self _ _
  | n+1, ⟨k+1,h⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k,by omega⟩,fins_all _,rfl⟩)

open Classical in
theorem no_repeats {A : Type u} (l : List A) : ∃ l' : List A, l'.Nodup ∧ ∀ i, i ∈ l → i ∈ l' := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨l',nd,sub⟩ := ih
    by_cases k : a ∈ l'
    · refine ⟨l',nd,fun i h => ?_⟩
      cases h with
      | head => exact k
      | tail _ h => exact sub i h
    · refine ⟨a :: l',List.nodup_cons.mpr ⟨k,nd⟩,fun i h => ?_⟩
      cases h with
      | head => exact List.mem_cons_self _ _
      | tail _ h => exact List.mem_cons_of_mem _ (sub i h)

/-- "On" is place 1 of a bar with two places. -/
def on : Side := ⟨true,1⟩

/-- Bars `a` and `b` are never both on. -/
def apart {V : Type u} (a b : V) : Corner V := ⟨a,b,on,on⟩

/-- In each of `m` triples of bars at most one bar is on. -/
def tripleList (m : Nat) : List (Corner (Fin m × Fin 3)) :=
  (fins m).bind fun q => [apart (q,0) (q,1),apart (q,0) (q,2),apart (q,1) (q,2)]

def triples (m : Nat) : Machine (Fin m × Fin 3) := corners (fun _ => 1) (tripleList m)

theorem triple_mem {m : Nat} {c : Corner (Fin m × Fin 3)} : c ∈ tripleList m ↔
    ∃ q, c = apart (q,0) (q,1) ∨ c = apart (q,0) (q,2) ∨ c = apart (q,1) (q,2) := by
  unfold tripleList
  rw [List.mem_bind]
  constructor
  · intro ⟨q,_,h⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h
    exact ⟨q,h⟩
  · intro ⟨q,h⟩
    exact ⟨q,fins_all q,by simpa using h⟩

theorem triples_legal {m : Nat} {p : Fin m × Fin 3 → Nat} : (triples m).Legal p ↔
    (∀ k, p k ≤ 1) ∧ ∀ q a b, a ≠ b → ¬(1 ≤ p (q,a) ∧ 1 ≤ p (q,b)) := by
  unfold triples
  rw [corners_legal]
  constructor
  · intro ⟨low,h⟩
    refine ⟨low,fun q => ?_⟩
    have x := h (apart (q,0) (q,1)) (triple_mem.mpr ⟨q,.inl rfl⟩) (by
      intro e; exact absurd (Prod.mk.inj e).2 (by decide))
    have y := h (apart (q,0) (q,2)) (triple_mem.mpr ⟨q,.inr (.inl rfl)⟩) (by
      intro e; exact absurd (Prod.mk.inj e).2 (by decide))
    have z := h (apart (q,1) (q,2)) (triple_mem.mpr ⟨q,.inr (.inr rfl)⟩) (by
      intro e; exact absurd (Prod.mk.inj e).2 (by decide))
    have x : ¬(1 ≤ p (q,0) ∧ 1 ≤ p (q,1)) := x
    have y : ¬(1 ≤ p (q,0) ∧ 1 ≤ p (q,2)) := y
    have z : ¬(1 ≤ p (q,1) ∧ 1 ≤ p (q,2)) := z
    have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    intro a b ne
    rcases three a with e | e | e <;> rcases three b with f | f | f <;> subst e f <;>
      first
        | exact absurd rfl ne
        | omega
  · intro ⟨low,h⟩
    refine ⟨low,fun c m ne hit => ?_⟩
    obtain ⟨q,e⟩ := triple_mem.mp m
    rcases e with e | e | e <;> subst e <;> exact h q _ _ (by decide) hit

end

section

/-- A list of all bars of a machine with `m` triples and `h` relays. -/
def crew (m h : Nat) : List ((Fin m × Fin 3) ⊕ Fin h) :=
  ((fins m).bind fun q => (fins 3).map fun a => .inl (q,a)) ++ (fins h).map .inr

theorem crew_all {m h : Nat} (k : (Fin m × Fin 3) ⊕ Fin h) : k ∈ crew m h := by
  unfold crew
  rw [List.mem_append]
  cases k with
  | inl k =>
    exact .inl (List.mem_bind.mpr ⟨k.1,fins_all _,List.mem_map.mpr ⟨k.2,fins_all _,rfl⟩⟩)
  | inr s => exact .inr (List.mem_map.mpr ⟨s,fins_all s,rfl⟩)

/-- Exactly the bars `a` and `b` are on. -/
def pairOn {m : Nat} (a b : Fin m × Fin 3) : Fin m × Fin 3 → Nat :=
  fun j => if j = a ∨ j = b then 1 else 0

theorem pairOn_legal {m : Nat} {a b : Fin m × Fin 3} (h : a = b ∨ a.1 ≠ b.1) :
    (triples m).Legal (pairOn a b) := by
  rw [triples_legal]
  refine ⟨fun k => by unfold pairOn; split <;> omega,fun q x y ne hit => ?_⟩
  have on : ∀ k, 1 ≤ pairOn a b k → k = a ∨ k = b := by
    intro k h
    unfold pairOn at h
    by_cases e : k = a ∨ k = b
    · exact e
    · rw [if_neg e] at h; omega
  have diff : (q,x) ≠ (q,y) := fun e => ne (Prod.mk.inj e).2
  rcases on _ hit.1 with e | e <;> rcases on _ hit.2 with f | f
  · exact diff (e.trans f.symm)
  · rcases h with h | h
    · exact diff (e.trans (h.trans f.symm))
    · rw [← e,← f] at h; exact h rfl
  · rcases h with h | h
    · exact diff (e.trans (h.symm.trans f.symm))
    · rw [← e,← f] at h; exact h rfl
  · exact diff (e.trans f.symm)

theorem pairOn_left {m : Nat} (a b : Fin m × Fin 3) : pairOn a b a = 1 := if_pos (.inl rfl)
theorem pairOn_right {m : Nat} (a b : Fin m × Fin 3) : pairOn a b b = 1 := if_pos (.inr rfl)

theorem two_alike (f : Fin 3 → Bool) : ∃ a b, a ≠ b ∧ f a = f b := by
  by_cases h : f 0 = f 1
  · exact ⟨0,1,by decide,h⟩
  by_cases k : f 0 = f 2
  · exact ⟨0,2,by decide,k⟩
  refine ⟨1,2,by decide,?_⟩
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> simp_all

/-- The one relay of a triple is low while bar 0 is on and high while bar 1 is on. -/
def tripleLow (m h : Nat) (s : Fin h) (k : Fin m × Fin 3) (_ : Side) : Nat :=
  if k.1.val = s.val ∧ k.2 = 1 then 1 else 0

def tripleHigh (m h : Nat) (s : Fin h) (k : Fin m × Fin 3) (_ : Side) : Nat :=
  if k.1.val = s.val ∧ k.2 = 0 then 0 else 1

theorem triple_plan {m h : Nat} (le : m ≤ h) : Plan (H := Fin h) (tripleList m) (fun _ => 1)
    (fun k => decide (k.2 = 2)) (fun _ => true) (fun _ => 1) (tripleLow m h) (tripleHigh m h) where
  fits s i g := by unfold tripleLow; split <;> omega
  meets := by
    intro s i g j k _ _ ni nj ⟨x,y,lx,ly,st,hx,hy⟩
    have up : ∀ {i g}, Names (tripleList m) i g → g = on := by
      intro i g ⟨c,mem,e⟩
      obtain ⟨q,h⟩ := triple_mem.mp mem
      rcases h with h | h | h <;> subst h <;> rcases e with e | e <;> exact e.2.symm
    have e1 := up ni
    have e2 := up nj
    subst e1 e2
    unfold tripleLow tripleHigh
    by_cases a : i.1.val = s.val ∧ i.2 = 1
    · by_cases b : j.1.val = s.val ∧ j.2 = 0
      · exfalso
        have same : i.1 = j.1 := Fin.ext (a.1.trans b.1.symm)
        have ei : i = (i.1,1) := Prod.ext rfl a.2
        have ej : j = (i.1,0) := Prod.ext same.symm b.2
        rw [ei] at hx
        rw [ej] at hy
        have hx : 1 ≤ x (i.1,1) := hx
        have hy : 1 ≤ y (i.1,0) := hy
        have tx := (triples_legal.mp lx).2 i.1 1 0 (by decide)
        have ty := (triples_legal.mp ly).2 i.1 1 0 (by decide)
        rcases st with e | ⟨k,sl⟩
        · rw [e] at tx hx; exact tx ⟨hx,hy⟩
        · by_cases f : (i.1,(1 : Fin 3)) = k
          · have := sl.rest (i.1,0) (fun g => by
              have := (Prod.mk.inj (g.trans f.symm)).2
              exact absurd this (by decide))
            omega
          · have := sl.rest (i.1,1) f
            omega
      · rw [if_neg b]; split <;> omega
    · rw [if_neg a]; omega
  settles := by
    intro c mem _ same
    obtain ⟨q,h⟩ := triple_mem.mp mem
    rcases h with h | h | h
    · subst h
      refine ⟨⟨q.val,Nat.lt_of_lt_of_le q.isLt le⟩,(show true ≠ decide ((0 : Fin 3) = 2) by decide),.inl ?_⟩
      show tripleHigh m h _ (q,0) on < tripleLow m h _ (q,1) on
      unfold tripleLow tripleHigh
      rw [if_pos ⟨rfl,rfl⟩,if_pos ⟨rfl,rfl⟩]; omega
    · subst h
      exact absurd (show decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) from same) (by decide)
    · subst h
      exact absurd (show decide ((1 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) from same) (by decide)

/-- **The count is sharp.** Take `m` triples of bars, at most one of each on. Bars in two directions
with `h` relay bars and corner contacts show exactly this if and only if there is a relay for every
triple, for the best choice of directions. -/
theorem triples_count (m h : Nat) :
    (∃ (dir : Fin m × Fin 3 → Bool) (across : Fin h → Bool) (M : Machine ((Fin m × Fin 3) ⊕ Fin h)),
      OnlyCorners M ∧ Crossing M (both dir across) ∧ Carries M (triples m)) ↔ m ≤ h := by
  constructor
  · intro ⟨dir,across,M,only,cross,ex⟩
    have two := fun q => two_alike fun a => dir (q,a)
    let a := fun q => Classical.choose (two q)
    have ha : ∀ q, ∃ b, a q ≠ b ∧ dir (q,a q) = dir (q,b) := fun q => Classical.choose_spec (two q)
    let b := fun q => Classical.choose (ha q)
    have hb : ∀ q, a q ≠ b q ∧ dir (q,a q) = dir (q,b q) := fun q => Classical.choose_spec (ha q)
    have up : ∀ {q r : Fin m} (x y : Fin 3), q ≠ r → ∃ p, (triples m).Legal p ∧
        on.has (p (q,x)) ∧ on.has (p (r,y)) := fun {q r} x y ne =>
      ⟨pairOn (q,x) (r,y),pairOn_legal (.inr ne),
        Nat.le_of_eq (pairOn_left _ _).symm,Nat.le_of_eq (pairOn_right _ _).symm⟩
    refine relays_at_least crew_all only cross ex (fun q => apart (q,a q) (q,b q))
      (fun q e => (hb q).1 (Prod.mk.inj e).2)
      (fun q p lp hit => (triples_legal.mp lp).2 q _ _ (hb q).1 hit) (fun q => ?_)
      (fun q => (hb q).2)
      (fun q r ne => ⟨up _ _ ne,up _ _ ne,up _ _ ne,up _ _ ne⟩)
    refine ⟨pairOn (q,a q) (q,a q),pairOn (q,b q) (q,b q),pairOn_legal (.inl rfl),
      pairOn_legal (.inl rfl),Nat.le_of_eq (pairOn_left _ _).symm,
      Nat.le_of_eq (pairOn_left _ _).symm,fun l li lj => ?_⟩
    unfold pairOn
    rw [if_neg (fun h => h.elim li li),if_neg (fun h => h.elim lj lj)]
  · intro le
    obtain ⟨all,nd,sub⟩ := no_repeats (crew m h)
    exact ⟨_,_,_,relays_corners,relays_crossing,
      (triple_plan le).carries nd fun k => sub k (crew_all k)⟩

end

/-! ## Trees: two relays are enough -/

section

/-- A finite rooted tree with `n` vertices besides the root. `par v` is the next vertex toward the
root, and `none` stands for the root. `dep` counts the vertices on the way. -/
structure Tree (n : Nat) where
  par : Fin n → Option (Fin n)
  dep : Fin n → Nat
  first : ∀ v, par v = none → dep v = 0
  next : ∀ v u, par v = some u → dep v = dep u + 1

variable {n : Nat} {T : Tree n}

/-- The edges of the tree. Each vertex besides the root is joined to its parent. -/
def Tree.adj (T : Tree n) (x y : Option (Fin n)) : Prop :=
  (∃ v, y = some v ∧ T.par v = x) ∨ (∃ v, x = some v ∧ T.par v = y)

/-- "Off" is place 0. -/
def off : Side := ⟨false,0⟩

open Classical in
/-- One bar with two places for each edge. Two edges that go up from one vertex are never both on,
and an edge is on only if the edge below it is on. -/
noncomputable def Tree.list (T : Tree n) : List (Corner (Fin n)) :=
  (fins n).bind fun v => (fins n).bind fun w =>
    (if v ≠ w ∧ T.par v = T.par w then [apart v w] else []) ++
    (if T.par v = some w then [⟨v,w,on,off⟩] else [])

noncomputable def Tree.bars (T : Tree n) : Machine (Fin n) := corners (fun _ => 1) T.list

theorem Tree.mem {c : Corner (Fin n)} : c ∈ T.list ↔
    (∃ v w, v ≠ w ∧ T.par v = T.par w ∧ c = apart v w) ∨
    ∃ v w, T.par v = some w ∧ c = ⟨v,w,on,off⟩ := by
  unfold Tree.list
  simp only [List.mem_bind,List.mem_append]
  constructor
  · intro ⟨v,_,w,_,h⟩
    rcases h with h | h
    · by_cases k : v ≠ w ∧ T.par v = T.par w
      · rw [if_pos k,List.mem_singleton] at h
        exact .inl ⟨v,w,k.1,k.2,h⟩
      · rw [if_neg k] at h; cases h
    · by_cases k : T.par v = some w
      · rw [if_pos k,List.mem_singleton] at h
        exact .inr ⟨v,w,k,h⟩
      · rw [if_neg k] at h; cases h
  · intro h
    rcases h with ⟨v,w,ne,e,h⟩ | ⟨v,w,e,h⟩
    · refine ⟨v,fins_all v,w,fins_all w,.inl ?_⟩
      rw [if_pos ⟨ne,e⟩,h]; exact List.mem_singleton.mpr rfl
    · refine ⟨v,fins_all v,w,fins_all w,.inr ?_⟩
      rw [if_pos e,h]; exact List.mem_singleton.mpr rfl

theorem Tree.legal {p : Fin n → Nat} : T.bars.Legal p ↔ (∀ v, p v ≤ 1) ∧
    (∀ v w, v ≠ w → T.par v = T.par w → ¬(1 ≤ p v ∧ 1 ≤ p w)) ∧
    ∀ v w, T.par v = some w → 1 ≤ p v → 1 ≤ p w := by
  unfold Tree.bars
  rw [corners_legal]
  constructor
  · intro ⟨low,h⟩
    refine ⟨low,fun v w off e => h (apart v w) (Tree.mem.mpr (.inl ⟨v,w,off,e,rfl⟩)) off,
      fun v w e hv => ?_⟩
    have ne : v ≠ w := fun k => by
      subst k; have := T.next _ _ e; omega
    have := h ⟨v,w,on,off⟩ (Tree.mem.mpr (.inr ⟨v,w,e,rfl⟩)) ne
    apply Classical.byContradiction
    intro k
    exact this ⟨hv,show p w ≤ 0 by omega⟩
  · intro ⟨low,h,k⟩
    refine ⟨low,fun c m ne hit => ?_⟩
    rcases Tree.mem.mp m with ⟨v,w,ne,e,f⟩ | ⟨v,w,e,f⟩ <;> subst f
    · exact h v w ne e hit
    · have a : 1 ≤ p v := hit.1
      have b : p w ≤ 0 := hit.2
      have := k v w e a
      omega

/-- The vertex `v` lies on the way from `w` to the root, or is `w`. -/
inductive Above (T : Tree n) (v : Fin n) : Fin n → Prop where
  | self : Above T v v
  | down {u w} : T.par w = some u → Above T v u → Above T v w

theorem Above.dep {v w : Fin n} (h : Above T v w) : T.dep v ≤ T.dep w := by
  induction h with
  | self => exact Nat.le_refl _
  | down e _ ih => have := T.next _ _ e; omega

theorem Above.same {v w : Fin n} (h : Above T v w) (e : T.dep v = T.dep w) : v = w := by
  cases h with
  | self => rfl
  | down k a => have := a.dep; have := T.next _ _ k; omega

theorem Above.trans {u v w : Fin n} (a : Above T u v) (b : Above T v w) : Above T u w := by
  induction b with
  | self => exact a
  | down e _ ih => exact .down e ih

theorem Above.up {v u w : Fin n} (h : Above T v w) (e : T.par v = some u) : Above T u w :=
  (Above.down e .self).trans h

/-- On the way to the root there is one vertex at every depth. -/
theorem above_at : ∀ d (w : Fin n), d ≤ T.dep w → ∃ v, Above T v w ∧ T.dep v = d := by
  intro d w
  generalize k : T.dep w = m
  induction m generalizing w with
  | zero => intro h; exact ⟨w,.self,by omega⟩
  | succ m ih =>
    intro h
    by_cases e : d = m+1
    · exact ⟨w,.self,by omega⟩
    · cases f : T.par w with
      | none => have := T.first w f; omega
      | some u =>
        have := T.next _ _ f
        obtain ⟨v,a,b⟩ := ih u (by omega) (by omega)
        exact ⟨v,.down f a,b⟩

/-- Two vertices above a third one are one above the other. -/
theorem above_line {u v w : Fin n} (a : Above T u w) (b : Above T v w) :
    Above T u v ∨ Above T v u := by
  induction a with
  | self => exact .inr b
  | @down t w e a ih =>
    cases b with
    | self => exact .inl (.down e a)
    | down f b => rw [e] at f; cases f; exact ih b

open Classical in
/-- The pose of a vertex. The edges on its way to the root are on. -/
noncomputable def mark (T : Tree n) : Option (Fin n) → Fin n → Nat
  | none, _ => 0
  | some w, v => if Above T v w then 1 else 0

open Classical in
theorem mark_eq (v w : Fin n) : mark T (some w) v = if Above T v w then 1 else 0 := rfl

theorem mark_some {v w : Fin n} : 1 ≤ mark T (some w) v ↔ Above T v w := by
  rw [mark_eq]
  by_cases h : Above T v w
  · rw [if_pos h]; exact ⟨fun _ => h,fun _ => Nat.le_refl _⟩
  · rw [if_neg h]; exact ⟨fun k => by omega,fun k => absurd k h⟩

theorem mark_le (x : Option (Fin n)) (v : Fin n) : mark T x v ≤ 1 := by
  cases x with
  | none => exact Nat.zero_le _
  | some w => rw [mark_eq]; split <;> omega

/-- Poses with places 0 and 1 agree when the same bars are on. -/
theorem same_on {p q : Fin n → Nat} (hp : ∀ v, p v ≤ 1) (hq : ∀ v, q v ≤ 1)
    (h : ∀ v, 1 ≤ p v ↔ 1 ≤ q v) : p = q := funext fun v => by
  have a := hp v
  have b := hq v
  have c := h v
  omega

theorem siblings {u v : Fin n} {w : Fin n} (a : Above T u w) (b : Above T v w)
    (e : T.par u = T.par v) : u = v := by
  have d : T.dep u = T.dep v := by
    cases f : T.par u with
    | none => rw [T.first u f,T.first v (e ▸ f)]
    | some t => rw [T.next u t f,T.next v t (e ▸ f)]
  rcases above_line a b with h | h
  · exact h.same d
  · exact (h.same d.symm).symm

theorem mark_legal (x : Option (Fin n)) : T.bars.Legal (mark T x) := by
  refine Tree.legal.mpr ⟨mark_le x,?_,?_⟩
  · intro v w ne e ⟨a,b⟩
    cases x with
    | none => exact absurd a (by show ¬1 ≤ 0; omega)
    | some t => exact ne (siblings (mark_some.mp a) (mark_some.mp b) e)
  · intro v w e a
    cases x with
    | none => exact absurd a (by show ¬1 ≤ 0; omega)
    | some t => exact mark_some.mpr ((mark_some.mp a).up e)

/-- Every legal pose is the pose of a vertex. -/
theorem legal_mark {p : Fin n → Nat} (h : T.bars.Legal p) : ∃ x, mark T x = p := by
  obtain ⟨low,sib,chain⟩ := Tree.legal.mp h
  by_cases some_on : ∃ v, 1 ≤ p v
  · -- the deepest edge that is on
    have cap : ∀ v, T.dep v ≤ total T.dep (fins n) := fun v => total_one (fins_all v)
    obtain ⟨v₀,h₀⟩ := some_on
    obtain ⟨d,⟨v,hv,e⟩,least⟩ := least_exists
      (P := fun d => ∃ v, 1 ≤ p v ∧ total T.dep (fins n) - T.dep v = d) ⟨_,v₀,h₀,rfl⟩
    have deep : ∀ w, 1 ≤ p w → T.dep w ≤ T.dep v := fun w hw => by
      have := least _ ⟨w,hw,rfl⟩
      have := cap w
      have := cap v
      omega
    have down : ∀ {w}, Above T w v → 1 ≤ p w := by
      have all : ∀ {w t}, Above T w t → 1 ≤ p t → 1 ≤ p w := by
        intro w t a
        induction a with
        | self => exact id
        | down e _ ih => exact fun ht => ih (chain _ _ e ht)
      exact fun {_} h => all h hv
    have one : ∀ d w a, T.dep w = d → T.dep a = d → 1 ≤ p w → 1 ≤ p a → a = w := by
      intro d
      induction d with
      | zero =>
        intro w a hw ha pw pa
        have none_of : ∀ t, T.dep t = 0 → T.par t = none := fun t ht => by
          cases f : T.par t with
          | none => rfl
          | some s => have := T.next _ _ f; omega
        apply Classical.byContradiction
        intro ne
        exact sib a w ne ((none_of a ha).trans (none_of w hw).symm) ⟨pa,pw⟩
      | succ d ih =>
        intro w a hw ha pw pa
        have some_of : ∀ t, T.dep t = d+1 → ∃ s, T.par t = some s := fun t ht => by
          cases f : T.par t with
          | none => have := T.first _ f; omega
          | some s => exact ⟨s,rfl⟩
        obtain ⟨s,es⟩ := some_of w hw
        obtain ⟨t,et⟩ := some_of a ha
        have ds := T.next _ _ es
        have dt := T.next _ _ et
        have st := ih s t (by omega) (by omega) (chain _ _ es pw) (chain _ _ et pa)
        apply Classical.byContradiction
        intro ne
        exact sib a w ne (by rw [et,es,st]) ⟨pa,pw⟩
    refine ⟨some v,same_on (mark_le _) low fun w => ⟨fun k => down (mark_some.mp k),fun k => ?_⟩⟩
    obtain ⟨a,ha,da⟩ := above_at (T.dep w) v (deep w k)
    have := one _ w a rfl da k (down ha)
    exact mark_some.mpr (this ▸ ha)
  · refine ⟨none,same_on (mark_le _) low fun w => ⟨fun k => ?_,fun k => absurd ⟨w,k⟩ some_on⟩⟩
    exact absurd k (by show ¬1 ≤ 0; omega)

theorem mark_inj {x y : Option (Fin n)} (h : mark T x = mark T y) : x = y := by
  have on_of : ∀ w, 1 ≤ mark T (some w) w := fun w => mark_some.mpr .self
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some w =>
      have := on_of w
      rw [← h] at this
      exact absurd this (by show ¬1 ≤ 0; omega)
  | some v =>
    cases y with
    | none =>
      have := on_of v
      rw [h] at this
      exact absurd this (by show ¬1 ≤ 0; omega)
    | some w =>
      have a := on_of v
      have b := on_of w
      rw [h] at a
      rw [← h] at b
      have a := mark_some.mp a
      have b := mark_some.mp b
      have := a.dep
      have := b.dep
      rw [a.same (by omega)]

theorem mark_slide (v : Fin n) : Slide v (mark T (T.par v)) (mark T (some v)) := by
  have a : mark T (some v) v = 1 :=
    Nat.le_antisymm (mark_le _ _) (mark_some.mpr .self)
  have b : mark T (T.par v) v = 0 := by
    cases e : T.par v with
    | none => rfl
    | some u =>
      have := mark_le (T := T) (some u) v
      apply Classical.byContradiction
      intro k
      have := (mark_some.mp (show 1 ≤ mark T (some u) v by omega)).dep
      have := T.next _ _ e
      omega
  refine ⟨.inl (by rw [a,b]),fun w ne => ?_⟩
  have iff : 1 ≤ mark T (some v) w ↔ 1 ≤ mark T (T.par v) w := by
    rw [mark_some]
    cases e : T.par v with
    | none =>
      refine ⟨fun h => ?_,fun h => absurd h (by show ¬1 ≤ 0; omega)⟩
      cases h with
      | self => exact absurd rfl ne
      | down f _ => rw [e] at f; cases f
    | some u =>
      rw [mark_some]
      refine ⟨fun h => ?_,fun h => .down e h⟩
      cases h with
      | self => exact absurd rfl ne
      | down f a => rw [e] at f; cases f; exact a
  have := mark_le (T := T) (some v) w
  have := mark_le (T := T) (T.par v) w
  omega

theorem slide_mark {x y : Option (Fin n)} {i : Fin n} (h : Slide i (mark T x) (mark T y))
    (up : mark T y i = mark T x i + 1) : y = some i ∧ T.par i = x := by
  have hy : y = some i := by
    cases y with
    | none => exact absurd up (by show 0 ≠ _; omega)
    | some w =>
      have a := mark_some.mp (show 1 ≤ mark T (some w) i by omega)
      by_cases e : w = i
      · rw [e]
      · exfalso
        have r := h.rest w e
        have s : 1 ≤ mark T (some w) w := mark_some.mpr .self
        rw [r] at s
        cases x with
        | none => exact absurd s (by show ¬1 ≤ 0; omega)
        | some t =>
          have := mark_some.mpr (a.trans (mark_some.mp s))
          have := mark_le (T := T) (some w) i
          omega
  subst hy
  refine ⟨rfl,mark_inj (T := T) (funext fun w => ?_)⟩
  have k := mark_slide (T := T) i
  by_cases e : w = i
  · subst e
    have := mark_le (T := T) (some w) w
    have := k.one
    have := mark_le (T := T) (T.par w) w
    omega
  · rw [← k.rest w e,h.rest w e]

/-- **The bars of a tree.** Legal poses are the vertices, once each, and steps are the edges. -/
theorem tree_bars (T : Tree n) : (∀ p, T.bars.Legal p ↔ ∃ x, mark T x = p) ∧
    (∀ x y, mark T x = mark T y → x = y) ∧
    ∀ x y, T.adj x y ↔ ∃ i, Slide i (mark T x) (mark T y) := by
  refine ⟨fun p => ⟨legal_mark,fun ⟨x,e⟩ => e ▸ mark_legal x⟩,fun x y => mark_inj,fun x y => ?_⟩
  constructor
  · intro h
    rcases h with ⟨v,e,f⟩ | ⟨v,e,f⟩
    · subst e f; exact ⟨v,mark_slide v⟩
    · subst e f; exact ⟨v,(mark_slide v).back⟩
  · intro ⟨i,h⟩
    rcases h.one with up | up
    · obtain ⟨a,b⟩ := slide_mark h up
      exact .inl ⟨i,a,b⟩
    · obtain ⟨a,b⟩ := slide_mark h.back up
      exact .inr ⟨i,a,b⟩

/-! ### Addresses -/

/-- An upper bound for all depths. -/
def Tree.tall (T : Tree n) : Nat := total T.dep (fins n)

/-- The address of a vertex starts with the address of its parent. -/
def address (T : Tree n) : Nat → Fin n → Nat
  | 0, v => v.val * n ^ (T.tall - T.dep v)
  | k+1, v => v.val * n ^ (T.tall - T.dep v) + match T.par v with
    | none => 0
    | some u => address T k u

/-- The branch above `v` has the addresses from `from' v` to `upto v`. -/
def from' (T : Tree n) (v : Fin n) : Nat := address T (T.dep v) v

def upto (T : Tree n) (v : Fin n) : Nat := from' T v + n ^ (T.tall - T.dep v) - 1

theorem from_root {v : Fin n} (e : T.par v = none) :
    from' T v = v.val * n ^ (T.tall - T.dep v) := by
  unfold from'
  have : ∀ k, k = 0 → address T k v = v.val * n ^ (T.tall - T.dep v) := by
    intro k h; subst h; rfl
  exact this _ (T.first v e)

theorem from_next {v u : Fin n} (e : T.par v = some u) :
    from' T v = v.val * n ^ (T.tall - T.dep v) + from' T u := by
  have : ∀ k m, k = m + 1 → address T k v =
      v.val * n ^ (T.tall - T.dep v) + match T.par v with
        | none => 0
        | some u => address T m u := by
    intro k m h; subst h; rfl
  have := this _ _ (T.next v u e)
  rw [e] at this
  exact this

theorem size_pos (v : Fin n) (k : Nat) : 1 ≤ n ^ k := Nat.pos_pow_of_pos _ (by
  have := v.isLt; omega)

/-- The addresses of a branch lie inside those of the branch below it. -/
theorem inside_step {v u : Fin n} (e : T.par v = some u) :
    from' T u ≤ from' T v ∧ upto T v ≤ upto T u := by
  have a := from_next e
  have d := T.next _ _ e
  have cap : T.dep v ≤ T.tall := total_one (fins_all v)
  have pow : n ^ (T.tall - T.dep u) = n ^ (T.tall - T.dep v) * n := by
    rw [show T.tall - T.dep u = (T.tall - T.dep v) + 1 by omega,Nat.pow_succ]
  have mul : (v.val + 1) * n ^ (T.tall - T.dep v) ≤ n ^ (T.tall - T.dep v) * n := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ v.isLt
  rw [Nat.add_mul] at mul
  have := size_pos v (T.tall - T.dep v)
  unfold upto
  omega

theorem inside_above {v w : Fin n} (h : Above T v w) :
    from' T v ≤ from' T w ∧ upto T w ≤ upto T v := by
  induction h with
  | self => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | down e _ ih => have := inside_step e; omega

theorem apart_siblings {v w : Fin n} (lt : v.val < w.val) (e : T.par v = T.par w) :
    upto T v < from' T w := by
  have d : T.dep v = T.dep w := by
    cases f : T.par v with
    | none => rw [T.first v f,T.first w (e ▸ f)]
    | some t => rw [T.next v t f,T.next w t (e ▸ f)]
  have mul : (v.val + 1) * n ^ (T.tall - T.dep v) ≤ w.val * n ^ (T.tall - T.dep v) :=
    Nat.mul_le_mul_right _ lt
  rw [Nat.add_mul] at mul
  have := size_pos v (T.tall - T.dep v)
  cases f : T.par v with
  | none =>
    have a := from_root f
    have b := from_root (T := T) (v := w) (e ▸ f)
    rw [← d] at b
    unfold upto; omega
  | some u =>
    have a := from_next f
    have b := from_next (T := T) (v := w) (e ▸ f)
    rw [← d] at b
    unfold upto; omega

/-- The highest address that is used. -/
def crown (T : Tree n) : Nat := total (fun v => from' T v + upto T v) (fins n)

/-- While edge `v` is on, each relay stays at an address of the branch above `v`. -/
def lower (T : Tree n) (_ : Bool) (v : Fin n) (g : Side) : Nat := if g.up then from' T v else 0
def higher (T : Tree n) (_ : Bool) (v : Fin n) (g : Side) : Nat := if g.up then upto T v else crown T

/-- The edges alternate between two directions on every way from the root. -/
def parity (T : Tree n) (v : Fin n) : Bool := decide (T.dep v % 2 = 0)

theorem tree_plan (T : Tree n) : Plan T.list (fun _ => 1) (parity T) (fun s : Bool => s)
    (fun _ => crown T) (lower T) (higher T) where
  fits s v g := by
    have : from' T v + upto T v ≤ crown T := total_one (f := fun v => from' T v + upto T v) (fins_all v)
    unfold lower; split <;> omega
  meets := by
    intro s v g w h _ _ nv nw ⟨x,y,lx,ly,st,hg,hh⟩
    have kind : ∀ {v g}, Names T.list v g → g = on ∨ g = off := by
      intro v g ⟨c,m,e⟩
      rcases Tree.mem.mp m with ⟨a,b,_,_,f⟩ | ⟨a,b,_,f⟩ <;> subst f <;>
        rcases e with ⟨_,e⟩ | ⟨_,e⟩ <;> subst e <;> first | exact .inl rfl | exact .inr rfl
    have cv : from' T v + upto T v ≤ crown T :=
      total_one (f := fun v => from' T v + upto T v) (fins_all v)
    rcases kind nv with a | a <;> subst a
    · rcases kind nw with b | b <;> subst b
      · -- both edges are on at the two ends of one step, so one is above the other
        show from' T v ≤ upto T w
        have hg : 1 ≤ x v := hg
        have hh : 1 ≤ y w := hh
        obtain ⟨a,ea⟩ := legal_mark lx
        obtain ⟨b,eb⟩ := legal_mark ly
        subst ea eb
        have line : Above T v w ∨ Above T w v := by
          have both_on : ∀ {z}, 1 ≤ mark T z v → 1 ≤ mark T z w → Above T v w ∨ Above T w v := by
            intro z p q
            cases z with
            | none => exact absurd p (by show ¬1 ≤ 0; omega)
            | some t => exact above_line (mark_some.mp p) (mark_some.mp q)
          rcases st with e | ⟨i,sl⟩
          · exact both_on hg (e ▸ hh)
          · by_cases e : v = i
            · by_cases f : w = i
              · rw [e,f]; exact .inl .self
              · exact both_on hg (by rw [← sl.rest w f]; exact hh)
            · exact both_on (by rw [sl.rest v e]; exact hg) hh
        have pv := size_pos v (T.tall - T.dep v)
        have pw := size_pos w (T.tall - T.dep w)
        rcases line with h | h
        · have := inside_above h
          unfold upto at *; omega
        · have := inside_above h
          unfold upto at *; omega
      · show from' T v ≤ crown T; omega
    · show 0 ≤ _; omega
  settles := by
    intro c m _ same
    have flip : ∀ b : Bool, (!b) ≠ b := by decide
    refine ⟨!(parity T c.i),flip _,?_⟩
    rcases Tree.mem.mp m with ⟨v,w,ne,e,f⟩ | ⟨v,w,e,f⟩ <;> subst f
    · show upto T v < from' T w ∨ upto T w < from' T v
      rcases Nat.lt_or_gt_of_ne (fun k => ne (Fin.ext k)) with h | h
      · exact .inl (apart_siblings h e)
      · exact .inr (apart_siblings h e.symm)
    · exfalso
      have same : decide (T.dep v % 2 = 0) = decide (T.dep w % 2 = 0) := same
      have d := T.next _ _ e
      have := decide_eq_decide.mp same
      omega

/-- **Two relays carry every finite tree.** One bar with two places for each edge, laid in two
directions, and two relay bars with corner contacts only, none between parallel bars. -/
theorem tree_two (T : Tree n) : ∃ (dir : Fin n → Bool) (across : Bool → Bool)
    (M : Machine (Fin n ⊕ Bool)), OnlyCorners M ∧ Crossing M (both dir across) ∧ Carries M T.bars := by
  obtain ⟨all,nd,sub⟩ := no_repeats ((fins n).map Sum.inl ++ [Sum.inr true,Sum.inr false])
  refine ⟨_,_,_,relays_corners,relays_crossing,(tree_plan T).carries nd fun k => sub k ?_⟩
  rw [List.mem_append]
  cases k with
  | inl v => exact .inl (List.mem_map.mpr ⟨v,fins_all v,rfl⟩)
  | inr b => exact .inr (by cases b <;> simp)

end

end MedianBars

#print axioms MedianBars.builder
#print axioms MedianBars.poses_median
#print axioms MedianBars.must_touch
#print axioms MedianBars.carried_iff
#print axioms MedianBars.relay_iff
#print axioms MedianBars.relays_at_least
#print axioms MedianBars.relay_moves
#print axioms MedianBars.visible_moves
#print axioms MedianBars.triples_count
#print axioms MedianBars.tree_bars
#print axioms MedianBars.tree_two
#print axioms MedianBars.star_crosses
