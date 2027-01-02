-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import OneBody

/-!
# Loose crossed bars in space

Upper bars slide along the first axis and carry mazes, lower bars slide along the second axis and
carry one round pin for every maze. All bars are stiff and have some play. This file checks the
inequalities that bound how far play, turning and tilting carry a pin, and the conclusion that
no motion passes a closed place.

The proofs work in every ordered commutative ring, so in the real numbers. They use the checked
polynomial tactics of OneBody. No small angles are assumed. A turn is given by the entries of its
rotation matrix, and only the length one of a row and the formula for its determinant are used.

* `flat_box`, `flat_box_again`: how far a flat box tilts between two parallel planes.
* `pin_along`, `pin_across`: how far a pin is from the place its two bars stand for.
* `leaves_wall`: a turned bar is away from its wall in the middle of its guide.
* `turning_idle`: then turning brings a pin no closer to passing than shifting does.
* `open_near`: every stop near both bars belongs to an open place.
* `no_passing`: a motion in small steps, of all bars at once, joins only what legal pushes join.

How the real bars give these hypotheses, and why a continuous motion splits into small steps, is in
research/universal/crossbar_tilt.md.
-/

namespace BarTilt
open OneBody
variable {R : Type} [OneBody.Num R]

/-- The size of x is at most r. -/
def Within (x r : R) : Prop := -r ≤ x ∧ x ≤ r

theorem Within.mul {x y r s : R} (hx : Within x r) (hy : Within y s) : Within (x*y) (r*s) := by
  have a := mul_nonneg (sub_nonneg hx.1) (sub_nonneg hy.1)
  have b := mul_nonneg (sub_nonneg hx.2) (sub_nonneg hy.2)
  have c := mul_nonneg (sub_nonneg hx.1) (sub_nonneg hy.2)
  have d := mul_nonneg (sub_nonneg hx.2) (sub_nonneg hy.1)
  exact ⟨by lin only [a, b], by lin only [c, d]⟩

/-! ## Tilt -/

/-- A box of length L, width B and thickness t lies between two parallel planes at distance t + room.
u, v, w are the sizes of the cosines between its three edges and the normal of the planes. The
left side of `fit` is the extent of the box along that normal. -/
theorem flat_box {u v w L B t room : R} (unit : u*u + v*v + w*w = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (fit : L*u + B*v + t*w ≤ t + room) : (L-t)*u + (B-t)*v ≤ room := by
  have u1 : u ≤ 1 := by lin only [unit, sq_nonneg (1-u), sq_nonneg v, sq_nonneg w]
  have v1 : v ≤ 1 := by lin only [unit, sq_nonneg (1-v), sq_nonneg u, sq_nonneg w]
  have w1 : w ≤ 1 := by lin only [unit, sq_nonneg (1-w), sq_nonneg u, sq_nonneg v]
  have low : 0 ≤ w - (1-u-v) := by
    lin only [unit, mul_nonneg hu (sub_nonneg u1), mul_nonneg hv (sub_nonneg v1),
      mul_nonneg hw (sub_nonneg w1)]
  lin only [fit, mul_nonneg ht low]

/-- The same once more, with the first bounds a and b put in. -/
theorem flat_box_again {u v w L B t room a b : R} (unit : u*u + v*v + w*w = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (ua : u ≤ a) (vb : v ≤ b)
    (fit : L*u + B*v + t*w ≤ t + room) : (L-t*a)*u + (B-t*b)*v ≤ room := by
  have w1 : w ≤ 1 := by lin only [unit, sq_nonneg (1-w), sq_nonneg u, sq_nonneg v]
  have low : 0 ≤ w - (1-a*u-b*v) := by
    lin only [unit, mul_nonneg hu (sub_nonneg ua), mul_nonneg hv (sub_nonneg vb),
      mul_nonneg hw (sub_nonneg w1)]
  lin only [fit, mul_nonneg ht low]

/-! ## Where a pin meets the maze

(xi, eta) are the coordinates of the pin in the maze, along and across the upper bar. (u1, v1) are
the first entries of the two axes of that bar. O is the first coordinate of its middle. Divided by u1
the first result says that xi - X differs from -O/u1, a number of the upper bar alone,
by at most (C(1-u1) + p + E n)/u1. -/
theorem pin_along {xi eta u1 v1 O Q X d C p E n : R}
    (meets : Q - O = xi*u1 + eta*v1) (at_bar : Q = X + d)
    (hd : Within d p) (hX : Within X C) (u : u1 ≤ 1) (he : Within eta E) (hv : Within v1 n) :
    Within (u1*(xi-X) + O) (C*(1-u1) + p + E*n) := by
  have a := he.mul hv
  have b1 := mul_nonneg (sub_nonneg u) (sub_nonneg hX.1)
  have b2 := mul_nonneg (sub_nonneg u) (sub_nonneg hX.2)
  have e : u1*(xi-X) + O = X*(1-u1) + d - eta*v1 := by
    have h : O = Q - (xi*u1 + eta*v1) := by rw [← meets]; ring
    rw [h, at_bar]; ring
  rw [e]
  exact ⟨by lin only [hd.1, a.2, b1], by lin only [hd.2, a.1, b2]⟩

/-- Across the bar. The middle line of the upper bar passes the pin at distance o from its nominal
line Y. The pin stands at K + Y c + h m, where K belongs to the lower bar. Then eta differs from
K + h0 m, a number of the lower bar alone. -/
theorem pin_across {xi eta u1 u2 v1 v2 w3 O1 O2 Q1 Q2 l Y o K c h h0 m C w H nu E mu : R}
    (meets1 : Q1 - O1 = xi*u1 + eta*v1) (meets2 : Q2 - O2 = xi*u2 + eta*v2)
    (det : u1*v2 - u2*v1 = w3)
    (line1 : O1 + l*u1 = Q1) (line2 : O2 + l*u2 = Y + o) (pin : Q2 = K + Y*c + h*m)
    (u : 0 ≤ u1) (c1 : c ≤ 1) (hY : Within Y C) (ho : Within o w) (hh : Within (h-h0) H)
    (hm : Within m nu) (he : Within eta E) (hmu : Within (u1-w3) mu) :
    Within (u1*(eta - (K+h0*m))) (E*mu + u1*(C*(1-c) + H*nu + w)) := by
  have t1 := he.mul hmu
  have t2 := hh.mul hm
  have s : Within ((h-h0)*m - Y*(1-c) - o) (C*(1-c) + H*nu + w) := by
    have b1 := mul_nonneg (sub_nonneg c1) (sub_nonneg hY.1)
    have b2 := mul_nonneg (sub_nonneg c1) (sub_nonneg hY.2)
    exact ⟨by lin only [t2.1, ho.2, b2], by lin only [t2.2, ho.1, b1]⟩
  have key : u1*(Q2-(Y+o)) = eta*w3 := by
    have e1 : l*u1 = xi*u1 + eta*v1 := by rw [← meets1, ← line1]; ring
    have e2 : Q2-(Y+o) = xi*u2 + eta*v2 - l*u2 := by rw [← meets2, ← line2]; ring
    have e3 : u1*(Q2-(Y+o)) = u1*(xi*u2+eta*v2) - (l*u1)*u2 := by rw [e2]; ring
    rw [e3, e1, ← det]; ring
  have e : u1*(eta-(K+h0*m)) = eta*(u1-w3) + u1*((h-h0)*m - Y*(1-c) - o) := by
    have g : eta*w3 = u1*(K + Y*c + h*m - (Y+o)) := by rw [← key, pin]
    have f : eta*(u1-w3) = eta*u1 - eta*w3 := by ring
    rw [f, g]; ring
  rw [e]
  have a1 := mul_nonneg u (sub_nonneg s.1)
  have a2 := mul_nonneg u (sub_nonneg s.2)
  exact ⟨by lin only [t1.1, a1], by lin only [t1.2, a2]⟩

/-! ## Turns -/

/-- A line stays within p of the middle of its channel at both ends of the guide. At depth d inside the
guide it is at least T d closer to the middle than p, where T is its slope. -/
theorem leaves_wall {a T g1 g2 x d p : R} (hT : 0 ≤ T)
    (e1 : Within (a+T*g1) p) (e2 : Within (a+T*g2) p) (d1 : d ≤ x-g1) (d2 : d ≤ g2-x) :
    Within (a+T*x) (p-T*d) :=
  ⟨by lin only [e1.1, mul_nonneg hT (sub_nonneg d1)],
   by lin only [e2.2, mul_nonneg hT (sub_nonneg d2)]⟩

/-- A pin passes the corner of a closed place at squared distance (A+x)^2 + (A+y)^2, where
A belongs to shifting alone. Turning the upper bar by T changes x by at most g T and y by -l T. Turning the lower
bar by S changes x by -m S and y by at most n S. If the two conditions hold, no turn up to the
largest ones T1, S1 brings the pin further than shifting alone. -/
theorem turning_idle {A g l m n T S T1 S1 : R}
    (hg : 0 ≤ g) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (t0 : 0 ≤ T) (t1 : T ≤ T1) (s0 : 0 ≤ S) (s1 : S ≤ S1)
    (upper : (g*g+l*l)*T1 ≤ 2*A*(l-g)) (lower : (m*m+n*n)*S1 ≤ 2*A*(m-n)) :
    (A+(g*T-m*S))*(A+(g*T-m*S)) + (A+(n*S-l*T))*(A+(n*S-l*T)) ≤ 2*(A*A) := by
  have sq1 : 0 ≤ g*g+l*l := by lin only [sq_nonneg g, sq_nonneg l]
  have sq2 : 0 ≤ m*m+n*n := by lin only [sq_nonneg m, sq_nonneg n]
  have a := mul_nonneg t0 (mul_nonneg sq1 (sub_nonneg t1))
  have b := mul_nonneg s0 (mul_nonneg sq2 (sub_nonneg s1))
  have c := mul_nonneg t0 (sub_nonneg upper)
  have d := mul_nonneg s0 (sub_nonneg lower)
  have e := mul_nonneg (mul_nonneg t0 s0) (mul_nonneg hg hm)
  have f := mul_nonneg (mul_nonneg t0 s0) (mul_nonneg hl hn)
  lin only [a, b, c, d, e, f]

/-! ## No passing -/

/-- The middle of a pin at (x,y), seen from a closed place, is at least q from every point of the square of
half side k around it. -/
def Clear (k q x y : R) : Prop :=
  ∀ a b : R, Within a k → Within b k → q*q ≤ (x-a)*(x-a) + (y-b)*(y-b)

/-- The nearest point of an interval is at distance at most r - k. -/
theorem clamp {x k r : R} (hk : 0 ≤ k) (kr : k ≤ r) (hx : Within x r) :
    ∃ a, Within a k ∧ (x-a)*(x-a) ≤ (r-k)*(r-k) := by
  rcases lt_or_ge k x with h | h
  · refine ⟨k, ⟨by lin only [hk], le_refl k⟩, ?_⟩
    have a := mul_nonneg (sub_nonneg hx.2) (sub_nonneg (le_of_lt h))
    have b := mul_nonneg (sub_nonneg hx.2) (sub_nonneg kr)
    lin only [a, b]
  · rcases lt_or_ge x (-k) with g | g
    · refine ⟨-k, ⟨le_refl _, by lin only [hk]⟩, ?_⟩
      have n : 0 ≤ r + x := by lin only [hx.1]
      have a := mul_nonneg n (sub_nonneg (le_of_lt g))
      have b := mul_nonneg n (sub_nonneg kr)
      lin only [a, b]
    · refine ⟨x, ⟨g, h⟩, ?_⟩
      have z : (x-x)*(x-x) = 0 := by ring
      rw [z]
      exact mul_nonneg (sub_nonneg kr) (sub_nonneg kr)

/-- A stop that lies within h of both bars belongs to an open place, if h and the drift are small. -/
theorem not_closed {k q h Dx Dy x y px py : R} (hk : 0 ≤ k)
    (kx : k ≤ h+Dx) (ky : k ≤ h+Dy)
    (small : (h+Dx-k)*(h+Dx-k) + (h+Dy-k)*(h+Dy-k) < q*q)
    (hx : Within x h) (hy : Within y h) (dx : Within (px-x) Dx) (dy : Within (py-y) Dy) :
    ¬ Clear k q px py := by
  intro clear
  have bx : Within px (h+Dx) := ⟨by lin only [hx.1, dx.1], by lin only [hx.2, dx.2]⟩
  have by' : Within py (h+Dy) := ⟨by lin only [hy.1, dy.1], by lin only [hy.2, dy.2]⟩
  obtain ⟨a, ha, sa⟩ := clamp hk kx bx
  obtain ⟨b, hb, sb⟩ := clamp hk ky by'
  have c := clear a b ha hb
  lin only [c, sa, sb, small]

/-- The crossings of N bars. `closed a b r c`: bar a carries the maze and bar b the pin, and the place for
stop r of bar a and stop c of bar b is closed. Places beyond the last stop count as closed. -/
structure Puzzle (N : Nat) where
  closed : Fin N → Fin N → Nat → Nat → Prop

variable {N : Nat}

def Puzzle.Legal (Z : Puzzle N) (s : Fin N → Nat) : Prop := ∀ a b, ¬ Z.closed a b (s a) (s b)

/-- One bar moves by one stop, from a legal position to a legal position. -/
def Puzzle.Push (Z : Puzzle N) (s t : Fin N → Nat) : Prop :=
  Z.Legal s ∧ Z.Legal t ∧ ∃ a, (t a = s a + 1 ∨ s a = t a + 1) ∧ ∀ b, b ≠ a → t b = s b

inductive Puzzle.Reach (Z : Puzzle N) (s : Fin N → Nat) : (Fin N → Nat) → Prop
  | start : Z.Reach s s
  | push {t r} : Z.Reach s t → Z.Push t r → Z.Reach s r

theorem Puzzle.Reach.trans {Z : Puzzle N} {s t r : Fin N → Nat} (h : Z.Reach s t) (g : Z.Reach t r) :
    Z.Reach s r := by
  induction g with
  | start => exact h
  | push _ p ih => exact ih.push p

def mix (s t : Fin N → Nat) (k : Nat) : Fin N → Nat := fun a => if a.val < k then t a else s a

/-- If every mixture of two positions is legal and no bar differs by more than one stop, pushes join them. -/
theorem box_walk (Z : Puzzle N) (s t : Fin N → Nat)
    (near : ∀ a, t a = s a ∨ t a = s a + 1 ∨ s a = t a + 1)
    (ok : ∀ r : Fin N → Nat, (∀ a, r a = s a ∨ r a = t a) → Z.Legal r) : Z.Reach s t := by
  have legal : ∀ k, Z.Legal (mix s t k) := fun k => ok _ fun a => by
    unfold mix; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have walk : ∀ k, k ≤ N → Z.Reach s (mix s t k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : mix s t 0 = s := funext fun a => by simp [mix]
      rw [e]; exact .start
    | succ k ih =>
      intro le
      have before := ih (Nat.le_of_succ_le le)
      let c : Fin N := ⟨k, le⟩
      have others : ∀ b, b ≠ c → mix s t (k+1) b = mix s t k b := by
        intro b hb
        have ne : b.val ≠ k := fun h => hb (Fin.ext h)
        unfold mix
        by_cases h : b.val < k
        · simp [h, Nat.lt_succ_of_lt h]
        · have g : ¬ b.val < k+1 := by omega
          simp [h, g]
      have old : mix s t k c = s c := by simp [mix, c]
      have new : mix s t (k+1) c = t c := by simp [mix, c]
      rcases near c with h | h
      · have e : mix s t (k+1) = mix s t k := funext fun b => by
          by_cases hb : b = c
          · rw [hb, new, old, h]
          · exact others b hb
        rw [e]; exact before
      · exact before.push ⟨legal k, legal (k+1), c, by rw [old, new]; exact h, others⟩
  have e : mix s t N = t := funext fun a => by simp [mix, a.isLt]
  have w := walk N (Nat.le_refl N)
  rwa [e] at w

/-- The numbers of a loose puzzle. Stops are 2 half apart, no bar moves by more than `step` between two moments. -/
structure Sizes (half k q Dx Dy step : R) : Prop where
  half_pos : 0 < half
  core : 0 ≤ k
  step_nonneg : 0 ≤ step
  short : step < 2*half
  kx : k ≤ half+step+Dx
  ky : k ≤ half+step+Dy
  small : (half+step+Dx-k)*(half+step+Dx-k) + (half+step+Dy-k)*(half+step+Dy-k) < q*q

/-- All bars at one moment. Bar a stands at `x a`, and the pin of bar b is at (px a b, py a b) in the maze of bar a.
No pin is further than Dx and Dy from where the two bars stand, and no pin cuts into a wall. -/
structure Fits (Z : Puzzle N) (half k q Dx Dy : R) (top : Fin N → Nat) (x : Fin N → R) : Prop where
  low : ∀ a, -half ≤ x a
  high : ∀ a, x a ≤ nat (top a)*(2*half)+half
  pins : ∃ px py : Fin N → Fin N → R, ∀ a b r c, Z.closed a b r c →
    Within (px a b - x a) Dx ∧ Within (py a b - x b) Dy ∧
    Clear k q (px a b - nat r*(2*half)) (py a b - nat c*(2*half))

/-- s gives a nearest stop of every bar. -/
def Nearest (half : R) (x : Fin N → R) (s : Fin N → Nat) : Prop :=
  ∀ a, Within (x a - nat (s a)*(2*half)) half

variable {half k q Dx Dy step : R} {Z : Puzzle N} {top : Fin N → Nat}

theorem nearest {x : Fin N → R} (h : 0 < half) (f : Fits Z half k q Dx Dy top x) :
    ∃ s, Nearest half x s := by
  have one : ∀ a, ∃ c, Within (x a - nat c*(2*half)) half := by
    intro a
    rcases column (x a + half) (2*half) (top a + 1) (by lin only [f.low a])
      (by rw [nat_succ]; lin only [f.high a]) with ⟨c, _, e⟩ | ⟨c, _, e1, e2⟩
    · cases c with
      | zero =>
        refine ⟨0, ?_, ?_⟩ <;>
        · have z : (nat 0 : R) = 0 := rfl
          rw [z] at e ⊢
          lin only [e, h]
      | succ c =>
        refine ⟨c, ?_, ?_⟩ <;>
        · rw [nat_succ] at e
          lin only [e, h]
    · exact ⟨c, by lin only [e1], by lin only [e2]⟩
  exact ⟨fun a => Classical.choose (one a), fun a => Classical.choose_spec (one a)⟩

/-- Every choice of stops near the bars is legal. -/
theorem open_near (S : Sizes half k q Dx Dy step) {x : Fin N → R} (f : Fits Z half k q Dx Dy top x)
    {s : Fin N → Nat} (near : ∀ a, Within (x a - nat (s a)*(2*half)) (half+step)) : Z.Legal s := by
  intro a b shut
  obtain ⟨px, py, pins⟩ := f.pins
  obtain ⟨dx, dy, clear⟩ := pins a b _ _ shut
  refine not_closed S.core S.kx S.ky S.small (near a) (near b) ?_ ?_ clear
  · exact ⟨by lin only [dx.1], by lin only [dx.2]⟩
  · exact ⟨by lin only [dy.1], by lin only [dy.2]⟩

/-- Two stops of a bar that are near at the same moment are equal or neighbours. -/
theorem neighbours (S : Sizes half k q Dx Dy step) {z : R} {a b : Nat}
    (ha : Within (z - nat a*(2*half)) half) (hb : Within (z - nat b*(2*half)) (half+step)) :
    b = a ∨ b = a+1 ∨ a = b+1 := by
  have h := S.half_pos
  have g := S.short
  rcases Nat.lt_or_ge (a+1) b with l | l
  · exfalso
    have n := nat_le (R := R) l
    rw [nat_succ, nat_succ] at n
    have m := mul_nonneg (sub_nonneg n) (le_of_lt h)
    lin only [ha.2, hb.1, m, g]
  · rcases Nat.lt_or_ge (b+1) a with r | r
    · exfalso
      have n := nat_le (R := R) r
      rw [nat_succ, nat_succ] at n
      have m := mul_nonneg (sub_nonneg n) (le_of_lt h)
      lin only [ha.1, hb.2, m, g]
    · omega

theorem join (S : Sizes half k q Dx Dy step) {x : Fin N → R} (f : Fits Z half k q Dx Dy top x)
    {s t : Fin N → Nat} (hs : Nearest half x s)
    (ht : ∀ a, Within (x a - nat (t a)*(2*half)) (half+step)) : Z.Reach s t := by
  refine box_walk Z s t (fun a => neighbours S (hs a) (ht a)) fun r mixed => open_near S f fun a => ?_
  rcases mixed a with e | e <;> rw [e]
  · exact ⟨by lin only [(hs a).1, S.step_nonneg], by lin only [(hs a).2, S.step_nonneg]⟩
  · exact ht a

/-- All bars may move at once. If no bar moves by more than `step` from one moment to the next and the parts
fit at every moment, then the nearest stops at the start are legal, and legal pushes of
single bars lead from them to the nearest stops at the end. -/
theorem no_passing (S : Sizes half k q Dx Dy step) (x : Nat → Fin N → R) (T : Nat)
    (fits : ∀ n, n ≤ T → Fits Z half k q Dx Dy top (x n))
    (slow : ∀ n, n < T → ∀ a, Within (x (n+1) a - x n a) step)
    {s t : Fin N → Nat} (hs : Nearest half (x 0) s) (ht : Nearest half (x T) t) :
    Z.Legal s ∧ Z.Legal t ∧ Z.Reach s t := by
  have wide : ∀ {n : Nat} {r : Fin N → Nat}, Nearest half (x n) r →
      ∀ a, Within (x n a - nat (r a)*(2*half)) (half+step) := fun h a =>
    ⟨by lin only [(h a).1, S.step_nonneg], by lin only [(h a).2, S.step_nonneg]⟩
  refine ⟨open_near S (fits 0 (Nat.zero_le T)) (wide hs), open_near S (fits T (Nat.le_refl T)) (wide ht), ?_⟩
  have all : ∀ n, n ≤ T → ∀ r, Nearest half (x n) r → Z.Reach s r := by
    intro n
    induction n with
    | zero => exact fun h r hr => join S (fits 0 h) hs (wide hr)
    | succ n ih =>
      intro h r hr
      have f := fits n (Nat.le_of_succ_le h)
      obtain ⟨m, hm⟩ := nearest S.half_pos f
      refine (ih (Nat.le_of_succ_le h) m hm).trans (join S f hm fun a => ?_)
      have g := slow n h a
      exact ⟨by lin only [(hr a).1, g.2], by lin only [(hr a).2, g.1]⟩
  exact all T (Nat.le_refl T) t ht

end BarTilt

#print axioms BarTilt.flat_box
#print axioms BarTilt.flat_box_again
#print axioms BarTilt.pin_along
#print axioms BarTilt.pin_across
#print axioms BarTilt.leaves_wall
#print axioms BarTilt.turning_idle
#print axioms BarTilt.open_near
#print axioms BarTilt.no_passing
