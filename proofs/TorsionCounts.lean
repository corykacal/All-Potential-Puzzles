prelude
import Init

/-!
Counting certificates for the reduced triangle core in research/spaces/third_row.md.

These statements start after the independent-column reduction, degree-one
pivots and restriction to a connected component. They do not implement a
Smith form, homology, or the construction of a simplicial complex. The
hypotheses below separate graph incidence and group-theoretic inputs from
the numerical exclusions. The order-four obstruction uses a two-color
count of monochromatic side incidences in the N component.
-/

namespace TorsionCounts

structure Counts where
  v : Nat
  e : Nat
  f : Nat

/-- A nonempty triangle subcomplex with a simple graph. -/
def Simple (x : Counts) := 3 ≤ x.v ∧ 2*x.e ≤ x.v*(x.v-1)

/-- Connected rationally independent columns, minimum edge degree two.
    s counts incidences above the mandatory two per edge. -/
structure Core (x : Counts) (s : Nat) : Prop where
  simple : Simple x
  rank : x.f + x.v ≤ x.e + 1
  incidence : 3*x.f = 2*x.e+s

variable {x y z : Counts} {s l : Nat}

theorem excess (c : Core x s) :
    3*x.v + s ≤ x.e+3 ∧ 2*x.v + s ≤ x.f+2 ∧
      6*x.v + 2*s ≤ x.v*(x.v-1)+6 := by
  obtain ⟨⟨_,pairs⟩,rank,inc⟩ := c
  omega

private theorem small_graph (simple : Simple x) (small : x.v ≤ 7) :
    (x.v = 3 ∧ x.e ≤ 3) ∨ (x.v = 4 ∧ x.e ≤ 6) ∨ (x.v = 5 ∧ x.e ≤ 10) ∨
      (x.v = 6 ∧ x.e ≤ 15) ∨ (x.v = 7 ∧ x.e ≤ 21) := by
  obtain ⟨lo,pairs⟩ := simple
  have casesV : x.v = 3 ∨ x.v = 4 ∨ x.v = 5 ∨ x.v = 6 ∨ x.v = 7 := by omega
  rcases casesV with h|h|h|h|h <;> rw [h] at pairs <;> omega

theorem order_two (c : Core x s) : 6 ≤ x.v ∧ 15 ≤ x.e ∧ 10 ≤ x.f := by
  have := excess c
  by_cases small : x.v ≤ 7
  · have := small_graph c.simple small
    omega
  · omega

theorem six_complete (c : Core x s) (small : x.v ≤ 6) :
    x.v = 6 ∧ x.e = 15 ∧ x.f = 10 ∧ s = 0 := by
  have := order_two c
  have := small_graph c.simple (by omega)
  have := c.incidence
  have := c.rank
  omega

theorem ten_faces (c : Core x s) (small : x.f ≤ 10) :
    x.v = 6 ∧ x.e = 15 ∧ x.f = 10 ∧ s = 0 := by
  have := excess c
  exact six_complete c (by omega)

theorem seven (c : Core x s) (small : x.v ≤ 7) :
    x.f ≤ 15 ∧ x.e ≤ 21 ∧ s ≤ 3 ∧
    (3 ≤ s → x.v = 7 ∧ x.e = 21 ∧ x.f = 15 ∧ s = 3) := by
  have := excess c
  have := small_graph c.simple small
  have := c.incidence
  omega

/-- With no odd-degree edges at most two edges are exceptional when
    s ≤ 4. Otherwise the odd edges contain a cycle (at least three).
    Every increment above the parity minimum costs two incidences. -/
theorem exceptional {odd extra heavy : Nat} (small : s ≤ 4)
    (parity : s = odd + 2*extra) (cycle : odd = 0 ∨ 3 ≤ odd)
    (heavy_bound : heavy ≤ odd + extra) :
    (odd = 0 ∧ heavy ≤ 2) ∨ ((odd = 3 ∨ odd = 4) ∧ extra = 0 ∧ s = odd) := by
  omega

/-- On seven vertices the three circuit edges each use three third
    vertices. If the circuit triangle is absent, one outside vertex
    must be hit by all three edges. -/
theorem common_apex (a b c d : Nat) (hits : a+b+c+d = 3*3)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3) :
    a = 3 ∨ b = 3 ∨ c = 3 ∨ d = 3 := by omega

/-- K stands for the reduced group being killed by two. The structural
    inputs supply parity, the forest elimination, and the consequences
    of the face or disk pivot. They do not require the numerical
    exclusions or the existence of a common apex. -/
structure Pivots (x : Counts) (s : Nat) (K : Prop) : Prop where
  parity : ∃ odd extra heavy : Nat, s = odd + 2*extra ∧
    (odd = 0 ∨ 3 ≤ odd) ∧ heavy ≤ odd + extra ∧ (odd = 0 → heavy ≤ 2 → K)
  fan : x.v = 7 → x.e = 21 → x.f = 15 → s = 3 → K ∨
    ∃ a b c d : Nat, a+b+c+d = 9 ∧ a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 ∧ d ≤ 3 ∧
      ((a = 3 ∨ b = 3 ∨ c = 3 ∨ d = 3) → K)

variable {K : Prop}

theorem order_three (c : Core x s) (p : Pivots x s K) (higher : ¬ K) :
    8 ≤ x.v ∧ 24 ≤ x.e ∧ 17 ≤ x.f ∧ 3 ≤ s := by
  have large : 3 ≤ s := by
    by_cases small : s ≤ 4
    · obtain ⟨_,_,_,parity,cycle,bound,forest⟩ := p.parity
      rcases exceptional small parity cycle bound with ⟨a,b⟩|h
      · exact False.elim (higher (forest a b))
      · omega
    · omega
  have := excess c
  by_cases small : x.v ≤ 7
  · obtain ⟨v,e,f,t⟩ := (seven c small).2.2.2 large
    obtain ⟨a,b,d,g,h,ha,hb,hd,hg,pivot⟩ := (p.fan v e f t).resolve_left higher
    exact False.elim (higher (pivot (common_apex a b d g h ha hb hd hg)))
  · omega

/-- The coefficient is positive and even after orienting the edge and
    excluding odd coefficients by the group argument. -/
theorem signed_split {pos neg other : Nat} (degree : pos+neg+other = 3)
    (positive : neg < pos) (even : ∃ k, pos = neg + 2*k) :
    pos = 2 ∧ neg = 0 ∧ other = 1 := by
  obtain ⟨_,h⟩ := even
  omega

/-- The strict rank improvement is an input from the independent
    circuit cycle outside the rational span of N. -/
structure Band (n : Counts) (l : Nat) : Prop where
  simple : Simple n
  rank : n.f + n.v ≤ n.e
  incidence : 2*n.e = 3*n.f + l

theorem band_bounds (n : Band y l) (short : l ≤ 4) :
    3*y.v ≤ y.e+l ∧ 2*y.v ≤ y.f+l ∧ 6 ≤ y.v ∧ 8 ≤ y.f := by
  have := n.rank
  have := n.incidence
  by_cases small : y.v ≤ 7
  · have := small_graph n.simple small
    omega
  · omega

theorem tight_split (free : Core y 0) (band : Band z l) (short : l ≤ 4)
    (few : y.f+z.f ≤ 18) :
    l = 4 ∧ y.v = 6 ∧ y.e = 15 ∧ y.f = 10 ∧ z.v = 6 ∧ z.e = 14 ∧ z.f = 8 := by
  have := band_bounds band short
  have := band.incidence
  have := ten_faces free (by omega)
  omega

/-- Color vertices old if they belong to F. The variables count N
    triangles using zero, one, two or three old vertices, respectively.
    Every triangle contributes at least one monochromatic side incidence.
    This argument even permits triangles with three old vertices. -/
theorem color_bound {a b c d fresh : Nat} (faces : z.f = a+b+c+d)
    (shared : c+3*d ≤ l) (simple : 2*fresh ≤ 2*(2-1))
    (degree : 3*a+b ≤ 2*fresh) : z.f ≤ l+2 := by omega

/-- F and N are disjoint sets of faces. When F is complete on six
    vertices, every old-old N edge is shared, incident once in N.
    The two other vertices span at most one edge, used at most twice.
    These incidence facts are structural inputs. -/
structure Split (x y z : Counts) (l : Nat) : Prop where
  free : Core y 0
  band : Band z l
  included : y.f+z.f ≤ x.f
  colors : x.v = 8 → y.v = 6 → y.e = 15 →
    ∃ a b c d fresh : Nat, z.f = a+b+c+d ∧ c+3*d ≤ l ∧
      2*fresh ≤ 2*(2-1) ∧ 3*a+b ≤ 2*fresh

theorem no_small_split (h : Split x y z l) (short : l ≤ 4)
    (eight : x.v = 8) (few : x.f ≤ 18) : False := by
  have := h.included
  obtain ⟨_,v,e,_,_,_,f⟩ := tight_split h.free h.band short (by omega)
  obtain ⟨_,_,_,_,_,faces,shared,simple,degree⟩ := h.colors eight v e
  have := color_bound faces shared simple degree
  omega

/-- For an order-four component the single-circuit argument must
    provide the F,N split in the candidate size range. -/
theorem order_four (c : Core x s) (p : Pivots x s K) (higher : ¬ K)
    (decompose : x.v = 8 → (s = 3 ∨ s = 4) → x.f ≤ 18 →
      ∃ y z, Split x y z s) :
    8 ≤ x.v ∧ 26 ≤ x.e ∧ 19 ≤ x.f := by
  have := order_three c p higher
  have := excess c
  have := c.rank
  by_cases small : x.e ≤ 25 ∨ x.f ≤ 18
  · obtain ⟨_,_,split⟩ := decompose (by omega) (by omega) (by omega)
    exact False.elim (no_small_split split (by omega) (by omega) (by omega))
  · omega

/-- The intersection of two complete subgraphs is complete on the
    common vertices. Given its edge count and inclusion-exclusion,
    compute the maximum number of edges their union can cover. -/
theorem overlap_count {u : Counts} {common : Nat}
    (small : u.v ≤ 7) (vx : x.v = 6) (ex : x.e = 15)
    (vy : y.v = 6) (ey : y.e = 15)
    (contained : common ≤ x.v) (vertices : x.v+y.v ≤ u.v+common)
    (edges : 2*u.e + common*(common-1) ≤ 2*(x.e+y.e)) :
    u.e ≤ 20 := by
  have casesC : common = 5 ∨ common = 6 := by omega
  rcases casesC with h|h <;> rw [h] at edges <;> omega

/-- Three nonempty binary supports A, B, A+B count every face of
    their union twice. On at most seven vertices two K6 graphs share
    at least five vertices and hence at least ten edges. The last
    hypothesis is the edge overlap input for that case. -/
theorem binary_unique {u : Counts} {t p q : Nat}
    (a : Core x s) (b : Core y t) (d : Core z p) (union : Core u q)
    (small : u.v ≤ 7) (twice : x.f+y.f+z.f = 2*u.f)
    (overlap : x.v = 6 → x.e = 15 → y.v = 6 → y.e = 15 →
      ∃ common : Nat, common ≤ x.v ∧ x.v+y.v ≤ u.v+common ∧
        2*u.e + common*(common-1) ≤ 2*(x.e+y.e)) : False := by
  have := seven union small
  have := order_two a
  have := order_two b
  have := order_two d
  obtain ⟨vx,ex,_,_⟩ := ten_faces a (by omega)
  obtain ⟨vy,ey,_,_⟩ := ten_faces b (by omega)
  obtain ⟨_,contained,vertices,edges⟩ := overlap vx ex vy ey
  have := overlap_count small vx ex vy ey contained vertices edges
  have := union.rank
  by_cases six : u.v ≤ 6
  · have := six_complete union six
    omega
  · omega

/-- Matching either of the edge or face lower bounds at order three
    forces all counts, including the excess. -/
theorem tight_three (c : Core x s) (p : Pivots x s K) (higher : ¬ K)
    (tight : x.e ≤ 24 ∨ x.f ≤ 17) :
    x.v = 8 ∧ x.e = 24 ∧ x.f = 17 ∧ s = 3 := by
  have := order_three c p higher
  have := excess c
  have := c.incidence
  have := c.rank
  omega

/-- Candidates for a search at the order-four face limit. The alternatives
    are necessary numerical conditions only. -/
theorem tight_four (c : Core x s) (p : Pivots x s K) (higher : ¬ K)
    (decompose : x.v = 8 → (s = 3 ∨ s = 4) → x.f ≤ 18 →
      ∃ y z, Split x y z s)
    (tight : x.e ≤ 26 ∨ x.f ≤ 19) :
    x.f = 19 ∧ ((x.v = 8 ∧ x.e = 26 ∧ s = 5) ∨
      ((x.v = 8 ∨ x.v = 9) ∧ x.e = 27 ∧ s = 3)) := by
  have := order_four c p higher decompose
  have := order_three c p higher
  have := excess c
  have := c.incidence
  have := c.rank
  omega

end TorsionCounts
