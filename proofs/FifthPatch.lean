prelude
import Init

/-!
The fourfold-edge case at equality in research/spaces/order_five.md.

Assume the two class rank bounds, their incidence counts and a split
along two triangles sharing edge 01. The other common vertices are 2,3.
Vertices within each patch have consecutive local labels starting at
zero, with only 0 through 3 shared. The larger patch uses the incidence
pattern 3 on 01, 2 on each of 03,13 and 1 on each of 02,12.

The count bounds force the smaller graph to be complete. In the larger
patch, faces are actual sets of labels. Walks pass across ordinary pairs
of vertices only. Saturation at a private apex traps every such walk
inside a three-face cone, contradicting the required incidence on 02.

This proof does not extract patches or their rank bounds from homology.
-/

namespace FifthPatch

structure Counts where
  vA : Nat
  vB : Nat
  eA : Nat
  eB : Nat
  fA : Nat
  fB : Nat
  qA : Nat
  qB : Nat

/-- When the union has full cycle rank, the two patch bounds alone
    force the common graph to be connected. Here h,m,r,k count common
    graph vertices, edges, cycle rank and components respectively. -/
theorem overlap {v e f h m r k : Nat} {c : Counts}
    (full : f + v = e + 1)
    (common : h + r = m + k) (nonempty : 1 ≤ k)
    (faces : c.fA + c.fB = f) (edges : c.eA + c.eB = e + m)
    (shared : v + h ≤ c.vA + c.vB)
    (parts : c.qA + c.qB ≤ r)
    (rankA : c.fA + r + c.vA ≤ c.eA + 1 + c.qA)
    (rankB : c.fB + r + c.vB ≤ c.eB + 1 + c.qB) :
    k = 1 ∧ c.vA + c.vB = v + h ∧ c.qA + c.qB = r ∧
    c.fA + r + c.vA = c.eA + 1 + c.qA ∧
    c.fB + r + c.vB = c.eB + 1 + c.qB := by
  omega

/-- Necessary counts for the shared-edge split. The union has 9
    vertices, 30 edges and the common graph has 4 vertices, 5 edges.
    Extra common vertices are allowed in the inequality. -/
structure Bounds (c : Counts) : Prop where
  parts : 1 ≤ c.qA ∧ 1 ≤ c.qB ∧ c.qA + c.qB ≤ 2
  rankA : c.fA + 2 + c.vA ≤ c.eA + 1 + c.qA
  rankB : c.fB + 2 + c.vB ≤ c.eB + 1 + c.qB
  degreeA : 2*c.eA = 3*c.fA + 1
  degreeB : 2*c.eB = 3*c.fB + 3
  unionV : 9 + 4 ≤ c.vA + c.vB
  unionE : c.eA + c.eB = 30 + 5
  shared : 4 ≤ c.vA ∧ 4 ≤ c.vB
  pairsA : 2*c.eA ≤ c.vA*(c.vA-1)
  pairsB : 2*c.eB ≤ c.vB*(c.vB-1)

theorem forced_counts {c : Counts} (h : Bounds c) :
    c.vA = 7 ∧ c.vB = 6 ∧ c.eA = 20 ∧ c.eB = 15 ∧ c.fA = 13 ∧
    c.fB = 9 ∧ c.qA = 1 ∧ c.qB = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b⟩ := h
  have big : 7 ≤ c.vA := by
    by_cases n : 7 ≤ c.vA
    · exact n
    have values : c.vA = 4 ∨ c.vA = 5 ∨ c.vA = 6 := by omega
    rcases values with h | h | h <;> rw [h] at a <;> omega
  have small : 6 ≤ c.vB := by
    by_cases n : 6 ≤ c.vB
    · exact n
    have values : c.vB = 4 ∨ c.vB = 5 := by omega
    rcases values with h | h <;> rw [h] at b <;> omega
  omega

theorem fits {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub x (by simp)
    have h := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by intro eq; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.Mem.tail _ hy)))
    rw [List.length_erase_of_mem mem] at h
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

abbrev Edge := Nat × Nat

def six : List Edge :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

theorem among_six {x y : Nat} (lt : x < y) (bound : y < 6) : (x,y) ∈ six := by
  have all : ∀ i j : Fin 6, i.val < j.val → (i.val,j.val) ∈ six := by decide
  exact all ⟨x,by omega⟩ ⟨y,bound⟩ lt

theorem complete_six {es : List Edge} (nd : es.Nodup) (size : es.length = 15)
    (valid : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < 6) {x y : Nat}
    (lt : x < y) (bound : y < 6) : (x,y) ∈ es := by
  apply Classical.byContradiction
  intro missing
  have long := fits (ys := six) (List.nodup_cons.mpr ⟨missing,nd⟩) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | edge
    · exact among_six lt bound
    exact among_six (valid a edge).1 (valid a edge).2)
  have len : six.length = 15 := rfl
  rw [len,List.length_cons,size] at long
  contradiction

abbrev Face := Nat → Prop
abbrev Patch := Face → Prop

def tri (a b w : Nat) : Face := fun x => x = a ∨ x = b ∨ x = w

def Pair (F : Face) (x y : Nat) := F x ∧ F y

/-- All pairs except the five edges 01, 02, 12, 03, 13. -/
def Ordinary (x y : Nat) :=
  x ≠ y ∧ (4 ≤ x ∨ 4 ≤ y ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))

def Adjacent (F G : Face) := ∃ x y, Ordinary x y ∧ Pair F x y ∧ Pair G x y

inductive Walk (P : Patch) (F : Face) : Face → Prop
  | start : Walk P F F
  | step {G H : Face} : Walk P F G → P H → Adjacent G H → Walk P F H

def Connected (P : Patch) := ∀ F G, P F → P G → Walk P F G

def AtMostTwo (P : Patch) := ∀ x y, Ordinary x y → ∀ F G H, P F → P G → P H →
    Pair F x y → Pair G x y → Pair H x y → F ≠ G → H = F ∨ H = G

variable {P : Patch} {F G : Face}

theorem confined {part : Face → Prop} (initial : part F)
    (closed : ∀ U W, part U → P W → Adjacent U W → part W)
    (path : Walk P F G) : part G := by
  induction path with
  | start => exact initial
  | step _ next adj ih => exact closed _ _ ih next adj

theorem isolated (blocked : ∀ x y, Ordinary x y → Pair F x y → False)
    (path : Walk P F G) : G = F := by
  apply confined (part := fun H => H = F) rfl _ path
  intro U W eq _ adj
  obtain ⟨x,y,ordinary,pair,_⟩ := adj
  subst U
  exact (blocked x y ordinary pair).elim

/-- Once the smaller patch owns 23, a triangle entirely on the four
    common vertices would form an isolated component. -/
theorem private_third (conn : Connected P) (miss : ∀ U, P U → ¬ Pair U 2 3)
    (uses : ∀ i, i < 4 → ∃ U, P U ∧ U i)
    {a b w : Nat} (lo : a < 4) (hi : b < 4) (face : P (tri a b w)) :
    4 ≤ w := by
  by_cases lt : w < 4
  · have blocked : ∀ x y, Ordinary x y → Pair (tri a b w) x y → False := by
      intro x y edge pair
      have avoid := miss _ face
      unfold Ordinary at edge
      unfold Pair tri at pair avoid
      omega
    have all (i : Nat) (h : i < 4) : tri a b w i := by
      obtain ⟨U,mem,found⟩ := uses i h
      rw [← isolated blocked (conn _ _ face mem)]
      exact found
    exact (miss _ face ⟨all 2 (by decide),all 3 (by decide)⟩).elim
  omega

def Cone (w : Nat) (F : Face) :=
  F = tri 0 1 w ∨ F = tri 0 3 w ∨ F = tri 1 3 w

theorem radial {a b w : Nat} (ha : a = 0 ∨ a = 1) (hb : b = 1 ∨ b = 3)
    (high : 4 ≤ w) (adj : Adjacent (tri a b w) F) :
    Pair F a w ∨ Pair F b w := by
  obtain ⟨x,y,ordinary,pair,fx,fy⟩ := adj
  unfold Ordinary at ordinary
  unfold Pair tri at pair
  have options : (x = a ∧ y = w) ∨ (x = b ∧ y = w) ∨
      (y = a ∧ x = w) ∨ (y = b ∧ x = w) := by omega
  rcases options with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨fx,fy⟩
  · exact .inr ⟨fx,fy⟩
  · exact .inl ⟨fy,fx⟩
  · exact .inr ⟨fy,fx⟩

theorem cone_closed {w : Nat} (high : 4 ≤ w) (cap : AtMostTwo P)
    (a : P (tri 0 1 w)) (b : P (tri 0 3 w)) (c : P (tri 1 3 w))
    (inside : Cone w F) (next : P G) (adj : Adjacent F G) : Cone w G := by
  have ab : tri 0 1 w ≠ tri 0 3 w := by
    intro eq
    have h : tri 0 3 w 1 := eq ▸ (by simp [tri] : tri 0 1 w 1)
    unfold tri at h
    omega
  have ac : tri 0 1 w ≠ tri 1 3 w := by
    intro eq
    have h : tri 1 3 w 0 := eq ▸ (by simp [tri] : tri 0 1 w 0)
    unfold tri at h
    omega
  have bc : tri 0 3 w ≠ tri 1 3 w := by
    intro eq
    have h : tri 1 3 w 0 := eq ▸ (by simp [tri] : tri 0 3 w 0)
    unfold tri at h
    omega
  have edge (i : Nat) (lt : i < 4) : Ordinary i w :=
    ⟨by omega,.inr (.inl high)⟩
  have arm0 (pair : Pair G 0 w) : Cone w G := by
    have cases := cap _ _ (edge 0 (by decide)) _ _ _ a b next
      (by simp [Pair,tri]) (by simp [Pair,tri]) pair ab
    exact cases.imp_right Or.inl
  have arm1 (pair : Pair G 1 w) : Cone w G := by
    have cases := cap _ _ (edge 1 (by decide)) _ _ _ a c next
      (by simp [Pair,tri]) (by simp [Pair,tri]) pair ac
    exact cases.imp_right Or.inr
  have arm3 (pair : Pair G 3 w) : Cone w G :=
    .inr (cap _ _ (edge 3 (by decide)) _ _ _ b c next
      (by simp [Pair,tri]) (by simp [Pair,tri]) pair bc)
  rcases inside with rfl | rfl | rfl
  · exact (radial (.inl rfl) (.inl rfl) high adj).elim arm0 arm1
  · exact (radial (.inl rfl) (.inr rfl) high adj).elim arm0 arm3
  exact (radial (.inr rfl) (.inr rfl) high adj).elim arm1 arm3

theorem no_cone {w : Nat} (high : 4 ≤ w) (conn : Connected P) (cap : AtMostTwo P)
    (outside : ∃ G, P G ∧ G 2)
    (a : P (tri 0 1 w)) (b : P (tri 0 3 w)) (c : P (tri 1 3 w)) : False := by
  obtain ⟨G,mem,two⟩ := outside
  have inside := confined (part := Cone w) (.inl rfl)
    (fun _ _ => cone_closed high cap a b c) (conn _ _ a mem)
  rcases inside with rfl | rfl | rfl <;> unfold tri at two <;> omega

theorem disjoint_join {xs ys : List Nat} (a : xs.Nodup) (b : ys.Nodup)
    (apart : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact b
  | cons u us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp a
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim fresh (apart u (by simp)),
      ih tail (fun x hx => apart x (List.Mem.tail _ hx))⟩

theorem common_apex {xs ys zs pool : List Nat} (a : xs.Nodup) (b : ys.Nodup) (c : zs.Nodup)
    (full : pool.length = xs.length) (crowded : pool.length < ys.length + zs.length)
    (ax : ∀ i ∈ xs, i ∈ pool) (by' : ∀ i ∈ ys, i ∈ pool)
    (cz : ∀ i ∈ zs, i ∈ pool) :
    ∃ i, i ∈ xs ∧ i ∈ ys ∧ i ∈ zs := by
  have meet : ∃ i, i ∈ ys ∧ i ∈ zs := by
    apply Classical.byContradiction
    intro no
    have bound := fits (ys := pool)
      (disjoint_join b c (fun i y z => no ⟨i,y,z⟩))
      (fun i h => (List.mem_append.mp h).elim (by' i) (cz i))
    rw [List.length_append] at bound
    omega
  obtain ⟨i,y,z⟩ := meet
  refine ⟨i,?_,y,z⟩
  apply Classical.byContradiction
  intro absent
  have bound := fits (ys := pool) (List.nodup_cons.mpr ⟨absent,a⟩) (by
    intro j h
    rcases List.mem_cons.mp h with rfl | tail
    · exact by' _ y
    exact ax _ tail)
  rw [List.length_cons] at bound
  omega

/-- Lower bound on the number of distinct third vertices over a pair. -/
def Incidence (P : Patch) (a b n : Nat) := ∃ xs : List Nat, xs.Nodup ∧ xs.length = n ∧
  ∀ w ∈ xs, P (tri a b w)

theorem incidence_face {a b n : Nat} (h : Incidence P a b n) (pos : 0 < n) :
    ∃ U, P U ∧ Pair U a b := by
  obtain ⟨xs,_,len,members⟩ := h
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (len.symm ▸ pos)
  exact ⟨_, members w hw, by simp [Pair,tri]⟩

/-- Only four exceptional pairs need incidence witnesses. No restriction
    on other faces is needed beyond the edge cap and connectivity. -/
structure SharedEdge (c : Counts) (P : Patch) (edgesB : List Edge) : Prop where
  counts : Bounds c
  simpleB : edgesB.Nodup
  sizeB : edgesB.length = c.eB
  validB : ∀ e ∈ edgesB, e.1 < e.2 ∧ e.2 < c.vB
  validA : ∀ F, P F → ∀ i, F i → i < c.vA
  exclusive : (2,3) ∈ edgesB → ∀ F, P F → ¬ Pair F 2 3
  connected : c.qA = 1 → Connected P
  cap : AtMostTwo P
  first : Incidence P 0 1 3
  second : Incidence P 0 3 2
  third : Incidence P 1 3 2
  other : Incidence P 0 2 1

theorem no_fourfold {c : Counts} {edgesB : List Edge} (h : SharedEdge c P edgesB) : False := by
  obtain ⟨va,vb,_,eb,_,_,qa,_⟩ := forced_counts h.counts
  have owns : (2,3) ∈ edgesB :=
    complete_six h.simpleB (h.sizeB.trans eb)
      (fun e mem => by have := h.validB e mem; omega) (by decide) (by decide)
  have conn := h.connected qa
  obtain ⟨U,pu,u0,u2⟩ := incidence_face h.other (by decide)
  obtain ⟨V,pv,v1,v3⟩ := incidence_face h.third (by decide)
  have uses (i : Nat) (hi : i < 4) : ∃ F, P F ∧ F i := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨U,pu,u0⟩
    · exact ⟨V,pv,v1⟩
    · exact ⟨U,pu,u2⟩
    exact ⟨V,pv,v3⟩
  have within {a b w : Nat} (lo : a < 4) (hi : b < 4)
      (face : P (tri a b w)) : w ∈ [4,5,6] := by
    have bot := private_third conn (h.exclusive owns) uses lo hi face
    have top := h.validA _ face w (by simp [tri])
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  obtain ⟨xs,a,na,fa⟩ := h.first
  obtain ⟨ys,b,nb,fb⟩ := h.second
  obtain ⟨zs,d,nd,fd⟩ := h.third
  obtain ⟨w,x,y,z⟩ := common_apex (pool := [4,5,6]) a b d (by simp [na]) (by simp [nb,nd])
    (fun i j => within (by decide) (by decide) (fa i j))
    (fun i j => within (by decide) (by decide) (fb i j))
    (fun i j => within (by decide) (by decide) (fd i j))
  have high := private_third conn (h.exclusive owns) uses (by decide) (by decide) (fa w x)
  exact no_cone high conn h.cap ⟨U,pu,u2⟩ (fa w x) (fb w y) (fd w z)

end FifthPatch
