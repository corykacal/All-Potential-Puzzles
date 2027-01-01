/-!
One band in the five-coordinate core of surface_twist.md.

For an m-gon and a 2m-gon, compute the simultaneous support masks at
both heights. Prove they generate exactly the listed tetrahedra, then
perform two elementary simplicial collapses per tetrahedron and check
the obstruction to a consistent orientation along the bottom circuit.
The formulas for positive integer slacks use cleared denominators.

All geometric comparisons use integer numerators and common weights.
The affine tests also certify intersections and a transverse minor for
each tetrahedron. The axis cap and finite rigid motions are external.
-/
namespace SurfaceCore

def succ (n j : Nat) := if j+1 < n then j+1 else 0
def prev (n j : Nat) := if j = 0 then n-1 else j-1
def Edge (n i j : Nat) := j = i ∨ j = succ n i
def sheet (m j : Nat) := if j < m then j else j-m

variable {m n i j k : Nat}

theorem succ_valid (p : 0 < n) (i : Nat) : succ n i < n := by
  unfold succ
  split <;> omega

theorem succ_ne (p : 2 ≤ n) (i : Nat) : succ n i ≠ i := by
  unfold succ
  split <;> omega

theorem prev_valid (v : j < n) : prev n j < n := by
  unfold prev
  split <;> omega

theorem prev_succ (v : j < n) : prev n (succ n j) = j := by
  unfold prev succ
  split <;> split <;> omega

theorem succ_prev (v : j < n) : succ n (prev n j) = j := by
  unfold succ prev
  split <;> split <;> omega

theorem succ_injective (i' : i < n) (j' : j < n) (e : succ n i = succ n j) :
    i = j := by
  rw [← prev_succ i',e,prev_succ j']

theorem no_reverse (p : 3 ≤ n) (i : Nat) (v : i < n) : succ n (succ n i) ≠ i := by
  unfold succ
  split <;> split <;> omega

theorem aligned (p : 3 ≤ n) (a : i < n) (b : j < n)
    (x : Edge n i j) (y : Edge n i (succ n j)) : i = j := by
  rcases x with rfl|e
  · rfl
  · rcases y with h|h
    · rw [e] at h
      exact False.elim (no_reverse p _ a h)
    · exact (succ_injective b a h).symm

theorem sheet_valid (j' : j < 2*m) : sheet m j < m := by
  unfold sheet
  split <;> omega

theorem sheet_mod (j' : j < 2*m) : sheet m j = j % m := by
  unfold sheet
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem sheet_succ (j' : j < 2*m) :
    sheet m (succ (2*m) j) = succ m (sheet m j) := by
  unfold sheet succ
  repeat' first | omega | split

theorem sheet_prev (j' : j < 2*m) :
    sheet m (prev (2*m) j) = prev m (sheet m j) := by
  unfold sheet prev
  repeat' first | omega | split

theorem lift_edge (valid : j < 2*m) (small : i < m)
    (hit : Edge m i (sheet m j)) :
    ∃ k, k < 2*m ∧ sheet m k = i ∧ Edge (2*m) k j := by
  rcases hit with h | h
  · exact ⟨j,valid,h,Or.inl rfl⟩
  · exact ⟨prev (2*m) j,prev_valid valid,
      by rw [sheet_prev valid,h,prev_succ small],Or.inr (succ_prev valid).symm⟩

theorem extend_edge (p : 3 ≤ m) (small : i < m) (large : j < 2*m) :
    ∃ k, k < 2*m ∧ sheet m k = i ∧
      ∀ t, Edge (2*m) j t → Edge m i (sheet m t) → Edge (2*m) k t := by
  by_cases a : Edge m i (sheet m j)
  · by_cases z : Edge m i (sheet m (succ (2*m) j))
    · rw [sheet_succ large] at z
      exact ⟨j,large,(aligned p small (sheet_valid large) a z).symm,fun _ h _ => h⟩
    obtain ⟨k,v,e,h⟩ := lift_edge large small a
    exact ⟨k,v,e,by rintro _ (rfl|rfl) w; exact h; exact False.elim (z w)⟩
  by_cases z : Edge m i (sheet m (succ (2*m) j))
  · obtain ⟨k,v,e,h⟩ := lift_edge (succ_valid (by omega) j) small z
    exact ⟨k,v,e,by rintro _ (rfl|rfl) w; exact False.elim (a w); exact h⟩
  exact ⟨i,by omega,if_pos small,by
    rintro _ (rfl|rfl) w
    · exact False.elim (a w)
    · exact False.elim (z w)⟩

inductive V where
  | A : Nat → V
  | C : Nat → V
  | B : Nat → V

open V
abbrev Face := V → Prop
def Sub (s t : Face) := ∀ v, s v → t v
abbrev Complex := Face → Prop
abbrev Idx := Bool × Nat

/-- hi is true above half height. The two support indices are
    initially independent. A label must meet both tests. -/
def joint (m : Nat) (hi : Bool) (i j : Nat) : Face
  | A t => hi = false ∧ Edge m i t
  | C t => Edge (2*m) j t ∧ Edge m i (sheet m t)
  | B t => hi = true ∧ Edge (2*m) j t

def cell (m : Nat) (idx : Idx) : Face
  | A t => idx.1 = false ∧ Edge m (sheet m idx.2) t
  | C t => Edge (2*m) idx.2 t
  | B t => idx.1 = true ∧ Edge (2*m) idx.2 t

def valid (m : Nat) (q : Idx) := q.2 < 2*m

theorem joint_cell (hi : Bool) (j' : j < 2*m) :
    joint m hi (sheet m j) j = cell m (hi,j) := by
  funext v
  cases v with
  | A | B => rfl
  | C t =>
    apply propext
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    change Edge (2*m) j t at h
    rcases h with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (sheet_succ j')

theorem joint_inside (p : 3 ≤ m) (hi : Bool) (a : i < m) (b : j < 2*m) :
    ∃ k, k < 2*m ∧ Sub (joint m hi i j) (cell m (hi,k)) := by
  cases hi with
  | true =>
    refine ⟨j,b,?_⟩
    intro v h
    cases v with
    | A => cases h.1
    | C => exact h.1
    | B => exact h
  | false =>
    obtain ⟨k,ok,e,all⟩ := extend_edge p a b
    refine ⟨k,ok,?_⟩
    intro v h
    cases v with
    | A t =>
      change false = false ∧ Edge m (sheet m k) t
      rw [e]
      exact h
    | C t => exact all t h.1 h.2
    | B => cases h.1

def Exposed (m : Nat) : Complex := fun s =>
  ∃ hi i j, i < m ∧ j < 2*m ∧ Sub s (joint m hi i j)

def Hull (m : Nat) : Complex := fun s =>
  ∃ q, valid m q ∧ Sub s (cell m q)

theorem exact_supports (p : 3 ≤ m) : Exposed m = Hull m := by
  funext s
  apply propext
  constructor
  · rintro ⟨hi,i,j,a,b,sub⟩
    obtain ⟨k,ok,h⟩ := joint_inside p hi a b
    exact ⟨(hi,k),ok,fun v hv => h v (sub v hv)⟩
  · rintro ⟨⟨hi,j⟩,ok,h⟩
    exact ⟨hi,sheet m j,j,sheet_valid ok,ok,by rw [joint_cell hi ok]; exact h⟩

/-- The two end edges are ab and cd. The diagonal ad must be private
    even though another lower tetrahedron can use the very same ab. -/
def a (m : Nat) (q : Idx) := if q.1 then C q.2 else A (sheet m q.2)
def b (m : Nat) (q : Idx) :=
  if q.1 then C (succ (2*m) q.2) else A (succ m (sheet m q.2))
def c (q : Idx) := if q.1 then B q.2 else C q.2
def d (m : Nat) (q : Idx) := if q.1 then B (succ (2*m) q.2) else C (succ (2*m) q.2)

def four (u v w z : V) : Face := fun t => t = u ∨ t = v ∨ t = w ∨ t = z

theorem corners (m : Nat) (q : Idx) :
    cell m q = four (a m q) (b m q) (c q) (d m q) := by
  funext v
  rcases q with ⟨hi,j⟩
  cases hi <;> cases v <;> simp [cell,a,b,c,d,four,Edge]

theorem distinct (p : 3 ≤ m) (q : Idx) :
    a m q ≠ b m q ∧ a m q ≠ c q ∧ a m q ≠ d m q ∧
    b m q ≠ c q ∧ b m q ≠ d m q ∧ c q ≠ d m q := by
  rcases q with ⟨hi,j⟩
  have ab := (succ_ne (n := m) (by omega) (sheet m j)).symm
  have cd := (succ_ne (n := 2*m) (by omega) j).symm
  cases hi <;> simp [a,b,c,d,ab,cd]

theorem private_low (p : 3 ≤ m) (x : i < 2*m) (y : j < 2*m)
    (left : Edge m (sheet m i) (sheet m j))
    (right : Edge (2*m) i (succ (2*m) j)) : i = j := by
  rcases right with h|h
  · have e : sheet m i = succ m (sheet m j) := by rw [← h,sheet_succ y]
    have eq := aligned p (sheet_valid x) (sheet_valid y) left (Or.inl e.symm)
    exact False.elim (succ_ne (n := m) (by omega) _ (e.symm.trans eq))
  · exact (succ_injective y x h).symm

theorem private_diagonal (p : 3 ≤ m) {r q : Idx} (x : valid m r) (y : valid m q)
    (left : cell m r (a m q)) (right : cell m r (d m q)) : r = q := by
  rcases r with ⟨u,i⟩
  rcases q with ⟨v,j⟩
  cases v with
  | false =>
    change u = false ∧ Edge m (sheet m i) (sheet m j) at left
    exact Prod.ext left.1 (private_low p x y left.2 right)
  | true =>
    change u = true ∧ Edge (2*m) i (succ (2*m) j) at right
    exact Prod.ext right.1 (aligned (by unfold valid at x; simp at x; omega) x y left right.2)

theorem cell_inclusion (p : 3 ≤ m) {r q : Idx} (x : valid m r) (y : valid m q)
    (inc : Sub (cell m q) (cell m r)) : r = q := by
  apply private_diagonal p x y
  · apply inc
    rw [corners]
    exact Or.inl rfl
  · apply inc
    rw [corners]
    exact Or.inr (Or.inr (Or.inr rfl))

def pair (u z : V) : Face := fun t => t = u ∨ t = z
def triple (u v w : V) : Face := fun t => t = u ∨ t = v ∨ t = w
def add (f : Face) (w : V) : Face := fun t => f t ∨ t = w
def Down (K : Complex) := ∀ {f g}, K g → Sub f g → K f

/-- A free face with a unique coface differing by just one vertex.
    The subset condition precludes every other proper coface. -/
def Free (K : Complex) (f : Face) (w : V) :=
  ¬ f w ∧ K f ∧ K (add f w) ∧ ∀ g, K g → Sub f g → Sub g (add f w)

inductive Collapses : Complex → Complex → Prop where
  | refl (K) : Collapses K K
  | step {K L M f w} (free : Free K f w)
      (remove : ∀ s, L s ↔ K s ∧ ¬ Sub f s) (more : Collapses L M) : Collapses K M

theorem pair_sub (u z : V) (s : Face) : Sub (pair u z) s ↔ s u ∧ s z := by
  constructor
  · exact fun h => ⟨h u (Or.inl rfl),h z (Or.inr rfl)⟩
  · rintro h _ (rfl|rfl)
    · exact h.1
    · exact h.2

theorem triple_sub (u v z : V) (s : Face) :
    Sub (triple u v z) s ↔ s u ∧ s v ∧ s z := by
  constructor
  · exact fun h => ⟨h u (Or.inl rfl),h v (Or.inr (Or.inl rfl)),h z (Or.inr (Or.inr rfl))⟩
  · rintro h _ (rfl|rfl|rfl)
    · exact h.1
    · exact h.2.1
    · exact h.2.2

theorem two_steps {K L M : Complex} {u v w z : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z)
    (down : Down K) (top : K (four u v w z))
    (only : ∀ s, K s → s u → s z → Sub s (four u v w z))
    (cut : ∀ s, L s ↔ K s ∧ ¬ (s u ∧ s z))
    (rest : Collapses L M) : Collapses K M := by
  let J : Complex := fun s => K s ∧ ¬ Sub (triple u v z) s
  have eq : add (triple u v z) w = four u v w z := by
    funext t
    simp only [add,triple,four]
    apply propext
    exact ⟨by rintro ((h|h|h)|h) <;> simp [h],
      by rintro (h|h|h|h) <;> simp [h]⟩
  have free1 : Free K (triple u v z) w := by
    refine ⟨by simp [triple,uw.symm,vw.symm,wz],?_,eq.symm ▸ top,?_⟩
    · exact down top ((triple_sub _ _ _ _).mpr (by simp [four]))
    · intro s ks contains
      rw [eq]
      have t := (triple_sub _ _ _ _).mp contains
      exact only s ks t.1 t.2.2
  have free2 : Free J (pair u z) w := by
    refine ⟨by simp [pair,uw.symm,wz],⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · exact down top ((pair_sub _ _ _).mpr (by simp [four]))
    · simp [triple_sub,pair,uv.symm,vz]
    · apply down top
      rintro _ ((rfl|rfl)|rfl) <;> simp [four]
    · simp [triple_sub,add,pair,uv.symm,vz,vw]
    · intro s ks contains t ht
      obtain ⟨a,b⟩ := (pair_sub _ _ _).mp contains
      rcases only s ks.1 a b t ht with h|h|h|h
      · exact Or.inl (Or.inl h)
      · exact False.elim (ks.2 ((triple_sub _ _ _ _).mpr ⟨a,h ▸ ht,b⟩))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  refine Collapses.step (L := J) free1 (fun _ => Iff.rfl)
    (Collapses.step free2 ?_ rest)
  intro s
  rw [cut,pair_sub]
  exact ⟨fun h => ⟨⟨h.1,fun no =>
    let t := (triple_sub _ _ _ _).mp no
    h.2 ⟨t.1,t.2.2⟩⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def diagonal (m : Nat) (q : Idx) (s : Face) := s (a m q) ∧ s (d m q)

def Working (m : Nat) (todo : List Idx) : Complex := fun s =>
  ∃ q, valid m q ∧ Sub s (cell m q) ∧ (q ∈ todo ∨ ¬ diagonal m q s)

theorem down_work (m : Nat) (l : List Idx) : Down (Working m l) := by
  rintro s t ⟨q,v,h,e⟩ sub
  refine ⟨q,v,fun x hx => h _ (sub x hx),e.imp id ?_⟩
  exact fun no pair => no ⟨sub _ pair.1,sub _ pair.2⟩

theorem work_private (p : 3 ≤ m) (l : List Idx) {q : Idx} (ok : valid m q)
    {s : Face} (hit : Working m l s) (both : diagonal m q s) :
    Sub s (cell m q) := by
  obtain ⟨r,v,h,_⟩ := hit
  rw [← private_diagonal p v ok (h _ both.1) (h _ both.2)]
  exact h

theorem cut_one (p : 3 ≤ m) {l : List Idx} {q : Idx} (ok : valid m q)
    (fresh : q ∉ l) (s : Face) :
    Working m l s ↔ Working m (q::l) s ∧ ¬ diagonal m q s := by
  constructor
  · rintro ⟨r,v,h,e⟩
    refine ⟨⟨r,v,h,e.imp (List.mem_cons_of_mem _) id⟩,?_⟩
    intro both
    have eq := private_diagonal p v ok (h _ both.1) (h _ both.2)
    subst r
    exact (e.resolve_left fresh) both
  · rintro ⟨⟨r,v,h,e⟩,no⟩
    refine ⟨r,v,h,?_⟩
    rcases e with mem|miss
    · rcases List.mem_cons.mp mem with rfl|later
      · exact Or.inr no
      · exact Or.inl later
    · exact Or.inr miss

theorem work_done (p : 3 ≤ m) (l : List Idx) (all : ∀ q ∈ l, valid m q) :
    Collapses (Working m l) (Working m []) := by
  induction l with
  | nil => exact Collapses.refl _
  | cons q l ih =>
    have ok := all q (by simp)
    have rest := ih (fun z h => all z (List.mem_cons_of_mem q h))
    by_cases seen : q ∈ l
    · have eq : Working m (q::l) = Working m l := by
        funext s
        simp only [Working,List.mem_cons]
        apply propext
        constructor
        · rintro ⟨r,v,h,(rfl|mem)|miss⟩
          · exact ⟨_,v,h,Or.inl seen⟩
          · exact ⟨_,v,h,Or.inl mem⟩
          · exact ⟨_,v,h,Or.inr miss⟩
        · rintro ⟨r,v,h,e⟩
          exact ⟨r,v,h,e.imp Or.inr id⟩
      rw [eq]
      exact rest
    obtain ⟨uv,uw,_,vw,vz,wz⟩ := distinct p q
    apply two_steps uv uw vw vz wz (down_work _ _) _ _ (cut_one p ok seen) rest
    · rw [← corners]
      exact ⟨q,ok,fun _ h => h,Or.inl (by simp)⟩
    · intro s hs ha hd
      rw [← corners]
      exact work_private p _ ok hs ⟨ha,hd⟩

def Strips (m : Nat) : Complex := fun s =>
  ∃ q, valid m q ∧
    (Sub s (triple (a m q) (b m q) (c q)) ∨
     Sub s (triple (b m q) (c q) (d m q)))

theorem done_strips (p : 3 ≤ m) : Working m [] = Strips m := by
  funext s
  apply propext
  constructor
  · rintro ⟨q,v,h,e⟩
    have no := e.resolve_left (by simp)
    rw [corners] at h
    refine ⟨q,v,?_⟩
    by_cases first : s (a m q)
    · left
      intro t ht
      rcases h t ht with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (no ⟨first,ht⟩)
    · right
      intro t ht
      exact (h t ht).resolve_left (fun e => first (e ▸ ht))
  · rintro ⟨q,v,h⟩
    obtain ⟨uv,uw,uz,_,vz,wz⟩ := distinct p q
    refine ⟨q,v,?_,Or.inr ?_⟩
    · rw [corners]
      intro t ht
      rcases h with left|right
      · rcases left t ht with rfl|rfl|rfl <;> simp [four]
      · exact Or.inr (right t ht)
    · rintro ⟨first,last⟩
      rcases h with left|right
      · have endpt := left _ last
        simp [triple,uz.symm,vz.symm,wz.symm] at endpt
      · have begin := right _ first
        simp [triple,uv,uw,uz] at begin

def indices (m : Nat) :=
  (List.range (2*m)).map (fun i => (false,i)) ++
  (List.range (2*m)).map (fun i => (true,i))

theorem all_indices (m : Nat) (q : Idx) : q ∈ indices m ↔ valid m q := by
  rcases q with ⟨u,i⟩
  cases u <;> simp [indices,valid,List.mem_append,List.mem_map,List.mem_range]

theorem band_collapse (p : 3 ≤ m) : Collapses (Exposed m) (Strips m) := by
  have full : Working m (indices m) = Hull m := by
    funext s
    apply propext
    exact ⟨fun ⟨q,v,h,_⟩ => ⟨q,v,h⟩,fun ⟨q,v,h⟩ =>
      ⟨q,v,h,Or.inl ((all_indices m q).mpr v)⟩⟩
  rw [exact_supports p,← full,← done_strips p]
  exact work_done p _ (fun q h => (all_indices m q).mp h)

/-! Exact support computation for points on the parabola. Work with
    integer abscissae after clearing a common denominator. Uniformly
    rescaling or translating a polygon preserves its side incidences. -/

def crossGap (u v x y : Int) := u*(v*v) - v*(u*u) - (v*v-u*u)*x - (u-v)*y

theorem parabola (u v t : Int) :
    crossGap u v t (t*t) = (v-u)*((t-u)*(t-v)) := by
  simp only [crossGap,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def Ordered (n : Nat) (P : Nat → Int) := ∀ i j, i < j → j < n → P i < P j

def raw (n : Nat) (P : Nat → Int) (i t : Nat) :=
  crossGap (P i) (P (succ n i)) (P t) (P t * P t)

variable {P Q : Nat → Int} {t : Nat}

theorem strict_gap (order : Ordered n P) (a : i < n) (z : t < n)
    (miss : ¬ Edge n i t) : 0 < raw n P i t := by
  unfold raw
  rw [parabola]
  unfold Edge succ at miss
  unfold succ
  split
  · rename_i e
    rw [if_pos e] at miss
    have up := order i (i+1) (by omega) e
    apply Int.mul_pos (by omega)
    by_cases h : t < i
    · have left := order t i h a
      exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    · have right := order (i+1) t (by omega) z
      exact Int.mul_pos (by omega) (by omega)
  · rename_i e
    rw [if_neg e] at miss
    have u := order 0 t (by omega) z
    have v := order t i (by omega) a
    apply Int.mul_pos_of_neg_of_neg (by omega)
    exact Int.mul_neg_of_neg_of_pos (by omega) (by omega)

theorem gap_zero (hit : Edge n i t) : raw n P i t = 0 := by
  unfold raw
  rw [parabola]
  rcases hit with rfl|rfl <;> simp

theorem raw_exact (order : Ordered n P) (a : i < n) (z : t < n) :
    0 ≤ raw n P i t ∧ ((raw n P i t).toNat = 0 ↔ Edge n i t) := by
  by_cases hit : Edge n i t
  · rw [gap_zero hit]
    exact ⟨by omega,fun _ => hit,fun _ => rfl⟩
  · have h := strict_gap order a z hit
    have := Int.self_le_toNat (raw n P i t)
    exact ⟨by omega,fun e => by omega,fun e => False.elim (hit e)⟩

def sum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | u::l => f u + sum f l

theorem summand (f : Nat → Nat) (l : List Nat) (mem : t ∈ l) : f t ≤ sum f l := by
  induction l with
  | nil => cases mem
  | cons u l ih =>
    rw [sum]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · have := ih h
      omega

/-- m times the side gap at the centroid of the small polygon. -/
def centre (m : Nat) (P : Nat → Int) (i : Nat) :=
  sum (fun z => (raw m P i z).toNat) (List.range m)

theorem centre_pos (p : 3 ≤ m) (order : Ordered m P) (a : i < m) :
    0 < centre m P i := by
  let z := succ m (succ m i)
  have z' : z < m := succ_valid (by omega) _
  have away : ¬ Edge m i z := by
    rintro (x|x)
    · exact no_reverse p i a x
    · exact succ_ne (by omega) _ x
  have h := mt (raw_exact order a z').2.mp away
  have le := summand (fun t => (raw m P i t).toNat) (List.range m) (List.mem_range.mpr z')
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) le

def Well (m : Nat) : Face
  | A t => t < m
  | C t | B t => t < 2*m

/-- Sum of twice the two supporting slacks after the invertible shear
    is undone. In the small polygon use the scale m for centroid
    subtraction. The tile uses its own support, with no centering
    requirement. At a middle label the factors are 3 and 1. -/
def cost (m : Nat) (P Q : Nat → Int) (hi : Bool) (i j : Nat) : V → Nat
  | A t => 4 * (m * (raw m P i t).toNat) + (if hi then 2*centre m P i else 0)
  | C t => 3 * (m * (raw m P i (sheet m t)).toNat) + (raw (2*m) Q j t).toNat
  | B t => 2 * (raw (2*m) Q j t).toNat + (if hi then 0 else 2*centre m P i)

theorem sum_nil {r s : Nat} : r + s = 0 ↔ r = 0 ∧ s = 0 := by omega

theorem cost_zero (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (hi : Bool) (a : i < m) (b : j < 2*m) {v : V} (ok : Well m v) :
    cost m P Q hi i j v = 0 ↔ joint m hi i j v := by
  have pos := centre_pos p sm a
  have nz : m ≠ 0 := by omega
  cases v with
  | A t =>
    have h := (raw_exact sm a ok).2
    cases hi <;> simp [joint,cost,sum_nil,Nat.mul_eq_zero,nz,h,Nat.ne_of_gt pos]
  | C t =>
    have h := (raw_exact sm a (sheet_valid ok)).2
    have l := (raw_exact lg b ok).2
    simp [joint,cost,sum_nil,Nat.mul_eq_zero,nz,h,l,and_comm]
  | B t =>
    have l := (raw_exact lg b ok).2
    cases hi <;> simp [joint,cost,sum_nil,Nat.mul_eq_zero,l,Nat.ne_of_gt pos]

def mass (f : V → Nat) : List (V × Nat) → Nat
  | [] => 0
  | (v,k)::l => k*f v + mass f l

def support (l : List (V × Nat)) : Face :=
  fun v => ∃ k, (v,k) ∈ l ∧ 0 < k

theorem mass_zero (f : V → Nat) (l : List (V × Nat)) :
    mass f l = 0 ↔ ∀ v, support l v → f v = 0 := by
  induction l with
  | nil => simp [mass,support]
  | cons row l ih =>
    rcases row with ⟨u,n⟩
    rw [mass,sum_nil,Nat.mul_eq_zero,ih]
    constructor
    · rintro ⟨head,tail⟩ v ⟨k,mem,pos⟩
      rcases List.mem_cons.mp mem with h|h
      · cases h
        exact head.resolve_left (by omega)
      · exact tail v ⟨k,h,pos⟩
    · intro all
      constructor
      · by_cases z : n = 0
        · exact Or.inl z
        · exact Or.inr (all u ⟨n,by simp,by omega⟩)
      · rintro v ⟨k,mem,pos⟩
        exact all v ⟨k,List.mem_cons_of_mem _ mem,pos⟩

def Saturated (m : Nat) (P Q : Nat → Int) (l : List (V × Nat)) :=
  ∃ hi i j, i < m ∧ j < 2*m ∧ mass (cost m P Q hi i j) l = 0

theorem saturation_iff (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    {l : List (V × Nat)} (ok : Sub (support l) (Well m)) :
    Saturated m P Q l ↔ Hull m (support l) := by
  rw [← exact_supports p]
  constructor
  · rintro ⟨hi,i,j,a,b,h⟩
    rw [mass_zero] at h
    exact ⟨hi,i,j,a,b,fun v hv => (cost_zero p sm lg hi a b (ok v hv)).mp (h v hv)⟩
  · rintro ⟨hi,i,j,a,b,h⟩
    exact ⟨hi,i,j,a,b,(mass_zero _ _).mpr
      (fun v hv => (cost_zero p sm lg hi a b (ok v hv)).mpr (h v hv))⟩

/-! Orientation check by actual directed edges of the surviving
    triangles. Reversing the sign reverses all three edges. -/
structure Tri where
  u : V
  v : V
  w : V

def Tri.face (t : Tri) := triple t.u t.v t.w

def Tri.arrow (t : Tri) (x y : V) :=
  (x = t.u ∧ y = t.v) ∨ (x = t.v ∧ y = t.w) ∨ (x = t.w ∧ y = t.u)

def first (m : Nat) (q : Idx) : Tri := ⟨a m q,b m q,c q⟩
def second (m : Nat) (q : Idx) : Tri := ⟨b m q,d m q,c q⟩

def Named (m : Nat) (t : Tri) :=
  ∃ q, valid m q ∧ (t = first m q ∨ t = second m q)

theorem survives {t : Tri} (h : Named m t) : Strips m t.face := by
  obtain ⟨q,v,rfl|rfl⟩ := h
  · exact ⟨q,v,Or.inl (fun _ h => h)⟩
  · refine ⟨q,v,Or.inr ?_⟩
    intro z hz
    rcases hz with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

def Consistent (m : Nat) (sign : Tri → Bool) :=
  ∀ s t, Named m s → Named m t → s.face ≠ t.face →
    ∀ x y, s.arrow x y →
      (t.arrow x y → sign s ≠ sign t) ∧ (t.arrow y x → sign s = sign t)

theorem across (p : 3 ≤ m) {sign : Tri → Bool}
    (ok : Consistent m sign) {q : Idx} (v : valid m q) :
    sign (first m q) = sign (second m q) := by
  obtain ⟨uv,uw,uz,_,_,_⟩ := distinct p q
  have neq : (first m q).face ≠ (second m q).face := by
    intro eq
    have hit : (first m q).face (a m q) := Or.inl rfl
    rw [eq] at hit
    simp [Tri.face,second,triple,uv,uw,uz] at hit
  exact (ok _ _ ⟨q,v,Or.inl rfl⟩ ⟨q,v,Or.inr rfl⟩ neq (b m q) (c q)
    (Or.inr (Or.inl ⟨rfl,rfl⟩))).2 (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem around (p : 3 ≤ m) {sign : Tri → Bool}
    (ok : Consistent m sign) (v : j < 2*m) :
    sign (first m (false,j)) = sign (first m (false,succ (2*m) j)) := by
  have v' : succ (2*m) j < 2*m := succ_valid (by omega) _
  have neq : (second m (false,j)).face ≠ (first m (false,succ (2*m) j)).face := by
    intro eq
    have hit : (second m (false,j)).face (C j) := Or.inr (Or.inr rfl)
    rw [eq] at hit
    simp [Tri.face,first,triple,a,b,c,(succ_ne (n := 2*m) (by omega) j).symm] at hit
  refine (across p ok (q := (false,j)) v).trans ?_
  apply (ok _ _ ⟨(false,j),v,Or.inr rfl⟩ ⟨(false,succ (2*m) j),v',Or.inl rfl⟩
    neq (A (succ m (sheet m j))) (C (succ (2*m) j)) (Or.inl ⟨rfl,rfl⟩)).2
  exact Or.inr (Or.inr ⟨rfl,congrArg A (sheet_succ v).symm⟩)

theorem no_orientation (p : 3 ≤ m) (sign : Tri → Bool) : ¬ Consistent m sign := by
  intro ok
  have march (j : Nat) (limit : j ≤ m) :
      sign (first m (false,0)) = sign (first m (false,j)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have next := around p ok (j := j) (by omega)
      rw [show succ (2*m) j = j+1 from if_pos (by omega)] at next
      exact (ih (by omega)).trans next
  have neq : (first m (false,0)).face ≠ (first m (false,m)).face := by
    intro eq
    have hit : (first m (false,0)).face (C 0) := Or.inr (Or.inr rfl)
    rw [eq] at hit
    simp [Tri.face,first,triple,a,b,c,show 0 ≠ m by omega] at hit
  have z : sheet m m = sheet m 0 := by simp [sheet,show 0 < m by omega]
  have q : valid m (false,0) := show 0 < 2*m by omega
  have r : valid m (false,m) := show m < 2*m by omega
  have hit := ok _ _ ⟨_,q,Or.inl rfl⟩ ⟨_,r,Or.inl rfl⟩ neq
    (A (sheet m 0)) (A (succ m (sheet m 0))) (Or.inl ⟨rfl,rfl⟩)
  exact hit.1 (Or.inl ⟨congrArg A z.symm,congrArg (fun x => A (succ m x)) z.symm⟩)
    (march m (by omega))

/-! Direct check in five coordinates. Multiply every displayed vertex
    in the note by four, after removing the sector shear. Scale the
    small polygon by m to center it without division. The tile has an
    arbitrary translation (u₀,v₀). Each side test is homogeneous in the
    five coordinate numerators and the sum of the weights. -/
structure Side where
  x : Int
  y : Int
  k : Int

def side (n : Nat) (P : Nat → Int) (i : Nat) : Side :=
  let u := P i
  let v := P (succ n i)
  ⟨v*v-u*u,u-v,u*(v*v)-v*(u*u)⟩

def dot (N : Side) (x y : Int) := N.x*x + N.y*y

theorem chord (P : Nat → Int) (m i t : Nat) :
    (side m P i).k - dot (side m P i) (P t) (P t*P t) = raw m P i t := by
  unfold side dot raw crossGap
  dsimp only
  omega

def total (P : Nat → Int) : List Nat → Int
  | [] => 0
  | t::l => P t + total P l

theorem centroid_gap (sm : Ordered m P) (a : i < m) (l : List Nat)
    (ok : ∀ t ∈ l, t < m) :
    (sum (fun t => (raw m P i t).toNat) l : Int) =
      l.length * (side m P i).k -
      dot (side m P i) (total P l) (total (fun t => P t*P t) l) := by
  induction l with
  | nil => simp [sum,total,dot]
  | cons t l ih =>
    have at_t := (raw_exact sm a (ok t (by simp))).1
    specialize ih (fun t h => ok _ (List.mem_cons_of_mem _ h))
    simp only [sum,total,List.length_cons,Int.ofNat_add,
      Int.toNat_of_nonneg at_t,ih]
    simp only [← chord P m i t,dot,Int.ofNat_succ,
      Int.add_mul,Int.mul_add,Int.one_mul]
    omega

def sx (m : Nat) (P : Nat → Int) (t : Nat) :=
  (m : Int)*P t - total P (List.range m)
def sy (m : Nat) (P : Nat → Int) (t : Nat) :=
  (m : Int)*(P t*P t) - total (fun t => P t*P t) (List.range m)

theorem small_gap (sm : Ordered m P) (a : i < m) (z : t < m) :
    (centre m P i : Int) - dot (side m P i) (sx m P t) (sy m P t) =
      ↑(m * (raw m P i t).toNat) := by
  have at_t := (raw_exact sm a z).1
  unfold centre
  rw [centroid_gap sm a _ (fun _ ht => List.mem_range.mp ht),List.length_range,
    Int.ofNat_mul,Int.toNat_of_nonneg at_t,← chord]
  simp only [sx,sy,dot,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def shifted (N : Side) (u v : Int) := N.k - dot N u v

theorem tile_gap (lg : Ordered n Q) (b : j < n) (z : t < n) (u v : Int) :
    shifted (side n Q j) u v - dot (side n Q j) (Q t-u) (Q t*Q t-v) =
      ↑(raw n Q j t).toNat := by
  rw [Int.toNat_of_nonneg (raw_exact lg b z).1,← chord]
  simp only [shifted,dot,Int.mul_sub]
  omega

structure Point where
  x : Int
  y : Int
  u : Int
  v : Int
  h : Int
  weight : Int

def vertex (m : Nat) (P Q : Nat → Int) (u v : Int) : V → Point
  | A t => ⟨4*sx m P t,4*sy m P t,0,0,0,1⟩
  | C t => ⟨3*sx m P (sheet m t),3*sy m P (sheet m t),
      2*(Q t-u),2*(Q t*Q t-v),2,1⟩
  | B t => ⟨0,0,4*(Q t-u),4*(Q t*Q t-v),4,1⟩

def test (S T : Side) (K H : Int) (hi : Bool) (z : Point) :=
  (if hi then 12*z.weight - 3*z.h else 8*z.weight-z.h)*K -
    2*dot S z.x z.y + (z.h*H - dot T z.u z.v)

def observation (m : Nat) (P Q : Nat → Int) (u v : Int) (hi : Bool) (i j : Nat) :=
  test (side m P i) (side (2*m) Q j) (centre m P i)
    (shifted (side (2*m) Q j) u v) hi

theorem dot_scaled (S : Side) (k x y : Int) : dot S (k*x) (k*y) = k * dot S x y := by
  simp only [dot,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem vertex_test (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) (hi : Bool) (a : i < m) (b : j < 2*m) {r : V} (ok : Well m r) :
    observation m P Q u v hi i j (vertex m P Q u v r) =
      2 * (cost m P Q hi i j r : Int) := by
  unfold observation test
  cases r with
  | A t =>
    have e := small_gap sm a (t := t) ok
    have z : dot (side (2*m) Q j) 0 0 = 0 := by simp [dot]
    cases hi <;> simp only [vertex,cost,dot_scaled,z,Bool.false_eq_true,
      if_false,if_true,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_zero,
      Int.zero_mul,Int.mul_one] <;> omega
  | C t =>
    have e := small_gap sm a (sheet_valid (m := m) (j := t) ok)
    have f := tile_gap lg b (t := t) ok u v
    cases hi <;> simp only [vertex,cost,dot_scaled,Bool.false_eq_true,if_false,
      if_true,Int.ofNat_add,Int.ofNat_mul,Int.mul_one] <;> omega
  | B t =>
    have f := tile_gap lg b (t := t) ok u v
    have z : dot (side m P i) 0 0 = 0 := by simp [dot]
    cases hi <;> simp only [vertex,cost,dot_scaled,z,Bool.false_eq_true,
      if_false,if_true,Int.ofNat_add,Int.ofNat_mul,Int.ofNat_zero,
      Int.mul_one] <;> omega

def insert (k : Int) (z p : Point) : Point :=
  ⟨k*z.x+p.x,k*z.y+p.y,k*z.u+p.u,k*z.v+p.v,k*z.h+p.h,k*z.weight+p.weight⟩

theorem linear (S T : Side) (K H k : Int) (hi : Bool) (z p : Point) :
    test S T K H hi (insert k z p) = k * test S T K H hi z + test S T K H hi p := by
  cases hi <;>
    simp only [test,insert,dot,Bool.false_eq_true,if_false,if_true,
      Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

def combine (f : V → Point) : List (V × Nat) → Point
  | [] => ⟨0,0,0,0,0,0⟩
  | (z,k)::l => insert k (f z) (combine f l)

theorem weighted_test (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) (hi : Bool) (a : i < m) (b : j < 2*m)
    {l : List (V × Nat)} (ok : Sub (support l) (Well m)) :
    observation m P Q u v hi i j (combine (vertex m P Q u v) l) =
      2 * (mass (cost m P Q hi i j) l : Int) := by
  induction l with
  | nil => cases hi <;> simp [combine,observation,test,mass,dot]
  | cons row l ih =>
    rcases row with ⟨z,k⟩
    have tail : Sub (support l) (Well m) := by
      rintro t ⟨n,mem,h⟩
      exact ok t ⟨n,List.mem_cons_of_mem _ mem,h⟩
    unfold observation at ih ⊢
    rw [combine,linear,ih tail,mass,Int.ofNat_add,Int.ofNat_mul]
    by_cases e : k = 0
    · simp [e]
    have valid := ok z ⟨k,by simp,by omega⟩
    have h := vertex_test sm lg u v hi a b valid
    unfold observation at h
    rw [h]
    simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- A pair of supporting tests vanishes on the weighted coordinates
    exactly when every positive label lies in one of the listed cells.
    Weights can have repetitions and zeros. For a convex combination
    divide nonzero total mass out of the homogeneous equations. -/
theorem geometric_core (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) {l : List (V × Nat)} (ok : Sub (support l) (Well m)) :
    (∃ hi i j, i < m ∧ j < 2*m ∧
      observation m P Q u v hi i j (combine (vertex m P Q u v) l) = 0) ↔
      Hull m (support l) := by
  rw [← saturation_iff p sm lg ok]
  constructor
  · rintro ⟨hi,i,j,a,b,h⟩
    rw [weighted_test sm lg u v hi a b ok] at h
    exact ⟨hi,i,j,a,b,by omega⟩
  · rintro ⟨hi,i,j,a,b,h⟩
    exact ⟨hi,i,j,a,b,by rw [weighted_test sm lg u v hi a b ok,h]; rfl⟩

/-- The test aligned with a given cell vanishes exactly on its faces.
    Hence another expression for the same point cannot introduce any
    vertex outside that cell. -/
theorem cell_test (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q) (u v : Int)
    {q : Idx} (vq : valid m q) {l : List (V × Nat)} (ok : Sub (support l) (Well m)) :
    observation m P Q u v q.1 (sheet m q.2) q.2 (combine (vertex m P Q u v) l) = 0 ↔
      Sub (support l) (cell m q) := by
  have sm' := sheet_valid (m := m) (j := q.2) vq
  rw [weighted_test sm lg u v q.1 sm' vq ok]
  have cancel (n : Nat) : 2 * (n : Int) = 0 ↔ n = 0 := by omega
  rw [cancel,mass_zero,← joint_cell q.1 (m := m) (j := q.2) vq]
  exact ⟨fun h z h' => (cost_zero p sm lg q.1 sm' vq (ok z h')).mp (h z h'),
    fun h z h' => (cost_zero p sm lg q.1 sm' vq (ok z h')).mpr (h z h')⟩

theorem same_cell (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    {u v : Int} {q : Idx} (vq : valid m q) {l t : List (V × Nat)}
    (ok : Sub (support l) (Well m)) (ot : Sub (support t) (Well m))
    (eq : combine (vertex m P Q u v) l = combine (vertex m P Q u v) t) :
    Sub (support l) (cell m q) ↔ Sub (support t) (cell m q) := by
  rw [← cell_test p sm lg u v vq ok,← cell_test p sm lg u v vq ot,eq]

theorem other_diagonal (p : 3 ≤ m) {r q : Idx} (x : valid m r) (y : valid m q)
    (left : cell m r (b m q)) (right : cell m r (c q)) : r = q := by
  rcases r with ⟨u,i⟩
  rcases q with ⟨v,j⟩
  change i < 2*m at x
  change j < 2*m at y
  cases v with
  | false =>
    change u = false ∧ Edge m (sheet m i) (succ m (sheet m j)) at left
    change Edge (2*m) i j at right
    apply Prod.ext left.1
    rcases right with rfl|e
    · rfl
    · have h : sheet m j = succ m (sheet m i) := by rw [e,sheet_succ x]
      have eq := aligned p (sheet_valid x) (sheet_valid y) (Or.inr h) left.2
      exact False.elim (succ_ne (n := m) (by omega) _ (h.symm.trans eq.symm))
  | true =>
    change u = true ∧ Edge (2*m) i j at right
    exact Prod.ext right.1 (aligned (by omega) x y right.2 left)

theorem shared_edge (p : 3 ≤ m) {r q : Idx} (x : valid m r) (y : valid m q)
    (diff : r ≠ q) {s : Face} (sr : Sub s (cell m r)) (sq : Sub s (cell m q)) :
    Sub s (pair (a m q) (b m q)) ∨ Sub s (pair (a m q) (c q)) ∨
    Sub s (pair (b m q) (d m q)) ∨ Sub s (pair (c q) (d m q)) := by
  have noAD : s (a m q) → s (d m q) → False :=
    fun ha hd => diff (private_diagonal p x y (sr _ ha) (sr _ hd))
  have noBC : s (b m q) → s (c q) → False :=
    fun hb hc => diff (other_diagonal p x y (sr _ hb) (sr _ hc))
  rw [corners] at sq
  by_cases a0 : s (a m q) <;> by_cases b0 : s (b m q)
  · refine Or.inl ?_
    intro t ht
    rcases sq t ht with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (noBC b0 (h ▸ ht))
    · exact False.elim (noAD a0 (h ▸ ht))
  · refine Or.inr (Or.inl ?_)
    intro t ht
    rcases sq t ht with h|h|h|h
    · exact Or.inl h
    · exact False.elim (b0 (h ▸ ht))
    · exact Or.inr h
    · exact False.elim (noAD a0 (h ▸ ht))
  · refine Or.inr (Or.inr (Or.inl ?_))
    intro t ht
    rcases sq t ht with h|h|h|h
    · exact False.elim (a0 (h ▸ ht))
    · exact Or.inl h
    · exact False.elim (noBC b0 (h ▸ ht))
    · exact Or.inr h
  · refine Or.inr (Or.inr (Or.inr ?_))
    intro t ht
    rcases sq t ht with h|h|h|h
    · exact False.elim (a0 (h ▸ ht))
    · exact False.elim (b0 (h ▸ ht))
    · exact Or.inl h
    · exact Or.inr h

/-- Geometric intersection test in cleared coordinates. If two weighted
    expressions supported in different cells agree, both are supported
    on a common face with at most two labels. -/
theorem intersection (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    {u v : Int} {q r : Idx} (vq : valid m q) (vr : valid m r) (diff : r ≠ q)
    {l t : List (V × Nat)} (ok : Sub (support l) (Well m))
    (ot : Sub (support t) (Well m))
    (eq : combine (vertex m P Q u v) l = combine (vertex m P Q u v) t)
    (left : Sub (support l) (cell m q)) (right : Sub (support t) (cell m r)) :
    ∃ x y, Sub (support l) (pair x y) ∧ Sub (support t) (pair x y) := by
  let s : Face := fun z => support l z ∨ support t z
  have sq : Sub s (cell m q) :=
    fun z h => h.elim (left z) (((same_cell p sm lg vq ok ot eq).mp left) z)
  have sr : Sub s (cell m r) :=
    fun z h => h.elim (((same_cell p sm lg vr ok ot eq).mpr right) z) (right z)
  have give (x y : V) (inc : Sub s (pair x y)) :
      Sub (support l) (pair x y) ∧ Sub (support t) (pair x y) :=
    ⟨fun z h => inc z (Or.inl h),fun z h => inc z (Or.inr h)⟩
  rcases shared_edge p vr vq diff sr sq with h|h|h|h <;> exact ⟨_,_,give _ _ h⟩

def gaugeGap (m : Nat) (P : Nat → Int) (hi : Bool) (i : Nat) :=
  test (side m P i) ⟨0,0,0⟩ (centre m P i) 0 hi

def tileGap (n : Nat) (Q : Nat → Int) (u v : Int) (j : Nat) :=
  test ⟨0,0,0⟩ (side n Q j) 0 (shifted (side n Q j) u v) false

theorem test_sum (m : Nat) (P Q : Nat → Int) (u v : Int) (hi : Bool)
    (i j : Nat) (z : Point) :
    observation m P Q u v hi i j z = gaugeGap m P hi i z + tileGap (2*m) Q u v j z := by
  simp [observation,gaugeGap,tileGap,test,dot]

theorem vertex_nonneg (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) (hi : Bool) (a : i < m) (b : j < 2*m) {r : V} (ok : Well m r) :
    0 ≤ gaugeGap m P hi i (vertex m P Q u v r) ∧
    0 ≤ tileGap (2*m) Q u v j (vertex m P Q u v r) := by
  have empty (S : Side) : dot S 0 0 = 0 := by simp [dot]
  have zero (x y : Int) : dot ⟨0,0,0⟩ x y = 0 := by simp [dot]
  cases r with
  | A t =>
    have e := small_gap sm a (t := t) ok
    cases hi <;> simp only [vertex,gaugeGap,tileGap,test,dot_scaled,zero,empty,
      Bool.false_eq_true,if_false,if_true,Int.zero_mul,Int.mul_zero,Int.mul_one] <;> omega
  | C t =>
    have e := small_gap sm a (sheet_valid (m := m) (j := t) ok)
    have f := tile_gap lg b (t := t) ok u v
    cases hi <;> simp only [vertex,gaugeGap,tileGap,test,dot_scaled,zero,empty,
      Bool.false_eq_true,if_false,if_true,Int.zero_mul,Int.mul_zero,Int.mul_one] <;> omega
  | B t =>
    have f := tile_gap lg b (t := t) ok u v
    cases hi <;> simp only [vertex,gaugeGap,tileGap,test,dot_scaled,zero,empty,
      Bool.false_eq_true,if_false,if_true,Int.zero_mul,Int.mul_zero,Int.mul_one] <;> omega

theorem combine_nonneg {S T : Side} {K H : Int} {hi : Bool} {f : V → Point}
    {l : List (V × Nat)} (pos : ∀ z, support l z → 0 ≤ test S T K H hi (f z)) :
    0 ≤ test S T K H hi (combine f l) := by
  induction l with
  | nil => cases hi <;> simp [combine,test,dot]
  | cons row l ih =>
    rcases row with ⟨z,k⟩
    have tail : ∀ t, support l t → 0 ≤ test S T K H hi (f t) := by
      rintro t ⟨n,mem,h⟩
      exact pos t ⟨n,List.mem_cons_of_mem _ mem,h⟩
    rw [combine,linear]
    specialize ih tail
    by_cases e : k = 0
    · simpa [e] using ih
    have now := Int.mul_nonneg (show (0 : Int) ≤ ↑k by omega) (pos z ⟨k,by simp,by omega⟩)
    omega

theorem both_tests (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) {l : List (V × Nat)} (ok : Sub (support l) (Well m)) :
    (∃ hi i j, i < m ∧ j < 2*m ∧
      gaugeGap m P hi i (combine (vertex m P Q u v) l) = 0 ∧
      tileGap (2*m) Q u v j (combine (vertex m P Q u v) l) = 0) ↔ Hull m (support l) := by
  rw [← geometric_core p sm lg u v ok]
  constructor
  · rintro ⟨hi,i,j,a,b,x,y⟩
    exact ⟨hi,i,j,a,b,by rw [test_sum,x,y]; rfl⟩
  · rintro ⟨hi,i,j,a,b,h⟩
    rw [test_sum] at h
    have ab := fun z hz => vertex_nonneg sm lg u v hi a b (ok z hz)
    have x : 0 ≤ gaugeGap m P hi i (combine (vertex m P Q u v) l) :=
      combine_nonneg (fun z hz => (ab z hz).1)
    have y : 0 ≤ tileGap (2*m) Q u v j (combine (vertex m P Q u v) l) :=
      combine_nonneg (fun z hz => (ab z hz).2)
    exact ⟨hi,i,j,a,b,by omega,by omega⟩

/-! A minor certifies nondegeneracy. Opposite edges lie at distinct
    heights. Their projections to the x,u plane are independent. -/
def Transverse (p q r s : Point) :=
  p.h = q.h ∧ r.h = s.h ∧ p.h ≠ r.h ∧
  (p.x-q.x)*(r.u-s.u) ≠ (p.u-q.u)*(r.x-s.x)

theorem separate (order : Ordered n P) (p : 2 ≤ n) (ok : j < n) :
    P j ≠ P (succ n j) := by
  have v := succ_valid (n := n) (by omega) j
  have ne := succ_ne p j
  by_cases e : j < succ n j
  · have := order _ _ e v
    omega
  · have := order (succ n j) j (by omega) ok
    omega

theorem x_separate (order : Ordered m P) (p : 2 ≤ m) (ok : j < m) :
    sx m P j ≠ sx m P (succ m j) := by
  unfold sx
  intro h
  exact separate order p ok
    (Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) (by omega))

theorem transverse (p : 3 ≤ m) (sm : Ordered m P) (lg : Ordered (2*m) Q)
    (u v : Int) {q : Idx} (ok : valid m q) :
    let f := vertex m P Q u v
    Transverse (f (a m q)) (f (b m q)) (f (c q)) (f (d m q)) := by
  rcases q with ⟨hi,j⟩
  change j < 2*m at ok
  have xx := x_separate sm (by omega) (sheet_valid ok)
  have uu := separate lg (by omega) ok
  cases hi <;>
    simp only [Transverse,a,b,c,d,Bool.false_eq_true,if_false,if_true,
      vertex,sheet_succ ok,Int.sub_self,Int.zero_mul,Int.mul_zero] <;>
    refine ⟨True.intro,True.intro,by omega,Int.mul_ne_zero (by omega) (by omega)⟩

end SurfaceCore
