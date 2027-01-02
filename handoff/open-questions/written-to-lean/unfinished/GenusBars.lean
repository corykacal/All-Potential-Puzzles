-- WORK IN PROGRESS: 0 sorry left
-- Open: connectedness, the number of studs and the final theorem.
import Lean
import PairGates

namespace GenusBars
open PairGates

variable {n : Nat}

/-- A pose of `n` bars. Bar `i` stands at place `p i`. -/
abbrev Pose (n : Nat) := Fin n → Nat

/-- The pose with bar `i` one place further and all other bars at rest. -/
def up (i : Fin n) (p : Pose n) : Pose n := fun j => if j = i then p j + 1 else p j

/-- An edge `(q,i)` runs from the pose `q` to the pose `up i q`. -/
abbrev Edge (n : Nat) := Pose n × Fin n

/-- A square `(q,i,j)` with `i < j` has the four poses in which bars `i` and `j` stand at `q`
or one place further. -/
abbrev Square (n : Nat) := Pose n × Fin n × Fin n

/-- The two ends of an edge. -/
def ends (e : Edge n) : List (Pose n) := [e.1, up e.2 e.1]

/-- The four corners of a square. -/
def corners (s : Square n) : List (Pose n) :=
  [s.1, up s.2.1 s.1, up s.2.2 s.1, up s.2.2 (up s.2.1 s.1)]

/-- The four sides of a square. The number says if a walk once around the square, first along
the first bar, passes the side upward (1) or downward (-1). -/
def sides (s : Square n) : List (Edge n × Int) :=
  [((s.1,s.2.1),1), ((up s.2.1 s.1,s.2.2),1), ((up s.2.2 s.1,s.2.1),-1), ((s.1,s.2.2),-1)]

def Side (e : Edge n) (s : Square n) : Prop := ∃ x, (e,x) ∈ sides s

/-- The edge is in the space of poses: both ends are legal. -/
def IsEdge (M : Machine (Fin n)) (e : Edge n) : Prop := M.Legal e.1 ∧ M.Legal (up e.2 e.1)

/-- The square is in the space of poses: all four corners are legal. -/
def IsSquare (M : Machine (Fin n)) (s : Square n) : Prop :=
  s.2.1 < s.2.2 ∧ M.Legal s.1 ∧ M.Legal (up s.2.1 s.1) ∧ M.Legal (up s.2.2 s.1) ∧
    M.Legal (up s.2.2 (up s.2.1 s.1))

/-- The cube on `q` in the directions `i < j < k` is in the space of poses. -/
def IsCube (M : Machine (Fin n)) (q : Pose n) (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ M.Legal q ∧ M.Legal (up i q) ∧ M.Legal (up j q) ∧ M.Legal (up j (up i q)) ∧
    M.Legal (up k q) ∧ M.Legal (up k (up i q)) ∧ M.Legal (up k (up j q)) ∧
    M.Legal (up k (up j (up i q)))

/-- The edges and squares at the pose `p` form one closed ring. The list `L` holds every edge that
ends at `p` once and every square with corner `p` once, and the square in entry `k` lies between
the edges in entry `k` and in the entry after it, where the first entry follows the last. -/
structure Around (M : Machine (Fin n)) (p : Pose n) (L : List (Edge n × Square n)) : Prop where
  edges_once : (L.map (·.1)).Nodup
  squares_once : (L.map (·.2)).Nodup
  edges : ∀ e, e ∈ L.map (·.1) ↔ IsEdge M e ∧ p ∈ ends e
  squares : ∀ s, s ∈ L.map (·.2) ↔ IsSquare M s ∧ p ∈ corners s
  long : 3 ≤ L.length
  ring : ∀ k (h : k < L.length), Side L[k].1 L[k].2 ∧
    Side (L[(k+1) % L.length]'(Nat.mod_lt _ (by omega))).1 L[k].2

/-- The space of poses, filled with all squares and cubes whose corners are all legal, is a
closed connected surface. -/
structure ClosedSurface (M : Machine (Fin n)) : Prop where
  start : ∃ p, M.Legal p
  joined : ∀ p q, M.Legal p → M.Legal q → Steps M p q
  flat : ∀ p i j k, ¬ IsCube M p i j k
  two : ∀ e, IsEdge M e → ∃ s t, s ≠ t ∧ ∀ u, (IsSquare M u ∧ Side e u) ↔ (u = s ∨ u = t)
  ring : ∀ p, M.Legal p → ∃ L, Around M p L

/-- `sign` turns every square one way or the other so that the two squares at each edge pass it in
opposite directions. -/
structure Oriented (M : Machine (Fin n)) (sign : Square n → Int) : Prop where
  unit : ∀ s, IsSquare M s → sign s = 1 ∨ sign s = -1
  cancel : ∀ e s t x y, IsSquare M s → IsSquare M t → s ≠ t → (e,x) ∈ sides s → (e,y) ∈ sides t →
    sign s * x + sign t * y = 0

/-- Exactly `n` things have the property `P`: a list without repetition holds them all. -/
def Count {X : Type} (P : X → Prop) (n : Nat) : Prop :=
  ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = n

/-- The number of poses minus the number of edges plus the number of squares is `x`. -/
def Euler (M : Machine (Fin n)) (x : Int) : Prop :=
  ∃ V E F : Nat, Count M.Legal V ∧ Count (IsEdge M) E ∧ Count (IsSquare M) F ∧
    (V : Int) - E + F = x

/-! ## Steps from a pose -/

/-- Bar `i` one place back. -/
def dn (i : Fin n) (p : Pose n) : Pose n := fun j => if j = i then p j - 1 else p j

/-- A bar and a direction, `true` for up. -/
abbrev Dir (n : Nat) := Fin n × Bool

def go (p : Pose n) (s : Dir n) : Pose n := if s.2 then up s.1 p else dn s.1 p
def low (p : Pose n) (s : Dir n) : Pose n := if s.2 then p else dn s.1 p
def Fits (p : Pose n) (s : Dir n) : Prop := s.2 = true ∨ 0 < p s.1
def edgeOf (p : Pose n) (s : Dir n) : Edge n := (low p s, s.1)
def sq (p : Pose n) (s t : Dir n) : Square n :=
  if s.1 < t.1 then (low (low p s) t, s.1, t.1) else (low (low p s) t, t.1, s.1)

def V (M : Machine (Fin n)) (p : Pose n) (s : Dir n) : Prop := Fits p s ∧ M.Legal (go p s)
def W (M : Machine (Fin n)) (p : Pose n) (s t : Dir n) : Prop :=
  V M p s ∧ V M p t ∧ M.Legal (go (go p s) t)

variable {p q : Pose n} {i j : Fin n} {s t : Dir n} {M : Machine (Fin n)}

theorem up_at : up i p i = p i + 1 := by simp [up]
theorem up_off (h : j ≠ i) : up i p j = p j := by simp [up,h]
theorem dn_at : dn i p i = p i - 1 := by simp [dn]
theorem dn_off (h : j ≠ i) : dn i p j = p j := by simp [dn,h]

theorem up_dn (h : 0 < p i) : up i (dn i p) = p := by
  funext j
  by_cases e : j = i
  · subst e; rw [up_at,dn_at]; omega
  · rw [up_off e,dn_off e]

theorem dn_up : dn i (up i p) = p := by
  funext j
  by_cases e : j = i
  · subst e; rw [dn_at,up_at]; omega
  · rw [dn_off e,up_off e]

theorem up_up : up i (up j p) = up j (up i p) := by
  funext k
  by_cases e : k = i <;> by_cases f : k = j <;> simp [up,e,f] <;> split <;> simp_all

theorem up_dn_off (h : i ≠ j) : up i (dn j p) = dn j (up i p) := by
  funext k
  by_cases e : k = i <;> by_cases f : k = j <;> simp_all [up,dn]

theorem dn_dn : dn i (dn j p) = dn j (dn i p) := by
  funext k
  by_cases e : k = i <;> by_cases f : k = j <;> simp_all [dn]

theorem low_low : low (low p s) t = low (low p t) s := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  cases x <;> cases y <;> simp [low,dn_dn]

theorem sq_swap (h : s.1 ≠ t.1) : sq p s t = sq p t s := by
  unfold sq
  by_cases a : s.1 < t.1
  · have : ¬ t.1 < s.1 := by omega
    rw [if_pos a,if_neg this,low_low]
  · have : t.1 < s.1 := by omega
    rw [if_neg a,if_pos this,low_low]

theorem edgeOf_inj (a : Fits p s) (b : Fits p t) (h : edgeOf p s = edgeOf p t) : s = t := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  simp only [edgeOf,Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  have k := congrFun h i
  clear h
  cases x <;> cases y <;> simp [Fits,low,dn] at a b k ⊢ <;> omega

theorem edge_at (lp : M.Legal p) {e : Edge n} :
    (IsEdge M e ∧ p ∈ ends e) ↔ ∃ s, V M p s ∧ e = edgeOf p s := by
  obtain ⟨q,i⟩ := e
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    simp only [ends,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨(i,true),⟨Or.inl rfl,b⟩,rfl⟩
    · refine ⟨(i,false),⟨Or.inr (by show 0 < up i q i; rw [up_at]; omega),?_⟩,?_⟩
      · show M.Legal (dn i (up i q)); rw [dn_up]; exact a
      · show _ = (dn i (up i q),i); rw [dn_up]
  · rintro ⟨⟨j,x⟩,⟨f,l⟩,h⟩
    cases x with
    | true => cases h; exact ⟨⟨lp,l⟩,List.mem_cons_self _ _⟩
    | false =>
      cases h
      have f : 0 < p j := f.resolve_left (by simp)
      refine ⟨⟨l,?_⟩,?_⟩
      · show M.Legal (up j (dn j p)); rw [up_dn f]; exact lp
      · show p ∈ [dn j p,up j (dn j p)]; rw [up_dn f]; simp

theorem square_at (lp : M.Legal p) {u : Square n} :
    (IsSquare M u ∧ p ∈ corners u) ↔ ∃ s t, s.1 < t.1 ∧ W M p s t ∧ u = sq p s t := by
  obtain ⟨q,i,j⟩ := u
  constructor
  · rintro ⟨⟨o,a,b,c,d⟩,h⟩
    have o : i < j := o
    have ne : i ≠ j := by omega
    have ne' : j ≠ i := by omega
    simp only [corners,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨(i,true),(j,true),o,⟨⟨Or.inl rfl,b⟩,⟨Or.inl rfl,c⟩,d⟩,by simp [sq,o,low]⟩
    · refine ⟨(i,false),(j,true),o,⟨⟨Or.inr ?_,?_⟩,⟨Or.inl rfl,d⟩,?_⟩,?_⟩
      · show 0 < up i q i; rw [up_at]; omega
      · show M.Legal (dn i (up i q)); rw [dn_up]; exact a
      · show M.Legal (up j (dn i (up i q))); rw [dn_up]; exact c
      · simp [sq,o,low,dn_up]
    · refine ⟨(i,true),(j,false),o,⟨⟨Or.inl rfl,?_⟩,⟨Or.inr ?_,?_⟩,?_⟩,?_⟩
      · show M.Legal (up i (up j q)); rw [up_up]; exact d
      · show 0 < up j q j; rw [up_at]; omega
      · show M.Legal (dn j (up j q)); rw [dn_up]; exact a
      · show M.Legal (dn j (up i (up j q))); rw [up_up,dn_up]; exact b
      · simp [sq,o,low,dn_up]
    · have e : up j (up i q) = up i (up j q) := up_up
      refine ⟨(i,false),(j,false),o,⟨⟨Or.inr ?_,?_⟩,⟨Or.inr ?_,?_⟩,?_⟩,?_⟩
      · show 0 < up j (up i q) i; rw [up_off ne,up_at]; omega
      · show M.Legal (dn i (up j (up i q))); rw [e,dn_up]; exact c
      · show 0 < up j (up i q) j; rw [up_at]; omega
      · show M.Legal (dn j (up j (up i q))); rw [dn_up]; exact b
      · show M.Legal (dn j (dn i (up j (up i q)))); rw [e,dn_up,dn_up]; exact a
      · simp [sq,o,low,dn_dn,dn_up]
  · rintro ⟨⟨a,x⟩,⟨b,y⟩,o,⟨⟨f,l⟩,⟨f',l'⟩,k⟩,h⟩
    have o : a < b := o
    simp only [sq,o,if_true] at h
    cases h
    have o : i < j := o
    have ne : i ≠ j := by omega
    have ne' : j ≠ i := by omega
    cases x <;> cases y <;> simp only [Fits,go,low,if_true,if_false,Bool.false_eq_true,
      false_or,true_or] at f f' l l' k ⊢
    · have g : 0 < dn i p j := by rw [dn_off ne']; exact f'
      have g' : up i (dn j (dn i p)) = dn j p := by rw [dn_dn,up_dn]; rw [dn_off ne]; exact f
      refine ⟨⟨o,k,?_,?_,?_⟩,?_⟩
      · show M.Legal (up i (dn j (dn i p))); rw [g']; exact l'
      · show M.Legal (up j (dn j (dn i p))); rw [up_dn g]; exact l
      · show M.Legal (up j (up i (dn j (dn i p)))); rw [g',up_dn f']; exact lp
      · simp only [corners]; rw [g',up_dn f']; simp
    · refine ⟨⟨o,l,?_,k,?_⟩,?_⟩
      · show M.Legal (up i (dn i p)); rw [up_dn f]; exact lp
      · show M.Legal (up j (up i (dn i p))); rw [up_dn f]; exact l'
      · simp only [corners]; rw [up_dn f]; simp
    · refine ⟨⟨o,l',?_,?_,?_⟩,?_⟩
      · show M.Legal (up i (dn j p)); rw [up_dn_off ne]; exact k
      · show M.Legal (up j (dn j p)); rw [up_dn f']; exact lp
      · show M.Legal (up j (up i (dn j p))); rw [up_up,up_dn f']; exact l
      · simp only [corners]; rw [up_dn f']; simp
    · exact ⟨⟨o,lp,l,l',k⟩,by simp [corners]⟩

theorem sq_inj {s' t' : Dir n} (o : s.1 < t.1) (o' : s'.1 < t'.1) (f : Fits p s) (g : Fits p t)
    (f' : Fits p s') (g' : Fits p t') (h : sq p s t = sq p s' t') : s = s' ∧ t = t' := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  obtain ⟨i',x'⟩ := s'
  obtain ⟨j',y'⟩ := t'
  simp only [sq] at o o' h
  simp only [o,o',if_true,Prod.mk.injEq] at h
  obtain ⟨h,rfl,rfl⟩ := h
  have ne : i ≠ j := by omega
  have ne' : j ≠ i := by omega
  have a := congrFun h i
  have b := congrFun h j
  clear h
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    simp [Fits,low,dn,ne,ne'] at f g f' g' a b ⊢ <;> omega

/-! ## A ring of steps gives a ring of edges and squares -/

def srt (x : Dir n × Dir n) : Dir n × Dir n := if x.1.1 < x.2.1 then x else (x.2,x.1)

/-- The same ring, written with steps. Every entry is a step together with the next one. -/
structure Cycle (v : Dir n → Prop) (w : Dir n → Dir n → Prop) (R : List (Dir n × Dir n)) :
    Prop where
  once : (R.map (·.1)).Nodup
  twice : (R.map srt).Nodup
  all : ∀ s, s ∈ R.map (·.1) ↔ v s
  pairs : ∀ s t, s.1 < t.1 → ((s,t) ∈ R.map srt ↔ w s t)
  long : 3 ≤ R.length
  ring : ∀ k (h : k < R.length), R[k].1.1 ≠ R[k].2.1 ∧
    (R[(k+1) % R.length]'(Nat.mod_lt _ (by omega))).1 = R[k].2

theorem sq_srt {x : Dir n × Dir n} (h : x.1.1 ≠ x.2.1) :
    sq p (srt x).1 (srt x).2 = sq p x.1 x.2 := by
  unfold srt
  split
  · rfl
  · exact sq_swap (Ne.symm h)

theorem side_sq (f : Fits p s) (g : Fits p t) (ne : s.1 ≠ t.1) :
    (edgeOf p s, if (s.1 < t.1) = (t.2 = true) then (1 : Int) else -1) ∈ sides (sq p s t) := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  have ne : i ≠ j := ne
  have ne' : j ≠ i := Ne.symm ne
  by_cases o : i < j
  · have o' : ¬ j < i := by omega
    cases x <;> cases y <;>
      simp_all [Fits,sq,sides,low,edgeOf,up_dn,dn_off,dn_dn]
    rw [dn_dn,up_dn]
    rw [dn_off ne']; exact g
  · have o' : j < i := by omega
    have e : sq p (i,x) (j,y) = (low (low p (i,x)) (j,y),j,i) := if_neg o
    rw [e]
    cases x <;> cases y <;>
      simp_all [Fits,sides,low,edgeOf,up_dn,dn_off,dn_dn]
    rw [dn_dn,up_dn]
    rw [dn_off ne']; exact g
end GenusBars

namespace GenusBars
open PairGates

variable {n : Nat} {p q : Pose n} {i j : Fin n} {s t : Dir n} {M : Machine (Fin n)}

theorem nodup_map_on {X Y : Type} {f : X → Y} {l : List X}
    (h : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) (k : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at k
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      k.2⟩
    intro m
    obtain ⟨b,hb,e⟩ := List.mem_map.1 m
    have := h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self _ _) e
    exact k.1 (this ▸ hb)

theorem go_go (h : s.1 ≠ t.1) : go (go p s) t = go (go p t) s := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  have h : i ≠ j := h
  cases x <;> cases y <;> simp only [go,if_true,if_false,Bool.false_eq_true]
  · exact dn_dn
  · exact up_dn_off (Ne.symm h)
  · exact (up_dn_off h).symm
  · exact up_up

theorem W.swap (h : s.1 ≠ t.1) (a : W M p s t) : W M p t s :=
  ⟨a.2.1,a.1,go_go h ▸ a.2.2⟩

theorem around_of_cycle {R : List (Dir n × Dir n)} (lp : M.Legal p)
    (c : Cycle (V M p) (W M p) R) :
    Around M p (R.map fun x => (edgeOf p x.1,sq p x.1 x.2)) := by
  have ne : ∀ x, x ∈ R → x.1.1 ≠ x.2.1 := by
    intro x h
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.1 h
    subst e
    exact (c.ring k hk).1
  have v1 : ∀ x, x ∈ R → V M p x.1 := fun x h => (c.all _).1 (List.mem_map.2 ⟨x,h,rfl⟩)
  have v2 : ∀ x, x ∈ R → V M p x.2 := by
    intro x h
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.1 h
    subst e
    rw [← (c.ring k hk).2]
    exact v1 _ (List.getElem_mem ..)
  have s1 : ∀ x, x ∈ R → (srt x).1.1 < (srt x).2.1 := by
    intro x h
    have := ne x h
    unfold srt
    split
    · assumption
    · show x.2.1 < x.1.1; omega
  have sf : ∀ x, x ∈ R → Fits p (srt x).1 ∧ Fits p (srt x).2 := by
    intro x h
    unfold srt
    split
    · exact ⟨(v1 x h).1,(v2 x h).1⟩
    · exact ⟨(v2 x h).1,(v1 x h).1⟩
  have e1 : (R.map fun x => (edgeOf p x.1,sq p x.1 x.2)).map (·.1) =
      (R.map (·.1)).map (edgeOf p) := by simp
  have e2 : (R.map fun x => (edgeOf p x.1,sq p x.1 x.2)).map (·.2) =
      (R.map srt).map (fun y => sq p y.1 y.2) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x h => (sq_srt (ne x h)).symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [e1]
    refine nodup_map_on ?_ c.once
    intro a ha b hb h
    exact edgeOf_inj ((c.all a).1 ha).1 ((c.all b).1 hb).1 h
  · rw [e2]
    refine nodup_map_on ?_ c.twice
    intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hb
    have := sq_inj (s1 x hx) (s1 y hy) (sf x hx).1 (sf x hx).2 (sf y hy).1 (sf y hy).2 h
    exact Prod.ext this.1 this.2
  · intro e
    rw [e1,edge_at lp]
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.1 h
      exact ⟨s,(c.all s).1 hs,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact List.mem_map.2 ⟨s,(c.all s).2 hs,rfl⟩
  · intro u
    rw [e2,square_at lp]
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 h
      have o : y.1.1 < y.2.1 := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hy
        exact s1 x hx
      exact ⟨y.1,y.2,o,(c.pairs _ _ o).1 hy,rfl⟩
    · rintro ⟨s,t,o,w,rfl⟩
      exact List.mem_map.2 ⟨(s,t),(c.pairs s t o).2 w,rfl⟩
  · simpa using c.long
  · intro k h
    have hk : k < R.length := by simpa using h
    have r := c.ring k hk
    have m : R[k] ∈ R := List.getElem_mem ..
    have a := side_sq (v1 _ m).1 (v2 _ m).1 (ne _ m)
    have b := side_sq (v2 _ m).1 (v1 _ m).1 (Ne.symm (ne _ m))
    rw [sq_swap (Ne.symm (ne _ m))] at b
    simp only [List.getElem_map,List.length_map]
    rw [r.2]
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩

/-- How the square spanned at `p` by a step of bar `i` up and the step `t` passes the edge. -/
def coef (i : Fin n) (t : Dir n) : Int := if (i < t.1) = (t.2 = true) then 1 else -1

theorem side_at {e : Edge n} {u : Square n} {x : Int} (h : IsSquare M u) (k : (e,x) ∈ sides u) :
    M.Legal e.1 ∧ ∃ t, t.1 ≠ e.2 ∧ W M e.1 (e.2,true) t ∧ u = sq e.1 (e.2,true) t ∧
      x = coef e.2 t := by
  obtain ⟨q,i,j⟩ := u
  obtain ⟨o,a,b,c,d⟩ := h
  have o : i < j := o
  have ne : i ≠ j := by omega
  have ne' : j ≠ i := by omega
  have no : ¬ j < i := by omega
  simp only [sides,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨a,(j,true),ne',⟨⟨Or.inl rfl,b⟩,⟨Or.inl rfl,c⟩,d⟩,by simp [sq,o,low],by simp [coef,o]⟩
  · refine ⟨b,(i,false),ne,⟨⟨Or.inl rfl,d⟩,⟨Or.inr ?_,?_⟩,?_⟩,?_,by simp [coef,no]⟩
    · show 0 < up i q i; rw [up_at]; omega
    · show M.Legal (dn i (up i q)); rw [dn_up]; exact a
    · show M.Legal (dn i (up j (up i q))); rw [up_up,dn_up]; exact c
    · simp [sq,no,low,dn_up]
  · refine ⟨c,(j,false),ne',⟨⟨Or.inl rfl,?_⟩,⟨Or.inr ?_,?_⟩,?_⟩,?_,by simp [coef,o]⟩
    · show M.Legal (up i (up j q)); rw [up_up]; exact d
    · show 0 < up j q j; rw [up_at]; omega
    · show M.Legal (dn j (up j q)); rw [dn_up]; exact a
    · show M.Legal (dn j (up i (up j q))); rw [up_up,dn_up]; exact b
    · simp [sq,o,low,dn_up]
  · refine ⟨a,(i,true),ne,⟨⟨Or.inl rfl,c⟩,⟨Or.inl rfl,b⟩,?_⟩,by simp [sq,no,low],
      by simp [coef,no]⟩
    show M.Legal (up i (up j q)); rw [up_up]; exact d

theorem sq_legal (lp : M.Legal p) (ne : s.1 ≠ t.1) (w : W M p s t) : IsSquare M (sq p s t) := by
  by_cases o : s.1 < t.1
  · exact ((square_at lp).2 ⟨s,t,o,w,rfl⟩).1
  · have o : t.1 < s.1 := by omega
    rw [sq_swap ne]
    exact ((square_at lp).2 ⟨t,s,o,w.swap ne,rfl⟩).1

theorem sq_inj_right {t' : Dir n} (ne : s.1 ≠ t.1) (ne' : s.1 ≠ t'.1) (f : Fits p s)
    (g : Fits p t) (g' : Fits p t') (h : sq p s t = sq p s t') : t = t' := by
  by_cases o : s.1 < t.1 <;> by_cases o' : s.1 < t'.1
  · exact (sq_inj o o' f g f g' h).2
  · simp only [sq,o,o',if_true,if_false,Prod.mk.injEq] at h
    exact absurd h.2.1 ne'
  · simp only [sq,o,o',if_true,if_false,Prod.mk.injEq] at h
    exact absurd h.2.1.symm ne
  · rw [sq_swap ne,sq_swap ne'] at h
    exact (sq_inj (by omega) (by omega) g f g' f h).1

/-- An edge with exactly two partners lies in exactly two squares. -/
theorem two_of {t t' : Dir n} (lp : M.Legal p) (ne : t ≠ t') (h : t.1 ≠ i) (h' : t'.1 ≠ i)
    (all : ∀ r, r.1 ≠ i → (W M p (i,true) r ↔ (r = t ∨ r = t'))) :
    ∃ s s', s ≠ s' ∧ ∀ u, (IsSquare M u ∧ Side (p,i) u) ↔ (u = s ∨ u = s') := by
  have w := (all t h).2 (Or.inl rfl)
  have w' := (all t' h').2 (Or.inr rfl)
  refine ⟨sq p (i,true) t,sq p (i,true) t',?_,?_⟩
  · intro e
    exact ne (sq_inj_right (Ne.symm h) (Ne.symm h') w.1.1 w.2.1.1 w'.2.1.1 e)
  · intro u
    constructor
    · rintro ⟨a,x,b⟩
      obtain ⟨_,r,nr,wr,rfl,_⟩ := side_at a b
      rcases (all r nr).1 wr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨sq_legal lp (Ne.symm h) w,_,side_sq w.1.1 w.2.1.1 (Ne.symm h)⟩
      · exact ⟨sq_legal lp (Ne.symm h') w',_,side_sq w'.1.1 w'.2.1.1 (Ne.symm h')⟩

theorem cancel_of {sign : Square n → Int}
    (h : ∀ p i t t', M.Legal p → W M p (i,true) t → W M p (i,true) t' → t.1 ≠ i → t'.1 ≠ i →
      t ≠ t' → sign (sq p (i,true) t) * coef i t + sign (sq p (i,true) t') * coef i t' = 0) :
    ∀ e s t x y, IsSquare M s → IsSquare M t → s ≠ t → (e,x) ∈ sides s → (e,y) ∈ sides t →
      sign s * x + sign t * y = 0 := by
  intro e s t x y a b ne c d
  obtain ⟨l,r,nr,wr,rfl,rfl⟩ := side_at a c
  obtain ⟨_,r',nr',wr',rfl,rfl⟩ := side_at b d
  exact h _ _ _ _ l wr wr' nr nr' fun e => ne (by rw [e])

/-! ## Counting -/

/-- `f 0 + ... + f (N-1)`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | N+1, f => sum N f + f N

theorem sum_congr {N : Nat} {f g : Nat → Nat} (h : ∀ k, k < N → f k = g k) :
    sum N f = sum N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sum]; rw [ih fun k hk => h k (by omega),h N (by omega)]

section
variable {X : Type} {P Q : X → Prop} {a b : Nat}

theorem Count.congr (h : ∀ x, P x ↔ Q x) (c : Count P a) : Count Q a := by
  obtain ⟨l,nd,m,e⟩ := c
  exact ⟨l,nd,fun x => (m x).trans (h x),e⟩

theorem Count.join (c : Count P a) (d : Count Q b) (h : ∀ x, P x → ¬ Q x) :
    Count (fun x => P x ∨ Q x) (a+b) := by
  obtain ⟨l,nd,m,rfl⟩ := c
  obtain ⟨k,nk,mk,rfl⟩ := d
  refine ⟨l++k,?_,?_,List.length_append _ _⟩
  · refine List.pairwise_append.2 ⟨nd,nk,?_⟩
    rintro x hx y hy rfl
    exact h x ((m x).1 hx) ((mk x).1 hy)
  · intro x
    rw [List.mem_append,m,mk]

theorem Count.zero (h : ∀ x, ¬ P x) : Count P 0 :=
  ⟨[],List.Pairwise.nil,fun x => by simp [h x],rfl⟩

theorem Count.one (b : Prop) [Decidable b] (y : X) (h : ∀ x, P x ↔ (x = y ∧ b)) :
    Count P (if b then 1 else 0) := by
  split
  · next hb => exact ⟨[y],by simp,fun x => by simp [h,hb],rfl⟩
  · next hb => exact .zero fun x hx => hb ((h x).1 hx).2

/-- Count by the value of `key`. -/
theorem Count.split (key : X → Nat) (N : Nat) (w : Nat → Nat) (low : ∀ x, P x → key x < N)
    (each : ∀ k, k < N → Count (fun x => P x ∧ key x = k) (w k)) : Count P (sum N w) := by
  induction N generalizing P with
  | zero => exact .zero fun x hx => by have := low x hx; omega
  | succ N ih =>
    have c := ih (P := fun x => P x ∧ key x < N) (fun x h => h.2) (by
      intro k hk
      refine (each k (by omega)).congr fun x => ?_
      constructor
      · rintro ⟨h,rfl⟩; exact ⟨⟨h,hk⟩,rfl⟩
      · rintro ⟨h,rfl⟩; exact ⟨h.1,rfl⟩)
    refine (c.join (each N (by omega)) ?_).congr ?_
    · rintro x ⟨_,h⟩ ⟨_,k⟩; omega
    · intro x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        have := low x h
        by_cases e : key x = N
        · exact Or.inr ⟨h,e⟩
        · exact Or.inl ⟨h,by omega⟩

theorem Count.map {Y : Type} (f : X → Y) (inj : ∀ x y, f x = f y → x = y) (c : Count P a) :
    Count (fun y => ∃ x, P x ∧ y = f x) a := by
  obtain ⟨l,nd,m,rfl⟩ := c
  refine ⟨l.map f,nodup_map_on (fun a _ b _ => inj a b) nd,?_,List.length_map _ _⟩
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,(m x).1 hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,(m x).2 hx,rfl⟩

/-- Two lists that hold the same things once have the same length. -/
theorem Count.unique (c : Count P a) (d : Count P b) : a = b := by
  obtain ⟨l,nl,ml,rfl⟩ := c
  obtain ⟨k,nk,mk,rfl⟩ := d
  have key : ∀ (l k : List X), l.Nodup → (∀ x, x ∈ l → x ∈ k) → l.length ≤ k.length := by
    intro l
    induction l with
    | nil => intro k _ _; exact Nat.zero_le _
    | cons y l ih =>
      intro k nl sub
      rw [List.nodup_cons] at nl
      obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub y (List.mem_cons_self _ _))
      have := ih (u++v) nl.2 (by
        intro x hx
        have a := sub x (List.mem_cons_of_mem _ hx)
        rw [List.mem_append,List.mem_cons] at a
        rw [List.mem_append]
        rcases a with a | rfl | a
        · exact Or.inl a
        · exact absurd hx nl.1
        · exact Or.inr a)
      simp only [List.length_append,List.length_cons] at this ⊢
      omega
  exact Nat.le_antisymm (key l k nl fun x h => (mk x).2 ((ml x).1 h))
    (key k l nk fun x h => (ml x).2 ((mk x).1 h))

end
end GenusBars

namespace GenusBars
open PairGates

/-! ## The machine -/

/-- The marked places of bar `c`: 0, 4, 8, ..., 2g-4 for even `g` and 2, 6, 10, ..., 2g-4 for
odd `g`. -/
def mark (g z : Nat) : Prop := z % 4 = 2*g % 4

/-- Place `z` or a neighbor of it is marked. -/
def near (g z : Nat) : Prop := mark g (z-1) ∨ mark g z ∨ mark g (z+1)

/-- The studs. Bars `a, b, c, d, e` have the numbers 0 to 4. `stud g i j x y` says that bar `i`
at `x` and bar `j` at `y` may not happen together. -/
def stud (g : Nat) : Fin 5 → Fin 5 → Nat → Nat → Prop
  | 0, 2, a, c => a = 1 ∧ c ≠ 0 ∧ c ≠ 2*g-2
  | 1, 3, b, d => b = 1 ∧ d = 1
  | 1, 2, b, c => b = 0 ∧ mark g c
  | 1, 4, b, e => b = 2 ∧ e = 1
  | 2, 4, c, e => ¬ near g c ∧ e = 1
  | _, _, _, _ => False

/-- Five straight bars. Bars `a, b, d, e` have the places 0, 1, 2 and bar `c` has the places
0 to 2g-2. -/
def genusBars (g : Nat) : Machine (Fin 5) where
  top i := if i = 2 then 2*g-2 else 2
  ok i j x y := ¬ stud g i j x y ∧ ¬ stud g j i y x

def pose (a b c d e : Nat) : Pose 5
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem pose_eta (p : Pose 5) : pose (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
  funext i
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

/-- The rules written out. -/
def Fine (g a b c d e : Nat) : Prop :=
  a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2*g-2 ∧ d ≤ 2 ∧ e ≤ 2 ∧ (a = 1 → c = 0 ∨ c = 2*g-2) ∧ ¬ (b = 1 ∧ d = 1) ∧
    (b = 0 → c % 4 ≠ 2*g % 4) ∧ (e = 1 → b ≤ 1 ∧ c % 4 ≠ (2*g+2) % 4)

theorem near_iff {g z : Nat} : near g z ↔ z % 4 ≠ (2*g+2) % 4 := by
  unfold near mark; omega

theorem fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := fun i =>
  match i with
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4

theorem legal_iff {g : Nat} {p : Pose 5} :
    (genusBars g).Legal p ↔ Fine g (p 0) (p 1) (p 2) (p 3) (p 4) := by
  constructor
  · rintro ⟨l,f⟩
    have l0 : p 0 ≤ 2 := l 0
    have l1 : p 1 ≤ 2 := l 1
    have l2 : p 2 ≤ 2*g-2 := l 2
    have l3 : p 3 ≤ 2 := l 3
    have l4 : p 4 ≤ 2 := l 4
    have f1 : ¬ (p 0 = 1 ∧ p 2 ≠ 0 ∧ p 2 ≠ 2*g-2) := (f 0 2 (by decide)).1
    have f2 : ¬ (p 1 = 1 ∧ p 3 = 1) := (f 1 3 (by decide)).1
    have f3 : ¬ (p 1 = 0 ∧ p 2 % 4 = 2*g % 4) := (f 1 2 (by decide)).1
    have f4 : ¬ (p 1 = 2 ∧ p 4 = 1) := (f 1 4 (by decide)).1
    have f5 : ¬ (¬ near g (p 2) ∧ p 4 = 1) := (f 2 4 (by decide)).1
    rw [near_iff] at f5
    unfold Fine
    refine ⟨l0,l1,l2,l3,l4,?_,f2,?_,?_⟩ <;> omega
  · rintro ⟨l0,l1,l2,l3,l4,f1,f2,f3,f4⟩
    have s1 : ¬ stud g 0 2 (p 0) (p 2) := fun h => by
      have h : p 0 = 1 ∧ p 2 ≠ 0 ∧ p 2 ≠ 2*g-2 := h
      omega
    have s2 : ¬ stud g 1 3 (p 1) (p 3) := f2
    have s3 : ¬ stud g 1 2 (p 1) (p 2) := fun h => by
      have h : p 1 = 0 ∧ p 2 % 4 = 2*g % 4 := h
      omega
    have s4 : ¬ stud g 1 4 (p 1) (p 4) := fun h => by
      have h : p 1 = 2 ∧ p 4 = 1 := h
      omega
    have s5 : ¬ stud g 2 4 (p 2) (p 4) := fun h => by
      have h : ¬ near g (p 2) ∧ p 4 = 1 := h
      rw [near_iff] at h
      omega
    refine ⟨fin5 l0 l1 l2 l3 l4,?_⟩
    have all : ∀ i j, ¬ stud g i j (p i) (p j) := by
      intro i j
      revert j
      revert i
      refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin5 ?_ ?_ ?_ ?_ ?_ <;>
        first | assumption | exact fun h => h
    exact fun i j _ => ⟨all i j,all j i⟩

/-! ## The pattern around one place of bar `c`

`code g c` is 0 off the track and otherwise 1 + r, where r counts from the last marked place,
plus 4 at place 0 and plus 8 at the last place. -/

def code (g c : Nat) : Nat :=
  if 2*g-2 < c then 0 else
    1 + (c+2*g) % 4 + (if c = 0 then 4 else 0) + (if c = 2*g-2 then 8 else 0)

/-- The rules in terms of the code of the place of bar `c`. -/
def lg (k a b d e : Nat) : Bool :=
  k != 0 && Nat.ble a 2 && Nat.ble b 2 && Nat.ble d 2 && Nat.ble e 2 &&
  (a != 1 || Nat.ble 5 k) && (b != 1 || d != 1) && (b != 0 || k % 4 != 1) &&
  (e != 1 || (Nat.ble b 1 && k % 4 != 3))

theorem code_cases {g c : Nat} (hg : 2 ≤ g) : (2*g-2 < c ∧ code g c = 0) ∨
    (c = 0 ∧ code g c = 5 + (2*g) % 4) ∨ (c = 2*g-2 ∧ code g c = 11) ∨
    (c < 2*g-2 ∧ c ≠ 0 ∧ code g c = 1 + (c+2*g) % 4) := by
  unfold code
  by_cases h1 : 2*g-2 < c
  · exact Or.inl ⟨h1,if_pos h1⟩
  · rw [if_neg h1]
    by_cases h2 : c = 0
    · have h3 : ¬ c = 2*g-2 := by omega
      rw [if_pos h2,if_neg h3]; omega
    · by_cases h3 : c = 2*g-2
      · rw [if_neg h2,if_pos h3]; omega
      · rw [if_neg h2,if_neg h3]; omega

theorem lg_iff {g a b c d e : Nat} (hg : 2 ≤ g) :
    lg (code g c) a b d e = true ↔ Fine g a b c d e := by
  simp only [lg,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,Nat.ble_eq,Fine]
  have h := code_cases (c := c) hg
  have k0 : ¬ code g c = 0 ↔ c ≤ 2*g-2 := by omega
  have k1 : c ≤ 2*g-2 → (5 ≤ code g c ↔ (c = 0 ∨ c = 2*g-2)) := by intro; omega
  have k2 : c ≤ 2*g-2 → (code g c % 4 = 1 ↔ c % 4 = 2*g % 4) := by intro; omega
  have k3 : c ≤ 2*g-2 → (code g c % 4 = 3 ↔ c % 4 = (2*g+2) % 4) := by intro; omega
  clear h
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h0,ha⟩,hb⟩,hd⟩,he⟩,h1⟩,h2⟩,h3⟩,h4⟩
    have hc := k0.1 h0
    refine ⟨ha,hb,hc,hd,he,fun x => (k1 hc).1 (h1.resolve_left fun n => n x),
      fun x => h2.elim (fun n => n x.1) fun n => n x.2,
      fun x y => (h3.resolve_left fun n => n x) ((k2 hc).2 y),fun x => ?_⟩
    have h4 := h4.resolve_left fun n => n x
    exact ⟨h4.1,fun y => h4.2 ((k3 hc).2 y)⟩
  · rintro ⟨ha,hb,hc,hd,he,h1,h2,h3,h4⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨k0.2 hc,ha⟩,hb⟩,hd⟩,he⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · by_cases x : a = 1
      · exact Or.inr ((k1 hc).2 (h1 x))
      · exact Or.inl x
    · by_cases x : b = 1
      · exact Or.inr fun y => h2 ⟨x,y⟩
      · exact Or.inl x
    · by_cases x : b = 0
      · exact Or.inr fun y => h3 x ((k2 hc).1 y)
      · exact Or.inl x
    · by_cases x : e = 1
      · exact Or.inr ⟨(h4 x).1,fun y => (h4 x).2 ((k3 hc).1 y)⟩
      · exact Or.inl x

/-- The codes of the places before, at and after `c`. -/
structure Win where
  (x y z : Nat)

def win (g c : Nat) : Win := ⟨if c = 0 then 0 else code g (c-1),code g c,code g (c+1)⟩

def Win.at (X : Win) (k : Nat) : Nat :=
  match k with
  | 0 => X.x | 1 => X.y | 2 => X.z | _ => 0

/-- The rules for a pose that holds the place of bar `c` relative to the window. -/
def lgl (X : Win) (q : Pose 5) : Bool := lg (X.at (q 2)) (q 0) (q 1) (q 3) (q 4)

/-- All windows that occur. -/
def wins : List Win :=
  [⟨0,5,2⟩,⟨0,7,4⟩,⟨2,11,0⟩,⟨4,1,2⟩,⟨1,2,3⟩,⟨5,2,3⟩,⟨1,2,11⟩,⟨5,2,11⟩,⟨2,3,4⟩,⟨3,4,1⟩,⟨7,4,1⟩]

theorem win_mem {g c : Nat} (hg : 2 ≤ g) (hc : c ≤ 2*g-2) : win g c ∈ wins := by
  have a := code_cases (c := c) hg
  have b := code_cases (c := c+1) hg
  have d := code_cases (c := c-1) hg
  unfold win
  by_cases h : c = 0
  · subst h
    rw [if_pos rfl]
    have : (code g 0 = 5 ∧ code g (0+1) = 2) ∨ (code g 0 = 7 ∧ code g (0+1) = 4) := by omega
    rcases this with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k] <;> simp [wins]
  · rw [if_neg h]
    have r : (c+2*g) % 4 = 0 ∨ (c+2*g) % 4 = 1 ∨ (c+2*g) % 4 = 2 ∨ (c+2*g) % 4 = 3 := by omega
    rcases r with r | r | r | r
    · have h1 : code g c = 1 := by clear b d; omega
      have h2 : code g (c+1) = 2 := by clear a d; omega
      have h3 : code g (c-1) = 4 := by clear a b; omega
      rw [h1,h2,h3]; simp [wins]
    · have h1 : code g c = 2 := by clear b d; omega
      have h2 : code g (c+1) = 3 ∨ code g (c+1) = 11 := by clear a d; omega
      have h3 : code g (c-1) = 1 ∨ code g (c-1) = 5 := by clear a b; omega
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h1,h2,h3] <;> simp [wins]
    · have h1 : (code g c = 3 ∧ code g (c+1) = 4) ∨ (code g c = 11 ∧ code g (c+1) = 0) := by
        clear d; omega
      have h3 : code g (c-1) = 2 := by clear a b; omega
      rcases h1 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2,h3] <;> simp [wins]
    · have h1 : code g c = 4 := by clear b d; omega
      have h2 : code g (c+1) = 1 := by clear a d; omega
      have h3 : code g (c-1) = 3 ∨ code g (c-1) = 7 := by clear a b; omega
      rcases h3 with h3 | h3 <;> rw [h1,h2,h3] <;> simp [wins]

/-- `Q` is the pose `q` with the place of bar `c` counted from `c-1`. -/
structure Like (c : Nat) (q Q : Pose 5) : Prop where
  two : q 2 + 1 = c + Q 2
  rest : ∀ i, i ≠ 2 → q i = Q i

variable {g c : Nat} {q Q : Pose 5} {s t : Dir 5} {i : Fin 5}

theorem Like.legal (hg : 2 ≤ g) (h : Like c q Q) (k : Q 2 ≤ 2) :
    (genusBars g).Legal q ↔ lgl (win g c) Q = true := by
  rw [legal_iff,← lg_iff hg,lgl,h.rest 0 (by decide),h.rest 1 (by decide),h.rest 3 (by decide),
    h.rest 4 (by decide)]
  have e : (win g c).at (Q 2) = code g (q 2) := by
    have := h.two
    have k : Q 2 = 0 ∨ Q 2 = 1 ∨ Q 2 = 2 := by omega
    rcases k with k | k | k
    · rw [k]; show (if c = 0 then 0 else code g (c-1)) = _
      rw [if_neg (by omega)]; congr 1; omega
    · rw [k]; show code g c = _; congr 1; omega
    · rw [k]; show code g (c+1) = _; congr 1; omega
  rw [e]

theorem Like.up (h : Like c q Q) (i : Fin 5) : Like c (up i q) (up i Q) := by
  refine ⟨?_,?_⟩
  · have := h.two
    by_cases e : i = 2
    · subst e; rw [up_at,up_at]; omega
    · rw [up_off (Ne.symm e),up_off (Ne.symm e)]; exact this
  · intro j hj
    have := h.rest j hj
    by_cases e : j = i
    · subst e; rw [up_at,up_at,this]
    · rw [up_off e,up_off e,this]

theorem Like.dn (h : Like c q Q) (i : Fin 5) (a : 0 < q i) (b : 0 < Q i) :
    Like c (dn i q) (dn i Q) := by
  refine ⟨?_,?_⟩
  · have := h.two
    by_cases e : i = 2
    · subst e; rw [dn_at,dn_at]; omega
    · rw [dn_off (Ne.symm e),dn_off (Ne.symm e)]; exact this
  · intro j hj
    have := h.rest j hj
    by_cases e : j = i
    · subst e; rw [dn_at,dn_at,this]
    · rw [dn_off e,dn_off e,this]

def fits (p : Pose 5) (s : Dir 5) : Bool := s.2 || Nat.blt 0 (p s.1)
def vl (X : Win) (P : Pose 5) (s : Dir 5) : Bool := fits P s && lgl X (go P s)
def wl (X : Win) (P : Pose 5) (s t : Dir 5) : Bool := vl X P s && vl X P t && lgl X (go (go P s) t)

theorem fits_iff {p : Pose 5} : fits p s = true ↔ Fits p s := by
  simp [fits,Fits,Nat.blt_eq]

/-- The pose at the middle of its window. -/
def mid (p : Pose 5) : Pose 5 := pose (p 0) (p 1) 1 (p 3) (p 4)

theorem like_mid (p : Pose 5) : Like (p 2) p (mid p) :=
  ⟨rfl,fin5 (fun _ => rfl) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) fun _ => rfl⟩

/-- Steps fit in the window exactly when they are legal. -/
theorem Like.go (h : Like c q Q) (a : Fits q s) (b : Fits Q s) : Like c (go q s) (go Q s) := by
  obtain ⟨i,x⟩ := s
  cases x with
  | true => exact h.up i
  | false => exact h.dn i (a.resolve_left (by simp)) (b.resolve_left (by simp))

theorem lgl_zero (X : Win) (h : X.x = 0) (P : Pose 5) (k : P 2 = 0) : lgl X P = false := by
  simp [lgl,k,Win.at,h,lg]

theorem V_iff (hg : 2 ≤ g) (p : Pose 5) :
    V (genusBars g) p s ↔ vl (win g (p 2)) (mid p) s = true := by
  have L := like_mid p
  rw [vl,Bool.and_eq_true,fits_iff]
  have top : GenusBars.go (mid p) s 2 ≤ 2 := by
    obtain ⟨i,x⟩ := s
    by_cases e : i = 2
    · subst e; cases x
      · show dn 2 (mid p) 2 ≤ 2; rw [dn_at]; exact (by decide : 1-1 ≤ 2)
      · exact Nat.le_refl 2
    · cases x
      · show dn i (mid p) 2 ≤ 2; rw [dn_off (Ne.symm e)]; exact (by decide : 1 ≤ 2)
      · show up i (mid p) 2 ≤ 2; rw [up_off (Ne.symm e)]; exact (by decide : 1 ≤ 2)
  constructor
  · rintro ⟨f,l⟩
    have f' : Fits (mid p) s := by
      rcases f with f | f
      · exact Or.inl f
      · refine Or.inr ?_
        have := L.two
        by_cases e : s.1 = 2
        · rw [e]; exact Nat.one_pos
        · rw [← L.rest _ e]; exact f
    exact ⟨f',((L.go f f').legal hg top).1 l⟩
  · rintro ⟨f',l⟩
    have f : Fits p s := by
      rcases f' with f | f
      · exact Or.inl f
      · by_cases x : s.2 = true
        · exact Or.inl x
        refine Or.inr ?_
        by_cases e : s.1 = 2
        · apply Classical.byContradiction
          intro z
          rw [e] at z
          have z : p 2 = 0 := by omega
          rw [lgl_zero _ (by simp [win,z])] at l
          · exact absurd l (by decide)
          · obtain ⟨i,y⟩ := s
            have e : i = 2 := e
            subst e
            cases y with
            | true => exact absurd rfl x
            | false => show dn 2 (mid p) 2 = 0; rw [dn_at]; rfl
        · rw [L.rest _ e]; exact f
    exact ⟨f,((L.go f f').legal hg top).2 l⟩

theorem W_iff (hg : 2 ≤ g) (p : Pose 5) (ne : s.1 ≠ t.1) :
    W (genusBars g) p s t ↔ wl (win g (p 2)) (mid p) s t = true := by
  have L := like_mid p
  rw [wl,Bool.and_eq_true,Bool.and_eq_true,← V_iff hg,← V_iff hg,and_assoc]
  refine and_congr_right fun v => and_congr_right fun v' => ?_
  have a : Fits p s := v.1
  have a' : Fits p t := v'.1
  have b := fits_iff.1 (Bool.and_eq_true _ _ ▸ (V_iff hg p).1 v).1
  have b' := fits_iff.1 (Bool.and_eq_true _ _ ▸ (V_iff hg p).1 v').1
  have keep : ∀ q : Pose 5, Fits q t → Fits (GenusBars.go q s) t := by
    intro q h
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      obtain ⟨i,x⟩ := s
      have ne : i ≠ t.1 := ne
      cases x
      · show 0 < dn i q t.1; rw [dn_off (Ne.symm ne)]; exact h
      · show 0 < up i q t.1; rw [up_off (Ne.symm ne)]; exact h
  refine ((L.go a b).go (keep _ a') (keep _ b')).legal hg ?_
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  have ne : i ≠ j := ne
  have step : ∀ (q : Pose 5) k z, (GenusBars.go q (k,z)) 2 ≤ q 2 + (if k = 2 then 1 else 0) := by
    intro q k z
    by_cases e : k = 2
    · subst e; rw [if_pos rfl]; cases z
      · show dn 2 q 2 ≤ _; rw [dn_at]; omega
      · show up 2 q 2 ≤ _; rw [up_at]; omega
    · rw [if_neg e]; cases z
      · show dn k q 2 ≤ _; rw [dn_off (Ne.symm e)]; omega
      · show up k q 2 ≤ _; rw [up_off (Ne.symm e)]; omega
  have h1 := step (mid p) i x
  have h2 := step (GenusBars.go (mid p) (i,x)) j y
  have h3 : mid p 2 = 1 := rfl
  by_cases e : i = 2
  · have e' : j ≠ 2 := fun h => ne (e.trans h.symm)
    rw [if_pos e] at h1; rw [if_neg e'] at h2; omega
  · rw [if_neg e] at h1
    split at h2 <;> omega
end GenusBars

namespace GenusBars
open PairGates

/-! ## The finite check -/

open Lean Meta Elab Tactic in
/-- Like `decide`, but only the kernel evaluates. The goal is not evaluated twice. -/
elab "kernel_decide" : tactic => do
  let g ← getMainGoal
  let p ← instantiateMVars (← g.getType)
  let d ← mkDecide p
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (toExpr true)))
  replaceMainGoal []

def dirs : List (Dir 5) :=
  [(0,true),(0,false),(1,true),(1,false),(2,true),(2,false),(3,true),(3,false),(4,true),(4,false)]

theorem dirs_all (s : Dir 5) : s ∈ dirs := by
  obtain ⟨i,x⟩ := s
  revert i
  cases x <;> exact fin5 (by decide) (by decide) (by decide) (by decide) (by decide)

def nbs (X : Win) (P : Pose 5) (s : Dir 5) : List (Dir 5) :=
  dirs.filter fun t => t.1 != s.1 && wl X P s t

/-- Walk around the pose from step to step. -/
def walk (X : Win) (P : Pose 5) (start : Dir 5) : Nat → Dir 5 → Dir 5 → List (Dir 5 × Dir 5)
  | 0, _, _ => []
  | k+1, old, now =>
    match (nbs X P now).find? (fun t => t != old) with
    | none => []
    | some t => (now,t) :: if t = start then [] else walk X P start k now t

def ringAt (X : Win) (P : Pose 5) : List (Dir 5 × Dir 5) :=
  match dirs.find? (vl X P) with
  | none => []
  | some s => walk X P s 10 s s

/-- The sign of a square. `l` says that bar `c` is at 0 and `r` that it is one place after a
marked place. `lc`, `la`, `lb`, `ld` say how the flat rings of `a, c` and of `b, d` pass an edge. -/
def sgn (l r : Bool) (a b d e : Nat) (i j : Fin 5) : Int :=
  let ac (x : Fin 5) : Bool := if x = 2 then a == 0 else !l
  let bd (y : Fin 5) : Bool := if y = 3 then b == 0 else d != 0
  let s (x : Bool) : Int := if x then 1 else -1
  if j = 4 then
    if i = 0 ∨ i = 2 then s (ac i == (d == 0)) else s (bd i == (r == (a == 0)))
  else if i = 1 then s ((ac 2 == bd 1) != (e == 0)) else s ((ac i == bd j) == (e == 0))

def sgl (X : Win) (u : Square 5) : Int :=
  let k := X.at (u.1 2)
  sgn (k == 5 || k == 7) (k % 4 == 2) (u.1 0) (u.1 1) (u.1 3) (u.1 4) u.2.1 u.2.2

def ringOk (X : Win) (P : Pose 5) (R : List (Dir 5 × Dir 5)) : Bool :=
  decide (R.map (·.1)).Nodup && decide (R.map srt).Nodup &&
  (dirs.all fun s => decide (s ∈ R.map (·.1)) == vl X P s) &&
  (dirs.all fun s => dirs.all fun t =>
    !decide (s.1 < t.1) || (decide ((s,t) ∈ R.map srt) == wl X P s t)) &&
  decide (3 ≤ R.length) &&
  decide (∀ k (h : k < R.length), R[k].1.1 ≠ R[k].2.1 ∧
    (R[(k+1) % R.length]'(Nat.mod_lt _ (by omega))).1 = R[k].2)

def twoOk (X : Win) (P : Pose 5) (i : Fin 5) : Bool :=
  !vl X P (i,true) ||
  match nbs X P (i,true) with
  | [t,t'] => t != t' &&
      decide (sgl X (sq P (i,true) t) * coef i t + sgl X (sq P (i,true) t') * coef i t' = 0)
  | _ => false

def bars : List (Fin 5) := [0,1,2,3,4]

def good (X : Win) (P : Pose 5) : Bool :=
  !lgl X P || (ringOk X P (ringAt X P) && bars.all (twoOk X P) &&
    bars.all fun i => bars.all fun j => !decide (i < j) || bars.all fun k => !decide (j < k) ||
      !(wl X P (i,true) (j,true) && wl X P (i,true) (k,true) && wl X P (j,true) (k,true)))

def allGood (X : Win) : Bool :=
  [0,1,2].all fun a => [0,1,2].all fun b => [0,1,2].all fun d => [0,1,2].all fun e =>
    good X (pose a b 1 d e)


theorem good_0 : allGood ⟨0,5,2⟩ = true := by kernel_decide
theorem good_1 : allGood ⟨0,7,4⟩ = true := by kernel_decide
theorem good_2 : allGood ⟨2,11,0⟩ = true := by kernel_decide
theorem good_3 : allGood ⟨4,1,2⟩ = true := by kernel_decide
theorem good_4 : allGood ⟨1,2,3⟩ = true := by kernel_decide
theorem good_5 : allGood ⟨5,2,3⟩ = true := by kernel_decide
theorem good_6 : allGood ⟨1,2,11⟩ = true := by kernel_decide
theorem good_7 : allGood ⟨5,2,11⟩ = true := by kernel_decide
theorem good_8 : allGood ⟨2,3,4⟩ = true := by kernel_decide
theorem good_9 : allGood ⟨3,4,1⟩ = true := by kernel_decide
theorem good_10 : allGood ⟨7,4,1⟩ = true := by kernel_decide

theorem good_all : ∀ X, X ∈ wins → allGood X = true := by
  intro X h
  simp only [wins,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_0
  · exact good_1
  · exact good_2
  · exact good_3
  · exact good_4
  · exact good_5
  · exact good_6
  · exact good_7
  · exact good_8
  · exact good_9
  · exact good_10
end GenusBars

namespace GenusBars
open PairGates

variable {g c : Nat} {p q Q : Pose 5} {s t : Dir 5} {i : Fin 5}

/-- The turning sign of a square of `genusBars g`. -/
def sign (g : Nat) (u : Square 5) : Int :=
  sgn (decide (u.1 2 = 0)) (decide (u.1 2 % 4 = (2*g+1) % 4)) (u.1 0) (u.1 1) (u.1 3) (u.1 4)
    u.2.1 u.2.2

theorem good_at (hg : 2 ≤ g) (lp : (genusBars g).Legal p) :
    ringOk (win g (p 2)) (mid p) (ringAt (win g (p 2)) (mid p)) = true ∧
    (∀ i, twoOk (win g (p 2)) (mid p) i = true) ∧
    ∀ i j k : Fin 5, i < j → j < k → ¬ (wl (win g (p 2)) (mid p) (i,true) (j,true) = true ∧
      wl (win g (p 2)) (mid p) (i,true) (k,true) = true ∧
      wl (win g (p 2)) (mid p) (j,true) (k,true) = true) := by
  have l := ((like_mid p).legal hg (by show 1 ≤ 2; omega)).1 lp
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := legal_iff.1 lp
  have w := good_all _ (win_mem hg h2)
  generalize win g (p 2) = X at l w ⊢
  have three : ∀ x, x ≤ 2 → x ∈ [0,1,2] := by
    intro x h
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  simp only [allGood,List.all_eq_true] at w
  have w := w _ (three _ h0) _ (three _ h1) _ (three _ h3) _ (three _ h4)
  rw [show pose (p 0) (p 1) 1 (p 3) (p 4) = mid p from rfl,good,l] at w
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at w
  have b : ∀ i, i ∈ bars := fin5 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨w.1.1,fun i => w.1.2 i (b i),?_⟩
  rintro i j k ij jk ⟨h1,h2,h3⟩
  have := w.2 i (b i) j (b j)
  simp only [ij,decide_True,Bool.not_true,Bool.false_or,List.all_eq_true] at this
  have := this k (b k)
  simp [jk,h1,h2,h3] at this

theorem cycle_at (hg : 2 ≤ g) (lp : (genusBars g).Legal p) :
    Cycle (V (genusBars g) p) (W (genusBars g) p) (ringAt (win g (p 2)) (mid p)) := by
  have h := (good_at hg lp).1
  generalize ringAt (win g (p 2)) (mid p) = R at h ⊢
  simp only [ringOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  refine ⟨a,b,?_,?_,e,f⟩
  · intro s
    rw [V_iff hg,← c s (dirs_all s),decide_eq_true_eq]
  · intro s t o
    have := d s (dirs_all s) t (dirs_all t)
    simp only [o,decide_True,Bool.not_true,Bool.false_or,beq_iff_eq] at this
    rw [W_iff hg p (by omega),← this,decide_eq_true_eq]

theorem nbs_iff {X : Win} {P : Pose 5} : t ∈ nbs X P s ↔ t.1 ≠ s.1 ∧ wl X P s t = true := by
  simp [nbs,List.mem_filter,dirs_all]

theorem low_like (h : Like c q Q) (a : Fits q s) (b : Fits Q s) :
    Like c (low q s) (low Q s) := by
  obtain ⟨i,x⟩ := s
  cases x with
  | true => exact h
  | false => exact h.dn i (a.resolve_left (by simp)) (b.resolve_left (by simp))

theorem low_keep (ne : s.1 ≠ t.1) (h : Fits q t) : Fits (low q s) t := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    obtain ⟨i,x⟩ := s
    have ne : i ≠ t.1 := ne
    cases x
    · show 0 < dn i q t.1; rw [dn_off (Ne.symm ne)]; exact h
    · exact h

theorem sgl_eq (hg : 2 ≤ g) (h : Like c q Q) (k : Q 2 ≤ 2) (lq : q 2 ≤ 2*g-2) (i j : Fin 5) :
    sgl (win g c) (Q,i,j) = sign g (q,i,j) := by
  have e : (win g c).at (Q 2) = code g (q 2) := by
    have := h.two
    have k : Q 2 = 0 ∨ Q 2 = 1 ∨ Q 2 = 2 := by omega
    rcases k with k | k | k
    · rw [k]; show (if c = 0 then 0 else code g (c-1)) = _
      rw [if_neg (by omega)]; congr 1; omega
    · rw [k]; show code g c = _; congr 1; omega
    · rw [k]; show code g (c+1) = _; congr 1; omega
  have r := code_cases (c := q 2) hg
  have a : (code g (q 2) == 5 || code g (q 2) == 7) = decide (q 2 = 0) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]; omega
  have b : (code g (q 2) % 4 == 2) = decide (q 2 % 4 = (2*g+1) % 4) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq,decide_eq_true_eq]; omega
  simp only [sgl,sign,e,a,b]
  rw [h.rest 0 (by decide),h.rest 1 (by decide),h.rest 3 (by decide),h.rest 4 (by decide)]

theorem two_at (hg : 2 ≤ g) (lp : (genusBars g).Legal p) (le : (genusBars g).Legal (up i p)) :
    ∃ t t' : Dir 5, t ≠ t' ∧ t.1 ≠ i ∧ t'.1 ≠ i ∧
      (∀ r, r.1 ≠ i → (W (genusBars g) p (i,true) r ↔ (r = t ∨ r = t'))) ∧
      sign g (sq p (i,true) t) * coef i t + sign g (sq p (i,true) t') * coef i t' = 0 := by
  have h := (good_at hg lp).2.1 i
  have v : vl (win g (p 2)) (mid p) (i,true) = true := (V_iff hg p).1 ⟨Or.inl rfl,le⟩
  simp only [twoOk,v,Bool.not_true,Bool.false_or] at h
  split at h
  · next t t' e =>
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at h
    have mem : ∀ r, r ∈ nbs (win g (p 2)) (mid p) (i,true) ↔ (r = t ∨ r = t') := by
      intro r; rw [e]; simp
    have a := nbs_iff.1 ((mem t).2 (Or.inl rfl))
    have b := nbs_iff.1 ((mem t').2 (Or.inr rfl))
    have key : ∀ r : Dir 5, r.1 ≠ i → wl (win g (p 2)) (mid p) (i,true) r = true →
        sgl (win g (p 2)) (sq (mid p) (i,true) r) = sign g (sq p (i,true) r) := by
      intro r nr w
      have L := like_mid p
      have w' := (W_iff hg p (Ne.symm nr)).2 w
      have f' : Fits (mid p) r := by
        have := ((Bool.and_eq_true _ _).mp ((V_iff hg p).1 w'.2.1)).1
        exact fits_iff.1 this
      have k := low_like L w'.2.1.1 f'
      have ls := sq_legal lp (s := (i,true)) (Ne.symm nr) w'
      have top : low (mid p) r 2 ≤ 2 := by
        obtain ⟨j,x⟩ := r
        cases x
        · show dn j (mid p) 2 ≤ 2
          by_cases e : j = 2
          · subst e; rw [dn_at]; exact (by decide : 1-1 ≤ 2)
          · rw [dn_off (Ne.symm e)]; exact (by decide : 1 ≤ 2)
        · exact (by decide : 1 ≤ 2)
      by_cases o : i < r.1
      · have e1 : sq (mid p) (i,true) r = (low (mid p) r,i,r.1) := if_pos o
        have e2 : sq p (i,true) r = (low p r,i,r.1) := if_pos o
        rw [e2] at ls
        rw [e1,e2]
        exact sgl_eq hg k top (legal_iff.1 ls.2.1).2.2.1 _ _
      · have e1 : sq (mid p) (i,true) r = (low (mid p) r,r.1,i) := if_neg o
        have e2 : sq p (i,true) r = (low p r,r.1,i) := if_neg o
        rw [e2] at ls
        rw [e1,e2]
        exact sgl_eq hg k top (legal_iff.1 ls.2.1).2.2.1 _ _
    refine ⟨t,t',h.1,a.1,b.1,?_,?_⟩
    · intro r nr
      rw [W_iff hg p (Ne.symm nr),← mem r,nbs_iff]
      exact ⟨fun w => ⟨nr,w⟩,fun w => w.2⟩
    · rw [← key t a.1 a.2,← key t' b.1 b.2]; exact h.2
  · exact absurd h (by decide)

theorem no_cube (hg : 2 ≤ g) (p : Pose 5) (i j k : Fin 5) : ¬ IsCube (genusBars g) p i j k := by
  rintro ⟨ij,jk,l,li,lj,lij,lk,lik,ljk,_⟩
  have vi : V (genusBars g) p (i,true) := ⟨Or.inl rfl,li⟩
  have vj : V (genusBars g) p (j,true) := ⟨Or.inl rfl,lj⟩
  have vk : V (genusBars g) p (k,true) := ⟨Or.inl rfl,lk⟩
  exact (good_at hg l).2.2 i j k ij jk ⟨(W_iff hg p (show i ≠ j by omega)).1 ⟨vi,vj,lij⟩,
    (W_iff hg p (show i ≠ k by omega)).1 ⟨vi,vk,lik⟩,
    (W_iff hg p (show j ≠ k by omega)).1 ⟨vj,vk,ljk⟩⟩

theorem sgn_unit (l r : Bool) (a b d e : Nat) (i j : Fin 5) :
    sgn l r a b d e i j = 1 ∨ sgn l r a b d e i j = -1 := by
  have h : ∀ x : Bool, (if x then (1 : Int) else -1) = 1 ∨ (if x then (1 : Int) else -1) = -1 := by
    decide
  unfold sgn
  dsimp only
  split
  · split <;> exact h _
  · split <;> exact h _

/-- The squares of the machine are turned in a consistent way. -/
theorem oriented (hg : 2 ≤ g) : Oriented (genusBars g) (sign g) := by
  refine ⟨fun _ _ => sgn_unit .., cancel_of ?_⟩
  intro p i r r' lp w w' nr nr' ne
  obtain ⟨t,t',_,_,_,all,sum⟩ := two_at hg lp w.1.2
  rcases (all r nr).1 w with rfl | rfl <;> rcases (all r' nr').1 w' with rfl | rfl
  · exact absurd rfl ne
  · exact sum
  · rw [Int.add_comm]; exact sum
  · exact absurd rfl ne
end GenusBars

namespace GenusBars
open PairGates

/-! ## Counting poses, edges and squares -/

def box (B : Nat → Nat → Nat → Nat → Bool) : Nat :=
  sum 3 fun a => sum 3 fun b => sum 3 fun d => sum 3 fun e => if B a b d e = true then 1 else 0

def bar (k : Nat) : Fin 5 := ⟨k % 5,Nat.mod_lt _ (by decide)⟩

def vAt (X : Win) (a b d e : Nat) : Bool := lgl X (pose a b 1 d e)
def eAt (X : Win) (i : Nat) (a b d e : Nat) : Bool :=
  lgl X (pose a b 1 d e) && lgl X (up (bar i) (pose a b 1 d e))
def fAt (X : Win) (i j : Nat) (a b d e : Nat) : Bool :=
  Nat.blt i j && lgl X (pose a b 1 d e) && lgl X (up (bar i) (pose a b 1 d e)) &&
    lgl X (up (bar j) (pose a b 1 d e)) && lgl X (up (bar j) (up (bar i) (pose a b 1 d e)))

def wV (X : Win) : Nat := box (vAt X)
def wE (X : Win) : Nat := sum 5 fun i => box (eAt X i)
def wF (X : Win) : Nat := sum 5 fun i => sum 5 fun j => box (fAt X i j)
/-- The counts depend only on the code of the place of bar `c` itself. -/
theorem table : wins.map (fun X => (wV X,wE X,wF X)) = [
    (36,84,48),(48,112,64),(48,80,32),(24,48,24),(42,92,48),
    (42,92,48),(42,92,48),(42,92,48),(32,64,32),(42,84,40),(42,84,40)] := by kernel_decide

def TabV (y w : Nat) : Prop :=
    (y = 5 → w = 36) ∧
    (y = 7 → w = 48) ∧
    (y = 11 → w = 48) ∧
    (y = 1 → w = 24) ∧
    (y = 2 → w = 42) ∧
    (y = 3 → w = 32) ∧
    (y = 4 → w = 42)

def TabE (y w : Nat) : Prop :=
    (y = 5 → w = 84) ∧
    (y = 7 → w = 112) ∧
    (y = 11 → w = 80) ∧
    (y = 1 → w = 48) ∧
    (y = 2 → w = 92) ∧
    (y = 3 → w = 64) ∧
    (y = 4 → w = 84)

def TabF (y w : Nat) : Prop :=
    (y = 5 → w = 48) ∧
    (y = 7 → w = 64) ∧
    (y = 11 → w = 32) ∧
    (y = 1 → w = 24) ∧
    (y = 2 → w = 48) ∧
    (y = 3 → w = 32) ∧
    (y = 4 → w = 40)

theorem tabs {X : Win} (m : X ∈ wins) : TabV X.y (wV X) ∧ TabE X.y (wE X) ∧ TabF X.y (wF X) := by
  have t := table
  simp only [wins,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at t
  simp only [wins,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [TabV,TabE,TabF] <;> omega

/-- A sum whose terms follow a pattern of period four. -/
theorem part (K : Nat) (cor : Nat → Nat) (f : Nat → Nat) (m : Nat) (base : f 0 = K + cor 1)
    (step : ∀ N, 1 ≤ N → N < m → cor (N%4) + f N = K + cor ((N+1)%4)) (N : Nat) (lo : 1 ≤ N)
    (hi : N ≤ m) : sum N f = K*N + cor (N%4) := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sum]
    rw [Nat.mul_succ]
    by_cases z : N = 0
    · subst z
      show 0 + f 0 = K*0 + K + cor 1
      rw [base]; omega
    · have := ih (by omega) (by omega)
      have := step N (by omega) (by omega)
      omega

theorem fullV {g : Nat} (hg : 2 ≤ g) {f : Nat → Nat} (h : ∀ c, c ≤ 2*g-2 → TabV (code g c) (f c)) :
    sum (2*g-1) f + 6 + 8*((g+1)%2) = 70*g := by
  have last : f (2*g-2) = 48 := by
    have v := h (2*g-2) (Nat.le_refl _)
    have k := code_cases (c := 2*g-2) hg
    exact v.2.2.1 (by omega)
  have val : ∀ N, 1 ≤ N → N < 2*g-2 → ((N+2*g)%4 = 0 → f N = 24) ∧ ((N+2*g)%4 = 1 → f N = 42) ∧
      ((N+2*g)%4 = 2 → f N = 32) ∧ ((N+2*g)%4 = 3 → f N = 42) := by
    intro N lo hi
    obtain ⟨_,_,_,v1,v2,v3,v4⟩ := h N (by omega)
    have k := code_cases (c := N) hg
    exact ⟨fun r => v1 (by omega),fun r => v2 (by omega),fun r => v3 (by omega),fun r => v4 (by omega)⟩
  have v0 := h 0 (by omega)
  have k0 := code_cases (c := 0) hg
  rw [show 2*g-1 = (2*g-2)+1 by omega]
  simp only [sum]
  have gp : 2*g%4 = 0 ∨ 2*g%4 = 2 := by omega
  rcases gp with gp | gp
  · have q := part 35 (fun r => if r = 1 then 1 else if r = 2 then 8 else if r = 3 then 5 else 12) f (2*g-2)
      (v0.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.2.2 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 2 by omega] at q
    have q : sum (2*g-2) f = 35*(2*g-2) + 8 := q
    omega
  · have q := part 35 (fun r => if r = 1 then 13 else if r = 2 then 20 else if r = 3 then 9 else 16) f (2*g-2)
      (v0.2.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.2.2 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.1 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 0 by omega] at q
    have q : sum (2*g-2) f = 35*(2*g-2) + 16 := q
    omega

theorem fullE {g : Nat} (hg : 2 ≤ g) {f : Nat → Nat} (h : ∀ c, c ≤ 2*g-2 → TabE (code g c) (f c)) :
    sum (2*g-1) f + 16 + 16*((g+1)%2) = 144*g := by
  have last : f (2*g-2) = 80 := by
    have v := h (2*g-2) (Nat.le_refl _)
    have k := code_cases (c := 2*g-2) hg
    exact v.2.2.1 (by omega)
  have val : ∀ N, 1 ≤ N → N < 2*g-2 → ((N+2*g)%4 = 0 → f N = 48) ∧ ((N+2*g)%4 = 1 → f N = 92) ∧
      ((N+2*g)%4 = 2 → f N = 64) ∧ ((N+2*g)%4 = 3 → f N = 84) := by
    intro N lo hi
    obtain ⟨_,_,_,v1,v2,v3,v4⟩ := h N (by omega)
    have k := code_cases (c := N) hg
    exact ⟨fun r => v1 (by omega),fun r => v2 (by omega),fun r => v3 (by omega),fun r => v4 (by omega)⟩
  have v0 := h 0 (by omega)
  have k0 := code_cases (c := 0) hg
  rw [show 2*g-1 = (2*g-2)+1 by omega]
  simp only [sum]
  have gp : 2*g%4 = 0 ∨ 2*g%4 = 2 := by omega
  rcases gp with gp | gp
  · have q := part 72 (fun r => if r = 1 then 12 else if r = 2 then 32 else if r = 3 then 24 else 36) f (2*g-2)
      (v0.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.2.2 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 2 by omega] at q
    have q : sum (2*g-2) f = 72*(2*g-2) + 32 := q
    omega
  · have q := part 72 (fun r => if r = 1 then 40 else if r = 2 then 52 else if r = 3 then 28 else 48) f (2*g-2)
      (v0.2.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.2.2 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.1 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 0 by omega] at q
    have q : sum (2*g-2) f = 72*(2*g-2) + 48 := q
    omega

theorem fullF {g : Nat} (hg : 2 ≤ g) {f : Nat → Nat} (h : ∀ c, c ≤ 2*g-2 → TabF (code g c) (f c)) :
    sum (2*g-1) f + 8 + 8*((g+1)%2) = 72*g := by
  have last : f (2*g-2) = 32 := by
    have v := h (2*g-2) (Nat.le_refl _)
    have k := code_cases (c := 2*g-2) hg
    exact v.2.2.1 (by omega)
  have val : ∀ N, 1 ≤ N → N < 2*g-2 → ((N+2*g)%4 = 0 → f N = 24) ∧ ((N+2*g)%4 = 1 → f N = 48) ∧
      ((N+2*g)%4 = 2 → f N = 32) ∧ ((N+2*g)%4 = 3 → f N = 40) := by
    intro N lo hi
    obtain ⟨_,_,_,v1,v2,v3,v4⟩ := h N (by omega)
    have k := code_cases (c := N) hg
    exact ⟨fun r => v1 (by omega),fun r => v2 (by omega),fun r => v3 (by omega),fun r => v4 (by omega)⟩
  have v0 := h 0 (by omega)
  have k0 := code_cases (c := 0) hg
  rw [show 2*g-1 = (2*g-2)+1 by omega]
  simp only [sum]
  have gp : 2*g%4 = 0 ∨ 2*g%4 = 2 := by omega
  rcases gp with gp | gp
  · have q := part 36 (fun r => if r = 1 then 12 else if r = 2 then 24 else if r = 3 then 20 else 24) f (2*g-2)
      (v0.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.2.2 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 2 by omega] at q
    have q : sum (2*g-2) f = 36*(2*g-2) + 24 := q
    omega
  · have q := part 36 (fun r => if r = 1 then 28 else if r = 2 then 32 else if r = 3 then 20 else 32) f (2*g-2)
      (v0.2.1 (by omega)) (by
        intro N lo hi
        have v := val N lo hi
        have r : N%4 = 0 ∨ N%4 = 1 ∨ N%4 = 2 ∨ N%4 = 3 := by omega
        rcases r with r | r | r | r
        · rw [r,show (N+1)%4 = 1 by omega,v.2.2.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 2 by omega,v.2.2.2 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 3 by omega,v.1 (by omega)]; rfl
        · rw [r,show (N+1)%4 = 0 by omega,v.2.1 (by omega)]; rfl) (2*g-2) (by omega) (Nat.le_refl _)
    rw [show (2*g-2)%4 = 0 by omega] at q
    have q : sum (2*g-2) f = 36*(2*g-2) + 32 := q
    omega

/-! ### The lists -/

theorem box_count {X : Type} {P : X → Prop} {B : Nat → Nat → Nat → Nat → Bool} (c : Nat)
    (get : X → Pose 5) (mk : Pose 5 → X) (gm : ∀ p, get (mk p) = p)
    (out : ∀ x, P x → x = mk (get x) ∧ get x 2 = c ∧ get x 0 < 3 ∧ get x 1 < 3 ∧ get x 3 < 3 ∧
      get x 4 < 3)
    (h : ∀ a b d e, P (mk (pose a b c d e)) ↔ B a b d e = true) : Count P (box B) := by
  refine Count.split (fun x => get x 0) 3 _ (fun x hx => (out x hx).2.2.1) fun a _ => ?_
  refine Count.split (fun x => get x 1) 3 _ (fun x hx => (out x hx.1).2.2.2.1) fun b _ => ?_
  refine Count.split (fun x => get x 3) 3 _ (fun x hx => (out x hx.1.1).2.2.2.2.1) fun d _ => ?_
  refine Count.split (fun x => get x 4) 3 _ (fun x hx => (out x hx.1.1.1).2.2.2.2.2) fun e _ => ?_
  refine Count.one _ (mk (pose a b c d e)) fun x => ?_
  constructor
  · rintro ⟨⟨⟨⟨hx,h0⟩,h1⟩,h3⟩,h4⟩
    have o := out x hx
    have e : x = mk (pose a b c d e) := by
      rw [← h0,← h1,← h3,← h4,← o.2.1,pose_eta]; exact o.1
    exact ⟨e,(h a b d _).1 (e ▸ hx)⟩
  · rintro ⟨rfl,hb⟩
    refine ⟨⟨⟨⟨(h a b d e).2 hb,?_⟩,?_⟩,?_⟩,?_⟩ <;> show get (mk _) _ = _ <;> rw [gm] <;> rfl

theorem like_pose (a b c d e : Nat) : Like c (pose a b c d e) (pose a b 1 d e) :=
  ⟨rfl,fin5 (fun _ => rfl) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) fun _ => rfl⟩

theorem mid_le (a b d e : Nat) : pose a b 1 d e 2 ≤ 2 := by show 1 ≤ 2; omega

theorem up_le (i : Fin 5) (q : Pose 5) : up i q 2 ≤ q 2 + (if i = 2 then 1 else 0) := by
  by_cases e : i = 2
  · subst e; rw [if_pos rfl,up_at]; omega
  · rw [if_neg e,up_off (Ne.symm e)]; omega

variable {g : Nat}

theorem small {p : Pose 5} (l : (genusBars g).Legal p) :
    p 0 < 3 ∧ p 1 < 3 ∧ p 3 < 3 ∧ p 4 < 3 := by
  obtain ⟨h0,h1,_,h3,h4,_⟩ := legal_iff.1 l
  omega

theorem bar_val {i : Fin 5} : bar i.val = i := by
  apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt

theorem count_poses (hg : 2 ≤ g) :
    Count (genusBars g).Legal (sum (2*g-1) fun c => wV (win g c)) := by
  refine Count.split (fun p => p 2) _ _ ?_ fun c _ => ?_
  · intro p l
    have := (legal_iff.1 l).2.2.1
    show p 2 < _
    omega
  · refine box_count c id id (fun _ => rfl) ?_ ?_
    · rintro p ⟨l,rfl⟩; exact ⟨rfl,rfl,small l⟩
    · intro a b d e
      show (genusBars g).Legal (pose a b c d e) ∧ c = c ↔ _
      rw [(like_pose a b c d e).legal hg (mid_le a b d e)]
      exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

theorem count_edges (hg : 2 ≤ g) :
    Count (IsEdge (genusBars g)) (sum (2*g-1) fun c => wE (win g c)) := by
  refine Count.split (fun e => e.1 2) _ _ ?_ fun c _ => ?_
  · intro e l
    have := (legal_iff.1 l.1).2.2.1
    show e.1 2 < _
    omega
  refine Count.split (fun e => e.2.val) 5 _ (fun e _ => e.2.isLt) fun i hi => ?_
  refine box_count c (·.1) (·,bar i) (fun _ => rfl) ?_ ?_
  · rintro ⟨p,j⟩ ⟨⟨l,rfl⟩,rfl⟩; exact ⟨by rw [bar_val],rfl,small l.1⟩
  · intro a b d e
    have L := like_pose a b c d e
    have h := up_le (bar i) (pose a b 1 d e)
    have h2 : pose a b 1 d e 2 = 1 := rfl
    have t : up (bar i) (pose a b 1 d e) 2 ≤ 2 := by split at h <;> omega
    show (((genusBars g).Legal _ ∧ (genusBars g).Legal _) ∧ c = c) ∧ i % 5 = i ↔ _
    rw [L.legal hg (mid_le a b d e),(L.up (bar i)).legal hg t,eAt,Bool.and_eq_true]
    exact ⟨fun h => h.1.1,fun h => ⟨⟨h,rfl⟩,Nat.mod_eq_of_lt hi⟩⟩

theorem count_squares (hg : 2 ≤ g) :
    Count (IsSquare (genusBars g)) (sum (2*g-1) fun c => wF (win g c)) := by
  refine Count.split (fun u => u.1 2) _ _ ?_ fun c _ => ?_
  · intro u l
    have := (legal_iff.1 l.2.1).2.2.1
    show u.1 2 < _
    omega
  refine Count.split (fun u => u.2.1.val) 5 _ (fun u _ => u.2.1.isLt) fun i hi => ?_
  refine Count.split (fun u => u.2.2.val) 5 _ (fun u _ => u.2.2.isLt) fun j hj => ?_
  by_cases o : i < j
  · refine box_count c (·.1) (·,bar i,bar j) (fun _ => rfl) ?_ ?_
    · rintro ⟨p,i,j⟩ ⟨⟨⟨l,rfl⟩,rfl⟩,rfl⟩
      exact ⟨by rw [bar_val,bar_val],rfl,small l.2.1⟩
    · intro a b d e
      have L := like_pose a b c d e
      have h2 : pose a b 1 d e 2 = 1 := rfl
      have h := up_le (bar i) (pose a b 1 d e)
      have h' := up_le (bar j) (pose a b 1 d e)
      have h'' := up_le (bar j) (up (bar i) (pose a b 1 d e))
      have iv : (bar i).val = i := Nat.mod_eq_of_lt hi
      have jv : (bar j).val = j := Nat.mod_eq_of_lt hj
      have t : up (bar i) (pose a b 1 d e) 2 ≤ 2 := by split at h <;> omega
      have t' : up (bar j) (pose a b 1 d e) 2 ≤ 2 := by split at h' <;> omega
      have t'' : up (bar j) (up (bar i) (pose a b 1 d e)) 2 ≤ 2 := by
        by_cases e : bar i = 2
        · have e' : bar j ≠ 2 := by
            intro e'
            have := congrArg Fin.val (e.trans e'.symm)
            omega
          rw [if_pos e] at h; rw [if_neg e'] at h''; omega
        · rw [if_neg e] at h
          split at h'' <;> omega
      show (((bar i < bar j ∧ (genusBars g).Legal _ ∧ (genusBars g).Legal _ ∧
        (genusBars g).Legal _ ∧ (genusBars g).Legal _) ∧ c = c) ∧ i % 5 = i) ∧ j % 5 = j ↔ _
      rw [L.legal hg (mid_le a b d e),(L.up (bar i)).legal hg t,(L.up (bar j)).legal hg t',
        ((L.up (bar i)).up (bar j)).legal hg t'']
      simp only [fAt,Bool.and_eq_true,Nat.blt_eq]
      constructor
      · rintro ⟨⟨⟨⟨_,h1,h2,h3,h4⟩,_⟩,_⟩,_⟩
        exact ⟨⟨⟨⟨o,h1⟩,h2⟩,h3⟩,h4⟩
      · rintro ⟨⟨⟨⟨_,h1⟩,h2⟩,h3⟩,h4⟩
        exact ⟨⟨⟨⟨by show (bar i).val < (bar j).val; omega,h1,h2,h3,h4⟩,trivial⟩,iv⟩,jv⟩
  · have z : ∀ a b d e, fAt (win g c) i j a b d e = false := by
      intro a b d e
      have : Nat.blt i j = false := by
        rw [Bool.eq_false_iff,ne_eq,Nat.blt_eq]; exact o
      simp [fAt,this]
    have : box (fAt (win g c) i j) = 0 := by
      have e : fAt (win g c) i j = fun _ _ _ _ => false := by
        funext a b d e; exact z a b d e
      rw [e]; rfl
    rw [this]
    refine Count.zero ?_
    rintro ⟨p,i',j'⟩ ⟨⟨⟨l,_⟩,hi⟩,hj⟩
    have := l.1
    have hi : i'.val = i := hi
    have hj : j'.val = j := hj
    have : i'.val < j'.val := this
    omega

/-- The numbers of poses, edges and squares. -/
theorem counts (hg : 2 ≤ g) : ∃ V E F, Count (genusBars g).Legal V ∧
    Count (IsEdge (genusBars g)) E ∧ Count (IsSquare (genusBars g)) F ∧
    V + 6 + 8*((g+1)%2) = 70*g ∧ E + 16 + 16*((g+1)%2) = 144*g ∧ F + 8 + 8*((g+1)%2) = 72*g :=
  have t := fun c (hc : c ≤ 2*g-2) => tabs (win_mem hg hc)
  ⟨_,_,_,count_poses hg,count_edges hg,count_squares hg,fullV hg fun c hc => (t c hc).1,
    fullE hg fun c hc => (t c hc).2.1,fullF hg fun c hc => (t c hc).2.2⟩

end GenusBars
