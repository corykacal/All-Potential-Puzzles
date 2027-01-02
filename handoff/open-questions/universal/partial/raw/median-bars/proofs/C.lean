-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBB

namespace MedianBars

open PairGates CornerContacts

universe u v w x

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

end MedianBars
