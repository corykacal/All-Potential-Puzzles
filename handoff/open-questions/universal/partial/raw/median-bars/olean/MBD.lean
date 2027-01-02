-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBC

namespace MedianBars

open PairGates CornerContacts

universe u v w x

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

end MedianBars
