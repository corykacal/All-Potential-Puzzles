-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LongPlays
/-!
A shortest play of bars that object only in pairs cannot be longer than (n+1)g^n - 1 moves, when
each of the n bars has at most g gaps, that is at most g+1 places.

* `near_play`: if every bar crossed the same gap last at two times of a play, then the two poses
  are at most n moves apart. A bar that has not moved yet counts with the gap it crosses first.
* `short_play`: the bound (n+1)g^n for every shortest play.
* `three_places`: with three places every shortest play has fewer than (n+1)2^n moves, and for
  every n some machine needs 2(2^n-1) moves.

`Machine`, `Legal` and `Slide` are those of PairGates.lean, `Moves` and `Distance` those of
LongPlays.lean. See research/bars/longest_plays.md.
-/

namespace ShortPlays

open PairGates LongPlays

/-! ## Counting -/

theorem pigeon : ∀ (N : Nat) (f : Nat → Nat), (∀ a, a ≤ N → f a < N) →
    ∃ a b, a < b ∧ b ≤ N ∧ f a = f b
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N+1, f, h => by
    by_cases e : ∃ a, a ≤ N ∧ f a = f (N+1)
    · obtain ⟨a,la,ea⟩ := e
      exact ⟨a,N+1,by omega,Nat.le_refl _,ea⟩
    · have ne : ∀ a, a ≤ N → f a ≠ f (N+1) := fun a la ea => e ⟨a,la,ea⟩
      have top := h (N+1) (Nat.le_refl _)
      obtain ⟨a,b,lab,lb,eq⟩ := pigeon N (fun a => if f a = N then f (N+1) else f a) (by
        intro a la
        have := h a (by omega)
        have := ne a la
        show (if f a = N then f (N+1) else f a) < N
        split <;> omega)
      refine ⟨a,b,lab,by omega,?_⟩
      have na := ne a (by omega)
      have nb := ne b lb
      replace eq : (if f a = N then f (N+1) else f a) = (if f b = N then f (N+1) else f b) := eq
      split at eq <;> split at eq <;> omega

/-- The digits of `f` below `n` read as one number. -/
def code (g : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => code g n f * g + f n

theorem code_lt {g : Nat} {f : Nat → Nat} : ∀ n, (∀ j, j < n → f j < g) → code g n f < g^n
  | 0, _ => Nat.one_pos
  | n+1, h => by
    have a := code_lt n fun j hj => h j (by omega)
    have b := h n (by omega)
    have c : (code g n f + 1) * g ≤ g^n * g := Nat.mul_le_mul_right g a
    rw [Nat.add_mul, Nat.one_mul] at c
    show code g n f * g + f n < g^(n+1)
    rw [Nat.pow_succ]
    omega

theorem code_inj {g : Nat} {f h : Nat → Nat} : ∀ n, (∀ j, j < n → f j < g) →
    (∀ j, j < n → h j < g) → code g n f = code g n h → ∀ j, j < n → f j = h j
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n+1, lf, lh, e, j, hj => by
    have a := lf n (by omega)
    have b := lh n (by omega)
    replace e : code g n f * g + f n = code g n h * g + h n := e
    have last : f n = h n := by
      have l : (g * code g n f + f n) % g = f n := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt a]
      have r : (g * code g n h + h n) % g = h n := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt b]
      rw [← l,← r,Nat.mul_comm g,Nat.mul_comm g,e]
    by_cases k : j = n
    · rw [k]; exact last
    · have pos : 0 < g := by omega
      have rest : code g n f = code g n h := by
        have : code g n f * g = code g n h * g := by omega
        exact Nat.eq_of_mul_eq_mul_right pos this
      exact code_inj n (fun j hj => lf j (by omega)) (fun j hj => lh j (by omega)) rest j (by omega)

/-! ## Two close poses -/

section
variable {n : Nat} {M : Machine (Fin n)} {p q r x : Fin n → Nat}

/-- No set of bars blocks itself on the way from `p` to `q`. -/
def Loose (M : Machine (Fin n)) (p q : Fin n → Nat) : Prop :=
  ∀ S : Fin n → Prop, (∃ i, S i) → (∀ i, S i → p i ≠ q i) →
    ∃ i, S i ∧ ∀ j, S j → j ≠ i → M.ok i j (q i) (p j) ∧ M.ok j i (p j) (q i)

theorem loose_play (lq : M.Legal q) (near : ∀ i, p i = q i ∨ q i = p i + 1 ∨ p i = q i + 1)
    (free : Loose M p q) : ∀ d x, M.Legal x → (∀ i, x i = q i ∨ x i = p i) →
    gap n (ext x) (ext q) = d → Moves M x d q := by
  intro d
  induction d with
  | zero =>
    intro x _ _ e
    have : x = q := by
      funext i
      have := gap_zero n e i.val i.isLt
      rwa [ext_fin,ext_fin] at this
    subst this
    exact .stop _
  | succ d ih =>
    intro x lx mix e
    have some : ∃ i, x i ≠ q i := by
      apply Classical.byContradiction
      intro none
      have : x = q := by
        funext i
        apply Classical.byContradiction
        intro ne
        exact none ⟨i,ne⟩
      rw [this,gap_self] at e
      omega
    obtain ⟨i,ne,can⟩ := free (fun i => x i ≠ q i) some (by
      intro i ne
      have := mix i
      intro same
      omega)
    replace ne : x i ≠ q i := ne
    have at_p : x i = p i := (mix i).resolve_left ne
    have ly : M.Legal (put i (q i) x) := by
      constructor
      · intro j
        by_cases h : j = i
        · subst h; rw [put_same]; exact lq.low j
        · rw [put_other h]; exact lx.low j
      · intro a b ab
        by_cases ha : a = i
        · subst ha
          rw [put_same,put_other (Ne.symm ab)]
          by_cases hb : x b = q b
          · rw [hb]; exact lq.fit a b ab
          · rw [(mix b).resolve_left hb]; exact (can b hb (Ne.symm ab)).1
        · by_cases hb : b = i
          · subst hb
            rw [put_same,put_other ab]
            by_cases ha : x a = q a
            · rw [ha]; exact lq.fit a b ab
            · rw [(mix a).resolve_left ha]; exact (can a ha ab).2
          · rw [put_other ha,put_other hb]; exact lx.fit a b ab
    have sl : Slide i x (put i (q i) x) := by
      constructor
      · rw [put_same]; have := near i; omega
      · intro j h; exact put_other h _ _
    have drop := gap_drop (f := ext x) (g := ext q) (h := ext (put i (q i) x)) n i.isLt
      (fun j hj h => by
        rw [ext_lt _ hj,ext_lt _ hj]
        exact put_other (fun e => h (congrArg Fin.val e)) _ _)
      (by rw [ext_fin,ext_fin]; exact ne) (by rw [ext_fin,ext_fin,put_same])
    refine .slide lx ly sl (ih _ ly ?_ (by omega))
    intro j
    by_cases h : j = i
    · subst h; exact .inl (put_same _ _ _)
    · rw [put_other h]; exact mix j

end

/-! ## Plays as sequences -/

/-- A play of `m` moves as a sequence of poses. -/
structure Track {n : Nat} (M : Machine (Fin n)) (m : Nat) (P : Nat → Fin n → Nat) : Prop where
  legal : ∀ t, t ≤ m → M.Legal (P t)
  step : ∀ t, t < m → ∃ i, Slide i (P t) (P (t+1))

theorem moves_track {n : Nat} {M : Machine (Fin n)} {p q : Fin n → Nat} {m : Nat}
    (a : Moves M p m q) : M.Legal p → ∃ P, Track M m P ∧ P 0 = p ∧ P m = q := by
  induction a with
  | stop p =>
    intro lp
    exact ⟨fun _ => p,⟨fun _ _ => lp,fun t h => absurd h (Nat.not_lt_zero _)⟩,rfl,rfl⟩
  | @slide p q r i m lp lq s _ ih =>
    intro _
    obtain ⟨P,tr,a,b⟩ := ih lq
    refine ⟨fun t => match t with | 0 => p | t+1 => P t,⟨?_,?_⟩,rfl,b⟩
    · intro t h
      cases t with
      | zero => exact lp
      | succ t => exact tr.legal t (by omega)
    · intro t h
      cases t with
      | zero => exact ⟨i,by show Slide i p (P 0); rw [a]; exact s⟩
      | succ t => exact tr.step t (by omega)

section
variable {n : Nat} {M : Machine (Fin n)} {P : Nat → Fin n → Nat} {m g : Nat}

theorem Track.part (tr : Track M m P) : ∀ k t, t + k ≤ m → Moves M (P t) k (P (t+k))
  | 0, t, _ => .stop _
  | k+1, t, h => by
    obtain ⟨i,s⟩ := tr.step t (by omega)
    have := tr.part k (t+1) (by omega)
    rw [show t + (k+1) = t+1+k by omega]
    exact .slide (tr.legal t (by omega)) (tr.legal (t+1) (by omega)) s this

/-- At most one bar moves in a step, and it moves by one place. -/
theorem Track.one (tr : Track M m P) {t : Nat} (h : t < m) {i : Fin n} (mv : P (t+1) i ≠ P t i) :
    (P (t+1) i = P t i + 1 ∨ P t i = P (t+1) i + 1) ∧ ∀ j, j ≠ i → P (t+1) j = P t j := by
  obtain ⟨k,s⟩ := tr.step t h
  have : i = k := by
    apply Classical.byContradiction
    intro ne
    exact mv (s.rest i ne)
  subst this
  exact ⟨s.one,s.rest⟩

/-! ## The gap that a bar crossed last -/

/-- The gap that bar `i` crosses first from time `t` on, looking at `f` further steps. -/
def first (P : Nat → Fin n → Nat) (g : Nat) (i : Fin n) : Nat → Nat → Nat
  | 0, t => min (P t i) (g-1)
  | f+1, t => if P (t+1) i = P t i then first P g i f (t+1) else min (P t i) (P (t+1) i)

/-- The gap that bar `i` crossed last before time `t`, or the one it will cross first. -/
def last (P : Nat → Fin n → Nat) (g m : Nat) (i : Fin n) : Nat → Nat
  | 0 => first P g i m 0
  | t+1 => if P (t+1) i = P t i then last P g m i t else min (P t i) (P (t+1) i)

theorem first_ends (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) (i : Fin n) :
    ∀ f t, t + f ≤ m → first P g i f t < g ∧
      (P t i = first P g i f t ∨ P t i = first P g i f t + 1)
  | 0, t, h => by
    have := (tr.legal t (by omega)).low i
    have := low i
    unfold first
    omega
  | f+1, t, h => by
    have a := (tr.legal t (by omega)).low i
    have b := (tr.legal (t+1) (by omega)).low i
    have c := low i
    unfold first
    by_cases e : P (t+1) i = P t i
    · rw [if_pos e]
      have := first_ends tr pos low i f (t+1) (by omega)
      rwa [e] at this
    · rw [if_neg e]
      have := (tr.one (by omega) e).1
      omega

theorem last_ends (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) (i : Fin n) :
    ∀ t, t ≤ m → last P g m i t < g ∧ (P t i = last P g m i t ∨ P t i = last P g m i t + 1)
  | 0, h => by unfold last; exact first_ends tr pos low i m 0 (by omega)
  | t+1, h => by
    have a := (tr.legal t (by omega)).low i
    have b := (tr.legal (t+1) (by omega)).low i
    have c := low i
    unfold last
    by_cases e : P (t+1) i = P t i
    · rw [if_pos e,e]
      exact last_ends tr pos low i t (by omega)
    · rw [if_neg e]
      have := (tr.one (by omega) e).1
      omega

theorem first_move (i : Fin n) : ∀ f t s, t ≤ s → s < t + f →
    (∀ a, t ≤ a → a < s → P (a+1) i = P a i) → P (s+1) i ≠ P s i →
    first P g i f t = min (P s i) (P (s+1) i)
  | 0, t, s, h, k, _, _ => absurd k (by omega)
  | f+1, t, s, h, k, rest, mv => by
    unfold first
    by_cases e : t = s
    · subst e; rw [if_neg mv]
    · rw [if_pos (rest t (Nat.le_refl _) (by omega))]
      exact first_move i f (t+1) s (by omega) (by omega)
        (fun a ha hs => rest a (by omega) hs) mv

/-- A bar that rests keeps its place and its last gap. -/
theorem rest_keeps (i : Fin n) : ∀ k a, (∀ b, a ≤ b → b < a + k → P (b+1) i = P b i) →
    P (a+k) i = P a i ∧ last P g m i (a+k) = last P g m i a
  | 0, a, _ => ⟨rfl,rfl⟩
  | k+1, a, h => by
    have ih := rest_keeps i k a fun b hb hk => h b hb (by omega)
    have e := h (a+k) (by omega) (by omega)
    constructor
    · rw [show a + (k+1) = a+k+1 by omega,e]; exact ih.1
    · rw [show a + (k+1) = a+k+1 by omega]
      show (if P (a+k+1) i = P (a+k) i then last P g m i (a+k) else _) = _
      rw [if_pos e]; exact ih.2

/-- The last move of a bar of `S` before time `t`, if there is one. -/
theorem last_time (S : Fin n → Prop) : ∀ t,
    (∀ a, a < t → ∀ j, S j → P (a+1) j = P a j) ∨
    ∃ s i, s < t ∧ S i ∧ P (s+1) i ≠ P s i ∧ ∀ a, s < a → a < t → ∀ j, S j → P (a+1) j = P a j
  | 0 => .inl fun a h => absurd h (Nat.not_lt_zero _)
  | t+1 => by
    by_cases e : ∃ i, S i ∧ P (t+1) i ≠ P t i
    · obtain ⟨i,si,mv⟩ := e
      exact .inr ⟨t,i,by omega,si,mv,fun a h k => absurd h (by omega)⟩
    · have same : ∀ j, S j → P (t+1) j = P t j := by
        intro j sj
        apply Classical.byContradiction
        intro ne
        exact e ⟨j,sj,ne⟩
      cases last_time S t with
      | inl h =>
        refine .inl fun a ha j sj => ?_
        by_cases k : a = t
        · rw [k]; exact same j sj
        · exact h a (by omega) j sj
      | inr h =>
        obtain ⟨s,i,lt,si,mv,h⟩ := h
        refine .inr ⟨s,i,by omega,si,mv,fun a ha hb j sj => ?_⟩
        by_cases k : a = t
        · rw [k]; exact same j sj
        · exact h a ha (by omega) j sj

/-- The first move of a bar of `S` from time `t` on. -/
theorem first_time (S : Fin n → Prop) : ∀ k t, (∃ i, S i ∧ P (t+k) i ≠ P t i) →
    ∃ s i, t ≤ s ∧ s < t+k ∧ S i ∧ P (s+1) i ≠ P s i ∧
      ∀ a, t ≤ a → a < s → ∀ j, S j → P (a+1) j = P a j
  | 0, t, h => by obtain ⟨i,_,ne⟩ := h; exact absurd rfl ne
  | k+1, t, h => by
    by_cases e : ∃ i, S i ∧ P (t+1) i ≠ P t i
    · obtain ⟨i,si,mv⟩ := e
      exact ⟨t,i,Nat.le_refl _,by omega,si,mv,fun a h k => absurd h (by omega)⟩
    · have same : ∀ j, S j → P (t+1) j = P t j := by
        intro j sj
        apply Classical.byContradiction
        intro ne
        exact e ⟨j,sj,ne⟩
      obtain ⟨i,si,ne⟩ := h
      obtain ⟨s,i,ls,lt,si,mv,rest⟩ := first_time S k (t+1)
        ⟨i,si,by rw [same i si,show t+1+k = t+(k+1) by omega]; exact ne⟩
      refine ⟨s,i,by omega,by omega,si,mv,fun a ha hs j sj => ?_⟩
      by_cases q : a = t
      · rw [q]; exact same j sj
      · exact rest a (by omega) hs j sj

/-- Equal last gaps at two times exclude sets of bars that block themselves. -/
theorem same_gaps (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u : Nat}
    (tu : t < u) (um : u ≤ m) (same : ∀ i, last P g m i t = last P g m i u) :
    Loose M (P t) (P u) := by
  intro S some diff
  have ends : ∀ i, S i → (P t i = last P g m i t ∧ P u i = last P g m i t + 1) ∨
      (P t i = last P g m i t + 1 ∧ P u i = last P g m i t) := by
    intro i si
    have a := (last_ends tr pos low i t (by omega)).2
    have b := (last_ends tr pos low i u um).2
    have c := same i
    have d := diff i si
    omega
  cases last_time (P := P) S t with
  | inr h =>
    obtain ⟨s,i,lt,si,mv,rest⟩ := h
    have keep : ∀ j, S j → P t j = P (s+1) j ∧ last P g m j t = last P g m j (s+1) := by
      intro j sj
      have := rest_keeps (P := P) (g := g) (m := m) j (t-(s+1)) (s+1)
        fun b hb hk => rest b (by omega) (by omega) j sj
      rwa [show s+1+(t-(s+1)) = t by omega] at this
    have one := tr.one (by omega) mv
    have gapi : last P g m i t = min (P s i) (P (s+1) i) := by
      rw [(keep i si).2]
      show (if P (s+1) i = P s i then _ else _) = _
      rw [if_neg mv]
    have qi : P s i = P u i := by
      have := ends i si
      have := (keep i si).1
      have := one.1
      omega
    refine ⟨i,si,fun j sj ne => ?_⟩
    have pj : P s j = P t j := by rw [(keep j sj).1]; exact (one.2 j ne).symm
    have leg := tr.legal s (by omega)
    rw [← qi,← pj]
    exact ⟨leg.fit i j (Ne.symm ne),leg.fit j i ne⟩
  | inl none =>
    obtain ⟨i,si⟩ := some
    obtain ⟨s,i,ls,lt,si,mv,rest⟩ := first_time (P := P) S (u-t) t
      ⟨i,si,by rw [show t+(u-t) = u by omega]; exact Ne.symm (diff i si)⟩
    have keep : ∀ j, S j → P s j = P t j := by
      intro j sj
      have := (rest_keeps (P := P) (g := g) (m := m) j (s-t) t
        fun b hb hk => rest b hb (by omega) j sj).1
      rwa [show t+(s-t) = s by omega] at this
    have start := (rest_keeps (P := P) (g := g) (m := m) i t 0
      fun b _ hk => none b (by omega) i si).2
    rw [Nat.zero_add] at start
    have gapi : last P g m i t = min (P s i) (P (s+1) i) := by
      rw [start]
      show first P g i m 0 = _
      refine first_move i m 0 s (Nat.zero_le _) (by omega) (fun a _ ha => ?_) mv
      by_cases h : a < t
      · exact none a h i si
      · exact rest a (by omega) ha i si
    have one := tr.one (by omega) mv
    have qi : P (s+1) i = P u i := by
      have := ends i si
      have := keep i si
      have := one.1
      omega
    refine ⟨i,si,fun j sj ne => ?_⟩
    have pj : P (s+1) j = P t j := by rw [one.2 j ne]; exact keep j sj
    have leg := tr.legal (s+1) (by omega)
    rw [← qi,← pj]
    exact ⟨leg.fit i j (Ne.symm ne),leg.fit j i ne⟩

/-- If every bar crossed the same gap last at two times of a play, the poses are close. -/
theorem near_play (tr : Track M m P) (pos : 0 < g) (low : ∀ i, M.top i ≤ g) {t u : Nat}
    (tu : t < u) (um : u ≤ m) (same : ∀ i, last P g m i t = last P g m i u) :
    ∃ k, k ≤ n ∧ Moves M (P t) k (P u) := by
  refine ⟨_,gap_le _ _ n,loose_play (p := P t) (tr.legal u um) (fun i => ?_)
    (same_gaps tr pos low tu um same) _ (P t) (tr.legal t (by omega)) (fun _ => .inr rfl) rfl⟩
  have a := (last_ends tr pos low i t (by omega)).2
  have b := (last_ends tr pos low i u um).2
  have c := same i
  omega

end

/-! ## The bound -/

/-- A shortest play of `n` bars with at most `g+1` places each has fewer than `(n+1)g^n` moves. -/
theorem short_play {n g d : Nat} (M : Machine (Fin n)) (pos : 0 < g) (low : ∀ i, M.top i ≤ g)
    {p q : Fin n → Nat} (lp : M.Legal p) (h : Distance M p q d) : d < (n+1) * g^n := by
  apply Classical.byContradiction
  intro big
  obtain ⟨P,tr,a,b⟩ := moves_track h.1 lp
  have inside : ∀ a, a ≤ g^n → a * (n+1) ≤ d := by
    intro a ha
    have : a * (n+1) ≤ g^n * (n+1) := Nat.mul_le_mul_right _ ha
    rw [Nat.mul_comm (n+1)] at big
    omega
  have digit : ∀ t, t ≤ d → ∀ j, j < n → ext (fun i => last P g d i t) j < g := by
    intro t ht j hj
    rw [ext_lt _ hj]
    exact (last_ends tr pos low ⟨j,hj⟩ t ht).1
  obtain ⟨x,y,xy,hy,same⟩ := pigeon (g^n)
    (fun a => code g n (ext fun i => last P g d i (a*(n+1))))
    fun a ha => code_lt n (digit _ (inside a ha))
  have eq := code_inj n (digit _ (inside x (by omega))) (digit _ (inside y hy)) same
  have ly := inside y hy
  have apart : x*(n+1) + (n+1) ≤ y*(n+1) := by
    have : (x+1)*(n+1) ≤ y*(n+1) := Nat.mul_le_mul_right _ xy
    rwa [Nat.add_mul,Nat.one_mul] at this
  obtain ⟨k,hk,mid⟩ := near_play tr pos low (t := x*(n+1)) (u := y*(n+1)) (by omega) ly (by
    intro i
    have := eq i.val i.isLt
    rwa [ext_fin,ext_fin] at this)
  have one := tr.part (x*(n+1)) 0 (by omega)
  have two := tr.part (d - y*(n+1)) (y*(n+1)) (by omega)
  rw [Nat.zero_add,a] at one
  rw [show y*(n+1) + (d - y*(n+1)) = d by omega,b] at two
  have := h.2 _ ((one.join mid).join two)
  omega

/-- With three places per bar the longest shortest play has between `2(2^n-1)` and `(n+1)2^n-1`
moves. -/
theorem three_places (n : Nat) :
    (∀ (M : Machine (Fin n)) (p q : Fin n → Nat) (d : Nat), (∀ i, M.top i ≤ 2) → M.Legal p →
      Distance M p q d → d < (n+1) * 2^n) ∧
    ∃ (M : Machine (Fin n)) (p q : Fin n → Nat), (∀ i, M.top i ≤ 2) ∧ M.Legal p ∧
      Distance M p q (2 * (2^n - 1)) :=
  ⟨fun M p q d low lp h => short_play M (by omega) low lp h,
    rings n,allOut n,lastIn n,fun _ => Nat.le_refl 2,allOut_legal,rings_length n⟩

end ShortPlays
