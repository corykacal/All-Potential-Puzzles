-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import LongPlays
import StepGraphs
import Unwind
import UnwindBars
/-!
When a helpful move is never wrong.

Straight bars with rules between pairs, as in PairGates.lean.

* `greedy`: if the median of three legal poses, taken bar by bar, is always legal, then a shortest
  play from `p` to a pose `q` that can be reached has as many moves as the places that the bars are
  away from their goals, added up. Every legal move that brings a bar nearer to its goal begins a
  shortest play, and as long as the goal is not reached there is such a move.
* `corner_moves`: this holds when every contact blocks a corner, that is, the poses in which one bar
  is at or beyond some place and another bar is at or beyond some place.
* `two_place_moves`: it holds for all rules between pairs when every bar has at most two places.
* `same_kind`: in both cases any two plays with the same ends deform into each other.
* `majority`, `no_lock`: if each visible bar is on above one cut, the settings that such a machine
  shows are closed under majority. So with any number of hidden bars it is never a lock for "at
  least one of k is on" with k at least 3.

`Moves` and `Distance` are those of LongPlays.lean and `Homotopic` is that of StepGraphs.lean.
See research/bars/three_positions.md.
-/

namespace SafeMoves

open PairGates
open LongPlays (Moves Distance)

section

variable {I : Type} {M : Machine I} {p q r t : I → Nat} {i j : I} {m : Nat}

/-! ## The median -/

/-- The median of three numbers. -/
def mid (a b c : Nat) : Nat := if a ≤ b then (if b ≤ c then b else if a ≤ c then c else a)
  else if a ≤ c then a else if b ≤ c then c else b

/-- The median of three poses, taken bar by bar. -/
def med (p q r : I → Nat) : I → Nat := fun i => mid (p i) (q i) (r i)

/-- The median of three legal poses is legal. -/
def Medians (M : Machine I) : Prop := ∀ p q r, M.Legal p → M.Legal q → M.Legal r →
  M.Legal (med p q r)

theorem mid_low {a b c n : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) : mid a b c ≤ n := by
  unfold mid; (repeat' split) <;> assumption

/-- Places at or beyond `a`, counted upwards or downwards. -/
def Beyond (up : Bool) (a x : Nat) : Prop := if up = true then a ≤ x else x ≤ a

/-- A contact between two bars that blocks a corner. -/
structure Contact (I : Type) where
  left : I
  right : I
  upLeft : Bool
  upRight : Bool
  atLeft : Nat
  atRight : Nat

/-- Bars with the given tracks and with the contacts in `S`, and no other rule. -/
def corners (top : I → Nat) (S : Contact I → Prop) : Machine I where
  top := top
  ok i j x y := ∀ c, S c → c.left = i → c.right = j →
    ¬ (Beyond c.upLeft c.atLeft x ∧ Beyond c.upRight c.atRight y)

/-- If the median is beyond a place, two of the three numbers are. -/
theorem mid_beyond {up : Bool} {a x y z : Nat} (h : Beyond up a (mid x y z)) :
    (Beyond up a x ∧ Beyond up a y) ∨ (Beyond up a y ∧ Beyond up a z) ∨
      (Beyond up a x ∧ Beyond up a z) := by
  unfold Beyond mid at *
  cases up <;> simp only [if_true, if_false, Bool.false_eq_true] at * <;>
    (repeat' split at h) <;> omega

theorem corner_medians (top : I → Nat) (S : Contact I → Prop) : Medians (corners top S) := by
  intro p q r lp lq lr
  refine ⟨fun i => mid_low (lp.low i) (lq.low i) (lr.low i),?_⟩
  intro i j ne c hc h1 h2 ⟨b1,b2⟩
  have hp := lp.fit i j ne c hc h1 h2
  have hq := lq.fit i j ne c hc h1 h2
  have hr := lr.fit i j ne c hc h1 h2
  rcases mid_beyond b1 with k | k | k <;> rcases mid_beyond b2 with l | l | l <;>
    first
    | exact hp ⟨k.1,l.1⟩
    | exact hq ⟨k.1,l.1⟩
    | exact hq ⟨k.2,l.1⟩
    | exact hq ⟨k.1,l.2⟩
    | exact hr ⟨k.2,l.2⟩
    | exact hq ⟨k.2,l.2⟩

theorem two_medians (two : ∀ i, M.top i ≤ 1) : Medians M := by
  intro p q r lp lq lr
  refine ⟨fun i => mid_low (lp.low i) (lq.low i) (lr.low i),?_⟩
  intro i j ne
  have some : (mid (p i) (q i) (r i) = p i ∧ mid (p j) (q j) (r j) = p j) ∨
      (mid (p i) (q i) (r i) = q i ∧ mid (p j) (q j) (r j) = q j) ∨
      (mid (p i) (q i) (r i) = r i ∧ mid (p j) (q j) (r j) = r j) := by
    have a1 := lp.low i; have a2 := lq.low i; have a3 := lr.low i; have a4 := two i
    have b1 := lp.low j; have b2 := lq.low j; have b3 := lr.low j; have b4 := two j
    have small : ∀ x, x ≤ 1 → x = 0 ∨ x = 1 := fun x h => by omega
    rcases small _ (Nat.le_trans a1 a4) with e1 | e1 <;>
    rcases small _ (Nat.le_trans a2 a4) with e2 | e2 <;>
    rcases small _ (Nat.le_trans a3 a4) with e3 | e3 <;>
    rcases small _ (Nat.le_trans b1 b4) with f1 | f1 <;>
    rcases small _ (Nat.le_trans b2 b4) with f2 | f2 <;>
    rcases small _ (Nat.le_trans b3 b4) with f3 | f3 <;>
    rw [e1,e2,e3,f1,f2,f3] <;> decide
  show M.ok i j (mid (p i) (q i) (r i)) (mid (p j) (q j) (r j))
  rcases some with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e,f]
  · exact lp.fit i j ne
  · exact lq.fit i j ne
  · exact lr.fit i j ne

/-! ## Helpful moves -/

/-- How far two places are apart. -/
def apart (a b : Nat) : Nat := (a - b) + (b - a)

/-- The places between `p` and `q`, added up over the bars in the list. -/
def far (bars : List I) (p q : I → Nat) : Nat := total (fun i => apart (p i) (q i)) bars

/-- The move from `p` to `t` shifts bar `i` by one place towards its place in `q`. -/
structure Helps (M : Machine I) (q : I → Nat) (i : I) (p t : I → Nat) : Prop where
  legal : M.Legal t
  slide : Slide i p t
  nearer : apart (t i) (q i) < apart (p i) (q i)

theorem far_self (bars : List I) (p : I → Nat) : far bars p p = 0 := by
  induction bars with
  | nil => rfl
  | cons i l ih =>
    have e : apart (p i) (p i) = 0 := by unfold apart; omega
    show apart (p i) (p i) + far l p p = 0
    rw [e,ih]

theorem far_zero {bars : List I} (h : far bars p q = 0) : ∀ i, i ∈ bars → p i = q i := by
  induction bars with
  | nil => intro _ m; cases m
  | cons j l ih =>
    have e : apart (p j) (q j) + far l p q = 0 := h
    intro i m
    cases m with
    | head => unfold apart at e; omega
    | tail _ m => exact ih (by omega) i m

/-- One move changes the sum by the change at the bar that moves. -/
theorem far_slide (q : I → Nat) (s : Slide i p t) : ∀ {bars : List I}, bars.Nodup →
    (i ∈ bars → far bars t q + apart (p i) (q i) = far bars p q + apart (t i) (q i)) ∧
    (i ∉ bars → far bars t q = far bars p q)
  | [], _ => ⟨fun m => (List.not_mem_nil _ m).elim,fun _ => rfl⟩
  | j :: l, nd => by
    obtain ⟨out,nd⟩ := List.nodup_cons.1 nd
    have ih := far_slide q s nd
    have ep : far (j :: l) p q = apart (p j) (q j) + far l p q := rfl
    have et : far (j :: l) t q = apart (t j) (q j) + far l t q := rfl
    rw [ep,et]
    by_cases e : j = i
    · subst e
      have := ih.2 out
      exact ⟨fun _ => by omega,fun n => absurd (.head _) n⟩
    · rw [s.rest j e]
      constructor
      · intro m
        cases m with
        | head => exact absurd rfl e
        | tail _ m => have := ih.1 m; omega
      · intro n
        have := ih.2 fun m => n (.tail _ m)
        omega

/-- At every pose some helpful move exists unless the goal is reached. -/
theorem some_help (mc : Medians M) (lp : M.Legal p) (lq : M.Legal q) (h : Steps M r q) :
    M.Legal r → med p r q = p → p = q ∨ ∃ i t, Helps M q i p t := by
  induction h with
  | stop r =>
    intro _ e
    left
    funext i
    have := congrFun e i
    unfold med mid at this
    (repeat' split at this) <;> omega
  | @slide a b q i _ lb s _ ih =>
    intro _ e
    by_cases same : med p b q = p
    · exact ih lq lb same
    · right
      have off : ∀ j, j ≠ i → med p b q j = p j := by
        intro j ne
        have := congrFun e j
        unfold med at this ⊢
        rw [s.rest j ne]; exact this
      have moved : med p b q i ≠ p i := by
        intro k
        apply same
        funext j
        by_cases ne : j = i
        · rw [ne]; exact k
        · exact off j ne
      have here := congrFun e i
      have one := s.one
      refine ⟨i,med p b q,mc p b q lp lb lq,⟨?_,off⟩,?_⟩
      · unfold med mid at *
        (repeat' split at here) <;> (repeat' split at moved) <;> (repeat' split) <;> omega
      · unfold med mid apart at *
        (repeat' split at here) <;> (repeat' split at moved) <;> (repeat' split) <;> omega

variable {bars : List I}

theorem help_far (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (h : Helps M q i p t) :
    far bars p q = far bars t q + 1 := by
  have a := (far_slide q h.slide nd).1 (all i)
  have b := h.slide.one
  have c := h.nearer
  unfold apart at a c
  omega

theorem moves_far (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (h : Moves M p m q) :
    far bars p q ≤ m := by
  induction h with
  | stop p => rw [far_self]; exact Nat.le_refl 0
  | @slide p t q i m _ _ s _ ih =>
    have a := (far_slide q s nd).1 (all i)
    have b := s.one
    unfold apart at a
    omega

theorem med_start (p q : I → Nat) : med p p q = p := by
  funext i
  unfold med mid
  (repeat' split) <;> omega

theorem help_moves (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M) (lq : M.Legal q) :
    ∀ n p, M.Legal p → Steps M p q → far bars p q = n → Moves M p n q := by
  intro n
  induction n with
  | zero =>
    intro p _ _ e
    have : p = q := funext fun i => far_zero e i (all i)
    subst this; exact .stop _
  | succ n ih =>
    intro p lp h e
    rcases some_help mc lp lq h lp (med_start p q) with k | ⟨i,t,k⟩
    · subst k; rw [far_self] at e; cases e
    · have := help_far nd all k
      exact .slide lp k.legal k.slide
        (ih t k.legal (.slide k.legal lp k.slide.back h) (by omega))

/-- **Greedy play.** The bars are listed once each. Let the median of three legal poses always be
legal and let the goal `q` be reachable from `p`.

1. A shortest play has as many moves as the bars are places away from their goals, added up.
2. Every legal move of a bar towards its goal begins a shortest play.
3. If the goal is not reached, there is such a move.
4. Shortest plays contain no other moves. -/
theorem greedy (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M) (lp : M.Legal p)
    (lq : M.Legal q) (h : Steps M p q) :
    Distance M p q (far bars p q) ∧
    (∀ i t, Helps M q i p t → ∃ n, far bars p q = n + 1 ∧ Distance M t q n) ∧
    (p ≠ q → ∃ i t, Helps M q i p t) ∧
    ∀ i t m, M.Legal t → Slide i p t → Moves M t m q → m + 1 = far bars p q →
      Helps M q i p t := by
  have short : ∀ r, M.Legal r → Steps M r q → Distance M r q (far bars r q) := fun r lr k =>
    ⟨help_moves nd all mc lq _ r lr k rfl,fun _ a => moves_far nd all a⟩
  refine ⟨short p lp h,?_,?_,?_⟩
  · intro i t k
    exact ⟨_,help_far nd all k,short t k.legal (.slide k.legal lp k.slide.back h)⟩
  · intro ne
    exact (some_help mc lp lq h lp (med_start p q)).resolve_left ne
  · intro i t m lt s k e
    refine ⟨lt,s,?_⟩
    have a := (far_slide q s nd).1 (all i)
    have b := moves_far nd all k
    omega

/-- **Giving up is safe.** If no legal move brings a bar nearer to its goal, and the goal is not
reached, then it cannot be reached. -/
theorem hopeless (mc : Medians M) (lp : M.Legal p) (lq : M.Legal q) (ne : p ≠ q)
    (none : ∀ i t, ¬ Helps M q i p t) : ¬ Steps M p q := fun h =>
  let ⟨i,t,k⟩ := (some_help mc lp lq h lp (med_start p q)).resolve_left ne
  none i t k

/-- **Corner contacts.** The greedy play works for any tracks and any set of corner contacts. -/
theorem corner_moves (top : I → Nat) (S : Contact I → Prop) (nd : bars.Nodup)
    (all : ∀ i, i ∈ bars) (lp : (corners top S).Legal p) (lq : (corners top S).Legal q)
    (h : Steps (corners top S) p q) :
    Distance (corners top S) p q (far bars p q) ∧
    (∀ i t, Helps (corners top S) q i p t →
      ∃ n, far bars p q = n + 1 ∧ Distance (corners top S) t q n) ∧
    (p ≠ q → ∃ i t, Helps (corners top S) q i p t) :=
  let ⟨a,b,c,_⟩ := greedy nd all (corner_medians top S) lp lq h
  ⟨a,b,c⟩

/-- **Two places.** With at most two places on every bar, any rules between pairs are allowed. The
shortest play has one move for each bar that stands differently. Every legal move that brings a bar
to its goal begins a shortest play, and there is one until the goal is reached. -/
theorem two_place_moves (two : ∀ i, M.top i ≤ 1) (nd : bars.Nodup) (all : ∀ i, i ∈ bars)
    (lp : M.Legal p) (lq : M.Legal q) (h : Steps M p q) :
    Distance M p q (total (fun i => if p i = q i then 0 else 1) bars) ∧
    (∀ i t, M.Legal t → Slide i p t → t i = q i →
      ∃ n, far bars p q = n + 1 ∧ Distance M t q n) ∧
    (p ≠ q → ∃ i t, M.Legal t ∧ Slide i p t ∧ t i = q i) := by
  obtain ⟨a,b,c,_⟩ := greedy nd all (two_medians two) lp lq h
  refine ⟨?_,?_,?_⟩
  · have : far bars p q = total (fun i => if p i = q i then 0 else 1) bars := by
      unfold far
      congr
      funext i
      have h1 := lp.low i; have h2 := lq.low i; have h3 := two i
      unfold apart
      split <;> omega
    rwa [← this]
  · intro i t lt s e
    refine b i t ⟨lt,s,?_⟩
    have := s.one
    unfold apart
    omega
  · intro ne
    obtain ⟨i,t,k⟩ := c ne
    refine ⟨i,t,k.legal,k.slide,?_⟩
    have h1 := lp.low i; have h2 := lq.low i; have h3 := two i; have h4 := k.legal.low i
    have h6 := k.nearer
    unfold apart at h6
    omega

/-! ## No idle loops -/

open StepGraphs UnwindBars

/-- A play in which every move helps. -/
inductive Down (M : Machine I) (q : I → Nat) : (I → Nat) → List (I → Nat) → Prop
  | stop : M.Legal q → Down M q q []
  | move {i p t α} : M.Legal p → Helps M q i p t → Down M q t α → Down M q p (t :: α)

theorem steps_of {α : List (I → Nat)} (h : Play near M.Legal p α q) : Steps M p q := by
  induction h with
  | stop _ => exact .stop _
  | move hp s k ih => obtain ⟨i,s⟩ := s; exact .slide hp k.first s ih

theorem down (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M) (lq : M.Legal q) :
    ∀ n p, M.Legal p → Steps M p q → far bars p q = n → ∃ α, Down M q p α := by
  intro n
  induction n with
  | zero =>
    intro p _ _ e
    have : p = q := funext fun i => far_zero e i (all i)
    subst this; exact ⟨[],.stop lq⟩
  | succ n ih =>
    intro p lp h e
    rcases some_help mc lp lq h lp (med_start p q) with k | ⟨i,t,k⟩
    · subst k; rw [far_self] at e; cases e
    · have := help_far nd all k
      obtain ⟨α,d⟩ := ih t k.legal (.slide k.legal lp k.slide.back h) (by omega)
      exact ⟨t :: α,.move lp k d⟩

/-- Two helpful moves of different bars can be made one after the other, in both orders. -/
theorem both (mc : Medians M) (lq : M.Legal q) {t t' : I → Nat} (ne : i ≠ j)
    (h : Helps M q i p t) (k : Helps M q j p t') :
    ∃ s, Helps M q j t s ∧ Helps M q i t' s := by
  have h1 := h.slide.one; have h2 := h.nearer
  have k1 := k.slide.one; have k2 := k.nearer
  have ti := k.slide.rest i ne
  have tj := h.slide.rest j ne.symm
  have at_i : med t t' q i = t i := by
    unfold med mid; unfold apart at h2
    rw [ti]
    (repeat' split) <;> omega
  have at_j : med t t' q j = t' j := by
    unfold med mid; unfold apart at k2
    rw [tj]
    (repeat' split) <;> omega
  have other : ∀ l, l ≠ i → l ≠ j → med t t' q l = p l := by
    intro l n1 n2
    have := congrFun (med_start p q) l
    unfold med at this ⊢
    rw [h.slide.rest l n1,k.slide.rest l n2]; exact this
  refine ⟨med t t' q,⟨mc _ _ _ h.legal k.legal lq,⟨?_,?_⟩,?_⟩,
    ⟨mc _ _ _ h.legal k.legal lq,⟨?_,?_⟩,?_⟩⟩
  · rw [at_j,tj]; exact k1
  · intro l n
    by_cases e : l = i
    · rw [e]; exact at_i
    · rw [other l e n,h.slide.rest l e]
  · rw [at_j,tj]; exact k2
  · rw [at_i,ti]; exact h1
  · intro l n
    by_cases e : l = j
    · rw [e]; exact at_j
    · rw [other l n e,k.slide.rest l e]
  · rw [at_i,ti]; exact h2

theorem down_same (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M) (lq : M.Legal q) :
    ∀ n p α β, far bars p q = n → Down M q p α → Down M q p β → Homotopic near M.Legal p α β := by
  intro n
  induction n with
  | zero =>
    intro p α β e h k
    cases h with
    | stop _ =>
      cases k with
      | stop _ => exact .refl _ _
      | move _ k _ => have := help_far nd all k; omega
    | move _ h _ => have := help_far nd all h; omega
  | succ n ih =>
    intro p α β e h k
    cases h with
    | stop _ => rw [far_self] at e; cases e
    | @move i _ t α lp h dh =>
      cases k with
      | stop _ => rw [far_self] at e; cases e
      | @move j _ t' β _ k dk =>
        have e1 := help_far nd all h
        have e2 := help_far nd all k
        have play : ∀ {p α}, Down M q p α → Steps M p q := by
          intro p α d
          induction d with
          | stop _ => exact .stop _
          | move l h _ ih => exact .slide l h.legal h.slide ih
        by_cases ij : i = j
        · subst ij
          have : t = t' := by
            funext l
            by_cases n : l = i
            · subst n
              have a1 := h.slide.one; have a2 := h.nearer
              have b1 := k.slide.one; have b2 := k.nearer
              unfold apart at a2 b2
              omega
            · rw [h.slide.rest l n,k.slide.rest l n]
          subst this
          exact .cons h.legal ⟨i,h.slide⟩ (ih t α β (by omega) dh dk)
        · obtain ⟨s,hs,ks⟩ := both mc lq ij h k
          obtain ⟨γ,d⟩ := down nd all mc lq _ s hs.legal
            (.slide hs.legal h.legal hs.slide.back (play dh)) rfl
          have a := ih t α (s :: γ) (by omega) dh (.move h.legal hs d)
          have b := ih t' β (s :: γ) (by omega) dk (.move k.legal ks d)
          have sq : Homotopic near M.Legal p (t :: s :: γ) (t' :: s :: γ) :=
            .square γ h.legal hs.legal k.legal ⟨_,h.slide⟩ ⟨_,hs.slide⟩ ⟨_,k.slide⟩ ⟨_,ks.slide⟩
          exact (Homotopic.cons h.legal ⟨i,h.slide⟩ a).trans
            (sq.trans (Homotopic.cons k.legal ⟨j,k.slide⟩ b).symm)

theorem shrink_down (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M)
    {α : List (I → Nat)} (h : Play near M.Legal p α q) :
    ∀ β, Down M q p β → Homotopic near M.Legal p α β := by
  induction h with
  | stop lq =>
    intro β k
    exact down_same nd all mc lq _ _ _ _ rfl (.stop lq) k
  | @move p t q α lp s k ih =>
    intro β dp
    obtain ⟨i,s⟩ := s
    have lt := k.first
    have lq := k.last
    obtain ⟨γ,dt⟩ := down nd all mc lq _ t lt (steps_of k) rfl
    have a : Homotopic near M.Legal p (t :: α) (t :: γ) := .cons lt ⟨i,s⟩ (ih γ dt)
    refine a.trans ?_
    by_cases c : apart (t i) (q i) < apart (p i) (q i)
    · exact down_same nd all mc lq _ _ _ _ rfl (.move lp ⟨lt,s,c⟩ dt) dp
    · have back : Helps M q i t p := ⟨lp,s.back,by
        have := s.one
        unfold apart at c ⊢
        omega⟩
      have b := down_same nd all mc lq _ _ _ _ rfl dt (.move lt back dp)
      exact (Homotopic.cons lt ⟨i,s⟩ b).trans (.back β lt ⟨i,s⟩)

/-- **No idle loops.** If medians of legal poses are legal, any two plays with the same ends deform
into each other by exchanging two moves across a legal square and by undoing a move. -/
theorem same_kind (nd : bars.Nodup) (all : ∀ i, i ∈ bars) (mc : Medians M)
    {α β : List (I → Nat)} (h : Play near M.Legal p α q) (k : Play near M.Legal p β q) :
    Homotopic near M.Legal p α β := by
  obtain ⟨γ,d⟩ := down nd all mc h.last _ p h.first (steps_of h) rfl
  exact (shrink_down nd all mc h γ d).trans (shrink_down nd all mc k γ d).symm

/-- The state that at least two of three switches have. -/
def most (x y z : Bool) : Bool := (x && y) || (y && z) || (x && z)

/-- **Majority.** Let medians of legal poses be legal and let each visible bar be off up to one
cut and on above it. Then the majority of three allowed settings is allowed. Hidden bars do not
matter, and nothing is asked about moves. -/
theorem majority {W : Type} (mc : Medians M) {d : View W I} {cut : W → Nat}
    (one : ∀ v x, d.on v x = decide (cut v < x)) {A : (W → Bool) → Prop} (ex : Realizes M d A)
    {s t u : W → Bool} (hs : A s) (ht : A t) (hu : A u) : A fun v => most (s v) (t v) (u v) := by
  obtain ⟨p,lp,hp⟩ := ex.full hs
  obtain ⟨q,lq,hq⟩ := ex.full ht
  obtain ⟨r,lr,hr⟩ := ex.full hu
  have : d.read (med p q r) = fun v => most (s v) (t v) (u v) := by
    subst hp; subst hq; subst hr
    funext v
    show d.on v (mid _ _ _) = most (d.on v _) (d.on v _) (d.on v _)
    simp only [one]
    by_cases a : cut v < p (d.bar v) <;> by_cases b : cut v < q (d.bar v) <;>
      by_cases c : cut v < r (d.bar v) <;> simp only [a,b,c,decide_True,decide_False] <;>
      simp only [most,Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false,Bool.and_self,
        decide_eq_true_eq,decide_eq_false_iff_not] <;>
      unfold mid <;> (repeat' split) <;> omega
  exact this ▸ ex.sound (mc p q r lp lq lr)

/-- **No lock.** So such a machine never realizes "at least one is on" for three or more switches,
with any number of hidden bars. -/
theorem no_lock {W : Type} (mc : Medians M) {d : View W I} {cut : W → Nat}
    (one : ∀ v x, d.on v x = decide (cut v < x)) {a b c : W} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ¬ Realizes M d Some := by
  letI : DecidableEq W := Classical.typeDecidableEq W
  intro ex
  have lone : ∀ v : W, Some fun w : W => decide (w = v) := fun v => ⟨v,by simp⟩
  obtain ⟨v,hv⟩ := majority mc one ex (lone a) (lone b) (lone c)
  by_cases e1 : v = a
  · subst e1; simp [most,ab,ac] at hv
  · by_cases e2 : v = b
    · subst e2; simp [most,e1,bc] at hv
    · simp [most,e1,e2] at hv

/-- Two places on every bar, hidden ones included, never make a lock. -/
theorem two_places_no_lock {W : Type} (two : ∀ i, M.top i ≤ 1) {d : View W I} {cut : W → Nat}
    (one : ∀ v x, d.on v x = decide (cut v < x)) {a b c : W} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ¬ Realizes M d Some := no_lock (two_medians two) one ab ac bc

/-- Corner contacts never make a lock, with tracks of any length. -/
theorem corners_no_lock {W : Type} (top : I → Nat) (S : Contact I → Prop) {d : View W I}
    {cut : W → Nat} (one : ∀ v x, d.on v x = decide (cut v < x)) {a b c : W} (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) : ¬ Realizes (corners top S) d Some :=
  no_lock (corner_medians top S) one ab ac bc

end

end SafeMoves
