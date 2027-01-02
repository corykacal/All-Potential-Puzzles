-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LongPlays
/-!
Straight bars whose contacts block only corners. Greedy play is never wrong, and this is the only
way a machine with rules between pairs can have that property.

A contact is a corner if it forbids exactly the poses in which one bar is at or beyond a position
`a` and another bar is at or beyond a position `b`. Beyond may mean higher or lower. `Corners M`
says that every blocked pair of positions lies in such a corner that is blocked as a whole. So two
bars may share several corners. A helpful move is a legal move that brings a bar nearer to its
goal position.

* `corner_median`: the median of three legal poses, taken bar by bar, is legal.
* `median_joined`: if the three poses are joined by plays, so is their median.
* `corner_contacts`: two joined poses are exactly as many moves apart as the distances of the
  single bars add up to. As long as the goal is not reached there is a helpful move. After every
  helpful move the goal is still reachable and exactly one move nearer.
* `greedy_ends`: helpful moves made in any order end only at the goal, after the fewest moves.
* `greedy_fails`: if they end elsewhere, the goal cannot be reached at all.
* `two_corners`, `two_places_safe`: every contact between bars with two positions is a corner.
* `wrong_step`: a bar with two positions, a bar with three and one blocked pair. Here a helpful
  move can be wrong. It makes the way longer by one instead of shorter by one.
* `greedy_iff`, `connected_greedy_iff`, `greedy_tight`: the converse. If there is always a helpful
  move, the poses that can be reached are those of a machine with corner contacts.
* `greedy_median_iff`, `greedy_distance_iff`: the same property by medians and by distances.

`Machine`, `Legal`, `Slide` and `Steps` are those of PairGates.lean, `Moves` and `Distance` those
of LongPlays.lean. A step moves one bar by one position and can be undone. Nothing is said about
where the studs lie. See research/bars/three_positions.md.
-/

namespace CornerContacts

open PairGates LongPlays

universe u

/-! ## Distances and medians of positions -/

/-- How far two positions of one bar are apart. -/
def apart (a b : Nat) : Nat := (a - b) + (b - a)

/-- The middle one of three positions. -/
def med (a b c : Nat) : Nat := max (min a b) (min (max a b) c)

/-- `x` is at `a` or beyond it, upward or downward. -/
def beyond : Bool → Nat → Nat → Prop
  | true, a, x => a ≤ x
  | false, a, x => x ≤ a

/-- `x` lies between `a` and `b`, ends included. -/
def between (x a b : Nat) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

theorem med_two {a b c x : Nat} {u : Bool} (h : beyond u x (med a b c)) :
    (beyond u x a ∧ beyond u x b) ∨ (beyond u x a ∧ beyond u x c) ∨
      (beyond u x b ∧ beyond u x c) := by
  cases u <;> simp only [beyond, med] at * <;> omega

theorem med_first (a c : Nat) : med a a c = a := by unfold med; omega

theorem med_last (a c : Nat) : med a c c = c := by unfold med; omega

theorem med_le {a b c m : Nat} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) : med a b c ≤ m := by
  unfold med; omega

section
variable {I : Type u} {M N : Machine I} {p q r s t : I → Nat} {i j : I} {k m : Nat}

/-- The distances of the single bars, added over a list of bars. -/
def far (p q : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => apart (p i) (q i) + far p q l

/-- The median of three poses, taken bar by bar. -/
def mid (p r q : I → Nat) : I → Nat := fun i => med (p i) (r i) (q i)

theorem far_self (p : I → Nat) : ∀ l : List I, far p p l = 0
  | [] => rfl
  | i :: l => by unfold far; rw [far_self p l]; unfold apart; omega

theorem far_zero : ∀ {l : List I}, far p q l = 0 → ∀ i, i ∈ l → p i = q i
  | j :: l, h, i, m => by
    unfold far at h
    cases m with
    | head => unfold apart at h; omega
    | tail _ m => exact far_zero (l := l) (by omega) i m

theorem far_same : ∀ {l : List I}, (∀ j, j ∈ l → t j = p j) → far t q l = far p q l
  | [], _ => rfl
  | j :: l, h => by
    unfold far
    rw [h j (.head _), far_same (l := l) fun j m => h j (.tail _ m)]

theorem far_shift : ∀ {l : List I}, l.Nodup → i ∈ l → (∀ j, j ≠ i → t j = p j) →
    far t q l + apart (p i) (q i) = far p q l + apart (t i) (q i)
  | j :: l, nd, m, h => by
    have nd' := List.nodup_cons.mp nd
    unfold far
    by_cases e : j = i
    · subst e
      have := far_same (p := p) (q := q) (t := t) (l := l) fun a ma => h a fun e => nd'.1 (e ▸ ma)
      omega
    · have ml : i ∈ l := by
        cases m with
        | head => exact absurd rfl e
        | tail _ m => exact m
      have := far_shift nd'.2 ml h
      rw [h j e]
      omega

/-! ## Plays -/

theorem Steps.trans (a : Steps M p q) (b : Steps M q r) : Steps M p r := by
  induction a with
  | stop => exact b
  | slide lp lq h _ ih => exact .slide lp lq h (ih b)

theorem Steps.symm (a : Steps M p q) : Steps M q p := by
  obtain ⟨m,h⟩ := steps_moves.mp a
  exact steps_moves.mpr ⟨m,h.back⟩

theorem Steps.legal (a : Steps M p q) (lp : M.Legal p) : M.Legal q := by
  induction a with
  | stop => exact lp
  | slide _ lq _ _ ih => exact ih lq

theorem Steps.map (into : ∀ r, Steps M p r → M.Legal r → N.Legal r) (a : Steps M p q) :
    Steps N p q := by
  have key : ∀ {r q}, Steps M r q → Steps M p r → Steps N r q := by
    intro r q h
    induction h with
    | stop => intro _; exact .stop _
    | slide lr lt s _ ih =>
      intro pre
      exact .slide (into _ pre lr) (into _ (Steps.trans pre (.slide lr lt s (.stop _))) lt) s
        (ih (Steps.trans pre (.slide lr lt s (.stop _))))
  exact key a (.stop _)

/-- Bar `i` makes a legal move that brings it nearer to its position in the goal `q`. -/
structure Helpful (M : Machine I) (q p t : I → Nat) (i : I) : Prop where
  legal : M.Legal t
  slide : Slide i p t
  closer : apart (t i) (q i) < apart (p i) (q i)

/-- From every pose toward every other pose that can be reached there is a helpful move. -/
def Greedy (M : Machine I) : Prop :=
  ∀ p q, M.Legal p → Steps M p q → p ≠ q → ∃ i t, Helpful M q p t i

/-- `k` helpful moves in a row. The player may take any of them. -/
inductive Run (M : Machine I) (q : I → Nat) : (I → Nat) → Nat → (I → Nat) → Prop where
  | stop (p) : Run M q p 0 p
  | move {p t r i k} : Helpful M q p t i → Run M q t k r → Run M q p (k+1) r

/-- What a greedy player may rely on, for any machine. -/
structure Safe (M : Machine I) (bars : List I) (p q : I → Nat) : Prop where
  /-- The fewest moves are the distances of the single bars added up. -/
  distance : Distance M p q (far p q bars)
  /-- There is a helpful move before the goal. -/
  exists_move : p ≠ q → ∃ i t, Helpful M q p t i
  /-- Every helpful move leaves the goal reachable and one move nearer. -/
  every_move : ∀ i t, Helpful M q p t i →
    Steps M t q ∧ far p q bars = far t q bars + 1 ∧ Distance M t q (far t q bars)

section
variable {bars : List I}

theorem helpful_far (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Helpful M q p t i) :
    far p q bars = far t q bars + 1 := by
  have a := far_shift (q := q) nd (every i) h.slide.rest
  have b := h.slide.one
  have c := h.closer
  unfold apart at *
  omega

theorem moves_far (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (a : Moves M p m q) :
    far p q bars ≤ m := by
  induction a with
  | stop p => rw [far_self]; exact Nat.le_refl 0
  | @slide p t q i m _ _ s _ ih =>
    have a := far_shift (q := q) nd (every i) s.rest
    have b := s.one
    unfold apart at *
    omega

theorem Helpful.back (h : Helpful M q p t i) (lp : M.Legal p) (a : Steps M p q) : Steps M t q :=
  .slide h.legal lp h.slide.back a

theorem run_to (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) :
    ∀ d p, M.Legal p → Steps M p q → far p q bars = d → Run M q p d q
  | 0, p, _, _, e => by
    have : p = q := funext fun i => far_zero e i (every i)
    subst this; exact .stop p
  | d+1, p, lp, h, e => by
    have ne : p ≠ q := by intro k; rw [k, far_self] at e; omega
    obtain ⟨i,t,ht⟩ := g p q lp h ne
    have := helpful_far nd every ht
    exact .move ht (run_to nd every g d t ht.legal (ht.back lp h) (by omega))

theorem Run.moves (h : Run M q p k r) (lp : M.Legal p) : Moves M p k r := by
  induction h with
  | stop => exact .stop _
  | move h _ ih => exact .slide lp h.legal h.slide (ih h.legal)

/-- If there is always a helpful move then distances add up and no helpful move is wrong. -/
theorem greedy_safe (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lp : M.Legal p)
    (h : Steps M p q) : Safe M bars p q := by
  have dist : ∀ p, M.Legal p → Steps M p q → Distance M p q (far p q bars) := fun p lp h =>
    ⟨(run_to nd every g _ p lp h rfl).moves lp,fun _ a => moves_far nd every a⟩
  exact ⟨dist p lp h,g p q lp h,fun i t ht =>
    ⟨ht.back lp h,helpful_far nd every ht,dist t ht.legal (ht.back lp h)⟩⟩

theorem Run.keeps (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Run M q p k r) (lp : M.Legal p) :
    M.Legal r ∧ Steps M p r ∧ far p q bars = k + far r q bars := by
  induction h with
  | stop => exact ⟨lp,.stop _,by omega⟩
  | move h _ ih =>
    obtain ⟨a,b,c⟩ := ih h.legal
    have := helpful_far nd every h
    exact ⟨a,.slide lp h.legal h.slide b,by omega⟩

/-- Helpful moves in any order, until there is none left, end at the goal after the fewest moves. -/
theorem greedy_run (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lp : M.Legal p)
    (h : Steps M p q) (run : Run M q p k r) (done : ∀ i t, ¬ Helpful M q r t i) :
    r = q ∧ Distance M p q k := by
  obtain ⟨lr,pr,e⟩ := run.keeps nd every lp
  have rq : r = q := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,t,ht⟩ := g r q lr (Steps.trans (Steps.symm pr) h) ne
    exact done i t ht
  subst rq
  rw [far_self] at e
  have := (greedy_safe nd every g lp h).distance
  rw [e] at this
  exact ⟨rfl,this⟩

/-- There is always a helpful move exactly when distances add up. -/
theorem greedy_distance_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) :
    Greedy M ↔ ∀ p q, M.Legal p → Steps M p q → Distance M p q (far p q bars) := by
  constructor
  · intro g p q lp h; exact (greedy_safe nd every g lp h).distance
  · intro d p q lp h ne
    have a := (d p q lp h).1
    generalize e : far p q bars = n at a
    cases a with
    | stop => exact absurd rfl ne
    | @slide _ t _ i m _ lt s b =>
      have := moves_far nd every b
      have c := far_shift (q := q) nd (every i) s.rest
      exact ⟨i,t,lt,s,by omega⟩

end

/-! ## Medians of joined poses -/

/-- If the medians of `p`, `q` and every pose of a play that ends at `q` are legal, then `p` is the
goal or has a helpful move. -/
theorem next_of_median (closed : ∀ r, M.Legal r → Steps M r q → M.Legal (mid p r q))
    (h : Steps M r q) : M.Legal r → mid p r q = p → p = q ∨ ∃ i t, Helpful M q p t i := by
  induction h with
  | stop r =>
    intro _ e
    left
    funext i
    have := congrFun e i
    unfold mid at this
    rw [med_last] at this
    exact this.symm
  | @slide r t q i _ lt s rest ih =>
    intro _ e
    by_cases same : mid p t q = p
    · exact ih closed lt same
    · right
      have off : ∀ j, j ≠ i → mid p t q j = p j := by
        intro j ne
        have := congrFun e j
        unfold mid at this ⊢
        rw [s.rest j ne]; exact this
      have at_i : mid p t q i ≠ p i := by
        intro k
        apply same
        funext j
        by_cases ne : j = i
        · rw [ne]; exact k
        · exact off j ne
      have old := congrFun e i
      have one := s.one
      refine ⟨i,mid p t q,closed t lt rest,⟨?_,off⟩,?_⟩
      · unfold mid med at *; omega
      · unfold mid med at *; unfold apart; omega

/-- A move of the middle pose moves the median by at most one position of one bar. -/
theorem mid_play (closed : ∀ r, M.Legal r → Steps M r t → M.Legal (mid p r q))
    (h : Steps M r t) : M.Legal r → Steps M (mid p r q) (mid p t q) := by
  induction h with
  | stop r => intro _; exact .stop _
  | @slide r a t i lr la s rest ih =>
    intro _
    have go := ih closed la
    have off : ∀ j, j ≠ i → mid p a q j = mid p r q j := by
      intro j ne; unfold mid; rw [s.rest j ne]
    by_cases same : mid p a q i = mid p r q i
    · have : mid p a q = mid p r q := by
        funext j
        by_cases ne : j = i
        · rw [ne]; exact same
        · exact off j ne
      rw [← this]; exact go
    · refine .slide (closed r lr (.slide lr la s rest)) (closed a la rest) ⟨?_,off⟩ go
      have one := s.one
      unfold mid med at *
      omega

/-! ## Corner contacts -/

/-- Every blocked pair of positions lies in a corner that is blocked as a whole. -/
def Corners (M : Machine I) : Prop :=
  ∀ i j x y, i ≠ j → x ≤ M.top i → y ≤ M.top j → ¬ M.ok i j x y →
    ∃ u v, ∀ x' y', x' ≤ M.top i → y' ≤ M.top j → beyond u x x' → beyond v y y' →
      ¬ M.ok i j x' y'

/-- One contact. It blocks `bar` at or beyond `a` together with `other` at or beyond `b`. -/
structure Corner (I : Type u) where
  bar : I
  other : I
  a : Nat
  b : Nat
  up : Bool
  right : Bool

def Corner.Blocks (c : Corner I) (p : I → Nat) : Prop :=
  beyond c.up c.a (p c.bar) ∧ beyond c.right c.b (p c.other)

/-- The machine with these tracks and these corner contacts. -/
def ofCorners (top : I → Nat) (S : Corner I → Prop) : Machine I where
  top := top
  ok i j x y := ∀ c, S c → c.bar = i → c.other = j → ¬ (beyond c.up c.a x ∧ beyond c.right c.b y)

/-- A pose of this machine is legal when it stays on the tracks and meets no contact. -/
theorem ofCorners_legal {top : I → Nat} {S : Corner I → Prop} :
    (ofCorners top S).Legal p ↔
      (∀ i, p i ≤ top i) ∧ ∀ c, S c → c.bar ≠ c.other → ¬ c.Blocks p := by
  constructor
  · intro h
    exact ⟨h.low,fun c hc ne => h.fit c.bar c.other ne c hc rfl rfl⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro i j ne c hc hi hj
    subst hi; subst hj
    exact h.2 c hc ne

theorem beyond_trans {u : Bool} {a x y : Nat} (h : beyond u a x) (k : beyond u x y) :
    beyond u a y := by
  cases u <;> simp only [beyond] at * <;> omega

theorem beyond_self (u : Bool) (a : Nat) : beyond u a a := by
  cases u <;> exact Nat.le_refl a

theorem ofCorners_corners (top : I → Nat) (S : Corner I → Prop) : Corners (ofCorners top S) := by
  intro i j x y _ _ _ no
  have : ∃ c, S c ∧ c.bar = i ∧ c.other = j ∧ beyond c.up c.a x ∧ beyond c.right c.b y := by
    apply Classical.byContradiction
    intro none
    exact no fun c hc hi hj hit => none ⟨c,hc,hi,hj,hit⟩
  obtain ⟨c,hc,hi,hj,hx,hy⟩ := this
  exact ⟨c.up,c.right,fun x' y' _ _ bx b'y h => h c hc hi hj ⟨beyond_trans hx bx,beyond_trans hy b'y⟩⟩

/-- A machine with the property `Corners` is given by a list of corner contacts. -/
theorem corners_list (h : Corners M) :
    ∃ S : Corner I → Prop, ∀ p, M.Legal p ↔ (ofCorners M.top S).Legal p := by
  refine ⟨fun c => ∀ x y, x ≤ M.top c.bar → y ≤ M.top c.other → beyond c.up c.a x →
    beyond c.right c.b y → ¬ M.ok c.bar c.other x y,?_⟩
  intro p
  rw [ofCorners_legal]
  constructor
  · intro lp
    exact ⟨lp.low,fun c hc ne hit => hc _ _ (lp.low _) (lp.low _) hit.1 hit.2 (lp.fit _ _ ne)⟩
  · intro lp
    refine ⟨lp.1,?_⟩
    intro i j ne
    apply Classical.byContradiction
    intro no
    obtain ⟨u,v,all⟩ := h i j _ _ ne (lp.1 i) (lp.1 j) no
    exact lp.2 ⟨i,j,p i,p j,u,v⟩ all ne ⟨beyond_self _ _,beyond_self _ _⟩

/-- **Medians.** The median of three legal poses, taken bar by bar, is legal. -/
theorem corner_median (h : Corners M) (lp : M.Legal p) (lr : M.Legal r) (lq : M.Legal q) :
    M.Legal (mid p r q) := by
  refine ⟨fun i => med_le (lp.low i) (lr.low i) (lq.low i),?_⟩
  intro i j ne
  apply Classical.byContradiction
  intro no
  obtain ⟨u,v,all⟩ := h i j _ _ ne (med_le (lp.low i) (lr.low i) (lq.low i))
    (med_le (lp.low j) (lr.low j) (lq.low j)) no
  have P := fun a b => all _ _ (lp.low i) (lp.low j) a b (lp.fit i j ne)
  have R := fun a b => all _ _ (lr.low i) (lr.low j) a b (lr.fit i j ne)
  have Q := fun a b => all _ _ (lq.low i) (lq.low j) a b (lq.fit i j ne)
  have two : ∀ {w : Bool} {l : I}, (beyond w (mid p r q l) (p l) ∧ beyond w (mid p r q l) (r l)) ∨
      (beyond w (mid p r q l) (p l) ∧ beyond w (mid p r q l) (q l)) ∨
      (beyond w (mid p r q l) (r l) ∧ beyond w (mid p r q l) (q l)) :=
    fun {w l} => med_two (beyond_self w _)
  rcases two (w := u) (l := i) with a | a | a <;> rcases two (w := v) (l := j) with b | b | b
  · exact P a.1 b.1
  · exact P a.1 b.1
  · exact R a.2 b.1
  · exact P a.1 b.1
  · exact P a.1 b.1
  · exact Q a.2 b.2
  · exact R a.1 b.2
  · exact Q a.2 b.2
  · exact R a.1 b.1

/-- The median of three joined poses is joined to them. -/
theorem median_joined (h : Corners M) (lp : M.Legal p) (a : Steps M p r) (b : Steps M p q) :
    Steps M p (mid p r q) := by
  have lq := Steps.legal b lp
  have := mid_play (p := p) (q := q) (fun r lr _ => corner_median h lp lr lq) a lp
  have e : mid p p q = p := funext fun i => med_first (p i) (q i)
  rwa [e] at this

/-- With corner contacts there is always a helpful move. -/
theorem corners_greedy (h : Corners M) : Greedy M := by
  intro p q lp a ne
  have lq := Steps.legal a lp
  have e : mid p p q = p := funext fun i => med_first (p i) (q i)
  exact (next_of_median (fun r lr _ => corner_median h lp lr lq) a lp e).resolve_left ne

/-- **Corner contacts.** If a goal can be reached, the fewest moves are the distances of the single
bars added up, a helpful move exists before the goal, and every helpful move leaves the goal
reachable and one move nearer. -/
theorem corner_contacts {bars : List I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Corners M)
    (lp : M.Legal p) (a : Steps M p q) : Safe M bars p q :=
  greedy_safe nd every (corners_greedy h) lp a

/-- Helpful moves in any order end only at the goal, after the fewest moves. -/
theorem greedy_ends {bars : List I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Corners M)
    (lp : M.Legal p) (a : Steps M p q) (run : Run M q p k r)
    (done : ∀ i t, ¬ Helpful M q r t i) : r = q ∧ Distance M p q k :=
  greedy_run nd every (corners_greedy h) lp a run done

/-- If helpful moves run out before the goal, the goal cannot be reached. -/
theorem greedy_fails {bars : List I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Corners M)
    (lp : M.Legal p) (run : Run M q p k r) (done : ∀ i t, ¬ Helpful M q r t i) (ne : r ≠ q) :
    ¬ Steps M p q :=
  fun a => ne (greedy_ends nd every h lp a run done).1

/-! ## Two positions per bar -/

/-- Between two bars with two positions every contact is a corner. -/
theorem two_corners (two : ∀ i, M.top i ≤ 1) : Corners M := by
  intro i j x y _ hx hy no
  have ti := two i
  have tj := two j
  refine ⟨decide (x = 1),decide (y = 1),?_⟩
  intro x' y' hx' hy' bx b'y
  have ex : x' = x := by
    by_cases e : x = 1
    · rw [decide_eq_true e] at bx; simp only [beyond] at bx; omega
    · rw [decide_eq_false e] at bx; simp only [beyond] at bx; omega
  have ey : y' = y := by
    by_cases e : y = 1
    · rw [decide_eq_true e] at b'y; simp only [beyond] at b'y; omega
    · rw [decide_eq_false e] at b'y; simp only [beyond] at b'y; omega
  rw [ex, ey]; exact no

/-- With two positions per bar the distance is the number of bars that stand differently. -/
theorem far_two (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q) :
    ∀ l : List I, far p q l = (l.filter fun i => p i != q i).length
  | [] => rfl
  | i :: l => by
    have a := lp.low i
    have b := lq.low i
    have c := two i
    unfold far
    rw [far_two two lp lq l]
    by_cases e : p i = q i
    · rw [List.filter_cons_of_neg (by simp [e])]
      unfold apart; omega
    · rw [List.filter_cons_of_pos (by simp [e]), List.length_cons]
      unfold apart; omega

/-- **Two positions per bar.** Let the goal be reachable. The fewest moves are the number of bars
that stand differently. Every legal move that brings a bar to its goal position leaves the goal
reachable with one bar fewer standing differently, and there is such a move before the goal. -/
theorem two_places_safe {bars : List I} (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (a : Steps M p q) :
    Distance M p q (bars.filter fun i => p i != q i).length ∧
      (p ≠ q → ∃ i t, M.Legal t ∧ Slide i p t ∧ t i = q i) ∧
      ∀ i t, M.Legal t → Slide i p t → t i = q i → Steps M t q ∧
        (bars.filter fun i => p i != q i).length =
          (bars.filter fun i => t i != q i).length + 1 := by
  have lq := Steps.legal a lp
  have h := corner_contacts nd every (two_corners two) lp a
  rw [← far_two two lp lq]
  refine ⟨h.distance,?_,?_⟩
  · intro ne
    obtain ⟨i,t,ht⟩ := h.exists_move ne
    refine ⟨i,t,ht.legal,ht.slide,?_⟩
    have a := two i
    have b := lp.low i
    have c := lq.low i
    have d := ht.legal.low i
    have e := ht.closer
    unfold apart at e
    omega
  · intro i t lt s e
    have one := s.one
    have ht : Helpful M q p t i := ⟨lt,s,by unfold apart; omega⟩
    have := h.every_move i t ht
    rw [← far_two two lt lq]
    exact ⟨this.1,this.2.1⟩

/-! ## The converse -/

/-- A helpful play from `a` to `b` stays between them on every bar, and it passes through every
position between `a i` and `b i`. -/
theorem Run.cross {a b c : I → Nat} (h : Run M b a k c) (i : I) (x : Nat) : M.Legal a → c = b →
    between x (a i) (b i) → ∃ z, Steps M a z ∧ z i = x ∧ ∀ j, between (z j) (a j) (b j) := by
  induction h with
  | stop a =>
    intro _ e bx
    subst e
    exact ⟨a,.stop _,by unfold between at bx; omega,fun j => by unfold between; omega⟩
  | @move a t r l _ ht _ ih =>
    intro la e bx
    by_cases here : a i = x
    · exact ⟨a,.stop _,here,fun j => by unfold between; omega⟩
    · have one := ht.slide.one
      have near := ht.closer
      have on : ∀ j, between (t j) (a j) (b j) := by
        intro j
        by_cases e : j = l
        · subst e; unfold apart at near; unfold between; omega
        · rw [ht.slide.rest j e]; unfold between; omega
      have bx' : between x (t i) (b i) := by
        by_cases e : i = l
        · subst e; unfold apart at near; unfold between at *; omega
        · rw [ht.slide.rest i e]; exact bx
      obtain ⟨z,tz,zi,zb⟩ := ih ht.legal e bx'
      refine ⟨z,.slide la ht.legal ht.slide tz,zi,?_⟩
      intro j
      have c := on j
      have d := zb j
      unfold between at *
      omega

section
variable {bars : List I} {o : I → Nat}

/-- Two bars, a joined set of poses with helpful moves everywhere, and a pair of positions. If some
pose lies in each of the four closed quadrants at the pair, then some pose shows the pair. -/
theorem filled (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lo : M.Legal o)
    {x y : Nat} (four : ∀ u v, ∃ z, Steps M o z ∧ beyond u x (z i) ∧ beyond v y (z j)) :
    ∃ z, Steps M o z ∧ z i = x ∧ z j = y := by
  have cross : ∀ {a b : I → Nat} (l : I) (w : Nat), Steps M o a → Steps M o b →
      between w (a l) (b l) → ∃ z, Steps M o z ∧ z l = w ∧ ∀ j, between (z j) (a j) (b j) := by
    intro a b l w oa ob h
    have la := Steps.legal oa lo
    have run := run_to nd every g _ a la (Steps.trans (Steps.symm oa) ob) rfl
    obtain ⟨z,az,zl,zb⟩ := run.cross l w la rfl h
    exact ⟨z,Steps.trans oa az,zl,zb⟩
  apply Classical.byContradiction
  intro none
  have miss : ∀ z, Steps M o z → z i = x → z j ≠ y := fun z oz hi hj => none ⟨z,oz,hi,hj⟩
  -- Two poses on one line on both sides of the missing pair cannot both exist.
  have column : ∀ a b, Steps M o a → Steps M o b → a i = x → b i = x → a j < y → y < b j → False := by
    intro a b oa ob ai bi aj bj
    obtain ⟨z,oz,zj,zb⟩ := cross j y oa ob (by unfold between; omega)
    have := zb i
    exact miss z oz (by unfold between at this; omega) zj
  have row : ∀ a b, Steps M o a → Steps M o b → a j = y → b j = y → a i < x → x < b i → False := by
    intro a b oa ob aj bj ai bi
    obtain ⟨z,oz,zi,zb⟩ := cross i x oa ob (by unfold between; omega)
    have := zb j
    exact miss z oz zi (by unfold between at this; omega)
  obtain ⟨sw,osw,sw1,sw2⟩ := four false false
  obtain ⟨ne,one,ne1,ne2⟩ := four true true
  obtain ⟨se,ose,se1,se2⟩ := four true false
  obtain ⟨nw,onw,nw1,nw2⟩ := four false true
  simp only [beyond] at sw1 sw2 ne1 ne2 se1 se2 nw1 nw2
  -- The way from the lower left to the upper right passes below and right, or above and left.
  have first : (∃ a b, Steps M o a ∧ Steps M o b ∧ a i = x ∧ a j < y ∧ b j = y ∧ x < b i) ∨
      (∃ a b, Steps M o a ∧ Steps M o b ∧ a i = x ∧ y < a j ∧ b j = y ∧ b i < x) := by
    obtain ⟨z,oz,zi,_⟩ := cross i x osw one (by unfold between; omega)
    have h := miss z oz zi
    by_cases low : z j < y
    · obtain ⟨w,ow,wj,wb⟩ := cross j y oz one (by unfold between; omega)
      have a := wb i
      have b : w i ≠ x := fun e => miss w ow e wj
      exact Or.inl ⟨z,w,oz,ow,zi,low,wj,by unfold between at a; omega⟩
    · obtain ⟨w,ow,wj,wb⟩ := cross j y osw oz (by unfold between; omega)
      have a := wb i
      have b : w i ≠ x := fun e => miss w ow e wj
      exact Or.inr ⟨z,w,oz,ow,zi,by omega,wj,by unfold between at a; omega⟩
  -- The way from the lower right to the upper left passes below and left, or above and right.
  have second : (∃ a b, Steps M o a ∧ Steps M o b ∧ a i = x ∧ a j < y ∧ b j = y ∧ b i < x) ∨
      (∃ a b, Steps M o a ∧ Steps M o b ∧ a i = x ∧ y < a j ∧ b j = y ∧ x < b i) := by
    obtain ⟨z,oz,zi,_⟩ := cross i x ose onw (by unfold between; omega)
    have h := miss z oz zi
    by_cases low : z j < y
    · obtain ⟨w,ow,wj,wb⟩ := cross j y oz onw (by unfold between; omega)
      have a := wb i
      have b : w i ≠ x := fun e => miss w ow e wj
      exact Or.inl ⟨z,w,oz,ow,zi,low,wj,by unfold between at a; omega⟩
    · obtain ⟨w,ow,wj,wb⟩ := cross j y ose oz (by unfold between; omega)
      have a := wb i
      have b : w i ≠ x := fun e => miss w ow e wj
      exact Or.inr ⟨z,w,oz,ow,zi,by omega,wj,by unfold between at a; omega⟩
  rcases first with ⟨a,b,oa,ob,ai,aj,bj,bi⟩ | ⟨a,b,oa,ob,ai,aj,bj,bi⟩ <;>
    rcases second with ⟨c,d,oc,od,ci,cj,dj,di⟩ | ⟨c,d,oc,od,ci,cj,dj,di⟩
  · exact row d b od ob dj bj di bi
  · exact column a c oa oc ai ci aj cj
  · exact column c a oc oa ci ai cj aj
  · exact row b d ob od bj dj bi di

/-- The corners that no pose reachable from `o` meets. -/
def Unmet (M : Machine I) (o : I → Nat) (c : Corner I) : Prop :=
  c.bar ≠ c.other ∧ ∀ z, Steps M o z → ¬ c.Blocks z

theorem unmet_legal (lo : M.Legal o) (h : Steps M o p) :
    (ofCorners M.top (Unmet M o)).Legal p :=
  ofCorners_legal.mpr ⟨(Steps.legal h lo).low,fun _ hc _ => hc.2 p h⟩

/-- Every pair of positions in a pose that avoids the unmet corners is shown by a joined pose. -/
theorem unmet_pair (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lo : M.Legal o)
    (h : (ofCorners M.top (Unmet M o)).Legal p) (ne : i ≠ j) :
    ∃ z, Steps M o z ∧ z i = p i ∧ z j = p j := by
  apply filled nd every g lo
  intro u v
  apply Classical.byContradiction
  intro none
  exact (ofCorners_legal.mp h).2 ⟨i,j,p i,p j,u,v⟩
    ⟨ne,fun z oz hit => none ⟨z,oz,hit⟩⟩ ne ⟨beyond_self _ _,beyond_self _ _⟩

theorem unmet_back (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lo : M.Legal o)
    (h : (ofCorners M.top (Unmet M o)).Legal p) : M.Legal p := by
  refine ⟨h.low,?_⟩
  intro i j ne
  obtain ⟨z,oz,zi,zj⟩ := unmet_pair nd every g lo h ne
  have := (Steps.legal oz lo).fit i j ne
  rwa [zi, zj] at this

/-- If there is always a helpful move, then from every pose the machine plays exactly like a
machine with the same tracks and corner contacts. -/
theorem greedy_unmet (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (g : Greedy M) (lo : M.Legal o)
    (q : I → Nat) : Steps M o q ↔ Steps (ofCorners M.top (Unmet M o)) o q :=
  ⟨Steps.map fun _ h _ => unmet_legal lo h,Steps.map fun _ _ h => unmet_back nd every g lo h⟩

/-- **The converse.** There is a helpful move from every pose toward every other pose that can be
reached exactly when, from each pose, the machine plays like one with corner contacts. -/
theorem greedy_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) :
    Greedy M ↔ ∀ o, M.Legal o → ∃ S : Corner I → Prop,
      ∀ q, Steps M o q ↔ Steps (ofCorners M.top S) o q := by
  constructor
  · intro g o lo
    exact ⟨_,greedy_unmet nd every g lo⟩
  · intro h p q lp a ne
    obtain ⟨S,same⟩ := h p lp
    have b := (same q).mp a
    have np : (ofCorners M.top S).Legal p := by
      cases b with
      | stop => exact absurd rfl ne
      | slide l _ _ _ => exact l
    obtain ⟨i,t,ht⟩ := corners_greedy (ofCorners_corners M.top S) p q np b ne
    exact ⟨i,t,Steps.legal ((same t).mpr (.slide np ht.legal ht.slide (.stop _))) lp,
      ht.slide,ht.closer⟩

/-- **The converse for connected machines.** If all legal poses are joined, there is always a
helpful move exactly when some list of corner contacts leaves the same legal poses. -/
theorem connected_greedy_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (lo : M.Legal o)
    (joined : ∀ p, M.Legal p → Steps M o p) :
    Greedy M ↔ ∃ S : Corner I → Prop, ∀ p, M.Legal p ↔ (ofCorners M.top S).Legal p := by
  constructor
  · intro g
    exact ⟨_,fun p => ⟨fun lp => unmet_legal lo (joined p lp),unmet_back nd every g lo⟩⟩
  · intro h
    obtain ⟨S,same⟩ := h
    intro p q lp a ne
    obtain ⟨i,t,ht⟩ := corners_greedy (ofCorners_corners M.top S) p q ((same p).mp lp)
      (Steps.map (fun r _ lr => (same r).mp lr) a) ne
    exact ⟨i,t,(same t).mpr ht.legal,ht.slide,ht.closer⟩

/-- If moreover every allowed pair of positions occurs in some legal pose, the rules themselves
block only corners. This always holds for two bars that share one rule. -/
theorem greedy_tight (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (lo : M.Legal o)
    (joined : ∀ p, M.Legal p → Steps M o p)
    (tight : ∀ i j x y, i ≠ j → x ≤ M.top i → y ≤ M.top j → M.ok i j x y →
      ∃ p, M.Legal p ∧ p i = x ∧ p j = y) : Greedy M ↔ Corners M := by
  refine ⟨?_,corners_greedy⟩
  intro g i j x y ne _ _ no
  apply Classical.byContradiction
  intro none
  have four : ∀ u v, ∃ z, Steps M o z ∧ beyond u x (z i) ∧ beyond v y (z j) := by
    intro u v
    apply Classical.byContradiction
    intro empty
    apply none
    refine ⟨u,v,?_⟩
    intro x' y' hx hy bx b'y ok
    obtain ⟨z,lz,zi,zj⟩ := tight i j x' y' ne hx hy ok
    exact empty ⟨z,joined z lz,by rw [zi]; exact bx,by rw [zj]; exact b'y⟩
  obtain ⟨z,oz,zi,zj⟩ := filled nd every g lo four
  have := (Steps.legal oz lo).fit i j ne
  rw [zi, zj] at this
  exact no this

/-- There is always a helpful move exactly when the median of three joined poses is joined to them. -/
theorem greedy_median_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) :
    Greedy M ↔ ∀ p r q, M.Legal p → Steps M p r → Steps M p q → Steps M p (mid p r q) := by
  constructor
  · intro g p r q lp a b
    have same := greedy_unmet nd every g lp
    exact (same _).mpr (median_joined (ofCorners_corners _ _) (unmet_legal lp (.stop p))
      ((same r).mp a) ((same q).mp b))
  · intro h p q lp a ne
    have e : mid p p q = p := funext fun i => med_first (p i) (q i)
    exact (next_of_median (fun r _ rq =>
      Steps.legal (h p r q lp (Steps.trans a (Steps.symm rq)) a) lp) a lp e).resolve_left ne

end

end

/-! ## The smallest contact that is not a corner -/

section

/-- Bar 0 has two positions and bar 1 has three. Only position 0 of bar 0 together with the middle
position of bar 1 is blocked. -/
def pin : Machine (Fin 2) where
  top i := if i = 0 then 1 else 2
  ok i j x y := (i = 0 → j = 1 → ¬ (x = 0 ∧ y = 1)) ∧ (i = 1 → j = 0 → ¬ (x = 1 ∧ y = 0))

/-- The pose with bar 0 at `x` and bar 1 at `y`. -/
def at' (x y : Nat) : Fin 2 → Nat := fun i => if i = 0 then x else y

theorem two_bars (i : Fin 2) : i = 0 ∨ i = 1 := by
  have := i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

theorem pin_legal {p : Fin 2 → Nat} :
    pin.Legal p ↔ p 0 ≤ 1 ∧ p 1 ≤ 2 ∧ ¬ (p 0 = 0 ∧ p 1 = 1) := by
  constructor
  · intro h
    exact ⟨h.low 0,h.low 1,(h.fit 0 1 (by decide)).1 rfl rfl⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro i; rcases two_bars i with e | e <;> subst e
      · exact h.1
      · exact h.2.1
    · intro i j _
      refine ⟨?_,?_⟩
      · intro hi hj; subst hi; subst hj; exact h.2.2
      · intro hi hj; subst hi; subst hj; exact fun k => h.2.2 ⟨k.2,k.1⟩

theorem slide0 {x x' y : Nat} (h : x' = x + 1 ∨ x = x' + 1) : Slide 0 (at' x y) (at' x' y) where
  one := h
  rest j ne := by
    rcases two_bars j with e | e
    · exact absurd e ne
    · subst e; rfl

theorem slide1 {x y y' : Nat} (h : y' = y + 1 ∨ y = y' + 1) : Slide 1 (at' x y) (at' x y') where
  one := h
  rest j ne := by
    rcases two_bars j with e | e
    · subst e; rfl
    · exact absurd e ne

/-- The five legal poses form one track. This is the number of a pose along it. -/
def place (p : Fin 2 → Nat) : Nat := if p 0 = 0 then (if p 1 = 0 then 0 else 4) else p 1 + 1

theorem place_step {p q : Fin 2 → Nat} {i : Fin 2} (lp : pin.Legal p) (lq : pin.Legal q)
    (s : Slide i p q) : place p ≤ place q + 1 := by
  rw [pin_legal] at lp lq
  have one := s.one
  unfold place
  rcases two_bars i with e | e <;> subst e
  · have := s.rest 1 (by decide)
    split <;> split <;> (try split) <;> (try split) <;> omega
  · have := s.rest 0 (by decide)
    split <;> split <;> (try split) <;> (try split) <;> omega

theorem place_moves {p q : Fin 2 → Nat} {m : Nat} (a : Moves pin p m q) :
    place p ≤ place q + m := by
  induction a with
  | stop => exact Nat.le_refl _
  | slide lp lq s _ ih => have := place_step lp lq s; omega

theorem pin_way : Moves pin (at' 0 2) 4 (at' 0 0) := by
  refine .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
    (slide0 (x' := 1) (by omega)) ?_
  refine .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
    (slide1 (y' := 1) (by omega)) ?_
  refine .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
    (slide1 (y' := 0) (by omega)) ?_
  exact .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
    (slide0 (x' := 0) (by omega)) (.stop _)

/-- **A helpful move can be wrong.** From bar 0 at 1 and bar 1 at 2 the goal with both bars at 0 is
three moves away, as the distances say. Moving bar 0 straight to its goal position is legal. After
it the goal is four moves away, and no helpful move is left. -/
theorem wrong_step :
    Distance pin (at' 1 2) (at' 0 0) 3 ∧ far (at' 1 2) (at' 0 0) [0,1] = 3 ∧
      Helpful pin (at' 0 0) (at' 1 2) (at' 0 2) 0 ∧
      Distance pin (at' 0 2) (at' 0 0) 4 ∧ far (at' 0 2) (at' 0 0) [0,1] = 2 ∧
      ∀ i t, ¬ Helpful pin (at' 0 0) (at' 0 2) t i := by
  have way : Moves pin (at' 1 2) 3 (at' 0 0) := by
    refine .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
      (slide1 (y' := 1) (by omega)) ?_
    refine .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
      (slide1 (y' := 0) (by omega)) ?_
    exact .slide (pin_legal.mpr (by decide)) (pin_legal.mpr (by decide))
      (slide0 (x' := 0) (by omega)) (.stop _)
  refine ⟨⟨way,?_⟩,by decide,⟨pin_legal.mpr (by decide),slide0 (by omega),by decide⟩,
    ⟨pin_way,?_⟩,by decide,?_⟩
  · intro k a
    have h := place_moves a
    rw [show place (at' 1 2) = 3 from rfl, show place (at' 0 0) = 0 from rfl] at h
    omega
  · intro k a
    have h := place_moves a
    rw [show place (at' 0 2) = 4 from rfl, show place (at' 0 0) = 0 from rfl] at h
    omega
  · intro i t h
    have l := pin_legal.mp h.legal
    have a := h.closer
    have one := h.slide.one
    rcases two_bars i with e | e <;> subst e
    · have : at' 0 2 0 = 0 := rfl
      have : at' 0 0 0 = 0 := rfl
      unfold apart at a; omega
    · have b : t 0 = 0 := h.slide.rest 0 (by decide)
      have : at' 0 2 1 = 2 := rfl
      have : at' 0 0 1 = 0 := rfl
      unfold apart at a; omega

theorem pin_not_greedy : ¬ Greedy pin := by
  intro g
  obtain ⟨i,t,h⟩ := g (at' 0 2) (at' 0 0) (pin_legal.mpr (by decide))
    (steps_moves.mpr ⟨4,pin_way⟩) (fun e => by have := congrFun e 1; exact absurd this (by decide))
  exact wrong_step.2.2.2.2.2 i t h

theorem pin_not_corners : ¬ Corners pin := fun h => pin_not_greedy (corners_greedy h)

end

/-! ## Every contact can be handed to a bar with two positions -/

section
variable {I : Type u} {K : Type u}

/-- One blocked pair of positions of two different bars. -/
structure Stud (I : Type u) where
  bar : I
  other : I
  a : Nat
  b : Nat
  apart : bar ≠ other

/-- The machine `M` with further blocked pairs. -/
def studded (M : Machine I) (E : K → Stud I) : Machine I where
  top := M.top
  ok i j x y := M.ok i j x y ∧ ∀ k, (E k).bar = i → (E k).other = j → ¬ (x = (E k).a ∧ y = (E k).b)

/-- The machine `M` with one more bar with two positions for each blocked pair. The new bar blocks
the first position of the pair while it is at 0 and the second while it is at 1. The two old bars
no longer touch there. -/
def relayed (M : Machine I) (E : K → Stud I) : Machine (I ⊕ K) where
  top
    | .inl i => M.top i
    | .inr _ => 1
  ok
    | .inl i, .inl j, x, y => M.ok i j x y
    | .inl i, .inr k, x, c =>
      ((E k).bar = i → x = (E k).a → c ≠ 0) ∧ ((E k).other = i → x = (E k).b → c ≠ 1)
    | .inr _, _, _, _ => True

variable {M : Machine I} {E : K → Stud I} {p q : I ⊕ K → Nat} {r s : I → Nat} {i : I}

/-- The pose of the old bars. -/
def old (p : I ⊕ K → Nat) : I → Nat := fun i => p (.inl i)

/-- Old bars at `r` and new bars at `c`. -/
def both (r : I → Nat) (c : K → Nat) : I ⊕ K → Nat
  | .inl i => r i
  | .inr k => c k

/-- What a new bar has to respect. -/
def Serves (E : K → Stud I) (r : I → Nat) (k : K) (c : Nat) : Prop :=
  c ≤ 1 ∧ (r (E k).bar = (E k).a → c ≠ 0) ∧ (r (E k).other = (E k).b → c ≠ 1)

theorem relayed_legal : (relayed M E).Legal p ↔
    M.Legal (old p) ∧ ∀ k, Serves E (old p) k (p (.inr k)) := by
  constructor
  · intro h
    refine ⟨⟨fun i => h.low (.inl i),fun i j ne => h.fit (.inl i) (.inl j)
      fun e => ne (Sum.inl.inj e)⟩,fun k => ⟨h.low (.inr k),?_,?_⟩⟩
    · exact fun e => (h.fit (.inl (E k).bar) (.inr k) (fun e => nomatch e)).1 rfl e
    · exact fun e => (h.fit (.inl (E k).other) (.inr k) (fun e => nomatch e)).2 rfl e
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      cases i with
      | inl i => exact h.1.low i
      | inr k => exact (h.2 k).1
    · intro i j ne
      cases i with
      | inr k => exact True.intro
      | inl i => cases j with
        | inl j => exact h.1.fit i j fun e => ne (congrArg Sum.inl e)
        | inr k =>
          refine ⟨?_,?_⟩
          · intro e; subst e; exact (h.2 k).2.1
          · intro e; subst e; exact (h.2 k).2.2

/-- The old bars never meet a blocked pair. -/
theorem relayed_old (h : (relayed M E).Legal p) : (studded M E).Legal (old p) := by
  obtain ⟨a,b⟩ := relayed_legal.mp h
  refine ⟨a.low,fun i j ne => ⟨a.fit i j ne,?_⟩⟩
  intro k hi hj hit
  subst hi; subst hj
  have := b k
  have x := this.1
  have y := this.2.1 hit.1
  have z := this.2.2 hit.2
  omega

theorem studded_legal (h : (studded M E).Legal r) : M.Legal r ∧
    ∀ k, ¬ (r (E k).bar = (E k).a ∧ r (E k).other = (E k).b) :=
  ⟨⟨h.low,fun i j ne => (h.fit i j ne).1⟩,fun k => (h.fit _ _ (E k).apart).2 k rfl rfl⟩

open Classical in
/-- New bars at `c`, except that those in the list stand at `d`. -/
noncomputable def change (c d : K → Nat) (l : List K) : K → Nat :=
  fun k => if k ∈ l then d k else c k

theorem change_rest {c d : K → Nat} {l : List K} {j k : K} (e : j ≠ k) :
    change c d (k :: l) j = change c d l j := by
  unfold change
  by_cases h : j ∈ l
  · rw [if_pos h, if_pos (.tail _ h)]
  · rw [if_neg h, if_neg fun h' => h (List.mem_of_ne_of_mem e h')]

/-- While the old bars rest, the new bars can be rearranged in any legal way. -/
theorem rearrange (lr : M.Legal r) {c d : K → Nat} (hc : ∀ k, Serves E r k (c k))
    (hd : ∀ k, Serves E r k (d k)) :
    ∀ l : List K, Steps (relayed M E) (both r c) (both r (change c d l)) := by
  have fine : ∀ l, (relayed M E).Legal (both r (change c d l)) := by
    intro l
    refine relayed_legal.mpr ⟨lr,fun k => ?_⟩
    show Serves E r k (change c d l k)
    unfold change
    split
    · exact hd k
    · exact hc k
  intro l
  induction l with
  | nil =>
    have : change c d [] = c := by funext k; simp [change]
    rw [this]; exact .stop _
  | cons k l ih =>
    by_cases same : change c d (k :: l) k = change c d l k
    · have : change c d (k :: l) = change c d l := by
        funext j
        by_cases e : j = k
        · rw [e]; exact same
        · exact change_rest e
      rw [this]; exact ih
    · refine Steps.trans ih (.slide (i := .inr k) (fine l) (fine (k :: l)) ⟨?_,?_⟩ (.stop _))
      · have a := ((relayed_legal.mp (fine l)).2 k).1
        have b := ((relayed_legal.mp (fine (k :: l))).2 k).1
        have same' : both r (change c d (k :: l)) (.inr k) ≠ both r (change c d l) (.inr k) := same
        omega
      · intro j ne
        cases j with
        | inl i => rfl
        | inr j =>
          have e : j ≠ k := fun e => ne (congrArg Sum.inr e)
          exact change_rest e

/-- **Contacts through relays.** A goal can be reached with the blocked pairs exactly when it can be
reached with one more bar with two positions for each pair, whatever the new bars show. So every
contact can be one between a bar with two positions and a single position of another bar. -/
theorem relayed_steps {new : List K} (every : ∀ k, k ∈ new) (lp : (relayed M E).Legal p)
    (lq : (relayed M E).Legal q) :
    Steps (relayed M E) p q ↔ Steps (studded M E) (old p) (old q) := by
  have split : ∀ p : I ⊕ K → Nat, p = both (old p) fun k => p (.inr k) := by
    intro p; funext j; cases j <;> rfl
  have joined : ∀ {p q}, (relayed M E).Legal p → (relayed M E).Legal q → old p = old q →
      Steps (relayed M E) p q := by
    intro p q lp lq e
    obtain ⟨a,b⟩ := relayed_legal.mp lp
    obtain ⟨_,d⟩ := relayed_legal.mp lq
    rw [← e] at d
    have h := rearrange a b d new
    have all : change (fun k => p (.inr k)) (fun k => q (.inr k)) new = fun k => q (.inr k) := by
      funext k; unfold change; simp [every k]
    rw [all, ← split p, e, ← split q] at h
    exact h
  constructor
  · intro h
    clear lp lq
    induction h with
    | stop => exact .stop _
    | @slide p t q j lp lt s _ ih =>
      cases j with
      | inl i =>
        exact .slide (i := i) (relayed_old lp) (relayed_old lt)
          ⟨s.one,fun j ne => s.rest (.inl j) fun e => ne (Sum.inl.inj e)⟩ ih
      | inr k =>
        have : old t = old p := funext fun i => s.rest (.inl i) fun e => nomatch e
        rw [← this]; exact ih
  · intro h
    generalize ea : old p = a at h
    generalize eb : old q = b at h
    induction h generalizing p with
    | stop a => exact joined lp lq (ea.trans eb.symm)
    | @slide a t b i la lt s _ ih =>
      obtain ⟨ma,fa⟩ := studded_legal la
      obtain ⟨mt,ft⟩ := studded_legal lt
      have one := s.one
      have pick : ∀ k, ∃ c, Serves E a k c ∧ Serves E t k c := by
        intro k
        have f := fa k
        have g := ft k
        have ne := (E k).apart
        by_cases w : a (E k).bar = (E k).a ∨ t (E k).bar = (E k).a
        · refine ⟨1,⟨by omega,fun _ => by omega,?_⟩,⟨by omega,fun _ => by omega,?_⟩⟩
          · intro hit _
            by_cases e : (E k).bar = i
            · have := s.rest (E k).other fun e' => ne (e.trans e'.symm)
              omega
            · have := s.rest (E k).bar e
              omega
          · intro hit _
            by_cases e : (E k).bar = i
            · have := s.rest (E k).other fun e' => ne (e.trans e'.symm)
              omega
            · have := s.rest (E k).bar e
              omega
        · exact ⟨0,⟨by omega,fun e => absurd (Or.inl e) w,fun _ => by omega⟩,
            ⟨by omega,fun e => absurd (Or.inr e) w,fun _ => by omega⟩⟩
      let c := fun k => Classical.choose (pick k)
      have hc := fun k => Classical.choose_spec (pick k)
      have l1 : (relayed M E).Legal (both a c) := relayed_legal.mpr ⟨ma,fun k => (hc k).1⟩
      have l2 : (relayed M E).Legal (both t c) := relayed_legal.mpr ⟨mt,fun k => (hc k).2⟩
      refine Steps.trans (joined lp l1 ea) (.slide (i := .inl i) l1 l2 ⟨one,?_⟩ (ih l2 rfl eb))
      intro j ne
      cases j with
      | inl j => exact s.rest j fun e => ne (congrArg Sum.inl e)
      | inr k => rfl

/-- Every pose of the old bars without a blocked pair is shown by the machine with relays. -/
theorem relayed_shows (h : (studded M E).Legal r) :
    ∃ p, (relayed M E).Legal p ∧ old p = r := by
  obtain ⟨a,b⟩ := studded_legal h
  refine ⟨both r fun k => if r (E k).bar = (E k).a then 1 else 0,relayed_legal.mpr ⟨a,?_⟩,rfl⟩
  intro k
  show Serves E r k (if r (E k).bar = (E k).a then 1 else 0)
  have := b k
  split
  · next w => exact ⟨by omega,fun _ => by omega,fun e => absurd ⟨w,e⟩ this⟩
  · next w => exact ⟨by omega,fun e => absurd e w,fun _ => by omega⟩

end

end CornerContacts
