-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Half positions are useless for bitten discs.

Discs turn about fixed axles. Two touching discs overlap, and a disc lets its neighbour pass only
where a bite is cut out of it. Each disc clicks. The rule on whole clicks says that of every
touching pair at least one disc shows a bite to the other, and that a disc turns by a click only if
every neighbour shows it a bite. A slot is a bite that stays open from one click to the next, and a
neighbour that looks into the slot all the way does not have to show anything.

The geometry enters through one law, `Solid`. Look at the point on the rim of disc `i` that faces
disc `j`. Disc `i` has material there unless one of its bites is within `m i` of facing `j`. Disc
`j` has material there unless one of its bites is within `r j` of facing `i`. So a legal position
has a bite of `i` within `m i` or a bite of `j` within `r j`. The shape of the bites does not matter
otherwise. Angles are whole numbers of fine units, with `N i` units to a click of disc `i`. The
units can be as fine as you like. Angles are counted along the line, so a full turn is not zero.

What is proved:
* `whole_clicks`: a motion in small steps, with any number of discs turning at once, becomes a walk
  of single clicks between the same whole positions. It needs a number `A i` for every disc with
  `r i + e ≤ A i`, `2 * A i < N i` and `m i + A i < N i`, where `e` bounds a small step. So it covers
  every design with `r < N / 2` and `m + r < N`. A disc that has bites on neighbouring clicks
  for the same neighbour, with a horn between them, also needs `m i + e ≤ A i`, so `m < N / 2`.
* `turns_kept`: if one disc turns at a time, the whole walk uses the same discs in the same order.
  So no number of half positions saves a turn.
* `click_glides` and `glide_iff_whole`, the converse: every whole walk is a motion, if a bite that
  faces a neighbour exactly frees it.
* `waiting_ring`: if every disc of a set waits for another disc of the set, none of them ever turns.

The proof rounds with memory. A disc keeps its last click until it comes within `A i` of another.
Only the sampled positions have to be legal. A continuous motion of finitely many discs has samples
as close as you like, and rounding them to the fine grid costs one unit in `m` and `r`. That last
sentence and the geometry behind `Solid` are proved in `research/universal/bitten_discs.md`.
-/

namespace BittenDiscs

variable {V : Type}

/-- Which discs touch, at which clicks a disc shows a bite to a neighbour, and which bites stay open
from click `k` to click `k + 1`. -/
structure Board (V : Type) where
  touch : V → V → Prop
  symm : ∀ {i j}, touch i j → touch j i
  two : ∀ {i j}, touch i j → j ≠ i
  bite : V → V → Int → Prop
  slot : V → V → Int → Prop
  ends : ∀ {i j k}, slot i j k → bite i j k ∧ bite i j (k + 1)

/-- Of every touching pair at least one disc shows a bite. -/
def Board.Legal (B : Board V) (y : V → Int) : Prop :=
  ∀ i j, B.touch i j → B.bite i j (y i) ∨ B.bite j i (y j)

/-- Disc `i` turns by one click. Every neighbour shows it a bite or looks into a slot. -/
def Board.Turn (B : Board V) (i : V) (y y' : V → Int) : Prop :=
  (∀ j, j ≠ i → y' j = y j) ∧ ∃ c, (y i = c ∧ y' i = c + 1 ∨ y i = c + 1 ∧ y' i = c) ∧
    ∀ j, B.touch i j → B.bite j i (y j) ∨ B.slot i j c

/-- A walk of single clicks by discs in `M`. -/
inductive Board.Walk (B : Board V) (M : V → Prop) (y : V → Int) : (V → Int) → Prop
  | stay : Board.Walk B M y y
  | turn {u v i} : Board.Walk B M y u → M i → B.Turn i u v → Board.Walk B M y v

theorem Board.Walk.trans {B : Board V} {M : V → Prop} {y u v : V → Int} (a : B.Walk M y u)
    (b : B.Walk M u v) : B.Walk M y v := by
  induction b with
  | stay => exact a
  | turn _ m t ih => exact .turn ih m t

/-- A click from a legal position ends in a legal position. -/
theorem Board.Turn.legal {B : Board V} {i : V} {y y' : V → Int} (t : B.Turn i y y')
    (ok : B.Legal y) : B.Legal y' := by
  obtain ⟨rest, c, mv, free⟩ := t
  have key : ∀ j, B.touch i j → B.bite i j (y' i) ∨ B.bite j i (y' j) := by
    intro j h
    rcases free j h with b | s
    · rw [rest j (B.two h)]; exact .inr b
    · obtain ⟨p, q⟩ := B.ends s
      rcases mv with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
      · exact .inl q
      · exact .inl p
  intro a b h
  by_cases ai : a = i
  · subst ai; exact key b h
  · by_cases bi : b = i
    · subst bi; exact (key a (B.symm h)).symm
    · rw [rest a ai, rest b bi]; exact ok a b h

/-! ### Fine positions -/

/-- At the angle `u` a bite of disc `i`, or a place in one of its slots, is within `w` of facing
disc `j`. A click has `N` units. -/
def Board.Shows (B : Board V) (N : Int) (i j : V) (w u : Int) : Prop :=
  (∃ k, B.bite i j k ∧ N * k - w ≤ u ∧ u ≤ N * k + w) ∨
    ∃ k, B.slot i j k ∧ N * k - w ≤ u ∧ u ≤ N * (k + 1) + w

/-- The law of the watched rim point. A legal position has a bite of `i` within `m i` of facing `j`
or a bite of `j` within `r j` of facing `i`, for both orders of every touching pair. -/
def Solid (B : Board V) (N m r : V → Int) (free : (V → Int) → Prop) : Prop :=
  ∀ x, free x → ∀ i j, B.touch i j →
    B.Shows (N i) i j (m i) (x i) ∨ B.Shows (N j) j i (r j) (x j)

/-- The bites clear. If of every touching pair one disc faces the other exactly with a bite or
a slot, the position is legal. -/
def Clears (B : Board V) (N : V → Int) (free : (V → Int) → Prop) : Prop :=
  ∀ x, (∀ i j, B.touch i j → B.Shows (N i) i j 0 (x i) ∨ B.Shows (N j) j i 0 (x j)) → free x

/-- A motion in small steps of at most `e` units. All discs in `M` may turn at once. -/
inductive Motion (free : (V → Int) → Prop) (e : Int) (M : V → Prop) (x : V → Int) :
    (V → Int) → Prop
  | stay : Motion free e M x x
  | step {u v} : Motion free e M x u → (∀ i, u i - e ≤ v i ∧ v i ≤ u i + e) →
      (∀ i, ¬ M i → v i = u i) → free v → Motion free e M x v

/-- The whole position `y` on the fine scale. -/
def fine (N : V → Int) (y : V → Int) : V → Int := fun i => N i * y i

/-- Some neighbour sees two bites on neighbouring clicks with a horn between them. -/
def Board.Horned (B : Board V) (i : V) : Prop :=
  ∃ j k, B.touch i j ∧ B.bite i j k ∧ B.bite i j (k + 1) ∧ ¬ B.slot i j k

/-- The numbers that make half positions useless. -/
structure Fits (B : Board V) (N m r A : V → Int) (e : Int) : Prop where
  deep : ∀ i, r i + e ≤ A i
  half : ∀ i, 2 * A i < N i
  rim : ∀ i, m i + A i < N i
  horn : ∀ i, B.Horned i → m i + e ≤ A i
  near : ∀ i, 0 ≤ r i
  small : 0 ≤ e

/-! ### Rounding with memory -/

/-- The angle `u` is still held by the click `k`. It is not within `A` of another click. -/
def Hold (N A k u : Int) : Prop := N * k - (N - A) < u ∧ u < N * k + (N - A)

/-- How the memory changes in a small step. A disc that lets go of `k` has just come within `A` of a
neighbouring click `k'` and is still at least `A + 1 - e` short of it. -/
def Next (N A e k u k' : Int) : Prop :=
  (k' = k ∧ Hold N A k u) ∨
  (k' = k + 1 ∧ N * k' - A ≤ u ∧ u ≤ N * k' - (A + 1 - e)) ∨
  (k' = k - 1 ∧ N * k' + (A + 1 - e) ≤ u ∧ u ≤ N * k' + A)

theorem up (N : Int) {k l : Int} (h : k < l) (pos : 0 ≤ N) : N * k + N ≤ N * l := by
  have := Int.mul_le_mul_of_nonneg_left (show k + 1 ≤ l from h) pos
  rwa [Int.mul_add, Int.mul_one] at this

theorem succ_mul (N k : Int) : N * (k + 1) = N * k + N := by rw [Int.mul_add, Int.mul_one]
theorem pred_mul (N k : Int) : N * (k - 1) = N * k - N := by rw [Int.mul_sub, Int.mul_one]

theorem next_exists {N A e k u v : Int} (h : Hold N A k u) (a : u - e ≤ v) (b : v ≤ u + e) :
    ∃ k', Next N A e k v k' := by
  obtain ⟨p, q⟩ := h
  by_cases c : v < N * k + (N - A)
  · by_cases d : N * k - (N - A) < v
    · exact ⟨k, .inl ⟨rfl, d, c⟩⟩
    · refine ⟨k - 1, .inr (.inr ⟨rfl, ?_, ?_⟩)⟩ <;> rw [pred_mul] <;> omega
  · refine ⟨k + 1, .inr (.inl ⟨rfl, ?_, ?_⟩)⟩ <;> rw [succ_mul] <;> omega

theorem next_hold {N A e k u k' : Int} (h : Next N A e k u k') (half : 2 * A < N) (small : e ≤ A) :
    Hold N A k' u := by
  rcases h with ⟨rfl, h⟩ | ⟨_, p, q⟩ | ⟨_, p, q⟩
  · exact h
  · constructor <;> omega
  · constructor <;> omega

/-- A disc held by a click without a bite shows no bite within `A`. -/
theorem hold_closed {B : Board V} {N A k u w : Int} {i j : V} (h : Hold N A k u)
    (no : ¬ B.bite i j k) (wA : w ≤ A) (pos : 0 ≤ N) : ¬ B.Shows N i j w u := by
  obtain ⟨p, q⟩ := h
  rintro (⟨l, b, s, t⟩ | ⟨l, b, s, t⟩)
  · rcases Int.lt_trichotomy l k with c | c | c
    · have := up N c pos; omega
    · exact no (c ▸ b)
    · have := up N c pos; omega
  · obtain ⟨b, b'⟩ := B.ends b
    rcases Int.lt_trichotomy l k with c | c | c
    · rcases (show l + 1 < k ∨ l + 1 = k by omega) with c | c
      · have := up N c pos; omega
      · exact no (c ▸ b')
    · exact no (c ▸ b)
    · have := up N c pos; omega

/-- A disc that has just come near a click without a bite shows no bite within `w < N - A`. -/
theorem near_closed {B : Board V} {N A e k u k' w : Int} {i j : V} (h : Next N A e k u k')
    (ne : k' ≠ k) (no : ¬ B.bite i j k') (wA : w + A < N) (small : e ≤ A) (pos : 0 ≤ N) :
    ¬ B.Shows N i j w u := by
  have near : N * k' - A ≤ u ∧ u ≤ N * k' + A := by
    rcases h with ⟨h, _⟩ | ⟨_, p, q⟩ | ⟨_, p, q⟩
    · exact absurd h ne
    · constructor <;> omega
    · constructor <;> omega
  obtain ⟨p, q⟩ := near
  rintro (⟨l, b, s, t⟩ | ⟨l, b, s, t⟩)
  · rcases Int.lt_trichotomy l k' with c | c | c
    · have := up N c pos; omega
    · exact no (c ▸ b)
    · have := up N c pos; omega
  · obtain ⟨b, b'⟩ := B.ends b
    rcases Int.lt_trichotomy l k' with c | c | c
    · rcases (show l + 1 < k' ∨ l + 1 = k' by omega) with c | c
      · have := up N c pos; omega
      · exact no (c ▸ b')
    · exact no (c ▸ b)
    · have := up N c pos; omega

/-- The cell between two neighbouring clicks. -/
def Cell (c k k' : Int) : Prop := k = c ∧ k' = c + 1 ∨ k = c + 1 ∧ k' = c

/-- While a disc changes clicks outside a slot, no bite is within `w ≤ A - e`. -/
theorem passing {B : Board V} {N A e k u k' w c : Int} {i j : V} (h : Next N A e k u k')
    (cell : Cell c k k') (no : ¬ B.slot i j c) (wA : w + e ≤ A) (half : 2 * A < N) (small : 0 ≤ e)
    (pos : 0 ≤ N) : ¬ B.Shows N i j w u := by
  have inside : N * c + w < u ∧ u < N * c + N - w := by
    rcases cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with ⟨h, _⟩ | ⟨_, p, q⟩ | ⟨h, _, _⟩
      · omega
      · rw [succ_mul] at p q; constructor <;> omega
      · omega
    · rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, p, q⟩
      · omega
      · omega
      · constructor <;> omega
  obtain ⟨p, q⟩ := inside
  rintro (⟨l, _, s, t⟩ | ⟨l, b, s, t⟩)
  · rcases Int.lt_trichotomy l c with d | d | d
    · have := up N d pos; omega
    · subst d; omega
    · have := up N d pos; omega
  · rw [succ_mul] at t
    rcases Int.lt_trichotomy l c with d | d | d
    · have := up N d pos; omega
    · exact no (d ▸ b)
    · have := up N d pos; omega

theorem Next.cell {N A e k u k' : Int} (h : Next N A e k u k') (ne : k' ≠ k) : ∃ c, Cell c k k' := by
  rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact absurd h ne
  · exact ⟨k, .inl ⟨rfl, h⟩⟩
  · exact ⟨k', .inr ⟨by omega, rfl⟩⟩

section
variable {B : Board V} {N m r A : V → Int} {e : Int} {free : (V → Int) → Prop}

theorem Fits.posN (F : Fits B N m r A e) (i : V) : 0 ≤ N i := by
  have := F.half i; have := F.near i; have := F.deep i; have := F.small; omega

theorem Fits.step (F : Fits B N m r A e) (i : V) : e ≤ A i := by
  have := F.near i; have := F.deep i; omega

theorem Fits.rA (F : Fits B N m r A e) (i : V) : r i ≤ A i := by
  have := F.small; have := F.deep i; omega

/-- The heart of the proof. When disc `i` changes clicks, each neighbour shows it a bite, both at
its old click and at its new one, or it looks into a slot. -/
theorem clear_turn (F : Fits B N m r A e) (law : Solid B N m r free) {y y' v : V → Int}
    (ok : B.Legal y) (fv : free v) (nx : ∀ i, Next (N i) (A i) e (y i) (v i) (y' i)) {i j : V}
    (h : B.touch i j) {c : Int} (cell : Cell c (y i) (y' i)) {z : Int} (hz : z = y j ∨ z = y' j) :
    B.bite j i z ∨ B.slot i j c := by
  by_cases s : B.slot i j c
  · exact .inr s
  refine .inl (Classical.byContradiction fun no => ?_)
  have ne : y' i ≠ y i := by rcases cell with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have offr : ¬ B.Shows (N i) i j (r i) (v i) :=
    passing (nx i) cell s (F.deep i) (F.half i) F.small (F.posN i)
  have rimj : B.Shows (N j) j i (m j) (v j) := (law v fv j i (B.symm h)).resolve_right offr
  have new : B.bite j i (y' j) ∨ y' j = y j := by
    by_cases q : y' j = y j
    · exact .inr q
    · exact .inl (Classical.byContradiction fun no' =>
        near_closed (nx j) q no' (F.rim j) (F.step j) (F.posN j) rimj)
  have old : ¬ B.bite j i (y j) := by
    rcases hz with rfl | rfl
    · exact no
    · rcases new with b | q
      · exact absurd b no
      · rw [← q]; exact no
  have offj : ¬ B.Shows (N j) j i (r j) (v j) := by
    by_cases q : y' j = y j
    · have H := next_hold (nx j) (F.half j) (F.step j)
      rw [q] at H
      exact hold_closed H old (F.rA j) (F.posN j)
    · obtain ⟨d, D⟩ := (nx j).cell q
      refine passing (nx j) D (fun t => ?_) (F.deep j) (F.half j) F.small (F.posN j)
      obtain ⟨t, t'⟩ := B.ends t
      rcases D with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at old
      · exact old t
      · exact old t'
  have rimi : B.Shows (N i) i j (m i) (v i) := (law v fv i j h).resolve_right offj
  have b : B.bite i j (y i) := (ok i j h).resolve_right old
  by_cases b' : B.bite i j (y' i)
  · refine passing (nx i) cell s (F.horn i ⟨j, c, h, ?_, ?_, s⟩) (F.half i) F.small (F.posN i) rimi
    · rcases cell with ⟨p, _⟩ | ⟨_, p⟩ <;> rwa [← p]
    · rcases cell with ⟨_, p⟩ | ⟨p, _⟩ <;> rwa [← p]
  · exact near_closed (nx i) ne b' (F.rim i) (F.step i) (F.posN i) rimi

open Classical in
/-- The discs in `l` have changed their click, the others not yet. -/
noncomputable def mix (y y' : V → Int) (l : List V) : V → Int :=
  fun i => if i ∈ l then y' i else y i

/-- One small step becomes single clicks, one disc after another and in any order. -/
theorem small_step (F : Fits B N m r A e) (law : Solid B N m r free) {M : V → Prop}
    {y y' v : V → Int} (ok : B.Legal y) (fv : free v)
    (nx : ∀ i, Next (N i) (A i) e (y i) (v i) (y' i)) (still : ∀ i, ¬ M i → y' i = y i) :
    ∀ l : List V, B.Walk M y (mix y y' l) ∧ B.Legal (mix y y' l)
  | [] => by
    have e : mix y y' [] = y := by funext i; simp [mix]
    rw [e]; exact ⟨.stay, ok⟩
  | i :: l => by
    obtain ⟨w, g⟩ := small_step F law ok fv nx still l
    have other : ∀ j, j ≠ i → mix y y' (i :: l) j = mix y y' l j := by
      intro j ji
      unfold mix
      by_cases q : j ∈ l
      · rw [if_pos q, if_pos (List.mem_cons_of_mem i q)]
      · rw [if_neg q, if_neg fun c => (List.mem_cons.1 c).elim ji q]
    have new : mix y y' (i :: l) i = y' i := if_pos (List.mem_cons_self i l)
    by_cases same : mix y y' (i :: l) i = mix y y' l i
    · have e : mix y y' (i :: l) = mix y y' l := by
        funext j
        by_cases ji : j = i
        · rw [ji]; exact same
        · exact other j ji
      rw [e]; exact ⟨w, g⟩
    · have old : mix y y' l i = y i := by
        unfold mix
        by_cases q : i ∈ l
        · exact absurd (by rw [new]; unfold mix; rw [if_pos q]) same
        · exact if_neg q
      have ne : y' i ≠ y i := by rw [new, old] at same; exact same
      obtain ⟨c, C⟩ := (nx i).cell ne
      have t : B.Turn i (mix y y' l) (mix y y' (i :: l)) := by
        refine ⟨other, c, ?_, fun j h => ?_⟩
        · rw [new, old]; exact C
        · refine clear_turn F law ok fv nx h C ?_
          unfold mix
          by_cases q : j ∈ l
          · exact .inr (if_pos q)
          · exact .inl (if_neg q)
      have Mi : M i := Classical.byContradiction fun q => ne (still i q)
      exact ⟨.turn w Mi t, t.legal g⟩

/-- A motion carries a remembered whole position along. -/
theorem follow (F : Fits B N m r A e) (law : Solid B N m r free) {all : List V}
    (full : ∀ i, i ∈ all) {M : V → Prop} {x x' : V → Int} (motion : Motion free e M x x')
    {y : V → Int} (hold : ∀ i, Hold (N i) (A i) (y i) (x i)) (ok : B.Legal y) :
    ∃ y', (∀ i, Hold (N i) (A i) (y' i) (x' i)) ∧ B.Legal y' ∧ B.Walk M y y' := by
  induction motion with
  | stay => exact ⟨y, hold, ok, .stay⟩
  | step _ near still fv ih =>
    obtain ⟨u, hu, ou, wu⟩ := ih
    have ex := fun i => next_exists (hu i) (near i).1 (near i).2
    have nx := fun i => Classical.choose_spec (ex i)
    have H := fun i => next_hold (nx i) (F.half i) (F.step i)
    have st : ∀ i, ¬ M i → Classical.choose (ex i) = u i := by
      intro i q
      have hi := hu i
      rw [← still i q] at hi
      obtain ⟨p, t⟩ := hi
      rcases nx i with ⟨a, _⟩ | ⟨a, b, _⟩ | ⟨a, _, b⟩
      · exact a
      · rw [a, succ_mul] at b; omega
      · rw [a, pred_mul] at b; omega
    obtain ⟨w, g⟩ := small_step F law ou fv nx st all
    have e : mix u (fun i => Classical.choose (ex i)) all = fun i => Classical.choose (ex i) := by
      funext i; exact if_pos (full i)
    rw [e] at w g
    exact ⟨_, H, g, wu.trans w⟩

theorem hold_fine (F : Fits B N m r A e) (y : V → Int) (i : V) :
    Hold (N i) (A i) (y i) (fine N y i) := by
  have := F.half i; have := F.deep i; have := F.near i; have := F.small
  unfold fine
  constructor <;> omega

theorem hold_whole (F : Fits B N m r A e) {y h : V → Int}
    (H : ∀ i, Hold (N i) (A i) (y i) (fine N h i)) : y = h := by
  funext i
  obtain ⟨p, q⟩ := H i
  have := F.half i; have := F.deep i; have := F.near i; have := F.small
  unfold fine at p q
  rcases Int.lt_trichotomy (y i) (h i) with c | c | c
  · have := up (N i) c (F.posN i); omega
  · exact c
  · have := up (N i) c (F.posN i); omega

/-- **Half positions are useless.** A motion in small steps between whole positions, with any number
of discs turning at once, becomes a walk of single clicks. Discs that never move in the motion never
move in the walk. -/
theorem whole_clicks (F : Fits B N m r A e) (law : Solid B N m r free) {all : List V}
    (full : ∀ i, i ∈ all) {M : V → Prop} {g h : V → Int} (ok : B.Legal g)
    (motion : Motion free e M (fine N g) (fine N h)) : B.Legal h ∧ B.Walk M g h := by
  obtain ⟨y, H, L, w⟩ := follow F law full motion (hold_fine F g) ok
  rw [hold_whole F H] at L w
  exact ⟨L, w⟩

/-- A play is a list of turns. In each turn one disc moves and the others rest. -/
inductive Play (T : V → (V → Int) → (V → Int) → Prop) : List V → (V → Int) → (V → Int) → Prop
  | nil {x} : Play T [] x x
  | cons {i l x u v} : T i x u → Play T l u v → Play T (i :: l) x v

/-- **No turn is saved.** If one disc turns at a time, for any angle and stopping anywhere, then the
same discs in the same order reach the same whole position when every turn ends on a click. -/
theorem turns_kept (F : Fits B N m r A e) (law : Solid B N m r free) {all : List V}
    (full : ∀ i, i ∈ all) {l : List V} {g h : V → Int} (ok : B.Legal g)
    (play : Play (fun i => Motion free e (· = i)) l (fine N g) (fine N h)) :
    Play (fun i => B.Walk (· = i)) l g h := by
  have key : ∀ {l x x'}, Play (fun i => Motion free e (· = i)) l x x' → ∀ {y : V → Int},
      (∀ i, Hold (N i) (A i) (y i) (x i)) → B.Legal y →
      ∃ y', (∀ i, Hold (N i) (A i) (y' i) (x' i)) ∧ Play (fun i => B.Walk (· = i)) l y y' := by
    intro l x x' p
    induction p with
    | nil => intro y H _; exact ⟨y, H, .nil⟩
    | cons t _ ih =>
      intro y H L
      obtain ⟨u, Hu, Lu, w⟩ := follow F law full t H L
      obtain ⟨z, Hz, p⟩ := ih Hu Lu
      exact ⟨z, Hz, .cons w p⟩
  obtain ⟨y, H, p⟩ := key play (hold_fine F g) ok
  rw [hold_whole F H] at p
  exact p

end

/-! ### The converse -/

section
variable {B : Board V} {N : V → Int} {e : Int} {free : (V → Int) → Prop}

theorem Motion.trans {M : V → Prop} {x u v : V → Int} (a : Motion free e M x u)
    (b : Motion free e M u v) : Motion free e M x v := by
  induction b with
  | stay => exact a
  | step _ p q r ih => exact .step ih p q r

open Classical in
/-- The whole position `y` with disc `i` at the fine angle `t`. -/
noncomputable def put (N y : V → Int) (i : V) (t : Int) : V → Int :=
  fun j => if j = i then t else N j * y j

theorem put_free (clear : Clears B N free) {i : V} {y y' : V → Int} (t : B.Turn i y y')
    (ok : B.Legal y) {s : Int} (pos : 0 ≤ N i) (c : Int)
    (hc : y i = c ∧ y' i = c + 1 ∨ y i = c + 1 ∧ y' i = c)
    (lo : N i * c ≤ s) (hi : s ≤ N i * (c + 1)) : free (put N y i s) := by
  obtain ⟨_, d, mv, see⟩ := t
  have cd : d = c := by omega
  subst cd
  have exact' : ∀ a b, B.bite a b (y a) → a ≠ i → B.Shows (N a) a b 0 (put N y i s a) := by
    intro a b h ne
    refine .inl ⟨y a, h, ?_⟩
    unfold put
    rw [if_neg ne]
    constructor <;> omega
  have key : ∀ j, B.touch i j → B.Shows (N i) i j 0 (put N y i s i) ∨
      B.Shows (N j) j i 0 (put N y i s j) := by
    intro j h
    rcases see j h with b | q
    · exact .inr (exact' j i b (B.two h))
    · refine .inl (.inr ⟨d, q, ?_⟩)
      unfold put
      rw [if_pos rfl]
      constructor <;> omega
  refine clear _ fun a b h => ?_
  by_cases ai : a = i
  · subst ai; exact key b h
  · by_cases bi : b = i
    · subst bi; exact (key a (B.symm h)).symm
    · exact (ok a b h).imp (fun q => exact' a b q ai) (fun q => exact' b a q bi)

/-- A click is a motion, and every position on the way is legal. -/
theorem click_glides (clear : Clears B N free) (unit : 1 ≤ e) {M : V → Prop} {i : V} (Mi : M i)
    (pos : 0 ≤ N i) {y y' : V → Int} (t : B.Turn i y y') (ok : B.Legal y) :
    Motion free e M (fine N y) (fine N y') := by
  have t0 := t
  obtain ⟨rest, c, mv, _⟩ := t
  have whole : ∀ z : V → Int, (∀ j, j ≠ i → z j = y j) → fine N z = put N y i (N i * z i) := by
    intro z hz
    funext j
    unfold fine put
    by_cases ji : j = i
    · subst ji; rw [if_pos rfl]
    · rw [if_neg ji, hz j ji]
  have near : ∀ s s' : Int, s - 1 ≤ s' → s' ≤ s + 1 → ∀ j,
      put N y i s j - e ≤ put N y i s' j ∧ put N y i s' j ≤ put N y i s j + e := by
    intro s s' a b j
    unfold put
    by_cases ji : j = i
    · rw [if_pos ji, if_pos ji]; omega
    · rw [if_neg ji, if_neg ji]; omega
  have stay : ∀ s s' : Int, ∀ j, ¬ M j → put N y i s' j = put N y i s j := by
    intro s s' j q
    have ji : j ≠ i := fun h => q (h ▸ Mi)
    unfold put
    rw [if_neg ji, if_neg ji]
  have sm := succ_mul (N i) c
  have rise : ∀ n : Nat, (n : Int) ≤ N i →
      Motion free e M (put N y i (N i * c)) (put N y i (N i * c + n)) := by
    intro n
    induction n with
    | zero => intro _; rw [show N i * c + ((0 : Nat) : Int) = N i * c by omega]; exact .stay
    | succ n ih =>
      intro h
      refine .step (ih (by omega)) (near _ _ (by omega) (by omega)) (stay _ _) ?_
      exact put_free clear t0 ok pos c mv (by omega) (by omega)
  have fall : ∀ n : Nat, (n : Int) ≤ N i →
      Motion free e M (put N y i (N i * (c + 1))) (put N y i (N i * (c + 1) - n)) := by
    intro n
    induction n with
    | zero => intro _; rw [show N i * (c + 1) - ((0 : Nat) : Int) = N i * (c + 1) by omega]; exact .stay
    | succ n ih =>
      intro h
      refine .step (ih (by omega)) (near _ _ (by omega) (by omega)) (stay _ _) ?_
      exact put_free clear t0 ok pos c mv (by omega) (by omega)
  have nat : ((N i).toNat : Int) = N i := Int.toNat_of_nonneg pos
  rw [whole y fun _ _ => rfl, whole y' rest]
  rcases mv with ⟨p, q⟩ | ⟨p, q⟩
  · have := rise (N i).toNat (by omega)
    rw [nat, ← sm] at this
    rw [p, q]; exact this
  · have := fall (N i).toNat (by omega)
    rw [nat, show N i * (c + 1) - N i = N i * c by omega] at this
    rw [p, q]; exact this

theorem Board.Walk.legal {M : V → Prop} {y z : V → Int} (w : B.Walk M y z) (ok : B.Legal y) :
    B.Legal z := by
  induction w with
  | stay => exact ok
  | turn _ _ t ih => exact t.legal ih

theorem walk_glides (clear : Clears B N free) (unit : 1 ≤ e) (pos : ∀ i, 0 ≤ N i) {M : V → Prop}
    {y z : V → Int} (w : B.Walk M y z) (ok : B.Legal y) : Motion free e M (fine N y) (fine N z) := by
  induction w with
  | stay => exact .stay
  | turn w Mi t ih => exact ih.trans (click_glides clear unit Mi (pos _) t (w.legal ok))

/-- **Motion and whole clicks join the same whole positions.** -/
theorem glide_iff_whole {m r A : V → Int} (F : Fits B N m r A e) (law : Solid B N m r free)
    (clear : Clears B N free) (unit : 1 ≤ e) {all : List V} (full : ∀ i, i ∈ all) {M : V → Prop}
    {g h : V → Int} (ok : B.Legal g) :
    Motion free e M (fine N g) (fine N h) ↔ B.Walk M g h :=
  ⟨fun c => (whole_clicks F law full ok c).2, fun w => walk_glides clear unit F.posN w ok⟩

/-- **A waiting ring never frees itself.** Every disc of `C` has a neighbour in `C` that shows it no
bite, and looks at that neighbour through no slot. Then no disc of `C` ever turns. -/
theorem waiting_ring {M : V → Prop} (C : V → Prop) {y z : V → Int}
    (wait : ∀ i, C i → ∃ j, C j ∧ B.touch i j ∧ ¬ B.bite j i (y j) ∧ ∀ k, ¬ B.slot i j k)
    (w : B.Walk M y z) : ∀ i, C i → z i = y i := by
  induction w with
  | stay => exact fun _ _ => rfl
  | @turn u v i _ _ t ih =>
    intro a ca
    obtain ⟨rest, c, _, see⟩ := t
    by_cases ai : a = i
    · subst ai
      obtain ⟨j, cj, h, no, ns⟩ := wait a ca
      rcases see j h with b | s
      · rw [ih j cj] at b; exact absurd b no
      · exact absurd s (ns c)
    · rw [rest a ai]; exact ih a ca

end

end BittenDiscs

#print axioms BittenDiscs.whole_clicks
#print axioms BittenDiscs.turns_kept
#print axioms BittenDiscs.glide_iff_whole
#print axioms BittenDiscs.waiting_ring
