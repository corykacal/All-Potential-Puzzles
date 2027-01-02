-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LongPlays
/-!
Two decks are enough for every machine of straight bars with rules between pairs.

Put all bars of the machine side by side, so that no two of them touch. Lay further bars with two
positions across them. A crossing bar blocks some positions of some bars while it is at 0 and some
positions of other bars while it is at 1. No two crossing bars touch either.

* `decks_exact`: if the crossing bars together forbid exactly the poses that the machine forbids,
  then the two decks are exact for the machine. The player can make the same plays, move for move,
  with moves of crossing bars in between.
* `two_decks`: one crossing bar for each position of each bar is enough, whatever the rules are.
  It reserves that position. At 1 it keeps out everything that may not meet it, and while it is at 0
  the position is closed.
* `two_decks_count`: this takes as many crossing bars as there are positions in all.
* `two_decks_steps`, `two_decks_fewest`: the same poses can be reached, with the same least number
  of moves of the old bars.
* `two_decks_cost`: a play of m moves becomes one of 3m moves. Reserve, move, release.

`Machine`, `Slide`, `Steps` and `Exact` are those of PairGates.lean, `Moves` those of
LongPlays.lean. Real shapes are not treated. See research/bars/relay_bars.md.
-/

namespace TwoDecks

open PairGates LongPlays

universe u v

section
variable {I : Type u} {K : Type v}

/-! ## Crossing bars -/

/-- What one crossing bar blocks, `low` while it is at 0 and `high` while it is at 1. No bar
occurs on both sides. -/
structure Watch (I : Type u) where
  low : I → Nat → Prop
  high : I → Nat → Prop
  apart : ∀ i x y, low i x → ¬ high i y

/-- Some bar of the pose stands at one of the given positions. -/
def Hit (f : I → Nat → Prop) (r : I → Nat) : Prop := ∃ i, f i (r i)

/-- The two decks. Bars of one deck never touch each other. -/
def decks (top : I → Nat) (E : K → Watch I) : Machine (I ⊕ K) where
  top
    | .inl i => top i
    | .inr _ => 1
  ok
    | .inl i, .inr k, x, c => ((E k).low i x → c ≠ 0) ∧ ((E k).high i x → c ≠ 1)
    | _, _, _, _ => True

/-- The poses of the old bars that leave every crossing bar a position. -/
def Fits (top : I → Nat) (E : K → Watch I) (r : I → Nat) : Prop :=
  (∀ i, r i ≤ top i) ∧ ∀ k, ¬ (Hit (E k).low r ∧ Hit (E k).high r)

/-- The old bars of a pose of the two decks. -/
def old (p : I ⊕ K → Nat) : I → Nat := fun i => p (.inl i)

/-- Old bars at `r` and crossing bars at `c`. -/
def both (r : I → Nat) (c : K → Nat) : I ⊕ K → Nat
  | .inl i => r i
  | .inr k => c k

/-- The crossing bar may stand at `c` while the old bars stand at `r`. -/
structure Serves (w : Watch I) (r : I → Nat) (c : Nat) : Prop where
  two : c ≤ 1
  low : Hit w.low r → c ≠ 0
  high : Hit w.high r → c ≠ 1

/-- The plays of the two decks. Moves of crossing bars are silent, a move of an old bar is
recorded. -/
def crossed (top : I → Nat) (E : K → Watch I) : System (I ⊕ K → Nat) I where
  legal := (decks top E).Legal
  quiet p q := (decks top E).Legal p ∧ (decks top E).Legal q ∧ ∃ k, Slide (.inr k) p q
  event p i q := (decks top E).Legal p ∧ (decks top E).Legal q ∧ Slide (.inl i) p q

/-- The given machine as a puzzle on paper. The label of a move is the bar that moves. -/
def plays (M : Machine I) : Rule (I → Nat) I where
  allowed := M.Legal
  change r i s := M.Legal r ∧ M.Legal s ∧ Slide i r s

variable {top : I → Nat} {E : K → Watch I} {M : Machine I}
variable {p q : I ⊕ K → Nat} {r s : I → Nat} {i : I} {c d : K → Nat}

theorem split (p : I ⊕ K → Nat) : p = both (old p) fun k => p (.inr k) := by
  funext j; cases j <;> rfl

theorem decks_legal : (decks top E).Legal p ↔
    (∀ i, old p i ≤ top i) ∧ ∀ k, Serves (E k) (old p) (p (.inr k)) := by
  constructor
  · intro h
    refine ⟨fun i => h.low (.inl i),fun k => ⟨h.low (.inr k),?_,?_⟩⟩
    · intro ⟨i,hit⟩; exact (h.fit (.inl i) (.inr k) (fun e => nomatch e)).1 hit
    · intro ⟨i,hit⟩; exact (h.fit (.inl i) (.inr k) (fun e => nomatch e)).2 hit
  · intro h
    refine ⟨?_,?_⟩
    · intro j; cases j with
      | inl i => exact h.1 i
      | inr k => exact (h.2 k).two
    · intro a b _
      cases a with
      | inr _ => exact True.intro
      | inl i => cases b with
        | inl _ => exact True.intro
        | inr k => exact ⟨fun hit => (h.2 k).low ⟨i,hit⟩,fun hit => (h.2 k).high ⟨i,hit⟩⟩

theorem decks_fits (h : (decks top E).Legal p) : Fits top E (old p) := by
  obtain ⟨a,b⟩ := decks_legal.mp h
  refine ⟨a,fun k hit => ?_⟩
  have x := (b k).two
  have y := (b k).low hit.1
  have z := (b k).high hit.2
  omega

open Classical in
/-- Crossing bars at `c`, except that those in the list stand at `d`. -/
noncomputable def change (c d : K → Nat) (l : List K) : K → Nat :=
  fun k => if k ∈ l then d k else c k

theorem change_rest {l : List K} {j k : K} (e : j ≠ k) :
    change c d (k :: l) j = change c d l j := by
  unfold change
  by_cases h : j ∈ l
  · rw [if_pos h, if_pos (.tail _ h)]
  · rw [if_neg h, if_neg fun h' => h (List.mem_of_ne_of_mem e h')]

/-- While the old bars rest, the crossing bars can be rearranged in any legal way. -/
theorem rearrange (low : ∀ i, r i ≤ top i) (hc : ∀ k, Serves (E k) r (c k))
    (hd : ∀ k, Serves (E k) r (d k)) :
    ∀ l : List K, Drift (crossed top E) (both r c) (both r (change c d l)) := by
  have fine : ∀ l, (decks top E).Legal (both r (change c d l)) := by
    intro l
    refine decks_legal.mpr ⟨low,fun k => ?_⟩
    show Serves (E k) r (change c d l k)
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
    · refine ih.join (.step ⟨fine l,fine (k :: l),k,?_,?_⟩ (.stop _))
      · have a := ((decks_legal.mp (fine l)).2 k).two
        have b := ((decks_legal.mp (fine (k :: l))).2 k).two
        have ne : both r (change c d (k :: l)) (.inr k) ≠ both r (change c d l) (.inr k) := same
        omega
      · intro j ne
        cases j with
        | inl i => rfl
        | inr j => exact change_rest fun e => ne (congrArg Sum.inr e)

/-- For a legal move of an old bar some position of the crossing bar is right before and after. -/
theorem wait (w : Watch I) (hr : ¬ (Hit w.low r ∧ Hit w.high r))
    (hs : ¬ (Hit w.low s ∧ Hit w.high s)) (m : Slide i r s) :
    ∃ c, Serves w r c ∧ Serves w s c := by
  -- One bar moves, so the two poses together do not meet both sides either.
  have mixed : ∀ {a b : I → Nat}, (∀ j, j ≠ i → b j = a j) → ¬ (Hit w.low a ∧ Hit w.high a) →
      ¬ (Hit w.low b ∧ Hit w.high b) → ¬ (Hit w.low a ∧ Hit w.high b) := by
    intro a b rest ha hb ⟨⟨j,hj⟩,⟨l,hl⟩⟩
    by_cases e : l = i
    · have ne : j ≠ i := by
        intro e'; subst e; subst e'; exact w.apart _ _ _ hj hl
      exact hb ⟨⟨j,by rw [rest j ne]; exact hj⟩,⟨l,hl⟩⟩
    · exact ha ⟨⟨j,hj⟩,⟨l,by rw [← rest l e]; exact hl⟩⟩
  have rs := mixed m.rest hr hs
  have sr := mixed (fun j ne => (m.rest j ne).symm) hs hr
  by_cases low : Hit w.low r ∨ Hit w.low s
  · have a : ¬ Hit w.high r := fun h => low.elim (fun l => hr ⟨l,h⟩) fun l => sr ⟨l,h⟩
    have b : ¬ Hit w.high s := fun h => low.elim (fun l => rs ⟨l,h⟩) fun l => hs ⟨l,h⟩
    exact ⟨1,⟨by omega,fun _ => by omega,fun h => absurd h a⟩,
      ⟨by omega,fun _ => by omega,fun h => absurd h b⟩⟩
  · exact ⟨0,⟨by omega,fun h => absurd (Or.inl h) low,fun _ => by omega⟩,
      ⟨by omega,fun h => absurd (Or.inr h) low,fun _ => by omega⟩⟩

/-- **Exact decks.** If the crossing bars together forbid exactly what the machine forbids, then the
two decks are exact for the machine. Every pose of the machine is shown, the crossing bars can be
rearranged freely behind it, and every move of the machine can be made. -/
theorem decks_exact {new : List K} (every : ∀ k, k ∈ new)
    (cover : ∀ r, M.Legal r ↔ Fits M.top E r) :
    Exact (crossed M.top E) (plays M) old where
  sound h := (cover _).mpr (decks_fits h)
  still := by
    intro p q h
    obtain ⟨_,_,k,m⟩ := h
    exact funext fun i => (m.rest (.inl i) fun e => nomatch e).symm
  seen h := ⟨(cover _).mpr (decks_fits h.1),(cover _).mpr (decks_fits h.2.1),h.2.2.one,
    fun j ne => h.2.2.rest (.inl j) fun e => ne (Sum.inl.inj e)⟩
  full := by
    intro r lr
    have f := (cover r).mp lr
    have one : ∀ k, ∃ c, Serves (E k) r c := by
      intro k
      by_cases low : Hit (E k).low r
      · exact ⟨1,by omega,fun _ => by omega,fun h => absurd ⟨low,h⟩ (f.2 k)⟩
      · exact ⟨0,by omega,fun h => absurd h low,fun _ => by omega⟩
    exact ⟨both r fun k => Classical.choose (one k),
      decks_legal.mpr ⟨f.1,fun k => Classical.choose_spec (one k)⟩,rfl⟩
  joined := by
    intro p q lp lq e
    obtain ⟨a,b⟩ := decks_legal.mp lp
    obtain ⟨_,d⟩ := decks_legal.mp lq
    rw [← e] at d
    have h := rearrange a b d new
    have all : change (fun k => p (.inr k)) (fun k => q (.inr k)) new = fun k => q (.inr k) := by
      funext k; unfold change; rw [if_pos (every k)]
    rw [all, ← split p, e, ← split q] at h
    exact h
  exits := by
    intro r i s h
    obtain ⟨lr,ls,m⟩ := h
    have fr := (cover r).mp lr
    have fs := (cover s).mp ls
    have pick := fun k => wait (E k) (fr.2 k) (fs.2 k) m
    have a : (decks M.top E).Legal (both r fun k => Classical.choose (pick k)) :=
      decks_legal.mpr ⟨fr.1,fun k => (Classical.choose_spec (pick k)).1⟩
    have b : (decks M.top E).Legal (both s fun k => Classical.choose (pick k)) :=
      decks_legal.mpr ⟨fs.1,fun k => (Classical.choose_spec (pick k)).2⟩
    refine ⟨_,_,a,b,rfl,rfl,a,b,m.one,?_⟩
    intro j ne
    cases j with
    | inl j => exact m.rest j fun e => ne (congrArg Sum.inl e)
    | inr k => rfl

/-! ## One crossing bar for each position -/

/-- All positions of all bars. -/
abbrev Place (M : Machine I) := (i : I) × Fin (M.top i + 1)

/-- The crossing bar that reserves position `k.2` of bar `k.1`. At 0 it closes this position. At 1 it
keeps the other bars away from all positions that may not occur together with it. -/
def reserve (M : Machine I) (k : Place M) : Watch I where
  low i x := i = k.1 ∧ x = k.2.val
  high j y := j ≠ k.1 ∧ ¬ (M.ok k.1 j k.2.val y ∧ M.ok j k.1 y k.2.val)
  apart _ _ _ h h' := h'.1 h.1

theorem reserve_cover (M : Machine I) (r : I → Nat) :
    M.Legal r ↔ Fits M.top (reserve M) r := by
  constructor
  · intro h
    refine ⟨h.low,?_⟩
    intro k ⟨⟨i,hi,hx⟩,⟨j,ne,no⟩⟩
    subst hi
    apply no
    rw [← hx]
    exact ⟨h.fit _ _ (Ne.symm ne),h.fit _ _ ne⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro i j ne
    apply Classical.byContradiction
    intro no
    have small := h.1 i
    exact h.2 ⟨i,⟨r i,by omega⟩⟩ ⟨⟨i,rfl,rfl⟩,⟨j,Ne.symm ne,fun ok => no ok.1⟩⟩

/-- All numbers below `n`. -/
def below : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => ⟨0,by omega⟩ :: (below n).map Fin.succ

theorem below_mem : ∀ {n : Nat} (x : Fin n), x ∈ below n
  | 0, x => absurd x.isLt (by omega)
  | n+1, ⟨0,_⟩ => .head _
  | n+1, ⟨x+1,h⟩ =>
    .tail _ (List.mem_map.mpr ⟨⟨x,by omega⟩,below_mem _,rfl⟩)

theorem below_length : ∀ n, (below n).length = n
  | 0 => rfl
  | n+1 => by unfold below; rw [List.length_cons, List.length_map, below_length n]

/-- The list of all positions of the listed bars. -/
def places (M : Machine I) : List I → List (Place M)
  | [] => []
  | i :: l => (below (M.top i + 1)).map (fun x => ⟨i,x⟩) ++ places M l

theorem places_mem {bars : List I} : ∀ (k : Place M), k.1 ∈ bars → k ∈ places M bars := by
  induction bars with
  | nil => intro k h; cases h
  | cons i l ih =>
    intro k h
    obtain ⟨j,x⟩ := k
    unfold places
    rw [List.mem_append]
    by_cases e : j = i
    · subst e; exact Or.inl (List.mem_map.mpr ⟨x,below_mem x,rfl⟩)
    · exact Or.inr (ih ⟨j,x⟩ (List.mem_of_ne_of_mem e h))

/-- **How many.** There is one crossing bar for each position, counted over all bars. -/
theorem two_decks_count (M : Machine I) (bars : List I) :
    (places M bars).length = total (fun i => M.top i + 1) bars := by
  induction bars with
  | nil => rfl
  | cons i l ih =>
    unfold places total
    rw [List.length_append, List.length_map, below_length, ih]

/-- **Two decks are enough.** Take any machine of finitely many bars with any rules between pairs.
The machine with the old bars in one deck and one crossing bar for each position is exact for it. -/
theorem two_decks {bars : List I} (every : ∀ i, i ∈ bars) (M : Machine I) :
    Exact (crossed M.top (reserve M)) (plays M) old :=
  decks_exact (new := places M bars) (fun k => places_mem k (every k.1)) (reserve_cover M)

/-- Every move of the two decks is one of an old bar or one of a crossing bar. -/
theorem crossed_steps (lp : (decks top E).Legal p) :
    Steps (decks top E) p q ↔ ∃ x, Play (crossed top E) p x q := by
  constructor
  · intro h
    clear lp
    induction h with
    | stop => exact ⟨[],.stop _⟩
    | @slide p t q j lp lt m _ ih =>
      obtain ⟨x,a⟩ := ih
      cases j with
      | inl i => exact ⟨i :: x,.change ⟨lp,lt,m⟩ a⟩
      | inr k => exact ⟨x,.silent ⟨lp,lt,k,m⟩ a⟩
  · intro h
    obtain ⟨x,a⟩ := h
    clear lp
    induction a with
    | stop => exact .stop _
    | silent h _ ih => obtain ⟨lp,lt,k,m⟩ := h; exact .slide lp lt m ih
    | change h _ ih => exact .slide h.1 h.2.1 h.2.2 ih

theorem walk_moves : ∀ {m : Nat}, (∃ x, Walk (plays M) r x s ∧ x.length = m) ↔ Moves M r m s := by
  intro m
  constructor
  · intro ⟨x,a,e⟩
    subst e
    induction a with
    | stay => exact .stop _
    | move h _ ih => exact .slide h.1 h.2.1 h.2.2 ih
  · intro a
    induction a with
    | stop r => exact ⟨[],.stay r,rfl⟩
    | @slide _ _ _ i _ lp lq m _ ih =>
      obtain ⟨x,b,e⟩ := ih
      exact ⟨i :: x,.move ⟨lp,lq,m⟩ b,congrArg Nat.succ e⟩

/-- The old bars reach the same poses, whatever the crossing bars show at the start and the end. -/
theorem two_decks_steps {bars : List I} (every : ∀ i, i ∈ bars) (M : Machine I)
    {p q : I ⊕ Place M → Nat} (lp : (decks M.top (reserve M)).Legal p)
    (lq : (decks M.top (reserve M)).Legal q) :
    Steps (decks M.top (reserve M)) p q ↔ Steps M (old p) (old q) := by
  rw [crossed_steps lp, (two_decks every M).reach lp lq, steps_moves]
  constructor
  · intro ⟨x,a⟩; exact ⟨x.length,walk_moves.mp ⟨x,a,rfl⟩⟩
  · intro ⟨_,a⟩; obtain ⟨x,b,_⟩ := walk_moves.mpr a; exact ⟨x,b⟩

/-- The least number of moves of old bars is the distance in the given machine. -/
theorem two_decks_fewest {bars : List I} (every : ∀ i, i ∈ bars) (M : Machine I)
    {p q : I ⊕ Place M → Nat} (lp : (decks M.top (reserve M)).Legal p)
    (lq : (decks M.top (reserve M)).Legal q) (n : Nat) :
    Least (fun k => ∃ x, Play (crossed M.top (reserve M)) p x q ∧ x.length = k) n ↔
      Distance M (old p) (old q) n := by
  rw [(two_decks every M).distance lp lq n]
  have e : (fun k => ∃ x, Walk (plays M) (old p) x (old q) ∧ x.length = k) =
      fun k => Moves M (old p) k (old q) := funext fun k => propext walk_moves
  rw [e]; rfl

/-! ## Reserve, move, release -/

/-- The old bars at `r`, with just their own positions reserved. -/
def rest (M : Machine I) (r : I → Nat) : I ⊕ Place M → Nat :=
  both r fun k => if r k.1 = k.2.val then 1 else 0

/-- Both positions of the moving bar are reserved. -/
def hold (M : Machine I) (a r s : I → Nat) : I ⊕ Place M → Nat :=
  both a fun k => if r k.1 = k.2.val ∨ s k.1 = k.2.val then 1 else 0

theorem free (lr : M.Legal r) (k : Place M) (h : r k.1 = k.2.val) : ¬ Hit (reserve M k).high r := by
  intro ⟨j,ne,no⟩
  apply no
  rw [← h]
  exact ⟨lr.fit _ _ (Ne.symm ne),lr.fit _ _ ne⟩

theorem rest_legal (lr : M.Legal r) : (decks M.top (reserve M)).Legal (rest M r) := by
  refine decks_legal.mpr ⟨lr.low,fun k => ?_⟩
  show Serves (reserve M k) r (if r k.1 = k.2.val then 1 else 0)
  by_cases h : r k.1 = k.2.val
  · rw [if_pos h]
    exact ⟨by omega,fun _ => by omega,fun a => absurd a (free lr k h)⟩
  · rw [if_neg h]
    refine ⟨by omega,?_,fun _ => by omega⟩
    intro ⟨i,e,x⟩; subst e; exact absurd x h

theorem hold_legal (lr : M.Legal r) (ls : M.Legal s) (m : Slide i r s) :
    (decks M.top (reserve M)).Legal (hold M r r s) := by
  refine decks_legal.mpr ⟨lr.low,fun k => ?_⟩
  show Serves (reserve M k) r (if r k.1 = k.2.val ∨ s k.1 = k.2.val then 1 else 0)
  by_cases h : r k.1 = k.2.val ∨ s k.1 = k.2.val
  · rw [if_pos h]
    refine ⟨by omega,fun _ => by omega,fun a => ?_⟩
    obtain ⟨j,ne,no⟩ := a
    by_cases at_r : r k.1 = k.2.val
    · exact absurd ⟨j,ne,no⟩ (free lr k at_r)
    · have at_s := h.resolve_left at_r
      have moved : k.1 = i := by
        apply Classical.byContradiction
        intro e; exact at_r ((m.rest _ e).symm.trans at_s)
      have same : s j = r j := m.rest j fun e => ne (e.trans moved.symm)
      exact absurd ⟨j,ne,by rw [same]; exact no⟩ (free ls k at_s)
  · rw [if_neg h]
    refine ⟨by omega,?_,fun _ => by omega⟩
    intro ⟨i,e,x⟩; subst e; exact absurd (Or.inl x) h

theorem hold_swap (M : Machine I) (a r s : I → Nat) : hold M a r s = hold M a s r := by
  unfold hold
  have : (fun k : Place M => if r k.1 = k.2.val ∨ s k.1 = k.2.val then 1 else 0) =
      fun k => if s k.1 = k.2.val ∨ r k.1 = k.2.val then 1 else 0 := by
    funext k
    by_cases h : r k.1 = k.2.val ∨ s k.1 = k.2.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  rw [this]

/-- Reserving the next position is one move. -/
theorem take (ls : M.Legal s) (m : Slide i r s) :
    Slide (.inr ⟨i,⟨s i,by have := ls.low i; omega⟩⟩) (rest M r) (hold M r r s) := by
  have ne : r i ≠ s i := by have := m.one; omega
  refine ⟨Or.inl ?_,?_⟩
  · show (if r i = s i ∨ s i = s i then 1 else 0) = (if r i = s i then 1 else 0) + 1
    rw [if_pos (Or.inr rfl), if_neg ne]
  · intro j other
    cases j with
    | inl _ => rfl
    | inr k =>
      obtain ⟨j,x⟩ := k
      show (if r j = x.val ∨ s j = x.val then 1 else 0) = if r j = x.val then 1 else 0
      by_cases h : r j = x.val
      · rw [if_pos h, if_pos (Or.inl h)]
      · have h' : ¬ s j = x.val := by
          intro e
          by_cases k : j = i
          · subst k
            apply other
            have : x = ⟨s j,by have := ls.low j; omega⟩ := Fin.ext e.symm
            rw [this]
          · exact h ((m.rest j k).symm.trans e)
        rw [if_neg h, if_neg fun o => o.elim h h']

/-- **What it costs.** A play of m moves becomes one of 3m moves that starts and ends with just the
positions of the old bars reserved. -/
theorem two_decks_cost {m : Nat} (a : Moves M r m s) :
    Moves (decks M.top (reserve M)) (rest M r) (3*m) (rest M s) := by
  induction a with
  | stop => exact .stop _
  | @slide r t s i m lr lt sl _ ih =>
    have h1 := hold_legal lr lt sl
    have h2 := hold_legal lt lr sl.back
    have move : Slide (.inl i) (hold M r r t) (hold M t t r) := by
      rw [hold_swap M t t r]
      refine ⟨sl.one,?_⟩
      intro j ne
      cases j with
      | inl j => exact sl.rest j fun e => ne (congrArg Sum.inl e)
      | inr k => rfl
    exact .slide (rest_legal lr) h1 (take lt sl) (.slide h1 h2 move
      (.slide h2 (rest_legal lt) (take lr sl.back).back ih))

end

end TwoDecks
