-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods

/-!
# Handles for the plates and the rods

`PlatesOnRods.lean` builds a closed box of loose solids for every list of rules with at most three
pieces each. Nobody can reach the plates in it. Here the walls get slots, and the plates and rods
get handles that stick out through the slots. A handle is part of the solid that it moves.

* `opened_same` is a general theorem. Cut slots into the walls of a box of loose solids and give
  the parts handles. When four simple conditions hold (`Handled`), the box stays the same puzzle for
  a player who starts with all parts inside.
* `handles_box` is about the box of plates and rods with handles through the floor. It is the same
  puzzle as the rules. The walls with slots are one block, and so is every part with its handle.
  Different handles are at least two cubes apart along the first or the second axis. After one level
  cut through the walls and the plates the box is taken apart by lifting one piece after another.
* `outside_view`, `seen_position` and `outside_tells` say where the handles stand. The player reads
  the position of every plate from outside.
* `plain` is one choice of handles that is good for every list of rules.

Unfinished. Here every plate is cut in two, and its halves are joined after the rods were laid in.
The next step is a cut of the walls that lets whole plates and whole rods slide in.
-/

namespace PlateHandles

open PlatesOnRods

variable {V H I : Type}

/-! ### Slots and handles for any box -/

/-- The box `B` with slots in its walls and with a handle on some of its parts. The walls fill the
block between the corner cubes `lo` and `hi`. Everything outside this block is free, so a part may
also stand outside. -/
def opened (B : Box V) (lo hi : Place) (slot : Solid) (grip : B.Part → Solid) : Box V where
  Part := B.Part
  hollow := fun x y z => B.hollow x y z ∨ slot x y z ∨ ¬ Inside lo hi x y z
  shape := fun p x y z => B.shape p x y z ∨ grip p x y z
  shown := B.shown

/-- Part `p` without its handle lies in the hollow of the closed box when it is shifted by `d`. -/
def Rests (B : Box V) (p : B.Part) (d : Place) : Prop :=
  ∀ x y z, Covers (B.shape p) d x y z → B.hollow x y z

/-- No part has left the box. Apart from its handle every part lies between the corner cubes. -/
def Within (B : Box V) (lo hi : Place) (a : B.Part → Place) : Prop :=
  ∀ p x y z, Covers (B.shape p) (a p) x y z → Inside lo hi x y z

/-- What slots and handles have to satisfy. The hollow is closed. A part that lies in the hollow
and the slots lies in the hollow alone, so the slots give it no new place. In every place that a
part has, its handle has room and meets no other part and no other handle. -/
structure Handled (B : Box V) (lo hi : Place) (slot : Solid) (grip : B.Part → Solid) : Prop where
  closed : ∀ x y z, B.hollow x y z → lo.1 < x ∧ x < hi.1 ∧ lo.2.1 < y ∧ y < hi.2.1 ∧
    lo.2.2 < z ∧ z < hi.2.2
  bars : ∀ p d, (∀ x y z, Covers (B.shape p) d x y z → B.hollow x y z ∨ slot x y z) → Rests B p d
  runs : ∀ p d, Rests B p d → ∀ x y z, Covers (grip p) d x y z →
    B.hollow x y z ∨ slot x y z ∨ ¬ Inside lo hi x y z
  free : ∀ p q, p ≠ q → ∀ d e, Rests B p d → Rests B q e → ∀ x y z, Covers (grip p) d x y z →
    Covers (B.shape q) e x y z ∨ Covers (grip q) e x y z → False

section general

variable {B : Box V} {lo hi : Place} {slot : Solid} {grip : B.Part → Solid}

/-- **Slots and handles change no arrangement.** As long as no part has left the box, the full
arrangements with slots and handles are those of the closed box. -/
theorem opened_fits (h : Handled B lo hi slot grip) (a : B.Part → Place) :
    ((opened B lo hi slot grip).Fits a ∧ Within B lo hi a) ↔ B.Fits a := by
  constructor
  · rintro ⟨fits, within⟩
    refine ⟨fun p => h.bars p (a p) fun x y z c => ?_, fun p q ne x y z c d =>
      fits.apart p q ne x y z (.inl c) (.inl d)⟩
    rcases fits.inside p x y z (.inl c) with k | k | k
    · exact .inl k
    · exact .inr k
    · exact absurd (within p x y z c) k
  · intro fits
    refine ⟨⟨fun p x y z c => ?_, fun p q ne x y z c d => ?_⟩, fun p x y z c => ?_⟩
    · rcases c with c | c
      · exact .inl (fits.inside p x y z c)
      · exact h.runs p _ (fits.inside p) x y z c
    · rcases c with c | c
      · rcases d with d | d
        · exact fits.apart p q ne x y z c d
        · exact h.free q p (Ne.symm ne) _ _ (fits.inside q) (fits.inside p) x y z d (.inl c)
      · exact h.free p q ne _ _ (fits.inside p) (fits.inside q) x y z c d
    · have := h.closed x y z (fits.inside p x y z c)
      unfold Inside
      omega

/-- One step from a full arrangement of the closed box takes no part out of the box. -/
theorem push_within (h : Handled B lo hi slot grip) {S : B.Part → Prop} {a b : B.Part → Place}
    (fits : B.Fits a) (push : Push S a b) : Within B lo hi b := by
  obtain ⟨d, near, go, rest⟩ := push
  intro p x y z c
  by_cases s : S p
  · have c : B.shape p (x - (b p).1) (y - (b p).2.1) (z - (b p).2.2) := c
    rw [go p s] at c
    have ex : x - ((a p).1 + d.1) = x - d.1 - (a p).1 := by omega
    have ey : y - ((a p).2.1 + d.2.1) = y - d.2.1 - (a p).2.1 := by omega
    have ez : z - ((a p).2.2 + d.2.2) = z - d.2.2 - (a p).2.2 := by omega
    simp only at c
    rw [ex, ey, ez] at c
    have k := h.closed _ _ _ (fits.inside p (x - d.1) (y - d.2.1) (z - d.2.2) c)
    unfold Near at near
    unfold Inside
    simp only at near
    omega
  · rw [rest p s] at c
    have k := h.closed _ _ _ (fits.inside p x y z c)
    unfold Inside
    omega

theorem pushes_finish {B : Box V} {a b : B.Part → Place} {k : Nat} (p : B.Pushes a k b) :
    B.Fits b := by
  cases p <;> assumption

theorem play_closed (h : Handled B lo hi slot grip)
    {a b : (opened B lo hi slot grip).Part → Place} {k : Nat} (fa : B.Fits a)
    (p : (opened B lo hi slot grip).Play a k b) : B.Play a k b := by
  induction p with
  | stay _ => exact .stay fa
  | hidden _ other move ok ih =>
    exact .hidden ih other move
      ((opened_fits h _).mp ⟨ok, push_within h ih.finish (slide_push move)⟩)
  | visible _ move ok ih =>
    exact .visible ih move
      ((opened_fits h _).mp ⟨ok, push_within h ih.finish (slide_push move)⟩)

theorem pushes_closed (h : Handled B lo hi slot grip)
    {a b : (opened B lo hi slot grip).Part → Place} {k : Nat} (fa : B.Fits a)
    (p : (opened B lo hi slot grip).Pushes a k b) : B.Pushes a k b := by
  induction p with
  | stay _ => exact .stay fa
  | push S _ move count ok ih =>
    exact .push S ih move count
      ((opened_fits h _).mp ⟨ok, push_within h (pushes_finish ih) move⟩)

/-- **Slots and handles change no play**, when one part moves at a time. -/
theorem opened_play (h : Handled B lo hi slot grip) {a b : B.Part → Place} {k : Nat}
    (fa : B.Fits a) : (opened B lo hi slot grip).Play a k b ↔ B.Play a k b := by
  refine ⟨play_closed h fa, fun p => ?_⟩
  induction p with
  | stay ok => exact .stay ((opened_fits h _).mpr ok).1
  | hidden _ other move ok ih => exact .hidden ih other move ((opened_fits h _).mpr ok).1
  | visible _ move ok ih => exact .visible ih move ((opened_fits h _).mpr ok).1

/-- **Slots and handles change no play**, when several parts may move at once. -/
theorem opened_pushes (h : Handled B lo hi slot grip) {a b : B.Part → Place} {k : Nat}
    (fa : B.Fits a) : (opened B lo hi slot grip).Pushes a k b ↔ B.Pushes a k b := by
  refine ⟨pushes_closed h fa, fun p => ?_⟩
  induction p with
  | stay ok => exact .stay ((opened_fits h _).mpr ok).1
  | push S _ move count ok ih => exact .push S ih move count ((opened_fits h _).mpr ok).1

end general

/-- The box is the same puzzle as `R` for a player who starts with all parts in the box. Here
`In a` says that in the arrangement `a` no part has left the box. No play takes a part out of the
box. Every arrangement in the box shows a position, and the positions that can be shown are the
legal ones. Between two arrangements in the box there is a play with exactly `k` visible slides
exactly when the puzzle has a solution with `k` moves. Moving several parts at once gains
nothing. -/
structure SameInside (B : Box V) (In : (B.Part → Place) → Prop) (R : (V → Bool) → Prop) :
    Prop where
  stays : ∀ a k b, B.Fits a → In a → B.Pushes a k b → In b
  shows : ∀ a, B.Fits a → In a → ∃ x, B.Reads a x
  positions : ∀ x, R x ↔ ∃ a, B.Fits a ∧ In a ∧ B.Reads a x
  solutions : ∀ k a b x y, B.Fits a → In a → B.Fits b → In b → B.Reads a x → B.Reads b y →
    (B.Play a k b ↔ Route R x k y)
  single : ∀ a k b, B.Fits a → In a → (B.Pushes a k b ↔ B.Play a k b)

/-- **A box with slots and handles is the same puzzle as the closed box.** -/
theorem opened_same {B : Box V} {lo hi : Place} {slot : Solid} {grip : B.Part → Solid}
    (h : Handled B lo hi slot grip) {R : (V → Bool) → Prop} (same : B.Same R)
    (single : B.Single) : SameInside (opened B lo hi slot grip) (Within B lo hi) R where
  stays a k b fa wa p := ((opened_fits h b).mpr
    (pushes_finish ((opened_pushes h ((opened_fits h a).mp ⟨fa, wa⟩)).mp p))).2
  shows a fa wa := same.shows a ((opened_fits h a).mp ⟨fa, wa⟩)
  positions x := by
    refine (same.positions x).trans ⟨?_, ?_⟩
    · rintro ⟨a, fa, ra⟩
      exact ⟨a, ((opened_fits h a).mpr fa).1, ((opened_fits h a).mpr fa).2, ra⟩
    · rintro ⟨a, fa, wa, ra⟩
      exact ⟨a, (opened_fits h a).mp ⟨fa, wa⟩, ra⟩
  solutions k a b x y fa wa fb wb ra rb :=
    (opened_play h ((opened_fits h a).mp ⟨fa, wa⟩)).trans
      (same.solutions k a b x y ((opened_fits h a).mp ⟨fa, wa⟩)
        ((opened_fits h b).mp ⟨fb, wb⟩) ra rb)
  single a k b fa wa :=
    (opened_pushes h ((opened_fits h a).mp ⟨fa, wa⟩)).trans
      ((single a k b).trans (opened_play h ((opened_fits h a).mp ⟨fa, wa⟩)).symm)

/-- The same for walks of whole steps. By `glide_iff_whole` of `GridMotion.lean` they are the same
as continuous sliding. -/
theorem inside_steps [Listed V] {B : Box V} {In : (B.Part → Place) → Prop}
    {R : (V → Bool) → Prop} (same : SameInside B In R) {a b : B.Part → Place} {x y : V → Bool}
    (fa : B.Fits a) (ia : In a) (fb : B.Fits b) (ib : In b) (ra : B.Reads a x)
    (rb : B.Reads b y) :
    Steps B.solid (· ≠ none) (grid a) (grid b) ↔ ∃ k, Route R x k y := by
  rw [steps_iff]
  constructor
  · rintro ⟨k, p⟩
    exact ⟨k, (same.solutions k a b x y fa ia fb ib ra rb).mp ((same.single a k b fa ia).mp p)⟩
  · rintro ⟨k, r⟩
    exact ⟨k, (same.single a k b fa ia).mpr
      ((same.solutions k a b x y fa ia fb ib ra rb).mpr r)⟩

/-! ### The handles of plates and rods

All handles go through the floor of the box. So the floor is the front of the puzzle, and the
player looks at it from below or turns the box. A plate gets a flat tab in its own plane. It goes
down through a slot that is two layers long, because the plate has two places. A rod gets a peg
that goes down from its end row through a slot two cubes wide, because the rod has two places
across. The peg goes in and out by one cube, because the rod has two places up and down. -/

/-- Where the handles are. Plate `i` has a tab if `tab i`. The tab covers the columns from `left i`
to `right i`. Rod `r` has a peg if `peg r`. Every handle sticks out by at least `reach` cubes. -/
structure Panel where
  tab : Int → Prop
  left : Int → Int
  right : Int → Int
  peg : Int → Prop
  reach : Nat

/-- Every tab is at least one column wide, and its columns lie between column `-1`, which every
plate has, and the last column of the plates, which has to stay free. Here `M` is the number of
rods. -/
structure Panel.Good (K : Panel) (M : Nat) : Prop where
  first : ∀ i, K.tab i → -1 ≤ K.left i
  wide : ∀ i, K.tab i → K.left i ≤ K.right i
  last : ∀ i, K.tab i → K.right i < 8 * M

/-- The slots in the floor for `N` plates and `M` rods. -/
def Panel.slot (K : Panel) (N M : Nat) : Solid := fun x y z =>
  (z = -2 ∧ 0 ≤ y ∧ y < 3 * N ∧ y % 3 ≠ 0 ∧ K.tab (y / 3) ∧ K.left (y / 3) ≤ x ∧
    x ≤ K.right (y / 3)) ∨
  (y = -1 ∧ -2 ≤ z ∧ z ≤ -1 ∧ 0 ≤ x ∧ x < 8 * M ∧ 4 ≤ x % 8 ∧ x % 8 ≤ 5 ∧ K.peg (x / 8))

/-- The tab of plate `i`. -/
def Panel.tabs (K : Panel) (i : Int) : Solid := fun x y z =>
  K.tab i ∧ y = 3 * i + 1 ∧ K.left i ≤ x ∧ x ≤ K.right i ∧ -2 - K.reach ≤ z ∧ z ≤ -2

/-- The peg of rod `r`. -/
def Panel.pegs (K : Panel) (r : Int) : Solid := fun x y z =>
  K.peg r ∧ x = 8 * r + 4 ∧ y = -1 ∧ -3 - K.reach ≤ z ∧ z ≤ -1

/-- The slots give a plate no new place. Its lowest row is longer than every slot. -/
theorem plate_bars (D : Plan) (K : Panel) (good : K.Good D.rods) (i : Int) (i0 : 0 ≤ i)
    (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate i) d x y z →
      D.hollow x y z ∨ K.slot D.plates D.rods x y z) :
    ∀ x y z, Covers (D.plate i) d x y z → D.hollow x y z := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  have c := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  have f := good.first ((3 * i + 1 + dy) / 3)
  have l := good.last ((3 * i + 1 + dy) / 3)
  simp only [Plan.hollow, Plan.window, Panel.slot] at a b c
  have down : -2 ≤ -1 + dz := by
    rcases a with (a | a | a | a | a) | a | a <;> omega
  have chamber : 0 ≤ 3 * i + 1 + dy ∧ 3 * i + 1 + dy < 3 * D.plates ∧
      (3 * i + 1 + dy) % 3 ≠ 0 ∧ dx ≤ 0 ∧ dz ≤ i - (3 * i + 1 + dy) / 3 := by
    rcases c with (c | c | c | c | c) | c | c
    · omega
    all_goals exact absurd c (by omega)
  have key : dx = 0 ∧ (dy = 0 ∨ dy = 1) ∧ dz = 0 := by
    rcases a with (a | a | a | a | a) | a | a
    · omega
    · exact absurd a (by omega)
    · exact absurd a (by omega)
    · exact absurd a (by omega)
    · exact absurd a (by omega)
    · have f := f a.2.2.2.2.1
      have l := l a.2.2.2.2.1
      rcases b with (b | b | b | b | b) | b | b
      all_goals exact absurd b (by omega)
    · exact absurd a (by omega)
  obtain ⟨rfl, s, rfl⟩ := key
  exact plate_fits D i i0 iN dy s

/-- The slots give a rod no new place. The walls between the chambers have no slots, and the rod
is so long that it always crosses one of them. -/
theorem rod_bars (D : Plan) (K : Panel) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z →
      D.hollow x y z ∨ K.slot D.plates D.rods x y z) :
    ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
  obtain ⟨dx, dy, dz⟩ := d
  have high : 0 ≤ dz := by
    refine Classical.byContradiction fun neg => ?_
    have pick : ∃ t, -1 - r ≤ t ∧ t ≤ 3 * D.plates + D.rods - r ∧ (t + dy) % 3 = 0 :=
      ⟨-1 - r + (1 + r - dy) % 3, by omega, by omega, by omega⟩
    obtain ⟨t, t0, t1, t3⟩ := pick
    have c := h (8 * r + 2 + dx) (t + dy) dz ⟨by simp only; omega, .inl ⟨by simp only; omega,
      by simp only; omega, by simp only; omega⟩⟩
    simp only [Plan.hollow, Plan.window, Panel.slot] at c
    rcases c with (c | c | c | c | c) | c | c
    all_goals exact absurd c (by omega)
  intro x y z c
  rcases h x y z c with k | k
  · exact k
  · have e : z - dz = 0 := c.1
    simp only [Panel.slot] at k
    rcases k with k | k
    all_goals exact absurd k (by omega)

/-- A cube of the tab of plate `i`, when the plate is in one of its two places. -/
theorem tab_cube (K : Panel) {i s x y z : Int} (h : Covers (K.tabs i) (0, s, 0) x y z) :
    K.tab i ∧ y = 3 * i + 1 + s ∧ K.left i ≤ x ∧ x ≤ K.right i ∧ -2 - K.reach ≤ z ∧ z ≤ -2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only [Int.sub_zero] at h1 h2 h3 h4 h5
  exact ⟨h0, by omega, h2, h3, h4, h5⟩

/-- A cube of the peg of rod `r`, when the rod is in one of its four places. -/
theorem peg_cube (K : Panel) {r p q x y z : Int} (h : Covers (K.pegs r) (p, 0, q) x y z) :
    K.peg r ∧ x = 8 * r + 4 + p ∧ y = -1 ∧ -3 - K.reach + q ≤ z ∧ z ≤ -1 + q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp only [Int.sub_zero] at h1 h2 h3 h4
  exact ⟨h0, by omega, h2, by omega, by omega⟩

/-- The handles of the parts of `build code N F`. -/
def Panel.grip (K : Panel) (code : I → Nat) (m : Nat) : I ⊕ Fin m → Solid
  | .inl i => K.tabs (code i)
  | .inr r => K.pegs (r.val : Int)

/-- **The handles of plates and rods satisfy all conditions.** -/
theorem build_handled {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (K : Panel) (good : K.Good F.length) :
    Handled (build code N F) (low N F.length) (high N F.length) (K.slot N F.length)
      (K.grip code F.length) := by
  have N0 : ∀ i, (0 : Int) ≤ code i ∧ (code i : Int) < N := fun i => by
    have := lt i
    omega
  have M0 : ∀ r : Fin F.length, (0 : Int) ≤ r.val ∧ (r.val : Int) < F.length := fun r => by
    have := r.isLt
    omega
  have plateRest : ∀ i d, Rests (build code N F) (.inl i) d →
      d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := fun i d h =>
    plate_place (plan code N F) (code i) (N0 i).1 (N0 i).2 d h
  have rodRest : ∀ r d, Rests (build code N F) (.inr r) d →
      (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧
        ¬ (plan code N F).spoiled r.val := fun r d h =>
    rod_place (plan code N F) r.val (M0 r).1 (M0 r).2 d h
  have closed := fun x y z => @hollow_closed (plan code N F) x y z
  have tab : ∀ i d, Rests (build code N F) (.inl i) d → ∀ x y z, Covers (K.tabs (code i)) d x y z →
      K.tab (code i) ∧ (y = 3 * code i + 1 ∨ y = 3 * code i + 2) ∧ K.left (code i) ≤ x ∧
        x ≤ K.right (code i) ∧ z ≤ -2 := by
    rintro i ⟨dx, dy, dz⟩ h x y z c
    obtain ⟨e1, e2, e3⟩ := plateRest i _ h
    simp only at e1 e2 e3
    subst e1 e3
    have := tab_cube K c
    exact ⟨this.1, by omega, this.2.2.1, this.2.2.2.1, this.2.2.2.2.2⟩
  have peg : ∀ r d, Rests (build code N F) (.inr r) d → ∀ x y z, Covers (K.pegs r.val) d x y z →
      K.peg r.val ∧ (x = 8 * r.val + 4 ∨ x = 8 * r.val + 5) ∧ y = -1 ∧ z ≤ 0 := by
    rintro r ⟨dx, dy, dz⟩ h x y z c
    obtain ⟨e1, e2, e3, -⟩ := rodRest r _ h
    simp only at e1 e2 e3
    subst e2
    have := peg_cube K c
    exact ⟨this.1, by omega, this.2.2.1, by omega⟩
  refine ⟨closed, ?_, ?_, ?_⟩
  · rintro (i | r) d h
    · exact plate_bars (plan code N F) K good (code i) (N0 i).1 (N0 i).2 d h
    · exact rod_bars (plan code N F) K r.val (M0 r).1 (M0 r).2 d h
  · rintro (i | r) d h x y z c
    · obtain ⟨t, hy, h1, h2, hz⟩ := tab i d h x y z c
      have b := N0 i
      by_cases e : z = -2
      · refine .inr (.inl (.inl ?_))
        have q : y / 3 = code i := by omega
        rw [q]
        exact ⟨e, by omega, by omega, by omega, t, h1, h2⟩
      · refine .inr (.inr fun k => ?_)
        have k : (-2 : Int) ≤ z := k.2.2.2.2.1
        omega
    · obtain ⟨t, hx, hy, hz⟩ := peg r d h x y z c
      have b := M0 r
      by_cases e : z = 0
      · refine .inl (.inr (.inr (.inl ?_)))
        show (y = -1 ∨ y = 3 * (N : Int) + 1) ∧ 0 ≤ x ∧ x < 8 * (F.length : Int) ∧ 2 ≤ x % 8 ∧
          x % 8 ≤ 5 ∧ 0 ≤ z ∧ z ≤ 1
        omega
      · by_cases f : -2 ≤ z
        · refine .inr (.inl (.inr ?_))
          have q : x / 8 = r.val := by omega
          rw [q]
          exact ⟨hy, f, by omega, by omega, by omega, by omega, by omega, t⟩
        · refine .inr (.inr fun k => ?_)
          have k : (-2 : Int) ≤ z := k.2.2.2.2.1
          omega
  · rintro (i | r) (j | s) ne d e hd he x y z c g
    · have a := tab i d hd x y z c
      have n : (code i : Int) ≠ code j := fun q => ne (congrArg Sum.inl (inj i j (by omega)))
      rcases g with g | g
      · have b := closed x y z (he x y z g)
        omega
      · have b := tab j e he x y z g
        omega
    · have a := tab i d hd x y z c
      have b := N0 i
      rcases g with g | g
      · have b := closed x y z (he x y z g)
        omega
      · have b := peg s e he x y z g
        omega
    · have a := peg r d hd x y z c
      have b := N0 j
      have place := plateRest j e he
      rcases g with g | g
      · have b : y - e.2.1 = 3 * (code j : Int) + 1 := g.1
        omega
      · have b := tab j e he x y z g
        omega
    · have a := peg r d hd x y z c
      have n : (r.val : Int) ≠ s.val := fun q => ne (congrArg Sum.inr (Fin.ext (by omega)))
      rcases g with g | g
      · obtain ⟨e1, e2, _, e4⟩ := rodRest s e he
        obtain ⟨ex, ey, ez⟩ := e
        simp only at e1 e2
        subst e2
        have b := (rod_cube (plan code N F) s.val e4 ex ez e1 x y z g).2.1
        omega
      · have b := peg s e he x y z g
        omega

/-! ### The box of a list of rules with handles -/

section rules

variable [Listed V] [Listed H]

/-- The box of a list of rules with the handles of the panel `K`. -/
noncomputable def handled (F : List (Rule (V ⊕ H))) (K : Panel) : Box V :=
  opened (box F) (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length)
    (K.slot (size (V ⊕ H)) F.length) (K.grip number F.length)

/-- No part has left the box. Apart from its handle every part lies between the corner cubes of
the walls. -/
def InBox (F : List (Rule (V ⊕ H))) (a : (V ⊕ H) ⊕ Fin F.length → Place) : Prop :=
  Within (box F) (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) a

theorem box_handled (F : List (Rule (V ⊕ H))) (K : Panel) (good : K.Good F.length) :
    Handled (box F) (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length)
      (K.slot (size (V ⊕ H)) F.length) (K.grip number F.length) :=
  build_handled number_inj number_lt K good

/-- As long as no part has left the box, the full arrangements with handles are those of the closed
box. -/
theorem handled_fits (F : List (Rule (V ⊕ H))) (K : Panel) (good : K.Good F.length)
    (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    ((handled F K).Fits a ∧ InBox F a) ↔ (box F).Fits a :=
  opened_fits (box_handled F K good) a

/-- **The box with handles is the same puzzle as the list of rules.** -/
theorem handled_same {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) (K : Panel)
    (good : K.Good F.length) : SameInside (handled F K) (InBox F) R :=
  have closed := rules_box F small same
  opened_same (box_handled F K good) closed.1 closed.2.1

end rules

/-! ### Every piece stays one block -/

theorem way_mono {s t : Solid} (sub : ∀ x y z, s x y z → t x y z) {a b : Place}
    (w : Way s a b) : Way t a b := by
  induction w with
  | stay h => exact .stay (sub _ _ _ h)
  | step _ near inside ih => exact .step ih near (sub _ _ _ inside)

/-- A block stays one block when cubes are added and each of them is joined to it. -/
theorem whole_add {s t : Solid} (hs : Whole s)
    (h : ∀ a, At t a → ∃ b, At s b ∧ Way (fun x y z => s x y z ∨ t x y z) a b) :
    Whole fun x y z => s x y z ∨ t x y z := by
  obtain ⟨⟨c, hc⟩, way⟩ := hs
  have old : ∀ b, At s b → Way (fun x y z => s x y z ∨ t x y z) b c := fun b hb =>
    way_mono (fun _ _ _ h => .inl h) (way b c hb hc)
  refine whole_of_root c (.inl hc) fun a ha => ?_
  rcases ha with ha | ha
  · exact old a ha
  · obtain ⟨b, hb, w⟩ := h a ha
    exact w.trans (old b hb)

theorem whole_congr {s t : Solid} (e : ∀ x y z, s x y z ↔ t x y z) (h : Whole s) : Whole t := by
  have : s = t := funext fun x => funext fun y => funext fun z => propext (e x y z)
  exact this ▸ h

/-- Two halves that touch each other at the cut are one block. -/
theorem whole_halves {s : Solid} (up : Whole (over s)) (down : Whole (under s)) {x y : Int}
    (h0 : s x y 0) (h1 : s x y 1) : Whole s := by
  refine whole_of_root (x, y, 0) h0 ?_
  rintro ⟨a, b, c⟩ ha
  by_cases e : 1 ≤ c
  · have w := way_mono (t := s) (fun _ _ _ h => h.2)
      (up.2 (a, b, c) (x, y, 1) ⟨e, ha⟩ ⟨Int.le_refl 1, h1⟩)
    exact .step w (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) h0
  · exact way_mono (t := s) (fun _ _ _ h => h.2)
      (down.2 (a, b, c) (x, y, 0) ⟨by show c ≤ 0; omega, ha⟩ ⟨Int.le_refl 0, h0⟩)

/-- A plate with its tab is one block, and so are its two halves. The whole tab belongs to the
lower half. -/
theorem plate_tab (D : Plan) (K : Panel) (good : K.Good D.rods) (i : Int) (i0 : 0 ≤ i)
    (iN : i < D.plates) :
    (Whole fun x y z => D.plate i x y z ∨ K.tabs i x y z) ∧
    Whole (over fun x y z => D.plate i x y z ∨ K.tabs i x y z) ∧
    Whole (under fun x y z => D.plate i x y z ∨ K.tabs i x y z) := by
  have row : ∀ {x y z : Int}, K.tabs i x y z → y = 3 * i + 1 ∧ z ≤ -2 ∧ D.plate i x y (-1) := by
    intro x y z h
    obtain ⟨t, hy, hl, hr, -, hz⟩ := h
    have f := good.first i t
    have l := good.last i t
    exact ⟨hy, hz, hy, by omega, by omega, by omega, by omega, .inr (.inr (.inl rfl))⟩
  have up : ∀ {x y z t : Int}, K.tabs i x y z → z ≤ t → t ≤ -2 → K.tabs i x y t := by
    intro x y z t h h1 h2
    obtain ⟨t, hy, hl, hr, hr', -⟩ := h
    exact ⟨t, hy, hl, hr, by omega, h2⟩
  have half := plate_halves D i i0 iN
  refine ⟨whole_add (plate_whole D i i0 iN) ?_, whole_congr ?_ half.1,
    whole_congr (s := fun x y z => under (D.plate i) x y z ∨ K.tabs i x y z) ?_
      (whole_add half.2 ?_)⟩
  · rintro ⟨x, y, z⟩ h
    have h : K.tabs i x y z := h
    have r := row h
    refine ⟨(x, y, -1), r.2.2, way_z fun t ht => ?_⟩
    by_cases e : t = -1
    · exact .inl (e ▸ r.2.2)
    · exact .inr (up h (by omega) (by omega))
  · intro x y z
    constructor
    · exact fun h => ⟨h.1, .inl h.2⟩
    · rintro ⟨c, h | h⟩
      · exact ⟨c, h⟩
      · have := (row h).2.1
        omega
  · intro x y z
    constructor
    · rintro (h | h)
      · exact ⟨h.1, .inl h.2⟩
      · have := (row h).2.1
        exact ⟨by omega, .inr h⟩
    · rintro ⟨c, h | h⟩
      · exact .inl ⟨c, h⟩
      · exact .inr h
  · rintro ⟨x, y, z⟩ h
    have h : K.tabs i x y z := h
    have r := row h
    refine ⟨(x, y, -1), ⟨by show (-1 : Int) ≤ 0; omega, r.2.2⟩, way_z fun t ht => ?_⟩
    by_cases e : t = -1
    · exact .inl ⟨by omega, e ▸ r.2.2⟩
    · exact .inr (up h (by omega) (by omega))

/-- A rod with its peg is one block. -/
theorem rod_peg (D : Plan) (K : Panel) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r)
    (rM : r < D.rods) : Whole fun x y z => D.rod r x y z ∨ K.pegs r x y z := by
  refine whole_add (rod_whole D sound r r0 rM) ?_
  rintro ⟨x, y, z⟩ h
  obtain ⟨t, hx, hy, h1, h2⟩ := h
  simp only at hx hy h1 h2
  subst hx hy
  have foot : D.rod r (8 * r + 4) (-1) 0 := ⟨rfl, .inr (.inl ⟨.inl rfl, .inr rfl⟩)⟩
  refine ⟨(8 * r + 4, -1, 0), foot, way_z fun u hu => ?_⟩
  by_cases e : u = 0
  · exact .inl (e ▸ foot)
  · exact .inr ⟨t, rfl, rfl, by omega, by omega⟩

/-- The walls of a plan with the slots of the panel. -/
def slotted (D : Plan) (K : Panel) : Solid := fun x y z =>
  Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧ ¬ D.hollow x y z ∧
    ¬ K.slot D.plates D.rods x y z

/-- Above a cube of a slot everything up to height 0 is slot or hollow. -/
theorem slot_up (D : Plan) (K : Panel) (good : K.Good D.rods) {x y u z : Int}
    (h : K.slot D.plates D.rods x y u) (uz : u ≤ z) (z0 : z ≤ 0) :
    K.slot D.plates D.rods x y z ∨ D.hollow x y z := by
  rcases h with ⟨hu, h0, h1, h2, t, l, r⟩ | ⟨hy, h1, h2, h3, h4, h5, h6, p⟩
  · have a := good.first _ t
    have b := good.last _ t
    by_cases e : z = -2
    · exact .inl (.inl ⟨e, h0, h1, h2, t, l, r⟩)
    · exact .inr (.inl ⟨h0, h1, h2, by omega, by omega, by omega, by omega⟩)
  · by_cases e : z = 0
    · exact .inr (.inr (.inr (.inl ⟨.inl hy, h3, h4, by omega, h6, by omega, by omega⟩)))
    · exact .inl (.inr ⟨hy, by omega, by omega, h3, h4, h5, h6, p⟩)

/-- **The walls with slots are one block**, and so are their two halves. -/
theorem slotted_whole (D : Plan) (K : Panel) (good : K.Good D.rods) :
    Whole (slotted D K) ∧ Whole (over (slotted D K)) ∧ Whole (under (slotted D K)) := by
  have depth : ∀ {x y z : Int}, K.slot D.plates D.rods x y z → -2 ≤ z ∧ z ≤ -1 := by
    intro x y z h
    rcases h with h | h <;> omega
  have outer : ∀ {x y : Int}, ¬ D.hollow x y (-2) := by
    intro x y h
    have := hollow_closed D h
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  have row : ∀ {x y : Int}, y % 3 = 0 ∨ x = -1 - D.plates → y ≠ -1 ∨ x = -1 - D.plates →
      ¬ K.slot D.plates D.rods x y (-2) := by
    intro x y h h' s
    rcases s with ⟨-, h0, h1, h2, t, l, -⟩ | s
    · have a := good.first _ t
      omega
    · omega
  have lid : Whole (over (slotted D K)) := by
    refine whole_congr (fun x y z => ?_) (walls_halves D).1
    constructor
    · rintro ⟨c, i, h⟩
      refine ⟨c, i, h, fun s => ?_⟩
      have := depth s
      omega
    · rintro ⟨c, i, h, -⟩
      exact ⟨c, i, h⟩
  have tray : Whole (under (slotted D K)) := by
    refine whole_of_root (-1 - D.plates, 0, -2)
      ⟨by show (-2 : Int) ≤ 0; omega, (corner (-1 - D.plates) 0 (-2)).2 (by omega), outer,
        row (.inr rfl) (.inr rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid, free⟩
    have cut : z ≤ 0 := cut
    have b := (corner x y z).1 inside
    have down : ∀ u, -2 ≤ u → u ≤ z →
        ¬ D.hollow x y u ∧ ¬ K.slot D.plates D.rods x y u := fun u _ uz =>
      ⟨fun h => solid (hollow_between D h (hollow_zero D h) uz cut),
        fun h => (slot_up D K good h uz cut).elim free solid⟩
    have next : ∃ v, (v = y ∨ v = y + 1 ∨ v = y - 1) ∧ v ≠ -1 ∧
        (v % 3 = 0 ∨ v < 0 ∨ 3 * D.plates ≤ v) ∧ -1 - (D.rods : Int) ≤ v ∧
        v ≤ 3 * D.plates + D.rods + 1 := by
      by_cases c : y = -1
      · exact ⟨0, by omega⟩
      · by_cases c0 : y % 3 = 0 ∨ y < 0 ∨ 3 * D.plates ≤ y
        · exact ⟨y, by omega⟩
        · by_cases c1 : y % 3 = 1
          · exact ⟨y - 1, by omega⟩
          · exact ⟨y + 1, by omega⟩
    obtain ⟨v, near, v1, v3, lo, hi⟩ := next
    have clear : ∀ u, ¬ K.slot D.plates D.rods u v (-2) := by
      intro u s
      rcases s with ⟨-, h0, h1, h2, -⟩ | s
      · omega
      · omega
    refine (((way_z (a := z) (b := -2) fun u hu => ?_).trans
      (way_y (a := y) (b := v) fun u hu => ?_)).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := v) (b := 0) fun u hu => ?_)
    · have d := down u (by omega) (by omega)
      exact ⟨by omega, (corner x y u).2 (by omega), d.1, d.2⟩
    · have e : u = y ∨ u = v := by omega
      refine ⟨by omega, (corner x u _).2 (by omega), outer, ?_⟩
      rcases e with e | e
      · exact e ▸ (down (-2) (by omega) (by omega)).2
      · exact e ▸ clear x
    · exact ⟨by omega, (corner u v _).2 (by omega), outer, clear u⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer, row (.inr rfl) (.inr rfl)⟩
  have post : ∀ z : Int, 0 ≤ z → z ≤ 1 → slotted D K (-1 - D.plates) 0 z := by
    intro z z0 z1
    refine ⟨(corner _ _ _).2 (by omega), fun h => ?_, fun s => ?_⟩
    · unfold Plan.hollow Plan.window at h
      omega
    · have := depth s
      omega
  exact ⟨whole_halves lid tray (post 0 (by omega) (by omega)) (post 1 (by omega) (by omega)),
    lid, tray⟩

/-! ### Handles never touch each other, and the box can be put together -/

/-- A whole layer of free space lies between the two cubes. -/
def Spaced (a b : Place) : Prop :=
  a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1 ∨ a.2.1 + 2 ≤ b.2.1 ∨ b.2.1 + 2 ≤ a.2.1

theorem spaced_apart {a b : Place} (h : Spaced a b) : a ≠ b ∧ ¬ Near a b := by
  refine ⟨fun e => ?_, fun n => ?_⟩
  · subst e
    unfold Spaced at h
    omega
  · unfold Spaced at h
    unfold Near at n
    omega

section outside

variable [Listed V] [Listed H]

/-- **Different handles never touch.** Whatever places two parts have, a whole layer of free space
lies between their handles. -/
theorem handles_clear (F : List (Rule (V ⊕ H))) (K : Panel) {s t : V ⊕ H → Bool}
    {w u : Fin F.length → Bool × Bool} {p q : (V ⊕ H) ⊕ Fin F.length} (ne : p ≠ q) {a b : Place}
    (ha : At (Covers (K.grip number F.length p) (place s w p)) a)
    (hb : At (Covers (K.grip number F.length q) (place t u q)) b) : Spaced a b := by
  unfold Spaced
  cases p with
  | inl i =>
    have e := tab_cube K ha
    have o := bit_or (s i)
    cases q with
    | inl j =>
      have e' := tab_cube K hb
      have o' := bit_or (t j)
      have other : number i ≠ number j := fun h => ne (congrArg Sum.inl (number_inj i j h))
      omega
    | inr r =>
      have e' := peg_cube K hb
      omega
  | inr r =>
    have e := peg_cube K ha
    have o := bit_or (w r).1
    cases q with
    | inl j =>
      have e' := tab_cube K hb
      have o' := bit_or (t j)
      omega
    | inr v =>
      have e' := peg_cube K hb
      have o' := bit_or (u v).1
      have other : r.val ≠ v.val := fun h => ne (congrArg Sum.inr (Fin.ext h))
      omega

/-- Every column of a handle goes through a slot. -/
theorem grip_column (F : List (Rule (V ⊕ H))) (K : Panel) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} (p : (V ⊕ H) ⊕ Fin F.length) {x y z : Int}
    (h : Covers (K.grip number F.length p) (place s w p) x y z) :
    K.slot (size (V ⊕ H)) F.length x y (-2) := by
  cases p with
  | inl i =>
    obtain ⟨t, hy, l, r, -⟩ := tab_cube K h
    have o := bit_or (s i)
    have lt := number_lt i
    have e : y / 3 = (number i : Int) := by omega
    refine .inl ⟨rfl, by omega, by omega, by omega, ?_⟩
    rw [e]
    exact ⟨t, l, r⟩
  | inr r =>
    obtain ⟨t, hx, hy, -⟩ := peg_cube K h
    have o := bit_or (w r).1
    have e : x / 8 = (r.val : Int) := by omega
    refine .inr ⟨hy, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [e]
    exact t

/-- The walls of the box with slots. -/
def slotWalls (F : List (Rule (V ⊕ H))) (K : Panel) : Solid := fun x y z =>
  Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ∧
    ¬ (handled F K).hollow x y z

theorem slotWalls_iff (F : List (Rule (V ⊕ H))) (K : Panel) (x y z : Int) :
    slotted (plan number (size (V ⊕ H)) F) K x y z ↔ slotWalls F K x y z :=
  ⟨fun h => ⟨h.1, fun c => c.elim h.2.1 fun c => c.elim h.2.2 fun c => c h.1⟩,
    fun h => ⟨h.1, fun c => h.2 (.inl c), fun c => h.2 (.inr (.inl c))⟩⟩

/-- The pieces of the opened box with handles while the parts lie as in `a`. The walls and the
plates are cut once, on the same level as in the closed box. -/
def handlePiece (F : List (Rule (V ⊕ H))) (K : Panel) (a : (box F).Part → Place) :
    Piece (V ⊕ H) (Fin F.length) → Solid
  | .lid => over (slotWalls F K)
  | .top i => Covers (over ((handled F K).shape (.inl i))) (a (.inl i))
  | .rod r => Covers ((handled F K).shape (.inr r)) (a (.inr r))
  | .base i => Covers (under ((handled F K).shape (.inl i))) (a (.inl i))
  | .tray => under (slotWalls F K)

/-- **The box with handles can be put together.** Every piece is one block. In every full
arrangement the lid, the upper halves of the plates, the rods with their pegs and the lower halves
of the plates with their tabs can be lifted straight up in this order. So the tray is filled from
above in the opposite order, and every handle goes down through its slot on the way. -/
theorem handles_open {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) (K : Panel)
    (good : K.Good F.length) {a : (box F).Part → Place} (fits : (box F).Fits a) :
    (∀ p, Whole (handlePiece F K a p)) ∧ Lifts (handlePiece F K a) Piece.turn := by
  have old := (box_opens small fits).2
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
  constructor
  · have W := slotted_whole (plan number (size (V ⊕ H)) F) K good
    have plates := fun i : V ⊕ H => plate_tab (plan number (size (V ⊕ H)) F) K good (number i)
      (by omega) (Int.ofNat_lt.mpr (number_lt i))
    rintro (_ | i | r | i | _)
    · exact whole_congr (fun x y z => and_congr_right fun _ => slotWalls_iff F K x y z) W.2.1
    · exact whole_covers _ (plates i).2.1
    · exact whole_covers _ (rod_peg (plan number (size (V ⊕ H)) F) K
        (plan_sound number_lt small) r.val (by omega) (Int.ofNat_lt.mpr r.isLt))
    · exact whole_covers _ (plates i).2.2
    · exact whole_congr (fun x y z => and_congr_right fun _ => slotWalls_iff F K x y z) W.2.2
  · have lane := fun {r x y z w} => @rod_lane (plan number (size (V ⊕ H)) F) r x y z w
    have split : ∀ p x y z, handlePiece F K (place s w) p x y z →
        piece F (place s w) p x y z ∨
        (∃ i, p = .base i ∧ Covers (K.tabs (number i)) (0, bit (s i), 0) x y z) ∨
        (∃ r, p = .rod r ∧ Covers (K.pegs (r.val : Int)) (bit (w r).1, 0, bit (w r).2) x y z) := by
      rintro (_ | i | r | i | _) x y z h
      · exact .inl ⟨h.1, h.2.1, fun c => h.2.2 (.inl c)⟩
      · rcases h with ⟨c, h | h⟩
        · exact .inl ⟨c, h⟩
        · have c : 1 ≤ z - 0 := c
          have := tab_cube K h
          omega
      · rcases h with h | h
        · exact .inl h
        · exact .inr (.inr ⟨r, rfl, h⟩)
      · rcases h with ⟨c, h | h⟩
        · exact .inl ⟨c, h⟩
        · exact .inr (.inl ⟨i, rfl, h⟩)
      · exact .inl ⟨h.1, h.2.1, fun c => h.2.2 (.inl c)⟩
    -- a handle on its way up meets no cube of the tray
    have tray : ∀ (p : (V ⊕ H) ⊕ Fin F.length) {x y z v : Int},
        Covers (K.grip number F.length p) (place s w p) x y v →
        handlePiece F K (place s w) .tray x y z → False := by
      intro p x y z v hp hq
      have cut : z ≤ 0 := hq.1
      have floor : -2 ≤ z := hq.2.1.2.2.2.2.1
      exact hq.2.2 ((slot_up (plan number (size (V ⊕ H)) F) K good (grip_column F K p hp)
        floor cut).elim (fun c => .inr (.inl c)) .inl)
    intro p q ne turn h x y z hp hq
    have hp := raised hp
    rcases split p _ _ _ hp with hp1 | ⟨i, rfl, tab⟩ | ⟨r, rfl, peg⟩
    · rcases split q _ _ _ hq with hq1 | ⟨j, rfl, tab⟩ | ⟨t, rfl, peg⟩
      · refine old p q ne turn h x y z ?_ hq1
        show piece F (place s w) p (x - 0) (y - 0) (z - h)
        rw [Int.sub_zero, Int.sub_zero]
        exact hp1
      · have e := tab_cube K tab
        cases p with
        | lid =>
          have cut : 1 ≤ z - (h : Int) := hp1.1
          omega
        | top i =>
          have cut : 1 ≤ z - (h : Int) - 0 := hp1.1
          omega
        | rod r =>
          have l := lane hp1
          have o := bit_or (w r).2
          omega
        | base i =>
          have b : -1 ≤ z - (h : Int) - 0 := hp1.2.2.2.2.1
          omega
        | tray => simp [Piece.turn] at turn
      · have e := peg_cube K peg
        have o := bit_or (w t).1
        have o' := bit_or (w t).2
        cases p with
        | lid =>
          have cut : 1 ≤ z - (h : Int) := hp1.1
          omega
        | top i =>
          have cut : 1 ≤ z - (h : Int) - 0 := hp1.1
          omega
        | rod r =>
          have l := lane hp1
          exact ne (congrArg Piece.rod (Fin.ext (by omega)))
        | _ => simp [Piece.turn] at turn
    · have e := tab_cube K tab
      have o := bit_or (s i)
      cases q with
      | base j =>
        have o' := bit_or (s j)
        have l : y - bit (s j) = 3 * (number j : Int) + 1 := by
          rcases hq.2 with c | c
          · exact c.1
          · exact c.2.1
        exact ne (congrArg Piece.base (number_inj i j (by omega)))
      | tray => exact tray (.inl i) tab hq
      | _ => simp [Piece.turn] at turn
    · have e := peg_cube K peg
      have o := bit_or (w r).1
      cases q with
      | rod t =>
        have o' := bit_or (w t).1
        have l : 8 * (t.val : Int) ≤ x ∧ x < 8 * (t.val : Int) + 8 := by
          rcases hq with c | c
          · have := lane c
            omega
          · have := peg_cube K c
            omega
        exact ne (congrArg Piece.rod (Fin.ext (by omega)))
      | base j =>
        have o' := bit_or (s j)
        have l : y - bit (s j) = 3 * (number j : Int) + 1 := by
          rcases hq.2 with c | c
          · exact c.1
          · exact c.2.1
        omega
      | tray => exact tray (.inr r) peg hq
      | _ => simp [Piece.turn] at turn

/-! ### What the player sees -/

/-- Some part covers this cube while the parts lie as in `a`. -/
def Filled (F : List (Rule (V ⊕ H))) (K : Panel) (a : (box F).Part → Place) (x y z : Int) : Prop :=
  ∃ p, Covers ((handled F K).shape p) (a p) x y z

/-- The cube lies outside the block of the walls. -/
def Outside (F : List (Rule (V ⊕ H))) (x y z : Int) : Prop :=
  ¬ Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z

/-- **The picture of the outside.** In a full arrangement the handles are all that stands outside
the walls. The tab of plate number `n` stands in row `3 n + 1` while the plate is in the position
`false` and in row `3 n + 2` while it is in the position `true`. The peg of rod number `r` stands
in row `-1`, in column `8 r + 4` or `8 r + 5`, and it sticks out one cube less while the rod is
up. -/
theorem outside_view {F : List (Rule (V ⊕ H))} (K : Panel) (good : K.Good F.length)
    {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (fits : (box F).Fits (place s w))
    {x y z : Int} (out : Outside F x y z) :
    Filled F K (place s w) x y z ↔
      (∃ i, K.tab (number i) ∧ y = 3 * number i + 1 + bit (s i) ∧ K.left (number i) ≤ x ∧
        x ≤ K.right (number i) ∧ -2 - K.reach ≤ z ∧ z ≤ -3) ∨
      (∃ r : Fin F.length, K.peg r.val ∧ x = 8 * r.val + 4 + bit (w r).1 ∧ y = -1 ∧
        -3 - K.reach + bit (w r).2 ≤ z ∧ z ≤ -3) := by
  have corner : ∀ x y z : Int,
      Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ↔
      -1 - (size (V ⊕ H) : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * size (V ⊕ H) + F.length + 1 ∧ -2 ≤ z ∧ z ≤ size (V ⊕ H) + 4 := fun _ _ _ => Iff.rfl
  have deep : ∀ p : (V ⊕ H) ⊕ Fin F.length,
      Covers (K.grip number F.length p) (place s w p) x y z → z ≤ 0 → z ≤ -3 := by
    intro p h z0
    have bounds : -1 ≤ x ∧ x ≤ 8 * (F.length : Int) ∧ -1 ≤ y ∧
        y ≤ 3 * (size (V ⊕ H) : Int) := by
      rcases grip_column F K p h with ⟨-, h0, h1, -, t, l, r⟩ | c
      · have f := good.first _ t
        have g := good.last _ t
        omega
      · omega
    have not := mt (corner x y z).2 out
    omega
  constructor
  · rintro ⟨p, h | h⟩
    · have c := hollow_closed (plan number (size (V ⊕ H)) F) (fits.inside p x y z h)
      have e1 : ((plan number (size (V ⊕ H)) F).plates : Int) = size (V ⊕ H) := rfl
      have e2 : ((plan number (size (V ⊕ H)) F).rods : Int) = F.length := rfl
      rw [e1, e2] at c
      exact absurd ((corner x y z).2 (by omega)) out
    · have d := deep p h
      cases p with
      | inl i =>
        obtain ⟨t, hy, l, r, z1, z2⟩ := tab_cube K h
        exact .inl ⟨i, t, hy, l, r, z1, d (by omega)⟩
      | inr r =>
        obtain ⟨t, hx, hy, z1, z2⟩ := peg_cube K h
        have o := bit_or (w r).2
        exact .inr ⟨r, t, hx, hy, z1, d (by omega)⟩
  · rintro (⟨i, t, hy, l, r, z1, z2⟩ | ⟨r, t, hx, hy, z1, z2⟩)
    · refine ⟨.inl i, .inr ⟨t, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show y - bit (s i) = 3 * (number i : Int) + 1
        omega
      · show K.left (number i) ≤ x - 0
        omega
      · show x - 0 ≤ K.right (number i)
        omega
      · show -2 - (K.reach : Int) ≤ z - 0
        omega
      · show z - 0 ≤ -2
        omega
    · have o := bit_or (w r).2
      refine ⟨.inr r, .inr ⟨t, ?_, ?_, ?_, ?_⟩⟩
      · show x - bit (w r).1 = 8 * (r.val : Int) + 4
        omega
      · show y - 0 = -1
        omega
      · show -3 - (K.reach : Int) ≤ z - bit (w r).2
        omega
      · show z - bit (w r).2 ≤ -1
        omega

/-- Every cube below the floor is outside. -/
theorem below_outside {F : List (Rule (V ⊕ H))} {x y z : Int} (h : z ≤ -3) : Outside F x y z :=
  fun c => by
    have c : -2 ≤ z := c.2.2.2.2.1
    omega

/-- **The position of a plate is read from outside.** Look at the cube just below the floor in the
first column of the tab and in row `3 n + 2`. It is taken exactly when the plate is in the position
`true`. -/
theorem seen_position {F : List (Rule (V ⊕ H))} (K : Panel) (good : K.Good F.length)
    (long : 1 ≤ K.reach) {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool}
    (fits : (box F).Fits (place s w)) (i : V ⊕ H) (t : K.tab (number i)) :
    Filled F K (place s w) (K.left (number i)) (3 * number i + 2) (-3) ↔ s i = true := by
  rw [outside_view K good fits (below_outside (Int.le_refl _))]
  have wide := good.wide _ t
  constructor
  · rintro (⟨j, -, hy, -⟩ | ⟨r, -, -, hy, -⟩)
    · have o := bit_or (s j)
      have e : i = j := number_inj i j (by omega)
      subst e
      exact bit_inj (b := true) (by show bit (s i) = 1; omega)
    · omega
  · intro h
    refine .inl ⟨i, t, ?_, Int.le_refl _, wide, by omega, Int.le_refl _⟩
    rw [h]
    show 3 * (number i : Int) + 2 = 3 * (number i : Int) + 1 + 1
    omega

/-- **From outside everything is known.** When every plate has a tab and every rod a peg, two full
arrangements that look the same from outside are the same. -/
theorem outside_tells {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) (K : Panel)
    (good : K.Good F.length) (long : 1 ≤ K.reach) (tabs : ∀ i, K.tab i) (pegs : ∀ r, K.peg r)
    {a b : (box F).Part → Place} (fa : (box F).Fits a) (fb : (box F).Fits b)
    (same : ∀ x y z, Outside F x y z → (Filled F K a x y z ↔ Filled F K b x y z)) : a = b := by
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fa
  obtain ⟨t, u, rfl, -⟩ := (fits_iff number_inj number_lt small b).1 fb
  have plates : ∀ i, s i = t i := by
    intro i
    have h := (seen_position K good long fa i (tabs _)).symm.trans
      ((same _ _ _ (below_outside (Int.le_refl _))).trans (seen_position K good long fb i (tabs _)))
    cases e : s i <;> cases e' : t i <;> simp_all
  have half : ∀ {s t : V ⊕ H → Bool} {w u : Fin F.length → Bool × Bool},
      (box F).Fits (place s w) → (box F).Fits (place t u) →
      (∀ x y z, Outside F x y z → (Filled F K (place s w) x y z ↔ Filled F K (place t u) x y z)) →
      ∀ r, bit (w r).1 = bit (u r).1 ∧ bit (u r).2 ≤ bit (w r).2 := by
    intro s t w u fa fb same r
    have o1 := bit_or (w r).1
    have o2 := bit_or (w r).2
    have out : Outside F (8 * r.val + 4 + bit (w r).1) (-1) (-3 - K.reach + bit (w r).2) :=
      below_outside (by omega)
    have h := (outside_view K good fb out).1 ((same _ _ _ out).1 ((outside_view K good fa out).2
      (.inr ⟨r, pegs _, rfl, rfl, Int.le_refl _, by omega⟩)))
    rcases h with ⟨i, -, hy, -⟩ | ⟨v, -, hx, -, hz, -⟩
    · have o := bit_or (t i)
      omega
    · have o3 := bit_or (u v).1
      have e : r = v := Fin.ext (by omega)
      subst e
      omega
  have rods : ∀ r, w r = u r := by
    intro r
    have h := half fa fb same r
    have h' := half fb fa (fun x y z o => (same x y z o).symm) r
    exact Prod.ext (bit_inj h.1) (bit_inj (by omega))
  have e : s = t := funext plates
  have e' : w = u := funext rods
  rw [e, e']

end outside

/-- A panel that is good for every list of rules. Every plate has a tab in column `-1`, every rod
has a peg, and every handle sticks out by at least `reach` cubes. The tabs stand in one line and
the pegs in another. -/
def plain (reach : Nat) : Panel where
  tab _ := True
  left _ := -1
  right _ := -1
  peg _ := True
  reach := reach

theorem plain_good (reach M : Nat) : (plain reach).Good M where
  first _ _ := Int.le_refl _
  wide _ _ := Int.le_refl _
  last _ _ := by
    show (-1 : Int) < 8 * M
    omega

/-- **The box of a list of short rules can be played from outside.** Take a list of rules with at
most three pieces each that writes down the puzzle `R`, and any good panel. The box with slots and
handles is the same puzzle as `R` for a player who starts with all parts in the box, and no play
takes a part out of it. The walls are one block and every part with its handle is one block. In
every full arrangement different handles are spaced, and the box can be taken apart by lifting one
piece after another straight up after the walls and plates were cut on one level. -/
theorem handles_box [Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) (K : Panel)
    (good : K.Good F.length) :
    SameInside (handled F K) (InBox F) R ∧
    Whole (slotWalls F K) ∧ (∀ p, Whole ((handled F K).shape p)) ∧
    ∀ a, (handled F K).Fits a → InBox F a →
      (∀ p q, p ≠ q → ∀ c d, At (Covers (K.grip number F.length p) (a p)) c →
        At (Covers (K.grip number F.length q) (a q)) d → Spaced c d) ∧
      (∀ p, Whole (handlePiece F K a p)) ∧ Lifts (handlePiece F K a) Piece.turn := by
  refine ⟨handled_same F small same K good,
    whole_congr (slotWalls_iff F K) (slotted_whole (plan number (size (V ⊕ H)) F) K good).1, ?_,
    fun a fa ia => ?_⟩
  · rintro (i | r)
    · exact (plate_tab (plan number (size (V ⊕ H)) F) K good (number i) (by omega)
        (Int.ofNat_lt.mpr (number_lt i))).1
    · exact rod_peg (plan number (size (V ⊕ H)) F) K (plan_sound number_lt small) r.val (by omega)
        (Int.ofNat_lt.mpr r.isLt)
  · have fits := (handled_fits F K good a).1 ⟨fa, ia⟩
    refine ⟨?_, handles_open small K good fits⟩
    obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
    exact fun p q ne c d hc hd => handles_clear F K ne hc hd

end PlateHandles

#print axioms PlateHandles.opened_same
#print axioms PlateHandles.handled_fits
#print axioms PlateHandles.handled_same
#print axioms PlateHandles.plate_tab
#print axioms PlateHandles.rod_peg
#print axioms PlateHandles.slotted_whole
#print axioms PlateHandles.handles_clear
#print axioms PlateHandles.handles_open
#print axioms PlateHandles.outside_view
#print axioms PlateHandles.seen_position
#print axioms PlateHandles.outside_tells
#print axioms PlateHandles.handles_box
