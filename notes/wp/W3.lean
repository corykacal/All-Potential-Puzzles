-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods
import UniversalBox

/-!
WORK IN PROGRESS. Proved so far: the new box has the same full arrangements, the same solutions
and the same single slides as the old one (`fits_same`, `crate_same`, `crate_single`), and the
tray, the lid, every plate and every rod are one block each (`crate_made`, `tray_whole`,
`lid_whole`). Unfinished: the order of assembly is tested by program but not proved. The next steps
are the slides of the assembly, the choice of the order of the pieces in each rule, and the proof
that the old plates have to be cut.

# A box of plates and rods that is put together without cutting a plate

`PlatesOnRods.lean` turns every list of rules of at most three pieces each into a closed box of
loose solid blocks, with one flat plate for every piece of the puzzle and one hidden rod for every
rule. There the plates have closed windows, and the rods go through them like a bar through a
fence. The ends of a rod are wider than a window. So every plate has to be cut in two halves and
glued around the rods. Here no moving part is cut, and the box is only five cubes high.

## The new shapes

The axes are as in `PlatesOnRods.lean`: `x` across the rods, `y` along the rods, `z` upward. Rod `r`
owns the columns `8 r` to `8 r + 7`. Plate `i` lies in the layer `3 i + 1` or `3 i + 2`.

* Rods. They do not change.
* Plates. Everything above the windows is cut away. The plate becomes a comb, three cubes high. Its
  spine is the bottom row, and its teeth stand between the rods. The blocks that stop the arms of
  the rods stay where they are, in the two rows above the spine. On the left the top row goes on as
  a tail. The spine grows by one cube from plate to plate and the tail gets shorter, so no plate
  fits into the chamber of another (`comb`).
* Hollow. It is the old hollow up to the height of the windows, with a groove for every tail
  (`room`).
* Walls. They are two solids. The lid is a flat board (`lid`). It keeps the rods in the slots of the
  plates. The tray is the rest, a block that is open at the top (`tray`).

## Order of assembly

1. Put the tray on the table.
2. Put the plates in, one after the other, straight down, each at the place that shows the
   starting position.
3. Put the rods in, one after the other, straight down, each at its upper left place `(0, 0, 1)`.
4. Put the lid on, straight down.

A rod at its upper places rests on the third choice of its rule. So the list of rules is written
with a true statement of the starting position as the third choice of every rule. This only changes
the order of the pieces in a rule. A rule of one piece has only one choice. A rule of two pieces
`[a, b]` has the choices `a`, `b`, `a`, so there the true piece comes first. In a rule of three
pieces the true piece comes last.

A handle below the spine of a plate needs a slit in the floor of the tray that is two cubes long in
direction `y`. A handle on the first columns (`x < 0`) needs such a slit in the lid. The order of
assembly stays the same in both cases.
-/

namespace WholePlates

open PlatesOnRods

variable {V H K I J P : Type}

/-! ### The new shapes -/

/-- The hollow of the new box. It is the old hollow up to the height of the windows, and every
chamber has a groove for the tail of its plate. -/
def room (D : Plan) : Solid := fun x y z =>
  (z ≤ 1 ∧ D.hollow x y z) ∨
  (0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ z = 1 ∧ y / 3 - 2 * D.plates ≤ x ∧ x < -1 - y / 3)

/-- Plate `i` of the new box. It is the old plate up to the height of its windows, with a tail at
the left end of its top row. -/
def comb (D : Plan) (i : Int) : Solid := fun x y z =>
  (z ≤ 1 ∧ D.plate i x y z) ∨ (y = 3 * i + 1 ∧ z = 1 ∧ i - 2 * D.plates ≤ x ∧ x < -1 - i)

/-- The box for a list of rules with `N` plates, where the piece `i` has plate number `code i`.
The rods are those of the old box. -/
def crate (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := room (plan code N F)
  shape p := match p with
    | .inl i => comb (plan code N F) (code i)
    | .inr r => (plan code N F).rod (r.val : Int)
  shown v := .inl (.inl v)

/-- The first corner cube of the new box for `N` plates and `M` rods. -/
def first (N M : Nat) : Place := (-1 - 2 * N, -1 - M, -2)

/-- The last corner cube of the new box for `N` plates and `M` rods. -/
def last (N M : Nat) : Place := (8 * M + 1, 3 * N + M + 1, 2)

/-- All walls of the new box. -/
def walls (D : Plan) : Solid := fun x y z =>
  Inside (first D.plates D.rods) (last D.plates D.rods) x y z ∧ ¬ room D x y z

/-- The lid is the top layer of the walls. -/
def lid (D : Plan) : Solid := fun x y z => walls D x y z ∧ z = 2

/-- The tray is the rest of the walls. -/
def tray (D : Plan) : Solid := fun x y z => walls D x y z ∧ z ≤ 1

/-! ### The same full arrangements as the old box -/

theorem room_height {D : Plan} {x y z : Int} (h : room D x y z) : -1 ≤ z ∧ z ≤ 1 := by
  rcases h with ⟨h1, h⟩ | h
  · refine ⟨?_, h1⟩
    rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h.2.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
  · omega

/-- The lowest row of a chamber. -/
theorem room_floor {D : Plan} {x y : Int} (h : room D x y (-1)) :
    0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ x ≤ 8 * D.rods := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact absurd h.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.1 (by decide)
  · exact absurd h.2.2.2.1 (by decide)

/-- The left end of a chamber. -/
theorem room_left {D : Plan} {x y z : Int} (h : room D x y z) (y0 : 0 ≤ y)
    (y1 : y < 3 * D.plates) (y3 : y % 3 ≠ 0) : y / 3 - 2 * D.plates ≤ x := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | h | h | h | h
    · have := h.2.2.2.1
      omega
    · exact absurd h.2.2.1 y3
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
  · exact h.2.2.2.2.1

/-- Outside the chambers the hollow lies to the right. -/
theorem room_right {D : Plan} {x y z : Int} (h : room D x y z)
    (out : y % 3 = 0 ∨ D.plates = 0) : 0 ≤ x := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · have := h.2.1
      have := h.2.2.1
      have := h.1
      omega
    · exact h.1
    · exact h.2.1
    · exact h.1
    · exact h.1
  · omega

/-- A plate fits only into its own chamber, and there it has its two old places. -/
theorem comb_place (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (comb D i) d x y z → room D x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (-1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have c := h (i - 2 * D.plates + dx) (3 * i + 1 + dy) (1 + dz)
    (.inr ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have flat : dz = 0 := by
    have := (room_height a).1
    have := (room_height c).2
    omega
  subst flat
  have a := room_floor a
  have b := (room_floor b).2.2.2.2
  have c := room_left c a.1 a.2.1 a.2.2.1
  have own : (3 * i + 1 + dy) / 3 = i := by omega
  have still : dx = 0 := by omega
  exact ⟨still, by simp only; omega, rfl⟩

/-- A rod has its four old places. -/
theorem rod_seat (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → room D x y z) :
    (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧ ¬ D.spoiled r := by
  -- the core of the rod stands in a window, so no part of it is in a groove
  have right : 0 ≤ 8 * r + 2 + d.1 := by
    have core : ∀ t : Int, -1 ≤ t → t ≤ 3 * D.plates → (t + d.2.1) % 3 = 0 ∨ D.plates = 0 →
        0 ≤ 8 * r + 2 + d.1 := fun t t0 t1 out =>
      room_right (h (8 * r + 2 + d.1) (t + d.2.1) (0 + d.2.2)
        ⟨by omega, .inl ⟨by omega, by omega, by omega⟩⟩) out
    by_cases N : D.plates = 0
    · exact core (-1) (by omega) (by omega) (.inr N)
    · exact core ((-d.2.1) % 3) (by omega) (by omega) (.inl (by omega))
  -- a rod without arms is enough to find the places
  refine rod_place { D with arm := fun _ _ => False } r r0 rM d fun x y z c => ?_
  have inside : room D x y z ∧ 8 * r + 2 + d.1 ≤ x := by
    obtain ⟨hz, c | c | ⟨f, -⟩ | c⟩ := c
    · exact ⟨h x y z ⟨hz, .inl c⟩, by have := c.1; omega⟩
    · exact ⟨h x y z ⟨hz, .inr (.inl c)⟩, by have := c.2; omega⟩
    · exact f.elim
    · exact ⟨h x y z ⟨hz, .inr (.inr (.inr c))⟩, by have := c.2.2; omega⟩
  rcases inside with ⟨⟨-, h⟩ | h, g⟩
  · exact h
  · exact absurd h (by omega)

/-- The new box has the same full arrangements as the old one. What is cut off a plate lies above
all rods, and the tails lie to the left of all rods. -/
theorem fits_same {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    (crate code N F).Fits a ↔ (build code N F).Fits a := by
  constructor
  · intro fits
    have plates : ∀ i : V ⊕ H, (a (.inl i)).1 = 0 ∧
        ((a (.inl i)).2.1 = 0 ∨ (a (.inl i)).2.1 = 1) ∧ (a (.inl i)).2.2 = 0 := fun i => by
      have := lt i
      exact comb_place (plan code N F) (code i) (by omega) (by show (code i : Int) < N; omega) _
        (fits.inside (.inl i))
    have rods : ∀ r : Fin F.length, ((a (.inr r)).1 = 0 ∨ (a (.inr r)).1 = 1) ∧
        (a (.inr r)).2.1 = 0 ∧ ((a (.inr r)).2.2 = 0 ∨ (a (.inr r)).2.2 = 1) ∧
        ¬ (plan code N F).spoiled r.val := fun r => by
      have := r.isLt
      exact rod_seat (plan code N F) r.val (by omega)
        (by show (r.val : Int) < F.length; omega) _ (fits.inside (.inr r))
    have seat : ∀ i : V ⊕ H, ∃ s, (s = 0 ∨ s = 1) ∧ a (.inl i) = (0, s, 0) := fun i =>
      ⟨(a (.inl i)).2.1, (plates i).2.1, Prod.ext (plates i).1 (Prod.ext rfl (plates i).2.2)⟩
    have across : ∀ (i : V ⊕ H) (r : Fin F.length) x y z,
        Covers ((plan code N F).plate (code i)) (a (.inl i)) x y z →
        Covers ((plan code N F).rod r.val) (a (.inr r)) x y z → False := by
      intro i r x y z hi hr
      refine fits.apart (.inl i) (.inr r) (fun e => nomatch e) x y z (.inl ⟨?_, hi⟩) hr
      have flat : z - (a (.inr r)).2.2 = 0 := hr.1
      have one := (plates i).2.2
      have two := (rods r).2.2.1
      omega
    constructor
    · rintro (i | r) x y z h
      · have := lt i
        obtain ⟨s, hs, e⟩ := seat i
        rw [e] at h
        exact plate_fits (plan code N F) (code i) (by omega)
          (by show (code i : Int) < N; omega) s hs x y z h
      · rcases fits.inside (.inr r) x y z h with g | g
        · exact g.2
        · have h : (plan code N F).rod r.val _ _ _ := h
          have r1 := (rods r).1
          have low : 8 * (r.val : Int) ≤ x - (a (.inr r)).1 := by
            obtain ⟨-, h | h | h | h⟩ := h <;> omega
          omega
    · rintro (i | r) (j | t) ne x y z hp hq
      · obtain ⟨s, hs, e⟩ := seat i
        obtain ⟨t, ht, f⟩ := seat j
        rw [e] at hp
        rw [f] at hq
        exact plates_apart (plan code N F) (code i) (code j)
          (fun e => ne (congrArg Sum.inl (inj i j (by omega)))) s t hs ht x y z hp hq
      · exact across i t x y z hp hq
      · exact across j r x y z hq hp
      · exact fits.apart (.inr r) (.inr t) ne x y z hp hq
  · intro fits
    obtain ⟨s, w, rfl, -⟩ := (fits_iff inj lt small a).1 fits
    have layer : ∀ (i : V ⊕ H) x y z,
        Covers (comb (plan code N F) (code i)) (0, bit (s i), 0) x y z →
        y = 3 * code i + 1 + bit (s i) := by
      rintro i x y z (⟨-, h⟩ | h)
      · have := h.1
        simp only at this
        omega
      · have := h.1
        simp only at this
        omega
    have clear : ∀ (i : V ⊕ H) (r : Fin F.length) x y z,
        Covers (comb (plan code N F) (code i)) (0, bit (s i), 0) x y z →
        Covers ((plan code N F).rod r.val) (bit (w r).1, 0, bit (w r).2) x y z → False := by
      rintro i r x y z (h | h) g
      · exact fits.apart (.inl i) (.inr r) (fun e => nomatch e) x y z h.2 g
      · have l := (rod_lane (plan code N F) g).1
        have h2 := h.2.2.2
        simp only at h2
        omega
    constructor
    · rintro (i | r) x y z h
      · rcases h with h | h
        · refine .inl ⟨?_, fits.inside (.inl i) x y z h.2⟩
          have := h.1
          simp only [place] at this
          omega
        · have := lt i
          have b := bit_or (s i)
          obtain ⟨h1, h2, h3, h4⟩ := h
          have N1 : ((plan code N F).plates : Int) = N := rfl
          simp only [place, N1] at h1 h2 h3 h4
          refine .inr ?_
          rw [N1]
          omega
      · refine .inl ⟨?_, fits.inside (.inr r) x y z h⟩
        have flat : z - bit (w r).2 = 0 := h.1
        have two := bit_or (w r).2
        omega
    · rintro (i | r) (j | t) ne x y z hp hq
      · have a := layer i x y z hp
        have b := layer j x y z hq
        have c := bit_or (s i)
        have d := bit_or (s j)
        exact ne (congrArg Sum.inl (inj i j (by omega)))
      · exact clear i t x y z hp hq
      · exact clear j r x y z hq hp
      · exact fits.apart (.inr r) (.inr t) ne x y z hp hq

/-! ### The same solutions -/

section transfer

variable {h h' : Solid} {s s' : P → Solid} {v : V → P}

/-- Two boxes with the same full arrangements have the same plays. -/
theorem play_of (fits : ∀ a, (Box.mk P h s v).Fits a → (Box.mk P h' s' v).Fits a)
    {a b : P → Place} {k : Nat} (p : (Box.mk P h s v).Play a k b) :
    (Box.mk P h' s' v).Play a k b := by
  induction p with
  | stay f => exact .stay (fits _ f)
  | hidden _ ne slide f ih => exact .hidden ih ne slide (fits _ f)
  | visible _ slide f ih => exact .visible ih slide (fits _ f)

theorem pushes_of (fits : ∀ a, (Box.mk P h s v).Fits a → (Box.mk P h' s' v).Fits a)
    {a b : P → Place} {k : Nat} (p : (Box.mk P h s v).Pushes a k b) :
    (Box.mk P h' s' v).Pushes a k b := by
  induction p with
  | stay f => exact .stay (fits _ f)
  | push S _ push count f ih => exact .push S ih push count (fits _ f)

/-- Two boxes with the same full arrangements are the same puzzle. -/
theorem same_of (fits : ∀ a, (Box.mk P h s v).Fits a ↔ (Box.mk P h' s' v).Fits a)
    {R : (V → Bool) → Prop} (same : (Box.mk P h s v).Same R) : (Box.mk P h' s' v).Same R where
  shows a f := same.shows a ((fits a).2 f)
  positions x := (same.positions x).trans
    ⟨fun ⟨a, f, r⟩ => ⟨a, (fits a).1 f, r⟩, fun ⟨a, f, r⟩ => ⟨a, (fits a).2 f, r⟩⟩
  solutions k a b x y fa fb ra rb := by
    rw [← same.solutions k a b x y ((fits a).2 fa) ((fits b).2 fb) ra rb]
    exact ⟨play_of (h := h') (s := s') fun a => (fits a).2, play_of fun a => (fits a).1⟩

theorem single_of (fits : ∀ a, (Box.mk P h s v).Fits a ↔ (Box.mk P h' s' v).Fits a)
    (single : (Box.mk P h s v).Single) : (Box.mk P h' s' v).Single := fun a k b =>
  ⟨fun p => play_of (fun a => (fits a).1)
      ((single a k b).1 (pushes_of (h := h') (s := s') (fun a => (fits a).2) p)),
    fun p => pushes_of (fun a => (fits a).1)
      ((single a k b).2 (play_of (h := h') (s := s') (fun a => (fits a).2) p))⟩

end transfer

/-- **The new box is the same puzzle as the list of rules.** -/
theorem crate_same {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F)) : (crate code N F).Same R :=
  same_of (fun a => (fits_same inj lt small a).symm) (build_same inj lt small same)

/-- Pushing several parts of the new box at once gains nothing. -/
theorem crate_single {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (all : List H) (complete : ∀ e, e ∈ all) : (crate code N F).Single :=
  single_of (fun a => (fits_same inj lt small a).symm) (build_single inj lt small all complete)

/-! ### Every piece is one block -/

theorem room_closed {D : Plan} {x y z : Int} (h : room D x y z) :
    -1 - 2 * (D.plates : Int) < x ∧ x < 8 * D.rods + 1 ∧ -1 - D.rods < y ∧
      y < 3 * D.plates + D.rods + 1 ∧ -2 < z ∧ z < 2 := by
  have hz := room_height h
  rcases h with ⟨-, h⟩ | h
  · have := hollow_closed D h
    omega
  · omega

/-- Above a free cube of the tray everything is free up to the lid. -/
theorem room_up {D : Plan} {x y t z : Int} (h : room D x y t) (tz : t ≤ z) (z1 : z ≤ 1) :
    room D x y z := by
  rcases h with ⟨-, h⟩ | h
  · refine .inl ⟨z1, ?_⟩
    rcases h with h | ⟨h1, h2, h3, h⟩ | h | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact .inl (by omega)
    · exact .inr (.inl ⟨h1, h2, h3, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Int.le_trans h.2.2.2.2.1 tz, z1⟩)
    · exact .inr (.inr (.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Int.le_trans h.2.2.2.2.2.1 tz, z1⟩))
    · exact .inr (.inr (.inr (.inl ⟨h1, h2, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Int.le_trans h.2.2.2.2.1 tz, z1⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h1, h2, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Int.le_trans h.2.2.2.2.1 tz, z1⟩)))
  · exact .inr (by omega)

/-- A plate is one block. Every tooth and every stop is joined to the spine. -/
theorem comb_whole (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (comb D i) := by
  have foot : ∀ x, -1 - i ≤ x → x ≤ 8 * D.rods → comb D i x (3 * i + 1) (-1) := fun x h1 h2 =>
    .inl ⟨by omega, rfl, h1, h2, by omega, by omega, .inr (.inr (.inl rfl))⟩
  have spine : ∀ x, -1 - i ≤ x → x ≤ 8 * D.rods →
      Way (comb D i) (x, 3 * i + 1, -1) (-1, 3 * i + 1, -1) := fun x h1 h2 =>
    way_x fun t ht => foot t (by omega) (by omega)
  have column : ∀ x z, -1 - i ≤ x → x ≤ 8 * D.rods → -1 ≤ z → z ≤ 1 →
      (x < 0 ∨ x = 8 * D.rods ∨ 6 ≤ x % 8 ∨
        ((x % 8 ≤ 1 ∨ 4 ≤ x % 8) ∧ ¬ D.named (x / 8) i)) →
      Way (comb D i) (x, 3 * i + 1, z) (-1, 3 * i + 1, -1) := by
    intro x z h1 h2 h3 h4 h
    refine Way.trans (way_z (b := -1) fun t ht => ?_) (spine x h1 h2)
    refine .inl ⟨by omega, rfl, h1, h2, by omega, by omega, ?_⟩
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  refine whole_of_root (-1, 3 * i + 1, -1) (foot (-1) (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ (⟨z1, hy, h1, h2, h3, -, h⟩ | ⟨hy, hz, h1, h2⟩)
  · simp only at z1 hy h1 h2 h3 h
    subst hy
    have self : comb D i x (3 * i + 1) z := .inl ⟨z1, rfl, h1, h2, h3, by omega, h⟩
    by_cases left : x < 0
    · exact column x z h1 h2 h3 z1 (.inl left)
    rcases h with h | h | h | h | h | h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact column x z h1 h2 h3 z1 (.inl h)
    · exact column x z h1 h2 h3 z1 (.inr (.inl h))
    · subst h
      exact spine x h1 h2
    · omega
    · exact column x z h1 h2 h3 z1 (.inr (.inr (.inl h)))
    · exact column x z h1 h2 h3 z1 (.inr (.inr (.inr h)))
    · subst h
      exact Way.trans (.step (c := (x, 3 * i + 1, -1)) (.stay self)
          (.inr (.inr ⟨rfl, rfl, .inr (show (-1 : Int) = 0 - 1 by decide)⟩)) (foot x h1 h2))
        (spine x h1 h2)
    · subst h
      exact Way.trans (.step (c := (x, 3 * i + 1, -1)) (.stay self)
          (.inr (.inr ⟨rfl, rfl, .inr (show (-1 : Int) = 0 - 1 by decide)⟩)) (foot x h1 h2))
        (spine x h1 h2)
    · rcases h with h | h
      · have way := column (x - 1) z (by omega) (by omega) h3 z1 (by omega)
        exact Way.trans (.step (c := (x - 1, 3 * i + 1, z)) (.stay self)
          (.inl ⟨.inr rfl, rfl, rfl⟩) way.start) way
      · have way := column (x + 1) z (by omega) (by omega) h3 z1 (by omega)
        exact Way.trans (.step (c := (x + 1, 3 * i + 1, z)) (.stay self)
          (.inl ⟨.inl rfl, rfl, rfl⟩) way.start) way
  · simp only at hy hz h1 h2
    subst hy
    subst hz
    refine Way.trans (way_x (b := -1) fun t ht => ?_)
      (column (-1) 1 (by omega) (by omega) (by omega) (by omega) (.inl (by omega)))
    by_cases c : t < -1 - i
    · exact .inr ⟨rfl, rfl, by omega, c⟩
    · exact .inl ⟨by omega, rfl, by omega, by omega, by omega, by omega, .inl (by omega)⟩

theorem Way.mono {s t : Solid} (st : ∀ x y z, s x y z → t x y z) {a b : Place} (w : Way s a b) :
    Way t a b := by
  induction w with
  | stay h => exact .stay (st _ _ _ h)
  | step _ near inside ih => exact .step ih near (st _ _ _ inside)

theorem corner (N M : Nat) (x y z : Int) : Inside (first N M) (last N M) x y z ↔
    -1 - 2 * (N : Int) ≤ x ∧ x ≤ 8 * M + 1 ∧ -1 - (M : Int) ≤ y ∧ y ≤ 3 * N + M + 1 ∧
      -2 ≤ z ∧ z ≤ 2 := Iff.rfl

/-- In a flat sheet of wall every cube is joined to the same corner cube. -/
theorem sheet {s : Solid} (N M : Nat) (e : Int)
    (full : ∀ x y, -1 - 2 * (N : Int) ≤ x → x ≤ 8 * M + 1 → -1 - (M : Int) ≤ y →
      y ≤ 3 * N + M + 1 → s x y e) {x y : Int} (h1 : -1 - 2 * (N : Int) ≤ x)
    (h2 : x ≤ 8 * M + 1) (h3 : -1 - (M : Int) ≤ y) (h4 : y ≤ 3 * N + M + 1) :
    Way s (x, y, e) (-1 - 2 * (N : Int), 0, e) :=
  (way_x (b := -1 - 2 * (N : Int)) fun t ht => full t y (by omega) (by omega) h3 h4).trans
    (way_y fun t ht => full _ t (by omega) (by omega) (by omega) (by omega))

/-- The lid is one block. It is a flat board without holes. -/
theorem lid_whole (D : Plan) : Whole (lid D) := by
  have full : ∀ x y, -1 - 2 * (D.plates : Int) ≤ x → x ≤ 8 * D.rods + 1 →
      -1 - (D.rods : Int) ≤ y → y ≤ 3 * D.plates + D.rods + 1 → lid D x y 2 :=
    fun x y h1 h2 h3 h4 => ⟨⟨(corner _ _ _ _ _).2 (by omega), fun r => by
      have := room_height r
      omega⟩, rfl⟩
  refine whole_of_root (-1 - 2 * (D.plates : Int), 0, 2)
    (full (-1 - 2 * (D.plates : Int)) 0 (by omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ ⟨⟨h, -⟩, e⟩
  have b := (corner _ _ _ _ _).1 h
  simp only at e b
  subst e
  exact sheet _ _ 2 full b.1 b.2.1 b.2.2.1 b.2.2.2.1

/-- The tray is one block. Everything in it stands on its floor. -/
theorem tray_whole (D : Plan) : Whole (tray D) := by
  have full : ∀ x y, -1 - 2 * (D.plates : Int) ≤ x → x ≤ 8 * D.rods + 1 →
      -1 - (D.rods : Int) ≤ y → y ≤ 3 * D.plates + D.rods + 1 → tray D x y (-2) :=
    fun x y h1 h2 h3 h4 => ⟨⟨(corner _ _ _ _ _).2 (by omega), fun r => by
      have := room_height r
      omega⟩, by omega⟩
  refine whole_of_root (-1 - 2 * (D.plates : Int), 0, -2)
    (full (-1 - 2 * (D.plates : Int)) 0 (by omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ ⟨⟨h, solid⟩, z1⟩
  have b := (corner _ _ _ _ _).1 h
  simp only at z1 b
  refine Way.trans (way_z (a := z) (b := -2) fun t ht => ?_)
    (sheet _ _ (-2) full b.1 b.2.1 b.2.2.1 b.2.2.2.1)
  have below : t ≤ z := by omega
  exact ⟨⟨(corner _ _ _ _ _).2 (by omega), fun r => solid (room_up r below z1)⟩, by omega⟩

/-- Lid and tray together are the walls, and they share no cube. -/
theorem walls_split (D : Plan) (x y z : Int) :
    (walls D x y z ↔ tray D x y z ∨ lid D x y z) ∧ ¬ (tray D x y z ∧ lid D x y z) := by
  refine ⟨⟨fun h => ?_, fun h => h.elim And.left And.left⟩, fun ⟨h, h'⟩ => ?_⟩
  · have b := ((corner _ _ _ _ _).1 h.1).2.2.2.2.2
    by_cases c : z ≤ 1
    · exact .inl ⟨h, c⟩
    · exact .inr ⟨h, by omega⟩
  · have := h.2
    have := h'.2
    omega

/-- The closed walls are one block. -/
theorem walls_whole (D : Plan) : Whole (walls D) := by
  have post : ∀ z, -2 ≤ z → z ≤ 2 → walls D (-1 - 2 * (D.plates : Int)) 0 z := fun z h1 h2 =>
    ⟨(corner _ _ _ _ _).2 (by omega), fun r => by
      have := room_closed r
      omega⟩
  have tw := tray_whole D
  have lw := lid_whole D
  have t0 : tray D (-1 - 2 * (D.plates : Int)) 0 (-2) :=
    ⟨post _ (by omega) (by omega), by omega⟩
  have l0 : lid D (-1 - 2 * (D.plates : Int)) 0 2 := ⟨post _ (by omega) (by omega), rfl⟩
  refine whole_of_root (-1 - 2 * (D.plates : Int), 0, -2) t0.1 ?_
  rintro ⟨x, y, z⟩ h
  rcases (walls_split D x y z).1.1 h with h | h
  · exact Way.mono (fun _ _ _ h => h.1) (tw.2 (x, y, z) (-1 - 2 * (D.plates : Int), 0, -2) h t0)
  · exact (Way.mono (fun _ _ _ h => h.1)
      (lw.2 (x, y, z) (-1 - 2 * (D.plates : Int), 0, 2) h l0)).trans
      (way_z (a := 2) (b := -2) fun t ht => post t (by omega) (by omega))

/-- **The new box can be made.** Its hollow is closed on all sides. Its walls, every plate and
every rod are one block each. The outside measures `8 M + 2 N + 3` by `3 N + 2 M + 3` by `5`
cubes. -/
theorem crate_made {code : V ⊕ H → Nat} {N : Nat} (lt : ∀ i, code i < N)
    {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    (crate code N F).Made (first N F.length) (last N F.length) := by
  have old := build_made lt small
  refine ⟨fun x y z h => room_closed (D := plan code N F) h, walls_whole (plan code N F), ?_, ?_⟩
  · rintro (i | r)
    · have := lt i
      exact comb_whole (plan code N F) (code i) (by omega) (by show (code i : Int) < N; omega)
    · exact old.parts (.inr r)
  · have wide : ∀ x y z, Inside (low N F.length) (high N F.length) x y z → z ≤ 1 →
        Inside (first N F.length) (last N F.length) x y z := by
      intro x y z h z1
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
      simp only [low, high] at h1 h2 h3 h4 h5
      exact (corner _ _ _ _ _).2 (by omega)
    rintro (i | r) x y z h
    · rcases h with h | h
      · exact wide x y z (old.drawn (.inl i) x y z h.2) h.1
      · have := lt i
        have N1 : ((plan code N F).plates : Int) = N := rfl
        rw [N1] at h
        exact (corner _ _ _ _ _).2 (by omega)
    · refine wide x y z (old.drawn (.inr r) x y z h) ?_
      have : z = 0 := h.1
      omega

end WholePlates

#print axioms WholePlates.crate_same
#print axioms WholePlates.crate_single
#print axioms WholePlates.crate_made
#print axioms WholePlates.comb_whole
#print axioms WholePlates.tray_whole
#print axioms WholePlates.lid_whole
