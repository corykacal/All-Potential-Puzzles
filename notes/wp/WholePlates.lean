-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods
import UniversalBox

/-!
WORK IN PROGRESS. Proved so far: the new box has the same full arrangements, the same solutions
and the same single slides as the old one. Not proved yet: that the pieces are connected, the
order of assembly, the choice of the order of the pieces in each rule, and that the old plates
have to be cut.

# A box of plates and rods that is put together without cutting a plate

`PlatesOnRods.lean` turns every list of rules of at most three pieces each into a closed box of
loose solid blocks, with one flat plate for every piece of the puzzle and one hidden rod for every
rule. There the plates have closed windows, and the rods go through them like a bar through a
fence. The ends of a rod are wider than a window. So every plate has to be cut in two halves and
glued around the rods. Here no moving part is cut.

## The new shapes

The axes are as in `PlatesOnRods.lean`: `x` across the rods, `y` along the rods, `z` upward. Rod `r`
owns the columns `8 r` to `8 r + 7`. Plate `i` lies in the layer `3 i + 1` or `3 i + 2`.

* Rods. They do not change.
* Plates. Every window of a plate is opened upward to a slot. The plate becomes a comb. Its spine
  is the bottom row, and its teeth stand between the rods (`slot` and `comb`). The blocks that stop
  the arms of the rods stay where they are, in the two rows above the spine.
* Lid. Over every rod a ridge hangs down from the lid, two cubes wide, all along the rod. It runs
  through the slots of all plates. It keeps the rod from rising out of its window (`ridge` and
  `room`).
* Walls. They are two solids. The lid is the top layer with everything that hangs down from it.
  The tray is the rest (`lid` and `tray`).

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

A handle on a plate can stand on its first columns (`x < 0`) or on its last column. It needs a slit
in the lid that is two cubes long in direction `y`. Then the order of assembly stays the same.
-/

namespace WholePlates

open PlatesOnRods

variable {V H K I J P : Type}

/-! ### The new shapes -/

/-- The ridges of the lid. One hangs over every rod. -/
def ridge (D : Plan) (x z : Int) : Prop :=
  0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ x % 8 ∧ x % 8 ≤ 3 ∧ 2 ≤ z

/-- What is cut out of plate `i` above its windows. -/
def slot (D : Plan) (i x z : Int) : Prop :=
  0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ z ∧
    ((2 ≤ x % 8 ∧ x % 8 ≤ 3) ∨ (x % 8 ≤ 5 ∧ D.named (x / 8) i))

/-- The hollow of the new box: the old hollow without the ridges. -/
def room (D : Plan) : Solid := fun x y z => D.hollow x y z ∧ ¬ ridge D x z

/-- Plate `i` of the new box. It is the old plate without its slots. -/
def comb (D : Plan) (i : Int) : Solid := fun x y z => D.plate i x y z ∧ ¬ slot D i x z

/-- The box for a list of rules with `N` plates, where the piece `i` has plate number `code i`.
The rods are those of the old box. -/
def crate (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := room (plan code N F)
  shape p := match p with
    | .inl i => comb (plan code N F) (code i)
    | .inr r => (plan code N F).rod (r.val : Int)
  shown v := .inl (.inl v)

/-- All walls of the new box. -/
def walls (D : Plan) : Solid := fun x y z =>
  Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧ ¬ room D x y z

/-- The lid is the top layer of the walls with everything that hangs down from it. -/
def lid (D : Plan) : Solid := fun x y z =>
  walls D x y z ∧ (z = D.plates + 4 ∨ (1 ≤ z ∧ D.hollow x y 0))

/-- The tray is the rest of the walls. -/
def tray (D : Plan) : Solid := fun x y z =>
  walls D x y z ∧ ¬ (z = D.plates + 4 ∨ (1 ≤ z ∧ D.hollow x y 0))

/-! ### The same full arrangements as the old box -/

/-- A plate fits only into its own chamber, and there it has its two old places. -/
theorem comb_place (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (comb D i) d x y z → D.hollow x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun s => by
        have := s.1
        simp only at this
        omega⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun s => by
        have := s.2.1
        simp only at this
        omega⟩
  simp only [Plan.hollow, Plan.window] at a b ⊢
  omega

/-- The new box has the same full arrangements as the old one. What is cut out of a plate lies
above all rods, and a ridge of the lid only enters slots of the plates. -/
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
        fun x y z h => (fits.inside (.inl i) x y z h).1
    have rods : ∀ r : Fin F.length, ((a (.inr r)).1 = 0 ∨ (a (.inr r)).1 = 1) ∧
        (a (.inr r)).2.1 = 0 ∧ ((a (.inr r)).2.2 = 0 ∨ (a (.inr r)).2.2 = 1) ∧
        ¬ (plan code N F).spoiled r.val := fun r => by
      have := r.isLt
      exact rod_place (plan code N F) r.val (by omega)
        (by show (r.val : Int) < F.length; omega) _
        fun x y z h => (fits.inside (.inr r) x y z h).1
    have seat : ∀ i : V ⊕ H, ∃ s, (s = 0 ∨ s = 1) ∧ a (.inl i) = (0, s, 0) := fun i =>
      ⟨(a (.inl i)).2.1, (plates i).2.1, Prod.ext (plates i).1 (Prod.ext rfl (plates i).2.2)⟩
    have across : ∀ (i : V ⊕ H) (r : Fin F.length) x y z,
        Covers ((plan code N F).plate (code i)) (a (.inl i)) x y z →
        Covers ((plan code N F).rod r.val) (a (.inr r)) x y z → False := by
      intro i r x y z hi hr
      refine fits.apart (.inl i) (.inr r) (fun e => nomatch e) x y z ⟨hi, fun s => ?_⟩ hr
      have up := s.2.2.1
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
      · exact (fits.inside (.inr r) x y z h).1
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
    constructor
    · rintro (i | r) x y z h
      · refine ⟨fits.inside (.inl i) x y z h.1, fun c => h.2 ?_⟩
        have e : x - 0 = x := by omega
        have f : z - 0 = z := by omega
        show slot (plan code N F) (code i) (x - 0) (z - 0)
        rw [e, f]
        exact ⟨c.1, c.2.1, c.2.2.2.2, .inl ⟨c.2.2.1, c.2.2.2.1⟩⟩
      · refine ⟨fits.inside (.inr r) x y z h, fun c => ?_⟩
        have flat : z - bit (w r).2 = 0 := h.1
        have two := bit_or (w r).2
        have up := c.2.2.2.2
        omega
    · rintro (i | r) (j | t) ne x y z hp hq
      · exact fits.apart (.inl i) (.inl j) ne x y z hp.1 hq.1
      · exact fits.apart (.inl i) (.inr t) ne x y z hp.1 hq
      · exact fits.apart (.inr r) (.inl j) ne x y z hp hq.1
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

end WholePlates

#print axioms WholePlates.crate_same
#print axioms WholePlates.crate_single
