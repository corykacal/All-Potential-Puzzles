-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `GridMotion.lean`, `UniversalPuzzle.lean`, `PlatesOnRods.lean`, `MotionMap.lean` and
`CrossedShafts.lean`, in this order.

Every rigid mechanism is the same puzzle as a box whose parts only turn.

This short file joins two others. `MotionMap.lean` shows that a mechanism whose parts slide, turn
or tumble is a finite puzzle and builds a box of sliding blocks for it. `CrossedShafts.lean` builds
a box of shafts that only turn for every finite puzzle whose moves can be reversed. Here the
mechanism and the box of shafts are compared directly.

What is proved:

* `turning_twin`. Take a mechanism with a finite map, as explained in `MotionMap.lean`. Then there
  is a plan for a box of shafts with flat fans. Each setting of its switches stands for an
  arrangement of the mechanism and shows its picture. Between any two poses of the box a continuous
  motion with exactly `k` changes exists if and only if the mechanism has a continuous motion with
  exactly `k` changes between the two arrangements that the poses stand for. Every arrangement of
  the mechanism is met up to motions that change nothing. In both all parts may move at once.
* `slide_or_turn`. The same mechanism, a box that only slides and a box that only turns, in one
  statement.

How changes are counted. For the mechanism and for the sliding blocks the number of changes is the
largest number that can be seen by finitely many looks (`Changes` in `MotionMap.lean`). For the
shafts an observer keeps a record of the switches, which has to be right at every time (`Watch` in
`CrossedShafts.lean`). Near the border of two places he may write either value. The number of
changes is the number of times the picture of his record changes. A motion of the shafts can have
several records. The theorem holds for every record.

What is not in Lean. Solids with polynomial shapes have a finite map. This is published, see
`MotionMap.lean`. A flat fan in the shape of a sector of a disc has the properties that `Shapes`
asks for. This is plane trigonometry and is shown in research/universal/crossed_shafts.md, Lemmas 1
and 2. The explanation in words is in research/universal/mixed_motion.md.
-/

namespace MotionTwins

open MotionMap
open GridMotion (Continuum)
open PlatesOnRods (Listed Place)
open CrossedShafts (Angles Clean Shapes Shows Single Motion box widths sharp)

variable {T X C P Q I : Type} [Continuum T]

/-- A finer reading that changes only when the coarser one does has the same number of changes. -/
theorem play_coarse {L : (I → Bool) → Prop} {read : (I → Bool) → Q} {coarse : Q → P}
    (fine : ∀ s t, L s → L t → UniversalPuzzle.OneMove s t → read t ≠ read s →
      coarse (read t) ≠ coarse (read s)) {s t : I → Bool} {k m : Nat} :
    UniversalPuzzle.Play L (fun x => coarse (read x)) s k m t ↔
      UniversalPuzzle.Play L read s k m t := by
  constructor <;> intro h <;> induction h with
  | stay ok => exact .stay ok
  | still h s ok e ih => first
    | exact .still ih s ok (Classical.byContradiction fun ne => fine _ _ h.finish ok s ne e)
    | exact .still ih s ok (congrArg coarse e)
  | turn h s ok e ih => first
    | exact .turn ih s ok fun i => e (congrArg coarse i)
    | exact .turn ih s ok (fine _ _ h.finish ok s e)

/-- **Shafts that only turn can do whatever a rigid mechanism can do.** Take any mechanism with a
finite map. Then there are switches, a list of rules with one to three wishes, and an arrangement of
the mechanism for every setting, such that the following holds for every box of turning shafts with
the plan of these rules. Every arrangement of the mechanism is met, up to motions that change
nothing. And between any two poses of the box there is a continuous motion with exactly `k` changes
of the picture exactly when the mechanism has a continuous motion with exactly `k` changes between
the two arrangements that the poses stand for. -/
theorem turning_twin {M : Mechanism X P} [Listed C] (F : FiniteMap T M C) (start : X)
    (A : Angles) :
    ∃ (K : Type) (_ : UniversalPuzzle.Listed K) (G : List (UniversalPuzzle.Rule K))
      (clean : Clean G) (view : (K → Bool) → X),
      ∀ S : Shapes (box A G clean) (widths A G clean) T,
        (∀ x, ∃ a s, S.Fits a ∧ Shows _ (widths A G clean) a s ∧ M.Moves T (view s) 0 x) ∧
        ∀ k a s b t, S.Fits a → Shows _ (widths A G clean) a s → S.Fits b →
          Shows _ (widths A G clean) b t →
          (Motion A.turn (fun _ => S.Fits) (Shows _ (widths A G clean)) Single
              (fun s => M.shows (view s)) a s k b t ↔ M.Moves T (view s) k (view t)) := by
  let rooms := listRooms F
  letI : UniversalPuzzle.Listed (M.Room T) := ⟨rooms.all, rooms.complete⟩
  obtain ⟨K, listed, G, read, d, short, plays⟩ :=
    (UniversalPuzzle.machine_iff_undoable (M.Room T) (M.room T start) (other (M.puzzle T))).1
      (puzzle_undoable (M := M) (T := T))
  have clean : Clean G := fun c hc => ⟨fun e => by
    obtain ⟨s, ok, _⟩ := plays.shows (M.room T start)
    obtain ⟨l, hl, _⟩ := ok c hc
    rw [e] at hl
    exact List.not_mem_nil _ hl, short c hc⟩
  obtain ⟨rep, back⟩ := Classical.axiomOfChoice fun p : M.Room T => Quotient.exists_rep p
  have back : ∀ p, M.room T (rep p) = p := back
  have fine : ∀ s t, UniversalPuzzle.Meets G s → UniversalPuzzle.Meets G t →
      UniversalPuzzle.OneMove s t → read t ≠ read s →
        M.shows (rep (read t)) ≠ M.shows (rep (read s)) := by
    intro s t ls lt one ne
    have r := other_route.1 ((plays.same 1 s t ls lt).1 ⟨1, .turn (.stay ls) one lt ne⟩)
    have : M.Moves T (rep (read s)) 1 (rep (read t)) :=
      (moves_iff_route F).2 (by rwa [back, back])
    exact (shows_differ this).symm
  refine ⟨K, listed, G, clean, fun s => rep (read s), fun S => ⟨fun x => ?_,
    fun k a s b t fa sa fb sb => ?_⟩⟩
  · obtain ⟨s, ok, e⟩ := plays.shows (M.room T x)
    obtain ⟨a, fa, sa⟩ := CrossedShafts.shafts_show S ok
    exact ⟨a, s, fa, sa, room_eq.1 (by rw [back, e])⟩
  · have legal : ∀ {c : K ⊕ Fin (sharp G).length → T} {z : K → Bool}, S.Fits c →
        Shows _ (widths A G clean) c z → UniversalPuzzle.Meets G z := fun {c z} fc sc => by
      refine CrossedShafts.box_legal.1
        (CrossedShafts.shown_legal (B := box A G clean) (fun i r h => ?_) sc)
      exact (S.fits_iff c).1 fc i r (S.contacts.inner h.1 h.2)
    rw [CrossedShafts.shafts_play S fa sa fb sb, moves_iff_route F, back, back, ← other_route,
      ← plays.same k s t (legal fa sa) (legal fb sb)]
    exact exists_congr fun m => play_coarse (coarse := fun p => M.shows (rep p)) fine

/-- **One theorem for both.** Every mechanism with a finite map is the same puzzle as a closed box of
loose blocks that only slide and as a box of shafts that only turn. Continuous motions with exactly
`k` changes of the picture match in all three, for every `k`. -/
theorem slide_or_turn {M : Mechanism X P} [Listed C] (F : FiniteMap T M C) (start : X)
    (A : Angles) :
    (∃ (K : Type) (B : PlatesOnRods.Box K) (_ : Listed B.Part) (lo hi : Place)
      (view : (K → Bool) → X), B.Made lo hi ∧
      (∀ x, ∃ g : Placement T B, M.Moves T (view g.look) 0 x) ∧
      ∀ k (g h : Placement T B), (slider T B fun s => M.shows (view s)).Moves T g k h ↔
        M.Moves T (view g.look) k (view h.look)) ∧
    ∃ (K : Type) (_ : UniversalPuzzle.Listed K) (G : List (UniversalPuzzle.Rule K))
      (clean : Clean G) (view : (K → Bool) → X),
      ∀ S : Shapes (box A G clean) (widths A G clean) T,
        (∀ x, ∃ a s, S.Fits a ∧ Shows _ (widths A G clean) a s ∧ M.Moves T (view s) 0 x) ∧
        ∀ k a s b t, S.Fits a → Shows _ (widths A G clean) a s → S.Fits b →
          Shows _ (widths A G clean) b t →
          (Motion A.turn (fun _ => S.Fits) (Shows _ (widths A G clean)) Single
              (fun s => M.shows (view s)) a s k b t ↔ M.Moves T (view s) k (view t)) :=
  ⟨sliding_twin F start, turning_twin F start A⟩

end MotionTwins

#print axioms MotionTwins.turning_twin
#print axioms MotionTwins.slide_or_turn
