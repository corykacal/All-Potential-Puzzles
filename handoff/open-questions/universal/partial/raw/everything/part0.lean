-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Two ways to write walks of states

`LoopsKept.lean` and `NoIdleLoops.lean` have the same walks and the same small changes, written in
two ways. -/

section Bridge

variable {S : (I → Bool) → Prop} {s t a b : I → Bool} {l m : List (I → Bool)}

theorem flips (s : I → Bool) (i : I) : LoopsKept.Flip i s (NoIdleLoops.flip s i) :=
  ⟨by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_same]; cases s i <;> simp,
    fun j h => by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_other _ _ h]⟩

/-- Two ways around four legal states may be exchanged, whatever pieces move. -/
theorem around (l : List (I → Bool)) (ha : S a) (hb : S b) (ht : S t)
    (sa : LoopsKept.OneMove s a) (at' : LoopsKept.OneMove a t) (sb : LoopsKept.OneMove s b)
    (bt : LoopsKept.OneMove b t) : LoopsKept.Deform S s (a :: t :: l) (b :: t :: l) := by
  rcases NoIdleLoops.square_kinds sa at' sb bt with e | e | ⟨i, j, ij, ea, eb, et, et'⟩
  · rw [e]; exact .refl _ _
  · subst e; exact (LoopsKept.Deform.back l ha sa).trans (LoopsKept.Deform.back l hb sb).symm
  · refine .square l ij ha ht hb (ea ▸ flips s i) ?_ (eb ▸ flips s j) ?_
    · rw [et, ← ea]; exact flips a j
    · rw [et', ← eb]; exact flips b i

theorem walk_iff : LoopsKept.Walk S s l t ↔ NoIdleLoops.Walk S s l t := by
  constructor
  · intro h
    induction h with
    | stop h => exact .stay h
    | move h m _ ih => exact .step h m ih
  · intro h
    induction h with
    | stay h => exact .stop h
    | step h m _ ih => exact .move h m ih

theorem deform_iff : LoopsKept.Deform S s l m ↔ NoIdleLoops.Deform S s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons h m _ ih => exact .later h m ih
    | back _ h m => exact .back _ h m
    | square _ _ h1 h2 h3 f1 f2 f3 f4 =>
      exact .square _ h1 h3 h2 ⟨_, f1⟩ ⟨_, f2⟩ ⟨_, f3⟩ ⟨_, f4⟩
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later h m _ ih => exact .cons h m ih
    | back _ h m => exact .back _ h m
    | square l h1 h2 h3 m1 m2 m3 m4 => exact around l h1 h2 h3 m1 m2 m3 m4

end Bridge
