-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Sliders keep every loop -/

section Keep

/-- A stand-in has a loop exactly when the machine for which it stands has one. -/
theorem loop_iff {Y : Type} {A : Table X} {B : Table Y} {r : X → Y} (h : Same A B r) :
    HasLoop A ↔ HasLoop B := by
  constructor
  · rintro ⟨x, a, w, n⟩
    exact ⟨r x, seen r x a, h.play w, fun d => n ((h.loops w (.stop w.first)).2 d)⟩
  · rintro ⟨y, w, k, n⟩
    obtain ⟨x, hx, rfl⟩ := h.fill y k.first
    obtain ⟨a, ha, e⟩ := h.lift hx hx k
    exact ⟨x, a, ha, fun d => n (e ▸ (h.loops ha (.stop hx)).1 d)⟩

/-- Replacing blocks by sliders neither adds the first loop nor removes the last one. -/
theorem slide_loop (M : Machine I) (B : K → Block I) (all : List K) (every : ∀ k, k ∈ all)
    (shut : Shut M B) : HasLoop (table (slide M B)) ↔ HasLoop (table M) :=
  loop_iff (block_lemma M B all every shut)

end Keep
