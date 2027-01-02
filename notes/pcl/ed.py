# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import io, sys
p = sys.argv[1]
s = io.open(p, encoding="utf-8").read()
s = s.replace("/-- A slider is one piece, whatever pockets it has. -/\ntheorem slider_piece (i : Fin n) : OnePiece (T.slider i) := by\n  have hm := T.pos i\n", "/-- A slider is one piece, whatever pockets it has. -/\ntheorem slider_piece (i : Fin n) : OnePiece (T.slider i) := by\n")
i = s.index("/-- The lower half of the walls is one piece. -/")
s = s[:i] + '''variable {N : Nat}

/-- The lower half of the walls is one piece. It is open to nothing below. -/
theorem base_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) :
    OnePiece (Layer N T.room (-N) 0) := by
  have ht := T.top0
  have bottom : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room (-N) 0 x y (-N) :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, -N⟩ (bottom 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := -N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => bottom _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => bottom _ _ (by omega) (by omega))
  have := room_floor h
  rw [show m = z by omega] at h
  exact no h

/-- The upper half of the walls is one piece. -/
theorem cover_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Layer N T.room 1 N) := by
  have ht := T.top0
  have lid : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room 1 N x y N :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => lid _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => lid _ _ (by omega) (by omega))
  have := room_up h (by omega)
  exact no (.inr (.inr ⟨z0, by omega, this.2.2⟩))

/-- All walls together are one piece. -/
theorem walls_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Walls N T.room) := by
  have ht := T.top0
  have out : ∀ y z : Int, y.natAbs ≤ N → z.natAbs ≤ N → Walls N T.room N y z := fun y z hy hz =>
    ⟨⟨by omega, hy, hz⟩, fun h => by have := room_bound h; omega⟩
  have bottom : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 (-N) := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  have lid : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 N := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 (by omega)) fun x y z cell => ?_
  have hz := cell.1.2.2
  by_cases c : 1 ≤ z
  · exact path_mono (fun _ _ _ h => h.1) ((cover_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, N⟩
      ⟨cell, c, by omega⟩ ⟨lid 0 (by omega), by omega, by omega⟩)
  · refine (path_mono (fun _ _ _ h => h.1) ((base_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, -N⟩
      ⟨cell, by omega, by omega⟩ ⟨bottom 0 (by omega), by omega, by omega⟩)).trans ?_
    exact ((Path.alongX (b := N) fun m hm => bottom m (by omega)).trans
      (.alongZ (b := N) fun m hm => out 0 m (by omega) (by omega))).trans
      (.alongX (b := 0) fun m hm => lid m (by omega))

end Pieces
'''
io.open(p, "w", encoding="utf-8", newline="\n").write(s)
