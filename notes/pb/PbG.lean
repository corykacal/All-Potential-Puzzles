-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PrintedBox

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ## The printed box -/

section Final

open GridMotion (Ride snap loose)

variable {n N : Nat} {room : Cells} {shape : Part n → Cells} {m r : Int} {skin : Piece n → Int}

/-- All pieces of the box. -/
def pieces (n : Nat) : List (Piece n) :=
  .base :: .ring :: .lid :: .part .comb :: .part .key :: (fins n).map fun i => .part (.plate i)

theorem pieces_all (p : Piece n) : p ∈ pieces n := by
  rcases p with _ | _ | _ | p
  · simp [pieces]
  · simp [pieces]
  · simp [pieces]
  · rcases p with i | _ | _
    · simp only [pieces, List.mem_cons, List.mem_map]
      exact .inr (.inr (.inr (.inr (.inr ⟨i, fins_complete n i, rfl⟩))))
    · simp [pieces]
    · simp [pieces]

/-- The loose pieces of the box. These are the plates, the comb and the key. -/
def movers (n : Nat) : List (Piece n) :=
  .part .comb :: .part .key :: (fins n).map fun i => .part (.plate i)

theorem movers_all (p : Piece n) (l : Loose p) : p ∈ movers n := by
  rcases p with _ | _ | _ | p
  · exact l.elim
  · exact l.elim
  · exact l.elim
  · rcases p with i | _ | _
    · simp only [movers, List.mem_cons, List.mem_map]
      exact .inr (.inr ⟨i, fins_complete n i, rfl⟩)
    · simp [movers]
    · simp [movers]

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

theorem movers_small (small : ((n : Int) + 3) * r < m) :
    (((movers n).length : Int) + 1) * r < m := by
  have e : (((movers n).length : Nat) : Int) + 1 = n + 3 := by
    simp only [movers, List.length_cons, List.length_map, fins_length]
    omega
  rwa [e]

/-- One gap between every two pieces is enough for the skins. -/
theorem skins_of (low : ∀ p, 0 ≤ skin p) (gap : ∀ p q, p ≠ q → skin p + skin q ≤ r)
    (small : ((n : Int) + 3) * r < m) : 0 ≤ r ∧ 2 * r < m ∧ Skins m r skin := by
  have nonneg : 0 ≤ r := by
    have := low .base
    have := low .ring
    have := gap .base .ring nofun
    omega
  have room : 2 * r < m := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ n) nonneg
    have e : ((n : Int) + 3) * r = n * r + 3 * r := Int.add_mul ..
    omega
  refine ⟨nonneg, room, fun p => ⟨low p, ?_⟩, gap⟩
  have : ∃ q, p ≠ q := by
    cases p with
    | base => exact ⟨.ring, nofun⟩
    | _ => exact ⟨.base, nofun⟩
  obtain ⟨q, ne⟩ := this
  have := gap p q ne
  have := low q
  omega

/-- The parts `print` are the puzzle `R` when they are moved smoothly, many at once and each at its
own speed. Every cube of the plan is cut into `m` small cubes per side and `r` is the gap. An
arrangement of the prints lies close to a planned one when every print is at most `e` small cubes
away from its planned place along every axis. -/
structure Plays (R : (Fin n → Bool) → Prop) (m r : Int) (room : Cells) (shape : Part n → Cells)
    (print : Piece n → Cells) (T : Type) [Continuum T] : Prop where
  /-- Every legal arrangement of the plan is an arrangement of the prints. -/
  fits : ∀ a, Legal room shape a →
    GridMotion.Legal (solids (solid print)) (cells m (grid (closed a)) : Piece n → Axis → T)
  /-- A motion of the prints joins two arrangements exactly when the puzzle has a solution. -/
  moves : ∀ a b x y, Legal room shape a → Legal room shape b → Reads a x → Reads b y →
    ∀ e, 0 ≤ e → 2 * e + r < m → ∀ u w : Piece n → Axis → T,
      Close m e Loose (grid (closed a)) u → Close m e Loose (grid (closed b)) w →
      GridMotion.Legal (solids (solid print)) u → GridMotion.Legal (solids (solid print)) w →
      (Glide (solids (solid print)) Loose u w ↔ ∃ k, Route R x k y)
  /-- Stop a motion anywhere. The prints can then be pushed to a planned arrangement, and it shows
  a setting that the puzzle reaches. -/
  stops : ∀ a x, Legal room shape a → Reads a x →
    ∀ e, 0 ≤ e → 2 * e + r < m → ∀ u w : Piece n → Axis → T,
      Close m e Loose (grid (closed a)) u → Glide (solids (solid print)) Loose u w →
      ∃ b y k, Legal room shape b ∧ Reads b y ∧ Route R x k y ∧
        Glide (solids (solid print)) Loose w (cells m (grid (closed b)))

theorem play_legal {a b : Part n → Place} {k : Nat} (p : Play room shape a k b) :
    Legal room shape b := by
  cases p <;> assumption

/-- Trimmed parts of a closed box are the same puzzle as the planned parts. -/
theorem plays_of {R : (Fin n → Bool) → Prop} (low : ∀ p, 0 ≤ skin p)
    (gap : ∀ p q, p ≠ q → skin p + skin q ≤ r) (small : ((n : Int) + 3) * r < m)
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (shows : ∀ a, Legal room shape a → ∃ x, R x ∧ Reads a x)
    (same : ∀ a b x y k, Legal room shape a → Legal room shape b → Reads a x → Reads b y →
      (Play room shape a k b ↔ Route R x k y))
    (T : Type) [Continuum T] :
    Plays R m r room shape (trims m skin (kit N room shape)) T := by
  obtain ⟨nonneg, wide, skins⟩ := skins_of low gap small
  have small := movers_small (n := n) small
  have pos : 0 < m := by omega
  constructor
  · intro a l
    have walk : Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) 0
        (grid (closed a)) := .stay (legal_grid.2 (clear_closed l))
    obtain ⟨_, path, _, legal, _, start, _⟩ := walk_print (T := T) pos (trims_printed skins) walk
    have := legal GridMotion.Line.zero
    rwa [start _ (GridMotion.le_self _)] at this
  · intro a b x y la lb ra rb e he off u w cu cw ok ok'
    rw [near_iff_whole pieces_all movers_all nonneg small wide skins he off cu cw ok ok',
      walk_iff_play inner la]
    exact ⟨fun ⟨k, p⟩ => ⟨k, (same a b x y k la lb ra rb).1 p⟩,
      fun ⟨k, p⟩ => ⟨k, (same a b x y k la lb ra rb).2 p⟩⟩
  · intro a x la ra e he off u w cu glide
    obtain ⟨clear, round⟩ := cu.round he nonneg off
    obtain ⟨h, ⟨k, walk⟩, push⟩ :=
      trims_reach pieces_all movers_all nonneg small wide skins cu.1 glide clear
    rw [round] at walk
    obtain ⟨b, rfl, j, play⟩ := walk_play inner la walk
    have lb := play_legal play
    obtain ⟨y, _, rb⟩ := shows b lb
    exact ⟨b, y, j, lb, rb, (same a b x y j la lb ra rb).1 play, push⟩

/-- The printed plates, the printed comb and the printed walls do not depend on the key. -/
theorem same_prints {plates : Fin n → Cells} {comb key key' : Cells} {p : Piece n}
    (other : p ≠ .part .key) : trims m skin (kit N room (parts plates comb key)) p =
      trims m skin (kit N room (parts plates comb key')) p := by
  rcases p with _ | _ | _ | _ | _ | _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (other rfl).elim

/-- **One printed box for all puzzles with `n` pieces.** The plan has walls in three layers, `n`
plates, a comb and a key. For every set `R` of legal settings there is a key, and nothing else
changes. Cut every cube of the plan into `m` small cubes per side and take a skin of `skin p` small
cubes off every part `p`. Let the skins of every two parts add up to at most `r`, and let `n + 3`
times `r` be less than `m`. Then every printed part is still one piece, the printed parts are the
puzzle `R` under smooth motion, and they can be put together one at a time. -/
theorem printed_box (n : Nat) :
    ∃ (N : Nat) (space : Cells) (plates : Fin n → Cells) (comb : Cells),
      Boxed N space ∧ (∀ i, OnePiece (plates i)) ∧ OnePiece comb ∧
      ∀ R : (Fin n → Bool) → Prop, ∃ key : Cells, OnePiece key ∧
        (∀ a, Legal space (parts plates comb key) a → ∃ x, R x ∧ Reads a x) ∧
        (∀ x, R x → ∃ a, Legal space (parts plates comb key) a ∧ Reads a x) ∧
        ∀ (m r : Int) (skin : Piece n → Int), (∀ p, 0 ≤ skin p) →
          (∀ p q, p ≠ q → skin p + skin q ≤ r) → ((n : Int) + 3) * r < m →
          (∀ p, OnePiece (trims m skin (kit N space (parts plates comb key)) p)) ∧
          (∀ (T : Type) [Continuum T], Plays R m r space (parts plates comb key)
            (trims m skin (kit N space (parts plates comb key))) T) ∧
          ∀ a, Legal space (parts plates comb key) a → ∀ gap : Nat, ∃ far,
            Spread (trims m skin (kit N space (parts plates comb key))) gap far ∧
            Steps (trims m skin (kit N space (parts plates comb key))) far (scale m (closed a)) := by
  obtain ⟨N, space, plates, comb, boxed, whole, one, keys⟩ := universal_box n
  refine ⟨N, space, plates, comb, boxed, whole, one, fun R => ?_⟩
  obtain ⟨key, block, shows, has, same, build⟩ := keys R
  refine ⟨key, block, shows, has, fun m r skin low gap small => ?_⟩
  obtain ⟨_, _, skins⟩ := skins_of low gap small
  have pos : 0 < m := by
    have := skins.1 .base
    omega
  refine ⟨fun p => trim_piece (skins.1 p).1 (skins.1 p).2 ?_,
    fun T _ => plays_of low gap small boxed.1 shows same T, fun a l wide => ?_⟩
  · obtain ⟨_, _, b₁, b₂, b₃⟩ := boxed
    rcases p with _ | _ | _ | i | _ | _
    · exact b₁
    · exact b₂
    · exact b₃
    · exact whole i
    · exact one
    · exact block
  · obtain ⟨far, spread, steps⟩ := build a l wide
    have inside : ∀ p x y z, trims m skin (kit N space (parts plates comb key)) p x y z →
        kit N space (parts plates comb key) p (x / m) (y / m) (z / m) :=
      fun p _ _ _ h => trim_inside (skins.1 p).1 h
    exact ⟨scale m far, spread_print pos inside spread, steps_print pos inside steps⟩

end Final

#print axioms printed_box

end PrintedBox
