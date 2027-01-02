-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PbC

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ### Real motion of printed pieces is whole motion of planned pieces

`movers` lists the loose pieces. The condition is always the same. One gap for every loose piece and
one more must add up to less than one large cube. -/

section Meaning

open GridMotion (Line Legal Ride Motion Continuous mark snap loose marks Coarse)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)

variable {P T : Type} {m r : Int} {skin : P → Int} {piece print : P → Cells} {M : P → Prop}

theorem axes_all : ∀ v, v ∈ [Axis.x, .y, .z] := by
  intro v
  cases v <;> simp

/-- Prints never come closer than the play that the gap allows. -/
theorem Printed.loose [Continuum T] (pr : Printed m r piece print) {a : P → Axis → T}
    (ok : Legal (solids (solid print)) a) :
    Legal (GridMotion.loose m r (solids (solid piece))) a := by
  obtain ⟨skin, _, filled, thick, gap⟩ := pr
  exact (filled_snug filled thick ok).loose gap

/-- Prints have room wherever the planned pieces have room. -/
theorem Printed.room [Continuum T] (pr : Printed m r piece print) (pos : 0 < m)
    {a : P → Axis → T} (ok : Legal (GridMotion.loose m 0 (solids (solid piece))) a) :
    Legal (solids (solid print)) a := by
  obtain ⟨_, inside, _⟩ := pr
  have cube := cube_spec pos
  have up : ∀ q : Int, m * (q + 1) = m * q + m := fun q => by rw [Int.mul_add, Int.mul_one]
  refine GridMotion.legal_solids.2 fun p q c d ne hc hd => ?_
  obtain ⟨v, h | h⟩ := GridMotion.legal_loose.1 ok p q (fun v => c v / m) (fun v => d v / m) ne
    (inside _ _ _ _ hc) (inside _ _ _ _ hd)
  · have := cube (c v)
    have := cube (d v)
    have := up (c v / m)
    exact ⟨v, .inl (le_trans (shift_le _ (by omega)) (le_trans h (shift_le _ (by omega))))⟩
  · have := cube (c v)
    have := cube (d v)
    have := up (d v / m)
    exact ⟨v, .inr (le_trans (shift_le _ (by omega)) (le_trans h (shift_le _ (by omega))))⟩

/-- **Printed pieces join two whole arrangements exactly when whole steps do.** -/
theorem print_glide [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces) {movers : List P}
    (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < m)
    (pr : Printed m r piece print) {g h : P → Axis → Int} :
    Glide (solids (solid print)) M (cells m g : P → Axis → T) (cells m h) ↔
      ∃ k, Walk (solids (solid piece)) (Step M) g k h := by
  obtain ⟨skin, inside, filled, thick, gap⟩ := pr
  exact GridMotion.printed_iff_whole (trim := skin) allp axes_all cover nonneg small
    (fun p c h => inside p _ _ _ h) (fun p d h c hc => filled p _ _ _ h _ _ _ (hc .x) (hc .y) (hc .z))
    thick gap

/-- **Any real motion of printed pieces gives whole steps between the rounded ends.** The ends may
be anywhere. Only the held pieces sit in whole places. -/
theorem print_rounds [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces) {movers : List P}
    (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < m)
    (pr : Printed m r piece print) {a b : P → Axis → T} {g : P → Axis → Int}
    (seat : ∀ p, ¬ M p → a p = cells m g p) (glide : Glide (solids (solid print)) M a b)
    {σ τ : Axis → Int} (c : GridMotion.Clear m r σ a) (d : GridMotion.Clear m r τ b) :
    ∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k (snap m τ b) := by
  obtain ⟨path, cont, ok, still, ends⟩ := glide
  obtain ⟨n, motion⟩ := GridMotion.glide_motion allp axes_all
    (⟨path, cont, fun t => pr.loose (ok t), still, ends⟩ : Glide (loose m r _) M a b)
  exact (real_steps axes_all cover nonneg small seat motion c).2 τ d

/-- Whole steps are a real motion of the prints that waits at both ends. -/
theorem walk_print [Continuum T] (pos : 0 < m) (pr : Printed m r piece print)
    {g h : P → Axis → Int} {k : Nat} (walk : Walk (solids (solid piece)) (Step M) g k h) :
    ∃ n, Ride (solids (solid print)) M (cells m g : P → Axis → T) n (cells m h) := by
  obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
  obtain rfl : m = j + 1 := by omega
  obtain ⟨path, cont, ok, still, start, stop⟩ := GridMotion.walk_ride (T := Coarse j T) walk
  refine ⟨(j + 1) * k, path, cont, fun t => pr.room pos fun D hD => ?_, still, start, fun t ht => ?_⟩
  · obtain ⟨E, hE, rfl⟩ := hD
    obtain ⟨⟨i, i', v, l⟩, hb, h⟩ := ok t E hE
    have same : ((j : Int) + 1) * l - 0 ≤ (j + 1) * l := by omega
    exact ⟨⟨i, i', v, (j + 1) * l - 0⟩, ⟨l, rfl, hb⟩, le_trans (shift_le _ same) h⟩
  · have late : le (mark (((j : Int) + 1) * (k : Int))) t := by
      rwa [show ((j : Int) + 1) * (k : Int) = (((j + 1) * k : Nat) : Int) by
        rw [Int.ofNat_mul]; rfl]
    exact stop t late

/-- **The exact meaning of a real motion of trimmed pieces.** Take two real arrangements. They need
not lie near whole places. A real motion joins them exactly when whole steps of the planned pieces
join their rounded arrangements. -/
theorem trims_iff_whole [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {a b : P → Axis → T} {g h : P → Axis → Int} (seat : ∀ p, ¬ M p → a p = cells m g p)
    (seat' : ∀ p, ¬ M p → b p = cells m h p)
    (ok : Legal (solids (solid (trims m skin piece))) a)
    (ok' : Legal (solids (solid (trims m skin piece))) b)
    {σ τ : Axis → Int} (c : GridMotion.Clear m r σ a) (d : GridMotion.Clear m r τ b) :
    Glide (solids (solid (trims m skin piece))) M a b ↔
      ∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k (snap m τ b) := by
  constructor
  · exact fun glide => print_rounds allp cover nonneg small (trims_printed s) seat glide c d
  · rintro ⟨k, walk⟩
    obtain ⟨n, ride⟩ := walk_print (T := T) (by omega) (trims_printed s) walk
    exact (((straighten nonneg room s seat ok c).symm.trans ride).trans
      (straighten nonneg room s seat' ok' d)).glide

/-- From every place that a real motion reaches, the trimmed pieces can go on to whole places. The
whole steps lead there from the rounded start. -/
theorem trims_reach [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {a b : P → Axis → T} {g : P → Axis → Int} (seat : ∀ p, ¬ M p → a p = cells m g p)
    (glide : Glide (solids (solid (trims m skin piece))) M a b)
    {σ : Axis → Int} (c : GridMotion.Clear m r σ a) :
    ∃ h : P → Axis → Int, (∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k h) ∧
      Glide (solids (solid (trims m skin piece))) M b (cells m h) := by
  have seat' : ∀ p, ¬ M p → b p = cells m g p := by
    obtain ⟨path, _, _, still, _, e, _, he⟩ := glide
    exact fun p np => by rw [← he, still p np, seat p np]
  have ok' : Legal (solids (solid (trims m skin piece))) b := by
    obtain ⟨path, _, ok, _, _, e, _, he⟩ := glide
    exact he ▸ ok e
  obtain ⟨τ, d⟩ := GridMotion.clear_exists cover nonneg small seat'
  exact ⟨snap m τ b, print_rounds allp cover nonneg small (trims_printed s) seat glide c d,
    (straighten nonneg room s seat' ok' d).symm.glide⟩

/-! ### Near whole places -/

/-- A real arrangement near whole places. Held pieces sit exactly in their places. Every coordinate
of a loose piece is off by at most `e` small cubes. -/
def Close [Line T] (m e : Int) (M : P → Prop) (g : P → Axis → Int) (u : P → Axis → T) : Prop :=
  (∀ p, ¬ M p → u p = cells m g p) ∧
    ∀ p v, le (mark (m * g p v - e)) (u p v) ∧ le (u p v) (mark (m * g p v + e))

theorem close_whole [Continuum T] {e : Int} (low : 0 ≤ e) (g : P → Axis → Int) :
    Close m e M g (cells m g : P → Axis → T) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨GridMotion.mark_le (by omega), GridMotion.mark_le (by omega)⟩⟩

/-- An arrangement near whole places rounds to these places, when its distance and the gap leave
room in a large cube. -/
theorem Close.round [Line T] {e : Int} (low : 0 ≤ e) (nonneg : 0 ≤ r) (room : 2 * e + r < m)
    {g : P → Axis → Int} {u : P → Axis → T} (c : Close m e M g u) :
    GridMotion.Clear m r (fun _ => e) u ∧ snap m (fun _ => e) u = g := by
  have near : ∀ p v, m * g p v - e ≤ whole (u p v) ∧ whole (u p v) ≤ m * g p v + e := by
    intro p v
    have h := whole_mono (c.2 p v).1
    have h' := whole_mono (c.2 p v).2
    rw [GridMotion.whole_mark] at h h'
    exact ⟨h, h'⟩
  refine ⟨fun v => ⟨low, by show e + r < m; omega, fun p q h => ?_⟩, ?_⟩
  · have := near p v
    change m * q ≤ whole (u p v) + e + r at h
    show m * q ≤ whole (u p v) + e
    have up : m * (g p v + 1) = m * g p v + m := by rw [Int.mul_add, Int.mul_one]
    have : q < g p v + 1 := Int.lt_of_mul_lt_mul_left (by omega) (by omega : 0 ≤ m)
    have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ g p v) (by omega : 0 ≤ m)
    omega
  · funext p v
    have := near p v
    show (whole (u p v) + e) / m = g p v
    exact cube_eq (by omega)

/-- **The meaning stays the same near whole places.** Trimmed pieces that start within `e` small
cubes of one whole arrangement and end within `e` of another one can do so exactly when whole steps
join the two. -/
theorem near_iff_whole [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {e : Int} (low : 0 ≤ e) (off : 2 * e + r < m) {g h : P → Axis → Int} {u w : P → Axis → T}
    (cu : Close m e M g u) (cw : Close m e M h w)
    (ok : Legal (solids (solid (trims m skin piece))) u)
    (ok' : Legal (solids (solid (trims m skin piece))) w) :
    Glide (solids (solid (trims m skin piece))) M u w ↔
      ∃ k, Walk (solids (solid piece)) (Step M) g k h := by
  obtain ⟨c, e₁⟩ := cu.round low nonneg off
  obtain ⟨d, e₂⟩ := cw.round low nonneg off
  have := trims_iff_whole allp cover nonneg small room s cu.1 cw.1 ok ok' c d
  rwa [e₁, e₂] at this

#print axioms near_iff_whole
#print axioms trims_reach
#print axioms print_glide

end Meaning

end PrintedBox
