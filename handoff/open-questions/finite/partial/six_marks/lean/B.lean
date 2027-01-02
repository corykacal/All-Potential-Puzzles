-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
/-! ### Settings described by a nearby mark -/
namespace Six

def rot (g : Six) : Six := ⟨g.b, g.c, g.d, g.e, g.f, g.a⟩
def rev (g : Six) : Six := ⟨g.f, g.e, g.d, g.c, g.b, g.a⟩

theorem emod_lo {y n : Int} (h0 : 0 ≤ y) (h1 : y < n) : y % n = y := Int.emod_eq_of_lt h0 h1

theorem emod_hi {y n : Int} (h0 : y < 0) (h1 : -n < y) : y % n = y + n := by
  rw [← Int.add_emod_self]; exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Marks at offsets less than one lap, in both directions. -/
theorem mark_iff (g : Six) (hg : g.Pos) (y : Int) (h1 : -g.size < y) (h2 : y < g.size) :
    g.mark y = true ↔
      (0 ≤ y ∧ (y = 0 ∨ y = g.a ∨ y = g.a + g.b ∨ y = g.a + g.b + g.c ∨
        y = g.a + g.b + g.c + g.d ∨ y = g.a + g.b + g.c + g.d + g.e)) ∨
      (y < 0 ∧ (y = -g.f ∨ y = -g.f - g.e ∨ y = -g.f - g.e - g.d ∨
        y = -g.f - g.e - g.d - g.c ∨ y = -g.f - g.e - g.d - g.c - g.b)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hg
  unfold mark
  rw [decide_eq_true_iff]
  by_cases h : 0 ≤ y
  · rw [emod_lo h h2]; unfold size at *; omega
  · rw [emod_hi (by omega) h1]; unfold size at *; omega

theorem mark_near (g : Six) (hg : g.Pos) (y : Int) (h1 : -g.f < y) (h2 : y < g.a + g.b) :
    g.mark y = true ↔ y = 0 ∨ y = g.a := by
  have p := hg
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p
  rw [g.mark_iff hg y (by unfold size; omega) (by unfold size; omega)]; omega

theorem mark_left (g : Six) (hg : g.Pos) (y : Int) (h1 : -g.f - g.e < y) (h2 : y < g.a + g.b) :
    g.mark y = true ↔ y = 0 ∨ y = g.a ∨ y = -g.f := by
  have p := hg
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p
  rw [g.mark_iff hg y (by unfold size; omega) (by unfold size; omega)]; omega

theorem mark_wide (g : Six) (hg : g.Pos) (y : Int) (h1 : -g.f - g.e < y)
    (h2 : y < g.a + g.b + g.c) :
    g.mark y = true ↔ y = 0 ∨ y = g.a ∨ y = g.a + g.b ∨ y = -g.f := by
  have p := hg
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p
  rw [g.mark_iff hg y (by unfold size; omega) (by unfold size; omega)]; omega

theorem mark_add_size (g : Six) (y : Int) : g.mark (y + g.size) = g.mark y := by
  unfold mark; rw [Int.add_emod_self]

theorem mark_mod (g : Six) (y z : Int) (h : y % g.size = z % g.size) : g.mark y = g.mark z := by
  unfold mark; rw [h]

theorem rot_size (g : Six) : g.rot.size = g.size := by simp only [rot, size]; omega
theorem rev_size (g : Six) : g.rev.size = g.size := by simp only [rev, size]; omega
theorem rot_pos {g : Six} (h : g.Pos) : g.rot.Pos := by simp only [rot, Pos] at *; omega
theorem rev_pos {g : Six} (h : g.Pos) : g.rev.Pos := by simp only [rev, Pos] at *; omega

theorem size_pos {g : Six} (h : g.Pos) : 0 < g.size := by simp only [size, Pos] at *; omega

theorem rot_mark (g : Six) (hg : g.Pos) (y : Int) : g.rot.mark y = g.mark (y + g.a) := by
  have hn := size_pos hg
  have e1 : g.rot.mark y = g.rot.mark (y % g.size) :=
    mark_mod _ _ _ (by rw [rot_size, Int.emod_emod])
  have e2 : g.mark (y + g.a) = g.mark (y % g.size + g.a) :=
    mark_mod _ _ _ (by rw [Int.emod_add_emod])
  rw [e1, e2]
  have h0 := Int.emod_nonneg y (show g.size ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos y hn
  generalize y % g.size = z at h0 h1
  have hg' := rot_pos hg
  have b := g.rot.mark_iff hg' z (by rw [rot_size]; omega) (by rw [rot_size]; omega)
  rw [Bool.eq_iff_iff, b]
  by_cases c : z + g.a < g.size
  · rw [g.mark_iff hg (z + g.a) (by simp only [Pos] at hg; omega) c]
    simp only [rot, size, Pos] at *; omega
  · rw [show z + g.a = (z + g.a - g.size) + g.size by omega, mark_add_size,
      g.mark_iff hg (z + g.a - g.size) (by simp only [Pos] at hg; omega)
        (by simp only [size, Pos] at *; omega)]
    simp only [rot, size, Pos] at *; omega

theorem rev_mark (g : Six) (hg : g.Pos) (y : Int) : g.rev.mark y = g.mark (-y) := by
  have hn := size_pos hg
  have h0 := Int.emod_nonneg y (show g.size ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos y hn
  have e1 : g.rev.mark y = g.rev.mark (y % g.size) :=
    mark_mod _ _ _ (by rw [rev_size, Int.emod_emod])
  have e2 : g.mark (-y) = g.mark (-(y % g.size)) := by
    apply mark_mod
    have := Int.emod_add_ediv y g.size
    have q : -y = -(y % g.size) + g.size * (-(y / g.size)) := by
      rw [Int.mul_neg]; omega
    rw [q, Int.add_mul_emod_self_left]
  rw [e1, e2]
  generalize y % g.size = z at h0 h1
  have b := g.rev.mark_iff (rev_pos hg) z (by rw [rev_size]; omega) (by rw [rev_size]; omega)
  rw [Bool.eq_iff_iff, b, g.mark_iff hg (-z) (by omega) (by omega)]
  simp only [rev, size, Pos] at *; omega

/-- `v` lists the gaps of `g` starting from the mark at site `o`, in direction `fwd`. -/
inductive View (g : Six) : Six → Bool → Int → Prop
  | base : View g g true 0
  | rot {v fwd o} : View g v fwd o → View g v.rot fwd (if fwd then o + v.a else o - v.a)
  | rev {v fwd o} : View g v fwd o → View g v.rev (!fwd) o

namespace View

theorem pos {g v fwd o} (hg : g.Pos) (h : View g v fwd o) : v.Pos := by
  induction h with
  | base => exact hg
  | rot _ ih => exact rot_pos ih
  | rev _ ih => exact rev_pos ih

theorem size {g v fwd o} (h : View g v fwd o) : v.size = g.size := by
  induction h with
  | base => rfl
  | rot _ ih => rw [rot_size, ih]
  | rev _ ih => rw [rev_size, ih]

theorem mark {g v fwd o} (hg : g.Pos) (h : View g v fwd o) :
    ∀ y, v.mark y = g.mark (if fwd then o + y else o - y) := by
  induction h with
  | base => intro y; simp
  | @rot v fwd o hv ih =>
    intro y
    rw [rot_mark _ (hv.pos hg), ih]
    cases fwd <;> simp <;> congr 1 <;> omega
  | @rev v fwd o hv ih =>
    intro y
    rw [rev_mark _ (hv.pos hg), ih]
    cases fwd <;> simp <;> congr 1 <;> omega

end View

/-- The readings when the mark that starts `v` stands at displacement `q`. -/
def sh (v : Six) (q : Int) (j : Int) : Bool := v.mark (j - q)

def start (g : Six) (fwd : Bool) (o q : Int) : Int := (if fwd then o - q else o + q) % g.size

theorem View.shows {g v fwd o} (hg : g.Pos) (h : View g v fwd o) (q : Int) :
    Shows g (v.sh q) (start g fwd o q, fwd) := by
  have hn := size_pos hg
  refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn, fun j => ?_⟩
  show v.mark (j - q) = _
  rw [h.mark hg]
  unfold read start
  cases fwd <;> simp only [if_true, if_false, Bool.false_eq_true] <;> apply mark_mod
  · rw [show ((o + q) % g.size - j) = (o + q) % g.size + -j from Int.sub_eq_add_neg,
      Int.emod_add_emod]
    congr 1; omega
  · rw [Int.emod_add_emod]; congr 1; omega

end Six
