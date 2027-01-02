-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import BallCard
namespace BallCard
open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece)
open FallingLatch (place_eq px py pz push_back)
--BEGIN
/-! ### What a turn does to the lane number -/

theorem spot_two {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 2⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      (x % 3 = 0 ∨ (x % 3 = 1 ∧ y % 2 = 0)) ∧ (2 * x = 3 * y → h ≤ 2) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_, k⟩
    rcases c with c | c | c
    · exact c.2
    · exact absurd (show (2 : Int) = 1 from c.1) (by decide)
    · exact absurd (show (2 : Int) = 0 from c.1) (by decide)
  · rintro ⟨b, c, k⟩
    exact ⟨b, .inl ⟨rfl, c⟩, k⟩

theorem spot_one {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 1⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      ((x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨ (2 * x = 3 * y ∧ h ≤ 1)) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_⟩
    rcases c with c | c | c
    · exact absurd (show (1 : Int) = 2 from c.1) (by decide)
    · rcases c.2 with c | c
      · exact .inl c
      · exact .inr ⟨c, k c⟩
    · exact absurd (show (1 : Int) = 0 from c.1) (by decide)
  · rintro ⟨b, c⟩
    refine ⟨b, .inr (.inl ⟨rfl, ?_⟩), fun e => ?_⟩
    · rcases c with c | c
      · exact .inl c
      · exact .inr c.1
    · have e : 2 * x = 3 * y := e
      rcases c with c | c
      · have := c.1; omega
      · exact c.2

theorem spot_zero {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 0⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      y % 2 = 0 ∧ (2 * x = 3 * y → h ≤ 0) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_, k⟩
    rcases c with c | c | c
    · exact absurd (show (0 : Int) = 2 from c.1) (by decide)
    · exact absurd (show (0 : Int) = 1 from c.1) (by decide)
    · exact c.2
  · rintro ⟨b, c, k⟩
    exact ⟨b, .inr (.inr ⟨rfl, c⟩), k⟩

/-- No place lies below the lower lanes. -/
theorem spot_low {N : Int} {T : Int → Int → Prop} {h x y : Int} : ¬ Spot N T h ⟨x, y, 0 - 1⟩ :=
  fun s => absurd (show (0 : Int) ≤ 0 - 1 from (spot_height s).1) (by decide)

/-- The height at which a fall ends. -/
theorem fall_end {N : Int} {T : Int → Int → Prop} {h x y t z : Int} (l : z ≤ t)
    (all : ∀ m, z ≤ m → m ≤ t → Spot N T h ⟨x, y, m⟩) (r : ¬ Spot N T h ⟨x, y, z - 1⟩) :
    (z = 2 ∧ t = 2) ∨ (z = 1 ∧ 2 * x = 3 * y ∧ h = 1) ∨
      (z = 0 ∧ (t = 0 ∨ (1 ≤ t ∧ x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨
        (2 * x = 3 * y ∧ h ≤ 0))) := by
  have h1 := spot_height (all z (Int.le_refl _) l)
  have h2 := spot_height (all t l (Int.le_refl _))
  have h1 : 0 ≤ z ∧ z ≤ 2 := h1
  have h2 : 0 ≤ t ∧ t ≤ 2 := h2
  by_cases z2 : z = 2
  · exact .inl ⟨z2, by omega⟩
  by_cases z1 : z = 1
  · subst z1
    obtain ⟨b, c⟩ := spot_one.1 (all 1 (Int.le_refl _) l)
    have n : ¬ Spot N T h ⟨x, y, 0⟩ := r
    refine .inr (.inl ⟨rfl, ?_⟩)
    rcases c with c | c
    · refine absurd (spot_zero.2 ⟨b, c.2.1, fun e => ?_⟩) n
      have := c.1; omega
    · refine ⟨c.1, Classical.byContradiction fun m => n (spot_zero.2 ⟨b, ?_, fun _ => ?_⟩)⟩
      · have := c.1; omega
      · have := c.2; omega
  have z0 : z = 0 := by omega
  subst z0
  refine .inr (.inr ⟨rfl, ?_⟩)
  by_cases t0 : t = 0
  · exact .inl t0
  obtain ⟨_, c⟩ := spot_one.1 (all 1 (by decide) (by omega))
  rcases c with c | c
  · exact .inr (.inl ⟨by omega, c⟩)
  · exact .inr (.inr ⟨c.1, (spot_zero.1 (all 0 (Int.le_refl _) l)).2.2 c.1⟩)

/-- **A turn from rest either makes one move of the table and falls through its hole, or it keeps the
lane number.** -/
theorem turn_reads {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (s : Spot N T h p)
    (r : ¬ Spot N T h ⟨p.x, p.y, p.z - 1⟩) {p' : Place} {h' z : Int} (st : Step p h p' h')
    (l : z ≤ p'.z)
    (all : ∀ m, z ≤ m → m ≤ p'.z → Spot N T h' ⟨p'.x, p'.y, m⟩)
    (r' : ¬ Spot N T h' ⟨p'.x, p'.y, z - 1⟩) :
    ((1 ≤ p.z ∧ z = 0 ∧ p'.x % 3 = 1) ∧ T (p.x / 3) (p'.y / 2)) ∨
      (¬ (1 ≤ p.z ∧ z = 0 ∧ p'.x % 3 = 1) ∧
        (if z ≤ 0 then p'.y / 2 else p'.x / 3) = if p.z ≤ 0 then p.y / 2 else p.x / 3) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  have l : z ≤ t' := l
  have all : ∀ m, z ≤ m → m ≤ t' → Spot N T h' ⟨x', y', m⟩ := all
  have r' : ¬ Spot N T h' ⟨x', y', z - 1⟩ := r'
  have r : ¬ Spot N T h ⟨x, y, t - 1⟩ := r
  have e := fall_end l all r'
  have e0 := fall_end (Int.le_refl t) (fun m a b => by
    have : m = t := by omega
    subst this; exact s) r
  have top := all t' l (Int.le_refl _)
  show ((1 ≤ t ∧ z = 0 ∧ x' % 3 = 1) ∧ T (x / 3) (y' / 2)) ∨
      (¬ (1 ≤ t ∧ z = 0 ∧ x' % 3 = 1) ∧
        (if z ≤ 0 then y' / 2 else x' / 3) = if t ≤ 0 then y / 2 else x / 3)
  obtain ⟨dx, dy, dz, one, b, lft⟩ := st
  have b : (x' = x ∧ y' = y ∧ t' = t) ∨ (x' = x + dx ∧ y' = y + dy ∧ t' = t + dz) := by
    rcases b with b | b
    · exact .inl ⟨px b, py b, pz b⟩
    · exact .inr ⟨px b, py b, pz b⟩
  have near : (x' = x ∨ x' = x + 1 ∨ x' = x - 1) ∧ (y' = y ∨ y' = y + 1 ∨ y' = y - 1) ∧
      (t' = t ∨ ((t' = t + 1 ∨ t' = t - 1) ∧ x' = x ∧ y' = y)) ∧ (x' = x ∨ y' = y) := by
    clear e e0 top all s r r'
    omega
  clear b lft one
  rcases e0 with ⟨e0, _⟩ | ⟨e0, k0, _⟩ | ⟨e0, _⟩
  · subst e0
    have m : x % 3 = 0 ∨ x % 3 = 1 := by
      rcases (spot_two.1 s).2.1 with c | c
      · exact .inl c
      · exact .inr c.1
    clear s r r' all
    rw [if_neg (show ¬ (2 : Int) ≤ 0 by decide)]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, e⟩
    · have m' : x' % 3 = 0 ∨ x' % 3 = 1 := by
        rcases (spot_two.1 top).2.1 with c | c
        · exact .inl c
        · exact .inr c.1
      exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · rcases e with e | ⟨_, k, _, mv⟩ | ⟨k, _⟩
      · omega
      · have same : x' / 3 = x / 3 := by clear mv; omega
        rw [same] at mv
        exact .inl ⟨⟨by decide, rfl, k⟩, mv⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
  · subst e0
    clear s r r' all top
    rw [if_neg (show ¬ (1 : Int) ≤ 0 by decide)]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, e⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · rcases e with e | ⟨_, k, _, mv⟩ | ⟨k, _⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
      · have same : x' / 3 = x / 3 := by clear mv; omega
        rw [same] at mv
        exact .inl ⟨⟨by decide, rfl, k⟩, mv⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
  · subst e0
    have m := (spot_zero.1 s).2.1
    rw [if_pos (show (0 : Int) ≤ 0 by decide)]
    refine .inr ⟨fun c => absurd c.1 (by decide), ?_⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, _⟩
    · clear s r r' all top; omega
    · clear s r r' all top
      rw [if_neg (by decide)]; omega
    · have m' := (spot_zero.1 (all 0 (Int.le_refl _) l)).2.1
      clear s r r' all top
      rw [if_pos (by decide)]; omega
--END
end BallCard
