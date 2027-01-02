-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ThreeRooms
open StepGraphs

/-- On a board with a slider it is enough to check a label on two kinds of squares: unit squares of
the board, and squares of one step of the plate and one step of the slider. -/
theorem good_of_units {G : Type} [Grp G] {Legal : Pose → Prop} {l : Pose → Pose → G}
    (bk : ∀ {p q}, Legal p → Legal q → Step p q → l p q * l q p = 1)
    (sq : ∀ x y h, Legal ⟨x, y, h⟩ → Legal ⟨x+1, y, h⟩ → Legal ⟨x+1, y+1, h⟩ → Legal ⟨x, y+1, h⟩ →
      l ⟨x, y, h⟩ ⟨x+1, y, h⟩ * l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ = l ⟨x, y, h⟩ ⟨x, y+1, h⟩ * l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩)
    (sl : ∀ {x y x' y' h k}, Slide h k → Beside x y x' y' → Legal ⟨x, y, h⟩ → Legal ⟨x', y', h⟩ →
      Legal ⟨x, y, k⟩ → Legal ⟨x', y', k⟩ → l ⟨x, y, h⟩ ⟨x', y', h⟩ * l ⟨x', y', h⟩ ⟨x', y', k⟩ =
        l ⟨x, y, h⟩ ⟨x, y, k⟩ * l ⟨x, y, k⟩ ⟨x', y', k⟩) : Good Step Legal l := by
  have R : ∀ x y h, Step ⟨x, y, h⟩ ⟨x+1, y, h⟩ := fun _ _ _ => .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have U : ∀ x y h, Step ⟨x, y, h⟩ ⟨x, y+1, h⟩ := fun _ _ _ => .inl ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  -- the unit square seen from each of its corners
  have all : ∀ x y h, Legal ⟨x, y, h⟩ → Legal ⟨x+1, y, h⟩ → Legal ⟨x+1, y+1, h⟩ → Legal ⟨x, y+1, h⟩ →
      (l ⟨x+1, y, h⟩ ⟨x, y, h⟩ * l ⟨x, y, h⟩ ⟨x, y+1, h⟩ = l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ * l ⟨x+1, y+1, h⟩ ⟨x, y+1, h⟩) ∧
      (l ⟨x+1, y+1, h⟩ ⟨x, y+1, h⟩ * l ⟨x, y+1, h⟩ ⟨x, y, h⟩ = l ⟨x+1, y+1, h⟩ ⟨x+1, y, h⟩ * l ⟨x+1, y, h⟩ ⟨x, y, h⟩) ∧
      (l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩ * l ⟨x+1, y+1, h⟩ ⟨x+1, y, h⟩ = l ⟨x, y+1, h⟩ ⟨x, y, h⟩ * l ⟨x, y, h⟩ ⟨x+1, y, h⟩) := by
    intro x y h a b c d
    have q := sq x y h a b c d
    rw [Grp.eq_inv (bk a b (R x y h)), Grp.eq_inv (bk d c (R x (y+1) h)), Grp.eq_inv (bk a d (U x y h)),
      Grp.eq_inv (bk b c (U (x+1) y h))]
    generalize l ⟨x, y, h⟩ ⟨x+1, y, h⟩ = r at *
    generalize l ⟨x+1, y, h⟩ ⟨x+1, y+1, h⟩ = s at *
    generalize l ⟨x, y, h⟩ ⟨x, y+1, h⟩ = t at *
    generalize l ⟨x, y+1, h⟩ ⟨x+1, y+1, h⟩ = u at *
    have e : s = r⁻¹ * (t * u) := by rw [← q]; grp
    subst e
    refine ⟨?_, ?_, ?_⟩ <;> grp
  refine ⟨bk, ?_⟩
  rintro ⟨x, y, h⟩ ⟨x1, y1, h1⟩ ⟨x2, y2, h2⟩ ⟨x3, y3, h3⟩ pc pd pe pf cd de cf fe
  have bc := bk pc pd cd
  have bf := bk pc pf cf
  have near : ∀ {a b : Nat}, ¬ Beside a b a b := by intro a b; unfold Beside; omega
  rcases cd with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ <;> rcases de with ⟨a2, b2⟩ | ⟨a2, b2, c2⟩ <;>
    rcases cf with ⟨a3, b3⟩ | ⟨a3, b3, c3⟩ <;> rcases fe with ⟨a4, b4⟩ | ⟨a4, b4, c4⟩ <;>
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4 <;> subst a1 <;> subst a2
  · -- all four steps move the plate
    subst a3
    by_cases e : x1 = x3 ∧ y1 = y3
    · obtain ⟨rfl, rfl⟩ := e; rfl
    by_cases e' : x = x2 ∧ y = y2
    · obtain ⟨rfl, rfl⟩ := e'; rw [bc, bf]
    unfold Beside at b1 b2 b3 b4
    rcases b1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases b3 with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x1 = x+1 ∧ y1 = y ∧ x3 = x ∧ y3 = y+1 ∧ x2 = x+1 ∧ y2 = y+1 := by omega
      exact sq _ _ _ pc pd pe pf
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x3 ∧ y = y3+1 ∧ x1 = x3+1 ∧ y1 = y3+1 ∧ x2 = x3+1 ∧ y2 = y3 := by omega
      exact (all _ _ _ pf pe pd pc).2.2
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x1+1 ∧ y = y1 ∧ x3 = x1+1 ∧ y3 = y1+1 ∧ x2 = x1 ∧ y2 = y1+1 := by omega
      exact (all _ _ _ pd pc pf pe).1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x2+1 ∧ y = y2+1 ∧ x1 = x2 ∧ y1 = y2+1 ∧ x3 = x2+1 ∧ y3 = y2 := by omega
      exact (all _ _ _ pe pf pc pd).2.1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x1 = x ∧ y1 = y+1 ∧ x3 = x+1 ∧ y3 = y ∧ x2 = x+1 ∧ y2 = y+1 := by omega
      exact (sq _ _ _ pc pf pe pd).symm
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x3+1 ∧ y = y3 ∧ x1 = x3+1 ∧ y1 = y3+1 ∧ x2 = x3 ∧ y2 = y3+1 := by omega
      exact (all _ _ _ pf pc pd pe).1.symm
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x1 ∧ y = y1+1 ∧ x3 = x1+1 ∧ y3 = y1+1 ∧ x2 = x1+1 ∧ y2 = y1 := by omega
      exact (all _ _ _ pd pe pf pc).2.2.symm
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : x = x2+1 ∧ y = y2+1 ∧ x1 = x2+1 ∧ y1 = y2 ∧ x3 = x2 ∧ y3 = y2+1 := by omega
      exact (all _ _ _ pe pd pc pf).2.1.symm
    · omega
    · omega
  · subst a3; exact absurd c4 (slide_irrefl _)
  · subst a4; exact absurd c3 (slide_irrefl _)
  · subst a3; subst a4; subst b3; subst b4; rw [bc, bf]
  · subst a3; subst a4; exact absurd c2 (slide_irrefl _)
  · subst a3; subst a4; subst b2; subst b4; rfl
  · subst a3; subst a4; subst b2; subst b3; exact sl c2 b1 pc pd pf pe
  · subst a3; subst a4; subst b2; subst b3; subst b4; exact absurd b1 near
  · subst a3; subst a4; exact absurd c1 (slide_irrefl _)
  · subst a3; subst a4; subst b1; subst b4; exact (sl c1 b3 pc pf pd pe).symm
  · subst a3; subst a4; subst b1; subst b3; rfl
  · subst a3; subst a4; subst b1; subst b3; subst b4; exact absurd b2 near
  · subst a3; subst a4; subst b1; subst b2; rw [bc, bf]
  · subst a3; subst a4; subst b1; subst b2; subst b4; exact absurd b3 near
  · subst a3; subst a4; subst b1; subst b2; subst b3; exact absurd b4 near
  · sorry

end ThreeRooms
