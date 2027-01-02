-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import HiddenWork
namespace HiddenWork
section Rods
open PlatesOnRods
variable {V H I : Type}
/-! ### Any box with few hidden parts -/

/-- `Reach B a k b`: `k` pushes lead from the arrangement `a` to `b`, and everything fits at every
moment. A push moves any group of parts, seen or hidden, by one cell. -/
inductive Reach (B : Box V) (a : B.Part → Place) : Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → Reach B a 0 a
  | push {k : Nat} {b c : B.Part → Place} {S : B.Part → Prop} :
      Reach B a k b → Push S b c → B.Fits c → Reach B a (k + 1) c

/-- The box shows only legal positions, and every position that the puzzle reaches from "all off" in
at most `n` moves appears after at most `T` pushes. -/
def Serves (n T : Nat) (B : Box V) (R : (V → Bool) → Prop) : Prop :=
  ∃ a, B.Reads a (fun _ => false) ∧
    (∀ k b x, Reach B a k b → B.Reads b x → R x) ∧
    ∀ k x, k ≤ n → Route R (fun _ => false) k x → ∃ j b, j ≤ T ∧ Reach B a j b ∧ B.Reads b x

def add (a d : Place) : Place := (a.1 + d.1, a.2.1 + d.2.1, a.2.2 + d.2.2)
def sub (a b : Place) : Place := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

theorem place_eq {a b : Place} (x : a.1 = b.1) (y : a.2.1 = b.2.1) (z : a.2.2 = b.2.2) : a = b :=
  Prod.ext x (Prod.ext y z)

theorem add_sub (a b : Place) : add a (sub b a) = b := by
  apply place_eq <;> simp only [add, sub] <;> omega

theorem sub_add (a d : Place) : sub (add a d) a = d := by
  apply place_eq <;> simp only [add, sub] <;> omega

/-- No coordinate is larger than `T`. -/
def Within (T : Nat) (d : Place) : Prop :=
  (-(T : Int) ≤ d.1 ∧ d.1 ≤ T) ∧ (-(T : Int) ≤ d.2.1 ∧ d.2.1 ≤ T) ∧ (-(T : Int) ≤ d.2.2 ∧ d.2.2 ≤ T)

theorem Within.le {T U : Nat} {d : Place} (h : Within T d) (le : T ≤ U) : Within U d := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- One entry of the contact table of a box. For one part: it stays in the hollow when it is `d` away
from its start. For two parts: they do not meet when the second is `d` farther than the first. -/
def Free (B : Box V) (a : B.Part → Place) (p q : B.Part) (d : Place) : Prop :=
  (p = q → ∀ x y z, Covers (B.shape p) (add (a p) d) x y z → B.hollow x y z) ∧
  (p ≠ q → ∀ x y z, Covers (B.shape p) (a p) x y z → Covers (B.shape q) (add (a q) d) x y z → False)

/-- Only the place of a cell in its part matters. -/
theorem covers_move {s : Solid} {d e : Place} {x y z x' y' z' : Int} (h : Covers s d x y z)
    (hx : x - d.1 = x' - e.1) (hy : y - d.2.1 = y' - e.2.1) (hz : z - d.2.2 = z' - e.2.2) :
    Covers s e x' y' z' := by
  unfold Covers at *
  rw [← hx, ← hy, ← hz]
  exact h

/-- The contact table says which arrangements fit. -/
theorem free_fits (B : Box V) (a b : B.Part → Place) :
    B.Fits b ↔ (∀ p, Free B a p p (sub (b p) (a p))) ∧
      ∀ p q, p ≠ q → Free B a p q (sub (sub (b q) (a q)) (sub (b p) (a p))) := by
  constructor
  · intro h
    refine ⟨fun p => ⟨fun _ x y z c => ?_, fun ne => absurd rfl ne⟩,
      fun p q ne => ⟨fun e => absurd e ne, fun _ x y z c e => ?_⟩⟩
    · rw [add_sub] at c
      exact h.inside p x y z c
    · refine h.apart p q ne (x + ((b p).1 - (a p).1)) (y + ((b p).2.1 - (a p).2.1))
        (z + ((b p).2.2 - (a p).2.2)) (covers_move c ?_ ?_ ?_) (covers_move e ?_ ?_ ?_) <;>
        simp only [add, sub] <;> omega
  · intro ⟨one, two⟩
    refine ⟨fun p x y z c => ?_, fun p q ne x y z c e => ?_⟩
    · have h := (one p).1 rfl x y z
      rw [add_sub] at h
      exact h c
    · refine (two p q ne).2 ne (x - ((b p).1 - (a p).1)) (y - ((b p).2.1 - (a p).2.1))
        (z - ((b p).2.2 - (a p).2.2)) (covers_move c ?_ ?_ ?_) (covers_move e ?_ ?_ ?_) <;>
        simp only [add, sub] <;> omega

/-- Two boxes with the same kinds of parts answer every question of the contact table in the same way,
as long as nothing has moved farther than `T`. -/
def Alike {P : Type} (sh : V → P) (T : Nat) (H H' : Solid) (S S' : P → Solid) (a a' : P → Place) : Prop :=
  ∀ p q d, Within T d → (Free ⟨P, H, S, sh⟩ a p q d ↔ Free ⟨P, H', S', sh⟩ a' p q d)

/-- Then a play of the first box with at most `T` pushes is also a play of the second. -/
theorem mirror {P : Type} {sh : V → P} {T : Nat} {H H' : Solid} {S S' : P → Solid}
    {a a' : P → Place} (same : Alike sh T H H' S S' a a') {k : Nat} {b : P → Place}
    (r : Reach (⟨P, H, S, sh⟩ : Box V) a k b) : k ≤ T →
    Reach (⟨P, H', S', sh⟩ : Box V) a' k (fun p => add (a' p) (sub (b p) (a p))) ∧
      (∀ p, Within k (sub (b p) (a p))) ∧
      ∀ p q, Within k (sub (sub (b q) (a q)) (sub (b p) (a p))) := by
  have carry : ∀ {k : Nat} {b : P → Place}, k ≤ T → (∀ p, Within k (sub (b p) (a p))) →
      (∀ p q, Within k (sub (sub (b q) (a q)) (sub (b p) (a p)))) →
      (⟨P, H, S, sh⟩ : Box V).Fits b →
      (⟨P, H', S', sh⟩ : Box V).Fits fun p => add (a' p) (sub (b p) (a p)) := by
    intro k b le one two fits
    have h := (free_fits (⟨P, H, S, sh⟩ : Box V) a b).1 fits
    refine (free_fits (⟨P, H', S', sh⟩ : Box V) a' _).2 ⟨fun p => ?_, fun p q ne => ?_⟩
    · rw [sub_add]
      exact (same p p _ ((one p).le le)).1 (h.1 p)
    · rw [sub_add, sub_add]
      exact (same p q _ ((two p q).le le)).1 (h.2 p q ne)
  induction r with
  | stay fits =>
    intro le
    have one : ∀ p, Within 0 (sub (a p) (a p)) := by
      intro p
      refine ⟨?_, ?_, ?_⟩ <;> simp only [sub] <;> omega
    have two : ∀ p q, Within 0 (sub (sub (a q) (a q)) (sub (a p) (a p))) := by
      intro p q
      refine ⟨?_, ?_, ?_⟩ <;> simp only [sub] <;> omega
    have home : (fun p => add (a' p) (sub (a p) (a p))) = a' := by
      funext p
      apply place_eq <;> simp only [add, sub] <;> omega
    have fits' := carry le one two fits
    refine ⟨?_, one, two⟩
    rw [home] at fits' ⊢
    exact .stay fits'
  | @push k b c A r push fits ih =>
    intro le
    obtain ⟨r', one, two⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨d, near, moved, still⟩ := push
    have size : (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1) := by
      simp only [PlatesOnRods.Near] at near
      omega
    obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩, z0, z1⟩ := size
    have at_ : ∀ p, c p = b p ∨ c p = add (b p) d := by
      intro p
      by_cases h : A p
      · exact .inr (moved p h)
      · exact .inl (still p h)
    have one' : ∀ p, Within (k + 1) (sub (c p) (a p)) := by
      intro p
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := one p
      simp only [sub] at a0 a1 b0 b1 c0 c1
      rcases at_ p with e | e <;> rw [e] <;>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [sub, add] <;> omega
    have two' : ∀ p q, Within (k + 1) (sub (sub (c q) (a q)) (sub (c p) (a p))) := by
      intro p q
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := two p q
      simp only [sub] at a0 a1 b0 b1 c0 c1
      rcases at_ p with e | e <;> rcases at_ q with f | f <;> rw [e, f] <;>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [sub, add] <;> omega
    refine ⟨.push (S := A) r' ⟨d, near, fun p h => ?_, fun p h => ?_⟩ (carry le one' two' fits), one', two'⟩
    · show add (a' p) (sub (c p) (a p)) = add (add (a' p) (sub (b p) (a p))) d
      rw [show c p = add (b p) d from moved p h]
      apply place_eq <;> simp only [add, sub] <;> omega
    · show add (a' p) (sub (c p) (a p)) = add (a' p) (sub (b p) (a p))
      rw [still p h]

/-- Two boxes that are alike cannot serve different puzzles. -/
theorem alike_serves {P : Type} {sh : V → P} {n T : Nat} {H H' : Solid} {S S' : P → Solid}
    {a a' : P → Place} {R R' : (V → Bool) → Prop} (same : Alike sh T H H' S S' a a')
    (ha : (⟨P, H, S, sh⟩ : Box V).Reads a fun _ => false)
    (ha' : (⟨P, H', S', sh⟩ : Box V).Reads a' fun _ => false)
    (far : ∀ k x, k ≤ n → Route R (fun _ => false) k x → ∃ j b, j ≤ T ∧
      Reach (⟨P, H, S, sh⟩ : Box V) a j b ∧ (⟨P, H, S, sh⟩ : Box V).Reads b x)
    (true' : ∀ k b x, Reach (⟨P, H', S', sh⟩ : Box V) a' k b →
      (⟨P, H', S', sh⟩ : Box V).Reads b x → R' x)
    {k : Nat} {x : V → Bool} (le : k ≤ n) (route : Route R (fun _ => false) k x) : R' x := by
  obtain ⟨j, b, hj, r, reads⟩ := far k x le route
  refine true' j _ x (mirror same r hj).1 fun v => ?_
  have e : a' (sh v) = a (sh v) := (ha' v).trans (ha v).symm
  show add (a' (sh v)) (sub (b (sh v)) (a (sh v))) = _
  rw [e, add_sub]
  exact reads v

end Rods
end HiddenWork
