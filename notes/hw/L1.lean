-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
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
