-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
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
