-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneBodyLoops
import RoomsAndPages
namespace Bridge
/-- The two classes of groups have the same fields. -/
def there {G : Type} [g : OneBodyLoops.Grp G] : RoomsAndPages.Grp G :=
  { mul := g.mul, one := g.one, inv := g.inv, mul_assoc' := g.mul_assoc', one_mul' := g.one_mul', mul_one' := g.mul_one', inv_mul' := g.inv_mul', mul_inv' := g.mul_inv' }
def back {G : Type} [g : RoomsAndPages.Grp G] : OneBodyLoops.Grp G :=
  { mul := g.mul, one := g.one, inv := g.inv, mul_assoc' := g.mul_assoc', one_mul' := g.one_mul', mul_one' := g.mul_one', inv_mul' := g.inv_mul', mul_inv' := g.mul_inv' }
theorem pr_there {G : Type} [g : OneBodyLoops.Grp G] (x : Nat → G) (c : Nat → Prop) : ∀ k,
    @RoomsAndPages.pr G there x c k = OneBodyLoops.pr x c k
  | 0 => rfl
  | k+1 => by
    show (_ * _ : G) = _ * _
    rw [show @RoomsAndPages.pr G there x c k = OneBodyLoops.pr x c k from pr_there x c k]
theorem pr_back {G : Type} [g : RoomsAndPages.Grp G] (x : Nat → G) (c : Nat → Prop) : ∀ k,
    @OneBodyLoops.pr G back x c k = RoomsAndPages.pr x c k
  | 0 => rfl
  | k+1 => by
    show (_ * _ : G) = _ * _
    rw [show @OneBodyLoops.pr G back x c k = RoomsAndPages.pr x c k from pr_back x c k]
/-- What the loops theorem gives: the page products are trivial, every element is a product of room loops and their
inverses, and every group with such elements gets a map. Then the group has the given presentation. -/
theorem join {H : Type} [OneBodyLoops.Grp H] (s : Nat) (rels : List (RoomsAndPages.Word (Fin s))) (x : Nat → H)
    (page : ∀ j, j ≤ RoomsAndPages.pages s rels → OneBodyLoops.pr x (fun q => RoomsAndPages.opens s rels j q = true) (RoomsAndPages.rooms s rels) = 1)
    (made : ∀ h : H, ∃ w : RoomsAndPages.Word (Fin (RoomsAndPages.rooms s rels)), @RoomsAndPages.eval H there _ (fun q => x q.1) w = h)
    (maps : ∀ (K : Type) [OneBodyLoops.Grp K] (y : Nat → K),
      (∀ j, j ≤ RoomsAndPages.pages s rels → OneBodyLoops.pr y (fun q => RoomsAndPages.opens s rels j q = true) (RoomsAndPages.rooms s rels) = 1) →
      ∃ f : H → K, (∀ a b, f (a * b) = f a * f b) ∧ ∀ q, q < RoomsAndPages.rooms s rels → f (x q) = y q) :
    @RoomsAndPages.Presents H there _ (· ∈ rels) (fun g : Fin s => x (2*g.1)) := by
  letI := there (G := H)
  refine RoomsAndPages.rooms_and_pages ⟨fun j hj => (pr_there x _ _).trans (page j hj), made, fun K k y hy => ?_⟩
  letI := back (G := K)
  exact maps K y fun j hj => (pr_back y _ _).trans (hy j hj)
end Bridge
#print axioms Bridge.join
