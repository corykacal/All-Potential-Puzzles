prelude
import Init

/-!
Station lower bounds for first-hit boards with symmetric row prices.
A station is one physical copy. Several copies may have the same label.
The ordering proof uses no equality decision on stations or labels.
-/

namespace StationBound

universe u v

variable {S : Type u} {L : Type v} {r : S → Int} {xs ys : List S}

def Ordered (r : S → Int) (xs : List S) := xs.Pairwise (fun a b => r a ≤ r b)

def Rising (r : S → Int) (xs : List S) := xs.Pairwise (fun a b => r a < r b)

/-- A strictly ascending station list occurs in every nondecreasing
inventory containing its stations, even with ties elsewhere. -/
theorem embeds (strict : Rising r xs) (sorted : Ordered r ys)
    (covers : ∀ x ∈ xs, x ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a _ => have bad := covers a (by simp); simp at bad
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp strict
      have member := List.mem_cons.mp (covers x (by simp))
      have low : r y ≤ r x := by
        cases member with
        | inl eq => rw [eq]; exact Int.le_refl _
        | inr h => exact before x h
      have later : ∀ a ∈ xs, a ∈ ys := by
        intro a ha
        cases List.mem_cons.mp (covers a (List.mem_cons_of_mem _ ha)) with
        | inl eq =>
          have higher := first a ha
          rw [eq] at higher
          omega
        | inr h => exact h
      cases member with
      | inl eq => subst x; exact .cons₂ y (ih rest tail later)
      | inr hx =>
        refine .cons y (ih strict tail ?_)
        intro a ha
        exact (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hx) (later a)

/-- Existence of an inventory order with no extra stations. -/
theorem order_exists (r : S → Int) (xs : List S) :
    ∃ ys, ys.Perm xs ∧ Ordered r ys := by
  have insert : ∀ (x : S) (ys : List S), Ordered r ys →
      ∃ zs, zs.Perm (x :: ys) ∧ Ordered r zs := by
    intro x ys
    induction ys with
    | nil =>
      intro _
      exact ⟨[x],List.Perm.refl _,by simp [Ordered]⟩
    | cons y ys ih =>
      intro sorted
      obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp sorted
      cases Int.le_total (r x) (r y) with
      | inl le =>
        refine ⟨_,List.Perm.refl _,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
        intro a h
        cases List.mem_cons.mp h with
        | inl eq => subst a; exact le
        | inr h => exact Int.le_trans le (earlier _ h)
      | inr ge =>
        obtain ⟨zs,p,ord⟩ := ih tail
        refine ⟨y :: zs,(p.cons y).trans (List.Perm.swap _ _ _),?_⟩
        apply List.pairwise_cons.mpr
        refine ⟨?_,ord⟩
        intro a ha
        cases List.mem_cons.mp (p.mem_iff.mp ha) with
        | inl eq => subst a; exact ge
        | inr h => exact earlier _ h
  induction xs with
  | nil => exact ⟨[],List.Perm.refl _,by simp [Ordered]⟩
  | cons x _ ih =>
    obtain ⟨ys,perm,sorted⟩ := ih
    obtain ⟨zs,p,ord⟩ := insert x ys sorted
    exact ⟨zs,p.trans (perm.cons x),ord⟩

structure Board (S : Type u) where
  goal : S → Prop
  row : S → S → Nat → Prop

variable {G : Board S} {s x y : S} {B a b c : Nat}

/-- A forward first-hit route. Its full station record is x :: xs. -/
inductive Finish (G : Board S) : S → List S → Nat → Prop where
  | stop {x} : G.goal x → Finish G x [] 0
  | step {x y c xs b} : ¬ G.goal x → G.row x y c → Finish G y xs b →
      Finish G x (y :: xs) (c+b)

/-- A local arithmetic certificate, using lower bounds on arrival and
remaining costs. The last test excludes departures from a terminal. -/
structure Certificate (G : Board S) (s : S) (B : Nat) (A D : S → Nat) : Prop where
  initial : A s = 0
  final : ∀ x, G.goal x → D x = 0
  approach : ∀ x y c, ¬ G.goal x → G.row x y c → A y ≤ A x + c
  depart : ∀ x y c, ¬ G.goal x → G.row x y c → D x ≤ c + D y
  cut : ∀ x y c, ¬ G.goal x → G.row x y c → ¬ G.goal y → B < A y + c + D x

variable {A D : S → Nat}

noncomputable def rank (G : Board S) (B : Nat) (A D : S → Nat) (x : S) : Int :=
  open Classical in
  if G.goal x then (B : Int) + 1 else (A x : Int) - D x

theorem Certificate.remaining (cert : Certificate G s B A D)
    (h : Finish G x xs b) : D x ≤ b := by
  induction h with
  | stop g => rw [cert.final _ g]; exact Nat.le_refl _
  | step ng edge _ ih =>
    exact Nat.le_trans (cert.depart _ _ _ ng edge) (Nat.add_le_add_left ih _)

theorem Certificate.edge (cert : Certificate G s B A D) (ng : ¬ G.goal x)
    (edge : G.row x y c) (cheap : A x + c + D y ≤ B) :
    rank G B A D x < rank G B A D y := by
  by_cases g : G.goal y
  · simp only [rank,if_neg ng,if_pos g]
    omega
  · have expensive := cert.cut _ _ _ ng edge g
    simp only [rank,if_neg ng,if_neg g]
    omega

theorem Certificate.rising (cert : Certificate G s B A D)
    (h : Finish G x xs b) (room : A x + b ≤ B) :
    Rising (rank G B A D) (x :: xs) := by
  induction h with
  | stop => simp [Rising]
  | @step x y c xs b ng row suffix ih =>
    have limit := cert.remaining suffix
    have enter := cert.approach x y c ng row
    have lt := cert.edge ng row (by omega)
    have rest := ih (by omega)
    refine List.pairwise_cons.mpr ⟨?_,rest⟩
    intro z hz
    cases List.mem_cons.mp hz with
    | inl e => subst z; exact lt
    | inr h => exact Int.lt_trans lt ((List.pairwise_cons.mp rest).1 _ h)

theorem Certificate.station_word (cert : Certificate G s B A D)
    (label : S → L) (sorted : Ordered (rank G B A D) ys)
    (route : Finish G s xs b) (cheap : b ≤ B)
    (inside : ∀ x ∈ s :: xs, x ∈ ys) :
    ((s :: xs).map label).Sublist (ys.map label) :=
  (embeds (cert.rising route (by rw [cert.initial]; omega)) sorted inside).map label

/-- Only coverage is required for a lower bound. Multiple physical walks
may project to the same source word. The inventory need only contain the
stations used by the exhibited forward witnesses, including endpoints. -/
def Covers (G : Board S) (s : S) (B : Nat) (inventory : List S)
    (label : S → L) (family : List L → Prop) : Prop :=
  ∀ word, family word → ∃ xs b, Finish G s xs b ∧ b ≤ B ∧
    word = (s :: xs).map label ∧ (∀ x ∈ s :: xs, x ∈ inventory)

def Common (family : List L → Prop) (tape : List L) : Prop :=
  ∀ word, family word → word.Sublist tape

variable {label : S → L} {inventory : List S} {family : List L → Prop}

theorem Certificate.common (cert : Certificate G s B A D)
    (witness : Covers G s B inventory label family)
    (sorted : Ordered (rank G B A D) ys) (perm : ys.Perm inventory) :
    Common family (ys.map label) := by
  intro word hw
  obtain ⟨tail,b,path,bound,rfl,inside⟩ := witness word hw
  exact cert.station_word label sorted path bound
    (fun x hx => perm.mem_iff.mpr (inside x hx))

theorem Certificate.spine (cert : Certificate G s B A D)
    (witness : Covers G s B inventory label family) :
    ∃ tape, tape.Perm (inventory.map label) ∧ Common family tape := by
  obtain ⟨order,perm,sorted⟩ := order_exists (rank G B A D) inventory
  exact ⟨order.map label,perm.map label,cert.common witness sorted perm⟩

theorem Certificate.lower (cert : Certificate G s B A D)
    (witness : Covers G s B inventory label family)
    {n : Nat} (bound : ∀ tape, Common family tape → n ≤ tape.length) :
    n ≤ inventory.length := by
  obtain ⟨tape,p,h⟩ := cert.spine witness
  have size := bound tape h
  rw [p.length_eq,List.length_map] at size
  exact size

end StationBound
