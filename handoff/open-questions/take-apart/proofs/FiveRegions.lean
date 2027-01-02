-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Five regions in the plane cannot be joined in all ten ways without crossing.

Take five connected regions made of unit squares and ten connected links, one for every two of the
regions. Each link meets its two regions. Apart from that no two of these fifteen sets share a
square. `no_five` says that this is impossible. It is the well known fact that the complete graph on
five points has no drawing without crossings, in the form that is needed for the shadows of solids
made of unit cubes.

How the proof works. Walks go from the middle of a square to the middle of a neighbouring square.
To compare two walks, the second one is shifted by half a square up and to the right. Then a step of
one walk crosses a step of the other in the middle or not at all, and when they cross, the two steps
have a common square (`crossing_meets`). So walks without a common square never cross.
* `rounds`: two closed rounds cross an even number of times. A ray to the right from each square
  counts the steps it meets, and this count says on which side of a round a square lies.
* `both_walks`: let two walks start in one square and end in different squares, such that neither
  passes the end of the other. Count the crossings of the first with the shifted second and of the
  second with the shifted first. The parity of the sum is one plus a number that belongs to the
  first walk plus a number that belongs to the second walk.
* `no_five`: take one region as the centre and walks from it to the other four. The rounds through
  the centre give three equations that say that three such sums add up to zero. By `both_walks`
  they add up to one.

Known. That this graph is not planar goes back to Euler's formula, and counting crossings modulo two
is the method of van Kampen, Hanani and Tutte. The use of two copies of the grid shifted by half a
cell is the cup product of grid cochains in disguise. Only the formulation and the formal proof
belong to this project.

Not covered: regions with smooth outlines, other graphs, and the question which patterns of meeting
and missing connected regions can have in general (string graphs).
-/

namespace FiveRegions

/-! ### Walks on a flat grid -/

abbrev Pt := Int × Int

/-- The next point is the same point or one of its four neighbours. -/
def Near (p q : Pt) : Prop :=
  q = p ∨ q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

/-- The parity of a mark over all steps of the walk `p :: l`. -/
def along (f : Pt → Pt → Bool) : Pt → List Pt → Bool
  | _, [] => false
  | p, q :: l => xor (f p q) (along f q l)

def last : Pt → List Pt → Pt
  | p, [] => p
  | _, q :: l => last q l

def Chain : Pt → List Pt → Prop
  | _, [] => True
  | p, q :: l => Near p q ∧ Chain q l

theorem along_congr {f g : Pt → Pt → Bool} : ∀ {p l}, Chain p l →
    (∀ a b, Near a b → f a b = g a b) → along f p l = along g p l
  | _, [], _, _ => rfl
  | _, _ :: _, h, e => by rw [along, along, e _ _ h.1, along_congr h.2 e]

theorem along_xor (f g : Pt → Pt → Bool) : ∀ p l,
    along (fun a b => xor (f a b) (g a b)) p l = xor (along f p l) (along g p l)
  | _, [] => rfl
  | p, q :: l => by
    rw [along, along, along, along_xor f g q l]
    cases f p q <;> cases g p q <;> cases along f q l <;> cases along g q l <;> rfl

theorem along_ends (f : Pt → Bool) : ∀ p l,
    along (fun a b => xor (f a) (f b)) p l = xor (f p) (f (last p l))
  | p, [] => by simp [along, last]
  | p, q :: l => by
    rw [along, along_ends f q l, last]
    cases f p <;> cases f q <;> cases f (last q l) <;> rfl

theorem along_false : ∀ p l, along (fun _ _ => false) p l = false
  | _, [] => rfl
  | _, q :: l => by rw [along, along_false q l]; rfl

theorem along_swap (f : Pt → Pt → Pt → Pt → Bool) (q m) : ∀ p l,
    along (fun a b => along (fun c d => f a b c d) q m) p l =
      along (fun c d => along (fun a b => f a b c d) p l) q m
  | _, [] => by simp only [along, along_false]
  | _, r :: l => by
    simp only [along]
    rw [along_xor, along_swap f q m r l]

theorem along_none {f : Pt → Pt → Bool} : ∀ {p l}, Chain p l →
    (∀ a b, Near a b → (a = p ∨ a ∈ l) → (b = p ∨ b ∈ l) → f a b = false) → along f p l = false
  | _, [], _, _ => rfl
  | p, q :: l, h, e => by
    rw [along, e p q h.1 (Or.inl rfl) (Or.inr (List.mem_cons_self _ _)), along_none h.2]
    · rfl
    · intro a b n ha hb
      refine e a b n (Or.inr ?_) (Or.inr ?_)
      · cases ha with
        | inl h => rw [h]; exact List.mem_cons_self _ _
        | inr h => exact List.mem_cons_of_mem _ h
      · cases hb with
        | inl h => rw [h]; exact List.mem_cons_self _ _
        | inr h => exact List.mem_cons_of_mem _ h

/-! ### When a step crosses the shifted copy of another step

The second walk is thought of as shifted by half a cell up and to the right. -/

/-- A step to the side between `(i, j)` and `(i + 1, j)`. -/
def Hor (i j : Int) (p q : Pt) : Prop :=
  (p = (i, j) ∧ q = (i + 1, j)) ∨ (q = (i, j) ∧ p = (i + 1, j))

/-- An upright step between `(i, j)` and `(i, j + 1)`. -/
def Ver (i j : Int) (p q : Pt) : Prop :=
  (p = (i, j) ∧ q = (i, j + 1)) ∨ (q = (i, j) ∧ p = (i, j + 1))

/-- The first end of a step is its left or its upper end. -/
def One (w p q : Pt) : Prop := Hor w.1 w.2 p q ∨ Ver w.1 (w.2 - 1) p q

/-- The second end is its right or its lower end. -/
def Two (w p q : Pt) : Prop := Hor (w.1 - 1) w.2 p q ∨ Ver w.1 w.2 p q

def Crossing (p p' q q' : Pt) : Prop :=
  (∃ i j, Hor i j p p' ∧ Ver i (j - 1) q q') ∨ (∃ i j, Ver i j p p' ∧ Hor (i - 1) j q q')

/-- The shifted step meets the ray from `r` to the right. -/
def Ray (r q q' : Pt) : Prop := ∃ k, r.1 ≤ k ∧ Ver k (r.2 - 1) q q'

def Side (p p' w : Pt) : Prop := ∃ i, i ≤ w.1 ∧ Ver i w.2 p p'

/-- The three kinds of steps. Each comes with a full description of where it lies. -/
theorem near_cases {p q : Pt} (h : Near p q) :
    (q = p ∧ (∀ k l, Hor k l p q ↔ False) ∧ ∀ k l, Ver k l p q ↔ False) ∨
    (∃ i j, ((p = (i, j) ∧ q = (i + 1, j)) ∨ (q = (i, j) ∧ p = (i + 1, j))) ∧
      (∀ k l, Hor k l p q ↔ k = i ∧ l = j) ∧ ∀ k l, Ver k l p q ↔ False) ∨
    ∃ i j, ((p = (i, j) ∧ q = (i, j + 1)) ∨ (q = (i, j) ∧ p = (i, j + 1))) ∧
      (∀ k l, Hor k l p q ↔ False) ∧ ∀ k l, Ver k l p q ↔ k = i ∧ l = j := by
  obtain ⟨a, b⟩ := p
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ⟨rfl, ?_, ?_⟩ <;> intro k l <;> simp only [Hor, Ver, Prod.mk.injEq, iff_false] <;> omega
  · refine Or.inr (Or.inl ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩) <;> intro k l <;>
      simp only [Hor, Ver, Prod.mk.injEq, iff_false] <;> omega
  · refine Or.inr (Or.inl ⟨a - 1, b, Or.inr ⟨rfl, by simp⟩, ?_, ?_⟩) <;> intro k l <;>
      simp only [Hor, Ver, Prod.mk.injEq, iff_false] <;> omega
  · refine Or.inr (Or.inr ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩) <;> intro k l <;>
      simp only [Hor, Ver, Prod.mk.injEq, iff_false] <;> omega
  · refine Or.inr (Or.inr ⟨a, b - 1, Or.inr ⟨rfl, by simp⟩, ?_, ?_⟩) <;> intro k l <;>
      simp only [Hor, Ver, Prod.mk.injEq, iff_false] <;> omega

theorem ex_pair {i j : Int} {P : Int → Int → Prop} :
    (∃ k l, (k = i ∧ l = j) ∧ P k l) ↔ P i j :=
  ⟨fun ⟨_, _, ⟨a, b⟩, h⟩ => a ▸ b ▸ h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩

theorem ex_one {i : Int} {A B : Int → Prop} :
    (∃ k, A k ∧ (k = i ∧ B k)) ↔ A i ∧ B i :=
  ⟨fun ⟨_, a, e, h⟩ => e ▸ ⟨a, h⟩, fun h => ⟨_, h.1, rfl, h.2⟩⟩

open Classical in
/-- The truth value of a statement. -/
noncomputable def tv (p : Prop) : Bool := decide p

theorem tv_true {p : Prop} (h : p) : tv p = true := by simp [tv, h]
theorem tv_false {p : Prop} (h : ¬ p) : tv p = false := by simp [tv, h]
theorem tv_congr {p q : Prop} (h : p ↔ q) : tv p = tv q := by rw [propext h]

theorem tv_eq {p : Prop} {b : Bool} (h : p ↔ b = true) : tv p = b := by
  cases b
  · exact tv_false (by simpa using h)
  · exact tv_true (h.mpr rfl)

open Classical in
theorem tv_five {a b c d e : Prop} (h : a ↔ ¬ ((b ↔ c) ↔ (d ↔ e))) :
    tv a = xor (xor (tv b) (tv c)) (xor (tv d) (tv e)) := by
  by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    simp only [tv_true, tv_false, hb, hc, hd, he, not_false_eq_true] <;>
    first
      | exact tv_true (by rw [h]; simp [hb, hc, hd, he])
      | exact tv_false (by rw [h]; simp [hb, hc, hd, he])

theorem tv_four {a b c d : Prop} (h : (a ↔ b) ↔ (c ↔ d)) :
    xor (tv a) (tv b) = xor (tv c) (tv d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [tv_true, tv_false]

theorem tv_six {a b c d e f : Prop} (h : (a ↔ b) ↔ ((c ↔ d) ↔ (e ↔ f))) :
    xor (tv a) (tv b) = xor (xor (tv c) (tv d)) (xor (tv e) (tv f)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    by_cases he : e <;> by_cases hf : f <;> simp_all [tv_true, tv_false]

/-- Closes small statements about whole numbers joined by "exactly when". -/
macro "fin_arith" : tactic => `(tactic|
  (try simp only [Prod.mk.injEq, false_iff, iff_false, true_iff, iff_true, not_true, not_false_eq_true,
      Decidable.not_not, iff_self, not_iff_self, iff_not_self]) <;>
  (try simp only [iff_def]) <;> (try omega) <;> (try decide))

theorem ray_step {p p' q q' : Pt} (h : Near p p') (k : Near q q') :
    tv (Crossing p p' q q') = xor (xor (tv (Ray p q q')) (tv (Ray p' q q')))
      (xor (tv (Side p p' q)) (tv (Side p p' q'))) := by
  apply tv_five
  rcases near_cases h with ⟨e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ <;>
  rcases near_cases k with ⟨f, k1, k2⟩ | ⟨a, b, f, k1, k2⟩ | ⟨a, b, f, k1, k2⟩ <;>
  simp only [Crossing, Ray, Side, h1, h2, k1, k2, ex_pair, ex_one,
    false_and, and_false, exists_false, or_false, false_or, iff_self, not_true] <;>
  (try subst e) <;> (try subst f) <;> (try trivial) <;>
  (try rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (try rcases f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  fin_arith

/-- Steps that cross have a common point. -/
theorem crossing_meets {p p' q q' : Pt} (h : Crossing p p' q q') :
    ∃ w, (w = p ∨ w = p') ∧ (w = q ∨ w = q') := by
  rcases h with ⟨i, j, h, k⟩ | ⟨i, j, h, k⟩
  · refine ⟨(i, j), ?_, ?_⟩
    · rcases h with h | h
      · exact Or.inl h.1.symm
      · exact Or.inr h.1.symm
    · rw [Ver, Int.sub_add_cancel] at k
      rcases k with h | h
      · exact Or.inr h.2.symm
      · exact Or.inl h.2.symm
  · refine ⟨(i, j), ?_, ?_⟩
    · rcases h with h | h
      · exact Or.inl h.1.symm
      · exact Or.inr h.1.symm
    · rw [Hor, Int.sub_add_cancel] at k
      rcases k with h | h
      · exact Or.inr h.2.symm
      · exact Or.inl h.2.symm

/-- Crossing in both orders is decided by the ends of the steps. -/
theorem both_step {p p' q q' : Pt} (h : Near p p') (k : Near q q') :
    xor (tv (Crossing p p' q q')) (tv (Crossing q q' p p')) =
      xor (xor (tv (One p q q')) (tv (One p' q q'))) (xor (tv (Two q p p')) (tv (Two q' p p'))) := by
  apply tv_six
  rcases near_cases h with ⟨e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ <;>
  rcases near_cases k with ⟨f, k1, k2⟩ | ⟨a, b, f, k1, k2⟩ | ⟨a, b, f, k1, k2⟩ <;>
  simp only [Crossing, One, Two, h1, h2, k1, k2, ex_pair, ex_one,
    false_and, and_false, exists_false, or_false, false_or, iff_self, not_true] <;>
  (try subst e) <;> (try subst f) <;> (try trivial) <;>
  (try rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (try rcases f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  fin_arith

theorem end_step {w p p' : Pt} (h : Near p p') :
    xor (tv (One w p p')) (tv (Two w p p')) = xor (tv (w = p)) (tv (w = p')) := by
  apply tv_four
  obtain ⟨c, d⟩ := w
  rcases near_cases h with ⟨e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ | ⟨i, j, e, h1, h2⟩ <;>
  simp only [One, Two, h1, h2, or_false, false_or] <;>
  (try subst e) <;> (try rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  fin_arith

/-! ### Three ways that start together cannot all stay apart -/

/-- The parity of the crossings of one walk with the shifted copy of another. -/
noncomputable def cr (p : Pt) (l : List Pt) (q : Pt) (m : List Pt) : Bool :=
  along (fun a b => along (fun c d => tv (Crossing a b c d)) q m) p l

noncomputable def rays (q : Pt) (m : List Pt) (r : Pt) : Bool := along (fun c d => tv (Ray r c d)) q m

theorem row {a b q : Pt} {m : List Pt} (h : Near a b) (k : Chain q m) :
    along (fun c d => tv (Crossing a b c d)) q m =
      xor (xor (rays q m a) (rays q m b)) (xor (tv (Side a b q)) (tv (Side a b (last q m)))) := by
  rw [along_congr k (fun c d n => ray_step h n), along_xor, along_xor,
    along_ends (fun w => tv (Side a b w))]
  rfl

/-- A walk crosses three walks that form a closed round as its two ends say. -/
theorem round {o : Pt} {C D E : List Pt} (hC : Chain o C) (hD : Chain (last o C) D)
    (hE : Chain o E) (e : last (last o C) D = last o E) {p : Pt} {l : List Pt} (h : Chain p l) :
    xor (cr p l o C) (xor (cr p l (last o C) D) (cr p l o E)) =
      xor (xor (rays o C p) (xor (rays (last o C) D p) (rays o E p)))
        (xor (rays o C (last p l)) (xor (rays (last o C) D (last p l)) (rays o E (last p l)))) := by
  rw [← along_ends (fun w => xor (rays o C w) (xor (rays (last o C) D w) (rays o E w)))]
  unfold cr
  rw [← along_xor, ← along_xor]
  apply along_congr h
  intro a b n
  rw [row n hC, row n hD, row n hE, e]
  generalize tv (Side a b o) = x1
  generalize tv (Side a b (last o C)) = x2
  generalize tv (Side a b (last o E)) = x3
  generalize rays o C a = y1
  generalize rays o C b = y2
  generalize rays (last o C) D a = y3
  generalize rays (last o C) D b = y4
  generalize rays o E a = y5
  generalize rays o E b = y6
  revert x1 x2 x3 y1 y2 y3 y4 y5 y6
  decide

/-- Two closed rounds of three walks each cross an even number of times. -/
theorem rounds {o u : Pt} {A B F C D E : List Pt} (hC : Chain o C) (hD : Chain (last o C) D)
    (hE : Chain o E) (e : last (last o C) D = last o E) (hA : Chain u A) (hB : Chain (last u A) B)
    (hF : Chain u F) (f : last (last u A) B = last u F) :
    xor (xor (cr u A o C) (xor (cr u A (last o C) D) (cr u A o E)))
      (xor (xor (cr (last u A) B o C) (xor (cr (last u A) B (last o C) D) (cr (last u A) B o E)))
        (xor (cr u F o C) (xor (cr u F (last o C) D) (cr u F o E)))) = false := by
  rw [round hC hD hE e hA, round hC hD hE e hB, round hC hD hE e hF, f]
  generalize (xor (rays o C u) (xor (rays (last o C) D u) (rays o E u))) = x1
  generalize (xor (rays o C (last u A)) (xor (rays (last o C) D (last u A)) (rays o E (last u A)))) = x2
  generalize (xor (rays o C (last u F)) (xor (rays (last o C) D (last u F)) (rays o E (last u F)))) = x3
  revert x1 x2 x3
  decide

def On (w p : Pt) (l : List Pt) : Prop := w = p ∨ w ∈ l

theorem cr_none {p q : Pt} {l m : List Pt} (h : Chain p l) (k : Chain q m)
    (d : ∀ w, On w p l → On w q m → False) : cr p l q m = false := by
  apply along_none h
  intro a b _ ha hb
  apply along_none k
  intro c e _ hc he
  apply tv_false
  intro x
  obtain ⟨w, h1, h2⟩ := crossing_meets x
  apply d w
  · rcases h1 with rfl | rfl
    · exact ha
    · exact hb
  · rcases h2 with rfl | rfl
    · exact hc
    · exact he

noncomputable def starts (w p : Pt) (l : List Pt) : Bool := along (fun a b => tv (One w a b)) p l

/-- Two walks from one point cross, counted in both orders, as their first ends say. -/
theorem both_walks {o : Pt} {l m : List Pt} (h : Chain o l) (k : Chain o m)
    (x : ¬ On (last o l) o m) (y : ¬ On (last o m) o l) (z : last o l ≠ o) :
    xor (cr o l o m) (cr o m o l) = xor true (xor (starts o o l) (starts o o m)) := by
  have sw : cr o m o l = along (fun a b => along (fun c d => tv (Crossing c d a b)) o m) o l :=
    along_swap (fun c d a b => tv (Crossing c d a b)) o l o m
  have tw : ∀ w, along (fun a b => tv (Two w a b)) o l =
      xor (starts w o l) (xor (tv (w = o)) (tv (w = last o l))) := by
    intro w
    rw [← along_ends (fun v => tv (w = v)), ← along_congr h (fun a b n => end_step (w := w) n),
      along_xor]
    unfold starts
    generalize along (fun a b => tv (One w a b)) o l = x1
    generalize along (fun a b => tv (Two w a b)) o l = x2
    revert x1 x2; decide
  have main : xor (cr o l o m) (cr o m o l) =
      xor (xor (starts o o m) (starts (last o l) o m))
        (xor (along (fun a b => tv (Two o a b)) o l)
          (along (fun a b => tv (Two (last o m) a b)) o l)) := by
    rw [sw, ← along_ends (fun w => starts w o m), ← along_xor, ← along_xor]
    unfold cr
    rw [← along_xor]
    apply along_congr h
    intro a b n
    rw [← along_xor, along_congr k (fun c d n' => both_step n n'), along_xor, along_xor,
      along_ends (fun w => tv (Two w a b))]
    rfl
  have none : ∀ {w : Pt} {l : List Pt}, Chain o l → ¬ On w o l →
      along (fun a b => tv (One w a b)) o l = false ∧ along (fun a b => tv (Two w a b)) o l = false := by
    intro w l h n
    have key : ∀ a b, On a o l → On b o l → ¬ (w = a ∨ w = b) := by
      intro a b ha hb e
      rcases e with rfl | rfl
      · exact n ha
      · exact n hb
    constructor <;> apply along_none h <;> intro a b _ ha hb <;> apply tv_false <;> intro t <;>
      apply key a b ha hb
    · rcases t with (t | t) | (t | t)
      · exact Or.inl t.1.symm
      · exact Or.inr t.1.symm
      · refine Or.inr ?_; rw [t.2]; simp
      · refine Or.inl ?_; rw [t.2]; simp
    · rcases t with (t | t) | (t | t)
      · refine Or.inr ?_; rw [t.2]; simp
      · refine Or.inl ?_; rw [t.2]; simp
      · exact Or.inl t.1.symm
      · exact Or.inr t.1.symm
  rw [main, (none h y).2, tw o, show starts (last o l) o m = false from (none k x).1,
    tv_true rfl, tv_false (Ne.symm z)]
  generalize starts o o l = x1
  generalize starts o o m = x2
  revert x1 x2; decide

/-! ### Five regions and ten links -/

/-- From every cell of the region one can walk to every other one inside the region. -/
def Region (A : Pt → Prop) : Prop :=
  ∀ p q, A p → A q → ∃ l, Chain p l ∧ last p l = q ∧ ∀ w, On w p l → A w

theorem chain_join : ∀ {p l m}, Chain p l → Chain (last p l) m →
    Chain p (l ++ m) ∧ last p (l ++ m) = last (last p l) m
  | _, [], _, _, k => ⟨k, rfl⟩
  | _, _ :: _, _, h, k => ⟨⟨h.1, (chain_join h.2 k).1⟩, (chain_join h.2 k).2⟩

theorem on_join {w p : Pt} {l m : List Pt} (h : On w p (l ++ m)) :
    On w p l ∨ On w (last p l) m := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

theorem route {A B C : Pt → Prop} (hA : Region A) (hB : Region B) (hC : Region C)
    (ab : ∃ w, A w ∧ B w) (bc : ∃ w, C w ∧ B w) {p q : Pt} (hp : A p) (hq : C q) :
    ∃ l, Chain p l ∧ last p l = q ∧ ∀ w, On w p l → A w ∨ B w ∨ C w := by
  obtain ⟨u, ua, ub⟩ := ab
  obtain ⟨v, vc, vb⟩ := bc
  obtain ⟨l, l1, l2, l3⟩ := hA p u hp ua
  obtain ⟨m, m1, m2, m3⟩ := hB u v ub vb
  obtain ⟨n, n1, n2, n3⟩ := hC v q vc hq
  subst l2
  subst m2
  have h1 := chain_join l1 m1
  rw [← h1.2] at n1 n2 n3
  have h2 := chain_join h1.1 n1
  refine ⟨_, h2.1, h2.2.trans n2, ?_⟩
  intro w hw
  rcases on_join hw with h | h
  · rcases on_join h with h | h
    · exact Or.inl (l3 w h)
    · exact Or.inr (Or.inl (m3 w h))
  · exact Or.inr (Or.inr (n3 w h))

/-- Five connected regions of a flat grid and ten connected links, one for every two regions.
Each link meets its two regions, and no other two of these fifteen sets have a common cell. This is
impossible. -/
theorem no_five (V : Fin 5 → Pt → Prop) (E : Fin 5 → Fin 5 → Pt → Prop)
    (some : ∀ i, ∃ w, V i w) (hV : ∀ i, Region (V i)) (hE : ∀ i j, i < j → Region (E i j))
    (low : ∀ i j, i < j → ∃ w, V i w ∧ E i j w) (high : ∀ i j, i < j → ∃ w, V j w ∧ E i j w)
    (vv : ∀ i j w, V i w → V j w → i = j)
    (ve : ∀ k i j w, i < j → V k w → E i j w → k = i ∨ k = j)
    (ee : ∀ i j k l w, i < j → k < l → E i j w → E k l w → i = k ∧ j = l) : False := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → Pt, ∀ i, V i (v i) := ⟨fun i => (some i).choose, fun i => (some i).choose_spec⟩
  have rt : ∀ i j, i < j → ∃ l, Chain (v i) l ∧ last (v i) l = v j ∧
      ∀ w, On w (v i) l → V i w ∨ E i j w ∨ V j w := fun i j h =>
    route (hV i) (hE i j h) (hV j) (low i j h) (high i j h) (hv i) (hv j)
  obtain ⟨r, hr⟩ : ∃ r : Fin 5 → Fin 5 → List Pt, ∀ i j, i < j → Chain (v i) (r i j) ∧
      last (v i) (r i j) = v j ∧ ∀ w, On w (v i) (r i j) → V i w ∨ E i j w ∨ V j w :=
    ⟨fun i j => if h : i < j then (rt i j h).choose else [], fun i j h => by
      simp only [h, dif_pos]; exact (rt i j h).choose_spec⟩
  have apart : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      cr (v i) (r i j) (v k) (r k l) = false := by
    intro i j k l h1 h2 n1 n2 n3 n4
    apply cr_none (hr i j h1).1 (hr k l h2).1
    intro w a b
    rcases (hr i j h1).2.2 w a with a | a | a <;> rcases (hr k l h2).2.2 w b with b | b | b
    · exact n1 (vv _ _ _ a b)
    · rcases ve _ _ _ _ h2 a b with e | e
      · exact n1 e
      · exact n2 e
    · exact n2 (vv _ _ _ a b)
    · rcases ve _ _ _ _ h1 b a with e | e
      · exact n1 e.symm
      · exact n3 e.symm
    · exact n1 (ee _ _ _ _ _ h1 h2 a b).1
    · rcases ve _ _ _ _ h1 b a with e | e
      · exact n2 e.symm
      · exact n4 e.symm
    · exact n3 (vv _ _ _ a b)
    · rcases ve _ _ _ _ h2 a b with e | e
      · exact n3 e
      · exact n4 e
    · exact n4 (vv _ _ _ a b)
  have four : ∀ a b c d : Fin 5, 0 < a → a < b → 0 < c → c < d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      xor (xor (cr (v 0) (r 0 a) (v 0) (r 0 c)) (cr (v 0) (r 0 a) (v 0) (r 0 d)))
        (xor (cr (v 0) (r 0 b) (v 0) (r 0 c)) (cr (v 0) (r 0 b) (v 0) (r 0 d))) = false := by
    intro a b c d a0 ab c0 cd n1 n2 n3 n4
    have b0 : 0 < b := Fin.lt_trans a0 ab
    have d0 : 0 < d := Fin.lt_trans c0 cd
    have hA := hr 0 a a0
    have hB := hr a b ab
    have hF := hr 0 b b0
    have hC := hr 0 c c0
    have hD := hr c d cd
    have hE' := hr 0 d d0
    have key := rounds (o := v 0) (u := v 0) (A := r 0 a) (B := r a b) (F := r 0 b)
      (C := r 0 c) (D := r c d) (E := r 0 d) hC.1 (by rw [hC.2.1]; exact hD.1) hE'.1
      (by rw [hC.2.1, hD.2.1, hE'.2.1]) hA.1 (by rw [hA.2.1]; exact hB.1) hF.1
      (by rw [hA.2.1, hB.2.1, hF.2.1])
    rw [hC.2.1, hA.2.1, apart 0 a c d a0 cd (Fin.ne_of_lt c0) (Fin.ne_of_lt d0) n1 n2,
      apart a b 0 c ab c0 (Ne.symm (Fin.ne_of_lt a0)) n1 (Ne.symm (Fin.ne_of_lt b0)) n3,
      apart a b c d ab cd n1 n2 n3 n4,
      apart a b 0 d ab d0 (Ne.symm (Fin.ne_of_lt a0)) n2 (Ne.symm (Fin.ne_of_lt b0)) n4,
      apart 0 b c d b0 cd (Fin.ne_of_lt c0) (Fin.ne_of_lt d0) n3 n4] at key
    revert key
    generalize cr (v 0) (r 0 a) (v 0) (r 0 c) = x1
    generalize cr (v 0) (r 0 a) (v 0) (r 0 d) = x2
    generalize cr (v 0) (r 0 b) (v 0) (r 0 c) = x3
    generalize cr (v 0) (r 0 b) (v 0) (r 0 d) = x4
    revert x1 x2 x3 x4
    decide
  have off : ∀ a b : Fin 5, 0 < a → 0 < b → a ≠ b → ¬ On (last (v 0) (r 0 a)) (v 0) (r 0 b) := by
    intro a b a0 b0 n h
    rw [(hr 0 a a0).2.1] at h
    rcases (hr 0 b b0).2.2 _ h with h | h | h
    · exact Fin.ne_of_lt a0 (vv _ _ _ h (hv a))
    · rcases ve _ _ _ _ b0 (hv a) h with e | e
      · exact Fin.ne_of_lt a0 e.symm
      · exact n e
    · exact n (vv _ _ _ (hv a) h)
  have two : ∀ a b : Fin 5, 0 < a → 0 < b → a ≠ b →
      xor (cr (v 0) (r 0 a) (v 0) (r 0 b)) (cr (v 0) (r 0 b) (v 0) (r 0 a)) =
        xor true (xor (starts (v 0) (v 0) (r 0 a)) (starts (v 0) (v 0) (r 0 b))) := by
    intro a b a0 b0 n
    apply both_walks (hr 0 a a0).1 (hr 0 b b0).1 (off a b a0 b0 n) (off b a b0 a0 (Ne.symm n))
    rw [(hr 0 a a0).2.1]
    intro e
    exact Fin.ne_of_lt a0 (vv 0 a (v 0) (hv 0) (e ▸ hv a))
  have f1 := four 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := four 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f3 := four 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t1 := two 2 3 (by decide) (by decide) (by decide)
  have t2 := two 2 4 (by decide) (by decide) (by decide)
  have t3 := two 3 4 (by decide) (by decide) (by decide)
  have fin : ∀ m12 m13 m14 m23 m24 m32 m34 m42 m43 : Bool,
      xor (xor m13 m14) (xor m23 m24) = false → xor (xor m12 m14) (xor m32 m34) = false →
      xor (xor m12 m13) (xor m42 m43) = false →
      xor (xor (xor m23 m32) (xor m24 m42)) (xor m34 m43) = false := by decide
  have f := fin _ _ _ _ _ _ _ _ _ f1 f2 f3
  rw [t1, t2, t3] at f
  revert f
  generalize starts (v 0) (v 0) (r 0 2) = x1
  generalize starts (v 0) (v 0) (r 0 3) = x2
  generalize starts (v 0) (v 0) (r 0 4) = x3
  revert x1 x2 x3
  decide

end FiveRegions
