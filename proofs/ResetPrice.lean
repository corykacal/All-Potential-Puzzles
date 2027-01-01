import Init

/-!
Splitting reduced words at a reset opening. The two original openings are
represented by Bool, the new one by none. A run can have either parity.

The pricing premise is the additive formula in the definition of bill.
Clear denominators locally on any word being compared. For amplification
only one run price in each device and their common overheads are needed.
The last section proves the reset estimate on a single coordinate. Applying
it across coordinates, optimizing the independent runs, and constructing
both original openings are separate mathematical steps.
-/

namespace ResetPrice

abbrev Run := List Bool
abbrev Word := List (Option Bool)

def Reduced {α : Type} : List α → Prop
  | [] => True
  | a :: w => w.head? ≠ some a ∧ Reduced w

def Valid (b : Run) := b ≠ [] ∧ Reduced b

def firstRun : Word → Run
  | [] | none :: _ => []
  | some a :: w => a :: firstRun w

def pushRun (b : Run) (bs : List Run) := if b = [] then bs else b :: bs

def laterRuns : Word → List Run
  | [] => []
  | none :: w => pushRun (firstRun w) (laterRuns w)
  | some _ :: w => laterRuns w

def runs (w : Word) := pushRun (firstRun w) (laterRuns w)

private theorem first_reduced (w : Word) (h : Reduced w) : Reduced (firstRun w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | none => trivial
    | some a =>
      obtain ⟨hne, hw⟩ := h
      refine ⟨?_, ih hw⟩
      match w with
      | [] | none :: _ => simp [firstRun]
      | some b :: _ => simpa [firstRun] using hne

theorem valid_runs (w : Word) (h : Reduced w) : ∀ b ∈ runs w, Valid b := by
  have aux : ∀ b ∈ laterRuns w, Valid b := by
    induction w with
    | nil => simp [laterRuns]
    | cons a w ih =>
      have hw := h.2
      specialize ih hw
      cases a with
      | some a => exact ih
      | none =>
        simp only [laterRuns, pushRun]
        split
        · exact ih
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hm
          · exact ⟨by assumption, first_reduced w hw⟩
          · exact ih b hm
  unfold runs pushRun
  split
  · exact aux
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact ⟨by assumption, first_reduced w h⟩
    · exact aux b hm

def subtotal (p : Run → Nat) : List Run → Nat
  | [] => 0
  | b :: bs => p b + subtotal p bs

def bill (p : Run → Nat) (extra : Word → Nat) (w : Word) :=
  extra w + subtotal p (runs w)

variable {p q : Run → Nat}

theorem bill_le (extra : Word → Nat) {w : Word} (hw : Reduced w)
    (h : ∀ b ∈ runs w, Valid b → p b ≤ q b) :
    bill p extra w ≤ bill q extra w := by
  have hle : ∀ b ∈ runs w, p b ≤ q b := fun b hb => h b hb (valid_runs w hw b hb)
  apply Nat.add_le_add_left
  revert hle
  generalize runs w = bs
  induction bs with
  | nil => intro; exact Nat.le_refl _
  | cons b bs ih =>
    intro hle
    exact Nat.add_le_add (hle b (by simp)) (ih (fun x hx => hle x (by simp [hx])))

theorem bill_eq (extra : Word → Nat) {w : Word} (hw : Reduced w)
    (h : ∀ b ∈ runs w, Valid b → p b = q b) :
    bill p extra w = bill q extra w := by
  exact Nat.le_antisymm (bill_le extra hw (fun b hb v => Nat.le_of_eq (h b hb v)))
    (bill_le extra hw (fun b hb v => Nat.le_of_eq (h b hb v).symm))

/-- The index is the number of resets, one less than the number of copies. -/
def copies (b : Run) : Nat → Word
  | 0 => b.map some
  | n+1 => b.map some ++ none :: copies b n

private theorem not_reset {b : Run} (hb : b ≠ []) (n : Nat) :
    (copies b n).head? ≠ some none := by
  cases b with
  | nil => contradiction
  | cons => cases n <;> simp [copies]

private theorem prepend {b : Run} (hb : Reduced b) {w : Word}
    (hw : Reduced w) (hn : w.head? = some none ∨ w = []) :
    Reduced (b.map some ++ w) := by
  induction b with
  | nil => exact hw
  | cons a b ih =>
    obtain ⟨hne, hr⟩ := hb
    refine ⟨?_, ih hr⟩
    cases b with
    | nil => rcases hn with he | he <;> simp [he]
    | cons => simpa using hne

theorem copies_reduced {b : Run} (hb : Valid b) (n : Nat) : Reduced (copies b n) := by
  induction n with
  | zero =>
    have h := prepend hb.2 (w := []) (by trivial) (Or.inr rfl)
    simpa [copies] using h
  | succ n ih =>
    exact prepend hb.2 (w := none :: copies b n)
      ⟨not_reset hb.1 n, ih⟩ (Or.inl rfl)

private theorem split_after (b : Run) (w : Word) :
    firstRun (b.map some ++ w) = b ++ firstRun w ∧
    laterRuns (b.map some ++ w) = laterRuns w := by
  induction b with
  | nil => simp
  | cons a b ih => simp [firstRun, laterRuns, ih.1, ih.2]

theorem copies_runs {b : Run} (hb : b ≠ []) (n : Nat) :
    runs (copies b n) = List.replicate (n+1) b := by
  induction n with
  | zero =>
    have h := split_after b []
    simp only [List.append_nil, firstRun, laterRuns] at h
    simp [runs, copies, h.1, h.2, pushRun, hb, List.replicate]
  | succ n ih =>
    have h := split_after b (none :: copies b n)
    rw [copies, runs, h.1, h.2]
    change pushRun (b ++ []) (runs (copies b n)) = _
    rw [ih, List.append_nil]
    simp [pushRun, hb, List.replicate]

theorem copies_bill {b : Run} (hb : b ≠ []) (p : Run → Nat) (extra : Word → Nat)
    (n : Nat) : bill p extra (copies b n) = extra (copies b n) + (n+1) * p b := by
  have aux (k : Nat) : subtotal p (List.replicate k b) = k * p b := by
    induction k with
    | zero => simp [subtotal, List.replicate]
    | succ k ih => simp [subtotal, List.replicate, ih, Nat.succ_mul, Nat.add_comm]
  rw [bill, copies_runs hb, aux]

theorem copies_length (b : Run) (n : Nat) :
    (copies b n).length + 1 = (n+1) * (b.length+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
    omega

/-- An even number of copies gives an odd route for either run parity. -/
theorem copies_odd (b : Run) (k : Nat) :
    ∃ j, (copies b (2*k+1)).length = 2*j+1 := by
  have h := copies_length b (2*k+1)
  rw [show 2*k+1+1 = 2*(k+1) by omega, Nat.mul_assoc] at h
  exact ⟨(k+1)*(b.length+1)-1, by omega⟩

theorem unbounded_gap (extra : Word → Nat) {b : Run} (hb : Valid b)
    (hlt : p b < q b) (k : Nat) :
    ∃ w : Word, Reduced w ∧ (∃ j, w.length = 2*j+1) ∧
      bill p extra w + k < bill q extra w := by
  refine ⟨copies b (2*k+1), copies_reduced hb _, copies_odd b k, ?_⟩
  rw [copies_bill hb.1, copies_bill hb.1]
  have h := Nat.mul_le_mul_left (2*k+1+1) (show p b + 1 ≤ q b from hlt)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-! Each coordinate can be studied separately. Travel includes the initial
setting x and a final return to zero. On translating the old openings by a,
any reset pose from [0,a] projects to zero under natural subtraction of a.
A route through at least one old opening must pay for the low interval in
both directions, and taking the upper corner of every reset attains the bound.
-/

def distance (x y : Nat) := x - y + (y - x)

def travel (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => distance x y + travel y ys

theorem split_zero (x : Nat) (u v : List Nat) :
    travel x (u ++ 0 :: v) = travel x u + travel 0 v := by
  induction u generalizing x with
  | nil => simp [travel, distance]
  | cons y u ih => simp [travel, ih, Nat.add_assoc]

theorem layers (a x : Nat) (w : List Nat) :
    travel x w = travel (x-a) (w.map (fun y => y-a)) +
      travel (min x a) (w.map (fun y => min y a)) := by
  induction w generalizing x with
  | nil => simp only [travel, List.map_nil]; omega
  | cons y w ih =>
    simp only [List.map_cons, travel, distance]
    have h := ih y
    omega

private theorem return_bound (x : Nat) (w : List Nat) : x ≤ travel x w := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons y w ih =>
    have h := ih y
    simp only [travel, distance]
    omega

private theorem visit_bound (x z : Nat) (w : List Nat) (hz : z ∈ w) :
    2*z ≤ x + travel x w := by
  induction w generalizing x with
  | nil => simp at hz
  | cons y w ih =>
    simp only [travel, distance]
    rcases List.mem_cons.mp hz with rfl | h
    · have hr := return_bound z w
      omega
    · have hr := ih y h
      omega

theorem reset_lower {a z : Nat} {w : List Nat} (hz : z ∈ w) (ha : a ≤ z) :
    travel 0 (w.map (fun y => y-a)) + 2*a ≤ travel 0 w := by
  have hm : a ∈ w.map (fun y => min y a) := List.mem_map.mpr ⟨z, hz, by omega⟩
  have hl := visit_bound 0 a _ hm
  have h := layers a 0 w
  simp at h
  omega

private theorem shift (a x : Nat) (w : List Nat) :
    travel (x+a) (w.map (fun y => y+a)) = travel x w + a := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    simp only [List.map_cons, travel, distance, ih]
    omega

theorem reset_attained (a : Nat) {w : List Nat} (hw : w ≠ []) :
    travel 0 (w.map (fun y => y+a)) = travel 0 w + 2*a := by
  cases w with
  | nil => contradiction
  | cons y w =>
    simp only [List.map_cons, travel, distance, shift]
    omega

end ResetPrice
