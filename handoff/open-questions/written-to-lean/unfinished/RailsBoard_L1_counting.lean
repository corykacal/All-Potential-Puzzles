-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import P4
namespace RailsBoard
open PairGates (Machine Slide)
open StepGraphs (Play Path Tree Graph Place Reading)

/-! ## Counting with lists -/

section
variable {X Y : Type}
open Classical

/-- The product `1 * 2 * ... * n`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The sum of `w` over a list. -/
def total (w : X → Nat) : List X → Nat
  | [] => 0
  | x :: l => w x + total w l

theorem total_append (w : X → Nat) (l m : List X) : total w (l ++ m) = total w l + total w m := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    show w x + total w (l ++ m) = w x + total w l + total w m
    omega

theorem total_map (w : Y → Nat) (g : X → Y) (l : List X) :
    total w (l.map g) = total (fun x => w (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map, total, ih]

theorem total_mul (w : X → Nat) (c : Nat) (l : List X) :
    total (fun x => c * w x) l = c * total w l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih, Nat.mul_add]

theorem total_le (w : X → Nat) (c : Nat) (l : List X) (h : ∀ x ∈ l, w x ≤ c) :
    total w l ≤ l.length * c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := h x (List.mem_cons_self _ _)
    have b := ih fun y k => h y (List.mem_cons_of_mem _ k)
    simp only [total, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem total_split (w : X → Nat) (P : X → Prop) (l : List X) :
    total w l = total w (l.filter fun x => decide (P x)) +
      total w (l.filter fun x => decide (¬ P x)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h)]
      simp only [total, ih]; omega
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h)]
      simp only [total, ih]; omega

theorem length_split (P : X → Prop) (l : List X) :
    l.length = (l.filter fun x => decide (P x)).length +
      (l.filter fun x => decide (¬ P x)).length := by
  have h : ∀ l : List X, total (fun _ => 1) l = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [total, ih, List.length_cons]; omega
  rw [← h, ← h, ← h]
  exact total_split _ P l

theorem total_filter_filter (w : X → Nat) (P Q : X → Bool) (l : List X) :
    total w ((l.filter P).filter Q) ≤ total w (l.filter Q) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    by_cases p : P x
    · rw [List.filter_cons_of_pos p]
      by_cases q : Q x
      · rw [List.filter_cons_of_pos q, List.filter_cons_of_pos q]
        exact Nat.add_le_add_left ih _
      · rw [List.filter_cons_of_neg q, List.filter_cons_of_neg q]; exact ih
    · rw [List.filter_cons_of_neg p]
      by_cases q : Q x
      · rw [List.filter_cons_of_pos q]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · rw [List.filter_cons_of_neg q]; exact ih

/-- If a list falls into classes with names in `T` and no class weighs more than `W`, then the list
    weighs at most `|T| * W`. -/
theorem by_class (w : X → Nat) (code : X → Y) (W : Nat) :
    ∀ (T : List Y) (l : List X), (∀ x ∈ l, code x ∈ T) →
      (∀ c, total w (l.filter fun x => decide (code x = c)) ≤ W) → total w l ≤ T.length * W := by
  intro T
  induction T with
  | nil =>
    intro l h _
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l => exact absurd (h x (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | cons c T ih =>
    intro l h k
    have rest := ih (l.filter fun x => decide (¬ code x = c)) ?_ ?_
    · rw [total_split w (fun x => code x = c) l, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := k c
      omega
    · intro x hx
      obtain ⟨a, b⟩ := List.mem_filter.mp hx
      have b : ¬ code x = c := by simpa using b
      exact (List.mem_cons.mp (h x a)).resolve_left b
    · intro d
      refine Nat.le_trans ?_ (k d)
      exact total_filter_filter _ _ _ l

theorem mem_erase_ne {x y : X} {l : List X} (h : x ∈ l) (ne : x ≠ y) : x ∈ l.erase y :=
  (List.mem_erase_of_ne ne).mpr h

/-- An injection from a list without repetitions does not lead to a shorter list. -/
theorem inject (g : X → Y) : ∀ (l : List X) (m : List Y), l.Nodup → (∀ x ∈ l, g x ∈ m) →
    (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons x l ih =>
    intro m nd into inj
    obtain ⟨a, b⟩ := List.nodup_cons.mp nd
    have hx := into x (List.mem_cons_self _ _)
    have := ih (m.erase (g x)) b
      (fun y hy => mem_erase_ne (into y (List.mem_cons_of_mem _ hy)) fun e =>
        a (inj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) e ▸ hy))
      (fun y hy z hz => inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem nodup_map {g : X → Y} {l : List X} (h : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun k => ?_, ih b fun y hy z hz =>
      inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp k
    exact a (inj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self _ _) e ▸ hy)

theorem nodup_append {l m : List X} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ x ∈ l, x ∉ m) :
    (l ++ m).Nodup := by
  induction l with
  | nil => exact hm
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨fun k => ?_, ih b fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    exact (List.mem_append.mp k).elim a (h x (List.mem_cons_self _ _))

theorem nodup_bind {g : X → List Y} {l : List X} (h : l.Nodup) (each : ∀ x ∈ l, (g x).Nodup)
    (apart : ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ g x → z ∈ g y → x = y) : (l.bind g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.mp h
    rw [List.bind_cons]
    refine nodup_append (each x (List.mem_cons_self _ _)) (ih b
      (fun y hy => each y (List.mem_cons_of_mem _ hy)) fun y hy z hz =>
      apart y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)) fun z hz k => ?_
    obtain ⟨y, hy, hz'⟩ := List.mem_bind.mp k
    exact a (apart x (List.mem_cons_self _ _) y (List.mem_cons_of_mem _ hy) z hz hz' ▸ hy)

theorem length_bind (g : X → List Y) (c : Nat) (l : List X) (h : ∀ x ∈ l, (g x).length = c) :
    (l.bind g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.bind_cons, List.length_append, h x (List.mem_cons_self _ _),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

/-! ### Lists of bits -/

/-- All lists of `k` bits. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (cube k).map (true :: ·) ++ (cube k).map (false :: ·)

/-- The number of ones. -/
def ones : List Bool → Nat
  | [] => 0
  | true :: l => ones l + 1
  | false :: l => ones l

theorem cube_length (k : Nat) : (cube k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cube, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem mem_cube {k : Nat} : ∀ {b : List Bool}, b ∈ cube k ↔ b.length = k := by
  induction k with
  | zero => intro b; simp [cube, List.length_eq_zero]
  | succ k ih =>
    intro b
    simp only [cube, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨c, h, rfl⟩ | ⟨c, h, rfl⟩) <;> simp [ih.mp h]
    · intro h
      cases b with
      | nil => simp at h
      | cons x b =>
        have k := ih.mpr (Nat.succ.inj h)
        cases x
        · exact Or.inr ⟨b, k, rfl⟩
        · exact Or.inl ⟨b, k, rfl⟩

theorem cube_nodup (k : Nat) : (cube k).Nodup := by
  induction k with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil _, List.nodup_nil⟩
  | succ k ih =>
    refine nodup_append (nodup_map ih fun x _ y _ e => (List.cons.inj e).2)
      (nodup_map ih fun x _ y _ e => (List.cons.inj e).2) fun z h k => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, _, e⟩ := List.mem_map.mp k
    exact Bool.noConfusion (List.cons.inj e).1

theorem ones_le (b : List Bool) : ones b ≤ b.length := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons x b ih => cases x <;> simp only [ones, List.length_cons] <;> omega

/-- The weights `8 ^ (number of zeros)` of all lists of `k` bits add up to `9 ^ k`. -/
theorem cube_total (k : Nat) : total (fun b => 8 ^ (k - ones b)) (cube k) = 9 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have zero : ∀ l : List (List Bool), (∀ b ∈ l, b.length = k) →
        total (fun b => 8 ^ (k + 1 - ones (false :: b))) l =
          8 * total (fun b => 8 ^ (k - ones b)) l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b l ih =>
        intro h
        have e := ones_le b
        rw [h b (List.mem_cons_self _ _)] at e
        simp only [total, ih fun c hc => h c (List.mem_cons_of_mem _ hc), Nat.mul_add]
        rw [show k + 1 - ones (false :: b) = k - ones b + 1 by simp only [ones]; omega,
          Nat.pow_succ]
        omega
    have one : total (fun b => 8 ^ (k + 1 - ones (true :: b))) (cube k) =
        total (fun b => 8 ^ (k - ones b)) (cube k) := by
      congr 1; funext b
      rw [show k + 1 - ones (true :: b) = k - ones b by simp only [ones]; omega]
    rw [cube, total_append, total_map, total_map, one, zero _ fun b h => mem_cube.mp h, ih,
      Nat.pow_succ]
    omega

/-! ### Arrangements -/

/-- The lists of `k` different entries of `l`. -/
noncomputable def arrange : Nat → List X → List (List X)
  | 0, _ => [[]]
  | k + 1, l => l.bind fun x => (arrange k (l.erase x)).map (x :: ·)

theorem arrange_length : ∀ (k : Nat) (l : List X), l.length = k →
    (arrange k l).length = factorial k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro l h
    rw [arrange, length_bind _ (factorial k), h, factorial]
    intro x hx
    rw [List.length_map, ih]
    rw [List.length_erase_of_mem hx, h]; rfl

theorem mem_arrange : ∀ (k : Nat) (l m : List X), m.Nodup → m.length = k → (∀ x ∈ m, x ∈ l) →
    m ∈ arrange k l := by
  intro k
  induction k with
  | zero =>
    intro l m _ h _
    rw [List.length_eq_zero.mp h]; exact List.mem_cons_self _ _
  | succ k ih =>
    intro l m nd h sub
    cases m with
    | nil => simp at h
    | cons x m =>
      obtain ⟨a, b⟩ := List.nodup_cons.mp nd
      rw [arrange]
      refine List.mem_bind.mpr ⟨x, sub x (List.mem_cons_self _ _), List.mem_map.mpr ⟨m, ?_, rfl⟩⟩
      exact ih _ m b (Nat.succ.inj h) fun y hy =>
        mem_erase_ne (sub y (List.mem_cons_of_mem _ hy)) fun e => a (e ▸ hy)

/-- The numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_length (n : Nat) : (fins n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fins, List.length_cons, List.length_map, ih]

theorem mem_fins : ∀ {n : Nat} (i : Fin n), i ∈ fins n := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro ⟨i, h⟩
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ i =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, ih _, rfl⟩)

theorem fins_nodup (n : Nat) : (fins n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map ih fun x _ y _ e => Fin.succ_inj.mp e⟩
    obtain ⟨y, _, e⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero _ e

end
end RailsBoard
