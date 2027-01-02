-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ThreeRooms
open StepGraphs

/-! ## Presented groups -/

/-- A letter is a generator `(i, true)` or its inverse `(i, false)`. -/
abbrev Letter (n : Nat) := Fin n × Bool

section Words
variable {n : Nat} {H : Type} [Grp H]

/-- The value of a letter when generator `i` has the value `u i`. -/
def letter (u : Fin n → H) (a : Letter n) : H := if a.2 = true then u a.1 else (u a.1)⁻¹

/-- The value of a word. -/
def eval (u : Fin n → H) : List (Letter n) → H
  | [] => 1
  | a :: w => letter u a * eval u w

theorem eval_append (u : Fin n → H) (w z : List (Letter n)) : eval u (w ++ z) = eval u w * eval u z := by
  induction w with
  | nil => exact (Grp.one_mul _).symm
  | cons a w ih => show _ * eval u (w ++ z) = _ * _ * _; rw [ih, Grp.mul_assoc]

/-- Two words are the same in the presented group when one changes into the other by inserting and
deleting relators and letters next to their inverses. -/
inductive Same (R : List (List (Letter n))) : List (Letter n) → List (Letter n) → Prop
  | refl (w) : Same R w w
  | symm {w z} : Same R w z → Same R z w
  | trans {w z y} : Same R w z → Same R z y → Same R w y
  | cancel (w i s z) : Same R (w ++ (i, s) :: (i, !s) :: z) (w ++ z)
  | relator (w z) {r} : r ∈ R → Same R (w ++ (r ++ z)) (w ++ z)

variable {R : List (List (Letter n))}

theorem Same.left {w z : List (Letter n)} (y : List (Letter n)) (h : Same R w z) : Same R (y ++ w) (y ++ z) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z => simpa only [List.append_assoc] using Same.cancel (R := R) (y ++ w) i s z
  | relator w z h => simpa only [List.append_assoc] using Same.relator (y ++ w) z h

theorem Same.right {w z : List (Letter n)} (y : List (Letter n)) (h : Same R w z) : Same R (w ++ y) (z ++ y) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z => rw [List.append_assoc, List.append_assoc]; exact .cancel w i s (z ++ y)
  | relator w z h => rw [List.append_assoc, List.append_assoc, List.append_assoc]; exact .relator w (z ++ y) h

/-- The inverse word. -/
def invWord : List (Letter n) → List (Letter n)
  | [] => []
  | (i, s) :: w => invWord w ++ [(i, !s)]

theorem inv_right (w : List (Letter n)) : Same R (w ++ invWord w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have h := ((ih.right [(i, !s)]).left [(i, s)]).trans (.cancel [] i s [])
    simpa only [invWord, List.cons_append, List.nil_append, List.append_assoc] using h

theorem inv_left (w : List (Letter n)) : Same R (invWord w ++ w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have h := (Same.cancel (R := R) (invWord w) i (!s) w).trans ih
    simpa only [invWord, Bool.not_not, List.append_assoc, List.cons_append, List.nil_append] using h

instance sameSetoid (n : Nat) (R : List (List (Letter n))) : Setoid (List (Letter n)) :=
  ⟨Same R, .refl, .symm, .trans⟩

/-- The group with `n` generators and the relators in the list `R`. -/
def Presented (n : Nat) (R : List (List (Letter n))) : Type := Quotient (sameSetoid n R)

/-- The element that a word spells. -/
def spell (R : List (List (Letter n))) (w : List (Letter n)) : Presented n R := Quotient.mk (sameSetoid n R) w

theorem spell_eq {w z : List (Letter n)} : spell R w = spell R z ↔ Same R w z :=
  ⟨fun h => Quotient.exact (s := sameSetoid n R) h, fun h => Quotient.sound (s := sameSetoid n R) h⟩

@[elab_as_elim]
theorem spelled {C : Presented n R → Prop} (a : Presented n R) (h : ∀ w, C (spell R w)) : C a :=
  Quotient.ind (s := sameSetoid n R) h a

instance : Grp (Presented n R) where
  mul := Quotient.lift₂ (s₁ := sameSetoid n R) (s₂ := sameSetoid n R) (fun w z => spell R (w ++ z))
    (fun _ b c _ h k => spell_eq.2 ((h.right b).trans (k.left c)))
  one := spell R []
  inv := Quotient.lift (s := sameSetoid n R) (fun w => spell R (invWord w)) (fun w z h => by
    have h : Same R w z := h
    have s1 := (inv_right (R := R) z).left (invWord w)
    have s2 := (h.right (invWord z)).left (invWord w)
    have s3 := (inv_left (R := R) w).right (invWord z)
    rw [List.append_nil] at s1
    rw [List.append_assoc] at s3
    exact spell_eq.2 ((s1.symm.trans s2.symm).trans s3))
  mul_assoc' := by
    intro a b c
    induction a using spelled with | h w =>
    induction b using spelled with | h z =>
    induction c using spelled with | h y =>
    show spell R ((w ++ z) ++ y) = spell R (w ++ (z ++ y))
    rw [List.append_assoc]
  one_mul' := by
    intro a
    induction a using spelled with | h w => rfl
  mul_one' := by
    intro a
    induction a using spelled with | h w =>
    show spell R (w ++ []) = spell R w
    rw [List.append_nil]
  inv_mul' := by
    intro a
    induction a using spelled with | h w => exact spell_eq.2 (inv_left w)
  mul_inv' := by
    intro a
    induction a using spelled with | h w => exact spell_eq.2 (inv_right w)

/-- The generators as elements of the presented group. -/
def gen (R : List (List (Letter n))) (i : Fin n) : Presented n R := spell R [(i, true)]

theorem letter_gen (a : Letter n) : letter (gen R) a = spell R [a] := by
  obtain ⟨i, s⟩ := a
  cases s <;> rfl

theorem eval_gen (w : List (Letter n)) : eval (gen R) w = spell R w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show letter (gen R) a * eval (gen R) w = _
    rw [ih, letter_gen]; rfl

theorem relator_one {r : List (Letter n)} (h : r ∈ R) : spell R r = 1 := by
  have e : Same R r [] := by simpa only [List.append_nil, List.nil_append] using Same.relator (R := R) [] [] h
  exact spell_eq.2 e

theorem eval_same {u : Fin n → H} (h : ∀ r, r ∈ R → eval u r = 1) {w z : List (Letter n)} (s : Same R w z) :
    eval u w = eval u z := by
  induction s with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel w i s z =>
    rw [eval_append, eval_append]
    show _ * (letter u (i, s) * (letter u (i, !s) * _)) = _
    cases s
    · show _ * ((u i)⁻¹ * (u i * _)) = _; grp
    · show _ * (u i * ((u i)⁻¹ * _)) = _; grp
  | relator w z k => rw [eval_append, eval_append, eval_append, h _ k, Grp.one_mul]

/-- Values of the generators that satisfy the relators give a map of groups. -/
def extend (u : Fin n → H) (h : ∀ r, r ∈ R → eval u r = 1) : Presented n R → H :=
  Quotient.lift (s := sameSetoid n R) (eval u) (fun _ _ s => eval_same h s)

end Words

/-! ## Rooms and pages for a presentation

Generator `i` gets the rooms `2 i` and `2 i + 1`. Every letter of a relator gets a room of its
own. A page around two rooms makes their values inverse to each other. Such pages tie the two rooms
of a generator, and tie the room of each letter to one of them. One more page for each relator
goes around the rooms of its letters. -/

section Rooms
variable {n : Nat} {H : Type} [Grp H]

/-- The page around the rooms `a` and `b`. -/
def pair (a b : Nat) : Nat → Bool := fun p => decide (p = a ∨ p = b)

/-- The page around `l` rooms from room `k` on. -/
def block (k l : Nat) : Nat → Bool := fun p => decide (k ≤ p ∧ p < k + l)

/-- The pages that tie the two rooms of every generator. -/
def mates (n : Nat) : List (Nat → Bool) := (List.range n).map fun i => pair (2*i) (2*i+1)

/-- The pages that tie the rooms of the letters, which start at room `k`. -/
def links : Nat → List (Letter n) → List (Nat → Bool)
  | _, [] => []
  | k, a :: w => pair (2*a.1.val + (if a.2 = true then 1 else 0)) k :: links (k+1) w

/-- The pages of the relators. -/
def blocks : Nat → List (List (Letter n)) → List (Nat → Bool)
  | _, [] => []
  | k, r :: R => block k r.length :: blocks (k + r.length) R

/-- The number of rooms. -/
def rooms (n : Nat) (R : List (List (Letter n))) : Nat := 2*n + R.join.length

/-- All pages. -/
def pages (n : Nat) (R : List (List (Letter n))) : List (Nat → Bool) :=
  mates n ++ (links (2*n) R.join ++ blocks (2*n) R)

theorem prodTo_flat (w : Nat → H) {S : Nat → Bool} (k : Nat) : ∀ l, (∀ p, k ≤ p → p < k + l → ¬ S p = true) →
    prodTo w S (k + l) = prodTo w S k := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro h
    show prodTo w S ((k + l) + 1) = _
    rw [prodTo_skip w (h (k+l) (by omega) (by omega)), ih fun p a b => h p a (by omega)]

theorem prodTo_pair (w : Nat → H) {a b N : Nat} (h : a < b) (k : b < N) : prodTo w (pair a b) N = w a * w b := by
  have no : ∀ {p}, p ≠ a → p ≠ b → ¬ pair a b p = true := by
    intro p h1 h2 h; simp only [pair, decide_eq_true_eq] at h; omega
  have ya : pair a b a = true := decide_eq_true (.inl rfl)
  have yb : pair a b b = true := decide_eq_true (.inr rfl)
  have h0 : prodTo w (pair a b) a = 1 := by
    have := prodTo_flat w (S := pair a b) 0 a fun p _ q => no (by omega) (by omega)
    rwa [Nat.zero_add] at this
  obtain ⟨c, rfl⟩ : ∃ c, b = (a + 1) + c := ⟨b - (a+1), by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = ((a + 1) + c + 1) + d := ⟨N - ((a+1)+c+1), by omega⟩
  rw [prodTo_flat w _ d fun p _ _ => no (by omega) (by omega), prodTo_take w yb,
    prodTo_flat w _ c fun p _ _ => no (by omega) (by omega), prodTo_take w ya, h0, Grp.one_mul]

/-- The rooms from `k` on carry the values of the letters of the word. -/
def Reads (u : Fin n → H) (w : Nat → H) : Nat → List (Letter n) → Prop
  | _, [] => True
  | k, a :: z => w k = letter u a ∧ Reads u w (k+1) z

theorem reads_append {u : Fin n → H} {w : Nat → H} : ∀ (z y : List (Letter n)) (k : Nat),
    Reads u w k (z ++ y) ↔ Reads u w k z ∧ Reads u w (k + z.length) y
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | a :: z, y, k => by
    have e : k + (a :: z).length = (k + 1) + z.length := by simp only [List.length_cons]; omega
    rw [e]
    show (_ ∧ Reads u w (k+1) (z ++ y)) ↔ (_ ∧ _) ∧ _
    rw [reads_append z y (k+1), and_assoc]

theorem prodTo_reads {u : Fin n → H} {w : Nat → H} {S : Nat → Bool} : ∀ (r : List (Letter n)) (k : Nat),
    Reads u w k r → (∀ p, k ≤ p → p < k + r.length → S p = true) → prodTo w S (k + r.length) = prodTo w S k * eval u r
  | [], k, _, _ => (Grp.mul_one _).symm
  | a :: r, k, h, s => by
    have e : k + (a :: r).length = (k + 1) + r.length := by simp only [List.length_cons]; omega
    rw [e] at s ⊢
    rw [prodTo_reads r (k+1) h.2 (fun p a b => s p (by omega) b), prodTo_take w (s k (by omega) (by omega)), h.1,
      Grp.mul_assoc]
    rfl

theorem prodTo_block {u : Fin n → H} {w : Nat → H} {r : List (Letter n)} {k N : Nat} (h : Reads u w k r)
    (b : k + r.length ≤ N) : prodTo w (block k r.length) N = eval u r := by
  have no : ∀ {p}, ¬ (k ≤ p ∧ p < k + r.length) → ¬ block k r.length p = true := by
    intro p h1 h; simp only [block, decide_eq_true_eq] at h; exact h1 h
  have h0 : prodTo w (block k r.length) k = 1 := by
    have := prodTo_flat w (S := block k r.length) 0 k fun p _ q => no (by omega)
    rwa [Nat.zero_add] at this
  obtain ⟨d, rfl⟩ : ∃ d, N = (k + r.length) + d := ⟨N - (k + r.length), by omega⟩
  rw [prodTo_flat w _ d fun p _ _ => no (by omega), prodTo_reads r k h, h0, Grp.one_mul]
  intro p a b; simp only [block, decide_eq_true_eq]; exact ⟨a, b⟩

theorem mates_iff {w : Nat → H} {N : Nat} (b : 2*n ≤ N) : (∀ P, P ∈ mates n → prodTo w P N = 1) ↔
    ∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹ := by
  have key : ∀ i, i < n → (prodTo w (pair (2*i) (2*i+1)) N = 1 ↔ w (2*i+1) = (w (2*i))⁻¹) := by
    intro i hi
    rw [prodTo_pair w (by omega) (by omega)]
    exact ⟨Grp.eq_inv, fun h => by rw [h]; grp⟩
  constructor
  · intro h i hi
    exact (key i hi).1 (h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  · intro h P hP
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
    exact (key i (List.mem_range.1 hi)).2 (h i (List.mem_range.1 hi))

theorem links_iff {w : Nat → H} {N : Nat} (mate : ∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹) :
    ∀ (z : List (Letter n)) (k : Nat), 2*n ≤ k → k + z.length ≤ N →
      ((∀ P, P ∈ links k z → prodTo w P N = 1) ↔ Reads (fun i => w (2*i.val)) w k z)
  | [], _, _, _ => ⟨fun _ => trivial, fun _ P hP => absurd hP (List.not_mem_nil P)⟩
  | (i, s) :: z, k, a, b => by
    have b' : (k + 1) + z.length ≤ N := by simp only [List.length_cons] at b; omega
    have hi := i.isLt
    have head : prodTo w (pair (2*i.val + (if s = true then 1 else 0)) k) N = 1 ↔
        w k = letter (fun i : Fin n => w (2*i.val)) (i, s) := by
      cases s with
      | true =>
        show prodTo w (pair (2*i.val + 1) k) N = 1 ↔ w k = w (2*i.val)
        rw [prodTo_pair w (by omega) (by omega), mate i.val hi]
        constructor
        · intro h; rw [Grp.eq_inv h]; grp
        · intro h; rw [h]; grp
      | false =>
        show prodTo w (pair (2*i.val) k) N = 1 ↔ w k = (w (2*i.val))⁻¹
        rw [prodTo_pair w (by omega) (by omega)]
        exact ⟨Grp.eq_inv, fun h => by rw [h]; grp⟩
    have tail := links_iff mate z (k+1) (by omega) b'
    constructor
    · intro h
      exact ⟨head.1 (h _ (.head _)), tail.1 fun P hP => h P (.tail _ hP)⟩
    · rintro ⟨h1, h2⟩ P hP
      rcases List.mem_cons.1 hP with e | e
      · subst e; exact head.2 h1
      · exact tail.2 h2 P e

theorem blocks_iff {u : Fin n → H} {w : Nat → H} {N : Nat} : ∀ (R : List (List (Letter n))) (k : Nat),
    Reads u w k R.join → k + R.join.length ≤ N →
      ((∀ P, P ∈ blocks k R → prodTo w P N = 1) ↔ ∀ r, r ∈ R → eval u r = 1)
  | [], _, _, _ => ⟨fun _ r h => absurd h (List.not_mem_nil r), fun _ P h => absurd h (List.not_mem_nil P)⟩
  | r :: R, k, h, b => by
    have h : Reads u w k (r ++ R.join) := h
    have b : k + (r ++ R.join).length ≤ N := b
    rw [reads_append] at h
    rw [List.length_append] at b
    have head := prodTo_block (N := N) h.1 (by omega)
    have tail := blocks_iff (N := N) R (k + r.length) h.2 (by omega)
    constructor
    · intro t q hq
      rcases List.mem_cons.1 hq with e | e
      · subst e; rw [← head]; exact t _ (.head _)
      · exact tail.1 (fun P hP => t P (.tail _ hP)) q e
    · intro t P hP
      rcases List.mem_cons.1 hP with e | e
      · subst e; exact head.trans (t _ (.head _))
      · exact tail.2 (fun q hq => t q (.tail _ hq)) P e

/-- The relations of all pages say exactly three things: the rooms of a generator are inverse to
each other, every later room carries its letter, and the relators hold. -/
theorem pages_iff {R : List (List (Letter n))} {w : Nat → H} :
    (∀ P, P ∈ pages n R → prodTo w P (rooms n R) = 1) ↔
      (∀ i, i < n → w (2*i+1) = (w (2*i))⁻¹) ∧ Reads (fun i : Fin n => w (2*i.val)) w (2*n) R.join ∧
        ∀ r, r ∈ R → eval (fun i : Fin n => w (2*i.val)) r = 1 := by
  have m := mates_iff (n := n) (w := w) (N := rooms n R) (by unfold rooms; omega)
  constructor
  · intro h
    have h1 := m.1 fun P hP => h P (List.mem_append.2 (.inl hP))
    have h2 := (links_iff h1 R.join (2*n) (Nat.le_refl _) (Nat.le_refl _)).1 fun P hP =>
      h P (List.mem_append.2 (.inr (List.mem_append.2 (.inl hP))))
    exact ⟨h1, h2, (blocks_iff R (2*n) h2 (Nat.le_refl _)).1 fun P hP =>
      h P (List.mem_append.2 (.inr (List.mem_append.2 (.inr hP))))⟩
  · rintro ⟨h1, h2, h3⟩ P hP
    rcases List.mem_append.1 hP with e | e
    · exact m.2 h1 P e
    · rcases List.mem_append.1 e with e | e
      · exact (links_iff h1 R.join (2*n) (Nat.le_refl _) (Nat.le_refl _)).2 h2 P e
      · exact (blocks_iff R (2*n) h2 (Nat.le_refl _)).2 h3 P e

/-- The value of every room in the presented group. -/
def roomValue (n : Nat) (R : List (List (Letter n))) (p : Nat) : Presented n R :=
  if h : p < 2*n then letter (gen R) (⟨p/2, by omega⟩, decide (p % 2 = 0))
  else match R.join.get? (p - 2*n) with
    | some a => letter (gen R) a
    | none => 1

theorem room_even {R : List (List (Letter n))} (i : Fin n) : roomValue n R (2*i.val) = gen R i := by
  have hi := i.isLt
  unfold roomValue
  have e : decide (2*i.val % 2 = 0) = true := decide_eq_true (by omega)
  rw [dif_pos (by omega), e]
  show gen R ⟨2*i.val/2, _⟩ = _
  congr 1; apply Fin.ext; show 2*i.val/2 = i.val; omega

theorem room_odd {R : List (List (Letter n))} (i : Fin n) : roomValue n R (2*i.val+1) = (gen R i)⁻¹ := by
  have hi := i.isLt
  unfold roomValue
  have e : decide ((2*i.val+1) % 2 = 0) = false := decide_eq_false (by omega)
  rw [dif_pos (by omega), e]
  show (gen R ⟨(2*i.val+1)/2, _⟩)⁻¹ = _
  congr 2; apply Fin.ext; show (2*i.val+1)/2 = i.val; omega

theorem get_middle {A : Type} (a : A) (z : List A) : ∀ y : List A, (y ++ a :: z).get? y.length = some a
  | [] => rfl
  | _ :: y => get_middle a z y

theorem room_reads (R : List (List (Letter n))) : Reads (gen R) (roomValue n R) (2*n) R.join := by
  have : ∀ (z y : List (Letter n)), y ++ z = R.join → Reads (gen R) (roomValue n R) (2*n + y.length) z := by
    intro z
    induction z with
    | nil => intro _ _; trivial
    | cons a z ih =>
      intro y h
      refine ⟨?_, ?_⟩
      · unfold roomValue
        rw [dif_neg (by omega), show 2*n + y.length - 2*n = y.length by omega, ← h, get_middle]
      · have := ih (y ++ [a]) (by rw [List.append_assoc]; exact h)
        rw [List.length_append] at this
        exact this
  exact this R.join [] rfl

theorem room_relations (R : List (List (Letter n))) :
    ∀ P, P ∈ pages n R → prodTo (roomValue n R) P (rooms n R) = 1 := by
  have e : (fun i : Fin n => roomValue n R (2*i.val)) = gen R := funext room_even
  refine pages_iff.2 ⟨fun i hi => ?_, ?_, fun r hr => ?_⟩
  · rw [room_odd ⟨i, hi⟩, room_even ⟨i, hi⟩]
  · rw [e]; exact room_reads R
  · rw [e, eval_gen]; exact relator_one hr

theorem reads_agree {u : Fin n → H} {R : List (List (Letter n))} {f : Presented n R → H}
    (hf : ∀ a, f (letter (gen R) a) = letter u a) {v : Nat → Presented n R} {w : Nat → H} :
    ∀ (z : List (Letter n)) (k : Nat), Reads (gen R) v k z → Reads u w k z →
      ∀ p, k ≤ p → p < k + z.length → f (v p) = w p
  | [], k, _, _, p, a, b => by simp only [List.length_nil] at b; omega
  | a :: z, k, h, h', p, c, d => by
    by_cases e : p = k
    · subst e; rw [h.1, h'.1, hf]
    · refine reads_agree hf z (k+1) h.2 h'.2 p (by omega) ?_
      simp only [List.length_cons] at d; omega

theorem room_free (R : List (List (Letter n))) (H : Type) [Grp H] (w : Nat → H)
    (h : ∀ P, P ∈ pages n R → prodTo w P (rooms n R) = 1) :
    ∃ f : Presented n R → H, (∀ a b, f (a * b) = f a * f b) ∧ ∀ p, p < rooms n R → f (roomValue n R p) = w p := by
  obtain ⟨h1, h2, h3⟩ := pages_iff.1 h
  have f1 : ∀ a : Letter n, extend (fun i : Fin n => w (2*i.val)) h3 (letter (gen R) a) =
      letter (fun i : Fin n => w (2*i.val)) a := by
    intro a
    rw [letter_gen]
    show letter _ a * 1 = _
    rw [Grp.mul_one]
  refine ⟨extend _ h3, ?_, ?_⟩
  · intro a b
    induction a using spelled with | h y =>
    induction b using spelled with | h z =>
    exact eval_append _ y z
  · intro p hp
    by_cases c : p < 2*n
    · by_cases d : p % 2 = 0
      · have e : p = 2*(p/2) := by omega
        have k := f1 (⟨p/2, by omega⟩, true)
        have l := room_even (R := R) ⟨p/2, by omega⟩
        rw [e]; rw [l]; exact k
      · have e : p = 2*(p/2)+1 := by omega
        have k := f1 (⟨p/2, by omega⟩, false)
        have l := room_odd (R := R) ⟨p/2, by omega⟩
        rw [e, l, h1 (p/2) (by omega)]; exact k
    · exact reads_agree f1 R.join (2*n) (room_reads R) h2 p (by omega) hp

end Rooms

/-! ## The general theorem -/

section Main
variable (n : Nat) (R : List (List (Letter n)))

/-- The pages as a function of their number. -/
def pageOf (j : Nat) : Nat → Bool := ((pages n R)[j]?).getD fun _ => false

/-- The machine of a presentation. One plate slides by whole steps over a board with `rooms n R`
rooms. One slider runs on a star with one arm for every page. -/
def machine : Machine := plate (rooms n R) (pages n R).length (pageOf n R)

/-- The label of every step, an element of the presented group. -/
def steps : Pose → Pose → Presented n R := label (roomValue n R) (pageOf n R)

theorem page_mem {j : Nat} (h : j < (pages n R).length) : pageOf n R j ∈ pages n R := by
  unfold pageOf
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem _ _ h

theorem mem_page {P : Nat → Bool} (h : P ∈ pages n R) : ∃ j, j < (pages n R).length ∧ pageOf n R j = P := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  refine ⟨j, hj, ?_⟩
  unfold pageOf
  rw [List.getElem?_eq_getElem hj]; exact e

theorem steps_relation (j : Nat) (h : j < (pages n R).length) :
    prodTo (roomValue n R) (pageOf n R j) (rooms n R) = 1 := room_relations R _ (page_mem n R h)

/-- (i) The label is trivial on every legal square and on every step that is undone at once. -/
theorem steps_good : Good (machine n R).Step (machine n R).Legal (steps n R) := label_good (steps_relation n R)

/-- The element of the presented group that a closed play spells. -/
def spells : (machine n R).Loops → Presented n R := Machine.value (steps_good n R)

/-- (i) Plays from the base that deform into each other spell the same element. -/
theorem spells_deforms {α β : List Pose} (h : (machine n R).Deforms (machine n R).base α β) :
    total (steps n R) (machine n R).base α = total (steps n R) (machine n R).base β :=
  total_deforms (steps_good n R) h (machine n R).start

/-- **The general theorem for plays.** The closed plays of the machine, up to the two changes, form
the presented group. The element that a play spells is the product of the labels of its steps. -/
theorem every_presentation :
    (∀ a b, spells n R (a * b) = spells n R a * spells n R b) ∧
    (∀ a b, spells n R a = spells n R b → a = b) ∧
    (∀ c, ∃ a, spells n R a = c) ∧
    (∀ α h, spells n R (Machine.cls α h) = total (steps n R) (machine n R).base α) := by
  have free : Free (rooms n R) (pages n R).length (pageOf n R) (roomValue n R) := by
    intro H _ w h
    refine room_free R H w fun P hP => ?_
    obtain ⟨j, hj, e⟩ := mem_page n R hP
    rw [← e]; exact h j hj
  have gens : ∀ C : Presented n R → Prop, C 1 → (∀ a b, C a → C b → C (a * b)) → (∀ a, C a → C a⁻¹) →
      (∀ p, p < rooms n R → C (roomValue n R p)) → ∀ a, C a := by
    intro C c1 cm ci cv a
    induction a using spelled with | h w =>
    rw [← eval_gen]
    induction w with
    | nil => exact c1
    | cons a w ih =>
      obtain ⟨i, s⟩ := a
      have hi := i.isLt
      have g : C (gen R i) := by
        rw [← room_even i]; exact cv _ (by unfold rooms; omega)
      refine cm _ _ ?_ ih
      cases s
      · exact ci _ g
      · exact g
  have k := closed_plays (steps_relation n R) free gens
  exact ⟨Machine.value_mul (steps_good n R), k.1, k.2, fun _ _ => rfl⟩

/-- (iii) Two closed plays deform into each other exactly when they spell the same element. -/
theorem deforms_iff {α β : List Pose} (h : (machine n R).Play (machine n R).base α (machine n R).base)
    (k : (machine n R).Play (machine n R).base β (machine n R).base) :
    (machine n R).Deforms (machine n R).base α β ↔
      total (steps n R) (machine n R).base α = total (steps n R) (machine n R).base β := by
  refine ⟨spells_deforms n R, fun e => ?_⟩
  exact Machine.eq_of_cls ((every_presentation n R).2.1 (Machine.cls α h) (Machine.cls β k) e)

/-- The play of a word: for every letter once around a handle. Generator `i` uses handle `2 i` and
its inverse handle `2 i + 1`. The same list of steps serves every list of relators. -/
def wordPlay : List (Letter n) → List Pose
  | [] => []
  | a :: w => around (2*a.1.val + (if a.2 = true then 0 else 1)) ++ wordPlay w

theorem wordPlay_goes (w : List (Letter n)) :
    Goes (machine n R) (steps n R) (wordPlay n w) (machine n R).base (machine n R).base (spell R w) := by
  rw [← eval_gen]
  induction w with
  | nil => exact ⟨.stop (machine n R).start, rfl⟩
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have hi := i.isLt
    have big : 2*n ≤ rooms n R := by unfold rooms; omega
    refine Goes.trans ?_ ih
    cases s with
    | true =>
      have g := around_goes (steps_relation n R) (q := 2*i.val) (by omega)
      rw [room_even] at g; exact g
    | false =>
      have g := around_goes (steps_relation n R) (q := 2*i.val+1) (by omega)
      rw [room_odd] at g; exact g

/-- **Words are plays.** The play of a word is closed and spells the word. It can be changed into
waiting exactly when the word is trivial in the presented group. -/
theorem word_play (w : List (Letter n)) :
    (machine n R).Play (machine n R).base (wordPlay n w) (machine n R).base ∧
    total (steps n R) (machine n R).base (wordPlay n w) = spell R w ∧
    ((machine n R).Deforms (machine n R).base (wordPlay n w) [] ↔ Same R w []) := by
  obtain ⟨p, e⟩ := wordPlay_goes n R w
  refine ⟨p, e, ?_⟩
  rw [deforms_iff n R p (.stop (machine n R).start), e]
  exact spell_eq

/-- Every closed play deforms into the play of a word. -/
theorem play_word {α : List Pose} (h : (machine n R).Play (machine n R).base α (machine n R).base) :
    ∃ w, (machine n R).Deforms (machine n R).base α (wordPlay n w) := by
  have k : ∀ a : Presented n R, ∃ w, spell R w = a := fun a => by
    induction a using spelled with | h w => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := k (total (steps n R) (machine n R).base α)
  obtain ⟨p, e⟩ := wordPlay_goes n R w
  exact ⟨w, (deforms_iff n R h p).2 (hw.symm.trans e.symm)⟩

/-- A generator that is not trivial in the presented group gives a closed play that can never be
changed into waiting. -/
theorem generator_stays (i : Fin n) (h : gen R i ≠ 1) :
    ¬ (machine n R).Deforms (machine n R).base (around (2*i.val)) [] := by
  intro d
  have g := around_goes (steps_relation n R) (q := 2*i.val) (by have := i.isLt; unfold rooms; omega)
  have e := spells_deforms n R d
  rw [room_even] at g
  exact h (g.2.symm.trans e)

theorem mates_length : (mates n).length = n := by
  unfold mates; rw [List.length_map, List.length_range]

theorem links_length : ∀ (w : List (Letter n)) (k : Nat), (links k w).length = w.length
  | [], _ => rfl
  | _ :: w, k => congrArg (· + 1) (links_length w (k+1))

theorem blocks_length : ∀ (R : List (List (Letter n))) (k : Nat), (blocks k R).length = R.length
  | [], _ => rfl
  | r :: R, k => congrArg (· + 1) (blocks_length R (k + r.length))

/-- The size of the machine. There are two rooms for every generator and one for every letter of a
relator. There is one page for every generator, for every letter and for every relator. -/
theorem machine_size : rooms n R = 2*n + R.join.length ∧ (pages n R).length = n + (R.join.length + R.length) := by
  refine ⟨rfl, ?_⟩
  unfold pages
  rw [List.length_append, List.length_append, mates_length, links_length, blocks_length]

end Main

end ThreeRooms
