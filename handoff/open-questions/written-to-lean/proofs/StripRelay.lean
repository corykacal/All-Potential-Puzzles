-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The relay puzzle on Breakwater strips: two changed gates can need arbitrarily many extra moves.

A strip has M slots in a row. A gate occupies two neighboring slots, and gates do not overlap. So a
setting of a strip is a matching of a path with M vertices. The board has s strips, one on each side.
A move adds or removes one gate. The rule: at every moment the largest number of gates on a side is
exactly k. In the note this number fixes how many posts must be deleted to free the large puck.

* `two_gates`: on strips with 2k+1 slots two settings that differ in two gate positions on one side
  are exactly 2k+2 moves apart. If the rule only forbids more than k gates on a side, they are 2
  moves apart. This holds for every k >= 1 and every board with at least two sides.
* `distance_plain`: if no side is stuck, the distance is the number of changed gate positions. A side
  is stuck if it is the only side with k gates at the start and at the end, and has to change.
* `distance_relay`: if a side is stuck, the distance is the number of changed gate positions plus the
  smallest detour of another side through a setting with k gates. `distance_value` gives the same
  number by the recurrence of the note, which goes through the strip slot by slot.
* `short_detour`, `extra_at_most`: a detour costs at most 2k moves. So no two settings need more
  than 2k moves beyond their changed gates, and `two_gates` attains this.
* `largest_wide`, `largest_tight`: with at least two sides the largest distance is 2k for each side
  if M >= 2k+1, and 2k-1 for each side if M = 2k.
* `four_sides`: on the board of the note, with four sides, the largest distance is 8k if M >= 2k+1
  and 8k-4 if M = 2k. For M < 2k no setting obeys the rule.
* `loose_distance`: if the rule only forbids more than k gates on a side, every distance is the number
  of changed gate positions.

What the words mean. `X i` says that a gate occupies the slots i and i+1, counted from 0. `Fits M X`
says that the gates of a strip lie inside it and do not overlap. `size` counts the gates, `diff` the
gate positions that differ on a strip, and `differ` those on the whole board. `Level M k P` is the
rule above. `Play L P m Q` is a play of m moves whose settings all obey the rule L, and
`Distance L P Q m` says that the shortest play has m moves. `Largest s M k b` says that all settings
under the rule are at most b moves apart and that some two are exactly b moves apart.

Not covered: everything about the pucks, the posts and the plane. In particular the theorem that the
large puck needs exactly n-k deletions if k is the largest number of gates on a side is a written
proof in the note. Lean starts from the rule about the number of gates. Also not covered: the number
of shortest plays, the puzzle in which gates slide, and how long the computation of a distance takes.

See research/puzzles/breakwater_family.md.
-/

namespace StripRelay

/-! ## Counting -/

/-- How many numbers below `n` satisfy `f`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt f n + (f n).toNat

theorem cnt_le (f : Nat → Bool) : ∀ n, cnt f n ≤ n
  | 0 => Nat.le_refl _
  | n+1 => by have := cnt_le f n; rw [cnt]; cases f n <;> simp <;> omega

theorem cnt_congr {f g : Nat → Bool} : ∀ {n}, (∀ i, i < n → f i = g i) → cnt f n = cnt g n
  | 0, _ => rfl
  | n+1, h => by rw [cnt, cnt, cnt_congr fun i hi => h i (by omega), h n (by omega)]

theorem cnt_mono {f g : Nat → Bool} : ∀ {n}, (∀ i, i < n → f i = true → g i = true) →
    cnt f n ≤ cnt g n
  | 0, _ => Nat.le_refl _
  | n+1, h => by
    have h1 := cnt_mono (f := f) (g := g) (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    rw [cnt, cnt]
    revert h2
    cases f n <;> cases g n <;> simp <;> omega

theorem cnt_zero {f : Nat → Bool} : ∀ {n}, cnt f n = 0 → ∀ i, i < n → f i = false
  | n+1, h, i, hi => by
    rw [cnt] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact cnt_zero (by omega) i h1
    · cases e : f i with
      | false => rfl
      | true => rw [e] at h; simp at h

theorem cnt_pos {f : Nat → Bool} {n : Nat} (h : 0 < cnt f n) : ∃ i, i < n ∧ f i = true := by
  apply Classical.byContradiction
  intro h1
  have : cnt f n = cnt (fun _ => false) n := cnt_congr fun i hi => by
    cases e : f i with
    | false => rfl
    | true => exact absurd ⟨i,hi,e⟩ h1
  have h0 : ∀ n, cnt (fun _ => false) n = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [cnt, ih]; rfl
  rw [this, h0] at h; omega

/-- Two rules that differ at one number only, where the first one counts it. -/
theorem cnt_one_more {f g : Nat → Bool} {i : Nat} (hf : f i = true) (hg : g i = false)
    (h : ∀ j, j ≠ i → f j = g j) : ∀ {n}, i < n → cnt f n = cnt g n + 1
  | n+1, hi => by
    rw [cnt, cnt]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · rw [cnt_one_more hf hg h h1, h n (by omega)]; omega
    · rw [hf, hg, cnt_congr fun j hj => h j (by omega)]; simp

/-! ## One strip -/

/-- A setting of one strip. `X i` says that a gate occupies the slots `i` and `i+1`. Slots are
counted from 0. -/
abbrev Strip := Nat → Bool

/-- The gates of a strip with `M` slots fit in the strip and do not overlap. -/
def Fits (M : Nat) (X : Strip) : Prop := ∀ i, X i = true → i + 1 < M ∧ X (i+1) = false

/-- The number of gates on a strip. -/
def size (M : Nat) (X : Strip) : Nat := cnt X M

/-- The number of gate positions in which two settings differ. -/
def diff (M : Nat) (X Y : Strip) : Nat := cnt (fun i => X i != Y i) M

/-- Add a gate at `i`, or remove it. -/
def flip (i : Nat) (X : Strip) : Strip := fun j => if j = i then !X j else X j

section
variable {M k i : Nat} {X Y Z H : Strip}

theorem flip_self (i : Nat) (X : Strip) : flip i X i = !X i := by simp [flip]
theorem flip_other {j : Nat} (h : j ≠ i) (X : Strip) : flip i X j = X j := by simp [flip, h]

theorem size_remove (hi : i < M) (h : X i = true) : size M X = size M (flip i X) + 1 :=
  cnt_one_more h (by rw [flip_self, h]; rfl) (fun j hj => (flip_other hj X).symm) hi
theorem size_add (hi : i < M) (h : X i = false) : size M (flip i X) = size M X + 1 :=
  cnt_one_more (by rw [flip_self, h]; rfl) h (fun j hj => flip_other hj X) hi

theorem diff_self (X : Strip) : ∀ M, diff M X X = 0
  | 0 => rfl
  | M+1 => by
    have := diff_self X M
    simp only [diff] at *
    rw [cnt, this]; simp

theorem diff_comm (X Y : Strip) (M : Nat) : diff M X Y = diff M Y X :=
  cnt_congr fun i _ => by cases X i <;> cases Y i <;> rfl

theorem diff_triangle (X Y Z : Strip) : ∀ M, diff M X Z ≤ diff M X Y + diff M Y Z
  | 0 => Nat.le_refl _
  | M+1 => by
    have := diff_triangle X Y Z M
    simp only [diff, cnt] at *
    cases X M <;> cases Y M <;> cases Z M <;> simp only [Bool.toNat, bne_self_eq_false, cond] <;>
      simp <;> omega

/-- Every gate is new or stays, so the difference is at most the two sizes together. -/
theorem diff_le_sizes (X Y : Strip) : ∀ M, diff M X Y ≤ size M X + size M Y
  | 0 => Nat.le_refl _
  | M+1 => by
    have := diff_le_sizes X Y M
    simp only [diff, size, cnt] at *
    cases X M <;> cases Y M <;> simp <;> omega

/-- Without a common gate this is an equality. -/
theorem diff_disjoint (h : ∀ i, X i = true → Y i = false) : ∀ M,
    diff M X Y = size M X + size M Y
  | 0 => rfl
  | M+1 => by
    have := diff_disjoint h M
    simp only [diff, size, cnt] at *
    cases e : X M <;> cases e' : Y M <;> simp_all <;> omega

theorem diff_empty (X : Strip) (M : Nat) : diff M (fun _ => false) X = size M X :=
  cnt_congr fun i _ => by cases X i <;> rfl

/-- One flip changes a difference by one. -/
theorem diff_flip_closer (hi : i < M) (h : X i ≠ Y i) : diff M X Y = diff M (flip i X) Y + 1 := by
  apply cnt_one_more (i := i) _ _ _ hi
  · simpa using h
  · rw [flip_self]; revert h; cases X i <;> cases Y i <;> simp
  · intro j hj; rw [flip_other hj]

theorem diff_flip_le (hi : i < M) : diff M X (flip i X) ≤ 1 := by
  have : X i ≠ flip i X i := by rw [flip_self]; cases X i <;> simp
  rw [diff_flip_closer hi this]
  have := diff_self (flip i X) M
  omega

theorem Fits.beyond (h : Fits M X) (hi : M ≤ i) : X i = false := by
  cases e : X i with
  | false => rfl
  | true => have := (h i e).1; omega

theorem eq_of_diff (hX : Fits M X) (hY : Fits M Y) (h : diff M X Y = 0) : X = Y := by
  funext i
  rcases Nat.lt_or_ge i M with h1 | h1
  · simpa using cnt_zero h i h1
  · rw [hX.beyond h1, hY.beyond h1]

theorem diff_pos (hX : Fits M X) (hY : Fits M Y) (h : X ≠ Y) : ∃ i, i < M ∧ X i ≠ Y i := by
  rcases Nat.eq_zero_or_pos (diff M X Y) with h0 | h0
  · exact absurd (eq_of_diff hX hY h0) h
  · obtain ⟨i,h1,h2⟩ := cnt_pos h0
    exact ⟨i,h1,by simpa using h2⟩

/-- Removing a gate never does harm. -/
theorem Fits.remove (h : Fits M X) (hi : X i = true) : Fits M (flip i X) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [flip_self, hi] at hj; simp at hj
  · rw [flip_other e] at hj
    obtain ⟨h1,h2⟩ := h j hj
    refine ⟨h1,?_⟩
    by_cases e' : j + 1 = i
    · rw [e', hi] at h2; simp at h2
    · rw [flip_other e']; exact h2

/-- **One strip.** Two settings with at most `k` gates are joined by exactly as many flips as they
have different gates, and no setting on the way has more than `k` gates: first remove the unwanted
gates, then add the missing ones. Here is the first flip. -/
theorem first_flip (hX : Fits M X) (hY : Fits M Y) (h1 : size M X ≤ k) (h2 : size M Y ≤ k)
    (h : X ≠ Y) : ∃ i, i < M ∧ Fits M (flip i X) ∧ size M (flip i X) ≤ k ∧
      diff M X Y = diff M (flip i X) Y + 1 := by
  by_cases r : ∃ i, i < M ∧ X i = true ∧ Y i = false
  · obtain ⟨i,hi,a,b⟩ := r
    have := size_remove hi a
    exact ⟨i,hi,hX.remove a,by omega,diff_flip_closer hi (by rw [a, b]; simp)⟩
  · have sub : ∀ j, X j = true → Y j = true := by
      intro j hj
      cases e : Y j with
      | true => rfl
      | false => exact absurd ⟨j,by have := (hX j hj).1; omega,hj,e⟩ r
    obtain ⟨i,hi,hn⟩ := diff_pos hX hY h
    have a : X i = false := by
      cases e : X i with
      | false => rfl
      | true => rw [e, sub i e] at hn; exact absurd rfl hn
    have b : Y i = true := by
      cases e : Y i with
      | true => rfl
      | false => rw [a, e] at hn; exact absurd rfl hn
    have sub' : ∀ j, flip i X j = true → Y j = true := by
      intro j hj
      by_cases e : j = i
      · rw [e]; exact b
      · rw [flip_other e] at hj; exact sub j hj
    refine ⟨i,hi,?_,?_,diff_flip_closer hi hn⟩
    · intro j hj
      obtain ⟨h3,h4⟩ := hY j (sub' j hj)
      refine ⟨h3,?_⟩
      cases e : flip i X (j+1) with
      | false => rfl
      | true => rw [sub' _ e] at h4; simp at h4
    · exact Nat.le_trans (cnt_mono fun j _ => sub' j) h2

end

/-! ## Sums over the sides -/

/-- The sum over all sides. -/
def total : ∀ {s : Nat}, (Fin s → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + total fun d => f d.succ

theorem total_le : ∀ {s : Nat} {f g : Fin s → Nat}, (∀ d, f d ≤ g d) → total f ≤ total g
  | 0, _, _, _ => Nat.le_refl _
  | _+1, _, _, h => Nat.add_le_add (h 0) (total_le fun d => h d.succ)

theorem total_congr {s : Nat} {f g : Fin s → Nat} (h : ∀ d, f d = g d) : total f = total g := by
  rw [show f = g from funext h]

theorem total_add : ∀ {s : Nat} (f g : Fin s → Nat), total (fun d => f d + g d) = total f + total g
  | 0, _, _ => rfl
  | _+1, f, g => by simp only [total]; rw [total_add]; omega

theorem total_const (c : Nat) : ∀ s, total (fun _ : Fin s => c) = s * c
  | 0 => by simp [total]
  | s+1 => by rw [total, total_const c s, Nat.add_mul]; omega

theorem total_one : ∀ {s : Nat} {f g : Fin s → Nat} (e : Fin s), (∀ d, d ≠ e → f d = g d) →
    total f + g e = total g + f e
  | _+1, f, g, ⟨0,_⟩, h => by
    have : total (fun d => f d.succ) = total (fun d => g d.succ) :=
      total_congr fun d => h d.succ (Fin.succ_ne_zero d)
    simp only [total]; rw [this]
    show f 0 + _ + g 0 = g 0 + _ + f 0
    omega
  | s+1, f, g, ⟨e+1,he⟩, h => by
    have h1 := total_one (f := fun d => f d.succ) (g := fun d => g d.succ)
      (⟨e,by omega⟩ : Fin s) fun d hd => h d.succ fun h0 => hd (by
        have h3 : d.val + 1 = e + 1 := congrArg Fin.val h0
        exact Fin.eq_of_val_eq (show d.val = e by omega))
    have h2 := h 0 (by intro h0; have := congrArg Fin.val h0; simp at this)
    simp only [total]
    have h1' : (total fun d => f d.succ) + g ⟨e+1,he⟩ = (total fun d => g d.succ) + f ⟨e+1,he⟩ := h1
    omega

/-! ## The board -/

/-- A setting of the board: one strip on each of `s` sides. Breakwater has four sides. -/
abbrev Board (s : Nat) := Fin s → Strip

section
variable {s M k m n : Nat}

/-- Side `d` gets the setting `X`, the others stay. -/
def put (P : Board s) (d : Fin s) (X : Strip) : Board s := fun e => if e = d then X else P e

theorem put_self (P : Board s) (d : Fin s) (X : Strip) : put P d X d = X := by simp [put]
theorem put_other {P : Board s} {d e : Fin s} (h : e ≠ d) (X : Strip) : put P d X e = P e := by
  simp [put, h]
theorem put_same (P : Board s) (d : Fin s) : put P d (P d) = P := by
  funext e; by_cases h : e = d
  · rw [h, put_self]
  · rw [put_other h]
theorem put_put (P : Board s) (d : Fin s) (X Y : Strip) : put (put P d X) d Y = put P d Y := by
  funext e; by_cases h : e = d
  · rw [h, put_self, put_self]
  · rw [put_other h, put_other h, put_other h]

/-- One flip: a gate is added or removed on one side. -/
def Flip (P Q : Board s) : Prop := ∃ d i, Q = put P d (flip i (P d))

/-- The gates fit on every side and no side has more than `k`. -/
def AtMost (M k : Nat) (P : Board s) : Prop := ∀ d, Fits M (P d) ∧ size M (P d) ≤ k

/-- **The rule of the relay puzzle.** The largest number of gates on a side is exactly `k`. By the
theorem of the note on resistance this says that the large puck needs exactly `n - k` deletions. -/
def Level (M k : Nat) (P : Board s) : Prop := AtMost M k P ∧ ∃ d, size M (P d) = k

/-- A play of `m` flips. Every setting on the way satisfies the rule `L`. -/
inductive Play (L : Board s → Prop) : Board s → Nat → Board s → Prop where
  | stop (P) : Play L P 0 P
  | flip {P Q R m} : L P → L Q → Flip P Q → Play L Q m R → Play L P (m+1) R

/-- The shortest play under the rule `L` has `m` flips. -/
def Distance (L : Board s → Prop) (P Q : Board s) (m : Nat) : Prop :=
  Play L P m Q ∧ ∀ n, Play L P n Q → m ≤ n

/-- The number of gate positions, over all sides, in which two settings differ. -/
def differ (M : Nat) (P Q : Board s) : Nat := total fun d => diff M (P d) (Q d)

theorem Play.join {L : Board s → Prop} {P Q R : Board s} (a : Play L P m Q) (b : Play L Q n R) :
    Play L P (m+n) R := by
  induction a with
  | stop => simpa using b
  | flip h1 h2 h3 _ ih =>
    have := Play.flip h1 h2 h3 (ih b)
    rwa [Nat.add_right_comm] at this

theorem differ_self (P : Board s) : differ M P P = 0 := by
  rw [differ, total_congr fun d => diff_self (P d) M, total_const]; omega

theorem differ_triangle (P Q R : Board s) : differ M P R ≤ differ M P Q + differ M Q R := by
  rw [differ, differ, differ, ← total_add]
  exact total_le fun d => diff_triangle _ _ _ M

theorem differ_put (P Q : Board s) (d : Fin s) (X : Strip) :
    differ M (put P d X) Q + diff M (P d) (Q d) = differ M P Q + diff M X (Q d) := by
  have := total_one (f := fun e => diff M (put P d X e) (Q e)) (g := fun e => diff M (P e) (Q e)) d
    fun e he => by dsimp only; rw [put_other he]
  simpa only [put_self] using this

theorem diff_flip (X : Strip) {i : Nat} (h : Fits M X) (h' : Fits M (flip i X)) :
    diff M X (flip i X) ≤ 1 := by
  rcases Nat.lt_or_ge i M with h1 | h1
  · exact diff_flip_le h1
  · have a := h.beyond h1
    have b := h'.beyond h1
    rw [flip_self, a] at b; simp at b

theorem differ_flip {P Q : Board s} (hP : AtMost M k P) (hQ : AtMost M k Q) (h : Flip P Q) :
    differ M P Q ≤ 1 := by
  obtain ⟨d,i,rfl⟩ := h
  have h1 := (hQ d).1
  rw [put_self] at h1
  have h2 := total_one (f := fun e => diff M (P e) (put P d (flip i (P d)) e))
    (g := fun _ => 0) d fun e he => by dsimp only; rw [put_other he]; exact diff_self _ M
  have h3 := diff_flip _ (hP d).1 h1
  have h4 := total_const 0 s
  simp only [put_self] at h2
  rw [differ]; omega

/-- No play is shorter than the number of changed gates. -/
theorem Play.long {L : Board s → Prop} (hL : ∀ P, L P → AtMost M k P) {P Q : Board s}
    (h : Play L P m Q) : differ M P Q ≤ m := by
  induction h with
  | stop => rw [differ_self]; exact Nat.le_refl _
  | flip h1 h2 h3 _ ih =>
    have a := differ_flip (hL _ h1) (hL _ h2) h3
    have b := differ_triangle (M := M) _ _ _ |> Nat.le_trans <| Nat.add_le_add a ih
    omega

/-! ## Plays with one change per gate -/

/-- One side goes to a new setting without a detour, as long as all settings on the way are
allowed. -/
theorem change_side {L : Board s → Prop} {d : Fin s} {Y : Strip} (hY : Fits M Y)
    (h2 : size M Y ≤ k) : ∀ n (P : Board s), diff M (P d) Y = n →
    (∀ X, Fits M X → size M X ≤ k → L (put P d X)) → Fits M (P d) → size M (P d) ≤ k →
    Play L P n (put P d Y) := by
  intro n
  induction n with
  | zero =>
    intro P h _ hX _
    have := eq_of_diff hX hY h
    rw [← this, put_same]; exact .stop _
  | succ n ih =>
    intro P h hL hX h1
    have ne : P d ≠ Y := by intro e; rw [e, diff_self] at h; omega
    obtain ⟨i,_,h3,h4,h5⟩ := first_flip hX hY h1 h2 ne
    have a := hL _ hX h1
    rw [put_same] at a
    have b := ih (put P d (flip i (P d))) (by rw [put_self]; omega)
      (fun X hX hs => by rw [put_put]; exact hL X hX hs) (by rw [put_self]; exact h3)
      (by rw [put_self]; exact h4)
    rw [put_put] at b
    exact .flip a (hL _ h3 h4) ⟨d,i,rfl⟩ b

/-- The setting that agrees with `Q` on the sides below `j` and with `P` from `j` on. -/
def mix (P Q : Board s) (j : Nat) : Board s := fun d => if d.val < j then Q d else P d

theorem mix_zero (P Q : Board s) : mix P Q 0 = P := by funext d; simp [mix]
theorem mix_all (P Q : Board s) : mix P Q s = Q := by funext d; simp [mix, d.isLt]
theorem mix_succ (P Q : Board s) {j : Nat} (hj : j < s) :
    mix P Q (j+1) = put (mix P Q j) ⟨j,hj⟩ (Q ⟨j,hj⟩) := by
  funext d
  by_cases h : d = ⟨j,hj⟩
  · subst h; rw [put_self]; simp [mix]
  · have : d.val ≠ j := fun h0 => h (Fin.eq_of_val_eq h0)
    rw [put_other h]
    simp only [mix]
    by_cases h1 : d.val < j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- All sides go to their new settings one after another. -/
theorem change_all {L : Board s → Prop} {P Q : Board s} (hP : AtMost M k P) (hQ : AtMost M k Q)
    (hL : ∀ R, AtMost M k R → (∀ d, P d = Q d → R d = P d) → L R) :
    Play L P (differ M P Q) Q := by
  have step : ∀ j, j ≤ s → ∃ m, Play L P m (mix P Q j) ∧ m + differ M (mix P Q j) Q = differ M P Q := by
    intro j
    induction j with
    | zero => intro _; rw [mix_zero]; exact ⟨0,.stop _,by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨m,h1,h2⟩ := ih (by omega)
      have at' : ∀ d, Fits M (mix P Q j d) ∧ size M (mix P Q j d) ≤ k := by
        intro d; simp only [mix]; split
        · exact hQ d
        · exact hP d
      have here : mix P Q j ⟨j,hj⟩ = P ⟨j,hj⟩ := by simp [mix]
      by_cases same : P ⟨j,hj⟩ = Q ⟨j,hj⟩
      · rw [mix_succ P Q hj, ← same, ← here, put_same]
        exact ⟨m,h1,h2⟩
      · have h3 := change_side (L := L) (d := ⟨j,hj⟩) (hQ ⟨j,hj⟩).1 (hQ ⟨j,hj⟩).2 _ (mix P Q j) rfl
          (fun X hX hs => by
            apply hL
            · intro d
              by_cases e : d = ⟨j,hj⟩
              · rw [e, put_self]; exact ⟨hX,hs⟩
              · rw [put_other e]; exact at' d
            · intro d hd
              have e : d ≠ ⟨j,hj⟩ := fun e => same (by rw [← e]; exact hd)
              rw [put_other e]; simp only [mix]; split
              · exact hd.symm
              · rfl) (at' _).1 (at' _).2
        rw [mix_succ P Q hj]
        refine ⟨_,h1.join h3,?_⟩
        have h4 := differ_put (M := M) (mix P Q j) Q ⟨j,hj⟩ (Q ⟨j,hj⟩)
        rw [diff_self] at h4
        omega
  obtain ⟨m,h1,h2⟩ := step s (Nat.le_refl _)
  rw [mix_all] at h1 h2
  rw [differ_self] at h2
  rw [← h2]; exact h1

/-- If the rule only forbids more than `k` gates on a side, every distance is the number of changed
gates. -/
theorem loose_distance {P Q : Board s} (hP : AtMost M k P) (hQ : AtMost M k Q) :
    Distance (AtMost M k) P Q (differ M P Q) :=
  ⟨change_all hP hQ fun _ h _ => h, fun _ h => h.long fun _ h => h⟩

end

/-! ## The exact distance -/

section
variable {s M k m n : Nat} {P Q : Board s}

theorem differ_comm (P Q : Board s) (M : Nat) : differ M P Q = differ M Q P :=
  total_congr fun _ => diff_comm _ _ M

theorem diff_le_differ (P Q : Board s) (d : Fin s) : diff M (P d) (Q d) ≤ differ M P Q := by
  have := differ_put (M := M) P Q d (Q d)
  rw [diff_self] at this; omega

/-- Side `i` is the only full side at the start and at the end, and it has to change. -/
def Stuck (M k : Nat) (P Q : Board s) (i : Fin s) : Prop :=
  size M (P i) = k ∧ size M (Q i) = k ∧ P i ≠ Q i ∧
    ∀ d, d ≠ i → size M (P d) < k ∧ size M (Q d) < k

/-- **Distance, first case.** If no side is stuck, the shortest play flips every changed gate once
and nothing else. -/
theorem distance_plain (hP : Level M k P) (hQ : Level M k Q) (h : ¬ ∃ i, Stuck M k P Q i) :
    Distance (Level M k) P Q (differ M P Q) := by
  refine ⟨?_,fun _ h => h.long fun _ h => h.1⟩
  by_cases stay : ∃ e, size M (P e) = k ∧ P e = Q e
  · obtain ⟨e,h1,h2⟩ := stay
    exact change_all hP.1 hQ.1 fun R hR same => ⟨hR,e,by rw [same e h2]; exact h1⟩
  by_cases two : ∃ e f, e ≠ f ∧ size M (P e) = k ∧ size M (Q f) = k
  · obtain ⟨e,f,hef,h1,h2⟩ := two
    have hR : AtMost M k (put Q e (P e)) := by
      intro d; by_cases hd : d = e
      · rw [hd, put_self]; exact hP.1 e
      · rw [put_other hd]; exact hQ.1 d
    have a : Play (Level M k) P (differ M P (put Q e (P e))) (put Q e (P e)) :=
      change_all hP.1 hR fun R hR same => ⟨hR,e,by rw [same e (by rw [put_self])]; exact h1⟩
    have b : Play (Level M k) (put Q e (P e)) (diff M (P e) (Q e)) Q := by
      have := change_side (L := Level M k) (d := e) (hQ.1 e).1 (hQ.1 e).2 _ (put Q e (P e)) rfl
        (fun X hX hs => ⟨fun d => by
            by_cases hd : d = e
            · rw [hd, put_self]; exact ⟨hX,hs⟩
            · rw [put_other hd, put_other hd]; exact hQ.1 d,
          f, by rw [put_other hef.symm, put_other hef.symm]; exact h2⟩) (hR e).1 (hR e).2
      rw [put_put, put_same, put_self] at this
      exact this
    have c := differ_put (M := M) Q P e (P e)
    rw [diff_self, differ_comm _ P, differ_comm Q P, diff_comm (Q e)] at c
    have := a.join b
    rw [c] at this
    exact this
  · obtain ⟨e,he⟩ := hP.2
    obtain ⟨f,hf⟩ := hQ.2
    have hef : e = f := Classical.byContradiction fun h0 => two ⟨e,f,h0,he,hf⟩
    subst hef
    refine absurd ⟨e,he,hf,fun h0 => stay ⟨e,he,h0⟩,fun d hd => ⟨?_,?_⟩⟩ h
    · exact Nat.lt_of_le_of_ne (hP.1 d).2 fun h0 => two ⟨d,e,hd,h0,hf⟩
    · exact Nat.lt_of_le_of_ne (hQ.1 d).2 fun h0 => two ⟨e,d,hd.symm,he,h0⟩

/-- A full setting of one strip. -/
def Full (M k : Nat) (H : Strip) : Prop := Fits M H ∧ size M H = k

/-- The length of the play that uses side `d` as helper and leads it through the full setting `H`:
the changed gates, and the detour of side `d`. -/
def relay (M : Nat) (P Q : Board s) (d : Fin s) (H : Strip) : Nat :=
  differ M P Q + (diff M (P d) H + diff M H (Q d) - diff M (P d) (Q d))

/-- Every helper and every full setting give a play of this length. -/
theorem relay_play (hP : Level M k P) (hQ : Level M k Q) {i d : Fin s} (hi : Stuck M k P Q i)
    (hd : d ≠ i) {H : Strip} (hH : Full M k H) : Play (Level M k) P (relay M P Q d H) Q := by
  have a : Play (Level M k) P (diff M (P d) H) (put P d H) :=
    change_side hH.1 (by rw [hH.2]; exact Nat.le_refl _) _ P rfl (fun X hX hs => ⟨fun e => by
        by_cases he : e = d
        · rw [he, put_self]; exact ⟨hX,hs⟩
        · rw [put_other he]; exact hP.1 e,
      i, by rw [put_other hd.symm]; exact hi.1⟩) (hP.1 d).1 (hP.1 d).2
  have h1 : AtMost M k (put P d H) := by
    intro e; by_cases he : e = d
    · rw [he, put_self]; exact ⟨hH.1,by rw [hH.2]; exact Nat.le_refl _⟩
    · rw [put_other he]; exact hP.1 e
  have b : Play (Level M k) (put P d H) (diff M (P i) (Q i)) (put (put P d H) i (Q i)) := by
    have := change_side (L := Level M k) (d := i) (hQ.1 i).1 (hQ.1 i).2 _ (put P d H) rfl
      (fun X hX hs => ⟨fun e => by
          by_cases he : e = i
          · rw [he, put_self]; exact ⟨hX,hs⟩
          · rw [put_other he]; exact h1 e,
        d, by rw [put_other hd, put_self]; exact hH.2⟩) (h1 i).1 (h1 i).2
    rw [put_other hd.symm] at this
    exact this
  have h2 : AtMost M k (put (put P d H) i (Q i)) := by
    intro e; by_cases he : e = i
    · rw [he, put_self]; exact hQ.1 i
    · rw [put_other he]; exact h1 e
  have c : Play (Level M k) (put (put P d H) i (Q i)) (differ M (put (put P d H) i (Q i)) Q) Q :=
    change_all h2 hQ.1 fun R hR same => ⟨hR,i,by rw [same i (by rw [put_self]), put_self]; exact hi.2.1⟩
  have e1 := differ_put (M := M) (put P d H) Q i (Q i)
  have e2 := differ_put (M := M) P Q d H
  have e3 := diff_triangle (P d) H (Q d) M
  have e4 := diff_le_differ (M := M) P Q d
  rw [diff_self, put_other hd.symm] at e1
  have := (a.join b).join c
  rw [relay]
  rwa [show diff M (P d) H + diff M (P i) (Q i) + differ M (put (put P d H) i (Q i)) Q =
    differ M P Q + (diff M (P d) H + diff M H (Q d) - diff M (P d) (Q d)) by omega] at this

/-- In a play that changes side `i` there is a first flip on side `i`. -/
theorem Play.first_change {L : Board s → Prop} {i : Fin s} (h : Play L P n Q) (hi : P i ≠ Q i) :
    ∃ a b R S, Play L P a R ∧ L R ∧ L S ∧ Flip R S ∧ Play L S b Q ∧ n = a + 1 + b ∧
      R i = P i ∧ S i ≠ P i := by
  induction h with
  | stop => exact absurd rfl hi
  | @flip P S Q m h1 h2 h3 h4 ih =>
    by_cases e : S i = P i
    · obtain ⟨a,b,R,T,g1,g2,g3,g4,g5,g6,g7,g8⟩ := ih (by rw [e]; exact hi)
      exact ⟨a+1,b,R,T,.flip h1 h2 h3 g1,g2,g3,g4,g5,by omega,by rw [g7, e],by rw [← e]; exact g8⟩
    · exact ⟨0,m,P,S,.stop _,h1,h2,h3,h4,by omega,rfl,e⟩

/-- Every play pays for the detour of some helper. -/
theorem relay_needed {i : Fin s} (hi : Stuck M k P Q i)
    (h : Play (Level M k) P n Q) : ∃ d H, d ≠ i ∧ Full M k H ∧ relay M P Q d H ≤ n := by
  obtain ⟨a,b,R,S,h1,hR,hS,⟨e,j,rfl⟩,h3,rfl,h4,h5⟩ := h.first_change hi.2.2.1
  have hei : e = i := Classical.byContradiction fun h0 => h5 (by
    rw [put_other (fun h1 => h0 h1.symm)]; exact h4)
  subst hei
  obtain ⟨d,hd⟩ := hS.2
  have lR := (hR.1 e).1
  have lS := hS.1 e
  rw [put_self] at lS
  have sR : size M (R e) = k := by rw [h4]; exact hi.1
  have hde : d ≠ e := by
    rintro rfl
    rw [put_self] at hd
    have hj : j < M := by
      rcases Nat.lt_or_ge j M with h | h
      · exact h
      · have x := lR.beyond h
        have y := lS.1.beyond h
        rw [flip_self, x] at y; simp at y
    cases c : R d j with
    | true => have := size_remove hj c; omega
    | false => have := size_add hj c; omega
  rw [put_other hde] at hd
  refine ⟨d,R d,hde,⟨(hR.1 d).1,hd⟩,?_⟩
  have f1 := h1.long (M := M) (k := k) fun _ h => h.1
  have f2 := (Play.flip hR hS ⟨e,j,rfl⟩ h3).long (M := M) (k := k) fun _ h => h.1
  have f3 : total (fun c => if c = d then diff M (P d) (R d) + diff M (R d) (Q d)
      else diff M (P c) (Q c)) ≤ differ M P R + differ M R Q := by
    rw [differ, differ, ← total_add]
    apply total_le
    intro c
    by_cases hc : c = d
    · rw [if_pos hc, hc]; exact Nat.le_refl _
    · rw [if_neg hc]; exact diff_triangle _ _ _ M
  have f4 := total_one (f := fun c => if c = d then diff M (P d) (R d) + diff M (R d) (Q d)
    else diff M (P c) (Q c)) (g := fun c => diff M (P c) (Q c)) d fun c hc => by simp [hc]
  simp only [if_true] at f4
  have f5 := diff_le_differ (M := M) P Q d
  have f6 : total (fun c => diff M (P c) (Q c)) = differ M P Q := rfl
  rw [f6] at f4
  have f7 := diff_triangle (P d) (R d) (Q d) M
  rw [relay]; omega

theorem least_exists {p : Nat → Prop} : ∀ n, p n → ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases h1 : ∃ m, m < n ∧ p m
    · obtain ⟨m,h2,h3⟩ := h1; exact ih m h2 h3
    · exact ⟨n,h,fun m hm => Nat.le_of_not_lt fun h2 => h1 ⟨m,h2,hm⟩⟩

/-- **Distance, second case.** If side `i` is stuck, the distance is the least length of a relay:
the number of changed gates plus the smallest detour of a helper through a full setting. -/
theorem distance_relay (hs : 2 ≤ s) (hP : Level M k P) (hQ : Level M k Q) {i : Fin s}
    (hi : Stuck M k P Q i) : ∃ d H, d ≠ i ∧ Full M k H ∧
      Distance (Level M k) P Q (relay M P Q d H) ∧
      ∀ e H', e ≠ i → Full M k H' → relay M P Q d H ≤ relay M P Q e H' := by
  have other : ∃ d : Fin s, d ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun h0 => by have : (1:Nat) = i.val := congrArg Fin.val h0; omega⟩
    · exact ⟨⟨0,by omega⟩,fun h0 => by have : (0:Nat) = i.val := congrArg Fin.val h0; omega⟩
  obtain ⟨d,hd⟩ := other
  obtain ⟨_,⟨d,H,h1,h2,rfl⟩,h3⟩ := least_exists
    (p := fun n => ∃ d H, d ≠ i ∧ Full M k H ∧ relay M P Q d H = n)
    _ ⟨d,P i,hd,⟨(hP.1 i).1,hi.1⟩,rfl⟩
  refine ⟨d,H,h1,h2,⟨relay_play hP hQ hi h1 h2,fun n h => ?_⟩,fun e H' he hH' =>
    h3 _ ⟨e,H',he,hH',rfl⟩⟩
  obtain ⟨e,H',h4,h5,h6⟩ := relay_needed hi h
  exact Nat.le_trans (h3 _ ⟨e,H',h4,h5,rfl⟩) h6

end

/-! ## Full settings of one strip -/

section
variable {M k i : Nat} {X Y H A B : Strip}

/-- Gates at the slots 0, 2, 4, ... (for `c = 0`) or at 1, 3, 5, ... (for `c = 1`), `k` of them. -/
def alt (c k : Nat) : Strip := fun i => decide (i % 2 = c ∧ i < 2 * k)

theorem alt_true {c : Nat} : alt c k i = true ↔ i % 2 = c ∧ i < 2 * k := by simp [alt]

theorem alt_fits {c : Nat} (h : 2 * k + c ≤ M) : Fits M (alt c k) := by
  intro i hi
  rw [alt_true] at hi
  refine ⟨by omega,?_⟩
  cases e : alt c k (i+1) with
  | false => rfl
  | true => rw [alt_true] at e; omega

theorem alt_count {c : Nat} (hc : c < 2) (k : Nat) : ∀ j, j ≤ k → cnt (alt c k) (2*j) = j
  | 0, _ => rfl
  | j+1, h => by
    rw [show 2 * (j+1) = 2*j+1+1 by omega, cnt, cnt, alt_count hc k j (by omega)]
    have h1 : alt c k (2*j) = decide (c = 0) := by
      rw [Bool.eq_iff_iff, alt_true, decide_eq_true_iff]; omega
    have h2 : alt c k (2*j+1) = decide (c = 1) := by
      rw [Bool.eq_iff_iff, alt_true, decide_eq_true_iff]; omega
    rw [h1, h2]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp

theorem cnt_beyond {f : Nat → Bool} {n : Nat} (h : ∀ i, n ≤ i → f i = false) : ∀ m, cnt f (n+m) = cnt f n
  | 0 => rfl
  | m+1 => by rw [← Nat.add_assoc, cnt, cnt_beyond h m, h _ (by omega)]; rfl

theorem alt_size {c : Nat} (hc : c < 2) (h : 2 * k ≤ M) : size M (alt c k) = k := by
  rw [size, show M = 2*k + (M - 2*k) by omega, cnt_beyond, alt_count hc k k (Nat.le_refl _)]
  intro i hi
  cases e : alt c k i with
  | false => rfl
  | true => rw [alt_true] at e; omega

theorem empty_fits (M : Nat) : Fits M fun _ => false := fun _ h => by simp at h
theorem empty_size (M : Nat) : size M (fun _ => false) = 0 := by
  have := diff_self (fun _ => false) M
  rwa [diff_empty] at this

/-- Two slots hold at most one gate. -/
theorem pair_bound (h : Fits M X) : ∀ j, cnt X (2*j) ≤ j
  | 0 => Nat.le_refl _
  | j+1 => by
    have := pair_bound h j
    rw [show 2 * (j+1) = 2*j+1+1 by omega, cnt, cnt]
    cases e : X (2*j) with
    | true => rw [(h _ e).2]; simp; omega
    | false => cases X (2*j+1) <;> simp <;> omega

/-- A strip with a full side has at least `2k` slots. -/
theorem Full.room (h : Full M k H) : 2 * k ≤ M := by
  have h1 := pair_bound h.1 ((M+1)/2)
  have h2 := h.2
  rcases Nat.lt_or_ge M (2*k) with h3 | h3
  · -- the last slot holds no gate that starts there
    exfalso
    rw [size] at h2
    rcases Nat.mod_two_eq_zero_or_one M with e | e
    · rw [show 2 * ((M+1)/2) = M by omega] at h1; omega
    · have h4 := pair_bound h.1 (M/2)
      have h5 : cnt H M = cnt H (2*(M/2)) := by
        conv => lhs; rw [show M = 2*(M/2)+1 by omega]
        rw [cnt]
        have : H (2*(M/2)) = false := by
          cases e' : H (2*(M/2)) with
          | false => rfl
          | true => have := (h.1 _ e').1; omega
        rw [this]; rfl
      omega
  · exact h3

/-- With `2k` slots there is only one full setting: the gates at 0, 2, 4, ... -/
theorem full_unique (h : Full (2*k) k H) : H = alt 0 k := by
  have main : ∀ j, j ≤ k → cnt H (2*j) = j → (j = 0 ∨ H (2*j-1) = false) →
      ∀ i, i < 2*j → H i = alt 0 k i := by
    intro j
    induction j with
    | zero => intro _ _ _ i hi; omega
    | succ j ih =>
      intro hj hc hl i hi
      have hl : H (2*j+1) = false := by rcases hl with h0 | h0
                                        · omega
                                        · rwa [show 2*(j+1)-1 = 2*j+1 by omega] at h0
      rw [show 2 * (j+1) = 2*j+1+1 by omega, cnt, cnt, hl] at hc
      have b := pair_bound h.1 j
      have h1 : H (2*j) = true := by
        cases e : H (2*j) with
        | true => rfl
        | false => rw [e] at hc; simp at hc; omega
      rw [h1] at hc
      have h2 : j = 0 ∨ H (2*j-1) = false := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · exact .inl h0
        · right
          cases e : H (2*j-1) with
          | false => rfl
          | true =>
            have := (h.1 _ e).2
            rw [show 2*j-1+1 = 2*j by omega, h1] at this; simp at this
      have h3 := ih (by omega) (by simp at hc; omega) h2
      rcases (show i < 2*j ∨ i = 2*j ∨ i = 2*j+1 by omega) with h4 | rfl | rfl
      · exact h3 i h4
      · rw [h1]; symm; rw [alt_true]; omega
      · rw [hl]; symm
        cases e : alt 0 k (2*j+1) with
        | false => rfl
        | true => rw [alt_true] at e; omega
  funext i
  rcases Nat.lt_or_ge i (2*k) with h1 | h1
  · refine main k (Nat.le_refl _) h.2 ?_ i h1
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact .inl h0
    · right
      cases e : H (2*k-1) with
      | false => rfl
      | true => have := (h.1 _ e).1; omega
  · rw [h.1.beyond h1, (alt_fits (c := 0) (Nat.le_refl _)).beyond h1]

/-! ## A helper never pays more than `2k` -/

/-- Between two sets of gate positions, one inside the other, there is a set of every size. -/
theorem between (M : Nat) (B : Strip) : ∀ n (A : Strip), (∀ i, A i = true → B i = true) →
    cnt A M + n ≤ cnt B M → ∃ H : Strip, (∀ i, A i = true → H i = true) ∧
      (∀ i, H i = true → B i = true) ∧ cnt H M = cnt A M + n
  | 0, A, h, _ => ⟨A,fun _ h => h,h,rfl⟩
  | n+1, A, h, hn => by
    have : ∃ i, i < M ∧ B i = true ∧ A i = false := by
      apply Classical.byContradiction
      intro h0
      have : cnt B M ≤ cnt A M := cnt_mono fun i hi hb => by
        cases e : A i with
        | true => rfl
        | false => exact absurd ⟨i,hi,hb,e⟩ h0
      omega
    obtain ⟨i,hi,hb,ha⟩ := this
    have s := size_add hi ha
    simp only [size] at s
    obtain ⟨H,h1,h2,h3⟩ := between M B n (flip i A) (fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hb
      · rw [flip_other e] at hj; exact h j hj) (by omega)
    refine ⟨H,fun j hj => h1 j ?_,h2,by omega⟩
    have e : j ≠ i := by rintro rfl; rw [ha] at hj; simp at hj
    rw [flip_other e]; exact hj

/-- Common gates are saved twice. -/
theorem diff_common (X H : Strip) : ∀ M,
    diff M X H + 2 * cnt (fun i => X i && H i) M = size M X + size M H
  | 0 => rfl
  | M+1 => by
    have := diff_common X H M
    simp only [diff, size, cnt] at *
    cases X M <;> cases H M <;> simp <;> omega

theorem cnt_or_le (X Y H : Strip) (h : ∀ i, H i = true → X i = true ∨ Y i = true) : ∀ M,
    cnt H M ≤ cnt (fun i => X i && H i) M + cnt (fun i => Y i && H i) M
  | 0 => Nat.le_refl _
  | M+1 => by
    have := cnt_or_le X Y H h M
    have h1 := h M
    simp only [cnt] at *
    revert h1
    cases X M <;> cases Y M <;> cases H M <;> simp <;> omega

/-- The gates at even and at odd slots. -/
theorem cnt_parity (X : Strip) : ∀ M, cnt X M =
    cnt (fun i => X i && decide (i % 2 = 0)) M + cnt (fun i => X i && decide (i % 2 = 1)) M
  | 0 => rfl
  | M+1 => by
    have := cnt_parity X M
    simp only [cnt] at *
    rcases Nat.mod_two_eq_zero_or_one M with e | e <;> rw [e] <;> cases X M <;> simp <;> omega

/-- The step for one parity class that carries at least half of the gates. -/
theorem detour_class {c : Nat} (hc : c < 2) (hM : 2 * k + 1 ≤ M) (hX : Fits M X) (hY : Fits M Y)
    (h1 : size M X ≤ k) (h2 : size M Y ≤ k)
    (half : size M X + size M Y ≤ 2 * (cnt (fun i => X i && decide (i % 2 = c)) M +
      cnt (fun i => Y i && decide (i % 2 = c)) M)) :
    ∃ H, Full M k H ∧ diff M X H + diff M H Y ≤ 2 * k := by
  -- all gate positions of the class, and those that are used
  let B : Strip := fun i => decide (i % 2 = c ∧ i + 1 < M)
  let A : Strip := fun i => (X i || Y i) && decide (i % 2 = c)
  have hB : ∀ i, B i = true ↔ i % 2 = c ∧ i + 1 < M := fun i => by simp [B]
  have hA : ∀ i, A i = true ↔ (X i = true ∨ Y i = true) ∧ i % 2 = c := fun i => by simp [A]
  have hAB : ∀ i, A i = true → B i = true := by
    intro i hi
    obtain ⟨h3,h4⟩ := (hA i).mp hi
    refine (hB i).mpr ⟨h4,?_⟩
    rcases h3 with h3 | h3
    · exact (hX i h3).1
    · exact (hY i h3).1
  have big : k ≤ cnt B M := by
    have a := alt_size (M := M) hc (show 2 * k ≤ M by omega)
    conv => lhs; rw [← a]
    exact cnt_mono fun i _ hi => (hB i).mpr (by rw [alt_true] at hi; omega)
  have fits : ∀ H : Strip, (∀ i, H i = true → B i = true) → Fits M H := by
    intro H h i hi
    have h3 := (hB i).mp (h i hi)
    refine ⟨h3.2,?_⟩
    cases e : H (i+1) with
    | false => rfl
    | true => have := (hB _).mp (h _ e); omega
  have finish : ∀ H : Strip, (∀ i, H i = true → B i = true) → cnt H M = k →
      size M X + size M Y ≤ 2 * (cnt (fun i => X i && H i) M + cnt (fun i => Y i && H i) M) →
      ∃ H, Full M k H ∧ diff M X H + diff M H Y ≤ 2 * k := by
    intro H h3 h4 h5
    refine ⟨H,⟨fits H h3,h4⟩,?_⟩
    have a := diff_common X H M
    have b := diff_common Y H M
    have e : size M H = k := h4
    rw [diff_comm H Y]; omega
  rcases Nat.lt_or_ge (cnt A M) k with h3 | h3
  · -- few positions are used: keep them all
    obtain ⟨H,h4,h5,h6⟩ := between M B (k - cnt A M) A hAB (by omega)
    apply finish H h5 (by omega)
    have same : ∀ Z : Strip, (∀ i, Z i = true → X i = true ∨ Y i = true) →
        cnt (fun i => Z i && decide (i % 2 = c)) M ≤ cnt (fun i => Z i && H i) M := by
      intro Z hZ
      apply cnt_mono
      intro i _ hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      exact ⟨hi.1,h4 i ((hA i).mpr ⟨hZ i hi.1,hi.2⟩)⟩
    have a := same X fun _ h => .inl h
    have b := same Y fun _ h => .inr h
    omega
  · -- many positions are used: each of `k` of them saves something
    obtain ⟨H,_,h5,h6⟩ := between M A k (fun _ => false) (fun _ h => by simp at h)
      (by have := empty_size M; rw [size] at this; omega)
    have h7 : cnt H M = k := by have := empty_size M; rw [size] at this; omega
    apply finish H (fun i hi => hAB i (h5 i hi)) h7
    have := cnt_or_le X Y H (fun i hi => ((hA i).mp (h5 i hi)).1) M
    omega

/-- **Every helper can be led through a full setting in at most `2k` flips**, if the strip has more
than `2k` slots. -/
theorem short_detour (hM : 2 * k + 1 ≤ M) (hX : Fits M X) (hY : Fits M Y) (h1 : size M X ≤ k)
    (h2 : size M Y ≤ k) : ∃ H, Full M k H ∧ diff M X H + diff M H Y ≤ 2 * k := by
  have a := cnt_parity X M
  have b := cnt_parity Y M
  have a' : size M X = cnt X M := rfl
  have b' : size M Y = cnt Y M := rfl
  by_cases h : size M X + size M Y ≤ 2 * (cnt (fun i => X i && decide (i % 2 = 0)) M +
      cnt (fun i => Y i && decide (i % 2 = 0)) M)
  · exact detour_class (c := 0) (by omega) hM hX hY h1 h2 h
  · exact detour_class (c := 1) (by omega) hM hX hY h1 h2 (by omega)

end

/-! ## The largest distance -/

section
variable {s M k m n : Nat} {P Q : Board s}

/-- A setting with largest number `k` needs strips with at least `2k` slots. -/
theorem Level.room (h : Level M k P) : 2 * k ≤ M := by
  obtain ⟨d,hd⟩ := h.2
  exact Full.room ⟨(h.1 d).1,hd⟩

/-- **The rule never forbids a change for good**, if the board has at least two sides. -/
theorem always (hs : 2 ≤ s) (hP : Level M k P) (hQ : Level M k Q) :
    ∃ m, Distance (Level M k) P Q m := by
  by_cases h : ∃ i, Stuck M k P Q i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨d,H,_,_,h1,_⟩ := distance_relay hs hP hQ hi
    exact ⟨_,h1⟩
  · exact ⟨_,distance_plain hP hQ h⟩

theorem Distance.unique {L : Board s → Prop} (h : Distance L P Q m) (h' : Distance L P Q n) :
    m = n := Nat.le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- With exactly `2k` slots no side is ever stuck. -/
theorem tight_plain (hP : Level (2*k) k P) (hQ : Level (2*k) k Q) :
    Distance (Level (2*k) k) P Q (differ (2*k) P Q) := by
  apply distance_plain hP hQ
  rintro ⟨i,h1,h2,h3,_⟩
  exact h3 (by rw [full_unique ⟨(hP.1 i).1,h1⟩, full_unique ⟨(hQ.1 i).1,h2⟩])

/-- **At most `2k` extra flips.** -/
theorem extra_at_most (hP : Level M k P) (hQ : Level M k Q) (h : Distance (Level M k) P Q m) :
    differ M P Q ≤ m ∧ m ≤ differ M P Q + 2 * k := by
  refine ⟨h.1.long fun _ h => h.1,?_⟩
  by_cases h1 : ∃ i, Stuck M k P Q i
  · obtain ⟨i,hi⟩ := h1
    obtain ⟨d,_,hd,_,_⟩ := relay_needed hi h.1
    rcases Nat.lt_or_ge (2*k) M with h2 | h2
    · obtain ⟨H,h3,h4⟩ := short_detour h2 (hP.1 d).1 (hQ.1 d).1 (hP.1 d).2 (hQ.1 d).2
      have := h.2 _ (relay_play hP hQ hi hd h3)
      rw [relay] at this; omega
    · have e : M = 2 * k := Nat.le_antisymm h2 hP.room
      subst e
      rw [h.unique (tight_plain hP hQ)]; omega
  · rw [h.unique (distance_plain hP hQ h1)]; omega

/-- With more than `2k` slots no two settings are further apart than `2k` flips for each side. -/
theorem distance_wide (hM : 2 * k + 1 ≤ M) (hP : Level M k P) (hQ : Level M k Q)
    (h : Distance (Level M k) P Q m) : m ≤ s * (2 * k) := by
  have each : ∀ d, diff M (P d) (Q d) ≤ 2 * k := fun d => by
    have := diff_le_sizes (P d) (Q d) M
    have := (hP.1 d).2
    have := (hQ.1 d).2
    omega
  by_cases h1 : ∃ i, Stuck M k P Q i
  · obtain ⟨i,hi⟩ := h1
    obtain ⟨d,_,hd,_,_⟩ := relay_needed hi h.1
    obtain ⟨H,h3,h4⟩ := short_detour hM (hP.1 d).1 (hQ.1 d).1 (hP.1 d).2 (hQ.1 d).2
    have h5 := h.2 _ (relay_play hP hQ hi hd h3)
    have h6 : total (fun e => if e = d then diff M (P d) H + diff M H (Q d)
        else diff M (P e) (Q e)) ≤ s * (2 * k) := by
      rw [← total_const]
      apply total_le
      intro e
      by_cases he : e = d
      · rw [if_pos he]; exact h4
      · rw [if_neg he]; exact each e
    have h7 := total_one (f := fun e => if e = d then diff M (P d) H + diff M H (Q d)
      else diff M (P e) (Q e)) (g := fun e => diff M (P e) (Q e)) d fun e he => by simp [he]
    simp only [if_true] at h7
    have h8 : total (fun e => diff M (P e) (Q e)) = differ M P Q := rfl
    have h9 := diff_triangle (P d) H (Q d) M
    rw [h8] at h7
    rw [relay] at h5; omega
  · rw [h.unique (distance_plain hP hQ h1), ← total_const]
    exact total_le each

/-- With exactly `2k` slots the bound is one flip less for each side. -/
theorem distance_tight (hk : 1 ≤ k) (hP : Level (2*k) k P) (hQ : Level (2*k) k Q)
    (h : Distance (Level (2*k) k) P Q m) : m ≤ s * (2 * k - 1) := by
  rw [h.unique (tight_plain hP hQ), ← total_const (2*k-1) s]
  apply total_le
  intro d
  have h1 := diff_le_sizes (P d) (Q d) (2*k)
  have h2 := hP.1 d
  have h3 := hQ.1 d
  by_cases h4 : size (2*k) (P d) = k ∧ size (2*k) (Q d) = k
  · rw [full_unique ⟨h2.1,h4.1⟩, full_unique ⟨h3.1,h4.2⟩, diff_self]; omega
  · omega

/-- `b` is the largest distance between two settings under the rule. -/
def Largest (s M k b : Nat) : Prop :=
  (∀ P Q : Board s, Level M k P → Level M k Q → ∃ m, Distance (Level M k) P Q m ∧ m ≤ b) ∧
  ∃ P Q : Board s, Level M k P ∧ Level M k Q ∧ Distance (Level M k) P Q b

theorem alt_apart (k k' : Nat) (i : Nat) (h : alt 0 k i = true) : alt 1 k' i = false := by
  rw [alt_true] at h
  cases e : alt 1 k' i with
  | false => rfl
  | true => rw [alt_true] at e; omega

/-- **The largest distance with more than `2k` slots** is `2k` for each side. -/
theorem largest_wide (hs : 2 ≤ s) (hM : 2 * k + 1 ≤ M) : Largest s M k (s * (2 * k)) := by
  constructor
  · intro P Q hP hQ
    obtain ⟨m,h⟩ := always hs hP hQ
    exact ⟨m,h,distance_wide hM hP hQ h⟩
  · have a : Level M k (fun _ : Fin s => alt 0 k) :=
      ⟨fun _ => ⟨alt_fits (by omega),by rw [alt_size (by omega) (by omega)]; exact Nat.le_refl _⟩,
        ⟨0,by omega⟩,alt_size (by omega) (by omega)⟩
    have b : Level M k (fun _ : Fin s => alt 1 k) :=
      ⟨fun _ => ⟨alt_fits (by omega),by rw [alt_size (by omega) (by omega)]; exact Nat.le_refl _⟩,
        ⟨0,by omega⟩,alt_size (by omega) (by omega)⟩
    refine ⟨_,_,a,b,?_⟩
    obtain ⟨m,h⟩ := always hs a b
    have h1 := distance_wide hM a b h
    have h2 := h.1.long (M := M) (k := k) fun _ h => h.1
    have h3 : differ M (fun _ : Fin s => alt 0 k) (fun _ => alt 1 k) = s * (2 * k) := by
      rw [differ, ← total_const]
      apply total_congr
      intro _
      rw [diff_disjoint (alt_apart k k), alt_size (by omega) (by omega),
        alt_size (by omega) (by omega)]; omega
    have : m = s * (2 * k) := by omega
    rw [← this]; exact h

/-- **The largest distance with exactly `2k` slots** is `2k-1` for each side. -/
theorem largest_tight (hs : 2 ≤ s) (hk : 1 ≤ k) : Largest s (2*k) k (s * (2 * k - 1)) := by
  constructor
  · intro P Q hP hQ
    obtain ⟨m,h⟩ := always hs hP hQ
    exact ⟨m,h,distance_tight hk hP hQ h⟩
  · have full : Fits (2*k) (alt 0 k) ∧ size (2*k) (alt 0 k) = k :=
      ⟨alt_fits (by omega),alt_size (by omega) (by omega)⟩
    have less : Fits (2*k) (alt 1 (k-1)) ∧ size (2*k) (alt 1 (k-1)) = k - 1 :=
      ⟨alt_fits (by omega),alt_size (by omega) (by omega)⟩
    let P : Board s := fun d => if d.val % 2 = 0 then alt 0 k else alt 1 (k-1)
    let Q : Board s := fun d => if d.val % 2 = 0 then alt 1 (k-1) else alt 0 k
    have a : Level (2*k) k P := by
      refine ⟨fun d => ?_,⟨0,by omega⟩,full.2⟩
      show Fits _ (if _ then _ else _) ∧ size _ (if _ then _ else _) ≤ k
      split
      · exact ⟨full.1,by omega⟩
      · exact ⟨less.1,by omega⟩
    have b : Level (2*k) k Q := by
      refine ⟨fun d => ?_,⟨1,by omega⟩,full.2⟩
      show Fits _ (if _ then _ else _) ∧ size _ (if _ then _ else _) ≤ k
      split
      · exact ⟨less.1,by omega⟩
      · exact ⟨full.1,by omega⟩
    refine ⟨P,Q,a,b,?_⟩
    have h := tight_plain a b
    have h3 : differ (2*k) P Q = s * (2 * k - 1) := by
      rw [differ, ← total_const (2*k-1) s]
      apply total_congr
      intro d
      have e := diff_disjoint (alt_apart k (k-1)) (2*k)
      rw [full.2, less.2] at e
      show diff _ (if _ then _ else _) (if _ then _ else _) = _
      split
      · omega
      · rw [diff_comm]; omega
    rw [h3] at h; exact h

/-- **The board of the note has four sides.** The largest distance is `8k` with more than `2k` slots
and `8k-4` with exactly `2k` slots. With fewer slots there is no setting at all. -/
theorem four_sides (hk : 1 ≤ k) :
    (∀ M, 2 * k + 1 ≤ M → Largest 4 M k (8 * k)) ∧ Largest 4 (2*k) k (8 * k - 4) ∧
    ∀ M, M < 2 * k → ¬ ∃ P : Board 4, Level M k P := by
  refine ⟨fun M hM => ?_,?_,?_⟩
  · have := largest_wide (s := 4) (by omega) hM
    rwa [show 4 * (2 * k) = 8 * k by omega] at this
  · have := largest_tight (s := 4) (by omega) hk
    rwa [show 4 * (2 * k - 1) = 8 * k - 4 by omega] at this
  · rintro M hM ⟨P,hP⟩
    have := hP.room; omega

/-! ## Two changed gates and a long detour -/

/-- Side 0 holds `k` gates at the slots 0, 2, ..., 2k-2, the other sides are empty. -/
def before (s k : Nat) : Board s := fun d => if d.val = 0 then alt 0 k else fun _ => false
/-- The same with the last gate one slot further, at 2k-1. -/
def after (s k : Nat) : Board s := fun d =>
  if d.val = 0 then flip (2*k-1) (flip (2*k-2) (alt 0 k)) else fun _ => false

theorem after_side (hk : 1 ≤ k) : Full (2*k+1) k (flip (2*k-1) (flip (2*k-2) (alt 0 k))) ∧
    diff (2*k+1) (alt 0 k) (flip (2*k-1) (flip (2*k-2) (alt 0 k))) = 2 := by
  have f : Fits (2*k+1) (alt 0 k) := alt_fits (by omega)
  have a : alt 0 k (2*k-2) = true := by rw [alt_true]; omega
  have b : alt 0 k (2*k-1) = false := by
    cases e : alt 0 k (2*k-1) with
    | false => rfl
    | true => rw [alt_true] at e; omega
  have c : flip (2*k-2) (alt 0 k) (2*k-1) = false := by rw [flip_other (by omega)]; exact b
  have s0 := alt_size (c := 0) (k := k) (M := 2*k+1) (by omega) (by omega)
  have s1 := size_remove (M := 2*k+1) (by omega) a
  have s2 := size_add (M := 2*k+1) (by omega) c
  have g := f.remove a
  refine ⟨⟨?_,by omega⟩,?_⟩
  · intro j hj
    by_cases e : j = 2*k-1
    · subst e
      refine ⟨by omega,?_⟩
      rw [flip_other (by omega), flip_other (by omega)]
      cases e : alt 0 k (2*k-1+1) with
      | false => rfl
      | true => rw [alt_true] at e; omega
    · rw [flip_other e] at hj
      obtain ⟨h1,h2⟩ := g j hj
      refine ⟨h1,?_⟩
      by_cases e' : j + 1 = 2*k-1
      · have e2 : j = 2*k-2 := by omega
        rw [e2, flip_self, a] at hj; simp at hj
      · rw [flip_other e']; exact h2
  · rw [diff_flip_closer (i := 2*k-2) (by omega), diff_flip_closer (i := 2*k-1) (by omega), diff_self]
    · rw [flip_self]; cases flip (2*k-2) (alt 0 k) (2*k-1) <;> simp
    · rw [flip_other (by omega), flip_self]; cases alt 0 k (2*k-2) <;> simp

/-- **Two changed gates can cost `2k+2` flips.** On strips with `2k+1` slots the settings `before`
and `after` differ in two gate positions on one side. Under the rule their distance is `2k+2`. If the
rule only forbids more than `k` gates on a side, it is 2. -/
theorem two_gates (hs : 2 ≤ s) (hk : 1 ≤ k) :
    Level (2*k+1) k (before s k) ∧ Level (2*k+1) k (after s k) ∧
    differ (2*k+1) (before s k) (after s k) = 2 ∧
    Distance (Level (2*k+1) k) (before s k) (after s k) (2*k+2) ∧
    Distance (AtMost (2*k+1) k) (before s k) (after s k) 2 := by
  obtain ⟨⟨fA,sA⟩,two⟩ := after_side hk
  have fB : Fits (2*k+1) (alt 0 k) := alt_fits (by omega)
  have sB := alt_size (c := 0) (k := k) (M := 2*k+1) (by omega) (by omega)
  have b0 : before s k ⟨0,by omega⟩ = alt 0 k := rfl
  have a0 : after s k ⟨0,by omega⟩ = flip (2*k-1) (flip (2*k-2) (alt 0 k)) := rfl
  have no : ∀ d : Fin s, d ≠ ⟨0,by omega⟩ → before s k d = (fun _ => false) ∧
      after s k d = (fun _ => false) := by
    intro d hd
    have : d.val ≠ 0 := fun h => hd (Fin.eq_of_val_eq h)
    simp [before, after, this]
  have lB : Level (2*k+1) k (before s k) := by
    refine ⟨fun d => ?_,⟨0,by omega⟩,by rw [b0]; exact sB⟩
    by_cases h : d = ⟨0,by omega⟩
    · rw [h, b0]; exact ⟨fB,by omega⟩
    · rw [(no d h).1, empty_size]; exact ⟨empty_fits _,by omega⟩
  have lA : Level (2*k+1) k (after s k) := by
    refine ⟨fun d => ?_,⟨0,by omega⟩,by rw [a0]; exact sA⟩
    by_cases h : d = ⟨0,by omega⟩
    · rw [h, a0]; exact ⟨fA,by omega⟩
    · rw [(no d h).2, empty_size]; exact ⟨empty_fits _,by omega⟩
  have total2 : differ (2*k+1) (before s k) (after s k) = 2 := by
    have := total_one (f := fun d => diff (2*k+1) (before s k d) (after s k d)) (g := fun _ => 0)
      (⟨0,by omega⟩ : Fin s) fun d hd => by
        dsimp only; rw [(no d hd).1, (no d hd).2, diff_self]
    simp only [b0, a0, two, total_const] at this
    rw [differ]; omega
  have stuck : Stuck (2*k+1) k (before s k) (after s k) ⟨0,by omega⟩ := by
    refine ⟨by rw [b0]; exact sB,by rw [a0]; exact sA,?_,fun d hd => ?_⟩
    · intro h; rw [b0, a0] at h
      rw [← h, diff_self] at two; omega
    · rw [(no d hd).1, (no d hd).2, empty_size]; omega
  refine ⟨lB,lA,total2,?_,?_⟩
  · obtain ⟨d,H,h1,h2,h3,_⟩ := distance_relay hs lB lA stuck
    have : relay (2*k+1) (before s k) (after s k) d H = 2 * k + 2 := by
      rw [relay, total2, (no d h1).1, (no d h1).2, diff_self, diff_comm H, diff_empty, h2.2]; omega
    rw [← this]; exact h3
  · have := loose_distance lB.1 lA.1
    rwa [total2] at this

end

/-! ## The best helper, slot by slot -/

/-- The larger of two values, where `none` means that there is none. -/
def larger : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

/-- The largest weight of `h` gates that fit in the first `t` slots, if a gate at `i` weighs `w i`.
The last two slots hold a gate or not. -/
def best (w : Nat → Nat) : Nat → Nat → Option Nat
  | _, 0 => some 0
  | 0, _+1 => none
  | 1, _+1 => none
  | t+2, h+1 => larger (best w (t+1) (h+1)) ((best w t h).map (· + w t))

/-- The weight of the gates below `t`. -/
def weight (w : Nat → Nat) (H : Strip) : Nat → Nat
  | 0 => 0
  | t+1 => weight w H t + (H t).toNat * w t

section
variable {M k t h v : Nat} {w : Nat → Nat} {X Y H : Strip}

theorem weight_congr {H' : Strip} : ∀ {t}, (∀ i, i < t → H i = H' i) → weight w H t = weight w H' t
  | 0, _ => rfl
  | t+1, h => by rw [weight, weight, weight_congr fun i hi => h i (by omega), h t (by omega)]

theorem weight_zero : ∀ t, cnt H t = 0 → weight w H t = 0
  | 0, _ => rfl
  | t+1, h => by
    have := cnt_zero h t (by omega)
    rw [cnt] at h
    rw [weight, weight_zero t (by omega), this]; simp

theorem larger_left {a b : Option Nat} {x : Nat} (h : ∃ v, a = some v ∧ x ≤ v) :
    ∃ v, larger a b = some v ∧ x ≤ v := by
  obtain ⟨v,rfl,h⟩ := h
  cases b with
  | none => exact ⟨v,rfl,h⟩
  | some b => exact ⟨_,rfl,Nat.le_trans h (Nat.le_max_left _ _)⟩

theorem larger_right {a b : Option Nat} {x : Nat} (h : ∃ v, b = some v ∧ x ≤ v) :
    ∃ v, larger a b = some v ∧ x ≤ v := by
  obtain ⟨v,rfl,h⟩ := h
  cases a with
  | none => exact ⟨v,rfl,h⟩
  | some a => exact ⟨_,rfl,Nat.le_trans h (Nat.le_max_right _ _)⟩

theorem larger_eq {a b : Option Nat} (h : larger a b = some v) : a = some v ∨ b = some v := by
  cases a with
  | none => cases b <;> exact .inr h
  | some a =>
    cases b with
    | none => exact .inl h
    | some b =>
      simp only [larger, Option.some.injEq] at h
      rcases Nat.le_total a b with h1 | h1
      · right; rw [← h, Nat.max_eq_right h1]
      · left; rw [← h, Nat.max_eq_left h1]

theorem best_none (w : Nat → Nat) : ∀ t, best w t 0 = some 0
  | 0 => rfl
  | 1 => rfl
  | _+2 => rfl

/-- No setting weighs more than `best`. -/
theorem best_upper {w : Nat → Nat} : ∀ t h H, Fits t H → cnt H t = h → ∃ v, best w t h = some v ∧ weight w H t ≤ v
  | t, 0, H, _, h0 => by rw [weight_zero t h0]; exact ⟨0,best_none w t,Nat.le_refl _⟩
  | 0, h+1, H, _, h0 => by simp [cnt] at h0
  | 1, h+1, H, hf, h0 => by
    have : H 0 = false := by
      cases e : H 0 with
      | false => rfl
      | true => have := (hf 0 e).1; omega
    simp [cnt, this] at h0
  | t+2, h+1, H, hf, h0 => by
    have last : H (t+1) = false := by
      cases e : H (t+1) with
      | false => rfl
      | true => have := (hf _ e).1; omega
    rw [best]
    rw [cnt, last] at h0
    rw [weight, last]
    simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul] at h0 ⊢
    cases e : H t with
    | false =>
      apply larger_left
      refine best_upper (t+1) (h+1) H (fun i hi => ⟨?_,(hf i hi).2⟩) h0
      have := (hf i hi).1
      have : i ≠ t := by rintro rfl; rw [e] at hi; simp at hi
      omega
    | true =>
      apply larger_right
      rw [cnt, e] at h0
      have same : ∀ i, i < t → H i = flip t H i := fun i hi => (flip_other (by omega) H).symm
      obtain ⟨v,h1,h2⟩ := best_upper (w := w) t h (flip t H) (fun i hi => by
          have hit : i ≠ t := by rintro rfl; rw [flip_self, e] at hi; simp at hi
          rw [flip_other hit] at hi
          obtain ⟨h3,h4⟩ := hf i hi
          have : i + 1 ≠ t := by rintro rfl; rw [h4] at e; simp at e
          have : i ≠ t + 1 := by rintro rfl; rw [last] at hi; simp at hi
          exact ⟨by omega,by rw [flip_other (by assumption)]; exact h4⟩)
        (by rw [← cnt_congr same]; simp at h0; omega)
      refine ⟨v + w t,by rw [h1]; rfl,?_⟩
      rw [weight, e, weight_congr same]; simp only [Bool.toNat_true, Nat.one_mul]; omega

/-- Some setting weighs as much as `best`. -/
theorem best_lower {w : Nat → Nat} : ∀ t h v, best w t h = some v → ∃ H, Fits t H ∧ cnt H t = h ∧ weight w H t = v
  | t, 0, v, h0 => by
    rw [best_none] at h0
    have := empty_size t
    exact ⟨fun _ => false,empty_fits t,this,by rw [weight_zero t this]; simpa using h0⟩
  | 0, h+1, v, h0 => by simp [best] at h0
  | 1, h+1, v, h0 => by simp [best] at h0
  | t+2, h+1, v, h0 => by
    rw [best] at h0
    rcases larger_eq h0 with h1 | h1
    · obtain ⟨H,h2,h3,h4⟩ := best_lower (t+1) (h+1) v h1
      have last := h2.beyond (Nat.le_refl _)
      exact ⟨H,fun i hi => ⟨by have := (h2 i hi).1; omega,(h2 i hi).2⟩,
        by rw [cnt, last, h3]; rfl,by rw [weight, last, h4]; simp⟩
    · obtain ⟨u,h5,h6⟩ := Option.map_eq_some'.mp h1
      obtain ⟨H,h2,h3,h4⟩ := best_lower t h u h5
      have l0 := h2.beyond (Nat.le_refl _)
      have l1 := h2.beyond (Nat.le_succ t)
      have same : ∀ i, i < t → flip t H i = H i := fun i hi => flip_other (by omega) H
      have f0 : flip t H t = true := by rw [flip_self, l0]; rfl
      have f1 : flip t H (t+1) = false := by rw [flip_other (by omega)]; exact l1
      refine ⟨flip t H,?_,?_,?_⟩
      · intro i hi
        by_cases e : i = t
        · subst e; exact ⟨by omega,f1⟩
        · rw [flip_other e] at hi
          obtain ⟨h7,h8⟩ := h2 i hi
          exact ⟨by omega,by rw [flip_other (by omega)]; exact h8⟩
      · rw [cnt, cnt, f0, f1, cnt_congr same, h3]; rfl
      · rw [weight, weight, f0, f1, weight_congr same, h4]; simpa using h6

/-- The weight of a gate for a helper that goes from `X` to `Y`: in how many of the two settings it
occurs. -/
def use (X Y : Strip) (i : Nat) : Nat := (X i).toNat + (Y i).toNat

theorem weight_use (X Y H : Strip) : ∀ t, weight (use X Y) H t =
    cnt (fun i => X i && H i) t + cnt (fun i => Y i && H i) t
  | 0 => rfl
  | t+1 => by
    have := weight_use X Y H t
    simp only [weight, cnt, use] at *
    cases X t <;> cases Y t <;> cases H t <;> simp <;> omega

/-- **The cheapest detour of a helper**, computed slot by slot. If `v` is the value of `best`, the
way from `X` through a full setting to `Y` costs at least `|X| + |Y| + 2k - 2v` flips, and some full
setting attains this. -/
theorem cheapest_detour (hv : best (use X Y) M k = some v) :
    (∃ H, Full M k H ∧ diff M X H + diff M H Y + 2 * v = size M X + size M Y + 2 * k) ∧
    ∀ H, Full M k H → size M X + size M Y + 2 * k ≤ diff M X H + diff M H Y + 2 * v := by
  have cost : ∀ H, Full M k H → diff M X H + diff M H Y + 2 * weight (use X Y) H M =
      size M X + size M Y + 2 * k := by
    intro H hH
    have a := diff_common X H M
    have b := diff_common Y H M
    rw [hH.2] at a b
    rw [weight_use, diff_comm H Y]; omega
  constructor
  · obtain ⟨H,h1,h2,h3⟩ := best_lower M k v hv
    exact ⟨H,⟨h1,h2⟩,by rw [← h3]; exact cost H ⟨h1,h2⟩⟩
  · intro H hH
    obtain ⟨u,h1,h2⟩ := best_upper (w := use X Y) M k H hH.1 hH.2
    rw [hv] at h1
    have : v = u := Option.some.inj h1
    have := cost H hH
    omega

/-- There is a value as soon as the strip has `2k` slots. -/
theorem best_exists (w : Nat → Nat) (h : 2 * k ≤ M) : ∃ v, best w M k = some v := by
  obtain ⟨v,h1,_⟩ := best_upper (w := w) M k (alt 0 k) (alt_fits (by omega)) (alt_size (by omega) h)
  exact ⟨v,h1⟩

/-- The length of the best relay with helper `d`. Everything in it can be computed. -/
def helperPrice {s : Nat} (M k : Nat) (P Q : Board s) (d : Fin s) : Nat :=
  differ M P Q + (size M (P d) + size M (Q d) + 2 * k - 2 * (best (use (P d) (Q d)) M k).getD 0 -
    diff M (P d) (Q d))

/-- **Distance, second case, as a number.** If side `i` is stuck, the distance is the smallest
`helperPrice` of another side. -/
theorem distance_value {s : Nat} {P Q : Board s} (hs : 2 ≤ s) (hP : Level M k P) (hQ : Level M k Q)
    {i : Fin s} (hi : Stuck M k P Q i) : ∃ d, d ≠ i ∧
      Distance (Level M k) P Q (helperPrice M k P Q d) ∧
      ∀ e, e ≠ i → helperPrice M k P Q d ≤ helperPrice M k P Q e := by
  have price : ∀ e, (∃ H, Full M k H ∧ relay M P Q e H = helperPrice M k P Q e) ∧
      ∀ H, Full M k H → helperPrice M k P Q e ≤ relay M P Q e H := by
    intro e
    obtain ⟨v,hv⟩ := best_exists (use (P e) (Q e)) hP.room
    obtain ⟨⟨H,h1,h2⟩,h3⟩ := cheapest_detour hv
    rw [helperPrice, hv]
    refine ⟨⟨H,h1,?_⟩,fun H' h' => ?_⟩
    · rw [relay, Option.getD_some]; omega
    · have := h3 H' h'
      rw [relay, Option.getD_some]; omega
  obtain ⟨d,H,h1,h2,h3,h4⟩ := distance_relay hs hP hQ hi
  obtain ⟨H',h5,h6⟩ := (price d).1
  have e : relay M P Q d H = helperPrice M k P Q d :=
    Nat.le_antisymm (h6 ▸ h4 d H' h1 h5) ((price d).2 H h2)
  refine ⟨d,h1,e ▸ h3,fun e' he => ?_⟩
  obtain ⟨H'',h7,h8⟩ := (price e').1
  rw [← e, ← h8]; exact h4 e' H'' he h7

end

end StripRelay
