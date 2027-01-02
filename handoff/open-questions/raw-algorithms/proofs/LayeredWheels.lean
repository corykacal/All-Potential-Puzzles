-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Puzzles built in layers

A machine is built in layers when every part sees the button and the parts before it, and never a
part behind it. A part is any finite device: for every input it has a rule that sends each of its
positions to a next one. One-way rules are allowed. `Layers m d A` is a row of `d` parts with at
most `m` positions each, and `A` is the set of buttons of the whole machine.

`Build C act` says that the machine `C` plays the button puzzle `act`. Every button of the puzzle is
answered by a fixed sequence of pushes of `C`, a reading turns places of `C` into positions of the
puzzle, and every position is shown. A blocked button asks nothing of the machine.

What is proved:

* `wheel_layers`. A wheel with n stops and one button can be built from d layers of at most m
  positions exactly when n is a product of d numbers from 1 to m. An odometer does it.
* `prime_wheel`. If n is prime, one layer needs n positions, however many layers there are.
* `no_finite_list`. For every m some wheel is out of reach. So no finite list of parts is enough.
* `fair_wheel`. The same holds when the names of the buttons are forgotten, one place may stand for
  several stops and only moves have to answer moves.
* `repetition`. In any puzzle built from d layers of at most m positions, a repeated sequence of
  buttons runs into a loop. The run-up is at most (m - 1) m^(d - 1) rounds, and the length of the
  loop divides a product of d numbers from 1 to m.
* `latches_stop`. If every part only keeps its position or forgets it, then a repeated sequence
  changes nothing after d rounds.
* `ratchet_layers`. A ratchet with n stops can be built from d layers of at most m positions exactly
  when n is at most (m - 1) m^(d - 1) + 1.
* `ratchet_latches`. From latches alone it needs exactly n - 1 of them.

What was known. F. Gécseg showed in 1965 that no finite set of automata is complete for products
without feedback. The theorem of Krohn and Rhodes (1965) names the parts that are needed. Lemma 5.7
of Borelli and others, On cascades of reset automata (STACS 2025), is a statement close to
`ratchet_latches`. See research/universal/layers_of_puzzles.md.
-/

namespace LayeredWheels

/-! ### Layers -/

inductive Layers (m : Nat) : Nat → Type → Type 1
  | done {A : Type} : Layers m 0 A
  | part {A : Type} {d : Nat} (k : Nat) (small : k ≤ m) (turn : A → Fin k → Fin k)
      (rest : Layers m d (A × Fin k)) : Layers m (d + 1) A

variable {m d n : Nat} {A B S : Type}

def Place : {d : Nat} → {A : Type} → Layers m d A → Type
  | _, _, .done => Unit
  | _, _, .part k _ _ rest => Fin k × Place rest

def push : {d : Nat} → {A : Type} → (C : Layers m d A) → A → Place C → Place C
  | _, _, .done, _, x => x
  | _, _, .part _ _ turn rest, a, x => (turn a x.1, push rest (a, x.1) x.2)

def pushes (C : Layers m d A) : List A → Place C → Place C
  | [], x => x
  | a :: w, x => pushes C w (push C a x)

structure Build (C : Layers m d A) (act : B → S → Option S) where
  word : B → List A
  read : Place C → Option S
  shows : ∀ s, ∃ x, read x = some s
  right : ∀ b x s t, read x = some s → act b s = some t → read (pushes C (word b) x) = some t

def OnlyLatches : {d : Nat} → {A : Type} → Layers m d A → Prop
  | _, _, .done => True
  | _, _, .part _ _ turn rest =>
    (∀ a, (∀ s, turn a s = s) ∨ (∀ s t, turn a s = turn a t)) ∧ OnlyLatches rest

/-! ### Products of small numbers -/

theorem dvd_diff {k a b : Nat} (ha : k ∣ a) (hb : k ∣ b) : k ∣ a - b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, (Nat.mul_sub_left_distrib k x y).symm⟩

inductive Split (m : Nat) : Nat → Nat → Prop
  | one : Split m 0 1
  | mul {d n q : Nat} : 0 < q → q ≤ m → Split m d n → Split m (d + 1) (q * n)

theorem Split.pos {c : Nat} (h : Split m d c) : 0 < c := by
  induction h with
  | one => exact Nat.one_pos
  | mul q _ _ ih => exact Nat.mul_pos q ih

theorem Split.dvd {c : Nat} (h : Split m d c) : ∀ {n}, n ∣ c → Split m d n := by
  induction h with
  | one =>
    intro n h
    rw [Nat.dvd_one.1 h]
    exact .one
  | @mul d c q pos le _ ih =>
    intro n h
    have g : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left _ pos
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_right q n
    have h1 : n ∣ Nat.gcd q n * c := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd h (Nat.dvd_mul_right n c)
    have h2 : r ∣ c := by
      apply Nat.dvd_of_mul_dvd_mul_left g
      rwa [← hr]
    rw [hr]
    exact .mul g (Nat.le_trans (Nat.gcd_le_left _ pos) le) (ih h2)

/-! ### One layer under a repeating input -/

/-- Pigeonhole. -/
theorem repeats {k : Nat} (x : Nat → Fin k) :
    ∃ i c, 0 < c ∧ i + c ≤ k ∧ x (i + c) = x i := by
  apply Classical.byContradiction
  intro no
  have inj : ∀ i j, i < j → j ≤ k → x i ≠ x j := by
    intro i j lt le e
    exact no ⟨i, j - i, by omega, by omega, by rw [Nat.add_sub_cancel' (Nat.le_of_lt lt), e]⟩
  have key : ∀ k (y : Nat → Nat), (∀ i, i ≤ k → y i < k) →
      ∃ i j, i < j ∧ j ≤ k ∧ y i = y j := by
    intro k
    induction k with
    | zero => intro y h; exact absurd (h 0 (Nat.le_refl _)) (Nat.not_lt_zero _)
    | succ k ih =>
      intro y h
      apply Classical.byContradiction
      intro none
      have ne : ∀ i, i ≤ k → y i ≠ y (k + 1) := fun i hi e => none ⟨i, k + 1, by omega, by omega, e⟩
      have last := h (k + 1) (Nat.le_refl _)
      obtain ⟨i, j, lt, le, e⟩ := ih (fun i : Nat => (if y i < y (k + 1) then y i else Nat.pred (y i) : Nat)) (by
        intro i hi
        have a := h i (by omega)
        have b := ne i hi
        show (if y i < y (k + 1) then y i else Nat.pred (y i)) < k
        rw [Nat.pred_eq_sub_one]
        split <;> omega)
      have a := ne i (by omega)
      have b := ne j le
      refine none ⟨i, j, lt, by omega, ?_⟩
      change (if y i < y (k + 1) then y i else Nat.pred (y i)) =
        (if y j < y (k + 1) then y j else Nat.pred (y j)) at e
      rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one] at e
      split at e <;> split at e <;> omega
  obtain ⟨i, j, lt, le, e⟩ := key k (fun i => (x i).val) (fun i _ => (x i).isLt)
  exact inj i j lt le (Fin.ext e)

/-- The places after `t` pushes, when push number `i` is `u i`. -/
def play (C : Layers m d A) (u : Nat → A) (x : Place C) : Nat → Place C
  | 0 => x
  | t + 1 => push C (u t) (play C u x t)

/-- The places of the first layer alone. -/
def front {k : Nat} (turn : A → Fin k → Fin k) (u : Nat → A) (s : Fin k) : Nat → Fin k
  | 0 => s
  | t + 1 => turn (u t) (front turn u s t)

theorem play_part {k : Nat} (small : k ≤ m) (turn : A → Fin k → Fin k)
    (rest : Layers m d (A × Fin k)) (u : Nat → A) (x : Place (.part k small turn rest)) :
    ∀ t, play (.part k small turn rest) u x t =
      (front turn u x.1 t, play rest (fun i => (u i, front turn u x.1 i)) x.2 t)
  | 0 => rfl
  | t + 1 => by
    have e := play_part small turn rest u x t
    have h : ∀ y, play (.part k small turn rest) u x t = y →
        play (.part k small turn rest) u x (t + 1) = push (.part k small turn rest) (u t) y :=
      fun y h => h ▸ rfl
    exact h _ e

/-- If two times agree, and the input agrees from then on, the layer agrees from then on. -/
theorem front_from {k : Nat} (turn : A → Fin k → Fin k) (u : Nat → A) (s : Fin k) {t p : Nat}
    (same : ∀ i, t ≤ i → u (i + p) = u i) (e : front turn u s (t + p) = front turn u s t) :
    ∀ i, t ≤ i → front turn u s (i + p) = front turn u s i := by
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction j with
  | zero => exact e
  | succ j ih =>
    have a : t + (j + 1) + p = (t + j + p) + 1 := by omega
    have b : t + (j + 1) = (t + j) + 1 := by omega
    rw [a, b]
    show turn _ _ = turn _ _
    rw [same _ (by omega), ih]

theorem same_mul {X : Type} {u : Nat → X} {t n : Nat} (same : ∀ i, t ≤ i → u (i + n) = u i) :
    ∀ c i, t ≤ i → u (i + n * c) = u i
  | 0, i, _ => by rw [Nat.mul_zero, Nat.add_zero]
  | c + 1, i, hi => by
    rw [Nat.mul_succ, ← Nat.add_assoc, same _ (by omega), same_mul same c i hi]

/-- The longest run-up that `d` layers can have, counted in rounds. -/
def reach (m : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (m - 1) * m ^ d

theorem reach_step {j c : Nat} (pos : 0 < c) (le : j + c ≤ m) :
    j + c * reach m d ≤ reach m (d + 1) := by
  cases d with
  | zero => simp only [reach, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]; omega
  | succ d =>
    show j + c * ((m - 1) * m ^ d) ≤ (m - 1) * m ^ (d + 1)
    have e : (m - 1) * m ^ (d + 1) = m * ((m - 1) * m ^ d) := by
      rw [Nat.pow_succ, Nat.mul_comm (m ^ d) m, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_comm (m - 1) m]
    rw [e]
    by_cases h : j = 0
    · subst h
      rw [Nat.zero_add]
      exact Nat.mul_le_mul_right _ (by omega)
    · have big : 1 ≤ (m - 1) * m ^ d :=
        Nat.mul_pos (by omega) (Nat.pos_pow_of_pos d (by omega))
      calc j + c * ((m - 1) * m ^ d)
          ≤ j * ((m - 1) * m ^ d) + c * ((m - 1) * m ^ d) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right j big) _
        _ = (j + c) * ((m - 1) * m ^ d) := (Nat.add_mul _ _ _).symm
        _ ≤ m * ((m - 1) * m ^ d) := Nat.mul_le_mul_right _ le

/-- **Layers under a repeating input.** -/
theorem settle : ∀ {d : Nat} {A : Type} (C : Layers m d A) (u : Nat → A) (x : Place C) (t n : Nat),
    0 < n → (∀ i, t ≤ i → u (i + n) = u i) →
    ∃ T c, t ≤ T ∧ T ≤ t + n * reach m d ∧ Split m d c ∧
      ∀ i, T ≤ i → play C u x (i + n * c) = play C u x i
  | _, _, .done, u, x, t, n, _, _ =>
    ⟨t, 1, Nat.le_refl _, Nat.le_add_right _ _, .one, fun i _ => rfl⟩
  | _, _, .part (d := d) k small turn rest, u, x, t, n, pos, same => by
    obtain ⟨j, c, hc, le, e⟩ := repeats fun j => front turn u x.1 (t + n * j)
    have first := front_from turn u x.1 (t := t + n * j) (p := n * c)
      (fun i hi => same_mul same c i (by have := Nat.le_add_right t (n * j); omega)) (by
        have a : t + n * j + n * c = t + n * (j + c) := by rw [Nat.mul_add, Nat.add_assoc]
        rw [a]
        exact e)
    obtain ⟨T, c', lo, hi, split, all⟩ := settle rest (fun i => (u i, front turn u x.1 i)) x.2
      (t + n * j) (n * c) (Nat.mul_pos pos hc) (fun i hi => by
        show (_, _) = (_, _)
        rw [first i hi, same_mul same c i (by have := Nat.le_add_right t (n * j); omega)])
    refine ⟨T, c * c', by omega, ?_, .mul hc (by omega) split, fun i h => ?_⟩
    · have a := Nat.mul_le_mul_left n (reach_step (d := d) hc (Nat.le_trans le small))
      rw [Nat.mul_add, ← Nat.mul_assoc] at a
      omega
    · rw [play_part, play_part, ← Nat.mul_assoc, all i h]
      have b := same_mul first c' i (by omega)
      rw [b]

/-- The same for latches. -/
theorem settle_latches : ∀ {d : Nat} {A : Type} (C : Layers m d A), OnlyLatches C →
    ∀ (u : Nat → A) (x : Place C) (t n : Nat), 0 < n → (∀ i, t ≤ i → u (i + n) = u i) →
    ∀ i, t + n * d ≤ i → play C u x (i + n) = play C u x i
  | _, _, .done, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .part (d := d) k small turn rest, only, u, x, t, n, pos, same, i, hi => by
    have step : ∀ (s : Fin k) t r,
        front turn u s (t + r) = front turn (fun i => u (t + i)) (front turn u s t) r := by
      intro s t r
      induction r with
      | zero => rfl
      | succ r ih => exact congrArg (turn (u (t + r))) ih
    -- Over one round the first layer keeps its place, or it forgets its place.
    have round : ∀ r, (∀ s s', front turn (fun i => u (t + i)) s r =
          front turn (fun i => u (t + i)) s' r) ∨
        (∀ s, front turn (fun i => u (t + i)) s r = s) := by
      intro r
      induction r with
      | zero => exact .inr fun _ => rfl
      | succ r ih =>
        rcases only.1 (u (t + r)) with keep | forget
        · rcases ih with h | h
          · exact .inl fun s s' => congrArg (turn (u (t + r))) (h s s')
          · exact .inr fun s => (keep _).trans (h s)
        · exact .inl fun s s' => forget _ _
    have again : (fun i => u (t + n + i)) = fun i => u (t + i) := by
      funext i
      rw [show t + n + i = t + i + n by omega]
      exact same _ (by omega)
    have first : ∀ i, t + n ≤ i → front turn u x.1 (i + n) = front turn u x.1 i := by
      rcases round n with forget | keep
      · refine front_from turn u x.1 (fun i h => same i (by omega)) ?_
        rw [step x.1 (t + n) n, again, forget _ (front turn u x.1 t), ← step]
      · intro i h
        refine front_from turn u x.1 same ?_ i (by omega)
        rw [step, keep]
    have deep := settle_latches rest only.2 (fun i => (u i, front turn u x.1 i)) x.2 (t + n) n pos
      (fun i h => by
        show (_, _) = (_, _)
        rw [first i h, same i (by omega)])
    rw [Nat.mul_succ] at hi
    rw [play_part, play_part, deep i (by omega), first i (by omega)]

/-! ### A puzzle under a repeated sequence of buttons -/

theorem pushes_append (C : Layers m d A) : ∀ (v w : List A) (x : Place C),
    pushes C (v ++ w) x = pushes C w (pushes C v x)
  | [], _, _ => rfl
  | a :: v, w, x => pushes_append C v w (push C a x)

/-- Play a sequence of buttons of the puzzle. The result is `none` if one of them is blocked. -/
def press (act : B → S → Option S) : List B → S → Option S
  | [], s => some s
  | b :: w, s => (act b s).bind (press act w)

theorem play_list (C : Layers m d A) (u : Nat → A) (x : Place C) : ∀ (w : List A) (t : Nat),
    (∀ i (h : i < w.length), u (t + i) = w[i]) →
    play C u x (t + w.length) = pushes C w (play C u x t)
  | [], _, _ => rfl
  | a :: w, t, h => by
    have e := play_list C u x w (t + 1) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [show t + 1 + i = t + (i + 1) by omega, this]
      rfl)
    have h0 : u t = a := h 0 (Nat.succ_pos _)
    show play C u x (t + (w.length + 1)) = pushes C w (push C a (play C u x t))
    rw [show t + (w.length + 1) = t + 1 + w.length by omega, e, ← h0]
    rfl

/-- The places after `j` rounds of a sequence of pushes. -/
def rounds (C : Layers m d A) (w : List A) (x : Place C) : Nat → Place C
  | 0 => x
  | j + 1 => pushes C w (rounds C w x j)

/-- Repeat the sequence forever. -/
def forever (w : List A) (pos : 0 < w.length) (i : Nat) : A := w[i % w.length]'(Nat.mod_lt _ pos)

theorem rounds_play (C : Layers m d A) (w : List A) (pos : 0 < w.length) (x : Place C) :
    ∀ j, play C (forever w pos) x (w.length * j) = rounds C w x j
  | 0 => rfl
  | j + 1 => by
    rw [Nat.mul_succ, play_list C _ x w, rounds_play C w pos x j]
    · rfl
    · intro i h
      have e : (w.length * j + i) % w.length = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      simp only [forever, e]

theorem forever_same (w : List A) (pos : 0 < w.length) (i : Nat) :
    forever w pos (i + w.length) = forever w pos i := by
  simp only [forever, Nat.add_mod_right]

theorem rounds_nil (C : Layers m d A) (x : Place C) : ∀ j, rounds C [] x j = x
  | 0 => rfl
  | j + 1 => rounds_nil C x j

/-- Padding with layers that do nothing. -/
theorem Split.pad (pos : 0 < m) : ∀ d, Split m d 1
  | 0 => .one
  | d + 1 => .mul (q := 1) (n := 1) Nat.one_pos pos (pad pos d)

theorem some_place_pos : ∀ {d : Nat} {A : Type} (C : Layers m d A), Place C → 0 < d → 0 < m
  | _, _, .done, _, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .part _ small _ _, x, _ => Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt) small

theorem split_one (C : Layers m d A) (x : Place C) : Split m d 1 := by
  cases d with
  | zero => exact .one
  | succ d => exact .pad (some_place_pos C x (Nat.succ_pos _)) _

theorem rounds_settle (C : Layers m d A) (w : List A) (x : Place C) :
    ∃ T c, T ≤ reach m d ∧ Split m d c ∧ ∀ j, T ≤ j → rounds C w x (j + c) = rounds C w x j := by
  by_cases pos : 0 < w.length
  · obtain ⟨T, c, _, hi, split, all⟩ := settle C (forever w pos) x 0 w.length pos
      (fun i _ => forever_same w pos i)
    refine ⟨reach m d, c, Nat.le_refl _, split, fun j h => ?_⟩
    rw [← rounds_play C w pos, ← rounds_play C w pos, Nat.mul_add]
    exact all _ (Nat.le_trans hi (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ h))
  · have e : w = [] := by
      cases w with
      | nil => rfl
      | cons a w => exact absurd (Nat.succ_pos _) pos
    subst e
    exact ⟨0, 1, Nat.zero_le _, split_one C x, fun j _ => by rw [rounds_nil, rounds_nil]⟩

theorem rounds_latches (C : Layers m d A) (only : OnlyLatches C) (w : List A) (x : Place C) :
    ∀ j, d ≤ j → rounds C w x (j + 1) = rounds C w x j := by
  intro j h
  by_cases pos : 0 < w.length
  · rw [← rounds_play C w pos, ← rounds_play C w pos, Nat.mul_succ]
    exact settle_latches C only (forever w pos) x 0 w.length pos
      (fun i _ => forever_same w pos i) _
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ h)
  · have e : w = [] := by
      cases w with
      | nil => rfl
      | cons a w => exact absurd (Nat.succ_pos _) pos
    subst e
    rw [rounds_nil, rounds_nil]

section build

variable {C : Layers m d A} {act : B → S → Option S}

/-- The pushes that answer a sequence of buttons. -/
def Build.answer (b : Build C act) : List B → List A
  | [] => []
  | c :: w => b.word c ++ b.answer w

theorem Build.follow (b : Build C act) : ∀ (w : List B) (x : Place C) (s t : S), b.read x = some s →
    press act w s = some t → b.read (pushes C (b.answer w) x) = some t
  | [], x, s, t, h, e => by rw [← e]; exact h
  | c :: w, x, s, t, h, e => by
    cases f : act c s with
    | none => rw [press, f] at e; cases e
    | some r =>
      rw [press, f] at e
      rw [Build.answer, pushes_append]
      exact b.follow w _ r t (b.right c x s r h f) e

theorem Build.follow_rounds (b : Build C act) (w : List B) (x : Place C) (s : Nat → S) (start : b.read x = some (s 0))
    (go : ∀ j, press act w (s j) = some (s (j + 1))) :
    ∀ j, b.read (rounds C (b.answer w) x j) = some (s j)
  | 0 => start
  | j + 1 => b.follow w _ _ _ (b.follow_rounds w x s start go j) (go j)

/-- **Every layered build bounds what repetition can do.** Repeat any sequence of buttons. -/
theorem repetition (b : Build C act) (w : List B) (s : Nat → S) (go : ∀ j, press act w (s j) = some (s (j + 1))) :
    ∃ T c, T ≤ reach m d ∧ Split m d c ∧ ∀ j, T ≤ j → s (j + c) = s j := by
  obtain ⟨x, hx⟩ := b.shows (s 0)
  obtain ⟨T, c, le, split, all⟩ := rounds_settle C (b.answer w) x
  refine ⟨T, c, le, split, fun j h => ?_⟩
  have e := b.follow_rounds w x s hx go
  have f := e (j + c)
  rw [all j h, e j] at f
  exact (Option.some.inj f).symm

/-- **With latches only, repetition stops having an effect.** -/
theorem latches_stop (b : Build C act) (only : OnlyLatches C) (w : List B) (s : Nat → S)
    (go : ∀ j, press act w (s j) = some (s (j + 1))) : ∀ j, d ≤ j → s (j + 1) = s j := by
  obtain ⟨x, hx⟩ := b.shows (s 0)
  intro j h
  have e := b.follow_rounds w x s hx go
  have f := e (j + 1)
  rw [rounds_latches C only _ x j h, e j] at f
  exact (Option.some.inj f).symm

end build

/-- If a sequence of buttons comes back after `n` rounds, and not before, then `n` is a product of
`d` numbers of size at most `m`. -/
theorem round_trip {C : Layers m d A} {act : B → S → Option S} (b : Build C act) (w : List B)
    (s : Nat → S) (go : ∀ j, press act w (s j) = some (s (j + 1)))
    (back : ∀ i j, s i = s j ↔ i % n = j % n) : Split m d n := by
  obtain ⟨T, c, _, split, all⟩ := repetition b w s go
  have e := (back _ _).1 (all T (Nat.le_refl T))
  have h1 := Nat.div_add_mod (T + c) n
  have h2 := Nat.div_add_mod T n
  have h3 : c = n * ((T + c) / n) - n * (T / n) := by omega
  apply split.dvd
  rw [h3]
  exact dvd_diff (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-! ### Wheels -/

/-- A wheel with `n` stops. Its one button turns it by one stop. -/
def wheel (n : Nat) : Unit → Fin n → Option (Fin n) :=
  fun _ s => some ⟨(s.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

/-- The number wheel of an odometer. It turns while `on` says so. -/
theorem odometer (h : Split m d n) : ∀ {A : Type} (on : A → Bool),
    ∃ (C : Layers m d A) (v : Place C → Nat), (∀ x, v x < n) ∧ (∀ x y, v x = v y → x = y) ∧
      (∀ r, r < n → ∃ x, v x = r) ∧
      ∀ a x, v (push C a x) = if on a then (v x + 1) % n else v x := by
  induction h with
  | one =>
    intro A on
    refine ⟨.done, fun _ => 0, fun _ => Nat.one_pos, fun _ _ _ => rfl,
      fun r h => ⟨(), (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm⟩, fun a x => ?_⟩
    cases on a <;> simp [Nat.mod_one]
  | @mul d n q pos le _ ih =>
    intro A on
    obtain ⟨C, v, lt, inj, onto, step⟩ :=
      ih (A := A × Fin q) fun p => on p.1 && decide (p.2.val + 1 = q)
    refine ⟨.part q le (fun a s => if on a then ⟨(s.val + 1) % q, Nat.mod_lt _ pos⟩ else s) C,
      fun (x : Fin q × Place C) => x.1.val + q * v x.2, fun x => ?_, fun x y e => ?_, fun r h => ?_, fun a x => ?_⟩
    · have h1 := x.1.isLt
      have h2 := Nat.mul_le_mul_left q (lt x.2)
      rw [Nat.mul_succ] at h2
      show x.1.val + q * v x.2 < q * n
      omega
    · have e' : x.1.val + q * v x.2 = y.1.val + q * v y.2 := e
      have h1 : x.1.val = y.1.val := by
        have := congrArg (· % q) e'
        simp only [Nat.add_mul_mod_self_left] at this
        rwa [Nat.mod_eq_of_lt x.1.isLt, Nat.mod_eq_of_lt y.1.isLt] at this
      have h2 : v x.2 = v y.2 := Nat.eq_of_mul_eq_mul_left pos (by omega)
      exact Prod.ext (Fin.ext h1) (inj _ _ h2)
    · obtain ⟨y, hy⟩ := onto (r / q) (Nat.div_lt_of_lt_mul h)
      refine ⟨(⟨r % q, Nat.mod_lt _ pos⟩, y), ?_⟩
      show r % q + q * v y = r
      rw [hy]
      exact Nat.mod_add_div r q
    · show (if on a then (⟨(x.1.val + 1) % q, _⟩ : Fin q) else x.1).val +
        q * v (push C (a, x.1) x.2) = _
      rw [step]
      cases h : on a with
      | false => simp
      | true =>
        have h1 := x.1.isLt
        by_cases c : x.1.val + 1 = q
        · simp only [if_true, c, decide_True, Bool.and_self, Nat.mod_self, Nat.zero_add]
          rw [show x.1.val + q * v x.2 + 1 = q * (v x.2 + 1) by rw [Nat.mul_succ]; omega,
            Nat.mul_mod_mul_left]
        · have h2 := Nat.mul_le_mul_left q (lt x.2)
          rw [Nat.mul_succ] at h2
          simp only [if_true, c, decide_False, Bool.and_false, Bool.false_eq_true, if_false]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega

/-- **A wheel with `n` stops can be built from `d` layers of at most `m` positions exactly when `n`
is a product of `d` numbers from 1 to `m`.** -/
theorem wheel_layers (pos : 0 < n) :
    (∃ (A : Type) (C : Layers m d A), Nonempty (Build C (wheel n))) ↔ Split m d n := by
  constructor
  · rintro ⟨A, C, ⟨b⟩⟩
    refine round_trip b [()] (fun j => ⟨j % n, Nat.mod_lt _ pos⟩) (fun j => ?_) (fun i j => ?_)
    · show some _ = some _
      congr 1
      exact Fin.ext (Nat.mod_add_mod j n 1)
    · exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  · intro h
    obtain ⟨C, v, lt, _, onto, step⟩ := odometer h (A := Unit) fun _ => true
    refine ⟨Unit, C, ⟨⟨fun _ => [()], fun x => some ⟨v x, lt x⟩, fun s => ?_, ?_⟩⟩⟩
    · obtain ⟨x, hx⟩ := onto s.val s.isLt
      exact ⟨x, congrArg some (Fin.ext hx)⟩
    · intro _ x s t hx ht
      rw [← ht]
      have e : v x = s.val := congrArg Fin.val (Option.some.inj hx)
      show some _ = some _
      congr 1
      apply Fin.ext
      show v (push C () x) = (s.val + 1) % n
      rw [step, e]
      rfl

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ q, q ∣ p → q = 1 ∨ q = p

theorem Split.factor {p : Nat} (h : Split m d p) (big : 2 ≤ p) : ∃ q, q ∣ p ∧ 2 ≤ q ∧ q ≤ m := by
  induction h with
  | one => omega
  | @mul _ n q pos le _ ih =>
    by_cases c : q = 1
    · subst c
      rw [Nat.one_mul] at big ⊢
      exact ih big
    · exact ⟨q, Nat.dvd_mul_right _ _, by omega, le⟩

/-- **A wheel with a prime number of stops needs a layer with that many positions.** -/
theorem prime_wheel {p : Nat} (prime : Prime p) :
    (∃ (d : Nat) (A : Type) (C : Layers m d A), Nonempty (Build C (wheel p))) ↔ p ≤ m := by
  have pos : 0 < p := Nat.lt_of_lt_of_le Nat.two_pos prime.1
  constructor
  · rintro ⟨d, A, C, h⟩
    obtain ⟨q, div, two, le⟩ := ((wheel_layers pos).1 ⟨A, C, h⟩).factor prime.1
    rcases prime.2 q div with e | e
    · omega
    · exact e ▸ le
  · intro le
    refine ⟨1, (wheel_layers pos).2 ?_⟩
    have := Split.mul pos le .one
    rwa [Nat.mul_one] at this

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos _) (fact_pos n)

theorem dvd_fact {q : Nat} (pos : 0 < q) : ∀ {n}, q ≤ n → q ∣ fact n
  | 0, h => by omega
  | n + 1, h => by
    by_cases e : q = n + 1
    · rw [e]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact pos (by omega)) (Nat.dvd_mul_left _ _)

/-- **No finite list of layers is enough.** Take any bound `m` on the number of positions of a
layer. Then some wheel is out of reach, however many layers are used. -/
theorem no_finite_list (m : Nat) :
    ∃ n, 0 < n ∧ ∀ (d : Nat) (A : Type) (C : Layers m d A), ¬ Nonempty (Build C (wheel n)) := by
  refine ⟨fact m + 1, Nat.succ_pos _, fun d A C h => ?_⟩
  obtain ⟨q, div, two, le⟩ :=
    ((wheel_layers (Nat.succ_pos _)).1 ⟨A, C, h⟩).factor (by have := fact_pos m; omega)
  have one := dvd_diff div (dvd_fact (by omega) le)
  rw [show (fact m).succ - fact m = 1 by omega] at one
  have := Nat.le_of_dvd Nat.one_pos one
  omega

/-- The next stop of the wheel. -/
def next {n : Nat} (s : Fin n) : Fin n :=
  ⟨(s.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

/-- A fair transformation between a layered machine and a wheel with one goal. The names of the
buttons are forgotten, and one place may be paired with several stops. Every move on either side is
answered by one move on the other side. -/
structure Fair (C : Layers m d A) (n : Nat) (goal : Place C → Prop) (g : Fin n) where
  pair : Place C → Fin n → Prop
  start : ∃ x s, pair x s
  goals : ∀ x s, pair x s → (goal x ↔ s = g)
  there : ∀ x s, pair x s → ∀ a, pair (push C a x) (next s)
  back : ∀ x s, pair x s → ∃ a, pair (push C a x) (next s)

/-- **Forgetting the names of the buttons does not help.** -/
theorem fair_wheel {C : Layers m d A} {goal : Place C → Prop} {g : Fin n}
    (f : Fair C n goal g) : Split m d n := by
  obtain ⟨x, s, h⟩ := f.start
  obtain ⟨a, _⟩ := f.back x s h
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have go : ∀ j, f.pair (rounds C [a] x j) ⟨(s.val + j) % n, Nat.mod_lt _ pos⟩ := by
    intro j
    induction j with
    | zero =>
      have e : (⟨(s.val + 0) % n, Nat.mod_lt _ pos⟩ : Fin n) = s :=
        Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [e]
      exact h
    | succ j ih =>
      have e : (⟨(s.val + (j + 1)) % n, Nat.mod_lt _ pos⟩ : Fin n) =
          next ⟨(s.val + j) % n, Nat.mod_lt _ pos⟩ := Fin.ext (Nat.mod_add_mod (s.val + j) n 1).symm
      rw [e]
      exact f.there _ _ ih a
  obtain ⟨T, c, _, split, all⟩ := rounds_settle C [a] x
  -- Go on from round `T` until the stop is the goal.
  have big : s.val + T ≤ n * (s.val + T) := Nat.le_mul_of_pos_left _ pos
  have hit : (s.val + (T + (n * (s.val + T) + g.val - (s.val + T)))) % n = g.val := by
    rw [show s.val + (T + (n * (s.val + T) + g.val - (s.val + T))) = n * (s.val + T) + g.val by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
  generalize n * (s.val + T) + g.val - (s.val + T) = k at hit
  have one := go (T + k)
  have two := go (T + k + c)
  rw [all (T + k) (by omega)] at two
  have e := (f.goals _ _ two).1 ((f.goals _ _ one).2 (Fin.ext hit))
  have e' : (s.val + (T + k + c)) % n = (s.val + (T + k)) % n := (congrArg Fin.val e).trans hit.symm
  apply split.dvd
  have h1 := Nat.div_add_mod (s.val + (T + k + c)) n
  have h2 := Nat.div_add_mod (s.val + (T + k)) n
  have h3 : c = n * ((s.val + (T + k + c)) / n) - n * ((s.val + (T + k)) / n) := by omega
  rw [h3]
  exact dvd_diff (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-! ### Ratchets -/

/-- A ratchet with `n` stops. Its one button moves it one stop on. At the last stop it stays. -/
def ratchet (n : Nat) : Unit → Fin n → Option (Fin n) :=
  fun _ s => if h : s.val + 1 < n then some ⟨s.val + 1, h⟩ else some s

/-- The stop of a ratchet after `j` pushes. -/
def climb (pos : 0 < n) (j : Nat) : Fin n := ⟨min j (n - 1), by omega⟩

theorem climb_go (pos : 0 < n) (j : Nat) :
    press (ratchet n) [()] (climb pos j) = some (climb pos (j + 1)) := by
  show (ratchet n () (climb pos j)).bind some = _
  have e : ratchet n () (climb pos j) = some (climb pos (j + 1)) := by
    unfold ratchet
    split
    · next h =>
      have h' : min j (n - 1) + 1 < n := h
      exact congrArg some (Fin.ext (show min j (n - 1) + 1 = min (j + 1) (n - 1) by omega))
    · next h =>
      have h' : ¬ min j (n - 1) + 1 < n := h
      exact congrArg some (Fin.ext (show min j (n - 1) = min (j + 1) (n - 1) by omega))
  rw [e]
  rfl

/-- A machine that counts up to `M` and stops is every ratchet with at most `M + 1` stops. -/
theorem ratchet_build {C : Layers m d Unit} {M : Nat} (v : Place C → Option Nat)
    (onto : ∀ r, r ≤ M → ∃ x, v x = some r)
    (step : ∀ x r, v x = some r → v (push C () x) = some (min (r + 1) M))
    (pos : 0 < n) (le : n ≤ M + 1) : Nonempty (Build C (ratchet n)) := by
  refine ⟨⟨fun _ => [()], fun x => (v x).map (climb pos), fun s => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := onto s.val (by omega)
    refine ⟨x, ?_⟩
    show (v x).map (climb pos) = some s
    rw [hx]
    exact congrArg some (Fin.ext (show min s.val (n - 1) = s.val by omega))
  · intro _ x s t hx ht
    change (v x).map (climb pos) = some s at hx
    show (v (push C () x)).map (climb pos) = some t
    cases e : v x with
    | none => rw [e] at hx; cases hx
    | some r =>
      rw [e] at hx
      have hs : climb pos r = s := Option.some.inj hx
      have g := climb_go pos r
      rw [hs] at g
      have g' : ratchet n () s = some (climb pos (r + 1)) := by
        rw [← g]
        show _ = (ratchet n () s).bind some
        cases ratchet n () s <;> rfl
      rw [← ht]
      refine Eq.trans ?_ g'.symm
      rw [step x r e]
      exact congrArg some (Fin.ext (show min (min (r + 1) M) (n - 1) = min (r + 1) (n - 1) by omega))

/-- An odometer whose last wheel is a ratchet. -/
theorem counter (pos : 0 < m) : ∀ (d : Nat) {A : Type} (on : A → Bool),
    ∃ (C : Layers m (d + 1) A) (v : Place C → Nat), (∀ x, v x ≤ reach m (d + 1)) ∧
      (∀ r, r ≤ reach m (d + 1) → ∃ x, v x = r) ∧
      ∀ a x, v (push C a x) = if on a then min (v x + 1) (reach m (d + 1)) else v x
  | 0, A, on => by
    have e : reach m 1 = m - 1 := by simp [reach]
    rw [e]
    let C : Layers m 1 A := .part m (Nat.le_refl m)
      (fun a s => if on a then ⟨min (s.val + 1) (m - 1), by omega⟩ else s) .done
    let v : Place C → Nat := fun (x : Fin m × Unit) => x.1.val
    refine ⟨C, v, fun (x : Fin m × Unit) => ?_, fun r h => ⟨((⟨r, by omega⟩, ()) : Fin m × Unit), rfl⟩,
      fun a (x : Fin m × Unit) => ?_⟩
    · have := x.1.isLt
      show x.1.val ≤ m - 1
      omega
    · show (if on a then (⟨min (x.1.val + 1) (m - 1), _⟩ : Fin m) else x.1).val = _
      cases on a <;> rfl
  | d + 1, A, on => by
    obtain ⟨C, v, top, onto, step⟩ :=
      counter pos d (A := A × Fin m) fun p => on p.1 && decide (p.2.val + 1 = m)
    have e : reach m (d + 1 + 1) = m * reach m (d + 1) := by
      show (m - 1) * m ^ (d + 1) = m * ((m - 1) * m ^ d)
      rw [Nat.pow_succ, Nat.mul_comm (m ^ d) m, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_comm (m - 1) m]
    rw [e]
    generalize reach m (d + 1) = R at *
    refine ⟨.part m (Nat.le_refl m)
      (fun a s => if on a then ⟨(s.val + 1) % m, Nat.mod_lt _ pos⟩ else s) C,
      fun (x : Fin m × Place C) => if v x.2 = R then m * R else m * v x.2 + x.1.val,
      fun x => ?_, fun r h => ?_, fun a x => ?_⟩
    · show (if v x.2 = R then m * R else m * v x.2 + x.1.val) ≤ m * R
      have h1 := x.1.isLt
      have h2 := top x.2
      split
      · exact Nat.le_refl _
      · have h3 := Nat.mul_le_mul_left m (show v x.2 + 1 ≤ R by omega)
        rw [Nat.mul_succ] at h3
        omega
    · by_cases h' : r = m * R
      · obtain ⟨y, hy⟩ := onto R (Nat.le_refl R)
        refine ⟨(⟨0, pos⟩, y), ?_⟩
        show (if v y = R then m * R else m * v y + 0) = r
        rw [if_pos hy, h']
      · have lt : r / m < R := Nat.div_lt_of_lt_mul (by omega)
        obtain ⟨y, hy⟩ := onto (r / m) (Nat.le_of_lt lt)
        refine ⟨(⟨r % m, Nat.mod_lt _ pos⟩, y), ?_⟩
        show (if v y = R then m * R else m * v y + r % m) = r
        rw [hy, if_neg (by omega)]
        exact Nat.div_add_mod r m
    · show (if v (push C (a, x.1) x.2) = R then m * R else m * v (push C (a, x.1) x.2) +
        (if on a then (⟨(x.1.val + 1) % m, _⟩ : Fin m) else x.1).val) =
        if on a then min ((if v x.2 = R then m * R else m * v x.2 + x.1.val) + 1) (m * R)
          else if v x.2 = R then m * R else m * v x.2 + x.1.val
      rw [step]
      have h1 := x.1.isLt
      have h2 := top x.2
      cases on a with
      | false => simp
      | true =>
        by_cases full : v x.2 = R
        · have h : (if (true && decide (x.1.val + 1 = m)) = true then min (v x.2 + 1) R else v x.2)
              = R := by split <;> omega
          rw [h, if_pos rfl, if_pos full, if_pos rfl]
          omega
        · have h3 := Nat.mul_le_mul_left m (show v x.2 + 1 ≤ R by omega)
          have h4 := Nat.mul_succ m (v x.2)
          rw [Nat.succ_eq_add_one] at h4
          rw [if_neg full]
          by_cases c : x.1.val + 1 = m
          · have h : (if (true && decide (x.1.val + 1 = m)) = true then min (v x.2 + 1) R
                else v x.2) = v x.2 + 1 := by
              rw [if_pos (by simp [c])]
              omega
            have z : (x.1.val + 1) % m = 0 := by rw [c, Nat.mod_self]
            rw [h, if_pos rfl, if_pos rfl]
            show (if v x.2 + 1 = R then m * R else m * (v x.2 + 1) + (x.1.val + 1) % m) = _
            rw [z]
            split
            · next q => rw [q] at h4; omega
            · omega
          · have h : (if (true && decide (x.1.val + 1 = m)) = true then min (v x.2 + 1) R
                else v x.2) = v x.2 := by rw [if_neg (by simp [c])]
            have z : (x.1.val + 1) % m = x.1.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [h, if_neg full, if_pos rfl, if_pos rfl]
            show m * v x.2 + (x.1.val + 1) % m = _
            rw [z]
            omega

/-- **A ratchet with `n` stops can be built from `d` layers of at most `m` positions exactly when
`n` is at most `(m - 1) m ^ (d - 1) + 1`.** -/
theorem ratchet_layers (two : 0 < m) (pos : 0 < n) :
    (∃ (A : Type) (C : Layers m d A), Nonempty (Build C (ratchet n))) ↔ n ≤ reach m d + 1 := by
  constructor
  · rintro ⟨A, C, ⟨b⟩⟩
    obtain ⟨T, c, le, split, all⟩ := repetition b [()] (climb pos) (climb_go pos)
    have e : min (T + c) (n - 1) = min T (n - 1) := congrArg Fin.val (all T (Nat.le_refl T))
    have := split.pos
    omega
  · intro h
    refine ⟨Unit, ?_⟩
    cases d with
    | zero =>
      refine ⟨.done, ratchet_build (M := 0) (fun _ => some 0) (fun r h => ⟨(), ?_⟩)
        (fun x r h => ?_) pos h⟩
      · exact congrArg some (by omega)
      · exact congrArg some (by omega)
    | succ d =>
      obtain ⟨C, v, _, onto, step⟩ := counter two d (A := Unit) fun _ => true
      refine ⟨C, ratchet_build (fun x => some (v x)) (fun r h => ?_) (fun x r h => ?_) pos h⟩
      · obtain ⟨x, hx⟩ := onto r h
        exact ⟨x, congrArg some hx⟩
      · rw [← Option.some.inj h]
        exact congrArg some (step () x)

/-- A row of latches. Each one goes in when the button is pushed and the one before it is in. -/
theorem latch_row (two : 2 ≤ m) : ∀ (d : Nat) {A : Type} (on : A → Bool),
    ∃ C : Layers m d A, OnlyLatches C ∧ ∃ v : Place C → Option Nat,
      (∀ r, r ≤ d → ∃ x, v x = some r) ∧
      ∀ a x r, v x = some r → v (push C a x) = some (if on a then min (r + 1) d else r)
  | 0, A, on => ⟨.done, trivial, fun _ => some 0,
      fun r h => ⟨(), congrArg some (by omega)⟩, fun a x r h => by
        have h' : 0 = r := Option.some.inj h
        subst h'
        cases on a <;> rfl⟩
  | d + 1, A, on => by
    obtain ⟨C, only, v, onto, step⟩ :=
      latch_row two d (A := A × Fin 2) fun p => on p.1 && decide (p.2 = 1)
    refine ⟨.part 2 two (fun a s => if on a then 1 else s) C, ⟨fun a => ?_, only⟩,
      fun (x : Fin 2 × Place C) => if x.1 = 1 then (v x.2).map (· + 1)
        else if v x.2 = some 0 then some 0 else none, fun r h => ?_, fun a x r h => ?_⟩
    · cases h : on a
      · exact .inl fun s => by show (if on a then (1 : Fin 2) else s) = s; rw [h]; rfl
      · exact .inr fun s t => by
          show (if on a then (1 : Fin 2) else s) = if on a then (1 : Fin 2) else t
          rw [h]; rfl
    · cases r with
      | zero =>
        obtain ⟨y, hy⟩ := onto 0 (Nat.zero_le _)
        refine ⟨(0, y), ?_⟩
        show (if (0 : Fin 2) = 1 then (v y).map (· + 1) else if v y = some 0 then some 0 else none)
          = some 0
        rw [if_neg (by decide), if_pos hy]
      | succ r =>
        obtain ⟨y, hy⟩ := onto r (by omega)
        refine ⟨(1, y), ?_⟩
        show (if (1 : Fin 2) = 1 then (v y).map (· + 1) else if v y = some 0 then some 0 else none)
          = some (r + 1)
        rw [if_pos rfl, hy]
        rfl
    · change (if x.1 = 1 then (v x.2).map (· + 1) else if v x.2 = some 0 then some 0 else none) =
        some r at h
      show (if (if on a then (1 : Fin 2) else x.1) = 1 then (v (push C (a, x.1) x.2)).map (· + 1)
        else if v (push C (a, x.1) x.2) = some 0 then some 0 else none) = _
      by_cases c : x.1 = 1
      · rw [if_pos c] at h
        cases e : v x.2 with
        | none => rw [e] at h; cases h
        | some q =>
          rw [e] at h
          have hq : q + 1 = r := Option.some.inj h
          rw [step (a, x.1) x.2 q e, c]
          cases on a with
          | false => simp [hq]
          | true =>
            simp only [if_true, decide_True, Bool.and_self]
            exact congrArg some (show min (q + 1) d + 1 = min (r + 1) (d + 1) by omega)
      · rw [if_neg c] at h
        by_cases e : v x.2 = some 0
        · rw [if_pos e] at h
          have hr : 0 = r := Option.some.inj h
          rw [step (a, x.1) x.2 0 e]
          subst hr
          cases on a with
          | false => simp [c]
          | true =>
            simp only [if_true, c, decide_False, Bool.and_false, Bool.false_eq_true, if_false]
            exact congrArg some (show 0 + 1 = min (0 + 1) (d + 1) by omega)
        · rw [if_neg e] at h
          cases h

/-- **With latches only, a ratchet with `n` stops needs exactly `n - 1` latches.** -/
theorem ratchet_latches (two : 2 ≤ m) (pos : 0 < n) :
    (∃ (A : Type) (C : Layers m d A), OnlyLatches C ∧ Nonempty (Build C (ratchet n))) ↔
      n ≤ d + 1 := by
  constructor
  · rintro ⟨A, C, only, ⟨b⟩⟩
    have e : min (d + 1) (n - 1) = min d (n - 1) :=
      congrArg Fin.val (latches_stop b only [()] (climb pos) (climb_go pos) d (Nat.le_refl d))
    omega
  · intro h
    obtain ⟨C, only, v, onto, step⟩ := latch_row two d (A := Unit) fun _ => true
    exact ⟨Unit, C, only, ratchet_build v onto (fun x r h => step () x r h) pos h⟩

end LayeredWheels

#print axioms LayeredWheels.wheel_layers
#print axioms LayeredWheels.prime_wheel
#print axioms LayeredWheels.no_finite_list
#print axioms LayeredWheels.fair_wheel
#print axioms LayeredWheels.repetition
#print axioms LayeredWheels.latches_stop
#print axioms LayeredWheels.ratchet_layers
#print axioms LayeredWheels.ratchet_latches
