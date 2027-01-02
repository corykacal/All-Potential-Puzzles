/-!
Three endless rails are enough for every endless puzzle that a program can list.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.
-/

namespace EndlessRails
open PlatesOnRods OneLatch

/-! ### The three sliders -/

/-- The names of the three endless rails. -/
inductive Rail
  | top
  | mid
  | low
  deriving DecidableEq

/-- The stops of the three sliders. -/
def stops (t a b : Nat) : Rail → Nat
  | .top => t
  | .mid => a
  | .low => b

theorem stops_eta (X : Rail → Nat) : X = stops (X .top) (X .mid) (X .low) := by
  funext i
  cases i <;> rfl

/-- One slider goes one stop up. -/
def rise (i : Rail) (X : Rail → Nat) (j : Rail) : Nat := if j = i then X j + 1 else X j

/-- One slider goes one stop down. -/
def sink (i : Rail) (X : Rail → Nat) (j : Rail) : Nat := if j = i then X j - 1 else X j

theorem rise_top (t a b : Nat) : rise .top (stops t a b) = stops (t + 1) a b := by
  funext i; cases i <;> rfl
theorem rise_mid (t a b : Nat) : rise .mid (stops t a b) = stops t (a + 1) b := by
  funext i; cases i <;> rfl
theorem rise_low (t a b : Nat) : rise .low (stops t a b) = stops t a (b + 1) := by
  funext i; cases i <;> rfl
theorem sink_top (t a b : Nat) : sink .top (stops (t + 1) a b) = stops t a b := by
  funext i; cases i <;> rfl
theorem sink_mid (t a b : Nat) : sink .mid (stops t (a + 1) b) = stops t a b := by
  funext i; cases i <;> rfl
theorem sink_low (t a b : Nat) : sink .low (stops t a (b + 1)) = stops t a b := by
  funext i; cases i <;> rfl

/-! ### Hidden programs -/

/-- One order of a hidden program with points `C`. The program moves one slider up, or it moves one
slider down if this is possible and goes elsewhere if the slider is at stop 0, or it is at its
exit. -/
inductive Act (C : Type)
  | up (i : Rail) (c : C)
  | down (i : Rail) (c z : C)
  | exit

variable {C : Type}

/-- What happens next. At the exit nothing happens any more. -/
def after (act : C → Act C) (s : C × (Rail → Nat)) : C × (Rail → Nat) :=
  match act s.1 with
  | .up i c => (c, rise i s.2)
  | .down i c z => if s.2 i = 0 then (z, s.2) else (c, sink i s.2)
  | .exit => s

/-- The program leads from one situation to another. -/
inductive Goes (act : C → Act C) : C × (Rail → Nat) → C × (Rail → Nat) → Prop
  | here (s) : Goes act s s
  | step {s u} : Goes act (after act s) u → Goes act s u

variable {act : C → Act C} {s u v : C × (Rail → Nat)}

theorem Goes.trans (p : Goes act s u) (q : Goes act u v) : Goes act s v := by
  induction p with
  | here _ => exact q
  | step _ ih => exact .step (ih q)

/-- The program is at its exit. -/
def Done (act : C → Act C) (s : C × (Rail → Nat)) : Prop := act s.1 = .exit

theorem after_done (h : Done act s) : after act s = s := by
  unfold after
  rw [h]

theorem goes_done (h : Done act s) (p : Goes act s u) : u = s := by
  induction p with
  | here _ => rfl
  | @step s u _ ih =>
    have e := after_done h
    rw [e] at ih
    exact ih h

/-- **There is only one future.** -/
theorem one_end (p : Goes act s u) (q : Goes act s v) (hu : Done act u) (hv : Done act v) :
    u = v := by
  induction p with
  | here _ => exact (goes_done hu q).symm
  | @step s u p ih =>
    cases q with
    | here _ => rw [after_done hv] at p; exact (goes_done hv p)
    | step q => exact ih q hu

open Classical in
/-- The stop of the first slider when the program has come to its exit. -/
noncomputable def out (act : C → Act C) (s : C × (Rail → Nat)) : Nat :=
  if h : ∃ u, Goes act s u ∧ Done act u then (Classical.choose h).2 .top else 0

theorem out_eq (p : Goes act s u) (h : Done act u) : out act s = u.2 .top := by
  have e : ∃ u, Goes act s u ∧ Done act u := ⟨u, p, h⟩
  unfold out
  rw [dif_pos e]
  have c := Classical.choose_spec e
  rw [one_end c.1 p c.2 h]

/-- A step of the program does not change where it ends. -/
theorem out_after (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) (s : C × (Rail → Nat)) :
    out act (after act s) = out act s := by
  obtain ⟨u, p, h⟩ := all (after act s)
  rw [out_eq p h, out_eq (.step p) h]

/-! ### Orders on one number -/

/-- A program that works on a single number N. Order `q` divides N by `part q`. The rest r decides
what comes next. The quotient is multiplied by `times q r`, then `plus q r` is added, and the
program goes on with order `goto q r`. Some orders are marked by `shows`. -/
structure Table (Q : Type) where
  first : Q
  part : Q → Nat
  times : Q → Nat → Nat
  plus : Q → Nat → Nat
  goto : Q → Nat → Q
  shows : Q → Bool

/-- One order is carried out. -/
def Table.next {Q : Type} (M : Table Q) (s : Q × Nat) : Q × Nat :=
  (M.goto s.1 (s.2 % M.part s.1),
    M.times s.1 (s.2 % M.part s.1) * (s.2 / M.part s.1) + M.plus s.1 (s.2 % M.part s.1))

/-- Order and number after `t` orders. -/
def Table.run {Q : Type} (M : Table Q) (s : Q × Nat) : Nat → Q × Nat
  | 0 => s
  | t + 1 => M.run (M.next s) t

/-- How often the number N can be divided by `p`. -/
def val (p N : Nat) : Nat :=
  if h : 1 < p ∧ 0 < N ∧ N % p = 0 then val p (N / p) + 1 else 0
termination_by N
decreasing_by exact Nat.div_lt_self h.2.1 h.1

/-- The points of the hidden program. The letter `b` tells by which entrance the program has come.
`burn` takes 1 from the first slider. `cut`, `full`, `heal`, `fill` and `tip` carry out one order.
`div`, `whole`, `test`, `mark`, `lift` and `shift` count how often the number can be divided. -/
inductive Point (Q : Type) (L : Nat)
  | burn (b : Bool) (q : Q)
  | cut (b : Bool) (q : Q) (i : Fin (L + 1))
  | full (b : Bool) (q : Q)
  | heal (b : Bool) (q : Q) (i : Fin (L + 1))
  | fill (b : Bool) (q : Q) (i k : Fin (L + 1))
  | tip (b : Bool) (q : Q) (i k : Fin (L + 1))
  | div (b : Bool) (i : Fin (L + 1))
  | whole (b : Bool)
  | test (b : Bool)
  | mark (b : Bool)
  | lift (b : Bool)
  | shift (b : Bool)
  | exit

/-- The number `i`, or `L` if it is too large. -/
def clip (L i : Nat) : Fin (L + 1) := ⟨min i L, by omega⟩

theorem clip_val {L i : Nat} (h : i ≤ L) : (clip L i).val = i := Nat.min_eq_left h

variable {Q : Type} {L : Nat}

/-- The orders of the hidden program for the table `M`. The number `p b` is the one whose factors
are counted for the entrance `b`. -/
def plan (M : Table Q) (p : Bool → Nat) : Point Q L → Act (Point Q L)
  | .burn b q => .down .top (.cut b q (clip L 0)) (if M.shows q then .div b (clip L 0) else .exit)
  | .cut b q i => .down .mid
      (if i.val + 1 < M.part q then .cut b q (clip L (i.val + 1)) else .full b q) (.heal b q i)
  | .full b q => .up .low (.cut b q (clip L 0))
  | .heal b q i => .down .low (.fill b q i (clip L (M.times q i.val - 1)))
      (if M.plus q i.val = 0 then .burn b (M.goto q i.val)
        else .tip b q i (clip L (M.plus q i.val - 1)))
  | .fill b q i k => .up .mid
      (if k.val = 0 then .heal b q i else .fill b q i (clip L (k.val - 1)))
  | .tip b q i k => .up .mid
      (if k.val = 0 then .burn b (M.goto q i.val) else .tip b q i (clip L (k.val - 1)))
  | .div b i => .down .mid
      (if i.val + 1 < p b then .div b (clip L (i.val + 1)) else .whole b)
      (if i.val = 0 then .test b else .exit)
  | .whole b => .up .low (.div b (clip L 0))
  | .test b => .down .low (.mark b) .exit
  | .mark b => .up .top (.lift b)
  | .lift b => .up .mid (.shift b)
  | .shift b => .down .low (.lift b) (.div b (clip L 0))
  | .exit => .exit

section flow

variable {M : Table Q} {p : Bool → Nat} {b : Bool} {q : Q}

/-- The hidden program leads from the point `c` with stops `t a n` to the point `c'` with stops
`t' a' n'`. -/
abbrev Flows (M : Table Q) (p : Bool → Nat) (c : Point Q L) (t a n : Nat) (c' : Point Q L)
    (t' a' n' : Nat) : Prop :=
  Goes (plan M p) (c, stops t a n) (c', stops t' a' n')

/-- Cutting pieces off, when nothing is known about the start. -/
theorem cut_any (t : Nat) : ∀ (a n : Nat) (i : Fin (L + 1)),
    ∃ r n', Flows M p (.cut b q i) t a n (.heal b q r) t 0 n'
  | 0, n, i => ⟨i, n, .step (by simpa [after, plan, stops] using .here _)⟩
  | a + 1, n, i => by
    by_cases h : i.val + 1 < M.part q
    · obtain ⟨r, n', f⟩ := cut_any t a n (clip L (i.val + 1))
      exact ⟨r, n', .step (by simpa [after, plan, h, sink_mid, stops] using f)⟩
    · obtain ⟨r, n', f⟩ := cut_any t a (n + 1) (clip L 0)
      refine ⟨r, n', .step ?_⟩
      have e : after (plan M p) (.cut b q i, stops t (a + 1) n) = (.full b q, stops t a n) := by
        simp [after, plan, h, sink_mid, stops]
      rw [e]
      refine .step ?_
      have e : after (plan M p) (.full (L := L) b q, stops t a n) =
          (.cut b q (clip L 0), stops t a (n + 1)) := by
        simp [after, plan, rise_low]
      rw [e]
      exact f

theorem fill_all (i : Fin (L + 1)) (t n : Nat) : ∀ (x a : Nat) (k : Fin (L + 1)), k.val = x →
    Flows M p (.fill b q i k) t a n (.heal b q i) t (a + x + 1) n
  | 0, a, k, h => .step (by simpa [after, plan, h, rise_mid] using .here _)
  | x + 1, a, k, h => by
    have f := fill_all i t n x (a + 1) (clip L (k.val - 1)) (by rw [clip_val (by omega)]; omega)
    have e : a + 1 + x + 1 = a + (x + 1) + 1 := by omega
    rw [e] at f
    exact .step (by simpa [after, plan, h, rise_mid] using f)

theorem tip_all (i : Fin (L + 1)) (t n : Nat) : ∀ (x a : Nat) (k : Fin (L + 1)), k.val = x →
    Flows M p (.tip b q i k) t a n (.burn b (M.goto q i.val)) t (a + x + 1) n
  | 0, a, k, h => .step (by simpa [after, plan, h, rise_mid] using .here _)
  | x + 1, a, k, h => by
    have f := tip_all i t n x (a + 1) (clip L (k.val - 1)) (by rw [clip_val (by omega)]; omega)
    have e : a + 1 + x + 1 = a + (x + 1) + 1 := by omega
    rw [e] at f
    exact .step (by simpa [after, plan, h, rise_mid] using f)

theorem heal_all (i : Fin (L + 1)) (t : Nat) : ∀ (n a : Nat),
    Flows M p (.heal b q i) t a n (.heal b q i) t
      (a + ((clip L (M.times q i.val - 1)).val + 1) * n) 0
  | 0, a => .here _
  | n + 1, a => by
    have f := fill_all (M := M) (p := p) (b := b) (q := q) i t n _ a
      (clip L (M.times q i.val - 1)) rfl
    have g := heal_all i t n (a + (clip L (M.times q i.val - 1)).val + 1)
    have e : a + (clip L (M.times q i.val - 1)).val + 1 +
        ((clip L (M.times q i.val - 1)).val + 1) * n =
        a + ((clip L (M.times q i.val - 1)).val + 1) * (n + 1) := by
      rw [Nat.mul_succ]; omega
    rw [e] at g
    exact .step (by simpa [after, plan, sink_low, stops] using f.trans g)

/-- What is added at the end of an order. -/
def more (L x : Nat) : Nat := if x = 0 then 0 else (clip L (x - 1)).val + 1

theorem more_eq {x : Nat} (h : x ≤ L) : more L x = x := by
  unfold more
  split
  · omega
  · rw [clip_val (by omega)]; omega

theorem close_all (i : Fin (L + 1)) (t a : Nat) :
    Flows M p (.heal b q i) t a 0 (.burn b (M.goto q i.val)) t (a + more L (M.plus q i.val)) 0 := by
  by_cases h : M.plus q i.val = 0
  · exact .step (by simpa [after, plan, h, more, stops] using .here _)
  · have f := tip_all (M := M) (p := p) (b := b) (q := q) i t 0 _ a
      (clip L (M.plus q i.val - 1)) rfl
    refine .step ?_
    have e : after (plan M p) (.heal b q i, stops t a 0) =
        (.tip b q i (clip L (M.plus q i.val - 1)), stops t a 0) := by
      simp [after, plan, h, stops]
    rw [e]
    unfold more
    rw [if_neg h]
    exact f

/-- An order comes to its end from everywhere. -/
theorem order_any (t a n : Nat) (i : Fin (L + 1)) :
    ∃ q' a', Flows M p (.cut b q i) t a n (.burn b q') t a' 0 := by
  obtain ⟨r, n', f⟩ := cut_any (M := M) (p := p) (b := b) (q := q) t a n i
  exact ⟨_, _, (f.trans (heal_all r t n' 0)).trans (close_all r t _)⟩

/-- Cutting pieces off, exactly. -/
theorem cut_all (t : Nat) (d0 : 0 < M.part q) (dL : M.part q ≤ L) : ∀ (a n i : Nat),
    i < M.part q → Flows (L := L) M p (.cut b q (clip L i)) t a n
      (.cut b q (clip L ((i + a) % M.part q))) t 0 (n + (i + a) / M.part q)
  | 0, n, i, h => by
    rw [Nat.add_zero, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    exact .here _
  | a + 1, n, i, h => by
    have v : (clip L i).val = i := clip_val (by omega)
    by_cases c : i + 1 < M.part q
    · have f := cut_all t d0 dL a n (i + 1) c
      have e : i + 1 + a = i + (a + 1) := by omega
      rw [e] at f
      exact .step (by simpa [after, plan, v, c, sink_mid, stops] using f)
    · have f := cut_all t d0 dL a (n + 1) 0 d0
      have e : i + (a + 1) = a + M.part q := by omega
      rw [e, Nat.add_mod_right, Nat.add_div_right _ d0]
      have e' : n + (a / M.part q).succ = n + 1 + a / M.part q := by omega
      rw [e']
      rw [Nat.zero_add] at f
      refine .step ?_
      have e : after (plan M p) (.cut b q (clip L i), stops t (a + 1) n) =
          (.full b q, stops t a n) := by
        simp [after, plan, v, c, sink_mid, stops]
      rw [e]
      refine .step ?_
      have e : after (plan M p) (.full (L := L) b q, stops t a n) =
          (.cut b q (clip L 0), stops t a (n + 1)) := by
        simp [after, plan, rise_low]
      rw [e]
      exact f

/-- The numbers in the table are not larger than `L`. -/
structure Table.Small (M : Table Q) (L : Nat) : Prop where
  part_pos : ∀ q, 0 < M.part q
  part_le : ∀ q, M.part q ≤ L
  times_pos : ∀ q r, r < M.part q → 0 < M.times q r
  times_le : ∀ q r, r < M.part q → M.times q r ≤ L
  plus_le : ∀ q r, r < M.part q → M.plus q r ≤ L

/-- **The first slider burns down by one stop and one order is carried out.** -/
theorem order_done (small : M.Small L) (t N : Nat) :
    Flows (L := L) M p (.burn b q) (t + 1) N 0 (.burn b (M.next (q, N)).1) t
      (M.next (q, N)).2 0 := by
  have lt := Nat.mod_lt N (small.part_pos q)
  have le := small.part_le q
  have f := cut_all (M := M) (p := p) (b := b) (q := q) (L := L) t (small.part_pos q) le N 0 0
    (small.part_pos q)
  rw [Nat.zero_add, Nat.zero_add] at f
  have v : (clip L (N % M.part q)).val = N % M.part q := clip_val (by omega)
  have g := (heal_all (M := M) (p := p) (b := b) (q := q) (clip L (N % M.part q)) t
    (N / M.part q) 0).trans (close_all (clip L (N % M.part q)) t _)
  rw [v, clip_val (by have := small.times_le q _ lt; omega), more_eq (small.plus_le q _ lt),
    Nat.zero_add, Nat.sub_add_cancel (small.times_pos q _ lt)] at g
  have h : Flows (L := L) M p (.cut b q (clip L (N % M.part q))) t 0 (N / M.part q)
      (.heal b q (clip L (N % M.part q))) t 0 (N / M.part q) :=
    .step (by simpa [after, plan, stops] using .here _)
  exact .step (by simpa [after, plan, sink_top, stops, Table.next] using (f.trans h).trans g)

theorem run_done (small : M.Small L) : ∀ (t : Nat) (q : Q) (N : Nat),
    Flows (L := L) M p (.burn b q) t N 0 (.burn b (M.run (q, N) t).1) 0 (M.run (q, N) t).2 0
  | 0, _, _ => .here _
  | t + 1, _, N => (order_done small t N).trans (run_done small t _ _)

/-- Like `cut_all`, for the last part of the program. -/
theorem div_all (t : Nat) (d0 : 0 < p b) (dL : p b ≤ L) : ∀ (a n i : Nat), i < p b →
    Flows (L := L) M p (.div b (clip L i)) t a n
      (.div b (clip L ((i + a) % p b))) t 0 (n + (i + a) / p b)
  | 0, n, i, h => by
    rw [Nat.add_zero, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    exact .here _
  | a + 1, n, i, h => by
    have v : (clip L i).val = i := clip_val (by omega)
    by_cases c : i + 1 < p b
    · have f := div_all t d0 dL a n (i + 1) c
      have e : i + 1 + a = i + (a + 1) := by omega
      rw [e] at f
      exact .step (by simpa [after, plan, v, c, sink_mid, stops] using f)
    · have f := div_all t d0 dL a (n + 1) 0 d0
      have e : i + (a + 1) = a + p b := by omega
      rw [e, Nat.add_mod_right, Nat.add_div_right _ d0]
      have e' : n + (a / p b).succ = n + 1 + a / p b := by omega
      rw [e']
      rw [Nat.zero_add] at f
      refine .step ?_
      have e : after (plan M p) (.div b (clip L i), stops t (a + 1) n) =
          (.whole b, stops t a n) := by
        simp [after, plan, v, c, sink_mid, stops]
      rw [e]
      refine .step ?_
      have e : after (plan M p) (.whole (Q := Q) (L := L) b, stops t a n) =
          (.div b (clip L 0), stops t a (n + 1)) := by
        simp [after, plan, rise_low]
      rw [e]
      exact f

theorem div_any (t : Nat) : ∀ (a n : Nat) (i : Fin (L + 1)),
    ∃ r n', Flows M p (.div b i) t a n (.div b r) t 0 n'
  | 0, n, i => ⟨i, n, .here _⟩
  | a + 1, n, i => by
    by_cases h : i.val + 1 < p b
    · obtain ⟨r, n', f⟩ := div_any t a n (clip L (i.val + 1))
      exact ⟨r, n', .step (by simpa [after, plan, h, sink_mid, stops] using f)⟩
    · obtain ⟨r, n', f⟩ := div_any t a (n + 1) (clip L 0)
      refine ⟨r, n', .step ?_⟩
      have e : after (plan M p) (.div b i, stops t (a + 1) n) = (.whole b, stops t a n) := by
        simp [after, plan, h, sink_mid, stops]
      rw [e]
      refine .step ?_
      have e : after (plan M p) (.whole (Q := Q) (L := L) b, stops t a n) =
          (.div b (clip L 0), stops t a (n + 1)) := by
        simp [after, plan, rise_low]
      rw [e]
      exact f

theorem shift_all (t : Nat) : ∀ (n a : Nat),
    Flows (L := L) M p (.shift b) t a n (.div b (clip L 0)) t (a + n) 0
  | 0, a => .step (by simpa [after, plan, stops] using .here _)
  | n + 1, a => by
    have f := shift_all t n (a + 1)
    have e : a + 1 + n = a + (n + 1) := by omega
    rw [e] at f
    refine .step ?_
    have e : after (plan M p) (.shift (Q := Q) (L := L) b, stops t a (n + 1)) =
        (.lift b, stops t a n) := by
      simp [after, plan, sink_low, stops]
    rw [e]
    exact .step (by simpa [after, plan, rise_mid] using f)

/-- The number could be divided. It is counted, and the quotient is taken back. -/
theorem back_again (t n : Nat) :
    Flows (L := L) M p (.div b (clip L 0)) t 0 (n + 1) (.div b (clip L 0)) (t + 1) (n + 1) 0 := by
  have f := shift_all (M := M) (p := p) (b := b) (L := L) (t + 1) n 1
  have e : 1 + n = n + 1 := by omega
  rw [e] at f
  have v : (clip L 0).val = 0 := clip_val (Nat.zero_le _)
  refine .step ?_
  have e : after (plan M p) (.div (Q := Q) b (clip L 0), stops t 0 (n + 1)) =
      (.test b, stops t 0 (n + 1)) := by
    simp [after, plan, stops, v]
  rw [e]
  refine .step ?_
  have e : after (plan M p) (.test (Q := Q) (L := L) b, stops t 0 (n + 1)) =
      (.mark b, stops t 0 n) := by
    simp [after, plan, sink_low, stops]
  rw [e]
  refine .step ?_
  have e : after (plan M p) (.mark (Q := Q) (L := L) b, stops t 0 n) =
      (.lift b, stops (t + 1) 0 n) := by
    simp [after, plan, rise_top]
  rw [e]
  exact .step (by simpa [after, plan, rise_mid] using f)

/-- With nothing in the second slider the count stops or goes on. -/
theorem div_stop (t n : Nat) (r : Fin (L + 1)) (h : r.val = 0 → n = 0) :
    Flows M p (.div b r) t 0 n .exit t 0 n := by
  by_cases c : r.val = 0
  · have e := h c
    subst e
    refine .step ?_
    have e : after (plan M p) (.div (Q := Q) b r, stops t 0 0) = (.test b, stops t 0 0) := by
      simp [after, plan, stops, c]
    rw [e]
    exact .step (by simpa [after, plan, stops] using .here _)
  · exact .step (by simpa [after, plan, stops, c] using .here _)

/-- **The first slider shows how often N can be divided.** -/
theorem count_done (d1 : 1 < p b) (dL : p b ≤ L) (N : Nat) : ∀ t,
    ∃ a n, Flows (L := L) M p (.div b (clip L 0)) t N 0 .exit (t + val (p b) N) a n := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro t
    have f := div_all (M := M) (p := p) (b := b) (L := L) t (by omega) dL N 0 0 (by omega)
    rw [Nat.zero_add, Nat.zero_add] at f
    have lt := Nat.mod_lt N (show p b > 0 by omega)
    have v : (clip L (N % p b)).val = N % p b := clip_val (by omega)
    by_cases c : 0 < N ∧ N % p b = 0
    · have e : val (p b) N = val (p b) (N / p b) + 1 := by
        rw [val, dif_pos ⟨d1, c⟩]
      have pos : 0 < N / p b := by
        refine Nat.pos_of_ne_zero fun z => ?_
        have h := Nat.div_add_mod N (p b)
        rw [z, c.2, Nat.mul_zero] at h
        omega
      obtain ⟨a, n, g⟩ := ih (N / p b) (Nat.div_lt_self c.1 d1) (t + 1)
      obtain ⟨x, hx⟩ : ∃ x, N / p b = x + 1 := ⟨N / p b - 1, by omega⟩
      rw [c.2] at f
      rw [e]
      have e' : t + (val (p b) (N / p b) + 1) = t + 1 + val (p b) (N / p b) := by omega
      rw [e']
      refine ⟨a, n, f.trans (Goes.trans ?_ g)⟩
      rw [hx]
      exact back_again t x
    · have e : val (p b) N = 0 := by rw [val, dif_neg fun h => c h.2]
      rw [e]
      exact ⟨_, _, f.trans (div_stop t _ _ fun h => by
        rw [v] at h
        have : N = 0 := by omega
        rw [this, Nat.zero_div])⟩

theorem exit_done (X : Rail → Nat) : Done (plan (L := L) M p) (.exit, X) := rfl

/-- The program is at its end when it is in the last part. -/
theorem div_ends (d1 : 1 < p b) (dL : p b ≤ L) (t a n : Nat) (i : Fin (L + 1)) :
    ∃ t' a' n', Flows (L := L) M p (.div b i) t a n .exit t' a' n' := by
  obtain ⟨r, n', f⟩ := div_any (M := M) (p := p) (b := b) t a n i
  by_cases c : r.val = 0 ∧ 0 < n'
  · obtain ⟨x, rfl⟩ : ∃ x, n' = x + 1 := ⟨n' - 1, by omega⟩
    obtain ⟨a', n', g⟩ := count_done (M := M) (p := p) (b := b) d1 dL (x + 1) (t + 1)
    have e : r = clip L 0 := Fin.ext (c.1.trans (clip_val (Nat.zero_le _)).symm)
    rw [e] at f
    exact ⟨_, _, _, (f.trans (back_again t x)).trans g⟩
  · exact ⟨_, _, _, f.trans (div_stop t n' r fun h => by omega)⟩

theorem burn_ends (d1 : 1 < p b) (dL : p b ≤ L) : ∀ (t : Nat) (q : Q) (a n : Nat),
    ∃ t' a' n', Flows (L := L) M p (.burn b q) t a n .exit t' a' n'
  | 0, q, a, n => by
    cases h : M.shows q with
    | true =>
      obtain ⟨t', a', n', f⟩ := div_ends (M := M) (p := p) (b := b) d1 dL 0 a n (clip L 0)
      exact ⟨t', a', n', .step (by simpa [after, plan, stops, h] using f)⟩
    | false => exact ⟨0, a, n, .step (by simpa [after, plan, stops, h] using .here _)⟩
  | t + 1, q, a, n => by
    obtain ⟨q', a', f⟩ := order_any (M := M) (p := p) (b := b) (q := q) t a n (clip L 0)
    obtain ⟨t', a', n', g⟩ := burn_ends d1 dL t q' a' 0
    exact ⟨t', a', n', .step (by simpa [after, plan, stops, sink_top] using f.trans g)⟩

/-- **From everywhere the program comes to its exit.** This includes situations that no real run
ever meets. -/
theorem all_end (d1 : ∀ b, 1 < p b) (dL : ∀ b, p b ≤ L) (s : Point Q L × (Rail → Nat)) :
    ∃ u, Goes (plan M p) s u ∧ Done (plan M p) u := by
  obtain ⟨c, X⟩ := s
  rw [stops_eta X]
  generalize X .top = t, X .mid = a, X .low = n
  have use : ∀ {c : Point Q L} {t a n : Nat},
      (∃ t' a' n', Flows (L := L) M p c t a n .exit t' a' n') →
      ∃ u, Goes (plan M p) (c, stops t a n) u ∧ Done (plan M p) u :=
    fun ⟨t', a', n', f⟩ => ⟨_, f, exit_done _⟩
  have burn : ∀ {c : Point Q L} {t a n : Nat} {b q t' a' n'},
      Flows (L := L) M p c t a n (.burn b q) t' a' n' →
      ∃ u, Goes (plan M p) (c, stops t a n) u ∧ Done (plan M p) u := by
    intro c t a n b q t' a' n' f
    obtain ⟨x, y, z, g⟩ := burn_ends (M := M) (d1 b) (dL b) t' q a' n'
    exact ⟨_, f.trans g, exit_done _⟩
  have divs : ∀ {c : Point Q L} {t a n : Nat} {b i t' a' n'},
      Flows (L := L) M p c t a n (.div b i) t' a' n' →
      ∃ u, Goes (plan M p) (c, stops t a n) u ∧ Done (plan M p) u := by
    intro c t a n b i t' a' n' f
    obtain ⟨x, y, z, g⟩ := div_ends (M := M) (d1 b) (dL b) t' a' n' i
    exact ⟨_, f.trans g, exit_done _⟩
  have cuts : ∀ {c : Point Q L} {t a n : Nat} {b q i t' a' n'},
      Flows (L := L) M p c t a n (.cut b q i) t' a' n' →
      ∃ u, Goes (plan M p) (c, stops t a n) u ∧ Done (plan M p) u := by
    intro c t a n b q i t' a' n' f
    obtain ⟨q', a'', g⟩ := order_any (M := M) (p := p) (b := b) (q := q) t' a' n' i
    exact burn (f.trans g)
  cases c with
  | burn b q => exact burn (.here _)
  | cut b q i => exact cuts (.here _)
  | full b q =>
    exact cuts (b := b) (q := q) (i := clip L 0) (t' := t) (a' := a) (n' := n + 1)
      (.step (by simpa [after, plan, rise_low] using .here _))
  | heal b q i => exact burn ((heal_all i t n a).trans (close_all i t _))
  | fill b q i k =>
    exact burn (((fill_all i t n _ a k rfl).trans (heal_all i t n _)).trans (close_all i t _))
  | tip b q i k => exact burn (tip_all i t n _ a k rfl)
  | div b i => exact divs (.here _)
  | whole b =>
    exact divs (b := b) (i := clip L 0) (t' := t) (a' := a) (n' := n + 1)
      (.step (by simpa [after, plan, rise_low] using .here _))
  | shift b => exact divs (shift_all t n a)
  | lift b =>
    have f := shift_all (M := M) (p := p) (b := b) (L := L) t n (a + 1)
    exact divs (.step (by simpa [after, plan, rise_mid] using f))
  | mark b =>
    have f := shift_all (M := M) (p := p) (b := b) (L := L) (t + 1) n (a + 1)
    have e : after (plan M p) (.mark (Q := Q) (L := L) b, stops t a n) =
        (.lift b, stops (t + 1) a n) := by
      simp [after, plan, rise_top]
    refine divs (b := b) (i := clip L 0) (t' := t + 1) (a' := a + 1 + n) (n' := 0) (.step ?_)
    rw [e]
    exact .step (by simpa [after, plan, rise_mid] using f)
  | test b =>
    cases n with
    | zero => exact use ⟨t, a, 0, .step (by simpa [after, plan, stops] using .here _)⟩
    | succ n =>
      have f := shift_all (M := M) (p := p) (b := b) (L := L) (t + 1) n (a + 1)
      have e : after (plan M p) (.test (Q := Q) (L := L) b, stops t a (n + 1)) =
          (.mark b, stops t a n) := by
        simp [after, plan, sink_low, stops]
      have e' : after (plan M p) (.mark (Q := Q) (L := L) b, stops t a n) =
          (.lift b, stops (t + 1) a n) := by
        simp [after, plan, rise_top]
      refine divs (b := b) (i := clip L 0) (t' := t + 1) (a' := a + 1 + n) (n' := 0) (.step ?_)
      rw [e]
      refine .step ?_
      rw [e']
      exact .step (by simpa [after, plan, rise_mid] using f)
  | exit => exact ⟨_, .here _, exit_done _⟩

/-- **The two lists.** From the entrance `b` with the number `t` in the first slider and nothing in
the others, the program comes to its exit with the number that the marked order number `t` names.
If the order is not marked, the number is 0. -/
theorem entrance_out (small : M.Small L) (d1 : ∀ b, 1 < p b) (dL : ∀ b, p b ≤ L) (b : Bool)
    (t : Nat) :
    out (plan (L := L) M p) (.burn b M.first, stops t 0 0) =
      if M.shows (M.run (M.first, 0) t).1 then val (p b) (M.run (M.first, 0) t).2 else 0 := by
  have f := run_done (p := p) (b := b) small t M.first 0
  cases h : M.shows (M.run (M.first, 0) t).1 with
  | true =>
    obtain ⟨a, n, g⟩ := count_done (M := M) (p := p) (b := b) (d1 b) (dL b)
      (M.run (M.first, 0) t).2 0
    have j : Flows (L := L) M p (.burn b (M.run (M.first, 0) t).1) 0 (M.run (M.first, 0) t).2 0
        (.div b (clip L 0)) 0 (M.run (M.first, 0) t).2 0 :=
      .step (by simpa [after, plan, stops, h] using .here _)
    rw [out_eq ((f.trans j).trans g) (exit_done _)]
    simp [stops]
  | false =>
    have j : Flows (L := L) M p (.burn b (M.run (M.first, 0) t).1) 0 (M.run (M.first, 0) t).2 0
        .exit 0 (M.run (M.first, 0) t).2 0 :=
      .step (by simpa [after, plan, stops, h] using .here _)
    rw [out_eq (f.trans j) (exit_done _)]
    simp [stops]

end flow

/-! ### Programs with counters -/

/-- One order of a program with `k` counters and `n` orders. `up c q` adds 1 to counter `c` and goes
on with order `q`. `down c q z` goes on with order `z` if counter `c` is 0. Otherwise it takes 1
away from counter `c` and goes on with order `q`. -/
inductive Order (k n : Nat)
  | up (c : Fin k) (q : Fin n)
  | down (c : Fin k) (q z : Fin n)

/-- A program with `k` counters and `n` orders. Some orders are marked by `shows`. -/
structure Program (k n : Nat) where
  first : Fin n
  order : Fin n → Order k n
  shows : Fin n → Bool

/-- Carry out the order that is due. -/
def Program.next {k n : Nat} (M : Program k n) (s : Fin n × (Fin k → Nat)) :
    Fin n × (Fin k → Nat) :=
  match M.order s.1 with
  | .up c q => (q, fun i => if i = c then s.2 i + 1 else s.2 i)
  | .down c q z => if s.2 c = 0 then (z, s.2) else (q, fun i => if i = c then s.2 i - 1 else s.2 i)

/-- The order that is due after `t` orders, and the counters. At the start all counters are 0. -/
def Program.run {k n : Nat} (M : Program k n) : Nat → Fin n × (Fin k → Nat)
  | 0 => (M.first, fun _ => 0)
  | t + 1 => M.next (M.run t)

/-- **The program lists the moves of the puzzle `Z`.** Whenever a marked order is due, the counters
`x` and `y` hold a pair of numbers. The pairs of different numbers that come up in this way are
exactly the moves of `Z`. The program may run forever. -/
def Program.Lists {k n : Nat} (M : Program k n) (x y : Fin k) (Z : Puzzle Nat) : Prop :=
  ∀ p q, Z.move p q ↔
    p ≠ q ∧ ∃ t, M.shows (M.run t).1 = true ∧ (M.run t).2 x = p ∧ (M.run t).2 y = q

/-! ### One number for all counters -/

/-- The product of the first `i` bases. -/
def prod : Nat → Nat
  | 0 => 1
  | i + 1 => prod i * (prod i + 1)

/-- The base of counter `i`. The bases are 2, 3, 7, 43 and so on. Each is the product of all earlier
ones plus 1. So no two of them have a common factor. -/
def base (i : Nat) : Nat := prod i + 1

theorem prod_pos : ∀ i, 0 < prod i
  | 0 => Nat.one_pos
  | i + 1 => Nat.mul_pos (prod_pos i) (Nat.succ_pos _)

theorem base_big (i : Nat) : 1 < base i := Nat.succ_lt_succ (prod_pos i)

theorem base_dvd {i : Nat} : ∀ {j}, i < j → base i ∣ prod j
  | 0, h => absurd h (Nat.not_lt_zero i)
  | j + 1, h => by
    by_cases e : i = j
    · subst e
      exact ⟨prod i, Nat.mul_comm _ _⟩
    · exact Nat.dvd_trans (base_dvd (j := j) (by omega)) ⟨_, rfl⟩

theorem base_le {i k : Nat} (h : i < k) : base i ≤ prod k := Nat.le_of_dvd (prod_pos k) (base_dvd h)

/-- The number `N` has no factor in common with `p`. -/
def Free (p N : Nat) : Prop := ∀ x, p ∣ N * x → p ∣ x

theorem free_one (p : Nat) : Free p 1 := fun x h => by rwa [Nat.one_mul] at h

theorem Free.mul {p N K : Nat} (h : Free p N) (g : Free p K) : Free p (N * K) := fun x d =>
  g x (h _ (by rwa [Nat.mul_assoc] at d))

theorem Free.pow {p N : Nat} (h : Free p N) : ∀ x, Free p (N ^ x)
  | 0 => free_one p
  | x + 1 => by rw [Nat.pow_succ]; exact (h.pow x).mul h

theorem base_free {i j : Nat} (ne : i ≠ j) : Free (base i) (base j) := by
  intro x h
  by_cases lt : i < j
  · have d : base i ∣ prod j * x := Nat.dvd_trans (base_dvd lt) ⟨x, rfl⟩
    have e : base j * x = prod j * x + x := by rw [base, Nat.succ_mul]
    rw [e] at h
    exact (Nat.dvd_add_iff_right d).2 h
  · obtain ⟨c, hc⟩ := base_dvd (show j < i by omega)
    have d : base i ∣ prod i * x := by
      obtain ⟨y, hy⟩ := h
      refine ⟨c * y, ?_⟩
      rw [hc, Nat.mul_comm (base j) c, Nat.mul_assoc, hy, Nat.mul_left_comm]
    have e : base i * x = prod i * x + x := by rw [base, Nat.succ_mul]
    exact (Nat.dvd_add_iff_right d).2 (e ▸ ⟨x, rfl⟩)

/-- The number that stores all counters. -/
def code : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, r => code k (fun i => r i.castSucc) * base k ^ r (Fin.last k)

theorem code_pos : ∀ (k : Nat) (r : Fin k → Nat), 0 < code k r
  | 0, _ => Nat.one_pos
  | k + 1, r => Nat.mul_pos (code_pos k _) (Nat.pos_pow_of_pos _ (by have := base_big k; omega))

theorem code_zero : ∀ k : Nat, code k (fun _ => 0) = 1
  | 0 => rfl
  | k + 1 => by show code k (fun _ => 0) * base k ^ 0 = 1; rw [code_zero k]; rfl

theorem last_or {k : Nat} (c : Fin (k + 1)) : c = Fin.last k ∨ ∃ i : Fin k, c = i.castSucc := by
  by_cases h : c.val = k
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨c.val, by omega⟩, rfl⟩

theorem code_up : ∀ (k : Nat) (r : Fin k → Nat) (c : Fin k),
    code k (fun i => if i = c then r i + 1 else r i) = base c.val * code k r
  | 0, _, c => c.elim0
  | k + 1, r, c => by
    rcases last_or c with rfl | ⟨i, rfl⟩
    · have e : (fun i : Fin k => if i.castSucc = Fin.last k then r i.castSucc + 1 else r i.castSucc) =
          fun i => r i.castSucc := by
        funext i
        rw [if_neg]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      show code k (fun i => if i.castSucc = Fin.last k then _ else _) *
        base k ^ (if Fin.last k = Fin.last k then _ else _) = _
      rw [e, if_pos rfl, Nat.pow_succ]
      show _ = base k * (code k _ * _)
      rw [Nat.mul_comm (base k ^ _) (base k), Nat.mul_left_comm]
    · have e : (fun j : Fin k => if j.castSucc = i.castSucc then r j.castSucc + 1
          else r j.castSucc) = fun j => if j = i then r j.castSucc + 1 else r j.castSucc := by
        funext j
        by_cases h : j = i
        · rw [if_pos h, if_pos (by rw [h])]
        · rw [if_neg h, if_neg fun c => h (Fin.ext (by simpa using congrArg Fin.val c))]
      have ne : ¬ Fin.last k = i.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      show code k (fun j => if j.castSucc = i.castSucc then _ else _) *
        base k ^ (if Fin.last k = i.castSucc then _ else _) = _
      rw [e, if_neg ne, code_up k (fun j => r j.castSucc) i, Nat.mul_assoc]
      rfl

theorem code_free : ∀ (k : Nat) (r : Fin k → Nat) (i : Nat), (∀ c : Fin k, c.val = i → r c = 0) →
    Free (base i) (code k r)
  | 0, _, i, _ => free_one _
  | k + 1, r, i, h => by
    refine Free.mul (code_free k _ i fun c hc => h _ hc) ?_
    by_cases e : k = i
    · rw [h (Fin.last k) e]
      exact free_one _
    · exact (base_free fun e' => e e'.symm).pow _

theorem code_off {k : Nat} {r : Fin k → Nat} {c : Fin k} (h : r c = 0) :
    code k r % base c.val ≠ 0 := by
  intro z
  have f := code_free k r c.val (fun c' hc => by rw [Fin.ext hc]; exact h) 1
    (by rw [Nat.mul_one]; exact Nat.dvd_of_mod_eq_zero z)
  have := Nat.le_of_dvd Nat.one_pos f
  have := base_big c.val
  omega

theorem code_down {k : Nat} {r : Fin k → Nat} {c : Fin k} (h : r c ≠ 0) :
    code k r = base c.val * code k (fun i => if i = c then r i - 1 else r i) := by
  rw [← code_up]
  congr 1
  funext i
  by_cases e : i = c
  · subst e
    simp
    omega
  · simp [e]

theorem val_mul {p N : Nat} (p1 : 1 < p) (pos : 0 < N) : val p (p * N) = val p N + 1 := by
  rw [val, dif_pos ⟨p1, Nat.mul_pos (by omega) pos, Nat.mul_mod_right p N⟩,
    Nat.mul_div_cancel_left N (by omega)]

theorem val_off {p N : Nat} (h : N % p ≠ 0) : val p N = 0 := by
  rw [val, dif_neg fun g => h g.2.2]

/-- The counters can be read from the number. -/
theorem val_code {k : Nat} (c : Fin k) : ∀ (x : Nat) (r : Fin k → Nat), r c = x →
    val (base c.val) (code k r) = x
  | 0, r, h => val_off (code_off h)
  | x + 1, r, h => by
    rw [code_down (c := c) (r := r) (by omega), val_mul (base_big _) (code_pos _ _),
      val_code c x _ (by simp [h])]

/-! ### From counters to one number -/

section numbers

variable {k n : Nat} (M : Program k n)

/-- The program with one number. The order `none` comes first. It turns 0 into 1, and 1 says that
all counters are 0. -/
def table : Table (Option (Fin n)) where
  first := none
  part
    | none => 1
    | some q => match M.order q with
      | .up _ _ => 1
      | .down c _ _ => base c.val
  times
    | none, _ => 1
    | some q, r => match M.order q with
      | .up c _ => base c.val
      | .down c _ _ => if r = 0 then 1 else base c.val
  plus
    | none, _ => 1
    | some q, r => match M.order q with
      | .up _ _ => 0
      | .down _ _ _ => r
  goto
    | none, _ => some M.first
    | some q, r => match M.order q with
      | .up _ p => some p
      | .down _ p z => if r = 0 then some p else some z
  shows
    | none => false
    | some q => M.shows q

/-- One order of the program is one order on the number. -/
theorem table_next (s : Fin n × (Fin k → Nat)) :
    (table M).next (some s.1, code k s.2) = (some (M.next s).1, code k (M.next s).2) := by
  obtain ⟨q, r⟩ := s
  cases h : M.order q with
  | up c p => simp [Table.next, table, Program.next, h, Nat.mod_one, code_up]
  | down c p z =>
    by_cases e : r c = 0
    · have ne := code_off e
      have d := Nat.div_add_mod (code k r) (base c.val)
      simp [Table.next, table, Program.next, h, e, ne, d]
    · have d := code_down (r := r) e
      have b := base_big c.val
      have m : code k r % base c.val = 0 := by rw [d]; exact Nat.mul_mod_right _ _
      have v : code k r / base c.val = code k (fun i => if i = c then r i - 1 else r i) := by
        rw [d]; exact Nat.mul_div_cancel_left _ (by omega)
      simp [Table.next, table, Program.next, h, e, m, v]

theorem table_step {Q : Type} (T : Table Q) : ∀ (t : Nat) (s : Q × Nat),
    T.run s (t + 1) = T.next (T.run s t)
  | 0, _ => rfl
  | t + 1, s => table_step T t (T.next s)

theorem table_run : ∀ t : Nat,
    (table M).run (none, 0) (t + 1) = (some (M.run t).1, code k (M.run t).2)
  | 0 => by
    show (table M).next (none, 0) = _
    simp [Table.next, table, Program.run, code_zero, Nat.mod_one]
  | t + 1 => by
    rw [table_step, table_run t, table_next]
    rfl

/-- All numbers in the table are at most this large. -/
def bound (k : Nat) : Nat := prod k

theorem table_small : (table M).Small (bound k) := by
  have pos : ∀ c : Fin k, base c.val ≤ bound k := fun c => base_le c.isLt
  have one : 1 ≤ bound k := prod_pos k
  constructor
  · intro q
    cases q with
    | none => exact Nat.one_pos
    | some q =>
      have := fun c : Fin k => base_big c.val
      cases h : M.order q with
      | up c p => simp [table, h]
      | down c p z => simp [table, h]; have := this c; omega
  · intro q
    cases q with
    | none => exact one
    | some q =>
      cases h : M.order q with
      | up c p => simp [table, h]; exact one
      | down c p z => simp [table, h]; exact pos c
  · intro q r _
    cases q with
    | none => exact Nat.one_pos
    | some q =>
      cases h : M.order q with
      | up c p => simp [table, h]; have := base_big c.val; omega
      | down c p z =>
        simp [table, h]
        split
        · exact Nat.one_pos
        · have := base_big c.val; omega
  · intro q r _
    cases q with
    | none => exact one
    | some q =>
      cases h : M.order q with
      | up c p => simp [table, h]; exact pos c
      | down c p z =>
        simp [table, h]
        split
        · exact one
        · exact pos c
  · intro q r lt
    cases q with
    | none => exact one
    | some q =>
      cases h : M.order q with
      | up c p => simp [table, h]
      | down c p z =>
        simp [table, h] at lt ⊢
        have := pos c
        omega

/-- The number that the entrance `b` leads to. -/
def told (x y : Fin k) (b : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if M.shows (M.run t).1 then (M.run t).2 (if b then y else x) else 0

/-- The hidden program of the listing program `M` with the counters `x` and `y`. -/
def hidden (x y : Fin k) : Point (Option (Fin n)) (bound k) → Act (Point (Option (Fin n)) (bound k)) :=
  plan (table M) fun b => base (if b then y else x).val

theorem hidden_ends (x y : Fin k) (s : Point (Option (Fin n)) (bound k) × (Rail → Nat)) :
    ∃ u, Goes (hidden M x y) s u ∧ Done (hidden M x y) u :=
  all_end (fun _ => base_big _) (fun _ => base_le (Fin.isLt _)) s

/-- **The entrances tell the two numbers of a pair.** -/
theorem hidden_told (x y : Fin k) (b : Bool) (t : Nat) :
    out (hidden M x y) (.burn b none, stops t 0 0) = told M x y b t := by
  have h := entrance_out (p := fun b => base (if b then y else x).val) (table_small M)
    (fun _ => base_big _) (fun _ => base_le (Fin.isLt _)) b t
  refine h.trans ?_
  cases t with
  | zero => rfl
  | succ t =>
    show (if (table M).shows ((table M).run (none, 0) (t + 1)).1 then
      val _ ((table M).run (none, 0) (t + 1)).2 else 0) = _
    rw [table_run]
    show (if M.shows (M.run t).1 then val _ (code k (M.run t).2) else 0) = _
    rw [val_code _ _ _ rfl]
    rfl

end numbers

/-! ### A map with signs -/

/-- What can be felt on a slider. Either it is at the end of its rail, which is stop 0, or it stands
on a colour. The stops 0, 1, 2, 3, ... have the colours 0, 1, 2, 0, ... in turn. -/
inductive Mark
  | zero
  | colour (c : Fin 3)

/-- The marks that can be felt when the sliders are at the stops `X`. -/
def feel {J : Type} (X : J → Nat) : J × Mark → Bool
  | (i, .zero) => decide (X i = 0)
  | (i, .colour c) => decide (X i % 3 = c.val)

/-- The rooms of the map. Each letter `g` gives one colour for every slider. The room `lock c g` is
at the point `c` of the program, and no slider can move there. In `step c g` the order at `c` is
carried out. The room `none c g` is for an order that finds its slider at stop 0. There are two
entrances and a home, for every colour of the first slider. -/
inductive Room (C : Type)
  | lock (c : C) (g : Rail → Fin 3)
  | step (c : C) (g : Rail → Fin 3)
  | none (c : C) (g : Rail → Fin 3)
  | enter (b : Bool) (r : Fin 3)
  | home (r : Fin 3)

/-- The colour that is `x` places after `c`. -/
def turn (c : Fin 3) (x : Nat) : Fin 3 := ⟨(c.val + x) % 3, Nat.mod_lt _ (by decide)⟩

/-- The colours on which the sliders stand. -/
def paint (X : Rail → Nat) (i : Rail) : Fin 3 := ⟨X i % 3, Nat.mod_lt _ (by decide)⟩

/-- The three rails. -/
def rails : List Rail := [.top, .mid, .low]

theorem rails_all (i : Rail) : i ∈ rails := by cases i <;> simp [rails]

/-- The signs that ask for the colours `g`. -/
def fixed (g : Rail → Fin 3) : List ((Rail × Mark) × Bool) :=
  rails.map fun i => ((i, .colour (g i)), true)

/-- The signs that ask for the colours `g`, but the slider `i` has only to avoid the colour `c`. -/
def loose (g : Rail → Fin 3) (i : Rail) (c : Fin 3) : List ((Rail × Mark) × Bool) :=
  rails.map fun j => if j = i then ((j, .colour c), false) else ((j, .colour (g j)), true)

/-- The signs in a room. -/
def signs {C : Type} (act : C → Act C) : Room C → List ((Rail × Mark) × Bool)
  | .lock _ g => fixed g
  | .step c g => match act c with
    | .up i _ => loose g i (turn (g i) 2)
    | .down i _ _ => (if (g i).val = 0 then [((i, .zero), false)] else []) ++
        loose g i (turn (g i) 1)
    | .exit => fixed g
  | .none c g => match act c with
    | .down i _ _ => ((i, .zero), true) :: fixed g
    | _ => fixed g
  | .enter _ r => [((.top, .colour r), true), ((.mid, .zero), true), ((.low, .zero), true)]
  | .home r => [((.top, .colour r), true)]

variable {C : Type} {act : C → Act C} {X Y : Rail → Nat}

/-- All signs in the room are right. -/
def Right (act : C → Act C) (v : Room C) (X : Rail → Nat) : Prop :=
  ∀ l, l ∈ signs act v → feel X l.1 = l.2

theorem fixed_iff {g : Rail → Fin 3} :
    (∀ l, l ∈ fixed g → feel X l.1 = l.2) ↔ ∀ i, X i % 3 = (g i).val := by
  constructor
  · intro h i
    have := h _ (List.mem_map.2 ⟨i, rails_all i, rfl⟩)
    simpa [feel] using this
  · intro h l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
    simp [feel, h i]

theorem loose_iff {g : Rail → Fin 3} {i : Rail} {c : Fin 3} :
    (∀ l, l ∈ loose g i c → feel X l.1 = l.2) ↔
      X i % 3 ≠ c.val ∧ ∀ j, j ≠ i → X j % 3 = (g j).val := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · have := h _ (List.mem_map.2 ⟨i, rails_all i, rfl⟩)
      simpa [feel] using this
    · have := h _ (List.mem_map.2 ⟨j, rails_all j, rfl⟩)
      simpa [feel, hj] using this
  · intro ⟨h, h'⟩ l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    by_cases e : j = i
    · subst e
      simp [feel, h]
    · simp [feel, e, h' j e]

theorem right_lock {c : C} {g : Rail → Fin 3} :
    Right act (.lock c g) X ↔ ∀ i, X i % 3 = (g i).val := fixed_iff

theorem right_up {c c' : C} {g : Rail → Fin 3} {i : Rail} (h : act c = .up i c') :
    Right act (.step c g) X ↔
      X i % 3 ≠ ((g i).val + 2) % 3 ∧ ∀ j, j ≠ i → X j % 3 = (g j).val := by
  simp only [Right, signs, h]
  exact loose_iff

theorem right_down {c c' z : C} {g : Rail → Fin 3} {i : Rail} (h : act c = .down i c' z) :
    Right act (.step c g) X ↔ ((g i).val = 0 → X i ≠ 0) ∧
      X i % 3 ≠ ((g i).val + 1) % 3 ∧ ∀ j, j ≠ i → X j % 3 = (g j).val := by
  simp only [Right, signs, h]
  simp only [List.mem_append]
  constructor
  · intro a
    refine ⟨fun e => ?_, loose_iff.1 fun l hl => a l (Or.inr hl)⟩
    have := a ((i, .zero), false) (Or.inl (by rw [if_pos e]; exact List.mem_cons_self _ _))
    simpa [feel] using this
  · intro ⟨a, b⟩ l hl
    rcases hl with hl | hl
    · by_cases e : (g i).val = 0
      · rw [if_pos e] at hl
        rw [List.mem_singleton.1 hl]
        simp [feel, a e]
      · rw [if_neg e] at hl
        exact absurd hl (List.not_mem_nil _)
    · exact loose_iff.2 b l hl

theorem right_none {c c' z : C} {g : Rail → Fin 3} {i : Rail} (h : act c = .down i c' z) :
    Right act (.none c g) X ↔ X i = 0 ∧ ∀ j, X j % 3 = (g j).val := by
  simp only [Right, signs, h]
  constructor
  · intro a
    refine ⟨?_, fixed_iff.1 fun l hl => a l (List.mem_cons_of_mem _ hl)⟩
    have := a _ (List.mem_cons_self _ _)
    simpa [feel] using this
  · intro ⟨a, b⟩ l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · simp [feel, a]
    · exact fixed_iff.2 b l hl

theorem right_enter {b : Bool} {r : Fin 3} :
    Right act (.enter b r) X ↔ X .top % 3 = r.val ∧ X .mid = 0 ∧ X .low = 0 := by
  simp [Right, signs, feel]

theorem right_home {r : Fin 3} : Right act (.home r) X ↔ X .top % 3 = r.val := by
  simp [Right, signs, feel]

/-! ### The position of a walker -/

/-- The position of a walker in the room `v` with the sliders at `X`. It is the stop of the first
slider when the program has come to its exit. In the room `step c g` the colour of the slider tells
whether the order is carried out already. -/
noncomputable def spot (act : C → Act C) (start : Bool → C) : Room C → (Rail → Nat) → Nat
  | .lock c _, X => out act (c, X)
  | .step c g, X => match act c with
    | .up i c' => if X i % 3 = (g i).val then out act (c, X) else out act (c', X)
    | .down i c' _ => if X i % 3 = (g i).val then out act (c, X) else out act (c', X)
    | .exit => out act (c, X)
  | .none c _, X => out act (c, X)
  | .enter b _, X => out act (start b, X)
  | .home _, X => X .top

/-- One slider moves by one stop. -/
def Shift {J : Type} (X Y : J → Nat) : Prop :=
  ∃ i, (Y i = X i + 1 ∨ X i = Y i + 1) ∧ ∀ j, j ≠ i → Y j = X j

theorem Shift.symm {J : Type} {X Y : J → Nat} (h : Shift X Y) : Shift Y X := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, a.symm, fun j hj => (b j hj).symm⟩

theorem rise_eq {i : Rail} (h : Y i = X i + 1) (same : ∀ j, j ≠ i → Y j = X j) : Y = rise i X := by
  funext j
  unfold rise
  by_cases e : j = i
  · subst e; rw [if_pos rfl, h]
  · rw [if_neg e, same j e]

theorem sink_eq {i : Rail} (h : X i = Y i + 1) (same : ∀ j, j ≠ i → Y j = X j) : Y = sink i X := by
  funext j
  unfold sink
  by_cases e : j = i
  · subst e; rw [if_pos rfl, h]; rfl
  · rw [if_neg e, same j e]

section walk

variable (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {start : Bool → C}

theorem out_up (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {c c' : C} {i : Rail}
    (h : act c = .up i c') (X : Rail → Nat) : out act (c, X) = out act (c', rise i X) := by
  rw [← out_after all (c, X)]
  simp [after, h]

theorem out_down (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {c c' z : C} {i : Rail}
    (h : act c = .down i c' z) {X : Rail → Nat} (ne : X i ≠ 0) :
    out act (c, X) = out act (c', sink i X) := by
  rw [← out_after all (c, X)]
  simp [after, h, ne]

theorem out_none (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {c c' z : C} {i : Rail}
    (h : act c = .down i c' z) {X : Rail → Nat} (e : X i = 0) :
    out act (c, X) = out act (z, X) := by
  rw [← out_after all (c, X)]
  simp [after, h, e]

include all

/-- **A slider that moves inside a room does not change the position.** -/
theorem spot_shift {v : Room C} (hX : Right act v X) (hY : Right act v Y) (move : Shift X Y) :
    spot act start v X = spot act start v Y := by
  -- It is enough to look at a slider that goes up.
  have half : ∀ {X Y : Rail → Nat} {i : Rail}, Right act v X → Right act v Y → Y i = X i + 1 →
      (∀ j, j ≠ i → Y j = X j) → spot act start v X = spot act start v Y := by
    clear hX hY move
    intro X Y i hX hY up same
    have locked : ∀ g : Rail → Fin 3, (∀ i, X i % 3 = (g i).val) → (∀ i, Y i % 3 = (g i).val) →
        False := by
      intro g a b
      have a := a i
      have b := b i
      omega
    cases v with
    | lock c g => exact (locked g (right_lock.1 hX) (right_lock.1 hY)).elim
    | step c g =>
      cases h : act c with
      | up k c' =>
        have a := (right_up h).1 hX
        have b := (right_up h).1 hY
        by_cases e : i = k
        · subst e
          have ea : X i % 3 = (g i).val := by omega
          have eb : Y i % 3 ≠ (g i).val := by omega
          simp only [spot, h, if_pos ea, if_neg eb]
          rw [out_up all h, rise_eq up same]
        · have a := a.2 i e
          have b := b.2 i e
          omega
      | down k c' z =>
        have a := (right_down h).1 hX
        have b := (right_down h).1 hY
        by_cases e : i = k
        · subst e
          have ea : X i % 3 ≠ (g i).val := by omega
          have eb : Y i % 3 = (g i).val := by omega
          simp only [spot, h, if_neg ea, if_pos eb]
          rw [out_down all h (by omega), ← sink_eq up fun j hj => (same j hj).symm]
        · have a := a.2.2 i e
          have b := b.2.2 i e
          omega
      | exit =>
        simp only [Right, signs, h] at hX hY
        exact (locked g (fixed_iff.1 hX) (fixed_iff.1 hY)).elim
    | none c g =>
      cases h : act c with
      | down k c' z => exact (locked g ((right_none h).1 hX).2 ((right_none h).1 hY).2).elim
      | up k c' =>
        simp only [Right, signs, h] at hX hY
        exact (locked g (fixed_iff.1 hX) (fixed_iff.1 hY)).elim
      | exit =>
        simp only [Right, signs, h] at hX hY
        exact (locked g (fixed_iff.1 hX) (fixed_iff.1 hY)).elim
    | enter b r =>
      have a := right_enter.1 hX
      have b := right_enter.1 hY
      exfalso
      cases i <;> omega
    | home r =>
      have a := right_home.1 hX
      have b := right_home.1 hY
      show X .top = Y .top
      cases i with
      | top => omega
      | mid => exact (same .top (by simp)).symm
      | low => exact (same .top (by simp)).symm
  obtain ⟨i, h | h, same⟩ := move
  · exact half hX hY h same
  · exact (half hY hX h fun j hj => (same j hj).symm).symm

end walk

/-! ### Doors, and the way home -/

/-- Passing from one room to the other never changes the position. -/
def Safe (act : C → Act C) (start : Bool → C) (v w : Room C) : Prop :=
  ∀ X, Right act v X → Right act w X → spot act start v X = spot act start w X

/-- Moves of a walker that do not change the position. He passes a door between two rooms whose
signs are both right, or he moves a slider while the signs of his room stay right. -/
inductive Hidden (act : C → Act C) (start : Bool → C) (s : Room C × (Rail → Nat)) :
    Room C × (Rail → Nat) → Prop
  | stay : Hidden act start s s
  | door {v w X} : Hidden act start s (v, X) → Safe act start v w → Right act v X → Right act w X →
      Hidden act start s (w, X)
  | slide {v X Y} : Hidden act start s (v, X) → Right act v X → Right act v Y → Shift X Y →
      Hidden act start s (v, Y)

section doors

variable {start : Bool → C} {s u w : Room C × (Rail → Nat)}

theorem Hidden.trans (p : Hidden act start s u) (q : Hidden act start u w) :
    Hidden act start s w := by
  induction q with
  | stay => exact p
  | door _ a b c ih => exact .door ih a b c
  | slide _ a b c ih => exact .slide ih a b c

theorem Hidden.symm (p : Hidden act start s u) : Hidden act start u s := by
  induction p with
  | stay => exact .stay
  | door _ a b c ih => exact (Hidden.door .stay (fun X h h' => (a X h' h).symm) c b).trans ih
  | slide _ a b c ih => exact (Hidden.slide .stay b a c.symm).trans ih

theorem lock_paint (c : C) (X : Rail → Nat) : Right act (.lock c (paint X)) X :=
  right_lock.2 fun _ => rfl

theorem paint_eq {g : Rail → Fin 3} (h : ∀ i, X i % 3 = (g i).val) : g = paint X :=
  funext fun i => Fin.ext (h i).symm

theorem rise_same (i : Rail) (X : Rail → Nat) : rise i X i = X i + 1 := if_pos rfl
theorem sink_same (i : Rail) (X : Rail → Nat) : sink i X i = X i - 1 := if_pos rfl
theorem rise_other {i j : Rail} (h : j ≠ i) (X : Rail → Nat) : rise i X j = X j := if_neg h
theorem sink_other {i j : Rail} (h : j ≠ i) (X : Rail → Nat) : sink i X j = X j := if_neg h

/-- A walker in the room `step c g` can go back to the order that is due or on to the next one. -/
theorem step_lock (c : C) (g : Rail → Fin 3) (r : Right act (.step c g) X) :
    ∃ c', Hidden act start (.step c g, X) (.lock c' (paint X), X) := by
  cases h : act c with
  | exit =>
    refine ⟨c, .door .stay (fun Y _ _ => ?_) r (lock_paint _ _)⟩
    simp only [spot, h]
  | up i c' =>
    by_cases e : X i % 3 = (g i).val
    · refine ⟨c, .door .stay (fun Y _ b => ?_) r (lock_paint _ _)⟩
      have b := right_lock.1 b i
      simp only [spot, h]
      rw [if_pos (b.trans e)]
    · refine ⟨c', .door .stay (fun Y _ b => ?_) r (lock_paint _ _)⟩
      have b := right_lock.1 b i
      simp only [spot, h]
      rw [if_neg fun e' => e (b.symm.trans e')]
  | down i c' z =>
    by_cases e : X i % 3 = (g i).val
    · refine ⟨c, .door .stay (fun Y _ b => ?_) r (lock_paint _ _)⟩
      have b := right_lock.1 b i
      simp only [spot, h]
      rw [if_pos (b.trans e)]
    · refine ⟨c', .door .stay (fun Y _ b => ?_) r (lock_paint _ _)⟩
      have b := right_lock.1 b i
      simp only [spot, h]
      rw [if_neg fun e' => e (b.symm.trans e')]

/-- From every room that is no home a walker can go to a room where the sliders are locked. -/
theorem room_lock {v : Room C} (r : Right act v X) :
    (∃ c, Hidden act start (v, X) (.lock c (paint X), X)) ∨ ∃ q, v = .home q := by
  cases v with
  | lock c g => exact Or.inl ⟨c, paint_eq (right_lock.1 r) ▸ .stay⟩
  | step c g => exact Or.inl (step_lock c g r)
  | none c g => exact Or.inl ⟨c, .door .stay (fun Y _ _ => rfl) r (lock_paint _ _)⟩
  | enter b q => exact Or.inl ⟨start b, .door .stay (fun Y _ _ => rfl) r (lock_paint _ _)⟩
  | home q => exact Or.inr ⟨q, rfl⟩

/-- **A walker can carry out the order that is due.** -/
theorem walk_after (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) (c : C) (X : Rail → Nat) :
    Hidden act start (.lock c (paint X), X)
      (.lock (after act (c, X)).1 (paint (after act (c, X)).2), (after act (c, X)).2) := by
  cases h : act c with
  | exit =>
    have e : after act (c, X) = (c, X) := by simp [after, h]
    rw [e]
    exact .stay
  | up i c' =>
    have e : after act (c, X) = (c', rise i X) := by simp [after, h]
    rw [e]
    have v : rise i X i = X i + 1 := rise_same i X
    have a : Right act (.step c (paint X)) X :=
      (right_up h).2 ⟨by show X i % 3 ≠ (X i % 3 + 2) % 3; omega, fun _ _ => rfl⟩
    have b : Right act (.step c (paint X)) (rise i X) :=
      (right_up h).2 ⟨by show rise i X i % 3 ≠ (X i % 3 + 2) % 3; omega, fun j hj => by
        rw [rise_other hj]; rfl⟩
    have one : Hidden act start (.lock c (paint X), X) (.step c (paint X), X) :=
      .door .stay (fun Y hY _ => by
        have t := right_lock.1 hY i
        simp only [spot, h]
        rw [if_pos t]) (lock_paint c X) a
    have two := Hidden.slide one a b ⟨i, Or.inl v, fun j hj => rise_other hj X⟩
    refine .door two (fun Y _ hY => ?_) b (lock_paint _ _)
    have t : Y i % 3 = rise i X i % 3 := right_lock.1 hY i
    have ne : ¬ Y i % 3 = (paint X i).val := by
      show ¬ Y i % 3 = X i % 3
      omega
    simp only [spot, h]
    rw [if_neg ne]
  | down i c' z =>
    by_cases o : X i = 0
    · have e : after act (c, X) = (z, X) := by simp [after, h, o]
      rw [e]
      have a : Right act (.none c (paint X)) X := (right_none h).2 ⟨o, fun _ => rfl⟩
      have one : Hidden act start (.lock c (paint X), X) (.none c (paint X), X) :=
        .door .stay (fun _ _ _ => rfl) (lock_paint c X) a
      exact .door one (fun Y hY _ => out_none all h ((right_none h).1 hY).1) a (lock_paint _ _)
    · have e : after act (c, X) = (c', sink i X) := by simp [after, h, o]
      rw [e]
      have v : sink i X i = X i - 1 := sink_same i X
      have a : Right act (.step c (paint X)) X :=
        (right_down h).2 ⟨fun _ => o, by show X i % 3 ≠ (X i % 3 + 1) % 3; omega, fun _ _ => rfl⟩
      have b : Right act (.step c (paint X)) (sink i X) :=
        (right_down h).2 ⟨fun t => by
            have t : X i % 3 = 0 := t
            omega,
          by show sink i X i % 3 ≠ (X i % 3 + 1) % 3; omega, fun j hj => by
          rw [sink_other hj]; rfl⟩
      have one : Hidden act start (.lock c (paint X), X) (.step c (paint X), X) :=
        .door .stay (fun Y hY _ => by
          have t := right_lock.1 hY i
          simp only [spot, h]
          rw [if_pos t]) (lock_paint c X) a
      have two := Hidden.slide one a b ⟨i, Or.inr (by omega), fun j hj => sink_other hj X⟩
      refine .door two (fun Y _ hY => ?_) b (lock_paint _ _)
      have t : Y i % 3 = sink i X i % 3 := right_lock.1 hY i
      have ne : ¬ Y i % 3 = (paint X i).val := by
        show ¬ Y i % 3 = X i % 3
        omega
      simp only [spot, h]
      rw [if_neg ne]

theorem walk_goes (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {s u : C × (Rail → Nat)}
    (p : Goes act s u) :
    Hidden act start (.lock s.1 (paint s.2), s.2) (.lock u.1 (paint u.2), u.2) := by
  induction p with
  | here _ => exact .stay
  | @step s u _ ih => exact (walk_after all s.1 s.2).trans ih

/-- At home the second and the third slider can go to stop 0. -/
theorem home_clear (r : Fin 3) (t a : Nat) (h : t % 3 = r.val) : ∀ b : Nat,
    Hidden act start (.home r, stops t a b) (.home r, stops t 0 0)
  | b + 1 => by
    refine Hidden.trans ?_ (home_clear r t a h b)
    exact .slide .stay (right_home.2 h) (right_home.2 h) ⟨.low, Or.inr rfl, fun j hj => by
      cases j <;> first | rfl | exact absurd rfl hj⟩
  | 0 => by
    induction a with
    | zero => exact .stay
    | succ a ih =>
      refine Hidden.trans ?_ ih
      exact .slide .stay (right_home.2 h) (right_home.2 h) ⟨.mid, Or.inr rfl, fun j hj => by
        cases j <;> first | rfl | exact absurd rfl hj⟩

/-- The colour of stop `p`. -/
def shade (p : Nat) : Fin 3 := ⟨p % 3, Nat.mod_lt _ (by decide)⟩

/-- **From everywhere a walker can go home without changing the position.** -/
theorem walk_home (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {v : Room C} (r : Right act v X) :
    Hidden act start (v, X)
      (.home (shade (spot act start v X)), stops (spot act start v X) 0 0) := by
  have same : ∀ {s u : Room C × (Rail → Nat)}, Hidden act start s u →
      spot act start s.1 s.2 = spot act start u.1 u.2 := by
    intro s u p
    induction p with
    | stay => rfl
    | door _ a b c ih => exact ih.trans (a _ b c)
    | slide _ a b c ih => exact ih.trans (spot_shift all a b c)
  have last : ∀ q, v = .home q → Hidden act start (v, X)
      (.home (shade (spot act start v X)), stops (spot act start v X) 0 0) := by
    intro q e
    subst e
    have h := right_home.1 r
    have e : shade (X .top) = q := Fin.ext h
    show Hidden act start (.home q, X) (.home (shade (X .top)), stops (X .top) 0 0)
    rw [e]
    have g := home_clear (act := act) (start := start) q (X .top) (X .mid) h (X .low)
    rw [← stops_eta X] at g
    exact g
  rcases room_lock (start := start) r with ⟨c, p⟩ | ⟨q, e⟩
  · obtain ⟨⟨d, Y⟩, go, done⟩ := all (c, X)
    have p := p.trans (walk_goes all go)
    have a : Right act (.home (shade (Y .top))) Y := right_home.2 rfl
    have p := Hidden.door (w := .home (shade (Y .top))) p (fun Z _ _ => by
      show out act (d, Z) = Z .top
      exact out_eq (.here _) done) (lock_paint _ _) a
    have e : spot act start v X = Y .top := same p
    rw [e]
    have g := home_clear (act := act) (start := start) (shade (Y .top)) (Y .top) (Y .mid) rfl
      (Y .low)
    rw [← stops_eta Y] at g
    exact p.trans g
  · exact last q e

end doors

/-! ### Machines on rails -/

/-- A machine with finitely many plates and the sliders `J`. A plate has two places. A slider has its
own endless rail with the stops 0, 1, 2 and so on. A rule is a list of choices, and at least one of
them has to be met. A choice names a plate and one of its places, or it names a mark on a slider and
says whether the slider shows it. Two plates are called latch and button. For every colour there is
one setting `home` of the plates. -/
structure Machine (J : Type) where
  Plate : Type
  listed : Listed Plate
  rules : List (Rule (Plate ⊕ J × Mark))
  latch : Plate
  button : Plate
  home : Fin 3 → Plate → Bool

/-- A full arrangement gives the place of every plate and the stop of every slider. -/
abbrev Machine.State {J : Type} (M : Machine J) : Type := (M.Plate → Bool) × (J → Nat)

/-- All rules are met. -/
def Machine.Legal {J : Type} (M : Machine J) (s : M.State) : Prop :=
  Meets M.rules (join s.1 (feel s.2))

/-- One plate goes to its other place, or one slider moves by one stop. -/
def Machine.One {J : Type} (M : Machine J) (s t : M.State) : Prop :=
  (OneMove s.1 t.1 ∧ t.2 = s.2) ∨ (t.1 = s.1 ∧ Shift s.2 t.2)

/-- A move of the player. Every arrangement has to be legal. When the machine is `latched`, the
latch comes out only while the button is in. -/
structure Machine.Move {J : Type} (M : Machine J) (latched : Bool) (s t : M.State) : Prop where
  before : M.Legal s
  behind : M.Legal t
  one : M.One s t
  obeys : latched = true → s.1 M.latch = true → t.1 M.latch = false → s.1 M.button = true

/-! ### Plates that lead a walker through a finite map -/

/-- The plates of the frame. They are the two rows, the latch and the button of `OneLatch.lean` and
its hidden helpers. -/
inductive Plate (n : Nat)
  | left (u : Fin (n + 3))
  | right (v : Fin (n + 3))
  | latch
  | button
  | help (i : Helper n)

instance : Listed (Plate n) where
  all := (fins (n + 3)).map .left ++ ((fins (n + 3)).map .right ++
    (.latch :: .button :: (Listed.all : List (Helper n)).map .help))
  complete x := by
    cases x with
    | left u => exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨u, fins_complete _ u, rfl⟩))
    | right u =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl
        (List.mem_map.2 ⟨u, fins_complete _ u, rfl⟩))))
    | latch => simp
    | button => simp
    | help i =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, Listed.complete i, rfl⟩))))))

variable {n : Nat} {J V : Type}

/-- The plates together with the switches `σ`, which are built in. -/
def full (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) : Shown n → Bool
  | .switch u i => σ u i
  | .left u => s (.left u)
  | .right v => s (.right v)
  | .latch => s .latch
  | .button => s .button

/-- The places of the helpers. -/
def helps (s : Plate n → Bool) (i : Helper n) : Bool := s (.help i)

/-- Plates from shown parts and helpers. -/
def pack (x : Shown n → Bool) (h : Helper n → Bool) : Plate n → Bool
  | .left u => x (.left u)
  | .right v => x (.right v)
  | .latch => x .latch
  | .button => x .button
  | .help i => h i

theorem full_set (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) : Set σ (full σ s) :=
  fun _ _ => rfl

theorem full_pack {σ : Fin (n + 3) → Fin (n + 2) → Bool} {x : Shown n → Bool} (h : Helper n → Bool)
    (hx : Set σ x) : full σ (pack x h) = x := by
  funext y
  cases y with
  | switch u i => exact (hx u i).symm
  | _ => rfl

theorem pack_full (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Plate n → Bool) :
    pack (full σ s) (helps s) = s := by
  funext y
  cases y <;> rfl

/-- A choice about a plate. Switches are left out. -/
def tell (l : (Shown n ⊕ Helper n) × Bool) : Option ((Plate n ⊕ J × Mark) × Bool) :=
  match l.1 with
  | .inl (.switch _ _) => none
  | .inl (.left u) => some (.inl (.left u), l.2)
  | .inl (.right u) => some (.inl (.right u), l.2)
  | .inl .latch => some (.inl .latch, l.2)
  | .inl .button => some (.inl .button, l.2)
  | .inr i => some (.inl (.help i), l.2)

/-- No switch meets the rule. -/
def open' (σ : Fin (n + 3) → Fin (n + 2) → Bool) (c : Rule (Shown n ⊕ Helper n)) : Bool :=
  c.all fun l => match l.1 with
    | .inl (.switch u i) => σ u i != l.2
    | _ => true

/-- The rules of `OneLatch.lean` with built-in switches. -/
def frame (J : Type) (σ : Fin (n + 3) → Fin (n + 2) → Bool) : List (Rule (Plate n ⊕ J × Mark)) :=
  ((OneLatch.rules n).filter (open' σ)).map fun c => c.filterMap tell

/-- The rules for the signs. While the room `name u` is shown, its signs have to be right. -/
def posts (name : Fin (n + 3) → V) (signs : V → List ((J × Mark) × Bool)) :
    List (Rule (Plate n ⊕ J × Mark)) :=
  (fins (n + 3)).bind fun u => (signs (name u)).bind fun l =>
    [[(.inl .latch, true), (.inl (.left u), false), (.inr l.1, l.2)],
      [(.inl .latch, false), (.inl (.right u), false), (.inr l.1, l.2)]]

theorem tell_short : ∀ c : Rule (Shown n ⊕ Helper n),
    (c.filterMap (tell (J := J))).length ≤ c.length
  | [] => Nat.le_refl _
  | l :: c => by
    have ih := tell_short c
    rw [List.filterMap_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem frame_short (σ : Fin (n + 3) → Fin (n + 2) → Bool) (c : Rule (Plate n ⊕ J × Mark))
    (h : c ∈ frame J σ) : c.length ≤ 3 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  exact Nat.le_trans (tell_short d) (rules_small d (List.mem_filter.1 hd).1)

theorem posts_short (name : Fin (n + 3) → V) (signs : V → List ((J × Mark) × Bool))
    (c : Rule (Plate n ⊕ J × Mark)) (h : c ∈ posts name signs) : c.length ≤ 3 := by
  obtain ⟨u, _, h⟩ := List.mem_bind.1 h
  obtain ⟨l, _, h⟩ := List.mem_bind.1 h
  rcases List.mem_cons.1 h with rfl | h
  · exact Nat.le_refl 3
  · rw [List.mem_singleton.1 h]
    exact Nat.le_refl 3

/-- One rule with built-in switches says the same as the rule with switches. -/
theorem tell_holds {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s : Plate n → Bool}
    {m : J × Mark → Bool} (c : Rule (Shown n ⊕ Helper n)) :
    (open' σ c = true → Holds (c.filterMap tell) (join s m)) ↔
      Holds c (join (full σ s) (helps s)) := by
  constructor
  · intro h
    by_cases o : open' σ c = true
    · obtain ⟨l', hl', e⟩ := h o
      obtain ⟨l, hl, t⟩ := List.mem_filterMap.1 hl'
      refine ⟨l, hl, ?_⟩
      obtain ⟨i, b⟩ := l
      cases i with
      | inl x => cases x <;> simp [tell] at t <;> subst t <;> exact e
      | inr i => simp [tell] at t; subst t; exact e
    · unfold open' at o
      rw [List.all_eq_true] at o
      have ⟨l, hl⟩ := Classical.not_forall.1 o
      have ⟨hl, no⟩ := Classical.not_imp.1 hl
      refine ⟨l, hl, ?_⟩
      obtain ⟨i, b⟩ := l
      cases i with
      | inr i => exact absurd rfl no
      | inl x =>
        cases x with
        | switch u i =>
          have no : ¬ (σ u i != b) = true := no
          show σ u i = b
          revert no
          cases σ u i <;> cases b <;> simp
        | _ => exact absurd rfl no
  · intro ⟨l, hl, e⟩ o
    unfold open' at o
    rw [List.all_eq_true] at o
    have o := o l hl
    obtain ⟨i, b⟩ := l
    cases i with
    | inr i => exact ⟨_, List.mem_filterMap.2 ⟨_, hl, rfl⟩, e⟩
    | inl x =>
      cases x with
      | switch u i =>
        have o : (σ u i != b) = true := o
        have e : σ u i = b := e
        rw [e] at o
        cases b <;> exact absurd o (by decide)
      | _ => exact ⟨_, List.mem_filterMap.2 ⟨_, hl, rfl⟩, e⟩

theorem frame_iff {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s : Plate n → Bool}
    {m : J × Mark → Bool} :
    Meets (frame J σ) (join s m) ↔ Written (OneLatch.rules n) (full σ s) (helps s) := by
  constructor
  · intro h c hc
    exact (tell_holds c).1 fun o =>
      h _ (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, o⟩, rfl⟩)
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have hd := List.mem_filter.1 hd
    exact (tell_holds d).2 (h d hd.1) hd.2

/-- The signs in the room `v` are right. -/
def Good (signs : V → List ((J × Mark) × Bool)) (v : V) (X : J → Nat) : Prop :=
  ∀ l, l ∈ signs v → feel X l.1 = l.2

theorem posts_iff {name : Fin (n + 3) → V} {signs : V → List ((J × Mark) × Bool)}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s : Plate n → Bool} {X : J → Nat}
    (ok : OneLatch.Legal (full σ s)) :
    Meets (posts name signs) (join s (feel X)) ↔ Good signs (name (seen (full σ s))) X := by
  have on : ∀ {b : Bool}, b ≠ false ↔ b = true := by decide
  have off : ∀ {b : Bool}, b ≠ true ↔ b = false := by decide
  have one : ∀ u (l : (J × Mark) × Bool), Holds ([(.inl .latch, true), (.inl (.left u), false),
      (.inr l.1, l.2)] : Rule (Plate n ⊕ J × Mark)) (join s (feel X)) ↔
      (s .latch = false → s (.left u) = true → feel X l.1 = l.2) := fun u l => by
    rw [holds_if]
    exact imp_congr off (imp_congr on Iff.rfl)
  have two : ∀ u (l : (J × Mark) × Bool), Holds ([(.inl .latch, false), (.inl (.right u), false),
      (.inr l.1, l.2)] : Rule (Plate n ⊕ J × Mark)) (join s (feel X)) ↔
      (s .latch = true → s (.right u) = true → feel X l.1 = l.2) := fun u l => by
    rw [holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  constructor
  · intro h l hl
    have mem : ∀ c, c ∈ ([[(.inl .latch, true), (.inl (.left (seen (full σ s))), false),
        (.inr l.1, l.2)], [(.inl .latch, false), (.inl (.right (seen (full σ s))), false),
        (.inr l.1, l.2)]] : List (Rule (Plate n ⊕ J × Mark))) → Holds c (join s (feel X)) :=
      fun c hc => h c (List.mem_bind.2 ⟨_, fins_complete _ _, List.mem_bind.2 ⟨l, hl, hc⟩⟩)
    cases p : s .latch with
    | false => exact (one _ l).1 (mem _ (List.mem_cons_self _ _)) p (ok.left p)
    | true =>
      exact (two _ l).1 (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))) p (ok.right p)
  · intro h c hc
    obtain ⟨u, _, hc⟩ := List.mem_bind.1 hc
    obtain ⟨l, hl, hc⟩ := List.mem_bind.1 hc
    rcases List.mem_cons.1 hc with rfl | hc
    · refine (one u l).2 fun p q => ?_
      have e : u = seen (full σ s) := (ok.left_iff p u).1 q
      exact h l (e ▸ hl)
    · rw [List.mem_singleton.1 hc]
      refine (two u l).2 fun p q => ?_
      have e : u = seen (full σ s) := (ok.right_iff p u).1 q
      exact h l (e ▸ hl)

/-! ### The plates lead the walker -/

/-- The house rule for the plates. With `b = true` it is the latch of `OneLatch.lean`. -/
def law {n : Nat} (b : Bool) (x y : Shown n → Bool) : Prop :=
  Kept x y ∧ (b = true → x .latch = true → y .latch = false → x .button = true)

/-- The map in which the one-way doors open both ways if there is no latch. -/
def doors {V : Type} (b : Bool) (W : Puzzle V) : Puzzle V := if b then W else both W

/-- `latch_plays` and `free_plays` of `OneLatch.lean` in one statement. -/
theorem law_plays {V : Type} {n : Nat} {name : Fin (n + 3) → V} (onto : ∀ v, ∃ u, name u = v)
    (W : Puzzle V) (b : Bool) {x y : Shown n → Bool} (hx : OneLatch.Legal x)
    (hy : OneLatch.Legal y) (sx : Set (OneLatch.code name W) x)
    (sy : Set (OneLatch.code name W) y) (k : Nat) :
    OneLatch.Run (Moves (law b) OneLatch.Legal) (reading name) x k y ↔
      (doors b W).Route (reading name x) k (reading name y) := by
  cases b with
  | true =>
    exact latch_plays (fun s t h => ⟨h.1, fun _ => (wheel_latch h).2⟩) (fun s t h => ⟨h.1, h.2 rfl⟩)
      onto W hx hy sx sy k
  | false =>
    have e : (law false : (Shown n → Bool) → (Shown n → Bool) → Prop) = Kept := by
      funext s t
      exact propext ⟨fun h => h.1, fun h => ⟨h, fun c => absurd c (by simp)⟩⟩
    rw [e]
    exact free_plays onto W hx hy sx sy k

section rig

variable {n : Nat} {J V : Type} (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → V)
  (signs : V → List ((J × Mark) × Bool)) (spot : V → (J → Nat) → Nat)
  (base : Fin 3 → Plate n → Bool)

/-- The machine for a map with signs. -/
def rig : Machine J where
  Plate := Plate n
  listed := inferInstance
  rules := frame J σ ++ posts name signs
  latch := .latch
  button := .button
  home := base

/-- The room that the plates show. -/
def room (s : Plate n → Bool) : V := reading name (full σ s)

/-- The position that an arrangement shows. -/
def shows (s : (Plate n → Bool) × (J → Nat)) : Nat := spot (room σ name s.1) s.2

variable {σ name signs spot base}

theorem rig_legal {s : (Plate n → Bool) × (J → Nat)} :
    (rig σ name signs base).Legal s ↔
      Written (OneLatch.rules n) (full σ s.1) (helps s.1) ∧ Good signs (room σ name s.1) s.2 := by
  have split : (rig σ name signs base).Legal s ↔ Meets (frame J σ) (join s.1 (feel s.2)) ∧
      Meets (posts name signs) (join s.1 (feel s.2)) :=
    ⟨fun h => ⟨fun c hc => h c (List.mem_append.2 (Or.inl hc)),
      fun c hc => h c (List.mem_append.2 (Or.inr hc))⟩,
      fun h c hc => (List.mem_append.1 hc).elim (h.1 c) (h.2 c)⟩
  rw [split, frame_iff]
  constructor
  · intro ⟨a, b⟩
    exact ⟨a, (posts_iff ((rules_same.positions _).2 ⟨_, a⟩)).1 b⟩
  · intro ⟨a, b⟩
    exact ⟨a, (posts_iff ((rules_same.positions _).2 ⟨_, a⟩)).2 b⟩

theorem legal_of {s : (Plate n → Bool) × (J → Nat)} (h : (rig σ name signs base).Legal s) :
    OneLatch.Legal (full σ s.1) := (rules_same.positions _).2 ⟨_, (rig_legal.1 h).1⟩

theorem pack_legal {x : Shown n → Bool} {h : Helper n → Bool} {X : J → Nat} (sx : Set σ x)
    (w : Written (OneLatch.rules n) x h) (g : Good signs (reading name x) X) :
    (rig σ name signs base).Legal (pack x h, X) := by
  refine rig_legal.2 ⟨?_, ?_⟩
  · show Written (OneLatch.rules n) (full σ (pack x h)) h
    rw [full_pack h sx]
    exact w
  · show Good signs (reading name (full σ (pack x h))) X
    rw [full_pack h sx]
    exact g

theorem pack_room {x : Shown n → Bool} (h : Helper n → Bool) (sx : Set σ x) :
    room σ name (pack x h) = reading name x := by
  unfold room
  rw [full_pack h sx]

theorem pack_move {x y : Shown n → Bool} (h : Helper n → Bool) (sx : Set σ x) (sy : Set σ y)
    (m : OneMove x y) : OneMove (pack x h) (pack y h) := by
  obtain ⟨i, hi, same⟩ := m
  have lift : ∀ (p : Plate n) , (∀ j, j ≠ p → pack y h j = pack x h j) →
      pack y h p ≠ pack x h p → OneMove (pack x h) (pack y h) := fun p a b => ⟨p, b, a⟩
  cases i with
  | switch u i => exact absurd ((sy u i).trans (sx u i).symm) hi
  | left u =>
    refine lift (.left u) (fun j hj => ?_) hi
    cases j with
    | left w => exact same _ fun e => hj (by cases e; rfl)
    | help w => rfl
    | _ => exact same _ (by simp)
  | right u =>
    refine lift (.right u) (fun j hj => ?_) hi
    cases j with
    | right w => exact same _ fun e => hj (by cases e; rfl)
    | help w => rfl
    | _ => exact same _ (by simp)
  | latch =>
    refine lift .latch (fun j hj => ?_) hi
    cases j with
    | latch => exact absurd rfl hj
    | help w => rfl
    | _ => exact same _ (by simp)
  | button =>
    refine lift .button (fun j hj => ?_) hi
    cases j with
    | button => exact absurd rfl hj
    | help w => rfl
    | _ => exact same _ (by simp)

theorem help_move {x : Shown n → Bool} {g h : Helper n → Bool} (m : OneMove g h) :
    OneMove (pack x g) (pack x h) := by
  obtain ⟨i, hi, same⟩ := m
  refine ⟨.help i, hi, fun j hj => ?_⟩
  cases j with
  | help w => exact same w fun e => hj (by rw [e])
  | _ => rfl

/-- A play of the whole machine. -/
abbrev Tour (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → V)
    (signs : V → List ((J × Mark) × Bool)) (spot : V → (J → Nat) → Nat)
    (base : Fin 3 → Plate n → Bool) (b : Bool) (s : (Plate n → Bool) × (J → Nat)) (k : Nat)
    (t : (Plate n → Bool) × (J → Nat)) : Prop :=
  OneLatch.Run ((rig σ name signs base).Move b) (shows σ name spot) s k t

/-- Moves of helpers change nothing that matters. -/
theorem play_zero {b : Bool} {X : J → Nat} {x y : Shown n → Bool} {h g : Helper n → Bool} {k : Nat}
    (p : Play (Written (OneLatch.rules n)) x h k y g) (zero : k = 0) (sx : Set σ x)
    (good : Good signs (reading name x) X) :
    y = x ∧ Tour σ name signs spot base b (pack x h, X) 0 (pack x g, X) := by
  induction p with
  | stay _ => exact ⟨rfl, .stay⟩
  | @hidden k y g g' before m ok ih =>
    obtain ⟨e, r⟩ := ih zero
    subst e
    have a := pack_legal (base := base) sx before.finish good
    have b := pack_legal (base := base) sx ok good
    refine ⟨rfl, .still r ⟨a, b, Or.inl ⟨help_move m, rfl⟩, fun _ p q => ?_⟩ ?_⟩
    · exact absurd (p.symm.trans q) (by simp)
    · show spot (room σ name _) X = spot (room σ name _) X
      rw [pack_room _ sx, pack_room _ sx]
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- One move of a shown plate, with moves of helpers before and after it. -/
theorem play_one {b : Bool} {X : J → Nat} {x y : Shown n → Bool} {h g : Helper n → Bool} {k : Nat}
    (p : Play (Written (OneLatch.rules n)) x h k y g) (one : k = 1) (sx : Set σ x) (sy : Set σ y)
    (gx : Good signs (reading name x) X) (gy : Good signs (reading name y) X) (obey : law b x y) :
    (spot (reading name y) X = spot (reading name x) X →
      Tour σ name signs spot base b (pack x h, X) 0 (pack y g, X)) ∧
    (spot (reading name y) X ≠ spot (reading name x) X →
      Tour σ name signs spot base b (pack x h, X) 1 (pack y g, X)) := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | @hidden k y g g' before m ok ih =>
    obtain ⟨r, r'⟩ := ih one sy gy obey
    have a := pack_legal (base := base) sy before.finish gy
    have c := pack_legal (base := base) sy ok gy
    have step : (rig σ name signs base).Move b (pack y g, X) (pack y g', X) :=
      ⟨a, c, Or.inl ⟨help_move m, rfl⟩, fun _ p q => absurd (p.symm.trans q) (by simp)⟩
    have e : shows σ name spot (pack y g', X) = shows σ name spot (pack y g, X) := by
      show spot (room σ name _) X = spot (room σ name _) X
      rw [pack_room _ sy, pack_room _ sy]
    exact ⟨fun c => .still (r c) step e, fun c => .still (r' c) step e⟩
  | @visible k y g z before m ok _ =>
    obtain ⟨e, r⟩ := play_zero (b := b) (spot := spot) (base := base) before (by omega) sx gx
    subst e
    have a := pack_legal (base := base) sx before.finish gx
    have c := pack_legal (base := base) sy ok gy
    have step : (rig σ name signs base).Move b (pack y g, X) (pack z g, X) :=
      ⟨a, c, Or.inl ⟨pack_move g sx sy m, rfl⟩, obey.2⟩
    have ea : shows σ name spot (pack y g, X) = spot (reading name y) X := by
      show spot (room σ name _) X = _
      rw [pack_room _ sx]
    have ec : shows σ name spot (pack z g, X) = spot (reading name z) X := by
      show spot (room σ name _) X = _
      rw [pack_room _ sy]
    exact ⟨fun c => .still r step (by rw [ea, ec]; exact c),
      fun c => .turn r step (by rw [ea, ec]; exact c)⟩

/-- A run of the shown plates that changes the room at most once can be played with the whole
machine, while the sliders rest. -/
theorem run_lift {b : Bool} {X : J → Nat} {x y : Shown n → Bool} {k : Nat}
    (p : OneLatch.Run (Moves (law b) OneLatch.Legal) (reading name) x k y) (sx : Set σ x)
    {h : Helper n → Bool} (w : Written (OneLatch.rules n) x h)
    (gx : Good signs (reading name x) X) :
    (k = 0 → reading name y = reading name x ∧ Set σ y ∧
      ∀ g, Written (OneLatch.rules n) y g →
        Tour σ name signs spot base b (pack x h, X) 0 (pack y g, X)) ∧
    (k = 1 → Good signs (reading name y) X → Set σ y ∧
      ∀ g, Written (OneLatch.rules n) y g →
        (spot (reading name y) X = spot (reading name x) X →
          Tour σ name signs spot base b (pack x h, X) 0 (pack y g, X)) ∧
        (spot (reading name y) X ≠ spot (reading name x) X →
          Tour σ name signs spot base b (pack x h, X) 1 (pack y g, X))) := by
  have keep : ∀ {y z : Shown n → Bool}, Set σ y → law b y z → Set σ z := fun sy l u i =>
    (l.1 u i).trans (sy u i)
  have step : ∀ {y z : Shown n → Bool} {g g' : Helper n → Bool},
      Moves (law b) OneLatch.Legal y z → Written (OneLatch.rules n) y g →
      Written (OneLatch.rules n) z g' → Play (Written (OneLatch.rules n)) y g 1 z g' :=
    fun m a c => (rules_same.solutions 1 _ _ _ _ a c).2 (.move (.stay m.1) m.2.2.1 m.2.1)
  induction p with
  | stay =>
    refine ⟨fun _ => ⟨rfl, sx, fun g wg => ?_⟩, fun e => absurd e (by omega)⟩
    exact (play_zero ((rules_same.solutions 0 _ _ _ _ w wg).2
      (.stay ((rules_same.positions _).2 ⟨_, w⟩))) rfl sx gx).2
  | @still k y z _ m e ih =>
    obtain ⟨g, wg⟩ := (rules_same.positions y).1 m.1
    constructor
    · intro zero
      obtain ⟨e', sy, r⟩ := ih.1 zero
      have sz := keep sy m.2.2.2
      refine ⟨e.trans e', sz, fun g' wg' => ?_⟩
      have gy : Good signs (reading name y) X := e'.symm ▸ gx
      have q := (play_one (spot := spot) (base := base) (step m wg wg') rfl sy sz gy (e.symm ▸ gy)
        m.2.2.2).1 (by rw [e])
      exact (r g wg).then q
    · intro one gz
      have gy : Good signs (reading name y) X := e ▸ gz
      obtain ⟨sy, r⟩ := ih.2 one gy
      have sz := keep sy m.2.2.2
      refine ⟨sz, fun g' wg' => ?_⟩
      have q := (play_one (spot := spot) (base := base) (step m wg wg') rfl sy sz gy gz
        m.2.2.2).1 (by rw [e])
      rw [e]
      exact ⟨fun c => ((r g wg).1 c).trans q, fun c => ((r g wg).2 c).trans q⟩
  | @turn k y z _ m _ ih =>
    obtain ⟨g, wg⟩ := (rules_same.positions y).1 m.1
    refine ⟨fun c => absurd c (Nat.succ_ne_zero _), fun one gz => ?_⟩
    obtain ⟨e', sy, r⟩ := ih.1 (by omega)
    have sz := keep sy m.2.2.2
    refine ⟨sz, fun g' wg' => ?_⟩
    have gy : Good signs (reading name y) X := e'.symm ▸ gx
    have q := play_one (spot := spot) (base := base) (step m wg wg') rfl sy sz gy gz m.2.2.2
    rw [← e']
    refine ⟨fun c => (r g wg).trans (q.1 c), fun c => ?_⟩
    have h := (r g wg).trans (q.2 c)
    rw [Nat.zero_add] at h
    exact h

/-- **Two arrangements with the same sliders are joined when their rooms are equal or a door leads
from the first room to the second one.** -/
theorem rig_joined {W : Puzzle V} (onto : ∀ v, ∃ u, name u = v) (b : Bool)
    {s t : (Plate n → Bool) × (J → Nat)}
    (hs : (rig (OneLatch.code name W) name signs base).Legal s)
    (ht : (rig (OneLatch.code name W) name signs base).Legal t) (same : t.2 = s.2) :
    (room (OneLatch.code name W) name t.1 = room (OneLatch.code name W) name s.1 →
      Tour (OneLatch.code name W) name signs spot base b s 0 t) ∧
    ((doors b W).move (room (OneLatch.code name W) name s.1)
        (room (OneLatch.code name W) name t.1) →
      (shows (OneLatch.code name W) name spot t = shows (OneLatch.code name W) name spot s →
        Tour (OneLatch.code name W) name signs spot base b s 0 t) ∧
      (shows (OneLatch.code name W) name spot t ≠ shows (OneLatch.code name W) name spot s →
        Tour (OneLatch.code name W) name signs spot base b s 1 t)) := by
  obtain ⟨s, X⟩ := s
  obtain ⟨t, Y⟩ := t
  have same : Y = X := same
  subst same
  have ls := rig_legal.1 hs
  have lt := rig_legal.1 ht
  have sx := full_set (OneLatch.code name W) s
  have sy := full_set (OneLatch.code name W) t
  have plays := law_plays onto W b (legal_of hs) (legal_of ht) sx sy
  have back : ∀ s : Plate n → Bool, pack (full (OneLatch.code name W) s) (helps s) = s :=
    pack_full _
  constructor
  · intro e
    have e : reading name (full (OneLatch.code name W) t) =
        reading name (full (OneLatch.code name W) s) := e
    have r := (plays 0).2 (by rw [e]; exact .stay)
    have q := ((run_lift (spot := spot) (base := base) r sx ls.1 ls.2).1 rfl).2.2 _ lt.1
    rw [back, back] at q
    exact q
  · intro m
    have r := (plays 1).2 (.move .stay m)
    have q := ((run_lift (spot := spot) (base := base) r sx ls.1 ls.2).2 rfl lt.2).2 _ lt.1
    rw [back, back] at q
    exact q

/-- **What one move can do.** The sliders move and the room stays, or the sliders rest and the
walker stays in his room or passes a door. -/
theorem rig_move {W : Puzzle V} (onto : ∀ v, ∃ u, name u = v) {b : Bool}
    {s t : (Plate n → Bool) × (J → Nat)}
    (m : (rig (OneLatch.code name W) name signs base).Move b s t) :
    (room (OneLatch.code name W) name t.1 = room (OneLatch.code name W) name s.1 ∧
      (t.2 = s.2 ∨ Shift s.2 t.2)) ∨
    (t.2 = s.2 ∧ (doors b W).move (room (OneLatch.code name W) name s.1)
        (room (OneLatch.code name W) name t.1)) := by
  obtain ⟨ls, lt, one, obey⟩ := m
  rcases one with ⟨⟨i, hi, same⟩, e⟩ | ⟨e, m⟩
  · by_cases h : full (OneLatch.code name W) t.1 = full (OneLatch.code name W) s.1
    · exact Or.inl ⟨congrArg (reading name) h, Or.inl e⟩
    · by_cases c : room (OneLatch.code name W) name t.1 = room (OneLatch.code name W) name s.1
      · exact Or.inl ⟨c, Or.inl e⟩
      · refine Or.inr ⟨e, ?_⟩
        have move : OneMove (full (OneLatch.code name W) s.1) (full (OneLatch.code name W) t.1) := by
          have pick : ∀ y : Shown n, full (OneLatch.code name W) t.1 y ≠
              full (OneLatch.code name W) s.1 y → (∀ z, z ≠ y → full (OneLatch.code name W) t.1 z =
                full (OneLatch.code name W) s.1 z) → OneMove (full (OneLatch.code name W) s.1)
                  (full (OneLatch.code name W) t.1) := fun y a b => ⟨y, a, b⟩
          cases i with
          | help i =>
            refine absurd (funext fun y => ?_) h
            cases y with
            | switch u i => rfl
            | _ => exact same _ (by simp)
          | left u =>
            refine pick (.left u) hi fun z hz => ?_
            cases z with
            | switch u i => rfl
            | left w => exact same _ fun e => hz (by cases e; rfl)
            | _ => exact same _ (by simp)
          | right u =>
            refine pick (.right u) hi fun z hz => ?_
            cases z with
            | switch u i => rfl
            | right w => exact same _ fun e => hz (by cases e; rfl)
            | _ => exact same _ (by simp)
          | latch =>
            refine pick .latch hi fun z hz => ?_
            cases z with
            | switch u i => rfl
            | latch => exact absurd rfl hz
            | _ => exact same _ (by simp)
          | button =>
            refine pick .button hi fun z hz => ?_
            cases z with
            | switch u i => rfl
            | button => exact absurd rfl hz
            | _ => exact same _ (by simp)
        have r := (law_plays onto W b (legal_of ls) (legal_of lt) (full_set _ _) (full_set _ _) 1).1
          (.turn .stay ⟨legal_of ls, legal_of lt, move, fun _ _ => rfl, obey⟩ c)
        cases r with
        | move r m =>
          cases r with
          | stay => exact m
  · exact Or.inl ⟨by rw [e], Or.inr m⟩

end rig

/-! ### Lists of points and rooms -/

/-- A list for the image of a listed type. -/
def listed_of {A B : Type} [Listed A] (f : A → B) (onto : ∀ b, ∃ a, f a = b) : Listed B :=
  ⟨Listed.all.map f, fun b => let ⟨a, h⟩ := onto b
    List.mem_map.2 ⟨a, Listed.complete a, h⟩⟩

instance {A B : Type} [Listed A] [Listed B] : Listed (A × B) :=
  ⟨Listed.all.bind fun a => Listed.all.map fun b => (a, b), fun ⟨a, b⟩ =>
    List.mem_bind.2 ⟨a, Listed.complete a, List.mem_map.2 ⟨b, Listed.complete b, rfl⟩⟩⟩

instance : Listed Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

instance {A : Type} [Listed A] : Listed (Option A) :=
  ⟨none :: Listed.all.map some, fun a => by cases a <;> simp [Listed.complete]⟩

/-- Every point of the hidden program, with a number for its kind. -/
def point {Q : Type} {L : Nat} (a : Fin 13 × Bool × Q × Fin (L + 1) × Fin (L + 1)) : Point Q L :=
  match a with
  | (0, b, q, _, _) => .burn b q
  | (1, b, q, i, _) => .cut b q i
  | (2, b, q, _, _) => .full b q
  | (3, b, q, i, _) => .heal b q i
  | (4, b, q, i, k) => .fill b q i k
  | (5, b, q, i, k) => .tip b q i k
  | (6, b, _, i, _) => .div b i
  | (7, b, _, _, _) => .whole b
  | (8, b, _, _, _) => .test b
  | (9, b, _, _, _) => .mark b
  | (10, b, _, _, _) => .lift b
  | (11, b, _, _, _) => .shift b
  | (12, _, _, _, _) => .exit

theorem point_onto {Q : Type} {L : Nat} (q : Q) (c : Point Q L) : ∃ a, point a = c := by
  cases c with
  | burn b q => exact ⟨(0, b, q, 0, 0), rfl⟩
  | cut b q i => exact ⟨(1, b, q, i, 0), rfl⟩
  | full b q => exact ⟨(2, b, q, 0, 0), rfl⟩
  | heal b q i => exact ⟨(3, b, q, i, 0), rfl⟩
  | fill b q i k => exact ⟨(4, b, q, i, k), rfl⟩
  | tip b q i k => exact ⟨(5, b, q, i, k), rfl⟩
  | div b i => exact ⟨(6, b, q, i, 0), rfl⟩
  | whole b => exact ⟨(7, b, q, 0, 0), rfl⟩
  | test b => exact ⟨(8, b, q, 0, 0), rfl⟩
  | mark b => exact ⟨(9, b, q, 0, 0), rfl⟩
  | lift b => exact ⟨(10, b, q, 0, 0), rfl⟩
  | shift b => exact ⟨(11, b, q, 0, 0), rfl⟩
  | exit => exact ⟨(12, false, q, 0, 0), rfl⟩

/-- Three colours, one for each rail. -/
def three (g : Fin 3 × Fin 3 × Fin 3) : Rail → Fin 3
  | .top => g.1
  | .mid => g.2.1
  | .low => g.2.2

/-- Every room, with a number for its kind. -/
def place' {C : Type} (a : Fin 5 × C × (Fin 3 × Fin 3 × Fin 3) × Bool × Fin 3) : Room C :=
  match a with
  | (0, c, g, _, _) => .lock c (three g)
  | (1, c, g, _, _) => .step c (three g)
  | (2, c, g, _, _) => .none c (three g)
  | (3, _, _, b, r) => .enter b r
  | (4, _, _, _, r) => .home r

theorem place_onto {C : Type} (c : C) (v : Room C) : ∃ a, place' a = v := by
  have eta : ∀ g : Rail → Fin 3, three (g .top, g .mid, g .low) = g := fun g => by
    funext i; cases i <;> rfl
  cases v with
  | lock c g => exact ⟨(0, c, (g .top, g .mid, g .low), false, 0), by simp [place', eta]⟩
  | step c g => exact ⟨(1, c, (g .top, g .mid, g .low), false, 0), by simp [place', eta]⟩
  | none c g => exact ⟨(2, c, (g .top, g .mid, g .low), false, 0), by simp [place', eta]⟩
  | enter b r => exact ⟨(3, c, (0, 0, 0), b, r), rfl⟩
  | home r => exact ⟨(4, c, (0, 0, 0), false, r), rfl⟩

/-- The members of a listed type can be numbered from 0 to `n + 2`, perhaps with repetitions. -/
theorem numbered {P : Type} [Listed P] (p : P) :
    ∃ (n : Nat) (name : Fin (n + 3) → P), ∀ q, ∃ u, name u = q := by
  refine ⟨size P, fun u => (Listed.all[u.val]?).getD p, fun q => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
  have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
  refine ⟨⟨i, by omega⟩, ?_⟩
  show (Listed.all[i]?).getD p = q
  rw [← List.get?_eq_getElem?, hi]
  rfl

/-! ### The machine is the puzzle -/

/-- The plates stand as in the setting `home` for the colour of stop `p`. The slider `first` is at
stop `p`, and all other sliders are at stop 0. -/
def Machine.at {J : Type} [DecidableEq J] (B : Machine J) (first : J) (p : Nat) : B.State :=
  (B.home (shade p), fun j => if j = first then p else 0)

/-- **The machine `B` is the puzzle `Z`.** Every arrangement `s` shows a position `pos s`. At home the
position is the stop of the slider `first`. For any two legal arrangements and every `k` there is a
play from the first one to the second one in which the position changes exactly `k` times if and
only if the puzzle has a solution with exactly `k` moves. -/
structure Machine.Plays {J : Type} [DecidableEq J] (B : Machine J) (first : J) (latched : Bool)
    (pos : B.State → Nat) (Z : Puzzle Nat) : Prop where
  home : ∀ p, B.Legal (B.at first p) ∧ pos (B.at first p) = p
  same : ∀ k s t, B.Legal s → B.Legal t →
    (OneLatch.Run (B.Move latched) pos s k t ↔ Z.Route (pos s) k (pos t))

/-- The map of a hidden program. Two rooms are joined by a door when it never changes the position.
For each colour of the first slider one more door leads from the left to the right entrance. -/
def chart {C : Type} (act : C → Act C) (start : Bool → C) : Puzzle (Room C) where
  move v w := v ≠ w ∧ (Safe act start v w ∨ ∃ r, v = .enter false r ∧ w = .enter true r)
  changes _ h := h.1 rfl

section final

variable {C : Type} {act : C → Act C} {start : Bool → C}

/-- **A hidden program with two entrances makes a puzzle.** The program comes to its exit from
everywhere. The two entrances with the number `t` lead to the numbers `f false t` and `f true t`. The
moves of the puzzle are the pairs of different numbers that come up in this way. -/
theorem program_plays (all : ∀ s, ∃ u, Goes act s u ∧ Done act u) {n : Nat}
    {name : Fin (n + 3) → Room C} (onto : ∀ v, ∃ u, name u = v) {f : Bool → Nat → Nat}
    (ends : ∀ b t, out act (start b, stops t 0 0) = f b t) {Z : Puzzle Nat}
    (list : ∀ p q, Z.move p q ↔ p ≠ q ∧ ∃ t, f false t = p ∧ f true t = q) :
    ∃ base : Fin 3 → Plate n → Bool, ∀ b,
      (rig (OneLatch.code name (chart act start)) name (signs act) base).Plays .top b
        (shows (OneLatch.code name (chart act start)) name (spot act start)) (doors b Z) := by
  let σ := OneLatch.code name (chart act start)
  -- For every room there are plates that show it.
  have stand : ∀ v : Room C, ∃ s : Plate n → Bool, room σ name s = v ∧
      Written (OneLatch.rules n) (full σ s) (helps s) := by
    intro v
    obtain ⟨u, hu⟩ := onto v
    have set : Set σ (calm σ u) := fun _ _ => rfl
    obtain ⟨h, w⟩ := (rules_same.positions _).1 (calm_legal σ u)
    refine ⟨pack (calm σ u) h, ?_, ?_⟩
    · rw [pack_room h set]
      show name (seen (calm σ u)) = v
      rw [calm_seen, hu]
    · rw [full_pack h set]
      exact w
  let base : Fin 3 → Plate n → Bool := fun r => Classical.choose (stand (.home r))
  have based : ∀ r, room σ name (base r) = .home r ∧
      Written (OneLatch.rules n) (full σ (base r)) (helps (base r)) := fun r =>
    Classical.choose_spec (stand (.home r))
  refine ⟨base, fun b => ?_⟩
  let B := rig σ name (signs act) base
  let pos := shows σ name (spot act start)
  have legal : ∀ {s : Plate n → Bool} {v : Room C} {X : Rail → Nat}, room σ name s = v →
      Written (OneLatch.rules n) (full σ s) (helps s) → Right act v X → B.Legal (s, X) :=
    fun e w g => rig_legal.2 ⟨w, e ▸ g⟩
  have right : ∀ {s : B.State}, B.Legal s → Right act (room σ name s.1) s.2 := fun h =>
    (rig_legal.1 h).2
  have tops : ∀ p, (fun j => if j = Rail.top then p else 0) = stops p 0 0 := fun p => by
    funext j; cases j <;> rfl
  have home : ∀ p, B.Legal (B.at .top p) ∧ pos (B.at .top p) = p := by
    intro p
    have e : B.at .top p = (base (shade p), stops p 0 0) := by
      show (base (shade p), _) = _
      rw [tops]
    rw [e]
    refine ⟨legal (based _).1 (based _).2 (right_home.2 rfl), ?_⟩
    show spot act start (room σ name (base (shade p))) (stops p 0 0) = p
    rw [(based _).1]
    rfl
  -- Hidden moves of the walker are hidden moves of the machine.
  have hide : ∀ {a c : Room C × (Rail → Nat)}, Hidden act start a c →
      ∀ s t : B.State, B.Legal s → B.Legal t → room σ name s.1 = a.1 → s.2 = a.2 →
        room σ name t.1 = c.1 → t.2 = c.2 → OneLatch.Run (B.Move b) pos s 0 t := by
    intro a c p
    induction p with
    | stay =>
      intro s t hs ht e1 e2 e3 e4
      exact (rig_joined onto b hs ht (e4.trans e2.symm)).1 (e3.trans e1.symm)
    | @door v w X _ safe gv gw ih =>
      intro s t hs ht e1 e2 e3 e4
      obtain ⟨m, em, wm⟩ := stand v
      have hm : B.Legal (m, X) := legal em wm gv
      have one := ih s (m, X) hs hm e1 e2 em rfl
      refine one.then ?_
      have two := rig_joined (spot := spot act start) (base := base) onto b hm ht e4
      by_cases e : v = w
      · exact two.1 (e3.trans (e.symm.trans em.symm))
      · refine (two.2 ?_).1 ?_
        · have mv : (chart act start).move (room σ name m) (room σ name t.1) := by
            rw [em, e3]
            exact ⟨e, Or.inl safe⟩
          cases b with
          | true => exact mv
          | false => exact Or.inl mv
        · show spot act start (room σ name t.1) t.2 = spot act start (room σ name m) X
          rw [e3, e4, em]
          exact (safe X gv gw).symm
    | @slide v X Y _ gv gw shift ih =>
      intro s t hs ht e1 e2 e3 e4
      obtain ⟨m, em, wm⟩ := stand v
      have hm : B.Legal (m, X) := legal em wm gv
      have hm' : B.Legal (m, Y) := legal em wm gw
      have one := ih s (m, X) hs hm e1 e2 em rfl
      have two : B.Move b (m, X) (m, Y) := ⟨hm, hm', Or.inr ⟨rfl, shift⟩, fun _ p q =>
        absurd (p.symm.trans q) (by simp)⟩
      have same : pos (m, Y) = pos (m, X) := by
        show spot act start (room σ name m) Y = spot act start (room σ name m) X
        rw [em]
        exact (spot_shift all gv gw shift).symm
      exact (one.still two same).then ((rig_joined onto b hm' ht e4).1 (e3.trans em.symm))
  -- From every arrangement we get home, and back.
  have go_home : ∀ s : B.State, B.Legal s → ∀ t : B.State, B.Legal t →
      room σ name t.1 = .home (shade (pos s)) → t.2 = stops (pos s) 0 0 →
      OneLatch.Run (B.Move b) pos s 0 t ∧ OneLatch.Run (B.Move b) pos t 0 s := by
    intro s hs t ht e1 e2
    have w := walk_home (start := start) all (right hs)
    exact ⟨hide w s t hs ht rfl rfl e1 e2, hide w.symm t s ht hs e1 e2 rfl rfl⟩
  have home_room : ∀ p, room σ name (B.at .top p).1 = .home (shade p) := fun p => (based _).1
  have home_stops : ∀ p, (B.at .top p).2 = stops p 0 0 := tops
  refine ⟨home, fun k s t hs ht => ⟨fun p => ?_, fun r => ?_⟩⟩
  · -- Every play is a solution.
    clear ht
    have gate : ∀ r X, Right act (.enter false r) X → spot act start (.enter false r) X ≠
        spot act start (.enter true r) X →
        Z.move (spot act start (.enter false r) X) (spot act start (.enter true r) X) := by
      intro r X g ne
      have g := right_enter.1 g
      have e : X = stops (X .top) 0 0 := by
        have h := stops_eta X
        rw [g.2.1, g.2.2] at h
        exact h
      refine (list _ _).2 ⟨ne, X .top, ?_, ?_⟩
      · rw [← ends, ← e]; rfl
      · rw [← ends, ← e]; rfl
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | @turn k u w _ m ne ih =>
      refine .move ih ?_
      have gu := right m.before
      have gw := right m.behind
      have ne : spot act start (room σ name w.1) w.2 ≠ spot act start (room σ name u.1) u.2 := ne
      rcases rig_move onto m with ⟨e, e' | e'⟩ | ⟨e, d⟩
      · exact absurd (by rw [e, e']) ne
      · refine absurd ?_ ne
        have gw : Right act (room σ name u.1) w.2 := e ▸ gw
        rw [e]
        exact (spot_shift all gu gw e').symm
      · show (doors b Z).move (spot act start (room σ name u.1) u.2)
          (spot act start (room σ name w.1) w.2)
        rw [e] at gw ne ⊢
        have through : ∀ {v v' : Room C}, (chart act start).move v v' → Right act v u.2 →
            Right act v' u.2 → spot act start v u.2 ≠ spot act start v' u.2 →
            Z.move (spot act start v u.2) (spot act start v' u.2) := by
          intro v v' d gv gv' ne
          rcases d.2 with safe | ⟨r, rfl, rfl⟩
          · exact absurd (safe _ gv gv') ne
          · exact gate r _ gv ne
        cases b with
        | true => exact through d gu gw (Ne.symm ne)
        | false =>
          rcases d with d | d
          · exact Or.inl (through d gu gw (Ne.symm ne))
          · exact Or.inr (through d gw gu ne)
  · -- Every solution can be played.
    have cross : ∀ p q, (doors b Z).move p q →
        OneLatch.Run (B.Move b) pos (B.at .top p) 1 (B.at .top q) := by
      intro p q m
      have pass : ∀ c d t, c ≠ d → f c t = p → f d t = q → p ≠ q →
          (doors b (chart act start)).move (.enter c (shade t)) (.enter d (shade t)) →
          OneLatch.Run (B.Move b) pos (B.at .top p) 1 (B.at .top q) := by
        intro c d t _ fc fd ne mv
        obtain ⟨m, em, wm⟩ := stand (.enter c (shade t))
        obtain ⟨m', em', wm'⟩ := stand (.enter d (shade t))
        have g : ∀ c, Right act (.enter c (shade t)) (stops t 0 0) := fun c =>
          right_enter.2 ⟨rfl, rfl, rfl⟩
        have hm : B.Legal (m, stops t 0 0) := legal em wm (g c)
        have hm' : B.Legal (m', stops t 0 0) := legal em' wm' (g d)
        have pm : pos (m, stops t 0 0) = p := by
          show spot act start (room σ name m) (stops t 0 0) = p
          rw [em]
          exact (ends c t).trans fc
        have pm' : pos (m', stops t 0 0) = q := by
          show spot act start (room σ name m') (stops t 0 0) = q
          rw [em']
          exact (ends d t).trans fd
        have one := (go_home _ hm _ (home p).1 (by rw [pm]; exact home_room p)
          (by rw [pm]; exact home_stops p)).2
        have three := (go_home _ hm' _ (home q).1 (by rw [pm']; exact home_room q)
          (by rw [pm']; exact home_stops q)).1
        have two := ((rig_joined (spot := spot act start) (base := base) onto b hm hm' rfl).2
          (by
            show (doors b (chart act start)).move (room σ name m) (room σ name m')
            rw [em, em']
            exact mv)).2
          (by
            show pos (m', stops t 0 0) ≠ pos (m, stops t 0 0)
            rw [pm, pm']
            exact fun e => ne e.symm)
        have r := (one.trans two).trans three
        exact r
      have fwd : ∀ r, (chart act start).move (.enter false r) (.enter true r) := fun r =>
        ⟨by simp, Or.inr ⟨r, rfl, rfl⟩⟩
      cases b with
      | true =>
        obtain ⟨ne, t, a, c⟩ := (list p q).1 m
        exact pass false true t (by simp) a c ne (fwd _)
      | false =>
        rcases m with m | m
        · obtain ⟨ne, t, a, c⟩ := (list p q).1 m
          exact pass false true t (by simp) a c ne (Or.inl (fwd _))
        · obtain ⟨ne, t, a, c⟩ := (list q p).1 m
          exact pass true false t (by simp) c a (Ne.symm ne) (Or.inr (fwd _))
    have reach : ∀ {k q}, (doors b Z).Route (pos s) k q →
        OneLatch.Run (B.Move b) pos s k (B.at .top q) := by
      intro k q r
      induction r with
      | stay => exact (go_home s hs _ (home _).1 (home_room _) (home_stops _)).1
      | move _ m ih => exact ih.trans (cross _ _ m)
    exact (reach r).trans (go_home t ht _ (home _).1 (home_room _) (home_stops _)).2

/-- **Three endless rails are enough.** Let `M` be any program with any number of counters that lists
the moves of the puzzle `Z`. The moves may be one-way. Then there is a machine with finitely many
plates, three sliders and finitely many rules, each with at most three choices. With its latch the
machine is the puzzle `Z`. Without the latch it is `Z` with every move made reversible. -/
theorem three_rails {k n : Nat} (M : Program k n) (x y : Fin k) (Z : Puzzle Nat)
    (lists : M.Lists x y Z) :
    ∃ (B : Machine Rail) (pos : B.State → Nat),
      (∀ c, c ∈ B.rules → c.length ≤ 3) ∧ B.latch ≠ B.button ∧
      B.Plays .top true pos Z ∧ B.Plays .top false pos (both Z) := by
  letI : Listed (Point (Option (Fin n)) (bound k)) := listed_of point (point_onto none)
  letI : Listed (Room (Point (Option (Fin n)) (bound k))) := listed_of place' (place_onto .exit)
  obtain ⟨m, name, onto⟩ := numbered (Room.home 0 : Room (Point (Option (Fin n)) (bound k)))
  have list : ∀ p q, Z.move p q ↔
      p ≠ q ∧ ∃ t, told M x y false t = p ∧ told M x y true t = q := by
    intro p q
    rw [lists p q]
    constructor
    · intro ⟨ne, t, s, a, b⟩
      refine ⟨ne, t + 1, ?_, ?_⟩
      · show (if M.shows (M.run t).1 then (M.run t).2 x else 0) = p
        rw [if_pos s, a]
      · show (if M.shows (M.run t).1 then (M.run t).2 y else 0) = q
        rw [if_pos s, b]
    · intro ⟨ne, t, a, b⟩
      refine ⟨ne, ?_⟩
      cases t with
      | zero => exact absurd (a.symm.trans b) ne
      | succ t =>
        have a : (if M.shows (M.run t).1 then (M.run t).2 x else 0) = p := a
        have b : (if M.shows (M.run t).1 then (M.run t).2 y else 0) = q := b
        by_cases s : M.shows (M.run t).1 = true
        · rw [if_pos s] at a b
          exact ⟨t, s, a, b⟩
        · rw [if_neg s] at a b
          exact absurd (a.symm.trans b) ne
  obtain ⟨base, plays⟩ := program_plays (act := hidden M x y) (start := fun b => .burn b none)
    (hidden_ends M x y) onto (hidden_told M x y) list
  refine ⟨_, _, ?_, ?_, plays true, plays false⟩
  · intro c hc
    exact (List.mem_append.1 hc).elim (frame_short _ c) (posts_short _ _ c)
  · show Plate.latch ≠ Plate.button
    simp

end final

end EndlessRails

#print axioms EndlessRails.three_rails
