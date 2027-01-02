import PlatesOnRods
import UniversalBox

/-!
WORK IN PROGRESS. How many hidden pushes a visible move takes.

In the boxes of this library hidden parts move between the moves that a person sees, and the
theorems about these boxes count only the visible moves. A person has to make the hidden pushes
too. This file counts them.

**The box of plates and rods** (`PlatesOnRods`: one hidden rod with four places for every rule of at
most three pieces).

* `rod_step`: before a move of a piece, a rod is pushed at most twice, and only if its rule names
  the moved piece.
* `few_pushes`: so a tour of the pieces needs at most two hidden pushes for every move and every rule
  that names the moved piece. With a little foresight three quarters are enough instead of two, apart
  from five quarters for every rule once.
* `few_pushes_each`: if every piece is in at most `d` rules, a solution with `k` moves costs at most
  `(2 * d + 1) * k` pushes in all, and at most `(3 * d + 4) * k / 4` plus five quarters for every rule.

Unfinished: that these numbers are reached by a puzzle (program check only so far), the counts for
the box of `UniversalBox`, and a general law for boxes with few hidden parts.
-/

namespace HiddenWork

section Rods

open PlatesOnRods

variable {V H I : Type}

/-! ## Runs of single pushes -/

/-- A run of single pushes, first push first. The list names the part of every push. A push moves
one part by one cube, and everything fits before and after it. -/
inductive Run (B : Box V) : (B.Part → Place) → List B.Part → (B.Part → Place) → Prop
  | stay {a} : B.Fits a → Run B a [] a
  | push {a b c p l} : B.Fits a → Slide p a b → Run B b l c → Run B a (p :: l) c

theorem Run.start {B : Box V} {a b : B.Part → Place} {l : List B.Part} (r : Run B a l b) :
    B.Fits a := by
  cases r <;> assumption

theorem Run.trans {B : Box V} {a b c : B.Part → Place} {l m : List B.Part} (r : Run B a l b)
    (q : Run B b m c) : Run B a (l ++ m) c := by
  induction r with
  | stay _ => exact q
  | push fits s _ ih => exact .push fits s (ih q)

/-- The pieces that move in a run, in order. -/
def moves {m : Nat} : List (I ⊕ Fin m) → List I
  | [] => []
  | .inl i :: l => i :: moves l
  | .inr _ :: l => moves l

/-- How often rod `r` is pushed in a run. -/
def pushed {m : Nat} (r : Fin m) : List (I ⊕ Fin m) → Nat
  | [] => 0
  | .inl _ :: l => pushed r l
  | .inr q :: l => (if q = r then 1 else 0) + pushed r l

/-- How many pushes of rods a run has. -/
def rods {m : Nat} : List (I ⊕ Fin m) → Nat
  | [] => 0
  | .inl _ :: l => rods l
  | .inr _ :: l => 1 + rods l

theorem moves_append {m : Nat} (k l : List (I ⊕ Fin m)) : moves (k ++ l) = moves k ++ moves l := by
  induction k with
  | nil => rfl
  | cons p k ih => cases p <;> simp [moves, ih]

theorem pushed_append {m : Nat} (r : Fin m) (k l : List (I ⊕ Fin m)) :
    pushed r (k ++ l) = pushed r k + pushed r l := by
  induction k with
  | nil => simp [pushed]
  | cons p k ih => cases p <;> simp [pushed, ih, Nat.add_assoc]

/-- Every push moves a piece or a rod. -/
theorem length_moves {m : Nat} (l : List (I ⊕ Fin m)) : l.length = (moves l).length + rods l := by
  induction l with
  | nil => rfl
  | cons p l ih => cases p <;> simp only [List.length_cons, moves, rods, ih] <;> omega

/-! ## Tours -/

/-- The pieces of the list move one after the other, and every position on the way meets the
rules. -/
inductive Tour (F : List (Rule I)) : (I → Bool) → List I → (I → Bool) → Prop
  | stay {s} : Meets F s → Tour F s [] s
  | move {s t u i l} : Meets F s → t i ≠ s i → (∀ j, j ≠ i → t j = s j) → Tour F t l u →
      Tour F s (i :: l) u

theorem Tour.start {F : List (Rule I)} {s t : I → Bool} {l : List I} (h : Tour F s l t) :
    Meets F s := by
  cases h <;> assumption

/-- Rule `c` names piece `i`. -/
def Names (c : Rule I) (i : I) : Prop := ∃ b, (i, b) ∈ c

open Classical in
/-- How many moves of the list move a piece that rule `c` names. -/
noncomputable def hits (c : Rule I) : List I → Nat
  | [] => 0
  | i :: l => (if Names c i then 1 else 0) + hits c l

/-- The pushes come in blocks. A block pushes some rods and then moves one piece. It pushes only
rods whose rules name this piece, and each of them at most twice. -/
inductive Blocks (F : List (Rule I)) : List (I ⊕ Fin F.length) → List I → Prop
  | none : Blocks F [] []
  | block {P L i l} : moves P = [] → (∀ r, pushed r P ≠ 0 → Names (F.get r) i) →
      (∀ r, pushed r P ≤ 2) → Blocks F L l → Blocks F (P ++ .inl i :: L) (i :: l)

theorem Blocks.moves_eq {F : List (Rule I)} {L : List (I ⊕ Fin F.length)} {l : List I}
    (b : Blocks F L l) : moves L = l := by
  induction b with
  | none => rfl
  | block e _ _ _ ih => rw [moves_append, e, List.nil_append, moves, ih]

/-! ## One rod -/

/-- The choice that the rod looks at in a place. -/
def at3 (m0 m1 m2 : Bool) (w : Bool × Bool) : Bool := if w.2 then m2 else if w.1 then m1 else m0

/-- The debt of a rod in quarters of a push. `e01` says that choices `0` and `1` are equal, and so
on. `m0`, `m1` and `m2` say which choices are met. -/
def table (e01 e02 e12 m0 m1 m2 : Bool) (w : Bool × Bool) : Nat :=
  match e01, e02, e12 with
  | true, true, _ => 0
  | true, false, _ => if m0 && m2 then 1 else 0
  | false, true, _ => match m0, m1, w with
    | true, true, (false, true) => 5
    | true, true, _ => 1
    | true, false, (false, true) => 2
    | _, _, _ => 0
  | false, false, true => match m0, m1, w with
    | true, true, (true, true) => 5
    | true, true, _ => 1
    | false, true, (true, true) => 2
    | _, _, _ => 0
  | false, false, false => match m0, m1, m2, w with
    | false, false, true, _ => 2
    | true, true, false, _ => 1
    | true, false, true, (false, false) => 3
    | true, false, true, (false, true) => 1
    | true, false, true, (true, true) => 5
    | false, true, true, (true, false) => 3
    | false, true, true, (true, true) => 1
    | false, true, true, (false, true) => 5
    | true, true, true, (_, false) => 4
    | true, true, true, (_, true) => 2
    | _, _, _, _ => 0

theorem table_le : ∀ e01 e02 e12 m0 m1 m2 a b, table e01 e02 e12 m0 m1 m2 (a, b) ≤ 5 := by decide

/-- One move of a piece, seen from one rod. `f0`, `f1` and `f2` say which choices name the piece.
The rod stays, or it is pushed once, or it is pushed twice. -/
def plan (e01 e02 e12 f0 f1 f2 m0 m1 m2 a b : Bool) : Bool :=
  let on := at3 m0 m1 m2
  let on' := at3 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  let old := table e01 e02 e12 m0 m1 m2 (a, b) + if f0 || f1 || f2 then 3 else 0
  let new := table e01 e02 e12 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  (on' (a, b) && decide (new (a, b) ≤ old)) ||
  (on (!a, b) && on' (!a, b) && decide (4 + new (!a, b) ≤ old)) ||
  (on (a, !b) && on' (a, !b) && decide (4 + new (a, !b) ≤ old)) ||
  (on (!a, b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old)) ||
  (on (a, !b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old))

/-- What the ties between the choices say. -/
def ties (e01 e02 e12 f0 f1 f2 m0 m1 m2 : Bool) : Bool :=
  (!e01 || (f0 == f1 && m0 == m1)) && (!e02 || (f0 == f2 && m0 == m2)) &&
  (!e12 || (f1 == f2 && m1 == m2)) && (!(f0 && f1) || e01) && (!(f0 && f2) || e02) &&
  (!(f1 && f2) || e12) && (!(e01 && e02) || e12) && (!(e01 && e12) || e02) && (!(e02 && e12) || e01)

set_option maxRecDepth 100000 in
/-- All cases of one move, checked one by one. -/
theorem plan_ok : ∀ e01 e02 e12 f0 f1 f2 m0 m1 m2 a b,
    (!ties e01 e02 e12 f0 f1 f2 m0 m1 m2 || !at3 m0 m1 m2 (a, b) ||
      !((xor m0 f0) || (xor m1 f1) || (xor m2 f2)) ||
      plan e01 e02 e12 f0 f1 f2 m0 m1 m2 a b) = true := by
  decide

/-- A rod goes from a place to another place with exactly `k` pushes, and every place on the way
is in `A`. -/
inductive Hops (A : Bool × Bool → Prop) : Bool × Bool → Nat → Bool × Bool → Prop
  | stay {w} : A w → Hops A w 0 w
  | hop {w u v k} : A w → Hop w u → Hops A u k v → Hops A w (k + 1) v

theorem Hops.start {A : Bool × Bool → Prop} {w v : Bool × Bool} {k : Nat} (h : Hops A w k v) :
    A w := by
  cases h <;> assumption

theorem Hops.stop {A : Bool × Bool → Prop} {w v : Bool × Bool} {k : Nat} (h : Hops A w k v) :
    A v := by
  induction h with
  | stay h => exact h
  | hop _ _ _ ih => exact ih

/-- Choice `k` of the rule is met. -/
def met (c : Rule I) (s : I → Bool) (k : Nat) : Bool :=
  match choice c k with
  | some l => s l.1 == l.2
  | none => false

theorem met_iff {c : Rule I} {s : I → Bool} {k : Nat} :
    met c s k = true ↔ ∃ l, choice c k = some l ∧ s l.1 = l.2 := by
  unfold met
  cases choice c k with
  | none => simp
  | some l => simp

theorem allowed_met {c : Rule I} (sharp : Sharp c) (ne : c ≠ []) {s : I → Bool}
    (w : Bool × Bool) :
    Allowed c s w ↔ at3 (met c s 0) (met c s 1) (met c s 2) w = true := by
  have e : at3 (met c s 0) (met c s 1) (met c s 2) w = met c s (use w) := by
    unfold at3 use
    cases w.2 <;> cases w.1 <;> rfl
  rw [e, met_iff]
  exact ⟨fun h => h.2 sharp, fun h => ⟨ne, fun _ => h⟩⟩

open Classical in
/-- Choice `k` of the rule names piece `i`. -/
noncomputable def tag (c : Rule I) (i : I) (k : Nat) : Bool := decide (∃ b, choice c k = some (i, b))

open Classical in
/-- Two choices of the rule are equal. -/
noncomputable def tie (c : Rule I) (j k : Nat) : Bool := decide (choice c j = choice c k)

theorem tag_iff {c : Rule I} {i : I} {k : Nat} :
    tag c i k = true ↔ ∃ b, choice c k = some (i, b) := by
  simp only [tag, decide_eq_true_eq]

theorem tie_iff {c : Rule I} {j k : Nat} : tie c j k = true ↔ choice c j = choice c k := by
  simp only [tie, decide_eq_true_eq]

theorem tag_none {c : Rule I} {i : I} (h : ¬ Names c i) (k : Nat) : tag c i k = false := by
  cases e : tag c i k with
  | false => rfl
  | true =>
    obtain ⟨b, hb⟩ := tag_iff.1 e
    exact (h ⟨b, choice_mem hb⟩).elim

open Classical in
/-- The debt of the rod of rule `c`. A rule that names a piece in both positions has no debt. -/
noncomputable def debt (c : Rule I) (s : I → Bool) (w : Bool × Bool) : Nat :=
  if Sharp c then table (tie c 0 1) (tie c 0 2) (tie c 1 2) (met c s 0) (met c s 1) (met c s 2) w
  else 0

theorem debt_le (c : Rule I) (s : I → Bool) (w : Bool × Bool) : debt c s w ≤ 5 := by
  unfold debt
  split
  · exact table_le _ _ _ _ _ _ _ _
  · omega

/-- A move of piece `i` changes exactly the choices that name `i`. -/
theorem met_move {c : Rule I} (ne : c ≠ []) {s t : I → Bool} {i : I} (change : t i ≠ s i)
    (rest : ∀ j, j ≠ i → t j = s j) {k : Nat} (hk : k ≤ 2) :
    met c t k = xor (met c s k) (tag c i k) := by
  obtain ⟨⟨j, b⟩, h⟩ := choice_some ne hk
  have ms : met c s k = (s j == b) := by unfold met; rw [h]
  have mt : met c t k = (t j == b) := by unfold met; rw [h]
  rw [ms, mt]
  by_cases e : j = i
  · rw [tag_iff.2 ⟨b, by rw [h, e]⟩, e]
    revert change
    cases s i <;> cases t i <;> cases b <;> simp
  · have : tag c i k = false := by
      cases g : tag c i k with
      | false => rfl
      | true =>
        obtain ⟨d, hd⟩ := tag_iff.1 g
        rw [h] at hd
        injection hd with hd
        exact (e (congrArg Prod.fst hd)).elim
    rw [this, rest j e, Bool.xor_false]

theorem or_of {e x : Bool} (h : e = true → x = true) : (!e || x) = true := by
  cases e <;> simp_all

theorem or_of_two {e f x : Bool} (h : e = true → f = true → x = true) :
    (!(e && f) || x) = true := by
  cases e <;> cases f <;> simp_all

/-- The choices of a sharp rule satisfy the ties. -/
theorem ties_ok {c : Rule I} (sharp : Sharp c) (i : I) (s : I → Bool) :
    ties (tie c 0 1) (tie c 0 2) (tie c 1 2) (tag c i 0) (tag c i 1) (tag c i 2)
      (met c s 0) (met c s 1) (met c s 2) = true := by
  have same : ∀ j k, tie c j k = true →
      (tag c i j == tag c i k && met c s j == met c s k) = true := by
    intro j k h
    have h := tie_iff.1 h
    unfold tag met
    rw [h]
    simp
  have both : ∀ j k, tag c i j = true → tag c i k = true → tie c j k = true := by
    intro j k hj hk
    obtain ⟨b, hb⟩ := tag_iff.1 hj
    obtain ⟨d, hd⟩ := tag_iff.1 hk
    refine tie_iff.2 ?_
    rw [hb, hd]
    have mb := choice_mem hb
    have md := choice_mem hd
    cases b <;> cases d
    · rfl
    · exact (sharp i md mb).elim
    · exact (sharp i mb md).elim
    · rfl
  unfold ties
  simp only [Bool.and_eq_true (_ && _), Bool.and_eq_true (!_ || _)]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨or_of (same 0 1), or_of (same 0 2)⟩, or_of (same 1 2)⟩, or_of_two (both 0 1)⟩,
    or_of_two (both 0 2)⟩, or_of_two (both 1 2)⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).symm.trans (tie_iff.1 g))⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).trans (tie_iff.1 g))⟩,
    or_of_two fun h g => tie_iff.2 ((tie_iff.1 h).trans (tie_iff.1 g).symm)⟩

theorem Hops.imp {A B : Bool × Bool → Prop} (h : ∀ w, A w → B w) {w v : Bool × Bool} {k : Nat}
    (p : Hops A w k v) : Hops B w k v := by
  induction p with
  | stay a => exact .stay (h _ a)
  | hop a j _ ih => exact .hop (h _ a) j ih

/-- The plan, carried out. -/
theorem plan_use {e01 e02 e12 f0 f1 f2 m0 m1 m2 n0 n1 n2 a b : Bool}
    (tie : ties e01 e02 e12 f0 f1 f2 m0 m1 m2 = true) (h0 : n0 = xor m0 f0) (h1 : n1 = xor m1 f1)
    (h2 : n2 = xor m2 f2) (on : at3 m0 m1 m2 (a, b) = true) (one : (n0 || n1 || n2) = true)
    (f : (f0 || f1 || f2) = true) :
    ∃ k v, Hops (fun u => at3 m0 m1 m2 u = true) (a, b) k v ∧ at3 n0 n1 n2 v = true ∧ k ≤ 2 ∧
      4 * k + table e01 e02 e12 n0 n1 n2 v ≤ 3 + table e01 e02 e12 m0 m1 m2 (a, b) := by
  have all := plan_ok e01 e02 e12 f0 f1 f2 m0 m1 m2 a b
  rw [tie, on, ← h0, ← h1, ← h2, one] at all
  have all : plan e01 e02 e12 f0 f1 f2 m0 m1 m2 a b = true := by simpa using all
  unfold plan at all
  rw [← h0, ← h1, ← h2, f] at all
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, if_true] at all
  have x : ∀ b : Bool, (!b) ≠ b := by decide
  rcases all with (((⟨p, q⟩ | ⟨⟨p, p'⟩, q⟩) | ⟨⟨p, p'⟩, q⟩) | ⟨⟨⟨p, r⟩, p'⟩, q⟩) | ⟨⟨⟨p, r⟩, p'⟩, q⟩
  · exact ⟨0, _, .stay on, p, by omega, by omega⟩
  · exact ⟨1, (!a, b), .hop (u := (!a, b)) on (.inl ⟨x a, rfl⟩) (.stay p), p', by omega, by omega⟩
  · exact ⟨1, (a, !b), .hop (u := (a, !b)) on (.inr ⟨rfl, x b⟩) (.stay p), p', by omega, by omega⟩
  · exact ⟨2, (!a, !b), .hop (u := (!a, b)) on (.inl ⟨x a, rfl⟩)
      (.hop (u := (!a, !b)) p (.inr ⟨rfl, x b⟩) (.stay r)), p', by omega, by omega⟩
  · exact ⟨2, (!a, !b), .hop (u := (a, !b)) on (.inr ⟨rfl, x b⟩)
      (.hop (u := (!a, !b)) p (.inl ⟨x a, rfl⟩) (.stay r)), p', by omega, by omega⟩

theorem hits_one {c : Rule I} {i : I} (h : Names c i) : hits c [i] = 1 := by
  simp [hits, h]

/-- **One rod and one move.** Before a move of piece `i` the rod of rule `c` is pushed at most
twice, and not at all when the rule does not name `i`. Four times the number of pushes is at most
three plus what the debt goes down. -/
theorem rod_step {c : Rule I} (small : c.length ≤ 3) {s t : I → Bool} {i : I}
    (change : t i ≠ s i) (rest : ∀ j, j ≠ i → t j = s j) (ht : Holds c t) {w : Bool × Bool}
    (ok : Allowed c s w) :
    ∃ k v, Hops (Allowed c s) w k v ∧ Allowed c t v ∧ k ≤ 2 ∧ (k ≠ 0 → Names c i) ∧
      4 * k + debt c t v ≤ 3 * hits c [i] + debt c s w := by
  have ne := ok.1
  have hm := fun k hk => met_move (c := c) ne change rest (k := k) hk
  by_cases sharp : Sharp c
  · have old : ∀ v, Allowed c s v ↔ at3 (met c s 0) (met c s 1) (met c s 2) v = true :=
      allowed_met sharp ne
    have new : ∀ v, Allowed c t v ↔ at3 (met c t 0) (met c t 1) (met c t 2) v = true :=
      allowed_met sharp ne
    by_cases named : Names c i
    · have f : (tag c i 0 || tag c i 1 || tag c i 2) = true := by
        obtain ⟨b, hb⟩ := named
        simp only [Bool.or_eq_true]
        rcases choice_all small hb with h | h | h
        · exact .inl (.inl (tag_iff.2 ⟨b, h⟩))
        · exact .inl (.inr (tag_iff.2 ⟨b, h⟩))
        · exact .inr (tag_iff.2 ⟨b, h⟩)
      have one : (met c t 0 || met c t 1 || met c t 2) = true := by
        obtain ⟨l, hl, e⟩ := ht
        simp only [Bool.or_eq_true]
        rcases choice_all small hl with h | h | h
        · exact .inl (.inl (met_iff.2 ⟨l, h, e⟩))
        · exact .inl (.inr (met_iff.2 ⟨l, h, e⟩))
        · exact .inr (met_iff.2 ⟨l, h, e⟩)
      obtain ⟨k, v, p, q, h, g⟩ := plan_use (a := w.1) (b := w.2) (ties_ok sharp i s)
        (hm 0 (by omega)) (hm 1 (by omega)) (hm 2 (by omega)) ((old w).1 ok) one f
      refine ⟨k, v, p.imp fun u => (old u).2, (new v).2 q, h, fun _ => named, ?_⟩
      rw [hits_one named]
      unfold debt
      rw [if_pos sharp, if_pos sharp]
      exact g
    · have same : ∀ k, k ≤ 2 → met c t k = met c s k := fun k hk => by
        rw [hm k hk, tag_none named, Bool.xor_false]
      refine ⟨0, w, .stay ok, ?_, by omega, fun h => absurd rfl h, ?_⟩
      · rw [new, same 0 (by omega), same 1 (by omega), same 2 (by omega)]
        exact (old w).1 ok
      · unfold debt
        rw [if_pos sharp, if_pos sharp, same 0 (by omega), same 1 (by omega), same 2 (by omega)]
        omega
  · refine ⟨0, w, .stay ok, ⟨ne, fun h => absurd h sharp⟩, by omega, fun h => absurd rfl h, ?_⟩
    unfold debt
    rw [if_neg sharp, if_neg sharp]
    omega

/-! ## All rods -/

/-- A sum over the rods. -/
def sum : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f 0 + sum m fun r => f r.succ

theorem sum_le : ∀ {m : Nat} {f g : Fin m → Nat}, (∀ r, f r ≤ g r) → sum m f ≤ sum m g
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, _, h => Nat.add_le_add (h 0) (sum_le fun r => h r.succ)

theorem sum_add : ∀ {m : Nat} (f g : Fin m → Nat),
    (sum m fun r => f r + g r) = sum m f + sum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    have := sum_add (fun r => f r.succ) fun r => g r.succ
    simp only [sum, this]
    omega

theorem sum_mul (a : Nat) : ∀ {m : Nat} (f : Fin m → Nat), (sum m fun r => a * f r) = a * sum m f
  | 0, _ => rfl
  | m + 1, f => by
    have := sum_mul a fun r => f r.succ
    simp only [sum, this, Nat.mul_add]

theorem sum_same (a : Nat) : ∀ {m : Nat}, (sum m fun _ => a) = m * a
  | 0 => by simp [sum]
  | m + 1 => by
    have := sum_same a (m := m)
    simp only [sum, this, Nat.succ_mul]
    omega

theorem sum_one : ∀ {m : Nat} (q : Fin m), (sum m fun r => if q = r then 1 else 0) = 1
  | m + 1, ⟨0, h⟩ => by
    have e : (fun r : Fin m => if (⟨0, h⟩ : Fin (m + 1)) = r.succ then 1 else 0) = fun _ => 0 := by
      funext r
      exact if_neg fun e => by have := congrArg Fin.val e; simp at this
    have f : (if (⟨0, h⟩ : Fin (m + 1)) = 0 then 1 else 0) = 1 := if_pos rfl
    simp only [sum, e, f, sum_same]
    omega
  | m + 1, ⟨k + 1, h⟩ => by
    have e : (fun r : Fin m => if (⟨k + 1, h⟩ : Fin (m + 1)) = r.succ then 1 else 0) =
        fun r => if (⟨k, Nat.lt_of_succ_lt_succ h⟩ : Fin m) = r then 1 else 0 := by
      funext r
      congr 1
      simp [Fin.ext_iff]
    have f : (if (⟨k + 1, h⟩ : Fin (m + 1)) = 0 then 1 else 0) = 0 :=
      if_neg fun e => by have := congrArg Fin.val e; simp at this
    simp only [sum, e, f, sum_one]

/-- The pushes of all rods together. -/
theorem rods_sum {m : Nat} (l : List (I ⊕ Fin m)) : rods l = sum m fun r => pushed r l := by
  induction l with
  | nil => simp [rods, pushed, sum_same]
  | cons p l ih =>
    cases p with
    | inl _ => exact ih
    | inr q =>
      show 1 + rods l = sum m fun r => (if q = r then 1 else 0) + pushed r l
      rw [sum_add, sum_one, ih]

open Classical in
/-- How many rules name a piece. -/
noncomputable def named (F : List (Rule I)) (i : I) : Nat :=
  sum F.length fun r => if Names (F.get r) i then 1 else 0

/-- The number of rules that name the moved piece, added up over the moves. -/
noncomputable def work (F : List (Rule I)) : List I → Nat
  | [] => 0
  | i :: l => named F i + work F l

open Classical in
theorem hits_sum (F : List (Rule I)) (l : List I) :
    (sum F.length fun r => hits (F.get r) l) = work F l := by
  induction l with
  | nil => exact sum_same 0
  | cons i l ih =>
    show (sum F.length fun r => (if Names (F.get r) i then 1 else 0) + hits (F.get r) l) = _
    rw [sum_add, ih]
    rfl

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- One rod goes to another place. -/
theorem one_rod (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s : V ⊕ H → Bool} (r : Fin F.length)
    {x y : Bool × Bool} {k : Nat} (p : Hops (Allowed (F.get r) s) x k y) :
    ∀ w, Seated F s w → w r = x →
      ∃ P, Run (build code N F) (place s w) P (place s (put w r y)) ∧ moves P = [] ∧
        pushed r P = k ∧ ∀ q, q ≠ r → pushed q P = 0 := by
  have fits : ∀ w, Seated F s w → (build code N F).Fits (place s w) := fun w ok =>
    (fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩
  induction p with
  | @stay x _ =>
    intro w ok e
    have same : put w r x = w := by
      funext q
      by_cases h : q = r
      · rw [h, put_same, e]
      · exact put_other w x h
    rw [same]
    exact ⟨[], .stay (fits w ok), rfl, rfl, fun _ _ => rfl⟩
  | @hop x u y k _ j p ih =>
    intro w ok e
    have ok' : Seated F s (put w r u) := by
      intro q
      by_cases h : q = r
      · rw [h, put_same]
        exact p.start
      · rw [put_other w u h]
        exact ok q
    obtain ⟨P, run, none, one, other⟩ := ih (put w r u) ok' (put_same w r u)
    have twice : put (put w r u) r y = put w r y := by
      funext q
      by_cases h : q = r
      · rw [h, put_same, put_same]
      · rw [put_other _ _ h, put_other _ _ h, put_other _ _ h]
    rw [twice] at run
    refine ⟨.inr r :: P, .push (fits w ok) ?_ run, none, ?_, fun q h => ?_⟩
    · constructor
      · show PlatesOnRods.Near (bit (w r).1, 0, bit (w r).2)
          (bit (put w r u r).1, 0, bit (put w r u r).2)
        rw [put_same, e]
        exact hop_near j
      · intro q hq
        cases q with
        | inl _ => rfl
        | inr t =>
          have ne : t ≠ r := fun e => hq (congrArg Sum.inr e)
          show (bit (put w r u t).1, (0 : Int), bit (put w r u t).2) = (bit (w t).1, 0, bit (w t).2)
          rw [put_other _ _ ne]
    · show (if r = r then 1 else 0) + pushed r P = k + 1
      rw [if_pos rfl, one]
      omega
    · show (if r = q then 1 else 0) + pushed q P = 0
      rw [if_neg fun e => h e.symm, other q h]

/-- All rods go to other places, one rod after the other. -/
theorem all_rods (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s : V ⊕ H → Bool} {w v : Fin F.length → Bool × Bool}
    {k : Fin F.length → Nat} (ok : Seated F s w)
    (p : ∀ r, Hops (Allowed (F.get r) s) (w r) (k r) (v r)) :
    ∃ P, Run (build code N F) (place s w) P (place s v) ∧ moves P = [] ∧ ∀ r, pushed r P = k r := by
  have go : ∀ m, m ≤ F.length → ∃ P, Run (build code N F) (place s w) P
      (place s fun r => if r.val < m then v r else w r) ∧ moves P = [] ∧
      ∀ r, pushed r P = if r.val < m then k r else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : (fun r : Fin F.length => if r.val < 0 then v r else w r) = w := by
        funext r
        exact if_neg (Nat.not_lt_zero _)
      rw [e]
      exact ⟨[], .stay ((fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩), rfl, fun r =>
        (if_neg (Nat.not_lt_zero _)).symm⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, run, none, count⟩ := ih (by omega)
      let r : Fin F.length := ⟨m, hm⟩
      have seat : Seated F s fun r => if r.val < m then v r else w r := by
        intro q
        show Allowed _ _ (if q.val < m then v q else w q)
        split
        · exact (p q).stop
        · exact ok q
      obtain ⟨Q, run', none', one, other⟩ := one_rod inj lt small r (p r) _ seat
        (if_neg (Nat.lt_irrefl m))
      have e : put (fun r => if r.val < m then v r else w r) r (v r) =
          fun r => if r.val < m + 1 then v r else w r := by
        funext q
        by_cases h : q = r
        · rw [h, put_same]
          exact (if_pos (Nat.lt_succ_self m)).symm
        · rw [put_other _ _ h]
          have : q.val ≠ m := fun e => h (Fin.ext e)
          by_cases g : q.val < m
          · rw [if_pos g, if_pos (by omega)]
          · rw [if_neg g, if_neg (by omega)]
      rw [e] at run'
      refine ⟨P ++ Q, run.trans run', by rw [moves_append, none, none']; rfl, fun q => ?_⟩
      rw [pushed_append, count]
      by_cases h : q = r
      · rw [h, one, if_neg (Nat.lt_irrefl m), if_pos (Nat.lt_succ_self m), Nat.zero_add]
      · rw [other q h, Nat.add_zero]
        have : q.val ≠ m := fun e => h (Fin.ext e)
        by_cases g : q.val < m
        · rw [if_pos g, if_pos (by omega)]
        · rw [if_neg g, if_neg (by omega)]
  obtain ⟨P, run, none, count⟩ := go F.length (Nat.le_refl _)
  have e : (fun r : Fin F.length => if r.val < F.length then v r else w r) = v := by
    funext r
    exact if_pos r.isLt
  rw [e] at run
  exact ⟨P, run, none, fun r => by rw [count, if_pos r.isLt]⟩

/-- The run that a tour gives, with one count for every rod. -/
theorem tour_run (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : V ⊕ H → Bool} {l : List (V ⊕ H)}
    (tour : Tour F s l t) :
    ∀ w, Seated F s w → ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ Seated F t v ∧
      Blocks F L l ∧ ∀ r, pushed r L ≤ 2 * hits (F.get r) l ∧
        4 * pushed r L + debt (F.get r) t (v r) ≤ 3 * hits (F.get r) l + debt (F.get r) s (w r) := by
  induction tour with
  | @stay s _ =>
    intro w ok
    exact ⟨[], w, .stay ((fits_iff inj lt small _).2 ⟨s, w, rfl, ok⟩), ok, .none, fun r =>
      ⟨Nat.zero_le _, by show 4 * 0 + _ ≤ 3 * 0 + _; omega⟩⟩
  | @move s t u i l _ change rest tour ih =>
    intro w ok
    have step : ∀ r, ∃ k v, Hops (Allowed (F.get r) s) (w r) k v ∧ Allowed (F.get r) t v ∧ k ≤ 2 ∧
        (k ≠ 0 → Names (F.get r) i) ∧
        4 * k + debt (F.get r) t v ≤ 3 * hits (F.get r) [i] + debt (F.get r) s (w r) := fun r =>
      rod_step (small _ (List.get_mem F r.val r.isLt)) change rest
        (tour.start _ (List.get_mem F r.val r.isLt)) (ok r)
    obtain ⟨k, step⟩ := Classical.skolem.1 step
    obtain ⟨v, step⟩ := Classical.skolem.1 step
    obtain ⟨P, run, none, count⟩ := all_rods inj lt small ok fun r => (step r).1
    obtain ⟨L, x, run', seat, blocks, bound⟩ := ih v fun r => (step r).2.1
    have mid : (build code N F).Fits (place s v) :=
      (fits_iff inj lt small _).2 ⟨s, v, rfl, fun r => (step r).1.stop⟩
    refine ⟨P ++ .inl i :: L, x, run.trans (.push mid (plate_slides v change rest) run'), seat,
      .block none (fun r h => (step r).2.2.2.1 (by rw [← count]; exact h))
        (fun r => by rw [count]; exact (step r).2.2.1) blocks, fun r => ?_⟩
    have e : pushed r (P ++ .inl i :: L) = k r + pushed r L := by
      rw [pushed_append, count]
      rfl
    have f : hits (F.get r) (i :: l) = hits (F.get r) [i] + hits (F.get r) l := by
      simp only [hits, Nat.add_zero]
    have g : k r ≤ 2 * hits (F.get r) [i] := by
      by_cases h : k r = 0
      · omega
      · rw [hits_one ((step r).2.2.2.1 h)]
        exact (step r).2.2.1
    have b := bound r
    have d := (step r).2.2.2.2
    rw [e, f]
    omega

end Box

/-! ## What a person pays -/

theorem Tour.snoc {F : List (Rule I)} {s t u : I → Bool} {l : List I} {i : I} (h : Tour F s l t)
    (change : u i ≠ t i) (rest : ∀ j, j ≠ i → u j = t j) (ok : Meets F u) :
    Tour F s (l ++ [i]) u := by
  induction h with
  | stay m => exact .move m change rest (.stay ok)
  | move m c r _ ih => exact .move m c r (ih change rest)

/-- A solution of the written puzzle is a tour with the same number of moves. -/
theorem route_tour {F : List (Rule I)} {s t : I → Bool} {k : Nat} (h : Route (Meets F) s k t) :
    ∃ l, l.length = k ∧ Tour F s l t := by
  induction h with
  | stay m => exact ⟨[], rfl, .stay m⟩
  | move _ one m ih =>
    obtain ⟨l, e, tour⟩ := ih
    obtain ⟨i, change, rest⟩ := one
    exact ⟨l ++ [i], by simp [e], tour.snoc change rest m⟩

theorem work_le {F : List (Rule I)} {d : Nat} (each : ∀ i, named F i ≤ d) (l : List I) :
    work F l ≤ d * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have := each i
    simp only [work, List.length_cons, Nat.mul_succ]
    omega

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- **Two hidden pushes for every rule that names the moved piece.** Take any tour of the pieces
and any places of the rods at its start. The box has a run with the same moves of the pieces. Before
each move it pushes only rods whose rules name the moved piece, and each of them at most twice. So
the pushes of the rods are at most twice the number `work`, which adds up over the moves how many
rules name the moved piece. Over a long tour three quarters are enough instead of two, apart from
five quarters for every rule. -/
theorem few_pushes (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : V ⊕ H → Bool} {l : List (V ⊕ H)}
    (tour : Tour F s l t) {w : Fin F.length → Bool × Bool} (ok : Seated F s w) :
    ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ Blocks F L l ∧
      rods L ≤ 2 * work F l ∧ 4 * rods L ≤ 3 * work F l + 5 * F.length := by
  obtain ⟨L, v, run, _, blocks, bound⟩ := tour_run inj lt small tour w ok
  refine ⟨L, v, run, blocks, ?_, ?_⟩
  · rw [rods_sum, ← hits_sum, ← sum_mul]
    exact sum_le fun r => (bound r).1
  · have five : 5 * F.length = sum F.length fun _ => 5 := by rw [sum_same, Nat.mul_comm]
    rw [rods_sum, ← hits_sum, ← sum_mul, ← sum_mul, five, ← sum_add]
    refine sum_le fun r => ?_
    have h := (bound r).2
    have g := debt_le (F.get r) s (w r)
    omega

/-- **All pushes of a solution.** Every piece is in at most `d` rules, and the written puzzle has a
solution with `k` moves. Then the box has a solution with the same `k` moves and at most
`(2 * d + 1) * k` pushes in all. Four times the number of pushes is also at most
`(3 * d + 4) * k` plus five for every rule. -/
theorem few_pushes_each (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {d : Nat} (each : ∀ i, named F i ≤ d)
    {s t : V ⊕ H → Bool} {k : Nat} (route : Route (Meets F) s k t)
    {w : Fin F.length → Bool × Bool} (ok : Seated F s w) :
    ∃ L v, Run (build code N F) (place s w) L (place t v) ∧ (moves L).length = k ∧
      L.length ≤ (2 * d + 1) * k ∧ 4 * L.length ≤ (3 * d + 4) * k + 5 * F.length := by
  obtain ⟨l, e, tour⟩ := route_tour route
  obtain ⟨L, v, run, blocks, two, most⟩ := few_pushes inj lt small tour ok
  have h := work_le each l
  have g := length_moves L
  rw [blocks.moves_eq] at g
  rw [e] at h g
  have a : (2 * d + 1) * k = 2 * (d * k) + k := by rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  have b : (3 * d + 4) * k = 3 * (d * k) + 4 * k := by rw [Nat.add_mul, Nat.mul_assoc]
  refine ⟨L, v, run, by rw [blocks.moves_eq, e], ?_, ?_⟩
  · rw [a]
    omega
  · rw [b]
    omega

end Box

end Rods

end HiddenWork

#print axioms HiddenWork.few_pushes
#print axioms HiddenWork.few_pushes_each
