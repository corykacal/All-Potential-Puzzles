-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Kinds of rules for two-position switches.

A rule is a relation: a set of legal settings of a few switches. A list of rules builds a
relation when some machine made of copies of the listed rules has it as the visible part.
Every copy sits on switches that are all different, and some of its places may be glued at
a fixed position. The machine may have hidden switches. The player moves one switch at a time
and every setting must be legal.

Building is faithful, in the sense of Gopalan, Kolaitis, Maneva and Papadimitriou
(arXiv cs/0609072, Definition 3.1, there called faithful or structural expressibility):

1. a visible setting is legal for the relation exactly when some hidden setting completes it,
2. the hidden completions of one visible setting are linked by moves of hidden switches,
3. two legal visible settings that differ in one switch have a common hidden completion.

So every play of the relation lifts to a play of the machine, and every play of the machine
shows a play of the relation.

What is proved:

* `preserved`. If an operation keeps every listed rule and keeps each fixed position, it keeps
  every relation the list builds. This is the standard test, here checked for faithful building.
* `ladder_up` and `ladder_strict`. "Not all k switches are on" is built from "not all k + 1
  switches are on", and never the other way. `ladder` puts them together: the kinds of the
  lists [not all k] form an infinite chain, each strictly stronger than the one before.
* `ladder_not_top`. None of them builds "x or y". So the chain stays below the kind that builds
  every relation.
* `twin_up`, `twin_strict` and `twin_not_top`. The same ladder for the doubled relations, in which
  every switch has a twin that must agree with it. No two legal settings of a doubled relation
  differ in one switch (`twin_apart`), so each doubled relation is at once componentwise
  bijunctive, OR-free and NAND-free (`apart_kinds`). So a second infinite chain lies inside
  all three largest kinds at once.

This file covers the logic of building only. It does not prove that the three kinds are closed
under building; that is a written proof in research/universal/kinds_of_rules.md. It does not
prove that a list outside all three kinds builds everything. That is a published claim of
Gopalan, Kolaitis, Maneva and Papadimitriou, and the same note records computed evidence that
it may fail when every copy must sit on different switches.
-/

namespace RuleKinds

/-! ### Relations, copies and machines -/

/-- A setting of the switches indexed by `I`. -/
abbrev Setting (I : Type) := I → Bool

/-- A relation: a set of legal settings. -/
abbrev Relation (I : Type) := Setting I → Prop

/-- A list of rules, given as a property of relations on any finite index type. -/
def Lang := ∀ (I : Type), Relation I → Prop

/-- A place of a copy: a switch of the machine or a place glued at a fixed position. -/
inductive Place (W : Type) where
  | switch : W → Place W
  | glued : Bool → Place W

/-- The position shown at a place. -/
def Place.val {W : Type} (s : Setting W) : Place W → Bool
  | .switch w => s w
  | .glued b => b

/-- A copy of a listed rule, placed on pairwise different switches of the machine. -/
structure Copy (L : Lang) (W : Type) where
  I : Type
  R : Relation I
  listed : L I R
  at_ : I → Place W
  distinct : ∀ i j w, at_ i = .switch w → at_ j = .switch w → i = j

/-- The copy is satisfied by the setting `s`. -/
def Copy.Holds {L : Lang} {W : Type} (c : Copy L W) (s : Setting W) : Prop :=
  c.R (fun i => (c.at_ i).val s)

/-- A machine is a list of copies. A setting is legal when every copy is satisfied. -/
def Legal {L : Lang} {W : Type} (φ : List (Copy L W)) (s : Setting W) : Prop :=
  ∀ c, c ∈ φ → c.Holds s

/-- Exactly one switch changes. -/
def OneMove {I : Type} (s t : Setting I) : Prop := ∃ i, t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j

/-- Two settings in a set `P` are linked when moves of one switch inside `P` lead from one to
the other. -/
inductive Linked {H : Type} (P : Setting H → Prop) : Setting H → Setting H → Prop
  | refl {y} : P y → Linked P y y
  | step {y z w} : Linked P y z → OneMove z w → P w → Linked P y w

/-- The visible switches `X` and the hidden switches `H` together. -/
def join {X H : Type} (a : Setting X) (y : Setting H) : Setting (X ⊕ H)
  | .inl x => a x
  | .inr h => y h

/-- The list `L` builds the relation `R` faithfully. -/
def Builds (L : Lang) {X : Type} (R : Relation X) : Prop :=
  ∃ (H : Type) (φ : List (Copy L (X ⊕ H))),
    (∀ a, R a ↔ ∃ y, Legal φ (join a y)) ∧
    (∀ a y y', Legal φ (join a y) → Legal φ (join a y') →
      Linked (fun z => Legal φ (join a z)) y y') ∧
    (∀ a b, R a → R b → OneMove a b → ∃ y, Legal φ (join a y) ∧ Legal φ (join b y))

/-! ### Operations that are kept -/

/-- An operation with `m` arguments keeps `R` when applied to any `m` legal settings, one
switch at a time, it gives a legal setting. -/
def Keeps {m : Nat} (f : Setting (Fin m) → Bool) {I : Type} (R : Relation I) : Prop :=
  ∀ rows : Fin m → Setting I, (∀ j, R (rows j)) → R (fun i => f (fun j => rows j i))

/-- The operation keeps each fixed position. -/
def Steady {m : Nat} (f : Setting (Fin m) → Bool) : Prop := ∀ b, f (fun _ => b) = b

/-- The operation keeps every listed rule. -/
def KeepsAll {m : Nat} (f : Setting (Fin m) → Bool) (L : Lang) : Prop :=
  ∀ I R, L I R → Keeps f R

theorem val_combine {m : Nat} {f : Setting (Fin m) → Bool} (st : Steady f) {X H : Type}
    (a : Fin m → Setting X) (y : Fin m → Setting H) (p : Place (X ⊕ H)) :
    p.val (join (fun x => f (fun j => a j x)) (fun h => f (fun j => y j h))) =
      f (fun j => p.val (join (a j) (y j))) := by
  cases p with
  | switch w =>
    cases w with
    | inl x => rfl
    | inr h => rfl
  | glued b => exact (st b).symm

/-- **Kept operations survive building.** If an operation keeps every listed rule and each
fixed position, it keeps every relation that the list builds. Only the first condition of
faithful building is used. -/
theorem preserved {m : Nat} {f : Setting (Fin m) → Bool} {L : Lang} (keeps : KeepsAll f L)
    (st : Steady f) {X : Type} {R : Relation X} (b : Builds L R) : Keeps f R := by
  obtain ⟨H, φ, proj, _, _⟩ := b
  intro rows legal
  have wit : ∀ j, ∃ y, Legal φ (join (rows j) y) := fun j => (proj (rows j)).1 (legal j)
  let y : Fin m → Setting H := fun j => Classical.choose (wit j)
  have hy : ∀ j, Legal φ (join (rows j) (y j)) := fun j => Classical.choose_spec (wit j)
  apply (proj _).2
  refine ⟨fun h => f (fun j => y j h), ?_⟩
  intro c hc
  have each := keeps c.I c.R c.listed (fun j i => (c.at_ i).val (join (rows j) (y j)))
    (fun j => hy j c hc)
  unfold Copy.Holds
  have e : (fun i => (c.at_ i).val (join (fun x => f (fun j => rows j x))
      (fun h => f (fun j => y j h)))) =
      (fun i => f (fun j => (c.at_ i).val (join (rows j) (y j)))) := by
    funext i
    exact val_combine st rows y (c.at_ i)
  rw [e]
  exact each

/-! ### The ladder "not all k switches are on" -/

/-- Not all `k` switches are on. -/
def notAll (k : Nat) : Relation (Fin k) := fun s => ∃ i, s i = false

/-- The list whose only rule is `R`. -/
def only {J : Type} (R : Relation J) : Lang := fun I S => (⟨I, S⟩ : Σ I : Type, Relation I) = ⟨J, R⟩

/-- A machine with no hidden switches gives faithful building when its legal settings are the
relation. -/
theorem builds_plain {L : Lang} {X : Type} {R : Relation X} (φ : List (Copy L (X ⊕ Empty)))
    (same : ∀ a, R a ↔ Legal φ (join a (fun e => nomatch e))) : Builds L R := by
  have one : ∀ y : Setting Empty, y = (fun e => nomatch e) := fun y => funext (fun e => nomatch e)
  refine ⟨Empty, φ, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro h; exact ⟨_, (same a).1 h⟩
    · rintro ⟨y, h⟩; rw [one y] at h; exact (same a).2 h
  · intro a y y' h _
    rw [one y', ← one y]
    exact .refl h
  · intro a b ha hb _
    exact ⟨_, (same a).1 ha, (same b).1 hb⟩

/-- The copy of `notAll (k + 1)` whose last place is glued on. -/
def topCopy (k : Nat) : Copy (only (notAll (k + 1))) (Fin k ⊕ Empty) where
  I := Fin (k + 1)
  R := notAll (k + 1)
  listed := rfl
  at_ := fun i => if h : i.val < k then .switch (.inl ⟨i.val, h⟩) else .glued true
  distinct := by
    intro i j w hi hj
    dsimp only at hi hj
    by_cases a : i.val < k
    · by_cases b : j.val < k
      · rw [dif_pos a] at hi
        rw [dif_pos b] at hj
        rw [← hj] at hi
        injection hi with hi
        injection hi with hi
        injection hi with hi
        exact Fin.ext hi
      · rw [dif_neg b] at hj; cases hj
    · rw [dif_neg a] at hi; cases hi

/-- **One step down the ladder.** Gluing one place on gives "not all k" from "not all k + 1". -/
theorem ladder_up (k : Nat) : Builds (only (notAll (k + 1))) (notAll k) := by
  apply builds_plain [topCopy k]
  intro a
  constructor
  · rintro ⟨i, hi⟩ c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
    show Place.val _ (if h : i.val < k then _ else _) = false
    rw [dif_pos i.isLt]
    exact hi
  · intro h
    obtain ⟨i, hi⟩ := h (topCopy k) (List.mem_singleton.2 rfl)
    change Place.val _ (if h : i.val < k then _ else _) = false at hi
    by_cases lt : i.val < k
    · rw [dif_pos lt] at hi
      exact ⟨⟨i.val, lt⟩, hi⟩
    · rw [dif_neg lt] at hi
      cases hi

/-! ### The threshold operation -/

/-- No two different positions are both off. -/
def AtMostOneOff {m : Nat} (v : Setting (Fin m)) : Prop := ∀ j j', v j = false → v j' = false → j = j'

open Classical in
/-- The threshold operation on `m` arguments: on when at most one argument is off. -/
noncomputable def thr (m : Nat) (v : Setting (Fin m)) : Bool := decide (AtMostOneOff v)

open Classical in
theorem thr_true {m : Nat} {v : Setting (Fin m)} : thr m v = true ↔ AtMostOneOff v := by
  unfold thr; exact decide_eq_true_iff _

theorem thr_steady (k : Nat) : Steady (thr (k + 2)) := by
  intro b
  cases b with
  | true =>
    apply thr_true.2
    intro j j' h
    cases h
  | false =>
    apply Bool.eq_false_iff.2
    intro h
    have := thr_true.1 h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    have := congrArg Fin.val this
    simp at this

/-- Pigeonhole: `n + 1` pigeons in `n` holes share a hole. -/
theorem pigeon : ∀ (n : Nat) (c : Fin (n + 1) → Fin n), ∃ j j', j ≠ j' ∧ c j = c j'
  | 0, c => (c 0).elim0
  | n + 1, c => by
    let t := c (Fin.last (n + 1))
    by_cases hit : ∃ j : Fin (n + 1), c j.castSucc = t
    · obtain ⟨j, hj⟩ := hit
      refine ⟨j.castSucc, Fin.last (n + 1), ?_, hj⟩
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    · have miss : ∀ j : Fin (n + 1), (c j.castSucc).val ≠ t.val := by
        intro j e
        exact hit ⟨j, Fin.ext e⟩
      let c' : Fin (n + 1) → Fin n := fun j =>
        if h : (c j.castSucc).val < t.val then ⟨(c j.castSucc).val, by have := t.isLt; omega⟩
        else ⟨(c j.castSucc).val - 1, by
          have := (c j.castSucc).isLt; have := miss j; omega⟩
      obtain ⟨j, j', ne, e⟩ := pigeon n c'
      refine ⟨j.castSucc, j'.castSucc, ?_, ?_⟩
      · intro h; apply ne; apply Fin.ext; have := congrArg Fin.val h; simpa using this
      · have m1 := miss j
        have m2 := miss j'
        have ev := congrArg Fin.val e
        apply Fin.ext
        simp only [c'] at ev
        split at ev <;> split at ev <;> simp at ev <;> omega

/-- The threshold operation on `k + 1` arguments keeps "not all k". -/
theorem thr_keeps (k : Nat) : Keeps (thr (k + 1)) (notAll k) := by
  intro rows legal
  apply Classical.byContradiction
  intro none
  have allOn : ∀ i, thr (k + 1) (fun j => rows j i) = true := by
    intro i
    apply Classical.byContradiction
    intro h
    exact none ⟨i, Bool.eq_false_iff.2 h⟩
  let c : Fin (k + 1) → Fin k := fun j => Classical.choose (legal j)
  have hc : ∀ j, rows j (c j) = false := fun j => Classical.choose_spec (legal j)
  obtain ⟨j, j', ne, e⟩ := pigeon k c
  apply ne
  apply thr_true.1 (allOn (c j)) j j' (hc j)
  rw [e]
  exact hc j'

/-- The threshold operation on `k + 1` arguments does not keep "not all k + 1". -/
theorem thr_breaks (k : Nat) : ¬ Keeps (thr (k + 1)) (notAll (k + 1)) := by
  intro keeps
  let rows : Fin (k + 1) → Setting (Fin (k + 1)) := fun j i => decide (i ≠ j)
  have legal : ∀ j, notAll (k + 1) (rows j) := fun j => ⟨j, by simp [rows]⟩
  obtain ⟨i, hi⟩ := keeps rows legal
  change thr (k + 1) (fun j => rows j i) = false at hi
  have : thr (k + 1) (fun j => rows j i) = true := by
    apply thr_true.2
    intro j j' h h'
    simp [rows] at h h'
    rw [← h, ← h']
  rw [this] at hi
  cases hi

/-- The only rule of `only R` is `R`. -/
theorem only_keeps {m : Nat} {f : Setting (Fin m) → Bool} {J : Type} {R : Relation J}
    (h : Keeps f R) : KeepsAll f (only R) := by
  intro I S e
  cases e
  exact h

/-- **The ladder never goes up.** "Not all k switches are on" never builds "not all k + 1". -/
theorem ladder_strict (k : Nat) (one : 1 ≤ k) : ¬ Builds (only (notAll k)) (notAll (k + 1)) := by
  intro b
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact thr_breaks (n + 1) (preserved (only_keeps (thr_keeps (n + 1))) (thr_steady n) b)

/-- "x or y": at least one of two switches is on. -/
def orTwo : Relation (Fin 2) := fun s => s 0 = true ∨ s 1 = true

/-- Both arguments on. -/
def both (v : Setting (Fin 2)) : Bool := v 0 && v 1

theorem both_steady : Steady both := by intro b; cases b <;> rfl

theorem both_breaks_or : ¬ Keeps both orTwo := by
  intro keeps
  let rows : Fin 2 → Setting (Fin 2) := fun j i => decide (i = j)
  have legal : ∀ j, orTwo (rows j) := by
    intro j
    rcases j with ⟨_ | _ | n, h⟩
    · left; simp [rows]
    · right; simp [rows]
    · omega
  rcases keeps rows legal with h | h <;> simp [both, rows] at h

theorem both_keeps_notAll (k : Nat) : Keeps both (notAll k) := by
  intro rows legal
  obtain ⟨i, hi⟩ := legal 0
  exact ⟨i, by simp [both, hi]⟩

/-- **The ladder stays below the top.** No rung builds "x or y". -/
theorem ladder_not_top (k : Nat) : ¬ Builds (only (notAll k)) orTwo := fun b =>
  both_breaks_or (preserved (only_keeps (both_keeps_notAll k)) both_steady b)

/-- **An infinite chain of kinds.** Each rung builds the one below it and never the one above,
and no rung builds everything. -/
theorem ladder (k : Nat) (one : 1 ≤ k) :
    Builds (only (notAll (k + 1))) (notAll k) ∧ ¬ Builds (only (notAll k)) (notAll (k + 1)) ∧
      ¬ Builds (only (notAll k)) orTwo :=
  ⟨ladder_up k, ladder_strict k one, ladder_not_top k⟩

/-! ### The doubled ladder: apart settings -/

/-- Every switch of `R` gets a twin, and the twin must agree with it. -/
def twin {I : Type} (R : Relation I) : Relation (I × Bool) :=
  fun s => (∀ i, s (i, false) = s (i, true)) ∧ R (fun i => s (i, false))

/-- No two legal settings differ in exactly one switch. -/
def Apart {I : Type} (R : Relation I) : Prop := ∀ s t, R s → R t → ¬ OneMove s t

theorem twin_apart {I : Type} (R : Relation I) : Apart (twin R) := by
  rintro s t ⟨hs, _⟩ ⟨ht, _⟩ ⟨⟨i, b⟩, ne, same⟩
  apply ne
  have other := same (i, !b) (by intro e; injection e with _ e; cases b <;> cases e)
  cases b with
  | false => rw [ht i, hs i]; exact other
  | true => rw [← ht i, ← hs i]; exact other

open Classical

/-- The three largest kinds below the top, as properties of one relation. -/
def OrFree {I : Type} (R : Relation I) : Prop :=
  ∀ s i j, i ≠ j → s i = true → s j = true →
    R s → R (fun x => if x = i then false else s x) → R (fun x => if x = j then false else s x) →
    R (fun x => if x = i ∨ x = j then false else s x)

def NandFree {I : Type} (R : Relation I) : Prop :=
  ∀ s i j, i ≠ j → s i = false → s j = false →
    R s → R (fun x => if x = i then true else s x) → R (fun x => if x = j then true else s x) →
    R (fun x => if x = i ∨ x = j then true else s x)

/-- `s` and `t` are joined by moves of one switch inside `R`. -/
def Together {I : Type} (R : Relation I) (s t : Setting I) : Prop := Linked R s t

def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def ComponentwiseBijunctive {I : Type} (R : Relation I) : Prop :=
  ∀ s t u, Together R s t → Together R s u → R (fun i => maj3 (s i) (t i) (u i))

theorem Linked.start {H : Type} {P : Setting H → Prop} {y z : Setting H} (h : Linked P y z) :
    P y := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem move_at {I : Type} {s : Setting I} {i : I} (b : Bool) (ne : b ≠ s i) :
    OneMove s (fun x => if x = i then b else s x) :=
  ⟨i, by simp; exact ne, fun j hj => by simp [hj]⟩

theorem linked_apart {I : Type} {R : Relation I} (ap : Apart R) {s t : Setting I}
    (h : Linked R s t) : t = s := by
  induction h with
  | refl _ => rfl
  | @step z w l m hw ih =>
    subst ih
    exact absurd m (ap _ _ l.start hw)

/-- **Apart relations lie in all three kinds.** -/
theorem apart_kinds {I : Type} {R : Relation I} (ap : Apart R) :
    OrFree R ∧ NandFree R ∧ ComponentwiseBijunctive R := by
  refine ⟨?_, ?_, ?_⟩
  · intro s i j _ si _ hs hi _
    exact absurd (move_at false (by rw [si]; decide)) (ap _ _ hs hi)
  · intro s i j _ si _ hs hi _
    exact absurd (move_at true (by rw [si]; decide)) (ap _ _ hs hi)
  · intro s t u ht hu
    rw [linked_apart ap ht, linked_apart ap hu]
    have : (fun i => maj3 (s i) (s i) (s i)) = s := by
      funext i; cases s i <;> rfl
    rw [this]
    exact ht.start

/-- A kept operation keeps the doubled relation. -/
theorem twin_keeps {m : Nat} {f : Setting (Fin m) → Bool} {I : Type} {R : Relation I}
    (h : Keeps f R) : Keeps f (twin R) := by
  intro rows legal
  refine ⟨fun i => by simp [(legal _).1 i], ?_⟩
  exact h (fun j i => rows j (i, false)) (fun j => (legal j).2)

theorem twin_breaks {m : Nat} {f : Setting (Fin m) → Bool} {I : Type} {R : Relation I}
    (h : ¬ Keeps f R) : ¬ Keeps f (twin R) := by
  intro keeps
  apply h
  intro rows legal
  have := keeps (fun j x => rows j x.1) (fun j => ⟨fun _ => rfl, legal j⟩)
  exact this.2

/-- The copy of `twin (notAll (k + 1))` whose last pair is glued on. -/
def twinTopCopy (k : Nat) : Copy (only (twin (notAll (k + 1)))) ((Fin k × Bool) ⊕ Empty) where
  I := Fin (k + 1) × Bool
  R := twin (notAll (k + 1))
  listed := rfl
  at_ := fun p => if h : p.1.val < k then .switch (.inl (⟨p.1.val, h⟩, p.2)) else .glued true
  distinct := by
    rintro ⟨i, b⟩ ⟨j, c⟩ w hi hj
    by_cases a : i.val < k
    · by_cases a' : j.val < k
      · simp only [dif_pos a, dif_pos a'] at hi hj
        rw [← hj] at hi
        injection hi with hi
        injection hi with hi
        injection hi with h1 h2
        have := congrArg Fin.val h1
        simp at this
        subst h2
        rw [Fin.ext this]
      · simp only [dif_neg a'] at hj; cases hj
    · simp only [dif_neg a] at hi; cases hi

theorem twin_up (k : Nat) : Builds (only (twin (notAll (k + 1)))) (twin (notAll k)) := by
  apply builds_plain [twinTopCopy k]
  intro a
  constructor
  · rintro ⟨pairs, i, hi⟩ c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨?_, ⟨i.val, by have := i.isLt; omega⟩, ?_⟩
    · intro j
      show Place.val _ (if h : j.val < k then _ else _) = Place.val _ (if h : j.val < k then _ else _)
      by_cases lt : j.val < k
      · rw [dif_pos lt, dif_pos lt]; exact pairs ⟨j.val, lt⟩
      · rw [dif_neg lt, dif_neg lt]
    · show Place.val _ (if h : i.val < k then _ else _) = false
      rw [dif_pos i.isLt]
      exact hi
  · intro h
    obtain ⟨pairs, i, hi⟩ := h (twinTopCopy k) (List.mem_singleton.2 rfl)
    change Place.val _ (if h : i.val < k then _ else _) = false at hi
    refine ⟨?_, ?_⟩
    · intro j
      have := pairs ⟨j.val, by have := j.isLt; omega⟩
      change Place.val _ (if h : j.val < k then _ else _) =
        Place.val _ (if h : j.val < k then _ else _) at this
      rw [dif_pos j.isLt, dif_pos j.isLt] at this
      exact this
    · by_cases lt : i.val < k
      · rw [dif_pos lt] at hi
        exact ⟨⟨i.val, lt⟩, hi⟩
      · rw [dif_neg lt] at hi
        cases hi

theorem twin_strict (k : Nat) (one : 1 ≤ k) :
    ¬ Builds (only (twin (notAll k))) (twin (notAll (k + 1))) := by
  intro b
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact twin_breaks (thr_breaks (n + 1))
    (preserved (only_keeps (twin_keeps (thr_keeps (n + 1)))) (thr_steady n) b)

theorem twin_not_top (k : Nat) : ¬ Builds (only (twin (notAll k))) orTwo := fun b =>
  both_breaks_or (preserved (only_keeps (twin_keeps (both_keeps_notAll k))) both_steady b)

/-- **A second infinite chain, inside all three largest kinds.** -/
theorem twin_ladder (k : Nat) (one : 1 ≤ k) :
    Builds (only (twin (notAll (k + 1)))) (twin (notAll k)) ∧
      ¬ Builds (only (twin (notAll k))) (twin (notAll (k + 1))) ∧
      ¬ Builds (only (twin (notAll k))) orTwo ∧
      (OrFree (twin (notAll k)) ∧ NandFree (twin (notAll k)) ∧
        ComponentwiseBijunctive (twin (notAll k))) :=
  ⟨twin_up k, twin_strict k one, twin_not_top k, apart_kinds (twin_apart _)⟩

theorem main_theorem :
    (∀ k, 1 ≤ k → Builds (only (notAll (k + 1))) (notAll k) ∧
      ¬ Builds (only (notAll k)) (notAll (k + 1)) ∧ ¬ Builds (only (notAll k)) orTwo) ∧
    (∀ k, 1 ≤ k → Builds (only (twin (notAll (k + 1)))) (twin (notAll k)) ∧
      ¬ Builds (only (twin (notAll k))) (twin (notAll (k + 1))) ∧
      ¬ Builds (only (twin (notAll k))) orTwo) :=
  ⟨ladder, fun k one => ⟨twin_up k, twin_strict k one, twin_not_top k⟩⟩

end RuleKinds

#print axioms RuleKinds.main_theorem
#print axioms RuleKinds.twin_ladder
