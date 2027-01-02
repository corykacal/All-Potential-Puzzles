-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Bars on straight tracks that collide only in pairs.

A machine is a family of bars. Each stands at a position 0, 1, ..., top, and a rule for each pair
of bars says which two positions may occur together. `Realizes M d A` says that the machine is
exactly the rule `A` on the readings of its visible bars. Every legal pose shows an allowed
setting. The poses of each allowed setting exist and are connected by silent steps. Every single
change between allowed settings is possible.

* `Exact.lift`, `Exact.project`, `Exact.cheapest`: an exact machine has the plays and the least
  prices of its rule.
* `relay_exact`: "at least one of m+3 is on" with 2m+3 bars of three positions, m of them hidden.
* `orThree_exact`, `two_short_bars`: three bars with 2, 3 and 3 positions do it for three, and two
  bars with at most two positions are too many.
* `one_hidden_bar`: three or more switches with two positions need more than one hidden bar.

A step moves one bar by one position. Simultaneous or continuous motion, real shapes and loops of
plays are not treated. See research/bars/pair_gates_lean.md.
-/

namespace PairGates

universe u v w

section

variable {P : Type u} {L : Type v} {S : Type w}

/-! ## Any machine with a reading -/

/-- The legal poses of a machine, its silent steps and its labelled steps.
A silent step keeps the reading. A labelled step changes it. -/
structure System (P : Type u) (L : Type v) where
  legal : P → Prop
  quiet : P → P → Prop
  event : P → L → P → Prop

/-- Silent steps in a row. -/
inductive Drift (A : System P L) : P → P → Prop where
  | stop (p) : Drift A p p
  | step {p q r} : A.quiet p q → Drift A q r → Drift A p r

/-- A play together with the list of its reading changes, in order. -/
inductive Play (A : System P L) : P → List L → P → Prop where
  | stop (p) : Play A p [] p
  | silent {p q r w} : A.quiet p q → Play A q w r → Play A p w r
  | change {p q r l w} : A.event p l q → Play A q w r → Play A p (l :: w) r

/-- The puzzle on paper. Allowed settings and labelled single changes. -/
structure Rule (S : Type w) (L : Type v) where
  allowed : S → Prop
  change : S → L → S → Prop

/-- A walk on paper with the list of its changes. -/
inductive Walk (B : Rule S L) : S → List L → S → Prop where
  | stay (s) : Walk B s [] s
  | move {s t r l w} : B.change s l t → Walk B t w r → Walk B s (l :: w) r

variable {A : System P L} {B : Rule S L} {read : P → S}
variable {p q r : P} {s t : S} {l : L} {x y : List L}

theorem Drift.join (a : Drift A p q) (b : Drift A q r) : Drift A p r := by
  induction a with
  | stop => exact b
  | step h _ ih => exact .step h (ih b)

theorem Drift.back (sym : ∀ {p q}, A.quiet p q → A.quiet q p) (a : Drift A p q) :
    Drift A q p := by
  induction a with
  | stop => exact .stop _
  | step h _ ih => exact ih.join (.step (sym h) (.stop _))

theorem Drift.play (a : Drift A p q) (b : Play A q x r) : Play A p x r := by
  induction a with
  | stop => exact b
  | step h _ ih => exact .silent h (ih b)

theorem Play.join (a : Play A p x q) (b : Play A q y r) : Play A p (x ++ y) r := by
  induction a with
  | stop => exact b
  | silent h _ ih => exact .silent h (ih b)
  | change h _ ih => exact .change h (ih b)

theorem Walk.join {r : S} (a : Walk B s x t) (b : Walk B t y r) : Walk B s (x ++ y) r := by
  induction a with
  | stay => exact b
  | move h _ ih => exact .move h (ih b)

/-- The three conditions of the shared model. `sound` is condition 1. `full` and `joined`
are condition 2. `exits` is condition 3. The fields `still` and `seen` say that the
labels of the machine report the reading correctly. -/
structure Exact (A : System P L) (B : Rule S L) (read : P → S) : Prop where
  sound : ∀ {p}, A.legal p → B.allowed (read p)
  still : ∀ {p q}, A.quiet p q → read p = read q
  seen : ∀ {p l q}, A.event p l q → B.change (read p) l (read q)
  full : ∀ {s}, B.allowed s → ∃ p, A.legal p ∧ read p = s
  joined : ∀ {p q}, A.legal p → A.legal q → read p = read q → Drift A p q
  exits : ∀ {s l t}, B.change s l t →
    ∃ p q, A.legal p ∧ A.legal q ∧ read p = s ∧ read q = t ∧ A.event p l q

/-- At every pose the player can take every change that the rule allows,
after silent steps alone. -/
theorem Exact.every_exit (h : Exact A B read) (lp : A.legal p)
    (c : B.change (read p) l t) :
    ∃ q r, Drift A p q ∧ A.event q l r ∧ A.legal r ∧ read r = t := by
  obtain ⟨q,r,lq,lr,hq,hr,e⟩ := h.exits c
  exact ⟨q,r,h.joined lp lq hq.symm,e,lr,hr⟩

theorem Exact.project (h : Exact A B read) (a : Play A p x q) :
    Walk B (read p) x (read q) := by
  induction a with
  | stop => exact .stay _
  | silent k _ ih => rw [h.still k]; exact ih
  | change k _ ih => exact .move (h.seen k) ih

/-- A walk lifts from every pose over its start to every pose over its end,
with exactly the same list of changes. -/
theorem Exact.lift (h : Exact A B read) (a : Walk B s x t) :
    ∀ {p q}, A.legal p → A.legal q → read p = s → read q = t → Play A p x q := by
  induction a with
  | stay s =>
    intro p q lp lq hp hq
    exact (h.joined lp lq (hp.trans hq.symm)).play (.stop q)
  | move c _ ih =>
    intro p q lp lq hp hq
    subst hp
    obtain ⟨a,b,d,e,lb,hb⟩ := h.every_exit lp c
    exact d.play (.change e (ih lb lq hb hq))

/-- Plays between two poses and walks between their readings have the same lists of changes. -/
theorem Exact.words (h : Exact A B read) (lp : A.legal p) (lq : A.legal q) (x : List L) :
    Play A p x q ↔ Walk B (read p) x (read q) :=
  ⟨h.project,fun a => h.lift a lp lq rfl rfl⟩

theorem Exact.reach (h : Exact A B read) (lp : A.legal p) (lq : A.legal q) :
    (∃ x, Play A p x q) ↔ ∃ x, Walk B (read p) x (read q) :=
  exists_congr (h.words lp lq)

def Least (C : Nat → Prop) (n : Nat) : Prop := C n ∧ ∀ k, C k → n ≤ k

/-- Every bill for a list of changes has the same least value on the machine and on paper.
The bill may depend on the order of the changes. -/
theorem Exact.cheapest (h : Exact A B read) (lp : A.legal p) (lq : A.legal q)
    (bill : List L → Nat) (n : Nat) :
    Least (fun k => ∃ x, Play A p x q ∧ bill x = k) n ↔
      Least (fun k => ∃ x, Walk B (read p) x (read q) ∧ bill x = k) n := by
  have e : (fun k => ∃ x, Play A p x q ∧ bill x = k) =
      fun k => ∃ x, Walk B (read p) x (read q) ∧ bill x = k := by
    funext k
    exact propext (exists_congr fun x => and_congr_left fun _ => h.words lp lq x)
  rw [e]

/-- The least number of reading changes is the distance on paper, from every pose to every pose. -/
theorem Exact.distance (h : Exact A B read) (lp : A.legal p) (lq : A.legal q) (n : Nat) :
    Least (fun k => ∃ x, Play A p x q ∧ x.length = k) n ↔
      Least (fun k => ∃ x, Walk B (read p) x (read q) ∧ x.length = k) n :=
  h.cheapest lp lq List.length n

end

section

/-! ## Straight bars with pair rules -/

/-- Bar `i` has the positions 0 to `top i`. Every rule concerns two different bars. -/
structure Machine (I : Type u) where
  top : I → Nat
  ok : I → I → Nat → Nat → Prop

structure Machine.Legal {I : Type u} (M : Machine I) (p : I → Nat) : Prop where
  low : ∀ i, p i ≤ M.top i
  fit : ∀ i j, i ≠ j → M.ok i j (p i) (p j)

/-- Bar `i` moves by one and all other bars rest. -/
structure Slide {I : Type u} (i : I) (p q : I → Nat) : Prop where
  one : q i = p i + 1 ∨ p i = q i + 1
  rest : ∀ j, j ≠ i → q j = p j

/-- The bars that the player watches, each divided into off and on positions. -/
structure View (V : Type v) (I : Type u) where
  bar : V → I
  on : V → Nat → Bool
  apart : ∀ v w, bar v = bar w → v = w

def View.read {V : Type v} {I : Type u} (d : View V I) (p : I → Nat) : V → Bool :=
  fun v => d.on v (p (d.bar v))

/-- Exactly the entry `v` changes. -/
def Flip {V : Type v} (v : V) (s t : V → Bool) : Prop := t v ≠ s v ∧ ∀ w, w ≠ v → t w = s w

/-- A rule on off and on settings. All single changes between allowed settings are wanted. -/
def bits {V : Type v} (A : (V → Bool) → Prop) : Rule (V → Bool) V where
  allowed := A
  change s v t := A s ∧ A t ∧ Flip v s t

/-- At least one input is on. -/
def Some {V : Type v} (s : V → Bool) : Prop := ∃ v, s v = true

variable {I : Type u} {V : Type v} {M N : Machine I} {d : View V I}
variable {p q r : I → Nat} {i : I} {s t : V → Bool} {A : (V → Bool) → Prop}

/-- The moves of the machine. A step moves one bar by one between two legal poses. -/
def Machine.play (M : Machine I) (d : View V I) : System (I → Nat) V where
  legal := M.Legal
  quiet p q := M.Legal p ∧ M.Legal q ∧ (∃ i, Slide i p q) ∧ d.read p = d.read q
  event p v q := M.Legal p ∧ M.Legal q ∧ Slide (d.bar v) p q ∧
    d.on v (q (d.bar v)) ≠ d.on v (p (d.bar v))

theorem Slide.back (h : Slide i p q) : Slide i q p :=
  ⟨h.one.symm,fun j ne => (h.rest j ne).symm⟩

theorem Flip.back {v : V} (h : Flip v s t) : Flip v t s :=
  ⟨Ne.symm h.1,fun w ne => (h.2 w ne).symm⟩

theorem event_flip {v : V} (h : (M.play d).event p v q) : Flip v (d.read p) (d.read q) := by
  refine ⟨h.2.2.2,?_⟩
  intro w ne
  show d.on w (q (d.bar w)) = d.on w (p (d.bar w))
  rw [h.2.2.1.rest _ (fun e => ne (d.apart w v e))]

/-- Every step between legal poses is silent or changes exactly one reading. -/
theorem step_split (lp : M.Legal p) (lq : M.Legal q) (h : Slide i p q) :
    (M.play d).quiet p q ∨ ∃ v, (M.play d).event p v q := by
  by_cases e : d.read p = d.read q
  · exact Or.inl ⟨lp,lq,⟨i,h⟩,e⟩
  · refine Or.inr ?_
    apply Classical.byContradiction
    intro none
    apply e
    funext v
    apply Classical.byContradiction
    intro ne
    have hit : d.bar v = i := by
      apply Classical.byContradiction
      intro off
      apply ne
      show d.on v (p (d.bar v)) = d.on v (q (d.bar v))
      rw [h.rest _ off]
    subst hit
    exact none ⟨v,lp,lq,h,fun x => ne x.symm⟩

/-- Any sequence of legal unit steps. -/
inductive Steps (M : Machine I) : (I → Nat) → (I → Nat) → Prop where
  | stop (p) : Steps M p p
  | slide {p q r i} : M.Legal p → M.Legal q → Slide i p q → Steps M q r → Steps M p r

/-- Nothing that the player can do escapes the bookkeeping. -/
theorem steps_play (d : View V I) : Steps M p q ↔ ∃ x, Play (M.play d) p x q := by
  constructor
  · intro h
    induction h with
    | stop => exact ⟨[],.stop _⟩
    | slide lp lq h _ ih =>
      obtain ⟨x,a⟩ := ih
      cases step_split (d := d) lp lq h with
      | inl e => exact ⟨x,.silent e a⟩
      | inr e => obtain ⟨v,e⟩ := e; exact ⟨v :: x,.change e a⟩
  · intro h
    obtain ⟨x,a⟩ := h
    induction a with
    | stop => exact .stop _
    | silent e _ ih => obtain ⟨lp,lq,⟨i,h⟩,_⟩ := e; exact .slide lp lq h ih
    | change e _ ih => exact .slide e.1 e.2.1 e.2.2.1 ih

/-- `Realizes M d A` says that the machine is exactly the rule `A` on the readings. -/
def Realizes (M : Machine I) (d : View V I) (A : (V → Bool) → Prop) : Prop :=
  Exact (M.play d) (bits A) d.read

/-- The three conditions in the words of the shared model. -/
theorem realizes (sound : ∀ p, M.Legal p → A (d.read p))
    (full : ∀ s, A s → ∃ p, M.Legal p ∧ d.read p = s)
    (joined : ∀ p q, M.Legal p → M.Legal q → d.read p = d.read q → Drift (M.play d) p q)
    (exits : ∀ s t v, A s → A t → Flip v s t → ∃ p q, M.Legal p ∧ M.Legal q ∧
      d.read p = s ∧ d.read q = t ∧ Slide (d.bar v) p q) : Realizes M d A where
  sound := sound _
  still h := h.2.2.2
  seen h := ⟨sound _ h.1,sound _ h.2.1,event_flip h⟩
  full := full _
  joined lp lq e := joined _ _ lp lq e
  exits := by
    intro s v t h
    obtain ⟨p,q,lp,lq,hp,hq,m⟩ := exits s t v h.1 h.2.1 h.2.2
    refine ⟨p,q,lp,lq,hp,hq,lp,lq,m,?_⟩
    subst hp; subst hq
    exact h.2.2.1


/-- Silent steps can be undone. -/
theorem drift_back (h : Drift (M.play d) p q) : Drift (M.play d) q p :=
  h.back fun k => ⟨k.2.1,k.1,k.2.2.1.elim fun i m => ⟨i,m.back⟩,k.2.2.2.symm⟩

/-- Two lists of rules with the same legal poses give the same machine. -/
theorem Realizes.congr (h : Realizes M d A) (same : ∀ p, M.Legal p ↔ N.Legal p) :
    Realizes N d A := by
  have e : M.play d = N.play d := by
    have k : M.Legal = N.Legal := funext fun p => propext (same p)
    simp only [Machine.play,k]
  unfold Realizes
  rw [← e]
  exact h

end

section

variable {I : Type u} {V : Type v} {M N : Machine I} {d : View V I}
variable {p q r : I → Nat} {i : I} {s t : V → Bool} {A : (V → Bool) → Prop}

/-! ## Letting bars sink -/

/-- It is enough to find the exits that switch an input on. -/
theorem exits_up
    (up : ∀ s t v, A s → A t → Flip v s t → s v = false → ∃ p q, M.Legal p ∧ M.Legal q ∧
      d.read p = s ∧ d.read q = t ∧ Slide (d.bar v) p q) :
    ∀ s t v, A s → A t → Flip v s t → ∃ p q, M.Legal p ∧ M.Legal q ∧
      d.read p = s ∧ d.read q = t ∧ Slide (d.bar v) p q := by
  intro s t v as at' f
  by_cases low : s v = false
  · exact up s t v as at' f low
  · have low' : t v = false := by
      have := f.1
      cases ht : t v with
      | false => rfl
      | true => cases hs : s v with
        | false => exact absurd hs low
        | true => exact absurd (ht.trans hs.symm) this
    obtain ⟨p,q,lp,lq,hp,hq,m⟩ := up t s v at' as f.back low'
    exact ⟨q,p,lq,lp,hq,hp,m.back⟩

def total (p : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => p i + total p l

theorem total_le (h : ∀ i, q i ≤ p i) (l : List I) : total q l ≤ total p l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (h i) ih

theorem total_lt (h : ∀ i, q i ≤ p i) (lt : q i < p i) (l : List I) (mem : i ∈ l) :
    total q l < total p l := by
  induction l with
  | nil => cases mem
  | cons j l ih =>
    have a := h j
    have b := total_le h l
    simp only [total]
    cases mem with
    | head => omega
    | tail _ m => have := ih m; omega

variable [DecidableEq I]

/-- Bar `i` is set to `a`. -/
def put (i : I) (a : Nat) (p : I → Nat) : I → Nat := fun j => if j = i then a else p j

@[simp] theorem put_same (i : I) (a : Nat) (p : I → Nat) : put i a p i = a := if_pos rfl

theorem put_other {j : I} (h : j ≠ i) (a : Nat) (p : I → Nat) : put i a p j = p j := if_neg h

theorem put_slide {a b : Nat} (h : b = a+1 ∨ a = b+1) (p : I → Nat) :
    Slide i (put i a p) (put i b p) where
  one := by simpa using h
  rest j ne := by rw [put_other ne,put_other ne]

theorem put_self (i : I) (p : I → Nat) : put i (p i) p = p := by
  funext j
  by_cases h : j = i
  · subst h; exact put_same _ _ _
  · exact put_other h _ _

/-- No bar can sink by one without changing the reading or breaking a rule. -/
def Stuck (M : Machine I) (d : View V I) (p : I → Nat) : Prop :=
  ∀ i, 0 < p i → M.Legal (put i (p i - 1) p) → d.read (put i (p i - 1) p) ≠ d.read p

theorem sink (bars : List I) (every : ∀ i, i ∈ bars) (n : Nat) :
    ∀ p, total p bars ≤ n → M.Legal p →
      ∃ q, M.Legal q ∧ d.read q = d.read p ∧ Stuck M d q ∧ Drift (M.play d) p q := by
  induction n with
  | zero =>
    intro p small lp
    refine ⟨p,lp,rfl,?_,.stop p⟩
    intro i pos _ _
    have le : ∀ j, (fun _ => 0 : I → Nat) j ≤ p j := fun _ => Nat.zero_le _
    have := total_lt (i := i) le pos bars (every i)
    omega
  | succ n ih =>
    intro p small lp
    by_cases st : Stuck M d p
    · exact ⟨p,lp,rfl,st,.stop p⟩
    · have : ∃ i, 0 < p i ∧ M.Legal (put i (p i - 1) p) ∧
          d.read (put i (p i - 1) p) = d.read p := by
        apply Classical.byContradiction
        intro none
        exact st fun i pos leg eq => none ⟨i,pos,leg,eq⟩
      obtain ⟨i,pos,leg,eq⟩ := this
      have le : ∀ j, put i (p i - 1) p j ≤ p j := by
        intro j
        by_cases h : j = i
        · subst h; rw [put_same]; omega
        · rw [put_other h]; exact Nat.le_refl _
      have lt := total_lt (i := i) le (by rw [put_same]; omega) bars (every i)
      obtain ⟨q,lq,hq,st,dr⟩ := ih (put i (p i - 1) p) (by omega) leg
      refine ⟨q,lq,hq.trans eq,st,.step ⟨lp,leg,⟨i,?_⟩,eq.symm⟩ dr⟩
      have := put_slide (i := i) (a := p i) (b := p i - 1) (by omega) p
      rwa [put_self] at this

/-- If every reading has only one stuck pose then every fibre is connected. -/
theorem joined_of_stuck (bars : List I) (every : ∀ i, i ∈ bars)
    (one : ∀ p q, M.Legal p → M.Legal q → d.read p = d.read q → Stuck M d p → Stuck M d q →
      p = q) : ∀ p q, M.Legal p → M.Legal q → d.read p = d.read q → Drift (M.play d) p q := by
  intro p q lp lq e
  obtain ⟨a,la,ha,sa,da⟩ := sink (M := M) (d := d) bars every _ p (Nat.le_refl _) lp
  obtain ⟨b,lb,hb,sb,db⟩ := sink (M := M) (d := d) bars every _ q (Nat.le_refl _) lq
  have ab : a = b := one a b la lb (ha.trans (e.trans hb.symm)) sa sb
  subst ab
  exact da.join (drift_back db)

end

section

/-! ## An OR of k inputs with k-3 hidden bars -/

/-- The first bar calls for help when it is down. A later carry bar calls when it is up. -/
def Calls (n a : Nat) : Prop := (n = 0 ∧ a = 0) ∨ (n ≠ 0 ∧ a = 2)

/-- Bars in a row, numbered from 0 to 2m+2. An even bar that calls keeps each of the next two
bars off the bottom. An odd bar and its successor are never both in the middle. -/
def relay (m : Nat) : Machine (Fin (2*m+3)) where
  top i := if i.val = 0 then 1 else 2
  ok i j a b :=
    (i.val % 2 = 0 → j.val = i.val+1 ∨ j.val = i.val+2 → Calls i.val a → 1 ≤ b) ∧
    (i.val % 2 = 1 → j.val = i.val+1 → ¬(a = 1 ∧ b = 1))

/-- The place of input `v` in the row. The even places between the ends stay hidden. -/
def place (m v : Nat) : Nat := if v = 0 then 0 else if v = m+2 then 2*m+2 else 2*v-1

theorem place_lt {m v : Nat} (h : v < m+3) : place m v < 2*m+3 := by
  unfold place; split
  · omega
  · split <;> omega

theorem place_inj {m v w : Nat} (hv : v < m+3) (hw : w < m+3)
    (e : place m v = place m w) : v = w := by
  unfold place at e
  split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> omega

/-- An input is on exactly at the top of its track. -/
def inputs (m : Nat) : View (Fin (m+3)) (Fin (2*m+3)) where
  bar v := ⟨place m v.val,place_lt v.isLt⟩
  on v a := decide (a = if v.val = 0 then 1 else 2)
  apart v w h := Fin.ext (place_inj v.isLt w.isLt (congrArg Fin.val h))

variable {m : Nat} {p q : Fin (2*m+3) → Nat}

/-- The pose as a function on numbers. -/
def val (p : Fin (2*m+3) → Nat) (n : Nat) : Nat := if h : n < 2*m+3 then p ⟨n,h⟩ else 0

theorem val_fin (p : Fin (2*m+3) → Nat) (i : Fin (2*m+3)) : val p i.val = p i := dif_pos i.isLt

structure Good (m : Nat) (f : Nat → Nat) : Prop where
  first : f 0 ≤ 1
  low : ∀ n, n < 2*m+3 → f n ≤ 2
  call : ∀ e, e ≤ m → Calls (2*e) (f (2*e)) → 1 ≤ f (2*e+1) ∧ 1 ≤ f (2*e+2)
  clash : ∀ e, e ≤ m → ¬(f (2*e+1) = 1 ∧ f (2*e+2) = 1)

theorem relay_legal : (relay m).Legal p ↔ Good m (val p) := by
  constructor
  · intro h
    have ok : ∀ a b (ha : a < 2*m+3) (hb : b < 2*m+3), a ≠ b →
        (relay m).ok ⟨a,ha⟩ ⟨b,hb⟩ (val p a) (val p b) := by
      intro a b ha hb ne
      have := h.fit ⟨a,ha⟩ ⟨b,hb⟩ (fun e => ne (congrArg Fin.val e))
      rwa [← val_fin p ⟨a,ha⟩,← val_fin p ⟨b,hb⟩] at this
    refine ⟨?_,?_,?_,?_⟩
    · have := h.low ⟨0,by omega⟩
      rw [← val_fin p ⟨0,by omega⟩] at this
      exact this
    · intro n hn
      have := h.low ⟨n,hn⟩
      rw [← val_fin p ⟨n,hn⟩] at this
      refine Nat.le_trans this ?_
      show (if n = 0 then 1 else 2) ≤ 2
      split <;> omega
    · intro e he c
      exact ⟨(ok (2*e) (2*e+1) (by omega) (by omega) (by omega)).1 (by show 2*e % 2 = 0; omega)
          (Or.inl rfl) c,
        (ok (2*e) (2*e+2) (by omega) (by omega) (by omega)).1 (by show 2*e % 2 = 0; omega)
          (Or.inr rfl) c⟩
    · intro e he
      exact (ok (2*e+1) (2*e+2) (by omega) (by omega) (by omega)).2
        (by show (2*e+1) % 2 = 1; omega) rfl
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      rw [← val_fin p i]
      show val p i.val ≤ if i.val = 0 then 1 else 2
      split
      · next z => rw [z]; exact h.first
      · exact h.low _ i.isLt
    · intro i j _
      rw [← val_fin p i,← val_fin p j]
      have hi := i.isLt
      have hj := j.isLt
      refine ⟨?_,?_⟩
      · intro even near c
        have e : i.val = 2*(i.val/2) := by omega
        have le : i.val/2 ≤ m := by omega
        rw [e] at c
        have := h.call _ le c
        cases near with
        | inl k => rw [k,show i.val+1 = 2*(i.val/2)+1 by omega]; exact this.1
        | inr k => rw [k,show i.val+2 = 2*(i.val/2)+2 by omega]; exact this.2
      · intro odd next
        have le : i.val/2 ≤ m := by omega
        have := h.clash _ le
        rwa [show 2*(i.val/2)+1 = i.val by omega,show 2*(i.val/2)+2 = j.val by omega] at this

theorem inputs_on {v : Fin (m+3)} :
    (inputs m).read p v = true ↔ val p (place m v.val) = if v.val = 0 then 1 else 2 := by
  show decide (p ⟨place m v.val,_⟩ = _) = true ↔ _
  rw [decide_eq_true_iff,← val_fin p]

end

section

variable {m : Nat} {p q : Fin (2*m+3) → Nat}

theorem place_zero : place m 0 = 0 := if_pos rfl

theorem place_odd {e : Nat} (h : e ≤ m) : place m (e+1) = 2*e+1 := by
  unfold place
  rw [if_neg (by omega),if_neg (by omega)]; omega

theorem place_last : place m (m+2) = 2*m+2 := by
  unfold place
  rw [if_neg (by omega),if_pos rfl]

/-- Every visible place is the first one, an odd one or the last one. -/
theorem place_cases {n : Nat} (hn : n < 2*m+3) (vis : n = 0 ∨ n % 2 = 1 ∨ n = 2*m+2) :
    ∃ v, v < m+3 ∧ place m v = n := by
  cases vis with
  | inl h => exact ⟨0,by omega,by rw [h]; exact place_zero⟩
  | inr h => cases h with
    | inl h => exact ⟨n/2+1,by omega,by rw [place_odd (by omega)]; omega⟩
    | inr h => exact ⟨m+2,by omega,by rw [h]; exact place_last⟩

theorem same_on (e : (inputs m).read p = (inputs m).read q) {v : Nat} (hv : v < m+3) :
    (val p (place m v) = if v = 0 then 1 else 2) ↔
      (val q (place m v) = if v = 0 then 1 else 2) := by
  have a := inputs_on (p := p) (v := ⟨v,hv⟩)
  have b := inputs_on (p := q) (v := ⟨v,hv⟩)
  rw [e] at a
  exact a.symm.trans b

/-- Soundness. If all inputs were off then every carry would call, including the last bar. -/
theorem relay_sound (g : (relay m).Legal p) : Some ((inputs m).read p) := by
  have g := relay_legal.mp g
  apply Classical.byContradiction
  intro none
  have off : ∀ v, v < m+3 → val p (place m v) ≠ if v = 0 then 1 else 2 := by
    intro v hv e
    exact none ⟨⟨v,hv⟩,inputs_on.mpr e⟩
  have calls : ∀ e, e ≤ m+1 → Calls (2*e) (val p (2*e)) := by
    intro e
    induction e with
    | zero =>
      intro _
      have := off 0 (by omega)
      rw [place_zero,if_pos rfl] at this
      have := g.first
      exact Or.inl ⟨rfl,by show val p 0 = 0; omega⟩
    | succ e ih =>
      intro he
      have c := g.call e (by omega) (ih (by omega))
      have n := g.clash e (by omega)
      have l1 := g.low (2*e+1) (by omega)
      have l2 := g.low (2*e+2) (by omega)
      have := off (e+1) (by omega)
      rw [place_odd (by omega),if_neg (by omega)] at this
      exact Or.inr ⟨by omega,by show val p (2*e+2) = 2; omega⟩
  have c := calls (m+1) (Nat.le_refl _)
  have := off (m+2) (by omega)
  rw [place_last,if_neg (by omega)] at this
  cases c with
  | inl c => omega
  | inr c => exact this c.2

theorem val_put {i : Fin (2*m+3)} (a n : Nat) :
    val (put i a p) n = if n = i.val then a else val p n := by
  unfold val
  by_cases h : n < 2*m+3
  · rw [dif_pos h,dif_pos h]
    show (if (⟨n,h⟩ : Fin (2*m+3)) = i then a else _) = _
    by_cases k : n = i.val
    · rw [if_pos k,if_pos (Fin.ext k)]
    · rw [if_neg k,if_neg (fun e => k (congrArg Fin.val e))]
  · rw [dif_neg h,dif_neg h,if_neg]
    have := i.isLt
    omega

/-- A bar that is off stays off when it sinks. -/
theorem sink_read {i : Fin (2*m+3)}
    (off : ∀ v, v < m+3 → place m v = i.val → val p i.val ≠ if v = 0 then 1 else 2)
    (small : val p i.val ≤ 2) (first : i.val = 0 → val p i.val ≤ 1) (pos : 0 < val p i.val) :
    (inputs m).read (put i (p i - 1) p) = (inputs m).read p := by
  funext v
  rw [Bool.eq_iff_iff,inputs_on,inputs_on,val_put,← val_fin p i]
  by_cases h : place m v.val = i.val
  · rw [if_pos h,h]
    have := off v.val v.isLt h
    by_cases z : v.val = 0
    · rw [if_pos z] at this ⊢
      have : i.val = 0 := by rw [← h,z]; exact place_zero
      have := first this
      omega
    · rw [if_neg z] at this ⊢
      omega
  · rw [if_neg h]

/-- Compare two stuck poses at the first place where they differ. -/
theorem first_difference (gp : (relay m).Legal p) (gq : (relay m).Legal q)
    (e : (inputs m).read p = (inputs m).read q) (st : Stuck (relay m) (inputs m) p)
    {n : Nat} (hn : n < 2*m+3) (before : ∀ k, k < n → val p k = val q k)
    (lt : val q n < val p n) : False := by
  have g := relay_legal.mp gp
  have h := relay_legal.mp gq
  have offAt : ∀ v, v < m+3 → place m v = n → val p n ≠ if v = 0 then 1 else 2 := by
    intro v hv pl on
    have s := same_on e hv
    rw [pl] at s
    have := s.mp on
    omega
  have lowP := g.low n hn
  by_cases zero : n = 0
  · have := offAt 0 (by omega) (by rw [zero]; exact place_zero)
    have := g.first
    subst zero
    rw [if_pos rfl] at *
    omega
  by_cases odd : n % 2 = 1
  · -- an odd bar is an input, it is in the middle and its counterpart is at the bottom
    have he : n/2 ≤ m := by omega
    have eq : 2*(n/2)+1 = n := by omega
    have off := offAt (n/2+1) (by omega) (by rw [place_odd he,eq])
    rw [if_neg (by omega)] at off
    have quiet : ¬Calls (2*(n/2)) (val p (2*(n/2))) := by
      intro c
      rw [before _ (by omega)] at c
      have := (h.call _ he c).1
      rw [eq] at this
      omega
    refine st ⟨n,hn⟩ (by rw [← val_fin p ⟨n,hn⟩]; show 0 < val p n; omega) ?_
      (sink_read (i := ⟨n,hn⟩) offAt lowP (fun z => absurd z zero) (by show 0 < val p n; omega))
    rw [relay_legal,← val_fin p ⟨n,hn⟩]
    refine ⟨?_,?_,?_,?_⟩
    · rw [val_put,if_neg (Ne.symm zero)]; exact g.first
    · intro k hk
      rw [val_put]
      split
      · show val p n - 1 ≤ 2; omega
      · exact g.low k hk
    · intro f hf c
      rw [val_put,if_neg (by show ¬2*f = n; omega)] at c
      rw [val_put,val_put,if_neg (show ¬2*f+2 = n by omega)]
      by_cases k : f = n/2
      · subst k; exact absurd c quiet
      · rw [if_neg (show ¬2*f+1 = n by omega)]
        exact g.call f hf c
    · intro f hf
      rw [val_put,val_put,if_neg (show ¬2*f+2 = n by omega)]
      by_cases k : 2*f+1 = n
      · rw [if_pos k]
        intro c
        have : val p n - 1 = 1 := c.1
        omega
      · rw [if_neg k]; exact g.clash f hf
  · -- a carry or the last bar
    have he : n/2-1 ≤ m := by omega
    have eq : 2*(n/2-1)+2 = n := by omega
    have pr : 2*(n/2-1)+1 = n-1 := by omega
    have cp := g.clash _ he
    have cq := h.clash _ he
    rw [eq,pr] at cp cq
    have bp := before (n-1) (by omega)
    by_cases mid : val p (n-1) = 1 ∧ val p n = 2
    · -- the input before it blocks the way, so that input can sink
      have qn : val q n = 0 := by omega
      have quiet : ¬Calls (2*(n/2-1)) (val p (2*(n/2-1))) := by
        intro c
        rw [before _ (by omega)] at c
        have := (h.call _ he c).2
        rw [eq] at this
        omega
      have hn' : n-1 < 2*m+3 := by omega
      have vp : val p (Fin.val ⟨n-1,hn'⟩) = 1 := mid.1
      refine st ⟨n-1,hn'⟩ (by rw [← val_fin p ⟨n-1,hn'⟩,vp]; omega) ?_
        (sink_read (i := ⟨n-1,hn'⟩) ?_ (by rw [vp]; omega)
          (fun _ => by rw [vp]; exact Nat.le_refl _) (by rw [vp]; omega))
      · rw [relay_legal,← val_fin p ⟨n-1,hn'⟩,vp]
        refine ⟨?_,?_,?_,?_⟩
        · rw [val_put,if_neg (show ¬0 = n-1 by omega)]; exact g.first
        · intro k hk
          rw [val_put]
          split
          · omega
          · exact g.low k hk
        · intro f hf c
          rw [val_put,if_neg (show ¬2*f = n-1 by omega)] at c
          rw [val_put,val_put,if_neg (show ¬2*f+2 = n-1 by omega)]
          by_cases k : f = n/2-1
          · subst k; exact absurd c quiet
          · rw [if_neg (show ¬2*f+1 = n-1 by omega)]
            exact g.call f hf c
        · intro f hf
          rw [val_put,val_put,if_neg (show ¬2*f+2 = n-1 by omega)]
          by_cases k : 2*f+1 = n-1
          · rw [if_pos k]; intro c; exact absurd c.1 (by omega)
          · rw [if_neg k]; exact g.clash f hf
      · intro v _ pl
        have : v ≠ 0 := by
          intro z
          rw [z,place_zero] at pl
          have : 0 = n-1 := pl
          omega
        rw [vp,if_neg this]; omega
    · refine st ⟨n,hn⟩ (by rw [← val_fin p ⟨n,hn⟩]; show 0 < val p n; omega) ?_
        (sink_read (i := ⟨n,hn⟩) offAt lowP (fun z => absurd z zero) (by show 0 < val p n; omega))
      rw [relay_legal,← val_fin p ⟨n,hn⟩]
      refine ⟨?_,?_,?_,?_⟩
      · rw [val_put,if_neg (Ne.symm zero)]; exact g.first
      · intro k hk
        rw [val_put]
        split
        · show val p n - 1 ≤ 2; omega
        · exact g.low k hk
      · intro f hf c
        rw [val_put,val_put,if_neg (show ¬2*f+1 = n by omega)]
        rw [val_put] at c
        by_cases k : 2*f = n
        · rw [if_pos k] at c
          exfalso
          cases c with
          | inl c => omega
          | inr c => have : val p n - 1 = 2 := c.2; omega
        · rw [if_neg k] at c
          have a := g.call f hf c
          refine ⟨a.1,?_⟩
          by_cases j : 2*f+2 = n
          · rw [if_pos j]
            have ff : f = n/2-1 := by omega
            subst ff
            rw [before _ (by omega)] at c
            have := (h.call _ he c).2
            rw [eq] at this
            show 1 ≤ val p n - 1
            omega
          · rw [if_neg j]; exact a.2
      · intro f hf
        rw [val_put,val_put,if_neg (show ¬2*f+1 = n by omega)]
        by_cases j : 2*f+2 = n
        · rw [if_pos j]
          intro c
          apply mid
          rw [show n-1 = 2*f+1 by omega]
          have : val p n - 1 = 1 := c.2
          exact ⟨c.1,by omega⟩
        · rw [if_neg j]; exact g.clash f hf

theorem stuck_unique (gp : (relay m).Legal p) (gq : (relay m).Legal q)
    (e : (inputs m).read p = (inputs m).read q) (sp : Stuck (relay m) (inputs m) p)
    (sq : Stuck (relay m) (inputs m) q) : p = q := by
  have all : ∀ n, n < 2*m+3 → val p n = val q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have before : ∀ k, k < n → val p k = val q k := fun k hk => ih k hk (by omega)
      cases Nat.lt_trichotomy (val p n) (val q n) with
      | inl lt =>
        exact (first_difference gq gp e.symm sq hn (fun k hk => (before k hk).symm) lt).elim
      | inr h => cases h with
        | inl eq => exact eq
        | inr gt => exact (first_difference gp gq e sp hn before gt).elim
  funext i
  have := all i.val i.isLt
  rwa [val_fin,val_fin] at this

end

section

variable {m : Nat}

/-- The setting as a function on numbers. -/
def lit (s : Fin (m+3) → Bool) (n : Nat) : Bool := if h : n < m+3 then s ⟨n,h⟩ else false

/-- The lowest carries for a setting. The value 2 passes the call on. -/
def carry (s : Nat → Bool) : Nat → Nat
  | 0 => if s 0 then 0 else 2
  | e+1 => if carry s e = 2 then (if s (e+1) then 1 else 2) else 0

theorem carry_all (s : Nat → Bool) (e : Nat) : carry s e = 2 → ∀ j, j ≤ e → s j = false := by
  induction e with
  | zero =>
    intro h j hj
    have : j = 0 := by omega
    subst this
    cases k : s 0 with
    | false => rfl
    | true => simp [carry,k] at h
  | succ e ih =>
    intro h j hj
    simp only [carry] at h
    split at h
    · next c =>
      cases k : s (e+1) with
      | true => simp [k] at h
      | false =>
        by_cases last : j = e+1
        · rw [last]; exact k
        · exact ih c j (by omega)
    · cases h

/-- The lowest pose over a setting. -/
def rest (m : Nat) (s : Nat → Bool) (n : Nat) : Nat :=
  if n = 0 then (if s 0 then 1 else 0)
  else if n % 2 = 1 then (if s (n/2+1) then 2 else if carry s (n/2) = 2 then 1 else 0)
  else if n = 2*m+2 ∧ s (m+2) then 2 else carry s (n/2)

theorem rest_odd (s : Nat → Bool) (e : Nat) :
    rest m s (2*e+1) = if s (e+1) then 2 else if carry s e = 2 then 1 else 0 := by
  unfold rest
  rw [if_neg (by omega),if_pos (by omega),show (2*e+1)/2 = e by omega]

theorem rest_even (s : Nat → Bool) (e : Nat) :
    rest m s (2*e+2) = if e = m ∧ s (m+2) then 2 else carry s (e+1) := by
  unfold rest
  rw [if_neg (by omega),if_neg (by omega),show (2*e+2)/2 = e+1 by omega]
  by_cases h : e = m
  · subst h; simp
  · rw [if_neg (by omega),if_neg (fun c => h c.1)]

theorem carry_le (s : Nat → Bool) (e : Nat) : carry s e ≤ 2 := by
  cases e with
  | zero => simp only [carry]; split <;> omega
  | succ e => simp only [carry]; split <;> (try split) <;> omega

theorem rest_calls (s : Nat → Bool) {e : Nat} (he : e ≤ m) :
    Calls (2*e) (rest m s (2*e)) ↔ carry s e = 2 := by
  cases e with
  | zero =>
    show Calls 0 (rest m s 0) ↔ _
    unfold Calls rest carry
    cases s 0 <;> simp
  | succ e =>
    have : rest m s (2*(e+1)) = carry s (e+1) := by
      rw [show 2*(e+1) = 2*e+2 by omega,rest_even,if_neg (fun c => by omega)]
    rw [this]
    unfold Calls
    constructor
    · intro h
      cases h with
      | inl h => omega
      | inr h => exact h.2
    · intro h; exact Or.inr ⟨by omega,h⟩

theorem rest_good (s : Nat → Bool) : Good m (rest m s) where
  first := by unfold rest; rw [if_pos rfl]; split <;> omega
  low := by
    intro n _
    unfold rest
    have := carry_le s (n/2)
    split
    · split <;> omega
    · split
      · split <;> (try split) <;> omega
      · split <;> omega
  call := by
    intro e he c
    have c := (rest_calls s he).mp c
    rw [rest_odd,rest_even]
    simp only [carry,c,if_true]
    constructor
    · split <;> omega
    · split
      · omega
      · split <;> omega
  clash := by
    intro e _ c
    rw [rest_odd,rest_even] at c
    obtain ⟨a,b⟩ := c
    split at a
    · omega
    · next off =>
      split at a
      · next up =>
        split at b
        · omega
        · simp [carry,up,off] at b
      · omega

/-- Setting one entry of a good row, when the neighbours agree. -/
theorem good_set {f : Nat → Nat} (g : Good m f) {n a : Nat} (small : a ≤ 2)
    (front : n = 0 → a = 1)
    (call : ∀ e, e ≤ m → Calls (2*e) (f (2*e)) → 2*e+1 = n ∨ 2*e+2 = n → 1 ≤ a)
    (quiet : n % 2 = 0 → n ≤ 2*m → n ≠ 0 → a ≠ 2)
    (left : ∀ e, e ≤ m → 2*e+1 = n → ¬(a = 1 ∧ f (2*e+2) = 1))
    (right : ∀ e, e ≤ m → 2*e+2 = n → ¬(f (2*e+1) = 1 ∧ a = 1)) :
    Good m (fun k => if k = n then a else f k) where
  first := by
    show (if 0 = n then a else f 0) ≤ 1
    split
    · next h => rw [front h.symm]; exact Nat.le_refl _
    · exact g.first
  low := by
    intro k hk
    show (if k = n then a else f k) ≤ 2
    split
    · exact small
    · exact g.low k hk
  call := by
    intro e he c
    show 1 ≤ (if 2*e+1 = n then a else f (2*e+1)) ∧ 1 ≤ (if 2*e+2 = n then a else f (2*e+2))
    have c : Calls (2*e) (if 2*e = n then a else f (2*e)) := c
    by_cases k : 2*e = n
    · rw [if_pos k] at c
      exfalso
      cases c with
      | inl c => have := front (by omega); omega
      | inr c => exact quiet (by omega) (by omega) (by omega) c.2
    · rw [if_neg k] at c
      have b := g.call e he c
      constructor
      · split
        · next h => exact call e he c (Or.inl h)
        · exact b.1
      · split
        · next h => exact call e he c (Or.inr h)
        · exact b.2
  clash := by
    intro e he c
    have c : (if 2*e+1 = n then a else f (2*e+1)) = 1 ∧
        (if 2*e+2 = n then a else f (2*e+2)) = 1 := c
    by_cases j : 2*e+1 = n
    · rw [if_pos j,if_neg (by omega)] at c; exact left e he j c
    · rw [if_neg j] at c
      by_cases k : 2*e+2 = n
      · rw [if_pos k] at c; exact right e he k c
      · rw [if_neg k] at c; exact g.clash e he c

/-- A row read as a pose. -/
def row (m : Nat) (f : Nat → Nat) : Fin (2*m+3) → Nat := fun i => f i.val

theorem good_row {f : Nat → Nat} (g : Good m f) : (relay m).Legal (row m f) := by
  rw [relay_legal]
  have eq : ∀ n, n < 2*m+3 → val (row m f) n = f n := fun n hn => dif_pos hn
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq _ (by omega)]; exact g.first
  · intro n hn; rw [eq _ hn]; exact g.low n hn
  · intro e he; rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]; exact g.call e he
  · intro e he; rw [eq _ (by omega),eq _ (by omega)]; exact g.clash e he

theorem row_read {f : Nat → Nat} {v : Fin (m+3)} :
    (inputs m).read (row m f) v = true ↔ f (place m v.val) = if v.val = 0 then 1 else 2 := by
  rw [inputs_on]
  have : val (row m f) (place m v.val) = f (place m v.val) := dif_pos (place_lt v.isLt)
  rw [this]

theorem lit_fin (s : Fin (m+3) → Bool) (v : Fin (m+3)) : lit s v.val = s v := dif_pos v.isLt

theorem rest_read (s : Fin (m+3) → Bool) (ok : Some s) :
    (inputs m).read (row m (rest m (lit s))) = s := by
  funext v
  rw [Bool.eq_iff_iff,row_read,← lit_fin s v]
  have hv := v.isLt
  by_cases z : v.val = 0
  · rw [if_pos z,z,place_zero]
    unfold rest
    rw [if_pos rfl]
    split <;> simp_all
  rw [if_neg z]
  by_cases last : v.val = m+2
  · rw [last,place_last,rest_even]
    by_cases on : lit s (m+2) = true
    · simp [on]
    · rw [if_neg (fun c => on c.2)]
      constructor
      · intro c
        have all := carry_all _ _ c
        obtain ⟨w,hw⟩ := ok
        rw [← lit_fin s] at hw
        by_cases k : w.val ≤ m+1
        · rw [all _ k] at hw; cases hw
        · have := w.isLt
          rw [show w.val = m+2 by omega] at hw
          exact absurd hw on
      · intro c; exact absurd c on
  · obtain ⟨e,he⟩ : ∃ e, v.val = e+1 := ⟨v.val-1,by omega⟩
    rw [he,place_odd (by omega),rest_odd]
    by_cases on : lit s (e+1) = true
    · simp [on]
    · rw [if_neg on]
      constructor
      · intro c; split at c <;> omega
      · intro c; exact absurd c on

theorem relay_full (s : Fin (m+3) → Bool) (ok : Some s) :
    ∃ p, (relay m).Legal p ∧ (inputs m).read p = s :=
  ⟨_,good_row (rest_good _),rest_read s ok⟩

theorem row_put {f : Nat → Nat} (i : Fin (2*m+3)) (a : Nat) :
    put i a (row m f) = row m (fun k => if k = i.val then a else f k) := by
  funext j
  show (if j = i then a else f j.val) = if j.val = i.val then a else f j.val
  by_cases h : j = i
  · rw [if_pos h,if_pos (congrArg Fin.val h)]
  · rw [if_neg h,if_neg (fun e => h (Fin.ext e))]

/-- Every input that is off can be raised to the middle and then switched on. -/
theorem relay_up (s t : Fin (m+3) → Bool) (v : Fin (m+3)) (ok : Some s) (f : Flip v s t)
    (off : s v = false) : ∃ p q, (relay m).Legal p ∧ (relay m).Legal q ∧
      (inputs m).read p = s ∧ (inputs m).read q = t ∧ Slide ((inputs m).bar v) p q := by
  let c := if v.val = 0 then 1 else 2
  let R := rest m (lit s)
  have g : Good m R := rest_good _
  have hv := v.isLt
  have offs : lit s v.val = false := by rw [lit_fin]; exact off
  have last : carry (lit s) (m+1) = 2 → lit s (m+2) = true := by
    intro c
    obtain ⟨w,hw⟩ := ok
    rw [← lit_fin s] at hw
    by_cases k : w.val ≤ m+1
    · rw [carry_all _ _ c _ k] at hw; cases hw
    · have := w.isLt
      rwa [show w.val = m+2 by omega] at hw
  have good : ∀ a, c ≤ a+1 → a ≤ c → Good m (fun k => if k = place m v.val then a else R k) := by
    intro a lo hi
    by_cases z : v.val = 0
    · have hc : c = 1 := if_pos z
      by_cases one : a = 1
      · apply good_set g (by omega) (fun _ => one)
        · intro e _ _ _; omega
        · intro _ _ k; rw [z,place_zero] at k; exact absurd rfl k
        · intro e _ k; rw [z,place_zero] at k; omega
        · intro e _ k; rw [z,place_zero] at k; omega
      · have same : (fun k => if k = place m v.val then a else R k) = R := by
          funext k
          show (if k = place m v.val then a else R k) = R k
          split
          · next h =>
            rw [h,z,place_zero]
            show a = rest m (lit s) 0
            unfold rest
            rw [if_pos rfl,show lit s 0 = false by rw [← z]; exact offs]
            simp; omega
          · rfl
        rw [same]; exact g
    · have hc : c = 2 := if_neg z
      by_cases lst : v.val = m+2
      · have pl : place m v.val = 2*m+2 := by rw [lst]; exact place_last
        rw [pl]
        apply good_set g (by omega) (fun k => by omega)
        · intro e _ _ _; omega
        · intro _ k; omega
        · intro e _ k; omega
        · intro e he k
          have : e = m := by omega
          subst this
          intro h
          have h1 : rest e (lit s) (2*e+1) = 1 := h.1
          rw [rest_odd] at h1
          split at h1
          · omega
          · next x =>
            split at h1
            · next y =>
              have := last (by simp [carry,y,x])
              rw [lst] at offs
              rw [offs] at this; cases this
            · omega
      · obtain ⟨e,he⟩ : ∃ e, v.val = e+1 := ⟨v.val-1,by omega⟩
        have pl : place m v.val = 2*e+1 := by rw [he]; exact place_odd (by omega)
        rw [pl]
        apply good_set g (by omega) (fun k => by omega)
        · intro e _ _ _; omega
        · intro k; omega
        · intro f hf k
          have : f = e := by omega
          subst this
          intro h
          have h2 : rest m (lit s) (2*f+2) = 1 := h.2
          rw [rest_even] at h2
          split at h2
          · omega
          · rw [he] at offs
            simp only [carry,offs] at h2
            split at h2
            · cases h2
            · omega
        · intro f _ k; omega
  have read : ∀ a, c ≤ a+1 → a ≤ c →
      (inputs m).read (row m (fun k => if k = place m v.val then a else R k)) =
        fun w => if w = v then decide (a = c) else s w := by
    intro a _ _
    funext w
    show _ = if w = v then decide (a = c) else s w
    by_cases h : w = v
    · rw [if_pos h,Bool.eq_iff_iff,row_read,decide_eq_true_iff,h,if_pos rfl]
    · rw [if_neg h,← congrFun (rest_read s ok) w,Bool.eq_iff_iff,row_read,row_read,
        if_neg (fun e => h (Fin.ext (place_inj w.isLt v.isLt e)))]
  have cpos : 1 ≤ c := by show 1 ≤ if v.val = 0 then 1 else 2; split <;> omega
  refine ⟨_,_,good_row (good (c-1) (by omega) (by omega)),good_row (good c (by omega) (by omega)),
    ?_,?_,?_⟩
  · rw [read _ (by omega) (by omega)]
    funext w
    show (if w = v then decide (c-1 = c) else s w) = s w
    split
    · next h => rw [h,off,decide_eq_false_iff_not]; omega
    · rfl
  · rw [read _ (by omega) (by omega)]
    funext w
    show (if w = v then decide (c = c) else s w) = t w
    split
    · next h =>
      have := f.1
      rw [h]
      rw [off] at this
      cases k : t v with
      | false => exact absurd k this
      | true => simp
    · next h => exact (f.2 w h).symm
  · have e := fun a => (row_put (m := m) (f := R) ((inputs m).bar v) a).symm
    show Slide _ (row m fun k => if k = ((inputs m).bar v).val then c-1 else R k)
      (row m fun k => if k = ((inputs m).bar v).val then c else R k)
    rw [e,e]
    exact put_slide (by omega) _

/-- Every number from 0 to n-1, as a list. -/
def every (n : Nat) : List (Fin n) := (List.range n).pmap Fin.mk fun _ h => List.mem_range.mp h

theorem mem_every {n : Nat} (i : Fin n) : i ∈ every n :=
  List.mem_pmap.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

/-- An OR of m+3 inputs, realized exactly by 2m+3 bars whose only contacts are between pairs.
Exactly m bars are hidden. -/
theorem relay_exact (m : Nat) : Realizes (relay m) (inputs m) Some :=
  realizes (fun _ => relay_sound) relay_full
    (joined_of_stuck (every _) mem_every fun _ _ lp lq e sp sq => stuck_unique lp lq e sp sq)
    (exits_up fun s t v ok _ f off => relay_up s t v ok f off)

end

section

/-! ## Three bars are enough, and how long they must be -/

/-- The OR of three of the shared model. Bars x, y, z are 0, 1, 2. Bar x has two positions,
the others three. If x is down then y and z are off the bottom, and y and z are never both
in the middle. -/
def orThree : Machine (Fin 3) where
  top i := if i = 0 then 1 else 2
  ok i j a b := (i = 0 → a = 0 → 1 ≤ b) ∧ (i = 1 → j = 2 → ¬(a = 1 ∧ b = 1))

/-- On means at the top. -/
def tops : View (Fin 3) (Fin 3) where
  bar v := v
  on v a := decide (a = orThree.top v)
  apart _ _ h := h

theorem orThree_legal (p : Fin 3 → Nat) : orThree.Legal p ↔
    p 0 ≤ 1 ∧ p 1 ≤ 2 ∧ p 2 ≤ 2 ∧ (p 0 = 0 → 1 ≤ p 1 ∧ 1 ≤ p 2) ∧ ¬(p 1 = 1 ∧ p 2 = 1) := by
  constructor
  · intro h
    have a := h.low 0
    have b := h.low 1
    have c := h.low 2
    have xy := (h.fit 0 1 (by decide)).1 rfl
    have xz := (h.fit 0 2 (by decide)).1 rfl
    have yz := (h.fit 1 2 (by decide)).2 rfl rfl
    exact ⟨a,b,c,fun z => ⟨xy z,xz z⟩,yz⟩
  · intro ⟨a,b,c,x,yz⟩
    constructor
    · intro i
      match i with
      | 0 => exact a
      | 1 => exact b
      | 2 => exact c
    · intro i j ne
      match i, j with
      | 0, 0 => exact absurd rfl ne
      | 0, 1 => exact ⟨fun _ z => (x z).1,fun h => absurd h (by decide)⟩
      | 0, 2 => exact ⟨fun _ z => (x z).2,fun h => absurd h (by decide)⟩
      | 1, 2 => exact ⟨fun h => absurd h (by decide),fun _ _ => yz⟩
      | 1, 0 => exact ⟨fun h => absurd h (by decide),fun _ h => absurd h (by decide)⟩
      | 1, 1 => exact absurd rfl ne
      | 2, _ => exact ⟨fun h => absurd h (by decide),fun h => absurd h (by decide)⟩

def triple (a b c : Nat) : Fin 3 → Nat
  | 0 => a
  | 1 => b
  | 2 => c

theorem triple_put (a b c x : Nat) : put 0 x (triple a b c) = triple x b c ∧
    put 1 x (triple a b c) = triple a x c ∧ put 2 x (triple a b c) = triple a b x := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

theorem tops_read (p : Fin 3 → Nat) (s : Fin 3 → Bool) : tops.read p = s ↔
    (p 0 = 1 ↔ s 0 = true) ∧ (p 1 = 2 ↔ s 1 = true) ∧ (p 2 = 2 ↔ s 2 = true) := by
  have on : ∀ v, tops.read p v = true ↔ p v = orThree.top v := fun v => decide_eq_true_iff _
  constructor
  · intro h
    subst h
    exact ⟨(on 0).symm,(on 1).symm,(on 2).symm⟩
  · intro ⟨a,b,c⟩
    funext i
    rw [Bool.eq_iff_iff]
    match i with
    | 0 => exact (on 0).trans a
    | 1 => exact (on 1).trans b
    | 2 => exact (on 2).trans c

theorem some_three (s : Fin 3 → Bool) : Some s ↔ s 0 = true ∨ s 1 = true ∨ s 2 = true := by
  constructor
  · intro ⟨v,h⟩
    match v with
    | 0 => exact Or.inl h
    | 1 => exact Or.inr (Or.inl h)
    | 2 => exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

/-- The exactness of the three-bar gate, by cases and without the general chain. -/
theorem orThree_exact : Realizes orThree tops Some := by
  apply realizes
  · intro p lp
    have h := (orThree_legal p).mp lp
    have r := (tops_read p _).mp rfl
    rw [some_three]
    apply Classical.byContradiction
    intro none
    have a : p 0 ≠ 1 := fun e => none (Or.inl (r.1.mp e))
    have b : p 1 ≠ 2 := fun e => none (Or.inr (Or.inl (r.2.1.mp e)))
    have c : p 2 ≠ 2 := fun e => none (Or.inr (Or.inr (r.2.2.mp e)))
    omega
  · intro s ok
    rw [some_three] at ok
    refine ⟨triple (if s 0 then 1 else 0) (if s 1 then 2 else if s 0 then 0 else 1)
      (if s 2 then 2 else if s 0 then 0 else 1),?_,?_⟩
    · rw [orThree_legal]
      revert ok
      show _ → (if s 0 then 1 else 0) ≤ 1 ∧ (if s 1 then 2 else if s 0 then 0 else 1) ≤ 2 ∧
        (if s 2 then 2 else if s 0 then 0 else 1) ≤ 2 ∧ ((if s 0 then 1 else 0) = 0 →
        1 ≤ (if s 1 then 2 else if s 0 then 0 else 1) ∧
        1 ≤ (if s 2 then 2 else if s 0 then 0 else 1)) ∧
        ¬((if s 1 then 2 else if s 0 then 0 else 1) = 1 ∧
          (if s 2 then 2 else if s 0 then 0 else 1) = 1)
      cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
    · rw [tops_read]
      show ((if s 0 then 1 else 0) = 1 ↔ _) ∧ ((if s 1 then 2 else if s 0 then 0 else 1) = 2 ↔ _) ∧
        ((if s 2 then 2 else if s 0 then 0 else 1) = 2 ↔ _)
      cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
  · apply joined_of_stuck [0,1,2] (by decide)
    have low : ∀ p, orThree.Legal p → Stuck orThree tops p →
        (p 0 = 1 → p 1 ≠ 1 ∧ p 2 ≠ 1) := by
      intro p lp st x
      have h := (orThree_legal p).mp lp
      constructor
      · intro y
        refine st 1 (by omega) ?_ ?_
        · rw [orThree_legal,put_same,put_other (by decide),put_other (by decide)]; omega
        · rw [tops_read,put_same,put_other (by decide),put_other (by decide)]
          have r := (tops_read p _).mp rfl
          exact ⟨r.1,by rw [← r.2.1]; omega,r.2.2⟩
      · intro z
        refine st 2 (by omega) ?_ ?_
        · rw [orThree_legal,put_same,put_other (by decide),put_other (by decide)]; omega
        · rw [tops_read,put_same,put_other (by decide),put_other (by decide)]
          have r := (tops_read p _).mp rfl
          exact ⟨r.1,r.2.1,by rw [← r.2.2]; omega⟩
    intro p q lp lq e sp sq
    have hp := (orThree_legal p).mp lp
    have hq := (orThree_legal q).mp lq
    have r := (tops_read p _).mp e
    have r' := (tops_read q _).mp rfl
    have x := r.1.trans r'.1.symm
    have y := r.2.1.trans r'.2.1.symm
    have z := r.2.2.trans r'.2.2.symm
    have lo := low p lp sp
    have lo' := low q lq sq
    have x' : p 0 = q 0 := by omega
    have y' : p 1 = q 1 := by omega
    have z' : p 2 = q 2 := by omega
    funext i
    match i with
    | 0 => exact x'
    | 1 => exact y'
    | 2 => exact z'
  · apply exits_up
    intro s t v ok _ f off
    rw [some_three] at ok
    have ton : t v = true := by
      have := f.1
      rw [off] at this
      cases h : t v with
      | false => exact absurd h this
      | true => rfl
    have pose : ∀ a b c, orThree.Legal (triple a b c) ↔
        a ≤ 1 ∧ b ≤ 2 ∧ c ≤ 2 ∧ (a = 0 → 1 ≤ b ∧ 1 ≤ c) ∧ ¬(b = 1 ∧ c = 1) := fun a b c =>
      orThree_legal (triple a b c)
    have look : ∀ a b c s, tops.read (triple a b c) = s ↔
        (a = 1 ↔ s 0 = true) ∧ (b = 2 ↔ s 1 = true) ∧ (c = 2 ↔ s 2 = true) := fun a b c s =>
      tops_read (triple a b c) s
    match v with
    | 0 =>
      have h1 := f.2 1 (by decide)
      have h2 := f.2 2 (by decide)
      refine ⟨triple 0 (if s 1 then 2 else 1) (if s 2 then 2 else 1),
        triple 1 (if s 1 then 2 else 1) (if s 2 then 2 else 1),?_,?_,?_,?_,?_⟩
      · rw [pose]; revert ok; rw [off]; cases s 1 <;> cases s 2 <;> decide
      · rw [pose]; revert ok; rw [off]; cases s 1 <;> cases s 2 <;> decide
      · rw [look,off]; cases s 1 <;> cases s 2 <;> decide
      · rw [look,ton,h1,h2]; cases s 1 <;> cases s 2 <;> decide
      · rw [← (triple_put 0 _ _ 0).1,← (triple_put 0 _ _ 1).1]; exact put_slide (by decide) _
    | 1 =>
      have h0 := f.2 0 (by decide)
      have h2 := f.2 2 (by decide)
      refine ⟨triple (if s 0 then 1 else 0) 1 (if s 2 then 2 else 0),
        triple (if s 0 then 1 else 0) 2 (if s 2 then 2 else 0),?_,?_,?_,?_,?_⟩
      · rw [pose]; revert ok; rw [off]; cases s 0 <;> cases s 2 <;> decide
      · rw [pose]; revert ok; rw [off]; cases s 0 <;> cases s 2 <;> decide
      · rw [look,off]; cases s 0 <;> cases s 2 <;> decide
      · rw [look,ton,h0,h2]; cases s 0 <;> cases s 2 <;> decide
      · rw [← (triple_put _ 1 _ 1).2.1,← (triple_put _ 1 _ 2).2.1]
        exact put_slide (by decide) _
    | 2 =>
      have h0 := f.2 0 (by decide)
      have h1 := f.2 1 (by decide)
      refine ⟨triple (if s 0 then 1 else 0) (if s 1 then 2 else 0) 1,
        triple (if s 0 then 1 else 0) (if s 1 then 2 else 0) 2,?_,?_,?_,?_,?_⟩
      · rw [pose]; revert ok; rw [off]; cases s 0 <;> cases s 1 <;> decide
      · rw [pose]; revert ok; rw [off]; cases s 0 <;> cases s 1 <;> decide
      · rw [look,off]; cases s 0 <;> cases s 1 <;> decide
      · rw [look,ton,h0,h1]; cases s 0 <;> cases s 1 <;> decide
      · rw [← (triple_put _ _ 1 1).2.2,← (triple_put _ _ 1 2).2.2]
        exact put_slide (by decide) _

end

section

variable {I : Type u} {V : Type v} {M : Machine I} {d : View V I}
variable {p q r : I → Nat} {i : I} {s t : V → Bool} {A : (V → Bool) → Prop}

/-! ## What cannot be saved -/

/-- A straight bar cannot jump. Silent play from one position to another visits everything between. -/
theorem sweep (lp : M.Legal p) (h : Drift (M.play d) p q) (i : I) :
    ∀ c, (p i ≤ c ∧ c ≤ q i) ∨ (q i ≤ c ∧ c ≤ p i) →
      ∃ r, M.Legal r ∧ d.read r = d.read p ∧ r i = c := by
  induction h with
  | stop p => intro c hc; exact ⟨p,lp,rfl,by omega⟩
  | @step p q r a _ ih =>
    intro c hc
    obtain ⟨_,lq,⟨j,m⟩,e⟩ := a
    have near : q i = p i ∨ q i = p i + 1 ∨ p i = q i + 1 := by
      by_cases h : i = j
      · subst h; exact Or.inr m.one
      · exact Or.inl (m.rest i h)
    by_cases here : p i = c
    · exact ⟨p,lp,rfl,here⟩
    · obtain ⟨x,lx,hx,at'⟩ := ih lq c (by omega)
      exact ⟨x,lx,hx.trans e.symm,at'⟩

/-- A bar with at most two positions is fixed by its reading, once both readings occur. -/
theorem rigid {v : V} (two : M.top (d.bar v) ≤ 1) (lp : M.Legal p) (lq : M.Legal q)
    (lr : M.Legal r) (e : d.read p v = d.read q v) (ne : d.read r v ≠ d.read p v) :
    p (d.bar v) = q (d.bar v) := by
  have a := lp.low (d.bar v)
  have b := lq.low (d.bar v)
  have c := lr.low (d.bar v)
  have x : r (d.bar v) ≠ p (d.bar v) := by
    intro h; apply ne; show d.on v _ = d.on v _; rw [h]
  have y : r (d.bar v) ≠ q (d.bar v) := by
    intro h; apply ne; rw [e]; show d.on v _ = d.on v _; rw [h]
  omega

/-- The poses at both sides of a single change. The moving bar crosses by one, all others agree. -/
theorem Realizes.cross (h : Realizes M d A) {v : V} (as : A s) (at' : A t) (f : Flip v s t) :
    ∃ p q, M.Legal p ∧ M.Legal q ∧ d.read p = s ∧ d.read q = t ∧ Slide (d.bar v) p q := by
  obtain ⟨p,q,lp,lq,hp,hq,e⟩ := h.exits (l := v) ⟨as,at',f⟩
  exact ⟨p,q,lp,lq,hp,hq,e.2.2.1⟩

/-- **Length is needed.** Take three bars a, b, c with any pair rules and any division of each
track into off and on positions. If a and b have at most two positions then the machine is not
exactly the OR of three, however long c is. -/
theorem two_short_bars (M : Machine I) (d : View I I) (own : ∀ i, d.bar i = i) {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : ∀ i, i = a ∨ i = b ∨ i = c)
    (ta : M.top a ≤ 1) (tb : M.top b ≤ 1) : ¬ Realizes M d Some := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  intro h
  let set : Bool → Bool → Bool → I → Bool := fun x y z i =>
    if i = a then x else if i = b then y else z
  have sa : ∀ x y z, set x y z a = x := fun x y z => if_pos rfl
  have sb : ∀ x y z, set x y z b = y := fun x y z =>
    (if_neg (Ne.symm ab)).trans (if_pos rfl)
  have sc : ∀ x y z, set x y z c = z := fun x y z =>
    (if_neg (Ne.symm ac)).trans (if_neg (Ne.symm bc))
  have same : ∀ x y z (s : I → Bool), s a = x → s b = y → s c = z → s = set x y z := by
    intro x y z s ha hb hc
    funext i
    rcases all i with e | e | e <;> subst e
    · rw [sa]; exact ha
    · rw [sb]; exact hb
    · rw [sc]; exact hc
  have fa : ∀ y z, Flip a (set false y z) (set true y z) := by
    intro y z
    refine ⟨by rw [sa,sa]; decide,?_⟩
    intro w ne
    rcases all w with e | e | e
    · exact absurd e ne
    · rw [e,sb,sb]
    · rw [e,sc,sc]
  have fb : ∀ x z, Flip b (set x false z) (set x true z) := by
    intro x z
    refine ⟨by rw [sb,sb]; decide,?_⟩
    intro w ne
    rcases all w with e | e | e
    · rw [e,sa,sa]
    · exact absurd e ne
    · rw [e,sc,sc]
  have fc : ∀ x y, Flip c (set x y false) (set x y true) := by
    intro x y
    refine ⟨by rw [sc,sc]; decide,?_⟩
    intro w ne
    rcases all w with e | e | e
    · rw [e,sa,sa]
    · rw [e,sb,sb]
    · exact absurd e ne
  have Aa : ∀ y z, Some (set true y z) := fun y z => ⟨a,sa _ _ _⟩
  have Ab : ∀ x z, Some (set x true z) := fun x z => ⟨b,sb _ _ _⟩
  have Ac : ∀ x y, Some (set x y true) := fun x y => ⟨c,sc _ _ _⟩
  have rd : ∀ {p s} i, d.read p = s → d.on i (p i) = s i := by
    intro p s i e
    have := congrFun e i
    unfold View.read at this
    rwa [own] at this
  -- the crossings of bar c with a off and with b off
  obtain ⟨p1,q1,lp1,lq1,hp1,hq1,m1⟩ := h.cross (Ab false false) (Ab false true) (fc false true)
  obtain ⟨p2,q2,lp2,lq2,hp2,hq2,m2⟩ := h.cross (Aa false false) (Aa false true) (fc true false)
  -- connections through both on
  obtain ⟨p3,q3,lp3,lq3,hp3,hq3,m3⟩ := h.cross (Ab false false) (Ab true false) (fa true false)
  obtain ⟨p4,q4,lp4,lq4,hp4,hq4,m4⟩ := h.cross (Aa false false) (Aa true false) (fb true false)
  obtain ⟨p5,q5,lp5,lq5,hp5,hq5,m5⟩ := h.cross (Ab false true) (Ab true true) (fa true true)
  obtain ⟨p6,q6,lp6,lq6,hp6,hq6,m6⟩ := h.cross (Aa false true) (Aa true true) (fb true true)
  rw [own] at m1 m2 m3 m4 m5 m6
  have e3 := m3.rest c (Ne.symm ac)
  have e4 := m4.rest c (Ne.symm bc)
  have e5 := m5.rest c (Ne.symm ac)
  have e6 := m6.rest c (Ne.symm bc)
  -- bar c keeps its reading along silent play
  have keep : ∀ {p q : I → Nat} {s z}, M.Legal p → M.Legal q → d.read p = s → d.read q = s →
      s c = z → ∀ k, (p c ≤ k ∧ k ≤ q c) ∨ (q c ≤ k ∧ k ≤ p c) → d.on c k = z := by
    intro p q s z lp lq hp hq hz k hk
    obtain ⟨r,_,hr,at'⟩ := sweep lp (h.joined lp lq (hp.trans hq.symm)) c k hk
    rw [← at',rd c (hr.trans hp)]; exact hz
  have offs : ∀ k, (p1 c ≤ k ∧ k ≤ p2 c) ∨ (p2 c ≤ k ∧ k ≤ p1 c) → d.on c k = false := by
    intro k hk
    have x := keep lp1 lp3 hp1 hp3 (sc _ _ _) k
    have y := keep lq3 lq4 hq3 hq4 (sc _ _ _) k
    have z := keep lp4 lp2 hp4 hp2 (sc _ _ _) k
    by_cases h1 : (p1 c ≤ k ∧ k ≤ p3 c) ∨ (p3 c ≤ k ∧ k ≤ p1 c)
    · exact x h1
    by_cases h2 : (q3 c ≤ k ∧ k ≤ q4 c) ∨ (q4 c ≤ k ∧ k ≤ q3 c)
    · exact y h2
    · exact z (by omega)
  have ons : ∀ k, (q1 c ≤ k ∧ k ≤ q2 c) ∨ (q2 c ≤ k ∧ k ≤ q1 c) → d.on c k = true := by
    intro k hk
    have x := keep lq1 lp5 hq1 hp5 (sc _ _ _) k
    have y := keep lq5 lq6 hq5 hq6 (sc _ _ _) k
    have z := keep lp6 lq2 hp6 hq2 (sc _ _ _) k
    by_cases h1 : (q1 c ≤ k ∧ k ≤ p5 c) ∨ (p5 c ≤ k ∧ k ≤ q1 c)
    · exact x h1
    by_cases h2 : (q5 c ≤ k ∧ k ≤ q6 c) ∨ (q6 c ≤ k ∧ k ≤ q5 c)
    · exact y h2
    · exact z (by omega)
  -- the two crossings would happen at the same place
  have meet : p1 c = p2 c := by
    apply Classical.byContradiction
    intro ne
    have clash : ∀ k, d.on c k = false → d.on c k = true → False := by
      intro k a b; rw [a] at b; cases b
    have o1 := m1.one
    have o2 := m2.one
    by_cases u : (p1 c ≤ q1 c ∧ q1 c ≤ p2 c) ∨ (p2 c ≤ q1 c ∧ q1 c ≤ p1 c)
    · exact clash _ (offs _ u) (ons _ (by omega))
    by_cases u : (p1 c ≤ q2 c ∧ q2 c ≤ p2 c) ∨ (p2 c ≤ q2 c ∧ q2 c ≤ p1 c)
    · exact clash _ (offs _ u) (ons _ (by omega))
    · exact clash (p1 c) (offs _ (by omega)) (ons _ (by omega))
  -- so all three can be off together
  obtain ⟨p7,lp7,hp7⟩ := h.full (Ac false false)
  have pin : ∀ {p q r : I → Nat} (i : I), M.top i ≤ 1 → M.Legal p → M.Legal q → M.Legal r →
      d.on i (p i) = false → d.on i (q i) = false → d.on i (r i) = true → p i = q i := by
    intro p q r i two lp lq lr a b c
    have h := rigid (d := d) (v := i) (by rw [own]; exact two) lp lq lr
      (by unfold View.read; rw [own,a,b]) (by unfold View.read; rw [own,a,c]; decide)
    rwa [own] at h
  have ea : p1 a = p7 a := pin a ta lp1 lp7 lq3 (by rw [rd a hp1]; exact sa _ _ _)
    (by rw [rd a hp7]; exact sa _ _ _) (by rw [rd a hq3]; exact sa _ _ _)
  have eb : p2 b = p7 b := pin b tb lp2 lp7 lq4 (by rw [rd b hp2]; exact sb _ _ _)
    (by rw [rd b hp7]; exact sb _ _ _) (by rw [rd b hq4]; exact sb _ _ _)
  let z : I → Nat := fun i => if i = a then p1 a else if i = b then p2 b else p1 c
  have za : z a = p1 a := if_pos rfl
  have zb : z b = p2 b := (if_neg (Ne.symm ab)).trans (if_pos rfl)
  have zc : z c = p1 c := (if_neg (Ne.symm ac)).trans (if_neg (Ne.symm bc))
  have lz : M.Legal z := by
    constructor
    · intro i
      rcases all i with e | e | e <;> subst e
      · rw [za]; exact lp1.low _
      · rw [zb]; exact lp2.low _
      · rw [zc]; exact lp1.low _
    · intro i j ne
      rcases all i with e | e | e <;> subst e <;> rcases all j with e | e | e <;> subst e
      · exact absurd rfl ne
      · rw [za,zb,ea,eb]; exact lp7.fit _ _ ne
      · rw [za,zc]; exact lp1.fit _ _ ne
      · rw [za,zb,ea,eb]; exact lp7.fit _ _ ne
      · exact absurd rfl ne
      · rw [zb,zc,meet]; exact lp2.fit _ _ ne
      · rw [za,zc]; exact lp1.fit _ _ ne
      · rw [zb,zc,meet]; exact lp2.fit _ _ ne
      · exact absurd rfl ne
  obtain ⟨v,hv⟩ := h.sound lz
  have hv : d.on v (z v) = true := by
    have : d.on v (z (d.bar v)) = true := hv
    rwa [own] at this
  rcases all v with e | e | e <;> subst e
  · rw [za,rd _ hp1,sa] at hv; cases hv
  · rw [zb,rd _ hp2,sb] at hv; cases hv
  · rw [zc,rd _ hp1,sc] at hv; cases hv

/-- No machine of three bars with two short ones is the OR of three. -/
theorem three_bars_need_length (M : Machine (Fin 3)) (on : Fin 3 → Nat → Bool) {a b : Fin 3}
    (ne : a ≠ b) (ta : M.top a ≤ 1) (tb : M.top b ≤ 1) :
    ¬ Realizes M ⟨id,on,fun _ _ h => h⟩ Some := by
  have third : ∀ a b : Fin 3, a ≠ b → a ≠ 0-(a+b) ∧ b ≠ 0-(a+b) ∧
      ∀ i, i = a ∨ i = b ∨ i = 0-(a+b) := by decide
  obtain ⟨ac,bc,all⟩ := third a b ne
  exact two_short_bars M _ (fun _ => rfl) ne ac bc all ta tb

end

section

variable {V : Type v} {M : Machine (Option V)} {on : V → Nat → Bool}
variable {p q r : Option V → Nat} {s t : V → Bool}

/-- The inputs are the bars `some v`. The single further bar `none` is hidden. -/
def beside (on : V → Nat → Bool) : View V (Option V) where
  bar := some
  on := on
  apart _ _ h := Option.some.inj h

/-- Between two poses that show one input each, the hidden bar passes every position
with all other inputs off. -/
theorem one_bar_span [DecidableEq V] (h : Realizes M (beside on) Some) {i j : V} (ij : i ≠ j)
    (lp : M.Legal p) (lq : M.Legal q)
    (hp : (beside on).read p = fun w => decide (w = i))
    (hq : (beside on).read q = fun w => decide (w = j)) :
    ∀ c, (p none ≤ c ∧ c ≤ q none) ∨ (q none ≤ c ∧ c ≤ p none) →
      ∃ r, M.Legal r ∧ r none = c ∧ ∀ w, w ≠ i → w ≠ j → (beside on).read r w = false := by
  have both : Some (fun w => decide (w = i ∨ w = j)) := ⟨i,by simp⟩
  have f1 : Flip j (fun w => decide (w = i)) (fun w => decide (w = i ∨ w = j)) := by
    refine ⟨by simp [Ne.symm ij],?_⟩
    intro w ne; simp [ne]
  have f2 : Flip i (fun w => decide (w = j)) (fun w => decide (w = i ∨ w = j)) := by
    refine ⟨by simp [ij],?_⟩
    intro w ne; simp [ne]
  obtain ⟨a,b,la,lb,ha,hb,m1⟩ := h.cross ⟨i,by simp⟩ both f1
  obtain ⟨a',b',la',lb',ha',hb',m2⟩ := h.cross ⟨j,by simp⟩ both f2
  have e1 : b none = a none := m1.rest none (fun e => nomatch e)
  have e2 : b' none = a' none := m2.rest none (fun e => nomatch e)
  have part : ∀ {x y : Option V → Nat} {s}, M.Legal x → M.Legal y → (beside on).read x = s →
      (beside on).read y = s → (∀ w, w ≠ i → w ≠ j → s w = false) →
      ∀ c, (x none ≤ c ∧ c ≤ y none) ∨ (y none ≤ c ∧ c ≤ x none) →
      ∃ r, M.Legal r ∧ r none = c ∧ ∀ w, w ≠ i → w ≠ j → (beside on).read r w = false := by
    intro x y s lx ly hx hy off c hc
    obtain ⟨r,lr,hr,e⟩ := sweep lx (h.joined lx ly (hx.trans hy.symm)) none c hc
    exact ⟨r,lr,e,fun w a b => by rw [hr,hx]; exact off w a b⟩
  intro c hc
  by_cases h1 : (p none ≤ c ∧ c ≤ a none) ∨ (a none ≤ c ∧ c ≤ p none)
  · exact part lp la hp ha (fun w a _ => by simp [a]) c h1
  by_cases h2 : (b none ≤ c ∧ c ≤ b' none) ∨ (b' none ≤ c ∧ c ≤ b none)
  · exact part lb lb' hb hb' (fun w a b => by simp [a,b]) c h2
  · exact part la' lq ha' hq (fun w _ b => by simp [b]) c (by omega)

/-- **One hidden bar is never enough.** Three or more inputs with two positions each and one
hidden straight bar of any length do not give the OR of the inputs, for any pair rules. -/
theorem one_hidden_bar (M : Machine (Option V)) (on : V → Nat → Bool)
    (two : ∀ v, M.top (some v) ≤ 1) {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ Realizes M (beside on) Some := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  intro h
  have lone : ∀ v, ∃ p, M.Legal p ∧ (beside on).read p = fun w => decide (w = v) :=
    fun v => h.full ⟨v,by simp⟩
  have pin : ∀ {p q} v, M.Legal p → M.Legal q → (beside on).read p v = false →
      (beside on).read q v = false → p (some v) = q (some v) := by
    intro p q v lp lq a b
    obtain ⟨r,lr,hr⟩ := lone v
    exact rigid (d := beside on) (v := v) (two v) lp lq lr (a.trans b.symm) (by rw [hr,a]; simp)
  -- one of the three lone poses has its hidden bar between the other two
  have case : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → ∀ pa pb pc : Option V → Nat,
      M.Legal pa → M.Legal pb → M.Legal pc →
      (beside on).read pa = (fun w => decide (w = a)) →
      (beside on).read pb = (fun w => decide (w = b)) →
      (beside on).read pc = (fun w => decide (w = c)) →
      (pb none ≤ pa none ∧ pa none ≤ pc none) ∨ (pc none ≤ pa none ∧ pa none ≤ pb none) →
      False := by
    intro a b c ab ac bc pa pb pc la lb lc ha hb hc mid
    obtain ⟨x,lx,hx,ox⟩ := one_bar_span h bc lb lc hb hc _ mid
    have xa := ox a ab ac
    let z : Option V → Nat := fun o => match o with
      | none => pa none
      | some v => if v = a then x (some a) else pa (some v)
    have off : ∀ {q : Option V → Nat} v, M.Legal q → (beside on).read q v = false →
        z (some v) = q (some v) := by
      intro q v lq hq
      show (if v = a then x (some a) else pa (some v)) = _
      split
      · next e => subst e; exact pin v lx lq xa hq
      · next e => exact pin v la lq (by rw [ha]; simp [e]) hq
    have pairs : ∀ v w, v ≠ w → ∃ q, M.Legal q ∧ (beside on).read q v = false ∧
        (beside on).read q w = false := by
      intro v w _
      by_cases h1 : a ≠ v ∧ a ≠ w
      · exact ⟨pa,la,by rw [ha]; simp [Ne.symm h1.1],by rw [ha]; simp [Ne.symm h1.2]⟩
      by_cases h2 : b ≠ v ∧ b ≠ w
      · exact ⟨pb,lb,by rw [hb]; simp [Ne.symm h2.1],by rw [hb]; simp [Ne.symm h2.2]⟩
      · refine ⟨pc,lc,?_,?_⟩
        · rw [hc]
          have : v ≠ c := by
            intro e; subst e
            have h1 : a = w := Classical.byContradiction fun n => h1 ⟨ac,n⟩
            have h2 : b = w := Classical.byContradiction fun n => h2 ⟨bc,n⟩
            exact ab (h1.trans h2.symm)
          simp [this]
        · rw [hc]
          have : w ≠ c := by
            intro e; subst e
            have h1 : a = v := Classical.byContradiction fun n => h1 ⟨n,ac⟩
            have h2 : b = v := Classical.byContradiction fun n => h2 ⟨n,bc⟩
            exact ab (h1.trans h2.symm)
          simp [this]
    have withHidden : ∀ v, ∃ q, M.Legal q ∧ (beside on).read q v = false ∧ q none = pa none := by
      intro v
      by_cases e : v = a
      · subst e; exact ⟨x,lx,xa,hx⟩
      · exact ⟨pa,la,by rw [ha]; simp [e],rfl⟩
    have lz : M.Legal z := by
      constructor
      · intro o
        cases o with
        | none => exact la.low none
        | some v =>
          obtain ⟨q,lq,hq,_⟩ := withHidden v
          rw [off v lq hq]; exact lq.low _
      · intro o o' ne
        cases o with
        | none => cases o' with
          | none => exact absurd rfl ne
          | some v =>
            obtain ⟨q,lq,hq,e⟩ := withHidden v
            rw [off v lq hq]
            show M.ok none (some v) (pa none) _
            rw [← e]; exact lq.fit _ _ ne
        | some v => cases o' with
          | none =>
            obtain ⟨q,lq,hq,e⟩ := withHidden v
            rw [off v lq hq]
            show M.ok (some v) none _ (pa none)
            rw [← e]; exact lq.fit _ _ ne
          | some w =>
            obtain ⟨q,lq,hv,hw⟩ := pairs v w (fun e => ne (congrArg some e))
            rw [off v lq hv,off w lq hw]; exact lq.fit _ _ ne
    obtain ⟨v,hv⟩ := h.sound lz
    obtain ⟨q,lq,hq,_⟩ := withHidden v
    have : (beside on).read z v = (beside on).read q v := by
      show on v (z (some v)) = on v (q (some v))
      rw [off v lq hq]
    have hv : (beside on).read z v = true := hv
    rw [this,hq] at hv; cases hv
  obtain ⟨a,la,ha⟩ := lone i
  obtain ⟨b,lb,hb⟩ := lone j
  obtain ⟨c,lc,hc⟩ := lone k
  by_cases h1 : (b none ≤ a none ∧ a none ≤ c none) ∨ (c none ≤ a none ∧ a none ≤ b none)
  · exact case i j k ij ik jk a b c la lb lc ha hb hc h1
  by_cases h2 : (a none ≤ b none ∧ b none ≤ c none) ∨ (c none ≤ b none ∧ b none ≤ a none)
  · exact case j i k (Ne.symm ij) jk ik b a c lb la lc hb ha hc h2
  · exact case k i j (Ne.symm ik) (Ne.symm jk) ij c a b lc la lb hc ha hb (by omega)

end

end PairGates
