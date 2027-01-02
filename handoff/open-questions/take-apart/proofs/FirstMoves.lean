-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion
import OneKey

/-!
Which groups of parts can move first?

Parts are solids made of unit cubes that slide by whole cubes and never turn. In a fixed arrangement
`p` pushes `q` if a cube of `p` has a cube of `q` right in front of it.

* `step_iff`: a group can step exactly when no arrow leaves it. So the groups that can step one way
  along an axis are closed under union and intersection, and those that can step the other way are
  the complements.
* `families`, `any_three`: nothing else is forced. Any three such families, one for each axis, belong
  to connected solids without a frame.
* `exactly_one_group`, `three_splits`, `every_pair`: for all `0 < k < n` there are `n` solids in which
  only one group of `k` parts can slide away from the rest. Four solids can come apart in
  every way into two pairs while no single part can move.
* `two_layers`, `three_layers_needed`: five connected solids in two layers, or in the plane, cannot all
  touch each other, so some orders need three layers.

Known: the blocking graph of Wilson and Latombe is the law for one direction. No earlier result was
found for which three orders occur. Not covered: what happens after the first step, turning, strength.
-/

namespace FirstMoves

open GridMotion GridMotion.Line

variable {P A T : Type}

/-! ### The law of the first step -/

open Classical in
/-- The arrangement `g` after the group `S` has moved by `e` cells along the axis `a`. -/
noncomputable def moved (g : P → A → Int) (S : P → Prop) (a : A) (e : Int) : P → A → Int :=
  fun p b => if S p ∧ b = a then g p b + e else g p b

/-- The group `S` can move by `e` cells along the axis `a`. Afterwards no two parts share a cell. -/
def CanStep (shape : P → (A → Int) → Prop) (g : P → A → Int) (a : A) (e : Int) (S : P → Prop) :
    Prop :=
  Legal (solids shape) (moved g S a e)

/-- `p` pushes `q`. A cube of `p` has a cube of `q` as its next neighbour in the direction `e` of
the axis `a`. -/
def Pushes (shape : P → (A → Int) → Prop) (g : P → A → Int) (a : A) (e : Int) (p q : P) : Prop :=
  p ≠ q ∧ ∃ c d, shape p c ∧ shape q d ∧ g q a + d a = g p a + c a + e ∧
    ∀ b, b ≠ a → g q b + d b = g p b + c b

theorem Pushes.back {shape : P → (A → Int) → Prop} {g : P → A → Int} {a : A} {e : Int} {p q : P}
    (h : Pushes shape g a e p q) : Pushes shape g a (-e) q p := by
  obtain ⟨ne, c, d, hc, hd, i, j⟩ := h
  exact ⟨ne.symm, d, c, hd, hc, by omega, fun b hb => (j b hb).symm⟩

/-- **The law.** A group can step exactly when no arrow leaves it. -/
theorem step_iff {shape : P → (A → Int) → Prop} {g : P → A → Int} (ok : Legal (solids shape) g)
    {a : A} {e : Int} {S : P → Prop} :
    CanStep shape g a e S ↔ ∀ p q, Pushes shape g a e p q → S p → S q := by
  have at_ : ∀ p, S p → moved g S a e p a = g p a + e := fun p s => if_pos ⟨s, rfl⟩
  have stay : ∀ p, ¬ S p → moved g S a e p = g p := fun p s => funext fun b =>
    if_neg fun c => s c.1
  have side : ∀ p b, b ≠ a → moved g S a e p b = g p b := fun p b hb => if_neg fun c => hb c.2
  unfold CanStep
  rw [legal_whole]
  rw [legal_whole] at ok
  constructor
  · rintro new p q ⟨ne, c, d, hc, hd, i, j⟩ sp
    refine Classical.byContradiction fun sq => new p q c d ne hc hd fun b => ?_
    by_cases hb : b = a
    · rw [hb, at_ p sp, stay q sq]
      omega
    · rw [side p b hb, side q b hb]
      exact (j b hb).symm
  · intro closed p q c d ne hc hd same
    have here := same a
    have else_ : ∀ b, b ≠ a → g p b + c b = g q b + d b := fun b hb => by
      have := same b
      rwa [side p b hb, side q b hb] at this
    have clash : g p a + c a = g q a + d a → False := fun h => ok p q c d ne hc hd fun b => by
      by_cases hb : b = a
      · rw [hb]
        exact h
      · exact else_ b hb
    by_cases sp : S p <;> by_cases sq : S q
    · rw [at_ p sp, at_ q sq] at here
      exact clash (by omega)
    · rw [at_ p sp, stay q sq] at here
      exact sq (closed p q ⟨ne, c, d, hc, hd, by omega, fun b hb => (else_ b hb).symm⟩ sp)
    · rw [stay p sp, at_ q sq] at here
      exact sp (closed q p ⟨ne.symm, d, c, hd, hc, by omega, else_⟩ sq)
    · rw [stay p sp, stay q sq] at here
      exact clash here

section Law

variable {shape : P → (A → Int) → Prop} {g : P → A → Int} {a : A} {e : Int} {S S' : P → Prop}

/-- Two groups that can step can also step together. -/
theorem step_union (ok : Legal (solids shape) g) (h : CanStep shape g a e S)
    (h' : CanStep shape g a e S') : CanStep shape g a e fun p => S p ∨ S' p := by
  rw [step_iff ok] at *
  exact fun p q r => Or.imp (h p q r) (h' p q r)

/-- The parts that two such groups share can step without the others. -/
theorem step_inter (ok : Legal (solids shape) g) (h : CanStep shape g a e S)
    (h' : CanStep shape g a e S') : CanStep shape g a e fun p => S p ∧ S' p := by
  rw [step_iff ok] at *
  exact fun p q r s => ⟨h p q r s.1, h' p q r s.2⟩

/-- A group can step one way exactly when all the other parts can step the other way. -/
theorem step_rest (ok : Legal (solids shape) g) :
    CanStep shape g a (-e) S ↔ CanStep shape g a e fun p => ¬ S p := by
  rw [step_iff ok, step_iff ok]
  constructor
  · intro h p q r np sq
    exact np (h q p r.back sq)
  · intro h p q r sp
    refine Classical.byContradiction fun nq => h q p ?_ nq sp
    have := r.back
    rwa [Int.neg_neg] at this

theorem step_none (ok : Legal (solids shape) g) : CanStep shape g a e fun _ => False :=
  (step_iff ok).2 fun _ _ _ h => h

theorem step_all (ok : Legal (solids shape) g) : CanStep shape g a e fun _ => True :=
  (step_iff ok).2 fun _ _ _ h => h

end Law

/-- `p` carries `q`. Every group with `p` that steps forward along the axis `a` contains `q`. -/
def Carries (shape : P → (A → Int) → Prop) (g : P → A → Int) (a : A) (p q : P) : Prop :=
  ∀ S, CanStep shape g a 1 S → S p → S q

theorem carries_self (shape : P → (A → Int) → Prop) (g : P → A → Int) (a : A) (p : P) :
    Carries shape g a p p := fun _ _ h => h

theorem Carries.trans {shape : P → (A → Int) → Prop} {g : P → A → Int} {a : A} {p q r : P}
    (h : Carries shape g a p q) (h' : Carries shape g a q r) : Carries shape g a p r :=
  fun S s sp => h' S s (h S s sp)

/-- **One order for every axis.** The groups that can step forward along an axis are the ones that
contain with every part also the parts that it carries. The groups that can step back contain with
every part also the parts that carry it. So three orders say everything about the first step. -/
theorem order_rules {shape : P → (A → Int) → Prop} {g : P → A → Int} (ok : Legal (solids shape) g)
    (a : A) (S : P → Prop) :
    (CanStep shape g a 1 S ↔ ∀ p q, Carries shape g a p q → S p → S q) ∧
      (CanStep shape g a (-1) S ↔ ∀ p q, Carries shape g a p q → S q → S p) := by
  have one : ∀ S, CanStep shape g a 1 S ↔ ∀ p q, Carries shape g a p q → S p → S q := by
    intro S
    refine ⟨fun h p q c => c S h, fun h => (step_iff ok).2 fun p q r => h p q fun U u => ?_⟩
    exact (step_iff ok).1 u p q r
  refine ⟨one S, ?_⟩
  rw [step_rest ok, one]
  exact ⟨fun h p q c sq => Classical.byContradiction fun np => h p q c np sq,
    fun h p q c np sq => np (h p q c sq)⟩

/-- If `p` carries `q` and nothing stands between them in this order, then `p` touches `q`. -/
theorem next_pushes {shape : P → (A → Int) → Prop} {g : P → A → Int} (ok : Legal (solids shape) g)
    {a : A} {p q : P} (ne : p ≠ q) (h : Carries shape g a p q)
    (next : ∀ r, Carries shape g a p r → Carries shape g a r q → r = p ∨ r = q) :
    Pushes shape g a 1 p q := by
  refine Classical.byContradiction fun no => ?_
  have s : CanStep shape g a 1 fun r => r = p ∨ (Carries shape g a p r ∧ ¬ Carries shape g a r q) := by
    rw [step_iff ok]
    intro r s push h
    have rs : Carries shape g a r s := fun U u => (step_iff ok).1 u r s push
    rcases h with rfl | ⟨pr, rq⟩
    · by_cases sq : Carries shape g a s q
      · rcases next s rs sq with e | e
        · exact .inl e
        · exact absurd (e ▸ push) no
      · exact .inr ⟨rs, sq⟩
    · exact .inr ⟨pr.trans rs, fun sq => rq (rs.trans sq)⟩
  rcases h _ s (.inl rfl) with e | e
  · exact ne e.symm
  · exact e.2 (carries_self shape g a q)

/-- Two groups that can step along the same axis, in the same or in opposite directions, and that
share a part but are not equal. Then a smaller group inside one of them can step along this axis.
So the smallest groups of one axis never overlap. -/
theorem smaller_group {shape : P → (A → Int) → Prop} {g : P → A → Int}
    (ok : Legal (solids shape) g) {a : A} {e e' : Int} (same : e' = e ∨ e' = -e) {S S' : P → Prop}
    (h : CanStep shape g a e S) (h' : CanStep shape g a e' S') (share : ∃ p, S p ∧ S' p)
    (differ : ∃ p, ¬ (S p ↔ S' p)) :
    ∃ U f, (f = e ∨ f = -e) ∧ CanStep shape g a f U ∧ (∃ p, U p) ∧
      (((∀ p, U p → S p) ∧ ∃ p, S p ∧ ¬ U p) ∨ ((∀ p, U p → S' p) ∧ ∃ p, S' p ∧ ¬ U p)) := by
  obtain ⟨p, sp, sp'⟩ := share
  obtain ⟨q, d⟩ := differ
  rcases same with rfl | rfl
  · refine ⟨_, e', .inl rfl, step_inter ok h h', ⟨p, sp, sp'⟩, ?_⟩
    by_cases sq : S q
    · exact .inl ⟨fun _ h => h.1, q, sq, fun u => d ⟨fun _ => u.2, fun _ => u.1⟩⟩
    · refine .inr ⟨fun _ h => h.2, q, ?_, fun u => sq u.1⟩
      exact Classical.byContradiction fun nq => d ⟨fun s => absurd s sq, fun s => absurd s nq⟩
  · by_cases sq : S q
    · refine ⟨_, e, .inl rfl, step_inter ok h ((step_rest ok).1 h'), ⟨q, sq, fun u => ?_⟩, ?_⟩
      · exact d ⟨fun _ => u, fun _ => sq⟩
      · exact .inl ⟨fun _ h => h.1, p, sp, fun u => u.2 sp'⟩
    · have hh : CanStep shape g a (-e) fun p => ¬ S p := by
        rw [step_rest ok]
        have t : (fun p => ¬ ¬ S p) = S := funext fun p => propext Classical.not_not
        rwa [t]
      refine ⟨_, -e, .inr rfl, step_inter ok h' hh, ⟨q, ?_, sq⟩, ?_⟩
      · exact Classical.byContradiction fun nq => d ⟨fun s => absurd s sq, fun s => absurd s nq⟩
      · exact .inr ⟨fun _ h => h.1, p, sp', fun u => u.2 sp⟩

/-! ### Two hands are enough -/

theorem moved_step {g : P → A → Int} {M S : P → Prop} {a : A} {e : Int} (unit : e = 1 ∨ e = -1)
    (some : ∃ p, S p) (mov : ∀ p, S p → M p) : Step M g (moved g S a e) :=
  ⟨S, a, e, unit, some, mov, fun _ s => if_pos ⟨s, rfl⟩, fun _ _ h => if_neg fun c => h c.1 c.2⟩

/-- A group can step exactly when it can slide by one cell without a break. -/
theorem step_iff_slides [Line T] {shape : P → (A → Int) → Prop} {g : P → A → Int}
    (ok : Legal (solids shape) g) {a : A} {e : Int} (unit : e = 1 ∨ e = -1) {S : P → Prop} :
    CanStep shape g a e S ↔
      ∀ t : T, Between e t → Legal (solids shape) (slide g S a t) := by
  have go : ∀ p, S p → moved g S a e p a = g p a + e := fun p s => if_pos ⟨s, rfl⟩
  have rest : ∀ p y, (S p → y ≠ a) → moved g S a e p y = g p y := fun p y h =>
    if_neg fun c => h c.1 c.2
  constructor
  · intro h t on D hD
    by_cases some : ∃ p, S p
    · obtain ⟨b, hb, u, v⟩ :=
        step_joint (moved_step (M := fun _ => True) unit some fun _ _ => trivial) ok h D hD
      exact ⟨b, hb, slide_holds go rest u v on⟩
    · have same : slide g S a t = marks g := by
        funext p y
        exact if_neg fun c => some ⟨p, c.1⟩
      obtain ⟨b, hb, u⟩ := ok D hD
      exact ⟨b, hb, by rw [same]; exact u.marks⟩
  · intro h
    have on : Between e (mark e : T) := by
      have le_self : ∀ t : T, le t t := fun t => by
        have := shift_le t (Int.le_refl 0)
        rwa [shift_zero] at this
      rcases unit with rfl | rfl
      · refine .inl ⟨?_, le_self _⟩
        have := shift_le (zero : T) (by omega : (0 : Int) ≤ 1)
        rwa [shift_zero] at this
      · refine .inr ⟨le_self _, ?_⟩
        have := shift_le (zero : T) (by omega : (-1 : Int) ≤ 0)
        rwa [shift_zero] at this
    have l := (h _ on).whole
    rwa [slide_end go rest, wholes_marks] at l

open Classical in
/-- If no group can step without the others, then every walk moves all parts as one body. -/
theorem one_body {shape : P → (A → Int) → Prop} {M : P → Prop} {g : P → A → Int}
    (stuck : ∀ S a e, (e = 1 ∨ e = -1) → (∃ p, S p) → (∃ q, ¬ S q) → (∀ p, S p → M p) →
      ¬ CanStep shape g a e S) (c : A → Int) {h : P → A → Int} {k : Nat}
    (walk : Walk (solids shape) (Step M) (fun p x => g p x + c x) k h) :
    ∃ c' : A → Int, h = fun p x => g p x + c' x := by
  induction walk with
  | stay _ => exact ⟨c, rfl⟩
  | @step _ u v _ s ok ih =>
    obtain ⟨c', rfl⟩ := ih
    obtain ⟨S, a, e, unit, some, mov, go, rest⟩ := s
    by_cases out : ∃ q, ¬ S q
    · refine absurd ?_ (stuck S a e unit some out mov)
      have form : ∀ p x, v p x = moved g S a e p x + c' x := by
        intro p x
        unfold moved
        by_cases i : S p ∧ x = a
        · rw [if_pos i, i.2, go p i.1]
          show g p a + c' a + e = g p a + e + c' a
          omega
        · rw [if_neg i]
          exact rest p x fun s ex => i ⟨s, ex⟩
      unfold CanStep
      rw [legal_whole] at ok ⊢
      intro p q c d ne hc hd same
      refine ok p q c d ne hc hd fun x => ?_
      have := same x
      rw [form, form]
      omega
    · refine ⟨fun x => if x = a then c' x + e else c' x, ?_⟩
      funext p x
      have sp : S p := Classical.byContradiction fun n => out ⟨p, n⟩
      by_cases ex : x = a
      · rw [ex, go p sp]
        simp only [if_true]
        omega
      · rw [rest p x fun _ => ex]
        simp only [if_neg ex]

open Classical in
/-- How many whole cells `t` is ahead of `o`, rounded down. -/
noncomputable def count [Line T] (o t : T) : Int :=
  if le (shift o (whole t - whole o)) t then whole t - whole o else whole t - whole o - 1

theorem count_self [Line T] {o : T} (self : le o o) : count o o = 0 := by
  unfold count
  rw [Int.sub_self, shift_zero, if_pos self]

theorem count_mono [Line T] (o : T) {s t : T} (h : le s t) : count o s ≤ count o t := by
  have m := whole_mono h
  unfold count
  by_cases eq : whole s = whole t
  · rw [eq]
    by_cases i : le (shift o (whole t - whole o)) s
    · rw [if_pos i, if_pos (le_trans i h)]
      exact Int.le_refl _
    · rw [if_neg i]
      split <;> omega
  · split <;> split <;> omega

theorem count_shift [Line T] (o t : T) (n : Int) : count o (shift t n) = count o t + n := by
  have e : whole (shift t n) - whole o = (whole t - whole o) + n := by
    rw [whole_shift]
    omega
  have i : le (shift o (whole (shift t n) - whole o)) (shift t n) ↔
      le (shift o (whole t - whole o)) t := by
    rw [e, shift_le_shift, Int.add_sub_cancel]
  unfold count
  by_cases j : le (shift o (whole t - whole o)) t
  · rw [if_pos j, if_pos (i.2 j), e]
  · rw [if_neg j, if_neg fun k => j (i.1 k), e]
    omega

/-- `t` is at least as far ahead of `o` as the count says. -/
theorem count_le [Continuum T] (o t : T) : le (shift o (count o t)) t := by
  unfold count
  split
  · assumption
  · refine (Continuum.total _ _).resolve_right fun u => ?_
    have v := whole_mono u
    rw [whole_shift] at v
    omega

/-- The same line read from another zero. Places are rounded down to the points that are a whole
number of cells away from `o`. -/
noncomputable def from_ [Line T] (o : T) (self : le o o) : Line T where
  le := le
  le_trans := le_trans
  zero := o
  shift := shift
  shift_zero := shift_zero
  shift_shift := shift_shift
  shift_mono := shift_mono
  shift_le := shift_le
  whole := count o
  whole_zero := count_self self
  whole_mono := count_mono o
  whole_shift := count_shift o

theorem reread [Line T] (o : T) (self : le o o) {R : Rules P A} {M : P → Prop} {a b : P → A → T}
    {n : Nat} (m : Motion R M a n b) : @Motion P A T (from_ o self) R M a n b := by
  induction m with
  | stay ok => exact @Motion.stay P A T (from_ o self) R M a ok
  | small _ j near still ih =>
    exact @Motion.small P A T (from_ o self) R M a _ _ _ ih j near still

/-- **Two hands are enough.** The parts start at whole places. Suppose some continuous motion, with
all parts moving at once if it likes, changes the place of one part against another, even by very
little. Then one group of parts can slide by a full cell along one axis while all other parts rest.
-/
theorem two_hands [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {shape : P → (A → Int) → Prop} {M : P → Prop} {g : P → A → Int}
    {b : P → A → T} (motion : Glide (solids shape) M (marks g) b) {p q : P} {x : A}
    (change : shift (b p x) (-g p x) ≠ shift (b q x) (-g q x)) :
    ∃ S a e, (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∃ q, ¬ S q) ∧ (∀ p, S p → M p) ∧
      CanStep shape g a e S := by
  refine Classical.byContradiction fun no => ?_
  have stuck : ∀ S a e, (e = 1 ∨ e = -1) → (∃ p, S p) → (∃ q, ¬ S q) → (∀ p, S p → M p) →
      ¬ CanStep shape g a e S := fun S a e h1 h2 h3 h4 h5 => no ⟨S, a, e, h1, h2, h3, h4, h5⟩
  have self : ∀ t : T, le t t := fun t => (Continuum.total t t).elim id id
  obtain ⟨n, m⟩ := glide_motion allp all motion
  have ordered : ∀ p q, le (shift (b q x) (-g q x)) (shift (b p x) (-g p x)) := by
    intro p q
    generalize ho : shift (b q x) (-g q x) = o
    obtain ⟨k, _, w⟩ := @whole_steps P A T (from_ o (self o)) axes all _ M _ b n (reread o (self o) m)
    have start : @wholes P A T (from_ o (self o)) (marks g) = fun p x => g p x + count o zero := by
      funext p x
      show count o (shift zero (g p x)) = _
      rw [count_shift]
      omega
    rw [start] at w
    obtain ⟨c, hc⟩ := one_body stuck (fun _ => count o zero) w
    have cq : count o (b q x) = g q x + c x := congrFun (congrFun hc q) x
    have cp : count o (b p x) = g p x + c x := congrFun (congrFun hc p) x
    have hq : count o (b q x) + -g q x = 0 := by
      rw [← count_shift, ho, count_self (self o)]
    have i := shift_mono (-g p x) (count_le o (b p x))
    have z : count o (b p x) + -g p x = 0 := by omega
    rwa [shift_shift, z, shift_zero] at i
  exact change (Continuum.antisymm (ordered q p) (ordered p q))

/-! ### Solids made of cubes -/

/-- Two cells with a common face. -/
def Beside (c d : A → Int) : Prop :=
  ∃ a, (d a = c a + 1 ∨ c a = d a + 1) ∧ ∀ b, b ≠ a → d b = c b

/-- A way from cell to cell through common faces that stays in `S`. -/
inductive Way (S : (A → Int) → Prop) : (A → Int) → (A → Int) → Prop
  | stay {c} : S c → Way S c c
  | step {c d e} : Way S c d → Beside d e → S e → Way S c e

/-- The cells of `S` are one piece. -/
def OnePiece (S : (A → Int) → Prop) : Prop := (∃ c, S c) ∧ ∀ c d, S c → S d → Way S c d

theorem Beside.back {c d : A → Int} (h : Beside c d) : Beside d c :=
  let ⟨a, u, v⟩ := h
  ⟨a, u.symm, fun b hb => (v b hb).symm⟩

theorem Way.join {S : (A → Int) → Prop} {c d e : A → Int} (u : Way S c d) (v : Way S d e) :
    Way S c e := by
  induction v with
  | stay _ => exact u
  | step _ b s ih => exact .step ih b s

theorem Way.last {S : (A → Int) → Prop} {c d : A → Int} (u : Way S c d) : S d := by
  cases u <;> assumption

theorem Way.back {S : (A → Int) → Prop} {c d : A → Int} (u : Way S c d) : Way S d c := by
  induction u with
  | stay s => exact .stay s
  | step w b s ih => exact (Way.step (.stay s) b.back w.last).join ih

theorem one_piece {S : (A → Int) → Prop} {hub : A → Int} (h : S hub)
    (ways : ∀ c, S c → Way S c hub) : OnePiece S :=
  ⟨⟨hub, h⟩, fun c d hc hd => (ways c hc).join (ways d hd).back⟩

/-- The three axes of space. -/
inductive Axis
  | x
  | y
  | z
  deriving DecidableEq

/-- The cell with these three coordinates. -/
def cell (x y z : Int) : Axis → Int
  | .x => x
  | .y => y
  | .z => z

theorem cell_eta (c : Axis → Int) : cell (c .x) (c .y) (c .z) = c := by
  funext a
  cases a <;> rfl

/-- A set of cells given by a condition on the three coordinates. -/
def solid (f : Int → Int → Int → Prop) : (Axis → Int) → Prop := fun c => f (c .x) (c .y) (c .z)

/-- `t` is between `m` and `n`, in either order. -/
def Mid (m n t : Int) : Prop := (m ≤ t ∧ t ≤ n) ∨ (n ≤ t ∧ t ≤ m)

theorem run {S : (A → Int) → Prop} (f : Int → A → Int) (next : ∀ t, Beside (f t) (f (t + 1)))
    (m n : Int) (all : ∀ t, Mid m n t → S (f t)) : Way S (f m) (f n) := by
  have up : ∀ (k : Nat) (m : Int), (∀ t, m ≤ t → t ≤ m + k → S (f t)) →
      Way S (f m) (f (m + k)) := by
    intro k m
    induction k with
    | zero =>
      intro h
      have e : m + ((0 : Nat) : Int) = m := by omega
      rw [e]
      exact .stay (h m (by omega) (by omega))
    | succ k ih =>
      intro h
      refine .step (ih fun t a b => h t a (by omega)) ?_ (h _ (by omega) (by omega))
      have e : m + ((k + 1 : Nat) : Int) = m + k + 1 := by omega
      rw [e]
      exact next _
  by_cases h : m ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - m)
    have e : n = m + k := by omega
    rw [e]
    exact up k m fun t a b => all t (.inl ⟨a, by omega⟩)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - n)
    have e : m = n + k := by omega
    rw [e]
    exact (up k n fun t a b => all t (.inr ⟨a, by omega⟩)).back

theorem run_x {f : Int → Int → Int → Prop} {y z : Int} (m n : Int)
    (all : ∀ t, Mid m n t → f t y z) : Way (solid f) (cell m y z) (cell n y z) :=
  run (fun t => cell t y z) (fun _ => ⟨.x, .inl rfl, fun b hb => by cases b <;> first | rfl | exact absurd rfl hb⟩) m n all

theorem run_y {f : Int → Int → Int → Prop} {x z : Int} (m n : Int)
    (all : ∀ t, Mid m n t → f x t z) : Way (solid f) (cell x m z) (cell x n z) :=
  run (fun t => cell x t z) (fun _ => ⟨.y, .inl rfl, fun b hb => by cases b <;> first | rfl | exact absurd rfl hb⟩) m n all

theorem run_z {f : Int → Int → Int → Prop} {x y : Int} (m n : Int)
    (all : ∀ t, Mid m n t → f x y t) : Way (solid f) (cell x y m) (cell x y n) :=
  run (fun t => cell x y t) (fun _ => ⟨.z, .inl rfl, fun b hb => by cases b <;> first | rfl | exact absurd rfl hb⟩) m n all

/-- Connectedness, checked in coordinates. -/
theorem solid_piece {f : Int → Int → Int → Prop} {x y z : Int} (h : f x y z)
    (ways : ∀ x' y' z', f x' y' z' → Way (solid f) (cell x' y' z') (cell x y z)) :
    OnePiece (solid f) :=
  one_piece (hub := cell x y z) h fun c hc => by
    have := ways _ _ _ hc
    rwa [cell_eta] at this

/-- All parts stand where they were made. -/
def home : P → A → Int := fun _ _ => 0

/-- Solids in coordinates do not overlap. -/
theorem solid_legal {f : P → Int → Int → Int → Prop}
    (h : ∀ p q x y z, p ≠ q → f p x y z → f q x y z → False) :
    Legal (solids fun p => solid (f p)) home := by
  rw [legal_whole]
  intro p q c d ne hc hd same
  have e : c = d := funext fun a => by
    have := same a
    simpa [home] using this
  subst e
  exact h p q _ _ _ ne hc hd

/-- The neighbour of a cell in the plus direction. -/
theorem solid_pushes {f : P → Int → Int → Int → Prop} {p q : P} (ne : p ≠ q) :
    (Pushes (fun p => solid (f p)) home .x 1 p q ↔ ∃ x y z, f p x y z ∧ f q (x + 1) y z) ∧
    (Pushes (fun p => solid (f p)) home .y 1 p q ↔ ∃ x y z, f p x y z ∧ f q x (y + 1) z) ∧
    (Pushes (fun p => solid (f p)) home .z 1 p q ↔ ∃ x y z, f p x y z ∧ f q x y (z + 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, c, d, hc, hd, i, j⟩
    have h1 : d .x = c .x + 1 := by simpa [home] using i
    have h2 : d .y = c .y := by simpa [home] using j .y nofun
    have h3 : d .z = c .z := by simpa [home] using j .z nofun
    exact ⟨_, _, _, hc, by rw [← h1, ← h2, ← h3]; exact hd⟩
  · rintro ⟨x, y, z, hc, hd⟩
    exact ⟨ne, cell x y z, cell (x + 1) y z, hc, hd, by simp [home, cell], fun b hb => by
      cases b <;> first | rfl | exact absurd rfl hb⟩
  · rintro ⟨_, c, d, hc, hd, i, j⟩
    have h1 : d .y = c .y + 1 := by simpa [home] using i
    have h2 : d .x = c .x := by simpa [home] using j .x nofun
    have h3 : d .z = c .z := by simpa [home] using j .z nofun
    exact ⟨_, _, _, hc, by rw [← h1, ← h2, ← h3]; exact hd⟩
  · rintro ⟨x, y, z, hc, hd⟩
    exact ⟨ne, cell x y z, cell x (y + 1) z, hc, hd, by simp [home, cell], fun b hb => by
      cases b <;> first | rfl | exact absurd rfl hb⟩
  · rintro ⟨_, c, d, hc, hd, i, j⟩
    have h1 : d .z = c .z + 1 := by simpa [home] using i
    have h2 : d .x = c .x := by simpa [home] using j .x nofun
    have h3 : d .y = c .y := by simpa [home] using j .y nofun
    exact ⟨_, _, _, hc, by rw [← h1, ← h2, ← h3]; exact hd⟩
  · rintro ⟨x, y, z, hc, hd⟩
    exact ⟨ne, cell x y z, cell x y (z + 1), hc, hd, by simp [home, cell], fun b hb => by
      cases b <;> first | rfl | exact absurd rfl hb⟩

/-! ### Three layers for every pattern of arrows -/

/-- Part `p` of `n`. A low bar, a high bar, the cube between them and one or two cubes at a crossing
for every arrow. -/
def comb (n : Nat) (R : Axis → Fin n → Fin n → Prop) (p : Fin n) (x y z : Int) : Prop :=
  (z = 0 ∧ y = 3 * p.val ∧ 0 ≤ x ∧ x ≤ 3 * n - 2) ∨
  (z = 2 ∧ x = 3 * p.val + 1 ∧ 0 ≤ y ∧ y ≤ 3 * n - 2) ∨
  (z = 1 ∧ x = 3 * p.val + 1 ∧ y = 3 * p.val) ∨
  (∃ q, R .z p q ∧ z = 1 ∧ x = 3 * q.val + 1 ∧ y = 3 * p.val) ∨
  (∃ q, R .x p q ∧ (z = 1 ∨ z = 2) ∧ x = 3 * q.val ∧ y = 3 * p.val) ∨
  (∃ q, R .y q p ∧ (z = 0 ∨ z = 1) ∧ x = 3 * p.val + 1 ∧ y = 3 * q.val + 1)

theorem comb_piece (n : Nat) (R : Axis → Fin n → Fin n → Prop) (p : Fin n) :
    OnePiece (solid (comb n R p)) := by
  have hp := p.isLt
  have low : ∀ x : Int, 0 ≤ x → x ≤ 3 * n - 2 →
      Way (solid (comb n R p)) (cell x (3 * p.val) 0) (cell (3 * p.val + 1) (3 * p.val) 0) :=
    fun x h1 h2 => run_x _ _ fun t h => .inl ⟨rfl, rfl, by unfold Mid at h; omega⟩
  have high : ∀ y : Int, 0 ≤ y → y ≤ 3 * n - 2 →
      Way (solid (comb n R p)) (cell (3 * p.val + 1) y 2) (cell (3 * p.val + 1) (3 * p.val) 0) :=
    fun y h1 h2 => (run_y _ (3 * p.val) fun t h =>
        .inr (.inl ⟨rfl, rfl, by unfold Mid at h; omega⟩)).join
      (run_z _ _ fun t h => by
        unfold Mid at h
        unfold comb
        omega)
  refine solid_piece (x := 3 * p.val + 1) (y := 3 * p.val) (z := 0) (.inl (by omega)) ?_
  rintro x y z (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨q, r, rfl, rfl, rfl⟩ |
    ⟨q, r, h, rfl, rfl⟩ | ⟨q, r, h, rfl, rfl⟩)
  · exact low x h.1 h.2
  · exact high y h.1 h.2
  · exact run_z _ _ fun t h => by
      unfold Mid at h
      unfold comb
      omega
  · have hq := q.isLt
    refine (run_z _ 0 fun t h => ?_).join (low _ (by omega) (by omega))
    unfold Mid at h
    by_cases e : t = 1
    · exact .inr (.inr (.inr (.inl ⟨q, r, e, rfl, rfl⟩)))
    · exact .inl ⟨by omega, rfl, by omega⟩
  · have hq := q.isLt
    refine (run_z _ 0 fun t h' => ?_).join (low _ (by omega) (by omega))
    unfold Mid at h'
    by_cases e : t = 0
    · exact .inl ⟨e, rfl, by omega⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨q, r, by omega, rfl, rfl⟩))))
  · have hq := q.isLt
    refine (run_z _ 2 fun t h' => ?_).join (high _ (by omega) (by omega))
    unfold Mid at h'
    by_cases e : t = 2
    · exact .inr (.inl ⟨e, rfl, by omega⟩)
    · exact .inr (.inr (.inr (.inr (.inr ⟨q, r, by omega, rfl, rfl⟩))))

theorem comb_apart (n : Nat) (R : Axis → Fin n → Fin n → Prop) (p q : Fin n) (x y z : Int)
    (ne : p ≠ q) (hp : comb n R p x y z) (hq : comb n R q x y z) : False := by
  have ne : p.val ≠ q.val := fun h => ne (Fin.ext h)
  rcases hp with h | h | h | ⟨r, _, h⟩ | ⟨r, _, h⟩ | ⟨r, _, h⟩ <;>
    rcases hq with k | k | k | ⟨s, _, k⟩ | ⟨s, _, k⟩ | ⟨s, _, k⟩ <;> omega

set_option linter.unusedVariables false in
theorem comb_pushes (n : Nat) (R : Axis → Fin n → Fin n → Prop) {p q : Fin n} (ne : p ≠ q)
    (a : Axis) : Pushes (fun p => solid (comb n R p)) home a 1 p q ↔ R a p q := by
  have ne' : p.val ≠ q.val := fun h => ne (Fin.ext h)
  have hp := p.isLt
  have hq := q.isLt
  cases a
  · rw [(solid_pushes ne).1]
    constructor
    · rintro ⟨x, y, z, h, k⟩
      rcases h with h | h | h | ⟨r, i, h⟩ | ⟨r, i, h⟩ | ⟨r, i, h⟩ <;>
        rcases k with k | k | k | ⟨s, j, k⟩ | ⟨s, j, k⟩ | ⟨s, j, k⟩ <;>
        first
        | (exfalso; omega)
        | (have e : r = q := Fin.ext (by omega); subst e; exact i)
    · intro r
      exact ⟨3 * q.val, 3 * p.val, 2, .inr (.inr (.inr (.inr (.inl ⟨q, r, .inr rfl, rfl, rfl⟩)))),
        .inr (.inl ⟨rfl, rfl, by omega⟩)⟩
  · rw [(solid_pushes ne).2.1]
    constructor
    · rintro ⟨x, y, z, h, k⟩
      rcases h with h | h | h | ⟨r, i, h⟩ | ⟨r, i, h⟩ | ⟨r, i, h⟩ <;>
        rcases k with k | k | k | ⟨s, j, k⟩ | ⟨s, j, k⟩ | ⟨s, j, k⟩ <;>
        first
        | (exfalso; omega)
        | (have e : s = p := Fin.ext (by omega); subst e; exact j)
    · intro r
      exact ⟨3 * q.val + 1, 3 * p.val, 0, .inl ⟨rfl, rfl, by omega⟩,
        .inr (.inr (.inr (.inr (.inr ⟨p, r, .inl rfl, rfl, rfl⟩))))⟩
  · rw [(solid_pushes ne).2.2]
    constructor
    · rintro ⟨x, y, z, h, k⟩
      rcases h with h | h | h | ⟨r, i, h⟩ | ⟨r, i, h⟩ | ⟨r, i, h⟩ <;>
        rcases k with k | k | k | ⟨s, j, k⟩ | ⟨s, j, k⟩ | ⟨s, j, k⟩ <;>
        first
        | (exfalso; omega)
        | (have e : r = q := Fin.ext (by omega); subst e; exact i)
    · intro r
      exact ⟨3 * q.val + 1, 3 * p.val, 1, .inr (.inr (.inr (.inl ⟨q, r, rfl, rfl, rfl⟩))),
        .inr (.inl ⟨rfl, rfl, by omega⟩)⟩

set_option linter.unusedVariables false in
/-- **Everything that the law allows happens.** Name for each of the three axes any arrows between
`n` parts. There are `n` connected solids, without a frame, that have exactly these arrows. They lie
in a box of `3n-1` by `3n-1` by `3` cubes. -/
theorem any_arrows (n : Nat) (R : Axis → Fin n → Fin n → Prop) :
    ∃ shape : Fin n → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      (∀ p c, shape p c → (0 ≤ c .x ∧ c .x < 3 * n - 1) ∧ (0 ≤ c .y ∧ c .y < 3 * n - 1) ∧
        (0 ≤ c .z ∧ c .z < 3)) ∧
      Legal (solids shape) home ∧
      ∀ a p q, p ≠ q → (Pushes shape home a 1 p q ↔ R a p q) := by
  refine ⟨fun p => solid (comb n R p), comb_piece n R, ?_, solid_legal (comb_apart n R),
    fun a p q ne => comb_pushes n R ne a⟩
  intro p c h
  have hp := p.isLt
  rcases h with h | h | h | ⟨r, i, h⟩ | ⟨r, i, h⟩ | ⟨r, i, h⟩ <;>
    (try have hr := r.isLt) <;> omega

/-! ### Which groups can move -/

/-- A family of groups that is closed under union and intersection and contains the empty group and
the group of all parts. -/
structure Ring (L : (P → Prop) → Prop) : Prop where
  none : L fun _ => False
  all : L fun _ => True
  union : ∀ {S S'}, L S → L S' → L fun p => S p ∨ S' p
  inter : ∀ {S S'}, L S → L S' → L fun p => S p ∧ S' p

/-- The group `S` can make a step in some direction. -/
def Movable (shape : P → (A → Int) → Prop) (g : P → A → Int) (S : P → Prop) : Prop :=
  ∃ a e, (e = 1 ∨ e = -1) ∧ CanStep shape g a e S

theorem forward_ring {shape : P → (A → Int) → Prop} {g : P → A → Int} (ok : Legal (solids shape) g)
    (a : A) : Ring (CanStep shape g a 1) :=
  ⟨step_none ok, step_all ok, step_union ok, step_inter ok⟩

theorem movable_iff {shape : P → (A → Int) → Prop} {g : P → A → Int} (ok : Legal (solids shape) g)
    (S : P → Prop) : Movable shape g S ↔
      ∃ a, CanStep shape g a 1 S ∨ CanStep shape g a 1 fun p => ¬ S p := by
  constructor
  · rintro ⟨a, e, rfl | rfl, h⟩
    · exact ⟨a, .inl h⟩
    · exact ⟨a, .inr ((step_rest ok).1 h)⟩
  · rintro ⟨a, h | h⟩
    · exact ⟨a, 1, .inl rfl, h⟩
    · exact ⟨a, -1, .inr rfl, (step_rest ok).2 h⟩

/-- A family that is closed under union and intersection on finitely many parts is given by arrows:
draw an arrow from `p` to `q` if every member with `p` has `q`. -/
theorem ring_arrows {parts : List P} (allp : ∀ p, p ∈ parts) {L : (P → Prop) → Prop} (ring : Ring L)
    (S : P → Prop) : L S ↔ ∀ p q, (∀ U, L U → U p → U q) → S p → S q := by
  refine ⟨fun h p q c => c S h, fun closed => ?_⟩
  have least : ∀ p, ∃ U, L U ∧ U p ∧ ∀ q, U q → ∀ V, L V → V p → V q := by
    intro p
    have some : ∀ l : List P, ∃ U, L U ∧ U p ∧ ∀ q, q ∈ l → U q → ∀ V, L V → V p → V q := by
      intro l
      induction l with
      | nil => exact ⟨_, ring.all, trivial, fun _ h => nomatch h⟩
      | cons r l ih =>
        obtain ⟨U, lu, up, h⟩ := ih
        by_cases c : ∀ V, L V → V p → V r
        · refine ⟨U, lu, up, fun q m uq => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · exact c
          · exact h q m uq
        · obtain ⟨V, lv, vp, vr⟩ : ∃ V, L V ∧ V p ∧ ¬ V r := Classical.byContradiction fun no =>
            c fun V lv vp => Classical.byContradiction fun vr => no ⟨V, lv, vp, vr⟩
          refine ⟨_, ring.inter lu lv, ⟨up, vp⟩, fun q m uq => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · exact absurd uq.2 vr
          · exact h q m uq.1
    obtain ⟨U, lu, up, h⟩ := some parts
    exact ⟨U, lu, up, fun q => h q (allp q)⟩
  have cover : ∀ l : List P, ∃ U, L U ∧ (∀ p, U p → S p) ∧ ∀ p, p ∈ l → S p → U p := by
    intro l
    induction l with
    | nil => exact ⟨_, ring.none, fun _ h => h.elim, fun _ h => nomatch h⟩
    | cons r l ih =>
      obtain ⟨U, lu, us, h⟩ := ih
      by_cases c : S r
      · obtain ⟨V, lv, vr, hv⟩ := least r
        refine ⟨_, ring.union lu lv, fun p => ?_, fun p m sp => ?_⟩
        · rintro (u | v)
          · exact us p u
          · exact closed r p (hv p v) c
        · rcases List.mem_cons.1 m with rfl | m
          · exact .inr vr
          · exact .inl (h p m sp)
      · refine ⟨U, lu, us, fun p m sp => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact absurd sp c
        · exact h p m sp
  obtain ⟨U, lu, us, h⟩ := cover parts
  have e : U = S := funext fun p => propext ⟨us p, h p (allp p)⟩
  rwa [← e]

/-- There is a list of all parts. -/
theorem listed (n : Nat) : ∃ l : List (Fin n), ∀ p, p ∈ l := by
  have some : ∀ m : Nat, ∃ l : List (Fin n), ∀ p, p.val < m → p ∈ l := by
    intro m
    induction m with
    | zero => exact ⟨[], fun p h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨l, h⟩ := ih
      by_cases c : m < n
      · refine ⟨⟨m, c⟩ :: l, fun p hp => ?_⟩
        by_cases e : p.val = m
        · exact List.mem_cons.2 (.inl (Fin.ext e))
        · exact List.mem_cons_of_mem _ (h p (by omega))
      · exact ⟨l, fun p _ => h p (by omega)⟩
  obtain ⟨l, h⟩ := some n
  exact ⟨l, fun p => h p p.isLt⟩

/-- **Any three orders.** For every three families of groups of `n` parts, each closed under union
and intersection and with the empty and the full group, there are `n` connected solids in which the
groups that can step forward along the axis `a` are the members of the family `L a`. -/
theorem any_three (n : Nat) (L : Axis → (Fin n → Prop) → Prop) (ring : ∀ a, Ring (L a)) :
    ∃ shape : Fin n → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      (∀ p c, shape p c → (0 ≤ c .x ∧ c .x < 3 * n - 1) ∧ (0 ≤ c .y ∧ c .y < 3 * n - 1) ∧
        (0 ≤ c .z ∧ c .z < 3)) ∧
      Legal (solids shape) home ∧ ∀ a S, CanStep shape home a 1 S ↔ L a S := by
  obtain ⟨shape, piece, box, ok, push⟩ :=
    any_arrows n fun a p q => ∀ U, L a U → U p → U q
  obtain ⟨parts, all⟩ := listed n
  refine ⟨shape, piece, box, ok, fun a S => ?_⟩
  rw [step_iff ok, ring_arrows all (ring a)]
  constructor
  · intro h p q c sp
    by_cases e : p = q
    · exact e ▸ sp
    · exact h p q ((push a p q e).2 c) sp
  · intro h p q c
    exact h p q ((push a p q c.1).1 c)

/-- **The groups that can move.** A family `F` of groups of `n` parts is the family of all groups
that can make a step, for some connected solids, exactly when it consists of three families that are
closed under union and intersection, and of the complements of their members. -/
theorem families (n : Nat) (F : (Fin n → Prop) → Prop) :
    (∃ shape : Fin n → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      Legal (solids shape) home ∧ ∀ S, Movable shape home S ↔ F S) ↔
    ∃ L : Axis → (Fin n → Prop) → Prop, (∀ a, Ring (L a)) ∧
      ∀ S, F S ↔ ∃ a, L a S ∨ L a fun p => ¬ S p := by
  constructor
  · rintro ⟨shape, _, ok, h⟩
    exact ⟨fun a => CanStep shape home a 1, forward_ring ok, fun S => by
      rw [← h, movable_iff ok]⟩
  · rintro ⟨L, ring, h⟩
    obtain ⟨shape, piece, _, ok, step⟩ := any_three n L ring
    refine ⟨shape, piece, ok, fun S => ?_⟩
    rw [h, movable_iff ok]
    exact ⟨fun ⟨a, u⟩ => ⟨a, u.imp (step a _).1 (step a _).1⟩,
      fun ⟨a, u⟩ => ⟨a, u.imp (step a _).2 (step a _).2⟩⟩

/-! ### Examples with few ways to move -/

/-- **Three ways to split.** Name for every axis one group of parts. There are connected solids in
which the named groups and their complements are the only groups that can move, apart from the group
of all parts. -/
theorem three_splits (n : Nat) (T : Axis → Fin n → Prop) :
    ∃ shape : Fin n → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      Legal (solids shape) home ∧
      ∀ S, Movable shape home S ↔ (∀ p, ¬ S p) ∨ (∀ p, S p) ∨
        ∃ a, (∀ p, S p ↔ T a p) ∨ ∀ p, S p ↔ ¬ T a p := by
  obtain ⟨shape, piece, _, ok, push⟩ := any_arrows n fun a p q => (T a p ↔ T a q)
  refine ⟨shape, piece, ok, fun S => ?_⟩
  have one : ∀ a S, CanStep shape home a 1 S ↔ ∀ p q, (T a p ↔ T a q) → S p → S q := by
    intro a S
    rw [step_iff ok]
    constructor
    · intro h p q c sp
      by_cases e : p = q
      · exact e ▸ sp
      · exact h p q ((push a p q e).2 c) sp
    · intro h p q c
      exact h p q ((push a p q c.1).1 c)
  have two : ∀ (a : Axis) (S : Fin n → Prop), (∀ p q, (T a p ↔ T a q) → S p → S q) →
      (∀ p, ¬ S p) ∨ (∀ p, S p) ∨ (∀ p, S p ↔ T a p) ∨ ∀ p, S p ↔ ¬ T a p := by
    intro a S h
    by_cases i : ∃ p, S p ∧ T a p <;> by_cases j : ∃ p, S p ∧ ¬ T a p
    · obtain ⟨p, sp, tp⟩ := i
      obtain ⟨q, sq, tq⟩ := j
      refine .inr (.inl fun r => ?_)
      by_cases tr : T a r
      · exact h p r ⟨fun _ => tr, fun _ => tp⟩ sp
      · exact h q r ⟨fun t => absurd t tq, fun t => absurd t tr⟩ sq
    · obtain ⟨p, sp, tp⟩ := i
      refine .inr (.inr (.inl fun r => ⟨fun sr => ?_, fun tr => h p r ⟨fun _ => tr, fun _ => tp⟩ sp⟩))
      exact Classical.byContradiction fun tr => j ⟨r, sr, tr⟩
    · obtain ⟨p, sp, tp⟩ := j
      refine .inr (.inr (.inr fun r => ⟨fun sr tr => i ⟨r, sr, tr⟩, fun tr =>
        h p r ⟨fun t => absurd t tp, fun t => absurd t tr⟩ sp⟩))
    · refine .inl fun p sp => ?_
      by_cases tp : T a p
      · exact i ⟨p, sp, tp⟩
      · exact j ⟨p, sp, tp⟩
  rw [movable_iff ok]
  constructor
  · rintro ⟨a, h | h⟩
    · rcases two a S ((one a S).1 h) with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨a, .inl h⟩)
      · exact .inr (.inr ⟨a, .inr h⟩)
    · have h : ∀ p q, (T a p ↔ T a q) → S p → S q := fun p q c sp =>
        Classical.byContradiction fun nq => (one a _).1 h q p c.symm nq sp
      rcases two a S h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨a, .inl h⟩)
      · exact .inr (.inr ⟨a, .inr h⟩)
  · rintro (h | h | ⟨a, h | h⟩)
    · exact ⟨.x, .inl ((one _ _).2 fun p _ _ sp => absurd sp (h p))⟩
    · exact ⟨.x, .inl ((one _ _).2 fun _ q _ _ => h q)⟩
    · exact ⟨a, .inl ((one _ _).2 fun p q c sp => (h q).2 (c.1 ((h p).1 sp)))⟩
    · exact ⟨a, .inl ((one _ _).2 fun p q c sp => (h q).2 fun t => (h p).1 sp (c.2 t))⟩

/-- **Exactly one group.** For every `n` and every `k` between `0` and `n` there are `n` connected
solids in which the first `k` parts can slide away from the others, and apart from this no group of
parts can move against the rest. -/
theorem exactly_one_group (n k : Nat) :
    ∃ shape : Fin n → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      Legal (solids shape) home ∧
      ∀ S, (∃ p, S p) → (∃ p, ¬ S p) →
        (Movable shape home S ↔ (∀ p, S p ↔ p.val < k) ∨ ∀ p, S p ↔ ¬ p.val < k) := by
  obtain ⟨shape, piece, ok, h⟩ := three_splits n fun _ p => p.val < k
  refine ⟨shape, piece, ok, fun S ⟨p, sp⟩ ⟨q, nq⟩ => (h S).trans ⟨?_, fun h => .inr (.inr ⟨.x, h⟩)⟩⟩
  rintro (h | h | ⟨_, h⟩)
  · exact absurd sp (h p)
  · exact absurd (h q) nq
  · exact h

/-- **Every pair, no single part.** There are four connected solids in which every two parts can
slide away from the other two, and no single part and no three parts can move. -/
theorem every_pair : ∃ shape : Fin 4 → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
    Legal (solids shape) home ∧
    (∀ p q, p ≠ q → Movable shape home fun r => r = p ∨ r = q) ∧
    (∀ p, ¬ Movable shape home fun r => r = p) ∧ ∀ p, ¬ Movable shape home fun r => r ≠ p := by
  obtain ⟨shape, piece, ok, h⟩ := three_splits 4 fun a p => match a with
    | .x => p = 0 ∨ p = 1
    | .y => p = 0 ∨ p = 2
    | .z => p = 0 ∨ p = 3
  have axes : ∀ {Q : Axis → Prop}, (∃ a, Q a) ↔ Q .x ∨ Q .y ∨ Q .z := fun {Q} =>
    ⟨fun ⟨a, q⟩ => by cases a <;> simp [q], fun h => h.elim (⟨_, ·⟩) fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
  refine ⟨shape, piece, ok, fun p q ne => (h _).2 ?_, fun p => mt (h _).1 ?_, fun p => mt (h _).1 ?_⟩
  · rw [axes]
    revert p q
    decide
  · rw [axes]
    revert p
    decide
  · rw [axes]
    revert p
    decide

/-! ### Two layers and the plane are not enough -/

/-- The point of the plane below a cell. -/
def shadow (c : Axis → Int) : Int × Int := (c .x, c .y)

/-- **Two layers are not enough for five parts.** Take five connected solids in two layers. Suppose
that no part pushes another across the layers. Then some two of them do not touch. One layer alone
is a special case, so this also holds for five flat parts in the plane. -/
theorem two_layers {shape : Fin 5 → (Axis → Int) → Prop} (piece : ∀ p, OnePiece (shape p))
    (ok : Legal (solids shape) home) (h : Int)
    (layers : ∀ p c, shape p c → c .z = h ∨ c .z = h + 1)
    (free : ∀ p q, ¬ Pushes shape home .z 1 p q) :
    ∃ p q, p ≠ q ∧ ∀ a, ¬ Pushes shape home a 1 p q ∧ ¬ Pushes shape home a 1 q p := by
  refine Classical.byContradiction fun no => ?_
  -- two parts never lie above each other
  have alone : ∀ p q c d, p ≠ q → shape p c → shape q d → shadow c ≠ shadow d := by
    intro p q c d ne hc hd e
    have ex : c .x = d .x := congrArg Prod.fst e
    have ey : c .y = d .y := congrArg Prod.snd e
    have z : d .z = c .z ∨ d .z = c .z + 1 ∨ c .z = d .z + 1 := by
      have := layers p c hc
      have := layers q d hd
      omega
    have off : ∀ b : Axis, b ≠ .z → d b = c b := fun b hb => by
      cases b
      · exact ex.symm
      · exact ey.symm
      · exact absurd rfl hb
    rcases z with z | z | z
    · refine legal_whole.1 ok p q c d ne hc hd fun b => ?_
      show 0 + c b = 0 + d b
      cases b <;> omega
    · exact free p q ⟨ne, c, d, hc, hd, by show 0 + d .z = 0 + c .z + 1; omega, fun b hb => by
        show 0 + d b = 0 + c b
        rw [off b hb]⟩
    · exact free q p ⟨ne.symm, d, c, hd, hc, by show 0 + c .z = 0 + d .z + 1; omega, fun b hb => by
        show 0 + c b = 0 + d b
        rw [off b hb]⟩
  have touch : ∀ p q, p ≠ q → ∃ c d, shape p c ∧ shape q d ∧ OneKey.Near (shadow c) (shadow d) := by
    intro p q ne
    have near : ∀ {p q a}, Pushes shape home a 1 p q →
        ∃ c d, shape p c ∧ shape q d ∧ OneKey.Near (shadow c) (shadow d) ∧
          OneKey.Near (shadow d) (shadow c) := by
      intro p q a push
      obtain ⟨_, c, d, hc, hd, i, j⟩ := id push
      have i : 0 + d a = 0 + c a + 1 := i
      have j : ∀ b, b ≠ a → 0 + d b = 0 + c b := j
      refine ⟨c, d, hc, hd, ?_⟩
      unfold OneKey.Near shadow
      cases a
      · have := j .y nofun
        dsimp only
        omega
      · have := j .x nofun
        dsimp only
        omega
      · exact absurd push (free p q)
    refine Classical.byContradiction fun far => no ⟨p, q, ne, fun a => ⟨fun t => ?_, fun t => ?_⟩⟩
    · obtain ⟨c, d, hc, hd, u, _⟩ := near t
      exact far ⟨c, d, hc, hd, u⟩
    · obtain ⟨c, d, hc, hd, _, u⟩ := near t
      exact far ⟨d, c, hd, hc, u⟩
  have pick : ∀ i : Fin 5 × Fin 5, ∃ e : (Axis → Int) × (Axis → Int), i.1 ≠ i.2 →
      shape i.1 e.1 ∧ shape i.2 e.2 ∧ OneKey.Near (shadow e.1) (shadow e.2) := by
    intro i
    by_cases ne : i.1 = i.2
    · exact ⟨(fun _ => 0, fun _ => 0), fun c => absurd ne c⟩
    · obtain ⟨c, d, t⟩ := touch i.1 i.2 ne
      exact ⟨(c, d), fun _ => t⟩
  obtain ⟨e, he⟩ := Classical.axiomOfChoice pick
  have near_back : ∀ {s t}, OneKey.Near s t → OneKey.Near t s := by
    intro s t
    unfold OneKey.Near
    omega
  refine OneKey.five_regions (fun p t => ∃ c, shape p c ∧ shadow c = t)
    (fun i j t => t = shadow (e (i, j)).1 ∨ t = shadow (e (i, j)).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro p s t ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    have w := (piece p).2 c d hc hd
    clear hd
    induction w with
    | stay s => exact .stop ⟨_, s, rfl⟩
    | @step d' e' _ b s ih =>
      obtain ⟨a, u, v⟩ := b
      cases a
      · refine .step ih ?_ ⟨_, s, rfl⟩
        have := v .y nofun
        unfold OneKey.Near shadow
        dsimp only
        omega
      · refine .step ih ?_ ⟨_, s, rfl⟩
        have := v .x nofun
        unfold OneKey.Near shadow
        dsimp only
        omega
      · have same : shadow e' = shadow d' := by
          unfold shadow
          rw [v .x nofun, v .y nofun]
        rw [same]
        exact ih
  · rintro i j ij s t hs ht
    have n := (he (i, j) (Fin.ne_of_lt ij)).2.2
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact .stop (.inl rfl)
    · exact .step (.stop (.inl rfl)) n (.inr rfl)
    · exact .step (.stop (.inr rfl)) (near_back n) (.inl rfl)
    · exact .stop (.inr rfl)
  · exact fun i j ij => ⟨_, ⟨_, (he (i, j) (Fin.ne_of_lt ij)).1, rfl⟩, .inl rfl⟩
  · exact fun i j ij => ⟨_, ⟨_, (he (i, j) (Fin.ne_of_lt ij)).2.1, rfl⟩, .inr rfl⟩
  · rintro i j ne t ⟨c, hc, rfl⟩ ⟨d, hd, e⟩
    exact alone j i d c ne.symm hd hc e
  · rintro i j k ij ki kj t ⟨c, hc, rfl⟩ (e' | e')
    · exact alone k i _ _ ki hc (he (i, j) (Fin.ne_of_lt ij)).1 e'
    · exact alone k j _ _ kj hc (he (i, j) (Fin.ne_of_lt ij)).2.1 e'
  · rintro i j k l ij kl ik il jk jl t h1 h2
    have a := he (i, j) (Fin.ne_of_lt ij)
    have b := he (k, l) (Fin.ne_of_lt kl)
    rcases h1 with rfl | rfl <;> rcases h2 with e' | e'
    · exact alone i k _ _ ik a.1 b.1 e'
    · exact alone i l _ _ il a.1 b.2.1 e'
    · exact alone j k _ _ jk a.2.1 b.1 e'
    · exact alone j l _ _ jl a.2.1 b.2.1 e'

/-- Two orders on five parts, each with the shape of a pentagon. In the first one 0 carries 1 carries
2 carries 3 and 0 carries 4 carries 3. In the second one 0 carries 2 carries 4 carries 1 and
0 carries 3 carries 1. The five plus five direct neighbours are all ten pairs. -/
def pentagons (second : Bool) (p q : Fin 5) : Bool :=
  p == q || (if second then
    p == 0 || q == 1 || (p == 2 && q == 4) else
    p == 0 || q == 3 || (p == 1 && q == 2))

theorem pentagons_order : ∀ second p, pentagons second p p = true ∧
    ∀ r s, pentagons second r s = true → pentagons second p r = true →
      pentagons second p s = true := by
  decide

/-- The groups that can step forward when the two orders rule the axes `x` and `y` and nothing is
in the way along `z`. -/
def pentagon_groups : Axis → (Fin 5 → Prop) → Prop
  | .x, S => ∀ p q, pentagons false p q = true → S p → S q
  | .y, S => ∀ p q, pentagons true p q = true → S p → S q
  | .z, _ => True

/-- **The plane has its own law.** The two pentagon orders on five parts belong to connected solids
in three layers. They belong to no connected solids in two layers, and to no flat parts. -/
theorem three_layers_needed :
    (∃ shape : Fin 5 → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      Legal (solids shape) home ∧ (∀ p c, shape p c → 0 ≤ c .z ∧ c .z < 3) ∧
      ∀ a S, CanStep shape home a 1 S ↔ pentagon_groups a S) ∧
    ¬ ∃ (shape : Fin 5 → (Axis → Int) → Prop) (h : Int), (∀ p, OnePiece (shape p)) ∧
      Legal (solids shape) home ∧ (∀ p c, shape p c → c .z = h ∨ c .z = h + 1) ∧
      ∀ a S, CanStep shape home a 1 S ↔ pentagon_groups a S := by
  constructor
  · obtain ⟨shape, piece, box, ok, step⟩ := any_three 5 pentagon_groups (fun a => by
      cases a
      · exact ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun h h' p q c => Or.imp (h p q c) (h' p q c),
          fun h h' p q c s => ⟨h p q c s.1, h' p q c s.2⟩⟩
      · exact ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun h h' p q c => Or.imp (h p q c) (h' p q c),
          fun h h' p q c s => ⟨h p q c s.1, h' p q c s.2⟩⟩
      · exact ⟨trivial, trivial, fun _ _ => trivial, fun _ _ => trivial⟩)
    exact ⟨shape, piece, ok, fun p c hc => (box p c hc).2.2, step⟩
  · rintro ⟨shape, h, piece, ok, layers, step⟩
    have free : ∀ p q, ¬ Pushes shape home .z 1 p q := fun p q push =>
      push.1 ((step_iff ok).1 ((step .z fun r => r = p).2 trivial) p q push rfl).symm
    obtain ⟨p, q, ne, far⟩ := two_layers piece ok h layers free
    have cx : ∀ p q, Carries shape home .x p q ↔ pentagons false p q = true := by
      intro p q
      constructor
      · intro c
        exact c (fun r => pentagons false p r = true) ((step .x _).2 (pentagons_order false p).2)
          (pentagons_order false p).1
      · exact fun c S s sp => (step .x S).1 s p q c sp
    have cy : ∀ p q, Carries shape home .y p q ↔ pentagons true p q = true := by
      intro p q
      constructor
      · intro c
        exact c (fun r => pentagons true p r = true) ((step .y _).2 (pentagons_order true p).2)
          (pentagons_order true p).1
      · exact fun c S s sp => (step .y S).1 s p q c sp
    have px : ∀ p q, pentagons false p q = true → p ≠ q → (∀ r, pentagons false p r = true →
        pentagons false r q = true → r = p ∨ r = q) → Pushes shape home .x 1 p q := by
      intro p q c ne next
      refine next_pushes ok ne ((cx p q).2 c) fun r h1 h2 => next r ((cx p r).1 h1) ((cx r q).1 h2)
    have py : ∀ p q, pentagons true p q = true → p ≠ q → (∀ r, pentagons true p r = true →
        pentagons true r q = true → r = p ∨ r = q) → Pushes shape home .y 1 p q := by
      intro p q c ne next
      refine next_pushes ok ne ((cy p q).2 c) fun r h1 h2 => next r ((cy p r).1 h1) ((cy r q).1 h2)
    have every : ∀ p q : Fin 5, p ≠ q →
        (pentagons false p q = true ∧ ∀ r, pentagons false p r = true →
          pentagons false r q = true → r = p ∨ r = q) ∨
        (pentagons false q p = true ∧ ∀ r, pentagons false q r = true →
          pentagons false r p = true → r = q ∨ r = p) ∨
        (pentagons true p q = true ∧ ∀ r, pentagons true p r = true →
          pentagons true r q = true → r = p ∨ r = q) ∨
        (pentagons true q p = true ∧ ∀ r, pentagons true q r = true →
          pentagons true r p = true → r = q ∨ r = p) := by decide
    rcases every p q ne with c | c | c | c
    · exact (far .x).1 (px p q c.1 ne c.2)
    · exact (far .x).2 (px q p c.1 ne.symm c.2)
    · exact (far .y).1 (py p q c.1 ne c.2)
    · exact (far .y).2 (py q p c.1 ne.symm c.2)

end FirstMoves
