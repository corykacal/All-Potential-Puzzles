-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion

namespace NoHollow

open GridMotion

variable {P A : Type}

/-! ### Moves -/

open Classical in
/-- The group `S` is pushed by `n` cells along the axis `x`. -/
noncomputable def push (g : P → A → Int) (S : P → Prop) (x : A) (n : Int) : P → A → Int :=
  fun p y => if S p ∧ y = x then g p y + n else g p y

/-- No two parts share a cell. This is the word of GridMotion.lean. -/
abbrev Fits (shape : P → (A → Int) → Prop) (g : P → A → Int) : Prop := Legal (solids shape) g

/-- One move. A group slides any number of cells in one direction, and nothing collides on the
way. -/
def Move (shape : P → (A → Int) → Prop) (g h : P → A → Int) : Prop :=
  ∃ (S : P → Prop) (x : A) (e : Int) (n : Nat), (e = 1 ∨ e = -1) ∧ h = push g S x (e * n) ∧
    ∀ k : Nat, k ≤ n → Fits shape (push g S x (e * k))

/-- A play of `n` moves. -/
inductive Moves (shape : P → (A → Int) → Prop) (g : P → A → Int) : Nat → (P → A → Int) → Prop
  | none : Moves shape g 0 g
  | more {n h k} : Moves shape g n h → Move shape h k → Moves shape g (n + 1) k

/-- A group is off. A flat wall across some axis has the whole group on one side and all other parts
on the other side. There is at least one part on each side. -/
def Off (shape : P → (A → Int) → Prop) (g : P → A → Int) : Prop :=
  ∃ (S : P → Prop) (x : A), (∃ p, S p) ∧ (∃ q, ¬ S q) ∧
    ∀ p q c d, S p → ¬ S q → shape p c → shape q d → g q x + d x < g p x + c x

/-- The assembled arrangement. Every part is where its shape says. -/
def home : P → A → Int := fun _ _ => 0

theorem push_in {g : P → A → Int} {S : P → Prop} {x : A} {n : Int} {p : P} (s : S p) :
    push g S x n p x = g p x + n := if_pos ⟨s, rfl⟩

theorem push_out {g : P → A → Int} {S : P → Prop} {x : A} {n : Int} {p : P} (s : ¬ S p) (y : A) :
    push g S x n p y = g p y := if_neg fun h => s h.1

theorem push_side {g : P → A → Int} {S : P → Prop} {x y : A} {n : Int} (p : P) (h : y ≠ x) :
    push g S x n p y = g p y := if_neg fun t => h t.2

theorem push_from_home (g : P → A → Int) (S : P → Prop) (x : A) (n : Int) (p : P) (y : A) :
    push g S x n p y = g p y + push home S x n p y := by
  unfold push home
  split <;> omega

theorem push_zero (g : P → A → Int) (S : P → Prop) (x : A) : push g S x 0 = g := by
  funext p y
  unfold push
  split <;> omega

open Classical in
/-- The cell `c` with its place along `x` changed to `m`. -/
noncomputable def put (c : A → Int) (x : A) (m : Int) : A → Int := fun y => if y = x then m else c y

theorem put_at (c : A → Int) (x : A) (m : Int) : put c x m x = m := if_pos rfl

theorem put_side (c : A → Int) {x y : A} (m : Int) (h : y ≠ x) : put c x m y = c y := if_neg h

/-! ### A filled shape -/

/-- Every line along the axis `x` meets the assembled shape in an interval. Between two filled cells
of the line every cell is filled. -/
def Filled (shape : P → (A → Int) → Prop) (x : A) : Prop :=
  ∀ p q c d, shape p c → shape q d → (∀ y, y ≠ x → c y = d y) →
    ∀ m, c x ≤ m → m ≤ d x → ∃ r, shape r (put c x m)

/-- **No hollow, one pull.** The assembled shape is filled along the axis `x`. If a group can step by
one cell along this axis, it can slide on as far as you like in the same direction. -/
theorem one_pull {shape : P → (A → Int) → Prop} {x : A} (full : Filled shape x)
    {S : P → Prop} {e : Int} (unit : e = 1 ∨ e = -1)
    (ok : Fits shape home) (step : Fits shape (push home S x e)) (n : Nat) :
    Fits shape (push home S x (e * n)) := by
  rw [Fits, legal_whole] at *
  -- a cell of the group that has a filled cell in front of it has a cell of the group there
  have next : ∀ p c, S p → shape p c → ∀ q d, shape q d → (∀ y, y ≠ x → c y = d y) →
      d x = c x + e → S q := by
    intro p c sp hc q d hd same ahead
    refine Classical.byContradiction fun sq => ?_
    have ne : p ≠ q := fun h => sq (h ▸ sp)
    refine step p q c d ne hc hd fun y => ?_
    by_cases yx : y = x
    · subst yx
      rw [push_in sp, push_out sq]
      show (0 : Int) + e + c y = 0 + d y
      omega
    · rw [push_side p yx, push_side q yx]
      show (0 : Int) + c y = 0 + d y
      rw [same y yx]
  -- so every filled cell in front of the group belongs to the group
  have all : ∀ n : Nat, ∀ p c, S p → shape p c → ∀ q d, shape q d → (∀ y, y ≠ x → c y = d y) →
      d x = c x + e * n → S q := by
    intro n
    induction n with
    | zero =>
      intro p c sp hc q d hd same ahead
      refine Classical.byContradiction fun sq => ?_
      refine ok p q c d (fun h => sq (h ▸ sp)) hc hd fun y => ?_
      show (0 : Int) + c y = 0 + d y
      by_cases yx : y = x
      · subst yx; simp at ahead; omega
      · rw [same y yx]
    | succ n ih =>
      intro p c sp hc q d hd same ahead
      have mid : ∃ r, shape r (put c x (c x + e * n)) := by
        have cast : e * ((n + 1 : Nat) : Int) = e * n + e := by
          rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
        rcases unit with rfl | rfl
        · exact full p q c d hc hd same _ (by omega) (by omega)
        · obtain ⟨r, hr⟩ := full q p d c hd hc (fun y yx => (same y yx).symm) (c x + -1 * n)
            (by omega) (by omega)
          refine ⟨r, ?_⟩
          have : put d x (c x + -1 * n) = put c x (c x + -1 * n) := by
            funext y
            by_cases yx : y = x
            · subst yx; rw [put_at, put_at]
            · rw [put_side _ _ yx, put_side _ _ yx, same y yx]
          rwa [← this]
      obtain ⟨r, hr⟩ := mid
      have sr : S r := ih p c sp hc r _ hr (fun y yx => (put_side c _ yx).symm) (put_at _ _ _)
      refine next r _ sr hr q d hd (fun y yx => by rw [put_side _ _ yx, same y yx]) ?_
      rw [put_at, ahead, Int.ofNat_succ, Int.mul_add, Int.mul_one, Int.add_assoc]
  intro p q c d ne hc hd hit
  have hitx := hit x
  have hits : ∀ y, y ≠ x → c y = d y := fun y yx => by
    have := hit y
    rw [push_side p yx, push_side q yx] at this
    have this : (0 : Int) + c y = 0 + d y := this
    omega
  by_cases sp : S p <;> by_cases sq : S q
  · rw [push_in sp, push_in sq] at hitx
    have hitx : (0 : Int) + e * n + c x = 0 + e * n + d x := hitx
    refine ok p q c d ne hc hd fun y => ?_
    show (0 : Int) + c y = 0 + d y
    by_cases yx : y = x
    · subst yx; omega
    · rw [hits y yx]
  · rw [push_in sp, push_out sq] at hitx
    have hitx : (0 : Int) + e * n + c x = 0 + d x := hitx
    exact sq (all n p c sp hc q d hd hits (by omega))
  · rw [push_out sp, push_in sq] at hitx
    have hitx : (0 : Int) + c x = 0 + e * n + d x := hitx
    exact sp (all n q d sq hd p c hc (fun y yx => (hits y yx).symm) (by omega))
  · rw [push_out sp, push_out sq] at hitx
    have hitx : (0 : Int) + c x = 0 + d x := hitx
    refine ok p q c d ne hc hd fun y => ?_
    show (0 : Int) + c y = 0 + d y
    by_cases yx : y = x
    · subst yx; omega
    · rw [hits y yx]

/-- All parts lie within `B` cells of the middle. -/
def Bounded (shape : P → (A → Int) → Prop) (B : Int) : Prop :=
  ∀ p c, shape p c → ∀ x, -B ≤ c x ∧ c x ≤ B

/-- So the group comes off with this one move. -/
theorem off_at_once {shape : P → (A → Int) → Prop} {x : A} (full : Filled shape x)
    {B : Nat} (small : Bounded shape B) {S : P → Prop} (some : ∃ p, S p) (rest : ∃ q, ¬ S q)
    {e : Int} (unit : e = 1 ∨ e = -1) (ok : Fits shape home)
    (step : Fits shape (push home S x e)) :
    ∃ h, Moves shape home 1 h ∧ Off shape h := by
  refine ⟨push home S x (e * (2 * B + 1 : Nat)), .more .none ⟨S, x, e, 2 * B + 1, unit, rfl,
    fun k _ => one_pull full unit ok step k⟩, ?_⟩
  rcases unit with rfl | rfl
  · refine ⟨S, x, some, rest, fun p q c d sp sq hc hd => ?_⟩
    rw [push_in sp, push_out sq]
    show (0 : Int) + d x < 0 + _ + c x
    have := small p c hc x
    have := small q d hd x
    omega
  · obtain ⟨q', nq⟩ := rest
    obtain ⟨p', sp'⟩ := some
    refine ⟨fun p => ¬ S p, x, ⟨q', nq⟩, ⟨p', fun h => h sp'⟩, fun p q c d np nnq hc hd => ?_⟩
    have sq : S q := Classical.byContradiction nnq
    rw [push_out np, push_in sq]
    show (0 : Int) + _ + d x < 0 + c x
    have := small p c hc x
    have := small q d hd x
    omega

/-- **The level of a filled shape is one.** The assembled shape is filled along every axis. If any
play of any length takes some group off, then a single move does. -/
theorem level_one {shape : P → (A → Int) → Prop} (full : ∀ x, Filled shape x)
    {B : Nat} (small : Bounded shape B) (ok : Fits shape home) {n : Nat} {h : P → A → Int}
    (play : Moves shape home n h) (off : Off shape h) :
    ∃ h', Moves shape home 1 h' ∧ Off shape h' := by
  refine Classical.byContradiction fun no => ?_
  -- otherwise all parts always move together
  have rigid : ∀ (n : Nat) (h : P → A → Int), Moves shape home n h → ∀ p q x, h p x = h q x := by
    intro n h play
    induction play with
    | none => intro _ _ _; rfl
    | @more _ h _ _ move ih =>
      obtain ⟨S, x, e, m, unit, rfl, free⟩ := move
      by_cases mixed : (∃ p, S p) ∧ (∃ q, ¬ S q) ∧ 1 ≤ m
      · obtain ⟨some, rest, pos⟩ := mixed
        refine absurd (off_at_once (full x) small some rest unit ok ?_) no
        have one := free 1 pos
        rw [Fits, legal_whole] at one ⊢
        intro p q c d ne hc hd hit
        refine one p q c d ne hc hd fun y => ?_
        have hy := hit y
        have same := ih p q y
        have cast : e * ((1 : Nat) : Int) = e := by omega
        rw [cast, push_from_home h, push_from_home h S x e q]
        omega
      · intro p q y
        have := ih p q y
        unfold push
        by_cases yx : y = x
        · subst yx
          by_cases m0 : m = 0
          · subst m0
            have cast : e * ((0 : Nat) : Int) = 0 := by omega
            rw [cast]
            split <;> split <;> omega
          · have all : ∀ p q, S p → S q := fun p q sp =>
              Classical.byContradiction fun sq => mixed ⟨⟨p, sp⟩, ⟨q, sq⟩, by omega⟩
            by_cases sp : S p
            · rw [if_pos ⟨sp, rfl⟩, if_pos ⟨all p q sp, rfl⟩, this]
            · rw [if_neg fun t => sp t.1, if_neg fun t => sp (all q p t.1), this]
        · rw [if_neg fun t => yx t.2, if_neg fun t => yx t.2, this]
  obtain ⟨S, x, some, rest, apart⟩ := off
  refine no ⟨home, .more .none ⟨S, x, 1, 0, Or.inl rfl, ?_, fun k hk => ?_⟩, S, x, some, rest, ?_⟩
  · simp [push_zero]
  · have : k = 0 := by omega
    subst this
    simpa [push_zero] using ok
  · intro p q c d sp sq hc hd
    have := apart p q c d sp sq hc hd
    have := rigid n h play p q x
    show (0 : Int) + d x < 0 + c x
    omega


/-! ### Two parts and one hollow cube -/

/-- The assembled parts fill a rectangular block except for the single cell `w`. -/
def OneHole (shape : P → (A → Int) → Prop) (lo hi : A → Int) (w : A → Int) : Prop :=
  ∀ c, (∃ p, shape p c) ↔ (∀ x, lo x ≤ c x ∧ c x ≤ hi x) ∧ c ≠ w

section Two

variable {shape : Bool → (A → Int) → Prop}

/-- How far the part `true` has moved against the part `false`. -/
def lead (g : Bool → A → Int) : A → Int := fun x => g true x - g false x

/-- The two parts do not collide when `true` leads by `d`. -/
def Free (shape : Bool → (A → Int) → Prop) (d : A → Int) : Prop :=
  ∀ a b, shape true a → shape false b → ¬ ∀ x, d x + a x = b x

theorem fits_free {g : Bool → A → Int} : Fits shape g ↔ Free shape (lead g) := by
  rw [Fits, legal_whole]
  constructor
  · intro ok a b ha hb hit
    refine ok true false a b (by simp) ha hb fun x => ?_
    have := hit x
    unfold lead at this
    omega
  · intro ok p q c d ne hc hd hit
    cases p <;> cases q
    · exact ne rfl
    · refine ok d c hd hc fun x => ?_
      have := hit x
      unfold lead
      omega
    · refine ok c d hc hd fun x => ?_
      have := hit x
      unfold lead
      omega
    · exact ne rfl

open Classical in
/-- The lead `d` and `n` cells more along `x`. -/
noncomputable def ahead (d : A → Int) (x : A) (n : Int) : A → Int :=
  fun y => if y = x then d y + n else d y

theorem ahead_at (d : A → Int) (x : A) (n : Int) : ahead d x n x = d x + n := if_pos rfl

theorem ahead_side (d : A → Int) {x y : A} (n : Int) (h : y ≠ x) : ahead d x n y = d y := if_neg h

theorem ahead_zero (d : A → Int) (x : A) : ahead d x 0 = d := by
  funext y
  unfold ahead
  split <;> omega

theorem ahead_ahead (d : A → Int) (x : A) (m n : Int) :
    ahead (ahead d x m) x n = ahead d x (m + n) := by
  funext y
  unfold ahead
  split <;> omega

theorem lead_push (g : Bool → A → Int) (x : A) (n : Int) :
    lead (push g (· = true) x n) = ahead (lead g) x n := by
  funext y
  unfold lead
  rw [push_out (S := (· = true)) (p := false) (by simp)]
  by_cases yx : y = x
  · subst yx
    rw [push_in (S := (· = true)) (p := true) rfl, ahead_at]
    omega
  · rw [push_side _ yx, ahead_side _ _ yx]

/-- Everything that can be reached by single steps of the lead. -/
inductive Path (shape : Bool → (A → Int) → Prop) : (A → Int) → Prop
  | home : Path shape fun _ => 0
  | step {d x e} : Path shape d → (e = 1 ∨ e = -1) → Free shape (ahead d x e) →
      Path shape (ahead d x e)

theorem moves_path {n : Nat} {g : Bool → A → Int} (play : Moves shape home n g) :
    Path shape (lead g) := by
  induction play with
  | none =>
    have : lead (home : Bool → A → Int) = fun _ => 0 := by funext _; simp [lead, home]
    rw [this]
    exact .home
  | @more _ g _ _ move ih =>
    obtain ⟨S, x, e, m, unit, rfl, free⟩ := move
    -- the change of the lead is the same for every step of the slide
    have change : ∃ f : Int, (f = e ∨ f = 0 ∨ f = -e) ∧
        ∀ k : Nat, lead (push g S x (e * k)) = ahead (lead g) x (f * k) := by
      by_cases st : S true <;> by_cases sf : S false
      · refine ⟨0, by omega, fun k => funext fun y => ?_⟩
        unfold lead ahead push
        by_cases yx : y = x <;> simp [st, sf, yx] <;> omega
      · refine ⟨e, by omega, fun k => funext fun y => ?_⟩
        unfold lead ahead push
        by_cases yx : y = x <;> simp [st, sf, yx] <;> omega
      · refine ⟨-e, by omega, fun k => funext fun y => ?_⟩
        unfold lead ahead push
        have : -e * (k : Int) = -(e * k) := Int.neg_mul _ _
        by_cases yx : y = x <;> simp [st, sf, yx] <;> omega
      · refine ⟨0, by omega, fun k => funext fun y => ?_⟩
        unfold lead ahead push
        by_cases yx : y = x <;> simp [st, sf, yx]
    obtain ⟨f, hf, change⟩ := change
    have go : ∀ k : Nat, k ≤ m → Path shape (ahead (lead g) x (f * k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have : f * ((0 : Nat) : Int) = 0 := by omega
        rw [this, ahead_zero]
        exact ih
      | succ k more =>
        intro hk
        by_cases f0 : f = 0
        · subst f0
          rw [Int.zero_mul, ahead_zero]
          exact ih
        · have cast : f * ((k + 1 : Nat) : Int) = f * k + f := by
            rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
          have ok := fits_free.1 (free (k + 1) hk)
          rw [change, cast, ← ahead_ahead] at ok
          rw [cast, ← ahead_ahead]
          exact .step (more (by omega)) (by omega) ok
    rw [change]
    exact go m (Nat.le_refl m)

/-- **The key step.** The parts fill a block with one hollow cube, and the part `true` can step by
`e` along `x` at home. Once it has gone forward along `x` and then sideways by one cell, nothing
holds it any more. It can slide on along `x` as far as you like. -/
theorem free_after_side {lo hi w : A → Int} (block : OneHole shape lo hi w)
    {x y : A} (yx : y ≠ x) {e f : Int} (unit : e = 1 ∨ e = -1) (side : f = 1 ∨ f = -1)
    (start : Free shape (ahead (fun _ => 0) x e)) {i : Nat}
    (ok : Free shape (ahead (ahead (fun _ => 0) x (e * i)) y f)) (n : Nat) :
    Free shape (ahead (ahead (ahead (fun _ => 0) x (e * i)) y f) x (e * n)) := by
  intro a b ha hb hit
  have hx : e * i + e * n + a x = b x := by
    have := hit x
    rw [ahead_at, ahead_side _ _ (Ne.symm yx), ahead_at] at this
    omega
  have hy : f + a y = b y := by
    have := hit y
    rw [ahead_side _ _ yx, ahead_at, ahead_side _ _ yx] at this
    omega
  have hz : ∀ z, z ≠ x → z ≠ y → a z = b z := fun z zx zy => by
    have := hit z
    rw [ahead_side _ _ zx, ahead_side _ _ zy, ahead_side _ _ zx] at this
    omega
  have ina := ((block a).1 ⟨_, ha⟩).1
  have inb := ((block b).1 ⟨_, hb⟩).1
  -- a step at home from the part `true` never hits the part `false`
  have keep : ∀ c d, shape true c → shape false d → d x = c x + e →
      (∀ z, z ≠ x → c z = d z) → False := by
    intro c d hc hd h1 h2
    refine start c d hc hd fun z => ?_
    by_cases zx : z = x
    · subst zx
      rw [ahead_at]
      omega
    · rw [ahead_side _ _ zx, h2 z zx]
      omega
  by_cases wa : ∀ z, z ≠ x → w z = a z
  · -- the hollow is not in the line of `b`, so `false` fills this line backwards
    have down : ∀ m : Nat, m ≤ n → shape false (put b x (b x - e * m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : put b x (b x - e * ((0 : Nat) : Int)) = b := by
          funext z
          by_cases zx : z = x
          · subst zx; rw [put_at]; omega
          · rw [put_side _ _ zx]
        rw [this]
        exact hb
      | succ m ih =>
        intro hm
        have cast : e * ((m + 1 : Nat) : Int) = e * m + e := by
          rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
        obtain ⟨r, hr⟩ : ∃ r, shape r (put b x (b x - e * (m + 1 : Nat))) := by
          refine (block _).2 ⟨fun z => ?_, fun h => ?_⟩
          · by_cases zx : z = x
            · subst zx
              rw [put_at]
              have := ina z
              have := inb z
              rcases unit with rfl | rfl <;> omega
            · rw [put_side _ _ zx]
              exact inb z
          · have h1 := congrFun h y
            rw [put_side _ _ yx, wa y yx] at h1
            omega
        cases r
        · exact hr
        · exact (keep _ _ hr (ih (by omega)) (by rw [put_at, put_at]; omega)
            fun z zx => by rw [put_side _ _ zx, put_side _ _ zx]).elim
    refine ok a _ ha (down n (Nat.le_refl n)) fun z => ?_
    by_cases zx : z = x
    · subst zx
      rw [ahead_side _ _ (Ne.symm yx), ahead_at, put_at]
      omega
    · rw [put_side _ _ zx]
      have := hit z
      rw [ahead_side _ _ zx] at this
      exact this
  · -- the hollow is not in the line of `a`, so `true` fills this line forwards
    have up : ∀ m : Nat, m ≤ n → shape true (put a x (a x + e * m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : put a x (a x + e * ((0 : Nat) : Int)) = a := by
          funext z
          by_cases zx : z = x
          · subst zx; rw [put_at]; omega
          · rw [put_side _ _ zx]
        rw [this]
        exact ha
      | succ m ih =>
        intro hm
        have cast : e * ((m + 1 : Nat) : Int) = e * m + e := by
          rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
        obtain ⟨r, hr⟩ : ∃ r, shape r (put a x (a x + e * (m + 1 : Nat))) := by
          refine (block _).2 ⟨fun z => ?_, fun h => ?_⟩
          · by_cases zx : z = x
            · subst zx
              rw [put_at]
              have := ina z
              have := inb z
              rcases unit with rfl | rfl <;> omega
            · rw [put_side _ _ zx]
              exact ina z
          · exact wa fun z zx => by rw [← h, put_side _ _ zx]
        cases r
        · exact (keep _ _ (ih (by omega)) hr (by rw [put_at, put_at]; omega)
            fun z zx => by rw [put_side _ _ zx, put_side _ _ zx]).elim
        · exact hr
    refine ok _ b (up n (Nat.le_refl n)) hb fun z => ?_
    by_cases zx : z = x
    · subst zx
      rw [ahead_side _ _ (Ne.symm yx), ahead_at, put_at]
      omega
    · rw [put_side _ _ zx]
      have := hit z
      rw [ahead_side _ _ zx] at this
      exact this

end Two

/-- **Two parts and one hollow cube: at most three moves.** Two parts fill a rectangular block
except for one cell. If they come apart at all, they come apart in at most three moves. The block
can have any size and any number of axes. -/
theorem two_parts_one_hole {shape : Bool → (A → Int) → Prop} {lo hi w : A → Int}
    (block : OneHole shape lo hi w) (ok : Fits shape home) {B : Nat} (small : Bounded shape B)
    {n : Nat} {h : Bool → A → Int} (play : Moves shape home n h) (off : Off shape h) :
    ∃ k h', k ≤ 3 ∧ Moves shape home k h' ∧ Off shape h' := by
  have move : ∀ (g : Bool → A → Int) (x : A) (e : Int) (n : Nat), (e = 1 ∨ e = -1) →
      (∀ k : Nat, k ≤ n → Free shape (ahead (lead g) x (e * k))) →
      Move shape g (push g (· = true) x (e * n)) := fun g x e n unit free =>
    ⟨(· = true), x, e, n, unit, rfl, fun k hk => fits_free.2 (by rw [lead_push]; exact free k hk)⟩
  have lead0 : lead (home : Bool → A → Int) = fun _ => 0 := by funext _; simp [lead, home]
  -- being off depends on the lead only
  have offs : ∀ g g' : Bool → A → Int, lead g = lead g' → Off shape g → Off shape g' := by
    intro g g' same o
    obtain ⟨S, x, some, rest, apart⟩ := o
    refine ⟨S, x, some, rest, ?_⟩
    intro p q c d sp sq hc hd
    have := apart p q c d sp sq hc hd
    have l := congrFun same x
    unfold lead at l
    cases p with
    | false => cases q with
      | false => exact absurd sp sq
      | true => omega
    | true => cases q with
      | false => omega
      | true => exact absurd sp sq
  refine Classical.byContradiction fun no => ?_
  -- otherwise the parts never leave the line on which they started
  have line : ∀ d, Path shape d → d = (fun _ => 0) ∨ ∃ (x : A) (e : Int) (i : Nat),
      (e = 1 ∨ e = -1) ∧ 1 ≤ i ∧ d = ahead (fun _ => 0) x (e * i) ∧
      ∀ k : Nat, k ≤ i → Free shape (ahead (fun _ => 0) x (e * k)) := by
    intro d path
    have ok0 : Free shape (fun _ => 0) := by rw [← lead0]; exact fits_free.1 ok
    induction path with
    | home => exact Or.inl rfl
    | @step d y f _ side free ih =>
      rcases ih with rfl | ⟨x, e, i, unit, pos, rfl, all⟩
      · refine Or.inr ⟨y, f, 1, side, Nat.le_refl 1, by rw [show f * ((1 : Nat) : Int) = f by omega],
          fun k hk => ?_⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · rw [show f * ((0 : Nat) : Int) = 0 by omega, ahead_zero]
          exact ok0
        · rw [show f * ((1 : Nat) : Int) = f by omega]
          exact free
      · by_cases yx : y = x
        · subst yx
          by_cases fe : f = e
          · subst fe
            have cast : f * ((i + 1 : Nat) : Int) = f * i + f := by
              rw [Int.ofNat_succ, Int.mul_add, Int.mul_one]
            rw [ahead_ahead, ← cast] at free ⊢
            refine Or.inr ⟨y, f, i + 1, unit, by omega, rfl, fun k hk => ?_⟩
            rcases (by omega : k ≤ i ∨ k = i + 1) with h | rfl
            · exact all k h
            · exact free
          · have back : f = -e := by omega
            subst back
            have cast : e * (i : Int) + -e = e * ((i - 1 : Nat) : Int) := by
              rw [Int.ofNat_sub pos, Int.mul_sub]; omega
            rw [ahead_ahead, cast]
            by_cases one : i = 1
            · subst one
              refine Or.inl ?_
              rw [show e * ((1 - 1 : Nat) : Int) = 0 by simp, ahead_zero]
            · exact Or.inr ⟨y, e, i - 1, unit, by omega, rfl, fun k hk => all k (by omega)⟩
        · -- a step to the side: three moves are enough
          refine (no ?_).elim
          have start := all 1 pos
          rw [show e * ((1 : Nat) : Int) = e by omega] at start
          have slide := free_after_side block yx unit side start free
          let g1 : Bool → A → Int := push home (· = true) x (e * i)
          let g2 : Bool → A → Int := push g1 (· = true) y (f * (1 : Nat))
          let g3 : Bool → A → Int :=
            push g2 (· = true) x (e * (i + (2 * B + 1) : Nat))
          have l1 : lead g1 = ahead (fun _ => 0) x (e * i) := by rw [lead_push, lead0]
          have l2 : lead g2 = ahead (ahead (fun _ => 0) x (e * i)) y f := by
            rw [lead_push, l1, show f * ((1 : Nat) : Int) = f by omega]
          refine ⟨3, g3, Nat.le_refl 3, .more (h := g2) (.more (h := g1) (.more (h := home) .none ?_) ?_) ?_, ?_⟩
          · refine move home x e i unit fun k hk => ?_
            rw [lead0]
            exact all k hk
          · refine move g1 y f 1 side fun k hk => ?_
            rw [l1]
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
            · rw [show f * ((0 : Nat) : Int) = 0 by omega, ahead_zero]
              exact all i (Nat.le_refl i)
            · rw [show f * ((1 : Nat) : Int) = f by omega]
              exact free
          · refine move g2 x e _ unit fun k _ => ?_
            rw [l2]
            exact slide k
          · have lx : g3 true x - g3 false x = e * i + e * (i + (2 * B + 1) : Nat) := by
              have : lead g3 x = (fun _ => 0 : A → Int) x + e * i + e * (i + (2 * B + 1) : Nat) := by
                rw [lead_push, l2, ahead_at, ahead_side _ _ (Ne.symm yx), ahead_at]
              have this : g3 true x - g3 false x = 0 + e * i + e * (i + (2 * B + 1) : Nat) := this
              omega
            rcases unit with rfl | rfl
            · refine ⟨(· = true), x, ⟨true, rfl⟩, ⟨false, by simp⟩, ?_⟩
              intro p q c d sp sq hc hd
              have sq : q = false := by simpa using sq
              subst sp sq
              have := small _ c hc x
              have := small _ d hd x
              omega
            · refine ⟨(· = false), x, ⟨false, rfl⟩, ⟨true, by simp⟩, ?_⟩
              intro p q c d sp sq hc hd
              have sq : q = true := by simpa using sq
              subst sp sq
              have := small _ c hc x
              have := small _ d hd x
              omega
  rcases line _ (moves_path play) with h0 | ⟨x, e, i, unit, _, hd, all⟩
  · exact no ⟨0, home, by omega, .none, offs h home (by rw [h0, lead0]) off⟩
  · refine no ⟨1, _, by omega, .more .none (move home x e i unit fun k hk => ?_), offs h _ ?_ off⟩
    · rw [lead0]
      exact all k hk
    · rw [lead_push, lead0, hd]

/-! ### Three parts and one hollow cube: any number of moves -/

inductive Axis
  | x
  | y
  | z

open Axis

/-- The cell at the place `(a, b, c)`. -/
def cell (a b c : Int) : Axis → Int
  | x => a
  | y => b
  | z => c

inductive Part
  | slider
  | base
  | lid
  deriving DecidableEq

open Part

/-- The slider. Its foot is the right half of the floor. On the next level it has a wall at `a = 0`,
two long rails in rows 0 and 3, and `m` teeth. The teeth stand in turn in row 1 and in row 2. -/
def Slider (m a b c : Int) : Prop :=
  (c = 0 ∧ 0 ≤ a ∧ a < 2 * m ∧ 0 ≤ b ∧ b ≤ 5) ∨
  (c = 1 ∧ a = 0 ∧ 0 ≤ b ∧ b ≤ 3) ∨
  (c = 1 ∧ -(2 * m) ≤ a ∧ a < 0 ∧ (b = 0 ∨ b = 3)) ∨
  (c = 1 ∧ -(2 * m) ≤ a ∧ a < 0 ∧ a % 4 = 2 ∧ b = 1) ∨
  (c = 1 ∧ -(2 * m) ≤ a ∧ a < 0 ∧ a % 4 = 0 ∧ b = 2)

/-- The base without its hook. It is the left half of the floor, a pin that stands in the track of
the slider, and a bar in row 4 that lies over both halves of the floor. -/
def Base (m a b c : Int) : Prop :=
  (c = 0 ∧ -(2 * m) ≤ a ∧ a < 0 ∧ 0 ≤ b ∧ b ≤ 5) ∨
  (c = 1 ∧ a = -1 ∧ b = 1) ∨
  (c = 1 ∧ -(2 * m) ≤ a ∧ a < 2 * m ∧ b = 4)

/-- The hook of the base: a post of two cells with one cell to the side at its top. -/
def HookCell (a b c : Int) : Prop :=
  a = -1 ∧ ((b = 4 ∧ (c = 2 ∨ c = 3)) ∨ (b = 5 ∧ c = 3))

/-- A block of `4m` by 6 by `t` cells. -/
def Block (m t a b c : Int) : Prop :=
  -(2 * m) ≤ a ∧ a < 2 * m ∧ 0 ≤ b ∧ b ≤ 5 ∧ 0 ≤ c ∧ c < t

/-- The single hollow cube. It lies under the tip of the hook. -/
def Hollow (a b c : Int) : Prop := a = -1 ∧ b = 5 ∧ c = 2

/-- **The latched block.** Three parts in a block of `4m` by 6 by 4. The lid is everything that the
slider, the base and the hollow cube leave. -/
def latched (m : Int) : Part → (Axis → Int) → Prop
  | slider, c => Slider m (c x) (c y) (c z)
  | base, c => Base m (c x) (c y) (c z) ∨ HookCell (c x) (c y) (c z)
  | lid, c => Block m 4 (c x) (c y) (c z) ∧ ¬ Slider m (c x) (c y) (c z) ∧
      ¬ Base m (c x) (c y) (c z) ∧ ¬ HookCell (c x) (c y) (c z) ∧ ¬ Hollow (c x) (c y) (c z)

/-- **The plain block.** The same three parts without the hook, in a block of `4m` by 6 by 3 that
is filled completely. -/
def plain (m : Int) : Part → (Axis → Int) → Prop
  | slider, c => Slider m (c x) (c y) (c z)
  | base, c => Base m (c x) (c y) (c z)
  | lid, c => Block m 3 (c x) (c y) (c z) ∧ ¬ Slider m (c x) (c y) (c z) ∧
      ¬ Base m (c x) (c y) (c z)

/-! #### The slider and the base -/

/-- The slider has moved by `i` along `x` and by `-q` along `y` against the base, and `v` moves
were enough for that. -/
def Track (i q v : Int) : Prop :=
  (q = 0 ∨ q = 1) ∧
  ((i % 2 = 1 ∧ i + 1 ≤ v ∧ (i % 4 = 1 → q = 1) ∧ (i % 4 = 3 → q = 0)) ∨
   (i % 2 = 0 ∧ i ≤ v ∧ (i % 4 = 0 ∧ q = 1 → i + 1 ≤ v) ∧ (i % 4 = 2 ∧ q = 0 → i + 1 ≤ v)))

/-- The slider, shifted by `(i, j, k)`, does not hit the base. -/
def Clear (m i j k : Int) : Prop :=
  ∀ a b c, Slider m a b c → ¬ Base m (a + i) (b + j) (c + k)

theorem clear_track {m i q : Int} (hm : 1 ≤ m) (h0 : 0 ≤ i) (h1 : i < 2 * m) {j k : Int}
    (hj : j = -q) (hk : k = 0) (hq : q = 0 ∨ q = 1) (ok : Clear m i j k) :
    (i % 4 = 1 → q = 1) ∧ (i % 4 = 3 → q = 0) := by
  subst hj hk
  constructor
  · intro h
    have := ok (-1 - i) 1 1
    unfold Slider Base at this
    omega
  · intro h
    have := ok (-1 - i) 2 1
    unfold Slider Base at this
    omega

theorem not_up {m i q : Int} (h0 : 0 ≤ i) (h1 : i < 2 * m) (hq : q = 0 ∨ q = 1) :
    ¬ Clear m i (-q) 1 := by
  intro ok
  have := ok (2 * m - 1 - i) (4 + q) 0
  unfold Slider Base at this
  omega

theorem not_down {m i q : Int} (h0 : 0 ≤ i) (h1 : i < 2 * m) (hq : q = 0 ∨ q = 1) :
    ¬ Clear m i (-q) (-1) := by
  intro ok
  have := ok (-(2 * m)) 3 1
  unfold Slider Base at this
  omega

theorem not_left {m q : Int} (hm : 1 ≤ m) (hq : q = 0 ∨ q = 1) : ¬ Clear m (-1) (-q) 0 := by
  intro ok
  have := ok 0 1 0
  unfold Slider Base at this
  omega

theorem not_side {m i : Int} (h0 : 0 ≤ i) (h1 : i < 2 * m) : ¬ Clear m i 1 0 := by
  intro ok
  have := ok (-(2 * m)) 3 1
  unfold Slider Base at this
  omega

theorem not_side' {m i : Int} (h0 : 0 ≤ i) (h1 : i < 2 * m) : ¬ Clear m i (-2) 0 := by
  intro ok
  have := ok (-1 - i) 3 1
  unfold Slider Base at this
  omega

/-- One straight move of the slider against the base adds at most one to the number of moves. -/
theorem one_more {m i q v f : Int} (hm : 1 ≤ m) (h0 : 0 ≤ i) (hv : v + 1 < 2 * m)
    (t : Track i q v) (unit : f = 1 ∨ f = -1) (w : Axis) (n : Nat)
    (ok : ∀ k : Nat, k ≤ n → Clear m (i + cell 1 0 0 w * (f * k)) (-q + cell 0 1 0 w * (f * k))
      (cell 0 0 1 w * (f * k))) :
    ∃ i' q', i + cell 1 0 0 w * (f * n) = i' ∧ -q + cell 0 1 0 w * (f * n) = -q' ∧
      cell 0 0 1 w * (f * n) = 0 ∧ 0 ≤ i' ∧ Track i' q' (v + 1) := by
  have iv : i ≤ v := by unfold Track at t; omega
  have hq : q = 0 ∨ q = 1 := t.1
  by_cases n0 : n = 0
  · subst n0
    refine ⟨i, q, by simp, by simp, by simp, h0, ?_⟩
    unfold Track at t ⊢
    omega
  cases w with
  | z =>
    have o := ok 1 (by omega)
    simp only [cell, Int.zero_mul, Int.one_mul, Int.add_zero] at o
    rcases unit with rfl | rfl
    · exact absurd o (not_up h0 (by omega) hq)
    · exact absurd o (not_down h0 (by omega) hq)
  | y =>
    have o1 := ok 1 (by omega)
    simp only [cell, Int.zero_mul, Int.one_mul, Int.add_zero] at o1
    have n1 : n = 1 := by
      refine Classical.byContradiction fun ne => ?_
      have o2 := ok 2 (by omega)
      simp only [cell, Int.zero_mul, Int.one_mul, Int.add_zero] at o2
      rcases unit with rfl | rfl <;> rcases hq with rfl | rfl
      · exact not_side h0 (by omega) o1
      · exact not_side h0 (by omega) o2
      · exact not_side' h0 (by omega) o2
      · exact not_side' h0 (by omega) o1
    subst n1
    refine ⟨i, q - f, by simp [cell], by simp [cell]; omega, by simp [cell], h0, ?_⟩
    have q' : q - f = 0 ∨ q - f = 1 := by
      rcases unit with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd o1 (not_side h0 (by omega))
      · omega
      · omega
      · exact absurd o1 (not_side' h0 (by omega))
    have c := clear_track (q := q - f) hm h0 (by omega) (by omega) rfl q' o1
    unfold Track at t ⊢
    omega
  | x =>
    simp only [cell, Int.zero_mul, Int.one_mul, Int.add_zero] at ok
    refine ⟨i + f * n, q, by simp [cell], by simp [cell], by simp [cell], ?_, ?_⟩
    · refine Classical.byContradiction fun neg => ?_
      have back : f = -1 := by rcases unit with rfl | rfl <;> omega
      subst back
      have o := ok (i + 1).toNat (by omega)
      have e : i + -1 * (((i + 1).toNat : Nat) : Int) = -1 := by omega
      rw [e] at o
      exact not_left hm hq o
    · have stop : ∀ s : Int, 0 ≤ s → s < 2 * m → (∃ k : Nat, k ≤ n ∧ i + f * k = s) →
          (s % 4 = 1 → q = 1) ∧ (s % 4 = 3 → q = 0) := by
        intro s s0 s1 ⟨k, hk, e⟩
        have o := ok k hk
        rw [e] at o
        exact clear_track hm s0 s1 rfl rfl hq o
      rcases unit with rfl | rfl
      · -- forward: the next tooth in this row stops the pin
        have a1 : ∀ s : Int, i ≤ s → s ≤ i + n → s < 2 * m →
            (s % 4 = 1 → q = 1) ∧ (s % 4 = 3 → q = 0) := fun s h h' h'' =>
          stop s (by omega) h'' ⟨(s - i).toNat, by omega, by omega⟩
        have b1 := a1 (i + 1)
        have b2 := a1 (i + 2)
        have b3 := a1 (i + 3)
        unfold Track at t ⊢
        omega
      · have c := stop (i + -1 * n)
        unfold Track at t ⊢
        by_cases neg : 0 ≤ i + -1 * (n : Int)
        · have c := c neg (by omega) ⟨n, Nat.le_refl n, rfl⟩
          omega
        · refine absurd (ok (i + 1).toNat (by omega)) ?_
          have e : i + -1 * (((i + 1).toNat : Nat) : Int) = -1 := by omega
          rw [e]
          exact not_left hm hq
end NoHollow
