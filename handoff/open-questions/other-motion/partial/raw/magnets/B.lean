-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
namespace Magnets
open Motion
variable {n k : Nat}

/-! ### Magnets that only attract -/

/-- Everything that is on in `m` is also on in `r`. -/
def Under (m r : Fin k → Bool) : Prop := ∀ i, m i = true → r i = true

theorem Under.refl (m : Fin k → Bool) : Under m m := fun _ h => h

theorem Under.trans {a b c : Fin k → Bool} (h : Under a b) (h' : Under b c) : Under a c :=
  fun i e => h' i (h i e)

theorem Under.both {a b : Fin k → Bool} (h : Under a b) (h' : Under b a) : a = b := by
  funext i
  have h := h i
  have h' := h' i
  cases e : a i <;> cases e' : b i <;> simp_all

theorem Under.bit {a b : Fin k → Bool} (h : Under a b) (i : Fin k) : bit (a i) ≤ bit (b i) := by
  have h := h i
  cases e : a i <;> cases e' : b i <;> simp_all <;> decide

theorem under_flip_on {m : Fin k → Bool} {i : Fin k} (h : m i = false) : Under m (flip m i) := by
  intro j e
  by_cases hj : j = i
  · rw [hj, h] at e; exact absurd e (by decide)
  · rw [flip_other m hj]; exact e

theorem under_flip_off {m : Fin k → Bool} {i : Fin k} (h : m i = true) : Under (flip m i) m := by
  intro j e
  by_cases hj : j = i
  · rw [hj]; exact h
  · rw [flip_other m hj] at e; exact e

/-- No two magnets push each other off. -/
def Board.Attracts (B : Board n k) : Prop := ∀ i j, 0 ≤ B.pair i j

/-- No plate pushes a magnet off. -/
def Board.Helps (B : Board n k) : Prop := ∀ i j, 0 ≤ B.pull i j

/-- The part of the push that comes from the plates. -/
def Board.hand (B : Board n k) (x : Fin n → Bool) (i : Fin k) : Int :=
  sum fun j => B.pull i j * bit (x j)

theorem Board.Helps.mono {B : Board n k} (h : B.Helps) {x y : Fin n → Bool} (le : Under x y)
    (i : Fin k) : B.hand x i ≤ B.hand y i :=
  sum_le fun j => Int.mul_le_mul_of_nonneg_left (le.bit j) (h i j)

theorem Board.Attracts.mono {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (hand : B.hand x i ≤ B.hand y i) (le : Under m r) :
    B.push x m i ≤ B.push y r i :=
  Int.add_le_add hand (sum_le fun j => Int.mul_le_mul_of_nonneg_left (le.bit j) (h i j))

/-- **No passing, from below.** A state below a state of rest stays below it while it settles. -/
theorem Board.Attracts.below {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (rest : B.Rest y r) (hand : B.hand x i ≤ B.hand y i)
    (le : Under m r) (w : B.Wants x m i) : Under (flip m i) r := by
  rcases w with ⟨e, w⟩ | ⟨e, _⟩
  · intro j hj
    by_cases c : j = i
    · subst c
      have := h.mono hand le
      cases e' : r j with
      | true => rfl
      | false => exact absurd (Or.inl ⟨e', by omega⟩) (rest j)
    · rw [flip_other m c] at hj
      exact le j hj
  · exact (under_flip_off e).trans le

/-- **No passing, from above.** -/
theorem Board.Attracts.above {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (rest : B.Rest y r) (hand : B.hand y i ≤ B.hand x i)
    (le : Under r m) (w : B.Wants x m i) : Under r (flip m i) := by
  rcases w with ⟨e, _⟩ | ⟨e, w⟩
  · exact le.trans (under_flip_on e)
  · intro j hj
    by_cases c : j = i
    · subst c
      have := h.mono hand le
      exact absurd (Or.inr ⟨hj, by omega⟩) (rest j)
    · rw [flip_other m c]
      exact le j hj

theorem Board.Attracts.settle_below {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' r : Fin k → Bool} {c : Nat} (rest : B.Rest x r) (le : Under m r)
    (p : B.Settle x m c m') : Under m' r := by
  induction p with
  | stay => exact le
  | flip _ w ih => exact h.below rest (Int.le_refl _) ih w

theorem Board.Attracts.settle_above {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' r : Fin k → Bool} {c : Nat} (rest : B.Rest x r) (le : Under r m)
    (p : B.Settle x m c m') : Under r m' := by
  induction p with
  | stay => exact le
  | flip _ w ih => exact h.above rest (Int.le_refl _) ih w

/-- Nothing wants to go off. -/
def Board.Rising (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = true → B.down i ≤ B.push x m i

/-- Nothing wants to go on. -/
def Board.Falling (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = false → B.push x m i < B.up i

theorem Board.Attracts.rising {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' : Fin k → Bool} {c : Nat} (r : B.Rising x m) (p : B.Settle x m c m') :
    B.Rising x m' ∧ Under m m' := by
  induction p with
  | stay => exact ⟨r, .refl m⟩
  | @flip _ m' i _ w ih =>
    obtain ⟨r, le⟩ := ih
    rcases w with ⟨e, w⟩ | ⟨e, w⟩
    · refine ⟨fun j hj => ?_, le.trans (under_flip_on e)⟩
      have mono := h.mono (x := x) (y := x) (i := j) (Int.le_refl _) (under_flip_on e)
      by_cases hj' : j = i
      · subst hj'
        have := B.gap j
        omega
      · rw [flip_other m' hj'] at hj
        have := r j hj
        omega
    · have := r i e
      omega

theorem Board.Attracts.falling {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' : Fin k → Bool} {c : Nat} (r : B.Falling x m) (p : B.Settle x m c m') :
    B.Falling x m' ∧ Under m' m := by
  induction p with
  | stay => exact ⟨r, .refl m⟩
  | @flip _ m' i _ w ih =>
    obtain ⟨r, le⟩ := ih
    rcases w with ⟨e, w⟩ | ⟨e, w⟩
    · have := r i e
      omega
    · refine ⟨fun j hj => ?_, (under_flip_off e).trans le⟩
      have mono := h.mono (x := x) (y := x) (i := j) (Int.le_refl _) (under_flip_off e)
      by_cases hj' : j = i
      · subst hj'
        have := B.gap j
        omega
      · rw [flip_other m' hj'] at hj
        have := r j hj
        omega

/-- The result of settling does not depend on the order of the flips. -/
def Board.Sure (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ a b c d, B.Settle x m c a → B.Rest x a → B.Settle x m d b → B.Rest x b → a = b

theorem Board.Attracts.sure_up {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m : Fin k → Bool} (r : B.Rising x m) : B.Sure x m := fun _ _ _ _ p ra q rb =>
  (h.settle_below rb (h.rising r q).2 p).both (h.settle_below ra (h.rising r p).2 q)

theorem Board.Attracts.sure_down {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m : Fin k → Bool} (r : B.Falling x m) : B.Sure x m := fun _ _ _ _ p ra q rb =>
  (h.settle_above ra (h.falling r p).2 q).both (h.settle_above rb (h.falling r q).2 p)

/-- All plates push in one direction while `x` is changed into `y`. -/
def Board.OneWay (B : Board n k) (x y : Fin n → Bool) : Prop :=
  (∀ i, B.hand x i ≤ B.hand y i) ∨ ∀ i, B.hand y i ≤ B.hand x i

/-- **Attraction makes the result sure.** The magnets rest. Then the hand moves plates, and the
pushes on all magnets change in one direction. The magnets settle to the same state in any
order. -/
theorem Board.Attracts.sure {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m : Fin k → Bool} (rest : B.Rest x m) (one : B.OneWay x y) : B.Sure y m := by
  rcases one with up | down
  · refine h.sure_up fun i e => ?_
    have := h.mono (up i) (.refl m)
    have := Int.not_lt.1 fun w => rest i (.inr ⟨e, w⟩)
    omega
  · refine h.sure_down fun i e => ?_
    have := h.mono (down i) (.refl m)
    have := Int.not_le.1 fun w => rest i (.inl ⟨e, w⟩)
    omega

theorem abs_low (a : Int) : a ≤ a.natAbs := by omega

/-- Two magnets that push each other off, and one plate that pushes both on. -/
def rivals (J : Fin k → Fin k → Int) (equal : ∀ i j, J i j = J j i) (own : ∀ i, J i i = 0)
    (a b : Fin k) : Board 1 k where
  pull i _ := if i = a ∨ i = b then 1 else 0
  pair := J
  up i := if i = a ∨ i = b then 1 else 1 + (J i a).natAbs + (J i b).natAbs
  down i := if i = a ∨ i = b then 1 else 1 + (J i a).natAbs + (J i b).natAbs
  equal := equal
  own := own
  gap _ := Int.le_refl _

/-- **Only attraction makes the result sure.** Fix the pushes between the hidden magnets. They are
all at least zero exactly when this holds for every choice of plates and of the places where the
magnets go over: after the plates have been moved from rest, with all pushes changed in one
direction, the result does not depend on the order of the flips. -/
theorem attract_iff (J : Fin k → Fin k → Int) (equal : ∀ i j, J i j = J j i)
    (own : ∀ i, J i i = 0) :
    (∀ i j, 0 ≤ J i j) ↔ ∀ (n : Nat) (B : Board n k), B.pair = J → ∀ x y m, B.Rest x m →
      B.OneWay x y → B.Sure y m := by
  constructor
  · intro h n B e x y m rest one
    exact Board.Attracts.sure (fun i j => by rw [e]; exact h i j) rest one
  · intro sure a b
    refine Int.not_lt.1 fun neg => ?_
    have ne : a ≠ b := fun e => by rw [e, own] at neg; omega
    let B := rivals J equal own a b
    let x : Fin 1 → Bool := fun _ => false
    let y : Fin 1 → Bool := fun _ => true
    let o : Fin k → Bool := fun _ => false
    have hx : ∀ i, B.hand x i = 0 := fun i => by
      simp [B, x, rivals, Board.hand, sum, bit]
    have hy : ∀ i, B.hand y i = if i = a ∨ i = b then 1 else 0 := fun i => by
      simp [B, y, rivals, Board.hand, sum, bit]
    have po : ∀ i, sum (fun j => B.pair i j * bit (o j)) = 0 := fun i => by
      have e : (fun j => B.pair i j * bit (o j)) = fun _ => 0 := by
        funext j; simp [o, bit]
      rw [e, sum_zero]
    have single : ∀ c i, sum (fun j => B.pair i j * bit (flip o c j)) = J i c := by
      intro c i
      have e : (fun j => B.pair i j * bit (flip o c j)) = fun j => if j = c then J i c else 0 := by
        funext j
        by_cases h : j = c
        · rw [if_pos h, h, flip_self]; simp [o, bit, B, rivals]
        · rw [if_neg h, flip_other o h]; simp [o, bit]
      rw [e, sum_one]
    have up : ∀ i, B.up i =
        if i = a ∨ i = b then (1 : Int) else 1 + (J i a).natAbs + (J i b).natAbs := fun _ => rfl
    have down : ∀ i, B.down i = B.up i := fun _ => rfl
    have rest : B.Rest x o := fun i w => by
      rcases w with ⟨_, w⟩ | ⟨e, _⟩
      · have hx := hx i
        have po := po i
        have up := up i
        unfold Board.push at w
        unfold Board.hand at hx
        rw [hx, po, up] at w
        split at w <;> omega
      · exact absurd e (by simp [o])
    have win : ∀ c d, (c = a ∧ d = b) ∨ (c = b ∧ d = a) → B.Settle y o 1 (flip o c) ∧
        B.Rest y (flip o c) := by
      intro c d cd
      have c' : c = a ∨ c = b := cd.elim (fun h => .inl h.1) fun h => .inr h.1
      refine ⟨.flip .stay (.inl ⟨rfl, ?_⟩), fun i w => ?_⟩
      · have hy := hy c
        have po := po c
        unfold Board.push
        unfold Board.hand at hy
        rw [hy, po, up, if_pos c', if_pos c']
        omega
      · have hy := hy i
        have po := single c i
        unfold Board.Wants Board.push at w
        unfold Board.hand at hy
        rw [hy, po, down, up] at w
        by_cases e : i = c
        · subst e
          rw [flip_self, own, if_pos c', if_pos c'] at w
          rcases w with ⟨w, _⟩ | ⟨_, w⟩
          · simp [o] at w
          · omega
        · rw [flip_other o e] at w
          rcases w with ⟨_, w⟩ | ⟨w, _⟩
          · by_cases f : i = a ∨ i = b
            · rw [if_pos f, if_pos f] at w
              have : J i c < 0 := by
                rcases cd with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at e ⊢ <;> rcases f with f | f
                · exact absurd f e
                · rw [f, equal]; exact neg
                · rw [f]; exact neg
                · exact absurd f e
              omega
            · rw [if_neg f, if_neg f] at w
              rcases cd with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at w <;> omega
          · simp [o] at w
    have one : B.OneWay x y := .inl fun i => by
      rw [hx, hy]; split <;> omega
    have wa := win a b (.inl ⟨rfl, rfl⟩)
    have wb := win b a (.inr ⟨rfl, rfl⟩)
    have e := sure 1 B rfl x y o rest one _ _ _ _ wa.1 wa.2 wb.1 wb.2
    have e := congrFun e a
    rw [flip_self, flip_other o ne] at e
    simp [o] at e

/-! ### Plays -/

/-- The board as something to play with. The hand moves any plate at any time, also while the
magnets are still settling. A magnet flips only when it is pushed over. -/
def Board.mech {P : Type} (B : Board n k) (read : (Fin n → Bool) → (Fin k → Bool) → P) :
    Mech P where
  State := (Fin n → Bool) × (Fin k → Bool)
  step s t := (t.2 = s.2 ∧ ∃ j, t.1 = flip s.1 j) ∨
    (t.1 = s.1 ∧ ∃ i, B.Wants s.1 s.2 i ∧ t.2 = flip s.2 i)
  look s := read s.1 s.2

/-- All plates out, or all plates in. -/
def all (b : Bool) : Fin n → Bool := fun _ => b

section plays
variable {P : Type} {read : (Fin n → Bool) → (Fin k → Bool) → P}

theorem Board.Attracts.play_below {B : Board n k} (h : B.Attracts) (h' : B.Helps)
    {s t : (Fin n → Bool) × (Fin k → Bool)} {r : Fin k → Bool} {q : Nat}
    (rest : B.Rest (all true) r) (le : Under s.2 r)
    (p : (B.mech read).Play s q t) : Under t.2 r := by
  have one : ∀ u v : (Fin n → Bool) × (Fin k → Bool), (B.mech read).step u v → Under u.2 r →
      Under v.2 r := by
    intro u v st le
    rcases st with ⟨e, _⟩ | ⟨_, i, w, e⟩
    · rw [e]; exact le
    · rw [e]; exact h.below rest (h'.mono (fun _ _ => rfl) i) le w
  induction p with
  | stay => exact le
  | still _ st _ ih => exact one _ _ st ih
  | turn _ st _ ih => exact one _ _ st ih

theorem Board.Attracts.play_above {B : Board n k} (h : B.Attracts) (h' : B.Helps)
    {s t : (Fin n → Bool) × (Fin k → Bool)} {r : Fin k → Bool} {q : Nat}
    (rest : B.Rest (all false) r) (le : Under r s.2)
    (p : (B.mech read).Play s q t) : Under r t.2 := by
  have one : ∀ u v : (Fin n → Bool) × (Fin k → Bool), (B.mech read).step u v → Under r u.2 →
      Under r v.2 := by
    intro u v st le
    rcases st with ⟨e, _⟩ | ⟨_, i, w, e⟩
    · rw [e]; exact le
    · rw [e]; exact h.above rest (h'.mono (fun _ h => absurd h (by simp [all])) i) le w
  induction p with
  | stay => exact le
  | still _ st _ ih => exact one _ _ st ih
  | turn _ st _ ih => exact one _ _ st ih

/-- **One sweep, and the board forgets.** All pushes are at least zero. Put all plates in, take all
plates out, and let the magnets settle both times. Call the result home. From now on the hand may
do what it likes, as often and as fast as it likes. Whenever all plates are out and the magnets
rest, every magnet is in its home place. -/
theorem forgets {B : Board n k} (h : B.Attracts) (h' : B.Helps) {m top home m' : Fin k → Bool}
    {c d q : Nat} {x : Fin n → Bool} (_up : B.Settle (all true) m c top)
    (top_rest : B.Rest (all true) top) (down : B.Settle (all false) top d home)
    (home_rest : B.Rest (all false) home) (p : (B.mech read).Play (all false, home) q (x, m'))
    (out : x = all false) (rest : B.Rest x m') : m' = home := by
  subst out
  have fall : B.Falling (all false) top := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl top)
    have := Int.not_le.1 fun w => top_rest i (.inl ⟨e, w⟩)
    omega
  have low := h.play_above h' home_rest (Under.refl home) p
  have high := h.play_below h' top_rest (h.falling fall down).2 p
  exact (h.settle_above rest high down).both low

/-- The same for all plates in. From home there is only one state of rest with all plates in. -/
theorem forgets_in {B : Board n k} (h : B.Attracts) (h' : B.Helps) {home a b : Fin k → Bool}
    {q r : Nat} {x y : Fin n → Bool} (home_rest : B.Rest (all false) home)
    (p : (B.mech read).Play (all false, home) q (x, a)) (hx : x = all true) (ra : B.Rest x a)
    (p' : (B.mech read).Play (all false, home) r (y, b)) (hy : y = all true) (rb : B.Rest y b) :
    a = b := by
  subst hx
  subst hy
  have la := h.play_above h' home_rest (Under.refl home) p
  have lb := h.play_above h' home_rest (Under.refl home) p'
  exact (h.play_below h' rb lb p).both (h.play_below h' ra la p')

end plays

/-! ### Finitely many states -/

/-- All settings of `n` parts. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (settings n).bind fun f => [Fin.cases false f, Fin.cases true f]

theorem mem_settings : ∀ {n : Nat} (f : Fin n → Bool), f ∈ settings n
  | 0, f => by
    have e : f = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_singleton.2 rfl
  | n + 1, f => by
    refine List.mem_bind.2 ⟨fun i => f i.succ, mem_settings _, ?_⟩
    have e : f = Fin.cases (f 0) (fun i => f i.succ) := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    cases c : f 0 <;> rw [c] at e
    · exact List.mem_cons.2 (.inl e)
    · exact List.mem_cons.2 (.inr (List.mem_singleton.2 e))

/-- **A board is a finite mechanism.** -/
theorem Board.small {P : Type} (B : Board n k) (read : (Fin n → Bool) → (Fin k → Bool) → P) :
    (B.mech read).Small :=
  ⟨B.mech read, ⟨⟨(settings n).bind fun x => (settings k).map fun m => (x, m), fun s =>
    List.mem_bind.2 ⟨s.1, mem_settings _, List.mem_map.2 ⟨s.2, mem_settings _, rfl⟩⟩⟩⟩,
    Alike.refl _⟩

end Magnets
