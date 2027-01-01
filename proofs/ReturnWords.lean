prelude
import Init

/-!
The discrete core of the return-word theorem. Each meter uses natural
prices (also applicable to rational data after clearing denominators).
`none` denotes reset. The distance axioms allow zero distances.

The geometric assertions that a physical play lifts to a word and that
a shortest route deforms each component are separate from this file.
-/

namespace ReturnWords

universe u v
variable {A : Type u} {I : Type v}

/-- No consecutive equal letters. -/
def Reduced : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => a ≠ b ∧ Reduced (b :: w)

def Game (w : List A) := Reduced w ∧ w.length % 2 = 1

theorem triple_game {a b c : A} (ab : a ≠ b) (bc : b ≠ c) : Game [a,b,c] :=
  ⟨⟨ab, bc, trivial⟩, by change 3 % 2 = 1; decide⟩

structure Meter (A : Type u) where
  rail : Nat
  d : Option A → Option A → Nat
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace Meter

variable (M : Meter A)

/-- Remaining crossings from x, ending at reset. -/
def route (x : Option A) : List A → Nat
  | [] => M.d x none
  | a :: w => M.rail + M.d x (some a) + route (some a) w

/-- Two additional rail units cover approach and exit. -/
def cost (w : List A) := 2 * M.rail + M.route none w

theorem direct (x : Option A) (w : List A) : M.d x none ≤ M.route x w := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    rw [route]
    have := M.triangle x (some a) none
    have := ih (some a)
    omega

theorem detour (x y : Option A) (w : List A) :
    M.route x w ≤ M.d x y + M.route y w := by
  cases w with
  | nil => exact M.triangle x y none
  | cons a w =>
    rw [route, route]
    have := M.triangle x y (some a)
    omega

theorem suffix (x : Option A) (w post : List A) :
    M.route x w ≤ M.route x (w ++ post) := by
  induction w generalizing x with
  | nil => exact M.direct x post
  | cons a w ih =>
    simp only [List.cons_append, route]
    exact Nat.add_le_add_left (ih (some a)) _

theorem prepend (x : Option A) (pre w : List A) :
    M.route x w + pre.length * M.rail ≤ M.route x (pre ++ w) := by
  induction pre generalizing x with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, List.length_cons, route, Nat.succ_mul]
    change M.route x w + (pre.length * M.rail + M.rail) ≤
      M.rail + M.d x (some a) + M.route (some a) (pre ++ w)
    have := ih (some a)
    have := M.detour x (some a) w
    omega

theorem subword (pre w post : List A) :
    M.cost w ≤ M.cost (pre ++ (w ++ post)) := by
  unfold cost
  have := M.suffix none w post
  have := M.prepend none pre (w ++ post)
  omega

/-- Any two adjacent crossings can be deleted for this cost estimate.
    Only equal pairs cancel without changing the reduced word. -/
theorem erase (x : Option A) (pre : List A) (a b : A) (post : List A) :
    M.route x (pre ++ post) + 2*M.rail ≤ M.route x (pre ++ a :: b :: post) := by
  induction pre generalizing x with
  | nil =>
    exact M.prepend x [a,b] post
  | cons t pre ih =>
    simp only [List.cons_append, route]
    change M.rail + M.d x (some t) + M.route (some t) (pre ++ post) + 2*M.rail ≤
      M.rail + M.d x (some t) + M.route (some t) (pre ++ a :: b :: post)
    have := ih (some t)
    omega

theorem cancel (pre : List A) (a : A) (post : List A) :
    M.cost (pre ++ post) + 2*M.rail ≤ M.cost (pre ++ a :: a :: post) := by
  unfold cost
  have := M.erase none pre a a post
  omega

theorem single (a : A) : M.cost [a] = 3*M.rail + 2*M.d none (some a) := by
  simp only [cost, route, M.sym (some a) none]
  omega

theorem backtrack (a b : A) :
    M.cost [a,b,a] = M.cost [a] + 2*M.rail + 2*M.d (some a) (some b) := by
  simp only [cost, route, M.sym (some b) (some a)]
  omega

variable {M} {N : Meter A}

/-- Either direction of a single return suffices for each unordered pair. -/
structure Short (M N : Meter A) : Prop where
  singles : ∀ a, M.cost [a] = N.cost [a]
  returns : ∀ a b, a ≠ b →
    M.cost [a,b,a] = N.cost [a,b,a] ∨ M.cost [b,a,b] = N.cost [b,a,b]

theorem recover (rail : M.rail = N.rail) (data : Short M N) :
    ∀ x y, M.d x y = N.d x y := by
  have reset : ∀ a, M.d none (some a) = N.d none (some a) := by
    intro a
    have := data.singles a
    rw [single, single] at this
    omega
  have pair : ∀ a b, M.cost [a,b,a] = N.cost [a,b,a] →
      M.d (some a) (some b) = N.d (some a) (some b) := by
    intro a b h
    rw [backtrack, backtrack, data.singles a] at h
    omega
  intro x y
  cases x <;> cases y
  · rw [M.diag, N.diag]
  · exact reset _
  · rw [M.sym, N.sym, reset]
  · rename_i a b
    by_cases same : a = b
    · subst a
      rw [M.diag, N.diag]
    rcases data.returns a b same with forward | reverse
    · exact pair a b forward
    rw [M.sym, N.sym, pair b a reverse]

theorem all_words (rail : M.rail = N.rail) (data : Short M N) (w : List A) :
    M.cost w = N.cost w := by
  have h : ∀ x, M.route x w = N.route x w := by
    induction w with
    | nil => exact fun x => recover rail data x none
    | cons a w ih =>
      intro x
      rw [route, route, rail, recover rail data, ih]
  rw [cost, cost, rail, h]

end Meter

abbrev Table (I : Type v) (A : Type u) := I → Meter A

def price (F : Table I A) (w : List A) (i : I) := (F i).cost w

def Fits (F : Table I A) (w : List A) (B : I → Nat) := ∀ i, price F w i ≤ B i

theorem exact_fit (F : Table I A) (w : List A) : Fits F w (price F w) :=
  fun _ => Nat.le_refl _

variable {F G : Table I A}


namespace Meter

variable {M N : Meter A}

/-- The rail need not be calibrated. Changing the direction of a measured
    return only changes the baseline price of the first crossing. -/
theorem reverse_return (M : Meter A) (a b : A) :
    M.cost [a,b,a] + M.cost [b] = M.cost [b,a,b] + M.cost [a] := by
  rw [backtrack, backtrack, M.sym (some a) (some b)]
  omega

theorem Short.both (h : Short M N) (a b : A) (ne : a ≠ b) :
    M.cost [a,b,a] = N.cost [a,b,a] := by
  rcases h.returns a b ne with direct | other
  · exact direct
  have m := M.reverse_return a b
  have n := N.reverse_return a b
  rw [h.singles a, h.singles b, other] at m
  omega

/-- Exactly what remains identifiable when the rail price is unknown. -/
theorem freedom (M N : Meter A) : M.Short N ↔
    (∀ a, 3*M.rail + 2*M.d none (some a) = 3*N.rail + 2*N.d none (some a)) ∧
    (∀ a b, a ≠ b → M.rail + M.d (some a) (some b) = N.rail + N.d (some a) (some b)) := by
  constructor
  · intro h
    constructor
    · intro a
      rw [← single, ← single, h.singles a]
    intro a b ne
    have eq := h.both a b ne
    rw [backtrack, backtrack, h.singles a] at eq
    omega
  rintro ⟨reset, switch⟩
  have h : ∀ a, M.cost [a] = N.cost [a] := by
    intro a
    rw [single, single, reset]
  refine ⟨h, ?_⟩
  intro a b ne
  left
  rw [backtrack, backtrack, h]
  have := switch a b ne
  omega

/-- An overlapping two-letter recurrence using only one return, the
    next single and the price for the shorter tail. -/
theorem peel (M : Meter A) (a b : A) (w : List A) :
    2*M.cost (a :: b :: w) + M.cost [b] =
      2*M.cost (b :: w) + M.cost [a,b,a] := by
  rw [single, backtrack, single]
  simp only [cost, route]
  omega

theorem reduced_prices (h : Short M N) (w : List A) (nonempty : w ≠ [])
    (red : Reduced w) : M.cost w = N.cost w := by
  induction w with
  | nil => exact False.elim (nonempty rfl)
  | cons a tail ih =>
    cases tail with
    | nil => exact h.singles a
    | cons b rest =>
      obtain ⟨ne, restRed⟩ := red
      have m := M.peel a b rest
      have n := N.peel a b rest
      rw [h.singles b, h.both a b ne, ih (by simp) restRed] at m
      omega

/-- One deliberate unreduced traversal of a single label out, back and
    out calibrates the rail once its single price is known. -/
theorem calibrate (a : A) (singleEq : M.cost [a] = N.cost [a]) :
    M.cost [a,a,a] = N.cost [a,a,a] ↔ M.rail = N.rail := by
  rw [backtrack, backtrack, M.diag, N.diag, singleEq]
  omega

end Meter

/-- Stronger than the calibrated version for word-labelled diagrams.
    This does not imply equality of prices on unreduced traversals. -/
theorem classify :
    (∀ i, Meter.Short (F i) (G i)) ↔
    (∀ w, Game w → ∀ B, Fits F w B ↔ Fits G w B) := by
  constructor
  · intro data w game B
    have nonempty : w ≠ [] := by
      intro eq
      subst w
      simp [Game] at game
    have eq : price F w = price G w :=
      funext (fun i => Meter.reduced_prices (data i) w nonempty game.1)
    unfold Fits
    rw [eq]
  intro all i
  have eq : ∀ w, Game w → (F i).cost w = (G i).cost w := by
    intro w game
    exact Nat.le_antisymm
      ((all w game _).mpr (exact_fit G w) i) ((all w game _).mp (exact_fit F w) i)
  exact ⟨fun a => eq [a] ⟨trivial, by change 1 % 2 = 1; decide⟩,
    fun a b ne => Or.inl (eq _ (triple_game ne (Ne.symm ne)))⟩

namespace Meter

/-- Only prices for transitions between crossings can increase. -/
structure Increase (M N : Meter A) : Prop where
  rail : M.rail = N.rail
  reset : ∀ x, M.d none x = N.d none x
  more : ∀ x y, M.d x y ≤ N.d x y

variable {M N : Meter A} (H : Increase M N)

def Changed (M N : Meter A) (a b c : A) :=
  M.d (some a) (some b) < N.d (some a) (some b) ∨
  M.d (some b) (some c) < N.d (some b) (some c)

include H in
theorem triple (a b c : A) :
    M.cost [a,b,c] < N.cost [a,b,c] ↔ M.Changed N a b c := by
  have := H.more (some a) (some b)
  have := H.more (some b) (some c)
  simp only [Changed, cost, route, M.sym (some c) none, N.sym (some c) none,
    H.reset, H.rail]
  omega

include H in
theorem extract (w : List A) (red : Reduced w) (long : 3 ≤ w.length)
    (diff : M.cost w < N.cost w) :
    ∃ a b c pre post, w = pre ++ ([a,b,c] ++ post) ∧
      a ≠ b ∧ b ≠ c ∧ M.Changed N a b c := by
  induction w with
  | nil => simp at long
  | cons a tail ih =>
    cases tail with
    | nil => simp at long
    | cons b tail =>
      cases tail with
      | nil => simp at long
      | cons c tail =>
        obtain ⟨ab, rest⟩ := red
        have bc : b ≠ c := (show b ≠ c ∧ Reduced (c :: tail) from rest).1
        cases tail with
        | nil => exact ⟨a,b,c,[],[],rfl,ab,bc,(triple H a b c).mp diff⟩
        | cons t us =>
          by_cases hit : M.d (some a) (some b) < N.d (some a) (some b)
          · exact ⟨a,b,c,[],t::us,rfl,ab,bc,Or.inl hit⟩
          have shorter : M.cost (b :: c :: t :: us) < N.cost (b :: c :: t :: us) := by
            simp only [cost, route, H.rail, H.reset] at diff ⊢
            omega
          obtain ⟨u,v,r,pre,post,eq,more⟩ := ih rest (by simp) shorter
          exact ⟨u,v,r,a::pre,post,congrArg (List.cons a) eq,more⟩

include H in
theorem witness (w : List A) (game : Game w) (diff : M.cost w < N.cost w) :
    ∃ a b c pre post, w = pre ++ ([a,b,c] ++ post) ∧
      a ≠ b ∧ b ≠ c ∧ M.Changed N a b c := by
  apply extract H w game.1 _ diff
  cases w with
  | nil => simp [Game] at game
  | cons a tail =>
    cases tail with
    | nil => rw [single, single, H.rail, H.reset] at diff; omega
    | cons b tail =>
      have odd := game.2
      simp only [List.length_cons] at odd ⊢
      omega

end Meter

def Below (B C : I → Nat) := ∀ i, B i ≤ C i

def Loss (F G : Table I A) (B : I → Nat) :=
  ∃ w, Game w ∧ Fits F w B ∧ ¬ Fits G w B

def Candidate (F G : Table I A) (B : I → Nat) :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧
    (∃ i, (F i).Changed (G i) a b c) ∧ price F [a,b,c] = B

def Minimal (P : (I → Nat) → Prop) (B : I → Nat) :=
  P B ∧ ∀ C, P C → Below C B → Below B C

variable (raise : ∀ i, Meter.Increase (F i) (G i)) {B : I → Nat}

include raise in
theorem candidate_loss (h : Candidate F G B) : Loss F G B := by
  obtain ⟨a,b,c,ab,bc,⟨i,hit⟩,rfl⟩ := h
  exact ⟨[a,b,c], triple_game ab bc, exact_fit _ _, fun fit =>
    Nat.not_le_of_lt ((Meter.triple (raise i) a b c).mpr hit) (fit i)⟩

include raise in
theorem earlier_triple (h : Loss F G B) :
    ∃ C, Candidate F G C ∧ Below C B := by
  obtain ⟨w,game,ok,no⟩ := h
  have bad : ∃ i, price F w i < price G w i := by
    apply Classical.byContradiction
    intro all
    exact no (fun i => Nat.le_trans (Nat.le_of_not_lt (fun lt => all ⟨i,lt⟩)) (ok i))
  obtain ⟨i,lt⟩ := bad
  obtain ⟨a,b,c,pre,post,rfl,ab,bc,hit⟩ := Meter.witness (raise i) w game lt
  exact ⟨price F [a,b,c], ⟨a,b,c,ab,bc,⟨i,hit⟩,rfl⟩,
    fun j => Nat.le_trans ((F j).subword pre [a,b,c] post) (ok j)⟩

include raise in
/-- Minimal vector limits losing any word are exactly the undominated
    original price vectors of the changed reduced triples. -/
theorem frontier (B : I → Nat) :
    Minimal (Loss F G) B ↔ Minimal (Candidate F G) B := by
  constructor
  · rintro ⟨loss, earliest⟩
    obtain ⟨C, hc, le⟩ := earlier_triple raise loss
    have ge := earliest _ (candidate_loss raise hc) le
    have eq : C = B := funext (fun i => Nat.le_antisymm (le i) (ge i))
    exact ⟨eq ▸ hc, fun K cand => earliest K (candidate_loss raise cand)⟩
  · rintro ⟨cand, earliest⟩
    refine ⟨candidate_loss raise cand, ?_⟩
    intro C loss le
    obtain ⟨K,hk,small⟩ := earlier_triple raise loss
    have ge := earliest _ hk (fun i => Nat.le_trans (small i) (le i))
    exact fun i => Nat.le_trans (ge i) (small i)

namespace Meter

variable [DecidableEq A] (M : Meter A)

def split (x y : Option A) : Nat :=
  if x = y then 0 else M.d x none + M.d none y

/-- Replace each setting by a private handle of equal individual price. -/
def privateHandles : Meter A where
  rail := M.rail
  d := M.split
  diag := fun x => by simp [split]
  sym := by
    intro x y
    by_cases eq : x = y
    · subst x; rfl
    simp only [split, if_neg eq, if_neg (Ne.symm eq)]
    rw [M.sym y none, M.sym none x, Nat.add_comm]
  triangle := by
    intro x y z
    by_cases xy : x = y
    · subst y; exact Nat.le_add_left _ _
    by_cases yz : y = z
    · subst y; exact Nat.le_add_right _ _
    by_cases xz : x = z
    · simp [split, xz]
    simp only [split, if_neg xy, if_neg yz, if_neg xz]
    omega

theorem private_more : Increase M M.privateHandles where
  rail := rfl
  reset := by
    intro x
    cases x <;> simp [privateHandles, split, M.diag]
  more := by
    intro x y
    by_cases h : x = y
    · subst y; simp [privateHandles, split, M.diag]
    exact (show M.d x y ≤ M.split x y from by
      rw [split, if_neg h]
      exact M.triangle x none y)

theorem private_switch {a b : A} (ab : a ≠ b) :
    M.privateHandles.d (some a) (some b) = M.d (some a) none + M.d none (some b) := by
  simp [privateHandles, split, ab]

theorem private_single (a : A) : M.cost [a] = M.privateHandles.cost [a] := by
  rw [single, single, M.private_more.rail, M.private_more.reset]

end Meter

theorem private_frontier [DecidableEq A] (F : Table I A) (B : I → Nat) :
    Minimal (Loss F (fun i => (F i).privateHandles)) B ↔
      Minimal (Candidate F (fun i => (F i).privateHandles)) B :=
  frontier (fun i => (F i).private_more) B

/-- Zero or more cancellations. -/
inductive Reduces : List A → List A → Prop where
  | stay (w) : Reduces w w
  | pair (pre : List A) (a : A) (post : List A) :
      Reduces (pre ++ a :: a :: post) (pre ++ post)
  | chain {u v w} : Reduces u v → Reduces v w → Reduces u w

variable {u v w : List A}

namespace Reduces

theorem cons (h : Reduces u v) (a : A) : Reduces (a :: u) (a :: v) := by
  induction h with
  | stay => exact .stay _
  | pair pre b post => exact .pair (a :: pre) b post
  | chain _ _ first last => exact .chain first last

theorem parity (h : Reduces u v) : u.length % 2 = v.length % 2 := by
  induction h with
  | stay => rfl
  | pair =>
    simp only [List.length_append, List.length_cons]
    omega
  | chain _ _ first last => exact first.trans last

theorem cheaper (h : Reduces u v) (M : Meter A) :
    M.cost v + u.length*M.rail ≤ M.cost u + v.length*M.rail := by
  induction h with
  | stay => exact Nat.le_refl _
  | pair pre a post =>
    have := M.cancel pre a post
    simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.succ_mul]
    omega
  | chain _ _ first last => omega

theorem nonincrease (h : Reduces u v) (M : Meter A) : M.cost v ≤ M.cost u := by
  induction h with
  | stay => exact Nat.le_refl _
  | pair pre a post => exact Nat.le_trans (Nat.le_add_right _ _) (M.cancel pre a post)
  | chain _ _ first last => exact Nat.le_trans last first

end Reduces

section Normalize

variable [DecidableEq A]

def toggle (a : A) : List A → List A
  | [] => [a]
  | b :: tail => if a = b then tail else a :: b :: tail

def normal : List A → List A
  | [] => []
  | a :: tail => toggle a (normal tail)

theorem toggle_reduced (a : A) (h : Reduced w) : Reduced (toggle a w) := by
  cases w with
  | nil => trivial
  | cons b tail =>
    rw [toggle]
    split
    · cases tail with
      | nil => trivial
      | cons c ts => exact (show b ≠ c ∧ Reduced (c :: ts) from h).2
    · exact ⟨by assumption, h⟩

theorem normalized (w : List A) : Reduced (normal w) := by
  induction w with
  | nil => trivial
  | cons a w ih => exact toggle_reduced a ih

theorem toggle_twice (a : A) (h : Reduced w) : toggle a (toggle a w) = w := by
  cases w with
  | nil => simp [toggle]
  | cons b tail =>
    by_cases eq : a = b
    · subst b
      rw [toggle, if_pos rfl]
      cases tail with
      | nil => rfl
      | cons c ts => exact if_neg (show a ≠ c ∧ Reduced (c :: ts) from h).1
    rw [toggle, if_neg eq, toggle, if_pos rfl]

theorem produces (w : List A) : Reduces w (normal w) := by
  induction w with
  | nil => exact .stay _
  | cons a w ih =>
    apply Reduces.chain (ih.cons a)
    rw [normal]
    cases normal w with
    | nil => exact .stay _
    | cons b tail =>
      rw [toggle]
      split
      · subst b; exact .pair [] a tail
      · exact .stay _

theorem fixed (h : Reduced w) : normal w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b tail =>
      obtain ⟨ne, rest⟩ := h
      rw [normal, ih rest, toggle, if_neg ne]

theorem unchanged (h : Reduces u v) : normal u = normal v := by
  induction h with
  | stay => rfl
  | pair pre a post =>
    induction pre with
    | nil => exact toggle_twice a (normalized post)
    | cons t pre ih => exact congrArg (toggle t) ih
  | chain _ _ first last => exact first.trans last

theorem unique (h : Reduces u v) (k : Reduces u w) (r : Reduced v) (s : Reduced w) :
    v = w := by
  rw [← fixed r, ← fixed s, ← unchanged h, ← unchanged k]

theorem normal_game (odd : u.length % 2 = 1) : Game (normal u) :=
  ⟨normalized u, (produces u).parity.symm.trans odd⟩

theorem normal_fits (h : Fits F u B) : Fits F (normal u) B :=
  fun i => Nat.le_trans ((produces u).nonincrease (F i)) (h i)

end Normalize

namespace Meter

variable [DecidableEq A]

/-- Extra distances from a common handle priced at 2*k and one private
    handle per label priced at k. All added handles have unit amplitude. -/
def surcharge (k : Nat) (x y : Option A) : Nat :=
  if x = y then 0 else if x = none ∨ y = none then 3*k else 2*k

theorem surcharge_triangle (k : Nat) (x y z : Option A) :
    surcharge k x z ≤ surcharge k x y + surcharge k y z := by
  by_cases eq : x = y
  · subst y; exact Nat.le_add_left _ _
  by_cases eq' : y = z
  · subst y; exact Nat.le_add_right _ _
  by_cases same : x = z
  · simp [surcharge, same]
  simp only [surcharge, if_neg eq, if_neg eq', if_neg same]
  split <;> split <;> split <;> omega

def compensated (M : Meter A) (k : Nat) : Meter A where
  rail := M.rail - 2*k
  d := fun x y => M.d x y + surcharge k x y
  diag := by intro x; simp [M.diag, surcharge]
  sym := by
    intro x y
    dsimp only
    rw [M.sym]
    simp only [surcharge, eq_comm (a := x) (b := y), or_comm]
  triangle := by
    intro x y z
    dsimp only
    have := M.triangle x y z
    have := surcharge_triangle k x y z
    omega

theorem compensation (M : Meter A) (k : Nat) (cap : 2*k ≤ M.rail) :
    M.Short (M.compensated k) := by
  have base : ∀ a, M.cost [a] = (M.compensated k).cost [a] := by
    intro a
    rw [single, single]
    simp [compensated, surcharge]
    omega
  refine ⟨base, ?_⟩
  intro a b ne
  left
  rw [backtrack, backtrack, base]
  simp [compensated, surcharge, ne]
  omega

theorem compensation_strict (M : Meter A) (k : Nat) (pos : 0 < k) (a b : A) :
    (M.compensated k).d (some a) (some b) <
      (M.compensated k).d (some a) none + (M.compensated k).d none (some b) := by
  have := M.triangle (some a) none (some b)
  simp [compensated, surcharge]
  split <;> omega

end Meter

theorem compensate_axes [DecidableEq A] (F : Table I A) (k : I → Nat)
    (cap : ∀ i, 2*k i ≤ (F i).rail) :
    ∀ w, Game w → ∀ B, Fits F w B ↔ Fits (fun i => (F i).compensated (k i)) w B :=
  classify.mp (fun i => (F i).compensation (k i) (cap i))

/-! Concrete nonnegative handles with strictly positive prices on every
meter. The same list of threshold cuts serves all meters. -/

structure Handle (I : Type v) (A : Type u) where
  pos : Option A → Nat
  zero : pos none = 0
  cap : Nat
  bounded : ∀ x, pos x ≤ cap
  unit : I → Nat
  positive : ∀ i, 0 < unit i

namespace Handle

variable (h : Handle I A) (i : I) (x y z : Option A)

def dist (m n : Nat) := (m-n) + (n-m)

theorem triangle (a b c : Nat) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  omega

def travel : List (Handle I A) → Nat
  | [] => 0
  | t :: hs => t.unit i * dist (t.pos x) (t.pos y) + travel hs

theorem travel_refl (hs : List (Handle I A)) : travel i x x hs = 0 := by
  induction hs with
  | nil => rfl
  | cons t hs ih => simp [travel, dist, ih]

theorem travel_sym (hs : List (Handle I A)) : travel i x y hs = travel i y x hs := by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    rw [travel, travel, ih]
    have eq : dist (t.pos x) (t.pos y) = dist (t.pos y) (t.pos x) := Nat.add_comm _ _
    rw [eq]

theorem travel_triangle (hs : List (Handle I A)) :
    travel i x z hs ≤ travel i x y hs + travel i y z hs := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons t hs ih =>
    have less := Nat.mul_le_mul_left (t.unit i) (triangle (t.pos x) (t.pos y) (t.pos z))
    rw [Nat.mul_add] at less
    simp only [travel]
    omega

def meter (hs : List (Handle I A)) (rail : Nat) : Meter A where
  rail := rail
  d := fun x y => travel i x y hs
  diag := fun x => travel_refl i x hs
  sym := fun x y => travel_sym i x y hs
  triangle := fun x y z => travel_triangle i x y z hs

def overlap : List (Handle I A) → Nat
  | [] => 0
  | t :: hs => t.unit i * min (t.pos x) (t.pos y) + overlap hs

def Shared (x y : Option A) (hs : List (Handle I A)) :=
  ∃ t ∈ hs, 0 < t.pos x ∧ 0 < t.pos y

theorem shared_iff (hs : List (Handle I A)) :
    0 < overlap i x y hs ↔ Shared x y hs := by
  induction hs with
  | nil => simp [overlap, Shared]
  | cons t hs ih =>
    rw [overlap]
    have split : Shared x y (t :: hs) ↔ (0 < t.pos x ∧ 0 < t.pos y) ∨ Shared x y hs := by
      simp [Shared]
    rw [split, ← ih]
    have eq : 0 < t.unit i * min (t.pos x) (t.pos y) ↔ 0 < t.pos x ∧ 0 < t.pos y := by
      constructor
      · intro h
        by_cases p : min (t.pos x) (t.pos y) = 0
        · rw [p, Nat.mul_zero] at h; omega
        omega
      intro h
      exact Nat.mul_pos (t.positive i) (by omega)
    rw [← eq]
    omega

theorem switch_price (hs : List (Handle I A)) :
    travel i x y hs + 2 * overlap i x y hs =
      travel i x none hs + travel i none y hs := by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    have eq : dist (t.pos x) (t.pos y) + 2 * min (t.pos x) (t.pos y) =
        dist (t.pos x) (t.pos none) + dist (t.pos none) (t.pos y) := by
      rw [t.zero]
      unfold dist
      omega
    have scaled := congrArg (fun n => t.unit i * n) eq
    simp only [Nat.mul_add] at scaled
    rw [Nat.mul_left_comm _ 2] at scaled
    simp only [travel, overlap]
    omega

theorem private_hit (hs : List (Handle I A)) [DecidableEq A] (rail : Nat)
    {a b : A} (ne : a ≠ b) :
    (meter i hs rail).d (some a) (some b) <
      (meter i hs rail).privateHandles.d (some a) (some b) ↔
      Shared (some a) (some b) hs := by
  rw [Meter.private_switch _ ne, ← shared_iff i]
  change travel i (some a) (some b) hs <
    travel i (some a) none hs + travel i none (some b) hs ↔ _
  rw [← switch_price]
  omega

/-- A cut has the same two sides on every meter. -/
def cut (n : Nat) : Handle I A where
  pos := fun x => if n < h.pos x then 1 else 0
  zero := by simp [h.zero]
  cap := 1
  bounded := by intro x; dsimp; split <;> decide
  unit := h.unit
  positive := h.positive

def layers : Nat → List (Handle I A)
  | 0 => []
  | n+1 => h.cut n :: layers n

def compile : List (Handle I A) → List (Handle I A)
  | [] => []
  | t :: hs => t.layers t.cap ++ compile hs

def Binary (hs : List (Handle I A)) := ∀ t ∈ hs, t.cap = 1

theorem binary_layers (n : Nat) : Binary (h.layers n) := by
  induction n with
  | zero => simp [Binary, layers]
  | succ n ih =>
    intro t mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst t; rfl
    exact ih t tail

theorem binary (hs : List (Handle I A)) : Binary (compile hs) := by
  induction hs with
  | nil => simp [Binary, compile]
  | cons t hs ih =>
    intro r mem
    rcases List.mem_append.mp mem with head | tail
    · exact t.binary_layers t.cap r head
    exact ih r tail

theorem layer_price (n : Nat) :
    travel i x y (h.layers n) =
      h.unit i * dist (min (h.pos x) n) (min (h.pos y) n) := by
  induction n with
  | zero => simp [layers, travel, dist]
  | succ n ih =>
    have eq : dist (min (h.pos x) (n+1)) (min (h.pos y) (n+1)) =
        dist ((h.cut n).pos x) ((h.cut n).pos y) +
        dist (min (h.pos x) n) (min (h.pos y) n) := by
      simp only [dist, cut]
      split <;> split <;> omega
    rw [layers, travel, ih, eq, Nat.mul_add]
    rfl

theorem travel_append (hs ks : List (Handle I A)) :
    travel i x y (hs ++ ks) = travel i x y hs + travel i x y ks := by
  induction hs with
  | nil => simp [travel]
  | cons t hs ih =>
    change t.unit i * dist (t.pos x) (t.pos y) + travel i x y (hs ++ ks) = _
    rw [ih, travel, Nat.add_assoc]

theorem exact_cuts (hs : List (Handle I A)) :
    travel i x y (compile hs) = travel i x y hs := by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    rw [compile, travel_append, layer_price, ih, Nat.min_eq_left (t.bounded x),
        Nat.min_eq_left (t.bounded y), travel]

def Separated (x y : Option A) (hs : List (Handle I A)) :=
  ∃ t ∈ hs, t.pos x ≠ t.pos y

theorem separates_iff (hs : List (Handle I A)) :
    0 < travel i x y hs ↔ Separated x y hs := by
  induction hs with
  | nil => simp [travel, Separated]
  | cons t hs ih =>
    have sep : Separated x y (t :: hs) ↔ t.pos x ≠ t.pos y ∨ Separated x y hs := by
      simp [Separated]
    have eq : 0 < t.unit i * dist (t.pos x) (t.pos y) ↔ t.pos x ≠ t.pos y := by
      constructor
      · intro p same
        simp [dist, same] at p
      intro ne
      exact Nat.mul_pos (t.positive i) (by unfold dist; omega)
    rw [travel, sep, ← ih, ← eq]
    omega

def Represents (D : I → Option A → Option A → Nat) (hs : List (Handle I A)) :=
  (∀ x y, x ≠ y → Separated x y hs) ∧
  (∀ i x y, travel i x y hs = D i x y)

include i in
/-- For nonempty meter sets, any common realization by bounded natural
    coordinates can be replaced by one common list of binary cuts. -/
theorem cut_criterion (D : I → Option A → Option A → Nat) :
    (∃ hs, Represents D hs) ↔ ∃ cs, Binary cs ∧ Represents D cs := by
  constructor
  · rintro ⟨hs, sep, prices⟩
    refine ⟨compile hs, binary hs, ?_, ?_⟩
    · intro x y ne
      rw [← separates_iff i, exact_cuts, separates_iff]
      exact sep _ _ ne
    · intro j x y
      exact (exact_cuts j x y hs).trans (prices j x y)
  rintro ⟨cs, _, ok⟩
  exact ⟨cs, ok⟩

section Concrete

variable [DecidableEq A]

def original (hs : List (Handle I A)) (rail : I → Nat) : Table I A :=
  fun j => meter j hs (rail j)

def independent (hs : List (Handle I A)) (rail : I → Nat) : Table I A :=
  fun j => (original hs rail j).privateHandles

def OverlapTriple (hs : List (Handle I A)) (rail : I → Nat) (B : I → Nat) :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧
    (Shared (some a) (some b) hs ∨ Shared (some b) (some c) hs) ∧
    price (original hs rail) [a,b,c] = B

include i in
theorem physical_frontier (hs : List (Handle I A)) (rail : I → Nat) (B : I → Nat) :
    Minimal (Loss (original hs rail) (independent hs rail)) B ↔
      Minimal (OverlapTriple hs rail) B := by
  have candidates : Candidate (original hs rail) (independent hs rail) =
      OverlapTriple hs rail := by
    funext C
    apply propext
    constructor
    · rintro ⟨a,b,c,ab,bc,⟨j,hit⟩,eq⟩
      refine ⟨a,b,c,ab,bc,?_,eq⟩
      rw [← private_hit j hs (rail j) ab, ← private_hit j hs (rail j) bc]
      exact hit
    rintro ⟨a,b,c,ab,bc,hit,eq⟩
    refine ⟨a,b,c,ab,bc,⟨i,?_⟩,eq⟩
    rw [← private_hit i hs (rail i) ab, ← private_hit i hs (rail i) bc] at hit
    exact hit
  rw [← candidates]
  exact private_frontier (original hs rail) B

include i in
theorem exact_independence (hs : List (Handle I A)) (rail : I → Nat) :
    (∀ w, Game w → ∀ B, Fits (original hs rail) w B ↔ Fits (independent hs rail) w B) ↔
    ∀ a b, a ≠ b → ¬ Shared (some a) (some b) hs := by
  have same : ∀ j, (original hs rail j).rail = (independent hs rail j).rail :=
    fun _ => rfl
  rw [← classify]
  constructor
  · intro short a b ne shared
    have hit := (private_hit i hs (rail i) ne).mpr shared
    exact Nat.ne_of_lt hit (Meter.recover (same i) (short i) (some a) (some b))
  intro disjoint j
  let M := original hs rail j
  have eq : ∀ a b, a ≠ b → M.d (some a) (some b) = M.privateHandles.d (some a) (some b) := by
    intro a b ne
    exact Nat.le_antisymm (M.private_more.more _ _) (Nat.le_of_not_lt (fun lt =>
      disjoint a b ne ((private_hit j hs (rail j) ne).mp lt)))
  refine ⟨M.private_single, ?_⟩
  intro a b ne
  left
  change M.cost [a,b,a] = M.privateHandles.cost [a,b,a]
  rw [Meter.backtrack, Meter.backtrack, eq a b ne, M.private_more.rail, M.private_single]

end Concrete

end Handle

end ReturnWords
