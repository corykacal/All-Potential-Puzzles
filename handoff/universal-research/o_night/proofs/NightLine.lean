/-!
# The exact price of every Night Line transfer

A board is a list of stops, last row first. `legal` is the run rule of
`research/puzzles/hand_trial.md`, and `legal_eq` restates it in words. A rule `F` says which rows may be
centered together. It allows every single row and passes to subsets. `Walk F c s t w` is a script
from `s` to `t` through legal and allowed boards at price `w`, where row `i` charges `c i` per click.

`Conf` lists the parked boards: `skip` adds a left row and `park` adds a centered row with its
support. `Law F c D a P` is the recurrence `D m = 2 * (c m + D (m - 1) - P m)`, where `P m` is the
largest sum of row values `a` that may be parked together with row `m`.

* `law_exists` and `law_unique`: each rule and price list has exactly one such law.
* `upper` and `lower`: the construction reaches the price, and no legal script is cheaper.
* `exact` and `challenge`: the two bounds together.
* `keys_exact`: the recurrence for any fixed number of interchangeable keys.
* `two_keys`: the recurrence for two keys and any table of pairs.

The passage from wires to the run rule is not formalized.
-/

namespace NightLine

inductive Pos | L | C | R
deriving DecidableEq, Repr

open Pos

abbrev Board := List Pos

def scan : (below odd : Bool) → Board → Bool
  | _, _, [] => true
  | true, odd, R :: t => scan false (!odd) t
  | true, _, C :: _ => false
  | true, _, L :: _ => false
  | false, odd, R :: t => !odd && scan false false t
  | false, odd, C :: t => scan true odd t
  | false, odd, L :: t => scan false odd t

def legal (s : Board) : Bool := scan false false s

def centers : Board → List Nat
  | [] => []
  | C :: t => (t.length + 1) :: centers t
  | L :: t => centers t
  | R :: t => centers t

def near : Pos → Pos → Bool
  | L, C => true
  | C, L => true
  | C, R => true
  | R, C => true
  | _, _ => false

inductive Move : Board → Board → Nat → Prop
  | here {x y : Pos} (t : Board) : near x y = true → Move (x :: t) (y :: t) (t.length + 1)
  | up (x : Pos) {s t : Board} {i : Nat} : Move s t i → Move (x :: s) (x :: t) i

def Ok (F : List Nat → Prop) (s : Board) : Prop := legal s = true ∧ F (centers s)

inductive Walk (F : List Nat → Prop) (c : Nat → Nat) : Board → Board → Nat → Prop
  | nil {s : Board} : Ok F s → Walk F c s s 0
  | cons {s t u : Board} {i w : Nat} : Ok F s → Move s t i → Walk F c t u w →
      Walk F c s u (c i + w)

inductive Conf
  | nil
  | one
  | skip (x : Conf)
  | park (x : Conf)
deriving DecidableEq, Repr

namespace Conf

def rows : Conf → Nat
  | nil => 0
  | one => 1
  | skip x => x.rows + 1
  | park x => x.rows + 2

def board : Conf → Board
  | nil => []
  | one => [C]
  | skip x => L :: x.board
  | park x => C :: R :: x.board

def set : Conf → List Nat
  | nil => []
  | one => [1]
  | skip x => x.set
  | park x => (x.rows + 2) :: x.set

def val (a : Nat → Int) : Conf → Int
  | nil => 0
  | one => a 1
  | skip x => x.val a
  | park x => a (x.rows + 2) + x.val a

def home : Nat → Conf
  | 0 => nil
  | n + 1 => skip (home n)

end Conf

structure Rule (F : List Nat → Prop) : Prop where
  single : ∀ i, F [i]
  sub : ∀ {s t : List Nat}, s.Sublist t → F t → F s

structure Law (F : List Nat → Prop) (c : Nat → Nat) (D a P : Nat → Int) : Prop where
  zero : D 0 = 0
  step : ∀ m, D (m + 1) = 2 * (c (m + 1) + D m - P (m + 1))
  gain : ∀ m, a (m + 1) = D (m + 1) - D m - c (m + 1)
  one : P 1 = 0
  le : ∀ T : Conf, F ((T.rows + 2) :: T.set) → T.val a ≤ P (T.rows + 2)
  eq : ∀ m, ∃ T : Conf, T.rows = m ∧ F ((m + 2) :: T.set) ∧ T.val a = P (m + 2)

variable {F : List Nat → Prop} {c : Nat → Nat} {D a P : Nat → Int}

/-! ### Boards -/

@[simp] theorem Conf.board_length (x : Conf) : x.board.length = x.rows := by
  induction x <;> simp_all [Conf.board, Conf.rows]

@[simp] theorem Conf.centers_board (x : Conf) : centers x.board = x.set := by
  induction x <;> simp_all [Conf.board, Conf.set, centers]

@[simp] theorem Conf.scan_board : ∀ (x : Conf) (p : Bool), scan false p x.board = true
  | .nil, _ => rfl
  | .one, _ => rfl
  | .skip x, p => by simp [Conf.board, scan, Conf.scan_board x p]
  | .park x, p => by simp [Conf.board, scan, Conf.scan_board x (!p)]

theorem Conf.legal_board (x : Conf) : legal x.board = true := x.scan_board false

/-- If both parities are accepted then every R supports a center. -/
theorem regular : ∀ {s : Board}, scan false true s = true → scan false false s = true →
    ∃ T : Conf, T.board = s
  | [], _, _ => ⟨.nil, rfl⟩
  | L :: s, h, g => by
      obtain ⟨T, e⟩ := regular (s := s) (by simpa [scan] using h) (by simpa [scan] using g)
      exact ⟨.skip T, by simp [Conf.board, e]⟩
  | R :: s, h, _ => by simp [scan] at h
  | [C], _, _ => ⟨.one, rfl⟩
  | C :: R :: s, h, g => by
      obtain ⟨T, e⟩ := regular (s := s) (by simpa [scan] using g) (by simpa [scan] using h)
      exact ⟨.park T, by simp [Conf.board, e]⟩
  | C :: C :: s, h, _ => by simp [scan] at h
  | C :: L :: s, h, _ => by simp [scan] at h


theorem Conf.ok_board (x : Conf) (h : F x.set) : Ok F x.board :=
  ⟨x.legal_board, by simpa using h⟩

theorem Ok.left {s : Board} (h : Ok F s) : Ok F (L :: s) :=
  ⟨by simpa [legal, scan] using h.1, by simpa [centers] using h.2⟩

theorem Ok.right {s : Board} (h : Ok F s) : Ok F (R :: s) :=
  ⟨by simpa [legal, scan] using h.1, by simpa [centers] using h.2⟩

theorem Ok.of_left {s : Board} (h : Ok F (L :: s)) : Ok F s :=
  ⟨by simpa [legal, scan] using h.1, by simpa [centers] using h.2⟩

theorem Ok.of_right {s : Board} (h : Ok F (R :: s)) : Ok F s :=
  ⟨by simpa [legal, scan] using h.1, by simpa [centers] using h.2⟩

theorem ok_held (T : Conf) (h : F ((T.rows + 2) :: T.set)) : Ok F (C :: R :: T.board) :=
  ⟨by simp [legal, scan], by simpa [centers] using h⟩

/-! ### Walks -/

theorem near_symm {x y : Pos} (h : near x y = true) : near y x = true := by
  cases x <;> cases y <;> simp_all [near]

theorem Move.length_eq {s t : Board} {i : Nat} (h : Move s t i) : t.length = s.length := by
  induction h <;> simp_all

theorem Move.symm {s t : Board} {i : Nat} (h : Move s t i) : Move t s i := by
  induction h with
  | here t h => exact .here t (near_symm h)
  | up x _ ih => exact .up x ih

theorem Walk.start_ok {s t : Board} {w : Nat} (h : Walk F c s t w) : Ok F s := by
  cases h <;> assumption

theorem Walk.end_ok {s t : Board} {w : Nat} (h : Walk F c s t w) : Ok F t := by
  induction h <;> assumption

theorem Walk.append {s t u : Board} {v w : Nat} (h : Walk F c s t v) (g : Walk F c t u w) :
    Walk F c s u (v + w) := by
  induction h with
  | nil _ => simpa using g
  | cons ok m _ ih => simpa [Nat.add_assoc] using Walk.cons ok m (ih g)

theorem Walk.step {s t : Board} {i : Nat} (hs : Ok F s) (m : Move s t i) (ht : Ok F t) :
    Walk F c s t (c i) := by
  simpa using Walk.cons hs m (.nil ht)

theorem Walk.reverse {s t : Board} {w : Nat} (h : Walk F c s t w) : Walk F c t s w := by
  induction h with
  | nil ok => exact .nil ok
  | cons ok m g ih =>
    have := ih.append (.step g.start_ok m.symm ok)
    simpa [Nat.add_comm] using this

theorem Walk.left {s t : Board} {w : Nat} (h : Walk F c s t w) :
    Walk F c (L :: s) (L :: t) w := by
  induction h with
  | nil ok => exact .nil ok.left
  | cons ok m _ ih => exact .cons ok.left (.up L m) ih

theorem Walk.right {s t : Board} {w : Nat} (h : Walk F c s t w) :
    Walk F c (R :: s) (R :: t) w := by
  induction h with
  | nil ok => exact .nil ok.right
  | cons ok m _ ih => exact .cons ok.right (.up R m) ih

theorem Rule.tail (h : Rule F) {i : Nat} {s : List Nat} (g : F (i :: s)) : F s :=
  h.sub (List.sublist_cons_self i s) g

theorem Rule.nil (h : Rule F) : F [] := h.tail (h.single 0)

/-! ### The construction -/

theorem upper (h : Rule F) (law : Law F c D a P) : ∀ (k : Nat) (A B : Conf),
    A.rows = k + 1 → B.rows = k → F A.set → F B.set →
    ∃ w, Walk F c A.board (R :: B.board) w ∧ (w : Int) = D (k + 1) - A.val a - B.val a := by
  intro k
  induction k with
  | zero =>
    intro A B hA hB fA fB
    have z := law.zero
    have s := law.step 0
    have g := law.gain 0
    have p := law.one
    have okR : Ok F [R] := (Conf.nil.ok_board h.nil).right
    have okC : Ok F [C] := ⟨rfl, h.single 1⟩
    have eB : B = .nil := by
      cases B <;> simp [Conf.rows] at hB ⊢
    subst eB
    cases A with
    | nil => simp [Conf.rows] at hA
    | one =>
      refine ⟨_, .step okC (.here [] rfl) okR, ?_⟩
      simp [Conf.val] at *
      omega
    | skip x =>
      have ex : x = .nil := by
        cases x <;> simp [Conf.rows] at hA ⊢
      subst ex
      have okL : Ok F [L] := (Conf.nil.ok_board h.nil).left
      refine ⟨_, .cons okL (.here (y := C) [] rfl) (.step okC (.here [] rfl) okR), ?_⟩
      simp [Conf.val] at *
      omega
    | park x => simp [Conf.rows] at hA
  | succ j ih =>
    intro A B hA hB fA fB
    have s : D (j + 2) = 2 * (c (j + 2) + D (j + 1) - P (j + 2)) := law.step (j + 1)
    have g : a (j + 2) = D (j + 2) - D (j + 1) - c (j + 2) := law.gain (j + 1)
    show ∃ w, _ ∧ _ = D (j + 2) - _ - _
    cases A with
    | nil => simp [Conf.rows] at hA
    | one => simp [Conf.rows] at hA
    | skip x =>
      have hx : x.rows = j + 1 := by simpa [Conf.rows] using hA
      obtain ⟨T, rT, fT, vT⟩ := law.eq j
      have f' : F T.set := h.tail fT
      obtain ⟨v, W, ev⟩ := ih x T hx rT fA f'
      obtain ⟨w, V, ew⟩ := ih B T hB rT fB f'
      have ok := ok_held (F := F) T (by simpa [rT] using fT)
      have n : (R :: T.board).length + 1 = j + 2 := by simp [rT]
      have m1 : Move (L :: R :: T.board) (C :: R :: T.board) (j + 2) := n ▸ .here _ rfl
      have m2 : Move (C :: R :: T.board) (R :: R :: T.board) (j + 2) := n ▸ .here _ rfl
      refine ⟨_, W.left.append (.cons W.end_ok.left m1 (.cons ok m2 V.reverse.right)), ?_⟩
      simp [Conf.val] at *
      omega
    | park x =>
      have hx : x.rows = j := by simpa [Conf.rows] using hA
      have f' : F x.set := h.tail fA
      obtain ⟨w, V, ew⟩ := ih B x hB hx fB f'
      have ok := ok_held (F := F) x fA
      have n : (R :: x.board).length + 1 = j + 2 := by simp [hx]
      have m2 : Move (C :: R :: x.board) (R :: R :: x.board) (j + 2) := n ▸ .here _ rfl
      refine ⟨_, .cons ok m2 V.reverse.right, ?_⟩
      simp [Conf.val, hx] at *
      omega


/-! ### The lower bound -/

theorem Walk.length_eq {s t : Board} {w : Nat} (h : Walk F c s t w) : t.length = s.length := by
  induction h with
  | nil _ => rfl
  | cons _ m _ ih => rw [ih, m.length_eq]

/-- What remains to be paid while the last row stays in the center. The board above its support
is the first argument. The number `q` is the price after an immediate release from the empty
parked set. -/
def Hold (F : List Nat → Prop) (c : Nat → Nat) (a : Nat → Int) (q : Int) : Board → Int → Prop
  | [], w => q ≤ w
  | L :: s, w => Hold F c a q s w
  | [C], w => q - a 1 ≤ w
  | C :: R :: s, w => ∃ (T : Conf) (v : Nat), Walk F c s T.board v ∧
      q - a (s.length + 2) - T.val a + v ≤ w
  | C :: L :: _, _ => False
  | C :: C :: _, _ => False
  | R :: _, _ => False

/-- One click elsewhere while the last row is held. -/
theorem hold_move (h : Rule F) (one : a 1 = c 1) {q w : Int} {s t : Board} {i : Nat}
    (m : Move s t i) : scan false true s = true → scan false true t = true → F (centers s) →
    Hold F c a q t w → Hold F c a q s (c i + w) := by
  induction m with
  | @here x y tl n =>
    intro hs ht _ H
    cases x <;> cases y <;> simp [near] at n <;> try (simp [scan] at hs ht; done)
    · match tl with
      | [] => simp [Hold] at *; omega
      | R :: _ => simp [scan] at hs
      | L :: _ => simp [scan] at ht
      | C :: _ => simp [scan] at ht
    · match tl with
      | [] => simp [Hold] at *; omega
      | R :: _ => simp [scan] at ht
      | L :: _ => simp [scan] at hs
      | C :: _ => simp [scan] at hs
  | @up x s t i m ih =>
    intro hs ht f H
    cases x with
    | L => exact ih (by simpa [scan] using hs) (by simpa [scan] using ht) f H
    | R => simp [scan] at hs
    | C =>
      cases m with
      | @here x y tl n =>
        cases x <;> cases y <;> simp [near] at n <;> simp [scan] at hs ht
      | @up x s t i m =>
        cases x <;> simp [scan] at hs ht
        obtain ⟨T, v, W, b⟩ := H
        refine ⟨T, _, .cons ⟨hs, h.tail f⟩ m W, ?_⟩
        rw [← m.length_eq]
        omega

theorem hold_intro (h : Rule F) {q w : Int} : ∀ (T : Conf), F T.set → q - T.val a ≤ w →
    Hold F c a q T.board w
  | .nil, _, b => by simpa [Conf.val, Hold, Conf.board] using b
  | .one, _, b => by simpa [Conf.val, Hold, Conf.board] using b
  | .skip x, f, b => hold_intro h x f b
  | .park x, f, b => ⟨x, 0, .nil (x.ok_board (h.tail f)), by simp [Conf.val] at *; omega⟩

/-- The statement of the lower bound for boards of `k + 1` rows. -/
def Low (F : List Nat → Prop) (c : Nat → Nat) (D a : Nat → Int) (k : Nat) : Prop :=
  ∀ (A B : Conf) (w : Nat), A.rows = k + 1 → B.rows = k → Walk F c A.board (R :: B.board) w →
    D (k + 1) - A.val a - B.val a ≤ w

theorem Conf.home_rows (n : Nat) : (Conf.home n).rows = n := by
  induction n <;> simp_all [Conf.home, Conf.rows]

theorem Conf.home_set (n : Nat) : (Conf.home n).set = [] := by
  induction n <;> simp_all [Conf.home, Conf.set]

theorem Conf.home_val (n : Nat) : (Conf.home n).val a = 0 := by
  induction n <;> simp_all [Conf.home, Conf.val]

theorem Ok.conf {T : Conf} (h : Ok F T.board) : F T.set := by simpa using h.2

/-- Moving between two parked sets costs at least their difference in value. -/
theorem vary (h : Rule F) (law : Law F c D a P) {K : Nat} (low : ∀ k < K, Low F c D a k)
    {S T : Conf} {v : Nat} (le : S.rows ≤ K) (W : Walk F c S.board T.board v) :
    T.val a - S.val a ≤ v := by
  have e : T.rows = S.rows := by simpa using W.length_eq
  match k : S.rows with
  | 0 =>
    have eS : S = .nil := by cases S <;> simp [Conf.rows] at k ⊢
    have eT : T = .nil := by cases T <;> simp [Conf.rows, k] at e ⊢
    subst eS eT
    simp [Conf.val]
    omega
  | n + 1 =>
    have f : F (Conf.home n).set := by simpa [Conf.home_set] using h.nil
    obtain ⟨u, V, eu⟩ := upper h law n T (.home n) (by omega) (Conf.home_rows n) W.end_ok.conf f
    have b := low n (by omega) S (.home n) _ k (Conf.home_rows n) (W.append V)
    omega

/-- The same with the last row on the right. -/
theorem vary_right (h : Rule F) (law : Law F c D a P) {j : Nat} (low : Low F c D a j)
    {S T : Conf} {v : Nat} (r : S.rows = j) (W : Walk F c (R :: S.board) (R :: T.board) v) :
    T.val a - S.val a ≤ v := by
  have e : T.rows = S.rows := by simpa using W.length_eq
  have f : F (Conf.home (j + 1)).set := by simpa [Conf.home_set] using h.nil
  obtain ⟨u, V, eu⟩ := upper h law j (.home (j + 1)) T (Conf.home_rows _) (by omega) f
    W.end_ok.of_right.conf
  have b := low (.home (j + 1)) S _ (Conf.home_rows _) r (V.append W.reverse)
  omega

theorem hold_value (h : Rule F) (law : Law F c D a P) {K : Nat} (low : ∀ k < K, Low F c D a k)
    {q w : Int} : ∀ (T : Conf), T.rows ≤ K → Hold F c a q T.board w → q - T.val a ≤ w
  | .nil, _, H => by simpa [Conf.val, Hold, Conf.board] using H
  | .one, _, H => by simpa [Conf.val, Hold, Conf.board] using H
  | .skip x, r, H => hold_value h law low x (by simp [Conf.rows] at r; omega) H
  | .park x, r, H => by
    obtain ⟨T, v, W, b⟩ := H
    have g := vary h law low (by simp [Conf.rows] at r; omega) W
    simp [Conf.val] at *
    omega

/-- The last row must still be brought into the center. -/
def Cross (F : List Nat → Prop) (c : Nat → Nat) (D a : Nat → Int) (j : Nat) (B : Conf)
    (s : Board) (w : Int) : Prop :=
  ∃ (T : Conf) (v : Nat), T.rows = j ∧ F ((j + 2) :: T.set) ∧ Walk F c s (R :: T.board) v ∧
    v + 2 * c (j + 2) + D (j + 1) - T.val a - B.val a ≤ w

/-- The lower bound carried backwards along a script. -/
def Inv (F : List Nat → Prop) (c : Nat → Nat) (D a : Nat → Int) (j : Nat) (B : Conf) :
    Board → Int → Prop
  | L :: s, w => Cross F c D a j B s w
  | R :: s, w => Cross F c D a j B s w ∨ ∃ v : Nat, Walk F c s B.board v ∧ (v : Int) ≤ w
  | C :: R :: s, w => Hold F c a (c (j + 2) + D (j + 1) - B.val a) s w
  | _, _ => False

theorem carry (h : Rule F) (law : Law F c D a P) {j : Nat} (low : ∀ k < j + 1, Low F c D a k)
    {B : Conf} (hB : B.rows = j + 1) {s u : Board} {w : Nat} (W : Walk F c s u w) :
    u = R :: B.board → Inv F c D a j B s w := by
  have one : a 1 = c 1 := by
    have := law.gain 0
    have := law.step 0
    have := law.zero
    have := law.one
    simp at *
    omega
  induction W with
  | nil ok =>
    intro e
    subst e
    exact .inr ⟨0, .nil ok.of_right, Int.le_refl _⟩
  | @cons s t u i w ok m W ih =>
    intro e
    have I := ih e
    have okt := W.start_ok
    have len : t.length = j + 2 := by
      have := W.length_eq
      subst e
      simp [hB] at this
      omega
    clear ih
    cases m with
    | @here x y tl n =>
      have lt : tl.length = j + 1 := by simpa using len
      -- the parked set at the moment when the last row enters or leaves the center
      have key : ∀ z : Pos, z ≠ C → Ok F (z :: tl) → Ok F (C :: tl) → ∃ T : Conf, T.rows = j ∧
          tl = R :: T.board ∧ F ((j + 2) :: T.set) := by
        intro z nz oz oc
        match tl with
        | [] => simp at lt
        | L :: _ => have := oc.1; simp [legal, scan] at this
        | C :: _ => have := oc.1; simp [legal, scan] at this
        | R :: r =>
          have h1 : scan false true r = true := by simpa [legal, scan] using oc.1
          have h2 : scan false false r = true := by
            cases z <;> first | exact absurd rfl nz | simpa [legal, scan] using oz.1
          obtain ⟨T, eT⟩ := regular h1 h2
          subst eT
          have rT : T.rows = j := by simpa using lt
          exact ⟨T, rT, rfl, by simpa [centers, rT] using oc.2⟩
      have ei : tl.length + 1 = j + 2 := by omega
      rw [ei]
      cases x <;> cases y <;> simp [near] at n
      · -- left to center
        obtain ⟨T, rT, rfl, fT⟩ := key L (by simp) ok okt
        have b := hold_value h law low T (by omega) I
        exact ⟨T, 0, rT, fT, .nil ok.of_left, by simp; omega⟩
      · -- center to left
        obtain ⟨T, rT, rfl, fT⟩ := key L (by simp) okt ok
        obtain ⟨S, v, _, _, V, b⟩ := I
        have g := vary_right h law (low j (by omega)) rT V
        exact hold_intro h T (h.tail fT) (by omega)
      · -- center to right
        obtain ⟨T, rT, rfl, fT⟩ := key R (by simp) okt ok
        refine hold_intro h T (h.tail fT) ?_
        rcases I with ⟨S, v, _, _, V, b⟩ | ⟨v, V, b⟩
        · have g := vary_right h law (low j (by omega)) rT V
          omega
        · have g := low j (by omega) B T v hB rT V.reverse
          omega
      · -- right to center
        obtain ⟨T, rT, rfl, fT⟩ := key R (by simp) ok okt
        have b := hold_value h law low T (by omega) I
        exact .inl ⟨T, 0, rT, fT, .nil ok.of_right, by simp; omega⟩
    | @up x s t i m =>
      have cross : Ok F s → Cross F c D a j B t w → Cross F c D a j B s (c i + w : Nat) := by
        rintro o ⟨T, v, rT, fT, V, b⟩
        exact ⟨T, _, rT, fT, .cons o m V, by omega⟩
      cases x with
      | L => exact cross ok.of_left I
      | R =>
        rcases I with I | ⟨v, V, b⟩
        · exact .inl (cross ok.of_right I)
        · exact .inr ⟨_, .cons ok.of_right m V, by omega⟩
      | C =>
        have o1 : scan true false s = true := by simpa [legal, scan] using ok.1
        have o2 : scan true false t = true := by simpa [legal, scan] using okt.1
        cases m with
        | @here x y tl n =>
          cases x <;> cases y <;> simp [near] at n <;> simp [scan] at o1 o2
        | @up x s t i m =>
          cases x <;> simp [scan] at o1 o2
          exact hold_move h one m o1 o2 (h.tail ok.2) I

/-- Every legal script is at least as dear as the formula. -/
theorem lower (h : Rule F) (law : Law F c D a P) (k : Nat) : Low F c D a k := by
  induction k using Nat.strongRecOn with
  | ind k low =>
    intro A B w hA hB W
    match k with
    | 0 =>
      have z := law.zero
      have s := law.step 0
      have g := law.gain 0
      have p := law.one
      have eB : B = .nil := by cases B <;> simp [Conf.rows] at hB ⊢
      subst eB
      have all : ∀ {s u : Board} {w : Nat}, Walk F c s u w → u = [R] →
          (s = [L] → 2 * c 1 ≤ w) ∧ (s = [C] → c 1 ≤ w) := by
        intro s u w W
        induction W with
        | nil _ => rintro rfl; simp
        | @cons s t u i w _ m W ih =>
          intro e
          have I := ih e
          constructor
          · rintro rfl
            cases m with
            | @here _ y _ n => cases y <;> simp [near] at n; have := I.2 rfl; simp; omega
            | up _ m => cases m
          · rintro rfl
            cases m with
            | here _ n => simp
            | up _ m => cases m
      have I := all W rfl
      cases A with
      | nil => simp [Conf.rows] at hA
      | one => have := I.2 rfl; simp [Conf.val] at *; omega
      | skip x =>
        have ex : x = .nil := by cases x <;> simp [Conf.rows] at hA ⊢
        subst ex
        have := I.1 rfl
        simp [Conf.val] at *
        omega
      | park x => simp [Conf.rows] at hA
    | j + 1 =>
      have s : D (j + 2) = 2 * (c (j + 2) + D (j + 1) - P (j + 2)) := law.step (j + 1)
      have g : a (j + 2) = D (j + 2) - D (j + 1) - c (j + 2) := law.gain (j + 1)
      show D (j + 2) - _ - _ ≤ _
      have I := carry h law low hB W rfl
      cases A with
      | nil => simp [Conf.rows] at hA
      | one => simp [Conf.rows] at hA
      | skip x =>
        have hx : x.rows = j + 1 := by simpa [Conf.rows] using hA
        obtain ⟨T, v, rT, fT, V, b⟩ := I
        have b1 := low j (by omega) x T v hx rT V
        have b2 := law.le T (by simpa [rT] using fT)
        rw [rT] at b2
        simp [Conf.val] at *
        omega
      | park x =>
        have hx : x.rows = j := by simpa [Conf.rows] using hA
        have b := hold_value h law low x (by omega) I
        simp [Conf.val, hx] at *
        omega


/-! ### The exact price -/

/-- `w` is attained and nothing smaller is. -/
def Least (p : Nat → Prop) (w : Nat) : Prop := p w ∧ ∀ v, p v → w ≤ v

theorem exact (h : Rule F) (law : Law F c D a P) {k : Nat} {A B : Conf} (hA : A.rows = k + 1)
    (hB : B.rows = k) (fA : F A.set) (fB : F B.set) :
    ∃ w, Least (Walk F c A.board (R :: B.board)) w ∧
      (w : Int) = D (k + 1) - A.val a - B.val a := by
  obtain ⟨w, W, e⟩ := upper h law k A B hA hB fA fB
  exact ⟨w, ⟨W, fun v V => by have := lower h law k A B v hA hB V; omega⟩, e⟩

/-- All rows left. -/
def start (n : Nat) : Board := List.replicate n L

/-- Only the last row right. -/
def goal (n : Nat) : Board := R :: List.replicate (n - 1) L

theorem Conf.home_board (n : Nat) : (Conf.home n).board = List.replicate n L := by
  induction n <;> simp_all [Conf.home, Conf.board, List.replicate]

theorem challenge (h : Rule F) (law : Law F c D a P) {n : Nat} (pos : 0 < n) :
    ∃ w, Least (Walk F c (start n) (goal n)) w ∧ (w : Int) = D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  have := exact h law (Conf.home_rows (k + 1)) (Conf.home_rows k) (f _) (f _)
  simpa [Conf.home_board, Conf.home_val, start, goal] using this

/-! ### The recurrence exists for every rule -/

theorem Conf.val_congr {b : Nat → Int} : ∀ (T : Conf),
    (∀ i, 1 ≤ i → i ≤ T.rows → a i = b i) → T.val a = T.val b
  | .nil, _ => rfl
  | .one, e => e 1 (Nat.le_refl _) (Nat.le_refl _)
  | .skip x, e => Conf.val_congr x fun i lo hi => e i lo (Nat.le_succ_of_le hi)
  | .park x, e => by
      have top : a (x.rows + 2) = b (x.rows + 2) := e _ (by omega) (Nat.le_refl _)
      simp only [Conf.val]
      rw [top, Conf.val_congr x fun i lo hi => e i lo (by simp [Conf.rows]; omega)]

/-- All parked sets on `n` rows. -/
def confs : Nat → List Conf
  | 0 => [.nil]
  | 1 => [.skip .nil, .one]
  | n + 2 => (confs (n + 1)).map .skip ++ (confs n).map .park

theorem mem_confs : ∀ (T : Conf), T ∈ confs T.rows
  | .nil => by simp [confs, Conf.rows]
  | .one => by simp [confs, Conf.rows]
  | .skip x => by
      have := mem_confs x
      cases e : x.rows with
      | zero =>
        have : x = .nil := by cases x <;> simp [Conf.rows] at e ⊢
        simp [Conf.rows, e, confs, this]
      | succ n => simp [Conf.rows, e, confs]; simpa [e] using this
  | .park x => by simp [Conf.rows, confs]; exact mem_confs x

theorem confs_rows : ∀ (n : Nat) (T : Conf), T ∈ confs n → T.rows = n
  | 0, T, h => by simp [confs] at h; simp [h, Conf.rows]
  | 1, T, h => by simp [confs] at h; rcases h with h | h <;> simp [h, Conf.rows]
  | n + 2, T, h => by
      simp [confs] at h
      rcases h with ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩
      · simp [Conf.rows, confs_rows (n + 1) x h]
      · simp [Conf.rows, confs_rows n x h]

theorem greatest (l : List Conf) (p : Conf → Prop) (f : Conf → Int) (z : Conf) (hz : z ∈ l)
    (pz : p z) : ∃ T ∈ l, p T ∧ ∀ S ∈ l, p S → f S ≤ f T := by
  have main : ∀ l : List Conf, (∃ T ∈ l, p T ∧ ∀ S ∈ l, p S → f S ≤ f T) ∨ ∀ S ∈ l, ¬ p S := by
    intro l
    induction l with
    | nil => exact .inr (by simp)
    | cons x l ih =>
      by_cases px : p x
      · left
        rcases ih with ⟨T, hT, pT, b⟩ | none
        · by_cases le : f x ≤ f T
          · exact ⟨T, .tail _ hT, pT, fun S hS pS => by
              rcases List.mem_cons.mp hS with rfl | hS
              · exact le
              · exact b S hS pS⟩
          · exact ⟨x, .head _, px, fun S hS pS => by
              rcases List.mem_cons.mp hS with rfl | hS
              · exact Int.le_refl _
              · have := b S hS pS; omega⟩
        · exact ⟨x, .head _, px, fun S hS pS => by
            rcases List.mem_cons.mp hS with rfl | hS
            · exact Int.le_refl _
            · exact absurd pS (none S hS)⟩
      · rcases ih with ⟨T, hT, pT, b⟩ | none
        · exact .inl ⟨T, .tail _ hT, pT, fun S hS pS => by
            rcases List.mem_cons.mp hS with rfl | hS
            · exact absurd pS px
            · exact b S hS pS⟩
        · exact .inr fun S hS => by
            rcases List.mem_cons.mp hS with rfl | hS
            · exact px
            · exact none S hS
  rcases main l with h | h
  · exact h
  · exact absurd pz (h z hz)

/-- The largest value of a parked set allowed beside row `n + 2`. -/
theorem peak (h : Rule F) (a : Nat → Int) (n : Nat) :
    ∃ p : Int, (∀ T : Conf, T.rows = n → F ((n + 2) :: T.set) → T.val a ≤ p) ∧
      ∃ T : Conf, T.rows = n ∧ F ((n + 2) :: T.set) ∧ T.val a = p := by
  have hz : Conf.home n ∈ confs n := by simpa [Conf.home_rows] using mem_confs (Conf.home n)
  obtain ⟨T, hT, fT, b⟩ := greatest (confs n) (fun T => F ((n + 2) :: T.set)) (Conf.val a)
    (.home n) hz (by simpa [Conf.home_set] using h.single (n + 2))
  exact ⟨T.val a, fun S rS fS => b S (by simpa [rS] using mem_confs S) fS, T,
    confs_rows n T hT, fT, rfl⟩

noncomputable def peakValue (h : Rule F) (a : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | n + 2 => Classical.choose (peak h a n)

/-- Row values for the first `m` rows, with the price `D m`. -/
noncomputable def table (h : Rule F) (c : Nat → Nat) : Nat → (Nat → Int) × Int
  | 0 => (fun _ => 0, 0)
  | m + 1 =>
    let d := 2 * (c (m + 1) + (table h c m).2 - peakValue h (table h c m).1 (m + 1))
    (fun i => if i = m + 1 then d - (table h c m).2 - c (m + 1) else (table h c m).1 i, d)

theorem table_old (h : Rule F) (c : Nat → Nat) (i : Nat) :
    ∀ m, i ≤ m → (table h c m).1 i = (table h c i).1 i := by
  intro m
  induction m with
  | zero => intro hi; have : i = 0 := by omega
            subst this; rfl
  | succ m ih =>
    intro hi
    by_cases e : i = m + 1
    · subst e; rfl
    · rw [← ih (by omega)]
      simp [table, e]

theorem law_exists (h : Rule F) (c : Nat → Nat) : ∃ D a P, Law F c D a P := by
  refine ⟨fun m => (table h c m).2, fun m => (table h c m).1 m,
    fun m => peakValue h (table h c (m - 1)).1 m, rfl, fun m => rfl, fun m => ?_, rfl, ?_, ?_⟩
  · simp [table]
  · intro T f
    have b := (Classical.choose_spec (peak h (table h c (T.rows + 1)).1 T.rows)).1 T rfl f
    rw [Conf.val_congr T (b := (table h c (T.rows + 1)).1)
      fun i _ hi => (table_old h c i _ (by omega)).symm]
    exact b
  · intro m
    obtain ⟨T, rT, f, e⟩ := (Classical.choose_spec (peak h (table h c (m + 1)).1 m)).2
    refine ⟨T, rT, f, ?_⟩
    rw [Conf.val_congr T (b := (table h c (m + 1)).1)
      fun i _ hi => (table_old h c i _ (by omega)).symm]
    exact e

theorem law_unique {D' a' P' : Nat → Int} (law : Law F c D a P) (law' : Law F c D' a' P') :
    ∀ m, D m = D' m ∧ a (m + 1) = a' (m + 1) ∧ P (m + 1) = P' (m + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have pd : D m = D' m := by
      match m with
      | 0 => rw [law.zero, law'.zero]
      | m + 1 =>
        have i := ih m (by omega)
        rw [law.step, law'.step, i.1, i.2.2]
    have pp : P (m + 1) = P' (m + 1) := by
      match m with
      | 0 => rw [law.one, law'.one]
      | m + 1 =>
        have same : ∀ T : Conf, T.rows = m → T.val a = T.val a' := by
          intro T rT
          -- row zero carries no piece, so only rows one and up matter
          have gen : ∀ S : Conf, S.rows ≤ m → S.val a = S.val a' := by
            intro S
            induction S with
            | nil => intro _; rfl
            | one => intro _; exact (ih 0 (by omega)).2.1
            | skip x ix => intro r; exact ix (by simp [Conf.rows] at r; omega)
            | park x ix =>
              intro r
              simp [Conf.rows] at r
              have := (ih (x.rows + 1) (by omega)).2.1
              simp [Conf.val, this, ix (by omega)]
          exact gen T (by omega)
        obtain ⟨T, rT, f, e⟩ := law.eq m
        obtain ⟨S, rS, g, e'⟩ := law'.eq m
        have b := law'.le T (by simpa [rT] using f)
        have b' := law.le S (by simpa [rS] using g)
        rw [rT, ← same T rT] at b
        rw [rS, same S rS] at b'
        show P (m + 2) = P' (m + 2)
        omega
    refine ⟨pd, ?_, pp⟩
    rw [law.gain, law'.gain, law.step, law'.step, pd, pp]

/-! ### Row values grow -/

theorem law_grow (h : Rule F) (law : Law F c D a P) : ∀ m, D m ≤ D (m + 1) ∧ 0 ≤ D m ∧
    (∀ T : Conf, T.rows ≤ m → F T.set → 2 * T.val a ≤ D m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have pos : 0 ≤ D m := by
      match m with
      | 0 => simp [law.zero]
      | m + 1 => have := ih m (by omega); omega
    have half : ∀ T : Conf, T.rows ≤ m → F T.set → 2 * T.val a ≤ D m := by
      intro T r f
      cases T with
      | nil => simpa [Conf.val] using pos
      | one =>
        have z := law.zero
        have s := law.step 0
        have g := law.gain 0
        have p := law.one
        have mono : D 1 ≤ D m := by
          match m with
          | 0 => simp [Conf.rows] at r
          | 1 => exact Int.le_refl _
          | m + 2 =>
            have : ∀ i, i ≤ m + 1 → D 1 ≤ D (i + 1) := by
              intro i
              induction i with
              | zero => intro _; exact Int.le_refl _
              | succ i ii => intro hi; have := ii (by omega); have := (ih (i + 1) (by omega)).1; omega
            exact this (m + 1) (by omega)
        simp [Conf.val] at *
        omega
      | skip x =>
        match m with
        | 0 => simp [Conf.rows] at r
        | m + 1 =>
          have i := ih m (by omega)
          have := i.2.2 x (by simp [Conf.rows] at r; omega) f
          simp only [Conf.val]
          omega
      | park x =>
        by_cases e : x.rows + 2 = m
        · subst e
          have s : D (x.rows + 2) = 2 * (c (x.rows + 2) + D (x.rows + 1) - P (x.rows + 2)) :=
            law.step (x.rows + 1)
          have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - c (x.rows + 2) :=
            law.gain (x.rows + 1)
          have b := law.le x f
          simp only [Conf.val]
          omega
        · match m with
          | 0 => simp [Conf.rows] at r
          | m + 1 =>
            have i := ih m (by omega)
            have := i.2.2 (.park x) (by simp [Conf.rows] at r ⊢; omega) f
            omega
    refine ⟨?_, pos, half⟩
    have s := law.step m
    match m with
    | 0 => have := law.one; have := law.zero; simp at *; omega
    | m + 1 =>
      obtain ⟨T, rT, f, e⟩ := law.eq m
      have b := (ih m (by omega)).2.2 T (by omega) (h.tail f)
      have := (ih m (by omega)).1
      have e' : T.val a = P (m + 1 + 1) := e
      omega

theorem gain_pos (h : Rule F) (law : Law F c D a P) (m : Nat) :
    a m + c m + c (m + 1) ≤ a (m + 1) ∨ m = 0 := by
  match m with
  | 0 => exact .inr rfl
  | m + 1 =>
    left
    have s1 := law.step m
    have g1 := law.gain m
    have s2 := law.step (m + 1)
    have g2 := law.gain (m + 1)
    obtain ⟨T, rT, f, e⟩ := law.eq m
    have b := (law_grow h law m).2.2 T (by omega) (h.tail f)
    have g2' : a (m + 2) = D (m + 2) - D (m + 1) - c (m + 2) := g2
    have s2' : D (m + 2) = 2 * (c (m + 2) + D (m + 1) - P (m + 2)) := s2
    show a (m + 1) + c (m + 1) + c (m + 2) ≤ a (m + 2)
    omega

theorem gain_one (law : Law F c D a P) : a 1 = c 1 := by
  have := law.gain 0
  have := law.step 0
  have := law.zero
  have := law.one
  simp at *
  omega


theorem gain_nonneg (h : Rule F) (law : Law F c D a P) (m : Nat) : 0 ≤ a (m + 1) := by
  induction m with
  | zero => rw [gain_one law]; omega
  | succ m ih => have := gain_pos h law (m + 1); omega

/-! ### Interchangeable keys -/

/-- At most `k` rows may be centered together. -/
def Keys (k : Nat) (s : List Nat) : Prop := s.length ≤ k

theorem keys_rule {k : Nat} (pos : 0 < k) : Rule (Keys k) :=
  ⟨fun _ => pos, fun s h => Nat.le_trans s.length_le h⟩

/-- Park the rows `n, n-2, ...` until `j` of them are parked or the rows run out. -/
def pack : Nat → Nat → Conf
  | n, 0 => .home n
  | 0, _ + 1 => .nil
  | 1, _ + 1 => .one
  | n + 2, j + 1 => .park (pack n j)

theorem pack_rows : ∀ n j, (pack n j).rows = n
  | _, 0 => by simp [pack, Conf.home_rows]
  | 0, _ + 1 => rfl
  | 1, _ + 1 => rfl
  | n + 2, j + 1 => by simp [pack, Conf.rows, pack_rows n j]

theorem pack_length : ∀ n j, (pack n j).set.length ≤ j
  | _, 0 => by simp [pack, Conf.home_set]
  | 0, _ + 1 => by simp [pack, Conf.set]
  | 1, _ + 1 => by simp [pack, Conf.set]
  | n + 2, j + 1 => by simpa [pack, Conf.set] using pack_length n j

theorem pack_mono (pos : 0 ≤ a 1) (up : ∀ m, a (m + 1) ≤ a (m + 2)) :
    ∀ n j, (pack n j).val a ≤ (pack (n + 1) j).val a
  | n, 0 => by simp [pack, Conf.home_val]
  | 0, _ + 1 => by simpa [pack, Conf.val] using pos
  | 1, j + 1 => by
      have : a 1 ≤ a 2 := up 0
      have : (pack 0 j).val a = 0 := by cases j <;> simp [pack, Conf.home, Conf.val]
      simp [pack, Conf.val, Conf.rows, pack_rows, this] at *
      omega
  | n + 2, j + 1 => by
      have g : a (n + 2) ≤ a (n + 1 + 2) := up (n + 1)
      have := pack_mono pos up n j
      show _ ≤ (pack (n + 3) (j + 1)).val a
      simp only [pack, Conf.val, pack_rows]
      omega

theorem pack_best (pos : 0 ≤ a 1) (up : ∀ m, a (m + 1) ≤ a (m + 2)) : ∀ (T : Conf) (j : Nat),
    T.set.length ≤ j → T.val a ≤ (pack T.rows j).val a
  | .nil, 0, _ => by simp [pack, Conf.rows, Conf.val, Conf.home]
  | .nil, _ + 1, _ => by simp [pack, Conf.rows, Conf.val]
  | .one, 0, h => by simp [Conf.set] at h
  | .one, _ + 1, _ => by simp [pack, Conf.rows, Conf.val]
  | .skip x, j, h => Int.le_trans (pack_best pos up x j h) (pack_mono pos up _ _)
  | .park x, 0, h => by simp [Conf.set] at h
  | .park x, j + 1, h => by
      have := pack_best pos up x j (by simpa [Conf.set] using h)
      simp only [pack, Conf.val, Conf.rows, pack_rows]
      omega

theorem keys_peak {k : Nat} (law : Law (Keys (k + 1)) c D a P) (m : Nat) :
    P (m + 2) = (pack m k).val a := by
  have h := keys_rule (k := k + 1) (by omega)
  have pos : 0 ≤ a 1 := gain_nonneg h law 0
  have up : ∀ m, a (m + 1) ≤ a (m + 2) := fun m => by
    have : a (m + 1) + c (m + 1) + c (m + 2) ≤ a (m + 2) ∨ m + 1 = 0 := gain_pos h law (m + 1)
    omega
  obtain ⟨T, rT, f, e⟩ := law.eq m
  have b := pack_best pos up T k (by simpa [Keys] using f)
  have b' := law.le (pack m k) (by simpa [Keys] using pack_length m k)
  rw [pack_rows] at b'
  rw [rT] at b
  omega

/-- Total price of the first `n` rows, one click each. -/
def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total c n + c (n + 1)

theorem pack_pair (law : Law F c D a P) : ∀ n j, (pack (n + 1) j).val a + (pack n j).val a =
    D (n + 1) - D (n + 1 - 2 * j) - total c (n + 1) + total c (n + 1 - 2 * j)
  | n, 0 => by simp [pack, Conf.home_val]; omega
  | 0, j + 1 => by
      have := law.gain 0
      have e : 0 + 1 - 2 * (j + 1) = 0 := by omega
      rw [e]
      simp [pack, Conf.val, total] at *
      omega
  | 1, j + 1 => by
      have := law.gain 0
      have g : a 2 = D 2 - D 1 - c 2 := law.gain 1
      have z : (pack 0 j).val a = 0 := by cases j <;> simp [pack, Conf.home, Conf.val]
      have e : 1 + 1 - 2 * (j + 1) = 0 := by omega
      rw [e]
      simp [pack, Conf.val, total, pack_rows, z] at *
      omega
  | n + 2, j + 1 => by
      have := pack_pair law n j
      have g : a (n + 2) = D (n + 2) - D (n + 1) - c (n + 2) := law.gain (n + 1)
      have g' : a (n + 3) = D (n + 3) - D (n + 2) - c (n + 3) := law.gain (n + 2)
      have e : n + 2 + 1 - 2 * (j + 1) = n + 1 - 2 * j := by omega
      have t : total c (n + 2 + 1) = total c (n + 1) + c (n + 2) + c (n + 3) := rfl
      rw [e, t]
      simp only [pack, Conf.val, pack_rows]
      have r : n + 1 + 2 = n + 3 := rfl
      have r' : n + 2 + 1 = n + 3 := rfl
      rw [r, r', g, g']
      omega

/-- The recurrence for `k + 1` interchangeable keys and every price list. -/
theorem keys_step {k : Nat} (law : Law (Keys (k + 1)) c D a P) (m : Nat) :
    D (m + 1) = D m + 2 * D (m + 1 - 2 * (k + 1)) + 2 * total c (m + 1) -
      2 * total c (m + 1 - 2 * (k + 1)) := by
  match m with
  | 0 =>
    have := law.step 0
    have := law.zero
    have := law.one
    have e : 0 + 1 - 2 * (k + 1) = 0 := by omega
    rw [e]
    simp [total] at *
    omega
  | 1 =>
    have s := law.step 0
    have s' : D 2 = 2 * (c 2 + D 1 - P 2) := law.step 1
    have := law.zero
    have := law.one
    have p := keys_peak law 0
    have z : (pack 0 k).val a = 0 := by cases k <;> simp [pack, Conf.home, Conf.val]
    have e : 1 + 1 - 2 * (k + 1) = 0 := by omega
    rw [e]
    simp [total, z] at *
    omega
  | m + 2 =>
    have s : D (m + 2) = 2 * (c (m + 2) + D (m + 1) - P (m + 2)) := law.step (m + 1)
    have s' : D (m + 3) = 2 * (c (m + 3) + D (m + 2) - P (m + 3)) := law.step (m + 2)
    have p := keys_peak law m
    have p' : P (m + 3) = (pack (m + 1) k).val a := keys_peak law (m + 1)
    have q := pack_pair law m k
    have e : m + 2 + 1 - 2 * (k + 1) = m + 1 - 2 * k := by omega
    have t : total c (m + 2 + 1) = total c (m + 1) + c (m + 2) + c (m + 3) := rfl
    rw [e, t]
    show D (m + 3) = _
    omega

/-- The price with `k + 1` interchangeable keys, as an explicit recursion on natural numbers. -/
def bill (k : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => bill k c m + 2 * bill k c (m + 1 - 2 * (k + 1)) +
      2 * (total c (m + 1) - total c (m + 1 - 2 * (k + 1)))
termination_by m => m
decreasing_by all_goals omega

theorem total_mono (c : Nat → Nat) (m : Nat) : ∀ i, total c m ≤ total c (m + i)
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (total_mono c m i) (Nat.le_add_right _ _)

theorem bill_eq {k : Nat} (law : Law (Keys (k + 1)) c D a P) : ∀ m, D m = bill k c m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [law.zero, bill]
    | m + 1 =>
      have i := ih m (by omega)
      have i' := ih (m + 1 - 2 * (k + 1)) (by omega)
      have t := total_mono c (m + 1 - 2 * (k + 1)) (m + 1 - (m + 1 - 2 * (k + 1)))
      have e : m + 1 - 2 * (k + 1) + (m + 1 - (m + 1 - 2 * (k + 1))) = m + 1 := by omega
      rw [e] at t
      rw [keys_step law, bill, i, i']
      omega

/-- With `k + 1` interchangeable keys `bill k c n` is exactly the least price for moving only the
last of `n` rows to the right. -/
theorem keys_exact (k : Nat) (c : Nat → Nat) {n : Nat} (pos : 0 < n) :
    Least (Walk (Keys (k + 1)) c (start n) (goal n)) (bill k c n) := by
  have h := keys_rule (k := k + 1) (by omega)
  obtain ⟨D, a, P, law⟩ := law_exists h c
  obtain ⟨w, l, e⟩ := challenge h law pos
  have := bill_eq law n
  have : w = bill k c n := by omega
  exact this ▸ l

/-! ### Two keys and a table of permitted pairs -/

/-- At most two centers, and two centers `i < m` only when `E i m`. -/
def Pairs (E : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | [_] => True
  | [m, i] => E i m
  | _ :: _ :: _ :: _ => False

theorem pairs_rule (E : Nat → Nat → Prop) : Rule (Pairs E) where
  single _ := trivial
  sub := by
    intro s t h f
    match t with
    | [] => simp at h; subst h; trivial
    | [_] =>
      match s with
      | [] => trivial
      | [_] => trivial
      | _ :: _ :: _ => have := h.length_le; simp at this
    | [m, i] =>
      match s with
      | [] => trivial
      | [_] => trivial
      | [x, y] =>
        have := h.eq_of_length rfl
        rw [this]; exact f
      | _ :: _ :: _ :: _ => have := h.length_le; simp at this
    | _ :: _ :: _ :: _ => exact f.elim

/-- The latest row up to `i` that may be parked beside row `m`, or zero. -/
def latest (E : Nat → Nat → Prop) [DecidableRel E] (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if E (i + 1) m then i + 1 else latest E m i

theorem latest_le (E : Nat → Nat → Prop) [DecidableRel E] (m : Nat) : ∀ i, latest E m i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
      unfold latest
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (latest_le E m i)

theorem latest_ok (E : Nat → Nat → Prop) [DecidableRel E] (m : Nat) :
    ∀ i, latest E m i = 0 ∨ E (latest E m i) m
  | 0 => .inl rfl
  | i + 1 => by
      unfold latest
      split
      · rename_i h; exact .inr h
      · exact latest_ok E m i

theorem latest_max (E : Nat → Nat → Prop) [DecidableRel E] (m : Nat) :
    ∀ i r, 1 ≤ r → r ≤ i → E r m → r ≤ latest E m i
  | 0, r, h, g, _ => by omega
  | i + 1, r, h, g, e => by
      unfold latest
      split
      · exact g
      · rename_i no
        have : r ≠ i + 1 := fun q => no (q ▸ e)
        exact latest_max E m i r h (by omega) e

/-- Park one row `i` among `n`. -/
def lone : Nat → Nat → Conf
  | 0, _ => .nil
  | 1, i => if i = 1 then .one else .skip .nil
  | n + 2, i => if i = n + 2 then .park (.home n) else .skip (lone (n + 1) i)

theorem lone_rows : ∀ n i, (lone n i).rows = n
  | 0, _ => rfl
  | 1, i => by unfold lone; split <;> rfl
  | n + 2, i => by
      unfold lone
      split
      · simp [Conf.rows, Conf.home_rows]
      · simp [Conf.rows, lone_rows (n + 1) i]

theorem lone_set : ∀ n i, 1 ≤ i → i ≤ n → (lone n i).set = [i]
  | 0, i, h, g => by omega
  | 1, i, h, g => by have : i = 1 := by omega
                     simp [lone, this, Conf.set]
  | n + 2, i, h, g => by
      unfold lone
      split
      · rename_i e; simp [Conf.set, Conf.home_rows, Conf.home_set, e]
      · simpa [Conf.set] using lone_set (n + 1) i h (by omega)

theorem Conf.val_of_set (a : Nat → Int) : ∀ T : Conf, T.val a = (T.set.map a).foldr (· + ·) 0
  | .nil => rfl
  | .one => by simp [Conf.val, Conf.set]
  | .skip x => Conf.val_of_set a x
  | .park x => by simp [Conf.val, Conf.set, Conf.val_of_set a x]

theorem Conf.set_bound : ∀ (T : Conf) (i : Nat), i ∈ T.set → 1 ≤ i ∧ i ≤ T.rows
  | .nil, i, h => by simp [Conf.set] at h
  | .one, i, h => by simp [Conf.set] at h; simp [h, Conf.rows]
  | .skip x, i, h => by have := Conf.set_bound x i h; simp [Conf.rows]; omega
  | .park x, i, h => by
      simp [Conf.set] at h
      rcases h with h | h
      · simp [Conf.rows, h]
      · have := Conf.set_bound x i h; simp [Conf.rows]; omega

theorem gain_le (h : Rule F) (law : Law F c D a P) (i : Nat) :
    ∀ j, a (i + 1) ≤ a (i + 1 + j)
  | 0 => Int.le_refl _
  | j + 1 => by
      have := gain_le h law i j
      have g := gain_pos h law (i + 1 + j)
      show _ ≤ a (i + 1 + j + 1)
      omega

/-- With two keys the latest compatible row always wins. Here row zero has value zero. -/
theorem pairs_peak (E : Nat → Nat → Prop) [DecidableRel E] (law : Law (Pairs E) c D a P)
    (z : a 0 = 0) (m : Nat) : P (m + 2) = a (latest E (m + 2) m) := by
  have h := pairs_rule E
  have le := latest_le E (m + 2) m
  -- the value is attained
  have lo : a (latest E (m + 2) m) ≤ P (m + 2) := by
    rcases Nat.eq_zero_or_pos (latest E (m + 2) m) with e | pos
    · rw [e, z]
      have := law.le (.home m) (by simp [Conf.home_set, Pairs])
      simpa [Conf.home_val, Conf.home_rows] using this
    · have s := lone_set m _ pos le
      have ok : E (latest E (m + 2) m) (m + 2) := by
        rcases latest_ok E (m + 2) m with e | e
        · omega
        · exact e
      have := law.le (lone m (latest E (m + 2) m)) (by rw [s, lone_rows]; exact ok)
      rw [lone_rows, Conf.val_of_set, s] at this
      simpa using this
  -- and it is the largest
  obtain ⟨T, rT, f, e⟩ := law.eq m
  have hi : T.val a ≤ a (latest E (m + 2) m) := by
    rw [Conf.val_of_set]
    match k : T.set with
    | [] =>
      simp
      rcases Nat.eq_zero_or_pos (latest E (m + 2) m) with e | pos
      · rw [e, z]; exact Int.le_refl _
      · obtain ⟨r, hr⟩ : ∃ r, latest E (m + 2) m = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
        rw [hr]; exact gain_nonneg h law r
    | [i] =>
      rw [k] at f
      have b := T.set_bound i (by simp [k])
      have q := latest_max E (m + 2) m i b.1 (by omega) f
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have := gain_le h law r (latest E (m + 2) m - (r + 1))
      rw [show r + 1 + (latest E (m + 2) m - (r + 1)) = latest E (m + 2) m by omega] at this
      simpa using this
    | _ :: _ :: _ => rw [k] at f; exact f.elim
  omega

/-- Row values and price for two keys with a table of pairs, as an explicit recursion. At each
row it uses the value of the latest compatible row. -/
def lockTable (E : Nat → Nat → Prop) [DecidableRel E] (c : Nat → Nat) :
    Nat → (Nat → Int) × Int
  | 0 => (fun _ => 0, 0)
  | m + 1 =>
    let t := lockTable E c m
    let d := 2 * (c (m + 1) + t.2 - t.1 (latest E (m + 1) (m - 1)))
    (fun i => if i = m + 1 then d - t.2 - c (m + 1) else t.1 i, d)

def lockBill (E : Nat → Nat → Prop) [DecidableRel E] (c : Nat → Nat) (n : Nat) : Int :=
  (lockTable E c n).2

theorem law_zero (law : Law F c D a P) : Law F c D (fun m => if m = 0 then 0 else a m) P := by
  have same : ∀ T : Conf, T.val (fun m => if m = 0 then 0 else a m) = T.val a := fun T =>
    T.val_congr fun i lo _ => by
      have : i ≠ 0 := by omega
      simp [this]
  exact ⟨law.zero, law.step, fun m => by simpa using law.gain m, law.one,
    fun T f => by rw [same]; exact law.le T f,
    fun m => by
      obtain ⟨T, r, f, e⟩ := law.eq m
      exact ⟨T, r, f, by rw [same]; exact e⟩⟩

theorem lock_eq (E : Nat → Nat → Prop) [DecidableRel E] (law : Law (Pairs E) c D a P)
    (z : a 0 = 0) : ∀ m, lockBill E c m = D m ∧ ∀ i, i ≤ m → (lockTable E c m).1 i = a i := by
  intro m
  induction m with
  | zero => exact ⟨law.zero.symm, fun i hi => by
      have : i = 0 := by omega
      subst this; exact z.symm⟩
  | succ m ih =>
    have r : (lockTable E c m).1 (latest E (m + 1) (m - 1)) = P (m + 1) := by
      match m with
      | 0 => rw [law.one]; rfl
      | m + 1 =>
        have le : latest E (m + 1 + 1) (m + 1 - 1) ≤ m := latest_le E (m + 2) m
        rw [ih.2 _ (by omega)]
        exact (pairs_peak E law z m).symm
    have d : lockBill E c (m + 1) = D (m + 1) := by
      have i := ih.1
      unfold lockBill at i ⊢
      simp only [lockTable]
      rw [r, i, law.step]
    refine ⟨d, fun i hi => ?_⟩
    by_cases e : i = m + 1
    · subst e
      have i := ih.1
      unfold lockBill at i
      simp only [lockTable, if_pos]
      rw [r, i, law.gain, law.step]
    · simp only [lockTable, if_neg e]
      exact ih.2 i (by omega)

/-- The exact two-key recurrence for every table of permitted pairs and every price list. -/
theorem two_keys (E : Nat → Nat → Prop) [DecidableRel E] (c : Nat → Nat) {n : Nat}
    (pos : 0 < n) : ∃ w, Least (Walk (Pairs E) c (start n) (goal n)) w ∧
      (w : Int) = lockBill E c n := by
  have h := pairs_rule E
  obtain ⟨D, a, P, law⟩ := law_exists h c
  obtain ⟨w, l, e⟩ := challenge h law pos
  exact ⟨w, l, by rw [(lock_eq E (law_zero law) rfl n).1]; exact e⟩


/-! ### Numbers from the notes -/

/-- One click costs one. -/
def unit : Nat → Nat := fun _ => 1

/-- The unit price recurrence for two interchangeable keys. -/
theorem two_keys_unit (m : Nat) :
    bill 1 unit (m + 4) = bill 1 unit (m + 3) + 2 * bill 1 unit m + 8 := by
  have e : m + 4 - 2 * (1 + 1) = m := by omega
  have t : total unit (m + 4) - total unit m = 4 := by simp [total, unit]; omega
  show bill 1 unit (m + 3 + 1) = _
  rw [bill, show m + 3 + 1 = m + 4 from rfl, e, t]

/-- The unit price recurrence for three interchangeable keys. -/
theorem three_keys_unit (m : Nat) :
    bill 2 unit (m + 6) = bill 2 unit (m + 5) + 2 * bill 2 unit m + 12 := by
  have e : m + 6 - 2 * (2 + 1) = m := by omega
  have t : total unit (m + 6) - total unit m = 6 := by simp [total, unit]; omega
  show bill 2 unit (m + 5 + 1) = _
  rw [bill, show m + 5 + 1 = m + 6 from rfl, e, t]

theorem two_keys_start : bill 1 unit 0 = 0 ∧ bill 1 unit 1 = 2 ∧ bill 1 unit 2 = 6 ∧
    bill 1 unit 3 = 12 := by
  simp [bill, total, unit]

theorem two_keys_ten : bill 1 unit 10 = 316 := by
  simp [bill, total, unit]

theorem three_keys_twelve : bill 2 unit 12 = 338 := by
  simp [bill, total, unit]

/-- The six locks A B B A A B take 52 clicks. -/
def unlike (labels : List Bool) (i m : Nat) : Prop :=
  labels.getD (i - 1) false ≠ labels.getD (m - 1) false

instance (labels : List Bool) : DecidableRel (unlike labels) := fun _ _ => by
  unfold unlike; infer_instance

theorem six_locks : lockBill (unlike [true, false, false, true, true, false]) unit 6 = 52 := by
  decide

theorem six_locks_alternating :
    lockBill (unlike [true, false, true, false, true, false]) unit 6 = 92 := by
  decide

/-- The marked run rule, stated as in the notes. Every center except row 1 has R directly
above it. In the list of R's every run of marked ones after an unmarked one is even. -/
def supported : (below : Bool) → Board → Bool
  | _, [] => true
  | below, x :: t => (!below || x == R) && supported (x == C) t

/-- The R's from the last row up, with a mark when a center follows directly below. -/
def marks : (below : Bool) → Board → List Bool
  | _, [] => []
  | below, R :: t => below :: marks false t
  | _, C :: t => marks true t
  | _, L :: t => marks false t

def evenRuns : (odd : Bool) → List Bool → Bool
  | _, [] => true
  | odd, true :: m => evenRuns (!odd) m
  | odd, false :: m => !odd && evenRuns false m

@[simp] theorem left_ne : (L == C) = false := rfl
@[simp] theorem right_ne : (R == C) = false := rfl

theorem scan_eq : ∀ (s : Board) (below odd : Bool),
    scan below odd s = (supported below s && evenRuns odd (marks below s))
  | [], below, odd => by cases below <;> simp [scan, supported, marks, evenRuns]
  | L :: t, below, odd => by
      cases below <;> simp [scan, supported, marks, scan_eq t]
  | C :: t, below, odd => by
      cases below <;> simp [scan, supported, marks, scan_eq t]
  | R :: t, below, odd => by
      cases below <;> cases odd <;> simp [scan, supported, marks, evenRuns, scan_eq t]

theorem legal_eq (s : Board) :
    legal s = (supported false s && evenRuns false (marks false s)) := scan_eq s false false

end NightLine
