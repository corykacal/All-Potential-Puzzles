/-!
How many moves can a box need?

Prepend `PlatesOnRods.lean`.

Draft. The box `ruleBox n` shows the Chinese rings with `N = n + 3` rings. It has 8 N - 14 loose solid
parts, and its hardest task needs exactly 2^N - 1 moves (`rule_box`). No box on N shown plates with
two places each needs more than 2^N - 1 moves (`plates_bound`, `rules_bound`), and no box with K full
arrangements needs more than K - 1 slides (`box_bound`).
-/

namespace LongSolutions
open PlatesOnRods

variable {S P I V : Type} {n : Nat}

/-! ### No solution has to visit a position twice -/

/-- A walk of exactly `k` steps. The steps may be one-way. -/
inductive Walk (step : S → S → Prop) (a : S) : Nat → S → Prop
  | stay : Walk step a 0 a
  | go {k b c} : Walk step a k b → step b c → Walk step a (k + 1) c

/-- A walk that ends elsewhere leaves its start for the last time. -/
theorem Walk.leave {step : S → S → Prop} {a b : S} {l : Nat} (w : Walk step a l b) (x : S)
    (ne : b ≠ x) : (∃ m, Walk (fun s t => step s t ∧ t ≠ x) a m b) ∨
      ∃ c m, c ≠ x ∧ step x c ∧ Walk (fun s t => step s t ∧ t ≠ x) c m b := by
  induction w with
  | stay => exact .inl ⟨0, .stay⟩
  | @go _ b c _ h ih =>
    by_cases e : b = x
    · exact .inr ⟨c, 0, ne, e ▸ h, .stay⟩
    · rcases ih e with ⟨m, w⟩ | ⟨d, m, hd, s, w⟩
      · exact .inl ⟨m + 1, .go w ⟨h, ne⟩⟩
      · exact .inr ⟨d, m + 1, hd, s, .go w ⟨h, ne⟩⟩

theorem Walk.mono {step step' : S → S → Prop} (h : ∀ s t, step s t → step' s t) {a b : S}
    {k : Nat} (w : Walk step a k b) : Walk step' a k b := by
  induction w with
  | stay => exact .stay
  | go _ s ih => exact .go ih (h _ _ s)

theorem Walk.first {step : S → S → Prop} {a b c : S} {k : Nat} (h : step a b)
    (w : Walk step b k c) : Walk step a (k + 1) c := by
  induction w with
  | stay => exact .go .stay h
  | go _ s ih => exact .go ih s

open Classical in
/-- **A shortest walk visits nothing twice.** If a walk stays inside a list, then there is a walk
between the same ends with fewer steps than the list has entries. -/
theorem shortcut (step : S → S → Prop) : ∀ (n : Nat) (l : List S), l.length = n → ∀ {a b : S}
    {k : Nat}, a ∈ l → Walk (fun s t => step s t ∧ t ∈ l) a k b →
    ∃ m, m < l.length ∧ Walk step a m b
  | 0, l, hl, a, _, _, ha, _ => by
    rw [List.length_eq_zero.mp hl] at ha
    exact absurd ha (List.not_mem_nil a)
  | n + 1, l, hl, a, b, k, ha, w => by
    by_cases e : b = a
    · exact ⟨0, by omega, e ▸ .stay⟩
    · have len := List.length_erase_of_mem ha
      have next : ∃ c m, c ∈ l.erase a ∧ step a c ∧
          Walk (fun s t => step s t ∧ t ∈ l.erase a) c m b := by
        have far : ∃ c m, c ≠ a ∧ (step a c ∧ c ∈ l) ∧
            Walk (fun s t => (step s t ∧ t ∈ l) ∧ t ≠ a) c m b := by
          rcases w.leave a e with ⟨m, w⟩ | h
          · -- The walk never comes back to its start.
            have : ∀ {m b}, Walk (fun s t => (step s t ∧ t ∈ l) ∧ t ≠ a) a m b → b ≠ a →
                ∃ c m, c ≠ a ∧ (step a c ∧ c ∈ l) ∧
                  Walk (fun s t => (step s t ∧ t ∈ l) ∧ t ≠ a) c m b := by
              intro m b w
              induction w with
              | stay => exact fun h => absurd rfl h
              | @go m b c _ h ih =>
                intro hc
                by_cases e : b = a
                · subst e
                  exact ⟨c, 0, hc, h.1, .stay⟩
                · obtain ⟨d, m, hd, s, w⟩ := ih e
                  exact ⟨d, m + 1, hd, s, .go w h⟩
            exact this w e
          · exact h
        obtain ⟨c, m, hc, ⟨s, cl⟩, w⟩ := far
        exact ⟨c, m, (List.mem_erase_of_ne hc).mpr cl, s, w.mono fun _ _ h =>
          ⟨h.1.1, (List.mem_erase_of_ne h.2).mpr h.1.2⟩⟩
      obtain ⟨c, m, hc, s, w⟩ := next
      obtain ⟨m', hm, w'⟩ := shortcut step n (l.erase a) (by omega) hc w
      exact ⟨m' + 1, by omega, .first s w'⟩

theorem route_walk {Z : Puzzle P} {p q : P} {k : Nat} : Z.Route p k q ↔ Walk Z.move p k q := by
  constructor <;> intro h
  · induction h with
    | stay => exact .stay
    | move _ s ih => exact .go ih s
  · induction h with
    | stay => exact .stay
    | go _ s ih => exact .move ih s

/-- **A puzzle with `N` positions never needs more than `N - 1` moves.** Moves may be one-way. -/
theorem route_bound [Listed P] (Z : Puzzle P) {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ m, m < size P ∧ Z.Route p m q := by
  obtain ⟨m, hm, w⟩ := shortcut Z.move _ (Listed.all : List P) rfl (Listed.complete p)
    ((route_walk.mp r).mono fun _ t h => ⟨h, Listed.complete t⟩)
  exact ⟨m, hm, route_walk.mpr w⟩

/-- **A box with `K` full arrangements never needs more than `K - 1` slides.** The parts may have
any shape and the reading may be anything. -/
theorem box_bound {B : Box V} (read : (V → Bool) → P) (all : List (B.Part → Place))
    (full : ∀ a, B.Fits a → a ∈ all) {a b : B.Part → Place} {k : Nat} (p : B.Turns read a k b) :
    ∃ m, m < all.length ∧ B.Turns read a m b := by
  have start : B.Fits a := by
    induction p with
    | stay h => exact h
    | still _ _ _ _ ih => exact ih
    | turn _ _ _ _ ih => exact ih
  have walk : ∃ m, Walk (fun c d => (B.Fits d ∧ ∃ p, Slide p c d) ∧ d ∈ all) a m b := by
    clear start
    induction p with
    | stay _ => exact ⟨0, .stay⟩
    | still _ h fits _ ih =>
      obtain ⟨m, w⟩ := ih
      exact ⟨m + 1, .go w ⟨⟨fits, _, h⟩, full _ fits⟩⟩
    | turn _ h fits _ ih =>
      obtain ⟨m, w⟩ := ih
      exact ⟨m + 1, .go w ⟨⟨fits, _, h⟩, full _ fits⟩⟩
  obtain ⟨m, w⟩ := walk
  obtain ⟨m, hm, w⟩ := shortcut _ _ all rfl (full a start) w
  have count : ∀ {m b}, Walk (fun c d => B.Fits d ∧ ∃ p, Slide p c d) a m b →
      ∃ k, k ≤ m ∧ B.Turns read a k b := by
    intro m b w
    induction w with
    | stay => exact ⟨0, Nat.le_refl _, .stay start⟩
    | @go m b c _ h ih =>
      obtain ⟨k, hk, t⟩ := ih
      obtain ⟨fits, p, s⟩ := h
      by_cases e : read (B.look c) = read (B.look b)
      · exact ⟨k, by omega, .still t s fits e⟩
      · exact ⟨k + 1, by omega, .turn t s fits e⟩
  obtain ⟨k, hk, t⟩ := count w
  exact ⟨k, by omega, t⟩

/-! ### The row of the Chinese rings -/

/-- The first `n` of `n + 1` rings. -/
def low (x : Fin (n + 1) → Bool) (i : Fin n) : Bool := x i.castSucc

/-- The place of a position of the rings in the row. -/
def rank : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => if x (Fin.last n) then 2 ^ (n + 1) - 1 - rank n (low x) else rank n (low x)

theorem rank_lt : ∀ (n : Nat) (x : Fin n → Bool), rank n x < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, x => by
    have h := rank_lt n (low x)
    unfold rank
    split <;> omega

theorem fin_cases {p : Fin (n + 1) → Prop} (h : ∀ i : Fin n, p i.castSucc) (t : p (Fin.last n)) :
    ∀ i, p i := by
  intro i
  by_cases e : i.val < n
  · exact h ⟨i.val, e⟩
  · have : i = Fin.last n := Fin.ext (by have := i.isLt; show i.val = n; omega)
    exact this ▸ t

theorem rank_inj : ∀ (n : Nat) {x y : Fin n → Bool}, rank n x = rank n y → x = y
  | 0, _, _, _ => funext fun i => i.elim0
  | n + 1, x, y, h => by
    have hx := rank_lt n (low x)
    have hy := rank_lt n (low y)
    unfold rank at h
    cases cx : x (Fin.last n) <;> cases cy : y (Fin.last n) <;> simp only [cx, cy, if_true,
      Bool.false_eq_true, if_false] at h
    · exact funext (fin_cases (fun i => congrFun (rank_inj n h) i) (cx.trans cy.symm))
    · omega
    · omega
    · have same : rank n (low x) = rank n (low y) := by omega
      exact funext (fin_cases (fun i => congrFun (rank_inj n same) i) (cx.trans cy.symm))

/-- The position with the lower rings `x` and the last ring at `b`. -/
def add (x : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) : Bool :=
  if h : i.val < n then x ⟨i.val, h⟩ else b

theorem low_add (x : Fin n → Bool) (b : Bool) : low (add x b) = x := by
  funext i
  show (if h : i.val < n then x ⟨i.val, h⟩ else b) = x i
  rw [dif_pos i.isLt]

theorem add_last (x : Fin n → Bool) (b : Bool) : add x b (Fin.last n) = b := by
  show (if h : n < n then x ⟨n, h⟩ else b) = b
  rw [dif_neg (Nat.lt_irrefl n)]

theorem rank_onto : ∀ (n k : Nat), k < 2 ^ n → ∃ x, rank n x = k
  | 0, k, h => ⟨fun i => i.elim0, by
    have : k < 1 := h
    show 0 = k
    omega⟩
  | n + 1, k, h => by
    by_cases c : k < 2 ^ n
    · obtain ⟨x, hx⟩ := rank_onto n k c
      refine ⟨add x false, ?_⟩
      unfold rank
      rw [add_last, low_add, hx]
      rfl
    · obtain ⟨x, hx⟩ := rank_onto n (2 ^ (n + 1) - 1 - k) (by omega)
      refine ⟨add x true, ?_⟩
      unfold rank
      rw [add_last, low_add, hx, if_pos rfl]
      omega

/-- All rings are off in the first position. -/
theorem rank_zero : ∀ (n : Nat) (x : Fin n → Bool), rank n x = 0 ↔ ∀ j, x j = false
  | 0, _ => ⟨fun _ j => j.elim0, fun _ => rfl⟩
  | n + 1, x => by
    have hx := rank_lt n (low x)
    have ih := rank_zero n (low x)
    unfold rank
    constructor
    · intro h
      cases c : x (Fin.last n) with
      | false =>
        rw [c] at h
        exact fin_cases (fun i => ih.mp h i) c
      | true =>
        rw [c, if_pos rfl] at h
        omega
    · intro h
      rw [h (Fin.last n)]
      exact ih.mpr fun j => h _

/-- In the last position only the last ring is on. -/
theorem rank_last : ∀ (n : Nat) (x : Fin n → Bool),
    rank n x + 1 = 2 ^ n ↔ ∀ j, x j = decide (j.val + 1 = n)
  | 0, _ => ⟨fun _ j => j.elim0, fun _ => rfl⟩
  | n + 1, x => by
    have hx := rank_lt n (low x)
    have zero := rank_zero n (low x)
    unfold rank
    constructor
    · intro h
      cases c : x (Fin.last n) with
      | false =>
        rw [c] at h
        have : rank n (low x) + 1 = 2 ^ (n + 1) := h
        omega
      | true =>
        rw [c, if_pos rfl] at h
        refine fin_cases (fun i => ?_) ?_
        · have l := zero.mp (by omega) i
          have : x i.castSucc = false := l
          rw [this]
          exact (decide_eq_false (by have := i.isLt; show ¬ i.val + 1 = n + 1; omega)).symm
        · rw [c]
          exact (decide_eq_true rfl).symm
    · intro h
      have t : x (Fin.last n) = true := (h _).trans (decide_eq_true rfl)
      have l : rank n (low x) = 0 := zero.mpr fun j => (h j.castSucc).trans
        (decide_eq_false (by have := j.isLt; show ¬ j.val + 1 = n + 1; omega))
      rw [t, if_pos rfl, l]
      omega

/-- The puzzle of the Chinese rings with `n` rings. One ring moves at a time. The first ring is
free. Any other ring moves only while the ring before it is on and all rings before that one are
off. -/
def rings (n : Nat) : Puzzle (Fin n → Bool) where
  move x y := ∃ i : Fin n, y i ≠ x i ∧ (∀ j, j ≠ i → y j = x j) ∧
    ∀ j : Fin n, j.val < i.val → x j = decide (j.val + 1 = i.val)
  changes _ := fun ⟨_, h, _⟩ => h rfl

/-- **The Chinese rings are a row.** A move is a step to a neighbour in the row. -/
theorem rings_row : ∀ (n : Nat) (x y : Fin n → Bool),
    (rings n).move x y ↔ rank n y = rank n x + 1 ∨ rank n x = rank n y + 1
  | 0, _, _ => ⟨fun ⟨i, _⟩ => i.elim0, fun h => by
    have : 0 = 0 + 1 ∨ 0 = 0 + 1 := h
    omega⟩
  | n + 1, x, y => by
    have hx := rank_lt n (low x)
    have hy := rank_lt n (low y)
    have ih := rings_row n (low x) (low y)
    have lastx := rank_last n (low x)
    constructor
    · rintro ⟨i, change, rest, guard⟩
      by_cases c : i.val < n
      · have down : (rings n).move (low x) (low y) := by
          refine ⟨⟨i.val, c⟩, change, fun j ne => rest _ fun h => ne ?_, fun j less => ?_⟩
          · exact Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) h)
          · exact guard j.castSucc less
        have top : y (Fin.last n) = x (Fin.last n) := rest _ fun h => by
          have := congrArg Fin.val h
          have : n = i.val := this
          omega
        have := ih.mp down
        unfold rank
        rw [top]
        split <;> omega
      · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; show i.val = n; omega)
        subst hi
        have same : low y = low x := funext fun j => rest _ fun h => by
          have h := congrArg Fin.val h
          have : j.val = n := h
          have := j.isLt
          omega
        have high := lastx.mpr fun j => guard j.castSucc j.isLt
        unfold rank
        rw [same]
        cases cx : x (Fin.last n) <;> cases cy : y (Fin.last n)
        · exact absurd (cy.trans cx.symm) change
        · simp only [if_true, Bool.false_eq_true, if_false]
          omega
        · simp only [if_true, Bool.false_eq_true, if_false]
          omega
        · exact absurd (cy.trans cx.symm) change
    · intro h
      unfold rank at h
      by_cases top : y (Fin.last n) = x (Fin.last n)
      · have down : (rings n).move (low x) (low y) := by
          apply ih.mpr
          rw [top] at h
          revert h
          split <;> intro h <;> omega
        obtain ⟨i, change, rest, guard⟩ := down
        refine ⟨i.castSucc, change, fin_cases (fun j ne => rest j fun h => ne (by rw [h]))
          fun _ => top, fin_cases (fun j less => guard j less) fun less => ?_⟩
        have less : n < i.val := less
        have := i.isLt
        omega
      · have both : rank n (low x) + 1 = 2 ^ n ∧ rank n (low y) + 1 = 2 ^ n := by
          revert h top
          cases x (Fin.last n) <;> cases y (Fin.last n) <;> simp only [if_true,
            Bool.false_eq_true, if_false] <;> intro h top
          · exact absurd trivial top
          · omega
          · omega
          · exact absurd trivial top
        have same : low y = low x := rank_inj n (by omega)
        refine ⟨Fin.last n, top, fin_cases (fun j _ => congrFun same j) fun ne => absurd rfl ne,
          fin_cases (fun j _ => lastx.mp both.1 j) fun less => ?_⟩
        exact absurd less (Nat.lt_irrefl _)

theorem route_trans {Z : Puzzle P} {p q r : P} {k l : Nat} (a : Z.Route p k q)
    (b : Z.Route q l r) : Z.Route p (k + l) r := by
  induction b with
  | stay => exact a
  | move _ h ih => exact .move ih h

theorem route_back {Z : Puzzle P} (undo : Z.Undoable) {p q : P} {k : Nat} (a : Z.Route p k q) :
    Z.Route q k p := by
  induction a with
  | stay => exact .stay
  | move _ h ih =>
    have := route_trans (.move .stay (undo _ _ h)) ih
    rwa [Nat.zero_add, Nat.add_comm] at this

theorem rings_undoable (n : Nat) : (rings n).Undoable := fun x y h =>
  (rings_row n y x).mpr ((rings_row n x y).mp h).symm

/-- How far apart two positions are in the row. -/
def apart (x y : Fin n → Bool) : Nat := (rank n x - rank n y) + (rank n y - rank n x)

theorem rings_walk (n : Nat) : ∀ (d : Nat) (x y : Fin n → Bool), rank n y = rank n x + d →
    (rings n).Route x d y
  | 0, x, y, h => by
    rw [rank_inj n h]
    exact .stay
  | d + 1, x, y, h => by
    have := rank_lt n y
    obtain ⟨z, hz⟩ := rank_onto n (rank n x + d) (by omega)
    exact .move (rings_walk n d x z hz) ((rings_row n z y).mpr (.inl (by omega)))

/-- **All solution lengths of the Chinese rings.** From one position to another there are
solutions with as many moves as the two are apart, with two more, with four more, and so on, and
there are no others. -/
theorem rings_lengths (n : Nat) (x y : Fin (n + 1) → Bool) (k : Nat) :
    (rings (n + 1)).Route x k y ↔ ∃ j, k = apart x y + 2 * j := by
  constructor
  · intro r
    have : rank _ x ≤ rank _ y + k ∧ rank _ y ≤ rank _ x + k ∧
        (rank _ x + rank _ y + k) % 2 = 0 := by
      induction r with
      | stay => omega
      | move _ h ih =>
        have := (rings_row _ _ _).mp h
        omega
    exact ⟨(k - apart x y) / 2, by unfold apart; omega⟩
  · rintro ⟨j, rfl⟩
    have direct : (rings (n + 1)).Route x (apart x y) y := by
      unfold apart
      by_cases h : rank _ x ≤ rank _ y
      · exact rings_walk _ _ x y (by omega)
      · exact route_back (rings_undoable _) (rings_walk _ _ y x (by omega))
    have wait : ∀ j, (rings (n + 1)).Route y (2 * j) y := by
      intro j
      have hy := rank_lt _ y
      have room : 2 ≤ 2 ^ (n + 1) := by
        have := Nat.pos_pow_of_pos n (show 0 < 2 by decide)
        omega
      have near : ∃ z, (rings (n + 1)).move y z := by
        by_cases h : rank _ y = 0
        · obtain ⟨z, hz⟩ := rank_onto (n + 1) 1 (by omega)
          exact ⟨z, (rings_row _ _ _).mpr (.inl (by omega))⟩
        · obtain ⟨z, hz⟩ := rank_onto (n + 1) (rank _ y - 1) (by omega)
          exact ⟨z, (rings_row _ _ _).mpr (.inr (by omega))⟩
      obtain ⟨z, hz⟩ := near
      induction j with
      | zero => exact .stay
      | succ j ih => exact .move (.move ih hz) (rings_undoable _ _ _ hz)
    exact route_trans direct (wait j)

/-- The position with no ring on. -/
def allOff (n : Nat) : Fin n → Bool := fun _ => false

/-- The position with only the last ring on. -/
def lastOn (n : Nat) : Fin n → Bool := fun j => decide (j.val + 1 = n)

/-! ### The rings as rules on at most three plates -/

section turns

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool} {k l m m' : Nat}

theorem turns_trans (p : Turns L read s k m t) (q : Turns L read t l m' u) :
    Turns L read s (k + l) (m + m') u := by
  induction q with
  | stay _ => exact p
  | still _ a b c ih => exact .still ih a b c
  | turn _ a b c ih => exact .turn ih a b c

theorem move_symm (h : OneMove s t) : OneMove t s := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, fun e => a e.symm, fun j hj => (b j hj).symm⟩

theorem turns_symm (p : Turns L read s k m t) : ∃ m, Turns L read t k m s := by
  induction p with
  | stay a => exact ⟨0, .stay a⟩
  | still p a b c ih =>
    obtain ⟨m, q⟩ := ih
    have h := turns_trans (Turns.still (.stay b) (move_symm a) p.finish c.symm) q
    rw [Nat.zero_add] at h
    exact ⟨_, h⟩
  | turn p a b c ih =>
    obtain ⟨m, q⟩ := ih
    have h := turns_trans (Turns.turn (.stay b) (move_symm a) p.finish fun e => c e.symm) q
    rw [Nat.add_comm] at h
    exact ⟨_, h⟩

/-- A machine is a puzzle if it has one resting state for every position, hidden moves lead from
every state to a resting state, and the resting states are joined like the positions. -/
theorem machine_of {Z : Puzzle P} (rest : P → I → Bool) (good : ∀ p, L (rest p) ∧ read (rest p) = p)
    (settle : ∀ s, L s → ∃ m, Turns L read s 0 m (rest (read s)))
    (cross : ∀ p q, Z.move p q → ∃ m, Turns L read (rest p) 1 m (rest q))
    (sound : ∀ s t, L s → L t → OneMove s t → read t ≠ read s → Z.move (read s) (read t)) :
    Machine L read Z where
  shows p := ⟨_, good p⟩
  same k s t hs ht := by
    constructor
    · rintro ⟨m, p⟩
      clear ht
      induction p with
      | stay _ => exact .stay
      | still _ _ _ e ih => exact e ▸ ih
      | turn p a b e ih => exact .move ih (sound _ _ p.finish b a e)
    · intro r
      have go : ∀ {k q}, Z.Route (read s) k q → ∃ m, Turns L read (rest (read s)) k m (rest q) := by
        intro k q r
        induction r with
        | stay => exact ⟨0, .stay (good _).1⟩
        | move _ h ih =>
          obtain ⟨m, p⟩ := ih
          obtain ⟨m', p'⟩ := cross _ _ h
          exact ⟨_, turns_trans p p'⟩
      obtain ⟨_, p1⟩ := settle s hs
      obtain ⟨_, p2⟩ := go r
      obtain ⟨_, p3⟩ := settle t ht
      obtain ⟨_, p3⟩ := turns_symm p3
      have all := turns_trans (turns_trans p1 p2) p3
      rw [Nat.zero_add, Nat.add_zero] at all
      exact ⟨_, all⟩

end turns

/-- The plates for `n + 3` rings. Every ring has a plate, and every ring but the first has a twin.
The plate `rest j` is on only while the rings `0` to `j + 1` are all off. -/
inductive Plate (n : Nat)
  | ring (i : Fin (n + 3))
  | twin (i : Fin (n + 2))
  | rest (j : Fin n)

/-- This choice says that ring `i` is on and held. -/
def held (i : Fin (n + 2)) : Plate n × Bool :=
  if i.val = 0 then (.ring 0, true) else (.twin ⟨i.val - 1, by omega⟩, true)

/-- This choice says that the rings `0` to `j` are all off. -/
def clear (j : Nat) (h : j < n + 1) : Plate n × Bool :=
  if h' : j = 0 then (.ring 0, false) else (.rest ⟨j - 1, by omega⟩, true)

/-- A twin follows its ring. -/
def followRule (i : Fin (n + 2)) : Rule (Plate n) := [(.ring i.succ, true), (.twin i, false)]

/-- While a ring is ahead of its twin, the ring before it is on and held. -/
def heldRule (i : Fin (n + 2)) : Rule (Plate n) :=
  [(.ring i.succ, false), (.twin i, true), held i]

/-- While a ring is ahead of its twin, all rings before the last one are off. -/
def clearRule (i : Fin (n + 1)) : Rule (Plate n) :=
  [(.ring i.succ.succ, false), (.twin i.succ, true), clear i.val i.isLt]

/-- While `rest j` is on, ring `j + 1` is off. -/
def offRule (j : Fin n) : Rule (Plate n) :=
  [(.rest j, false), (.ring ⟨j.val + 1, by omega⟩, false)]

/-- While `rest j` is on, all earlier rings are off as well. -/
def chainRule (j : Fin n) : Rule (Plate n) := [(.rest j, false), clear j.val (by omega)]

/-- The rules for `n + 3` rings. -/
def ringRules (n : Nat) : List (Rule (Plate n)) :=
  (fins (n + 2)).map followRule ++ ((fins (n + 2)).map heldRule ++
    ((fins (n + 1)).map clearRule ++ ((fins n).map offRule ++ (fins n).map chainRule)))

theorem ringRules_small : ∀ c, c ∈ ringRules n → c.length ≤ 3 := by
  intro c hc
  simp only [ringRules, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
    simp [followRule, heldRule, clearRule, offRule, chainRule]

theorem ringRules_length : (ringRules n).length = 5 * n + 5 := by
  simp only [ringRules, List.length_append, List.length_map, fins_length]
  omega

instance : Listed (Plate n) where
  all := (fins (n + 3)).map .ring ++ ((fins (n + 2)).map .twin ++ (fins n).map .rest)
  complete a := by
    simp only [List.mem_append, List.mem_map]
    cases a with
    | ring i => exact .inl ⟨i, fins_complete _ i, rfl⟩
    | twin i => exact .inr (.inl ⟨i, fins_complete _ i, rfl⟩)
    | rest i => exact .inr (.inr ⟨i, fins_complete _ i, rfl⟩)

theorem size_plate : size (Plate n) = 3 * n + 5 := by
  show ((fins (n + 3)).map Plate.ring ++ ((fins (n + 2)).map Plate.twin ++
    (fins n).map Plate.rest)).length = _
  simp only [List.length_append, List.length_map, fins_length]
  omega

/-- The rings `0` to `j` are all off, as far as the plates know. -/
def Clear (s : Plate n → Bool) : Nat → Prop
  | 0 => s (.ring 0) = false
  | j + 1 => ∃ h : j < n, s (.rest ⟨j, h⟩) = true

/-- The legal states in words. -/
structure Legal (s : Plate n → Bool) : Prop where
  follow : ∀ i, s (.twin i) = true → s (.ring i.succ) = true
  first : s (.ring 1) = true → s (.twin 0) = false → s (.ring 0) = true
  held : ∀ i : Fin (n + 1), s (.ring i.succ.succ) = true → s (.twin i.succ) = false →
    s (.twin i.castSucc) = true
  clear : ∀ i : Fin (n + 1), s (.ring i.succ.succ) = true → s (.twin i.succ) = false →
    Clear s i.val
  off : ∀ j : Fin n, s (.rest j) = true → s (.ring ⟨j.val + 1, by omega⟩) = false
  chain : ∀ j : Fin n, s (.rest j) = true → Clear s j.val

theorem holds_two {a b : I × Bool} {s : I → Bool} :
    Holds [a, b] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 := by
  constructor
  · intro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)
  · intro h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

theorem holds_three {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 ∨ s c.1 = c.2 := by
  constructor
  · intro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h | h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (Or.inl (h ▸ e))
    · exact Or.inr (Or.inr (h ▸ e))
  · intro h
    rcases h with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩

theorem clear_iff (s : Plate n → Bool) (j : Nat) (h : j < n + 1) :
    s (clear j h).1 = (clear j h).2 ↔ Clear s j := by
  unfold clear
  cases j with
  | zero => exact Iff.rfl
  | succ j => exact ⟨fun e => ⟨by omega, e⟩, fun ⟨_, e⟩ => e⟩

/-- The list of rules says exactly which states are legal. -/
theorem ringRules_iff {s : Plate n → Bool} : Meets (ringRules n) s ↔ Legal s := by
  have pick : ∀ {a b : Bool} {p : Prop}, (a = false ∨ b = true ∨ p) ↔
      (a = true → b = false → p) := by
    intro a b p
    cases a <;> cases b <;> simp
  have pick' : ∀ {a : Bool} {p : Prop}, (a = false ∨ p) ↔ (a = true → p) := by
    intro a p
    cases a <;> simp
  have mem : ∀ {m : Nat} {f : Fin m → Rule (Plate n)} {c}, (∃ i, i ∈ fins m ∧ f i = c) ↔
      ∃ i, f i = c := fun {_ _ _} => ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, fins_complete _ i, h⟩⟩
  have split : Meets (ringRules n) s ↔ (∀ i, Holds (followRule i) s) ∧ (∀ i, Holds (heldRule i) s) ∧
      (∀ i, Holds (clearRule i) s) ∧ (∀ i, Holds (offRule i) s) ∧ ∀ i, Holds (chainRule i) s := by
    unfold Meets ringRules
    simp only [List.mem_append, List.mem_map, mem]
    constructor
    · intro h
      exact ⟨fun i => h _ (.inl ⟨i, rfl⟩), fun i => h _ (.inr (.inl ⟨i, rfl⟩)),
        fun i => h _ (.inr (.inr (.inl ⟨i, rfl⟩))), fun i => h _ (.inr (.inr (.inr (.inl ⟨i, rfl⟩)))),
        fun i => h _ (.inr (.inr (.inr (.inr ⟨i, rfl⟩))))⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩ c (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact h1 i
      · exact h2 i
      · exact h3 i
      · exact h4 i
      · exact h5 i
  have e1 : ∀ i, Holds (followRule i) s ↔ (s (.twin i) = true → s (.ring i.succ) = true) := by
    intro i
    rw [followRule, holds_two, or_comm]
    exact pick'
  have e2 : ∀ i, Holds (heldRule i) s ↔ (s (.ring i.succ) = true → s (.twin i) = false →
      s (held i).1 = (held i).2) := by
    intro i
    rw [heldRule, holds_three]
    exact pick
  have e3 : ∀ i : Fin (n + 1), Holds (clearRule i) s ↔ (s (.ring i.succ.succ) = true →
      s (.twin i.succ) = false → Clear s i.val) := by
    intro i
    rw [clearRule, holds_three, clear_iff]
    exact pick
  have e4 : ∀ j : Fin n, Holds (offRule j) s ↔ (s (.rest j) = true →
      s (.ring ⟨j.val + 1, by omega⟩) = false) := by
    intro j
    rw [offRule, holds_two]
    exact pick'
  have e5 : ∀ j : Fin n, Holds (chainRule j) s ↔ (s (.rest j) = true → Clear s j.val) := by
    intro j
    rw [chainRule, holds_two, clear_iff]
    exact pick'
  rw [split]
  simp only [e1, e2, e3, e4, e5]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2 0, fun i => h2 i.succ, h3, h4, h5⟩
  · intro h
    refine ⟨h.follow, fun i => ?_, h.clear, h.off, h.chain⟩
    refine Fin.cases h.first (fun i => h.held i) i

/-- What the plates show. -/
def shown (s : Plate n → Bool) (i : Fin (n + 3)) : Bool := s (.ring i)

/-- If the plates know that the first rings are off, then they are off. -/
theorem Legal.clear_off {s : Plate n → Bool} (h : Legal s) : ∀ (j : Nat), Clear s j →
    ∀ i : Fin (n + 3), i.val ≤ j → s (.ring i) = false
  | 0, c, i, hi => by
    have : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    exact this ▸ c
  | j + 1, ⟨lt, c⟩, i, hi => by
    by_cases e : i.val = j + 1
    · have : i = ⟨j + 1, by omega⟩ := Fin.ext e
      exact this ▸ h.off ⟨j, lt⟩ c
    · exact h.clear_off j (h.chain ⟨j, lt⟩ c) i (by omega)

/-- While a ring is ahead of its twin, the rings before it are as they have to be. -/
theorem Legal.guard {s : Plate n → Bool} (h : Legal s) {i : Fin (n + 2)}
    (on : s (.ring i.succ) = true) (ahead : s (.twin i) = false) :
    ∀ j : Fin (n + 3), j.val < i.val + 1 → s (.ring j) = decide (j.val + 1 = i.val + 1) := by
  revert on ahead
  refine Fin.cases ?_ (fun i => ?_) i
  · intro on ahead j hj
    have : j = 0 := Fin.ext (by have h : j.val < 0 + 1 := hj; show j.val = 0; omega)
    subst this
    exact h.first on ahead
  · intro on ahead j hj
    have hj : j.val < i.val + 1 + 1 := hj
    by_cases e : j.val = i.val + 1
    · have : j = i.castSucc.succ := Fin.ext e
      subst this
      exact (h.follow _ (h.held i on ahead)).trans
        (decide_eq_true (by show i.val + 1 + 1 = i.val + 1 + 1; rfl)).symm
    · rw [h.clear_off i.val (h.clear i on ahead) j (by omega)]
      exact (decide_eq_false (by show ¬ j.val + 1 = i.val + 1 + 1; omega)).symm

theorem ring_cases (i : Fin (n + 3)) : i = 0 ∨ ∃ j : Fin (n + 2), i = j.succ :=
  Fin.cases (motive := fun i => i = 0 ∨ ∃ j : Fin (n + 2), i = j.succ) (.inl rfl)
    (fun j => .inr ⟨j, rfl⟩) i

/-- Whatever the plates do, the rings move by their own law. -/
theorem legal_sound {s t : Plate n → Bool} (hs : Legal s) (ht : Legal t) (move : OneMove s t)
    (ne : shown t ≠ shown s) : (rings (n + 3)).move (shown s) (shown t) := by
  obtain ⟨p, change, rest⟩ := move
  have still : ∀ i, p ≠ .ring i → shown t i = shown s i := fun i h => rest _ fun e => h e.symm
  cases p with
  | twin i => exact absurd (funext fun i => still i (by simp)) ne
  | rest i => exact absurd (funext fun i => still i (by simp)) ne
  | ring i =>
    refine ⟨i, change, fun j hj => rest _ (by simpa using hj), ?_⟩
    intro j hj
    obtain rfl | ⟨i, rfl⟩ := ring_cases i
    · exact absurd hj (Nat.not_lt_zero _)
    have twin : t (.twin i) = s (.twin i) := rest _ (by simp)
    have same : t (.ring j) = s (.ring j) := rest _ (by
      intro e
      have e := Plate.ring.inj e
      rw [e] at hj
      exact Nat.lt_irrefl _ hj)
    cases a : s (.ring i.succ) with
    | true =>
      have b : t (.ring i.succ) = false := by
        cases b : t (.ring i.succ) with
        | false => rfl
        | true => exact absurd (b.trans a.symm) change
      have c : t (.twin i) = false := by
        cases c : t (.twin i) with
        | false => rfl
        | true => exact absurd ((ht.follow i c).symm.trans b) (by simp)
      exact hs.guard a (twin.symm.trans c) j hj
    | false =>
      have b : t (.ring i.succ) = true := by
        cases b : t (.ring i.succ) with
        | true => rfl
        | false => exact absurd (b.trans a.symm) change
      have c : s (.twin i) = false := by
        cases c : s (.twin i) with
        | false => rfl
        | true => exact absurd ((hs.follow i c).symm.trans a) (by simp)
      exact same.symm.trans (ht.guard b (twin.trans c) j hj)

/-- All twins agree with their rings, and the first `t` of the plates `rest j` are on. -/
def calm (x : Fin (n + 3) → Bool) (t : Nat) : Plate n → Bool
  | .ring i => x i
  | .twin i => x i.succ
  | .rest j => decide (j.val < t)

theorem calm_legal {x : Fin (n + 3) → Bool} {t : Nat}
    (ok : ∀ i : Fin (n + 3), i.val ≤ t → 0 < t → x i = false) : Legal (calm x t) where
  follow _ h := h
  first a b := absurd (Eq.trans (Eq.symm a) b) (by simp)
  held i a b := absurd (Eq.trans (Eq.symm a) b) (by simp)
  clear i a b := absurd (Eq.trans (Eq.symm a) b) (by simp)
  off j h := by
    have : j.val < t := of_decide_eq_true h
    exact ok _ (by show j.val + 1 ≤ t; omega) (by omega)
  chain j h := by
    have l : j.val < t := of_decide_eq_true h
    cases e : j.val with
    | zero => exact ok 0 (Nat.zero_le _) (by omega)
    | succ i => exact ⟨by omega, decide_eq_true (by show i < t; omega)⟩

theorem calm_raise {x : Fin (n + 3) → Bool} : ∀ t : Nat, t ≤ n →
    (∀ i : Fin (n + 3), i.val ≤ t → 0 < t → x i = false) →
    ∃ m, Turns Legal shown (calm x 0) 0 m (calm x t)
  | 0, _, ok => ⟨0, .stay (calm_legal ok)⟩
  | t + 1, le, ok => by
    obtain ⟨m, p⟩ := calm_raise (x := x) t (by omega) fun i hi _ => ok i (by omega) (by omega)
    refine ⟨m + 1, .still p ⟨.rest ⟨t, by omega⟩, ?_, fun j hj => ?_⟩ (calm_legal ok) rfl⟩
    · show decide (t < t + 1) ≠ decide (t < t)
      simp
    · cases j with
      | rest j =>
        have : j.val ≠ t := fun e => hj (congrArg Plate.rest (Fin.ext e))
        show decide (j.val < t + 1) = decide (j.val < t)
        by_cases h : j.val < t
        · rw [decide_eq_true h, decide_eq_true (by omega)]
        · rw [decide_eq_false h, decide_eq_false (by omega)]
      | _ => rfl

open Classical in
/-- From every legal state hidden moves lead to the calm state. -/
theorem legal_settle {s : Plate n → Bool} (h : Legal s) :
    ∃ m, Turns Legal shown s 0 m (calm (shown s) 0) := by
  -- First the twins catch up, one after the other.
  let f : Nat → Plate n → Bool := fun t p => match p with
    | .ring i => s (.ring i)
    | .twin i => if i.val < t then s (.ring i.succ) else s (.twin i)
    | .rest j => s (.rest j)
  have either : ∀ t (i : Fin (n + 2)), f t (.twin i) = s (.twin i) ∨
      f t (.twin i) = s (.ring i.succ) := by
    intro t i
    show (if i.val < t then s (.ring i.succ) else s (.twin i)) = _ ∨
      (if i.val < t then s (.ring i.succ) else s (.twin i)) = _
    split
    · exact .inr rfl
    · exact .inl rfl
  have keep : ∀ t (i : Fin (n + 2)), s (.twin i) = true → f t (.twin i) = true := by
    intro t i e
    rcases either t i with c | c
    · exact c.trans e
    · exact c.trans (h.follow i e)
  have drop : ∀ t (i : Fin (n + 2)), s (.ring i.succ) = true → f t (.twin i) = false →
      s (.twin i) = false := by
    intro t i e c
    cases d : s (.twin i) with
    | false => rfl
    | true => exact absurd ((keep t i d).symm.trans c) (by simp)
  have clear : ∀ t j, Clear s j → Clear (f t) j := by
    intro t j c
    cases j with
    | zero => exact c
    | succ j => exact c
  have legal : ∀ t, Legal (f t) := by
    intro t
    refine ⟨fun i e => ?_, fun a b => h.first a (drop t 0 a b), fun i a b => ?_, fun i a b => ?_,
      h.off, fun j c => clear t _ (h.chain j c)⟩
    · rcases either t i with c | c
      · exact h.follow i (c.symm.trans e)
      · exact c.symm.trans e
    · exact keep t _ (h.held i a (drop t _ a b))
    · exact clear t _ (h.clear i a (drop t _ a b))
  have follow : ∀ t, ∃ m, Turns Legal shown s 0 m (f t) := by
    intro t
    induction t with
    | zero =>
      have : f 0 = s := by
        funext p
        cases p with
        | twin i => exact if_neg (Nat.not_lt_zero _)
        | _ => rfl
      rw [this]
      exact ⟨0, .stay h⟩
    | succ t ih =>
      obtain ⟨m, p⟩ := ih
      have same : ∀ q : Plate n, (∀ i : Fin (n + 2), i.val = t → q ≠ .twin i) →
          f (t + 1) q = f t q := by
        intro q hq
        cases q with
        | twin i =>
          have : i.val ≠ t := fun e => hq i e rfl
          show (if i.val < t + 1 then _ else _) = if i.val < t then _ else _
          by_cases c : i.val < t
          · rw [if_pos c, if_pos (by omega)]
          · rw [if_neg c, if_neg (by omega)]
        | _ => rfl
      by_cases e : f (t + 1) = f t
      · exact ⟨m, e ▸ p⟩
      · by_cases lt : t < n + 2
        · refine ⟨m + 1, .still p ⟨.twin ⟨t, lt⟩, fun c => e (funext fun q => ?_), fun q hq =>
            same q fun i hi c => hq (c.trans (congrArg Plate.twin (Fin.ext hi)))⟩ (legal _) rfl⟩
          by_cases d : ∃ i : Fin (n + 2), i.val = t ∧ q = .twin i
          · obtain ⟨i, hi, rfl⟩ := d
            have : i = ⟨t, lt⟩ := Fin.ext hi
            exact this ▸ c
          · exact same q fun i hi c => d ⟨i, hi, c⟩
        · exact absurd (funext fun q => same q fun i hi _ => by have := i.isLt; omega) e
  -- Now every ring agrees with its twin, and the other helpers go off, the last one first.
  let g : Nat → Plate n → Bool := fun t p => match p with
    | .ring i => s (.ring i)
    | .twin i => s (.ring i.succ)
    | .rest j => if j.val + t < n then s (.rest j) else false
  have on : ∀ t (j : Fin n), g t (.rest j) = true → j.val + t < n ∧ s (.rest j) = true := by
    intro t j e
    have e : (if j.val + t < n then s (.rest j) else false) = true := e
    by_cases c : j.val + t < n
    · rw [if_pos c] at e
      exact ⟨c, e⟩
    · rw [if_neg c] at e
      exact absurd e (by simp)
  have legal' : ∀ t, Legal (g t) := by
    intro t
    refine ⟨fun i e => e, fun a b => absurd (Eq.trans (Eq.symm a) b) (by simp),
      fun i a b => absurd (Eq.trans (Eq.symm a) b) (by simp),
      fun i a b => absurd (Eq.trans (Eq.symm a) b) (by simp), fun j c => h.off j (on t j c).2,
      fun j c => ?_⟩
    obtain ⟨less, c⟩ := on t j c
    have d := h.chain j c
    revert d
    cases e : j.val with
    | zero => exact id
    | succ i =>
      rintro ⟨lt, d⟩
      refine ⟨lt, ?_⟩
      show (if i + t < n then s (.rest ⟨i, lt⟩) else false) = true
      rw [if_pos (by omega)]
      exact d
  have sink : ∀ t, ∃ m, Turns Legal shown (g 0) 0 m (g t) := by
    intro t
    induction t with
    | zero => exact ⟨0, .stay (legal' 0)⟩
    | succ t ih =>
      obtain ⟨m, p⟩ := ih
      have same : ∀ q : Plate n, (∀ i : Fin n, i.val + t + 1 = n → q ≠ .rest i) →
          g (t + 1) q = g t q := by
        intro q hq
        cases q with
        | rest i =>
          have : i.val + t + 1 ≠ n := fun e => hq i e rfl
          show (if i.val + (t + 1) < n then _ else _) = if i.val + t < n then _ else _
          by_cases c : i.val + t < n
          · rw [if_pos c, if_pos (by omega)]
          · rw [if_neg c, if_neg (by omega)]
        | _ => rfl
      by_cases e : g (t + 1) = g t
      · exact ⟨m, e ▸ p⟩
      · by_cases lt : t < n
        · refine ⟨m + 1, .still p ⟨.rest ⟨n - t - 1, by omega⟩, fun c => e (funext fun q => ?_),
            fun q hq => same q fun i hi c => hq (c.trans (congrArg Plate.rest
              (Fin.ext (by show i.val = n - t - 1; omega))))⟩ (legal' _) rfl⟩
          by_cases d : ∃ i : Fin n, i.val + t + 1 = n ∧ q = .rest i
          · obtain ⟨i, hi, rfl⟩ := d
            have : i = ⟨n - t - 1, by omega⟩ := Fin.ext (by show i.val = n - t - 1; omega)
            exact this ▸ c
          · exact same q fun i hi c => d ⟨i, hi, c⟩
        · exact absurd (funext fun q => same q fun i hi _ => by omega) e
  obtain ⟨m1, p1⟩ := follow (n + 2)
  obtain ⟨m2, p2⟩ := sink n
  have e1 : f (n + 2) = g 0 := by
    funext p
    cases p with
    | ring i => rfl
    | twin i => exact if_pos i.isLt
    | rest j => exact (if_pos j.isLt).symm
  have e2 : g n = calm (shown s) 0 := by
    funext p
    cases p with
    | ring i => rfl
    | twin i => rfl
    | rest j =>
      have off : decide (j.val < 0) = false := decide_eq_false (Nat.not_lt_zero _)
      exact (if_neg (show ¬ j.val + n < n by omega)).trans off.symm
  rw [e1] at p1
  rw [e2] at p2
  exact ⟨_, turns_trans p1 p2⟩

/-- Every move of the rings can be played from calm state to calm state. -/
theorem legal_cross {x y : Fin (n + 3) → Bool} (h : (rings (n + 3)).move x y) :
    ∃ m, Turns Legal shown (calm x 0) 1 m (calm y 0) := by
  have ne : x ≠ y := fun e => (rings (n + 3)).changes x (by rw [← e] at h; exact h)
  have quiet : ∀ x : Fin (n + 3) → Bool, Legal (calm x 0) := fun x =>
    calm_legal fun _ _ h => absurd h (Nat.lt_irrefl _)
  obtain ⟨i, change, rest, guard⟩ := h
  -- It is enough to turn a ring on. Turning it off is the same play backwards.
  have turnOn : ∀ x y : Fin (n + 3) → Bool, ∀ i : Fin (n + 2), x i.succ = false → y i.succ = true →
      (∀ j, j ≠ i.succ → y j = x j) →
      (∀ j : Fin (n + 3), j.val < i.val + 1 → x j = decide (j.val + 1 = i.val + 1)) →
      ∃ m, Turns Legal shown (calm x 0) 1 m (calm y 0) := by
    intro x y i hx hy rest guard
    have low : ∀ j : Fin (n + 3), j.val ≤ i.val - 1 → 0 < i.val - 1 → x j = false := by
      intro j h1 h2
      rw [guard j (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨m, up⟩ := calm_raise (x := x) (i.val - 1) (by omega) low
    let u : Plate n → Bool := fun p => match p with
      | .ring j => y j
      | .twin j => x j.succ
      | .rest j => decide (j.val < i.val - 1)
    have other : ∀ j : Fin (n + 2), y j.succ = true → x j.succ = false → j = i := by
      intro j a b
      apply Classical.byContradiction
      intro c
      have := rest j.succ fun e => c (Fin.succ_inj.mp e)
      rw [a, b] at this
      exact absurd this (by simp)
    have lowy : ∀ j : Fin (n + 3), j.val ≤ i.val - 1 → 0 < i.val - 1 → y j = false := by
      intro j h1 h2
      rw [rest j fun e => by
        have : j.val = i.val + 1 := congrArg (fun k : Fin (n + 3) => k.val) e
        omega]
      exact low j h1 h2
    have legal : Legal u := by
      refine ⟨fun j e => ?_, fun a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j e => ?_,
        fun j e => ?_⟩
      · by_cases c : j = i
        · exact c ▸ hy
        · exact (rest _ fun e => c (Fin.succ_inj.mp e)).trans e
      · have c : (0 : Fin (n + 2)) = i := other 0 a b
        have z : y 0 = x 0 := rest _ (by
          intro e
          have : (0 : Nat) = i.val + 1 := congrArg (fun k : Fin (n + 3) => k.val) e
          omega)
        show y 0 = true
        rw [z, guard 0 (by show 0 < i.val + 1; omega)]
        exact decide_eq_true (by rw [← c]; rfl)
      · have c := other j.succ a b
        show x j.castSucc.succ = true
        have hi : i.val = j.val + 1 := by rw [← c]; rfl
        rw [guard _ (by show j.val + 1 < i.val + 1; omega)]
        exact decide_eq_true (by show j.val + 1 + 1 = i.val + 1; omega)
      · have c := other j.succ a b
        have hi : i.val = j.val + 1 := by rw [← c]; rfl
        cases e : j.val with
        | zero =>
          show y 0 = false
          rw [rest 0 fun e => by
            have : (0 : Nat) = i.val + 1 := congrArg (fun k : Fin (n + 3) => k.val) e
            omega, guard 0 (by show 0 < i.val + 1; omega)]
          exact decide_eq_false (by show ¬ 0 + 1 = i.val + 1; omega)
        | succ k => exact ⟨by omega, decide_eq_true (by show k < i.val - 1; omega)⟩
      · have l : j.val < i.val - 1 := of_decide_eq_true e
        exact lowy _ (by show j.val + 1 ≤ i.val - 1; omega) (by omega)
      · have l : j.val < i.val - 1 := of_decide_eq_true e
        cases c : j.val with
        | zero => exact lowy 0 (Nat.zero_le _) (by omega)
        | succ k => exact ⟨by omega, decide_eq_true (by show k < i.val - 1; omega)⟩
    have flip : OneMove (calm x (i.val - 1)) u := by
      refine ⟨.ring i.succ, ?_, fun q hq => ?_⟩
      · show y i.succ ≠ x i.succ
        rw [hx, hy]
        simp
      · cases q with
        | ring j => exact rest j fun e => hq (congrArg Plate.ring e)
        | _ => rfl
    have differ : shown u ≠ shown (calm x (i.val - 1)) := by
      intro e
      have : y i.succ = x i.succ := congrFun e i.succ
      rw [hx, hy] at this
      exact absurd this (by simp)
    obtain ⟨m', down⟩ := legal_settle legal
    exact ⟨_, turns_trans (.turn up flip legal differ) down⟩
  obtain rfl | ⟨i, rfl⟩ := ring_cases i
  · refine ⟨0 + 1, .turn (.stay (quiet x)) ⟨.ring 0, change, fun q hq => ?_⟩ (quiet y)
      fun e => ne e.symm⟩
    cases q with
    | ring j => exact rest j fun e => hq (congrArg Plate.ring e)
    | twin j => exact rest j.succ (Fin.succ_ne_zero j)
    | rest j => rfl
  · cases a : x i.succ with
    | false =>
      have b : y i.succ = true := by
        cases b : y i.succ with
        | true => rfl
        | false => exact absurd (b.trans a.symm) change
      exact turnOn x y i a b rest guard
    | true =>
      have b : y i.succ = false := by
        cases b : y i.succ with
        | false => rfl
        | true => exact absurd (b.trans a.symm) change
      obtain ⟨_, p⟩ := turnOn y x i b a (fun j hj => (rest j hj).symm) fun j hj => by
        rw [rest j fun e => by
          have : j.val = i.val + 1 := congrArg (fun k : Fin (n + 3) => k.val) e
          omega]
        exact guard j hj
      exact turns_symm p

/-- **The rules on at most three plates are the Chinese rings.** -/
theorem rules_rings (n : Nat) : Machine (Meets (ringRules n)) shown (rings (n + 3)) := by
  have e : Meets (ringRules n) = Legal := funext fun s => propext ringRules_iff
  rw [e]
  exact machine_of (fun x => calm x 0)
    (fun x => ⟨calm_legal fun _ _ h => absurd h (Nat.lt_irrefl _), rfl⟩)
    (fun _ h => legal_settle h) (fun _ _ h => legal_cross h) fun _ _ => legal_sound

/-! ### The longest shortest solution of a box -/

/-- The fewest changes of the reading that lead from the arrangement `a` to the arrangement `b` are
exactly `k`. -/
def Fewest (B : Box V) (read : (V → Bool) → P) (a : B.Part → Place) (k : Nat)
    (b : B.Part → Place) : Prop :=
  B.Turns read a k b ∧ ∀ m, B.Turns read a m b → k ≤ m

/-- **The hardest task has exactly `k` moves.** Some full arrangement needs `k` changes of the
reading to reach some other one, and nothing that can be reached at all needs more. -/
structure Hardest (B : Box V) (read : (V → Bool) → P) (k : Nat) : Prop where
  needed : ∃ a b, Fewest B read a k b
  enough : ∀ a b m, B.Turns read a m b → ∃ l, l ≤ k ∧ B.Turns read a l b

theorem Hardest.unique {B : Box V} {read : (V → Bool) → P} {k l : Nat} (h : Hardest B read k)
    (g : Hardest B read l) : k = l := by
  have one : ∀ {k l}, Hardest B read k → Hardest B read l → k ≤ l := by
    intro k l h g
    obtain ⟨a, b, p, least⟩ := h.needed
    obtain ⟨m, hm, q⟩ := g.enough a b k p
    exact Nat.le_trans (least m q) hm
  exact Nat.le_antisymm (one h g) (one g h)

theorem turns_start {B : Box V} {read : (V → Bool) → P} {a b : B.Part → Place} {k : Nat}
    (p : B.Turns read a k b) : B.Fits a := by
  induction p with
  | stay h => exact h
  | still _ _ _ _ ih => exact ih
  | turn _ _ _ _ ih => exact ih

/-- A box that plays the Chinese rings with `n + 1` rings has a task with `2 ^ (n + 1) - 1` moves and
none that needs more. -/
theorem rings_hardest {B : Box V} {read : (V → Bool) → Fin (n + 1) → Bool}
    (plays : B.Plays read (rings (n + 1))) :
    Hardest B read (2 ^ (n + 1) - 1) ∧
      ∀ a b, B.Fits a → B.Fits b → read (B.look a) = allOff (n + 1) →
        read (B.look b) = lastOn (n + 1) → Fewest B read a (2 ^ (n + 1) - 1) b := by
  have zero : rank (n + 1) (allOff (n + 1)) = 0 := (rank_zero _ _).mpr fun _ => rfl
  have last : rank (n + 1) (lastOn (n + 1)) + 1 = 2 ^ (n + 1) := (rank_last _ _).mpr fun _ => rfl
  have far : ∀ a b, B.Fits a → B.Fits b → read (B.look a) = allOff (n + 1) →
      read (B.look b) = lastOn (n + 1) → Fewest B read a (2 ^ (n + 1) - 1) b := by
    intro a b fa fb ha hb
    have len := fun k => (plays.same k a b fa fb).trans (rings_lengths n _ _ k)
    have d : apart (read (B.look a)) (read (B.look b)) = 2 ^ (n + 1) - 1 := by
      rw [ha, hb]
      unfold apart
      omega
    rw [d] at len
    refine ⟨(len _).mpr ⟨0, rfl⟩, fun m p => ?_⟩
    obtain ⟨j, e⟩ := (len m).mp p
    omega
  refine ⟨⟨?_, fun a b m p => ?_⟩, far⟩
  · obtain ⟨a, fa, ha⟩ := plays.shows (allOff (n + 1))
    obtain ⟨b, fb, hb⟩ := plays.shows (lastOn (n + 1))
    exact ⟨a, b, far a b fa fb ha hb⟩
  · have fa := turns_start p
    have fb := p.finish
    refine ⟨apart (read (B.look a)) (read (B.look b)), ?_, (plays.same _ a b fa fb).mpr
      ((rings_lengths n _ _ _).mpr ⟨0, rfl⟩)⟩
    have := rank_lt _ (read (B.look a))
    have := rank_lt _ (read (B.look b))
    unfold apart
    omega

/-! ### No box needs more

`settings`, `settings_length` and `mem_settings` are copied from `SwitchCount.lean`. -/

open Classical in
/-- All settings of the plates in a list. Every other plate is off. -/
noncomputable def settings : List S → List (S → Bool)
  | [] => [fun _ => false]
  | a :: l => (settings l).map (fun f s => if s = a then false else f s) ++
      (settings l).map (fun f s => if s = a then true else f s)

theorem settings_length : ∀ l : List S, (settings l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    simp only [settings, List.length_append, List.length_map, List.length_cons, settings_length l,
      Nat.pow_succ]
    omega

open Classical in
/-- A setting is in the list when it only turns on plates of the list. -/
theorem mem_settings : ∀ (l : List S) (f : S → Bool), (∀ s, f s = true → s ∈ l) → f ∈ settings l
  | [], f, h => by
    have e : f = fun _ => false := by
      funext s
      cases hs : f s with
      | false => rfl
      | true => exact absurd (h s hs) (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | a :: l, f, h => by
    have ih := mem_settings l (fun s => if s = a then false else f s) (by
      intro s hs
      have hs' : (if s = a then false else f s) = true := hs
      by_cases e : s = a
      · rw [if_pos e] at hs'
        exact Bool.noConfusion hs'
      · rw [if_neg e] at hs'
        exact (List.mem_cons.1 (h s hs')).resolve_left e)
    refine List.mem_append.2 ?_
    cases ha : f a with
    | false =>
      refine Or.inl (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]
    | true =>
      refine Or.inr (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]

noncomputable instance pictures [Listed V] : Listed (V → Bool) :=
  ⟨settings Listed.all, fun f => mem_settings _ f fun s _ => Listed.complete s⟩

theorem size_pictures [Listed V] : size (V → Bool) = 2 ^ size V := settings_length _

/-- **No puzzle on `N` plates needs more than `2 ^ N - 1` moves.** The box may have any further
hidden parts of any shape. It only has to be a puzzle on the pictures that its `N` plates show. -/
theorem plates_bound [Listed V] {B : Box V} {Z : Puzzle (V → Bool)} (plays : B.Plays id Z)
    {a b : B.Part → Place} {k : Nat} (p : B.Turns id a k b) :
    ∃ m, m ≤ 2 ^ size V - 1 ∧ B.Turns id a m b := by
  obtain ⟨m, hm, r⟩ := route_bound Z ((plays.same k a b (turns_start p) p.finish).mp p)
  rw [size_pictures] at hm
  exact ⟨m, by omega, (plays.same m a b (turns_start p) p.finish).mpr r⟩

/-- **No list of rules needs more either.** The box of a list of short rules on `N` plates, visible
or hidden, never needs more than `2 ^ N - 1` moves, whatever its reading is and however many rods
it has. -/
theorem rules_bound [Listed I] (F : List (Rule I)) (small : ∀ c, c ∈ F → c.length ≤ 3)
    (read : (I → Bool) → P) {a b : (box (F.map lift)).Part → Place} {k : Nat}
    (p : (box (F.map lift)).Turns read a k b) :
    ∃ m, m ≤ 2 ^ size I - 1 ∧ (box (F.map lift)).Turns read a m b := by
  have short : ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact small d hd
  have same := (rules_box (F.map lift) short (lift_same F)).1
  obtain ⟨m, t⟩ := (turns_iff same read (turns_start p) p.finish).mp p
  have walk : ∀ {k m s t}, Turns (Meets F) read s k m t → Meets F s ∧
      Walk (fun s t => (OneMove s t ∧ Meets F t) ∧ t ∈ (Listed.all : List (I → Bool))) s m t := by
    intro k m s t q
    induction q with
    | stay h => exact ⟨h, .stay⟩
    | still _ move ok _ ih => exact ⟨ih.1, .go ih.2 ⟨⟨move, ok⟩, Listed.complete _⟩⟩
    | turn _ move ok _ ih => exact ⟨ih.1, .go ih.2 ⟨⟨move, ok⟩, Listed.complete _⟩⟩
  obtain ⟨start, w⟩ := walk t
  obtain ⟨m, hm, w⟩ := shortcut _ _ _ rfl (Listed.complete _) w
  have count : ∀ {s m t}, Meets F s → Walk (fun s t => OneMove s t ∧ Meets F t) s m t →
      ∃ k, k ≤ m ∧ Turns (Meets F) read s k m t := by
    intro s m t hs w
    induction w with
    | stay => exact ⟨0, Nat.le_refl _, .stay hs⟩
    | @go m t u _ h ih =>
      obtain ⟨k, hk, q⟩ := ih
      by_cases e : read u = read t
      · exact ⟨k, by omega, .still q h.1 h.2 e⟩
      · exact ⟨k + 1, by omega, .turn q h.1 h.2 e⟩
  obtain ⟨k, hk, q⟩ := count start w
  have hm : m < size (I → Bool) := hm
  rw [size_pictures] at hm
  exact ⟨k, by omega, (turns_iff same read (turns_start p) p.finish).mpr ⟨m, q⟩⟩

/-! ### The box with rods for three plates -/

/-- The box of the rules for `n + 3` rings. Every rod joins at most three plates. -/
noncomputable abbrev ruleBox (n : Nat) : Box (Plate n) := box ((ringRules n).map lift)

/-- **A box with `8 N - 14` parts for `N = n + 3` rings whose rods join at most three plates.** It has
`3 N - 4` plates and `5 N - 10` rods. It can be made and opened, it is the puzzle of the Chinese rings,
and its hardest task has exactly `2 ^ N - 1` moves. -/
theorem rule_box (n : Nat) :
    size (ruleBox n).Part = 8 * n + 10 ∧
    (∃ lo hi : Place, (ruleBox n).Made lo hi) ∧
    (∀ a, (ruleBox n).Fits a → (∀ p, Whole (piece ((ringRules n).map lift) a p)) ∧
      Lifts (piece ((ringRules n).map lift) a) Piece.turn) ∧
    (ruleBox n).Plays shown (rings (n + 3)) ∧
    Hardest (ruleBox n) shown (2 ^ (n + 3) - 1) := by
  obtain ⟨plays, made, parts⟩ := machine_box (ringRules n) ringRules_small (rules_rings n)
  refine ⟨?_, ⟨_, _, made⟩, fun _ fits => box_opens ?_ fits, plays, (rings_hardest plays).1⟩
  · rw [parts, size_plate, ringRules_length]
    omega
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact ringRules_small d hd

end LongSolutions

#print axioms LongSolutions.rings_row
#print axioms LongSolutions.rings_lengths
#print axioms LongSolutions.rule_box
#print axioms LongSolutions.plates_bound
#print axioms LongSolutions.rules_bound
#print axioms LongSolutions.box_bound
#print axioms LongSolutions.route_bound
