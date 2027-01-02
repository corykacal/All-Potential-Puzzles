-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
set_option autoImplicit false

namespace SlackLine

open PairGates

/-! ## Plates with two directions -/

section

variable {I V : Type}

/-- Where every plate stands: pushed in (`false`) or pulled out (`true`), and how far aside. -/
abbrev Pose (I : Type) := I → Bool × Nat

/-- A kit of plates. `own` is the hole in which a plate moves. `ok` is the contact between two
different plates. There are no other rules. -/
structure Kit (I : Type) where
  own : I → Bool → Nat → Prop
  ok : I → I → Bool → Nat → Bool → Nat → Prop

structure Kit.Legal (K : Kit I) (p : Pose I) : Prop where
  own : ∀ i, K.own i (p i).1 (p i).2
  fit : ∀ i j, i ≠ j → K.ok i j (p i).1 (p i).2 (p j).1 (p j).2

/-- Plate `i` moves and all others rest. It shifts aside by one place, or it is pulled or pushed
without shifting. -/
structure Step (i : I) (p q : Pose I) : Prop where
  rest : ∀ j, j ≠ i → q j = p j
  one : ((q i).1 = (p i).1 ∧ ((q i).2 = (p i).2 + 1 ∨ (p i).2 = (q i).2 + 1)) ∨
    ((q i).1 ≠ (p i).1 ∧ (q i).2 = (p i).2)

theorem Step.back {i : I} {p q : Pose I} (h : Step i p q) : Step i q p :=
  ⟨fun j ne => (h.rest j ne).symm, h.one.elim (fun a => .inl ⟨a.1.symm, a.2.symm⟩)
    fun a => .inr ⟨Ne.symm a.1, a.2.symm⟩⟩

def read (bar : V → I) (p : Pose I) : V → Bool := fun v => (p (bar v)).1

/-- The moves of a kit. `bar` names the plates that the player watches. A pull or a push of such a
plate is an event. Everything else is silent. -/
def Kit.play (K : Kit I) (bar : V → I) : System (Pose I) V where
  legal := K.Legal
  quiet p q := K.Legal p ∧ K.Legal q ∧ (∃ i, Step i p q) ∧ read bar p = read bar q
  event p v q := K.Legal p ∧ K.Legal q ∧ Step (bar v) p q ∧ read bar q v ≠ read bar p v

/-- The kit is exactly the rule `A` on its visible plates: every legal pose shows an allowed
setting, the poses of an allowed setting are joined by silent moves, and every single change
between allowed settings can be made. -/
def Plays (K : Kit I) (bar : V → I) (A : (V → Bool) → Prop) : Prop :=
  Exact (K.play bar) (bits A) (read bar)

theorem plays {K : Kit I} {bar : V → I} {A : (V → Bool) → Prop}
    (apart : ∀ v w, bar v = bar w → v = w)
    (sound : ∀ p, K.Legal p → A (read bar p))
    (full : ∀ s, A s → ∃ p, K.Legal p ∧ read bar p = s)
    (joined : ∀ p q, K.Legal p → K.Legal q → read bar p = read bar q → Drift (K.play bar) p q)
    (exits : ∀ s t v, A s → A t → Flip v s t → s v = false → ∃ p q, K.Legal p ∧ K.Legal q ∧
      read bar p = s ∧ read bar q = t ∧ Step (bar v) p q) : Plays K bar A where
  sound := sound _
  still h := h.2.2.2
  seen {p v q} h := by
    refine ⟨sound _ h.1, sound _ h.2.1, h.2.2.2, ?_⟩
    intro w ne
    show (q (bar w)).1 = (p (bar w)).1
    rw [h.2.2.1.rest _ fun e => ne (apart w v e)]
  full := full _
  joined lp lq e := joined _ _ lp lq e
  exits := by
    intro s v t h
    have key : ∃ p q, K.Legal p ∧ K.Legal q ∧ read bar p = s ∧ read bar q = t ∧
        Step (bar v) p q := by
      by_cases low : s v = false
      · exact exits s t v h.1 h.2.1 h.2.2 low
      · have low' : t v = false := by
          have := h.2.2.1
          cases ht : t v <;> cases hs : s v <;> simp_all
        obtain ⟨p, q, lp, lq, hp, hq, m⟩ := exits t s v h.2.1 h.1 h.2.2.back low'
        exact ⟨q, p, lq, lp, hq, hp, m.back⟩
    obtain ⟨p, q, lp, lq, hp, hq, m⟩ := key
    refine ⟨p, q, lp, lq, hp, hq, lp, lq, m, ?_⟩
    rw [hp, hq]
    exact h.2.2.1

theorem drift_back {K : Kit I} {bar : V → I} {p q : Pose I} (h : Drift (K.play bar) p q) :
    Drift (K.play bar) q p :=
  h.back fun k => ⟨k.2.1, k.1, k.2.2.1.elim fun i m => ⟨i, m.back⟩, k.2.2.2.symm⟩

/-- A play of exactly `m` moves, silent ones included. -/
inductive Moves (K : Kit I) : Pose I → Nat → Pose I → Prop where
  | stop (p) : Moves K p 0 p
  | move {p q r i m} : K.Legal p → K.Legal q → Step i p q → Moves K q m r → Moves K p (m+1) r

theorem Moves.join {K : Kit I} {p q r : Pose I} {m k : Nat} (a : Moves K p m q)
    (b : Moves K q k r) : Moves K p (m+k) r := by
  induction a with
  | stop => simpa using b
  | move lp lq s _ ih =>
    have := Moves.move lp lq s (ih b)
    rwa [Nat.add_right_comm] at this

theorem Moves.back {K : Kit I} {p q : Pose I} {m : Nat} (a : Moves K p m q) : Moves K q m p := by
  induction a with
  | stop => exact .stop _
  | move lp lq s _ ih => exact ih.join (.move lq lp s.back (.stop _))

/-- Moves that never pull or push a plate. -/
inductive Glide (K : Kit I) : Pose I → Nat → Pose I → Prop where
  | stop (p) : Glide K p 0 p
  | move {p q r i m} : K.Legal p → K.Legal q → Step i p q → (∀ j, (q j).1 = (p j).1) →
      Glide K q m r → Glide K p (m+1) r

theorem Glide.moves {K : Kit I} {p q : Pose I} {m : Nat} (a : Glide K p m q) : Moves K p m q := by
  induction a with
  | stop => exact .stop _
  | move lp lq s _ _ ih => exact .move lp lq s ih

theorem Glide.drift {K : Kit I} {p q : Pose I} {m : Nat} (bar : V → I) (a : Glide K p m q) :
    Drift (K.play bar) p q := by
  induction a with
  | stop => exact .stop _
  | move lp lq s e _ ih =>
    exact .step ⟨lp, lq, ⟨_, s⟩, funext fun v => (e (bar v)).symm⟩ ih

end

/-! ## The slack line -/

section

variable {n : Nat}

/-- The switches as a list that goes on with `false`. -/
def get (s : Fin n → Bool) (j : Nat) : Bool := if h : j < n then s ⟨j, h⟩ else false

theorem get_lt (s : Fin n → Bool) {j : Nat} (h : j < n) : get s j = s ⟨j, h⟩ := dif_pos h

theorem get_fin (s : Fin n → Bool) (i : Fin n) : get s i.val = s i := dif_pos i.isLt

def part (w : Nat → Nat) (b : Bool) (j : Nat) : Nat := if b then w j else 0

/-- The joint thickness of the plates among the first `j` that are out. -/
def load (w : Nat → Nat) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => load w f j + part w (f j) j

/-- The load of all plates. -/
def weight (w : Nat → Nat) (s : Fin n → Bool) : Nat := load w (get s) n

/-- The slack line. Every plate can shift aside by 0 to `W` places. Plate `j` is `w j` places thick
where it sticks out. So a plate that is out has to stand at least that far aside, and at least that
much farther than the plate before it. Plates that are not neighbours never touch. -/
def line (n : Nat) (w : Nat → Nat) (W : Nat) : Kit (Fin n) where
  own i b y := part w b i.val ≤ y ∧ y ≤ W
  ok i j _ y c z := j.val = i.val + 1 → y + part w c j.val ≤ z

def side (p : Pose (Fin n)) (j : Nat) : Nat := if h : j < n then (p ⟨j, h⟩).2 else 0

theorem side_fin (p : Pose (Fin n)) (i : Fin n) : side p i.val = (p i).2 := dif_pos i.isLt

theorem side_lt (p : Pose (Fin n)) {j : Nat} (h : j < n) : side p j = (p ⟨j, h⟩).2 := dif_pos h

variable {w : Nat → Nat} {W : Nat} {p q r : Pose (Fin n)} {s t : Fin n → Bool}

theorem part_le {b c : Bool} {j : Nat} (h : b = true → c = true) : part w b j ≤ part w c j := by
  cases b with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl _

theorem load_le {f g : Nat → Bool} : ∀ m, (∀ j, j < m → f j = true → g j = true) →
    load w f m ≤ load w g m
  | 0, _ => Nat.le_refl 0
  | m+1, h => Nat.add_le_add (load_le m fun j hj => h j (by omega)) (part_le (h m (by omega)))

theorem load_same {f g : Nat → Bool} : ∀ m, (∀ j, j < m → f j = g j) → load w f m = load w g m
  | 0, _ => rfl
  | m+1, h => by
    unfold load
    rw [load_same m fun j hj => h j (by omega), h m (by omega)]

/-- **Below.** Every plate stands at least as far aside as the load up to it. -/
theorem below (l : (line n w W).Legal p) : ∀ j, j < n → load w (get (read id p)) (j+1) ≤ side p j
  | 0, h => by
    have := (l.own ⟨0, h⟩).1
    show 0 + part w (get (read id p) 0) 0 ≤ _
    rw [get_lt _ h, side_lt _ h, Nat.zero_add]
    exact this
  | j+1, h => by
    have ih := below l j (by omega)
    have := l.fit ⟨j, by omega⟩ ⟨j+1, h⟩ (by simp) rfl
    show load w (get (read id p)) (j+1) + part w (get (read id p) (j+1)) (j+1) ≤ _
    rw [get_lt _ h, side_lt _ h]
    rw [side_lt _ (by omega : j < n)] at ih
    exact Nat.le_trans (Nat.add_le_add_right ih _) this

/-- **Above.** It leaves room for the load behind it. -/
theorem above (l : (line n w W).Legal p) : ∀ d j, j < n → j + 1 + d = n →
    side p j + load w (get (read id p)) n ≤ W + load w (get (read id p)) (j+1)
  | 0, j, h, e => by
    have a := (l.own ⟨j, h⟩).2
    have : n = j + 1 := by omega
    rw [side_lt _ h]
    rw [show load w (get (read id p)) n = load w (get (read id p)) (j+1) by rw [← this]]
    exact Nat.add_le_add_right a _
  | d+1, j, h, e => by
    have hj : j + 1 < n := by omega
    have ih := above l d (j+1) hj (by omega)
    have := l.fit ⟨j, h⟩ ⟨j+1, hj⟩ (by simp) rfl
    have e : load w (get (read id p)) (j+1+1) =
      load w (get (read id p)) (j+1) + part w (get (read id p) (j+1)) (j+1) := rfl
    rw [e, get_lt _ hj] at ih
    rw [side_lt _ hj] at ih
    rw [side_lt _ h]
    have k : (p ⟨j, h⟩).2 + part w (read id p ⟨j+1, hj⟩) (j+1) ≤ (p ⟨j+1, hj⟩).2 := this
    omega

theorem line_sound (l : (line n w W).Legal p) : weight w (read id p) ≤ W := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have a := below l n (by omega)
    have b := (l.own ⟨n, by omega⟩).2
    rw [side_lt _ (by omega : n < n+1)] at a
    exact Nat.le_trans a b

/-- All plates as close together as the plates of `t` allow, with the switches of `s`. -/
def packed (w : Nat → Nat) (s t : Fin n → Bool) : Pose (Fin n) :=
  fun i => (s i, load w (get t) (i.val + 1))

theorem load_mono {f : Nat → Bool} {a : Nat} : ∀ b, a ≤ b → load w f a ≤ load w f b
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | b+1, h => by
    by_cases e : a = b + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (load_mono b (by omega)) (Nat.le_add_right _ _)

theorem packed_legal (le : ∀ i, s i = true → t i = true) (h : weight w t ≤ W) :
    (line n w W).Legal (packed w s t) := by
  constructor
  · intro i
    constructor
    · show part w (s i) i.val ≤ load w (get t) i.val + part w (get t i.val) i.val
      rw [get_fin]
      exact Nat.le_trans (part_le (le i)) (Nat.le_add_left _ _)
    · exact Nat.le_trans (load_mono n i.isLt) h
  · intro i j _ e
    show load w (get t) (i.val+1) + part w (s j) j.val ≤
      load w (get t) j.val + part w (get t j.val) j.val
    rw [get_fin, e]
    have := part_le (w := w) (j := i.val + 1) (le j)
    exact Nat.add_le_add_left this _

/-! ### Counting moves -/

def away (a b : Nat) : Nat := (a - b) + (b - a)

def differ (a b : Bool) : Nat := if a = b then 0 else 1

/-- How far apart two poses are: the places by which the plates are shifted, and one for every
plate that is in on the one side and out on the other. The first `j` plates are counted. -/
def far (p q : Pose (Fin n)) : Nat → Nat
  | 0 => 0
  | j+1 => far p q j + away (side p j) (side q j) + differ (get (read id p) j) (get (read id q) j)

theorem side_rest {i : Fin n} (h : Step i p q) {j : Nat} (ne : j ≠ i.val) : side q j = side p j := by
  unfold side
  split
  · rw [h.rest _ fun e => ne (congrArg Fin.val e)]
  · rfl

theorem get_rest {i : Fin n} (h : Step i p q) {j : Nat} (ne : j ≠ i.val) :
    get (read id q) j = get (read id p) j := by
  unfold get
  split
  · show (q _).1 = (p _).1
    rw [h.rest _ fun e => ne (congrArg Fin.val e)]
  · rfl

theorem far_skip {i : Fin n} (h : Step i p q) : ∀ j, j ≤ i.val → far p r j = far q r j
  | 0, _ => rfl
  | j+1, le => by
    unfold far
    rw [far_skip h j (by omega), side_rest h (by omega : j ≠ i.val),
      get_rest h (by omega : j ≠ i.val)]

theorem far_step {i : Fin n} (h : Step i p q) : ∀ j, far p r j ≤ far q r j + 1
  | 0 => Nat.zero_le _
  | j+1 => by
    by_cases e : j = i.val
    · have a := far_skip (r := r) h j (by omega)
      have sp : side p j = (p i).2 := by rw [e, side_fin]
      have sq : side q j = (q i).2 := by rw [e, side_fin]
      have gp : get (read id p) j = (p i).1 := by rw [e, get_fin]; rfl
      have gq : get (read id q) j = (q i).1 := by rw [e, get_fin]; rfl
      unfold far
      rw [a, sp, sq, gp, gq]
      unfold away
      rcases h.one with ⟨x, y⟩ | ⟨_, y⟩
      · rw [x]; omega
      · rw [y]
        have : differ (p i).1 (get (read id r) j) ≤ 1 := by unfold differ; split <;> omega
        omega
    · have := far_step h j
      unfold far
      rw [side_rest h e, get_rest h e]
      omega

theorem far_self : ∀ j, far p p j = 0
  | 0 => rfl
  | j+1 => by unfold far; rw [far_self j]; simp [away, differ]

/-- No play is shorter than the distance. -/
theorem moves_far {K : Kit (Fin n)} {m : Nat} (a : Moves K p m q) : far p q n ≤ m := by
  induction a with
  | stop => rw [far_self]; exact Nat.le_refl 0
  | move _ _ s _ ih => exact Nat.le_trans (far_step s n) (by omega)

/-- The places by which `p` stands farther aside than `q`. -/
def over (p q : Pose (Fin n)) : Nat → Nat
  | 0 => 0
  | j+1 => over p q j + (side p j - side q j)

theorem over_zero : ∀ m, over p q m = 0 → ∀ j, j < m → side p j ≤ side q j
  | 0, _, j, h => absurd h (by omega)
  | m+1, e, j, h => by
    unfold over at e
    by_cases k : j = m
    · rw [k]; omega
    · exact over_zero m (by omega) j (by omega)

theorem over_first : ∀ m, over p q m ≠ 0 → ∃ j, j < m ∧ side q j < side p j ∧ over p q j = 0
  | 0, e => absurd rfl e
  | m+1, e => by
    by_cases k : over p q m = 0
    · refine ⟨m, by omega, ?_, k⟩
      unfold over at e; omega
    · obtain ⟨j, a, b, c⟩ := over_first m k
      exact ⟨j, by omega, b, c⟩

/-- Plate `i` one place nearer. -/
def near (p : Pose (Fin n)) (i : Fin n) : Pose (Fin n) :=
  fun j => if j = i then ((p i).1, (p i).2 - 1) else p j

theorem near_self {i : Fin n} : near p i i = ((p i).1, (p i).2 - 1) := if_pos rfl

theorem near_rest {i j : Fin n} (h : j ≠ i) : near p i j = p j := if_neg h

theorem near_step {i : Fin n} (h : 0 < (p i).2) : Step i p (near p i) :=
  ⟨fun _ ne => near_rest ne, .inl ⟨by rw [near_self], .inr (by rw [near_self]; simp; omega)⟩⟩

theorem near_switch {i : Fin n} (j : Fin n) : (near p i j).1 = (p j).1 := by
  by_cases e : j = i
  · rw [e, near_self]
  · rw [near_rest e]

theorem near_over {i : Fin n} (h : (q i).2 < (p i).2) : ∀ m, over (near p i) q m +
    (if i.val < m then 1 else 0) = over p q m
  | 0 => rfl
  | m+1 => by
    have ih := near_over h m
    unfold over
    by_cases e : m = i.val
    · have a : side (near p i) m = (p i).2 - 1 := by rw [e, side_fin, near_self]
      have b : side p m = (p i).2 := by rw [e, side_fin]
      have c : side q m = (q i).2 := by rw [e, side_fin]
      rw [if_neg (by omega)] at ih
      rw [if_pos (by omega), a, b, c]; omega
    · have a : side (near p i) m = side p m := side_rest (near_step (by omega)) e
      rw [a]
      split at ih <;> split <;> omega

/-- Plates can be moved together one after the other, in as many moves as there are places. -/
theorem squeeze (lq : (line n w W).Legal q) : ∀ d p, (line n w W).Legal p →
    (∀ i, (q i).1 = (p i).1) → (∀ i, (q i).2 ≤ (p i).2) → over p q n = d →
    Glide (line n w W) p d q
  | 0, p, _, one, two, e => by
    have : p = q := by
      funext i
      have := over_zero n e i.val i.isLt
      rw [side_fin, side_fin] at this
      have t := two i
      exact Prod.ext (one i).symm (by omega)
    rw [this]; exact .stop q
  | d+1, p, lp, one, two, e => by
    obtain ⟨j, hj, lt, rest⟩ := over_first (p := p) (q := q) n (by omega)
    let i : Fin n := ⟨j, hj⟩
    have lt' : (q i).2 < (p i).2 := by rwa [side_lt _ hj, side_lt _ hj] at lt
    have legal : (line n w W).Legal (near p i) := by
      constructor
      · intro k
        by_cases h : k = i
        · rw [h, near_self]
          have a := (lq.own i).1
          have b := (lp.own i).2
          rw [one i] at a
          exact ⟨by show part w (p i).1 i.val ≤ (p i).2 - 1; omega, by show (p i).2 - 1 ≤ W; omega⟩
        · rw [near_rest h]; exact lp.own k
      · intro a b ne e
        have f := lp.fit a b ne e
        by_cases h : a = i
        · rw [h, near_rest (fun x => ne (h.trans x.symm)), near_self]
          rw [h] at f
          show (p i).2 - 1 + part w (p b).1 b.val ≤ (p b).2
          omega
        · by_cases k : b = i
          · rw [k, near_rest h, near_self]
            have g := lq.fit a b ne e
            rw [k] at g
            have g : (q a).2 + part w (q i).1 i.val ≤ (q i).2 := g
            have same : (p a).2 ≤ (q a).2 := by
              have ha : a.val < j := by
                have : b.val = j := congrArg Fin.val k
                omega
              have := over_zero j rest a.val ha
              rwa [side_fin, side_fin] at this
            rw [one i] at g
            show (p a).2 + part w (p i).1 i.val ≤ (p i).2 - 1
            omega
          · rw [near_rest h, near_rest k]; exact f
    refine .move lp legal (near_step (by omega)) near_switch ?_
    refine squeeze lq d (near p i) legal (fun k => by rw [near_switch, one]) ?_ ?_
    · intro k
      by_cases h : k = i
      · rw [h, near_self]; show (q i).2 ≤ (p i).2 - 1; omega
      · rw [near_rest h]; exact two k
    · have := near_over (p := p) (q := q) lt' n
      rw [if_pos hj] at this
      omega

theorem packed_self_low (lp : (line n w W).Legal p) (i : Fin n) :
    (packed w (read id p) (read id p) i).2 ≤ (p i).2 := by
  have := below lp i.val i.isLt
  rwa [side_fin] at this

theorem line_joined (lp : (line n w W).Legal p) (lq : (line n w W).Legal q)
    (e : read id p = read id q) : Drift ((line n w W).play id) p q := by
  have a := squeeze (packed_legal (fun _ h => h) (line_sound lp)) _ p lp (fun _ => rfl)
    (packed_self_low lp) rfl
  have b := squeeze (packed_legal (fun _ h => h) (line_sound lq)) _ q lq (fun _ => rfl)
    (packed_self_low lq) rfl
  rw [e] at a
  exact (a.drift id).join (drift_back (b.drift id))

/-- **The slack line.** With `n` plates of which only neighbours touch, and no other part, the
plates that are out can be exactly those whose thicknesses add up to at most `W`. -/
theorem slack_line (n : Nat) (w : Nat → Nat) (W : Nat) :
    Plays (line n w W) id fun s => weight w s ≤ W := by
  refine plays (fun _ _ e => e) (fun p l => line_sound l) ?_ (fun p q => line_joined) ?_
  · intro s h
    exact ⟨packed w s s, packed_legal (fun _ h => h) h, rfl⟩
  · intro s t v _ ht f low
    have le : ∀ i, s i = true → t i = true := by
      intro i h
      by_cases e : i = v
      · rw [e, low] at h; cases h
      · rw [f.2 i e]; exact h
    refine ⟨packed w s t, packed w t t, packed_legal le ht, packed_legal (fun _ h => h) ht, rfl,
      rfl, ?_, .inr ⟨f.1, rfl⟩⟩
    intro j ne
    show (t j, _) = (s j, _)
    rw [f.2 j ne]

/-! ### The exact number of moves -/

/-- The plates in `a` only, with the switches chosen by `f`. -/
def tuck (p : Pose (Fin n)) (f : Fin n → Bool) (m : Nat) : Pose (Fin n) :=
  fun i => ((p i).1 && (f i || decide (m ≤ i.val)), (p i).2)

theorem tuck_legal (lp : (line n w W).Legal p) (f : Fin n → Bool) (m : Nat) :
    (line n w W).Legal (tuck p f m) := by
  have low : ∀ i, (tuck p f m i).1 = true → (p i).1 = true := by
    intro i h
    exact ((Bool.and_eq_true_iff _ _).1 h).1
  constructor
  · intro i
    exact ⟨Nat.le_trans (part_le (low i)) (lp.own i).1, (lp.own i).2⟩
  · intro i j ne e
    exact Nat.le_trans (Nat.add_le_add_left (part_le (low j)) _) (lp.fit i j ne e)

/-- The number of plates among the first `m` that are out and not chosen. -/
def extra (p : Pose (Fin n)) (f : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => extra p f m + if get (read id p) m && !get f m then 1 else 0

/-- Plates can be pushed in one after the other. -/
theorem push_in (lp : (line n w W).Legal p) (f : Fin n → Bool) : ∀ m, m ≤ n →
    Moves (line n w W) p (extra p f m) (tuck p f m)
  | 0, _ => by
    have : tuck p f 0 = p := by
      funext i
      refine Prod.ext ?_ rfl
      show ((p i).1 && (f i || decide (0 ≤ i.val))) = (p i).1
      simp
    rw [this]; exact .stop p
  | m+1, h => by
    have ih := push_in lp f m (by omega)
    have hm : m < n := by omega
    have out : ∀ i : Fin n, i.val ≠ m → tuck p f (m+1) i = tuck p f m i := by
      intro i ne
      refine Prod.ext ?_ rfl
      show ((p i).1 && (f i || decide (m + 1 ≤ i.val))) = ((p i).1 && (f i || decide (m ≤ i.val)))
      have : decide (m + 1 ≤ i.val) = decide (m ≤ i.val) := by
        rw [decide_eq_decide]; omega
      rw [this]
    have at_ : tuck p f (m+1) ⟨m, hm⟩ = ((p ⟨m, hm⟩).1 && f ⟨m, hm⟩, (p ⟨m, hm⟩).2) := by
      refine Prod.ext ?_ rfl
      show ((p ⟨m, hm⟩).1 && (f ⟨m, hm⟩ || decide (m + 1 ≤ m))) = _
      rw [decide_eq_false (by omega), Bool.or_false]
    have at' : tuck p f m ⟨m, hm⟩ = p ⟨m, hm⟩ := by
      refine Prod.ext ?_ rfl
      show ((p _).1 && (f _ || decide (m ≤ m))) = _
      simp
    unfold extra
    rw [get_lt _ hm, get_lt _ hm]
    show Moves _ p (extra p f m + if (p ⟨m, hm⟩).1 && !f ⟨m, hm⟩ then 1 else 0) _
    by_cases c : ((p ⟨m, hm⟩).1 && !f ⟨m, hm⟩) = true
    · rw [if_pos c]
      refine ih.join (.move (tuck_legal lp f m) (tuck_legal lp f (m+1)) (i := ⟨m, hm⟩) ?_ (.stop _))
      refine ⟨fun j ne => out j fun e => ne (Fin.ext e), .inr ?_⟩
      rw [at_, at']
      have c := (Bool.and_eq_true_iff _ _).1 c
      have c2 : f ⟨m, hm⟩ = false := by
        have := c.2
        cases h : f ⟨m, hm⟩ <;> simp_all
      rw [c.1, c2]
      exact ⟨by simp, rfl⟩
    · rw [if_neg c]
      have : tuck p f (m+1) = tuck p f m := by
        funext i
        by_cases e : i.val = m
        · have : i = ⟨m, hm⟩ := Fin.ext e
          rw [this, at_, at']
          refine Prod.ext ?_ rfl
          cases h : (p ⟨m, hm⟩).1 <;> cases k : f ⟨m, hm⟩ <;> simp_all
        · exact out i e
      rw [this]; exact ih

/-- The pose in between: only the plates that are out on both sides, as near as possible. -/
def both (p q : Pose (Fin n)) : Pose (Fin n) :=
  fun i => ((p i).1 && (q i).1, Nat.min (p i).2 (q i).2)

theorem both_legal (lp : (line n w W).Legal p) (lq : (line n w W).Legal q) :
    (line n w W).Legal (both p q) := by
  have a : ∀ i, (both p q i).1 = true → (p i).1 = true := fun i h => ((Bool.and_eq_true_iff _ _).1 h).1
  have b : ∀ i, (both p q i).1 = true → (q i).1 = true := fun i h => ((Bool.and_eq_true_iff _ _).1 h).2
  constructor
  · intro i
    exact ⟨Nat.le_min.2 ⟨Nat.le_trans (part_le (a i)) (lp.own i).1,
      Nat.le_trans (part_le (b i)) (lq.own i).1⟩, Nat.le_trans (Nat.min_le_left _ _) (lp.own i).2⟩
  · intro i j ne e
    have x : (p i).2 + part w (p j).1 j.val ≤ (p j).2 := lp.fit i j ne e
    have y : (q i).2 + part w (q j).1 j.val ≤ (q j).2 := lq.fit i j ne e
    have u := part_le (w := w) (j := j.val) (a j)
    have v := part_le (w := w) (j := j.val) (b j)
    exact Nat.le_min.2 ⟨Nat.le_trans (Nat.add_le_add (Nat.min_le_left _ _) u) x,
      Nat.le_trans (Nat.add_le_add (Nat.min_le_right _ _) v) y⟩

theorem far_split (p q : Pose (Fin n)) : ∀ m, far p q m =
    extra p (read id q) m + over p (both p q) m + (over q (both p q) m + extra q (read id p) m)
  | 0 => rfl
  | m+1 => by
    have ih := far_split p q m
    unfold far extra over
    rw [ih]
    have s : side (both p q) m = Nat.min (side p m) (side q m) := by
      unfold side
      split
      · rfl
      · rfl
    rw [s]
    have a : side p m - Nat.min (side p m) (side q m) = side p m - side q m := by
      show _ - min _ _ = _
      omega
    have b : side q m - Nat.min (side p m) (side q m) = side q m - side p m := by
      show _ - min _ _ = _
      omega
    rw [a, b]
    unfold away differ
    cases get (read id p) m <;> cases get (read id q) m <;> simp <;> omega

/-- **The exact number of moves.** Between any two legal poses the shortest play takes one move for
every place by which a plate is shifted and one for every plate that is pulled or pushed. -/
theorem slack_moves (lp : (line n w W).Legal p) (lq : (line n w W).Legal q) :
    Moves (line n w W) p (far p q n) q ∧ ∀ m, Moves (line n w W) p m q → far p q n ≤ m := by
  refine ⟨?_, fun _ => moves_far⟩
  rw [far_split]
  have half : ∀ {p q : Pose (Fin n)}, (line n w W).Legal p → (line n w W).Legal (both p q) →
      Moves (line n w W) p (extra p (read id q) n + over p (both p q) n) (both p q) := by
    intro p q lp lb
    have a := push_in lp (read id q) n (Nat.le_refl n)
    refine a.join (squeeze lb _ _ (tuck_legal lp _ _) ?_ (fun i => Nat.min_le_left _ _) ?_).moves
    · intro i
      show ((p i).1 && (q i).1) = ((p i).1 && ((q i).1 || decide (n ≤ i.val)))
      have : decide (n ≤ i.val) = false := by simp
      rw [this, Bool.or_false]
    · have : ∀ m, over (tuck p (read id q) n) (both p q) m = over p (both p q) m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          unfold over
          rw [ih]
          rfl
      exact this n
  have sym : both q p = both p q := by
    funext i
    exact Prod.ext (Bool.and_comm _ _) (Nat.min_comm _ _)
  have a := half lp (both_legal lp lq)
  have b := half lq (both_legal lq lp)
  rw [sym] at b
  have := a.join b.back
  rwa [Nat.add_comm (extra q _ _)] at this

/-! ### At most `k` of `n` -/

/-- The number of plates that are out. -/
def count (s : Fin n → Bool) : Nat := weight (fun _ => 1) s

/-- The line for at most `k`. Every plate is one place thick. -/
abbrev atMost (n k : Nat) : Kit (Fin n) := line n (fun _ => 1) k

theorem at_most (n k : Nat) : Plays (atMost n k) id fun s => count s ≤ k :=
  slack_line n (fun _ => 1) k

/-- Only the first `k` plates are out. -/
def first (n k : Nat) : Fin n → Bool := fun i => decide (i.val < k)

/-- Only the plates from number `r` on are out. -/
def last (n r : Nat) : Fin n → Bool := fun i => decide (r ≤ i.val)

theorem load_first (k : Nat) : ∀ m, m ≤ n →
    load (fun _ => 1) (get (first n k)) m = min m k
  | 0, _ => by simp [load]
  | m+1, h => by
    unfold load
    rw [load_first k m (by omega), get_lt _ (by omega : m < n)]
    unfold part first
    by_cases e : m < k
    · simp [e]; omega
    · simp [e]; omega

theorem load_last (r : Nat) : ∀ m, m ≤ n → load (fun _ => 1) (get (last n r)) m = m - r
  | 0, _ => by simp [load]
  | m+1, h => by
    unfold load
    rw [load_last r m (by omega), get_lt _ (by omega : m < n)]
    unfold part last
    by_cases e : r ≤ m
    · simp [e]; omega
    · simp [e]; omega

theorem side_first {k : Nat} (l : (atMost n k).Legal p) (h : read id p = first n k) {j : Nat}
    (hj : j < n) (le : k ≤ n) : side p j = min (j+1) k := by
  have a := below l j hj
  have b := above l (n - (j+1)) j hj (by omega)
  rw [h, load_first k (j+1) (by omega)] at a
  rw [h, load_first k (j+1) (by omega), load_first k n (Nat.le_refl n)] at b
  have c := (l.own ⟨j, hj⟩).2
  rw [← side_lt _ hj] at c
  omega

theorem side_last {k r : Nat} (l : (atMost n k).Legal p) (h : read id p = last n r) {j : Nat}
    (hj : j < n) (e : k + r = n) : side p j = j + 1 - r := by
  have a := below l j hj
  have b := above l (n - (j+1)) j hj (by omega)
  rw [h, load_last r (j+1) (by omega)] at a
  rw [h, load_last r (j+1) (by omega), load_last r n (Nat.le_refl n)] at b
  omega

def shift (k r : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => shift k r m + (min (m+1) k - (m + 1 - r))

def turn (k r : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => turn k r m + if decide (m < k) = decide (r ≤ m) then 0 else 1

theorem shift_grow (k r : Nat) : ∀ m, m ≤ k + r → shift (k+1) r m = shift k r m + (m - k)
  | 0, _ => by simp [shift]
  | m+1, h => by
    unfold shift
    rw [shift_grow k r m (by omega)]
    omega

theorem shift_all (r : Nat) : ∀ k, shift k r (k + r) = k * r
  | 0 => by
    have : ∀ m, shift 0 r m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => unfold shift; rw [ih]; omega
    rw [this, Nat.zero_mul]
  | k+1 => by
    have e : k + 1 + r = (k + r) + 1 := by omega
    rw [e]
    unfold shift
    rw [shift_grow k r (k+r) (Nat.le_refl _), shift_all r k, Nat.succ_mul]
    omega

theorem turn_all (k r : Nat) : turn k r (k + r) = 2 * min k r := by
  have low : ∀ m, k ≤ r → turn k r m = min m k + (m - r) := by
    intro m h
    induction m with
    | zero => simp [turn]
    | succ m ih =>
      unfold turn
      rw [ih]
      by_cases a : m < k <;> by_cases b : r ≤ m <;> simp [a, b] <;> omega
  have high : ∀ m, r ≤ k → turn k r m = min m r + (m - k) := by
    intro m h
    induction m with
    | zero => simp [turn]
    | succ m ih =>
      unfold turn
      rw [ih]
      by_cases a : m < k <;> by_cases b : r ≤ m <;> simp [a, b] <;> omega
  by_cases h : k ≤ r
  · rw [low _ h]; omega
  · rw [high _ (by omega)]; omega

/-- **From one end to the other.** At most `k` of `k + r` plates may be out. To go from the first
`k` to the last `k` takes exactly `k * r` shifts and two moves for every plate that changes. -/
theorem end_to_end (k r : Nat) {p q : Pose (Fin (k + r))} (lp : (atMost (k + r) k).Legal p)
    (lq : (atMost (k + r) k).Legal q) (hp : read id p = first (k + r) k)
    (hq : read id q = last (k + r) r) :
    Moves (atMost (k + r) k) p (k * r + 2 * min k r) q ∧
      ∀ m, Moves (atMost (k + r) k) p m q → k * r + 2 * min k r ≤ m := by
  have e : far p q (k + r) = k * r + 2 * min k r := by
    have : ∀ m, m ≤ k + r → far p q m = shift k r m + turn k r m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro h
        have hm : m < k + r := by omega
        unfold far shift turn
        rw [ih (by omega), side_first lp hp hm (by omega), side_last lq hq hm rfl, hp, hq,
          get_lt _ hm, get_lt _ hm]
        have : away (min (m+1) k) (m + 1 - r) = min (m+1) k - (m + 1 - r) := by
          unfold away; omega
        rw [this]
        have : differ (first (k+r) k ⟨m, hm⟩) (last (k+r) r ⟨m, hm⟩) =
            if decide (m < k) = decide (r ≤ m) then 0 else 1 := rfl
        rw [this]
        omega
    rw [this _ (Nat.le_refl _), shift_all, turn_all]
  rw [← e]
  exact slack_moves lp lq

/-! ### Counting and a lock that waits for `k` keys -/

/-- **The line counts.** Squeeze it. The last plate stops exactly at the number of plates that are
out, or at the sum of their thicknesses, from every pose. -/
theorem squeeze_counts {n : Nat} {p : Pose (Fin (n+1))} (lp : (line (n+1) w W).Legal p) :
    weight w (read id p) ≤ (p ⟨n, by omega⟩).2 ∧
    ∃ q d, (line (n+1) w W).Legal q ∧ Glide (line (n+1) w W) p d q ∧ read id q = read id p ∧
      (q ⟨n, by omega⟩).2 = weight w (read id p) := by
  refine ⟨?_, packed w (read id p) (read id p), _, packed_legal (fun _ h => h) (line_sound lp),
    squeeze (packed_legal (fun _ h => h) (line_sound lp)) _ p lp (fun _ => rfl)
      (packed_self_low lp) rfl, rfl, rfl⟩
  have := below lp n (by omega)
  rwa [side_lt _ (by omega : n < n+1)] at this

/-- The switches of `n` keys and one bolt. A key counts as out while it is missing. -/
def keys {n : Nat} (s : Fin (n+1) → Bool) : Nat := n - load (fun _ => 1) (get s) n

/-- **A lock that waits for `k` keys.** `n` keys and a bolt that is `k` places thick, on a track of
`n` places. The bolt can be out exactly while at least `k` keys are in. Nothing else is limited. -/
theorem quorum (n k : Nat) (_h : k ≤ n) :
    Plays (line (n+1) (fun j => if j < n then 1 else k) n) id
      fun s => s ⟨n, by omega⟩ = true → k ≤ keys s := by
  have all : ∀ (s : Fin (n+1) → Bool) m, m ≤ n →
      load (fun j => if j < n then 1 else k) (get s) m = load (fun _ => 1) (get s) m := by
    intro s m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      unfold load
      rw [ih (by omega)]
      unfold part
      simp [show m < n by omega]
  have small : ∀ (s : Fin (n+1) → Bool) m, load (fun _ => 1) (get s) m ≤ m := by
    intro s m
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      have : part (fun _ => 1) (get s m) m ≤ 1 := by cases get s m <;> simp [part]
      exact Nat.add_le_add ih this
  have same : (fun s : Fin (n+1) → Bool => weight (fun j => if j < n then 1 else k) s ≤ n) =
      fun s => s ⟨n, by omega⟩ = true → k ≤ keys s := by
    funext s
    apply propext
    have e : weight (fun j => if j < n then 1 else k) s =
        load (fun _ => 1) (get s) n + part (fun j => if j < n then 1 else k) (s ⟨n, by omega⟩) n := by
      show load (fun j => if j < n then 1 else k) (get s) n + part _ (get s n) n = _
      rw [all s n (Nat.le_refl n), get_lt _ (by omega : n < n+1)]
    have b := small s n
    rw [e]
    unfold part keys
    cases s ⟨n, by omega⟩ <;> simp <;> omega
  rw [← same]
  exact slack_line (n+1) _ n

end

/-! ## What cannot be saved: contacts -/

section

variable {I : Type} {n : Nat}

/-- Two plates touch if some of their places exclude each other. -/
def Touch (K : Kit I) (i j : I) : Prop :=
  ∃ b y c z, K.own i b y ∧ K.own j c z ∧ ¬ (K.ok i j b y c z ∧ K.ok j i c z b y)

def allBelow : ∀ k, k ≤ n → List (Fin n)
  | 0, _ => []
  | k+1, h => ⟨k, h⟩ :: allBelow k (by omega)

theorem allBelow_lt : ∀ k (h : k ≤ n) x, x ∈ allBelow k h → x.val < k
  | 0, _, _, m => by cases m
  | k+1, h, x, m => by
    cases m with
    | head => exact Nat.lt_succ_self k
    | tail _ m => exact Nat.lt_succ_of_lt (allBelow_lt k (by omega) x m)

theorem allBelow_length : ∀ k (h : k ≤ n), (allBelow k h).length = k
  | 0, _ => rfl
  | k+1, h => by show (allBelow k _).length + 1 = _; rw [allBelow_length k]

theorem allBelow_apart : ∀ k (h : k ≤ n), (allBelow k h).Pairwise (· ≠ ·)
  | 0, _ => .nil
  | k+1, h => by
    refine .cons ?_ (allBelow_apart k (by omega))
    intro x m e
    have := allBelow_lt k (by omega) x m
    rw [← e] at this
    exact absurd this (Nat.lt_irrefl k)

open Classical in
theorem drop_colour {X : Type} {C : Type} (c : X → C) (a : C) : ∀ m : List X,
    m.Pairwise (fun x y => c x ≠ c y) →
      m.length ≤ (m.filter fun x => decide (c x ≠ a)).length + 1
  | [], _ => Nat.zero_le _
  | x :: m, h => by
    cases h with
    | cons far rest =>
      have ih := drop_colour c a m rest
      by_cases e : c x = a
      · have : m.filter (fun x => decide (c x ≠ a)) = m := by
          rw [List.filter_eq_self]
          intro y hy
          have := far y hy
          rw [e] at this
          exact decide_eq_true (Ne.symm this)
        rw [List.filter_cons_of_neg (by simp [e]), this]
        exact Nat.le_refl _
      · rw [List.filter_cons_of_pos (by simp [e])]
        show m.length + 1 ≤ _ + 1 + 1
        omega

open Classical in
/-- Few contacts leave the parts in several groups that do not touch. -/
theorem groups {X : Type} (f : X → I) (l : List X) (far : l.Pairwise fun x y => f x ≠ f y) :
    ∀ E : List (I × I), ∃ c : I → I, (∀ e, e ∈ E → c e.1 = c e.2) ∧
      ∃ m : List X, m.Pairwise (fun x y => c (f x) ≠ c (f y)) ∧ l.length ≤ m.length + E.length
  | [] => ⟨id, (fun _ h => nomatch h), l, far, Nat.le_refl _⟩
  | (u, v) :: E => by
    obtain ⟨c, same, m, apart, long⟩ := groups f l far E
    refine ⟨fun x => if c x = c u then c v else c x, ?_, m.filter fun x => decide (c (f x) ≠ c u),
      ?_, ?_⟩
    · intro e h
      cases h with
      | head => show (if c u = c u then c v else c u) = (if c v = c u then c v else c v); simp
      | tail _ h => show (if c e.1 = c u then _ else _) = _; rw [same e h]
    · have := apart.filter fun x => decide (c (f x) ≠ c u)
      refine List.Pairwise.imp_of_mem ?_ this
      intro x y hx hy ne
      have hx := of_decide_eq_true (List.mem_filter.1 hx).2
      have hy := of_decide_eq_true (List.mem_filter.1 hy).2
      show (if c (f x) = c u then c v else c (f x)) ≠ (if c (f y) = c u then c v else c (f y))
      rw [if_neg hx, if_neg hy]
      exact ne
    · have : m.length ≤ (m.filter fun x => decide (c (f x) ≠ c u)).length + 1 :=
        drop_colour (fun x => c (f x)) (c u) m apart
      show _ ≤ _ + (E.length + 1)
      omega

/-- However the switches are cut into two groups, the rule couples the groups: two allowed
settings exist whose mixture is not allowed. -/
def Coupled (A : (Fin n → Bool) → Prop) : Prop :=
  ∀ cut : Fin n → Bool, (∃ x, cut x = true) → (∃ y, cut y = false) →
    ∃ s t, A s ∧ A t ∧ ¬ A fun v => if cut v then s v else t v

open Classical in
/-- **Contacts.** Take any kit that shows exactly the settings of a coupled rule, with any hidden
plates and any holes. If `n` plates are watched, at least `n - 1` pairs of plates touch. -/
theorem contacts_needed (K : Kit I) (bar : Fin n → I) (apart : ∀ v w, bar v = bar w → v = w)
    {A : (Fin n → Bool) → Prop} (coupled : Coupled A)
    (sound : ∀ p, K.Legal p → A (read bar p))
    (full : ∀ s, A s → ∃ p, K.Legal p ∧ read bar p = s)
    (E : List (I × I)) (all : ∀ i j, i ≠ j → Touch K i j → (i, j) ∈ E ∨ (j, i) ∈ E) :
    n ≤ E.length + 1 := by
  apply Classical.byContradiction
  intro few
  obtain ⟨c, same, m, far, long⟩ := groups bar (allBelow n (Nat.le_refl n))
    ((allBelow_apart n (Nat.le_refl n)).imp fun ne e => ne (apart _ _ e)) E
  rw [allBelow_length] at long
  match m, far, long with
  | [], _, long => exact few (by simp at long; omega)
  | [_], _, long => exact few (by simp at long; omega)
  | x :: y :: m, far, _ =>
    have ne : c (bar x) ≠ c (bar y) := by
      cases far with
      | cons h _ => exact h y (List.mem_cons_self _ _)
    obtain ⟨s, t, hs, ht, no⟩ := coupled (fun v => decide (c (bar v) = c (bar x)))
      ⟨x, decide_eq_true rfl⟩ ⟨y, decide_eq_false (Ne.symm ne)⟩
    obtain ⟨p, lp, hp⟩ := full s hs
    obtain ⟨q, lq, hq⟩ := full t ht
    apply no
    have legal : K.Legal fun i => if c i = c (bar x) then p i else q i := by
      constructor
      · intro i
        by_cases h : c i = c (bar x)
        · rw [if_pos h]; exact lp.own i
        · rw [if_neg h]; exact lq.own i
      · intro i j ij
        by_cases h : c i = c (bar x) <;> by_cases k : c j = c (bar x)
        · rw [if_pos h, if_pos k]; exact lp.fit i j ij
        · rw [if_pos h, if_neg k]
          apply Classical.byContradiction
          intro bad
          have := all i j ij ⟨_, _, _, _, lp.own i, lq.own j, fun e => bad e.1⟩
          rcases this with e | e
          · exact k ((same _ e).symm.trans h)
          · exact k ((same _ e).trans h)
        · rw [if_neg h, if_pos k]
          apply Classical.byContradiction
          intro bad
          have := all i j ij ⟨_, _, _, _, lq.own i, lp.own j, fun e => bad e.1⟩
          rcases this with e | e
          · exact h ((same _ e).trans k)
          · exact h ((same _ e).symm.trans k)
        · rw [if_neg h, if_neg k]; exact lq.fit i j ij
    have := sound _ legal
    have e : read bar (fun i => if c i = c (bar x) then p i else q i) =
        fun v => if decide (c (bar v) = c (bar x)) then s v else t v := by
      funext v
      show (if c (bar v) = c (bar x) then p (bar v) else q (bar v)).1 = _
      by_cases h : c (bar v) = c (bar x)
      · rw [if_pos h, if_pos (decide_eq_true h), ← hp]; rfl
      · rw [if_neg h, if_neg (by simp [h]), ← hq]; rfl
    rw [e] at this
    exact this

/-- One more plate out is one more in the count. -/
theorem load_one {f g : Nat → Bool} {u : Nat} (hf : f u = true) (hg : g u = false)
    (rest : ∀ j, j ≠ u → f j = g j) : ∀ m, load (fun _ => 1) f m =
      load (fun _ => 1) g m + if u < m then 1 else 0
  | 0 => rfl
  | m+1 => by
    have ih := load_one hf hg rest m
    unfold load
    rw [ih]
    by_cases e : m = u
    · rw [e, hf, hg]; simp [part]
    · rw [rest m e]
      split <;> split <;> omega

theorem step_up {F : Nat → Nat} {k : Nat} : ∀ n, F 0 ≤ k → (∀ j, F (j+1) ≤ F j + 1) → k ≤ F n →
    ∃ j, F j = k
  | 0, a, _, b => ⟨0, by omega⟩
  | n+1, a, s, b => by
    by_cases h : k ≤ F n
    · exact step_up n a s h
    · exact ⟨n+1, by have := s n; omega⟩

/-- At most `k` of `n` with `1 ≤ k < n` is a coupled rule. -/
theorem at_most_coupled {k : Nat} (one : 1 ≤ k) (less : k < n) :
    Coupled fun s : Fin n → Bool => count s ≤ k := by
  rintro cut ⟨x, hx⟩ ⟨y, hy⟩
  have xy : x.val ≠ y.val := fun e => by rw [Fin.ext e, hy] at hx; cases hx
  let U : Nat → Fin n → Bool := fun j i => decide (i = x ∨ i = y ∨ i.val < j)
  have up : ∀ j, count (U (j+1)) ≤ count (U j) + 1 := by
    intro j
    by_cases h : j < n ∧ get (U j) j = false
    · have := load_one (f := get (U (j+1))) (g := get (U j)) (u := j)
        (by rw [get_lt _ h.1]; exact decide_eq_true (.inr (.inr (Nat.lt_succ_self j)))) h.2 (by
          intro i ne
          unfold get
          split
          · show decide _ = decide _
            rw [decide_eq_decide]
            constructor
            · rintro (a | a | a)
              · exact .inl a
              · exact .inr (.inl a)
              · exact .inr (.inr (by have : i < j + 1 := a; show i < j; omega))
            · rintro (a | a | a)
              · exact .inl a
              · exact .inr (.inl a)
              · exact .inr (.inr (by have : i < j := a; show i < j + 1; omega))
          · rfl) n
      unfold count weight
      rw [this]
      split <;> omega
    · have : count (U (j+1)) ≤ count (U j) := by
        apply load_le
        intro i hi a
        rw [get_lt _ hi] at a
        have a := of_decide_eq_true a
        rcases a with a | a | a
        · rw [get_lt _ hi]; exact decide_eq_true (.inl a)
        · rw [get_lt _ hi]; exact decide_eq_true (.inr (.inl a))
        · by_cases e : i = j
          · rw [e]
            cases g : get (U j) j
            · exact absurd ⟨by omega, g⟩ h
            · rfl
          · rw [get_lt _ hi]
            exact decide_eq_true (.inr (.inr (by have : i < j + 1 := a; show i < j; omega)))
      omega
  have low : count (U 0) ≤ k + 1 := by
    let Z : Nat → Bool := fun _ => false
    let X : Nat → Bool := fun j => decide (j = x.val)
    have z : ∀ m, load (fun _ => 1) Z m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => unfold load; rw [ih]; rfl
    have a := load_one (f := X) (g := Z) (u := x.val) (decide_eq_true rfl) rfl
      (fun j ne => decide_eq_false ne) n
    have b := load_one (f := get (U 0)) (g := X) (u := y.val)
      (by rw [get_fin]; exact decide_eq_true (.inr (.inl rfl))) (decide_eq_false (Ne.symm xy)) (by
        intro j ne
        unfold get
        split
        · rename_i h
          show decide _ = decide _
          rw [decide_eq_decide]
          constructor
          · rintro (a | a | a)
            · exact congrArg Fin.val a
            · exact absurd (congrArg Fin.val a) ne
            · exact absurd a (Nat.not_lt_zero _)
          · intro a; exact .inl (Fin.ext a)
        · rename_i h
          symm
          apply decide_eq_false
          intro e; exact h (by rw [e]; exact x.isLt)) n
    unfold count weight
    rw [b, a, z]
    split <;> split <;> omega
  have high : k + 1 ≤ count (U n) := by
    have : load (fun _ => 1) (get (first n n)) n ≤ count (U n) := by
      apply load_le
      intro j hj _
      rw [get_lt _ hj]
      exact decide_eq_true (.inr (.inr hj))
    rw [load_first n n (Nat.le_refl n)] at this
    omega
  obtain ⟨j, hj⟩ := step_up (F := fun j => count (U j)) n low up high
  have hj : count (U j) = k + 1 := hj
  have drop : ∀ z : Fin n, U j z = true → count (fun i => U j i && decide (i ≠ z)) ≤ k := by
    intro z hz
    have := load_one (f := get (U j)) (g := get fun i => U j i && decide (i ≠ z)) (u := z.val)
      (by rw [get_fin]; exact hz) (by rw [get_fin]; simp) (by
        intro i ne
        unfold get
        split
        · rename_i hi
          have : decide ((⟨i, hi⟩ : Fin n) ≠ z) = true :=
            decide_eq_true fun e => ne (congrArg Fin.val e)
          show U j ⟨i, hi⟩ = (U j ⟨i, hi⟩ && decide ((⟨i, hi⟩ : Fin n) ≠ z))
          rw [this, Bool.and_true]
        · rfl) n
    rw [if_pos z.isLt] at this
    unfold count weight at hj ⊢
    omega
  refine ⟨fun i => U j i && decide (i ≠ y), fun i => U j i && decide (i ≠ x),
    drop y (decide_eq_true (.inr (.inl rfl))), drop x (decide_eq_true (.inl rfl)), ?_⟩
  have : (fun v => if cut v = true then U j v && decide (v ≠ y) else U j v && decide (v ≠ x)) =
      U j := by
    funext v
    by_cases h : cut v = true
    · rw [if_pos h]
      have : decide (v ≠ y) = true := decide_eq_true fun e => by rw [e, hy] at h; cases h
      rw [this, Bool.and_true]
    · rw [if_neg h]
      have : decide (v ≠ x) = true := decide_eq_true fun e => by rw [e] at h; exact h hx
      rw [this, Bool.and_true]
  rw [this]
  show ¬ count (U j) ≤ k
  omega

/-- **The slack line has the fewest contacts.** Every kit that shows exactly the settings with at
most `k` of `n` plates out has at least `n - 1` contacts, and the slack line has no others than the
`n - 1` between neighbours. -/
theorem fewest_contacts {k : Nat} (one : 1 ≤ k) (less : k < n) (K : Kit I) (bar : Fin n → I)
    (apart : ∀ v w, bar v = bar w → v = w) (h : Plays K bar fun s => count s ≤ k)
    (E : List (I × I)) (all : ∀ i j, i ≠ j → Touch K i j → (i, j) ∈ E ∨ (j, i) ∈ E) :
    n ≤ E.length + 1 :=
  contacts_needed K bar apart (at_most_coupled one less) (fun _ l => h.sound l)
    (fun _ a => h.full a) E all

theorem only_neighbours {w : Nat → Nat} {W : Nat} {i j : Fin n} (h : Touch (line n w W) i j) :
    j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  obtain ⟨b, y, c, z, _, _, no⟩ := h
  apply Classical.byContradiction
  intro far
  exact no ⟨fun e => absurd (.inl e) far, fun e => absurd (.inr e) far⟩

end

/-! ## What cannot be saved: the second direction -/

section

variable {L R S T : Type}

/-- A mechanism in three groups: anything on the left, one straight bar, anything on the right.
The left and the right do not touch each other. They touch only the bar. -/
structure Row (L R : Type) where
  left : L → Nat → Prop
  right : R → Nat → Prop
  moveL : L → L → Prop
  moveR : R → R → Prop

def Row.Legal (M : Row L R) (x : L × Nat × R) : Prop := M.left x.1 x.2.1 ∧ M.right x.2.2 x.2.1

inductive Row.Step (M : Row L R) : L × Nat × R → L × Nat × R → Prop where
  | left {l l' p r} : M.moveL l l' → Row.Step M (l, p, r) (l', p, r)
  | right {l p r r'} : M.moveR r r' → Row.Step M (l, p, r) (l, p, r')
  | up (l p r) : Row.Step M (l, p, r) (l, p+1, r)
  | down (l p r) : Row.Step M (l, p+1, r) (l, p, r)

def see (f : L → S) (on : Nat → Bool) (g : R → T) (x : L × Nat × R) : S × Bool × T :=
  (f x.1, on x.2.1, g x.2.2)

def Row.play (M : Row L R) (f : L → S) (on : Nat → Bool) (g : R → T) :
    System (L × Nat × R) Unit where
  legal := M.Legal
  quiet p q := M.Legal p ∧ M.Legal q ∧ M.Step p q ∧ see f on g p = see f on g q
  event p _ q := M.Legal p ∧ M.Legal q ∧ M.Step p q ∧ see f on g p ≠ see f on g q

/-- The bar walks over places of one kind. -/
inductive Trail (on : Nat → Bool) (c : Bool) : Nat → Nat → Prop where
  | stop {p} : on p = c → Trail on c p p
  | step {p q r} : on p = c → (q = p ∨ q = p + 1 ∨ p = q + 1) → Trail on c q r → Trail on c p r

theorem Trail.join {on : Nat → Bool} {c : Bool} {p q r : Nat} (a : Trail on c p q)
    (b : Trail on c q r) : Trail on c p r := by
  induction a with
  | stop => exact b
  | step h m _ ih => exact .step h m (ih b)

theorem Trail.between {on : Nat → Bool} {c : Bool} {p q : Nat} (a : Trail on c p q) :
    ∀ z, (p ≤ z ∧ z ≤ q) ∨ (q ≤ z ∧ z ≤ p) → on z = c := by
  induction a with
  | @stop p h =>
    intro z hz
    have : z = p := by omega
    rw [this]; exact h
  | @step p q r h m _ ih =>
    intro z hz
    by_cases e : z = p
    · rw [e]; exact h
    · exact ih z (by omega)

theorem step_trail {M : Row L R} {p q : L × Nat × R} (s : M.Step p q) :
    q.2.1 = p.2.1 ∨ q.2.1 = p.2.1 + 1 ∨ p.2.1 = q.2.1 + 1 := by
  cases s with
  | left _ => exact .inl rfl
  | right _ => exact .inl rfl
  | up => exact .inr (.inl rfl)
  | down => exact .inr (.inr rfl)

theorem drift_trail {M : Row L R} {f : L → S} {on : Nat → Bool} {g : R → T} {c : Bool}
    {p q : L × Nat × R} (d : Drift (M.play f on g) p q) (h : on p.2.1 = c) :
    Trail on c p.2.1 q.2.1 := by
  induction d with
  | stop => exact .stop h
  | @step p q r s _ ih =>
    have e : on p.2.1 = on q.2.1 := congrArg (fun x => x.2.1) s.2.2.2
    exact .step h (step_trail s.2.2.1) (ih (e.symm.trans h))

/-- **A straight bar cannot separate.** Let a straight switch stand between two groups that do not
touch each other. Suppose `a, a'` are settings of the left group and `b, b'` of the right one, and
the switch can be used at `a, b` and at `a', b'`, and with the switch either way one can go from
`a, b` by one change to `a', b` and by one change to `a', b'`. Then the mechanism also lets the
switch be on at `a, b'`. -/
theorem straight_bar {M : Row L R} {f : L → S} {on : Nat → Bool} {g : R → T}
    {B : Rule (S × Bool × T) Unit} (h : Exact (M.play f on g) B (see f on g))
    {a a' : S} {b b' : T}
    (one : B.change (a, false, b) () (a, true, b))
    (two : B.change (a', false, b') () (a', true, b'))
    (drop : ∀ c, B.change (a, c, b) () (a', c, b))
    (add : ∀ c, B.change (a', c, b) () (a', c, b')) : B.allowed (a, true, b') := by
  have trail : ∀ c {p q : L × Nat × R}, M.Legal p → M.Legal q → see f on g p = (a, c, b) →
      see f on g q = (a', c, b') → Trail on c p.2.1 q.2.1 := by
    intro c p q lp lq hp hq
    obtain ⟨u, v, lu, lv, hu, hv, m⟩ := h.exits (drop c)
    obtain ⟨u', v', lu', lv', hu', hv', m'⟩ := h.exits (add c)
    have on_ : ∀ {x : L × Nat × R} {s t}, see f on g x = (s, c, t) → on x.2.1 = c :=
      fun e => congrArg (fun x => x.2.1) e
    have x := drift_trail (h.joined lp lu (hp.trans hu.symm)) (on_ hp)
    have y : Trail on c u.2.1 v.2.1 := .step (on_ hu) (step_trail m.2.2.1) (.stop (on_ hv))
    have x' := drift_trail (h.joined lv lu' (hv.trans hu'.symm)) (on_ hv)
    have y' : Trail on c u'.2.1 v'.2.1 := .step (on_ hu') (step_trail m'.2.2.1) (.stop (on_ hv'))
    have z := drift_trail (h.joined lv' lq (hv'.trans hq.symm)) (on_ hv')
    exact (((x.join y).join x').join y').join z
  obtain ⟨p, q, lp, lq, hp, hq, m⟩ := h.exits one
  obtain ⟨p', q', lp', lq', hp', hq', m'⟩ := h.exits two
  by_cases same : q.2.1 = q'.2.1
  · have legal : M.Legal (q.1, q.2.1, q'.2.2) := ⟨lq.1, by
      have := lq'.2
      rw [← same] at this
      exact this⟩
    have := h.sound legal
    have e : see f on g (q.1, q.2.1, q'.2.2) = (a, true, b') := by
      show (f q.1, on q.2.1, g q'.2.2) = _
      rw [show f q.1 = a from congrArg (fun x => x.1) hq,
        show on q.2.1 = true from congrArg (fun x => x.2.1) hq,
        show g q'.2.2 = b' from congrArg (fun x => x.2.2) hq']
    rwa [e] at this
  · exfalso
    have yes := (trail true lq lq' hq hq').between
    have no := (trail false lp lp' hp hp').between
    have s := step_trail m.2.2.1
    have s' := step_trail m'.2.2.1
    have clash : ∀ z, on z = true → on z = false → False := fun z x y => by rw [x] at y; cases y
    have pf : on p.2.1 = false := congrArg (fun x => x.2.1) hp
    have pf' : on p'.2.1 = false := congrArg (fun x => x.2.1) hp'
    have qf : on q.2.1 = true := congrArg (fun x => x.2.1) hq
    have out : ¬ ((q.2.1 ≤ p.2.1 ∧ p.2.1 ≤ q'.2.1) ∨ (q'.2.1 ≤ p.2.1 ∧ p.2.1 ≤ q.2.1)) :=
      fun k => clash _ (yes _ k) pf
    have out' : ¬ ((q.2.1 ≤ p'.2.1 ∧ p'.2.1 ≤ q'.2.1) ∨ (q'.2.1 ≤ p'.2.1 ∧ p'.2.1 ≤ q.2.1)) :=
      fun k => clash _ (yes _ k) pf'
    have in_ : ¬ ((p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p'.2.1) ∨ (p'.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1)) :=
      fun k => clash _ qf (no _ k)
    omega

/-- The rule "at most `k` are out" for `m` switches on the left, one in the middle and `r` on the
right. Switches change one at a time. -/
def quota (m r k : Nat) : Rule ((Fin m → Bool) × Bool × (Fin r → Bool)) Unit where
  allowed x := count x.1 + (if x.2.1 then 1 else 0) + count x.2.2 ≤ k
  change x _ y := count x.1 + (if x.2.1 then 1 else 0) + count x.2.2 ≤ k ∧
    count y.1 + (if y.2.1 then 1 else 0) + count y.2.2 ≤ k ∧
    ((∃ v, Flip v x.1 y.1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2.1 ≠ x.2.1 ∧ y.2.2 = x.2.2) ∨
      ∃ v, Flip v x.2.2 y.2.2 ∧ y.1 = x.1 ∧ y.2.1 = x.2.1)

theorem first_flip {n j : Nat} (h : j < n) : Flip ⟨j, h⟩ (first n j) (first n (j+1)) := by
  constructor
  · unfold first; simp
  · intro v ne
    unfold first
    rw [decide_eq_decide]
    have : v.val ≠ j := fun e => ne (Fin.ext e)
    omega

theorem count_first (n j : Nat) : count (first n j) = min n j := load_first j n (Nat.le_refl n)

/-- **The second direction is needed.** For `k` at least 2 no mechanism whatever shows exactly "at
most `k` of `m + r + 1` are out" if one of the switches is a straight bar with plates on both sides
that do not touch each other. So in a row every plate except the two at the ends has to shift. -/
theorem second_direction {m r k : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r) (two : 2 ≤ k) (less : k ≤ m + r)
    (M : Row L R) (f : L → Fin m → Bool) (on : Nat → Bool) (g : R → Fin r → Bool) :
    ¬ Exact (M.play f on g) (quota m r k) (see f on g) := by
  intro h
  obtain ⟨i, j, hi, hj, e⟩ : ∃ i j, i < m ∧ j < r ∧ i + j + 2 = k := by
    by_cases x : k ≤ m + 1
    · exact ⟨k - 2, 0, by omega, by omega, by omega⟩
    · exact ⟨m - 1, k - m - 1, by omega, by omega, by omega⟩
  have ci := count_first m i
  have ci' := count_first m (i+1)
  have cj := count_first r j
  have cj' := count_first r (j+1)
  have bad := straight_bar h (a := first m (i+1)) (a' := first m i) (b := first r j)
    (b' := first r (j+1))
    ⟨by simp; omega, by simp; omega, .inr (.inl ⟨rfl, by simp, rfl⟩)⟩
    ⟨by simp; omega, by simp; omega, .inr (.inl ⟨rfl, by simp, rfl⟩)⟩
    (fun c => ⟨by cases c <;> simp <;> omega, by cases c <;> simp <;> omega,
      .inl ⟨⟨i, hi⟩, (first_flip hi).back, rfl⟩⟩)
    (fun c => ⟨by cases c <;> simp <;> omega, by cases c <;> simp <;> omega,
      .inr (.inr ⟨⟨j, hj⟩, first_flip hj, rfl, rfl⟩)⟩)
  have bad : count (first m (i+1)) + (if true then 1 else 0) + count (first r (j+1)) ≤ k := bad
  simp at bad
  omega

end

/-! ## One direction is enough for one plate -/

section

variable {n : Nat}

/-- A row of straight bars with the places 0, 1, 2. At 2 the bar is out. The only rule: unless bar
`i` is at 0, the next bar is at 1. -/
def row (n : Nat) : Machine (Fin n) where
  top _ := 2
  ok i j x y := j.val = i.val + 1 → x = 0 ∨ y = 1

def rowView (n : Nat) : View (Fin n) (Fin n) where
  bar := id
  on _ x := x == 2
  apart _ _ h := h

/-- Not two at once. -/
def Single (s : Fin n → Bool) : Prop := ∀ i j, s i = true → s j = true → i = j

theorem row_next {p : Fin n → Nat} (l : (row n).Legal p) (i j : Fin n) (e : j.val = i.val + 1) :
    p i = 0 ∨ p j = 1 := l.fit i j (fun h => by rw [h] at e; omega) e

theorem row_after {p : Fin n → Nat} (l : (row n).Legal p) (i : Fin n) (h : p i ≠ 0) :
    ∀ d (j : Fin n), j.val = i.val + d + 1 → p j = 1
  | 0, j, e => (row_next l i j (by omega)).resolve_left h
  | d+1, j, e => by
    have := row_after l i h d ⟨i.val + d + 1, by omega⟩ rfl
    exact (row_next l ⟨i.val + d + 1, by omega⟩ j (by simp; omega)).resolve_left (by omega)

theorem row_before {p : Fin n → Nat} (l : (row n).Legal p) (i j : Fin n) (h : p i ≠ 1)
    (lt : j.val < i.val) : p j = 0 := by
  apply Classical.byContradiction
  intro k
  exact h (row_after l j k (i.val - j.val - 1) i (by omega))

/-- Bar `v` at `x`, the bars before it at 0 and the bars after it at 1. -/
def post (v : Fin n) (x : Nat) : Fin n → Nat :=
  fun i => if i.val < v.val then 0 else if i.val = v.val then x else 1

theorem post_legal (v : Fin n) {x : Nat} (h : x ≤ 2) : (row n).Legal (post v x) := by
  constructor
  · intro i
    show post v x i ≤ 2
    unfold post; split <;> try split
    all_goals omega
  · intro i j _ e
    show post v x i = 0 ∨ post v x j = 1
    unfold post
    by_cases a : i.val < v.val
    · exact .inl (if_pos a)
    · right
      rw [if_neg (by omega), if_neg (by omega)]

theorem post_at (v : Fin n) (x : Nat) : post v x v = x := by
  unfold post
  rw [if_neg (Nat.lt_irrefl _), if_pos rfl]

theorem post_read (v : Fin n) {x : Nat} (i : Fin n) :
    (rowView n).read (post v x) i = (decide (i = v) && x == 2) := by
  show (post v x i == 2) = _
  by_cases e : i = v
  · rw [e, post_at]; simp
  · have : i.val ≠ v.val := fun h => e (Fin.ext h)
    unfold post
    rw [if_neg this]
    split <;> simp [e]

theorem row_sink {p : Fin n → Nat} (lp : (row n).Legal p) (st : Stuck (row n) (rowView n) p)
    (i : Fin n) (h : p i = 1) : ∃ j, p j = 2 := by
  apply Classical.byContradiction
  intro none
  -- the first bar at 1 could sink
  have first : ∀ m, (h : m < n) → p ⟨m, h⟩ = 1 → ∃ k, p k = 1 ∧ ∀ j : Fin n, j.val < k.val → p j = 0 := by
    intro m
    induction m with
    | zero => intro h e; exact ⟨⟨0, h⟩, e, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro h e
      by_cases k : p ⟨m, by omega⟩ = 1
      · exact ih (by omega) k
      · refine ⟨⟨m+1, h⟩, e, fun j hj => ?_⟩
        have z : p ⟨m, by omega⟩ = 0 := by
          have a : p ⟨m, by omega⟩ ≤ 2 := lp.low _
          have b : p ⟨m, by omega⟩ ≠ 2 := fun e => none ⟨_, e⟩
          omega
        by_cases e' : j.val = m
        · rw [show j = ⟨m, by omega⟩ from Fin.ext e']; exact z
        · have : j.val < m := by have : j.val < m + 1 := hj; omega
          exact row_before lp ⟨m, by omega⟩ j k this
  obtain ⟨k, hk, before⟩ := first i.val i.isLt h
  refine st k (by omega) ?_ ?_
  · rw [hk]
    constructor
    · intro j
      by_cases e : j = k
      · rw [e, put_same]; exact Nat.zero_le _
      · rw [put_other e]; exact lp.low j
    · intro a b _ e
      show put k (1-1) p a = 0 ∨ put k (1-1) p b = 1
      by_cases x : a = k
      · rw [x, put_same]; exact .inl rfl
      · rw [put_other x]
        by_cases y : b = k
        · exact .inl (before a (by rw [← y]; omega))
        · rw [put_other y]; exact row_next lp a b e
  · funext j
    show (put k (p k - 1) p j == 2) = (p j == 2)
    by_cases e : j = k
    · rw [e, put_same, hk]; rfl
    · rw [put_other e]

/-- **At most one of `n`.** A row of `n` straight bars with three places, where only neighbours
touch and nothing is hidden, is exactly the rule "not two at once". -/
theorem one_at_a_time (n : Nat) : Realizes (row n) (rowView n) Single := by
  have sees : ∀ {p : Fin n → Nat} {i}, (rowView n).read p i = true → p i = 2 :=
    fun h => eq_of_beq h
  refine realizes ?_ ?_ ?_ ?_
  · intro p l i j hi hj
    have hi := sees hi
    have hj := sees hj
    apply Classical.byContradiction
    intro ne
    have : i.val ≠ j.val := fun e => ne (Fin.ext e)
    by_cases lt : i.val < j.val
    · have := row_before l j i (by omega) lt; omega
    · have := row_before l i j (by omega) (by omega); omega
  · intro s h
    by_cases e : ∃ v, s v = true
    · obtain ⟨v, hv⟩ := e
      refine ⟨post v 2, post_legal v (Nat.le_refl _), funext fun i => ?_⟩
      rw [post_read]
      by_cases k : i = v
      · rw [k, hv]; simp
      · cases g : s i
        · simp [k]
        · exact absurd (h i v g hv) k
    · refine ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, fun _ _ _ _ => .inl rfl⟩, funext fun i => ?_⟩
      show false = s i
      cases g : s i
      · rfl
      · exact absurd ⟨i, g⟩ e
  · refine joined_of_stuck (allBelow n (Nat.le_refl n)) ?_ ?_
    · have : ∀ k (h : k ≤ n) (i : Fin n), i.val < k → i ∈ allBelow k h := by
        intro k
        induction k with
        | zero => intro _ i h; exact absurd h (Nat.not_lt_zero _)
        | succ k ih =>
          intro h i lt
          by_cases e : i.val = k
          · rw [show i = ⟨k, h⟩ from Fin.ext e]; exact List.mem_cons_self _ _
          · exact List.mem_cons_of_mem _ (ih (by omega) i (by omega))
      exact fun i => this n (Nat.le_refl n) i i.isLt
    · intro p q lp lq e sp sq
      have same : ∀ i, p i = 2 ↔ q i = 2 := by
        intro i
        have : (p i == 2) = (q i == 2) := congrFun e i
        constructor <;> intro h
        · rw [h] at this; exact eq_of_beq this.symm
        · rw [h] at this; exact eq_of_beq this
      by_cases o : ∃ v, p v = 2
      · obtain ⟨v, hv⟩ := o
        have hv' := (same v).1 hv
        funext i
        by_cases lt : i.val < v.val
        · rw [row_before lp v i (by omega) lt, row_before lq v i (by omega) lt]
        · by_cases eq : i.val = v.val
          · rw [show i = v from Fin.ext eq, hv, hv']
          · rw [row_after lp v (by omega) (i.val - v.val - 1) i (by omega),
              row_after lq v (by omega) (i.val - v.val - 1) i (by omega)]
      · have zero : ∀ {r : Fin n → Nat}, (row n).Legal r → Stuck (row n) (rowView n) r →
            (∀ v, r v ≠ 2) → ∀ i, r i = 0 := by
          intro r l s none i
          have a : r i ≤ 2 := l.low i
          have b := none i
          have c : r i ≠ 1 := fun h => (row_sink l s i h).elim fun j hj => none j hj
          omega
        funext i
        rw [zero lp sp (fun v h => o ⟨v, h⟩) i,
          zero lq sq (fun v h => o ⟨v, (same v).2 h⟩) i]
  · refine exits_up ?_
    intro s t v _ ht f low
    have tv : t v = true := by
      have := f.1
      cases h : t v
      · rw [h, low] at this; exact absurd rfl this
      · rfl
    refine ⟨post v 1, post v 2, post_legal v (by omega), post_legal v (Nat.le_refl _), ?_, ?_, ?_⟩
    · funext i
      rw [post_read]
      by_cases e : i = v
      · rw [e, low]; simp
      · cases g : s i
        · simp
        · rw [← f.2 i e] at g
          exact absurd (ht i v g tv) e
    · funext i
      rw [post_read]
      by_cases e : i = v
      · rw [e, tv]; simp
      · cases g : t i
        · simp [e]
        · exact absurd (ht i v g tv) e
    · refine ⟨.inl (by show post v 2 v = post v 1 v + 1; rw [post_at, post_at]), fun j ne => ?_⟩
      have : j.val ≠ v.val := fun e => ne (Fin.ext e)
      show post v 2 j = post v 1 j
      unfold post
      rw [if_neg this, if_neg this]

end

end SlackLine
