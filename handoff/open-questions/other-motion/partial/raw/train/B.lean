-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### Turning around on a track without loops -/

namespace Turn

variable {V : Type} {J : V → V → Prop} {n k m : Nat} {x a b c u v w : V}

/-- A way along `n` links without a sharp turn. It starts at `x` toward `a` and ends with the link
from `u` to `v`. -/
inductive Way (J : V → V → Prop) (x a : V) : Nat → V → V → Prop
  | one : J x a → Way J x a 1 x a
  | more {n u v w} : Way J x a n u v → J v w → w ≠ u → Way J x a (n + 1) v w

/-- Places joined by links, and no loop: whoever leaves a place and never turns sharply does not
come back to it. Every pair of links at a place may be joined smoothly. -/
structure Tree (J : V → V → Prop) : Prop where
  symm : ∀ {a b}, J a b → J b a
  noloop : ∀ {n x a u v}, Way J x a n u v → v ≠ x

/-- There is a way of `m` links that starts at `x` toward `a`. -/
def Arm (J : V → V → Prop) (m : Nat) (x a : V) : Prop := ∃ u v, Way J x a m u v

/-- A junction with three arms, each of at least `m` links. -/
def Junction (J : V → V → Prop) (m : Nat) (x : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Arm J m x a ∧ Arm J m x b ∧ Arm J m x c

theorem Way.trans (p : Way J x a n u v) {y z : V} (q : Way J v c k y z) (e : c ≠ u) :
    Way J x a (n + k) y z := by
  induction q with
  | one j => exact .more p j e
  | more _ j e ih => exact .more ih j e

theorem Way.start (p : Way J x a n u v) : J x a := by
  induction p with
  | one j => exact j
  | more _ _ _ ih => exact ih

theorem Way.back (T : Tree J) (p : Way J x a n u v) : Way J v u n a x := by
  induction p with
  | one j => exact .one (T.symm j)
  | more _ j e ih =>
    have q := (Way.one (T.symm j)).trans ih e.symm
    rwa [Nat.add_comm] at q

theorem Way.pos (p : Way J x a n u v) : 1 ≤ n := by cases p <;> omega

theorem Way.cut (p : Way J x a n u v) (one : 1 ≤ k) (le : k ≤ n) : Arm J k x a := by
  induction p with
  | one j =>
    have e : k = 1 := by omega
    subst e
    exact ⟨_, _, .one j⟩
  | @more n u v w p j e ih =>
    by_cases h : k ≤ n
    · exact ih h
    · have e' : k = n + 1 := by omega
      subst e'
      exact ⟨_, _, .more p j e⟩

theorem Way.last_same (T : Tree J) {b u' : V} (p : Way J x a n u v) (q : Way J x b k u' v) :
    u = u' := by
  apply Classical.byContradiction
  intro e
  exact T.noloop (p.trans (q.back T) fun h => e h.symm) rfl

theorem Way.first_same (T : Tree J) {b u' : V} (p : Way J x a n u v) (q : Way J x b k u' v) :
    a = b := (p.back T).last_same T (q.back T)

/-- Whoever steps on to a next place other than `x` stays on the same side of `x`. -/
theorem Way.side (p : Way J x a n u v) (j : J v w) (e : w ≠ x) : ∃ n u, Way J x a n u w := by
  by_cases h : w = u
  · subst h
    cases p with
    | one => exact absurd rfl e
    | more p _ _ => exact ⟨_, _, p⟩
  · exact ⟨_, _, .more p j h⟩

/-- Only the first place on a side is next to `x`. -/
theorem Way.near (T : Tree J) (p : Way J x a n u v) (j : J v x) : v = a := by
  cases p with
  | one => rfl
  | @more n u _ _ p i e =>
    rename_i z
    have far := T.noloop p
    by_cases h : x = z
    · exact absurd h.symm far
    · exact absurd rfl (T.noloop (.more (.more p i e) j h))

/-- The track made of these places. -/
def road (J : V → V → Prop) : Track V V := ⟨J, id⟩

/-- The place of car `i`. -/
def at' (t : Train (road J) m) (i : Nat) : V := if h : i < m + 1 then t.car ⟨i, h⟩ else t.car 0

theorem at_car (t : Train (road J) m) (i : Fin (m + 1)) : at' t i.val = t.car i := by
  simp [at', i.isLt]

theorem at_lt (t : Train (road J) m) {i : Nat} (h : i < m + 1) : at' t i = t.car ⟨i, h⟩ := by
  simp [at', h]

theorem at_joined (t : Train (road J) m) {i : Nat} (h : i < m) : J (at' t (i + 1)) (at' t i) := by
  rw [at_lt t (show i + 1 < m + 1 by omega), at_lt t (show i < m + 1 by omega)]
  exact t.joined ⟨i, h⟩

theorem at_apart (t : Train (road J) m) {i j : Nat} (h : i ≤ m) (h' : j ≤ m)
    (e : at' t i = at' t j) : i = j := by
  rw [at_lt t (show i < m + 1 by omega), at_lt t (show j < m + 1 by omega)] at e
  exact congrArg Fin.val (t.apart _ _ e)

theorem at_ext {s t : Train (road J) m} (h : ∀ i, i ≤ m → at' s i = at' t i) : s = t :=
  Train.ext fun i => by
    rw [← at_car, ← at_car]
    exact h _ (by omega)

theorem ahead_iff {s t : Train (road J) m} : Ahead s t ↔
    J (at' s 0) (at' t 0) ∧ at' t 0 ≠ at' s m ∧ ∀ i, i < m → at' t (i + 1) = at' s i := by
  have z : ∀ t : Train (road J) m, at' t 0 = t.car 0 := fun t => at_car t 0
  have l : at' s m = s.car (Fin.last m) := at_car s (Fin.last m)
  rw [z, z, l]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i lt => ?_, fun h i => ?_⟩)
  · rw [at_lt t (show i + 1 < m + 1 by omega), at_lt s (show i < m + 1 by omega)]
    exact h ⟨i, lt⟩
  · have := h i.val i.isLt
    rw [at_lt t (show i.val + 1 < m + 1 by omega), at_lt s (show i.val < m + 1 by omega)] at this
    exact this

/-- The same cars on the same places with the engine at the other end. -/
def turned (T : Tree J) (t : Train (road J) m) : Train (road J) m :=
  ⟨fun i => at' t (m - i.val), fun i => by
    have := i.isLt
    have j := at_joined t (show m - (i.val + 1) < m by omega)
    have e : m - (i.val + 1) + 1 = m - i.val := by omega
    rw [e] at j
    exact T.symm j, fun i j e => by
      have := at_apart t (Nat.sub_le _ _) (Nat.sub_le _ _) e
      apply Fin.ext
      omega⟩

theorem turned_at (T : Tree J) (t : Train (road J) m) {i : Nat} (h : i ≤ m) :
    at' (turned T t) i = at' t (m - i) := at_lt _ (by omega)

theorem turned_twice (T : Tree J) (t : Train (road J) m) : turned T (turned T t) = t :=
  at_ext fun i h => by
    rw [turned_at T _ h, turned_at T _ (by omega)]
    congr 1
    omega

theorem turned_ahead (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (h : Ahead s t) :
    Ahead (turned T t) (turned T s) := by
  obtain ⟨_, free, f⟩ := ahead_iff.1 h
  rw [ahead_iff]
  refine ⟨?_, ?_, fun i lt => ?_⟩
  · rw [turned_at T _ (by omega), turned_at T _ (by omega)]
    have e := f (m - 1) (by omega)
    have j := at_joined s (show m - 1 < m by omega)
    rw [Nat.sub_add_cancel pos] at e j
    rw [Nat.sub_zero, e]
    exact T.symm j
  · rw [turned_at T _ (by omega), turned_at T _ (by omega), Nat.sub_self]
    exact free.symm
  · rw [turned_at T _ (by omega), turned_at T _ (by omega)]
    have e := f (m - (i + 1)) (by omega)
    rw [← e]
    congr 1
    omega

/-- The way from the last car to car `k`. -/
theorem body (t : Train (road J) m) : ∀ d, 1 ≤ d → d ≤ m →
    Way J (at' t m) (at' t (m - 1)) d (at' t (m - d + 1)) (at' t (m - d)) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ le
    have j := at_joined t (show m - (d + 1) < m by omega)
    by_cases z : d = 0
    · subst z
      have e : m - (0 + 1) + 1 = m := by omega
      rw [e] at j ⊢
      exact .one j
    · have p := ih (by omega) (by omega)
      have e : m - (d + 1) + 1 = m - d := by omega
      rw [e] at j ⊢
      refine .more p j fun h => ?_
      have := at_apart t (by omega) (by omega) h
      omega

theorem body' (t : Train (road J) m) {k : Nat} (h : k < m) :
    Way J (at' t m) (at' t (m - 1)) (m - k) (at' t (k + 1)) (at' t k) := by
  have p := body t (m - k) (by omega) (by omega)
  have e : m - (m - k) = k := by omega
  rwa [e] at p

/-- A train on a track without loops is known by its two ends. -/
theorem ends (T : Tree J) {s t : Train (road J) m} (first : at' s 0 = at' t 0)
    (last : at' s m = at' t m) : s = t := by
  refine at_ext fun i => ?_
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro le
    have p := body' s (show i < m by omega)
    have q := body' t (show i < m by omega)
    rw [ih (by omega), last] at p
    exact p.last_same T q

/-- One step forward or back. -/
def Roll (s t : Train (road J) m) : Prop := Ahead s t ∨ Ahead t s

inductive Reach (s : Train (road J) m) : Train (road J) m → Prop
  | stay : Reach s s
  | step {t u} : Reach s t → Roll t u → Reach s u

theorem Reach.trans {s t u : Train (road J) m} (p : Reach s t) (q : Reach t u) : Reach s u := by
  induction q with
  | stay => exact p
  | step _ h ih => exact .step ih h

theorem Reach.back {s t : Train (road J) m} (p : Reach s t) : Reach t s := by
  induction p with
  | stay => exact .stay
  | step _ h ih => exact (Reach.step .stay h.symm).trans ih

theorem Reach.turned (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (p : Reach s t) :
    Reach (turned T s) (turned T t) := by
  induction p with
  | stay => exact .stay
  | step _ h ih => exact .step ih (h.elim (fun h => .inr (turned_ahead T pos h))
      fun h => .inl (turned_ahead T pos h))

theorem reach_iff {look : Train (road J) m → P} {s t : Train (road J) m} :
    Reach s t ↔ ∃ k, (shunt (road J) m look).Play s k t := by
  constructor
  · intro p
    induction p with
    | stay => exact ⟨0, .stay⟩
    | @step t u _ h ih =>
      obtain ⟨k, p⟩ := ih
      by_cases e : look u = look t
      · exact ⟨k, .still p h e⟩
      · exact ⟨k + 1, .turn p h e⟩
  · rintro ⟨k, p⟩
    induction p with
    | stay => exact .stay
    | still _ h _ ih => exact .step ih h
    | turn _ h _ ih => exact .step ih h

/-! #### A junction is enough -/

/-- The engine can roll on to every next place but the one where the second car stands. -/
theorem extend (T : Tree J) (t : Train (road J) m) {h : V} (j : J (at' t 0) h)
    (e : h ≠ at' t 1) : ∃ u : Train (road J) m, Ahead t u ∧ at' u 0 = h := by
  have z : at' t 0 = t.car 0 := at_car t 0
  have off : ∀ i, i ≤ m → h ≠ at' t i := by
    intro i le
    by_cases o : i = 0
    · subst o
      exact T.noloop (.one j)
    · -- the way from car `i` to the engine and on to `h`
      have p : ∀ d, 1 ≤ d → d ≤ i → Way J (at' t i) (at' t (i - 1)) d (at' t (i - d + 1))
          (at' t (i - d)) := by
        intro d
        induction d with
        | zero => intro h; omega
        | succ d ih =>
          intro _ le'
          have j := at_joined t (show i - (d + 1) < m by omega)
          by_cases z : d = 0
          · subst z
            have e : i - (0 + 1) + 1 = i := by omega
            rw [e] at j ⊢
            exact .one j
          · have p := ih (by omega) (by omega)
            have e : i - (d + 1) + 1 = i - d := by omega
            rw [e] at j ⊢
            refine .more p j fun h => ?_
            have := at_apart t (by omega) (by omega) h
            omega
      have q := p i (by omega) (Nat.le_refl _)
      rw [Nat.sub_self] at q
      exact T.noloop (.more q j e)
  have car : ∀ i : Fin (m + 1), front t.car h i = if i.val = 0 then h else at' t (i.val - 1) := by
    intro i
    by_cases o : i.val = 0
    · simp [front, o]
    · simp only [front, o, dite_false, if_false]
      exact (at_lt t (by omega)).symm
  rw [z] at j
  refine ⟨⟨front t.car h, front_joined t j, fun i j' e => ?_⟩, ⟨j, ?_, front_succ t.car h⟩, ?_⟩
  · have e : front t.car h i = front t.car h j' := e
    rw [car, car] at e
    have := i.isLt
    have := j'.isLt
    apply Fin.ext
    by_cases o : i.val = 0 <;> by_cases o' : j'.val = 0
    · omega
    · simp only [o, o', if_true, if_false] at e
      exact absurd e (off _ (by omega))
    · simp only [o, o', if_true, if_false] at e
      exact absurd e.symm (off _ (by omega))
    · simp only [o, o', if_false] at e
      have := at_apart t (by omega) (by omega) e
      omega
  · show h ≠ t.car (Fin.last m)
    rw [← at_car]
    exact off _ (Nat.le_refl _)
  · exact at_car (J := J) ⟨front t.car h, _, _⟩ 0

/-- The train drives into an arm until its last car stands where the engine was. -/
theorem drive (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m) (p : Way J (at' t 0) b k u v)
    (e : b ≠ at' t 1) (le : k ≤ m) : ∃ s : Train (road J) m, Reach t s ∧ at' s 0 = v ∧
      at' s 1 = u ∧ at' s k = at' t 0 ∧ at' s (k - 1) = b := by
  induction p with
  | one j =>
    obtain ⟨s, h, r⟩ := extend T t j e
    have := (ahead_iff.1 h).2.2 0 (by omega)
    exact ⟨s, .step .stay (.inl h), r, this, this, r⟩
  | @more n u v w p j e' ih =>
    obtain ⟨s, r, h0, h1, h2, h3⟩ := ih (by omega)
    subst h0
    obtain ⟨q, h, r'⟩ := extend T s j (by rw [h1]; exact e')
    have f := (ahead_iff.1 h).2.2
    refine ⟨q, .step r (.inl h), r', f 0 (by omega), (f n (by omega)).trans h2, ?_⟩
    have := p.pos
    have g := f (n - 1) (by omega)
    rw [Nat.sub_add_cancel this] at g
    exact g.trans h3

theorem enough' (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m) (h : Junction J m (at' t 0)) :
    Reach t (turned T t) := by
  obtain ⟨b, c, hb, hc, hbc, ⟨_, _, pb⟩, ⟨_, _, pc⟩⟩ : ∃ b c, b ≠ at' t 1 ∧ c ≠ at' t 1 ∧ b ≠ c ∧
      Arm J m (at' t 0) b ∧ Arm J m (at' t 0) c := by
    obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := h
    by_cases e : a = at' t 1
    · exact ⟨b, c, fun h => ab (e.trans h.symm), fun h => ac (e.trans h.symm), bc, hb, hc⟩
    · by_cases e' : b = at' t 1
      · exact ⟨a, c, e, fun h => bc (e'.trans h.symm), ac, ha, hc⟩
      · exact ⟨a, b, e, e', ab, ha, hb⟩
  -- forward into the arm `b`
  obtain ⟨s, r, _, _, s0, s1⟩ := drive T pos t pb hb (Nat.le_refl _)
  have f0 : at' (turned T s) 0 = at' t 0 := by rw [turned_at T _ (by omega)]; exact s0
  have f1 : at' (turned T s) 1 = b := by rw [turned_at T _ pos]; exact s1
  -- back into the arm `c`
  rw [← f0] at pc
  obtain ⟨q, r', _, _, q0, q1⟩ := drive T pos (turned T s) pc (by rw [f1]; exact hbc.symm)
    (Nat.le_refl _)
  have r' := r'.turned T pos
  rw [turned_twice] at r'
  have g0 : at' (turned T q) 0 = at' t 0 := by
    rw [turned_at T _ (by omega)]; exact q0.trans f0
  have g1 : at' (turned T q) 1 = c := by rw [turned_at T _ pos]; exact q1
  -- forward along the old places
  have old := body (turned T t) m pos (Nat.le_refl _)
  rw [turned_at T t (Nat.le_refl _), turned_at T t (Nat.sub_le _ _), Nat.sub_self,
    show m - (m - 1) = 1 by omega, ← g0] at old
  obtain ⟨z, r'', z0, _, z1, _⟩ := drive T pos (turned T q) old (by rw [g1]; exact hc.symm)
    (Nat.le_refl _)
  have e : z = turned T t := ends T z0 (by
    rw [z1, g0, turned_at T t (Nat.le_refl _), Nat.sub_self])
  rw [← e]
  exact (r.trans r').trans r''

theorem enough (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m)
    (h : Junction J m (at' t 0) ∨ Junction J m (at' t m)) : Reach t (turned T t) := by
  rcases h with h | h
  · exact enough' T pos t h
  · have r := enough' T pos (turned T t) (by rw [turned_at T _ (by omega)]; exact h)
    rw [turned_twice] at r
    exact r.back

/-! #### A junction is needed -/

/-- The engine stands at a place that has an arm besides the one where the cars stand. -/
def Passing (J : V → V → Prop) (t : Train (road J) m) : Prop :=
  ∃ b, b ≠ at' t 1 ∧ Arm J m (at' t 0) b

/-- If the last car stands at a place and later the engine stands there, then the train passed
such a place in between. -/
theorem passes (T : Tree J) (pos : 1 ≤ m) (g : Nat → Train (road J) m) : ∀ (n i : Nat) (x : V),
    (∀ j, j < n → Roll (g (i + j)) (g (i + j + 1))) → at' (g i) m = x → at' (g (i + n)) 0 = x →
      ∃ j, j ≤ n ∧ Passing J (g (i + j)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i x roll hs ht
  by_cases h1 : ∃ j, 0 < j ∧ j < n ∧ at' (g (i + j)) m = x
  · obtain ⟨j, _, jn, e⟩ := h1
    obtain ⟨l, le, r⟩ := ih (n - j) (by omega) (i + j) x
      (fun l hl => by have := roll (j + l) (by omega); rwa [← Nat.add_assoc] at this) e
      (by rw [show i + j + (n - j) = i + n by omega]; exact ht)
    exact ⟨j + l, by omega, by rw [← Nat.add_assoc]; exact r⟩
  by_cases h2 : ∃ j, 0 < j ∧ j < n ∧ at' (g (i + j)) 0 = x
  · obtain ⟨j, j0, jn, e⟩ := h2
    obtain ⟨l, le, r⟩ := ih j jn i x (fun l hl => roll l (by omega)) hs e
    exact ⟨l, by omega, r⟩
  have n0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := at_apart (g i) (Nat.zero_le _) (Nat.le_refl _) (ht.trans hs.symm)
    omega
  have arm := body (g i) m pos (Nat.le_refl _)
  rw [hs] at arm
  have r := roll 0 n0
  rw [Nat.add_zero] at r
  rcases r with r | r
  · -- the train leaves `x` forward
    obtain ⟨rj, rf, ra⟩ := ahead_iff.1 r
    have n1 : 1 < n := by
      apply Nat.lt_of_not_le
      intro le
      have : n = 1 := by omega
      subst this
      exact rf (ht.trans hs.symm)
    have side : ∀ j, 0 < j → j < n → ∀ c, c ≤ m →
        ∃ l u, Way J x (at' (g i) (m - 1)) l u (at' (g (i + j)) c) := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ihj =>
        intro _ jn
        by_cases z : j = 0
        · subst z
          intro c le
          have old : ∀ c, c < m → ∃ l u, Way J x (at' (g i) (m - 1)) l u (at' (g i) c) :=
            fun c lt => by
              have := body' (g i) lt
              rw [hs] at this
              exact ⟨_, _, this⟩
          by_cases c0 : c = 0
          · subst c0
            obtain ⟨_, _, p⟩ := old 0 (by omega)
            exact p.side rj fun e => h2 ⟨1, by omega, n1, e⟩
          · have e := ra (c - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at e
            have := old (c - 1) (by omega)
            rw [← e] at this
            exact this
        · have old := ihj (by omega) (by omega)
          intro c le
          rcases roll j (by omega) with q | q
          · obtain ⟨qj, _, qa⟩ := ahead_iff.1 q
            by_cases c0 : c = 0
            · subst c0
              obtain ⟨_, _, p⟩ := old 0 (by omega)
              exact p.side qj fun e => h2 ⟨j + 1, by omega, jn, e⟩
            · have e := qa (c - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega)] at e
              have := old (c - 1) (by omega)
              rw [← e] at this
              exact this
          · obtain ⟨_, _, qa⟩ := ahead_iff.1 q
            by_cases c0 : c = m
            · subst c0
              obtain ⟨_, _, p⟩ := old c (Nat.le_refl _)
              have e := qa (c - 1) (by omega)
              have jj := at_joined (g (i + j + 1)) (show c - 1 < c by omega)
              rw [Nat.sub_add_cancel (by omega)] at e jj
              rw [← e] at jj
              exact p.side (T.symm jj) fun e => h1 ⟨j + 1, by omega, jn, e⟩
            · have e := qa c (by omega)
              have := old (c + 1) (by omega)
              rw [e] at this
              exact this
    have all := side (n - 1) (by omega) (by omega)
    have near : at' (g (i + (n - 1))) 0 = at' (g i) (m - 1) := by
      have q := roll (n - 1) (by omega)
      rw [show i + (n - 1) + 1 = i + n by omega] at q
      rcases q with q | q
      · obtain ⟨_, _, p⟩ := all 0 (by omega)
        have := (ahead_iff.1 q).1
        rw [ht] at this
        exact p.near T this
      · obtain ⟨_, _, p⟩ := all 1 (by omega)
        have := (ahead_iff.1 q).2.2 0 (by omega)
        exact absurd (this.trans ht) (T.noloop p)
    have tail : at' (g (i + 1)) m = at' (g i) (m - 1) := by
      have e := ra (m - 1) (by omega)
      rwa [Nat.sub_add_cancel pos] at e
    obtain ⟨l, le, r⟩ := ih (n - 2) (by omega) (i + 1) _
      (fun l hl => by have := roll (1 + l) (by omega); rwa [← Nat.add_assoc] at this) tail
      (by rw [show i + 1 + (n - 2) = i + (n - 1) by omega]; exact near)
    exact ⟨1 + l, by omega, by rw [← Nat.add_assoc]; exact r⟩
  · -- the train backs up and `x` stays under it
    obtain ⟨rj, rf, ra⟩ := ahead_iff.1 r
    have ra' : at' (g i) m = at' (g (i + 1)) (m - 1) := by
      have e := ra (m - 1) (by omega)
      rwa [Nat.sub_add_cancel pos] at e
    have diff : at' (g i) (m - 1) ≠ at' (g (i + 1)) m := by
      by_cases o : m = 1
      · subst o
        exact rf
      · have e := ra (m - 2) (by omega)
        rw [show m - 2 + 1 = m - 1 by omega] at e
        rw [e]
        intro h
        have := at_apart _ (by omega) (Nat.le_refl _) h
        omega
    have under : ∀ j, 0 < j → j ≤ n → ∃ c, c < m ∧ at' (g (i + j)) c = x ∧
        at' (g (i + j)) (c + 1) = at' (g (i + 1)) m := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ihj =>
        intro _ jn
        by_cases z : j = 0
        · subst z
          exact ⟨m - 1, by omega, ra'.symm.trans hs, by rw [Nat.sub_add_cancel pos]⟩
        · obtain ⟨c, lt, e, e'⟩ := ihj (by omega) (by omega)
          rcases roll j (by omega) with q | q
          · have qa := (ahead_iff.1 q).2.2
            have a := (qa c lt).trans e
            by_cases o : c + 1 = m
            · exfalso
              rw [o] at a
              by_cases l : j + 1 = n
              · rw [show i + j + 1 = i + n by omega] at a
                have := at_apart _ (Nat.le_refl _) (Nat.zero_le _) (a.trans ht.symm)
                omega
              · exact h1 ⟨j + 1, by omega, by omega, a⟩
            · exact ⟨c + 1, by omega, a, (qa (c + 1) (by omega)).trans e'⟩
          · have qa := (ahead_iff.1 q).2.2
            by_cases o : c = 0
            · subst o
              exact absurd ⟨j, by omega, by omega, e⟩ h2
            · refine ⟨c - 1, by omega, ?_, ?_⟩
              · have a := qa (c - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega)] at a
                exact a.symm.trans e
              · rw [Nat.sub_add_cancel (by omega)]
                exact (qa c lt).symm.trans e'
    obtain ⟨c, lt, e, e'⟩ := under n n0 (Nat.le_refl _)
    have c0 := at_apart _ (by omega) (Nat.zero_le _) (e.trans ht.symm)
    subst c0
    refine ⟨n, Nat.le_refl _, at' (g i) (m - 1), ?_, ?_⟩
    · rw [e']
      exact diff
    · rw [ht]
      exact ⟨_, _, arm⟩

/-- At the place `s` the arm `a'` lies to the left and the arm `b'` to the right, seen from `x`
with `a` on its left and `b` on its right. -/
def Sides (J : V → V → Prop) (m : Nat) (a x b a' s b' : V) : Prop :=
  a' ≠ b' ∧ Arm J m s a' ∧ Arm J m s b' ∧ ((s = x ∧ a' = a ∧ b' = b) ∨
    (∃ n, Way J x a n b' s) ∨ ∃ n, Way J x b n a' s)

/-- The train heads to the right. -/
def Right (a x b : V) (t : Train (road J) m) : Prop := ∃ a' s b', Sides J m a x b a' s b' ∧
  ∃ i, i < m ∧ ((at' t (i + 1) = s ∧ at' t i = b') ∨ (at' t i = s ∧ at' t (i + 1) = a'))

theorem pair_of_two (two : ¬ Junction J m x) (ab : a ≠ b) (ac : a ≠ c) (ha : Arm J m x a)
    (hb : Arm J m x b) (hc : Arm J m x c) : b = c :=
  Classical.byContradiction fun bc => two ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩

theorem right_ahead (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (ab : a ≠ b)
    (ha : Arm J m x a) (hb : Arm J m x b) (two : ¬ Junction J m (at' t m)) (h : Ahead s t)
    (r : Right a x b s) : Right a x b t := by
  obtain ⟨hj, free, f⟩ := ahead_iff.1 h
  obtain ⟨a', y, b', R, i, lt, w⟩ := r
  by_cases l : i + 1 < m
  · refine ⟨a', y, b', R, i + 1, l, ?_⟩
    rw [f _ l, f _ lt]
    exact w
  have e : i = m - 1 := by omega
  subst e
  have tail := f (m - 1) (by omega)
  rw [Nat.sub_add_cancel pos] at tail w
  have arm : Arm J m (at' t m) (at' t (m - 1)) := ⟨_, _, body t m pos (Nat.le_refl _)⟩
  have diff : at' t (m - 1) ≠ at' s m := by
    by_cases o : m = 1
    · subst o
      exact free
    · have e := f (m - 2) (by omega)
      rw [show m - 2 + 1 = m - 1 by omega] at e
      rw [e]
      intro h
      have := at_apart _ (by omega) (Nat.le_refl _) h
      omega
  obtain ⟨ne, la, lb, place⟩ := R
  rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
  · -- the place `y` is left behind, take the next one
    have jy : J y b' := by
      have := at_joined s (show m - 1 < m by omega)
      rwa [Nat.sub_add_cancel pos, w1, w2] at this
    rw [w2] at tail
    rw [w1] at diff
    rw [tail] at arm two
    have behind : Arm J m b' y := by
      obtain ⟨_, _, p⟩ := la
      exact ((Way.one (T.symm jy)).trans p ne).cut pos (by omega)
    refine ⟨y, b', at' t (m - 1), ⟨diff.symm, behind, arm, ?_⟩, m - 1, by omega,
      .inl ⟨by rw [Nat.sub_add_cancel pos]; exact tail, rfl⟩⟩
    rcases place with ⟨rfl, rfl, rfl⟩ | ⟨n, p⟩ | ⟨n, p⟩
    · exact .inr (.inr ⟨_, .one jy⟩)
    · cases p with
      | one j => exact .inl ⟨rfl, rfl, (pair_of_two two ab diff.symm ha hb arm).symm⟩
      | @more n d _ _ p j e =>
        have far : Arm J m b' d := by
          obtain ⟨_, _, q⟩ := hb
          exact ((p.back T).trans q ab.symm).cut pos (by omega)
        have := pair_of_two two e diff.symm behind far arm
        subst this
        exact .inr (.inl ⟨_, p⟩)
    · exact .inr (.inr ⟨_, .more p jy ne.symm⟩)
  · rw [w1] at tail
    rw [w2] at diff
    rw [tail] at arm two
    have := pair_of_two two ne diff.symm la lb arm
    subst this
    exact ⟨a', y, _, ⟨ne, la, lb, place⟩, m - 1, by omega,
      .inl ⟨by rw [Nat.sub_add_cancel pos]; exact tail, rfl⟩⟩

theorem right_turned (T : Tree J) {t : Train (road J) m} (r : Right a x b t) :
    Right b x a (turned T t) := by
  obtain ⟨a', s, b', ⟨ne, la, lb, place⟩, i, lt, w⟩ := r
  refine ⟨b', s, a', ⟨ne.symm, lb, la, ?_⟩, m - (i + 1), by omega, ?_⟩
  · rcases place with ⟨h1, h2, h3⟩ | h | h
    · exact .inl ⟨h1, h3, h2⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rw [turned_at T _ (by omega), turned_at T _ (by omega),
      show m - (m - (i + 1) + 1) = i by omega, show m - (m - (i + 1)) = i + 1 by omega]
    exact w.symm

theorem right_kept (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (ab : a ≠ b)
    (ha : Arm J m x a) (hb : Arm J m x b)
    (none : ∀ u, Reach s u → ¬ Junction J m (at' u 0) ∧ ¬ Junction J m (at' u m))
    (p : Reach s t) (r : Right a x b s) : Right a x b t := by
  induction p with
  | stay => exact r
  | @step t u p h ih =>
    have far := none u (.step p h)
    rcases h with h | h
    · exact right_ahead T pos ab ha hb far.2 h ih
    · have q := right_ahead T pos ab.symm hb ha (by
        rw [turned_at T _ (Nat.le_refl _), Nat.sub_self]
        exact far.1) (turned_ahead T pos h) (right_turned T ih)
      have q := right_turned T q
      rwa [turned_twice] at q

theorem Reach.list {s t : Train (road J) m} (p : Reach s t) : ∃ (n : Nat)
    (g : Nat → Train (road J) m), g 0 = s ∧ g n = t ∧ (∀ i, i < n → Roll (g i) (g (i + 1))) ∧
      ∀ i, i ≤ n → Reach s (g i) := by
  induction p with
  | stay => exact ⟨0, fun _ => s, rfl, rfl, fun _ h => by omega, fun _ _ => .stay⟩
  | @step t u p h ih =>
    obtain ⟨n, g, g0, gn, r, a⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then g i else u, by simp [g0],
      if_neg (by omega), fun i lt => ?_,
      fun i le => ?_⟩
    · by_cases e : i = n
      · subst e
        simp only [Nat.le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [gn]
        exact h
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, if_true]
        exact r i (by omega)
    · by_cases e : i ≤ n
      · simp only [e, if_true]
        exact a i e
      · simp only [e, if_false]
        exact .step p h

theorem needed (T : Tree J) (pos : 1 ≤ m) (s : Train (road J) m) (p : Reach s (turned T s)) :
    ∃ t, Reach s t ∧ (Junction J m (at' t 0) ∨ Junction J m (at' t m)) := by
  apply Classical.byContradiction
  intro no
  have none : ∀ u, Reach s u → ¬ Junction J m (at' u 0) ∧ ¬ Junction J m (at' u m) :=
    fun u r => ⟨fun h => no ⟨u, r, .inl h⟩, fun h => no ⟨u, r, .inr h⟩⟩
  obtain ⟨n, g, g0, gn, r, all⟩ := p.list
  obtain ⟨j, le, b, ne, hb⟩ := passes T pos g n 0 _ (fun j h => by
    rw [Nat.zero_add]; exact r j h) rfl (by
      rw [Nat.zero_add, gn, turned_at T _ (by omega), g0, Nat.sub_zero])
  rw [Nat.zero_add] at ne hb
  have sq := all j le
  generalize g j = q at sq ne hb
  -- the train `q` and its turned twin can reach each other
  have twin : Reach q (turned T q) := (sq.back.trans p).trans (sq.turned T pos)
  have ha : Arm J m (at' q 0) (at' q 1) := by
    have := body (turned T q) m pos (Nat.le_refl _)
    rw [turned_at T q (Nat.le_refl _), turned_at T q (Nat.sub_le _ _), Nat.sub_self,
      show m - (m - 1) = 1 by omega] at this
    exact ⟨_, _, this⟩
  have first : Right (at' q 1) (at' q 0) b q :=
    ⟨_, _, _, ⟨ne.symm, ha, hb, .inl ⟨rfl, rfl, rfl⟩⟩, 0, by omega, .inr ⟨rfl, rfl⟩⟩
  have last := right_kept T pos ne.symm ha hb (fun u r => none u (sq.trans r)) twin first
  have e0 : at' (turned T q) m = at' q 0 := by
    rw [turned_at T q (Nat.le_refl _), Nat.sub_self]
  have e1 : at' (turned T q) (m - 1) = at' q 1 := by
    rw [turned_at T q (Nat.sub_le _ _), show m - (m - 1) = 1 by omega]
  have way : ∀ k, k < m → Way J (at' q 0) (at' q 1) (m - k) (at' (turned T q) (k + 1))
      (at' (turned T q) k) := fun k h => by
    have := body' (turned T q) h
    rwa [e0, e1] at this
  obtain ⟨a', y, b', ⟨ne', _, _, place⟩, i, lt, w⟩ := last
  have only : ∀ k, k ≤ m → at' (turned T q) k = y → (k = m ∧ y = at' q 0) ∨ k < m := by
    intro k le e
    by_cases h : k = m
    · subst h
      exact .inl ⟨rfl, e.symm.trans e0⟩
    · exact .inr (by omega)
  rcases place with ⟨rfl, rfl, rfl⟩ | ⟨n, p⟩ | ⟨n, p⟩
  · rcases w with ⟨w1, w2⟩ | ⟨w1, _⟩
    · have := at_apart _ (by omega) (Nat.le_refl _) (w1.trans e0.symm)
      have : i = m - 1 := by omega
      subst this
      exact ne (w2.symm.trans e1)
    · have := at_apart _ (by omega) (Nat.le_refl _) (w1.trans e0.symm)
      omega
  · rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · rcases only _ (by omega) w1 with h | h
      · exact T.noloop p h.2
      · have t := way _ h
        rw [w1] at t
        have := at_apart _ (by omega) (by omega) ((t.last_same T p).trans w2.symm)
        omega
    · have t := way i lt
      rw [w1] at t
      exact ne' (w2.symm.trans (t.last_same T p))
  · have side : ∀ k, k ≤ m → at' (turned T q) k ≠ y := by
      intro k le e
      rcases only k le e with h | h
      · exact T.noloop p h.2
      · have t := way k h
        rw [e] at t
        exact ne (p.first_same T t)
    rcases w with ⟨w1, _⟩ | ⟨w1, _⟩
    · exact side _ (by omega) w1
    · exact side _ (by omega) w1

end Turn

open Turn in
/-- **When a train can turn around.** A train of `m + 1` cars, at least two, stands on a track
without loops. Every two links at a junction are joined smoothly. The train can come to stand on
the same places with its engine at the other end if and only if it can bring one of its ends to a
junction with three arms of at least `m` links each. Each arm then holds all cars but the one on
the junction. -/
theorem turns_iff {V : Type} {J : V → V → Prop} (T : Tree J) (pos : 1 ≤ m)
    (look : Train (road J) m → P) (s : Train (road J) m) :
    (∃ k, (shunt (road J) m look).Play s k (turned T s)) ↔
      ∃ k t, (shunt (road J) m look).Play s k t ∧
        (Junction J m (t.car 0) ∨ Junction J m (t.car (Fin.last m))) := by
  have e0 : ∀ t : Train (road J) m, at' t 0 = t.car 0 := fun t => at_car t 0
  have e1 : ∀ t : Train (road J) m, at' t m = t.car (Fin.last m) := fun t => at_car t (Fin.last m)
  rw [← reach_iff]
  constructor
  · intro p
    obtain ⟨t, r, h⟩ := needed T pos s p
    obtain ⟨k, r⟩ := reach_iff.1 r
    rw [e0, e1] at h
    exact ⟨k, t, r, h⟩
  · rintro ⟨k, t, r, h⟩
    have r := reach_iff.2 ⟨k, r⟩
    rw [← e0, ← e1] at h
    exact (r.trans (enough T pos t h)).trans (r.back.turned T pos)

