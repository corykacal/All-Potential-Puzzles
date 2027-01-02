-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# The fewest slides in Eleven Bells are the length of a closed walk

Some keys are joined by links. A mute sits on one key. A score calls every key once per lap, always
in the same order. The score is played for `r` laps and the mute has to end where it began. Each
slide of the mute along one link costs one.

* Ordinary play: a call of a clear key leaves the mute alone. A call of the muted key first takes one
  slide, then the key is tapped.
* Early play: any number of slides is allowed before each tap. No slide follows the last tap.

A step from `u` to `v` of a walk in the graph of links is a descent if `v` is called before `u` in
the score.

* `ordinary_iff`: `r` laps can be played with exactly `m` slides if and only if some closed walk has
  `m` steps and exactly `r` descents.
* `early_iff`: the same for early play and closed walks with at least `r` descents.
* `ordinary_clock`, `early_clock`: so the fewest slides are the length of the shortest such walk.
* `ordinary_solvable`, `early_solvable`: with at least one link a minimum exists, and it is at most
  `2 * r`.
* `more_slides`: `r` laps need more than `r` slides in both games.
* `five_ring`: on a ring of five keys scored in ring order three laps cost six slides in ordinary
  play and five in early play.

The theorems hold for every finite simple graph, every score and every `r` from one on. `Links` is a
symmetric relation without loops. `Score` is a list of all keys, each once, given by the key at each
place and the place of each key. `Ordinary S G t x k m y` says that the calls number `t` to
`t + k - 1`, counted from zero over all laps, can be played with `m` slides if the mute is on `x`
before and on `y` after them. `Early` is the same for early play. `Walk S G x m d y` is a walk from
`x` to `y` with `m` steps and `d` descents. It may go back and forth. `Least p m` says that `p m`
holds and that `p` holds for nothing smaller.

Two programs that slide at different calls can belong to the same walk. Programs are not counted in
this file, and the boards of Eleven Bells are not in it. See research/puzzles/hand_resume.md.
-/

namespace BellClock

universe u

/-- A simple graph: which keys are one slide apart. -/
structure Links (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- An order of all keys. `key i` is called at place `i` of each lap and `pos` is the inverse. -/
structure Score (V : Type u) where
  size : Nat
  key : Nat → V
  pos : V → Nat
  pos_lt : ∀ v, pos v < size
  key_pos : ∀ v, key (pos v) = v
  pos_key : ∀ i, i < size → pos (key i) = i

/-- The key called at time `t`, lap after lap. -/
def Score.call {V : Type u} (S : Score V) (t : Nat) : V := S.key (t % S.size)

variable {V : Type u}

/-- Ordinary play of `k` calls from number `t` on. The mute moves only when its key is called, and
then by one link. -/
inductive Ordinary (S : Score V) (G : Links V) : Nat → V → Nat → Nat → V → Prop
  | stop (t : Nat) (x : V) : Ordinary S G t x 0 0 x
  | tap {t k m : Nat} {x y : V} : S.call t ≠ x → Ordinary S G (t + 1) x k m y →
      Ordinary S G t x (k + 1) m y
  | slide {t k m : Nat} {x z y : V} : S.call t = x → G.adj x z → Ordinary S G (t + 1) z k m y →
      Ordinary S G t x (k + 1) (m + 1) y

/-- Early play. The mute may slide whenever a call is still to come. A key is tapped when it is
clear. -/
inductive Early (S : Score V) (G : Links V) : Nat → V → Nat → Nat → V → Prop
  | stop (t : Nat) (x : V) : Early S G t x 0 0 x
  | tap {t k m : Nat} {x y : V} : S.call t ≠ x → Early S G (t + 1) x k m y →
      Early S G t x (k + 1) m y
  | slide {t k m : Nat} {x z y : V} : G.adj x z → Early S G t z (k + 1) m y →
      Early S G t x (k + 1) (m + 1) y

/-- One for a step to a key that is called earlier in the lap, zero otherwise. -/
def drop (S : Score V) (x y : V) : Nat := if S.pos y < S.pos x then 1 else 0

/-- A walk along links with `m` steps and `d` descents. -/
inductive Walk (S : Score V) (G : Links V) : V → Nat → Nat → V → Prop
  | stop (x : V) : Walk S G x 0 0 x
  | step {x z y : V} {m d : Nat} : G.adj x z → Walk S G z m d y →
      Walk S G x (m + 1) (drop S x z + d) y

/-- `m` satisfies `p` and nothing smaller does. -/
def Least (p : Nat → Prop) (m : Nat) : Prop := p m ∧ ∀ k, p k → m ≤ k

variable {S : Score V} {G : Links V} {x y z w : V} {t k m d q r : Nat}

/-! ### Walks -/

theorem Walk.append (h : Walk S G x m d y) {m' d' : Nat} (g : Walk S G y m' d' z) :
    Walk S G x (m + m') (d + d') z := by
  induction h with
  | stop _ => simpa using g
  | step a _ ih =>
    have := Walk.step a (ih g)
    rwa [← Nat.add_assoc, Nat.add_right_comm] at this

/-- Cut a walk at a descent. -/
theorem Walk.cut (h : Walk S G x m d y) : 1 ≤ d → ∃ u v a b i j, Walk S G x a i u ∧ G.adj u v ∧
    S.pos v < S.pos u ∧ Walk S G v b j y ∧ a + b + 1 = m ∧ i + j + 1 = d := by
  induction h with
  | stop _ => intro h; omega
  | @step x z y m d a W ih =>
    intro h
    by_cases q : S.pos z < S.pos x
    · exact ⟨x, z, 0, m, 0, d, .stop x, a, q, W, by omega, by simp [drop, q]; omega⟩
    · have e : drop S x z = 0 := by simp [drop, q]
      obtain ⟨u, v, a', b, i, j, A, l, p, B, e1, e2⟩ := ih (by omega)
      exact ⟨u, v, _, b, _, j, .step a A, l, p, B, by omega, by omega⟩

theorem Walk.descents (h : Walk S G x m d y) : d ≤ m := by
  induction h with
  | stop _ => exact Nat.le_refl _
  | @step x z y m d _ _ ih => unfold drop; split <;> omega

/-- If all steps are descents the walk ends earlier in the score. -/
theorem Walk.all_down (h : Walk S G x m d y) : d = m → S.pos y + m ≤ S.pos x := by
  induction h with
  | stop _ => intro _; exact Nat.le_refl _
  | @step x z y m d _ W ih =>
    intro e
    have := W.descents
    unfold drop at e
    split at e
    · have := ih (by omega); omega
    · omega

theorem pos_ne (a : G.adj x y) : S.pos x ≠ S.pos y := by
  intro e
  have : x = y := by rw [← S.key_pos x, e, S.key_pos]
  exact G.irrefl x (by rw [← this] at a; exact a)

/-! ### Calls -/

/-- The next call of `x` from time `t` on comes in lap `q`. -/
def Due (S : Score V) (t : Nat) (x : V) (q : Nat) : Prop :=
  t ≤ q * S.size + S.pos x ∧ q * S.size + S.pos x < t + S.size

theorem call_at (S : Score V) (q : Nat) (x : V) : S.call (q * S.size + S.pos x) = x := by
  unfold Score.call
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (S.pos_lt x), S.key_pos]

theorem lap_le {a b : Nat} (S : Score V) (x : V) (h : a * S.size ≤ b * S.size + S.pos x) :
    a ≤ b := by
  refine Nat.le_of_not_lt fun lt => ?_
  have e := Nat.mul_le_mul_right S.size (show b + 1 ≤ a by omega)
  have := S.pos_lt x
  rw [Nat.add_mul] at e
  omega

theorem due_call (h : Due S t x q) : S.call t = x ↔ t = q * S.size + S.pos x := by
  constructor
  · intro e
    have pos := S.pos_lt x
    have m : t % S.size = S.pos x := by
      rw [← e]; exact (S.pos_key _ (Nat.mod_lt _ (by omega))).symm
    have dm := Nat.div_add_mod t S.size
    rw [m, Nat.mul_comm] at dm
    obtain ⟨a, b⟩ := h
    have l1 : t / S.size ≤ q := lap_le S x (by omega)
    have l2 : q ≤ t / S.size := by
      refine Nat.le_of_not_lt fun lt => ?_
      have e := Nat.mul_le_mul_right S.size (show t / S.size + 1 ≤ q by omega)
      rw [Nat.add_mul] at e
      omega
    rw [← Nat.le_antisymm l1 l2]
    exact dm.symm
  · intro e; rw [e]; exact call_at S q x

theorem due_start (S : Score V) (x : V) : Due S 0 x 0 := by
  have := S.pos_lt x
  constructor <;> simp <;> omega

/-- The next deadline after a slide at the last possible moment. -/
theorem due_slide (a : G.adj x z) :
    Due S (q * S.size + S.pos x + 1) z (q + drop S x z) := by
  have n := pos_ne (S := S) a
  have := S.pos_lt x
  have := S.pos_lt z
  unfold Due drop
  split
  · rw [Nat.add_mul]; omega
  · rw [Nat.add_zero q]; omega

/-! ### From programs to walks -/

theorem Ordinary.walk (h : Ordinary S G t x k m y) : ∀ {q}, Due S t x q →
    ∃ d, Walk S G x m d y ∧ Due S (t + k) y (q + d) := by
  induction h with
  | stop t x => exact fun D => ⟨0, .stop x, D⟩
  | @tap t k m x y ne _ ih =>
    intro q D
    have : t ≠ q * S.size + S.pos x := fun e => ne ((due_call D).2 e)
    obtain ⟨d, W, E⟩ := ih (q := q) ⟨by have := D.1; omega, by have := D.2; omega⟩
    exact ⟨d, W, by rwa [Nat.add_right_comm] at E⟩
  | @slide t k m x z y e a _ ih =>
    intro q D
    have := (due_call D).1 e
    subst this
    obtain ⟨d, W, E⟩ := ih (due_slide a)
    exact ⟨_, .step a W, by rwa [Nat.add_right_comm, Nat.add_assoc q] at E⟩

theorem Early.walk (h : Early S G t x k m y) : ∀ {q}, t ≤ q * S.size + S.pos x →
    ∃ d, Walk S G x m d y ∧ t + k ≤ (q + d) * S.size + S.pos y := by
  induction h with
  | stop t x => exact fun D => ⟨0, .stop x, D⟩
  | @tap t k m x y ne _ ih =>
    intro q D
    have : t ≠ q * S.size + S.pos x := fun e => ne (by rw [e]; exact call_at S q x)
    obtain ⟨d, W, E⟩ := ih (q := q) (by omega)
    exact ⟨d, W, by omega⟩
  | @slide t k m x z y a _ ih =>
    intro q D
    have D' : t ≤ (q + drop S x z) * S.size + S.pos z := by
      have := S.pos_lt x
      unfold drop
      split
      · rw [Nat.add_mul]; omega
      · rw [Nat.add_zero q]; omega
    obtain ⟨d, W, E⟩ := ih D'
    exact ⟨_, .step a W, by rwa [Nat.add_assoc q] at E⟩

/-! ### From walks to programs -/

/-- Play on without a slide as long as the muted key is not called. -/
theorem wait {T : Nat} (hi : T ≤ q * S.size + S.pos x) (h : Ordinary S G T x k m y) :
    ∀ n t, t + n = T → Due S t x q → Ordinary S G t x (n + k) m y
  | 0, t, e, _ => by simp at e; subst e; simpa using h
  | n + 1, t, e, D => by
      have ne : S.call t ≠ x := fun c => by have := (due_call D).1 c; omega
      have := wait hi h n (t + 1) (by omega) ⟨by omega, by have := D.2; omega⟩
      rw [Nat.add_right_comm]
      exact .tap ne this

/-- A walk followed by a descent, played with every slide at the last moment. It ends with a full
lap. -/
theorem Walk.play (h : Walk S G x m d w) (a : G.adj w y) (down : S.pos y < S.pos w) :
    ∀ {t q}, Due S t x q → ∃ k, t + k = (q + d + 1) * S.size ∧ Ordinary S G t x k (m + 1) y := by
  induction h with
  | stop x =>
    intro t q D
    have D' : Due S (q * S.size + S.pos x + 1) y (q + 1) := by
      have := due_slide (S := S) (q := q) a
      rwa [drop, if_pos down] at this
    have px := S.pos_lt x
    have e : (q + 1) * S.size = q * S.size + S.size := by rw [Nat.add_mul]; omega
    have A := wait (G := G) (k := 0) (m := 0) (T := (q + 1) * S.size) (Nat.le_add_right _ _) (.stop _ y)
      (S.size - S.pos x - 1) _ (by omega) D'
    have B := wait (Nat.le_refl _) (.slide (call_at S q x) a A) (q * S.size + S.pos x - t) t
      (by have := D.1; omega) D
    exact ⟨_, by have := D.1; simp only [Nat.add_zero]; omega, B⟩
  | @step x z w m d b _ ih =>
    intro t q D
    obtain ⟨k, e, P⟩ := ih a down (due_slide b)
    have B := wait (Nat.le_refl _) (.slide (call_at S q x) b P) (q * S.size + S.pos x - t) t
      (by have := D.1; omega) D
    exact ⟨_, by have := D.1; rw [← Nat.add_assoc q]; omega, B⟩

/-- A closed walk with a descent, started just after this descent, is played in full laps. -/
theorem closed_play (h : Walk S G x m r x) (pos : 1 ≤ r) :
    ∃ y, Ordinary S G 0 y (r * S.size) m y := by
  obtain ⟨u, v, a, b, i, j, A, l, down, B, e1, e2⟩ := h.cut pos
  obtain ⟨k, e, P⟩ := (B.append A).play l down (due_start S v)
  have e3 : 0 + (j + i) + 1 = r := by omega
  have e4 : b + a + 1 = m := by omega
  rw [e3, Nat.zero_add] at e
  rw [e4, e] at P
  exact ⟨v, P⟩

/-- Cut a program between two calls. -/
theorem Ordinary.split : ∀ {a b t m : Nat} {x y : V}, Ordinary S G t x (a + b) m y →
    ∃ z m1 m2, Ordinary S G t x a m1 z ∧ Ordinary S G (t + a) z b m2 y ∧ m1 + m2 = m := by
  intro a
  induction a with
  | zero => intro b t m x y h; exact ⟨x, 0, m, .stop t x, by simpa using h, by omega⟩
  | succ a ih =>
    intro b t m x y h
    rw [Nat.add_right_comm] at h
    cases h with
    | tap ne h =>
      obtain ⟨z, m1, m2, A, B, e⟩ := ih h
      exact ⟨z, m1, m2, .tap ne A, by rwa [Nat.add_right_comm] at B, e⟩
    | slide e l h =>
      obtain ⟨z, m1, m2, A, B, e'⟩ := ih h
      exact ⟨z, m1 + 1, m2, .slide e l A, by rwa [Nat.add_right_comm] at B, by omega⟩

/-- Every ordinary program is an early one. -/
theorem Ordinary.early (h : Ordinary S G t x k m y) : Early S G t x k m y := by
  induction h with
  | stop t x => exact .stop t x
  | tap ne _ ih => exact .tap ne ih
  | @slide t k m x z y e a _ ih =>
    refine .slide a (.tap ?_ ih)
    rw [e]
    intro q
    exact G.irrefl x (by rw [← q] at a; exact a)

/-- All slides of a walk just before one call. -/
theorem Walk.rush (h : Walk S G x m d y) {m' : Nat} (g : Early S G t y (k + 1) m' z) :
    Early S G t x (k + 1) (m + m') z := by
  induction h with
  | stop _ => simpa using g
  | step a _ ih => rw [Nat.add_right_comm]; exact .slide a (ih g)

/-! ### The clock rule -/

/-- **Ordinary play.** `r` laps can be played with `m` slides, the mute ending where it began, if and
only if there is a closed walk with `m` steps and exactly `r` descents. -/
theorem ordinary_iff (S : Score V) (G : Links V) (pos : 1 ≤ r) (m : Nat) :
    (∃ x, Ordinary S G 0 x (r * S.size) m x) ↔ ∃ x, Walk S G x m r x := by
  constructor
  · rintro ⟨x, P⟩
    obtain ⟨d, W, D⟩ := P.walk (due_start S x)
    rw [Nat.zero_add, Nat.zero_add] at D
    have a : r ≤ d := lap_le S x D.1
    have b : d ≤ r := by
      refine Nat.le_of_not_lt fun lt => ?_
      have e := Nat.mul_le_mul_right S.size (show r + 1 ≤ d by omega)
      have := D.2
      rw [Nat.add_mul] at e
      omega
    rw [Nat.le_antisymm a b]
    exact ⟨x, W⟩
  · rintro ⟨x, W⟩
    exact closed_play W pos

/-- **Early play.** `r` laps can be played with `m` slides, the mute ending where it began, if and
only if there is a closed walk with `m` steps and at least `r` descents. -/
theorem early_iff (S : Score V) (G : Links V) (pos : 1 ≤ r) (m : Nat) :
    (∃ x, Early S G 0 x (r * S.size) m x) ↔ ∃ x d, r ≤ d ∧ Walk S G x m d x := by
  constructor
  · rintro ⟨x, P⟩
    obtain ⟨d, W, D⟩ := P.walk (q := 0) (Nat.zero_le _)
    rw [Nat.zero_add, Nat.zero_add] at D
    exact ⟨x, d, lap_le S x D, W⟩
  · rintro ⟨x, d, le, W⟩
    obtain ⟨y, P⟩ := closed_play W (by omega)
    have e : d * S.size = r * S.size + (d - r) * S.size := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [e] at P
    obtain ⟨z, m1, m2, A, B, e'⟩ := P.split
    obtain ⟨q, D⟩ : ∃ q, Due S (0 + r * S.size) z q := by
      obtain ⟨d, _, D⟩ := A.walk (due_start S y)
      exact ⟨_, D⟩
    obtain ⟨_, W2, _⟩ := B.walk D
    have big : 1 ≤ r * S.size := Nat.mul_pos pos (by have := S.pos_lt x; omega)
    obtain ⟨k, hk⟩ : ∃ k, r * S.size = k + 1 := ⟨r * S.size - 1, by omega⟩
    have E := A.early
    rw [hk] at E ⊢
    exact ⟨z, by have := W2.rush E; rwa [show m2 + m1 = m by omega] at this⟩

/-- **The clock rule.** The fewest slides for `r` laps of ordinary play are the length of the
shortest closed walk with exactly `r` descents. -/
theorem ordinary_clock (S : Score V) (G : Links V) (pos : 1 ≤ r) (m : Nat) :
    Least (fun m => ∃ x, Ordinary S G 0 x (r * S.size) m x) m ↔
      Least (fun m => ∃ x, Walk S G x m r x) m := by
  simp only [Least, ordinary_iff S G pos]

/-- The fewest slides for `r` laps of early play are the length of the shortest closed walk with at
least `r` descents. -/
theorem early_clock (S : Score V) (G : Links V) (pos : 1 ≤ r) (m : Nat) :
    Least (fun m => ∃ x, Early S G 0 x (r * S.size) m x) m ↔
      Least (fun m => ∃ x d, r ≤ d ∧ Walk S G x m d x) m := by
  simp only [Least, early_iff S G pos]

/-! ### Bounds -/

theorem least_exists {p : Nat → Prop} : ∀ n, p n → ∃ m, m ≤ n ∧ Least p m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases q : ∃ k, k < n ∧ p k
    · obtain ⟨k, lt, pk⟩ := q
      obtain ⟨m, le, l⟩ := ih k lt pk
      exact ⟨m, by omega, l⟩
    · exact ⟨n, Nat.le_refl _, h, fun k pk => Nat.le_of_not_lt fun lt => q ⟨k, lt, pk⟩⟩

/-- There and back along one link, `r` times, has `r` descents. -/
theorem shuttle (a : G.adj x y) : ∀ r, Walk S G x (2 * r) r x
  | 0 => .stop x
  | r + 1 => by
      have n := pos_ne (S := S) a
      have h := Walk.step a (.step (G.symm a) (shuttle a r))
      have e : drop S x y + (drop S y x + r) = r + 1 := by
        unfold drop; split <;> split <;> omega
      rwa [e] at h

/-- With a link every number of laps can be played, with at most two slides per lap. -/
theorem ordinary_solvable (S : Score V) (a : G.adj x y) (pos : 1 ≤ r) :
    ∃ m, m ≤ 2 * r ∧ Least (fun m => ∃ x, Ordinary S G 0 x (r * S.size) m x) m :=
  least_exists _ ((ordinary_iff S G pos _).2 ⟨x, shuttle a r⟩)

/-- The same for early play. -/
theorem early_solvable (S : Score V) (a : G.adj x y) (pos : 1 ≤ r) :
    ∃ m, m ≤ 2 * r ∧ Least (fun m => ∃ x, Early S G 0 x (r * S.size) m x) m :=
  least_exists _ ((early_iff S G pos _).2 ⟨x, r, Nat.le_refl _, shuttle a r⟩)

/-- `r` laps need more than `r` slides in both games. -/
theorem more_slides (pos : 1 ≤ r)
    (h : Ordinary S G 0 x (r * S.size) m x ∨ Early S G 0 x (r * S.size) m x) : r < m := by
  have h := h.elim (·.early) id
  obtain ⟨z, d, le, W⟩ := (early_iff S G pos m).1 ⟨x, h⟩
  have a := W.descents
  by_cases e : d = m
  · have := W.all_down e; omega
  · omega

/-! ### Examples -/

/-- Ends and numbers of descents of all walks with `m` steps from `x`, where `near` lists the
neighbors. -/
def ends (S : Score V) (near : V → List V) : Nat → V → List (V × Nat)
  | 0, x => [(x, 0)]
  | m + 1, x => (near x).bind fun z => (ends S near m z).map fun e => (e.1, drop S x z + e.2)

theorem Walk.ends {near : V → List V} (all : ∀ x z, G.adj x z → z ∈ near x)
    (h : Walk S G x m d y) : (y, d) ∈ BellClock.ends S near m x := by
  induction h with
  | stop _ => simp [BellClock.ends]
  | @step x z y m d a _ ih =>
    exact List.mem_bind.2 ⟨z, all x z a, List.mem_map.2 ⟨(y, d), ih, rfl⟩⟩

/-- Five keys in a ring. -/
def ring : Links (Fin 5) where
  adj x y := y.val = (x.val + 1) % 5 ∨ x.val = (y.val + 1) % 5
  symm := Or.symm
  irrefl := by decide

instance (x y : Fin 5) : Decidable (ring.adj x y) := inferInstanceAs (Decidable (_ ∨ _))

/-- The keys of the ring in ring order. -/
def around : Score (Fin 5) where
  size := 5
  key i := if h : i < 5 then ⟨i, h⟩ else 0
  pos v := v.val
  pos_lt := by decide
  key_pos := by decide
  pos_key := by decide

/-- Early play can be cheaper. On this ring three laps take six slides in ordinary play and five in
early play. -/
theorem five_ring : Least (fun m => ∃ x, Ordinary around ring 0 x (3 * 5) m x) 6 ∧
    Least (fun m => ∃ x, Early around ring 0 x (3 * 5) m x) 5 := by
  have all : ∀ x z, ring.adj x z → z ∈ [x + 1, x + 4] := by decide
  constructor
  · refine (ordinary_clock around ring (by decide) 6).2 ⟨⟨0, shuttle (y := 1) (by decide) 3⟩, ?_⟩
    rintro m ⟨x, W⟩
    have e := W.ends (near := fun x => [x + 1, x + 4]) all
    have no : ∀ m, m < 6 → ∀ x, (x, 3) ∉ ends around (fun x => [x + 1, x + 4]) m x := by decide
    exact Nat.le_of_not_lt fun lt => no m lt x e
  · refine (early_clock around ring (by decide) 5).2 ⟨⟨0, 4, by decide, ?_⟩, ?_⟩
    · exact .step (z := 4) (by decide) (.step (z := 3) (by decide) (.step (z := 2) (by decide)
        (.step (z := 1) (by decide) (.step (z := 0) (by decide) (.stop _)))))
    · rintro m ⟨x, d, le, W⟩
      have e := W.ends (near := fun x => [x + 1, x + 4]) all
      have no : ∀ m, m < 5 → ∀ x, ∀ e ∈ ends around (fun x => [x + 1, x + 4]) m x,
          ¬ (e.1 = x ∧ 3 ≤ e.2) := by decide
      exact Nat.le_of_not_lt fun lt => no m lt x _ e ⟨rfl, le⟩

end BellClock
