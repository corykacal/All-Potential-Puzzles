import StandIn
/-!
Parts on branched tracks are never needed.

A machine has finitely many parts. Each part moves along the edges of its own graph, and every
condition concerns one part or two parts. This file replaces each part by a row of straight bars,
one bar for each vertex and each edge of its graph. No bar has more than four places.
-/
namespace Tracks

variable {W : Type} {N : Nat}

/-! ### A row of bars for a graph without triangles -/

/-- The elements of `W` are numbered 0, 1, ..., N-1. -/
structure Numbering (W : Type) (N : Nat) where
  num : W → Nat
  lt : ∀ w, num w < N
  inj : ∀ {v w}, num v = num w → v = w
  onto : ∀ k, k < N → ∃ w, num w = k

/-- No three vertices are joined in a triangle. -/
def Graph.NoTriangle (H : Graph W) : Prop :=
  ∀ u v w, H.near u v → H.near v w → H.near u w → False

namespace Row

variable (H : Graph W) (n : Numbering W N)

/-- The place at which a bar is in. The last bar has one place less. -/
def top (v : W) : Nat := if n.num v + 1 = N then 2 else 3

theorem top_cases (v : W) : (n.num v + 1 = N ∧ top n v = 2) ∨ (n.num v + 1 ≠ N ∧ top n v = 3) := by
  unfold top
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by assumption, rfl⟩

/-- The rules of the row. The places below the top are S = 0, L = 1 and R = 2. The first bar has
only R and the second has no S. A bar at R forbids L on the next bar and S on the one after it.
Two bars are in together only when their vertices are joined. -/
structure Ok (q : W → Nat) : Prop where
  low : ∀ v, q v ≤ top n v
  start : ∀ v, 2 ≤ q v + n.num v
  one : ∀ v w, n.num w = n.num v + 1 → q v = 2 → q w ≠ 1
  two : ∀ v w, n.num w = n.num v + 2 → q v = 2 → q w ≠ 0
  post : ∀ v w, v ≠ w → q v = top n v → q w = top n w → H.near v w

/-- Bar `i` moves by one place. -/
def Turn (i : W) (p q : W → Nat) : Prop := (q i = p i + 1 ∨ p i = q i + 1) ∧ ∀ j, j ≠ i → q j = p j

theorem Turn.symm {i : W} {p q : W → Nat} (h : Turn i p q) : Turn i q p :=
  ⟨h.1.symm, fun j k => (h.2 j k).symm⟩

theorem Turn.ne {i : W} {p q : W → Nat} (h : Turn i p q) : p ≠ q := fun e => by
  have := h.1
  rw [e] at this
  omega

def table : Table (W → Nat) where
  ok := Ok H n
  step p q := ∃ i, Turn i p q
  square p q r s := ∃ i j, i ≠ j ∧ Turn i p q ∧ Turn j q r ∧ Turn j p s ∧ Turn i s r
  sym := fun ⟨i, h⟩ => ⟨i, h.symm⟩
  irr := fun ⟨_, h⟩ => h.ne rfl
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

variable {H n}

/-- Before the first bar that is in, every bar is at R. -/
theorem before {q : W → Nat} (h : Ok H n q) (k : Nat) (off : ∀ w, n.num w < k → q w ≠ top n w) :
    ∀ m v, n.num v = m → m < k → q v = 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro v e lt
    have a := h.low v
    have b := h.start v
    have c := off v (by omega)
    have t := top_cases n v
    have l := n.lt v
    by_cases h1 : 1 ≤ m
    · obtain ⟨u, hu⟩ := n.onto (m - 1) (by omega)
      have d := h.one u v (by omega) (ih (m-1) (by omega) u hu (by omega))
      by_cases h2 : 2 ≤ m
      · obtain ⟨u', hu'⟩ := n.onto (m - 2) (by omega)
        have d' := h.two u' v (by omega) (ih (m-2) (by omega) u' hu' (by omega))
        omega
      · omega
    · omega

/-- Some bar is in. -/
theorem some_in {q : W → Nat} (pos : 0 < N) (h : Ok H n q) : ∃ v, q v = top n v := by
  apply Classical.byContradiction
  intro none
  obtain ⟨v, hv⟩ := n.onto (N-1) (by omega)
  have a := before h N (fun w _ e => none ⟨w, e⟩) _ v rfl (n.lt v)
  have t := top_cases n v
  exact none ⟨v, by omega⟩

/-- Two neighbors at R need a bar that is in after them. -/
theorem run {q : W → Nat} (h : Ok H n q) {b c : W} (e : n.num c = n.num b + 1) (hb : q b = 2)
    (hc : q c = 2) (off : ∀ w, n.num b < n.num w → q w ≠ top n w) : False := by
  have all : ∀ m v, n.num v = m → n.num b ≤ m → q v = 2 := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro v e' le
      by_cases h1 : m = n.num b
      · rw [n.inj (e'.trans h1)]; exact hb
      by_cases h2 : m = n.num c
      · rw [n.inj (e'.trans h2)]; exact hc
      obtain ⟨u, hu⟩ := n.onto (m - 1) (by have := n.lt v; omega)
      obtain ⟨u', hu'⟩ := n.onto (m - 2) (by have := n.lt v; omega)
      have d := h.one u v (by omega) (ih (m-1) (by omega) u hu (by omega))
      have d' := h.two u' v (by omega) (ih (m-2) (by omega) u' hu' (by omega))
      have a := h.low v
      have c := off v (by omega)
      have t := top_cases n v
      omega
  have l := n.lt c
  obtain ⟨v, hv⟩ := n.onto (N-1) (by omega)
  have a := all _ v rfl (by omega)
  have c := off v (by omega)
  have t := top_cases n v
  omega

open Classical in
/-- Bar `i` is set to `a`. -/
noncomputable def put (q : W → Nat) (i : W) (a : Nat) : W → Nat := fun j => if j = i then a else q j

theorem put_same (q : W → Nat) (i : W) (a : Nat) : put q i a i = a := if_pos rfl

theorem put_other (q : W → Nat) {i j : W} (a : Nat) (h : j ≠ i) : put q i a j = q j := if_neg h

theorem put_self (q : W → Nat) (i : W) : put q i (q i) = q := by
  funext j
  by_cases h : j = i
  · rw [h, put_same]
  · rw [put_other q _ h]

theorem put_turn {q : W → Nat} {i : W} {a : Nat} (h : a = q i + 1 ∨ q i = a + 1) :
    Turn i q (put q i a) :=
  ⟨by rw [put_same]; exact h, fun _ k => put_other q a k⟩

/-- **Pushing bar after bar.** In the set `S` every bar can be pushed to its place in `t` as soon
as all bars before it are there, by at most one step, and while the bars before it are there it
never steps between two other places. Then `S` is simple. -/
theorem simple_of_target {S : (W → Nat) → Prop} {t : W → Nat} (ht : S t)
    (push : ∀ q i, S q → (∀ j, n.num j < n.num i → q j = t j) →
      S (put q i (t i)) ∧ (q i = t i ∨ q i = t i + 1 ∨ t i = q i + 1))
    (star : ∀ q q' i, S q → S q' → (∀ j, n.num j < n.num i → q j = t j) → Turn i q q' →
      q i = t i ∨ q' i = t i) : Simple (table H n) S := by
  have all : ∀ k m, m + k = N →
      Simple (table H n) fun q => S q ∧ ∀ j, n.num j < m → q j = t j := by
    intro k
    induction k with
    | zero =>
      intro m e
      exact .point (t := t) ⟨ht, fun _ _ => rfl⟩ fun q h => funext fun j =>
        h.2 j (by have := n.lt j; omega)
    | succ k ih =>
      intro m e
      obtain ⟨i, hi⟩ := n.onto m (by omega)
      have rest := ih (m+1) (by omega)
      refine Simple.push rest (fun q h => ⟨h.1, fun j l => h.2 j (by omega)⟩)
        (fun q => put q i (t i)) ?_ ?_ ?_
      · intro q h
        refine ⟨(push q i h.1 fun j l => h.2 j (by omega)).1, fun j l => ?_⟩
        show put q i (t i) j = t j
        by_cases c : j = i
        · rw [c, put_same]
        · rw [put_other q _ c]
          exact h.2 j (by have : n.num j ≠ n.num i := fun z => c (n.inj z); omega)
      · intro q h
        rcases (push q i h.1 fun j l => h.2 j (by omega)).2 with c | c
        · exact .inl (by show put q i (t i) = q; rw [← c, put_self])
        · exact .inr ⟨i, put_turn (by omega)⟩
      · rintro x y hx hy ⟨b, m'⟩
        by_cases c : b = i
        · subst c
          refine .inl ⟨?_, ?_⟩
          · show put x b (t b) = put y b (t b)
            funext j
            by_cases c : j = b
            · rw [c, put_same, put_same]
            · rw [put_other _ _ c, put_other _ _ c, m'.2 j c]
          · rcases star x y b hx.1 hy.1 (fun j l => hx.2 j (by omega)) m' with c | c
            · exact .inl (by show put x b (t b) = x; rw [← c, put_self])
            · exact .inr (by show put y b (t b) = y; rw [← c, put_self])
        · have c' : i ≠ b := fun z => c z.symm
          have same : y i = x i := m'.2 i c'
          rcases (push x i hx.1 fun j l => hx.2 j (by omega)).2 with d | d
          · refine .inr (.inl ⟨?_, ?_⟩)
            · show put x i (t i) = x
              rw [← d, put_self]
            · show put y i (t i) = y
              rw [← d, ← same, put_self]
          · refine .inr (.inr ⟨b, i, c, m', put_turn (by omega), put_turn (by omega), ?_, ?_⟩)
            · show put y i (t i) b = put x i (t i) b + 1 ∨ put x i (t i) b = put y i (t i) b + 1
              rw [put_other _ _ c, put_other _ _ c]; exact m'.1
            · intro j k
              show put y i (t i) j = put x i (t i) j
              by_cases c : j = i
              · rw [c, put_same, put_same]
              · rw [put_other _ _ c, put_other _ _ c, m'.2 j k]
  exact (all N 0 (by omega)).congr fun q => ⟨fun h => h.1, fun h => ⟨h, fun _ l => by omega⟩⟩

/-! ### The poses with given bars in -/

/-- A bar that is out may go to L when the bar before it is not at R. -/
theorem push_one {q : W → Nat} (h : Ok H n q) {i : W} (pos : 1 ≤ n.num i)
    (prev : ∀ x, n.num i = n.num x + 1 → q x ≠ 2) : Ok H n (put q i 1) where
  low v := by
    by_cases c : v = i
    · rw [c, put_same]; have := top_cases n i; omega
    · rw [put_other _ _ c]; exact h.low v
  start v := by
    by_cases c : v = i
    · rw [c, put_same]; omega
    · rw [put_other _ _ c]; exact h.start v
  one v w e := by
    by_cases c : v = i
    · rw [c, put_same]; intro z; omega
    · rw [put_other _ _ c]
      by_cases d : w = i
      · intro z; exact absurd z (prev v (d ▸ e))
      · rw [put_other _ _ d]; exact h.one v w e
  two v w e := by
    by_cases c : v = i
    · rw [c, put_same]; intro z; omega
    · rw [put_other _ _ c]
      by_cases d : w = i
      · rw [d, put_same]; intro _ z; omega
      · rw [put_other _ _ d]; exact h.two v w e
  post v w ne := by
    by_cases c : v = i
    · rw [c, put_same]; intro z; have := top_cases n i; omega
    · rw [put_other _ _ c]
      by_cases d : w = i
      · rw [d, put_same]; intro _ z; have := top_cases n i; omega
      · rw [put_other _ _ d]; exact h.post v w ne

/-- A bar just below its top can go in when its vertex is joined to all that are in. -/
theorem put_top {q : W → Nat} (h : Ok H n q) {i : W}
    (near : ∀ v, v ≠ i → q v = top n v → H.near v i) : Ok H n (put q i (top n i)) where
  low v := by
    by_cases c : v = i
    · rw [c, put_same]; exact Nat.le_refl _
    · rw [put_other _ _ c]; exact h.low v
  start v := by
    by_cases c : v = i
    · rw [c, put_same]; have := top_cases n i; omega
    · rw [put_other _ _ c]; exact h.start v
  one v w e := by
    by_cases c : v = i
    · rw [c, put_same]; intro z; have := top_cases n i; have := n.lt w; rw [c] at e; omega
    · rw [put_other _ _ c]
      by_cases d : w = i
      · rw [d, put_same]; intro _ z; have := top_cases n i; omega
      · rw [put_other _ _ d]; exact h.one v w e
  two v w e := by
    by_cases c : v = i
    · rw [c, put_same]; intro z; have := top_cases n i; have := n.lt w; rw [c] at e; omega
    · rw [put_other _ _ c]
      by_cases d : w = i
      · rw [d, put_same]; intro _ z; have := top_cases n i; omega
      · rw [put_other _ _ d]; exact h.two v w e
  post v w ne := by
    by_cases c : v = i
    · have d : w ≠ i := fun z => ne (c.trans z.symm)
      rw [put_other _ _ d, c]
      intro _ z; exact H.near_symm (near w d z)
    · rw [put_other _ _ c]
      by_cases d : w = i
      · rw [d]; intro z _; exact near v c z
      · rw [put_other _ _ d]; exact h.post v w ne

open Classical in
/-- The pose to which all poses with the bars `Y` in are pushed. Bar `f` is the first that is in.
The bars before it are at R and the other bars that are out are at L. -/
noncomputable def calm (n : Numbering W N) (Y : W → Prop) (f v : W) : Nat :=
  if Y v then top n v else if n.num v < n.num f then 2 else 1

theorem calm_cases (Y : W → Prop) (f v : W) : (Y v ∧ calm n Y f v = top n v) ∨
    (¬ Y v ∧ n.num v < n.num f ∧ calm n Y f v = 2) ∨
    (¬ Y v ∧ n.num f ≤ n.num v ∧ calm n Y f v = 1) := by
  unfold calm
  by_cases h : Y v
  · exact .inl ⟨h, if_pos h⟩
  · by_cases k : n.num v < n.num f
    · exact .inr (.inl ⟨h, k, by rw [if_neg h, if_pos k]⟩)
    · exact .inr (.inr ⟨h, by omega, by rw [if_neg h, if_neg k]⟩)

/-- **The silent poses.** The poses in which exactly the bars `Y` are in form a simple set. -/
theorem fiber_simple {Y : W → Prop} {f : W} (hf : Y f) (first : ∀ v, Y v → n.num f ≤ n.num v)
    (clique : ∀ v w, v ≠ w → Y v → Y w → H.near v w) :
    Simple (table H n) fun q => Ok H n q ∧ ∀ v, q v = top n v ↔ Y v := by
  have after : ∀ v, ¬ Y v → n.num f ≤ n.num v → n.num f < n.num v := fun v h k => by
    have : n.num f ≠ n.num v := fun e => h (n.inj e ▸ hf)
    omega
  have lf := n.lt f
  have on : ∀ v, calm n Y f v = top n v ↔ Y v := by
    intro v
    have t := top_cases n v
    rcases calm_cases (n := n) Y f v with c | c | c
    · exact ⟨fun _ => c.1, fun _ => c.2⟩
    · exact ⟨fun z => by omega, fun z => absurd z c.1⟩
    · exact ⟨fun z => by omega, fun z => absurd z c.1⟩
  refine simple_of_target (t := calm n Y f) ⟨⟨?_, ?_, ?_, ?_, ?_⟩, on⟩ ?_ ?_
  · intro v
    have t := top_cases n v
    have c := calm_cases (n := n) Y f v
    omega
  · intro v
    have t := top_cases n v
    rcases calm_cases (n := n) Y f v with c | c | c
    · omega
    · omega
    · have := after v c.1 c.2.1
      omega
  · intro v w e z z'
    have t := top_cases n v
    have t' := top_cases n w
    have l := n.lt w
    rcases calm_cases (n := n) Y f w with c | c | c
    · omega
    · omega
    · have := after w c.1 c.2.1
      have d := calm_cases (n := n) Y f v
      omega
  · intro v w _ _ z
    have t := top_cases n w
    have c := calm_cases (n := n) Y f w
    omega
  · intro v w ne a b
    exact clique v w ne ((on v).1 a) ((on w).1 b)
  · intro q i hq agree
    have same : q i = calm n Y f i → (Ok H n (put q i (calm n Y f i)) ∧
        ∀ v, put q i (calm n Y f i) v = top n v ↔ Y v) ∧
        (q i = calm n Y f i ∨ q i = calm n Y f i + 1 ∨ calm n Y f i = q i + 1) := fun e =>
      ⟨by rw [← e, put_self]; exact hq, .inl e⟩
    have t := top_cases n i
    rcases calm_cases (n := n) Y f i with c | c | c
    · exact same (((hq.2 i).2 c.1).trans c.2.symm)
    · exact same ((before hq.1 _ (fun w l e => by have := first w ((hq.2 w).1 e); omega)
        _ i rfl c.2.1).trans c.2.2.symm)
    · have l := after i c.1 c.2.1
      have out : q i ≠ top n i := fun e => c.1 ((hq.2 i).1 e)
      have low := hq.1.low i
      rw [c.2.2]
      refine ⟨⟨push_one hq.1 (by omega) fun x e => ?_, fun v => ?_⟩, by omega⟩
      · rw [agree x (by omega)]
        have t' := top_cases n x
        have d := calm_cases (n := n) Y f x
        have := n.lt i
        omega
      · by_cases d : v = i
        · rw [d, put_same]
          exact ⟨fun z => by omega, fun z => absurd z c.1⟩
        · rw [put_other _ _ d]; exact hq.2 v
  · intro q q' i hq hq' _ m
    have t := top_cases n i
    rcases calm_cases (n := n) Y f i with c | c | c
    · exact .inl (((hq.2 i).2 c.1).trans c.2.symm)
    · exact .inl ((before hq.1 _ (fun w l e => by have := first w ((hq.2 w).1 e); omega)
        _ i rfl c.2.1).trans c.2.2.symm)
    · have out : q i ≠ top n i := fun e => c.1 ((hq.2 i).1 e)
      have out' : q' i ≠ top n i := fun e => c.1 ((hq'.2 i).1 e)
      have low := hq.1.low i
      have low' := hq'.1.low i
      have := m.1
      omega

/-! ### The poses from which one more bar can go in -/

open Classical in
/-- Only bar `f` is in and bar `w` stands just below its top. If `w` comes later than `f`, then
the bar after it stands at S. -/
noncomputable def held (n : Numbering W N) (f w v : W) : Nat :=
  if v = f then top n v else if n.num v < n.num f then 2 else if v = w then top n v - 1 else
  if n.num v = n.num w + 1 ∧ n.num f < n.num w then 0 else 1

theorem held_cases (f w v : W) : (v = f ∧ held n f w v = top n v) ∨
    (v ≠ f ∧ n.num v < n.num f ∧ held n f w v = 2) ∨
    (v ≠ f ∧ n.num f ≤ n.num v ∧ v = w ∧ held n f w v + 1 = top n v) ∨
    (v ≠ f ∧ n.num f ≤ n.num v ∧ v ≠ w ∧ n.num v = n.num w + 1 ∧ n.num f < n.num w ∧
      held n f w v = 0) ∨
    (v ≠ f ∧ n.num f ≤ n.num v ∧ v ≠ w ∧ ¬ (n.num v = n.num w + 1 ∧ n.num f < n.num w) ∧
      held n f w v = 1) := by
  unfold held
  have t := top_cases n v
  by_cases h : v = f
  · exact .inl ⟨h, if_pos h⟩
  by_cases k : n.num v < n.num f
  · exact .inr (.inl ⟨h, k, by rw [if_neg h, if_pos k]⟩)
  by_cases l : v = w
  · exact .inr (.inr (.inl ⟨h, by omega, l, by rw [if_neg h, if_neg k, if_pos l]; omega⟩))
  by_cases m : n.num v = n.num w + 1 ∧ n.num f < n.num w
  · exact .inr (.inr (.inr (.inl ⟨h, by omega, l, m.1, m.2,
      by rw [if_neg h, if_neg k, if_neg l, if_pos m]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, by omega, l, m,
      by rw [if_neg h, if_neg k, if_neg l, if_neg m]⟩)))

/-- **The crossings.** The poses in which only bar `f` is in and bar `w` can go in next form a
simple set. -/
theorem exit_simple {f w : W} (ne : w ≠ f) :
    Simple (table H n) fun q => Ok H n q ∧ (∀ v, q v = top n v ↔ v = f) ∧ q w + 1 = top n w := by
  have num_ne : ∀ {v w : W}, v ≠ w → n.num v ≠ n.num w := fun h e => h (n.inj e)
  have lf := n.lt f
  have nw := num_ne ne
  have on : ∀ v, held n f w v = top n v ↔ v = f := by
    intro v
    have t := top_cases n v
    rcases held_cases (n := n) f w v with c | c | c | c | c
    · exact ⟨fun _ => c.1, fun _ => c.2⟩
    all_goals exact ⟨fun z => by omega, fun z => absurd z c.1⟩
  refine simple_of_target (t := held n f w) ⟨⟨?_, ?_, ?_, ?_, ?_⟩, on, ?_⟩ ?_ ?_
  · intro v
    have t := top_cases n v
    have c := held_cases (n := n) f w v
    omega
  · intro v
    have t := top_cases n v
    rcases held_cases (n := n) f w v with c | c | c | c | c
    · omega
    · omega
    all_goals
      have := num_ne c.1
      omega
  · intro x y e z z'
    have t := top_cases n x
    have t' := top_cases n y
    have l := n.lt y
    rcases held_cases (n := n) f w y with c | c | c | c | c
    · omega
    · omega
    · have := num_ne c.1
      obtain rfl := c.2.2.1
      rcases held_cases (n := n) f y x with d | d | d | d | d
      · omega
      · omega
      · obtain rfl := d.2.2.1
        omega
      · omega
      · omega
    · omega
    · have := num_ne c.1
      rcases held_cases (n := n) f w x with d | d | d | d | d
      · omega
      · omega
      · obtain rfl := d.2.2.1
        omega
      · omega
      · omega
  · intro x y e z z'
    have t := top_cases n x
    have t' := top_cases n y
    have l := n.lt y
    rcases held_cases (n := n) f w y with c | c | c | c | c
    · omega
    · omega
    · omega
    · rcases held_cases (n := n) f w x with d | d | d | d | d
      · omega
      · omega
      · obtain rfl := d.2.2.1
        omega
      · omega
      · omega
    · omega
  · intro x y h a b
    exact absurd (((on x).1 a).trans ((on y).1 b).symm) h
  · have t := top_cases n w
    rcases held_cases (n := n) f w w with c | c | c | c | c
    · exact absurd c.1 ne
    · omega
    · exact c.2.2.2
    · exact absurd rfl c.2.2.1
    · exact absurd rfl c.2.2.1
  · intro q i hq agree
    obtain ⟨hq, hon, hw⟩ := hq
    have same : q i = held n f w i → (Ok H n (put q i (held n f w i)) ∧
        (∀ v, put q i (held n f w i) v = top n v ↔ v = f) ∧
        put q i (held n f w i) w + 1 = top n w) ∧
        (q i = held n f w i ∨ q i = held n f w i + 1 ∨ held n f w i = q i + 1) := fun e =>
      ⟨by rw [← e, put_self]; exact ⟨hq, hon, hw⟩, .inl e⟩
    have t := top_cases n i
    have tw := top_cases n w
    rcases held_cases (n := n) f w i with c | c | c | c | c
    · exact same (((hon i).2 c.1).trans c.2.symm)
    · exact same ((before hq _ (fun w l e => by rw [(hon w).1 e] at l; omega) _ i rfl c.2.1).trans
        c.2.2.symm)
    · have := c.2.2.1
      subst this
      exact same (by omega)
    · have li := n.lt i
      have a := hq.one w i c.2.2.2.1 (by omega)
      have b : q i ≠ 2 := fun z => run hq c.2.2.2.1 (by omega) z fun v l e => by
        rw [(hon v).1 e] at l; omega
      have out : q i ≠ top n i := fun e => c.1 ((hon i).1 e)
      have low := hq.low i
      exact same (by omega)
    · have l := num_ne c.1
      have out : q i ≠ top n i := fun e => c.1 ((hon i).1 e)
      have low := hq.low i
      rw [c.2.2.2.2]
      refine ⟨⟨push_one hq (by omega) fun x e => ?_, fun v => ?_, ?_⟩, by omega⟩
      · rw [agree x (by omega)]
        have t' := top_cases n x
        have := n.lt i
        rcases held_cases (n := n) f w x with d | d | d | d | d
        · omega
        · omega
        · obtain rfl := d.2.2.1
          omega
        · omega
        · omega
      · by_cases d : v = i
        · rw [d, put_same]
          exact ⟨fun z => by omega, fun z => absurd z c.1⟩
        · rw [put_other _ _ d]; exact hon v
      · rw [put_other _ _ (Ne.symm c.2.2.1)]; exact hw
  · intro q q' i hq hq' _ m
    obtain ⟨hq, hon, hw⟩ := hq
    obtain ⟨hq', hon', hw'⟩ := hq'
    have t := top_cases n i
    have tw := top_cases n w
    rcases held_cases (n := n) f w i with c | c | c | c | c
    · exact .inl (((hon i).2 c.1).trans c.2.symm)
    · exact .inl ((before hq _ (fun w l e => by rw [(hon w).1 e] at l; omega) _ i rfl c.2.1).trans
        c.2.2.symm)
    · have := c.2.2.1
      subst this
      exact .inl (by omega)
    · have li := n.lt i
      have a := hq.one w i c.2.2.2.1 (by omega)
      have b : q i ≠ 2 := fun z => run hq c.2.2.2.1 (by omega) z fun v l e => by
        rw [(hon v).1 e] at l; omega
      have out : q i ≠ top n i := fun e => c.1 ((hon i).1 e)
      have low := hq.low i
      exact .inl (by omega)
    · have out : q i ≠ top n i := fun e => c.1 ((hon i).1 e)
      have out' : q' i ≠ top n i := fun e => c.1 ((hon' i).1 e)
      have low := hq.low i
      have low' := hq'.low i
      have := m.1
      omega

/-! ### The row reads the cells of its graph -/

/-- The cell whose ends are the bars that are in. -/
noncomputable def read (H : Graph W) (n : Numbering W N) (w0 : W) (q : W → Nat) : W ⊕ H.E :=
  @Classical.epsilon _ ⟨.inl w0⟩ fun c => ∀ v, q v = top n v ↔ H.ends c v

theorem read_spec (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {q : W → Nat} (h : Ok H n q) :
    ∀ v, q v = top n v ↔ H.ends (read H n w0 q) v := by
  have ex : ∃ c, ∀ v, q v = top n v ↔ H.ends c v := by
    obtain ⟨v, hv⟩ := some_in pos h
    by_cases k : ∃ w, w ≠ v ∧ q w = top n w
    · obtain ⟨w, ne, hw⟩ := k
      have vw := h.post v w (Ne.symm ne) hv hw
      have only : ∀ x, q x = top n x → x = v ∨ x = w := fun x hx =>
        Classical.byContradiction fun no => free x v w
          (h.post x v (fun e => no (.inl e)) hx hv) vw (h.post x w (fun e => no (.inr e)) hx hw)
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := vw
      · exact ⟨.inr e, fun x => ⟨only x, fun z => by rcases z with rfl | rfl; exact hv; exact hw⟩⟩
      · exact ⟨.inr e, fun x => ⟨fun z => (only x z).symm,
          fun z => by rcases z with rfl | rfl; exact hw; exact hv⟩⟩
    · exact ⟨.inl v, fun x => ⟨fun hx => Classical.byContradiction fun ne => k ⟨x, ne, hx⟩,
        fun e => by cases e; exact hv⟩⟩
  exact @Classical.epsilon_spec _ (fun c => ∀ v, q v = top n v ↔ H.ends c v) ex

theorem over_iff (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {c : W ⊕ H.E} {q : W → Nat} :
    Over (table H n) (read H n w0) c q ↔ Ok H n q ∧ ∀ v, q v = top n v ↔ H.ends c v := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, read_spec pos free w0 h⟩
  · rintro ⟨h, k⟩
    exact ⟨h, H.ends_inj fun v => (read_spec pos free w0 h v).symm.trans (k v)⟩

theorem read_same (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {p q : W → Nat} (hp : Ok H n p)
    (hq : Ok H n q) (h : ∀ v, p v = top n v ↔ q v = top n v) :
    read H n w0 p = read H n w0 q := H.ends_inj fun v =>
  (read_spec pos free w0 hp v).symm.trans ((h v).trans (read_spec pos free w0 hq v))

/-- Two bars never go in or out at the corners of one square. -/
theorem corner (pos : 0 < N) (free : H.NoTriangle) {p r : W → Nat} (hp : Ok H n p) (hr : Ok H n r)
    {i j : W} (ne : i ≠ j) (pi : p i ≠ top n i) (pj : p j ≠ top n j) (ri : r i = top n i)
    (rj : r j = top n j) (same : ∀ v, v ≠ i → v ≠ j → r v = p v) : False := by
  obtain ⟨v, hv⟩ := some_in pos hp
  have vi : v ≠ i := fun e => pi (e ▸ hv)
  have vj : v ≠ j := fun e => pj (e ▸ hv)
  have hv' : r v = top n v := (same v vi vj).trans hv
  exact free v i j (hr.post v i vi hv' ri) (hr.post i j ne ri rj) (hr.post v j vj hv' rj)

/-- From a pose over the vertex `v` in which bar `w` stands just below its top, a player can go
to the edge with the ends `v` and `w`. -/
theorem go_in (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {v w : W} {e : H.E}
    (he : ∀ x, H.ends (.inr e) x ↔ x = v ∨ x = w) (vw : H.near v w) {q : W → Nat}
    (h : Ok H n q ∧ (∀ x, q x = top n x ↔ x = v) ∧ q w + 1 = top n w) :
    Cross (table H n) (read H n w0) (.inl v) (.inr e) q (put q w (top n w)) := by
  obtain ⟨hq, on, hw⟩ := h
  refine ⟨(over_iff pos free w0).2 ⟨hq, on⟩, (over_iff pos free w0).2 ⟨put_top hq ?_, ?_⟩,
    ⟨w, put_turn (by omega)⟩⟩
  · intro x _ hx
    rw [(on x).1 hx]; exact vw
  · intro x
    rw [he]
    by_cases c : x = w
    · rw [c, put_same]; exact ⟨fun _ => .inr rfl, fun _ => rfl⟩
    · rw [put_other _ _ c, on x]; exact ⟨.inl, fun z => z.resolve_right c⟩

/-- There is no other way to go in. -/
theorem go_in_only (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {v w : W} {e : H.E} (ne : w ≠ v)
    (he : ∀ x, H.ends (.inr e) x ↔ x = v ∨ x = w) {q q' : W → Nat}
    (h : Cross (table H n) (read H n w0) (.inl v) (.inr e) q q') :
    (Ok H n q ∧ (∀ x, q x = top n x ↔ x = v) ∧ q w + 1 = top n w) ∧ q' = put q w (top n w) := by
  obtain ⟨hq, on⟩ := (over_iff pos free w0).1 h.start
  obtain ⟨_, on'⟩ := (over_iff pos free w0).1 h.stop
  obtain ⟨b, m⟩ := h.step
  have a : q w ≠ top n w := fun z => ne ((on w).1 z)
  have a' : q' w = top n w := (on' w).2 ((he w).2 (.inr rfl))
  have bw : w = b := Classical.byContradiction fun z => a ((m.2 w z).symm.trans a')
  subst bw
  have low := hq.low w
  have := m.1
  refine ⟨⟨hq, on, by omega⟩, funext fun x => ?_⟩
  by_cases c : x = w
  · rw [c, put_same]; exact a'
  · rw [put_other _ _ c]; exact m.2 x c

theorem go_in_ladder (pos : 0 < N) (free : H.NoTriangle) (w0 : W) {v w : W} {e : H.E} (ne : w ≠ v)
    (he : ∀ x, H.ends (.inr e) x ↔ x = v ∨ x = w) (vw : H.near v w) {q q' p p' : W → Nat}
    (h : Cross (table H n) (read H n w0) (.inl v) (.inr e) q q')
    (k : Cross (table H n) (read H n w0) (.inl v) (.inr e) p p') :
    Ladder (table H n) (read H n w0) (.inl v) (.inr e) q q' p p' := by
  obtain ⟨hq, rfl⟩ := go_in_only pos free w0 ne he h
  obtain ⟨hp, rfl⟩ := go_in_only pos free w0 ne he k
  obtain ⟨a, walk⟩ := (exit_simple (H := H) (n := n) ne).joined hq hp
  refine ladder_of_walk (fun q => put q w (top n w)) (fun q hq => go_in pos free w0 he vw hq) ?_ walk
  rintro x z ⟨_, _, xw⟩ ⟨_, _, zw⟩ ⟨b, m⟩
  have wb : w ≠ b := fun c => by
    have := m.1
    rw [← c] at this
    omega
  refine ⟨w, b, wb, put_turn (by omega), ⟨?_, fun j c => ?_⟩, m, put_turn (by omega)⟩
  · show put z w _ b = put x w _ b + 1 ∨ put x w _ b = put z w _ b + 1
    rw [put_other _ _ (Ne.symm wb), put_other _ _ (Ne.symm wb)]; exact m.1
  · show put z w _ j = put x w _ j
    by_cases d : j = w
    · rw [d, put_same, put_same]
    · rw [put_other _ _ d, put_other _ _ d, m.2 j c]

/-- **The row stands in for the part.** For a graph without triangles the row reads the cells of
the graph tightly. -/
theorem tight (pos : 0 < N) (free : H.NoTriangle) (w0 : W) :
    Tight (table H n) H.split.track (read H n w0) where
  fit _ := trivial
  move {p q} hp hq := by
    rintro ⟨b, m⟩
    have sp := read_spec pos free w0 hp
    have sq := read_spec pos free w0 hq
    have rest : ∀ v, v ≠ b → (H.ends (read H n w0 p) v ↔ H.ends (read H n w0 q) v) := fun v c => by
      rw [← sp, ← sq, m.2 v c]
    by_cases k : p b = top n b <;> by_cases l : q b = top n b
    · refine .inl (read_same pos free w0 hq hp fun v => ?_)
      by_cases c : v = b
      · rw [c]; exact ⟨fun _ => k, fun _ => l⟩
      · rw [m.2 v c]
    · obtain ⟨v, e, h1, h2, h3⟩ := H.ends_grow ((sp b).1 k) (fun z => l ((sq b).2 z))
        fun v c => (rest v c).symm
      exact .inr (H.split_near.2 ⟨v, e, h3, .inr ⟨h2, h1⟩⟩)
    · obtain ⟨v, e, h1, h2, h3⟩ := H.ends_grow ((sq b).1 l) (fun z => k ((sp b).2 z)) rest
      exact .inr (H.split_near.2 ⟨v, e, h3, .inl ⟨h1, h2⟩⟩)
    · refine .inl (read_same pos free w0 hq hp fun v => ?_)
      by_cases c : v = b
      · rw [c]; exact ⟨fun z => absurd z l, fun z => absurd z k⟩
      · rw [m.2 v c]
  down {x y z u} hx hy hz hu := by
    rintro ⟨i, j, ne, m1, m2, m3, m4⟩
    have ui : u i = x i := m3.2 i ne
    have zi : z i = y i := m2.2 i ne
    have yj : y j = x j := m1.2 j (Ne.symm ne)
    have zj : z j = u j := m4.2 j (Ne.symm ne)
    by_cases hi : x i = top n i ↔ y i = top n i
    · refine .inl ⟨read_same pos free w0 hy hx fun v => ?_, read_same pos free w0 hu hz fun v => ?_⟩
      · by_cases c : v = i
        · rw [c]; exact hi.symm
        · rw [m1.2 v c]
      · by_cases c : v = i
        · rw [c, ui, zi]; exact hi
        · rw [m4.2 v c]
    by_cases hj : x j = top n j ↔ u j = top n j
    · refine .inr (.inl ⟨read_same pos free w0 hz hy fun v => ?_,
        read_same pos free w0 hu hx fun v => ?_⟩)
      · by_cases c : v = j
        · rw [c, yj, zj]; exact hj.symm
        · rw [m2.2 v c]
      · by_cases c : v = j
        · rw [c]; exact hj.symm
        · rw [m3.2 v c]
    exfalso
    by_cases xi : x i = top n i <;> by_cases xj : x j = top n j
    · have yi : y i ≠ top n i := fun e => hi ⟨fun _ => e, fun _ => xi⟩
      have uj : u j ≠ top n j := fun e => hj ⟨fun _ => e, fun _ => xj⟩
      exact corner pos free hz hx ne (zi ▸ yi) (zj ▸ uj) xi xj fun v c d =>
        (m1.2 v c).symm.trans (m2.2 v d).symm
    · have yi : y i ≠ top n i := fun e => hi ⟨fun _ => e, fun _ => xi⟩
      have uj : u j = top n j := Classical.byContradiction fun e =>
        hj ⟨fun z => absurd z xj, fun z => absurd z e⟩
      exact corner pos free hy hu ne yi (yj ▸ xj) (ui ▸ xi) uj fun v c d =>
        (m3.2 v d).trans (m1.2 v c).symm
    · have yi : y i = top n i := Classical.byContradiction fun e =>
        hi ⟨fun z => absurd z xi, fun z => absurd z e⟩
      have uj : u j ≠ top n j := fun e => hj ⟨fun _ => e, fun _ => xj⟩
      exact corner pos free hu hy ne (ui ▸ xi) uj yi (yj ▸ xj) fun v c d =>
        (m1.2 v c).trans (m3.2 v d).symm
    · have yi : y i = top n i := Classical.byContradiction fun e =>
        hi ⟨fun z => absurd z xi, fun z => absurd z e⟩
      have uj : u j = top n j := Classical.byContradiction fun e =>
        hj ⟨fun z => absurd z xj, fun z => absurd z e⟩
      exact corner pos free hx hz ne xi xj (zi ▸ yi) (zj ▸ uj) fun v c d =>
        (m2.2 v d).trans (m1.2 v c)
  fiber c _ := by
    have simple : Simple (table H n) fun q => Ok H n q ∧ ∀ v, q v = top n v ↔ H.ends c v := by
      cases c with
      | inl v =>
        refine fiber_simple (f := v) rfl (fun w h => by cases h; exact Nat.le_refl _) ?_
        intro x y ne hx hy
        exact absurd (hx.trans hy.symm) ne
      | inr e =>
        have clique : ∀ x y, x ≠ y → H.ends (.inr e) x → H.ends (.inr e) y → H.near x y := by
          rintro x y ne (rfl | rfl) (rfl | rfl)
          · exact absurd rfl ne
          · exact ⟨e, .inl ⟨rfl, rfl⟩⟩
          · exact ⟨e, .inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl ne
        by_cases le : n.num (H.tail e) ≤ n.num (H.head e)
        · refine fiber_simple (f := H.tail e) (.inl rfl) ?_ clique
          rintro v (rfl | rfl)
          · exact Nat.le_refl _
          · exact le
        · refine fiber_simple (f := H.head e) (.inr rfl) ?_ clique
          rintro v (rfl | rfl)
          · omega
          · exact Nat.le_refl _
    exact simple.congr fun q => (over_iff pos free w0).symm
  edge {c d} _ _ h := by
    obtain ⟨v, e, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H.split_near.1 h
    · obtain ⟨w, ne, he, vw⟩ := H.other_end hv
      obtain ⟨q, hq⟩ := (exit_simple (H := H) (n := n) ne).some
      exact ⟨_, _, go_in pos free w0 he vw hq⟩
    · obtain ⟨w, ne, he, vw⟩ := H.other_end hv
      obtain ⟨q, hq⟩ := (exit_simple (H := H) (n := n) ne).some
      exact ⟨_, _, (go_in pos free w0 he vw hq).flip⟩
  ladder {c d p p' q q'} h k l := by
    obtain ⟨v, e, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H.split_near.1 h
    · obtain ⟨w, ne, he, vw⟩ := H.other_end hv
      exact go_in_ladder pos free w0 ne he vw k l
    · obtain ⟨w, ne, he, vw⟩ := H.other_end hv
      exact (go_in_ladder pos free w0 ne he vw k.flip l.flip).flip k.flip l.flip
  up _ _ _ _ h := h.elim

end Row

end Tracks
