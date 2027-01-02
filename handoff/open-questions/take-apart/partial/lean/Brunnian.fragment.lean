-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## Which sets of these solids are locked -/

/-- From every part of `S` every other part of `S` can be reached along arrows inside `S`. It is
said here in the form that is used: every way to divide `S` has an arrow from the first side to the
second. `strong_iff_way` shows that this is the same. -/
def Strong (D : P → P → Prop) (S : Group P) : Prop :=
  ∀ A : Group P, (∃ p, S p ∧ A p) → (∃ p, S p ∧ ¬ A p) →
    ∃ p q, S p ∧ A p ∧ S q ∧ ¬ A q ∧ D p q

/-- A way along arrows inside `S`. -/
inductive Way (D : P → P → Prop) (S : Group P) (p : P) : P → Prop where
  | here : Way D S p p
  | go {q r} : Way D S p q → S r → D q r → Way D S p r

theorem strong_iff_way {D : P → P → Prop} {S : Group P} :
    Strong D S ↔ ∀ p q, S p → S q → Way D S p q := by
  constructor
  · intro h p q sp sq
    refine Classical.byContradiction fun n => ?_
    obtain ⟨r, t, _, i, st, j, k⟩ := h (Way D S p) ⟨p, sp, .here⟩ ⟨q, sq, n⟩
    exact j (.go i st k)
  · rintro h A ⟨p, sp, ap⟩ ⟨q, sq, aq⟩
    refine Classical.byContradiction fun n => aq ?_
    have : ∀ r, Way D S p r → S r ∧ A r := by
      intro r w
      induction w with
      | here => exact ⟨sp, ap⟩
      | @go t r _ sr d ih =>
        refine ⟨sr, Classical.byContradiction fun nr => n ⟨t, r, ih.1, ih.2, sr, nr, d⟩⟩
    exact (this q (h p q sp sq)).2

/-- Some cube of a body is the furthest one along an axis. -/
theorem Body.top (b : Body) (a : Axis) : ∃ t, b.has t ∧ ∀ s, b.has s → s a ≤ t a := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨s, hs⟩ := b.some
  obtain ⟨M, hM⟩ := b.small
  have : ∀ k : Nat, ∃ t, b.has t ∧ s a + k ≤ t a := by
    intro k
    induction k with
    | zero => exact ⟨s, hs, by omega⟩
    | succ k ih =>
      obtain ⟨t, ht, e⟩ := ih
      refine Classical.byContradiction fun m => n ⟨t, ht, fun r hr => ?_⟩
      refine Classical.byContradiction fun l => m ⟨r, hr, by omega⟩
  obtain ⟨t, ht, e⟩ := this (M - s a + 1).natAbs
  have := hM t a ht
  have := hM s a hs
  omega

theorem Body.move_one {b : Body} {v w : Cell} (h : b.move v = b.move w) : v = w := by
  have le : ∀ v w : Cell, b.move v = b.move w → ∀ a, v a ≤ w a := by
    intro v w h a
    obtain ⟨t, ht, m⟩ := b.top a
    have i : (b.move w).has fun i => t i + v i := by
      rw [← h]
      show b.has _
      rwa [show (fun i => t i + v i - v i) = t from funext fun i => by omega]
    have := m _ i
    simp only at this
    omega
  exact funext fun a => Int.le_antisymm (le v w h a) (le w v h.symm a)

namespace Layout

variable {L : Layout P} {parts : List P} {S : Group P}

/-- The solids of a drawing with sliding as the only motion. -/
def world (L : Layout P) (all : ∀ p, p ∈ parts) : World P :=
  space (sliding P) all L.body body_clear

theorem no_touch {c : P → Body} {v : Cell} {p q : P} {a : Axis} {n : Int}
    (t : L.Touch p q a n) (hp : c p = ((L.body p).move v).move (along a n))
    (hq : c q = (L.body q).move v) : ∃ s, (c p).has s ∧ (c q).has s := by
  obtain ⟨s, i, j⟩ := t
  refine ⟨fun b => s b + along a n b + v b, ?_, ?_⟩
  · rw [hp]
    show L.Solid p _
    rwa [show (fun b => s b + along a n b + v b - along a n b - v b) = s from
      funext fun b => by omega]
  · rw [hq]
    show L.Solid q _
    rwa [show (fun b => s b + along a n b + v b - v b) = fun b => s b + along a n b from
      funext fun b => by omega]

/-- If every division of `S` is crossed by arrows both ways, nothing in `S` can move against
anything else, not by one cell. -/
theorem stuck (str : Strong L.Under S) {c : P → Body}
    (h : Reach (bodies (sliding P)) S L.body c) :
    ∃ v, ∀ p, S p → c p = (L.body p).move v := by
  induction h with
  | stay i => exact ⟨fun _ => 0, fun p hp => by rw [Body.move_zero _ fun _ => rfl]; exact (i p hp).symm⟩
  | @step c d _ st ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨_, f, st⟩ := st
    obtain ⟨a, n, hn, st⟩ := st.resolve_right fun ⟨_, _, _, _, t, _⟩ => t
    let A : Group P := fun p => d p = (c p).move (along a n)
    have moved : ∀ p, S p → A p → d p = ((L.body p).move v).move (along a n) :=
      fun p sp ap => by rw [← hv p sp]; exact ap
    have still : ∀ p, S p → ¬ A p → d p = (L.body p).move v :=
      fun p sp ap => by rw [← hv p sp]; exact (st p sp).resolve_right ap
    by_cases some : ∃ p, S p ∧ A p
    · by_cases other : ∃ p, S p ∧ ¬ A p
      · have : ∃ p q, S p ∧ A p ∧ S q ∧ ¬ A q ∧ L.Touch p q a n := by
          by_cases up : a = x → n = 1
          · obtain ⟨p, q, sp, ap, sq, aq, u⟩ := str A some other
            exact ⟨p, q, sp, ap, sq, aq, touch u hn up⟩
          · have e : a = x ∧ n = -1 := by
              by_cases i : a = x
              · exact ⟨i, hn.resolve_left fun j => up fun _ => j⟩
              · exact (up fun j => (i j).elim).elim
            obtain ⟨p, q, sp, ap, sq, aq, u⟩ := str (fun p => ¬ A p) other
              (some.elim fun p hp => ⟨p, hp.1, fun k => k hp.2⟩)
            have := touch_back (touch_up u)
            exact ⟨q, p, sq, Classical.byContradiction aq, sp, ap, e.1 ▸ e.2 ▸ this⟩
        obtain ⟨p, q, sp, ap, sq, aq, t⟩ := this
        obtain ⟨s, i, j⟩ := no_touch t (moved p sp ap) (still q sq aq)
        exact (f p q sp sq (fun e => aq (e ▸ ap)) s i j).elim
      · refine ⟨fun b => v b + along a n b, fun p sp => ?_⟩
        rw [moved p sp (Classical.byContradiction fun m => other ⟨p, sp, m⟩), Body.move_move]
    · exact ⟨v, fun p sp => still p sp fun m => some ⟨p, sp, m⟩⟩

/-- If no arrow leads out of the group `A`, it slides away in one straight move as far as one
likes, and nothing is in its way. -/
theorem slides_off {A : Group P} (sub : ∀ p, A p → S p)
    (out : ∀ p q, A p → rest S A q → ¬ L.Under p q) (n : Nat) :
    Reach (bodies (sliding P)) S L.body
      (mix A (fun p => (L.body p).move (along x (sgn true n))) L.body) := by
  refine slide_far x true (fun n => ?_) n
  rw [← World.join_rest sub]
  refine clear_mix (clear_move _ fun p q _ _ => body_clear p q trivial trivial)
    (fun p q _ _ => body_clear p q trivial trivial) fun p q ap hq s i j => ?_
  obtain ⟨t, it, e1, e2⟩ := move_height i
  rcases line (fun e => hq.2 (e ▸ ap)) it j (e2 y (by decide)).symm (e2 z (by decide)).symm
    with h | h
  · exact out p q ap hq h.2
  · simp only [sgn] at e1
    simp at e1
    omega

/-- A set of these solids is locked exactly when its arrows lead from everywhere to everywhere. -/
theorem locked_iff (all : ∀ p, p ∈ parts) (some : ∃ p, S p) :
    (L.world all).Locked S ↔ Strong L.Under S := by
  constructor
  · rintro lock A ⟨p, sp, ap⟩ ⟨q, sq, aq⟩
    refine Classical.byContradiction fun no => ?_
    have out : ∀ p q, both A S p → rest S (both A S) q → ¬ L.Under p q := fun p q i j u =>
      no ⟨p, q, i.2, i.1, j.1, fun k => j.2 ⟨k, j.1⟩, u⟩
    have c : (L.world all).Cut S (both A S) := by
      refine ⟨fun _ i => i.2, _, slides_off (fun _ i => i.2) out 5, true, x, 4, ?_, ?_⟩
      · intro r hr s i
        rw [mix_in hr] at i
        obtain ⟨t, it, e1, _⟩ := move_height i
        have := bounds (show L.Solid r t from it)
        simp only [sgn] at e1 ⊢
        simp at e1 ⊢
        omega
      · intro r hr s i
        rw [mix_out hr.2] at i
        have := bounds (show L.Solid r s from i)
        simp only [sgn]
        simp
        omega
    rcases lock.2 _ c with h | h
    · exact aq (h q sq).1
    · exact h p sp ⟨ap, sp⟩
  · intro str
    refine ⟨some, fun A c => ?_⟩
    obtain ⟨sub, c, r, ⟨e, a, k, h, h'⟩, f⟩ := c.place
    refine Classical.byContradiction fun no => ?_
    have i : ∃ p, A p := Classical.byContradiction fun m => no (.inr fun p _ ap => m ⟨p, ap⟩)
    have j : ∃ p, S p ∧ ¬ A p := Classical.byContradiction fun m =>
      no (.inl fun p sp => Classical.byContradiction fun ap => m ⟨p, sp, ap⟩)
    obtain ⟨p, ap⟩ := i
    obtain ⟨q, sq, aq⟩ := j
    have one : Reach (bodies (sliding P)) S c
        (mix A (fun p => (c p).move (along a (sgn e (1 : Nat)))) c) := by
      refine slide_far a e (fun n => ?_) 1
      have f' := f
      rw [← World.join_rest sub] at f' ⊢
      refine clear_mix (clear_move _ fun p q hp hq => f' p q (.inl hp) (.inl hq))
        (fun p q hp hq => f' p q (.inr hp) (.inr hq)) fun p q hp hq s i j => ?_
      obtain ⟨t, it, e1, _⟩ := move_height i
      have l := h p hp t it
      have m := h' q hq s j
      rw [e1] at m
      revert l m
      cases e <;> simp only [sgn] <;> simp <;> omega
    obtain ⟨v, hv⟩ := stuck str r
    obtain ⟨w, hw⟩ := stuck str (Reach.trans r one)
    have e1 := hw p (sub p ap)
    have e2 := hw q sq
    rw [mix_in ap, hv p (sub p ap), Body.move_move] at e1
    rw [mix_out aq, hv q sq] at e2
    have e1 := congrFun (Body.move_one e1) a
    have e2 := congrFun (Body.move_one e2) a
    simp only [along_self] at e1
    revert e1
    cases e <;> simp only [sgn] <;> simp <;> omega

end Layout

/-! ## Examples for every number of parts -/

/-- From one of its cubes every other one can be reached through faces, inside the body. -/
def Connected (b : Body) : Prop := ∃ m, b.has m ∧ ∀ s, b.has s → Layout.Trail b.has m s

theorem Layout.body_connected (L : Layout P) (p : P) : Connected (L.body p) :=
  ⟨L.center p, .inr (.inl ⟨rfl, rfl, by
    have := L.column_meets p; simp only [Layout.center, Layout.at']; omega, by
    have := L.column_meets p; simp only [Layout.center, Layout.at']; omega⟩),
    fun _ h => solid_trail h⟩

/-- There are connected solids made of unit cubes, one for each part and none overlapping, such
that, if they only slide, the sets for which `B` holds are exactly the locked ones. -/
def Solids {parts : List P} (all : ∀ p, p ∈ parts) (B : Group P → Prop) : Prop :=
  ∃ (home : P → Body) (clear : Clear (fun _ => True) home), (∀ p, Connected (home p)) ∧
    ∀ S, (∃ p, S p) → ((space (sliding P) all home clear).Locked S ↔ B S)

/-- All parts that are numbered below `n`. -/
def numbers (n : Nat) : List (Fin n) :=
  (List.range n).filterMap fun i => if h : i < n then some ⟨i, h⟩ else none

theorem mem_numbers {n : Nat} (p : Fin n) : p ∈ numbers n := by
  unfold numbers
  rw [List.mem_filterMap]
  exact ⟨p.val, List.mem_range.2 p.isLt, by simp [p.isLt]⟩

/-- Draw arrows between `n` parts so that every two are joined by an arrow one way or both ways.
There are solids in which a set is locked exactly when its arrows lead from everywhere to
everywhere. -/
theorem arrows_as_solids {n : Nat} (D : Fin n → Fin n → Prop)
    (joined : ∀ p q, p ≠ q → D p q ∨ D q p) : Solids mem_numbers (Strong D) := by
  let L : Layout (Fin n) := {
    u := fun p => p.val, w := fun p => p.val, a := fun _ => 0, b := fun _ => n, c := fun _ => 0,
    d := fun _ => n
    u_one := fun h => Fin.ext (by omega)
    w_one := fun h => Fin.ext (by omega)
    row_meets := fun p => by have := p.isLt; omega
    column_meets := fun p => by have := p.isLt; omega
    low := D, high := fun p q => D q p
    through := fun h => joined _ _ h }
  have cross : ∀ p q : Fin n, p ≠ q → L.Cross p q := fun p q h => by
    have := p.isLt
    have := q.isLt
    exact ⟨h, by show (0 : Int) ≤ q.val ∧ (q.val : Int) ≤ n; omega,
      by show (0 : Int) ≤ p.val ∧ (p.val : Int) ≤ n; omega⟩
  have arrow : ∀ p q : Fin n, p ≠ q → (L.Under p q ↔ D p q) := fun p q h =>
    ⟨fun k => k.elim And.right And.right, fun d => .inl ⟨cross p q h, d⟩⟩
  refine ⟨L.body, Layout.body_clear, L.body_connected, fun S some => ?_⟩
  refine (Layout.locked_iff (L := L) mem_numbers some).trans ?_
  constructor <;> intro h A i j <;> obtain ⟨p, q, sp, ap, sq, aq, d⟩ := h A i j
  · exact ⟨p, q, sp, ap, sq, aq, (arrow p q fun e => aq (e ▸ ap)).1 d⟩
  · exact ⟨p, q, sp, ap, sq, aq, (arrow p q fun e => aq (e ▸ ap)).2 d⟩

/-- Each part lies under the next, and the last under the first, like the flaps of a closed
carton. -/
def flaps (n : Nat) (hn : 2 ≤ n) : Layout (Fin n) where
  u p := p.val
  w p := p.val
  a p := if p.val + 1 = n then 0 else p.val
  b p := if p.val + 1 = n then p.val else p.val + 1
  c p := if p.val = 0 then 0 else p.val - 1
  d p := if p.val = 0 then n - 1 else p.val
  u_one h := Fin.ext (by omega)
  w_one h := Fin.ext (by omega)
  row_meets p := by split <;> omega
  column_meets p := by split <;> omega
  low _ _ := True
  high _ _ := False
  through _ := .inl trivial

theorem flaps_under {n : Nat} {hn : 2 ≤ n} (p q : Fin n) :
    (flaps n hn).Under p q ↔ q.val = p.val + 1 ∨ (p.val + 1 = n ∧ q.val = 0) := by
  have := p.isLt
  have := q.isLt
  constructor
  · rintro (⟨⟨ne, h1, h2⟩, _⟩ | ⟨_, h⟩)
    · have ne : p.val ≠ q.val := fun e => ne (Fin.ext e)
      simp only [flaps] at h1 h2
      revert h1 h2
      split <;> split <;> omega
    · exact h.elim
  · intro h
    refine .inl ⟨⟨fun e => ?_, ?_, ?_⟩, trivial⟩
    · subst e; omega
    · simp only [flaps]; split <;> omega
    · simp only [flaps]; split <;> omega

/-- A set that holds with each part the next one round is everything. -/
theorem all_round {n : Nat} {hn : 2 ≤ n} {A : Group (Fin n)} (some : ∃ p, A p)
    (next : ∀ p q, A p → (flaps n hn).Under p q → A q) : ∀ q, A q := by
  obtain ⟨p, ap⟩ := some
  have zero : ∀ k : Nat, ∀ p : Fin n, A p → n - p.val = k → A ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro p _ h; have := p.isLt; omega
    | succ k ih =>
      intro p ap h
      have lt := p.isLt
      by_cases e : p.val + 1 = n
      · exact next p _ ap ((flaps_under _ _).2 (.inr ⟨e, rfl⟩))
      · exact ih ⟨p.val + 1, by omega⟩ (next p _ ap ((flaps_under _ _).2 (.inl rfl)))
          (by simp only; omega)
  have z := zero _ p ap rfl
  have up : ∀ k : Nat, ∀ h : k < n, A ⟨k, h⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => z
    | succ k ih => exact fun h => next _ _ (ih (by omega)) ((flaps_under _ _).2 (.inl rfl))
  exact fun q => up q.val q.isLt

/-- For every number of parts, from two on, there are solids that are locked all together while
every smaller set falls apart into single parts. -/
theorem brunnian (n : Nat) (hn : 2 ≤ n) :
    Solids (mem_numbers (n := n)) fun S => (∀ p, S p) ∨ ∃ p, S = fun q => q = p := by
  refine ⟨(flaps n hn).body, Layout.body_clear, (flaps n hn).body_connected, fun S some => ?_⟩
  refine (Layout.locked_iff mem_numbers some).trans ?_
  constructor
  · intro str
    refine Classical.byContradiction fun no => ?_
    have out : ∃ p q, S p ∧ ¬ S q ∧ (flaps n hn).Under p q :=
      Classical.byContradiction fun m => no (.inl (all_round some fun p q sp u =>
        Classical.byContradiction fun sq => m ⟨p, q, sp, sq, u⟩))
    obtain ⟨p, q, sp, sq, u⟩ := out
    have more : ∃ r, S r ∧ ¬ r = p := Classical.byContradiction fun m =>
      no (.inr ⟨p, World.ext_group fun r => ⟨fun sr => Classical.byContradiction fun e =>
        m ⟨r, sr, e⟩, fun e => e ▸ sp⟩⟩)
    obtain ⟨p', r, _, e, sr, _, v⟩ := str (fun r => r = p) ⟨p, sp, rfl⟩ more
    subst e
    have : r = q := by
      have a := (flaps_under _ _).1 u
      have b := (flaps_under _ _).1 v
      have := q.isLt
      have := r.isLt
      exact Fin.ext (by omega)
    exact sq (this ▸ sr)
  · rintro (h | ⟨p, rfl⟩)
    · rintro A ⟨p, _, ap⟩ ⟨q, _, aq⟩
      refine Classical.byContradiction fun no => aq (all_round (hn := hn) ⟨p, ap⟩ (fun r t ar u =>
        Classical.byContradiction fun at' => no ⟨r, t, h r, ar, h t, at', u⟩) q)
    · rintro A ⟨q, rfl, aq⟩ ⟨r, rfl, ar⟩
      exact (ar aq).elim

/-- The same said with clumps: if any part is missing, the finest split has only single parts. -/
theorem falls_apart {parts : List P} (all : ∀ p, p ∈ parts) {W : World P}
    (h : ∀ S, W.Locked S → (∀ p, S p) ∨ ∃ p, S = fun q => q = p) {S : Group P}
    (miss : ∃ p, ¬ S p) {p : P} (hp : S p) : W.clump S p = fun q => q = p := by
  rcases h _ (World.clump_locked all hp) with k | ⟨q, k⟩
  · obtain ⟨q, nq⟩ := miss
    exact (nq (k q).1).elim
  · have := World.clump_self (W := W) hp
    rw [k] at this ⊢
    simp only at this
    rw [this]
