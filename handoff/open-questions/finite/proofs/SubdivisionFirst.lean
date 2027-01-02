-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import SubdivisionSafe

/-!
# Two additions to `SubdivisionSafe`

1. For positive widths the converse holds too. Ordinary inclusion and inclusion after cutting
   every band are equivalent, also for two stacks of tracks.
2. Records that stop at their first arrival at the top and never come back to the bottom are
   enough. If every such ordinary record of a stack of strict tracks solves another strict
   track, then so does every record, also after cutting the bands.
-/

namespace SubdivisionFirst

open SubdivisionSafe

universe u v

/-! ## Lengthening a record -/

section stretch
variable {V : Type u} {M : Mech V} {w : Nat → Nat}

/-- Replace each move by as many moves as its band has steps. The number is the height before
the record. -/
def stretch (w : Nat → Nat) : Nat → List Cmd → List Cmd
  | _, [] => []
  | h, .up :: t => List.replicate (w h) .up ++ stretch w (h+1) t
  | h, .down :: t => List.replicate (w (h-1)) .down ++ stretch w (h-1) t
  | h, c :: t => c :: stretch w h t

theorem plain_stretch {W h} (p : Plain W) : Plain (stretch w h W) := by
  induction W generalizing h with
  | nil => exact p
  | cons c t ih =>
    have pt : Plain t := fun d m => p d (List.mem_cons_of_mem _ m)
    rcases p c (List.mem_cons_self _ _) with rfl | rfl
    · exact plain_append (fun d m => .inl (List.eq_of_mem_replicate m)) (ih pt)
    · exact plain_append (fun d m => .inr (List.eq_of_mem_replicate m)) (ih pt)

theorem rise_inside {a b q} (h : M.up a b) : ∀ r k, 0 < k → k + r + 1 = w (M.level a) →
    (Run (Sub M w) (.inside a b k) (List.replicate (r+1) .up) q ↔ q = .station b) := by
  intro r
  induction r with
  | zero =>
    intro k p e
    constructor
    · intro x
      cases x with
      | cons s x =>
        cases s with
        | inner _ _ g => omega
        | leave _ _ _ => cases x; rfl
    · rintro rfl
      exact .cons (show SubUp M w _ _ from .leave h p e) (.nil _)
  | succ r ih =>
    intro k p e
    constructor
    · intro x
      cases x with
      | cons s x =>
        cases s with
        | inner _ _ g => exact (ih (k+1) (by omega) (by omega)).1 x
        | leave _ _ g => omega
    · intro x
      exact .cons (show SubUp M w _ _ from .inner h p (by omega))
        ((ih (k+1) (by omega) (by omega)).2 x)

theorem rise_station {a q} (pos : 0 < w (M.level a)) :
    Run (Sub M w) (.station a) (List.replicate (w (M.level a)) .up) q ↔
      ∃ b, M.up a b ∧ q = .station b := by
  obtain ⟨m, e⟩ : ∃ m, w (M.level a) = m + 1 := ⟨w (M.level a) - 1, by omega⟩
  rw [e]
  constructor
  · intro x
    cases x with
    | cons s x =>
      cases s with
      | cross h g =>
        have : m = 0 := by omega
        subst this
        cases x; exact ⟨_, h, rfl⟩
      | enter h g =>
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        exact ⟨_, h, (rise_inside h r 1 (by omega) (by omega)).1 x⟩
  · rintro ⟨b, h, rfl⟩
    cases m with
    | zero => exact .cons (show SubUp M w _ _ from .cross h e) (.nil _)
    | succ r =>
      exact .cons (show SubUp M w _ _ from .enter h (by omega))
        ((rise_inside h r 1 (by omega) (by omega)).2 rfl)

theorem fall_inside {a b q} (h : M.up a b) : ∀ k, k + 1 < w (M.level a) →
    (Run (Sub M w) (.inside a b (k+1)) (List.replicate (k+1) .down) q ↔ q = .station a) := by
  intro k
  induction k with
  | zero =>
    intro e
    constructor
    · intro x
      cases x with
      | cons s x =>
        have s : SubUp M w _ (.inside a b 1) := s
        cases s with
        | enter _ _ => cases x; rfl
        | inner _ p _ => exact absurd p (Nat.lt_irrefl _)
    · rintro rfl
      exact .cons (show SubUp M w _ _ from .enter h e) (.nil _)
  | succ k ih =>
    intro e
    constructor
    · intro x
      cases x with
      | cons s x =>
        have s : SubUp M w _ (.inside a b (k+1+1)) := s
        cases s with
        | inner _ p _ => exact (ih (by omega)).1 x
    · intro x
      exact .cons (show SubUp M w (.inside a b (k+1)) _ from .inner h (by omega) e)
        ((ih (by omega)).2 x)

theorem fall_station {b q} (pos : ∀ j, 0 < w j) :
    Run (Sub M w) (.station b) (List.replicate (w (M.level b - 1)) .down) q ↔
      ∃ a, M.up a b ∧ q = .station a := by
  obtain ⟨m, e⟩ : ∃ m, w (M.level b - 1) = m + 1 :=
    ⟨w (M.level b - 1) - 1, by have := pos (M.level b - 1); omega⟩
  rw [e]
  have same : ∀ {a}, M.up a b → w (M.level a) = m + 1 := by
    intro a h
    rw [M.rise _ _ h] at e
    exact e
  constructor
  · intro x
    cases x with
    | cons s x =>
      have s : SubUp M w _ (.station b) := s
      cases s with
      | cross h g =>
        have : m = 0 := by have := same h; omega
        subst this
        cases x; exact ⟨_, h, rfl⟩
      | @leave a _ k h p g =>
        have : k = m := by have := same h; omega
        subst this
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        exact ⟨_, h, (fall_inside h r (by omega)).1 x⟩
  · rintro ⟨a, h, rfl⟩
    have g := same h
    cases m with
    | zero => exact .cons (show SubUp M w _ _ from .cross h g) (.nil _)
    | succ r =>
      exact .cons (show SubUp M w (.inside a b (r+1)) _ from .leave h (by omega) g.symm)
        ((fall_inside h r (by omega)).2 rfl)

/-- The lengthened record does among the old stations exactly what the old record did. -/
theorem stretch_run (pos : ∀ j, 0 < w j) : ∀ {W} {a b : V}, Plain W →
    (Run M a W b ↔ Run (Sub M w) (.station a) (stretch w (M.level a) W) (.station b)) := by
  intro W
  induction W with
  | nil =>
    intro a b _
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; exact .nil _
  | cons c t ih =>
    intro a b p
    have pt : Plain t := fun d m => p d (List.mem_cons_of_mem _ m)
    rcases p c (List.mem_cons_self _ _) with rfl | rfl
    · constructor
      · intro h
        cases h with
        | cons s r =>
          have s : M.up _ _ := s
          have r := (ih pt).1 r
          rw [M.rise _ _ s] at r
          exact ((rise_station (pos _)).2 ⟨_, s, rfl⟩).append r
      · intro h
        obtain ⟨q, h1, h2⟩ := run_split h
        obtain ⟨d, s, rfl⟩ := (rise_station (pos _)).1 h1
        rw [← M.rise _ _ s] at h2
        exact .cons (show Step M .up a d from s) ((ih pt).2 h2)
    · constructor
      · intro h
        cases h with
        | @cons _ d _ _ _ s r =>
          have s : M.up d a := s
          have r := (ih pt).1 r
          have e : M.level d = M.level a - 1 := by rw [M.rise _ _ s]; rfl
          rw [e] at r
          exact ((fall_station pos).2 ⟨_, s, rfl⟩).append r
      · intro h
        obtain ⟨q, h1, h2⟩ := run_split h
        obtain ⟨d, s, rfl⟩ := (fall_station pos).1 h1
        have e : M.level a - 1 = M.level d := by rw [M.rise _ _ s]; rfl
        rw [e] at h2
        exact .cons (show Step M .down a d from s) ((ih pt).2 h2)

end stretch

/-- **Cutting the bands changes no comparison with a track.** -/
theorem subdivision_iff {ι : Type v} {V : ι → Type u} (S : ∀ i, Mech (V i)) (o : ι) (T : Path)
    (lv : ∀ i, (S i).level (S i).start = T.height 0) (w : Nat → Nat) (pos : ∀ j, 0 < w j) :
    (∀ W, Plain W → (∀ i, Solves (S i) W) → Solves T.mech W) ↔
    (∀ W, Plain W → (∀ i, Solves (Sub (S i) w) W) → Solves (Sub T.mech w) W) := by
  constructor
  · intro inc W _ h
    exact subdivision_adds_nothing S o T lv inc w W h
  · intro inc W p h
    have k := inc (stretch w (T.height 0) W) (plain_stretch p) fun i => by
      have := (stretch_run pos p).1 (h i)
      rw [lv i] at this
      exact this
    exact (stretch_run (M := T.mech) pos p).2 k

/-- **Two stacks of tracks.** One stack solves all records of the other before the bands are
cut exactly when it does so afterward. -/
theorem stacks_iff {ι : Type v} {κ : Type u} (S : ι → Path) (o : ι) (T : κ → Path)
    (lv : ∀ i k, (S i).height 0 = (T k).height 0) (w : Nat → Nat) (pos : ∀ j, 0 < w j) :
    (∀ W, Plain W → (∀ i, Solves (S i).mech W) → ∀ k, Solves (T k).mech W) ↔
    (∀ W, Plain W → (∀ i, Solves (Sub (S i).mech w) W) → ∀ k, Solves (Sub (T k).mech w) W) := by
  constructor
  · intro inc W p h k
    exact (subdivision_iff (fun i => (S i).mech) o (T k) (fun i => lv i k) w pos).1
      (fun W p h => inc W p h k) W p h
  · intro inc W p h k
    exact (subdivision_iff (fun i => (S i).mech) o (T k) (fun i => lv i k) w pos).2
      (fun W p h => inc W p h k) W p h

/-! ## Records that stop at the first arrival -/

/-- Only the two ends touch the outer heights `0` and `H`. -/
structure Strict (T : Path) (H : Nat) : Prop where
  bottom : T.height 0 = 0
  top : T.height T.last = H
  inner : ∀ i, 0 < i → i < T.last → 0 < T.height i ∧ T.height i < H

/-- Starting at height `h`, every height on the way lies strictly between `0` and `H`. -/
def Within (H : Nat) : Nat → List Cmd → Prop
  | h, [] => 0 < h ∧ h < H
  | h, .up :: t => (0 < h ∧ h < H) ∧ Within H (h+1) t
  | h, .down :: t => (0 < h ∧ h < H) ∧ Within H (h-1) t
  | h, _ :: t => (0 < h ∧ h < H) ∧ Within H h t

theorem within_here {H h W} (k : Within H h W) : 0 < h ∧ h < H := by
  cases W with
  | nil => exact k
  | cons c t => cases c <;> exact k.1

/-- The track without its two end stations. -/
def trim (T : Path) : Path where
  last := T.last - 2
  height i := T.height (i+1)
  unit := fun i h => T.unit (i+1) (by omega)

section first
variable {H : Nat} {T : Path}

theorem long (two : 2 ≤ H) (s : Strict T H) : 2 ≤ T.last := by
  have b := s.bottom
  have t := s.top
  rcases Nat.lt_or_ge T.last 2 with h | h
  · have : T.last = 0 ∨ T.last = 1 := by omega
    rcases this with e | e
    · rw [e] at t; omega
    · have u := T.unit 0 (by omega)
      rw [e] at t
      simp only [Nat.zero_add] at u
      omega
  · exact h

theorem first_height (two : 2 ≤ H) (s : Strict T H) : T.height 1 = 1 := by
  have := long two s
  have u := T.unit 0 (by omega)
  have b := s.bottom
  simp only [Nat.zero_add] at u
  omega

theorem last_height (two : 2 ≤ H) (s : Strict T H) : T.height (T.last - 1) + 1 = H := by
  have l := long two s
  have u := T.unit (T.last - 1) (by omega)
  have t := s.top
  have i := s.inner (T.last - 1) (by omega) (by omega)
  have e : T.last - 1 + 1 = T.last := by omega
  rw [e] at u
  omega

theorem height_zero (two : 2 ≤ H) (s : Strict T H) {i} (b : i ≤ T.last) (h : T.height i = 0) :
    i = 0 := by
  have t := s.top
  rcases Nat.eq_or_lt_of_le b with e | e
  · subst e; omega
  · rcases Nat.eq_zero_or_pos i with z | p
    · exact z
    · have := s.inner i p e; omega

theorem height_top (two : 2 ≤ H) (s : Strict T H) {i} (b : i ≤ T.last) (h : T.height i = H) :
    i = T.last := by
  have t := s.bottom
  rcases Nat.eq_or_lt_of_le b with e | e
  · exact e
  · rcases Nat.eq_zero_or_pos i with z | p
    · subst z; omega
    · have := s.inner i p e; omega

theorem trim_up {i j} (l : 2 ≤ T.last) (h : (trim T).mech.up i j) :
    T.mech.up (i+1) (j+1) := by
  obtain ⟨a, b, c, d⟩ := h
  have a : i ≤ T.last - 2 := a
  have b : j ≤ T.last - 2 := b
  exact ⟨by omega, by omega, by omega, d⟩

theorem up_trim {i j} (a : i + 1 < T.last) (b : j + 1 < T.last) (h : T.mech.up (i+1) (j+1)) :
    (trim T).mech.up i j := by
  obtain ⟨_, _, c, d⟩ := h
  exact ⟨show i ≤ T.last - 2 by omega, show j ≤ T.last - 2 by omega, by omega, d⟩

theorem trim_run (l : 2 ≤ T.last) {i j U} (p : Plain U) (r : Run (trim T).mech i U j) :
    Run T.mech (i+1) U (j+1) := by
  induction r with
  | nil => exact .nil _
  | cons s _ ih =>
    have pt : Plain _ := fun d m => p d (List.mem_cons_of_mem _ m)
    rcases p _ (List.mem_cons_self _ _) with rfl | rfl
    · exact .cons (show Step T.mech .up _ _ from trim_up l s) (ih pt)
    · exact .cons (show Step T.mech .down _ _ from trim_up l s) (ih pt)

theorem trim_within (s : Strict T H) (l : 2 ≤ T.last) {i j U} (p : Plain U)
    (r : Run (trim T).mech i U j) (b : i ≤ T.last - 2) : Within H (T.height (i+1)) U := by
  induction r with
  | nil => exact s.inner _ (by omega) (by omega)
  | @cons a d _ c _ e _ ih =>
    have pt : Plain _ := fun d m => p d (List.mem_cons_of_mem _ m)
    have here := s.inner (a+1) (by omega) (by omega)
    rcases p _ (List.mem_cons_self _ _) with rfl | rfl
    · have e : (trim T).mech.up a d := e
      have g : T.height (d+1) = T.height (a+1) + 1 := e.2.2.2
      have k := ih pt e.2.1
      rw [g] at k
      exact ⟨here, k⟩
    · have e : (trim T).mech.up d a := e
      have g : T.height (a+1) = T.height (d+1) + 1 := e.2.2.2
      have k := ih pt e.1
      refine ⟨here, ?_⟩
      rw [g]; exact k

theorem strip (s : Strict T H) {i' j' U} (p : Plain U) (r : Run T.mech i' U j') :
    ∀ i, i' = i + 1 → i + 1 < T.last → Within H (T.height i') U →
      ∃ j, j' = j + 1 ∧ Run (trim T).mech i U j := by
  have bot := s.bottom
  have top := s.top
  induction r with
  | nil => intro i e _ _; exact ⟨i, e, .nil _⟩
  | @cons a d _ c _ e _ ih =>
    intro i eq b k
    subst eq
    have pt : Plain _ := fun d m => p d (List.mem_cons_of_mem _ m)
    have inside : d ≤ T.last → 0 < T.height d ∧ T.height d < H → ∃ x, d = x + 1 ∧ x + 1 < T.last := by
      intro le h
      have n0 : d ≠ 0 := by intro z; subst z; omega
      have n1 : d ≠ T.last := by intro z; subst z; omega
      exact ⟨d - 1, by omega, by omega⟩
    rcases p _ (List.mem_cons_self _ _) with rfl | rfl
    · have e : T.mech.up (i+1) d := e
      have g := e.2.2.2
      have k := k.2
      rw [← g] at k
      obtain ⟨x, rfl, bx⟩ := inside e.2.1 (within_here k)
      obtain ⟨j, e1, r1⟩ := ih pt x rfl bx k
      exact ⟨j, e1, .cons (show Step (trim T).mech .up _ _ from up_trim b bx e) r1⟩
    · have e : T.mech.up d (i+1) := e
      have g := e.2.2.2
      have k : Within H (T.height (i+1) - 1) _ := k.2
      rw [g, Nat.add_sub_cancel] at k
      obtain ⟨x, rfl, bx⟩ := inside e.1 (within_here k)
      obtain ⟨j, e1, r1⟩ := ih pt x rfl bx k
      exact ⟨j, e1, .cons (show Step (trim T).mech .down _ _ from up_trim bx b e) r1⟩

theorem up_first (two : 2 ≤ H) (s : Strict T H) : T.mech.up 0 1 := by
  have := long two s
  have := first_height two s
  have := s.bottom
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem up_last (two : 2 ≤ H) (s : Strict T H) : T.mech.up (T.last - 1) T.last := by
  have := long two s
  have := last_height two s
  have := s.top
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- First-arrival records of a strict track are the free records of its inner part. -/
theorem trim_solves (two : 2 ≤ H) (s : Strict T H) {U} (p : Plain U) :
    Solves (trim T).mech U ↔ Within H 1 U ∧ Solves T.mech (.up :: (U ++ [.up])) := by
  have l := long two s
  constructor
  · intro r
    have w : Within H (T.height (0+1)) U := trim_within s l p r (Nat.zero_le _)
    rw [Nat.zero_add, first_height two s] at w
    refine ⟨w, .cons (show Step T.mech .up 0 1 from up_first two s) ?_⟩
    have r := trim_run l p r
    have e : (trim T).last + 1 = T.last - 1 := by show T.last - 2 + 1 = _; omega
    have r : Run T.mech 1 U ((trim T).last + 1) := r
    rw [e] at r
    exact r.append (run_one (show Step T.mech .up _ _ from up_last two s))
  · rintro ⟨w, r⟩
    cases r with
    | @cons _ d _ _ _ e r =>
      have e : T.mech.up 0 d := e
      have d1 : d = 1 := by have := e.2.2.1; omega
      subst d1
      obtain ⟨y, r1, r2⟩ := run_split r
      have r2 : T.mech.up y T.last := run_one_inv r2
      rw [← first_height two s] at w
      obtain ⟨j, rfl, r3⟩ := strip s p r1 0 rfl (by omega) w
      have : j = T.last - 2 := by have := r2.2.2.1; have := r2.1; omega
      subst this
      exact r3

end first

section joint
variable {ι : Type v} {S : ι → Path} {o : ι} {T : Path} {H : Nat}

def shift (u : ι → Nat) : ι → Nat := fun i => u i + 1

theorem conn_member {u : ι → Nat} (h : Conn (Joint (fun i => (trim (S i)).mech) o) u) (i : ι) :
    Conn (trim (S i)).mech (u i) := by
  obtain ⟨Q, q, r⟩ := h
  exact ⟨Q, q, run_joint r i⟩

theorem conn_bound {u : ι → Nat} (h : Conn (Joint (fun i => (trim (S i)).mech) o) u) (i : ι) :
    u i ≤ (S i).last - 2 := by
  obtain ⟨Q, _, r⟩ := conn_member h i
  exact run_le r (Nat.zero_le _)

theorem conn_height (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) {u : ι → Nat}
    (h : Conn (Joint (fun i => (trim (S i)).mech) o) u) (i : ι) :
    (S i).height (u i + 1) = (S o).height (u o + 1) := by
  obtain ⟨Q, _, r⟩ := h
  have := run_level (run_joint r i) (run_joint r o)
    (show (S i).height (0+1) = (S o).height (0+1) by
      rw [Nat.zero_add, first_height two (s i), first_height two (s o)])
  exact this

/-- One ordinary move from an inner joint position. -/
theorem leave_inner (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) {u b : ι → Nat} {c}
    (h : Conn (Joint (fun i => (trim (S i)).mech) o) u) (p : c = .up ∨ c = .down)
    (e : Step (Joint (fun i => (S i).mech) o) c (shift u) b) :
    (b = (fun _ => 0) ∧ c = .down ∧ u = fun _ => 0) ∨
    (b = (fun i => (S i).last) ∧ c = .up ∧ u = fun i => (S i).last - 2) ∨
    ∃ u', Step (Joint (fun i => (trim (S i)).mech) o) c u u' ∧ b = shift u' := by
  have bd := conn_bound h
  have hh := conn_height two s h
  have lg := fun i => long two (s i)
  have inner : ∀ i, 0 < (S i).height (u i + 1) ∧ (S i).height (u i + 1) < H := fun i =>
    (s i).inner _ (by omega) (by have := bd i; have := lg i; omega)
  rcases p with rfl | rfl
  · have e : ∀ i, (S i).mech.up (u i + 1) (b i) := e
    have hb : ∀ i, (S i).height (b i) = (S o).height (u o + 1) + 1 := fun i => by
      rw [← hh i]; exact (e i).2.2.2
    by_cases z : (S o).height (u o + 1) + 1 = H
    · have be : ∀ i, b i = (S i).last := fun i =>
        height_top two (s i) (e i).2.1 ((hb i).trans z)
      refine .inr (.inl ⟨funext be, rfl, funext fun i => ?_⟩)
      have := (e i).2.2.1
      have := be i
      have := bd i
      have := lg i
      omega
    · have nb : ∀ i, b i ≠ 0 ∧ b i ≠ (S i).last := fun i => by
        have h1 := hb i
        have h2 := (s i).bottom
        have h3 := (s i).top
        constructor
        · intro k; rw [k] at h1; omega
        · intro k; rw [k] at h1; omega
      have hs : b = shift fun i => b i - 1 := funext fun i => by
        have := (nb i).1
        show b i = b i - 1 + 1
        omega
      refine .inr (.inr ⟨fun i => b i - 1, fun i => ?_, hs⟩)
      have k := e i
      have l := (nb i)
      have le := k.2.1
      have eq : b i = b i - 1 + 1 := by omega
      rw [eq] at k
      have lt : b i - 1 + 1 < (S i).last := by omega
      exact up_trim (by have := bd i; have := lg i; omega) lt k
  · have e : ∀ i, (S i).mech.up (b i) (u i + 1) := e
    have hb : ∀ i, (S i).height (b i) + 1 = (S o).height (u o + 1) := fun i => by
      rw [← hh i]; exact (e i).2.2.2.symm
    by_cases z : (S o).height (u o + 1) = 1
    · have be : ∀ i, b i = 0 := fun i =>
        height_zero two (s i) (e i).1 (by have := hb i; omega)
      refine .inl ⟨funext be, rfl, funext fun i => ?_⟩
      have := (e i).2.2.1
      have := be i
      omega
    · have nb : ∀ i, b i ≠ 0 ∧ b i ≠ (S i).last := fun i => by
        have h1 := hb i
        have h2 := (s i).bottom
        have h3 := (s i).top
        have h4 := inner o
        constructor
        · intro k; rw [k] at h1; omega
        · intro k; rw [k] at h1; omega
      have hs : b = shift fun i => b i - 1 := funext fun i => by
        have := (nb i).1
        show b i = b i - 1 + 1
        omega
      refine .inr (.inr ⟨fun i => b i - 1, fun i => ?_, hs⟩)
      have k := e i
      have l := (nb i)
      have le := k.1
      have eq : b i = b i - 1 + 1 := by omega
      rw [eq] at k
      have lt : b i - 1 + 1 < (S i).last := by omega
      exact up_trim lt (by have := bd i; have := lg i; omega) k

theorem leave_start (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) {b : ι → Nat} {c}
    (p : c = .up ∨ c = .down) (e : Step (Joint (fun i => (S i).mech) o) c (fun _ => 0) b) :
    c = .up ∧ b = shift fun _ => 0 := by
  rcases p with rfl | rfl
  · refine ⟨rfl, funext fun i => ?_⟩
    have h : b i = 0 + 1 ∨ 0 = b i + 1 := (e i).2.2.1
    show b i = 0 + 1
    omega
  · have h := (e o).2.2.2
    have h : (S o).height 0 = (S o).height (b o) + 1 := h
    have := (s o).bottom
    omega

theorem leave_goal (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) {b : ι → Nat} {c}
    (p : c = .up ∨ c = .down)
    (e : Step (Joint (fun i => (S i).mech) o) c (fun i => (S i).last) b) :
    c = .down ∧ b = shift fun i => (S i).last - 2 := by
  rcases p with rfl | rfl
  · obtain ⟨_, h1, h2, h3⟩ := e o
    have h3 : (S o).height (b o) = (S o).height (S o).last + 1 := h3
    have := (s o).top
    rcases Nat.eq_or_lt_of_le h1 with k | k
    · rw [k] at h3; omega
    · rcases Nat.eq_zero_or_pos (b o) with z | z
      · rw [z, (s o).bottom] at h3; omega
      · have := (s o).inner _ z k; omega
  · refine ⟨rfl, funext fun i => ?_⟩
    have h1 : (S i).last = b i + 1 ∨ b i = (S i).last + 1 := (e i).2.2.1
    have h2 : b i ≤ (S i).last := (e i).1
    have := long two (s i)
    show b i = (S i).last - 2 + 1
    omega

theorem inner_alive (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) {v g : ι → Nat} {W} (p : Plain W)
    (r : Run (Joint (fun i => (S i).mech) o) v W g) (hg : g = fun i => (S i).last)
    (h : v = (fun _ => 0) ∨ ∃ u, Conn (Joint (fun i => (trim (S i)).mech) o) u ∧ v = shift u) :
    Conn (Joint (fun i => (trim (S i)).mech) o) (fun i => (S i).last - 2) := by
  induction r with
  | nil a =>
    subst hg
    have l := long two (s o)
    rcases h with h | ⟨u, c, h⟩
    · have := congrFun h o
      have : (S o).last = 0 := this
      omega
    · have h := congrFun h o
      have h : (S o).last = u o + 1 := h
      have := conn_bound c o
      omega
  | cons e _ ih =>
    have pt : Plain _ := fun d m => p d (List.mem_cons_of_mem _ m)
    have pc := p _ (List.mem_cons_self _ _)
    rcases h with rfl | ⟨u, c, rfl⟩
    · exact ih pt hg (.inr ⟨_, conn_start, (leave_start two s pc e).2⟩)
    · rcases leave_inner two s c pc e with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨u', e', rfl⟩
      · exact ih pt hg (.inl rfl)
      · exact c
      · exact ih pt hg (.inr ⟨u', conn_step c pc e', rfl⟩)

/-- **First arrivals are enough.** -/
theorem first_arrival_enough (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) (o : ι) (t : Strict T H)
    (inc : ∀ U, Plain U → Within H 1 U → (∀ i, Solves (S i).mech (.up :: (U ++ [.up]))) →
      Solves T.mech (.up :: (U ++ [.up])))
    (W : List Cmd) (p : Plain W) (h : ∀ i, Solves (S i).mech W) : Solves T.mech W := by
  have inc' : ∀ U, Plain U → Solves (Joint (fun i => (trim (S i)).mech) o) U →
      Solves (trim T).mech U := by
    intro U q r
    have k := fun i => (trim_solves two (s i) q).1 (solves_joint.1 r i)
    exact (trim_solves two t q).2 ⟨(k o).1, inc U q (k o).1 fun i => (k i).2⟩
  have r : Run (Joint (fun i => (S i).mech) o) (fun _ => 0) W (fun i => (S i).last) :=
    joint_run h
  have alive := inner_alive two s p r rfl (.inl rfl)
  obtain ⟨f, f0, f1, _, ed⟩ := path_map inc'
    (show (S o).height (0+1) = T.height (0+1) by
      rw [Nat.zero_add, first_height two (s o), first_height two t]) alive
  have f0 : f (fun _ => 0) = 0 := f0
  have f1 : f (fun i => (S i).last - 2) = T.last - 2 := f1
  have lt := long two t
  have sim : ∀ {v g W}, Run (Joint (fun i => (S i).mech) o) v W g → Plain W → ∀ x,
      ((v = (fun _ => 0) ∧ x = 0) ∨ (v = (fun i => (S i).last) ∧ x = T.last) ∨
        ∃ u, Conn (Joint (fun i => (trim (S i)).mech) o) u ∧ v = shift u ∧ x = f u + 1) →
      ∃ y, Run T.mech x W y ∧
      ((g = (fun _ => 0) ∧ y = 0) ∨ (g = (fun i => (S i).last) ∧ y = T.last) ∨
        ∃ u, Conn (Joint (fun i => (trim (S i)).mech) o) u ∧ g = shift u ∧ y = f u + 1) := by
    intro v g W r
    induction r with
    | nil => intro _ x h; exact ⟨x, .nil _, h⟩
    | @cons a b _ c _ e _ ih =>
      intro p x h
      have pt : Plain _ := fun d m => p d (List.mem_cons_of_mem _ m)
      have pc := p _ (List.mem_cons_self _ _)
      have one : ∃ z, Step T.mech c x z ∧
          ((b = (fun _ => 0) ∧ z = 0) ∨ (b = (fun i => (S i).last) ∧ z = T.last) ∨
          ∃ u, Conn (Joint (fun i => (trim (S i)).mech) o) u ∧ b = shift u ∧ z = f u + 1) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, cu, rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := leave_start two s pc e
          exact ⟨1, up_first two t, .inr (.inr ⟨_, conn_start, rfl, by
            show 1 = f (fun _ => 0) + 1
            rw [f0]⟩)⟩
        · obtain ⟨rfl, rfl⟩ := leave_goal two s pc e
          exact ⟨T.last - 1, up_last two t, .inr (.inr ⟨_, alive, rfl, by rw [f1]; omega⟩)⟩
        · rcases leave_inner two s cu pc e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨u', e', rfl⟩
          · refine ⟨0, ?_, .inl ⟨rfl, rfl⟩⟩
            rw [f0]; exact up_first two t
          · refine ⟨T.last, ?_, .inr (.inl ⟨rfl, rfl⟩)⟩
            have : T.last - 2 + 1 = T.last - 1 := by omega
            rw [f1, this]; exact up_last two t
          · have cu' := conn_step cu pc e'
            refine ⟨f u' + 1, ?_, .inr (.inr ⟨u', cu', rfl, rfl⟩)⟩
            rcases pc with rfl | rfl
            · exact trim_up lt (ed u u' cu e')
            · exact trim_up lt (ed u' u cu' e')
      obtain ⟨z, s1, h1⟩ := one
      obtain ⟨y, s2, h2⟩ := ih pt z h1
      exact ⟨y, .cons s1 s2, h2⟩
  obtain ⟨y, r, h⟩ := sim r p 0 (.inl ⟨rfl, rfl⟩)
  have l := long two (s o)
  rcases h with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨u, cu, h, _⟩
  · have h : (S o).last = 0 := congrFun h o
    omega
  · exact r
  · have h : (S o).last = u o + 1 := congrFun h o
    have := conn_bound cu o
    omega

/-- Compare two strict stacks by ordinary records that stop at the first arrival. What holds
for them holds for every record after the bands have been cut. -/
theorem first_arrival_subdivision (two : 2 ≤ H) (s : ∀ i, Strict (S i) H) (o : ι)
    (t : Strict T H)
    (inc : ∀ U, Plain U → Within H 1 U → (∀ i, Solves (S i).mech (.up :: (U ++ [.up]))) →
      Solves T.mech (.up :: (U ++ [.up])))
    (w : Nat → Nat) (W : List Cmd) (h : ∀ i, Solves (Sub (S i).mech w) W) :
    Solves (Sub T.mech w) W :=
  subdivision_adds_nothing (fun i => (S i).mech) o T
    (fun i => show (S i).height 0 = T.height 0 by rw [(s i).bottom, t.bottom])
    (first_arrival_enough two s o t inc) w W h

end joint

end SubdivisionFirst

#print axioms SubdivisionFirst.stacks_iff
#print axioms SubdivisionFirst.first_arrival_subdivision
