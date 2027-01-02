-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace PaperLayers

open Motion (Listed)

/-! ### The drawing

Every pair that is looked at is a low and a high face over its own place. Let `F` list the settings
that are forbidden. Each of them gets a ring, a stack of `2 n` faces over one place. The order of
neighbors in the ring is tied to the order of a pair that is looked at. Two folds do this. The
first face of the pair is joined to one neighbor while the second face goes on, and then the second
face is joined to the other neighbor while the first neighbor goes on. In a ring not all neighbors
can go up and not all can go down. This forbids the setting and the setting turned over. -/

section drawing
variable {n k : Nat}

inductive Leaf (n k : Nat) | low (v : Fin n) | high (v : Fin n) | ring (j : Fin k) (t : Fin (n + n))

inductive Spot (n k : Nat)
  | home (v : Fin n) | stack (j : Fin k) | link (j : Fin k) (t : Fin (n + n))

/-- The pair that the ring looks at here. -/
def var (t : Fin (n + n)) : Fin n := ⟨t.1 % n, Nat.mod_lt _ (by have := t.2; omega)⟩

def after (t : Fin (n + n)) : Fin (n + n) :=
  ⟨nx (n + n) t.1, by have := t.2; unfold nx; split <;> omega⟩

theorem after_ne (t : Fin (n + n)) : t ≠ after t := by
  intro e
  have h := congrArg Fin.val e
  have := t.2
  simp only [after, nx] at h
  split at h <;> omega

def first (F : Fin k → Fin n → Bool) (j : Fin k) (t : Fin (n + n)) : Leaf n k :=
  if F j (var t) then .low (var t) else .high (var t)

def second (F : Fin k → Fin n → Bool) (j : Fin k) (t : Fin (n + n)) : Leaf n k :=
  if F j (var t) then .high (var t) else .low (var t)

theorem first_ring (F : Fin k → Fin n → Bool) (j i t s) : first F j t ≠ .ring i s := by
  unfold first
  split <;> simp

theorem second_ring (F : Fin k → Fin n → Bool) (j i t s) : second F j t ≠ .ring i s := by
  unfold second
  split <;> simp

theorem first_second (F : Fin k → Fin n → Bool) (j t) : first F j t ≠ second F j t := by
  unfold first second
  split <;> simp

def everyFin (m : Nat) : List (Fin m) := (List.range m).attach.map fun i =>
  ⟨i.1, List.mem_range.1 i.2⟩

theorem mem_everyFin {m : Nat} (i : Fin m) : i ∈ everyFin m :=
  List.mem_map.2 ⟨⟨i.1, List.mem_range.2 i.2⟩, List.mem_attach _ _, rfl⟩

def leavesAt (F : Fin k → Fin n → Bool) : Spot n k → List (Leaf n k)
  | .home v => [.low v, .high v]
  | .stack j => (everyFin (n + n)).map (.ring j)
  | .link j t => [first F j t, second F j t, .ring j t, .ring j (after t)]

/-- Two faces joined at a border. -/
def Joined (F : Fin k → Fin n → Bool) : Fin k × Fin (n + n) × Bool → Leaf n k → Leaf n k → Prop
  | (j, t, false), a, b => (a = first F j t ∧ b = .ring j t) ∨ (b = first F j t ∧ a = .ring j t)
  | (j, t, true), a, b =>
    (a = second F j t ∧ b = .ring j (after t)) ∨ (b = second F j t ∧ a = .ring j (after t))

/-- The face that goes on beyond a border. -/
def Goes (F : Fin k → Fin n → Bool) : Fin k × Fin (n + n) × Bool → Leaf n k → Prop
  | (j, t, false), a => a = second F j t
  | (j, t, true), a => a = .ring j t

/-- The sheets that forbid the settings of `F` and the same settings turned over. -/
def drawing (F : Fin k → Fin n → Bool) : Sheets where
  Face := Leaf n k
  Place := Spot n k
  Border := Fin k × Fin (n + n) × Bool
  faces := leavesAt F
  side e := .link e.1 e.2.1
  fold := Joined F
  through := Goes F
  fold_here := by
    rintro ⟨j, t, b⟩ x y h
    cases b <;> rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [leavesAt, h]
  fold_back := by
    rintro ⟨j, t, b⟩ x y h
    cases b <;> exact h.symm
  fold_two := by
    rintro ⟨j, t, b⟩ x h
    cases b <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      first
        | exact first_ring F _ _ _ _ (h.symm.trans h')
        | exact second_ring F _ _ _ _ (h.symm.trans h')
  fold_one := by
    rintro ⟨j, t, b⟩ x y z h h'
    cases b <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      first
        | exact h2.trans h4.symm
        | exact h1.trans h3.symm
        | exact absurd (h1.symm.trans h4) (first_ring F _ _ _ _)
        | exact absurd (h3.symm.trans h2) (first_ring F _ _ _ _)
        | exact absurd (h1.symm.trans h4) (second_ring F _ _ _ _)
        | exact absurd (h3.symm.trans h2) (second_ring F _ _ _ _)
  through_here := by
    rintro ⟨j, t, b⟩ x h
    cases b <;> simp only [Goes] at h <;> simp [leavesAt, h]
  through_free := by
    rintro ⟨j, t, b⟩ x y h h'
    cases b <;> simp only [Goes] at h <;> rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact first_second F j t (h1.symm.trans h)
    · exact second_ring F _ _ _ _ (h.symm.trans h1)
    · exact second_ring F _ _ _ _ (h1.symm.trans h)
    · have h1 : x = Leaf.ring j (after t) := h1
      rw [h] at h1
      injection h1 with _ h1
      exact after_ne t h1

theorem drawing_finite (F : Fin k → Fin n → Bool) : (drawing F).Finite := by
  have pair : ∀ (j : Fin k) (t : Fin (n + n)), (j, t) ∈ (everyFin k).bind fun j =>
      (everyFin (n + n)).map fun t => (j, t) := fun j t =>
    List.mem_bind.2 ⟨j, mem_everyFin j, List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩⟩
  refine ⟨⟨⟨(everyFin n).map .low ++ ((everyFin n).map .high ++
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => .ring q.1 q.2), ?_⟩⟩,
    ⟨⟨(everyFin n).map .home ++ ((everyFin k).map .stack ++
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => .link q.1 q.2), ?_⟩⟩,
    ⟨⟨(((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => (q.1, q.2, false)) ++
      (((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => (q.1, q.2, true)), ?_⟩⟩⟩
  · intro a
    cases a with
    | low v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩)
    | high v => exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩))
    | ring j t => exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩))
  · intro a
    cases a with
    | home v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩)
    | stack v => exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩))
    | link j t => exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩))
  · rintro ⟨j, t, b⟩
    cases b
    · exact List.mem_append_left _ (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩)

/-- The two folds tie the order of neighbors in the ring to the pair. -/
theorem tied {F : Fin k → Fin n → Bool} (s : (drawing F).State) (j t) :
    s.Below (first F j t) (second F j t) ↔
      s.Below (Leaf.ring j t) (Leaf.ring j (after t)) := by
  have h1 : first F j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h2 : second F j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h3 : Leaf.ring j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h4 : Leaf.ring j (after t) ∈ (drawing F).faces (.link j t) := by
    simp [drawing, leavesAt]
  rw [s.below_iff h1 h2, s.below_iff h3 h4]
  have a1 := s.pass (j, t, false) (first F j t) (.ring j t) (second F j t) (.inl ⟨rfl, rfl⟩) rfl
  have a2 := s.pass (j, t, false) (.ring j t) (first F j t) (second F j t) (.inr ⟨rfl, rfl⟩) rfl
  have b1 := s.pass (j, t, true) (second F j t) (.ring j (after t)) (.ring j t)
    (.inl ⟨rfl, rfl⟩) rfl
  have b2 := s.pass (j, t, true) (.ring j (after t)) (second F j t) (.ring j t)
    (.inr ⟨rfl, rfl⟩) rfl
  have n1 := s.apart _ _ _ h1 h2 (first_second F j t)
  have n2 := s.apart _ _ _ h3 h4 (fun e => after_ne t (by injection e))
  have n3 := s.apart _ _ _ h2 h3 (second_ring F _ _ _ _)
  have e1 : (drawing F).side (j, t, false) = Spot.link j t := rfl
  have e2 : (drawing F).side (j, t, true) = Spot.link j t := rfl
  rw [e1] at a1 a2
  rw [e2] at b1 b2
  omega

/-- A walk around the whole ring can't only go up. -/
theorem no_circle {m : Nat} (pos : 0 < m) (g : Nat → Int) (up : ∀ i, i < m → g i < g (nx m i)) :
    False := by
  have climb : ∀ i, i < m → g 0 ≤ g i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := up i (by omega)
      have e : nx m i = i + 1 := by unfold nx; split <;> omega
      rw [e] at h2
      omega
  have h1 := climb (m - 1) (by omega)
  have h2 := up (m - 1) (by omega)
  have e : nx m (m - 1) = 0 := by unfold nx; split <;> omega
  rw [e] at h2
  omega

/-- Finitely many numbers lie between two numbers. -/
theorem bounded {α : Type} (f : α → Int) : ∀ l : List α, ∃ M : Int, 0 < M ∧
    ∀ a ∈ l, -M < f a ∧ f a < M
  | [] => ⟨1, by decide, fun _ m => absurd m (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨M, pos, h⟩ := bounded f l
    refine ⟨M + (f a).natAbs, by omega, fun b m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h b m; omega

/-- The drawing shows exactly the settings that are neither in the list nor turned over in it. -/
theorem drawing_shows (pos : 0 < n) (F : Fin k → Fin n → Bool) :
    (drawing F).Shows (Leaf.low (k := k)) Leaf.high fun y => ∀ j, y ≠ F j ∧ y ≠ flip (F j) := by
  have home : ∀ v, Leaf.low v ∈ (drawing F).faces (.home v) ∧
      Leaf.high v ∈ (drawing F).faces (.home v) := fun v => by simp [drawing, leavesAt]
  have over : ∀ v, (drawing F).Overlap (Leaf.low v) (Leaf.high v) := fun v =>
    ⟨fun e => Leaf.noConfusion e, _, (home v).1, (home v).2⟩
  refine ⟨over, fun y => ⟨fun ok => ?_, fun ⟨s, same⟩ j => ?_⟩⟩
  · -- heights for an allowed setting
    have rings : ∀ j, ∃ g : Nat → Int, (∀ a b, a < n + n → b < n + n → a ≠ b → g a ≠ g b) ∧
        ∀ i, i < n + n → (g i < g (nx (n + n) i) ↔
          (if h : i < n + n then y (var ⟨i, h⟩) == F j (var ⟨i, h⟩) else false) = true) := by
      intro j
      have vr : ∀ v : Fin n, ∃ h : v.1 < n + n, var ⟨v.1, h⟩ = v := fun v =>
        ⟨by omega, Fin.ext (Nat.mod_eq_of_lt v.2)⟩
      refine ring_heights (by omega) _ ?_ ?_
      · refine Classical.byContradiction fun no => (ok j).2 (funext fun v => ?_)
        obtain ⟨h, e⟩ := vr v
        refine Classical.byContradiction fun ne => no ⟨v.1, h, ?_⟩
        rw [dif_pos h, e]
        revert ne
        simp only [flip]
        cases y v <;> cases F j v <;> simp
      · refine Classical.byContradiction fun no => (ok j).1 (funext fun v => ?_)
        obtain ⟨h, e⟩ := vr v
        refine Classical.byContradiction fun ne => no ⟨v.1, h, ?_⟩
        rw [dif_pos h, e]
        revert ne
        cases y v <;> cases F j v <;> simp
    let g := fun j => (rings j).choose
    have gi : ∀ j, _ := fun j => (rings j).choose_spec.1
    have gu : ∀ j, _ := fun j => (rings j).choose_spec.2
    obtain ⟨M, Mpos, inside⟩ := bounded (fun q : Fin k × Fin (n + n) => g q.1 q.2.1)
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t))
    have inside : ∀ j (t : Fin (n + n)), -M < g j t.1 ∧ g j t.1 < M := fun j t =>
      inside (j, t) (List.mem_bind.2 ⟨j, mem_everyFin j, List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩⟩)
    let h : Leaf n k → Int
      | .low v => if y v then -M else M
      | .high v => if y v then M else -M
      | .ring j t => g j t.1
    have hf : ∀ j t, h (first F j t) = if y (var t) == F j (var t) then -M else M := by
      intro j t
      unfold first
      cases F j (var t) <;> cases e' : y (var t) <;> simp [h, e']
    have hs : ∀ j t, h (second F j t) = if y (var t) == F j (var t) then M else -M := by
      intro j t
      unfold second
      cases F j (var t) <;> cases e' : y (var t) <;> simp [h, e']
    have hr : ∀ j (t : Fin (n + n)), h (.ring j t) < h (.ring j (after t)) ↔
        (y (var t) == F j (var t)) = true := by
      intro j t
      have := gu j t.1 t.2
      rw [dif_pos t.2] at this
      exact this
    have hi : ∀ j (t u : Fin (n + n)), t ≠ u → h (.ring j t) ≠ h (.ring j u) := fun j t u ne =>
      gi j t.1 u.1 t.2 u.2 fun e => ne (Fin.ext e)
    have hm : ∀ j (t : Fin (n + n)), -M < h (.ring j t) ∧ h (.ring j t) < M := inside
    have only : ∀ {e a b c d}, Joined F e a b → Joined F e c d → a = c ∨ a = d := by
      rintro ⟨j, t, b⟩ a b' c d p q
      cases b <;> rcases p with ⟨p, _⟩ | ⟨_, p⟩ <;> rcases q with ⟨q, q'⟩ | ⟨q, q'⟩ <;>
        first
          | exact .inl (p.trans q.symm)
          | exact .inr (p.trans q.symm)
          | exact .inl (p.trans q'.symm)
          | exact .inr (p.trans q'.symm)
    have other : ∀ {e a b c d}, Joined F e a b → Joined F e c d → a = d → b = c := by
      intro e a b c d p q r
      exact (drawing F).fold_one e a b c p (r ▸ (drawing F).fold_back e c d q)
    refine ⟨⟨fun _ => h, ?_, fun _ _ _ _ _ _ _ _ lt => lt, ?_, ?_⟩, fun v => ?_⟩
    · intro p a b ha hb ne
      cases p with
      | home v =>
        have ha : a ∈ [Leaf.low v, Leaf.high v] := ha
        have hb : b ∈ [Leaf.low v, Leaf.high v] := hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first
            | exact absurd rfl ne
            | (simp only [h]; cases y v <;> simp <;> omega)
      | stack j =>
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 hb
        exact hi j t u fun e => ne (by rw [e])
      | link j t =>
        have ha : a ∈ [first F j t, second F j t, .ring j t, .ring j (after t)] := ha
        have hb : b ∈ [first F j t, second F j t, .ring j t, .ring j (after t)] := hb
        have x1 := hf j t
        have x2 := hs j t
        have x3 := hm j t
        have x4 := hm j (after t)
        have x5 := hi j _ _ (after_ne t)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        show h a ≠ h b
        by_cases c : (y (var t) == F j (var t)) = true
        · rw [if_pos c] at x1 x2
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl ne
              | omega
        · rw [if_neg c] at x1 x2
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl ne
              | omega
    · rintro ⟨j, t, b⟩ x y' z p q l
      have x1 := hf j t
      have x2 := hs j t
      have x3 := hm j t
      have x4 := hm j (after t)
      have x5 := hr j t
      replace l : h x < h z ∧ h z < h y' := l
      by_cases c : (y (var t) == F j (var t)) = true
      · rw [if_pos c] at x1 x2
        have x5 := x5.2 c
        cases b
        · have q : z = second F j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
        · have q : z = .ring j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
      · rw [if_neg c] at x1 x2
        have x5 : ¬ h (.ring j t) < h (.ring j (after t)) := fun h => c (x5.1 h)
        cases b
        · have q : z = second F j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
        · have q : z = .ring j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
    · intro e a b c d p q ⟨l1, l2, l3⟩
      rcases only p q with r | r
      · rw [r] at l1; exact absurd l1 (Int.lt_irrefl _)
      · rw [other p q r] at l2; exact absurd l2 (Int.lt_irrefl _)
    · rw [Sheets.State.below_iff _ (home v).1 (home v).2]
      show y v = true ↔ h (.low v) < h (.high v)
      simp only [h]
      cases y v <;> simp <;> omega
  · -- a state never shows a forbidden setting
    have see : ∀ t, y (var t) = F j (var t) ↔
        s.Below (Leaf.ring j t) (Leaf.ring j (after t)) := by
      intro t
      rw [← tied s j t]
      have h := same (var t)
      have h' := s.below_turn (over (var t))
      unfold first second
      cases F j (var t)
      · simp only [if_false, Bool.false_eq_true]
        rw [h', ← h]
        cases y (var t) <;> simp
      · simp only [if_true]
        rw [← h]
    have mem : ∀ t, Leaf.ring j t ∈ (drawing F).faces (.stack j) := fun t =>
      List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩
    have see' : ∀ t, y (var t) = F j (var t) ↔
        s.height (.stack j) (.ring j t) < s.height (.stack j) (.ring j (after t)) := fun t => by
      rw [see t, s.below_iff (mem t) (mem _)]
    let g : Nat → Int := fun i => if h : i < n + n then s.height (.stack j) (.ring j ⟨i, h⟩) else 0
    have gt : ∀ t : Fin (n + n), g t.1 = s.height (.stack j) (.ring j t) := fun t => by
      simp only [g, dif_pos t.2]
    constructor
    · intro e
      refine no_circle (m := n + n) (by omega) g fun i hi => ?_
      have := (see' ⟨i, hi⟩).1 (by rw [e])
      rw [← gt, ← gt] at this
      exact this
    · intro e
      refine no_circle (m := n + n) (by omega) (fun i => - g i) fun i hi => ?_
      have h1 := fun h => see' ⟨i, hi⟩ |>.2 h
      have h2 := s.apart (.stack j) _ _ (mem ⟨i, hi⟩) (mem (after ⟨i, hi⟩))
        fun e => after_ne _ (by injection e)
      have h3 : ¬ y (var ⟨i, hi⟩) = F j (var ⟨i, hi⟩) := by
        rw [e]
        simp [flip]
      rw [← gt, ← gt] at h1 h2
      have h4 : ¬ g i < g (nx (n + n) i) := fun h => h3 (h1 h)
      have h5 : g i ≠ g (nx (n + n) i) := h2
      show - g i < - g (nx (n + n) i)
      omega

end drawing

/-- All settings of `n` switches. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (settings n).bind fun f => [Fin.cases true f, Fin.cases false f]

theorem mem_settings : ∀ {n : Nat} (y : Fin n → Bool), y ∈ settings n
  | 0, y => by
    rw [settings, List.mem_singleton]
    exact funext fun i => i.elim0
  | n + 1, y => by
    refine List.mem_bind.2 ⟨fun i => y i.succ, mem_settings _, ?_⟩
    have : y = Fin.cases (y 0) fun i => y i.succ := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [this]
    cases y 0 <;> simp

/-- **Folded layers enforce exactly the rules that don't mind turning over.** Look at the orders of
`n` pairs of faces. Some finite arrangement of folded sheets allows exactly the settings of a rule
if and only if the rule stays true when all pairs are turned. -/
theorem shown_iff {n : Nat} (pos : 0 < n) (R : (Fin n → Bool) → Prop) :
    (∃ (S : Sheets) (a b : Fin n → S.Face), S.Finite ∧ S.Shows a b R) ↔
      ∀ y, R y → R (flip y) := by
  constructor
  · intro ⟨S, a, b, _, h⟩
    exact h.turned
  · intro even
    let L := (settings n).filter fun y => @decide (¬ R y) (Classical.propDecidable _)
    refine ⟨drawing fun j : Fin L.length => L.get j, .low, .high, drawing_finite _, ?_⟩
    have h := drawing_shows pos fun j : Fin L.length => L.get j
    have bad : ∀ j : Fin L.length, ¬ R (L.get j) := by
      intro j
      have := List.get_mem L j.1 j.2
      simpa using (List.mem_filter.1 this).2
    refine ⟨h.1, fun y => ⟨fun r => (h.2 y).1 fun j => ⟨fun e => bad j (e ▸ r), fun e => ?_⟩,
      fun s => ?_⟩⟩
    · have := even _ r
      rw [e, flip_flip] at this
      exact bad j this
    · have ok := (h.2 y).2 s
      refine Classical.byContradiction fun nr => ?_
      have m : y ∈ L := List.mem_filter.2
        ⟨mem_settings y, @decide_eq_true _ (Classical.propDecidable _) nr⟩
      obtain ⟨i, e⟩ := List.get_of_mem m
      exact (ok i).1 e.symm

/-- **With one pair held, layers enforce every rule.** Hold the order of one further pair, as a
table does that always lies below the paper. Then every rule on `n` pairs is possible. -/
theorem held_shows {n : Nat} (R : (Fin n → Bool) → Prop) :
    ∃ (S : Sheets) (a b : Fin n → S.Face) (t u : S.Face), S.Finite ∧ S.Overlap t u ∧
      (∀ v, S.Overlap (a v) (b v)) ∧
      ∀ y, R y ↔ ∃ s : S.State, s.Below t u ∧ ∀ v, y v = true ↔ s.Below (a v) (b v) := by
  let Q : (Fin (n + 1) → Bool) → Prop := fun z =>
    if z 0 then R fun v => z v.succ else R (flip fun v => z v.succ)
  have even : ∀ z, Q z → Q (flip z) := by
    intro z h
    simp only [Q] at h ⊢
    cases e : z 0
    · rw [e] at h
      have : (flip z) 0 = true := by simp [flip, e]
      rw [this]
      exact h
    · rw [e] at h
      have : (flip z) 0 = false := by simp [flip, e]
      rw [this]
      have h : R fun v => z v.succ := h
      show R (flip (flip fun v => z v.succ))
      rwa [flip_flip]
  obtain ⟨S, a, b, fin, over, same⟩ := (shown_iff (Nat.succ_pos n) Q).2 even
  refine ⟨S, fun v => a v.succ, fun v => b v.succ, a 0, b 0, fin, over 0, fun v => over _,
    fun y => ?_⟩
  have h := same (Fin.cases true y)
  have e : Q (Fin.cases true y) ↔ R y := Iff.rfl
  rw [← e, h]
  constructor
  · intro ⟨s, h⟩
    exact ⟨s, (h 0).1 rfl, fun v => h v.succ⟩
  · intro ⟨s, h0, h⟩
    refine ⟨s, fun v => ?_⟩
    refine Fin.cases ?_ (fun v => ?_) v
    · exact ⟨fun _ => h0, fun _ => rfl⟩
    · exact h v

end PaperLayers

#print axioms PaperLayers.shown_iff
#print axioms PaperLayers.held_shows
#print axioms PaperLayers.two_not_enough
