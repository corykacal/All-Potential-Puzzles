-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B
/-! ### The sweep -/
namespace Plan

abbrev Memory := List (Int × Bool)

/-- Walk `m` clicks and remember the bits. -/
def record (right : Bool) : Nat → (Memory → Plan) → Memory → Int → Plan
  | 0, K, mem, _ => K mem
  | m+1, K, mem, t =>
      go right (record right m K ((next right t, false) :: mem) (next right t))
               (record right m K ((next right t, true) :: mem) (next right t))

/-- Walk right until the first mark, at most `m` clicks. -/
def seek : Nat → (Memory → Int → Plan) → Memory → Int → Plan
  | 0, _, _, _ => done 0 true
  | m+1, K, mem, t =>
      go true (seek m K ((t+1, false) :: mem) (t+1)) (K ((t+1, true) :: mem) (t+1))

/-- Walk `m` clicks to the right without looking. -/
def back : Nat → Plan → Plan
  | 0, p => p
  | m+1, p => go true (back m p) (back m p)

/-- Everything remembered is true, and all displacements from `lo` to `hi` are remembered. -/
def Knows (f : Int → Bool) (mem : Memory) (lo hi : Int) : Prop :=
  (∀ p, p ∈ mem → f p.1 = p.2) ∧ ∀ j, lo ≤ j → j ≤ hi → ∃ b, (j, b) ∈ mem

/-- `p` at `t` behaves as `p'` at `t'` after `m` more clicks. -/
def Leads (f : Int → Bool) (p : Plan) (t : Int) (m : Nat) (p' : Plan) (t' : Int) : Prop :=
  cost f p t = m + cost f p' t' ∧ final f p t = final f p' t' ∧ answer f p t = answer f p' t'

theorem Leads.refl (f : Int → Bool) (p : Plan) (t : Int) : Leads f p t 0 p t :=
  ⟨by omega, rfl, rfl⟩

theorem Leads.trans {f : Int → Bool} {p p' p'' : Plan} {t t' t'' : Int} {m m' : Nat}
    (h : Leads f p t m p' t') (h' : Leads f p' t' m' p'' t'') : Leads f p t (m + m') p'' t'' :=
  ⟨by rw [h.1, h'.1]; omega, by rw [h.2.1, h'.2.1], by rw [h.2.2, h'.2.2]⟩

theorem Leads.go (f : Int → Bool) (r : Bool) (b m : Plan) (t : Int) :
    Leads f (go r b m) t 1 (bif f (next r t) then m else b) (next r t) := by
  unfold Leads
  simp only [cost, final, answer]
  cases f (next r t) <;> exact ⟨rfl, rfl, rfl⟩

theorem leads_back (f : Int → Bool) (p : Plan) :
    ∀ m t, Leads f (back m p) t m p (t + m) := by
  intro m
  induction m with
  | zero => intro t; simpa using Leads.refl f p t
  | succ m ih =>
    intro t
    have h := Leads.go f true (back m p) (back m p) t
    have h' : (bif f (next true t) then back m p else back m p) = back m p := by
      cases f (next true t) <;> rfl
    rw [h'] at h
    have := h.trans (ih (next true t))
    rw [Nat.add_comm 1 m] at this
    have e : next true t + (m : Int) = t + ((m + 1 : Nat) : Int) := by simp [next]; omega
    rw [e] at this
    exact this

theorem knows_cons {f : Int → Bool} {mem : Memory} {lo hi lo' hi' : Int} (h : Knows f mem lo hi)
    (u : Int) (hl : lo ≤ lo' ∨ (lo' = u ∧ lo = u + 1)) (hh : hi' ≤ hi ∨ (hi' = u ∧ hi = u - 1)) :
    Knows f ((u, f u) :: mem) lo' hi' := by
  refine ⟨fun p hp => ?_, fun j h1 h2 => ?_⟩
  · rcases List.mem_cons.1 hp with e | e
    · rw [e]
    · exact h.1 p e
  · by_cases c : j = u
    · exact ⟨f u, by rw [c]; exact List.mem_cons_self _ _⟩
    · obtain ⟨b, hb⟩ := h.2 j (by omega) (by omega)
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem leads_right (f : Int → Bool) (K : Memory → Plan) (lo : Int) :
    ∀ (m : Nat) mem t, Knows f mem lo t →
      ∃ mem', Knows f mem' lo (t + m) ∧ Leads f (record true m K mem t) t m (K mem') (t + m) := by
  intro m
  induction m with
  | zero => intro mem t h; exact ⟨mem, by simpa using h, by simpa using Leads.refl f (K mem) t⟩
  | succ m ih =>
    intro mem t h
    obtain ⟨mem', k', l'⟩ := ih ((t+1, f (t+1)) :: mem) (t+1)
      (knows_cons h (t+1) (Or.inl (Int.le_refl _)) (Or.inr ⟨rfl, by omega⟩))
    have e : t + 1 + (m : Int) = t + ((m + 1 : Nat) : Int) := by omega
    rw [e] at k' l'
    refine ⟨mem', k', ?_⟩
    have s := Leads.go f true (record true m K ((t+1, false) :: mem) (t+1))
      (record true m K ((t+1, true) :: mem) (t+1)) t
    have s' : (bif f (next true t) then record true m K ((t+1, true) :: mem) (t+1) else
        record true m K ((t+1, false) :: mem) (t+1)) =
        record true m K ((t+1, f (t+1)) :: mem) (t+1) := by
      show (bif f (t+1) then _ else _) = _
      cases f (t+1) <;> rfl
    rw [s'] at s
    have := s.trans l'
    rw [Nat.add_comm 1 m] at this
    exact this

theorem leads_left (f : Int → Bool) (K : Memory → Plan) (hi : Int) :
    ∀ (m : Nat) mem t, Knows f mem t hi →
      ∃ mem', Knows f mem' (t - m) hi ∧ Leads f (record false m K mem t) t m (K mem') (t - m) := by
  intro m
  induction m with
  | zero => intro mem t h; exact ⟨mem, by simpa using h, by simpa using Leads.refl f (K mem) t⟩
  | succ m ih =>
    intro mem t h
    obtain ⟨mem', k', l'⟩ := ih ((t-1, f (t-1)) :: mem) (t-1)
      (knows_cons h (t-1) (Or.inr ⟨rfl, by omega⟩) (Or.inl (Int.le_refl _)))
    have e : t - 1 - (m : Int) = t - ((m + 1 : Nat) : Int) := by omega
    rw [e] at k' l'
    refine ⟨mem', k', ?_⟩
    have s := Leads.go f false (record false m K ((t-1, false) :: mem) (t-1))
      (record false m K ((t-1, true) :: mem) (t-1)) t
    have s' : (bif f (next false t) then record false m K ((t-1, true) :: mem) (t-1) else
        record false m K ((t-1, false) :: mem) (t-1)) =
        record false m K ((t-1, f (t-1)) :: mem) (t-1) := by
      show (bif f (t-1) then _ else _) = _
      cases f (t-1) <;> rfl
    rw [s'] at s
    have := s.trans l'
    rw [Nat.add_comm 1 m] at this
    exact this

theorem leads_seek (f : Int → Bool) (K : Memory → Int → Plan) (lo : Int) :
    ∀ (m : Nat) mem t, Knows f mem lo t → (∃ j, t < j ∧ j ≤ t + m ∧ f j = true) →
      ∃ (i : Nat) (mem' : Memory), 1 ≤ i ∧ i ≤ m ∧ f (t + i) = true ∧
        (∀ j, t < j → j < t + i → f j = false) ∧ Knows f mem' lo (t + i) ∧
        Leads f (seek m K mem t) t i (K mem' (t + i)) (t + i) := by
  intro m
  induction m with
  | zero => intro mem t _ ⟨j, h1, h2, _⟩; exact absurd h2 (by simp; omega)
  | succ m ih =>
    intro mem t h ⟨j, h1, h2, h3⟩
    have kn := knows_cons h (t+1) (Or.inl (Int.le_refl _)) (Or.inr ⟨rfl, by omega⟩)
    have s := Leads.go f true (seek m K ((t+1, false) :: mem) (t+1))
      (K ((t+1, true) :: mem) (t+1)) t
    cases c : f (t+1) with
    | true =>
      refine ⟨1, (t+1, true) :: mem, Nat.le_refl _, by omega, c, fun i _ _ => by omega, ?_, ?_⟩
      · rw [c] at kn; exact kn
      · have e : f (next true t) = true := c
        rw [e] at s
        exact s
    | false =>
      rw [c] at kn
      have hj : j ≠ t+1 := fun e => by rw [e, c] at h3; exact Bool.noConfusion h3
      obtain ⟨i, mem', g1, g2, g3, g4, g5, g6⟩ := ih _ (t+1) kn ⟨j, by omega, by omega, h3⟩
      have e : t + 1 + (i : Int) = t + ((i + 1 : Nat) : Int) := by omega
      rw [e] at g3 g4 g5 g6
      refine ⟨i+1, mem', by omega, by omega, g3, fun j a b => ?_, g5, ?_⟩
      · by_cases cj : j = t+1
        · rw [cj]; exact c
        · exact g4 j (by omega) b
      · have e : f (next true t) = false := c
        rw [e] at s
        have := s.trans g6
        rw [Nat.add_comm 1 i] at this
        exact this

end Plan

namespace Six
open Plan

/-- A setting agrees with everything remembered. -/
def Fits (g : Six) (mem : Memory) (s : Int × Bool) : Prop :=
  0 ≤ s.1 ∧ s.1 < g.size ∧ ∀ p, p ∈ mem → g.read s.1 s.2 p.1 = p.2

open Classical in
/-- Name a setting that agrees with everything remembered. -/
noncomputable def guess (g : Six) (mem : Memory) : Plan :=
  if h : ∃ s, g.Fits mem s then done h.choose.1 h.choose.2 else done 0 true

/-- The sweep with span `h`. Measured from the first mark, one leg reaches `h - 1` and the
other leg reaches one site. -/
noncomputable def sweep (g : Six) (h : Nat) (first : Bool) : Plan :=
  if first then
    go true
      (record true (h-2)
        (fun mem => record false h (fun mem => back 1 (g.guess mem)) mem (h-1))
        [(1, false), (0, true)] 1)
      (record false h (fun mem => back (h-1) (g.guess mem)) [(1, true), (0, true)] 1)
  else
    seek (h-1) (fun mem t => record true 1
      (fun mem => record false h (fun mem => back (h-1-t.toNat) (g.guess mem)) mem (t+1)) mem t)
      [(0, false)] 0

/-- The gaps next to a mark, seen from a setting. `k` numbers the mark and the direction. -/
theorem place (g : Six) (hg : g.Pos) (x : Int) (fwd : Bool) (q : Int)
    (hx0 : 0 ≤ x) (hx1 : x < g.size) (h : g.read x fwd q = true) :
    ∃ v o, View g v fwd o ∧ x = start g fwd o q ∧
      ((o = 0 ∧ v = if fwd then g else g.rev) ∨
       (o = g.a ∧ v = if fwd then g.rot else g.rot.rev) ∨
       (o = g.a + g.b ∧ v = if fwd then g.rot.rot else g.rot.rot.rev) ∨
       (o = g.a + g.b + g.c ∧ v = if fwd then g.rot.rot.rot else g.rot.rot.rot.rev) ∨
       (o = g.a + g.b + g.c + g.d ∧
         v = if fwd then g.rot.rot.rot.rot else g.rot.rot.rot.rot.rev) ∨
       (o = g.a + g.b + g.c + g.d + g.e ∧
         v = if fwd then g.rot.rot.rot.rot.rot else g.rot.rot.rot.rot.rot.rev)) := by
  have v0 : View g g true 0 := .base
  have v1 : View g g.rot true (g.a) := by
    have := v0.rot; simpa using this
  have v2 : View g g.rot.rot true (g.a + g.b) := v1.rot
  have v3 : View g g.rot.rot.rot true (g.a + g.b + g.c) := v2.rot
  have v4 : View g g.rot.rot.rot.rot true (g.a + g.b + g.c + g.d) := v3.rot
  have v5 : View g g.rot.rot.rot.rot.rot true (g.a + g.b + g.c + g.d + g.e) := v4.rot
  have key : ∀ o : Int, (if fwd then x + q else x - q) % g.size = o → x = start g fwd o q := by
    intro o ho
    unfold start
    rw [← ho]
    cases fwd
    · simp only [if_false, Bool.false_eq_true]
      rw [Int.emod_add_emod, show x - q + q = x by omega, Int.emod_eq_of_lt hx0 hx1]
    · simp only [if_true]
      rw [show (x + q) % g.size - q = (x + q) % g.size + -q from Int.sub_eq_add_neg,
        Int.emod_add_emod, show x + q + -q = x by omega, Int.emod_eq_of_lt hx0 hx1]
  unfold read mark at h
  rw [decide_eq_true_iff] at h
  rcases h with h | h | h | h | h | h
  · refine ⟨_, _, ?_, key _ h, Or.inl ⟨rfl, rfl⟩⟩
    cases fwd
    · exact v0.rev
    · exact v0
  · refine ⟨_, _, ?_, key _ h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    cases fwd
    · exact v1.rev
    · exact v1
  · refine ⟨_, _, ?_, key _ h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    cases fwd
    · exact v2.rev
    · exact v2
  · refine ⟨_, _, ?_, key _ h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    cases fwd
    · exact v3.rev
    · exact v3
  · refine ⟨_, _, ?_, key _ h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    cases fwd
    · exact v4.rev
    · exact v4
  · refine ⟨_, _, ?_, key _ h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
    cases fwd
    · exact v5.rev
    · exact v5

/-- What a window around a mark tells about the two gaps next to it. -/
theorem gap_right (v w : Six) (hv : v.Pos) (hw : w.Pos) (r : Int)
    (h : ∀ j, 0 ≤ j → j ≤ r → v.mark j = w.mark j) : v.a = w.a ∨ (r < v.a ∧ r < w.a) := by
  have one : ∀ v w : Six, v.Pos → w.Pos → (∀ j, 0 ≤ j → j ≤ r → v.mark j = w.mark j) →
      v.a < w.a → r < v.a := by
    intro v w hv hw h c
    apply Classical.byContradiction; intro hc
    have e := h v.a (by have := hv.1; omega) (by omega)
    have a := (v.mark_near hv v.a (by simp only [Pos] at hv; omega)
      (by simp only [Pos] at hv; omega)).2 (Or.inr rfl)
    rw [a] at e
    have b := (w.mark_near hw v.a (by simp only [Pos] at hv hw; omega)
      (by simp only [Pos] at hw; omega)).1 e.symm
    have := hv.1
    omega
  by_cases c : v.a < w.a
  · have := one v w hv hw h c; omega
  · by_cases c' : w.a < v.a
    · have := one w v hw hv (fun j a b => (h j a b).symm) c'; omega
    · omega

theorem gap_left (v w : Six) (hv : v.Pos) (hw : w.Pos) (r : Int)
    (h : ∀ j, -r ≤ j → j ≤ 0 → v.mark j = w.mark j) : v.f = w.f ∨ (r < v.f ∧ r < w.f) := by
  have := gap_right v.rev w.rev (rev_pos hv) (rev_pos hw) r (fun j a b => by
    rw [rev_mark v hv, rev_mark w hw]; exact h (-j) (by omega) (by omega))
  exact this

end Six
