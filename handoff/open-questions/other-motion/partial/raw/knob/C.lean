-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

/-! ### One turn of the knob sets off four snaps in a fixed order -/

/-- Exactly the part `i` wants to snap. -/
theorem snap_only {S : Snaps V} {h : Int} {s s' : Pose V} {i : V}
    (rest : ∀ j, j ≠ i → (s j = false → ¬ S.rises h s j) ∧ (s j = true → ¬ S.falls h s j))
    (same : ∀ j, j ≠ i → s' j = s j)
    (move : (s i = false ∧ s' i = true ∧ S.rises h s i) ∨
      (s i = true ∧ s' i = false ∧ S.falls h s i)) :
    S.Snap h s s' ∧ ∀ t, S.Snap h s t → t = s' := by
  refine ⟨⟨i, same, move⟩, fun t ⟨j, sj, m⟩ => ?_⟩
  by_cases e : j = i
  · subst e
    funext k
    by_cases c : k = j
    · subst c
      rcases m with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rcases move with ⟨a', b', _⟩ | ⟨a', b', _⟩ <;>
        simp_all
    · rw [sj k c, same k c]
  · rcases m with ⟨a, _, r⟩ | ⟨a, _, r⟩
    · exact absurd r ((rest j e).1 a)
    · exact absurd r ((rest j e).2 a)

theorem follow {S : Snaps V} {h : Int} {s s' t : Pose V}
    (only : S.Snap h s s' ∧ ∀ t, S.Snap h s t → t = s') (r : S.Run h s t) (q : S.Still h t) :
    S.Run h s' t := by
  rcases r.head with e | ⟨u, c, r⟩
  · subst e; exact absurd only.1 q.no_snap
  · rw [← only.2 u c]; exact r

namespace Plan
variable {N : Plan X}

/-- Only the part of the place `x` is up. -/
noncomputable def at_ (x : X) : Pose (Part X) := two (.inl x) (.inl x)

theorem at_inj {x y : X} (e : at_ x = at_ y) : x = y := by
  have : at_ y (.inl x) = true := by rw [← e]; simp [at_, two]
  have := two_iff.1 this
  simpa using this

theorem push_le {b : Bool} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) :
    - N.R ≤ push b h ∧ push b h ≤ N.R := by
  cases b <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega

theorem push_same (b t : Bool) (h : Int) :
    (b = t ∧ push b h = push t h) ∨ (b = !t ∧ push b h = - push t h) := by
  cases b <;> cases t <;> simp [push]

theorem hi_ge (i : Part X) : - 3 * N.R ≤ N.hi i := by
  have := N.gpos; have := N.Rbig; have := N.square
  rcases i with x | ⟨x, t⟩
  · exact N.high_ge x
  · simp only [hi]
    split
    · omega
    · rename_i y _; have := N.high_ge y; omega

theorem link_le (z x : X) (t : Bool) : N.link z x t ≤ 0 := by
  have := N.gpos; have := N.Rbig; have := N.square
  have := N.trip_bounds t x
  unfold link
  split
  · omega
  · rename_i y _
    have := N.high_le y
    split
    · omega
    · split <;> omega

theorem bond_le (i j : Part X) : N.bond i j ≤ 0 := by
  have := N.gpos; have := N.Rbig; have := N.square
  rcases i with x | ⟨x, t⟩ <;> rcases j with y | ⟨y, t'⟩ <;> simp only [bond]
  · split <;> omega
  · exact N.link_le ..
  · exact N.link_le ..
  · split <;> omega

theorem bond_place {x z : X} (ne : z ≠ x) : N.bond (.inl z) (.inl x) = - (20 * N.R) := by
  simp [bond, ne]

theorem bond_relay {r q : X × Bool} (ne : r ≠ q) : N.bond (.inr r) (.inr q) = - (20 * N.R) := by
  simp [bond, ne]

/-- A part with a hard stop from a part that is up stays down. -/
theorem quiet {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) {i : Part X} {b c : Int}
    (hb : b = - (20 * N.R)) (hc : c ≤ 0) : ¬ N.hi i ≤ push (N.springs.arm i) h + (b + c) := by
  have := N.gpos; have := N.Rbig; have := N.square
  have := (N.push_le (b := N.springs.arm i) l m).2
  have := N.hi_ge i
  omega

theorem link_self {x y : X} {t : Bool} (e : N.next t x = some y) :
    N.link x x t = N.high y + N.g - N.trip t x := by simp [link, e]

theorem ne_next {x y : X} {t : Bool} (e : N.next t x = some y) : y ≠ x := by
  intro c; subst c; exact Nat.lt_irrefl _ (N.less e)

theorem link_next {x y : X} {t : Bool} (e : N.next t x = some y) :
    N.link y x t = N.high y - N.trip t x := by simp [link, e, ne_next e]

theorem link_far {z x : X} {t : Bool} (a : z ≠ x) (b : N.next t x ≠ some z) :
    N.link z x t = - (20 * N.R) := by
  unfold link
  split
  · rfl
  · rename_i y e
    have : z ≠ y := fun c => b (by rw [e, c])
    simp [a, this]

/-- With only the part of `x` up, a part rests unless it is a go-between of `x` for which the knob
has come far enough. -/
theorem calm {x : X} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R) (i : Part X)
    (early : ∀ t y, i = .inr (x, t) → N.next t x = some y → push t h < N.trip t x) :
    (at_ x i = false → ¬ N.springs.snaps.rises h (at_ x) i) ∧
      (at_ x i = true → ¬ N.springs.snaps.falls h (at_ x) i) := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  show (_ → ¬ N.hi i ≤ N.springs.force h (at_ x) i) ∧ (_ → ¬ N.springs.force h (at_ x) i ≤ N.lo i)
  rw [at_, force_one]
  constructor
  · intro down
    have ne := (two_not.1 down).1
    have zero : ∀ b : Int, push (N.springs.arm i) h + b = push (N.springs.arm i) h + (b + 0) := by
      intro b; omega
    rw [zero]
    rcases i with z | ⟨z, t⟩
    · exact quiet l m (bond_place fun e => ne (by rw [e])) (Int.le_refl _)
    · show ¬ N.hi (.inr (z, t)) ≤ push t h + (N.link x z t + 0)
      have p := N.push_le (b := t) l m
      by_cases zx : x = z
      · subst zx
        cases e : N.next t x with
        | none => exact quiet l m (i := .inr (x, t)) (by simp [link, e]) (Int.le_refl _)
        | some y =>
          rw [link_self e]
          have := early t y rfl e
          simp only [hi, e]; omega
      · by_cases e : N.next t z = some x
        · rw [link_next e]
          have := N.trip_bounds t z
          simp only [hi, e]; omega
        · exact quiet l m (i := .inr (z, t)) (link_far zx e) (Int.le_refl _)
  · intro up
    have e : i = .inl x := by simpa using two_iff.1 up
    subst e
    have p := N.push_le (b := N.side x) l m
    have := N.high_le x
    show ¬ push (N.side x) h + N.springs.bond (.inl x) (.inl x) ≤ N.high x - 1
    rw [N.springs.free]; omega

/-- As long as the knob has not come far enough for a go-between of `x`, all parts rest. -/
theorem still_at {x : X} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R)
    (early : ∀ t y, N.next t x = some y → push t h < N.trip t x) :
    N.springs.snaps.Still h (at_ x) :=
  fun i => calm l m i fun t y _ => early t y

/-- **The avalanche.** When the knob comes far enough for the command `t` at the place `x`, its
go-between snaps up, the part of `x` snaps down, the part of the next place `y` snaps up and the
go-between snaps down. Nothing else can happen. -/
theorem avalanche {x y : X} {t : Bool} {h : Int} (l : - N.R ≤ h) (m : h ≤ N.R)
    (e : N.next t x = some y) (p : push t h = N.trip t x) :
    N.springs.snaps.Run h (at_ x) (at_ y) ∧
      ∀ u, N.springs.snaps.Run h (at_ x) u → N.springs.snaps.Still h u → u = at_ y := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  have T := N.trip_bounds t x
  have Hy := N.high_le y
  have Hx := N.high_ge x
  have yx := ne_next e
  have hir : N.hi (.inr (x, t)) = N.high y + N.g := by simp [hi, e]
  have lor : N.lo (.inr (x, t)) = N.high y := by simp [lo, e]
  have falls_x : push (N.side x) h + N.link x x t ≤ N.high x - 1 := by
    rw [link_self e]
    rcases push_same (N.side x) t h with ⟨a, b⟩ | ⟨_, b⟩
    · have := N.high_less e a; omega
    · omega
  have relay_ne : ∀ {q : X × Bool}, q ≠ (x, t) → ∀ c : Int, c ≤ 0 →
      ¬ N.hi (.inr q) ≤ push (N.springs.arm (.inr q)) h + (c + N.bond (.inr q) (.inr (x, t))) := by
    intro q ne c hc
    have := quiet l m (i := .inr q) (bond_relay (N := N) ne) hc
    rw [Int.add_comm c]; exact this
  have rx : (Sum.inr (x, t) : Part X) ≠ .inl x := by simp
  have ry : (Sum.inr (x, t) : Part X) ≠ .inl y := by simp
  have s0 : N.springs.snaps.Snap h (at_ x) (two (.inl x) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (at_ x) u → u = two (.inl x) (.inr (x, t)) := by
    refine snap_only (i := .inr (x, t)) ?_ ?_ ?_
    · intro j ne
      refine calm l m j fun t' z c e' => ?_
      rcases push_same t' t h with ⟨a, _⟩ | ⟨_, b⟩
      · subst a; exact absurd c ne
      · have := N.trip_bounds t' x; omega
    · intro j ne; simp [at_, two, ne]
    · refine .inl ⟨by simp [at_, two], by simp [two], ?_⟩
      show N.hi (.inr (x, t)) ≤ N.springs.force h (at_ x) (.inr (x, t))
      rw [at_, force_one, hir]
      show N.high y + N.g ≤ push t h + N.link x x t
      rw [link_self e]; omega
  have s1 : N.springs.snaps.Snap h (two (.inl x) (.inr (x, t))) (two (.inr (x, t)) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inl x) (.inr (x, t))) u →
        u = two (.inr (x, t)) (.inr (x, t)) := by
    refine snap_only (i := .inl x) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_two _ _ rx.symm]
      constructor
      · intro down
        have ⟨_, nr⟩ := two_not.1 down
        rcases j with z | q
        · exact quiet l m (bond_place (N := N) fun c => ne (by rw [c]))
            (N.bond_le (.inl z) (.inr (x, t)))
        · exact relay_ne (q := q) (fun c => nr (by rw [c])) _ (N.bond_le (.inr q) (.inl x))
      · intro up
        have c : j = .inr (x, t) := (two_iff.1 up).resolve_left ne
        subst c
        rw [lor, N.springs.free]
        show ¬ push t h + (N.link x x t + 0) ≤ _
        rw [link_self e]; omega
    · intro j ne; simp [two, ne]
    · refine .inr ⟨by simp [two], by simp [two], ?_⟩
      show N.springs.force h _ _ ≤ N.high x - 1
      rw [force_two _ _ rx.symm, N.springs.free]
      show push (N.side x) h + (0 + N.link x x t) ≤ _
      omega
  have s2 : N.springs.snaps.Snap h (two (.inr (x, t)) (.inr (x, t)))
        (two (.inl y) (.inr (x, t))) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inr (x, t)) (.inr (x, t))) u →
        u = two (.inl y) (.inr (x, t)) := by
    refine snap_only (i := .inl y) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_one]
      constructor
      · intro down
        have nr := (two_not.1 down).1
        rcases j with z | q
        · by_cases zx : z = x
          · subst zx
            show ¬ N.high z ≤ push (N.side z) h + N.link z z t
            omega
          · have far := link_far (N := N) (t := t) zx
              (fun c => ne (by rw [e] at c; injection c with c; rw [c]))
            have := quiet l m (i := .inl z) (b := N.link z x t) far (Int.le_refl _)
            rw [Int.add_zero] at this; exact this
        · have := relay_ne (q := q) (fun c => nr (by rw [c])) 0 (Int.le_refl _)
          rw [Int.zero_add] at this; exact this
      · intro up
        have c : j = .inr (x, t) := by simpa using two_iff.1 up
        subst c
        rw [lor, N.springs.free]
        show ¬ push t h + 0 ≤ _
        omega
    · intro j ne; simp [two, ne]
    · refine .inl ⟨by simp [two], by simp [two], ?_⟩
      show N.high y ≤ N.springs.force h _ _
      rw [force_one]
      show _ ≤ push (N.side y) h + N.link y x t
      rw [link_next e, N.enter e]; omega
  have s3 : N.springs.snaps.Snap h (two (.inl y) (.inr (x, t))) (at_ y) ∧
      ∀ u, N.springs.snaps.Snap h (two (.inl y) (.inr (x, t))) u → u = at_ y := by
    refine snap_only (i := .inr (x, t)) ?_ ?_ ?_
    · intro j ne
      show (_ → ¬ N.hi j ≤ N.springs.force h _ j) ∧ (_ → ¬ N.springs.force h _ j ≤ N.lo j)
      rw [force_two _ _ ry.symm]
      constructor
      · intro down
        have ⟨ny, _⟩ := two_not.1 down
        rcases j with z | q
        · exact quiet l m (bond_place (N := N) fun c => ny (by rw [c]))
            (N.bond_le (.inl z) (.inr (x, t)))
        · exact relay_ne (q := q) (fun c => ne (by rw [c])) _ (N.bond_le (.inr q) (.inl y))
      · intro up
        have c : j = .inl y := (two_iff.1 up).resolve_right ne
        subst c
        rw [N.springs.free]
        show ¬ push (N.side y) h + (0 + N.link y x t) ≤ N.high y - 1
        rw [link_next e, N.enter e]; omega
    · intro j ne; simp [at_, two, ne]
    · refine .inr ⟨by simp [two], by simp [at_, two], ?_⟩
      show N.springs.force h _ (.inr (x, t)) ≤ N.lo (.inr (x, t))
      rw [force_two _ _ ry.symm, N.springs.free, lor]
      show push t h + (N.link y x t + 0) ≤ _
      rw [link_next e]; omega
  have rest : N.springs.snaps.Still h (at_ y) := by
    refine still_at l m fun t' z e' => ?_
    rcases push_same t' t h with ⟨a, b⟩ | ⟨_, b⟩
    · subst a
      have := N.less e
      rw [p]; unfold trip; omega
    · have := N.trip_bounds t' y; omega
  refine ⟨.snap (.snap (.snap (.snap .rest s0.1) s1.1) s2.1) s3.1, fun u r q => ?_⟩
  exact rest.stays (follow s3 (follow s2 (follow s1 (follow s0 r q) q) q) q)

end Plan
end OneKnob
