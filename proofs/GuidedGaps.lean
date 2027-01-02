import GridMotion

/-!
# One gap for every size

WORK IN PROGRESS. Everything in this file is proved. Two parts are not in the file yet: an example
which shows that the gap cannot be larger, and the use for the box of `PlatesOnRods.lean`.

Printed parts need gaps, and with gaps they can move by small amounts that the drawing does not
show. `GridMotion.lean` proves that this does not help the player if one gap for every moving part
and one more add up to less than one cell. So the gap has to shrink as the puzzle grows. Here we
show that one gap is enough for every size if the fixed housing guides the parts.

The housing guides the parts (`Guided`) if the following holds for any two moving parts that stand
in places where the housing has room for them, but that overlap. Along no axis the housing has
room for both of them to back away from each other by one cell. This is so when of any two parts
that can touch, at most one moves along each axis (`guided_of_tracks`).

What is proved:
* `guided_iff_single`, `guided_iff_whole`: if the housing guides the parts and the gap is less than
  a quarter of a cell, then continuous motion of all parts at once joins two whole arrangements
  exactly when whole steps do. Steps of one part at a time are enough. The number of parts, their
  shapes and the number of axes are free.
* `guided_walk`: the same with two different gaps, `r` between moving parts and `w` between a part
  and the housing, if `2 * (r + w)` is less than one cell. The motion may start and end anywhere.
* `turned_walk`, `turned_held_walk`: the same for parts that are trimmed and may turn or bend a
  little. It is enough that every part keeps filling the middles of the cells of a copy that is
  only shifted. `fills_of_turn` says when a turned part does so.

The idea is to round every place to the nearest cell, but to allow both numbers near the middle
between two cells. Every rounded arrangement is then legal, because along each axis at most one of
two touching parts can be far from its cell. Numbers that are allowed stay allowed for a short
time, and two allowed arrangements at one time are joined by changing one number after the other
(`reading_walk`).

What is not covered: how far guided parts can turn, loops, and the number of steps.
-/

namespace GuidedGaps

open GridMotion
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)
open GridMotion.Continuum (total dense floor_le)

variable {P A T : Type}

/-! ### Comparing places with whole marks -/

theorem mark_le_mark [Line T] {m n : Int} : le (mark m : T) (mark n) ↔ m ≤ n := by
  constructor
  · intro h
    have := whole_mono h
    rwa [whole_mark, whole_mark] at this
  · exact mark_le

theorem mark_lt_mark [Line T] {m n : Int} : lt (mark m : T) (mark n) ↔ m < n := by
  unfold lt
  rw [mark_le_mark]
  omega

theorem lt_trans [Continuum T] {r s t : T} (h : lt r s) (i : lt s t) : lt r t :=
  lt_of_le_lt (le_of_lt h) i

theorem shift_lt [Line T] {s t : T} (n : Int) (h : lt s t) : lt (shift s n) (shift t n) :=
  fun c => h (by
    have := shift_mono (-n) c
    rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, shift_zero] at this)

/-- A point lies between two neighboring whole marks. -/
theorem below_next [Line T] (t : T) : lt t (mark (whole t + 1)) := fun c => by
  have := whole_mono c
  rw [whole_mark] at this
  omega

/-! ### Readings

Cells are `N` units wide. A place has one whole number for each coordinate if it is rounded to the
nearest cell. Near the middle between two cells we allow both numbers. -/

/-- The coordinate `t` is less than `u` units away from the cell `m`. -/
def Reads [Line T] (N u : Int) (t : T) (m : Int) : Prop :=
  lt (mark (N * m - u)) t ∧ lt t (mark (N * m + u))

/-- If `u` is more than half a cell, then every coordinate has a reading. -/
theorem reads_some [Continuum T] {N u : Int} (pos : 0 < N) (wide : N < 2 * u) (t : T) :
    ∃ m, Reads N u t m := by
  have low := Int.mul_ediv_self_le (x := whole t + u - 1) (k := N) (by omega)
  have high := Int.lt_mul_ediv_self_add (x := whole t + u - 1) pos
  refine ⟨(whole t + u - 1) / N, lt_of_lt_le (mark_lt_mark.2 (by omega)) (floor_le t), ?_⟩
  exact lt_of_lt_le (below_next t) (mark_le (by omega))

/-- Two readings of one coordinate are equal or next to each other. -/
theorem reads_close [Continuum T] {N u : Int} (pos : 0 < N) (small : u ≤ N) {t : T} {m m' : Int}
    (h : Reads N u t m) (h' : Reads N u t m') : m' ≤ m + 1 := by
  have i : N * m' - u < N * m + u := mark_lt_mark.1 (lt_trans h'.1 h.2)
  refine Int.not_lt.1 fun c => ?_
  have := Int.mul_le_mul_of_nonneg_left (show m + 2 ≤ m' by omega) (Int.le_of_lt pos)
  rw [Int.mul_add] at this
  omega

/-- A cell has only its own number as a reading. -/
theorem reads_mark [Continuum T] {N u : Int} (small : u ≤ N) {m m' : Int}
    (h : Reads N u (mark (N * m) : T) m') : m' = m := by
  have a := mark_lt_mark.1 h.1
  have b := mark_lt_mark.1 h.2
  have pos : 0 < N := by omega
  have up : ¬ m' ≥ m + 1 := fun c => by
    have := Int.mul_le_mul_of_nonneg_left (show m + 1 ≤ m' from c) (Int.le_of_lt pos)
    rw [Int.mul_add] at this
    omega
  have down : ¬ m ≥ m' + 1 := fun c => by
    have := Int.mul_le_mul_of_nonneg_left (show m' + 1 ≤ m from c) (Int.le_of_lt pos)
    rw [Int.mul_add] at this
    omega
  omega

theorem mark_reads [Line T] {N u : Int} (pos : 0 < u) (m : Int) : Reads N u (mark (N * m) : T) m :=
  ⟨mark_lt_mark.2 (by omega), mark_lt_mark.2 (by omega)⟩

/-- A reading stays a reading for a short time. -/
theorem reads_near [Continuum T] {N u : Int} {f : T → T} (c : Continuous f) {t : T} {m : Int}
    (h : Reads N u (f t) m) : Around t fun w => Reads N u (f w) m :=
  ((c t _).1 h.1).and ((c t _).2 h.2)

/-! ### From readings to whole steps -/

open Classical in
/-- The arrangement `h` at the listed coordinates and `g` at the others. -/
noncomputable def blend (g h : P → A → Int) (l : List (P × A)) : P → A → Int :=
  fun p x => if (p, x) ∈ l then h p x else g p x

theorem blend_or (g h : P → A → Int) (l : List (P × A)) (p : P) (x : A) :
    blend g h l p x = g p x ∨ blend g h l p x = h p x := by
  unfold blend
  split
  · exact .inr rfl
  · exact .inl rfl

/-- If every mixture of `g` and `h` is legal and no coordinate changes by more than one cell, then
the coordinates can be changed one after the other. -/
theorem exchange {R : Rules P A} {M : P → Prop} {g h : P → A → Int}
    (mixed : ∀ k : P → A → Int, (∀ p x, k p x = g p x ∨ k p x = h p x) → Legal R k)
    (near : ∀ p x, h p x ≤ g p x + 1 ∧ g p x ≤ h p x + 1) (still : ∀ p, ¬ M p → h p = g p) :
    ∀ l : List (P × A), ∃ k, k ≤ l.length ∧ Walk R (Solo M) g k (blend g h l)
  | [] => by
    refine ⟨0, Nat.le_refl _, ?_⟩
    have e : blend g h [] = g := by
      funext p x
      simp [blend]
    rw [e]
    exact .stay (mixed g fun _ _ => .inl rfl)
  | (p, x) :: l => by
    obtain ⟨k, hk, walk⟩ := exchange mixed near still l
    have other : ∀ q y, (q = p → y ≠ x) → blend g h ((p, x) :: l) q y = blend g h l q y := by
      intro q y no
      have same : (q, y) ∈ (p, x) :: l ↔ (q, y) ∈ l := by
        rw [List.mem_cons, Prod.mk.injEq]
        exact or_iff_right fun e => no e.1 e.2
      unfold blend
      by_cases c : (q, y) ∈ l
      · rw [if_pos c, if_pos (same.2 c)]
      · rw [if_neg c, if_neg fun d => c (same.1 d)]
    have here : blend g h ((p, x) :: l) p x = h p x := by simp [blend]
    by_cases same : blend g h l p x = h p x
    · refine ⟨k, by simp only [List.length_cons]; omega, ?_⟩
      have e : blend g h ((p, x) :: l) = blend g h l := by
        funext q y
        by_cases c : q = p → y ≠ x
        · exact other q y c
        · obtain ⟨rfl, c'⟩ := Classical.not_imp.1 c
          obtain rfl := Classical.not_not.1 c'
          rw [here, same]
      rw [e]
      exact walk
    · have old : blend g h l p x = g p x := (blend_or g h l p x).resolve_right same
      have moves : M p := Classical.byContradiction fun no => same (by rw [old, still p no])
      have n := near p x
      refine ⟨k + 1, by simp only [List.length_cons]; omega,
        .step walk ⟨p, x, h p x - g p x, ?_, moves, ?_, other⟩ (mixed _ (blend_or g h _))⟩
      · rw [old] at same
        omega
      · rw [here, old]
        omega

/-- Every part has a place along every axis, and only the parts in `M` move. -/
theorem exchange_all {R : Rules P A} {M : P → Prop} {movers : List P} {axes : List A}
    (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) {g h : P → A → Int}
    (mixed : ∀ k : P → A → Int, (∀ p x, k p x = g p x ∨ k p x = h p x) → Legal R k)
    (near : ∀ p x, h p x ≤ g p x + 1 ∧ g p x ≤ h p x + 1) (still : ∀ p, ¬ M p → h p = g p) :
    ∃ k, k ≤ movers.length * axes.length ∧ Walk R (Solo M) g k h := by
  let l : List (P × A) := movers.bind fun p => axes.map fun x => (p, x)
  have size : l.length = movers.length * axes.length := by
    show (movers.bind fun p => axes.map fun x => (p, x)).length = _
    clear cover
    induction movers with
    | nil => simp
    | cons p m ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]
  obtain ⟨k, hk, walk⟩ := exchange mixed near still l
  refine ⟨k, size ▸ hk, ?_⟩
  have e : blend g h l = h := by
    funext p x
    by_cases m : M p
    · have : (p, x) ∈ l :=
        List.mem_bind.2 ⟨p, cover p m, List.mem_map.2 ⟨x, all x, rfl⟩⟩
      simp [blend, this]
    · rcases blend_or g h l p x with c | c
      · rw [c, still p m]
      · exact c
  rwa [e] at walk

/-- **Readings that overlap in time are whole steps.** `Fit t p x m` says that `m` is an admissible
reading of the part `p` along the axis `x` at the time `t`. If a reading stays admissible for a
short time, every moving part always has one, two readings at one time differ by at most one cell,
and every arrangement of readings is legal, then whole steps of single parts lead from any reading
at the start to any reading at the end. -/
theorem reading_walk [Continuum T] {R : Rules P A} {M : P → Prop} {movers : List P}
    {axes : List A} (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes)
    {Fit : T → P → A → Int → Prop} {g h : P → A → Int}
    (near : ∀ t p x m, M p → Fit t p x m → Around t fun w => Fit w p x m)
    (some : ∀ t p x, M p → ∃ m, Fit t p x m)
    (close : ∀ t p x m m', M p → Fit t p x m → Fit t p x m' → m' ≤ m + 1)
    (legal : ∀ t m, (∀ p x, M p → Fit t p x (m p x)) → (∀ p, ¬ M p → m p = g p) → Legal R m)
    {s e : T} (start : ∀ p x, M p → Fit s p x (g p x)) (stop : ∀ p x, M p → Fit e p x (h p x))
    (still : ∀ p, ¬ M p → h p = g p) : ∃ k, Walk R (Solo M) g k h := by
  let Fine : T → (P → A → Int) → Prop := fun t m =>
    (∀ p x, M p → Fit t p x (m p x)) ∧ ∀ p, ¬ M p → m p = g p
  have join : ∀ t m m', Fine t m → Fine t m' → ∃ k, Walk R (Solo M) m k m' := by
    intro t m m' hm hm'
    have same : ∀ p, ¬ M p → m' p = m p := fun p no => (hm'.2 p no).trans (hm.2 p no).symm
    obtain ⟨k, _, walk⟩ := exchange_all (R := R) (M := M) cover all (g := m) (h := m')
      (fun k mix => by
        refine legal t k (fun p x mp => ?_) fun p no => ?_
        · rcases mix p x with c | c <;> rw [c]
          · exact hm.1 p x mp
          · exact hm'.1 p x mp
        · funext x
          rcases mix p x with c | c <;> rw [c]
          · exact congrFun (hm.2 p no) x
          · exact congrFun (hm'.2 p no) x)
      (fun p x => by
        by_cases mp : M p
        · exact ⟨close t p x _ _ mp (hm.1 p x mp) (hm'.1 p x mp),
            close t p x _ _ mp (hm'.1 p x mp) (hm.1 p x mp)⟩
        · rw [same p mp]
          omega)
      same
    exact ⟨k, walk⟩
  have exist : ∀ t, ∃ m, Fine t m := by
    intro t
    have pick : ∀ i : P × A, ∃ n, (M i.1 → Fit t i.1 i.2 n) ∧ (¬ M i.1 → n = g i.1 i.2) := by
      intro i
      by_cases mp : M i.1
      · obtain ⟨n, hn⟩ := some t i.1 i.2 mp
        exact ⟨n, fun _ => hn, fun no => absurd mp no⟩
      · exact ⟨g i.1 i.2, fun c => absurd c mp, fun _ => rfl⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
    exact ⟨fun p x => f (p, x), fun p x mp => (hf (p, x)).1 mp, fun p no =>
      funext fun x => (hf (p, x)).2 no⟩
  have last : ∃ m, Fine e m ∧ ∃ k, Walk R (Solo M) g k m := by
    refine never_changes (C := fun t => ∃ m, Fine t m ∧ ∃ k, Walk R (Solo M) g k m) (fun t => ?_)
      (s := s) ?_
    · obtain ⟨m₀, h₀⟩ := exist t
      have stay : Around t fun w => ∀ p, p ∈ movers → ∀ x, x ∈ axes → M p → Fit w p x (m₀ p x) :=
        Around.all (fun p => Around.all (fun x => by
          by_cases mp : M p
          · exact (near t p x _ mp (h₀.1 p x mp)).mono fun _ c _ => c
          · exact ⟨_, _, shift_down t, shift_up t, fun _ _ _ c => absurd c mp⟩) axes) movers
      refine stay.mono fun w hw => ?_
      have hw : Fine w m₀ := ⟨fun p x mp => hw p (cover p mp) x (all x) mp, h₀.2⟩
      constructor
      · rintro ⟨m, hm, k, walk⟩
        obtain ⟨j, walk'⟩ := join w m m₀ hm hw
        exact ⟨m₀, h₀, k + j, walk.trans walk'⟩
      · rintro ⟨m, hm, k, walk⟩
        obtain ⟨j, walk'⟩ := join t m m₀ hm h₀
        exact ⟨m₀, hw, k + j, walk.trans walk'⟩
    · have here : Fine s g := ⟨start, fun _ _ => rfl⟩
      obtain ⟨k, walk⟩ := join s g g here here
      exact ⟨g, here, k, walk⟩
  obtain ⟨m, hm, k, walk⟩ := last
  obtain ⟨j, walk'⟩ := join e m h hm ⟨stop, still⟩
  exact ⟨k + j, walk.trans walk'⟩

/-! ### The housing as a guide -/

/-- A part with the cells `S` in the place `a` and a part with the cells `S'` in the place `b`
share a cell. -/
def Share (S S' : (A → Int) → Prop) (a b : A → Int) : Prop :=
  ∃ c d, S c ∧ S' d ∧ ∀ x, a x + c x = b x + d x

theorem Share.symm {S S' : (A → Int) → Prop} {a b : A → Int} : Share S S' a b → Share S' S b a :=
  fun ⟨c, d, hc, hd, same⟩ => ⟨d, c, hd, hc, fun x => (same x).symm⟩

/-- The housing has room for the part `p` in the place `a`. The housing consists of the parts
outside `M`, which stand in their places in `g`. -/
def Fits (shape : P → (A → Int) → Prop) (M : P → Prop) (g : P → A → Int) (p : P)
    (a : A → Int) : Prop :=
  ∀ f, ¬ M f → ¬ Share (shape p) (shape f) a (g f)

open Classical in
/-- The place `a` moved by `e` cells along the axis `x`. -/
noncomputable def nudge (a : A → Int) (x : A) (e : Int) : A → Int :=
  fun y => if y = x then a y + e else a y

theorem nudge_same (a : A → Int) (x : A) (e : Int) : nudge a x e x = a x + e := if_pos rfl

theorem nudge_other (a : A → Int) {x y : A} (e : Int) (ne : y ≠ x) : nudge a x e y = a y := if_neg ne

/-- **The housing guides the parts.** Take two moving parts in places that the housing has room
for, and let them share a cell. Then along no axis the housing has room for both of them to back
away from each other by one cell. -/
def Guided (shape : P → (A → Int) → Prop) (M : P → Prop) (g : P → A → Int) : Prop :=
  ∀ p q a b, M p → M q → p ≠ q → Fits shape M g p a → Fits shape M g q b →
    Share (shape p) (shape q) a b →
    ∀ x, ¬ (Fits shape M g p (nudge a x (-1)) ∧ Fits shape M g q (nudge b x 1))

/-- The plain case. For any two moving parts, either the housing keeps them from ever meeting, or
along every axis at least one of the two has only one place. -/
theorem guided_of_tracks {shape : P → (A → Int) → Prop} {M : P → Prop} {g : P → A → Int}
    (tracks : ∀ p q, M p → M q → p ≠ q →
      (∀ a b, Fits shape M g p a → Fits shape M g q b → ¬ Share (shape p) (shape q) a b) ∨
      ∀ x, (∀ a a', Fits shape M g p a → Fits shape M g p a' → a x = a' x) ∨
        ∀ b b', Fits shape M g q b → Fits shape M g q b' → b x = b' x) : Guided shape M g := by
  intro p q a b mp mq ne fa fb share x ⟨fa', fb'⟩
  rcases tracks p q mp mq ne with never | one
  · exact never a b fa fb share
  · rcases one x with h | h
    · have := h _ _ fa fa'
      rw [nudge_same] at this
      omega
    · have := h _ _ fb fb'
      rw [nudge_same] at this
      omega

/-! ### Play -/

/-- Two cells `c` and `d` of two parts are apart along one axis, up to a play of `r` units. The
parts stand at `s` and `t` on this axis. -/
def Apart [Line T] (N r : Int) (s t : T) (c d : Int) : Prop :=
  le (shift s (N * (c + 1))) (shift t (N * d + r)) ∨ le (shift t (N * (d + 1))) (shift s (N * c + r))

theorem Apart.symm [Line T] {N r : Int} {s t : T} {c d : Int} (h : Apart N r s t c d) :
    Apart N r t s d c := Or.symm h

theorem Reads.mono [Continuum T] {N u u' : Int} (wider : u ≤ u') {t : T} {m : Int}
    (h : Reads N u t m) : Reads N u' t m :=
  ⟨lt_of_le_lt (mark_le (by omega)) h.1, lt_of_lt_le h.2 (mark_le (by omega))⟩

/-- If two readings put the cells `c` and `d` into one cell, and the first part does not reach back
by more than `w` or the second does not reach forward by more than `w`, then the first part is not
behind the second. -/
theorem not_behind [Continuum T] {N r w : Int} {s t : T} {m n c d : Int}
    (hs : Reads N (N - r - w) s m) (ht : Reads N (N - r - w) t n) (same : m + c = n + d)
    (held : le (mark (N * m - w)) s ∨ le t (mark (N * n + w))) :
    ¬ le (shift s (N * (c + 1))) (shift t (N * d + r)) := by
  intro h
  have e : N * m + N * c = N * n + N * d := by rw [← Int.mul_add, ← Int.mul_add, same]
  rcases held with i | i
  · have := lt_of_le_lt (le_trans (shift_mono _ i) h) (shift_lt _ ht.2)
    rw [shift_mark, shift_mark, mark_lt_mark, Int.mul_add] at this
    omega
  · have := lt_of_lt_le (shift_lt _ hs.1) (le_trans h (shift_mono _ i))
    rw [shift_mark, shift_mark, mark_lt_mark, Int.mul_add] at this
    omega

/-- A reading of a part that is apart from the housing is a place that the housing has room for.
The housing stands at whole cells, and `w` is the play between it and the part. -/
theorem reads_fits [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {g : P → A → Int}
    {N w : Int} {p : P} {a : A → T} {m : A → Int}
    (free : ∀ f c d, ¬ M f → shape p c → shape f d →
      ∃ x, Apart N w (a x) (mark (N * g f x)) (c x) (d x))
    (reads : ∀ x, Reads N (N - w) (a x) (m x)) : Fits shape M g p m := by
  intro f nf ⟨c, d, hc, hd, same⟩
  obtain ⟨x, h⟩ := free f c d nf hc hd
  have e : N * m x + N * c x = N * g f x + N * d x := by
    rw [← Int.mul_add, ← Int.mul_add, same x]
  rcases h with h | h
  · have := lt_of_lt_le (shift_lt _ (reads x).1) h
    rw [shift_mark, shift_mark, mark_lt_mark, Int.mul_add] at this
    omega
  · have := lt_of_le_lt h (shift_lt _ (reads x).2)
    rw [shift_mark, shift_mark, mark_lt_mark, Int.mul_add] at this
    omega

/-! ### The main theorem -/

section Main

variable [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {movers : List P}
  {axes : List A} {g h : P → A → Int} {path : T → P → A → T} {s e : T} {N r w : Int}

/-- **Held parts need no small gaps.** All moving parts move continuously and at the same time,
with a play of `r` units between any two of them. The readings of a part are places that the
housing has room for. If two readings share a cell, then along every axis the first part does not
reach back by more than `w`, or the second does not reach forward by more than `w`. If
`2 * (r + w)` is less than one cell, then whole steps of single parts lead from every reading at
the start to every reading at the end. The number of parts does not matter. -/
theorem held_walk (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) (nonneg : 0 ≤ r + w)
    (small : 2 * (r + w) < N) (cont : ∀ p x, M p → Continuous fun t => path t p x)
    (still : ∀ p, ¬ M p → h p = g p)
    (clear : ∀ f f', ¬ M f → ¬ M f' → f ≠ f' → ¬ Share (shape f) (shape f') (g f) (g f'))
    (room : ∀ t p m, M p → (∀ x, Reads N (N - r - w) (path t p x) (m x)) → Fits shape M g p m)
    (apart : ∀ t p q c d, M p → M q → p ≠ q → shape p c → shape q d →
      ∃ x, Apart N r (path t p x) (path t q x) (c x) (d x))
    (held : ∀ t p q m n, M p → M q → p ≠ q → (∀ x, Reads N (N - r - w) (path t p x) (m x)) →
      (∀ x, Reads N (N - r - w) (path t q x) (n x)) → Share (shape p) (shape q) m n →
      ∀ x, le (mark (N * m x - w)) (path t p x) ∨ le (path t q x) (mark (N * n x + w)))
    (start : ∀ p x, M p → Reads N (N - r - w) (path s p x) (g p x))
    (stop : ∀ p x, M p → Reads N (N - r - w) (path e p x) (h p x)) :
    ∃ k, Walk (solids shape) (Solo M) g k h := by
  refine reading_walk cover all (Fit := fun t p x m => Reads N (N - r - w) (path t p x) m)
    (fun t p x m mp c => reads_near (cont p x mp) c) (fun t p x _ => reads_some (by omega) (by omega) _)
    (fun t p x m m' _ c c' => reads_close (by omega) (by omega) c c') (fun t m reads seat => ?_)
    start stop still
  rw [legal_whole]
  intro p q c d ne hc hd same
  have share : Share (shape p) (shape q) (m p) (m q) := ⟨c, d, hc, hd, same⟩
  by_cases mp : M p
  · by_cases mq : M q
    · obtain ⟨x, i | i⟩ := apart t p q c d mp mq ne hc hd
      · exact not_behind (reads p x mp) (reads q x mq) (same x)
          (held t p q _ _ mp mq ne (fun x => reads p x mp) (fun x => reads q x mq) share x) i
      · exact not_behind (reads q x mq) (reads p x mp) (same x).symm
          (held t q p _ _ mq mp (Ne.symm ne) (fun x => reads q x mq) (fun x => reads p x mp)
            share.symm x) i
    · exact room t p _ mp (fun x => reads p x mp) q mq (seat q mq ▸ share)
  · by_cases mq : M q
    · exact room t q _ mq (fun x => reads q x mq) p mp (seat p mp ▸ share).symm
    · exact clear p q mp mq ne (seat p mp ▸ seat q mq ▸ share)

/-- **One gap for every size.** All moving parts move continuously and at the same time. The play
is `r` units between two moving parts and `w` units between a moving part and the housing. The
housing guides the parts. If `2 * (r + w)` is less than one cell, then whole steps of single parts
lead from every reading at the start to every reading at the end. The number of parts does not
matter. -/
theorem guided_walk (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (small : 2 * (r + w) < N) (guided : Guided shape M g)
    (cont : ∀ p x, M p → Continuous fun t => path t p x) (still : ∀ p, ¬ M p → h p = g p)
    (clear : ∀ f f', ¬ M f → ¬ M f' → f ≠ f' → ¬ Share (shape f) (shape f') (g f) (g f'))
    (free : ∀ t p f c d, M p → ¬ M f → shape p c → shape f d →
      ∃ x, Apart N w (path t p x) (mark (N * g f x)) (c x) (d x))
    (apart : ∀ t p q c d, M p → M q → p ≠ q → shape p c → shape q d →
      ∃ x, Apart N r (path t p x) (path t q x) (c x) (d x))
    (start : ∀ p x, M p → Reads N (N - r - w) (path s p x) (g p x))
    (stop : ∀ p x, M p → Reads N (N - r - w) (path e p x) (h p x)) :
    ∃ k, Walk (solids shape) (Solo M) g k h := by
  have room : ∀ t p m, M p → (∀ x, Reads N (N - w) (path t p x) (m x)) → Fits shape M g p m :=
    fun t p m mp => reads_fits fun f c d => free t p f c d mp
  refine held_walk cover all (by omega) small cont still clear
    (fun t p m mp reads => room t p m mp fun x => (reads x).mono (by omega)) apart
    (fun t p q m n mp mq ne hm hn share x => ?_) start stop
  refine Classical.byContradiction fun no => ?_
  obtain ⟨back, front⟩ := not_or.1 no
  refine guided p q m n mp mq ne (room t p m mp fun x => (hm x).mono (by omega))
    (room t q n mq fun x => (hn x).mono (by omega)) share x
    ⟨room t p _ mp fun y => ?_, room t q _ mq fun y => ?_⟩
  · by_cases c : y = x
    · subst c
      rw [nudge_same]
      refine ⟨lt_of_le_lt (mark_le ?_) (hm y).1, lt_of_lt_le back (mark_le ?_)⟩ <;>
        rw [Int.mul_add] <;> omega
    · rw [nudge_other _ _ c]
      exact (hm y).mono (by omega)
  · by_cases c : y = x
    · subst c
      rw [nudge_same]
      refine ⟨lt_of_le_lt (mark_le ?_) front, lt_of_lt_le (hn y).2 (mark_le ?_)⟩ <;>
        rw [Int.mul_add] <;> omega
    · rw [nudge_other _ _ c]
      exact (hn y).mono (by omega)

end Main

/-! ### Play between all parts

`loose N r` of `GridMotion.lean` allows the same play `r` between all parts, and `cells N g` puts
every part exactly into its cells. -/

section Uniform

variable [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {movers : List P}
  {axes : List A} {g h : P → A → Int} {N r : Int}

/-- Solids at whole places that overlap are not made legal by a play of less than one cell. -/
theorem no_share_of_loose {a : P → A → T} (less : r < N) (ok : Legal (loose N r (solids shape)) a)
    {p q : P} (ne : p ≠ q) (hp : a p = cells N g p) (hq : a q = cells N g q) :
    ¬ Share (shape p) (shape q) (g p) (g q) := by
  rintro ⟨c, d, hc, hd, same⟩
  obtain ⟨x, h⟩ := legal_loose.1 ok p q c d ne hc hd
  have e : N * g p x + N * c x = N * g q x + N * d x := by
    rw [← Int.mul_add, ← Int.mul_add, same x]
  rw [hp, hq] at h
  unfold cells at h
  rw [shift_mark, shift_mark, shift_mark, shift_mark, mark_le_mark, mark_le_mark, Int.mul_add,
    Int.mul_add] at h
  omega

/-- **One gap for every size, between whole places.** If the housing guides the parts and the play
is less than a quarter of a cell, then continuous motion with play joins two whole arrangements
exactly when whole steps of single parts do. The number of parts does not matter. -/
theorem guided_iff_single (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) (nonneg : 0 ≤ r)
    (small : 4 * r < N) (guided : Guided shape M g) :
    Glide (loose N r (solids shape)) M (cells N g : P → A → T) (cells N h) ↔
      ∃ k, Walk (solids shape) (Solo M) g k h := by
  constructor
  · rintro ⟨path, cont, ok, rest, s, e, hs, he⟩
    have seat : ∀ t p, ¬ M p → path t p = cells N g p := fun t p np => rest p np t
    have still : ∀ p, ¬ M p → h p = g p := by
      intro p np
      funext x
      have a := congrFun (seat e p np) x
      rw [he] at a
      have b : N * h p x = N * g p x := by
        have := congrArg whole a
        unfold cells at this
        rwa [whole_mark, whole_mark] at this
      exact Int.eq_of_mul_eq_mul_left (by omega) b
    refine guided_walk (r := r) (w := r) (s := s) (e := e) cover all nonneg nonneg (by omega)
      guided (fun p x _ => cont p x) still
      (fun f f' nf nf' ne => no_share_of_loose (by omega) (ok s) ne (seat s f nf) (seat s f' nf'))
      (fun t p f c d mp nf hc hd => ?_)
      (fun t p q c d _ _ ne hc hd => legal_loose.1 (ok t) p q c d ne hc hd) ?_ ?_
    · obtain ⟨x, i⟩ := legal_loose.1 (ok t) p f c d (fun c => nf (c ▸ mp)) hc hd
      rw [seat t f nf] at i
      exact ⟨x, i⟩
    · intro p x _
      rw [hs]
      exact mark_reads (by omega) _
    · intro p x _
      rw [he]
      exact mark_reads (by omega) _
  · rintro ⟨k, walk⟩
    exact walk_play nonneg (by omega) (walk.mono fun _ _ => Solo.step)

/-- The same for steps that move several parts at once. -/
theorem guided_iff_whole (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) (nonneg : 0 ≤ r)
    (small : 4 * r < N) (guided : Guided shape M g) :
    Glide (loose N r (solids shape)) M (cells N g : P → A → T) (cells N h) ↔
      ∃ k, Walk (solids shape) (Step M) g k h :=
  ⟨fun glide => ((guided_iff_single cover all nonneg small guided).1 glide).imp fun _ walk =>
    walk.mono fun _ _ => Solo.step, fun ⟨_, walk⟩ => walk_play nonneg (by omega) walk⟩

end Uniform

/-! ### Parts that turn a little

A part that is trimmed and turned a little still fills the middle of every cell of a copy that is
only shifted. This is all that the theorem needs. -/

/-- The point `y` lies in the cell `c` of a part that stands at `a`, at least `k` units away from
the faces of the cell. -/
def Core [Line T] (N k : Int) (a : A → T) (c : A → Int) (y : A → T) : Prop :=
  ∀ x, lt (shift (a x) (N * c x + k)) (y x) ∧ lt (y x) (shift (a x) (N * (c x + 1) - k))

/-- Two open stretches of a line with a common part have a common point. -/
theorem common [Continuum T] {a a' b b' : T} (h : lt a b) (i : lt a b') (j : lt a' b)
    (k : lt a' b') : ∃ y, lt a y ∧ lt a' y ∧ lt y b ∧ lt y b' := by
  obtain ⟨l, hl, l₁, l₂⟩ : ∃ l, (lt l b ∧ lt l b') ∧ le a l ∧ le a' l :=
    (total a a').elim (fun c => ⟨a', ⟨j, k⟩, c, le_self _⟩) fun c => ⟨a, ⟨h, i⟩, le_self _, c⟩
  obtain ⟨r, hr, r₁, r₂⟩ : ∃ r, lt l r ∧ le r b ∧ le r b' :=
    (total b b').elim (fun c => ⟨b, hl.1, le_self _, c⟩) fun c => ⟨b', hl.2, c, le_self _⟩
  obtain ⟨y, hy, hy'⟩ := dense hr
  exact ⟨y, lt_of_le_lt l₁ hy, lt_of_le_lt l₂ hy, lt_of_lt_le hy' r₁, lt_of_lt_le hy' r₂⟩

/-- If the middles of two cells have no common point, then the cells are apart along some axis up
to a play of both margins together. -/
theorem apart_of_cores [Continuum T] {N k l : Int} (hk : 2 * k < N) (hl : 2 * l < N) {a b : A → T}
    {c d : A → Int} (never : ∀ y, Core N k a c y → ¬ Core N l b d y) :
    ∃ x, Apart N (k + l) (a x) (b x) (c x) (d x) := by
  refine Classical.byContradiction fun no => ?_
  have meet : ∀ x, ∃ y, (lt (shift (a x) (N * c x + k)) y ∧ lt y (shift (a x) (N * (c x + 1) - k))) ∧
      lt (shift (b x) (N * d x + l)) y ∧ lt y (shift (b x) (N * (d x + 1) - l)) := by
    intro x
    obtain ⟨i, j⟩ := not_or.1 fun h => no ⟨x, h⟩
    have self : ∀ (t : T) {m n : Int}, m < n → lt (shift t m) (shift t n) := fun t m n less h => by
      rw [shift_le_shift] at h
      have := whole_mono h
      rw [whole_shift] at this
      omega
    have i' : lt (shift (b x) (N * d x + l)) (shift (a x) (N * (c x + 1) - k)) := fun h => i (by
      rw [shift_le_shift] at h ⊢
      rwa [show N * (c x + 1) - (N * d x + (k + l)) = N * (c x + 1) - k - (N * d x + l) by omega])
    have j' : lt (shift (a x) (N * c x + k)) (shift (b x) (N * (d x + 1) - l)) := fun h => j (by
      rw [shift_le_shift] at h ⊢
      rwa [show N * (d x + 1) - (N * c x + (k + l)) = N * (d x + 1) - l - (N * c x + k) by omega])
    obtain ⟨y, h₁, h₂, h₃, h₄⟩ := common (self (a x) (by rw [Int.mul_add]; omega)) j' i'
      (self (b x) (by rw [Int.mul_add]; omega))
    exact ⟨y, ⟨h₁, h₃⟩, h₂, h₄⟩
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice meet
  exact never y (fun x => (hy x).1) fun x => (hy x).2

/-- How a turned part fills the middles of the cells. The part `S` is trimmed by `k` units and stands
at `a`, and `turn` takes every point of it to its real place. If every point `y` of the middle of
a cell comes from a point that is at most `err` units away along every axis, then the turned part
fills the middle of the cell with the margin `k + err`. -/
theorem fills_of_turn [Continuum T] {N k err : Int} {a : A → T} {c : A → Int}
    {S : (A → T) → Prop} (trimmed : ∀ z, Core N k a c z → S z) {turn : (A → T) → A → T}
    (back : ∀ y, Core N (k + err) a c y →
      ∃ z, turn z = y ∧ ∀ x, le (y x) (shift (z x) err) ∧ le (z x) (shift (y x) err)) :
    ∀ y, Core N (k + err) a c y → ∃ z, S z ∧ turn z = y := by
  intro y hy
  obtain ⟨z, hz, near⟩ := back y hy
  refine ⟨z, trimmed z fun x => ⟨fun h => ?_, fun h => ?_⟩, hz⟩
  · refine (hy x).1 (le_trans (near x).1 ?_)
    have := shift_mono err h
    rwa [shift_shift, Int.add_assoc] at this
  · refine (hy x).2 ?_
    have := shift_mono (-err) (le_trans h (near x).2)
    rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero,
      show N * (c x + 1) - k + -err = N * (c x + 1) - (k + err) by omega] at this

section Turned

variable [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {movers : List P}
  {axes : List A} {g h : P → A → Int} {path : T → P → A → T} {s e : T} {N k l : Int}

/-- **One gap for every size, also for parts that turn a little.** `body t p` is the set of points
that the part `p` fills at the time `t`. It may be trimmed, turned or bent. We only need a copy of
the part that is shifted by `path t p`, changes continuously and has the middles of its cells
inside the body, where `k` is the margin. The margin of the housing is `l`. Different bodies never
share a point, and the housing guides the parts. If `6 * k + 2 * l` is less than one cell, then
whole steps of single parts lead from every reading at the start to every reading at the end.

For a gap of `gap` units between parts and a turning error of `err` units, take `k` as half the gap
plus the error and `l` as half the gap. The condition becomes `4 * gap + 6 * err < N`. -/
theorem turned_walk (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (small : 6 * k + 2 * l < N) (guided : Guided shape M g)
    (cont : ∀ p x, M p → Continuous fun t => path t p x) (still : ∀ p, ¬ M p → h p = g p)
    (clear : ∀ f f', ¬ M f → ¬ M f' → f ≠ f' → ¬ Share (shape f) (shape f') (g f) (g f'))
    {body : T → P → (A → T) → Prop}
    (fills : ∀ t p c y, M p → shape p c → Core N k (path t p) c y → body t p y)
    (wall : ∀ t f c y, ¬ M f → shape f c → Core N l (fun x => mark (N * g f x)) c y → body t f y)
    (never : ∀ t p q y, M p → p ≠ q → body t p y → ¬ body t q y)
    (start : ∀ p x, M p → Reads N (N - 3 * k - l) (path s p x) (g p x))
    (stop : ∀ p x, M p → Reads N (N - 3 * k - l) (path e p x) (h p x)) :
    ∃ k, Walk (solids shape) (Solo M) g k h := by
  have eq : N - (k + k) - (k + l) = N - 3 * k - l := by omega
  refine guided_walk (r := k + k) (w := k + l) cover all (by omega) (by omega) (by omega) guided
    cont still clear (fun t p f c d mp nf hc hd => ?_) (fun t p q c d mp mq ne hc hd => ?_)
    (eq ▸ start) (eq ▸ stop)
  · exact apart_of_cores (by omega) (by omega) fun y hy hy' =>
      never t p f y mp (fun c => nf (c ▸ mp)) (fills t p c y mp hc hy) (wall t f d y nf hd hy')
  · exact apart_of_cores (by omega) (by omega) fun y hy hy' =>
      never t p q y mp ne (fills t p c y mp hc hy) (fills t q d y mq hd hy')

/-- The same when we know in another way how far the housing lets the parts go. Every reading of a
part is a place that the housing has room for, and if two readings share a cell, then along every
axis one of the two parts is held within `w` units of its whole place. Now `4 * k + 2 * w` has to
be less than one cell. For a gap of `gap` units, a turning error of `err` units and parts that are
held within `gap` units, this is `4 * gap + 4 * err < N`. -/
theorem turned_held_walk {w : Int} (cover : ∀ p, M p → p ∈ movers) (all : ∀ x, x ∈ axes)
    (hk : 0 ≤ k) (hw : 0 ≤ w) (small : 4 * k + 2 * w < N)
    (cont : ∀ p x, M p → Continuous fun t => path t p x) (still : ∀ p, ¬ M p → h p = g p)
    (clear : ∀ f f', ¬ M f → ¬ M f' → f ≠ f' → ¬ Share (shape f) (shape f') (g f) (g f'))
    (room : ∀ t p m, M p → (∀ x, Reads N (N - 2 * k - w) (path t p x) (m x)) → Fits shape M g p m)
    (held : ∀ t p q m n, M p → M q → p ≠ q → (∀ x, Reads N (N - 2 * k - w) (path t p x) (m x)) →
      (∀ x, Reads N (N - 2 * k - w) (path t q x) (n x)) → Share (shape p) (shape q) m n →
      ∀ x, (le (mark (N * m x - w)) (path t p x) ∧ le (path t p x) (mark (N * m x + w))) ∨
        le (mark (N * n x - w)) (path t q x) ∧ le (path t q x) (mark (N * n x + w)))
    {body : T → P → (A → T) → Prop}
    (fills : ∀ t p c y, M p → shape p c → Core N k (path t p) c y → body t p y)
    (never : ∀ t p q y, M p → M q → p ≠ q → body t p y → ¬ body t q y)
    (start : ∀ p x, M p → Reads N (N - 2 * k - w) (path s p x) (g p x))
    (stop : ∀ p x, M p → Reads N (N - 2 * k - w) (path e p x) (h p x)) :
    ∃ k, Walk (solids shape) (Solo M) g k h := by
  have eq : N - (k + k) - w = N - 2 * k - w := by omega
  refine held_walk (r := k + k) (w := w) cover all (by omega) (by omega) cont still clear
    (eq ▸ room) (fun t p q c d mp mq ne hc hd => ?_)
    (fun t p q m n mp mq ne hm hn share x =>
      (held t p q m n mp mq ne (eq ▸ hm) (eq ▸ hn) share x).imp And.left And.right)
    (eq ▸ start) (eq ▸ stop)
  exact apart_of_cores (by omega) (by omega) fun y hy hy' =>
    never t p q y mp mq ne (fills t p c y mp hc hy) (fills t q d y mq hd hy')

end Turned

#print axioms reading_walk
#print axioms held_walk
#print axioms guided_walk
#print axioms guided_iff_single
#print axioms guided_iff_whole
#print axioms turned_walk
#print axioms turned_held_walk
#print axioms fills_of_turn

end GuidedGaps
