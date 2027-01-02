import OneKey

/-!
# One loose key and pushes of one cell: five pieces are the fewest that it cannot serve

Unfinished. Still to prove here: with at most four plates one key plays every rule.
`lab/one_key_small.py` checks that part as a program for all rules on four plates. Next step: put
its flat map into Lean.

The box is the one of `OneKey.lean`. Every piece of the puzzle is a plate that slides by one cell
along an axis of its own, so it is out or in. One more part, the key, lies loose between the plates
and slides in whole steps along all three axes. All parts are solid sets of cells of any shape.

`OneKey.lean` shows that one key fails for seven plates and the rule that one or two are pushed in.
Here the same holds from five plates on, whatever the axes are (`five_or_more`).

The proof has two cases. If three plates share an axis, the key can never move along this axis
(`no_climb`), and the map argument of `OneKey.lean` applies to any five plates (`five_plates`).
Otherwise two plates share one axis, two others share a second axis, and one plate has the third
(`spread`). With one plate in, the key gets to a place where its partner is free to go in or out.
From there the key can go only along the third axis, and everywhere on its way the partner or the
fifth plate is free. So no plate of the second axis is ever free, and none of them can be pushed in.

Not covered: pushes of more than one cell, parts that turn and more than one loose part.
-/

namespace OneKeySmall

open OneKey

/-! ## Five pieces or more -/

section Five

variable {V : Type} {M : Machine V} {S : Step V}

/-- **The step that makes the only visible move.** In a play with one visible move there is one
step that makes it. Before this step only the key moves. So a property of the key that all key
steps keep still holds when the plate moves. -/
theorem split {x : V → Bool} {h : Place} {T : Place → Prop} (start : T h)
    (keep : ∀ u v, T u → M.Legal x u → M.Legal x v → S x u x v → T v)
    {k : Nat} {z : V → Bool} {g : Place} (P : Play M S x h k z g) :
    (k = 0 → z = x ∧ T g) ∧ (k = 1 → ∃ u v, M.Legal x u ∧ T u ∧ S x u z v ∧ M.Legal z v) := by
  induction P with
  | stay _ => exact ⟨fun _ => ⟨rfl, start⟩, fun e => absurd e (by decide)⟩
  | @step k m y z g g' P s d l ih =>
    constructor
    · intro e
      have hm : m = 0 := by omega
      subst hm
      obtain ⟨e1, t⟩ := ih.1 (by omega)
      have e2 := differ_zero d
      subst e2
      subst e1
      exact ⟨rfl, keep _ _ t P.legal l s⟩
    · intro e
      by_cases hk : k = 0
      · obtain ⟨e1, t⟩ := ih.1 hk
        subst e1
        exact ⟨g, g', P.legal, t, s, l⟩
      · have hm : m = 0 := by omega
        subst hm
        have e2 := differ_zero d
        subst e2
        exact ih.2 (by omega)

/-- Two neighbouring positions are joined by one step, and the key gets to this step by itself. -/
theorem push {R : (V → Bool) → Prop} (same : SamePuzzle R M S) {x y : V → Bool} (rx : R x)
    (ry : R y) (n : OneMove x y) {T : Place → Prop} {h : Place} (lh : M.Legal x h) (start : T h)
    (keep : ∀ u v, T u → M.Legal x u → M.Legal x v → S x u x v → T v) :
    ∃ u v, M.Legal x u ∧ T u ∧ S x u y v ∧ M.Legal y v := by
  obtain ⟨g, lg⟩ := (same.positions y).1 ry
  exact (split start keep ((same.solutions 1 x h y g lh lg).2 (.move (.stay rx) n ry))).2 rfl

/-- When a plate is pushed in, the key stays where it is or it is carried along. -/
theorem carried (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {x y : V → Bool} {u v : Place}
    {i : V} (s : Together M x u y v) (xi : x i = false) (yi : y i = true) :
    v = u ∨ v = u.slide (M.axis i) (M.stroke i) := by
  obtain ⟨a, t, _, e, move⟩ := s
  have mv := (move i).resolve_left (by rw [xi, yi]; decide)
  rw [xi, yi] at mv
  have nz : M.stroke i ≠ 0 := by have := short i; omega
  obtain ⟨e1, e2⟩ := slide_inj nz mv
  rw [← e1, ← e2] at e
  exact e

theorem slide_cancel {p g : Place} {a : Axis} {t : Int} (e : p.slide a t = g.slide a t) : p = g := by
  have := congrArg (fun r => Place.slide r a (-t)) e
  simpa only [slide_slide] using this

variable [DecidableEq V]

open Machine

/-- If only plate `i` is in, then it is not free. Without it no plate would be in. -/
theorem held (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x) {i : V} {g : Place}
    (l : M.Legal (pair i i) g) (f : ∀ s, M.Free i s g) : False := by
  have e : M.Legal (fun _ => false) g := q.legal l fun k => by
    by_cases hk : k = i
    · subst hk
      exact f false
    · have := l.key_apart k
      rw [pair_out hk hk] at this
      exact this
  obtain ⟨⟨_, hk⟩, _⟩ := ok _ _ e
  exact Bool.false_ne_true hk

theorem one_more {i j : V} (h : i ≠ j) : OneMove (pair i i) (pair i j) := by
  refine ⟨j, ?_, fun k hk => ?_⟩
  · rw [pair_in (Or.inr rfl), pair_out (Ne.symm h) (Ne.symm h)]
    decide
  · by_cases c : k = i
    · rw [pair_in (Or.inl c), pair_in (Or.inl c)]
    · rw [pair_out c hk, pair_out c c]

/-! ### Two axes with two plates and one plate on the third -/

/-- The places that the key reaches from `p` when it goes only the way that plate `w` is pushed. -/
inductive Line (M : Machine V) (w : V) (p : Place) : Place → Prop
  | start : Line M w p p
  | next {g : Place} : Line M w p g → M.Free w false g →
      Line M w p (g.slide (M.axis w) (M.stroke w))

/-- Only plate `i` is in and plate `i'` is free. Plates `j` and `j'` share a second axis and plate
`w` has the third. Then the key is stuck on a line along the axis of `w`. On this line `i'` or `w`
is free, so `j` never is. -/
theorem spread_from (same : SamePuzzle OneOrTwo M S)
    (group : ∀ x h y g, S x h y g → Together M x h y g) (q : M.Quiet)
    (ok : ∀ x h, M.Legal x h → OneOrTwo x) (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    {i i' j j' w : V} (hj : j ≠ j') (ai : M.axis i' = M.axis i) (aj : M.axis j' = M.axis j)
    (h1 : M.axis i ≠ M.axis j) (h2 : M.axis i ≠ M.axis w) (h3 : M.axis j ≠ M.axis w)
    {p : Place} (lp : M.Legal (pair i i) p) (fp : ∀ s, M.Free i' s p) : False := by
  have nij : j ≠ i := fun e => h1 (by rw [e])
  have nij' : j' ≠ i := fun e => h1 (by rw [← aj, e])
  have nwi : w ≠ i := fun e => h2 (by rw [e])
  have n1 : j ≠ i' := fun e => h1 (by rw [← ai, e])
  have n2 : j' ≠ i' := fun e => h1 (by rw [← ai, ← aj, e])
  have n3 : w ≠ i' := fun e => h2 (by rw [← ai, e])
  have n4 : j ≠ w := fun e => h3 (by rw [e])
  have n5 : j' ≠ w := fun e => h3 (by rw [← aj, e])
  have out : ∀ {g : Place} {k : V}, k ≠ i → M.Legal (pair i i) g → M.Free k false g := by
    intro g k hk l
    have := l.key_apart k
    rw [pair_out hk hk] at this
    exact this
  have busy : ∀ {g : Place} {k : V}, Line M w p g → M.Legal (pair i i) g → k ≠ i' → k ≠ w →
      (∀ s, M.Free k s g) → False := by
    intro g k t lg k1 k2 f
    cases t with
    | start => exact two_free q ok k1 lg f fp
    | next _ f' =>
      exact two_free q ok k2 lg f fun s => by
        cases s
        · exact out nwi lg
        · exact free_in rfl f'
  have keep : ∀ u v, Line M w p u → M.Legal (pair i i) u → M.Legal (pair i i) v →
      S (pair i i) u (pair i i) v → Line M w p v := by
    intro u v t lu lv s
    obtain ⟨b, r, hr, e | e, _⟩ := group _ _ _ _ s
    · rw [e]
      exact t
    by_cases c1 : M.axis i = b
    · rcases free_twice c1 (short i) hr e (lu.key_apart i) (lv.key_apart i) with f | f
      · exact (held q ok lu f).elim
      · exact (held q ok lv f).elim
    by_cases c2 : M.axis j = b
    · rcases free_twice c2 (short j) hr e (lu.key_apart j) (lv.key_apart j) with f | f
      · exact (busy t lu n1 n4 f).elim
      rcases free_twice (aj.trans c2) (short j') hr e (lu.key_apart j') (lv.key_apart j') with f' | f'
      · exact (busy t lu n2 n5 f').elim
      · exact (two_free q ok hj lv f f').elim
    have c3 : M.axis w = b := by
      revert h1 h2 h3 c1 c2
      cases M.axis i <;> cases M.axis j <;> cases M.axis w <;> cases b <;> decide
    by_cases c4 : M.stroke w = r
    · have := Line.next t (out nwi lu)
      rw [c3, c4, ← e] at this
      exact this
    · have c5 : M.stroke w = -r := by have := short w; omega
      have back : u = v.slide (M.axis w) (M.stroke w) := by rw [c3, c5, e, slide_slide]
      have fw : ∀ s, M.Free w s u := fun s => by
        cases s
        · exact out nwi lu
        · exact free_in back (out nwi lv)
      cases t with
      | start => exact (two_free q ok n3 lu fw fp).elim
      | next t _ => exact slide_cancel back ▸ t
  obtain ⟨u, v, lu, tu, s, lv⟩ :=
    push same (pair_ok i i) (pair_ok i j) (one_more nij.symm) lp Line.start keep
  rcases carried short (group _ _ _ _ s) (pair_out nij nij) (pair_in (Or.inr rfl)) with e | e
  · rw [e] at lv
    refine busy tu lu n1 n4 fun s => ?_
    cases s
    · exact out nij lu
    · have := lv.key_apart j
      rw [pair_in (Or.inr rfl)] at this
      exact this
  · have b := lv.key_apart j'
    rw [pair_out nij' hj.symm] at b
    rcases free_twice aj (short j') (short j) e (out nij' lu) b with f | f
    · exact busy tu lu n2 n5 f
    · have l : M.Legal (fun k => if k = j' then true else pair i j k) v := q.legal lv fun k => by
        by_cases hk : k = j'
        · simp only [if_pos hk]
          rw [hk]
          exact f true
        · simp only [if_neg hk]
          exact lv.key_apart k
      refine (ok _ _ l).2 i j j' nij.symm nij'.symm hj ?_ ?_ ?_
      · simp only [if_neg nij'.symm]
        exact pair_in (Or.inl rfl)
      · simp only [if_neg hj]
        exact pair_in (Or.inr rfl)
      · simp only [if_true]

/-- **Two plates on one axis, two on a second and one on the third are too many for one key.** -/
theorem spread (same : SamePuzzle OneOrTwo M S)
    (group : ∀ x h y g, S x h y g → Together M x h y g) (q : M.Quiet)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    {i i' j j' w : V} (hi : i ≠ i') (hj : j ≠ j') (ai : M.axis i' = M.axis i)
    (aj : M.axis j' = M.axis j) (h1 : M.axis i ≠ M.axis j) (h2 : M.axis i ≠ M.axis w)
    (h3 : M.axis j ≠ M.axis w) : False := by
  have ok : ∀ x h, M.Legal x h → OneOrTwo x := fun x h l => (same.positions x).2 ⟨h, l⟩
  obtain ⟨h0, l0⟩ := (same.positions _).1 (pair_ok i i)
  obtain ⟨u, v, lu, _, s, lv⟩ := push same (pair_ok i i) (pair_ok i i') (one_more hi)
    (T := fun _ => True) l0 trivial fun _ _ _ _ _ _ => trivial
  rcases carried short (group _ _ _ _ s) (pair_out hi.symm hi.symm) (pair_in (Or.inr rfl)) with e | e
  · rw [e] at lv
    refine spread_from same group q ok short hj ai aj h1 h2 h3 lu fun s => ?_
    cases s
    · have := lu.key_apart i'
      rw [pair_out hi.symm hi.symm] at this
      exact this
    · have := lv.key_apart i'
      rw [pair_in (Or.inr rfl)] at this
      exact this
  · have a := lu.key_apart i
    have b := lv.key_apart i
    rw [pair_in (Or.inl rfl)] at a b
    rcases free_twice ai.symm (short i) (short i') e a b with f | f
    · exact held q ok lu f
    · refine spread_from same group q ok short hj ai.symm aj (by rw [ai]; exact h1)
        (by rw [ai]; exact h2) h3 (p := v) (q.legal lv fun k => ?_) f
      by_cases hk : k = i
      · rw [hk]
        exact f _
      · have := lv.key_apart k
        by_cases hk' : k = i'
        · rw [pair_in (Or.inl hk')]
          rw [pair_in (Or.inr hk')] at this
          exact this
        · rw [pair_out hk' hk']
          rw [pair_out hk hk'] at this
          exact this

/-! ### Three plates on one axis -/

/-- Plate `b` is pushed in along the axis `a` and carries the key along. -/
structure Climb (M : Machine V) (a : Axis) (x : V → Bool) (h : Place) (y : V → Bool) (g : Place)
    (b : V) : Prop where
  lx : M.Legal x h
  ly : M.Legal y g
  ax : M.axis b = a
  out : x b = false
  isIn : y b = true
  rest : ∀ j, j ≠ b → y j = x j
  carry : g = h.slide (M.axis b) (M.stroke b)

/-- A plate that carries the key is the only one with its direction. -/
theorem Climb.lone {a : Axis} {x y : V → Bool} {h g : Place} {b : V} (c : Climb M a x h y g b)
    (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x) {k : V} (hk : k ≠ b)
    (ak : M.axis k = a) : M.stroke k ≠ M.stroke b := fun e =>
  no_carry q ok hk (ak.trans c.ax.symm) e c.lx c.ly c.carry c.out c.isIn c.rest

/-- **When a plate carries the key along a crowded axis.** Then this axis has exactly three
plates, one of the other two is the only plate that is in, and the last one is out. -/
theorem Climb.shape {a : Axis} {x y : V → Bool} {h g : Place} {b : V} (c : Climb M a x h y g b)
    (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) (three : Crowded M a) :
    ∃ u w, u ≠ b ∧ w ≠ b ∧ u ≠ w ∧ M.axis u = a ∧ M.axis w = a ∧ M.stroke u = M.stroke w ∧
      (∀ k, M.axis k = a → k = b ∨ k = u ∨ k = w) ∧ x = pair u u ∧ y = pair u b := by
  have back : ∀ k, k ≠ b → M.axis k = a → h = g.slide (M.axis k) (M.stroke k) := by
    intro k hk ak
    have s1 := c.lone q ok hk ak
    have s2 := short k
    have s3 := short b
    have s4 : M.stroke k = -M.stroke b := by omega
    rw [s4, ak, ← c.ax, c.carry, slide_slide]
  have before : ∀ k, k ≠ b → M.axis k = a → x k = false → ∀ s, M.Free k s h := by
    intro k hk ak xk s
    have f := c.lx.key_apart k
    have f' := c.ly.key_apart k
    rw [c.rest k hk, xk] at f'
    rw [xk] at f
    cases s
    · exact f
    · exact free_in (back k hk ak) f'
  have after : ∀ k, k ≠ b → M.axis k = a → x k = true → ∀ s, M.Free k s g := by
    intro k hk ak xk s
    have f := c.lx.key_apart k
    have f' := c.ly.key_apart k
    rw [c.rest k hk, xk] at f'
    rw [xk] at f
    cases s
    · exact free_out (back k hk ak) f
    · exact f'
  have differ : ∀ k l, k ≠ b → l ≠ b → k ≠ l → M.axis k = a → M.axis l = a → x k ≠ x l := by
    intro k l hk hl hkl ak al e
    cases xk : x k
    · exact two_free q ok hkl c.lx (before k hk ak xk) (before l hl al (e ▸ xk))
    · exact two_free q ok hkl c.ly (after k hk ak xk) (after l hl al (e ▸ xk))
  have go : ∀ u w, u ≠ b → w ≠ b → u ≠ w → M.axis u = a → M.axis w = a → x u = true →
      ∃ u w, u ≠ b ∧ w ≠ b ∧ u ≠ w ∧ M.axis u = a ∧ M.axis w = a ∧ M.stroke u = M.stroke w ∧
        (∀ k, M.axis k = a → k = b ∨ k = u ∨ k = w) ∧ x = pair u u ∧ y = pair u b := by
    intro u w ub wb uw au aw xu
    have only : ∀ k, k ≠ u → x k = false := by
      intro k ku
      cases xk : x k
      · rfl
      · have kb : k ≠ b := fun e => by
          rw [e, c.out] at xk
          exact absurd xk (by decide)
        exact ((ok _ _ c.ly).2 u b k ub (Ne.symm ku) kb.symm
          ((c.rest u ub).trans xu) c.isIn ((c.rest k kb).trans xk)).elim
    refine ⟨u, w, ub, wb, uw, au, aw, ?_, ?_, ?_, ?_⟩
    · have s1 := c.lone q ok ub au
      have s2 := c.lone q ok wb aw
      have s3 := short u
      have s4 := short w
      have s5 := short b
      omega
    · intro k ak
      by_cases kb : k = b
      · exact Or.inl kb
      by_cases ku : k = u
      · exact Or.inr (Or.inl ku)
      by_cases kw : k = w
      · exact Or.inr (Or.inr kw)
      have d1 := differ k u kb ub ku ak au
      have d2 := differ k w kb wb kw ak aw
      have d3 := differ u w ub wb uw au aw
      cases h1 : x k <;> cases h2 : x u <;> cases h3 : x w <;> simp [h1, h2, h3] at d1 d2 d3
    · funext k
      by_cases ku : k = u
      · rw [pair_in (Or.inl ku), ku, xu]
      · rw [pair_out ku ku, only k ku]
    · funext k
      by_cases kb : k = b
      · rw [pair_in (Or.inr kb), kb, c.isIn]
      · rw [c.rest k kb]
        by_cases ku : k = u
        · rw [pair_in (Or.inl ku), ku, xu]
        · rw [pair_out ku kb, only k ku]
  have two : ∃ u w, u ≠ b ∧ w ≠ b ∧ u ≠ w ∧ M.axis u = a ∧ M.axis w = a := by
    obtain ⟨i, j, k, hij, hik, hjk, ai, aj, ak⟩ := three
    by_cases h1 : i = b
    · exact ⟨j, k, fun e => hij (h1.trans e.symm), fun e => hik (h1.trans e.symm), hjk, aj, ak⟩
    by_cases h2 : j = b
    · exact ⟨i, k, h1, fun e => hjk (h2.trans e.symm), hik, ai, ak⟩
    · exact ⟨i, j, h1, h2, hij, ai, aj⟩
  obtain ⟨u, w, ub, wb, uw, au, aw⟩ := two
  cases xu : x u
  · cases xw : x w
    · exact absurd (xu.trans xw.symm) (differ u w ub wb uw au aw)
    · exact go w u wb ub uw.symm aw au xw
  · exact go u w ub wb uw au aw xu

/-- A step that moves at most one plate keeps the height of the key along a crowded axis, unless
the plate carries the key. -/
theorem step_level (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {a : Axis} (three : Crowded M a)
    {x y : V → Bool} {h g : Place} (lx : M.Legal x h) (ly : M.Legal y g) (s : Together M x h y g)
    (near : y = x ∨ ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j)
    (no : ∀ i, ¬ Climb M a x h y g i) (no' : ∀ i, ¬ Climb M a y g x h i) :
    g.along a = h.along a ∧ (g.flat a = h.flat a ∨ Near (h.flat a) (g.flat a)) := by
  obtain ⟨i, j, k, hij, hik, hjk, ai, aj, ak⟩ := three
  obtain ⟨b, t, ht, e | e, move⟩ := s
  · rw [e]
    exact ⟨rfl, Or.inl rfl⟩
  by_cases hb : b = a
  · subst hb
    exfalso
    rcases near with rfl | ⟨n, hn, rest⟩
    · exact no_slide q ok short ht e lx ly hij hik hjk ai aj ak
    · have mv := (move n).resolve_left hn
      have nz : M.stroke n ≠ 0 := by have := short n; omega
      cases hx : x n <;> cases hy : y n
      · exact hn (by rw [hx, hy])
      · rw [hx, hy] at mv
        obtain ⟨e1, e2⟩ := slide_inj nz mv
        exact no n ⟨lx, ly, e1, hx, hy, rest, by rw [e1, e2]; exact e⟩
      · rw [hx, hy] at mv
        have back : Place.slide ⟨0, 0, 0⟩ (M.axis n) (M.stroke n) = Place.slide ⟨0, 0, 0⟩ b (-t) := by
          have mv' : (⟨0, 0, 0⟩ : Place) =
              (Place.slide ⟨0, 0, 0⟩ (M.axis n) (M.stroke n)).slide b t := mv
          have := slide_slide (Place.slide ⟨0, 0, 0⟩ (M.axis n) (M.stroke n)) b t
          rw [← mv'] at this
          exact this.symm
        obtain ⟨e1, e2⟩ := slide_inj nz back
        exact no' n ⟨ly, lx, e1, hy, hx, fun j hj => (rest j hj).symm, by rw [e1, e2, e, slide_slide]⟩
      · exact hn (by rw [hx, hy])
  · rw [e]
    exact ⟨(slide_flat h ht hb).1, Or.inr (slide_flat h ht hb).2⟩

/-- In one position the key keeps its height along a crowded axis. -/
theorem same_height (same : SamePuzzle OneOrTwo M S)
    (group : ∀ x h y g, S x h y g → Together M x h y g) (q : M.Quiet)
    (ok : ∀ x h, M.Legal x h → OneOrTwo x) (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    {a : Axis} (three : Crowded M a) {x : V → Bool} {h g : Place} (lh : M.Legal x h)
    (lg : M.Legal x g) : g.along a = h.along a := by
  have keep : ∀ u v, u.along a = h.along a → M.Legal x u → M.Legal x v → S x u x v →
      v.along a = h.along a := fun u v t lu lv s =>
    (step_level q ok short three lu lv (group _ _ _ _ s) (Or.inl rfl)
      (fun i c => absurd (c.out.symm.trans c.isIn) (by decide))
      (fun i c => absurd (c.out.symm.trans c.isIn) (by decide))).1.trans t
  have P := (same.solutions 0 x h x g lh lg).2 (.stay (ok _ _ lh))
  exact ((split (T := fun u => u.along a = h.along a) rfl keep P).1 rfl).2

/-- Two neighbouring positions have the same height if no plate carries the key between them. -/
theorem next_height (same : SamePuzzle OneOrTwo M S)
    (group : ∀ x h y g, S x h y g → Together M x h y g) (q : M.Quiet)
    (ok : ∀ x h, M.Legal x h → OneOrTwo x) (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    {a : Axis} (three : Crowded M a) {i j : V} (hij : i ≠ j)
    (no : ∀ h g, ¬ Climb M a (pair i i) h (pair i j) g j) {h g : Place}
    (lh : M.Legal (pair i i) h) (lg : M.Legal (pair i j) g) : g.along a = h.along a := by
  obtain ⟨u, v, lu, _, s, lv⟩ := push same (pair_ok i i) (pair_ok i j) (one_more hij)
    (T := fun _ => True) lh trivial fun _ _ _ _ _ _ => trivial
  have up : ∀ k, pair i i k = false → pair i j k = true → k = j := by
    intro k h1 h2
    by_cases c : k = j
    · exact c
    · by_cases c' : k = i
      · rw [pair_in (Or.inl c')] at h1
        exact absurd h1 (by decide)
      · rw [pair_out c' c] at h2
        exact absurd h2 (by decide)
  have level := (step_level q ok short three lu lv (group _ _ _ _ s) (Or.inr (one_more hij))
    (fun k c => no _ _ (up k c.out c.isIn ▸ c)) (fun k c => by
      have h1 := c.out
      have h2 := c.isIn
      by_cases c' : k = i
      · rw [pair_in (Or.inl c')] at h1
        exact absurd h1 (by decide)
      · rw [pair_out c' c'] at h2
        exact absurd h2 (by decide))).1
  rw [same_height same group q ok short three lv lg, level,
    same_height same group q ok short three lh lu]

omit [DecidableEq V] in
theorem pair_swap [DecidableEq V] (i j : V) : pair i j = pair j i := by
  funext k
  simp only [pair, Or.comm]

/-- **No plate carries the key along a crowded axis.** Otherwise a round of six positions in which
nothing else can carry the key would end at another height. -/
theorem no_climb (same : SamePuzzle OneOrTwo M S)
    (group : ∀ x h y g, S x h y g → Together M x h y g) (q : M.Quiet)
    (ok : ∀ x h, M.Legal x h → OneOrTwo x) (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    (fourth : ∀ i j k : V, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k) {a : Axis} (three : Crowded M a)
    {x y : V → Bool} {h g : Place} {b : V} (c : Climb M a x h y g b) : False := by
  obtain ⟨u, w, ub, _, uw, au, aw, suw, all, ex, ey⟩ := c.shape q ok short three
  obtain ⟨j, jb, ju, jw⟩ := fourth b u w
  have aj : M.axis j ≠ a := fun e => by
    rcases all j e with e | e | e
    · exact jb e
    · exact ju e
    · exact jw e
  -- Plate `j` is on another axis, and plate `u` moves like plate `w`.
  have no1 : ∀ i h g, ¬ Climb M a (pair i i) h (pair i j) g j := fun i h g c => aj c.ax
  have no2 : ∀ k h g, k ≠ j → ¬ Climb M a (pair j j) h (pair j k) g k := by
    intro k h g _ c
    obtain ⟨u', w', _, _, _, au', _, _, _, ex', _⟩ := c.shape q ok short three
    have : pair u' u' j = true := by rw [← ex', pair_in (Or.inl rfl)]
    have e : j = u' := by
      by_cases e : j = u'
      · exact e
      · rw [pair_out e e] at this
        exact absurd this (by decide)
    exact aj (e ▸ au')
  have no3 : ∀ h g, ¬ Climb M a (pair b b) h (pair b u) g u := fun h g c =>
    c.lone q ok uw.symm aw suw.symm
  have spot : ∀ i k, ∃ h, M.Legal (pair i k) h := fun i k => (same.positions _).1 (pair_ok i k)
  have H : ∀ {i k : V}, i ≠ k → (∀ h g, ¬ Climb M a (pair i i) h (pair i k) g k) →
      ∀ {h g}, M.Legal (pair i i) h → M.Legal (pair i k) g → g.along a = h.along a :=
    fun hik no _ _ lh lg => next_height same group q ok short three hik no lh lg
  have lx : M.Legal (pair u u) h := ex ▸ c.lx
  have ly : M.Legal (pair b u) g := by
    rw [pair_swap]
    exact ey ▸ c.ly
  obtain ⟨h1, l1⟩ := spot u j
  obtain ⟨h2, l2⟩ := spot j j
  obtain ⟨h3, l3⟩ := spot b j
  obtain ⟨h4, l4⟩ := spot b b
  have e1 := H ju.symm (no1 u) lx l1
  have e2 := H ju (no2 u · · ju.symm) l2 (pair_swap u j ▸ l1)
  have e3 := H jb (no2 b · · jb.symm) l2 (pair_swap b j ▸ l3)
  have e4 := H jb.symm (no1 b) l4 l3
  have e5 := H ub.symm no3 l4 ly
  have e : g.along a = h.along a := by omega
  have s := short b
  rw [c.carry, c.ax] at e
  cases a <;> simp only [Place.slide, Place.along] at e <;> omega

end Five

/-! ### The theorem -/

theorem fourth_plate {n : Nat} (hn : 4 ≤ n) (i j k : Fin n) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_cases h0 : 0 ≠ i.val ∧ 0 ≠ j.val ∧ 0 ≠ k.val
  · exact ⟨⟨0, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
  by_cases h1 : 1 ≠ i.val ∧ 1 ≠ j.val ∧ 1 ≠ k.val
  · exact ⟨⟨1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
  by_cases h2 : 2 ≠ i.val ∧ 2 ≠ j.val ∧ 2 ≠ k.val
  · exact ⟨⟨2, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
  · exact ⟨⟨3, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩

theorem two_members {W : Type} {l : List W} (nd : l.Nodup) (h : 2 ≤ l.length) :
    ∃ i j, i ∈ l ∧ j ∈ l ∧ i ≠ j := by
  match l, nd, h with
  | i :: j :: l, nd, _ =>
    exact ⟨i, j, by simp, by simp, fun e => (List.nodup_cons.1 nd).1 (by rw [e]; simp)⟩

/-- **From five plates on one loose key is not enough.** Take five or more plates of any shapes.
Each slides by one cell along an axis of its own. Add one loose key of any shape. Then the box is
not the puzzle in which one or two pieces are pushed in. It does not matter whether parts move one
at a time or in groups. -/
theorem five_or_more {n : Nat} (hn : 5 ≤ n) (M : Machine (Fin n))
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) (S : Step (Fin n))
    (group : ∀ x h y g, S x h y g → Together M x h y g) : ¬ SamePuzzle OneOrTwo M S := by
  intro same
  have ok : ∀ x h, M.Legal x h → OneOrTwo x := fun x h l => (same.positions x).2 ⟨h, l⟩
  have q : M.Quiet :=
    Machine.quiet (fun x hx => (same.positions x).1 hx) (third_plate (by omega))
  by_cases crowd : ∃ a, Crowded M a
  · obtain ⟨a, three⟩ := crowd
    exact five_plates same q a (fun i => ⟨i.val, by omega⟩)
      (fun i j e h => e (Fin.ext (by have := congrArg Fin.val h; exact this)))
      fun x h y g lx ly s near => step_level q ok short three lx ly (group _ _ _ _ s)
        (near.imp id fun ⟨n, hn, rest⟩ => ⟨_, hn, rest⟩)
        (fun _ c => no_climb same group q ok short (fourth_plate (by omega)) three c)
        (fun _ c => no_climb same group q ok short (fourth_plate (by omega)) three c)
  · let l : List (Fin n) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
    have nd : l.Nodup := by simp [l]
    have sum := axis_count M.axis l
    have len : l.length = 5 := rfl
    have few : ∀ a : Axis, (l.filter fun i => decide (M.axis i = a)).length ≤ 2 := by
      intro a
      apply Classical.byContradiction
      intro many
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := three_members
        (l := l.filter fun i => decide (M.axis i = a)) (nd.filter _) (by omega)
      simp only [List.mem_filter, decide_eq_true_eq] at hi hj hk
      exact crowd ⟨a, i, j, k, hij, hik, hjk, hi.2, hj.2, hk.2⟩
    have two : ∀ a : Axis, 2 ≤ (l.filter fun i => decide (M.axis i = a)).length →
        ∃ i j, i ≠ j ∧ M.axis i = a ∧ M.axis j = a := by
      intro a h
      obtain ⟨i, j, hi, hj, hij⟩ := two_members (nd.filter _) h
      simp only [List.mem_filter, decide_eq_true_eq] at hi hj
      exact ⟨i, j, hij, hi.2, hj.2⟩
    have one : ∀ a : Axis, 1 ≤ (l.filter fun i => decide (M.axis i = a)).length →
        ∃ i, M.axis i = a := by
      intro a h
      obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos h
      simp only [List.mem_filter, decide_eq_true_eq] at hi
      exact ⟨i, hi.2⟩
    have go : ∀ a b c : Axis, a ≠ b → a ≠ c → b ≠ c →
        2 ≤ (l.filter fun i => decide (M.axis i = a)).length →
        2 ≤ (l.filter fun i => decide (M.axis i = b)).length →
        1 ≤ (l.filter fun i => decide (M.axis i = c)).length → False := by
      intro a b c hab hac hbc ha hb hc
      obtain ⟨i, i', hi, ai, ai'⟩ := two a ha
      obtain ⟨j, j', hj, aj, aj'⟩ := two b hb
      obtain ⟨w, aw⟩ := one c hc
      exact spread (w := w) same group q short hi hj (ai'.trans ai.symm) (aj'.trans aj.symm)
        (by rw [ai, aj]; exact hab) (by rw [ai, aw]; exact hac) (by rw [aj, aw]; exact hbc)
    have fx := few .x
    have fy := few .y
    have fz := few .z
    by_cases hz : (l.filter fun i => decide (M.axis i = .z)).length = 1
    · exact go .x .y .z (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    by_cases hy : (l.filter fun i => decide (M.axis i = .y)).length = 1
    · exact go .x .z .y (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    · exact go .y .z .x (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)

end OneKeySmall

#print axioms OneKeySmall.five_or_more
