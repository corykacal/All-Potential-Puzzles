-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Hinged parts add no puzzle, and levers alone make no maze.

Prepend `Motion.lean`.

Think of bars, plates and other rigid parts that are joined by hinges. The mechanism has infinitely
many states, one for each choice of angles. This file proves the two steps that put it into the
theory of sliding blocks.

What is proved:

* `small_of_pieces`. Suppose the states fall into finitely many pieces such that the player can go
  from each state of a piece to each other one while nothing changes that is seen. Then the
  mechanism plays like one with finitely many states. Its states are the pieces. If every step can
  be reversed, then the finite one has this property too. For hinged parts such pieces exist,
  because the places of hinged parts are described by finitely many polynomial equations and
  inequalities, and such a set has finitely many connected pieces. This last fact is cited and not
  proved here.
* `straight` and `straight_clean`. Put a straight bar with slots across plates that slide side by
  side. It ties their travel by a linear equation, and a stop makes it a linear inequality. Take any
  list of such rules. If two settings of the plates obey them, then all plates can move from one to
  the other at once, in a straight line, and no third setting shows up on the way.
* `every_set`. Linear rules with stops can allow any chosen set of settings. Each forbidden setting
  costs one rule.

So linear rules, as levers with straight guides give them, allow every set of settings. But all
settings they allow are neighbors when all plates may move at once, each at its own speed. There is
no dead end and no detour. A maze needs parts that block each other.

What was known. Kapovich and Millson (https://arxiv.org/abs/math/9803150) and King
(https://arxiv.org/abs/math/9811138) show that hinged bars can have any shape of position space that
polynomials can describe. That a set described by linear inequalities has no holes or bays is school
geometry. `OneLever.lean` says what one lever adds to sliding blocks.

What is not covered. The plates move by fractions `t / m` of their way here, and no real numbers
are used. Bars that lie on top of each other, thickness and force are not treated. Hinges without
straight guides are not linear, and the second part says nothing about them.
-/

namespace HingedParts
open Motion

variable {P V : Type}

/-! ### Finitely many pieces -/

/-- The mechanism whose states are the pieces. -/
noncomputable def pieces {F : Type} (M : Mech P) (piece : M.State → F) : Mech P where
  State := {f // ∃ s, piece s = f}
  step f g := ∃ s t, piece s = f.1 ∧ piece t = g.1 ∧ M.step s t
  look f := M.look f.2.choose

open Classical in
/-- **Finitely many pieces are finitely many states.** If the states of `M` fall into finitely many
pieces, and inside each piece the player can go everywhere without a visible change, then `M` plays
like the finite mechanism of its pieces. If all steps of `M` can be reversed, this holds for the
finite one too. -/
theorem small_of_pieces {F : Type} [l : Listed F] (M : Mech P) (piece : M.State → F)
    (inside : ∀ s t, piece s = piece t → M.Play s 0 t) :
    M.Small ∧ Alike M (pieces M piece) ∧ (M.Fair → (pieces M piece).Fair) := by
  have look : ∀ (s : M.State) (f : (pieces M piece).State), piece s = f.1 →
      (pieces M piece).look f = M.look s := by
    rintro s ⟨f, h⟩ e
    exact (inside s h.choose (e.trans h.choose_spec.symm)).same rfl
  have alike : Alike M (pieces M piece) := by
    refine ⟨fun s f => piece s = f.1, Match.of_steps (fun {s f} => look s f) ?_ ?_,
      fun s => ⟨⟨_, s, rfl⟩, rfl⟩, fun ⟨f, s, e⟩ => ⟨s, e⟩⟩
    · intro s f s' r h
      let f' : (pieces M piece).State := ⟨piece s', s', rfl⟩
      have st : (pieces M piece).step f f' := ⟨s, s', r, rfl, h⟩
      have a := look s f r
      have b := look s' f' rfl
      obtain ⟨k, p, c⟩ := Mech.Play.one st
      rw [a, b] at c
      refine ⟨k, f', p, rfl, fun e => ?_, fun e => ?_⟩
      · rcases c with c | c
        · exact c.1
        · exact absurd e c.2
      · rcases c with c | c
        · exact absurd c.2 e
        · exact c.1
    · rintro s f f' r ⟨u, u', hu, hu', h⟩
      have go := inside s u (r.trans hu.symm)
      obtain ⟨k, p, c⟩ := Mech.Play.one h
      have a := look u f hu
      have b := look u' f' hu'
      have q := go.trans p
      rw [Nat.zero_add] at q
      refine ⟨k, u', q, hu', fun e => ?_, fun e => ?_⟩
      · rw [a, b] at e
        rcases c with c | c
        · exact c.1
        · exact absurd e c.2
      · rw [a, b] at e
        rcases c with c | c
        · exact absurd c.2 e
        · exact c.1
  refine ⟨⟨_, ⟨⟨?_, ?_⟩⟩, alike⟩, alike, ?_⟩
  · exact l.all.filterMap fun f => if h : ∃ s, piece s = f then some ⟨f, h⟩ else none
  · rintro ⟨f, h⟩
    exact List.mem_filterMap.2 ⟨f, l.complete f, by simp [h]⟩
  · rintro fair f g ⟨s, t, a, b, h⟩
    exact ⟨t, s, b, a, fair _ _ h⟩

/-! ### Levers with straight guides -/

/-- A weighted sum of the travels of the plates. -/
def sum (w x : V → Int) : List V → Int
  | [] => 0
  | v :: l => w v * x v + sum w x l

/-- A rule for the plates of the list `all`. The weighted sum is at most `most`. A tie is two rules,
one with all signs changed. -/
structure Rule (V : Type) where
  weight : V → Int
  most : Int

def num (b : Bool) : Int := if b then 1 else 0

/-- The plates stand at `x v / m` of their way, and the rule holds. -/
def Rule.Holds (r : Rule V) (all : List V) (m : Int) (x : V → Int) : Prop :=
  sum r.weight x all ≤ m * r.most

/-- Every plate has gone the part `t / m` of its way from the setting `a` to the setting `b`. -/
def along (a b : V → Bool) (m t : Int) (v : V) : Int := (m - t) * num (a v) + t * num (b v)

theorem sum_along (w : V → Int) (a b : V → Bool) (m t : Int) : ∀ l : List V,
    sum w (along a b m t) l =
      (m - t) * sum w (fun v => num (a v)) l + t * sum w (fun v => num (b v)) l
  | [] => by simp [sum]
  | v :: l => by
    have swap : ∀ p q r : Int, p * (q * r) = q * (p * r) := fun p q r => by
      rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
    simp only [sum, sum_along w a b m t l, along, Int.mul_add]
    rw [swap (w v), swap (w v)]
    omega

/-- **One straight push leads from every allowed setting to every other one.** -/
theorem straight (rules : List (Rule V)) (all : List V) (a b : V → Bool)
    (ha : ∀ r ∈ rules, r.Holds all 1 fun v => num (a v))
    (hb : ∀ r ∈ rules, r.Holds all 1 fun v => num (b v)) (m t : Int) (h0 : 0 ≤ t) (h1 : t ≤ m) :
    (∀ r ∈ rules, r.Holds all m (along a b m t)) ∧
      ∀ v, 0 ≤ along a b m t v ∧ along a b m t v ≤ m := by
  constructor
  · intro r hr
    have x := ha r hr
    have y := hb r hr
    unfold Rule.Holds at x y ⊢
    rw [Int.one_mul] at x y
    rw [sum_along]
    have p := Int.mul_le_mul_of_nonneg_left x (show 0 ≤ m - t by omega)
    have q := Int.mul_le_mul_of_nonneg_left y h0
    have e : (m - t) * r.most + t * r.most = m * r.most := by
      rw [← Int.add_mul]; congr 1; omega
    omega
  · intro v
    unfold along num
    cases a v <;> cases b v <;> simp <;> omega

/-- **No third setting shows up on the way.** -/
theorem straight_clean (a b c : V → Bool) (m t : Int) (h0 : 0 < t) (h1 : t < m)
    (h : ∀ v, along a b m t v = m * num (c v)) : a = c ∧ b = c := by
  have key : ∀ v, a v = c v ∧ b v = c v := by
    intro v
    have k := h v
    revert k
    unfold along num
    cases a v <;> cases b v <;> cases c v <;> simp <;> omega
  exact ⟨funext fun v => (key v).1, funext fun v => (key v).2⟩

/-- The rule that forbids only the setting `c`. -/
def but (all : List V) (c : V → Bool) : Rule V where
  weight v := if c v then 1 else -1
  most := sum (fun v => if c v then 1 else -1) (fun v => num (c v)) all - 1

theorem sum_le (c x : V → Bool) : ∀ l : List V,
    sum (fun v => if c v then 1 else -1) (fun v => num (x v)) l ≤
      sum (fun v => if c v then 1 else -1) (fun v => num (c v)) l ∧
    ((∃ v ∈ l, x v ≠ c v) → sum (fun v => if c v then 1 else -1) (fun v => num (x v)) l <
      sum (fun v => if c v then 1 else -1) (fun v => num (c v)) l)
  | [] => by simp [sum]
  | v :: l => by
    obtain ⟨h1, h2⟩ := sum_le c x l
    have one : (if c v then (1 : Int) else -1) * num (x v) ≤
        (if c v then (1 : Int) else -1) * num (c v) ∧
        (x v ≠ c v → (if c v then (1 : Int) else -1) * num (x v) <
          (if c v then (1 : Int) else -1) * num (c v)) := by
      unfold num
      cases c v <;> cases x v <;> simp
    simp only [sum]
    refine ⟨by omega, ?_⟩
    rintro ⟨u, hu, ne⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · have := one.2 ne; omega
    · have := h2 ⟨u, hu, ne⟩; omega

/-- **Linear rules can allow any set of settings.** The list `bad` names the forbidden ones. Each
of them costs one rule. -/
theorem every_set [l : Listed V] (bad : List (V → Bool)) (x : V → Bool) :
    (∀ r ∈ bad.map (but l.all), r.Holds l.all 1 fun v => num (x v)) ↔ ¬ x ∈ bad := by
  have one : ∀ c, (but l.all c).Holds l.all 1 (fun v => num (x v)) ↔ x ≠ c := by
    intro c
    obtain ⟨h1, h2⟩ := sum_le c x l.all
    unfold Rule.Holds but
    simp only
    constructor
    · rintro h rfl; omega
    · intro ne
      have : ∃ v ∈ (l.all : List V), x v ≠ c v := Classical.byContradiction fun n =>
        ne (funext fun v => Classical.byContradiction fun k => n ⟨v, l.complete v, k⟩)
      have := h2 this
      omega
  constructor
  · intro h m
    exact (one x).1 (h _ (List.mem_map_of_mem _ m)) rfl
  · intro h r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact (one c).2 fun e => h (e ▸ hc)

end HingedParts

#print axioms HingedParts.small_of_pieces
#print axioms HingedParts.straight
#print axioms HingedParts.straight_clean
#print axioms HingedParts.every_set
