-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

/-! ### A knob as a mechanism -/

/-- What can come up. At the start the knob is at `0` and the parts rest in a pose from `start`.
Then the knob is turned one notch at a time between its two stops, and after every notch the parts
snap until all rest. -/
inductive Snaps.Comes (S : Snaps V) (low top : Int) (start : Pose V → Prop) : Int → Pose V → Prop
  | begin {s} : start s → low ≤ 0 → 0 ≤ top → S.Still 0 s → S.Comes low top start 0 s
  | notch {h g s t} : S.Comes low top start h s → (g = h + 1 ∨ g = h - 1) → low ≤ g → g ≤ top →
      S.Run g s t → S.Still g t → S.Comes low top start g t

/-- **Snapping parts under one knob as a mechanism.** The player turns the knob notch by notch and
sees the parts through `see`. -/
def Snaps.mech (S : Snaps V) (low top : Int) (start : Pose V → Prop) (see : Pose V → P) :
    Mech P where
  State := { x : Int × Pose V // S.Comes low top start x.1 x.2 }
  step a b := (b.1.1 = a.1.1 + 1 ∨ b.1.1 = a.1.1 - 1) ∧ low ≤ b.1.1 ∧ b.1.1 ≤ top ∧
    S.Run b.1.1 a.1.2 b.1.2 ∧ S.Still b.1.1 b.1.2
  look a := see a.1.2

/-! ### Parts joined by springs -/

/-- The sum of `f` over a list. -/
def total (f : V → Int) : List V → Int
  | [] => 0
  | i :: l => f i + total f l

/-- **Two-place snapping parts joined in pairs by springs.** The knob pushes every part with the
same strength, up if `arm i` is true and down if not. A part `j` that is up pushes `i` with the
force `bond i j`, and `i` pushes back with the same force. The part `i` snaps up when the force on
it reaches `hi i` and snaps down when the force has dropped to `lo i`. -/
structure Springs (V : Type) where
  parts : List V
  once : parts.Nodup
  complete : ∀ i, i ∈ parts
  arm : V → Bool
  bond : V → V → Int
  back : ∀ i j, bond i j = bond j i
  free : ∀ i, bond i i = 0
  lo : V → Int
  hi : V → Int
  gap : ∀ i, lo i < hi i

/-- The push of the knob at height `h` on parts of the kind `b`. -/
def push (b : Bool) (h : Int) : Int := if b then h else -h

/-- The force on the part `i`. -/
def Springs.force (S : Springs V) (h : Int) (s : Pose V) (i : V) : Int :=
  push (S.arm i) h + total (fun j => if s j = true then S.bond i j else 0) S.parts

/-- Parts on springs are snapping parts. -/
def Springs.snaps (S : Springs V) : Snaps V :=
  ⟨fun h s i => S.hi i ≤ S.force h s i, fun h s i => S.force h s i ≤ S.lo i⟩

theorem total_none {f : V → Int} : ∀ {l : List V}, (∀ j, j ∈ l → f j = 0) → total f l = 0
  | [], _ => rfl
  | i :: l, h => by
    rw [total, h i (List.mem_cons_self _ _), total_none fun j m => h j (List.mem_cons_of_mem _ m)]
    rfl

theorem total_one {f : V → Int} {x : V} : ∀ {l : List V}, l.Nodup → x ∈ l →
    (∀ j, j ≠ x → f j = 0) → total f l = f x
  | i :: l, nd, m, h => by
    have ⟨ni, nd⟩ := List.pairwise_cons.1 nd
    by_cases e : i = x
    · subst e
      rw [total, total_none fun j m => h j (fun e => ni j m e.symm)]; omega
    · rw [total, h i e, total_one nd ((List.mem_cons.1 m).resolve_left fun y => e y.symm) h]; omega

theorem total_add {f g : V → Int} : ∀ l : List V,
    total (fun i => f i + g i) l = total f l + total g l
  | [] => rfl
  | i :: l => by simp only [total, total_add l]; omega

open Classical in
/-- Only the parts `x` and `y` are up. -/
noncomputable def two (x y : V) : Pose V := fun i => decide (i = x ∨ i = y)

theorem two_iff {x y i : V} : two x y i = true ↔ i = x ∨ i = y := by simp [two]
theorem two_not {x y i : V} : two x y i = false ↔ i ≠ x ∧ i ≠ y := by simp [two, not_or]

theorem force_one (S : Springs V) (h : Int) (x i : V) :
    S.force h (two x x) i = push (S.arm i) h + S.bond i x := by
  have : total (fun j => if two x x j = true then S.bond i j else 0) S.parts = S.bond i x := by
    rw [total_one S.once (S.complete x)]
    · simp [two]
    · intro j ne; simp [two, ne]
  rw [Springs.force, this]

theorem force_two (S : Springs V) (h : Int) {x y : V} (ne : x ≠ y) (i : V) :
    S.force h (two x y) i = push (S.arm i) h + (S.bond i x + S.bond i y) := by
  have : (fun j => if two x y j = true then S.bond i j else 0) =
      fun j => (if two x x j = true then S.bond i j else 0) +
        (if two y y j = true then S.bond i j else 0) := by
    funext j
    by_cases a : j = x <;> by_cases b : j = y
    · exact absurd (a.symm.trans b) ne
    · simp [two, a, ne]
    · simp [two, b, ne.symm]
    · simp [two, a, b]
  have sum : ∀ x, total (fun j => if two x x j = true then S.bond i j else 0) S.parts =
      S.bond i x := by
    intro x
    rw [total_one S.once (S.complete x)]
    · simp [two]
    · intro j ne; simp [two, ne]
  rw [Springs.force, this, total_add, sum, sum]

/-! ### A plan with two commands -/

/-- A plan for the knob. Every place has at most one next place for turning up (`true`) and one for
turning down (`false`). Nobody can turn up for ever or down for ever, and this is what `rank` says.
The `side` of a place tells by which command it is entered. -/
structure Plan (X : Type) where
  places : List X
  once : places.Nodup
  complete : ∀ x, x ∈ places
  next : Bool → X → Option X
  side : X → Bool
  enter : ∀ {t x y}, next t x = some y → side y = t
  rank : Bool → X → Nat
  less : ∀ {t x y}, next t x = some y → rank t y < rank t x
  most : Nat
  bound : ∀ t x, rank t x ≤ most

/-- The plan as a mechanism. -/
def Plan.mech (N : Plan X) (see : X → P) : Mech P := ⟨X, fun x y => ∃ t, N.next t x = some y, see⟩

namespace Plan
variable (N : Plan X)

/-- The parts. A place has one part, and it has a go-between for each of the two commands. -/
abbrev Part (X : Type) := X ⊕ (X × Bool)

def g : Int := N.most + 1
def R : Int := 10 * ((N.most + 1) * (N.most + 1)) + 10
/-- The push that makes the go-between of `x` for the command `t` snap. -/
def trip (t : Bool) (x : X) : Int := N.R - N.rank t x
def high (x : X) : Int := 2 * N.g * N.rank (N.side x) x - 3 * N.R
def hi : Part X → Int
  | .inl x => N.high x
  | .inr (x, t) => match N.next t x with
    | none => 0
    | some y => N.high y + N.g
def lo : Part X → Int
  | .inl x => N.high x - 1
  | .inr (x, t) => match N.next t x with
    | none => -1
    | some y => N.high y

open Classical in
/-- The spring between the part of `z` and the go-between of `x` for the command `t`. -/
noncomputable def link (z x : X) (t : Bool) : Int :=
  match N.next t x with
  | none => - (20 * N.R)
  | some y => if z = x then N.high y + N.g - N.trip t x
    else if z = y then N.high y - N.trip t x else - (20 * N.R)

open Classical in
noncomputable def bond : Part X → Part X → Int
  | .inl z, .inr (x, t) => N.link z x t
  | .inr (x, t), .inl z => N.link z x t
  | .inl x, .inl z => if x = z then 0 else - (20 * N.R)
  | .inr r, .inr q => if r = q then 0 else - (20 * N.R)

theorem gpos : 0 < N.g := by unfold g; omega
theorem Rbig : 10 * (N.g * N.g) + 10 = N.R := by unfold R g; simp

theorem high_le (x : X) : N.high x ≤ 2 * (N.g * N.g) - 3 * N.R := by
  unfold high
  have a : (N.rank (N.side x) x : Int) ≤ N.g := by
    have := N.bound (N.side x) x; unfold g; omega
  have := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ 2 * N.g by have := N.gpos; omega)
  rw [Int.mul_assoc 2 N.g N.g] at this
  omega

theorem high_ge (x : X) : - 3 * N.R ≤ N.high x := by
  unfold high
  have := Int.mul_nonneg (show 0 ≤ 2 * N.g by have := N.gpos; omega)
    (show (0:Int) ≤ N.rank (N.side x) x by omega)
  omega

/-- Along one command the thresholds go down by `2 * g` at least. -/
theorem high_less {t : Bool} {x y : X} (e : N.next t x = some y) (sx : N.side x = t) :
    N.high y + 2 * N.g ≤ N.high x := by
  unfold high
  rw [N.enter e, sx]
  have : (N.rank t y : Int) + 1 ≤ N.rank t x := by have := N.less e; omega
  have := Int.mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * N.g by have := N.gpos; omega)
  rw [Int.mul_add] at this
  omega

theorem trip_bounds (t : Bool) (x : X) : N.R - N.g < N.trip t x ∧ N.trip t x ≤ N.R := by
  have := N.bound t x
  unfold trip g; omega

theorem square : N.g ≤ N.g * N.g := by
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ N.g by have := N.gpos; omega)
    (show 0 ≤ N.g by have := N.gpos; omega)
  omega

end Plan

theorem nodup_map {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  refine List.pairwise_map.2 (h.imp fun ne e => ne (inj _ _ e))

/-- The parts of a plan in one list. -/
def Plan.list (N : Plan X) : List (Plan.Part X) :=
  N.places.map .inl ++ (N.places.map (fun x => .inr (x, true)) ++
    N.places.map (fun x => .inr (x, false)))

theorem Plan.list_length (N : Plan X) : N.list.length = 3 * N.places.length := by
  simp [Plan.list]; omega

/-- **The springs that play a plan.** -/
noncomputable def Plan.springs (N : Plan X) : Springs (Plan.Part X) where
  parts := N.list
  once := by
    refine List.pairwise_append.2 ⟨nodup_map (fun a b e => by injection e) N.once,
      List.pairwise_append.2 ⟨nodup_map (fun a b e => by injection e with e; injection e) N.once,
        nodup_map (fun a b e => by injection e with e; injection e) N.once, ?_⟩, ?_⟩
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      injection e with e; injection e with _ e; cases e
    · intro a ha b hb e
      simp only [List.mem_map, List.mem_append] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      rcases hb with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> cases e
  complete := by
    intro i
    rcases i with x | ⟨x, t⟩
    · simp [Plan.list, N.complete]
    · cases t <;> simp [Plan.list, N.complete]
  arm
    | .inl x => N.side x
    | .inr (_, t) => t
  bond := N.bond
  back := by
    intro i j
    rcases i with x | ⟨x, t⟩ <;> rcases j with y | ⟨y, t'⟩
    · by_cases c : x = y
      · rw [c]
      · simp only [Plan.bond, if_neg c, if_neg fun e : y = x => c e.symm]
    · rfl
    · rfl
    · by_cases c : (x, t) = (y, t')
      · rw [c]
      · simp only [Plan.bond, if_neg c, if_neg fun e : (y, t') = (x, t) => c e.symm]
  free := by
    intro i
    rcases i with x | ⟨x, t⟩ <;> simp [Plan.bond]
  lo := N.lo
  hi := N.hi
  gap := by
    intro i
    rcases i with x | ⟨x, t⟩
    · show N.high x - 1 < N.high x; omega
    · show N.lo (.inr (x, t)) < N.hi (.inr (x, t))
      have := N.gpos
      simp only [Plan.lo, Plan.hi]
      split <;> omega
end OneKnob
