import PlatesOnRods

/-!
WORK IN PROGRESS. Unfinished. The lock is proved for every list of short rules, for a goal that fixes
some or all of the visible pieces. Not yet proved here: the start with every slider pushed in, and
the step from lists of rules to every finite puzzle. The next step is to turn and reorder the rules
so that the start setting becomes the one with every slider in.

# Every finite puzzle can be the lock of a box

Import `PlatesOnRods.lean`. That file turns every list of short rules into a closed box of loose solid
blocks with one flat plate for each piece. Here the box gets one more part, a bolt. The bolt is a
comb. Its bar lies outside the block and is the handle. Each tooth goes through a slot in the wall
and fills a notch in the edge of one plate. The notch has a head behind a narrow neck. So the tooth
can leave only if the plate has moved away from it. There is one tooth for every plate that the goal
fixes, in the layer where this plate stands while it is wrong.

What is proved so far:

* `lock_opens`. Take any list of short rules, any legal start and any goal that fixes some of the
  visible pieces. The fewest visible slides after which the bolt can move is the length of the
  shortest solution. So is the fewest visible slides after which the whole bolt is outside the block.
  Groups of parts may slide at once. So the bolt can move exactly when the puzzle can be solved.
  `lock_setting` is the same for a goal that is one setting of all visible pieces.
* `nothing_leaves`. As long as the goal has not been shown, the bolt is at rest in its first place and
  the other parts stand as in the box without the bolt. So nothing leaves the box before the goal.
* `out_of_solved`. Any solution can be played one slide after the other while the bolt is in. Then the
  bolt can be pulled out to any distance without moving another part.
* `without`. Leave out the bolt, and every play of the lock is a play of the old box, wherever the
  bolt is. `within` is the converse while the bolt is in.
* `hold_fits`. While the bolt is in, it touches nothing. So the other parts have all their old
  places. `kept` says that the slots and notches give them no new place, wherever the bolt is.
* `comb_step`. From its first place a bolt with a tooth can only start outwards. `comb_blocked` says
  that it cannot start while one of its plates is wrong. `comb_far` says that the whole bolt is
  outside the block after three steps.
-/

namespace PuzzleLock

open PlatesOnRods

variable {V H I P : Type}

/-! ### The shapes -/

/-- The three cubes cut from every plate at its far edge. A head one cube wide and two cubes high
lies behind a neck one cube high. -/
def notch (M : Nat) (x z : Int) : Prop :=
  (x = 8 * M - 1 ∧ (z = 1 ∨ z = 2)) ∨ (x = 8 * M ∧ z = 1)

/-- Plate `i` with its notch. -/
def cut (D : Plan) (i : Int) : Solid := fun x y z => D.plate i x y z ∧ ¬ notch D.rods x z

/-- The block from which the box is made. -/
def Block (D : Plan) : Solid := Inside (low D.plates D.rods) (high D.plates D.rods)

/-- The slots in the outer wall. There is one slot for every layer in `T`. -/
def slot (D : Plan) (T : Int → Prop) : Solid := fun x y z =>
  x = 8 * D.rods + 1 ∧ T y ∧ (z = 1 ∨ z = 2)

/-- The free room. It is the old hollow, the slots and everything outside the block. -/
def room (D : Plan) (T : Int → Prop) : Solid := fun x y z =>
  D.hollow x y z ∨ slot D T x y z ∨ ¬ Block D x y z

/-- The bolt is a comb. Its bar lies outside the block and is the handle. It has one tooth for
every layer in `T`. A tooth fills its slot and the notch of a plate that stands in this layer. -/
def comb (D : Plan) (T : Int → Prop) : Solid := fun x y z =>
  (x = 8 * D.rods + 2 ∧ 0 ≤ y ∧ y ≤ 3 * D.plates ∧ z = 1) ∨
  (T y ∧ (notch D.rods x z ∨ (x = 8 * D.rods + 1 ∧ (z = 1 ∨ z = 2))))

/-- Every tooth lies in a layer of a chamber. -/
def InLayers (D : Plan) (T : Int → Prop) : Prop :=
  ∀ y, T y → 0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0

/-- The goal fixes some pieces. The setting `s` meets it. -/
def Shows (G : Rule I) (s : I → Bool) : Prop := ∀ l, l ∈ G → s l.1 = l.2

/-- The layers in which a plate stands while it is wrong for the goal `G`. -/
def wrong (code : I → Nat) (G : Rule I) (y : Int) : Prop :=
  ∃ l, l ∈ G ∧ y = 3 * code l.1 + (if l.2 then 1 else 2)

/-- The box of `PlatesOnRods.lean` with one more part. The part `none` is the bolt. -/
def lock (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (G : Rule (V ⊕ H)) : Box V where
  Part := Option ((V ⊕ H) ⊕ Fin F.length)
  hollow := room (plan code N F) (wrong code G)
  shape p := match p with
    | none => comb (plan code N F) (wrong code G)
    | some (.inl i) => cut (plan code N F) (code i)
    | some (.inr r) => (plan code N F).rod (r.val : Int)
  shown v := some (.inl (.inl v))

/-- The bolt lies at `d` and the other parts lie as in `c`. -/
def hold (d : Place) (c : P → Place) : Option P → Place
  | none => d
  | some p => c p

/-! ### Where the other parts can be -/

/-- The two places differ by at most one cube along every axis. -/
def Close (d e : Place) : Prop :=
  d.1 - 1 ≤ e.1 ∧ e.1 ≤ d.1 + 1 ∧ d.2.1 - 1 ≤ e.2.1 ∧ e.2.1 ≤ d.2.1 + 1 ∧
    d.2.2 - 1 ≤ e.2.2 ∧ e.2.2 ≤ d.2.2 + 1

/-- A plate one step away from a place in its chamber is in its chamber or does not fit. Two
corner cubes show this. They are not in the notch and they are too far from the slots. -/
theorem cut_home (D : Plan) (T : Int → Prop) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (s : Int)
    (hs : s = 0 ∨ s = 1) (d : Place) (close : Close (0, s, 0) d)
    (h : ∀ x y z, Covers (cut D i) d x y z → room D T x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  simp only [Close] at close
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, by simp only [notch]; omega⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, by simp only [notch]; omega⟩
  have inner : ∀ {x y z : Int}, room D T x y z → ¬ slot D T x y z → Block D x y z →
      D.hollow x y z := fun h s b => h.resolve_right fun k => k.elim s fun n => n b
  have a := inner a (by simp only [slot]; omega)
    (by simp only [Block, Inside, low, high]; omega)
  have b := inner b (by simp only [slot]; omega)
    (by simp only [Block, Inside, low, high]; omega)
  simp only [Plan.hollow, Plan.window] at a b ⊢
  omega

/-- A rod one step away from a place in its window is in its window or does not fit. -/
theorem rod_home (D : Plan) (sound : D.Sound) (T : Int → Prop) (r : Int) (r0 : 0 ≤ r)
    (rM : r < D.rods) (p q : Int) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (d : Place)
    (close : Close (p, 0, q) d) (h : ∀ x y z, Covers (D.rod r) d x y z → room D T x y z) :
    (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧ ¬ D.spoiled r := by
  refine rod_place D r r0 rM d fun x y z hc => ?_
  have k := h x y z hc
  obtain ⟨dx, dy, dz⟩ := d
  simp only [Close] at close
  obtain ⟨hz, hc⟩ := hc
  simp only at hz hc
  have range : 8 * r - 1 ≤ x ∧ x ≤ 8 * D.rods ∧ -1 - D.rods ≤ y ∧
      y ≤ 3 * D.plates + D.rods + 1 := by
    rcases hc with hc | hc | ⟨arm, hc⟩ | ⟨-, hc⟩
    · omega
    · omega
    · have := sound.layer _ _ arm
      omega
    · omega
  refine k.resolve_right fun k => k.elim (fun s => ?_) fun n => n ?_
  · have := s.1
    omega
  · simp only [Block, Inside, low, high]
    omega

/-- A cube that a rod shares with a whole plate is not in the notch. -/
theorem cut_rod (D : Plan) (r : Int) (rM : r < D.rods) (good : ¬ D.spoiled r) (p q : Int)
    (hp : p = 0 ∨ p = 1) (i s x y z : Int) (h : Covers (D.rod r) (p, 0, q) x y z)
    (g : Covers (D.plate i) (0, s, 0) x y z) : Covers (cut D i) (0, s, 0) x y z := by
  have := rod_cube D r good p q hp x y z h
  refine ⟨g, ?_⟩
  simp only [notch]
  omega

/-! ### Where the bolt can be -/

/-- Pulled out by any number of steps, the bolt stays in the free room. -/
theorem comb_room (D : Plan) (T : Int → Prop) (layers : InLayers D T) (n : Nat) (x y z : Int)
    (h : Covers (comb D T) (n, 0, 0) x y z) : room D T x y z := by
  rcases h with ⟨hx, -, -, -⟩ | ⟨ht, h⟩
  · simp only at hx
    refine .inr (.inr fun b => ?_)
    simp only [Block, Inside, low, high] at b
    omega
  · simp only [Int.sub_zero] at ht h
    have l := layers y ht
    simp only [notch] at h
    by_cases in_ : x ≤ 8 * D.rods
    · refine .inl (.inl ?_)
      omega
    · by_cases at_ : x = 8 * D.rods + 1
      · exact .inr (.inl ⟨at_, ht, by omega⟩)
      · refine .inr (.inr fun b => ?_)
        simp only [Block, Inside, low, high] at b
        omega

/-- After three steps the whole bolt is outside the block. -/
theorem comb_far (D : Plan) (T : Int → Prop) (n : Nat) (far : 3 ≤ n) (x y z : Int)
    (h : Covers (comb D T) (n, 0, 0) x y z) : ¬ Block D x y z := by
  simp only [Block, Inside, low, high]
  rcases h with ⟨hx, -, -, -⟩ | ⟨-, h⟩
  · simp only at hx
    omega
  · simp only [notch] at h
    omega

/-- The bolt never touches a rod. -/
theorem comb_rod (D : Plan) (T : Int → Prop) (r : Int) (rM : r < D.rods) (good : ¬ D.spoiled r)
    (p q : Int) (hp : p = 0 ∨ p = 1) (n : Nat) (x y z : Int)
    (h : Covers (comb D T) (n, 0, 0) x y z) (g : Covers (D.rod r) (p, 0, q) x y z) : False := by
  have := rod_cube D r good p q hp x y z g
  rcases h with ⟨hx, -, -, -⟩ | ⟨-, h⟩
  · simp only at hx
    omega
  · simp only [notch] at h
    omega

/-- In its first place the bolt touches no plate. Later it touches no plate that stands in a layer
without a tooth. -/
theorem comb_cut (D : Plan) (T : Int → Prop) (i s : Int) (n : Nat)
    (free : n = 0 ∨ ¬ T (3 * i + 1 + s)) (x y z : Int) (h : Covers (comb D T) (n, 0, 0) x y z)
    (g : Covers (cut D i) (0, s, 0) x y z) : False := by
  obtain ⟨⟨hy, -, hx, -⟩, uncut⟩ := g
  simp only [Int.sub_zero] at hy hx uncut
  rcases h with ⟨hx', -, -, -⟩ | ⟨ht, h⟩
  · simp only at hx'
    omega
  · simp only [Int.sub_zero] at ht h
    rcases free with rfl | free
    · simp only [notch] at h uncut
      omega
    · exact free (by rw [show 3 * i + 1 + s = y by omega]; exact ht)

/-- The bolt cannot start while a plate stands in the layer of a tooth. -/
theorem comb_blocked (D : Plan) (T : Int → Prop) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates)
    (s : Int) (ht : T (3 * i + 1 + s)) :
    ∃ x y z, Covers (comb D T) (1, 0, 0) x y z ∧ Covers (cut D i) (0, s, 0) x y z := by
  refine ⟨8 * D.rods, 3 * i + 1 + s, 2, .inr ⟨by simpa using ht, .inl (.inl ⟨rfl, .inr rfl⟩)⟩,
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, .inr (.inl (by simp only; omega))⟩, ?_⟩
  simp only [notch]
  omega

/-- In the outer wall only the slots are free. -/
theorem room_edge (D : Plan) (T : Int → Prop) {x y z : Int} (h : room D T x y z)
    (hx : x = 8 * D.rods + 1) (y0 : 0 ≤ y) (yN : y ≤ 3 * D.plates) (z0 : 0 ≤ z) (z3 : z ≤ 3) :
    T y ∧ (z = 1 ∨ z = 2) := by
  rcases h with h | h | h
  · have := hollow_closed D h
    omega
  · exact h.2
  · refine absurd ?_ h
    simp only [Block, Inside, low, high]
    omega

/-- **From its first place a bolt with a tooth can only start outwards.** -/
theorem comb_step (D : Plan) (T : Int → Prop) (layers : InLayers D T) {y : Int} (ht : T y)
    (d : Place) (near : Near (0, 0, 0) d)
    (h : ∀ x y z, Covers (comb D T) d x y z → room D T x y z) : d = (1, 0, 0) := by
  obtain ⟨dx, dy, dz⟩ := d
  have bar := h (8 * D.rods + 2 + dx) (0 + dy) (1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have plug : ∀ y z, T y → z = 1 ∨ z = 2 →
      room D T (8 * D.rods + 1 + dx) (y + dy) (z + dz) := by
    intro y z ht hz
    refine h _ _ _ (.inr ⟨?_, .inr ⟨by simp only; omega, by simp only; omega⟩⟩)
    simp only [Int.add_sub_cancel]
    exact ht
  have l := layers y ht
  simp only [Near] at near
  rcases near with ⟨hx | hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · subst hy hz
    rw [hx]
    rfl
  · exfalso
    have := (room_edge D T bar (by omega) (by omega) (by omega) (by omega) (by omega)).1
    have := layers _ this
    omega
  · exfalso
    have next : ∀ y, T y → T (y + dy) := by
      intro y ht
      have l := layers y ht
      exact (room_edge D T (plug y 1 ht (.inl rfl)) (by omega) (by omega) (by omega) (by omega)
        (by omega)).1
    have one := next _ ht
    have two := next _ one
    have l1 := layers _ one
    have l2 := layers _ two
    omega
  · exfalso
    have low := (room_edge D T (plug y 1 ht (.inl rfl)) (by omega) (by omega) (by omega)
      (by omega) (by omega)).2
    have high := (room_edge D T (plug y 2 ht (.inr rfl)) (by omega) (by omega) (by omega)
      (by omega) (by omega)).2
    omega

/-! ### The goal and the teeth -/

theorem wrong_layers {code : I → Nat} {N : Nat} (lt : ∀ i, code i < N) (F : List (Rule I))
    (G : Rule I) : InLayers (plan code N F) (wrong code G) := by
  rintro y ⟨l, -, hy⟩
  have := lt l.1
  simp only [plan]
  split at hy <;> omega

/-- While the goal is shown, no plate stands in the layer of a tooth. -/
theorem shows_free {code : I → Nat} (inj : ∀ i j, code i = code j → i = j) {G : Rule I}
    {s : I → Bool} (ok : Shows G s) (j : I) : ¬ wrong code G (3 * code j + 1 + bit (s j)) := by
  rintro ⟨l, hl, e⟩
  obtain ⟨c, ne⟩ := (layer_iff _ _ _ _).mp e
  have same := inj _ _ c
  exact ne (by rw [same]; exact (ok l hl).symm)

/-- A plate that is wrong for the goal stands in the layer of a tooth. -/
theorem wrong_of {code : I → Nat} {G : Rule I} {s : I → Bool} {l : I × Bool} (hl : l ∈ G)
    (ne : s l.1 ≠ l.2) : wrong code G (3 * code l.1 + 1 + bit (s l.1)) :=
  ⟨l, hl, (layer_iff _ _ _ _).mpr ⟨rfl, fun e => ne e.symm⟩⟩

section fits

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
  {G : Rule (V ⊕ H)}

include inj lt small

/-- If the other parts fit into the old box, then the bolt can lie in its first place. If they
also show the goal, then the bolt can lie at every distance on its way out. -/
theorem hold_fits {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (n : Nat) (free : n = 0 ∨ Shows G s) :
    (lock code N F G).Fits (hold (n, 0, 0) (place s w)) := by
  have old := (fits_iff inj lt small (place s w)).mpr ⟨s, w, rfl, ok⟩
  have good : ∀ r : Fin F.length, ¬ (plan code N F).spoiled r.val := fun r empty =>
    (ok r).1 (nth_get F r ▸ empty)
  have bolt : ∀ (p : (V ⊕ H) ⊕ Fin F.length) (x y z : Int),
      Covers (comb (plan code N F) (wrong code G)) (n, 0, 0) x y z →
      Covers ((lock code N F G).shape (some p)) (place s w p) x y z → False := by
    intro p x y z h g
    cases p with
    | inl i =>
      exact comb_cut (plan code N F) _ (code i) _ n (free.imp_right fun ok => shows_free inj ok i)
        x y z h g
    | inr r =>
      exact comb_rod (plan code N F) _ r.val (Int.ofNat_lt.mpr r.isLt) (good r) _ _ (bit_or _) n
        x y z h g
  constructor
  · intro p x y z h
    cases p with
    | none => exact comb_room (plan code N F) _ (wrong_layers lt F G) n x y z h
    | some p =>
      cases p with
      | inl i => exact .inl (old.inside (.inl i) x y z h.1)
      | inr r => exact .inl (old.inside (.inr r) x y z h)
  · intro p q ne x y z h g
    cases p with
    | none =>
      cases q with
      | none => exact ne rfl
      | some q => exact bolt q x y z h g
    | some p =>
      cases q with
      | none => exact bolt p x y z g h
      | some q =>
        refine old.apart p q (fun e => ne (congrArg some e)) x y z ?_ ?_
        · cases p with
          | inl i => exact h.1
          | inr r => exact h
        · cases q with
          | inl i => exact g.1
          | inr r => exact g

/-- **The bolt gives the other parts no new place.** Take parts that fit into the old box and move
each by at most one cube. If they fit into the box with the bolt, wherever the bolt is, then they
fit into the old box. -/
theorem kept {a : (build code N F).Part → Place} (fa : (build code N F).Fits a)
    {b : (lock code N F G).Part → Place} (close : ∀ p, Close (a p) (b (some p)))
    (fb : (lock code N F G).Fits b) : (build code N F).Fits fun p => b (some p) := by
  have sound := plan_sound lt small
  obtain ⟨s, w, rfl, -⟩ := (fits_iff inj lt small a).mp fa
  have hp : ∀ i, (b (some (.inl i))).1 = 0 ∧
      ((b (some (.inl i))).2.1 = 0 ∨ (b (some (.inl i))).2.1 = 1) ∧
      (b (some (.inl i))).2.2 = 0 := fun i =>
    cut_home (plan code N F) _ (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _ (bit_or _) _
      (close (.inl i)) (fb.inside (some (.inl i)))
  have hr : ∀ r : Fin F.length, ((b (some (.inr r))).1 = 0 ∨ (b (some (.inr r))).1 = 1) ∧
      (b (some (.inr r))).2.1 = 0 ∧
      ((b (some (.inr r))).2.2 = 0 ∨ (b (some (.inr r))).2.2 = 1) ∧
      ¬ (plan code N F).spoiled r.val := fun r =>
    rod_home (plan code N F) sound _ r.val (by omega) (Int.ofNat_lt.mpr r.isLt) _ _ (bit_or _)
      (bit_or _) _ (close (.inr r)) (fb.inside (some (.inr r)))
  have ep : ∀ i, b (some (.inl i)) = (0, (b (some (.inl i))).2.1, 0) := fun i =>
    Prod.ext (hp i).1 (Prod.ext rfl (hp i).2.2)
  have er : ∀ r, b (some (.inr r)) = ((b (some (.inr r))).1, 0, (b (some (.inr r))).2.2) :=
    fun r => Prod.ext rfl (Prod.ext (hr r).2.1 rfl)
  have free : ∀ (r : Fin F.length) (i : V ⊕ H) (x y z : Int),
      Covers ((plan code N F).rod r.val) (b (some (.inr r))) x y z →
      Covers ((plan code N F).plate (code i)) (b (some (.inl i))) x y z → False := by
    intro r i x y z h g
    refine fb.apart (some (.inr r)) (some (.inl i)) (fun e => Sum.noConfusion (Option.some.inj e))
      x y z h ?_
    rw [er r] at h
    rw [ep i] at g
    show Covers (cut (plan code N F) (code i)) (b (some (.inl i))) x y z
    rw [ep i]
    exact cut_rod (plan code N F) r.val (Int.ofNat_lt.mpr r.isLt) (hr r).2.2.2 _ _ (hr r).1 _ _
      x y z h g
  constructor
  · intro p x y z h
    cases p with
    | inl i =>
      have h : Covers ((plan code N F).plate (code i)) (b (some (.inl i))) x y z := h
      rw [ep i] at h
      exact plate_fits (plan code N F) (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _
        (hp i).2.1 x y z h
    | inr r =>
      have h : Covers ((plan code N F).rod r.val) (b (some (.inr r))) x y z := h
      rw [er r] at h
      exact rod_fits (plan code N F) sound r.val (by omega) (Int.ofNat_lt.mpr r.isLt)
        (hr r).2.2.2 _ _ (hr r).1 (hr r).2.2.1 x y z h
  · intro p q ne x y z h g
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        have h : Covers ((plan code N F).plate (code i)) (b (some (.inl i))) x y z := h
        have g : Covers ((plan code N F).plate (code j)) (b (some (.inl j))) x y z := g
        rw [ep i] at h
        rw [ep j] at g
        exact plates_apart (plan code N F) (code i) (code j)
          (fun e => ne (congrArg Sum.inl (inj _ _ (Int.ofNat.inj e)))) _ _
          (hp i).2.1 (hp j).2.1 x y z h g
      | inr r => exact free r i x y z g h
    | inr r =>
      cases q with
      | inl j => exact free r j x y z h g
      | inr t =>
        have h : Covers ((plan code N F).rod r.val) (b (some (.inr r))) x y z := h
        have g : Covers ((plan code N F).rod t.val) (b (some (.inr t))) x y z := g
        rw [er r] at h
        rw [er t] at g
        exact rods_apart (plan code N F) r.val t.val
          (fun e => ne (congrArg Sum.inr (Fin.ext (Int.ofNat.inj e)))) _ _ _ _
          (hr r).1 (hr t).1 (hr r).2.2.2 (hr t).2.2.2 x y z h g

/-- Every arrangement of the old box can be kept while the bolt is in. -/
theorem rest_fits {c : (V ⊕ H) ⊕ Fin F.length → Place} (fc : (build code N F).Fits c) :
    (lock code N F G).Fits (hold (0, 0, 0) c) := by
  obtain ⟨s, w, rfl, ok⟩ := (fits_iff inj lt small c).mp fc
  exact hold_fits inj lt small ok 0 (.inl rfl)

/-! ### Playing with the bolt in the box -/

omit inj lt small in
theorem push_close {S : P → Prop} {a b : P → Place} (h : Push S a b) (p : P) :
    Close (a p) (b p) := by
  obtain ⟨d, near, go, rest⟩ := h
  by_cases hp : S p
  · rw [go p hp]
    simp only [Close, Near] at near ⊢
    omega
  · rw [rest p hp]
    simp only [Close]
    omega

omit inj lt small in
theorem finish {B : Box V} {a b : B.Part → Place} {k : Nat} (p : B.Pushes a k b) : B.Fits b := by
  cases p <;> assumption

/-- **Leave out the bolt, and every play of the lock is a play of the old box.** Groups of parts may
slide at once, and the bolt may be anywhere. So no plate and no rod can ever leave the box. -/
theorem without {a b : (lock code N F G).Part → Place} {k : Nat}
    (fa : (build code N F).Fits fun p => a (some p)) (p : (lock code N F G).Pushes a k b) :
    (build code N F).Pushes (fun p => a (some p)) k fun p => b (some p) := by
  induction p with
  | stay _ => exact .stay fa
  | push S _ go count ok ih =>
    refine .push (fun p => S (some p)) ih ?_ count
      (kept inj lt small (finish ih) (fun p => push_close go (some p)) ok)
    obtain ⟨d, near, go, rest⟩ := go
    exact ⟨d, near, fun p hp => go (some p) hp, fun p hp => rest (some p) hp⟩

omit inj lt small in
theorem hold_slide {d : Place} {a b : P → Place} {p : P} (h : Slide p a b) :
    Slide (some p) (hold d a) (hold d b) := by
  refine ⟨h.1, fun q ne => ?_⟩
  cases q with
  | none => rfl
  | some q => exact h.2 q fun e => ne (congrArg some e)

/-- **The bolt is never in the way.** Every play of the old box can be played while the bolt is
in. -/
theorem within {a b : (V ⊕ H) ⊕ Fin F.length → Place} {k : Nat}
    (p : (build code N F).Play a k b) :
    (lock code N F G).Play (hold (0, 0, 0) a) k (hold (0, 0, 0) b) := by
  induction p with
  | stay h => exact .stay (rest_fits inj lt small h)
  | hidden _ other move ok ih =>
    exact .hidden ih (fun v e => other v (Option.some.inj e)) (hold_slide move)
      (rest_fits inj lt small ok)
  | visible _ move ok ih => exact .visible ih (hold_slide move) (rest_fits inj lt small ok)

omit inj small in
/-- **The bolt leaves its first place only while the goal is shown.** -/
theorem bolt_step {s t : V ⊕ H → Bool} {w u : Fin F.length → Bool × Bool} {d : Place}
    {S : (lock code N F G).Part → Prop}
    (go : Push S (hold (0, 0, 0) (place s w)) (hold d (place t u)))
    (ok : (lock code N F G).Fits (hold d (place t u))) (moved : d ≠ (0, 0, 0)) : Shows G s := by
  intro l hl
  obtain ⟨e, near, go, rest⟩ := go
  have inS : S none := Classical.byContradiction fun no => moved (rest none no)
  have de : d = e := by
    have : d = (0 + e.1, 0 + e.2.1, 0 + e.2.2) := go none inS
    rw [this, Int.zero_add, Int.zero_add, Int.zero_add]
  subst de
  have out : d = (1, 0, 0) :=
    comb_step (plan code N F) _ (wrong_layers lt F G) ⟨l, hl, rfl⟩ d near (ok.inside none)
  subst out
  have same : t l.1 = s l.1 := by
    by_cases hp : S (some (.inl l.1))
    · have := congrArg (fun d : Place => d.1) (go (some (.inl l.1)) hp)
      exact absurd (show (0 : Int) = 0 + 1 from this) (by omega)
    · have := congrArg (fun d : Place => d.2.1) (rest (some (.inl l.1)) hp)
      exact bit_inj this
  refine Classical.byContradiction fun ne => ?_
  rw [← same] at ne
  obtain ⟨x, y, z, h, g⟩ := comb_blocked (plan code N F) (wrong code G) (code l.1) (by omega)
    (Int.ofNat_lt.mpr (lt l.1)) _ (wrong_of hl ne)
  exact ok.apart none (some (.inl l.1)) (fun e => Option.noConfusion e) x y z h g

/-- While the goal is shown, the bolt can be pulled out by any number of steps. No other part moves
and no visible slide is used. -/
theorem bolt_out {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (goal : Shows G s) (n : Nat) :
    (lock code N F G).Play (hold (0, 0, 0) (place s w)) 0 (hold (n, 0, 0) (place s w)) := by
  induction n with
  | zero => exact .stay (hold_fits inj lt small ok 0 (.inl rfl))
  | succ n ih =>
    refine .hidden (p := none) ih (fun v e => Option.noConfusion e) ⟨?_, fun q ne => ?_⟩
      (hold_fits inj lt small ok (n + 1) (.inr goal))
    · exact .inl ⟨.inl (by simp only [hold]; omega), rfl, rfl⟩
    · cases q with
      | none => exact absurd rfl ne
      | some q => rfl

end fits

/-! ### The lock opens exactly when the puzzle is solved -/

/-- The smallest number of the kind `Q` is `k`. -/
def Fewest (Q : Nat → Prop) (k : Nat) : Prop := Q k ∧ ∀ j, Q j → k ≤ j

/-- Two kinds of numbers have the same smallest member if each member of one has a member of the
other that is at most as large. -/
theorem fewest_same {Q R : Nat → Prop} (there : ∀ k, Q k → ∃ j, j ≤ k ∧ R j)
    (back : ∀ k, R k → ∃ j, j ≤ k ∧ Q j) (k : Nat) : Fewest Q k ↔ Fewest R k := by
  have one : ∀ {Q R : Nat → Prop}, (∀ k, Q k → ∃ j, j ≤ k ∧ R j) →
      (∀ k, R k → ∃ j, j ≤ k ∧ Q j) → Fewest Q k → Fewest R k := by
    intro Q R there back ⟨hk, least⟩
    obtain ⟨j, jk, hj⟩ := there k hk
    obtain ⟨i, ij, hi⟩ := back j hj
    have := least i hi
    have e : j = k := by omega
    subst e
    refine ⟨hj, fun m hm => ?_⟩
    obtain ⟨n, nm, hn⟩ := back m hm
    exact Nat.le_trans (least n hn) nm
  exact ⟨one there back, one back there⟩

/-- The whole bolt is outside the block. -/
def Away (D : Plan) (T : Int → Prop) (d : Place) : Prop :=
  ∀ x y z, Covers (comb D T) d x y z → ¬ Block D x y z

/-- A rule on visible pieces as a rule on all pieces. -/
def seen (H : Type) (G : Rule V) : Rule (V ⊕ H) := G.map fun l => (.inl l.1, l.2)

theorem shows_seen {G : Rule V} {x : V → Bool} {h : H → Bool} :
    Shows (seen H G) (join x h) ↔ Shows G x := by
  constructor
  · intro all l hl
    exact all _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  · intro all l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact all m hm

section opens

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
  {G : Rule (V ⊕ H)}

include inj lt small

omit inj small in
/-- In its first place the bolt is not outside the block, because its teeth are in the wall. -/
theorem away_moved {l : (V ⊕ H) × Bool} (hl : l ∈ G) :
    ¬ Away (plan code N F) (wrong code G) (0, 0, 0) := by
  intro away
  have := lt l.1
  refine away (8 * F.length + 1) (3 * code l.1 + (if l.2 then 1 else 2)) 1 ?_ ?_
  · show comb _ _ (8 * F.length + 1 - 0) (_ - 0) (1 - 0)
    rw [Int.sub_zero, Int.sub_zero, Int.sub_zero]
    exact .inr ⟨⟨l, hl, rfl⟩, .inr ⟨rfl, .inl rfl⟩⟩
  · show Inside (low N F.length) (high N F.length) _ _ _
    simp only [Inside, low, high]
    split <;> omega

/-- **Before the bolt leaves its first place, the other parts have shown the goal.** -/
theorem before_bolt {c : (V ⊕ H) ⊕ Fin F.length → Place} (fc : (build code N F).Fits c)
    {b : (lock code N F G).Part → Place} {k : Nat}
    (p : (lock code N F G).Pushes (hold (0, 0, 0) c) k b) :
    b none = (0, 0, 0) ∨ ∃ j s w, j ≤ k ∧ (build code N F).Pushes c j (place s w) ∧ Shows G s := by
  induction p with
  | stay _ => exact .inl rfl
  | @push k m b d S before go count ok ih =>
    rcases ih with rest | ⟨j, s, w, le, q, goal⟩
    · by_cases still : d none = (0, 0, 0)
      · exact .inl still
      · have old := without inj lt small (a := hold (0, 0, 0) c) fc before
        obtain ⟨s, w, hb, _⟩ := (fits_iff inj lt small _).mp (finish old)
        have new := without inj lt small (a := hold (0, 0, 0) c) fc (.push S before go count ok)
        obtain ⟨t, u, hd, _⟩ := (fits_iff inj lt small _).mp (finish new)
        have eb : b = hold (0, 0, 0) (place s w) := by
          funext p
          cases p with
          | none => exact rest
          | some p => exact congrFun hb p
        have ed : d = hold (d none) (place t u) := by
          funext p
          cases p with
          | none => rfl
          | some p => exact congrFun hd p
        rw [eb, ed] at go
        rw [ed] at ok
        refine .inr ⟨k, s, w, Nat.le_add_right k m, ?_, bolt_step lt go ok still⟩
        rw [← hb]
        exact old
    · exact .inr ⟨j, s, w, Nat.le_trans le (Nat.le_add_right k m), q, goal⟩

/-- **Nothing leaves before the goal.** As long as the goal has not been shown, the bolt is at rest
in its first place and the other parts stand as in the box without the bolt. -/
theorem nothing_leaves {c : (V ⊕ H) ⊕ Fin F.length → Place} (fc : (build code N F).Fits c)
    {b : (lock code N F G).Part → Place} {k : Nat}
    (p : (lock code N F G).Pushes (hold (0, 0, 0) c) k b)
    (never : ∀ j s w, j ≤ k → (build code N F).Pushes c j (place s w) → ¬ Shows G s) :
    b none = (0, 0, 0) ∧ (build code N F).Fits fun p => b (some p) := by
  refine ⟨(before_bolt inj lt small fc p).resolve_right ?_, 
    finish (without inj lt small (a := hold (0, 0, 0) c) fc p)⟩
  rintro ⟨j, s, w, le, q, goal⟩
  exact never j s w le q goal

/-- **Who moves the bolt has solved the puzzle.** Groups of parts may slide at once. -/
theorem solved_of_moved [Listed H] {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F))
    {G : Rule V} {x : V → Bool} {h : H → Bool} {w : Fin F.length → Bool × Bool}
    (start : Seated F (join x h) w) {b : (lock code N F (seen H G)).Part → Place} {k : Nat}
    (p : (lock code N F (seen H G)).Pushes (hold (0, 0, 0) (place (join x h) w)) k b)
    (moved : b none ≠ (0, 0, 0)) : ∃ j, j ≤ k ∧ ∃ y, Route R x j y ∧ Shows G y := by
  have fc : (build code N F).Fits (place (join x h) w) :=
    (fits_iff inj lt small _).mpr ⟨_, _, rfl, start⟩
  rcases before_bolt inj lt small fc p with rest | ⟨j, s, u, le, q, goal⟩
  · exact absurd rest moved
  · obtain ⟨y, g, v, e, r⟩ := play_rules inj lt small
      ((build_single inj lt small Listed.all Listed.complete _ _ _).mp q) rfl
    have hs := place_pieces e
    subst hs
    exact ⟨j, le, y, (same.solutions j x h y g (seated_meets start) r.finish).mp r,
      shows_seen.mp goal⟩

/-- **Who has solved the puzzle can pull the bolt out.** The bolt goes to any distance. The plates
move as often as the solution says, one after the other. -/
theorem out_of_solved {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F))
    {G : Rule V} {x : V → Bool} {h : H → Bool} {w : Fin F.length → Bool × Bool}
    (start : Seated F (join x h) w) {y : V → Bool} {k : Nat} (r : Route R x k y)
    (goal : Shows G y) : ∃ g u, Seated F (join y g) u ∧ ∀ n : Nat,
      (lock code N F (seen H G)).Play (hold (0, 0, 0) (place (join x h) w)) k
        (hold (n, 0, 0) (place (join y g) u)) := by
  have legal : R y := by cases r <;> assumption
  obtain ⟨g, ok⟩ := (same.positions y).mp legal
  obtain ⟨u, seat⟩ := meets_seated small ok
  refine ⟨g, u, seat, fun n => ?_⟩
  exact (within inj lt small (rules_play inj lt small
    ((same.solutions k x h y g (seated_meets start) ok).mpr r) start seat)).trans
    (bolt_out inj lt small seat (shows_seen.mpr goal) n)

end opens

/-- From the arrangement `a` a play with exactly `k` visible slides moves the bolt from its first
place. Groups of parts may slide at once. Then every shown plate that moves is counted. -/
def Moved (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (G : Rule (V ⊕ H))
    (a : Option ((V ⊕ H) ⊕ Fin F.length) → Place) (k : Nat) : Prop :=
  ∃ b : (lock code N F G).Part → Place, (lock code N F G).Pushes a k b ∧ b none ≠ (0, 0, 0)

/-- From the arrangement `a` a play with exactly `k` visible slides takes the whole bolt out of the
block. -/
def Out (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (G : Rule (V ⊕ H))
    (a : Option ((V ⊕ H) ⊕ Fin F.length) → Place) (k : Nat) : Prop :=
  ∃ b : (lock code N F G).Part → Place,
    (lock code N F G).Pushes a k b ∧ Away (plan code N F) (wrong code G) (b none)

/-- A solution with exactly `k` moves from `x` to a position that shows the goal. -/
def Solved (R : (V → Bool) → Prop) (G : Rule V) (x : V → Bool) (k : Nat) : Prop :=
  ∃ y, Route R x k y ∧ Shows G y

section opens

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)

include inj lt small

/-- **The bolt is the lock of the puzzle.** The goal `G` fixes some of the visible pieces. The
fewest visible slides after which the bolt can move is the length of the shortest solution. So is
the fewest visible slides after which the whole bolt is outside the block. In particular, the bolt
can move exactly when the puzzle can be solved from the start. -/
theorem lock_opens [Listed H] {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F))
    {G : Rule V} {x : V → Bool} {h : H → Bool} {w : Fin F.length → Bool × Bool}
    (start : Seated F (join x h) w) :
    (∀ k, Fewest (Moved code N F (seen H G) (hold (0, 0, 0) (place (join x h) w))) k ↔
      Fewest (Solved R G x) k) ∧
    (∀ k, Fewest (Out code N F (seen H G) (hold (0, 0, 0) (place (join x h) w))) k ↔
      Fewest (Solved R G x) k) ∧
    ((∃ k, Moved code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k) ↔
      ∃ k, Solved R G x k) ∧
    ((∃ k, Out code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k) ↔
      ∃ k, Solved R G x k) := by
  have pushed := fun {a b k} (p : (lock code N F (seen H G)).Play a k b) =>
    play_pushes (fun _ _ e => Sum.inl.inj (Sum.inl.inj (Option.some.inj e))) p
  have moved : ∀ k, Moved code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k →
      ∃ j, j ≤ k ∧ Solved R G x j := by
    rintro k ⟨b, p, ne⟩
    exact solved_of_moved inj lt small same start p ne
  have out : ∀ k, Out code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k →
      ∃ j, j ≤ k ∧ Solved R G x j := by
    rintro k ⟨b, p, away⟩
    cases G with
    | nil =>
      have legal : R x := (same.positions x).mpr ⟨h, seated_meets start⟩
      exact ⟨0, Nat.zero_le k, x, .stay legal, fun l hl => absurd hl (List.not_mem_nil l)⟩
    | cons l G =>
      refine solved_of_moved inj lt small same start p fun rest => ?_
      rw [rest] at away
      exact away_moved lt (l := (.inl l.1, l.2)) (List.mem_cons_self _ _) away
  have solved : ∀ k, Solved R G x k →
      Moved code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k ∧
      Out code N F (seen H G) (hold (0, 0, 0) (place (join x h) w)) k := by
    rintro k ⟨y, r, goal⟩
    obtain ⟨g, u, _, go⟩ := out_of_solved inj lt small same start r goal
    refine ⟨⟨_, pushed (go 1), fun e => ?_⟩, _, pushed (go 3), ?_⟩
    · exact absurd (show (1 : Int) = 0 from congrArg (fun d : Place => d.1) e) (by omega)
    · intro x y z h
      exact comb_far (plan code N F) _ 3 (Nat.le_refl 3) x y z h
  refine ⟨fun k => fewest_same moved (fun k h => ⟨k, Nat.le_refl k, (solved k h).1⟩) k,
    fun k => fewest_same out (fun k h => ⟨k, Nat.le_refl k, (solved k h).2⟩) k, ?_, ?_⟩
  · exact ⟨fun ⟨k, h⟩ => let ⟨j, _, h⟩ := moved k h; ⟨j, h⟩, fun ⟨k, h⟩ => ⟨k, (solved k h).1⟩⟩
  · exact ⟨fun ⟨k, h⟩ => let ⟨j, _, h⟩ := out k h; ⟨j, h⟩, fun ⟨k, h⟩ => ⟨k, (solved k h).2⟩⟩

end opens

/-- The goal that fixes every piece. Only the setting `z` shows it. -/
def setting [Listed I] (z : I → Bool) : Rule I := Listed.all.map fun i => (i, z i)

theorem shows_setting [Listed I] {z y : I → Bool} : Shows (setting z) y ↔ y = z := by
  constructor
  · intro all
    funext i
    exact all _ (List.mem_map.mpr ⟨i, Listed.complete i, rfl⟩)
  · rintro rfl l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    rfl

theorem solved_setting [Listed V] {R : (V → Bool) → Prop} {x z : V → Bool} :
    Solved R (setting z) x = fun k => Route R x k z := by
  funext k
  refine propext ⟨?_, fun r => ⟨z, r, shows_setting.mpr rfl⟩⟩
  rintro ⟨y, r, goal⟩
  rwa [shows_setting.mp goal] at r

/-- **One goal setting.** The bolt has a tooth for every visible plate. It can leave after as many
visible slides as the shortest way from `x` to `z` has moves, and not before. -/
theorem lock_setting [Listed V] [Listed H] {code : V ⊕ H → Nat}
    (inj : ∀ i j, code i = code j → i = j) {N : Nat} (lt : ∀ i, code i < N)
    {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F)) {x z : V → Bool} {h : H → Bool}
    {w : Fin F.length → Bool × Bool} (start : Seated F (join x h) w) (k : Nat) :
    (Fewest (Moved code N F (seen H (setting z)) (hold (0, 0, 0) (place (join x h) w))) k ↔
      Fewest (fun k => Route R x k z) k) ∧
    (Fewest (Out code N F (seen H (setting z)) (hold (0, 0, 0) (place (join x h) w))) k ↔
      Fewest (fun k => Route R x k z) k) := by
  have all := lock_opens inj lt small same (G := setting z) start
  rw [solved_setting] at all
  exact ⟨all.1 k, all.2.1 k⟩

end PuzzleLock

#print axioms PuzzleLock.comb_step
#print axioms PuzzleLock.hold_fits
#print axioms PuzzleLock.kept
#print axioms PuzzleLock.without
#print axioms PuzzleLock.within
#print axioms PuzzleLock.bolt_step
#print axioms PuzzleLock.bolt_out
#print axioms PuzzleLock.nothing_leaves
#print axioms PuzzleLock.lock_opens
#print axioms PuzzleLock.lock_setting
