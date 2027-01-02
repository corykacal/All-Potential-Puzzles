-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Hidden information with loose parts.

A box has parts that the player sees or holds and parts that are hidden. The hidden parts carry a
secret. All parts are loose, so they shake in their places and may turn. Where a visible part stops
then depends on how the hidden parts happen to lie. This file says when such a stop gives nothing
away.

This file stands alone. It uses no Mathlib.

What is proved:

* `Twins.possible`. If the hidden positions of two boxes can be paired so that paired positions
  allow the same pushes, then every record of pushes and stops that one box can give, the other can
  give too. Nothing is measured and nothing is estimated.
* `one_stopper`. The visible parts are only ever stopped by the fixed box or by one hidden part
  that is the same for every secret, and all other hidden parts give way. Then the record does not
  depend on the secret.
* `swap_hidden`. An exchange of hidden parts that leaves every visible position alone keeps the
  secret. `mirror` is the weaker fact for a mirror image of the whole box: it also mirrors the
  record. `mirror_leaks` is a box in which this tells the secret after one push.
* `stations_alike`. For parts that only slide, equal stops at different places of one plate cannot
  be told apart.
* `plugs_keep`. In a box whose secret is a choice of loose plugs in closed rooms, the record tells
  nothing about the rooms that the visible parts have not entered.
* `same_knowledge`. Take any finite puzzle with a hidden state whose commands can be taken back.
  Leave the secret where it is and let the visible part carry the question to it. Then the player
  can find out exactly what the rules tell, no more and no less.
* `puzzle_box`. Both together: a box with plugs for the puzzle, with loose parts that may turn.
* `three_doors_shut`, `three_doors_apart`. The rooms of the drawn example do their work for every
  size of the gaps in a stated range.

Positions are elements of arbitrary types, and which positions are legal is an arbitrary relation.
So the statements hold for parts that slide and turn, in the plane and in space. The record holds
every position of the visible parts exactly. Force, sound, weight and friction are not in it.
-/

namespace HiddenLoose

/-! ### Records -/

/-- A machine with a visible surface. `P` is the collection of pushes and `S` the collection of all
positions of all parts. `go p s s'` says that the push `p` can be carried out from `s` and end at
`s'`. `stop G s` says that at `s` all pushes in `G` may be refused. -/
structure Machine (P S : Type) where
  go : P → S → S → Prop
  stop : (P → Prop) → S → Prop

/-- What the player notices. Either a push was carried out, or all pushes of some collection were
refused. -/
inductive Event (P : Type) where
  | went (p : P)
  | stuck (G : P → Prop)

/-- The machine can give this record when it starts at `s`. -/
def Possible {P S : Type} (M : Machine P S) : List (Event P) → S → Prop
  | [], _ => True
  | .went p :: r, s => ∃ s', M.go p s s' ∧ Possible M r s'
  | .stuck G :: r, s => M.stop G s ∧ Possible M r s

/-- Every push in the record belongs to `Z`. -/
def Within {P : Type} (Z : P → Prop) : List (Event P) → Prop
  | [] => True
  | .went p :: r => Z p ∧ Within Z r
  | .stuck G :: r => (∀ p, G p → Z p) ∧ Within Z r

/-- Two machines are paired by `R` as long as only pushes in `Z` are made. -/
structure Twins {P S S' : Type} (M : Machine P S) (M' : Machine P S') (Z : P → Prop)
    (R : S → S' → Prop) : Prop where
  forth : ∀ {p s s' k}, Z p → R s s' → M.go p s k → ∃ k', M'.go p s' k' ∧ R k k'
  back : ∀ {p s s' k'}, Z p → R s s' → M'.go p s' k' → ∃ k, M.go p s k ∧ R k k'
  stop : ∀ {G : P → Prop} {s s'}, (∀ p, G p → Z p) → R s s' → (M.stop G s ↔ M'.stop G s')

/-- **Paired machines give the same records.** -/
theorem Twins.possible {P S S' : Type} {M : Machine P S} {M' : Machine P S'} {Z : P → Prop}
    {R : S → S' → Prop} (tw : Twins M M' Z R) :
    ∀ (r : List (Event P)) {s : S} {s' : S'}, Within Z r → R s s' →
      (Possible M r s ↔ Possible M' r s')
  | [], _, _, _, _ => Iff.rfl
  | .went p :: r, s, s', w, h => by
    constructor
    · rintro ⟨k, g, q⟩
      obtain ⟨k', g', h'⟩ := tw.forth w.1 h g
      exact ⟨k', g', (tw.possible r w.2 h').1 q⟩
    · rintro ⟨k', g', q⟩
      obtain ⟨k, g, h'⟩ := tw.back w.1 h g'
      exact ⟨k, g, (tw.possible r w.2 h').2 q⟩
  | .stuck G :: r, s, s', w, h => by
    exact and_congr (tw.stop w.1 h) (tw.possible r w.2 h)

/-! ### Boxes with moving parts -/

/-- Time. It has a first and a last moment. Nothing else about it is used. -/
structure Clock (T : Type) where
  first : T
  last : T

/-- A box. `V` holds the positions of the visible parts and `H` those of the hidden parts. `legal`
says that no two solids overlap. `may` says which motions of the hidden parts are allowed, for
example the continuous ones. A push is a motion of the visible parts. It is carried out if the
hidden parts can move along with it. It is refused only if they cannot, whatever they do. -/
def box {T V H : Type} (c : Clock T) (may : (T → H) → Prop) (legal : V → H → Prop) :
    Machine (T → V) (V × H) where
  go p s s' := p c.first = s.1 ∧ p c.last = s'.1 ∧
    ∃ m : T → H, may m ∧ m c.first = s.2 ∧ m c.last = s'.2 ∧ ∀ t, legal (p t) (m t)
  stop G s := ∀ p, G p → p c.first = s.1 → ¬ ∃ m : T → H, may m ∧ m c.first = s.2 ∧
    ∀ t, legal (p t) (m t)

section Boxes

variable {T V H H' : Type} {c : Clock T}

/-- The pushes that stay in the zone `Z`. A push into a wall is a push too, so `Z` also speaks about
positions that are not legal. -/
def Inside (Z : V → Prop) : (T → V) → Prop := fun p => ∀ t, Z (p t)

/-- **One stopper.** The hidden position has two parts. `K` is the position of the stopper and `U`
or `U'` that of everything else. In the zone `Z` two things hold for both boxes.
* Whatever is legal is legal for the visible parts and the stopper alone, and for these two the rule
  `M` is the same in both boxes.
* The rest gives way: every motion of the visible parts and the stopper that is legal for these two
  alone can be accompanied by the rest, however the rest lies at the start.
Then both boxes give the same records in the zone. -/
theorem one_stopper {K U U' : Type} {mayK : (T → K) → Prop} {may : (T → K × U) → Prop}
    {may' : (T → K × U') → Prop} {L : V → K × U → Prop} {L' : V → K × U' → Prop}
    {M : V → K → Prop} {Z : V → Prop}
    (fst : ∀ m, may m → mayK fun t => (m t).1) (fst' : ∀ m, may' m → mayK fun t => (m t).1)
    (only : ∀ v k u, Z v → L v (k, u) → M v k) (only' : ∀ v k u, Z v → L' v (k, u) → M v k)
    (yields : ∀ (p : T → V) (m : T → K) (u : U), Inside Z p → mayK m → (∀ t, M (p t) (m t)) →
      L (p c.first) (m c.first, u) →
      ∃ w : T → U, may (fun t => (m t, w t)) ∧ w c.first = u ∧ ∀ t, L (p t) (m t, w t))
    (yields' : ∀ (p : T → V) (m : T → K) (u : U'), Inside Z p → mayK m → (∀ t, M (p t) (m t)) →
      L' (p c.first) (m c.first, u) →
      ∃ w : T → U', may' (fun t => (m t, w t)) ∧ w c.first = u ∧ ∀ t, L' (p t) (m t, w t))
    (r : List (Event (T → V))) (inside : Within (Inside Z) r) {v : V} {k : K} {u : U} {u' : U'}
    (ok : L v (k, u)) (ok' : L' v (k, u')) :
    Possible (box c may L) r (v, k, u) ↔ Possible (box c may' L') r (v, k, u') := by
  let R : V × K × U → V × K × U' → Prop := fun s s' =>
    s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ L s.1 s.2 ∧ L' s'.1 s'.2
  have tw : Twins (box c may L) (box c may' L') (Inside Z) R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨v, k, u⟩ ⟨v', k', u'⟩ ⟨vn, kn, un⟩ z ⟨e1, e2, _, l'⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1; cases e2
      have l2 : L' (p c.first) ((m c.first).1, u') := by rw [a, m0]; exact l'
      obtain ⟨w, h1, h2, h3⟩ := yields' p (fun t => (m t).1) u' z (fst m hm)
        (fun t => only _ _ _ (z t) (hl t)) l2
      refine ⟨(vn, kn, w c.last), ⟨a, b, _, h1, ?_, ?_, h3⟩, rfl, rfl, ?_, ?_⟩
      · show ((m c.first).1, w c.first) = (k, u'); rw [m0, h2]
      · show ((m c.last).1, w c.last) = (kn, w c.last); rw [m1]
      · have := hl c.last; rw [b, m1] at this; exact this
      · have := h3 c.last; rw [b, m1] at this; exact this
    · rintro p ⟨v, k, u⟩ ⟨v', k', u'⟩ ⟨vn, kn, un⟩ z ⟨e1, e2, l, _⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1; cases e2
      have l2 : L (p c.first) ((m c.first).1, u) := by rw [a, m0]; exact l
      obtain ⟨w, h1, h2, h3⟩ := yields p (fun t => (m t).1) u z (fst' m hm)
        (fun t => only' _ _ _ (z t) (hl t)) l2
      refine ⟨(vn, kn, w c.last), ⟨a, b, _, h1, ?_, ?_, h3⟩, rfl, rfl, ?_, ?_⟩
      · show ((m c.first).1, w c.first) = (k, u); rw [m0, h2]
      · show ((m c.last).1, w c.last) = (kn, w c.last); rw [m1]
      · have := h3 c.last; rw [b, m1] at this; exact this
      · have := hl c.last; rw [b, m1] at this; exact this
    · rintro G ⟨v, k, u⟩ ⟨v', k', u'⟩ z ⟨e1, e2, l, l'⟩
      cases e1; cases e2
      constructor
      · rintro h p hp a ⟨m, hm, m0, hl⟩
        have l2 : L (p c.first) ((m c.first).1, u) := by rw [a, m0]; exact l
        obtain ⟨w, h1, h2, h3⟩ := yields p (fun t => (m t).1) u (z p hp) (fst' m hm)
          (fun t => only' _ _ _ (z p hp t) (hl t)) l2
        refine h p hp a ⟨_, h1, ?_, h3⟩
        show ((m c.first).1, w c.first) = (k, u); rw [m0, h2]
      · rintro h p hp a ⟨m, hm, m0, hl⟩
        have l2 : L' (p c.first) ((m c.first).1, u') := by rw [a, m0]; exact l'
        obtain ⟨w, h1, h2, h3⟩ := yields' p (fun t => (m t).1) u' (z p hp) (fst m hm)
          (fun t => only _ _ _ (z p hp t) (hl t)) l2
        refine h p hp a ⟨_, h1, ?_, h3⟩
        show ((m c.first).1, w c.first) = (k, u'); rw [m0, h2]
  exact tw.possible r inside ⟨rfl, rfl, ok, ok'⟩

/-- **An exchange of hidden parts.** `f` rearranges the hidden positions and `g` undoes it. No
visible position changes. If legal positions stay legal in the zone, both boxes give the same
records there. -/
theorem swap_hidden {may : (T → H) → Prop} {may' : (T → H') → Prop} {L : V → H → Prop}
    {L' : V → H' → Prop} {Z : V → Prop} (f : H → H') (g : H' → H) (fg : ∀ h, f (g h) = h)
    (gf : ∀ h, g (f h) = h) (mf : ∀ m, may m → may' fun t => f (m t))
    (mg : ∀ m, may' m → may fun t => g (m t)) (same : ∀ v h, Z v → (L v h ↔ L' v (f h)))
    (r : List (Event (T → V))) (inside : Within (Inside Z) r) (v : V) (h : H) :
    Possible (box c may L) r (v, h) ↔ Possible (box c may' L') r (v, f h) := by
  have same' : ∀ v h, Z v → (L' v h ↔ L v (g h)) := fun v h z => by rw [same v _ z, fg]
  have tw : Twins (box c may L) (box c may' L') (Inside Z) fun s s' =>
      s.1 = s'.1 ∧ f s.2 = s'.2 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨v, h⟩ ⟨v', h'⟩ ⟨vn, hn⟩ z ⟨e1, e2⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1; cases e2
      exact ⟨(vn, f hn), ⟨a, b, _, mf m hm, by show f _ = _; rw [m0], by show f _ = _; rw [m1],
        fun t => (same _ _ (z t)).1 (hl t)⟩, rfl, rfl⟩
    · rintro p ⟨v, h⟩ ⟨v', h'⟩ ⟨vn, hn⟩ z ⟨e1, e2⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1; cases e2
      exact ⟨(vn, g hn), ⟨a, b, _, mg m hm, by show g _ = _; rw [m0]; exact gf h,
        by show g _ = _; rw [m1], fun t => (same' _ _ (z t)).1 (hl t)⟩, rfl, fg hn⟩
    · rintro G ⟨v, h⟩ ⟨v', h'⟩ z ⟨e1, e2⟩
      cases e1; cases e2
      constructor
      · rintro k p hp a ⟨m, hm, m0, hl⟩
        exact k p hp a ⟨_, mg m hm, by show g _ = _; rw [m0]; exact gf h,
          fun t => (same' _ _ (z p hp t)).1 (hl t)⟩
      · rintro k p hp a ⟨m, hm, m0, hl⟩
        exact k p hp a ⟨_, mf m hm, by show f _ = _; rw [m0],
          fun t => (same _ _ (z p hp t)).1 (hl t)⟩
  exact tw.possible r inside ⟨rfl, rfl⟩

/-- A record seen in a mirror. `back` is the reflection of the visible positions. -/
def seen (back : V → V) : List (Event (T → V)) → List (Event (T → V))
  | [] => []
  | .went p :: r => .went (fun t => back (p t)) :: seen back r
  | .stuck G :: r => .stuck (fun p => G fun t => back (p t)) :: seen back r

/-- **A mirror image of the whole box gives mirrored records.** `b` reflects the visible positions
and `f` the hidden ones. This alone does not keep a secret, since the player sees the difference
between a record and its mirror image. -/
theorem mirror {may : (T → H) → Prop} {L L' : V → H → Prop} (b : V → V) (bb : ∀ v, b (b v) = v)
    (f : H → H) (ff : ∀ h, f (f h) = h) (mf : ∀ m, may m → may fun t => f (m t))
    (same : ∀ v h, L v h ↔ L' (b v) (f h)) : ∀ (r : List (Event (T → V))) (v : V) (h : H),
    Possible (box c may L) r (v, h) ↔ Possible (box c may L') (seen b r) (b v, f h)
  | [], _, _ => Iff.rfl
  | .went p :: r, v, h => by
    constructor
    · rintro ⟨⟨vn, hn⟩, ⟨a, e, m, hm, m0, m1, hl⟩, q⟩
      exact ⟨(b vn, f hn), ⟨by show b _ = b _; rw [a], by show b _ = b _; rw [e], _, mf m hm,
        by show f _ = _; rw [m0], by show f _ = _; rw [m1], fun t => (same _ _).1 (hl t)⟩,
        (mirror b bb f ff mf same r vn hn).1 q⟩
    · rintro ⟨⟨vn, hn⟩, ⟨a, e, m, hm, m0, m1, hl⟩, q⟩
      have a' : p c.first = v := by rw [← bb (p c.first), ← bb v]; exact congrArg b a
      have e' : p c.last = b vn := by rw [← bb (p c.last)]; exact congrArg b e
      refine ⟨(b vn, f hn), ⟨a', e', _, mf m hm, by show f _ = _; rw [m0]; exact ff h,
        by show f _ = _; rw [m1], fun t => (same _ _).2 (by rw [ff]; exact hl t)⟩, ?_⟩
      rw [mirror b bb f ff mf same r (b vn) (f hn), bb, ff]; exact q
  | .stuck G :: r, v, h => by
    refine and_congr ?_ (mirror b bb f ff mf same r v h)
    constructor
    · rintro k p hp a ⟨m, hm, m0, hl⟩
      refine k (fun t => b (p t)) hp (by show b _ = _; rw [a]; exact bb v)
        ⟨_, mf m hm, by show f _ = _; rw [m0]; exact ff h, fun t => (same _ _).2 ?_⟩
      rw [ff, bb]; exact hl t
    · rintro k p hp a ⟨m, hm, m0, hl⟩
      refine k (fun t => b (p t)) ?_ (by show b _ = b _; rw [a])
        ⟨_, mf m hm, by show f _ = _; rw [m0], fun t => (same _ _).1 (hl t)⟩
      show G fun t => b (b (p t))
      have : (fun t => b (b (p t))) = p := funext fun t => bb _
      rw [this]; exact hp

end Boxes

/-- A slot with a visible block whose middle is at `x` and a hidden block whose middle is at `y`.
Both are loose. The visible block has one unit of play to each side of zero. The hidden block is on
its right, between 4 and 5, or on its left, between -5 and -4. The blocks overlap when their middles
are less than 5 apart. -/
def slot (right : Bool) (x y : Int) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ if right then 4 ≤ y ∧ y ≤ 5 ∧ x + 5 ≤ y else -5 ≤ y ∧ y ≤ -4 ∧ y + 5 ≤ x

/-- **A mirror image does not keep the secret.** The reflection of the slot exchanges the two
secrets. Still one push to the right from the middle tells them apart: it is refused if and only if
the hidden block is on the right. -/
theorem mirror_leaks {T : Type} (c : Clock T) (may : (T → Int) → Prop) (rest : ∀ y, may fun _ => y)
    (apart : ∃ p : T → Int, p c.first = 0 ∧ p c.last = 1 ∧ ∀ t, 0 ≤ p t ∧ p t ≤ 1) :
    (∀ right x y, slot right x y ↔ slot (!right) (-x) (-y)) ∧
    ∃ r : List (Event (T → Int)), (∀ y, slot true 0 y → Possible (box c may (slot true)) r (0, y)) ∧
      ∀ y, slot false 0 y → ¬ Possible (box c may (slot false)) r (0, y) := by
  refine ⟨?_, ?_⟩
  · intro right x y
    cases right
    · show (-1 ≤ x ∧ x ≤ 1 ∧ -5 ≤ y ∧ y ≤ -4 ∧ y + 5 ≤ x) ↔
        (-1 ≤ -x ∧ -x ≤ 1 ∧ 4 ≤ -y ∧ -y ≤ 5 ∧ -x + 5 ≤ -y)
      omega
    · show (-1 ≤ x ∧ x ≤ 1 ∧ 4 ≤ y ∧ y ≤ 5 ∧ x + 5 ≤ y) ↔
        (-1 ≤ -x ∧ -x ≤ 1 ∧ -5 ≤ -y ∧ -y ≤ -4 ∧ -y + 5 ≤ -x)
      omega
  · obtain ⟨p, p0, p1, hp⟩ := apart
    refine ⟨[.stuck fun q => q = p], ?_, ?_⟩
    · rintro y _
      refine ⟨?_, trivial⟩
      rintro q rfl _ ⟨m, _, _, hl⟩
      have h := hl c.last
      rw [p1] at h
      have h' : -1 ≤ (1 : Int) ∧ (1 : Int) ≤ 1 ∧ 4 ≤ m c.last ∧ m c.last ≤ 5 ∧
        1 + 5 ≤ m c.last := h
      omega
    · rintro y hy ⟨h, _⟩
      have hy' : -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 1 ∧ -5 ≤ y ∧ y ≤ -4 ∧ y + 5 ≤ 0 := hy
      refine h p rfl p0 ⟨fun _ => y, rest y, rfl, fun t => ?_⟩
      have := hp t
      show -1 ≤ p t ∧ p t ≤ 1 ∧ -5 ≤ y ∧ y ≤ -4 ∧ y + 5 ≤ p t
      omega

/-! ### One plate with several stops, for parts that only slide -/

section Stations

variable {A : Type}

/-- Shift by a vector. -/
def plus (x y : A → Int) : A → Int := fun i => x i + y i

/-- A visible plate `X` slides among fixed walls `W`. A hidden block `B` lies in the pocket at the
place `o`. The plate is shifted by `c` and the block by `b` from its home in the pocket. `play` says
how far the block can go in its pocket. -/
def station (X W B : (A → Int) → Prop) (play : (A → Int) → Prop) (o c b : A → Int) : Prop :=
  play b ∧ (∀ x, X x → ¬ W (plus x c)) ∧ (∀ y, B y → ¬ W (plus (plus y b) o)) ∧
    ∀ x y, X x → B y → plus x c ≠ plus (plus y b) o

/-- **Equal stops at different places feel the same when parts only slide.** The secret is the
pocket, `o` or `o'`, in which the block lies. Plate and walls look the same around both pockets, as
far as the block can reach. Then the records for both secrets are the same, with all play. -/
theorem stations_alike {T : Type} (c : Clock T) (may : (T → A → Int) → Prop)
    {X W B play room : (A → Int) → Prop} {o o' : A → Int}
    (walls : ∀ y b, B y → play b → (W (plus (plus y b) o) ↔ W (plus (plus y b) o')))
    (plate : ∀ x x' y b d, B y → play b → room d → plus x d = plus (plus y b) o →
      plus x' d = plus (plus y b) o' → (X x ↔ X x'))
    (r : List (Event (T → A → Int))) (inside : Within (Inside room) r) (v b : A → Int) :
    Possible (box c may (station X W B play o)) r (v, b) ↔
      Possible (box c may (station X W B play o')) r (v, b) := by
  have half : ∀ (o o' : A → Int),
      (∀ y b, B y → play b → (W (plus (plus y b) o) ↔ W (plus (plus y b) o'))) →
      (∀ x x' y b d, B y → play b → room d → plus x d = plus (plus y b) o →
        plus x' d = plus (plus y b) o' → (X x ↔ X x')) →
      ∀ d b, room d → station X W B play o d b → station X W B play o' d b := by
    rintro o o' hw hp d b hd ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun y hy k => h3 y hy ((hw y b hy h1).2 k), fun x' y hx hy e => ?_⟩
    have e0 : plus (fun i => plus (plus y b) o i - d i) d = plus (plus y b) o :=
      funext fun i => by show plus (plus y b) o i - d i + d i = _; omega
    exact h4 _ y ((hp _ x' y b d hy h1 hd e0 e).2 hx) hy e0
  exact swap_hidden (fun h => h) (fun h => h) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)
    (fun _ h => h) (fun d b hd => ⟨half o o' walls plate d b hd,
      half o' o (fun y b hy hb => (walls y b hy hb).symm)
        (fun x x' y b d hy hb hd e e' => (plate x' x y b d hy hb hd e' e).symm) d b hd⟩) r inside v b

end Stations

/-! ### Loose plugs in closed rooms -/

section Plugs

variable {T V X I Q : Type}

/-- A box with one loose plug for every gate in `I`. The secret `s` says which gates are shut. The
plug of a shut gate lies in the room of the gate. The plug of an open gate is stored where nothing
visible can reach it. `walls` is the rule between the visible parts and the fixed box, `cage i` and
`store i` hold the positions of a plug in the room and in the store, and `hits v x` says that
visible parts at `v` overlap a plug at `x`. Positions may include turns. -/
def plugs (walls : V → Prop) (cage store : I → X → Prop) (hits : V → X → Prop)
    (shut : Q → I → Prop) (s : Q) (v : V) (h : I → X) : Prop :=
  walls v ∧ ∀ i, (shut s i → cage i (h i) ∧ ¬ hits v (h i)) ∧ (¬ shut s i → store i (h i))

variable {walls : V → Prop} {cage store : I → X → Prop} {hits : V → X → Prop}
  {shut : Q → I → Prop}

open Classical in
/-- **A secret is kept until the visible part enters a room.** `enters v i` says that visible parts
at `v` reach into the room of gate `i`. Outside the room they do not meet the plug. Take two secrets
and a record in which the visible parts enter only rooms of gates that are shut for both secrets or
open for both. Then both secrets can give this record. Plugs in the rooms that were entered are
taken at the same place at the start. -/
theorem plugs_keep (c : Clock T) {mayX : (T → X) → Prop} (rest : ∀ x, mayX fun _ => x)
    {enters : V → I → Prop} (far : ∀ v i x, ¬ enters v i → cage i x → ¬ hits v x) {s s' : Q}
    (r : List (Event (T → V)))
    (inside : Within (Inside fun v => ∀ i, enters v i → (shut s i ↔ shut s' i)) r)
    {v : V} {h h' : I → X} (ok : plugs walls cage store hits shut s v h)
    (ok' : plugs walls cage store hits shut s' v h')
    (start : ∀ i, (shut s i ↔ shut s' i) → h i = h' i) :
    Possible (box c (fun m : T → I → X => ∀ i, mayX fun t => m t i) (plugs walls cage store hits shut s)) r
        (v, h) ↔
      Possible (box c (fun m : T → I → X => ∀ i, mayX fun t => m t i) (plugs walls cage store hits shut s')) r
        (v, h') := by
  -- The plugs of rooms that are not entered stay where they are.
  have follow : ∀ (s s' : Q) (p : T → V) (m : T → I → X) (h' : I → X),
      (∀ t i, enters (p t) i → (shut s i ↔ shut s' i)) → (∀ i, mayX fun t => m t i) →
      (∀ t, plugs walls cage store hits shut s (p t) (m t)) →
      plugs walls cage store hits shut s' (p c.first) h' →
      (∀ i, (shut s i ↔ shut s' i) → m c.first i = h' i) →
      ∃ m' : T → I → X, (∀ i, mayX fun t => m' t i) ∧ m' c.first = h' ∧
        (∀ i, (shut s i ↔ shut s' i) → m c.last i = m' c.last i) ∧
        ∀ t, plugs walls cage store hits shut s' (p t) (m' t) := by
    intro s s' p m h' z hm hl l' e
    refine ⟨fun t i => if shut s i ↔ shut s' i then m t i else h' i, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases k : shut s i ↔ shut s' i
      · simp only [if_pos k]; exact hm i
      · simp only [if_neg k]; exact rest _
    · funext i
      by_cases k : shut s i ↔ shut s' i
      · simp only [if_pos k]; exact e i k
      · simp only [if_neg k]
    · intro i k
      simp only [if_pos k]
    · intro t
      refine ⟨(hl t).1, fun i => ?_⟩
      by_cases k : shut s i ↔ shut s' i
      · simp only [if_pos k]; rw [← k]; exact (hl t).2 i
      · simp only [if_neg k]
        refine ⟨fun hs => ?_, (l'.2 i).2⟩
        have hc := ((l'.2 i).1 hs).1
        exact ⟨hc, far _ i _ (fun he => k (z t i he)) hc⟩
  let R : V × (I → X) → V × (I → X) → Prop := fun a b => a.1 = b.1 ∧
    plugs walls cage store hits shut s a.1 a.2 ∧ plugs walls cage store hits shut s' b.1 b.2 ∧
    ∀ i, (shut s i ↔ shut s' i) → a.2 i = b.2 i
  have tw : Twins (box c (fun m : T → I → X => ∀ i, mayX fun t => m t i) (plugs walls cage store hits shut s))
      (box c (fun m : T → I → X => ∀ i, mayX fun t => m t i) (plugs walls cage store hits shut s'))
      (Inside fun v => ∀ i, enters v i → (shut s i ↔ shut s' i)) R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨v, h⟩ ⟨v', h'⟩ ⟨vn, hn⟩ z ⟨e1, _, l', e⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1
      obtain ⟨m', g1, g2, g3, g4⟩ := follow s s' p m h' z hm hl (by rw [a]; exact l')
        (by rw [m0]; exact e)
      refine ⟨(vn, m' c.last), ⟨a, b, m', g1, g2, rfl, g4⟩, rfl, ?_, ?_, ?_⟩
      · have := hl c.last; rw [b, m1] at this; exact this
      · have := g4 c.last; rw [b] at this; exact this
      · rw [m1] at g3; exact g3
    · rintro p ⟨v, h⟩ ⟨v', h'⟩ ⟨vn, hn⟩ z ⟨e1, l, _, e⟩ ⟨a, b, m, hm, m0, m1, hl⟩
      cases e1
      obtain ⟨m', g1, g2, g3, g4⟩ := follow s' s p m h (fun t i k => (z t i k).symm) hm hl
        (by rw [a]; exact l) (by rw [m0]; exact fun i k => (e i k.symm).symm)
      refine ⟨(vn, m' c.last), ⟨a, b, m', g1, g2, rfl, g4⟩, rfl, ?_, ?_, ?_⟩
      · have := g4 c.last; rw [b] at this; exact this
      · have := hl c.last; rw [b, m1] at this; exact this
      · rw [m1] at g3; exact fun i k => (g3 i k.symm).symm
    · rintro G ⟨v, h⟩ ⟨v', h'⟩ z ⟨e1, l, l', e⟩
      cases e1
      constructor
      · rintro k p hp a ⟨m, hm, m0, hl⟩
        obtain ⟨m', g1, g2, _, g4⟩ := follow s' s p m h (fun t i k => (z p hp t i k).symm) hm hl
          (by rw [a]; exact l) (by rw [m0]; exact fun i k => (e i k.symm).symm)
        exact k p hp a ⟨m', g1, g2, g4⟩
      · rintro k p hp a ⟨m, hm, m0, hl⟩
        obtain ⟨m', g1, g2, _, g4⟩ := follow s s' p m h' (z p hp) hm hl
          (by rw [a]; exact l') (by rw [m0]; exact e)
        exact k p hp a ⟨m', g1, g2, g4⟩
  exact tw.possible r inside ⟨rfl, ok, ok', start⟩

end Plugs

/-! ### Every puzzle with a hidden state -/

section Puzzles

variable {Q A : Type}

/-- A puzzle with a hidden state in `Q`. The command `a` is allowed in the states in `ok a` and then
leads from `q` to `act a q`. Every command can be taken back with `inv a`. A rule that is given only
for the allowed states of a finite puzzle, and keeps different states different, can always be
filled up to such an exchange of all states. A question is a command that changes nothing. -/
structure Puzzle (Q A : Type) where
  ok : A → Q → Prop
  act : A → Q → Q
  inv : A → Q → Q
  inv_act : ∀ a q, inv a (act a q) = q
  act_inv : ∀ a q, act a (inv a q) = q

/-- The player tries a command forwards or backwards. -/
inductive Try (A : Type) where
  | fwd (a : A)
  | bwd (a : A)

/-- The hidden state `q` gives these answers to these tries. A refused try changes nothing. -/
def Puzzle.Fits (Z : Puzzle Q A) : List (Try A × Bool) → Q → Prop
  | [], _ => True
  | (.fwd a, true) :: h, q => Z.ok a q ∧ Z.Fits h (Z.act a q)
  | (.fwd a, false) :: h, q => ¬ Z.ok a q ∧ Z.Fits h q
  | (.bwd a, true) :: h, q => Z.ok a (Z.inv a q) ∧ Z.Fits h (Z.inv a q)
  | (.bwd a, false) :: h, q => ¬ Z.ok a (Z.inv a q) ∧ Z.Fits h q

/-- The hidden state after the tries. -/
def Puzzle.after (Z : Puzzle Q A) : List (Try A × Bool) → Q → Q
  | [], q => q
  | (.fwd a, true) :: h, q => Z.after h (Z.act a q)
  | (.bwd a, true) :: h, q => Z.after h (Z.inv a q)
  | (_, false) :: h, q => Z.after h q

/-- The places of one visible runner. At `home g` the commands made so far have moved a state `s` to
`g s`. Between `home g` and `home (act a ∘ g)` lies the gate `gate g a`. -/
inductive Place (Q A : Type) where
  | home (g : Q → Q)
  | gate (g : Q → Q) (a : A)

/-- The secret is the state `s` at the start, and it never changes. It decides which gates are
open. -/
def Puzzle.isOpen (Z : Puzzle Q A) (s : Q) : Place Q A → Prop
  | .home _ => True
  | .gate g a => Z.ok a (g s)

/-- The four steps of the runner. From a home it enters the gate of a command from either side. From
a gate it leaves to either side. -/
inductive Walk (A : Type) where
  | enter (a : A)
  | enterBack (a : A)
  | back
  | on

def Puzzle.to (Z : Puzzle Q A) : Place Q A → Walk A → Option (Place Q A)
  | .home g, .enter a => some (.gate g a)
  | .home g, .enterBack a => some (.gate (fun s => Z.inv a (g s)) a)
  | .gate g _, .back => some (.home g)
  | .gate g a, .on => some (.home fun s => Z.act a (g s))
  | _, _ => none

/-- The secret `s` gives these answers when the runner starts at `x`. -/
def Puzzle.Runs (Z : Puzzle Q A) : List (Walk A × Bool) → Place Q A → Q → Prop
  | [], _, _ => True
  | (w, true) :: r, x, s => ∃ y, Z.to x w = some y ∧ Z.isOpen s y ∧ Z.Runs r y s
  | (w, false) :: r, x, s => ∃ y, Z.to x w = some y ∧ ¬ Z.isOpen s y ∧ Z.Runs r x s

/-- The number of tries or steps that were carried out. -/
def made {B : Type} : List (B × Bool) → Nat
  | [] => 0
  | (_, true) :: r => made r + 1
  | (_, false) :: r => made r

/-- The steps for the tries. A command is two steps of the runner. -/
def steps : List (Try A × Bool) → List (Walk A × Bool)
  | [] => []
  | (.fwd a, true) :: h => (.enter a, true) :: (.on, true) :: steps h
  | (.fwd a, false) :: h => (.enter a, false) :: steps h
  | (.bwd a, true) :: h => (.enterBack a, true) :: (.back, true) :: steps h
  | (.bwd a, false) :: h => (.enterBack a, false) :: steps h

theorem some_iff {B : Type} {x : B} {P : B → Prop} : (∃ y, some x = some y ∧ P y) ↔ P x :=
  ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨x, rfl, h⟩⟩

/-- Every list of tries is a list of steps with the same answers for every secret. -/
theorem steps_fit (Z : Puzzle Q A) : ∀ (h : List (Try A × Bool)) (g : Q → Q) (s : Q),
    Z.Runs (steps h) (.home g) s ↔ Z.Fits h (g s)
  | [], _, _ => Iff.rfl
  | (.fwd a, true) :: h, g, s => by
    refine Iff.trans some_iff (and_congr Iff.rfl (Iff.trans some_iff ?_))
    exact Iff.trans (and_iff_right trivial) (steps_fit Z h _ s)
  | (.fwd a, false) :: h, g, s => Iff.trans some_iff (and_congr Iff.rfl (steps_fit Z h g s))
  | (.bwd a, true) :: h, g, s => by
    refine Iff.trans some_iff (and_congr Iff.rfl (Iff.trans some_iff ?_))
    exact Iff.trans (and_iff_right trivial) (steps_fit Z h _ s)
  | (.bwd a, false) :: h, g, s => Iff.trans some_iff (and_congr Iff.rfl (steps_fit Z h g s))

theorem made_steps : ∀ h : List (Try A × Bool), made (steps h) = 2 * made h
  | [] => rfl
  | (.fwd _, true) :: h => by
    show made (steps h) + 1 + 1 = 2 * (made h + 1); rw [made_steps h]; omega
  | (.fwd _, false) :: h => made_steps h
  | (.bwd _, true) :: h => by
    show made (steps h) + 1 + 1 = 2 * (made h + 1); rw [made_steps h]; omega
  | (.bwd _, false) :: h => made_steps h

/-- The commands that the runner has behind it at a place. -/
def Place.behind : Place Q A → Q → Q
  | .home g => g
  | .gate g _ => g

/-- Every list of steps that can happen at all tells exactly what some list of tries tells. -/
theorem tries_tell (Z : Puzzle Q A) : ∀ (r : List (Walk A × Bool)) (x : Place Q A),
    (∀ s, Z.isOpen s x → ¬ Z.Runs r x s) ∨
      ∃ h : List (Try A × Bool), ∀ s, Z.isOpen s x → (Z.Runs r x s ↔ Z.Fits h (x.behind s))
  | [], x => .inr ⟨[], fun _ _ => Iff.rfl⟩
  | (.enter a, true) :: r, .home g => by
    rcases tries_tell Z r (.gate g a) with no | ⟨h, k⟩
    · exact .inl fun s _ q => by
        obtain ⟨o, q⟩ := some_iff.1 q
        exact no s o q
    · refine .inr ⟨(.fwd a, true) :: (.bwd a, true) :: h, fun s _ => Iff.trans some_iff ?_⟩
      show Z.ok a (g s) ∧ _ ↔
        Z.ok a (g s) ∧ Z.ok a (Z.inv a (Z.act a (g s))) ∧ Z.Fits h (Z.inv a (Z.act a (g s)))
      rw [Z.inv_act]
      exact ⟨fun ⟨o, q⟩ => ⟨o, o, (k s o).1 q⟩, fun ⟨o, _, q⟩ => ⟨o, (k s o).2 q⟩⟩
  | (.enter a, false) :: r, .home g => by
    rcases tries_tell Z r (.home g) with no | ⟨h, k⟩
    · exact .inl fun s o q => no s o (some_iff.1 q).2
    · exact .inr ⟨(.fwd a, false) :: h, fun s o =>
        Iff.trans some_iff (and_congr Iff.rfl (k s o))⟩
  | (.enterBack a, true) :: r, .home g => by
    rcases tries_tell Z r (.gate (fun s => Z.inv a (g s)) a) with no | ⟨h, k⟩
    · exact .inl fun s _ q => by
        obtain ⟨o, q⟩ := some_iff.1 q
        exact no s o q
    · refine .inr ⟨(.bwd a, true) :: h, fun s _ => Iff.trans some_iff ?_⟩
      exact ⟨fun ⟨o, q⟩ => ⟨o, (k s o).1 q⟩, fun ⟨o, q⟩ => ⟨o, (k s o).2 q⟩⟩
  | (.enterBack a, false) :: r, .home g => by
    rcases tries_tell Z r (.home g) with no | ⟨h, k⟩
    · exact .inl fun s o q => no s o (some_iff.1 q).2
    · exact .inr ⟨(.bwd a, false) :: h, fun s o =>
        Iff.trans some_iff (and_congr Iff.rfl (k s o))⟩
  | (.back, true) :: r, .gate g a => by
    rcases tries_tell Z r (.home g) with no | ⟨h, k⟩
    · exact .inl fun s _ q => no s trivial (some_iff.1 q).2
    · exact .inr ⟨h, fun s _ => Iff.trans some_iff
        (Iff.trans (and_iff_right trivial) (k s trivial))⟩
  | (.on, true) :: r, .gate g a => by
    rcases tries_tell Z r (.home fun s => Z.act a (g s)) with no | ⟨h, k⟩
    · exact .inl fun s _ q => no s trivial (some_iff.1 q).2
    · refine .inr ⟨(.fwd a, true) :: h, fun s o => Iff.trans some_iff ?_⟩
      exact ⟨fun ⟨_, q⟩ => ⟨o, (k s trivial).1 q⟩, fun ⟨_, q⟩ => ⟨trivial, (k s trivial).2 q⟩⟩
  | (.back, false) :: r, .gate g a => .inl fun s _ q => (some_iff.1 q).1 trivial
  | (.on, false) :: r, .gate g a => .inl fun s _ q => (some_iff.1 q).1 trivial
  | (.back, true) :: _, .home _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.back, false) :: _, .home _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.on, true) :: _, .home _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.on, false) :: _, .home _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.enter _, true) :: _, .gate _ _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.enter _, false) :: _, .gate _ _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.enterBack _, true) :: _, .gate _ _ => .inl fun s _ ⟨_, e, _⟩ => by cases e
  | (.enterBack _, false) :: _, .gate _ _ => .inl fun s _ ⟨_, e, _⟩ => by cases e

/-- **Never move the secret. Move the question.** The runner starts at home. Every list of tries of
the puzzle is a list of steps with the same answers for every secret, and twice as many steps are
carried out as commands. Every list of steps that can happen for some secret leaves exactly the
secrets in play that some list of tries leaves. So the runner can find out what the rules tell and
nothing else. -/
theorem same_knowledge (Z : Puzzle Q A) :
    (∀ h : List (Try A × Bool), ∃ r : List (Walk A × Bool), made r = 2 * made h ∧
      ∀ s, Z.Runs r (.home fun s => s) s ↔ Z.Fits h s) ∧
    ∀ r : List (Walk A × Bool), (∃ s, Z.Runs r (.home fun s => s) s) →
      ∃ h : List (Try A × Bool), ∀ s, Z.Runs r (.home fun s => s) s ↔ Z.Fits h s := by
  refine ⟨fun h => ⟨steps h, made_steps h, fun s => steps_fit Z h _ s⟩, ?_⟩
  rintro r ⟨s, q⟩
  rcases tries_tell Z r (.home fun s => s) with no | ⟨h, k⟩
  · exact absurd q (no s trivial)
  · exact ⟨h, fun s => k s trivial⟩

/-- **The box for the puzzle.** Every gate `(g, a)` has a closed room, and a loose plug lies in it
exactly for the secrets for which the rules refuse the command `a` after the commands `g`. Take a
record in which the visible parts enter only rooms about which the rules give the same answer for
the secrets `s` and `s'`. Then it is possible for `s` exactly when it is possible for `s'`. -/
theorem puzzle_box {T V X : Type} (Z : Puzzle Q A) (c : Clock T) {mayX : (T → X) → Prop}
    (rest : ∀ x, mayX fun _ => x) {walls : V → Prop} {cage store : (Q → Q) × A → X → Prop}
    {hits : V → X → Prop} {enters : V → (Q → Q) × A → Prop}
    (far : ∀ v i x, ¬ enters v i → cage i x → ¬ hits v x) {s s' : Q} (r : List (Event (T → V)))
    (inside : Within (Inside fun v => ∀ g a, enters v (g, a) → (Z.ok a (g s) ↔ Z.ok a (g s'))) r)
    {v : V} {h h' : (Q → Q) × A → X}
    (ok : plugs walls cage store hits (fun s i => ¬ Z.ok i.2 (i.1 s)) s v h)
    (ok' : plugs walls cage store hits (fun s i => ¬ Z.ok i.2 (i.1 s)) s' v h')
    (start : ∀ i, (¬ Z.ok i.2 (i.1 s) ↔ ¬ Z.ok i.2 (i.1 s')) → h i = h' i) :
    Possible (box c (fun m : T → (Q → Q) × A → X => ∀ i, mayX fun t => m t i)
        (plugs walls cage store hits (fun s i => ¬ Z.ok i.2 (i.1 s)) s)) r (v, h) ↔
      Possible (box c (fun m : T → (Q → Q) × A → X => ∀ i, mayX fun t => m t i)
        (plugs walls cage store hits (fun s i => ¬ Z.ok i.2 (i.1 s)) s')) r (v, h') := by
  refine plugs_keep c rest (enters := enters) far r ?_ ok ok' start
  have mono : ∀ {Y Y' : (T → V) → Prop}, (∀ p, Y p → Y' p) → ∀ r : List (Event (T → V)),
      Within Y r → Within Y' r := by
    intro Y Y' k r
    induction r with
    | nil => exact fun _ => trivial
    | cons e r ih =>
      cases e with
      | went p => exact fun w => ⟨k p w.1, ih w.2⟩
      | stuck G => exact fun w => ⟨fun p hp => k p (w.1 p hp), ih w.2⟩
  exact mono (fun p z t i e => not_congr (z t i.1 i.2 e)) r inside

end Puzzles

/-! ### The rooms of the drawn example

All lengths are whole numbers of a unit that may be as small as one likes. A corridor and the neck
of a room have width `w`. The neck has length `n` and leads up into a square chamber of side `d`.
The visible runner is a square of side `p` and the plug a square of side `q`. -/

/-- The open squares of sides `p` and `q` with lower left corners `(x, y)` and `(a, b)` overlap. -/
def Overlap (p x y q a b : Int) : Prop := x < a + q ∧ a < x + p ∧ y < b + q ∧ b < y + p

/-- **A shut door stays shut.** If `d < p + q`, the runner is never completely in the chamber
together with the plug. And if `w < q`, the plug cannot leave the chamber through the neck: it
overlaps the floor of the chamber, which has a hole of width `w` from `o` to `o + w`. -/
theorem three_doors_shut {p q w d n X Y o : Int} :
    (d < p + q → ∀ x y a b, X ≤ x → x + p ≤ X + d → Y ≤ y → y + p ≤ Y + d → X ≤ a →
      a + q ≤ X + d → Y ≤ b → b + q ≤ Y + d → Overlap p x y q a b) ∧
    (w < q → ∀ a b, Y - n < b + q → b < Y → a < o ∨ o + w < a + q) := by
  refine ⟨fun h x y a b h1 h2 h3 h4 h5 h6 h7 h8 => ⟨?_, ?_, ?_, ?_⟩, fun h a b _ _ => ?_⟩ <;> omega

/-- **Outside the room there is no contact.** The room is the chamber with its neck. A runner that
does not reach into the room does not overlap a plug in the chamber. -/
theorem three_doors_apart {p q d X Y x y a b : Int}
    (out : ¬ (x < X + d ∧ X < x + p ∧ y < Y + d ∧ Y < y + p))
    (h1 : X ≤ a) (h2 : a + q ≤ X + d) (h3 : Y ≤ b) (h4 : b + q ≤ Y + d) :
    ¬ Overlap p x y q a b := by
  rintro ⟨g1, g2, g3, g4⟩
  exact out ⟨by omega, by omega, by omega, by omega⟩

end HiddenLoose

open HiddenLoose

#print axioms Twins.possible
#print axioms one_stopper
#print axioms swap_hidden
#print axioms mirror
#print axioms mirror_leaks
#print axioms stations_alike
#print axioms plugs_keep
#print axioms same_knowledge
#print axioms puzzle_box
#print axioms three_doors_shut
#print axioms three_doors_apart
