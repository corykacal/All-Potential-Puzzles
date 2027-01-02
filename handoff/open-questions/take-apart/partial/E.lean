-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D
namespace FreeThePrize
open PlatesOnRods
variable {V H P : Type}
--BEGIN
/-! ### The box can be made -/

/-- The walls are one connected block, every part is one connected block, and the drawing of every
part fits between the corners of the box. Everything beyond these corners is free. -/
structure Frame.Made (B : Frame V) : Prop where
  walls : Whole fun x y z => Inside B.lo B.hi x y z ∧ ¬ B.free x y z
  parts : ∀ p, Whole (B.shape p)
  drawn : ∀ p x y z, B.shape p x y z → Inside B.lo B.hi x y z
  outside : ∀ x y z, ¬ Inside B.lo B.hi x y z → B.free x y z

theorem way_mono {s t : Solid} (sub : ∀ x y z, s x y z → t x y z) {a b : Place} (w : Way s a b) :
    Way t a b := by
  induction w with
  | stay h => exact .stay (sub _ _ _ h)
  | step _ near inside ih => exact .step ih near (sub _ _ _ inside)

theorem armed_whole (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (armed D c i) := by
  have old := plate_whole D i i0 iN
  have edge : ∀ x : Int, -1 - i ≤ x → x ≤ -1 → D.plate i x (3 * i + 1) 2 := fun x h1 h2 =>
    ⟨rfl, h1, by omega, by omega, by omega, .inl (by omega)⟩
  refine whole_of_root (-1, 3 * i + 1, 2) (.inl (edge (-1) (by omega) (by omega))) ?_
  rintro ⟨x, y, z⟩ h
  have home := edge (-1) (by omega) (by omega)
  rcases h with h | h
  · exact way_mono (fun _ _ _ => .inl) (old.2 _ _ h home)
  · have row : ∀ x : Int, -3 - D.plates ≤ x → x ≤ -2 - i → i < 2 * c →
        Way (armed D c i) (x, 3 * i + 1, 2) (-1, 3 * i + 1, 2) := fun x h1 h2 h3 =>
      way_x fun t ht => by
        by_cases e : t ≤ -2 - i
        · exact .inr ⟨h3, rfl, .inl ⟨rfl, by omega, e⟩⟩
        · exact .inl (edge t (by omega) (by omega))
    have h' := h
    obtain ⟨h3, hz, h⟩ := h
    simp only at hz h3
    subst hz
    rcases h with ⟨hy, h1, h2⟩ | ⟨-, hy, hx⟩ | ⟨-, hy, hx⟩
    · simp only at hy h1 h2
      subst hy
      exact row x h1 h2 h3
    · simp only at hy hx
      have next : Way (armed D c i) (x, y, 2) (x, 3 * i + 1, 2) :=
        .step (.stay (.inr h')) (.inr (.inl ⟨rfl, .inr (by simp only; omega), rfl⟩))
          (.inr ⟨h3, rfl, .inl ⟨rfl, by omega, by omega⟩⟩)
      exact next.trans (row x (by omega) (by omega) h3)
    · simp only at hy hx
      have next : Way (armed D c i) (x, y, 2) (x, 3 * i + 1, 2) :=
        .step (.stay (.inr h')) (.inr (.inl ⟨rfl, .inl (by simp only; omega), rfl⟩))
          (.inr ⟨h3, rfl, .inl ⟨rfl, by omega, by omega⟩⟩)
      exact next.trans (row x (by omega) (by omega) h3)

theorem prize_whole (N : Nat) (p : Int) : Whole (prize N p) := by
  refine whole_of_root (-2 - N, 6 * p + 3, 2) ⟨rfl, rfl, .inl rfl⟩ ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  simp only at hx hy hz
  subst hx
  subst hy
  rcases hz with rfl | rfl
  · exact .stay ⟨rfl, rfl, .inl rfl⟩
  · exact .step (.stay ⟨rfl, rfl, .inr rfl⟩) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) ⟨rfl, rfl, .inl rfl⟩

/-- In every upright column the hollow with its channels and tunnels is one piece. -/
theorem open_between (D : Plan) (c : Nat) (room : 2 * c ≤ D.plates) {x y t z u : Int}
    (h : D.hollow x y t ∨ extra D.plates c x y t) (h' : D.hollow x y u ∨ extra D.plates c x y u)
    (tz : t ≤ z) (zu : z ≤ u) : D.hollow x y z ∨ extra D.plates c x y z := by
  have apart : ∀ {t u}, D.hollow x y t → extra D.plates c x y u → False := by
    intro t u a b
    unfold extra at b
    unfold Plan.hollow Plan.window at a
    rcases a with a | a | a | a | a <;> omega
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (hollow_between D h h' tz zu)
  · exact (apart h h').elim
  · exact (apart h' h).elim
  · refine .inr ?_
    unfold extra at h h' ⊢
    omega

theorem frame_walls (D : Plan) (c : Nat) (room : 2 * c ≤ D.plates) :
    Whole fun x y z => Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z := by
  have corner : ∀ x y z : Int, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ↔
      -3 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  have solid : ∀ {x y z : Int}, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z →
      (¬ free D c x y z ↔ ¬ (D.hollow x y z ∨ extra D.plates c x y z)) := by
    intro x y z h
    unfold free
    have := (corner x y z).1 h
    constructor
    · exact fun a b => a (.inr b)
    · rintro a (b | b)
      · exact b this
      · exact a b
  have outer : ∀ {x y z : Int}, (x = -3 - D.plates ∧ y = -1) ∨ z = -2 ∨ z = D.plates + 4 →
      ¬ (D.hollow x y z ∨ extra D.plates c x y z) := by
    rintro x y z h (h' | h')
    · have := hollow_closed D h'
      omega
    · unfold extra at h'
      omega
  have good : ∀ {x y z : Int}, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z →
      ¬ (D.hollow x y z ∨ extra D.plates c x y z) →
      Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z :=
    fun a b => ⟨a, (solid a).2 b⟩
  refine whole_of_root (-3 - D.plates, -1, -2)
    (good ((corner (-3 - D.plates) (-1) (-2)).2 (by omega)) (outer (.inl ⟨rfl, rfl⟩))) ?_
  rintro ⟨x, y, z⟩ ⟨inside, wall⟩
  have b := (corner x y z).1 inside
  have wall := (solid inside).1 wall
  have sheet : ∀ z : Int, z = -2 ∨ z = D.plates + 4 →
      Way (fun x y z => Inside (-3 - D.plates, -1 - D.rods, -2)
        (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z)
        (x, y, z) (-3 - D.plates, -1, -2) := by
    intro z hz
    refine ((way_x (a := x) (b := -3 - D.plates) fun t ht => ?_).trans
      (way_y (a := y) (b := -1) fun t ht => ?_)).trans
      (way_z (a := z) (b := -2) fun t ht => ?_)
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inr hz))
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inr hz))
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inl ⟨rfl, rfl⟩))
  by_cases down : ∃ t, t ≤ z ∧ (D.hollow x y t ∨ extra D.plates c x y t)
  · obtain ⟨t, tz, ht⟩ := down
    refine Way.trans (way_z (a := z) (b := D.plates + 4) fun u hu => ?_) (sheet _ (.inr rfl))
    have zu : z ≤ u := by
      clear wall ht
      omega
    exact good ((corner _ _ _).2 (by omega)) fun h => wall (open_between D c room ht h tz zu)
  · refine Way.trans (way_z (a := z) (b := -2) fun u hu => ?_) (sheet _ (.inl rfl))
    exact good ((corner _ _ _).2 (by omega)) fun h => down ⟨u, by omega, h⟩

theorem prize_made {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))}
    {gate plug : Fin c → V} (h : Numbered code N F gate plug) : (prizeBox code N F c).Made := by
  have sound := plan_sound h.lt h.small
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  have corner : ∀ x y z : Int, Inside (prizeBox code N F c).lo (prizeBox code N F c).hi x y z ↔
      -3 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  refine ⟨frame_walls (plan code N F) c room, ?_, ?_, fun x y z no => .inl fun yes => no yes⟩
  · rintro ((i | r) | p)
    · have := h.lt i
      exact armed_whole (plan code N F) c (code i) (by omega) (by omega)
    · have := r.isLt
      exact rod_whole (plan code N F) sound r.val (by omega) (by omega)
    · exact prize_whole N p.val
  · rintro ((i | r) | p) x y z k
    · have := h.lt i
      rcases k with k | k
      · obtain ⟨hy, h1, h2, h3, h4, -⟩ := k
        exact (corner _ _ _).2 (by omega)
      · simp only [arm] at k
        exact (corner _ _ _).2 (by omega)
    · have := r.isLt
      have := rod_box (plan code N F) r.val (by omega) (by omega) sound x y z k
      exact (corner _ _ _).2 (by omega)
    · have := p.isLt
      have k : prize N p.val x y z := k
      simp only [prize] at k
      exact (corner _ _ _).2 (by omega)
--END
end FreeThePrize
