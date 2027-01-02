-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A

namespace ThickRope
open Motion

variable {P V K : Type}

/-! ### A ring on a rope -/

/-- Whether the rope may run on to the next place, given the places where it lies already. -/
abbrev Law (V : Type) := V → List V → Prop

/-- The rope is so thick that each place has room for it once. -/
def Thick : Law V := fun w l => w ∉ l

/-- A rope that starts at `b` and lies along the listed places. The newest place comes first. -/
inductive Laid (door : V → V → Prop) (law : Law V) (b : V) : List V → Prop
  | start : Laid door law b [b]
  | pay {v w l} : Laid door law b (v :: l) → door v w → law w (v :: l) →
      Laid door law b (w :: v :: l)

/-- Places with doors between them, the hole where the rope comes in, and a sign at each place. -/
structure Room (V P : Type) where
  door : V → V → Prop
  both : ∀ v w, door v w → door w v
  hole : V
  sign : V → P

/-- **A ring on a rope.** The rope comes out of a hole and its other end is tied to the ring. It can
be pulled out until it runs through `L` doors. The ring takes the rope along to the next place, or
it goes back and the rope is pulled in behind it. One sees the sign at the place of the ring. -/
def tether (R : Room V P) (law : Law V) (L : Nat) : Mech P where
  State := {l : List V // Laid R.door law R.hole l ∧ l.length ≤ L + 1}
  step s t := (∃ w, t.1 = w :: s.1) ∨ ∃ w, s.1 = w :: t.1
  look s := R.sign (s.1.headD R.hole)

/-- Every move can be reversed. -/
def Reversible (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- Every position is reached from every other one. -/
def Connected (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- A round tour. It visits at least three positions, none of them twice, and then one more move
leads back to its start. -/
def Loop (Z : Puzzle P) : Prop :=
  ∃ b p l, Laid Z.move Thick b (p :: l) ∧ 2 ≤ l.length ∧ Z.move p b

section laid
variable {door : V → V → Prop} {law : Law V} {b : V}

theorem Laid.ne_nil {l : List V} (h : Laid door law b l) : l ≠ [] := by
  cases h <;> simp

/-- What is left when the rope is pulled in. -/
theorem Laid.suffix {n : List V} {v : V} : ∀ {m : List V}, Laid door law b (m ++ v :: n) →
    Laid door law b (v :: n)
  | [], h => h
  | [_], h => by cases h with | pay h _ _ => exact h
  | _ :: x :: m, h => by
    cases h with | pay h _ _ => exact Laid.suffix (m := x :: m) h

theorem Laid.nodup {l : List V} (h : Laid door Thick b l) : l.Nodup := by
  induction h with
  | start => simp
  | pay _ _ n ih => exact List.nodup_cons.2 ⟨n, ih⟩

/-- The part of a thick rope from one of its places on. -/
theorem Laid.prefix {n : List V} {v : V} : ∀ {m : List V}, Laid door Thick b (m ++ v :: n) →
    Laid door Thick v (m ++ [v])
  | [], _ => .start
  | [_], h => by
    cases h with
    | pay _ d n => exact .pay .start d fun h => n (by rw [List.mem_singleton.1 h]; simp)
  | _ :: x :: m, h => by
    cases h with
    | pay h d n =>
      refine .pay (Laid.prefix (m := x :: m) h) d fun h => n ?_
      have h : _ ∈ (x :: m) ++ [v] := h
      show _ ∈ (x :: m) ++ v :: _
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self _ _)

theorem Laid.last {l : List V} (h : Laid door law b l) : ∃ m, l = m ++ [b] := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | @pay v w l _ _ _ ih =>
    obtain ⟨m, e⟩ := ih
    exact ⟨w :: m, by rw [e]; rfl⟩

theorem nodup_length {all : List V} : ∀ {l : List V}, l.Nodup → (∀ x ∈ l, x ∈ all) →
    l.length ≤ all.length := by
  intro l
  induction l generalizing all with
  | nil => intro _ _; exact Nat.zero_le _
  | cons x l ih =>
    intro n h
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    obtain ⟨s, t, e⟩ := List.append_of_mem (h x (List.mem_cons_self _ _))
    have := ih (all := s ++ t) n2 (by
      intro y hy
      have m := h y (List.mem_cons_of_mem _ hy)
      rw [e] at m
      rcases List.mem_append.1 m with m | m
      · exact List.mem_append_left _ m
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (m ▸ hy) n1
        · exact List.mem_append_right _ m)
    rw [e]
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

end laid

theorem tether_fair (R : Room V P) (law : Law V) (L : Nat) : (tether R law L).Fair :=
  fun _ _ h => h.symm

/-! #### A puzzle without a loop is a ring on a rope -/

/-- The puzzle itself as a room. -/
def Room.of (Z : Puzzle P) (rev : Reversible Z) (b : P) : Room P P := ⟨Z.move, rev, b, id⟩

theorem one_rope {Z : Puzzle P} [Listed P] (rev : Reversible Z) (con : Connected Z)
    (none : ¬ Loop Z) (b : P) : (tether (Room.of Z rev b) Thick (size P)).Is Z := by
  have short : ∀ l, Laid Z.move Thick b l → l.length ≤ size P + 1 := fun l h =>
    Nat.le_succ_of_le (nodup_length h.nodup fun x _ => Listed.complete x)
  constructor
  · intro p
    obtain ⟨k, r⟩ := con b p
    have : ∃ l, Laid Z.move Thick b (p :: l) := by
      induction r with
      | stay => exact ⟨[], .start⟩
      | @move _ q r _ m ih =>
        obtain ⟨l, h⟩ := ih
        by_cases old : r ∈ q :: l
        · obtain ⟨s, t, e⟩ := List.append_of_mem old
          rw [e] at h
          exact ⟨t, h.suffix⟩
        · exact ⟨_, .pay h m old⟩
    obtain ⟨l, h⟩ := this
    exact ⟨⟨p :: l, h, short _ h⟩, rfl⟩
  · intro s k q
    constructor
    · intro ⟨t, p, e⟩
      rw [← e]
      clear e
      have go : ∀ u v, (tether (Room.of Z rev b) Thick (size P)).step u v →
          Z.move ((tether (Room.of Z rev b) Thick (size P)).look u)
            ((tether (Room.of Z rev b) Thick (size P)).look v) := by
        have up : ∀ (u v : List P) w, Laid Z.move Thick b v → u ≠ [] → v = w :: u →
            Z.move (u.headD b) (v.headD b) := by
          intro u v w h ne e
          rw [e] at h ⊢
          cases h with
          | start => exact absurd rfl ne
          | pay _ d _ => exact d
        intro u v h
        rcases h with ⟨w, h⟩ | ⟨w, h⟩
        · exact up _ _ w v.2.1 u.2.1.ne_nil h
        · exact rev _ _ (up _ _ w u.2.1 v.2.1.ne_nil h)
      induction p with
      | stay => exact .stay
      | @still k b c _ h e _ =>
        exact absurd (go _ _ h) (by rw [e]; exact Z.changes _)
      | @turn k b c _ h _ ih => exact .move ih (go _ _ h)
    · intro r
      induction r with
      | stay => exact ⟨s, .stay, rfl⟩
      | @move k p q _ m ih =>
        obtain ⟨⟨t, h, len⟩, r, e⟩ := ih
        have diff : q ≠ p := fun x => Z.changes p (by rw [x] at m; exact m)
        obtain ⟨v, l, et⟩ := List.exists_cons_of_ne_nil h.ne_nil
        subst et
        have e : v = p := e
        subst e
        by_cases old : q ∈ v :: l
        · rcases List.mem_cons.1 old with old | old
          · exact absurd old diff
          · obtain ⟨a, c, el⟩ := List.append_of_mem old
            subst el
            cases a with
            | nil =>
              have h' : Laid Z.move Thick b (q :: c) := Laid.suffix (m := [v]) h
              exact ⟨⟨q :: c, h', short _ h'⟩, .turn r (.inr ⟨v, rfl⟩) diff, rfl⟩
            | cons x a =>
              refine absurd ⟨q, v, x :: a ++ [q], ?_, ?_, m⟩ none
              · exact Laid.prefix (m := v :: x :: a) h
              · simp
        · have h' : Laid Z.move Thick b (q :: v :: l) := .pay h m old
          exact ⟨⟨_, h', short _ h'⟩, .turn r (.inl ⟨q, rfl⟩) diff, rfl⟩

end ThickRope
