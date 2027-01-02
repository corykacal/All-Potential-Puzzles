-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `PlatesOnRods.lean`, `LoopsKept.lean`, `UniversalPuzzle.lean` and `NoIdleLoops.lean`, in this
order.

Different ways to solve stay different in the solid box.

`PlatesOnRods.lean` turns every list of short rules into a closed box of loose solid blocks, with one
plate for every piece and one rod for every rule. It counts moves and says nothing about loops. This
file says when two plays of the box are the same up to small changes.

Small changes. A slide that is undone at once may be inserted or deleted. And when four full
arrangements stand around a square, with one slide of one part between neighbours, the play may take
the other way around the square. The two slides may belong to two parts, or to the two directions of
one rod.

What is proved:

* `same_plays`. Two plays of the box with the same ends can be changed into each other exactly when
  the walks of their plates can, in the set of legal positions. So the solid box has exactly the
  loops of its rules, and the rods add none.
* `exact_box`. If the rules make an exact machine in the sense of `NoIdleLoops.lean`, then the solid
  box is exact too. This word is defined in `BoxExact`. Two plays with the same ends can then be
  changed into each other exactly when they tell the same solution after moves that are undone at
  once are removed.
* `exact_box_iff_undoable`. A finite puzzle has such a closed box of connected blocks exactly when
  each of its moves can be undone.
* `two_orders` and `idle_loop`. Other boxes of plates and rods do not have this property. Two plates
  without a rod can be pushed in two orders. These are one play up to small changes, and they tell
  two solutions. Three plates that are never all in the same place, with two rods, have a play that
  returns to its start and cannot be changed into waiting. If only the first plate is read, this play
  tells one move and its undoing.

How the proof works. A full arrangement is the same as a list of bits, one for every plate and two
for every rod, and a slide of a part is the change of one bit (`next_move`). The rods satisfy the
conditions `Tight` of `LoopsKept.lean` (`rods_tight`). Over each legal position the rods have places,
these places are joined, and they make no loops. Before and after a push of a plate some places fit,
and they are joined. At the four corners of a legal square some places fit. Rules that name a piece
in both positions are included. Their rods are free.

Not covered. The parts slide one at a time by whole cubes and never turn. That continuous sliding has
the same loops is a written argument and is not in this file.
-/

namespace SolidLoops

open PlatesOnRods (Box Place Slide Near Rule Allowed Sharp choice place bit Holds Meets build
  bit_of fits_iff)
open UniversalPuzzle (Puzzle OneMove)
open LoopsKept (look seen Full Aim)
open NoIdleLoops (Same swap Solution)

variable {S S' P V H I : Type}

/-! ### Plays and small changes -/

/-- A play from `a` to `b`. The list holds the states after `a`, one after the other. All states
satisfy `L`, and `N` says which single steps there are. -/
inductive Tour (L : S → Prop) (N : S → S → Prop) : S → List S → S → Prop
  | stay {a} : L a → Tour L N a [] a
  | step {a b c l} : L a → N a b → Tour L N b l c → Tour L N a (b :: l) c

/-- Small changes of a play. A step that is undone at once may be inserted or deleted. And when
`a`, `b`, `d`, `c` are four states around a square with one step between neighbours, the play may
pass from `a` to `d` through `c` and not through `b`. -/
inductive Bend (L : S → Prop) (N : S → S → Prop) : S → List S → List S → Prop
  | refl (a l) : Bend L N a l l
  | symm {a l m} : Bend L N a l m → Bend L N a m l
  | trans {a l m n} : Bend L N a l m → Bend L N a m n → Bend L N a l n
  | later {a b l m} : L b → N a b → Bend L N b l m → Bend L N a (b :: l) (b :: m)
  | back {a b} (l) : L b → N a b → Bend L N a (b :: a :: l) l
  | square {a b c d} (l) : L b → L c → L d → N a b → N b d → N a c → N c d →
      Bend L N a (b :: d :: l) (c :: d :: l)

open Classical in
/-- What a play tells when `f` is what the states show. Every change is written down as the pair of
the readings before and after it. -/
noncomputable def told (f : S → P) : S → List S → List (P × P)
  | _, [] => []
  | a, b :: l => (if f b = f a then [] else [(f a, f b)]) ++ told f b l

section General

variable {L : S → Prop} {N : S → S → Prop} {L' : S' → Prop} {N' : S' → S' → Prop}
variable {a b : S} {l m : List S}

theorem Tour.first (h : Tour L N a l b) : L a := by cases h <;> assumption

theorem Tour.last (h : Tour L N a l b) : L b := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Tour.map (f : S → S') (ok : ∀ a, L a → L' (f a))
    (go : ∀ a b, L a → L b → N a b → N' (f a) (f b)) (h : Tour L N a l b) :
    Tour L' N' (f a) (l.map f) (f b) := by
  induction h with
  | stay h => exact .stay (ok _ h)
  | step h n t ih => exact .step (ok _ h) (go _ _ h t.first n) ih

theorem Bend.map (f : S → S') (ok : ∀ a, L a → L' (f a))
    (go : ∀ a b, L a → L b → N a b → N' (f a) (f b)) (h : Bend L N a l m) :
    L a → Bend L' N' (f a) (l.map f) (m.map f) := by
  induction h with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | later hb n _ ih => exact fun h => .later (ok _ hb) (go _ _ h hb n) (ih hb)
  | back l hb n => exact fun h => .back _ (ok _ hb) (go _ _ h hb n)
  | square l hb hc hd n1 n2 n3 n4 =>
    exact fun h => .square _ (ok _ hb) (ok _ hc) (ok _ hd) (go _ _ h hb n1) (go _ _ hb hd n2)
      (go _ _ h hc n3) (go _ _ hc hd n4)

/-- A translation that is undone on legal states is undone on plays. -/
theorem Tour.same {f : S → S} (e : ∀ a, L a → f a = a) (h : Tour L N a l b) : l.map f = l := by
  induction h with
  | stay _ => rfl
  | step _ _ t ih => rw [List.map_cons, ih, e _ t.first]

theorem told_map (f : S → P) (g : S' → S) : ∀ (l : List S') (a : S'),
    told f (g a) (l.map g) = told (fun s => f (g s)) a l
  | [], _ => rfl
  | b :: l, a => by simp only [List.map_cons, told, told_map f g l b]

end General

/-! ### The same notions in the files on logic -/

theorem tour_walk {L : (I → Bool) → Prop} {s t l} :
    Tour L OneMove s l t ↔ LoopsKept.Walk L s l t := by
  constructor
  · intro h
    induction h with
    | stay h => exact .stop h
    | step h n _ ih => exact .move h n ih
  · intro h
    induction h with
    | stop h => exact .stay h
    | move h n _ ih => exact .step h n ih

theorem tour_idle {L : (I → Bool) → Prop} {s t l} :
    Tour L OneMove s l t ↔ NoIdleLoops.Walk L s l t := by
  constructor
  · intro h
    induction h with
    | stay h => exact .stay h
    | step h n _ ih => exact .step h n ih
  · intro h
    induction h with
    | stay h => exact .stay h
    | step h n _ ih => exact .step h n ih

theorem bend_idle {L : (I → Bool) → Prop} {s l m} :
    Bend L OneMove s l m ↔ NoIdleLoops.Deform L s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later h n _ ih => exact .later h n ih
    | back _ h n => exact .back _ h n
    | square _ h1 h2 h3 a b c d => exact .square _ h1 h2 h3 a b c d
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later h n _ ih => exact .later h n ih
    | back _ h n => exact .back _ h n
    | square _ h1 h2 h3 a b c d => exact .square _ h1 h2 h3 a b c d

theorem flip_flip (s : I → Bool) (i : I) : LoopsKept.Flip i s (NoIdleLoops.flip s i) := by
  refine ⟨?_, fun j n => NoIdleLoops.put_other _ _ n⟩
  unfold NoIdleLoops.flip
  rw [NoIdleLoops.put_same]
  cases s i <;> simp

theorem bend_deform {L : (I → Bool) → Prop} {s l m} (hs : L s) :
    Bend L OneMove s l m ↔ LoopsKept.Deform L s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact (ih hs).symm
    | trans _ _ ih1 ih2 => exact (ih1 hs).trans (ih2 hs)
    | later h n _ ih => exact .cons h n (ih h)
    | back _ h n => exact .back _ h n
    | @square a b c d l h1 h2 h3 n1 n2 n3 n4 =>
      rcases NoIdleLoops.square_kinds n1 n2 n3 n4 with e | e | ⟨i, j, ne, e1, e2, e3, e4⟩
      · rw [e]; exact .refl _ _
      · subst e
        exact (LoopsKept.Deform.back _ h1 n1).trans (LoopsKept.Deform.back _ h2 n3).symm
      · refine .square (i := i) (j := j) l ne h1 h3 h2 ?_ ?_ ?_ ?_
        · rw [e1]; exact flip_flip _ _
        · rw [e3, e1]; exact flip_flip _ _
        · rw [e2]; exact flip_flip _ _
        · rw [e4, e2]; exact flip_flip _ _
  · intro h
    clear hs
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons h n _ ih => exact .later h n ih
    | back _ h n => exact .back _ h n
    | square _ _ hy hz hu f g f' g' => exact .square _ hy hu hz ⟨_, f⟩ ⟨_, g⟩ ⟨_, f'⟩ ⟨_, g'⟩

/-! ### The places of a rod -/

theorem in_list {α : Type} {o : Option α} {l : α} : l ∈ o.toList ↔ o = some l := by
  cases o <;> simp [Option.toList, eq_comm]

variable {F : List (Rule I)}

/-- Choice `k` of rule `r` is met. If the rule names a piece in both positions, its rod has no arms
and every choice counts as met. -/
def Met (F : List (Rule I)) (x : I → Bool) (r : Fin F.length) (k : Fin 3) : Prop :=
  F.get r ≠ [] ∧ (Sharp (F.get r) → ∃ l, choice (F.get r) k.val = some l ∧ x l.1 = l.2)

theorem use_pick (p q : Bool) : PlatesOnRods.use (p, q) = (LoopsKept.pick p q).val := by
  cases p <;> cases q <;> rfl

theorem met_allowed {x : I → Bool} {r : Fin F.length} {p q : Bool} :
    Allowed (F.get r) x (p, q) ↔ Met F x r (LoopsKept.pick p q) := by
  unfold Allowed Met
  rw [use_pick]

theorem short_get (small : ∀ c, c ∈ F → c.length ≤ 3) (r : Fin F.length) :
    (F.get r).length ≤ 3 := small _ (List.get_mem F r.val r.isLt)

theorem meets_met (small : ∀ c, c ∈ F → c.length ≤ 3) {x : I → Bool} :
    Meets F x ↔ ∀ r, ∃ k, Met F x r k := by
  constructor
  · intro h r
    obtain ⟨⟨p, q⟩, ok⟩ := PlatesOnRods.holds_allowed (short_get small r)
      (h _ (List.get_mem F r.val r.isLt))
    exact ⟨_, met_allowed.1 ok⟩
  · intro h c hc
    obtain ⟨r, rfl⟩ := List.get_of_mem hc
    obtain ⟨k, hk⟩ := h r
    have : ∃ p q, LoopsKept.pick p q = k := by
      revert k
      intro k _
      match k with
      | 0 => exact ⟨false, false, rfl⟩
      | 1 => exact ⟨true, false, rfl⟩
      | 2 => exact ⟨false, true, rfl⟩
    obtain ⟨p, q, rfl⟩ := this
    exact PlatesOnRods.allowed_holds (met_allowed.2 hk)

theorem met_edge (small : ∀ c, c ∈ F → c.length ≤ 3) {x y : I → Bool} (hx : Meets F x)
    (hy : Meets F y) (m : OneMove x y) (r : Fin F.length) : ∃ k, Met F x r k ∧ Met F y r k := by
  have mem := List.get_mem F r.val r.isLt
  obtain ⟨⟨p, q⟩, a, b⟩ := PlatesOnRods.allowed_shared (short_get small r) m (hx _ mem) (hy _ mem)
  exact ⟨_, met_allowed.1 a, met_allowed.1 b⟩

/-- One choice of every rule is met at all four corners of a legal square. -/
theorem met_square (small : ∀ c, c ∈ F → c.length ≤ 3) {x y z u : I → Bool} {i j : I} (n : i ≠ j)
    (hx : Meets F x) (hy : Meets F y) (hz : Meets F z) (hu : Meets F u) (f : LoopsKept.Flip i x y)
    (g : LoopsKept.Flip j y z) (f' : LoopsKept.Flip j x u) (r : Fin F.length) :
    ∃ k, Met F x r k ∧ Met F y r k ∧ Met F z r k ∧ Met F u r k := by
  have ne : F.get r ≠ [] := ((meets_met small).1 hx r).choose_spec.1
  by_cases sharp : Sharp (F.get r)
  · -- the choices of this one rule, as a family of rules of LoopsKept
    let rule : Unit → Fin 3 → List (I × Bool) := fun _ k => (choice (F.get r) k.val).toList
    have mem : ∀ k l, l ∈ rule () k → choice (F.get r) k.val = some l := fun _ _ h =>
      in_list.1 h
    have S : LoopsKept.Sharp rule := fun _ v k k' a b =>
      sharp v (PlatesOnRods.choice_mem (mem _ _ a)) (PlatesOnRods.choice_mem (mem _ _ b))
    have W : ∀ s, Meets F s → LoopsKept.Written rule s := by
      intro s hs _
      obtain ⟨k, _, h⟩ := (meets_met small).1 hs r
      obtain ⟨l, a, b⟩ := h sharp
      exact ⟨k, l, in_list.2 a, b⟩
    have back : ∀ s k, LoopsKept.Holds rule s () k → Met F s r k := fun s k ⟨l, a, b⟩ =>
      ⟨ne, fun _ => ⟨l, mem _ _ a, b⟩⟩
    obtain ⟨k, a, b, c, d⟩ := LoopsKept.common_square S n (W _ hx) (W _ hy) (W _ hz) (W _ hu) f g f' ()
    exact ⟨k, back _ _ a, back _ _ b, back _ _ c, back _ _ d⟩
  · have all : ∀ s, Met F s r 0 := fun s => ⟨ne, fun h => absurd h sharp⟩
    exact ⟨0, all _, all _, all _, all _⟩

instance : LoopsKept.Listed (Fin n) := ⟨LoopsKept.fins n, LoopsKept.fins_complete n⟩

/-- **The rods add no loops and lose none.** Over every legal position of the plates the rods can go
from any places to any others, in one way up to small changes. The same holds for the places that
fit before and after a push of a plate. And some places fit at all corners of a legal square. -/
theorem rods_tight (small : ∀ c, c ∈ F → c.length ≤ 3) :
    LoopsKept.Tight (Meets F) fun x => Aim (Met F x) := by
  have R := LoopsKept.rod_pointer (Q := Fin F.length)
  refine ⟨fun x h ok => (meets_met small).2 (R.fit _ h ok),
    fun x hx => R.fill _ ((meets_met small).1 hx), fun x => R.joined _,
    fun x _ _ _ _ k l => LoopsKept.no_loops (R.major _) k l, ?_, ?_, ?_⟩
  · intro x y hx hy m
    obtain ⟨h, k⟩ := R.fill _ (met_edge small hx hy m)
    exact ⟨h, (R.both _ _ h).1 k⟩
  · intro x y h g _ a b
    obtain ⟨c, w⟩ := R.joined _ h g ((R.both _ _ h).2 a) ((R.both _ _ g).2 b)
    exact ⟨c, w.mono fun k => (R.both _ _ k).1⟩
  · intro x y z u i j n hx hy hz hu f g f' _
    obtain ⟨h, k⟩ := R.fill _ (met_square small n hx hy hz hu f g f')
    have k1 := (R.both _ _ h).1 k
    have k2 := (R.both _ _ h).1 k1.2
    exact ⟨h, k1.1, k2.1, (R.both _ _ h).1 k2.2⟩

/-! ### The solid box and its bits -/

/-- One part of the box slides by one cube. -/
def Next {Q : Type} (a b : Q → Place) : Prop := ∃ p, Slide p a b

/-- The arrangement of a list of bits: one for every plate and two for every rod. -/
def arr {n : Nat} (s : I ⊕ Fin n × Bool → Bool) : I ⊕ Fin n → Place :=
  place (fun i => s (.inl i)) fun r => (s (.inr (r, false)), s (.inr (r, true)))

/-- The bits of an arrangement. -/
def bits {n : Nat} (a : I ⊕ Fin n → Place) : I ⊕ Fin n × Bool → Bool
  | .inl i => decide ((a (.inl i)).2.1 = 1)
  | .inr (r, false) => decide ((a (.inr r)).1 = 1)
  | .inr (r, true) => decide ((a (.inr r)).2.2 = 1)

theorem decide_bit (b : Bool) : decide (bit b = 1) = b := by cases b <;> rfl

theorem bits_arr {n : Nat} (s : I ⊕ Fin n × Bool → Bool) : bits (arr s) = s := by
  funext p
  match p with
  | .inl i => exact decide_bit _
  | .inr (r, false) => exact decide_bit _
  | .inr (r, true) => exact decide_bit _

theorem near_bits {u v : Bool} {x y : Int} :
    Near (x, bit u, y) (x, bit v, y) ↔ v ≠ u := by
  cases u <;> cases v <;> simp [Near, bit] <;> omega

theorem near_rod {p q p' q' : Bool} :
    Near (bit p, 0, bit q) (bit p', 0, bit q') ↔ (p' ≠ p ∧ q' = q) ∨ (p' = p ∧ q' ≠ q) := by
  cases p <;> cases q <;> cases p' <;> cases q' <;> simp [Near, bit]

/-- A slide of one part is the change of one bit. -/
theorem next_move {n : Nat} {s t : I ⊕ Fin n × Bool → Bool} : Next (arr s) (arr t) ↔ OneMove s t := by
  have plate : ∀ i, arr t (.inl i) = arr s (.inl i) → t (.inl i) = s (.inl i) := fun i e =>
    PlatesOnRods.bit_inj (congrArg (fun d => d.2.1) e)
  have rod : ∀ r b, arr t (.inr r) = arr s (.inr r) → t (.inr (r, b)) = s (.inr (r, b)) := by
    intro r b e
    cases b
    · exact PlatesOnRods.bit_inj (congrArg (fun d => d.1) e)
    · exact PlatesOnRods.bit_inj (congrArg (fun d => d.2.2) e)
  constructor
  · rintro ⟨p, near, rest⟩
    cases p with
    | inl i =>
      refine ⟨.inl i, near_bits.1 near, fun q ne => ?_⟩
      match q with
      | .inl j => exact plate j (rest _ fun e => ne (by rw [Sum.inl.inj e]))
      | .inr (r, b) => exact rod r b (rest _ (by simp))
    | inr r =>
      have others : ∀ q, (∀ b, q ≠ .inr (r, b)) → t q = s q := by
        intro q ne
        match q with
        | .inl j => exact plate j (rest _ (by simp))
        | .inr (r', b) =>
          exact rod r' b (rest _ fun e => ne b (by rw [Sum.inr.inj e]))
      rcases near_rod.1 near with ⟨a, b⟩ | ⟨a, b⟩
      · refine ⟨.inr (r, false), a, fun q ne => ?_⟩
        by_cases e : q = .inr (r, true)
        · rw [e]; exact b
        · exact others q fun c => by cases c <;> assumption
      · refine ⟨.inr (r, true), b, fun q ne => ?_⟩
        by_cases e : q = .inr (r, false)
        · rw [e]; exact a
        · exact others q fun c => by cases c <;> assumption
  · rintro ⟨q, change, rest⟩
    match q with
    | .inl i =>
      refine ⟨.inl i, near_bits.2 change, fun p ne => ?_⟩
      cases p with
      | inl j =>
        show ((0 : Int), bit (t (.inl j)), (0 : Int)) = (0, bit (s (.inl j)), 0)
        rw [rest (.inl j) fun e => ne (by rw [Sum.inl.inj e])]
      | inr r =>
        show (bit (t (.inr (r, false))), (0 : Int), bit (t (.inr (r, true)))) =
          (bit (s (.inr (r, false))), 0, bit (s (.inr (r, true))))
        rw [rest _ (by simp), rest _ (by simp)]
    | .inr (r, b) =>
      refine ⟨.inr r, near_rod.2 ?_, fun p ne => ?_⟩
      · cases b
        · exact .inl ⟨change, rest _ (by simp)⟩
        · exact .inr ⟨rest _ (by simp), change⟩
      · cases p with
        | inl j =>
          show ((0 : Int), bit (t (.inl j)), (0 : Int)) = (0, bit (s (.inl j)), 0)
          rw [rest _ (by simp)]
        | inr r' =>
          have h : ∀ c, t (.inr (r', c)) = s (.inr (r', c)) := fun c =>
            rest _ fun e => ne (by rw [(Prod.mk.inj (Sum.inr.inj e)).1])
          show (bit (t (.inr (r', false))), (0 : Int), bit (t (.inr (r', true)))) =
            (bit (s (.inr (r', false))), 0, bit (s (.inr (r', true))))
          rw [h, h]

section Solid

variable {F : List (Rule (V ⊕ H))} {code : V ⊕ H → Nat} {N : Nat}

/-- The bits of the full arrangements. -/
def Good (F : List (Rule I)) : (I ⊕ Fin F.length × Bool → Bool) → Prop :=
  Full fun x => Aim (Met F x)

variable (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
  (small : ∀ c, c ∈ F → c.length ≤ 3)

include inj lt small

theorem good_fits (s : (V ⊕ H) ⊕ Fin F.length × Bool → Bool) (h : Good F s) :
    (build code N F).Fits (arr s) :=
  (fits_iff inj lt small _).2 ⟨_, _, rfl, fun r => met_allowed.2 (h r)⟩

theorem fits_good (a : (V ⊕ H) ⊕ Fin F.length → Place) (h : (build code N F).Fits a) :
    Good F (bits a) ∧ arr (bits a) = a := by
  obtain ⟨s, w, rfl, ok⟩ := (fits_iff inj lt small _).1 h
  have e : place s w = arr (n := F.length) fun
      | .inl i => s i
      | .inr (r, false) => (w r).1
      | .inr (r, true) => (w r).2 := rfl
  rw [e, bits_arr]
  exact ⟨fun r => met_allowed.1 (ok r), rfl⟩

theorem fits_next (a b : (V ⊕ H) ⊕ Fin F.length → Place) (ha : (build code N F).Fits a)
    (hb : (build code N F).Fits b) (h : Next a b) : OneMove (bits a) (bits b) := by
  rw [← (fits_good inj lt small a ha).2, ← (fits_good inj lt small b hb).2] at h
  exact next_move.1 h

/-- The plates of a tour of the box, without repetitions. -/
noncomputable def plates (a : (V ⊕ H) ⊕ Fin F.length → Place)
    (l : List ((V ⊕ H) ⊕ Fin F.length → Place)) : List (V ⊕ H → Bool) :=
  seen .inl (bits a) (l.map bits)

omit inj lt small in
/-- The positions of the plates. -/
def plate (a : (V ⊕ H) ⊕ Fin F.length → Place) : V ⊕ H → Bool := look .inl (bits a)

theorem tour_bits {a b l} (h : Tour (build code N F).Fits Next a l b) :
    LoopsKept.Walk (Good F) (bits a) (l.map bits) (bits b) :=
  tour_walk.1 (h.map bits (fun a h => (fits_good inj lt small a h).1) (fits_next inj lt small))

theorem bits_tour {a b l} (ha : (build code N F).Fits a) (hb : (build code N F).Fits b)
    (h : LoopsKept.Walk (Good F) (bits a) l (bits b)) :
    Tour (build code N F).Fits Next a (l.map arr) b := by
  have t := (tour_walk.2 h).map arr (good_fits inj lt small) fun _ _ _ _ m => next_move.2 m
  rwa [(fits_good inj lt small a ha).2, (fits_good inj lt small b hb).2] at t

theorem bits_back {a b l} (h : Tour (build code N F).Fits Next a l b) :
    (l.map bits).map arr = l := by
  have := h.same (f := fun a => arr (bits a)) fun a ha => (fits_good inj lt small a ha).2
  rwa [List.map_map]

/-- **The solid box has exactly the loops of its rules.** Take two plays of the box with the same
ends. One can be changed into the other by small changes exactly when the walks of their plates
can be changed into each other in the set of legal positions. -/
theorem same_plays {a b l m} (hl : Tour (build code N F).Fits Next a l b)
    (hm : Tour (build code N F).Fits Next a m b) :
    Bend (build code N F).Fits Next a l m ↔
      Bend (Meets F) OneMove (plate a) (plates a l) (plates a m) := by
  have S := LoopsKept.same_loops (rods_tight small)
  have good := (fits_good inj lt small a hl.first).1
  have one : Bend (build code N F).Fits Next a l m ↔
      Bend (Good F) OneMove (bits a) (l.map bits) (m.map bits) := by
    constructor
    · exact fun h => h.map bits (fun a h => (fits_good inj lt small a h).1)
        (fits_next inj lt small) hl.first
    · intro h
      have t := h.map arr (good_fits inj lt small) (fun _ _ _ _ m => next_move.2 m) good
      rwa [(fits_good inj lt small a hl.first).2, bits_back inj lt small hl,
        bits_back inj lt small hm] at t
  rw [one, bend_deform good]
  exact (S.loops (tour_bits inj lt small hl) (tour_bits inj lt small hm)).trans
    (bend_deform (S.fit _ good)).symm

end Solid

/-! ### Solid boxes that are exactly a puzzle -/

/-- The box with this reading of its shown parts is the puzzle `Z` with exactly its solutions and
exactly its loops. Every position can be shown. Every play tells a solution. Every solution is
told, move by move, by a play between any two full arrangements with the right readings. And two
plays with the same ends can be changed into each other exactly when they tell the same solution
up to moves that are undone at once. -/
structure BoxExact (B : Box V) (read : (V → Bool) → P) (Z : Puzzle P) : Prop where
  shown : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  sound : ∀ {a b l}, Tour B.Fits Next a l b →
    Solution Z (read (B.look a)) (told (fun c => read (B.look c)) a l) (read (B.look b))
  full : ∀ {a b w}, B.Fits a → B.Fits b → Solution Z (read (B.look a)) w (read (B.look b)) →
    ∃ l, Tour B.Fits Next a l b ∧ told (fun c => read (B.look c)) a l = w
  loops : ∀ {a b l m}, Tour B.Fits Next a l b → Tour B.Fits Next a m b →
    (Bend B.Fits Next a l m ↔
      Same swap (told (fun c => read (B.look c)) a l) (told (fun c => read (B.look c)) a m))

theorem told_solution (read : (I → Bool) → P) : ∀ (l : List (I → Bool)) (s : I → Bool),
    NoIdleLoops.solution read s l = told read s l
  | [], _ => rfl
  | t :: l, s => by
    simp only [NoIdleLoops.solution, NoIdleLoops.shows, told, told_solution read l t]

/-- Leaving out steps that change nothing visible does not change what is told. -/
theorem told_seen {J : Type} (e : V → J) (f : (V → Bool) → P) : ∀ (l : List (J → Bool)) (s : J → Bool),
    told f (look e s) (seen e s l) = told (fun t => f (look e t)) s l
  | [], _ => rfl
  | t :: l, s => by
    by_cases h : look e t = look e s
    · rw [LoopsKept.seen_same h, ← h, told_seen e f l t]
      simp only [told, h, if_true, List.nil_append]
    · rw [LoopsKept.seen_new h]
      simp only [told, told_seen e f l t]

/-- A position of the shown pieces when there are no hidden ones. -/
def up (x : I → Bool) : I ⊕ Empty → Bool := PlatesOnRods.join x fun e => e.elim

theorem up_look (s : I ⊕ Empty → Bool) : up (look .inl s) = s := by
  funext p
  cases p with
  | inl _ => rfl
  | inr e => exact e.elim

theorem meets_up {F : List (Rule I)} {x : I → Bool} : Meets (F.map PlatesOnRods.lift) (up x) ↔ Meets F x :=
  PlatesOnRods.lift_written

theorem meets_look {F : List (Rule I)} {s : I ⊕ Empty → Bool} :
    Meets (F.map PlatesOnRods.lift) s ↔ Meets F (look .inl s) := by
  have h := meets_up (F := F) (x := look .inl s)
  rwa [up_look] at h

theorem move_up {x y : I → Bool} (m : OneMove x y) : OneMove (up x) (up y) := by
  obtain ⟨i, a, b⟩ := m
  refine ⟨.inl i, a, fun j n => ?_⟩
  cases j with
  | inl j => exact b j fun e => n (by rw [e])
  | inr e => exact e.elim

theorem move_look {s t : I ⊕ Empty → Bool} (m : OneMove s t) :
    OneMove (look .inl s) (look .inl t) := by
  obtain ⟨i, a, b⟩ := m
  cases i with
  | inl i => exact ⟨i, a, fun j n => b _ fun e => n (Sum.inl.inj e)⟩
  | inr e => exact e.elim

theorem small_lift {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ F.map PlatesOnRods.lift → c.length ≤ 3 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [PlatesOnRods.lift, List.length_map]
  exact small d hd

section Shown

variable [PlatesOnRods.Listed I]

/-- The box of a list of rules in which every plate is shown. -/
noncomputable abbrev openBox (F : List (Rule I)) : Box I := PlatesOnRods.box (F.map PlatesOnRods.lift)

/-- The positions that a play of this box shows, without repetitions. -/
noncomputable def views (F : List (Rule I)) (a : (openBox F).Part → Place)
    (l : List ((openBox F).Part → Place)) : List (I → Bool) :=
  (plates (F := F.map PlatesOnRods.lift) a l).map (look .inl)

/-- What the plates tell is what the box tells. -/
theorem box_tells (F : List (Rule I)) (read : (I → Bool) → P) (a : (openBox F).Part → Place)
    (l : List ((openBox F).Part → Place)) :
    told read ((openBox F).look a) (views F a l) = told (fun c => read ((openBox F).look c)) a l := by
  have h := told_map read (look (Sum.inl : I → I ⊕ Empty))
    (plates (F := F.map PlatesOnRods.lift) a l) (plate (F := F.map PlatesOnRods.lift) a)
  refine h.trans ?_
  unfold plates plate
  refine (told_seen (Sum.inl : I ⊕ Empty → (I ⊕ Empty) ⊕ Fin (F.map PlatesOnRods.lift).length × Bool)
    (fun s => read (look (Sum.inl : I → I ⊕ Empty) s)) _ _).trans ?_
  rw [told_map _ bits]
  rfl

variable {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3)
include small

theorem box_fits {a} (ha : (openBox F).Fits a) : Meets F ((openBox F).look a) :=
  meets_look.1 ((LoopsKept.same_loops (rods_tight (small_lift small))).fit _
    (fits_good PlatesOnRods.number_inj PlatesOnRods.number_lt (small_lift small) a ha).1)

theorem box_position {x : I → Bool} (hx : Meets F x) :
    ∃ a, (openBox F).Fits a ∧ (openBox F).look a = x := by
  obtain ⟨s, hs, es⟩ := (LoopsKept.same_loops (rods_tight (small_lift small))).fill _
    (meets_up.2 hx)
  refine ⟨arr s, good_fits PlatesOnRods.number_inj PlatesOnRods.number_lt (small_lift small) s hs, ?_⟩
  show look .inl (look .inl (bits (arr s))) = x
  rw [bits_arr, es]
  rfl

theorem box_walk {a b l} (h : Tour (openBox F).Fits Next a l b) :
    Tour (Meets F) OneMove ((openBox F).look a) (views F a l) ((openBox F).look b) :=
  (tour_walk.2 ((LoopsKept.same_loops (rods_tight (small_lift small))).play
    (tour_bits PlatesOnRods.number_inj PlatesOnRods.number_lt (small_lift small) h))).map (look .inl)
      (fun _ => meets_look.1) fun _ _ _ _ => move_look

/-- Every walk through legal positions is played by the box, from any places of the rods to any
others. -/
theorem box_play {a b l} (ha : (openBox F).Fits a) (hb : (openBox F).Fits b)
    (h : Tour (Meets F) OneMove ((openBox F).look a) l ((openBox F).look b)) :
    ∃ k, Tour (openBox F).Fits Next a k b ∧ views F a k = l := by
  have short := small_lift small
  have inj := PlatesOnRods.number_inj (I := I ⊕ Empty)
  have lt := PlatesOnRods.number_lt (I := I ⊕ Empty)
  have t := tour_walk.1 (h.map up (fun _ => meets_up.2) fun _ _ _ _ => move_up)
  have e : ∀ c, up ((openBox F).look c) = plate (F := F.map PlatesOnRods.lift) c :=
    fun c => up_look (plate (F := F.map PlatesOnRods.lift) c)
  rw [e, e] at t
  obtain ⟨k, hk, ek⟩ := (LoopsKept.same_loops (rods_tight short)).lift
    (fits_good inj lt short a ha).1 (fits_good inj lt short b hb).1 t
  refine ⟨k.map arr, bits_tour inj lt short ha hb hk, ?_⟩
  have back : plates (F := F.map PlatesOnRods.lift) a (k.map arr) = l.map up := by
    unfold plates
    rw [List.map_map, ← ek]
    congr 1
    exact (List.map_congr_left fun s _ => bits_arr s).trans (List.map_id _)
  unfold views
  rw [back, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- Two plays of the box with the same ends can be changed into each other exactly when the walks
of their plates can. -/
theorem box_bend {a b l m} (hl : Tour (openBox F).Fits Next a l b)
    (hm : Tour (openBox F).Fits Next a m b) :
    Bend (openBox F).Fits Next a l m ↔
      Bend (Meets F) OneMove ((openBox F).look a) (views F a l) (views F a m) := by
  refine (same_plays PlatesOnRods.number_inj PlatesOnRods.number_lt (small_lift small) hl hm).trans ?_
  have la := box_fits small hl.first
  constructor
  · exact fun h => h.map (look .inl) (fun _ => meets_look.1) (fun _ _ _ _ => move_look)
      (meets_look.2 la)
  · intro h
    have t := h.map up (fun _ => meets_up.2) (fun _ _ _ _ => move_up) la
    have id : ∀ l : List (I ⊕ Empty → Bool), (l.map (look .inl)).map up = l := fun l => by
      rw [List.map_map]
      exact (List.map_congr_left fun s _ => up_look s).trans (List.map_id _)
    unfold views at t
    rw [id, id] at t
    have e : up ((openBox F).look a) = plate (F := F.map PlatesOnRods.lift) a :=
      up_look (plate (F := F.map PlatesOnRods.lift) a)
    rwa [e] at t

/-- **An exact machine gives an exact solid box.** There is one plate for every piece and one rod
for every rule. -/
theorem exact_box {read : (I → Bool) → P} {Z : Puzzle P} {d : Nat}
    (ex : NoIdleLoops.Exact (Meets F) read Z d) : BoxExact (openBox F) read Z := by
  refine ⟨fun p => ?_, fun {a b l} h => ?_, fun {a b w} ha hb h => ?_, fun {a b l m} hl hm => ?_⟩
  · obtain ⟨x, hx, e⟩ := ex.shown p
    obtain ⟨a, ha, ea⟩ := box_position small hx
    exact ⟨a, ha, by rw [ea, e]⟩
  · have t := ex.sound (tour_idle.1 (box_walk small h))
    rwa [told_solution, box_tells] at t
  · obtain ⟨l, hl, e, _⟩ := ex.full (box_fits small ha) (box_fits small hb) h
    obtain ⟨k, hk, ek⟩ := box_play small ha hb (tour_idle.2 hl)
    exact ⟨k, hk, by rw [← box_tells, ek, ← told_solution]; exact e⟩
  · rw [box_bend small hl hm, bend_idle, ex.loops (tour_idle.1 (box_walk small hl))
      (tour_idle.1 (box_walk small hm)), told_solution, told_solution, box_tells, box_tells]

end Shown

/-- A play that tells one move contains a step that makes this move. -/
theorem told_one {L : S → Prop} {N : S → S → Prop} {f : S → P} {p q : P} {a b l}
    (h : Tour L N a l b) : (p, q) ∈ told f a l →
      ∃ c d, L c ∧ L d ∧ N c d ∧ f c = p ∧ f d = q := by
  induction h with
  | stay _ => exact fun h => absurd h (List.not_mem_nil _)
  | @step a b c l ha n t ih =>
    intro h
    rcases List.mem_append.1 h with h | h
    · by_cases e : f b = f a
      · rw [if_pos e] at h; exact absurd h (List.not_mem_nil _)
      · rw [if_neg e] at h
        have e' := Prod.mk.inj (List.mem_singleton.1 h)
        exact ⟨a, b, ha, t.first, n, e'.1.symm, e'.2.symm⟩
    · exact ih h

/-- Solid parts can slide back, so every move of an exact box can be undone. -/
theorem undoable_of_exact {B : Box V} {read : (V → Bool) → P} {Z : Puzzle P}
    (ex : BoxExact B read Z) : Z.Undoable := by
  intro p q move
  obtain ⟨a, ha, ea⟩ := ex.shown p
  obtain ⟨b, hb, eb⟩ := ex.shown q
  obtain ⟨l, h, e⟩ := ex.full (w := [(p, q)]) ha hb
    (by rw [ea, eb]; exact .move move (.stay _))
  obtain ⟨c, d, hc, hd, ⟨part, slide⟩, ec, ed⟩ :=
    told_one (f := fun c => read (B.look c)) (p := p) (q := q) h (by rw [e]; exact List.mem_singleton.2 rfl)
  have t := ex.sound (.step hd ⟨part, PlatesOnRods.slide_symm slide⟩ (.stay hc))
  have ne : p ≠ q := fun e => Z.changes q (e ▸ move)
  have one : told (fun c => read (B.look c)) d [c] = [(q, p)] := by
    unfold told
    rw [if_neg (by rw [ec, ed]; exact ne), ec, ed]
    rfl
  rw [one, ec, ed] at t
  cases t with
  | move m _ => exact m

/-- **A finite puzzle is a solid box with the same loops exactly when its moves can be undone.**
The box is closed, every part is one connected block of unit cubes, and the parts are loose. Two
plays with the same ends can be changed into each other exactly when they tell the same solution
after moves that are undone at once are removed. -/
theorem exact_box_iff_undoable (P : Type) [UniversalPuzzle.Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (B : Box K) (_ : PlatesOnRods.Listed B.Part) (lo hi : Place)
      (read : (K → Bool) → P), B.Made lo hi ∧ BoxExact B read Z := by
  constructor
  · intro undo
    obtain ⟨K, lk, F, read, d, short, ex⟩ := (NoIdleLoops.exact_iff_undoable P start Z).1 undo
    let _ : PlatesOnRods.Listed K := ⟨lk.all, lk.complete⟩
    exact ⟨K, _, inferInstance, _, _, read,
      (PlatesOnRods.rules_box (F.map PlatesOnRods.lift) (small_lift short) (PlatesOnRods.lift_same F)).2.2.1,
      exact_box short ex⟩
  · rintro ⟨_, _, _, _, _, _, _, ex⟩
    exact undoable_of_exact ex

/-! ### Boxes for which the sentence fails -/

/-- Two plates without a rod. -/
noncomputable def twoPlates : Box (Fin 2) :=
  PlatesOnRods.box (V := Fin 2) (H := Empty) []

/-- **Two orders are one play.** Two plates can be pushed in one after the other in two orders. The
two plays can be changed into each other, and they tell two different solutions. -/
theorem two_orders : ∃ a b c d, Tour twoPlates.Fits Next a [b, d] d ∧
    Tour twoPlates.Fits Next a [c, d] d ∧ Bend twoPlates.Fits Next a [b, d] [c, d] ∧
    ¬ Same swap (told twoPlates.look a [b, d]) (told twoPlates.look a [c, d]) := by
  let st : Bool → Bool → ((Fin 2 ⊕ Empty) ⊕ Fin 0 × Bool → Bool) := fun p q => fun
    | .inl (.inl 0) => p
    | .inl (.inl 1) => q
    | .inr (r, _) => r.elim0
  have fit : ∀ p q, twoPlates.Fits (arr (st p q)) := fun p q =>
    good_fits PlatesOnRods.number_inj PlatesOnRods.number_lt
      (fun _ h => absurd h (List.not_mem_nil _)) _ fun r => r.elim0
  have m0 : ∀ q, Next (arr (st false q)) (arr (st true q)) := fun q =>
    next_move.2 ⟨.inl (.inl 0), by simp [st], fun
      | .inl (.inl 0), n => absurd rfl n
      | .inl (.inl 1), _ => rfl
      | .inr (r, _), _ => r.elim0⟩
  have m1 : ∀ p, Next (arr (st p false)) (arr (st p true)) := fun p =>
    next_move.2 ⟨.inl (.inl 1), by simp [st], fun
      | .inl (.inl 0), _ => rfl
      | .inl (.inl 1), n => absurd rfl n
      | .inr (r, _), _ => r.elim0⟩
  have l0 : ∀ p q, twoPlates.look (arr (st p q)) 0 = p := fun p _ => decide_bit p
  have l1 : ∀ p q, twoPlates.look (arr (st p q)) 1 = q := fun _ q => decide_bit q
  have ne : ∀ p q p' q', p ≠ p' ∨ q ≠ q' →
      twoPlates.look (arr (st p q)) ≠ twoPlates.look (arr (st p' q')) := by
    intro p q p' q' h e
    rcases h with h | h
    · exact h (by rw [← l0 p q, e, l0])
    · exact h (by rw [← l1 p q, e, l1])
  refine ⟨arr (st false false), arr (st true false), arr (st false true), arr (st true true),
    .step (fit _ _) (m0 _) (.step (fit _ _) (m1 _) (.stay (fit _ _))),
    .step (fit _ _) (m1 _) (.step (fit _ _) (m0 _) (.stay (fit _ _))),
    .square _ (fit _ _) (fit _ _) (fit _ _) (m0 _) (m1 _) (m1 _) (m0 _), fun h => ?_⟩
  have e := (NoIdleLoops.same_iff NoIdleLoops.swap_swap).1 h
  simp only [told, if_neg (ne _ _ _ _ (Or.inl (by decide : true ≠ false))),
    if_neg (ne _ _ _ _ (Or.inr (by decide : true ≠ false))), List.append_nil,
    List.singleton_append, NoIdleLoops.reduce] at e
  have push1 : ∀ x : (Fin 2 → Bool) × (Fin 2 → Bool), NoIdleLoops.push swap x [] = [x] := fun _ => rfl
  rw [push1, push1, NoIdleLoops.push_keep fun h => ne true true false false (Or.inl (by decide))
      (Prod.mk.inj h).2,
    NoIdleLoops.push_keep fun h => ne true true false false (Or.inl (by decide))
      (Prod.mk.inj h).2] at e
  have := (Prod.mk.inj (List.cons.inj e).1).2
  exact ne _ _ _ _ (Or.inl (by decide)) this

/-- Three plates are never all in the same place. -/
def mixed : List (Rule (Fin 3)) :=
  [[(0, true), (1, true), (2, true)], [(0, false), (1, false), (2, false)]]

theorem meets_mixed {x : Fin 3 → Bool} : Meets mixed x ↔ LoopsKept.Mixed x := by
  simp only [Meets, mixed, Holds, LoopsKept.Mixed, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- **An idle loop.** In the box with three plates and two rods there is a play that comes back to
its start and cannot be changed into waiting. If only the first plate is read, it tells nothing
after the moves that are undone at once are removed. -/
theorem idle_loop : ∃ a l, Tour (PlatesOnRods.box (mixed.map PlatesOnRods.lift)).Fits Next a l a ∧
    Same swap (told (fun c => (PlatesOnRods.box (mixed.map PlatesOnRods.lift)).look c 0) a l) [] ∧
    ¬ Bend (PlatesOnRods.box (mixed.map PlatesOnRods.lift)).Fits Next a l [] := by
  have small : ∀ c, c ∈ mixed → c.length ≤ 3 := by
    intro c hc
    simp only [mixed, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have R := LoopsKept.ring
  have R' := (tour_walk.2 R).map (L' := Meets mixed) (N' := OneMove) id
    (fun _ => meets_mixed.2) fun _ _ _ _ m => m
  rw [List.map_id] at R'
  obtain ⟨a, ha, ea⟩ := box_position small (meets_mixed.2 R.first)
  rw [← ea] at R'
  obtain ⟨k, hk, ek⟩ := box_play small ha ha R'
  refine ⟨a, k, hk, ?_, fun h => ?_⟩
  · have t := box_tells mixed (fun x : Fin 3 → Bool => x 0) a k
    rw [ek] at t
    rw [← t]
    have e0 : (openBox mixed).look a 0 = true := congrFun ea 0
    simp only [told, LoopsKept.spot, e0, if_true, List.nil_append, List.append_nil,
      Bool.true_eq_false, Bool.false_eq_true, if_false, List.singleton_append]
    exact .undo [] [] (true, false)
  · have b := (box_bend small hk (.stay ha)).1 h
    rw [ek] at b
    have b' := b.map (L' := LoopsKept.Mixed) (N' := OneMove) id (fun _ => meets_mixed.1)
      (fun _ _ _ _ m => m) (R'.first)
    have v : views mixed a [] = [] := rfl
    rw [List.map_id, v, ea] at b'
    have e := LoopsKept.turns_keep ((bend_deform R.first).1 b') R.first
    exact absurd e (by decide)

end SolidLoops

#print axioms SolidLoops.same_plays
#print axioms SolidLoops.exact_box
#print axioms SolidLoops.exact_box_iff_undoable
#print axioms SolidLoops.two_orders
#print axioms SolidLoops.idle_loop
