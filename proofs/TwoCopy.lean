/-!
Two copies of a rule turn a puzzle into a machine with the same solutions.

A puzzle here is a set of pieces that each have two positions, a list of legal
positions, and moves that change one piece at a time and stay legal.

A machine adds hidden pieces. A few small local rules decide which positions of
all its pieces are legal. Only the original pieces are read. Hidden moves are
free and visible moves are counted.

The machine in this file keeps two written copies of a proof that the visible
position is legal, and one on switch for each copy. At least one switch must be
on, and a copy that is switched on must be correct. While one copy holds the
visible position in place, the other can be rewritten one piece at a time.

`two_copies` proves that this machine is the same puzzle, under three
conditions on the written proofs. A correct proof exists only for a legal
position. Every legal position has one. Every legal move has a proof that is
correct before and after the move.

The same puzzle means two things. The readable positions are exactly the legal
ones. For every number k, and whatever the hidden pieces are doing at the start
and at the end, the machine can be played with exactly k visible moves if and
only if the puzzle has a solution with exactly k moves. Dead ends and shortest
solutions are therefore kept as well.

`written_rules` proves it for rules written as short lists of allowed choices.
The machine has 2 d + 2 hidden pieces and 2 m + 1 rules when one proof has d
pieces and m rules, and each rule grows by one piece.

This file covers the logic only. It does not cover solid parts, friction,
tolerance or how the rules are built from wood or plastic.
-/

namespace TwoCopy

variable {V H D I : Type}

/-! ### Puzzles, machines and what it means to be the same puzzle -/

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A solution of the puzzle with exactly `k` moves. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k y z} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- A play of the machine with exactly `k` visible moves. -/
inductive Play (L : (V → Bool) → (H → Bool) → Prop) (x : V → Bool) (h : H → Bool) :
    Nat → (V → Bool) → (H → Bool) → Prop
  | stay : L x h → Play L x h 0 x h
  | hidden {k y g g'} : Play L x h k y g → OneMove g g' → L y g' → Play L x h k y g'
  | visible {k y g z} : Play L x h k y g → OneMove y z → L z g → Play L x h (k + 1) z g

/-- The machine reads as the puzzle and has the same solutions of every length. -/
structure SamePuzzle (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  positions : ∀ x, R x ↔ ∃ h, L x h
  solutions : ∀ k x h y g, L x h → L y g → (Play L x h k y g ↔ Route R x k y)

theorem Route.finish {R : (V → Bool) → Prop} {x y k} (r : Route R x k y) : R y := by
  cases r <;> assumption

theorem Play.finish {L : (V → Bool) → (H → Bool) → Prop} {x h k y g}
    (p : Play L x h k y g) : L y g := by
  cases p <;> assumption

theorem Play.trans {L : (V → Bool) → (H → Bool) → Prop} {x h k y g m z f}
    (p : Play L x h k y g) (q : Play L y g m z f) : Play L x h (k + m) z f := by
  induction q with
  | stay _ => exact p
  | hidden _ move ok ih => exact .hidden ih move ok
  | visible _ move ok ih => exact .visible ih move ok

/-- Four facts about the hidden pieces are enough. -/
theorem same_of {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (fit : ∀ x h, L x h → R x) (fill : ∀ x, R x → ∃ h, L x h)
    (joined : ∀ x h g, L x h → L x g → Play L x h 0 x g)
    (shared : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h) : SamePuzzle R L := by
  refine ⟨fun x => ⟨fill x, fun ⟨h, a⟩ => fit x h a⟩, ?_⟩
  intro k x h y g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (fit _ _ a)
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (fit _ _ ok)
  · intro r
    induction r generalizing g with
    | stay _ => exact joined _ _ _ a b
    | move r m rz ih =>
      obtain ⟨f, fy, fz⟩ := shared _ _ r.finish rz m
      exact (Play.visible (ih f fy) m fz).trans (joined _ _ _ fz b)

/-! ### Rewriting several hidden pieces, one at a time -/

/-- A list of every piece. Its length is the number of pieces we pay for. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

open Classical in
/-- The pieces in `l` already moved from `h` to `g`. -/
noncomputable def mix (h g : I → Bool) (l : List I) (i : I) : Bool :=
  if i ∈ l then g i else h i

theorem mix_cons {h g : I → Bool} {a i : I} (l : List I) (ia : i ≠ a) :
    mix h g (a :: l) i = mix h g l i := by
  unfold mix
  by_cases il : i ∈ l
  · rw [if_pos il, if_pos (List.mem_cons_of_mem a il)]
  · rw [if_neg il, if_neg]
    intro m
    rcases List.mem_cons.1 m with e | e
    · exact ia e
    · exact il e

/-- If every mixture of two hidden settings is legal, hidden moves join them. -/
theorem cube [Listed H] {L : (V → Bool) → (H → Bool) → Prop} {x : V → Bool} {h g : H → Bool}
    (ok : ∀ f : H → Bool, (∀ i, f i = h i ∨ f i = g i) → L x f) : Play L x h 0 x g := by
  have mixed : ∀ l : List H, ∀ i, mix h g l i = h i ∨ mix h g l i = g i := by
    intro l i
    unfold mix
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have walk : ∀ l : List H, Play L x h 0 x (mix h g l) := by
    intro l
    induction l with
    | nil =>
      have e : mix h g [] = h := by
        funext i
        simp [mix]
      rw [e]
      exact .stay (ok h fun i => Or.inl rfl)
    | cons a l ih =>
      by_cases same : mix h g (a :: l) a = mix h g l a
      · have e : mix h g (a :: l) = mix h g l := by
          funext i
          by_cases ia : i = a
          · rw [ia]; exact same
          · exact mix_cons l ia
        rw [e]
        exact ih
      · refine .hidden ih ⟨a, same, ?_⟩ (ok _ (mixed _))
        intro j ja
        exact mix_cons l ja
  have e : mix h g Listed.all = g := by
    funext i
    simp [mix, Listed.complete i]
  rw [← e]
  exact walk _

/-! ### The machine with two copies -/

/-- The hidden pieces: an on switch for each copy and the pieces of each copy. -/
abbrev Hid (D : Type) := Bool ⊕ (Bool × D)

/-- One switch is on, and every copy that is on is correct. -/
def Machine (Good : (V → Bool) → (D → Bool) → Prop) (x : V → Bool) (h : Hid D → Bool) : Prop :=
  (h (.inl false) = true ∨ h (.inl true) = true) ∧
  ∀ c, h (.inl c) = true → Good x (fun d => h (.inr (c, d)))

/-- Both switches on, with `p` in copy `a` and `q` in the other copy. -/
def pack (a : Bool) (p q : D → Bool) : Hid D → Bool
  | .inl _ => true
  | .inr (c, d) => if c = a then p d else q d

instance [Listed D] : Listed (Hid D) where
  all := [.inl false, .inl true] ++
    (Listed.all.map fun d => .inr (false, d)) ++ (Listed.all.map fun d => .inr (true, d))
  complete := by
    intro i
    rcases i with c | ⟨c, d⟩
    · cases c <;> simp
    · cases c <;> simp [Listed.complete d]

theorem machine_of_on {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool} {h : Hid D → Bool}
    (c : Bool) (on : h (.inl c) = true)
    (good : ∀ b, h (.inl b) = true → Good x (fun d => h (.inr (b, d)))) : Machine Good x h := by
  refine ⟨?_, good⟩
  cases c
  · exact Or.inl on
  · exact Or.inr on

/-- While copy `c` is on and unchanged, everything about the other copy can change. -/
theorem hold [Listed D] {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool}
    {h g : Hid D → Bool} (c : Bool) (lh : Machine Good x h) (lg : Machine Good x g)
    (hc : h (.inl c) = true) (gc : g (.inl c) = true)
    (same : ∀ d, h (.inr (c, d)) = g (.inr (c, d))) :
    Play (Machine Good) x h 0 x g := by
  -- `off k` is the state `k` with the other copy switched off.
  let off : (Hid D → Bool) → Hid D → Bool := fun k i =>
    match i with
    | .inl b => if b = c then true else false
    | .inr p => k (.inr p)
  have other : ∀ b : Bool, b ≠ c → ∀ k : Hid D → Bool, off k (.inl b) = false := by
    intro b bc k
    simp [off, bc]
  have goodc : Good x (fun d => h (.inr (c, d))) := lh.2 c hc
  have samef : (fun d => h (.inr (c, d))) = fun d => g (.inr (c, d)) := funext same
  -- First switch the other copy off.
  have one : Play (Machine Good) x h 0 x (off h) := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e
      · rw [e, hc]
      · rw [e]; simp [off]
    refine machine_of_on c fc ?_
    intro b fb
    have data : (fun d => f (.inr (b, d))) = fun d => h (.inr (b, d)) := by
      funext d
      rcases hf (.inr (b, d)) with e | e
      · exact e
      · exact e
    rw [data]
    by_cases bc : b = c
    · rw [bc]; exact goodc
    · rcases hf (.inl b) with e | e
      · exact lh.2 b (by rw [← e]; exact fb)
      · rw [e, other b bc h] at fb
        exact absurd fb (by simp)
  -- Then rewrite its pieces freely.
  have two : Play (Machine Good) x (off h) 0 x (off g) := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e <;> (rw [e]; simp [off])
    refine machine_of_on c fc ?_
    intro b fb
    by_cases bc : b = c
    · have data : (fun d => f (.inr (b, d))) = fun d => h (.inr (c, d)) := by
        funext d
        rw [bc]
        rcases hf (.inr (c, d)) with e | e
        · exact e
        · exact e.trans (same d).symm
      rw [data]; exact goodc
    · rcases hf (.inl b) with e | e
      · rw [e, other b bc h] at fb
        exact absurd fb (by simp)
      · rw [e, other b bc g] at fb
        exact absurd fb (by simp)
  -- Then set its switch.
  have three : Play (Machine Good) x (off g) 0 x g := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e
      · rw [e]; simp [off]
      · rw [e, gc]
    refine machine_of_on c fc ?_
    intro b fb
    have data : (fun d => f (.inr (b, d))) = fun d => g (.inr (b, d)) := by
      funext d
      rcases hf (.inr (b, d)) with e | e
      · exact e
      · exact e
    rw [data]
    by_cases bc : b = c
    · rw [bc, ← samef]; exact goodc
    · rcases hf (.inl b) with e | e
      · rw [e, other b bc g] at fb
        exact absurd fb (by simp)
      · exact lg.2 b (by rw [← e]; exact fb)
  exact (one.trans two).trans three

theorem pack_legal {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool} {p q : D → Bool}
    (a : Bool) (gp : Good x p) (gq : Good x q) : Machine Good x (pack a p q) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro c _
  by_cases ca : c = a
  · have e : (fun d => pack a p q (.inr (c, d))) = p := by
      funext d
      simp [pack, ca]
    rw [e]; exact gp
  · have e : (fun d => pack a p q (.inr (c, d))) = q := by
      funext d
      simp [pack, ca]
    rw [e]; exact gq

/-- Every two hidden settings of one visible position are joined by hidden moves. -/
theorem joined [Listed D] {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool}
    {h g : Hid D → Bool} (lh : Machine Good x h) (lg : Machine Good x g) :
    Play (Machine Good) x h 0 x g := by
  obtain ⟨a, ha⟩ : ∃ a, h (.inl a) = true := by
    rcases lh.1 with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  obtain ⟨b, gb⟩ : ∃ b, g (.inl b) = true := by
    rcases lg.1 with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have gp := lh.2 a ha
  have gq := lg.2 b gb
  by_cases ab : a = b
  · subst ab
    -- Copy the old proof across, rewrite the first copy, then finish.
    have first : Play (Machine Good) x h 0 x
        (pack a (fun d => h (.inr (a, d))) (fun d => h (.inr (a, d)))) :=
      hold a lh (pack_legal a gp gp) ha rfl (fun d => by simp [pack])
    have second : Play (Machine Good) x
        (pack a (fun d => h (.inr (a, d))) (fun d => h (.inr (a, d)))) 0 x
        (pack a (fun d => g (.inr (a, d))) (fun d => h (.inr (a, d)))) :=
      hold (!a) (pack_legal a gp gp) (pack_legal a gq gp) rfl rfl
        (fun d => by cases a <;> simp [pack])
    have third : Play (Machine Good) x
        (pack a (fun d => g (.inr (a, d))) (fun d => h (.inr (a, d)))) 0 x g :=
      hold a (pack_legal a gq gp) lg rfl gb (fun d => by simp [pack])
    exact (first.trans second).trans third
  · have ba : b ≠ a := fun e => ab e.symm
    have first : Play (Machine Good) x h 0 x
        (pack a (fun d => h (.inr (a, d))) (fun d => g (.inr (b, d)))) :=
      hold a lh (pack_legal a gp gq) ha rfl (fun d => by simp [pack])
    have second : Play (Machine Good) x
        (pack a (fun d => h (.inr (a, d))) (fun d => g (.inr (b, d)))) 0 x g :=
      hold b (pack_legal a gp gq) lg rfl gb (fun d => by simp [pack, ba])
    exact first.trans second

/-- **Two copies are enough.** The machine is the same puzzle. -/
theorem two_copies [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    (accept : ∀ x d, Good x d → R x)
    (still : ∀ x, R x → ∃ d, Good x d)
    (edge : ∀ x y, R x → R y → OneMove x y → ∃ d, Good x d ∧ Good y d) :
    SamePuzzle R (Machine Good) := by
  apply same_of
  · intro x h lh
    rcases lh.1 with e | e
    · exact accept x _ (lh.2 _ e)
    · exact accept x _ (lh.2 _ e)
  · intro x rx
    obtain ⟨d, gd⟩ := still x rx
    exact ⟨pack false d d, pack_legal false gd gd⟩
  · intro x h g lh lg
    exact joined lh lg
  · intro x y rx ry m
    obtain ⟨d, gx, gy⟩ := edge x y rx ry m
    exact ⟨pack false d d, pack_legal false gx gx, pack_legal false gy gy⟩

/-! ### The same machine written as short rules -/

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- Every rule has at least one of its choices. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop :=
  ∀ c, c ∈ F → ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- Name the pieces of copy `b`. -/
def place (b : Bool) : V ⊕ D → V ⊕ Hid D
  | .inl v => .inl v
  | .inr d => .inr (.inr (b, d))

/-- The rule `c` for copy `b`, which applies only while that copy is on. -/
def guarded (b : Bool) (c : Rule (V ⊕ D)) : Rule (V ⊕ Hid D) :=
  (.inr (.inl b), false) :: c.map fun l => (place b l.1, l.2)

/-- All rules of the machine with two copies. -/
def rules (F : List (Rule (V ⊕ D))) : List (Rule (V ⊕ Hid D)) :=
  [(.inr (.inl false), true), (.inr (.inl true), true)] ::
    (F.map (guarded false) ++ F.map (guarded true))

theorem rules_count (F : List (Rule (V ⊕ D))) : (rules F).length = 2 * F.length + 1 := by
  simp [rules]
  omega

theorem rules_width {F : List (Rule (V ⊕ D))} {w : Nat} (two : 1 ≤ w)
    (small : ∀ c, c ∈ F → c.length ≤ w) : ∀ c, c ∈ rules F → c.length ≤ w + 1 := by
  intro c hc
  simp only [rules, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with e | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
  · rw [e]; simp; exact two
  · rw [← e]; simpa [guarded] using small a ha
  · rw [← e]; simpa [guarded] using small a ha

theorem hidden_count [Listed D] :
    (Listed.all : List (Hid D)).length = 2 * (Listed.all : List D).length + 2 := by
  show ([.inl false, .inl true] ++ (Listed.all.map fun d => .inr (false, d)) ++
    (Listed.all.map fun d => .inr (true, d)) : List (Hid D)).length = _
  simp
  omega

theorem guarded_iff (b : Bool) (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Meets (F.map (guarded b)) (join x h) ↔
      (h (.inl b) = true → Meets F (join x fun d => h (.inr (b, d)))) := by
  have read : ∀ i : V ⊕ D, join x h (place b i) = join x (fun d => h (.inr (b, d))) i := by
    intro i
    cases i <;> rfl
  constructor
  · intro all on c hc
    obtain ⟨l, hl, e⟩ := all (guarded b c) (List.mem_map.2 ⟨c, hc, rfl⟩)
    simp only [guarded, List.mem_cons, List.mem_map] at hl
    rcases hl with e' | ⟨m, hm, e'⟩
    · rw [e'] at e
      simp only [join] at e
      rw [on] at e
      exact absurd e (by simp)
    · refine ⟨m, hm, ?_⟩
      rw [← e'] at e
      rw [← read]
      exact e
  · intro all c hc
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
    cases on : h (.inl b) with
    | false =>
      refine ⟨(.inr (.inl b), false), ?_, ?_⟩
      · rw [← e]; simp [guarded]
      · simpa [join] using on
    | true =>
      obtain ⟨l, hl, el⟩ := all on a ha
      refine ⟨(place b l.1, l.2), ?_, ?_⟩
      · rw [← e]
        simp only [guarded, List.mem_cons, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩
      · exact (read l.1).trans el

/-- The written rules say exactly what the machine needs. -/
theorem rules_iff (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Meets (rules F) (join x h) ↔ Machine (fun x d => Meets F (join x d)) x h := by
  constructor
  · intro all
    have left : Meets (F.map (guarded false)) (join x h) := fun c hc =>
      all c (by simp only [rules, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hc))
    have right : Meets (F.map (guarded true)) (join x h) := fun c hc =>
      all c (by simp only [rules, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hc))
    refine ⟨?_, ?_⟩
    · obtain ⟨l, hl, e⟩ := all _ (by simp only [rules]; exact List.mem_cons_self _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with e' | e'
      · rw [e'] at e; exact Or.inl e
      · rw [e'] at e; exact Or.inr e
    · intro c
      cases c
      · exact (guarded_iff false F x h).1 left
      · exact (guarded_iff true F x h).1 right
  · intro ⟨on, good⟩ c hc
    simp only [rules, List.mem_cons, List.mem_append] at hc
    rcases hc with e | hc | hc
    · rw [e]
      rcases on with o | o
      · exact ⟨_, List.mem_cons_self _ _, o⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), o⟩
    · exact (guarded_iff false F x h).2 (good false) c hc
    · exact (guarded_iff true F x h).2 (good true) c hc

/-- The machine given by a list of short rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-- **The same theorem for written rules, with its exact size.** -/
theorem written_rules [Listed D] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ D))) {w : Nat}
    (wide : 1 ≤ w) (small : ∀ c, c ∈ F → c.length ≤ w)
    (accept : ∀ x d, Written F x d → R x)
    (still : ∀ x, R x → ∃ d, Written F x d)
    (edge : ∀ x y, R x → R y → OneMove x y → ∃ d, Written F x d ∧ Written F y d) :
    SamePuzzle R (Written (rules F)) ∧
    (rules F).length = 2 * F.length + 1 ∧
    (∀ c, c ∈ rules F → c.length ≤ w + 1) ∧
    (Listed.all : List (Hid D)).length = 2 * (Listed.all : List D).length + 2 := by
  refine ⟨?_, rules_count F, rules_width wide small, hidden_count⟩
  have e : Written (rules F) = Machine (Written F) := by
    funext x h
    exact propext (rules_iff F x h)
  rw [e]
  exact two_copies accept still edge

end TwoCopy

#print axioms TwoCopy.two_copies
#print axioms TwoCopy.written_rules
