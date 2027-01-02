-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Every puzzle whose pieces each have two positions is a machine with small rules.

A puzzle here is a set of pieces that each have two positions, a list of legal
positions, and moves that change one piece at a time and stay legal.

A machine adds hidden pieces. Small local rules decide which positions of all
its pieces are legal. Each rule looks at three pieces at most and says that at
least one of them is in the position it names. Only the original pieces are
read. Hidden moves are free and visible moves are counted.

The same puzzle means two things. The readable positions are exactly the legal
ones. For every number k, and whatever the hidden pieces are doing at the start
and at the end, the machine can be played with exactly k visible moves if and
only if the puzzle has a solution with exactly k moves. So no hidden piece can
block a legal move, dead ends stay dead ends, and shortest solutions keep their
length.

What is proved:

* `compact_machine`. Take any list of m rules on n visible pieces and h hidden
  pieces, three pieces to a rule. Its hidden pieces may jam. There is a machine
  with the same readable positions that plays exactly as the puzzle of those
  positions should. It has 16 n + 4 h + 4 m + 5 hidden pieces and
  20 n + 8 m + 2 rules, still three pieces to a rule.
* `circuit_machine`. If a circuit of g NAND gates recognises the legal
  positions, the machine has 16 n + 16 g + 9 hidden pieces and 20 n + 24 g + 10
  rules.
* `every_puzzle`. Every set of legal positions on n two-position pieces has such
  a machine. Here nothing is said about its size, which can be very large.

How the machine works. It keeps two written copies of a check that the visible
position is legal, and an on switch for each copy. At least one switch is on, and
a copy that is on must be correct. One copy holds the visible position in place
while the other is rewritten, one piece at a time. A single check covers both
ends of a visible move, which is why the move itself is never blocked.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity
of Boolean satisfiability (https://arxiv.org/abs/cs/0609072), Definition 3.1,
ask the same of their hidden variables as `Faithful` does below: every legal
position is shown, its hidden positions are connected, and neighbours share one.
Their Lemma 3.5 gives rules on three pieces for every set of positions, so
`every_puzzle` is a checked version of their result. The note
research/universal/compact_machine_prior.md compares the sizes.

This file covers the logic only. It does not cover solid parts, friction,
tolerance or how the rules are built from wood or plastic.
-/

namespace CompactMachine

variable {V H K D W I J : Type}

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

/-- Four facts about the hidden pieces. The machine reads only legal positions, it
reads all of them, hidden moves join any two hidden settings of one position, and
every legal move has a hidden setting that fits before and after it. -/
structure Faithful (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, L x h → R x
  fill : ∀ x, R x → ∃ h, L x h
  joined : ∀ x h g, L x h → L x g → Play L x h 0 x g
  shared : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h

/-- The four facts make the machine the same puzzle. -/
theorem Faithful.same {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (good : Faithful R L) : SamePuzzle R L := by
  refine ⟨fun x => ⟨good.fill x, fun ⟨h, a⟩ => good.fit x h a⟩, ?_⟩
  intro k x h y g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (good.fit _ _ a)
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (good.fit _ _ ok)
  · intro r
    induction r generalizing g with
    | stay _ => exact good.joined _ _ _ a b
    | move r m rz ih =>
      obtain ⟨f, fy, fz⟩ := good.shared _ _ r.finish rz m
      exact (Play.visible (ih f fy) m fz).trans (good.joined _ _ _ fz b)

/-! ### Rewriting several hidden pieces, one at a time -/

/-- A list of every piece. Its length is the number of pieces we pay for. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The number of pieces in the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance : Listed Empty := ⟨[], fun a => a.elim⟩

instance : Listed Bool := ⟨[false, true], by intro a; cases a <;> simp⟩

instance [Listed H] [Listed K] : Listed (H ⊕ K) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, by
    intro a
    cases a <;> simp [Listed.complete]⟩

instance [Listed D] : Listed (Bool × D) :=
  ⟨(Listed.all.map fun d => (false, d)) ++ Listed.all.map fun d => (true, d), by
    intro ⟨c, d⟩
    cases c <;> simp [Listed.complete]⟩

/-- The numbers below `n`, in order. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · simp only [fins, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, fins_complete n j, rfl⟩

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

theorem size_sum [Listed H] [Listed K] : size (H ⊕ K) = size H + size K := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (H ⊕ K)).length = _
  simp [size]

theorem size_pair [Listed D] : size (Bool × D) = 2 * size D := by
  show ((Listed.all.map fun d => (false, d)) ++
    (Listed.all.map fun d => (true, d)) : List (Bool × D)).length = _
  simp [size]
  omega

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

/-- **Two copies are enough.** Three conditions on the written check give the four facts. -/
theorem two_copies [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    (accept : ∀ x d, Good x d → R x)
    (still : ∀ x, R x → ∃ d, Good x d)
    (edge : ∀ x y, R x → R y → OneMove x y → ∃ d, Good x d ∧ Good y d) :
    Faithful R (Machine Good) where
  fit x h lh := by
    rcases lh.1 with e | e
    · exact accept x _ (lh.2 _ e)
    · exact accept x _ (lh.2 _ e)
  fill x rx := by
    obtain ⟨d, gd⟩ := still x rx
    exact ⟨pack false d d, pack_legal false gd gd⟩
  joined x h g lh lg := joined lh lg
  shared x y rx ry m := by
    obtain ⟨d, gx, gy⟩ := edge x y rx ry m
    exact ⟨pack false d d, pack_legal false gx gx, pack_legal false gy gy⟩

/-! ### Short rules -/

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

/-- The rule does not name one piece in both positions. Such a rule would say nothing. -/
def Sharp (c : Rule I) : Prop := ∀ i, (i, true) ∈ c → (i, false) ∈ c → False

/-- No rule names one piece in both positions. -/
def Clean (F : List (Rule I)) : Prop := ∀ c, c ∈ F → Sharp c

/-- The same rule about other pieces. -/
def rename (f : I → J) (c : Rule I) : Rule J := c.map fun l => (f l.1, l.2)

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The machine given by a list of rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-- The positions that can be read from a list of rules. -/
def Readable (F : List (Rule (V ⊕ H))) (x : V → Bool) : Prop := ∃ h, Written F x h

theorem holds_cons {l : I × Bool} {c : Rule I} {s : I → Bool} :
    Holds (l :: c) s ↔ s l.1 = l.2 ∨ Holds c s := by
  constructor
  · intro ⟨m, hm, e⟩
    rcases List.mem_cons.1 hm with r | r
    · exact Or.inl (r ▸ e)
    · exact Or.inr ⟨m, r, e⟩
  · intro h
    rcases h with e | ⟨m, hm, e⟩
    · exact ⟨l, List.mem_cons_self _ _, e⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, e⟩

theorem holds_nil {s : I → Bool} : ¬ Holds ([] : Rule I) s := by
  intro ⟨m, hm, _⟩
  exact absurd hm (List.not_mem_nil _)

theorem holds_rename {f : I → J} {c : Rule I} {s : J → Bool} :
    Holds (rename f c) s ↔ Holds c fun i => s (f i) := by
  constructor
  · intro ⟨m, hm, e⟩
    obtain ⟨l, hl, r⟩ := List.mem_map.1 hm
    exact ⟨l, hl, by rw [← r] at e; exact e⟩
  · intro ⟨l, hl, e⟩
    exact ⟨(f l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, e⟩

theorem meets_append {F G : List (Rule I)} {s : I → Bool} :
    Meets (F ++ G) s ↔ Meets F s ∧ Meets G s := by
  constructor
  · intro all
    exact ⟨fun c hc => all c (List.mem_append.2 (Or.inl hc)),
      fun c hc => all c (List.mem_append.2 (Or.inr hc))⟩
  · intro ⟨a, b⟩ c hc
    rcases List.mem_append.1 hc with h | h
    · exact a c h
    · exact b c h

theorem meets_map {f : J → Rule I} {l : List J} {s : I → Bool} :
    Meets (l.map f) s ↔ ∀ a, a ∈ l → Holds (f a) s := by
  constructor
  · intro all a ha
    exact all _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro all c hc
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
    exact e ▸ all a ha

theorem meets_rename {f : I → J} {F : List (Rule I)} {s : J → Bool} :
    Meets (F.map (rename f)) s ↔ Meets F fun i => s (f i) := by
  rw [meets_map]
  exact ⟨fun all c hc => holds_rename.1 (all c hc), fun all c hc => holds_rename.2 (all c hc)⟩

/-- Renaming pieces one to one and adding one choice about a new piece keeps a rule sharp. -/
theorem sharp_cons {f : I → J} {a : J} {b : Bool} {c : Rule I} (new : ∀ i, f i ≠ a)
    (one : ∀ i j, f i = f j → i = j) (sharp : Sharp c) : Sharp ((a, b) :: rename f c) := by
  have inside : ∀ i t, (i, t) ∈ rename f c → ∃ j, (j, t) ∈ c ∧ f j = i := by
    intro i t h
    obtain ⟨l, hl, e⟩ := List.mem_map.1 h
    have e1 : f l.1 = i := congrArg Prod.fst e
    have e2 : l.2 = t := congrArg Prod.snd e
    exact ⟨l.1, by rw [← e2]; exact hl, e1⟩
  intro i yes no
  rcases List.mem_cons.1 yes with p | p <;> rcases List.mem_cons.1 no with q | q
  · have e1 : true = b := congrArg Prod.snd p
    have e2 : false = b := congrArg Prod.snd q
    exact absurd (e1.trans e2.symm) (by simp)
  · obtain ⟨j, _, e⟩ := inside _ _ q
    have e1 : i = a := congrArg Prod.fst p
    exact new j (e.trans e1)
  · obtain ⟨j, _, e⟩ := inside _ _ p
    have e1 : i = a := congrArg Prod.fst q
    exact new j (e.trans e1)
  · obtain ⟨j, hj, e⟩ := inside _ _ p
    obtain ⟨k, hk, e'⟩ := inside _ _ q
    have jk := one j k (e.trans e'.symm)
    exact sharp j hj (jk ▸ hk)

theorem sharp_rename {f : I → J} {c : Rule I} (one : ∀ i j, f i = f j → i = j)
    (sharp : Sharp c) : Sharp (rename f c) := by
  have inside : ∀ i t, (i, t) ∈ rename f c → ∃ j, (j, t) ∈ c ∧ f j = i := by
    intro i t h
    obtain ⟨l, hl, e⟩ := List.mem_map.1 h
    have e1 : f l.1 = i := congrArg Prod.fst e
    have e2 : l.2 = t := congrArg Prod.snd e
    exact ⟨l.1, by rw [← e2]; exact hl, e1⟩
  intro i yes no
  obtain ⟨j, hj, e⟩ := inside _ _ yes
  obtain ⟨k, hk, e'⟩ := inside _ _ no
  exact sharp j hj (one j k (e.trans e'.symm) ▸ hk)

/-! ### The two copies written as rules -/

/-- Name the pieces of copy `b`. -/
def place (b : Bool) : V ⊕ D → V ⊕ Hid D
  | .inl v => .inl v
  | .inr d => .inr (.inr (b, d))

/-- The rule `c` for copy `b`, which applies only while that copy is on. -/
def guarded (b : Bool) (c : Rule (V ⊕ D)) : Rule (V ⊕ Hid D) :=
  (.inr (.inl b), false) :: rename (place b) c

/-- All rules of the machine with two copies. -/
def rules (F : List (Rule (V ⊕ D))) : List (Rule (V ⊕ Hid D)) :=
  [(.inr (.inl false), true), (.inr (.inl true), true)] ::
    (F.map (guarded false) ++ F.map (guarded true))

theorem rules_count (F : List (Rule (V ⊕ D))) : (rules F).length = 2 * F.length + 1 := by
  simp [rules]
  omega

theorem rules_mem {F : List (Rule (V ⊕ D))} {c : Rule (V ⊕ Hid D)} (hc : c ∈ rules F) :
    c = [(.inr (.inl false), true), (.inr (.inl true), true)] ∨
      ∃ b a, a ∈ F ∧ c = guarded b a := by
  rcases List.mem_cons.1 hc with e | hc
  · exact Or.inl e
  · rcases List.mem_append.1 hc with h | h
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      exact Or.inr ⟨false, a, ha, e.symm⟩
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      exact Or.inr ⟨true, a, ha, e.symm⟩

theorem rules_width {F : List (Rule (V ⊕ D))} {w : Nat} (wide : 1 ≤ w)
    (small : ∀ c, c ∈ F → c.length ≤ w) : ∀ c, c ∈ rules F → c.length ≤ w + 1 := by
  intro c hc
  rcases rules_mem hc with e | ⟨b, a, ha, e⟩
  · rw [e]; simpa using wide
  · rw [e]; simpa [guarded, rename] using small a ha

theorem place_one (b : Bool) (i j : V ⊕ D) (e : place b i = place b j) : i = j := by
  cases i <;> cases j <;> simp [place] at e ⊢ <;> exact e

theorem rules_clean {F : List (Rule (V ⊕ D))} (clean : Clean F) : Clean (rules F) := by
  intro c hc
  rcases rules_mem hc with e | ⟨b, a, ha, e⟩
  · intro i _ no
    rw [e] at no
    simp at no
  · rw [e]
    refine sharp_cons ?_ (place_one b) (clean a ha)
    intro i
    cases i <;> simp [place]

theorem guarded_iff (b : Bool) (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Meets (F.map (guarded b)) (join x h) ↔
      (h (.inl b) = true → Written F x fun d => h (.inr (b, d))) := by
  have read : (fun i => join x h (place b i)) = join x fun d => h (.inr (b, d)) := by
    funext i
    cases i <;> rfl
  rw [meets_map]
  constructor
  · intro all on c hc
    rcases holds_cons.1 (all c hc) with e | e
    · have e' : h (.inl b) = false := e
      rw [on] at e'
      exact absurd e' (by simp)
    · have e' := holds_rename.1 e
      rw [read] at e'
      exact e'
  · intro all c hc
    apply holds_cons.2
    cases on : h (.inl b) with
    | false => exact Or.inl on
    | true =>
      refine Or.inr (holds_rename.2 ?_)
      rw [read]
      exact all on c hc

/-- The written rules say exactly what the machine with two copies needs. -/
theorem rules_iff (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Written (rules F) x h ↔ Machine (Written F) x h := by
  have split : Written (rules F) x h ↔
      Holds [(.inr (.inl false), true), (.inr (.inl true), true)] (join x h) ∧
      Meets (F.map (guarded false) ++ F.map (guarded true)) (join x h) := by
    constructor
    · intro all
      exact ⟨all _ (List.mem_cons_self _ _), fun c hc => all c (List.mem_cons_of_mem _ hc)⟩
    · intro ⟨a, b⟩ c hc
      rcases List.mem_cons.1 hc with e | hc
      · exact e ▸ a
      · exact b c hc
  rw [split, meets_append, guarded_iff, guarded_iff, holds_cons, holds_cons]
  constructor
  · intro ⟨on, f, t⟩
    refine ⟨?_, ?_⟩
    · rcases on with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e holds_nil
    · intro c
      cases c
      · exact f
      · exact t
  · intro ⟨on, all⟩
    refine ⟨?_, all false, all true⟩
    rcases on with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

theorem written_rules (F : List (Rule (V ⊕ D))) : Written (rules F) = Machine (Written F) := by
  funext x h
  exact propext (rules_iff F x h)

/-! ### Making rules shorter -/

/-- One new hidden piece for each rule. -/
abbrev Link (F : List (Rule I)) := {c : Rule I // c ∈ F}

instance (F : List (Rule I)) : Listed (Link F) := ⟨F.attach, List.mem_attach F⟩

theorem size_link (F : List (Rule I)) : size (Link F) = F.length := by
  show F.attach.length = _
  simp

/-- The pieces that were there before. -/
def old : V ⊕ H → V ⊕ (H ⊕ K)
  | .inl v => .inl v
  | .inr h => .inr (.inl h)

theorem old_one (i j : V ⊕ H) (e : (old i : V ⊕ (H ⊕ K)) = old j) : i = j := by
  cases i <;> cases j <;> simp [old] at e ⊢ <;> exact e

/-- The first two choices, or the new piece is up. -/
def front (F : List (Rule (V ⊕ H))) (c : Link F) : Rule (V ⊕ (H ⊕ Link F)) :=
  (.inr (.inr c), true) :: rename old (c.1.take 2)

/-- The other choices, or the new piece is down. -/
def back (F : List (Rule (V ⊕ H))) (c : Link F) : Rule (V ⊕ (H ⊕ Link F)) :=
  (.inr (.inr c), false) :: rename old (c.1.drop 2)

/-- Cut every rule into two rules. -/
def split (F : List (Rule (V ⊕ H))) : List (Rule (V ⊕ (H ⊕ Link F))) :=
  F.attach.map (front F) ++ F.attach.map (back F)

theorem split_count (F : List (Rule (V ⊕ H))) : (split F).length = 2 * F.length := by
  simp [split]
  omega

theorem split_mem {F : List (Rule (V ⊕ H))} {c : Rule (V ⊕ (H ⊕ Link F))} (hc : c ∈ split F) :
    ∃ a : Link F, c = front F a ∨ c = back F a := by
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    exact ⟨a, Or.inl e.symm⟩
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    exact ⟨a, Or.inr e.symm⟩

theorem split_width {F : List (Rule (V ⊕ H))} {w : Nat}
    (small : ∀ c, c ∈ F → c.length ≤ w + 4) : ∀ c, c ∈ split F → c.length ≤ w + 3 := by
  intro c hc
  obtain ⟨a, e | e⟩ := split_mem hc
  · rw [e]
    simp only [front, rename, List.length_cons, List.length_map, List.length_take]
    omega
  · rw [e]
    simp only [back, rename, List.length_cons, List.length_map, List.length_drop]
    have := small a.1 a.2
    omega

theorem split_clean {F : List (Rule (V ⊕ H))} (clean : Clean F) : Clean (split F) := by
  have new : ∀ (a : Link F) (i : V ⊕ H), (old i : V ⊕ (H ⊕ Link F)) ≠ .inr (.inr a) := by
    intro a i
    cases i <;> simp [old]
  intro c hc
  obtain ⟨a, e | e⟩ := split_mem hc
  · rw [e]
    exact sharp_cons (new a) old_one fun i yes no =>
      clean a.1 a.2 i (List.mem_of_mem_take yes) (List.mem_of_mem_take no)
  · rw [e]
    exact sharp_cons (new a) old_one fun i yes no =>
      clean a.1 a.2 i (List.mem_of_mem_drop yes) (List.mem_of_mem_drop no)

/-- What the cut rules say about the old pieces `s` and the new pieces `u`. -/
def Tied (F : List (Rule I)) (s : I → Bool) (u : Link F → Bool) : Prop :=
  ∀ c : Link F, (u c = true ∨ Holds (c.1.take 2) s) ∧ (u c = false ∨ Holds (c.1.drop 2) s)

theorem split_iff (F : List (Rule (V ⊕ H))) (x : V → Bool) (f : H ⊕ Link F → Bool) :
    Written (split F) x f ↔ Tied F (join x fun i => f (.inl i)) fun c => f (.inr c) := by
  have read : (fun i => join x f (old i)) = join x fun i => f (.inl i) := by
    funext i
    cases i <;> rfl
  unfold Written split
  rw [meets_append, meets_map, meets_map]
  constructor
  · intro ⟨a, b⟩ c
    have p := holds_cons.1 (a c (List.mem_attach F c))
    have q := holds_cons.1 (b c (List.mem_attach F c))
    rw [holds_rename, read] at p q
    exact ⟨p, q⟩
  · intro all
    refine ⟨fun c _ => holds_cons.2 ?_, fun c _ => holds_cons.2 ?_⟩
    · rw [holds_rename, read]; exact (all c).1
    · rw [holds_rename, read]; exact (all c).2

theorem cut (c : Rule I) (s : I → Bool) : Holds c s ↔ Holds (c.take 2) s ∨ Holds (c.drop 2) s := by
  constructor
  · intro ⟨l, hl, e⟩
    rw [← List.take_append_drop 2 c] at hl
    rcases List.mem_append.1 hl with h | h
    · exact Or.inl ⟨l, h, e⟩
    · exact Or.inr ⟨l, h, e⟩
  · intro h
    rcases h with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · exact ⟨l, List.mem_of_mem_take hl, e⟩
    · exact ⟨l, List.mem_of_mem_drop hl, e⟩

theorem tied_meets {F : List (Rule I)} {s : I → Bool} {u : Link F → Bool} (t : Tied F s u) :
    Meets F s := by
  intro c hc
  apply (cut c s).2
  rcases (t ⟨c, hc⟩).1 with e | e
  · rcases (t ⟨c, hc⟩).2 with e' | e'
    · rw [e] at e'
      exact absurd e' (by simp)
    · exact Or.inr e'
  · exact Or.inl e

/-- Two states that differ in at most one piece. -/
def Near (s t : I → Bool) : Prop := ∀ i j, s i ≠ t i → s j ≠ t j → i = j

theorem Near.symm {s t : I → Bool} (n : Near s t) : Near t s :=
  fun i j a b => n i j (fun e => a e.symm) (fun e => b e.symm)

theorem near_self (s : I → Bool) : Near s s := fun _ _ a _ => absurd rfl a

theorem near_of_move {s t : I → Bool} (m : OneMove s t) : Near s t := by
  obtain ⟨i, _, rest⟩ := m
  have only : ∀ j, s j ≠ t j → j = i := by
    intro j d
    by_cases ji : j = i
    · exact ji
    · exact absurd (rest j ji).symm d
  intro j k a b
  exact (only j a).trans (only k b).symm

/-- One flip cannot pass a sharp rule from one part of it to another. -/
theorem other_half {c : Rule I} {s t : I → Bool} (sharp : Sharp c) (near : Near s t)
    (hs : Holds c s) (ht : Holds c t) (no : ¬ Holds (c.take 2) s) :
    Holds (c.drop 2) s ∧ Holds (c.drop 2) t := by
  obtain ⟨l, hl, e⟩ : Holds (c.drop 2) s := ((cut c s).1 hs).resolve_left no
  refine ⟨⟨l, hl, e⟩, ?_⟩
  by_cases e' : t l.1 = l.2
  · exact ⟨l, hl, e'⟩
  · rcases (cut c t).1 ht with ⟨m, hm, f⟩ | h
    · have f' : s m.1 ≠ m.2 := fun r => no ⟨m, hm, r⟩
      have same : m.1 = l.1 := near m.1 l.1 (fun r => f' (r.trans f)) (fun r => e' (r.symm.trans e))
      have ml : m.2 ≠ l.2 := by
        intro r
        apply f'
        rw [same, r]
        exact e
      have hl' := List.mem_of_mem_drop hl
      have hm' := List.mem_of_mem_take hm
      obtain ⟨i, b⟩ := l
      obtain ⟨j, d⟩ := m
      simp only at same ml
      subst same
      cases b <;> cases d
      · exact absurd rfl ml
      · exact (sharp j hm' hl').elim
      · exact (sharp j hl' hm').elim
      · exact absurd rfl ml
    · exact h

open Classical in
/-- One setting of the new pieces fits both ends of a move. -/
theorem carry {F : List (Rule I)} (clean : Clean F) {s t : I → Bool} (near : Near s t)
    (hs : Meets F s) (ht : Meets F t) : ∃ u, Tied F s u ∧ Tied F t u := by
  let u : Link F → Bool := fun c => decide (¬ (Holds (c.1.take 2) s ∧ Holds (c.1.take 2) t))
  have main : ∀ c : Link F,
      ((u c = true ∨ Holds (c.1.take 2) s) ∧ (u c = false ∨ Holds (c.1.drop 2) s)) ∧
      ((u c = true ∨ Holds (c.1.take 2) t) ∧ (u c = false ∨ Holds (c.1.drop 2) t)) := by
    intro c
    by_cases both : Holds (c.1.take 2) s ∧ Holds (c.1.take 2) t
    · have uc : u c = false := decide_eq_false (fun n => n both)
      exact ⟨⟨Or.inr both.1, Or.inl uc⟩, ⟨Or.inr both.2, Or.inl uc⟩⟩
    · have uc : u c = true := decide_eq_true both
      have rest : Holds (c.1.drop 2) s ∧ Holds (c.1.drop 2) t := by
        by_cases a : Holds (c.1.take 2) s
        · have b : ¬ Holds (c.1.take 2) t := fun b => both ⟨a, b⟩
          have r := other_half (clean c.1 c.2) near.symm (ht c.1 c.2) (hs c.1 c.2) b
          exact ⟨r.2, r.1⟩
        · exact other_half (clean c.1 c.2) near (hs c.1 c.2) (ht c.1 c.2) a
      exact ⟨⟨Or.inl uc, Or.inr rest.1⟩, ⟨Or.inl uc, Or.inr rest.2⟩⟩
  exact ⟨u, fun c => (main c).1, fun c => (main c).2⟩

/-- Old hidden pieces and new hidden pieces side by side. -/
def both (h : H → Bool) (u : K → Bool) : H ⊕ K → Bool
  | .inl i => h i
  | .inr c => u c

theorem both_eta (f : H ⊕ K → Bool) : both (fun i => f (.inl i)) (fun c => f (.inr c)) = f := by
  funext i
  cases i <;> rfl

theorem split_both (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) (u : Link F → Bool) :
    Written (split F) x (both h u) ↔ Tied F (join x h) u :=
  split_iff F x (both h u)

/-- The new pieces can be set again at any time. -/
theorem slide [Listed H] {F : List (Rule (V ⊕ H))} {x : V → Bool} {h : H → Bool}
    {u v : Link F → Bool} (a : Tied F (join x h) u) (b : Tied F (join x h) v) :
    Play (Written (split F)) x (both h u) 0 x (both h v) := by
  apply cube
  intro f hf
  have e : (fun i => f (.inl i)) = h := by
    funext i
    rcases hf (.inl i) with r | r <;> exact r
  rw [split_iff, e]
  intro c
  rcases hf (.inr c) with r | r
  · show (f (.inr c) = true ∨ _) ∧ (f (.inr c) = false ∨ _)
    rw [r]; exact a c
  · show (f (.inr c) = true ∨ _) ∧ (f (.inr c) = false ∨ _)
    rw [r]; exact b c

theorem join_hidden {x : V → Bool} {g g' : H → Bool} (m : OneMove g g') :
    OneMove (join x g) (join x g') := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inr i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => rfl
  | inr j => exact rest j fun e => ji (e ▸ rfl)

theorem join_visible {x y : V → Bool} {h : H → Bool} (m : OneMove x y) :
    OneMove (join x h) (join y h) := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inl i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => exact rest v fun e => ji (e ▸ rfl)
  | inr j => rfl

theorem both_hidden {g g' : H → Bool} {u : K → Bool} (m : OneMove g g') :
    OneMove (both g u) (both g' u) := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inl i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => exact rest v fun e => ji (e ▸ rfl)
  | inr j => rfl

/-- A play with the old rules is a play with the cut rules. -/
theorem lift [Listed H] {F : List (Rule (V ⊕ H))} (clean : Clean F) {x h k y g}
    (p : Play (Written F) x h k y g) (u : Link F → Bool) (a : Tied F (join x h) u) :
    ∃ v, Tied F (join y g) v ∧ Play (Written (split F)) x (both h u) k y (both g v) := by
  induction p with
  | stay _ => exact ⟨u, a, .stay ((split_both F x h u).2 a)⟩
  | hidden p m ok ih =>
    obtain ⟨v, tv, q⟩ := ih
    obtain ⟨w, w1, w2⟩ := carry clean (near_of_move (join_hidden m)) p.finish ok
    exact ⟨w, w2, .hidden (q.trans (slide tv w1)) (both_hidden m) ((split_both F _ _ _).2 w2)⟩
  | visible p m ok ih =>
    obtain ⟨v, tv, q⟩ := ih
    obtain ⟨w, w1, w2⟩ := carry clean (near_of_move (join_visible m)) p.finish ok
    exact ⟨w, w2, .visible (q.trans (slide tv w1)) m ((split_both F _ _ _).2 w2)⟩

/-- Cutting rules keeps all four facts about the hidden pieces. -/
theorem split_faithful [Listed H] {R : (V → Bool) → Prop} {F : List (Rule (V ⊕ H))}
    (clean : Clean F) (base : Faithful R (Written F)) : Faithful R (Written (split F)) where
  fit x f ok := base.fit x _ (tied_meets ((split_iff F x f).1 ok))
  fill x rx := by
    obtain ⟨h, ok⟩ := base.fill x rx
    obtain ⟨u, tu, _⟩ := carry clean (near_self _) ok ok
    exact ⟨both h u, (split_both F x h u).2 tu⟩
  joined x f g a b := by
    have ta := (split_iff F x f).1 a
    have tb := (split_iff F x g).1 b
    obtain ⟨v, tv, q⟩ := lift clean (base.joined x _ _ (tied_meets ta) (tied_meets tb)) _ ta
    have r := q.trans (slide tv tb)
    rw [both_eta, both_eta] at r
    exact r
  shared x y rx ry m := by
    obtain ⟨h, a, b⟩ := base.shared x y rx ry m
    obtain ⟨u, ta, tb⟩ := carry clean (near_of_move (join_visible m)) a b
    exact ⟨both h u, (split_both F x h u).2 ta, (split_both F y h u).2 tb⟩

/-! ### A check that also covers both ends of a move -/

/-- The pieces of the checker: a low guess and a high guess for the visible position, a
counter that is up once the guesses have differed, and private work for each guess. -/
abbrev Part (n : Nat) (W : Type) := (Bool × Fin n) ⊕ (Fin (n + 1) ⊕ (Bool × W))

variable {n : Nat} {W : Type}

def look (i : Fin n) : Fin n ⊕ Part n W := .inl i

/-- The low guess is `guess false` and the high guess is `guess true`. -/
def guess (b : Bool) (i : Fin n) : Fin n ⊕ Part n W := .inr (.inl (b, i))

def seen (j : Fin (n + 1)) : Fin n ⊕ Part n W := .inr (.inr (.inl j))

/-- Read a guess in place of the visible position. -/
def aim (b : Bool) : Fin n ⊕ W → Fin n ⊕ Part n W
  | .inl i => guess b i
  | .inr w => .inr (.inr (.inr (b, w)))

/-- Five rules for each visible piece. The position lies between the two guesses,
and the guesses differ in one piece at most. -/
def between (i : Fin n) : List (Rule (Fin n ⊕ Part n W)) :=
  [[(guess false i, false), (look i, true)],
   [(look i, false), (guess true i, true)],
   [(seen i.castSucc, false), (seen i.succ, true)],
   [(guess false i, true), (guess true i, false), (seen i.succ, true)],
   [(seen i.castSucc, false), (guess false i, true), (guess true i, false)]]

/-- The whole check: the guesses are close together and both of them pass the rules `F`. -/
def checker (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Part n W)) :=
  (fins n).bind between ++ (F.map (rename (aim false)) ++ F.map (rename (aim true)))

theorem between_mem {c : Rule (Fin n ⊕ Part n W)} {l : List (Fin n)}
    (hc : c ∈ l.bind between) : ∃ i, c ∈ between (W := W) i := by
  obtain ⟨i, _, h⟩ := List.mem_bind.1 hc
  exact ⟨i, h⟩

theorem between_count (l : List (Fin n)) :
    (l.bind (between (W := W))).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.bind_cons, List.length_append, ih, List.length_cons]
    simp [between]
    omega

theorem checker_count (F : List (Rule (Fin n ⊕ W))) :
    (checker F).length = 5 * n + 2 * F.length := by
  simp only [checker, List.length_append, between_count, fins_length, List.length_map]
  omega

theorem checker_width {F : List (Rule (Fin n ⊕ W))} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ checker F → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨i, hi⟩ := between_mem h
    simp only [between, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e | e | e | e <;> rw [e] <;> simp
  · rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      rw [← e]
      simpa [rename] using small a ha

theorem aim_one (b : Bool) (i j : Fin n ⊕ W) (e : aim b i = aim b j) : i = j := by
  cases i <;> cases j <;> simp [aim, guess] at e ⊢ <;> exact e

theorem castSucc_ne (i : Fin n) : i.succ ≠ i.castSucc := by
  intro e
  have := congrArg Fin.val e
  simp at this

theorem checker_clean {F : List (Rule (Fin n ⊕ W))} (clean : Clean F) : Clean (checker F) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨i, hi⟩ := between_mem h
    have ne := castSucc_ne i
    simp only [between, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e | e | e | e <;> rw [e] <;> intro j yes no <;>
      simp [look, guess, seen] at yes no
    · rw [yes] at no; simp at no
    · rw [yes] at no; simp at no
    · rw [yes] at no; simp at no; exact ne no
    · rcases yes with y | y <;> rw [y] at no <;> simp at no
    · rcases no with y | y <;> rw [y] at yes <;> simp at yes
  · rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      rw [← e]
      exact sharp_rename (aim_one _) (clean a ha)

/-- What the checker asks for, in words. -/
structure Checked (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool) :
    Prop where
  above : ∀ i, d (.inl (false, i)) = true → x i = true
  below : ∀ i, x i = true → d (.inl (true, i)) = true
  keeps : ∀ i : Fin n, d (.inr (.inl i.castSucc)) = true → d (.inr (.inl i.succ)) = true
  marks : ∀ i : Fin n, d (.inl (false, i)) = false → d (.inl (true, i)) = true →
    d (.inr (.inl i.succ)) = true
  once : ∀ i : Fin n, d (.inr (.inl i.castSucc)) = true → d (.inl (false, i)) = false →
    d (.inl (true, i)) = true → False
  passes : ∀ b, Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w)))

theorem not_true' {b : Bool} : ¬ b = true ↔ b = false := by cases b <;> simp

theorem aim_read (b : Bool) (x : Fin n → Bool) (d : Part n W → Bool) :
    (fun i => join x d (aim b i)) =
      join (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
  funext i
  cases i <;> rfl

theorem checker_iff (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool) :
    Written (checker F) x d ↔ Checked F x d := by
  have near : Meets ((fins n).bind between) (join x d) ↔
      ∀ i : Fin n, ∀ c, c ∈ between (W := W) i → Holds c (join x d) := by
    constructor
    · intro all i c hc
      exact all c (List.mem_bind.2 ⟨i, fins_complete n i, hc⟩)
    · intro all c hc
      obtain ⟨i, hi⟩ := between_mem hc
      exact all i c hi
  have ends : ∀ b, Meets (F.map (rename (aim b))) (join x d) ↔
      Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
    intro b
    rw [meets_rename, aim_read]
    exact Iff.rfl
  have five : ∀ i : Fin n, (∀ c, c ∈ between (W := W) i → Holds c (join x d)) ↔
      (d (.inl (false, i)) = false ∨ x i = true) ∧
      (x i = false ∨ d (.inl (true, i)) = true) ∧
      (d (.inr (.inl i.castSucc)) = false ∨ d (.inr (.inl i.succ)) = true) ∧
      (d (.inl (false, i)) = true ∨ d (.inl (true, i)) = false ∨
        d (.inr (.inl i.succ)) = true) ∧
      (d (.inr (.inl i.castSucc)) = false ∨ d (.inl (false, i)) = true ∨
        d (.inl (true, i)) = false) := by
    intro i
    simp only [between, List.forall_mem_cons, holds_cons, holds_nil, or_false]
    constructor
    · intro ⟨a, b, c, e, f, _⟩
      exact ⟨a, b, c, e, f⟩
    · intro ⟨a, b, c, e, f⟩
      exact ⟨a, b, c, e, f, fun _ h => absurd h (List.not_mem_nil _)⟩
  unfold Written checker
  rw [meets_append, meets_append, near, ends, ends]
  constructor
  · intro ⟨all, lo, hi⟩
    have all' := fun i => (five i).1 (all i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e
      rcases (all' i).1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e
      rcases (all' i).2.1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e
      rcases (all' i).2.2.1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e f
      rcases (all' i).2.2.2.1 with h | h | h
      · rw [e] at h; exact absurd h (by simp)
      · rw [f] at h; exact absurd h (by simp)
      · exact h
    · intro i e f g
      rcases (all' i).2.2.2.2 with h | h | h
      · rw [e] at h; exact absurd h (by simp)
      · rw [f] at h; exact absurd h (by simp)
      · rw [g] at h; exact absurd h (by simp)
    · intro b
      cases b
      · exact lo
      · exact hi
  · intro ok
    refine ⟨fun i => (five i).2 ⟨?_, ?_, ?_, ?_, ?_⟩, ok.passes false, ok.passes true⟩
    · cases e : d (.inl (false, i)) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.above i e)
    · cases e : x i with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.below i e)
    · cases e : d (.inr (.inl i.castSucc)) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.keeps i e)
    · cases e : d (.inl (false, i)) with
      | true => exact Or.inl rfl
      | false =>
        cases f : d (.inl (true, i)) with
        | false => exact Or.inr (Or.inl rfl)
        | true => exact Or.inr (Or.inr (ok.marks i e f))
    · cases e : d (.inr (.inl i.castSucc)) with
      | false => exact Or.inl rfl
      | true =>
        cases f : d (.inl (false, i)) with
        | true => exact Or.inr (Or.inl rfl)
        | false =>
          cases g : d (.inl (true, i)) with
          | false => exact Or.inr (Or.inr rfl)
          | true => exact (ok.once i e f g).elim

/-- Once the counter is up it stays up. -/
theorem stays_up {F : List (Rule (Fin n ⊕ W))} {x : Fin n → Bool} {d : Part n W → Bool}
    (ok : Checked F x d) {i : Nat} (hi : i < n + 1) (up : d (.inr (.inl ⟨i, hi⟩)) = true) :
    ∀ k (hk : i + k < n + 1), d (.inr (.inl ⟨i + k, hk⟩)) = true
  | 0, _ => up
  | k + 1, hk => by
    have small : i + k < n := by omega
    exact ok.keeps ⟨i + k, small⟩ (stays_up ok hi up k (by omega))

/-- The two guesses differ in one piece at most. -/
theorem one_gap {F : List (Rule (Fin n ⊕ W))} {x : Fin n → Bool} {d : Part n W → Bool}
    (ok : Checked F x d) {i j : Fin n} (li : d (.inl (false, i)) = false)
    (hi : d (.inl (true, i)) = true) (lj : d (.inl (false, j)) = false)
    (hj : d (.inl (true, j)) = true) : i = j := by
  have no : ∀ a b : Fin n, a.val < b.val → d (.inl (false, a)) = false →
      d (.inl (true, a)) = true → d (.inl (false, b)) = false →
      d (.inl (true, b)) = true → False := by
    intro a b ab la ha lb hb
    have up := ok.marks a la ha
    have far := stays_up ok (i := a.val + 1) (by omega) up (b.val - (a.val + 1)) (by omega)
    have e : (⟨a.val + 1 + (b.val - (a.val + 1)), by omega⟩ : Fin (n + 1)) = b.castSucc := by
      apply Fin.ext
      show a.val + 1 + (b.val - (a.val + 1)) = b.val
      omega
    rw [e] at far
    exact ok.once b far lb hb
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (no i j h li hi lj hj).elim
  · exact h
  · exact (no j i h lj hj li hi).elim

/-- A checked position is one of the two guesses, so it is legal. -/
theorem checker_accept (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool)
    (ok : Written (checker F) x d) : Readable F x := by
  have ok := (checker_iff F x d).1 ok
  by_cases gap : ∃ i, x i = true ∧ d (.inl (false, i)) = false
  · obtain ⟨i, xi, li⟩ := gap
    have e : (fun j => d (.inl (true, j))) = x := by
      funext j
      cases xj : x j with
      | true => exact ok.below j xj
      | false =>
        cases hj : d (.inl (true, j)) with
        | false => rfl
        | true =>
          have lj : d (.inl (false, j)) = false := by
            cases lj : d (.inl (false, j)) with
            | false => rfl
            | true => rw [ok.above j lj] at xj; exact absurd xj (by simp)
          have ij := one_gap ok li (ok.below i xi) lj hj
          rw [ij, xj] at xi
          exact absurd xi (by simp)
    exact ⟨_, e ▸ ok.passes true⟩
  · have e : (fun j => d (.inl (false, j))) = x := by
      funext j
      cases lj : d (.inl (false, j)) with
      | true => exact (ok.above j lj).symm
      | false =>
        cases xj : x j with
        | false => rfl
        | true => exact (gap ⟨j, xj, lj⟩).elim
    exact ⟨_, e ▸ ok.passes false⟩

/-- Put two guesses, a counter and two sheets of work together. -/
def sheet (lo hi : Fin n → Bool) (c : Fin (n + 1) → Bool) (u v : W → Bool) : Part n W → Bool
  | .inl (false, i) => lo i
  | .inl (true, i) => hi i
  | .inr (.inl j) => c j
  | .inr (.inr (false, w)) => u w
  | .inr (.inr (true, w)) => v w

/-- Every legal position can be checked. -/
theorem checker_still (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (legal : Readable F x) :
    ∃ d, Written (checker F) x d := by
  obtain ⟨w, ok⟩ := legal
  refine ⟨sheet x x (fun _ => false) w w, (checker_iff F _ _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ e => e
  · exact fun _ e => e
  · exact fun _ e => e
  · intro i e f
    have e' : x i = false := e
    have f' : x i = true := f
    rw [e'] at f'
    exact absurd f' (by simp)
  · intro i e
    exact absurd e (by simp [sheet])
  · intro b
    cases b <;> exact ok

open Classical in
/-- One sheet checks both ends of an upward move. -/
theorem checker_up (F : List (Rule (Fin n ⊕ W))) {x y : Fin n → Bool} (lx : Readable F x)
    (ly : Readable F y) {i : Fin n} (yi : y i = true)
    (rest : ∀ j, j ≠ i → y j = x j) :
    ∃ d, Written (checker F) x d ∧ Written (checker F) y d := by
  obtain ⟨u, ux⟩ := lx
  obtain ⟨v, vy⟩ := ly
  have le : ∀ j, x j = true → y j = true := by
    intro j e
    by_cases ji : j = i
    · rw [ji]; exact yi
    · rw [rest j ji]; exact e
  have only : ∀ j, x j = false → y j = true → j = i := by
    intro j e f
    by_cases ji : j = i
    · exact ji
    · rw [rest j ji, e] at f
      exact absurd f (by simp)
  let d : Part n W → Bool := sheet x y (fun j => decide (i.val < j.val)) u v
  have keeps : ∀ j : Fin n, d (.inr (.inl j.castSucc)) = true → d (.inr (.inl j.succ)) = true := by
    intro j e
    have e' : i.val < j.val := of_decide_eq_true e
    exact decide_eq_true (show i.val < j.val + 1 by omega)
  have marks : ∀ j : Fin n, d (.inl (false, j)) = false → d (.inl (true, j)) = true →
      d (.inr (.inl j.succ)) = true := by
    intro j e f
    have ji := only j e f
    refine decide_eq_true (show i.val < j.val + 1 from ?_)
    rw [ji]; omega
  have once : ∀ j : Fin n, d (.inr (.inl j.castSucc)) = true → d (.inl (false, j)) = false →
      d (.inl (true, j)) = true → False := by
    intro j e f g
    have ji := only j f g
    have e' : i.val < j.val := of_decide_eq_true e
    rw [ji] at e'
    omega
  have passes : ∀ b, Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
    intro b
    cases b
    · exact ux
    · exact vy
  exact ⟨d, (checker_iff F _ _).2 ⟨fun _ e => e, le, keeps, marks, once, passes⟩,
    (checker_iff F _ _).2 ⟨le, fun _ e => e, keeps, marks, once, passes⟩⟩

/-- One sheet checks both ends of every legal move. -/
theorem checker_edge (F : List (Rule (Fin n ⊕ W))) (x y : Fin n → Bool) (lx : Readable F x)
    (ly : Readable F y) (m : OneMove x y) :
    ∃ d, Written (checker F) x d ∧ Written (checker F) y d := by
  obtain ⟨i, d, rest⟩ := m
  cases xi : x i with
  | false =>
    have yi : y i = true := by
      cases yi : y i with
      | true => rfl
      | false => rw [xi, yi] at d; exact absurd rfl d
    exact checker_up F lx ly yi rest
  | true =>
    obtain ⟨e, ey, ex⟩ := checker_up F ly lx xi fun j ji => (rest j ji).symm
    exact ⟨e, ex, ey⟩

/-! ### The compact machine -/

/-- The rules of the finished machine. -/
def compact (F : List (Rule (Fin n ⊕ W))) :
    List (Rule (Fin n ⊕ (Hid (Part n W) ⊕ Link (rules (checker F))))) :=
  split (rules (checker F))

/-- The hidden pieces of the finished machine. -/
abbrev Inner (F : List (Rule (Fin n ⊕ W))) := Hid (Part n W) ⊕ Link (rules (checker F))

theorem compact_faithful [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F) :
    Faithful (Readable F) (Written (compact F)) := by
  apply split_faithful (rules_clean (checker_clean clean))
  rw [written_rules]
  exact two_copies (checker_accept F) (checker_still F) (checker_edge F)

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

theorem compact_size [Listed W] (F : List (Rule (Fin n ⊕ W))) :
    size (Inner F) = 16 * n + 4 * size W + 4 * F.length + 5 := by
  have two : size Bool = 2 := rfl
  rw [size_sum, size_link, rules_count, checker_count, size_sum, size_pair, size_sum, size_pair,
    size_sum, size_pair, size_fin, size_fin, two]
  omega

/-- **The compact machine.** Take `n` visible pieces, hidden pieces `W` and a list `F` of
rules that name three pieces at most. The hidden pieces may jam. There is a machine whose
rules also name three pieces at most, that reads exactly the same positions, and in which
no hidden piece ever blocks a legal move. Its solutions have exactly the lengths of the
solutions of the puzzle. -/
theorem compact_machine [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) :
    SamePuzzle (Readable F) (Written (compact F)) ∧
    (∀ c, c ∈ compact F → c.length ≤ 3) ∧
    (compact F).length = 20 * n + 8 * F.length + 2 ∧
    size (Inner F) = 16 * n + 4 * size W + 4 * F.length + 5 := by
  refine ⟨(compact_faithful F clean).same, ?_, ?_, compact_size F⟩
  · exact split_width (w := 0) (rules_width (by omega) (checker_width small))
  · show (split _).length = _
    rw [split_count, rules_count, checker_count]
    omega

/-! ### Circuits -/

/-- A circuit of `g` NAND gates on `n` inputs. A gate reads two wires. A wire is an input
or an earlier gate. The answer is read from one wire. -/
structure Circuit (n g : Nat) where
  left : (k : Fin g) → Fin n ⊕ Fin k.val
  right : (k : Fin g) → Fin n ⊕ Fin k.val
  out : Fin n ⊕ Fin g

variable {g : Nat}

/-- The value of gate `k` when the inputs are `x`. -/
def Circuit.gate (C : Circuit n g) (x : Fin n → Bool) (k : Fin g) : Bool :=
  !((match C.left k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) &&
    (match C.right k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))
termination_by k.val

/-- The circuit says yes. -/
def Circuit.Accepts (C : Circuit n g) (x : Fin n → Bool) : Prop := join x (C.gate x) C.out = true

/-- A wire of gate `k` as a wire of the whole circuit. -/
def wire (k : Fin g) : Fin n ⊕ Fin k.val → Fin n ⊕ Fin g
  | .inl i => .inl i
  | .inr j => .inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩

theorem Circuit.gate_eq (C : Circuit n g) (x : Fin n → Bool) (k : Fin g) :
    C.gate x k =
      !(join x (C.gate x) (wire k (C.left k)) && join x (C.gate x) (wire k (C.right k))) := by
  rw [Circuit.gate]
  cases C.left k <;> cases C.right k <;> rfl

/-- Three rules fix the value of a gate. -/
def gateRules (C : Circuit n g) (k : Fin g) : List (Rule (Fin n ⊕ Fin g)) :=
  [[(wire k (C.left k), true), (.inr k, true)],
   [(wire k (C.right k), true), (.inr k, true)],
   [(wire k (C.left k), false), (wire k (C.right k), false), (.inr k, false)]]

/-- The circuit as a list of rules, with one hidden piece for each gate. -/
def Circuit.wiring (C : Circuit n g) : List (Rule (Fin n ⊕ Fin g)) :=
  [(C.out, true)] :: (fins g).bind (gateRules C)

theorem gate_count (C : Circuit n g) (l : List (Fin g)) :
    (l.bind (gateRules C)).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.bind_cons, List.length_append, ih, List.length_cons]
    simp [gateRules]
    omega

theorem wiring_count (C : Circuit n g) : C.wiring.length = 3 * g + 1 := by
  simp only [Circuit.wiring, List.length_cons, gate_count, fins_length]

theorem wiring_mem {C : Circuit n g} {c : Rule (Fin n ⊕ Fin g)} (hc : c ∈ C.wiring) :
    c = [(C.out, true)] ∨ ∃ k, c ∈ gateRules C k := by
  rcases List.mem_cons.1 hc with e | h
  · exact Or.inl e
  · obtain ⟨k, _, h⟩ := List.mem_bind.1 h
    exact Or.inr ⟨k, h⟩

theorem wiring_width (C : Circuit n g) : ∀ c, c ∈ C.wiring → c.length ≤ 3 := by
  intro c hc
  rcases wiring_mem hc with e | ⟨k, h⟩
  · rw [e]; simp
  · simp only [gateRules, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e <;> rw [e] <;> simp

theorem wiring_clean (C : Circuit n g) : Clean C.wiring := by
  intro c hc i yes no
  rcases wiring_mem hc with e | ⟨k, h⟩
  · rw [e] at no; simp at no
  · simp only [gateRules, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e
    · rw [e] at no; simp at no
    · rw [e] at no; simp at no
    · rw [e] at yes; simp at yes

/-- Three rules say that the gate has the right value. -/
theorem gate_rules_iff (C : Circuit n g) (x : Fin n → Bool) (h : Fin g → Bool) (k : Fin g) :
    (∀ c, c ∈ gateRules C k → Holds c (join x h)) ↔
      h k = !(join x h (wire k (C.left k)) && join x h (wire k (C.right k))) := by
  simp only [gateRules, List.forall_mem_cons, holds_cons, holds_nil, or_false]
  have none : (∀ c, c ∈ ([] : List (Rule (Fin n ⊕ Fin g))) → Holds c (join x h)) ↔ True :=
    ⟨fun _ => trivial, fun _ _ hc => absurd hc (List.not_mem_nil _)⟩
  rw [none]
  have hk : join x h (.inr k) = h k := rfl
  rw [hk]
  cases join x h (wire k (C.left k)) <;> cases join x h (wire k (C.right k)) <;>
    cases h k <;> simp

/-- The rules can be met exactly when the circuit says yes. -/
theorem wiring_reads (C : Circuit n g) : Readable C.wiring = C.Accepts := by
  have parts : ∀ x h, Written C.wiring x h ↔ join x h C.out = true ∧
      ∀ k, h k = !(join x h (wire k (C.left k)) && join x h (wire k (C.right k))) := by
    intro x h
    constructor
    · intro all
      refine ⟨?_, fun k => (gate_rules_iff C x h k).1 fun c hc => ?_⟩
      · rcases holds_cons.1 (all _ (List.mem_cons_self _ _)) with e | e
        · exact e
        · exact absurd e holds_nil
      · exact all c (List.mem_cons_of_mem _ (List.mem_bind.2 ⟨k, fins_complete g k, hc⟩))
    · intro ⟨a, b⟩ c hc
      rcases wiring_mem hc with e | ⟨k, h'⟩
      · rw [e]; exact holds_cons.2 (Or.inl a)
      · exact (gate_rules_iff C x h k).2 (b k) c h'
  funext x
  apply propext
  constructor
  · intro ⟨h, ok⟩
    obtain ⟨a, b⟩ := (parts x h).1 ok
    have same : ∀ m (k : Fin g), k.val < m → h k = C.gate x k := by
      intro m
      induction m with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ m ih =>
        intro k hk
        have read : ∀ w : Fin n ⊕ Fin k.val, join x h (wire k w) = join x (C.gate x) (wire k w) := by
          intro w
          cases w with
          | inl i => rfl
          | inr j => exact ih ⟨j.val, _⟩ (by have := j.isLt; show j.val < m; omega)
        rw [b k, C.gate_eq x k, read, read]
    have e : h = C.gate x := funext fun k => same (k.val + 1) k (Nat.lt_succ_self _)
    show join x (C.gate x) C.out = true
    rw [← e]; exact a
  · intro yes
    exact ⟨C.gate x, (parts x _).2 ⟨yes, C.gate_eq x⟩⟩

/-- **A machine from a circuit.** If a circuit of `g` NAND gates recognises the legal
positions, `16 n + 16 g + 9` hidden pieces and `20 n + 24 g + 10` rules are enough. -/
theorem circuit_machine (C : Circuit n g) :
    SamePuzzle C.Accepts (Written (compact C.wiring)) ∧
    (∀ c, c ∈ compact C.wiring → c.length ≤ 3) ∧
    (compact C.wiring).length = 20 * n + 24 * g + 10 ∧
    size (Inner C.wiring) = 16 * n + 16 * g + 9 := by
  obtain ⟨a, b, c, d⟩ := compact_machine C.wiring (wiring_clean C) (wiring_width C)
  rw [wiring_reads] at a
  rw [wiring_count] at c d
  rw [size_fin] at d
  exact ⟨a, b, by omega, by omega⟩

/-! ### Every puzzle -/

/-- All positions of `n` pieces. -/
def positions : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (positions n).bind fun p =>
      [fun i => Fin.cases (motive := fun _ => Bool) false p i,
       fun i => Fin.cases (motive := fun _ => Bool) true p i]

theorem positions_complete : ∀ (n : Nat) (p : Fin n → Bool), p ∈ positions n
  | 0, p => by
    have e : p = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | n + 1, p => by
    refine List.mem_bind.2 ⟨fun i => p i.succ, positions_complete n _, ?_⟩
    have e : p = fun i => Fin.cases (motive := fun _ => Bool) (p 0) (fun i => p i.succ) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : p 0 with
    | false => rw [h] at e; rw [e]; exact List.mem_cons_self _ _
    | true =>
      rw [h] at e; rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

/-- One long rule that forbids the position `p` and nothing else. -/
def forbid (p : Fin n → Bool) : Rule (Fin n ⊕ Empty) := (fins n).map fun i => (.inl i, !p i)

theorem forbid_iff (p x : Fin n → Bool) (h : Empty → Bool) :
    Holds (forbid p) (join x h) ↔ ∃ i, x i = !p i := by
  constructor
  · intro ⟨l, hl, e⟩
    obtain ⟨i, _, r⟩ := List.mem_map.1 hl
    rw [← r] at e
    exact ⟨i, e⟩
  · intro ⟨i, e⟩
    exact ⟨(.inl i, !p i), List.mem_map.2 ⟨i, fins_complete n i, rfl⟩, e⟩

theorem forbid_sharp (p : Fin n → Bool) : Sharp (forbid p) := by
  intro i yes no
  obtain ⟨a, _, e⟩ := List.mem_map.1 yes
  obtain ⟨b, _, f⟩ := List.mem_map.1 no
  have ab : a = b := Sum.inl.inj ((congrArg Prod.fst e).trans (congrArg Prod.fst f).symm)
  have e2 : (!p a) = true := congrArg Prod.snd e
  have f2 : (!p b) = false := congrArg Prod.snd f
  rw [ab, f2] at e2
  exact absurd e2 (by simp)

open Classical in
/-- One long rule for each illegal position. -/
noncomputable def forbidAll (R : (Fin n → Bool) → Prop) : List (Rule (Fin n ⊕ Empty)) :=
  ((positions n).filter fun p => decide (¬ R p)).map forbid

open Classical in
theorem forbidAll_iff (R : (Fin n → Bool) → Prop) (x : Fin n → Bool) (h : Empty → Bool) :
    Written (forbidAll R) x h ↔ R x := by
  unfold Written forbidAll
  rw [meets_map]
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨i, e⟩ := (forbid_iff x x h).1
      (all x (List.mem_filter.2 ⟨positions_complete n x, decide_eq_true no⟩))
    cases x i <;> simp at e
  · intro yes p hp
    have no : ¬ R p := of_decide_eq_true (List.mem_filter.1 hp).2
    apply (forbid_iff p x h).2
    apply Classical.byContradiction
    intro none
    apply no
    have e : x = p := by
      funext i
      cases a : x i <;> cases b : p i <;> first | rfl | exact (none ⟨i, by rw [a, b]; rfl⟩).elim
    exact e ▸ yes

theorem forbidAll_faithful (R : (Fin n → Bool) → Prop) : Faithful R (Written (forbidAll R)) where
  fit x h ok := (forbidAll_iff R x h).1 ok
  fill x rx := ⟨fun e => e.elim, (forbidAll_iff R x _).2 rx⟩
  joined x h g a _ := by
    have e : g = h := funext fun i => i.elim
    rw [e]
    exact .stay a
  shared x y rx ry _ := ⟨fun e => e.elim, (forbidAll_iff R x _).2 rx, (forbidAll_iff R y _).2 ry⟩

/-- Cut the rules again and again until none names more than three pieces. -/
theorem shorten {R : (V → Bool) → Prop} : ∀ (w : Nat) (H : Type) [Listed H]
    (F : List (Rule (V ⊕ H))), Clean F → (∀ c, c ∈ F → c.length ≤ w + 3) →
    Faithful R (Written F) → ∃ (K : Type) (_ : Listed K) (G : List (Rule (V ⊕ K))),
      (∀ c, c ∈ G → c.length ≤ 3) ∧ Faithful R (Written G)
  | 0, H, inst, F, _, small, good => ⟨H, inst, F, small, good⟩
  | w + 1, _, _, _, clean, small, good =>
    shorten w _ _ (split_clean clean) (split_width small) (split_faithful clean good)

/-- **Every puzzle.** Take any set of legal positions of `n` two-position pieces. There is
a machine with finitely many hidden pieces, whose rules name three pieces at most, that is
the same puzzle. -/
theorem every_puzzle (R : (Fin n → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (G : List (Rule (Fin n ⊕ K))),
      (∀ c, c ∈ G → c.length ≤ 3) ∧ SamePuzzle R (Written G) := by
  have clean : Clean (forbidAll R) := by
    intro c hc
    obtain ⟨p, _, e⟩ := List.mem_map.1 hc
    exact e ▸ forbid_sharp p
  have small : ∀ c, c ∈ forbidAll R → c.length ≤ n + 3 := by
    intro c hc
    obtain ⟨p, _, e⟩ := List.mem_map.1 hc
    rw [← e]
    simp [forbid, fins_length]
  obtain ⟨K, inst, G, a, b⟩ := shorten n Empty (forbidAll R) clean small (forbidAll_faithful R)
  exact ⟨K, inst, G, a, b.same⟩

end CompactMachine

#print axioms CompactMachine.compact_machine
#print axioms CompactMachine.circuit_machine
#print axioms CompactMachine.every_puzzle
