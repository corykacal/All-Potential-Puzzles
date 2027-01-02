-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import G
namespace OneLever
open Motion
variable {P V I J E : Type}

/-! ### The box for a puzzle -/

/-- The moves of a puzzle. -/
def Moves (Z : Puzzle P) : Type := {e : P × P // Z.move e.1 e.2}

open Classical in
noncomputable instance [l : Listed P] (Z : Puzzle P) : Listed (Moves Z) where
  all := (l.all.bind fun p => l.all.map fun q => (p, q)).filterMap fun e =>
    if h : Z.move e.1 e.2 then some ⟨e, h⟩ else none
  complete := by
    rintro ⟨⟨p, q⟩, h⟩
    refine List.mem_filterMap.2 ⟨(p, q), List.mem_bind.2 ⟨p, l.complete p,
      List.mem_map.2 ⟨q, l.complete q, rfl⟩⟩, ?_⟩
    have h : Z.move p q := h
    simp [h]

instance [v : Listed V] [p : Listed P] [e : Listed E] : Listed (Part V P E) where
  all := v.all.map .plate ++ (p.all.map (.bar ∘ .inl) ++ (e.all.map (.bar ∘ .inr) ++
    (e.all.map .up ++ (e.all.map .down ++
      [.lift, .drop, .latch, .button, .first, .second, .bolt]))))
  complete i := by
    simp only [List.mem_append, List.mem_map]
    rcases i with v' | (p' | e') | e' | e' | _ | _ | _ | _ | _ | _ | _
    · exact .inl ⟨_, v.complete _, rfl⟩
    · exact .inr (.inl ⟨_, p.complete _, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, e.complete _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, e.complete _, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, e.complete _, rfl⟩))))
    all_goals exact .inr (.inr (.inr (.inr (.inr (by simp)))))

/-- The box has one part for each plate, one for each position, three for each move and seven
more. -/
theorem parts_count [Listed V] [Listed P] [Listed E] :
    size (Part V P E) = size V + size P + 3 * size E + 7 := by
  simp only [size, Listed.all, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  omega

theorem count_bars [v : Listed V] [p : Listed P] : ∃ f : V ⊕ P → Nat,
    (∀ k, f k < v.all.length + p.all.length) ∧ ∀ k k', f k = f k' → k = k' := by
  have hv : ∀ a : V, ∃ n : Nat, v.all[n]? = some a := fun a => List.getElem?_of_mem (v.complete a)
  have hp : ∀ a : P, ∃ n : Nat, p.all[n]? = some a := fun a => List.getElem?_of_mem (p.complete a)
  have lv : ∀ a, (hv a).choose < v.all.length := fun a =>
    (List.getElem?_eq_some.1 (hv a).choose_spec).1
  have lp : ∀ a, (hp a).choose < p.all.length := fun a =>
    (List.getElem?_eq_some.1 (hp a).choose_spec).1
  refine ⟨fun | .inl a => (hv a).choose | .inr a => v.all.length + (hp a).choose, ?_, ?_⟩
  · rintro (a | a) <;> simp only
    · have := lv a; omega
    · have := lp a; omega
  · rintro (a | a) (b | b) e <;> simp only at e
    · have x := (hv a).choose_spec
      rw [e, (hv b).choose_spec] at x
      rw [Option.some.inj x]
    · have := lv a; omega
    · have := lv b; omega
    · have x := (hp a).choose_spec
      rw [Nat.add_left_cancel e, (hp b).choose_spec] at x
      rw [Option.some.inj x]

/-- The box of a puzzle. A plate is high when it is on, or the other way round if `way` says so. -/
noncomputable def sketch [Listed P] (Z : Puzzle P) (face : P → V → Bool) (way : V → Bool) :
    Sketch V P (Moves Z) where
  high p v := face p v == way v
  src e := e.1.1
  dst e := e.1.2
  one e := ¬ Z.move e.1.2 e.1.1
  idx := (count_bars (V := P) (P := Moves Z)).choose
  top := _
  idx_lt := (count_bars (V := P) (P := Moves Z)).choose_spec.1
  idx_inj := (count_bars (V := P) (P := Moves Z)).choose_spec.2

theorem suits [Listed P] {Z : Puzzle P} {face : P → V → Bool} {way : V → Bool}
    {lever latch : Bool} (h : Allowed lever latch Z face way) :
    (sketch Z face way).Suits lever latch where
  way := by
    refine (Classical.em (lever = true)).imp id fun y => ?_
    have same := h.same.resolve_left y
    have up := h.up.resolve_left y
    rintro ⟨⟨p, q⟩, m⟩
    have m : Z.move p q := m
    simp only [Sketch.Sinks, Sketch.Rises, sketch]
    have key : ∀ v w, (face p v == way v) = true → (face q v == way v) = false →
        (face p w == way w) = false → (face q w == way w) = true → False := by
      intro v w a b c d
      have s := same p q v w m
      revert a b c d s
      cases face p v <;> cases face q v <;> cases face p w <;> cases face q w <;>
        cases way v <;> cases way w <;> simp
    by_cases one : Z.move q p
    · by_cases r : ∃ v, (face p v == way v) = true ∧ (face q v == way v) = false
      · obtain ⟨v, a, b⟩ := r
        exact .inr ⟨fun w ⟨c, d⟩ => key v w a b c d, fun n => n one⟩
      · exact .inl fun v k => r ⟨v, k⟩
    · refine .inl fun v ⟨a, b⟩ => ?_
      have s := up p q v m one
      revert a b s
      cases face p v <;> cases face q v <;> cases way v <;> simp
  latch := by
    refine h.back.imp id fun back e n => n (back _ _ e.2)

/-- The box as a toy. It can be put together in every position of the puzzle. -/
noncomputable def toy [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool) (way : V → Bool)
    (lever latch : Bool) : Toy V (Part V P (Moves Z)) where
  box := (sketch Z face way).box lever latch
  start a := ∃ p, a = ((sketch Z face way).home p).pos
  part := .plate
  off v := ⟨0, 0, val (!way v)⟩
  axis _ := .z
  sense := way

section plays
variable [Listed P] [Listed V] {Z : Puzzle P} {face : P → V → Bool} {way : V → Bool}
  {lever latch : Bool}

theorem toy_on (v : V) : (toy Z face way lever latch).on v = ⟨0, 0, val (way v)⟩ := by
  show Axis.go .z (if way v then 1 else -1) ⟨0, 0, val (!way v)⟩ = _
  cases way v <;> rfl

theorem reached {a} (h : (toy Z face way lever latch).Reached a) :
    ∃ s, a = s.pos ∧ (sketch Z face way).Good s ∧ Sketch.Tied lever s := by
  induction h with
  | start h _ =>
    obtain ⟨p, rfl⟩ := h
    exact ⟨_, rfl, Sketch.home_good p, fun _ => rfl⟩
  | push _ h ih =>
    obtain ⟨s, rfl, g, c⟩ := ih
    have h : ((sketch Z face way).box lever latch).Push _ _ _ _ := h
    obtain ⟨s', rfl, g'⟩ := Sketch.push_good g h
    exact ⟨s', rfl, g', Sketch.keeps_tied c h⟩

theorem seen_iff (s : Sketch.St V P (Moves Z)) (v : V) :
    (toy Z face way lever latch).seen s.pos v = (s.plate v == way v) := by
  unfold Toy.seen
  rw [toy_on]
  have k : s.pos ((toy Z face way lever latch).part v) = ⟨0, 0, val (way v)⟩ ↔
      s.plate v = way v :=
    ⟨fun e => val_inj (congrArg Cell.z e), fun e => by rw [← e]; rfl⟩
  simp only [k]
  cases s.plate v <;> cases way v <;> simp

/-- **The box is the puzzle.** -/
theorem toy_plays (h : Allowed lever latch Z face way)
    (differ : ∀ p q, face p = face q → p = q) : (toy Z face way lever latch).Plays Z face := by
  let T := toy Z face way lever latch
  let G := sketch Z face way
  have u := suits h
  have high : ∀ {p q}, G.high p = G.high q → p = q := fun {p q} e => differ p q (funext fun v => by
    have e : (face p v == way v) = (face q v == way v) := congrFun e v
    revert e; cases face p v <;> cases face q v <;> cases way v <;> simp)
  have exist : ∀ a : {a // T.Reached a}, ∃ p, ∀ s : Sketch.St V P (Moves Z), a.1 = s.pos →
      s.plate = G.high p := by
    rintro ⟨a, r⟩
    obtain ⟨s, rfl, g, c⟩ := reached r
    obtain ⟨p, e⟩ := Sketch.shows u g c
    exact ⟨p, fun s' e' => (funext fun v => val_inj (congrArg Cell.z (congrFun e' (.plate v)).symm)
      : s'.plate = s.plate).trans e⟩
  let look : {a // T.Reached a} → P := fun a => (exist a).choose
  have look_eq : ∀ (s : Sketch.St V P (Moves Z)) (r : T.Reached s.pos),
      s.plate = G.high (look ⟨s.pos, r⟩) := fun s r => (exist ⟨s.pos, r⟩).choose_spec s rfl
  have look_of : ∀ (s : Sketch.St V P (Moves Z)) (r : T.Reached s.pos) p, s.plate = G.high p →
      look ⟨s.pos, r⟩ = p := fun s r p e => high ((look_eq s r).symm.trans e)
  have begin_ : ∀ p, T.Reached (G.home p).pos := fun p =>
    .start ⟨p, rfl⟩ (Sketch.home_good p).clear
  have hush : ∀ {s s'}, G.Hush lever latch s s' → ∀ r : T.Reached s.pos, ∃ r' : T.Reached s'.pos,
      (T.mech look).Play ⟨s.pos, r⟩ 0 ⟨s'.pos, r'⟩ := by
    intro s s' q r
    induction q with
    | stay => exact ⟨r, .stay⟩
    | @step a b _ hop e ih =>
      obtain ⟨ra, p⟩ := ih
      obtain ⟨w, t, k⟩ := hop
      refine ⟨.push ra k, .still p ⟨w, t, k⟩ ?_⟩
      exact look_of b _ _ (e.trans (look_eq a ra))
  have sound : ∀ {a b}, (T.mech look).step a b → look b ≠ look a → Z.move (look a) (look b) := by
    rintro ⟨a, ra⟩ ⟨b, rb⟩ ⟨w, t, k⟩ ne
    obtain ⟨s, rfl, g, c⟩ := reached ra
    obtain ⟨s', rfl, g', c'⟩ := reached rb
    have k : (G.box lever latch).Push _ _ _ _ := k
    have ne : s'.plate ≠ s.plate := fun e => ne (look_of s' rb _ (e.trans (look_eq s ra)))
    obtain ⟨e, ⟨h1, h2⟩ | ⟨no, h1, h2⟩⟩ := Sketch.step_sound u g g' c c' k ne
    · rw [look_of s ra _ h1, look_of s' rb _ h2]; exact e.2
    · rw [look_of s ra _ h1, look_of s' rb _ h2]
      exact Classical.byContradiction no
  refine ⟨fun a r v => ?_, look, fun ⟨a, r⟩ => ?_, fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
  · obtain ⟨s, rfl, _⟩ := reached r
    rw [toy_on]
    show (⟨0, 0, val (s.plate v)⟩ : Cell) = ⟨0, 0, val (!way v)⟩ ∨ _ = _
    cases h : s.plate v <;> cases h' : way v <;> simp [h, h', Sketch.St.pos, toy]
  · obtain ⟨s, rfl, _⟩ := reached r
    funext v
    have e : s.plate v = (face (look ⟨s.pos, r⟩) v == way v) := congrFun (look_eq s r) v
    show _ = (toy Z face way lever latch).seen s.pos v
    rw [seen_iff, e]
    cases face (look ⟨s.pos, r⟩) v <;> cases way v <;> rfl
  · exact ⟨⟨_, begin_ p⟩, look_of _ _ _ rfl⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | @still _ b c _ _ e ih =>
      have e : look c = look b := e
      show Z.Route _ _ (look c)
      rw [e]; exact ih
    | turn _ m e ih => exact .move ih (sound m e)
  · intro route
    have go : ∀ {p k q}, Z.Route p k q → ∀ s, look s = p →
        ∃ t, (T.mech look).Play s k t ∧ look t = q := by
      intro p k q route
      induction route with
      | stay => exact fun s e => ⟨s, .stay, e⟩
      | @move k q r _ m ih =>
        intro s e
        obtain ⟨⟨a, ra⟩, play, e⟩ := ih s e
        obtain ⟨st, rfl, g, c⟩ := reached ra
        have see : st.plate = G.high q := by rw [look_eq st ra, e]
        obtain ⟨rh, p1⟩ := hush (Sketch.to_home (latch := latch) g c see) ra
        obtain ⟨x, y, h1, h2, ⟨w, t, h3⟩, h4⟩ := Sketch.make_move u (⟨(q, r), m⟩ : Moves Z)
        obtain ⟨rx, p2⟩ := hush h1 rh
        have ly := look_of y (.push rx h3) r h4
        have lx := look_of x rx q h2
        have all := (play.trans p1).trans p2
        refine ⟨⟨y.pos, .push rx h3⟩, .turn all ⟨w, t, h3⟩ ?_, ly⟩
        show look _ ≠ look _
        rw [ly, lx]
        intro e
        rw [e] at m
        exact Z.changes _ m
    exact go route s rfl

end plays

/-! ### The theorems -/

/-- **A box for every allowed puzzle.** Its walls and all its parts are connected blocks made of
cubes. It has one part for each plate, one for each position, three for each move and seven more
(`parts_count`). It has a lever and a latch only if the puzzle is allowed to use them. -/
theorem builds [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) (lever latch : Bool) (way : V → Bool)
    (h : Allowed lever latch Z face way) : ∃ T : Toy V (Part V P (Moves Z)),
      (T.box.lever ≠ none ↔ lever = true) ∧ (T.box.latch ≠ none ↔ latch = true) ∧
      Whole T.box.wall ∧ (∀ i, Whole (T.box.body i)) ∧ T.Plays Z face :=
  ⟨toy Z face way lever latch,
    by show (if lever then _ else _) ≠ none ↔ _; cases lever <;> simp,
    by show (if latch then _ else _) ≠ none ↔ _; cases latch <;> simp,
    Plan.wall_whole _, fun _ => Plan.shape_whole _ _, toy_plays h differ⟩

/-- **Exactly these puzzles.** The position is read directly on plates with two places. The list of
puzzles that a box can be is known for each of the four cases, with or without one lever and with
or without one latch. -/
theorem which_puzzles [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) (lever latch : Bool) :
    (∃ (I : Type) (T : Toy V I), (T.box.lever ≠ none → lever = true) ∧
      (T.box.latch ≠ none → latch = true) ∧ T.Plays Z face) ↔
    ∃ way, Allowed lever latch Z face way := by
  constructor
  · rintro ⟨I, T, a, b, p⟩
    exact only_allowed T Z face lever latch a b p
  · rintro ⟨way, h⟩
    obtain ⟨T, a, b, _, _, p⟩ := builds Z face differ lever latch way h
    exact ⟨_, T, a.1, b.1, p⟩

/-- **With one lever and no latch a box can be exactly the puzzles whose moves can be reversed.** -/
theorem one_lever [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) :
    (∃ (I : Type) (T : Toy V I), T.box.latch = none ∧ T.Plays Z face) ↔
      ∀ p q, Z.move p q → Z.move q p := by
  have k := which_puzzles Z face differ true false
  constructor
  · rintro ⟨I, T, b, p⟩
    obtain ⟨_, h⟩ := k.1 ⟨I, T, fun _ => rfl, fun n => absurd b n, p⟩
    exact h.back.resolve_left (by simp)
  · intro h
    obtain ⟨I, T, _, b, p⟩ := k.2 ⟨fun _ => true, .inr h, .inl rfl, .inl rfl⟩
    exact ⟨I, T, Classical.byContradiction fun n => (by cases b n), p⟩

/-- **One lever and one latch make every finite puzzle,** seen directly on the plates. -/
theorem every_puzzle [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) : ∃ (I : Type) (T : Toy V I), T.Plays Z face := by
  obtain ⟨I, T, _, _, p⟩ := (which_puzzles Z face differ true true).2
    ⟨fun _ => true, .inl rfl, .inl rfl, .inl rfl⟩
  exact ⟨I, T, p⟩

/-- Three plates. Exactly one of them is up, and any other one can take its place in one move. -/
def oneUp : Puzzle (Fin 3) := ⟨fun p q => p ≠ q, fun _ h => h rfl⟩

def oneUpFace (p v : Fin 3) : Bool := decide (p = v)

instance : Listed (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- **What a lever adds.** No box without a lever is this puzzle, whatever the shape and number of
its solids are, and a latch doesn't help. A box with one lever is this puzzle. -/
theorem one_of_three :
    (¬ ∃ (I : Type) (T : Toy (Fin 3) I), T.box.lever = none ∧ T.Plays oneUp oneUpFace) ∧
    ∃ (I : Type) (T : Toy (Fin 3) I), T.box.latch = none ∧ T.Plays oneUp oneUpFace := by
  constructor
  · rintro ⟨I, T, a, p⟩
    obtain ⟨way, h⟩ := only_allowed T oneUp oneUpFace false true (fun n => absurd a n)
      (fun _ => rfl) p
    have s := h.same.resolve_left (by simp)
    have a := s 0 1 0 1 (by simp [oneUp]) (by decide) (by decide)
    have b := s 1 2 1 2 (by simp [oneUp]) (by decide) (by decide)
    have c := s 0 2 0 2 (by simp [oneUp]) (by decide) (by decide)
    revert a b c
    simp only [oneUpFace]
    cases way 0 <;> cases way 1 <;> cases way 2 <;> decide
  · refine (one_lever oneUp oneUpFace (fun p q e => ?_)).2 fun p q h e => h e.symm
    have := congrFun e p
    simp [oneUpFace] at this
    exact this.symm

end OneLever

#print axioms OneLever.only_allowed
#print axioms OneLever.builds
#print axioms OneLever.which_puzzles
#print axioms OneLever.one_lever
#print axioms OneLever.every_puzzle
#print axioms OneLever.one_of_three
#print axioms OneLever.parts_count
