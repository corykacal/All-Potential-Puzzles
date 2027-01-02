/-!
One box of moderate size plays every puzzle whose moves are easy to check.

Prepend `UniversalPuzzle.lean`.

The theorem `one_box` of that file has a box for all puzzles with N positions, but it needs a switch
for every pair of positions. The Rubik's Cube has more than 10^19 positions, so this is hopeless.
The box of this file does not care how many positions there are. What counts is how hard it is to
check a single move.

What a puzzle player should take away. Describe a position by a picture of n bits, for instance by
the colors of all stickers. Suppose that a circuit of g NAND gates can look at two different
pictures and say whether they show the same position or positions joined by a move. Then take the
one box that is made for the numbers n and g, and set its switches once for this puzzle. From now on
the box is the puzzle. For another puzzle set the switches again. During play the switches are never
touched.

What is proved:

* `circuit_box`. For all n and g there is one box with 4 g n + g^2 + 2 n + 1 switches,
  36 g n + 9 g^2 + 22 n + 3 g + 4 pieces and 84 g n + 21 g^2 + 52 n + 7 g + 3 rules that name at
  most three pieces each. Every circuit with at most g gates on two pictures of n bits has a setting
  of the switches with which the box is the machine of this circuit. So for every puzzle for which
  the circuit is right, the box plays the puzzle if and only if every move can be undone and every
  position has a picture.
* `one_small_box`. The same with simple bounds and with the meaning of playing written out. Let
  N = 2 n + g + 1. The box has at most N^2 switches, 9 N^2 pieces and 21 N^2 rules. Between any two
  legal states, whatever their hidden pieces are doing, it can be played with exactly k changes of
  the reading if and only if the puzzle has a solution with exactly k moves. At most 18 (k + 3) N^2
  moves of pieces are enough for that.
* `undoable_simple`. No finite puzzle is left out. A puzzle with N positions whose moves can be
  undone has a move test with 4 N^2 + 8 N + 3 gates on pictures of N bits.
* `stickers_simple`. Every sticker puzzle with m turns on pictures of n bits has a move test with
  m (7 n + 3) + 3 gates, if every turn can be turned back.
* `sticker_box`. For sticker puzzles alone there is a much smaller box. With p places, 2^c colors and
  at most m turns, each of which can be turned back, it has m p^2 switches, one for every turn and
  every two places. The switch says whether the turn carries a sticker from the one place to the
  other.
* `cube_box`. One box with 27648 switches, 783481 pieces and 1828212 rules plays every sticker puzzle
  with 48 places, eight colors and at most twelve turns, each of which can be turned back. The
  Rubik's Cube with its quarter turns is one of them. Here a position is any way to color the 48
  places. Whoever starts from the solved cube meets exactly the positions of the real cube.
* `universal`. The part that has nothing to do with puzzles. One circuit with switches computes
  whatever any circuit with at most g gates computes.

How it works. The circuit inside the box imitates a given circuit gate by gate. Each of the two
inputs of an imitated gate has a row of switches, one for every wire that it may read. Such a wire
is a bit of a picture or an earlier gate. The switch of the right wire is on and the others are off.
Three gates for every wire in the row pass on the value of the chosen wire (`pick_gates`). One more
row chooses the wire that carries the answer. When the given circuit has fewer than g gates, the
last gates are idle and nobody reads them. One last switch always stays off and supplies the
constant "no". The machine of `UniversalPuzzle.lean` for this single circuit is the box, and
`machine_plays` and `rules_iff` do the rest.

Circuits that imitate all circuits of a given size are classical. They go back to Valiant (Universal
Circuits, STOC 1976, https://doi.org/10.1145/800113.803649), whose circuit has size of order
g log g, and this order is the best possible. Both facts are quoted from Liu, Yu, Zhao, Zhang, Liu
and Hu (CRYPTO 2021, https://iacr.org/archive/crypto2021/12826030/12826030.pdf). Valiant's paper
itself was not consulted. The simple circuit here has about 3 g^2 gates, which is enough for a
polynomial bound. The companion file `SlimBox.lean` has a box with a number of switches of the order
g log g and shows that this order cannot be improved.

Not covered. The file is about logic only. It does not cover solid parts, friction, tolerance or how
the switches are held in place. It does not say how hard it is to find a solution. It does not claim
that the numbers of switches, pieces and rules are the least possible. That the table `rubik` is the
Rubik's Cube is not proved here. A separate computation found that its turns generate a group with
43252003274489856000 elements, which is the known number of positions of the cube.
-/

namespace CircuitBox

open UniversalPuzzle

variable {A J V W P : Type} {g : Nat}

/-! ### Counting -/

instance : Listed Unit := ⟨[()], fun _ => List.mem_cons_self _ _⟩

instance : Listed Empty := ⟨[], fun e => e.elim⟩

instance : Listed (Fin g) := ⟨fins g, fins_complete g⟩

instance [Listed A] [Listed J] : Listed (A ⊕ J) where
  all := Listed.all.map .inl ++ Listed.all.map .inr
  complete a := by
    cases a with
    | inl a => exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩))
    | inr a => exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩))

instance : Listed Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

instance [Listed A] [Listed J] : Listed (A × J) where
  all := Listed.all.bind fun a => Listed.all.map fun j => (a, j)
  complete a := List.mem_bind.2 ⟨a.1, Listed.complete _, List.mem_map.2 ⟨a.2, Listed.complete _, rfl⟩⟩

theorem size_unit : size Unit = 1 := rfl

theorem size_empty : size Empty = 0 := rfl

theorem size_fin : size (Fin g) = g := fins_length g

theorem size_sum [Listed A] [Listed J] : size (A ⊕ J) = size A + size J := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (A ⊕ J)).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

theorem size_prod [Listed A] [Listed J] : size (A × J) = size A * size J := by
  have h := length_bind (f := fun a : A => (Listed.all : List J).map fun j => (a, j)) (n := size J)
    Listed.all fun a => List.length_map _ _
  rw [Nat.mul_comm]
  exact h

theorem size_two [Listed A] : size (Bool × A) = 2 * size A := size_prod

/-! ### Reading one source out of many -/

theorem has_eq {C : Gates J g} {f h : (J → Bool) → Bool} (a : C.Has f) (e : ∀ x, f x = h x) :
    C.Has h := (funext e : f = h) ▸ a

/-- The switches `t` choose among the sources in the list. The values of the sources are `v`. The
result is on when the switch and the value of some source are both on, or when `b` is on. -/
def pick (b : Bool) (t v : W → Bool) : List W → Bool
  | [] => b
  | a :: l => (t a && v a) || pick b t v l

/-- If exactly the switch of the source `a` is on, the value of `a` is read. -/
theorem pick_one {t v : W → Bool} {a : W} (on : ∀ w, t w = true ↔ w = a) :
    ∀ l : List W, a ∈ l → pick false t v l = v a := by
  have iff : ∀ l : List W, pick false t v l = true ↔ a ∈ l ∧ v a = true := by
    intro l
    induction l with
    | nil => simp [pick]
    | cons c l ih =>
      show ((t c && v c) || pick false t v l) = true ↔ _
      rw [Bool.or_eq_true, Bool.and_eq_true, ih, on, List.mem_cons]
      constructor
      · intro h
        rcases h with ⟨e, h⟩ | ⟨m, h⟩
        · exact ⟨Or.inl e.symm, e ▸ h⟩
        · exact ⟨Or.inr m, h⟩
      · intro ⟨m, h⟩
        rcases m with e | m
        · exact Or.inl ⟨e.symm, e ▸ h⟩
        · exact Or.inr ⟨m, h⟩
  intro l m
  have h := iff l
  cases e : v a with
  | true => exact h.2 ⟨m, e⟩
  | false =>
    cases f : pick false t v l with
    | false => rfl
    | true => exact absurd (h.1 f).2 (by rw [e]; simp)

/-- Three gates for every source are enough to read the chosen source. -/
theorem pick_gates {b : (A → Bool) → Bool} {t v : W → (A → Bool) → Bool} : ∀ (l : List W) {g : Nat}
    (C : Gates A g), C.Has b → (∀ w, C.Has (t w)) → (∀ w, C.Has (v w)) →
    ∃ (G : Nat) (D : Gates A G), G = g + 3 * l.length ∧ (∀ f, C.Has f → D.Has f) ∧
      D.Has fun z => pick (b z) (fun w => t w z) (fun w => v w z) l
  | [], g, C, hb, _, _ => ⟨g, C, rfl, fun _ h => h, hb⟩
  | a :: l, g, C, hb, ht, hv => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := pick_gates l C hb ht hv
    obtain ⟨D2, k2, n2⟩ := grow D1 n1 n1
    obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ (k1 _ (ht a))) (k2 _ (k1 _ (hv a)))
    obtain ⟨D4, k4, n4⟩ := grow D3 n3 (k3 _ n2)
    refine ⟨g1 + 3, D4, by rw [List.length_cons]; omega,
      fun f hf => k4 _ (k3 _ (k2 _ (k1 _ hf))), has_eq n4 fun z => ?_⟩
    show _ = ((t a z && v a z) || pick (b z) (fun w => t w z) (fun w => v w z) l)
    cases t a z <;> cases v a z <;> cases pick (b z) (fun w => t w z) (fun w => v w z) l <;> rfl

/-! ### Simulating a circuit -/

/-- The switches of the simulated gates. The gate with number `g` has one switch for each of its
two inputs and each source that it may read. A source is an input of the circuit or an earlier
gate. -/
def Wiring (J : Type) : Nat → Type
  | 0 => Empty
  | g + 1 => Wiring J g ⊕ (Bool × (J ⊕ Fin g))

/-- All switches of the simulated gates. -/
def wirings (J : Type) [Listed J] : (g : Nat) → Listed (Wiring J g)
  | 0 => inferInstanceAs (Listed Empty)
  | g + 1 =>
    have := wirings J g
    inferInstanceAs (Listed (Wiring J g ⊕ (Bool × (J ⊕ Fin g))))

instance [Listed J] : Listed (Wiring J g) := wirings J g

theorem size_wiring (J : Type) [Listed J] : ∀ g : Nat,
    size (Wiring J g) + g = 2 * (g * size J) + g * g
  | 0 => by
    show size Empty + 0 = _
    rw [size_empty, Nat.zero_mul]
  | g + 1 => by
    have ih := size_wiring J g
    have e : size (Wiring J (g + 1)) = size (Wiring J g) + 2 * (size J + g) := by
      have h : size (Wiring J (g + 1)) = size (Wiring J g ⊕ (Bool × (J ⊕ Fin g))) := rfl
      rw [h, size_sum, size_two, size_sum, size_fin]
    have a : (g + 1) * size J = g * size J + size J := Nat.succ_mul _ _
    have b : (g + 1) * (g + 1) = g * g + g + g + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]
      rfl
    rw [e, a, b]
    omega

/-- The values of the simulated gates when the switches are at `t` and the inputs are `x`. Every
gate reads the sources that its switches choose. -/
def sim [Listed J] (b : Bool) (x : J → Bool) : {g : Nat} → (Wiring J g → Bool) → Fin g → Bool
  | 0, _ => fun k => k.elim0
  | g + 1, t => fun k =>
    if h : k.val < g then sim b x (fun s => t (.inl s)) ⟨k.val, h⟩
    else !(pick b (fun w => t (.inr (false, w))) (join x (sim b x fun s => t (.inl s))) Listed.all &&
      pick b (fun w => t (.inr (true, w))) (join x (sim b x fun s => t (.inl s))) Listed.all)

theorem sim_old [Listed J] (b : Bool) (x : J → Bool) (t : Wiring J (g + 1) → Bool) (k : Fin g) :
    sim b x t k.castSucc = sim b x (fun s => t (.inl s)) k := by
  show (if h : k.val < g then sim b x (fun s => t (.inl s)) ⟨k.val, h⟩ else _) = _
  rw [dif_pos k.isLt]

theorem sim_new [Listed J] (b : Bool) (x : J → Bool) (t : Wiring J (g + 1) → Bool) :
    sim b x t (Fin.last g) =
      !(pick b (fun w => t (.inr (false, w))) (join x (sim b x fun s => t (.inl s))) Listed.all &&
        pick b (fun w => t (.inr (true, w))) (join x (sim b x fun s => t (.inl s))) Listed.all) := by
  show (if h : g < g then sim b x (fun s => t (.inl s)) ⟨g, h⟩ else _) = _
  rw [dif_neg (Nat.lt_irrefl g)]

open Classical in
/-- The setting of the switches for a given circuit. A switch is on when the circuit has the wire
that it stands for. -/
noncomputable def wire : {g : Nat} → Gates J g → Wiring J g → Bool
  | 0, .none => fun e => e.elim
  | _ + 1, .add C a b => fun s =>
    match s with
    | .inl s => wire C s
    | .inr (false, w) => decide (w = a)
    | .inr (true, w) => decide (w = b)

open Classical in
/-- With the setting for the circuit `C`, every simulated gate has the value of the gate of `C`. -/
theorem sim_wire [Listed J] (x : J → Bool) : ∀ {g : Nat} (C : Gates J g),
    sim false x (wire C) = C.value x
  | 0, .none => funext fun k => k.elim0
  | g + 1, .add C a b => by
    have ih := sim_wire x C
    funext k
    by_cases hk : k.val < g
    · have e : k = Fin.castSucc ⟨k.val, hk⟩ := rfl
      rw [e, sim_old]
      exact (congrFun ih _).trans (congrFun (value_up C a b x) ⟨k.val, hk⟩).symm
    · have e : k = Fin.last g := Fin.ext (by have := k.isLt; show k.val = g; omega)
      rw [e, sim_new, value_new]
      have old : (sim false x fun s => wire (C.add a b) (.inl s)) = C.value x := ih
      rw [old, pick_one (a := a) _ _ (Listed.complete a), pick_one (a := b) _ _ (Listed.complete b)]
      · exact fun w => ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
      · exact fun w => ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- The number of gates that simulate `g` gates on `j` inputs. -/
def cost (j : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 => cost j g + 6 * (j + g) + 1

theorem cost_eq (j : Nat) : ∀ g : Nat, cost j g + 2 * g = 6 * (g * j) + 3 * (g * g)
  | 0 => by
    show 0 + 2 * 0 = 6 * (0 * j) + 3 * (0 * 0)
    rw [Nat.zero_mul]
  | g + 1 => by
    have ih := cost_eq j g
    have e : cost j (g + 1) = cost j g + 6 * (j + g) + 1 := rfl
    have a : (g + 1) * j = g * j + j := Nat.succ_mul _ _
    have b : (g + 1) * (g + 1) = g * g + g + g + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]
      rfl
    rw [e, a, b]
    omega

/-- Gates for the simulation. The input `j` is at `inp j`, the switch `s` is at `sw s`, and the
switch that stays off is at `off`. -/
theorem sim_gates [Listed J] (off : A) (inp : J → A) : ∀ (g : Nat) (sw : Wiring J g → A)
    {g0 : Nat} (C : Gates A g0), ∃ (G : Nat) (D : Gates A G), G = g0 + cost (size J) g ∧
      (∀ f, C.Has f → D.Has f) ∧
      ∀ k, D.Has fun z => sim (z off) (fun j => z (inp j)) (fun s => z (sw s)) k
  | 0, _, g0, C => ⟨g0, C, rfl, fun _ h => h, fun k => k.elim0⟩
  | g + 1, sw, g0, C => by
    obtain ⟨G1, D1, e1, k1, n1⟩ := sim_gates off inp g (fun s => sw (.inl s)) C
    have val : ∀ w : J ⊕ Fin g, D1.Has fun z =>
        join (fun j => z (inp j)) (sim (z off) (fun j => z (inp j)) fun s => z (sw (.inl s))) w := by
      intro w
      cases w with
      | inl j => exact has_input D1 (inp j)
      | inr k => exact n1 k
    obtain ⟨G2, D2, e2, k2, n2⟩ := pick_gates (t := fun w z => z (sw (.inr (false, w))))
      Listed.all D1 (has_input D1 off) (fun w => has_input D1 _) val
    obtain ⟨G3, D3, e3, k3, n3⟩ := pick_gates (t := fun w z => z (sw (.inr (true, w))))
      Listed.all D2 (has_input D2 off) (fun w => has_input D2 _) fun w => k2 _ (val w)
    obtain ⟨D4, k4, n4⟩ := grow D3 (k3 _ n2) n3
    refine ⟨G3 + 1, D4, ?_, fun f hf => k4 _ (k3 _ (k2 _ (k1 _ hf))), fun k => ?_⟩
    · have all : (Listed.all : List (J ⊕ Fin g)).length = size J + g := by
        have h := size_sum (A := J) (J := Fin g)
        rw [size_fin] at h
        exact h
      rw [all] at e2 e3
      show _ = g0 + (cost (size J) g + 6 * (size J + g) + 1)
      omega
    · by_cases hk : k.val < g
      · have e : k = Fin.castSucc ⟨k.val, hk⟩ := rfl
        rw [e]
        simp only [sim_old]
        exact k4 _ (k3 _ (k2 _ (n1 _)))
      · have e : k = Fin.last g := Fin.ext (by have := k.isLt; show k.val = g; omega)
        rw [e]
        simp only [sim_new]
        exact n4

/-- A circuit can be padded with idle gates. -/
theorem pad : ∀ (d : Nat) {g : Nat} (C : Gates J g) (out : J ⊕ Fin g),
    ∃ (D : Gates J (g + d)) (w : J ⊕ Fin (g + d)), ∀ x,
      join x (D.value x) w = join x (C.value x) out
  | 0, _, C, out => ⟨C, out, fun _ => rfl⟩
  | d + 1, _, C, out => by
    obtain ⟨D, w, h⟩ := pad d C out
    exact ⟨D.add w w, up w, fun x => by rw [join_up, value_up]; exact h x⟩

/-- All switches: the wiring of the gates, one switch for each wire that may carry the answer, and
one switch that always stays off. -/
abbrev Switch (J : Type) (g : Nat) := Wiring J g ⊕ ((J ⊕ Fin g) ⊕ Unit)

theorem size_switch [Listed J] : size (Switch J g) = 2 * (g * size J) + g * g + size J + 1 := by
  have h := size_wiring J g
  rw [size_sum, size_sum, size_sum, size_fin, size_unit]
  omega

open Classical in
/-- **One circuit computes what every small circuit computes.** Its inputs are the inputs of the
small circuit and the switches. For every circuit with at most `g` gates there is a setting of the
switches with which the answers agree on all inputs. -/
theorem universal [Listed J] (g : Nat) (inp : J → A) (sw : Switch J g → A) :
    ∃ (G : Nat) (U : Gates A G) (w : A ⊕ Fin G),
      G = 6 * (g * size J) + 3 * (g * g) + 3 * size J + g ∧
      ∀ g', g' ≤ g → ∀ (C : Gates J g') (out : J ⊕ Fin g'), ∃ σ : Switch J g → Bool,
        ∀ z : A → Bool, (∀ s, z (sw s) = σ s) →
          join z (U.value z) w = join (fun j => z (inp j)) (C.value fun j => z (inp j)) out := by
  obtain ⟨G1, D1, e1, _, n1⟩ := sim_gates (sw (.inr (.inr ()))) inp g (fun s => sw (.inl s)) .none
  have val : ∀ w : J ⊕ Fin g, D1.Has fun z => join (fun j => z (inp j))
      (sim (z (sw (.inr (.inr ())))) (fun j => z (inp j)) fun s => z (sw (.inl s))) w := by
    intro w
    cases w with
    | inl j => exact has_input D1 (inp j)
    | inr k => exact n1 k
  obtain ⟨G2, D2, e2, _, w, n2⟩ := pick_gates (t := fun w z => z (sw (.inr (.inl w))))
    Listed.all D1 (has_input D1 (sw (.inr (.inr ())))) (fun w => has_input D1 _) val
  refine ⟨G2, D2, w, ?_, ?_⟩
  · have all : (Listed.all : List (J ⊕ Fin g)).length = size J + g := by
      have h := size_sum (A := J) (J := Fin g)
      rw [size_fin] at h
      exact h
    have c := cost_eq (size J) g
    rw [all] at e2
    omega
  · intro g' le C out
    obtain ⟨d, hd⟩ := Nat.le.dest le
    subst hd
    obtain ⟨D, o, h⟩ := pad d C out
    refine ⟨fun s =>
      match s with
      | .inl s => wire D s
      | .inr (.inl w) => decide (w = o)
      | .inr (.inr ()) => false, fun z hz => ?_⟩
    refine (n2 z).trans (Eq.trans ?_ (h _))
    have off : z (sw (.inr (.inr ()))) = false := hz _
    have wires : (fun s => z (sw (.inl s))) = wire D := funext fun s => hz (.inl s)
    show pick (z (sw (.inr (.inr ())))) (fun w => z (sw (.inr (.inl w))))
      (join (fun j => z (inp j)) (sim (z (sw (.inr (.inr ())))) (fun j => z (inp j))
        fun s => z (sw (.inl s)))) Listed.all = _
    rw [off, wires, sim_wire]
    refine pick_one (fun w => ?_) _ (Listed.complete o)
    rw [hz]
    exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-! ### The box -/

/-- The circuits that we simulate have no switches of their own. Their inputs are the bits of the
two pictures, and the circuit of the box sees the same bits. -/
def bits {S : Type} : Input V Empty → Input V S
  | .inl b => .inl b
  | .inr e => e.elim

theorem seen_bits {S : Type} (x y : V → Bool) (σ : S → Bool) :
    (fun j => seen x y σ (bits j)) = seen x y fun e : Empty => e.elim := by
  funext j
  rcases j with ⟨c, v⟩ | e
  · cases c <;> rfl
  · exact e.elim

/-- **From one circuit for all circuits to one box for all puzzles.** The circuit `U` with the
switches at `σ` answers like the circuit `C`, and `C` is right for the puzzle `Z`. Then the machine
of `U` with this setting plays `Z` if and only if every move can be undone and every position has a
picture. -/
theorem box_plays {S : Type} [Listed V] {G : Nat} {U : Gates (Input V S) G} {w : Input V S ⊕ Fin G}
    {σ : S → Bool} {C : Gates (Input V Empty) g} {out : Input V Empty ⊕ Fin g}
    (h : ∀ z : Input V S → Bool, (∀ s, z (.inr s) = σ s) →
      join z (U.value z) w = join (fun j => z (bits j)) (C.value fun j => z (bits j)) out)
    {Z : Puzzle P} {pos : (V → Bool) → P} (right : Right C out (fun e => e.elim) pos Z) :
    (Z.Undoable ∧ ∀ p, ∃ x, pos x = p) ↔
      Plays (Setting (rules U w) σ) (fun s => pos (shown s)) Z (4 * size V + 6 * G + 6) := by
  have says : ∀ x y, Says U w σ x y ↔ Says C out (fun e => e.elim) x y := by
    intro x y
    unfold Says
    rw [h (seen x y σ) fun _ => rfl, seen_bits]
  constructor
  · intro ⟨undo, onto⟩
    rw [setting_eq]
    exact machine_plays undo onto fun x y ne => (says x y).trans (right x y ne)
  · intro plays
    refine ⟨undoable_of_plays plays, fun p => ?_⟩
    obtain ⟨s, _, hs⟩ := plays.shows p
    exact ⟨shown s, hs⟩

theorem size_bits [Listed V] : size (Input V Empty) = 2 * size V := by
  have h : size (Input V Empty) = size ((Bool × V) ⊕ Empty) := rfl
  rw [h, size_sum, size_two, size_empty, Nat.add_zero]

/-- The number of gates in the box. -/
def gates (n g : Nat) : Nat := 12 * (g * n) + 3 * (g * g) + 6 * n + g

/-- **One small box.** Pictures have `n` bits. There is one box with `4 g n + g² + 2 n + 1`
switches, `36 g n + 9 g² + 22 n + 3 g + 4` pieces and `84 g n + 21 g² + 52 n + 7 g + 3` rules that
name at most three pieces each. For every circuit with at most `g` gates there is a setting of the
switches with which the box is the machine of this circuit. So if the circuit is right for a
puzzle, the box is this puzzle, provided that every move can be undone and every position has a
picture. Both conditions are needed. -/
theorem circuit_box (V : Type) [Listed V] (n g : Nat) (hn : size V = n) :
    ∃ F : List (Rule (Switch (Input V Empty) g ⊕ Piece V (gates n g))),
      Short F ∧
      size (Switch (Input V Empty) g) = 4 * (g * n) + g * g + 2 * n + 1 ∧
      size (Piece V (gates n g)) = 36 * (g * n) + 9 * (g * g) + 22 * n + 3 * g + 4 ∧
      F.length = 84 * (g * n) + 21 * (g * g) + 52 * n + 7 * g + 3 ∧
      ∀ g', g' ≤ g → ∀ (C : Gates (Input V Empty) g') (out : Input V Empty ⊕ Fin g'),
        ∃ σ : Switch (Input V Empty) g → Bool,
          ∀ (P : Type) (Z : Puzzle P) (pos : (V → Bool) → P),
            Right C out (fun e => e.elim) pos Z →
            ((Z.Undoable ∧ ∀ p, ∃ x, pos x = p) ↔
              Plays (Setting F σ) (fun s => pos (shown s)) Z
                (72 * (g * n) + 18 * (g * g) + 40 * n + 6 * g + 6)) := by
  have j : size (Input V Empty) = 2 * n := by rw [size_bits, hn]
  have gj : g * size (Input V Empty) = 2 * (g * n) := by rw [j, Nat.mul_left_comm]
  obtain ⟨G, U, w, hG, h⟩ := universal (J := Input V Empty) g
    (bits : Input V Empty → Input V (Switch (Input V Empty) g)) .inr
  have e : G = gates n g := by
    unfold gates
    rw [hG, gj, j]
    omega
  subst e
  refine ⟨rules U w, rules_short U w, ?_, ?_, ?_, ?_⟩
  · rw [size_switch, gj, j]
    omega
  · rw [size_piece, hn]
    unfold gates
    omega
  · rw [rules_count, hn]
    unfold gates
    omega
  · intro g' le C out
    obtain ⟨σ, hσ⟩ := h g' le C out
    refine ⟨σ, fun P Z pos right => ?_⟩
    have d : 72 * (g * n) + 18 * (g * g) + 40 * n + 6 * g + 6 =
        4 * size V + 6 * gates n g + 6 := by
      rw [hn]
      unfold gates
      omega
    rw [d]
    exact box_plays hσ right

/-- A puzzle with a simple move test. Its positions are shown by pictures of `n` bits. At most `g`
NAND gates tell of any two different pictures whether they show the same position or positions
joined by a move. Every position has a picture, and every move can be undone. -/
structure Simple (n g : Nat) (Z : Puzzle P) (pos : (Fin n → Bool) → P) : Prop where
  undo : Z.Undoable
  onto : ∀ p, ∃ x, pos x = p
  test : ∃ g', g' ≤ g ∧ ∃ (C : Gates (Input (Fin n) Empty) g') (out : Input (Fin n) Empty ⊕ Fin g'),
    Right C out (fun e => e.elim) pos Z

/-- **One box of polynomial size plays every puzzle with a simple move test.** Write
`N = 2 n + g + 1`. The box has at most `N²` switches, `9 N²` pieces and `21 N²` rules that name at
most three pieces each. For every such puzzle the switches can be set once so that the following
holds. Every position can be shown. From every legal state to every other, with all their hidden
pieces, the box can be played with exactly `k` changes of the reading if and only if the puzzle has
a solution with exactly `k` moves. Such a play needs at most `18 (k + 3) N²` moves of pieces. -/
theorem one_small_box (n g : Nat) :
    ∃ (S K : Type) (_ : Listed S) (_ : Listed K) (F : List (Rule (S ⊕ K)))
      (read : (K → Bool) → Fin n → Bool),
      Short F ∧ size S ≤ (2 * n + g + 1) * (2 * n + g + 1) ∧
      size K ≤ 9 * ((2 * n + g + 1) * (2 * n + g + 1)) ∧
      F.length ≤ 21 * ((2 * n + g + 1) * (2 * n + g + 1)) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Simple n g Z pos →
        ∃ σ : S → Bool,
          (∀ p, ∃ s, Setting F σ s ∧ pos (read s) = p) ∧
          ∀ s t, Setting F σ s → Setting F σ t → ∀ k,
            ((∃ m, Play (Setting F σ) (fun s => pos (read s)) s k m t) ↔
              Z.Route (pos (read s)) k (pos (read t))) ∧
            (Z.Route (pos (read s)) k (pos (read t)) →
              ∃ m, m ≤ (k + 3) * (18 * ((2 * n + g + 1) * (2 * n + g + 1))) ∧
                Play (Setting F σ) (fun s => pos (read s)) s k m t) := by
  obtain ⟨F, short, hS, hK, hF, play⟩ := circuit_box (Fin n) n g size_fin
  have sq : (2 * n + g + 1) * (2 * n + g + 1) =
      4 * (n * n) + 4 * (g * n) + g * g + 4 * n + 2 * g + 1 := by
    have a : (2 * n + g + 1) * (2 * n + g + 1) =
        2 * n * (2 * n) + 2 * n * g + 2 * n + (g * (2 * n) + g * g + g) + (2 * n + g + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have b : 2 * n * (2 * n) = 4 * (n * n) := by
      rw [Nat.mul_mul_mul_comm]
    have c : 2 * n * g = 2 * (g * n) := by
      rw [Nat.mul_assoc, Nat.mul_comm n g]
    have d : g * (2 * n) = 2 * (g * n) := Nat.mul_left_comm _ _ _
    rw [a, b, c, d]
    omega
  refine ⟨_, _, inferInstance, inferInstance, F, shown, short, ?_, ?_, ?_, ?_⟩
  · rw [hS, sq]; omega
  · rw [hK, sq]; omega
  · rw [hF, sq]; omega
  · intro P Z pos simple
    obtain ⟨g', le, C, out, right⟩ := simple.test
    obtain ⟨σ, hσ⟩ := play g' le C out
    have plays := (hσ P Z pos right).1 ⟨simple.undo, simple.onto⟩
    refine ⟨σ, plays.shows, fun s t ls lt k => ⟨plays.same k s t ls lt, fun route => ?_⟩⟩
    obtain ⟨m, hm, p⟩ := plays.quick k s t ls lt route
    refine ⟨m, Nat.le_trans hm (Nat.mul_le_mul_left _ ?_), p⟩
    rw [sq]
    omega

/-! ### Which puzzles have a simple move test -/

/-- Three more gates make the two constants. -/
theorem constants (C : Gates J g) (j : J) : ∃ D : Gates J (g + 3), (∀ e, C.Has e → D.Has e) ∧
    (D.Has fun _ => true) ∧ D.Has fun _ => false := by
  obtain ⟨D1, k1, n1⟩ := grow C (has_input C j) (has_input C j)
  obtain ⟨D2, k2, n2⟩ := grow D1 (has_input D1 j) n1
  obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
  refine ⟨D3, fun e h => k3 _ (k2 _ (k1 _ h)), ?_, ?_⟩
  · have e : (fun _ : J → Bool => true) = fun x => !(x j && !(x j && x j)) := by
      funext x
      cases x j <;> rfl
    rw [e]
    exact k3 _ n2
  · have e : (fun _ : J → Bool => false) =
        fun x => !(!(x j && !(x j && x j)) && !(x j && !(x j && x j))) := by
      funext x
      cases x j <;> rfl
    rw [e]
    exact n3

/-- **No finite puzzle is left out.** Every puzzle with `N` positions whose moves can be undone has a
move test with `4 N² + 8 N + 3` gates on pictures of `N` bits. -/
theorem undoable_simple [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable) :
    ∃ pos : (Fin (size P) → Bool) → P,
      Simple (size P) (4 * (size P * size P) + 8 * size P + 3) Z pos := by
  open Classical in
  obtain ⟨i, _⟩ := List.get_of_mem (Listed.complete start)
  obtain ⟨D, _, yes, no⟩ := constants (.none : Gates (Input (Fin (size P)) Empty) 0) (.inl (false, i))
  have entries : ∀ p q : Fin (size P), D.Has fun _ =>
      decide (Listed.all.get p = Listed.all.get q ∨ Z.move (Listed.all.get p) (Listed.all.get q)) := by
    intro p q
    cases decide (Listed.all.get p = Listed.all.get q ∨
      Z.move (Listed.all.get p) (Listed.all.get q))
    · exact no
    · exact yes
  obtain ⟨g, E, hg, _, out, ho⟩ := table i Listed.all Listed.all D entries
  refine ⟨fun x => Listed.all.get (lead i x Listed.all), undo, fun p => ?_, g, ?_, E, out, ?_⟩
  · obtain ⟨j, hj⟩ := List.get_of_mem (Listed.complete p)
    obtain ⟨x, hx⟩ := lead_onto i Listed.all j (Listed.complete j)
    exact ⟨x, (congrArg Listed.all.get hx).trans hj⟩
  · have e : g = 0 + 3 + 4 * size (Fin (size P)) +
        size (Fin (size P)) * (4 * size (Fin (size P)) + 4) := hg
    rw [e, size_fin, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (size P) 4, Nat.mul_assoc]
    omega
  · intro x y _
    unfold Says
    rw [ho]
    exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- A sticker puzzle. A position is a picture, for instance the colors of all stickers, written in
bits. Every turn in the list `T` carries the stickers around: after the turn `t`, the place `v`
shows what the place `t v` has shown before. A turn that changes nothing does not count. -/
def stickers (T : List (V → V)) : Puzzle (V → Bool) where
  move x y := x ≠ y ∧ ∃ t, t ∈ T ∧ ∀ v, y v = x (t v)
  changes _ h := h.1 rfl

/-- If every turn can be turned back, every move can be undone. -/
theorem stickers_undoable {T : List (V → V)} (back : ∀ t, t ∈ T → ∃ u, u ∈ T ∧ ∀ v, t (u v) = v) :
    (stickers T).Undoable := by
  intro x y ⟨ne, t, ht, h⟩
  obtain ⟨u, hu, e⟩ := back t ht
  exact ⟨ne.symm, u, hu, fun v => by rw [h, e]⟩

/-- Two gates for "and". -/
theorem both (C : Gates J g) {f h : (J → Bool) → Bool} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates J (g + 2), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => f x && h x := by
  obtain ⟨D1, k1, n1⟩ := grow C hf hh
  obtain ⟨D2, k2, n2⟩ := grow D1 n1 n1
  exact ⟨D2, fun e he => k2 _ (k1 _ he), has_eq n2 fun x => by cases f x <;> cases h x <;> rfl⟩

/-- Three gates for "or". -/
theorem either (C : Gates J g) {f h : (J → Bool) → Bool} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates J (g + 3), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => f x || h x := by
  obtain ⟨D1, k1, n1⟩ := grow C hf hf
  obtain ⟨D2, k2, n2⟩ := grow D1 (k1 _ hh) (k1 _ hh)
  obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ n1) n2
  exact ⟨D3, fun e he => k3 _ (k2 _ (k1 _ he)),
    has_eq n3 fun x => by cases f x <;> cases h x <;> rfl⟩

/-- Five gates for "both are alike". -/
theorem same (C : Gates J g) {f h : (J → Bool) → Bool} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates J (g + 5), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => f x == h x := by
  obtain ⟨D1, k1, n1⟩ := grow C hf hh
  obtain ⟨D2, k2, n2⟩ := grow D1 (k1 _ hf) n1
  obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ (k1 _ hh)) (k2 _ n1)
  obtain ⟨D4, k4, n4⟩ := grow D3 (k3 _ n2) n3
  obtain ⟨D5, k5, n5⟩ := grow D4 n4 n4
  exact ⟨D5, fun e he => k5 _ (k4 _ (k3 _ (k2 _ (k1 _ he)))),
    has_eq n5 fun x => by cases f x <;> cases h x <;> rfl⟩

/-- The circuit `D` still computes everything that `C` computes. -/
def Keeps {g g' : Nat} (C : Gates A g) (D : Gates A g') : Prop := ∀ f, C.Has f → D.Has f

/-- If `c` gates are enough for each of some signals, `c + 2` gates for each of them are enough to
say whether all of them are on. -/
theorem all_gates {f : W → (A → Bool) → Bool} {c : Nat} (C : Gates A g) (yes : C.Has fun _ => true)
    (make : ∀ w {G : Nat} (D : Gates A G), Keeps C D → ∃ E : Gates A (G + c), Keeps D E ∧ E.Has (f w)) :
    ∀ l : List W, ∃ (G : Nat) (D : Gates A G), G = g + l.length * (c + 2) ∧ Keeps C D ∧
      D.Has fun z => l.all fun w => f w z
  | [] => ⟨g, C, by rw [List.length_nil, Nat.zero_mul]; rfl, fun _ h => h, yes⟩
  | w :: l => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := all_gates C yes make l
    obtain ⟨D2, k2, n2⟩ := make w D1 k1
    obtain ⟨D3, k3, n3⟩ := both D2 n2 (k2 _ n1)
    refine ⟨g1 + c + 2, D3, ?_, fun e he => k3 _ (k2 _ (k1 _ he)), n3⟩
    rw [List.length_cons, Nat.succ_mul, e1]
    omega

/-- If `c` gates are enough for each of some signals, `c + 3` gates for each of them are enough to
say whether any of them is on. -/
theorem any_gates {f : W → (A → Bool) → Bool} {c : Nat} (C : Gates A g) (no : C.Has fun _ => false)
    (make : ∀ w {G : Nat} (D : Gates A G), Keeps C D → ∃ E : Gates A (G + c), Keeps D E ∧ E.Has (f w)) :
    ∀ l : List W, ∃ (G : Nat) (D : Gates A G), G = g + l.length * (c + 3) ∧ Keeps C D ∧
      D.Has fun z => l.any fun w => f w z
  | [] => ⟨g, C, by rw [List.length_nil, Nat.zero_mul]; rfl, fun _ h => h, no⟩
  | w :: l => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := any_gates C no make l
    obtain ⟨D2, k2, n2⟩ := make w D1 k1
    obtain ⟨D3, k3, n3⟩ := either D2 n2 (k2 _ n1)
    refine ⟨g1 + c + 3, D3, ?_, fun e he => k3 _ (k2 _ (k1 _ he)), n3⟩
    rw [List.length_cons, Nat.succ_mul, e1]
    omega

/-- **Every sticker puzzle has a simple move test.** Pictures have `n` bits, and there are `m`
turns, each of which can be turned back. Then `m (7 n + 3) + 3` gates are enough, although the
number of positions can be as large as `2 ^ n`. -/
theorem stickers_simple {n : Nat} (v : Fin n) (T : List (Fin n → Fin n))
    (back : ∀ t, t ∈ T → ∃ u, u ∈ T ∧ ∀ v, t (u v) = v) :
    Simple n (T.length * (7 * n + 3) + 3) (stickers T) id := by
  obtain ⟨C, _, yes, no⟩ := constants (.none : Gates (Input (Fin n) Empty) 0) (.inl (false, v))
  obtain ⟨g, D, hg, _, out, ho⟩ := any_gates (c := 7 * n) C no
    (f := fun t z => Listed.all.all fun v => z (.inl (true, v)) == z (.inl (false, t v)))
    (fun t G D k => by
      obtain ⟨G', E, e, k', h⟩ := all_gates (c := 5) D (k _ yes)
        (f := fun v z => z (.inl (true, v)) == z (.inl (false, t v)))
        (fun v G' D' _ => same D' (has_input D' _) (has_input D' _)) Listed.all
      have len : (Listed.all : List (Fin n)).length = n := size_fin
      have e' : G' = G + 7 * n := by rw [e, len]; omega
      subst e'
      exact ⟨E, k', h⟩) T
  refine ⟨stickers_undoable back, fun p => ⟨p, rfl⟩, g, by omega, D, out, fun x y ne => ?_⟩
  unfold Says
  rw [ho]
  show (T.any fun t => Listed.all.all fun v => y v == x (t v)) = true ↔
    x = y ∨ (x ≠ y ∧ ∃ t, t ∈ T ∧ ∀ v, y v = x (t v))
  rw [List.any_eq_true]
  constructor
  · intro ⟨t, ht, h⟩
    exact Or.inr ⟨ne, t, ht, fun v => eq_of_beq (List.all_eq_true.1 h v (Listed.complete v))⟩
  · intro h
    rcases h with h | ⟨_, t, ht, h⟩
    · exact absurd h ne
    · exact ⟨t, ht, List.all_eq_true.2 fun v _ => (beq_iff_eq _ _).2 (h v)⟩

/-! ### One box for all sticker puzzles of a given size -/

/-- A turn carries whole stickers, with all bits of their colors. -/
def turn {p c : Nat} (t : Fin p → Fin p) (v : Fin p × Fin c) : Fin p × Fin c := (t v.1, v.2)

/-- The number of gates in the sticker box. -/
def turnGates (p c m : Nat) : Nat := m * (p * c * (3 * p + 7) + 3) + 3

/-- **One box plays every sticker puzzle with `p` places, `2 ^ c` colors and at most `m` turns**, if
every turn can be turned back. It has `m p²` switches. The switch `(i, v, u)` says that the turn `i`
carries the sticker from the place `u` to the place `v`. Set the switches once. Then the box is the
puzzle with these turns. -/
theorem sticker_box (p c m : Nat) (hp : 0 < p) (hc : 0 < c) :
    ∃ F : List (Rule ((Fin m × (Fin p × Fin p)) ⊕ Piece (Fin p × Fin c) (turnGates p c m))),
      Short F ∧
      size (Fin m × (Fin p × Fin p)) = m * (p * p) ∧
      size (Piece (Fin p × Fin c) (turnGates p c m)) = 4 * (p * c) + 3 * turnGates p c m + 4 ∧
      F.length = 10 * (p * c) + 7 * turnGates p c m + 3 ∧
      ∀ T : List (Fin p → Fin p), T.length ≤ m →
        (∀ t, t ∈ T → ∃ u, u ∈ T ∧ ∀ v, t (u v) = v) →
        ∃ σ : Fin m × (Fin p × Fin p) → Bool,
          Plays (Setting F σ) shown (stickers (T.map turn))
            (4 * (p * c) + 6 * turnGates p c m + 6) := by
  have bitsize : size (Fin p × Fin c) = p * c := by rw [size_prod, size_fin, size_fin]
  have places : (Listed.all : List (Fin p)).length = p := size_fin
  have turns : (Listed.all : List (Fin m)).length = m := size_fin
  obtain ⟨C, _, yes, no⟩ :=
    constants (.none : Gates (Input (Fin p × Fin c) (Fin m × (Fin p × Fin p))) 0)
      (.inl (false, (⟨0, hp⟩, ⟨0, hc⟩)))
  obtain ⟨g, D, hg, _, out, ho⟩ := any_gates (c := p * c * (3 * p + 7)) C no
    (f := fun i z => Listed.all.all fun v => z (.inl (true, v)) ==
      pick false (fun u => z (.inr (i, (v.1, u)))) (fun u => z (.inl (false, (u, v.2)))) Listed.all)
    (fun i G D k => by
      obtain ⟨G', E, e, k', h⟩ := all_gates (c := 3 * p + 5) D (k _ yes)
        (f := fun v z => z (.inl (true, v)) == pick false (fun u => z (.inr (i, (v.1, u))))
          (fun u => z (.inl (false, (u, v.2)))) Listed.all)
        (fun v G' D' k' => by
          obtain ⟨G1, E1, e1, k1, n1⟩ := pick_gates (b := fun _ => false)
            (t := fun u z => z (.inr (i, (v.1, u)))) (v := fun u z => z (.inl (false, (u, v.2))))
            Listed.all D' (k' _ (k _ no)) (fun _ => has_input _ _) fun _ => has_input _ _
          rw [places] at e1
          subst e1
          obtain ⟨E2, k2, n2⟩ := same E1 (has_input E1 (.inl (true, v))) n1
          exact ⟨E2, fun e he => k2 _ (k1 _ he), n2⟩) Listed.all
      have len : (Listed.all : List (Fin p × Fin c)).length = p * c := bitsize
      rw [len] at e
      subst e
      exact ⟨E, k', h⟩) Listed.all
  have e : g = turnGates p c m := by
    rw [hg, turns]
    unfold turnGates
    omega
  subst e
  refine ⟨rules D out, rules_short D out, ?_, ?_, ?_, fun T short back => ?_⟩
  · rw [size_prod, size_prod, size_fin, size_fin]
  · rw [size_piece, bitsize]
  · rw [rules_count, bitsize]
  · -- The turns beyond the end of the list do nothing.
    let move : Fin m → Fin p → Fin p := fun i v =>
      if h : i.val < T.length then T.get ⟨i.val, h⟩ v else v
    refine ⟨fun s => decide (s.2.2 = move s.1 s.2.1), ?_⟩
    rw [setting_eq, ← bitsize]
    refine machine_plays (pos := id) (stickers_undoable fun t ht => ?_) (fun q => ⟨q, rfl⟩)
      fun x y ne => ?_
    · obtain ⟨t', ht', e⟩ := List.mem_map.1 ht
      obtain ⟨u, hu, tu⟩ := back t' ht'
      refine ⟨turn u, List.mem_map.2 ⟨u, hu, rfl⟩, fun v => ?_⟩
      rw [← e]
      exact congrArg (fun a => (a, v.2)) (tu v.1)
    · unfold Says
      rw [ho]
      show ((Listed.all : List (Fin m)).any fun i => Listed.all.all fun v => y v ==
        pick false (fun u => decide (u = move i v.1)) (fun u => x (u, v.2)) Listed.all) = true ↔
        x = y ∨ (x ≠ y ∧ ∃ t, t ∈ T.map turn ∧ ∀ v, y v = x (t v))
      have read : ∀ i (v : Fin p × Fin c),
          pick false (fun u => decide (u = move i v.1)) (fun u => x (u, v.2)) Listed.all =
            x (move i v.1, v.2) := fun i v =>
        pick_one (fun u => ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩) _
          (Listed.complete _)
      simp only [read]
      rw [List.any_eq_true]
      constructor
      · intro ⟨i, _, h⟩
        have h' : ∀ v, y v = x (move i v.1, v.2) := fun v =>
          eq_of_beq (List.all_eq_true.1 h v (Listed.complete v))
        by_cases hi : i.val < T.length
        · refine Or.inr ⟨ne, turn (T.get ⟨i.val, hi⟩),
            List.mem_map.2 ⟨_, List.get_mem _ _ _, rfl⟩, fun v => ?_⟩
          have e : move i v.1 = T.get ⟨i.val, hi⟩ v.1 := dif_pos hi
          rw [h' v, e]
          rfl
        · refine absurd (funext fun v => ?_) ne
          have e : move i v.1 = v.1 := dif_neg hi
          rw [h' v, e]
      · intro h
        rcases h with h | ⟨_, t, ht, h⟩
        · exact absurd h ne
        · obtain ⟨t', ht', e⟩ := List.mem_map.1 ht
          obtain ⟨j, hj⟩ := List.get_of_mem ht'
          refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt short⟩, Listed.complete _,
            List.all_eq_true.2 fun v _ => (beq_iff_eq _ _).2 ?_⟩
          have e' : move ⟨j.val, Nat.lt_of_lt_of_le j.isLt short⟩ v.1 = T.get j v.1 := dif_pos j.isLt
          rw [h v, ← e, e', hj]
          rfl

/-! ### The Rubik's Cube -/

/-- The six faces of the Rubik's Cube. Its 48 stickers that move have the numbers from 1 to 48. A
quarter turn of a face carries twenty stickers around in five rings of four. -/
def faces : List (List (Nat × Nat × Nat × Nat)) :=
  [[(1, 3, 8, 6), (2, 5, 7, 4), (9, 33, 25, 17), (10, 34, 26, 18), (11, 35, 27, 19)],
   [(9, 11, 16, 14), (10, 13, 15, 12), (1, 17, 41, 40), (4, 20, 44, 37), (6, 22, 46, 35)],
   [(17, 19, 24, 22), (18, 21, 23, 20), (6, 25, 43, 16), (7, 28, 42, 13), (8, 30, 41, 11)],
   [(25, 27, 32, 30), (26, 29, 31, 28), (3, 38, 43, 19), (5, 36, 45, 21), (8, 33, 48, 24)],
   [(33, 35, 40, 38), (34, 37, 39, 36), (3, 9, 46, 32), (2, 12, 47, 29), (1, 14, 48, 27)],
   [(41, 43, 48, 46), (42, 45, 47, 44), (14, 22, 30, 38), (15, 23, 31, 39), (16, 24, 32, 40)]]

/-- One step around the rings. -/
def onward : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], v => v
  | (a, b, c, d) :: l, v =>
    if v = a then b else if v = b then c else if v = c then d else if v = d then a else onward l v

/-- The rings in the opposite direction. -/
def opposite (l : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  l.map fun (a, b, c, d) => (d, c, b, a)

/-- The quarter turn with the given rings, on the places from 0 to 47. -/
def quarter (l : List (Nat × Nat × Nat × Nat)) (v : Fin 48) : Fin 48 :=
  ⟨(onward l (v.val + 1) - 1) % 48, Nat.mod_lt _ (by decide)⟩

/-- The twelve quarter turns of the Rubik's Cube. -/
def rubik : List (Fin 48 → Fin 48) := faces.map quarter ++ (faces.map opposite).map quarter

set_option maxRecDepth 100000 in
theorem quarter_back : ∀ l, l ∈ faces → ∀ v : Fin 48,
    quarter l (quarter (opposite l) v) = v ∧ quarter (opposite l) (quarter l v) = v := by
  decide

theorem rubik_back : ∀ t, t ∈ rubik → ∃ u, u ∈ rubik ∧ ∀ v, t (u v) = v := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨l, hl, e⟩ := List.mem_map.1 h
    refine ⟨quarter (opposite l), List.mem_append.2 (Or.inr (List.mem_map.2
      ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩)), fun v => ?_⟩
    rw [← e]
    exact (quarter_back l hl v).1
  · obtain ⟨l', hl', e⟩ := List.mem_map.1 h
    obtain ⟨l, hl, e'⟩ := List.mem_map.1 hl'
    refine ⟨quarter l, List.mem_append.2 (Or.inl (List.mem_map.2 ⟨l, hl, rfl⟩)), fun v => ?_⟩
    rw [← e, ← e']
    exact (quarter_back l hl v).2

/-- **A box of the size of the Rubik's Cube.** One box with 27648 switches, 783481 pieces and 1828212
rules that name at most three pieces each plays every sticker puzzle with 48 places, eight colors
and at most twelve turns, each of which can be turned back. The Rubik's Cube is one of them. -/
theorem cube_box :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule ((Fin 12 × (Fin 48 × Fin 48)) ⊕ K)))
      (read : (K → Bool) → Fin 48 × Fin 3 → Bool),
      Short F ∧ size (Fin 12 × (Fin 48 × Fin 48)) = 27648 ∧ size K = 783481 ∧ F.length = 1828212 ∧
      (∀ T : List (Fin 48 → Fin 48), T.length ≤ 12 →
        (∀ t, t ∈ T → ∃ u, u ∈ T ∧ ∀ v, t (u v) = v) →
        ∃ σ, Plays (Setting F σ) read (stickers (T.map turn)) 1566384) ∧
      ∃ σ, Plays (Setting F σ) read (stickers (rubik.map turn)) 1566384 := by
  obtain ⟨F, short, hS, hK, hF, play⟩ := sticker_box 48 3 12 (by decide) (by decide)
  exact ⟨_, _, F, shown, short, hS, hK, hF, play, play rubik (by decide) rubik_back⟩

end CircuitBox

#print axioms CircuitBox.universal
#print axioms CircuitBox.circuit_box
#print axioms CircuitBox.one_small_box
#print axioms CircuitBox.undoable_simple
#print axioms CircuitBox.stickers_simple
#print axioms CircuitBox.sticker_box
#print axioms CircuitBox.cube_box
