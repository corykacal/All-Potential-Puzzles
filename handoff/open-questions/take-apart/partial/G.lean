-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import E
namespace FreeThePrize
open PlatesOnRods
variable {V H P W : Type}
--BEGIN
/-! ### Every set of rules has such a box -/

/-- A type whose members are numbered without gaps. -/
class Coded (V : Type) where
  count : Nat
  to : V → Fin count
  back : Fin count → V
  back_to : ∀ v, back (to v) = v
  to_back : ∀ i, to (back i) = i

instance (n : Nat) : Coded (Fin n) := ⟨n, id, id, fun _ => rfl, fun _ => rfl⟩

instance [A : Coded V] [B : Coded W] : Coded (V ⊕ W) where
  count := A.count + B.count
  to
    | .inl v => (A.to v).castAdd B.count
    | .inr w => (B.to w).natAdd A.count
  back i := if h : i.val < A.count then .inl (A.back ⟨i.val, h⟩)
    else .inr (B.back ⟨i.val - A.count, by have := i.isLt; omega⟩)
  back_to v := by
    cases v with
    | inl v => simp [A.back_to]
    | inr w =>
      have no : ¬ ((B.to w).natAdd A.count).val < A.count := by simp only [Fin.natAdd]; omega
      have e : (⟨((B.to w).natAdd A.count).val - A.count, by
          have := ((B.to w).natAdd A.count).isLt; omega⟩ : Fin B.count) = B.to w :=
        Fin.ext (by simp only [Fin.natAdd]; omega)
      simp only [no, dif_neg, not_false_eq_true]
      rw [e, B.back_to]
  to_back i := by
    by_cases h : i.val < A.count
    · simp only [h, dif_pos, A.to_back]
      rfl
    · simp only [h, dif_neg, not_false_eq_true, B.to_back]
      apply Fin.ext
      simp only [Fin.natAdd]
      omega

theorem compact_finish {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool} {h g : H → Bool}
    {k : Nat} (p : CompactMachine.Play L x h k y g) : L y g := by
  cases p <;> assumption

/-- The list of rules of `CompactMachine.lean` for numbered pieces. -/
theorem every_rule [C : Coded V] (R : (V → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (V ⊕ K))),
      (∀ r, r ∈ F → r.length ≤ 3) ∧ SamePuzzle R (Written F) := by
  obtain ⟨K, list, G, small, same⟩ := CompactMachine.every_puzzle fun x : Fin C.count → Bool =>
    R fun v => x (C.to v)
  let name : Fin C.count ⊕ K → V ⊕ K := fun
    | .inl i => .inl (C.back i)
    | .inr k => .inr k
  let out : (V → Bool) → Fin C.count → Bool := fun x i => x (C.back i)
  have out_back : ∀ x : V → Bool, (fun v => out x (C.to v)) = x := fun x =>
    funext fun v => congrArg x (C.back_to v)
  have inj : ∀ x y, out x = out y → x = y := fun x y e => by
    rw [← out_back x, ← out_back y, e]
  have onto : ∀ f : Fin C.count → Bool, ∃ x, f = out x := fun f =>
    ⟨fun v => f (C.to v), funext fun i => (congrArg f (C.to_back i)).symm⟩
  have joined : ∀ (x : V → Bool) (h : K → Bool) i,
      CompactMachine.join (out x) h i = join x h (name i) := by
    intro x h i
    cases i <;> rfl
  have written : ∀ x h, CompactMachine.Written G (out x) h ↔
      Written (G.map fun r => r.map fun l => (name l.1, l.2)) x h := by
    intro x h
    constructor
    · intro w r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, hl, e⟩ := w r' hr'
      exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, (joined x h l.1).symm.trans e⟩
    · intro w r hr
      obtain ⟨l, hl, e⟩ := w _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact ⟨l', hl', (joined x h l'.1).trans e⟩
  have one : ∀ x y, OneMove x y → CompactMachine.OneMove (out x) (out y) := by
    rintro x y ⟨v, change, rest⟩
    refine ⟨C.to v, by show y (C.back _) ≠ x (C.back _); rwa [C.back_to], fun j ne => ?_⟩
    exact rest _ fun e => ne (by rw [← e, C.to_back])
  have one' : ∀ x y, CompactMachine.OneMove (out x) (out y) → OneMove x y := by
    rintro x y ⟨i, change, rest⟩
    refine ⟨C.back i, change, fun v ne => ?_⟩
    have := rest (C.to v) fun e => ne (by rw [← e, C.back_to])
    show y v = x v
    have e : out y (C.to v) = out x (C.to v) := this
    simpa only [out, C.back_to] using e
  have legal : ∀ x, (fun x : Fin C.count → Bool => R fun v => x (C.to v)) (out x) ↔ R x := fun x => by
    show R (fun v => out x (C.to v)) ↔ R x
    rw [out_back]
  refine ⟨K, ⟨list.all, list.complete⟩, G.map fun r => r.map fun l => (name l.1, l.2), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    rw [List.length_map]
    exact small r' hr'
  · intro x
    refine ((legal x).symm.trans (same.positions (out x))).trans ?_
    exact ⟨fun ⟨h, w⟩ => ⟨h, (written x h).mp w⟩, fun ⟨h, w⟩ => ⟨h, (written x h).mpr w⟩⟩
  · intro k x h y g hx hy
    have play : Play (Written (G.map fun r => r.map fun l => (name l.1, l.2))) x h k y g ↔
        CompactMachine.Play (CompactMachine.Written G) (out x) h k (out y) g := by
      constructor
      · intro p
        induction p with
        | stay w => exact .stay ((written _ _).mpr w)
        | hidden before move ok ih =>
          exact .hidden (ih before.finish) move ((written _ _).mpr ok)
        | visible before move ok ih =>
          exact .visible (ih before.finish) (one _ _ move) ((written _ _).mpr ok)
      · intro p
        generalize ey : out y = y' at p
        induction p generalizing y with
        | stay w =>
          cases inj _ _ ey
          exact .stay ((written _ _).mp w)
        | hidden before move ok ih =>
          subst ey
          exact .hidden (ih y ((written _ _).mp (compact_finish before)) rfl) move ((written _ _).mp ok)
        | @visible k y₁ g z before move ok ih =>
          subst ey
          obtain ⟨y₁, rfl⟩ := onto y₁
          exact .visible (ih y₁ ((written _ _).mp (compact_finish before)) rfl) (one' _ _ move) ((written _ _).mp ok)
    have route : Route R x k y ↔ CompactMachine.Route
        (fun x : Fin C.count → Bool => R fun v => x (C.to v)) (out x) k (out y) := by
      clear play hy
      constructor
      · intro p
        induction p with
        | stay w => exact .stay ((legal _).mpr w)
        | move _ move ok ih => exact .move ih (one _ _ move) ((legal _).mpr ok)
      · intro p
        generalize ey : out y = y' at p
        induction p generalizing y with
        | stay w =>
          cases inj _ _ ey
          exact .stay ((legal _).mp w)
        | @move k y₁ z before move ok ih =>
          subst ey
          obtain ⟨y₁, rfl⟩ := onto y₁
          exact .move (ih y₁ rfl) (one' _ _ move) ((legal _).mp ok)
    rw [play, route]
    exact same.solutions k (out x) h (out y) g ((written x h).mpr hx) ((written y g).mpr hy)

/-- The guards and the plugs of `c` prizes and further pieces. -/
abbrev Pieces (c : Nat) (W : Type) := (Fin c ⊕ Fin c) ⊕ W

def gate {c : Nat} (p : Fin c) : Pieces c W := .inl (.inl p)
def plug {c : Nat} (p : Fin c) : Pieces c W := .inl (.inr p)

/-- The plates of the prizes come first. -/
noncomputable def order {c : Nat} [Listed W] [Listed H] : Pieces c W ⊕ H → Nat
  | .inl (.inl (.inl p)) => 2 * p.val
  | .inl (.inl (.inr p)) => 2 * p.val + 1
  | .inl (.inr w) => 2 * c + number w
  | .inr h => 2 * c + size W + number h

theorem order_numbered {c : Nat} [Listed W] [Listed H] {F : List (Rule (Pieces c W ⊕ H))}
    (small : ∀ r, r ∈ F → r.length ≤ 3) :
    Numbered order (2 * c + size W + size H) F (gate (c := c)) plug := by
  refine ⟨?_, ?_, small, fun _ => rfl, fun _ => rfl⟩
  · rintro (((p | p) | w) | h) (((q | q) | v) | g) e <;> simp only [order] at e
    · rw [show p = q from Fin.ext (by omega)]
    · omega
    · have := p.isLt; omega
    · have := p.isLt; omega
    · omega
    · rw [show p = q from Fin.ext (by omega)]
    · have := p.isLt; omega
    · have := p.isLt; omega
    · have := q.isLt; omega
    · have := q.isLt; omega
    · rw [number_inj w v (by omega)]
    · have := number_lt w; omega
    · have := q.isLt; omega
    · have := q.isLt; omega
    · have := number_lt v; omega
    · rw [number_inj h g (by omega)]
  · rintro (((p | p) | w) | h) <;> simp only [order]
    · have := p.isLt; omega
    · have := p.isLt; omega
    · have := number_lt w; omega
    · have := number_lt h; omega

/-- The box `B` with the prizes `prize` does what the rules `R` allow, and nothing else. It starts
in any allowed position in which all plugs are out. In this arrangement all parts are present. For
every fair house rule and every `k` the following two lists agree: what the box can show after `k`
slides of shown plates together with the prizes that are gone, and what can be reached with `k`
moves by the rules. Only prizes ever leave. -/
def Frame.Follows {c : Nat} (B : Frame (Pieces c W)) (prize : Fin c → B.Part)
    (R : (Pieces c W → Bool) → Prop) : Prop :=
  ∀ x, R x → (∀ p, x (plug p) = true) → ∃ a : B.State, B.Fits a ∧ (∀ q, a q ≠ none) ∧ B.look a = x ∧
    ∀ law, Fair law → ∀ k,
      (∀ y g, (∃ b, B.Play law a k b ∧ B.look b = y ∧ ∀ p, g p = true ↔ b (prize p) = none) ↔
        Hand gate plug R law x (fun _ => false) k y g) ∧
      ∀ b, B.Play law a k b → ∀ q, b q = none → ∃ p, q = prize p

/-- **One box for every set of rules, with prizes that leave.** The only demand is that a plug goes
in only next to an open guard. -/
theorem every_prize_box (c : Nat) [Listed W] [Coded W] (R : (Pieces c W → Bool) → Prop)
    (calm : ∀ x, R x → ∀ p, x (plug p) = false → x (gate p) = false) :
    ∃ (B : Frame (Pieces c W)) (_ : Listed B.Part) (prize : Fin c → B.Part),
      B.Made ∧ B.Follows prize R := by
  obtain ⟨K, list, F, small, same⟩ := every_rule R
  have num : Numbered order (2 * c + size W + size K) F (gate (c := c)) plug :=
    order_numbered small
  refine ⟨prizeBox order (2 * c + size W + size K) F c,
    inferInstanceAs (Listed (((Pieces c W ⊕ K) ⊕ Fin F.length) ⊕ Fin c)), .inr,
    prize_made num, fun x rx out => ?_⟩
  obtain ⟨f, hf⟩ := (same.positions x).mp rx
  obtain ⟨w, hw⟩ := meets_seated small hf
  have start : ∀ p, x (plug p) = false → (fun _ : Fin c => false) p = true := fun p e => by
    rw [out p] at e
    cases e
  have fits := (fits_seat num (s := join x f) (w := w) (κ := home fun _ => false)
    (fun p n e => Nat.le_succ_of_le (home_low p n e)) (calm x rx)).mpr ⟨hw, good_home start⟩
  refine ⟨seat (join x f) w (home fun _ => false), fits, ?_, look_seat _ _ _, fun law fair k =>
    ⟨fun y g => ⟨?_, fun hand => ?_⟩, fun b play q gone => ?_⟩⟩
  · rintro (q | p)
    · simp [seat]
    · simp [seat, home, spot]
  · rintro ⟨b, play, rfl, hg⟩
    obtain ⟨s, u, κ, rfl, -, -, -, hand⟩ := play_hand num same fair home_low play
    rw [gone_home] at hand
    have e : g = gone κ := by
      funext p
      have h := hg p
      have h' : seat s u κ (.inr p) = none ↔ gone κ p = true := by
        show spot (κ p) = none ↔ _
        cases e : κ p <;> simp [spot, gone, e]
      rw [h'] at h
      cases h1 : g p <;> cases h2 : gone κ p <;> simp_all
    rw [look_seat, e]
    exact hand
  · obtain ⟨f', hf'⟩ := (same.positions y).mp (hand.legal rx)
    obtain ⟨u, hu⟩ := meets_seated small hf'
    refine ⟨_, hand_play num same calm fair.refl hw start hand f' u hu, look_seat _ _ _, fun p => ?_⟩
    show g p = true ↔ spot (home g p) = none
    cases e : g p <;> simp [spot, home, e]
  · obtain ⟨s, u, κ, rfl, -⟩ := play_hand num same fair home_low play
    rcases q with q | p
    · simp [seat] at gone
    · exact ⟨p, rfl⟩

/-! ### Getting the prize out is as general as any goal -/

/-- No house rule. -/
def Any (_ _ : V → Bool) : Prop := True

theorem any_fair : Fair (Any (V := V)) := by
  refine ⟨fun _ => trivial, fun x y _ ne => ?_⟩
  have : ∃ v, y v ≠ x v := Classical.byContradiction fun no => ne (funext fun v =>
    Classical.byContradiction fun e => no ⟨v, fun e' => e e'.symm⟩)
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv, trivial, trivial⟩

/-- The rules of the box with one prize. The guard opens only at a goal. -/
def Guarded (R G : (W → Bool) → Prop) (x : Pieces 1 W → Bool) : Prop :=
  R (fun w => x (.inr w)) ∧ x (plug 0) = true ∧ (x (gate 0) = false → G fun w => x (.inr w))

/-- The position `x` with the guard and the plug of the prize. -/
def withGuard (x : W → Bool) (b : Bool) : Pieces 1 W → Bool
  | .inl (.inl _) => b
  | .inl (.inr _) => true
  | .inr w => x w

/-- **Free the prize.** Take any puzzle `R` whose pieces have two positions each and any set `G` of
goals. There is a box of solid blocks with one plate for every piece and with one prize, and it has
an arrangement for every legal position `x`, with all parts present. From there the prize can be out
after at most `k + 1` slides of shown plates exactly when the puzzle can reach a goal from `x` with
at most `k` moves. -/
theorem free_the_prize (n : Nat) (R G : (Fin n → Bool) → Prop) :
    ∃ (B : Frame (Pieces 1 (Fin n))) (_ : Listed B.Part) (prize : B.Part), B.Made ∧
      ∀ x, R x → ∃ a : B.State, B.Fits a ∧ (∀ q, a q ≠ none) ∧ B.look a = withGuard x true ∧
        (∀ k, (∃ j b, j ≤ k + 1 ∧ B.Play Any a j b ∧ b prize = none) ↔
          ∃ j y, j ≤ k ∧ G y ∧ Route R x j y) ∧
        (∀ b, B.Play Any a 0 b → b prize ≠ none) ∧
        ∀ j b q, B.Play Any a j b → b q = none → q = prize := by
  obtain ⟨B, list, prize, made, follows⟩ := every_prize_box 1 (Guarded R G) (by
    rintro x ⟨-, out, -⟩ p e
    rw [show p = 0 from Fin.ext (by omega), out] at e
    cases e)
  refine ⟨B, list, prize 0, made, fun x rx => ?_⟩
  obtain ⟨a, fits, all, look, plays⟩ := follows (withGuard x true)
    ⟨rx, rfl, fun e => by cases e⟩ fun _ => rfl
  -- what the rules say
  have sound : ∀ {k y g}, Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) k y g →
      (y (gate 0) = true ∧ g 0 = false ∧ Route R x k fun w => y (.inr w)) ∨
        ∃ j z, j + 1 ≤ k ∧ G z ∧ Route R x j z := by
    intro k y g hand
    induction hand with
    | stay => exact .inl ⟨rfl, rfl, .stay rx⟩
    | @turn k y z g before move ok _ _ ih =>
      rcases ih with ⟨shut, here, route⟩ | ⟨j, u, less, goal, route⟩
      · obtain ⟨v, change, rest⟩ := move
        by_cases e : v = gate 0
        · subst e
          have same : (fun w => z (.inr w)) = fun w => y (.inr w) :=
            funext fun w => rest _ (by simp [gate])
          have isOpen : z (gate 0) = false := by
            cases c : z (gate 0) with
            | false => rfl
            | true => exact absurd (c.trans shut.symm) change
          exact .inr ⟨k, _, Nat.le_refl _, same ▸ ok.2.2 isOpen, route⟩
        · have shut' : z (gate 0) = true := (rest _ fun c => e c.symm).trans shut
          rcases v with (v | v) | w
          · exact absurd (by rw [show v = 0 from Fin.ext (by omega)]; rfl) e
          · have : Sum.inl (Sum.inr v) = (plug 0 : Pieces 1 (Fin n)) := by
              rw [show v = 0 from Fin.ext (by omega)]; rfl
            rw [this] at change
            have was := before.legal (R := Guarded R G) ⟨rx, rfl, fun e => by cases e⟩
            exact absurd (ok.2.1.trans was.2.1.symm) change
          · exact .inl ⟨shut', here, .move route ⟨w, change, fun j ne => rest _ (by simpa using ne)⟩ ok.1⟩
      · exact .inr ⟨j, u, by omega, goal, route⟩
    | take p _ isOpen _ _ ih =>
      rcases ih with ⟨shut, -, -⟩ | h
      · rw [show p = 0 from Fin.ext (by omega), shut] at isOpen
        cases isOpen
      · exact .inr h
  have complete : ∀ {j y}, Route R x j y →
      Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) j (withGuard y true)
        fun _ => false := by
    intro j y route
    induction route with
    | stay _ => exact .stay
    | @move j y z _ move ok ih =>
      obtain ⟨w, change, rest⟩ := move
      refine .turn ih ⟨.inr w, change, ?_⟩ ⟨ok, rfl, fun e => by cases e⟩ trivial
        fun _ e => by cases e
      rintro ((v | v) | u) ne
      · rfl
      · rfl
      · exact rest u fun e => ne (by rw [e])
  have route_legal : ∀ {j y}, Route R x j y → R y := fun r => by cases r <;> assumption
  have prize_one : ∀ q, prize q = prize 0 := fun q => by rw [show q = 0 from Fin.ext (by omega)]
  refine ⟨a, fits, all, look, fun k => ⟨?_, ?_⟩, fun b play out => ?_, fun j b q play out => ?_⟩
  · rintro ⟨j, b, less, play, out⟩
    have hand := ((plays Any any_fair j).1 (B.look b) fun p => decide (b (prize p) = none)).mp
      ⟨b, play, rfl, fun p => decide_eq_true_iff _⟩
    rcases sound hand with ⟨-, here, -⟩ | ⟨i, z, le, goal, route⟩
    · exact absurd out (of_decide_eq_false here)
    · exact ⟨i, z, by omega, goal, route⟩
  · rintro ⟨j, y, less, goal, route⟩
    have isOpen : Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) (j + 1)
        (withGuard y false) fun _ => false := by
      refine .turn (complete route) ⟨gate 0, by simp [withGuard, gate], ?_⟩
        ⟨route_legal route, rfl, fun _ => goal⟩ trivial fun _ e => by cases e
      rintro ((v | v) | u) ne
      · exact absurd (by rw [show v = 0 from Fin.ext (by omega)]; rfl) ne
      · rfl
      · rfl
    obtain ⟨b, play, -, hg⟩ := ((plays Any any_fair (j + 1)).1 _ _).mpr
      (.take 0 isOpen rfl rfl rfl)
    exact ⟨j + 1, b, by omega, play, (hg 0).mp (set_same _ _ _)⟩
  · have hand := ((plays Any any_fair 0).1 (B.look b) fun p => decide (b (prize p) = none)).mp
      ⟨b, play, rfl, fun p => decide_eq_true_iff _⟩
    rcases sound hand with ⟨-, here, -⟩ | ⟨i, z, le, -, -⟩
    · exact of_decide_eq_false here out
    · omega
  · obtain ⟨p, e⟩ := (plays Any any_fair j).2 b play q out
    rw [e, prize_one p]
--END
end FreeThePrize
