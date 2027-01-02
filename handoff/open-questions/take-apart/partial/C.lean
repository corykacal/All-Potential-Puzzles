-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B
namespace FreeThePrize
open PlatesOnRods
variable {V H P : Type}
--BEGIN
/-! ### The same play without solids -/

open Classical in
/-- The position in which piece `v` has been set to `b`. -/
noncomputable def set {I A : Type} (s : I → A) (v : I) (b : A) : I → A := fun i => if i = v then b else s i

theorem set_same {I A : Type} (s : I → A) (v : I) (b : A) : set s v b v = b := if_pos rfl

theorem set_other {I A : Type} (s : I → A) {v i : I} (b : A) (ne : i ≠ v) : set s v b i = s i :=
  if_neg ne

/-- Playing by the rules. One piece changes its position, or one prize leaves. A plug goes in only
when its prize is gone. A prize leaves only while its guard is open and its plug is out. The number
counts the moves of pieces. The list `g` says which prizes are gone. -/
inductive Hand {c : Nat} (gate plug : Fin c → V) (R : (V → Bool) → Prop)
    (law : (V → Bool) → (V → Bool) → Prop) (x : V → Bool) (e : Fin c → Bool) :
    Nat → (V → Bool) → (Fin c → Bool) → Prop
  | stay : Hand gate plug R law x e 0 x e
  | turn {k y z g} : Hand gate plug R law x e k y g → OneMove y z → R z → law y z →
      (∀ p, z (plug p) = false → g p = true) → Hand gate plug R law x e (k + 1) z g
  | take {k y g} (p : Fin c) : Hand gate plug R law x e k y g → y (gate p) = false →
      y (plug p) = true → g p = false → Hand gate plug R law x e k y (set g p true)

/-- What we ask of a house rule. Staying is allowed, and a change of several pieces that is allowed
can be made one piece after the other. -/
structure Fair (law : (V → Bool) → (V → Bool) → Prop) : Prop where
  refl : ∀ x, law x x
  split : ∀ x y, law x y → x ≠ y → ∃ v, y v ≠ x v ∧ law x (set x v (y v)) ∧ law (set x v (y v)) y

section hand

variable {c : Nat} {gate plug : Fin c → V} {R : (V → Bool) → Prop}
  {law : (V → Bool) → (V → Bool) → Prop} {x : V → Bool} {e : Fin c → Bool}

/-- Several prizes leave, one after the other. -/
theorem Hand.takes {k : Nat} {y : V → Bool} {g' : Fin c → Bool} :
    ∀ (l : List (Fin c)) {g : Fin c → Bool}, Hand gate plug R law x e k y g →
      (∀ p, p ∉ l → g' p = g p) → (∀ p, g p = true → g' p = true) →
      (∀ p, g p = false → g' p = true → y (gate p) = false ∧ y (plug p) = true) →
      Hand gate plug R law x e k y g'
  | [], g, h, same, _, _ => by
    have : g' = g := funext fun p => same p (List.not_mem_nil p)
    exact this ▸ h
  | p :: l, g, h, same, more, ok => by
    by_cases c' : g' p = g p
    · refine Hand.takes l h (fun q hq => ?_) more ok
      by_cases e : q = p
      · rw [e, c']
      · exact same q fun m => (List.mem_cons.mp m).elim e hq
    · have gp : g p = false := by
        cases gp : g p with
        | false => rfl
        | true => exact absurd ((more p gp).trans gp.symm) c'
      have gp' : g' p = true := by
        cases gp' : g' p with
        | false => exact absurd (gp'.trans gp.symm) c'
        | true => rfl
      refine Hand.takes l (.take p h (ok p gp gp').1 (ok p gp gp').2 gp) (fun q hq => ?_)
        (fun q hq => ?_) fun q hq hq' => ?_
      · by_cases e : q = p
        · rw [e, set_same, gp']
        · rw [set_other _ _ e]
          exact same q fun m => (List.mem_cons.mp m).elim e hq
      · by_cases e : q = p
        · rw [e, gp']
        · rw [set_other _ _ e] at hq
          exact more q hq
      · by_cases e : q = p
        · rw [e, set_same] at hq
          exact absurd hq (by decide)
        · rw [set_other _ _ e] at hq
          exact ok q hq hq'

/-- Several pieces change, one after the other. -/
theorem Hand.turns (fair : Fair law) {y : V → Bool} {g : Fin c → Bool} :
    ∀ (n : Nat) {k : Nat} (z : V → Bool), Hand gate plug R law x e k z g →
      (∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ v, v ∈ l ↔ y v ≠ z v) → law z y →
      (∀ u, (∀ v, u v = z v ∨ u v = y v) → R u ∧ ∀ p, u (plug p) = false → g p = true) →
      Hand gate plug R law x e (k + n) y g
  | 0, k, z, h, ⟨l, _, len, mem⟩, _, _ => by
    have : l = [] := List.length_eq_zero.mp len
    subst this
    have : y = z := funext fun v => Classical.byContradiction fun ne => by cases (mem v).mpr ne
    exact this ▸ h
  | n + 1, k, z, h, ⟨l, once, len, mem⟩, ok, all => by
    have _inst : DecidableEq V := fun a b => Classical.propDecidable (a = b)
    have ne : z ≠ y := by
      intro same
      subst same
      cases l with
      | nil => simp at len
      | cons v l => exact (mem v).mp (List.mem_cons_self v l) rfl
    obtain ⟨v, change, one, two⟩ := fair.split z y ok ne
    have mix : ∀ u, set z v (y v) u = z u ∨ set z v (y v) u = y u := by
      intro u
      by_cases e : u = v
      · rw [e, set_same]
        exact .inr rfl
      · exact .inl (set_other _ _ e)
    have step := Hand.turn h ⟨v, by rw [set_same]; exact change, fun i ne => set_other _ _ ne⟩
      (all _ mix).1 one (all _ mix).2
    have more := Hand.turns fair n _ step ⟨l.erase v, once.erase v, by
      rw [List.length_erase_of_mem ((mem v).mpr change), len]; rfl, fun u => ?_⟩ two fun u hu =>
        all u fun i => ?_
    · rwa [show k + 1 + n = k + (n + 1) by omega] at more
    · rw [once.mem_erase_iff, mem u]
      by_cases e : u = v
      · rw [e, set_same]
        exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h⟩
      · rw [set_other _ _ e]
        exact ⟨fun h => h.2, fun h => ⟨e, h⟩⟩
    · rcases hu i with h | h
      · rw [h]
        exact mix i
      · exact .inr h

end hand

/-! ### Every play with the box goes by the rules -/

/-- A prize that has been pulled by two cubes is gone. -/
def settle {c : Nat} (κ : Fin c → Option Nat) (p : Fin c) : Option Nat :=
  if κ p = some 2 then none else κ p

theorem settle_some {c : Nat} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    {p : Fin c} {n : Nat} (h : settle κ p = some n) : κ p = some n ∧ n ≤ 1 := by
  unfold settle at h
  split at h
  · cases h
  · rename_i no
    have := hκ p n h
    have : n ≠ 2 := fun e => no (e ▸ h)
    exact ⟨h, by omega⟩

/-- Which prizes are gone. -/
def gone {c : Nat} (κ : Fin c → Option Nat) (p : Fin c) : Bool := (κ p).isNone

theorem cleared_one {B : Frame V} {b c c' : B.State} (h : B.Cleared b c) (h' : B.Cleared b c') :
    c = c' := by
  funext p
  rcases h p with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases h' p with ⟨e', a'⟩ | ⟨e', a'⟩
  · rw [e, e']
  · cases hb : b p with
    | none => rw [e, e', hb]
    | some d => exact absurd (a d hb) (a' d hb)
  · cases hb : b p with
    | none => rw [e, e', hb]
    | some d => exact absurd (a' d hb) (a d hb)
  · rw [e, e']

section plays

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}

theorem look_seat (s : V ⊕ H → Bool) (w : Fin F.length → Bool × Bool) (κ : Fin c → Option Nat) :
    (prizeBox code N F c).look (seat s w κ) = fun v => s (.inl v) := by
  funext v
  show decide (some ((0, bit (s (.inl v)), 0) : Place) = some (0, 1, 0)) = s (.inl v)
  cases s (.inl v) <;> decide

theorem armed_cube (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (s : Bool) :
    Covers (armed D c i) (0, bit s, 0) (-1 - i) (3 * i + 1 + bit s) (-1) :=
  .inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
    by simp only; omega, by simp only; omega⟩

theorem rod_core (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (u v : Bool) :
    Covers (D.rod r) (bit u, 0, bit v) (8 * r + 2 + bit u) 0 (bit v) :=
  ⟨by simp only; omega, .inl ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩⟩

theorem cleared_seat (h : Numbered code N F gate plug) (s : V ⊕ H → Bool)
    (w : Fin F.length → Bool × Bool) {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2) :
    (prizeBox code N F c).Cleared (seat s w κ) (seat s w (settle κ)) := by
  have room := h.room
  have corner : ∀ x y z : Int, Inside (prizeBox code N F c).lo (prizeBox code N F c).hi x y z ↔
      -3 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  rintro ((i | r) | p)
  · refine .inr ⟨rfl, fun d hd away => ?_⟩
    cases hd
    have b := bit_or (s i)
    have := h.lt i
    refine away _ _ _ (armed_cube (plan code N F) c (code i) (by omega) (by omega) (s i)) ((corner _ _ _).2 (by omega))
  · refine .inr ⟨rfl, fun d hd away => ?_⟩
    cases hd
    have b := bit_or (w r).1
    have b' := bit_or (w r).2
    have := r.isLt
    refine away _ _ _ (rod_core (plan code N F) r.val (by omega) (by omega) (w r).1 (w r).2)
      ((corner _ _ _).2 (by omega))
  · by_cases out : κ p = some 2
    · refine .inl ⟨by simp [seat, settle, out, spot], fun d hd x y z k inside => ?_⟩
      obtain ⟨n, hn, rfl⟩ := spot_some.mp hd
      rw [out] at hn
      cases hn
      have k := prize_cube k
      have := (corner _ _ _).1 inside
      omega
    · refine .inr ⟨by simp [seat, settle, out], fun d hd away => ?_⟩
      obtain ⟨n, hn, rfl⟩ := spot_some.mp hd
      have := hκ p n hn
      have : n ≠ 2 := fun e => out (e ▸ hn)
      have := p.isLt
      exact away (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩)
        ((corner _ _ _).2 (by omega))

theorem shove_close {S : P → Prop} {a b : P → Option Place} (h : Shove S a b) {p : P} {d : Place}
    (hd : a p = some d) : ∃ e, b p = some e ∧ Close d e := by
  obtain ⟨v, near, go, rest⟩ := h
  by_cases hp : S p
  · refine ⟨shift v d, by rw [(go p hp).2, hd]; rfl, .inr ?_⟩
    unfold Near shift at *
    simp only at near ⊢
    omega
  · exact ⟨d, by rw [rest p hp, hd], .inl rfl⟩

theorem shove_none {S : P → Prop} {a b : P → Option Place} (h : Shove S a b) {p : P}
    (hd : a p = none) : b p = none := by
  obtain ⟨_, _, go, rest⟩ := h
  have : ¬ S p := fun hp => (go p hp).1 hd
  exact (rest p this).trans hd

/-- After a slide of any group every part is again in one of its known places. -/
theorem shove_seat (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {S : (prizeBox code N F c).Part → Prop} {b : (prizeBox code N F c).State}
    (push : Shove S (seat s w κ) b) (fits : (prizeBox code N F c).Fits b) :
    ∃ t u κ', b = seat t u κ' ∧ (∀ p n, κ' p = some n → n ≤ 2) ∧
      (∀ p, κ' p = none ↔ κ p = none) := by
  have sound := plan_sound h.lt h.small
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  have plates : ∀ i : V ⊕ H, ∃ t : Bool, b (.inl (.inl i)) = some (0, bit t, 0) := by
    intro i
    obtain ⟨e, he, close⟩ := shove_close push (p := .inl (.inl i)) rfl
    obtain ⟨t, rfl⟩ := armed_place (plan code N F) c (code i) (by omega)
      (by have := h.lt i; omega) (s i) e close (fits.inside (.inl (.inl i)) _ he)
    exact ⟨t, he⟩
  have rods : ∀ r : Fin F.length, ∃ u : Bool × Bool,
      b (.inl (.inr r)) = some (bit u.1, 0, bit u.2) := by
    intro r
    obtain ⟨e, he, close⟩ := shove_close push (p := .inl (.inr r)) rfl
    have := r.isLt
    obtain ⟨-, u, u', rfl⟩ := rod_spot (plan code N F) c sound r.val (by omega) (by omega)
      (w r).1 (w r).2 e close (fits.inside (.inl (.inr r)) _ he)
    exact ⟨(u, u'), he⟩
  have coins : ∀ p : Fin c, ∃ n : Option Nat, b (.inr p) = spot n ∧ (∀ m, n = some m → m ≤ 2) ∧
      (n = none ↔ κ p = none) := by
    intro p
    cases hp : κ p with
    | none => exact ⟨none, shove_none push (by simp [seat, hp, spot]), by simp, by simp⟩
    | some n =>
      obtain ⟨e, he, close⟩ := shove_close push (p := .inr p) (d := (-(n : Int), 0, 0))
        (by simp [seat, hp, spot])
      have := p.isLt
      obtain ⟨m, hm, rfl⟩ := prize_spot (plan code N F) c p.val (by omega) (by omega)
        (by omega) n (hκ p n hp) e close (fits.inside (.inr p) _ he)
      exact ⟨some m, he, fun k hk => by cases hk; exact hm, by simp⟩
  refine ⟨fun i => Classical.choose (plates i), fun r => Classical.choose (rods r),
    fun p => Classical.choose (coins p), ?_, fun p => (Classical.choose_spec (coins p)).2.1,
    fun p => (Classical.choose_spec (coins p)).2.2⟩
  funext q
  rcases q with (i | r) | p
  · exact Classical.choose_spec (plates i)
  · exact Classical.choose_spec (rods r)
  · exact (Classical.choose_spec (coins p)).1

/-- The plates and rods of a pushed group form a pushed group in the old box. -/
theorem shove_push {m : Nat} {s t : V ⊕ H → Bool} {w u : Fin m → Bool × Bool}
    {κ κ' : Fin c → Option Nat} {S : ((V ⊕ H) ⊕ Fin m) ⊕ Fin c → Prop}
    (h : Shove S (seat s w κ) (seat t u κ')) :
    Push (fun q => S (.inl q)) (place s w) (place t u) := by
  obtain ⟨v, near, go, rest⟩ := h
  exact ⟨v, near, fun q hq => Option.some.inj (go (.inl q) hq).2,
    fun q hq => Option.some.inj (rest (.inl q) hq)⟩

/-- **From the box to the rules.** -/
theorem play_hand (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    {law : (V → Bool) → (V → Bool) → Prop} (fair : Fair law) {x : V → Bool} {f : H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {k : Nat} {b : (prizeBox code N F c).State}
    (play : (prizeBox code N F c).Play law (seat (join x f) w κ) k b) :
    ∃ s u κ', b = seat s u κ' ∧ (∀ p n, κ' p = some n → n ≤ 1) ∧ Seated F s u ∧
      Good gate plug (fun v => s (.inl v)) κ' ∧
      Hand gate plug R law x (gone κ) k (fun v => s (.inl v)) (gone κ') := by
  induction play with
  | stay fits =>
    obtain ⟨one, two⟩ := seat_fits h (fun p n e => Nat.le_succ_of_le (hκ p n e)) fits
    exact ⟨_, _, _, rfl, hκ, one, two, .stay⟩
  | @step k m b b' d S _ push fits ok count clear ih =>
    obtain ⟨s, u, κ₁, rfl, h1, seated, good, hand⟩ := ih
    obtain ⟨t, u', κ₂, rfl, h2, none'⟩ := shove_seat h h1 push fits
    obtain ⟨seated', good'⟩ := seat_fits h h2 fits
    have := cleared_one clear (cleared_seat h t u' h2)
    subst this
    have good2 : Good gate plug (fun v => t (.inl v)) (settle κ₂) := fun p n e =>
      good' p n (settle_some h2 e).1
    refine ⟨_, _, _, rfl, fun p n e => (settle_some h2 e).2, seated', good2, ?_⟩
    -- first the prizes that leave
    have taken : Hand gate plug R law x (gone κ) k (fun v => s (.inl v)) (gone (settle κ₂)) := by
      have same1 : ∀ p, gone κ₁ p = false → gone (settle κ₂) p = true → κ₂ p = some 2 := by
        intro p a b
        unfold gone settle at b
        split at b
        · assumption
        · have : κ₂ p = none := by simpa using b
          have := (none' p).mp this
          rw [gone, this] at a
          exact absurd a (by decide)
      refine hand.takes (fins c) (fun p hp => absurd (fins_complete c p) hp) (fun p hp => ?_)
        fun p a b => ?_
      · have : κ₁ p = none := by simpa [gone] using hp
        have := (none' p).mpr this
        simp [gone, settle, this]
      · have two := same1 p a b
        cases e : κ₁ p with
        | none =>
          rw [(none' p).mpr e] at two
          cases two
        | some n =>
          have n1 : n = 1 := by
            obtain ⟨e', he', close⟩ := shove_close push (p := .inr p) (d := (-(n : Int), 0, 0))
              (by simp [seat, e, spot])
            have he' : spot (κ₂ p) = some e' := he'
            rw [two] at he'
            simp only [spot, Option.map_some', Option.some.injEq] at he'
            subst he'
            have := h1 p n e
            unfold Close Near at close
            simp only [Prod.mk.injEq] at close
            omega
          obtain ⟨-, a, b⟩ := good p n e
          exact ⟨b n1, a (by omega)⟩
    -- then the plates that move
    obtain ⟨moved, still⟩ := push_plates (shove_push push)
    have seated2 : Seated F t u := by
      rcases still with e | e
      · exact e ▸ seated'
      · exact e ▸ seated
    rw [look_seat, look_seat] at ok
    obtain ⟨l, once, len, mem⟩ := count
    refine taken.turns fair m _ ⟨l, once, len, fun v => (mem v).trans (moved (.inl v))⟩ ok
      fun z hz => ⟨(same.positions z).mpr ⟨fun e => s (.inr e), ?_⟩, fun p hp => ?_⟩
    · refine seated_meets (w := u) (seated_between seated seated2 (u := join z _) fun i => ?_)
      cases i with
      | inl v => exact hz v
      | inr e => exact .inl rfl
    · cases e : settle κ₂ p with
      | none => simp [gone, e]
      | some n =>
        obtain ⟨e2, n1⟩ := settle_some h2 e
        have after := (good' p n e2).2.1 n1
        have before : s (.inl (plug p)) = true := by
          cases e1 : κ₁ p with
          | none =>
            rw [(none' p).mpr e1] at e2
            cases e2
          | some m => exact (good p m e1).2.1 (h1 p m e1)
        have : z (plug p) = true := (hz (plug p)).elim (fun e => e.trans before) fun e => e.trans after
        rw [this] at hp
        exact absurd hp (by decide)

end plays
--END
end FreeThePrize
