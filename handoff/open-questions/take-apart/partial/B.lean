-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
namespace FreeThePrize
open PlatesOnRods
variable {V H P : Type}
--BEGIN
/-! ### The full arrangements -/

/-- The place of a prize that has been pulled by some cubes. -/
def spot (κ : Option Nat) : Option Place := κ.map fun n : Nat => (-(n : Int), 0, 0)

theorem spot_some {κ : Option Nat} {d : Place} :
    spot κ = some d ↔ ∃ n : Nat, κ = some n ∧ d = (-(n : Int), 0, 0) := by
  cases κ <;> simp [spot, eq_comm]

/-- The plates show the position `s`, rod `r` is in the place `w r`, and prize `p` has been pulled
by `κ p` cubes or is gone. -/
def seat {m c : Nat} (s : V ⊕ H → Bool) (w : Fin m → Bool × Bool) (κ : Fin c → Option Nat) :
    ((V ⊕ H) ⊕ Fin m) ⊕ Fin c → Option Place
  | .inl q => some (place s w q)
  | .inr p => spot (κ p)

/-- What the plates and the prizes ask of each other. A prize is in the box only while its plug is
out, and it stands in the outer half of the tunnel only while its guard is open. -/
def Good {c : Nat} (gate plug : Fin c → V) (s : V → Bool) (κ : Fin c → Option Nat) : Prop :=
  ∀ p n, κ p = some n → n ≤ 2 ∧ (n ≤ 1 → s (plug p) = true) ∧ (n = 1 → s (gate p) = false)

theorem armed_apart (D : Plan) (c : Nat) (i j : Int) (less : i < j) (s t : Bool)
    (no : i % 2 = 0 → j = i + 1 → i < 2 * c → s = true → t = false → False) (x y z : Int)
    (h : Covers (armed D c i) (0, bit s, 0) x y z)
    (g : Covers (armed D c j) (0, bit t, 0) x y z) : False := by
  have hs : (s = true ∧ bit s = 1) ∨ bit s = 0 := by cases s <;> simp [bit]
  have ht : (t = false ∧ bit t = 0) ∨ bit t = 1 := by cases t <;> simp [bit]
  have h' : (y = 3 * i + 1 + bit s) ∨ (i < 2 * c ∧ x = -3 - D.plates ∧ i % 2 = 0 ∧
      y = 3 * i + 2 + bit s) ∨ (i % 2 = 1 ∧ y = 3 * i + bit s) := by
    rcases h with h | h
    · have := h.1
      simp only at this
      omega
    · simp only [arm] at h
      omega
  have g' : (y = 3 * j + 1 + bit t) ∨ (j % 2 = 0 ∧ y = 3 * j + 2 + bit t) ∨
      (j % 2 = 1 ∧ y = 3 * j + bit t) := by
    rcases g with h | h
    · have := h.1
      simp only at this
      omega
    · simp only [arm] at h
      omega
  have e : i % 2 = 0 ∧ j = i + 1 ∧ i < 2 * c ∧ bit s = 1 ∧ bit t = 0 := by omega
  refine no e.1 e.2.1 e.2.2.1 ?_ ?_
  · rcases hs with h | h
    · exact h.1
    · omega
  · rcases ht with h | h
    · exact h.1
    · omega

theorem armed_free (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates)
    (s : Bool) (x y z : Int) (h : Covers (armed D c i) (0, bit s, 0) x y z) : free D c x y z := by
  rcases h with h | h
  · exact .inr (.inl (plate_fits D i i0 iN _ (bit_or s) x y z h))
  · have hs := bit_or s
    refine .inr (.inr ?_)
    simp only [arm] at h
    unfold extra
    rcases hs with e | e <;> rw [e] at h <;> omega

theorem prize_cube {N : Nat} {p x y z : Int} {n : Nat}
    (h : Covers (prize N p) (-(n : Int), 0, 0) x y z) :
    x = -2 - N - n ∧ y = 6 * p + 3 ∧ (z = 2 ∨ z = 3) := by
  simp only [Covers, prize] at h
  omega

theorem cube_prize {N : Nat} {p x y z : Int} {n : Nat}
    (h : x = -2 - N - n ∧ y = 6 * p + 3 ∧ (z = 2 ∨ z = 3)) :
    Covers (prize N p) (-(n : Int), 0, 0) x y z := by
  simp only [Covers, prize]
  omega

theorem prize_apart (D : Plan) (c : Nat) (i p : Int) (s : Bool) (n : Nat)
    (one : i = 2 * p → n = 1 → s = false) (two : i = 2 * p + 1 → n ≤ 1 → s = true) (x y z : Int)
    (h : Covers (prize D.plates p) (-(n : Int), 0, 0) x y z)
    (g : Covers (armed D c i) (0, bit s, 0) x y z) : False := by
  have h := prize_cube h
  have b := bit_or s
  rcases g with g | g
  · have := g.1
    simp only at this
    omega
  · simp only [arm] at g
    have cases' : (i = 2 * p ∧ n = 1 ∧ bit s = 1) ∨ (i = 2 * p + 1 ∧ n ≤ 1 ∧ bit s = 0) := by omega
    rcases cases' with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · rw [one a b] at e
      exact absurd e (by decide)
    · rw [two a b] at e
      exact absurd e (by decide)

section fits

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}

/-- The plates of the prizes come first. Prize `p` has the guard `2 p` and the plug `2 p + 1`. -/
structure Numbered (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H)))
    (gate plug : Fin c → V) : Prop where
  inj : ∀ i j, code i = code j → i = j
  lt : ∀ i, code i < N
  small : ∀ r, r ∈ F → r.length ≤ 3
  gate : ∀ p, code (.inl (gate p)) = 2 * p.val
  plug : ∀ p, code (.inl (plug p)) = 2 * p.val + 1

theorem Numbered.room (h : Numbered code N F gate plug) : 2 * c ≤ N := by
  cases c with
  | zero => omega
  | succ c =>
    have := h.lt (.inl (plug (Fin.last c)))
    rw [h.plug] at this
    simp only [Fin.last] at this
    omega

theorem Numbered.is_gate (h : Numbered code N F gate plug) {q : V ⊕ H} {p : Fin c}
    (e : (code q : Int) = 2 * (p.val : Int)) : q = .inl (gate p) :=
  h.inj _ _ (by rw [h.gate]; omega)

theorem Numbered.is_plug (h : Numbered code N F gate plug) {q : V ⊕ H} {p : Fin c}
    (e : (code q : Int) = 2 * (p.val : Int) + 1) : q = .inl (plug p) :=
  h.inj _ _ (by rw [h.plug]; omega)

theorem place_rods {m : Nat} {s t : V ⊕ H → Bool} {w u : Fin m → Bool × Bool}
    (h : place s w = place t u) : w = u := by
  funext r
  have : (bit (w r).1, 0, bit (w r).2) = ((bit (u r).1, 0, bit (u r).2) : Place) :=
    congrFun h (.inr r)
  exact Prod.ext (bit_inj (congrArg (fun d : Place => d.1) this))
    (bit_inj (congrArg (fun d : Place => d.2.2) this))

/-- Parts that fit follow the rules. -/
theorem seat_fits (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    (f : (prizeBox code N F c).Fits (seat s w κ)) :
      Seated F s w ∧ Good gate plug (fun v => s (.inl v)) κ := by
  have sound := plan_sound h.lt h.small
  have known := fits_iff h.inj h.lt h.small (F := F)
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  refine ⟨?_, ?_⟩
  · have old : (build code N F).Fits (place s w) := by
      constructor
      · rintro (i | r) x y z k
        · exact plate_fits (plan code N F) (code i) (by omega)
            (by have := h.lt i; omega) _ (bit_or _) x y z k
        · have := r.isLt
          exact (rod_spot (plan code N F) c sound r.val (by omega) (by omega) (w r).1 (w r).2 _
            (.inl rfl) (f.inside (.inl (.inr r)) _ rfl)).1 x y z k
      · intro p q ne x y z k g
        refine f.apart (.inl p) (.inl q) _ _ (fun e => ne (Sum.inl.inj e)) rfl rfl x y z ?_ ?_
        · cases p with
          | inl i => exact .inl k
          | inr r => exact k
        · cases q with
          | inl i => exact .inl g
          | inr r => exact g
    obtain ⟨s', w', e, ok⟩ := (known _).mp old
    rw [place_pieces e, place_rods e]
    exact ok
  · intro p n hn
    have n2 := hκ p n hn
    refine ⟨n2, fun n1 => ?_, fun n1 => ?_⟩
    · refine Classical.byContradiction fun no => ?_
      have no : s (.inl (plug p)) = false := by simpa using no
      refine f.apart (.inr p) (.inl (.inl (.inl (plug p)))) (-(n : Int), 0, 0)
        (0, bit (s (.inl (plug p))), 0) (by simp) (by simp [seat, spot, hn]) rfl
        (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩) (.inr ?_)
      have := p.isLt
      rw [no, h.plug]
      simp only [Covers, bit, arm, eN, Bool.false_eq_true, if_false, if_true]
      omega
    · refine Classical.byContradiction fun no => ?_
      have no : s (.inl (gate p)) = true := by simpa using no
      refine f.apart (.inr p) (.inl (.inl (.inl (gate p)))) (-(n : Int), 0, 0)
        (0, bit (s (.inl (gate p))), 0) (by simp) (by simp [seat, spot, hn]) rfl
        (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩) (.inr ?_)
      have := p.isLt
      rw [no, h.gate]
      simp only [Covers, bit, arm, eN, Bool.false_eq_true, if_false, if_true]
      omega

/-- The list of all full arrangements. -/
theorem fits_seat (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false) :
    (prizeBox code N F c).Fits (seat s w κ) ↔
      Seated F s w ∧ Good gate plug (fun v => s (.inl v)) κ := by
  have sound := plan_sound h.lt h.small
  have known := fits_iff h.inj h.lt h.small (F := F)
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  constructor
  · exact seat_fits h hκ
  · rintro ⟨seated, good⟩
    have old := (known _).mpr ⟨s, w, rfl, seated⟩
    have rod_hollow : ∀ r x y z, Covers ((plan code N F).rod (r.val : Int))
        (place s w (.inr r)) x y z → (plan code N F).hollow x y z := fun r =>
      old.inside (.inr r)
    have rod_side : ∀ (r : Fin F.length) x y z, Covers ((plan code N F).rod (r.val : Int))
        (place s w (.inr r)) x y z → 0 ≤ x := by
      intro r x y z k
      have k' := rod_box (plan code N F) r.val (by omega) (by have := r.isLt; omega) sound _ _ _ k
      have e : (place s w (.inr r)).1 = bit (w r).1 := rfl
      have := bit_or (w r).1
      omega
    have plates : ∀ i j : V ⊕ H, i ≠ j → ∀ x y z,
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
        Covers (armed (plan code N F) c (code j)) (0, bit (s j), 0) x y z → False := by
      have half : ∀ i j : V ⊕ H, code i < code j → ∀ x y z,
          Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
          Covers (armed (plan code N F) c (code j)) (0, bit (s j), 0) x y z → False := by
        intro i j less
        refine armed_apart _ c _ _ (by omega) _ _ fun even next low on off => ?_
        have lt : code i / 2 < c := by omega
        have gi : i = .inl (gate ⟨code i / 2, lt⟩) := h.is_gate (by simp only; omega)
        have pj : j = .inl (plug ⟨code i / 2, lt⟩) := h.is_plug (by simp only; omega)
        rw [pj] at off
        rw [gi, calm _ off] at on
        exact absurd on (by decide)
      intro i j ne x y z k g
      by_cases less : code i < code j
      · exact half i j less x y z k g
      · have : code i ≠ code j := fun e => ne (h.inj _ _ e)
        exact half j i (by omega) x y z g k
    have mixed : ∀ (i : V ⊕ H) (r : Fin F.length) x y z,
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
        Covers ((plan code N F).rod (r.val : Int)) (place s w (.inr r)) x y z → False := by
      intro i r x y z k g
      rcases k with k | k
      · exact old.apart (.inl i) (.inr r) (by simp) x y z k g
      · have := rod_side r x y z g
        have := h.lt i
        simp only [arm] at k
        omega
    have coins : ∀ (p : Fin c) n, κ p = some n → ∀ (i : V ⊕ H) x y z,
        Covers (prize N (p.val : Int)) (-(n : Int), 0, 0) x y z →
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z → False := by
      intro p n hn i
      obtain ⟨-, one, two⟩ := good p n hn
      refine prize_apart (plan code N F) c (code i) p.val (s i) n (fun e n1 => ?_) fun e n1 => ?_
      · rw [h.is_gate e]
        exact two n1
      · rw [h.is_plug e]
        exact one n1
    constructor
    · rintro ((i | r) | p) d hd x y z k
      · cases hd
        exact armed_free (plan code N F) c (code i) (by omega) (by have := h.lt i; omega) _ x y z k
      · cases hd
        exact .inr (.inl (rod_hollow r x y z k))
      · replace hd := spot_some.mp hd
        obtain ⟨n, hn, rfl⟩ := hd
        have k := prize_cube k
        have n2 := hκ p n hn
        have := p.isLt
        show free (plan code N F) c x y z
        unfold free extra
        rw [eN, eM]
        by_cases out : n = 2
        · exact .inl (by omega)
        · exact .inr (.inr (by omega))
    · rintro ((i | r) | p) ((j | t) | q) d e ne hd he x y z k g
      · cases hd
        cases he
        exact plates i j (fun e => ne (by rw [e])) x y z k g
      · cases hd
        cases he
        exact mixed i t x y z k g
      · cases hd
        replace he := spot_some.mp he
        obtain ⟨n, hn, rfl⟩ := he
        exact coins q n hn i x y z g k
      · cases hd
        cases he
        exact mixed j r x y z g k
      · cases hd
        cases he
        exact old.apart (.inr r) (.inr t) (fun e => ne (by rw [Sum.inr.inj e])) x y z k g
      · cases hd
        replace he := spot_some.mp he
        obtain ⟨n, -, rfl⟩ := he
        have := rod_side r x y z k
        have := prize_cube g
        omega
      · cases he
        replace hd := spot_some.mp hd
        obtain ⟨n, hn, rfl⟩ := hd
        exact coins p n hn j x y z k g
      · cases he
        replace hd := spot_some.mp hd
        obtain ⟨n, -, rfl⟩ := hd
        have := rod_side t x y z g
        have := prize_cube k
        omega
      · replace hd := spot_some.mp hd
        replace he := spot_some.mp he
        obtain ⟨n, -, rfl⟩ := hd
        obtain ⟨m, -, rfl⟩ := he
        have a := prize_cube k
        have b := prize_cube g
        exact ne (by rw [show p = q from Fin.ext (by omega)])

end fits
--END
end FreeThePrize
