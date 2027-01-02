-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C
namespace FreeThePrize
open PlatesOnRods
variable {V H P : Type}
--BEGIN
/-! ### Everything that the rules allow can be played with the box -/

/-- No prize has been pulled, and the prizes in `e` are gone. -/
def home {c : Nat} (e : Fin c → Bool) (p : Fin c) : Option Nat := if e p then none else some 0

theorem gone_home {c : Nat} (e : Fin c → Bool) : gone (home e) = e := by
  funext p
  unfold gone home
  cases e p <;> rfl

theorem settle_low {c : Nat} {κ : Fin c → Option Nat} (h : ∀ p n, κ p = some n → n ≤ 1) :
    settle κ = κ := by
  funext p
  exact if_neg fun e => absurd (h p 2 e) (by omega)

theorem home_low {c : Nat} {e : Fin c → Bool} : ∀ p n, home e p = some n → n ≤ 1 := by
  intro p n h
  unfold home at h
  split at h
  · cases h
  · cases h
    omega

section back

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}
  {law : (V → Bool) → (V → Bool) → Prop} {a : (prizeBox code N F c).State} {k : Nat}

/-- One plate or rod slides. -/
theorem one_slide (h : Numbered code N F gate plug) {s t : V ⊕ H → Bool}
    {w u : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) {q : (V ⊕ H) ⊕ Fin F.length}
    (move : Slide q (place s w) (place t u)) (fits : (prizeBox code N F c).Fits (seat t u κ))
    (ok : law (fun v => s (.inl v)) fun v => t (.inl v)) {m : Nat}
    (count : Count (fun v : V => Sum.inl (Sum.inl v) = q) m) :
    (prizeBox code N F c).Play law a (k + m) (seat t u κ) := by
  have clear := cleared_seat h t u fun p n e => Nat.le_succ_of_le (hκ p n e)
  rw [settle_low hκ] at clear
  obtain ⟨d, near, go, rest⟩ := slide_push move
  refine .step (fun r => r = .inl q) play ⟨d, near, ?_, ?_⟩ fits
    (by rw [look_seat, look_seat]; exact ok) ?_ clear
  · rintro _ rfl
    exact ⟨by simp [seat], congrArg some (go q rfl)⟩
  · intro r hr
    cases r with
    | inl r => exact congrArg some (rest r fun e => hr (congrArg _ e))
    | inr p => rfl
  · obtain ⟨l, once, len, mem⟩ := count
    exact ⟨l, once, len, fun v => (mem v).trans ⟨congrArg _, Sum.inl.inj⟩⟩

theorem count_none {q : (V ⊕ H) ⊕ P} (no : ∀ v, Sum.inl (Sum.inl v) ≠ q) :
    Count (fun v : V => Sum.inl (Sum.inl v) = q) 0 :=
  ⟨[], .nil, rfl, fun v => ⟨fun m => absurd m (List.not_mem_nil v), fun e => absurd e (no v)⟩⟩

theorem count_one (v : V) :
    Count (fun u : V => (Sum.inl (Sum.inl u) : (V ⊕ H) ⊕ P) = .inl (.inl v)) 1 :=
  ⟨[v], by simp, rfl, fun u => by simp⟩

/-- While the plates and the prizes stand still, the rods can go to any other places. -/
theorem rods_go (h : Numbered code N F gate plug) (refl : ∀ x, law x x) {s : V ⊕ H → Bool}
    {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (good : Good gate plug (fun v => s (.inl v)) κ)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false)
    {w w' : Fin F.length → Bool × Bool} (ok : Seated F s w) (ok' : Seated F s w')
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) :
    (prizeBox code N F c).Play law a k (seat s w' κ) := by
  have fits : ∀ {u}, Seated F s u → (prizeBox code N F c).Fits (seat s u κ) := fun e =>
    (fits_seat h (fun p n e => Nat.le_succ_of_le (hκ p n e)) calm).mpr ⟨e, good⟩
  have walk : ∀ {w : Fin F.length → Bool × Bool} (r : Fin F.length) {v}, Seated F s w →
      (prizeBox code N F c).Play law a k (seat s w κ) → Walk (Allowed (F.get r) s) (w r) v →
      (prizeBox code N F c).Play law a k (seat s (put w r v) κ) ∧ Seated F s (put w r v) := by
    intro w r v ok play way
    have seat' : ∀ u, Allowed (F.get r) s u → Seated F s (put w r u) := by
      intro u hu t
      by_cases e : t = r
      · subst e
        rw [put_same]
        exact hu
      · rw [put_other _ _ e]
        exact ok t
    induction way with
    | stay hh =>
      have same : put w r (w r) = w := by
        funext t
        by_cases e : t = r
        · subst e
          exact put_same _ _ _
        · exact put_other _ _ e
      rw [same]
      exact ⟨play, ok⟩
    | @hop u v _ hop hv ih =>
      refine ⟨one_slide h hκ ih.1 (q := .inr r) ⟨?_, ?_⟩ (fits (seat' v hv)) (refl _)
        (count_none fun _ => by simp), seat' v hv⟩
      · show Near (bit (put w r u r).1, 0, bit (put w r u r).2)
          (bit (put w r v r).1, 0, bit (put w r v r).2)
        rw [put_same, put_same]
        exact hop_near hop
      · intro q hq
        cases q with
        | inl _ => rfl
        | inr t =>
          have ne : t ≠ r := fun e => hq (congrArg Sum.inr e)
          show (bit (put w r v t).1, 0, bit (put w r v t).2) =
            (bit (put w r u t).1, (0 : Int), bit (put w r u t).2)
          rw [put_other _ _ ne, put_other _ _ ne]
  have part : ∀ n, n ≤ F.length → ∃ u, (∀ r : Fin F.length, u r = if r.val < n then w' r else w r) ∧
      Seated F s u ∧ (prizeBox code N F c).Play law a k (seat s u κ) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨w, fun r => by simp, ok, play⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, hu, seated, play⟩ := ih (by omega)
      obtain ⟨more, seated'⟩ := walk ⟨n, hn⟩ seated play
        (allowed_joined (seated ⟨n, hn⟩) (ok' ⟨n, hn⟩))
      refine ⟨_, fun r => ?_, seated', more⟩
      by_cases e : r = ⟨n, hn⟩
      · subst e
        rw [put_same, if_pos (by simp only; omega)]
      · have ne : r.val ≠ n := fun h => e (Fin.ext h)
        rw [put_other _ _ e, hu]
        by_cases less : r.val < n
        · rw [if_pos less, if_pos (by omega)]
        · rw [if_neg less, if_neg (by omega)]
  obtain ⟨u, hu, -, play⟩ := part F.length (Nat.le_refl _)
  have : u = w' := by
    funext r
    rw [hu, if_pos r.isLt]
  exact this ▸ play

/-- The hidden plates can make room for one move of a visible plate. -/
theorem lift_move (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    (calm : ∀ y, R y → ∀ p, y (plug p) = false → y (gate p) = false)
    (refl : ∀ x, law x x) {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {y : V → Bool} {f : H → Bool} {w : Fin F.length → Bool × Bool} (seated : Seated F (join y f) w)
    (good : Good gate plug y κ) (play : (prizeBox code N F c).Play law a k (seat (join y f) w κ))
    {m : Nat} {z : V → Bool} {f' : H → Bool} (p : Play (Written F) y f m z f') :
    (m = 0 → z = y ∧ ∀ u, Seated F (join y f') u →
      (prizeBox code N F c).Play law a k (seat (join y f') u κ)) ∧
    (m = 1 → law y z → Good gate plug z κ → ∀ u, Seated F (join z f') u →
      (prizeBox code N F c).Play law a (k + 1) (seat (join z f') u κ)) := by
  have legal : ∀ {y f}, Written F y f → R y := fun e => (same.positions _).mpr ⟨_, e⟩
  have still : ∀ {y f} {w u : Fin F.length → Bool × Bool} {k}, Good gate plug y κ →
      Seated F (join y f) w → Seated F (join y f) u →
      (prizeBox code N F c).Play law a k (seat (join y f) w κ) →
      (prizeBox code N F c).Play law a k (seat (join y f) u κ) := fun good one two play =>
    rods_go h refl (s := join _ _) hκ good (calm _ (legal (seated_meets one))) one two play
  have fits : ∀ {y f u}, Seated F (join y f) u → Good gate plug y κ →
      (prizeBox code N F c).Fits (seat (join y f) u κ) := fun one good =>
    (fits_seat h (s := join _ _) (fun p n e => Nat.le_succ_of_le (hκ p n e))
      (calm _ (legal (seated_meets one)))).mpr ⟨one, good⟩
  have inner : ∀ {y g g'} {k}, Good gate plug y κ → Written F y g → OneMove g g' →
      Written F y g' → (∀ u, Seated F (join y g) u →
        (prizeBox code N F c).Play law a k (seat (join y g) u κ)) →
      ∀ u, Seated F (join y g') u →
        (prizeBox code N F c).Play law a k (seat (join y g') u κ) := by
    intro y g g' k good before move ok go u hu
    obtain ⟨e, change, rest⟩ := move
    have change' : join y g' (.inr e) ≠ join y g (.inr e) := change
    have rest' : ∀ j, j ≠ .inr e → join y g' j = join y g j := by
      intro j ne
      cases j with
      | inl v => rfl
      | inr i => exact rest i fun same => ne (congrArg Sum.inr same)
    obtain ⟨m, here, there⟩ := seated_shared h.small ⟨_, change', rest'⟩ before ok
    exact still good there hu (one_slide h hκ (go m here) (plate_slides m change' rest')
      (fits there good) (refl _) (count_none fun _ => by simp))
  induction p with
  | stay _ => exact ⟨fun _ => ⟨rfl, fun u hu => still good seated hu play⟩, fun e => by cases e⟩
  | @hidden m z g g' before move ok ih =>
    refine ⟨fun e => ?_, fun e lawful good' => ?_⟩
    · obtain ⟨rfl, go⟩ := ih.1 e
      exact ⟨rfl, inner good before.finish move ok go⟩
    · exact inner good' before.finish move ok (ih.2 e lawful good')
  | @visible m z g z' before move ok ih =>
    refine ⟨fun e => by omega, fun e lawful good' u hu => ?_⟩
    obtain ⟨rfl, go⟩ := ih.1 (by omega)
    obtain ⟨v, change, rest⟩ := move
    have change' : join z' g (.inl v) ≠ join z g (.inl v) := change
    have rest' : ∀ j, j ≠ .inl v → join z' g j = join z g j := by
      intro j ne
      cases j with
      | inl i => exact rest i fun same => ne (congrArg Sum.inl same)
      | inr e => rfl
    obtain ⟨m, here, there⟩ := seated_shared h.small ⟨_, change', rest'⟩ before.finish ok
    exact still good' there hu (one_slide h hκ (go m here) (plate_slides m change' rest')
      (fits there good') lawful (count_one v))

/-- A prize is pulled by one cube. -/
theorem pull (h : Numbered code N F gate plug) (refl : ∀ x, law x x) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} (seated : Seated F s w)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false)
    {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (good : Good gate plug (fun v => s (.inl v)) κ) {p : Fin c} {n : Nat} (at_ : κ p = some n)
    (isOpen : s (.inl (gate p)) = false) (out : s (.inl (plug p)) = true)
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) :
    (prizeBox code N F c).Play law a k (seat s w (settle (set κ p (some (n + 1))))) := by
  have n1 := hκ p n at_
  have low : ∀ q m, set κ p (some (n + 1)) q = some m → m ≤ 2 := by
    intro q m hm
    by_cases e : q = p
    · rw [e, set_same] at hm
      cases hm
      omega
    · rw [set_other _ _ e] at hm
      exact Nat.le_succ_of_le (hκ q m hm)
  have good' : Good gate plug (fun v => s (.inl v)) (set κ p (some (n + 1))) := by
    intro q m hm
    by_cases e : q = p
    · subst e
      exact ⟨low q m hm, fun _ => out, fun _ => isOpen⟩
    · rw [set_other _ _ e] at hm
      exact good q m hm
  refine .step (m := 0) (fun q => q = .inr p) play ⟨(-1, 0, 0), .inl ⟨.inr (by decide), rfl, rfl⟩, ?_, ?_⟩
    ((fits_seat h low calm).mpr ⟨seated, good'⟩) (by rw [look_seat, look_seat]; exact refl _)
    ⟨[], .nil, rfl, fun v => by simp [prizeBox]⟩ (cleared_seat h s w low)
  · rintro _ rfl
    refine ⟨by simp [seat, at_, spot], ?_⟩
    simp only [seat, set_same, at_, spot, Option.map_some', shift, Option.some.injEq, Prod.mk.injEq]
    omega
  · intro q hq
    rcases q with q | q
    · rfl
    · show spot _ = spot _
      rw [set_other _ _ fun e => hq (congrArg _ e)]

theorem Hand.legal {R : (V → Bool) → Prop} {x y : V → Bool} {e g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) (start : R x) : R y := by
  induction p with
  | stay => exact start
  | turn _ _ r _ _ _ => exact r
  | take _ _ _ _ _ ih => exact ih

theorem Hand.plugged {R : (V → Bool) → Prop} {x y : V → Bool} {e g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) (start : ∀ p, x (plug p) = false → e p = true) :
    ∀ p, y (plug p) = false → g p = true := by
  induction p with
  | stay => exact start
  | turn _ _ _ _ r _ => exact r
  | take p _ _ _ _ ih =>
    intro q hq
    by_cases e : q = p
    · rw [e, set_same]
    · rw [set_other _ _ e]
      exact ih q hq

theorem good_home {y : V → Bool} {g : Fin c → Bool} (h : ∀ p, y (plug p) = false → g p = true) :
    Good gate plug y (home g) := by
  intro p n e
  have := home_low p n e
  unfold home at e
  split at e
  · cases e
  · rename_i no
    cases e
    refine ⟨by omega, fun _ => ?_, fun e => by cases e⟩
    cases c : y (plug p) with
    | true => rfl
    | false => exact absurd (h p c) no

/-- **From the rules to the box.** -/
theorem hand_play (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    (calm : ∀ y, R y → ∀ p, y (plug p) = false → y (gate p) = false)
    (refl : ∀ x, law x x) {x : V → Bool} {f : H → Bool} {w : Fin F.length → Bool × Bool}
    (seated : Seated F (join x f) w) {e : Fin c → Bool}
    (start : ∀ p, x (plug p) = false → e p = true) {y : V → Bool} {g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) :
    ∀ f' u, Seated F (join y f') u →
      (prizeBox code N F c).Play law (seat (join x f) w (home e)) k (seat (join y f') u (home g)) := by
  have legal : ∀ {y f u}, Seated F (join y f) u → R y := fun e =>
    (same.positions _).mpr ⟨_, seated_meets e⟩
  have find : ∀ {y}, R y → ∃ f u, Seated F (join y f) u := fun e =>
    let ⟨f, hf⟩ := (same.positions _).mp e
    ⟨f, meets_seated h.small hf⟩
  induction p with
  | stay =>
    intro f' u hu
    refine ((lift_move h same calm refl home_low seated (good_home start) (.stay ?_)
      ((same.solutions 0 x f x f' (seated_meets seated) (seated_meets hu)).mpr
        (.stay (legal hu)))).1 rfl).2 u hu
    exact (fits_seat h (s := join x f) (fun p n e => Nat.le_succ_of_le (home_low p n e))
      (calm _ (legal seated))).mpr ⟨seated, good_home start⟩
  | @turn k y z g before move ok lawful plugs ih =>
    intro f' u hu
    have ry := before.legal (legal seated)
    obtain ⟨f₁, u₁, h₁⟩ := find ry
    exact (lift_move h same calm refl home_low h₁ (good_home (before.plugged start)) (ih f₁ u₁ h₁)
      ((same.solutions 1 y f₁ z f' (seated_meets h₁) (seated_meets hu)).mpr
        (.move (.stay ry) move ok))).2 rfl lawful (good_home plugs) u hu
  | @take k y g p before isOpen out here ih =>
    intro f' u hu
    have good := good_home (gate := gate) (before.plugged start)
    have cy := calm y (legal hu)
    have at_ : home g p = some 0 := by simp [home, here]
    have one := pull h refl (s := join y f') hu cy home_low good at_ isOpen out (ih f' u hu)
    have low : ∀ q m, set (home g) p (some (0 + 1)) q = some m → m ≤ 1 := by
      intro q m hm
      by_cases e : q = p
      · rw [e, set_same] at hm
        cases hm
        omega
      · rw [set_other _ _ e] at hm
        exact home_low q m hm
    rw [settle_low low] at one
    have good' : Good gate plug y (set (home g) p (some (0 + 1))) := by
      intro q m hm
      have := low q m hm
      refine ⟨by omega, fun _ => ?_, fun m1 => ?_⟩
      · by_cases e : q = p
        · exact e ▸ out
        · rw [set_other _ _ e] at hm
          exact (good q m hm).2.1 this
      · by_cases e : q = p
        · exact e ▸ isOpen
        · rw [set_other _ _ e] at hm
          exact (good q m hm).2.2 m1
    have two := pull h refl (s := join y f') hu cy low good' (set_same _ _ _) isOpen out one
    have last : settle (set (set (home g) p (some (0 + 1))) p (some (0 + 1 + 1))) =
        home (set g p true) := by
      funext q
      unfold settle
      by_cases e : q = p
      · subst e
        simp [set_same, home]
      · rw [set_other _ _ e, set_other _ _ e]
        have : home (set g p true) q = home g q := by
          unfold home
          rw [set_other _ _ e]
        rw [this]
        exact if_neg fun e => absurd (home_low q 2 e) (by omega)
    rw [last] at two
    exact two

end back
--END
end FreeThePrize
