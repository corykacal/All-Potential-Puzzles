-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace FlexiblePart

open Motion

/-! ### Counting -/

/-- Different things need different places. -/
theorem room_for {a b : Nat} (f : Fin a → Fin b) (inj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨i, j, l, le, e⟩ := two_share (List.range b)
    (fun i => if h : i < a then (f ⟨i, h⟩).val else 0) (by
      intro i le
      rw [List.length_range] at le
      show (if h : i < a then (f ⟨i, h⟩).val else 0) ∈ _
      rw [dif_pos (by omega), List.mem_range]
      exact (f _).isLt)
  rw [List.length_range] at le
  have e : (if h : i < a then (f ⟨i, h⟩).val else 0) =
    if h : j < a then (f ⟨j, h⟩).val else 0 := e
  rw [dif_pos (show i < a by omega), dif_pos (show j < a by omega)] at e
  have := congrArg Fin.val (inj _ _ (Fin.ext e))
  simp only at this
  omega

/-- The places of `m` parts with `q` places each have `q ^ m` numbers. -/
theorem numbers (q : Nat) : ∀ m, ∃ f : (Fin m → Fin q) → Fin (q ^ m), ∀ x y, f x = f y → x = y
  | 0 => ⟨fun _ => ⟨0, Nat.one_pos⟩, fun _ _ _ => funext fun i => i.elim0⟩
  | m + 1 => by
    obtain ⟨f, inj⟩ := numbers q m
    refine ⟨fun x => ⟨(f fun i => x i.succ).val * q + (x 0).val, ?_⟩, fun x y e => ?_⟩
    · have a := (f fun i => x i.succ).isLt
      have b := (x 0).isLt
      have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt a)
      rw [Nat.succ_mul] at this
      rw [Nat.pow_succ]; omega
    · have e := congrArg Fin.val e
      simp only at e
      have qpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
      rw [Nat.mul_comm _ q, Nat.mul_comm _ q] at e
      have e1 := congrArg (fun z => z % q) e
      have e2 := congrArg (fun z => z / q) e
      simp only at e1 e2
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (x 0).isLt,
        Nat.mod_eq_of_lt (y 0).isLt] at e1
      rw [Nat.mul_add_div qpos, Nat.mul_add_div qpos,
        Nat.div_eq_of_lt (x 0).isLt, Nat.div_eq_of_lt (y 0).isLt] at e2
      have t := inj _ _ (Fin.ext (by simpa using e2))
      funext i
      match i with
      | ⟨0, _⟩ => exact Fin.ext e1
      | ⟨j + 1, h⟩ => exact congrFun t ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Every number below `r ^ k` names a row of `k` things out of `r`. -/
theorem rows (r : Nat) : ∀ k, ∃ f : Fin (r ^ k) → Fin k → Fin r, ∀ x y, f x = f y → x = y
  | 0 => ⟨fun _ i => i.elim0, fun x y _ => Fin.ext (by
      have := x.isLt; have := y.isLt; simp only [Nat.pow_zero] at *; omega)⟩
  | k + 1 => by
    obtain ⟨f, inj⟩ := rows r k
    have pos : Fin (r ^ (k + 1)) → 0 < r := fun x => by
      rcases Nat.eq_zero_or_pos r with e | e
      · subst e
        have := x.isLt
        have z : 0 ^ (k + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_zero]
        omega
      · exact e
    refine ⟨fun x i => if h : i.val = 0 then ⟨x.val % r, Nat.mod_lt _ (pos x)⟩ else
      f ⟨x.val / r, Nat.div_lt_of_lt_mul (by
        exact Nat.lt_of_lt_of_eq x.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩
        ⟨i.val - 1, by omega⟩,
      fun x y e => ?_⟩
    have a := congrFun e ⟨0, by omega⟩
    simp only [dite_true, Fin.mk.injEq] at a
    have b := inj _ _ (funext fun i => by
      have := congrFun e ⟨i.val + 1, by omega⟩
      simpa using this)
    have b := congrArg Fin.val b
    simp only at b
    apply Fin.ext
    rw [← Nat.div_add_mod x.val r, ← Nat.div_add_mod y.val r, a, b]

/-- The same as a number. A strip with `b` bends at each site that plays the rule `Share w` has `b`
at least `w * w`. -/
theorem square_least {w b : Nat} {S : Strip 2 (Fin w × Fin w) (Fin b)}
    (h : S.Plays (fun _ _ => True) (Share w)) : w * w ≤ b := by
  obtain ⟨f, inj⟩ := square_needed h
  have pos : Fin (w * w) → 0 < w := fun x => by
    rcases Nat.eq_zero_or_pos w with e | e
    · subst e; exact absurd x.isLt (by omega)
    · exact e
  refine room_for (fun x : Fin (w * w) => f (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩,
    ⟨x.val % w, Nat.mod_lt _ (pos x)⟩)) fun x y e => ?_
  have e := inj _ _ e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  apply Fin.ext
  rw [← Nat.div_add_mod x.val w, ← Nat.div_add_mod y.val w, e.1, e.2]

/-! ### Which families of rules a strip can follow -/

section pasts

variable {n : Nat} {A : Type}

/-- The setting `p` before the cut `i` and the setting `q` after it. -/
def front (i : Nat) (p q : Fin n → A) : Fin n → A := fun j => if j.val < i then p j else q j

/-- At the cut `i` the plates before it have the same effect in `p` and in `p'`. Whatever comes
after the cut, both are legal or none of them is. -/
def SamePast (L : (Fin n → A) → Prop) (i : Nat) (p p' : Fin n → A) : Prop :=
  ∀ q, L (front i p q) ↔ L (front i p' q)

/-- At every cut there are at most `k` kinds of pasts. -/
def FewPasts (L : (Fin n → A) → Prop) (k : Nat) : Prop :=
  ∀ i, i < n + 1 → ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' → SamePast L i p p'

/-- A strip with `w` bends leaves at most `2 ^ w` kinds of pasts. -/
theorem few_pasts {w : Nat} {S : Strip n A (Fin w)} {L : (Fin n → A) → Prop} (h : S.Shows L) :
    FewPasts L (2 ^ w) := by
  intro i le
  let Reach : (Fin n → A) → Fin w → Prop := fun p v => ∃ s : Fin (n + 1) → Fin w, S.first (s 0) ∧
    (∀ j : Fin n, j.val < i → S.gate j (s j.castSucc) (p j) (s j.succ)) ∧ s ⟨i, le⟩ = v
  obtain ⟨num, inj⟩ := numbers 2 w
  let bits : (Fin n → A) → Fin w → Fin 2 := fun p v =>
    open Classical in if Reach p v then 1 else 0
  have half : ∀ p p' q, (∀ v, Reach p v → Reach p' v) → L (front i p q) → L (front i p' q) := by
    intro p p' q sub l
    obtain ⟨s, x⟩ := (h _).2 l
    obtain ⟨t, f, g, e⟩ := sub (s ⟨i, le⟩) ⟨s, x.first, fun j lt => by
      have := x.gate j
      rwa [show front i p q j = p j from if_pos lt] at this, rfl⟩
    refine (h _).1 ⟨fun j => if j.val < i then t j else s j, ?_, fun j => ?_, ?_⟩
    · show S.first (if 0 < i then _ else _)
      split
      · exact f
      · exact x.first
    · have y := x.gate j
      show S.gate j (if j.val < i then _ else _) (if j.val < i then _ else _)
        (if j.val + 1 < i then _ else _)
      by_cases lt : j.val < i
      · rw [if_pos lt, if_pos lt]
        have z := g j lt
        split
        · exact z
        · have : j.succ = ⟨i, le⟩ := Fin.ext (by rw [Fin.val_succ]; simp only; omega)
          rw [this] at z ⊢
          rw [← e]; exact z
      · rw [if_neg lt, if_neg lt, if_neg (by omega)]
        rwa [show front i p q j = q j from if_neg lt] at y
    · show S.last (if n < i then _ else _)
      rw [if_neg (by omega)]
      exact x.last
  refine ⟨fun p => num (bits p), fun p p' e q => ?_⟩
  have e := inj _ _ e
  have same : ∀ v, Reach p v ↔ Reach p' v := by
    intro v
    have e := congrFun e v
    simp only [bits] at e
    by_cases a : Reach p v <;> by_cases b : Reach p' v <;> simp_all
  exact ⟨half _ _ _ fun v => (same v).1, half _ _ _ fun v => (same v).2⟩

/-- With at most `k` kinds of pasts a strip with `k` bends shows the rule. Its bend remembers the
kind of the past. -/
theorem pasts_enough {k : Nat} {L : (Fin n → A) → Prop} (h : FewPasts L k) :
    ∃ S : Strip n A (Fin k), S.Shows L := by
  have h : ∀ i : Fin (n + 1), ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' →
      SamePast L i.val p p' := fun i => h i.val i.isLt
  let f : Fin (n + 1) → (Fin n → A) → Fin k := fun i => (h i).choose
  have hf : ∀ i p p', f i p = f i p' → SamePast L i.val p p' := fun i => (h i).choose_spec
  refine ⟨⟨fun c => ∃ p, f 0 p = c, fun i c a c' => ∃ p, f i.castSucc p = c ∧ p i = a ∧
    f i.succ p = c', fun c => ∃ p, f (Fin.last n) p = c ∧ L p⟩, fun p => ⟨?_, fun l => ?_⟩⟩
  · intro ⟨s, x⟩
    have inv : ∀ i (lt : i < n + 1) q, f ⟨i, lt⟩ q = s ⟨i, lt⟩ → SamePast L i q p := by
      intro i
      induction i with
      | zero =>
        intro _ q _ r
        have : front 0 q r = front 0 p r := by funext j; simp [front]
        rw [this]
      | succ i ih =>
        intro lt q e r
        obtain ⟨p', a, b, c⟩ := x.gate ⟨i, by omega⟩
        have one := ih (by omega) p' a
        have two := hf ⟨i + 1, lt⟩ q p' (e.trans c.symm) r
        refine two.trans ?_
        have move : ∀ u : Fin n → A, u ⟨i, by omega⟩ = p ⟨i, by omega⟩ →
            front (i + 1) u r = front i u (put r ⟨i, by omega⟩ (p ⟨i, by omega⟩)) := by
          intro u eu
          funext j
          simp only [front, put]
          by_cases z : j = ⟨i, by omega⟩
          · subst z; simp [eu]
          · have : j.val ≠ i := fun y => z (Fin.ext y)
            rw [if_neg z]
            by_cases y : j.val < i
            · rw [if_pos y, if_pos (by omega)]
            · rw [if_neg y, if_neg (by omega)]
        show L (front (i + 1) p' r) ↔ L (front (i + 1) p r)
        rw [move p' b, move p rfl]
        exact one _
    obtain ⟨q, e, l⟩ := x.last
    have all : ∀ u r : Fin n → A, front n u r = u := fun u r => funext fun j => if_pos j.isLt
    have := (inv n (Nat.lt_succ_self n) q e p).1 (by rw [all]; exact l)
    rwa [all] at this
  · exact ⟨fun i => f i p, ⟨p, rfl⟩, fun i => ⟨p, rfl, rfl, rfl⟩, p, rfl, l⟩

/-- **Which rules can a strip play?** Take a list of rules, each with its own number of plates.
There is one number of bends that lets strips play all of them exactly when there is one number that
bounds the kinds of pasts in all of them. -/
theorem playable {I : Type} (size_ : I → Nat) (L : ∀ i, (Fin (size_ i) → A) → Prop)
    (near : A → A → Prop) :
    (∃ w, ∀ i, ∃ S : Strip (size_ i) A (Fin w × Fin w), S.Plays near (L i)) ↔
      ∃ k, ∀ i, FewPasts (L i) k := by
  constructor
  · intro ⟨w, h⟩
    refine ⟨2 ^ (w * w), fun i => ?_⟩
    obtain ⟨S, h⟩ := h i
    obtain ⟨num, unnum⟩ : ∃ num : Fin w × Fin w → Fin (w * w), ∃ back : Fin (w * w) → Fin w × Fin w,
        ∀ c, back (num c) = c := by
      refine ⟨fun c => ⟨c.1.val * w + c.2.val, ?_⟩, fun x => ?_, fun c => ?_⟩
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c.1.isLt)
        rw [Nat.succ_mul] at this
        have := c.2.isLt; omega
      · have pos : 0 < w := by
          rcases Nat.eq_zero_or_pos w with e | e
          · exact absurd x.isLt (by rw [e]; omega)
          · exact e
        exact (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩, ⟨x.val % w, Nat.mod_lt _ pos⟩)
      · have pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
        have a : (c.1.val * w + c.2.val) / w = c.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt c.2.isLt]; rfl
        have b : (c.1.val * w + c.2.val) % w = c.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]
        exact Prod.ext (Fin.ext a) (Fin.ext b)
    obtain ⟨back, inv⟩ := unnum
    let T : Strip (size_ i) A (Fin (w * w)) := ⟨fun c => S.first (back c),
      fun j c a d => S.gate j (back c) a (back d), fun c => S.last (back c)⟩
    refine few_pasts (S := T) fun p => Iff.trans ?_ (h.shows p)
    constructor
    · intro ⟨s, x⟩
      exact ⟨fun j => back (s j), x.first, x.gate, x.last⟩
    · intro ⟨s, x⟩
      refine ⟨fun j => num (s j), ?_, fun j => ?_, ?_⟩
      · show S.first (back (num _)); rw [inv]; exact x.first
      · show S.gate j (back (num _)) _ (back (num _)); rw [inv, inv]; exact x.gate j
      · show S.last (back (num _)); rw [inv]; exact x.last
  · intro ⟨k, h⟩
    exact ⟨k, fun i => let ⟨_, s⟩ := pasts_enough (h i); ⟨_, square_plays near s⟩⟩

end pasts

/-! ### The general law for hidden parts -/

section law

variable {P : Type}

theorem Twins.refl (M : Mech P) (s : M.State) : Twins M s s :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    rfl⟩

theorem Twins.symm {M : Mech P} {s t : M.State} : Twins M s t → Twins M t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem Twins.trans {M : Mech P} {s t u : M.State} : Twins M s t → Twins M t u → Twins M s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', t, r, r'⟩

/-- If plays without a visible change lead from one state to the other and back, they are twins. -/
theorem twins_of_still {M : Mech P} {s t : M.State} (a : M.Play s 0 t) (b : M.Play t 0 s) :
    Twins M s t := by
  refine ⟨fun x y => M.Play x 0 y ∧ M.Play y 0 x, ⟨fun r => r.1.same rfl, ?_, ?_⟩, a, b⟩
  · intro x y k z r p
    have := r.2.trans p
    rw [Nat.zero_add] at this
    exact ⟨z, this, .stay, .stay⟩
  · intro x y k z r p
    have := r.1.trans p
    rw [Nat.zero_add] at this
    exact ⟨z, this, .stay, .stay⟩

/-- **The fewest hidden parts.** Let `M` have `u` states that look the same and of which no two are
twins. Let `N` do exactly the same as `M`, and let its state be given by what is seen and the places
of `m` hidden parts with at most `q` places each. Then `u` is at most `q ^ m`. -/
theorem hidden_price {M N : Mech P} (alike : Alike M N) {u m q : Nat} (f : Fin u → M.State)
    (look : ∀ i j, M.look (f i) = M.look (f j)) (apart : ∀ i j, Twins M (f i) (f j) → i = j)
    (hidden : N.State → Fin m → Fin q)
    (all : ∀ s t, N.look s = N.look t → hidden s = hidden t → s = t) : u ≤ q ^ m := by
  obtain ⟨rel, h, l, _⟩ := alike
  obtain ⟨num, inj⟩ := numbers q m
  refine room_for (fun i => num (hidden (l (f i)).choose)) fun i j e => apart i j ?_
  have a := (l (f i)).choose_spec
  have b := (l (f j)).choose_spec
  have e := all _ _ (((h.look a).trans (look i j)).trans (h.look b).symm) (inj _ _ e)
  rw [← e] at b
  exact ⟨_, h.trans h.symm, _, a, b⟩

/-- All twins of a state put together. -/
def merged (M : Mech P) : Mech P where
  State := Quot (Twins M)
  step x y := ∃ s t, Quot.mk _ s = x ∧ Quot.mk _ t = y ∧ M.step s t
  look := Quot.lift M.look fun _ _ ⟨_, h, r⟩ => (h.look r).symm

theorem merged_twins {M : Mech P} {s t : M.State}
    (e : Quot.mk (Twins M) s = Quot.mk (Twins M) t) : Twins M s t := by
  have h := congrArg (Quot.lift (fun x => Twins M s x) fun a b ab =>
    propext ⟨fun h => Twins.trans h ab, fun h => Twins.trans h (Twins.symm ab)⟩) e
  exact cast h (Twins.refl M s)

theorem merged_match (M : Mech P) :
    Match M (merged M) fun s x => Quot.mk _ s = x := by
  refine Match.of_steps (fun r => by rw [← r]; rfl) ?_ ?_
  · intro s x s' r h
    subst r
    obtain ⟨k, p, e⟩ := Mech.Play.one (M := merged M) (a := Quot.mk _ s) (b := Quot.mk _ s')
      ⟨s, s', rfl, rfl, h⟩
    refine ⟨k, _, p, rfl, fun z => ?_, fun z => ?_⟩
    · rcases e with e | e
      · exact e.1
      · exact absurd z e.2
    · rcases e with e | e
      · exact absurd e.2 z
      · exact e.1
  · intro s x y r ⟨a, b, ea, eb, h⟩
    subst r
    obtain ⟨rel, w, r⟩ := merged_twins ea
    obtain ⟨k, p, e⟩ := Mech.Play.one h
    obtain ⟨t, p', r'⟩ := w.forth r p
    have la : M.look a = M.look s := (w.look r).symm
    have lb : (merged M).look y = M.look b := by rw [← eb]; rfl
    refine ⟨k, t, p', ?_, fun z => ?_, fun z => ?_⟩
    · rw [← eb]; exact (Quot.sound ⟨rel, w, r'⟩).symm
    · have z : (merged M).look y = M.look s := z
      rcases e with e | e
      · exact e.1
      · exact absurd (by rw [← lb, z, la]) e.2
    · have z : (merged M).look y ≠ M.look s := z
      rcases e with e | e
      · exact absurd (by rw [lb, e.2, la]) z
      · exact e.1

theorem merged_alike (M : Mech P) : Alike M (merged M) :=
  ⟨_, merged_match M, fun s => ⟨_, rfl⟩, fun x => Quot.inductionOn x fun s => ⟨s, rfl⟩⟩

/-- In the merged mechanism only equal states are twins. -/
theorem merged_apart {M : Mech P} (x y : (merged M).State) : Twins (merged M) x y → x = y := by
  refine Quot.inductionOn x fun s => Quot.inductionOn y fun t => ?_
  rintro ⟨rel, h, r⟩
  have m := merged_match M
  exact Quot.sound ⟨_, (m.trans h).trans m.symm, _, ⟨_, rfl, r⟩, rfl⟩

/-- The same list without repetitions. -/
theorem no_repeats {α : Type} : ∀ l : List α, ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l → a ∈ l'
  | [] => ⟨[], List.nodup_nil, fun _ h => h⟩
  | a :: l => by
    obtain ⟨l', n, h⟩ := no_repeats l
    by_cases m : a ∈ l'
    · exact ⟨l', n, fun b hb => by
        rcases List.mem_cons.1 hb with e | e
        · rw [e]; exact m
        · exact h b e⟩
    · exact ⟨a :: l', List.nodup_cons.2 ⟨m, n⟩, fun b hb => by
        rcases List.mem_cons.1 hb with e | e
        · rw [e]; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (h b e)⟩

/-- **The fewest states.** A mechanism that plays like a finite one has a finite double without
twins, and nothing that does the same has fewer states. So the least number of states is the number
of kinds of states that some play can tell apart. -/
theorem fewest_states {M : Mech P} (small : M.Small) :
    ∃ (F : Mech P) (l : List F.State), Alike M F ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧
      (∀ x y, Twins F x y → x = y) ∧
      ∀ (G : Mech P) (g : List G.State), Alike M G → (∀ x, x ∈ g) → l.length ≤ g.length := by
  obtain ⟨N, ⟨fin⟩, alike⟩ := small
  obtain ⟨l, n, h⟩ := no_repeats (fin.all.map fun s => (Quot.mk (Twins N) s))
  have full : ∀ x : (merged N).State, x ∈ l := fun x => Quot.inductionOn x fun s =>
    h _ (List.mem_map.2 ⟨s, fin.complete s, rfl⟩)
  refine ⟨merged N, l, alike.trans (merged_alike N), n, full, merged_apart, ?_⟩
  intro G g a whole
  obtain ⟨rel, w, left, _⟩ := (alike.trans (merged_alike N)).symm.trans a
  apply Nat.le_of_not_lt
  intro lt
  have pos : 0 < l.length := by omega
  let at_ : Nat → (merged N).State := fun i => if h : i < l.length then l[i] else l[0]
  obtain ⟨i, j, ij, le, e⟩ := two_share g (fun i => (left (at_ i)).choose) fun _ _ => whole _
  have e : (left (at_ i)).choose = (left (at_ j)).choose := e
  have a := (left (at_ i)).choose_spec
  have b := (left (at_ j)).choose_spec
  rw [← e] at b
  have same := merged_apart _ _ ⟨_, w.trans w.symm, _, a, b⟩
  have hi : at_ i = l[i]'(by omega) := dif_pos _
  have hj : at_ j = l[j]'(by omega) := dif_pos _
  rw [hi, hj] at same
  exact List.pairwise_iff_getElem.1 n i j (by omega) (by omega) ij same

end law

/-! ### A strip is a finite mechanism -/

/-- All rows of `n` members. -/
theorem list_rows {α : Type} (l : List α) (h : ∀ a, a ∈ l) :
    ∀ n, ∃ r : List (Fin n → α), ∀ f, f ∈ r
  | 0 => ⟨[fun i => i.elim0], fun f => List.mem_singleton.2 (funext fun i => i.elim0)⟩
  | n + 1 => by
    obtain ⟨r, g⟩ := list_rows l h n
    refine ⟨l.bind fun a => r.map fun f => fun i : Fin (n + 1) =>
      if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩, fun f => ?_⟩
    refine List.mem_bind.2 ⟨f 0, h _, List.mem_map.2 ⟨fun i => f i.succ, g _, ?_⟩⟩
    funext i
    split
    · rename_i z; exact congrArg f (Fin.ext z.symm)
    · rename_i z; exact congrArg f (Fin.ext (by simp; omega))

/-- **One strip adds no puzzle.** With finitely many places and bends the strip and the plates play
like a finite mechanism, and with `fair` every step can be taken back. So loose solid blocks without
a latch can do the same. -/
theorem Strip.small {n : Nat} {A W : Type} (near : A → A → Prop) {L : (Fin n → A) → Prop}
    (S : Strip n A W) (sound : ∀ p, S.Accepts p → L p) (la : List A) (ha : ∀ a, a ∈ la)
    (lw : List W) (hw : ∀ v, v ∈ lw) : (S.mech near L sound).Small := by
  obtain ⟨r, hr⟩ := list_rows la ha n
  obtain ⟨t, ht⟩ := list_rows lw hw (n + 1)
  let keep : (Fin n → A) × (Fin (n + 1) → W) → Option (S.mech near L sound).State := fun x =>
    open Classical in if h : S.Fits x.1 x.2 then some ⟨x, h⟩ else none
  refine ⟨S.mech near L sound, ⟨⟨(r.bind fun p => t.map fun s => (p, s)).filterMap keep, ?_⟩⟩,
    Alike.refl _⟩
  intro ⟨⟨p, s⟩, x⟩
  refine List.mem_filterMap.2 ⟨(p, s), ?_, dif_pos x⟩
  exact List.mem_bind.2 ⟨p, hr p, List.mem_map.2 ⟨s, ht s, rfl⟩⟩

/-! ### One strip against many rigid parts -/

/-- The plate number `c` of group `g`, when `k` groups of `r` plates stand in one row. -/
def cell {k r : Nat} (g : Fin k) (c : Fin r) : Fin (k * r) :=
  ⟨g.val * r + c.val, by
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
    rw [Nat.succ_mul] at this
    have := c.isLt; omega⟩

/-- In every group at least one plate is on. -/
def Groups (k r : Nat) (p : Fin (k * r) → Bool) : Prop :=
  ∀ g : Fin k, ∃ c : Fin r, p (cell g c) = true

/-- Its strip. The bend 1 means that a plate of the present group is on. -/
def groupStrip (k r : Nat) : Strip (k * r) Bool (Fin 2) where
  first b := b = 0
  gate i b a b' := if (i.val + 1) % r = 0 then (b = 1 ∨ a = true) ∧ b' = 0
    else (b' = 1 ↔ (b = 1 ∨ a = true))
  last _ := True

/-- Where a plate stands in its group. -/
theorem place {r c : Nat} (g : Nat) (h : c < r) : (g * r + c) % r = c ∧ (g * r + c) / r = g := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem in_row {k r : Nat} (g : Fin k) : g.val * r + r ≤ k * r := by
  have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
  rwa [Nat.succ_mul] at this

theorem groups_shows {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).Shows (Groups k r) := by
  intro p
  constructor
  · intro ⟨s, x⟩ g
    have top := in_row (r := r) g
    have start : s ⟨g.val * r, by omega⟩ = 0 := by
      by_cases z : g.val * r = 0
      · have : (⟨g.val * r, by omega⟩ : Fin (k * r + 1)) = 0 := Fin.ext z
        rw [this]; exact x.first
      · have q := x.gate ⟨g.val * r - 1, by omega⟩
        have e : g.val * r - 1 + 1 = g.val * r := by omega
        simp only [groupStrip, e, Nat.mul_mod_left, if_true, Fin.succ_mk] at q
        exact q.2
    have inv : ∀ c (h : c < r), s ⟨g.val * r + c, by omega⟩ = 1 →
        ∃ d : Fin r, p (cell g d) = true := by
      intro c
      induction c with
      | zero => intro _ h; rw [show s ⟨g.val * r + 0, _⟩ = 0 from start] at h; cases h
      | succ c ih =>
        intro h o
        have q := x.gate ⟨g.val * r + c, by omega⟩
        have e : ¬ (g.val * r + c + 1) % r = 0 := by rw [Nat.add_assoc, (place _ h).1]; omega
        simp only [groupStrip, if_neg e, Fin.succ_mk, Fin.castSucc_mk] at q
        rcases q.1 o with q | q
        · exact ih (by omega) q
        · exact ⟨⟨c, by omega⟩, q⟩
    have q := x.gate ⟨g.val * r + (r - 1), by omega⟩
    have e : (g.val * r + (r - 1) + 1) % r = 0 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel rpos, ← Nat.succ_mul, Nat.mul_mod_left]
    simp only [groupStrip, if_pos e, Fin.castSucc_mk] at q
    rcases q.1 with q | q
    · exact inv _ (by omega) q
    · exact ⟨⟨r - 1, by omega⟩, q⟩
  · intro l
    let on : Nat → Prop := fun i => ∃ h : i < k * r, p ⟨i, h⟩ = true
    let seen : Nat → Prop := fun j => ∃ c, c < j % r ∧ on (j / r * r + c)
    refine ⟨fun j => open Classical in if seen j.val then 1 else 0, ?_, fun i => ?_, trivial⟩
    · show (if seen 0 then (1 : Fin 2) else 0) = 0
      refine if_neg ?_
      intro ⟨c, h, _⟩
      rw [Nat.zero_mod] at h; omega
    · have bit : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 1 ↔ seen j := by
        intro j; split <;> simp_all
      have bit0 : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 0 ↔ ¬ seen j := by
        intro j; split <;> simp_all
      have c := Nat.mod_lt i.val rpos
      have d := Nat.div_add_mod i.val r
      rw [Nat.mul_comm] at d
      have gk : i.val / r < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm _ _))
      have on_i : on (i.val / r * r + i.val % r) ↔ p i = true := by
        rw [d]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
      show if (i.val + 1) % r = 0 then (_ = 1 ∨ _) ∧ _ = 0 else (_ = 1 ↔ (_ = 1 ∨ _))
      simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [bit, bit, bit0]
      by_cases last : i.val % r + 1 = r
      · have e : (i.val + 1) % r = 0 := by
          rw [← d, Nat.add_assoc, last, ← Nat.succ_mul, Nat.mul_mod_left]
        rw [if_pos e]
        refine ⟨?_, fun ⟨c, h, _⟩ => by rw [e] at h; omega⟩
        obtain ⟨c, h⟩ := l ⟨i.val / r, gk⟩
        have h : on (i.val / r * r + c.val) := ⟨_, h⟩
        by_cases z : c.val = i.val % r
        · rw [z] at h; exact .inr (on_i.1 h)
        · exact .inl ⟨c.val, by omega, h⟩
      · have t := place (i.val / r) (show i.val % r + 1 < r by omega)
        rw [← Nat.add_assoc, d] at t
        rw [if_neg (by omega)]
        show (∃ c, c < (i.val + 1) % r ∧ on ((i.val + 1) / r * r + c)) ↔ _
        rw [t.1, t.2]
        constructor
        · intro ⟨c, h, o⟩
          by_cases z : c = i.val % r
          · rw [z] at o; exact .inr (on_i.1 o)
          · exact .inl ⟨c, by omega, o⟩
        · rintro (⟨c, h, o⟩ | h)
          · exact ⟨c, by omega, o⟩
          · exact ⟨_, Nat.lt_succ_self _, on_i.2 h⟩

/-- **One strip for all groups.** A strip with four bends at each site plays this rule, however many
groups there are. -/
theorem groups_plays {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).square.Plays (fun _ _ => True) (Groups k r) :=
  square_plays _ (groups_shows k rpos)

/-- Visible plates with two places and `m` hidden rigid parts with `q` places each. Rigid parts only
keep each other out of a place, so a position is legal when every two parts get along. -/
structure Rigid (n m q : Nat) where
  seen : Fin n → Fin n → Bool → Bool → Prop
  mixed : Fin n → Fin m → Bool → Fin q → Prop
  hidden : Fin m → Fin m → Fin q → Fin q → Prop

structure Rigid.Fits {n m q : Nat} (R : Rigid n m q) (p : Fin n → Bool) (h : Fin m → Fin q) :
    Prop where
  seen : ∀ i j, R.seen i j (p i) (p j)
  mixed : ∀ i j, R.mixed i j (p i) (h j)
  hidden : ∀ i j, R.hidden i j (h i) (h j)

def Rigid.Shows {n m q : Nat} (R : Rigid n m q) (L : (Fin n → Bool) → Prop) : Prop :=
  ∀ p, (∃ h, R.Fits p h) ↔ L p

open Classical in
/-- The setting with just one plate on in each group. -/
noncomputable def single {k r : Nat} (f : Fin k → Fin r) (i : Fin (k * r)) : Bool :=
  decide (∃ g, i = cell g (f g))

theorem single_cell {k r : Nat} (f : Fin k → Fin r) (g : Fin k) (c : Fin r) :
    single f (cell g c) = true ↔ f g = c := by
  simp only [single, decide_eq_true_eq]
  constructor
  · intro ⟨g', e⟩
    have e := congrArg Fin.val e
    have e : g.val * r + c.val = g'.val * r + (f g').val := e
    have a := place g.val c.isLt
    have b := place g'.val (f g').isLt
    rw [e] at a
    have : g = g' := Fin.ext (a.2.symm.trans b.2)
    subst this
    exact Fin.ext (b.1.symm.trans a.1)
  · intro e; exact ⟨g, by rw [e]⟩

theorem single_legal {k r : Nat} (f : Fin k → Fin r) : Groups k r (single f) :=
  fun g => ⟨f g, (single_cell f g _).2 rfl⟩

/-- Three settings that go with the same hidden position can be joined by majority vote. -/
theorem vote {n m q : Nat} {R : Rigid n m q} {a b c : Fin n → Bool} {h : Fin m → Fin q}
    (x : R.Fits a h) (y : R.Fits b h) (z : R.Fits c h) :
    R.Fits (fun i => (a i && b i) || (a i && c i) || (b i && c i)) h := by
  refine ⟨fun i j => ?_, fun i j => ?_, x.hidden⟩
  · have x := x.seen i j
    have y := y.seen i j
    have z := z.seen i j
    show R.seen i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;> cases a j <;> cases b j <;> cases c j <;>
      intro x y z <;> first | exact x | exact y | exact z
  · have x := x.mixed i j
    have y := y.mixed i j
    have z := z.mixed i j
    show R.mixed i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;>
      intro x y z <;> first | exact x | exact y | exact z

/-- **Rigid parts pay for every group.** If `m` hidden rigid parts with `q` places each enforce "at
least one of `r`" in each of `k` groups, then `r ^ k` is at most `2 ^ k * q ^ m`. So `m` is at least
`k` times the logarithm of `r / 2` to the base `q`. The plates may also touch each other. -/
theorem rigid_price {k r m q : Nat} {R : Rigid (k * r) m q} (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ 2 ^ k * q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f =>
    (shows_ _).2 (single_legal f)
  let H : (Fin k → Fin r) → Fin m → Fin q := fun f => (pick f).choose
  have fits : ∀ f, R.Fits (single f) (H f) := fun f => (pick f).choose_spec
  have most : ∀ a b c g, H a = H b → H a = H c → a g ≠ b g → a g ≠ c g → b g = c g := by
    intro a b c g ab ac n1 n2
    apply Classical.byContradiction
    intro n3
    obtain ⟨d, v⟩ := (shows_ _).1 ⟨_, vote (fits a) (ab ▸ fits b) (ac ▸ fits c)⟩ g
    simp only [Bool.or_eq_true, Bool.and_eq_true, single_cell] at v
    rcases v with (⟨u, v⟩ | ⟨u, v⟩) | ⟨u, v⟩
    · exact n1 (u.trans v.symm)
    · exact n2 (u.trans v.symm)
    · exact n3 (u.trans v.symm)
  have again : ∃ rep : (Fin k → Fin r) → Fin k → Fin r,
      (∀ f, H (rep f) = H f) ∧ ∀ f g, H f = H g → rep f = rep g := by
    have ex : ∀ f, ∃ g, H g = H f := fun f => ⟨f, rfl⟩
    refine ⟨fun f => (ex f).choose, fun f => (ex f).choose_spec, fun f g e => ?_⟩
    have : ∀ h h' (x : ∃ g, H g = h) (y : ∃ g, H g = h'), h = h' → x.choose = y.choose := by
      intro h h' x y e; subst e; rfl
    exact this _ _ _ _ e
  obtain ⟨rep, r1, r2⟩ := again
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨two, i2⟩ := numbers 2 k
  obtain ⟨row, i3⟩ := rows r k
  let bits : (Fin k → Fin r) → Fin k → Fin 2 := fun f g => if f g = rep f g then 0 else 1
  have inj : ∀ a b, H a = H b → bits a = bits b → a = b := by
    intro a b h e
    funext g
    have e := congrFun e g
    have t := r2 _ _ h
    simp only [bits, ← t] at e
    by_cases x : a g = rep a g
    · rw [if_pos x] at e
      by_cases y : b g = rep a g
      · rw [x, y]
      · rw [if_neg y] at e; cases e
    · rw [if_neg x] at e
      by_cases y : b g = rep a g
      · rw [if_pos y] at e; cases e
      · exact most (rep a) a b g (r1 a) ((r1 a).trans h) (fun z => x z.symm) fun z => y z.symm
  refine room_for (fun i => ⟨(two (bits (row i))).val * q ^ m + (num (H (row i))).val, ?_⟩) ?_
  · have a := Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt (two (bits (row i))).isLt)
    rw [Nat.succ_mul] at a
    have := (num (H (row i))).isLt
    omega
  · intro x y e
    have e := congrArg Fin.val e
    simp only at e
    have a := place (two (bits (row x))).val (num (H (row x))).isLt
    have b := place (two (bits (row y))).val (num (H (row y))).isLt
    rw [e] at a
    exact i3 _ _ (inj _ _ (i1 _ _ (Fin.ext (a.1.symm.trans b.1)))
      (i2 _ _ (Fin.ext (a.2.symm.trans b.2))))

/-- **One hidden part for each group, if the plates don't touch each other.** Then `r ^ k` is at
most `q ^ m`. With as many places as plates in a group (`q = r`) the strip replaces `k` parts. -/
theorem rigid_price_apart {k r m q : Nat} {R : Rigid (k * r) m q}
    (free : ∀ i j, i ≠ j → ∀ a b, R.seen i j a b) (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f =>
    (shows_ _).2 (single_legal f)
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨row, i3⟩ := rows r k
  refine room_for (fun i => num (pick (row i)).choose) fun x y e => i3 _ _ ?_
  have e := i1 _ _ e
  have a := (pick (row x)).choose_spec
  have b := (pick (row y)).choose_spec
  rw [← e] at b
  funext g
  apply Classical.byContradiction
  intro ne
  -- Take a plate off as soon as one of the two settings has it off.
  have part : ∀ i, (single (row x) i && single (row y) i) = single (row x) i ∨
      (single (row x) i && single (row y) i) = single (row y) i := by
    intro i; cases single (row x) i <;> cases single (row y) i <;> simp
  obtain ⟨d, v⟩ := (shows_ fun i => single (row x) i && single (row y) i).1
    ⟨_, fun i j => by
      by_cases z : i = j
      · subst z
        show R.seen i i _ _
        rcases part i with w | w <;> rw [w]
        · exact a.seen i i
        · exact b.seen i i
      · exact free i j z _ _, fun i j => by
      show R.mixed i j _ _
      rcases part i with w | w <;> rw [w]
      · exact a.mixed i j
      · exact b.mixed i j, a.hidden⟩ g
  simp only [Bool.and_eq_true, single_cell] at v
  exact ne (v.1.trans v.2.symm)

end FlexiblePart

#print axioms FlexiblePart.square_plays
#print axioms FlexiblePart.square_needed
#print axioms FlexiblePart.square_least
#print axioms FlexiblePart.playable
#print axioms FlexiblePart.Strip.small
#print axioms FlexiblePart.Strip.fair
#print axioms FlexiblePart.hidden_price
#print axioms FlexiblePart.fewest_states
#print axioms FlexiblePart.groups_plays
#print axioms FlexiblePart.rigid_price
#print axioms FlexiblePart.rigid_price_apart
