-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Unfinished. Two parts of one draft: PaperStripsBend.lean, then PaperStripsCount.lean. They continue
proofs/PaperLayers.lean (prepend Motion.lean and PaperLayers.lean). The joined file has not been
accepted by Lean. The last finished run stopped at arithmetic steps (`omega`) in the first part,
about bends and heights, and a later run did not end. Read every statement here as a draft.
-/


namespace PaperLayers

open Motion (Listed)

/-- Says whether crease `i` is a valley, seen from the upper face of square 0. The paper is turned
over at every crease, so going up means valley and mountain in turn. -/
def valley (d : Nat → Bool) (i : Nat) : Bool := d i == decide (i % 2 = 0)

theorem bend_count {h : Nat → Int} {d : Nat → Bool} : ∀ c,
    (∀ i, i < c → (d i = true ↔ h i < h (i + 1))) →
    bend h c = (downs (valley d) c : Int) - ups (valley d) c
  | 0, _ => rfl
  | c + 1, hd => by
    have ih := bend_count c fun i hi => hd i (by omega)
    have t := hd c (by omega)
    simp only [bend, ih, ups, downs, valley, sd, sg]
    by_cases lt : h c < h (c + 1)
    · rw [if_pos lt, t.2 lt]
      by_cases p : c % 2 = 0 <;> simp [p] <;> omega
    · have e : d c = false := by
        cases e : d c
        · rfl
        · exact absurd (t.1 e) lt
      rw [if_neg lt, e]
      by_cases p : c % 2 = 0 <;> simp [p] <;> omega

theorem count_all (l : Nat → Bool) (c : Nat) : ups l c + downs l c = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [ups, downs]; cases l c <;> simp <;> omega

/-- The directions that are left when creases `i` and `i + 1` are taken out. -/
def drop2 (d : Nat → Bool) (i m : Nat) : Bool := if m < i then d m else d (m + 2)

theorem drop_count {d : Nat → Bool} {i : Nat} (ne : valley d i ≠ valley d (i + 1)) :
    ∀ k, ups (valley d) (i + k + 2) = ups (valley (drop2 d i)) (i + k) + 1 ∧
      downs (valley d) (i + k + 2) = downs (valley (drop2 d i)) (i + k) + 1
  | 0 => by
    have same : ∀ m, m ≤ i → ups (valley (drop2 d i)) m = ups (valley d) m ∧
        downs (valley (drop2 d i)) m = downs (valley d) m := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨rfl, rfl⟩
      | succ m ih =>
        intro hm
        have ih := ih (by omega)
        have : valley (drop2 d i) m = valley d m := by
          simp only [valley, drop2]
          rw [if_pos (by omega)]
        simp only [ups, downs, this, ih.1, ih.2, and_self]
    have := same i (Nat.le_refl i)
    simp only [Nat.add_zero, ups, downs, this.1, this.2]
    revert ne
    cases valley d i <;> cases valley d (i + 1) <;> simp
  | k + 1 => by
    have ih := drop_count ne k
    have : valley (drop2 d i) (i + k) = valley d (i + k + 2) := by
      simp only [valley, drop2]
      rw [if_neg (by omega), show (i + k + 2) % 2 = (i + k) % 2 by omega]
    rw [show i + (k + 1) + 2 = (i + k + 2) + 1 by omega, show i + (k + 1) = (i + k) + 1 by omega]
    have u1 : ∀ (l : Nat → Bool) n, ups l (n + 1) = ups l n + if l n then 1 else 0 := fun _ _ => rfl
    have u2 : ∀ (l : Nat → Bool) n, downs l (n + 1) = downs l n + if l n then 0 else 1 :=
      fun _ _ => rfl
    rw [u1, u1, u2, u2, ih.1, ih.2, this]
    omega

/-- Balanced directions always fold. -/
theorem balanced_flat : ∀ (n c : Nat), c ≤ n → ∀ d : Nat → Bool,
    ups (valley d) c ≤ downs (valley d) c + 1 → downs (valley d) c ≤ ups (valley d) c + 1 →
    ∃ h, Flat c h ∧ ∀ i, i < c → (d i = true ↔ h i < h (i + 1))
  | n, 0, _, d, _, _ => ⟨fun _ => 0, ⟨fun _ _ _ _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ => by omega, fun _ _ => by omega⟩, fun _ _ => by omega⟩
  | n, 1, _, d, _, _ => by
    refine ⟨fun i => if d 0 then (i : Int) else -(i : Int), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j _ _ _
      dsimp only
      split <;> omega
    · intro i j _ _ _; omega
    · intro i _ _; omega
    · intro i _ _; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      cases d 0 <;> simp
  | 0, c + 2, hn, _, _, _ => by omega
  | n + 1, c + 2, hn, d, h1, h2 => by
    -- two creases next to each other fold in different ways
    have pair : ∃ i, i + 1 < c + 2 ∧ valley d i ≠ valley d (i + 1) := by
      refine Classical.byContradiction fun no => ?_
      have same : ∀ i, i < c + 2 → valley d i = valley d 0 := by
        intro i
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          exact Classical.byContradiction fun ne => no ⟨i, hi, fun e => ne e.symm⟩
      have all := count_all (valley d) (c + 2)
      have none : ∀ m, m ≤ c + 2 → ups (valley d) m = (if valley d 0 then m else 0) := by
        intro m
        induction m with
        | zero => intro _; simp [ups]
        | succ m ih =>
          intro hm
          simp only [ups, ih (by omega), same m (by omega)]
          split <;> rfl
      have := none (c + 2) (Nat.le_refl _)
      split at this <;> omega
    obtain ⟨i, hi, ne⟩ := pair
    have cnt := drop_count ne (c - i)
    rw [show i + (c - i) = c by omega] at cnt
    obtain ⟨h, f, hd⟩ := balanced_flat n c (by omega) (drop2 d i) (by omega) (by omega)
    -- the two creases go the same way up or down
    have both : d (i + 1) = d i := by
      revert ne
      simp only [valley]
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · rw [p, show (i + 1) % 2 = 1 by omega]
        cases d i <;> cases d (i + 1) <;> simp
      · rw [p, show (i + 1) % 2 = 0 by omega]
        cases d i <;> cases d (i + 1) <;> simp
    have hu : (if d i then (1 : Int) else -1) = 1 ∨ (if d i then (1 : Int) else -1) = -1 := by
      cases d i <;> simp
    refine ⟨grow h i (if d i then 1 else -1), grow_flat f (by omega) hu, fun m hm => ?_⟩
    by_cases m1 : m = i
    · subst m1
      unfold grow
      rw [if_pos (Nat.le_refl _), if_neg (by omega), if_pos rfl]
      cases d m <;> simp <;> omega
    · by_cases m2 : m = i + 1
      · subst m2
        rw [both]
        unfold grow
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
        simp only [show i + 1 + 1 - 2 = i by omega]
        cases d i <;> simp <;> omega
      · by_cases lt : m < i
        · have := hd m (by omega)
          simp only [drop2, if_pos lt] at this
          rw [this]
          unfold grow
          rw [if_pos (by omega), if_pos (by omega)]
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          have := hd k (by omega)
          simp only [drop2, if_neg (show ¬ k < i by omega)] at this
          rw [this]
          have ap := f.apart k (k + 1) (by omega) (by omega) (by omega)
          unfold grow
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (show ¬ k + 2 + 1 = i + 2 by omega), show k + 2 - 2 = k by omega,
            show k + 2 + 1 - 2 = k + 1 by omega]
          split
          · cases d i <;> simp <;> omega
          · omega

/-- **A strip with two long ends counts.** Between the long ends lie equal short squares. Some fold
directions are possible exactly when the numbers of mountains and valleys are as equal as they can
be. They are equal for an even number of creases and differ by one for an odd number. -/
theorem balanced (c : Nat) (d : Nat → Bool) :
    (∃ s : (strip c true).State,
      ∀ i (h : i < c), d i = true ↔ s.Below (sq i (by omega)) (sq (i + 1) h)) ↔
    ups (valley d) c ≤ downs (valley d) c + 1 ∧ downs (valley d) c ≤ ups (valley d) c + 1 := by
  constructor
  · intro ⟨s, hd⟩
    obtain ⟨h, f, same⟩ := flat_of_state s
    have b := bend_count (h := h) (d := d) c fun i hi => by
      rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]
    cases c with
    | zero => exact ⟨by simp [ups, downs], by simp [ups, downs]⟩
    | succ c =>
      rw [bend_eq f] at b
      unfold sg at b
      split at b
      · split at b <;> omega
      · omega
  · intro ⟨h1, h2⟩
    obtain ⟨h, f, hd⟩ := balanced_flat c c (Nat.le_refl c) d h1 h2
    obtain ⟨s, same⟩ := state_of_flat f
    refine ⟨s, fun i hi => ?_⟩
    rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]

/-! ### What the strip saves -/

theorem ups_le {y : Nat → Bool} : ∀ (n : Nat) (l : List Nat),
    (∀ i, i < n → y i = true → i ∈ l) → ups y n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    simp only [ups]
    cases e : y n
    · have := ups_le n l fun i hi => h i (by omega)
      simpa using this
    · have m := h n (by omega) e
      have := ups_le n (l.erase n) fun i hi hy =>
        (List.mem_erase_of_ne (by omega)).2 (h i (by omega) hy)
      rw [List.length_erase_of_mem m] at this
      have := List.length_pos_of_mem m
      simp
      omega

theorem ups_off {y z : Nat → Bool} {i : Nat} (yi : y i = true) (zi : z i = false)
    (same : ∀ j, j ≠ i → z j = y j) :
    ∀ n, ups y n = ups z n + if i < n then 1 else 0
  | 0 => by simp [ups]
  | n + 1 => by
    have ih := ups_off yi zi same n
    simp only [ups, ih]
    by_cases e : n = i
    · subst e
      simp [yi, zi]
    · rw [same n e]
      have : i < n + 1 ↔ i < n := by omega
      simp only [this]
      omega

/-- Too many pieces are on. Some that are not named can be turned off. -/
theorem lower {m : Nat} (l : List Nat) (short : l.length ≤ m) : ∀ (k : Nat) (y : Nat → Bool),
    ups y (2 * m) = m + k → ∃ z, ups z (2 * m) = m ∧ ∀ i ∈ l, z i = y i
  | 0, y, h => ⟨y, h, fun _ _ => rfl⟩
  | k + 1, y, h => by
    have : ∃ i, i < 2 * m ∧ y i = true ∧ i ∉ l := by
      refine Classical.byContradiction fun no => ?_
      have := ups_le (y := y) (2 * m) l fun i hi hy =>
        Classical.byContradiction fun nm => no ⟨i, hi, hy, nm⟩
      omega
    obtain ⟨i, hi, hy, nm⟩ := this
    let w : Nat → Bool := fun j => if j = i then false else y j
    have cnt := ups_off (z := w) hy (by simp [w]) (fun j hj => by simp [w, hj]) (2 * m)
    rw [if_pos hi] at cnt
    obtain ⟨z, hz, same⟩ := lower l short k w (by omega)
    refine ⟨z, hz, fun j hj => ?_⟩
    have : j ≠ i := fun e => nm (e ▸ hj)
    rw [same j hj]
    simp [w, this]

/-- **Short rules can't count.** Take `2 m` pieces and only rules about at most `m` of them. If
every setting with exactly half of the pieces on obeys the rules, then every setting does. So the
rule of a strip with `2 m` creases is not any list of shorter rules, unless pieces are hidden. -/
theorem few_say_nothing {m : Nat} (G : Rule Nat → Prop) (short : ∀ c, G c → c.length ≤ m)
    (half : ∀ y, ups y (2 * m) = m → ∀ c, G c → Holds c y) : ∀ y c, G c → Holds c y := by
  intro y c hc
  have len : (c.map Prod.fst).length ≤ m := by rw [List.length_map]; exact short c hc
  have use : ∀ z, ups z (2 * m) = m → (∀ i ∈ c.map Prod.fst, z i = y i) → Holds c y := by
    intro z hz same
    obtain ⟨l, ml, e⟩ := half z hz c hc
    exact ⟨l, ml, by rw [← same l.1 (List.mem_map.2 ⟨l, ml, rfl⟩)]; exact e⟩
  by_cases many : m ≤ ups y (2 * m)
  · obtain ⟨z, hz, same⟩ := lower _ len (ups y (2 * m) - m) y (by omega)
    exact use z hz same
  · have turned : ∀ (y : Nat → Bool) n, ups (flip y) n = downs y n := by
      intro y n
      induction n with
      | zero => rfl
      | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
    have all := count_all y (2 * m)
    obtain ⟨z, hz, same⟩ := lower _ len (downs y (2 * m) - m) (flip y) (by rw [turned]; omega)
    refine use (flip z) ?_ fun i hi => ?_
    · have := count_all z (2 * m)
      rw [turned]
      omega
    · simp only [flip, same i hi, Bool.not_not]

/-- With rules on `m + 1` of the `2 m` pieces it can be said. Not all of them are on and not all of
them are off. -/
theorem half_iff {m : Nat} (y : Nat → Bool) : ups y (2 * m) = m ↔
    (∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < 2 * m) → l.length = m + 1 →
      (∃ i ∈ l, y i = false) ∧ ∃ i ∈ l, y i = true) := by
  have le : ∀ (y : Nat → Bool) (n : Nat), ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, i < n ∧ y i = true) ∧
      l.length = ups y n := by
    intro y n
    induction n with
    | zero => exact ⟨[], .nil, fun _ h => absurd h (List.not_mem_nil _), rfl⟩
    | succ n ih =>
      obtain ⟨l, nd, hl, len⟩ := ih
      cases e : y n
      · exact ⟨l, nd, fun i hi => ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩, by simp [ups, e, len]⟩
      · refine ⟨n :: l, List.nodup_cons.2 ⟨fun h => by have := (hl n h).1; omega, nd⟩,
          fun i hi => ?_, by simp [ups, e, len]⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨by omega, e⟩
        · exact ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩
  have ge : ∀ (n : Nat) (y : Nat → Bool) (l : List Nat), l.Nodup →
      (∀ i ∈ l, i < n ∧ y i = true) → l.length ≤ ups y n := by
    intro n
    induction n with
    | zero =>
      intro y l _ h
      cases l with
      | nil => exact Nat.zero_le _
      | cons a l => have := (h a (List.mem_cons_self _ _)).1; omega
    | succ n ih =>
      intro y l nd h
      by_cases m : n ∈ l
      · have := ih y (l.erase n) (nd.erase n) fun i hi => by
          have hi' := List.mem_of_mem_erase hi
          have ne : i ≠ n := fun e => by rw [e] at hi; exact nd.not_mem_erase hi
          exact ⟨by have := (h i hi').1; omega, (h i hi').2⟩
        rw [List.length_erase_of_mem m] at this
        simp only [ups, (h n m).2, if_true]
        omega
      · have := ih y l nd fun i hi => ⟨by
          have := (h i hi).1
          have ne : i ≠ n := fun e => m (e ▸ hi)
          omega, (h i hi).2⟩
        simp only [ups]
        omega
  have turned : ∀ n, ups (flip y) n = downs y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
  have all := count_all y (2 * m)
  constructor
  · intro h l nd hl len
    constructor
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) y l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · exact absurd ⟨i, hi, e⟩ no
        · rfl⟩
      omega
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) (flip y) l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · simp [flip, e]
        · exact absurd ⟨i, hi, e⟩ no⟩
      rw [turned] at this
      omega
  · intro h
    have cut : ∀ z : Nat → Bool, m < ups z (2 * m) → ∃ l : List Nat, l.Nodup ∧
        (∀ i ∈ l, i < 2 * m ∧ z i = true) ∧ l.length = m + 1 := by
      intro z hz
      obtain ⟨l, nd, hl, len⟩ := le z (2 * m)
      exact ⟨l.take (m + 1), nd.sublist (List.take_sublist _ _),
        fun i hi => hl i (List.mem_of_mem_take hi), by rw [List.length_take]; omega⟩
    refine Classical.byContradiction fun ne => ?_
    by_cases more : m < ups y (2 * m)
    · obtain ⟨l, nd, hl, len⟩ := cut y more
      obtain ⟨⟨i, hi, e⟩, _⟩ := h l nd (fun i hi => (hl i hi).1) len
      rw [(hl i hi).2] at e
      exact Bool.noConfusion e
    · obtain ⟨l, nd, hl, len⟩ := cut (flip y) (by rw [turned]; omega)
      obtain ⟨_, i, hi, e⟩ := h l nd (fun i hi => (hl i hi).1) len
      have := (hl i hi).2
      simp [flip, e] at this

/-! ### Folding adds nothing to sliding parts -/

/-- The orders of all pairs of faces. -/
noncomputable def Sheets.State.order {S : Sheets} (s : S.State) : S.Face × S.Face → Bool := fun q =>
  @decide (s.Below q.1 q.2) (Classical.propDecidable _)

theorem every_function {A : Type} : ∀ l : List A, ∃ L : List (A → Bool), ∀ f : A → Bool,
    ∃ g ∈ L, ∀ a ∈ l, g a = f a
  | [] => ⟨[fun _ => true], fun _ => ⟨_, List.mem_singleton.2 rfl, fun _ h =>
      absurd h (List.not_mem_nil _)⟩⟩
  | b :: l => by
    obtain ⟨L, hL⟩ := every_function l
    let set : Bool → (A → Bool) → A → Bool := fun v g a =>
      if @decide (a = b) (Classical.propDecidable _) then v else g a
    refine ⟨L.map (set true) ++ L.map (set false), fun f => ?_⟩
    obtain ⟨g, mg, hg⟩ := hL f
    refine ⟨set (f b) g, ?_, fun a ha => ?_⟩
    · cases f b
      · exact List.mem_append_right _ (List.mem_map.2 ⟨g, mg, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨g, mg, rfl⟩)
    · by_cases e : a = b
      · simp [set, e]
      · rcases List.mem_cons.1 ha with h | h
        · exact absurd h e
        · simp [set, e, hg a h]

/-- **Folding plays like a finite mechanism.** Take finitely many faces, and let any moves between
flat folded states be possible, as long as they and what the player sees depend on the layer orders
only. Then this mechanism plays like one with finitely many states. -/
theorem folding_small {P : Type} (S : Sheets) (fin : Nonempty (Listed S.Face))
    (move : (S.Face × S.Face → Bool) → (S.Face × S.Face → Bool) → Prop)
    (look : (S.Face × S.Face → Bool) → P) :
    Motion.Mech.Small ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩ := by
  obtain ⟨⟨F, hF⟩⟩ := fin
  let pairs := F.bind fun a => F.map fun b => (a, b)
  have hp : ∀ q : S.Face × S.Face, q ∈ pairs := fun q =>
    List.mem_bind.2 ⟨q.1, hF _, List.mem_map.2 ⟨q.2, hF _, rfl⟩⟩
  obtain ⟨L, hL⟩ := every_function pairs
  have full : ∀ f, f ∈ L := fun f => by
    obtain ⟨g, mg, e⟩ := hL f
    have : g = f := funext fun q => e q (hp q)
    exact this ▸ mg
  let T := { x : S.Face × S.Face → Bool // ∃ s : S.State, s.order = x }
  let pick : (S.Face × S.Face → Bool) → List T := fun x =>
    @dite _ (∃ s : S.State, s.order = x) (Classical.propDecidable _) (fun h => [⟨x, h⟩]) fun _ => []
  refine ⟨⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩, ⟨⟨L.bind pick, fun x => ?_⟩⟩,
    fun s x => s.order = x.1, Motion.Match.of_steps (fun r => by show look _ = look _; rw [r]) ?_ ?_,
    fun s => ⟨⟨s.order, s, rfl⟩, rfl⟩, fun x => x.2⟩
  · refine List.mem_bind.2 ⟨x.1, full _, ?_⟩
    simp only [pick]
    rw [dif_pos x.2]
    exact List.mem_singleton.2 rfl
  · intro s x s' r step
    let y : T := ⟨s'.order, s', rfl⟩
    have st : move x.1 y.1 := by rw [← r]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩) st
    refine ⟨k, y, p, rfl, fun e => ?_, fun e => ?_⟩
    · have e : look y.1 = look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look y.1 ≠ look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1
  · intro s x y r step
    obtain ⟨s', hs⟩ := y.2
    have st : move s.order s'.order := by rw [r, hs]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩) st
    refine ⟨k, s', p, hs, fun e => ?_, fun e => ?_⟩
    · have e : look s'.order = look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look s'.order ≠ look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1

end PaperLayers
