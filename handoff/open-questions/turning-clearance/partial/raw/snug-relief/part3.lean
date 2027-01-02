-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Motion -/

/-- A whole step, as in GridMotion.lean. A group of parts in `M` slides by one cube along one axis,
and the other parts stand still. -/
def Step {P : Type} (M : P → Prop) (g h : P → Cell) : Prop :=
  ∃ (S : P → Prop) (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of whole steps. Nothing may touch before, between and after the steps. -/
inductive Walk {P : Type} (shape : P → Solid) (M : P → Prop) (g : P → Cell) :
    Nat → (P → Cell) → Prop
  | stay : Clear shape g → Walk shape M g 0 g
  | step {n h k} : Walk shape M g n h → Step M h k → Clear shape k → Walk shape M g (n + 1) k

/-- One part slides by one cube. -/
def Slide {P : Type} (M : P → Prop) (g h : P → Cell) : Prop :=
  ∃ (p : P) (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ M p ∧ h p x = g p x + e ∧
    ∀ q y, (q = p → y ≠ x) → h q y = g q y

/-- A walk in which one part moves at a time. -/
inductive Slides {P : Type} (shape : P → Solid) (M : P → Prop) (g : P → Cell) :
    Nat → (P → Cell) → Prop
  | stay : Clear shape g → Slides shape M g 0 g
  | step {n h k} : Slides shape M g n h → Slide M h k → Clear shape k →
      Slides shape M g (n + 1) k

/-- The frame stands still. Every plate may move in any direction. -/
def Loose (p : Part B) : Prop := p ≠ .frame

/-- A legal position of the puzzle. -/
def Legal (a : Stops B) : Prop := InRange a ∧ Allowed a

/-- One plate goes to the next stop, forward or back. -/
def Move (a b : Stops B) : Prop :=
  ∃ F i, (b F i = a F i + 1 ∨ b F i = a F i + -1) ∧ ∀ G j, (G = F → j ≠ i) → b G j = a G j

/-- A play of the puzzle with pairwise tables. -/
inductive Play (a : Stops B) : Nat → Stops B → Prop
  | stay : Legal a → Play a 0 a
  | move {k b c} : Play a k b → Move b c → Legal c → Play a (k + 1) c

theorem shelf_plate {F : Axis} {i : Fin B.m} {u v w : Int} (h : B.shelf i u v w) :
    B.plate F i u v w := by
  rcases Classical.em (∃ k : Fin B.m, u = B.e + band k ∧ w = -2 - band i) with ⟨k, e⟩ | no
  · obtain ⟨_, _, _, _, _, _⟩ := h
    exact .inr ⟨k, e.1, by omega, by omega, e.2⟩
  · exact .inl (.inl ⟨h, fun k e => no ⟨k, e⟩⟩)

/-- The slit lets its plate slide along, but not to a side, up or down. -/
theorem slit_holds {g : Part B → Cell} {F : Axis} {i : Fin B.m} {a d l : Int} (a0 : 0 ≤ a)
    (an : a < B.n) (fix : g .frame = fun _ => 0) (hu : g (.plate F i) F = a)
    (hv : g (.plate F i) (next F) = d) (hw : g (.plate F i) (next (next F)) = l)
    (off : (d = 1 ∨ d = -1) ∧ l = 0 ∨ d = 0 ∧ (l = 1 ∨ l = -1)) : ¬ Clear B.solid g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  have key : ∀ v w : Int, B.shelf i (B.X - a) (v - d) (w - l) → B.wall B.X v w →
      ¬ Clear B.solid g := by
    intro v w hp hq free
    refine (clear_iff.1 free) (.plate F i) .frame (fun e => nomatch e) (spot F B.X v w) ?_ ?_
    · show B.plate F i (spot F B.X v w F - g (.plate F i) F)
        (spot F B.X v w (next F) - g (.plate F i) (next F))
        (spot F B.X v w (next (next F)) - g (.plate F i) (next (next F)))
      rw [hu, hv, hw, spot_u, spot_v, spot_w]
      exact shelf_plate hp
    · rw [fix]
      refine ⟨F, ?_⟩
      show B.wall (spot F B.X v w F - 0) (spot F B.X v w (next F) - 0)
        (spot F B.X v w (next (next F)) - 0)
      rw [spot_u, spot_v, spot_w, Int.sub_zero, Int.sub_zero, Int.sub_zero]
      exact hq
  have other : ∀ j : Fin B.m, j = i ∨ band i + B.W ≤ band j ∨ band j + B.W ≤ band i := fun j =>
    (Classical.em (j = i)).imp id fun ne => (band_apart ne).symm
  rcases off with ⟨e | e, e'⟩ | ⟨e', e | e⟩ <;> subst e e'
  · refine key (B.e + band i + B.n + 1) (-1 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> omega
  · refine key 2 (-1 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> omega
  · refine key 3 (0 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> try omega
    rcases other j with e | e
    · subst e; omega
    · omega
  · refine key 3 (-3 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> try omega
    rcases other j with e | e
    · subst e; omega
    · omega

open Classical in
/-- The stops after a group of plates of the family `F` has moved by `e`. -/
noncomputable def after (a : Stops B) (S : Part B → Prop) (F : Axis) (e : Int) : Stops B :=
  fun G i => if G = F ∧ S (.plate G i) then a G i + e else a G i

/-- Whatever group of plates slides by one cube in whatever direction, only plates of one family
move, each to its next stop, and the new position is legal again. -/
theorem step_seat {a : Stops B} (r : InRange a) {h : Part B → Cell} (st : Step Loose (seat a) h)
    (free : Clear B.solid h) : ∃ (F : Axis) (a' : Stops B), h = seat a' ∧ Legal a' ∧
      (∀ G, G ≠ F → a' G = a G) ∧
      ((∀ i, a' F i = a F i ∨ a' F i = a F i + 1) ∨ (∀ i, a' F i = a F i ∨ a' F i = a F i + -1)) := by
  obtain ⟨S, x, e, he, _, mov, go, rest⟩ := st
  have fix : h .frame = fun _ => 0 := funext fun y => rest .frame y fun s => (mov _ s rfl).elim
  have along : ∀ F i, S (.plate F i) → x = F := by
    intro F i s
    have hx := go _ s
    have hr := fun y (ne : y ≠ x) => rest (.plate F i) y fun _ => ne
    rcases every F x with c | c | c
    · exact c
    · subst c
      refine (slit_holds (F := F) (d := e) (l := 0) (r F i).1 (r F i).2 fix (i := i) ?_ ?_ ?_
        (.inl ⟨he, rfl⟩) free).elim
      · rw [hr F (next_ne F).symm]; exact shift_u _ _ _
      · rw [hx, show seat a (.plate F i) (next F) = 0 from shift_v _ _ _, Int.zero_add]
      · rw [hr _ (next_ne (next F))]; exact shift_w _ _ _
    · subst c
      refine (slit_holds (F := F) (d := 0) (l := e) (r F i).1 (r F i).2 fix (i := i) ?_ ?_ ?_
        (.inr ⟨rfl, he⟩) free).elim
      · rw [hr F (next_next_ne F).symm]; exact shift_u _ _ _
      · rw [hr _ (next_ne (next F)).symm]; exact shift_v _ _ _
      · rw [hx, show seat a (.plate F i) (next (next F)) = 0 from shift_w _ _ _, Int.zero_add]
  have same : h = seat (after a S x e) := by
    funext p y
    cases p with
    | frame => exact congrFun fix y
    | plate F i =>
      by_cases s : S (.plate F i)
      · have c := along F i s
        subst c
        have up : after a S x e x i = a x i + e := if_pos ⟨rfl, s⟩
        by_cases c : y = x
        · subst c
          rw [go _ s]
          show shift y (a y i) 0 y + e = shift y (after a S y e y i) 0 y
          rw [shift_u, shift_u, up]
        · rw [rest _ y fun _ => c]
          show shift x (a x i) 0 y = shift x (after a S x e x i) 0 y
          unfold shift
          rw [if_neg c, if_neg c]
      · rw [rest _ y fun s' => (s s').elim]
        have up : after a S x e F i = a F i := if_neg fun c => s c.2
        show shift F (a F i) 0 y = shift F (after a S x e F i) 0 y
        rw [up]
  have off : ∀ G, G ≠ x → after a S x e G = a G := fun G ne =>
    funext fun i => if_neg fun c => ne c.1
  have on : ∀ i, after a S x e x i = a x i ∨ after a S x e x i = a x i + e := fun i => by
    by_cases s : S (.plate x i)
    · exact .inr (if_pos ⟨rfl, s⟩)
    · exact .inl (if_neg fun c => s c.2)
  have range : InRange (after a S x e) := by
    intro F i
    by_cases c : F = x
    · subst c
      have := r F i
      have step := on i
      have partner : after a S F e (next F) i = a (next F) i := congrFun (off _ (next_ne F)) i
      refine Classical.byContradiction fun out => ?_
      refine closed_hits (s := after a S F e F i) (by omega) (by omega) (r (next F) i).1
        (r (next F) i).2 (i := i) (j := i) (F := F) (B := B) ?_ rfl ?_ (same ▸ free)
      · rcases (by omega : after a S F e F i < 0 ∨ 0 ≤ after a S F e F i) with l | l
        · exact .inl l
        · exact .inr (.inl (by omega))
      · show shift (next F) (after a S F e (next F) i) 0 = _
        rw [partner]
    · rw [off F c]
      exact r F i
  refine ⟨x, after a S x e, same, ⟨range, (fits_iff range).1 (same ▸ free)⟩, off, ?_⟩
  rcases he with c | c <;> subst c
  · exact .inl on
  · exact .inr on

theorem Play.finish {a b : Stops B} {k : Nat} (p : Play a k b) : Legal b := by
  cases p with
  | stay h => exact h
  | move _ _ h => exact h

theorem Play.trans {a b c : Stops B} {k l : Nat} (p : Play a k b) (q : Play b l c) :
    Play a (k + l) c := by
  induction q with
  | stay => exact p
  | move _ m h ih => exact .move ih m h

/-- Plates of one family that move together can also go one after the other. -/
theorem one_by_one {a b : Stops B} {F : Axis} {e : Int} (he : e = 1 ∨ e = -1) (ha : Legal a)
    (hb : Legal b) (off : ∀ G, G ≠ F → b G = a G) (on : ∀ i, b F i = a F i ∨ b F i = a F i + e) :
    ∃ k, Play a k b := by
  let mix : Nat → Stops B := fun t G i => if G = F ∧ i.val < t then b G i else a G i
  have mixed : ∀ t G i, mix t G i = a G i ∨ mix t G i = b G i := by
    intro t G i
    by_cases c : G = F ∧ i.val < t
    · exact .inr (if_pos c)
    · exact .inl (if_neg c)
  have far : ∀ t G, G ≠ F → mix t G = a G := fun t G ne => funext fun i => if_neg fun c => ne c.1
  have legal : ∀ t, Legal (mix t) := by
    intro t
    constructor
    · intro G i
      rcases mixed t G i with c | c <;> rw [c]
      · exact ha.1 G i
      · exact hb.1 G i
    · intro G i j
      by_cases c : G = F
      · subst c
        rw [far t _ (next_ne G)]
        rcases mixed t G i with c | c <;> rw [c]
        · exact ha.2 G i j
        · rw [← off _ (next_ne G)]
          exact hb.2 G i j
      · rw [far t G c]
        rcases mixed t (next G) j with d | d <;> rw [d]
        · exact ha.2 G i j
        · rw [← off G c]
          exact hb.2 G i j
  have step : ∀ t, ∃ k, Play a k (mix t) := by
    intro t
    induction t with
    | zero =>
      have : mix 0 = a := funext fun G => funext fun i => if_neg fun c => absurd c.2 (Nat.not_lt_zero _)
      exact ⟨0, by rw [this]; exact .stay ha⟩
    | succ t ih =>
      obtain ⟨k, p⟩ := ih
      by_cases same : mix (t + 1) = mix t
      · exact ⟨k, by rw [same]; exact p⟩
      · by_cases lt : t < B.m
        · refine ⟨k + 1, .move p ⟨F, ⟨t, lt⟩, ?_, ?_⟩ (legal _)⟩
          · have l : mix (t + 1) F ⟨t, lt⟩ = b F ⟨t, lt⟩ := if_pos ⟨rfl, Nat.lt_succ_self t⟩
            have l' : mix t F ⟨t, lt⟩ = a F ⟨t, lt⟩ := if_neg fun c => absurd c.2 (Nat.lt_irrefl t)
            rw [l, l']
            rcases on ⟨t, lt⟩ with c | c
            · refine (same (funext fun G => funext fun i => ?_)).elim
              by_cases d : G = F ∧ i.val = t
              · obtain ⟨d, d'⟩ := d
                subst d
                have : i = ⟨t, lt⟩ := Fin.ext d'
                subst this
                rw [l, l', c]
              · show (if _ then _ else _) = (if _ then _ else _)
                by_cases q : G = F ∧ i.val < t
                · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
                · rw [if_neg (fun w => q ⟨w.1, by have := w.2; have : i.val ≠ t := fun z => d ⟨w.1, z⟩; omega⟩),
                    if_neg q]
            · rcases he with z | z <;> subst z
              · exact .inl c
              · exact .inr c
          · intro G j ne
            show (if _ then _ else _) = (if _ then _ else _)
            by_cases q : G = F ∧ j.val < t
            · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
            · rw [if_neg (fun w => q ⟨w.1, by
                have := w.2
                have : j.val ≠ t := fun z => ne w.1 (Fin.ext z)
                omega⟩), if_neg q]
        · refine (same (funext fun G => funext fun i => ?_)).elim
          show (if _ then _ else _) = (if _ then _ else _)
          have := i.isLt
          by_cases q : G = F ∧ i.val < t
          · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
          · rw [if_neg (fun w => q ⟨w.1, by omega⟩), if_neg q]
  obtain ⟨k, p⟩ := step B.m
  have : mix B.m = b := funext fun G => by
    by_cases c : G = F
    · subst c
      exact funext fun i => if_pos ⟨rfl, i.isLt⟩
    · rw [far _ G c, off G c]
  exact ⟨k, this ▸ p⟩

theorem seat_inj {a b : Stops B} (h : seat a = seat b) : a = b := by
  funext F i
  have := congrFun (congrFun h (.plate F i)) F
  simpa only [seat, shift_u] using this

theorem move_slide {a b : Stops B} (m : Move a b) : Slide Loose (seat a) (seat b) := by
  obtain ⟨F, i, st, rest⟩ := m
  have other : ∀ q y, (q = .plate F i → y ≠ F) → seat b q y = seat a q y := by
    intro q y ne
    cases q with
    | frame => rfl
    | plate G j =>
      by_cases c : G = F ∧ j = i
      · obtain ⟨rfl, rfl⟩ := c
        have ne := ne rfl
        show shift _ _ 0 y = shift _ _ 0 y
        unfold shift
        rw [if_neg ne, if_neg ne]
      · show shift G (b G j) 0 y = shift G (a G j) 0 y
        rw [rest G j fun e e' => c ⟨e, e'⟩]
  refine ⟨.plate F i, F, b F i - a F i, by omega, (fun e => nomatch e), ?_, other⟩
  show shift F (b F i) 0 F = shift F (a F i) 0 F + _
  rw [shift_u, shift_u]
  omega

theorem slide_step {P : Type} {M : P → Prop} {g h : P → Cell} (s : Slide M g h) : Step M g h := by
  obtain ⟨p, x, e, he, hp, go, rest⟩ := s
  exact ⟨(· = p), x, e, he, ⟨p, rfl⟩, fun q c => c ▸ hp, fun q c => c ▸ go, rest⟩

theorem slide_move {a b : Stops B} (s : Slide Loose (seat a) (seat b)) : Move a b := by
  obtain ⟨p, x, e, he, hp, go, rest⟩ := s
  cases p with
  | frame => exact (hp rfl).elim
  | plate F i =>
    have c : x = F := Classical.byContradiction fun c => by
      have : shift F (b F i) 0 x = shift F (a F i) 0 x + e := go
      unfold shift at this
      rw [if_neg c, if_neg c] at this
      split at this <;> omega
    subst c
    have up : b x i = a x i + e := by
      have : shift x (b x i) 0 x = shift x (a x i) 0 x + e := go
      rwa [shift_u, shift_u] at this
    refine ⟨x, i, by omega, fun G j ne => ?_⟩
    have := rest (.plate G j) G fun c => by
      obtain ⟨e, e'⟩ := Part.plate.inj c
      exact (ne e e').elim
    simpa only [seat, shift_u] using this

/-- **Slides are moves.** From a legal position the parts reach an arrangement by exactly `k`
slides of one part by one cube exactly when it is a legal position that the puzzle reaches with
exactly `k` moves. -/
theorem slides_iff {a : Stops B} (ok : Legal a) {k : Nat} {h : Part B → Cell} :
    Slides B.solid Loose (seat a) k h ↔ ∃ b, h = seat b ∧ Play a k b := by
  constructor
  · intro w
    induction w with
    | stay => exact ⟨a, rfl, .stay ok⟩
    | step _ s c ih =>
      obtain ⟨b, rfl, p⟩ := ih
      obtain ⟨_, a', rfl, legal, _, _⟩ := step_seat p.finish.1 (slide_step s) c
      exact ⟨a', rfl, .move p (slide_move s) legal⟩
  · rintro ⟨b, rfl, p⟩
    induction p with
    | stay h => exact .stay ((fits_iff h.1).2 h.2)
    | move _ m h ih => exact .step ih (move_slide m) ((fits_iff h.1).2 h.2)

/-- **Groups gain nothing.** Any plates may slide together in any direction. They reach exactly the
legal positions that the puzzle reaches. By `glide_iff_whole` of GridMotion.lean the same holds for
continuous sliding of all plates at once. -/
theorem walk_iff {a : Stops B} (ok : Legal a) {h : Part B → Cell} :
    (∃ k, Walk B.solid Loose (seat a) k h) ↔ ∃ b k, h = seat b ∧ Play a k b := by
  constructor
  · rintro ⟨k, w⟩
    induction w with
    | stay => exact ⟨a, 0, rfl, .stay ok⟩
    | step _ s c ih =>
      obtain ⟨b, k, rfl, p⟩ := ih
      obtain ⟨F, a', rfl, legal, off, on⟩ := step_seat p.finish.1 s c
      obtain ⟨l, q⟩ : ∃ l, Play b l a' := by
        rcases on with on | on
        · exact one_by_one (.inl rfl) p.finish legal off on
        · exact one_by_one (.inr rfl) p.finish legal off on
      exact ⟨a', k + l, rfl, p.trans q⟩
  · rintro ⟨b, k, rfl, p⟩
    refine ⟨k, ?_⟩
    have s := (slides_iff ok).2 ⟨b, rfl, p⟩
    clear p
    generalize seat b = h at s
    induction s with
    | stay c => exact .stay c
    | step _ s c ih => exact .step ih (slide_step s) c
