-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### The kit and the finished puzzle -/

theorem turn_shift (F : Axis) (S : Int → Int → Int → Prop) (t d : Int) (o : Cell) :
    turn F S (fun x => o x - shift F t d x) ↔
      S (o F - t) (o (next F) - d) (o (next (next F))) := by
  unfold turn
  simp only [shift_u, shift_v, shift_w, Int.sub_zero]

/-- The same law, said for one cube of space at a time. -/
theorem clear_iff {P : Type} {shape : P → Solid} {g : P → Cell} :
    Clear shape g ↔ ∀ p q, p ≠ q → ∀ o : Cell, shape p (fun x => o x - g p x) →
      shape q (fun x => o x - g q x) → False := by
  constructor
  · intro h p q ne o hp hq
    exact h p q _ _ ne hp hq fun x => by omega
  · intro h p q c d ne hp hq same
    have e : (fun x => g p x + c x - g p x) = c := funext fun x => by omega
    have e' : (fun x => g p x + c x - g q x) = d := funext fun x => by
      have := same x
      omega
    exact h p q ne (fun x => g p x + c x) (e.symm ▸ hp) (e'.symm ▸ hq)

theorem frame_walls (F : Axis) {o : Cell} (h : B.frame o) :
    B.wall (o F) (o (next F)) (o (next (next F))) ∨
      B.wall (o (next F)) (o (next (next F))) (o F) ∨
      B.wall (o (next (next F))) (o F) (o (next F)) := by
  obtain ⟨G, h⟩ := h
  rcases every F G with e | e | e <;> subst e
  · exact .inl h
  · exact .inr (.inl (by rw [turn, next_thrice] at h; exact h))
  · exact .inr (.inr (by rw [turn, next_thrice] at h; exact h))

theorem body_frame {F : Axis} {i : Fin B.m} {a : Int} (an : a < B.n) {o : Cell} (h : B.frame o)
    (h' : B.body F i (o F - a) (o (next F)) (o (next (next F)))) : False := by
  rcases frame_walls F h with h | h | h
  · exact body_wall an h' h
  · have := body_zone h'
    obtain ⟨_, _, _, _, _, _, _⟩ := h
    omega
  · have := body_zone h'
    obtain ⟨_, _, _, _, _, _, _⟩ := h
    obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
    have := band_low i
    have := band_high i
    omega

theorem bodies_meet {F G : Axis} {i j : Fin B.m} {a b : Int} {o : Cell}
    (h : B.body F i (o F - a) (o (next F)) (o (next (next F))))
    (h' : B.body G j (o G - b) (o (next G)) (o (next (next G)))) : F = G ∧ i = j := by
  rcases ring F G with e | e | e <;> subst e
  · exact ⟨rfl, Classical.byContradiction fun ne => body_body ne h h'⟩
  · rw [next_thrice] at h'
    exact (bodies_apart h h').elim
  · rw [next_thrice] at h
    exact (bodies_apart h' h).elim

/-- The parts without the loose fingers. -/
def Design.bare : Part B → Solid
  | .frame => B.frame
  | .plate F i => turn F (B.body F i)

/-- Bodies come in lengthwise. Each one is free all the way, wherever the others are. -/
theorem bodies_slide {a : Stops B} (top : ∀ F i, a F i < B.n) : Clear B.bare (seat a) := by
  rw [clear_iff]
  intro p q ne o hp hq
  cases p with
  | frame =>
    cases q with
    | frame => exact ne rfl
    | plate F i =>
      have hq := (turn_shift F (B.body F i) (a F i) 0 o).1 hq
      rw [Int.sub_zero] at hq
      have e : (fun x => o x - seat a (.frame : Part B) x) = o := funext fun x => Int.sub_zero _
      exact body_frame (top F i) (show B.frame o from e ▸ hp) hq
  | plate F i =>
    have hp := (turn_shift F (B.body F i) (a F i) 0 o).1 hp
    rw [Int.sub_zero] at hp
    cases q with
    | frame =>
      have e : (fun x => o x - seat a (.frame : Part B) x) = o := funext fun x => Int.sub_zero _
      exact body_frame (top F i) (show B.frame o from e ▸ hq) hp
    | plate G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      obtain ⟨rfl, rfl⟩ := bodies_meet hp hq
      exact ne rfl

/-- What a finger can meet, when its pull is not negative. -/
theorem finger_meets {F G : Axis} {i j k : Fin B.m} {a b d : Int} {o : Cell}
    (ha : 0 ≤ a) (an : a < B.n) (hb : 0 ≤ b) (bn : b < B.n) (hd : 0 ≤ d)
    (same : F = G → i = j → a = b)
    (h : B.finger i k (o F - a) (o (next F) - d) (o (next (next F))))
    (h' : B.body G j (o G - b) (o (next G)) (o (next (next G)))) :
    F = next G ∧ k = j ∧ d = 0 ∧ B.bad G j i b a := by
  rcases ring F G with e | e | e <;> subst e
  · exact (finger_own ha bn (same rfl) h h').elim
  · rw [next_thrice] at h'
    obtain ⟨_, _, _, h4⟩ := h
    have := (body_zone h').2.1
    have := band_low i
    omega
  · rw [next_thrice] at h
    obtain ⟨d0, e, bad⟩ := finger_body hb bn ha an hd h' h
    exact ⟨rfl, e, d0, bad⟩

theorem fingers_meet {F G : Axis} {i j k l : Fin B.m} {a b d d' : Int} {o : Cell}
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (same : F = G → i = j → a = b)
    (h : B.finger i k (o F - a) (o (next F) - d) (o (next (next F))))
    (h' : B.finger j l (o G - b) (o (next G) - d') (o (next (next G)))) :
    F = G ∧ i = j ∧ k = l := by
  rcases ring F G with e | e | e <;> subst e
  · obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
    obtain ⟨h1, _, _, h4⟩ := h
    obtain ⟨h1', _, _, h4'⟩ := h'
    have e : i = j := band_near (by omega) (by omega)
    have := same rfl e
    exact ⟨rfl, e, band_near (by omega) (by omega)⟩
  · rw [next_thrice] at h'
    obtain ⟨_, _, _, _⟩ := h
    obtain ⟨_, _, _, _⟩ := h'
    have := band_low i
    omega
  · rw [next_thrice] at h
    obtain ⟨_, _, _, _⟩ := h
    obtain ⟨_, _, _, _⟩ := h'
    have := band_low j
    omega

theorem finger_frame {F : Axis} {i k : Fin B.m} {a d : Int} (an : a < B.n) {o : Cell}
    (h : B.frame o) (h' : B.finger i k (o F - a) (o (next F) - d) (o (next (next F)))) : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have top := band_high i
  have low := band_low i
  have topk := band_high k
  obtain ⟨_, _, _, _⟩ := h'
  rcases frame_walls F h with ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _⟩ <;> omega

/-- **The kit fits.** All bodies are at their stops, and every finger is pulled out of its plate by
any distance from zero on. Nothing touches, as long as the fingers at forbidden places are out. -/
theorem kit_fits {a : Stops B} {d : Axis → Fin B.m → Fin B.m → Int} (r : InRange a)
    (pull : ∀ F i k, 0 ≤ d F i k)
    (out : ∀ F i j, B.bad F i j (a F i) (a (next F) j) → d (next F) j i ≠ 0) :
    Clear B.kit (lay a d) := by
  have still : ∀ o : Cell, (fun x => o x - lay a d (.frame : Piece B) x) = o := fun o =>
    funext fun x => Int.sub_zero _
  have fb : ∀ F i G j k (o : Cell),
      B.finger i k (o F - a F i) (o (next F) - d F i k) (o (next (next F))) →
      B.body G j (o G - a G j) (o (next G)) (o (next (next G))) → False := by
    intro F i G j k o h h'
    obtain ⟨e, e', z, bad⟩ := finger_meets (r F i).1 (r F i).2 (r G j).1 (r G j).2 (pull F i k)
      (fun e e' => by subst e e'; rfl) h h'
    subst e e'
    exact out _ _ _ bad z
  rw [clear_iff]
  intro p q ne o hp hq
  cases p with
  | frame =>
    have hp : B.frame o := still o ▸ hp
    cases q with
    | frame => exact ne rfl
    | body F i =>
      have hq := (turn_shift F (B.body F i) (a F i) 0 o).1 hq
      rw [Int.sub_zero] at hq
      exact body_frame (r F i).2 hp hq
    | finger F i k => exact finger_frame (r F i).2 hp ((turn_shift F (B.finger i k) (a F i) (d F i k) o).1 hq)
  | body F i =>
    have hp := (turn_shift F (B.body F i) (a F i) 0 o).1 hp
    rw [Int.sub_zero] at hp
    cases q with
    | frame => exact body_frame (r F i).2 (show B.frame o from still o ▸ hq) hp
    | body G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      obtain ⟨rfl, rfl⟩ := bodies_meet hp hq
      exact ne rfl
    | finger G j k => exact fb _ _ _ _ _ o ((turn_shift G (B.finger j k) (a G j) (d G j k) o).1 hq) hp
  | finger F i k =>
    have hp := (turn_shift F (B.finger i k) (a F i) (d F i k) o).1 hp
    cases q with
    | frame => exact finger_frame (r F i).2 (show B.frame o from still o ▸ hq) hp
    | body G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      exact fb _ _ _ _ _ o hp hq
    | finger G j l =>
      have hq := (turn_shift G (B.finger j l) (a G j) (d G j l) o).1 hq
      obtain ⟨rfl, rfl, rfl⟩ := fingers_meet (pull F i k) (pull G j l)
        (fun e e' => by subst e e'; rfl) hp hq
      exact ne rfl

/-- A closed place stops the finger. The stop `s` may lie one step outside the range. -/
theorem closed_hits {g : Part B → Cell} {F : Axis} {i j : Fin B.m} {s b : Int} (s0 : -1 ≤ s)
    (sn : s ≤ B.n) (b0 : 0 ≤ b) (bn : b < B.n) (c : B.Closed F i j s b)
    (h : g (.plate F i) = shift F s 0) (h' : g (.plate (next F) j) = shift (next F) b 0) :
    ¬ Clear B.solid g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have := band_low i
  have := band_low j
  intro free
  refine (clear_iff.1 free) (.plate F i) (.plate (next F) j)
    (fun e => next_ne F (Part.plate.inj e).1.symm) (spot F (-2 - band j) (B.e + band i + b) 1) ?_ ?_
  · rw [h]
    refine (turn_shift F (B.plate F i) s 0 _).2 ?_
    rw [spot_u, spot_v, spot_w]
    exact .inl (.inr (.inr ⟨j, s, b, s0, sn, by omega, by omega, c, by omega, by omega, by omega,
      by omega⟩))
  · rw [h']
    refine (turn_shift (next F) (B.plate (next F) j) b 0 _).2 ?_
    rw [next_thrice, spot_u, spot_v, spot_w]
    exact .inr ⟨i, by omega, by omega, by omega, by omega⟩

/-- **The plates fit exactly when the tables allow it.** -/
theorem fits_iff {a : Stops B} (r : InRange a) : Clear B.solid (seat a) ↔ Allowed a := by
  constructor
  · intro free F i j bad
    exact closed_hits (by have := r F i; omega) (by have := r F i; omega) (r (next F) j).1
      (r (next F) j).2 (.inr (.inr (.inr (.inr bad)))) rfl rfl free
  · intro ok
    have kit := clear_iff.1 (kit_fits (d := fun _ _ _ => 0) r (fun _ _ _ => Int.le_refl 0)
      fun F i j bad => (ok F i j bad).elim)
    have pieces : ∀ F i (o : Cell), B.solid (.plate F i) (fun x => o x - seat a (.plate F i) x) →
        ∃ p, (p = .body F i ∨ ∃ k, p = .finger F i k) ∧
          B.kit p (fun x => o x - lay a (fun _ _ _ => 0) p x) := by
      intro F i o h
      rcases h with h | ⟨k, h⟩
      · exact ⟨.body F i, .inl rfl, h⟩
      · exact ⟨.finger F i k, .inr ⟨k, rfl⟩, h⟩
    rw [clear_iff]
    intro p q ne o hp hq
    cases p with
    | frame =>
      cases q with
      | frame => exact ne rfl
      | plate G j =>
        obtain ⟨q, kind, hq⟩ := pieces G j o hq
        refine kit .frame q ?_ o hp hq
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> exact fun e => nomatch e
    | plate F i =>
      obtain ⟨p, kind, hp⟩ := pieces F i o hp
      cases q with
      | frame =>
        refine kit p .frame ?_ o hp hq
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> exact fun e => nomatch e
      | plate G j =>
        obtain ⟨q, kind', hq⟩ := pieces G j o hq
        refine kit p q ?_ o hp hq
        intro e
        subst e
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> rcases kind' with e | ⟨_, e⟩ <;> cases e <;>
          exact ne rfl
