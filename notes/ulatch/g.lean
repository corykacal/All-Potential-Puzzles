-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
section Game

variable {r : Nat} {P : Type} {name : (Fin r → Bool) → Option P} {Z : Puzzle P} {p0 : P}
  {over : Bool}

/-- A step without a visible change. -/
theorem hop {u v : Word r} (au : Allowed name Z u) (av : Allowed name Z v) (m : WordMove u v)
    (law : over = false → u.latch = false → v.latch = true → u.button = false ∧ v.button = false)
    (e : shown name p0 v = shown name p0 u) :
    Run (WordStep name Z over) (shown name p0) u 0 v :=
  .still .stay ⟨au, av, Or.inr m, law⟩ e

/-- A copy that does not count can be rewritten freely. -/
theorem walk (F : (Fin r → Bool) → Word r) (al : ∀ x, Allowed name Z (F x))
    (mv : ∀ x y, OneMove x y → WordMove (F x) (F y))
    (sh : ∀ x y, shown name p0 (F x) = shown name p0 (F y))
    (la : ∀ x y, (F x).latch = (F y).latch) (x y : Fin r → Bool) :
    Run (WordStep name Z over) (shown name p0) (F x) 0 (F y) := by
  have go : ∀ (L : List (Fin r)) (x : Fin r → Bool), (∀ i, i ∉ L → x i = y i) →
      Run (WordStep name Z over) (shown name p0) (F x) 0 (F y) := by
    intro L
    induction L with
    | nil =>
      intro x h
      have e : x = y := funext fun i => h i (List.not_mem_nil i)
      rw [e]; exact .stay
    | cons i L ih =>
      intro x h
      by_cases e : x i = y i
      · refine ih x fun j hj => ?_
        by_cases ji : j = i
        · rw [ji]; exact e
        · exact h j fun m => (List.mem_cons.1 m).elim ji hj
      · have one : OneMove x fun j => if j = i then y i else x j := by
          refine ⟨i, ?_, fun j ji => if_neg ji⟩
          show (if i = i then y i else x i) ≠ x i
          rw [if_pos rfl]; exact fun c => e c.symm
        refine Run.zero (hop (al _) (al _) (mv _ _ one) (fun _ h0 h1 => ?_) (sh _ _)) (ih _ ?_)
        · rw [la _ x] at h1; rw [h0] at h1; cases h1
        · intro j hj
          show (if j = i then y i else x j) = y j
          by_cases ji : j = i
          · rw [if_pos ji, ji]
          · rw [if_neg ji]; exact h j fun m => (List.mem_cons.1 m).elim ji hj
  exact go (fins r) x fun i h => absurd (fins_complete r i) h

/-- The latch is out, the button is in and both copies are the same. -/
def home (c : Fin r → Bool) : Word r := ⟨c, c, false, true⟩

theorem out_in {a b : Fin r → Bool} (h : name a ≠ none) : Allowed name Z ⟨a, b, false, true⟩ :=
  ⟨h, fun e => nomatch e, fun _ e => nomatch e⟩

theorem in_out {a b : Fin r → Bool} (h : name b ≠ none) : Allowed name Z ⟨a, b, true, false⟩ :=
  ⟨h, fun _ e => nomatch e, fun e => nomatch e⟩

theorem in_in {c : Fin r → Bool} (h : name c ≠ none) : Allowed name Z ⟨c, c, false, false⟩ :=
  ⟨h, fun _ _ => rfl, fun e => nomatch e⟩

theorem free_b (h : name a ≠ none) (b b' : Fin r → Bool) :
    Run (WordStep name Z over) (shown name p0) ⟨a, b, false, true⟩ 0 ⟨a, b', false, true⟩ :=
  walk (fun x => ⟨a, x, false, true⟩) (fun _ => out_in h)
    (fun _ _ o => Or.inr (Or.inl ⟨o, rfl, rfl, rfl⟩)) (fun _ _ => rfl) (fun _ _ => rfl) b b'

theorem free_a (h : name b ≠ none) (a a' : Fin r → Bool) :
    Run (WordStep name Z over) (shown name p0) ⟨a, b, true, false⟩ 0 ⟨a', b, true, false⟩ :=
  walk (fun x => ⟨x, b, true, false⟩) (fun _ => in_out h)
    (fun _ _ o => Or.inl ⟨o, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) a a'

theorem close {c : Fin r → Bool} (h : name c ≠ none) :
    Run (WordStep name Z over) (shown name p0) ⟨c, c, true, false⟩ 0 (home c) ∧
      Run (WordStep name Z over) (shown name p0) (home c) 0 ⟨c, c, true, false⟩ := by
  constructor
  · exact Run.zero
      (hop (in_out h) (in_in h) (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, rfl, rfl⟩)))
        (fun _ _ e => nomatch e) rfl)
      (hop (in_in h) (out_in h) (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, rfl, rfl⟩)))
        (fun _ _ _ => ⟨rfl, rfl⟩) rfl)
  · exact Run.zero
      (hop (out_in h) (in_in h) (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, rfl, rfl⟩)))
        (fun _ e => nomatch e) rfl)
      (hop (in_in h) (in_out h) (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, rfl, rfl⟩)))
        (fun _ _ e => nomatch e) rfl)

/-- From every allowed setting one gets home, and back, without a visible change. -/
theorem settle {w : Word r} (h : Allowed name Z w) :
    name w.now = some (shown name p0 w) ∧
      Run (WordStep name Z over) (shown name p0) w 0 (home w.now) ∧
      Run (WordStep name Z over) (shown name p0) (home w.now) 0 w := by
  refine ⟨h.shown, ?_⟩
  obtain ⟨a, b, button, latch⟩ := w
  cases latch with
  | true =>
    have ha : name a ≠ none := h.clear
    have first := free_b (Z := Z) (p0 := p0) (over := over) ha b a
    have last := free_b (Z := Z) (p0 := p0) (over := over) ha a b
    cases button with
    | false => exact ⟨first, last⟩
    | true =>
      exact ⟨Run.zero (hop h (out_in ha) (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, rfl, rfl⟩)))
          (fun _ e => nomatch e) rfl) first,
        Run.zero last (hop (out_in ha) h (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, rfl, rfl⟩)))
          (fun _ e => nomatch e) rfl)⟩
  | false =>
    have hb : name b ≠ none := h.clear
    cases button with
    | false =>
      have e : a = b := h.same rfl rfl
      subst e
      exact ⟨hop h (out_in hb) (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, rfl, rfl⟩)))
          (fun _ _ _ => ⟨rfl, rfl⟩) rfl,
        hop (out_in hb) h (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, rfl, rfl⟩)))
          (fun _ e => nomatch e) rfl⟩
    | true =>
      have c := close (Z := Z) (p0 := p0) (over := over) hb
      exact ⟨Run.zero (free_a hb a b) c.1, Run.zero c.2 (free_a hb b a)⟩

theorem shown_of {w : Word r} {p : P} (h : name w.now = some p) : shown name p0 w = p := by
  show (name w.now).getD p0 = p
  rw [h]; rfl

/-- **A move.** Write the new position on the second copy, let the button out, push the latch in,
copy the position and let the latch out again. -/
theorem cross {c d : Fin r → Bool} {p q : P} (hc : name c = some p) (hd : name d = some q)
    (m : q = p ∨ Z.move p q) :
    (q = p → Run (WordStep name Z over) (shown name p0) (home c) 0 (home d)) ∧
      (q ≠ p → Run (WordStep name Z over) (shown name p0) (home c) 1 (home d)) := by
  have nc : name c ≠ none := fun e => by rw [hc] at e; cases e
  have nd : name d ≠ none := fun e => by rw [hd] at e; cases e
  have mid : Allowed name Z ⟨c, d, true, true⟩ :=
    ⟨nc, (fun e => nomatch e), fun _ _ => ⟨p, q, hc, hd, m⟩⟩
  have first : Run (WordStep name Z over) (shown name p0) (home c) 0 ⟨c, d, true, true⟩ :=
    Run.zero (free_b nc c d) (hop (out_in nc) mid (Or.inr (Or.inr (Or.inl ⟨by decide, rfl, rfl,
      rfl⟩))) (fun _ e => nomatch e) rfl)
  have step : WordStep name Z over ⟨c, d, true, true⟩ ⟨c, d, true, false⟩ :=
    ⟨mid, in_out nd, Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl, rfl, rfl⟩))),
      fun _ e => nomatch e⟩
  have last : Run (WordStep name Z over) (shown name p0) ⟨c, d, true, false⟩ 0 (home d) :=
    Run.zero (free_a nd c d) (close nd).1
  have s1 : shown name p0 ⟨c, d, true, true⟩ = p := shown_of hc
  have s2 : shown name p0 ⟨c, d, true, false⟩ = q := shown_of hd
  refine ⟨fun e => Run.zero (.still first step ?_) last, fun e => .trans (.turn first step ?_) last⟩
  · rw [s1, s2]; exact e
  · rw [s1, s2]; exact e

theorem WordMove.symm {u v : Word r} (h : WordMove u v) : WordMove v u := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun e => h.1 e.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun e => h.1 e.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩))

theorem step_back {u v : Word r} (s : WordStep name Z true u v) : WordStep name Z true v u :=
  ⟨s.2.1, s.1, s.2.2.1.elim (fun e => Or.inl e.symm) fun m => Or.inr m.symm, fun e => nomatch e⟩

theorem cross_turned {c d : Fin r → Bool} {p q : P} (hc : name c = some p) (hd : name d = some q)
    (m : (turned over Z).move p q) :
    Run (WordStep name Z over) (shown name p0) (home c) 1 (home d) := by
  have ne : q ≠ p := fun e => (turned over Z).changes p (by rw [e] at m; exact m)
  cases over with
  | false => exact (cross hc hd (Or.inr m)).2 ne
  | true =>
    rcases m with m | m
    · exact (cross hc hd (Or.inr m)).2 ne
    · exact Run.back (fun _ _ => step_back) ((cross hd hc (Or.inr m)).2 fun e => ne e.symm)

theorem route_play (code : Code name) {p q : P} {k : Nat} (t : (turned over Z).Route p k q) :
    ∀ c d : Fin r → Bool, name c = some p → name d = some q →
      Run (WordStep name Z over) (shown name p0) (home c) k (home d) := by
  induction t with
  | stay => exact fun c d hc hd => (cross hc hd (Or.inl rfl)).1 rfl
  | @move k q s _ m ih =>
    intro c d hc hd
    obtain ⟨e, he⟩ := code.onto q
    exact (ih c e hc he).trans (cross_turned he hd m)

/-- **The game is the puzzle.** Between any two allowed settings there is a play with exactly `k`
visible changes exactly when `k` moves of the puzzle lead from the one position to the other. -/
theorem game (code : Code name) {u v : Word r} {k : Nat} (au : Allowed name Z u)
    (av : Allowed name Z v) :
    Run (WordStep name Z over) (shown name p0) u k v ↔
      (turned over Z).Route (shown name p0 u) k (shown name p0 v) := by
  refine ⟨play_route code, fun t => ?_⟩
  have su := settle (p0 := p0) (over := over) au
  have sv := settle (p0 := p0) (over := over) av
  exact Run.zero su.2.1 ((route_play code t _ _ su.1 sv.1).trans sv.2.2)

theorem game_shows (code : Code name) (p : P) :
    ∃ w, Allowed name Z w ∧ shown name p0 w = p := by
  obtain ⟨c, hc⟩ := code.onto p
  exact ⟨home c, out_in fun e => (by rw [hc] at e; cases e), shown_of hc⟩

end Game
