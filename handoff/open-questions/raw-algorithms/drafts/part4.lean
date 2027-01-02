-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Which one-way puzzles are boxes of undoable buttons -/

/-- A solution with any number of moves. -/
inductive Route (Z : Puzzle P) : P → P → Prop
  | stay (p : P) : Route Z p p
  | go {p q r : P} : Z.move p q → Route Z q r → Route Z p r

/-- A route written as the list of its positions. -/
inductive Path (Z : Puzzle P) : P → List P → P → Prop
  | stay (p : P) : Path Z p [p] p
  | go {p q r : P} {l : List P} : Z.move p q → Path Z q l r → Path Z p (p :: l) r

/-- From any position of a path there is a path that is a tail of it. -/
theorem Path.tail {Z : Puzzle P} {p r : P} {l : List P} (w : Path Z p l r) :
    l.Nodup → ∀ q, q ∈ l → ∃ l', l'.Nodup ∧ Path Z q l' r := by
  induction w with
  | stay p =>
    intro nd q hq
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨[q], nd, .stay q⟩
  | go m w ih =>
    intro nd q hq
    rcases List.mem_cons.1 hq with h | h
    · subst h; exact ⟨_, nd, .go m w⟩
    · exact ih (List.nodup_cons.1 nd).2 q h

/-- Every route can be shortened to one that repeats no position. -/
theorem Route.simple {Z : Puzzle P} {p r : P} (w : Route Z p r) :
    ∃ l, l.Nodup ∧ Path Z p l r := by
  induction w with
  | stay p => exact ⟨[p], List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩, .stay p⟩
  | @go p q r m _ ih =>
    obtain ⟨l, nd, w⟩ := ih
    rcases Classical.em (p ∈ l) with h | h
    · exact w.tail nd p h
    · exact ⟨p :: l, List.nodup_cons.2 ⟨h, nd⟩, .go m w⟩

/-- A one-to-one change of all positions with its inverse. -/
structure Turn (P : Type) where
  to : P → P
  back : P → P
  back_to : ∀ x, back (to x) = x
  to_back : ∀ x, to (back x) = x

open Classical in
noncomputable def swap (p q v : P) : P := if v = p then q else if v = q then p else v

theorem swap_swap (p q v : P) : swap p q (swap p q v) = v := by
  unfold swap
  by_cases h1 : v = p
  · subst h1
    by_cases h2 : q = v <;> simp [h2]
  · by_cases h2 : v = q
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- A path from `q` to `p` gives one wheel that turns `p` to `q`, moves every position along a move
or leaves it, and leaves everything off the path. -/
theorem wheel {Z : Puzzle P} {q p : P} {l : List P} (w : Path Z q l p) :
    l.Nodup → ∃ f : Turn P, f.to p = q ∧ (∀ v, v ∉ l → f.to v = v) ∧
      ∀ v, v ≠ p → f.to v = v ∨ Z.move v (f.to v) := by
  induction w with
  | stay p => exact fun _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl,
      fun _ _ => Or.inl rfl⟩
  | @go q q1 p l m w ih =>
    intro nd
    obtain ⟨hq, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨f, top, off, along⟩ := ih nd'
    have hp : p ∈ l := by
      clear ih along off top nd nd' hq m
      induction w with
      | stay => exact List.mem_cons_self _ _
      | go _ _ ih => exact List.mem_cons_of_mem _ ih
    have ne : q ≠ p := fun e => hq (e ▸ hp)
    refine ⟨⟨fun v => f.to (swap p q v), fun v => swap p q (f.back v),
      fun v => by simp only [f.back_to, swap_swap], fun v => by simp only [swap_swap, f.to_back]⟩,
      ?_, ?_, ?_⟩
    · show f.to (swap p q p) = q
      have : swap p q p = q := by simp [swap]
      rw [this]; exact off q hq
    · intro v hv
      have h1 : v ≠ p := fun e => hv (e ▸ List.mem_cons_of_mem _ hp)
      have h2 : v ≠ q := fun e => hv (e ▸ List.mem_cons_self _ _)
      show f.to (swap p q v) = v
      have : swap p q v = v := by simp [swap, h1, h2]
      rw [this]; exact off v fun h => hv (List.mem_cons_of_mem _ h)
    · intro v hv
      show f.to (swap p q v) = v ∨ Z.move v (f.to (swap p q v))
      by_cases h2 : v = q
      · subst h2
        have : swap p v v = p := by simp [swap, hv]
        rw [this, top]; exact Or.inr m
      · have : swap p q v = v := by simp [swap, hv, h2]
        rw [this]; exact along v hv

def iter (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add (f : X → X) : ∀ a b x, iter f (a + b) x = iter f b (iter f a x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega]; exact iter_add f a b (f x)

theorem iter_inj {f : X → X} (inj : ∀ x y, f x = f y → x = y) :
    ∀ n x y, iter f n x = iter f n y → x = y
  | 0, _, _, h => h
  | n + 1, x, y, h => inj _ _ (iter_inj inj n _ _ h)

/-- On finitely many positions a button that can be undone comes back when it is pressed again and
again. -/
theorem comes_back (L : Listing X) {f : X → X} (inj : ∀ u v, f u = f v → u = v) (x : X) :
    ∃ n, iter f (n + 1) x = x := by
  rcases Classical.em (∃ n, iter f (n + 1) x = x) with h | none
  · exact h
  · exfalso
    have nd : ∀ m, ((fins m).map fun i => iter f i.val x).Nodup := by
      intro m
      refine nodup_map (f := fun i : Fin m => iter f i.val x) (fun i j e => ?_) (fins_nodup m)
      have key : ∀ a b, a < b → iter f a x ≠ iter f b x := by
        intro a b hab e
        rw [show b = (b - a) + a by omega, iter_add] at e
        have := iter_inj inj a _ _ e
        exact none ⟨b - a - 1, by rw [show b - a - 1 + 1 = b - a by omega]; exact this.symm⟩
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact absurd e (key _ _ h)
      · exact Fin.ext h
      · exact absurd e.symm (key _ _ h)
    have := nodup_le (nd (L.all.length + 1)) fun y _ => L.mem y
    rw [List.length_map, fins_length] at this
    omega

/-- **Which puzzles are boxes of always possible, undoable buttons?** One-way moves are allowed.
Take a finite puzzle. Some finite box of finitely many buttons, each possible in every position and
each undoable, is fairly this puzzle under a reading if and only if every move can be taken back by
further moves. A press that changes nothing does not count as a move. Then one button for each move
is enough and the box has the same positions. -/
theorem undoable_buttons_iff (L : Listing P) (Z : Puzzle P) (changes : ∀ p, ¬ Z.move p p) :
    (∃ (X : Type) (_ : Listing X) (k : Nat) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      (∀ p, ∃ x, r x = p) ∧ Fair (B.changes s g) Z fun x p => r x = p) ↔
    ∀ p q, Z.move p q → Route Z q p := by
  constructor
  · rintro ⟨X, L', k, B, s, g, r, onto, F⟩ p q m
    obtain ⟨x, hx⟩ := onto p
    obtain ⟨_, ⟨_, b, rfl⟩, hy⟩ := F.back x p q hx m
    obtain ⟨n, hn⟩ := comes_back L' (fun _ _ => B.inj b) x
    have walk : ∀ n y, Route Z (r y) (r (iter (B.press b) n y)) := by
      intro n
      induction n with
      | zero => exact fun y => .stay _
      | succ n ih =>
        intro y
        rcases Classical.em (B.press b y = y) with h | h
        · have := ih y
          simp only [iter]; rw [h]; exact this
        · obtain ⟨q', m', e⟩ := F.forth y _ _ rfl ⟨fun e => h e.symm, b, rfl⟩
          have := ih (B.press b y)
          simp only [iter]
          exact .go (e ▸ m') this
    have := walk n (B.press b x)
    rw [show iter (B.press b) n (B.press b x) = x from hn, hy, hx] at this
    exact this
  · intro rev
    have each : ∀ a : P × P, ∃ f : Turn P, (∀ v, f.to v = v ∨ Z.move v (f.to v)) ∧
        (Z.move a.1 a.2 → f.to a.1 = a.2) := by
      intro a
      rcases Classical.em (Z.move a.1 a.2) with m | m
      · obtain ⟨l, nd, w⟩ := (rev _ _ m).simple
        obtain ⟨f, top, _, along⟩ := wheel w nd
        refine ⟨f, fun v => ?_, fun _ => top⟩
        rcases Classical.em (v = a.1) with h | h
        · subst h; exact Or.inr (top ▸ m)
        · exact along v h
      · exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun _ => Or.inl rfl, fun h => absurd h m⟩
    let as := pairs L.all L.all
    let f : Fin as.length → Turn P := fun i => Classical.choose (each (as.get i))
    have hf := fun i => Classical.choose_spec (each (as.get i))
    refine ⟨P, L, as.length, ⟨fun i => (f i).to, fun i => (f i).back, fun i => (f i).back_to,
      fun i => (f i).to_back⟩, Z.start, Z.goal, id, fun p => ⟨p, rfl⟩, rfl,
      fun x p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · rintro x p _ rfl ⟨ne, i, rfl⟩
      exact ⟨_, ((hf i).1 x).resolve_left fun h => ne h.symm, rfl⟩
    · rintro x p p' rfl m
      have hm : (x, p') ∈ as := List.mem_bind.2 ⟨x, L.mem _, List.mem_map.2 ⟨p', L.mem _, rfl⟩⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have h := (hf i).2 (by rw [hi]; exact m)
      refine ⟨p', ⟨fun e => changes _ (e ▸ m), i, ?_⟩, rfl⟩
      calc (f i).to x = (f i).to (as.get i).1 := by rw [congrArg Prod.fst hi]
        _ = (as.get i).2 := h
        _ = p' := congrArg Prod.snd hi

/-! ### Tilting is different -/

/-- A tray that is tilted so that everything slides as far as it can. Every tilt has an opposite.
Tilting one way, back and the same way again gives what the first tilt gave, and a tilt that moved
something leaves room for its opposite to move something. Both hold for any number of round marbles
of one cell each between walls: every open run keeps its marbles in their order, and a tilt packs
them against one end. -/
structure Tray (X : Type) (k : Nat) where
  tilt : Fin k → X → X
  opposite : Fin k → Fin k
  again : ∀ d x, tilt d (tilt (opposite d) (tilt d x)) = tilt d x
  loose : ∀ d x, tilt d x ≠ x → tilt (opposite d) (tilt d x) ≠ tilt d x

/-- The puzzle of the tray. A tilt without effect is not a move. -/
def Tray.puzzle {k : Nat} (T : Tray X k) (start : X) (goal : X → Prop) : Puzzle X where
  move x y := x ≠ y ∧ ∃ d, T.tilt d x = y
  start := start
  goal := goal

/-- **After every move of a tray puzzle there is a move that the next move takes back.** -/
theorem tray_returns {k : Nat} (T : Tray X k) (s : X) (g : X → Prop) (Z : Puzzle P) (r : X → P)
    (onto : ∀ p, ∃ x, r x = p) (F : Fair (T.puzzle s g) Z fun x p => r x = p) :
    ∀ p q, Z.move p q → ∃ q', Z.move q q' ∧ Z.move q' q := by
  intro p q m
  obtain ⟨x, hx⟩ := onto p
  obtain ⟨_, ⟨ne, d, rfl⟩, hy⟩ := F.back x p q hx m
  have away := T.loose d x ne.symm
  obtain ⟨q1, m1, h1⟩ := F.forth (T.tilt d x) q (T.tilt (T.opposite d) (T.tilt d x)) hy
    ⟨away.symm, _, rfl⟩
  obtain ⟨q2, m2, h2⟩ := F.forth _ q1 (T.tilt d x) h1 ⟨away, d, T.again d x⟩
  exact ⟨q1, m1, by rw [← hy, show r (T.tilt d x) = q2 from h2]; exact m2⟩

/-- The one-way ring with `n + 3` positions. -/
def oneWayRing (n : Nat) : Puzzle (Fin (n + 3)) where
  move i j := j.val = (i.val + 1) % (n + 3)
  start := 0
  goal i := i.val = n + 2

/-- **No tray is a one-way ring of three or more positions, but one button that can be undone
is.** -/
theorem ring_gap (n : Nat) :
    (¬ ∃ (X : Type) (k : Nat) (T : Tray X k) (s : X) (g : X → Prop) (r : X → Fin (n + 3)),
      (∀ p, ∃ x, r x = p) ∧ Fair (T.puzzle s g) (oneWayRing n) fun x p => r x = p) ∧
    ∃ (B : Twisty (Fin (n + 3)) 1) (s : Fin (n + 3)) (g : Fin (n + 3) → Prop),
      Fair (B.puzzle s g) (oneWayRing n) fun x p => x = p := by
  constructor
  · rintro ⟨X, k, T, s, g, r, onto, F⟩
    obtain ⟨q', h1, h2⟩ := tray_returns T s g _ r onto F 0 ⟨1, by omega⟩
      (by show 1 = (0 + 1) % (n + 3); rw [Nat.mod_eq_of_lt (by omega)])
    have h1 : q'.val = (1 + 1) % (n + 3) := h1
    have h2 : 1 = (q'.val + 1) % (n + 3) := h2
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    rw [h1] at h2
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd h2 (by decide)
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  · have pos : 0 < n + 3 := by omega
    have a : ∀ i : Fin (n + 3), ((i.val + 1) % (n + 3) + (n + 2)) % (n + 3) = i.val := by
      intro i
      rw [Nat.mod_add_mod, show i.val + 1 + (n + 2) = i.val + (n + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    have b : ∀ i : Fin (n + 3), ((i.val + (n + 2)) % (n + 3) + 1) % (n + 3) = i.val := by
      intro i
      rw [Nat.mod_add_mod, show i.val + (n + 2) + 1 = i.val + (n + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    refine ⟨⟨fun _ i => ⟨(i.val + 1) % (n + 3), Nat.mod_lt _ pos⟩,
      fun _ i => ⟨(i.val + (n + 2)) % (n + 3), Nat.mod_lt _ pos⟩,
      fun _ i => Fin.ext (a i), fun _ i => Fin.ext (b i)⟩, 0, fun i => i.val = n + 2,
      rfl, fun x p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · rintro x p _ rfl ⟨_, rfl⟩; exact ⟨_, rfl, rfl⟩
    · rintro x p p' rfl m; exact ⟨p', ⟨0, Fin.ext m.symm⟩, rfl⟩

end ExchangeRates

#print axioms ExchangeRates.buttons_exact
#print axioms ExchangeRates.undoable_buttons_iff
#print axioms ExchangeRates.reset_price
#print axioms ExchangeRates.reset_price_idle
#print axioms ExchangeRates.reset_exact
#print axioms ExchangeRates.ring_gap
