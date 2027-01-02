-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StepGraphs
/-!
One machine for every small puzzle.

A puzzle on the states 0, ..., n-1 says for each pair of states whether a move joins them. Can one
machine of straight bars, with nothing to set, be every such puzzle, depending only on where it
starts? Write m = n (n-1) / 2 for the number of pairs. There are 2^m puzzles, and the bars have to
remember which one is being played.

* `poses_needed`, `long_bars`: if the closed parts of a machine are all puzzles on n named states,
  then it has at least 2^m (n + m/2) poses. So with N bars of at most l places, 2^m (2n + m) is at
  most 2 l^N. This holds for every n, every N and every way to read the state.
* `many_bars`: for n at least 2 and every N at least 3 there is such a machine in which no bar has
  more than 2 n² 2^q - 1 places. Here q is m / N, rounded up.
* `longest_bar`: the two together. The least possible number l of places of the longest bar
  satisfies 2^m ≤ l^N ≤ (4n²)^N 2^m. So its logarithm to base two is m / N up to 2 log n + 2.
* `short_bars`: with 2n + 1 bars there is a machine with at most 6 · 2^((n+2)/4) - 1 places on each
  bar, the exponent rounded down. `twelfth`: no machine with 2n + 1 bars has a longest bar shorter
  than one twelfth of that. For eight states these are 17 bars with at most 23 places
  (`eight_short`), and they hold all 2^28 puzzles on eight named states.
* `plate_plays`: with posts that can be set, three bars are enough. Two bars with 3n - 1 places, a
  latch with three places, a pin that hangs in both bars, and one post for each pair of states
  (`posts_to_set`) are every puzzle on n states. For eight states these are 28 posts and bars with
  23 places (`eight_states`). `plate_any` allows any set of posts off the diagonal. Every missing
  post is one move, so two missing posts can double a move.
* `Marked.part_twin`: the lemma behind the machines with nothing to set. A bar that owns t of the
  contacts gets 2^t copies of its track with closed places between them. Then the legal poses fall
  into closed parts, one for each set of these contacts, and each part is the machine without the
  contacts of the set.
* `plain`: what a part is in elementary words.

What the words mean. `Machine`, `Legal` and `Slide` are those of PairGates.lean. A bar stands at one
of finitely many places, a contact concerns two bars, and a step moves one bar by one place.
`HoldsAll M look` says that the legal poses of `M` are split into parts, one for each puzzle and no
others, and that no step leads out of a part. Each part has to be its puzzle in the sense of
`Is`, which uses `Reading.Exact` from StepGraphs.lean. There is one station for each state and one
corridor for each move. A corridor meets each of its two stations in one step. Stations and corridors
are connected, and every closed play inside one of them can be shrunk across legal squares. `look`
names the state or the move that a pose shows. In the lower bound it may be chosen anew for each
puzzle. In all constructions it is the same for all puzzles.

How the machine of `many_bars` works. The first ruler has four places for each pair of states and
the second has three for each state. The corridor of a pair is one pose, with the latch in the
middle and N - 3 flags raised. Each bar takes part in this pose, so each bar can close it. So the m
answers can be shared equally among all N bars. This is simpler than cutting the first ruler into
pieces that take turns, and it works for every N from three on.

How the machine of `short_bars` works. Each of two rulers is cut into n bars that take turns
(`relay_twin`). A bar waits, passes its three own places and is done, and the next one starts when
it is at its last place. Each pair of states has one contact between a left bar and a top bar. Which
state is on the left, and which of the two bars owns the contact, follows from the distance of the
two states around a ring of n.

What is not covered. The pin of the plate is not a separate part, its place
is the pair of places of the two long bars. Real shapes, widths and friction are not treated. The
map of ten cities that contains every puzzle with five states is checked by lab/test_one_plate.py
only. Loops and parallel moves need extra states, except for the doubled moves of `plate_any`.

See research/bars/one_plate.md.
-/

namespace OnePlate

open StepGraphs (Play Path Homotopic Simple Graph Place Reading)
open PairGates (Machine Slide Least put put_self put_slide put_other total total_lt)

/-! ## Sets of poses without holes -/

section Rank
variable {X : Type} {adj : X → X → Prop} {S : X → Prop} {rank : X → Nat} {r c d : X}
variable {γ δ : List X}

/-- A play from `r` on which the rank grows with every step. -/
inductive Up (adj : X → X → Prop) (S : X → Prop) (rank : X → Nat) (r : X) : X → List X → Prop
  | root : Up adj S rank r r []
  | step {c d γ} : Up adj S rank r c γ → S d → adj c d → rank c < rank d →
      Up adj S rank r d (γ ++ [d])

theorem Up.le (h : Up adj S rank r c γ) : rank r ≤ rank c := by
  induction h with
  | root => exact Nat.le_refl _
  | step _ _ _ lt ih => omega

theorem Up.play (hr : S r) (h : Up adj S rank r c γ) : Play adj S r γ c := by
  induction h with
  | root => exact .stop hr
  | step _ hd a _ ih => exact ih.append (.move ih.last a (.stop hd))

/-- If every pose but one can go down in rank, and two ways down always meet again one step
lower, then the set is connected and has no holes. -/
theorem simple_of_rank (sym : ∀ {a b}, adj a b → adj b a) (rank : X → Nat) (r : X) (hr : S r)
    (down : ∀ {c}, S c → c ≠ r → ∃ d, S d ∧ adj c d ∧ rank d < rank c)
    (meet : ∀ {c d e}, S c → S d → S e → adj c d → adj c e → rank d < rank c → rank e < rank c →
      d = e ∨ ∃ f, S f ∧ adj d f ∧ adj e f ∧ rank f < rank d ∧ rank f < rank e)
    (ne : ∀ {c d}, S c → S d → adj c d → rank c ≠ rank d) : Simple adj S := by
  have every : ∀ n c, rank c ≤ n → S c → ∃ γ, Up adj S rank r c γ := by
    intro n
    induction n with
    | zero =>
      intro c le hc
      by_cases e : c = r
      · subst e; exact ⟨[], .root⟩
      · obtain ⟨d, _, _, lt⟩ := down hc e
        omega
    | succ n ih =>
      intro c le hc
      by_cases e : c = r
      · subst e; exact ⟨[], .root⟩
      · obtain ⟨d, hd, a, lt⟩ := down hc e
        obtain ⟨γ, g⟩ := ih d (by omega) hd
        exact ⟨_, .step g hc (sym a) lt⟩
  have same : ∀ n c γ δ, rank c ≤ n → Up adj S rank r c γ → Up adj S rank r c δ →
      Homotopic adj S r γ δ := by
    intro n
    induction n with
    | zero =>
      intro c γ δ le h k
      cases h with
      | root =>
        cases k with
        | root => exact .refl _ _
        | step k _ _ lt => have := k.le; omega
      | step h _ _ lt => omega
    | succ n ih =>
      intro c γ δ le h k
      cases h with
      | root =>
        cases k with
        | root => exact .refl _ _
        | step k _ _ lt => have := k.le; omega
      | @step c1 _ γ1 h hc a1 l1 =>
        cases k with
        | root => have := h.le; omega
        | @step c2 _ γ2 k _ a2 l2 =>
          have s1 := (h.play hr).last
          have s2 := (k.play hr).last
          rcases meet hc s1 s2 (sym a1) (sym a2) l1 l2 with e | ⟨f, hf, b1, b2, m1, m2⟩
          · subst e
            exact (ih c1 γ1 γ2 (by omega) h k).right _
          · obtain ⟨ζ, z⟩ := every _ f (Nat.le_refl _) hf
            have e1 := (ih c1 γ1 _ (by omega) h (.step z s1 (sym b1) m1)).right [c]
            have e2 := (ih c2 γ2 _ (by omega) k (.step z s2 (sym b2) m2)).right [c]
            rw [List.append_assoc] at e1 e2
            exact e1.trans ((Homotopic.left (z.play hr)
              (.square [] s1 hc s2 (sym b1) a1 (sym b2) a2)).trans e2.symm)
  refine Simple.of_root sym r hr (Up adj S rank r) (fun g => g.play hr)
    (fun {c} hc => every _ c (Nat.le_refl _) hc) (fun {c γ δ} g k => same _ c γ δ (Nat.le_refl _) g k)
    ?_
  intro c d γ g hd a
  have hc := (g.play hr).last
  rcases Nat.lt_or_gt_of_ne (ne hc hd a) with lt | gt
  · exact ⟨_, .step g hd a lt, .refl _ _⟩
  · obtain ⟨δ, k⟩ := every _ d (Nat.le_refl _) hd
    refine ⟨δ, k, ?_⟩
    have e := (same _ c _ _ (Nat.le_refl _) g (.step k hc (sym a) gt)).right [d]
    rw [List.append_assoc] at e
    have b := Homotopic.left (k.play hr) (Homotopic.back (P := S) [] hc (sym a))
    rw [List.append_nil] at b
    exact e.trans b

theorem simple_point (sym : ∀ {a b}, adj a b → adj b a) (c : X) (irr : ¬ adj c c) :
    Simple adj (fun x => x = c) :=
  simple_of_rank sym (fun _ => 0) c rfl (fun h n => absurd h n)
    (fun _ _ _ _ _ l => absurd l (Nat.lt_irrefl 0)) (fun {a b} h k n => by
      subst h; subst k; exact absurd n irr)

end Rank

/-! ## Junctions: strips that are joined by single poses -/

/-- Lower strips `L a`, upper strips `H s` and single poses `D d` between them. The pose `D d`
touches the lower strip `av d` at `lo d` and the upper strip `st d` at `hi d` and nothing else.
The doors `D (inl a)` join every lower strip to one upper strip. The doors `D (inr c)` are the
corridors. -/
structure Junction {X : Type} (adj : X → X → Prop) (P : X → Prop) (A S C : Type) where
  L : A → X → Prop
  H : S → X → Prop
  D : A ⊕ C → X
  lo : A ⊕ C → X
  hi : A ⊕ C → X
  av : A ⊕ C → A
  st : A ⊕ C → S
  lev : X → Nat
  own : ∀ a, av (.inl a) = a
  L_legal : ∀ {a x}, L a x → P x
  H_legal : ∀ {s x}, H s x → P x
  D_legal : ∀ d, P (D d)
  cover : ∀ {x}, P x → (∃ a, L a x) ∨ (∃ s, H s x) ∨ ∃ d, x = D d
  L_simple : ∀ a, Simple adj (L a)
  H_simple : ∀ s, Simple adj (H s)
  lo_mem : ∀ d, L (av d) (lo d)
  hi_mem : ∀ d, H (st d) (hi d)
  lo_adj : ∀ d, adj (D d) (lo d)
  hi_adj : ∀ d, adj (D d) (hi d)
  L_lev : ∀ {a x}, L a x → lev x = 0
  D_lev : ∀ d, lev (D d) = 1
  H_lev : ∀ {s x}, H s x → lev x = 2
  lev_adj : ∀ {x y}, adj x y → lev y ≤ lev x + 1
  L_one : ∀ {a b x}, L a x → L b x → a = b
  H_one : ∀ {a b x}, H a x → H b x → a = b
  L_far : ∀ {a b x y}, L a x → L b y → adj x y → a = b
  H_far : ∀ {a b x y}, H a x → H b y → adj x y → a = b
  D_one : ∀ {d e}, D d = D e → d = e
  D_far : ∀ d e, ¬ adj (D d) (D e)
  L_D : ∀ {a x d}, L a x → adj x (D d) → x = lo d
  H_D : ∀ {s x d}, H s x → adj x (D d) → x = hi d
  lo_one : ∀ {d e}, lo d = lo e → d = e

namespace Junction
variable {X : Type} {adj : X → X → Prop} {P : X → Prop} {A S C : Type} (J : Junction adj P A S C)

/-- The graph of a junction. Its vertices are the upper strips, its edges are the corridors. -/
def graph : Graph where
  V := S
  E := C
  tail c := J.st (.inl (J.av (.inr c)))
  head c := J.st (.inr c)

/-- A station is an upper strip together with the lower strips that its doors lead to. -/
def cells : Place J.graph → X → Prop
  | .station (s : S) => fun x => J.H s x ∨ ∃ a : { a : A // J.st (.inl a) = s }, J.L a.1 x ∨ x = J.D (.inl a.1)
  | .corridor (c : C) => fun x => x = J.D (.inr c)

variable {J}

theorem L_H {a s x} (h : J.L a x) (k : J.H s x) : False := by
  have := J.L_lev h; have := J.H_lev k; omega

theorem L_ne {a x d} (h : J.L a x) (e : x = J.D d) : False := by
  have := J.L_lev h; have := J.D_lev d; rw [e] at *; omega

theorem H_ne {a x d} (h : J.H a x) (e : x = J.D d) : False := by
  have := J.H_lev h; have := J.D_lev d; rw [e] at *; omega

theorem cells_simple (sym : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a) (q : Place J.graph) :
    Simple adj (J.cells q) := by
  cases q with
  | corridor c => exact simple_point sym _ (irr _)
  | station s =>
    have low : ∀ a, Simple adj (fun x => J.L a x ∨ x = J.D (.inl a)) := by
      intro a
      have t := Simple.star (J := Unit) (B := fun _ x => x = J.D (.inl a)) sym (J.L_simple a)
        (fun _ => simple_point sym _ (irr _)) (fun _ => J.lo (.inl a)) (fun _ => J.D (.inl a))
        (fun _ => by have := J.lo_mem (.inl a); rwa [J.own] at this) (fun _ => rfl)
        (fun _ => sym (J.lo_adj _)) (fun h k => L_ne h k) (fun _ _ => rfl)
        (fun {_ c d} h k n => by subst k; exact ⟨J.L_D h n, rfl⟩) (fun _ _ _ => rfl)
      have e : (fun x => J.L a x ∨ ∃ _ : Unit, x = J.D (.inl a)) =
          fun x => J.L a x ∨ x = J.D (.inl a) := by
        funext x
        exact propext ⟨fun h => h.imp id fun ⟨_, h⟩ => h, fun h => h.imp id fun h => ⟨(), h⟩⟩
      rwa [e] at t
    refine Simple.star (J := { a : A // J.st (.inl a) = s })
      (B := fun a x => J.L a.1 x ∨ x = J.D (.inl a.1)) sym (J.H_simple s) (fun a => low a.1)
      (fun a => J.hi (.inl a.1)) (fun a => J.D (.inl a.1)) ?_ (fun _ => Or.inr rfl)
      (fun _ => sym (J.hi_adj _)) ?_ ?_ ?_ ?_
    · rintro ⟨a, rfl⟩; exact J.hi_mem _
    · rintro a c h (k | k)
      · exact L_H k h
      · exact H_ne h k
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ c (h | h) (k | k)
      · exact Subtype.ext (J.L_one h k)
      · exact (L_ne h k).elim
      · exact (L_ne k h).elim
      · exact Subtype.ext (Sum.inl.inj (J.D_one (h.symm.trans k)))
    · rintro a c d h (k | k) n
      · have := J.H_lev h; have := J.L_lev k; have := J.lev_adj (sym n); omega
      · subst k; exact ⟨J.H_D h n, rfl⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ c d (h | h) (k | k) n
      · exact Subtype.ext (J.L_far h k n)
      · subst k
        have := J.L_D h n
        rw [this] at h
        have e := J.L_one h (J.lo_mem _)
        rw [J.own] at e
        exact Subtype.ext e
      · subst h
        have := J.L_D k (sym n)
        rw [this] at k
        have e := J.L_one k (J.lo_mem _)
        rw [J.own] at e
        exact Subtype.ext e.symm
      · subst h; subst k; exact absurd n (J.D_far _ _)

variable (J)

/-- A junction reads as its graph. -/
def reading (sym : ∀ {a b}, adj a b → adj b a) : Reading adj P J.graph where
  cells := J.cells
  inner := fun (c : C) _ => J.D (.inr c)
  outer := fun (c : C) b => match b with
    | true => J.hi (.inr c)
    | false => J.lo (.inr c)
  legal := by
    intro q x h
    cases q with
    | station s =>
      rcases h with h | ⟨a, h | h⟩
      · exact J.H_legal h
      · exact J.L_legal h
      · rw [h]; exact J.D_legal _
    | corridor c => rw [show x = _ from h]; exact J.D_legal _
  cover := by
    intro x h
    rcases J.cover h with ⟨a, h⟩ | ⟨s, h⟩ | ⟨a | c, h⟩
    · exact ⟨.station (J.st (.inl a)), Or.inr ⟨⟨a, rfl⟩, Or.inl h⟩⟩
    · exact ⟨.station s, Or.inl h⟩
    · exact ⟨.station (J.st (.inl a)), Or.inr ⟨⟨a, rfl⟩, Or.inr h⟩⟩
    · exact ⟨.corridor c, h⟩
  apart := by
    intro q r x h k
    cases q with
    | station s =>
      cases r with
      | station t =>
        refine congrArg Place.station ?_
        rcases h with h | ⟨⟨a, rfl⟩, h | h⟩ <;> rcases k with k | ⟨⟨b, rfl⟩, k | k⟩
        · exact J.H_one h k
        · exact (L_H k h).elim
        · exact (H_ne h k).elim
        · exact (L_H h k).elim
        · exact congrArg (fun a => J.st (.inl a)) (J.L_one h k)
        · exact (L_ne h k).elim
        · exact (H_ne k h).elim
        · exact (L_ne k h).elim
        · exact congrArg J.st (J.D_one (h.symm.trans k))
      | corridor c =>
        rcases h with h | ⟨⟨a, rfl⟩, h | h⟩
        · exact (H_ne h k).elim
        · exact (L_ne h k).elim
        · exact Sum.noConfusion (J.D_one (h.symm.trans k))
    | corridor c =>
      cases r with
      | station t =>
        rcases k with k | ⟨⟨a, rfl⟩, k | k⟩
        · exact (H_ne k h).elim
        · exact (L_ne k h).elim
        · exact Sum.noConfusion (J.D_one (h.symm.trans k))
      | corridor e => exact congrArg Place.corridor (Sum.inr.inj (J.D_one (h.symm.trans k)))
  inner_mem := fun _ _ => rfl
  outer_mem := by
    intro (c : C) b
    cases b with
    | true => exact Or.inl (J.hi_mem _)
    | false => exact Or.inr ⟨⟨_, rfl⟩, Or.inl (J.lo_mem _)⟩
  mouth := by
    intro c b
    cases b with
    | true => exact J.hi_adj _
    | false => exact J.lo_adj _
  sound := by
    have pass : ∀ {q r : Place J.graph} {c d : X}, J.cells q c → J.cells r d → adj c d →
        (∃ e, d = J.D (.inr e)) → q = r ∨ ∃ (e : C) (b : Bool),
          c = (match b with | true => J.hi (.inr e) | false => J.lo (.inr e)) ∧ d = J.D (.inr e) := by
      rintro q r c d h k n ⟨e, rfl⟩
      refine Or.inr ?_
      cases q with
      | station s =>
        rcases h with h | ⟨a, h | h⟩
        · exact ⟨e, true, J.H_D h n, rfl⟩
        · exact ⟨e, false, J.L_D h n, rfl⟩
        · rw [h] at n; exact absurd n (J.D_far _ _)
      | corridor f => rw [show c = _ from h] at n; exact absurd n (J.D_far _ _)
    intro q r c d h k n
    cases r with
    | corridor e =>
      rcases pass h k n ⟨e, k⟩ with e | ⟨e, b, h1, h2⟩
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨e, b, h1, h2⟩)
    | station t =>
      cases q with
      | corridor e =>
        rcases pass k h (sym n) ⟨e, h⟩ with e | ⟨e, b, h1, h2⟩
        · exact Or.inl e.symm
        · exact Or.inr (Or.inl ⟨e, b, h2, h1⟩)
      | station s =>
        refine Or.inl (congrArg Place.station ?_)
        have side : ∀ {a x d}, J.L a x → adj x (J.D d) → a = J.av d := by
          intro a x d h n
          have := J.L_D h n
          rw [this] at h
          exact J.L_one h (J.lo_mem _)
        have top : ∀ {s x d}, J.H s x → adj x (J.D d) → s = J.st d := by
          intro s x d h n
          have := J.H_D h n
          rw [this] at h
          exact J.H_one h (J.hi_mem _)
        rcases h with h | ⟨⟨a, rfl⟩, h | h⟩ <;> rcases k with k | ⟨⟨b, rfl⟩, k | k⟩
        · exact J.H_far h k n
        · have := J.H_lev h; have := J.L_lev k; have := J.lev_adj (sym n); omega
        · subst k; exact top h n
        · have := J.L_lev h; have := J.H_lev k; have := J.lev_adj n; omega
        · exact congrArg (fun a => J.st (.inl a)) (J.L_far h k n)
        · subst k
          have := side h n
          rw [J.own] at this
          exact congrArg (fun a => J.st (.inl a)) this
        · subst h; exact (top k (sym n)).symm
        · subst h
          have := side k (sym n)
          rw [J.own] at this
          exact (congrArg (fun a => J.st (.inl a)) this).symm
        · subst h; subst k; exact absurd n (J.D_far _ _)
  ends := by
    rintro e ⟨_, h⟩
    have h : J.hi (.inr e) = J.lo (.inr e) := h
    exact L_H (J.lo_mem (.inr e)) (h ▸ J.hi_mem (.inr e))

/-- No square passes a door. -/
theorem no_square (sym : ∀ {a b}, adj a b → adj b a) {d e f : X} {i} (pd : P d) (pe : P e) (pf : P f)
    (a : adj (J.D i) d) (b : adj d e) (a' : adj (J.D i) f) (b' : adj f e) : J.D i = e ∨ d = f := by
  have next : ∀ {x}, P x → adj (J.D i) x → x = J.lo i ∨ x = J.hi i := by
    intro x h n
    rcases J.cover h with ⟨a, h⟩ | ⟨s, h⟩ | ⟨k, rfl⟩
    · exact Or.inl (J.L_D h (sym n))
    · exact Or.inr (J.H_D h (sym n))
    · exact absurd n (J.D_far _ _)
  have both : adj (J.lo i) e → adj (J.hi i) e → J.D i = e := by
    intro x y
    have l0 := J.L_lev (J.lo_mem i)
    have l2 := J.H_lev (J.hi_mem i)
    have := J.lev_adj x
    have := J.lev_adj (sym y)
    rcases J.cover pe with ⟨a, h⟩ | ⟨s, h⟩ | ⟨k, rfl⟩
    · have := J.L_lev h; omega
    · have := J.H_lev h; omega
    · rw [J.lo_one (J.L_D (J.lo_mem i) x)]
  rcases next pd a with rfl | rfl <;> rcases next pf a' with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (both b b')
  · exact Or.inl (both b' b)
  · exact Or.inr rfl

theorem exact (sym : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a) :
    (J.reading sym).Exact := by
  refine ⟨J.cells_simple sym irr, ?_⟩
  intro c d e f pc pd pe pf a b a' b'
  by_cases ce : c = e
  · exact Or.inl ce
  by_cases df : d = f
  · exact Or.inr (Or.inl df)
  refine Or.inr (Or.inr ?_)
  have nc : ∀ i, c ≠ J.D i := by
    rintro i rfl; exact (J.no_square sym pd pe pf a b a' b').elim ce df
  have nd : ∀ i, d ≠ J.D i := by
    rintro i rfl; exact (J.no_square sym pc pf pe (sym a) a' b (sym b')).elim df ce
  have ne : ∀ i, e ≠ J.D i := by
    rintro i rfl
    exact (J.no_square sym pd pc pf (sym b) (sym a) (sym b') (sym a')).elim (fun h => ce h.symm) df
  have nf : ∀ i, f ≠ J.D i := by
    rintro i rfl
    exact (J.no_square sym pc pd pe (sym a') a b' (sym b)).elim (fun h => df h.symm) ce
  have stay : ∀ {q x y}, J.cells q x → P y → adj x y → (∀ i, x ≠ J.D i) → (∀ i, y ≠ J.D i) →
      J.cells q y := by
    intro q x y h py n nx ny
    obtain ⟨r, k⟩ := (J.reading sym).cover py
    rcases (J.reading sym).sound h k n with e | ⟨e, b, h1, _⟩ | ⟨e, b, _, h2⟩
    · exact e ▸ k
    · exact absurd h1 (nx _)
    · exact absurd h2 (ny _)
  obtain ⟨q, hc⟩ := (J.reading sym).cover pc
  have hd := stay hc pd a nc nd
  exact ⟨q, hc, hd, stay hd pe b nd ne, stay hc pf a' nc nf⟩

end Junction

/-! ## The same machine in other coordinates -/

section Transport
variable {X Y : Type} {adj : X → X → Prop} {adj' : Y → Y → Prop} {P : X → Prop} {Q : Y → Prop}

/-- Two sets of poses with the same steps. -/
structure Twin (adj : X → X → Prop) (P : X → Prop) (adj' : Y → Y → Prop) (Q : Y → Prop)
    (f : X → Y) (g : Y → X) : Prop where
  to : ∀ {x}, P x → Q (f x)
  back : ∀ {y}, Q y → P (g y)
  gf : ∀ {x}, P x → g (f x) = x
  fg : ∀ {y}, Q y → f (g y) = y
  step : ∀ {x x'}, P x → P x' → (adj x x' ↔ adj' (f x) (f x'))

variable {f : X → Y} {g : Y → X}

/-- The part over a subset. -/
theorem Twin.part (t : Twin adj P adj' Q f g) {T : Y → Prop} (sub : ∀ {y}, T y → Q y) :
    Twin adj (fun x => P x ∧ T (f x)) adj' T f g where
  to := fun h => h.2
  back := fun {y} h => ⟨t.back (sub h), by rw [t.fg (sub h)]; exact h⟩
  gf := fun h => t.gf h.1
  fg := fun h => t.fg (sub h)
  step := fun h k => t.step h.1 k.1

theorem Twin.play (t : Twin adj P adj' Q f g) {y y' : Y} {α : List Y} (h : Play adj' Q y α y') :
    Play adj P (g y) (α.map g) (g y') := by
  induction h with
  | stop h => exact .stop (t.back h)
  | move h a k ih =>
    refine .move (t.back h) ((t.step (t.back h) (t.back k.first)).2 ?_) ih
    rwa [t.fg h, t.fg k.first]

theorem Twin.down (t : Twin adj P adj' Q f g) {x x' : X} {α : List X} (h : Play adj P x α x') :
    Play adj' Q (f x) (α.map f) (f x') ∧ (α.map f).map g = α := by
  induction h with
  | stop h => exact ⟨.stop (t.to h), rfl⟩
  | move h a k ih =>
    refine ⟨.move (t.to h) ((t.step h k.first).1 a) ih.1, ?_⟩
    rw [List.map_cons, List.map_cons, ih.2, t.gf k.first]

theorem Twin.homotopic (t : Twin adj P adj' Q f g) {y : Y} {α β : List Y}
    (h : Homotopic adj' Q y α β) : Q y → Homotopic adj P (g y) (α.map g) (β.map g) := by
  have up : ∀ {y y'}, Q y → Q y' → adj' y y' → adj (g y) (g y') := fun h k a =>
    (t.step (t.back h) (t.back k)).2 (by rwa [t.fg h, t.fg k])
  induction h with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons p a _ ih => exact fun h => .cons (t.back p) (up h p a) (ih p)
  | back _ p a => exact fun h => .back _ (t.back p) (up h p a)
  | square _ pd pe pf a b a' b' =>
    exact fun h => .square _ (t.back pd) (t.back pe) (t.back pf) (up h pd a) (up pd pe b)
      (up h pf a') (up pf pe b')

theorem Twin.simple (t : Twin adj P adj' Q f g) (h : Simple adj' Q) : Simple adj P := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h.some
    exact ⟨g y, t.back hy⟩
  · intro c d hc hd
    obtain ⟨α, k⟩ := h.joined (t.to hc) (t.to hd)
    have := t.play k
    rw [t.gf hc, t.gf hd] at this
    exact ⟨_, this⟩
  · intro c d α β h1 h2
    obtain ⟨k1, e1⟩ := t.down h1
    obtain ⟨k2, e2⟩ := t.down h2
    have := t.homotopic (h.same k1 k2) k1.first
    rwa [e1, e2, t.gf h1.first] at this

variable {G : Graph}

/-- A reading of one set of poses is a reading of its twin. -/
def Twin.reading (t : Twin adj P adj' Q f g) (R : Reading adj' Q G) : Reading adj P G where
  cells := fun q x => P x ∧ R.cells q (f x)
  inner := fun e b => g (R.inner e b)
  outer := fun e b => g (R.outer e b)
  legal := fun h => h.1
  cover := fun h => by
    obtain ⟨q, k⟩ := R.cover (t.to h)
    exact ⟨q, h, k⟩
  apart := fun h k => R.apart h.2 k.2
  inner_mem := fun e b => by
    have h := R.legal (R.inner_mem e b)
    exact ⟨t.back h, by rw [t.fg h]; exact R.inner_mem e b⟩
  outer_mem := fun e b => by
    have h := R.legal (R.outer_mem e b)
    exact ⟨t.back h, by rw [t.fg h]; exact R.outer_mem e b⟩
  mouth := fun e b => by
    have h := R.legal (R.inner_mem e b)
    have k := R.legal (R.outer_mem e b)
    refine (t.step (t.back h) (t.back k)).2 ?_
    rw [t.fg h, t.fg k]; exact R.mouth e b
  sound := by
    intro q r c d h k n
    rcases R.sound h.2 k.2 ((t.step h.1 k.1).1 n) with e | ⟨e, b, h1, h2⟩ | ⟨e, b, h1, h2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨e, b, ((congrArg g h1).symm.trans (t.gf h.1)).symm, ((congrArg g h2).symm.trans (t.gf k.1)).symm⟩)
    · exact Or.inr (Or.inr ⟨e, b, ((congrArg g h1).symm.trans (t.gf h.1)).symm, ((congrArg g h2).symm.trans (t.gf k.1)).symm⟩)
  ends := by
    rintro e ⟨h, k⟩
    have i := fun b => R.legal (R.inner_mem e b)
    have o := fun b => R.legal (R.outer_mem e b)
    refine R.ends e ⟨?_, ?_⟩
    · have := congrArg f h; rwa [t.fg (i _), t.fg (i _)] at this
    · have := congrArg f k; rwa [t.fg (o _), t.fg (o _)] at this

theorem Twin.exact (t : Twin adj P adj' Q f g) {R : Reading adj' Q G} (ex : R.Exact) :
    (t.reading R).Exact := by
  refine ⟨fun q => (t.part (T := R.cells q) R.legal).simple (ex.simple q), ?_⟩
  intro c d e f' pc pd pe pf a b a' b'
  rcases ex.square (t.to pc) (t.to pd) (t.to pe) (t.to pf) ((t.step pc pd).1 a) ((t.step pd pe).1 b)
    ((t.step pc pf).1 a') ((t.step pf pe).1 b') with h | h | ⟨q, h1, h2, h3, h4⟩
  · exact Or.inl (by rw [← t.gf pc, h, t.gf pe])
  · exact Or.inr (Or.inl (by rw [← t.gf pd, h, t.gf pf]))
  · exact Or.inr (Or.inr ⟨q, ⟨pc, h1⟩, ⟨pd, h2⟩, ⟨pe, h3⟩, ⟨pf, h4⟩⟩)

end Transport

/-! ## The same graph with other names for the edges -/

section Rename
variable {X : Type} {adj : X → X → Prop} {P : X → Prop} {V E E' : Type} {tail head : E → V}
variable {tail' head' : E' → V}

def rePlace (to : E → E') : Place ⟨V, E, tail, head⟩ → Place ⟨V, E', tail', head'⟩
  | .station v => .station v
  | .corridor e => .corridor (to e)

/-- The edges may get new names, and the two ends of an edge may be exchanged. -/
def rename (R : Reading adj P ⟨V, E', tail', head'⟩) (to : E → E') (back : E' → E)
    (bt : ∀ e, back (to e) = e) (tb : ∀ e, to (back e) = e) (turn : E → Bool)
    (ends : ∀ e, if turn e then tail e = head' (to e) ∧ head e = tail' (to e)
      else tail e = tail' (to e) ∧ head e = head' (to e)) :
    Reading adj P ⟨V, E, tail, head⟩ where
  cells := fun q => R.cells (rePlace to q)
  inner := fun e b => R.inner (to e) (b != turn e)
  outer := fun e b => R.outer (to e) (b != turn e)
  legal := R.legal
  cover := fun h => by
    obtain ⟨q, k⟩ := R.cover h
    cases q with
    | station v => exact ⟨.station v, k⟩
    | corridor e => exact ⟨.corridor (back e), show R.cells (.corridor (to (back e))) _ by rw [tb]; exact k⟩
  apart := fun {q r c} h k => by
    have := R.apart h k
    cases q <;> cases r
    · exact congrArg _ (Place.station.inj (G := ⟨V, E', tail', head'⟩) this)
    · exact Place.noConfusion this
    · exact Place.noConfusion this
    · have := congrArg back (Place.corridor.inj this)
      rw [bt, bt] at this
      exact congrArg _ this
  inner_mem := fun e b => R.inner_mem (to e) _
  outer_mem := fun e b => by
    have h := R.outer_mem (to e) (b != turn e)
    have k := ends e
    show R.cells _ (R.outer (to e) (b != turn e))
    cases t : turn e <;> rw [t] at h k <;> cases b
    · show R.cells (.station (tail e)) _; rw [k.1]; exact h
    · show R.cells (.station (head e)) _; rw [k.2]; exact h
    · show R.cells (.station (tail e)) _; rw [k.1]; exact h
    · show R.cells (.station (head e)) _; rw [k.2]; exact h
  mouth := fun e b => R.mouth _ _
  sound := by
    intro q r c d h k n
    have un : ∀ e b, ∃ b', R.inner e b = R.inner (to (back e)) (b' != turn (back e)) ∧
        R.outer e b = R.outer (to (back e)) (b' != turn (back e)) := by
      intro e b
      refine ⟨b != turn (back e), ?_⟩
      rw [tb]
      have : ((b != turn (back e)) != turn (back e)) = b := by
        cases b <;> cases turn (back e) <;> rfl
      rw [this]; exact ⟨rfl, rfl⟩
    rcases R.sound h k n with e | ⟨e, b, h1, h2⟩ | ⟨e, b, h1, h2⟩
    · left
      cases q <;> cases r
      · exact congrArg _ (Place.station.inj (G := ⟨V, E', tail', head'⟩) e)
      · exact Place.noConfusion e
      · exact Place.noConfusion e
      · have := congrArg back (Place.corridor.inj e)
        rw [bt, bt] at this
        exact congrArg _ this
    · obtain ⟨b', u1, u2⟩ := un e b
      exact Or.inr (Or.inl ⟨back e, b', h1.trans u1, h2.trans u2⟩)
    · obtain ⟨b', u1, u2⟩ := un e b
      exact Or.inr (Or.inr ⟨back e, b', h1.trans u2, h2.trans u1⟩)
  ends := by
    rintro e ⟨h, k⟩
    have h : R.inner (to e) (true != turn e) = R.inner (to e) (false != turn e) := h
    have k : R.outer (to e) (true != turn e) = R.outer (to e) (false != turn e) := k
    apply R.ends (to e)
    cases t : turn e <;> rw [t] at h k
    · exact ⟨h, k⟩
    · exact ⟨h.symm, k.symm⟩

theorem rename_exact {R : Reading adj P ⟨V, E', tail', head'⟩} (ex : R.Exact) (to : E → E')
    (back : E' → E) (bt tb) (turn : E → Bool) (ends) :
    (rename (tail := tail) (head := head) R to back bt tb turn ends).Exact := by
  refine ⟨fun q => ex.simple _, ?_⟩
  intro c d e f pc pd pe pf a b a' b'
  rcases ex.square pc pd pe pf a b a' b' with h | h | ⟨q, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    cases q with
    | station v => exact ⟨.station v, h⟩
    | corridor e => exact ⟨.corridor (back e), by show _ ∧ _; unfold rename rePlace; simp only; rw [tb]; exact h⟩

end Rename

/-! ## Sets in which every bar can go home -/

section Home
variable {I : Type}

/-- One bar moves by one place. -/
def Step (p q : I → Nat) : Prop := ∃ i, Slide i p q

theorem Step.symm {p q : I → Nat} (h : Step p q) : Step q p := h.imp fun _ h => h.back

theorem Step.irr (p : I → Nat) : ¬ Step p p := fun ⟨_, h⟩ => by have := h.one; omega

/-- One place nearer to `t`. -/
def near (a t : Nat) : Nat := if a < t then a + 1 else a - 1

theorem near_or {a t : Nat} (h : a ≠ t) : near a t = a + 1 ∧ a < t ∨ near a t + 1 = a ∧ t < a := by
  unfold near; split <;> omega

variable [DecidableEq I]

theorem put_at (i : I) (a : Nat) (p : I → Nat) : put i a p i = a := if_pos rfl

theorem put_comm {i j : I} (ne : i ≠ j) (a b : Nat) (p : I → Nat) :
    put i a (put j b p) = put j b (put i a p) := by
  funext k
  unfold put
  by_cases h : k = i
  · subst h; rw [if_pos rfl, if_neg ne, if_pos rfl]
  · rw [if_neg h, if_neg h]

/-- If in a set every pose but `t` can bring some bar nearer to its place in `t`, and if two such
moves can always be made one after the other, then the set is connected and has no holes. -/
theorem simple_of_home (bars : List I) (every : ∀ i, i ∈ bars) {S : (I → Nat) → Prop} {t : I → Nat}
    (ht : S t)
    (down : ∀ {p}, S p → p ≠ t → ∃ i, p i ≠ t i ∧ S (put i (near (p i) (t i)) p))
    (meet : ∀ {p i j}, S p → i ≠ j → p i ≠ t i → p j ≠ t j → S (put i (near (p i) (t i)) p) →
      S (put j (near (p j) (t j)) p) →
      S (put i (near (p i) (t i)) (put j (near (p j) (t j)) p))) : Simple Step S := by
  let gap : (I → Nat) → I → Nat := fun p i => (p i - t i) + (t i - p i)
  have less : ∀ {p q : I → Nat} {i}, Slide i p q → gap q i < gap p i →
      total (gap q) bars < total (gap p) bars := by
    intro p q i s lt
    refine total_lt (i := i) ?_ lt bars (every i)
    intro j
    by_cases h : j = i
    · rw [h]; exact Nat.le_of_lt lt
    · show (q j - t j) + (t j - q j) ≤ (p j - t j) + (t j - p j)
      rw [s.rest j h]; exact Nat.le_refl _
  have go : ∀ {p : I → Nat} {i}, p i ≠ t i → Slide i p (put i (near (p i) (t i)) p) ∧
      gap (put i (near (p i) (t i)) p) i < gap p i := by
    intro p i ne
    have e := near_or ne
    constructor
    · refine ⟨?_, fun j h => put_other h _ _⟩
      rw [put_at]; omega
    · show (put i _ p i - t i) + (t i - put i _ p i) < (p i - t i) + (t i - p i)
      rw [put_at]; omega
  -- a step that lowers the rank is a step home
  have shape : ∀ {p q : I → Nat}, Step p q → total (gap q) bars < total (gap p) bars →
      ∃ i, p i ≠ t i ∧ q = put i (near (p i) (t i)) p := by
    rintro p q ⟨i, s⟩ lt
    have one := s.one
    have far : gap q i < gap p i := by
      refine Classical.byContradiction fun h => ?_
      have : gap p i < gap q i := by
        show (p i - t i) + (t i - p i) < (q i - t i) + (t i - q i)
        have h : ¬ ((q i - t i) + (t i - q i) < (p i - t i) + (t i - p i)) := h
        omega
      have := less s.back this
      omega
    have far : (q i - t i) + (t i - q i) < (p i - t i) + (t i - p i) := far
    have ne : p i ≠ t i := by omega
    refine ⟨i, ne, ?_⟩
    funext j
    by_cases h : j = i
    · subst h; rw [put_at]; have := near_or ne; omega
    · rw [put_other h, s.rest j h]
  refine simple_of_rank Step.symm (fun p => total (gap p) bars) t ht ?_ ?_ ?_
  · intro p hp ne
    obtain ⟨i, h, k⟩ := down hp ne
    exact ⟨_, k, ⟨i, (go h).1⟩, less (go h).1 (go h).2⟩
  · intro p q r hp hq hr a b la lb
    obtain ⟨i, hi, rfl⟩ := shape a la
    obtain ⟨j, hj, rfl⟩ := shape b lb
    by_cases e : i = j
    · subst e; exact Or.inl rfl
    · refine Or.inr ⟨_, meet hp e hi hj hq hr, ?_⟩
      have g1 := go (p := put j (near (p j) (t j)) p) (i := i) (by rw [put_other e]; exact hi)
      have g2 := go (p := put i (near (p i) (t i)) p) (i := j)
        (by rw [put_other (Ne.symm e)]; exact hj)
      rw [put_other e] at g1
      rw [put_other (Ne.symm e), ← put_comm e] at g2
      exact ⟨⟨j, g2.1⟩, ⟨i, g1.1⟩, less g2.1 g2.2, less g1.1 g1.2⟩
  · rintro p q _ _ ⟨i, s⟩ e
    have e : total (gap p) bars = total (gap q) bars := e
    have one := s.one
    rcases Nat.lt_or_ge (gap q i) (gap p i) with h | h
    · have := less s h; omega
    · have h : (p i - t i) + (t i - p i) ≤ (q i - t i) + (t i - q i) := h
      have : gap p i < gap q i := by
        show (p i - t i) + (t i - p i) < (q i - t i) + (t i - q i)
        omega
      have := less s.back this
      omega

end Home

/-! ## Two rulers, a latch and some flags -/

/-- The bars `u` and `v` are rulers and `z` is a latch with the places 0, 1, 2. Every other bar is a
flag with the places 0 and 1. The avenue `a` of `u` is a set of places next to `ra a`, and the
street `s` of `v` is a set of places next to `rs s`. The places `ra a` and `rs s` are open. At latch
0 the ruler `u` stays in an avenue, at latch 2 the ruler `v` stays in a street. At latch 1 all flags
are up and the two rulers stand at a door. -/
structure Cross (I A S C : Type) where
  u : I
  v : I
  z : I
  uv : u ≠ v
  uz : u ≠ z
  vz : v ≠ z
  bu : Nat
  bv : Nat
  av : A → Nat → Prop
  ra : A → Nat
  st : S → Nat → Prop
  rs : S → Nat
  fit : Nat → Nat → Prop
  see : Nat → I → Prop
  dx : A ⊕ C → Nat
  dy : A ⊕ C → Nat
  da : A ⊕ C → A
  ds : A ⊕ C → S
  da_own : ∀ a, da (.inl a) = a
  av_ra : ∀ a, av a (ra a)
  av_near : ∀ {a x}, av a x → x ≤ bu ∧ (x = ra a ∨ x = ra a + 1 ∨ x + 1 = ra a)
  av_far : ∀ {a b x y}, av a x → av b y → x = y ∨ x = y + 1 ∨ y = x + 1 → a = b
  st_rs : ∀ s, st s (rs s)
  st_near : ∀ {s y}, st s y → y ≤ bv ∧ (y = rs s ∨ y = rs s + 1 ∨ y + 1 = rs s)
  st_far : ∀ {a b x y}, st a x → st b y → x = y ∨ x = y + 1 ∨ y = x + 1 → a = b
  fit_ra : ∀ a y, fit (ra a) y
  fit_rs : ∀ s x, fit x (rs s)
  see_ra : ∀ a w, see (ra a) w
  d_av : ∀ d, av (da d) (dx d) ∧ dx d ≠ ra (da d)
  d_st : ∀ d, st (ds d) (dy d) ∧ dy d ≠ rs (ds d)
  d_one : ∀ {d e}, dx d = dx e → dy d = dy e → d = e
  d_fit : ∀ d, fit (dx d) (dy d)
  d_see : ∀ d w, see (dx d) w

namespace Cross
variable {I A S C : Type} (K : Cross I A S C)

/-- The legal poses. -/
structure Legal (p : I → Nat) : Prop where
  hu : p K.u ≤ K.bu
  hv : p K.v ≤ K.bv
  hw : ∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w ≤ 1
  fit : K.fit (p K.u) (p K.v)
  see : ∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = 1 → K.see (p K.u) w
  latch : (p K.z = 0 ∧ ∃ a, K.av a (p K.u)) ∨ (p K.z = 2 ∧ ∃ s, K.st s (p K.v)) ∨
    (p K.z = 1 ∧ (∃ d, p K.u = K.dx d ∧ p K.v = K.dy d) ∧
      ∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = 1)

/-- The pose with the rulers at `x` and `y`, the latch at `z` and all flags at `f`. -/
def pose [DecidableEq I] (x y z f : Nat) : I → Nat := fun i =>
  if i = K.u then x else if i = K.v then y else if i = K.z then z else f

section
variable [DecidableEq I] {K} {x y z f : Nat}

theorem pose_u : K.pose x y z f K.u = x := if_pos rfl
theorem pose_v : K.pose x y z f K.v = y := by
  unfold pose; rw [if_neg (Ne.symm K.uv), if_pos rfl]
theorem pose_z : K.pose x y z f K.z = z := by
  unfold pose; rw [if_neg (Ne.symm K.uz), if_neg (Ne.symm K.vz), if_pos rfl]
theorem pose_w {w : I} (a : w ≠ K.u) (b : w ≠ K.v) (c : w ≠ K.z) : K.pose x y z f w = f := by
  unfold pose; rw [if_neg a, if_neg b, if_neg c]

theorem pose_ext {p : I → Nat} (a : p K.u = x) (b : p K.v = y) (c : p K.z = z)
    (d : ∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = f) : p = K.pose x y z f := by
  funext i
  by_cases h : i = K.u
  · rw [h, pose_u, a]
  by_cases h' : i = K.v
  · rw [h', pose_v, b]
  by_cases h'' : i = K.z
  · rw [h'', pose_z, c]
  rw [pose_w h h' h'', d i h h' h'']

theorem pose_latch (z' : Nat) (h : z' = z + 1 ∨ z = z' + 1) :
    Step (K.pose x y z f) (K.pose x y z' f) := by
  refine ⟨K.z, by rw [pose_z, pose_z]; exact h, ?_⟩
  intro j ne
  unfold pose
  rw [if_neg ne, if_neg ne]

/-- The lower strip of an avenue. -/
def low (K : Cross I A S C) (a : A) (p : I → Nat) : Prop := K.Legal p ∧ p K.z = 0 ∧ K.av a (p K.u)

/-- The upper strip of a street. -/
def high (K : Cross I A S C) (s : S) (p : I → Nat) : Prop := K.Legal p ∧ p K.z = 2 ∧ K.st s (p K.v)

theorem low_simple (bars : List I) (every : ∀ i, i ∈ bars) (a : A) : Simple Step (K.low a) := by
  have ra := (K.av_near (K.av_ra a)).1
  have back : ∀ {p : I → Nat}, p K.u ≤ K.bu → p K.v ≤ K.bv →
      (∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w ≤ 1) → K.fit (p K.u) (p K.v) →
      (∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = 1 → K.see (p K.u) w) → p K.z = 0 →
      K.av a (p K.u) → K.low a p := fun h1 h2 h3 h4 h5 h6 h7 =>
    ⟨⟨h1, h2, h3, h4, h5, Or.inl ⟨h6, a, h7⟩⟩, h6, h7⟩
  refine simple_of_home bars every (t := K.pose (K.ra a) 0 0 0) ?_ ?_ ?_
  · refine back ?_ ?_ ?_ ?_ ?_ pose_z ?_
    · rw [pose_u]; exact ra
    · rw [pose_v]; exact Nat.zero_le _
    · intro w a b c; rw [pose_w a b c]; exact Nat.zero_le _
    · rw [pose_u]; exact K.fit_ra a _
    · intro w a b c e; rw [pose_w a b c] at e; omega
    · rw [pose_u]; exact K.av_ra a
  · rintro p ⟨l, z0, h⟩ ne
    by_cases e : p K.u = K.ra a
    · -- the ruler is at an open place, so every other bar goes down
      have : ∃ i, i ≠ K.u ∧ i ≠ K.z ∧ p i ≠ 0 := by
        refine Classical.byContradiction fun no => ne ?_
        have zero : ∀ i, i ≠ K.u → i ≠ K.z → p i = 0 := fun i a b =>
          Classical.byContradiction fun c => no ⟨i, a, b, c⟩
        exact pose_ext e (zero _ (Ne.symm K.uv) K.vz) z0 fun w a _ c => zero w a c
      obtain ⟨i, iu, iz, pos⟩ := this
      have t0 : K.pose (K.ra a) 0 0 0 i = 0 := by
        unfold pose; rw [if_neg iu, if_neg iz]; split <;> rfl
      refine ⟨i, by rw [t0]; exact pos, ?_⟩
      rw [t0]
      have n := near_or pos
      have pu : put i (near (p i) 0) p K.u = p K.u := put_other (Ne.symm iu) _ _
      have pz : put i (near (p i) 0) p K.z = p K.z := put_other (Ne.symm iz) _ _
      have le : ∀ j, put i (near (p i) 0) p j ≤ p j := by
        intro j
        by_cases h : j = i
        · subst h; rw [put_at]; omega
        · rw [put_other h]; exact Nat.le_refl _
      refine back ?_ ?_ ?_ ?_ ?_ (pz.trans z0) ?_
      · rw [pu]; exact l.hu
      · exact Nat.le_trans (le _) l.hv
      · intro w a b c; exact Nat.le_trans (le _) (l.hw w a b c)
      · rw [pu, e]; exact K.fit_ra a _
      · intro w _ _ _ _; rw [pu, e]; exact K.see_ra a _
      · rw [pu]; exact h
    · refine ⟨K.u, by rw [pose_u]; exact e, ?_⟩
      rw [pose_u]
      have n := near_or e
      have m := (K.av_near h).2
      have e' : near (p K.u) (K.ra a) = K.ra a := by omega
      rw [e']
      have o : ∀ j, j ≠ K.u → put K.u (K.ra a) p j = p j := fun j h => put_other h _ _
      refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [put_at]; exact ra
      · rw [o _ (Ne.symm K.uv)]; exact l.hv
      · intro w a b c; rw [o w a]; exact l.hw w a b c
      · rw [put_at]; exact K.fit_ra a _
      · intro w _ _ _ _; rw [put_at]; exact K.see_ra a _
      · rw [o _ (Ne.symm K.uz)]; exact z0
      · rw [put_at]; exact K.av_ra a
  · rintro p i j ⟨_, z0, h⟩ ne hi hj si sj
    have iz : i ≠ K.z := by rintro rfl; rw [pose_z] at hi; exact hi z0
    -- it is enough to check each pair of bars
    have val : ∀ k, k ≠ i → put i (near (p i) (K.pose (K.ra a) 0 0 0 i))
        (put j (near (p j) (K.pose (K.ra a) 0 0 0 j)) p) k =
        put j (near (p j) (K.pose (K.ra a) 0 0 0 j)) p k := fun k h => put_other h _ _
    have val' : ∀ k, k ≠ j → put i (near (p i) (K.pose (K.ra a) 0 0 0 i))
        (put j (near (p j) (K.pose (K.ra a) 0 0 0 j)) p) k =
        put i (near (p i) (K.pose (K.ra a) 0 0 0 i)) p k := by
      intro k h
      rw [put_comm ne]; exact put_other h _ _
    have one : ∀ k, (k ≠ i) ∨ k ≠ j := fun k =>
      Classical.byContradiction fun h => by
        have h1 : k = i := Classical.byContradiction fun a => h (Or.inl a)
        have h2 : k = j := Classical.byContradiction fun a => h (Or.inr a)
        exact ne (h1.symm.trans h2)
    have rau : ∀ k, k = K.u → p k ≠ K.pose (K.ra a) 0 0 0 k →
        near (p k) (K.pose (K.ra a) 0 0 0 k) = K.ra a := by
      rintro _ rfl n
      rw [pose_u] at n ⊢
      have := near_or n
      have m := (K.av_near h).2
      omega
    have opens : i = K.u ∨ j = K.u → put i (near (p i) (K.pose (K.ra a) 0 0 0 i))
        (put j (near (p j) (K.pose (K.ra a) 0 0 0 j)) p) K.u = K.ra a := by
      rintro (h | h)
      · rw [val' _ (by rw [← h]; exact ne), ← h, put_at]; exact rau i h hi
      · rw [val _ (by rw [← h]; exact Ne.symm ne), ← h, put_at]; exact rau j h hj
    refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rcases one K.u with h | h
      · rw [val _ h]; exact sj.1.hu
      · rw [val' _ h]; exact si.1.hu
    · rcases one K.v with h | h
      · rw [val _ h]; exact sj.1.hv
      · rw [val' _ h]; exact si.1.hv
    · intro w a b c
      rcases one w with h | h
      · rw [val _ h]; exact sj.1.hw w a b c
      · rw [val' _ h]; exact si.1.hw w a b c
    · by_cases h : i = K.u ∨ j = K.u
      · rw [opens h]; exact K.fit_ra a _
      · have iu : K.u ≠ i := fun e => h (Or.inl e.symm)
        have ju : K.u ≠ j := fun e => h (Or.inr e.symm)
        rcases one K.v with h | h
        · rw [val _ h, val _ iu]; exact sj.1.fit
        · rw [val' _ h, val' _ ju]; exact si.1.fit
    · intro w a b c e
      by_cases h : i = K.u ∨ j = K.u
      · rw [opens h]; exact K.see_ra _ _
      · have iu : K.u ≠ i := fun e => h (Or.inl e.symm)
        have ju : K.u ≠ j := fun e => h (Or.inr e.symm)
        rcases one w with h | h
        · rw [val _ h] at e; rw [val _ iu]; exact sj.1.see w a b c e
        · rw [val' _ h] at e; rw [val' _ ju]; exact si.1.see w a b c e
    · rw [val _ (Ne.symm iz)]; exact sj.2.1
    · rcases one K.u with h | h
      · rw [val _ h]; exact sj.2.2
      · rw [val' _ h]; exact si.2.2

theorem high_simple (bars : List I) (every : ∀ i, i ∈ bars) (s : S) : Simple Step (K.high s) := by
  have rs := (K.st_near (K.st_rs s)).1
  have back : ∀ {p : I → Nat}, p K.u ≤ K.bu → p K.v ≤ K.bv →
      (∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w ≤ 1) → K.fit (p K.u) (p K.v) →
      (∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = 1 → K.see (p K.u) w) → p K.z = 2 →
      K.st s (p K.v) → K.high s p := fun h1 h2 h3 h4 h5 h6 h7 =>
    ⟨⟨h1, h2, h3, h4, h5, Or.inr (Or.inl ⟨h6, s, h7⟩)⟩, h6, h7⟩
  have goal_w : ∀ {w}, w ≠ K.u → w ≠ K.v → w ≠ K.z → K.pose 0 (K.rs s) 2 0 w = 0 := pose_w
  refine simple_of_home bars every (t := K.pose 0 (K.rs s) 2 0) ?_ ?_ ?_
  · refine back ?_ ?_ ?_ ?_ ?_ pose_z ?_
    · rw [pose_u]; exact Nat.zero_le _
    · rw [pose_v]; exact rs
    · intro w a b c; rw [pose_w a b c]; exact Nat.zero_le _
    · rw [pose_v]; exact K.fit_rs s _
    · intro w a b c e; rw [pose_w a b c] at e; omega
    · rw [pose_v]; exact K.st_rs s
  · rintro p ⟨l, z0, h⟩ ne
    by_cases flag : ∃ w, w ≠ K.u ∧ w ≠ K.v ∧ w ≠ K.z ∧ p w ≠ 0
    · -- first all flags go down
      obtain ⟨i, iu, iv, iz, pos⟩ := flag
      refine ⟨i, by rw [goal_w iu iv iz]; exact pos, ?_⟩
      rw [goal_w iu iv iz]
      have n := near_or pos
      have o : ∀ j, j ≠ i → put i (near (p i) 0) p j = p j := fun j h => put_other h _ _
      have i1 := l.hw i iu iv iz
      refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o _ (Ne.symm iu)]; exact l.hu
      · rw [o _ (Ne.symm iv)]; exact l.hv
      · intro w a b c
        by_cases h : w = i
        · subst h; rw [put_at]; omega
        · rw [o w h]; exact l.hw w a b c
      · rw [o _ (Ne.symm iu), o _ (Ne.symm iv)]; exact l.fit
      · intro w a b c e
        rw [o _ (Ne.symm iu)]
        by_cases h : w = i
        · subst h; rw [put_at] at e; omega
        · rw [o w h] at e; exact l.see w a b c e
      · rw [o _ (Ne.symm iz)]; exact z0
      · rw [o _ (Ne.symm iv)]; exact h
    · have down : ∀ w, w ≠ K.u → w ≠ K.v → w ≠ K.z → p w = 0 := fun w a b c =>
        Classical.byContradiction fun d => flag ⟨w, a, b, c, d⟩
      by_cases e : p K.v = K.rs s
      · have pos : p K.u ≠ 0 := fun e' => ne (pose_ext e' e z0 down)
        refine ⟨K.u, by rw [pose_u]; exact pos, ?_⟩
        rw [pose_u]
        have n := near_or pos
        have o : ∀ j, j ≠ K.u → put K.u (near (p K.u) 0) p j = p j := fun j h => put_other h _ _
        refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [put_at]; have := l.hu; omega
        · rw [o _ (Ne.symm K.uv)]; exact l.hv
        · intro w a b c; rw [o w a]; exact l.hw w a b c
        · rw [o _ (Ne.symm K.uv), e]; exact K.fit_rs s _
        · intro w a b c e; rw [o w a, down w a b c] at e; omega
        · rw [o _ (Ne.symm K.uz)]; exact z0
        · rw [o _ (Ne.symm K.uv)]; exact h
      · refine ⟨K.v, by rw [pose_v]; exact e, ?_⟩
        rw [pose_v]
        have n := near_or e
        have m := (K.st_near h).2
        have e' : near (p K.v) (K.rs s) = K.rs s := by omega
        rw [e']
        have o : ∀ j, j ≠ K.v → put K.v (K.rs s) p j = p j := fun j h => put_other h _ _
        refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [o _ K.uv]; exact l.hu
        · rw [put_at]; exact rs
        · intro w a b c; rw [o w b]; exact l.hw w a b c
        · rw [put_at]; exact K.fit_rs s _
        · intro w a b c e; rw [o w b, down w a b c] at e; omega
        · rw [o _ (Ne.symm K.vz)]; exact z0
        · rw [put_at]; exact K.st_rs s
  · rintro p i j ⟨l, z0, h⟩ ne hi hj si sj
    have iz : i ≠ K.z := by rintro rfl; rw [pose_z] at hi; exact hi z0
    have jz : j ≠ K.z := by rintro rfl; rw [pose_z] at hj; exact hj z0
    have val : ∀ k, k ≠ i → put i (near (p i) (K.pose 0 (K.rs s) 2 0 i))
        (put j (near (p j) (K.pose 0 (K.rs s) 2 0 j)) p) k =
        put j (near (p j) (K.pose 0 (K.rs s) 2 0 j)) p k := fun k h => put_other h _ _
    have val' : ∀ k, k ≠ j → put i (near (p i) (K.pose 0 (K.rs s) 2 0 i))
        (put j (near (p j) (K.pose 0 (K.rs s) 2 0 j)) p) k =
        put i (near (p i) (K.pose 0 (K.rs s) 2 0 i)) p k := by
      intro k h
      rw [put_comm ne]; exact put_other h _ _
    have one : ∀ k, (k ≠ i) ∨ k ≠ j := fun k =>
      Classical.byContradiction fun h => by
        have h1 : k = i := Classical.byContradiction fun a => h (Or.inl a)
        have h2 : k = j := Classical.byContradiction fun a => h (Or.inr a)
        exact ne (h1.symm.trans h2)
    have rsv : ∀ k, k = K.v → p k ≠ K.pose 0 (K.rs s) 2 0 k →
        near (p k) (K.pose 0 (K.rs s) 2 0 k) = K.rs s := by
      rintro _ rfl n
      rw [pose_v] at n ⊢
      have := near_or n
      have m := (K.st_near h).2
      omega
    have opens : i = K.v ∨ j = K.v → put i (near (p i) (K.pose 0 (K.rs s) 2 0 i))
        (put j (near (p j) (K.pose 0 (K.rs s) 2 0 j)) p) K.v = K.rs s := by
      rintro (h | h)
      · rw [val' _ (by rw [← h]; exact ne), ← h, put_at]; exact rsv i h hi
      · rw [val _ (by rw [← h]; exact Ne.symm ne), ← h, put_at]; exact rsv j h hj
    -- a flag that moves goes down
    have falls : ∀ k, k ≠ K.u → k ≠ K.v → k ≠ K.z → p k ≠ K.pose 0 (K.rs s) 2 0 k →
        near (p k) (K.pose 0 (K.rs s) 2 0 k) ≠ 1 := by
      intro k a b c n
      rw [goal_w a b c] at n ⊢
      have := near_or n
      have := l.hw k a b c
      omega
    refine back ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rcases one K.u with h | h
      · rw [val _ h]; exact sj.1.hu
      · rw [val' _ h]; exact si.1.hu
    · rcases one K.v with h | h
      · rw [val _ h]; exact sj.1.hv
      · rw [val' _ h]; exact si.1.hv
    · intro w a b c
      rcases one w with h | h
      · rw [val _ h]; exact sj.1.hw w a b c
      · rw [val' _ h]; exact si.1.hw w a b c
    · by_cases h : i = K.v ∨ j = K.v
      · rw [opens h]; exact K.fit_rs s _
      · have iu : K.v ≠ i := fun e => h (Or.inl e.symm)
        have ju : K.v ≠ j := fun e => h (Or.inr e.symm)
        rcases one K.u with h | h
        · rw [val _ h, val _ iu]; exact sj.1.fit
        · rw [val' _ h, val' _ ju]; exact si.1.fit
    · intro w a b c e
      have wi : w ≠ i := by
        rintro rfl; rw [put_at] at e; exact falls w a b c hi e
      have wj : w ≠ j := by
        rintro rfl; rw [put_comm ne, put_at] at e
        exact falls w a b c hj e
      rcases one K.u with h | h
      · rw [val _ wi] at e; rw [val _ h]; exact sj.1.see w a b c e
      · rw [val' _ wj] at e; rw [val' _ h]; exact si.1.see w a b c e
    · rw [val _ (Ne.symm iz)]; exact sj.2.1
    · rcases one K.v with h | h
      · rw [val _ h]; exact sj.2.2
      · rw [val' _ h]; exact si.2.2

theorem pose_legal (d : A ⊕ C) {z : Nat} (h : z ≤ 2) : K.Legal (K.pose (K.dx d) (K.dy d) z 1) where
  hu := by rw [pose_u]; exact (K.av_near (K.d_av d).1).1
  hv := by rw [pose_v]; exact (K.st_near (K.d_st d).1).1
  hw := fun w a b c => by rw [pose_w a b c]; exact Nat.le_refl _
  fit := by rw [pose_u, pose_v]; exact K.d_fit d
  see := fun w _ _ _ _ => by rw [pose_u]; exact K.d_see d w
  latch := by
    rw [pose_u, pose_v, pose_z]
    have : z = 0 ∨ z = 2 ∨ z = 1 := by omega
    rcases this with h | h | h
    · exact Or.inl ⟨h, _, (K.d_av d).1⟩
    · exact Or.inr (Or.inl ⟨h, _, (K.d_st d).1⟩)
    · exact Or.inr (Or.inr ⟨h, ⟨d, rfl, rfl⟩, fun w a b c => pose_w a b c⟩)

/-- A step that moves the latch to or from a door moves nothing else. -/
theorem beside_door {p : I → Nat} {d : A ⊕ C} {k : Nat} (hz : p K.z = k) (k1 : k ≠ 1)
    (s : Step p (K.pose (K.dx d) (K.dy d) 1 1)) : p = K.pose (K.dx d) (K.dy d) k 1 := by
  obtain ⟨i, s⟩ := s
  have e : i = K.z := by
    refine Classical.byContradiction fun h => k1 ?_
    have := s.rest K.z (Ne.symm h)
    rw [pose_z] at this
    omega
  subst e
  refine pose_ext ?_ ?_ hz ?_
  · have := s.rest K.u K.uz; rw [pose_u] at this; exact this.symm
  · have := s.rest K.v K.vz; rw [pose_v] at this; exact this.symm
  · intro w a b c; have := s.rest w c; rw [pose_w a b c] at this; exact this.symm

theorem pose_one {d e : A ⊕ C}
    (h : K.pose (K.dx d) (K.dy d) z f = K.pose (K.dx e) (K.dy e) z f) : d = e := by
  refine K.d_one ?_ ?_
  · have := congrFun h K.u; rwa [pose_u, pose_u] at this
  · have := congrFun h K.v; rwa [pose_v, pose_v] at this

/-- No step leads from a door to another door. -/
theorem door_far : ∀ d e : A ⊕ C,
    ¬ Step (K.pose (K.dx d) (K.dy d) 1 1) (K.pose (K.dx e) (K.dy e) 1 1) := by
    rintro d e ⟨i, s⟩
    have one := s.one
    by_cases hu : i = K.u
    · subst hu
      rw [pose_u, pose_u] at one
      obtain ⟨a1, n1⟩ := K.d_av d
      obtain ⟨a2, n2⟩ := K.d_av e
      have := K.av_far a1 a2 (by omega)
      have m1 := (K.av_near a1).2
      have m2 := (K.av_near a2).2
      rw [this] at n1 m1
      omega
    by_cases hv : i = K.v
    · subst hv
      rw [pose_v, pose_v] at one
      obtain ⟨a1, n1⟩ := K.d_st d
      obtain ⟨a2, n2⟩ := K.d_st e
      have := K.st_far a1 a2 (by omega)
      have m1 := (K.st_near a1).2
      have m2 := (K.st_near a2).2
      rw [this] at n1 m1
      omega
    by_cases hz : i = K.z
    · subst hz; rw [pose_z, pose_z] at one; omega
    · rw [pose_w hu hv hz, pose_w hu hv hz] at one; omega

variable (K)

/-- Rulers, latch and flags form a junction. -/
def junction (bars : List I) (every : ∀ i, i ∈ bars) : Junction Step K.Legal A S C where
  L := K.low
  H := K.high
  D := fun d => K.pose (K.dx d) (K.dy d) 1 1
  lo := fun d => K.pose (K.dx d) (K.dy d) 0 1
  hi := fun d => K.pose (K.dx d) (K.dy d) 2 1
  av := K.da
  st := K.ds
  lev := fun p => p K.z
  own := K.da_own
  L_legal := fun h => h.1
  H_legal := fun h => h.1
  D_legal := fun d => pose_legal d (by omega)
  cover := by
    intro p h
    rcases h.latch with ⟨z, a, e⟩ | ⟨z, s, e⟩ | ⟨z, ⟨d, e, e'⟩, f⟩
    · exact Or.inl ⟨a, h, z, e⟩
    · exact Or.inr (Or.inl ⟨s, h, z, e⟩)
    · exact Or.inr (Or.inr ⟨d, pose_ext e e' z f⟩)
  L_simple := low_simple bars every
  H_simple := high_simple bars every
  lo_mem := fun d => ⟨pose_legal d (by omega), pose_z, by
    show K.av _ (K.pose (K.dx d) (K.dy d) 0 1 K.u); rw [pose_u]; exact (K.d_av d).1⟩
  hi_mem := fun d => ⟨pose_legal d (by omega), pose_z, by
    show K.st _ (K.pose (K.dx d) (K.dy d) 2 1 K.v); rw [pose_v]; exact (K.d_st d).1⟩
  lo_adj := fun d => pose_latch 0 (Or.inr rfl)
  hi_adj := fun d => pose_latch 2 (Or.inl rfl)
  L_lev := fun h => h.2.1
  D_lev := fun d => pose_z
  H_lev := fun h => h.2.1
  lev_adj := by
    rintro p q ⟨i, s⟩
    show q K.z ≤ p K.z + 1
    by_cases h : K.z = i
    · have := s.one; rw [h]; omega
    · rw [s.rest _ h]; omega
  L_one := fun h k => K.av_far h.2.2 k.2.2 (Or.inl rfl)
  H_one := fun h k => K.st_far h.2.2 k.2.2 (Or.inl rfl)
  L_far := by
    rintro a b p q h k ⟨i, s⟩
    refine K.av_far h.2.2 k.2.2 ?_
    by_cases e : K.u = i
    · have := s.one; rw [e]; omega
    · rw [s.rest _ e]; exact Or.inl rfl
  H_far := by
    rintro a b p q h k ⟨i, s⟩
    refine K.st_far h.2.2 k.2.2 ?_
    by_cases e : K.v = i
    · have := s.one; rw [e]; omega
    · rw [s.rest _ e]; exact Or.inl rfl
  D_one := pose_one
  D_far := door_far
  L_D := fun h s => beside_door h.2.1 (by decide) s
  H_D := fun h s => beside_door h.2.1 (by decide) s
  lo_one := pose_one

/-- The graph that the machine plays. The corridor `c` leads from the street of its avenue to its
own street. -/
theorem plays (bars : List I) (every : ∀ i, i ∈ bars) :
    ∃ R : Reading Step K.Legal ⟨S, C, fun c => K.ds (.inl (K.da (.inr c))), fun c => K.ds (.inr c)⟩,
      R.Exact ∧
      (∀ s p, R.cells (.station s) p → (p K.z = 2 ∧ K.st s (p K.v)) ∨
        (∃ a, K.ds (.inl a) = s ∧ p K.z = 0 ∧ K.av a (p K.u)) ∨
        ∃ a, K.ds (.inl a) = s ∧ p = K.pose (K.dx (.inl a)) (K.dy (.inl a)) 1 1) ∧
      ∀ c p, R.cells (.corridor c) p → p = K.pose (K.dx (.inr c)) (K.dy (.inr c)) 1 1 := by
  refine ⟨(K.junction bars every).reading Step.symm, Junction.exact _ Step.symm Step.irr, ?_, ?_⟩
  · rintro s p (h | ⟨⟨a, e⟩, h | h⟩)
    · exact Or.inl h.2
    · exact Or.inr (Or.inl ⟨a, e, h.2⟩)
    · exact Or.inr (Or.inr ⟨a, e, h⟩)
  · intro c p h; exact h

end
end Cross

/-! ## Bars that remember answers in copies of their track -/

section Share
variable {I : Type} [DecidableEq I] (owner : Nat → I)

/-- How many of the marks `0, ..., m-1` belong to bar `i`. -/
def share (i : I) : Nat → Nat
  | 0 => 0
  | m + 1 => share i m + if owner m = i then 1 else 0

/-- The answer to mark `k` on copy number `c` of its bar. The last mark of a bar is the last
binary digit of the number. -/
def bit (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, c => if k = m then c % 2 == 1 else if owner m = owner k then bit k m (c / 2) else bit k m c

variable {owner}

/-- Every list of answers belongs to some choice of copies. -/
theorem copies_some (w : Nat → Bool) : ∀ m, ∃ c : I → Nat, (∀ i, c i < 2 ^ share owner i m) ∧
    ∀ k, k < m → bit owner k m (c (owner k)) = w k
  | 0 => ⟨fun _ => 0, fun _ => Nat.pos_of_ne_zero (by simp [share]), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨c, low, has⟩ := copies_some w m
    refine ⟨fun i => if owner m = i then 2 * c i + (if w m then 1 else 0) else c i, ?_, ?_⟩
    · intro i
      have := low i
      unfold share
      by_cases h : owner m = i
      · simp only [if_pos h, Nat.pow_succ]; split <;> omega
      · simp only [if_neg h]; exact this
    · intro k hk
      unfold bit
      by_cases e : k = m
      · subst e
        rw [if_pos rfl]
        dsimp only
        rw [if_pos rfl]
        cases w k
        · simp only [Bool.false_eq_true, if_false]
          have : (2 * c (owner k) + 0) % 2 = 0 := by omega
          rw [this]; rfl
        · simp only [if_true]
          have : (2 * c (owner k) + 1) % 2 = 1 := by omega
          rw [this]; rfl
      · rw [if_neg e]
        have := has k (by omega)
        by_cases h : owner m = owner k
        · rw [if_pos h]
          dsimp only
          rw [if_pos h]
          have e' : (2 * c (owner k) + (if w m then 1 else 0)) / 2 = c (owner k) := by
            split <;> omega
          rw [e']; exact this
        · rw [if_neg h]
          dsimp only
          rw [if_neg h]; exact this

/-- Different choices of copies give different answers. -/
theorem copies_one : ∀ (m : Nat) (c d : I → Nat), (∀ i, c i < 2 ^ share owner i m) →
    (∀ i, d i < 2 ^ share owner i m) →
    (∀ k, k < m → bit owner k m (c (owner k)) = bit owner k m (d (owner k))) → c = d
  | 0, c, d, hc, hd, _ => by
    funext i
    have a := hc i
    have b := hd i
    simp only [share, Nat.pow_zero] at a b
    omega
  | m + 1, c, d, hc, hd, h => by
    have ih := copies_one m (fun i => if owner m = i then c i / 2 else c i)
      (fun i => if owner m = i then d i / 2 else d i) ?_ ?_ ?_
    · funext i
      have e := congrFun ih i
      by_cases o : owner m = i
      · simp only [if_pos o] at e
        have l := h m (Nat.lt_succ_self m)
        unfold bit at l
        rw [if_pos rfl, if_pos rfl, o] at l
        have : c i % 2 = d i % 2 := by
          have c2 := Nat.mod_two_eq_zero_or_one (c i)
          have d2 := Nat.mod_two_eq_zero_or_one (d i)
          rcases c2 with c2 | c2 <;> rcases d2 with d2 | d2 <;>
            first | exact c2.trans d2.symm | (rw [c2, d2] at l; exact absurd l (by decide))
        omega
      · simp only [if_neg o] at e; exact e
    · intro i
      have := hc i
      unfold share at this
      by_cases o : owner m = i
      · simp only [if_pos o, Nat.pow_succ] at this ⊢; omega
      · simp only [if_neg o] at this ⊢; exact this
    · intro i
      have := hd i
      unfold share at this
      by_cases o : owner m = i
      · simp only [if_pos o, Nat.pow_succ] at this ⊢; omega
      · simp only [if_neg o] at this ⊢; exact this
    · intro k hk
      have := h k (by omega)
      unfold bit at this
      have km : k ≠ m := by omega
      rw [if_neg km, if_neg km] at this
      by_cases o : owner m = owner k
      · simp only [if_pos o] at this ⊢; exact this
      · simp only [if_neg o] at this ⊢; exact this

end Share

/-- A machine with `m` marked contacts. The mark `k` is the pair of places `mark k i j a b` and
belongs to one of its two bars. -/
structure Marked (I : Type) where
  base : Machine I
  m : Nat
  mark : Nat → I → I → Nat → Nat → Prop
  owner : Nat → I
  own : ∀ {k i j a b}, mark k i j a b → owner k = i ∨ owner k = j

namespace Marked
variable {I : Type} (M : Marked I)

/-- The machine in which the mark `k` is open when `w k` is true and is a contact otherwise. -/
def opened (w : Nat → Bool) : Machine I where
  top := M.base.top
  ok i j a b := M.base.ok i j a b ∧ ∀ k, k < M.m → M.mark k i j a b → w k = true

/-- The places of one copy and the closed place behind it. -/
def size (i : I) : Nat := M.base.top i + 2

variable [DecidableEq I]

/-- The machine with copies. Nothing can be set on it. A bar with `t` marks has `2^t` copies of its
track, one behind the other, with a closed place between two copies. The number of the copy says
which of its marks are open. -/
def atlas : Machine I where
  top i := 2 ^ share M.owner i M.m * M.size i - 2
  ok i j x y := x % M.size i ≤ M.base.top i ∧ y % M.size j ≤ M.base.top j ∧
    M.base.ok i j (x % M.size i) (y % M.size j) ∧
    ∀ k, k < M.m → M.mark k i j (x % M.size i) (y % M.size j) →
      bit M.owner k M.m (if M.owner k = i then x / M.size i else y / M.size j) = true

/-- The answer that a pose remembers for the mark `k`. -/
def memory (p : I → Nat) (k : Nat) : Bool :=
  bit M.owner k M.m (p (M.owner k) / M.size (M.owner k))

/-- The legal poses that remember the answers `w`. -/
def part (w : Nat → Bool) (p : I → Nat) : Prop :=
  M.atlas.Legal p ∧ ∀ k, k < M.m → M.memory p k = w k

/-- Where the bars are on their copies. -/
def local' (p : I → Nat) : I → Nat := fun i => p i % M.size i

variable {M}

theorem residue (two : ∀ i : I, ∃ j, j ≠ i) {p : I → Nat} (h : M.atlas.Legal p) (i : I) :
    p i % M.size i ≤ M.base.top i := by
  obtain ⟨j, ne⟩ := two i
  exact (h.fit i j (Ne.symm ne)).1

/-- No bar leaves its copy. -/
theorem same_copy (two : ∀ i : I, ∃ j, j ≠ i) {p q : I → Nat} (hp : M.atlas.Legal p)
    (hq : M.atlas.Legal q) (s : Step p q) (i : I) : p i / M.size i = q i / M.size i := by
  obtain ⟨j, s⟩ := s
  have key : ∀ {x y T : Nat}, x % T + 1 < T → y = x + 1 → x / T = y / T := by
    intro x y T h e
    have a := Nat.div_add_mod x T
    have b : y = x % T + 1 + T * (x / T) := by omega
    rw [b, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h]; omega
  by_cases e : i = j
  · subst e
    have a := residue two hp i
    have b := residue two hq i
    rcases s.one with h | h
    · exact key (by unfold size at *; omega) h
    · exact (key (by unfold size at *; omega) h).symm
  · rw [s.rest i e]

theorem copy_lt {p : I → Nat} (h : M.atlas.Legal p) (i : I) :
    p i / M.size i < 2 ^ share M.owner i M.m := by
  have a := h.low i
  have b : 0 < 2 ^ share M.owner i M.m := Nat.pos_pow_of_pos _ (by decide)
  have c : 1 * M.size i ≤ 2 ^ share M.owner i M.m * M.size i := Nat.mul_le_mul_right _ b
  have d : M.size i = M.base.top i + 2 := rfl
  refine Nat.div_lt_of_lt_mul ?_
  rw [Nat.mul_comm]
  have a : p i ≤ 2 ^ share M.owner i M.m * M.size i - 2 := a
  omega

theorem part_cover {p : I → Nat} (h : M.atlas.Legal p) : M.part (M.memory p) p := ⟨h, fun _ _ => rfl⟩

theorem part_apart {w w' : Nat → Bool} {p : I → Nat} (h : M.part w p) (k : M.part w' p) :
    ∀ i, i < M.m → w i = w' i := fun i hi => (h.2 i hi).symm.trans (k.2 i hi)

/-- No step leads out of a part. -/
theorem part_closed (two : ∀ i : I, ∃ j, j ≠ i) {w : Nat → Bool} {p q : I → Nat} (h : M.part w p)
    (hq : M.atlas.Legal q) (s : Step p q) : M.part w q := by
  refine ⟨hq, fun k hk => ?_⟩
  rw [← h.2 k hk]
  unfold memory
  rw [same_copy two h.1 hq s]

/-- **The lemma of the note.** The part that remembers `w` is the machine in which exactly the
marks of `w` are open. -/
theorem part_twin (two : ∀ i : I, ∃ j, j ≠ i) (w : Nat → Bool) :
    ∃ g, Twin Step (M.part w) Step (M.opened w).Legal M.local' g := by
  obtain ⟨c, low, has⟩ := copies_some (owner := M.owner) w M.m
  have pos : ∀ i, 0 < M.size i := fun i => Nat.succ_pos _
  have copy : ∀ {p}, M.part w p → ∀ i, p i / M.size i = c i := by
    intro p h
    have := copies_one M.m (fun i => p i / M.size i) c (copy_lt h.1) low
      (fun k hk => (h.2 k hk).trans (has k hk).symm)
    exact fun i => congrFun this i
  have split : ∀ {p}, M.part w p → ∀ i, p i = M.size i * c i + M.local' p i := by
    intro p h i
    rw [← copy h i]; exact (Nat.div_add_mod _ _).symm
  have quot : ∀ {y : I → Nat}, (∀ i, y i ≤ M.base.top i) → ∀ i,
      (M.size i * c i + y i) % M.size i = y i ∧ (M.size i * c i + y i) / M.size i = c i := by
    intro y h i
    have lt : y i < M.size i := by have := h i; unfold size; omega
    rw [Nat.add_comm]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    · rw [Nat.add_mul_div_left _ _ (pos i), Nat.div_eq_of_lt lt, Nat.zero_add]
  have back : ∀ {y}, (M.opened w).Legal y → M.part w (fun i => M.size i * c i + y i) := by
    intro y h
    have q := quot h.low
    have mem : ∀ k, k < M.m → bit M.owner k M.m (c (M.owner k)) = w k := has
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have a : M.size i * (c i + 1) ≤ M.size i * 2 ^ share M.owner i M.m :=
        Nat.mul_le_mul_left _ (low i)
      have b := h.low i
      have b : y i ≤ M.base.top i := b
      have d : M.size i = M.base.top i + 2 := rfl
      show M.size i * c i + y i ≤ 2 ^ share M.owner i M.m * M.size i - 2
      rw [Nat.mul_comm (2 ^ _)]
      rw [Nat.mul_add, Nat.mul_one] at a
      omega
    · intro i j ne
      have f := h.fit i j ne
      show _ % _ ≤ _ ∧ _ % _ ≤ _ ∧ M.base.ok i j _ _ ∧ _
      rw [(q i).1, (q j).1, (q i).2, (q j).2]
      refine ⟨h.low i, h.low j, f.1, fun k hk mk => ?_⟩
      have := f.2 k hk mk
      rcases M.own mk with o | o
      · rw [if_pos o, ← o, mem k hk]; exact this
      · split
        · rename_i o'; rw [← o', mem k hk]; exact this
        · rw [← o, mem k hk]; exact this
    · intro k hk
      unfold memory
      rw [(q _).2]; exact mem k hk
  refine ⟨fun y i => M.size i * c i + y i, ?_, back, ?_, ?_, ?_⟩
  · intro p h
    refine ⟨fun i => residue two h.1 i, fun i j ne => ?_⟩
    have f := h.1.fit i j ne
    refine ⟨f.2.2.1, fun k hk mk => ?_⟩
    have b := f.2.2.2 k hk mk
    rw [← h.2 k hk]
    unfold memory
    rcases M.own mk with o | o
    · rw [if_pos o] at b; rw [o]; exact b
    · split at b
      · rename_i o'; rw [o']; exact b
      · rw [o]; exact b
  · intro p h
    funext i
    exact (split h i).symm
  · intro y h
    funext i
    exact (quot h.low i).1
  · intro p q hp hq
    have a := split hp
    have b := split hq
    constructor
    · rintro ⟨i, s⟩
      refine ⟨i, ?_, ?_⟩
      · have := s.one; rw [a i, b i] at this; omega
      · intro j ne; have := s.rest j ne; rw [a j, b j] at this; omega
    · rintro ⟨i, s⟩
      refine ⟨i, ?_, ?_⟩
      · have := s.one; rw [a i, b i]; omega
      · intro j ne; have := s.rest j ne; rw [a j, b j]; omega

end Marked

/-! ## Puzzles on named states and machines that hold all of them -/

/-- A pair of different states, the smaller one first. -/
structure Link (n : Nat) where
  lo : Fin n
  hi : Fin n
  lt : lo.val < hi.val

/-- A puzzle on the states `0, ..., n-1` says for each pair of states whether a move joins them.
There are no loops and no parallel moves. Two puzzles that differ only by the names of the states
are different. -/
abbrev Puzzle (n : Nat) := Link n → Bool

namespace Puzzle
variable {n : Nat} (A : Puzzle n)

/-- The puzzle as a graph. -/
def graph : Graph := ⟨Fin n, { e : Link n // A e = true }, fun e => e.1.lo, fun e => e.1.hi⟩

/-- The name of a place: a state, or the pair of states that a move joins. -/
def name : Place A.graph → Fin n ⊕ Link n
  | .station (i : Fin n) => .inl i
  | .corridor (e : { e : Link n // A e = true }) => .inr e.1

end Puzzle

/-- The set `P` of poses is the puzzle `A`, and `look` tells the place of every pose. The poses
split into one station for each state and one corridor for each move. A corridor meets the stations
of its two ends in one step each, and no other steps lead from place to place. Every place is
connected and every closed play in it can be shrunk across legal squares (`Reading.Exact`). -/
def Is {n : Nat} {I : Type} (P : (I → Nat) → Prop) (A : Puzzle n)
    (look : (I → Nat) → Fin n ⊕ Link n) : Prop :=
  ∃ R : Reading Step P A.graph, R.Exact ∧ ∀ q p, R.cells q p → look p = A.name q

/-- The legal poses of `M` fall into closed parts, exactly one for each puzzle on `n` named
states. No step leads from one part to another. `look A` names the places of the part of `A`. -/
def HoldsAll {n : Nat} {I : Type} (M : Machine I)
    (look : Puzzle n → (I → Nat) → Fin n ⊕ Link n) : Prop :=
  ∃ part : Puzzle n → (I → Nat) → Prop,
    (∀ A p, part A p → M.Legal p) ∧
    (∀ p, M.Legal p → ∃ A, part A p) ∧
    (∀ A B p, part A p → part B p → A = B) ∧
    (∀ A p q, part A p → M.Legal q → Step p q → part A q) ∧
    ∀ A, Is (part A) A (look A)

/-! ## The pairs of states have numbers -/

/-- The number of pairs of states. -/
def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

theorem twice_pairs : ∀ n, 2 * pairs n = n * (n - 1)
  | 0 => rfl
  | n + 1 => by
    have h := twice_pairs n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [pairs, Nat.add_sub_cancel] at h ⊢
      rw [Nat.add_mul, Nat.mul_add, h]
      simp only [Nat.mul_add, Nat.add_mul]
      omega

theorem pairs_eq (n : Nat) : pairs n = n * (n - 1) / 2 := by
  have := twice_pairs n; omega

theorem pairs_succ (n : Nat) : pairs (n + 1) = pairs n + n := rfl

theorem pairs_mono {a b : Nat} (h : a ≤ b) : pairs a ≤ pairs b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by rw [Nat.succ_eq_add_one, pairs_succ]; omega)

/-- The number of a pair. -/
def Link.num {n : Nat} (e : Link n) : Nat := pairs e.hi.val + e.lo.val

theorem Link.ext' {n : Nat} {e f : Link n} (h : e.lo.val = f.lo.val) (k : e.hi.val = f.hi.val) :
    e = f := by
  obtain ⟨a, b, _⟩ := e
  obtain ⟨c, d, _⟩ := f
  have h : a = c := Fin.ext h
  have k' : b = d := Fin.ext k
  clear k
  subst h; subst k'; rfl

theorem Link.num_lt {n : Nat} (e : Link n) : e.num < pairs n := by
  have a := e.lt
  have b : pairs (e.hi.val + 1) ≤ pairs n := pairs_mono e.hi.isLt
  rw [pairs_succ] at b
  unfold num
  omega

theorem Link.num_inj {n : Nat} {e f : Link n} (h : e.num = f.num) : e = f := by
  have a := e.lt
  have b := f.lt
  unfold num at h
  have step : ∀ {x y : Nat}, x < y → pairs x + x ≤ pairs y := fun {x y} h =>
    pairs_mono (a := x + 1) h
  rcases Nat.lt_trichotomy e.hi.val f.hi.val with k | k | k
  · have := step k; omega
  · rw [k] at h; exact Link.ext' (by omega) k
  · have := step k; omega

theorem Link.num_onto : ∀ {n k : Nat}, k < pairs n → ∃ e : Link n, e.num = k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    unfold pairs at h
    by_cases l : k < pairs n
    · obtain ⟨⟨a, b, c⟩, e⟩ := num_onto l
      exact ⟨⟨a.castSucc, b.castSucc, c⟩, e⟩
    · exact ⟨⟨⟨k - pairs n, by omega⟩, ⟨n, by omega⟩, by show k - pairs n < n; omega⟩,
        by show pairs n + (k - pairs n) = k; omega⟩

/-! ## Counting -/

open Classical in
theorem nodup_le {C : Type} : ∀ {l k : List C}, l.Nodup → (∀ x, x ∈ l → x ∈ k) →
    l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, nd, sub => by
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    have ha := sub a (List.mem_cons_self _ _)
    have h := nodup_le (k := k.erase a) nd fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact na hx)).2 (sub x (List.mem_cons_of_mem _ hx))
    have e := List.length_erase_of_mem ha
    have : 0 < k.length := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem nodup_map {C D : Type} (f : C → D) : ∀ {l : List C}, l.Nodup →
    (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, nd, inj => by
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map f nd fun x y hx hy =>
      inj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)⟩
    intro h
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    have := inj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self _ _) e
    exact na (this ▸ hb)

theorem nodup_range (n : Nat) : (List.range n).Nodup := List.nodup_range n

theorem split_length {C : Type} (p : C → Bool) : ∀ l : List C,
    (l.filter p).length + (l.filter fun c => !p c).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length p l
    cases h : p c
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp),
        List.length_cons, List.length_cons]
      omega

/-- The word `w` with the letter `b` at the place `m`. -/
def letter (m : Nat) (b : Bool) (w : Nat → Bool) : Nat → Bool := fun k => if k = m then b else w k

theorem letter_at (m b w) : letter m b w m = b := if_pos rfl
theorem letter_ne {m k : Nat} (h : k ≠ m) (b w) : letter m b w k = w k := if_neg h

open Classical in
/-- Every word `w` of `m` letters needs `n` names `F w i` and one more name `B w k` for each letter
that is on. If all these names are different, there are at least `2^m n + m 2^(m-1)` of them. -/
theorem names {C : Type} : ∀ (m n : Nat) (F B : (Nat → Bool) → Nat → C) (all : List C),
    (∀ w i, i < n → F w i ∈ all) → (∀ w k, k < m → w k = true → B w k ∈ all) →
    (∀ w w' i i', i < n → i' < n → F w i = F w' i' → (∀ k, k < m → w k = w' k) ∧ i = i') →
    (∀ w w' k k', k < m → k' < m → w k = true → w' k' = true → B w k = B w' k' →
      (∀ j, j < m → w j = w' j) ∧ k = k') →
    (∀ w w' i k, i < n → k < m → w' k = true → F w i ≠ B w' k) →
    2 ^ m * (2 * n + m) ≤ 2 * all.length
  | 0, n, F, _, all, hF, _, FF, _, _ => by
    have h := nodup_le (l := (List.range n).map (F fun _ => false)) (k := all)
      (nodup_map _ (nodup_range n) fun x y hx hy e =>
        (FF _ _ x y (List.mem_range.1 hx) (List.mem_range.1 hy) e).2)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hF _ i (List.mem_range.1 hi))
    rw [List.length_map, List.length_range] at h
    omega
  | m + 1, n, F, B, all, hF, hB, FF, BB, FB => by
    -- the names of the words whose last letter is off
    let p : C → Bool := fun c => decide
      ((∃ w i, i < n ∧ c = F (letter m false w) i) ∨
        ∃ w k, k < m ∧ w k = true ∧ c = B (letter m false w) k)
    have same : ∀ {b w w'}, (∀ k, k < m + 1 → letter m b w k = letter m b w' k) →
        ∀ k, k < m → w k = w' k := by
      intro b w w' h k hk
      have := h k (by omega)
      rwa [letter_ne (by omega), letter_ne (by omega)] at this
    have diff : ∀ {w w'}, ¬ ∀ k, k < m + 1 → letter m true w k = letter m false w' k := by
      intro w w' h
      have := h m (by omega)
      rw [letter_at, letter_at] at this
      exact Bool.noConfusion this
    have on : ∀ {b w k}, k < m → w k = true → letter m b w k = true := by
      intro b w k hk h; rw [letter_ne (by omega)]; exact h
    have h1 := names m n (fun w i => F (letter m false w) i) (fun w k => B (letter m false w) k)
      (all.filter p)
      (fun w i hi => List.mem_filter.2 ⟨hF _ i hi, decide_eq_true (Or.inl ⟨w, i, hi, rfl⟩)⟩)
      (fun w k hk h => List.mem_filter.2 ⟨hB _ k (by omega) (on hk h),
        decide_eq_true (Or.inr ⟨w, k, hk, h, rfl⟩)⟩)
      (fun w w' i i' hi hi' e => by
        have := FF _ _ i i' hi hi' e; exact ⟨same this.1, this.2⟩)
      (fun w w' k k' hk hk' h h' e => by
        have := BB _ _ k k' (by omega) (by omega) (on hk h) (on hk' h') e
        exact ⟨same this.1, this.2⟩)
      (fun w w' i k hi hk h => FB _ _ i k hi (by omega) (on hk h))
    -- a word whose last letter is on has one more name
    let F' : (Nat → Bool) → Nat → C := fun w i =>
      if i = n then B (letter m true w) m else F (letter m true w) i
    have top : ∀ w, letter m true w m = true := fun w => letter_at _ _ _
    have outF : ∀ w i, i < n → p (F (letter m true w) i) = false := by
      intro w i hi
      refine decide_eq_false ?_
      rintro (⟨w', j, hj, e⟩ | ⟨w', k, hk, h, e⟩)
      · exact diff (FF _ _ _ _ hi hj e).1
      · exact FB _ _ _ _ hi (by omega) (on hk h) e
    have outB : ∀ w k, k < m + 1 → letter m true w k = true → p (B (letter m true w) k) = false := by
      intro w k hk h
      refine decide_eq_false ?_
      rintro (⟨w', j, hj, e⟩ | ⟨w', k', hk', h', e⟩)
      · exact FB _ _ _ _ hj hk h e.symm
      · exact diff (BB _ _ _ _ hk (by omega) h (on hk' h') e).1
    have h2 := names m (n + 1) F' (fun w k => B (letter m true w) k) (all.filter fun c => !p c)
      (fun w i hi => by
        by_cases e : i = n
        · simp only [F', if_pos e]
          exact List.mem_filter.2 ⟨hB _ m (by omega) (top w), by rw [outB w m (by omega) (top w)]; rfl⟩
        · simp only [F', if_neg e]
          exact List.mem_filter.2 ⟨hF _ i (by omega), by rw [outF w i (by omega)]; rfl⟩)
      (fun w k hk h => List.mem_filter.2 ⟨hB _ k (by omega) (on hk h),
        by rw [outB w k (by omega) (on hk h)]; rfl⟩)
      (fun w w' i i' hi hi' e => by
        by_cases c : i = n <;> by_cases c' : i' = n
        · simp only [F', if_pos c, if_pos c'] at e
          exact ⟨same (BB _ _ m m (by omega) (by omega) (top w) (top w') e).1, c.trans c'.symm⟩
        · simp only [F', if_pos c, if_neg c'] at e
          exact absurd e.symm (FB _ _ i' m (by omega) (by omega) (top w))
        · simp only [F', if_neg c, if_pos c'] at e
          exact absurd e (FB _ _ i m (by omega) (by omega) (top w'))
        · simp only [F', if_neg c, if_neg c'] at e
          have := FF _ _ i i' (by omega) (by omega) e
          exact ⟨same this.1, this.2⟩)
      (fun w w' k k' hk hk' h h' e => by
        have := BB _ _ k k' (by omega) (by omega) (on hk h) (on hk' h') e
        exact ⟨same this.1, this.2⟩)
      (fun w w' i k hi hk h e => by
        by_cases c : i = n
        · simp only [F', if_pos c] at e
          have := (BB _ _ m k (by omega) (by omega) (top w) (on hk h) e).2
          omega
        · simp only [F', if_neg c] at e
          exact FB _ _ i k (by omega) (by omega) (on hk h) e)
    have h3 := split_length p all
    have e : 2 ^ (m + 1) * (2 * n + (m + 1)) = 2 ^ m * (2 * n + m) + 2 ^ m * (2 * (n + 1) + m) := by
      rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add]
      congr 1
      omega
    rw [e]
    omega

/-- The product of the numbers `l 0, ..., l (N-1)`. -/
def prod : ∀ N : Nat, (Fin N → Nat) → Nat
  | 0, _ => 1
  | N + 1, l => l 0 * prod N fun i => l i.succ

/-- A pose as one number. -/
def code : ∀ N : Nat, (Fin N → Nat) → (Fin N → Nat) → Nat
  | 0, _, _ => 0
  | N + 1, l, p => p 0 + l 0 * code N (fun i => l i.succ) fun i => p i.succ

theorem code_lt : ∀ {N : Nat} {l p : Fin N → Nat}, (∀ i, p i < l i) → code N l p < prod N l
  | 0, _, _, _ => Nat.one_pos
  | N + 1, l, p, h => by
    have ih := code_lt (l := fun i => l i.succ) (p := fun i => p i.succ) fun i => h i.succ
    have a := h 0
    have b := Nat.mul_le_mul_left (l 0) (Nat.succ_le_of_lt ih)
    unfold code prod
    rw [Nat.mul_succ] at b
    omega

theorem code_inj : ∀ {N : Nat} {l p q : Fin N → Nat}, (∀ i, p i < l i) → (∀ i, q i < l i) →
    code N l p = code N l q → p = q
  | 0, _, _, _, _, _, _ => by funext i; exact i.elim0
  | N + 1, l, p, q, hp, hq, h => by
    unfold code at h
    have a := hp 0
    have b := hq 0
    have m := congrArg (· % l 0) h
    have d := congrArg (· / l 0) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at m
    have pos : 0 < l 0 := by omega
    simp only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, Nat.zero_add] at d
    have ih := code_inj (l := fun i => l i.succ) (fun i => hp i.succ) (fun i => hq i.succ) d
    funext i
    refine Fin.cases m (fun j => congrFun ih j) i

theorem prod_le {l : Nat} : ∀ {N : Nat} {t : Fin N → Nat}, (∀ i, t i ≤ l) → prod N t ≤ l ^ N
  | 0, _, _ => Nat.le_refl _
  | N + 1, t, h => by
    have := Nat.mul_le_mul (h 0) (prod_le (t := fun i => t i.succ) fun i => h i.succ)
    rw [Nat.pow_succ, Nat.mul_comm (l ^ N)]
    exact this

open Classical in
/-- **The bars must remember the puzzle.** If the closed parts of a machine are all puzzles on `n`
named states, then it has at least `2^m (n + m/2)` poses, where `m = n (n-1) / 2`. Every puzzle
needs a pose for each state and for each move. -/
theorem poses_needed {N n : Nat} {M : Machine (Fin N)}
    {look : Puzzle n → (Fin N → Nat) → Fin n ⊕ Link n} (h : HoldsAll M look) :
    2 ^ (n * (n - 1) / 2) * (2 * n + n * (n - 1) / 2) ≤ 2 * prod N fun i => M.top i + 1 := by
  obtain ⟨part, legal, _, apart, _, is⟩ := h
  have st : ∀ (A : Puzzle n) (i : Fin n), ∃ p, part A p ∧ look A p = .inl i := by
    intro A i
    obtain ⟨R, ex, lk⟩ := is A
    obtain ⟨p, hp⟩ := (ex.simple (.station i)).some
    exact ⟨p, R.legal hp, lk _ _ hp⟩
  have co : ∀ (A : Puzzle n) (e : Link n), A e = true → ∃ p, part A p ∧ look A p = .inr e := by
    intro A e he
    obtain ⟨R, ex, lk⟩ := is A
    obtain ⟨p, hp⟩ := (ex.simple (.corridor ⟨e, he⟩)).some
    exact ⟨p, R.legal hp, lk _ _ hp⟩
  rw [← pairs_eq]
  let puz : (Nat → Bool) → Puzzle n := fun w e => w e.num
  let F : (Nat → Bool) → Nat → Option (Fin N → Nat) := fun w i =>
    if h : i < n then some (choose (st (puz w) ⟨i, h⟩)) else none
  let B : (Nat → Bool) → Nat → Option (Fin N → Nat) := fun w k =>
    if h : ∃ e : Link n, e.num = k ∧ puz w e = true then
      some (choose (co (puz w) (choose h) (choose_spec h).2)) else none
  let num : Option (Fin N → Nat) → Nat := fun o => match o with
    | some p => code N (fun i => M.top i + 1) p
    | none => 0
  have hF : ∀ w i (h : i < n), ∃ p, F w i = some p ∧ part (puz w) p ∧
      look (puz w) p = .inl ⟨i, h⟩ := by
    intro w i h
    exact ⟨_, dif_pos h, choose_spec (st (puz w) ⟨i, h⟩)⟩
  have hB : ∀ w k, k < pairs n → w k = true → ∃ p, B w k = some p ∧ part (puz w) p ∧
      ∃ e : Link n, e.num = k ∧ look (puz w) p = .inr e := by
    intro w k hk on
    have h : ∃ e : Link n, e.num = k ∧ puz w e = true := by
      obtain ⟨e, he⟩ := Link.num_onto hk
      exact ⟨e, he, by show w e.num = true; rw [he]; exact on⟩
    have s := choose_spec (co (puz w) (choose h) (choose_spec h).2)
    exact ⟨_, dif_pos h, s.1, _, (choose_spec h).1, s.2⟩
  have small : ∀ {A p}, part A p → ∀ i, p i < M.top i + 1 := fun h i =>
    Nat.lt_succ_of_le ((legal _ _ h).low i)
  have words : ∀ {w w' p}, part (puz w) p → part (puz w') p → ∀ k, k < pairs n → w k = w' k := by
    intro w w' p h h' k hk
    obtain ⟨e, rfl⟩ := Link.num_onto hk
    exact congrFun (apart _ _ _ h h') e
  have t := names (pairs n) n (fun w i => num (F w i)) (fun w k => num (B w k))
    (List.range (prod N fun i => M.top i + 1)) ?_ ?_ ?_ ?_ ?_
  · rwa [List.length_range] at t
  · intro w i hi
    obtain ⟨p, e, h, _⟩ := hF w i hi
    show num (F w i) ∈ _
    rw [e]; exact List.mem_range.2 (code_lt (small h))
  · intro w k hk on
    obtain ⟨p, e, h, _⟩ := hB w k hk on
    show num (B w k) ∈ _
    rw [e]; exact List.mem_range.2 (code_lt (small h))
  · intro w w' i i' hi hi' eq
    obtain ⟨p, e, h, l⟩ := hF w i hi
    obtain ⟨p', e', h', l'⟩ := hF w' i' hi'
    have eq : num (F w i) = num (F w' i') := eq
    rw [e, e'] at eq
    have := code_inj (small h) (small h') eq
    subst this
    have a := apart _ _ _ h h'
    rw [a, l'] at l
    exact ⟨words h h', (congrArg Fin.val (Sum.inl.inj l)).symm⟩
  · intro w w' k k' hk hk' on on' eq
    obtain ⟨p, e, h, x, hx, l⟩ := hB w k hk on
    obtain ⟨p', e', h', x', hx', l'⟩ := hB w' k' hk' on'
    have eq : num (B w k) = num (B w' k') := eq
    rw [e, e'] at eq
    have := code_inj (small h) (small h') eq
    subst this
    have a := apart _ _ _ h h'
    rw [a, l'] at l
    have := Sum.inr.inj l
    exact ⟨words h h', by rw [← hx, ← hx', this]⟩
  · intro w w' i k hi hk on eq
    obtain ⟨p, e, h, l⟩ := hF w i hi
    obtain ⟨p', e', h', x', _, l'⟩ := hB w' k hk on
    have eq : num (F w i) = num (B w' k) := eq
    rw [e, e'] at eq
    have := code_inj (small h) (small h') eq
    subst this
    have a := apart _ _ _ h h'
    rw [a, l'] at l
    exact Sum.noConfusion l

/-! ## From marks to puzzles -/

section Answers
variable {n : Nat} {I : Type}

theorem Is.twin {P : (I → Nat) → Prop} {J : Type} {Q : (J → Nat) → Prop} {A : Puzzle n}
    {look : (J → Nat) → Fin n ⊕ Link n} {f : (I → Nat) → J → Nat} {g}
    (t : Twin Step P Step Q f g) (h : Is Q A look) : Is P A fun p => look (f p) := by
  obtain ⟨R, ex, lk⟩ := h
  exact ⟨t.reading R, t.exact ex, fun q p hp => lk q _ hp.2⟩

open Classical in
/-- The puzzle `A` as a list of answers. -/
noncomputable def answers (A : Puzzle n) (k : Nat) : Bool := decide (∃ e : Link n, e.num = k ∧ A e = true)

open Classical in
theorem answers_num (A : Puzzle n) (e : Link n) : answers A e.num = A e := by
  unfold answers
  cases h : A e with
  | true => exact decide_eq_true ⟨e, rfl, h⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨f, hf, k⟩
    rw [Link.num_inj hf, h] at k
    exact Bool.noConfusion k

/-- If a machine with marks is every puzzle when its marks are opened as the puzzle says, then its
machine with copies holds all puzzles at once. -/
theorem holds_of_marks [DecidableEq I] (M : Marked I) (two : ∀ i : I, ∃ j, j ≠ i)
    (hm : M.m = pairs n) (look : (I → Nat) → Fin n ⊕ Link n)
    (h : ∀ A : Puzzle n, Is (M.opened (answers A)).Legal A look) :
    HoldsAll M.atlas fun _ p => look (M.local' p) := by
  refine ⟨fun A => M.part (answers A), fun _ _ h => h.1, ?_, ?_, fun _ _ _ h k s =>
    Marked.part_closed two h k s, ?_⟩
  · intro p hp
    refine ⟨fun e => M.memory p e.num, hp, fun k hk => ?_⟩
    rw [hm] at hk
    obtain ⟨e, rfl⟩ := Link.num_onto hk
    exact (answers_num (fun e => M.memory p e.num) e).symm
  · intro A B p hA hB
    funext e
    rw [← answers_num A, ← answers_num B]
    exact Marked.part_apart hA hB _ (by rw [hm]; exact e.num_lt)
  · intro A
    obtain ⟨g, t⟩ := Marked.part_twin two (answers A)
    exact (h A).twin t

/-- A bar owns at most `b` marks if they can be numbered below `b`. -/
theorem share_le [DecidableEq I] {owner : Nat → I} {i : I} {m b : Nat} (f : Nat → Nat)
    (low : ∀ k, k < m → owner k = i → f k < b)
    (inj : ∀ k l, k < m → l < m → owner k = i → owner l = i → f k = f l → k = l) :
    share owner i m ≤ b := by
  have len : ∀ m, share owner i m = ((List.range m).filter fun k => decide (owner k = i)).length := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold share
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : owner m = i
      · rw [if_pos h, List.filter_cons_of_pos (by simp [h])]; rfl
      · rw [if_neg h, List.filter_cons_of_neg (by simp [h])]; rfl
  have mem : ∀ {k}, k ∈ (List.range m).filter (fun k => decide (owner k = i)) →
      k < m ∧ owner k = i := by
    intro k h
    have := List.mem_filter.1 h
    exact ⟨List.mem_range.1 this.1, of_decide_eq_true this.2⟩
  have h := nodup_le (k := List.range b) (nodup_map f ((nodup_range m).filter _)
    fun x y hx hy e => inj x y (mem hx).1 (mem hy).1 (mem hx).2 (mem hy).2 e) (by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (low k (mem hk).1 (mem hk).2))
  rw [List.length_map, List.length_range] at h
  rw [len]; exact h

end Answers

/-! ## Any number of bars -/

section Many
variable {n N : Nat}

/-- The contacts between the two rulers. The first ruler has four places for each pair of states,
the second has three for each state. The mark before the open place of a pair fits the mark of the
smaller state, the mark behind it fits the mark of the larger state. -/
def Fit (n a b : Nat) : Prop := b % 3 = 1 → ∀ e : Link n,
  (a = 4 * e.num → b = 3 * e.lo.val + 1) ∧ (a = 4 * e.num + 2 → b = 3 * e.hi.val + 1)

/-- Two rulers (bars 0 and 1), a latch (bar 2) and `N - 3` flags. The corridor of the pair with
number `k` can be closed by bar `k % N`, whichever bar this is. -/
def many (n N : Nat) (hN : 3 ≤ N) : Marked (Fin N) where
  base := {
    top := fun i => if i.val = 0 then 4 * pairs n - 2 else if i.val = 1 then 3 * n - 2
      else if i.val = 2 then 2 else 1
    ok := fun i j a b =>
      (i.val = 0 → j.val = 1 → Fit n a b) ∧
      (i.val = 0 → j.val = 2 → (b = 0 → a % 4 ≠ 3) ∧ (b = 1 → a % 2 = 0)) ∧
      (i.val = 1 → j.val = 2 → (b = 2 → a % 3 ≠ 2) ∧ (b = 1 → a % 3 = 1)) ∧
      (i.val = 2 → 3 ≤ j.val → a = 1 → b = 1) }
  m := pairs n
  mark := fun k i j a b => i.val = 0 ∧ a = 4 * k + 2 ∧
    ((j.val = 1 ∧ b % 3 = 1 ∧ k % N = 1) ∨ (j.val = 2 ∧ b = 1 ∧ (k % N = 0 ∨ k % N = 2)) ∨
      (3 ≤ j.val ∧ b = 1 ∧ k % N = j.val))
  owner := fun k => ⟨k % N, Nat.mod_lt _ (by omega)⟩
  own := by
    rintro k i j a b ⟨h, _, ⟨h1, _, h2⟩ | ⟨h1, _, h2 | h2⟩ | ⟨_, _, h2⟩⟩
    · exact Or.inr (Fin.ext (h2.trans h1.symm))
    · exact Or.inl (Fin.ext (h2.trans h.symm))
    · exact Or.inr (Fin.ext (h2.trans h1.symm))
    · exact Or.inr (Fin.ext h2)

/-- The machine for one puzzle as two rulers, a latch and flags. -/
def manyCross (hN : 3 ≤ N) (A : Puzzle n) :
    Cross (Fin N) (Link n) (Fin n) { e : Link n // A e = true } where
  u := ⟨0, by omega⟩
  v := ⟨1, by omega⟩
  z := ⟨2, by omega⟩
  uv := fun h => by have := congrArg Fin.val h; simp only at this; omega
  uz := fun h => by have := congrArg Fin.val h; simp only at this; omega
  vz := fun h => by have := congrArg Fin.val h; simp only at this; omega
  bu := 4 * pairs n - 2
  bv := 3 * n - 2
  av := fun e x => x = 4 * e.num ∨ x = 4 * e.num + 1 ∨ x = 4 * e.num + 2
  ra := fun e => 4 * e.num + 1
  st := fun s y => y = 3 * s.val ∨ y = 3 * s.val + 1
  rs := fun s => 3 * s.val
  fit := fun x y => Fit n x y ∧ ∀ e : Link n, x = 4 * e.num + 2 → y % 3 = 1 → e.num % N = 1 → A e = true
  see := fun x j => ∀ e : Link n, x = 4 * e.num + 2 → e.num % N = j.val → A e = true
  dx := fun d => match d with
    | .inl e => 4 * e.num
    | .inr e => 4 * e.1.num + 2
  dy := fun d => match d with
    | .inl e => 3 * e.lo.val + 1
    | .inr e => 3 * e.1.hi.val + 1
  da := fun d => match d with
    | .inl e => e
    | .inr e => e.1
  ds := fun d => match d with
    | .inl e => e.lo
    | .inr e => e.1.hi
  da_own := fun _ => rfl
  av_ra := fun _ => Or.inr (Or.inl rfl)
  av_near := by intro e x h; dsimp only; have := e.num_lt; omega
  av_far := by intro a b x y h k l; exact Link.num_inj (by omega)
  st_rs := fun _ => Or.inl rfl
  st_near := by intro s y h; dsimp only; have := s.isLt; omega
  st_far := by intro a b x y h k l; exact Fin.ext (by omega)
  fit_ra := by
    intro e y
    exact ⟨fun _ f => ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩,
      fun f h => by simp only at h; omega⟩
  fit_rs := by
    intro s x
    exact ⟨fun h => by simp only at h; omega, fun f _ h => by simp only at h; omega⟩
  see_ra := by intro e w f h; simp only at h; omega
  d_av := by
    rintro (e | e)
    · exact ⟨Or.inl rfl, by show 4 * e.num ≠ 4 * e.num + 1; omega⟩
    · exact ⟨Or.inr (Or.inr rfl), by show 4 * e.1.num + 2 ≠ 4 * e.1.num + 1; omega⟩
  d_st := by
    rintro (e | e)
    · exact ⟨Or.inr rfl, by show 3 * e.lo.val + 1 ≠ 3 * e.lo.val; omega⟩
    · exact ⟨Or.inr rfl, by show 3 * e.1.hi.val + 1 ≠ 3 * e.1.hi.val; omega⟩
  d_one := by
    rintro (e | e) (f | f) h k <;> simp only at h k
    · exact congrArg _ (Link.num_inj (by omega))
    · omega
    · omega
    · exact congrArg _ (Subtype.ext (Link.num_inj (by omega)))
  d_fit := by
    rintro (e | ⟨e, he⟩)
    · refine ⟨fun _ f => ⟨fun h => ?_, fun h => ?_⟩, fun f h => ?_⟩
      · rw [Link.num_inj (show e.num = f.num by simp only at h; omega)]
      · simp only at h; omega
      · simp only at h; omega
    · refine ⟨fun _ f => ⟨fun h => ?_, fun h => ?_⟩, fun f h _ _ => ?_⟩
      · simp only at h; omega
      · rw [← Link.num_inj (show e.num = f.num by simp only at h; omega)]
      · rw [← Link.num_inj (show e.num = f.num by simp only at h; omega)]; exact he
  d_see := by
    rintro (e | ⟨e, he⟩) w f h _
    · simp only at h; omega
    · rw [← Link.num_inj (show e.num = f.num by simp only at h; omega)]; exact he

theorem pairs_pos (two : 2 ≤ n) : 1 ≤ pairs n := Nat.le_trans (by decide) (pairs_mono two)

theorem many_to (two : 2 ≤ n) (hN : 3 ≤ N) (A : Puzzle n) (p : Fin N → Nat) :
    ((many n N hN).opened (answers A)).Legal p → (manyCross hN A).Legal p := by
  have hm := pairs_pos two
  · rintro ⟨low, fit⟩
    have l0 : p ⟨0, by omega⟩ ≤ 4 * pairs n - 2 := low ⟨0, by omega⟩
    have l1 : p ⟨1, by omega⟩ ≤ 3 * n - 2 := low ⟨1, by omega⟩
    have l2 : p ⟨2, by omega⟩ ≤ 2 := low ⟨2, by omega⟩
    have ne : ∀ {a b : Nat} {ha hb}, a ≠ b → (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h e =>
      h (congrArg Fin.val e)
    have f01 := fit ⟨0, by omega⟩ ⟨1, by omega⟩ (ne (by decide))
    have f02 := fit ⟨0, by omega⟩ ⟨2, by omega⟩ (ne (by decide))
    have f12 := fit ⟨1, by omega⟩ ⟨2, by omega⟩ (ne (by decide))
    have g01 := f01.1.1 rfl rfl
    have g02 := f02.1.2.1 rfl rfl
    have g12 := f12.1.2.2.1 rfl rfl
    have far : ∀ w : Fin N, w ≠ ⟨0, by omega⟩ → w ≠ ⟨1, by omega⟩ → w ≠ ⟨2, by omega⟩ → 3 ≤ w.val := by
      intro w a b c
      have a : w.val ≠ 0 := fun h => a (Fin.ext h)
      have b : w.val ≠ 1 := fun h => b (Fin.ext h)
      have c : w.val ≠ 2 := fun h => c (Fin.ext h)
      omega
    have ans : ∀ {e : Link n}, answers A e.num = true → A e = true := fun h => by
      rwa [answers_num] at h
    refine ⟨l0, l1, ?_, ⟨g01, ?_⟩, ?_, ?_⟩
    · intro w a b c
      have := far w a b c
      have l := low w
      have t : ((many n N hN).opened (answers A)).top w = 1 := by
        show (if w.val = 0 then _ else if w.val = 1 then _ else if w.val = 2 then 2 else 1) = 1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [t] at l; exact l
    · intro e h y o
      exact ans (f01.2 e.num e.num_lt ⟨rfl, h, Or.inl ⟨rfl, y, o⟩⟩)
    · intro w a b c h e hx o
      have t := far w a b c
      exact ans ((fit ⟨0, by omega⟩ w (Ne.symm a)).2 e.num e.num_lt ⟨rfl, hx, Or.inr (Or.inr ⟨t, h, o⟩)⟩)
    · have cases : p ⟨2, by omega⟩ = 0 ∨ p ⟨2, by omega⟩ = 2 ∨ p ⟨2, by omega⟩ = 1 := by omega
      rcases cases with z | z | z
      · refine Or.inl ⟨z, ?_⟩
        have := g02.1 z
        obtain ⟨e, he⟩ := Link.num_onto (n := n) (k := p ⟨0, by omega⟩ / 4) (by omega)
        refine ⟨e, ?_⟩
        show p ⟨0, by omega⟩ = 4 * e.num ∨ p ⟨0, by omega⟩ = 4 * e.num + 1 ∨ p ⟨0, by omega⟩ = 4 * e.num + 2
        omega
      · refine Or.inr (Or.inl ⟨z, ?_⟩)
        have := g12.1 z
        refine ⟨⟨p ⟨1, by omega⟩ / 3, by omega⟩, ?_⟩
        show p ⟨1, by omega⟩ = 3 * (p ⟨1, by omega⟩ / 3) ∨ p ⟨1, by omega⟩ = 3 * (p ⟨1, by omega⟩ / 3) + 1
        omega
      · have flags : ∀ w : Fin N, w ≠ ⟨0, by omega⟩ → w ≠ ⟨1, by omega⟩ → w ≠ ⟨2, by omega⟩ → p w = 1 :=
          fun w a b c => (fit ⟨2, by omega⟩ w (Ne.symm c)).1.2.2.2 rfl (far w a b c) z
        refine Or.inr (Or.inr ⟨z, ?_, flags⟩)
        have x := g02.2 z
        have y := g12.2 z
        obtain ⟨e, he⟩ := Link.num_onto (n := n) (k := p ⟨0, by omega⟩ / 4) (by omega)
        have g := g01 y e
        have kind : p ⟨0, by omega⟩ = 4 * e.num ∨ p ⟨0, by omega⟩ = 4 * e.num + 2 := by omega
        rcases kind with k | k
        · exact ⟨.inl e, k, g.1 k⟩
        · refine ⟨.inr ⟨e, ?_⟩, k, g.2 k⟩
          -- whoever owns the mark says that it is open
          have o : e.num % N < N := Nat.mod_lt _ (by omega)
          by_cases o1 : e.num % N = 1
          · exact ans (f01.2 e.num e.num_lt ⟨rfl, k, Or.inl ⟨rfl, y, o1⟩⟩)
          by_cases o2 : e.num % N = 0 ∨ e.num % N = 2
          · exact ans (f02.2 e.num e.num_lt ⟨rfl, k, Or.inr (Or.inl ⟨rfl, z, o2⟩)⟩)
          · have w0 : (⟨e.num % N, o⟩ : Fin N) ≠ ⟨0, by omega⟩ := ne (by omega)
            have w1 : (⟨e.num % N, o⟩ : Fin N) ≠ ⟨1, by omega⟩ := ne (by omega)
            have w2 : (⟨e.num % N, o⟩ : Fin N) ≠ ⟨2, by omega⟩ := ne (by omega)
            exact ans ((fit _ ⟨e.num % N, o⟩ (Ne.symm w0)).2 e.num e.num_lt
              ⟨rfl, k, Or.inr (Or.inr ⟨far _ w0 w1 w2, flags _ w0 w1 w2, rfl⟩)⟩)

theorem many_from (hN : 3 ≤ N) (A : Puzzle n) (p : Fin N → Nat) :
    (manyCross hN A).Legal p → ((many n N hN).opened (answers A)).Legal p := by
  · intro h
    have hu : p ⟨0, by omega⟩ ≤ 4 * pairs n - 2 := h.hu
    have hv : p ⟨1, by omega⟩ ≤ 3 * n - 2 := h.hv
    have other : ∀ {w : Fin N}, 3 ≤ w.val →
        w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨1, by omega⟩ ∧ w ≠ ⟨2, by omega⟩ := by
      intro w t
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro e; have := congrArg Fin.val e; simp only at this; omega)
    have fit : Fit n (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) := h.fit.1
    have fitA : ∀ e : Link n, p ⟨0, by omega⟩ = 4 * e.num + 2 → p ⟨1, by omega⟩ % 3 = 1 →
      e.num % N = 1 → A e = true := h.fit.2
    have latch : (p ⟨2, by omega⟩ = 0 ∧ p ⟨0, by omega⟩ % 4 ≠ 3) ∨
        (p ⟨2, by omega⟩ = 2 ∧ p ⟨1, by omega⟩ % 3 ≠ 2) ∨
        (p ⟨2, by omega⟩ = 1 ∧ p ⟨0, by omega⟩ % 2 = 0 ∧ p ⟨1, by omega⟩ % 3 = 1 ∧
          (∀ e : Link n, p ⟨0, by omega⟩ = 4 * e.num + 2 → A e = true) ∧
          ∀ w : Fin N, 3 ≤ w.val → p w = 1) := by
      rcases h.latch with ⟨z, e, k⟩ | ⟨z, e, k⟩ | ⟨z, ⟨d, k, k'⟩, f⟩
      · refine Or.inl ⟨z, ?_⟩
        have k : p ⟨0, by omega⟩ = 4 * e.num ∨ p ⟨0, by omega⟩ = 4 * e.num + 1 ∨
          p ⟨0, by omega⟩ = 4 * e.num + 2 := k
        omega
      · refine Or.inr (Or.inl ⟨z, ?_⟩)
        have k : p ⟨1, by omega⟩ = 3 * e.val ∨ p ⟨1, by omega⟩ = 3 * e.val + 1 := k
        omega
      · refine Or.inr (Or.inr ⟨z, ?_, ?_, ?_, fun w t => f w (other t).1 (other t).2.1 (other t).2.2⟩)
        · rcases d with e | e
          · have k : p ⟨0, by omega⟩ = 4 * e.num := k
            omega
          · have k : p ⟨0, by omega⟩ = 4 * e.1.num + 2 := k
            omega
        · rcases d with e | e
          · have k' : p ⟨1, by omega⟩ = 3 * e.lo.val + 1 := k'
            omega
          · have k' : p ⟨1, by omega⟩ = 3 * e.1.hi.val + 1 := k'
            omega
        · intro g hg
          rcases d with e | e
          · have k : p ⟨0, by omega⟩ = 4 * e.num := k
            omega
          · have k : p ⟨0, by omega⟩ = 4 * e.1.num + 2 := k
            rw [← Link.num_inj (show e.1.num = g.num by omega)]; exact e.2
    have at' : ∀ {w : Fin N} {a : Nat} {ha : a < N}, w.val = a → p w = p ⟨a, ha⟩ := fun e =>
      congrArg p (Fin.ext e)
    refine ⟨?_, ?_⟩
    · intro w
      show p w ≤ if w.val = 0 then _ else if w.val = 1 then _ else if w.val = 2 then 2 else 1
      by_cases w0 : w.val = 0
      · rw [if_pos w0, at' (ha := by omega) w0]; exact hu
      by_cases w1 : w.val = 1
      · rw [if_neg w0, if_pos w1, at' (ha := by omega) w1]; exact hv
      by_cases w2 : w.val = 2
      · rw [if_neg w0, if_neg w1, if_pos w2, at' (ha := by omega) w2]; omega
      · rw [if_neg w0, if_neg w1, if_neg w2]
        have o := other (w := w) (by omega)
        exact h.hw w o.1 o.2.1 o.2.2
    · intro i j _
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro hi hj
        rw [at' (ha := by omega) hi, at' (ha := by omega) hj]; exact fit
      · intro hi hj
        rw [at' (ha := by omega) hi, at' (ha := by omega) hj]
        rcases latch with ⟨l1, l2⟩ | ⟨l1, _⟩ | ⟨l1, l2, _⟩
        · exact ⟨fun _ => l2, fun h => by omega⟩
        · exact ⟨fun h => by omega, fun h => by omega⟩
        · exact ⟨fun h => by omega, fun _ => l2⟩
      · intro hi hj
        rw [at' (ha := by omega) hi, at' (ha := by omega) hj]
        rcases latch with ⟨l1, _⟩ | ⟨l1, l2⟩ | ⟨l1, _, l2, _⟩
        · exact ⟨fun h => by omega, fun h => by omega⟩
        · exact ⟨fun _ => l2, fun h => by omega⟩
        · exact ⟨fun h => by omega, fun _ => l2⟩
      · intro hi hj
        rw [at' (ha := by omega) hi]
        intro z
        rcases latch with l | l | l
        · omega
        · omega
        · exact l.2.2.2.2 j hj
      · rintro k hk ⟨hi, ha, rest⟩
        obtain ⟨e, rfl⟩ := Link.num_onto hk
        rw [answers_num]
        rw [at' (ha := by omega) hi] at ha
        rcases rest with ⟨hj, hb, o⟩ | ⟨hj, hb, _⟩ | ⟨hj, hb, o⟩
        · rw [at' (ha := by omega) hj] at hb
          exact fitA e ha hb o
        · rw [at' (ha := by omega) hj] at hb
          rcases latch with l | l | l
          · omega
          · omega
          · exact l.2.2.2.1 e ha
        · have o' := other hj
          exact h.see j o'.1 o'.2.1 o'.2.2 hb e ha o

open Classical in
/-- The pair with number `k`. -/
noncomputable def pairNo (two : 2 ≤ n) (k : Nat) : Link n :=
  if h : ∃ e : Link n, e.num = k then choose h else ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Nat.one_pos⟩

theorem pairNo_num (two : 2 ≤ n) (e : Link n) : pairNo two e.num = e := by
  have h : ∃ f : Link n, f.num = e.num := ⟨e, rfl⟩
  unfold pairNo
  rw [dif_pos h]
  exact Link.num_inj (Classical.choose_spec h)

/-- The place that a pose shows. It is the same rule for all puzzles. -/
noncomputable def manyLook (two : 2 ≤ n) (hN : 3 ≤ N) (p : Fin N → Nat) : Fin n ⊕ Link n :=
  if p ⟨2, by omega⟩ = 2 then .inl ⟨p ⟨1, by omega⟩ / 3 % n, Nat.mod_lt _ (by omega)⟩
  else if p ⟨2, by omega⟩ = 1 ∧ p ⟨0, by omega⟩ % 4 = 2 then .inr (pairNo two (p ⟨0, by omega⟩ / 4))
  else .inl (pairNo two (p ⟨0, by omega⟩ / 4)).lo

theorem mem_bars (N : Nat) (i : Fin N) : i ∈ PairGates.every N := PairGates.mem_every i

theorem many_is (two : 2 ≤ n) (hN : 3 ≤ N) (A : Puzzle n) :
    Is ((many n N hN).opened (answers A)).Legal A (manyLook two hN) := by
  have e : ((many n N hN).opened (answers A)).Legal = (manyCross hN A).Legal :=
    funext fun p => propext ⟨many_to two hN A p, many_from hN A p⟩
  rw [e]
  obtain ⟨R, ex, stn, cor⟩ := (manyCross hN A).plays (PairGates.every N) (mem_bars N)
  refine ⟨R, ex, ?_⟩
  rintro (s | c) p h
  · show manyLook two hN p = .inl s
    rcases stn s p h with ⟨z, k⟩ | ⟨a, ha, z, k⟩ | ⟨a, ha, hp⟩
    · have z : p ⟨2, by omega⟩ = 2 := z
      have k : p ⟨1, by omega⟩ = 3 * s.val ∨ p ⟨1, by omega⟩ = 3 * s.val + 1 := k
      unfold manyLook
      rw [if_pos z]
      refine congrArg Sum.inl (Fin.ext ?_)
      show p ⟨1, by omega⟩ / 3 % n = s.val
      rw [show p ⟨1, by omega⟩ / 3 = s.val by omega, Nat.mod_eq_of_lt s.isLt]
    · have z : p ⟨2, by omega⟩ = 0 := z
      have k : p ⟨0, by omega⟩ = 4 * a.num ∨ p ⟨0, by omega⟩ = 4 * a.num + 1 ∨
        p ⟨0, by omega⟩ = 4 * a.num + 2 := k
      unfold manyLook
      rw [if_neg (by omega), if_neg (by omega), show p ⟨0, by omega⟩ / 4 = a.num by omega, pairNo_num]
      exact congrArg Sum.inl ha
    · have z : p ⟨2, by omega⟩ = 1 := by rw [hp]; exact Cross.pose_z (K := manyCross hN A)
      have k : p ⟨0, by omega⟩ = 4 * a.num := by rw [hp]; exact Cross.pose_u (K := manyCross hN A)
      unfold manyLook
      rw [if_neg (by omega), if_neg (by omega), show p ⟨0, by omega⟩ / 4 = a.num by omega, pairNo_num]
      exact congrArg Sum.inl ha
  · show manyLook two hN p = .inr c.1
    have hp := cor c p h
    have z : p ⟨2, by omega⟩ = 1 := by rw [hp]; exact Cross.pose_z (K := manyCross hN A)
    have k : p ⟨0, by omega⟩ = 4 * c.1.num + 2 := by rw [hp]; exact Cross.pose_u (K := manyCross hN A)
    unfold manyLook
    rw [if_neg (by omega), if_pos ⟨z, by omega⟩, show p ⟨0, by omega⟩ / 4 = c.1.num by omega, pairNo_num]

theorem two_bars (hN : 3 ≤ N) (i : Fin N) : ∃ j, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp only at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp only at this; omega⟩

/-- **Every number of bars from three on.** There is a machine of `N` bars, with nothing to set,
whose closed parts are all puzzles on `n` named states. With `q = n (n-1) / 2 / N`, rounded up, no
bar has more than `2 n² 2^q - 1` places. One rule tells the place from the pose for all puzzles. -/
theorem many_bars (two : 2 ≤ n) (hN : 3 ≤ N) :
    ∃ (M : Machine (Fin N)) (look : (Fin N → Nat) → Fin n ⊕ Link n),
      (∀ i, M.top i + 1 ≤ 2 * (n * n) * 2 ^ ((n * (n - 1) / 2 + (N - 1)) / N) - 1) ∧
      HoldsAll M fun _ => look := by
  refine ⟨(many n N hN).atlas, _, ?_, holds_of_marks (many n N hN) (two_bars hN) rfl
    (manyLook two hN) (many_is two hN)⟩
  intro i
  have sh : share (many n N hN).owner i (pairs n) ≤ (pairs n + (N - 1)) / N := by
    refine share_le (fun k => k / N) ?_ ?_
    · intro k hk _
      show k / N + 1 ≤ _
      rw [Nat.le_div_iff_mul_le (by omega), Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self k N
      omega
    · intro k l _ _ hk hl e
      have a : k % N = l % N := congrArg Fin.val (hk.trans hl.symm)
      have b : k / N = l / N := e
      rw [← Nat.div_add_mod k N, ← Nat.div_add_mod l N, a, b]
  have size : (many n N hN).size i ≤ 2 * (n * n) := by
    have a := twice_pairs n
    have b : n * (n - 1) + n = n * n := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    have c : 2 * n ≤ n * n := Nat.mul_le_mul_right n two
    show (if i.val = 0 then _ else if i.val = 1 then _ else if i.val = 2 then 2 else 1) + 2 ≤ _
    split
    · omega
    · split
      · omega
      · split <;> omega
  rw [← pairs_eq]
  have pos : 1 ≤ 2 ^ share (many n N hN).owner i (pairs n) := Nat.pos_pow_of_pos _ (by decide)
  have big : 2 ≤ (many n N hN).size i := Nat.le_add_left _ _
  have one := Nat.mul_le_mul pos big
  have all := Nat.mul_le_mul size (Nat.pow_le_pow_right (n := 2) (by decide) sh)
  show 2 ^ share (many n N hN).owner i (pairs n) * (many n N hN).size i - 2 + 1 ≤ _
  rw [Nat.mul_comm] at all
  generalize 2 ^ share (many n N hN).owner i (pairs n) * (many n N hN).size i = x at *
  omega

end Many

/-! ## Two equal rulers and a latch -/

section Board
variable {n : Nat}

/-- The place `r i` of a state is open, the place behind it is its mark, and the marks of two states
fit when the states are equal or joined by an arc. -/
def board {C : Type} (r : Nat → Nat) (T : Nat) (far : ∀ i j, i < j → r i + 3 ≤ r j)
    (low : ∀ i, i < n → r i + 1 ≤ T) (lf rt : C → Fin n) (ne : ∀ c, lf c ≠ rt c)
    (inj : ∀ c d, lf c = lf d → rt c = rt d → c = d) : Cross (Fin 3) (Fin n) (Fin n) C where
  u := 0
  v := 1
  z := 2
  uv := by decide
  uz := by decide
  vz := by decide
  bu := T
  bv := T
  av := fun i x => x = r i.val ∨ x = r i.val + 1
  ra := fun i => r i.val
  st := fun i x => x = r i.val ∨ x = r i.val + 1
  rs := fun i => r i.val
  fit := fun x y => ∀ i j : Fin n, x = r i.val + 1 → y = r j.val + 1 →
    i = j ∨ ∃ c, lf c = i ∧ rt c = j
  see := fun _ _ => True
  dx := fun d => match d with
    | .inl i => r i.val + 1
    | .inr c => r (lf c).val + 1
  dy := fun d => match d with
    | .inl i => r i.val + 1
    | .inr c => r (rt c).val + 1
  da := fun d => match d with
    | .inl i => i
    | .inr c => lf c
  ds := fun d => match d with
    | .inl i => i
    | .inr c => rt c
  da_own := fun _ => rfl
  av_ra := fun _ => Or.inl rfl
  av_near := by intro i x h; have := low i.val i.isLt; dsimp only; omega
  av_far := by
    intro a b x y h k l
    refine Fin.ext ?_
    rcases Nat.lt_trichotomy a.val b.val with c | c | c
    · have := far _ _ c; omega
    · exact c
    · have := far _ _ c; omega
  st_rs := fun _ => Or.inl rfl
  st_near := by intro i x h; have := low i.val i.isLt; dsimp only; omega
  st_far := by
    intro a b x y h k l
    refine Fin.ext ?_
    rcases Nat.lt_trichotomy a.val b.val with c | c | c
    · have := far _ _ c; omega
    · exact c
    · have := far _ _ c; omega
  fit_ra := by
    intro a y i j h _
    dsimp only at h
    exfalso
    rcases Nat.lt_trichotomy a.val i.val with c | c | c
    · have := far _ _ c; omega
    · rw [c] at h; omega
    · have := far _ _ c; omega
  fit_rs := by
    intro a x i j _ h
    dsimp only at h
    exfalso
    rcases Nat.lt_trichotomy a.val j.val with c | c | c
    · have := far _ _ c; omega
    · rw [c] at h; omega
    · have := far _ _ c; omega
  see_ra := fun _ _ => trivial
  d_av := by
    rintro (i | c)
    · exact ⟨Or.inr rfl, Nat.succ_ne_self _⟩
    · exact ⟨Or.inr rfl, Nat.succ_ne_self _⟩
  d_st := by
    rintro (i | c)
    · exact ⟨Or.inr rfl, Nat.succ_ne_self _⟩
    · exact ⟨Or.inr rfl, Nat.succ_ne_self _⟩
  d_one := by
    have un : ∀ a b : Fin n, r a.val + 1 = r b.val + 1 → a = b := by
      intro a b h
      refine Fin.ext ?_
      rcases Nat.lt_trichotomy a.val b.val with c | c | c
      · have := far _ _ c; omega
      · exact c
      · have := far _ _ c; omega
    rintro (i | c) (j | d) h k
    · exact congrArg _ (un _ _ h)
    · exact absurd ((un _ _ h).symm.trans (un _ _ k)) (ne d)
    · exact absurd ((un _ _ h).trans (un _ _ k).symm) (ne c)
    · exact congrArg _ (inj _ _ (un _ _ h) (un _ _ k))
  d_fit := by
    have un : ∀ a b : Fin n, r a.val + 1 = r b.val + 1 → a = b := by
      intro a b h
      refine Fin.ext ?_
      rcases Nat.lt_trichotomy a.val b.val with c | c | c
      · have := far _ _ c; omega
      · exact c
      · have := far _ _ c; omega
    rintro (i | c) a b h k
    · exact Or.inl ((un _ _ h).symm.trans (un _ _ k))
    · exact Or.inr ⟨c, un _ _ h, un _ _ k⟩
  d_see := fun _ _ => trivial

/-- The place that a pose of the board shows when the pair `e` joins the mark of `lf e` on the first
ruler to the mark of `rt e` on the second. -/
def Shows (r : Nat → Nat) (lf rt : Link n → Fin n) (p : Fin 3 → Nat) : Fin n ⊕ Link n → Prop
  | .inl i => (p 2 = 2 ∧ (p 1 = r i.val ∨ p 1 = r i.val + 1)) ∨
      (p 2 = 0 ∧ (p 0 = r i.val ∨ p 0 = r i.val + 1)) ∨
      (p 2 = 1 ∧ p 0 = r i.val + 1 ∧ p 1 = r i.val + 1)
  | .inr e => p 2 = 1 ∧ p 0 = r (lf e).val + 1 ∧ p 1 = r (rt e).val + 1

theorem shows_one {r : Nat → Nat} (far : ∀ i j, i < j → r i + 3 ≤ r j) {lf rt : Link n → Fin n}
    (ne : ∀ c, lf c ≠ rt c) (inj : ∀ c d, lf c = lf d → rt c = rt d → c = d) {p : Fin 3 → Nat}
    {x y : Fin n ⊕ Link n} (h : Shows r lf rt p x) (k : Shows r lf rt p y) : x = y := by
  have un : ∀ (a b : Fin n) (t : Nat), (t = r a.val ∨ t = r a.val + 1) →
      (t = r b.val ∨ t = r b.val + 1) → a = b := by
    intro a b t h k
    refine Fin.ext ?_
    rcases Nat.lt_trichotomy a.val b.val with c | c | c
    · have := far _ _ c; omega
    · exact c
    · have := far _ _ c; omega
  rcases x with i | e <;> rcases y with j | f
  · refine congrArg _ ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, _⟩ <;>
      first | exact un _ _ _ h2 k2 | exact un _ _ _ (Or.inr h2) (Or.inr k2) | (exfalso; omega)
  · obtain ⟨k1, k2, k3⟩ := k
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · omega
    · omega
    · exact absurd ((un _ _ _ (Or.inr k2) (Or.inr h2)).trans (un _ _ _ (Or.inr h3) (Or.inr k3))) (ne f)
  · obtain ⟨k1, k2, k3⟩ := h
    rcases k with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · omega
    · omega
    · exact absurd ((un _ _ _ (Or.inr k2) (Or.inr h2)).trans (un _ _ _ (Or.inr h3) (Or.inr k3))) (ne e)
  · obtain ⟨_, k2, k3⟩ := k
    obtain ⟨_, h2, h3⟩ := h
    exact congrArg _ (inj _ _ (un _ _ _ (Or.inr h2) (Or.inr k2)) (un _ _ _ (Or.inr h3) (Or.inr k3)))

open Classical in
/-- The place shown by a pose. The rule does not depend on the puzzle. -/
noncomputable def boardLook (pos : 0 < n) (r : Nat → Nat) (lf rt : Link n → Fin n)
    (p : Fin 3 → Nat) : Fin n ⊕ Link n :=
  if h : ∃ x, Shows r lf rt p x then choose h else .inl ⟨0, pos⟩

/-- The board is the puzzle whose moves are the arcs, whichever way the arcs point. -/
theorem board_is (pos : 0 < n) {r : Nat → Nat} {T : Nat} (far : ∀ i j, i < j → r i + 3 ≤ r j)
    (low : ∀ i, i < n → r i + 1 ≤ T) {lf rt : Link n → Fin n} (ne : ∀ c, lf c ≠ rt c)
    (inj : ∀ c d, lf c = lf d → rt c = rt d → c = d) (turn : Link n → Bool)
    (ends : ∀ e, if turn e then e.lo = rt e ∧ e.hi = lf e else e.lo = lf e ∧ e.hi = rt e)
    (A : Puzzle n) :
    Is (board (C := { e : Link n // A e = true }) r T far low (fun c => lf c.1) (fun c => rt c.1)
      (fun c => ne c.1) (fun c d h k => Subtype.ext (inj _ _ h k))).Legal A
      (boardLook pos r lf rt) := by
  obtain ⟨R, ex, stn, cor⟩ := (board (C := { e : Link n // A e = true }) r T far low
    (fun c => lf c.1) (fun c => rt c.1) (fun c => ne c.1)
    (fun c d h k => Subtype.ext (inj _ _ h k))).plays (PairGates.every 3) PairGates.mem_every
  let R' : Reading Step _ ⟨Fin n, { e : Link n // A e = true }, fun c => lf c.1, fun c => rt c.1⟩ := R
  refine ⟨rename (tail := fun c : { e : Link n // A e = true } => c.1.lo)
    (head := fun c : { e : Link n // A e = true } => c.1.hi) R' id id (fun _ => rfl)
    (fun _ => rfl) (fun c => turn c.1) (fun c => ends c.1), rename_exact ex _ _ _ _ _ _, ?_⟩
  have see : ∀ {p x}, Shows r lf rt p x → boardLook pos r lf rt p = x := by
    intro p x h
    have h' : ∃ x, Shows r lf rt p x := ⟨x, h⟩
    unfold boardLook
    rw [dif_pos h']
    exact shows_one far ne inj (Classical.choose_spec h') h
  rintro (s | c) p h
  · refine see (x := .inl s) ?_
    rcases stn s p h with ⟨z, k⟩ | ⟨a, ha, z, k⟩ | ⟨a, ha, hp⟩
    · exact Or.inl ⟨z, k⟩
    · have ha : a = s := ha
      subst ha
      exact Or.inr (Or.inl ⟨z, k⟩)
    · have ha : a = s := ha
      subst ha
      refine Or.inr (Or.inr ?_)
      rw [hp]; exact ⟨rfl, rfl, rfl⟩
  · refine see (x := .inr c.1) ?_
    have hp := cor c p h
    rw [hp]; exact ⟨rfl, rfl, rfl⟩

end Board

/-! ## The plate with posts that can be set -/

section Plate
variable {n : Nat}

/-- Two long bars with `3n - 1` places each and a latch with three places. The pin hangs in both
bars, so its place is the pair of their places. A post at `(s, t)` keeps the pin away from
`(3s+1, 3t+1)`. At latch 0 the first bar stays at the two places of one state, at latch 2 the second
bar does, and at latch 1 both bars stand at marks. -/
def plate (n : Nat) (post : Fin n → Fin n → Prop) : Machine (Fin 3) where
  top i := if i = 2 then 2 else 3 * n - 2
  ok i j a b :=
    (i = 0 → j = 1 → ∀ s t : Fin n, a = 3 * s.val + 1 → b = 3 * t.val + 1 → ¬ post s t) ∧
    (i = 0 → j = 2 → (b = 0 → a % 3 ≠ 2) ∧ (b = 1 → a % 3 = 1)) ∧
    (i = 1 → j = 2 → (b = 2 → a % 3 ≠ 2) ∧ (b = 1 → a % 3 = 1))

theorem three_far : ∀ i j, i < j → 3 * i + 3 ≤ 3 * j := fun _ _ h => by omega
theorem three_low : ∀ i, i < n → 3 * i + 1 ≤ 3 * n - 2 := fun _ h => by omega

/-- The plate is a board whose arcs are the missing posts. -/
theorem plate_legal {C : Type} {lf rt : C → Fin n} {ne inj} {post : Fin n → Fin n → Prop}
    (pos : 0 < n) (free : ∀ s t, ¬ post s t ↔ s = t ∨ ∃ c, lf c = s ∧ rt c = t) (p : Fin 3 → Nat) :
    (plate n post).Legal p ↔ (board (C := C) (fun i => 3 * i) (3 * n - 2) three_far three_low lf rt
      ne inj).Legal p := by
  constructor
  · rintro ⟨low, fit⟩
    have l0 : p 0 ≤ 3 * n - 2 := low 0
    have l1 : p 1 ≤ 3 * n - 2 := low 1
    have l2 : p 2 ≤ 2 := low 2
    have f := (fit 0 1 (by decide)).1 rfl rfl
    have g := (fit 0 2 (by decide)).2.1 rfl rfl
    have h := (fit 1 2 (by decide)).2.2 rfl rfl
    have none : ∀ w : Fin 3, w ≠ 0 → w ≠ 1 → w ≠ 2 → False := by decide
    refine ⟨l0, l1, fun w a b c => (none w a b c).elim, fun s t hs ht => (free s t).1 (f s t hs ht),
      fun _ _ _ _ _ => trivial, ?_⟩
    have cases : p 2 = 0 ∨ p 2 = 2 ∨ p 2 = 1 := by omega
    rcases cases with z | z | z
    · have := g.1 z
      exact Or.inl ⟨z, ⟨p 0 / 3, by omega⟩, by show p 0 = 3 * (p 0 / 3) ∨ p 0 = 3 * (p 0 / 3) + 1; omega⟩
    · have := h.1 z
      exact Or.inr (Or.inl ⟨z, ⟨p 1 / 3, by omega⟩,
        by show p 1 = 3 * (p 1 / 3) ∨ p 1 = 3 * (p 1 / 3) + 1; omega⟩)
    · have a := g.2 z
      have b := h.2 z
      have e0 : p 0 = 3 * (⟨p 0 / 3, by omega⟩ : Fin n).val + 1 := by
        show p 0 = 3 * (p 0 / 3) + 1; omega
      have e1 : p 1 = 3 * (⟨p 1 / 3, by omega⟩ : Fin n).val + 1 := by
        show p 1 = 3 * (p 1 / 3) + 1; omega
      refine Or.inr (Or.inr ⟨z, ?_, fun w a b c => (none w a b c).elim⟩)
      rcases (free _ _).1 (f _ _ e0 e1) with e | ⟨c, hc, hc'⟩
      · exact ⟨.inl ⟨p 0 / 3, by omega⟩, e0, by rw [e]; exact e1⟩
      · exact ⟨.inr c, by show p 0 = 3 * (lf c).val + 1; rw [hc]; exact e0,
          by show p 1 = 3 * (rt c).val + 1; rw [hc']; exact e1⟩
  · intro h
    have l0 : p 0 ≤ 3 * n - 2 := h.hu
    have l1 : p 1 ≤ 3 * n - 2 := h.hv
    have latch : (p 2 = 0 ∧ p 0 % 3 ≠ 2) ∨ (p 2 = 2 ∧ p 1 % 3 ≠ 2) ∨
        (p 2 = 1 ∧ p 0 % 3 = 1 ∧ p 1 % 3 = 1) := by
      rcases h.latch with ⟨z, s, k⟩ | ⟨z, s, k⟩ | ⟨z, ⟨d, k, k'⟩, _⟩
      · have k : p 0 = 3 * s.val ∨ p 0 = 3 * s.val + 1 := k
        exact Or.inl ⟨z, by omega⟩
      · have k : p 1 = 3 * s.val ∨ p 1 = 3 * s.val + 1 := k
        exact Or.inr (Or.inl ⟨z, by omega⟩)
      · refine Or.inr (Or.inr ⟨z, ?_⟩)
        rcases d with s | c
        · have k : p 0 = 3 * s.val + 1 := k
          have k' : p 1 = 3 * s.val + 1 := k'
          omega
        · have k : p 0 = 3 * (lf c).val + 1 := k
          have k' : p 1 = 3 * (rt c).val + 1 := k'
          omega
    refine ⟨?_, ?_⟩
    · intro i
      show p i ≤ if i = 2 then 2 else 3 * n - 2
      by_cases h2 : i = 2
      · rw [if_pos h2, h2]; omega
      · rw [if_neg h2]
        have : i = 0 ∨ i = 1 := by revert i; decide
        rcases this with rfl | rfl
        · exact l0
        · exact l1
    · intro i j _
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl rfl s t hs ht
        exact (free s t).2 (h.fit s t hs ht)
      · rintro rfl rfl
        exact ⟨fun z => by omega, fun z => by omega⟩
      · rintro rfl rfl
        exact ⟨fun z => by omega, fun z => by omega⟩

/-- Posts for a puzzle. All posts below the diagonal stay. Above it there is a post exactly for each
missing move. -/
def posts (A : Puzzle n) (s t : Fin n) : Prop :=
  t.val < s.val ∨ ∃ h : s.val < t.val, A ⟨s, t, h⟩ = false

/-- **The plate with posts.** Two long bars with `3n - 1` places, a latch, a pin, and one post to set
for each pair of states. Pull the post of every wanted move. Then the plate is the puzzle, with one
rule to read the state for all puzzles. -/
theorem plate_plays (pos : 0 < n) : ∃ look : (Fin 3 → Nat) → Fin n ⊕ Link n, ∀ A : Puzzle n,
    Is (plate n (posts A)).Legal A look := by
  have ne : ∀ e : Link n, e.lo ≠ e.hi := fun e h => by
    have := e.lt; rw [h] at this; exact Nat.lt_irrefl _ this
  have inj : ∀ e f : Link n, e.lo = f.lo → e.hi = f.hi → e = f := fun e f h k =>
    Link.ext' (congrArg Fin.val h) (congrArg Fin.val k)
  refine ⟨boardLook pos (fun i => 3 * i) Link.lo Link.hi, fun A => ?_⟩
  have b := board_is pos three_far three_low ne inj (fun _ => false) (fun e => by simp) A
  have e : (plate n (posts A)).Legal = _ := funext fun p => propext
    (plate_legal (C := { e : Link n // A e = true }) (lf := fun c => c.1.lo) (rt := fun c => c.1.hi)
      (ne := fun c => ne c.1) (inj := fun c d h k => Subtype.ext (inj _ _ h k)) pos (fun s t => by
        constructor
        · intro h
          rcases Nat.lt_trichotomy s.val t.val with c | c | c
          · refine Or.inr ⟨⟨⟨s, t, c⟩, ?_⟩, rfl, rfl⟩
            cases a : A ⟨s, t, c⟩ with
            | true => rfl
            | false => exact absurd (Or.inr ⟨c, a⟩) h
          · exact Or.inl (Fin.ext c)
          · exact absurd (Or.inl c) h
        · rintro (rfl | ⟨⟨e, he⟩, rfl, rfl⟩) (k | ⟨h, k⟩)
          · exact Nat.lt_irrefl _ k
          · exact Nat.lt_irrefl _ h
          · exact absurd e.lt (Nat.lt_asymm k)
          · have k : A e = false := k
            rw [he] at k; exact Bool.noConfusion k) p)
  rw [e]
  exact b

/-- **Any posts.** Whatever posts are left off the diagonal, the plate is the graph with one move
for each missing post. So a missing post below the diagonal doubles a move. -/
theorem plate_any (pos : 0 < n) (post : Fin n → Fin n → Prop) (diag : ∀ s, ¬ post s s) :
    ∃ R : Reading Step (plate n post).Legal
      ⟨Fin n, { c : Fin n × Fin n // c.1 ≠ c.2 ∧ ¬ post c.1 c.2 }, fun c => c.1.1, fun c => c.1.2⟩,
      R.Exact := by
  have e : (plate n post).Legal = _ := funext fun p => propext
    (plate_legal (C := { c : Fin n × Fin n // c.1 ≠ c.2 ∧ ¬ post c.1 c.2 }) (lf := fun c => c.1.1)
      (rt := fun c => c.1.2) (ne := fun c => c.2.1)
      (inj := fun c d h k => Subtype.ext (Prod.ext h k)) pos (fun s t => by
        constructor
        · intro h
          by_cases c : s = t
          · exact Or.inl c
          · exact Or.inr ⟨⟨(s, t), c, h⟩, rfl, rfl⟩
        · rintro (rfl | ⟨c, rfl, rfl⟩)
          · exact diag _
          · exact c.2.2) p)
  rw [e]
  obtain ⟨R, ex, _⟩ := Cross.plays (board (C := { c : Fin n × Fin n // c.1 ≠ c.2 ∧ ¬ post c.1 c.2 })
    (fun i => 3 * i) (3 * n - 2) three_far three_low (fun c => c.1.1) (fun c => c.1.2)
    (fun c => c.2.1) (fun c d h k => Subtype.ext (Prod.ext h k))) (PairGates.every 3) PairGates.mem_every
  exact ⟨R, ex⟩

end Plate

/-! ## A ruler cut into bars that take turns -/

section Relay

/-- Bar `i` when the ruler is at `U`. Place 0 is waiting, 1 to 3 are its own places (open, mark,
closed) and 4 is done. At `U = 4i + 3` the bars `i` and `i + 1` hand over. -/
def chain (U i : Nat) : Nat :=
  if U + 1 < 4 * i then 0 else if U ≤ 4 * i then 1 else if U = 4 * i + 1 then 2
  else if U ≤ 4 * i + 3 then 3 else 4

theorem chain_cases (U i : Nat) : (U + 1 < 4 * i ∧ chain U i = 0) ∨
    (4 * i ≤ U + 1 ∧ U ≤ 4 * i ∧ chain U i = 1) ∨ (U = 4 * i + 1 ∧ chain U i = 2) ∨
    (4 * i + 2 ≤ U ∧ U ≤ 4 * i + 3 ∧ chain U i = 3) ∨ (4 * i + 4 ≤ U ∧ chain U i = 4) := by
  unfold chain
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨by omega, by assumption, rfl⟩)
    · split
      · exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))
      · split
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by assumption, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))

/-- Two neighbours. The first is done and the second no longer waits, or the first is not done and
the second waits, or they hand over. -/
def Turn (a b : Nat) : Prop := (a = 4 ∧ b ≠ 0) ∨ (a ≠ 4 ∧ b = 0) ∨ (a = 3 ∧ b = 1)

/-- A row of `n` bars that take turns. -/
structure Row (n : Nat) (q : Nat → Nat) : Prop where
  low : ∀ i, i < n → q i ≤ 4
  turn : ∀ i, i + 1 < n → Turn (q i) (q (i + 1))
  first : q 0 ≠ 0
  last : q (n - 1) ≠ 4

theorem chain_row {n U : Nat} (pos : 0 < n) (h : U ≤ 4 * n - 2) : Row n (chain U) where
  low := fun i _ => by have := chain_cases U i; omega
  turn := fun i _ => by
    have a := chain_cases U i
    have b := chain_cases U (i + 1)
    unfold Turn; omega
  first := by have := chain_cases U 0; omega
  last := by have := chain_cases U (n - 1); omega

/-- The bars of a row show one place of the ruler. -/
theorem row_chain {n : Nat} {q : Nat → Nat} (pos : 0 < n) (h : Row n q) :
    ∃ U, U ≤ 4 * n - 2 ∧ ∀ i, i < n → q i = chain U i := by
  -- the first bar that is not done
  have duty : ∃ j, j < n ∧ q j ≠ 4 ∧ ∀ i, i < j → q i = 4 := by
    have : ∀ k, k ≤ n → (∃ j, j < k ∧ q j ≠ 4 ∧ ∀ i, i < j → q i = 4) ∨ ∀ i, i < k → q i = 4 := by
      intro k
      induction k with
      | zero => exact fun _ => Or.inr fun i h => absurd h (Nat.not_lt_zero _)
      | succ k ih =>
        intro le
        rcases ih (by omega) with ⟨j, a, b⟩ | all
        · exact Or.inl ⟨j, by omega, b⟩
        · by_cases e : q k = 4
          · refine Or.inr fun i hi => ?_
            by_cases c : i = k
            · rw [c]; exact e
            · exact all i (by omega)
          · exact Or.inl ⟨k, by omega, e, all⟩
    rcases this n (Nat.le_refl _) with h' | all
    · exact h'
    · exact absurd (all (n - 1) (by omega)) h.last
  obtain ⟨j, hj, ne, before⟩ := duty
  have own : q j ≠ 0 := by
    by_cases z : j = 0
    · rw [z]; exact h.first
    · have t := h.turn (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega, before (j - 1) (by omega)] at t
      unfold Turn at t; omega
  have low := h.low j hj
  -- all bars behind the next one wait
  have after : ∀ d, j + 2 + d < n → q (j + 2 + d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro lt
      have t := h.turn j (by omega)
      have t' := h.turn (j + 1) (by omega)
      unfold Turn at t t'
      have e : j + 1 + 1 = j + 2 + 0 := by omega
      rw [e] at t'
      omega
    | succ d ih =>
      intro lt
      have z := ih (by omega)
      have t := h.turn (j + 2 + d) (by omega)
      rw [z] at t
      have e : j + 2 + d + 1 = j + 2 + (d + 1) := by omega
      rw [e] at t
      unfold Turn at t; omega
  have rest : ∀ U, 4 * j ≤ U → U ≤ 4 * j + 3 → (∀ i, i < j → q i = chain U i) ∧
      ∀ i, j + 2 ≤ i → i < n → q i = chain U i := by
    intro U a b
    constructor
    · intro i hi
      rw [before i hi]; have := chain_cases U i; omega
    · intro i hi hn
      have := after (i - (j + 2)) (by omega)
      rw [show j + 2 + (i - (j + 2)) = i by omega] at this
      rw [this]; have := chain_cases U i; omega
  have build : ∀ U, 4 * j ≤ U → U ≤ 4 * j + 3 → q j = chain U j →
      (j + 1 < n → q (j + 1) = chain U (j + 1)) → ∀ i, i < n → q i = chain U i := by
    intro U a b c d i hi
    have r := rest U a b
    rcases Nat.lt_trichotomy i j with e | e | e
    · exact r.1 i e
    · rw [e]; exact c
    · by_cases e' : i = j + 1
      · rw [e']; exact d (by omega)
      · exact r.2 i (by omega) hi
  by_cases hand : j + 1 < n ∧ q (j + 1) = 1
  · refine ⟨4 * j + 3, by omega, build _ (by omega) (by omega) ?_ fun _ => ?_⟩
    · have t := h.turn j hand.1
      unfold Turn at t
      have := chain_cases (4 * j + 3) j; omega
    · have := chain_cases (4 * j + 3) (j + 1); omega
  · refine ⟨4 * j + q j - 1, by omega, build _ (by omega) (by omega) ?_ fun lt => ?_⟩
    · have := chain_cases (4 * j + q j - 1) j; omega
    · have t := h.turn j lt
      unfold Turn at t
      have := chain_cases (4 * j + q j - 1) (j + 1); omega

/-- All places of a row together. -/
def sum (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum q n + q n

theorem sum_congr {q q' : Nat → Nat} : ∀ {n}, (∀ i, i < n → q i = q' i) → sum q n = sum q' n
  | 0, _ => rfl
  | n + 1, h => by
    unfold sum
    rw [sum_congr (n := n) fun i hi => h i (by omega), h n (by omega)]

theorem sum_one {q q' : Nat → Nat} {j : Nat} (e : q' j = q j + 1) (o : ∀ i, i ≠ j → q' i = q i) :
    ∀ {n}, sum q' n = if j < n then sum q n + 1 else sum q n
  | 0 => by rw [if_neg (Nat.not_lt_zero _)]; rfl
  | n + 1 => by
    unfold sum
    rw [sum_one e o (n := n)]
    by_cases h : n = j
    · subst h
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), e]; omega
    · rw [o n h]
      by_cases k : j < n
      · rw [if_pos k, if_pos (by omega)]; omega
      · rw [if_neg k, if_neg (by omega)]

/-- The sum of the places tells the place of the ruler. -/
theorem sum_chain (U : Nat) : ∀ n, sum (chain U) n =
    if U + 1 < 4 * n then U + 1 else if U + 1 = 4 * n then 4 * n - 1 else 4 * n
  | 0 => rfl
  | n + 1 => by
    unfold sum
    rw [sum_chain U n]
    have := chain_cases U n
    (repeat' split) <;> omega

theorem sum_ruler {n U : Nat} (h : U ≤ 4 * n - 2) (pos : 0 < n) : sum (chain U) n - 1 = U := by
  rw [sum_chain, if_pos (by omega)]; omega

/-- One step of the ruler is one step of one bar. -/
theorem chain_step {n U : Nat} (pos : 0 < n) (h : U + 1 ≤ 4 * n - 2) :
    ∃ j, j < n ∧ chain (U + 1) j = chain U j + 1 ∧ ∀ i, i ≠ j → chain (U + 1) i = chain U i := by
  have key : ∀ j, (U % 4 = 2 → j = U / 4 + 1) → (U % 4 ≠ 2 → j = U / 4) →
      chain (U + 1) j = chain U j + 1 ∧ ∀ i, i ≠ j → chain (U + 1) i = chain U i := by
    intro j a b
    constructor
    · have c := chain_cases U j
      have d := chain_cases (U + 1) j
      omega
    · intro i ne
      have c := chain_cases U i
      have d := chain_cases (U + 1) i
      omega
  by_cases r : U % 4 = 2
  · exact ⟨U / 4 + 1, by omega, key _ (fun _ => rfl) (fun h => absurd r h)⟩
  · exact ⟨U / 4, by omega, key _ (fun h => absurd h r) (fun _ => rfl)⟩

/-! ## Two bars for each state and a latch -/

variable {n : Nat}

/-- Whether the two states of a pair are more than half a round apart, counted upwards. -/
def Link.over (e : Link n) : Bool := decide (n < 2 * (e.hi.val - e.lo.val))

/-- The state of the pair that is on the left. The other one is at most half a round further. -/
def Link.left (e : Link n) : Fin n := if e.over then e.hi else e.lo

/-- The state of the pair that is on top. -/
def Link.up (e : Link n) : Fin n := if e.over then e.lo else e.hi

/-- How far the state on top is from the state on the left, once around. -/
def Link.dist (e : Link n) : Nat :=
  if e.over then n - (e.hi.val - e.lo.val) else e.hi.val - e.lo.val

theorem Link.around (e : Link n) : (e.left = e.lo ∧ e.up = e.hi ∧ e.hi.val = e.lo.val + e.dist ∧
      2 * e.dist ≤ n ∧ e.over = false) ∨
    (e.left = e.hi ∧ e.up = e.lo ∧ e.hi.val + e.dist = e.lo.val + n ∧ 2 * e.dist ≤ n ∧
      e.over = true) := by
  have a := e.lt
  cases h : e.over with
  | false =>
    have c : ¬ n < 2 * (e.hi.val - e.lo.val) := of_decide_eq_false h
    unfold left up dist
    rw [h]
    simp only [Bool.false_eq_true, if_false]
    exact Or.inl ⟨trivial, trivial, by omega, by omega, trivial⟩
  | true =>
    have c : n < 2 * (e.hi.val - e.lo.val) := of_decide_eq_true h
    unfold left up dist
    rw [h]
    simp only [if_true]
    exact Or.inr ⟨trivial, trivial, by omega, by omega, trivial⟩

theorem Link.left_ne (e : Link n) : e.left ≠ e.up := by
  intro h
  have a := e.lt
  rcases e.around with ⟨b, c, _⟩ | ⟨b, c, _⟩ <;> rw [b, c] at h <;> rw [h] at a <;> omega

theorem Link.left_inj (e f : Link n) (h : e.left = f.left) (k : e.up = f.up) : e = f := by
  have a := e.lt
  have b := f.lt
  rcases e.around with ⟨c, d, _⟩ | ⟨c, d, _⟩ <;> rcases f.around with ⟨c', d', _⟩ | ⟨c', d', _⟩ <;>
    rw [c, c'] at h <;> rw [d, d'] at k <;> replace h := congrArg Fin.val h <;>
    replace k := congrArg Fin.val k <;> first | exact Link.ext' (by omega) (by omega) | omega

/-- The contacts of the board of short bars that are the same for every puzzle. Bars 0 to n-1 are
the cut first ruler, bars n to 2n-1 the cut second ruler, and bar 2n is the latch. -/
def relayOk (n i j a b : Nat) : Prop :=
  (j = i + 1 → j < n ∨ (n ≤ i ∧ j < 2 * n) → Turn a b) ∧
  (i < 2 * n → j = 2 * n → (i < n → b = 0 → a ≠ 3) ∧ (n ≤ i → b = 2 → a ≠ 3) ∧
    (b = 1 → a ≠ 1 ∧ a ≠ 3) ∧ (i = 0 ∨ i = n → a ≠ 0) ∧ (i + 1 = n ∨ i + 1 = 2 * n → a ≠ 4)) ∧
  (i < n → n ≤ j → j < 2 * n → a = 2 → b = 2 →
    n + i = j ∨ ∃ e : Link n, i = e.left.val ∧ j = n + e.up.val)

/-- One left bar and one top bar with five places for each state, and a latch. Each pair of states
has one marked contact. It belongs to the left bar when the distance of the pair is odd and to the
top bar when it is even. -/
noncomputable def relay (two : 2 ≤ n) : Marked (Fin (2 * n + 1)) where
  base := { top := fun i => if i.val = 2 * n then 2 else 4, ok := fun i j a b => relayOk n i.val j.val a b }
  m := pairs n
  mark := fun k i j a b => ∃ e : Link n, e.num = k ∧ i.val = e.left.val ∧ j.val = n + e.up.val ∧
    a = 2 ∧ b = 2
  owner := fun k => ⟨if (pairNo two k).dist % 2 = 1 then (pairNo two k).left.val
      else n + (pairNo two k).up.val, by
    have := (pairNo two k).left.isLt
    have := (pairNo two k).up.isLt
    split <;> omega⟩
  own := by
    rintro k i j a b ⟨e, rfl, hi, hj, _⟩
    by_cases o : e.dist % 2 = 1
    · refine Or.inl (Fin.ext ?_)
      dsimp only
      rw [pairNo_num, if_pos o]; exact hi.symm
    · refine Or.inr (Fin.ext ?_)
      dsimp only
      rw [pairNo_num, if_neg o]; exact hj.symm

/-- The bar with number `i`, or 0. -/
def get (p : Fin (2 * n + 1) → Nat) (i : Nat) : Nat := if h : i < 2 * n + 1 then p ⟨i, h⟩ else 0

theorem get_val (p : Fin (2 * n + 1) → Nat) (i : Fin (2 * n + 1)) : get p i.val = p i := dif_pos i.isLt

/-- What is legal, in terms of the two rows `l` and `t` and the latch `z`. -/
structure Calm (A : Puzzle n) (l t : Nat → Nat) (z : Nat) : Prop where
  rowl : Row n l
  rowt : Row n t
  low : z ≤ 2
  zero : z = 0 → ∀ i, i < n → l i ≠ 3
  two : z = 2 → ∀ i, i < n → t i ≠ 3
  one : z = 1 → ∀ i, i < n → l i ≠ 1 ∧ l i ≠ 3 ∧ t i ≠ 1 ∧ t i ≠ 3
  fit : ∀ i j, i < n → j < n → l i = 2 → t j = 2 →
    i = j ∨ ∃ e : Link n, A e = true ∧ i = e.left.val ∧ j = e.up.val

theorem relay_calm (two : 2 ≤ n) (A : Puzzle n) (p : Fin (2 * n + 1) → Nat) :
    ((relay two).opened (answers A)).Legal p ↔
      Calm A (get p) (fun i => get p (n + i)) (get p (2 * n)) := by
  constructor
  · intro h
    have low : ∀ i, i < 2 * n → get p i ≤ 4 := by
      intro i hi
      have := h.low ⟨i, by omega⟩
      have t : ((relay two).opened (answers A)).top ⟨i, by omega⟩ = 4 := if_neg (by
        show i ≠ 2 * n; omega)
      rw [t] at this
      rw [← get_val p] at this; exact this
    have ok : ∀ i j, i < 2 * n + 1 → j < 2 * n + 1 → i ≠ j → relayOk n i j (get p i) (get p j) := by
      intro i j hi hj ne
      have := (h.fit ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ne (congrArg Fin.val e))).1
      rw [← get_val p, ← get_val p] at this; exact this
    have la : ∀ i, i < 2 * n → _ := fun i hi => (ok i (2 * n) (by omega) (by omega) (by omega)).2.1 hi rfl
    refine ⟨⟨fun i hi => low i (by omega), ?_, ?_, ?_⟩, ⟨fun i hi => low (n + i) (by omega), ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact (ok i (i + 1) (by omega) (by omega) (by omega)).1 rfl (Or.inl hi)
    · exact (la 0 (by omega)).2.2.2.1 (Or.inl rfl)
    · exact (la (n - 1) (by omega)).2.2.2.2 (Or.inl (by omega))
    · intro i hi
      exact (ok (n + i) (n + (i + 1)) (by omega) (by omega) (by omega)).1 rfl (Or.inr ⟨by omega, by omega⟩)
    · exact (la (n + 0) (by omega)).2.2.2.1 (Or.inr rfl)
    · exact (la (n + (n - 1)) (by omega)).2.2.2.2 (Or.inr (by omega))
    · have := h.low ⟨2 * n, by omega⟩
      have t : ((relay two).opened (answers A)).top ⟨2 * n, by omega⟩ = 2 := if_pos rfl
      rw [t] at this
      rw [← get_val p] at this; exact this
    · intro z i hi; exact (la i (by omega)).1 hi z
    · intro z i hi; exact (la (n + i) (by omega)).2.1 (by omega) z
    · intro z i hi
      have a := (la i (by omega)).2.2.1 z
      have b := (la (n + i) (by omega)).2.2.1 z
      exact ⟨a.1, a.2, b.1, b.2⟩
    · intro i j hi hj a b
      rcases (ok i (n + j) (by omega) (by omega) (by omega)).2.2 hi (by omega) (by omega) a b with
        e | ⟨e, he, he'⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨e, ?_, he, by omega⟩
        have ne : (⟨i, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + j, by omega⟩ := fun e => by
          have := congrArg Fin.val e; simp only at this; omega
        have := (h.fit ⟨i, by omega⟩ ⟨n + j, by omega⟩ ne).2 e.num e.num_lt
          ⟨e, rfl, he, he', by rw [← get_val p]; exact a, by rw [← get_val p]; exact b⟩
        rwa [answers_num] at this
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      show p i ≤ if i.val = 2 * n then 2 else 4
      rw [← get_val p]
      have lt := i.isLt
      by_cases z : i.val = 2 * n
      · rw [if_pos z, z]; exact h.low
      · rw [if_neg z]
        by_cases c : i.val < n
        · exact h.rowl.low _ c
        · have := h.rowt.low (i.val - n) (by omega)
          simp only at this
          rwa [show n + (i.val - n) = i.val by omega] at this
    · intro i j _
      rw [← get_val p, ← get_val p]
      have up : ∀ {k}, n ≤ k → n + (k - n) = k := fun h => by omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rintro e (c | ⟨c, d⟩)
        · rw [e]; exact h.rowl.turn _ (by omega)
        · have := h.rowt.turn (i.val - n) (by omega)
          simp only at this
          rwa [up c, show n + (i.val - n + 1) = j.val by omega] at this
      · intro hi hj
        rw [hj]
        refine ⟨fun c z => h.zero z _ c, fun c z => ?_, fun z => ?_, ?_, ?_⟩
        · have := h.two z (i.val - n) (by omega)
          simp only at this; rwa [up c] at this
        · by_cases c : i.val < n
          · exact ⟨(h.one z _ c).1, (h.one z _ c).2.1⟩
          · have := (h.one z (i.val - n) (by omega)).2.2
            simp only at this; rwa [up (by omega)] at this
        · rintro (c | c)
          · rw [c]; exact h.rowl.first
          · rw [c]; exact h.rowt.first
        · rintro (c | c)
          · rw [show i.val = n - 1 by omega]; exact h.rowl.last
          · rw [show i.val = n + (n - 1) by omega]; exact h.rowt.last
      · intro hi hj hj' a b
        have b' : get p (n + (j.val - n)) = 2 := by rw [up hj]; exact b
        rcases h.fit i.val (j.val - n) hi (by omega) a b' with e | ⟨e, _, h1, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨e, h1, by omega⟩
      · rintro k _ ⟨e, rfl, hi, hj, a, b⟩
        have x := e.left.isLt
        have y := e.up.isLt
        rw [answers_num]
        rw [hi] at a; rw [hj] at b
        rcases h.fit _ _ x y a b with c | ⟨f, hf, h1, h2⟩
        · exact absurd (Fin.ext c) e.left_ne
        · rw [Link.left_inj e f (Fin.ext h1) (Fin.ext h2)]; exact hf

theorem four_far : ∀ i j, i < j → 4 * i + 3 ≤ 4 * j := fun _ _ h => by omega
theorem four_low : ∀ i, i < n → 4 * i + 1 ≤ 4 * n - 2 := fun _ h => by omega

/-- The two rulers before they are cut, with four places for each state. -/
def uncut (A : Puzzle n) : Cross (Fin 3) (Fin n) (Fin n) { e : Link n // A e = true } :=
  board (fun i => 4 * i) (4 * n - 2) four_far four_low (fun c => c.1.left) (fun c => c.1.up)
    (fun c => c.1.left_ne) (fun _ _ h k => Subtype.ext (Link.left_inj _ _ h k))

theorem uncut_calm (pos : 0 < n) (A : Puzzle n) (y : Fin 3 → Nat) : (uncut A).Legal y ↔
    y 0 ≤ 4 * n - 2 ∧ y 1 ≤ 4 * n - 2 ∧ Calm A (chain (y 0)) (chain (y 1)) (y 2) := by
  have none : ∀ w : Fin 3, w ≠ 0 → w ≠ 1 → w ≠ 2 → False := by decide
  constructor
  · intro h
    have l0 : y 0 ≤ 4 * n - 2 := h.hu
    have l1 : y 1 ≤ 4 * n - 2 := h.hv
    have latch : (y 2 = 0 ∧ y 0 % 4 ≤ 1) ∨ (y 2 = 2 ∧ y 1 % 4 ≤ 1) ∨
        (y 2 = 1 ∧ y 0 % 4 = 1 ∧ y 1 % 4 = 1) := by
      rcases h.latch with ⟨z, s, k⟩ | ⟨z, s, k⟩ | ⟨z, ⟨d, k, k'⟩, _⟩
      · have k : y 0 = 4 * s.val ∨ y 0 = 4 * s.val + 1 := k
        exact Or.inl ⟨z, by omega⟩
      · have k : y 1 = 4 * s.val ∨ y 1 = 4 * s.val + 1 := k
        exact Or.inr (Or.inl ⟨z, by omega⟩)
      · refine Or.inr (Or.inr ⟨z, ?_⟩)
        rcases d with s | c
        · have k : y 0 = 4 * s.val + 1 := k
          have k' : y 1 = 4 * s.val + 1 := k'
          omega
        · have k : y 0 = 4 * c.1.left.val + 1 := k
          have k' : y 1 = 4 * c.1.up.val + 1 := k'
          omega
    refine ⟨l0, l1, chain_row pos l0, chain_row pos l1, by omega, ?_, ?_, ?_, ?_⟩
    · intro z i _; have := chain_cases (y 0) i; omega
    · intro z i _; have := chain_cases (y 1) i; omega
    · intro z i _; have := chain_cases (y 0) i; have := chain_cases (y 1) i; omega
    · intro i j hi hj a b
      have a' := chain_cases (y 0) i
      have b' := chain_cases (y 1) j
      rcases h.fit ⟨i, hi⟩ ⟨j, hj⟩ (show y 0 = 4 * i + 1 by omega) (show y 1 = 4 * j + 1 by omega) with
        e | ⟨c, h1, h2⟩
      · exact Or.inl (congrArg Fin.val e)
      · exact Or.inr ⟨c.1, c.2, (congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
  · rintro ⟨l0, l1, h⟩
    have fit : ∀ i j : Fin n, y 0 = 4 * i.val + 1 → y 1 = 4 * j.val + 1 →
        i = j ∨ ∃ c : { e : Link n // A e = true }, c.1.left = i ∧ c.1.up = j := by
      intro i j a b
      have a' := chain_cases (y 0) i.val
      have b' := chain_cases (y 1) j.val
      rcases h.fit i.val j.val i.isLt j.isLt (by omega) (by omega) with e | ⟨e, he, h1, h2⟩
      · exact Or.inl (Fin.ext e)
      · exact Or.inr ⟨⟨e, he⟩, Fin.ext h1.symm, Fin.ext h2.symm⟩
    refine ⟨l0, l1, fun w a b c => (none w a b c).elim, fit, fun _ _ _ _ _ => trivial, ?_⟩
    have low := h.low
    have cases : y 2 = 0 ∨ y 2 = 2 ∨ y 2 = 1 := by omega
    rcases cases with z | z | z
    · have := h.zero z (y 0 / 4) (by omega)
      have := chain_cases (y 0) (y 0 / 4)
      exact Or.inl ⟨z, ⟨y 0 / 4, by omega⟩, by
        show y 0 = 4 * (y 0 / 4) ∨ y 0 = 4 * (y 0 / 4) + 1; omega⟩
    · have := h.two z (y 1 / 4) (by omega)
      have := chain_cases (y 1) (y 1 / 4)
      exact Or.inr (Or.inl ⟨z, ⟨y 1 / 4, by omega⟩, by
        show y 1 = 4 * (y 1 / 4) ∨ y 1 = 4 * (y 1 / 4) + 1; omega⟩)
    · have a := h.one z (y 0 / 4) (by omega)
      have b := h.one z (y 1 / 4) (by omega)
      have a' := chain_cases (y 0) (y 0 / 4)
      have b' := chain_cases (y 1) (y 1 / 4)
      have e0 : y 0 = 4 * (⟨y 0 / 4, by omega⟩ : Fin n).val + 1 := by
        show y 0 = 4 * (y 0 / 4) + 1; omega
      have e1 : y 1 = 4 * (⟨y 1 / 4, by omega⟩ : Fin n).val + 1 := by
        show y 1 = 4 * (y 1 / 4) + 1; omega
      refine Or.inr (Or.inr ⟨z, ?_, fun w a b c => (none w a b c).elim⟩)
      rcases fit _ _ e0 e1 with e | ⟨c, hc, hc'⟩
      · exact ⟨.inl ⟨y 0 / 4, by omega⟩, e0, by rw [e]; exact e1⟩
      · exact ⟨.inr c, by show y 0 = 4 * c.1.left.val + 1; rw [hc]; exact e0,
          by show y 1 = 4 * c.1.up.val + 1; rw [hc']; exact e1⟩

/-- The places of the two rulers and the latch. -/
def glue (p : Fin (2 * n + 1) → Nat) : Fin 3 → Nat := fun i =>
  if i = 0 then sum (get p) n - 1 else if i = 1 then sum (fun i => get p (n + i)) n - 1
  else get p (2 * n)

/-- The places of the short bars. -/
def cut (y : Fin 3 → Nat) : Fin (2 * n + 1) → Nat := fun i =>
  if i.val < n then chain (y 0) i.val else if i.val < 2 * n then chain (y 1) (i.val - n) else y 2

theorem cut_left (y : Fin 3 → Nat) {i : Nat} (h : i < n) : get (cut (n := n) y) i = chain (y 0) i := by
  unfold get cut; rw [dif_pos (by omega)]; exact if_pos h

theorem cut_top (y : Fin 3 → Nat) {i : Nat} (h : i < n) :
    get (cut (n := n) y) (n + i) = chain (y 1) i := by
  unfold get cut
  rw [dif_pos (by omega)]
  simp only
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem cut_latch (y : Fin 3 → Nat) : get (cut (n := n) y) (2 * n) = y 2 := by
  unfold get cut
  rw [dif_pos (by omega)]
  simp only
  rw [if_neg (by omega), if_neg (by omega)]

theorem three_ext {y y' : Fin 3 → Nat} (a : y 0 = y' 0) (b : y 1 = y' 1) (c : y 2 = y' 2) : y = y' := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases this with rfl | rfl | rfl <;> assumption

theorem glue_cut (pos : 0 < n) {y : Fin 3 → Nat} (h0 : y 0 ≤ 4 * n - 2) (h1 : y 1 ≤ 4 * n - 2) :
    glue (cut (n := n) y) = y := by
  refine three_ext ?_ ?_ (cut_latch y)
  · show sum (get (cut y)) n - 1 = y 0
    rw [sum_congr fun i hi => cut_left y hi]; exact sum_ruler h0 pos
  · show sum (fun i => get (cut y) (n + i)) n - 1 = y 1
    rw [sum_congr fun i hi => cut_top y hi]; exact sum_ruler h1 pos

theorem calm_congr {A : Puzzle n} {l l' t t' : Nat → Nat} {z : Nat} (pos : 0 < n)
    (hl : ∀ i, i < n → l i = l' i) (ht : ∀ i, i < n → t i = t' i) (h : Calm A l t z) :
    Calm A l' t' z where
  rowl := ⟨fun i hi => hl i hi ▸ h.rowl.low i hi, fun i hi => hl i (by omega) ▸ hl (i + 1) hi ▸
    h.rowl.turn i hi, hl 0 pos ▸ h.rowl.first, hl (n - 1) (by omega) ▸ h.rowl.last⟩
  rowt := ⟨fun i hi => ht i hi ▸ h.rowt.low i hi, fun i hi => ht i (by omega) ▸ ht (i + 1) hi ▸
    h.rowt.turn i hi, ht 0 pos ▸ h.rowt.first, ht (n - 1) (by omega) ▸ h.rowt.last⟩
  low := h.low
  zero := fun z i hi => hl i hi ▸ h.zero z i hi
  two := fun z i hi => ht i hi ▸ h.two z i hi
  one := fun z i hi => by rw [← hl i hi, ← ht i hi]; exact h.one z i hi
  fit := fun i j hi hj a b => h.fit i j hi hj ((hl i hi).trans a) ((ht j hj).trans b)

theorem cut_legal (two : 2 ≤ n) (A : Puzzle n) {y : Fin 3 → Nat} (h : (uncut A).Legal y) :
    ((relay two).opened (answers A)).Legal (cut y) := by
  have pos : 0 < n := by omega
  obtain ⟨_, _, c⟩ := (uncut_calm pos A y).1 h
  refine (relay_calm two A _).2 ?_
  rw [cut_latch]
  exact calm_congr pos (fun i hi => (cut_left y hi).symm) (fun i hi => (cut_top y hi).symm) c

theorem legal_cut (two : 2 ≤ n) (A : Puzzle n) {p : Fin (2 * n + 1) → Nat}
    (h : ((relay two).opened (answers A)).Legal p) : ∃ y, (uncut A).Legal y ∧ p = cut y := by
  have pos : 0 < n := by omega
  have c := (relay_calm two A _).1 h
  obtain ⟨U, hU, eU⟩ := row_chain pos c.rowl
  obtain ⟨V, hV, eV⟩ := row_chain pos c.rowt
  refine ⟨fun i => if i = 0 then U else if i = 1 then V else get p (2 * n),
    (uncut_calm pos A _).2 ⟨hU, hV, calm_congr pos eU eV c⟩, ?_⟩
  funext i
  have lt := i.isLt
  rw [← get_val p]
  show get p i.val = if i.val < n then chain U i.val else if i.val < 2 * n then chain V (i.val - n)
    else get p (2 * n)
  by_cases a : i.val < n
  · rw [if_pos a]; exact eU _ a
  · rw [if_neg a]
    by_cases b : i.val < 2 * n
    · rw [if_pos b, ← eV _ (by omega)]
      show _ = get p (n + (i.val - n))
      rw [show n + (i.val - n) = i.val by omega]
    · rw [if_neg b, show i.val = 2 * n by omega]

theorem cut_up (pos : 0 < n) {y y' : Fin 3 → Nat} {i : Fin 3} (e : y' i = y i + 1)
    (o : ∀ j, j ≠ i → y' j = y j) (h0 : y' 0 ≤ 4 * n - 2) (h1 : y' 1 ≤ 4 * n - 2) :
    ∃ j, Slide j (cut (n := n) y) (cut (n := n) y') := by
  have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases three i with rfl | rfl | rfl
  · obtain ⟨j, hj, s, r⟩ := chain_step pos (U := y 0) (by omega)
    refine ⟨⟨j, by omega⟩, Or.inl ?_, ?_⟩
    · have v : ∀ y : Fin 3 → Nat, cut (n := n) y ⟨j, by omega⟩ = chain (y 0) j := fun y => by
        rw [← get_val (cut y)]; exact cut_left y hj
      rw [v, v, e]; exact s
    · intro k ne
      have ne : k.val ≠ j := fun h => ne (Fin.ext h)
      unfold cut
      rw [e, o 1 (by decide), o 2 (by decide), r _ ne]
  · obtain ⟨j, hj, s, r⟩ := chain_step pos (U := y 1) (by omega)
    refine ⟨⟨n + j, by omega⟩, Or.inl ?_, ?_⟩
    · have v : ∀ y : Fin 3 → Nat, cut (n := n) y ⟨n + j, by omega⟩ = chain (y 1) j := fun y => by
        rw [← get_val (cut y)]; exact cut_top y hj
      rw [v, v, e]; exact s
    · intro k ne
      have ne : k.val ≠ n + j := fun h => ne (Fin.ext h)
      unfold cut
      rw [e, o 0 (by decide), o 2 (by decide)]
      by_cases a : k.val < n
      · rw [if_pos a, if_pos a]
      · rw [if_neg a, if_neg a, r _ (by omega)]
  · refine ⟨⟨2 * n, by omega⟩, Or.inl ?_, ?_⟩
    · have v : ∀ y : Fin 3 → Nat, cut (n := n) y ⟨2 * n, by omega⟩ = y 2 := fun y => by
        rw [← get_val (cut y)]; exact cut_latch y
      rw [v, v]; exact e
    · intro k ne
      have ne : k.val ≠ 2 * n := fun h => ne (Fin.ext h)
      have := k.isLt
      unfold cut
      rw [o 0 (by decide), o 1 (by decide)]
      by_cases a : k.val < n
      · rw [if_pos a, if_pos a]
      · rw [if_neg a, if_neg a, if_pos (by omega), if_pos (by omega)]

theorem glue_up {p p' : Fin (2 * n + 1) → Nat} {i : Fin (2 * n + 1)} (e : p' i = p i + 1)
    (o : ∀ j, j ≠ i → p' j = p j) (s0 : 1 ≤ sum (get p) n) (s1 : 1 ≤ sum (fun i => get p (n + i)) n) :
    ∃ j, Slide j (glue p) (glue p') := by
  have lt := i.isLt
  have e : get p' i.val = get p i.val + 1 := by rw [get_val, get_val]; exact e
  have o : ∀ j, j ≠ i.val → get p' j = get p j := by
    intro j ne
    unfold get
    split
    · exact o _ fun h => ne (congrArg Fin.val h)
    · rfl
  have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have L : sum (get p') n = if i.val < n then sum (get p) n + 1 else sum (get p) n := sum_one e o
  by_cases a : i.val < n
  · have T : sum (fun i => get p' (n + i)) n = sum (fun i => get p (n + i)) n :=
      sum_congr fun k _ => o _ (by omega)
    rw [if_pos a] at L
    refine ⟨0, Or.inl ?_, fun j ne => ?_⟩
    · show sum (get p') n - 1 = sum (get p) n - 1 + 1
      omega
    · rcases three j with rfl | rfl | rfl
      · exact absurd rfl ne
      · show sum (fun i => get p' (n + i)) n - 1 = _; rw [T]; rfl
      · exact o _ (by omega)
  · rw [if_neg a] at L
    by_cases b : i.val < 2 * n
    · have T := sum_one (q := fun i => get p (n + i)) (q' := fun i => get p' (n + i)) (j := i.val - n)
        (by simp only; rw [show n + (i.val - n) = i.val by omega]; exact e)
        (fun k ne => o _ (by omega)) (n := n)
      rw [if_pos (by omega)] at T
      refine ⟨1, Or.inl ?_, fun j ne => ?_⟩
      · show sum (fun i => get p' (n + i)) n - 1 = sum (fun i => get p (n + i)) n - 1 + 1
        omega
      · rcases three j with rfl | rfl | rfl
        · show sum (get p') n - 1 = _; rw [L]; rfl
        · exact absurd rfl ne
        · exact o _ (by omega)
    · have T : sum (fun i => get p' (n + i)) n = sum (fun i => get p (n + i)) n :=
        sum_congr fun k _ => o _ (by omega)
      have z : i.val = 2 * n := by omega
      rw [z] at e
      refine ⟨2, Or.inl e, fun j ne => ?_⟩
      rcases three j with rfl | rfl | rfl
      · show sum (get p') n - 1 = _; rw [L]; rfl
      · show sum (fun i => get p' (n + i)) n - 1 = _; rw [T]; rfl
      · exact absurd rfl ne

/-- **Bars that take turns.** The board of short bars has the same poses and steps as the two long
rulers. -/
theorem relay_twin (two : 2 ≤ n) (A : Puzzle n) :
    Twin Step ((relay two).opened (answers A)).Legal Step (uncut A).Legal glue cut := by
  have pos : 0 < n := by omega
  have gc : ∀ {y}, (uncut A).Legal y → glue (cut (n := n) y) = y := fun h => by
    have := (uncut_calm pos A _).1 h
    exact glue_cut pos this.1 this.2.1
  have large : ∀ {p}, ((relay two).opened (answers A)).Legal p →
      1 ≤ sum (get p) n ∧ 1 ≤ sum (fun i => get p (n + i)) n := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := legal_cut two A hp
    have := (uncut_calm pos A _).1 hy
    rw [sum_congr fun i hi => cut_left y hi, sum_congr fun i hi => cut_top y hi, sum_chain, sum_chain,
      if_pos (by omega), if_pos (by omega)]
    omega
  refine ⟨?_, fun h => cut_legal two A h, ?_, gc, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := legal_cut two A hp
    rw [gc hy]; exact hy
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := legal_cut two A hp
    rw [gc hy]
  · intro p p' hp hp'
    constructor
    · rintro ⟨i, s⟩
      rcases s.one with h | h
      · exact glue_up h s.rest (large hp).1 (large hp).2
      · exact Step.symm (glue_up h (fun j ne => (s.rest j ne).symm) (large hp').1 (large hp').2)
    · obtain ⟨y, hy, rfl⟩ := legal_cut two A hp
      obtain ⟨y', hy', rfl⟩ := legal_cut two A hp'
      rw [gc hy, gc hy']
      have l := (uncut_calm pos A _).1 hy
      have l' := (uncut_calm pos A _).1 hy'
      rintro ⟨i, s⟩
      rcases s.one with h | h
      · exact cut_up pos h s.rest l'.1 l'.2.1
      · exact Step.symm (cut_up pos h (fun j ne => (s.rest j ne).symm) l.1 l.2.1)

theorem relay_is (two : 2 ≤ n) (A : Puzzle n) :
    Is ((relay two).opened (answers A)).Legal A
      fun p => boardLook (by omega) (fun i => 4 * i) Link.left Link.up (glue p) := by
  have b := board_is (by omega) four_far four_low Link.left_ne Link.left_inj Link.over (fun e => by
    rcases e.around with ⟨a, b, _, _, c⟩ | ⟨a, b, _, _, c⟩
    · rw [c, a, b]; exact ⟨rfl, rfl⟩
    · rw [c, a, b]; exact ⟨rfl, rfl⟩) A
  exact b.twin (relay_twin two A)

/-- **Theorem 1 of the note.** For `n` at least 2 there is a machine with `2n + 1` bars, nothing to
set and at most `6 · 2^((n+2)/4) - 1` places on each bar (division rounded down) whose closed parts
are all puzzles on `n` named states. One rule tells the place from the pose for all puzzles. -/
theorem short_bars (two : 2 ≤ n) :
    ∃ (M : Machine (Fin (2 * n + 1))) (look : (Fin (2 * n + 1) → Nat) → Fin n ⊕ Link n),
      (∀ i, M.top i + 1 ≤ 6 * 2 ^ ((n + 2) / 4) - 1) ∧ HoldsAll M fun _ => look := by
  refine ⟨(relay two).atlas, _, ?_, holds_of_marks (relay two) (two_bars (by omega)) rfl _
    (relay_is two)⟩
  intro i
  have sh : share (relay two).owner i (pairs n) ≤ (n + 2) / 4 := by
    have own : ∀ e : Link n, (relay two).owner e.num = i →
        (e.dist % 2 = 1 ∧ i.val = e.left.val) ∨ (e.dist % 2 = 0 ∧ i.val = n + e.up.val) := by
      intro e h
      have h : (if (pairNo two e.num).dist % 2 = 1 then (pairNo two e.num).left.val
        else n + (pairNo two e.num).up.val) = i.val := congrArg Fin.val h
      rw [pairNo_num] at h
      by_cases o : e.dist % 2 = 1
      · rw [if_pos o] at h; exact Or.inl ⟨o, h.symm⟩
      · rw [if_neg o] at h; exact Or.inr ⟨by omega, h.symm⟩
    have near : ∀ e : Link n, 1 ≤ e.dist ∧ 2 * e.dist ≤ n := by
      intro e
      have a := e.lt
      rcases e.around with ⟨_, _, c, d, _⟩ | ⟨_, _, c, d, _⟩ <;> omega
    refine share_le (fun k => ((pairNo two k).dist - 1) / 2) ?_ ?_
    · intro k hk h
      obtain ⟨e, rfl⟩ := Link.num_onto hk
      simp only [pairNo_num]
      have := near e
      have := own e h
      omega
    · intro k l hk hl h h' eq
      obtain ⟨e, rfl⟩ := Link.num_onto hk
      obtain ⟨f, rfl⟩ := Link.num_onto hl
      simp only [pairNo_num] at eq
      have ne := near e
      have nf := near f
      have x := e.left.isLt
      have y := f.left.isLt
      refine congrArg Link.num ?_
      rcases own e h with ⟨o, q⟩ | ⟨o, q⟩ <;> rcases own f h' with ⟨o', q'⟩ | ⟨o', q'⟩
      · have dd : e.dist = f.dist := by omega
        rcases e.around with ⟨c, _, d, _⟩ | ⟨c, _, d, _⟩ <;>
          rcases f.around with ⟨c', _, d', _⟩ | ⟨c', _, d', _⟩ <;> rw [c] at q <;> rw [c'] at q' <;>
          first | exact Link.ext' (by omega) (by omega) | omega
      · omega
      · omega
      · have dd : e.dist = f.dist := by omega
        rcases e.around with ⟨_, c, d, _⟩ | ⟨_, c, d, _⟩ <;>
          rcases f.around with ⟨_, c', d', _⟩ | ⟨_, c', d', _⟩ <;> rw [c] at q <;> rw [c'] at q' <;>
          first | exact Link.ext' (by omega) (by omega) | omega
  have size : (relay two).size i ≤ 6 := by
    show (if i.val = 2 * n then 2 else 4) + 2 ≤ 6
    split <;> omega
  have pos : 1 ≤ 2 ^ share (relay two).owner i (pairs n) := Nat.pos_pow_of_pos _ (by decide)
  have big : 2 ≤ (relay two).size i := Nat.le_add_left _ _
  have one := Nat.mul_le_mul pos big
  have all := Nat.mul_le_mul size (Nat.pow_le_pow_right (n := 2) (by decide) sh)
  show 2 ^ share (relay two).owner i (pairs n) * (relay two).size i - 2 + 1 ≤ _
  rw [Nat.mul_comm] at all
  generalize 2 ^ share (relay two).owner i (pairs n) * (relay two).size i = x at *
  omega

end Relay

/-! ## The bounds -/

section Bounds
variable {n N : Nat}

/-- **Long bars are needed.** If the closed parts of a machine with `N` bars are all puzzles on `n`
named states and no bar has more than `l` places, then `2^m (n + m/2)` is at most `l^N`, where
`m = n (n-1) / 2`. The reading may be chosen anew for each puzzle. -/
theorem long_bars {l : Nat} {M : Machine (Fin N)} {look : Puzzle n → (Fin N → Nat) → Fin n ⊕ Link n}
    (h : HoldsAll M look) (short : ∀ i, M.top i + 1 ≤ l) :
    2 ^ (n * (n - 1) / 2) * (2 * n + n * (n - 1) / 2) ≤ 2 * l ^ N :=
  Nat.le_trans (poses_needed h) (Nat.mul_le_mul_left 2 (prod_le short))

/-- The same without the factor for the states: `2^m` is at most `l^N`. -/
theorem long_bars_simple {l : Nat} {M : Machine (Fin N)}
    {look : Puzzle n → (Fin N → Nat) → Fin n ⊕ Link n} (one : 1 ≤ n)
    (h : HoldsAll M look) (short : ∀ i, M.top i + 1 ≤ l) :
    2 ^ (n * (n - 1) / 2) ≤ l ^ N := by
  have a := long_bars h short
  have b : 2 ^ (n * (n - 1) / 2) * 2 ≤ 2 ^ (n * (n - 1) / 2) * (2 * n + n * (n - 1) / 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Some machine with `N` bars of at most `l` places has all puzzles on `n` named states as its
closed parts. -/
def Enough (n N l : Nat) : Prop :=
  ∃ (M : Machine (Fin N)) (look : Puzzle n → (Fin N → Nat) → Fin n ⊕ Link n),
    (∀ i, M.top i + 1 ≤ l) ∧ HoldsAll M look

theorem least_some {C : Nat → Prop} : ∀ b, C b → ∃ l, Least C l ∧ l ≤ b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro hb
    by_cases h : ∃ k, k < b ∧ C k
    · obtain ⟨k, lt, hk⟩ := h
      obtain ⟨l, hl, le⟩ := ih k lt hk
      exact ⟨l, hl, by omega⟩
    · refine ⟨b, ⟨hb, fun k hk => ?_⟩, Nat.le_refl _⟩
      refine Classical.byContradiction fun c => h ⟨k, by omega, hk⟩

/-- **Theorem 2 of the note.** Let `n` be at least 2 and `N` at least 3, and let `m = n (n-1) / 2`.
Let `l` be the least number of places of the longest bar among all machines with `N` bars whose
closed parts are all puzzles on `n` named states. Then `2^m ≤ l^N ≤ (4n²)^N 2^m`. So the logarithm
of `l` to base two lies between `m / N` and `m / N + 2 log n + 2`. -/
theorem longest_bar (two : 2 ≤ n) (hN : 3 ≤ N) : ∃ l, Least (Enough n N) l ∧
    2 ^ (n * (n - 1) / 2) ≤ l ^ N ∧ l ^ N ≤ (4 * (n * n)) ^ N * 2 ^ (n * (n - 1) / 2) := by
  obtain ⟨M, look, short, holds⟩ := many_bars two hN
  obtain ⟨l, least, le⟩ := least_some (C := Enough n N) _ ⟨M, fun _ => look, short, holds⟩
  refine ⟨l, least, ?_, ?_⟩
  · obtain ⟨⟨M', look', s, h⟩, _⟩ := least
    exact long_bars_simple (by omega) h s
  · generalize n * (n - 1) / 2 = m at le ⊢
    have q : (m + (N - 1)) / N * N ≤ m + N := by
      have := Nat.div_mul_le_self (m + (N - 1)) N; omega
    have a : l ^ N ≤ (2 * (n * n) * 2 ^ ((m + (N - 1)) / N)) ^ N :=
      Nat.pow_le_pow_left (Nat.le_trans le (Nat.sub_le _ _)) N
    have b : 2 ^ ((m + (N - 1)) / N * N) ≤ 2 ^ (m + N) := Nat.pow_le_pow_right (by decide) q
    have c : (4 * (n * n)) ^ N = (2 * (n * n)) ^ N * 2 ^ N := by
      rw [← Nat.mul_pow]; congr 1; omega
    rw [Nat.mul_pow, ← Nat.pow_mul] at a
    refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left _ b) ?_)
    rw [c, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ m)]
    exact Nat.le_refl _

theorem pow_lt {a b : Nat} (h : a < b) : ∀ k, a ^ (k + 1) < b ^ (k + 1)
  | 0 => by rw [Nat.pow_one, Nat.pow_one]; exact h
  | k + 1 => by
    rw [Nat.pow_succ a, Nat.pow_succ b]
    have x := Nat.mul_le_mul_left (a ^ (k + 1)) (Nat.le_of_lt h)
    have y := Nat.mul_lt_mul_of_pos_right (pow_lt h k) (Nat.zero_lt_of_lt h)
    omega

/-- **The machine of `short_bars` is right up to the factor 12.** Every machine with `2n + 1` bars
whose closed parts are all puzzles on `n` named states has a bar with at least one twelfth of
`6 · 2^((n+2)/4)` places. -/
theorem twelfth {l : Nat} {M : Machine (Fin (2 * n + 1))}
    {look : Puzzle n → (Fin (2 * n + 1) → Nat) → Fin n ⊕ Link n} (one : 1 ≤ n)
    (h : HoldsAll M look) (short : ∀ i, M.top i + 1 ≤ l) : 6 * 2 ^ ((n + 2) / 4) ≤ 12 * l := by
  have a := long_bars_simple one h short
  rw [← pairs_eq] at a
  refine Classical.byContradiction fun c => ?_
  have lt : 2 * l < 2 ^ ((n + 2) / 4) := by omega
  have b := pow_lt lt (2 * n)
  rw [Nat.mul_pow, ← Nat.pow_mul] at b
  have d : 2 ^ ((n + 2) / 4 * (2 * n + 1)) ≤ 2 ^ (2 * n + 1 + pairs n) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    have t : 4 * ((n + 2) / 4) ≤ n + 2 := by omega
    have t := Nat.mul_le_mul_right (2 * n + 1) t
    rw [Nat.mul_assoc] at t
    have e := twice_pairs n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have s : (k + 1 + 2) * (2 * (k + 1) + 1) = 2 * (k * k) + 9 * k + 9 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm k 2 k]; omega
    have s' : (k + 1) * (k + 1 - 1) = k * k + k := by
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.pow_add] at d
  have e := Nat.mul_le_mul_left (2 ^ (2 * n + 1)) a
  omega

/-- Eight states: 17 bars with at most 23 places hold all `2^28` puzzles, with nothing to set. -/
theorem eight_short : ∃ (M : Machine (Fin 17)) (look : (Fin 17 → Nat) → Fin 8 ⊕ Link 8),
    (∀ i, M.top i + 1 ≤ 23) ∧ HoldsAll M fun _ => look := short_bars (n := 8) (by decide)

/-- **What a closed part is, in plain words.** In the part of the puzzle `A`, every state is shown
by some pose, and a player gets from a pose that shows `s` to a pose that shows `t` without showing
a third state on the way exactly when `s = t` or `A` joins them. -/
theorem plain {I : Type} {P : (I → Nat) → Prop} {A : Puzzle n} {look : (I → Nat) → Fin n ⊕ Link n}
    (h : Is P A look) : (∀ s, ∃ p, P p ∧ look p = .inl s) ∧
    ∀ s t p q, P p → P q → look p = .inl s → look q = .inl t →
      (Path Step (fun x => P x ∧ ∀ u, look x = .inl u → u = s ∨ u = t) p q ↔
        s = t ∨ ∃ e : Link n, A e = true ∧ ((e.lo = s ∧ e.hi = t) ∨ (e.lo = t ∧ e.hi = s))) := by
  obtain ⟨R, ex, lk⟩ := h
  have at' : ∀ {p s}, P p → look p = .inl s → R.cells (.station s) p := by
    intro p s hp hs
    obtain ⟨q, hq⟩ := R.cover hp
    have := lk q p hq
    rw [hs] at this
    rcases q with i | e
    · have : s = i := Sum.inl.inj this
      rw [this]; exact hq
    · exact Sum.noConfusion this
  refine ⟨fun s => ?_, fun s t p q hp hq hs ht => ?_⟩
  · obtain ⟨p, hp⟩ := (ex.simple (.station s)).some
    exact ⟨p, R.legal hp, lk _ _ hp⟩
  · have key := Reading.neighbours ex Step.symm (at' hp hs) (at' hq ht)
    have same : (fun x => P x ∧ ∀ u, look x = .inl u → u = s ∨ u = t) =
        fun x => P x ∧ ∀ u, R.cells (.station u) x → u = s ∨ u = t := by
      funext x
      refine propext ⟨fun h => ⟨h.1, fun u k => h.2 u (lk _ _ k)⟩,
        fun h => ⟨h.1, fun u k => h.2 u (at' h.1 k)⟩⟩
    rw [same]
    refine key.trans (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨⟨e, he⟩, k⟩; exact ⟨e, he, k⟩
    · rintro ⟨e, he, k⟩; exact ⟨⟨e, he⟩, k⟩

/-- The plate has as many posts to set as there are pairs of states: every number below
`n (n-1) / 2` belongs to exactly one pair. -/
theorem posts_to_set (n : Nat) : (∀ e : Link n, e.num < n * (n - 1) / 2) ∧
    (∀ e f : Link n, e.num = f.num → e = f) ∧ ∀ k, k < n * (n - 1) / 2 → ∃ e : Link n, e.num = k := by
  rw [← pairs_eq]
  exact ⟨Link.num_lt, fun _ _ => Link.num_inj, fun _ => Link.num_onto⟩

/-- Eight states need 28 posts and bars with 23 places. -/
theorem eight_states : 8 * (8 - 1) / 2 = 28 ∧ (plate 8 (posts fun _ => true)).top 0 + 1 = 23 :=
  ⟨by decide, by decide⟩

end Bounds

end OnePlate
