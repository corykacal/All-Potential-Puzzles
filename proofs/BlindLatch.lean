/-!
WORK IN PROGRESS. Everything in this file is proved. The version for the solid box is missing.

Hidden work and closed eyes for puzzles with one-way moves.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.

The machine of `OneLatch.lean` has hidden parts that move between the moves that a player sees. This
file counts those pushes, and it gives fixed lists of pushes that work with closed eyes. A push that
is blocked does nothing.

What is proved about the machine of plates:

* `goes_eight` and `eight_needed`. Between resting states one move of the puzzle needs exactly eight
  pushes, and no fewer.
* `goes_sure` and `sure_length`. One fixed list of pushes leads from every legal state to the resting
  state of a wished position if the puzzle has this move.
* `goes_round`, `crank_wishes` and `turns_needed`. A form with one crank that turns one way for ever.
  The other hand only sets sliders in between.

Missing. The same for the plates and rods of the solid box, where the rods have to be pushed too.
-/

namespace BlindLatch
open PlatesOnRods OneLatch

variable {I J M P S V : Type} {n m : Nat}

/-! ### Lists of pushes -/

/-- The state after a list of pushes. The function `act` says what one push does. -/
def run (act : M → S → S) : List M → S → S
  | [], s => s
  | m :: l, s => run act l (act m s)

open Classical in
/-- What the player writes down during a list of pushes: every new reading, one after the other. -/
noncomputable def news (act : M → S → S) (read : S → P) : List M → S → List P
  | [], _ => []
  | m :: l, s =>
    if read (act m s) = read s then news act read l (act m s)
    else read (act m s) :: news act read l (act m s)

/-- The list `l` of pushes leads from `s` to `t`, and on the way the player sees the new readings
`w` and no others. -/
def Goes (act : M → S → S) (read : S → P) (l : List M) (s : S) (w : List P) (t : S) : Prop :=
  run act l s = t ∧ news act read l s = w

section goes

variable {act : M → S → S} {read : S → P} {l l' : List M} {s t u : S} {w w' : List P} {x : M}

theorem Goes.nil : Goes act read [] s [] s := ⟨rfl, rfl⟩

theorem Goes.cons (h : act x s = t) (e : read t = read s) (q : Goes act read l t w u) :
    Goes act read (x :: l) s w u := by
  subst h
  refine ⟨q.1, ?_⟩
  rw [news, if_pos e]
  exact q.2

theorem Goes.fresh (h : act x s = t) (e : read t ≠ read s) (q : Goes act read l t w u) :
    Goes act read (x :: l) s (read t :: w) u := by
  subst h
  refine ⟨q.1, ?_⟩
  rw [news, if_neg e, q.2]

theorem Goes.append (p : Goes act read l s w t) (q : Goes act read l' t w' u) :
    Goes act read (l ++ l') s (w ++ w') u := by
  induction l generalizing s w with
  | nil =>
    obtain ⟨rfl, rfl⟩ := p
    exact q
  | cons x l ih =>
    obtain ⟨a, b⟩ := p
    by_cases e : read (act x s) = read s
    · rw [news, if_pos e] at b
      exact .cons rfl e (ih ⟨a, b⟩)
    · rw [news, if_neg e] at b
      rw [← b]
      exact .fresh rfl e (ih ⟨a, rfl⟩)

/-- Two lists without news, one after the other. -/
theorem Goes.then (p : Goes act read l s [] t) (q : Goes act read l' t w u) :
    Goes act read (l ++ l') s w u := p.append q

theorem Goes.one (h : act x s = t) (e : read t = read s) : Goes act read [x] s [] t :=
  .cons h e .nil

/-- A list of pushes can be carried over to another machine. -/
theorem goes_map {M' S' : Type} {act' : M' → S' → S'} {read' : S' → P} (f : S → S') (c : M → M')
    (read_same : ∀ s, read' (f s) = read s) : ∀ {l : List M} {s t : S} {w : List P},
    (∀ x, x ∈ l → ∀ s, act' (c x) (f s) = f (act x s)) → Goes act read l s w t →
    Goes act' read' (l.map c) (f s) w (f t) := by
  intro l
  induction l with
  | nil =>
    intro s t w _ ⟨a, b⟩
    subst a
    subst b
    exact .nil
  | cons x l ih =>
    intro s t w step ⟨a, b⟩
    have here := step x (List.mem_cons_self _ _) s
    have later := fun y hy => step y (List.mem_cons_of_mem _ hy)
    by_cases e : read (act x s) = read s
    · rw [news, if_pos e] at b
      exact .cons here (by rw [read_same, read_same, e]) (ih later ⟨a, b⟩)
    · rw [news, if_neg e] at b
      rw [← b, ← read_same (act x s)]
      exact .fresh here (by rw [read_same, read_same]; exact e) (ih later ⟨a, rfl⟩)

end goes

/-! ### Pushing one piece -/

open Classical in
/-- The state `s` with piece `i` at the place `b`. -/
noncomputable def set (s : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j = i then b else s j

open Classical in
/-- **A push.** It names a piece and the place where it should go. The piece goes there when the new
state is legal and the house rule allows the move. Otherwise the piece is blocked and nothing
happens. The player is not told which of the two it was. -/
noncomputable def push (law : (I → Bool) → (I → Bool) → Prop) (L : (I → Bool) → Prop)
    (x : I × Bool) (s : I → Bool) : I → Bool :=
  if L (set s x.1 x.2) ∧ law s (set s x.1 x.2) then set s x.1 x.2 else s

section push

variable {law : (I → Bool) → (I → Bool) → Prop} {L : (I → Bool) → Prop} {s t : I → Bool} {i : I}
  {b : Bool}

theorem set_same (s : I → Bool) (i : I) (b : Bool) : set s i b i = b := if_pos rfl

theorem set_other (s : I → Bool) {i j : I} (b : Bool) (h : j ≠ i) : set s i b j = s j := if_neg h

theorem set_eq (h : t i = b) (rest : ∀ j, j ≠ i → t j = s j) : set s i b = t := by
  funext j
  by_cases e : j = i
  · rw [e, set_same, h]
  · rw [set_other s b e, rest j e]

theorem set_idle (h : s i = b) : set s i b = s := set_eq h fun _ _ => rfl

/-- A push that leads to a legal state and obeys the house rule is not blocked. -/
theorem push_ok (e : set s i b = t) (ok : L t) (o : law s t) : push law L (i, b) s = t := by
  subst e
  exact if_pos ⟨ok, o⟩

/-- A piece that is already there stays there. -/
theorem push_idle (h : s i = b) : push law L (i, b) s = s := by
  unfold push
  simp only [set_idle h]
  split <;> rfl

/-- A piece that would make the state illegal is blocked. -/
theorem push_blocked (no : ¬ L (set s i b)) : push law L (i, b) s = s :=
  if_neg fun h => no h.1

/-- A push does nothing or it is a legal move. -/
theorem push_moves (ok : L s) (x : I × Bool) :
    push law L x s = s ∨ Moves law L s (push law L x s) := by
  unfold push
  split
  · rename_i h
    by_cases e : s x.1 = x.2
    · exact Or.inl (set_idle e)
    · refine Or.inr ⟨ok, h.1, ⟨x.1, ?_, fun j hj => set_other s _ hj⟩, h.2⟩
      rw [set_same]
      exact fun e' => e e'.symm
  · exact Or.inl rfl

end push

/-! ### Pushes of the machine with a latch -/

section rows

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {A B : Fin (n + 3) → Bool} {p q b : Bool}
  {u v x : Fin (n + 3)}

theorem set_left : set (state σ A B p q) (.left x) b = state σ (set A x b) B p q := by
  refine set_eq (set_same A x b) fun j hj => ?_
  cases j with
  | left y => exact set_other A b fun e => hj (by rw [e])
  | _ => rfl

theorem set_right : set (state σ A B p q) (.right x) b = state σ A (set B x b) p q := by
  refine set_eq (set_same B x b) fun j hj => ?_
  cases j with
  | right y => exact set_other B b fun e => hj (by rw [e])
  | _ => rfl

theorem set_latch : set (state σ A B p q) .latch b = state σ A B b q := by
  refine set_eq rfl fun j hj => ?_
  cases j <;> first | rfl | exact absurd rfl hj

theorem set_button : set (state σ A B p q) .button b = state σ A B p b := by
  refine set_eq rfl fun j hj => ?_
  cases j <;> first | rfl | exact absurd rfl hj

/-- A row in which `u` is on and nothing else is the row `only u`. -/
theorem only_eq (on : A u = true) (one : ∀ x, A x = true → x = u) : A = only u := by
  funext x
  rw [Bool.eq_iff_iff, only_iff]
  exact ⟨one x, fun e => e ▸ on⟩

end rows

/-- Every state is known when we know its rows, its latch and its button. -/
theorem state_of {σ : Fin (n + 3) → Fin (n + 2) → Bool} {s : Shown n → Bool} (sσ : Set σ s) :
    s = state σ (fun u => s (.left u)) (fun v => s (.right v)) (s .latch) (s .button) := by
  have e : (fun u i => s (.switch u i)) = σ := funext fun u => funext fun i => sσ u i
  have h := state_eq s
  rw [e] at h
  exact h

/-! ### The list that brings the box home -/

/-- All plates of the left row are pushed to `b`. -/
def lefts (b : Bool) (l : List (Fin (n + 3))) : List (Shown n × Bool) := l.map fun x => (.left x, b)

/-- All plates of the right row in the list `l` are pushed to `b`. -/
def rights (b : Bool) (l : List (Fin (n + 3))) : List (Shown n × Bool) :=
  l.map fun x => (.right x, b)

/-- **The way home.** Push in the whole left row, then the button. Pull out the whole left row, then
the latch, then the button. This is the same list for all positions and all puzzles. -/
def home (n : Nat) : List (Shown n × Bool) :=
  lefts true (fins (n + 3)) ++ ((.button, true) :: (lefts false (fins (n + 3)) ++
    [(.latch, false), (.button, false)]))

theorem home_length : (home n).length = 2 * (n + 3) + 3 := by
  simp only [home, lefts, List.length_append, List.length_cons, List.length_map, fins_length,
    List.length_nil]
  omega

section homes

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P) {σ : Fin (n + 3) → Fin (n + 2) → Bool} {A B : Fin (n + 3) → Bool}
  {p q : Bool} {u v : Fin (n + 3)}

include wheel

/-- The house rule allows every move of a plate in the two rows. -/
theorem law_rows {A' B' : Fin (n + 3) → Bool} : law (state σ A B p q) (state σ A' B' p q) :=
  wheel _ _ ⟨fun _ _ => rfl, Or.inl rfl⟩

/-- While the latch is in, pushing in plates of the left row puts in all that the switches allow. -/
theorem lefts_on : ∀ (l : List (Fin (n + 3))) {A : Fin (n + 3) → Bool},
    Legal (state σ A (only v) true q) → ∃ A', Legal (state σ A' (only v) true q) ∧
      (∀ x, A x = true → A' x = true) ∧ (∀ x, x ∈ l → Linked σ x v → A' x = true) ∧
      Goes (push law Legal) (reading name) (lefts true l) (state σ A (only v) true q) []
        (state σ A' (only v) true q)
  | [], A, ok => ⟨A, ok, fun _ h => h, fun _ h => absurd h (List.not_mem_nil _), .nil⟩
  | x :: l, A, ok => by
    by_cases link : Linked σ x v
    · have ok' : Legal (state σ (set A x true) (only v) true q) := by
        refine legal_in ⟨x, set_same _ _ _⟩ (fun y hy => ?_) fun hq => ?_
        · by_cases e : y = x
          · exact e ▸ link
          · rw [set_other _ _ e] at hy
            intro i hi
            refine ok.linked y i hy ?_
            rw [hi]
            exact only_iff.2 rfl
        · by_cases e : v = x
          · rw [e, set_same]
          · rw [set_other _ _ e]
            exact ok.home hq v (only_iff.2 rfl)
      obtain ⟨A', ok'', more, all, goes⟩ := lefts_on l ok'
      refine ⟨A', ok'', fun y hy => more y ?_, fun y hy hl => ?_, .cons (push_ok set_left ok'
        (law_rows wheel)) ?_ goes⟩
      · by_cases e : y = x
        · rw [e, set_same]
        · rw [set_other _ _ e, hy]
      · rcases List.mem_cons.1 hy with e | h
        · exact more y (by rw [e, set_same])
        · exact all y h hl
      · show name _ = name _
        rw [seen_in ok, seen_in ok']
    · obtain ⟨A', ok', more, all, goes⟩ := lefts_on l ok
      refine ⟨A', ok', more, fun y hy hl => ?_, .cons (push_blocked ?_) rfl goes⟩
      · rcases List.mem_cons.1 hy with e | h
        · exact absurd (e ▸ hl) link
        · exact all y h hl
      · intro bad
        rw [set_left] at bad
        refine link fun i hi => bad.linked x i (set_same _ _ _) ?_
        rw [hi]
        exact only_iff.2 rfl

/-- While the button is in, it holds the shown position in the left row. All other plates of the
row can be pulled out. -/
theorem lefts_off : ∀ (l : List (Fin (n + 3))) {A : Fin (n + 3) → Bool},
    Legal (state σ A (only v) true true) → ∃ A', Legal (state σ A' (only v) true true) ∧
      (∀ x, A' x = true → A x = true) ∧ (∀ x, x ∈ l → A' x = true → x = v) ∧
      Goes (push law Legal) (reading name) (lefts false l) (state σ A (only v) true true) []
        (state σ A' (only v) true true)
  | [], A, ok => ⟨A, ok, fun _ h => h, fun _ h => absurd h (List.not_mem_nil _), .nil⟩
  | x :: l, A, ok => by
    have on : A v = true := ok.home rfl v (only_iff.2 rfl)
    by_cases e : x = v
    · obtain ⟨A', ok', less, all, goes⟩ := lefts_off l ok
      refine ⟨A', ok', less, fun y hy h => ?_, .cons (push_blocked ?_) rfl goes⟩
      · rcases List.mem_cons.1 hy with e' | h'
        · exact e'.trans e
        · exact all y h' h
      · intro bad
        rw [set_left] at bad
        have h : set A x false v = true := bad.home rfl v (only_iff.2 rfl)
        rw [← e, set_same] at h
        exact absurd h (by simp)
    · have ok' : Legal (state σ (set A x false) (only v) true true) := by
        have on' : set A x false v = true := by rw [set_other _ _ fun h => e h.symm, on]
        refine legal_in ⟨v, on'⟩ (fun y hy => ?_) fun _ => on'
        by_cases e' : y = x
        · rw [e', set_same] at hy
          exact absurd hy (by simp)
        · rw [set_other _ _ e'] at hy
          intro i hi
          refine ok.linked y i hy ?_
          rw [hi]
          exact only_iff.2 rfl
      obtain ⟨A', ok'', less, all, goes⟩ := lefts_off l ok'
      refine ⟨A', ok'', fun y hy => ?_, fun y hy h => ?_, .cons (push_ok set_left ok'
        (law_rows wheel)) ?_ goes⟩
      · have h := less y hy
        by_cases e' : y = x
        · rw [e', set_same] at h
          exact absurd h (by simp)
        · rwa [set_other _ _ e'] at h
      · rcases List.mem_cons.1 hy with e' | h'
        · have h := less y h
          rw [e', set_same] at h
          exact absurd h (by simp)
        · exact all y h' h
      · show name _ = name _
        rw [seen_in ok, seen_in ok']

omit wheel in
/-- While the latch is out, the left row can't be moved at all. -/
theorem left_rests (x : Fin (n + 3)) (b : Bool) :
    push law Legal (.left x, b) (state σ (only u) B false q) = state σ (only u) B false q := by
  by_cases e : only u x = b
  · exact push_idle e
  · refine push_blocked fun bad => e ?_
    rw [set_left] at bad
    cases b with
    | true =>
      by_cases h : x = u
      · exact only_iff.2 h
      · exfalso
        refine h (bad.oneLeft rfl x u (set_same _ _ _) ?_)
        show set (only u) x true u = true
        rw [set_other _ _ fun e => h e.symm]
        exact only_iff.2 rfl
    | false =>
      cases h : only u x with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨y, hy⟩ := bad.someLeft
        have hy : set (only u) x false y = true := hy
        by_cases e' : y = x
        · rw [e', set_same] at hy
          exact absurd hy (by simp)
        · rw [set_other _ _ e'] at hy
          exact e' ((only_iff.1 hy).trans (only_iff.1 h).symm)

omit wheel in
theorem lefts_rest (b : Bool) :
    ∀ l : List (Fin (n + 3)), Goes (push law Legal) (reading name) (lefts b l)
      (state σ (only u) B false q) [] (state σ (only u) B false q)
  | [] => .nil
  | x :: l => .cons (left_rests x b) rfl (lefts_rest b l)

omit wheel in
/-- The button may always be out. -/
theorem legal_no_button (ok : Legal (state σ A B p q)) : Legal (state σ A B p false) where
  linked := ok.linked
  someLeft := ok.someLeft
  someRight := ok.someRight
  oneLeft := ok.oneLeft
  oneRight := ok.oneRight
  home h := absurd h (by simp [state])

/-- **The list `home` works from every legal state.** The left row, the latch and the button come to
rest. The right row stays as it is, and nothing that is shown changes. -/
theorem goes_home {s : Shown n → Bool} (hs : Legal s) (sσ : Set σ s) :
    Legal (state σ (only (seen s)) (fun v => s (.right v)) false false) ∧
    Goes (push law Legal) (reading name) (home n) s []
      (state σ (only (seen s)) (fun v => s (.right v)) false false) := by
  obtain ⟨v, hv⟩ : ∃ v, v = seen s := ⟨_, rfl⟩
  rw [← hv]
  have e := state_of sσ
  cases c : s .latch with
  | false =>
    have left : (fun u => s (.left u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.left_iff c u, only_iff, hv]
    obtain ⟨B, hB⟩ : ∃ B, B = fun v => s (.right v) := ⟨_, rfl⟩
    rw [← hB, left, c] at e
    rw [← hB]
    generalize s .button = q at e
    have ok : Legal (state σ (only v) B false q) := e ▸ hs
    have calm := legal_no_button ok
    refine ⟨calm, ?_⟩
    rw [e]
    -- The button may go in here or not.
    obtain ⟨q', hq', ok'⟩ : ∃ q', push law Legal (.button, true) (state σ (only v) B false q) =
        state σ (only v) B false q' ∧ Legal (state σ (only v) B false q') := by
      unfold push
      split
      · rename_i h
        exact ⟨true, set_button, set_button (b := true) ▸ h.1⟩
      · exact ⟨q, rfl, ok⟩
    have seen_same : ∀ {q q'}, Legal (state σ (only v) B false q) →
        Legal (state σ (only v) B false q') →
        reading name (state σ (only v) B false q) = reading name (state σ (only v) B false q') :=
      fun h h' => congrArg name ((seen_out h).trans (seen_out h').symm)
    refine (lefts_rest name true _).then (.cons hq' (seen_same ok' ok)
      ((lefts_rest name false _).then (.cons (push_idle rfl) rfl (.cons ?_
        (seen_same calm ok') .nil))))
    cases q' with
    | false => exact push_idle rfl
    | true => exact push_ok set_button calm (wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩)
  | true =>
    have right : (fun u => s (.right u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.right_iff c u, only_iff, hv]
    obtain ⟨A, hA⟩ : ∃ A, A = fun v => s (.left v) := ⟨_, rfl⟩
    rw [right, ← hA, c] at e
    rw [right]
    generalize s .button = q at e
    have ok : Legal (state σ A (only v) true q) := e ▸ hs
    have calm : Legal (state σ (only v) (only v) false false) := calm_legal σ v
    refine ⟨calm, ?_⟩
    rw [e]
    obtain ⟨A', ok1, -, all, goes⟩ := lefts_on wheel name (fins (n + 3)) ok
    have on : A' v = true := all v (fins_complete _ v) (linked_self σ v)
    have ok2 : Legal (state σ A' (only v) true true) :=
      legal_in ⟨v, on⟩ (fun x hx i hi => ok1.linked x i hx (by rw [hi]; exact only_iff.2 rfl))
        fun _ => on
    have press : push law Legal (.button, true) (state σ A' (only v) true q) =
        state σ A' (only v) true true := by
      cases q with
      | true => exact push_idle rfl
      | false => exact push_ok set_button ok2 (wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩)
    obtain ⟨A'', ok3, -, none, goes'⟩ := lefts_off wheel name (fins (n + 3)) ok2
    have e3 : A'' = only v := only_eq (ok3.home rfl v (only_iff.2 rfl)) fun x hx =>
      none x (fins_complete _ x) hx
    rw [e3] at goes' ok3
    have ok4 := (free_latch (σ := σ) (v := v) wheel).2.1
    refine goes.then (.cons press (congrArg name ((seen_in ok2).trans (seen_in ok1).symm))
      (goes'.then (.cons (push_ok set_latch ok4 (free_latch wheel).2.2.2)
        (congrArg name ((seen_out ok4).trans (seen_in ok3).symm))
        (.cons (push_ok set_button calm (free_button wheel).2.2.2)
          (congrArg name ((seen_out calm).trans (seen_out ok4).symm)) .nil))))

/-! ### The list for one position -/

/-- Plates of the right row are pulled out one after the other. Some plate stays in, and a plate of
the list stays in only if it is alone. -/
theorem rights_off : ∀ (l : List (Fin (n + 3))) {B : Fin (n + 3) → Bool},
    Legal (state σ (only u) B false false) → ∃ B', Legal (state σ (only u) B' false false) ∧
      (∀ x, B' x = true → B x = true) ∧ (∀ x, B x = true → x ∉ l → B' x = true) ∧
      (∀ x, x ∈ l → B' x = true → ∀ y, B' y = true → y = x) ∧
      Goes (push law Legal) (reading name) (rights false l) (state σ (only u) B false false) []
        (state σ (only u) B' false false)
  | [], B, ok => ⟨B, ok, fun _ h => h, fun _ h _ => h, fun _ h => absurd h (List.not_mem_nil _),
      .nil⟩
  | x :: l, B, ok => by
    have link : ∀ v, B v = true → Linked σ u v := fun v hv i hi =>
      ok.linked u i (only_iff.2 rfl) (by rw [hi]; exact hv)
    by_cases alone : ∃ y, y ≠ x ∧ B y = true
    · obtain ⟨y, ne, hy⟩ := alone
      have ok' : Legal (state σ (only u) (set B x false) false false) := by
        refine legal_out ⟨y, by rw [set_other _ _ ne, hy]⟩ (fun v hv => ?_) (by simp)
        by_cases e : v = x
        · rw [e, set_same] at hv
          exact absurd hv (by simp)
        · rw [set_other _ _ e] at hv
          exact link v hv
      obtain ⟨B', ok'', less, keep, one, goes⟩ := rights_off l ok'
      have gone : B' x ≠ true := fun h => by
        have h := less x h
        rw [set_same] at h
        exact absurd h (by simp)
      refine ⟨B', ok'', fun v hv => ?_, fun v hv out => ?_, fun v hv h => ?_,
        .cons (push_ok set_right ok' (law_rows wheel)) ?_ goes⟩
      · have h := less v hv
        by_cases e : v = x
        · exact absurd (e ▸ hv) gone
        · rwa [set_other _ _ e] at h
      · have ne : v ≠ x := fun e => out (e ▸ List.mem_cons_self _ _)
        exact keep v (by rw [set_other _ _ ne, hv]) fun h => out (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hv with e | h'
        · exact absurd (e ▸ h) gone
        · exact one v h' h
      · show name _ = name _
        rw [seen_out ok, seen_out ok']
    · have only_x : ∀ y, B y = true → y = x := fun y hy =>
        Classical.byContradiction fun ne => alone ⟨y, ne, hy⟩
      obtain ⟨B', ok', less, keep, -, goes⟩ := rights_off l ok
      refine ⟨B', ok', less, fun v hv out => keep v hv fun h => out (List.mem_cons_of_mem _ h),
        fun v _ h y hy => ?_, .cons (push_blocked ?_) rfl goes⟩
      · exact (only_x y (less y hy)).trans (only_x v (less v h)).symm
      · intro bad
        rw [set_right] at bad
        obtain ⟨y, hy⟩ := bad.someRight
        have hy : set B x false y = true := hy
        by_cases e : y = x
        · rw [e, set_same] at hy
          exact absurd hy (by simp)
        · rw [set_other _ _ e] at hy
          exact e (only_x y hy)

end homes

/-- **The dial.** Push in the plate `q` of the right row and pull out all others. This is the only
part of the play that depends on the position where the player wants to go. -/
def dial (q : Fin (n + 3)) : List (Shown n × Bool) :=
  (.right q, true) :: rights false ((fins (n + 3)).filter fun x => decide (x ≠ q))

/-- **The list for the position `q`.** It is the same for all puzzles, and it does not ask where the
box is. Bring the box home, dial `q`, push in the latch, and bring the box home again. -/
def go (q : Fin (n + 3)) : List (Shown n × Bool) :=
  home n ++ (dial q ++ ((.latch, true) :: home n))

theorem others_length : ∀ (m : Nat) (q : Fin m),
    ((fins m).filter fun x => decide (x ≠ q)).length + 1 = m
  | 0, q => q.elim0
  | m + 1, q => by
    refine Fin.cases ?_ (fun q => ?_) q
    · have e : ((fins m).map Fin.succ).filter (fun x => decide (x ≠ 0)) =
          (fins m).map Fin.succ := by
        refine List.filter_eq_self.2 fun x hx => ?_
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact decide_eq_true (Fin.succ_ne_zero y)
      rw [fins, List.filter_cons_of_neg (by simp), e, List.length_map, fins_length]
    · have e : ((fins m).map Fin.succ).filter (fun x => decide (x ≠ q.succ)) =
          ((fins m).filter fun x => decide (x ≠ q)).map Fin.succ := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun x _ => ?_
        simp [Fin.succ_inj]
      rw [fins, List.filter_cons_of_pos (p := fun x => decide (x ≠ q.succ))
        (decide_eq_true (Fin.succ_ne_zero q).symm), e, List.length_cons, List.length_map,
        others_length m q]

theorem dial_length (q : Fin (n + 3)) : (dial q).length = n + 3 := by
  rw [dial, rights, List.length_cons, List.length_map, others_length]

theorem go_length (q : Fin (n + 3)) : (go q).length = 5 * (n + 3) + 7 := by
  rw [go, List.length_append, List.length_append, List.length_cons, dial_length, home_length]
  omega

section moves

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P) {σ : Fin (n + 3) → Fin (n + 2) → Bool} {B : Fin (n + 3) → Bool}
  {u v : Fin (n + 3)}

include wheel

/-- After the dial exactly one plate `r` of the right row is in. It is `q` if the switches allow the
step to `q`. If they do not and the right row was tidy, then it is the old position. -/
theorem goes_dial (ok : Legal (state σ (only u) B false false)) (q : Fin (n + 3)) :
    ∃ r, Linked σ u r ∧ (Linked σ u q → r = q) ∧
      (¬ Linked σ u q → (∀ v, B v = true → v = u) → r = u) ∧
      Goes (push law Legal) (reading name) (dial q) (state σ (only u) B false false) []
        (state σ (only u) (only r) false false) := by
  have link : ∀ {B : Fin (n + 3) → Bool}, Legal (state σ (only u) B false false) →
      ∀ v, B v = true → Linked σ u v := fun ok v hv i hi =>
    ok.linked u i (only_iff.2 rfl) (by rw [hi]; exact hv)
  have mem : ∀ x, x ≠ q → x ∈ (fins (n + 3)).filter fun x => decide (x ≠ q) := fun x hx =>
    List.mem_filter.2 ⟨fins_complete _ x, decide_eq_true hx⟩
  have out : q ∉ (fins (n + 3)).filter fun x => decide (x ≠ q) := fun h =>
    of_decide_eq_true (List.mem_filter.1 h).2 rfl
  by_cases hq : Linked σ u q
  · have ok' : Legal (state σ (only u) (set B q true) false false) := by
      refine legal_out ⟨q, set_same _ _ _⟩ (fun v hv => ?_) (by simp)
      by_cases e : v = q
      · exact e ▸ hq
      · rw [set_other _ _ e] at hv
        exact link ok v hv
    obtain ⟨B', -, -, keep, one, goes⟩ := rights_off wheel name
      ((fins (n + 3)).filter fun x => decide (x ≠ q)) ok'
    have on : B' q = true := keep q (set_same _ _ _) out
    have e : B' = only q := only_eq on fun x hx => Classical.byContradiction fun ne =>
      ne (one x (mem x ne) hx q on).symm
    rw [e] at goes
    refine ⟨q, hq, fun _ => rfl, fun no => absurd hq no, .cons (push_ok set_right ok'
      (law_rows wheel)) ?_ goes⟩
    show name _ = name _
    rw [seen_out ok, seen_out ok']
  · obtain ⟨B', ok', less, -, one, goes⟩ := rights_off wheel name
      ((fins (n + 3)).filter fun x => decide (x ≠ q)) ok
    obtain ⟨r, hr⟩ := ok'.someRight
    have hr : B' r = true := hr
    have ne : r ≠ q := fun e => hq (e ▸ link ok' r hr)
    have e : B' = only r := only_eq hr (one r (mem r ne) hr)
    rw [e] at goes
    refine ⟨r, link ok' r hr, fun h => absurd h hq, fun _ tidy => tidy r (less r hr),
      .cons (push_blocked ?_) rfl goes⟩
    intro bad
    rw [set_right] at bad
    exact hq fun i hi => bad.linked u i (only_iff.2 rfl) (by rw [hi]; exact set_same _ _ _)

open Classical in
/-- The latch goes in, and then the box is brought home. The step from `u` to `v` is made once. -/
theorem goes_latch (link : Linked σ u v) : Goes (push law Legal) (reading name)
    ((.latch, true) :: home n) (state σ (only u) (only v) false false)
    (if name v = name u then [] else [name v]) (calm σ v) := by
  have go := push_latch (σ := σ) wheel link
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in go.2.1)
  have last := (goes_home wheel name go.2.1 (σ := σ) fun _ _ => rfl).2
  rw [seen_in go.2.1] at last
  have last : Goes (push law Legal) (reading name) (home n)
      (state σ (only u) (only v) true false) [] (calm σ v) := last
  have act : push law Legal (.latch, true) (state σ (only u) (only v) false false) =
      state σ (only u) (only v) true false := push_ok set_latch go.2.1 go.2.2.2
  by_cases e : name v = name u
  · rw [if_pos e]
    exact .cons act (by rw [before, after, e]) last
  · rw [if_neg e, ← after]
    exact .fresh act (by rw [before, after]; exact e) last

open Classical in
/-- **One list for each position, from every legal state.** The list `go q` always ends in a resting
state. If the switches allow the step from the shown position to `q`, then this is the resting state
of `q`, and the new position is the only news. If they do not and the right row is tidy, then
the box rests at the old position without any news. In every case at most one step is made, and
only a step that the switches allow. -/
theorem goes_go {s : Shown n → Bool} (hs : Legal s) (sσ : Set σ s) (q : Fin (n + 3)) :
    ∃ r, Linked σ (seen s) r ∧ (Linked σ (seen s) q → r = q) ∧
      (¬ Linked σ (seen s) q → (∀ v, s (.right v) = true → v = seen s) → r = seen s) ∧
      Goes (push law Legal) (reading name) (go q) s
        (if name r = name (seen s) then [] else [name r]) (calm σ r) := by
  obtain ⟨ok, first⟩ := goes_home wheel name hs sσ
  obtain ⟨r, link, yes, no, second⟩ := goes_dial wheel name ok q
  refine ⟨r, link, yes, no, first.then (second.then ?_)⟩
  exact goes_latch wheel name link

end moves

/-! ### Wishes -/

open Classical in
/-- What a player of the puzzle sees who wishes to go to the positions of a list, one after the
other. A wish that the puzzle does not allow is ignored. -/
noncomputable def visits (Z : Puzzle P) : P → List P → List P
  | _, [] => []
  | p, q :: l => if Z.move p q then q :: visits Z q l else visits Z p l

open Classical in
/-- The position after the last wish. -/
noncomputable def stop (Z : Puzzle P) : P → List P → P
  | p, [] => p
  | p, q :: l => if Z.move p q then stop Z q l else stop Z p l

/-- The positions of `l` are visited one after the other by moves of the puzzle, starting at `p`. -/
def Walks (Z : Puzzle P) : P → List P → Prop
  | _, [] => True
  | p, q :: l => Z.move p q ∧ Walks Z q l

theorem visits_walk {Z : Puzzle P} : ∀ {l : List P} {p : P}, Walks Z p l → visits Z p l = l
  | [], _, _ => rfl
  | q :: l, p, h => by rw [visits, if_pos h.1, visits_walk h.2]

/-- Every solution is a walk. -/
theorem route_walks {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ l, l.length = k ∧ Walks Z p l ∧ stop Z p l = q := by
  have glue : ∀ (l : List P) {p r : P}, Walks Z p l → Z.move (stop Z p l) r →
      Walks Z p (l ++ [r]) ∧ stop Z p (l ++ [r]) = r := by
    intro l
    induction l with
    | nil =>
      intro p r _ m
      refine ⟨⟨m, trivial⟩, ?_⟩
      show stop Z p [r] = r
      rw [stop, if_pos (show Z.move p r from m)]
      rfl
    | cons a l ih =>
      intro p r w m
      have e : ∀ l, stop Z p (a :: l) = stop Z a l := fun l => if_pos w.1
      rw [e] at m
      obtain ⟨w', e'⟩ := ih w.2 m
      exact ⟨⟨w.1, w'⟩, (e _).trans e'⟩
  induction r with
  | stay => exact ⟨[], rfl, trivial, rfl⟩
  | @move k q r _ m ih =>
    obtain ⟨l, len, w, e⟩ := ih
    obtain ⟨w', e'⟩ := glue l w (e.symm ▸ m)
    exact ⟨l ++ [r], by rw [List.length_append, len]; rfl, w', e'⟩

section puzzles

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P) {Z : Puzzle P} {s : Shown n → Bool}

include wheel

/-- **One move with closed eyes.** Let the switches be set for the puzzle `Z`. From every legal
state the list `go q` brings the box to rest at `q` if the puzzle allows the move from the shown
position to `q`, and the new position is the only news. If `q` is only another name plate of the
shown position, then there is no news. -/
theorem go_move (hs : Legal s) (sσ : Set (code name Z) s) (q : Fin (n + 3)) :
    (Z.move (name (seen s)) (name q) →
      Goes (push law Legal) (reading name) (go q) s [name q] (calm (code name Z) q)) ∧
    (name (seen s) = name q →
      Goes (push law Legal) (reading name) (go q) s [] (calm (code name Z) q)) := by
  obtain ⟨r, _, yes, _, goes⟩ := goes_go wheel name hs sσ q
  constructor
  · intro m
    have e := yes (code_linked.2 (Or.inr m))
    subst e
    rwa [if_neg fun e => Z.changes _ (e ▸ m)] at goes
  · intro e
    have e' := yes (code_linked.2 (Or.inl e))
    subst e'
    rwa [if_pos e.symm] at goes

/-- **A wish that is not allowed.** If the puzzle does not allow the move and the right row is tidy,
then the list `go q` changes nothing that is shown. The box comes to rest where it was. The right
row is tidy in every resting state and always while the latch or the button is in. -/
theorem go_refused (hs : Legal s) (sσ : Set (code name Z) s) (q : Fin (n + 3))
    (no : ¬ Z.move (name (seen s)) (name q)) (ne : name (seen s) ≠ name q)
    (tidy : ∀ v, s (.right v) = true → v = seen s) :
    Goes (push law Legal) (reading name) (go q) s [] (calm (code name Z) (seen s)) := by
  obtain ⟨r, _, _, stays, goes⟩ := goes_go wheel name hs sσ q
  have e := stays (fun link => (code_linked.1 link).elim ne no) tidy
  rw [e, if_pos rfl] at goes
  exact goes

/-- **All wishes, one after the other.** The box rests at some position. The player has a list of
wishes and plays the list `go q` for each of them. Then the news are exactly those of the puzzle. -/
theorem go_wishes : ∀ (l : List (Fin (n + 3))) (u : Fin (n + 3)), ∃ v,
    name v = stop Z (name u) (l.map name) ∧
    Goes (push law Legal) (reading name) (l.bind go) (calm (code name Z) u)
      (visits Z (name u) (l.map name)) (calm (code name Z) v)
  | [], u => ⟨u, rfl, .nil⟩
  | q :: l, u => by
    have ok := calm_legal (code name Z) u
    have see := calm_seen (code name Z) u
    have moves := go_move wheel name ok (fun _ _ => rfl) (Z := Z) q
    have refused := go_refused wheel name ok (fun _ _ => rfl) (Z := Z) q
    rw [see] at moves refused
    rw [List.bind_cons, List.map_cons, visits, stop]
    by_cases m : Z.move (name u) (name q)
    · obtain ⟨v, hv, goes⟩ := go_wishes l q
      rw [if_pos m, if_pos m]
      exact ⟨v, hv, (moves.1 m).append goes⟩
    · rw [if_neg m, if_neg m]
      by_cases e : name u = name q
      · obtain ⟨v, hv, goes⟩ := go_wishes l q
        rw [← e] at hv goes
        exact ⟨v, hv, (moves.2 e).then goes⟩
      · obtain ⟨v, hv, goes⟩ := go_wishes l u
        exact ⟨v, hv, (refused m e fun v hv => only_iff.1 hv).then goes⟩

end puzzles

/-! ### Eight slides for each move -/

open Classical in
/-- One if the sentence holds and zero if it does not. -/
noncomputable def tick (c : Prop) : Int := if c then 1 else 0

theorem tick_yes {c : Prop} (h : c) : tick c = 1 := if_pos h

theorem tick_no {c : Prop} (h : ¬ c) : tick c = 0 := if_neg h

theorem tick_range (c : Prop) : 0 ≤ tick c ∧ tick c ≤ 1 := by
  unfold tick
  split <;> omega

/-- How far a row is from the row in which only `v` is in. The count stops at two. -/
noncomputable def off (f : Fin (n + 3) → Bool) (v : Fin (n + 3)) : Int :=
  tick (f v ≠ true) + tick (∃ x, x ≠ v ∧ f x = true)

theorem off_range (f : Fin (n + 3) → Bool) (v : Fin (n + 3)) : 0 ≤ off f v ∧ off f v ≤ 2 := by
  have a := tick_range (f v ≠ true)
  have b := tick_range (∃ x, x ≠ v ∧ f x = true)
  unfold off
  omega

/-- One move of a plate brings a row closer by one at most. -/
theorem off_step {f g : Fin (n + 3) → Bool} (u v : Fin (n + 3)) (same : ∀ x, x ≠ u → g x = f x) :
    off g v ≤ off f v + 1 := by
  have a := tick_range (f v ≠ true)
  have b := tick_range (∃ x, x ≠ v ∧ f x = true)
  have c := tick_range (g v ≠ true)
  have d := tick_range (∃ x, x ≠ v ∧ g x = true)
  by_cases e : v = u
  · have h : (∃ x, x ≠ v ∧ g x = true) = ∃ x, x ≠ v ∧ f x = true := by
      refine propext (exists_congr fun x => and_congr_right fun ne => ?_)
      rw [same x (e ▸ ne)]
    unfold off
    rw [h]
    omega
  · unfold off
    rw [same v e]
    omega

theorem off_only (v : Fin (n + 3)) : off (only v) v = 0 := by
  unfold off
  rw [tick_no fun h => h (only_iff.2 rfl), tick_no fun ⟨x, ne, h⟩ => ne (only_iff.1 h)]
  rfl

theorem off_on {f : Fin (n + 3) → Bool} {v : Fin (n + 3)} (h : f v = true) :
    off f v = tick (∃ x, x ≠ v ∧ f x = true) := by
  unfold off
  rw [tick_no fun e => e h, Int.zero_add]

/-- **The clock.** It says how many slides the box is past its last resting state. After the latch
has gone in it counts down to the next one. -/
noncomputable def clock (s : Shown n → Bool) : Int :=
  if s .latch then
    if s .button then -2 - tick (∃ x, x ≠ seen s ∧ s (.left x) = true)
    else -3 - off (fun u => s (.left u)) (seen s)
  else if s .button then -1 else off (fun u => s (.right u)) (seen s)

theorem clock_range (s : Shown n → Bool) : -5 ≤ clock s ∧ clock s ≤ 2 := by
  have a := off_range (fun u => s (.left u)) (seen s)
  have b := off_range (fun u => s (.right u)) (seen s)
  have c := tick_range (∃ x, x ≠ seen s ∧ s (.left x) = true)
  unfold clock
  split <;> split <;> omega

theorem clock_calm (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) :
    clock (calm σ u) = 0 := by
  unfold clock
  rw [calm_seen]
  exact off_only u

/-- **One slide moves the clock on by one at most. A change of the shown position sets it back by
seven.** -/
theorem clock_step {s t : Shown n → Bool} (h : Moves Latch Legal s t) :
    clock t ≤ clock s + 1 ∧ (seen t ≠ seen s → clock t ≤ clock s - 7) := by
  obtain ⟨hs, ht, move, kept, latch⟩ := h
  have steps := seen_step hs ht move kept
  obtain ⟨x, hx, rest⟩ := move
  have range_s := off_range (fun u => s (.right u)) (seen s)
  have range_t := off_range (fun u => t (.left u)) (seen t)
  have tick_t := tick_range (∃ x, x ≠ seen t ∧ t (.left x) = true)
  have stays : t .latch = s .latch → seen t = seen s := by
    intro e
    rcases steps with h | ⟨a, b, _⟩ | ⟨a, b, _⟩
    · exact h
    · rw [a, b] at e
      exact absurd e (by simp)
    · rw [a, b] at e
      exact absurd e (by simp)
  cases x with
  | switch u i => exact absurd (kept u i) hx
  | left u =>
    have l : t .latch = s .latch := rest _ (by simp)
    have b : t .button = s .button := rest _ (by simp)
    have r : (fun u => t (.right u)) = fun u => s (.right u) := funext fun v => rest _ (by simp)
    have e := stays l
    refine ⟨?_, fun ne => absurd e ne⟩
    have row := off_step (f := fun u => t (.left u)) (g := fun u => s (.left u)) u (seen s)
      fun x hx => (rest _ (by simpa using hx)).symm
    unfold clock
    rw [l, b, r, e]
    split
    · split
      · have on : s (.left (seen s)) = true := hs.home (by assumption) _ (hs.right (by assumption))
        have on' : t (.left (seen s)) = true := by
          have h := ht.home (b.trans (by assumption)) _ (ht.right (l.trans (by assumption)))
          rwa [e] at h
        rw [off_on (f := fun u => t (.left u)) on', off_on (f := fun u => s (.left u)) on] at row
        omega
      · omega
    · split <;> omega
  | right u =>
    have l : t .latch = s .latch := rest _ (by simp)
    have b : t .button = s .button := rest _ (by simp)
    have r : (fun u => t (.left u)) = fun u => s (.left u) := funext fun v => rest _ (by simp)
    have r' : ∀ x, t (.left x) = s (.left x) := fun x => congrFun r x
    have e := stays l
    refine ⟨?_, fun ne => absurd e ne⟩
    have row := off_step (f := fun u => s (.right u)) (g := fun u => t (.right u)) u (seen s)
      fun x hx => rest _ (by simpa using hx)
    unfold clock
    simp only [l, b, r, r', e]
    split
    · omega
    · split <;> omega
  | latch =>
    have b : t .button = s .button := rest _ (by simp)
    have l : ∀ x, t (.left x) = s (.left x) := fun x => rest _ (by simp)
    have r : ∀ x, t (.right x) = s (.right x) := fun x => rest _ (by simp)
    cases c : s .latch with
    | false =>
      have c' : t .latch = true := by
        cases h : t .latch with
        | true => rfl
        | false => exact absurd (h.trans c.symm) hx
      have on : s (.right (seen t)) = true := (r _).symm.trans (ht.right c')
      cases d : s .button with
      | true =>
        have e : seen t = seen s := (hs.left_iff c _).1 (hs.home d _ on)
        refine ⟨?_, fun ne => absurd e ne⟩
        have hc : clock s = -1 := by
          unfold clock
          rw [if_neg (by rw [c]; simp), if_pos d]
        have hc' : clock t = -2 - tick (∃ x, x ≠ seen t ∧ t (.left x) = true) := by
          unfold clock
          rw [if_pos c', if_pos (b.trans d)]
        omega
      | false =>
        have hc : clock s = off (fun u => s (.right u)) (seen s) := by
          unfold clock
          rw [if_neg (by rw [c]; simp), if_neg (by rw [d]; simp)]
        have hc' : clock t = -3 - off (fun u => t (.left u)) (seen t) := by
          unfold clock
          rw [if_pos c', if_neg (by rw [b, d]; simp)]
        refine ⟨by omega, fun ne => ?_⟩
        have one : off (fun u => s (.right u)) (seen s) = 2 := by
          unfold off
          rw [tick_yes, tick_yes ⟨seen t, ne, on⟩]
          · rfl
          · intro h
            exact ne ((ht.right_iff c' _).1 ((r _).trans h)).symm
        have two : off (fun u => t (.left u)) (seen t) = 2 := by
          unfold off
          rw [tick_yes, tick_yes ⟨seen s, fun e => ne e.symm, (l _).trans (hs.left c)⟩]
          · rfl
          · intro h
            exact ne ((hs.left_iff c _).1 ((l _).symm.trans h))
        omega
    | true =>
      have c' : t .latch = false := by
        cases h : t .latch with
        | false => rfl
        | true => exact absurd (h.trans c.symm) hx
      have d := latch c c'
      have on : t (.left (seen s)) = true := (l _).trans (hs.home d _ (hs.right c))
      have e : seen t = seen s := ((ht.left_iff c' _).1 on).symm
      refine ⟨?_, fun ne => absurd e ne⟩
      have hc : clock s = -2 := by
        unfold clock
        rw [if_pos c, if_pos d, tick_no]
        · rfl
        · rintro ⟨x, ne, h⟩
          exact ne (((ht.left_iff c' _).1 ((l _).trans h)).trans e)
      have hc' : clock t = -1 := by
        unfold clock
        rw [if_neg (by rw [c']; simp), if_pos (b.trans d)]
      omega
  | button =>
    have l : t .latch = s .latch := rest _ (by simp)
    have left : ∀ x, t (.left x) = s (.left x) := fun x => rest _ (by simp)
    have right : ∀ x, t (.right x) = s (.right x) := fun x => rest _ (by simp)
    have e := stays l
    refine ⟨?_, fun ne => absurd e ne⟩
    cases c : s .latch with
    | false =>
      cases d : s .button with
      | false =>
        have d' : t .button = true := by
          cases h : t .button with
          | true => rfl
          | false => exact absurd (h.trans d.symm) hx
        have hc : clock s = off (fun u => s (.right u)) (seen s) := by
          unfold clock
          rw [if_neg (by rw [c]; simp), if_neg (by rw [d]; simp)]
        have hc' : clock t = -1 := by
          unfold clock
          rw [if_neg (by rw [l, c]; simp), if_pos d']
        omega
      | true =>
        have d' : t .button = false := by
          cases h : t .button with
          | false => rfl
          | true => exact absurd (h.trans d.symm) hx
        have only_v : (fun u => t (.right u)) = only (seen t) := by
          have sub : ∀ x, s (.right x) = true → x = seen t := fun x h => by
            rw [e]
            exact (hs.left_iff c x).1 (hs.home d x h)
          obtain ⟨y, hy⟩ := hs.someRight
          have hy' := sub y hy
          rw [hy'] at hy
          exact only_eq ((right _).trans hy) fun x h => sub x ((right x).symm.trans h)
        have hc : clock s = -1 := by
          unfold clock
          rw [if_neg (by rw [c]; simp), if_pos d]
        have hc' : clock t = 0 := by
          unfold clock
          rw [if_neg (by rw [l, c]; simp), if_neg (by rw [d']; simp), only_v, off_only]
        omega
    | true =>
      cases d : s .button with
      | false =>
        have d' : t .button = true := by
          cases h : t .button with
          | true => rfl
          | false => exact absurd (h.trans d.symm) hx
        have on : s (.left (seen s)) = true := by
          have h := ht.home d' _ (ht.right (l.trans c))
          rwa [left, e] at h
        have hc : clock s = -3 - off (fun u => s (.left u)) (seen s) := by
          unfold clock
          rw [if_pos c, if_neg (by rw [d]; simp)]
        have hc' : clock t = -2 - tick (∃ x, x ≠ seen s ∧ s (.left x) = true) := by
          unfold clock
          rw [if_pos (l.trans c), if_pos d', e]
          simp only [left]
        rw [off_on (f := fun u => s (.left u)) on] at hc
        omega
      | true =>
        have d' : t .button = false := by
          cases h : t .button with
          | false => rfl
          | true => exact absurd (h.trans d.symm) hx
        have tick_s := tick_range (∃ x, x ≠ seen s ∧ s (.left x) = true)
        have hc : clock s = -2 - tick (∃ x, x ≠ seen s ∧ s (.left x) = true) := by
          unfold clock
          rw [if_pos c, if_pos d]
        have hc' : clock t = -3 - off (fun u => t (.left u)) (seen t) := by
          unfold clock
          rw [if_pos (l.trans c), if_neg (by rw [d']; simp)]
        omega

/-- **No play needs fewer slides.** Under every house rule that is at least as strict as the latch
rule, a list of pushes with `k` changes of the shown position has at least `8 k - 7` pushes. Between
two resting states it has at least `8 k`. -/
theorem eight_needed {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (latch : ∀ s t, law s t → Latch s t) (name : Fin (n + 3) → P) :
    ∀ (l : List (Shown n × Bool)) {s t : Shown n → Bool} {w : List P}, Legal s →
      Goes (push law Legal) (reading name) l s w t →
      8 * (w.length : Int) + clock t ≤ l.length + clock s
  | [], s, t, w, _, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp [news, run]
  | x :: l, s, t, w, hs, h => by
    obtain ⟨rfl, rfl⟩ := h
    rcases push_moves (law := law) hs x with e | move
    · have ih := eight_needed latch name l (s := push law Legal x s) (by rw [e]; exact hs)
        ⟨rfl, rfl⟩
      rw [news, if_pos (by rw [e])]
      rw [e] at ih ⊢
      simp only [run, e, List.length_cons] at ih ⊢
      omega
    · have ih := eight_needed latch name l move.2.1 ⟨rfl, rfl⟩
      obtain ⟨one, seven⟩ := clock_step ⟨move.1, move.2.1, move.2.2.1, latch _ _ move.2.2.2⟩
      by_cases e : reading name (push law Legal x s) = reading name s
      · rw [news, if_pos e]
        simp only [run, List.length_cons]
        omega
      · have ne : seen (push law Legal x s) ≠ seen s := fun h => e (congrArg name h)
        have seven := seven ne
        rw [news, if_neg e]
        simp only [run, List.length_cons]
        omega

/-- The eight pushes that lead from the resting state of `u` to the resting state of `v`. -/
def eight (u v : Fin (n + 3)) : List (Shown n × Bool) :=
  [(.right v, true), (.right u, false), (.latch, true), (.left v, true), (.left u, false),
    (.button, true), (.latch, false), (.button, false)]

section eight

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P) {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)}

/-- The row in which `u` and `v` are in. -/
def two (u v x : Fin (n + 3)) : Bool := decide (x = u ∨ x = v)

theorem two_iff {x : Fin (n + 3)} : two u v x = true ↔ x = u ∨ x = v := decide_eq_true_iff _

theorem set_two : set (only u) v true = two u v := by
  funext x
  rw [Bool.eq_iff_iff, two_iff]
  by_cases e : x = v
  · rw [e, set_same]
    exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · rw [set_other _ _ e, only_iff]
    exact ⟨Or.inl, fun h => h.resolve_right e⟩

theorem unset_two (ne : u ≠ v) : set (two u v) u false = only v := by
  funext x
  rw [Bool.eq_iff_iff, only_iff]
  by_cases e : x = u
  · rw [e, set_same]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h ne⟩
  · rw [set_other _ _ e, two_iff]
    exact ⟨fun h => h.resolve_left e, Or.inr⟩

theorem legal_two_right (link : Linked σ u v) :
    Legal (state σ (only u) (two u v) false false) :=
  legal_out ⟨u, two_iff.2 (Or.inl rfl)⟩
    (fun _ hx => (two_iff.1 hx).elim (fun e => e ▸ linked_self σ u) fun e => e ▸ link) (by simp)

theorem legal_two_left (link : Linked σ u v) :
    Legal (state σ (two u v) (only v) true false) :=
  legal_in ⟨u, two_iff.2 (Or.inl rfl)⟩
    (fun _ hx => (two_iff.1 hx).elim (fun e => e ▸ link) fun e => e ▸ linked_self σ v) (by simp)

include wheel

open Classical in
/-- **Eight slides are enough.** If the switches allow the step from `u` to `v`, then eight pushes
lead from the resting state of `u` to the resting state of `v`. -/
theorem goes_eight (ne : u ≠ v) (link : Linked σ u v) :
    Goes (push law Legal) (reading name) (eight u v) (calm σ u)
      (if name v = name u then [] else [name v]) (calm σ v) := by
  have b := legal_two_right link
  have c := push_latch (σ := σ) wheel link
  have d := legal_two_left link
  have e := push_button (σ := σ) (v := v) wheel
  have f := free_latch (σ := σ) (v := v) wheel
  have g := free_button (σ := σ) (v := v) wheel
  have rows : ∀ {A B A' B' : Fin (n + 3) → Bool} {p q : Bool},
      law (state σ A B p q) (state σ A' B' p q) := fun {_ _ _ _ _ _} => law_rows wheel
  have same : ∀ {s t : Shown n → Bool} {w : Fin (n + 3)}, seen s = w → seen t = w →
      reading name t = reading name s := fun h h' => congrArg name (h'.trans h.symm)
  have last : Goes (push law Legal) (reading name)
      [(.left v, true), (.left u, false), (.button, true), (.latch, false), (.button, false)]
      (state σ (only u) (only v) true false) [] (calm σ v) :=
    .cons (push_ok (set_left.trans (by rw [set_two])) d rows) (same (seen_in c.2.1) (seen_in d))
      (.cons (push_ok (set_left.trans (by rw [unset_two ne])) e.1 rows)
        (same (seen_in d) (seen_in e.1))
      (.cons (push_ok set_button e.2.1 e.2.2.2) (same (seen_in e.1) (seen_in e.2.1))
      (.cons (push_ok set_latch f.2.1 f.2.2.2) (same (seen_in f.1) (seen_out f.2.1))
      (.one (push_ok set_button g.2.1 g.2.2.2) (same (seen_out g.1) (calm_seen σ v))))))
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out c.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in c.2.1)
  refine .cons (push_ok (set_right.trans (by rw [set_two])) b rows)
    (same (calm_seen σ u) (seen_out b)) (.cons (push_ok (set_right.trans (by rw [unset_two ne]))
      c.1 rows) (same (seen_out b) (seen_out c.1)) ?_)
  have act := push_ok set_latch c.2.1 c.2.2.2
  by_cases h : name v = name u
  · rw [if_pos h]
    exact .cons act (by rw [before, after, h]) last
  · rw [if_neg h, ← after]
    exact .fresh act (by rw [before, after]; exact h) last

end eight

/-! ### One crank -/

/-- The stop at which the wheel stands after `c` quarter turns. The first entry is the latch and
the second one is the button. -/
def stops : Nat → Bool × Bool
  | 0 => (false, false)
  | c + 1 => next (stops c)

theorem stops_four (c : Nat) : stops (c + 4) = stops c := by
  show next (next (next (next (stops c)))) = stops c
  rcases stops c with ⟨_ | _, _ | _⟩ <;> rfl

theorem stops_round : ∀ a : Nat, stops (4 * a) = (false, false)
  | 0 => rfl
  | a + 1 => (stops_four (4 * a)).trans (stops_round a)

/-- What the hands do when latch and button are driven by one crank: they slide a plate of the left
or the right row, or they turn the crank by a quarter, always in the same direction. -/
inductive Hand (n : Nat)
  | left (x : Fin (n + 3)) (b : Bool)
  | right (x : Fin (n + 3)) (b : Bool)
  | turn

/-- The state in which latch and button stand as the wheel says after `c` quarter turns. -/
def geared (c : Nat) (s : Shown n → Bool) : Shown n → Bool
  | .latch => (stops c).1
  | .button => (stops c).2
  | x => s x

open Classical in
/-- **The machine with a crank.** The number counts the quarter turns. A plate moves when the new
state is legal. The crank turns on by one quarter when the new state is legal. Otherwise it is
stuck. It never turns back. -/
noncomputable def crank : Hand n → Nat × (Shown n → Bool) → Nat × (Shown n → Bool)
  | .left x b, s => (s.1, push Wheel Legal (.left x, b) s.2)
  | .right x b, s => (s.1, push Wheel Legal (.right x, b) s.2)
  | .turn, s => if Legal (geared (s.1 + 1) s.2) then (s.1 + 1, geared (s.1 + 1) s.2) else s

/-- **One round.** One full turn of the crank. At the second stop the left row is pushed in and at
the third stop it is pulled out. This is the same list for all positions and all puzzles. -/
def round (n : Nat) : List (Hand n) :=
  .turn :: ((fins (n + 3)).map (.left · true) ++ (.turn :: ((fins (n + 3)).map (.left · false) ++
    [.turn, .turn])))

/-- The dial, for the machine with a crank. -/
def choose (q : Fin (n + 3)) : List (Hand n) :=
  .right q true :: ((fins (n + 3)).filter fun x => decide (x ≠ q)).map (.right · false)

/-- The reading of the machine with a crank. -/
def sight (name : Fin (n + 3) → P) (s : Nat × (Shown n → Bool)) : P := reading name s.2

section cranks

variable (name : Fin (n + 3) → P) {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)}

/-- The pushes of plates in the two rows, for the machine with a crank. -/
def byHand : Shown n × Bool → Hand n
  | (.left x, b) => .left x b
  | (.right x, b) => .right x b
  | _ => .turn

theorem goes_hand (c : Nat) {l : List (Shown n × Bool)} {s t : Shown n → Bool} {w : List P}
    (rows : ∀ x, x ∈ l → ∀ s : Shown n → Bool, crank (byHand x) (c, s) = (c, push Wheel Legal x s))
    (h : Goes (push Wheel Legal) (reading name) l s w t) :
    Goes crank (sight name) (l.map byHand) (c, s) w (c, t) :=
  goes_map (fun s => (c, s)) byHand (fun _ => rfl) rows h

theorem goes_lefts (c : Nat) (b : Bool) (l : List (Fin (n + 3))) {s t : Shown n → Bool}
    {w : List P} (h : Goes (push Wheel Legal) (reading name) (lefts b l) s w t) :
    Goes crank (sight name) (l.map (.left · b)) (c, s) w (c, t) := by
  have g := goes_hand name c (fun x hx s => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    rfl) h
  rw [lefts, List.map_map] at g
  exact g

theorem goes_choose (c : Nat) (q : Fin (n + 3)) {s t : Shown n → Bool} {w : List P}
    (h : Goes (push Wheel Legal) (reading name) (dial q) s w t) :
    Goes crank (sight name) (choose q) (c, s) w (c, t) := by
  have g := goes_hand name c (fun x hx s => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      rfl) h
  rw [dial, rights, List.map_cons, List.map_map] at g
  exact g

theorem geared_state {A B : Fin (n + 3) → Bool} {p q : Bool} (c : Nat) :
    geared c (state σ A B p q) = state σ A B (stops c).1 (stops c).2 := by
  funext x
  cases x <;> rfl

theorem turn_ok {s t : Shown n → Bool} {c : Nat} (e : geared (c + 1) s = t) (ok : Legal t) :
    crank .turn (c, s) = (c + 1, t) := by
  subst e
  exact if_pos ok

open Classical in
/-- **One move is one full turn of the crank.** Start at rest at `u`, choose `q` in the right row
and play the round. The crank never gets stuck. If the switches allow the step, then the machine
comes to rest at `q` with exactly one change, and otherwise it comes to rest at `u`. -/
theorem goes_round (a : Nat) (q : Fin (n + 3)) : ∃ r, (Linked σ u q → r = q) ∧
    (¬ Linked σ u q → r = u) ∧
    Goes crank (sight name) (choose q ++ round n) (4 * a, calm σ u)
      (if name r = name u then [] else [name r]) (4 * (a + 1), calm σ r) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Wheel s t := fun _ _ h => h
  obtain ⟨r, link, yes, no, first⟩ := goes_dial wheel name (calm_legal σ u) q
  refine ⟨r, yes, fun h => no h fun v hv => only_iff.1 hv, ?_⟩
  have s0 := stops_round a
  have s1 : stops (4 * a + 1) = (true, false) := by rw [stops, s0]; rfl
  have s2 : stops (4 * a + 2) = (true, true) := by rw [stops, s1]; rfl
  have s3 : stops (4 * a + 3) = (false, true) := by rw [stops, s2]; rfl
  have s4 : stops (4 * a + 4) = (false, false) := by rw [stops, s3]; rfl
  have go := push_latch (σ := σ) wheel link
  obtain ⟨A, ok1, -, all, on⟩ := lefts_on wheel name (fins (n + 3)) go.2.1
  have hA : A r = true := all r (fins_complete _ r) (linked_self σ r)
  have ok2 : Legal (state σ A (only r) true true) :=
    legal_in ⟨r, hA⟩ (fun x hx i hi => ok1.linked x i hx (by rw [hi]; exact only_iff.2 rfl))
      fun _ => hA
  obtain ⟨A', ok3, -, none, off⟩ := lefts_off wheel name (fins (n + 3)) ok2
  have e3 : A' = only r := only_eq (ok3.home rfl r (only_iff.2 rfl)) fun x hx =>
    none x (fins_complete _ x) hx
  rw [e3] at off ok3
  have ok4 := (free_latch (σ := σ) (v := r) wheel).2.1
  have ok5 := calm_legal σ r
  have same : ∀ {c d : Nat} {s t : Shown n → Bool}, seen s = r → seen t = r →
      sight name (d, t) = sight name (c, s) := fun h h' => congrArg name (h'.trans h.symm)
  have last : Goes crank (sight name) ((fins (n + 3)).map (.left · true) ++ (.turn ::
      ((fins (n + 3)).map (.left · false) ++ [.turn, .turn])))
      (4 * a + 1, state σ (only u) (only r) true false) [] (4 * (a + 1), calm σ r) := by
    refine (goes_lefts name _ true _ on).then (.cons (turn_ok ((geared_state _).trans ?_) ok2)
      (same (seen_in ok1) (seen_in ok2)) ((goes_lefts name _ false _ off).then
      (.cons (turn_ok ((geared_state _).trans ?_) ok4) (same (seen_in ok3) (seen_out ok4))
      (.one (turn_ok ((geared_state _).trans ?_) ok5) (same (seen_out ok4) (calm_seen σ r))))))
    · rw [s2]
    · rw [s3]
    · rw [s4]
      rfl
  have start : Goes crank (sight name) (choose q) (4 * a, calm σ u) []
      (4 * a, state σ (only u) (only r) false false) := by
    obtain ⟨one, two⟩ := first
    exact goes_choose name _ _ ⟨one, two⟩
  have before : sight name (4 * a, state σ (only u) (only r) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : sight name (4 * a + 1, state σ (only u) (only r) true false) = name r :=
    congrArg name (seen_in go.2.1)
  have act : crank .turn (4 * a, state σ (only u) (only r) false false) =
      (4 * a + 1, state σ (only u) (only r) true false) :=
    turn_ok ((geared_state _).trans (by rw [s1])) go.2.1
  refine start.then ?_
  by_cases h : name r = name u
  · rw [if_pos h]
    exact .cons act (by rw [before, after, h]) last
  · rw [if_neg h, ← after]
    exact .fresh act (by rw [before, after]; exact h) last

/-- **One crank plays every puzzle.** Let the switches be set for the puzzle `Z`, which may have
one-way moves. The player wishes to go to the positions of a list, one after the other. For each
wish he chooses the position in the right row and plays the round, which is always the same. Then
he sees exactly the positions that the puzzle visits. The crank makes one full turn for each wish.
It never gets stuck and never turns back. -/
theorem crank_wishes (Z : Puzzle P) : ∀ (l : List (Fin (n + 3))) (a : Nat) (u : Fin (n + 3)), ∃ v,
    name v = stop Z (name u) (l.map name) ∧
    Goes crank (sight name) (l.bind fun q => choose q ++ round n) (4 * a, calm (code name Z) u)
      (visits Z (name u) (l.map name)) (4 * (a + l.length), calm (code name Z) v)
  | [], a, u => ⟨u, rfl, .nil⟩
  | q :: l, a, u => by
    obtain ⟨r, yes, no, goes⟩ := goes_round name (σ := code name Z) (u := u) a q
    obtain ⟨v, hv, goes'⟩ := crank_wishes Z l (a + 1) r
    have both := goes.append goes'
    have count : a + 1 + l.length = a + (q :: l).length := by rw [List.length_cons]; omega
    rw [count] at both
    rw [List.bind_cons, List.map_cons, visits, stop]
    by_cases m : Z.move (name u) (name q)
    · have e := yes (code_linked.2 (Or.inr m))
      subst e
      rw [if_neg fun e => Z.changes _ (e ▸ m)] at both
      rw [if_pos m, if_pos m]
      exact ⟨v, hv, both⟩
    · rw [if_neg m, if_neg m]
      have e : name r = name u := by
        by_cases e : name u = name q
        · rw [yes (code_linked.2 (Or.inl e)), e]
        · rw [no fun link => (code_linked.1 link).elim e m]
      rw [if_pos e] at both
      rw [e] at hv both
      exact ⟨v, hv, both⟩

/-- **Every move needs a full turn.** Every list of slides and quarter turns with `k` changes of the
shown position turns the crank through the first stop `k` times. So between two resting states
the crank makes at least one full turn for every move. -/
theorem turns_needed : ∀ (l : List (Hand n)) {s t : Nat × (Shown n → Bool)} {w : List P},
    Legal s.2 → (s.2 .latch, s.2 .button) = stops s.1 → Goes crank (sight name) l s w t →
    (s.1 + 3) / 4 + w.length ≤ (t.1 + 3) / 4
  | [], s, t, w, _, _, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp [news, run]
  | x :: l, s, t, w, ok, at_stop, h => by
    obtain ⟨rfl, rfl⟩ := h
    -- A slide of a row is a move that leaves latch and button alone.
    have slide : ∀ y : Shown n × Bool, y.1 ≠ .latch → y.1 ≠ .button →
        crank x s = (s.1, push Wheel Legal y s.2) → (s.1 + 3) / 4 +
          (news crank (sight name) (x :: l) s).length ≤ ((run crank (x :: l) s).1 + 3) / 4 := by
      intro y nl nb e
      have latch : push Wheel Legal y s.2 .latch = s.2 .latch := by
        unfold push
        split
        · exact set_other _ _ fun e => nl e.symm
        · rfl
      have button : push Wheel Legal y s.2 .button = s.2 .button := by
        unfold push
        split
        · exact set_other _ _ fun e => nb e.symm
        · rfl
      have legal : Legal (push Wheel Legal y s.2) ∧ seen (push Wheel Legal y s.2) = seen s.2 := by
        rcases push_moves (law := Wheel) ok y with h | h
        · rw [h]
          exact ⟨ok, rfl⟩
        · refine ⟨h.2.1, ?_⟩
          rcases seen_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 with h' | ⟨a, b, _⟩ | ⟨a, b, _⟩
          · exact h'
          · rw [latch, a] at b
            exact absurd b (by simp)
          · rw [latch, a] at b
            exact absurd b (by simp)
      have ih := turns_needed l (s := crank x s) (by rw [e]; exact legal.1)
        (by rw [e]; show (push Wheel Legal y s.2 .latch, push Wheel Legal y s.2 .button) = _
            rw [latch, button]; exact at_stop) ⟨rfl, rfl⟩
      rw [news, if_pos (by rw [e]; exact congrArg name legal.2)]
      show _ ≤ ((run crank l (crank x s)).1 + 3) / 4
      rw [e] at ih ⊢
      exact ih
    cases x with
    | left x b => exact slide (.left x, b) (by simp) (by simp) rfl
    | right x b => exact slide (.right x, b) (by simp) (by simp) rfl
    | turn =>
      by_cases ok' : Legal (geared (s.1 + 1) s.2)
      · have e : crank .turn s = (s.1 + 1, geared (s.1 + 1) s.2) := if_pos ok'
        have ih := turns_needed l (s := crank .turn s) (by rw [e]; exact ok') (by rw [e]; rfl)
          ⟨rfl, rfl⟩
        rw [e] at ih
        by_cases c : sight name (crank .turn s) = sight name s
        · rw [news, if_pos c, e]
          simp only [run, e] at ih ⊢
          omega
        · rw [news, if_neg c, e, List.length_cons]
          simp only [run, e] at ih ⊢
          -- The shown position changes only at the first stop.
          have first : s.1 % 4 = 0 := by
            have cycle : ∀ a b, stops (4 * a + b) = stops b := by
              intro a b
              induction a with
              | zero => rw [Nat.mul_zero, Nat.zero_add]
              | succ a ih => rw [← ih, ← stops_four (4 * a + b)]; congr 1; omega
            have split : s.1 = 4 * (s.1 / 4) + s.1 % 4 := (Nat.div_add_mod _ _).symm
            have now := at_stop
            rw [split, cycle] at now
            have soon : stops (s.1 + 1) = next (stops (s.1 % 4)) := by
              show next (stops s.1) = _
              rw [← cycle (s.1 / 4) (s.1 % 4), ← split]
            refine Classical.byContradiction fun ne => c ?_
            rw [e]
            show name (seen _) = name (seen _)
            congr 1
            have steps : ∀ {p q p' q' : Bool}, stops (s.1 % 4) = (p, q) →
                next (p, q) = (p', q') → s.2 .latch = p ∧ s.2 .button = q ∧
                geared (s.1 + 1) s.2 .latch = p' := by
              intro p q p' q' h h'
              rw [h] at now soon
              rw [h'] at soon
              have h1 : s.2 .latch = p := congrArg Prod.fst now
              have h2 : s.2 .button = q := congrArg Prod.snd now
              refine ⟨h1, h2, ?_⟩
              show (stops (s.1 + 1)).1 = p'
              rw [soon]
            have cases4 : s.1 % 4 = 1 ∨ s.1 % 4 = 2 ∨ s.1 % 4 = 3 := by omega
            rcases cases4 with h | h | h <;> rw [h] at steps
            · obtain ⟨a, _, d⟩ := steps (p := true) (q := false) rfl rfl
              exact (ok.right_iff a _).1 (ok'.right d)
            · obtain ⟨a, b, d⟩ := steps (p := true) (q := true) rfl rfl
              exact ((ok'.left_iff d _).1 (ok.home b _ (ok.right a))).symm
            · obtain ⟨a, _, d⟩ := steps (p := false) (q := true) rfl rfl
              exact (ok.left_iff a _).1 (ok'.left d)
          omega
      · have e : crank .turn s = s := if_neg ok'
        have ih := turns_needed l ok at_stop ⟨rfl, rfl⟩
        rw [news, if_pos (by rw [e])]
        simp only [run, e]
        exact ih

end cranks

/-! ### From every state, also for wishes that are not allowed -/

/-- The digit number `d` of a position in base two is zero. -/
def even (d : Nat) (x : Fin (n + 3)) : Bool := decide (x.val / 2 ^ d % 2 = 0)

/-- **The sweep.** It makes the right row tidy, and the player need not know the position. Cut the
list into two halves. Push in the first half, pull out the second half, and sweep the first half.
Then do the same with the halves exchanged. When only one plate is left, try the button. It goes in
only if this plate is the shown position, and then it holds everything in place. -/
def sweep : Nat → List (Fin (n + 3)) → List (Shown n × Bool)
  | 0, _ => [(.button, true)]
  | d + 1, l =>
    (rights true (l.filter (even d)) ++ (rights false (l.filter fun x => !even d x) ++
      sweep d (l.filter (even d)))) ++
    (rights true (l.filter fun x => !even d x) ++ (rights false (l.filter (even d)) ++
      sweep d (l.filter fun x => !even d x)))

theorem sweep_length : ∀ (d : Nat) (l : List (Fin (n + 3))),
    (sweep d l).length ≤ 2 * d * l.length + 2 ^ d
  | 0, _ => by simp [sweep]
  | d + 1, l => by
    have a := sweep_length d (l.filter (even d))
    have b := sweep_length d (l.filter fun x => !even d x)
    have c := split_length (even d) l
    simp only [sweep, rights, List.length_append, List.length_map]
    have e : 2 * d * l.length = 2 * d * (l.filter (even d)).length +
        2 * d * (l.filter fun x => !even d x).length := by rw [← Nat.mul_add, c]
    have f : 2 * (d + 1) * l.length = 2 * d * l.length + 2 * l.length := by
      rw [Nat.mul_add, Nat.add_mul]
    rw [Nat.pow_succ]
    omega

section sweeps

variable (name : Fin (n + 3) → P) {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u : Fin (n + 3)}

/-- The state in which the button holds the position `u` in both rows. -/
def held (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Shown n → Bool :=
  state σ (only u) (only u) false true

theorem held_legal (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Legal (held σ u) :=
  legal_out (some_only u) link_from fun _ _ h => only_iff.1 h

/-- While the button holds the position, pushes of the right row do nothing. -/
theorem held_rights (b : Bool) : ∀ l : List (Fin (n + 3)),
    Goes (push Latch Legal) (reading name) (rights b l) (held σ u) [] (held σ u)
  | [] => .nil
  | x :: l => by
    refine .cons ?_ rfl (held_rights b l)
    by_cases e : only u x = b
    · exact push_idle e
    · refine push_blocked fun bad => e ?_
      rw [held, set_right] at bad
      cases b with
      | true =>
        have h : only u x = true := bad.home rfl x (set_same _ _ _)
        exact h
      | false =>
        cases h : only u x with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨y, hy⟩ := bad.someRight
          have hy : set (only u) x false y = true := hy
          by_cases e' : y = x
          · rw [e', set_same] at hy
            exact absurd hy (by simp)
          · rw [set_other _ _ e'] at hy
            exact e' ((only_iff.1 hy).trans (only_iff.1 h).symm)

theorem held_sweep : ∀ (d : Nat) (l : List (Fin (n + 3))),
    Goes (push Latch Legal) (reading name) (sweep d l) (held σ u) [] (held σ u)
  | 0, _ => .one (push_idle rfl) rfl
  | d + 1, _ => ((held_rights name true _).then ((held_rights name false _).then
      (held_sweep d _))).then ((held_rights name true _).then ((held_rights name false _).then
      (held_sweep d _)))

/-- Plates of the right row are pushed in. All that the switches allow go in. -/
theorem rights_on : ∀ (l : List (Fin (n + 3))) {B : Fin (n + 3) → Bool},
    Legal (state σ (only u) B false false) → ∃ B', Legal (state σ (only u) B' false false) ∧
      (∀ x, B x = true → B' x = true) ∧ (∀ x, B' x = true → B x = true ∨ x ∈ l) ∧
      (∀ x, x ∈ l → Linked σ u x → B' x = true) ∧
      Goes (push Latch Legal) (reading name) (rights true l) (state σ (only u) B false false) []
        (state σ (only u) B' false false)
  | [], B, ok => ⟨B, ok, fun _ h => h, fun _ h => Or.inl h,
      fun _ h => absurd h (List.not_mem_nil _), .nil⟩
  | x :: l, B, ok => by
    have link : ∀ v, B v = true → Linked σ u v := fun v hv i hi =>
      ok.linked u i (only_iff.2 rfl) (by rw [hi]; exact hv)
    by_cases hx : Linked σ u x
    · have ok' : Legal (state σ (only u) (set B x true) false false) := by
        refine legal_out ⟨x, set_same _ _ _⟩ (fun v hv => ?_) (by simp)
        by_cases e : v = x
        · exact e ▸ hx
        · rw [set_other _ _ e] at hv
          exact link v hv
      obtain ⟨B', ok'', more, less, all, goes⟩ := rights_on l ok'
      refine ⟨B', ok'', fun v hv => more v ?_, fun v hv => ?_, fun v hv h => ?_,
        .cons (push_ok set_right ok' (law_rows fun _ _ => wheel_latch)) ?_ goes⟩
      · by_cases e : v = x
        · rw [e, set_same]
        · rw [set_other _ _ e, hv]
      · by_cases e : v = x
        · exact Or.inr (e ▸ List.mem_cons_self _ _)
        · rcases less v hv with h | h
          · rw [set_other _ _ e] at h
            exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hv with e | h'
        · exact more v (by rw [e, set_same])
        · exact all v h' h
      · show name _ = name _
        rw [seen_out ok, seen_out ok']
    · obtain ⟨B', ok', more, less, all, goes⟩ := rights_on l ok
      refine ⟨B', ok', more, fun v hv => (less v hv).imp id (List.mem_cons_of_mem _),
        fun v hv h => ?_, .cons (push_blocked ?_) rfl goes⟩
      · rcases List.mem_cons.1 hv with e | h'
        · exact absurd (e ▸ h) hx
        · exact all v h' h
      · intro bad
        rw [set_right] at bad
        exact hx fun i hi => bad.linked u i (only_iff.2 rfl) (by rw [hi]; exact set_same _ _ _)

/-- **The sweep finds the shown position.** -/
theorem goes_sweep : ∀ (d : Nat) (l : List (Fin (n + 3))) {B : Fin (n + 3) → Bool},
    Legal (state σ (only u) B false false) → ∃ t, Goes (push Latch Legal) (reading name)
      (sweep d l) (state σ (only u) B false false) [] t ∧
      (t = held σ u ∨ ∃ B', t = state σ (only u) B' false false ∧
        Legal (state σ (only u) B' false false) ∧ ∀ x, B' x = true → B x = true ∨ x ∈ l) ∧
      (u ∈ l → (∀ x, x ∈ l → x.val / 2 ^ d = u.val / 2 ^ d) → (∀ x, B x = true → x ∈ l) →
        t = held σ u)
  | 0, l, B, ok => by
    by_cases one : B = only u
    · subst one
      refine ⟨held σ u, .one (push_ok set_button (held_legal σ u) ⟨fun _ _ => rfl, ?_⟩) ?_,
        Or.inl rfl, fun _ _ _ => rfl⟩
      · intro h
        exact absurd h (by simp [state])
      · exact congrArg name ((seen_out (held_legal σ u)).trans (seen_out ok).symm)
    · refine ⟨_, .one (push_blocked fun bad => one ?_) rfl, Or.inr ⟨B, rfl, ok, fun _ => Or.inl⟩,
        fun _ all sub => ?_⟩
      · rw [set_button] at bad
        have sub : ∀ x, B x = true → x = u := fun x hx => only_iff.1 (bad.home rfl x hx)
        obtain ⟨y, hy⟩ := bad.someRight
        have hy : B y = true := hy
        exact only_eq (sub y hy ▸ hy) sub
      · have sub' : ∀ x, B x = true → x = u := fun x hx => by
          have h := all x (sub x hx)
          simp only [Nat.pow_zero, Nat.div_one] at h
          exact Fin.ext h
        obtain ⟨y, hy⟩ := ok.someRight
        have hy : B y = true := hy
        exact absurd (only_eq (sub' y hy ▸ hy) sub') one
  | d + 1, l, B, ok => by
    -- One half of the sweep, with the two parts of the list in either order.
    have half : ∀ (f : Fin (n + 3) → Bool) {B : Fin (n + 3) → Bool},
        Legal (state σ (only u) B false false) →
        (∀ x, x.val / 2 ^ (d + 1) = u.val / 2 ^ (d + 1) → f x = f u →
          x.val / 2 ^ d = u.val / 2 ^ d) →
        ∃ t, Goes (push Latch Legal) (reading name) (rights true (l.filter f) ++
            (rights false (l.filter fun x => !f x) ++ sweep d (l.filter f)))
            (state σ (only u) B false false) [] t ∧
          (t = held σ u ∨ ∃ B', t = state σ (only u) B' false false ∧
            Legal (state σ (only u) B' false false) ∧ ∀ x, B' x = true → B x = true ∨ x ∈ l) ∧
          (u ∈ l → f u = true → (∀ x, x ∈ l → x.val / 2 ^ (d + 1) = u.val / 2 ^ (d + 1)) →
            (∀ x, B x = true → x ∈ l) → t = held σ u) := by
      intro f B ok digits
      obtain ⟨B1, ok1, _, less1, all1, goes1⟩ := rights_on name (l.filter f) ok
      obtain ⟨B2, ok2, less2, keep2, one2, goes2⟩ := rights_off (fun _ _ => wheel_latch) name
        (l.filter fun x => !f x) ok1
      obtain ⟨t, goes3, ends, found⟩ := goes_sweep d (l.filter f) ok2
      refine ⟨t, goes1.then (goes2.then goes3), ends.imp id ?_, fun hu fu all sub => ?_⟩
      · rintro ⟨B3, e, ok3, less3⟩
        refine ⟨B3, e, ok3, fun x hx => ?_⟩
        rcases less3 x hx with h | h
        · exact (less1 x (less2 x h)).imp id fun h => (List.mem_filter.1 h).1
        · exact Or.inr (List.mem_filter.1 h).1
      · have mem : u ∈ l.filter f := List.mem_filter.2 ⟨hu, fu⟩
        have on1 : B1 u = true := all1 u mem (linked_self σ u)
        have out : u ∉ l.filter fun x => !f x := fun h => by
          have := (List.mem_filter.1 h).2
          rw [fu] at this
          exact absurd this (by simp)
        have on2 : B2 u = true := keep2 u on1 out
        refine found mem (fun x hx => ?_) fun x hx => ?_
        · obtain ⟨a, b⟩ := List.mem_filter.1 hx
          exact digits x (all x a) (b.trans fu.symm)
        · have hl : x ∈ l := (less1 x (less2 x hx)).elim (sub x) fun h => (List.mem_filter.1 h).1
          cases e : f x with
          | true => exact List.mem_filter.2 ⟨hl, e⟩
          | false =>
            have h := one2 x (List.mem_filter.2 ⟨hl, by rw [e]; rfl⟩) hx u on2
            rw [← h, fu] at e
            exact absurd e (by simp)
    have digit : ∀ x : Fin (n + 3), x.val / 2 ^ (d + 1) = u.val / 2 ^ (d + 1) →
        (x.val / 2 ^ d % 2 = 0 ↔ u.val / 2 ^ d % 2 = 0) → x.val / 2 ^ d = u.val / 2 ^ d := by
      intro x h h'
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      omega
    have same : (fun x : Fin (n + 3) => !!even d x) = even d := funext fun x => Bool.not_not _
    obtain ⟨t, goes, ends, found⟩ := half (even d) ok fun x h h' =>
      digit x h (decide_eq_decide.1 h')
    have second := fun {B : Fin (n + 3) → Bool} (ok : Legal (state σ (only u) B false false)) =>
      half (fun x => !even d x) ok fun x h h' => digit x h (decide_eq_decide.1 (by
        have h' : (!even d x) = !even d u := h'
        have := congrArg (!·) h'
        simpa only [Bool.not_not] using this))
    simp only [same] at second
    rcases ends with e | ⟨B', e, ok', less⟩
    · subst e
      refine ⟨held σ u, ?_, Or.inl rfl, fun _ _ _ => rfl⟩
      exact goes.then ((held_rights name true _).then ((held_rights name false _).then
        (held_sweep name d _)))
    · subst e
      obtain ⟨t', goes', ends', found'⟩ := second ok'
      refine ⟨t', goes.then goes', ends'.imp id ?_, fun hu all sub => ?_⟩
      · rintro ⟨B'', e, ok'', less'⟩
        exact ⟨B'', e, ok'', fun x hx => (less' x hx).elim (less x) Or.inr⟩
      · cases fu : even d u with
        | true =>
          have bad := found hu fu all sub
          have h := congrFun bad .button
          exact absurd h (by simp [state, held])
        | false => exact found' hu (by simp only [fu]; rfl) all fun x hx => (less x hx).elim (sub x) id

/-- **The list for the position `q` that works from every state.** It brings the box home, sweeps
the right row, pulls the button out again, and then plays as before. The number `d` is chosen such
that there are at most `2 ^ d` positions. -/
def sure (d : Nat) (q : Fin (n + 3)) : List (Shown n × Bool) :=
  home n ++ (sweep d (fins (n + 3)) ++ ((.button, false) :: (dial q ++ ((.latch, true) :: home n))))

theorem sure_length (d : Nat) (q : Fin (n + 3)) :
    (sure d q).length ≤ 2 * d * (n + 3) + 2 ^ d + 5 * (n + 3) + 8 := by
  have h := sweep_length d (fins (n + 3))
  rw [fins_length] at h
  simp only [sure, List.length_append, List.length_cons, home_length, dial_length]
  omega

open Classical in
/-- **One list for each position, from every legal state and for every wish.** The house rule is the
latch rule. The list `sure d q` needs no tidy right row. If the switches allow the step from the
shown position to `q`, then the box comes to rest at `q`. If they do not, then it comes to rest at
the shown position and nothing that is shown has changed. -/
theorem goes_sure {d : Nat} (enough : n + 3 ≤ 2 ^ d) {s : Shown n → Bool} (hs : Legal s)
    (sσ : Set σ s) (q : Fin (n + 3)) : ∃ r, (Linked σ (seen s) q → r = q) ∧
      (¬ Linked σ (seen s) q → r = seen s) ∧
      Goes (push Latch Legal) (reading name) (sure d q) s
        (if name r = name (seen s) then [] else [name r]) (calm σ r) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Latch s t := fun _ _ => wheel_latch
  obtain ⟨ok, first⟩ := goes_home wheel name hs sσ
  obtain ⟨t, second, _, found⟩ := goes_sweep name d (fins (n + 3)) ok
  have zero : ∀ x : Fin (n + 3), x.val / 2 ^ d = 0 := fun x =>
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt enough)
  have e := found (fins_complete _ _) (fun x _ => (zero x).trans (zero _).symm)
    fun x _ => fins_complete _ x
  subst e
  have calm_ok := calm_legal σ (seen s)
  have third : push Latch Legal (.button, false) (held σ (seen s)) = calm σ (seen s) :=
    push_ok set_button calm_ok (wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩)
  obtain ⟨r, link, yes, no, fourth⟩ := goes_dial wheel name calm_ok q
  refine ⟨r, yes, fun h => no h fun v hv => only_iff.1 hv, first.then (second.then (.cons third
    (congrArg name ((calm_seen σ _).trans (seen_out (held_legal σ _)).symm)) (fourth.then ?_)))⟩
  exact goes_latch wheel name link

end sweeps

end BlindLatch
