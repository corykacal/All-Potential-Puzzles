-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Part2

namespace NobodyChooses
open Motion

variable {P : Type}

/-! ### A box with one coin -/

/-- The three places of the coin. It stands on a ridge, or it lies left or right of it. -/
inductive Side
  | up
  | left
  | right

/-- A box with one coin. Everything else is the `Control`. `hand a b` says that the player can go
from `a` to `b`. Some of these steps lift the coin or lay it down. Where the control leaves the
coin `free`, the coin on the ridge can fall, and nobody chooses the side. -/
structure CoinBox (Q : Type) where
  Control : Type
  hand : Control × Side → Control × Side → Prop
  free : Control → Prop
  look : Control × Side → Q

/-- The fall changes the coin and nothing else. -/
def CoinBox.game {Q : Type} (K : CoinBox Q) : Game Q where
  State := K.Control × Side
  act a A := (∃ b, K.hand a b ∧ A = fun u => u = b) ∨
    (K.free a.1 ∧ a.2 = .up ∧ A = fun u => u.1 = a.1 ∧ u.2 ≠ .up)
  look := K.look
  outcome := by
    rintro a A (⟨b, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact ⟨b, rfl⟩
    · exact ⟨(a.1, .left), rfl, nofun⟩

/-- What is asked of the box. The hand can take back every step. A step of the hand moves the
control or the coin and never both. Where the coin is free the hand can't move it. -/
structure CoinBox.Plain {Q : Type} (K : CoinBox Q) : Prop where
  fair : ∀ a b, K.hand a b → K.hand b a
  single : ∀ a b, K.hand a b → a.1 = b.1 ∨ a.2 = b.2
  away : ∀ c x y, K.hand (c, x) (c, y) → x ≠ y → ¬ K.free c

/-! #### Lists of outcomes -/

/-- All ways to leave out members of a list. -/
def subs {S : Type} : List S → List (List S)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem subs_tail {S : Type} {t : S} {r : List S} : ∀ {l : List S}, t :: r ∈ subs l → r ∈ subs l
  | [], h => by simp [subs] at h
  | a :: l, h => by
    simp only [subs, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨m, h, e⟩
    · exact .inl (subs_tail h)
    · injection e with _ e
      exact .inl (e ▸ h)

theorem subs_filter {S : Type} (p : S → Bool) : ∀ l : List S, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := subs_filter p l
    simp only [subs, List.mem_append, List.mem_map]
    cases h : p a
    · rw [List.filter_cons_of_neg (by rw [h]; simp)]
      exact .inl ih
    · rw [List.filter_cons_of_pos h]
      exact .inr ⟨_, ih, rfl⟩

/-- A list of outcomes that are still possible. -/
abbrev Rest (S : Type) [Listed S] := { l : List S // l ∈ subs (Listed.all : List S) }

/-- The positions of the control. `at s` shows the position `s`, and the coin may be lifted. In
`drop o l` the coin is free, and the list says which outcomes are still possible. Here `o` is the
position from which the move began if nothing has fallen yet. In `held l` the coin may be lifted
again. -/
inductive Control (S : Type) [Listed S]
  | at (s : S)
  | held (l : Rest S)
  | drop (o : Option S) (l : Rest S)

/-- The steps of the hand in one direction. -/
inductive Hand (G : Game P) [Listed G.State] :
    Control G.State × Side → Control G.State × Side → Prop
  | lift (s x) : Hand G (.at s, x) (.at s, .up)
  | load {s A} {l : Rest G.State} : G.act s A → (∀ t, t ∈ l.1 ↔ A t) →
      Hand G (.at s, .up) (.drop (some s) l, .up)
  | hit {o t r} {l : Rest G.State} : l.1 = t :: r → Hand G (.drop o l, .left) (.at t, .left)
  | last {o t} {l : Rest G.State} : l.1 = [t] → Hand G (.drop o l, .right) (.at t, .right)
  | miss {o t} {l r : Rest G.State} : l.1 = t :: r.1 → r.1 ≠ [] →
      Hand G (.drop o l, .right) (.held r, .right)
  | again (r) : Hand G (.held r, .right) (.held r, .up)
  | go (r) : Hand G (.held r, .up) (.drop none r, .up)

/-- The box that plays the game `G`. -/
def coinBox (G : Game P) [Listed G.State] : CoinBox (Option P) where
  Control := Control G.State
  hand a b := Hand G a b ∨ Hand G b a
  free
    | .drop _ _ => True
    | _ => False
  look
    | (.at s, _) => some (G.look s)
    | _ => none

theorem coinBox_plain (G : Game P) [Listed G.State] : (coinBox G).Plain := by
  refine ⟨fun a b => Or.symm, ?_, ?_⟩
  · rintro a b (h | h) <;> cases h <;> first | exact .inl rfl | exact .inr rfl
  · rintro c x y (h | h) ne f <;> cases h <;> first | exact f | exact ne rfl

section box

variable {G : Game P} [Listed G.State]

/-- The outcomes that are still possible. -/
def left : Control G.State × Side → List G.State
  | (.at s, _) => [s]
  | (.held r, _) => r.1
  | (.drop _ l, .up) => l.1
  | (.drop _ l, .left) => l.1.take 1
  | (.drop _ l, .right) => match l.1 with
    | [] => []
    | [t] => [t]
    | _ :: r => r

/-- Before the first fall of a move. -/
def Fresh (a : Control G.State × Side) : Prop := ∃ s l, a = (.drop (some s) l, .up)

/-- The hand never changes what is still possible, except when it begins a move. -/
theorem hand_left {a b : Control G.State × Side} (h : Hand G a b) :
    (left a = left b ∧ ¬ Fresh a ∧ ¬ Fresh b) ∨
    ∃ s A l, a = (.at s, .up) ∧ b = (.drop (some s) l, .up) ∧ G.act s A ∧ ∀ t, t ∈ l.1 ↔ A t := by
  cases h with
  | lift s x => exact .inl ⟨rfl, nofun, nofun⟩
  | load a h => exact .inr ⟨_, _, _, rfl, rfl, a, h⟩
  | hit e => exact .inl ⟨by simp only [left, e]; rfl, nofun, nofun⟩
  | last e => exact .inl ⟨by simp only [left, e], nofun, nofun⟩
  | @miss o t l r e ne =>
    refine .inl ⟨?_, nofun, nofun⟩
    simp only [left, e]
  | again r => exact .inl ⟨rfl, nofun, nofun⟩
  | go r => exact .inl ⟨rfl, nofun, nofun⟩

/-- The ends are exactly the positions of a list, with the coin in some place. -/
def Exact (Z : Control G.State × Side → Prop) (l : List G.State) : Prop :=
  (∀ z, Z z → ∃ t, t ∈ l ∧ ∃ y, z = (.at t, y)) ∧ ∀ t, t ∈ l → ∃ y, Z (.at t, y)

theorem shown {a : Control G.State × Side} (h : ((coinBox G).look a).isSome = true) :
    ∃ s y, a = (.at s, y) := by
  rcases a with ⟨c | c | c, y⟩
  · exact ⟨_, _, rfl⟩
  · cases h
  · cases h

theorem not_shown {s : G.State} {y : Side} : (coinBox G).look (.at s, y) ≠ none := nofun

theorem left_falls (o : Option G.State) (l : Rest G.State) (t : G.State) :
    t ∈ l.1 ↔ t ∈ left (.drop o l, .left) ∨ t ∈ left (.drop o l, .right) := by
  rcases l with ⟨l, h⟩
  match l with
  | [] => simp [left]
  | [a] => simp [left]
  | a :: b :: r => simp [left]

/-- **What can come out.** From every point of a move the play ends in exactly the positions that
are still possible, whatever the player does on the way. Before the first fall the player may also
go back. -/
theorem through_exact {a : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (h : (coinBox G).game.Through a Z) :
    Exact Z (left a) ∨ ∃ s l, a = (.drop (some s) l, .up) ∧ Exact Z [s] := by
  induction h with
  | @rest a h =>
    obtain ⟨s, y, rfl⟩ := shown h
    refine .inl ⟨fun z e => ⟨s, List.mem_singleton.2 rfl, y, e⟩, fun t m => ⟨y, ?_⟩⟩
    rw [List.mem_singleton.1 m]
  | @act a A X n act _ ih =>
    rcases act with ⟨b, h, rfl⟩ | ⟨f, e, rfl⟩
    · have same : (fun v => ∃ u, u = b ∧ X u v) = X b := by
        funext v
        exact propext ⟨fun ⟨_, e, x⟩ => e ▸ x, fun x => ⟨b, rfl, x⟩⟩
      have back : ∀ l, Exact (X b) l → Exact (fun v => ∃ u, u = b ∧ X u v) l :=
        fun l e => same.symm ▸ e
      suffices g : Exact (X b) (left a) ∨ ∃ s l, a = (.drop (some s) l, .up) ∧ Exact (X b) [s] from
        g.imp (back _) fun ⟨s, l, e, x⟩ => ⟨s, l, e, back _ x⟩
      have ih := ih b rfl
      rcases h with h | h
      · rcases hand_left h with ⟨e, _, no⟩ | ⟨s, _, _, rfl, _⟩
        · rcases ih with ih | ⟨s, l, rfl, _⟩
          · exact .inl (e ▸ ih)
          · exact absurd ⟨s, l, rfl⟩ no
        · exact absurd n (not_shown (y := .up))
      · rcases hand_left h with ⟨e, no, _⟩ | ⟨s, _, l, rfl, rfl, _⟩
        · rcases ih with ih | ⟨s, l, rfl, _⟩
          · exact .inl (e ▸ ih)
          · exact absurd ⟨s, l, rfl⟩ no
        · rcases ih with ih | ⟨_, _, e, _⟩
          · exact .inr ⟨s, l, rfl, ih⟩
          · cases e
    · obtain ⟨c, y⟩ := a
      have e : y = .up := e
      subst e
      cases c with
      | «at» => cases f
      | held => cases f
      | drop o l =>
        have hl := (ih (.drop o l, .left) ⟨rfl, nofun⟩).resolve_right nofun
        have hr := (ih (.drop o l, .right) ⟨rfl, nofun⟩).resolve_right nofun
        refine .inl ⟨?_, ?_⟩
        · rintro z ⟨⟨c, y⟩, ⟨e, ne⟩, x⟩
          have e : c = .drop o l := e
          subst e
          cases y with
          | up => exact absurd rfl ne
          | left =>
            obtain ⟨t, m, e⟩ := hl.1 z x
            exact ⟨t, (left_falls o l t).2 (.inl m), e⟩
          | right =>
            obtain ⟨t, m, e⟩ := hr.1 z x
            exact ⟨t, (left_falls o l t).2 (.inr m), e⟩
        · intro t m
          rcases (left_falls o l t).1 m with m | m
          · obtain ⟨y, x⟩ := hl.2 t m
            exact ⟨y, (.drop o l, .left), ⟨rfl, nofun⟩, x⟩
          · obtain ⟨y, x⟩ := hr.2 t m
            exact ⟨y, (.drop o l, .right), ⟨rfl, nofun⟩, x⟩

/-- One step of the hand in front. -/
theorem through_hand {a b : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (n : (coinBox G).look a = none) (h : Hand G a b) (t : (coinBox G).game.Through b Z) :
    (coinBox G).game.Through a Z := by
  have q := Game.Through.act (G := (coinBox G).game) (t := a) (X := fun _ => Z) n
    (.inl ⟨b, .inl h, rfl⟩) fun u e => e ▸ t
  have same : (fun v => ∃ u, u = b ∧ Z v) = Z := by
    funext v
    exact propext ⟨fun ⟨_, _, x⟩ => x, fun x => ⟨b, rfl, x⟩⟩
  exact same ▸ q

/-- The coin can fall again and again until the move is finished. -/
theorem falls : ∀ (k : Nat) (o : Option G.State) (l : Rest G.State), l.1.length = k → l.1 ≠ [] →
    ∃ Z, (coinBox G).game.Through (.drop o l, .up) Z ∧ Exact Z l.1 := by
  intro k
  induction k with
  | zero => exact fun o l h ne => absurd (List.length_eq_zero.1 h) ne
  | succ k ih =>
    intro o l len ne
    obtain ⟨t, r, e⟩ := List.exists_cons_of_ne_nil ne
    have hl : (coinBox G).game.Through (.drop o l, .left) fun u => u = (.at t, .left) :=
      through_hand rfl (.hit e) (.rest rfl)
    have hr : ∃ Z, (coinBox G).game.Through (.drop o l, .right) Z := by
      by_cases c : r = []
      · rw [c] at e
        exact ⟨_, through_hand rfl (.last e) (.rest rfl)⟩
      · let r' : Rest G.State := ⟨r, subs_tail (t := t) (e ▸ l.2)⟩
        obtain ⟨Z, h, _⟩ := ih none r' (by
          have := len
          rw [e] at this
          exact Nat.succ.inj this) c
        exact ⟨Z, through_hand rfl (.miss (r := r') e c)
          (through_hand rfl (.again r') (through_hand rfl (.go r') h))⟩
    obtain ⟨Zr, hr⟩ := hr
    have q := Game.Through.act (G := (coinBox G).game) (t := (.drop o l, .up))
      (X := fun u v => (u.2 = .left ∧ v = (.at t, .left)) ∨ (u.2 = .right ∧ Zr v)) rfl
      (.inr ⟨trivial, rfl, rfl⟩) (by
        rintro ⟨c, y⟩ ⟨e, ne⟩
        have e : c = .drop o l := e
        subst e
        cases y with
        | up => exact absurd rfl ne
        | left =>
          have same : (fun v => ((Side.left = .left) ∧ v = (Control.at t, .left)) ∨
              (Side.left = .right ∧ Zr v)) = fun v => v = (.at t, .left) := by
            funext v
            exact propext ⟨fun h => h.elim And.right nofun, fun h => .inl ⟨rfl, h⟩⟩
          exact (congrArg ((coinBox G).game.Through _) same).mpr hl
        | right =>
          have same : (fun v => ((Side.right = .left) ∧ v = (Control.at t, .left)) ∨
              (Side.right = .right ∧ Zr v)) = Zr := by
            funext v
            exact propext ⟨fun h => h.elim nofun And.right, fun h => .inr ⟨rfl, h⟩⟩
          exact (congrArg ((coinBox G).game.Through _) same).mpr hr)
    refine ⟨_, q, ?_⟩
    have el := (through_exact hl).resolve_right nofun
    have er := (through_exact hr).resolve_right nofun
    constructor
    · rintro z ⟨⟨c, y⟩, _, ⟨_, x⟩ | ⟨_, x⟩⟩
      · obtain ⟨t, m, e⟩ := el.1 z x
        exact ⟨t, (left_falls o l t).2 (.inl m), e⟩
      · obtain ⟨t, m, e⟩ := er.1 z x
        exact ⟨t, (left_falls o l t).2 (.inr m), e⟩
    · intro u m
      rcases (left_falls o l u).1 m with m | m
      · obtain ⟨y, x⟩ := el.2 u m
        exact ⟨y, (.drop o l, .left), ⟨rfl, nofun⟩, .inl ⟨rfl, x⟩⟩
      · obtain ⟨y, x⟩ := er.2 u m
        exact ⟨y, (.drop o l, .right), ⟨rfl, nofun⟩, .inr ⟨rfl, x⟩⟩

/-- What one turn of the box does. -/
theorem turn_cases {s : G.State} {y : Side} {Z : Control G.State × Side → Prop}
    (h : (coinBox G).game.Turn (.at s, y) Z) :
    Exact Z [s] ∨ ∃ A l, G.act s A ∧ (∀ t, t ∈ l ↔ A t) ∧ Exact Z l := by
  obtain ⟨A, X, a, below, rfl⟩ := h
  rcases a with ⟨b, h, rfl⟩ | ⟨f, _⟩
  · have same : (fun v => ∃ u, u = b ∧ X u v) = X b := by
      funext v
      exact propext ⟨fun ⟨_, e, x⟩ => e ▸ x, fun x => ⟨b, rfl, x⟩⟩
    have back : ∀ l, Exact (X b) l → Exact (fun v => ∃ u, u = b ∧ X u v) l :=
      fun l e => same.symm ▸ e
    suffices g : Exact (X b) [s] ∨ ∃ A l, G.act s A ∧ (∀ t, t ∈ l ↔ A t) ∧ Exact (X b) l from
      g.imp (back _) fun ⟨A, l, a, m, x⟩ => ⟨A, l, a, m, back _ x⟩
    have t := through_exact (below b rfl)
    rcases h with h | h
    · rcases hand_left h with ⟨e, _, no⟩ | ⟨s', A, l, e, rfl, a, lists⟩
      · rcases t with t | ⟨s, l, rfl, _⟩
        · exact .inl (by rw [← e] at t; exact t)
        · exact absurd ⟨s, l, rfl⟩ no
      · cases e
        rcases t with t | ⟨_, _, e, t⟩
        · exact .inr ⟨A, l.1, a, lists, t⟩
        · cases e
          exact .inl t
    · rcases hand_left h with ⟨e, no, _⟩ | ⟨_, _, _, _, e, _⟩
      · rcases t with t | ⟨s, l, rfl, _⟩
        · exact .inl (by rw [e] at t; exact t)
        · exact absurd ⟨s, l, rfl⟩ no
      · cases e
  · cases f

/-- A turn that begins with a step of the hand. -/
theorem turn_hand {a b : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (h : Hand G a b) (t : (coinBox G).game.Through b Z) : (coinBox G).game.Turn a Z := by
  refine ⟨fun u => u = b, fun _ => Z, .inl ⟨b, .inl h, rfl⟩, fun _ _ => by simp_all, ?_⟩
  funext v
  exact propext ⟨fun x => ⟨b, rfl, x⟩, fun ⟨_, _, x⟩ => x⟩

theorem turns_eq {G H : Game P} {s t : G.State} {s' t' : H.State} (h : H.look s' = G.look s)
    (h' : H.look t' = G.look t) : H.turns s' t' = G.turns s t := by
  unfold Game.turns
  rw [h, h']

/-- A state of the finished box that shows the position `s`. -/
def Shows (s : G.State) (q : (coinBox G).game.settled.State) : Prop := ∃ y, q.1 = (.at s, y)

theorem Shows.look {s : G.State} {q : (coinBox G).game.settled.State} (h : Shows s q) :
    (coinBox G).game.settled.look q = G.look s := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨y, e⟩ := h
  have e : q = (.at s, y) := e
  subst e
  rfl

open Classical in
/-- **The box is the game.** Nobody who finishes every move can tell them apart. -/
theorem coinBox_like (G : Game P) [Listed G.State] :
    Like True G (coinBox G).game.settled := by
  refine ⟨Shows, ⟨Shows.look, Answers.of_steps ?_, Answers.of_steps ?_⟩,
    fun s => ⟨⟨(.at s, .up), rfl⟩, .up, rfl⟩, fun ⟨q, h⟩ => shown h⟩
  · rintro s q A s' r a b
    let l : Rest G.State := ⟨Listed.all.filter fun t => decide (A t), subs_filter _ _⟩
    have hl : ∀ t, t ∈ l.1 ↔ A t := fun t => by
      simp only [l, List.mem_filter, Listed.complete, true_and, decide_eq_true_eq]
    obtain ⟨Z, th, ex⟩ := falls _ (some s) l rfl (List.ne_nil_of_mem ((hl s').2 b))
    let q1 : (coinBox G).game.settled.State := ⟨(.at s, .up), rfl⟩
    have r1 : Shows s q1 := ⟨.up, rfl⟩
    have a0 : (coinBox G).game.settled.act q fun u => u.1 = q1.1 := by
      obtain ⟨y, e⟩ := r
      exact ⟨fun u => u = q1.1, e ▸ turn_hand (.lift s y) (.rest rfl), rfl⟩
    have a1 : (coinBox G).game.settled.act q1 fun u => Z u.1 :=
      ⟨Z, turn_hand (.load a hl) th, rfl⟩
    have p := Game.Plan.act (X := fun _ => (coinBox G).game.settled.One q1 fun u => Z u.1) a0
      fun t e => by
        have e : t = q1 := Subtype.ext e
        rw [e]
        exact .single a1
    have zero : ∀ t, t.1 = q1.1 → (coinBox G).game.settled.turns q t = 0 := by
      intro t e
      have e : t = q1 := Subtype.ext e
      rw [e, turns_eq r.look r1.look]
      exact if_pos rfl
    refine ⟨_, p, ?_, fun _ => ?_⟩
    · rintro _ u ⟨t, _, e, ⟨z, rfl⟩, rfl⟩
      obtain ⟨t', m, r'⟩ := ex.1 u.1 z
      refine ⟨t', ⟨(hl t').1 m, ?_⟩, r'⟩
      rw [zero t e, Nat.zero_add, turns_eq r1.look (Shows.look r')]
    · obtain ⟨y, z⟩ := ex.2 s' ((hl s').2 b)
      have r' : Shows s' ⟨(.at s', y), rfl⟩ := ⟨y, rfl⟩
      refine ⟨_, ⟨q1, _, rfl, ⟨z, rfl⟩, ?_⟩, r'⟩
      rw [zero q1 rfl, Nat.zero_add, turns_eq r1.look r'.look]
  · rintro ⟨q, hq⟩ s _ q' r ⟨Z, turn, rfl⟩ z
    obtain ⟨y, e⟩ := id r
    have e : q = (.at s, y) := e
    subst e
    rcases turn_cases turn with e | ⟨A, l, a, same, e⟩
    · obtain ⟨t, m, r'⟩ := e.1 q'.1 z
      rw [List.mem_singleton.1 m] at r'
      have zero : (coinBox G).game.settled.turns ⟨(.at s, y), hq⟩ q' = 0 := by
        rw [turns_eq (Shows.look r) (Shows.look r')]
        exact if_pos rfl
      refine ⟨_, .stop s, ?_, fun _ => ⟨s, ⟨zero, rfl⟩, r'⟩⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨q', ⟨z, zero.symm⟩, r'⟩
    · refine ⟨_, .single a, ?_, fun _ => ?_⟩
      · rintro _ t ⟨b, rfl⟩
        obtain ⟨y', z'⟩ := e.2 t ((same t).2 b)
        have r' : Shows t ⟨(.at t, y'), rfl⟩ := ⟨y', rfl⟩
        exact ⟨_, ⟨z', (turns_eq (Shows.look r) r'.look).symm⟩, r'⟩
      · obtain ⟨t, m, r'⟩ := e.1 q'.1 z
        exact ⟨t, ⟨(same t).1 m, turns_eq (Shows.look r) (Shows.look r')⟩, r'⟩

end box

/-! #### Exactly the finite games -/

instance [Listed S] : Listed (Option S) :=
  ⟨none :: Listed.all.map some, by
    rintro (_ | s)
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (Listed.complete s))⟩

instance [Listed S] : Listed (Control S) :=
  ⟨Listed.all.map .at ++ (subs Listed.all).attach.map .held ++
    (Listed.all : List (Option S)).bind fun o => (subs Listed.all).attach.map (.drop o), by
    rintro (s | l | ⟨o, l⟩)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem _ (Listed.complete s)))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem _ (List.mem_attach _ l)))
    · exact List.mem_append_right _ (List.mem_bind.2
        ⟨o, Listed.complete o, List.mem_map_of_mem _ (List.mem_attach _ l)⟩)⟩

/-- The states in which a position is shown are finitely many if all states are. -/
theorem settled_listed {K : CoinBox (Option P)} (l : Listed K.Control) :
    Nonempty (Listed K.game.settled.State) := by
  let all : List (K.Control × Side) :=
    (Listed.all : List K.Control).bind fun c => [(c, .up), (c, .left), (c, .right)]
  have full : ∀ a, a ∈ all := by
    rintro ⟨c, y⟩
    refine List.mem_bind.2 ⟨c, Listed.complete c, ?_⟩
    cases y <;> simp
  refine ⟨⟨all.filterMap fun a => if h : (K.look a).isSome = true then some ⟨a, h⟩ else none, ?_⟩⟩
  rintro ⟨a, h⟩
  exact List.mem_filterMap.2 ⟨a, full a, dif_pos h⟩

/-- The game is like one with finitely many states. -/
def Game.Small (G : Game P) : Prop := ∃ F : Game P, Nonempty (Listed F.State) ∧ Like True G F

/-- **One coin is enough.** The finite games are exactly the boxes with finitely many positions in
which the hand can take back every step and one coin can fall from a ridge. Nobody who finishes
every move can tell the box from the game. No latch is needed beside the coin. -/
theorem one_coin (G : Game P) : G.Small ↔ ∃ K : CoinBox (Option P),
    Nonempty (Listed K.Control) ∧ K.Plain ∧ Like True G K.game.settled := by
  constructor
  · rintro ⟨F, ⟨l⟩, h⟩
    exact ⟨coinBox F, ⟨inferInstanceAs (Listed (Control F.State))⟩, coinBox_plain F, h.trans (coinBox_like F)⟩
  · rintro ⟨K, ⟨l⟩, _, h⟩
    exact ⟨_, settled_listed l, h⟩

theorem small_ordinary {M : Mech P} : (ordinary M).Small ↔ M.Small := by
  constructor
  · rintro ⟨F, l, h⟩
    obtain ⟨step, h'⟩ := ordinary_self (ordinary_iff.1 ⟨M, h.symm⟩)
    exact ⟨⟨F.State, step, F.look⟩, l, like_iff.1 (h.trans h')⟩
  · rintro ⟨F, l, h⟩
    exact ⟨ordinary F, l, like_iff.2 h⟩

/-- **A falling coin is also a latch.** An ordinary mechanism with finitely many states may have
one-way moves. It too is a box with one coin in which the hand can take back every step. -/
theorem coin_as_latch (M : Mech P) : M.Small ↔ ∃ K : CoinBox (Option P),
    Nonempty (Listed K.Control) ∧ K.Plain ∧ Like True (ordinary M) K.game.settled :=
  small_ordinary.symm.trans (one_coin _)

end NobodyChooses
