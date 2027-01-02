-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
namespace OutsideSupply
open Motion
variable {P : Type}

/-! ### Lists of everything -/

/-- All ways to give each of `n` things a member of a list. -/
def funs {B : Type} (l : List B) : (n : Nat) → List (Fin n → B)
  | 0 => [fun i => i.elim0]
  | n + 1 => l.bind fun b => (funs l n).map fun f => Fin.cases b f

theorem cases_eta {B : Type} {n : Nat} (f : Fin (n + 1) → B) :
    (Fin.cases (f 0) fun i => f i.succ : Fin (n + 1) → B) = f := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem mem_funs {B : Type} {l : List B} : ∀ {n : Nat} {f : Fin n → B},
    (∀ i, f i ∈ l) → f ∈ funs l n
  | 0, f, _ => by
    have : f = fun i => i.elim0 := funext fun i => i.elim0
    rw [this]
    exact List.mem_singleton.2 rfl
  | n + 1, f, h => by
    refine List.mem_bind.2 ⟨f 0, h 0, List.mem_map.2 ⟨fun i => f i.succ, ?_, cases_eta f⟩⟩
    exact mem_funs fun i => h i.succ

theorem of_mem_funs {B : Type} {l : List B} : ∀ {n : Nat} {f : Fin n → B},
    f ∈ funs l n → ∀ i, f i ∈ l
  | 0, _, _ => fun i => i.elim0
  | n + 1, f, h => by
    obtain ⟨b, hb, h1⟩ := List.mem_bind.1 h
    obtain ⟨f', h2, e⟩ := List.mem_map.1 h1
    subst e
    intro i
    refine Fin.cases hb (fun i => ?_) i
    exact of_mem_funs h2 i

theorem length_funs {B : Type} (l : List B) : ∀ n, (funs l n).length = l.length ^ n
  | 0 => rfl
  | n + 1 => by
    have : ∀ m : List B, (m.bind fun b => (funs l n).map fun f =>
        (Fin.cases b f : Fin (n + 1) → B)).length = m.length * l.length ^ n := by
      intro m
      induction m with
      | nil => simp
      | cons b m ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, length_funs l n,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    show (l.bind _).length = _
    rw [this, Nat.pow_succ, Nat.mul_comm]

/-! ### Bins -/

/-- What is in the `d` bins. The pieces in one bin are all equal, so only their number counts. -/
abbrev Stock (d : Nat) := Fin d → Nat

def add {d : Nat} (x e : Stock d) : Stock d := fun i => x i + e i

/-- A move written on a card. The inside goes from `start` to `finish`. Out of each bin the hand
takes as many pieces as `take` says, and then it puts in as many as `give` says. -/
structure Card (Q : Type) (d : Nat) where
  start : Q
  take : Stock d
  give : Stock d
  finish : Q

/-- The card can be played if there are enough pieces. `e` is what stays in the bins. -/
def Card.Plays {Q : Type} {d : Nat} (c : Card Q d) (s t : Q × Stock d) : Prop :=
  s.1 = c.start ∧ t.1 = c.finish ∧ ∃ e, s.2 = add c.take e ∧ t.2 = add c.give e

def Card.back {Q : Type} {d : Nat} (c : Card Q d) : Card Q d := ⟨c.finish, c.give, c.take, c.start⟩

variable {Q : Type} {d : Nat}

theorem Card.back_plays {c : Card Q d} {s t : Q × Stock d} (h : c.Plays s t) : c.back.Plays t s :=
  let ⟨a, b, e, x, y⟩ := h
  ⟨b, a, e, y, x⟩

/-- **Spare pieces get in nobody's way.** What can be done can also be done with more pieces in the
bins, and the extra ones stay. So no bin can feel that it is empty. -/
def Careless (law : Q × Stock d → Q × Stock d → Prop) : Prop :=
  ∀ q r x y e, law (q, x) (r, y) → law (q, add x e) (r, add y e)

/-- One move changes each bin by at most `b` pieces. -/
def Gradual (b : Nat) (law : Q × Stock d → Q × Stock d → Prop) : Prop :=
  ∀ s t, law s t → ∀ i, s.2 i ≤ t.2 i + b ∧ t.2 i ≤ s.2 i + b

/-- **Dickson's lemma.** If more pieces never hurt, then finitely many stocks are the least ones
that are enough. -/
theorem least_stocks : ∀ {d : Nat} (U : Stock d → Prop), (∀ x e, U x → U (add x e)) →
    ∃ l : List (Stock d), (∀ b, b ∈ l → U b) ∧ ∀ x, U x → ∃ b, b ∈ l ∧ ∃ e, x = add b e
  | 0, U, _ => by
    have one : ∀ x y : Stock 0, x = y := fun x y => funext fun i => i.elim0
    by_cases h : U fun i => i.elim0
    · refine ⟨[fun i => i.elim0], fun b m => ?_, fun x _ => ⟨_, List.mem_singleton.2 rfl, x, one _ _⟩⟩
      rw [List.mem_singleton.1 m]
      exact h
    · exact ⟨[], fun _ m => (nomatch m), fun x hx => absurd (by rw [one x fun i => i.elim0] at hx; exact hx) h⟩
  | d + 1, U, up => by
    let cons (n : Nat) (x : Stock d) : Stock (d + 1) := Fin.cases n x
    have join : ∀ n m x e, add (cons n x) (cons m e) = cons (n + m) (add x e) := by
      intro n m x e
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    have shape : ∀ x : Stock (d + 1), ∃ n y, x = cons n y := fun x => ⟨_, _, (cases_eta x).symm⟩
    have up' : ∀ n x e, U (cons n x) → U (cons n (add x e)) := by
      intro n x e h
      have := up _ (cons 0 e) h
      rwa [join] at this
    have more : ∀ n m x, n ≤ m → U (cons n x) → U (cons m x) := by
      intro n m x le h
      have := up _ (cons (m - n) fun _ => 0) h
      rw [join] at this
      have e : n + (m - n) = m := by omega
      rw [e] at this
      exact this
    obtain ⟨w, hw, cover⟩ := least_stocks (fun x => ∃ n, U (cons n x))
      fun x e ⟨n, h⟩ => ⟨n, up' n x e h⟩
    have bound : ∀ w : List (Stock d), (∀ b, b ∈ w → ∃ n, U (cons n b)) →
        ∃ N, ∀ b, b ∈ w → U (cons N b) := by
      intro w
      induction w with
      | nil => exact fun _ => ⟨0, fun _ m => nomatch m⟩
      | cons a w ih =>
        intro h
        obtain ⟨n, hn⟩ := h a (List.mem_cons_self _ _)
        obtain ⟨N, hN⟩ := ih fun b m => h b (List.mem_cons_of_mem _ m)
        refine ⟨n + N, fun b m => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · rw [e]; exact more _ _ _ (by omega) hn
        · exact more _ _ _ (by omega) (hN b m)
    obtain ⟨N, hN⟩ := bound w hw
    have rows : ∀ n, ∃ l : List (Stock d), (∀ b, b ∈ l → U (cons n b)) ∧
        ∀ x, U (cons n x) → ∃ b, b ∈ l ∧ ∃ e, x = add b e :=
      fun n => least_stocks (fun x => U (cons n x)) (up' n)
    refine ⟨(List.range (N + 1)).bind fun n => (rows n).choose.map (cons n), ?_, ?_⟩
    · intro b m
      obtain ⟨n, _, m⟩ := List.mem_bind.1 m
      obtain ⟨x, m, e⟩ := List.mem_map.1 m
      rw [← e]
      exact (rows n).choose_spec.1 x m
    · intro x hx
      obtain ⟨n, y, rfl⟩ := shape x
      by_cases small : n ≤ N
      · obtain ⟨b, m, e, r⟩ := (rows n).choose_spec.2 y hx
        refine ⟨cons n b, List.mem_bind.2 ⟨n, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨b, m, rfl⟩⟩, cons 0 e, ?_⟩
        rw [join, r]
        rfl
      · obtain ⟨b, m, e, r⟩ := cover y ⟨n, hx⟩
        have hy : U (cons N y) := r ▸ up' N b e (hN b m)
        obtain ⟨b, m, e, r⟩ := (rows N).choose_spec.2 y hy
        refine ⟨cons N b, List.mem_bind.2 ⟨N, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨b, m, rfl⟩⟩, cons (n - N) e, ?_⟩
        have h : N + (n - N) = n := by omega
        rw [join, h, r]

/-- **Exactly the finite decks of cards.** Let the inside of a box have finitely many positions and
let it have `d` bins for equal pieces. Its moves can be written on finitely many cards exactly when
spare pieces get in nobody's way and one move changes every bin by a bounded number of pieces. -/
theorem cards_exactly [Listed Q] (law : Q × Stock d → Q × Stock d → Prop) :
    (∃ deck : List (Card Q d), ∀ s t, law s t ↔ ∃ c, c ∈ deck ∧ c.Plays s t) ↔
      Careless law ∧ ∃ b, Gradual b law := by
  constructor
  · intro ⟨deck, h⟩
    constructor
    · intro q r x y e l
      obtain ⟨c, m, a, b, f, hx, hy⟩ := (h _ _).1 l
      refine (h _ _).2 ⟨c, m, a, b, add f e, ?_, ?_⟩
      · show add x e = _
        rw [show x = add c.take f from hx]
        funext i; exact Nat.add_assoc _ _ _
      · show add y e = _
        rw [show y = add c.give f from hy]
        funext i; exact Nat.add_assoc _ _ _
    · have top : ∀ {d : Nat} (x : Stock d), ∃ b, ∀ i, x i ≤ b := by
        intro d x
        induction d with
        | zero => exact ⟨0, fun i => i.elim0⟩
        | succ d ih =>
          obtain ⟨b, hb⟩ := ih fun i => x i.succ
          refine ⟨x 0 + b, fun i => ?_⟩
          refine Fin.cases (by omega) (fun i => ?_) i
          have := hb i
          omega
      have bound : ∀ deck : List (Card Q d), ∃ b, ∀ c, c ∈ deck → ∀ i,
          c.take i ≤ b ∧ c.give i ≤ b := by
        intro deck
        induction deck with
        | nil => exact ⟨0, fun _ m => nomatch m⟩
        | cons a deck ih =>
          obtain ⟨b, hb⟩ := ih
          obtain ⟨u, hu⟩ := top a.take
          obtain ⟨v, hv⟩ := top a.give
          refine ⟨u + v + b, fun c m i => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · have := hu i
            have := hv i
            rw [e]; omega
          · have := hb c m i
            omega
      obtain ⟨b, hb⟩ := bound deck
      refine ⟨b, fun s t l i => ?_⟩
      obtain ⟨c, m, _, _, f, hx, hy⟩ := (h _ _).1 l
      have := hb c m i
      rw [hx, hy]
      show c.take i + f i ≤ c.give i + f i + b ∧ c.give i + f i ≤ c.take i + f i + b
      omega
  · intro ⟨free, b, gradual⟩
    -- for each way to change the bins by at most `b`, the least stocks that are enough
    have part : ∀ k : Q × Q × Stock d × Stock d, ∃ deck : List (Card Q d),
        (∀ c, c ∈ deck → ∀ s t, c.Plays s t → law s t) ∧
        ∀ e, law (k.1, add k.2.2.1 e) (k.2.1, add k.2.2.2 e) →
          ∃ c, c ∈ deck ∧ c.Plays (k.1, add k.2.2.1 e) (k.2.1, add k.2.2.2 e) := by
      intro ⟨q, r, u, v⟩
      obtain ⟨l, good, cover⟩ := least_stocks (fun e => law (q, add u e) (r, add v e)) (by
        intro x e h
        have h := free _ _ _ _ e h
        have a : ∀ u, add (add u x) e = add u (add x e) :=
          fun u => funext fun i => Nat.add_assoc _ _ _
        rwa [a, a] at h)
      refine ⟨l.map fun e => ⟨q, add u e, add v e, r⟩, ?_, ?_⟩
      · intro c m ⟨s, x⟩ ⟨t, y⟩ ⟨a, b, f, hx, hy⟩
        obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
        cases a; cases b; cases hx; cases hy
        exact free _ _ _ _ f (good e m')
      · intro e h
        obtain ⟨e', m, f, rfl⟩ := cover e h
        refine ⟨_, List.mem_map.2 ⟨e', m, rfl⟩, rfl, rfl, f, ?_, ?_⟩
        · exact funext fun i => (Nat.add_assoc _ _ _).symm
        · exact funext fun i => (Nat.add_assoc _ _ _).symm
    let low := funs (List.range (b + 1)) d
    let keys : List (Q × Q × Stock d × Stock d) :=
      Listed.all.bind fun q => Listed.all.bind fun r => low.bind fun u => low.map fun v => (q, r, u, v)
    have key : ∀ q r u v, u ∈ low → v ∈ low → (q, r, u, v) ∈ keys := fun q r u v hu hv =>
      List.mem_bind.2 ⟨q, Listed.complete q, List.mem_bind.2 ⟨r, Listed.complete r,
        List.mem_bind.2 ⟨u, hu, List.mem_map.2 ⟨v, hv, rfl⟩⟩⟩⟩
    refine ⟨keys.bind fun k => (part k).choose, fun s t => ⟨?_, ?_⟩⟩
    · obtain ⟨q, x⟩ := s
      obtain ⟨r, y⟩ := t
      intro h
      let e : Stock d := fun i => min (x i) (y i)
      let u : Stock d := fun i => x i - y i
      let v : Stock d := fun i => y i - x i
      have hx : x = add u e := funext fun i => by
        show x i = (x i - y i) + min (x i) (y i)
        omega
      have hy : y = add v e := funext fun i => by
        show y i = (y i - x i) + min (x i) (y i)
        omega
      have near := gradual _ _ h
      have hu : u ∈ low := mem_funs fun i => List.mem_range.2 (by
        have : x i ≤ y i + b ∧ y i ≤ x i + b := near i
        show x i - y i < b + 1
        omega)
      have hv : v ∈ low := mem_funs fun i => List.mem_range.2 (by
        have : x i ≤ y i + b ∧ y i ≤ x i + b := near i
        show y i - x i < b + 1
        omega)
      rw [hx, hy] at h ⊢
      obtain ⟨c, m, p⟩ := (part (q, r, u, v)).choose_spec.2 e h
      exact ⟨c, List.mem_bind.2 ⟨_, key q r u v hu hv, m⟩, p⟩
    · intro ⟨c, m, p⟩
      obtain ⟨k, _, m⟩ := List.mem_bind.1 m
      exact (part k).choose_spec.1 c m s t p

/-- The same for boxes of solids, where every move can be reversed. Then with every card the deck
has the card for the way back. -/
theorem fair_cards_exactly [Listed Q] (law : Q × Stock d → Q × Stock d → Prop) :
    (∃ deck : List (Card Q d), (∀ c, c ∈ deck → c.back ∈ deck) ∧
      ∀ s t, law s t ↔ ∃ c, c ∈ deck ∧ c.Plays s t) ↔
      (∀ s t, law s t → law t s) ∧ Careless law ∧ ∃ b, Gradual b law := by
  constructor
  · intro ⟨deck, sym, h⟩
    refine ⟨fun s t l => ?_, (cards_exactly law).1 ⟨deck, h⟩⟩
    obtain ⟨c, m, p⟩ := (h s t).1 l
    exact (h t s).2 ⟨_, sym c m, c.back_plays p⟩
  · intro ⟨sym, rest⟩
    obtain ⟨deck, h⟩ := (cards_exactly law).2 rest
    refine ⟨deck ++ deck.map Card.back, ?_, ?_⟩
    · intro c m
      rcases List.mem_append.1 m with m | m
      · exact List.mem_append_right _ (List.mem_map.2 ⟨c, m, rfl⟩)
      · obtain ⟨c', m', rfl⟩ := List.mem_map.1 m
        exact List.mem_append_left _ m'
    · intro s t
      constructor
      · intro l
        obtain ⟨c, m, p⟩ := (h s t).1 l
        exact ⟨c, List.mem_append_left _ m, p⟩
      · intro ⟨c, m, p⟩
        rcases List.mem_append.1 m with m | m
        · exact (h s t).2 ⟨c, m, p⟩
        · obtain ⟨c', m', rfl⟩ := List.mem_map.1 m
          exact sym _ _ ((h t s).2 ⟨c', m', c'.back.back_plays p⟩)

/-! ### What bins add -/

/-- A box with bins. Each bin holds at most the numbers that `room` allows. The player sees the
inside. -/
def bins (deck : List (Card Q d)) (room : Nat → Prop) (look : Q → P) : Mech P where
  State := {s : Q × Stock d // ∀ i, room (s.2 i)}
  step s t := ∃ c, c ∈ deck ∧ c.Plays s.1 t.1
  look s := look s.1.1

/-- The color wheel. It has three colors and one bin. Each piece that goes into the bin turns the
wheel one color on, and each piece that is taken out turns it one color back. -/
def wheelDeck : List (Card (Fin 3) 1) :=
  [⟨0, fun _ => 0, fun _ => 1, 1⟩, ⟨1, fun _ => 0, fun _ => 1, 2⟩, ⟨2, fun _ => 0, fun _ => 1, 0⟩,
   ⟨1, fun _ => 1, fun _ => 0, 0⟩, ⟨2, fun _ => 1, fun _ => 0, 1⟩, ⟨0, fun _ => 1, fun _ => 0, 2⟩]

def wheel (room : Nat → Prop) : Mech (Fin 3) := bins wheelDeck room id

theorem wheel_step {room : Nat → Prop} {s t : (wheel room).State} (h : (wheel room).step s t) :
    (t.1.1 = s.1.1 + 1 ∧ t.1.2 0 = s.1.2 0 + 1) ∨ (t.1.1 = s.1.1 + 2 ∧ s.1.2 0 = t.1.2 0 + 1) := by
  obtain ⟨c, m, a, b, e, x, y⟩ := h
  have x := congrFun x 0
  have y := congrFun y 0
  simp only [add] at x y
  simp only [wheelDeck, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m <;> subst m <;> rw [a, b] <;> simp only at x y
  · exact .inl ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩

theorem wheel_take {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    (s : (wheel room).State) (n : Nat) (e : s.1.2 0 = n + 1) :
    ∃ t : (wheel room).State, (wheel room).step s t ∧ t.1.1 = s.1.1 + 2 ∧ t.1.2 0 = n := by
  refine ⟨⟨(s.1.1 + 2, fun _ => n), fun _ => down n (e ▸ s.2 0)⟩, ?_, rfl, rfl⟩
  refine ⟨⟨s.1.1, fun _ => 1, fun _ => 0, s.1.1 + 2⟩, ?_, rfl, rfl, fun _ => n, ?_, ?_⟩
  · generalize s.1.1 = q
    revert q
    intro q
    match q with
    | 0 => simp [wheelDeck]
    | 1 => simp [wheelDeck]
    | 2 => simp [wheelDeck]
  · funext i
    have : i = 0 := by omega
    rw [this, e]
    exact Nat.add_comm _ _
  · funext i
    exact (Nat.zero_add _).symm

theorem turned : ∀ q : Fin 3, q + 1 ≠ q ∧ q + 2 ≠ q ∧ q + 1 ≠ q + 2 := by decide

/-- A play with one change is a single step, as every step turns the wheel. -/
theorem wheel_one {room : Nat → Prop} {s t : (wheel room).State} {k : Nat}
    (h : (wheel room).Play s k t) : (k = 0 → t = s) ∧ (k = 1 → (wheel room).step s t) := by
  have ne : ∀ {s t : (wheel room).State}, (wheel room).step s t →
      (wheel room).look t ≠ (wheel room).look s := by
    intro s t h e
    have e : t.1.1 = s.1.1 := e
    rcases wheel_step h with ⟨a, _⟩ | ⟨a, _⟩
    · exact (turned s.1.1).1 (a.symm.trans e)
    · exact (turned s.1.1).2.1 (a.symm.trans e)
  induction h with
  | stay => exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | still _ m e => exact absurd e (ne m)
  | turn _ m _ ih =>
    refine ⟨fun h => (nomatch h), fun h => ?_⟩
    rw [ih.1 (Nat.succ.inj h)] at m
    exact m

theorem wheel_count {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    {rel : (wheel room).State → (wheel room).State → Prop}
    (h : Match (wheel room) (wheel room) rel) :
    ∀ n (s t : (wheel room).State), rel s t → s.1.2 0 = n → t.1.2 0 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s t r e
    cases e' : t.1.2 0 with
    | zero => exact Nat.le_refl _
    | succ m =>
      exfalso
      obtain ⟨u, p, a, _⟩ := wheel_take down t m e'
      obtain ⟨k, p, o⟩ := Mech.Play.one p
      have one : k = 1 := o.elim (fun o => absurd (a.symm.trans o.2) (turned _).2.1) And.left
      obtain ⟨v, q, r'⟩ := h.back r p
      have see : t.1.1 = s.1.1 := h.look r
      have see' : u.1.1 = v.1.1 := h.look r'
      rcases wheel_step ((wheel_one q).2 one) with ⟨b, _⟩ | ⟨_, b⟩
      · rw [← see', a, see] at b
        exact (turned _).2.2 b.symm
      · omega
  | succ n ih =>
    intro s t r e
    cases e' : t.1.2 0 with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨u, p, a, c⟩ := wheel_take down t m e'
      obtain ⟨k, p, o⟩ := Mech.Play.one p
      have one : k = 1 := o.elim (fun o => absurd (a.symm.trans o.2) (turned _).2.1) And.left
      obtain ⟨v, q, r'⟩ := h.back r p
      have see : t.1.1 = s.1.1 := h.look r
      have see' : u.1.1 = v.1.1 := h.look r'
      rcases wheel_step ((wheel_one q).2 one) with ⟨b, _⟩ | ⟨_, b⟩
      · rw [← see', a, see] at b
        exact absurd b.symm (turned _).2.2
      · have := ih v u r' (by omega)
        omega

/-- Different arrangements of the color wheel can always be told apart by playing on. -/
theorem wheel_twins {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    {s t : (wheel room).State} (h : Twins (wheel room) s t) :
    s.1.1 = t.1.1 ∧ s.1.2 0 = t.1.2 0 := by
  obtain ⟨rel, h, r⟩ := h
  have a := wheel_count down h _ s t r rfl
  have b := wheel_count down h.symm _ t s r rfl
  exact ⟨(h.look r).symm, by omega⟩

theorem back_step {s t : Q × Stock d} {deck : List (Card Q d)}
    (sym : ∀ c, c ∈ deck → c.back ∈ deck) (h : ∃ c, c ∈ deck ∧ c.Plays s t) :
    ∃ c, c ∈ deck ∧ c.Plays t s :=
  let ⟨c, m, p⟩ := h
  ⟨_, sym c m, c.back_plays p⟩

/-- **One bin without a limit is more than any finite mechanism,** and no latch is needed. Every
step of the color wheel can be reversed, and only three colors are seen. -/
theorem bin_not_small : (wheel fun _ => True).Fair ∧ ¬ (wheel fun _ => True).Small := by
  refine ⟨fun a b h => back_step ?_ h, fun small => ?_⟩
  · intro c m
    simp only [wheelDeck, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m | m | m | m <;> subst m <;> simp [Card.back]
  · obtain ⟨i, j, lt, h⟩ := small.twins fun n => ⟨(0, fun _ => n), fun _ => trivial⟩
    have := (wheel_twins (fun _ h => h) h).2
    exact absurd this (Nat.ne_of_lt lt)

/-- Arrangements that can be told apart need different places in every mechanism that plays alike. -/
theorem needs {M F : Mech P} (fin : Listed F.State) (alike : Alike M F) (f : Nat → M.State) (k : Nat)
    (apart : ∀ i j, i < j → j < k → ¬ Twins M (f i) (f j)) : k ≤ size F.State := by
  obtain ⟨rel, h, l, _⟩ := alike
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨i, j, ij, le, e⟩ := two_share fin.all (fun i => (l (f i)).choose) fun _ _ => fin.complete _
  refine apart i j ij (Nat.lt_of_le_of_lt le lt) ⟨_, h.trans h.symm, (l (f i)).choose,
    (l (f i)).choose_spec, ?_⟩
  have e : (l (f i)).choose = (l (f j)).choose := e
  rw [e]
  exact (l (f j)).choose_spec

/-- **Bins with a limit.** If every one of the `d` bins holds at most `c` pieces, the box has
`(c + 1) ^ d` arrangements for each place of the inside. So it is finite. -/
theorem bounded_bins [Listed Q] (deck : List (Card Q d)) (c : Nat) (look : Q → P) :
    ∃ l : Listed (bins deck (· ≤ c) look).State, @size _ l = size Q * (c + 1) ^ d := by
  let fit : {x // x ∈ funs (List.range (c + 1)) d} → Q → (bins deck (· ≤ c) look).State :=
    fun x q => ⟨(q, x.1), fun i => Nat.le_of_lt_succ (List.mem_range.1 (of_mem_funs x.2 i))⟩
  refine ⟨⟨Listed.all.bind fun q => (funs (List.range (c + 1)) d).attach.map fun x => fit x q, ?_⟩,
    ?_⟩
  · intro ⟨⟨q, x⟩, h⟩
    have m : x ∈ funs (List.range (c + 1)) d :=
      mem_funs fun i => List.mem_range.2 (Nat.lt_succ_of_le (h i))
    exact List.mem_bind.2 ⟨q, Listed.complete q, List.mem_map.2 ⟨⟨x, m⟩, List.mem_attach _ _, rfl⟩⟩
  · show (List.bind _ _).length = _
    have : ∀ l : List Q, (l.bind fun q => (funs (List.range (c + 1)) d).attach.map fun x =>
        fit x q).length = l.length * (c + 1) ^ d := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, List.length_attach,
          length_funs, List.length_range, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact this _

/-- **All of them can matter.** The color wheel whose bin holds at most `c` pieces has `3 (c + 1)`
arrangements, and every finite mechanism that plays like it has at least as many. -/
theorem bounded_needs (c : Nat) (F : Mech (Fin 3)) (fin : Listed F.State)
    (alike : Alike (wheel (· ≤ c)) F) : 3 * (c + 1) ≤ size F.State := by
  have low : ∀ i, min (i / 3) c ≤ c := fun i => Nat.min_le_right _ _
  refine needs fin alike (fun i => ⟨(⟨i % 3, Nat.mod_lt _ (by omega)⟩, fun _ => min (i / 3) c),
    fun _ => low i⟩) _ ?_
  intro i j ij jk h
  obtain ⟨a, b⟩ := wheel_twins (fun n (h : n + 1 ≤ c) => Nat.le_of_succ_le h) h
  have a : i % 3 = j % 3 := congrArg Fin.val a
  have b : min (i / 3) c = min (j / 3) c := b
  omega

/-- A box with the same cards whose counts may go below zero, as for a string wound around a post.
Then a card never lacks pieces. -/
def debt (deck : List (Card Q d)) (look : Q → P) : Mech P where
  State := Q × (Fin d → Int)
  step s t := ∃ c, c ∈ deck ∧ s.1 = c.start ∧ t.1 = c.finish ∧
    ∀ i, t.2 i = s.2 i - c.take i + c.give i
  look s := look s.1

/-- **A count matters only because it can run out.** With the same cards and counts that may go
below zero, the box plays like its inside alone. So it is finite. -/
theorem debt_small [fin : Listed Q] (deck : List (Card Q d)) (look : Q → P) :
    (debt deck look).Small := by
  let F : Mech P := ⟨Q, fun q r => ∃ c, c ∈ deck ∧ q = c.start ∧ r = c.finish, look⟩
  refine ⟨F, ⟨fin⟩, fun s q => s.1 = q, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩,
    fun q => ⟨(q, fun _ => 0), rfl⟩⟩
  · intro s t r
    rw [← r]; rfl
  · intro s t s' r ⟨c, m, a, b, _⟩
    subst r
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := F) (a := s.1) (b := s'.1) ⟨c, m, a, b⟩
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · intro s t t' r ⟨c, m, a, b⟩
    subst r
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := debt deck look) (a := s)
      (b := (t', fun i => s.2 i - c.take i + c.give i)) ⟨c, m, a, b, fun _ => rfl⟩
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩

end OutsideSupply

#print axioms OutsideSupply.cards_exactly
#print axioms OutsideSupply.fair_cards_exactly
#print axioms OutsideSupply.bin_not_small
#print axioms OutsideSupply.bounded_bins
#print axioms OutsideSupply.bounded_needs
#print axioms OutsideSupply.debt_small
