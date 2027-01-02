-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
namespace Trains
open Motion

variable {P H S : Type} {m : Nat}

/-! ### Tracks and trains -/

/-- A track. A member of `H` is a piece of track together with the heading in which a car stands on
it. `next a b` says that a car on `a` can roll on to `b`. `spot` forgets the heading. Two cars
never share a spot. Where each piece is only used in one heading, `H` and `S` are the same. -/
structure Track (H S : Type) where
  next : H → H → Prop
  spot : H → S

/-- A train of `m + 1` cars. Car 0 is the engine. Every car stands right behind the one ahead, and
no two cars share a spot. -/
structure Train (T : Track H S) (m : Nat) where
  car : Fin (m + 1) → H
  joined : ∀ i : Fin m, T.next (car i.succ) (car i.castSucc)
  apart : ∀ i j, T.spot (car i) = T.spot (car j) → i = j

theorem Train.ext {T : Track H S} : ∀ {s t : Train T m}, (∀ i, s.car i = t.car i) → s = t
  | ⟨a, _, _⟩, ⟨b, _, _⟩, h => by
    have e : a = b := funext h
    subst e
    rfl

/-- The engine rolls on to a free spot and every car takes the place of the one ahead. -/
def Ahead {T : Track H S} (s t : Train T m) : Prop :=
  T.next (s.car 0) (t.car 0) ∧ T.spot (t.car 0) ≠ T.spot (s.car (Fin.last m)) ∧
    ∀ i : Fin m, t.car i.succ = s.car i.castSucc

/-- The train drives forward only. -/
def forward (T : Track H S) (m : Nat) (look : Train T m → P) : Mech P := ⟨Train T m, Ahead, look⟩

/-- The train drives forward and backs up. -/
def shunt (T : Track H S) (m : Nat) (look : Train T m → P) : Mech P :=
  ⟨Train T m, fun s t => Ahead s t ∨ Ahead t s, look⟩

/-- What the engine shows. -/
def engine {T : Track H S} (read : H → P) (s : Train T m) : P := read (s.car 0)

/-! ### A train on a finite track adds nothing -/

/-- All rows of length `n`. -/
def rows {α : Type} (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => l.bind fun a => (rows l n).map fun f i => if h : i.val = 0 then a else
      f ⟨i.val - 1, by omega⟩

theorem mem_rows {α : Type} {l : List α} : ∀ {n : Nat} (f : Fin n → α), (∀ i, f i ∈ l) →
    f ∈ rows l n
  | 0, f, _ => by
    have e : f = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_singleton.2 rfl
  | n + 1, f, h => by
    refine List.mem_bind.2 ⟨f 0, h 0, List.mem_map.2 ⟨fun i => f i.succ,
      mem_rows _ fun i => h _, ?_⟩⟩
    funext i
    by_cases z : i.val = 0
    · have e : i = 0 := Fin.ext z
      simp [e]
    · simp only [z, dite_false]
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

theorem rows_length {α : Type} (l : List α) : ∀ n, (rows l n).length = l.length ^ n
  | 0 => by simp [rows]
  | n + 1 => by
    have all : ∀ k : List α, (k.bind fun a => (rows l n).map fun f (i : Fin (n + 1)) =>
        if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩).length =
          k.length * (rows l n).length := by
      intro k
      induction k with
      | nil => simp
      | cons a k ih =>
        rw [List.bind_cons, List.length_append, List.length_map, ih, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
    rw [rows, all, rows_length l n, Nat.pow_succ, Nat.mul_comm]

open Classical in
noncomputable def trains [Listed H] (T : Track H S) (m : Nat) : Listed (Train T m) where
  all := (rows Listed.all (m + 1)).filterMap fun c =>
    if h : (∀ i : Fin m, T.next (c i.succ) (c i.castSucc)) ∧
      ∀ i j, T.spot (c i) = T.spot (c j) → i = j then some ⟨c, h.1, h.2⟩ else none
  complete := fun s => List.mem_filterMap.2 ⟨s.car, mem_rows _ fun _ => Listed.complete _, by
    rw [dif_pos ⟨s.joined, s.apart⟩]⟩

theorem forward_small [Listed H] (T : Track H S) (look : Train T m → P) :
    (forward T m look).Small := ⟨_, ⟨trains T m⟩, .refl _⟩

theorem shunt_small [Listed H] (T : Track H S) (look : Train T m → P) :
    (shunt T m look).Small := ⟨_, ⟨trains T m⟩, .refl _⟩

theorem shunt_fair (T : Track H S) (look : Train T m → P) : (shunt T m look).Fair :=
  fun _ _ h => h.symm

/-! ### Tracks with a clock: cars never touch -/

/-- A clock of `L` hours advances by one with each piece of track. -/
structure Clock (T : Track H S) (L : Nat) where
  hour : S → Nat
  small : ∀ a, hour (T.spot a) < L
  tick : ∀ {a b}, T.next a b → hour (T.spot b) = hour (T.spot a) + 1 ∨
    (hour (T.spot a) + 1 = L ∧ hour (T.spot b) = 0)

theorem Clock.behind {T : Track H S} {L : Nat} (C : Clock T L) {c : Fin (m + 1) → H}
    (joined : ∀ i : Fin m, T.next (c i.succ) (c i.castSucc)) (small : m < L) :
    ∀ (i : Nat) (h : i < m + 1), C.hour (T.spot (c 0)) = C.hour (T.spot (c ⟨i, h⟩)) + i ∨
      C.hour (T.spot (c 0)) + L = C.hour (T.spot (c ⟨i, h⟩)) + i
  | 0, _ => .inl rfl
  | i + 1, h => by
    have ih := C.behind joined small i (by omega)
    have n := C.tick (joined ⟨i, by omega⟩)
    have z := C.small (c 0)
    simp only [Fin.succ_mk, Fin.castSucc_mk] at n
    omega

/-- On a track with a clock of more hours than the train has cars ahead of the last one, no two
cars share a spot. -/
theorem Clock.apart {T : Track H S} {L : Nat} (C : Clock T L) {c : Fin (m + 1) → H}
    (joined : ∀ i : Fin m, T.next (c i.succ) (c i.castSucc)) (small : m < L) (i j : Fin (m + 1))
    (e : T.spot (c i) = T.spot (c j)) : i = j := by
  have a := C.behind joined small i.val i.isLt
  have b := C.behind joined small j.val j.isLt
  have e : C.hour (T.spot (c ⟨i.val, i.isLt⟩)) = C.hour (T.spot (c ⟨j.val, j.isLt⟩)) :=
    congrArg C.hour e
  have := C.small (c 0)
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  omega

/-- The train with a new engine place in front. -/
def front (c : Fin (m + 1) → H) (h : H) (i : Fin (m + 1)) : H :=
  if _ : i.val = 0 then h else c ⟨i.val - 1, by omega⟩

theorem front_succ (c : Fin (m + 1) → H) (h : H) (i : Fin m) :
    front c h i.succ = c i.castSucc := by
  simp only [front, Fin.val_succ, Nat.succ_ne_zero, dite_false]
  rfl

theorem front_joined {T : Track H S} (s : Train T m) {h : H} (n : T.next (s.car 0) h)
    (i : Fin m) : T.next (front s.car h i.succ) (front s.car h i.castSucc) := by
  rw [front_succ]
  by_cases z : i.val = 0
  · have e : i.castSucc = 0 := Fin.ext z
    rw [e]
    exact n
  · have := i.isLt
    have j := s.joined ⟨i.val - 1, by omega⟩
    have a : (⟨i.val - 1, by omega⟩ : Fin m).succ = i.castSucc := Fin.ext (by
      simp only [Fin.succ_mk, Fin.coe_castSucc]; omega)
    have b : front s.car h i.castSucc = s.car (⟨i.val - 1, by omega⟩ : Fin m).castSucc := by
      simp only [front, Fin.coe_castSucc, z, dite_false]
      rfl
    rw [b]
    rw [a] at j
    exact j

theorem Clock.ahead {T : Track H S} {L : Nat} (C : Clock T L) (small : m < L) (s : Train T m)
    {h : H} (n : T.next (s.car 0) h) (free : T.spot h ≠ T.spot (s.car (Fin.last m))) :
    ∃ t : Train T m, Ahead s t ∧ t.car 0 = h :=
  ⟨⟨front s.car h, front_joined s n, C.apart (front_joined s n) small⟩,
    ⟨n, free, front_succ s.car h⟩, rfl⟩

/-! ### The station track plays every finite puzzle -/

/-- Every position of the puzzle has a station, a straight track of `m + 2` pieces. From the end of
a station the switches lead to the start of each station that the puzzle can move to. -/
def stations (Z : Puzzle P) (m : Nat) : Track (P × Fin (m + 2)) (P × Fin (m + 2)) where
  next a b := (b.1 = a.1 ∧ b.2.val = a.2.val + 1) ∨
    (a.2.val = m + 1 ∧ b.2.val = 0 ∧ Z.move a.1 b.1)
  spot := id

def stationClock (Z : Puzzle P) (m : Nat) : Clock (stations Z m) (m + 2) where
  hour a := a.2.val
  small a := a.2.isLt
  tick h := h.elim (fun h => .inl h.2) fun h => .inr ⟨congrArg (· + 1) h.1, h.2.1⟩

/-- The same puzzle with every move made reversible. -/
def both (Z : Puzzle P) : Puzzle P := ⟨fun p q => Z.move p q ∨ Z.move q p,
  fun p h => h.elim (Z.changes p) (Z.changes p)⟩

/-- The name of the station where the engine stands. -/
def station (a : P × Fin (m + 2)) : P := a.1

section stations

variable {Z : Puzzle P}

/-- The whole train stands in the station `p`. -/
def parked (Z : Puzzle P) (m : Nat) (p : P) : Train (stations Z m) m :=
  have j : ∀ i : Fin m, (stations Z m).next (p, ⟨m + 1 - i.succ.val, by omega⟩)
      (p, ⟨m + 1 - i.castSucc.val, by omega⟩) := fun i => .inl ⟨rfl, by
    have := i.isLt
    simp only [Fin.val_succ, Fin.coe_castSucc]
    omega⟩
  ⟨fun i => (p, ⟨m + 1 - i.val, by omega⟩), j,
    (stationClock Z m).apart (c := fun i => (p, ⟨m + 1 - i.val, by omega⟩)) j (by omega)⟩

/-- A train whose engine is at the end of a station fills the station. -/
theorem is_parked (s : Train (stations Z m) m) (e : (s.car 0).2.val = m + 1) :
    s = parked Z m (s.car 0).1 := by
  have all : ∀ (i : Nat) (h : i < m + 1), (s.car ⟨i, h⟩).1 = (s.car 0).1 ∧
      (s.car ⟨i, h⟩).2.val = m + 1 - i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl, e⟩
    | succ i ih =>
      intro h
      obtain ⟨a, b⟩ := ih (by omega)
      rcases s.joined ⟨i, by omega⟩ with n | n
      · simp only [Fin.succ_mk, Fin.castSucc_mk] at n
        exact ⟨n.1.symm.trans a, by omega⟩
      · simp only [Fin.succ_mk, Fin.castSucc_mk] at n
        omega
  refine Train.ext fun i => Prod.ext (all i.val i.isLt).1 (Fin.ext (all i.val i.isLt).2)

theorem roll (s : Train (stations Z m) m) {h : P × Fin (m + 2)}
    (n : (stations Z m).next (s.car 0) h) : ∃ t : Train (stations Z m) m, Ahead s t ∧
      t.car 0 = h := by
  refine (stationClock Z m).ahead (by omega) s n fun e => ?_
  have b := (stationClock Z m).behind s.joined (by omega) m (Nat.lt_succ_self _)
  have e : h = s.car (Fin.last m) := e
  have a : (stationClock Z m).hour ((stations Z m).spot (s.car 0)) = (s.car 0).2.val := rfl
  have c : (stationClock Z m).hour ((stations Z m).spot (s.car ⟨m, Nat.lt_succ_self _⟩)) =
    h.2.val := by rw [e]; rfl
  have := (s.car 0).2.isLt
  rcases n with n | n <;> omega

/-- From everywhere the train can drive to the end of the station where its engine is. -/
theorem park (step : Train (stations Z m) m → Train (stations Z m) m → Prop)
    (ok : ∀ s t, Ahead s t → step s t) : ∀ (d : Nat) (s : Train (stations Z m) m),
      (s.car 0).2.val + d = m + 1 → (Mech.mk _ step (engine station)).Play s 0
        (parked Z m (engine station s))
  | 0, s, e => by
    have q := is_parked s e
    have r : parked Z m (engine station s) = s := q.symm
    rw [r]
    exact .stay
  | d + 1, s, e => by
    obtain ⟨t, a, b⟩ := roll s (h := ((s.car 0).1, ⟨(s.car 0).2.val + 1, by omega⟩))
      (.inl ⟨rfl, rfl⟩)
    have same : engine station t = engine station s := by
      show (t.car 0).1 = (s.car 0).1
      rw [b]
    have p := park step ok d t (by rw [b]; simp only; omega)
    rw [same] at p
    have q := (Mech.Play.still (M := Mech.mk _ step (engine station)) .stay (ok _ _ a) same).trans p
    rwa [Nat.zero_add] at q

theorem park' (step : Train (stations Z m) m → Train (stations Z m) m → Prop)
    (ok : ∀ s t, Ahead s t → step s t) (s : Train (stations Z m) m) :
      (Mech.mk _ step (engine station)).Play s 0 (parked Z m (engine station s)) :=
  park step ok (m + 1 - (s.car 0).2.val) s (by have := (s.car 0).2.isLt; omega)

/-- From one full station to the next. -/
theorem travel (step : Train (stations Z m) m → Train (stations Z m) m → Prop)
    (ok : ∀ s t, Ahead s t → step s t) {p q : P} (h : Z.move p q) :
      (Mech.mk _ step (engine station)).Play (parked Z m p) 1 (parked Z m q) := by
  obtain ⟨t, a, b⟩ := roll (parked Z m p) (h := (q, 0)) (.inr ⟨rfl, rfl, h⟩)
  have e : engine station t = q := by
    show (t.car 0).1 = q
    rw [b]
  have r := park' step ok t
  rw [e] at r
  refine (Mech.Play.turn (M := Mech.mk _ step (engine station)) .stay (ok _ _ a) ?_).trans r
  show engine station t ≠ p
  rw [e]
  intro x
  rw [x] at h
  exact Z.changes _ h

theorem ahead_reads {s t : Train (stations Z m) m} (h : Ahead s t) :
    engine station t = engine station s ∨ Z.move (engine station s) (engine station t) :=
  h.1.elim (fun h => .inl h.1) fun h => .inr h.2.2

/-- What a law of motion has to satisfy so that the station track is the puzzle `Y`. -/
theorem stations_play (Y : Puzzle P)
    (step : Train (stations Z m) m → Train (stations Z m) m → Prop)
    (ok : ∀ s t, Ahead s t → step s t)
    (only : ∀ s t, step s t → engine station t = engine station s ∨
      Y.move (engine station s) (engine station t))
    (go : ∀ p q, Y.move p q →
      (Mech.mk _ step (engine station)).Play (parked Z m p) 1 (parked Z m q)) :
    (Mech.mk _ step (engine station)).Is Y := by
  refine ⟨fun p => ⟨parked Z m p, rfl⟩, fun s k q => ⟨?_, fun r => ?_⟩⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | still _ _ e ih =>
      rw [e]
      exact ih
    | turn _ h e ih => exact .move ih ((only _ _ h).resolve_left e)
  · have : (Mech.mk _ step (engine station)).Play s k (parked Z m q) := by
      induction r with
      | stay => exact park' step ok s
      | move _ h ih => exact ih.trans (go _ _ h)
    exact ⟨_, this, rfl⟩

end stations

/-- **One track, two puzzles.** On the station track of a puzzle, a train of any length that only
drives forward is the puzzle, one-way moves included. The engine shows the position. If the same
train may also back up, it is the same puzzle with every move made reversible. -/
theorem same_track (Z : Puzzle P) (m : Nat) :
    (forward (stations Z m) m (engine station)).Is Z ∧
      (shunt (stations Z m) m (engine station)).Is (both Z) := by
  constructor
  · exact stations_play Z _ (fun _ _ h => h) (fun _ _ h => ahead_reads h)
      fun _ _ h => travel _ (fun _ _ h => h) h
  · refine stations_play (both Z) _ (fun _ _ h => .inl h) (fun s t h => ?_) fun p q h => ?_
    · rcases h with h | h
      · exact (ahead_reads h).imp id .inl
      · exact (ahead_reads h).imp Eq.symm .inr
    · rcases h with h | h
      · exact travel _ (fun _ _ h => .inl h) h
      · exact (travel (Z := Z) (m := m) (fun s t => Ahead s t ∨ Ahead t s)
          (fun _ _ h => .inl h) h).back fun _ _ h => h.symm

def upTo (n : Nat) : List (Fin n) :=
  (List.range n).filterMap fun i => if h : i < n then some ⟨i, h⟩ else none

theorem mem_upTo {n : Nat} (i : Fin n) : i ∈ upTo n :=
  List.mem_filterMap.2 ⟨i.val, List.mem_range.2 i.isLt, by rw [dif_pos i.isLt]⟩

/-- **Which finite puzzles are trains.** For every length of the train, a finite puzzle is a train
that may back up, on some finite track, exactly when each of its moves can be reversed. -/
theorem trains_exactly [Listed P] (Z : Puzzle P) (m : Nat) :
    (∃ (H S : Type) (_ : Nonempty (Listed H)) (T : Track H S) (look : Train T m → P),
      (shunt T m look).Is Z) ↔ ∀ p q, Z.move p q → Z.move q p := by
  constructor
  · rintro ⟨H, S, _, T, look, h⟩ p q pq
    obtain ⟨s, rfl⟩ := h.shows p
    obtain ⟨t, a, rfl⟩ := (h.same s 1 q).2 (by simpa using Puzzle.Route.move .stay pq)
    have r := (h.same t 1 _).1 ⟨s, a.back (shunt_fair T look), rfl⟩
    cases r with
    | move r m =>
      cases r
      exact m
  · intro rev
    refine ⟨P × Fin (m + 2), _, ⟨⟨(Listed.all : List P).bind fun p =>
      (upTo (m + 2)).map fun i => (p, i), fun a => List.mem_bind.2 ⟨a.1,
        Listed.complete _, List.mem_map.2 ⟨a.2, mem_upTo _, rfl⟩⟩⟩⟩, stations Z m, engine station, ?_⟩
    have e : both Z = Z := by
      obtain ⟨move, c⟩ := Z
      simp only [both, Puzzle.mk.injEq]
      funext p q
      exact propext ⟨fun h => h.elim id (rev _ _), .inl⟩
    have h := (same_track Z m).2
    rwa [e] at h

/-! ### Forward only, the cars behind never matter -/

/-- **Forward only, the train forgets.** If the engine never runs into its own cars and every
piece of track can carry the engine, then the train that only drives forward is exactly its
engine driving alone. -/
theorem forward_forgets (T : Track H S) (read : H → P)
    (free : ∀ (s : Train T m) h, T.next (s.car 0) h → ∃ t : Train T m, Ahead s t ∧ t.car 0 = h)
    (fits : ∀ h, ∃ s : Train T m, s.car 0 = h) :
    Alike (forward T m (engine read)) ⟨H, T.next, read⟩ := by
  refine ⟨fun s h => h = s.car 0, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩, fun h => ?_⟩
  · intro s h e
    subst e
    rfl
  · intro s h t e a
    subst e
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := ⟨H, T.next, read⟩) a.1
    refine ⟨k, _, p, rfl, fun e => ?_, fun e => ?_⟩
    · exact (c.resolve_right fun x => x.2 e).1
    · exact (c.resolve_left fun x => e x.2).1
  · intro s h h' e a
    subst e
    obtain ⟨t, b, rfl⟩ := free s h' a
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := forward T m (engine read)) b
    refine ⟨k, t, p, rfl, fun e => ?_, fun e => ?_⟩
    · exact (c.resolve_right fun x => x.2 e).1
    · exact (c.resolve_left fun x => e x.2).1
  · obtain ⟨s, e⟩ := fits h
    exact ⟨s, e.symm⟩

/-! ### When it may back up, the train remembers every step -/

theorem one_step {M : Mech P} (sharp : ∀ a b, M.step a b → M.look b ≠ M.look a) {a c : M.State}
    {k : Nat} (p : M.Play a k c) (one : k = 1) : M.step a c := by
  cases p with
  | stay => omega
  | still _ h e => exact absurd e (sharp _ _ h)
  | turn p h _ =>
    cases p with
    | stay => exact h
    | still _ h e => exact absurd e (sharp _ _ h)
    | turn => omega

/-- **The train is a record of its way.** Suppose that no piece of track can follow the piece that
it leads to, and that the train can always back up. Only the engine is seen. Then no two different
trains play alike. So the places of all hidden cars matter. -/
theorem record (T : Track H S) (oneway : ∀ a b, T.next a b → ¬ T.next b a)
    (back : ∀ s : Train T m, ∃ t : Train T m, Ahead t s) (s t : Train T m) :
    Twins (shunt T m (engine id)) s t ↔ s = t := by
  constructor
  · rintro ⟨rel, h, r⟩
    have sharp : ∀ a b : Train T m, (Ahead a b ∨ Ahead b a) → b.car 0 ≠ a.car 0 := by
      intro a b c e
      rcases c with c | c
      · have c := c.1
        rw [e] at c
        exact oneway _ _ c c
      · have c := c.1
        rw [e] at c
        exact oneway _ _ c c
    have all : ∀ (i : Nat) (hi : i < m + 1) (s t : Train T m), rel s t →
        s.car ⟨i, hi⟩ = t.car ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => exact fun _ s t r => (h.look r).symm
      | succ i ih =>
        intro hi s t r
        obtain ⟨s', a⟩ := back s
        have p : (shunt T m (engine id)).Play s 1 s' := .turn .stay (.inr a) (sharp _ _ (.inr a))
        obtain ⟨t', q, r'⟩ := h.forth r p
        have q := one_step sharp q rfl
        have e : t'.car 0 = s'.car 0 := h.look r'
        have e0 : t.car 0 = s.car 0 := h.look r
        rcases q with q | q
        · have x := q.1
          rw [e, e0] at x
          exact absurd x (oneway _ _ a.1)
        · have x := ih (by omega) s' t' r'
          have y := a.2.2 ⟨i, by omega⟩
          have z := q.2.2 ⟨i, by omega⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at y z
          rw [y, z, x]
    exact Train.ext fun i => all i.val i.isLt s t r
  · rintro rfl
    exact ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩,
      fun r p => ⟨_, r ▸ p, rfl⟩⟩, rfl⟩

/-- Two parallel rings of `m + 3` pieces. From each piece one can go on to both next pieces. -/
def rings (m : Nat) : Track (Fin (m + 3) × Bool) (Fin (m + 3) × Bool) where
  next a b := b.1.val = a.1.val + 1 ∨ (a.1.val + 1 = m + 3 ∧ b.1.val = 0)
  spot := id

def ringClock (m : Nat) : Clock (rings m) (m + 3) where
  hour a := a.1.val
  small a := a.1.isLt
  tick h := h

/-- The train that stands on the first pieces with its cars on the rings `w`. -/
def tape (w : Fin (m + 1) → Bool) : Train (rings m) m :=
  have j : ∀ i : Fin m, (rings m).next (⟨m - i.succ.val, by omega⟩, w i.succ)
      (⟨m - i.castSucc.val, by omega⟩, w i.castSucc) := fun i => .inl (by
    have := i.isLt
    simp only [Fin.val_succ, Fin.coe_castSucc]
    omega)
  ⟨fun i => (⟨m - i.val, by omega⟩, w i), j,
    (ringClock m).apart (c := fun i => (⟨m - i.val, by omega⟩, w i)) j (by omega)⟩

theorem ring_free (s : Train (rings m) m) {h : Fin (m + 3) × Bool}
    (n : (rings m).next (s.car 0) h) : ∃ t : Train (rings m) m, Ahead s t ∧ t.car 0 = h := by
  refine (ringClock m).ahead (by omega) s n fun e => ?_
  have b := (ringClock m).behind s.joined (by omega) m (Nat.lt_succ_self _)
  have e : h = s.car (Fin.last m) := e
  have a : (ringClock m).hour ((rings m).spot (s.car 0)) = (s.car 0).1.val := rfl
  have c : (ringClock m).hour ((rings m).spot (s.car ⟨m, Nat.lt_succ_self _⟩)) = h.1.val := by
    rw [e]; rfl
  have := h.1.isLt
  have := (s.car 0).1.isLt
  rcases n with n | n <;> omega

/-- The train with a new last place behind. -/
def rear (c : Fin (m + 1) → H) (h : H) (i : Fin (m + 1)) : H :=
  if z : i.val < m then c ⟨i.val + 1, by omega⟩ else h

theorem ring_back (s : Train (rings m) m) : ∃ t : Train (rings m) m, Ahead t s := by
  have lt := (s.car (Fin.last m)).1.isLt
  obtain ⟨h, n⟩ : ∃ h, (rings m).next h (s.car (Fin.last m)) := by
    by_cases z : (s.car (Fin.last m)).1.val = 0
    · exact ⟨(⟨m + 2, by omega⟩, true), .inr ⟨rfl, z⟩⟩
    · exact ⟨(⟨(s.car (Fin.last m)).1.val - 1, by omega⟩, true), .inl (by simp only; omega)⟩
  have cast : ∀ i : Fin m, rear s.car h i.castSucc = s.car i.succ := fun i => by
    have := i.isLt
    simp only [rear, Fin.coe_castSucc, this, dite_true]
    rfl
  have j : ∀ i : Fin m, (rings m).next (rear s.car h i.succ) (rear s.car h i.castSucc) := by
    intro i
    rw [cast]
    by_cases z : i.val + 1 < m
    · have y := s.joined ⟨i.val + 1, z⟩
      have e : rear s.car h i.succ = s.car (⟨i.val + 1, z⟩ : Fin m).succ := by
        simp only [rear, Fin.val_succ, z, dite_true]
        rfl
      rw [e]
      exact y
    · have e : rear s.car h i.succ = h := by simp only [rear, Fin.val_succ, z, dite_false]
      have l : i.succ = Fin.last m := Fin.ext (by
        have := i.isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega)
      rw [e, l]
      exact n
  have last : rear s.car h (Fin.last m) = h := by
    simp [rear]
  refine ⟨⟨rear s.car h, j, (ringClock m).apart j (by omega)⟩, ?_, ?_, fun i => (cast i).symm⟩
  · by_cases z : m = 0
    · subst z
      exact n
    · have y := s.joined ⟨0, by omega⟩
      have e : rear s.car h 0 = s.car (⟨0, by omega⟩ : Fin m).succ := by
        have : 0 < m := by omega
        simp only [rear, Fin.val_zero, this, dite_true]
        rfl
      show (rings m).next (rear s.car h 0) _
      rw [e]
      exact y
  · show s.car 0 ≠ rear s.car h (Fin.last m)
    rw [last]
    intro e
    have b := (ringClock m).behind s.joined (by omega) m (Nat.lt_succ_self _)
    have a : (ringClock m).hour ((rings m).spot (s.car 0)) = h.1.val := by rw [e]; rfl
    have c : (ringClock m).hour ((rings m).spot (s.car ⟨m, Nat.lt_succ_self _⟩)) =
      (s.car (Fin.last m)).1.val := rfl
    have := h.1.isLt
    rcases n with n | n <;> omega

theorem ring_oneway (a b : Fin (m + 3) × Bool) (h : (rings m).next a b) :
    ¬ (rings m).next b a := by
  intro h'
  rcases h with h | h <;> rcases h' with h' | h' <;> omega

/-- More rows of bits don't fit into fewer places. -/
theorem bits_fit {n a : Nat} (f : (Fin n → Bool) → (Fin a → Bool))
    (inj : ∀ v w, f v = f w → v = w) : n ≤ a := by
  apply Nat.le_of_not_lt
  intro lt
  have two : ∀ b : Bool, b ∈ [true, false] := fun b => by cases b <;> simp
  obtain ⟨i, j, ij, le, e⟩ := two_share (rows [true, false] a)
    (fun i => f fun k => i.testBit k.val) fun _ _ => mem_rows _ fun _ => two _
  rw [rows_length] at le
  have le : j ≤ 2 ^ a := le
  have big : 2 ^ a < 2 ^ n := Nat.pow_lt_pow_of_lt (by omega) lt
  have same := congrFun (inj _ _ e)
  have : i = j := Nat.eq_of_testBit_eq fun k => by
    by_cases h : k < n
    · exact same ⟨k, h⟩
    · have up : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  omega

/-- **One train holds a bit in every car.** A train of `m + 1` cars runs on two parallel rings, and
only the engine is seen. If it may back up, then every mechanism of `a` parts with two places each
that plays alike has at least `m + 1` parts. If it only drives forward, the same train plays like
the engine alone. -/
theorem bit_in_every_car (m : Nat) :
    (∀ (a : Nat) (F : Mech (Fin (m + 3) × Bool)) (f : (Fin a → Bool) → F.State),
      (∀ x, ∃ w, f w = x) → Alike (shunt (rings m) m (engine id)) F → m + 1 ≤ a) ∧
    Alike (forward (rings m) m (engine id)) ⟨_, (rings m).next, id⟩ := by
  constructor
  · intro a F f onto ⟨rel, h, l, _⟩
    have pick : ∀ w : Fin (m + 1) → Bool, ∃ v, rel (tape w) (f v) := fun w => by
      obtain ⟨x, r⟩ := l (tape w)
      obtain ⟨v, e⟩ := onto x
      exact ⟨v, e ▸ r⟩
    refine bits_fit (fun w => (pick w).choose) fun v w e => ?_
    have e : (pick v).choose = (pick w).choose := e
    have a := (pick v).choose_spec
    rw [e] at a
    have t := (record (rings m) ring_oneway ring_back _ _).1
      ⟨_, h.trans h.symm, _, a, (pick w).choose_spec⟩
    funext i
    have := congrArg (fun s : Train (rings m) m => (s.car i).2) t
    exact this
  · refine forward_forgets _ _ (fun s h => ring_free s) fun h => ?_
    -- drive a train around until the engine stands on `h`
    have all : ∀ n (lt : n < m + 3) b, ∃ s : Train (rings m) m, s.car 0 = (⟨n, lt⟩, b) := by
      intro n
      induction n with
      | zero =>
        intro lt b
        obtain ⟨s, _, e⟩ := ring_free (tape (m := m) fun _ => true) (h := (⟨m + 1, by omega⟩, b))
          (.inl rfl)
        obtain ⟨s, _, e⟩ := ring_free s (h := (⟨m + 2, by omega⟩, b)) (.inl (by rw [e]))
        obtain ⟨s, _, e⟩ := ring_free s (h := (⟨0, lt⟩, b)) (.inr (by rw [e]; exact ⟨rfl, rfl⟩))
        exact ⟨s, e⟩
      | succ n ih =>
        intro lt b
        obtain ⟨s, e⟩ := ih (by omega) b
        obtain ⟨t, _, e⟩ := ring_free s (h := (⟨n + 1, lt⟩, b)) (.inl (by rw [e]))
        exact ⟨t, e⟩
    exact all h.1.val h.1.isLt h.2

end Trains
#print axioms Trains.trains_exactly
#print axioms Trains.same_track
#print axioms Trains.record
#print axioms Trains.bit_in_every_car
