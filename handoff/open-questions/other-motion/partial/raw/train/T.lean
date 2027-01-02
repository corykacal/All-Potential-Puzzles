-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
/-!
Trains: a row of joined blocks on a track.

Prepend `Motion.lean`.

A train of `m + 1` cars stands on a track. The engine rolls on to a free piece of track and every
car takes the place of the car ahead. Backing up is the same in reverse. No two cars share a place.
Toy trains, captive chains of blocks and the snake in a maze move like this. So a train knows the
last `m` steps of its way. This file says what that is worth.

What is proved:

* `same_track`. Every puzzle has a track on which a train of any given length is this puzzle, with
  its one-way moves, as long as it only drives forward. The engine shows the position. If the same
  train may also back up, the same track is the puzzle with every move made reversible. So
  "forward only" does the work of the one latch in `OneLatch.lean`.
* `trains_exactly`. A finite puzzle is a train that may back up, on some finite track, exactly when
  each of its moves can be reversed. The length of the train does not matter.
* `forward_small`, `shunt_small` and `shunt_fair`. On a finite track a train has finitely many
  states, whatever is shown of it. If it may back up, every step can be taken back.
* `forward_forgets`. If the train only drives forward and never runs into itself, the cars behind
  never matter. It plays like the engine alone.
* `record`. If it can always back up, and the links of the track are driven in one direction only,
  all cars matter. Two trains play alike only if they stand on the same places, although only the
  engine is seen. Backing up shows the way again in reverse, like a tape.
* `bit_in_every_car`. On two parallel rings with switches a train of `m + 1` cars plays like the
  engine alone when it drives forward only. When it may back up, every mechanism of parts with two
  places that plays alike has at least `m + 1` parts.
* `turns_iff`. On a track without loops a train can turn around exactly when it can bring one of
  its ends to a junction with three arms, each long enough for all cars but the one on the junction.

Words. `H` is the set of pieces of track, each with the heading in which a car stands on it. `spot`
forgets the heading. In the last theorem the track is a set of places with links between them, and
"without loops" means that whoever leaves a place and never turns sharply does not come back to it.

What was known. Demaine, Eppstein and others, Reconfiguring undirected paths (2019,
https://arxiv.org/abs/1905.00518), treat a train as a path that slides in a graph. To decide
whether it gets from one place to another is hard in general (PSPACE-complete), and easy on tracks
without loops. They do not distinguish the two ends of the path. Gupta, Sa'ar and Zehavi (2019,
https://arxiv.org/abs/1903.02445) treat a snake that only moves forward. A targeted search found no
earlier statement of `turns_iff` or `same_track`. That is not a proof that none exists.

What is not covered. Each step moves every car by a whole piece of track, so a car half way between
two pieces is not treated, and no piece of track has a length of its own. A train can't roll into
the place that its last car is just leaving. Switches are set by the engine and never stand
against a train that backs up. Cars can't be uncoupled. Lines may have to cross on bridges. That
the train only drives forward is a house rule here, and a ratchet has to do it in a real toy. In
`turns_iff` every two links at a junction are joined smoothly, unlike in a common switch.
-/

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
        Listed.complete _, List.mem_map.2 ⟨a.2, mem_upTo _, rfl⟩⟩⟩⟩,
      stations Z m, engine station, ?_⟩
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

/-! ### Turning around on a track without loops -/

namespace Turn

variable {V : Type} {J : V → V → Prop} {n k m : Nat} {x a b c u v w : V}

/-- A way along `n` links without a sharp turn. It starts at `x` toward `a` and ends with the link
from `u` to `v`. -/
inductive Way (J : V → V → Prop) (x a : V) : Nat → V → V → Prop
  | one : J x a → Way J x a 1 x a
  | more {n u v w} : Way J x a n u v → J v w → w ≠ u → Way J x a (n + 1) v w

/-- Places joined by links, and no loop: whoever leaves a place and never turns sharply does not
come back to it. Every pair of links at a place may be joined smoothly. -/
structure Tree (J : V → V → Prop) : Prop where
  symm : ∀ {a b}, J a b → J b a
  noloop : ∀ {n x a u v}, Way J x a n u v → v ≠ x

/-- There is a way of `m` links that starts at `x` toward `a`. -/
def Arm (J : V → V → Prop) (m : Nat) (x a : V) : Prop := ∃ u v, Way J x a m u v

/-- A junction with three arms, each of at least `m` links. -/
def Junction (J : V → V → Prop) (m : Nat) (x : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Arm J m x a ∧ Arm J m x b ∧ Arm J m x c

theorem Way.trans (p : Way J x a n u v) {y z : V} (q : Way J v c k y z) (e : c ≠ u) :
    Way J x a (n + k) y z := by
  induction q with
  | one j => exact .more p j e
  | more _ j e ih => exact .more ih j e

theorem Way.start (p : Way J x a n u v) : J x a := by
  induction p with
  | one j => exact j
  | more _ _ _ ih => exact ih

theorem Way.back (T : Tree J) (p : Way J x a n u v) : Way J v u n a x := by
  induction p with
  | one j => exact .one (T.symm j)
  | more _ j e ih =>
    have q := (Way.one (T.symm j)).trans ih e.symm
    rwa [Nat.add_comm] at q

theorem Way.pos (p : Way J x a n u v) : 1 ≤ n := by cases p <;> omega

theorem Way.cut (p : Way J x a n u v) (one : 1 ≤ k) (le : k ≤ n) : Arm J k x a := by
  induction p with
  | one j =>
    have e : k = 1 := by omega
    subst e
    exact ⟨_, _, .one j⟩
  | @more n u v w p j e ih =>
    by_cases h : k ≤ n
    · exact ih h
    · have e' : k = n + 1 := by omega
      subst e'
      exact ⟨_, _, .more p j e⟩

theorem Way.last_same (T : Tree J) {b u' : V} (p : Way J x a n u v) (q : Way J x b k u' v) :
    u = u' := by
  apply Classical.byContradiction
  intro e
  exact T.noloop (p.trans (q.back T) fun h => e h.symm) rfl

theorem Way.first_same (T : Tree J) {b u' : V} (p : Way J x a n u v) (q : Way J x b k u' v) :
    a = b := (p.back T).last_same T (q.back T)

/-- Whoever steps on to a next place other than `x` stays on the same side of `x`. -/
theorem Way.side (p : Way J x a n u v) (j : J v w) (e : w ≠ x) : ∃ n u, Way J x a n u w := by
  by_cases h : w = u
  · subst h
    cases p with
    | one => exact absurd rfl e
    | more p _ _ => exact ⟨_, _, p⟩
  · exact ⟨_, _, .more p j h⟩

/-- Only the first place on a side is next to `x`. -/
theorem Way.near (T : Tree J) (p : Way J x a n u v) (j : J v x) : v = a := by
  cases p with
  | one => rfl
  | @more n u _ _ p i e =>
    rename_i z
    have far := T.noloop p
    by_cases h : x = z
    · exact absurd h.symm far
    · exact absurd rfl (T.noloop (.more (.more p i e) j h))

/-- The track made of these places. -/
def road (J : V → V → Prop) : Track V V := ⟨J, id⟩

/-- The place of car `i`. -/
def at' (t : Train (road J) m) (i : Nat) : V := if h : i < m + 1 then t.car ⟨i, h⟩ else t.car 0

theorem at_car (t : Train (road J) m) (i : Fin (m + 1)) : at' t i.val = t.car i := by
  simp [at', i.isLt]

theorem at_lt (t : Train (road J) m) {i : Nat} (h : i < m + 1) : at' t i = t.car ⟨i, h⟩ := by
  simp [at', h]

theorem at_joined (t : Train (road J) m) {i : Nat} (h : i < m) : J (at' t (i + 1)) (at' t i) := by
  rw [at_lt t (show i + 1 < m + 1 by omega), at_lt t (show i < m + 1 by omega)]
  exact t.joined ⟨i, h⟩

theorem at_apart (t : Train (road J) m) {i j : Nat} (h : i ≤ m) (h' : j ≤ m)
    (e : at' t i = at' t j) : i = j := by
  rw [at_lt t (show i < m + 1 by omega), at_lt t (show j < m + 1 by omega)] at e
  exact congrArg Fin.val (t.apart _ _ e)

theorem at_ext {s t : Train (road J) m} (h : ∀ i, i ≤ m → at' s i = at' t i) : s = t :=
  Train.ext fun i => by
    rw [← at_car, ← at_car]
    exact h _ (by omega)

theorem ahead_iff {s t : Train (road J) m} : Ahead s t ↔
    J (at' s 0) (at' t 0) ∧ at' t 0 ≠ at' s m ∧ ∀ i, i < m → at' t (i + 1) = at' s i := by
  have z : ∀ t : Train (road J) m, at' t 0 = t.car 0 := fun t => at_car t 0
  have l : at' s m = s.car (Fin.last m) := at_car s (Fin.last m)
  rw [z, z, l]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i lt => ?_, fun h i => ?_⟩)
  · rw [at_lt t (show i + 1 < m + 1 by omega), at_lt s (show i < m + 1 by omega)]
    exact h ⟨i, lt⟩
  · have := h i.val i.isLt
    rw [at_lt t (show i.val + 1 < m + 1 by omega), at_lt s (show i.val < m + 1 by omega)] at this
    exact this

/-- The same cars on the same places with the engine at the other end. -/
def turned (T : Tree J) (t : Train (road J) m) : Train (road J) m :=
  ⟨fun i => at' t (m - i.val), fun i => by
    have := i.isLt
    have j := at_joined t (show m - (i.val + 1) < m by omega)
    have e : m - (i.val + 1) + 1 = m - i.val := by omega
    rw [e] at j
    exact T.symm j, fun i j e => by
      have := at_apart t (Nat.sub_le _ _) (Nat.sub_le _ _) e
      apply Fin.ext
      omega⟩

theorem turned_at (T : Tree J) (t : Train (road J) m) {i : Nat} (h : i ≤ m) :
    at' (turned T t) i = at' t (m - i) := at_lt _ (by omega)

theorem turned_twice (T : Tree J) (t : Train (road J) m) : turned T (turned T t) = t :=
  at_ext fun i h => by
    rw [turned_at T _ h, turned_at T _ (by omega)]
    congr 1
    omega

theorem turned_ahead (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (h : Ahead s t) :
    Ahead (turned T t) (turned T s) := by
  obtain ⟨_, free, f⟩ := ahead_iff.1 h
  rw [ahead_iff]
  refine ⟨?_, ?_, fun i lt => ?_⟩
  · rw [turned_at T _ (by omega), turned_at T _ (by omega)]
    have e := f (m - 1) (by omega)
    have j := at_joined s (show m - 1 < m by omega)
    rw [Nat.sub_add_cancel pos] at e j
    rw [Nat.sub_zero, e]
    exact T.symm j
  · rw [turned_at T _ (by omega), turned_at T _ (by omega), Nat.sub_self]
    exact free.symm
  · rw [turned_at T _ (by omega), turned_at T _ (by omega)]
    have e := f (m - (i + 1)) (by omega)
    rw [← e]
    congr 1
    omega

/-- The way from the last car to car `k`. -/
theorem body (t : Train (road J) m) : ∀ d, 1 ≤ d → d ≤ m →
    Way J (at' t m) (at' t (m - 1)) d (at' t (m - d + 1)) (at' t (m - d)) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ le
    have j := at_joined t (show m - (d + 1) < m by omega)
    by_cases z : d = 0
    · subst z
      have e : m - (0 + 1) + 1 = m := by omega
      rw [e] at j ⊢
      exact .one j
    · have p := ih (by omega) (by omega)
      have e : m - (d + 1) + 1 = m - d := by omega
      rw [e] at j ⊢
      refine .more p j fun h => ?_
      have := at_apart t (by omega) (by omega) h
      omega

theorem body' (t : Train (road J) m) {k : Nat} (h : k < m) :
    Way J (at' t m) (at' t (m - 1)) (m - k) (at' t (k + 1)) (at' t k) := by
  have p := body t (m - k) (by omega) (by omega)
  have e : m - (m - k) = k := by omega
  rwa [e] at p

/-- A train on a track without loops is known by its two ends. -/
theorem ends (T : Tree J) {s t : Train (road J) m} (first : at' s 0 = at' t 0)
    (last : at' s m = at' t m) : s = t := by
  refine at_ext fun i => ?_
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro le
    have p := body' s (show i < m by omega)
    have q := body' t (show i < m by omega)
    rw [ih (by omega), last] at p
    exact p.last_same T q

/-- One step forward or back. -/
def Roll (s t : Train (road J) m) : Prop := Ahead s t ∨ Ahead t s

inductive Reach (s : Train (road J) m) : Train (road J) m → Prop
  | stay : Reach s s
  | step {t u} : Reach s t → Roll t u → Reach s u

theorem Reach.trans {s t u : Train (road J) m} (p : Reach s t) (q : Reach t u) : Reach s u := by
  induction q with
  | stay => exact p
  | step _ h ih => exact .step ih h

theorem Reach.back {s t : Train (road J) m} (p : Reach s t) : Reach t s := by
  induction p with
  | stay => exact .stay
  | step _ h ih => exact (Reach.step .stay h.symm).trans ih

theorem Reach.turned (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (p : Reach s t) :
    Reach (turned T s) (turned T t) := by
  induction p with
  | stay => exact .stay
  | step _ h ih => exact .step ih (h.elim (fun h => .inr (turned_ahead T pos h))
      fun h => .inl (turned_ahead T pos h))

theorem reach_iff {look : Train (road J) m → P} {s t : Train (road J) m} :
    Reach s t ↔ ∃ k, (shunt (road J) m look).Play s k t := by
  constructor
  · intro p
    induction p with
    | stay => exact ⟨0, .stay⟩
    | @step t u _ h ih =>
      obtain ⟨k, p⟩ := ih
      by_cases e : look u = look t
      · exact ⟨k, .still p h e⟩
      · exact ⟨k + 1, .turn p h e⟩
  · rintro ⟨k, p⟩
    induction p with
    | stay => exact .stay
    | still _ h _ ih => exact .step ih h
    | turn _ h _ ih => exact .step ih h

/-! #### A junction is enough -/

/-- The engine can roll on to every next place but the one where the second car stands. -/
theorem extend (T : Tree J) (t : Train (road J) m) {h : V} (j : J (at' t 0) h)
    (e : h ≠ at' t 1) : ∃ u : Train (road J) m, Ahead t u ∧ at' u 0 = h := by
  have z : at' t 0 = t.car 0 := at_car t 0
  have off : ∀ i, i ≤ m → h ≠ at' t i := by
    intro i le
    by_cases o : i = 0
    · subst o
      exact T.noloop (.one j)
    · -- the way from car `i` to the engine and on to `h`
      have p : ∀ d, 1 ≤ d → d ≤ i → Way J (at' t i) (at' t (i - 1)) d (at' t (i - d + 1))
          (at' t (i - d)) := by
        intro d
        induction d with
        | zero => intro h; omega
        | succ d ih =>
          intro _ le'
          have j := at_joined t (show i - (d + 1) < m by omega)
          by_cases z : d = 0
          · subst z
            have e : i - (0 + 1) + 1 = i := by omega
            rw [e] at j ⊢
            exact .one j
          · have p := ih (by omega) (by omega)
            have e : i - (d + 1) + 1 = i - d := by omega
            rw [e] at j ⊢
            refine .more p j fun h => ?_
            have := at_apart t (by omega) (by omega) h
            omega
      have q := p i (by omega) (Nat.le_refl _)
      rw [Nat.sub_self] at q
      exact T.noloop (.more q j e)
  have car : ∀ i : Fin (m + 1), front t.car h i = if i.val = 0 then h else at' t (i.val - 1) := by
    intro i
    by_cases o : i.val = 0
    · simp [front, o]
    · simp only [front, o, dite_false, if_false]
      exact (at_lt t (by omega)).symm
  rw [z] at j
  refine ⟨⟨front t.car h, front_joined t j, fun i j' e => ?_⟩, ⟨j, ?_, front_succ t.car h⟩, ?_⟩
  · have e : front t.car h i = front t.car h j' := e
    rw [car, car] at e
    have := i.isLt
    have := j'.isLt
    apply Fin.ext
    by_cases o : i.val = 0 <;> by_cases o' : j'.val = 0
    · omega
    · simp only [o, o', if_true, if_false] at e
      exact absurd e (off _ (by omega))
    · simp only [o, o', if_true, if_false] at e
      exact absurd e.symm (off _ (by omega))
    · simp only [o, o', if_false] at e
      have := at_apart t (by omega) (by omega) e
      omega
  · show h ≠ t.car (Fin.last m)
    rw [← at_car]
    exact off _ (Nat.le_refl _)
  · exact at_car (J := J) ⟨front t.car h, _, _⟩ 0

/-- The train drives into an arm until its last car stands where the engine was. -/
theorem drive (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m) (p : Way J (at' t 0) b k u v)
    (e : b ≠ at' t 1) (le : k ≤ m) : ∃ s : Train (road J) m, Reach t s ∧ at' s 0 = v ∧
      at' s 1 = u ∧ at' s k = at' t 0 ∧ at' s (k - 1) = b := by
  induction p with
  | one j =>
    obtain ⟨s, h, r⟩ := extend T t j e
    have := (ahead_iff.1 h).2.2 0 (by omega)
    exact ⟨s, .step .stay (.inl h), r, this, this, r⟩
  | @more n u v w p j e' ih =>
    obtain ⟨s, r, h0, h1, h2, h3⟩ := ih (by omega)
    subst h0
    obtain ⟨q, h, r'⟩ := extend T s j (by rw [h1]; exact e')
    have f := (ahead_iff.1 h).2.2
    refine ⟨q, .step r (.inl h), r', f 0 (by omega), (f n (by omega)).trans h2, ?_⟩
    have := p.pos
    have g := f (n - 1) (by omega)
    rw [Nat.sub_add_cancel this] at g
    exact g.trans h3

theorem enough' (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m) (h : Junction J m (at' t 0)) :
    Reach t (turned T t) := by
  obtain ⟨b, c, hb, hc, hbc, ⟨_, _, pb⟩, ⟨_, _, pc⟩⟩ : ∃ b c, b ≠ at' t 1 ∧ c ≠ at' t 1 ∧ b ≠ c ∧
      Arm J m (at' t 0) b ∧ Arm J m (at' t 0) c := by
    obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := h
    by_cases e : a = at' t 1
    · exact ⟨b, c, fun h => ab (e.trans h.symm), fun h => ac (e.trans h.symm), bc, hb, hc⟩
    · by_cases e' : b = at' t 1
      · exact ⟨a, c, e, fun h => bc (e'.trans h.symm), ac, ha, hc⟩
      · exact ⟨a, b, e, e', ab, ha, hb⟩
  -- forward into the arm `b`
  obtain ⟨s, r, _, _, s0, s1⟩ := drive T pos t pb hb (Nat.le_refl _)
  have f0 : at' (turned T s) 0 = at' t 0 := by rw [turned_at T _ (by omega)]; exact s0
  have f1 : at' (turned T s) 1 = b := by rw [turned_at T _ pos]; exact s1
  -- back into the arm `c`
  rw [← f0] at pc
  obtain ⟨q, r', _, _, q0, q1⟩ := drive T pos (turned T s) pc (by rw [f1]; exact hbc.symm)
    (Nat.le_refl _)
  have r' := r'.turned T pos
  rw [turned_twice] at r'
  have g0 : at' (turned T q) 0 = at' t 0 := by
    rw [turned_at T _ (by omega)]; exact q0.trans f0
  have g1 : at' (turned T q) 1 = c := by rw [turned_at T _ pos]; exact q1
  -- forward along the old places
  have old := body (turned T t) m pos (Nat.le_refl _)
  rw [turned_at T t (Nat.le_refl _), turned_at T t (Nat.sub_le _ _), Nat.sub_self,
    show m - (m - 1) = 1 by omega, ← g0] at old
  obtain ⟨z, r'', z0, _, z1, _⟩ := drive T pos (turned T q) old (by rw [g1]; exact hc.symm)
    (Nat.le_refl _)
  have e : z = turned T t := ends T z0 (by
    rw [z1, g0, turned_at T t (Nat.le_refl _), Nat.sub_self])
  rw [← e]
  exact (r.trans r').trans r''

theorem enough (T : Tree J) (pos : 1 ≤ m) (t : Train (road J) m)
    (h : Junction J m (at' t 0) ∨ Junction J m (at' t m)) : Reach t (turned T t) := by
  rcases h with h | h
  · exact enough' T pos t h
  · have r := enough' T pos (turned T t) (by rw [turned_at T _ (by omega)]; exact h)
    rw [turned_twice] at r
    exact r.back

/-! #### A junction is needed -/

/-- The engine stands at a place that has an arm besides the one where the cars stand. -/
def Passing (J : V → V → Prop) (t : Train (road J) m) : Prop :=
  ∃ b, b ≠ at' t 1 ∧ Arm J m (at' t 0) b

/-- If the last car stands at a place and later the engine stands there, then the train passed
such a place in between. -/
theorem passes (T : Tree J) (pos : 1 ≤ m) (g : Nat → Train (road J) m) : ∀ (n i : Nat) (x : V),
    (∀ j, j < n → Roll (g (i + j)) (g (i + j + 1))) → at' (g i) m = x → at' (g (i + n)) 0 = x →
      ∃ j, j ≤ n ∧ Passing J (g (i + j)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i x roll hs ht
  by_cases h1 : ∃ j, 0 < j ∧ j < n ∧ at' (g (i + j)) m = x
  · obtain ⟨j, _, jn, e⟩ := h1
    obtain ⟨l, le, r⟩ := ih (n - j) (by omega) (i + j) x
      (fun l hl => by have := roll (j + l) (by omega); rwa [← Nat.add_assoc] at this) e
      (by rw [show i + j + (n - j) = i + n by omega]; exact ht)
    exact ⟨j + l, by omega, by rw [← Nat.add_assoc]; exact r⟩
  by_cases h2 : ∃ j, 0 < j ∧ j < n ∧ at' (g (i + j)) 0 = x
  · obtain ⟨j, j0, jn, e⟩ := h2
    obtain ⟨l, le, r⟩ := ih j jn i x (fun l hl => roll l (by omega)) hs e
    exact ⟨l, by omega, r⟩
  have n0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := at_apart (g i) (Nat.zero_le _) (Nat.le_refl _) (ht.trans hs.symm)
    omega
  have arm := body (g i) m pos (Nat.le_refl _)
  rw [hs] at arm
  have r := roll 0 n0
  rw [Nat.add_zero] at r
  rcases r with r | r
  · -- the train leaves `x` forward
    obtain ⟨rj, rf, ra⟩ := ahead_iff.1 r
    have n1 : 1 < n := by
      apply Nat.lt_of_not_le
      intro le
      have : n = 1 := by omega
      subst this
      exact rf (ht.trans hs.symm)
    have side : ∀ j, 0 < j → j < n → ∀ c, c ≤ m →
        ∃ l u, Way J x (at' (g i) (m - 1)) l u (at' (g (i + j)) c) := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ihj =>
        intro _ jn
        by_cases z : j = 0
        · subst z
          intro c le
          have old : ∀ c, c < m → ∃ l u, Way J x (at' (g i) (m - 1)) l u (at' (g i) c) :=
            fun c lt => by
              have := body' (g i) lt
              rw [hs] at this
              exact ⟨_, _, this⟩
          by_cases c0 : c = 0
          · subst c0
            obtain ⟨_, _, p⟩ := old 0 (by omega)
            exact p.side rj fun e => h2 ⟨1, by omega, n1, e⟩
          · have e := ra (c - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at e
            have := old (c - 1) (by omega)
            rw [← e] at this
            exact this
        · have old := ihj (by omega) (by omega)
          intro c le
          rcases roll j (by omega) with q | q
          · obtain ⟨qj, _, qa⟩ := ahead_iff.1 q
            by_cases c0 : c = 0
            · subst c0
              obtain ⟨_, _, p⟩ := old 0 (by omega)
              exact p.side qj fun e => h2 ⟨j + 1, by omega, jn, e⟩
            · have e := qa (c - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega)] at e
              have := old (c - 1) (by omega)
              rw [← e] at this
              exact this
          · obtain ⟨_, _, qa⟩ := ahead_iff.1 q
            by_cases c0 : c = m
            · subst c0
              obtain ⟨_, _, p⟩ := old c (Nat.le_refl _)
              have e := qa (c - 1) (by omega)
              have jj := at_joined (g (i + j + 1)) (show c - 1 < c by omega)
              rw [Nat.sub_add_cancel (by omega)] at e jj
              rw [← e] at jj
              exact p.side (T.symm jj) fun e => h1 ⟨j + 1, by omega, jn, e⟩
            · have e := qa c (by omega)
              have := old (c + 1) (by omega)
              rw [e] at this
              exact this
    have all := side (n - 1) (by omega) (by omega)
    have near : at' (g (i + (n - 1))) 0 = at' (g i) (m - 1) := by
      have q := roll (n - 1) (by omega)
      rw [show i + (n - 1) + 1 = i + n by omega] at q
      rcases q with q | q
      · obtain ⟨_, _, p⟩ := all 0 (by omega)
        have := (ahead_iff.1 q).1
        rw [ht] at this
        exact p.near T this
      · obtain ⟨_, _, p⟩ := all 1 (by omega)
        have := (ahead_iff.1 q).2.2 0 (by omega)
        exact absurd (this.trans ht) (T.noloop p)
    have tail : at' (g (i + 1)) m = at' (g i) (m - 1) := by
      have e := ra (m - 1) (by omega)
      rwa [Nat.sub_add_cancel pos] at e
    obtain ⟨l, le, r⟩ := ih (n - 2) (by omega) (i + 1) _
      (fun l hl => by have := roll (1 + l) (by omega); rwa [← Nat.add_assoc] at this) tail
      (by rw [show i + 1 + (n - 2) = i + (n - 1) by omega]; exact near)
    exact ⟨1 + l, by omega, by rw [← Nat.add_assoc]; exact r⟩
  · -- the train backs up and `x` stays under it
    obtain ⟨rj, rf, ra⟩ := ahead_iff.1 r
    have ra' : at' (g i) m = at' (g (i + 1)) (m - 1) := by
      have e := ra (m - 1) (by omega)
      rwa [Nat.sub_add_cancel pos] at e
    have diff : at' (g i) (m - 1) ≠ at' (g (i + 1)) m := by
      by_cases o : m = 1
      · subst o
        exact rf
      · have e := ra (m - 2) (by omega)
        rw [show m - 2 + 1 = m - 1 by omega] at e
        rw [e]
        intro h
        have := at_apart _ (by omega) (Nat.le_refl _) h
        omega
    have under : ∀ j, 0 < j → j ≤ n → ∃ c, c < m ∧ at' (g (i + j)) c = x ∧
        at' (g (i + j)) (c + 1) = at' (g (i + 1)) m := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ihj =>
        intro _ jn
        by_cases z : j = 0
        · subst z
          exact ⟨m - 1, by omega, ra'.symm.trans hs, by rw [Nat.sub_add_cancel pos]⟩
        · obtain ⟨c, lt, e, e'⟩ := ihj (by omega) (by omega)
          rcases roll j (by omega) with q | q
          · have qa := (ahead_iff.1 q).2.2
            have a := (qa c lt).trans e
            by_cases o : c + 1 = m
            · exfalso
              rw [o] at a
              by_cases l : j + 1 = n
              · rw [show i + j + 1 = i + n by omega] at a
                have := at_apart _ (Nat.le_refl _) (Nat.zero_le _) (a.trans ht.symm)
                omega
              · exact h1 ⟨j + 1, by omega, by omega, a⟩
            · exact ⟨c + 1, by omega, a, (qa (c + 1) (by omega)).trans e'⟩
          · have qa := (ahead_iff.1 q).2.2
            by_cases o : c = 0
            · subst o
              exact absurd ⟨j, by omega, by omega, e⟩ h2
            · refine ⟨c - 1, by omega, ?_, ?_⟩
              · have a := qa (c - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega)] at a
                exact a.symm.trans e
              · rw [Nat.sub_add_cancel (by omega)]
                exact (qa c lt).symm.trans e'
    obtain ⟨c, lt, e, e'⟩ := under n n0 (Nat.le_refl _)
    have c0 := at_apart _ (by omega) (Nat.zero_le _) (e.trans ht.symm)
    subst c0
    refine ⟨n, Nat.le_refl _, at' (g i) (m - 1), ?_, ?_⟩
    · rw [e']
      exact diff
    · rw [ht]
      exact ⟨_, _, arm⟩

/-- At the place `s` the arm `a'` lies to the left and the arm `b'` to the right, seen from `x`
with `a` on its left and `b` on its right. -/
def Sides (J : V → V → Prop) (m : Nat) (a x b a' s b' : V) : Prop :=
  a' ≠ b' ∧ Arm J m s a' ∧ Arm J m s b' ∧ ((s = x ∧ a' = a ∧ b' = b) ∨
    (∃ n, Way J x a n b' s) ∨ ∃ n, Way J x b n a' s)

/-- The train heads to the right. -/
def Right (a x b : V) (t : Train (road J) m) : Prop := ∃ a' s b', Sides J m a x b a' s b' ∧
  ∃ i, i < m ∧ ((at' t (i + 1) = s ∧ at' t i = b') ∨ (at' t i = s ∧ at' t (i + 1) = a'))

theorem pair_of_two (two : ¬ Junction J m x) (ab : a ≠ b) (ac : a ≠ c) (ha : Arm J m x a)
    (hb : Arm J m x b) (hc : Arm J m x c) : b = c :=
  Classical.byContradiction fun bc => two ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩

theorem right_ahead (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (ab : a ≠ b)
    (ha : Arm J m x a) (hb : Arm J m x b) (two : ¬ Junction J m (at' t m)) (h : Ahead s t)
    (r : Right a x b s) : Right a x b t := by
  obtain ⟨hj, free, f⟩ := ahead_iff.1 h
  obtain ⟨a', y, b', R, i, lt, w⟩ := r
  by_cases l : i + 1 < m
  · refine ⟨a', y, b', R, i + 1, l, ?_⟩
    rw [f _ l, f _ lt]
    exact w
  have e : i = m - 1 := by omega
  subst e
  have tail := f (m - 1) (by omega)
  rw [Nat.sub_add_cancel pos] at tail w
  have arm : Arm J m (at' t m) (at' t (m - 1)) := ⟨_, _, body t m pos (Nat.le_refl _)⟩
  have diff : at' t (m - 1) ≠ at' s m := by
    by_cases o : m = 1
    · subst o
      exact free
    · have e := f (m - 2) (by omega)
      rw [show m - 2 + 1 = m - 1 by omega] at e
      rw [e]
      intro h
      have := at_apart _ (by omega) (Nat.le_refl _) h
      omega
  obtain ⟨ne, la, lb, place⟩ := R
  rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
  · -- the place `y` is left behind, take the next one
    have jy : J y b' := by
      have := at_joined s (show m - 1 < m by omega)
      rwa [Nat.sub_add_cancel pos, w1, w2] at this
    rw [w2] at tail
    rw [w1] at diff
    rw [tail] at arm two
    have behind : Arm J m b' y := by
      obtain ⟨_, _, p⟩ := la
      exact ((Way.one (T.symm jy)).trans p ne).cut pos (by omega)
    refine ⟨y, b', at' t (m - 1), ⟨diff.symm, behind, arm, ?_⟩, m - 1, by omega,
      .inl ⟨by rw [Nat.sub_add_cancel pos]; exact tail, rfl⟩⟩
    rcases place with ⟨rfl, rfl, rfl⟩ | ⟨n, p⟩ | ⟨n, p⟩
    · exact .inr (.inr ⟨_, .one jy⟩)
    · cases p with
      | one j => exact .inl ⟨rfl, rfl, (pair_of_two two ab diff.symm ha hb arm).symm⟩
      | @more n d _ _ p j e =>
        have far : Arm J m b' d := by
          obtain ⟨_, _, q⟩ := hb
          exact ((p.back T).trans q ab.symm).cut pos (by omega)
        have := pair_of_two two e diff.symm behind far arm
        subst this
        exact .inr (.inl ⟨_, p⟩)
    · exact .inr (.inr ⟨_, .more p jy ne.symm⟩)
  · rw [w1] at tail
    rw [w2] at diff
    rw [tail] at arm two
    have := pair_of_two two ne diff.symm la lb arm
    subst this
    exact ⟨a', y, _, ⟨ne, la, lb, place⟩, m - 1, by omega,
      .inl ⟨by rw [Nat.sub_add_cancel pos]; exact tail, rfl⟩⟩

theorem right_turned (T : Tree J) {t : Train (road J) m} (r : Right a x b t) :
    Right b x a (turned T t) := by
  obtain ⟨a', s, b', ⟨ne, la, lb, place⟩, i, lt, w⟩ := r
  refine ⟨b', s, a', ⟨ne.symm, lb, la, ?_⟩, m - (i + 1), by omega, ?_⟩
  · rcases place with ⟨h1, h2, h3⟩ | h | h
    · exact .inl ⟨h1, h3, h2⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rw [turned_at T _ (by omega), turned_at T _ (by omega),
      show m - (m - (i + 1) + 1) = i by omega, show m - (m - (i + 1)) = i + 1 by omega]
    exact w.symm

theorem right_kept (T : Tree J) (pos : 1 ≤ m) {s t : Train (road J) m} (ab : a ≠ b)
    (ha : Arm J m x a) (hb : Arm J m x b)
    (none : ∀ u, Reach s u → ¬ Junction J m (at' u 0) ∧ ¬ Junction J m (at' u m))
    (p : Reach s t) (r : Right a x b s) : Right a x b t := by
  induction p with
  | stay => exact r
  | @step t u p h ih =>
    have far := none u (.step p h)
    rcases h with h | h
    · exact right_ahead T pos ab ha hb far.2 h ih
    · have q := right_ahead T pos ab.symm hb ha (by
        rw [turned_at T _ (Nat.le_refl _), Nat.sub_self]
        exact far.1) (turned_ahead T pos h) (right_turned T ih)
      have q := right_turned T q
      rwa [turned_twice] at q

theorem Reach.list {s t : Train (road J) m} (p : Reach s t) : ∃ (n : Nat)
    (g : Nat → Train (road J) m), g 0 = s ∧ g n = t ∧ (∀ i, i < n → Roll (g i) (g (i + 1))) ∧
      ∀ i, i ≤ n → Reach s (g i) := by
  induction p with
  | stay => exact ⟨0, fun _ => s, rfl, rfl, fun _ h => by omega, fun _ _ => .stay⟩
  | @step t u p h ih =>
    obtain ⟨n, g, g0, gn, r, a⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then g i else u, by simp [g0],
      if_neg (by omega), fun i lt => ?_,
      fun i le => ?_⟩
    · by_cases e : i = n
      · subst e
        simp only [Nat.le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [gn]
        exact h
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, if_true]
        exact r i (by omega)
    · by_cases e : i ≤ n
      · simp only [e, if_true]
        exact a i e
      · simp only [e, if_false]
        exact .step p h

theorem needed (T : Tree J) (pos : 1 ≤ m) (s : Train (road J) m) (p : Reach s (turned T s)) :
    ∃ t, Reach s t ∧ (Junction J m (at' t 0) ∨ Junction J m (at' t m)) := by
  apply Classical.byContradiction
  intro no
  have none : ∀ u, Reach s u → ¬ Junction J m (at' u 0) ∧ ¬ Junction J m (at' u m) :=
    fun u r => ⟨fun h => no ⟨u, r, .inl h⟩, fun h => no ⟨u, r, .inr h⟩⟩
  obtain ⟨n, g, g0, gn, r, all⟩ := p.list
  obtain ⟨j, le, b, ne, hb⟩ := passes T pos g n 0 _ (fun j h => by
    rw [Nat.zero_add]; exact r j h) rfl (by
      rw [Nat.zero_add, gn, turned_at T _ (by omega), g0, Nat.sub_zero])
  rw [Nat.zero_add] at ne hb
  have sq := all j le
  generalize g j = q at sq ne hb
  -- the train `q` and its turned twin can reach each other
  have twin : Reach q (turned T q) := (sq.back.trans p).trans (sq.turned T pos)
  have ha : Arm J m (at' q 0) (at' q 1) := by
    have := body (turned T q) m pos (Nat.le_refl _)
    rw [turned_at T q (Nat.le_refl _), turned_at T q (Nat.sub_le _ _), Nat.sub_self,
      show m - (m - 1) = 1 by omega] at this
    exact ⟨_, _, this⟩
  have first : Right (at' q 1) (at' q 0) b q :=
    ⟨_, _, _, ⟨ne.symm, ha, hb, .inl ⟨rfl, rfl, rfl⟩⟩, 0, by omega, .inr ⟨rfl, rfl⟩⟩
  have last := right_kept T pos ne.symm ha hb (fun u r => none u (sq.trans r)) twin first
  have e0 : at' (turned T q) m = at' q 0 := by
    rw [turned_at T q (Nat.le_refl _), Nat.sub_self]
  have e1 : at' (turned T q) (m - 1) = at' q 1 := by
    rw [turned_at T q (Nat.sub_le _ _), show m - (m - 1) = 1 by omega]
  have way : ∀ k, k < m → Way J (at' q 0) (at' q 1) (m - k) (at' (turned T q) (k + 1))
      (at' (turned T q) k) := fun k h => by
    have := body' (turned T q) h
    rwa [e0, e1] at this
  obtain ⟨a', y, b', ⟨ne', _, _, place⟩, i, lt, w⟩ := last
  have only : ∀ k, k ≤ m → at' (turned T q) k = y → (k = m ∧ y = at' q 0) ∨ k < m := by
    intro k le e
    by_cases h : k = m
    · subst h
      exact .inl ⟨rfl, e.symm.trans e0⟩
    · exact .inr (by omega)
  rcases place with ⟨rfl, rfl, rfl⟩ | ⟨n, p⟩ | ⟨n, p⟩
  · rcases w with ⟨w1, w2⟩ | ⟨w1, _⟩
    · have := at_apart _ (by omega) (Nat.le_refl _) (w1.trans e0.symm)
      have : i = m - 1 := by omega
      subst this
      exact ne (w2.symm.trans e1)
    · have := at_apart _ (by omega) (Nat.le_refl _) (w1.trans e0.symm)
      omega
  · rcases w with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · rcases only _ (by omega) w1 with h | h
      · exact T.noloop p h.2
      · have t := way _ h
        rw [w1] at t
        have := at_apart _ (by omega) (by omega) ((t.last_same T p).trans w2.symm)
        omega
    · have t := way i lt
      rw [w1] at t
      exact ne' (w2.symm.trans (t.last_same T p))
  · have side : ∀ k, k ≤ m → at' (turned T q) k ≠ y := by
      intro k le e
      rcases only k le e with h | h
      · exact T.noloop p h.2
      · have t := way k h
        rw [e] at t
        exact ne (p.first_same T t)
    rcases w with ⟨w1, _⟩ | ⟨w1, _⟩
    · exact side _ (by omega) w1
    · exact side _ (by omega) w1

end Turn

open Turn in
/-- **When a train can turn around.** A train of `m + 1` cars, at least two, stands on a track
without loops. Every two links at a junction are joined smoothly. The train can come to stand on
the same places with its engine at the other end if and only if it can bring one of its ends to a
junction with three arms of at least `m` links each. Each arm then holds all cars but the one on
the junction. -/
theorem turns_iff {V : Type} {J : V → V → Prop} (T : Tree J) (pos : 1 ≤ m)
    (look : Train (road J) m → P) (s : Train (road J) m) :
    (∃ k, (shunt (road J) m look).Play s k (turned T s)) ↔
      ∃ k t, (shunt (road J) m look).Play s k t ∧
        (Junction J m (t.car 0) ∨ Junction J m (t.car (Fin.last m))) := by
  have e0 : ∀ t : Train (road J) m, at' t 0 = t.car 0 := fun t => at_car t 0
  have e1 : ∀ t : Train (road J) m, at' t m = t.car (Fin.last m) := fun t => at_car t (Fin.last m)
  rw [← reach_iff]
  constructor
  · intro p
    obtain ⟨t, r, h⟩ := needed T pos s p
    obtain ⟨k, r⟩ := reach_iff.1 r
    rw [e0, e1] at h
    exact ⟨k, t, r, h⟩
  · rintro ⟨k, t, r, h⟩
    have r := reach_iff.2 ⟨k, r⟩
    rw [← e0, ← e1] at h
    exact (r.trans (enough T pos t h)).trans (r.back.turned T pos)

end Trains
#print axioms Trains.trains_exactly
#print axioms Trains.same_track
#print axioms Trains.record
#print axioms Trains.bit_in_every_car
#print axioms Trains.turns_iff
