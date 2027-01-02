/-!
The three-room puzzle of `research/universal/planar_part.md`.

A token stands on a point of a five by five board. At home it may not enter the rooms A, B, C.
Three pages AB, AC, BC can be turned while the token stands on their outline, and on a turned page
the token may go to every point of the page, rooms included. A pose is `⟨x, y, h⟩`. Here `h = 0` is
home, and `h = 1, 3, 5` and `h = 2, 4, 6` are the half turned and the fully turned pages AB, AC, BC.

* `one_lap`: a lap around a room at home can never be deformed to standing still.
* `two_laps`: two laps around A can.
* `parity_eq`: the parity of the red steps is the same for all plays that deform into each other.

Plays and their deformations are those of `StepGraphs`. Two elementary changes are allowed, to insert
or delete a step that is undone at once, and to go around a legal square the other way.
-/
namespace ThreeRooms
open StepGraphs

structure Pose where
  x : Nat
  y : Nat
  h : Nat
deriving DecidableEq

def room (x y : Nat) : Bool := (Nat.beq x 1 && Nat.beq y 1) || (Nat.beq x 3 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 3)

/-- Points of the page `a`, where 0, 1, 2 stand for AB, AC, BC. -/
def area (a x y : Nat) : Bool :=
  match a with
  | 0 => Nat.ble y 2
  | 1 => Nat.ble x 2
  | _ => Nat.ble 2 x || Nat.ble 2 y

/-- Points of the outline of the page `a`. -/
def outline (a x y : Nat) : Bool :=
  area a x y && match a with
  | 0 => Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 2
  | 1 => Nat.beq x 0 || Nat.beq x 2 || Nat.beq y 0 || Nat.beq y 4
  | _ => Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 4 || (Nat.beq x 2 && Nat.ble y 2) || (Nat.beq y 2 && Nat.ble x 2)

def legal (p : Pose) : Bool :=
  Nat.ble p.x 4 && Nat.ble p.y 4 && match p.h with
  | 0 => !room p.x p.y
  | 1 => outline 0 p.x p.y
  | 2 => area 0 p.x p.y
  | 3 => outline 1 p.x p.y
  | 4 => area 1 p.x p.y
  | 5 => outline 2 p.x p.y
  | 6 => area 2 p.x p.y
  | _ => false

def turn (h k : Nat) : Bool :=
  (Nat.beq h 0 && (Nat.beq k 1 || Nat.beq k 3 || Nat.beq k 5)) || (Nat.beq h 1 && Nat.beq k 2) || (Nat.beq h 3 && Nat.beq k 4) || (Nat.beq h 5 && Nat.beq k 6)

/-- One step of the token on the board, or half a turn of a page. -/
def step (p q : Pose) : Bool :=
  (Nat.beq p.h q.h && ((Nat.beq p.x q.x && (Nat.beq (p.y + 1) q.y || Nat.beq (q.y + 1) p.y)) ||
                  (Nat.beq p.y q.y && (Nat.beq (p.x + 1) q.x || Nat.beq (q.x + 1) p.x)))) ||
  (Nat.beq p.x q.x && Nat.beq p.y q.y && (turn p.h q.h || turn q.h p.h))

abbrev Legal (p : Pose) : Prop := legal p = true
abbrev Step (p q : Pose) : Prop := step p q = true

/-! ## The red steps -/

/-- Red steps from `(x, y)` to `(x + 1, y)`. -/
def redAcross (h x y : Nat) : Bool :=
  (Nat.beq y 0 && (Nat.beq x 0 || Nat.beq x 3)) ||
  (Nat.beq h 4 && Nat.beq x 0 && (Nat.beq y 1 || Nat.beq y 2 || Nat.beq y 3)) || (Nat.beq h 6 && Nat.beq x 3 && (Nat.beq y 1 || Nat.beq y 2 || Nat.beq y 3))

/-- Red steps from `(x, y)` to `(x, y + 1)`. -/
def redUp (h x y : Nat) : Bool :=
  (Nat.beq x 0 && Nat.beq y 3) ||
  (Nat.beq h 2 && Nat.beq y 0 && (Nat.beq x 1 || Nat.beq x 2 || Nat.beq x 3)) || (Nat.beq h 6 && Nat.beq y 3 && (Nat.beq x 1 || Nat.beq x 2 || Nat.beq x 3))

def red (p q : Pose) : Bool :=
  Nat.beq p.h q.h && bif Nat.beq p.y q.y then redAcross p.h (bif Nat.ble p.x q.x then p.x else q.x) p.y
    else redUp p.h p.x (bif Nat.ble p.y q.y then p.y else q.y)

/-- Is the number of red steps of a play odd? -/
def parity : Pose → List Pose → Bool
  | _, [] => false
  | c, d :: α => xor (red c d) (parity d α)

/-- The legal poses one step away from `p`. -/
def near (p : Pose) : List Pose :=
  [⟨p.x + 1, p.y, p.h⟩, ⟨p.x - 1, p.y, p.h⟩, ⟨p.x, p.y + 1, p.h⟩, ⟨p.x, p.y - 1, p.h⟩,
   ⟨p.x, p.y, 0⟩, ⟨p.x, p.y, 1⟩, ⟨p.x, p.y, 2⟩, ⟨p.x, p.y, 3⟩, ⟨p.x, p.y, 4⟩, ⟨p.x, p.y, 5⟩,
   ⟨p.x, p.y, 6⟩].filter fun q => legal q && step p q

theorem turn_le {h k : Nat} (t : turn h k = true) : h < 7 ∧ k < 7 := by
  simp only [turn, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at t
  omega

theorem mem_near {p q : Pose} (hq : Legal q) (s : Step p q) : q ∈ near p := by
  refine List.mem_filter.2 ⟨?_, by simp only [Bool.and_eq_true]; exact ⟨hq, s⟩⟩
  obtain ⟨x, y, h⟩ := p
  obtain ⟨u, v, k⟩ := q
  simp only [Step, step, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at s
  rcases s with ⟨rfl, ⟨rfl, e | e⟩ | ⟨rfl, e | e⟩⟩ | ⟨⟨rfl, rfl⟩, t⟩
  · subst e; simp
  · have : v = y - 1 := by omega
    subst this; simp
  · subst e; simp
  · have : u = x - 1 := by omega
    subst this; simp
  · have hk : k < 7 := by
      rcases t with t | t
      · exact (turn_le t).2
      · exact (turn_le t).1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Around `c` every legal square has an even number of red sides, and a step is red in both
    directions or in none. -/
def even (c : Pose) : Bool :=
  (near c).all fun d => !(xor (red c d) (red d c)) && (near d).all fun e => (near c).all fun f =>
    !(step f e) || !(xor (xor (red c d) (red d e)) (xor (red c f) (red f e)))

def level (h : Nat) : Bool :=
  (List.range 5).all fun y => (List.range 5).all fun x => !(legal ⟨x, y, h⟩) || even ⟨x, y, h⟩

theorem level0 : level 0 = true := by decide!
theorem level1 : level 1 = true := by decide!
theorem level2 : level 2 = true := by decide!
theorem level3 : level 3 = true := by decide!
theorem level4 : level 4 = true := by decide!
theorem level5 : level 5 = true := by decide!
theorem level6 : level 6 = true := by decide!

theorem levels {h : Nat} (hh : h < 7) : level h = true := by
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [level0, level1, level2, level3, level4, level5, level6]

theorem even_at {c : Pose} (hc : Legal c) : even c = true := by
  obtain ⟨x, y, h⟩ := c
  have hx : x < 5 ∧ y < 5 := by
    simp only [Legal, legal, Bool.and_eq_true] at hc
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hc.1.1), Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hc.1.2)⟩
  have hh : h < 7 := by
    rcases Nat.lt_or_ge h 7 with k | k
    · exact k
    · exfalso
      obtain ⟨n, rfl⟩ : ∃ n, h = n + 7 := ⟨h - 7, by omega⟩
      simp [Legal, legal] at hc
  have k := List.all_eq_true.1 (levels hh) y (List.mem_range.2 hx.2)
  have k := List.all_eq_true.1 k x (List.mem_range.2 hx.1)
  have hc' : legal ⟨x, y, h⟩ = true := hc
  simpa [hc'] using k

theorem red_symm {c d : Pose} (hc : Legal c) (hd : Legal d) (s : Step c d) : red c d = red d c := by
  have h := List.all_eq_true.1 (even_at hc) d (mem_near hd s)
  simp only [Bool.and_eq_true] at h
  have h := h.1
  revert h
  cases red c d <;> cases red d c <;> simp

theorem red_square {c d e f : Pose} (hc : Legal c) (hd : Legal d) (he : Legal e) (hf : Legal f)
    (cd : Step c d) (de : Step d e) (cf : Step c f) (fe : Step f e) :
    xor (red c d) (red d e) = xor (red c f) (red f e) := by
  have h := List.all_eq_true.1 (even_at hc) d (mem_near hd cd)
  simp only [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 e (mem_near he de)
  have h := List.all_eq_true.1 h f (mem_near hf cf)
  have fe' : step f e = true := fe
  rw [fe'] at h
  revert h
  cases red c d <;> cases red d e <;> cases red c f <;> cases red f e <;> simp

/-- Plays that deform into each other have the same parity of red steps. -/
theorem parity_eq {c : Pose} {α β : List Pose} (h : Homotopic Step Legal c α β) (hc : Legal c) :
    parity c α = parity c β := by
  induction h with
  | refl _ _ => rfl
  | symm _ ih => exact (ih hc).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hc).trans (ih₂ hc)
  | cons hd _ _ ih => simp only [parity, ih hd]
  | @back c d α hd s =>
    simp only [parity, ← red_symm hc hd s]
    cases red c d <;> cases parity c α <;> rfl
  | @square c d e f α hd he hf cd de cf fe =>
    have h := red_square hc hd he hf cd de cf fe
    simp only [parity, ← Bool.xor_assoc, h]

/-! ## Checking a deformation -/

inductive Change
  | sq (f : Pose)
  | cut
  | add (d : Pose)

/-- Carry out an elementary change at the start of a play from `c`. -/
def here (c : Pose) : Change → List Pose → Option (List Pose)
  | .sq f, d :: e :: α =>
    if legal d && legal e && legal f && step c d && step d e && step c f && step f e then some (f :: e :: α) else none
  | .cut, d :: e :: α => if e = c then if legal d && step c d then some α else none else none
  | .add d, α => if legal d && step c d then some (d :: c :: α) else none
  | _, _ => none

/-- Carry out an elementary change after `i` steps. -/
def act : Pose → Nat → Change → List Pose → Option (List Pose)
  | c, 0, k, α => here c k α
  | c, i + 1, k, d :: α => if legal d && step c d then (act d i k α).map (d :: ·) else none
  | _, _ + 1, _, [] => none

def run (c : Pose) : List (Nat × Change) → List Pose → Option (List Pose)
  | [], α => some α
  | (i, k) :: ops, α => (act c i k α).bind (run c ops)

theorem here_sound {c : Pose} {k : Change} {α β : List Pose} (h : here c k α = some β) :
    Homotopic Step Legal c α β := by
  unfold here at h
  split at h
  · split at h
    · next t =>
      simp only [Bool.and_eq_true] at t
      obtain ⟨⟨⟨⟨⟨⟨hd, he⟩, hf⟩, cd⟩, de⟩, cf⟩, fe⟩ := t
      cases h
      exact .square _ hd he hf cd de cf fe
    · cases h
  · split at h
    · next t =>
      subst t
      split at h
      · next t =>
        simp only [Bool.and_eq_true] at t
        cases h
        exact .back _ t.1 t.2
      · cases h
    · cases h
  · split at h
    · next t =>
      simp only [Bool.and_eq_true] at t
      cases h
      exact .symm (.back _ t.1 t.2)
    · cases h
  · cases h

theorem act_sound {i : Nat} : ∀ {c : Pose} {k : Change} {α β : List Pose}, act c i k α = some β →
    Homotopic Step Legal c α β := by
  induction i with
  | zero => intro c k α β h; exact here_sound (by simpa [act] using h)
  | succ i ih =>
    intro c k α β h
    cases α with
    | nil => simp [act] at h
    | cons d α =>
      simp only [act] at h
      split at h
      · next t =>
        simp only [Bool.and_eq_true] at t
        obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some'.1 h
        exact .cons t.1 t.2 (ih hγ)
      · cases h

theorem run_sound {c : Pose} {ops : List (Nat × Change)} : ∀ {α β : List Pose}, run c ops α = some β →
    Homotopic Step Legal c α β := by
  induction ops with
  | nil => intro α β h; cases h; exact .refl _ _
  | cons o ops ih =>
    intro α β h
    obtain ⟨γ, hγ, h⟩ := Option.bind_eq_some.1 h
    exact .trans (act_sound hγ) (ih h)

/-! ## The laps -/

/-- The start, where the three rooms and the free corner of the board meet. -/
def start : Pose := ⟨2, 2, 0⟩

def lapA : List Pose := [⟨1,2,0⟩, ⟨0,2,0⟩, ⟨0,1,0⟩, ⟨0,0,0⟩, ⟨1,0,0⟩, ⟨2,0,0⟩, ⟨2,1,0⟩, ⟨2,2,0⟩]
def lapB : List Pose := [⟨2,1,0⟩, ⟨2,0,0⟩, ⟨3,0,0⟩, ⟨4,0,0⟩, ⟨4,1,0⟩, ⟨4,2,0⟩, ⟨3,2,0⟩, ⟨2,2,0⟩]
def lapC : List Pose := [⟨2,3,0⟩, ⟨2,4,0⟩, ⟨1,4,0⟩, ⟨0,4,0⟩, ⟨0,3,0⟩, ⟨0,2,0⟩, ⟨1,2,0⟩, ⟨2,2,0⟩]

def walks : Pose → List Pose → Pose → Bool
  | c, [], d => legal c && decide (c = d)
  | c, e :: α, d => legal c && step c e && walks e α d

theorem walks_sound : ∀ {α : List Pose} {c d : Pose}, walks c α d = true → Play Step Legal c α d
  | [], c, d, h => by
    simp only [walks, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2 ▸ .stop h.1
  | e :: α, c, d, h => by
    simp only [walks, Bool.and_eq_true] at h
    exact .move h.1.1 h.1.2 (walks_sound h.2)

/-- The three laps are legal closed plays from the start. -/
theorem laps : Play Step Legal start lapA start ∧ Play Step Legal start lapB start ∧
    Play Step Legal start lapC start :=
  ⟨walks_sound (by decide), walks_sound (by decide), walks_sound (by decide)⟩

/-- One lap around a room can never be deformed to standing still. -/
theorem one_lap : ¬ Homotopic Step Legal start lapA [] ∧ ¬ Homotopic Step Legal start lapB [] ∧
    ¬ Homotopic Step Legal start lapC [] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  exact absurd (parity_eq h (by decide)) (by decide)

def recipe : List (Nat × Change) := [
  (4, .add ⟨0,0,1⟩), (5, .sq ⟨1,0,1⟩), (3, .sq ⟨0,1,1⟩), (6, .sq ⟨2,0,1⟩), (2, .sq ⟨0,2,1⟩),
  (1, .sq ⟨1,2,1⟩), (0, .sq ⟨2,2,1⟩), (3, .add ⟨0,2,2⟩), (4, .sq ⟨0,1,2⟩), (5, .sq ⟨0,0,2⟩),
  (2, .sq ⟨1,2,2⟩), (3, .sq ⟨1,1,2⟩), (4, .sq ⟨1,0,2⟩), (6, .sq ⟨1,0,2⟩), (5, .cut),
  (1, .sq ⟨2,2,2⟩), (5, .sq ⟨2,0,2⟩), (2, .sq ⟨2,1,2⟩), (4, .sq ⟨2,1,2⟩), (3, .cut),
  (0, .add ⟨3,2,0⟩), (1, .sq ⟨3,2,1⟩), (2, .sq ⟨3,2,2⟩), (3, .sq ⟨3,1,2⟩), (4, .sq ⟨3,0,2⟩),
  (5, .sq ⟨3,0,1⟩), (6, .sq ⟨3,0,0⟩), (2, .add ⟨4,2,1⟩), (3, .sq ⟨4,2,2⟩), (1, .sq ⟨4,2,0⟩),
  (4, .sq ⟨4,1,2⟩), (5, .sq ⟨4,0,2⟩), (6, .sq ⟨4,0,1⟩), (5, .sq ⟨4,1,1⟩), (4, .sq ⟨4,2,1⟩),
  (3, .cut), (5, .sq ⟨4,0,0⟩), (4, .sq ⟨4,1,0⟩), (3, .sq ⟨4,2,0⟩), (2, .cut),
  (11, .add ⟨0,1,3⟩), (12, .sq ⟨0,0,3⟩), (10, .sq ⟨0,2,3⟩), (13, .sq ⟨1,0,3⟩), (14, .sq ⟨2,0,3⟩),
  (15, .sq ⟨2,1,3⟩), (16, .sq ⟨2,2,3⟩), (17, .add ⟨2,3,3⟩), (18, .sq ⟨2,3,0⟩), (15, .add ⟨2,0,4⟩),
  (16, .sq ⟨2,1,4⟩), (14, .sq ⟨1,0,4⟩), (13, .sq ⟨0,0,4⟩), (17, .sq ⟨2,2,4⟩), (18, .sq ⟨2,3,4⟩),
  (15, .sq ⟨1,1,4⟩), (12, .sq ⟨0,1,4⟩), (14, .sq ⟨0,1,4⟩), (13, .cut), (11, .sq ⟨0,2,4⟩),
  (12, .sq ⟨1,2,4⟩), (14, .sq ⟨1,2,4⟩), (13, .cut), (13, .sq ⟨1,3,4⟩), (12, .sq ⟨0,3,4⟩),
  (11, .sq ⟨0,3,3⟩), (10, .sq ⟨0,3,0⟩), (13, .add ⟨0,4,4⟩), (14, .sq ⟨1,4,4⟩), (12, .sq ⟨0,4,3⟩),
  (13, .sq ⟨1,4,3⟩), (11, .sq ⟨0,4,0⟩), (12, .sq ⟨1,4,0⟩), (15, .sq ⟨2,4,4⟩), (14, .sq ⟨2,4,3⟩),
  (16, .sq ⟨2,4,3⟩), (15, .cut), (15, .sq ⟨2,4,0⟩), (14, .sq ⟨1,4,0⟩), (13, .cut),
  (10, .add ⟨0,2,5⟩), (11, .sq ⟨0,3,5⟩), (9, .sq ⟨1,2,5⟩), (12, .sq ⟨0,4,5⟩), (13, .sq ⟨1,4,5⟩),
  (8, .sq ⟨2,2,5⟩), (14, .sq ⟨2,4,5⟩), (7, .sq ⟨2,1,5⟩), (6, .sq ⟨2,0,5⟩), (5, .sq ⟨3,0,5⟩),
  (4, .sq ⟨4,0,5⟩), (3, .sq ⟨4,1,5⟩), (2, .sq ⟨4,2,5⟩), (5, .add ⟨4,0,6⟩), (6, .sq ⟨3,0,6⟩),
  (7, .sq ⟨2,0,6⟩), (4, .sq ⟨4,1,6⟩), (5, .sq ⟨3,1,6⟩), (3, .sq ⟨4,2,6⟩), (8, .sq ⟨2,1,6⟩),
  (7, .sq ⟨3,1,6⟩), (6, .cut), (4, .sq ⟨3,2,6⟩), (7, .sq ⟨2,2,6⟩), (6, .sq ⟨3,2,6⟩),
  (5, .cut), (6, .sq ⟨1,2,6⟩), (7, .sq ⟨0,2,6⟩), (8, .sq ⟨0,3,6⟩), (9, .sq ⟨0,4,6⟩),
  (7, .sq ⟨1,3,6⟩), (10, .sq ⟨1,4,6⟩), (9, .sq ⟨1,3,6⟩), (8, .cut), (6, .sq ⟨2,3,6⟩),
  (9, .sq ⟨2,4,6⟩), (8, .sq ⟨2,3,6⟩), (7, .cut), (5, .sq ⟨3,3,6⟩), (6, .sq ⟨3,4,6⟩),
  (4, .sq ⟨4,3,6⟩), (7, .sq ⟨3,4,5⟩), (3, .sq ⟨4,3,5⟩), (8, .sq ⟨3,4,0⟩), (2, .sq ⟨4,3,0⟩),
  (9, .sq ⟨3,3,0⟩), (5, .sq ⟨4,4,6⟩), (4, .sq ⟨4,4,5⟩), (6, .sq ⟨4,4,5⟩), (5, .cut),
  (3, .sq ⟨4,4,0⟩), (5, .sq ⟨4,4,0⟩), (4, .cut), (4, .sq ⟨4,3,0⟩), (3, .cut),
  (2, .sq ⟨3,2,0⟩), (1, .cut), (0, .sq ⟨2,3,0⟩), (1, .cut), (0, .cut)]

theorem recipe_works : run start recipe (lapA ++ lapA) = some [] := by decide!

/-- Two laps around A can be deformed to standing still. -/
theorem two_laps : Homotopic Step Legal start (lapA ++ lapA) [] := run_sound recipe_works

end ThreeRooms
