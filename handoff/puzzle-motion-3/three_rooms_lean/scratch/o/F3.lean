-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Base
set_option profiler true
set_option profiler.threshold 500
namespace ThreeRooms
open StepGraphs

/-! ## Three rooms by hand

A token stands on a point of a five by five board. At home, which is the hub, it may not enter the
rooms A = (1, 1), B = (3, 1) and C = (1, 3). Three pages AB, AC and BC can be turned while the token
stands on their outline. On a turned page the token may go to every point of the page, rooms
included. Poses and steps are those of a plate and a slider, with another contact rule. -/

/-- The group with two elements. -/
instance parity : Grp Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc' := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul' := by intro a; cases a <;> rfl
  mul_one' := by intro a; cases a <;> rfl
  inv_mul' := by intro a; cases a <;> rfl
  mul_inv' := by intro a; cases a <;> rfl

def isRoom (x y : Nat) : Bool := (Nat.beq x 1 && (Nat.beq y 1 || Nat.beq y 3)) || (Nat.beq x 3 && Nat.beq y 1)

/-- The points of the pages AB, AC and BC, which have the numbers 0, 1 and 2. -/
def onPage : Nat → Nat → Nat → Bool
  | 0, _, y => Nat.ble y 2
  | 1, x, _ => Nat.ble x 2
  | 2, x, y => Nat.ble 2 x || Nat.ble 2 y
  | _, _, _ => false

/-- The points of their outlines. -/
def onOutline : Nat → Nat → Nat → Bool
  | 0, x, y => Nat.ble y 2 && (Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 2)
  | 1, x, y => Nat.ble x 2 && (Nat.beq x 0 || Nat.beq x 2 || Nat.beq y 0 || Nat.beq y 4)
  | 2, x, y => (Nat.ble 2 x || Nat.ble 2 y) && (Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 4 ||
      (Nat.beq x 2 && Nat.ble y 2) || (Nat.beq y 2 && Nat.ble x 2))
  | _, _, _ => false

/-- The contact rule of the small board. -/
def legal3 (p : Pose) : Bool := Nat.ble p.x 4 && Nat.ble p.y 4 && match p.h with
  | .hub => !isRoom p.x p.y
  | .half j => onOutline j p.x p.y
  | .full j => onPage j p.x p.y

/-- The three-room puzzle. The base is the point (2, 2) at home. -/
def threeRooms : Machine where
  Pose := Pose
  Step := Step
  Legal p := legal3 p = true
  base := ⟨2, 2, .hub⟩
  undo := step_symm
  start := rfl

/-! ### The red steps -/

/-- Red steps from `(x, y)` to `(x + 1, y)`. -/
def redAcross (h : Track) (x y : Nat) : Bool :=
  (Nat.beq y 0 && (Nat.beq x 0 || Nat.beq x 3)) || match h with
  | .full 1 => Nat.beq x 0 && Nat.ble 1 y && Nat.ble y 3
  | .full 2 => Nat.beq x 3 && Nat.ble 1 y && Nat.ble y 3
  | _ => false

/-- Red steps from `(x, y)` to `(x, y + 1)`. -/
def redUp (h : Track) (x y : Nat) : Bool :=
  (Nat.beq x 0 && Nat.beq y 3) || match h with
  | .full 0 => Nat.beq y 0 && Nat.ble 1 x && Nat.ble x 3
  | .full 2 => Nat.beq y 3 && Nat.ble 1 x && Nat.ble x 3
  | _ => false

/-- Is a step red? Steps of the slider never are. -/
def red (p q : Pose) : Bool :=
  if p.x + 1 = q.x then redAcross p.h p.x p.y else if q.x + 1 = p.x then redAcross p.h q.x p.y
  else if p.y + 1 = q.y then redUp p.h p.x p.y else if q.y + 1 = p.y then redUp p.h p.x q.y else false

/-- The one finite check. Every unit square has an even number of red sides, and turning a page
keeps the color of every step of the outline. -/
def even (x y : Nat) (h : Track) : Bool :=
  let a := legal3 ⟨x, y, h⟩
  let b := legal3 ⟨x+1, y, h⟩
  let d := legal3 ⟨x, y+1, h⟩
  (!(a && b && d && legal3 ⟨x+1, y+1, h⟩) ||
    xor (xor (redAcross h x y) (redUp h (x+1) y)) (xor (redUp h x y) (redAcross h x (y+1))) == false) &&
  match h with
  | .half j => (!(a && b) || redAcross (.full j) x y == redAcross h x y) && (!(a && d) || redUp (.full j) x y == redUp h x y)
  | _ => true

def places : List Track := [.hub, .half 0, .half 1, .half 2, .full 0, .full 1, .full 2]

def everywhere (f : Nat → Nat → Track → Bool) : Bool :=
  places.all fun h => (List.range 5).all fun y => (List.range 5).all fun x => f x y h

set_option maxRecDepth 20000 in
theorem even_everywhere : everywhere even = true := by decide

theorem place_mem {x y : Nat} {h : Track} (l : legal3 ⟨x, y, h⟩ = true) : x < 5 ∧ y < 5 ∧ h ∈ places := by
  unfold legal3 at l
  simp only [Bool.and_eq_true] at l
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true l.1.1), Nat.lt_succ_of_le (Nat.le_of_ble_eq_true l.1.2), ?_⟩
  have l := l.2
  cases h with
  | hub => exact .head _
  | half j =>
    match j, l with
    | 0, _ => exact .tail _ (.head _)
    | 1, _ => exact .tail _ (.tail _ (.head _))
    | 2, _ => exact .tail _ (.tail _ (.tail _ (.head _)))
    | _+3, l => exact nomatch l
  | full j =>
    match j, l with
    | 0, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    | 1, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    | 2, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    | _+3, l => exact nomatch l

theorem even_at {x y : Nat} {h : Track} (l : legal3 ⟨x, y, h⟩ = true) : even x y h = true := by
  obtain ⟨hx, hy, hh⟩ := place_mem l
  have k := List.all_eq_true.1 even_everywhere h hh
  have k := List.all_eq_true.1 k y (List.mem_range.2 hy)
  exact List.all_eq_true.1 k x (List.mem_range.2 hx)

theorem red_right (x y : Nat) (h : Track) : red ⟨x, y, h⟩ ⟨x+1, y, h⟩ = redAcross h x y := by
  unfold red; exact if_pos rfl
theorem red_left (x y : Nat) (h : Track) : red ⟨x+1, y, h⟩ ⟨x, y, h⟩ = redAcross h x y := by
  unfold red; rw [if_neg (by show ¬ x+1+1 = x; omega)]; exact if_pos rfl
theorem red_up (x y : Nat) (h : Track) : red ⟨x, y, h⟩ ⟨x, y+1, h⟩ = redUp h x y := by
  unfold red; rw [if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ x+1 = x; omega)]; exact if_pos rfl
theorem red_down (x y : Nat) (h : Track) : red ⟨x, y+1, h⟩ ⟨x, y, h⟩ = redUp h x y := by
  unfold red
  rw [if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ y+1+1 = y; omega)]
  exact if_pos rfl
theorem red_slide (x y : Nat) (h k : Track) : red ⟨x, y, h⟩ ⟨x, y, k⟩ = false := by
  unfold red
  rw [if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ y+1 = y; omega)]
  exact if_neg (by show ¬ y+1 = y; omega)

/-- The color of a step of the plate does not change when the slider moves. -/
theorem red_turn {x y x' y' : Nat} {h k : Track} (s : Slide h k) (b : Beside x y x' y')
    (pa : legal3 ⟨x, y, h⟩ = true) (pb : legal3 ⟨x', y', h⟩ = true) (pc : legal3 ⟨x, y, k⟩ = true)
    (pd : legal3 ⟨x', y', k⟩ = true) : red ⟨x, y, h⟩ ⟨x', y', h⟩ = red ⟨x, y, k⟩ ⟨x', y', k⟩ := by
  have half : ∀ {x y x' y' j}, Beside x y x' y' → legal3 ⟨x, y, .half j⟩ = true → legal3 ⟨x', y', .half j⟩ = true →
      red ⟨x, y, .half j⟩ ⟨x', y', .half j⟩ = red ⟨x, y, .full j⟩ ⟨x', y', .full j⟩ := by
    intro x y x' y' j b p q
    have right : ∀ {x y}, legal3 ⟨x, y, .half j⟩ = true → legal3 ⟨x+1, y, .half j⟩ = true →
        redAcross (.half j) x y = redAcross (.full j) x y := by
      intro x y p q
      have e := even_at p
      simp only [even, p, q, Bool.and_eq_true] at e
      exact (eq_of_beq e.2.1).symm
    have up : ∀ {x y}, legal3 ⟨x, y, .half j⟩ = true → legal3 ⟨x, y+1, .half j⟩ = true →
        redUp (.half j) x y = redUp (.full j) x y := by
      intro x y p q
      have e := even_at p
      simp only [even, p, q, Bool.and_eq_true] at e
      exact (eq_of_beq e.2.2).symm
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [red_right, red_right]; exact right p q
    · rw [red_left, red_left]; exact right q p
    · rw [red_up, red_up]; exact up p q
    · rw [red_down, red_down]; exact up q p
  cases s with
  | lift j => rfl
  | drop j => rfl
  | turn j => exact half b pa pb
  | unturn j => exact (half b pc pd).symm

/-- The parity of the red steps is a good label. -/
theorem red_good : Good threeRooms.Step threeRooms.Legal red := by
  refine good_of_units (Legal := threeRooms.Legal) ?_ ?_ ?_
  · rintro ⟨x, y, h⟩ ⟨x', y', k⟩ _ _ s
    have sq : ∀ a : Bool, a * a = 1 := by intro a; cases a <;> rfl
    rcases s with ⟨e, b⟩ | ⟨e1, e2, _⟩
    · have e : h = k := e
      subst e
      rcases b with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> dsimp only at e1 e2 <;> subst e1 <;> subst e2
      · rw [red_right, red_left]; exact sq _
      · rw [red_right, red_left]; exact sq _
      · rw [red_up, red_down]; exact sq _
      · rw [red_up, red_down]; exact sq _
    · have e1 : x = x' := e1
      have e2 : y = y' := e2
      subst e1; subst e2
      rw [red_slide, red_slide]; rfl
  · intro x y h pa pb pc pd
    have e := even_at pa
    have pa : legal3 ⟨x, y, h⟩ = true := pa
    have pb : legal3 ⟨x+1, y, h⟩ = true := pb
    have pc : legal3 ⟨x+1, y+1, h⟩ = true := pc
    have pd : legal3 ⟨x, y+1, h⟩ = true := pd
    simp only [even, pa, pb, pc, pd, Bool.and_eq_true] at e
    have e := e.1
    rw [red_right, red_up, red_up, red_right]
    show xor (redAcross h x y) (redUp h (x+1) y) = xor (redUp h x y) (redAcross h x (y+1))
    revert e
    cases redAcross h x y <;> cases redUp h (x+1) y <;> cases redUp h x y <;> cases redAcross h x (y+1) <;> decide
  · intro x y x' y' h k s b pa pb pc pd
    rw [red_slide, red_slide, red_turn s b pa pb pc pd]
    show xor _ false = xor false _
    cases red ⟨x, y, k⟩ ⟨x', y', k⟩ <;> rfl

/-! ### Checking a list of changes -/

/-- The pose with the code `100 h + 10 y + x`. Here `h = 0` is home, `h = 1, 3, 5` are the half
turned and `h = 2, 4, 6` the fully turned pages AB, AC and BC. -/
def pose (c : Nat) : Pose := ⟨c % 10, c / 10 % 10, match c / 100 with
  | 0 => .hub
  | 1 => .half 0
  | 2 => .full 0
  | 3 => .half 1
  | 4 => .full 1
  | 5 => .half 2
  | _ => .full 2⟩

/-- Go around a square through the pose `c`, delete a step that is undone at once, or insert the
step to the pose `c` and back. -/
inductive Change
  | sq (c : Nat)
  | cut
  | add (c : Nat)

def sameTrack : Track → Track → Bool
  | .hub, .hub => true
  | .half i, .half j => Nat.beq i j
  | .full i, .full j => Nat.beq i j
  | _, _ => false

def slides : Track → Track → Bool
  | .hub, .half _ => true
  | .half _, .hub => true
  | .half i, .full j => Nat.beq i j
  | .full i, .half j => Nat.beq i j
  | _, _ => false

def steps3 (p q : Pose) : Bool :=
  (sameTrack p.h q.h && ((Nat.beq p.y q.y && (Nat.beq q.x (p.x+1) || Nat.beq p.x (q.x+1))) ||
    (Nat.beq p.x q.x && (Nat.beq q.y (p.y+1) || Nat.beq p.y (q.y+1))))) ||
  (Nat.beq p.x q.x && Nat.beq p.y q.y && slides p.h q.h)

theorem sameTrack_eq {h k : Track} (e : sameTrack h k = true) : h = k := by
  cases h <;> cases k <;> simp only [sameTrack, Nat.beq_eq, Bool.false_eq_true] at e <;> first | rfl | rw [e]

theorem slides_slide {h k : Track} (e : slides h k = true) : Slide h k := by
  cases h <;> cases k <;> simp only [slides, Nat.beq_eq, Bool.false_eq_true] at e <;> first | (subst e) | skip
  · exact .lift _
  · exact .drop _
  · exact .turn _
  · exact .unturn _

theorem steps3_step {p q : Pose} (e : steps3 p q = true) : Step p q := by
  unfold steps3 at e
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at e
  rcases e with ⟨a, b⟩ | ⟨⟨a, b⟩, c⟩
  · refine .inl ⟨sameTrack_eq a, ?_⟩
    unfold Beside; omega
  · exact .inr ⟨a, b, slides_slide c⟩

def samePose (p q : Pose) : Bool := Nat.beq p.x q.x && Nat.beq p.y q.y && sameTrack p.h q.h

theorem samePose_eq {p q : Pose} (e : samePose p q = true) : p = q := by
  obtain ⟨x, y, h⟩ := p
  obtain ⟨x', y', k⟩ := q
  simp only [samePose, Bool.and_eq_true, Nat.beq_eq] at e
  obtain ⟨⟨a, b⟩, c⟩ := e
  rw [a, b, sameTrack_eq c]

/-- Carry out a change at the start of a play from `c`. -/
def here (c : Pose) : Change → List Pose → Option (List Pose)
  | .sq f, _ :: e :: α => bif legal3 (pose f) && steps3 c (pose f) && steps3 (pose f) e then some (pose f :: e :: α) else none
  | .cut, _ :: e :: α => bif samePose e c then some α else none
  | .add d, α => bif legal3 (pose d) && steps3 c (pose d) then some (pose d :: c :: α) else none
  | _, _ => none

/-- Carry out a change after `i` steps. -/
def act : Nat → Pose → Change → List Pose → Option (List Pose)
  | 0, c, k, α => here c k α
  | i+1, _, k, d :: α => (act i d k α).map (d :: ·)
  | _+1, _, _, [] => none

/-- Carry out a list of changes. -/
def follow (c : Pose) : List (Nat × Change) → List Pose → Option (List Pose)
  | [], α => some α
  | (i, k) :: ops, α => match act i c k α with
    | some β => follow c ops β
    | none => none

theorem here_sound {c z : Pose} {k : Change} {α β : List Pose} (p : threeRooms.Play c α z) (h : here c k α = some β) :
    threeRooms.Deforms c α β ∧ threeRooms.Play c β z := by
  unfold here at h
  split at h
  · next f d e α =>
    cases t : (legal3 (pose f) && steps3 c (pose f) && steps3 (pose f) e) with
    | false => rw [t] at h; exact nomatch h
    | true =>
      rw [t] at h
      simp only [Bool.and_eq_true] at t
      cases h
      cases p with
      | move pc cd q => cases q with
        | move pd de r =>
          have cf := steps3_step t.1.2
          have fe := steps3_step t.2
          exact ⟨.square _ pd r.first t.1.1 cd de cf fe, .move pc cf (.move t.1.1 fe r)⟩
  · next d e α =>
    cases t : samePose e c with
    | false => rw [t] at h; exact nomatch h
    | true =>
      rw [t] at h
      have e' := samePose_eq t
      subst e'
      cases h
      cases p with
      | move pc cd q => cases q with
        | move pd de r => exact ⟨.back _ pd cd, r⟩
  · next d =>
    cases t : (legal3 (pose d) && steps3 c (pose d)) with
    | false => rw [t] at h; exact nomatch h
    | true =>
      rw [t] at h
      simp only [Bool.and_eq_true] at t
      cases h
      have s := steps3_step t.2
      exact ⟨.symm (.back _ t.1 s), .move p.first s (.move t.1 (step_symm s) p)⟩
  · exact nomatch h

theorem act_sound {z : Pose} {k : Change} : ∀ {i : Nat} {c : Pose} {α β : List Pose}, threeRooms.Play c α z →
    act i c k α = some β → threeRooms.Deforms c α β ∧ threeRooms.Play c β z
  | 0, _, _, _, p, h => here_sound p h
  | i+1, c, [], β, _, h => nomatch h
  | i+1, c, d :: α, β, p, h => by
    cases p with
    | move pc s q =>
      have h : (act i d k α).map (d :: ·) = some β := h
      cases e : act i d k α with
      | none => rw [e] at h; exact nomatch h
      | some γ =>
        rw [e] at h
        cases h
        obtain ⟨a, b⟩ := act_sound q e
        exact ⟨.cons q.first s a, .move pc s b⟩

theorem follow_sound {c z : Pose} : ∀ {ops : List (Nat × Change)} {α β : List Pose}, threeRooms.Play c α z →
    follow c ops α = some β → threeRooms.Deforms c α β
  | [], _, _, _, h => by cases h; exact .refl _ _
  | (i, k) :: ops, α, β, p, h => by
    unfold follow at h
    cases e : act i c k α with
    | none => rw [e] at h; exact nomatch h
    | some γ =>
      rw [e] at h
      obtain ⟨a, b⟩ := act_sound p e
      exact a.trans (follow_sound b h)

/-- A list of codes is a legal play from `c` to `d`. -/
def plays (c : Pose) : List Nat → Pose → Bool
  | [], d => legal3 c && samePose c d
  | e :: α, d => legal3 c && steps3 c (pose e) && plays (pose e) α d

theorem plays_sound : ∀ {α : List Nat} {c d : Pose}, plays c α d = true → threeRooms.Play c (α.map pose) d
  | [], c, d, h => by
    simp only [plays, Bool.and_eq_true] at h
    exact samePose_eq h.2 ▸ .stop h.1
  | e :: α, c, d, h => by
    simp only [plays, Bool.and_eq_true] at h
    exact .move h.1.1 (steps3_step h.1.2) (plays_sound h.2)

/-! ### The laps -/

/-- Once around room A, room B and room C from the point (2, 2). -/
def lapA : List Nat := [21, 20, 10, 0, 1, 2, 12, 22]
def lapB : List Nat := [12, 2, 3, 4, 14, 24, 23, 22]
def lapC : List Nat := [32, 42, 41, 40, 30, 20, 21, 22]

/-- The change with the code `10000 i + 1000 k + c` after `i` steps. Here `k = 0` goes around a square
through the pose `c`, `k = 1` inserts the step to `c` and back, and `k = 2` deletes. -/
def change (m : Nat) : Nat × Change := (m / 10000, match m / 1000 % 10 with
  | 0 => .sq (m % 1000)
  | 1 => .add (m % 1000)
  | _ => .cut)

/-- A list of 140 changes from two laps around A to waiting, in ten parts. It uses 112 squares. -/
def recipe : Nat → List Nat
  | 0 => [41100, 50101, 30110, 60102, 20120, 10121, 122, 31220, 40210, 50200, 20221, 30211, 40201, 60201]
  | 1 => [52000, 10222, 50202, 20212, 40212, 32000, 1023, 10123, 20223, 30213, 40203, 50103, 60003, 21124]
  | 2 => [30224, 10024, 40214, 50204, 60104, 50114, 40124, 32000, 50004, 40014, 30024, 22000, 111310, 120300]
  | 3 => [100320, 130301, 140302, 150312, 160322, 171332, 180032, 151402, 160412, 140401, 130400, 170422, 180432, 150411]
  | 4 => [120410, 140410, 132000, 110420, 120421, 140421, 132000, 130431, 120430, 110330, 100030, 131440, 140441, 120340]
  | 5 => [130341, 110040, 120041, 150442, 140342, 160342, 152000, 150042, 140041, 132000, 101520, 110530, 90521, 120540]
  | 6 => [130541, 80522, 140542, 70512, 60502, 50503, 40504, 30514, 20524, 51604, 60603, 70602, 40614, 50613]
  | 7 => [30624, 80612, 70613, 62000, 40623, 70622, 60623, 52000, 60621, 70620, 80630, 90640, 70631, 100641]
  | 8 => [90631, 82000, 60632, 90642, 80632, 72000, 50633, 60643, 40634, 70543, 30534, 80043, 20034, 90033]
  | _ => [50644, 40544, 60544, 52000, 30044, 50044, 42000, 40034, 32000, 20023, 12000, 32, 12000, 2000]

theorem laps_play : threeRooms.Play threeRooms.base (lapA.map pose) threeRooms.base ∧
    threeRooms.Play threeRooms.base (lapB.map pose) threeRooms.base ∧
    threeRooms.Play threeRooms.base (lapC.map pose) threeRooms.base :=
  ⟨plays_sound (by decide), plays_sound (by decide), plays_sound (by decide)⟩

/-- **One lap around a room can never be changed into waiting.** -/
theorem one_lap : ¬ threeRooms.Deforms threeRooms.base (lapA.map pose) [] ∧
    ¬ threeRooms.Deforms threeRooms.base (lapB.map pose) [] ∧
    ¬ threeRooms.Deforms threeRooms.base (lapC.map pose) [] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (total_deforms red_good h threeRooms.start) (by decide)

/-- All changes of the recipe. -/
def allChanges : List (Nat × Change) := ((List.range 10).bind recipe).map change

set_option maxRecDepth 20000 in
theorem recipe_works : (follow ⟨2, 2, .hub⟩ allChanges ((lapA ++ lapA).map pose)).map List.length = some 0 := by decide

/-- **Two laps around A can be changed into waiting.** -/
theorem two_laps : threeRooms.Deforms threeRooms.base ((lapA ++ lapA).map pose) [] := by
  have w := recipe_works
  cases e : follow ⟨2, 2, .hub⟩ allChanges ((lapA ++ lapA).map pose) with
  | none => rw [e] at w; exact nomatch w
  | some β =>
    rw [e] at w
    have l : β.length = 0 := Option.some.inj w
    rw [List.length_eq_zero.1 l] at e
    exact follow_sound (plays_sound (α := lapA ++ lapA) (d := ⟨2, 2, .hub⟩) (by decide)) e

end ThreeRooms
