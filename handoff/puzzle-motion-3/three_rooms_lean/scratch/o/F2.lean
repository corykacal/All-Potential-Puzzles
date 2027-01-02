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

#eval "before isRoom"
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

#eval "before places"
def places : List Track := [.hub, .half 0, .half 1, .half 2, .full 0, .full 1, .full 2]

#eval "before everywhere"
def everywhere (f : Nat → Nat → Track → Bool) : Bool :=
  places.all fun h => (List.range 5).all fun y => (List.range 5).all fun x => f x y h

set_option maxRecDepth 20000 in
theorem even_everywhere : everywhere even = true := by sorry

#eval "before place_mem"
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

#eval "before even_at"
theorem even_at {x y : Nat} {h : Track} (l : legal3 ⟨x, y, h⟩ = true) : even x y h = true := by
  obtain ⟨hx, hy, hh⟩ := place_mem l
  have k := List.all_eq_true.1 even_everywhere h hh
  have k := List.all_eq_true.1 k y (List.mem_range.2 hy)
  exact List.all_eq_true.1 k x (List.mem_range.2 hx)

#eval "before red_right"
theorem red_right (x y : Nat) (h : Track) : red ⟨x, y, h⟩ ⟨x+1, y, h⟩ = redAcross h x y := by
  unfold red; exact if_pos rfl
#eval "before red_left"
theorem red_left (x y : Nat) (h : Track) : red ⟨x+1, y, h⟩ ⟨x, y, h⟩ = redAcross h x y := by
  unfold red; rw [if_neg (by show ¬ x+1+1 = x; omega)]; exact if_pos rfl
#eval "before red_up"
theorem red_up (x y : Nat) (h : Track) : red ⟨x, y, h⟩ ⟨x, y+1, h⟩ = redUp h x y := by
  unfold red; rw [if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ x+1 = x; omega)]; exact if_pos rfl
#eval "before red_down"
theorem red_down (x y : Nat) (h : Track) : red ⟨x, y+1, h⟩ ⟨x, y, h⟩ = redUp h x y := by
  unfold red
  rw [if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ x+1 = x; omega), if_neg (by show ¬ y+1+1 = y; omega)]
  exact if_pos rfl
#eval "before red_slide"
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

#eval "before sameTrack"
def sameTrack : Track → Track → Bool
  | .hub, .hub => true
  | .half i, .half j => Nat.beq i j
  | .full i, .full j => Nat.beq i j
  | _, _ => false

#eval "before slides"
def slides : Track → Track → Bool
  | .hub, .half _ => true
  | .half _, .hub => true
  | .half i, .full j => Nat.beq i j
  | .full i, .half j => Nat.beq i j
  | _, _ => false

#eval "before steps3"
def steps3 (p q : Pose) : Bool :=
  (sameTrack p.h q.h && ((Nat.beq p.y q.y && (Nat.beq q.x (p.x+1) || Nat.beq p.x (q.x+1))) ||
    (Nat.beq p.x q.x && (Nat.beq q.y (p.y+1) || Nat.beq p.y (q.y+1))))) ||
  (Nat.beq p.x q.x && Nat.beq p.y q.y && slides p.h q.h)

#eval "before sameTrack_eq"
theorem sameTrack_eq {h k : Track} (e : sameTrack h k = true) : h = k := by
  cases h <;> cases k <;> simp only [sameTrack, Nat.beq_eq, Bool.false_eq_true] at e <;> first | rfl | rw [e]

#eval "before slides_slide"
theorem slides_slide {h k : Track} (e : slides h k = true) : Slide h k := by
  cases h <;> cases k <;> simp only [slides, Nat.beq_eq, Bool.false_eq_true] at e <;> first | (subst e) | skip
  · exact .lift _
  · exact .drop _
  · exact .turn _
  · exact .unturn _

#eval "before steps3_step"
theorem steps3_step {p q : Pose} (e : steps3 p q = true) : Step p q := by
  unfold steps3 at e
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at e
  rcases e with ⟨a, b⟩ | ⟨⟨a, b⟩, c⟩
  · refine .inl ⟨sameTrack_eq a, ?_⟩
    unfold Beside; omega
  · exact .inr ⟨a, b, slides_slide c⟩

#eval "before samePose"
def samePose (p q : Pose) : Bool := Nat.beq p.x q.x && Nat.beq p.y q.y && sameTrack p.h q.h

#eval "before samePose_eq"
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

/-- Do the changes in the list lead from the play to waiting? -/
def leads (c : Pose) : List (Nat × Change) → List Pose → Bool
  | [], [] => true
  | [], _ :: _ => false
  | (i, k) :: ops, α => match act i c k α with
    | some β => leads c ops β
    | none => false

#eval "before here_sound"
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

#eval "before act_sound"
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

#eval "before leads_sound"
theorem leads_sound {c z : Pose} : ∀ {ops : List (Nat × Change)} {α : List Pose}, threeRooms.Play c α z →
    leads c ops α = true → threeRooms.Deforms c α []
  | [], [], _, _ => .refl _ _
  | [], _ :: _, _, h => nomatch h
  | (i, k) :: ops, α, p, h => by
    unfold leads at h
    cases e : act i c k α with
    | none => rw [e] at h; exact nomatch h
    | some β =>
      rw [e] at h
      obtain ⟨a, b⟩ := act_sound p e
      exact a.trans (leads_sound b h)

/-- A list of codes is a legal play from `c` to `d`. -/
def plays (c : Pose) : List Nat → Pose → Bool
  | [], d => legal3 c && samePose c d
  | e :: α, d => legal3 c && steps3 c (pose e) && plays (pose e) α d

#eval "before plays_sound"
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
#eval "before lapB"
def lapB : List Nat := [12, 2, 3, 4, 14, 24, 23, 22]
#eval "before lapC"
def lapC : List Nat := [32, 42, 41, 40, 30, 20, 21, 22]

/-- A list of 140 changes from two laps around A to waiting. It uses 112 squares. -/
def recipe : List (Nat × Change) := [
  (4, .add 100), (5, .sq 101), (3, .sq 110), (6, .sq 102), (2, .sq 120), (1, .sq 121), (0, .sq 122),
  (3, .add 220), (4, .sq 210), (5, .sq 200), (2, .sq 221), (3, .sq 211), (4, .sq 201), (6, .sq 201), (5, .cut),
  (1, .sq 222), (5, .sq 202), (2, .sq 212), (4, .sq 212), (3, .cut), (0, .add 23), (1, .sq 123), (2, .sq 223),
  (3, .sq 213), (4, .sq 203), (5, .sq 103), (6, .sq 3), (2, .add 124), (3, .sq 224), (1, .sq 24), (4, .sq 214),
  (5, .sq 204), (6, .sq 104), (5, .sq 114), (4, .sq 124), (3, .cut), (5, .sq 4), (4, .sq 14), (3, .sq 24),
  (2, .cut), (11, .add 310), (12, .sq 300), (10, .sq 320), (13, .sq 301), (14, .sq 302), (15, .sq 312),
  (16, .sq 322), (17, .add 332), (18, .sq 32), (15, .add 402), (16, .sq 412), (14, .sq 401), (13, .sq 400),
  (17, .sq 422), (18, .sq 432), (15, .sq 411), (12, .sq 410), (14, .sq 410), (13, .cut), (11, .sq 420),
  (12, .sq 421), (14, .sq 421), (13, .cut), (13, .sq 431), (12, .sq 430), (11, .sq 330), (10, .sq 30),
  (13, .add 440), (14, .sq 441), (12, .sq 340), (13, .sq 341), (11, .sq 40), (12, .sq 41), (15, .sq 442),
  (14, .sq 342), (16, .sq 342), (15, .cut), (15, .sq 42), (14, .sq 41), (13, .cut), (10, .add 520),
  (11, .sq 530), (9, .sq 521), (12, .sq 540), (13, .sq 541), (8, .sq 522), (14, .sq 542), (7, .sq 512),
  (6, .sq 502), (5, .sq 503), (4, .sq 504), (3, .sq 514), (2, .sq 524), (5, .add 604), (6, .sq 603),
  (7, .sq 602), (4, .sq 614), (5, .sq 613), (3, .sq 624), (8, .sq 612), (7, .sq 613), (6, .cut), (4, .sq 623),
  (7, .sq 622), (6, .sq 623), (5, .cut), (6, .sq 621), (7, .sq 620), (8, .sq 630), (9, .sq 640), (7, .sq 631),
  (10, .sq 641), (9, .sq 631), (8, .cut), (6, .sq 632), (9, .sq 642), (8, .sq 632), (7, .cut), (5, .sq 633),
  (6, .sq 643), (4, .sq 634), (7, .sq 543), (3, .sq 534), (8, .sq 43), (2, .sq 34), (9, .sq 33), (5, .sq 644),
  (4, .sq 544), (6, .sq 544), (5, .cut), (3, .sq 44), (5, .sq 44), (4, .cut), (4, .sq 34), (3, .cut),
  (2, .sq 23), (1, .cut), (0, .sq 32), (1, .cut), (0, .cut)]

#eval "before laps_play"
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

set_option maxRecDepth 20000 in
theorem recipe_leads : leads ⟨2, 2, .hub⟩ recipe ((lapA ++ lapA).map pose) = true := by sorry

/-- **Two laps around A can be changed into waiting.** -/
theorem two_laps : threeRooms.Deforms threeRooms.base ((lapA ++ lapA).map pose) [] :=
  leads_sound (plays_sound (α := lapA ++ lapA) (d := ⟨2, 2, .hub⟩) (by decide)) recipe_leads

end ThreeRooms
