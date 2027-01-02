-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A sealed block of loose balls that is only tilted. One lemma of an unfinished proof.

The design is in tilt_memory.md. One ball, the walker, stands at a place in a program. Every other
ball holds one bit on its own track. A tilt moves all balls at once. An instruction sets a bit, tests
a bit, or lets the player choose.

What is proved:

* `stay`. While the walker is not at the exit of an instruction, every tilt in any of the six
  directions keeps the place in the program and the memory. So wrong tilts do no harm.

What is not proved. What happens at an exit, that every instruction can be completed, and the theorem
about whole puzzles. The distances between tracks are built into the definitions of `walk` and `holds`
and are not derived from a drawing in space. Lean 4.12, core only.
-/
namespace TiltMemory

/-! ## 1. Tilts, balls and places -/

inductive Dir | xp | xm | yp | ym | zp | zm
  deriving DecidableEq, Repr

def Dir.opp : Dir → Dir
  | .xp => .xm | .xm => .xp | .yp => .ym | .ym => .yp | .zp => .zm | .zm => .zp

inductive Col | L | J | R
  deriving DecidableEq, Repr

structure Bit where
  low : Bool
  col : Col
  deriving DecidableEq, Repr

inductive Instr (P B : Type) where
  | set (v : Bool) (b : B) (next : P)
  | test (b : B) (next : Bool → P)
  | choose (next : Bool → P)

inductive Spot where
  | hall (right : Bool)
  | beside | ahead | fallen
  | stop (hit : Bool)
  | wire (exit : Bool) (corner : Nat)
  deriving DecidableEq, Repr

structure Block (P B : Type) where
  code : P → Instr P B
  len : P → Bool → Nat
  turn : P → Bool → Nat → Dir

structure St (P B : Type) where
  pc : P
  spot : Spot
  mem : B → Bit

variable {P B : Type} [DecidableEq B]

def exitDir : Instr P B → Bool → Dir
  | .set _ _ _, _ => .xp
  | .test _ _, _ => .xm
  | .choose _, false => .ym
  | .choose _, true => .yp

def origin : Instr P B → Bool → Spot
  | .set _ _ _, _ => .fallen
  | .test _ _, e => .stop e
  | .choose _, e => .hall e

def goal : Instr P B → Bool → P
  | .set _ _ q, _ => q
  | .test _ q, e => q e
  | .choose q, e => q e

def side : Bool → Col
  | true => .R
  | false => .L

def inward : Bool → Dir
  | true => .yp
  | false => .ym

def fall : Bool → Dir
  | true => .zm
  | false => .zp

/-- Where the walker comes to rest after one tilt. -/
def walk (k : Block P B) (s : St P B) (d : Dir) : P × Spot :=
  match s.spot with
  | .hall r =>
    if d = .xp then (s.pc, .hall true)
    else if d = .xm then (s.pc, .hall false)
    else match k.code s.pc with
      | .set v _ _ => if r = false ∧ d = inward v then (s.pc, .beside) else (s.pc, .hall r)
      | .test b _ =>
        if r = true ∧ d = .yp then (s.pc, .stop (decide (s.mem b = ⟨true, .R⟩)))
        else (s.pc, .hall r)
      | .choose _ => if d = exitDir (k.code s.pc) r then (s.pc, .wire r 0) else (s.pc, .hall r)
  | .beside =>
    match k.code s.pc with
      | .set v _ _ =>
        if d = .xp then (s.pc, .ahead)
        else if d = (inward v).opp then (s.pc, .hall false)
        else (s.pc, .beside)
      | _ => (s.pc, .beside)
  | .ahead =>
    match k.code s.pc with
      | .set v _ _ =>
        if d = .xm then (s.pc, .beside)
        else if d = fall v then (s.pc, .fallen)
        else (s.pc, .ahead)
      | _ => (s.pc, .ahead)
  | .fallen =>
    match k.code s.pc with
      | .set v _ _ =>
        if d = .xp then (s.pc, .wire false 0)
        else if d = (fall v).opp then (s.pc, .ahead)
        else (s.pc, .fallen)
      | _ => (s.pc, .fallen)
  | .stop h =>
    if d = .xm then (s.pc, .wire h 0)
    else if d = .ym then (s.pc, .hall true)
    else (s.pc, .stop h)
  | .wire e i =>
    if i < k.len s.pc e then
      if d = k.turn s.pc e i then (s.pc, .wire e (i + 1))
      else if i = 0 then
        if d = (exitDir (k.code s.pc) e).opp then (s.pc, origin (k.code s.pc) e)
        else (s.pc, .wire e i)
      else if d = (k.turn s.pc e (i - 1)).opp then (s.pc, .wire e (i - 1))
      else (s.pc, .wire e i)
    else
      if d = .xp then (goal (k.code s.pc) e, .hall true)
      else if d = .xm then (goal (k.code s.pc) e, .hall false)
      else if d = (k.turn s.pc e (i - 1)).opp then (s.pc, .wire e (i - 1))
      else (s.pc, .wire e i)

/-- Does the walker hold ball `b` at the shaft under a tilt `+x`? -/
def holds (c : Instr P B) (sp : Spot) (b : B) (x : Bit) : Bool :=
  match c with
  | .set v t _ =>
    (decide (sp = .beside) || decide (sp = .ahead)) &&
      (decide (b = t) && (decide (x.low = !v) && decide (x.col ≠ .R)))
  | _ => false

/-- Where a bit ball comes to rest after one tilt. -/
def roll (d : Dir) (held : Bool) (x : Bit) : Bit :=
  match d with
  | .xp => if held then ⟨x.low, .J⟩ else ⟨x.low, .R⟩
  | .xm => ⟨x.low, .L⟩
  | .zp => if x.col = .J then ⟨false, .J⟩ else x
  | .zm => if x.col = .J then ⟨true, .J⟩ else x
  | _ => x

/-- One tilt of the whole block: every ball runs until it is stopped. -/
def tilt (k : Block P B) (s : St P B) (d : Dir) : St P B :=
  { pc := (walk k s d).1
    spot := (walk k s d).2
    mem := fun b => roll d (holds (k.code s.pc) s.spot b (s.mem b)) (s.mem b) }

def tilts (k : Block P B) (s : St P B) : List Dir → St P B
  | [] => s
  | d :: ds => tilts k (tilt k s d) ds

/-- The bends of the wires are real bends. -/
structure Bends (k : Block P B) : Prop where
  pos : ∀ p e, 0 < k.len p e
  first : ∀ p e, (exitDir (k.code p) e).opp ≠ k.turn p e 0
  next : ∀ p e i, (k.turn p e i).opp ≠ k.turn p e (i + 1)
  last : ∀ p e, (k.turn p e (k.len p e - 1)).opp ≠ .xp ∧ (k.turn p e (k.len p e - 1)).opp ≠ .xm

/-! ## 2. The program that the block carries out -/

def put (m : B → Bool) (t : B) (v : Bool) : B → Bool := fun b => if b = t then v else m b

inductive Does (k : Block P B) : P → (B → Bool) → P → (B → Bool) → Prop
  | set {p m v t q} : k.code p = .set v t q → Does k p m q (put m t v)
  | test {p m t n} : k.code p = .test t n → Does k p m (n (m t)) m
  | choose {p m n} (e : Bool) : k.code p = .choose n → Does k p m (n e) m

def calm (m : B → Bool) (mem : B → Bit) (b : B) : Prop :=
  (mem b).low = m b ∧ (mem b).col ≠ .J

/-- What is known about the balls when the walker stands at a spot. -/
def Ok (c : Instr P B) (sp : Spot) (m : B → Bool) (mem : B → Bit) : Prop :=
  match c with
  | .set v t _ => (∀ b, b ≠ t → calm m mem b) ∧
    match sp with
    | .hall r => (mem t).col = side r ∧ ((mem t).low = m t ∨ (mem t).low = v)
    | .beside => (mem t).col = .L ∧ ((mem t).low = m t ∨ (mem t).low = v)
    | .ahead => ((mem t).low = v ∧ (mem t).col ≠ .J) ∨ ((mem t).low = !v ∧ m t = !v ∧ (mem t).col = .J)
    | .fallen => (mem t).low = v ∧ ((mem t).col = .J → m t = !v)
    | .stop _ => False
    | .wire e _ => e = false ∧ (mem t).low = v ∧ (mem t).col ≠ .J
  | .test t _ => (∀ b, calm m mem b) ∧
    match sp with
    | .hall r => (mem t).col = side r
    | .stop h => m t = h ∧ (mem t).col = .R
    | .wire e _ => m t = e
    | _ => False
  | .choose _ => (∀ b, calm m mem b) ∧
    match sp with
    | .hall _ => True
    | .wire _ _ => True
    | _ => False

structure Rel (k : Block P B) (s : St P B) (p : P) (m : B → Bool) : Prop where
  pc : s.pc = p
  ok : Ok (k.code p) s.spot m s.mem
  len : ∀ e i, s.spot = .wire e i → i ≤ k.len p e

def AtDoor (k : Block P B) (s : St P B) (d : Dir) : Prop :=
  (d = .xp ∨ d = .xm) ∧ ∃ e, s.spot = .wire e (k.len s.pc e)

omit [DecidableEq B] in
theorem calm_roll {m : B → Bool} {mem : B → Bit} {b : B} (d : Dir) (h : calm m mem b) :
    calm m (fun b => roll d false (mem b)) b := by
  obtain ⟨h1, h2⟩ := h
  cases d <;> simp [calm, roll, h1, h2]

theorem holds_other {c : Instr P B} {sp : Spot} {b : B} {x : Bit}
    (h : ∀ v t q, c = .set v t q → b ≠ t) : holds c sp b x = false := by
  cases c with
  | set v t q => simp [holds, h v t q rfl]
  | test _ _ => rfl
  | choose _ => rfl

/-- From a corner of a wire the walker goes to a corner of the same wire or back
to the spot where the wire begins, unless it goes through the door. -/
theorem wire_place (k : Block P B) (pc : P) (e : Bool) (i : Nat) (mem : B → Bit) (d : Dir)
    (hi : i ≤ k.len pc e) (hd : ¬ AtDoor k ⟨pc, .wire e i, mem⟩ d) :
    (tilt k ⟨pc, .wire e i, mem⟩ d).pc = pc ∧
      ((tilt k ⟨pc, .wire e i, mem⟩ d).spot = origin (k.code pc) e ∨
        ∃ j, j ≤ k.len pc e ∧ (tilt k ⟨pc, .wire e i, mem⟩ d).spot = .wire e j) := by
  by_cases h1 : i < k.len pc e
  · by_cases h2 : d = k.turn pc e i
    · exact ⟨by simp [tilt, walk, h1, h2], .inr ⟨i + 1, h1, by simp [tilt, walk, h1, h2]⟩⟩
    · by_cases h3 : i = 0
      · by_cases h4 : d = (exitDir (k.code pc) e).opp
        · subst h3
          have h5 : (exitDir (k.code pc) e).opp ≠ k.turn pc e 0 := fun x => h2 (h4.trans x)
          exact ⟨by simp [tilt, walk, h1, h4, h5], .inl (by simp [tilt, walk, h1, h4, h5])⟩
        · subst h3
          exact ⟨by simp [tilt, walk, h1, h2, h4], .inr ⟨0, hi, by simp [tilt, walk, h1, h2, h4]⟩⟩
      · by_cases h4 : d = (k.turn pc e (i - 1)).opp
        · exact ⟨by simp only [tilt, walk, h1, h2, h3, if_true, if_false, if_pos h4],
            .inr ⟨i - 1, by omega, by simp only [tilt, walk, h1, h2, h3, if_true, if_false, if_pos h4]⟩⟩
        · exact ⟨by simp [tilt, walk, h1, h2, h3, h4], .inr ⟨i, hi, by simp [tilt, walk, h1, h2, h3, h4]⟩⟩
  · have h5 : i = k.len pc e := by omega
    have hp : d ≠ .xp := fun h => hd ⟨.inl h, e, by rw [h5]⟩
    have hm : d ≠ .xm := fun h => hd ⟨.inr h, e, by rw [h5]⟩
    by_cases h4 : d = (k.turn pc e (i - 1)).opp
    · exact ⟨by simp only [tilt, walk, h1, hp, hm, if_false, if_pos h4],
        .inr ⟨i - 1, by omega, by simp only [tilt, walk, h1, hp, hm, if_false, if_pos h4]⟩⟩
    · exact ⟨by simp [tilt, walk, h1, hp, hm, h4], .inr ⟨i, hi, by simp [tilt, walk, h1, hp, hm, h4]⟩⟩

/-- The walker only leaves a wire backwards by the tilt against its first direction. -/
theorem wire_back (k : Block P B) (pc : P) (e : Bool) (i : Nat) (mem : B → Bit) (d : Dir)
    (hi : i ≤ k.len pc e) (hd : ¬ AtDoor k ⟨pc, .wire e i, mem⟩ d) :
    (tilt k ⟨pc, .wire e i, mem⟩ d).spot = origin (k.code pc) e →
      d = (exitDir (k.code pc) e).opp := by
  intro h
  have no : ∀ j, origin (k.code pc) e ≠ .wire e j := by
    intro j; cases k.code pc <;> simp [origin]
  by_cases h1 : i < k.len pc e
  · by_cases h2 : d = k.turn pc e i
    · exact absurd (h.symm.trans (by simp [tilt, walk, h1, h2])) (no (i + 1))
    · by_cases h3 : i = 0
      · by_cases h4 : d = (exitDir (k.code pc) e).opp
        · exact h4
        · subst h3
          exact absurd (h.symm.trans (by simp [tilt, walk, h1, h2, h4])) (no 0)
      · by_cases h4 : d = (k.turn pc e (i - 1)).opp
        · exact absurd (h.symm.trans (by simp only [tilt, walk, h1, h2, h3, if_true, if_false, if_pos h4])) (no (i - 1))
        · exact absurd (h.symm.trans (by simp [tilt, walk, h1, h2, h3, h4])) (no i)
  · have h5 : i = k.len pc e := by omega
    have hp : d ≠ .xp := fun h => hd ⟨.inl h, e, by rw [h5]⟩
    have hm : d ≠ .xm := fun h => hd ⟨.inr h, e, by rw [h5]⟩
    by_cases h4 : d = (k.turn pc e (i - 1)).opp
    · exact absurd (h.symm.trans (by simp only [tilt, walk, h1, hp, hm, if_false, if_pos h4])) (no (i - 1))
    · exact absurd (h.symm.trans (by simp [tilt, walk, h1, hp, hm, h4])) (no i)

theorem hv_eq {B : Type} (m : B → Bool) (t : B) (x : Bit) (h : x = ⟨m t, Col.R⟩) :
    decide (x = ⟨true, Col.R⟩) = m t := by
  subst h; cases m t <;> decide

/-- Inside one instruction every tilt keeps what is known. -/
theorem stay (k : Block P B) (s : St P B) (d : Dir) (p : P) (m : B → Bool)
    (h : Rel k s p m) (hd : ¬ AtDoor k s d) : Rel k (tilt k s d) p m := by
  obtain ⟨pc, sp, mem⟩ := s
  obtain ⟨rfl, ok, len⟩ := h
  simp only at ok len
  cases hc : k.code pc with
  | set v t q =>
    rw [hc] at ok
    obtain ⟨others, ok⟩ := ok
    have others' : ∀ b, b ≠ t → calm m (tilt k ⟨pc, sp, mem⟩ d).mem b := by
      intro b hb
      have : holds (k.code pc) sp b (mem b) = false :=
        holds_other (fun v' t' q' e => by rw [hc] at e; injection e with _ e2 _; rw [← e2]; exact hb)
      have h2 := calm_roll d (others b hb)
      simp only [calm, tilt, this]
      exact h2
    cases sp with
    | hall r =>
      cases r <;> cases v <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc, inward], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, inward, side, roll, holds]
    | beside =>
      cases v <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc, inward, Dir.opp], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, inward, Dir.opp, side, roll, holds] <;>
        (try (cases hm : (mem t).low <;> simp_all))
    | ahead =>
      cases v <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc, fall, Dir.opp], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, fall, Dir.opp, side, roll, holds] <;>
        (try (rcases ok with ok | ok <;> simp_all))
    | fallen =>
      cases v <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc, fall, Dir.opp], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, fall, Dir.opp, side, roll, holds] <;>
        (try (by_cases hj : (mem t).col = .J <;> simp_all))
    | stop h => exact absurd ok id
    | wire e i =>
      obtain ⟨rfl, hl, hj⟩ := ok
      have hi := len false i rfl
      have keep : ((tilt k ⟨pc, .wire false i, mem⟩ d).mem t).low = v ∧
          ((tilt k ⟨pc, .wire false i, mem⟩ d).mem t).col ≠ .J := by
        cases d <;> simp [tilt, holds, hc, roll, hl, hj]
      have place : (tilt k ⟨pc, .wire false i, mem⟩ d).pc = pc ∧
          ((tilt k ⟨pc, .wire false i, mem⟩ d).spot = .fallen ∨
            ∃ j, j ≤ k.len pc false ∧
              (tilt k ⟨pc, .wire false i, mem⟩ d).spot = .wire false j) := by
        simpa [hc, origin] using wire_place k pc false i mem d hi hd
      refine ⟨place.1, ?_, ?_⟩
      · rcases place.2 with h2 | ⟨j, _, h2⟩
        · rw [hc, h2]; exact ⟨others', keep.1, fun e => absurd e keep.2⟩
        · rw [hc, h2]; exact ⟨others', rfl, keep⟩
      · intro e' i' h3
        rcases place.2 with h2 | ⟨j, hj', h2⟩
        · rw [h2] at h3; cases h3
        · rw [h2] at h3; cases h3; exact hj'
  | test t n =>
    rw [hc] at ok
    obtain ⟨all, ok⟩ := ok
    have all' : ∀ b, calm m (tilt k ⟨pc, sp, mem⟩ d).mem b := by
      intro b
      have h2 := calm_roll d (all b)
      simp only [calm, tilt, hc, holds]
      exact h2
    cases sp with
    | hall r =>
      have h1 := (all t).1
      cases r <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, side, roll, holds] <;>
        (have hm : mem t = ⟨m t, Col.R⟩ := by
          cases hh : mem t
          rw [hh] at h1 ok
          simp only at h1 ok
          rw [h1, ok]
         rw [hv_eq m t (mem t) hm])
    | beside => exact absurd ok id
    | ahead => exact absurd ok id
    | fallen => exact absurd ok id
    | stop h =>
      cases d <;>
        refine ⟨by simp [tilt, walk, hc], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, side, roll, holds]
    | wire e i =>
      have hi := len e i rfl
      have place := wire_place k pc e i mem d hi hd
      refine ⟨place.1, ?_, ?_⟩
      · by_cases hx : d = .xp
        · have hr : ((tilt k ⟨pc, .wire e i, mem⟩ d).mem t).col = .R := by
            subst hx; simp [tilt, holds, hc, roll]
          rcases place.2 with h2 | ⟨j, _, h2⟩
          · rw [hc, h2, hc]; exact ⟨all', ok, hr⟩
          · rw [hc, h2]; exact ⟨all', ok⟩
        · have h3 := wire_back k pc e i mem d hi hd
          rcases place.2 with h2 | ⟨j, _, h2⟩
          · exfalso
            rw [h2, hc] at h3
            simp [origin, exitDir, Dir.opp] at h3
            exact hx h3
          · rw [hc, h2]; exact ⟨all', ok⟩
      · intro e' i' h3
        rcases place.2 with h2 | ⟨j, hj', h2⟩
        · rw [h2, hc] at h3; cases h3
        · rw [h2] at h3; cases h3; exact hj'
  | choose n =>
    rw [hc] at ok
    obtain ⟨all, ok⟩ := ok
    have all' : ∀ b, calm m (tilt k ⟨pc, sp, mem⟩ d).mem b := by
      intro b
      have h2 := calm_roll d (all b)
      simp only [calm, tilt, hc, holds]
      exact h2
    cases sp with
    | hall r =>
      cases r <;> cases d <;>
        refine ⟨by simp [tilt, walk, hc, exitDir], ?_, ?_⟩ <;>
        simp_all [tilt, walk, hc, Ok, exitDir]
    | beside => exact absurd ok id
    | ahead => exact absurd ok id
    | fallen => exact absurd ok id
    | stop h => exact absurd ok id
    | wire e i =>
      have hi := len e i rfl
      have place := wire_place k pc e i mem d hi hd
      refine ⟨place.1, ?_, ?_⟩
      · rcases place.2 with h2 | ⟨j, _, h2⟩
        · rw [hc, h2, hc]; exact ⟨all', trivial⟩
        · rw [hc, h2]; exact ⟨all', trivial⟩
      · intro e' i' h3
        rcases place.2 with h2 | ⟨j, hj', h2⟩
        · rw [h2, hc] at h3; cases h3
        · rw [h2] at h3; cases h3; exact hj'

end TiltMemory
