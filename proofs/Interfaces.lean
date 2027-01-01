prelude
import Init.Core
import Init.Tactics
import Init.Data.Nat.Basic
import Init.Data.List.Basic

/-!
An ordered stage product, a relation between complete records, and
observation-based policies. Products need no identity or commutativity.
Stages m P n denotes a NONEMPTY block of n+1 stages.
-/

namespace Interfaces

universe u v w i j k

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Every source record has a related target record. -/
def Covers (r : X → Y → Prop) (P : X → Prop) (Q : Y → Prop) : Prop :=
  ∀ x, P x → Exists (fun y => Q y ∧ r x y)

theorem Covers.compose {r : X → Y → Prop} {s : Y → Z → Prop} {t : X → Z → Prop}
    {P : X → Prop} {Q : Y → Prop} {V : Z → Prop}
    (comp : ∀ x y z, r x y → s y z → t x z)
    (h : Covers r P Q) (g : Covers s Q V) : Covers t P V :=
  fun x p => Exists.elim (h x p) (fun y a => Exists.elim (g y a.1) (fun z b =>
    ⟨z, b.1, comp x y z a.2 b.2⟩))

/-- The order can express equality, cost bounds, or a behavioral comparison. -/
structure Compatible (m : X → X → X) (r : X → X → Prop) : Prop where
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  refl : ∀ a, r a a
  trans : ∀ a b c, r a b → r b c → r a c
  merge : ∀ a b c d, r a b → r c d → r (m a c) (m b d)

def Pair (m : X → X → X) (P Q : X → Prop) (z : X) : Prop :=
  Exists (fun a => Exists (fun b => P a ∧ Q b ∧ z = m a b))

def Stages (m : X → X → X) (P : X → Prop) : Nat → X → Prop
  | 0 => P
  | n+1 => Pair m P (Stages m P n)

variable {m : X → X → X} {r : X → X → Prop}
variable {P Q U V : X → Prop} {n : Nat}

theorem included (law : Compatible m r) (sub : ∀ x, P x → Q x) : Covers r P Q :=
  fun x h => ⟨x, sub x h, law.refl x⟩

theorem pair_cover (law : Compatible m r) (a : Covers r P Q) (b : Covers r U V) :
    Covers r (Pair m P U) (Pair m Q V) := by
  intro z h
  apply Exists.elim h
  intro x hx
  apply Exists.elim hx
  intro y f
  rw [f.2.2]
  exact Exists.elim (a x f.1) (fun c g => Exists.elim (b y f.2.1) (fun d j =>
    ⟨m c d, ⟨c, d, g.1, j.1, rfl⟩, law.merge x c y d g.2 j.2⟩))

theorem reassoc (law : Compatible m r) (z : X) :
    Pair m (Pair m P Q) U z ↔ Pair m P (Pair m Q U) z := by
  constructor
  case mp =>
    intro h
    apply Exists.elim h
    intro x hx
    apply Exists.elim hx
    intro c f
    apply Exists.elim f.1
    intro a ha
    apply Exists.elim ha
    intro b g
    refine ⟨a, m b c, g.1, ⟨b, c, g.2.1, f.2.1, rfl⟩, ?_⟩
    rw [f.2.2, g.2.2, law.assoc]
  case mpr =>
    intro h
    apply Exists.elim h
    intro a ha
    apply Exists.elim ha
    intro x f
    apply Exists.elim f.2.1
    intro b hb
    apply Exists.elim hb
    intro c g
    refine ⟨m a b, c, ⟨a, b, f.1, g.1, rfl⟩, g.2.1, ?_⟩
    rw [f.2.2, g.2.2, law.assoc]

/-- Expose the last P stage and extend the initial Q block.
Only parentheses move. No factors exchange places. -/
theorem shift (law : Compatible m r) (sub : ∀ x, P x → Q x) (n : Nat) :
    ∀ z, Pair m Q (Stages m P n) z → Pair m (Stages m Q n) P z := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro z h
    apply (reassoc law z).mpr
    apply Exists.elim h
    intro a ha
    apply Exists.elim ha
    intro b f
    refine ⟨a, b, f.1, ih b ?_, f.2.2⟩
    apply Exists.elim f.2.1
    intro c hc
    exact Exists.elim hc (fun d g => ⟨c, d, sub c g.1, g.2⟩)

theorem append (law : Compatible m r) (n : Nat) :
    ∀ z, Pair m (Stages m P n) P z → Stages m P (n+1) z := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro z h
    apply Exists.elim ((reassoc law z).mp h)
    intro a ha
    exact Exists.elim ha (fun b f => ⟨a, b, f.1, ih b f.2.1, f.2.2⟩)

/-- A replacement at one positive length persists at the next length. -/
theorem next_block (law : Compatible m r) (sub : ∀ x, P x → Q x)
    (h : Covers r (Stages m Q n) (Stages m P n)) :
    Covers r (Stages m Q (n+1)) (Stages m P (n+1)) := by
  have idQ : Covers r Q Q := included law (fun _ a => a)
  have idP : Covers r P P := included law (fun _ a => a)
  exact Covers.compose law.trans (pair_cover law idQ h)
    (Covers.compose law.trans (included law (shift law sub n))
      (Covers.compose law.trans (pair_cover law h idP) (included law (append law n))))

theorem all_longer (law : Compatible m r) (sub : ∀ x, P x → Q x)
    (h : Covers r (Stages m Q n) (Stages m P n)) (d : Nat) :
    Covers r (Stages m Q (n+d)) (Stages m P (n+d)) := by
  induction d with
  | zero => exact h
  | succ _ ih => exact next_block law sub ih

/-- The verifier can see the whole record X. A command policy sees only H.
The caller supplies the genuine public decision histories in asks. -/
structure View (X : Type u) (H : Type i) (A : Type j) where
  asks : X → H → A → Prop
  pass : X → Prop

variable {H : Type i} {A : Type j} {J : Type w} {B : Type k}

def Follows (D : View X H A) (π : H → A) (x : X) : Prop :=
  ∀ h a, D.asks x h a → π h = a

def Outcomes (D : View X H A) (P : X → Prop) (π : H → A) (x : X) : Prop :=
  P x ∧ Follows D π x

def Live (D : View X H A) (P : X → Prop) (π : H → A) : Prop :=
  Exists (fun x => Outcomes D P π x)

def Guarantees (D : View X H A) (P : X → Prop) (π : H → A) : Prop :=
  Live D P π ∧ ∀ x, Outcomes D P π x → D.pass x

/-- A reference policy is implemented from concrete public history alone.
Reading back the issued command gives the requested abstract command. -/
structure Adapter (H : Type i) (A : Type j) (J : Type w) (B : Type k) where
  report : H → J
  issue : H → B → A
  read : H → A → B
  recover : ∀ h b, read h (issue h b) = b

def implement (F : Adapter H A J B) (π : J → B) (h : H) : A :=
  F.issue h (π (F.report h))

def Matches (D : View X H A) (E : View Y J B) (F : Adapter H A J B)
    (s : X → Y → Prop) : Prop :=
  ∀ x y, s x y → ∀ j b, E.asks y j b →
    Exists (fun h => Exists (fun a => D.asks x h a ∧ F.report h = j ∧ F.read h a = b))

variable {D : View X H A} {E : View Y J B} {F : Adapter H A J B}
variable {s : X → Y → Prop} {W : Y → Prop}

/-- A single implementation works at all hidden states with the same report. -/
theorem filter (cov : Covers s P W) (agree : Matches D E F s) (π : J → B) :
    Covers s (Outcomes D P (implement F π)) (Outcomes E W π) := by
  intro x h
  apply Exists.elim (cov x h.1)
  intro y g
  refine ⟨y, ⟨g.1, ?_⟩, g.2⟩
  intro j b ask
  apply Exists.elim (agree x y g.2 j b ask)
  intro a ha
  apply Exists.elim ha
  intro c f
  have recover := Eq.trans (F.recover a (π (F.report a))).symm
    (congrArg (F.read a) (h.2 a c f.1))
  rw [f.2.1] at recover
  exact Eq.trans recover f.2.2

/-- One-way cover needs a nonempty concrete outcome set for this policy. -/
theorem transfer (cov : Covers s P W) (agree : Matches D E F s)
    (verdict : ∀ x y, s x y → E.pass y → D.pass x)
    {π : J → B} (live : Live D P (implement F π)) (win : Guarantees E W π) :
    Guarantees D P (implement F π) :=
  ⟨live, fun x h => Exists.elim (filter cov agree π x h)
    (fun y g => verdict x y g.2 (win.2 y g.1))⟩

/-- With the same interface and nested record sets, coverage supplies
nonemptiness in one direction and inclusion supplies it in the other. -/
theorem policy_iff (sub : ∀ x, P x → Q x) (cov : Covers r Q P)
    (asks : ∀ x y, r x y → ∀ h a, D.asks y h a → D.asks x h a)
    (verdict : ∀ x y, r x y → D.pass y → D.pass x)
    (π : H → A) : Guarantees D P π ↔ Guarantees D Q π := by
  have project : Covers r (Outcomes D Q π) (Outcomes D P π) :=
    fun x f => Exists.elim (cov x f.1) (fun y g =>
      ⟨y, ⟨g.1, fun h a q => f.2 h a (asks x y g.2 h a q)⟩, g.2⟩)
  constructor
  case mp =>
    intro win
    refine ⟨?_, fun x f => Exists.elim (project x f)
      (fun y g => verdict x y g.2 (win.2 y g.1))⟩
    exact Exists.elim win.1 (fun x f => ⟨x, sub x f.1, f.2⟩)
  case mpr =>
    intro win
    refine ⟨?_, fun x f => win.2 x ⟨sub x f.1, f.2⟩⟩
    exact Exists.elim win.1 (fun x f => Exists.elim (project x f) (fun y g => ⟨y, g.1⟩))

theorem nested (sub : ∀ x, P x → Q x) (n : Nat) :
    ∀ x, Stages m P n x → Stages m Q n x := by
  induction n with
  | zero => exact sub
  | succ _ ih =>
    intro x h
    exact Exists.elim h (fun a ha => Exists.elim ha (fun b f =>
      ⟨a, b, sub a f.1, ih b f.2.1, f.2.2⟩))

/-- All deterministic guaranteed policies agree at every longer horizon,
including policies that use the full public history. -/
theorem stable_policies (law : Compatible m r) (sub : ∀ x, P x → Q x)
    (cov : Covers r (Stages m Q n) (Stages m P n))
    (asks : ∀ x y, r x y → ∀ h a, D.asks y h a → D.asks x h a)
    (verdict : ∀ x y, r x y → D.pass y → D.pass x)
    (d : Nat) (π : H → A) :
    Guarantees D (Stages m P (n+d)) π ↔ Guarantees D (Stages m Q (n+d)) π :=
  policy_iff (nested sub _) (all_longer law sub cov d) asks verdict π

namespace Updates

variable {S : Type u}

/-- Execute f first. S may carry a register, observations, or a refusal. -/
def join (f g : S → S) : S → S := fun x => g (f x)

def same (f g : S → S) : Prop := ∀ x, f x = g x

theorem compatible : Compatible (join (S := S)) same := by
  constructor
  case assoc => exact fun _ _ _ => rfl
  case refl => exact fun _ _ => rfl
  case trans => exact fun _ _ _ h g x => Eq.trans (h x) (g x)
  case merge =>
    intro a b c d ab cd x
    exact Eq.trans (congrArg c (ab x)) (cd (b x))

/-- Read the complete record from the resulting state. -/
def observe (D : View S H A) (start : S) : View (S → S) H A where
  asks f := D.asks (f start)
  pass f := D.pass (f start)

/-- One replacement working on every input state, including any domain
and history data, suffices for all starts and public decision rules. -/
theorem policies {Small Large : (S → S) → Prop}
    (sub : ∀ f, Small f → Large f)
    (cov : Covers same (Stages join Large n) (Stages join Small n))
    (D : View S H A) (start : S) (d : Nat) (π : H → A) :
    Guarantees (observe D start) (Stages join Small (n+d)) π ↔
    Guarantees (observe D start) (Stages join Large (n+d)) π := by
  apply stable_policies compatible sub cov
  case asks =>
    intro f g fg h a q
    change D.asks (f start) h a
    rw [fg start]
    exact q
  case verdict =>
    intro f g fg q
    change D.pass (f start)
    rw [fg start]
    exact q

/-- From false these updates agree. After an intervening flip they differ. -/
def flip : Bool → Bool
  | false => true
  | true => false

def set : Bool → Bool := fun _ => true

def basic (f : Bool → Bool) : Prop := f = flip

def extended (f : Bool → Bool) : Prop := f = flip ∨ f = set

theorem at_start (f : Bool → Bool) (h : extended f) : f false = true := by
  cases h with
  | inl e => rw [e]; exact rfl
  | inr e => rw [e]; exact rfl

theorem after_two :
    (∀ f, Stages join basic 1 f → f false = false) ∧
    Exists (fun g => Stages join extended 1 g ∧ g false = true) := by
  refine ⟨?_, ⟨join flip set, ⟨flip, set, Or.inl rfl, Or.inr rfl, rfl⟩, rfl⟩⟩
  intro f h
  apply Exists.elim h
  intro a ha
  apply Exists.elim ha
  intro b q
  have ea : a = flip := q.1
  have eb : b = flip := q.2.1
  rw [q.2.2, ea, eb]
  exact rfl

end Updates

namespace Studs

/-- Two studs share the same command. The code records its effect on one bit. -/
inductive Move where
  | rest
  | invert
  | lower
  | raise

def act : Move → Bool → Bool
  | .rest => fun x => x
  | .invert => Updates.flip
  | .lower => fun _ => false
  | .raise => fun _ => true

def opposite : Move → Move
  | .rest => .invert
  | .invert => .rest
  | .lower => .raise
  | .raise => .lower

def thenDo (a : Move) : Move → Move
  | .rest => a
  | .invert => opposite a
  | .lower => .lower
  | .raise => .raise

theorem evaluate (a b : Move) (x : Bool) :
    act (thenDo a b) x = act b (act a x) := by
  cases a <;> cases b <;> cases x <;> rfl

theorem compatible : Compatible thenDo Eq := by
  constructor
  case assoc =>
    intro a b c
    cases c with
    | rest => rfl
    | lower => rfl
    | raise => rfl
    | invert => cases b <;> cases a <;> rfl
  case refl => exact fun _ => rfl
  case trans => exact fun _ _ _ => Eq.trans
  case merge =>
    intro a b c d h g
    rw [h, g]

def sparse (a : Move) : Prop := a ≠ .raise

def full (_ : Move) : Prop := True

theorem distinct :
    thenDo .lower .invert ≠ thenDo .invert .lower := by
  intro h
  cases h

def bothUp (a : Move) : Prop := act a false = true ∧ act a true = true

theorem differs :
    (Exists (fun a => full a ∧ bothUp a)) ∧ (∀ a, sparse a → ¬ bothUp a) := by
  refine ⟨⟨.raise, True.intro, rfl, rfl⟩, ?_⟩
  intro a h g
  cases a with
  | rest => cases g.1
  | invert => cases g.2
  | lower => cases g.1
  | raise => exact h rfl

theorem two (a : Move) : Stages thenDo sparse 1 a := by
  have rest : sparse .rest := fun e => by cases e
  have inv : sparse .invert := fun e => by cases e
  have low : sparse .lower := fun e => by cases e
  cases a with
  | rest => exact ⟨.rest, .rest, rest, rest, rfl⟩
  | invert => exact ⟨.rest, .invert, rest, inv, rfl⟩
  | lower => exact ⟨.rest, .lower, rest, low, rfl⟩
  | raise => exact ⟨.lower, .invert, low, inv, rfl⟩

/-- Every test of the final action alone agrees from two strokes onward. -/
theorem agreement (d : Nat) (a : Move) :
    Stages thenDo sparse (1+d) a ↔ Stages thenDo full (1+d) a := by
  have sub : ∀ x, sparse x → full x := fun _ _ => True.intro
  have cov : Covers Eq (Stages thenDo full 1) (Stages thenDo sparse 1) :=
    fun x _ => ⟨x, two x, rfl⟩
  constructor
  case mp => exact nested sub _ a
  case mpr =>
    intro h
    apply Exists.elim (all_longer compatible sub cov d a h)
    intro y g
    rw [g.2]
    exact g.1

end Studs

namespace Selector

/-- Two buttons, one blank report, one attempt, two possible verdicts. -/
structure Attempt where
  button : Bool
  won : Bool

def view : View Attempt Unit Bool where
  asks x _ b := b = x.button
  pass x := x.won = true

def reliable (x : Attempt) : Prop := x.won = true

def fixed (s : Bool) (x : Attempt) : Prop :=
  (x.button = s ∧ x.won = true) ∨ (x.button ≠ s ∧ x.won = false)

def hidden (x : Attempt) : Prop := Exists (fun s => fixed s x)

def Successful (P : Attempt → Prop) (b : Bool) : Prop :=
  Exists (fun x => P x ∧ x.button = b ∧ view.pass x)

theorem same_success (b : Bool) : Successful reliable b ↔ Successful hidden b :=
  ⟨fun _ => ⟨⟨b, true⟩, ⟨b, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩,
   fun _ => ⟨⟨b, true⟩, rfl, rfl, rfl⟩⟩

theorem each_setting (s : Bool) : Guarantees view (fixed s) (fun _ => s) := by
  refine ⟨⟨⟨s, true⟩, Or.inl ⟨rfl, rfl⟩, fun _ _ h => h.symm⟩, ?_⟩
  intro x h
  cases h.1 with
  | inl g => exact g.2
  | inr g => exact False.elim (g.1 (h.2 () x.button rfl).symm)

theorem other (b : Bool) : Exists (fun s => b ≠ s) := by
  cases b with
  | false => exact ⟨true, fun h => by cases h⟩
  | true => exact ⟨false, fun h => by cases h⟩

theorem separates (π : Unit → Bool) :
    Guarantees view reliable π ∧ ¬ Guarantees view hidden π := by
  refine ⟨⟨⟨⟨π (), true⟩, rfl, fun _ _ h => h.symm⟩, fun _ h => h.1⟩, ?_⟩
  intro win
  apply Exists.elim (other (π ()))
  intro s wrong
  have bad : false = true := win.2 ⟨π (), false⟩
    ⟨⟨s, Or.inr ⟨wrong, rfl⟩⟩, fun _ _ h => h.symm⟩
  cases bad

/-- In the one-decision deterministic setting, neither dimension can
be reduced to a singleton while retaining individual solvability. -/
theorem one_setting (ok : X → A → Prop) (s : X) (only : ∀ x, x = s)
    (solves : ∀ x, Exists (fun a => ok x a)) : Exists (fun a => ∀ x, ok x a) := by
  apply Exists.elim (solves s)
  intro a h
  refine ⟨a, ?_⟩
  intro x
  rw [only x]
  exact h

theorem one_button (ok : X → A → Prop) (a : A) (only : ∀ b, b = a)
    (solves : ∀ x, Exists (fun b => ok x b)) : ∀ x, ok x a := by
  intro x
  apply Exists.elim (solves x)
  intro b h
  rw [only b] at h
  exact h

end Selector

end Interfaces
