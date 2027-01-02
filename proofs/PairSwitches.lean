import PairGates
/-!
Switches with two positions and any number of hidden bars.

* `Settles.meet`: machines on the same switches with separate hidden bars are together exact for
  both rules.
* `Settles.hide`: one more switch can become a hidden bar if every wanted single change is
  possible at some common position of it.
* `ring_settles`: two hidden bars serve "at least one of three literals holds".
* `or_chain`: 3n+2 hidden bars serve n+3 literals. This is not the least number.
* `every_rule`: every set of settings of finitely many switches has an exact machine.
-/

namespace PairGates

universe u v w

section

/-! ## Inputs with two positions and any number of hidden bars -/

/-- A machine whose inputs `V` have the positions off and on, and whose bars `H` are hidden.
The rules are listed by the kinds of the two bars. -/
structure Gate (V H : Type) where
  top : H → Nat
  vv : V → V → Bool → Bool → Prop
  vh : V → H → Bool → Nat → Prop
  hh : H → H → Nat → Nat → Prop

/-- The hidden bars stand legally at `p` while the inputs show `s`. -/
structure Gate.Fits {V H : Type} (G : Gate V H) (s : V → Bool) (p : H → Nat) : Prop where
  low : ∀ h, p h ≤ G.top h
  vv : ∀ v w, v ≠ w → G.vv v w (s v) (s w)
  vh : ∀ v h, G.vh v h (s v) (p h)
  hh : ∀ h k, h ≠ k → G.hh h k (p h) (p k)

/-- Position 1 is on. -/
def up (a : Nat) : Bool := decide (a = 1)

def down (b : Bool) : Nat := if b then 1 else 0

theorem up_down (b : Bool) : up (down b) = b := by cases b <;> rfl

theorem down_up {a : Nat} (h : a ≤ 1) : down (up a) = a := by
  unfold down up
  by_cases e : a = 1
  · simp [e]
  · simp [e]; omega

/-- The gate as a machine of straight bars with pair rules. -/
def Gate.machine {V H : Type} (G : Gate V H) : Machine (V ⊕ H) where
  top
    | .inl _ => 1
    | .inr h => G.top h
  ok
    | .inl v, .inl w, a, b => G.vv v w (up a) (up b)
    | .inl v, .inr h, a, b => G.vh v h (up a) b
    | .inr _, .inl _, _, _ => True
    | .inr h, .inr k, a, b => G.hh h k a b

/-- The player watches the inputs. -/
def front (V H : Type) : View V (V ⊕ H) where
  bar := .inl
  on _ := up
  apart _ _ h := Sum.inl.inj h

/-- Hidden bars move one at a time while the inputs rest. -/
inductive Shift {H : Type} (F : (H → Nat) → Prop) : (H → Nat) → (H → Nat) → Prop where
  | stop (p) : Shift F p p
  | step {p q r h} : F p → F q → Slide h p q → Shift F q r → Shift F p r

/-- The three conditions for a gate. -/
structure Settles {V H : Type} (G : Gate V H) (A : (V → Bool) → Prop) : Prop where
  sound : ∀ {s p}, G.Fits s p → A s
  full : ∀ {s}, A s → ∃ p, G.Fits s p
  joined : ∀ {s p q}, G.Fits s p → G.Fits s q → Shift (G.Fits s) p q
  exits : ∀ {s t v}, A s → A t → Flip v s t → ∃ p, G.Fits s p ∧ G.Fits t p

variable {V H K : Type} {G : Gate V H} {A B : (V → Bool) → Prop} {s t : V → Bool}

/-- Inputs and hidden bars together. -/
def pose (s : V → Bool) (p : H → Nat) : V ⊕ H → Nat
  | .inl v => down (s v)
  | .inr h => p h

theorem pose_read (s : V → Bool) (p : H → Nat) : (front V H).read (pose s p) = s := by
  funext v; exact up_down _

theorem pose_legal {p : H → Nat} : G.machine.Legal (pose s p) ↔ G.Fits s p := by
  constructor
  · intro h
    refine ⟨fun h' => h.low (.inr h'),?_,?_,?_⟩
    · intro v w ne
      have := h.fit (.inl v) (.inl w) (fun e => ne (Sum.inl.inj e))
      have e : G.vv v w (up (down (s v))) (up (down (s w))) := this
      rwa [up_down,up_down] at e
    · intro v k
      have := h.fit (.inl v) (.inr k) (fun e => nomatch e)
      have e : G.vh v k (up (down (s v))) (p k) := this
      rwa [up_down] at e
    · intro h' k ne
      exact h.fit (.inr h') (.inr k) (fun e => ne (Sum.inr.inj e))
  · intro h
    constructor
    · intro i
      cases i with
      | inl v => show down (s v) ≤ 1; unfold down; split <;> omega
      | inr k => exact h.low k
    · intro i j ne
      cases i with
      | inl v => cases j with
        | inl w =>
          show G.vv v w (up (down (s v))) (up (down (s w)))
          rw [up_down,up_down]; exact h.vv v w (fun e => ne (congrArg _ e))
        | inr k =>
          show G.vh v k (up (down (s v))) (p k)
          rw [up_down]; exact h.vh v k
      | inr h' => cases j with
        | inl w => trivial
        | inr k => exact h.hh h' k (fun e => ne (congrArg _ e))

theorem pose_self {p : V ⊕ H → Nat} (lp : G.machine.Legal p) :
    pose ((front V H).read p) (fun h => p (.inr h)) = p := by
  funext i
  cases i with
  | inl v => exact down_up (lp.low (.inl v))
  | inr h => rfl

theorem shift_drift {p q : H → Nat} (h : Shift (G.Fits s) p q) :
    Drift (G.machine.play (front V H)) (pose s p) (pose s q) := by
  induction h with
  | stop => exact .stop _
  | @step p q r k fp fq m _ ih =>
    refine .step ⟨pose_legal.mpr fp,pose_legal.mpr fq,⟨.inr k,m.one,?_⟩,?_⟩ ih
    · intro j ne
      cases j with
      | inl v => rfl
      | inr j => exact m.rest j (fun e => ne (congrArg _ e))
    · rw [pose_read,pose_read]

/-- A gate with the three conditions is an exact pair machine. -/
theorem Settles.realizes (h : Settles G A) : Realizes G.machine (front V H) A := by
  apply PairGates.realizes
  · intro p lp
    rw [← pose_self lp,pose_legal] at lp
    exact h.sound lp
  · intro s ok
    obtain ⟨p,fp⟩ := h.full ok
    exact ⟨pose s p,pose_legal.mpr fp,pose_read s p⟩
  · intro p q lp lq e
    have fp := lp
    have fq := lq
    rw [← pose_self lp,pose_legal] at fp
    rw [← pose_self lq,← e,pose_legal] at fq
    have := shift_drift (h.joined fp fq)
    rwa [pose_self lp,e,pose_self lq] at this
  · intro s t v as at' f
    obtain ⟨p,fs,ft⟩ := h.exits as at' f
    refine ⟨pose s p,pose t p,pose_legal.mpr fs,pose_legal.mpr ft,pose_read s p,pose_read t p,?_,?_⟩
    · show down (t v) = down (s v) + 1 ∨ down (s v) = down (t v) + 1
      have := f.1
      cases hs : s v <;> cases ht : t v <;> simp_all [down]
    · intro j ne
      cases j with
      | inl w => show down (t w) = down (s w); rw [f.2 w (fun e => ne (congrArg _ e))]
      | inr k => rfl

/-! ### Two gates on the same inputs -/

/-- Both sets of rules on shared inputs. The hidden bars of the two gates never touch. -/
def Gate.meet (G : Gate V H) (G' : Gate V K) : Gate V (H ⊕ K) where
  top
    | .inl h => G.top h
    | .inr k => G'.top k
  vv v w a b := G.vv v w a b ∧ G'.vv v w a b
  vh
    | v, .inl h, a, b => G.vh v h a b
    | v, .inr k, a, b => G'.vh v k a b
  hh
    | .inl h, .inl k, a, b => G.hh h k a b
    | .inr h, .inr k, a, b => G'.hh h k a b
    | _, _, _, _ => True

theorem meet_fits {G' : Gate V K} {p : H ⊕ K → Nat} : (G.meet G').Fits s p ↔
    G.Fits s (fun h => p (.inl h)) ∧ G'.Fits s (fun k => p (.inr k)) := by
  constructor
  · intro h
    exact ⟨⟨fun k => h.low (.inl k),fun v w ne => (h.vv v w ne).1,fun v k => h.vh v (.inl k),
        fun a b ne => h.hh (.inl a) (.inl b) (fun e => ne (Sum.inl.inj e))⟩,
      ⟨fun k => h.low (.inr k),fun v w ne => (h.vv v w ne).2,fun v k => h.vh v (.inr k),
        fun a b ne => h.hh (.inr a) (.inr b) (fun e => ne (Sum.inr.inj e))⟩⟩
  · intro ⟨a,b⟩
    refine ⟨?_,fun v w ne => ⟨a.vv v w ne,b.vv v w ne⟩,?_,?_⟩
    · intro h; cases h with
      | inl h => exact a.low h
      | inr k => exact b.low k
    · intro v h; cases h with
      | inl h => exact a.vh v h
      | inr k => exact b.vh v k
    · intro h k ne
      cases h with
      | inl h => cases k with
        | inl k => exact a.hh h k (fun e => ne (congrArg _ e))
        | inr k => trivial
      | inr h => cases k with
        | inl k => trivial
        | inr k => exact b.hh h k (fun e => ne (congrArg _ e))

/-- Two hidden poses side by side. -/
def sides (p : H → Nat) (q : K → Nat) : H ⊕ K → Nat
  | .inl h => p h
  | .inr k => q k

theorem sides_self (p : H ⊕ K → Nat) :
    sides (fun h => p (.inl h)) (fun k => p (.inr k)) = p := by
  funext h; cases h <;> rfl

theorem Shift.join {F : (H → Nat) → Prop} {p q r : H → Nat} (a : Shift F p q) (b : Shift F q r) :
    Shift F p r := by
  induction a with
  | stop => exact b
  | step f g m _ ih => exact .step f g m (ih b)

/-- **Composition.** Two gates that share their inputs and have separate hidden bars are
together exact for both rules at once. -/
theorem Settles.meet {G' : Gate V K} (h : Settles G A) (k : Settles G' B) :
    Settles (G.meet G') (fun s => A s ∧ B s) where
  sound f := ⟨h.sound (meet_fits.mp f).1,k.sound (meet_fits.mp f).2⟩
  full a := by
    obtain ⟨p,fp⟩ := h.full a.1
    obtain ⟨q,fq⟩ := k.full a.2
    exact ⟨sides p q,meet_fits.mpr ⟨fp,fq⟩⟩
  joined := by
    intro s p q fp fq
    rw [meet_fits] at fp fq
    have left : ∀ {a b : H → Nat} {c : K → Nat}, G'.Fits s c → Shift (G.Fits s) a b →
        Shift ((G.meet G').Fits s) (sides a c) (sides b c) := by
      intro a b c fc m
      induction m with
      | stop => exact .stop _
      | @step a b e i fa fb m _ ih =>
        refine .step (h := .inl i) (meet_fits.mpr ⟨fa,fc⟩) (meet_fits.mpr ⟨fb,fc⟩) ⟨m.one,?_⟩ ih
        intro j ne
        cases j with
        | inl j => exact m.rest j (fun e => ne (congrArg _ e))
        | inr j => rfl
    have right : ∀ {a b : K → Nat} {c : H → Nat}, G.Fits s c → Shift (G'.Fits s) a b →
        Shift ((G.meet G').Fits s) (sides c a) (sides c b) := by
      intro a b c fc m
      induction m with
      | stop => exact .stop _
      | @step a b e i fa fb m _ ih =>
        refine .step (h := .inr i) (meet_fits.mpr ⟨fc,fa⟩) (meet_fits.mpr ⟨fc,fb⟩) ⟨m.one,?_⟩ ih
        intro j ne
        cases j with
        | inl j => rfl
        | inr j => exact m.rest j (fun e => ne (congrArg _ e))
    have := (left fp.2 (h.joined fp.1 fq.1)).join (right fq.1 (k.joined fp.2 fq.2))
    rwa [sides_self,sides_self] at this
  exits := by
    intro s t v a b f
    obtain ⟨p,ps,pt⟩ := h.exits a.1 b.1 f
    obtain ⟨q,qs,qt⟩ := k.exits a.2 b.2 f
    exact ⟨sides p q,meet_fits.mpr ⟨ps,qs⟩,meet_fits.mpr ⟨pt,qt⟩⟩

/-! ### Hiding an input -/

/-- The inputs together with one more bit. -/
def with' (b : Bool) (s : V → Bool) : Option V → Bool
  | none => b
  | some v => s v

/-- The input `none` is covered. It stays in the machine as a hidden bar with two positions. -/
def Gate.hide (G : Gate (Option V) H) : Gate V (Option H) where
  top
    | none => 1
    | some h => G.top h
  vv v w a b := G.vv (some v) (some w) a b
  vh
    | v, none, a, b => G.vv (some v) none a (up b) ∧ G.vv none (some v) (up b) a
    | v, some h, a, b => G.vh (some v) h a b
  hh
    | none, some h, a, b => G.vh none h (up a) b
    | some h, some k, a, b => G.hh h k a b
    | _, none, _, _ => True

theorem hide_fits {G : Gate (Option V) H} {p : Option H → Nat} : G.hide.Fits s p ↔
    p none ≤ 1 ∧ G.Fits (with' (up (p none)) s) (fun h => p (some h)) := by
  constructor
  · intro h
    refine ⟨h.low none,fun k => h.low (some k),?_,?_,?_⟩
    · intro v w ne
      cases v with
      | none => cases w with
        | none => exact absurd rfl ne
        | some w => exact (h.vh w none).2
      | some v => cases w with
        | none => exact (h.vh v none).1
        | some w => exact h.vv v w (fun e => ne (congrArg _ e))
    · intro v k
      cases v with
      | none => exact h.hh none (some k) (fun e => nomatch e)
      | some v => exact h.vh v (some k)
    · intro j k ne
      exact h.hh (some j) (some k) (fun e => ne (Option.some.inj e))
  · intro ⟨a,h⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro k; cases k with
      | none => exact a
      | some k => exact h.low k
    · intro v w ne; exact h.vv (some v) (some w) (fun e => ne (Option.some.inj e))
    · intro v k; cases k with
      | none => exact ⟨h.vv (some v) none (fun e => nomatch e),h.vv none (some v) (fun e => nomatch e)⟩
      | some k => exact h.vh (some v) k
    · intro j k ne
      cases j with
      | none => cases k with
        | none => trivial
        | some k => exact h.vh none k
      | some j => cases k with
        | none => trivial
        | some k => exact h.hh j k (fun e => ne (congrArg _ e))

def over (a : Nat) (p : H → Nat) : Option H → Nat
  | none => a
  | some h => p h

theorem over_self (p : Option H → Nat) : over (p none) (fun h => p (some h)) = p := by
  funext h; cases h <;> rfl

theorem over_fits {G : Gate (Option V) H} {b : Bool} {p : H → Nat} :
    G.hide.Fits s (over (down b) p) ↔ G.Fits (with' b s) p := by
  rw [hide_fits]
  show down b ≤ 1 ∧ G.Fits (with' (up (down b)) s) p ↔ _
  rw [up_down]
  exact and_iff_right (by cases b <;> decide)

/-- **Hiding a bit.** The covered machine is exact for the rule that some value of the bit works,
provided every wanted single change can be made at a common value of the bit. -/
theorem Settles.hide {G : Gate (Option V) H} {B : (Option V → Bool) → Prop} (h : Settles G B)
    (common : ∀ s t v, (∃ b, B (with' b s)) → (∃ b, B (with' b t)) → Flip v s t →
      ∃ b, B (with' b s) ∧ B (with' b t)) :
    Settles G.hide (fun s => ∃ b, B (with' b s)) where
  sound f := ⟨_,h.sound (hide_fits.mp f).2⟩
  full := by
    intro s ⟨b,ok⟩
    obtain ⟨p,fp⟩ := h.full ok
    exact ⟨over (down b) p,over_fits.mpr fp⟩
  joined := by
    intro s p q fp fq
    have fp' := hide_fits.mp fp
    have fq' := hide_fits.mp fq
    have same : ∀ {b : Bool} {p q : H → Nat}, Shift (G.Fits (with' b s)) p q →
        Shift (G.hide.Fits s) (over (down b) p) (over (down b) q) := by
      intro b p q m
      induction m with
      | stop => exact .stop _
      | @step a c e i fa fb m _ ih =>
        refine .step (h := some i) (over_fits.mpr fa) (over_fits.mpr fb) ⟨m.one,?_⟩ ih
        intro j ne
        cases j with
        | none => rfl
        | some j => exact m.rest j (fun e => ne (congrArg _ e))
    have goal : ∀ b c : Bool, ∀ p q : H → Nat, G.Fits (with' b s) p → G.Fits (with' c s) q →
        Shift (G.hide.Fits s) (over (down b) p) (over (down c) q) := by
      intro b c p q fp fq
      by_cases e : b = c
      · subst e; exact same (h.joined fp fq)
      · have f : Flip none (with' b s) (with' c s) := by
          refine ⟨fun x => e x.symm,?_⟩
          intro w ne
          cases w with
          | none => exact absurd rfl ne
          | some w => rfl
        obtain ⟨r,rb,rc⟩ := h.exits (h.sound fp) (h.sound fq) f
        refine (same (h.joined fp rb)).join (.step (h := none) (over_fits.mpr rb)
          (over_fits.mpr rc) ⟨?_,?_⟩ (same (h.joined rc fq)))
        · show down c = down b + 1 ∨ down b = down c + 1
          cases b <;> cases c <;> simp_all [down]
        · intro j ne
          cases j with
          | none => exact absurd rfl ne
          | some j => rfl
    have := goal _ _ _ _ fp'.2 fq'.2
    rw [down_up fp'.1,down_up fq'.1,over_self,over_self] at this
    exact this
  exits := by
    intro s t v a b f
    obtain ⟨c,x,y⟩ := common s t v a b f
    have f' : Flip (some v) (with' c s) (with' c t) := by
      refine ⟨f.1,?_⟩
      intro w ne
      cases w with
      | none => rfl
      | some w => exact f.2 w (fun e => ne (congrArg _ e))
    obtain ⟨p,ps,pt⟩ := h.exits x y f'
    exact ⟨over (down c) p,over_fits.mpr ps,over_fits.mpr pt⟩

end

section

variable {V H K : Type} {G : Gate V H} {A B : (V → Bool) → Prop} {s t : V → Bool}

/-! ### Clauses -/

/-- The literal `(v,b)` holds when input `v` shows `b`. -/
def Holds (s : V → Bool) (l : V × Bool) : Prop := s l.1 = l.2

def Clause (ls : List (V × Bool)) (s : V → Bool) : Prop := ∃ l, l ∈ ls ∧ Holds s l

/-- No input occurs with both signs. Repetitions are harmless. -/
def Fair (ls : List (V × Bool)) : Prop := ∀ l m, l ∈ ls → m ∈ ls → l.1 = m.1 → l = m

theorem Settles.congr (h : Settles G A) (e : ∀ s, A s ↔ B s) : Settles G B := by
  have : A = B := funext fun s => propext (e s)
  rwa [← this]

/-- A single change between two settings that satisfy a clause keeps one of its literals. -/
theorem common {ls : List (V × Bool)} {v : V} (fair : Fair ls) (f : Flip v s t)
    (a : Clause ls s) (b : Clause ls t) : ∃ l, l ∈ ls ∧ Holds s l ∧ Holds t l := by
  obtain ⟨l,ml,hl⟩ := a
  obtain ⟨m,mm,hm⟩ := b
  by_cases lv : l.1 = v
  · by_cases mv : m.1 = v
    · have e := fair l m ml mm (lv.trans mv.symm)
      subst e
      refine absurd ?_ f.1
      rw [← lv]
      exact Eq.trans hm hl.symm
    · exact ⟨m,mm,(f.2 _ mv).symm.trans hm,hm⟩
  · exact ⟨l,ml,hl,(f.2 _ lv).trans hl⟩

/-- Two hidden bars go around a post. Input `a` off keeps both off the bottom. Input `b` off
keeps the first below the top and input `c` off keeps the second below the top. -/
def ring (a b c : V × Bool) : Gate V Bool where
  top _ := 2
  vv _ _ _ _ := True
  vh v h x q := (v = a.1 → x ≠ a.2 → 1 ≤ q) ∧ (h = false → v = b.1 → x ≠ b.2 → q ≤ 1) ∧
    (h = true → v = c.1 → x ≠ c.2 → q ≤ 1)
  hh _ _ x y := ¬(x = 1 ∧ y = 1)

variable {a b c : V × Bool}

theorem ring_fits {p : Bool → Nat} : (ring a b c).Fits s p ↔
    p false ≤ 2 ∧ p true ≤ 2 ∧ (¬Holds s a → 1 ≤ p false ∧ 1 ≤ p true) ∧
    (¬Holds s b → p false ≤ 1) ∧ (¬Holds s c → p true ≤ 1) ∧ ¬(p false = 1 ∧ p true = 1) := by
  constructor
  · intro h
    exact ⟨h.low false,h.low true,
      fun n => ⟨(h.vh a.1 false).1 rfl n,(h.vh a.1 true).1 rfl n⟩,
      fun n => (h.vh b.1 false).2.1 rfl rfl n,fun n => (h.vh c.1 true).2.2 rfl rfl n,
      h.hh false true (by decide)⟩
  · intro ⟨l1,l2,ha,hb,hc,post⟩
    refine ⟨?_,fun _ _ _ => trivial,?_,?_⟩
    · intro h; cases h
      · exact l1
      · exact l2
    · intro v h
      refine ⟨?_,?_,?_⟩
      · intro e n; subst e
        cases h
        · exact (ha n).1
        · exact (ha n).2
      · intro e k n; subst e; subst k; exact hb n
      · intro e k n; subst e; subst k; exact hc n
    · intro h k ne
      cases h <;> cases k
      · exact absurd rfl ne
      · exact post
      · exact fun e => post e.symm
      · exact absurd rfl ne

def two (x y : Nat) : Bool → Nat
  | false => x
  | true => y

theorem two_self (p : Bool → Nat) : two (p false) (p true) = p := by
  funext h; cases h <;> rfl

theorem two_first {x x' : Nat} (y : Nat) (h : x' = x+1 ∨ x = x'+1) :
    Slide false (two x y) (two x' y) :=
  ⟨h,fun j ne => by cases j; exact absurd rfl ne; rfl⟩

theorem two_second (x : Nat) {y y' : Nat} (h : y' = y+1 ∨ y = y'+1) :
    Slide true (two x y) (two x y') :=
  ⟨h,fun j ne => by cases j; rfl; exact absurd rfl ne⟩

theorem Shift.back {F : (H → Nat) → Prop} {p q : H → Nat} (h : Shift F p q) : Shift F q p := by
  induction h with
  | stop => exact .stop _
  | step f g m _ ih => exact ih.join (.step g f m.back (.stop _))

/-- With `a` on both hidden bars can sink to the bottom. -/
theorem ring_down (ha : Holds s a) (n : Nat) : ∀ x y, x+y ≤ n →
    (ring a b c).Fits s (two x y) → Shift ((ring a b c).Fits s) (two x y) (two 0 0) := by
  have fits : ∀ x y, (ring a b c).Fits s (two x y) ↔ x ≤ 2 ∧ y ≤ 2 ∧
      (¬Holds s a → 1 ≤ x ∧ 1 ≤ y) ∧ (¬Holds s b → x ≤ 1) ∧ (¬Holds s c → y ≤ 1) ∧
      ¬(x = 1 ∧ y = 1) := fun x y => ring_fits
  induction n with
  | zero =>
    intro x y h _
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x; subst y; exact .stop _
  | succ n ih =>
    intro x y h f
    have g := (fits x y).mp f
    obtain ⟨g1,g2,_,g4,g5,g6⟩ := g
    by_cases k : x = 1 ∧ y = 2
    · obtain ⟨k,l⟩ := k
      subst k; subst l
      have f' : (ring a b c).Fits s (two 0 2) :=
        (fits 0 2).mpr ⟨by omega,g2,fun n => absurd ha n,fun _ => by omega,g5,by omega⟩
      exact .step f f' (two_first 2 (Or.inr rfl)) (ih 0 2 (by omega) f')
    · cases y with
      | succ y =>
        have f' : (ring a b c).Fits s (two x y) :=
          (fits x y).mpr ⟨g1,by omega,fun n => absurd ha n,g4,fun n => by have := g5 n; omega,
            by omega⟩
        exact .step f f' (two_second x (Or.inr rfl)) (ih x y (by omega) f')
      | zero => cases x with
        | zero => exact .stop _
        | succ x =>
          have f' : (ring a b c).Fits s (two x 0) :=
            (fits x 0).mpr ⟨by omega,g2,fun n => absurd ha n,fun n => by have := g4 n; omega,g5,
              by omega⟩
          exact .step f f' (two_first 0 (Or.inr rfl)) (ih x 0 (by omega) f')

/-- The OR of three literals with two hidden bars. -/
theorem ring_settles (fair : Fair [a,b,c]) : Settles (ring a b c) (Clause [a,b,c]) := by
  have fits : ∀ s x y, (ring a b c).Fits s (two x y) ↔ x ≤ 2 ∧ y ≤ 2 ∧
      (¬Holds s a → 1 ≤ x ∧ 1 ≤ y) ∧ (¬Holds s b → x ≤ 1) ∧ (¬Holds s c → y ≤ 1) ∧
      ¬(x = 1 ∧ y = 1) := fun s x y => ring_fits
  -- each literal has a hidden pose that serves every setting in which it holds
  have serve : ∀ l, l ∈ [a,b,c] → ∃ p, ∀ s, Holds s l → (ring a b c).Fits s p := by
    intro l ml
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ml
    rcases ml with e | e | e <;> subst e
    · exact ⟨two 0 0,fun s h => (fits s 0 0).mpr
        ⟨by omega,by omega,fun n => absurd h n,fun _ => by omega,fun _ => by omega,by omega⟩⟩
    · exact ⟨two 2 1,fun s h => (fits s 2 1).mpr
        ⟨by omega,by omega,fun _ => by omega,fun n => absurd h n,fun _ => by omega,by omega⟩⟩
    · exact ⟨two 1 2,fun s h => (fits s 1 2).mpr
        ⟨by omega,by omega,fun _ => by omega,fun _ => by omega,fun n => absurd h n,by omega⟩⟩
  constructor
  · intro s p f
    have g := ring_fits.mp f
    apply Classical.byContradiction
    intro none
    have na : ¬Holds s a := fun h => none ⟨a,by simp,h⟩
    have nb : ¬Holds s b := fun h => none ⟨b,by simp,h⟩
    have nc : ¬Holds s c := fun h => none ⟨c,by simp,h⟩
    have := g.2.2.1 na
    have := g.2.2.2.1 nb
    have := g.2.2.2.2.1 nc
    have := g.2.2.2.2.2
    omega
  · intro s ⟨l,ml,hl⟩
    obtain ⟨p,hp⟩ := serve l ml
    exact ⟨p,hp s hl⟩
  · intro s p q fp fq
    by_cases ha : Holds s a
    · rw [← two_self p] at fp ⊢
      rw [← two_self q] at fq ⊢
      exact (ring_down ha _ _ _ (Nat.le_refl _) fp).join
        (ring_down ha _ _ _ (Nat.le_refl _) fq).back
    · have gp := ring_fits.mp fp
      have gq := ring_fits.mp fq
      have bp := gp.2.2.1 ha
      have bq := gq.2.2.1 ha
      by_cases both : Holds s b ∧ Holds s c
      · have f22 : (ring a b c).Fits s (two 2 2) := (fits s 2 2).mpr
          ⟨by omega,by omega,fun _ => by omega,fun n => absurd both.1 n,fun n => absurd both.2 n,
            by omega⟩
        have rise : ∀ p, (ring a b c).Fits s p → Shift ((ring a b c).Fits s) p (two 2 2) := by
          intro p fp
          have gp := ring_fits.mp fp
          have bp := gp.2.2.1 ha
          have h := gp.2.2.2.2.2
          rw [← two_self p] at fp ⊢
          have cases' : (p false = 2 ∧ p true = 2) ∨ (p false = 1 ∧ p true = 2) ∨
              (p false = 2 ∧ p true = 1) := by omega
          rcases cases' with ⟨e1,e2⟩ | ⟨e1,e2⟩ | ⟨e1,e2⟩
          · rw [e1,e2]; exact .stop _
          · rw [e1,e2] at fp ⊢; exact .step fp f22 (two_first 2 (Or.inl rfl)) (.stop _)
          · rw [e1,e2] at fp ⊢; exact .step fp f22 (two_second 2 (Or.inl rfl)) (.stop _)
        exact (rise p fp).join (rise q fq).back
      · have e : p = q := by
          rw [← two_self p,← two_self q]
          by_cases hb : Holds s b
          · have hc : ¬Holds s c := fun hc => both ⟨hb,hc⟩
            have := gp.2.2.2.2.1 hc
            have := gq.2.2.2.2.1 hc
            have := gp.2.2.2.2.2
            have := gq.2.2.2.2.2
            rw [show p false = q false by omega,show p true = q true by omega]
          · have := gp.2.2.2.1 hb
            have := gq.2.2.2.1 hb
            have := gp.2.2.2.2.2
            have := gq.2.2.2.2.2
            rw [show p false = q false by omega,show p true = q true by omega]
        rw [e]; exact .stop _
  · intro s t v as at' f
    obtain ⟨l,ml,hs,ht⟩ := common fair f as at'
    obtain ⟨p,hp⟩ := serve l ml
    exact ⟨p,hp s hs,hp t ht⟩

/-! ### Chains -/

/-- The list names each of the `n` bars once. -/
structure Count (H : Type) (n : Nat) (bars : List H) : Prop where
  all : ∀ h, h ∈ bars
  once : bars.Nodup
  size : bars.length = n

theorem Count.sum {n k : Nat} {l : List H} {r : List K} (a : Count H n l) (b : Count K k r) :
    Count (H ⊕ K) (n+k) (l.map .inl ++ r.map .inr) where
  all h := by
    cases h with
    | inl h => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨h,a.all h,rfl⟩))
    | inr h => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨h,b.all h,rfl⟩))
  once := by
    refine List.pairwise_append.mpr ⟨a.once.map _ ?_,b.once.map _ ?_,?_⟩
    · intro x y ne e; exact ne (Sum.inl.inj e)
    · intro x y ne e; exact ne (Sum.inr.inj e)
    · intro x hx y hy e
      obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y',_,rfl⟩ := List.mem_map.mp hy
      cases e
  size := by rw [List.length_append,List.length_map,List.length_map,a.size,b.size]

theorem Count.option {n : Nat} {l : List H} (a : Count H n l) :
    Count (Option H) (n+1) (none :: l.map some) where
  all h := by
    cases h with
    | none => exact List.mem_cons_self _ _
    | some h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h,a.all h,rfl⟩)
  once := by
    refine List.nodup_cons.mpr ⟨?_,a.once.map _ ?_⟩
    · intro h
      obtain ⟨_,_,e⟩ := List.mem_map.mp h
      cases e
    · intro x y ne e; exact ne (Option.some.inj e)
  size := by rw [List.length_cons,List.length_map,a.size]

theorem Count.bool : Count Bool 2 [false,true] :=
  ⟨fun h => by cases h <;> simp,by decide,rfl⟩

/-- A literal of the old inputs among the new ones. -/
def lift (l : V × Bool) : Option V × Bool := (some l.1,l.2)

theorem holds_lift {b : Bool} {l : V × Bool} : Holds (with' b s) (lift l) ↔ Holds s l := Iff.rfl

theorem lift_inj {l m : V × Bool} (h : (lift l).1 = (lift m).1) : l.1 = m.1 := Option.some.inj h

/-- **The chain.** An OR of n+3 literals over any inputs is exact with 3n+2 hidden bars.
They are n bits that pass the request on and one pair around a post for each of the
n+1 clauses of three. -/
theorem or_chain (n : Nat) : ∀ {V : Type} (ls : List (V × Bool)), ls.length = n+3 → Fair ls →
    ∃ (H : Type) (bars : List H) (G : Gate V H), Count H (3*n+2) bars ∧
      Settles G (Clause ls) := by
  induction n with
  | zero =>
    intro V ls len fair
    match ls, len with
    | [a,b,c], _ => exact ⟨Bool,_,ring a b c,Count.bool,ring_settles fair⟩
  | succ n ih =>
    intro V ls len fair
    match ls, len with
    | a :: b :: rest, len =>
      have len : rest.length = n+2 := by simp only [List.length_cons] at len; omega
      have fair1 : Fair [lift a,lift b,(none,true)] := by
        intro l m hl hm e
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl hm
        rcases hl with h | h | h <;> rcases hm with k | k | k <;> subst h <;> subst k
        · rfl
        · rw [fair a b (by simp) (by simp) (lift_inj e)]
        · cases e
        · rw [fair b a (by simp) (by simp) (lift_inj e)]
        · rfl
        · cases e
        · cases e
        · cases e
        · rfl
      have fair2 : Fair ((none,false) :: rest.map lift) := by
        intro l m hl hm e
        rcases List.mem_cons.mp hl with h | h <;> rcases List.mem_cons.mp hm with k | k
        · rw [h,k]
        · obtain ⟨x,_,rfl⟩ := List.mem_map.mp k; rw [h] at e; cases e
        · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; rw [k] at e; cases e
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k
          rw [fair x y (by simp [hx]) (by simp [hy]) (lift_inj e)]
      obtain ⟨H,bars,G,count,good⟩ := ih ((none,false) :: rest.map lift)
        (by rw [List.length_cons,List.length_map,len]) fair2
      have left : ∀ b' s, Clause [lift a,lift b,(none,true)] (with' b' s) ↔
          Holds s a ∨ Holds s b ∨ b' = true := by
        intro b' s
        constructor
        · intro ⟨l,ml,hl⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ml
          rcases ml with h | h | h <;> subst h
          · exact Or.inl hl
          · exact Or.inr (Or.inl hl)
          · exact Or.inr (Or.inr hl)
        · intro h
          rcases h with h | h | h
          · exact ⟨lift a,by simp,h⟩
          · exact ⟨lift b,by simp,h⟩
          · exact ⟨(none,true),by simp,h⟩
      have right : ∀ b' s, Clause ((none,false) :: rest.map lift) (with' b' s) ↔
          b' = false ∨ Clause rest s := by
        intro b' s
        constructor
        · intro ⟨l,ml,hl⟩
          rcases List.mem_cons.mp ml with h | h
          · subst h; exact Or.inl hl
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨x,hx,hl⟩
        · intro h
          rcases h with h | ⟨l,ml,hl⟩
          · exact ⟨(none,false),by simp,h⟩
          · exact ⟨lift l,by simp only [List.mem_cons,List.mem_map]; exact Or.inr ⟨l,ml,rfl⟩,hl⟩
      have all : ∀ s, (∃ b', Clause [lift a,lift b,(none,true)] (with' b' s) ∧
          Clause ((none,false) :: rest.map lift) (with' b' s)) ↔ Clause (a :: b :: rest) s := by
        intro s
        constructor
        · intro ⟨b',x,y⟩
          rw [left] at x
          rw [right] at y
          rcases x with h | h | h
          · exact ⟨a,by simp,h⟩
          · exact ⟨b,by simp,h⟩
          · rcases y with k | ⟨l,ml,hl⟩
            · rw [h] at k; cases k
            · exact ⟨l,by simp [ml],hl⟩
        · intro ⟨l,ml,hl⟩
          simp only [List.mem_cons] at ml
          rcases ml with h | h | h
          · exact ⟨false,(left _ _).mpr (Or.inl (h ▸ hl)),(right _ _).mpr (Or.inl rfl)⟩
          · exact ⟨false,(left _ _).mpr (Or.inr (Or.inl (h ▸ hl))),(right _ _).mpr (Or.inl rfl)⟩
          · exact ⟨true,(left _ _).mpr (Or.inr (Or.inr rfl)),(right _ _).mpr (Or.inr ⟨l,h,hl⟩)⟩
      have size := (Count.bool.sum count).option
      rw [show 2+(3*n+2)+1 = 3*(n+1)+2 by omega] at size
      refine ⟨_,_,((ring (lift a) (lift b) (none,true)).meet G).hide,size,?_⟩
      · have h := (((ring_settles fair1).meet good).hide ?_).congr all
        · exact h
        · intro s t v x y f
          have x' := (all s).mp x
          have y' := (all t).mp y
          obtain ⟨l,ml,hs,ht⟩ := common fair f x' y'
          simp only [List.mem_cons] at ml
          rcases ml with h | h | h
          · subst h
            exact ⟨false,⟨(left _ _).mpr (Or.inl hs),(right _ _).mpr (Or.inl rfl)⟩,
              (left _ _).mpr (Or.inl ht),(right _ _).mpr (Or.inl rfl)⟩
          · subst h
            exact ⟨false,⟨(left _ _).mpr (Or.inr (Or.inl hs)),(right _ _).mpr (Or.inl rfl)⟩,
              (left _ _).mpr (Or.inr (Or.inl ht)),(right _ _).mpr (Or.inl rfl)⟩
          · exact ⟨true,⟨(left _ _).mpr (Or.inr (Or.inr rfl)),(right _ _).mpr (Or.inr ⟨l,h,hs⟩)⟩,
              (left _ _).mpr (Or.inr (Or.inr rfl)),(right _ _).mpr (Or.inr ⟨l,h,ht⟩)⟩

end

section

variable {V H K : Type} {G : Gate V H} {A B : (V → Bool) → Prop} {s t : V → Bool}

/-! ### Every rule -/

/-- No hidden bar and no rule. -/
def free (V : Type) : Gate V Empty where
  top _ := 0
  vv _ _ _ _ := True
  vh _ _ _ _ := True
  hh _ _ _ _ := True

theorem free_settles : Settles (free V) (fun _ => True) where
  sound _ := trivial
  full _ := ⟨fun h => h.elim,⟨fun h => h.elim,fun _ _ _ => trivial,fun _ h => h.elim,
    fun h => h.elim⟩⟩
  joined := by
    intro s p q _ _
    have : p = q := funext fun h => h.elim
    rw [this]; exact .stop _
  exits _ _ _ := ⟨fun h => h.elim,⟨fun h => h.elim,fun _ _ _ => trivial,fun _ h => h.elim,
    fun h => h.elim⟩,⟨fun h => h.elim,fun _ _ _ => trivial,fun _ h => h.elim,fun h => h.elim⟩⟩

/-- Two hidden bars that never fit together. -/
def never (V : Type) : Gate V Bool where
  top _ := 0
  vv _ _ _ _ := True
  vh _ _ _ _ := True
  hh _ _ _ _ := False

theorem never_settles : Settles (never V) (fun _ => False) where
  sound f := f.hh false true (by decide)
  full f := f.elim
  joined f := (f.hh false true (by decide)).elim
  exits f := f.elim

/-- The hidden bars that the chain spends on a list of clauses. -/
def price : List (List (V × Bool)) → Nat
  | [] => 0
  | c :: cs => (3*c.length-7) + price cs

/-- Any list of clauses with at least three literals each. -/
theorem formula (cs : List (List (V × Bool))) (ok : ∀ c, c ∈ cs → 3 ≤ c.length ∧ Fair c) :
    ∃ (H : Type) (bars : List H) (G : Gate V H), Count H (price cs) bars ∧
      Settles G (fun s => ∀ c, c ∈ cs → Clause c s) := by
  induction cs with
  | nil =>
    refine ⟨Empty,[],free V,⟨fun h => h.elim,by simp,rfl⟩,free_settles.congr fun s => ?_⟩
    exact ⟨fun _ c h => (by cases h),fun _ => trivial⟩
  | cons c cs ih =>
    obtain ⟨H,l,G,k,g⟩ := ih fun c h => ok c (List.mem_cons_of_mem _ h)
    obtain ⟨len,fair⟩ := ok c (List.mem_cons_self _ _)
    obtain ⟨K,r,G',k',g'⟩ := or_chain (c.length-3) c (by omega) fair
    have size := k'.sum k
    rw [show 3*(c.length-3)+2 = 3*c.length-7 by omega] at size
    refine ⟨_,_,G'.meet G,size,(g'.meet g).congr fun s => ?_⟩
    constructor
    · intro ⟨a,b⟩ d h
      cases h with
      | head => exact a
      | tail _ h => exact b d h
    · intro h
      exact ⟨h c (List.mem_cons_self _ _),fun d m => h d (List.mem_cons_of_mem _ m)⟩

/-- The clause that excludes exactly the setting `u`. One literal is repeated so that the
clause has at least three. -/
def avoid (v : V) (vs : List V) (u : V → Bool) : List (V × Bool) :=
  (v,!u v) :: (v,!u v) :: (v :: vs).map fun w => (w,!u w)

theorem avoid_mem {v : V} {vs : List V} {u : V → Bool} {l : V × Bool} (h : l ∈ avoid v vs u) :
    l.2 = !u l.1 := by
  simp only [avoid,List.map_cons,List.mem_cons] at h
  rcases h with h | h | h | h
  · rw [h]
  · rw [h]
  · rw [h]
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h; rfl

theorem avoid_fair (v : V) (vs : List V) (u : V → Bool) : Fair (avoid v vs u) := by
  intro l m hl hm e
  have a := avoid_mem hl
  have b := avoid_mem hm
  rw [e,← b] at a
  exact Prod.ext e a

theorem avoid_iff {v : V} {vs : List V} (all : ∀ w, w ∈ v :: vs) (u s : V → Bool) :
    Clause (avoid v vs u) s ↔ s ≠ u := by
  constructor
  · intro ⟨l,ml,hl⟩ e
    have a := avoid_mem ml
    have : s l.1 = l.2 := hl
    rw [a,e] at this
    cases h : u l.1 <;> rw [h] at this <;> cases this
  · intro ne
    have : ∃ w, s w ≠ u w := Classical.byContradiction fun none =>
      ne (funext fun w => Classical.byContradiction fun h => none ⟨w,h⟩)
    obtain ⟨w,hw⟩ := this
    refine ⟨(w,!u w),?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,all w,rfl⟩))
    · show s w = !u w
      cases h : s w <;> cases k : u w <;> simp_all

/-- All settings of the listed inputs. -/
theorem settings (vs : List V) : ∃ fs : List (V → Bool),
    ∀ s : V → Bool, ∃ f, f ∈ fs ∧ ∀ w, w ∈ vs → f w = s w := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  induction vs with
  | nil => exact ⟨[fun _ => false],fun s => ⟨_,List.mem_cons_self _ _,fun w h => by cases h⟩⟩
  | cons v vs ih =>
    obtain ⟨fs,hf⟩ := ih
    refine ⟨fs.bind fun f => [fun w => if w = v then false else f w,
      fun w => if w = v then true else f w],?_⟩
    intro s
    obtain ⟨f,mf,ef⟩ := hf s
    refine ⟨fun w => if w = v then s v else f w,?_,?_⟩
    · rw [List.mem_bind]
      refine ⟨f,mf,?_⟩
      cases s v
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · intro w h
      show (if w = v then s v else f w) = s w
      split
      · next e => rw [e]
      · next e =>
        cases h with
        | head => exact absurd rfl e
        | tail _ h => exact ef w h

/-- **Every rule.** For finitely many inputs with two positions, any set of allowed settings is
the exact visible behaviour of a machine with finitely many hidden bars and pair rules only. -/
theorem every_rule (vs : List V) (all : ∀ v, v ∈ vs) (A : (V → Bool) → Prop) :
    ∃ (H : Type) (n : Nat) (bars : List H) (G : Gate V H), Count H n bars ∧ Settles G A := by
  cases vs with
  | nil =>
    have one : ∀ s t : V → Bool, s = t := fun s t => funext fun v => by cases all v
    by_cases h : A (fun _ => false)
    · exact ⟨Empty,0,[],free V,⟨fun h => h.elim,by simp,rfl⟩,
        free_settles.congr fun s => ⟨fun _ => one (fun _ => false) s ▸ h,fun _ => trivial⟩⟩
    · exact ⟨Bool,2,_,never V,Count.bool,
        never_settles.congr fun s => ⟨fun f => f.elim,fun a => h (one s (fun _ => false) ▸ a)⟩⟩
  | cons v vs =>
    obtain ⟨fs,hf⟩ := settings (v :: vs)
    have full : ∀ s : V → Bool, s ∈ fs := by
      intro s
      obtain ⟨f,mf,ef⟩ := hf s
      have : f = s := funext fun w => ef w (all w)
      rw [← this]; exact mf
    letI : DecidablePred A := fun s => Classical.propDecidable (A s)
    let bad := fs.filter fun u => decide (¬A u)
    obtain ⟨H,bars,G,count,good⟩ := formula (bad.map (avoid v vs)) (by
      intro c h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact ⟨by simp [avoid],avoid_fair v vs u⟩)
    refine ⟨H,_,bars,G,count,good.congr fun s => ?_⟩
    constructor
    · intro h
      apply Classical.byContradiction
      intro na
      have m : s ∈ bad := List.mem_filter.mpr ⟨full s,decide_eq_true na⟩
      exact (avoid_iff all s s).mp (h _ (List.mem_map.mpr ⟨s,m,rfl⟩)) rfl
    · intro a c h
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp h
      rw [avoid_iff all]
      intro e
      subst e
      exact of_decide_eq_true (List.mem_filter.mp mu).2 a

end

end PairGates
