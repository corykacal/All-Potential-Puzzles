/-!
Semidirect products for right shifts and an exact language test.
Prepend GraphReadout.lean and check with lean -j1 --stdin.

The shift group F can be noncommutative. Write a state as a shift
followed by a lamp word. Then (a,x)(b,y) = (ab, shift_b(x) y).
For a predicate K on F the readout recognizes the preimage of K
under evaluation in F. No effective presentation, embedding theorem
or physical realization is assumed by the algebra below.
-/

namespace ShiftReadout

structure Group (F : Type) where
  e : F
  mul : F → F → F
  inv : F → F
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul e a = a
  right : ∀ a, mul a e = a
  linv : ∀ a, mul (inv a) a = e
  rinv : ∀ a, mul a (inv a) = e

variable {F X : Type} (G : Group F)

theorem inv_only (a b : F) (h : G.mul a b = G.e) : G.inv a = b := by
  calc
    G.inv a = G.mul (G.inv a) (G.mul a b) := by rw [h,G.right]
    _ = b := by rw [← G.assoc,G.linv,G.left]

theorem inv_mul (a b : F) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_only
  rw [← G.assoc,G.assoc a b,G.rinv,G.right,G.rinv]

theorem inv_e : G.inv G.e = G.e := inv_only G _ _ (G.left _)

theorem inv_inv (a : F) : G.inv (G.inv a) = a := inv_only G _ _ (G.linv _)

abbrev Signed (X : Type) := List (X × Bool)

def eval (v : X → F) : Signed X → F
  | [] => G.e
  | (x,neg)::w => G.mul (if neg then G.inv (v x) else v x) (eval v w)

def back (w : Signed X) : Signed X := w.reverse.map (fun t => (t.1,!t.2))

theorem eval_append (v : X → F) (u w : Signed X) :
    eval G v (u ++ w) = G.mul (eval G v u) (eval G v w) := by
  induction u with
  | nil => simp [eval,G.left]
  | cons t u ih =>
    obtain ⟨x,n⟩ := t
    rw [List.cons_append,eval,ih,eval,G.assoc]

theorem eval_back (v : X → F) (w : Signed X) :
    eval G v (back w) = G.inv (eval G v w) := by
  induction w with
  | nil => simp [back,eval,inv_e]
  | cons t w ih =>
    obtain ⟨x,n⟩ := t
    have eq : back ((x,n)::w) = back w ++ [(x,!n)] := by simp [back]
    rw [eq,eval_append,ih,eval,eval,eval,G.right,inv_mul]
    cases n <;> simp [inv_inv]

variable {L : Type} {G : Group F} {B : Group L}

structure Action (G : Group F) (B : Group L) where
  shift : F → L → L
  unit : ∀ a, shift a B.e = B.e
  product : ∀ a x y, shift a (B.mul x y) = B.mul (shift a x) (shift a y)
  idle : ∀ x, shift G.e x = x
  step : ∀ a b x, shift b (shift a x) = shift (G.mul a b) x

namespace Action
variable (A : Action G B)

theorem shift_inverse (a : F) (x : L) :
    A.shift a (B.inv x) = B.inv (A.shift a x) := by
  symm
  apply inv_only
  rw [← A.product,B.rinv,A.unit]

def semi : Group (F × L) where
  e := (G.e,B.e)
  mul := fun u v => (G.mul u.1 v.1,B.mul (A.shift v.1 u.2) v.2)
  inv := fun u => (G.inv u.1,A.shift (G.inv u.1) (B.inv u.2))
  assoc := by
    intro u v w
    simp only [G.assoc,A.product,A.step,B.assoc]
  left := by intro u; simp only [G.left,A.unit,B.left]
  right := by intro u; simp only [G.right,A.idle,B.right]
  linv := by intro u; simp only [G.linv,A.step,A.idle,B.linv]
  rinv := by intro u; simp only [G.rinv,A.shift_inverse,B.rinv]

def lamp (_ : Action G B) (x : L) := (G.e,x)
def key (_ : Action G B) (a : F) := (a,B.e)

theorem lamp_unit : A.lamp B.e = A.semi.e := rfl

theorem lamp_mul (x y : L) :
    A.semi.mul (A.lamp x) (A.lamp y) = A.lamp (B.mul x y) := by
  simp only [semi,lamp,G.left,A.idle]

theorem lamp_inv (x : L) : A.semi.inv (A.lamp x) = A.lamp (B.inv x) := by
  simp only [semi,lamp,inv_e,A.idle]

theorem lamp_eq (x y : L) : A.lamp x = A.lamp y ↔ x = y :=
  ⟨congrArg Prod.snd,congrArg A.lamp⟩

theorem key_unit : A.key G.e = A.semi.e := rfl

theorem key_mul (a b : F) :
    A.semi.mul (A.key a) (A.key b) = A.key (G.mul a b) := by
  simp only [semi,key,A.unit,B.left]

theorem key_inv (a : F) : A.semi.inv (A.key a) = A.key (G.inv a) := by
  simp only [semi,key,inv_e,A.unit]

theorem key_eq (a b : F) : A.key a = A.key b ↔ a = b :=
  ⟨congrArg Prod.fst,congrArg A.key⟩

theorem split (x : F × L) : A.semi.mul (A.key x.1) (A.lamp x.2) = x := by
  simp only [semi,key,lamp,G.right,A.unit,B.left]

theorem conjugate (a : F) (x : L) :
    A.semi.mul (A.semi.mul (A.semi.inv (A.key a)) (A.lamp x)) (A.key a) =
      A.lamp (A.shift a x) := by
  rw [A.key_inv]
  simp only [semi,key,lamp,A.unit,B.left,G.right,G.linv,B.right]

end Action

/-- Signed syntax for the shift alphabet plus two fixed lamp letters. -/
abbrev Control (X : Type) := Sum X Bool
def up (u : Signed X) : Signed (Control X) := u.map (fun t => (.inl t.1,t.2))
def mark (b : Bool) : Signed (Control X) := [(.inr b,false)]

def half (u : Signed X) : Signed (Control X) :=
  ((back (up u) ++ mark false) ++ up u) ++ mark true

def query (u : Signed X) := half u ++ half u

theorem length (u : Signed X) : (query u).length = 4*u.length + 4 := by
  simp only [query,half,up,mark,back,List.length_append,List.length_reverse,
    List.length_map,List.length_cons,List.length_nil]
  omega

theorem eval_mark (G : Group F) (v : Control X → F) (b : Bool) :
    eval G v (mark b) = v (.inr b) := by simp [mark,eval,G.right]

def mixedWord (G : Group F) (u m h : F) :=
  G.mul (G.mul (G.mul (G.inv u) m) u) h

theorem query_eq (G : Group F) (v : Control X → F) (u : Signed X) :
    let t := mixedWord G (eval G v (up u)) (v (.inr false)) (v (.inr true))
    eval G v (query u) = G.mul t t := by
  simp only [query,half,eval_append,eval_back,eval_mark,mixedWord]

namespace Action
variable (A : Action G B)

def controls (v : X → F) (m h : L) : Control X → F × L
  | .inl x => A.key (v x)
  | .inr false => A.lamp m
  | .inr true => A.lamp h

theorem eval_up (v : X → F) (m h : L) (u : Signed X) :
    eval A.semi (A.controls v m h) (up u) = A.key (eval G v u) := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    obtain ⟨x,n⟩ := t
    change eval _ _ ((.inl x,n) :: up u) = _
    rw [eval,ih,eval]
    cases n <;> simp only [controls,if_true,if_false,Bool.false_eq_true,A.key_mul,A.key_inv]

theorem compiled (v : X → F) (m h : L) (u : Signed X) :
    let w := B.mul (A.shift (eval G v u) m) h
    eval A.semi (A.controls v m h) (query u) = A.lamp (B.mul w w) := by
  rw [query_eq,A.eval_up]
  simp only [mixedWord,controls,A.conjugate,A.lamp_mul]

end Action

open GraphReadout

def lamps {M H : Type} (P : M → H → Prop) : Group (Presented P) :=
  ⟨1,(· * ·),GraphReadout.inv,assoc,left,right,linv,rinv⟩

variable (G : Group F) (K : F → Prop)

/-- The relation depends on a right-invariant difference. -/
def mixed (a b : F) := K (G.mul a (G.inv b))

theorem invariant (a b c : F) :
    mixed G K (G.mul a c) (G.mul b c) ↔ mixed G K a b := by
  unfold mixed
  rw [inv_mul,← G.assoc,G.assoc a c,G.rinv,G.right]

def move (a b : F) := G.mul b a

theorem respects (a b c : F) : mixed G K b c → mixed G K (move G a b) (move G a c) :=
  (invariant G K b c a).mpr

abbrev Lamp := Presented (mixed G K)

def shift (a : F) : Lamp G K → Lamp G K :=
  rename (move G a) (move G a) (respects G K a)

theorem idle (x : Lamp G K) : shift G K G.e x = x := by
  induction x using GraphReadout.induct with
  | word w =>
    rw [shift,rename_word]
    apply congrArg (ofWord _)
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp only [List.map_cons,ih,relabel,move,G.right]

theorem step (a b : F) (x : Lamp G K) :
    shift G K b (shift G K a x) = shift G K (G.mul a b) x := by
  induction x using GraphReadout.induct with
  | word w =>
    simp only [shift,rename_word]
    apply congrArg (ofWord _)
    induction w with
    | nil => rfl
    | cons t w ih =>
      cases t <;> simp only [List.map_cons,ih,relabel,move,G.assoc]

def action : Action G (lamps (mixed G K)) where
  shift := shift G K
  unit := fun a => rename_one _ _ (respects G K a)
  product := fun a => rename_mul _ _ (respects G K a)
  idle := idle G K
  step := step G K

theorem undo (a : F) (x : Lamp G K) :
    shift G K (G.inv a) (shift G K a x) = x ∧
    shift G K a (shift G K (G.inv a) x) = x := by
  rw [step,step,G.rinv,G.linv,idle]
  exact ⟨rfl,rfl⟩

theorem move_m (a b : F) :
    (action G K).shift a (m (mixed G K) b) = m (mixed G K) (G.mul b a) := rfl

theorem move_h (a b : F) :
    (action G K).shift a (h (mixed G K) b) = h (mixed G K) (G.mul b a) := rfl

abbrev State := F × Lamp G K
abbrev machine := (action G K).semi
abbrev seedM := m (mixed G K) G.e
abbrev seedH := h (mixed G K) G.e

def alphabet (v : X → F) :=
  (action G K).controls v (seedM G K) (seedH G K)

def output (v : X → F) (u : Signed X) : State G K :=
  eval (machine G K) (alphabet G K v) (query u)

def switch (a b : F) : Lamp G K :=
  let P := mixed G K
  m P a * h P b * m P a * h P b

theorem normal (v : X → F) (u : Signed X) :
    output G K v u = (action G K).lamp (switch G K (eval G v u) G.e) := by
  unfold output machine alphabet seedM seedH
  rw [Action.compiled,move_m,G.left]
  unfold switch
  simp only [lamps,GraphReadout.assoc]

theorem two_steps (v : X → F) (u : Signed X) :
    let w := output G K v u
    (machine G K).mul w w = (machine G K).e := by
  dsimp only
  rw [normal,Action.lamp_mul]
  exact congrArg (action G K).lamp (square (mixed G K) (eval G v u) G.e)

theorem switch_iff (a : F) : switch G K a G.e = 1 ↔ K a := by
  rw [switch,detect]
  simp only [mixed,inv_e,G.right]

theorem language (v : X → F) (u : Signed X) :
    output G K v u = (machine G K).e ↔ K (eval G v u) := by
  rw [normal]
  change (action G K).lamp _ = (action G K).lamp 1 ↔ _
  rw [Action.lamp_eq,switch_iff]

theorem exact (v : X → F) (u : Signed X) :
    let w := output G K v u
    (w ≠ (machine G K).e ∧ (machine G K).mul w w = (machine G K).e) ↔
      ¬ K (eval G v u) := by
  exact ⟨fun t yes => t.1 ((language G K v u).mpr yes),
    fun no => ⟨fun eq => no ((language G K v u).mp eq),two_steps G K v u⟩⟩

/-- The statement for arbitrary signed inputs needs no assumption
    that two different words denote different group elements. -/
theorem language_iff (v : X → F) (S : Signed X → Prop)
    (encoded : ∀ w, K (eval G v w) ↔ S w) (w : Signed X) :
    eval (machine G K) (alphabet G K v) (query w) = (machine G K).e ↔ S w :=
  (language G K v w).trans (encoded w)

/-- One possible choice of K for inputs from any injectively encoded
    family of signed words. The range of the encoder is unrestricted. -/
def image {Y : Type} (v : X → F) (encode : Y → Signed X)
    (S : Y → Prop) (a : F) : Prop := ∃ y, S y ∧ eval G v (encode y) = a

theorem realize {Y : Type} (v : X → F) (encode : Y → Signed X)
    (inj : ∀ y z, eval G v (encode y) = eval G v (encode z) → y = z)
    (S : Y → Prop) (y : Y) :
    let K := image G v encode S
    let w := output G K v (encode y)
    (w = (machine G K).e ↔ S y) ∧ (machine G K).mul w w = (machine G K).e := by
  refine ⟨?_,two_steps _ _ _ _⟩
  rw [language]
  constructor
  · rintro ⟨z,hz,eq⟩
    exact inj z y eq ▸ hz
  · exact fun hy => ⟨y,hy,rfl⟩

/-- Unsuccessful queries at distinct addresses are distinct elements. -/
theorem separate (v : X → F) (u w : Signed X) :
    output G K v u = output G K v w ↔
      eval G v u = eval G v w ∨ (K (eval G v u) ∧ K (eval G v w)) := by
  rw [normal,normal,Action.lamp_eq]
  constructor
  · intro eq
    by_cases e : eval G v u = eval G v w
    · exact .inl e
    have nd : [(eval G v u,G.e),(eval G v w,G.e)].Nodup := by simp [e]
    have both := (batch_detect (mixed G K) _ nd).mp (by
      change switch G K (eval G v u) G.e * (switch G K (eval G v w) G.e * 1) = 1
      rw [right,eq]
      exact square _ _ _)
    have hp := both _ (List.Mem.head _)
    have hq := both _ (List.Mem.tail _ (List.Mem.head _))
    right
    simpa only [mixed,inv_e,G.right] using And.intro hp hq
  rintro (eq|⟨a,b⟩)
  · rw [eq]
  · rw [(switch_iff G K _).mpr a,(switch_iff G K _).mpr b]

def many (v : X → F) (us : List (Signed X)) :=
  eval (machine G K) (alphabet G K v) (us.bind query)

def addr (v : X → F) (u : Signed X) := (eval G v u,G.e)

theorem many_normal (v : X → F) (us : List (Signed X)) :
    many G K v us = (action G K).lamp (batch (mixed G K) (us.map (addr G v))) := by
  unfold many
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.bind_cons,eval_append,ih]
    rw [show eval _ _ (query u) = _ from normal G K v u,Action.lamp_mul]
    rfl

theorem many_iff (v : X → F) (us : List (Signed X))
    (unique : (us.map (addr G v)).Nodup) :
    many G K v us = (machine G K).e ↔ ∀ u ∈ us, K (eval G v u) := by
  rw [many_normal]
  change (action G K).lamp _ = (action G K).lamp 1 ↔ _
  rw [Action.lamp_eq,batch_detect _ _ unique]
  constructor
  · intro all u hu
    have t := all (addr G v u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simpa only [addr,mixed,inv_e,G.right] using t
  intro all a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  simpa only [addr,mixed,inv_e,G.right] using all u hu

/-- Transport to any larger group through a faithful multiplicative map.
    This is a conditional statement about such a map, not its existence. -/
structure Embedding {D T : Type} (S : Group D) (H : Group T) where
  send : D → T
  unit : send S.e = H.e
  product : ∀ x y, send (S.mul x y) = H.mul (send x) (send y)
  inj : ∀ x y, send x = send y → x = y

namespace Embedding
variable {D T : Type} {S : Group D} {H : Group T} (j : Embedding S H)

theorem inverse (x : D) : j.send (S.inv x) = H.inv (j.send x) := by
  symm
  apply inv_only
  rw [← j.product,S.rinv,j.unit]

theorem evaluate (v : X → D) (w : Signed X) :
    eval H (fun x => j.send (v x)) w = j.send (eval S v w) := by
  induction w with
  | nil => exact j.unit.symm
  | cons t w ih =>
    obtain ⟨x,n⟩ := t
    cases n <;> simp only [eval,ih,j.product,j.inverse,if_true,if_false,Bool.false_eq_true]

end Embedding

theorem transported {T : Type} (H : Group T) (j : Embedding (machine G K) H)
    (v : X → F) (w : Signed X) :
    let z := eval H (fun x => j.send (alphabet G K v x)) (query w)
    (z = H.e ↔ K (eval G v w)) ∧ H.mul z z = H.e := by
  dsimp only
  rw [j.evaluate]
  change (j.send (output G K v w) = H.e ↔ _) ∧ _
  constructor
  · rw [← language G K v w,← j.unit]
    exact ⟨j.inj _ _,congrArg _⟩
  · rw [← j.product]
    exact (congrArg j.send (two_steps G K v w)).trans j.unit

/-! Generation of the whole semidirect product. A signed expression
    for each shift suffices. Only two more letters are needed. -/

def addressed (u : Signed X) (b : Bool) : Signed (Control X) :=
  (back (up u) ++ mark b) ++ up u

def writeLamp (code : F → Signed X) : Letter F F → Signed (Control X)
  | .inl i => addressed (code i) false
  | .inr j => addressed (code j) true

theorem addressed_eq (v : X → F) (u : Signed X) (b : Bool) :
    eval (machine G K) (alphabet G K v) (addressed u b) =
      (action G K).lamp
        (if b then h (mixed G K) (eval G v u) else m (mixed G K) (eval G v u)) := by
  unfold machine alphabet addressed seedM seedH
  rw [eval_append,eval_append,eval_back,Action.eval_up,eval_mark]
  cases b <;>
    simp only [Action.controls,Action.conjugate,move_m,move_h,G.left,if_true,if_false,
      Bool.false_eq_true]

theorem write_eq (v : X → F) (code : F → Signed X)
    (correct : ∀ a, eval G v (code a) = a) (w : Word F F) :
    eval (machine G K) (alphabet G K v) (w.bind (writeLamp code)) =
      (action G K).lamp (ofWord (mixed G K) w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.bind_cons,eval_append,ih]
    cases t <;> rw [writeLamp,addressed_eq,Action.lamp_mul,correct] <;> rfl

theorem generated (v : X → F) (gen : ∀ a, ∃ u, eval G v u = a) (z : State G K) :
    ∃ w, eval (machine G K) (alphabet G K v) w = z := by
  obtain ⟨code,correct⟩ := Classical.skolem.mp gen
  obtain ⟨a,x⟩ := z
  induction x using GraphReadout.induct with
  | word w =>
    refine ⟨up (code a) ++ w.bind (writeLamp code),?_⟩
    rw [eval_append,write_eq G K v code correct]
    unfold alphabet machine
    rw [Action.eval_up,correct]
    exact (action G K).split (a,ofWord (mixed G K) w)

end ShiftReadout
