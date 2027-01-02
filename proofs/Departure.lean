/-!
Immediate departures and endpoint waits, for research/departure/departure.md.

An abstract open-set proof. The obstruction needs just one local
complement cover by connected pieces, with no definability elsewhere.
For the positive result the clock is locally compact. The function spaces
use the compact-open topology on arbitrary subsets of continuous maps.
The clock axioms specify exactly which real interval facts are external.
-/
namespace Departure

class Top (X : Type) where
  Op : (X → Prop) → Prop
  whole : Op (fun _ => True)
  inter : ∀ {U V}, Op U → Op V → Op (fun x => U x ∧ V x)
  around : ∀ {U}, (∀ x, U x → ∃ V, Op V ∧ V x ∧ ∀ y, V y → U y) → Op U

open Top

variable {X Y Z I A D : Type} [Top X] [Top Y] [Top Z] [Top I]

def Cont (f : X → Y) := ∀ U, Op U → Op fun x => U (f x)
def Closed (U : X → Prop) := Op fun x => ¬ U x

theorem union {U V : X → Prop} (u : Op U) (v : Op V) : Op fun x => U x ∨ V x := by
  apply around
  rintro x (hx|hx)
  · exact ⟨_,u,hx,fun _ h => .inl h⟩
  exact ⟨_,v,hx,fun _ h => .inr h⟩

theorem Cont.comp {g : Y → Z} {f : X → Y} (outer : Cont g) (inner : Cont f) :
    Cont (fun x => g (f x)) := fun U h => inner _ (outer U h)

theorem identity : Cont (fun x : X => x) := fun _ h => h

theorem const (y : Y) : Cont (fun _ : X => y) := by
  intro U _
  exact around fun _ h => ⟨_,whole,True.intro,fun _ _ => h⟩

instance : Top (X × Y) where
  Op U := ∀ p, U p → ∃ V W, Op V ∧ Op W ∧ V p.1 ∧ W p.2 ∧ ∀ x y, V x → W y → U (x,y)
  whole := fun _ _ => ⟨_,_,whole,whole,True.intro,True.intro,fun _ _ _ _ => True.intro⟩
  inter := by
    intro U V ou ov p h
    obtain ⟨u,v,hu,hv,x,y,ok⟩ := ou p h.1
    obtain ⟨u',v',hu',hv',x',y',ok'⟩ := ov p h.2
    exact ⟨_,_,inter hu hu',inter hv hv',⟨x,x'⟩,⟨y,y'⟩,fun _ _ a b =>
      ⟨ok _ _ a.1 b.1,ok' _ _ a.2 b.2⟩⟩
  around := by
    intro U near p h
    obtain ⟨V,opened,hit,sub⟩ := near p h
    obtain ⟨u,v,hu,hv,x,y,ok⟩ := opened p hit
    exact ⟨_,_,hu,hv,x,y,fun _ _ a b => sub _ (ok _ _ a b)⟩

theorem fst : Cont (fun p : X × Y => p.1) :=
  fun _ h _ hp => ⟨_,_,h,whole,hp,True.intro,fun _ _ a _ => a⟩

theorem snd : Cont (fun p : X × Y => p.2) :=
  fun _ h _ hp => ⟨_,_,whole,h,True.intro,hp,fun _ _ _ b => b⟩

theorem Cont.pair {f : X → Y} {g : X → Z} (u : Cont f) (v : Cont g) :
    Cont (fun x => (f x,g x)) := by
  intro U h
  apply around
  intro p hp
  obtain ⟨a,b,ha,hb,x,y,ok⟩ := h (f p,g p) hp
  exact ⟨_,inter (u _ ha) (v _ hb),⟨x,y⟩,fun _ h => ok _ _ h.1 h.2⟩

/-- Closed pasting on three possibly overlapping pieces. -/
theorem paste {L M R : X → Prop} (l : Closed L) (m : Closed M) (r : Closed R)
    (cover : ∀ x, L x ∨ M x ∨ R x) {f u v w : X → Y} (cu : Cont u) (cv : Cont v)
    (cw : Cont w) (left : ∀ x, L x → f x = u x)
    (mid : ∀ x, M x → f x = v x) (right : ∀ x, R x → f x = w x) : Cont f := by
  intro U h
  have aux (S : X → Prop) (g : X → Y) (ok : ∀ x, S x → f x = g x)
      (x : X) (hit : U (f x)) : ¬ S x ∨ U (g x) := by
    by_cases hs : S x
    · exact .inr (ok x hs ▸ hit)
    exact .inl hs
  apply around
  intro x hit
  refine ⟨_,inter (union l (cu _ h)) (inter (union m (cv _ h)) (union r (cw _ h))),
    ⟨aux _ _ left _ hit,aux _ _ mid _ hit,aux _ _ right _ hit⟩,?_⟩
  intro y hy
  rcases cover y with a | a | a
  · rw [left _ a]; exact hy.1.resolve_left (fun no => no a)
  · rw [mid _ a]; exact hy.2.1.resolve_left (fun no => no a)
  rw [right _ a]; exact hy.2.2.resolve_left (fun no => no a)

/-! A local departure obstruction. Arms are open subsets of the target.
The inverse images need not be connected. -/

def Connected (C : X → Prop) :=
  ∀ U V : X → Prop, Op U → Op V →
    (∀ x, C x → U x ∨ V x) → (∀ x, C x → U x → V x → False) →
    ∀ x y, C x → C y → U x → V y → False

structure Star (r : X → Y) (p : X) (arms : A → Y → Prop) (pieces : D → X → Prop) where
  decode : Cont r
  near : X → Prop
  opened : Op near
  inside : near p
  armOpen : ∀ a, Op (arms a)
  disjoint : ∀ a b y, arms a y → arms b y → a = b
  away : ∀ a, ¬ arms a (r p)
  cover : ∀ x, near x → r x ≠ r p → ∃ d, pieces d x
  connected : ∀ d, Connected (pieces d)
  punctured : ∀ d x, pieces d x → ∃ a, arms a (r x)

variable {r : X → Y} {p : X} {arms : A → Y → Prop} {pieces : D → X → Prop}

theorem Star.one_arm (S : Star r p arms pieces) {a b : A} {d : D} {x y : X}
    (cx : pieces d x) (cy : pieces d y) (ax : arms a (r x)) (by' : arms b (r y)) :
    a = b := by
  apply Classical.byContradiction
  intro ne
  let other := fun y => ∃ i, i ≠ a ∧ arms i y
  have open_other : Op other := by
    apply around
    rintro y ⟨i,ni,hit⟩
    exact ⟨_,S.armOpen i,hit,fun z hz => ⟨i,ni,hz⟩⟩
  refine S.connected d _ _ (S.decode _ (S.armOpen a)) (S.decode _ open_other)
    ?_ ?_ x y cx cy ax ⟨b,Ne.symm ne,by'⟩
  · intro z cz
    obtain ⟨i,hit⟩ := S.punctured d z cz
    by_cases e : i = a
    · exact .inl (e ▸ hit)
    exact .inr ⟨i,e,hit⟩
  rintro z _ hit ⟨i,ni,hit'⟩
  exact ni (S.disjoint _ _ _ hit' hit)

/-- Each arm is followed from a single prescribed pose at times
    arbitrarily close to the initial time. -/
def Exits (r : X → Y) (p : X) (arms : A → Y → Prop) (zero : I) :=
  ∀ a, ∃ e : I → X, Cont e ∧ e zero = p ∧
    ∀ U, Op U → U zero → ∃ t, U t ∧ arms a (r (e t))

theorem Star.injection (S : Star r p arms pieces) {zero : I} (h : Exits r p arms zero) :
    ∃ f : A → D, ∀ a b, f a = f b → a = b := by
  have each (a : A) : ∃ d, ∃ x, pieces d x ∧ arms a (r x) := by
    obtain ⟨e,c,start,fast⟩ := h a
    obtain ⟨t,near,hit⟩ := fast _ (c _ S.opened) (start.symm ▸ S.inside)
    have ne : r (e t) ≠ r p := fun eq => S.away a (eq ▸ hit)
    obtain ⟨d,part⟩ := S.cover _ near ne
    exact ⟨d,_,part,hit⟩
  obtain ⟨f,whereAt⟩ := Classical.skolem.mp each
  refine ⟨f,?_⟩
  intro a b eq
  obtain ⟨x,cx,hit⟩ := whereAt a
  obtain ⟨y,cy,hit'⟩ := whereAt b
  rw [eq] at cx
  exact S.one_arm cx cy hit hit'

theorem no_fork {pieces : Bool → X → Prop} (S : Star r p arms pieces)
    (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (zero : I) :
    ¬ Exits r p arms zero := by
  intro h
  obtain ⟨f,inj⟩ := S.injection h
  have x : f a ≠ f b := fun e => ab (inj _ _ e)
  have y : f a ≠ f c := fun e => ac (inj _ _ e)
  have z : f b ≠ f c := fun e => bc (inj _ _ e)
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
    simp [ha,hb,hc] at x y z

def ExactAt (r : X → Y) (p : X) (zero : I) :=
  ∀ g : I → Y, Cont g → g zero = r p →
    ∃ e : I → X, Cont e ∧ e zero = p ∧ ∀ t, r (e t) = g t

def Radial (arms : A → Y → Prop) (root : Y) (zero : I) :=
  ∀ a, ∃ g : I → Y, Cont g ∧ g zero = root ∧
    ∀ U, Op U → U zero → ∃ t, U t ∧ arms a (g t)

theorem exact_exits {zero : I} (radial : Radial arms (r p) zero) (exactTime : ExactAt r p zero) :
    Exits r p arms zero := by
  intro a
  obtain ⟨g,c,root,fast⟩ := radial a
  obtain ⟨e,h,atRoot,lift⟩ := exactTime g c root
  refine ⟨e,h,atRoot,?_⟩
  intro U o u
  obtain ⟨t,hit,arm⟩ := fast U o u
  exact ⟨t,hit,by rw [lift]; exact arm⟩

theorem obstructed {pieces : Bool → X → Prop} (S : Star r p arms pieces)
    (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {zero : I}
    (radial : Radial arms (r p) zero) : ¬ ExactAt r p zero :=
  fun h => no_fork S a b c ab ac bc zero (exact_exits radial h)

/-! Compact-open topology on an arbitrary restricted path space. -/

def Compact (K : I → Prop) :=
  ∀ (J : Type) (U : J → I → Prop), (∀ j, Op (U j)) →
    (∀ t, K t → ∃ j, U j t) → ∃ js : List J, ∀ t, K t → ∃ j ∈ js, U j t

def CompactNear (I : Type) [Top I] :=
  ∀ t : I, ∀ U, Op U → U t → ∃ V K, Op V ∧ V t ∧ Compact K ∧
    (∀ s, V s → K s) ∧ ∀ s, K s → U s

theorem finite_inter (U : A → X → Prop) (opened : ∀ i, Op (U i)) (l : List A) :
    Op (fun x => ∀ i ∈ l, U i x) := by
  induction l with
  | nil => simpa using (whole (X := X))
  | cons i l ih =>
    simpa only [List.forall_mem_cons] using inter (opened i) ih

theorem tube {K : I → Prop} (compact : Compact K) {U : X × I → Prop} (h : Op U) :
    Op (fun x => ∀ t, K t → U (x,t)) := by
  apply around
  intro x hit
  let J := {z : (X → Prop) × (I → Prop) //
    Op z.1 ∧ Op z.2 ∧ z.1 x ∧ ∀ y t, z.1 y → z.2 t → U (y,t)}
  have cover (t : I) (ht : K t) : ∃ j : J, j.val.2 t := by
    obtain ⟨V,W,oV,oW,a,b,sub⟩ := h (x,t) (hit t ht)
    exact ⟨⟨(V,W),oV,oW,a,sub⟩,b⟩
  obtain ⟨l,small⟩ := compact J (fun j => j.val.2) (fun j => j.property.2.1) cover
  refine ⟨_,finite_inter (fun j : J => j.val.1) (fun j => j.property.1) l,
    fun j _ => j.property.2.2.1,?_⟩
  intro y inside t ht
  obtain ⟨j,mem,ok⟩ := small t ht
  exact j.property.2.2.2 y t (inside j mem) ok

structure Path (I X : Type) [Top I] [Top X] (L : (I → X) → Prop) where
  run : I → X
  cont : Cont run
  legal : L run

namespace Path

variable {L : (I → X) → Prop}

/-- The simplest neighborhoods require every time in K to land in U. -/
def InBox (K : I → Prop) (U : X → Prop) (e : Path I X L) :=
  ∀ t, K t → U (e.run t)

def Boxes (f : Z → Path I X L) :=
  ∀ K U, Compact K → Op U → Op (fun z => InBox K U (f z))

/-- Final test against every parametrization continuous for all subbasic
    compact-open tests. Equivalently the topology generated by those tests. -/
instance : Top (Path I X L) where
  Op U := ∀ (Z : Type) [Top Z] (f : Z → Path I X L), Boxes f → Op fun z => U (f z)
  whole := fun _ _ _ _ => whole
  inter := fun h g Z _ f m => inter (h Z f m) (g Z f m)
  around := by
    intro U near Z _ f m
    apply around
    intro z h
    obtain ⟨V,o,hit,sub⟩ := near _ h
    exact ⟨_,o Z f m,hit,fun y hy => sub (f y) hy⟩

theorem box {K : I → Prop} {U : X → Prop} (k : Compact K) (h : Op U) :
    Op (InBox (L := L) K U) := fun _ _ _ b => b K U k h

theorem evaluation (localCompact : CompactNear I) :
    Cont (fun z : Path I X L × I => z.1.run z.2) := by
  intro U h
  intro z hit
  obtain ⟨V,K,o,v,k,vk,ku⟩ := localCompact z.2 _ (z.1.cont _ h) hit
  exact ⟨_,V,box k h,o,ku,v,fun p s sub m => sub s (vk _ m)⟩

theorem curry (f : Z → Path I X L)
    (h : Cont (fun z : Z × I => (f z.1).run z.2)) : Cont f := by
  intro U openU
  exact openU Z f (fun _ _ k u => tube k (h _ u))

theorem ext {x y : Path I X L} (eq : ∀ t, x.run t = y.run t) : x = y := by
  cases x; cases y
  simp only [Path.mk.injEq]
  exact funext eq

end Path

/-! A continuous clock with two variable endpoint waits. On the
unit interval use progress(s,t) = clamp((3t−s)/(3−2s),0,1),
degree(s,t) = min(s,3t,3(1−t)). At s=1 use the three closed thirds.
The pair of formulas has no division by s, even at s=0. -/

structure Clock (I : Type) [Top I] where
  compactNear : CompactNear I
  zero : I
  one : I
  progress : I × I → I
  degree : I × I → I
  move : Cont progress
  change : Cont degree
  atZero : ∀ s, progress (s,zero) = zero
  atOne : ∀ s, progress (s,one) = one
  fixedLeft : ∀ s, degree (s,zero) = zero
  fixedRight : ∀ s, degree (s,one) = zero
  initial : ∀ t, progress (zero,t) = t
  idle : ∀ t, degree (zero,t) = zero
  L : I → Prop
  M : I → Prop
  R : I → Prop
  cL : Closed L
  cM : Closed M
  cR : Closed R
  cover : ∀ t, L t ∨ M t ∨ R t
  separate : ∀ t, L t → R t → False
  first : L zero
  last : R one
  left : ∀ t, L t → progress (one,t) = zero
  mid : ∀ t, M t → degree (one,t) = one
  right : ∀ t, R t → progress (one,t) = one

variable (C : Clock I)

/-- A deformation to a section that fixes the decoder. Pointwise
    fixation of the section during the deformation is unnecessary. -/
structure Device (C : Clock I) (X Y : Type) [Top X] [Top Y] where
  read : X → Y
  place : Y → X
  H : I × X → X
  decoder : Cont read
  sectionC : Cont place
  joint : Cont H
  reports : ∀ y, read (place y) = y
  initial : ∀ x, H (C.zero,x) = x
  final : ∀ x, H (C.one,x) = place (read x)
  same : ∀ s x, read (H (s,x)) = read x

def Stable (L : (I → Y) → Prop) :=
  ∀ g, L g → ∀ s, L (fun t => g (C.progress (s,t)))

def Between (p q : X) (L : (I → X) → Prop) (f : I → X) :=
  f C.zero = p ∧ f C.one = q ∧ L f

namespace Device

variable {C : Clock I} (D : Device C X Y) (p q : X) (L : (I → Y) → Prop)

abbrev Plays := Path I X (Between C p q (fun f => L (fun t => D.read (f t))))
abbrev Seen := Path I Y (Between C (D.read p) (D.read q) L)

def decode (e : D.Plays p q L) : D.Seen p q L where
  run t := D.read (e.run t)
  cont := D.decoder.comp e.cont
  legal := ⟨congrArg D.read e.legal.1,congrArg D.read e.legal.2.1,e.legal.2.2⟩

theorem decode_cont : Cont (D.decode p q L) :=
  Path.curry _ (D.decoder.comp (Path.evaluation C.compactNear))

/-- For choosing a lift, the two outside strips depend only on the
    physical endpoints. On the middle strip follow the section. -/
noncomputable def liftAt (g : D.Seen p q L) (t : I) : X :=
  @ite X (C.L t) (Classical.propDecidable _)
    (D.H (C.degree (C.one,t),p))
    (@ite X (C.R t) (Classical.propDecidable _)
      (D.H (C.degree (C.one,t),q))
      (D.place (g.run (C.progress (C.one,t)))))

theorem lift_left (g : D.Seen p q L) (t : I) (h : C.L t) :
    D.liftAt p q L g t = D.H (C.degree (C.one,t),p) :=
  if_pos h

theorem lift_right (g : D.Seen p q L) (t : I) (h : C.R t) :
    D.liftAt p q L g t = D.H (C.degree (C.one,t),q) := by
  unfold liftAt
  rw [if_neg (fun hl => C.separate _ hl h),if_pos h]

theorem lift_mid (g : D.Seen p q L) (t : I) (h : C.M t) :
    D.liftAt p q L g t = D.place (g.run (C.progress (C.one,t))) := by
  by_cases left : C.L t
  · rw [D.lift_left p q L g t left,C.mid _ h,D.final,C.left _ left,g.legal.1]
  by_cases right : C.R t
  · rw [D.lift_right p q L g t right,C.mid _ h,D.final,C.right _ right,g.legal.2.1]
  unfold liftAt
  rw [if_neg left,if_neg right]

theorem lift_read (g : D.Seen p q L) (t : I) :
    D.read (D.liftAt p q L g t) = g.run (C.progress (C.one,t)) := by
  rcases C.cover t with h|h|h
  · rw [D.lift_left p q L g t h,D.same,C.left _ h,g.legal.1]
  · rw [D.lift_mid p q L g t h,D.reports]
  rw [D.lift_right p q L g t h,D.same,C.right _ h,g.legal.2.1]

theorem lift_joint :
    Cont (fun z : D.Seen p q L × I => D.liftAt p q L z.1 z.2) := by
  let S := D.Seen p q L
  have t : Cont (fun z : S × I => z.2) := snd
  have clock := (const C.one).pair t
  have depth := C.change.comp clock
  have left := D.joint.comp (depth.pair (const p))
  have right := D.joint.comp (depth.pair (const q))
  have eval : Cont (fun z : S × I => z.1.run z.2) := Path.evaluation C.compactNear
  have mid := D.sectionC.comp (eval.comp (fst.pair (C.move.comp clock)))
  exact paste (X := S × I) (L := fun z => C.L z.2) (M := fun z => C.M z.2) (R := fun z => C.R z.2)
    (t _ C.cL) (t _ C.cM) (t _ C.cR) (fun z => C.cover z.2) left mid right
    (fun z => D.lift_left p q L z.1 z.2) (fun z => D.lift_mid p q L z.1 z.2)
    (fun z => D.lift_right p q L z.1 z.2)

variable (stable : Stable C L)

noncomputable def lift (stable : Stable C L) (g : D.Seen p q L) : D.Plays p q L where
  run := D.liftAt p q L g
  cont := (D.lift_joint p q L).comp ((const g).pair identity)
  legal := by
    refine ⟨?_,?_,?_⟩
    · rw [D.lift_left p q L g _ C.first,C.fixedLeft,D.initial]
    · rw [D.lift_right p q L g _ C.last,C.fixedRight,D.initial]
    have eq := funext (D.lift_read p q L g)
    dsimp only
    rw [eq]
    exact stable g.run g.legal.2.2 C.one

theorem lift_cont (stable : Stable C L) : Cont (D.lift p q L stable) :=
  Path.curry _ (D.lift_joint p q L)

def delay (stable : Stable C L) (z : I × D.Seen p q L) : D.Seen p q L where
  run t := z.2.run (C.progress (z.1,t))
  cont := z.2.cont.comp (C.move.comp ((const z.1).pair identity))
  legal := by
    refine ⟨?_,?_,stable _ z.2.legal.2.2 z.1⟩
    · simp only [C.atZero,z.2.legal.1]
    simp only [C.atOne,z.2.legal.2.1]

theorem delay_cont (stable : Stable C L) : Cont (D.delay p q L stable) := by
  let S := D.Seen p q L
  have par : Cont (fun z : (I × S) × I => z.1) := fst
  have time : Cont (fun z : (I × S) × I => z.2) := snd
  have step := C.move.comp ((fst.comp par).pair time)
  have eval : Cont (fun z : S × I => z.1.run z.2) := Path.evaluation C.compactNear
  exact Path.curry _ (eval.comp ((snd.comp par).pair step))

/-- One formula covers both joins and the vanishing-strip limit.
    At a fixed stage, every inserted endpoint segment runs inside its fiber. -/
def adjust (stable : Stable C L) (z : I × D.Plays p q L) : D.Plays p q L where
  run t := D.H (C.degree (z.1,t),z.2.run (C.progress (z.1,t)))
  cont := D.joint.comp ((C.change.comp ((const z.1).pair identity)).pair
    (z.2.cont.comp (C.move.comp ((const z.1).pair identity))))
  legal := by
    refine ⟨?_,?_,?_⟩
    · simp only [C.fixedLeft,C.atZero,D.initial,z.2.legal.1]
    · simp only [C.fixedRight,C.atOne,D.initial,z.2.legal.2.1]
    simp only [D.same]
    exact stable _ z.2.legal.2.2 z.1

theorem adjust_cont (stable : Stable C L) : Cont (D.adjust p q L stable) := by
  let S := D.Plays p q L
  have par : Cont (fun z : (I × S) × I => z.1) := fst
  have time : Cont (fun z : (I × S) × I => z.2) := snd
  have clock := (fst.comp par).pair time
  have eval : Cont (fun z : S × I => z.1.run z.2) := Path.evaluation C.compactNear
  have play := eval.comp ((snd.comp par).pair (C.move.comp clock))
  exact Path.curry _ (D.joint.comp ((C.change.comp clock).pair play))

theorem commutes (stable : Stable C L) (s : I) (e : D.Plays p q L) :
    D.decode p q L (D.adjust p q L stable (s,e)) =
      D.delay p q L stable (s,D.decode p q L e) :=
  Path.ext fun _ => D.same _ _

theorem adjust_start (stable : Stable C L) (e : D.Plays p q L) :
    D.adjust p q L stable (C.zero,e) = e := by
  apply Path.ext
  intro t
  simp only [adjust,C.idle,C.initial,D.initial]

theorem adjust_finish (stable : Stable C L) (e : D.Plays p q L) :
    D.adjust p q L stable (C.one,e) = D.lift p q L stable (D.decode p q L e) := by
  apply Path.ext
  intro t
  change D.H (C.degree (C.one,t),e.run (C.progress (C.one,t))) =
    D.liftAt p q L (D.decode p q L e) t
  rcases C.cover t with h|h|h
  · rw [D.lift_left p q L _ t h,C.left _ h,e.legal.1]
  · rw [D.lift_mid p q L _ t h,C.mid _ h,D.final]
    rfl
  rw [D.lift_right p q L _ t h,C.right _ h,e.legal.2.1]

theorem delay_start (stable : Stable C L) (g : D.Seen p q L) :
    D.delay p q L stable (C.zero,g) = g := by
  apply Path.ext
  intro t
  simp only [delay,C.initial]

theorem delay_finish (stable : Stable C L) (g : D.Seen p q L) :
    D.delay p q L stable (C.one,g) = D.decode p q L (D.lift p q L stable g) :=
  Path.ext fun t => (D.lift_read p q L g t).symm

end Device

/-- Both composite maps are continuously homotopic to the identity,
    through the very same endpoint-restricted spaces. -/
structure Equivalence (C : Clock I) (f : X → Y) (g : Y → X)
    (H : I × X → X) (K : I × Y → Y) : Prop where
  forward : Cont f
  backward : Cont g
  first : Cont H
  second : Cont K
  initialH : ∀ x, H (C.zero,x) = x
  finalH : ∀ x, H (C.one,x) = g (f x)
  initialK : ∀ y, K (C.zero,y) = y
  finalK : ∀ y, K (C.one,y) = f (g y)
  coherent : ∀ s x, f (H (s,x)) = K (s,f x)

theorem paused {C : Clock I} (D : Device C X Y) (p q : X) (L : (I → Y) → Prop)
    (stable : Stable C L) :
    Equivalence C (D.decode p q L) (D.lift p q L stable)
      (D.adjust p q L stable) (D.delay p q L stable) :=
  ⟨D.decode_cont p q L,D.lift_cont p q L stable,D.adjust_cont p q L stable,
    D.delay_cont p q L stable,D.adjust_start p q L stable,D.adjust_finish p q L stable,
    D.delay_start p q L stable,D.delay_finish p q L stable,D.commutes p q L stable⟩

/-! Combining a hardware decoder with a second collapse, or operating
    two devices in parallel under the same waiting schedule. -/
namespace Device
variable {C : Clock I} (D : Device C X Y) (E : Device C Y Z)

noncomputable def stackedAt (z : I × X) :=
  @ite X (C.L z.1) (Classical.propDecidable _)
    (D.H (C.degree (C.one,z.1),z.2))
    (D.place (E.H (C.progress (C.one,z.1),D.read z.2)))

theorem stacked_cont : Cont (D.stackedAt E) := by
  have time : Cont (fun z : I × X => z.1) := fst
  have clock := (const C.one).pair time
  have early := D.joint.comp ((C.change.comp clock).pair snd)
  have late := D.sectionC.comp
    (E.joint.comp ((C.move.comp clock).pair (D.decoder.comp snd)))
  refine paste (X := I × X) (L := fun z => C.L z.1)
    (M := fun z => C.M z.1) (R := fun z => C.R z.1)
    (time _ C.cL) (time _ C.cM) (time _ C.cR) (fun z => C.cover z.1) early late late ?_ ?_ ?_
  · exact fun z h => if_pos h
  · intro z h
    by_cases left : C.L z.1
    · simp only [stackedAt,if_pos left,C.mid _ h,C.left _ left,D.final,E.initial]
    exact if_neg left
  exact fun z h => if_neg (fun l => C.separate _ l h)

noncomputable def stack : Device C X Z where
  read x := E.read (D.read x)
  place z := D.place (E.place z)
  H := D.stackedAt E
  decoder := E.decoder.comp D.decoder
  sectionC := D.sectionC.comp E.sectionC
  joint := D.stacked_cont E
  reports z := by simp only [D.reports,E.reports]
  initial x := by simp only [stackedAt,if_pos C.first,C.fixedLeft,D.initial]
  final x := by
    have late : ¬ C.L C.one := fun l => C.separate _ l C.last
    simp only [stackedAt,if_neg late,C.atOne,E.final]
  same s x := by
    by_cases left : C.L s
    · simp only [stackedAt,if_pos left,D.same]
    simp only [stackedAt,if_neg left,D.reports,E.same]

def parallel {W : Type} [Top W] (F : Device C Z W) : Device C (X × Z) (Y × W) where
  read x := (D.read x.1,F.read x.2)
  place y := (D.place y.1,F.place y.2)
  H z := (D.H (z.1,z.2.1),F.H (z.1,z.2.2))
  decoder := (D.decoder.comp fst).pair (F.decoder.comp snd)
  sectionC := (D.sectionC.comp fst).pair (F.sectionC.comp snd)
  joint := (D.joint.comp (fst.pair (fst.comp snd))).pair
    (F.joint.comp (fst.pair (snd.comp snd)))
  reports z := by simp only [D.reports,F.reports]
  initial x := by simp only [D.initial,F.initial]
  final x := by simp only [D.final,F.final]
  same s x := by simp only [D.same,F.same]

theorem stack_pause (p q : X) (L : (I → Z) → Prop) (stable : Stable C L) :
    Equivalence C ((D.stack E).decode p q L) ((D.stack E).lift p q L stable)
      ((D.stack E).adjust p q L stable) ((D.stack E).delay p q L stable) :=
  paused _ _ _ _ stable

end Device

/-! Any condition on all finite ordered samples survives the waits.
    For example a test can cap the sum of costs on adjacent sample pairs,
    or forbid a list of alternating events. The order here allows ties. -/
namespace Samples

variable {C : Clock I} (before : I → I → Prop)

inductive Along (g : I → Y) : I → List Y → Prop
  | stop (s : I) : Along g s []
  | step {s t : I} {xs : List Y} :
    before s t → Along g t xs → Along g s (g t :: xs)

def Allowed (zero : I) (rule : List Y → Prop) (g : I → Y) :=
  ∀ xs, Along before g zero xs → rule xs

omit [Top Y] [Top I] in
theorem pullback (f : I → I) (mono : ∀ s t, before s t → before (f s) (f t))
    (g : I → Y) {s : I} {xs : List Y}
    (h : Along before (fun t => g (f t)) s xs) : Along before g (f s) xs := by
  induction h with
  | stop => exact .stop _
  | step le _ ih => exact .step (mono _ _ le) ih

omit [Top Y] in
theorem stable (rule : List Y → Prop)
    (mono : ∀ s t u, before t u → before (C.progress (s,t)) (C.progress (s,u))) :
    Stable C (Allowed before C.zero rule) := by
  intro g allowed s xs h
  have old := pullback before (fun t => C.progress (s,t)) (mono s) g h
  simp only [C.atZero] at old
  exact allowed _ old

theorem restricted (D : Device C X Y) (p q : X) (rule : List Y → Prop)
    (mono : ∀ s t u, before t u → before (C.progress (s,t)) (C.progress (s,u))) :
    let L := Allowed before C.zero rule
    let h : Stable C L := stable before rule mono
    Equivalence C (D.decode p q L) (D.lift p q L h)
      (D.adjust p q L h) (D.delay p q L h) :=
  paused D p q _ (stable before rule mono)

end Samples

/-! Two positive criteria for exact lifts. A parametrization need not
    be injective. For the strip fold take D to be the hidden real line.
    Endpoint representatives may be chosen independently. -/

def BothEnds (r : X → Y) (a b : I) :=
  ∀ p q g, Cont g → g a = r p → g b = r q →
    ∃ e : I → X, Cont e ∧ e a = p ∧ e b = q ∧ ∀ t, r (e t) = g t

theorem at_section {j : Y → X} (jc : Cont j) (sec : ∀ y, r (j y) = y)
    (y : Y) (a : I) : ExactAt r (j y) a := by
  intro g cg root
  rw [sec] at root
  exact ⟨fun t => j (g t),jc.comp cg,congrArg j root,fun t => sec _⟩

theorem factor [Top D] (F : Y × D → X) (fc : Cont F)
    (reports : ∀ y d, r (F (y,d)) = y) (onto : ∀ p, ∃ z, F z = p)
    (a b : I) (join : ∀ d e : D, ∃ h : I → D, Cont h ∧ h a = d ∧ h b = e) :
    BothEnds r a b := by
  intro p q g cg lo hi
  obtain ⟨⟨u,d⟩,rfl⟩ := onto p
  obtain ⟨⟨v,e⟩,rfl⟩ := onto q
  obtain ⟨h,ch,l,r'⟩ := join d e
  rw [reports] at lo hi
  exact ⟨fun t => F (g t,h t),fc.comp (cg.pair ch),by simp [lo,l],by simp [hi,r'],
    fun _ => reports _ _⟩

theorem product_ends (a b : I) (join : ∀ x y : X, ∃ h : I → X, Cont h ∧ h a = x ∧ h b = y) :
    BothEnds (fun z : Y × X => z.1) a b :=
  factor (fun z => z) identity (fun _ _ => rfl) (fun p => ⟨p,rfl⟩) a b join

theorem both_implies_start {a b : I} (onto : ∀ y, ∃ x, r x = y)
    (h : BothEnds r a b) (p : X) : ExactAt r p a := by
  intro g c root
  obtain ⟨q,eq⟩ := onto (g b)
  obtain ⟨e,ce,lo,_,ok⟩ := h p q g c root eq.symm
  exact ⟨e,ce,lo,ok⟩

/-! Concrete finite topological illustration. This example isolates
    dependence on the prescribed hidden start. It is not a manifold.
    Every neighborhood of false on this test clock contains true. -/

namespace Fork

inductive Arm | left | right | top
inductive Target | root | tip (a : Arm)
inductive Pose | stuck | ready | exit (a : Arm)
open Arm Target Pose

local instance : Top Bool where
  Op U := U false → U true
  whole := fun _ => True.intro
  inter := fun l r h => ⟨l h.1,r h.2⟩
  around := by
    intro U near h
    obtain ⟨_,o,hit,sub⟩ := near false h
    exact sub _ (o hit)

instance : Top Target where
  Op U := U root → ∀ a, U (tip a)
  whole := fun _ _ => True.intro
  inter := fun l r h a => ⟨l h.1 a,r h.2 a⟩
  around := by
    intro U near h a
    obtain ⟨_,o,hit,sub⟩ := near root h
    exact sub _ (o hit a)

instance : Top Pose where
  Op U := (U ready → ∀ a, U (exit a)) ∧ (U stuck → U (exit left) ∧ U (exit right))
  whole := ⟨fun _ _ => True.intro,fun _ => ⟨True.intro,True.intro⟩⟩
  inter := fun l r => ⟨fun h a => ⟨l.1 h.1 a,r.1 h.2 a⟩,fun h =>
    ⟨⟨(l.2 h.1).1,(r.2 h.2).1⟩,⟨(l.2 h.1).2,(r.2 h.2).2⟩⟩⟩
  around := by
    intro U near
    constructor
    · intro h a
      obtain ⟨_,o,hit,sub⟩ := near ready h
      exact sub _ (o.1 hit a)
    intro h
    obtain ⟨_,o,hit,sub⟩ := near stuck h
    exact ⟨sub _ (o.2 hit).1,sub _ (o.2 hit).2⟩

def read : Pose → Target
  | exit a => tip a
  | _ => root

def place : Target → Pose
  | tip a => exit a
  | root => ready

def spokes (a : Arm) (y : Target) := y = tip a

def point (b : Bool) := if b then exit left else exit right

def localFork : Star read stuck spokes (fun b x => x = point b) where
  decode := fun U o => ⟨fun h a => o h a,fun h => ⟨o h left,o h right⟩⟩
  near x := x = stuck ∨ x = exit left ∨ x = exit right
  opened := by
    constructor
    · rintro (h|h|h) <;> contradiction
    exact fun _ => ⟨.inr (.inl rfl),.inr (.inr rfl)⟩
  inside := .inl rfl
  armOpen := fun _ h => by contradiction
  disjoint := fun _ _ _ x y => Target.tip.inj (x.symm.trans y)
  away := fun _ h => by contradiction
  cover := by
    rintro x (rfl|rfl|rfl) outside
    · exact (outside rfl).elim
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  connected := by
    rintro d U V _ _ _ apart x y rfl rfl u v
    exact apart _ rfl u v
  punctured := by
    rintro d _ rfl
    cases d
    · exact ⟨right,rfl⟩
    exact ⟨left,rfl⟩

theorem radial : Radial spokes (read stuck) false := by
  intro a
  exact ⟨fun t => if t then tip a else root,fun U o h => o h a,rfl,
    fun _ o h => ⟨true,o h,rfl⟩⟩

theorem same_reading : read ready = read stuck ∧
    ExactAt read ready false ∧ ¬ ExactAt read stuck false := by
  have jc : Cont place := fun _ o => fun h a => o.1 h a
  have sec (y) : read (place y) = y := by cases y <;> rfl
  exact ⟨rfl,at_section jc sec root false,
    obstructed localFork left right top (by intro h; contradiction)
      (by intro h; contradiction) (by intro h; contradiction) radial⟩

end Fork
end Departure
