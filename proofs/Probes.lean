prelude
import Init.Core
import Init.Tactics
import Init.Data.Nat.Basic
import Init.Data.List.Basic

/-!
A subdivision has 1 + extra l steps on every edge with label l.
Entering a band selects an edge. In its interior, steps are relative
to that departure, even after reversals. Only stations can end a run.
-/

namespace Probes

universe u v w

inductive Key (L : Type v) where
  | enter (l : L)
  | away
  | back

inductive Place (S : Type u) where
  | station (x : S)
  | inside (x y : S) (i j : Nat)

variable {S : Type u} {L : Type v} {T : Type w}

/-- At an interior point i counts steps from the first interior point
and j counts steps to the last. The same edge is kept until exit. -/
inductive Run (R : S → L → S → Prop) (extra : L → Nat) :
    Place S → List (Key L) → S → Prop where
  | stop (x) : Run R extra (.station x) [] x
  | short {x y z l t} : R x l y → extra l = 0 →
      Run R extra (.station y) t z → Run R extra (.station x) (.enter l :: t) z
  | start {x y z l t n} : R x l y → extra l = n + 1 →
      Run R extra (.inside x y 0 n) t z → Run R extra (.station x) (.enter l :: t) z
  | forth {x y i j t z} : Run R extra (.inside x y (i+1) j) t z →
      Run R extra (.inside x y i (j+1)) (.away :: t) z
  | reverse {x y i j t z} : Run R extra (.inside x y i (j+1)) t z →
      Run R extra (.inside x y (i+1) j) (.back :: t) z
  | arrive {x y i t z} : Run R extra (.station y) t z →
      Run R extra (.inside x y i 0) (.away :: t) z
  | home {x y j t z} : Run R extra (.station x) t z →
      Run R extra (.inside x y 0 j) (.back :: t) z

def doubled (_ : L) : Nat := 1

def squash : Place S → Place S
  | .station x => .station x
  | .inside x y _ _ => .inside x y 0 0

/-- Alignment compares only phase and offset, never the chosen vertices. -/
inductive Aligned : Place S → Place T → Prop where
  | seats {x : S} {a : T} : Aligned (.station x) (.station a)
  | band {x y : S} {a b : T} {i j} : Aligned (.inside x y i j) (.inside a b i j)

variable {R : S → L → S → Prop} {extra : L → Nat}
variable {x y z : S} {t : List (Key L)} {l : L} {n i j : Nat}

theorem unit_iff (h : extra l = 0) :
    Run R extra (.station x) (.enter l :: t) z ↔
    Exists (fun a => R x l a ∧ Run R extra (.station a) t z) := by
  constructor
  case mp =>
    intro run
    cases run with
    | short e _ r => exact ⟨_, e, r⟩
    | start _ k _ => cases (Eq.trans h.symm k)
  case mpr => exact fun p => Exists.elim p (fun _ f => Run.short f.1 h f.2)

theorem wide_iff (h : extra l = n + 1) :
    Run R extra (.station x) (.enter l :: t) z ↔
    Exists (fun a => R x l a ∧ Run R extra (.inside x a 0 n) t z) := by
  constructor
  case mp =>
    intro run
    cases run with
    | short _ k _ => cases (Eq.trans h.symm k)
    | start e k r =>
      cases Nat.succ.inj (Eq.trans h.symm k)
      exact ⟨_, e, r⟩
  case mpr => exact fun p => Exists.elim p (fun _ f => Run.start f.1 h f.2)

theorem forth_iff :
    Run R extra (.inside x y i (j+1)) (.away :: t) z ↔
    Run R extra (.inside x y (i+1) j) t z := by
  constructor
  case mp =>
    intro r
    cases r with
    | forth q => exact q
  case mpr => exact Run.forth

theorem reverse_iff :
    Run R extra (.inside x y (i+1) j) (.back :: t) z ↔
    Run R extra (.inside x y i (j+1)) t z := by
  constructor
  case mp =>
    intro r
    cases r with
    | reverse q => exact q
  case mpr => exact Run.reverse

theorem arrive_iff :
    Run R extra (.inside x y i 0) (.away :: t) z ↔
    Run R extra (.station y) t z := by
  constructor
  case mp =>
    intro r
    cases r with
    | arrive q => exact q
  case mpr => exact Run.arrive

theorem home_iff :
    Run R extra (.inside x y 0 j) (.back :: t) z ↔
    Run R extra (.station x) t z := by
  constructor
  case mp =>
    intro r
    cases r with
    | home q => exact q
  case mpr => exact Run.home

/-- A doubled script uses only probes present at the indicated widths. -/
inductive Ready (extra : L → Nat) : List (Key L) → Prop where
  | nil : Ready extra []
  | cross {l t} : Ready extra t → Ready extra (.enter l :: .away :: t)
  | probe {l t n} : extra l = n + 1 → Ready extra t → Ready extra (.enter l :: .back :: t)

/-- At an interior cut the next retained step exits this band. Its
departure key will be restored later, at the induction step for entry. -/
def Legal (extra : L → Nat) : Place S → List (Key L) → Prop
  | .station _, d => Ready extra d
  | .inside _ _ _ _, d => ∀ l n, extra l = n + 1 → Ready extra (.enter l :: d)

/-- One successful run fixes the common timing. A single doubled word then
preserves the *entire* terminal relation for every aligned machine. -/
theorem normalize {p : Place S} (r : Run R extra p t z) :
    Exists (fun d : List (Key L) => Legal extra p d ∧
      ∀ {U : Type u} (G : U → L → U → Prop) (q : Place U) (v : U), Aligned p q →
        (Run G extra q t v ↔ Run G doubled (squash q) d v)) := by
  induction r with
  | stop =>
    refine ⟨[], Ready.nil, ?_⟩
    intro U G q v a
    cases a
    constructor
    case mp =>
      intro h
      cases h
      exact Run.stop _
    case mpr =>
      intro h
      cases h
      exact Run.stop _
  | @short x y _ l t _ width _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨.enter l :: .away :: d, Ready.cross cert.1, ?_⟩
    intro U G q v a
    cases a
    constructor
    case mp =>
      intro h
      exact Exists.elim ((unit_iff width).mp h) (fun b f =>
        Run.start (n := 0) f.1 rfl (Run.arrive ((hd G (.station b) v .seats).mp f.2)))
    case mpr =>
      intro h
      apply Exists.elim ((wide_iff (n := 0) (extra := doubled) (l := l) rfl).mp h)
      intro b f
      exact Run.short f.1 width ((hd G (.station b) v .seats).mpr (arrive_iff.mp f.2))
  | @start x y _ l t n _ width _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨.enter l :: d, cert.1 l n width, ?_⟩
    intro U G q v a
    cases a with
    | @seats _ c =>
      constructor
      case mp =>
        intro h
        exact Exists.elim ((wide_iff width).mp h) (fun b f =>
          Run.start (n := 0) f.1 rfl ((hd G (.inside c b 0 n) v .band).mp f.2))
      case mpr =>
        intro h
        apply Exists.elim ((wide_iff (n := 0) (extra := doubled) (l := l) rfl).mp h)
        intro b f
        exact Run.start f.1 width ((hd G (.inside c b 0 n) v .band).mpr f.2)
  | @forth x y i j t _ _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨d, cert.1, ?_⟩
    intro U G q v a
    cases a with
    | @band _ _ c b _ _ =>
      exact forth_iff.trans (hd G (.inside c b (i+1) j) v .band)
  | @reverse x y i j t _ _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨d, cert.1, ?_⟩
    intro U G q v a
    cases a with
    | @band _ _ c b _ _ =>
      exact reverse_iff.trans (hd G (.inside c b i (j+1)) v .band)
  | arrive _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨.away :: d, fun _ _ _ => Ready.cross cert.1, ?_⟩
    intro U G q v a
    cases a with
    | @band _ _ _ b _ _ =>
      exact arrive_iff.trans ((hd G (.station b) v .seats).trans arrive_iff.symm)
  | home _ ih =>
    apply Exists.elim ih
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    refine ⟨.back :: d, fun _ _ width => Ready.probe width cert.1, ?_⟩
    intro U G q v a
    cases a with
    | @band _ _ c _ _ _ =>
      exact home_iff.trans ((hd G (.station c) v .seats).trans home_iff.symm)

def steps (t : List (Key L)) : Nat → List (Key L)
  | 0 => t
  | n+1 => .away :: steps t n

/-- Expansion is used only on Ready scripts. -/
def stretch (extra : L → Nat) : List (Key L) → List (Key L)
  | .enter l :: .away :: t => .enter l :: steps (stretch extra t) (extra l)
  | .enter l :: .back :: t => .enter l :: .back :: stretch extra t
  | _ => []

theorem through_iff :
    Run R extra (.inside x y i j) (steps t (j+1)) z ↔ Run R extra (.station y) t z := by
  induction j generalizing i with
  | zero => exact arrive_iff
  | succ _ ih => exact forth_iff.trans ih

theorem cross_iff :
    Run R extra (.station x) (.enter l :: steps t (extra l)) z ↔
    Exists (fun a => R x l a ∧ Run R extra (.station a) t z) := by
  cases e : extra l with
  | zero => exact unit_iff e
  | succ n =>
    constructor
    case mp =>
      intro h
      exact Exists.elim ((wide_iff e).mp h) (fun a f => ⟨a, f.1, through_iff.mp f.2⟩)
    case mpr =>
      intro h
      exact Exists.elim h (fun a f => Run.start f.1 e (through_iff.mpr f.2))

theorem probe_iff (e : extra l = n + 1) :
    Run R extra (.station x) (.enter l :: .back :: t) z ↔
    Exists (fun a => R x l a ∧ Run R extra (.station x) t z) := by
  constructor
  case mp =>
    intro h
    exact Exists.elim ((wide_iff e).mp h) (fun a f => ⟨a, f.1, home_iff.mp f.2⟩)
  case mpr =>
    intro h
    exact Exists.elim h (fun a f => Run.start f.1 e (Run.home f.2))

/-- Positive extra width licenses a probe. There is no comparison of sizes. -/
def Preserves (src dst : L → Nat) : Prop :=
  ∀ l n, src l = n + 1 → Exists (fun m => dst l = m + 1)

variable {dst : L → Nat}

theorem reproduce (allowed : Preserves extra dst) (ok : Ready extra t) :
    Run R doubled (.station x) t z ↔ Run R dst (.station x) (stretch dst t) z := by
  induction ok generalizing x with
  | nil =>
    constructor
    case mp =>
      intro h
      cases h
      exact Run.stop _
    case mpr =>
      intro h
      cases h
      exact Run.stop _
  | @cross l t _ ih =>
    have source : Run R doubled (.station x) (.enter l :: .away :: t) z ↔
        Exists (fun a => R x l a ∧ Run R doubled (.station a) t z) :=
      cross_iff (extra := doubled) (l := l)
    constructor
    case mp =>
      intro h
      exact cross_iff.mpr (Exists.elim (source.mp h) (fun a f => ⟨a, f.1, ih.mp f.2⟩))
    case mpr =>
      intro h
      apply source.mpr
      exact Exists.elim ((cross_iff (extra := dst) (l := l) (t := stretch dst t)).mp h)
        (fun a f => ⟨a, f.1, ih.mpr f.2⟩)
  | @probe l t n width _ ih =>
    apply Exists.elim (allowed l n width)
    intro m dest
    have source := probe_iff (x := x) (z := z) (R := R) (extra := doubled)
      (t := t) (l := l) (n := 0) rfl
    constructor
    case mp =>
      intro h
      exact (probe_iff dest).mpr (Exists.elim (source.mp h) (fun a f => ⟨a, f.1, ih.mp f.2⟩))
    case mpr =>
      intro h
      exact source.mpr (Exists.elim ((probe_iff dest).mp h) (fun a f => ⟨a, f.1, ih.mpr f.2⟩))

/-- Every terminal relation transfers together, even for competing graphs
with no successful executions. Widths may shrink if probes are preserved. -/
theorem transport (allowed : Preserves extra dst) (r : Run R extra (.station x) t z) :
    Exists (fun d : List (Key L) =>
      ∀ {U : Type u} (G : U → L → U → Prop) (a b : U),
        (Run G extra (.station a) t b ↔ Run G dst (.station a) d b)) := by
  apply Exists.elim (normalize r)
  intro d cert
  exact ⟨stretch dst d, fun {_} G a b =>
    (cert.2 G (.station a) b .seats).trans (reproduce allowed cert.1)⟩

/-- A machine can have arbitrary branching, including no live run at all. -/
structure Device (S : Type u) (L : Type v) where
  edge : S → L → S → Prop
  entry : S
  goal : S → Prop

variable {B : Type u}

def Accepts (A : Device S L) (extra : L → Nat) (t : List (Key L)) : Prop :=
  Exists (fun z => Run A.edge extra (.station A.entry) t z ∧ A.goal z)

def Includes (A : Device S L) (D : Device B L) (extra : L → Nat) : Prop :=
  ∀ t, Accepts A extra t → Accepts D extra t

def Same (A : Device S L) (D : Device B L) (extra : L → Nat) : Prop :=
  Includes A D extra ∧ Includes D A extra

/-- A separating record can always be transported to doubled width.
No determinism or finiteness hypothesis is needed. -/
theorem inclusion_all (A : Device S L) (D : Device B L) :
    (∀ extra, Includes A D extra) ↔ Includes A D doubled := by
  constructor
  case mp => exact fun h => h doubled
  case mpr =>
    intro inc extra t h
    apply Exists.elim h
    intro z r
    apply Exists.elim (normalize r.1)
    intro d cert
    have hd := fun {U : Type u} (G : U → L → U → Prop) => cert.2 G
    have source : Accepts A doubled d :=
      ⟨z, (hd A.edge (.station A.entry) z .seats).mp r.1, r.2⟩
    exact Exists.elim (inc d source) (fun b f =>
      ⟨b, (hd D.edge (.station D.entry) b .seats).mpr f.1, f.2⟩)

theorem equality_all (A : Device S L) (D : Device B L) :
    (∀ extra, Same A D extra) ↔ Same A D doubled :=
  ⟨fun h => h doubled,
    fun h e => ⟨(inclusion_all A D).mpr h.1 e, (inclusion_all D A).mpr h.2 e⟩⟩

/-- Extensional observers can inspect every station relation at once.
A guide graph specifies the legal station-bounded records. -/
def Observes (guide : Device S L)
    (test : (∀ U : Type u, (U → L → U → Prop) → U → U → Prop) → Prop)
    (extra : L → Nat) : Prop :=
  Exists (fun t => Accepts guide extra t ∧
    test (fun _ G a b => Run G extra (.station a) t b))

def Extensional (test : (∀ U : Type u, (U → L → U → Prop) → U → U → Prop) → Prop) :=
  ∀ f g : (∀ U : Type u, (U → L → U → Prop) → U → U → Prop),
    (∀ U G a b, f U G a b ↔ g U G a b) → test f → test g

variable {test : (∀ U : Type u, (U → L → U → Prop) → U → U → Prop) → Prop}

theorem observation_transfer (guide : Device S L) (ext : Extensional test)
    (allowed : Preserves extra dst) :
    Observes guide test extra → Observes guide test dst := by
  intro hit
  apply Exists.elim hit
  intro t ht
  apply Exists.elim ht.1
  intro z r
  apply Exists.elim (transport allowed r.1)
  intro d hd
  refine ⟨d, ⟨z, (hd guide.edge guide.entry z).mp r.1, r.2⟩, ?_⟩
  exact ext _ _ (fun _ G a b => hd G a b) ht.2

theorem observation_region (guide : Device S L) (ext : Extensional test)
    (fwd : Preserves extra dst) (bwd : Preserves dst extra) :
    Observes guide test extra ↔ Observes guide test dst :=
  ⟨observation_transfer guide ext fwd, observation_transfer guide ext bwd⟩

theorem observation_all (guide : Device S L) (ext : Extensional test) :
    (Exists (fun extra => Observes guide test extra)) ↔ Observes guide test doubled := by
  constructor
  case mp =>
    intro h
    exact Exists.elim h (fun _ hit =>
      observation_transfer guide ext (fun _ _ _ => ⟨0, rfl⟩) hit)
  case mpr => exact fun h => ⟨doubled, h⟩

end Probes
