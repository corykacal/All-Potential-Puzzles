prelude
import Init

/- Discrete docking at full machine states. A word records the ordered
   edge IDs. All charges are additive natural numbers. Positive charges
   matter for uniqueness of the cut, not for optimality of the legs. -/
namespace Docking

structure Graph (S E : Type) where
  src : E → S
  dst : E → S
  price : E → Nat

variable {S E : Type} {G : Graph S E} {x m y : S} {a b c d w : List E}

inductive Walk (G : Graph S E) : S → List E → S → Prop where
  | stop (x) : Walk G x [] x
  | go (e : E) {z t} : Walk G (G.dst e) t z → Walk G (G.src e) (e::t) z

def cost (G : Graph S E) : List E → Nat
  | [] => 0
  | e :: t => G.price e + cost G t

def Positive (G : Graph S E) : Prop := ∀ e, 0 < G.price e

structure Shortest (G : Graph S E) (x y : S) (a : List E) : Prop where
  walk : Walk G x a y
  least : ∀ w, Walk G x w y → cost G a ≤ cost G w

def Via (G : Graph S E) (x m y : S) (w : List E) : Prop :=
  ∃ a b, Walk G x a m ∧ Walk G m b y ∧ a ++ b = w

def Forced (G : Graph S E) (x m y : S) : Prop :=
  ∀ w, Shortest G x y w → Via G x m y w

def Winning (G : Graph S E) (x m y : S) : Prop :=
  ∃ w, Shortest G x y w ∧ Via G x m y w

theorem Walk.join (ha : Walk G x a m) (hb : Walk G m b y) : Walk G x (a ++ b) y := by
  induction ha with
  | stop => exact hb
  | go e _ ih => exact .go e (ih hb)

theorem add (G : Graph S E) (a b : List E) : cost G (a ++ b) = cost G a + cost G b := by
  induction a with
  | nil => simp [cost]
  | cons e a ih => simp [cost,ih,Nat.add_assoc]

/-- A reachable target has a shortest word even in an infinite graph. -/
theorem existsShortest (walk : Walk G x w y) : ∃ v, Shortest G x y v := by
  generalize eq : cost G w = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases h : ∃ u, Walk G x u y ∧ cost G u < n
    · obtain ⟨u,p,lt⟩ := h
      exact ih _ lt p rfl
    · exact ⟨w,walk,fun u p => Nat.le_of_not_lt
        (fun lt => h ⟨u,p,eq ▸ lt⟩)⟩

theorem Shortest.parts (best : Shortest G x y (a ++ b))
    (ha : Walk G x a m) (hb : Walk G m b y) :
    Shortest G x m a ∧ Shortest G m y b := by
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩⟩
  · intro u p
    have h := best.least _ (p.join hb)
    rw [add,add] at h
    omega
  · intro v p
    have h := best.least _ (ha.join p)
    rw [add,add] at h
    omega

theorem Winning.join (win : Winning G x m y)
    (ha : Shortest G x m a) (hb : Shortest G m y b) :
    Shortest G x y (a ++ b) := by
  obtain ⟨_,best,c,d,p,q,rfl⟩ := win
  refine ⟨ha.walk.join hb.walk,?_⟩
  intro w hw
  have h := best.least w hw
  rw [add] at h ⊢
  exact Nat.le_trans (Nat.add_le_add (ha.least _ p) (hb.least _ q)) h

theorem Forced.join (force : Forced G x m y)
    (ha : Shortest G x m a) (hb : Shortest G m y b) :
    Shortest G x y (a ++ b) := by
  obtain ⟨w,best⟩ := existsShortest (ha.walk.join hb.walk)
  have win : Winning G x m y := ⟨w,best,force _ best⟩
  exact win.join ha hb

theorem Shortest.equalCost (a1 : Shortest G x m a) (a2 : Shortest G x m c) :
    cost G a = cost G c := Nat.le_antisymm (a1.least _ a2.walk) (a2.least _ a1.walk)

/-- Positive prices make the cut at a specified prefix cost unique. -/
theorem uniqueCut (pos : Positive G) (paid : cost G a = cost G c)
    (word : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,word⟩
    | cons e t => have := pos e; simp only [cost] at paid; omega
  | cons e t ih =>
    cases c with
    | nil => have := pos e; simp only [cost] at paid; omega
    | cons f u =>
      simp only [List.cons_append,List.cons.injEq] at word
      obtain ⟨rfl,eq⟩ := word
      simp only [cost] at paid
      obtain ⟨rfl,rfl⟩ := ih (Nat.add_left_cancel paid) eq
      exact ⟨rfl,rfl⟩

/-- An explicit bijection between the elements satisfying two predicates. -/
structure BijectionOn {A B : Type} (P : A → Prop) (Q : B → Prop) (f : A → B) : Prop where
  valid : ∀ a, P a → Q (f a)
  onto : ∀ b, Q b → ∃ a, P a ∧ f a = b
  injective : ∀ a b, P a → P b → f a = f b → a = b

abbrev Pair (E : Type) := List E × List E
def legs (G : Graph S E) (x m y : S) (p : Pair E) : Prop :=
  Shortest G x m p.1 ∧ Shortest G m y p.2
def glue (p : Pair E) := p.1 ++ p.2

theorem decompose (best : Shortest G x y w) (via : Via G x m y w) :
    ∃ p, legs G x m y p ∧ glue p = w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := via
  exact ⟨(a,b),best.parts ha hb,rfl⟩

theorem inject (pos : Positive G) {u v : Pair E}
    (p : legs G x m y u) (q : legs G x m y v) (eq : glue u = glue v) : u = v := by
  have h := uniqueCut (b := u.2) (d := v.2) pos (p.1.equalCost q.1) eq
  exact Prod.ext h.1 h.2

/-- A single compulsory landing. Neither leg needs to have a unique solution. -/
theorem product (pos : Positive G) (force : Forced G x m y) :
    BijectionOn (legs G x m y) (Shortest G x y) glue :=
  ⟨fun _ h => force.join h.1 h.2,fun _ h => decompose h (force _ h),
    fun _ _ => inject pos⟩

/-- A set of alternative landings. Each shortest word must meet one and
    only one selected state. Losing alternatives need not be removed. -/
structure Screen (G : Graph S E) (x y : S) (M : S → Prop) : Prop where
  hit : ∀ w, Shortest G x y w → ∃ m, M m ∧ Via G x m y w
  separate : ∀ w, Shortest G x y w → ∀ m n, M m → M n →
    Via G x m y w → Via G x n y w → m = n

abbrev Choice (S E : Type) := S × Pair E

def selected (G : Graph S E) (x y : S) (M : S → Prop) (q : Choice S E) : Prop :=
  (M q.1 ∧ Winning G x q.1 y) ∧ legs G x q.1 y q.2

def assemble (q : Choice S E) := glue q.2

variable {M : S → Prop}

theorem lands {q : Choice S E} (h : selected G x y M q) :
    Via G x q.1 y (assemble q) :=
  ⟨_,_,h.2.1.walk,h.2.2.walk,rfl⟩

theorem union (pos : Positive G) (screen : Screen G x y M) :
    BijectionOn (selected G x y M) (Shortest G x y) assemble := by
  constructor
  · exact fun _ h => h.1.2.join h.2.1 h.2.2
  · intro w best
    obtain ⟨m,here,via⟩ := screen.hit _ best
    obtain ⟨p,h,eq⟩ := decompose best via
    exact ⟨(m,p),⟨⟨here,w,best,via⟩,h⟩,eq⟩
  · rintro ⟨m,p⟩ ⟨n,q⟩ hp hq eq
    have also := lands hq
    rw [← eq] at also
    have same : m = n := screen.separate _ (hp.1.2.join hp.2.1 hp.2.2)
      m n hp.1.1 hq.1.1 (lands hp) also
    subst n
    exact Prod.ext rfl (inject pos hp.2 hq.2 eq)

/- Transport finite, duplicate-free solution lists across these maps. -/
section Lists
variable {A B : Type} {P : A → Prop} {Q : B → Prop} {xs : List A}

structure Census (P : A → Prop) (xs : List A) : Prop where
  unique : xs.Nodup
  exactList : ∀ a, a ∈ xs ↔ P a

theorem BijectionOn.map {f : A → B} (bij : BijectionOn P Q f) (src : Census P xs) :
    Census Q (xs.map f) := by
  constructor
  · apply List.pairwise_map.mpr
    have aux (as : List A) (nd : as.Nodup) (inside : ∀ a, a ∈ as → P a) :
        List.Pairwise (fun a b => f a ≠ f b) as := by
      induction as with
      | nil => exact .nil
      | cons a as ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
        have head := inside a (by simp)
        have sub := fun b (h : b ∈ as) => inside b (by simp [h])
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih tail sub⟩
        intro b hb eq
        exact fresh ((bij.injective _ _ head (sub b hb) eq).symm ▸ hb)
    exact aux xs src.unique (fun a => (src.exactList a).mp)
  · intro b
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact bij.valid a ((src.exactList a).mp ha)
    · intro hb
      obtain ⟨a,ha,eq⟩ := bij.onto b hb
      exact ⟨a,(src.exactList a).mpr ha,eq⟩

def tabulate (xs : List A) (ys : A → List B) : List (A × B) :=
  xs.bind fun a => (ys a).map (Prod.mk a)

def total (xs : List A) (f : A → Nat) : Nat :=
  xs.foldr (fun a n => f a + n) 0

theorem lengthTable (xs : List A) (ys : A → List B) :
    (tabulate xs ys).length = total xs (fun a => (ys a).length) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    unfold tabulate total at *
    simp [List.foldr,ih]

theorem lengthFixed (xs : List A) (ys : List B) :
    (tabulate xs (fun _ => ys)).length = xs.length * ys.length := by
  rw [lengthTable]
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    unfold total at *
    simp only [List.foldr,List.length_cons,ih,Nat.succ_mul]
    omega

theorem tableUnique {ys : A → List B} (nd : xs.Nodup)
    (each : ∀ a, a ∈ xs → (ys a).Nodup) : (tabulate xs ys).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    unfold tabulate
    rw [List.bind_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih tail (fun b h => each b (by simp [h])),?_⟩
    · exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) (each a (by simp))
    · intro p hp q hq eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨b,hb,m⟩ := List.mem_bind.mp hq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact fresh ((Prod.mk.inj eq).1.symm ▸ hb)

theorem Census.table {R : A → B → Prop} {ys : A → List B} (src : Census P xs)
    (each : ∀ a, P a → Census (R a) (ys a)) :
    Census (fun p : A × B => P p.1 ∧ R p.1 p.2) (tabulate xs ys) := by
  constructor
  · exact tableUnique src.unique (fun a h => (each a ((src.exactList a).mp h)).unique)
  · rintro ⟨a,b⟩
    rw [tabulate,List.mem_bind]
    constructor
    · rintro ⟨c,hc,m⟩
      obtain ⟨d,hd,e⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have h := (src.exactList _).mp hc
      exact ⟨h,((each _ h).exactList _).mp hd⟩
    · rintro ⟨h,k⟩
      exact ⟨a,(src.exactList a).mpr h,List.mem_map.mpr ⟨b,
        ((each a h).exactList b).mpr k,rfl⟩⟩

end Lists

def legPairs (xs ys : List (List E)) : List (Pair E) := tabulate xs (fun _ => ys)

theorem countProduct (pos : Positive G) (force : Forced G x m y)
    {xs ys : List (List E)} (lhs : Census (Shortest G x m) xs)
    (rhs : Census (Shortest G m y) ys) :
    Census (Shortest G x y) ((legPairs xs ys).map glue) ∧
      ((legPairs xs ys).map glue).length = xs.length * ys.length := by
  constructor
  · exact (product pos force).map
      (lhs.table (R := fun _ => Shortest G m y) (fun _ _ => rhs))
  · rw [List.length_map]
    exact lengthFixed _ _

/-- The rows of the table correspond to tied winners only. Columns are
    Cartesian products of the independent left and right words. -/
def alternatives (places : List S) (left right : S → List (List E)) :=
  (tabulate places (fun m => legPairs (left m) (right m))).map assemble

theorem countSum (pos : Positive G) (screen : Screen G x y M)
    {places : List S} (included : Census (fun m => M m ∧ Winning G x m y) places)
    {left right : S → List (List E)}
    (lhs : ∀ m, M m ∧ Winning G x m y → Census (Shortest G x m) (left m))
    (rhs : ∀ m, M m ∧ Winning G x m y → Census (Shortest G m y) (right m)) :
    Census (Shortest G x y) (alternatives places left right) ∧
    (alternatives places left right).length =
      total places (fun m => (left m).length * (right m).length) := by
  constructor
  · apply (union pos screen).map
    apply included.table (R := fun m => legs G x m y)
    intro m h
    exact (lhs m h).table (R := fun _ => Shortest G m y) (fun _ _ => rhs m h)
  · rw [alternatives,List.length_map,lengthTable]
    have eq : (fun m => (legPairs (left m) (right m)).length) =
        (fun m => (left m).length * (right m).length) :=
      funext (fun m => lengthFixed _ _)
    rw [eq]

/-- Multiple shortest cuts at distinct selected states are the only
    obstruction besides a missed word, under positive prices. -/
theorem criterion (pos : Positive G) :
    BijectionOn (selected G x y M) (Shortest G x y) assemble ↔ Screen G x y M := by
  refine ⟨?_,union pos⟩
  intro bij
  constructor
  · intro w best
    obtain ⟨q,h,rfl⟩ := bij.onto w best
    exact ⟨q.1,h.1.1,lands h⟩
  · intro w best i j hi hj li lj
    obtain ⟨p,hp,ep⟩ := decompose best li
    obtain ⟨q,hq,eq⟩ := decompose best lj
    have left : selected G x y M (i,p) := ⟨⟨hi,w,best,li⟩,hp⟩
    have right : selected G x y M (j,q) := ⟨⟨hj,w,best,lj⟩,hq⟩
    exact congrArg Prod.fst (bij.injective _ _ left right (ep.trans eq.symm))

theorem noReturn (pos : Positive G) (best : Shortest G x y (a ++ c ++ b))
    (arrive : Walk G x a m) (leave : Walk G m b y) : c = [] := by
  have le := best.least _ (arrive.join leave)
  rw [add,add,add] at le
  cases c with
  | nil => rfl
  | cons e t => have := pos e; rw [cost] at le; omega

namespace Limits

def free : Graph Unit Unit := ⟨id,id,fun _ => 0⟩

/-- At a free self-loop the same one-letter word splits on either side. -/
theorem zeroLoop :
    Forced free () () () ∧
    ¬ BijectionOn (legs free () () ()) (Shortest free () ()) glue := by
  constructor
  · exact fun w best => ⟨[],w,.stop _,best.walk,rfl⟩
  · intro bij
    have nil : Shortest free () () [] := ⟨.stop _,fun _ _ => Nat.zero_le _⟩
    have loop : Shortest free () () [()] :=
      ⟨.go () (.stop _),fun _ _ => Nat.zero_le _⟩
    have eq := bij.injective ([],[()]) ([()],[]) ⟨nil,loop⟩ ⟨loop,nil⟩ rfl
    cases eq

def line : Graph Nat Nat := ⟨id,Nat.succ,fun _ => 1⟩

theorem lineCost {i j w} (h : Walk line i w j) : i + cost line w = j := by
  induction h with
  | stop => rfl
  | go e _ ih =>
    change e + 1 + _ = _ at ih
    rw [cost]
    exact (Nat.add_assoc e 1 _).symm.trans ih

/-- On 0 → 1 → 2 → 3, counting the two interior stops as alternatives
    would count the very same shortest word twice. -/
theorem overlap :
    ¬ BijectionOn (selected line 0 3 (fun i => i = 1 ∨ i = 2))
        (Shortest line 0 3) assemble := by
  intro bij
  have screen := (criterion (G := line) (fun _ => Nat.zero_lt_succ 0)).mp bij
  have walk : Walk line 0 [0,1,2] 3 := .go 0 (.go 1 (.go 2 (.stop _)))
  have best : Shortest line 0 3 [0,1,2] := by
    refine ⟨walk,?_⟩
    intro w h
    have a := lineCost walk
    have b := lineCost h
    omega
  have left : Via line 0 1 3 [0,1,2] :=
    ⟨[0],[1,2],.go 0 (.stop _),.go 1 (.go 2 (.stop _)),rfl⟩
  have right : Via line 0 2 3 [0,1,2] :=
    ⟨[0,1],[2],.go 0 (.go 1 (.stop _)),.go 2 (.stop _),rfl⟩
  have eq := screen.separate _ best 1 2 (Or.inl rfl) (Or.inr rfl) left right
  cases eq

end Limits
end Docking
