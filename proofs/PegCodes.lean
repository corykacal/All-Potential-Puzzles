/-!
Exact cancellation tests for nested-group peg passes, research/words/peg_codes.md.
The physical assumption is the free word model. A negative pass is the
inverse of its positively described traversal. Release means that some
sequence of adjacent inverse deletions reaches the empty list.
-/
namespace PegCodes

abbrev Turn (A : Type) := A × Bool
abbrev Word (A : Type) := List (Turn A)
variable {A B S : Type}

def inv (x : Turn A) : Turn A := (x.1,!x.2)

inductive Clears : Word A → Prop
  | nil : Clears []
  | pair (l r : Word A) (x : Turn A) :
    Clears (l ++ r) → Clears (l ++ x :: inv x :: r)

theorem splice {u : Word A} (h : Clears u) (l r : Word A) (e : Clears (l ++ r)) :
    Clears (l ++ u ++ r) := by
  induction h with
  | nil => simpa using e
  | pair a b t _ ih =>
    simpa only [List.append_assoc,List.cons_append] using
      Clears.pair (l ++ a) (b ++ r) t (by simpa only [List.append_assoc] using ih)

def undo (u : Word A) := u.reverse.map inv

theorem unwinds (u : Word A) : Clears (u ++ undo u) := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    have one : Clears [x,inv x] := .pair [] [] x .nil
    have h := splice ih [x] [inv x] one
    simpa [undo] using h

/-! A simple local criterion for a decoding machine to reflect release.
A reverse turn retraces the state transition and cancels its output. -/

structure Decoder (A B S : Type) where
  step : S → Turn A → S × Word B
  back : ∀ s x, (step (step s x).1 (inv x)).1 = s
  erase : ∀ s x, Clears ((step s x).2 ++ (step (step s x).1 (inv x)).2)

def run (d : Decoder A B S) (s : S) : Word A → S × Word B
  | [] => (s,[])
  | x::w =>
    let p := d.step s x
    let q := run d p.1 w
    (q.1,p.2 ++ q.2)

variable (d : Decoder A B S)

theorem run_append (s : S) (u v : Word A) :
    run d s (u ++ v) =
      ((run d (run d s u).1 v).1,(run d s u).2 ++ (run d (run d s u).1 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,run,run,ih]; simp only [List.append_assoc]

theorem run_clears {w : Word A} (h : Clears w) (s : S) : Clears (run d s w).2 := by
  induction h with
  | nil => exact .nil
  | pair l r x _ ih =>
    rw [run_append] at ih
    simp only [run_append,run,d.back]
    simpa only [List.append_assoc] using
      splice (d.erase (run d s l).1 x) (run d s l).2 (run d (run d s l).1 r).2 ih

def encode (f : B → Word A) (x : Turn B) :=
  if x.2 then undo (f x.1) else f x.1

def wind (f : B → Word A) (w : Word B) : Word A := w.bind (encode f)

theorem inverse_block (f : B → Word A) (x : Turn B) :
    Clears (encode f x ++ encode f (inv x)) := by
  obtain ⟨b,s⟩ := x
  cases s
  · exact unwinds (f b)
  have eq : undo (undo (f b)) = f b := by
    simp [undo,List.map_reverse,List.map_map,Function.comp_def,inv]
  change Clears (undo (f b) ++ f b)
  simpa only [eq] using unwinds (undo (f b))

theorem wind_clears (f : B → Word A) {w : Word B} (h : Clears w) : Clears (wind f w) := by
  induction h with
  | nil => exact .nil
  | pair l r x _ ih =>
    unfold wind at *
    rw [List.bind_append] at ih
    simpa only [List.bind_append,List.bind_cons,List.append_assoc] using
      splice (inverse_block f x) (l.bind (encode f)) (r.bind (encode f)) ih

theorem decode (f : B → Word A) (s : S)
    (ok : ∀ x, run d s (encode f x) = (s,[x])) (w : Word B) :
    run d s (wind f w) = (s,w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold wind at *
    rw [List.bind_cons,run_append,ok]
    simp only [ih,List.singleton_append]

theorem basis (f : B → Word A) (s : S)
    (ok : ∀ x, run d s (encode f x) = (s,[x])) (w : Word B) :
    Clears (wind f w) ↔ Clears w := by
  refine ⟨fun h => ?_,wind_clears f⟩
  have e := run_clears d h s
  rw [decode d f s ok] at e
  exact e

/-! A two-state decoder for ab, ba. On a positive pass emit at its
first turn, on a negative one at its last. -/

def two (b : Bool) : Word Bool := [(b,false),(!b,false)]

def first (s : Bool) (x : Turn Bool) : Bool × Word Bool :=
  (!s,if s = x.2 then [x] else [])

def twoDecoder : Decoder Bool Bool Bool where
  step := first
  back := by intro s x; simp [first]
  erase := by
    rintro s ⟨i,q⟩
    cases s <;> cases q <;> first | exact Clears.nil | exact Clears.pair [] [] (i,_) .nil

theorem free_two (w : Word Bool) : Clears (wind two w) ↔ Clears w := by
  apply basis twoDecoder two false _ w
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-! For three pegs use none for c, and some false, some true for a,b.
State bit r tracks parity within ab or ba and bit t tracks c versus
the two-letter block. The output recovers both the inner order and
whether c came first in the positive traversal. -/

abbrev Peg := Option Bool
abbrev Order := Bool × Bool

def three (o : Order) : Word Peg :=
  let pair := [(some o.1,false),(some (!o.1),false)]
  if o.2 then (none,false)::pair else pair ++ [(none,false)]

def scan (s : Bool × Bool) (x : Turn Peg) : (Bool × Bool) × Word Order :=
  match x.1 with
  | none => ((s.1,!s.2),[])
  | some i =>
    if s.1 = x.2 then ((!s.1,!s.2),[((i,xor s.2 x.2),x.2)])
    else ((!s.1,s.2),[])

def fourDecoder : Decoder Peg Order (Bool × Bool) where
  step := scan
  back := by
    rintro ⟨r,t⟩ ⟨i,q⟩
    cases i <;> cases r <;> cases t <;> cases q <;> rfl
  erase := by
    rintro ⟨r,t⟩ ⟨i,q⟩
    cases i with
    | none => exact .nil
    | some i =>
      cases r <;> cases t <;> cases q <;>
        first | exact Clears.nil | exact Clears.pair [] [] ((i,_),_) .nil

theorem free_four (w : Word Order) : Clears (wind three w) ↔ Clears w := by
  apply basis fourDecoder three (false,false) _ w
  rintro ⟨⟨a,b⟩,c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-! A matching is uniquely parsed by the partner of its first position,
the matching inside the pair and the one on the suffix. -/
inductive Shape
  | empty
  | split (inside rest : Shape)

def Shape.size : Shape → Nat
  | .empty => 0
  | .split p q => 2 + p.size + q.size

def Fits (R : A → A → Prop) : Shape → List A → Prop
  | .empty, w => w = []
  | .split p q, w => ∃ x y u v, w = x :: (u ++ y::v) ∧ R x y ∧ Fits R p u ∧ Fits R q v

variable {R T : A → A → Prop} {p q : Shape} {w : List A}

theorem fit_length (h : Fits R p w) : w.length = p.size := by
  induction p generalizing w with
  | empty => rw [show w = [] from h]; rfl
  | split p q i j =>
    obtain ⟨x,y,u,v,rfl,_,a,b⟩ := h
    simp only [Shape.size,List.length_cons,List.length_append,i a,j b]
    omega

theorem fit_and :
    Fits (fun x y => R x y ∧ T x y) p w ↔ Fits R p w ∧ Fits T p w := by
  induction p generalizing w with
  | empty => simp [Fits]
  | split p q i j =>
    constructor
    · rintro ⟨x,y,u,v,rfl,⟨r,t⟩,a,b⟩
      exact ⟨⟨x,y,u,v,rfl,r,(i.mp a).1,(j.mp b).1⟩,
        ⟨x,y,u,v,rfl,t,(i.mp a).2,(j.mp b).2⟩⟩
    rintro ⟨⟨x,y,u,v,rfl,r,a,b⟩,⟨x',y',u',v',eq,t,c,d⟩⟩
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    obtain ⟨rfl,ef⟩ := List.append_inj e ((fit_length a).trans (fit_length c).symm)
    obtain ⟨rfl,rfl⟩ := List.cons.inj ef
    exact ⟨x,y,u,v,rfl,⟨r,t⟩,i.mpr ⟨a,c⟩,j.mpr ⟨b,d⟩⟩

theorem unmap {f : A → B} {u v : List B} (h : w.map f = u ++ v) :
    ∃ l r, w = l ++ r ∧ l.map f = u ∧ r.map f = v := by
  refine ⟨w.take u.length,w.drop u.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_left]
  rw [List.map_drop,h,List.drop_left]

theorem fit_map (f : A → B) (P : B → B → Prop) :
    Fits P p (w.map f) ↔ Fits (fun x y => P (f x) (f y)) p w := by
  induction p generalizing w with
  | empty => simp [Fits]
  | split p q i j =>
    constructor
    · rintro ⟨x,y,u,v,e,h,a,b⟩
      cases w with
      | nil => contradiction
      | cons z w =>
        obtain ⟨rfl,eg⟩ := List.cons.inj e
        obtain ⟨l,r,rfl,rfl,g⟩ := unmap eg
        cases r with
        | nil => contradiction
        | cons t r =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj g
          exact ⟨z,t,l,r,rfl,h,i.mp a,j.mp b⟩
    rintro ⟨x,y,u,v,rfl,r,a,b⟩
    exact ⟨f x,f y,u.map f,v.map f,by simp,r,i.mpr a,j.mpr b⟩

/-- Insert a neighboring compatible pair at an arbitrary gap. -/
theorem insert_fit (h : Fits R p w) {l r : List A} (e : w = l ++ r)
    (x y : A) (hit : R x y) : ∃ t, Fits R t (l ++ x::y::r) := by
  induction p generalizing w l r with
  | empty =>
    have z : l ++ r = [] := e.symm.trans h
    simp at z
    obtain ⟨rfl,rfl⟩ := z
    exact ⟨.split .empty .empty,x,y,[],[],rfl,hit,rfl,rfl⟩
  | split p q i j =>
    cases l with
    | nil =>
      change w = r at e
      subst r
      exact ⟨.split .empty (.split p q),x,y,[],w,rfl,hit,rfl,h⟩
    | cons z l =>
      obtain ⟨a,b,u,v,rfl,k,f,g⟩ := h
      obtain ⟨rfl,eg⟩ := List.cons.inj e
      rcases List.append_eq_append_iff.mp eg with ⟨s,rfl,eq⟩|⟨s,rfl,rfl⟩
      · cases s with
        | nil =>
          change b::v = r at eq
          subst r
          obtain ⟨t,m⟩ := i f (List.append_nil u).symm
          exact ⟨.split t q,a,b,u ++ [x,y],v,by simp,k,m,g⟩
        | cons d s =>
          obtain ⟨rfl,ev⟩ := List.cons.inj eq
          obtain ⟨t,m⟩ := j g ev
          exact ⟨.split p t,a,b,u,s ++ x::y::r,by simp,k,f,m⟩
      obtain ⟨t,m⟩ := i f rfl
      exact ⟨.split t q,a,b,l ++ x::y::s,v,by simp,k,m,g⟩

def Opp (x y : Turn A) := y = inv x

theorem matching {u : Word A} : Clears u ↔ ∃ p, Fits Opp p u := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.empty,rfl⟩
    | pair l r x _ ih =>
      obtain ⟨p,e⟩ := ih
      exact insert_fit e (l:=l) (r:=r) rfl x (inv x) rfl
  rintro ⟨p,h⟩
  induction p generalizing u with
  | empty => rw [show u = [] from h]; exact .nil
  | split p q i j =>
    obtain ⟨x,y,l,r,rfl,eq,f,g⟩ := h
    change y = inv x at eq
    subst y
    exact splice (i f) [x] (inv x::r) (.pair [] r x (j g))

/-! Synchronous matching. Index the sign list once. A tag assigns
the order of a split on each pass, in the positive description. -/
abbrev Tag := Nat → Bool
abbrev Pass := Nat × Bool
abbrev Signs := List Bool

def stamp (f : Nat → A) (x : Pass) : Turn A := (f x.1,x.2)

def legal (f : Nat → A) (x y : Pass) := f y.1 = f x.1 ∧ y.2 = !x.2

def P (s : Signs) (a : Tag) (p : Shape) := Fits (legal a) p s.enum

def Live (s : Signs) (a : Tag) := ∃ p, P s a p
def Apart (s : Signs) (a b : Tag) := ¬ ∃ p, P s a p ∧ P s b p

variable (s : Signs) (a b : Tag)

theorem pass_matching (f : Nat → A) :
    Clears (s.enum.map (stamp f)) ↔ ∃ p, Fits (legal f) p s.enum := by
  rw [matching]
  simp only [fit_map,Opp,stamp,inv,Prod.mk.injEq,legal]
  rfl

def Binary (v : List Bool) (p : Shape) := Fits (fun x y => y = !x) p v

theorem signs (x y i j : Bool) :
    (j = i ∧ y = !x) ↔ y = !x ∧ xor j y = !(xor i x) := by
  cases x <;> cases y <;> cases i <;> cases j <;> decide

theorem xor_view (p : Shape) : P s a p ↔ Binary s p ∧
    Binary (s.enum.map (fun x => xor (a x.1) x.2)) p := by
  unfold P Binary
  have mask := fit_map (p:=p) (w:=s.enum) Prod.snd (fun x y : Bool => y = !x)
  rw [List.enum_map_snd] at mask
  rw [mask,fit_map,← fit_and]
  have eq : legal a = fun x y => y.2 = !x.2 ∧ xor (a y.1) y.2 = !(xor (a x.1) x.2) :=
    funext fun x => funext fun y => propext (signs _ _ _ _)
  rw [eq]

def orders (outer inner : Tag) (i : Nat) : Order := (inner i,outer i)

theorem joint (p : Shape) :
    Fits (legal (orders a b)) p s.enum ↔ P s a p ∧ P s b p := by
  unfold P
  rw [← fit_and]
  have eq : legal (orders a b) = fun x y => legal a x y ∧ legal b x y := by
    funext x y
    apply propext
    simp only [legal,orders,Prod.mk.injEq]
    exact ⟨fun ⟨⟨e,f⟩,h⟩ => ⟨⟨f,h⟩,e,h⟩,fun ⟨⟨f,h⟩,e,_⟩ => ⟨⟨e,f⟩,h⟩⟩
  rw [eq]

theorem pair_test : Clears (wind two (s.enum.map (stamp a))) ↔ Live s a := by
  rw [free_two,pass_matching]
  rfl

theorem triple_test :
    Clears (wind three (s.enum.map (stamp (orders a b)))) ↔ ∃ p, P s a p ∧ P s b p := by
  rw [free_four,pass_matching]
  simp only [joint]

theorem complement (p : Shape) : P s (fun i => !(a i)) p ↔ P s a p := by
  have eq : legal (fun i => !(a i)) = legal a := by
    funext x y
    simp [legal]
    exact fun _ => ⟨Bool.not_inj,congrArg (!·)⟩
  rw [P,P,eq]

/-! Trees carry order tags at internal nodes. A surviving subset is a
nonempty pruning, dropping empty children and suppressing unary nodes.
Peg names on a pruning are local and can be freely reassigned. -/
inductive Tree
  | leaf
  | node (tag : Tag) (left right : Tree)

open Tree

inductive Prune : Tree → Tree → Prop
  | leaf : Prune .leaf .leaf
  | left {u l r : Tree} {b : Tag} : Prune u l → Prune u (node b l r)
  | right {u l r : Tree} {b : Tag} : Prune u r → Prune u (node b l r)
  | both {u v l r : Tree} {b : Tag} : Prune u l → Prune v r → Prune (node b u v) (node b l r)

def pair (b : Tag) := node b leaf leaf

def Occurs (b : Tag) (t : Tree) := Prune (pair b) t

theorem singleton (t : Tree) : Prune leaf t := by
  induction t with
  | leaf => exact .leaf
  | node _ _ _ i _ => exact .left i

theorem occurs {c : Tag} {l r : Tree} :
    Occurs c (node b l r) ↔ c = b ∨ Occurs c l ∨ Occurs c r := by
  constructor
  · intro h
    unfold Occurs pair at h
    cases h with
    | left u => exact .inr (.inl u)
    | right v => exact .inr (.inr v)
    | both => exact .inl rfl
  rintro (rfl|u|v)
  · exact .both (singleton l) (singleton r)
  · exact .left u
  exact .right v

/-- Labels on a surviving pair are a,b. On a surviving triple, a,b
name the deeper pair from left to right and c the singleton. When
that singleton is on the left, c comes first exactly at outer bit 0. -/
def PairWord := wind two (s.enum.map (stamp a))

def TripleWord (singletonLeft : Bool) :=
  wind three (s.enum.map (stamp (orders (fun i => xor (a i) singletonLeft) b)))

theorem triple_test_both (singletonLeft : Bool) :
    (¬ Clears (TripleWord s a b singletonLeft)) ↔ Apart s a b := by
  unfold TripleWord Apart
  rw [triple_test]
  cases singletonLeft <;> simp [complement]

def Works (t : Tree) :=
  (∀ c, Occurs c t → Clears (PairWord s c)) ∧
  (∀ c d, Prune (node c (pair d) leaf) t → ¬ Clears (TripleWord s c d false)) ∧
  (∀ c d, Prune (node c leaf (pair d)) t → ¬ Clears (TripleWord s c d true))

def Good : Tree → Prop
  | .leaf => True
  | .node c l r => Live s c ∧ Good l ∧ Good r ∧
    ∀ d, Occurs d l ∨ Occurs d r → Apart s c d

theorem criterion (t : Tree) : Works s t ↔ Good s t := by
  induction t with
  | leaf =>
    refine ⟨fun _ => True.intro,fun _ => ⟨?_,?_,?_⟩⟩
    · intro c h
      unfold Occurs pair at h
      cases h
    · intro c d h; cases h
    intro c d h; cases h
  | node c l r ih jh =>
    constructor
    · rintro ⟨x,y,z⟩
      refine ⟨(pair_test s c).mp (x c ((occurs c).mpr (.inl rfl))),
        ih.mp ⟨fun a h => x a (.left h),fun a b h => y a b (.left h),fun a b h => z a b (.left h)⟩,
        jh.mp ⟨fun a h => x a (.right h),fun a b h => y a b (.right h),fun a b h => z a b (.right h)⟩,
        ?_⟩
      rintro d (h|h)
      · exact (triple_test_both s c d false).mp (y c d (.both h (singleton r)))
      exact (triple_test_both s c d true).mp (z c d (.both (singleton l) h))
    rintro ⟨live,g,h,sep⟩
    obtain ⟨xl,yl,zl⟩ := ih.mpr g
    obtain ⟨xr,yr,zr⟩ := jh.mpr h
    refine ⟨?_,?_,?_⟩
    · intro d h
      rcases (occurs c).mp h with rfl|u|v
      · exact (pair_test _ _).mpr live
      · exact xl _ u
      exact xr _ v
    · intro d e h
      cases h with
      | left h => exact yl _ _ h
      | right h => exact yr _ _ h
      | both u _ => exact (triple_test_both _ _ _ _).mpr (sep e (.inl u))
    intro d e h
    cases h with
    | left h => exact zl _ _ h
    | right h => exact zr _ _ h
    | both _ v => exact (triple_test_both _ _ _ _).mpr (sep e (.inr v))

/-! Packing and capacity. Reuse an optimal list by depth. The same
binary shape type is convenient for an unlabelled tree, where empty
is a leaf, and split contributes one level. -/

def skeleton : Tree → Shape
  | .leaf => .empty
  | .node _ l r => .split (skeleton l) (skeleton r)

def Shape.depth : Shape → Nat
  | .empty => 0
  | .split l r => max l.depth r.depth + 1

def Shape.pegs : Shape → Nat
  | .empty => 1
  | .split l r => l.pegs + r.pegs

inductive Pack : List Tag → Prop
  | nil : Pack []
  | cons {b : Tag} {bs : List Tag} :
    Live s b → (∀ d ∈ bs, Apart s b d) → Pack bs → Pack (b::bs)

theorem deepest {t : Tree} (h : Good s t) :
    ∃ bs, Pack s bs ∧ bs.length = (skeleton t).depth ∧ ∀ b ∈ bs, Occurs b t := by
  induction t with
  | leaf => exact ⟨[],.nil,rfl,by simp⟩
  | node c l r i j =>
    obtain ⟨live,left,right,sep⟩ := h
    obtain ⟨cs,p,len,atL⟩ := i left
    obtain ⟨ds,q,size,atR⟩ := j right
    by_cases e : (skeleton r).depth ≤ (skeleton l).depth
    · refine ⟨c::cs,.cons live (fun d hd => sep d (.inl (atL d hd))) p,
        by simp only [List.length_cons,skeleton,Shape.depth]; omega,?_⟩
      intro d hd
      exact (occurs c).mpr ((List.mem_cons.mp hd).imp_right fun a => .inl (atL d a))
    refine ⟨c::ds,.cons live (fun d hd => sep d (.inr (atR d hd))) q,
      by simp only [List.length_cons,skeleton,Shape.depth]; omega,?_⟩
    intro d hd
    exact (occurs c).mpr ((List.mem_cons.mp hd).imp_right fun a => .inr (atR d a))

theorem decorate (p : Shape) {bs : List Tag} (pack : Pack s bs) (le : p.depth ≤ bs.length) :
    ∃ t, skeleton t = p ∧ Good s t ∧ ∀ b, Occurs b t → b ∈ bs := by
  induction p generalizing bs with
  | empty =>
    refine ⟨leaf,rfl,True.intro,?_⟩
    intro d h
    unfold Occurs pair at h
    cases h
  | split p q i j =>
    cases pack with
    | nil => simp [Shape.depth] at le
    | @cons c cs live sep tail =>
      simp only [List.length_cons,Shape.depth] at le
      obtain ⟨l,h,g,ls⟩ := i tail (by omega)
      obtain ⟨r,k,f,rs⟩ := j tail (by omega)
      refine ⟨node c l r,by rw [skeleton,h,k],⟨live,g,f,?_⟩,?_⟩
      · intro d e
        exact sep d (e.elim (ls d) (rs d))
      intro d e
      exact List.mem_cons.mpr (((occurs c).mp e).imp_right fun z => z.elim (ls d) (rs d))

theorem depth_iff (p : Shape) :
    (∃ t, skeleton t = p ∧ Works s t) ↔ ∃ bs, Pack s bs ∧ p.depth ≤ bs.length := by
  constructor
  · rintro ⟨t,rfl,w⟩
    obtain ⟨bs,h,l,_⟩ := deepest s ((criterion s t).mp w)
    exact ⟨bs,h,Nat.le_of_eq l.symm⟩
  rintro ⟨bs,pack,le⟩
  obtain ⟨t,h,g,_⟩ := decorate s p pack le
  exact ⟨t,h,(criterion s t).mpr g⟩

theorem leaf_bound (p : Shape) : p.pegs ≤ 2 ^ p.depth := by
  induction p with
  | empty => exact Nat.le_refl _
  | split p q i j =>
    rw [Shape.depth,Nat.pow_succ,Shape.pegs,Nat.mul_two]
    exact Nat.add_le_add
      (Nat.le_trans i (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
      (Nat.le_trans j (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))

def full : Nat → Shape
  | 0 => .empty
  | k+1 => .split (full k) (full k)

theorem full_size (k : Nat) : (full k).depth = k ∧ (full k).pegs = 2^k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k i => simp [full,Shape.depth,Shape.pegs,i.1,i.2,Nat.pow_succ,Nat.mul_two]

def Optimal (k : Nat) := (∃ bs, Pack s bs ∧ bs.length = k) ∧
  ∀ bs, Pack s bs → bs.length ≤ k

theorem capacity {k : Nat} (h : Optimal s k) :
    (∀ t, Works s t → (skeleton t).pegs ≤ 2^k) ∧
    (∃ t, Works s t ∧ (skeleton t).pegs = 2^k) := by
  constructor
  · intro t w
    obtain ⟨bs,pack,l,_⟩ := deepest s ((criterion s t).mp w)
    exact Nat.le_trans (leaf_bound _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_of_eq l.symm) (h.2 bs pack)))
  obtain ⟨bs,pack,l⟩ := h.1
  obtain ⟨t,e,w⟩ := (depth_iff s (full k)).mpr ⟨bs,pack,by rw [l,(full_size k).1]; exact Nat.le_refl _⟩
  exact ⟨t,w,by rw [e,(full_size k).2]⟩

/-! Every finite sign schedule has an optimum. Only the finite images
of tags on that schedule count, even though tags have infinite domains. -/

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).map (false :: ·) ++ (bits n).map (true :: ·)

theorem enumerated (xs : List Bool) : xs ∈ bits xs.length := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [List.length_cons,bits,List.mem_append]
    cases x
    · exact .inl (List.mem_map.mpr ⟨xs,ih,rfl⟩)
    exact .inr (List.mem_map.mpr ⟨xs,ih,rfl⟩)

def mask := s.enum.map (fun x => xor (a x.1) x.2)

theorem distinct (h : Live s a) (sep : Apart s a b) : mask s b ≠ mask s a := by
  intro e
  obtain ⟨p,v⟩ := h
  apply sep
  refine ⟨p,v,(xor_view s b p).mpr ?_⟩
  change Binary s p ∧ Binary (mask s b) p
  rw [e]
  exact (xor_view s a p).mp v

theorem finite_bound {bs : List Tag} (h : Pack s bs) (xs : List (List Bool))
    (covered : ∀ c ∈ bs, mask s c ∈ xs) : bs.length ≤ xs.length := by
  induction h generalizing xs with
  | nil => exact Nat.zero_le _
  | @cons c cs live sep _ ih =>
    letI : BEq (List Bool) := instBEqOfDecidableEq
    have hit := covered c (List.mem_cons_self _ _)
    have len := (List.perm_cons_erase hit).length_eq
    have le := ih (xs.erase (mask s c)) (by
      intro d hd
      exact (List.mem_erase_of_ne (distinct s c d live (sep d hd))).mpr
        (covered d (List.mem_cons_of_mem _ hd)))
    rw [List.length_cons,len,List.length_cons]
    exact Nat.succ_le_succ le

theorem optimum : ∃ k, Optimal s k := by
  suffices ∀ n, (∀ bs, Pack s bs → bs.length ≤ n) → ∃ k, Optimal s k by
    apply this (bits s.enum.length).length
    intro bs h
    exact finite_bound s h _ (by
      intro d _
      have mem := enumerated (mask s d)
      rw [show (mask s d).length = s.enum.length from List.length_map _ _] at mem
      exact mem)
  intro n
  induction n with
  | zero => exact fun h => ⟨0,⟨[],.nil,rfl⟩,h⟩
  | succ n ih =>
    intro h
    by_cases ok : ∃ bs, Pack s bs ∧ bs.length = n+1
    · exact ⟨n+1,ok,h⟩
    apply ih
    intro bs pack
    have ne : bs.length ≠ n+1 := fun e => ok ⟨bs,pack,e⟩
    have := h bs pack
    omega

theorem maximum :
    ∃ k, Optimal s k ∧
      (∀ p, (∃ t, skeleton t = p ∧ Works s t) ↔ p.depth ≤ k) ∧
      (∀ t, Works s t → (skeleton t).pegs ≤ 2^k) ∧
      (∃ t, Works s t ∧ (skeleton t).pegs = 2^k) := by
  obtain ⟨k,opt⟩ := optimum s
  refine ⟨k,opt,?_,capacity s opt⟩
  intro p
  rw [depth_iff]
  constructor
  · rintro ⟨bs,pack,le⟩
    exact Nat.le_trans le (opt.2 bs pack)
  intro le
  obtain ⟨bs,h,e⟩ := opt.1
  exact ⟨bs,h,by rw [e]; exact le⟩

end PegCodes

/-!
Deletion semantics. Use addresses in the original tree as peg names.
A pick drops some leaves and labels each survivor by its address after
suppressing unary branches. This is independent of traversal order.
-/
namespace PegCodes
open Tree

abbrev Addr := List Bool
abbrev Choice := Addr → Option Addr

def branch (l r : Choice) : Choice
  | [] => none
  | false::p => l p
  | true::p => r p

def gone : Choice := fun _ => none
def side (b : Bool) (f : Choice) : Choice := fun x => (f x).map (b :: ·)

inductive Pick : Tree → Tree → Choice → Prop
  | leaf : Pick leaf leaf (fun p => if p = [] then some [] else none)
  | left {u l r f b} : Pick u l f → Pick u (node b l r) (branch f gone)
  | right {u l r g b} : Pick u r g → Pick u (node b l r) (branch gone g)
  | both {u v l r f g b} : Pick u l f → Pick v r g →
    Pick (node b u v) (node b l r) (branch (side false f) (side true g))

variable {u t : Tree} {f : Choice}

theorem picks : Prune u t ↔ ∃ f, Pick u t f := by
  constructor
  · intro h
    induction h with
    | leaf => exact ⟨_,.leaf⟩
    | left _ i => obtain ⟨f,h⟩ := i; exact ⟨_,.left h⟩
    | right _ i => obtain ⟨f,h⟩ := i; exact ⟨_,.right h⟩
    | both _ _ i j =>
      obtain ⟨f,h⟩ := i
      obtain ⟨g,k⟩ := j
      exact ⟨_,.both h k⟩
  rintro ⟨f,h⟩
  induction h with
  | leaf => exact .leaf
  | left _ i => exact .left i
  | right _ i => exact .right i
  | both _ _ i j => exact .both i j

def Tip : Tree → Addr → Prop
  | leaf, p => p = []
  | node _ l _, false::p => Tip l p
  | node _ _ r, true::p => Tip r p
  | node _ _ _, [] => False

def Selects (t : Tree) (m : Addr → Bool) (f : Choice) :=
  ∀ p, Tip t p → (f p).isSome = m p

/-- Every mask on physical peg addresses is either empty or has a pick. -/
theorem every_mask (t : Tree) (m : Addr → Bool) :
    Selects t m gone ∨ ∃ u f, Pick u t f ∧ Selects t m f := by
  induction t generalizing m with
  | leaf =>
    by_cases e : m [] = true
    · right
      refine ⟨_,_,.leaf,?_⟩
      intro p h
      rw [show p = [] from h]
      exact e.symm
    left
    intro p h
    rw [show p = [] from h]
    simp [gone,e]
  | node b l r i j =>
    rcases i (fun p => m (false::p)) with a|⟨u,f,h,a⟩ <;>
      rcases j (fun p => m (true::p)) with c|⟨v,g,k,c⟩
    · left
      rintro (_|⟨d,p⟩) hp
      · exact False.elim hp
      cases d
      · exact a p hp
      exact c p hp
    · right
      refine ⟨_,_,.right k,?_⟩
      rintro (_|⟨d,p⟩) hp
      · exact False.elim hp
      cases d
      · exact a p hp
      exact c p hp
    · right
      refine ⟨_,_,.left h,?_⟩
      rintro (_|⟨d,p⟩) hp
      · exact False.elim hp
      cases d
      · exact a p hp
      exact c p hp
    right
    refine ⟨_,_,.both h k,?_⟩
    rintro (_|⟨d,p⟩) hp
    · exact False.elim hp
    cases d
    · simpa [branch,side] using a p hp
    simpa [branch,side] using c p hp

/-- Two different survivors cannot be assigned the same new address. -/
theorem faithful (h : Pick u t f) {x y z : Addr} (a : f x = some z) (b : f y = some z) :
    x = y := by
  induction h generalizing x y z with
  | leaf =>
    cases x <;> cases y <;> simp_all
  | left _ i | right _ i =>
    cases x <;> cases y <;> simp only [branch,gone] at a b <;> try contradiction
    all_goals
      rename_i c p d q
      cases c <;> cases d <;> simp only [branch,gone] at a b <;> try contradiction
      exact congrArg _ (i a b)
  | both _ _ i j =>
    cases x <;> cases y <;> simp only [branch] at a b <;> try contradiction
    rename_i c p d q
    cases c <;> cases d <;> simp [branch,side] at a b
    all_goals
      obtain ⟨m,k,rfl⟩ := a
      obtain ⟨n,e,eq⟩ := b
      simp at eq
    · subst n; exact congrArg _ (i k e)
    subst n; exact congrArg _ (j k e)

variable {A B S : Type}

def visit (t : Tree) (label : Addr → Option A) (i : Nat) : Word A :=
  match t with
  | .leaf => match label [] with
    | none => []
    | some a => [(a,false)]
  | .node b l r =>
    let x := visit l (fun p => label (false::p)) i
    let y := visit r (fun p => label (true::p)) i
    if b i then y ++ x else x ++ y

theorem no_visit (t : Tree) (i : Nat) : visit t (fun _ => (none : Option A)) i = [] := by
  induction t with
  | leaf => rfl
  | node b l r u v => simp [visit,u,v]

theorem contract (h : Pick u t f) (label : Addr → A) (i : Nat) :
    visit t (fun p => (f p).map label) i = visit u (some ∘ label) i := by
  induction h generalizing label with
  | leaf => rfl
  | @left u l r f b _ ih =>
    simp [visit,branch,gone,no_visit,ih]
  | @right u l r f b _ ih =>
    simp [visit,branch,gone,no_visit,ih]
  | @both u v l r f g b _ _ ih jh =>
    simp only [visit,branch,side,Option.map_map]
    rw [ih,jh]
    rfl

def filterTurn (g : A → Option B) (x : Turn A) : Option (Turn B) :=
  (g x.1).map fun b => (b,x.2)

def project (g : A → Option B) (w : Word A) := w.filterMap (filterTurn g)

theorem projected_visit (t : Tree) (label : Addr → A) (i : Nat) (g : A → Option B) :
    project g (visit t (some ∘ label) i) = visit t (g ∘ label) i := by
  induction t generalizing label with
  | leaf =>
    simp only [visit,Function.comp_apply,project,List.filterMap_cons,filterTurn]
    cases g (label []) <;> rfl
  | node b l r ih jh =>
    rw [visit,visit]
    have e := ih (fun p => label (false::p))
    have d := jh (fun p => label (true::p))
    simp only [Function.comp_def,project] at e d ⊢
    split <;> rw [List.filterMap_append,e,d]

theorem project_undo (g : A → Option B) (w : Word A) :
    project g (undo w) = undo (project g w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [project,undo,List.reverse_cons,List.map_append,List.map_singleton,
      List.filterMap_append,List.filterMap_cons,filterTurn] at ih ⊢
    rw [ih]
    cases e : g x.1 <;> simp [filterTurn,inv,e]

theorem project_wind (g : A → Option B) (w : Word S) (f : S → Word A) :
    project g (wind f w) = wind (fun i => project g (f i)) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : project g (encode f x) = encode (fun i => project g (f i)) x := by
      unfold encode
      split
      · exact project_undo _ _
      rfl
    unfold project at ih e ⊢
    unfold wind at ih ⊢
    rw [List.bind_cons,List.filterMap_append,e,ih,List.bind_cons]

variable (s : Signs)

/-- The full winding, on physical addresses, before any pegs are removed. -/
def cord (t : Tree) := wind (visit t some) s.enum

/-- Erase the removed pegs from every pass, then use local names
for the survivors. This is a literal filter on the original word. -/
def readout (t : Tree) (f : Choice) (label : Addr → A) :=
  project (fun p => (f p).map label) (cord s t)

theorem readout_eq (h : Pick u t f) (label : Addr → A) :
    readout s t f label = wind (visit u (some ∘ label)) s.enum := by
  unfold readout cord
  rw [project_wind]
  apply congrArg (fun g => wind g s.enum)
  funext i
  exact (projected_visit t id i (fun p => (f p).map label)).trans (contract h label i)

theorem rename_pass (v : Nat → Word A) (w : B → Word A) (k : Nat → B)
    (e : ∀ i, v i = w (k i)) :
    wind v s.enum = wind w (s.enum.map (stamp k)) := by
  generalize s.enum = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold wind at *
    simp only [List.map_cons,List.bind_cons,ih]
    simp only [stamp,encode,e]

def pairName : Addr → Bool
  | x::_ => x
  | [] => false

def tripleName : Addr → Peg
  | _::x::_ => some x
  | _ => none

theorem read_pair {a : Tag} (h : Pick (pair a) t f) :
    readout s t f pairName = PairWord s a := by
  rw [readout_eq s h]
  apply rename_pass
  intro i
  unfold pair
  simp only [visit,two]
  cases a i <;> rfl

theorem read_left {a b : Tag} (h : Pick (node a (pair b) leaf) t f) :
    readout s t f tripleName = TripleWord s a b false := by
  rw [readout_eq s h]
  apply rename_pass
  intro i
  unfold pair
  simp only [visit,orders,three]
  cases a i <;> cases b i <;> rfl

theorem read_right {a b : Tag} (h : Pick (node a leaf (pair b)) t f) :
    readout s t f tripleName = TripleWord s a b true := by
  rw [readout_eq s h]
  apply rename_pass
  intro i
  unfold pair
  simp only [visit,orders,three]
  cases a i <;> cases b i <;> rfl

/-- The new addresses are exactly the tips of the contracted tree. -/
theorem image (h : Pick u t f) {x z : Addr} (a : f x = some z) : Tip t x ∧ Tip u z := by
  induction h generalizing x z with
  | leaf =>
    cases x <;> simp at a
    exact ⟨rfl,a⟩
  | left _ i | right _ i =>
    cases x with
    | nil => contradiction
    | cons b p =>
      cases b <;> simp only [branch,gone] at a <;> try contradiction
      exact i a
  | both _ _ i j =>
    cases x with
    | nil => contradiction
    | cons b p =>
      cases b <;> simp [branch,side] at a
      · obtain ⟨_,k,rfl⟩ := a
        exact i k
      obtain ⟨_,k,rfl⟩ := a
      exact j k

theorem onto (h : Pick u t f) {z : Addr} (a : Tip u z) :
    ∃ x, Tip t x ∧ f x = some z := by
  induction h generalizing z with
  | leaf =>
    rw [show z = [] from a]
    exact ⟨[],rfl,rfl⟩
  | left _ i =>
    obtain ⟨p,e,k⟩ := i a
    exact ⟨false::p,e,k⟩
  | right _ i =>
    obtain ⟨p,e,k⟩ := i a
    exact ⟨true::p,e,k⟩
  | both _ _ i j =>
    cases z with
    | nil => exact False.elim a
    | cons b z =>
      cases b
      · obtain ⟨p,e,k⟩ := i (z:=z) a
        exact ⟨false::p,e,by simp [branch,side,k]⟩
      obtain ⟨p,e,k⟩ := j (z:=z) a
      exact ⟨true::p,e,by simp [branch,side,k]⟩

theorem peg_pos (t : Tree) : 0 < (skeleton t).pegs := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node _ _ _ i j => rw [skeleton,Shape.pegs]; omega

theorem peg_one (h : (skeleton u).pegs = 1) : u = leaf := by
  cases u with
  | leaf => rfl
  | node _ l r =>
    rw [skeleton,Shape.pegs] at h
    have := peg_pos l
    have := peg_pos r
    omega

theorem peg_two (h : (skeleton u).pegs = 2) : ∃ a, u = pair a := by
  cases u with
  | leaf => contradiction
  | node b l r =>
    rw [skeleton,Shape.pegs] at h
    have := peg_pos l
    have := peg_pos r
    exact ⟨b,by rw [peg_one (u:=l) (by omega),peg_one (u:=r) (by omega)]; rfl⟩

theorem peg_three (h : (skeleton u).pegs = 3) :
    ∃ a b, u = node a (pair b) leaf ∨ u = node a leaf (pair b) := by
  cases u with
  | leaf => contradiction
  | node c l r =>
    rw [skeleton,Shape.pegs] at h
    have := peg_pos l
    have := peg_pos r
    by_cases e : (skeleton l).pegs = 2
    · obtain ⟨b,eq⟩ := peg_two e
      exact ⟨c,b,.inl (by rw [eq,peg_one (u:=r) (by omega)])⟩
    obtain ⟨b,eq⟩ := peg_two (u:=r) (by omega)
    exact ⟨c,b,.inr (by rw [eq,peg_one (u:=l) (by omega)])⟩

def Named (u : Tree) (label : Addr → A) :=
  ∀ x y, Tip u x → Tip u y → label x = label y → x = y

theorem pair_address {a : Tag} {x : Addr} (h : Tip (pair a) x) :
    x = [false] ∨ x = [true] := by
  cases x with
  | nil => exact False.elim h
  | cons b p =>
    cases b <;> rw [show p = [] from h] <;> decide

theorem pair_named (h : (skeleton u).pegs = 2) : Named u pairName := by
  obtain ⟨a,rfl⟩ := peg_two h
  intro x y hx hy
  rcases pair_address hx with rfl|rfl <;> rcases pair_address hy with rfl|rfl <;> decide

theorem triple_address {a b : Tag} {x : Addr} (h : Tip (node a (pair b) leaf) x) :
    x = [false,false] ∨ x = [false,true] ∨ x = [true] := by
  cases x with
  | nil => exact False.elim h
  | cons d p =>
    cases d
    · rcases pair_address (a:=b) (x:=p) h with rfl|rfl <;> decide
    rw [show p = [] from h]
    decide

theorem other_address {a b : Tag} {x : Addr} (h : Tip (node a leaf (pair b)) x) :
    x = [true,false] ∨ x = [true,true] ∨ x = [false] := by
  cases x with
  | nil => exact False.elim h
  | cons d p =>
    cases d
    · rw [show p = [] from h]
      decide
    rcases pair_address (a:=b) (x:=p) h with rfl|rfl <;> decide

theorem triple_named (h : (skeleton u).pegs = 3) : Named u tripleName := by
  obtain ⟨a,b,h⟩ := peg_three h
  rcases h with rfl|rfl <;> intro x y hx hy
  · rcases triple_address hx with rfl|rfl|rfl <;>
      rcases triple_address hy with rfl|rfl|rfl <;> decide
  rcases other_address hx with rfl|rfl|rfl <;>
    rcases other_address hy with rfl|rfl|rfl <;> decide

/-- The erasure test on the full signed cord. The number of survivors
is counted on the contracted tree, whose leaves correspond one-to-one
to retained addresses by faithful, image and onto. -/
def Trials (t : Tree) := ∀ u f, Pick u t f →
    ((skeleton u).pegs = 2 → Clears (readout s t f pairName)) ∧
    ((skeleton u).pegs = 3 → ¬ Clears (readout s t f tripleName))

theorem trials_iff (t : Tree) : Trials s t ↔ Works s t := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a e
      obtain ⟨f,k⟩ := picks.mp e
      rw [← read_pair s k]
      exact (h _ f k).1 rfl
    · intro a b e
      obtain ⟨f,k⟩ := picks.mp e
      rw [← read_left s k]
      exact (h _ f k).2 rfl
    intro a b e
    obtain ⟨f,k⟩ := picks.mp e
    rw [← read_right s k]
    exact (h _ f k).2 rfl
  rintro ⟨pairs,left,right⟩ u f h
  constructor
  · intro e
    obtain ⟨a,rfl⟩ := peg_two e
    rw [read_pair s h]
    exact pairs a (picks.mpr ⟨f,h⟩)
  intro e
  obtain ⟨a,b,e⟩ := peg_three e
  rcases e with rfl|rfl
  · rw [read_left s h]
    exact left a b (picks.mpr ⟨f,h⟩)
  rw [read_right s h]
  exact right a b (picks.mpr ⟨f,h⟩)

theorem exact_test (t : Tree) : Trials s t ↔ Good s t := by
  rw [trials_iff,criterion]

theorem exact_capacity :
    ∃ k, Optimal s k ∧
      (∀ p, (∃ t, skeleton t = p ∧ Trials s t) ↔ p.depth ≤ k) ∧
      (∀ t, Trials s t → (skeleton t).pegs ≤ 2^k) ∧
      (∃ t, Trials s t ∧ (skeleton t).pegs = 2^k) := by
  simpa only [trials_iff] using maximum s

/-! Singleton behavior. Balance counts negative turns minus positive
ones, so zero is exactly the equal-sign-count condition. -/
def balance : Signs → Int
  | [] => 0
  | x::xs => (if x then 1 else -1) + balance xs

theorem add_balance (l r : Signs) : balance (l ++ r) = balance l + balance r := by
  induction l with
  | nil => simp [balance]
  | cons x l i => rw [List.cons_append,balance,i,balance]; omega

theorem matched_balance {p : Shape} (h : Binary s p) : balance s = 0 := by
  induction p generalizing s with
  | empty => rw [show s = [] from h]; rfl
  | split p q i j =>
    obtain ⟨x,y,l,r,rfl,eq,a,b⟩ := h
    rw [balance,add_balance,balance,i l a,j r b,eq]
    cases x <;> decide

def Edge (s : Signs) := ∃ l x r, s = l ++ x :: (!x) :: r

theorem tilted (x : Bool) (h : ¬ Edge (x::s)) :
    if x then 0 < balance (x::s) else balance (x::s) < 0 := by
  induction s generalizing x with
  | nil => cases x <;> decide
  | cons y ys ih =>
    have eq : x = y := by
      by_cases e : x = y
      · exact e
      have ne : y = !x := by cases x <;> cases y <;> simp_all
      exact (h ⟨[],x,ys,by rw [ne]; rfl⟩).elim
    subst y
    have b := ih x (by
      rintro ⟨l,z,r,e⟩
      exact h ⟨x::l,z,r,by rw [List.cons_append,e]⟩)
    cases x <;> simp [balance] at b ⊢ <;> omega

theorem balanced_iff : balance s = 0 ↔ ∃ p, Binary s p := by
  refine ⟨?_,fun ⟨_,h⟩ => matched_balance s h⟩
  suffices ∀ n, s.length ≤ n → balance s = 0 → ∃ p, Binary s p from this _ (Nat.le_refl _)
  intro n
  induction n generalizing s with
  | zero =>
    intro le _
    rw [List.length_eq_zero.mp (by omega : s.length = 0)]
    exact ⟨.empty,rfl⟩
  | succ n ih =>
    intro le eq
    by_cases e : Edge s
    · obtain ⟨l,x,r,rfl⟩ := e
      have h : balance (l ++ r) = 0 := by
        rw [add_balance,balance,balance] at eq
        rw [add_balance]
        cases x <;> simp at eq <;> omega
      obtain ⟨p,hp⟩ := ih (l ++ r) (by simp at le ⊢; omega) h
      exact insert_fit hp (l:=l) (r:=r) rfl x (!x) rfl
    cases s with
    | nil => exact ⟨.empty,rfl⟩
    | cons x xs =>
      have h := tilted xs x e
      cases x <;> simp [eq] at h

theorem single_release (h : Pick leaf t f) :
    Clears (readout s t f (fun _ => ())) ↔ balance s = 0 := by
  rw [readout_eq s h,balanced_iff]
  let k : Nat → Unit := fun _ => ()
  let w : Unit → Word Unit := fun _ => [((),false)]
  rw [rename_pass s _ w k (by intro; rfl)]
  have eq : wind w (s.enum.map (stamp k)) = s.enum.map (stamp k) := by
    generalize s.enum = l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have e : encode w (stamp k x) = [stamp k x] := by
        obtain ⟨n,b⟩ := x
        cases b <;> rfl
      unfold wind at *
      rw [List.map_cons,List.bind_cons,e,ih]; rfl
  rw [eq,pass_matching]
  have rule : legal k = fun x y => y.2 = !x.2 := by
    funext x y
    simp [legal,k]
  rw [rule]
  have same := List.enum_map_snd s
  apply Iff.intro
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    unfold Binary
    rw [← same,fit_map]
    exact h
  rintro ⟨p,h⟩
  unfold Binary at h
  rw [← same,fit_map] at h
  exact ⟨p,h⟩

theorem forced_balance (h : Trials s t) (large : 2 ≤ (skeleton t).pegs) :
    balance s = 0 := by
  cases t with
  | leaf => contradiction
  | node b l r =>
    obtain ⟨p,v⟩ := ((exact_test s _).mp h).1
    exact matched_balance s ((xor_view s b p).mp v).1

/-! Arbitrary surviving subsets. Any further removal is another
deletion of letters, so a retained triple forces the whole subset. -/

theorem delete_clears {w : Word A} (h : Clears w) (g : A → Option B) : Clears (project g w) := by
  induction h with
  | nil => exact .nil
  | pair l r x _ ih =>
    unfold project at ih ⊢
    rw [List.filterMap_append] at ih ⊢
    cases e : g x.1 with
    | none => simpa [List.filterMap_cons,filterTurn,inv,e] using ih
    | some y =>
      simpa [List.filterMap_cons,filterTurn,inv,e] using
        Clears.pair (l.filterMap (filterTurn g)) (r.filterMap (filterTurn g)) (y,x.2) ih

theorem prune_trans {v : Tree} (a : Prune v u) (b : Prune u t) : Prune v t := by
  induction b generalizing v with
  | leaf => exact a
  | left _ i => exact .left (i a)
  | right _ i => exact .right (i a)
  | both _ _ i j =>
    cases a with
    | left a => exact .left (i a)
    | right a => exact .right (j a)
    | both a b => exact .both (i a) (j b)

theorem has_triple (large : 3 ≤ (skeleton u).pegs) :
    ∃ v, Prune v u ∧ (skeleton v).pegs = 3 := by
  cases u with
  | leaf => contradiction
  | node b l r =>
    cases l with
    | node c x y =>
      exact ⟨node b (pair c) leaf,.both (.both (singleton x) (singleton y)) (singleton r),rfl⟩
    | leaf =>
      cases r with
      | leaf => contradiction
      | node c x y =>
        exact ⟨node b leaf (pair c),.both .leaf (.both (singleton x) (singleton y)),rfl⟩

theorem all_larger (h : Trials s t) (p : Prune u t) (large : 3 ≤ (skeleton u).pegs) :
    ¬ Clears (cord s u) := by
  obtain ⟨v,e,n⟩ := has_triple large
  obtain ⟨f,k⟩ := picks.mp e
  obtain ⟨g,q⟩ := picks.mp (prune_trans e p)
  intro release
  have z : Clears (readout s u f tripleName) := delete_clears release _
  rw [readout_eq s k,← readout_eq s q] at z
  exact (h v g q).2 n z

theorem small_releases (h : Trials s t) (bal : balance s = 0)
    (p : Prune u t) (small : (skeleton u).pegs ≤ 2) : Clears (cord s u) := by
  obtain ⟨f,k⟩ := picks.mp p
  by_cases e : (skeleton u).pegs = 2
  · have release := (h u f k).1 e
    obtain ⟨b,rfl⟩ := peg_two e
    rw [readout_eq s k] at release
    have z := delete_clears release (fun d => some [d])
    rw [project_wind] at z
    have eq : (fun i => project (fun d => some [d])
        (visit (pair b) (some ∘ pairName) i)) = visit (pair b) some := by
      funext i
      rw [projected_visit]
      unfold pair
      simp only [visit]
      cases b i <;> rfl
    rw [eq] at z
    exact z
  have := peg_pos u
  obtain rfl := peg_one (u:=u) (by omega)
  have release := (single_release s k).mpr bal
  rw [readout_eq s k] at release
  have z := delete_clears release (fun _ => some ([] : Addr))
  rw [project_wind] at z
  exact z

/-- For every actual nonempty selection, the identity test is exact.
Use the contracted addresses themselves as names for the survivors. -/
theorem all_survivors (h : Trials s t) (bal : balance s = 0) (k : Pick u t f) :
    Clears (readout s t f id) ↔ (skeleton u).pegs ≤ 2 := by
  rw [readout_eq s k]
  change Clears (cord s u) ↔ _
  have p := picks.mpr ⟨f,k⟩
  refine ⟨fun release => ?_,small_releases s h bal p⟩
  by_cases e : (skeleton u).pegs ≤ 2
  · exact e
  exact (all_larger s h p (by omega) release).elim

theorem lift_triple (n : (skeleton u).pegs = 3)
    (release : Clears (wind (visit u (some ∘ tripleName)) s.enum)) :
    Clears (cord s u) := by
  obtain ⟨a,b,e⟩ := peg_three n
  rcases e with rfl|rfl
  · let g : Peg → Option Addr
      | none => some [true]
      | some x => some [false,x]
    have z := delete_clears release g
    rw [project_wind] at z
    have eq : (fun i => project g (visit (node a (pair b) leaf) (some ∘ tripleName) i)) =
        visit (node a (pair b) leaf) some := by
      funext i
      rw [projected_visit]
      unfold pair
      simp only [visit]
      cases a i <;> cases b i <;> rfl
    rw [eq] at z
    exact z
  let g : Peg → Option Addr
    | none => some [false]
    | some x => some [true,x]
  have z := delete_clears release g
  rw [project_wind] at z
  have eq : (fun i => project g (visit (node a leaf (pair b)) (some ∘ tripleName) i)) =
      visit (node a leaf (pair b)) some := by
    funext i
    rw [projected_visit]
    unfold pair
    simp only [visit]
    cases a i <;> cases b i <;> rfl
  rw [eq] at z
  exact z

def Wins (t : Tree) :=
  ∀ u f, Pick u t f → (Clears (readout s t f id) ↔ (skeleton u).pegs ≤ 2)

theorem wins_iff (t : Tree) : Wins s t ↔ balance s = 0 ∧ Trials s t := by
  refine ⟨fun win => ?_,fun ⟨bal,h⟩ _ _ k => all_survivors s h bal k⟩
  have reduced (u : Tree) (f : Choice) (k : Pick u t f) :
      Clears (cord s u) ↔ (skeleton u).pegs ≤ 2 := by
    have e := win u f k
    rw [readout_eq s k] at e
    exact e
  constructor
  · obtain ⟨g,k⟩ := picks.mp (singleton t)
    apply (single_release s k).mp
    have z := delete_clears ((reduced leaf g k).mpr (by decide)) (fun _ => some ())
    unfold cord at z
    rw [project_wind] at z
    rw [readout_eq s k]
    exact z
  intro u f k
  rw [readout_eq s k,readout_eq s k]
  constructor
  · intro n
    have release := (reduced u f k).mpr (by omega)
    have z := delete_clears release (some ∘ pairName)
    unfold cord at z
    rw [project_wind] at z
    have e : (fun i => project (some ∘ pairName) (visit u some i)) =
        visit u (some ∘ pairName) := by
      funext i
      exact projected_visit u id i _
    rw [e] at z
    exact z
  intro n e
  have := (reduced u f k).mp (lift_triple s n e)
  omega

theorem final_criterion (t : Tree) : Wins s t ↔ balance s = 0 ∧ Good s t := by
  rw [wins_iff,exact_test]

theorem final_capacity (bal : balance s = 0) :
    ∃ k, Optimal s k ∧
      (∀ p, (∃ t, skeleton t = p ∧ Wins s t) ↔ p.depth ≤ k) ∧
      (∀ t, Wins s t → (skeleton t).pegs ≤ 2^k) ∧
      (∃ t, Wins s t ∧ (skeleton t).pegs = 2^k) := by
  simpa only [wins_iff,bal,true_and] using exact_capacity s

end PegCodes
