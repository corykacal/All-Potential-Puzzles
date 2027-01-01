/-!
Finite group panels by binary prefix replacement.
Prepend UniversalPanel.lean and check via lean -j1 --stdin.

A prefix permutation and its inverse both act by finite tables on
binary streams. We use a uniform depth on the input side, allowing
different output lengths. Equalities are equalities of functions on
all streams. This proof does not require a finite presentation of V.
-/

namespace CosetRefinement
open UniversalPanel

abbrev Stream := Nat → Bool
abbrev Bits := List Bool
variable {A R P X : Type} {G H : Group}

def put : Bits → Stream → Stream
  | [], x => x
  | b :: w, x => fun n => Nat.casesOn n b (put w x)

theorem put_append (a b : Bits) (x : Stream) :
    put (a ++ b) x = put a (put b x) := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    funext n
    cases n with
    | zero => rfl
    | succ n => exact congrFun ih n

theorem extends_word {a b : Bits} {x y : Stream}
    (eq : put a x = put b y) (len : b.length ≤ a.length) :
    ∃ t, a = b ++ t := by
  induction b generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons c b ih =>
    cases a with
    | nil => simp at len
    | cons d a =>
      have cd : d = c := congrFun eq 0
      have sub : put a x = put b y := funext (fun n => congrFun eq (n+1))
      obtain ⟨t,rfl⟩ := ih sub (by simpa using len)
      exact ⟨t,by rw [cd]; rfl⟩

def Table (f : Stream → Stream) :=
  ∃ n, ∀ a : Bits, n ≤ a.length → ∃ b : Bits, ∀ x, f (put a x) = put b x

theorem identity_table : Table (fun x => x) :=
  ⟨0,fun a _ => ⟨a,fun _ => rfl⟩⟩

theorem compose_table {f g : Stream → Stream} (hf : Table f) (hg : Table g) :
    Table (fun x => f (g x)) := by
  obtain ⟨n,hf⟩ := hf
  obtain ⟨m,hg⟩ := hg
  refine ⟨m+n,?_⟩
  intro w lw
  obtain ⟨u,gu⟩ := hg (w.take m) (by rw [List.length_take]; omega)
  obtain ⟨v,fv⟩ := hf (u ++ w.drop m) (by rw [List.length_append,List.length_drop]; omega)
  refine ⟨v,fun x => ?_⟩
  calc
    f (g (put w x)) = f (g (put (w.take m) (put (w.drop m) x))) := by
      rw [← put_append,List.take_append_drop]
    _ = put v x := by rw [gu,← put_append,fv]

structure Map where
  run : Stream → Stream
  undo : Stream → Stream
  left : ∀ x, undo (run x) = x
  right : ∀ x, run (undo x) = x
  front : Table run
  back : Table undo

theorem ext {a b : Map} (h : ∀ x, a.run x = b.run x) : a = b := by
  have inv : a.undo = b.undo := by
    funext x
    calc
      a.undo x = a.undo (b.run (b.undo x)) := by rw [b.right]
      _ = b.undo x := by rw [← h,a.left]
  have eq := funext h
  cases a; cases b
  simp only at inv eq
  cases inv; cases eq; rfl

def unitMap : Map := ⟨id,id,fun _ => rfl,fun _ => rfl,identity_table,identity_table⟩

def compose (a b : Map) : Map :=
  ⟨fun x => a.run (b.run x), fun x => b.undo (a.undo x),
   fun x => by simp only [a.left,b.left], fun x => by simp only [b.right,a.right],
   compose_table a.front b.front,compose_table b.back a.back⟩

def reverse (a : Map) : Map := ⟨a.undo,a.run,a.right,a.left,a.back,a.front⟩

def V : Group where
  carrier := Map
  e := unitMap
  mul := compose
  inv := reverse
  assoc := fun _ _ _ => ext (fun _ => rfl)
  left := fun _ => ext (fun _ => rfl)
  right := fun _ => ext (fun _ => rfl)
  linv := fun a => ext a.left
  rinv := fun a => ext a.right

/-- A complete binary prefix code with a total inverse parser. -/
structure Code (A : Type) where
  path : A → Bits
  parse : Stream → A × Stream
  read : ∀ a x, parse (put (path a) x) = (a,x)
  write : ∀ x, put (path (parse x).1) (parse x).2 = x
  bound : ∃ n, ∀ a, (path a).length ≤ n

def act (c : Code G.carrier) (g : G.carrier) (x : Stream) :=
  put (c.path (G.mul g (c.parse x).1)) (c.parse x).2

theorem act_leaf (c : Code G.carrier) (g a : G.carrier) (x : Stream) :
    act c g (put (c.path a) x) = put (c.path (G.mul g a)) x := by
  simp only [act,c.read]

theorem replacement (c : Code A) (f : A → Bits) :
    Table (fun x => put (f (c.parse x).1) (c.parse x).2) := by
  obtain ⟨n,bound⟩ := c.bound
  refine ⟨n,?_⟩
  intro w len
  let x := put w (fun _ => false)
  obtain ⟨t,eq⟩ := extends_word (a := w) (x := fun _ => false)
    (c.write x).symm (Nat.le_trans (bound _) len)
  refine ⟨f (c.parse x).1 ++ t,fun y => ?_⟩
  simp only [eq,put_append,c.read]

theorem act_table (c : Code G.carrier) (g : G.carrier) : Table (act c g) :=
  replacement c (fun a => c.path (G.mul g a))

theorem action_id (c : Code G.carrier) (x : Stream) : act c G.e x = x := by
  rw [act,G.left,c.write]

theorem action_mul (c : Code G.carrier) (a b : G.carrier) (x : Stream) :
    act c (G.mul a b) x = act c a (act c b x) := by
  simp only [act,c.read,G.assoc]

def regular (c : Code G.carrier) : Hom G V where
  send := fun a => (⟨act c a,act c (G.inv a),
    fun x => by rw [← action_mul,G.linv,action_id],
    fun x => by rw [← action_mul,G.rinv,action_id],act_table c a,act_table c (G.inv a)⟩ : Map)
  unit := ext (action_id c)
  mul := fun a b => ext (action_mul c a b)

theorem faithful (c : Code G.carrier) : Faithful (regular c) := by
  intro a b eq
  let x := put (c.path G.e) (fun _ => false)
  have e : act c a x = act c b x := congrArg (fun p : Map => p.run x) eq
  have r := congrArg (fun y => (c.parse y).1) e
  simpa only [x,act_leaf,G.right,c.read] using r

def Listed (A : Type) := ∃ l : List A, ∀ a, a ∈ l

private structure PartialCode (l : List A) where
  path : A → Bits
  parse : Stream → A × Stream
  read : ∀ a ∈ l, ∀ x, parse (put (path a) x) = (a,x)
  live : ∀ x, (parse x).1 ∈ l
  write : ∀ x, put (path (parse x).1) (parse x).2 = x
  bound : ∃ n, ∀ a, (path a).length ≤ n

private theorem rebuild (x : Stream) (b : Bool) (h : x 0 = b) (w : Bits) (y : Stream)
    (tail : put w y = fun n => x (n+1)) : put (b::w) y = x := by
  funext n
  cases n with
  | zero => exact h.symm
  | succ n => exact congrFun tail n

private theorem partial_code (a : A) (l : List A) : Nonempty (PartialCode (a::l)) := by
  letI := Classical.typeDecidableEq A
  induction l generalizing a with
  | nil =>
    exact ⟨⟨fun _ => [],fun x => (a,x),by simp [put],by simp,fun _ => rfl,
      ⟨0,fun _ => Nat.le_refl _⟩⟩⟩
  | cons b l ih =>
    obtain ⟨c⟩ := ih b
    by_cases ha : a ∈ b::l
    · refine ⟨⟨c.path,c.parse,?_,fun x => List.Mem.tail _ (c.live x),c.write,c.bound⟩⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact c.read t ha
      · exact c.read t h
    let path (t : A) : Bits := if t = a then [false] else true::c.path t
    let parse (x : Stream) :=
      let tail := fun n => x (n+1)
      if x 0 then c.parse tail else (a,tail)
    refine ⟨⟨path,parse,?_,?_,?_,?_⟩⟩
    · intro t mem x
      rcases List.mem_cons.mp mem with rfl|h
      · simp only [path,if_true]; rfl
      · have ne : t ≠ a := fun eq => ha (eq ▸ h)
        simp only [path,if_neg ne]
        exact c.read t h x
    · intro x
      dsimp only [parse]
      split
      · exact List.Mem.tail _ (c.live _)
      · exact List.Mem.head _
    · intro x
      let tail := fun n => x (n+1)
      have ne : (c.parse tail).1 ≠ a := fun eq => ha (eq ▸ c.live tail)
      cases h : x 0 with
      | false =>
        have eq : parse x = (a,tail) := by simp [parse,h,tail]
        rw [eq]
        simp only [path,if_true]
        exact rebuild x false h [] tail rfl
      | true =>
        have eq : parse x = c.parse tail := by simp [parse,h,tail]
        rw [eq]
        simp only [path,if_neg ne]
        exact rebuild x true h _ _ (c.write tail)
    · obtain ⟨n,hn⟩ := c.bound
      refine ⟨n+1,fun t => ?_⟩
      have := hn t
      dsimp only [path]
      split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem finite_code (a : A) (fin : Listed A) : Nonempty (Code A) := by
  obtain ⟨l,full⟩ := fin
  obtain ⟨c⟩ := partial_code a l
  exact ⟨⟨c.path,c.parse,fun t => c.read t (List.Mem.tail _ (full t)),c.write,c.bound⟩⟩

noncomputable def initial (G : Group) (fin : Listed G.carrier) : Code G.carrier :=
  Classical.choice (finite_code G.e fin)

/-! A right coset is the orbit of h under left multiplication by i(G).
    No normality is used. -/

def orbit (i : Hom G H) (h x : H.carrier) :=
  ∃ g, H.mul (i.send g) h = x

def Cosets (i : Hom G H) := { p : H.carrier → Prop // ∃ h, orbit i h = p }

def label (i : Hom G H) (h : H.carrier) : Cosets i := ⟨orbit i h,h,rfl⟩

noncomputable def rep (i : Hom G H) (r : Cosets i) : H.carrier :=
  Classical.choose r.property

theorem same_label (i : Hom G H) (g : G.carrier) (h : H.carrier) :
    label i (H.mul (i.send g) h) = label i h := by
  apply Subtype.ext
  funext x
  apply propext
  constructor
  · rintro ⟨a,eq⟩
    exact ⟨G.mul a g,by rw [i.mul,H.assoc]; exact eq⟩
  · rintro ⟨a,eq⟩
    refine ⟨G.mul a (G.inv g),?_⟩
    rw [← H.assoc,← i.mul,G.assoc,G.linv,G.right]
    exact eq

theorem label_rep (i : Hom G H) (r : Cosets i) : label i (rep i r) = r :=
  Subtype.ext (Classical.choose_spec r.property)

theorem listed_cosets (i : Hom G H) (fin : Listed H.carrier) : Listed (Cosets i) := by
  obtain ⟨l,full⟩ := fin
  exact ⟨l.map (label i),fun r => List.mem_map.mpr ⟨rep i r,full _,label_rep i r⟩⟩

theorem coset_factor (i : Hom G H) (h : H.carrier) :
    ∃ g, H.mul (i.send g) (rep i (label i h)) = h := by
  change orbit i (rep i (label i h)) h
  have eq : orbit i (rep i (label i h)) = orbit i h :=
    Classical.choose_spec (label i h).property
  rw [eq]
  exact ⟨G.e,by rw [i.unit,H.left]⟩

structure Factor (i : Hom G H) (R : Type) where
  repr : R → H.carrier
  split : H.carrier → G.carrier × R
  join : ∀ h, H.mul (i.send (split h).1) (repr (split h).2) = h
  recover : ∀ g r, split (H.mul (i.send g) (repr r)) = (g,r)

noncomputable def index (i : Hom G H) (h : H.carrier) := Classical.choose (coset_factor i h)

noncomputable def cosets (i : Hom G H) (inj : Faithful i) : Factor i (Cosets i) where
  repr := rep i
  split := fun h => (index i h,label i h)
  join := fun h => Classical.choose_spec (coset_factor i h)
  recover := by
    intro g r
    let h := H.mul (i.send g) (rep i r)
    have old : H.mul (i.send (index i h)) (rep i (label i h)) = h :=
      Classical.choose_spec (coset_factor i h)
    have lbl : label i h = r := (same_label i g (rep i r)).trans (label_rep i r)
    rw [lbl] at old
    have eq : index i h = g := by
      apply inj
      have right := congrArg (fun x => H.mul x (H.inv (rep i r))) old
      change H.mul (H.mul _ _) _ = H.mul (H.mul _ _) _ at right
      rw [H.assoc,H.assoc,H.rinv,H.right,H.right] at right
      exact right
    exact Prod.ext eq lbl

variable {i : Hom G H}

/-- Each old leaf receives the same suffix tree, indexed by right cosets. -/
def refineCode (F : Factor i R) (c : Code G.carrier) (d : Code R) : Code H.carrier where
  path := fun h => c.path (F.split h).1 ++ d.path (F.split h).2
  parse := fun x =>
    let a := c.parse x
    let b := d.parse a.2
    (H.mul (i.send a.1) (F.repr b.1),b.2)
  read := by
    intro h x
    simp only [put_append,c.read,d.read,F.join]
  write := by
    intro x
    simp only [F.recover,put_append,d.write,c.write]
  bound := by
    obtain ⟨n,hn⟩ := c.bound
    obtain ⟨m,hm⟩ := d.bound
    exact ⟨n+m,fun h => by
      simp only [List.length_append]
      exact Nat.add_le_add (hn _) (hm _)⟩

theorem refined_path (F : Factor i R) (c : Code G.carrier) (d : Code R)
    (a : G.carrier) (r : R) :
    (refineCode F c d).path (H.mul (i.send a) (F.repr r)) = c.path a ++ d.path r := by
  simp only [refineCode,F.recover]

theorem refined_leaf (F : Factor i R) (c : Code G.carrier) (d : Code R)
    (g a : G.carrier) (r : R) (x : Stream) :
    act (refineCode F c d) (i.send g) (put (c.path a ++ d.path r) x) =
      put (c.path (G.mul g a) ++ d.path r) x := by
  rw [← refined_path F c d a r,act_leaf,← H.assoc,← i.mul,refined_path]

theorem extension (F : Factor i R) (c : Code G.carrier) (d : Code R) (g : G.carrier) :
    (regular (refineCode F c d)).send (i.send g) = (regular c).send g := by
  apply ext
  intro x
  change act (refineCode F c d) (i.send g) x = act c g x
  have all (a : G.carrier) (r : R) (y : Stream) :
      act (refineCode F c d) (i.send g) (put (c.path a ++ d.path r) y) =
        act c g (put (c.path a ++ d.path r) y) := by
    rw [refined_leaf,put_append,put_append,act_leaf]
  have eq := all (c.parse x).1 (d.parse (c.parse x).2).1 (d.parse (c.parse x).2).2
  simpa only [put_append,d.write,c.write] using eq

theorem extend_finite (i : Hom G H) (inj : Faithful i) (fin : Listed (Cosets i))
    (c : Code G.carrier) :
    ∃ d : Code H.carrier, ∀ g, (regular d).send (i.send g) = (regular c).send g := by
  obtain ⟨s⟩ := finite_code (label i H.e) fin
  exact ⟨refineCode (cosets i inj) c s,extension (cosets i inj) c s⟩

/-! Diagram arrows may have kernels. Only maps between successive
    versions need to be injective. -/

variable {S : Shape P} {D E : Diagram S}

abbrev Codes (D : Diagram S) := ∀ p, Code (D.obj p).carrier

def copies (c : Codes D) : Copies D V where
  j := fun p => regular (c p)
  mono := fun p => faithful (c p)

noncomputable def start (D : Diagram S) (fin : ∀ p, Listed (D.obj p).carrier) :
    Codes D := fun p => initial (D.obj p) (fin p)

theorem diagram_embedding (c : Codes D) :
    (∀ p, Faithful ((copies c).embed p)) ∧
    ∀ p q (h : S.le p q) x,
      ((panel S V).map h).send (((copies c).embed p).send x) =
        ((copies c).embed q).send ((D.map h).send x) :=
  ⟨(copies c).injective,fun _ _ => (copies c).natural⟩

structure Upgrade (D E : Diagram S) where
  inc : ∀ p, Hom (D.obj p) (E.obj p)
  mono : ∀ p, Faithful (inc p)
  finiteIndex : ∀ p, Listed (Cosets (inc p))
  commute : ∀ p q (h : S.le p q) x,
    (E.map h).send ((inc p).send x) = (inc q).send ((D.map h).send x)

def Agrees (u : Upgrade D E) (c : Codes D) (d : Codes E) :=
  ∀ p x, (regular (d p)).send ((u.inc p).send x) = (regular (c p)).send x

theorem extend_diagram (u : Upgrade D E) (c : Codes D) :
    ∃ d : Codes E, Agrees u c d :=
  Classical.skolem.mp (fun p => extend_finite (u.inc p) (u.mono p) (u.finiteIndex p) (c p))

variable {u : Upgrade D E} {c : Codes D} {d : Codes E}

theorem old_panel (h : Agrees u c d) (p : P) (x : (D.obj p).carrier) :
    ((copies d).embed p).send ((u.inc p).send x) = ((copies c).embed p).send x := by
  funext q
  change (regular (d q.val)).send ((E.map q.property).send ((u.inc p).send x)) = _
  rw [u.commute]
  exact h q.val _

theorem old_tuple (h : Agrees u c d) (a : Copies.Values D X) :
    (copies d).base (fun p x => (u.inc p).send (a p x)) = (copies c).base a := by
  funext x p
  exact h p (a p x)

theorem old_word (h : Agrees u c d) (p : P) (a : X → (D.obj p).carrier)
    (w : List (X × Bool)) :
    ((copies d).embed p).send ((E.obj p).word (fun x => (u.inc p).send (a x)) w) =
      ((copies c).embed p).send ((D.obj p).word a w) := by
  rw [← Hom.word,old_panel h]

/-- Conversely, preserving the old embedded maps forces both
    injectivity of each update and commutation on every arrow. -/
theorem necessary (c : Codes D) (d : Codes E) (j : ∀ p, Hom (D.obj p) (E.obj p))
    (old : ∀ p x, ((copies d).embed p).send ((j p).send x) =
      ((copies c).embed p).send x) :
    (∀ p, Faithful (j p)) ∧ ∀ p q (h : S.le p q) x,
      (E.map h).send ((j p).send x) = (j q).send ((D.map h).send x) := by
  constructor
  · intro p x y eq
    apply (copies c).injective p
    rw [← old,← old,eq]
  intro p q h x
  apply (copies d).injective q
  rw [← (copies d).natural,old,old,(copies c).natural]

theorem finite_iff (c : Codes D) (fin : ∀ p, Listed (E.obj p).carrier)
    (j : ∀ p, Hom (D.obj p) (E.obj p)) :
    (∃ d : Codes E, ∀ p x, ((copies d).embed p).send ((j p).send x) =
      ((copies c).embed p).send x) ↔
    (∀ p, Faithful (j p)) ∧ ∀ p q (h : S.le p q) x,
      (E.map h).send ((j p).send x) = (j q).send ((D.map h).send x) := by
  constructor
  · rintro ⟨d,h⟩
    exact necessary c d j h
  rintro ⟨mono,commute⟩
  let step : Upgrade D E := ⟨j,mono,fun p => listed_cosets (j p) (fin p),commute⟩
  obtain ⟨d,h⟩ := extend_diagram step c
  exact ⟨d,old_panel h⟩

/-! Changing the code is conjugation by a prefix replacement. -/

def relabel (a b : Code A) : Map where
  run := fun x => put (b.path (a.parse x).1) (a.parse x).2
  undo := fun x => put (a.path (b.parse x).1) (b.parse x).2
  left := by intro x; simp only [b.read,a.write]
  right := by intro x; simp only [a.read,b.write]
  front := replacement a b.path
  back := replacement b a.path

theorem intertwine (a b : Code G.carrier) (g : G.carrier) :
    V.mul (relabel a b) ((regular a).send g) =
      V.mul ((regular b).send g) (relabel a b) := by
  apply ext
  intro x
  change (relabel a b).run (act a g x) = act b g ((relabel a b).run x)
  simp only [relabel,act,a.read,b.read]

def changeCode (a b : Codes D) : (product V P).carrier :=
  fun p => relabel (a p) (b p)

theorem simultaneous (a b : Codes D) (p : P) (x : (D.obj p).carrier) :
    let U := (panel S V).obj p
    let t := (restrict S V p).send (changeCode a b)
    U.mul t (((copies a).embed p).send x) =
      U.mul (((copies b).embed p).send x) t := by
  funext q
  exact intertwine (a q.val) (b q.val) _

/-- Any two extensions by regular actions are related by a single
    tuple whose restriction centralizes the entire previous image. -/
theorem relative_conjugacy {d' : Codes E} (h : Agrees u c d) (k : Agrees u c d') :
    ∃ t : (product V P).carrier, ∀ p,
      let U := (panel S V).obj p
      let r := (restrict S V p).send t
      (∀ y, U.mul r (((copies d).embed p).send y) =
        U.mul (((copies d').embed p).send y) r) ∧
      (∀ x, U.mul r (((copies c).embed p).send x) =
        U.mul (((copies c).embed p).send x) r) := by
  refine ⟨changeCode d d',fun p => ⟨simultaneous d d' p,?_⟩⟩
  intro x
  have eq := simultaneous d d' p ((u.inc p).send x)
  simpa only [old_panel h,old_panel k] using eq

/-! Arbitrarily many upgrades. No fixed bound on the sizes of the
    groups, and no advance choice of a limiting group, is needed. -/

variable {T : Nat → Diagram S} (step : ∀ n, Upgrade (T n) (T (n+1)))

noncomputable def tower (first : Codes (T 0)) : ∀ n, Codes (T n)
  | 0 => first
  | n+1 => Classical.choose (extend_diagram (step n) (tower first n))

theorem successive (first : Codes (T 0)) (n : Nat) :
    Agrees (step n) (tower step first n) (tower step first (n+1)) :=
  Classical.choose_spec (extend_diagram (step n) (tower step first n))

def carry (p : P) (n : Nat) (x : ((T n).obj p).carrier) :
    ∀ k : Nat, ((T (n+k)).obj p).carrier
  | 0 => x
  | k+1 => ((step (n+k)).inc p).send (carry p n x k)

theorem permanent (first : Codes (T 0)) (p : P) (n : Nat) (x : ((T n).obj p).carrier)
    (k : Nat) :
    ((copies (tower step first (n+k))).embed p).send (carry step p n x k) =
      ((copies (tower step first n)).embed p).send x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (old_panel (successive step first (n+k)) p _).trans ih

/-- To compare elements marked at different times it suffices to
    move the older element to the newer stage. No future extension
    can change the answer. -/
theorem compare_stages (first : Codes (T 0)) (p : P) (n k : Nat)
    (x : ((T n).obj p).carrier) (y : ((T (n+k)).obj p).carrier) :
    ((copies (tower step first n)).embed p).send x =
      ((copies (tower step first (n+k))).embed p).send y ↔
      carry step p n x k = y := by
  rw [← permanent step first p n x k]
  exact ⟨(copies _).injective p _ _,congrArg _⟩

/-! A diagram covered by such a sequence inherits a faithful copy,
    with the actions already fixed on every finite stage. -/

structure Exhaustion (D : Diagram S) where
  inc : ∀ n p, Hom ((T n).obj p) (D.obj p)
  inj : ∀ n p, Faithful (inc n p)
  next : ∀ n p x, (inc (n+1) p).send (((step n).inc p).send x) = (inc n p).send x
  natural : ∀ n p q (h : S.le p q) x,
    (D.map h).send ((inc n p).send x) = (inc n q).send (((T n).map h).send x)
  cover : ∀ p x, ∃ n y, (inc n p).send y = x

variable {step}
variable (L : Exhaustion step D) (first : Codes (T 0))

def Present (p : P) (x : (D.obj p).carrier) (y : V.carrier) :=
  ∃ n, ∀ k, n ≤ k → ∃ a, (L.inc k p).send a = x ∧
    (regular (tower step first k p)).send a = y

theorem persists (n : Nat) (p : P) (a : ((T n).obj p).carrier) :
    Present L first p ((L.inc n p).send a)
      ((regular (tower step first n p)).send a) := by
  refine ⟨n,?_⟩
  intro k le
  induction le with
  | refl => exact ⟨a,rfl,rfl⟩
  | @step k _ ih =>
    obtain ⟨b,hb,hc⟩ := ih
    exact ⟨((step k).inc p).send b,(L.next k p b).trans hb,
      (successive step first k p b).trans hc⟩

theorem common_stage {p : P} {x z : (D.obj p).carrier} {y w : V.carrier}
    (a : Present L first p x y) (b : Present L first p z w) :
    ∃ k u v, (L.inc k p).send u = x ∧ (regular (tower step first k p)).send u = y ∧
      (L.inc k p).send v = z ∧ (regular (tower step first k p)).send v = w := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  obtain ⟨u,ux,uy⟩ := hn (n+m) (by omega)
  obtain ⟨v,vz,vw⟩ := hm (n+m) (by omega)
  exact ⟨n+m,u,v,ux,uy,vz,vw⟩

theorem reflects {p : P} {x z : (D.obj p).carrier} {y w : V.carrier}
    (a : Present L first p x y) (b : Present L first p z w) : x = z ↔ y = w := by
  obtain ⟨k,u,v,rfl,rfl,rfl,rfl⟩ := common_stage L first a b
  exact ⟨fun e => congrArg _ (L.inj k p u v e),
    fun e => congrArg _ (faithful _ u v e)⟩

theorem limit_copy :
    ∃ C : Copies D V, ∀ n p x,
      (C.embed p).send ((L.inc n p).send x) =
        ((copies (tower step first n)).embed p).send x := by
  have every (p : P) (x : (D.obj p).carrier) : ∃ y, Present L first p x y := by
    obtain ⟨n,a,rfl⟩ := L.cover p x
    exact ⟨_,persists L first n p a⟩
  let f (p : P) (x : (D.obj p).carrier) := Classical.choose (every p x)
  have spec (p : P) (x : (D.obj p).carrier) : Present L first p x (f p x) :=
    Classical.choose_spec (every p x)
  have agree (n : Nat) (p : P) (a : ((T n).obj p).carrier) :
      f p ((L.inc n p).send a) = (regular (tower step first n p)).send a :=
    (reflects L first (spec p _) (persists L first n p a)).mp rfl
  have unit (p : P) : f p (D.obj p).e = V.e := by
    rw [← (L.inc 0 p).unit,agree,Hom.unit]
  have mul (p : P) (x y : (D.obj p).carrier) :
      f p ((D.obj p).mul x y) = V.mul (f p x) (f p y) := by
    obtain ⟨k,u,v,ux,_,vy,_⟩ := common_stage L first (spec p x) (spec p y)
    rw [← ux,← vy,← Hom.mul,agree,Hom.mul,agree,agree]
  let C : Copies D V :=
    ⟨fun p => ⟨f p,unit p,mul p⟩,fun p x y => (reflects L first (spec p x) (spec p y)).mpr⟩
  refine ⟨C,?_⟩
  intro n p x
  funext q
  change f q.val ((D.map q.property).send ((L.inc n p).send x)) = _
  rw [L.natural]
  exact agree n q.val _

end CosetRefinement
