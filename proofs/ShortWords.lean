prelude
import Init

/-!
Algebra for the one-setting length threshold in research/spaces/loop_panel.md.

A solution assigns elements of some group to letters. Short positive
equations force the identity along an undirected graph. For arbitrary
signed equations the compiler below checks the values of emitted rows
using one shared inverse-name assignment and fresh pairs local to each
word. Finally an explicit group of lamps witnesses a commutator of order
two. The input to the symbolic compiler is a finite list and only the
names in its output and the target are relevant. They may be numbered
in any injective order. No Python numbering convention is assumed.

The main conclusions are short_iff, search_correct, positive_short and
presented_reduction. The last one assumes a presented group with the
stated factorization property. The existence of a fixed presentation
with undecidable word problem and the physical realization are external.
-/
namespace ShortWords

structure Group (G : Type) where
  e : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul e a = a
  right : ∀ a, mul a e = a
  linv : ∀ a, mul (inv a) a = e
  rinv : ∀ a, mul a (inv a) = e

variable {G X : Type}

namespace Group
variable (H : Group G)

def Two (a : G) := a ≠ H.e ∧ H.mul a a = H.e

def eval : List G → G
  | [] => H.e
  | a :: rest => H.mul a (eval rest)

theorem inv_only {a b : G} (h : H.mul a b = H.e) : b = H.inv a := by
  calc
    b = H.mul (H.mul (H.inv a) a) b := by rw [H.linv,H.left]
    _ = H.inv a := by rw [H.assoc,h,H.right]

theorem inv_id : H.inv H.e = H.e := by
  simpa only [H.left] using H.rinv H.e

theorem inv_mul (x y : G) : H.inv (H.mul x y) = H.mul (H.inv y) (H.inv x) := by
  symm
  apply H.inv_only
  rw [← H.assoc,H.assoc x y,H.rinv,H.right,H.rinv]

theorem right_cancel {a b d : G} (eq : H.mul a d = H.mul b d) : a = b := by
  have p := congrArg (fun z => H.mul z (H.inv d)) eq
  simpa only [H.assoc,H.rinv,H.right] using p

theorem prefix_step {a b c d : G} (pair : H.mul c d = H.e)
    (triple : H.mul a (H.mul b d) = H.e) :
    c = H.mul a b ∧ d = H.inv (H.mul a b) := by
  rw [← H.assoc] at triple
  exact ⟨H.right_cancel (pair.trans triple.symm),H.inv_only triple⟩

end Group

def binary : Group Bool where
  e := false
  mul := xor
  inv := id
  assoc := Bool.xor_assoc
  left := Bool.false_xor
  right := Bool.xor_false
  linv := Bool.xor_self
  rinv := Bool.xor_self

/-- Reachability from a unary identity using either end of a pair. -/
inductive Forced (laws : List (List X)) : X → Prop
  | unary {x} : [x] ∈ laws → Forced laws x
  | forward {x y} : [x,y] ∈ laws → Forced laws x → Forced laws y
  | backward {x y} : [x,y] ∈ laws → Forced laws y → Forced laws x

def Satisfies (H : Group G) (v : X → G) (laws : List (List X)) :=
  ∀ w, w ∈ laws → H.eval (w.map v) = H.e

variable {laws : List (List X)} {z : X}

theorem forced_identity {H : Group G} {v : X → G}
    (sat : Satisfies H v laws) (forced : Forced laws z) : v z = H.e := by
  induction forced with
  | unary h => simpa only [List.map,Group.eval,H.right] using sat _ h
  | forward h _ ih => simpa only [List.map,Group.eval,H.right,ih,H.left] using sat _ h
  | backward h _ ih => simpa only [List.map,Group.eval,H.right,ih] using sat _ h

/-- Mark every unforced component true. Distinct components need not
    be assigned distinct elements. -/
theorem binary_solution (short : ∀ w, w ∈ laws → w.length ≤ 2)
    (safe : ¬ Forced laws z) :
    ∃ v : X → Bool, Satisfies binary v laws ∧ binary.Two (v z) := by
  let v := fun x => @decide (¬ Forced laws x) (Classical.propDecidable _)
  refine ⟨v,?_,?_⟩
  · intro w hw
    have len := short w hw
    match w with
    | [] => rfl
    | [x] =>
      have h := Forced.unary hw
      simp [v,h,binary,Group.eval]
    | [x,y] =>
      have h : Forced laws x ↔ Forced laws y := ⟨Forced.forward hw,Forced.backward hw⟩
      have e : v x = v y := by simp [v,h]
      simp [Group.eval,e,binary]
    | _::_::_::_ => simp at len
  · simp [Group.Two,v,safe,binary]

theorem short_iff (short : ∀ w, w ∈ laws → w.length ≤ 2) :
    (∃ (G : Type) (H : Group G) (v : X → G), Satisfies H v laws ∧ H.Two (v z)) ↔
      ¬ Forced laws z := by
  constructor
  · rintro ⟨_,_,_,sat,two⟩ forced
    exact two.1 (forced_identity sat forced)
  · exact fun safe => ⟨Bool,binary,binary_solution short safe⟩

/-- A finite reference decider. This enumerates Boolean assignments,
    whereas the Python implementation traverses the forced component. -/
def assignments [DecidableEq X] : List X → List (X → Bool)
  | [] => [fun _ => false]
  | x::l => (assignments l).bind fun v =>
      [false,true].map (fun b y => if y = x then b else v y)

theorem covers [DecidableEq X] (l : List X) (v : X → Bool) :
    ∃ u ∈ assignments l, ∀ y ∈ l, u y = v y := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [assignments]⟩
  | cons x l ih =>
    obtain ⟨u,hu,eq⟩ := ih
    have hx : v x ∈ [false,true] := by cases v x <;> simp
    rw [assignments]
    refine ⟨fun y => if y = x then v x else u y,
      List.mem_bind.mpr ⟨u,hu,List.mem_map.mpr ⟨v x,hx,rfl⟩⟩,?_⟩
    intro y hy
    by_cases e : y = x
    · simp [e]
    · simp only [if_neg e]
      exact eq y ((List.mem_cons.mp hy).resolve_left e)

def search [DecidableEq X] (l : List X) (laws : List (List X)) (z : X) :=
  (assignments l).any fun v => v z && laws.all (fun w => !(binary.eval (w.map v)))

theorem search_correct [DecidableEq X] {l : List X} (full : ∀ x, x ∈ l)
    (short : ∀ w, w ∈ laws → w.length ≤ 2) :
    search l laws z = true ↔
      ∃ (G : Type) (H : Group G) (v : X → G), Satisfies H v laws ∧ H.Two (v z) := by
  simp only [search,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨v,_,on,sat⟩
    refine ⟨Bool,binary,v,sat,?_⟩
    simp [on,Group.Two,binary]
  · intro yes
    obtain ⟨v,sat,two⟩ := binary_solution short ((short_iff short).mp yes)
    obtain ⟨u,mem,eq⟩ := covers l v
    have e := funext (fun y => eq y (full y))
    subst u
    refine ⟨v,mem,?_,sat⟩
    have h : v z ≠ false := two.1
    cases hz : v z with
    | false => exact False.elim (h hz)
    | true => rfl

/-! Positive triples. In an evaluated row the fresh letters have values
    c,d. The pair is used only at this step, except that c replaces the
    accumulated prefix. Separate occurrences may use different pairs. -/

def emit (a : G) : List G → List (G × G) → List (List G)
  | b::l, (c,d)::xs => [c,d] :: [a,b,d] :: emit c l xs
  | l, _ => [a::l]

def prefixes (H : Group G) (a : G) : List G → List (G × G)
  | [] => []
  | b::l =>
    if l.length ≤ 1 then []
    else (H.mul a b,H.inv (H.mul a b)) :: prefixes H (H.mul a b) l

theorem prefix_count (H : Group G) (a : G) (l : List G) :
    (prefixes H a l).length = l.length - 2 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [prefixes]
    split <;> simp only [List.length_nil,List.length_cons,ih] <;> omega

theorem emit_short (a : G) (l : List G) (xs : List (G × G))
    (size : xs.length = l.length - 2) :
    (emit a l xs).length = 2*xs.length + 1 ∧ ∀ w ∈ emit a l xs, w.length ≤ 3 := by
  induction l generalizing a xs with
  | nil =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero size
    simp [emit,e]
  | cons b l ih =>
    cases xs with
    | nil =>
      simp only [List.length_cons,List.length_nil] at size
      have h : (a::b::l).length ≤ 3 := by simp only [List.length_cons]; omega
      simp [emit,h] <;> omega
    | cons x xs =>
      obtain ⟨c,d⟩ := x
      simp only [List.length_cons] at size
      obtain ⟨count,short⟩ := ih c xs (by omega)
      constructor
      · simp only [emit,List.length_cons,count]
        omega
      · intro w hw
        simp only [emit,List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · simp
        · simp
        · exact short _ hw

def AllId (H : Group G) (rows : List (List G)) :=
  ∀ w, w ∈ rows → H.eval w = H.e

theorem all_cons (H : Group G) (w : List G) (l : List (List G)) :
    AllId H (w::l) ↔ H.eval w = H.e ∧ AllId H l := by
  simp [AllId]

theorem emit_correct (H : Group G) (a : G) (l : List G) (xs : List (G × G))
    (size : xs.length = l.length - 2) :
    AllId H (emit a l xs) ↔ H.eval (a::l) = H.e ∧ xs = prefixes H a l := by
  induction l generalizing a xs with
  | nil =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero size
    simp [e,emit,prefixes,AllId]
  | cons b l ih =>
    cases xs with
    | nil =>
      simp only [List.length_cons,List.length_nil] at size
      have bound : l.length ≤ 1 := by omega
      simp [emit,prefixes,bound,AllId]
    | cons x xs =>
      obtain ⟨c,d⟩ := x
      simp only [List.length_cons] at size
      have bound : ¬ l.length ≤ 1 := by omega
      rw [emit,all_cons,all_cons,ih c xs (by omega),prefixes,if_neg bound]
      simp only [Group.eval,H.right,List.cons.injEq,Prod.mk.injEq,H.assoc]
      constructor
      · rintro ⟨p,q,r,s⟩
        obtain ⟨hc,hd⟩ := H.prefix_step p q
        subst c d
        exact ⟨by rw [← H.assoc]; exact r,⟨rfl,rfl⟩,s⟩
      · rintro ⟨r,⟨rfl,rfl⟩,s⟩
        exact ⟨H.rinv _,by rw [← H.assoc,H.rinv],by rw [H.assoc]; exact r,s⟩

def output (w : List G) (xs : List (G × G)) :=
  match w with
  | [] => []
  | a::l => emit a l xs

theorem output_short (w : List G) (xs : List (G × G))
    (size : xs.length = w.length - 3) : ∀ r ∈ output w xs, r.length ≤ 3 := by
  cases w with
  | nil => simp [output]
  | cons a l =>
    simp only [List.length_cons] at size
    exact (emit_short a l xs (by omega)).2

theorem output_iff (H : Group G) (w : List G) :
    (∃ xs : List (G × G), xs.length = w.length - 3 ∧ AllId H (output w xs)) ↔
      H.eval w = H.e := by
  cases w with
  | nil => simp [Group.eval,output,AllId]
  | cons a l =>
    constructor
    · rintro ⟨xs,size,h⟩
      simp only [List.length_cons] at size
      exact ((emit_correct H a l xs (by omega)).mp h).1
    · intro h
      have size := prefix_count H a l
      refine ⟨prefixes H a l, ?_, (emit_correct H a l _ size).mpr ⟨h,rfl⟩⟩
      rw [List.length_cons,size]
      omega

abbrev Signed (X : Type) := X × Bool

/-- True selects the fresh inverse name. -/
def read (v neg : X → G) (letter : Signed X) :=
  if letter.2 then neg letter.1 else v letter.1

def SignedLaws (H : Group G) (v : X → G) (words : List (List (Signed X))) :=
  ∀ w ∈ words, H.eval (w.map (read v (H.inv ∘ v))) = H.e

def Triples (H : Group G) (v : X → G) (words : List (List (Signed X))) :=
  ∃ neg : X → G, (∀ x, H.mul (v x) (neg x) = H.e) ∧
    ∀ w ∈ words, ∃ xs : List (G × G), xs.length = w.length - 3 ∧
      AllId H (output (w.map (read v neg)) xs)

/-- The original assignment is fixed, so any order constraint on a
    distinguished original letter is preserved in both directions. -/
theorem triples_iff (H : Group G) (v : X → G) (words : List (List (Signed X))) :
    Triples H v words ↔ SignedLaws H v words := by
  constructor
  · rintro ⟨neg,pairs,rows⟩
    have e : neg = H.inv ∘ v := funext (fun x => H.inv_only (pairs x))
    subst neg
    intro w hw
    apply (output_iff H _).mp
    simpa only [List.length_map] using rows w hw
  · intro sat
    refine ⟨H.inv ∘ v,fun x => H.rinv _,?_⟩
    intro w hw
    simpa only [List.length_map] using (output_iff H _).mpr (sat w hw)

/-! Use all Boolean functions on G. The particular witness has two lit
    coordinates, and no finite-support or finiteness hypothesis is needed. -/
abbrev Lamp (G : Type) := (G → Bool) × G

namespace Group
variable (H : Group G)

def lampMul (a b : Lamp G) : Lamp G :=
  (fun i => xor (a.1 i) (b.1 (H.mul (H.inv a.2) i)),H.mul a.2 b.2)

def lampInv (a : Lamp G) : Lamp G :=
  (fun i => a.1 (H.mul a.2 i),H.inv a.2)

theorem inv_inv (x : G) : H.inv (H.inv x) = x :=
  (H.inv_only (H.linv x)).symm

def lamps : Group (Lamp G) where
  e := (fun _ => false,H.e)
  mul := H.lampMul
  inv := H.lampInv
  assoc := by
    intro a b c
    apply Prod.ext
    · funext i
      simp only [lampMul,H.inv_mul,H.assoc,Bool.xor_assoc]
    · exact H.assoc _ _ _
  left := by
    intro a
    apply Prod.ext
    · funext i
      simp [lampMul,H.inv_id,H.left]
    · exact H.left _
  right := by
    intro a
    apply Prod.ext
    · funext i
      simp [lampMul]
    · exact H.right _
  linv := by
    intro a
    apply Prod.ext
    · funext i
      simp [lampMul,lampInv,H.inv_inv]
    · exact H.linv _
  rinv := by
    intro a
    apply Prod.ext
    · funext i
      simp [lampMul,lampInv,← H.assoc,H.rinv,H.left]
    · exact H.rinv _

def embed (x : G) : Lamp G := (fun _ => false,x)

theorem embed_mul (a b : G) :
    H.lamps.mul (embed a) (embed b) = embed (H.mul a b) := rfl

theorem embed_inv (a : G) :
    H.lamps.inv (embed a) = embed (H.inv a) := rfl

theorem embed_word (l : List G) :
    H.lamps.eval (l.map embed) = embed (H.eval l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,eval,ih,embed_mul,eval]

def comm (u t : G) : G :=
  H.mul (H.mul (H.mul u t) (H.inv u)) (H.inv t)

theorem trivial_comm (t : G) : H.comm H.e t = H.e := by
  rw [comm,H.left,H.inv_id,H.right,H.rinv]

def switch (p : G → Bool) : Lamp G := (p,H.e)

theorem toggles (p : G → Bool) (x : G) :
    H.lamps.comm (embed x) (H.switch p) =
      (fun i => xor (p (H.mul (H.inv x) i)) (p i),H.e) := by
  apply Prod.ext
  · funext i
    simp [comm,embed,switch,lamps,lampMul,lampInv,H.left,H.right,H.rinv,H.inv_id]
  · simp [comm,embed,switch,lamps,lampMul,lampInv,H.left,H.right,H.rinv,H.inv_id]

theorem toggle_square (p : G → Bool) :
    H.lamps.mul (H.switch p) (H.switch p) = H.lamps.e := by
  apply Prod.ext
  · funext i
    simp [switch,lamps,lampMul,H.inv_id,H.left]
  · exact H.left _

theorem comm_two_iff (x : G) :
    (∃ t : Lamp G, H.lamps.Two (H.lamps.comm (embed x) t)) ↔ x ≠ H.e := by
  constructor
  · rintro ⟨t,two⟩ rfl
    exact two.1 (H.lamps.trivial_comm t)
  · intro ne
    let _ := Classical.typeDecidableEq G
    let p := fun i => decide (i = H.e)
    refine ⟨H.switch p, ?_⟩
    rw [H.toggles]
    constructor
    · intro eq
      have h := congrArg (fun a : Lamp G => a.1 x) eq
      simp [p,H.linv,ne,lamps] at h
    · exact H.toggle_square _

end Group

/-! The signed presentation reduction, with fresh toggle and target. -/

def run (H : Group G) (v : X → G) (w : List (Signed X)) :=
  H.eval (w.map (read v (H.inv ∘ v)))

def invert (w : List (Signed X)) : List (Signed X) :=
  w.reverse.map fun a => (a.1,!a.2)

theorem eval_append (H : Group G) (u v : List G) :
    H.eval (u++v) = H.mul (H.eval u) (H.eval v) := by
  induction u with
  | nil => simp [Group.eval,H.left]
  | cons a u ih => change H.mul a (H.eval (u++v)) = H.mul (H.mul a (H.eval u)) (H.eval v)
                   rw [ih,H.assoc]

theorem run_append (H : Group G) (v : X → G) (u w : List (Signed X)) :
    run H v (u++w) = H.mul (run H v u) (run H v w) := by
  simp only [run,List.map_append,eval_append]

theorem run_inverse (H : Group G) (v : X → G) (u : List (Signed X)) :
    run H v (invert u) = H.inv (run H v u) := by
  induction u with
  | nil => simp [invert,run,Group.eval,H.inv_id]
  | cons a u ih =>
    obtain ⟨x,sign⟩ := a
    have eq : invert ((x,sign)::u) = invert u ++ [(x,!sign)] := by
      simp [invert]
    rw [eq,run_append,ih]
    cases sign <;> simp [run,read,Group.eval,H.right,H.inv_mul,H.inv_inv]

theorem run_embedded (H : Group G) (v : X → G) (w : List (Signed X)) :
    run H.lamps (Group.embed ∘ v) w = Group.embed (run H v w) := by
  unfold run
  rw [← H.embed_word,List.map_map]
  apply congrArg H.lamps.eval
  apply congrArg (fun f => w.map f)
  funext a
  obtain ⟨x,s⟩ := a
  cases s <;> rfl

inductive Letter (X : Type) where
  | old (x : X)
  | toggle
  | target

open Letter

def liftWord (w : List (Signed X)) : List (Signed (Letter X)) :=
  w.map fun a => (old a.1,a.2)

def equation (u : List (Signed X)) : List (Signed (Letter X)) :=
  (target,true) :: (liftWord u ++ [(toggle,false)] ++ invert (liftWord u) ++ [(toggle,true)])

def reduction (laws : List (List (Signed X))) (u : List (Signed X)) :=
  equation u :: laws.map liftWord

theorem run_lift (H : Group G) (v : Letter X → G) (u : List (Signed X)) :
    run H v (liftWord u) = run H (v ∘ old) u := by
  unfold run liftWord
  rw [List.map_map]
  rfl

theorem equation_iff (H : Group G) (v : Letter X → G) (u : List (Signed X)) :
    run H v (equation u) = H.e ↔
      v target = H.comm (run H (v ∘ old) u) (v toggle) := by
  unfold equation
  have cons (w : List (Signed (Letter X))) :
      run H v ((target,true)::w) = H.mul (H.inv (v target)) (run H v w) := rfl
  rw [cons,run_append,run_append,run_append,run_inverse,run_lift]
  have right : run H v [(toggle,true)] = H.inv (v toggle) := H.right _
  have left : run H v [(toggle,false)] = v toggle := H.right _
  rw [right,left,← Group.comm]
  constructor
  · intro h
    exact (H.inv_inv _).symm.trans (H.inv_only h).symm
  · intro h
    rw [← h,H.linv]

theorem reduced_laws (H : Group G) (v : Letter X → G)
    (laws : List (List (Signed X))) (u : List (Signed X)) :
    SignedLaws H v (reduction laws u) ↔
      v target = H.comm (run H (v ∘ old) u) (v toggle) ∧ SignedLaws H (v ∘ old) laws := by
  change (∀ w ∈ reduction laws u, run H v w = H.e) ↔ _
  constructor
  · intro sat
    refine ⟨(equation_iff H v u).mp (sat _ (by simp [reduction])),?_⟩
    intro w hw
    change run H (v ∘ old) w = H.e
    rw [← run_lift]
    exact sat _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  · rintro ⟨eq,sat⟩ w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (equation_iff H v u).mpr eq
    · obtain ⟨w,h,rfl⟩ := List.mem_map.mp hw
      rw [run_lift]
      exact sat _ h

def expand (v : X → G) (t z : G) : Letter X → G
  | old x => v x
  | toggle => t
  | target => z

/-- The algebraic reduction. The left side asks whether the compiled
    positive equations admit a model with the target of order exactly
    two. The right side asks whether the input word can be nonidentity
    in a model of the input relations. Both groups are existential. -/
theorem reduction_iff (laws : List (List (Signed X))) (u : List (Signed X)) :
    (∃ (G : Type) (H : Group G) (v : Letter X → G),
        Triples H v (reduction laws u) ∧ H.Two (v target)) ↔
    (∃ (G : Type) (H : Group G) (v : X → G), SignedLaws H v laws ∧ run H v u ≠ H.e) := by
  constructor
  · rintro ⟨G,H,v,ok,two⟩
    obtain ⟨eq,sat⟩ := (reduced_laws H v laws u).mp ((triples_iff _ _ _).mp ok)
    refine ⟨G,H,v ∘ old,sat,?_⟩
    intro trivial
    rw [trivial,H.trivial_comm] at eq
    exact two.1 eq
  · rintro ⟨G,H,v,sat,ne⟩
    obtain ⟨t,two⟩ := (H.comm_two_iff _).mpr ne
    let z := H.lamps.comm (Group.embed (run H v u)) t
    let ext := expand (Group.embed ∘ v) t z
    refine ⟨Lamp G,H.lamps,ext,?_,two⟩
    rw [triples_iff,reduced_laws]
    constructor
    · change z = H.lamps.comm (run H.lamps (Group.embed ∘ v) u) t
      rw [run_embedded]
    · intro w hw
      change run H.lamps (Group.embed ∘ v) w = H.lamps.e
      have e : run H v w = H.e := sat _ hw
      rw [run_embedded,e]
      rfl


/-! The symbolic compiler. The pair at prefix i is indexed by its input
    word and i. Repeated copies of an identical equation may share those
    names, since every successful extension has the same prefix values. -/

inductive Name (X : Type) where
  | base (a : Signed X)
  | fresh (w : List (Signed X)) (i : Nat) (inverse : Bool)

open Name

def slots (w : List (Signed X)) : List (Name X × Name X) :=
  (List.range (w.length - 3)).map fun i => (fresh w i false,fresh w i true)

def positive (alphabet : List X) (words : List (List (Signed X))) :=
  (alphabet.map fun x => [base (x,false),base (x,true)]) ++
    words.bind (fun w => output (w.map base) (slots w))

theorem positive_short (alphabet : List X) (words : List (List (Signed X))) :
    ∀ r ∈ positive alphabet words, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp
  · obtain ⟨w,_,h⟩ := List.mem_bind.mp h
    exact output_short _ _ (by simp [slots]) r h

def both (v : X → G) (p : X × X) := (v p.1,v p.2)

theorem emit_map (v : X → G) (a : X) (l : List X) (xs : List (X × X)) :
    (emit a l xs).map (List.map v) =
      emit (v a) (l.map v) (xs.map (both v)) := by
  induction l generalizing a xs with
  | nil => simp [emit]
  | cons b l ih =>
    cases xs with
    | nil => simp [emit]
    | cons p xs =>
      obtain ⟨c,d⟩ := p
      simp [emit,both,ih]

def originals (v : Name X → G) (x : X) := v (base (x,false))
def inverses (v : Name X → G) (x : X) := v (base (x,true))

theorem output_map (v : Name X → G) (w : List (Signed X)) :
    (output (w.map base) (slots w)).map (List.map v) =
      output (w.map (read (originals v) (inverses v))) ((slots w).map (both v)) := by
  have e : (w.map base).map v = w.map (read (originals v) (inverses v)) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨x,s⟩ _
    cases s <;> rfl
  rw [← e]
  cases w with
  | nil => rfl
  | cons a l => exact emit_map v _ _ _

theorem positive_sat (H : Group G) (v : Name X → G)
    {alphabet : List X} (full : ∀ x, x ∈ alphabet) (words : List (List (Signed X))) :
    Satisfies H v (positive alphabet words) ↔
      (∀ x, H.mul (originals v x) (inverses v x) = H.e) ∧
      ∀ w ∈ words, AllId H (output (w.map (read (originals v) (inverses v)))
          ((slots w).map (both v))) := by
  constructor
  · intro sat
    constructor
    · intro x
      have h := sat [base (x,false),base (x,true)]
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,full x,rfl⟩)))
      simpa only [Group.eval,List.map,H.right,originals,inverses] using h
    · intro w hw
      rw [← output_map]
      intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact sat u (List.mem_append.mpr (Or.inr (List.mem_bind.mpr ⟨w,hw,hu⟩)))
  · rintro ⟨pairs,rows⟩ r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      simpa only [Group.eval,List.map,H.right,originals,inverses] using pairs x
    · obtain ⟨w,hw,hu⟩ := List.mem_bind.mp h
      have good := rows w hw
      rw [← output_map] at good
      exact good _ (List.mem_map.mpr ⟨r,hu,rfl⟩)

def assign (v neg : X → G) (pairs : List (Signed X) → List (G × G)) (d : G) :
    Name X → G
  | base (x,false) => v x
  | base (x,true) => neg x
  | fresh w i false => ((pairs w).getD i (d,d)).1
  | fresh w i true => ((pairs w).getD i (d,d)).2

theorem assign_values (v neg : X → G) (pairs : List (Signed X) → List (G × G))
    (d : G) (w : List (Signed X)) (len : (pairs w).length = w.length - 3) :
    (slots w).map (both (assign v neg pairs d)) = pairs w := by
  apply List.ext_getElem
  · simp [slots,len]
  · intro i hi hj
    unfold slots
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    change ((pairs w).getD i (d,d)) = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rfl

theorem compiler_iff (H : Group G) (v : X → G)
    {alphabet : List X} (full : ∀ x, x ∈ alphabet) (words : List (List (Signed X))) :
    (∃ a : Name X → G, originals a = v ∧ Satisfies H a (positive alphabet words)) ↔
      SignedLaws H v words := by
  rw [← triples_iff]
  constructor
  · rintro ⟨a,rfl,sat⟩
    obtain ⟨p,rows⟩ := (positive_sat H a full words).mp sat
    exact ⟨inverses a,p,fun w hw => ⟨_,by simp [slots],rows w hw⟩⟩
  · rintro ⟨neg,p,rows⟩
    have pick (w : List (Signed X)) :
        ∃ xs : List (G × G), w ∈ words → xs.length = w.length - 3 ∧
          AllId H (output (w.map (read v neg)) xs) := by
      by_cases h : w ∈ words
      · obtain ⟨xs,len,ok⟩ := rows w h
        exact ⟨xs,fun _ => ⟨len,ok⟩⟩
      · exact ⟨[],fun hw => False.elim (h hw)⟩
    obtain ⟨pairs,hp⟩ := Classical.skolem.mp pick
    refine ⟨assign v neg pairs H.e,rfl,(positive_sat _ _ full _).mpr ⟨p,?_⟩⟩
    intro w hw
    rw [assign_values _ _ _ _ _ (hp w hw).1]
    exact (hp w hw).2

def alphabetOf (l : List X) : List (Letter X) := toggle :: target :: l.map old

theorem full_alphabet {l : List X} (full : ∀ x, x ∈ l) :
    ∀ a, a ∈ alphabetOf l := by
  intro a
  cases a with
  | toggle | target => simp [alphabetOf]
  | old x =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,full x,rfl⟩))

/-- The left side uses one symbolic list of positive words with shared
    variables and a single target variable. Each row has length at most
    three by positive_short. The input word may use formal inverses. -/
theorem positive_reduction {l : List X} (full : ∀ x, x ∈ l)
    (laws : List (List (Signed X))) (u : List (Signed X)) :
    (∃ (G : Type) (H : Group G) (a : Name (Letter X) → G),
        Satisfies H a (positive (alphabetOf l) (reduction laws u)) ∧
        H.Two (a (base (target,false)))) ↔
    (∃ (G : Type) (H : Group G) (v : X → G), SignedLaws H v laws ∧ run H v u ≠ H.e) := by
  rw [← reduction_iff]
  constructor
  · rintro ⟨G,H,a,sat,two⟩
    refine ⟨G,H,originals a,(triples_iff _ _ _).mpr ?_,two⟩
    exact (compiler_iff _ _ (full_alphabet full) _).mp ⟨a,rfl,sat⟩
  · rintro ⟨G,H,v,sat,two⟩
    obtain ⟨a,rfl,ok⟩ := (compiler_iff H v (full_alphabet full) _).mpr ((triples_iff _ _ _).mp sat)
    exact ⟨G,H,a,ok,two⟩


/-- The part of the presentation universal property used below.
    Existence of such a group for given relations is external. -/
structure Presented (H : Group G) (v : X → G) (laws : List (List (Signed X))) : Prop where
  relations : SignedLaws H v laws
  factors : ∀ (K : Type) (J : Group K) (a : X → K), SignedLaws J a laws →
    ∃ f : G → K, f H.e = J.e ∧ (∀ x y, f (H.mul x y) = J.mul (f x) (f y)) ∧
      ∀ x, f (v x) = a x

theorem run_hom {K : Type} {H : Group G} {J : Group K}
    {v : X → G} {a : X → K} {f : G → K} (e : f H.e = J.e)
    (mul : ∀ x y, f (H.mul x y) = J.mul (f x) (f y))
    (letters : ∀ x, f (v x) = a x) (u : List (Signed X)) :
    f (run H v u) = run J a u := by
  have inv (x : G) : f (H.inv x) = J.inv (f x) := by
    apply J.inv_only
    rw [← mul,H.rinv,e]
  induction u with
  | nil => exact e
  | cons s u ih =>
    obtain ⟨x,sign⟩ := s
    unfold run at ih ⊢
    cases sign <;> simp [read,Group.eval,mul,inv,letters,ih]

/-- In any presented group as specified above the input word is
    nontrivial exactly when the compiled instance admits a solution.
    No decision procedure for the initial word problem is invoked. -/
theorem presented_reduction {l : List X} (full : ∀ x, x ∈ l)
    {H : Group G} {v : X → G} {laws : List (List (Signed X))}
    (presentation : Presented H v laws) (u : List (Signed X)) :
    (∃ (K : Type) (J : Group K) (a : Name (Letter X) → K),
        Satisfies J a (positive (alphabetOf l) (reduction laws u)) ∧
        J.Two (a (base (target,false)))) ↔ run H v u ≠ H.e := by
  rw [positive_reduction full]
  constructor
  · rintro ⟨K,J,a,sat,ne⟩ eq
    obtain ⟨f,e,mul,letters⟩ := presentation.factors K J a sat
    apply ne
    rw [← run_hom e mul letters,eq,e]
  · exact fun ne => ⟨G,H,v,presentation.relations,ne⟩

end ShortWords
