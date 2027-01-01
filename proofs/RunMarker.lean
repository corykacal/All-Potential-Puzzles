prelude
import Init

/-!
Run markers on binary Cantor space. Each layer is a finite table of
disjoint pairs of prefixes, exchanging the two cylinders and leaving
the complement fixed. Actions are written on the right, so a run T
carries a marker m to T⁻¹ m T. The last test uses m' g m' g, where
both the transported marker m' and the guard g are involutions.

Everything below acts on infinite streams. No group presentation or
geometric realization is assumed or derived.
-/

namespace RunMarker

abbrev Stream := Nat → Bool
abbrev Word := List Bool

def push (b : Bool) (x : Stream) : Stream
  | 0 => b
  | n+1 => x n

def put : Word → Stream → Stream
  | [], x => x
  | b::w, x => push b (put w x)

theorem push_eq {a b : Bool} {x y : Stream} (h : push a x = push b y) : a = b ∧ x = y :=
  ⟨congrFun h 0, funext fun n => congrFun h (n+1)⟩

theorem cancel {x y : Stream} (w : Word) (h : put w x = put w y) : x = y := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ih (push_eq h).2

theorem append (u v : Word) (x : Stream) : put (u ++ v) x = put u (put v x) := by
  induction u with
  | nil => rfl
  | cons b u ih => exact congrArg (push b) ih

def strip : Word → Stream → Option Stream
  | [], x => some x
  | b::w, x => if x 0 = b then strip w (fun n => x (n+1)) else none

theorem strip_iff (w : Word) (x t : Stream) : strip w x = some t ↔ x = put w t := by
  induction w generalizing x with
  | nil => simp [strip,put]
  | cons b w ih =>
    constructor
    · intro h
      rw [strip] at h
      split at h
      · rename_i first
        have tail := (ih _).mp h
        funext n
        cases n with
        | zero => exact first
        | succ n => exact congrFun tail n
      contradiction
    intro h
    subst x
    rw [strip,if_pos (by rfl)]
    exact (ih _).mpr rfl

variable {I : Type}

structure Layer (I : Type) where
  label : I → Bool → Word
  apart : ∀ i j b c x y, put (label i b) x = put (label j c) y → i = j ∧ b = c

namespace Layer

variable (L : Layer I)

def slots : List I → List (I × Bool)
  | [] => []
  | i::is => (i,false)::(i,true)::slots is

theorem listed (is : List I) (i : I) (b : Bool) :
    (i,b) ∈ slots is ↔ i ∈ is := by
  induction is with
  | nil => simp [slots]
  | cons j is ih => cases b <;> simp [slots,ih]

def search : List (I × Bool) → Stream → Option ((I × Bool) × Stream)
  | [], _ => none
  | (i,b)::js, x => match strip (L.label i b) x with
    | some t => some ((i,b),t)
    | none => search js x

theorem found (js : List (I × Bool)) (x : Stream) (i : I) (b : Bool) (t : Stream) :
    L.search js x = some ((i,b),t) ↔ (i,b) ∈ js ∧ x = put (L.label i b) t := by
  induction js with
  | nil => simp [search]
  | cons j js ih =>
    obtain ⟨j,c⟩ := j
    rw [search]
    cases matchHead : strip (L.label j c) x with
    | none =>
      change L.search js x = _ ↔ _
      rw [ih,List.mem_cons]
      constructor
      · exact fun h => ⟨.inr h.1,h.2⟩
      rintro ⟨eq | mem,atX⟩
      · cases eq
        rw [(strip_iff _ _ _).mpr atX] at matchHead
        contradiction
      exact ⟨mem,atX⟩
    | some u =>
      have head := (strip_iff _ _ _).mp matchHead
      constructor
      · intro eq
        cases eq
        exact ⟨by simp,head⟩
      rintro ⟨_,atX⟩
      obtain ⟨rfl,rfl⟩ := L.apart _ _ _ _ _ _ (head.symm.trans atX)
      have eq := cancel _ (head.symm.trans atX)
      cases eq
      rfl

def swap (is : List I) (x : Stream) : Stream :=
  match L.search (slots is) x with
  | none => x
  | some ((i,b),t) => put (L.label i (!b)) t

theorem inside {is : List I} {i : I} (mem : i ∈ is) (b : Bool) (t : Stream) :
    L.swap is (put (L.label i b) t) = put (L.label i (!b)) t := by
  rw [swap, (L.found _ _ i b t).mpr ⟨(listed _ _ _).mpr mem,rfl⟩]

theorem moved {is : List I} {x : Stream} (ne : L.swap is x ≠ x) :
    ∃ i ∈ is, ∃ b t, x = put (L.label i b) t := by
  unfold swap at ne
  cases h : L.search (slots is) x with
  | none => rw [h] at ne; exact (ne rfl).elim
  | some p =>
    obtain ⟨⟨i,b⟩,t⟩ := p
    obtain ⟨mem,eq⟩ := (L.found _ _ _ _ _).mp h
    exact ⟨i,(listed _ _ _).mp mem,b,t,eq⟩

theorem twice (is : List I) (x : Stream) : L.swap is (L.swap is x) = x := by
  by_cases h : L.swap is x = x
  · rw [h,h]
  obtain ⟨i,mem,b,t,rfl⟩ := L.moved h
  rw [L.inside mem,L.inside mem,Bool.not_not]

end Layer

variable {S A : Type}

structure Machine (S A : Type) where
  states : List S
  all : ∀ s, s ∈ states
  cells : Layer S
  next : S → A → S
  accept : S → Bool
  tag : S → A → Word
  fiber : ∀ i j a x y, next i a = next j a →
    put (tag i a) x = put (tag j a) y → i = j

namespace Machine

variable (M : Machine S A)

def active (s : S) := M.cells.label s false
def spare (s : S) := M.cells.label s true

def transfer (a : A) : Layer S where
  label := fun i b => if b then M.active (M.next i a) ++ M.tag i a else M.spare i
  apart := by
    intro i j b c x y h
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,append,active,spare] at h
    · exact ⟨(M.cells.apart _ _ _ _ _ _ h).1,rfl⟩
    · exact Bool.noConfusion (M.cells.apart _ _ _ _ _ _ h).2
    · exact Bool.noConfusion (M.cells.apart _ _ _ _ _ _ h).2
    have eq := (M.cells.apart _ _ _ _ _ _ h).1
    rw [eq] at h
    exact ⟨M.fiber i j a x y eq (cancel _ h),rfl⟩

def step (a : A) (x : Stream) :=
  (M.transfer a).swap M.states (M.cells.swap M.states x)

def undo (a : A) (x : Stream) :=
  M.cells.swap M.states ((M.transfer a).swap M.states x)

theorem step_on (s : S) (a : A) (t : Stream) :
    M.step a (put (M.active s) t) = put (M.active (M.next s a)) (put (M.tag s a) t) := by
  unfold step active
  rw [M.cells.inside (M.all s)]
  change (M.transfer a).swap M.states (put ((M.transfer a).label s false) t) = _
  rw [(M.transfer a).inside (M.all s),← append]
  rfl

def run : List A → Stream → Stream
  | [], x => x
  | a::as, x => run as (M.step a x)

def back : List A → Stream → Stream
  | [], x => x
  | a::as, x => M.undo a (back as x)

theorem back_run (as : List A) (x : Stream) : M.back as (M.run as x) = x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => rw [run,back,ih,undo,step,Layer.twice,Layer.twice]

theorem run_back (as : List A) (x : Stream) : M.run as (M.back as x) = x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => rw [run,back,step,undo,Layer.twice,Layer.twice,ih]

def finish (s : S) : List A → S
  | [] => s
  | a::as => finish (M.next s a) as

def history (s : S) : List A → Word
  | [] => []
  | a::as => history (M.next s a) as ++ M.tag s a

def destination (s : S) (as : List A) :=
  M.active (M.finish s as) ++ M.history s as

theorem run_on (s : S) (as : List A) (t : Stream) :
    M.run as (put (M.active s) t) = put (M.destination s as) t := by
  unfold destination
  induction as generalizing s t with
  | nil => simp [run,finish,history]
  | cons a as ih =>
    rw [run,step_on,ih,finish,history,← List.append_assoc,append _ (M.tag s a)]

end Machine

def children (w : Word) : Layer Unit where
  label := fun _ b => w ++ [b]
  apart := by
    intro i j b c x y eq
    rw [append,append] at eq
    exact ⟨Subsingleton.elim i j,(push_eq (cancel w eq)).1⟩

def marker (w : Word) := (children w).swap [()]

theorem flip (w : Word) (b : Bool) (t : Stream) :
    marker w (put w (push b t)) = put w (push (!b) t) := by
  have h := (children w).inside (is := [()]) (i := ()) (by simp) b t
  simp only [children,append,put] at h
  exact h

theorem marker_support {w : Word} {x : Stream} (h : marker w x ≠ x) :
    ∃ t, x = put w t := by
  obtain ⟨i,_,b,t,eq⟩ := (children w).moved h
  exact ⟨push b t, eq.trans (append w [b] t)⟩

/-- A prefix replacement on a whole cylinder transports its child
    exchange exactly, regardless of how the complement is permuted. -/
theorem carry_eq {f g : Stream → Stream} {u v : Word}
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (forward : ∀ t, f (put u t) = put v t) :
    (fun x => f (marker u (g x))) = marker v := by
  funext x
  by_cases inside : ∃ t, x = put v t
  · obtain ⟨t,rfl⟩ := inside
    have decompose : t = push (t 0) (fun n => t (n+1)) := by
      funext n
      cases n <;> rfl
    rw [decompose,← forward,gf,flip,forward,forward,flip]
  have fixed : marker u (g x) = g x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,eq⟩ := marker_support ne
    exact inside ⟨t,by rw [← forward,← eq,fg]⟩
  rw [fixed,fg]
  exact Eq.symm (Classical.byContradiction (fun ne => inside (marker_support ne)))

def Involution (m : Stream → Stream) := ∀ x, m (m x) = x

theorem disjoint {m g : Stream → Stream} (mm : Involution m) (gg : Involution g)
    (apart : ∀ x, m x ≠ x → g x = x) : Involution (fun x => g (m x)) := by
  intro x
  change g (m (g (m x))) = x
  by_cases fixed : m x = x
  · have keep : m (g x) = g x := by
      apply Classical.byContradiction
      intro ne
      have h := apart _ ne
      rw [gg] at h
      exact ne (by rw [← h,fixed])
    rw [fixed,keep,gg]
  have ne : m (m x) ≠ m x := by rw [mm]; exact Ne.symm fixed
  rw [apart _ ne,mm,apart _ fixed]

def transported (g m : Stream → Stream) (x : Stream) := g (m (g x))

theorem conjugate {m g : Stream → Stream} (mm : Involution m) (gg : Involution g) :
    Involution (transported g m) := by
  intro x
  unfold transported
  rw [gg,mm,gg]

namespace Machine

variable (M : Machine S A)

def carried (s : S) (as : List A) (x : Stream) :=
  M.run as (marker (M.active s) (M.back as x))

theorem carried_eq (s : S) (as : List A) :
    M.carried s as = marker (M.destination s as) :=
  carry_eq (M.back_run as) (M.run_back as) (M.run_on s as)

theorem carried_twice (s : S) (as : List A) : Involution (M.carried s as) := by
  intro x
  rw [carried_eq]
  exact (children _).twice _ _

theorem carried_flip (s : S) (as : List A) (b : Bool) (t : Stream) :
    M.carried s as (put (M.destination s as) (push b t)) =
      put (M.destination s as) (push (!b) t) := by
  rw [carried_eq,flip]

theorem carried_support {s : S} {as : List A} {x : Stream} (ne : M.carried s as x ≠ x) :
    ∃ t, x = put (M.destination s as) t := by
  rw [carried_eq] at ne
  exact marker_support ne

theorem carried_nontrivial (s : S) (as : List A) : ∃ x, M.carried s as x ≠ x := by
  let t : Stream := fun _ => false
  refine ⟨put (M.destination s as) (push false t),?_⟩
  rw [carried_flip]
  intro eq
  exact Bool.noConfusion (push_eq (cancel _ eq)).1

def guard := M.cells.swap (M.states.filter (fun i => !(M.accept i)))

theorem guard_twice : Involution M.guard := M.cells.twice _

theorem guard_accept {s : S} (accepted : M.accept s = true) (t : Stream) :
    M.guard (put (M.active s) t) = put (M.active s) t := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,mem,b,u,eq⟩ := M.cells.moved ne
  have test := (List.mem_filter.mp mem).2
  have same := (M.cells.apart _ _ _ _ _ _ eq).1
  rw [← same,accepted] at test
  contradiction

theorem guard_reject {s : S} (rejected : M.accept s = false) (t : Stream) :
    M.guard (put (M.active s) t) = put (M.spare s) t := by
  exact M.cells.inside (is := M.states.filter (fun i => !(M.accept i)))
    (List.mem_filter.mpr ⟨M.all s,by simp [rejected]⟩) false t

/-- In a rejecting state the guard moves the entire marker support into
    the spare cylinder, leaving the two conjugate supports disjoint. -/
theorem displaced {s : S} {as : List A} (rejected : M.accept (M.finish s as) = false)
    (x : Stream) (ne : M.carried s as x ≠ x) :
    transported M.guard (M.carried s as) x = x := by
  have eq : M.carried s as (M.guard x) = M.guard x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u,fromActive⟩ := M.carried_support ne
    obtain ⟨v,toActive⟩ := M.carried_support no
    rw [fromActive,destination,append,guard_reject _ rejected,append] at toActive
    exact Bool.noConfusion (M.cells.apart _ _ _ _ _ _ toActive).2
  rw [transported,eq,M.guard_twice]

/-- Read m' g m' g from left to right as a right action. -/
def test (s : S) (as : List A) (x : Stream) :=
  M.guard (M.carried s as (M.guard (M.carried s as x)))

/-- In the rejecting case the readout is the product of the same
    child exchange on the active and spare copies of the final history. -/
theorem two_copies {s : S} {as : List A} (no : M.accept (M.finish s as) = false) :
    M.test s as = fun x =>
      marker (M.spare (M.finish s as) ++ M.history s as) (marker (M.destination s as) x) := by
  have eq := carry_eq (f := M.guard) (g := M.guard)
    (u := M.destination s as) (v := M.spare (M.finish s as) ++ M.history s as)
    M.guard_twice M.guard_twice (fun t => by rw [destination,append,guard_reject _ no,append])
  funext x
  rw [test,carried_eq]
  exact congrFun eq _

theorem accepts {s : S} {as : List A} (yes : M.accept (M.finish s as) = true) :
    M.test s as = id := by
  funext x
  apply disjoint (M.carried_twice s as) M.guard_twice _ x
  intro y ne
  obtain ⟨t,rfl⟩ := M.carried_support ne
  rw [destination,append,guard_accept _ yes]

theorem rejects {s : S} {as : List A} (no : M.accept (M.finish s as) = false) :
    M.test s as ≠ id ∧ Involution (M.test s as) := by
  have mm := M.carried_twice s as
  constructor
  · obtain ⟨x,ne⟩ := M.carried_nontrivial s as
    have ne' : M.carried s as (M.carried s as x) ≠ M.carried s as x := by
      rw [mm]; exact Ne.symm ne
    have eq : M.test s as x = M.carried s as x := M.displaced no _ ne'
    intro one
    exact ne (eq.symm.trans (congrFun one x))
  exact disjoint (m := M.carried s as) (g := transported M.guard (M.carried s as))
    mm (conjugate mm M.guard_twice) (M.displaced no)

theorem recognizes (s : S) (as : List A) :
    (M.test s as = id ↔ M.accept (M.finish s as) = true) ∧ Involution (M.test s as) := by
  cases result : M.accept (M.finish s as) with
  | true => rw [M.accepts result]; exact ⟨iff_of_true rfl rfl,fun _ => rfl⟩
  | false =>
    obtain ⟨ne,inv⟩ := M.rejects result
    exact ⟨⟨fun h => (ne h).elim,fun h => Bool.noConfusion h⟩,inv⟩

end Machine

/-- One explicit prefix code for any enumeration, including enumerations
    with repeats. A state is coded by the position of its first occurrence. -/
def code [DecidableEq S] (s : S) : List S → Word
  | [] => []
  | i::is => if s = i then [false] else true :: code s is

theorem code_apart [DecidableEq S] (is : List S) {i j : S} (hi : i ∈ is) (hj : j ∈ is)
    (x y : Stream) (eq : put (code i is) x = put (code j is) y) : i = j := by
  induction is with
  | nil => contradiction
  | cons s is ih =>
    rw [code,code] at eq
    by_cases a : i = s
    · by_cases b : j = s
      · exact a.trans b.symm
      rw [if_pos a,if_neg b] at eq
      exact Bool.noConfusion (push_eq eq).1
    by_cases b : j = s
    · rw [if_neg a,if_pos b] at eq
      exact Bool.noConfusion (push_eq eq).1
    rw [if_neg a,if_neg b] at eq
    exact ih ((List.mem_cons.mp hi).resolve_left a)
      ((List.mem_cons.mp hj).resolve_left b) (push_eq eq).2

/-- The program needs just a finite state enumeration and decidable
    equality. This simple code makes all tags globally disjoint. -/
def compile [DecidableEq S] (states : List S) (all : ∀ i, i ∈ states)
    (next : S → A → S) (accept : S → Bool) : Machine S A where
  states := states
  all := all
  next := next
  accept := accept
  cells := {
    label := fun i b => b :: code i states
    apart := fun i j _ _ x y eq =>
      ⟨code_apart states (all i) (all j) x y (push_eq eq).2,(push_eq eq).1⟩ }
  tag := fun i _ => code i states
  fiber := fun i j _ x y _ => code_apart states (all i) (all j) x y

theorem compiler [DecidableEq S] (states : List S) (all : ∀ i, i ∈ states)
    (next : S → A → S) (accept : S → Bool) (s : S) (as : List A) :
    let test := (compile states all next accept).test s as
    (test = id ↔ accept (as.foldl next s) = true) ∧ Involution test := by
  let M := compile states all next accept
  have eq : M.finish s as = as.foldl next s := by
    induction as generalizing s with
    | nil => rfl
    | cons a _ ih => exact ih (next s a)
  have h := M.recognizes s as
  rw [eq] at h
  exact h

/-- Finite products of individual exchanges of incomparable binary
    prefixes. This is the prefix-transposition model for Thompson V. -/
inductive Generated : (Stream → Stream) → Prop
  | identity : Generated id
  | basic (L : Layer Unit) : Generated (L.swap [()])
  | product {f g : Stream → Stream} : Generated f → Generated g → Generated (fun x => g (f x))

namespace Layer

variable (L : Layer I)

def single (i : I) : Layer Unit where
  label := fun _ b => L.label i b
  apart := fun u v b c x y h => ⟨Subsingleton.elim u v,(L.apart i i b c x y h).2⟩

theorem outside {is : List I} {i : I} (absent : i ∉ is) (b : Bool) (t : Stream) :
    L.swap is (put (L.label i b) t) = put (L.label i b) t := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,mem,c,u,eq⟩ := L.moved ne
  exact absent ((L.apart _ _ _ _ _ _ eq).1.symm ▸ mem)

/-- Away from the added pair of cylinders, a table extension has no effect. -/
theorem away {i : I} {is : List I} {x : Stream}
    (off : ∀ b t, x ≠ put (L.label i b) t) : L.swap (i::is) x = L.swap is x := by
  by_cases h : L.swap is x = x
  · rw [h]
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,mem,b,t,eq⟩ := L.moved ne
    rcases List.mem_cons.mp mem with rfl | sub
    · exact off b t eq
    exact ne (by rw [eq,L.inside mem,← L.inside sub,← eq,h])
  obtain ⟨j,mem,b,t,rfl⟩ := L.moved h
  rw [L.inside (List.Mem.tail _ mem),L.inside mem]

theorem generated (is : List I) : Generated (L.swap is) := by
  induction is with
  | nil => exact .identity
  | cons i is ih =>
    by_cases mem : i ∈ is
    · have eq : L.swap (i::is) = L.swap is := by
        funext x
        by_cases on : ∃ b t, x = put (L.label i b) t
        · obtain ⟨b,t,rfl⟩ := on
          rw [L.inside (List.Mem.head _),L.inside mem]
        exact L.away (fun b t h => on ⟨b,t,h⟩)
      rw [eq]
      exact ih
    have eq : L.swap (i::is) = fun x => L.swap is ((L.single i).swap [()] x) := by
      funext x
      by_cases on : ∃ b t, x = put (L.label i b) t
      · obtain ⟨b,t,rfl⟩ := on
        rw [L.inside (List.Mem.head _)]
        have h := (L.single i).inside (is := [()]) (i := ()) (by simp) b t
        change (L.single i).swap [()] (put (L.label i b) t) = put (L.label i (!b)) t at h
        rw [h,L.outside mem]
      have fixed : (L.single i).swap [()] x = x := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨_,_,b,t,h⟩ := (L.single i).moved ne
        exact on ⟨b,t,h⟩
      rw [fixed]
      exact L.away (fun b t h => on ⟨b,t,h⟩)
    rw [eq]
    exact Generated.product (.basic (L.single i)) ih

end Layer

namespace Machine

variable (M : Machine S A)

theorem word_generated (as : List A) : Generated (M.run as) ∧ Generated (M.back as) := by
  induction as with
  | nil => exact ⟨.identity,.identity⟩
  | cons a as ih =>
    have first := M.cells.generated M.states
    have second := (M.transfer a).generated M.states
    have forward := Generated.product (Generated.product first second) ih.1
    have backward := Generated.product ih.2 (Generated.product second first)
    exact ⟨forward,backward⟩

theorem test_generated (s : S) (as : List A) : Generated (M.test s as) := by
  obtain ⟨fwd,bwd⟩ := M.word_generated as
  have carriedGen := Generated.product (Generated.product bwd (.basic (children (M.active s)))) fwd
  have guardGen : Generated M.guard := M.cells.generated _
  have half := Generated.product carriedGen guardGen
  have whole := Generated.product half half
  exact whole

end Machine

end RunMarker
