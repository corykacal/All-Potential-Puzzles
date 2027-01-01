prelude
import Init

/-!
Equality of bills on all named reduced odd words. Each deterministic
machine charges an integer increment per step and an integer terminal
fee. An initial charge can be carried in the terminal fee. Clearing
denominators handles finite rational tables.

Use the product of both states with the previous letter and parity.
A potential on reachable product states is necessary and sufficient.
If a list of length n covers these states, a mismatch has a witness
with at most n+1 letters, regardless of the alphabet size. For k distinct
letters that each admit a different predecessor the sharper bound is
n+3-2*k. The root counts toward n. A prefix tree also gives a sparse
suite with one trial per odd state and one per edge outside the tree.
Conversion of physical constraints into machines is a separate step.
-/

namespace ResidualTest

universe u v t
variable {A : Type u} {S : Type v} {T : Type t}

structure Machine (A : Type u) (S : Type v) where
  start : S
  next : S → A → S
  charge : S → A → Int
  terminal : S → Int

namespace Machine

def evaluate (M : Machine A S) (s : S) : List A → Int
  | [] => M.terminal s
  | a :: w => M.charge s a + evaluate M (M.next s a) w

def bill (M : Machine A S) (w : List A) := M.evaluate M.start w

end Machine

/-- The previous letter is absent at the start. Repeats are illegal. -/
def Legal (prev : Option A) : List A → Prop
  | [] => True
  | a :: w => prev ≠ some a ∧ Legal (some a) w

def Game (w : List A) := Legal none w ∧ w.length % 2 = 1

structure Cursor (A : Type u) (S : Type v) (T : Type t) where
  left : S
  right : T
  prev : Option A
  odd : Bool

variable (M : Machine A S) (N : Machine A T)

def start : Cursor A S T := ⟨M.start,N.start,none,false⟩

def step (q : Cursor A S T) (a : A) : Cursor A S T :=
  ⟨M.next q.left a,N.next q.right a,some a,!q.odd⟩

def gain (q : Cursor A S T) (a : A) := M.charge q.left a - N.charge q.right a

def finish (q : Cursor A S T) := M.terminal q.left - N.terminal q.right

def follow (q : Cursor A S T) : List A → Cursor A S T
  | [] => q
  | a :: w => follow (step M N q a) w

def delta (q : Cursor A S T) : List A → Int
  | [] => 0
  | a :: w => gain M N q a + delta (step M N q a) w

def diff := delta M N (start M N)

def History (q : Cursor A S T) (w : List A) :=
  Legal none w ∧ follow M N (start M N) w = q

def Reach (q : Cursor A S T) := ∃ w, History M N q w

def Agree := ∀ w, Game w → M.bill w = N.bill w

def Checks (n : Nat) := ∀ w, Game w → w.length ≤ n → M.bill w = N.bill w

theorem balance (q : Cursor A S T) (w : List A) :
    M.evaluate q.left w - N.evaluate q.right w =
      delta M N q w + finish M N (follow M N q w) := by
  induction w generalizing q with
  | nil => simp [Machine.evaluate, delta, finish, follow]
  | cons a w ih =>
    have h := ih (step M N q a)
    simp only [Machine.evaluate, delta, follow, gain, step] at *
    omega

theorem parity (q : Cursor A S T) (w : List A) :
    (follow M N q w).odd = true ↔ (w.length + (if q.odd then 1 else 0)) % 2 = 1 := by
  induction w generalizing q with
  | nil => cases odd : q.odd <;> simp [follow, odd]
  | cons a w ih =>
    rw [follow, ih]
    cases odd : q.odd <;> simp [step, odd] <;> omega

theorem follow_append (q : Cursor A S T) (u v : List A) :
    follow M N q (u ++ v) = follow M N (follow M N q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a _ ih => exact ih (step M N q a)

theorem delta_append (q : Cursor A S T) (u v : List A) :
    delta M N q (u ++ v) =
      delta M N q u + delta M N (follow M N q u) v := by
  induction u generalizing q with
  | nil => simp [delta, follow]
  | cons a u ih =>
    change gain M N q a + delta M N (step M N q a) (u ++ v) =
      (gain M N q a + delta M N (step M N q a) u) + delta M N (follow M N (step M N q a) u) v
    rw [ih, Int.add_assoc]

theorem legal_append (q : Cursor A S T) (u v : List A) :
    Legal q.prev (u ++ v) ↔ Legal q.prev u ∧ Legal (follow M N q u).prev v := by
  induction u generalizing q with
  | nil => simp [Legal, follow]
  | cons a u ih =>
    change (q.prev ≠ some a ∧ Legal (step M N q a).prev (u ++ v)) ↔
      (q.prev ≠ some a ∧ Legal (some a) u) ∧ Legal (follow M N (step M N q a) u).prev v
    rw [ih, ← and_assoc]
    rfl

theorem initial : History M N (start M N) [] := ⟨trivial,rfl⟩

namespace History

variable {M N} {q : Cursor A S T} {w : List A} {a : A}

theorem extend (h : History M N q w) {suffix : List A} (ok : Legal q.prev suffix) :
    History M N (follow M N q suffix) (w ++ suffix) := by
  have prior := h.2
  constructor
  · exact (legal_append M N (start M N) w suffix).mpr ⟨h.1,prior.symm ▸ ok⟩
  rw [follow_append, prior]

theorem append_one (h : History M N q w) (ok : q.prev ≠ some a) :
    History M N (step M N q a) (w ++ [a]) :=
  h.extend (suffix := [a]) ⟨ok,trivial⟩

theorem accepted (h : History M N q w) : Game w ↔ q.odd = true := by
  have eq := parity M N (start M N) w
  rw [h.2] at eq
  simp only [start, Bool.false_eq_true, if_false, Nat.add_zero] at eq
  exact (and_iff_right h.1).trans eq.symm

theorem sum (h : History M N q w) (suffix : List A) :
    diff M N (w ++ suffix) = diff M N w + delta M N q suffix := by
  unfold diff
  rw [delta_append, h.2]

theorem advance (h : History M N q w) (a : A) :
    diff M N (w ++ [a]) = diff M N w + gain M N q a := by
  rw [h.sum, delta, delta, Int.add_zero]

theorem correction (h : History M N q w) :
    M.bill w = N.bill w ↔ diff M N w + finish M N q = 0 := by
  have eq := balance M N (start M N) w
  rw [h.2] at eq
  change M.bill w - N.bill w = diff M N w + finish M N q at eq
  omega

/-- For the empty and singleton alphabets, a reachable even cursor
    without legal outgoing letters can only have an empty history. -/
theorem dead (h : History M N q w) (even : q.odd ≠ true)
    (noneLeft : ¬ ∃ a, q.prev ≠ some a) : w = [] := by
  have all : ∀ a, q.prev = some a :=
    fun a => Classical.byContradiction (fun ne => noneLeft ⟨a,ne⟩)
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil =>
      exact False.elim (even (h.accepted.mp ⟨h.1, by change 1 % 2 = 1; decide⟩))
    | cons b w =>
      have ne : some a ≠ some b := h.1.2.1
      exact False.elim (ne ((all a).symm.trans (all b)))

end History

section Comparison

variable {M N} {q : Cursor A S T} {u v : List A}

/-- An odd cursor accepts immediately. Otherwise a single letter
    completes both histories whenever they are distinct. -/
theorem common_suffix (h : History M N q u) (k : History M N q v) (ne : u ≠ v) :
    ∃ tail : List A, tail.length ≤ 1 ∧ Legal q.prev tail ∧
      (follow M N q tail).odd = true := by
  by_cases odd : q.odd = true
  · exact ⟨[], by simp, trivial, odd⟩
  by_cases outgoing : ∃ a, q.prev ≠ some a
  · obtain ⟨a, ok⟩ := outgoing
    exact ⟨[a], by simp, ⟨ok,trivial⟩, by simp [follow, step, odd]⟩
  exact False.elim (ne ((h.dead odd outgoing).trans (k.dead odd outgoing).symm))

theorem conflict (h : History M N q u) (k : History M N q v)
    (clash : diff M N u ≠ diff M N v) :
    ∃ tail, tail.length ≤ 1 ∧ Game (u ++ tail) ∧ Game (v ++ tail) ∧
      (M.bill (u ++ tail) ≠ N.bill (u ++ tail) ∨ M.bill (v ++ tail) ≠ N.bill (v ++ tail)) := by
  have ne : u ≠ v := fun eq => clash (congrArg (diff M N) eq)
  obtain ⟨tail, short, ok, odd⟩ := common_suffix h k ne
  have hu := h.extend ok
  have hv := k.extend ok
  refine ⟨tail,short,hu.accepted.mpr odd,hv.accepted.mpr odd,?_⟩
  by_cases eq : M.bill (u ++ tail) = N.bill (u ++ tail)
  · right
    intro other
    have first := hu.correction.mp eq
    have last := hv.correction.mp other
    rw [h.sum] at first
    rw [k.sum] at last
    omega
  exact Or.inl eq

end Comparison

/-- Conditions to check once per active cursor and per allowed letter.
    The active predicate can be membership in the visited state table. -/
structure Certificate (active : Cursor A S T → Prop) (pot : Cursor A S T → Int) : Prop where
  root : active (start M N)
  zero : pot (start M N) = 0
  closed : ∀ q a, active q → q.prev ≠ some a → active (step M N q a)
  update : ∀ q a, active q → q.prev ≠ some a →
    pot (step M N q a) = pot q + gain M N q a
  stop : ∀ q, active q → q.odd = true → pot q + finish M N q = 0

namespace Certificate

variable {M N} {active : Cursor A S T → Prop} {pot : Cursor A S T → Int}
variable (cert : Certificate M N active pot)

include cert in
theorem propagate (q : Cursor A S T) (w : List A) (on : active q)
    (ok : Legal q.prev w) :
    active (follow M N q w) ∧ pot (follow M N q w) = pot q + delta M N q w := by
  induction w generalizing q with
  | nil => exact ⟨on, by simp [follow,delta]⟩
  | cons a w ih =>
    obtain ⟨next,rest⟩ := ok
    obtain ⟨inside,eq⟩ := ih (step M N q a) (cert.closed q a on next) rest
    exact ⟨inside,by rw [follow, eq, cert.update q a on next, delta, Int.add_assoc]⟩

include cert in
theorem value {w : List A} {q : Cursor A S T} (h : History M N q w) :
    active q ∧ pot q = diff M N w := by
  have eq := cert.propagate (start M N) w cert.root h.1
  rw [h.2, cert.zero, Int.zero_add] at eq
  exact eq

include cert in
theorem sound : Agree M N := by
  intro w game
  have h : History M N (follow M N (start M N) w) w := ⟨game.1,rfl⟩
  obtain ⟨inside,eq⟩ := cert.value h
  apply h.correction.mpr
  rw [← eq]
  exact cert.stop _ inside (h.accepted.mp game)

end Certificate

/-- A bounded continuation test for each chosen history. -/
def Tested (w : List A) (k : Nat) :=
  ∀ tail : List A, tail.length ≤ k → Game (w ++ tail) → M.bill (w ++ tail) = N.bill (w ++ tail)

section Complete

variable {M N} {q : Cursor A S T} {u v : List A}

theorem matched (h : History M N q u) (k : History M N q v)
    (first : Tested M N u 1) (second : Tested M N v 1) :
    diff M N u = diff M N v := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨tail,len,gu,gv,left | right⟩ := conflict h k ne
  · exact left (first _ len gu)
  · exact right (second _ len gv)

theorem reach_next (h : Reach M N q) {a : A} (ok : q.prev ≠ some a) :
    Reach M N (step M N q a) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨_,hw.append_one ok⟩

theorem tested_next (h : Tested M N u 2) (a : A) : Tested M N (u ++ [a]) 1 := by
  intro tail len
  rw [List.append_assoc]
  exact h _ (by simp; omega)

theorem tested_now (h : Tested M N u 2) : Tested M N u 1 :=
  fun tail len => h tail (by omega)

/-- It suffices to test all legal endings of length at most two from one
    history per reachable cursor. The initial history need not be chosen. -/
theorem representatives
    (test : ∀ q, Reach M N q → ∃ w, History M N q w ∧ Tested M N w 2)
    (startTest : Tested M N [] 1) :
    ∃ pot, Certificate M N (Reach M N) pot := by
  have select : ∀ q, ∃ w, Reach M N q → History M N q w ∧ Tested M N w 2 := by
    intro q
    by_cases r : Reach M N q
    · obtain ⟨w,ok⟩ := test q r
      exact ⟨w,fun _ => ok⟩
    exact ⟨[],fun h => False.elim (r h)⟩
  let word := fun q => Classical.choose (select q)
  have info : ∀ q, Reach M N q → History M N q (word q) ∧ Tested M N (word q) 2 :=
    fun q => Classical.choose_spec (select q)
  have root : Reach M N (start M N) := ⟨[], initial M N⟩
  refine ⟨fun q => diff M N (word q),root,?_,?_,?_,?_⟩
  · obtain ⟨h,ok⟩ := info _ root
    exact matched h (initial M N) (tested_now ok) startTest
  · exact fun q a r next => reach_next r next
  · intro q a r next
    obtain ⟨h,ok⟩ := info q r
    obtain ⟨k,last⟩ := info _ (reach_next r next)
    exact (matched k (h.append_one next) (tested_now last) (tested_next ok a)).trans (h.advance a)
  intro q r odd
  obtain ⟨h,ok⟩ := info q r
  apply h.correction.mp
  have ending := ok [] (by simp)
  rw [List.append_nil] at ending
  exact ending (h.accepted.mpr odd)

end Complete

theorem criterion : Agree M N ↔ ∃ pot, Certificate M N (Reach M N) pot := by
  constructor
  · intro agree
    apply representatives
    · rintro q ⟨w,h⟩
      exact ⟨w,h,fun _ _ => agree _⟩
    · exact fun _ _ => agree _
  rintro ⟨_,cert⟩
  exact cert.sound

/-- Include both the initial and final cursor. -/
def trace (q : Cursor A S T) : List A → List (Cursor A S T)
  | [] => [q]
  | a :: w => q :: trace (step M N q a) w

theorem trace_length (q : Cursor A S T) (w : List A) :
    (trace M N q w).length = w.length + 1 := by
  induction w generalizing q with
  | nil => rfl
  | cons _ _ ih => simp only [trace, List.length_cons, ih]

theorem trace_reach (q : Cursor A S T) (w : List A) (r : Reach M N q)
    (ok : Legal q.prev w) : ∀ z ∈ trace M N q w, Reach M N z := by
  induction w generalizing q with
  | nil =>
    intro z mem
    have : z = q := by simpa [trace] using mem
    exact this.symm ▸ r
  | cons a w ih =>
    intro z mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ r
    exact ih _ (reach_next r ok.1) ok.2 z tail

theorem trace_suffix (q : Cursor A S T) (w : List A) (ok : Legal q.prev w)
    (z : Cursor A S T) (mem : z ∈ trace M N q w) :
    ∃ v, v.length ≤ w.length ∧ Legal z.prev v ∧ follow M N z v = follow M N q w := by
  induction w generalizing q with
  | nil =>
    have : z = q := by simpa [trace] using mem
    subst z
    exact ⟨[],Nat.le_refl _,ok,rfl⟩
  | cons a w ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst z; exact ⟨_,Nat.le_refl _,ok,rfl⟩
    obtain ⟨v,bound,h,last⟩ := ih _ ok.2 tail
    exact ⟨v,Nat.le_succ_of_le bound,h,last⟩

theorem simple (q : Cursor A S T) (w : List A) (ok : Legal q.prev w)
    (shortest : ∀ v, Legal q.prev v → follow M N q v = follow M N q w → w.length ≤ v.length) :
    (trace M N q w).Nodup := by
  induction w generalizing q with
  | nil => simp [trace]
  | cons a w ih =>
    rw [trace,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨v,bound,h,last⟩ := trace_suffix M N (step M N q a) w ok.2 q mem
      have bad := shortest v h last
      rw [List.length_cons] at bad
      omega
    apply ih _ ok.2
    intro v legal last
    have h := shortest (a :: v) ⟨ok.1,legal⟩ last
    exact Nat.le_of_succ_le_succ h

private theorem count {C : Type u} (xs ys : List C) (distinct : xs.Nodup)
    (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  letI : DecidableEq C := Classical.typeDecidableEq C
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have mem := covered a (List.Mem.head _)
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have short := ih (ys.erase a) rest (fun z hz =>
      (List.mem_erase_of_ne (fun (eq : z = a) => fresh (eq ▸ hz))).mpr
        (covered z (List.Mem.tail _ hz)))
    rw [List.length_erase_of_mem mem] at short
    have pos : 0 < ys.length := by
      cases ys with
      | nil => simp at mem
      | cons => simp
    rw [List.length_cons]
    omega

private theorem shortest (good : List A → Prop) (existsPath : ∃ w, good w) :
    ∃ w, good w ∧ ∀ v, good v → w.length ≤ v.length := by
  have aux : ∀ n, (∃ w, good w ∧ w.length ≤ n) →
      ∃ w, good w ∧ ∀ v, good v → w.length ≤ v.length := by
    intro n
    induction n with
    | zero =>
      rintro ⟨w,h,b⟩
      exact ⟨w,h,fun _ _ => Nat.le_trans b (Nat.zero_le _)⟩
    | succ n ih =>
      rintro ⟨w,h,b⟩
      by_cases shorter : ∃ v, good v ∧ v.length ≤ n
      · exact ih shorter
      refine ⟨w,h,?_⟩
      intro v k
      have no : ¬ v.length ≤ n := fun le => shorter ⟨v,k,le⟩
      omega
  obtain ⟨w,h⟩ := existsPath
  exact aux _ ⟨w,h,Nat.le_refl _⟩

def Covers (pool : List (Cursor A S T)) := ∀ q, Reach M N q → q ∈ pool

section Bound

variable {M N} {pool : List (Cursor A S T)}

theorem short_history (cover : Covers M N pool) (q : Cursor A S T) (r : Reach M N q) :
    ∃ w, History M N q w ∧ w.length < pool.length := by
  obtain ⟨w,h,minimal⟩ := shortest (History M N q) r
  have ok : Legal (start M N).prev w := h.1
  have seq := simple M N (start M N) w ok
    (fun v hv eq => minimal v ⟨hv,eq.trans h.2⟩)
  have inside := trace_reach M N (start M N) w ⟨[],initial M N⟩ ok
  have bound := count _ pool seq (fun z hz => cover z (inside z hz))
  rw [trace_length] at bound
  exact ⟨w,h,bound⟩

theorem bounded (cover : Covers M N pool) :
    Agree M N ↔ Checks M N (pool.length + 1) := by
  constructor
  · exact fun all w game _ => all w game
  intro tests
  apply (criterion M N).mpr
  apply representatives
  · intro q r
    obtain ⟨w,h,short⟩ := short_history cover q r
    refine ⟨w,h,?_⟩
    intro tail len game
    exact tests _ game (by rw [List.length_append]; omega)
  intro tail len game
  exact tests _ game (by rw [List.nil_append]; omega)

theorem counterexample (cover : Covers M N pool) (ne : ¬ Agree M N) :
    ∃ w, Game w ∧ w.length ≤ pool.length + 1 ∧ M.bill w ≠ N.bill w := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply (bounded cover).mpr
  intro w game len
  exact Classical.byContradiction (fun diff => no ⟨w,game,len,diff⟩)

end Bound

/-! Simultaneous comparison of the first steps sharpens the length
    bound. Even a partial list of distinct letters can be used. -/
section Sharpen

variable {M N} {pool : List (Cursor A S T)} {letters : List A}

private theorem plus_first (cover : Covers M N pool) (distinct : letters.Nodup)
    (rest : List (Cursor A S T)) (nd : rest.Nodup)
    (inside : ∀ z ∈ rest, Reach M N z)
    (fresh : ∀ a, step M N (start M N) a ∉ rest) :
    letters.length + rest.length ≤ pool.length := by
  let first := step M N (start M N)
  have one : ∀ a, Reach M N (first a) :=
    fun a => ⟨[a], (initial M N).append_one (by simp [start])⟩
  have inj : ∀ a b, first a = first b → a = b := by
    intro a b eq
    have same : some a = some b := congrArg Cursor.prev eq
    exact Option.some.inj same
  have unique : (letters.map first ++ rest).Nodup := by
    induction letters with
    | nil => exact nd
    | cons a xs ih =>
      obtain ⟨new,tail⟩ := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail⟩
      intro mem
      rcases List.mem_append.mp mem with before | after
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp before
        exact new (inj b a eq ▸ hb)
      exact fresh a after
  have all : ∀ z ∈ letters.map first ++ rest, z ∈ pool := by
    intro z mem
    apply cover
    rcases List.mem_append.mp mem with before | after
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp before
      exact one a
    exact inside z after
  simpa using count _ _ unique all

theorem depth (cover : Covers M N pool) (distinct : letters.Nodup)
    (q : Cursor A S T) (r : Reach M N q) :
    ∃ w, History M N q w ∧ w.length + letters.length ≤ pool.length := by
  let s := start M N
  have first : letters.length + 1 ≤ pool.length := by
    apply plus_first cover distinct [s] (by simp)
    · intro z mem
      have eq : z = s := by simpa using mem
      exact eq.symm ▸ (show Reach M N s from ⟨[],initial M N⟩)
    intro a
    simp [s,step,start]
  obtain ⟨w,h,best⟩ := shortest (History M N q) r
  refine ⟨w,h,?_⟩
  cases w with
  | nil => simp; omega
  | cons a w =>
    cases w with
    | nil => simp; omega
    | cons b u =>
      let t := step M N (step M N s a) b
      have ok : Legal s.prev (a :: b :: u) := h.1
      have seq := simple M N s (a :: b :: u) ok
        (fun v hv eq => best v ⟨hv,eq.trans h.2⟩)
      change (s :: step M N s a :: trace M N t u).Nodup at seq
      obtain ⟨outside,rest⟩ := List.nodup_cons.mp seq
      have nd : (s :: trace M N t u).Nodup := List.nodup_cons.mpr
        ⟨fun mem => outside (List.Mem.tail _ mem),(List.nodup_cons.mp rest).2⟩
      have all : ∀ z ∈ s :: trace M N t u, Reach M N z := by
        intro z mem
        apply trace_reach M N s (a :: b :: u) ⟨[],initial M N⟩ ok z
        rcases List.mem_cons.mp mem with eq | tail
        · subst z; exact List.Mem.head _
        exact List.Mem.tail _ (List.Mem.tail _ tail)
      have fresh : ∀ d, step M N s d ∉ s :: trace M N t u := by
        intro d mem
        rcases List.mem_cons.mp mem with eq | tail
        · have no : some d = none := congrArg Cursor.prev eq
          contradiction
        obtain ⟨v,len,legal,last⟩ := trace_suffix M N t u ok.2.2 _ tail
        have small := best (d :: v) ⟨⟨by simp,legal⟩,last.trans h.2⟩
        simp only [List.length_cons] at small
        omega
      have bound := plus_first cover distinct _ nd all fresh
      simp only [List.length_cons,trace_length] at bound ⊢
      omega

theorem alphabet_bound (cover : Covers M N pool) (distinct : letters.Nodup) :
    Agree M N ↔ Checks M N (pool.length - letters.length + 2) := by
  constructor
  · exact fun all w game _ => all w game
  intro tests
  apply (criterion M N).mpr
  apply representatives
  · intro q r
    obtain ⟨w,h,d⟩ := depth cover distinct q r
    refine ⟨w,h,?_⟩
    intro tail len game
    exact tests _ game (by rw [List.length_append]; omega)
  intro tail len game
  exact tests _ game (by rw [List.nil_append]; omega)

/-! A second distinct layer is available whenever each letter admits
    some different predecessor. Initial odd and even histories then
    supply two different cursors for each possible last letter. -/

private def pair (M : Machine A S) (N : Machine A T) (other : A → A) (a : A) :=
  step M N (step M N (start M N) (other a)) a

private theorem two_layers (cover : Covers M N pool) (distinct : letters.Nodup)
    (other : A → A) (ne : ∀ a, other a ≠ a)
    (rest : List (Cursor A S T)) (nd : rest.Nodup)
    (inside : ∀ z ∈ rest, Reach M N z)
    (fresh : ∀ a, step M N (start M N) a ∉ rest)
    (new : ∀ a, pair M N other a ∉ rest) :
    2*letters.length + rest.length ≤ pool.length := by
  let two := pair M N other
  have unique : (letters.map two ++ rest).Nodup := by
    induction letters with
    | nil => exact nd
    | cons a xs ih =>
      obtain ⟨head,tail⟩ := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail⟩
      intro mem
      rcases List.mem_append.mp mem with before | after
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp before
        have same : some b = some a := congrArg Cursor.prev eq
        exact head ((Option.some.inj same) ▸ hb)
      exact new a after
  have seen : ∀ z ∈ letters.map two ++ rest, Reach M N z := by
    intro z mem
    rcases List.mem_append.mp mem with before | after
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp before
      exact ⟨[other a,a],⟨by simp [Legal, ne a],rfl⟩⟩
    exact inside z after
  have odd : ∀ a, step M N (start M N) a ∉ letters.map two ++ rest := by
    intro a mem
    rcases List.mem_append.mp mem with before | after
    · obtain ⟨b,_,eq⟩ := List.mem_map.mp before
      have nope : false = true := congrArg Cursor.odd eq
      contradiction
    exact fresh a after
  have bound := plus_first cover distinct _ unique seen odd
  rw [List.length_append,List.length_map] at bound
  omega

theorem two_depth (cover : Covers M N pool) (distinct : letters.Nodup)
    (other : A → A) (ne : ∀ a, other a ≠ a) (q : Cursor A S T) (r : Reach M N q) :
    ∃ w, History M N q w ∧ w.length + 2*letters.length ≤ pool.length+1 := by
  let s := start M N
  have one : Reach M N s := ⟨[],initial M N⟩
  have first : 2*letters.length + 1 ≤ pool.length := by
    apply two_layers cover distinct other ne [s] (by simp)
    · intro z mem
      have eq : z = s := by simpa using mem
      exact eq.symm ▸ one
    · intro a; simp [s,step,start]
    · intro a; simp [s,pair,step,start]
  obtain ⟨w,h,best⟩ := shortest (History M N q) r
  refine ⟨w,h,?_⟩
  cases w with
  | nil => simp; omega
  | cons a w =>
    cases w with
    | nil => simp; omega
    | cons b w =>
      cases w with
      | nil => simp; omega
      | cons c u =>
        let t := step M N (step M N (step M N s a) b) c
        have ok : Legal s.prev (a :: b :: c :: u) := h.1
        have seq := simple M N s (a :: b :: c :: u) ok
          (fun v hv eq => best v ⟨hv,eq.trans h.2⟩)
        simp only [trace, List.nodup_cons] at seq
        have nd : (s :: trace M N t u).Nodup := by
          apply List.nodup_cons.mpr
          exact ⟨fun mem => seq.1 (List.Mem.tail _ (List.Mem.tail _ mem)),seq.2.2.2⟩
        have all : ∀ z ∈ s :: trace M N t u, Reach M N z := by
          intro z mem
          rcases List.mem_cons.mp mem with eq | tail
          · exact eq.symm ▸ one
          exact trace_reach M N s _ one ok z
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ tail)))
        have deep : ∀ z v, History M N z v → v.length ≤ 2 → z ∉ trace M N t u := by
          intro z v hz short mem
          obtain ⟨rest,bound,legal,last⟩ := trace_suffix M N t u ok.2.2.2 z mem
          have endPath : History M N q (v ++ rest) := (last.trans h.2) ▸ hz.extend legal
          have long := best _ endPath
          simp only [List.length_cons, List.length_append] at long
          omega
        have fresh : ∀ d, step M N s d ∉ s :: trace M N t u := by
          intro d mem
          rcases List.mem_cons.mp mem with eq | tail
          · have no : some d = none := congrArg Cursor.prev eq
            contradiction
          exact deep _ [d] ⟨by simp [Legal],rfl⟩ (by simp) tail
        have new : ∀ d, pair M N other d ∉ s :: trace M N t u := by
          intro d mem
          rcases List.mem_cons.mp mem with eq | tail
          · have no : some d = none := congrArg Cursor.prev eq
            contradiction
          exact deep _ [other d,d] ⟨by simp [Legal,ne d],rfl⟩ (by simp) tail
        have bound := two_layers cover distinct other ne _ nd all fresh new
        simp only [List.length_cons,trace_length] at bound ⊢
        omega

theorem two_layer_bound (cover : Covers M N pool) (distinct : letters.Nodup)
    (other : A → A) (ne : ∀ a, other a ≠ a) :
    Agree M N ↔ Checks M N (pool.length + 3 - 2*letters.length) := by
  constructor
  · exact fun all w game _ => all w game
  intro tests
  apply (criterion M N).mpr
  apply representatives
  · intro q r
    obtain ⟨w,h,d⟩ := two_depth cover distinct other ne q r
    refine ⟨w,h,?_⟩
    intro tail len game
    exact tests _ game (by rw [List.length_append]; omega)
  intro tail len game
  obtain ⟨w,_,d⟩ := two_depth cover distinct other ne _ ⟨[],initial M N⟩
  exact tests _ game (by rw [List.nil_append]; omega)

end Sharpen

/-! A smaller test suite if the transitions are known and only prices
    are unknown. With prefix-tree representatives, one trial per odd
    state and one per non-tree edge suffice. -/

structure Scheme where
  word : Cursor A S T → List A
  correct : ∀ q, Reach M N q → History M N q (word q)
  root : word (start M N) = []
  tail : Cursor A S T → List A
  stop : ∀ q, q.odd = true → tail q = []
  go : ∀ q, q.odd ≠ true → (∃ a, q.prev ≠ some a) →
    ∃ a, q.prev ≠ some a ∧ tail q = [a]

namespace Scheme

variable {M N} (D : Scheme M N)

def trial (q : Cursor A S T) (a : A) :=
  (D.word q ++ [a]) ++ D.tail (step M N q a)

def Tests :=
  (∀ q, Reach M N q → q.odd = true → M.bill (D.word q) = N.bill (D.word q)) ∧
  (∀ q a, Reach M N q → q.prev ≠ some a →
    D.word q ++ [a] ≠ D.word (step M N q a) →
    M.bill (D.trial q a) = N.bill (D.trial q a))

variable {q : Cursor A S T} {a : A}

theorem into_even (r : Reach M N q) (ok : q.prev ≠ some a)
    (even : (step M N q a).odd ≠ true) :
    ∃ b, (step M N q a).prev ≠ some b ∧ D.tail (step M N q a) = [b] := by
  apply D.go _ even
  apply Classical.byContradiction
  intro noneLeft
  have eq := ((D.correct q r).append_one ok).dead even noneLeft
  have len := congrArg List.length eq
  simp at len

theorem trial_game (r : Reach M N q) (ok : q.prev ≠ some a) : Game (D.trial q a) := by
  have h := (D.correct q r).append_one ok
  unfold trial
  by_cases odd : (step M N q a).odd = true
  · rw [D.stop _ odd, List.append_nil]
    exact h.accepted.mpr odd
  obtain ⟨b,next,eq⟩ := D.into_even r ok odd
  rw [eq]
  exact (h.append_one next).accepted.mpr (by
    change (!(step M N q a).odd) = true
    simp [odd])

theorem trial_length (r : Reach M N q) (ok : q.prev ≠ some a) :
    (D.trial q a).length ≤ (D.word q).length + 2 := by
  unfold trial
  by_cases odd : (step M N q a).odd = true
  · rw [D.stop _ odd]
    simp
  obtain ⟨b,_,eq⟩ := D.into_even r ok odd
  simp [eq]

theorem baseline (tests : D.Tests) (r : Reach M N q) (ok : q.prev ≠ some a) :
    M.bill (D.word (step M N q a) ++ D.tail (step M N q a)) =
      N.bill (D.word (step M N q a) ++ D.tail (step M N q a)) := by
  have next := reach_next r ok
  by_cases odd : (step M N q a).odd = true
  · rw [D.stop _ odd, List.append_nil]
    exact tests.1 _ next odd
  obtain ⟨b,allowed,eq⟩ := D.into_even r ok odd
  rw [eq]
  have ending : (step M N (step M N q a) b).odd = true := by
    change (!(step M N q a).odd) = true
    simp [odd]
  by_cases tree : D.word (step M N q a) ++ [b] = D.word (step M N (step M N q a) b)
  · rw [tree]
    exact tests.1 _ (reach_next next allowed) ending
  have known := tests.2 _ _ next allowed tree
  rw [trial, D.stop _ ending, List.append_nil] at known
  exact known

theorem consistent (tests : D.Tests) (r : Reach M N q) (ok : q.prev ≠ some a) :
    diff M N (D.word q ++ [a]) = diff M N (D.word (step M N q a)) := by
  by_cases tree : D.word q ++ [a] = D.word (step M N q a)
  · rw [tree]
  have h := (D.correct q r).append_one ok
  have k := D.correct _ (reach_next r ok)
  have left := tests.2 _ _ r ok tree
  have right := D.baseline tests r ok
  let s := D.tail (step M N q a)
  have legal : Legal (step M N q a).prev s := by
    by_cases odd : (step M N q a).odd = true
    · dsimp only [s]
      rw [D.stop _ odd]
      trivial
    obtain ⟨b,next,eq⟩ := D.into_even r ok odd
    dsimp only [s]
    rw [eq]
    exact ⟨next,trivial⟩
  have first := (h.extend legal).correction.mp left
  have second := (k.extend legal).correction.mp right
  rw [h.sum] at first
  rw [k.sum] at second
  omega

theorem sparse : D.Tests ↔ Agree M N := by
  constructor
  · intro tests
    apply (criterion M N).mpr
    refine ⟨fun q => diff M N (D.word q),⟨[],initial M N⟩,?_,?_,?_,?_⟩
    · change diff M N (D.word (start M N)) = 0
      rw [D.root]
      rfl
    · exact fun _ _ r ok => reach_next r ok
    · intro q a r ok
      exact (D.consistent tests r ok).symm.trans ((D.correct q r).advance a)
    intro q r odd
    exact (D.correct q r).correction.mp (tests.1 q r odd)
  intro all
  exact ⟨fun q r odd => all _ ((D.correct q r).accepted.mpr odd),
    fun _ _ r ok _ => all _ (D.trial_game r ok)⟩

end Scheme

/-! Build a prefix tree level by level. Representatives of states
    discovered earlier are kept, so each new history is exactly an
    existing representative followed by one allowed letter. -/

abbrev Words (A : Type u) (S : Type v) (T : Type t) := Cursor A S T → List A

private def Seen (n : Nat) (q : Cursor A S T) :=
  ∃ w, History M N q w ∧ w.length ≤ n

private def Route (n : Nat) (f : Words A S T) (q : Cursor A S T) (w : List A) :=
  q ≠ start M N → ∃ p a, Seen M N n p ∧ p.prev ≠ some a ∧
    step M N p a = q ∧ w = f p ++ [a]

private def Span (n : Nat) (f : Words A S T) :=
  f (start M N) = [] ∧ ∀ q, Seen M N n q →
    History M N q (f q) ∧ (f q).length ≤ n ∧ Route M N n f q (f q)

private theorem split_last (w : List A) : w = [] ∨ ∃ u a, w = u ++ [a] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    right
    rcases ih with rfl | ⟨u,a,rfl⟩
    · exact ⟨[],b,rfl⟩
    exact ⟨b :: u,a,rfl⟩

private theorem grow {n : Nat} {f : Words A S T} (tree : Span M N n f) (q : Cursor A S T) :
    ∃ w, (Seen M N n q → w = f q) ∧ (Seen M N (n+1) q →
      History M N q w ∧ w.length ≤ n+1 ∧ Route M N n f q w) := by
  by_cases old : Seen M N n q
  · obtain ⟨h,len,parent⟩ := tree.2 q old
    exact ⟨f q,fun _ => rfl,fun _ => ⟨h,Nat.le_succ_of_le len,parent⟩⟩
  by_cases now : Seen M N (n+1) q
  · obtain ⟨w,h,len⟩ := now
    rcases split_last w with rfl | ⟨u,a,rfl⟩
    · exact False.elim (old ⟨[],h,Nat.zero_le _⟩)
    let p := follow M N (start M N) u
    obtain ⟨legal,last⟩ := (legal_append M N (start M N) u [a]).mp h.1
    have ok : p.prev ≠ some a := last.1
    have target : step M N p a = q := by
      have eq := h.2
      rw [follow_append] at eq
      exact eq
    have prior : Seen M N n p := ⟨u,⟨legal,rfl⟩,by simpa using len⟩
    obtain ⟨correct,short,_⟩ := tree.2 p prior
    refine ⟨f p ++ [a],fun r => False.elim (old r),fun _ => ⟨?_,?_,?_⟩⟩
    · exact target ▸ correct.append_one ok
    · simpa using short
    exact fun _ => ⟨p,a,prior,ok,target,rfl⟩
  exact ⟨[],fun r => False.elim (old r),fun r => False.elim (now r)⟩

private theorem span_exists (n : Nat) : ∃ f, Span M N n f := by
  induction n with
  | zero =>
    refine ⟨fun _ => [],rfl,?_⟩
    rintro q ⟨w,h,len⟩
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst w
    exact ⟨h, Nat.le_refl _,fun ne => False.elim (ne h.2.symm)⟩
  | succ n ih =>
    obtain ⟨f,tree⟩ := ih
    let g := fun q => Classical.choose (grow M N tree q)
    have info := fun q => Classical.choose_spec (grow M N tree q)
    refine ⟨g,?_,?_⟩
    · exact ((info _).1 ⟨[],initial M N,Nat.zero_le _⟩).trans tree.1
    intro q seen
    obtain ⟨ok,len,prior⟩ := (info q).2 seen
    refine ⟨ok,len,?_⟩
    intro ne
    obtain ⟨p,a,old,allowed,target,eq⟩ := prior ne
    have keep : g p = f p := (info p).1 old
    obtain ⟨u,h,short⟩ := old
    exact ⟨p,a,⟨u,h,Nat.le_succ_of_le short⟩,allowed,target,by rw [keep]; exact eq⟩

private noncomputable def ending (q : Cursor A S T) : List A := by
  letI := Classical.propDecidable (∃ a, q.prev ≠ some a)
  exact if q.odd then [] else
    if haveLetter : ∃ a, q.prev ≠ some a then [Classical.choose haveLetter] else []

namespace Scheme

variable {M N} (D : Scheme M N)

/-- Exactly one edge entering each reachable noninitial cursor is
    omitted from the edge trials in a prefix tree. -/
def Tree := ∀ q, Reach M N q → q ≠ start M N →
  ∃ p a, Reach M N p ∧ p.prev ≠ some a ∧ step M N p a = q ∧ D.word p ++ [a] = D.word q

theorem unique_parent {p q : Cursor A S T} {a b : A}
    (rp : Reach M N p) (rq : Reach M N q)
    (same : D.word p ++ [a] = D.word q ++ [b]) : p = q ∧ a = b := by
  have lengths := congrArg List.length same
  simp only [List.length_append, List.length_cons, List.length_nil] at lengths
  have len : (D.word p).length = (D.word q).length := by omega
  obtain ⟨_,lp⟩ := D.correct p rp
  obtain ⟨_,lq⟩ := D.correct q rq
  rw [List.append_inj_left same len] at lp
  exact ⟨lp.symm.trans lq, by simpa using List.append_inj_right same len⟩

theorem no_parent_at_start (q : Cursor A S T) (a : A) :
    D.word q ++ [a] ≠ D.word (start M N) := by
  rw [D.root]
  simp

end Scheme

theorem sparse_tree {pool : List (Cursor A S T)} (cover : Covers M N pool) :
    ∃ D : Scheme M N, D.Tree ∧ (∀ q, Reach M N q → (D.word q).length < pool.length) ∧
      (D.Tests ↔ Agree M N) := by
  obtain ⟨f,h⟩ := span_exists M N (pool.length-1)
  have seen : ∀ q, Reach M N q → Seen M N (pool.length-1) q := by
    intro q r
    obtain ⟨w,ok,b⟩ := short_history cover q r
    exact ⟨w,ok,by omega⟩
  have stop : ∀ q : Cursor A S T, q.odd = true → ending q = [] :=
    fun q odd => by simp [ending, odd]
  have go : ∀ q : Cursor A S T, q.odd ≠ true → (∃ a, q.prev ≠ some a) →
      ∃ a, q.prev ≠ some a ∧ ending q = [a] := by
    intro q even out
    exact ⟨_,Classical.choose_spec out,by simp [ending,even,out]⟩
  let D : Scheme M N := ⟨f,fun q r => (h.2 q (seen q r)).1,h.1,ending,stop,go⟩
  refine ⟨D,?_,?_,D.sparse⟩
  · intro q r ne
    obtain ⟨p,a,⟨w,hp,_⟩,ok,target,eq⟩ := (h.2 q (seen q r)).2.2 ne
    exact ⟨p,a,⟨w,hp⟩,ok,target,eq.symm⟩
  intro q r
  obtain ⟨_,_,lt⟩ := short_history cover q r
  have bound := (h.2 q (seen q r)).2.1
  change (f q).length < pool.length
  omega

/-- The same word is affordable at exactly the same integer limits. -/
theorem budgets :
    (∀ w, Game w → ∀ b : Int, M.bill w ≤ b ↔ N.bill w ≤ b) ↔
      ∃ pot, Certificate M N (Reach M N) pot := by
  rw [← criterion]
  constructor
  · intro tests w ok
    exact Int.le_antisymm ((tests _ ok _).mpr (Int.le_refl _))
      ((tests _ ok _).mp (Int.le_refl _))
  intro all w ok b
  rw [all w ok]

end ResidualTest
