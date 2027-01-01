prelude
import Init

/- Six visible controls. All steps are literal toggles, including repeats.
   A clamp stays fixed throughout play. No hidden motion is counted. -/
namespace Exchange

inductive Mode where
  | bridge | shell | openBoard

inductive Key where
  | one | two | three | four | five | six
  deriving DecidableEq

structure Board where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  deriving DecidableEq

def start : Board := ⟨true,true,true,false,false,false⟩
def goal : Board := ⟨false,false,false,true,true,true⟩

def flip (s : Board) : Key → Board
  | .one => {s with a := !s.a}
  | .two => {s with b := !s.b}
  | .three => {s with c := !s.c}
  | .four => {s with d := !s.d}
  | .five => {s with e := !s.e}
  | .six => {s with f := !s.f}

def left (s : Board) := s.a.toNat + s.b.toNat + s.c.toNat
def right (s : Board) := s.d.toNat + s.e.toNat + s.f.toNat

def rule (m : Mode) (x y : Nat) : Bool :=
  decide (0 < x+y) && match m with
    | .bridge => x == 0 || y == 0 || decide (x+y ≤ 2)
    | .shell => decide (x+y < 6)
    | .openBoard => true

def allowed (m : Mode) (s : Board) := rule m (left s) (right s)

/-- A solution includes the tests at the initial and final states. -/
def Solves (m : Mode) : Board → List Key → Prop
  | s, [] => allowed m s = true ∧ s = goal
  | s, k :: w => allowed m s = true ∧ Solves m (flip s k) w

def distance (s : Board) := left s + (3 - right s)

theorem step (s : Board) (k : Key) : distance s ≤ distance (flip s k) + 1 := by
  cases k <;> simp only [distance,left,right,flip]
  · cases s.a <;> simp [Bool.toNat] <;> omega
  · cases s.b <;> simp [Bool.toNat] <;> omega
  · cases s.c <;> simp [Bool.toNat] <;> omega
  · cases s.d <;> simp [Bool.toNat] <;> omega
  · cases s.e <;> simp [Bool.toNat] <;> omega
  · cases s.f <;> simp [Bool.toNat] <;> omega

theorem lower {m s w} (h : Solves m s w) : distance s ≤ w.length := by
  induction w generalizing s with
  | nil =>
    rw [Solves] at h
    rw [h.2]
    decide
  | cons k w ih =>
    rw [Solves] at h
    exact Nat.le_trans (step s k) (Nat.succ_le_succ (ih h.2))

def keys : List Key := [.one,.two,.three,.four,.five,.six]

def branches (ks : List Key) (next : Key → List (List Key)) : List (List Key) :=
  ks.bind fun k => (next k).map (List.cons k)

/-- Search all labelled words of the requested length. -/
def orders (m : Mode) : Nat → Board → List (List Key)
  | 0, s => if allowed m s = true ∧ s = goal then [[]] else []
  | n+1, s => if allowed m s = true then
      branches keys (fun k => orders m n (flip s k))
    else []

theorem membership (m : Mode) (n : Nat) (s : Board) (w : List Key) :
    w ∈ orders m n s ↔ Solves m s w ∧ w.length = n := by
  induction n generalizing s w with
  | zero =>
    cases w <;> rw [orders] <;> split <;> simp_all [Solves]
    cases m <;> decide
  | succ n ih =>
    have all (k : Key) : k ∈ keys := by cases k <;> simp [keys]
    rw [orders]
    split
    · rename_i legal
      cases w <;> simp [branches,List.mem_bind,List.mem_map,all,ih,Solves,legal]
    · rename_i bad
      cases w <;> simp [Solves,bad]

theorem distinctBranches (ks : List Key) (uniq : ks.Nodup)
    (next : Key → List (List Key)) (tail : ∀ k, (next k).Nodup) :
    (branches ks next).Nodup := by
  unfold branches
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp uniq
    rw [List.bind_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih rest,?_⟩
    · exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) (tail k)
    · intro a ha b hb eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,p⟩ := List.mem_bind.mp hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
      exact fresh ((List.cons.inj eq).1.symm ▸ hj)

theorem distinct (m : Mode) (n : Nat) (s : Board) : (orders m n s).Nodup := by
  induction n generalizing s with
  | zero => rw [orders]; split <;> simp
  | succ n ih =>
    rw [orders]
    split
    · exact distinctBranches keys (by decide) _ (fun k => ih _)
    · simp

/-- Toggling one of three labelled controls. The coefficients are the
    numbers of distinct labels yielding the same change in population. -/
def group (F : Nat → Nat) (x : Nat) := x * F (x-1) + (3-x) * F (x+1)

theorem triple (F : Nat → Nat) (a b c : Bool) :
    F ((!a).toNat + b.toNat + c.toNat) +
    F (a.toNat + (!b).toNat + c.toNat) +
    F (a.toNat + b.toNat + (!c).toNat) =
    group F (a.toNat + b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;> simp [group,Bool.toNat] <;> omega

def count (m : Mode) : Nat → Nat → Nat → Nat
  | 0, x, y => if rule m x y = true ∧ x = 0 ∧ y = 3 then 1 else 0
  | n+1, x, y => if rule m x y then
      group (fun i => count m n i y) x + group (fun j => count m n x j) y
    else 0

theorem finish (s : Board) : s = goal ↔ left s = 0 ∧ right s = 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem recurrence (m : Mode) (n : Nat) (s : Board) :
    (orders m n s).length = count m n (left s) (right s) := by
  induction n generalizing s with
  | zero =>
    simp only [orders,count,finish,allowed]
    split <;> rfl
  | succ n ih =>
    rw [orders,count,allowed]
    split
    · simp only [branches,keys,List.bind_cons,List.bind_nil,List.length_append,
        List.length_map,List.length_nil,ih]
      have hA := triple (fun i => count m n i (right s)) s.a s.b s.c
      have hB := triple (fun j => count m n (left s) j) s.d s.e s.f
      have both := congr (congrArg (fun x y : Nat => x + y) hA) hB
      simpa only [left,right,flip,Nat.add_assoc,Nat.add_zero] using both
    · rfl

theorem totals :
    (orders .bridge 6 start).length = 36 ∧
    (orders .shell 6 start).length = 648 ∧
    (orders .openBoard 6 start).length = 684 := by
  simp only [recurrence]
  decide

theorem shortest (m : Mode) :
    (∃ w, Solves m start w ∧ w.length = 6) ∧
    ∀ w, Solves m start w → 6 ≤ w.length := by
  have pos : 0 < (orders m 6 start).length := by
    cases m
    · rw [totals.1]; decide
    · rw [totals.2.1]; decide
    · rw [totals.2.2]; decide
  obtain ⟨w,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  exact ⟨⟨w,(membership m 6 start w).mp h⟩,fun _ solved => lower solved⟩

def Shortest (m : Mode) (w : List Key) : Prop :=
  Solves m start w ∧ ∀ u, Solves m start u → w.length ≤ u.length

/-- A duplicate-free list containing every shortest labelled play and
    only those plays, with its length certified for each clamp. -/
theorem census (m : Mode) :
    ∃ plays : List (List Key), plays.Nodup ∧
      (∀ w, w ∈ plays ↔ Shortest m w) ∧
      plays.length = (match m with
        | .bridge => 36
        | .shell => 648
        | .openBoard => 684) := by
  refine ⟨orders m 6 start,distinct m 6 start,?_,?_⟩
  · intro w
    rw [membership]
    obtain ⟨⟨v,hv,len⟩,bound⟩ := shortest m
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,fun u ok => n ▸ bound u ok⟩
    · rintro ⟨h,min⟩
      exact ⟨h,Nat.le_antisymm (Nat.le_trans (min v hv) (Nat.le_of_eq len)) (bound w h)⟩
  · cases m
    · exact totals.1
    · exact totals.2.1
    · exact totals.2.2

end Exchange
