prelude
import Init

/-!
Upper construction for research/universal/solution_size.md.

A board is assembled backwards. Each nonterminal row adds two counts,
even when its two bits have the same target. A missing edge contributes
zero in the row and restarts in the total machine. Equal-rank states
need not all be reached, but every allocated state can finish and reset.
A two-state internal layer offers a prescribed cutoff and a full block.
Only one row is needed at a block boundary.
-/

namespace BlockBuild

variable {S A : Type}

def run (step : S → Bool → S) (s : S) : List Bool → S
  | [] => s
  | b::w => run step (step s b) w

def count [DecidableEq S] (step : S → Bool → S) (goal : S) : Nat → S → Nat
  | 0, s => if goal = s then 1 else 0
  | n+1, s => count step goal n (step s false) + count step goal n (step s true)

theorem run_append (step : S → Bool → S) (p q : List Bool) (s : S) :
    run step s (p ++ q) = run step (run step s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (step s b)

theorem witness [DecidableEq S] (step : S → Bool → S) (goal : S) (n : Nat) (s : S)
    (h : 0 < count step goal n s) : ∃ w, w.length = n ∧ run step s w = goal := by
  induction n generalizing s with
  | zero =>
    rw [count] at h
    split at h
    · exact ⟨[],rfl,by subst s; rfl⟩
    omega
  | succ n ih =>
    rw [count] at h
    by_cases left : 0 < count step goal n (step s false)
    · obtain ⟨w,l,e⟩ := ih _ left
      exact ⟨false::w,by simp [l],e⟩
    obtain ⟨w,l,e⟩ := ih (step s true) (by omega)
    exact ⟨true::w,by simp [l],e⟩

def value (f : S → Nat) : Option S → Nat
  | none => 0
  | some s => f s

structure Board where
  S : Type
  dec : DecidableEq S
  states : List S
  listed : ∀ s, s ∈ states
  distinct : states.Nodup
  start : S
  goal : S
  rank : S → Nat
  mass : S → Nat
  edge : S → Bool → Option S
  low : ∀ s, rank s = 0 ↔ goal = s
  top : ∀ s, rank s ≤ rank start
  narrow : ∀ k, ∃ a b, ∀ s, rank s = k → s = a ∨ s = b
  positive : ∀ s, 0 < mass s
  last : mass goal = 1
  reset : ∀ b, edge goal b = none
  drops : ∀ s b t, edge s b = some t → rank s = rank t + 1
  split : ∀ s, goal ≠ s →
    mass s = value mass (edge s false) + value mass (edge s true)

namespace Board

variable (B : Board)

def depth := B.rank B.start
def ways := B.mass B.start
def size := B.states.length
def step (s : B.S) (b : Bool) := (B.edge s b).getD B.start

instance (B : Board) : DecidableEq B.S := B.dec

theorem count_until (n : Nat) (s : B.S) (h : n ≤ B.rank s) :
    count B.step B.goal n s = if B.rank s = n then B.mass s else 0 := by
  induction n generalizing s with
  | zero =>
    rw [count]
    by_cases done : B.goal = s
    · subst s
      simp [B.last,(B.low _).mpr rfl]
    simp [done,show B.rank s ≠ 0 from fun h => done ((B.low s).mp h)]
  | succ n ih =>
    have next : ∀ b, count B.step B.goal n (B.step s b) =
        if B.rank s = n+1 then value B.mass (B.edge s b) else 0 := by
      intro b
      rw [show B.step s b = (B.edge s b).getD B.start by rfl]
      cases e : B.edge s b with
      | none =>
        have longer : n < B.rank B.start := Nat.lt_of_lt_of_le h (B.top s)
        rw [show (none : Option B.S).getD B.start = B.start by rfl,ih _ (Nat.le_of_lt longer)]
        simp [Nat.ne_of_gt longer, value]
      | some t =>
        have eq := B.drops s b t e
        rw [show (some t).getD B.start = t by rfl,ih t (by omega),eq]
        simp [value]
    have notDone : B.goal ≠ s := fun eq => by
      have done := (B.low s).mpr eq
      omega
    rw [count,next,next,B.split s notDone]
    split <;> rfl

theorem exact_count : count B.step B.goal B.depth B.start = B.ways := by
  unfold depth
  rw [B.count_until _ _ (Nat.le_refl _),if_pos rfl]
  rfl

theorem no_shorter (n : Nat) (h : n < B.depth) : count B.step B.goal n B.start = 0 := by
  unfold depth at h
  rw [B.count_until _ _ (Nat.le_of_lt h),if_neg (Nat.ne_of_gt h)]

theorem finish (s : B.S) : ∃ w, w.length = B.rank s ∧ run B.step s w = B.goal := by
  apply witness
  rw [B.count_until _ _ (Nat.le_refl _),if_pos rfl]
  exact B.positive s

theorem recover (s : B.S) : ∃ w, run B.step s w = B.start := by
  obtain ⟨p,_,win⟩ := B.finish s
  refine ⟨p ++ [false],?_⟩
  rw [run_append,win]
  simp [run,step,B.reset]

theorem travel (s : B.S) (w : List Bool) :
    B.rank s ≤ w.length + B.rank (run B.step s w) := by
  induction w generalizing s with
  | nil => simp [run]
  | cons b w ih =>
    have le : B.rank s ≤ B.rank (B.step s b) + 1 := by
      unfold step
      cases h : B.edge s b with
      | none => exact Nat.le_succ_of_le (B.top _)
      | some t => exact Nat.le_of_eq (B.drops _ _ _ h)
    have rest := ih (B.step s b)
    simp only [List.length_cons,run]
    omega

theorem live_width (k : Nat) :
    ∃ a b, ∀ p q : List Bool, p.length = k → (p ++ q).length = B.depth →
      run B.step B.start (p ++ q) = B.goal →
      run B.step B.start p = a ∨ run B.step B.start p = b := by
  obtain ⟨a,b,h⟩ := B.narrow (B.depth - k)
  refine ⟨a,b,?_⟩
  intro p q left len win
  apply h
  have first := B.travel B.start p
  have last := B.travel (run B.step B.start p) q
  rw [← run_append,win,(B.low _).mpr rfl] at last
  rw [List.length_append] at len
  unfold depth at *
  omega

/-- A column of the new layer may only point at the old top. -/
structure Row where
  out : Bool → Option B.S
  high : ∀ b s, out b = some s → B.rank s = B.depth
  pos : 0 < value B.mass (out false) + value B.mass (out true)

def Row.total {B : Board} (r : B.Row) :=
  value B.mass (r.out false) + value B.mass (r.out true)

def atLevel (s : A ⊕ B.S) : Nat :=
  match s with
  | .inl _ => B.depth + 1
  | .inr t => B.rank t

def weight (rows : A → B.Row) : A ⊕ B.S → Nat
  | .inl a => (rows a).total
  | .inr s => B.mass s

def extend (rows : A → B.Row) (s : A ⊕ B.S) (b : Bool) : Option (A ⊕ B.S) :=
  match s with
  | .inl a => ((rows a).out b).map Sum.inr
  | .inr t => (B.edge t b).map Sum.inr

theorem val_map (rows : A → B.Row) (t : Option B.S) :
    value (B.weight rows) (t.map Sum.inr) = value B.mass t := by
  cases t <;> rfl

theorem nodup_inr (A : Type) {l : List S} (nd : l.Nodup) :
    (l.map (Sum.inr : S → A ⊕ S)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons s l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro mem
    obtain ⟨_,h,eq⟩ := List.mem_map.mp mem
    exact no (Sum.inr.inj eq ▸ h)

theorem nodup_join {l : List A} {r : List S} (left : l.Nodup) (right : r.Nodup) :
    (l.map Sum.inl ++ r.map Sum.inr : List (A ⊕ S)).Nodup := by
  induction l with
  | nil => exact nodup_inr A right
  | cons a l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp left
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨_,yes,eq⟩ := List.mem_map.mp h
      exact no (Sum.inl.inj eq ▸ yes)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    contradiction

def push [DecidableEq A] (rows : A → B.Row) (a b : A) (two : ∀ c, c = a ∨ c = b)
    (cols : List A) (listed : ∀ c, c ∈ cols) (nodup : cols.Nodup) : Board where
  S := A ⊕ B.S
  dec := inferInstance
  states := cols.map Sum.inl ++ B.states.map Sum.inr
  listed := by
    intro s
    apply List.mem_append.mpr
    cases s with
    | inl c => exact .inl (List.mem_map.mpr ⟨c,listed _,rfl⟩)
    | inr t => exact .inr (List.mem_map.mpr ⟨t,B.listed _,rfl⟩)
  distinct := nodup_join nodup B.distinct
  start := .inl a
  goal := .inr B.goal
  rank := B.atLevel
  mass := B.weight rows
  edge := B.extend rows
  low := by
    intro s
    cases s with
    | inl c => simp [atLevel]
    | inr t => simp [atLevel,B.low]
  top := by
    intro s
    cases s with
    | inl c => exact Nat.le_refl _
    | inr t => exact Nat.le_succ_of_le (B.top t)
  narrow := by
    intro k
    by_cases here : B.depth + 1 = k
    · subst k
      refine ⟨.inl a,.inl b,?_⟩
      intro s eq
      cases s with
      | inl c => simp [two c]
      | inr t =>
        have le : B.rank t ≤ B.depth := B.top t
        change B.rank t = _ at eq
        omega
    obtain ⟨u,v,h⟩ := B.narrow k
    refine ⟨.inr u,.inr v,?_⟩
    intro s eq
    cases s with
    | inl c => exact False.elim (here eq)
    | inr t => simp [h t eq]
  positive := by
    intro s
    cases s with
    | inl c => exact (rows c).pos
    | inr t => exact B.positive t
  last := B.last
  reset := by
    intro bit
    simp [extend,B.reset]
  drops := by
    intro s bit t eq
    cases s with
    | inl c =>
      cases e : (rows c).out bit with
      | none => simp [extend,e] at eq
      | some u =>
        simp [extend,e] at eq
        subst t
        simp [atLevel,(rows c).high bit u e]
    | inr v =>
      cases e : B.edge v bit with
      | none => simp [extend,e] at eq
      | some u =>
        simp [extend,e] at eq
        subst t
        exact B.drops v bit u e
  split := by
    intro s ne
    cases s with
    | inl c => simp only [extend,B.val_map]; rfl
    | inr t =>
      simp only [extend,B.val_map]
      exact B.split t (fun eq => ne (congrArg Sum.inr eq))

def one (r : B.Row) := B.push (fun _ => r) () () (by intro c; cases c; simp)
  [()] (by intro c; cases c; simp) (by simp)

def pair (p q : B.Row) :=
  B.push (fun c => if c then q else p) false true (by intro c; cases c <;> simp)
    [false,true] (by intro c; cases c <;> simp) (by simp)

theorem one_size (r : B.Row) : (B.one r).size = 1 + B.size := by
  simp [size,one,push]
  omega

theorem pair_size (p q : B.Row) : (B.pair p q).size = 2 + B.size := by
  simp [size,pair,push]
  omega

def stop : Board where
  S := Unit
  dec := inferInstance
  states := [()]
  listed := by intro s; cases s; simp
  distinct := by simp
  start := ()
  goal := ()
  rank := fun _ => 0
  mass := fun _ => 1
  edge := fun _ _ => none
  low := by intro s; cases s; simp
  top := fun _ => Nat.le_refl _
  narrow := fun _ => ⟨(),(),fun s _ => .inl (by cases s; rfl)⟩
  positive := fun _ => Nat.zero_lt_succ _
  last := rfl
  reset := fun _ => rfl
  drops := by intro _ _ _ h; contradiction
  split := by intro s h; cases s; contradiction

def forced (s : B.S) (h : B.rank s = B.depth) : B.Row where
  out := fun bit => if bit then none else some s
  high := by
    intro b t eq
    cases b with
    | false => exact Option.some.inj eq ▸ h
    | true => contradiction
  pos := B.positive s

def both (s t : B.S) (h : B.rank s = B.depth) (g : B.rank t = B.depth) : B.Row where
  out := fun bit => some (if bit then t else s)
  high := by
    intro b r eq
    cases b with
    | false => exact Option.some.inj eq ▸ h
    | true => exact Option.some.inj eq ▸ g
  pos := Nat.lt_of_lt_of_le (B.positive s) (Nat.le_add_right _ (B.mass t))

/-- A residual board with two top choices. The first offers m prefixes
    and the second offers all 2^n, each followed by the same suffix plan.
    At n = 0 both choices refer to the same state. -/
structure Layer (n m : Nat) where
  board : Board
  full : board.S
  high : board.rank full = board.depth
  deep : board.depth = n + B.depth
  slots : board.size = 2*n + B.size
  first : board.ways = m * B.ways
  all : board.mass full = 2^n * B.ways

/-- Split a cutoff around the half-capacity of the remaining block. -/

def half (n k : Nat) := if k ≤ 2^n then k else k - 2^n

theorem half_split {n k : Nat} (lo : 0 < k) (hi : k ≤ 2^(n+1)) :
    0 < half n k ∧ half n k ≤ 2^n ∧ (k = half n k ∨ k = 2^n + half n k) := by
  rw [Nat.pow_succ] at hi
  unfold half
  split <;> omega

def Layer.choose {B : Board} {n m : Nat} (L : B.Layer n m) (k : Nat) : L.board.Row :=
  if k = m then L.board.forced L.board.start rfl
  else L.board.both L.full L.board.start L.high rfl

theorem Layer.choose_total {B : Board} {n m k : Nat} (L : B.Layer n m)
    (cut : k = m ∨ k = 2^n + m) : (L.choose k).total = k * B.ways := by
  unfold Layer.choose
  split
  · next eq => rw [eq]; exact L.first
  · next ne =>
    have eq := cut.resolve_left ne
    change L.board.mass L.full + L.board.ways = _
    rw [eq,L.all,L.first,Nat.add_mul]

def layers (n m : Nat) (lo : 0 < m) (hi : m ≤ 2^n) : B.Layer n m := by
  induction n generalizing m with
  | zero =>
    have eq : m = 1 := by rw [Nat.pow_zero] at hi; omega
    exact ⟨B,B.start,rfl,by simp,by simp,by simp [eq],by simp [ways]⟩
  | succ n ih =>
    have cut := half_split lo hi
    let L := ih (half n m) cut.1 cut.2.1
    let r := L.choose m
    let q := L.board.both L.full L.full L.high L.high
    refine ⟨L.board.pair r q,Sum.inl true,rfl,?_,?_,L.choose_total cut.2.2,?_⟩
    · change L.board.depth + 1 = _
      rw [L.deep]
      omega
    · rw [pair_size,L.slots]
      omega
    change L.board.mass L.full + L.board.mass L.full = _
    rw [L.all,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

/-- At a block boundary we need only the cutoff row. Total cost for
    h = n+1 moves is h + (h-1) new states, with no extra exit state. -/
def block (n k : Nat) (lo : 0 < k) (hi : k ≤ 2^(n+1)) : Board :=
  let L := B.layers n (half n k) (half_split lo hi).1 (half_split lo hi).2.1
  L.board.one (L.choose k)

theorem block_spec (n k : Nat) (lo : 0 < k) (hi : k ≤ 2^(n+1)) :
    let C := B.block n k lo hi
    C.depth = n+1 + B.depth ∧ C.size = (n+1) + n + B.size ∧ C.ways = k * B.ways := by
  let L := B.layers n (half n k) (half_split lo hi).1 (half_split lo hi).2.1
  change L.board.depth + 1 = _ ∧ (L.board.one (L.choose k)).size = _ ∧ (L.choose k).total = _
  rw [one_size,L.slots,L.deep]
  exact ⟨by omega,by omega,L.choose_total (half_split lo hi).2.2⟩

def pad : Nat → Board
  | 0 => B
  | n+1 =>
    let C := pad n
    C.one (C.forced C.start rfl)

theorem pad_spec (n : Nat) :
    (B.pad n).depth = n + B.depth ∧ (B.pad n).size = n + B.size ∧
    (B.pad n).ways = B.ways := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    rw [pad]
    refine ⟨?_,?_,ih.2.2⟩
    · change (B.pad n).depth + 1 = _
      rw [ih.1]
      omega
    rw [one_size,ih.2.1]
    omega

end Board

def width (k : Nat) := if k ≤ 1 then 0 else (k-1).log2 + 1

def product : List Nat → Nat
  | [] => 1
  | k :: ks => k * product ks

def space : List Nat → Nat
  | [] => 0
  | k :: ks => width k + space ks

def overhead : List Nat → Nat
  | [] => 0
  | k :: ks => (width k - 1) + overhead ks

def feasible (d K : Nat) (ks : List Nat) :=
  (∀ k ∈ ks, 2 ≤ k) ∧ product ks = K ∧ space ks ≤ d

theorem width_spec {k : Nat} (lo : 2 ≤ k) :
    0 < width k ∧ k ≤ 2 ^ width k ∧ ∀ h : Nat, k ≤ 2 ^ h → width k ≤ h := by
  rw [width,if_neg (by omega)]
  have bound := Nat.lt_log2_self (n := k-1)
  refine ⟨by omega,by omega,?_⟩
  intro h cap
  have le := (Nat.log2_lt (n := k-1) (k := h) (by omega)).mpr (by omega)
  omega

def compose (B : Board) (ks : List Nat) (ok : ∀ k ∈ ks, 2 ≤ k) : Board :=
  match ks with
  | [] => B
  | k :: rest =>
    let C := compose B rest (fun j mem => ok j (List.Mem.tail _ mem))
    have lo := ok k (List.Mem.head _)
    C.block (width k - 1) k (by omega) (by
      have h := width_spec lo
      rw [Nat.sub_add_cancel h.1]
      exact h.2.1)

theorem compose_spec (B : Board) (ks : List Nat) (ok : ∀ k ∈ ks, 2 ≤ k) :
    (compose B ks ok).depth = space ks + B.depth ∧
    (compose B ks ok).size = space ks + overhead ks + B.size ∧
    (compose B ks ok).ways = product ks * B.ways := by
  induction ks with
  | nil => simp [compose,space,product,overhead]
  | cons k ks ih =>
    have lo := ok k (List.Mem.head _)
    have h := width_spec lo
    have rest : ∀ j ∈ ks, 2 ≤ j := fun j mem => ok j (List.Mem.tail _ mem)
    let C := compose B ks rest
    have hi : k ≤ 2^(width k - 1 + 1) := by rw [Nat.sub_add_cancel h.1]; exact h.2.1
    obtain ⟨depth,size,ways⟩ := C.block_spec (width k-1) k (by omega) hi
    obtain ⟨d,s,w⟩ := ih rest
    simp only [compose,space,product,overhead]
    dsimp only [C] at depth size ways
    rw [depth,size,ways,d,s,w,Nat.mul_assoc]
    exact ⟨by omega,by omega,rfl⟩

/-- Choose block sizes externally, fill any spare length with forced
    zero bits, then prepend the blocks. The empty plan yields one win. -/
def build (d K : Nat) (ks : List Nat) (ok : feasible d K ks) : Board :=
  compose (Board.stop.pad (d-space ks)) ks ok.1

theorem build_spec (d K : Nat) (ks : List Nat) (ok : feasible d K ks) :
    let B := build d K ks ok
    B.depth = d ∧ B.size = d + 1 + overhead ks ∧ B.ways = K := by
  have length := ok.2.2
  dsimp only [build]
  obtain ⟨ds,ss,ws⟩ := Board.stop.pad_spec (d-space ks)
  obtain ⟨dc,sc,wc⟩ := compose_spec (Board.stop.pad (d-space ks)) ks ok.1
  rw [dc,sc,wc,ds,ss,ws,ok.2.1]
  rw [show Board.stop.size = 1 by rfl,show Board.stop.depth = 0 by rfl,
    show Board.stop.ways = 1 by rfl,Nat.mul_one]
  exact ⟨by omega,by omega,rfl⟩

theorem upper (d K : Nat) (ks : List Nat) (ok : feasible d K ks) :
    ∃ B : Board, B.size = d + 1 + overhead ks ∧
      count B.step B.goal d B.start = K ∧
      (∀ n, n < d → count B.step B.goal n B.start = 0) ∧
      (∀ s, ∃ w, run B.step s w = B.start) ∧
      (∀ k, ∃ a b, ∀ p q : List Bool, p.length = k → (p ++ q).length = d →
        run B.step B.start (p ++ q) = B.goal →
        run B.step B.start p = a ∨ run B.step B.start p = b) := by
  let B := build d K ks ok
  obtain ⟨depth,size,ways⟩ := build_spec d K ks ok
  refine ⟨B,size,?_,?_,B.recover,?_⟩
  · rw [← depth]
    exact B.exact_count.trans ways
  · rw [← depth]
    exact B.no_shorter
  rw [← depth]
  exact B.live_width


/-- A plan is available for every positive attainable count. Searching
    factorizations can reduce its size further. -/
def direct (K : Nat) : List Nat := if K = 1 then [] else [K]

theorem direct_feasible {d K : Nat} (pos : 0 < K) (hi : K ≤ 2^d) :
    feasible d K (direct K) := by
  unfold direct
  split
  · next eq => subst K; simp [feasible,product,space]
  have lo : 2 ≤ K := by omega
  refine ⟨?_,by simp [product],?_⟩
  · intro k mem
    have eq : k = K := by simpa using mem
    exact eq.symm ▸ lo
  simpa [space] using (width_spec lo).2.2 d hi

theorem prescribed {d K : Nat} (pos : 0 < K) (hi : K ≤ 2^d) :
    ∃ B : Board, B.size = d + 1 + (width K - 1) ∧
      count B.step B.goal d B.start = K ∧
      ∀ n, n < d → count B.step B.goal n B.start = 0 := by
  obtain ⟨B,size,n,short,_⟩ := upper d K _ (direct_feasible pos hi)
  have eq : overhead (direct K) = width K - 1 := by
    unfold direct
    split
    · next h => rw [h]; simp [overhead,width]
    simp [overhead]
  rw [eq] at size
  exact ⟨B,size,n,short⟩

theorem three_width : width 3 = 2 := by
  obtain ⟨pos,hi,minimal⟩ := width_spec (k := 3) (by decide)
  have le := minimal 2 (by decide)
  have ne : width 3 ≠ 1 := by
    intro eq
    rw [eq] at hi
    contradiction
  omega

theorem nine_plan : feasible 4 9 [3,3] := by
  refine ⟨?_,rfl,by simp [space,three_width]⟩
  intro k mem
  simp at mem
  omega

/-- The two-block example counts both bits even at a parallel edge. -/
def nine := build 4 9 [3,3] nine_plan

theorem seven_states : nine.size = 7 ∧ count nine.step nine.goal 4 nine.start = 9 := by
  obtain ⟨h,s,w⟩ := build_spec 4 9 [3,3] nine_plan
  simp [overhead,three_width] at s
  refine ⟨s,?_⟩
  rw [← h]
  exact nine.exact_count.trans w

end BlockBuild
