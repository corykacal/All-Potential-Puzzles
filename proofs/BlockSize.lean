prelude
import Init

/-!
The singleton-cut lower bound in research/universal/solution_size.md.

A total binary transition table may merge the two successors. We count
words, not endpoint paths. Every state used by the lower bound is chosen
on a shortest winning word. The argument works for any Boolean winning
predicate, hence also for a single designated goal.

The arithmetic plan consists only of its nontrivial counts. Labels of
length-one-count segments are omitted. Padding does not cost overhead.
-/

namespace BlockSize

abbrev Word := List Bool

variable {S : Type}

def run (step : S → Bool → S) (s : S) : Word → S
  | [] => s
  | b::bs => run step (step s b) bs

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def winners (step : S → Bool → S) (win : S → Bool) (n : Nat) (s : S) :=
  (words n).filter (fun w => win (run step s w))

def countIf (step : S → Bool → S) (win : S → Bool) : Nat → S → Nat
  | 0, s => if win s then 1 else 0
  | n+1, s => countIf step win n (step s false) + countIf step win n (step s true)

def single [DecidableEq S] (goal : S) (s : S) := decide (s = goal)

def count [DecidableEq S] (step : S → Bool → S) (goal : S) (n : Nat) (s : S) :=
  countIf step (single goal) n s

theorem words_mem {n : Nat} {w : Word} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.pairwise_append.mpr
    have inject (b : Bool) : ((words n).map (b :: ·)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    refine ⟨inject _, inject _, ?_⟩
    intro x hx y hy
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y',_,rfl⟩ := List.mem_map.mp hy
    intro eq
    cases eq

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

variable {step : S → Bool → S} {win : S → Bool} {s z q x y : S}
  {n m i j d K : Nat}

theorem run_append (step : S → Bool → S) (s : S) (u v : Word) :
    run step s (u++v) = run step (run step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (step s b)

theorem winners_nodup (step : S → Bool → S) (win : S → Bool) (n : Nat) (s : S) :
    (winners step win n s).Nodup :=
  (words_nodup n).sublist (List.filter_sublist _)

theorem winners_mem {w : Word} :
    w ∈ winners step win n s ↔ w.length = n ∧ win (run step s w) = true := by
  simp [winners, words_mem]

theorem explicit_count (step : S → Bool → S) (win : S → Bool) (n : Nat) (s : S) :
    (winners step win n s).length = countIf step win n s := by
  induction n generalizing s with
  | zero => cases h : win s <;> simp [winners, words, run, countIf, h]
  | succ n ih =>
    simp only [winners, words, List.filter_append, List.filter_map, List.length_append,
      List.length_map, countIf]
    rw [← ih, ← ih]
    rfl

theorem capacity (step : S → Bool → S) (win : S → Bool) (n : Nat) (s : S) :
    countIf step win n s ≤ 2^n := by
  rw [← explicit_count, ← words_length]
  exact List.length_filter_le _ _

def Hits (step : S → Bool → S) (s : S) (n : Nat) (q : S) :=
  ∃ w : Word, w.length = n ∧ run step s w = q

def Wins (step : S → Bool → S) (win : S → Bool) (s : S) (n : Nat) :=
  ∃ w : Word, w.length = n ∧ win (run step s w) = true

theorem positive : 0 < countIf step win n s ↔ Wins step win s n := by
  rw [← explicit_count, List.length_pos_iff_exists_mem]
  simp only [winners_mem, Wins]

theorem hits_single [DecidableEq S] :
    Wins step (single q) s n ↔ Hits step s n q := by
  simp [Wins, Hits, single]

theorem join (a : Hits step s n q) (b : Wins step win q m) :
    Wins step win s (n+m) := by
  obtain ⟨u,hu,hq⟩ := a
  obtain ⟨v,hv,ok⟩ := b
  exact ⟨u++v, by simp [hu,hv], by rw [run_append, hq, ok]⟩

theorem join_hits (a : Hits step s n q) (b : Hits step q m z) :
    Hits step s (n+m) z := by
  obtain ⟨u,hu,hq⟩ := a
  obtain ⟨v,hv,ok⟩ := b
  exact ⟨u++v, by simp [hu,hv], by rw [run_append, hq, ok]⟩

structure First (step : S → Bool → S) (win : S → Bool) (s : S) (d : Nat) : Prop where
  existsWord : Wins step win s d
  minimal : ∀ n, Wins step win s n → d ≤ n

/-- A live state at layer i has both a prefix and an exact completion. -/
def Live (step : S → Bool → S) (win : S → Bool) (s : S) (d i : Nat) (q : S) :=
  Hits step s i q ∧ ∃ j, i+j = d ∧ Wins step win q j

def Before (step : S → Bool → S) (win : S → Bool) (s : S) (d : Nat) (q : S) :=
  ∃ i, i < d ∧ Live step win s d i q

theorem live_exists (ok : Wins step win s d) (hi : i ≤ d) :
    ∃ q, Live step win s d i q := by
  obtain ⟨w,len,hit⟩ := ok
  refine ⟨run step s (w.take i), ⟨w.take i,?_,rfl⟩, d-i, by omega,
    w.drop i, by simp [len], ?_⟩
  · rw [List.length_take, len]; omega
  · rw [← run_append, List.take_append_drop, hit]

theorem layer_distance (best : First step win s d) (live : Live step win s d i q)
    (reach : Hits step s j q) : i ≤ j := by
  obtain ⟨_,k,h,ok⟩ := live
  have := best.minimal _ (join reach ok)
  omega

theorem disjoint_layers (best : First step win s d)
    (a : Live step win s d i q) (b : Live step win s d j q) : i = j :=
  Nat.le_antisymm (layer_distance best a b.1) (layer_distance best b a.1)

theorem before_not_goal (best : First step win s d) (early : Before step win s d q) :
    win q = false := by
  obtain ⟨i,hi,⟨w,len,hit⟩,_⟩ := early
  cases h : win q with
  | false => rfl
  | true =>
    have := best.minimal i ⟨w,len,by rw [hit,h]⟩
    omega

def Cut (step : S → Bool → S) (win : S → Bool) (s : S) (d i : Nat) (q : S) :=
  Live step win s d i q ∧ ∀ z, Live step win s d i z → z = q

theorem prepend (b : Bool) (hit : Hits step (step s b) i q) : Hits step s (i+1) q := by
  obtain ⟨w,len,e⟩ := hit
  exact ⟨b::w, by simp [len], e⟩

section
variable [DecidableEq S]

/-- No division by prefix counts. Both outgoing letters contribute
    even when they lead to the same successor. -/
theorem factor (through : ∀ y, Hits step s n y → Wins step win y m → y = q) :
    countIf step win (n+m) s = count step q n s * countIf step win m q := by
  unfold count
  induction n generalizing s with
  | zero =>
    by_cases eq : s = q
    · subst s; simp [single,countIf]
    have cant : ¬ Wins step win s m :=
      fun finish => eq (through s ⟨[],rfl,rfl⟩ finish)
    have zero : countIf step win m s = 0 := by
      have no := mt positive.mp cant
      omega
    simp [countIf, single, eq, zero]
  | succ n ih =>
    simp only [Nat.succ_add, countIf, Nat.add_mul]
    rw [ih (s := step s false) (fun y hit => through y (prepend false hit)),
        ih (s := step s true) (fun y hit => through y (prepend true hit))]

theorem cut_count (cut : Cut step win s (n+m) n q) :
    countIf step win (n+m) s = count step q n s * countIf step win m q :=
  factor (fun y reach suffix => cut.2 y ⟨reach,m,rfl,suffix⟩)

theorem split_shortest (best : First step win s (n+m))
    (a : Hits step s n q) (b : Wins step win q m) :
    First step (single q) s n ∧ First step win q m := by
  refine ⟨⟨hits_single.mpr a,?_⟩, ⟨b,?_⟩⟩
  · intro i p
    have := best.minimal _ (join (hits_single.mp p) b)
    omega
  · intro j p
    have := best.minimal _ (join a p)
    omega

theorem lift_left (b : Wins step win q m) (early : Before step (single q) s n x) :
    ∃ i, i < n ∧ Live step win s (n+m) i x := by
  obtain ⟨i,hi,reach,j,len,finish⟩ := early
  exact ⟨i,hi,reach,j+m,by omega,join (hits_single.mp finish) b⟩

end

theorem lift_right (a : Hits step s n q) (early : Before step win q m x) :
    ∃ i, n ≤ i ∧ i < n+m ∧ Live step win s (n+m) i x := by
  obtain ⟨i,hi,reach,j,len,finish⟩ := early
  exact ⟨n+i, by omega, by omega,join_hits a reach,j,by omega,finish⟩


def NoCut (step : S → Bool → S) (win : S → Bool) (s : S) (d : Nat) :=
  ∀ i, 0 < i → i < d → ∀ q, ¬ Cut step win s d i q

theorem wide_layer (best : First step win s d) (none : NoCut step win s d)
    (hi : 0 < i) (hd : i < d) :
    ∃ a b, a ≠ b ∧ Live step win s d i a ∧ Live step win s d i b := by
  obtain ⟨x,hx⟩ := live_exists best.existsWord (Nat.le_of_lt hd)
  apply Classical.byContradiction
  intro noPair
  apply none i hi hd x
  refine ⟨hx,?_⟩
  intro y hy
  exact Classical.byContradiction (fun ne => noPair ⟨y,x,ne,hy,hx⟩)

/-- One live state at zero, two at each positive preterminal depth
    in a segment with no internal singleton. The list is a witness,
    not a requirement that every such layer has size exactly two. -/
theorem wide_list (best : First step win s d) (none : NoCut step win s d)
    (h : n ≤ d) :
    ∃ xs : List S, xs.Nodup ∧ xs.length = n+(n-1) ∧
      ∀ x ∈ xs, ∃ i, i < n ∧ Live step win s d i x := by
  induction n with
  | zero => exact ⟨[],by simp, rfl,by simp⟩
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      obtain ⟨x,hx⟩ := live_exists best.existsWord (Nat.zero_le _)
      exact ⟨[x], by simp, rfl, by
        intro y hy
        have eq : y = x := by simpa using hy
        subst y
        exact ⟨0,by omega,hx⟩⟩
    obtain ⟨xs,nd,size,atLayer⟩ := ih (by omega)
    obtain ⟨a,b,ne,ha,hb⟩ := wide_layer best none (by omega) h
    have new : ∀ x, Live step win s d n x → x ∉ xs := by
      intro x hx mem
      obtain ⟨i,hi,live⟩ := atLayer x mem
      have := disjoint_layers best hx live
      omega
    refine ⟨a::b::xs, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, ne, new a ha, new b hb, nd]
    · simp only [List.length_cons]; omega
    · intro x mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | old
      · exact ⟨n,by omega,ha⟩
      · exact ⟨n,by omega,hb⟩
      · obtain ⟨i,hi,live⟩ := atLayer x old
        exact ⟨i,by omega,live⟩

def width (k : Nat) := if k ≤ 1 then 0 else (k-1).log2 + 1

def product : List Nat → Nat
  | [] => 1
  | k::ks => k * product ks

def space : List Nat → Nat
  | [] => 0
  | k::ks => width k + space ks

def overhead : List Nat → Nat
  | [] => 0
  | k::ks => (width k - 1) + overhead ks

def feasible (d K : Nat) (ks : List Nat) :=
  (∀ k ∈ ks, 2 ≤ k) ∧ product ks = K ∧ space ks ≤ d

theorem width_iff (hk : 2 ≤ K) : width K ≤ n ↔ K ≤ 2^n := by
  have h := Nat.log2_lt (n := K-1) (k := n) (by omega)
  rw [width, if_neg (by omega)]
  omega

theorem one_block (positive : 0 < K) (cap : K ≤ 2^d) :
    ∃ ks, feasible d K ks ∧ overhead ks ≤ d-1 := by
  by_cases only : K = 1
  · subst K
    exact ⟨[], by simp [feasible, product, space], Nat.zero_le _⟩
  have hk : 2 ≤ K := by omega
  have size := (width_iff hk).mpr cap
  exact ⟨[K], by simp [feasible, product, space,hk,size],
    by simp only [overhead]; omega⟩

theorem combine (a b : List Nat) :
    product (a++b) = product a * product b ∧
    space (a++b) = space a + space b ∧
    overhead (a++b) = overhead a + overhead b := by
  induction a with
  | nil => simp [product, space, overhead]
  | cons k ks ih =>
    obtain ⟨p,s,h⟩ := ih
    simp [product, space, overhead, p, s, h, Nat.mul_assoc, Nat.add_assoc]

theorem combine_feasible {K₁ K₂ : Nat} {a b : List Nat}
    (ha : feasible n K₁ a) (hb : feasible m K₂ b) :
    feasible (n+m) (K₁*K₂) (a++b) := by
  obtain ⟨p,g,_⟩ := combine a b
  exact ⟨List.forall_mem_append.mpr ⟨ha.1,hb.1⟩, by rw [p,ha.2.1,hb.2.1],
    by rw [g]; exact Nat.add_le_add ha.2.2 hb.2.2⟩

/-- A factorization and a duplicate-free list paying for its positions
    and overhead, excluding the segment endpoint. -/
def Certificate (step : S → Bool → S) (win : S → Bool) (s : S) (d : Nat) :=
  ∃ ks xs, feasible d (countIf step win d s) ks ∧
    (xs : List S).Nodup ∧ d + overhead ks ≤ xs.length ∧
    ∀ q ∈ xs, Before step win s d q

theorem unsplit (best : First step win s d) (none : NoCut step win s d) :
    Certificate step win s d := by
  obtain ⟨ks,plan,cost⟩ := one_block (positive.mpr best.existsWord) (capacity step win d s)
  obtain ⟨xs,nd,size,live⟩ := wide_list best none (Nat.le_refl _)
  exact ⟨ks,xs,plan,nd,by omega,live⟩

section
variable [DecidableEq S]

theorem splice (best : First step win s (n+m)) (cut : Cut step win s (n+m) n q)
    (a : Hits step s n q) (b : Wins step win q m)
    (left : Certificate step (single q) s n) (right : Certificate step win q m) :
    Certificate step win s (n+m) := by
  obtain ⟨ks,xs,lplan,lnd,lsize,llive⟩ := left
  obtain ⟨js,ys,rplan,rnd,rsize,rlive⟩ := right
  refine ⟨ks++js,xs++ys,?_,?_,?_,?_⟩
  · rw [cut_count cut]
    exact combine_feasible lplan rplan
  · apply List.pairwise_append.mpr
    refine ⟨lnd,rnd,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨i,hi,pi⟩ := lift_left b (llive x hx)
    obtain ⟨j,hj,_,pj⟩ := lift_right a (rlive x hy)
    have := disjoint_layers best pi pj
    omega
  · rw [List.length_append, (combine ks js).2.2]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨i,hi,pi⟩ := lift_left b (llive x h)
      exact ⟨i, by omega, pi⟩
    · obtain ⟨j,_,hj,pj⟩ := lift_right a (rlive x h)
      exact ⟨j,hj,pj⟩

theorem decompose (best : First step win s d) : Certificate step win s d := by
  induction d using Nat.strongRecOn generalizing s win with
  | ind d ih =>
    by_cases has : ∃ i q, 0 < i ∧ i < d ∧ Cut step win s d i q
    · obtain ⟨i,q,hi,hd,cut⟩ := has
      obtain ⟨a,j,e,b⟩ := cut.1
      subst d
      obtain ⟨p,u⟩ := split_shortest best a b
      exact splice best cut a b (ih i hd p) (ih j (by omega) u)
    · exact unsplit best (fun i hi hd q c => has ⟨i,q,hi,hd,c⟩)

/-- Cardinality comparison needs no library for finite sets. The
    target enumeration may even repeat states. -/
theorem fit_in_list {xs pool : List S} (nd : xs.Nodup) (cover : ∀ q ∈ xs, q ∈ pool) :
    xs.length ≤ pool.length := by
  induction xs generalizing pool with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := cover q (by simp)
    have next : ∀ x ∈ qs, x ∈ pool.erase q := by
      intro x hx
      have ne : x ≠ q := by intro eq; subst x; exact fresh hx
      exact (List.mem_erase_of_ne ne).mpr (cover x (List.mem_cons.mpr (Or.inr hx)))
    have enough := ih tail next
    rw [List.length_erase_of_mem mem] at enough
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- Select a final state as well as the states charged by decompose. -/
theorem live_certificate (best : First step win s d) :
    ∃ ks xs, feasible d (countIf step win d s) ks ∧
      (xs : List S).Nodup ∧ d+1+overhead ks ≤ xs.length ∧
      ∀ q ∈ xs, ∃ i, Live step win s d i q := by
  obtain ⟨ks,xs,plan,nd,size,live⟩ := decompose best
  obtain ⟨w,len,ends⟩ := best.existsWord
  have fresh : run step s w ∉ xs := by
    intro mem
    have bad := before_not_goal best (live _ mem)
    rw [ends] at bad
    contradiction
  refine ⟨ks,run step s w :: xs,plan,List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
  · rw [List.length_cons]; omega
  · intro q h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨d,⟨w,len,rfl⟩,0,rfl,[],rfl,ends⟩
    · obtain ⟨i,_,p⟩ := live _ old
      exact ⟨i,p⟩

theorem live_lower (best : First step win s d) (pool : List S)
    (cover : ∀ q i, Live step win s d i q → q ∈ pool) :
    ∃ ks, feasible d (countIf step win d s) ks ∧ d+1+overhead ks ≤ pool.length := by
  obtain ⟨ks,xs,plan,nd,size,live⟩ := live_certificate best
  refine ⟨ks,plan,Nat.le_trans size (fit_in_list nd ?_)⟩
  intro q h
  obtain ⟨i,p⟩ := live q h
  exact cover q i p
end

/-! A finite optimizer independent of the physical realizations. Its
    search lists all ordered multiplicative partitions of K with at
    most d parts. The divisibility check comes before recursion. -/

def unitPlans (K : Nat) : List (List Nat) := if K = 1 then [[]] else []

def candidates : Nat → Nat → List (List Nat)
  | 0, K => unitPlans K
  | h+1, K =>
    unitPlans K ++ (List.range (K+1)).bind fun k =>
      if 2 ≤ k ∧ k ∣ K then (candidates h (K/k)).map (k :: ·) else []

def plans (d K : Nat) :=
  (candidates d K).filter (fun ks => decide (space ks ≤ d))

theorem width_pos (hk : 2 ≤ K) : 1 ≤ width K := by
  rw [width, if_neg (by omega)]
  omega

theorem plan_size (ks : List Nat) (ok : ∀ k ∈ ks, 2 ≤ k) :
    0 < product ks ∧ ks.length ≤ space ks ∧ space ks = overhead ks + ks.length := by
  induction ks with
  | nil => simp [product, space, overhead]
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    obtain ⟨p,h,e⟩ := ih b
    have := width_pos a
    simp only [product, space, overhead, List.length_cons]
    exact ⟨Nat.mul_pos (by omega) p,by omega,by omega⟩

private theorem unit_iff {ks : List Nat} :
    ks ∈ unitPlans K ↔ ks = [] ∧ K = 1 := by
  unfold unitPlans
  split <;> simp_all

theorem candidate_iff {ks : List Nat} :
    ks ∈ candidates n K ↔ ks.length ≤ n ∧ (∀ k ∈ ks, 2 ≤ k) ∧ product ks = K := by
  induction n generalizing ks K with
  | zero =>
    cases ks <;> simp [candidates, unit_iff, product]
    exact eq_comm
  | succ n ih =>
    rw [candidates, List.mem_append, unit_iff, List.mem_bind]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨k,_,inside⟩)
      · simp [product]
      by_cases good : 2 ≤ k ∧ k ∣ K
      · rw [if_pos good] at inside
        obtain ⟨rest,mem,rfl⟩ := List.mem_map.mp inside
        obtain ⟨len,valid,eq⟩ := ih.mp mem
        refine ⟨by simp [len],List.forall_mem_cons.mpr ⟨good.1,valid⟩,?_⟩
        rw [product, eq, Nat.mul_comm, Nat.div_mul_cancel good.2]
      · simp [good] at inside
    · rintro ⟨len,valid,eq⟩
      cases ks with
      | nil => exact Or.inl ⟨rfl,eq.symm⟩
      | cons k ks =>
        obtain ⟨large,rest⟩ := List.forall_mem_cons.mp valid
        have pos := (plan_size ks rest).1
        rw [product] at eq
        subst K
        refine Or.inr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_mul_of_pos_right k pos)),?_⟩
        rw [if_pos (And.intro large (Nat.dvd_mul_right _ _)),
            Nat.mul_div_cancel_left _ (by omega)]
        exact List.mem_map.mpr ⟨ks,ih.mpr ⟨by simp at len; exact len,rest,rfl⟩,rfl⟩

theorem plans_iff {ks : List Nat} : ks ∈ plans d K ↔ feasible d K ks := by
  simp only [plans,List.mem_filter,candidate_iff,decide_eq_true_eq]
  constructor
  · exact fun ⟨⟨_,valid,eq⟩,room⟩ => ⟨valid,eq,room⟩
  · rintro ⟨valid,eq,room⟩
    exact ⟨⟨Nat.le_trans (plan_size ks valid).2.1 room,valid,eq⟩,room⟩

def improve : List Nat → List (List Nat) → List Nat
  | a, [] => a
  | a, b::bs => improve (if overhead a ≤ overhead b then a else b) bs

theorem improve_spec (a : List Nat) (bs : List (List Nat)) :
    improve a bs ∈ a::bs ∧ ∀ y ∈ a::bs, overhead (improve a bs) ≤ overhead y := by
  induction bs generalizing a with
  | nil => simp [improve]
  | cons b bs ih =>
    let first := if overhead a ≤ overhead b then a else b
    obtain ⟨mem,h⟩ := ih first
    have best := h first (by simp)
    have pair : overhead first ≤ overhead a ∧ overhead first ≤ overhead b := by
      dsimp only [first]
      split <;> omega
    rw [improve]
    change improve first bs ∈ _ ∧ ∀ y ∈ _, overhead (improve first bs) ≤ overhead y
    constructor
    · rcases List.mem_cons.mp mem with e | old
      · rw [e]
        dsimp only [first]
        split <;> simp
      · simp [old]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | old
      · exact Nat.le_trans best pair.1
      · exact Nat.le_trans best pair.2
      · exact h y (List.mem_cons.mpr (Or.inr old))

/-- On the prescribed range the first case is unreachable. -/
def solve (d K : Nat) :=
  match plans d K with
  | [] => []
  | a::bs => improve a bs

def size (d K : Nat) := d+1+overhead (solve d K)

theorem optimum (positive : 0 < K) (cap : K ≤ 2^d) :
    feasible d K (solve d K) ∧
    ∀ ks, feasible d K ks → overhead (solve d K) ≤ overhead ks := by
  obtain ⟨ks,valid,_⟩ := one_block positive cap
  have mem := plans_iff.mpr valid
  unfold solve
  cases e : plans d K with
  | nil => simp [e] at mem
  | cons a bs =>
    obtain ⟨inside,le⟩ := improve_spec a bs
    refine ⟨plans_iff.mp (by rw [e]; exact inside),?_⟩
    intro other good
    exact le other (by rw [← e]; exact plans_iff.mpr good)

theorem minimum_formula (positive : 0 < K) (cap : K ≤ 2^d) :
    (∃ ks, feasible d K ks ∧ size d K = d+1+overhead ks) ∧
    ∀ ks, feasible d K ks → size d K ≤ d+1+overhead ks := by
  obtain ⟨ok,least⟩ := optimum positive cap
  exact ⟨⟨_,ok,rfl⟩, fun ks good => Nat.add_le_add_left (least ks good) _⟩

theorem minimum_lower [DecidableEq S] (best : First step win s d)
    (pool : List S) (cover : ∀ q i, Live step win s d i q → q ∈ pool) :
    size d (countIf step win d s) ≤ pool.length := by
  obtain ⟨ks,good,small⟩ := live_lower best pool cover
  have bound := minimum_formula (positive.mpr best.existsWord) (capacity step win d s)
  exact Nat.le_trans (bound.2 ks good) small

theorem machine_lower [DecidableEq S] (step : S → Bool → S) (s z : S)
    (states : List S) (cover : ∀ q, q ∈ states)
    (wins : count step z d s = K) (pos : 0 < K)
    (earlier : ∀ n, n < d → count step z n s = 0) :
    size d K ≤ states.length := by
  have p : 0 < countIf step (single z) d s := by
    change 0 < count step z d s
    omega
  have best : First step (single z) s d := by
    refine ⟨positive.mp p, ?_⟩
    intro n ok
    have h : 0 < count step z n s := positive.mpr ok
    by_cases less : n < d
    · rw [earlier n less] at h; omega
    · omega
  rw [← wins]
  exact minimum_lower best states (fun q _ _ => cover q)

/-- A complete recognizer for a single length needs a dead state in
    addition to the live certificate. Read one bit past an accepting
    word. No continuation from there can ever be accepted. -/
theorem recognizer_lower [DecidableEq S] (states : List S) (cover : ∀ q, q ∈ states)
    (p : 0 < countIf step win d s)
    (other : ∀ n, n ≠ d → countIf step win n s = 0) :
    size d (countIf step win d s) + 1 ≤ states.length := by
  have unique : ∀ n, Wins step win s n → n = d := by
    intro n ok
    by_cases eq : n = d
    · exact eq
    have h := positive.mpr ok
    rw [other n eq] at h
    omega
  have best : First step win s d :=
    ⟨positive.mp p,fun n ok => Nat.le_of_eq (unique n ok).symm⟩
  obtain ⟨ks,xs,good,nd,len,live⟩ := live_certificate best
  have price := (minimum_formula p (capacity step win d s)).2 ks good
  obtain ⟨w,hw,_⟩ := best.existsWord
  let dead := run step s (w++[false])
  have hit : Hits step s (d+1) dead := ⟨_,by simp [hw],rfl⟩
  have fresh : dead ∉ xs := by
    intro mem
    obtain ⟨_,_,j,_,ok⟩ := live _ mem
    have := unique _ (join hit ok)
    omega
  have le := fit_in_list (List.nodup_cons.mpr ⟨fresh,nd⟩) (pool := states) (fun q _ => cover q)
  rw [List.length_cons] at le
  omega


private theorem width_eq {k n : Nat} (hk : 2 ≤ k) (lo : 2^n < k)
    (hi : k ≤ 2^(n+1)) : width k = n+1 := by
  have a := (width_iff hk).mpr hi
  have b := (width_iff (n := n) hk).mp
  omega

theorem nine_minimum : solve 4 9 = [3,3] ∧ size 4 9 = 7 := by
  have three : width 3 = 2 := width_eq (n := 1) (by decide) (by decide) (by decide)
  have nine : width 9 = 4 := width_eq (n := 3) (by decide) (by decide) (by decide)
  have cs : candidates 4 9 = [[3,3],[9]] := by decide
  simp [size, solve, plans, cs, space, three, nine, improve, overhead]

theorem length_trade : size 4 15 = 8 ∧ size 5 15 = 9 := by
  have three : width 3 = 2 := width_eq (n := 1) (by decide) (by decide) (by decide)
  have five : width 5 = 3 := width_eq (n := 2) (by decide) (by decide) (by decide)
  have fifteen : width 15 = 4 := width_eq (n := 3) (by decide) (by decide) (by decide)
  have xs : candidates 4 15 = [[3,5],[5,3],[15]] := by decide
  have ys : candidates 5 15 = [[3,5],[5,3],[15]] := by decide
  simp [size, solve, plans, xs, ys, space, three, five, fifteen, improve, overhead]

theorem length_tie : size 5 27 = 10 ∧ size 6 27 = 10 := by
  have three : width 3 = 2 := width_eq (n := 1) (by decide) (by decide) (by decide)
  have nine : width 9 = 4 := width_eq (n := 3) (by decide) (by decide) (by decide)
  have whole : width 27 = 5 := width_eq (n := 4) (by decide) (by decide) (by decide)
  have xs : candidates 5 27 = [[3,3,3],[3,9],[9,3],[27]] := by decide
  have ys : candidates 6 27 = [[3,3,3],[3,9],[9,3],[27]] := by decide
  simp [size, solve, plans, xs, ys, space, three, nine, whole, improve, overhead]

def twos : Nat → List Nat
  | 0 => []
  | n+1 => 2 :: twos n

theorem twos_spec (n : Nat) :
    (∀ k ∈ twos n, 2 ≤ k) ∧ product (twos n) = 2^n ∧
    space (twos n) = n ∧ overhead (twos n) = 0 := by
  have two : width 2 = 1 := width_eq (n := 0) (by decide) (by decide) (by decide)
  induction n with
  | zero => simp [twos, product, space, overhead]
  | succ n ih =>
    obtain ⟨valid,p,s,o⟩ := ih
    rw [twos]
    refine ⟨List.forall_mem_cons.mpr ⟨Nat.le_refl _,valid⟩, ?_, ?_, ?_⟩
    · rw [product,p,Nat.pow_succ,Nat.mul_comm]
    · rw [space,s,two]; omega
    · rw [overhead,o,two]

theorem zero_cost (ks : List Nat) (valid : ∀ k ∈ ks, 2 ≤ k) (zero : overhead ks = 0) :
    product ks = 2^ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp valid
    rw [overhead] at zero
    have small := (width_iff (n := 1) a).mp (by omega)
    have eq : k = 2 := by simp at small; omega
    rw [product,eq,ih b (by omega),List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem baseline_iff (pos : 0 < K) (cap : K ≤ 2^d) :
    size d K = d+1 ↔ ∃ n, n ≤ d ∧ K = 2^n := by
  obtain ⟨⟨valid,p,s⟩,least⟩ := optimum pos cap
  unfold size
  constructor
  · intro base
    exact ⟨_,Nat.le_trans (plan_size _ valid).2.1 s,
      p.symm.trans (zero_cost _ valid (by omega))⟩
  · rintro ⟨n,le,eq⟩
    obtain ⟨a,b,c,e⟩ := twos_spec n
    have := least (twos n) ⟨a,b.trans eq.symm,by omega⟩
    omega

/-- For a prime number of solutions no nontrivial split is possible. -/
theorem prime_size (large : 2 ≤ K) (cap : K ≤ 2^d)
    (prime : ∀ a b : Nat, a*b = K → a = 1 ∨ b = 1) :
    size d K = d+1+(width K-1) := by
  obtain ⟨valid,p,_⟩ := (optimum (by omega) cap).1
  unfold size
  cases h : solve d K with
  | nil =>
    rw [h,product] at p
    omega
  | cons k ks =>
    rw [h,product] at p
    rw [h] at valid
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp valid
    have rest : product ks = 1 := by have := prime _ _ p; omega
    cases ks with
    | nil =>
      simp only [product,Nat.mul_one] at p
      simp [overhead,p]
    | cons x xs =>
      obtain ⟨xlo,xsok⟩ := List.forall_mem_cons.mp b
      have big := Nat.le_mul_of_pos_right x (plan_size xs xsok).1
      rw [product] at rest
      omega

/-- Every state of a size-optimal machine occurs on a shortest win.
    Removing one absent state from the live cover would beat the bound. -/
theorem every_state_live [DecidableEq S] (best : First step win s d)
    (states : List S) (cover : ∀ q, q ∈ states)
    (optimal : states.length = size d (countIf step win d s)) (q : S) :
    ∃ i, Live step win s d i q := by
  apply Classical.byContradiction
  intro absent
  have bound := minimum_lower best (states.erase q) (by
    intro x i live
    have ne : x ≠ q := by intro eq; subst x; exact absent ⟨i,live⟩
    exact (List.mem_erase_of_ne ne).mpr (cover x))
  rw [List.length_erase_of_mem (cover q)] at bound
  have := List.length_pos_of_mem (cover q)
  omega

/-- Padding costs at most one state. A change in feasible factorizations
    can lower the optimized overhead. -/
theorem padding (pos : 0 < K) (cap : K ≤ 2^d) :
    size (d+1) K ≤ size d K + 1 := by
  have next : K ≤ 2^(d+1) := Nat.le_trans cap
    (Nat.pow_le_pow_right (show 2 > 0 by decide) (Nat.le_succ d))
  obtain ⟨a,b,c⟩ := (optimum pos cap).1
  have := (optimum pos next).2 (solve d K) ⟨a,b,by omega⟩
  unfold size
  omega

end BlockSize
