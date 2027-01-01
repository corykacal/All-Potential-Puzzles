/-!
Join the lower bound to the executable board constructor.
Prepend BlockSize.lean and then BlockBuild.lean, omitting the second
prelude and import Init. Check the concatenation by lean -j1 --stdin.
-/

namespace BlockMinimum

open BlockSize
open BlockBuild (Board)

variable {S : Type} {d K : Nat}

theorem run_agrees (step : S → Bool → S) (s : S) (w : Word) :
    BlockSize.run step s w = BlockBuild.run step s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (step s b)

theorem count_agrees [DecidableEq S] (step : S → Bool → S) (goal : S)
    (n : Nat) (s : S) :
    BlockSize.count step goal n s = BlockBuild.count step goal n s := by
  unfold BlockSize.count
  induction n generalizing s with
  | zero =>
    by_cases eq : goal = s
    · subst s; simp [countIf, single, BlockBuild.count]
    · simp [countIf, single, BlockBuild.count, eq, Ne.symm eq]
  | succ n ih => rw [countIf, BlockBuild.count, ih, ih]

theorem plan_agrees (ks : List Nat) :
    product ks = BlockBuild.product ks ∧ space ks = BlockBuild.space ks ∧
      overhead ks = BlockBuild.overhead ks := by
  induction ks with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons k _ ih =>
    obtain ⟨p,s,o⟩ := ih
    simp [product, BlockBuild.product, space, BlockBuild.space,
      overhead, BlockBuild.overhead, p, s, o, width, BlockBuild.width]

theorem feasible_agrees (ks : List Nat) :
    feasible d K ks ↔ BlockBuild.feasible d K ks := by
  unfold feasible BlockBuild.feasible
  rw [(plan_agrees ks).1,(plan_agrees ks).2.1]

def design (d K : Nat) (pos : 0 < K) (cap : K ≤ 2^d) : Board :=
  BlockBuild.build d K (solve d K) ((feasible_agrees _).mp (optimum pos cap).1)

theorem design_spec (pos : 0 < K) (cap : K ≤ 2^d) :
    let B := design d K pos cap
    B.depth = d ∧ B.size = size d K ∧ B.ways = K := by
  have result := BlockBuild.build_spec d K (solve d K)
    ((feasible_agrees _).mp (optimum pos cap).1)
  unfold size
  rw [(plan_agrees (solve d K)).2.2]
  exact result

/-- The physical interface here is a finite board with two choices at
    each state. Each shortest successful word contributes once. -/
structure Specification (B : Board) (d K : Nat) : Prop where
  length : B.depth = d
  size_eq : B.size = size d K
  ways : count B.step B.goal d B.start = K
  exact : (winners B.step (single B.goal) d B.start).length = K
  earliest : ∀ n, n < d → count B.step B.goal n B.start = 0
  recovery : ∀ s, ∃ w, run B.step s w = B.start
  narrow : ∀ i, ∃ a b, ∀ s, Live B.step (single B.goal) B.start d i s →
    s = a ∨ s = b

theorem attain (pos : 0 < K) (cap : K ≤ 2^d) : Specification (design d K pos cap) d K := by
  let B := design d K pos cap
  have data : B.depth = d ∧ B.size = size d K ∧ B.ways = K := design_spec pos cap
  obtain ⟨depth,sz,num⟩ := data
  have bill : count B.step B.goal d B.start = K := by
    rw [count_agrees, ← depth, B.exact_count, num]
  refine ⟨depth,sz,bill,?_,?_,?_,?_⟩
  · rw [explicit_count]
    exact bill
  · intro n hn
    rw [count_agrees]
    exact B.no_shorter n (by omega)
  · intro s
    obtain ⟨w,h⟩ := B.recover s
    exact ⟨w, (run_agrees _ _ _).trans h⟩
  · intro i
    obtain ⟨a,b,width⟩ := B.live_width i
    refine ⟨a,b,?_⟩
    rintro s ⟨⟨p,lp,hp⟩,j,len,ok⟩
    obtain ⟨q,lq,hq⟩ := hits_single.mp ok
    have pre : BlockBuild.run B.step B.start p = s :=
      (run_agrees _ _ _).symm.trans hp
    have post : BlockBuild.run B.step s q = B.goal :=
      (run_agrees _ _ _).symm.trans hq
    have h := width p q lp (by rw [List.length_append,lp,lq,len,depth])
      (by rw [BlockBuild.run_append,pre,post])
    rw [pre] at h
    exact h

/-- Exact optimum across all finite deterministic binary machines,
    including competitors with arbitrary goal sets or extra dead states.
    No assumption of recovery or narrow layers is imposed on competitors. -/
theorem minimum (pos : 0 < K) (cap : K ≤ 2^d) :
    ∃ B : Board, Specification B d K ∧
      ∀ (S : Type) [DecidableEq S] (step : S → Bool → S) (win : S → Bool) (s : S)
        (states : List S), (∀ q, q ∈ states) → First step win s d →
        countIf step win d s = K → B.size ≤ states.length := by
  have spec := attain pos cap
  refine ⟨_,spec,?_⟩
  intro S _ step win s states cover first num
  rw [spec.size_eq, ← num]
  exact minimum_lower first states (fun q _ _ => cover q)

/-! Changing restart transitions to a rejecting sink gives the exact
    block-language version, with one additional state. -/

namespace Sink
variable (B : Board)

def step : Option B.S → Bool → Option B.S
  | none, _ => none
  | some s, b => B.edge s b

def states := none :: B.states.map some

theorem pooled : (states B).length = B.size + 1 ∧ (states B).Nodup ∧
    ∀ q, q ∈ states B := by
  refine ⟨by simp [states, Board.size], List.nodup_cons.mpr ⟨?_,?_⟩, ?_⟩
  · simp
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (Option.some.inj eq)) B.distinct
  · intro q
    cases q <;> simp [states, B.listed]

theorem dead (n : Nat) : countIf (step B) (single (some B.goal)) n none = 0 := by
  induction n with
  | zero => simp [countIf, single]
  | succ n ih => simp [countIf, step, ih]

theorem exact_count (n : Nat) (s : B.S) :
    countIf (step B) (single (some B.goal)) n (some s) =
      if B.rank s = n then B.mass s else 0 := by
  induction n generalizing s with
  | zero =>
    by_cases done : B.goal = s
    · subst s
      simp [countIf, single, B.last, (B.low _).mpr rfl]
    · have nz : B.rank s ≠ 0 := fun e => done ((B.low s).mp e)
      simp [countIf, single, Ne.symm done, nz]
  | succ n ih =>
    have child (b : Bool) :
        countIf (step B) (single (some B.goal)) n (step B (some s) b) =
          if B.rank s = n+1 then BlockBuild.value B.mass (B.edge s b) else 0 := by
      rw [step]
      cases h : B.edge s b with
      | none => simp [dead, BlockBuild.value]
      | some t =>
        have falls := B.drops s b t h
        simp [ih, falls, BlockBuild.value]
    rw [countIf, child, child]
    by_cases done : B.goal = s
    · simp [(B.low s).mpr done]
    · rw [B.split s done]
      split <;> rfl
end Sink

/-- The exact recognizer size is one more than the shortest-win size. -/
theorem recognizer_minimum (pos : 0 < K) (cap : K ≤ 2^d) :
    ∃ B : Board, (Sink.states B).length = size d K + 1 ∧
      (Sink.states B).Nodup ∧ (∀ q, q ∈ Sink.states B) ∧
      (∀ n, count (Sink.step B) (some B.goal) n (some B.start) =
        if d = n then K else 0) ∧
      ∀ (S : Type) [DecidableEq S] (step : S → Bool → S) (win : S → Bool) (s : S)
        (states : List S), (∀ q, q ∈ states) →
        countIf step win d s = K → (∀ n, n ≠ d → countIf step win n s = 0) →
        (Sink.states B).length ≤ states.length := by
  let B := design d K pos cap
  have data : B.depth = d ∧ B.size = size d K ∧ B.ways = K := design_spec pos cap
  obtain ⟨depth,sz,num⟩ := data
  obtain ⟨len,nd,cover⟩ := Sink.pooled B
  rw [sz] at len
  refine ⟨B,len,nd,cover,?_,?_⟩
  · intro n
    unfold Board.depth at depth
    unfold Board.ways at num
    rw [count, Sink.exact_count, depth, num]
  · intro S _ step win s states allStates countK others
    rw [len, ← countK]
    exact recognizer_lower states allStates (by omega) others

end BlockMinimum
