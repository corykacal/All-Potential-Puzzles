prelude
import Init

/-!
Transfer from a passing string to integer-budget observations (orbit_gate.md).

S ranges over nonempty source strings, W over legal reduced crossing words.
Each word has its own common denominator for the pair of nonnegative costs.
The denominator can grow without bound with the word. We assume the
geometric cost and repetition laws. No global mesh is required.

The last section composes actual finite register programs, conditional on
a clean compiler and source hardness. It does not mechanize the compiler,
the undecidability theorem for probabilistic automata or the identification
of affordable words with connected components of real motions.
-/

namespace OrbitTransfer

variable {S W : Type}

/-- The two costs are old / scale and new / scale. -/
structure Bill where
  old : Nat
  new : Nat
  scale : Nat
  pos : 0 < scale

def Empty (passes : S → Prop) := ∀ s, ¬ passes s

/-- Every passing block saves at least p/q per copy, for any positive
    even number 2*n of copies joined at the common opening. Membership
    in W includes legality and the prescribed endpoints. -/
structure Laws (passes : S → Prop) (bill : W → Bill) : Prop where
  dominates : ∀ w, (bill w).new ≤ (bill w).old
  agrees : Empty passes → ∀ w, (bill w).old = (bill w).new
  joined : ∀ s, passes s → ∃ p q : Nat, 0 < p ∧ 0 < q ∧
    ∀ n : Nat, 0 < n → ∃ w : W,
      (bill w).new * q + (2*n*p) * (bill w).scale ≤ (bill w).old * q

variable {passes : S → Prop} {bill : W → Bill}

/-- More than k+1 units of saving on a single legal word. -/
theorem amplify (laws : Laws passes bill) {s : S} (ok : passes s) (k : Nat) :
    ∃ w, (bill w).new + (k+1) * (bill w).scale < (bill w).old := by
  obtain ⟨p,q,hp,hq,join⟩ := laws.joined s ok
  have hn : 0 < (k+1)*q := Nat.mul_pos (Nat.succ_pos k) hq
  obtain ⟨w, saved⟩ := join ((k+1)*q) hn
  refine ⟨w, ?_⟩
  have twice := Nat.mul_le_mul_left (2*((k+1)*q)) hp
  rw [Nat.mul_one] at twice
  have larger : (k+1)*q < 2*((k+1)*q)*p := by omega
  have jump := Nat.mul_lt_mul_of_pos_right larger (bill w).pos
  rw [Nat.mul_assoc (k+1) q, Nat.mul_comm q (bill w).scale,
      ← Nat.mul_assoc] at jump
  by_cases rev : (bill w).old ≤ (bill w).new + (k+1) * (bill w).scale
  · have upper := Nat.mul_le_mul_right q rev
    rw [Nat.add_mul] at upper
    omega
  · omega

def oldFits (a : Bill) (B : Nat) := a.old ≤ B*a.scale
def newFits (a : Bill) (B : Nat) := a.new ≤ B*a.scale

theorem separate (a : Bill) (k : Nat) (gap : a.new + (k+1)*a.scale < a.old) :
    ∃ B, ∀ j : Nat, j ≤ k → newFits a (B+j) ∧ ¬ oldFits a (B+j) := by
  refine ⟨a.new / a.scale + 1, ?_⟩
  intro j hj
  have div := Nat.div_add_mod a.new a.scale
  have rem := Nat.mod_lt a.new a.pos
  rw [Nat.mul_comm a.scale] at div
  have upper := Nat.mul_le_mul_right a.scale hj
  unfold oldFits newFits
  simp only [Nat.add_mul, Nat.one_mul] at gap ⊢
  omega

/-- One and the same word separates the devices throughout k+1
    consecutive integer budgets. Only the final budget is rounded. -/
theorem integer_window (laws : Laws passes bill) {s : S} (ok : passes s) (k : Nat) :
    ∃ w B, ∀ j : Nat, j ≤ k →
      newFits (bill w) (B+j) ∧ ¬ oldFits (bill w) (B+j) := by
  obtain ⟨w, gap⟩ := amplify laws ok k
  exact ⟨w, separate (bill w) k gap⟩

/-- A finite enumeration covering every affordable word, possibly with
    unaffordable extras. The rail length bound supplies such a list. -/
structure Census (bill : W → Bill) where
  pool : Nat → List W
  unique : ∀ B, (pool B).Nodup
  cover : ∀ B w, newFits (bill w) B → w ∈ pool B

def tally (P : W → Prop) [DecidablePred P] : List W → Nat
  | [] => 0
  | w :: ws => (if P w then 1 else 0) + tally P ws

section
variable {P Q : W → Prop} [DecidablePred P] [DecidablePred Q]

theorem tally_length (ws : List W) :
    tally P ws = (ws.filter (fun w => decide (P w))).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : P w <;> simp [tally, h, ih, Nat.add_comm]

theorem tally_mono (sub : ∀ w, P w → Q w) (ws : List W) :
    tally P ws ≤ tally Q ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons a ws ih =>
    apply Nat.add_le_add _ ih
    by_cases h : P a
    · simp [h, sub a h]
    · simp [h]

theorem tally_strict (sub : ∀ w, P w → Q w) {w : W} (extra : Q w ∧ ¬ P w)
    {ws : List W} (mem : w ∈ ws) : tally P ws < tally Q ws := by
  induction ws with
  | nil => simp at mem
  | cons a ws ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst a
      have tail := tally_mono sub ws
      simp only [tally, if_pos extra.1, if_neg extra.2]
      omega
    · have head := tally_mono sub [a]
      simp only [tally, Nat.add_zero] at head
      have tail := ih later
      simp only [tally]
      omega
end

instance (a : Bill) (B : Nat) : Decidable (oldFits a B) :=
  inferInstanceAs (Decidable (a.old ≤ B*a.scale))

instance (a : Bill) (B : Nat) : Decidable (newFits a B) :=
  inferInstanceAs (Decidable (a.new ≤ B*a.scale))

def oldCount (c : Census bill) (B : Nat) :=
  tally (fun w => oldFits (bill w) B) (c.pool B)

def newCount (c : Census bill) (B : Nat) :=
  tally (fun w => newFits (bill w) B) (c.pool B)

theorem inclusion (laws : Laws passes bill) (B : Nat) (w : W) :
    oldFits (bill w) B → newFits (bill w) B :=
  Nat.le_trans (laws.dominates w)

theorem count_window (laws : Laws passes bill) (c : Census bill)
    {s : S} (ok : passes s) (k : Nat) :
    ∃ B, ∀ j : Nat, j ≤ k → oldCount c (B+j) < newCount c (B+j) := by
  obtain ⟨w,B,win⟩ := integer_window laws ok k
  refine ⟨B, ?_⟩
  intro j hj
  exact tally_strict (inclusion laws (B+j)) (win j hj) (c.cover _ w (win j hj).1)

/-- With inclusion and finite support, equality of anonymous counts at
    each single budget already detects equality of the named sets there. -/
theorem count_iff (laws : Laws passes bill) (c : Census bill) (B : Nat) :
    oldCount c B = newCount c B ↔
      ∀ w, oldFits (bill w) B ↔ newFits (bill w) B := by
  constructor
  · intro eq w
    refine ⟨inclusion laws B w, ?_⟩
    intro cheap
    by_cases h : oldFits (bill w) B
    · exact h
    · have strict := tally_strict (inclusion laws B) ⟨cheap,h⟩ (c.cover B w cheap)
      exact False.elim ((Nat.ne_of_lt strict) eq)
  · intro h
    apply Nat.le_antisymm
    · exact tally_mono (inclusion laws B) _
    · exact tally_mono (fun w => (h w).mpr) _

/-- The very same word witnesses a run of strict count differences
    of any prescribed length, arbitrarily far out in the budget scale. -/
theorem paired_window (laws : Laws passes bill) (c : Census bill)
    {s : S} (ok : passes s) (start k : Nat) :
    ∃ w B, start ≤ B ∧ ∀ j : Nat, j ≤ k →
      newFits (bill w) (B+j) ∧ ¬ oldFits (bill w) (B+j) ∧
      oldCount c (B+j) < newCount c (B+j) := by
  obtain ⟨w,B,win⟩ := integer_window laws ok (start+k)
  refine ⟨w,B+start,by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc]
  have extra := win (start+j) (by omega)
  exact ⟨extra.1, extra.2, tally_strict (inclusion laws _) extra (c.cover _ w extra.1)⟩

def SameCost (bill : W → Bill) := ∀ w, (bill w).old = (bill w).new

def BoundedGap (bill : W → Bill) :=
  ∃ k : Nat, ∀ w, (bill w).old ≤ (bill w).new + k * (bill w).scale

def SameNamed (bill : W → Bill) :=
  ∀ B w, oldFits (bill w) B ↔ newFits (bill w) B

def SameCount (c : Census bill) := ∀ B, oldCount c B = newCount c B

def EventuallySame (c : Census bill) :=
  ∃ start : Nat, ∀ B, start ≤ B → oldCount c B = newCount c B

theorem bounded_iff (laws : Laws passes bill) : Empty passes ↔ BoundedGap bill := by
  constructor
  · intro h
    exact ⟨0, fun w => by simp [laws.agrees h w]⟩
  · rintro ⟨k,bound⟩ s ok
    obtain ⟨w,h⟩ := amplify laws ok k
    have upper := bound w
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem cost_iff (laws : Laws passes bill) : Empty passes ↔ SameCost bill := by
  refine ⟨laws.agrees, ?_⟩
  intro h
  exact (bounded_iff laws).mpr ⟨0, fun w => by simp [h w]⟩

theorem named_iff (laws : Laws passes bill) : Empty passes ↔ SameNamed bill := by
  constructor
  · intro h B w
    unfold oldFits newFits
    rw [laws.agrees h w]
  · intro h s ok
    obtain ⟨w,B,win⟩ := integer_window laws ok 0
    obtain ⟨yes,no⟩ := win 0 (Nat.le_refl _)
    exact no ((h _ w).mpr yes)

theorem anonymous_iff (laws : Laws passes bill) (c : Census bill) :
    Empty passes ↔ SameCount c := by
  rw [named_iff laws]
  exact ⟨fun h B => (count_iff laws c B).mpr (h B),
         fun h B => (count_iff laws c B).mp (h B)⟩

theorem eventual_iff (laws : Laws passes bill) (c : Census bill) :
    Empty passes ↔ EventuallySame c := by
  constructor
  · intro h
    exact ⟨0, fun B _ => (anonymous_iff laws c).mp h B⟩
  · rintro ⟨start,eq⟩ s ok
    obtain ⟨B,win⟩ := count_window laws c ok start
    exact (Nat.ne_of_lt (win start (Nat.le_refl _))) (eq (B+start) (by omega))

/-! Code-level transfer. Codes are finite WHILE programs over unbounded
natural-number registers. A computation terminating with a clean output
may be followed by a program expecting a clean input. Encodings are
required only on the promised inputs, not on malformed strings. -/

inductive Code where
  | inc (r : Nat)
  | dec (r : Nat)
  | copy (src dst : Nat)
  | seq (first next : Code)
  | loop (r : Nat) (body : Code)

abbrev Store := Nat → Nat

def clean (n : Nat) : Store := fun i => if i = 0 then n else 0
def put (s : Store) (r n : Nat) : Store := fun i => if i = r then n else s i

inductive Runs : Code → Store → Store → Prop where
  | inc (r : Nat) (s : Store) : Runs (.inc r) s (put s r (s r + 1))
  | dec (r : Nat) (s : Store) : Runs (.dec r) s (put s r (s r - 1))
  | copy (i j : Nat) (s : Store) : Runs (.copy i j) s (put s j (s i))
  | seq {a b s t u} : Runs a s t → Runs b t u → Runs (.seq a b) s u
  | stop {s : Store} {r a} : s r = 0 → Runs (.loop r a) s s
  | step {s t u : Store} {r a} : 0 < s r → Runs a s t →
      Runs (.loop r a) t u → Runs (.loop r a) s u

theorem deterministic {p : Code} {s t u : Store}
    (run : Runs p s t) (other : Runs p s u) : t = u := by
  induction run generalizing u with
  | inc | dec | copy => cases other; rfl
  | seq _ _ a b =>
    cases other with
    | seq first last =>
      cases a first
      exact b last
  | stop zero =>
    cases other with
    | stop => rfl
    | step pos _ _ => omega
  | step pos _ _ a b =>
    cases other with
    | stop zero => omega
    | step _ first last =>
      cases a first
      exact b last

variable {I : Type}

def Computes (input output : I → Nat) :=
  ∃ p : Code, ∀ i, Runs p (clean (input i)) (clean (output i))

def Solvable (input : I → Nat) (predicate : I → Prop) :=
  ∃ p : Code, ∀ i, ∃ b : Bool, Runs p (clean (input i)) (clean b.toNat) ∧
    (b = true ↔ predicate i)

theorem compose_decider {input output : I → Nat} {P Q : I → Prop}
    (compiler : Computes input output) (correct : ∀ i, P i ↔ Q i)
    (target : Solvable output Q) : Solvable input P := by
  obtain ⟨a,encode⟩ := compiler
  obtain ⟨b,decideQ⟩ := target
  refine ⟨.seq a b, ?_⟩
  intro i
  obtain ⟨ans,run,spec⟩ := decideQ i
  exact ⟨ans,.seq (encode i) run,spec.trans (correct i).symm⟩

/-- Hardness for the generated pairs already precludes a decider on
    any larger class containing those pairs. -/
theorem transfer {source device : I → Nat} {accept : I → S → Prop}
    {charges : I → W → Bill} (laws : ∀ i, Laws (accept i) (charges i))
    (c : ∀ i, Census (charges i))
    (compiler : Computes source device)
    (hard : ¬ Solvable source (fun i => Empty (accept i))) :
    (¬ Solvable device (fun i => SameCost (charges i))) ∧
    (¬ Solvable device (fun i => BoundedGap (charges i))) ∧
    (¬ Solvable device (fun i => SameNamed (charges i))) ∧
    (¬ Solvable device (fun i => SameCount (c i))) ∧
    (¬ Solvable device (fun i => EventuallySame (c i))) := by
  exact ⟨fun h => hard (compose_decider compiler (fun i => cost_iff (laws i)) h),
         fun h => hard (compose_decider compiler (fun i => bounded_iff (laws i)) h),
         fun h => hard (compose_decider compiler (fun i => named_iff (laws i)) h),
         fun h => hard (compose_decider compiler (fun i => anonymous_iff (laws i) (c i)) h),
         fun h => hard (compose_decider compiler (fun i => eventual_iff (laws i) (c i)) h)⟩

/-! Keeping the device input intact when computing a search cutoff. -/

def reserve (x : Nat) (s : Store) : Store
  | 0 => x
  | i+1 => s i

def shift : Code → Code
  | .inc i => .inc (i+1)
  | .dec i => .dec (i+1)
  | .copy i j => .copy (i+1) (j+1)
  | .seq p q => .seq (shift p) (shift q)
  | .loop i p => .loop (i+1) (shift p)

private theorem reserve_put (x : Nat) (s : Store) (r v : Nat) :
    reserve x (put s r v) = put (reserve x s) (r+1) v := by
  funext i
  cases i <;> simp [reserve, put]

theorem shift_runs (x : Nat) {p : Code} {s t : Store} (run : Runs p s t) :
    Runs (shift p) (reserve x s) (reserve x t) := by
  induction run with
  | inc => rw [reserve_put]; exact .inc _ _
  | dec => rw [reserve_put]; exact .dec _ _
  | copy => rw [reserve_put]; exact .copy _ _ _
  | seq _ _ a b => exact .seq a b
  | stop z => exact .stop z
  | step pos _ _ a b => exact .step pos a b

theorem keep_input {p : Code} {x y : Nat} (run : Runs p (clean x) (clean y)) :
    Runs (.seq (.copy 0 1) (shift p)) (clean x) (reserve x (clean y)) := by
  have dup : put (clean x) 1 (clean x 0) = reserve x (clean x) := by
    funext i
    cases i with
    | zero => rfl
    | succ j => cases j <;> rfl
  have first := Runs.copy 0 1 (clean x)
  rw [dup] at first
  exact .seq first (shift_runs x run)

variable {D : Type}

def Through (observe : I → D → Prop) (size : D → Nat) (i : I) (b : Nat) :=
  ∀ d, size d ≤ b → observe i d

/-- A terminating checker for all tests up to the supplied bound. Its
    input registers hold the encoded pair and the bound, respectively. -/
def Checks (device : I → Nat) (observe : I → D → Prop) (size : D → Nat) :=
  ∃ p : Code, ∀ i b, ∃ ans : Bool,
    Runs p (reserve (device i) (clean b)) (clean ans.toNat) ∧
    (ans = true ↔ Through observe size i b)

/-- Every computable cutoff misses a negative instance, assuming
    undecidability of the full comparison and a bounded procedure. -/
theorem no_cutoff {device bound : I → Nat} {observe : I → D → Prop} {size : D → Nat}
    (hard : ¬ Solvable device (fun i => ∀ d, observe i d))
    (checker : Checks device observe size) (estimate : Computes device bound) :
    ∃ i, Through observe size i (bound i) ∧
      ∃ d, bound i < size d ∧ ¬ observe i d := by
  apply Classical.byContradiction
  intro noMiss
  apply hard
  obtain ⟨p,predict⟩ := estimate
  obtain ⟨q,check⟩ := checker
  refine ⟨.seq (.seq (.copy 0 1) (shift p)) q, ?_⟩
  intro i
  obtain ⟨ans,run,spec⟩ := check i (bound i)
  refine ⟨ans, .seq (keep_input (predict i)) run, spec.trans ?_⟩
  constructor
  · intro allSmall d
    by_cases small : size d ≤ bound i
    · exact allSmall d small
    · exact Classical.byContradiction (fun bad =>
        noMiss ⟨i,allSmall,d,Nat.lt_of_not_ge small,bad⟩)
  · exact fun all d _ => all d

theorem no_length_bound {device bound : I → Nat} {charges : I → W → Bill}
    {len : W → Nat} (hard : ¬ Solvable device (fun i => SameCost (charges i)))
    (checker : Checks device (fun i w => (charges i w).old = (charges i w).new) len)
    (estimate : Computes device bound) :
    ∃ i, (∀ w, len w ≤ bound i → (charges i w).old = (charges i w).new) ∧
      ∃ w, bound i < len w ∧ (charges i w).old ≠ (charges i w).new :=
  no_cutoff hard checker estimate

theorem no_budget_bound {device bound : I → Nat} {charges : I → W → Bill}
    {c : ∀ i, Census (charges i)}
    (hard : ¬ Solvable device (fun i => SameCount (c i)))
    (checker : Checks device (fun i B => oldCount (c i) B = newCount (c i) B) id)
    (estimate : Computes device bound) :
    ∃ i, (∀ B, B ≤ bound i → oldCount (c i) B = newCount (c i) B) ∧
      ∃ B, bound i < B ∧ oldCount (c i) B ≠ newCount (c i) B :=
  no_cutoff hard checker estimate

end OrbitTransfer
