/-!
Prepend proofs/FlatOrders.lean and run lean -j1 --stdin.

I indexes binary coordinates, V the labelled columns, J the rows.
Flats here are closed under all binary sums of included columns. A list
of coordinates evaluates a binary functional by XOR. We prove separation
by such a functional directly, with no external linear algebra package.
Rank means the length of a duplicate-free full list of ambient coordinates
when the columns span that space. Ranks in an order are natural numbers,
earlier entries smaller. Product embeddings use larger coordinates for
larger flats.

Main statements are embedding_iff_orders, test_iff_linear, embedding_bound
and rank_embedding_iff. No statements concern graph characterization,
topological realizability or hardware.
-/

namespace FlatLattice

open FlatOrders
variable {I V J : Type}
abbrev Bits (I : Type) := I → Bool
abbrev Family (V : Type) := V → Prop

def zero : Bits I := fun _ => false

def plus (x y : Bits I) : Bits I := fun i => xor (x i) (y i)

def eval : List I → Bits I → Bool
  | [], _ => false
  | i::l, x => xor (x i) (eval l x)

theorem eval_odd (s : Supports I V) (l : List I) (v : V) :
    eval l (s v) = true ↔ Odd s l v := by
  unfold Odd
  induction l with
  | nil => simp [eval]
  | cons i l ih =>
    cases h : s v i with
    | false => simpa [eval,h] using ih
    | true =>
      cases e : eval l (s v) <;> simp [eval,h,e] at ih ⊢ <;> omega

theorem eval_zero (l : List I) : eval l zero = false := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [eval,zero] using ih

theorem eval_append (l m : List I) (x : Bits I) :
    eval (l++m) x = xor (eval l x) (eval m x) := by
  induction l with
  | nil => simp [eval]
  | cons i l ih => simp [eval, ih, Bool.xor_assoc]

theorem eval_plus (l : List I) (x y : Bits I) :
    eval l (plus x y) = xor (eval l x) (eval l y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [eval, ih, plus]
    cases x i <;> cases y i <;> cases eval l x <;> cases eval l y <;> rfl

theorem plus_cancel (x y : Bits I) : plus x (plus x y) = y := by
  funext i
  simp [plus, ← Bool.xor_assoc]

/-- Every subset sum, retaining multiplicity when choices coincide. -/
def sums (s : Supports I V) : List V → List (Bits I)
  | [] => [zero]
  | v::l => sums s l ++ (sums s l).map (plus (s v))

theorem sums_length (s : Supports I V) (l : List V) :
    (sums s l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [sums,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

variable {s : Supports I V}

theorem sums_vanish {l : List V} {x : Bits I} (m : List I)
    (kill : ∀ v, v ∈ l → eval m (s v) = false) (hx : x ∈ sums s l) :
    eval m x = false := by
  induction l generalizing x with
  | nil =>
    simp [sums] at hx
    rw [hx, eval_zero]
  | cons v l ih =>
    have tail {y : Bits I} := ih (x := y) (fun w hw => kill w (by simp [hw]))
    rw [sums, List.mem_append, List.mem_map] at hx
    rcases hx with h | ⟨u,hu,rfl⟩
    · exact tail h
    · rw [eval_plus, kill v (by simp), tail hu]
      rfl

/-- Eliminate one column. If a functional b vanishes on the tail but
    sees this column, XOR b into any test that sees the column. -/
theorem separation (s : Supports I V) (l : List V) (x : Bits I) :
    x ∈ sums s l ↔
      ∀ m, (∀ v, v ∈ l → eval m (s v) = false) → eval m x = false := by
  refine ⟨fun h m kill => sums_vanish m kill h, ?_⟩
  induction l generalizing x with
  | nil =>
    intro h
    have he : x = zero := by
      funext i
      simpa [eval,zero] using h [i] (by simp)
    simp [he,sums]
  | cons v l ih =>
    intro h
    rw [sums, List.mem_append, List.mem_map]
    by_cases right : x ∈ sums s l
    · exact Or.inl right
    right
    refine ⟨plus (s v) x, ih _ ?_, plus_cancel _ _⟩
    intro m kill
    have split : ∀ a : List I, (∀ w, w ∈ l → eval a (s w) = false) →
        eval a (s v) = false → eval a x = false := by
      intro a ka av
      apply h a
      intro w hw
      rcases List.mem_cons.mp hw with rfl | t
      · exact av
      · exact ka w t
    rw [eval_plus]
    cases mv : eval m (s v) with
    | false => rw [split m kill mv]; rfl
    | true =>
      cases mx : eval m x with
      | true => rfl
      | false =>
        exfalso
        apply right
        apply ih
        intro b kb
        cases bv : eval b (s v) with
        | false => exact split b kb bv
        | true =>
          have test := split (m++b) (fun w hw => by
            rw [eval_append, kill w hw, kb w hw]; rfl)
            (by rw [eval_append,mv,bv]; rfl)
          simpa [eval_append,mx] using test


def Test (s : Supports I V) (r : Rows J V) :=
  ∀ m v, eval m (s v) = true →
    ∃ j, ∀ w, eval m (s w) = false → r j v < r j w

theorem test_iff_covers (s : Supports I V) (r : Rows I V) :
    Test s r ↔ Covers s r := by
  simp only [Test,Covers,← eval_odd,Bool.not_eq_true]

def Spans (s : Supports I V) (l : List V) := ∀ x : Bits I, x ∈ sums s l

variable {vertices : List V} {r : Rows J V} {first : J → V} {rows : List J}

/-- A functional killing every first entry cannot have a positive column. -/
theorem first_span (span : Spans s vertices) (cover : Test s r)
    (allRows : ∀ j, j ∈ rows) (lead : Leads r first) :
    Spans s (rows.map first) := by
  intro x
  apply (separation _ _ _).mpr
  intro m kill
  apply sums_vanish m _ (span x)
  intro v _
  cases e : eval m (s v) with
  | false => rfl
  | true =>
    obtain ⟨j,hj⟩ := cover m v e
    have z := kill (first j) (List.mem_map.mpr ⟨j,allRows j,rfl⟩)
    exact absurd (hj _ z) (Nat.not_lt.mpr (lead j v))

/-- Count by successively splitting the table on a fresh bit. -/
theorem table_bound {axes : List I} (nd : axes.Nodup) (table : List (Bits I))
    (matchesAll : ∀ x : Bits I, ∃ y, y ∈ table ∧ ∀ i, i ∈ axes → y i = x i) :
    2^axes.length ≤ table.length := by
  induction axes generalizing table with
  | nil =>
    obtain ⟨_,h,_⟩ := matchesAll zero
    exact List.length_pos_of_mem h
  | cons i l ih =>
    let _ := Classical.typeDecidableEq I
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have both (b : Bool) (x : Bits I) :
        ∃ y, (y ∈ table ∧ y i = b) ∧ ∀ j, j ∈ l → y j = x j := by
      obtain ⟨y,h,e⟩ := matchesAll (fun j => if j = i then b else x j)
      refine ⟨y, ⟨h, by simpa using e i (by simp)⟩, ?_⟩
      intro j hj
      have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
      simpa [ne] using e j (by simp [hj])
    have a := ih tail (table.filter (fun y => y i)) (by
      simpa only [List.mem_filter] using both true)
    have b := ih tail (table.filter (fun y => !(y i))) (by
      simpa [List.mem_filter] using both false)
    have c := split_length table (fun y => y i)
    rw [List.length_cons, Nat.pow_succ,Nat.mul_two, ← c]
    exact Nat.add_le_add a b

variable {axes : List I}

theorem span_bound (nd : axes.Nodup) (span : Spans s vertices) :
    axes.length ≤ vertices.length := by
  have h := table_bound nd (sums s vertices) (fun x => ⟨x,span x,fun _ _ => rfl⟩)
  rw [sums_length] at h
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp h

theorem rank_bound (nd : axes.Nodup) (span : Spans s vertices) (cover : Test s r)
    (allRows : ∀ j, j ∈ rows) (lead : Leads r first) :
    axes.length ≤ rows.length := by
  simpa using span_bound nd (first_span span cover allRows lead)

def coordinates (dual : J → List I) (x : Bits I) : Bits J :=
  fun j => eval (dual j) x

def rebase (s : Supports I V) (dual : J → List I) : Supports J V :=
  fun v => coordinates dual (s v)

/-- At equality each row has a functional detecting just its first
    column among all firsts. Otherwise deleting the row preserves span. -/
theorem dual_exists (nd : axes.Nodup) (size : axes.length = rows.length)
    (allRows : ∀ j, j ∈ rows) (span : Spans s (rows.map first)) :
    ∃ dual, FlatOrders.Unit (rebase s dual) first := by
  let _ := Classical.typeDecidableEq J
  have pick (j : J) : ∃ m, eval m (s (first j)) = true ∧
      ∀ k, k ≠ j → eval m (s (first k)) = false := by
    apply Classical.byContradiction
    intro no
    have smaller : Spans s ((rows.erase j).map first) := by
      intro x
      apply (separation _ _ _).mpr
      intro m kill
      have rest (k : J) (ne : k ≠ j) : eval m (s (first k)) = false :=
        kill _ (List.mem_map.mpr ⟨k,(List.mem_erase_of_ne ne).mpr (allRows k),rfl⟩)
      apply sums_vanish m _ (span x)
      intro v hv
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
      by_cases e : k = j
      · subst k
        cases h : eval m (s (first j)) with
        | true => exact False.elim (no ⟨m,h,rest⟩)
        | false => rfl
      · exact rest k e
    have count := span_bound nd smaller
    rw [List.length_map,List.length_erase_of_mem (allRows j)] at count
    have pos := List.length_pos_of_mem (allRows j)
    omega
  obtain ⟨dual,hd⟩ := Classical.skolem.mp pick
  refine ⟨dual,?_⟩
  intro i j
  by_cases e : i = j
  · subst i
    simp [rebase,coordinates,(hd j).1]
  · simp [rebase,coordinates,e,(hd j).2 i e]

def combine (dual : J → List I) : List J → List I
  | [] => []
  | j::l => dual j ++ combine dual l

theorem eval_coordinates (dual : J → List I) (l : List J) (x : Bits I) :
    eval (combine dual l) x = eval l (coordinates dual x) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [combine,eval_append,ih]; rfl

theorem eval_combine (dual : J → List I) (l : List J) (v : V) :
    eval (combine dual l) (s v) = eval l (rebase s dual v) :=
  eval_coordinates dual l (s v)

theorem test_rebase (cover : Test s r) (dual : J → List I) :
    Covers (rebase s dual) r := by
  apply (test_iff_covers _ _).mp
  intro m v pos
  have h := cover (combine dual m) v (by rw [eval_combine]; exact pos)
  simp only [eval_combine] at h
  exact h

theorem minimum_laminar (nd : axes.Nodup) (size : axes.length = rows.length)
    (span : Spans s vertices) (cover : Test s r)
    (allRows : ∀ j, j ∈ rows) (lead : Leads r first) :
    ∃ dual, FlatOrders.Unit (rebase s dual) first ∧ Laminar (rebase s dual) := by
  obtain ⟨dual,u⟩ := dual_exists nd size allRows (first_span span cover allRows lead)
  exact ⟨dual,u,necessary u lead (fun l _ => test_rebase cover dual l)⟩

/-! Product order dimension. Flats are families of labels. The product
    map can take arbitrary values off the flats. -/

def Flat (s : Supports I V) (X : Family V) :=
  ∀ l, (∀ w, w ∈ l → X w) → ∀ v, s v ∈ sums s l → X v

def Embeds (s : Supports I V) (f : Family V → J → Nat) :=
  ∀ X Y, Flat s X → Flat s Y → ((∀ j, f X j ≤ f Y j) ↔ ∀ v, X v → Y v)

def kernel (s : Supports I V) (m : List I) : Family V :=
  fun v => eval m (s v) = false

def principal (s : Supports I V) (v : V) : Family V :=
  fun w => ∀ m, kernel s m v → kernel s m w

theorem kernel_flat (s : Supports I V) (m : List I) : Flat s (kernel s m) :=
  fun _ kill _ hx => sums_vanish m kill hx

theorem principal_flat (s : Supports I V) (v : V) : Flat s (principal s v) :=
  fun _ inX _ hx m kill => sums_vanish m (fun w hw => inX w hw m kill) hx

theorem flat_separate (full : ∀ v, v ∈ vertices) {X : Family V}
    (closed : Flat s X) {v : V} (outside : ¬ X v) :
    ∃ m, eval m (s v) = true ∧ ∀ w, X w → eval m (s w) = false := by
  let _ := Classical.propDecidable
  apply Classical.byContradiction
  intro no
  apply outside
  apply closed (vertices.filter (fun w => decide (X w)))
    (fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2)
  apply (separation _ _ _).mpr
  intro m kill
  cases h : eval m (s v) with
  | false => rfl
  | true =>
    exfalso
    exact no ⟨m,h,fun w hw => kill w (by simp [full w,hw])⟩

/-- Equivalence with intersecting the columns with a generated subspace.
    A list of labels specifies the generating columns. -/
theorem flat_iff_generated (full : ∀ v, v ∈ vertices) (X : Family V) :
    Flat s X ↔ ∃ l, ∀ v, X v ↔ s v ∈ sums s l := by
  let _ := Classical.propDecidable
  constructor
  · intro closed
    let l := vertices.filter (fun w => decide (X w))
    refine ⟨l,?_⟩
    intro v
    constructor
    · intro hv
      exact (separation _ _ _).mpr (fun _ kill => kill v (by simp [l,hv,full v]))
    · exact closed l (fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2) v
  · rintro ⟨l,gen⟩ obs sub v hv
    apply (gen v).mpr
    apply (separation _ _ _).mpr
    intro m kill
    exact sums_vanish m (fun w hw => sums_vanish m kill ((gen w).mp (sub w hw))) hv

def top (g : V → Nat) : List V → Nat
  | [] => 0
  | v::l => max (g v) (top g l)

theorem top_bound {g : V → Nat} {k : Nat} (h : ∀ v, v ∈ vertices → g v ≤ k) :
    top g vertices ≤ k := by
  induction vertices with
  | nil => exact Nat.zero_le _
  | cons v l ih =>
    exact Nat.max_le.mpr ⟨h v (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem le_top (g : V → Nat) {v : V} (h : v ∈ vertices) : g v ≤ top g vertices := by
  induction vertices with
  | nil => simp at h
  | cons w l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def flip (vertices : List V) (g : V → Nat) (v : V) := top g vertices + 1 - g v

theorem flip_lt (full : ∀ v, v ∈ vertices) {g : V → Nat} {v w : V} (h : g v < g w) :
    flip vertices g w < flip vertices g v := by
  have m := le_top g (full w)
  unfold flip
  omega

theorem embedding_test (full : ∀ v, v ∈ vertices) {f : Family V → J → Nat}
    (emb : Embeds s f) :
    Test s (fun j => flip vertices (fun v => f (principal s v) j)) := by
  intro m v pos
  have sep : ∃ j, f (kernel s m) j < f (principal s v) j := by
    apply Classical.byContradiction
    intro no
    have inc := (emb _ _ (principal_flat s v) (kernel_flat s m)).mp
      (fun j => Nat.le_of_not_gt (fun lt => no ⟨j,lt⟩))
    have z : eval m (s v) = false := inc v (fun _ h => h)
    simp [pos] at z
  obtain ⟨j,hj⟩ := sep
  refine ⟨j,?_⟩
  intro w hw
  have sub := (emb _ _ (principal_flat s w) (kernel_flat s m)).mpr
    (fun _ h => h m hw) j
  exact flip_lt full (Nat.lt_of_le_of_lt sub hj)

noncomputable def score (vertices : List V) (r : Rows J V) (X : Family V)
    (j : J) (v : V) :=
  @ite Nat (X v) (Classical.propDecidable _) (flip vertices (r j) v) 0

noncomputable def grade (vertices : List V) (r : Rows J V) (X : Family V) (j : J) :=
  top (score vertices r X j) vertices

theorem test_embedding (full : ∀ v, v ∈ vertices) (cover : Test s r) :
    Embeds s (grade vertices r) := by
  intro X Y _ closed
  constructor
  · intro le v hv
    apply Classical.byContradiction
    intro out
    obtain ⟨m,pos,kill⟩ := flat_separate full closed out
    obtain ⟨j,wit⟩ := cover m v pos
    have bound : grade vertices r Y j ≤ flip vertices (r j) v - 1 := by
      apply top_bound
      intro w _
      by_cases hw : Y w
      · have strict := flip_lt full (wit w (kill _ hw))
        simp only [score,if_pos hw]
        omega
      · simp [score,hw]
    have a := Nat.le_trans (le_top (score vertices r X j) (full v))
      (Nat.le_trans (le j) bound)
    simp only [score,if_pos hv,flip] at a
    have b := le_top (r j) (full v)
    omega
  · intro inc j
    apply top_bound
    intro v mem
    apply Nat.le_trans _ (le_top (score vertices r Y j) mem)
    by_cases h : X v
    · simp [score,h,inc _ h]
    · simp [score,h]

/-- Ties may be broken consistently by a bounded injective tag. -/
def refineRows (r : Rows J V) (base : Nat) (tag : V → Nat) : Rows J V :=
  fun j v => r j v * base + tag v

theorem strict_refinement {base : Nat} {tag : V → Nat} (bound : ∀ v, tag v < base)
    (inj : ∀ v w, tag v = tag w → v = w) (cover : Test s r) :
    Test s (refineRows r base tag) ∧
    ∀ j v w, refineRows r base tag j v = refineRows r base tag j w → v = w := by
  have lift (j : J) (v w : V) (h : r j v < r j w) :
      refineRows r base tag j v < refineRows r base tag j w := by
    have p := Nat.mul_le_mul_right base (show (r j v).succ ≤ r j w from h)
    rw [Nat.succ_mul] at p
    have q := bound v
    unfold refineRows
    omega
  constructor
  · intro m v h
    obtain ⟨j,hj⟩ := cover m v h
    exact ⟨j,fun w hw => lift j v w (hj _ hw)⟩
  · intro j v w e
    have equal : r j v = r j w := Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => absurd (lift j w v h) (Nat.not_lt.mpr (Nat.le_of_eq e))))
      (Nat.le_of_not_gt (fun h => absurd (lift j v w h) (Nat.not_lt.mpr (Nat.le_of_eq e.symm))))
    unfold refineRows at e
    rw [equal] at e
    exact inj _ _ (Nat.add_left_cancel e)

theorem enumerate (vertices : List V) :
    ∃ tag : V → Nat, (∀ v, v ∈ vertices → tag v < vertices.length) ∧
      ∀ v w, v ∈ vertices → w ∈ vertices → tag v = tag w → v = w := by
  let _ := Classical.typeDecidableEq V
  induction vertices with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons i l ih =>
    obtain ⟨tag,bound,inj⟩ := ih
    refine ⟨fun v => if v = i then 0 else tag v + 1, ?_, ?_⟩
    · intro v hv
      by_cases h : v = i
      · simp [h]
      · simpa [h] using bound v (by simpa [h] using hv)
    · intro v w hv hw eq
      by_cases h : v = i
      · by_cases k : w = i
        · exact h.trans k.symm
        · simp [h,k] at eq
      · by_cases k : w = i
        · simp [h,k] at eq
        · exact inj v w (by simpa [h] using hv) (by simpa [k] using hw)
            (by simpa [h,k] using eq)

theorem embedding_iff_orders (s : Supports I V) (J : Type) (full : ∀ v, v ∈ vertices) :
    (∃ f : Family V → J → Nat, Embeds s f) ↔
    (∃ r : Rows J V, Test s r ∧ ∀ j v w, r j v = r j w → v = w) := by
  constructor
  · rintro ⟨f,emb⟩
    obtain ⟨tag,bound,inj⟩ := enumerate vertices
    exact ⟨_,strict_refinement (fun v => bound v (full v)) (fun v w => inj v w (full v) (full w))
      (embedding_test full emb)⟩
  · rintro ⟨r,cover,_⟩
    exact ⟨_,test_embedding full cover⟩

/-! Returning to the original coordinates. -/

theorem unit_mask {u : Supports J V} (unit : FlatOrders.Unit u first)
    (nd : rows.Nodup) (p : J → Bool) (i : J) :
    eval (rows.filter p) (u (first i)) = true ↔ i ∈ rows ∧ p i = true := by
  induction rows with
  | nil => simp [eval]
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have t := ih tail
    by_cases eq : i = j
    · subst j
      have z : eval (l.filter p) (u (first i)) = false := by
        rw [← Bool.not_eq_true,t]
        simp [fresh]
      cases hp : p i <;> simp [hp,z,eval,(unit i i).mpr rfl]
    · have z : u (first i) j = false := by rw [← Bool.not_eq_true,unit]; exact eq
      cases hp : p j <;> simp [hp,z,eval,eq,t]

/-- Each original mask has the same values as a mask of new coordinates.
    It suffices to check agreement on the spanning first entries. -/
theorem mask_transport {dual : J → List I} (unit : FlatOrders.Unit (rebase s dual) first)
    (nd : rows.Nodup) (allRows : ∀ j, j ∈ rows) (span : Spans s (rows.map first))
    (m : List I) : ∃ a, ∀ x, eval a (coordinates dual x) = eval m x := by
  let p := fun i => eval m (s (first i))
  let a := rows.filter p
  have onFirst (i : J) : eval a (rebase s dual (first i)) = eval m (s (first i)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [allRows i,true_and] using unit_mask unit nd p i
  have kill (v : V) (hv : v ∈ rows.map first) :
      eval (combine dual a ++ m) (s v) = false := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [eval_append,eval_combine,onFirst,Bool.xor_self]
  refine ⟨a,?_⟩
  intro x
  have h := sums_vanish _ kill (span x)
  rw [eval_append,eval_coordinates] at h
  cases h₁ : eval a (coordinates dual x) <;> cases h₂ : eval m x <;>
    simp [h₁,h₂] at h ⊢

/-- XOR the chosen first columns. -/
def rebuild (s : Supports I V) (first : J → V) (b : Bits J) : List J → Bits I
  | [] => zero
  | j::l => if b j then plus (s (first j)) (rebuild s first b l)
            else rebuild s first b l

theorem eval_rebuild (s : Supports I V) (first : J → V) (b : Bits J)
    (rows : List J) (m : List I) :
    eval m (rebuild s first b rows) =
      eval (rows.filter b) (fun j => eval m (s (first j))) := by
  induction rows with
  | nil => exact eval_zero _
  | cons j l ih =>
    cases h : b j <;> simp [rebuild,h,eval_plus,ih,eval]

/-- Binary linearity is preservation of zero and XOR. Every such form
    on finitely many coordinates really is a mask. -/
theorem linear_mask (nd : axes.Nodup) (full : ∀ i, i ∈ axes)
    (L : Bits I → Bool) (lz : L zero = false)
    (add : ∀ x y, L (plus x y) = xor (L x) (L y)) :
    ∃ m, ∀ x, L x = eval m x := by
  let _ := Classical.typeDecidableEq I
  let e : Supports I I := fun i j => decide (i = j)
  have unit : FlatOrders.Unit e id := by intro i j; simp [e]
  refine ⟨axes.filter (fun i => L (e i)), ?_⟩
  intro x
  have all : rebuild e id x axes = x := by
    funext i
    have eq : (fun j => eval [i] (e (id j))) = e (id i) := by
      funext j
      simp [eval,e,eq_comm]
    have h := eval_rebuild e id x axes [i]
    rw [eq] at h
    have h' := unit_mask unit nd x i
    rw [← h] at h'
    apply Bool.eq_iff_iff.mpr
    simpa [eval,full i] using h'
  have formula (l : List I) :
      L (rebuild e id x l) = eval (l.filter (fun i => L (e i))) x := by
    induction l with
    | nil => exact lz
    | cons i l ih =>
      cases hx : x i <;> cases h : L (e i) <;>
        simp [rebuild,hx,add,ih,h,eval]
  simpa only [all] using formula axes

theorem test_iff_linear (nd : axes.Nodup) (full : ∀ i, i ∈ axes) :
    Test s r ↔ ∀ L : Bits I → Bool, L zero = false →
      (∀ x y, L (plus x y) = xor (L x) (L y)) →
      ∀ v, L (s v) = true → ∃ j, ∀ w, L (s w) = false → r j v < r j w := by
  constructor
  · intro cover L lz add
    obtain ⟨m,eq⟩ := linear_mask nd full L lz add
    simp only [eq]
    exact cover m
  · intro linear m
    exact linear (eval m) (eval_zero m) (eval_plus m)

/-- Every bit vector has exactly one expansion in the selected first
    columns. The coefficients are the evaluations of the dual masks. -/
theorem unique_expansion {dual : J → List I} (unit : FlatOrders.Unit (rebase s dual) first)
    (nd : rows.Nodup) (allRows : ∀ j, j ∈ rows) (span : Spans s (rows.map first))
    (x : Bits I) (b : Bits J) :
    rebuild s first b rows = x ↔ b = coordinates dual x := by
  have left : coordinates dual (rebuild s first b rows) = b := by
    funext i
    have eq : (fun j => eval (dual i) (s (first j))) = rebase s dual (first i) := by
      funext j
      change rebase s dual (first j) i = rebase s dual (first i) j
      rw [Bool.eq_iff_iff,unit,unit,eq_comm]
    change eval (dual i) (rebuild s first b rows) = b i
    rw [eval_rebuild,eq,Bool.eq_iff_iff,unit_mask unit nd, and_iff_right (allRows i)]
  constructor
  · intro e
    rw [← e,left]
  · intro e
    funext i
    obtain ⟨a,h⟩ := mask_transport unit nd allRows span [i]
    have same : eval [i] (rebuild s first b rows) = eval [i] x := by
      rw [← h,← h,left,e]
    simpa [eval] using same

theorem test_original {dual : J → List I} (unit : FlatOrders.Unit (rebase s dual) first)
    (nd : rows.Nodup) (allRows : ∀ j, j ∈ rows) (span : Spans s (rows.map first))
    (cover : Covers (rebase s dual) r) : Test s r := by
  intro m v pos
  obtain ⟨a,e⟩ := mask_transport unit nd allRows span m
  have h := (test_iff_covers _ _).mpr cover a v ((e (s v)).trans pos)
  simp only [rebase,e] at h
  exact h

theorem leads_exist (r : Rows J V) (v₀ : V) (full : ∀ v, v ∈ vertices) :
    ∃ first, Leads r first := by
  have pick (j : J) (l : List V) : ∃ w, ∀ v, v ∈ l → r j w ≤ r j v := by
    induction l with
    | nil => exact ⟨v₀,by simp⟩
    | cons v l ih =>
      obtain ⟨w,h⟩ := ih
      rcases Nat.le_total (r j v) (r j w) with le | le
      · refine ⟨v,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.le_refl _
        · exact Nat.le_trans le (h _ hu)
      · refine ⟨w,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le
        · exact h _ hu
  obtain ⟨first,lead⟩ := Classical.skolem.mp (fun j => pick j vertices)
  exact ⟨first,fun j v => lead j v (full v)⟩

theorem embedding_bound (v₀ : V) (full : ∀ v, v ∈ vertices)
    (span : Spans s vertices) (nd : axes.Nodup) (allRows : ∀ j, j ∈ rows)
    {f : Family V → J → Nat} (emb : Embeds s f) :
    axes.length ≤ rows.length := by
  have cover := embedding_test full emb
  obtain ⟨_,lead⟩ := leads_exist (fun j => flip vertices (fun v => f (principal s v) j))
    v₀ full
  exact rank_bound nd span cover allRows lead

/-- A chosen family spans the whole space. Explicit binary masks evaluate
    to the identity matrix there, and provide laminar coordinates on V. -/
def LaminarBasis (s : Supports I V) (rows : List J) :=
  ∃ first : J → V, ∃ dual : J → List I, Spans s (rows.map first) ∧
    FlatOrders.Unit (rebase s dual) first ∧ Laminar (rebase s dual)

/-- The rank case of the flat order theorem. No basis is supplied to the
    forward direction. The reverse transports masks back to the original
    columns, so both sides concern the original closure operator. -/
theorem rank_embedding_iff (v₀ : V) (full : ∀ v, v ∈ vertices)
    (span : Spans s vertices) (nd : axes.Nodup) (size : axes.length = rows.length)
    (allRows : ∀ j, j ∈ rows) (uniqueRows : rows.Nodup) :
    (∃ f : Family V → J → Nat, Embeds s f) ↔ LaminarBasis s rows := by
  constructor
  · rintro ⟨f,emb⟩
    have cover := embedding_test full emb
    obtain ⟨first,lead⟩ := leads_exist (fun j => flip vertices (fun v => f (principal s v) j))
      v₀ full
    obtain ⟨dual,u,lam⟩ := minimum_laminar nd size span cover allRows lead
    exact ⟨first,dual,first_span span cover allRows lead,u,lam⟩
  · rintro ⟨first,dual,basis,u,lam⟩
    have cover := sufficient (tag := fun _ => 0) (base := 1) vertices full allRows
      (fun _ => Nat.zero_lt_succ _) lam
    exact ⟨_,test_embedding full (test_original u uniqueRows allRows basis cover)⟩

end FlatLattice
