/-!
Order-five circulation bound. Prepend TorsionVertex.lean and check
the concatenation using Lean -j1 --stdin.

A nonzero flow on a simple graph pays at least three units of mass.
More precisely any edge of absolute weight k forces total mass at least
3k. The bound follows from the difference of two vertex equations.
The two transformed flows need only be nonzero, not independent.
-/

namespace FifthFlow
open TorsionVertex

variable {V E I : Type} {K : Graph V E} {f g : E → Int}

/-- No other edge joins the same two endpoints, in either order. -/
def Simple (K : Graph V E) :=
  ∀ e j, K.incident (K.src e) j → K.incident (K.dst e) j → j = e

variable [DecidableEq E] [DecidableEq V]

theorem edge_estimate (simple : Simple K) (f : E → Int) (e j : E) :
    (3 * spike e (f e) j - K.give (K.src e) j (f j) +
      K.give (K.dst e) j (f j)).natAbs ≤ (f j).natAbs := by
  by_cases eq : j = e
  · subst j
    simp only [spike,Graph.give,if_true,if_neg (K.proper e),if_neg (Ne.symm (K.proper e))]
    omega
  rw [spike, if_neg eq]
  by_cases s : K.incident (K.src e) j
  · have d : ¬ K.incident (K.dst e) j := fun h => eq (simple e j s h)
    rw [K.absent d]
    have h := K.unit_incidence s (f j)
    unfold Same at h
    omega
  rw [K.absent s]
  by_cases d : K.incident (K.dst e) j
  · have h := K.unit_incidence d (f j)
    unfold Same at h
    omega
  rw [K.absent d]
  omega

theorem sum_estimate (simple : Simple K) (f : E → Int) (e : E) (es : List E) :
    (3 * sum (spike e (f e)) es -
      sum (fun j => K.give (K.src e) j (f j)) es +
      sum (fun j => K.give (K.dst e) j (f j)) es).natAbs ≤ mass f es := by
  unfold mass
  induction es with
  | nil => simp [sum]
  | cons j es ih =>
    have := edge_estimate simple f e j
    simp only [sum]
    omega

theorem triple (simple : Simple K) (balance : K.Balanced f) (e : E) :
    3 * (f e).natAbs ≤ mass f K.edges := by
  have h := sum_estimate simple f e K.edges
  rw [sum_spike _ _ _ K.nodup,if_pos (K.listed e)] at h
  change (3*f e - K.div f (K.src e) + K.div f (K.dst e)).natAbs ≤ _ at h
  rw [balance,balance] at h
  omega

theorem circulation (simple : Simple K) (balance : K.Balanced f)
    (nz : ∃ e, f e ≠ 0) : 3 ≤ mass f K.edges := by
  obtain ⟨e,h⟩ := nz
  have := triple simple balance e
  omega

/-! Columns are oriented so their nonzero coefficients modulo five
are one or two. Thus the signs live in the columns themselves. -/

def Degree (C : I → E → Int) (is : List I) (e : E) :=
  sum (fun i => (C i e).natAbs) is

def Free (C : I → E → Int) (is : List I) :=
  ∀ a : I → Int, (∀ e, columnSum C is a e = 0) → ∀ i ∈ is, a i = 0

def pick (side : I → Bool) (b : Bool) (i : I) : Int := if side i = b then 1 else 0

def part (C : I → E → Int) (is : List I) (side : I → Bool) (b : Bool) :=
  columnSum C is (pick side b)

variable {C : I → E → Int} {is : List I} {side : I → Bool}

omit [DecidableEq E] in
theorem balanced_part (closed : ∀ i ∈ is, K.Balanced (C i)) (side : I → Bool) (b : Bool) :
    K.Balanced (part C is side b) := by
  induction is with
  | nil => intro v; simp [Graph.div,part,columnSum,sum,Graph.give,sum_empty]
  | cons i is ih =>
    have head := closed i (List.Mem.head _)
    have tail := ih (fun j mem => closed j (List.Mem.tail _ mem))
    have eq : part C (i::is) side b =
        fun e => pick side b i * C i e + part C is side b e := rfl
    rw [eq]
    by_cases h : side i = b
    · simp only [pick,h,if_true,Int.one_mul]
      intro v
      rw [Graph.div_add,head,tail,Int.add_zero]
    · simpa only [pick,h,if_false,Int.zero_mul,Int.zero_add] using tail

omit [DecidableEq V] [DecidableEq E] in
theorem amplitude (C : I → E → Int) (is : List I) (side : I → Bool) (e : E) :
    (part C is side false e).natAbs + (part C is side true e).natAbs ≤ Degree C is e ∧
    (part C is side false e + part C is side true e - (Degree C is e : Int)) % 2 = 0 := by
  unfold part columnSum Degree
  induction is with
  | nil => simp [sum]
  | cons i is ih =>
    cases h : side i <;>
      simp only [sum,pick,h,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
        Int.zero_mul,Int.one_mul] at * <;> omega

omit [DecidableEq V] [DecidableEq E] in
theorem minimum_degree (used : ∀ e, 0 < Degree C is e)
    (modulo : ∀ e, (part C is side false e + 2 * part C is side true e) % 5 = 0)
    (e : E) : 2 ≤ Degree C is e := by
  have := used e
  have := modulo e
  have := amplitude C is side e
  by_cases h : Degree C is e = 1
  · have zero : part C is side false e + 2 * part C is side true e = 0 := by omega
    have q : part C is side false e = 0 ∧ part C is side true e = 0 := by omega
    omega
  · omega

omit [DecidableEq V] [DecidableEq E] in
theorem mix (free : Free C is) (witness : ∃ i, i ∈ is)
    (side : I → Bool) (a b : Int) (na : a ≠ 0) (nb : b ≠ 0) :
    ∃ e, a * part C is side false e + b * part C is side true e ≠ 0 := by
  obtain ⟨i,mi⟩ := witness
  apply Classical.byContradiction
  intro no
  have zero := free (fun j => a*pick side false j + b*pick side true j)
    (fun e => (split_sum C is _ _ a b e).trans
      (Classical.byContradiction (fun h => no ⟨e,h⟩))) i mi
  cases h : side i <;> simp [pick,h,na,nb] at zero

omit [DecidableEq V] [DecidableEq E] in
theorem both_nonzero (free : Free C is) (witness : ∃ i, i ∈ is)
    (modulo : ∀ e, (part C is side false e + 2 * part C is side true e) % 5 = 0) :
    (∃ e, first (part C is side false) (part C is side true) e ≠ 0) ∧
    (∃ e, second (part C is side false) (part C is side true) e ≠ 0) := by
  obtain ⟨e,he⟩ := mix free witness side 1 2 (by decide) (by decide)
  obtain ⟨j,hj⟩ := mix free witness side 2 (-1) (by decide) (by decide)
  have := recovered modulo e
  have := recovered modulo j
  exact ⟨⟨e,by omega⟩,⟨j,by omega⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem incidence (es : List E) (three : ∀ i ∈ is, mass (C i) es = 3) :
    sum (Degree C is) es = 3 * is.length := by
  induction is with
  | nil =>
    have h : Degree C [] = (fun _ => 0) := rfl
    rw [h]
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [sum, Nat.zero_add]
      exact ih (by simp)
  | cons i is ih =>
    have head := three i (List.Mem.head _)
    have tail := ih (fun j mem => three j (List.Mem.tail _ mem))
    have split : sum (Degree C (i::is)) es = mass (C i) es + sum (Degree C is) es := by
      clear head tail ih three
      unfold mass
      induction es with
      | nil => rfl
      | cons e es ih =>
        have eq : Degree C (i::is) e = (C i e).natAbs + Degree C is e := rfl
        simp only [sum,eq,ih]
        omega
    rw [split,head,tail,List.length_cons]
    omega

omit [DecidableEq V] [DecidableEq E] in
theorem excess_identity (d : E → Nat) (es : List E) (minimum : ∀ e, 2 ≤ d e) :
    sum (fun e => d e - 2) es + 2 * es.length = sum d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have := minimum e
    simp only [sum,List.length_cons]
    omega

/-- A nonempty support of oriented, independent columns. The rank
    inequality is used later, independently of integer injectivity. -/
structure Support (K : Graph V E) (C : I → E → Int) (is : List I)
    (side : I → Bool) : Prop where
  simple : Simple K
  witness : ∃ i, i ∈ is
  free : Free C is
  closed : ∀ i ∈ is, K.Balanced (C i)
  three : ∀ i ∈ is, mass (C i) K.edges = 3
  used : ∀ e, 0 < Degree C is e
  modulo : ∀ e, (part C is side false e + 2 * part C is side true e) % 5 = 0

theorem flow_budget (h : Support K C is side) :
    let r := first (part C is side false) (part C is side true)
    let s := second (part C is side false) (part C is side true)
    3 ≤ mass r K.edges ∧ 3 ≤ mass s K.edges ∧
      mass r K.edges + mass s K.edges + 2 * K.edges.length ≤ 3 * is.length := by
  have min := minimum_degree h.used h.modulo
  have bound := total_budget _ _ _ K.edges min (fun e => (amplitude C is side e).1) h.modulo
  have total := excess_identity _ K.edges min
  have count := incidence _ h.three
  obtain ⟨nr,ns⟩ := both_nonzero h.free h.witness h.modulo
  obtain ⟨br,bs⟩ := balanced_transform (balanced_part h.closed side false)
    (balanced_part h.closed side true) h.modulo
  exact ⟨circulation h.simple br nr,circulation h.simple bs ns,by omega⟩

theorem excess (h : Support K C is side) :
    2 * K.edges.length + 6 ≤ 3 * is.length := by
  have := flow_budget h
  dsimp only at this
  omega

theorem counts (h : Support K C is side) {v : Nat}
    (rank : is.length + v ≤ K.edges.length + 1) :
    3*v + 3 ≤ K.edges.length ∧ 2*v + 4 ≤ is.length := by
  have := excess h
  omega

theorem order_five (h : Support K C is side) {v : Nat} (vertices : 9 ≤ v)
    (rank : is.length + v ≤ K.edges.length + 1) :
    30 ≤ K.edges.length ∧ 22 ≤ is.length := by
  have := counts h rank
  omega

theorem tight_counts (h : Support K C is side) {v : Nat} (vertices : 9 ≤ v)
    (rank : is.length + v ≤ K.edges.length + 1)
    (small : K.edges.length ≤ 30 ∨ is.length ≤ 22) :
    v = 9 ∧ K.edges.length = 30 ∧ is.length = 22 := by
  have := counts h rank
  have := excess h
  omega

theorem tight_flows (h : Support K C is side)
    (tight : 3 * is.length = 2 * K.edges.length + 6) :
    mass (first (part C is side false) (part C is side true)) K.edges = 3 ∧
    mass (second (part C is side false) (part C is side true)) K.edges = 3 := by
  have := flow_budget h
  dsimp only at this
  omega

omit [DecidableEq E] [DecidableEq V] in
theorem local_equality (d a b : E → Nat) (es : List E)
    (le : ∀ e, a e + b e + 2 ≤ d e)
    (eq : sum d es = sum a es + sum b es + 2*es.length) :
    ∀ e ∈ es, d e = a e + b e + 2 := by
  have lower (xs : List E) : sum a xs + sum b xs + 2*xs.length ≤ sum d xs := by
    induction xs with
    | nil => simp [sum]
    | cons j xs ih => have := le j; simp only [sum,List.length_cons]; omega
  induction es with
  | nil => simp
  | cons j es ih =>
    have := le j
    have := lower es
    simp only [sum,List.length_cons] at eq
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · omega
    · exact ih (by omega) e mem

theorem tight_edges (h : Support K C is side)
    (tight : 3 * is.length = 2 * K.edges.length + 6) (e : E) :
    let r := first (part C is side false) (part C is side true)
    let s := second (part C is side false) (part C is side true)
    (r e).natAbs ≤ 1 ∧ (s e).natAbs ≤ 1 ∧
      Degree C is e = (r e).natAbs + (s e).natAbs + 2 := by
  obtain ⟨r,s⟩ := tight_flows h tight
  obtain ⟨br,bs⟩ := balanced_transform (balanced_part h.closed side false)
    (balanced_part h.closed side true) h.modulo
  have := triple h.simple br e
  have := triple h.simple bs e
  refine ⟨by omega,by omega,?_⟩
  apply local_equality _ _ _ K.edges _ _ e (K.listed e)
  · intro j
    have mn := minimum_degree h.used h.modulo j
    have bound := (edge_budget mn (amplitude C is side j).1 (h.modulo j)).2
    unfold first second
    omega
  · unfold mass at r s
    rw [incidence _ h.three,r,s]
    omega

omit [DecidableEq V] in
theorem overlap_cost {a b : E} (ne : a ≠ b)
    (fa : f a ≠ 0) (ga : g a ≠ 0) (fb : f b ≠ 0) (gb : g b ≠ 0)
    (es : List E) :
    (mass (fun e => f e + g e) es : Int) + mass (fun e => f e - g e) es +
      sum (spike a (2 : Int)) es + sum (spike b (2 : Int)) es ≤
      2*((mass f es : Int) + mass g es) := by
  unfold mass
  induction es with
  | nil => simp [sum]
  | cons j es ih =>
    have step : (((f j + g j).natAbs : Int) + (f j - g j).natAbs +
        spike a (2 : Int) j + spike b (2 : Int) j) ≤
        2*(((f j).natAbs : Int) + (g j).natAbs) := by
      by_cases ja : j = a
      · subst j; simp only [spike,if_true,if_neg ne]; omega
      by_cases jb : j = b
      · subst j; simp only [spike,if_true,if_neg ja]; omega
      simp only [spike,if_neg ja,if_neg jb]
      omega
    simp only [sum] at ih ⊢
    omega

omit [DecidableEq E] in
theorem signed_pair (bf : K.Balanced f) (bg : K.Balanced g) :
    K.Balanced (fun e => f e + g e) ∧ K.Balanced (fun e => f e - g e) := by
  constructor
  · intro v; rw [Graph.div_add,bf,bg,Int.add_zero]
  intro v
  have eq : (fun e => (f e - g e) + g e) = f := by funext e; omega
  have h := K.div_add (fun e => f e - g e) g v
  rw [eq,bf,bg] at h
  omega

/-- Two mass-three circulations that are neither equal nor opposite
    can share at most one edge. At a shared edge one signed combination
    needs mass six, and the other needs mass three. -/
theorem unique_intersection (simple : Simple K) (bf : K.Balanced f) (bg : K.Balanced g)
    (mf : mass f K.edges = 3) (mg : mass g K.edges = 3)
    (plus : ∃ e, f e + g e ≠ 0) (minus : ∃ e, f e - g e ≠ 0)
    {a b : E} (fa : f a ≠ 0) (ga : g a ≠ 0) (fb : f b ≠ 0) (gb : g b ≠ 0) :
    a = b := by
  apply Classical.byContradiction
  intro ne
  have cost := overlap_cost ne fa ga fb gb K.edges
  rw [sum_spike _ _ _ K.nodup,sum_spike _ _ _ K.nodup,if_pos (K.listed a),
    if_pos (K.listed b),mf,mg] at cost
  obtain ⟨pos,neg⟩ := signed_pair bf bg
  have := circulation simple pos plus
  have := circulation simple neg minus
  have := triple simple pos a
  have := triple simple neg a
  omega

theorem tight_intersection (h : Support K C is side)
    (tight : 3 * is.length = 2 * K.edges.length + 6)
    {a b : E} (da : 4 ≤ Degree C is a) (db : 4 ≤ Degree C is b) : a = b := by
  obtain ⟨br,bs⟩ := balanced_transform (balanced_part h.closed side false)
    (balanced_part h.closed side true) h.modulo
  obtain ⟨r,s⟩ := tight_flows h tight
  have ha := tight_edges h tight a
  have hb := tight_edges h tight b
  dsimp only at ha hb
  refine unique_intersection h.simple br bs r s ?_ ?_
    (by omega : first _ _ a ≠ 0) (by omega) (by omega : first _ _ b ≠ 0) (by omega)
  · obtain ⟨e,he⟩ := mix h.free h.witness side 3 1 (by decide) (by decide)
    have := recovered h.modulo e
    exact ⟨e, by omega⟩
  · obtain ⟨e,he⟩ := mix h.free h.witness side (-1) 3 (by decide) (by decide)
    have := recovered h.modulo e
    exact ⟨e,by omega⟩

def number (d : E → Nat) (es : List E) (k : Nat) : Nat :=
  sum (fun e => if d e = k then 1 else 0) es

omit [DecidableEq V] [DecidableEq E] in
theorem spectrum (d : E → Nat) (es : List E) (nd : es.Nodup)
    (range : ∀ e, 2 ≤ d e ∧ d e ≤ 4)
    (unique : ∀ a b, d a = 4 → d b = 4 → a = b) :
    number d es 4 ≤ 1 ∧
      sum d es = 2 * es.length + number d es 3 + 2 * number d es 4 := by
  unfold number
  induction es with
  | nil => simp [sum]
  | cons j es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := ih tail
    have := range j
    simp only [sum,List.length_cons]
    by_cases top : d j = 4
    · have zero : sum (fun e => if d e = 4 then 1 else 0) es = (0 : Nat) := by
        clear h ih tail nd
        induction es with
        | nil => rfl
        | cons k es ih =>
          have ne : d k ≠ 4 := by
            intro yes
            have eq := unique j k top yes
            exact fresh (List.mem_cons.mpr (.inl eq))
          rw [sum,if_neg ne,ih (fun mem => fresh (List.Mem.tail _ mem))]
      rw [if_pos top,if_neg (by omega : d j ≠ 3)]
      omega
    · rw [if_neg top]
      split <;> omega

/-- Search filter at equality. The only possible numbers of
    degree-three and degree-four edges are (6,0) and (4,1). -/
theorem tight_spectrum (h : Support K C is side)
    (tight : 3 * is.length = 2 * K.edges.length + 6) :
    let n := number (Degree C is) K.edges
    (n 3 = 6 ∧ n 4 = 0) ∨ (n 3 = 4 ∧ n 4 = 1) := by
  have bounds (e : E) : 2 ≤ Degree C is e ∧ Degree C is e ≤ 4 := by
    have := tight_edges h tight e
    dsimp only at this
    omega
  have := spectrum _ _ K.nodup bounds
    (fun _ _ ea eb => tight_intersection h tight (Nat.le_of_eq ea.symm) (Nat.le_of_eq eb.symm))
  have := incidence _ h.three
  dsimp only
  omega

end FifthFlow
