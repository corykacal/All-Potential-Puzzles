prelude
import Init

/-!
Pair-parity trades preserve the full joint timing of every observation
missing a pair. Labels are numbered from zero. The gate splits a shortest
program into its before and after lists; hidden slots are retained.
-/

namespace GateParity

structure Word where
  before : List Nat
  after : List Nat
  deriving DecidableEq

abbrev Report := List (Option Nat) × List (Option Nat)

def see (watch : List Nat) (x : Nat) : Option Nat :=
  if x ∈ watch then some x else none

def report (watch : List Nat) (w : Word) : Report :=
  (w.before.map (see watch),w.after.map (see watch))

/-- N numbered switches, each used once. The gate cannot come first. -/
def Valid (N : Nat) (w : Word) : Prop :=
  (w.before ++ w.after).Perm (List.range N) ∧ w.before ≠ []

/-- The d pairs are (0,1),(2,3),... . Extra labels are allowed.
A valid length-d prefix choosing one from every pair has no extra label. -/
def Full (d : Nat) (xs : List Nat) : Prop :=
  xs.length = d ∧ ∀ i < d, (2*i ∈ xs ↔ 2*i+1 ∉ xs)

def seconds : Nat → List Nat → Nat
  | 0, _ => 0
  | d+1, xs => seconds d xs + if 2*d+1 ∈ xs then 1 else 0

/-- Both boards may use any common rule on nontransversal prefixes. -/
def Accepts (N d : Nat) (common : List Nat → Prop) (parity : Nat) (w : Word) : Prop :=
  Valid N w ∧ ((Full d w.before ∧ seconds d w.before % 2 = parity) ∨
               (¬ Full d w.before ∧ common w.before))

variable {N d i j x y : Nat} {watch xs : List Nat} {w : Word}

/-- This bound does not assume that the watched labels are distinct. -/
theorem covered (d : Nat) (xs : List Nat) (all : ∀ j < d, j ∈ xs) :
    d ≤ xs.length := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hit := all d (Nat.lt_succ_self _)
    have rest := ih (xs.erase d) (fun j lt =>
      (List.mem_erase_of_ne (Nat.ne_of_lt lt)).mpr (all j (by omega)))
    rw [List.length_erase_of_mem hit] at rest
    have pos : 0 < xs.length := List.length_pos_of_mem hit
    omega

theorem missing (few : watch.length < d) :
    ∃ i, i < d ∧ 2*i ∉ watch ∧ 2*i+1 ∉ watch := by
  have miss : ¬ ∀ i < d, i ∈ watch.map (fun x => x / 2) := by
    intro all
    have need := covered d _ all
    rw [List.length_map] at need
    omega
  obtain ⟨i,h⟩ := Classical.not_forall.mp miss
  obtain ⟨small,absent⟩ := Classical.not_forall.mp h
  refine ⟨i,small,?_,?_⟩
  · exact fun hi => absent (List.mem_map.mpr ⟨2*i,hi,by omega⟩)
  · exact fun hi => absent (List.mem_map.mpr ⟨2*i+1,hi,by omega⟩)

def swap (i x : Nat) : Nat :=
  if x = 2*i then 2*i+1 else if x = 2*i+1 then 2*i else x

theorem twice (i x : Nat) : swap i (swap i x) = x := by
  unfold swap
  repeat' first | omega | split

theorem swap_eq : swap i y = x ↔ y = swap i x := by
  constructor
  · intro e
    rw [← e,twice]
  · intro e
    rw [e,twice]

theorem swap_mem : x ∈ xs.map (swap i) ↔ swap i x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact (swap_eq.mp eq) ▸ hy
  · exact fun h => List.mem_map.mpr ⟨_,h,twice _ _⟩

theorem map_twice (i : Nat) (xs : List Nat) :
    (xs.map (swap i)).map (swap i) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,twice,ih]

section Counts

local instance : BEq Nat := instBEqOfDecidableEq

theorem count_range (x N : Nat) :
    (List.range N).count x = if x < N then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.count_append,List.count_cons,List.count_nil,ih]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem swap_count (i x : Nat) (xs : List Nat) :
    (xs.map (swap i)).count x = xs.count (swap i x) := by
  induction xs with
  | nil => rfl
  | cons y _ ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih,swap_eq]

def exchange (i : Nat) (w : Word) : Word :=
  ⟨w.before.map (swap i),w.after.map (swap i)⟩

theorem exchange_twice (i : Nat) (w : Word) : exchange i (exchange i w) = w := by
  cases w
  simp only [exchange,map_twice]

theorem valid_exchange (inside : 2*i+1 < N) (h : Valid N w) :
    Valid N (exchange i w) := by
  constructor
  · apply List.perm_iff_count.mpr
    intro x
    change (w.before.map (swap i) ++ w.after.map (swap i)).count x = _
    rw [← List.map_append,swap_count,h.1.count_eq,count_range,count_range]
    have bound : swap i x < N ↔ x < N := by
      unfold swap
      split <;> first | omega | (split <;> omega)
    split <;> split <;> omega
  · exact fun empty => h.2 (List.map_eq_nil.mp empty)

end Counts

theorem preserves_slots (a : 2*i ∉ watch) (b : 2*i+1 ∉ watch) (xs : List Nat) :
    (xs.map (swap i)).map (see watch) = xs.map (see watch) := by
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  change see watch (swap i x) = see watch x
  by_cases e : x = 2*i
  · subst x
    simp [swap,see,a,b]
  · by_cases f : x = 2*i+1
    · subst x
      simp [swap,see,a,b]
    · simp [swap,e,f]

theorem preserves_report (a : 2*i ∉ watch) (b : 2*i+1 ∉ watch) (w : Word) :
    report watch (exchange i w) = report watch w := by
  simp only [report,exchange,preserves_slots a b]

theorem chosen_pair (i : Nat) :
    swap i (2*i) = 2*i+1 ∧ swap i (2*i+1) = 2*i := by
  simp [swap]

theorem other_pair (ne : j ≠ i) :
    swap i (2*j) = 2*j ∧ swap i (2*j+1) = 2*j+1 := by
  constructor <;> unfold swap <;> split <;> first | omega | (split <;> omega)

theorem full_exchange (f : Full d xs) (i : Nat) : Full d (xs.map (swap i)) := by
  refine ⟨by rw [List.length_map,f.1],?_⟩
  intro j small
  have choice := f.2 j small
  simp only [swap_mem]
  by_cases eq : j = i
  · subst j
    rw [(chosen_pair i).1,(chosen_pair i).2]
    constructor
    · exact fun b a => choice.mp a b
    · intro na
      by_cases b : 2*i+1 ∈ xs
      · exact b
      · exact False.elim (na (choice.mpr b))
  · rw [(other_pair eq).1,(other_pair eq).2]
    exact choice

theorem earlier (le : d ≤ i) :
    seconds d (xs.map (swap i)) = seconds d xs := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have same := (other_pair (j := d) (i := i) (by omega)).2
    simp only [seconds,ih (by omega),swap_mem,same]

theorem changes_one (small : i < d) (choice : 2*i ∈ xs ↔ 2*i+1 ∉ xs) :
    seconds d (xs.map (swap i)) + 1 = seconds d xs ∨
    seconds d xs + 1 = seconds d (xs.map (swap i)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases eq : d = i
    · subst d
      simp only [seconds,earlier (Nat.le_refl _),swap_mem,(chosen_pair i).2]
      by_cases b : 2*i+1 ∈ xs
      · have a : 2*i ∉ xs := fun h => (choice.mp h) b
        simp [a,b]
      · simp [b,choice.mpr b]
    · have same := (other_pair eq).2
      have step := ih (by omega)
      simp only [seconds,swap_mem,same]
      omega

theorem parity_flips (small : i < d) (f : Full d xs) :
    seconds d xs % 2 + seconds d (xs.map (swap i)) % 2 = 1 := by
  have step := changes_one small (f.2 i small)
  omega

instance fullDecision (d : Nat) (xs : List Nat) : Decidable (Full d xs) := by
  unfold Full
  infer_instance

/-- Only the transversal prefixes move. A common nontransversal face
might fail to remain a face after an unrestricted label exchange. -/
def mate (d i : Nat) (w : Word) : Word :=
  if Full d w.before then exchange i w else w

theorem undo (d i : Nat) (w : Word) : mate d i (mate d i w) = w := by
  by_cases h : Full d w.before
  · have next : Full d (exchange i w).before := full_exchange h i
    simp only [mate,if_pos h,if_pos next,exchange_twice]
  · simp only [mate,if_neg h]

theorem same_report (d : Nat) (a : 2*i ∉ watch) (b : 2*i+1 ∉ watch) (w : Word) :
    report watch (mate d i w) = report watch w := by
  unfold mate
  split
  · exact preserves_report a b w
  · rfl

variable {common : List Nat → Prop} {p q : Nat}

theorem transfer (room : 2*d ≤ N) (small : i < d) (different : p+q = 1)
    (h : Accepts N d common p w) : Accepts N d common q (mate d i w) := by
  cases h.2 with
  | inl top =>
    rw [mate,if_pos top.1]
    have toggle := parity_flips small top.1
    refine ⟨valid_exchange (by omega) h.1,Or.inl ⟨full_exchange top.1 i,?_⟩⟩
    change seconds d (w.before.map (swap i)) % 2 = q
    omega
  | inr shared =>
    rw [mate,if_neg shared.1]
    exact ⟨h.1,Or.inr shared⟩

def Bucket (N d : Nat) (common : List Nat → Prop) (p : Nat)
    (watch : List Nat) (r : Report) (w : Word) : Prop :=
  Accepts N d common p w ∧ report watch w = r

/-- The same involution pairs all exact reports for this observation.
It works for every common rule outside the parity layer. -/
theorem timing (room : 2*d ≤ N) (few : watch.length < d) :
    ∃ f : Word → Word, (∀ w, f (f w) = w) ∧
      (∀ w, report watch (f w) = report watch w) ∧
      ∀ common r w, Bucket N d common 0 watch r w ↔ Bucket N d common 1 watch r (f w) := by
  obtain ⟨i,small,a,b⟩ := missing few
  refine ⟨mate d i,undo d i,same_report d a b,?_⟩
  intro rule r w
  constructor
  · intro h
    exact ⟨transfer room small rfl h.1,(same_report d a b w).trans h.2⟩
  · intro h
    have back := transfer room small (q := 0) rfl h.1
    rw [undo] at back
    exact ⟨back,(same_report d a b w).symm.trans h.2⟩

section Census

/-- A census lists each accepted shortest word exactly once. Different
words with the same observation are retained as distinct contributions. -/
def Census (N d : Nat) (common : List Nat → Prop) (p : Nat) (runs : List Word) :=
  runs.Nodup ∧ ∀ w, w ∈ runs ↔ Accepts N d common p w

private theorem once {A : Type} [DecidableEq A] {us : List A}
    (uniq : us.Nodup) (x : A) : us.count x = if x ∈ us then 1 else 0 := by
  induction us with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    by_cases eq : x = y
    · subst y
      simp [List.count_cons,ih tail,fresh]
    · simp [List.count_cons,ih tail,eq,Ne.symm eq]

private theorem relabel {A : Type} [DecidableEq A] (f : A → A)
    (inv : ∀ x, f (f x) = x) (x : A) (us : List A) :
    (us.map f).count x = us.count (f x) := by
  induction us with
  | nil => rfl
  | cons y ys ih =>
    have rule : f y = x ↔ y = f x := by
      constructor
      · intro h
        rw [← h,inv]
      · intro h
        rw [h,inv]
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih,rule]

private theorem mapped_perm {A : Type} [DecidableEq A] {us vs : List A}
    (f : A → A) (inv : ∀ x, f (f x) = x)
    (left : us.Nodup) (right : vs.Nodup) (matchup : ∀ x, x ∈ us ↔ f x ∈ vs) :
    (us.map f).Perm vs := by
  apply List.perm_iff_count.mpr
  intro x
  rw [relabel f inv,once left,once right]
  have mem := matchup (f x)
  rw [inv] at mem
  simp only [mem]

variable {us vs : List Word}

/-- Multiset equality of all reports, for any two complete enumerations. -/
theorem reports (room : 2*d ≤ N) (few : watch.length < d)
    (left : Census N d common 0 us) (right : Census N d common 1 vs) :
    (us.map (report watch)).Perm (vs.map (report watch)) := by
  obtain ⟨f,inv,preserve,pairs⟩ := timing room few
  have matchup : ∀ w, w ∈ us ↔ f w ∈ vs := by
    intro w
    rw [left.2,right.2]
    have rule := pairs common (report watch w) w
    exact ⟨fun h => (rule.mp ⟨h,rfl⟩).1,fun h => (rule.mpr ⟨h,preserve w⟩).1⟩
  have perm := (mapped_perm f inv left.1 right.1 matchup).map (report watch)
  rw [List.map_map] at perm
  have same : us.map (report watch ∘ f) = us.map (report watch) :=
    List.map_inj_left.mpr (fun w _ => preserve w)
  rw [same] at perm
  exact perm

def bin (runs : List Word) (watch : List Nat) (r : Report) : Nat :=
  @List.count Report instBEqOfDecidableEq r (runs.map (report watch))

theorem histogram (room : 2*d ≤ N) (few : watch.length < d)
    (left : Census N d common 0 us) (right : Census N d common 1 vs)
    (r : Report) : bin us watch r = bin vs watch r :=
  (reports room few left right).count_eq r

end Census

section Separation

private def even (x : Nat) := decide (x % 2 = 0)

def firsts (d : Nat) := (List.range (2*d)).filter even

/-- Place all first choices before the gate, followed by the second
choices and then the unpaired labels. -/
def witness (N d : Nat) : Word :=
  ⟨firsts d, (List.range (2*d)).filter (fun i => !even i) ++
    (List.range (N-2*d)).map (fun i => 2*d+i)⟩

theorem firsts_succ (d : Nat) : firsts (d+1) = firsts d ++ [2*d] := by
  have yes : even (2*d) = true := by unfold even; exact decide_eq_true (by omega)
  have no : even (2*d+1) ≠ true := by unfold even; simp <;> omega
  unfold firsts
  rw [show 2*(d+1) = 2*d+1+1 by omega,List.range_succ,List.range_succ]
  simp [List.filter_append,List.filter_cons,yes,no]

theorem firsts_length (d : Nat) : (firsts d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [firsts_succ,ih]

theorem firsts_nodup (d : Nat) : (firsts d).Nodup := by
  induction d with
  | zero => exact List.nodup_nil
  | succ d ih =>
    rw [firsts_succ]
    refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
    intro x hx y hy
    have lt := List.mem_range.mp (List.mem_filter.mp hx).1
    exact fun eq => Nat.ne_of_lt lt (eq.trans (List.mem_singleton.mp hy))

theorem odd_absent (i d : Nat) : 2*i+1 ∉ firsts d := by
  intro h
  have eq := (List.mem_filter.mp h).2
  unfold even at eq
  have := of_decide_eq_true eq
  omega

theorem firsts_full (d : Nat) : Full d (firsts d) := by
  refine ⟨firsts_length d,?_⟩
  intro i small
  refine ⟨fun _ => odd_absent i d,fun _ => List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩⟩
  · omega
  · unfold even
    exact decide_eq_true (by omega)

theorem no_seconds (d : Nat) : ∀ j, seconds j (firsts d) = 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp [seconds,ih,odd_absent j d]

theorem witness_valid (positive : 0 < d) (room : 2*d ≤ N) : Valid N (witness N d) := by
  constructor
  · have perm := (List.filter_append_perm even (List.range (2*d))).append_right
      ((List.range (N-2*d)).map (fun i => 2*d+i))
    rw [← List.range_add, show 2*d + (N-2*d) = N by omega, List.append_assoc] at perm
    exact perm
  · intro eq
    change firsts d = [] at eq
    have len := firsts_length d
    rw [eq,List.length_nil] at len
    omega

theorem exposed {ys : List Nat} (shown : ∀ x ∈ xs, x ∈ watch)
    (same : xs.map (see watch) = ys.map (see watch)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have seen := shown x (by simp)
      have eq : x = y := by
        unfold see at head
        rw [if_pos seen] at head
        split at head
        · exact Option.some.inj head
        · cases head
      rw [eq,ih (fun z h => shown z (List.mem_cons_of_mem _ h)) tail]

/-- Watching exactly d labels can distinguish the boards. This supplies
an explicit positive-versus-zero bin, independent of the common rule. -/
theorem separates (positive : 0 < d) (room : 2*d ≤ N)
    (common : List Nat → Prop) :
    let r := report (firsts d) (witness N d)
    Bucket N d common 0 (firsts d) r (witness N d) ∧
    (∀ w, ¬ Bucket N d common 1 (firsts d) r w) := by
  refine ⟨⟨⟨witness_valid positive room,Or.inl ⟨firsts_full d,?_⟩⟩,rfl⟩,?_⟩
  · change seconds d (firsts d) % 2 = 0
    rw [no_seconds]
  · intro w h
    have before : firsts d = w.before :=
      exposed (watch := firsts d) (fun _ h => h) (Prod.mk.inj h.2.symm).1
    have test := h.1.2
    rw [← before] at test
    cases test with
    | inl h =>
      have wrong := h.2
      rw [no_seconds] at wrong
      omega
    | inr h => exact h.1 (firsts_full d)

private theorem count_hit {A : Type} [DecidableEq A] {a : A} {xs : List A} :
    0 < xs.count a ↔ a ∈ xs := List.count_pos_iff_mem

private theorem count_miss {A : Type} [DecidableEq A] {a : A} {xs : List A} :
    xs.count a = 0 ↔ a ∉ xs := List.count_eq_zero

theorem sharp {us vs : List Word} (positive : 0 < d) (room : 2*d ≤ N)
    (left : Census N d common 0 us) (right : Census N d common 1 vs) :
    ∃ watch r, watch.length = d ∧ watch.Nodup ∧ (∀ i ∈ watch, i < N) ∧
      0 < bin us watch r ∧ bin vs watch r = 0 := by
  obtain ⟨yes,no⟩ := separates positive room common
  refine ⟨firsts d,report (firsts d) (witness N d),firsts_length d,?_,?_,?_,?_⟩
  · exact firsts_nodup d
  · intro i h
    exact Nat.lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp h).1) room
  · apply count_hit.mpr
    exact List.mem_map.mpr ⟨_,(left.2 _).mpr yes.1,yes.2⟩
  · apply count_miss.mpr
    intro hit
    obtain ⟨w,mem,eq⟩ := List.mem_map.mp hit
    exact no w ⟨(right.2 w).mp mem,eq⟩

end Separation

end GateParity
