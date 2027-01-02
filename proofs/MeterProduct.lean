prelude
import Init

/-!
One additive integer meter for a chain of principal exclusions.
See research/tracks/detents.md.

Each block lists newly introduced labels. Prefixes after each block
are the faces to exclude, one at a time. The disjoint list outside
can have arbitrary weights in the lower bound. A trial is any Boolean
selection of labels, including the empty selection. All scores are
nonnegative, so admitting the empty trial costs no extra assumption.

The main theorem feasible_iff concerns a fixed chain. The proof also
shows which weights are forced at minimum span. The geometry and search
for partitions of the whole subset lattice are separate.
-/

namespace MeterProduct

variable {A : Type}

abbrev Trial (A : Type) := A → Bool

def total (w : A → Nat) : List A → Nat
  | [] => 0
  | a::xs => w a + total w xs

def score (w : A → Nat) (xs : List A) (t : Trial A) :=
  total (fun a => if t a then w a else 0) xs

def Covers (t : Trial A) (f : List A) := ∀ a ∈ f, t a = true

/-- A threshold c rejects precisely the trials containing f. -/
def Cut (g : Trial A → Nat) (f : List A) (c : Nat) :=
  ∀ t, c < g t ↔ Covers t f

def labels (outside : List A) : List (List A) → List A
  | [] => outside
  | b::bs => b ++ labels outside bs

def product : List (List A) → Nat
  | [] => 1
  | b::bs => (b.length + 1) * product bs

def Strict (bs : List (List A)) := ∀ b ∈ bs, ∃ a, a ∈ b

/-- Each requested cut can choose any position. The all-pass setting
    is separately required for the full challenge. -/
def Supports (g : Trial A → Nat) (positions : List Nat) (p : List A) :
    List (List A) → Prop
  | [] => ∃ c ∈ positions, ∀ t, g t ≤ c
  | b::bs => (∃ c ∈ positions, Cut g (p ++ b) c) ∧ Supports g positions (p ++ b) bs

/-- Every newly introduced weight must exceed the entire later mass. -/
def Dominates (w : A → Nat) (outside : List A) : List (List A) → Prop
  | [] => True
  | b::bs => (∀ a ∈ b, total w (labels outside bs) < w a) ∧ Dominates w outside bs

theorem total_append (w : A → Nat) (p q : List A) :
    total w (p ++ q) = total w p + total w q := by
  induction p with
  | nil => simp [total]
  | cons a p ih => simp [total,ih,Nat.add_assoc]

theorem score_append (w : A → Nat) (p q : List A) (t : Trial A) :
    score w (p ++ q) t = score w p t + score w q t :=
  total_append _ _ _

theorem score_le (w : A → Nat) (xs : List A) (t : Trial A) : score w xs t ≤ total w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    change (if t a then w a else 0) + score w xs t ≤ w a + total w xs
    split <;> omega

theorem all_in (w : A → Nat) {xs : List A} {t : Trial A} (h : Covers t xs) :
    score w xs t = total w xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if t a then w a else 0) + score w xs t = w a + total w xs
    rw [if_pos (h a (List.Mem.head _)),ih (fun x yes => h x (List.Mem.tail _ yes))]

theorem none_in (w : A → Nat) {xs : List A} {t : Trial A}
    (h : ∀ a ∈ xs, t a = false) : score w xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if t a then w a else 0) + score w xs t = 0
    rw [h a (List.Mem.head _),ih (fun x yes => h x (List.Mem.tail _ yes))]
    rfl

theorem loses (w : A → Nat) {xs : List A} {t : Trial A} {a : A}
    (mem : a ∈ xs) (miss : t a ≠ true) : score w xs t + w a ≤ total w xs := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    change (if t b then w b else 0) + score w xs t + w a ≤ w b + total w xs
    rcases List.mem_cons.mp mem with eq | tail
    · subst b
      rw [if_neg miss]
      have := score_le w xs t
      omega
    have := ih tail
    split <;> omega

theorem apart {p q : List A} (nd : (p ++ q).Nodup) {x : A} (left : x ∈ p) :
    x ∉ q := fun right => (List.pairwise_append.mp nd).2.2 x left x right rfl

variable [DecidableEq A]

def pick (f : List A) : Trial A := fun a => decide (a ∈ f)
def omitOne (x : A) : Trial A := fun a => decide (a ≠ x)

theorem picked (f : List A) : Covers (pick f) f := fun _ yes => decide_eq_true yes

theorem pick_score (w : A → Nat) (p q : List A) (nd : (p ++ q).Nodup) :
    score w (p ++ q) (pick p) = total w p := by
  have empty : ∀ a ∈ q, pick p a = false :=
    fun a yes => decide_eq_false (show a ∉ p from fun h => apart nd h yes)
  rw [score_append,all_in w (picked p),none_in w empty,Nat.add_zero]

theorem omitted (w : A → Nat) {xs : List A} (nd : xs.Nodup) {x : A} (mem : x ∈ xs) :
    score w xs (omitOne x) + w x = total w xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change (if omitOne x a then w a else 0) + score w xs (omitOne x) + w x =
      w a + total w xs
    rcases List.mem_cons.mp mem with eq | later
    · subst a
      have h : Covers (omitOne x) xs := by
        intro y yes
        exact decide_eq_true (show y ≠ x from fun e => fresh (e ▸ yes))
      rw [all_in w h]
      simp [omitOne,Nat.add_comm]
    have ne : a ≠ x := fun e => fresh (e.symm ▸ later)
    rw [if_pos (show omitOne x a = true from decide_eq_true ne),Nat.add_assoc,ih tail later]

/-- A reading chosen only to reject p and pass every non-superset
    automatically separates the whole principal upset. -/
theorem assigned {w : A → Nat} {p q : List A} (nd : (p ++ q).Nodup) {c : Nat}
    (reject : c < score w (p ++ q) (pick p))
    (pass : ∀ t, ¬ Covers t p → score w (p ++ q) t ≤ c) :
    Cut (score w (p ++ q)) p c := by
  intro t
  constructor
  · intro fail
    exact Classical.byContradiction (fun h => Nat.not_le_of_lt fail (pass t h))
  intro h
  rw [pick_score _ _ _ nd] at reject
  rw [score_append,all_in w h]
  omega

theorem nested {g : Trial A → Nat} {p q : List A} {c d : Nat}
    (first : Cut g p c) (second : Cut g q d) (le : c ≤ d) :
    ∀ a ∈ p, a ∈ q := by
  have fails := (second _).mpr (picked q)
  have contains := (first _).mp (Nat.lt_of_le_of_lt le fails)
  exact fun a yes => of_decide_eq_true (contains a yes)

theorem comparable {g : Trial A → Nat} {p q : List A} {c d : Nat}
    (first : Cut g p c) (second : Cut g q d) :
    (∀ a ∈ p, a ∈ q) ∨ (∀ a ∈ q, a ∈ p) := by
  rcases Nat.le_total c d with cd | dc
  · exact .inl (nested first second cd)
  exact .inr (nested second first dc)

/-- Compare p to the trial containing everything except x. -/
theorem outweigh {w : A → Nat} {p q : List A} (nd : (p ++ q).Nodup) {c : Nat}
    (cut : Cut (score w (p ++ q)) p c) : ∀ x ∈ p, total w q < w x := by
  intro x hx
  have high := (cut _).mpr (picked p)
  rw [pick_score _ _ _ nd] at high
  have low : ¬ c < score w (p ++ q) (omitOne x) := by
    intro h
    have bad := (cut _).mp h x hx
    simp [omitOne] at bad
  have exactSum := omitted w nd (List.mem_append.mpr (.inl hx))
  rw [total_append] at exactSum
  omega

omit [DecidableEq A] in
theorem threshold {w : A → Nat} {p q : List A} (nonempty : ∃ x, x ∈ p)
    (heavy : ∀ x ∈ p, total w q < w x) :
    Cut (score w (p ++ q)) p (total w p - 1) := by
  intro t
  rw [score_append]
  constructor
  · intro fail x mem
    apply Classical.byContradiction
    intro miss
    have gone := loses w mem (t := t) miss
    have rest := score_le w q t
    have big := heavy x mem
    omega
  intro all
  rw [all_in w all]
  obtain ⟨x,mem⟩ := nonempty
  have big := heavy x mem
  have le := loses w mem (t := fun _ => false) (by simp)
  omega

omit [DecidableEq A] in
theorem block_floor (w : A → Nat) {xs : List A} {k : Nat} (h : ∀ x ∈ xs, k ≤ w x) :
    xs.length * k ≤ total w xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,total]
    have tail := ih (fun y yes => h y (List.Mem.tail _ yes))
    have head := h x (List.Mem.head _)
    omega

omit [DecidableEq A] in
theorem span_lower {w : A → Nat} {bs : List (List A)} {outside : List A}
    (dom : Dominates w outside bs) : product bs ≤ total w (labels outside bs) + 1 := by
  induction bs with
  | nil => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons b bs ih =>
    obtain ⟨big,rest⟩ := dom
    have pay := block_floor w (k := total w (labels outside bs) + 1) big
    have mult := Nat.mul_le_mul_left (b.length + 1) (ih rest)
    rw [Nat.succ_mul,Nat.succ_mul] at mult
    rw [labels,total_append,product,Nat.succ_mul]
    omega

theorem required {w : A → Nat} {p outside : List A} {bs : List (List A)}
    {positions : List Nat} (nd : (p ++ labels outside bs).Nodup)
    (h : Supports (score w (p ++ labels outside bs)) positions p bs) :
    Dominates w outside bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [labels,← List.append_assoc] at nd h
    obtain ⟨⟨c,_,cut⟩,rest⟩ := h
    exact ⟨fun x yes => outweigh nd cut x (List.mem_append.mpr (.inr yes)),ih nd rest⟩

section Positions

omit [DecidableEq A]

theorem label_mem {b : List A} {bs : List (List A)} {x : A} (outside : List A)
    (member : b ∈ bs) (yes : x ∈ b) : x ∈ labels outside bs := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [labels,List.mem_append]
    rcases List.mem_cons.mp member with eq | later
    · exact .inl (eq ▸ yes)
    exact .inr (ih later)

theorem filtered_shorter {positions : List Nat} {x : Nat} (h : x ∈ positions)
    (f : Nat → Bool) (gone : f x ≠ true) :
    (positions.filter f).length < positions.length := by
  induction positions with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · next keep =>
      have mem : x ∈ xs := (List.mem_cons.mp h).resolve_left (by intro e; subst a; contradiction)
      exact Nat.succ_lt_succ (ih mem)
    exact Nat.lt_succ_of_le (List.length_filter_le f xs)

/-- If a trial misses some label in each remaining block, any witness
    for those blocks must admit that trial. -/
theorem prune {g : Trial A → Nat} {p : List A} {bs : List (List A)}
    {positions : List Nat} (h : Supports g positions p bs)
    {t : Trial A} (miss : ∀ b ∈ bs, ¬ Covers t b) :
    Supports g (positions.filter (fun d => decide (g t ≤ d))) p bs := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,mem,all⟩ := h
    exact ⟨c,List.mem_filter.mpr ⟨mem,decide_eq_true (all t)⟩,all⟩
  | cons b bs ih =>
    obtain ⟨⟨c,mem,cut⟩,tail⟩ := h
    have low : g t ≤ c := by
      apply Nat.le_of_not_lt
      intro fails
      exact miss b (List.Mem.head _) (fun x yes =>
        (cut t).mp fails x (List.mem_append.mpr (.inr yes)))
    exact ⟨⟨c,List.mem_filter.mpr ⟨mem,decide_eq_true low⟩,cut⟩,
      ih tail (fun a yes => miss a (List.Mem.tail _ yes))⟩

end Positions

/-- The lower bound on positions even holds for arbitrary trial scores.
    Filtering cannot count an earlier witness a second time. -/
theorem detents_lower {g : Trial A → Nat} {p outside : List A} {bs : List (List A)}
    {positions : List Nat} (strict : Strict bs) (nd : (p ++ labels outside bs).Nodup)
    (h : Supports g positions p bs) : bs.length + 1 ≤ positions.length := by
  induction bs generalizing p positions with
  | nil =>
    obtain ⟨c,mem,_⟩ := h
    cases positions with
    | nil => contradiction
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons b bs ih =>
    obtain ⟨⟨c,mem,cut⟩,tail⟩ := h
    rw [labels,← List.append_assoc] at nd
    let t := pick (p ++ b)
    have fails : c < g t := (cut _).mpr (picked _)
    have short := filtered_shorter mem (fun d => decide (g t ≤ d))
      (fun e => Nat.not_le_of_lt fails (of_decide_eq_true e))
    have live : Strict bs := fun a yes => strict a (List.Mem.tail _ yes)
    have miss : ∀ a ∈ bs, ¬ Covers t a := by
      intro a yes covers
      obtain ⟨x,inA⟩ := live a yes
      have inP : x ∈ p ++ b := of_decide_eq_true (covers x inA)
      exact apart nd inP (label_mem outside yes inA)
    have needed := ih live nd (prune tail miss)
    rw [List.length_cons]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt needed short)

/-- Each label receives the product of the remaining radices.
    Labels outside the final face receive zero. -/
def ticks : List (List A) → A → Nat
  | [], _ => 0
  | b::bs, x => if x ∈ b then product bs else ticks bs x

theorem least_ticks {w : A → Nat} {bs : List (List A)} {outside : List A}
    (dom : Dominates w outside bs) (x : A) : ticks bs x ≤ w x := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨big,rest⟩ := dom
    rw [ticks]
    split
    · next mem => exact Nat.le_trans (span_lower rest) (big x mem)
    exact ih rest

section Sums

omit [DecidableEq A]

theorem constant_sum (w : A → Nat) {xs : List A} {m : Nat} (h : ∀ x ∈ xs, w x = m) :
    total w xs = xs.length * m := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,h x (List.Mem.head _),ih (fun y yes => h y (List.Mem.tail _ yes)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem total_le {v w : A → Nat} (le : ∀ x, v x ≤ w x) (xs : List A) :
    total v xs ≤ total w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x) ih

theorem rigidity {v w : A → Nat} (le : ∀ x, v x ≤ w x) {xs : List A}
    (eq : total v xs = total w xs) : ∀ x ∈ xs, v x = w x := by
  induction xs with
  | nil => intro x mem; contradiction
  | cons a xs ih =>
    have tail := total_le le xs
    have head := le a
    rw [total,total] at eq
    intro x mem
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    exact ih (by omega) x rest

end Sums

theorem evaluate {w : A → Nat} {bs : List (List A)} {outside : List A}
    (nd : (labels outside bs).Nodup) (eq : ∀ x ∈ labels outside bs, w x = ticks bs x) :
    total w (labels outside bs) + 1 = product bs ∧ Dominates w outside bs := by
  induction bs with
  | nil =>
    have zero : ∀ x ∈ outside, w x = 0 := eq
    exact ⟨by simp [labels,constant_sum w zero,product],trivial⟩
  | cons b bs ih =>
    rw [labels] at nd eq ⊢
    have tail := (List.pairwise_append.mp nd).2.1
    have head : ∀ x ∈ b, w x = product bs := by
      intro x yes
      rw [eq x (List.mem_append.mpr (.inl yes)),ticks,if_pos yes]
    have same : ∀ x ∈ labels outside bs, w x = ticks bs x := by
      intro x yes
      have no : x ∉ b := fun h => apart nd h yes
      rw [eq x (List.mem_append.mpr (.inr yes)),ticks,if_neg no]
    obtain ⟨sum,dom⟩ := ih tail same
    refine ⟨?_,fun x yes => ?_,dom⟩
    · rw [total_append,constant_sum w head,product,Nat.succ_mul]
      omega
    rw [head x yes,← sum]
    exact Nat.lt_succ_self _

theorem exact_ticks {bs : List (List A)} {outside : List A} (nd : (labels outside bs).Nodup) :
    total (ticks bs) (labels outside bs) + 1 = product bs ∧ Dominates (ticks bs) outside bs :=
  evaluate nd (fun _ _ => rfl)

theorem unique_minimum {w : A → Nat} {bs : List (List A)} {outside : List A}
    {positions : List Nat} (nd : (labels outside bs).Nodup)
    (h : Supports (score w (labels outside bs)) positions [] bs)
    (tight : total w (labels outside bs) + 1 = product bs) :
    ∀ x ∈ labels outside bs, ticks bs x = w x := by
  have dom := required (p := []) (w := w) (bs := bs) (outside := outside) nd h
  exact rigidity (least_ticks dom) (Nat.succ.inj ((exact_ticks nd).1.trans tight.symm))

/-- Sliders are placed just below successive face scores. The last
    setting is the top score on the entire label list. -/
def stops (w : A → Nat) (outside : List A) (p : List A) : List (List A) → List Nat
  | [] => [total w (p ++ outside)]
  | b::bs => (total w (p ++ b) - 1) :: stops w outside (p ++ b) bs

section Construction

omit [DecidableEq A]

theorem stops_count (w : A → Nat) (outside p : List A) (bs : List (List A)) :
    (stops w outside p bs).length = bs.length + 1 := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [stops,ih]

theorem enlarge {g : Trial A → Nat} {positions : List Nat} {p : List A}
    {bs : List (List A)} (h : Supports g positions p bs) (d : Nat) :
    Supports g (d::positions) p bs := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,mem,cap⟩ := h
    exact ⟨c,List.Mem.tail _ mem,cap⟩
  | cons b bs ih =>
    obtain ⟨⟨c,mem,cut⟩,rest⟩ := h
    exact ⟨⟨c,List.Mem.tail _ mem,cut⟩,ih rest⟩

theorem construct {w : A → Nat} {p outside : List A} {bs : List (List A)}
    (strict : Strict bs) (dom : Dominates w outside bs)
    (carry : ∀ x ∈ p, total w (labels outside bs) < w x) :
    Supports (score w (p ++ labels outside bs)) (stops w outside p bs) p bs := by
  induction bs generalizing p with
  | nil => exact ⟨_,List.Mem.head _,score_le w (p ++ outside)⟩
  | cons b bs ih =>
    obtain ⟨big,rest⟩ := dom
    have heavy : ∀ x ∈ p ++ b, total w (labels outside bs) < w x := by
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · have h := carry x old
        rw [labels,total_append] at h
        omega
      exact big x new
    obtain ⟨x,yes⟩ := strict b (List.Mem.head _)
    have nonempty : ∃ y, y ∈ p ++ b := ⟨x,List.mem_append.mpr (.inr yes)⟩
    have tail : Strict bs := fun z mem => strict z (List.Mem.tail _ mem)
    rw [labels,← List.append_assoc,stops]
    exact ⟨⟨_,List.Mem.head _,threshold nonempty heavy⟩,enlarge (ih tail rest heavy) _⟩

end Construction

def Fits (outside : List A) (bs : List (List A)) (k Q : Nat) :=
  ∃ (w : A → Nat) (positions : List Nat), positions.length ≤ k ∧
    total w (labels outside bs) ≤ Q ∧ Supports (score w (labels outside bs)) positions [] bs

/-- Sharp simultaneous bounds for a single chain. No uniform spacing
    of settings is assumed. -/
theorem feasible_iff {bs : List (List A)} {outside : List A} (strict : Strict bs)
    (nd : (labels outside bs).Nodup) (k Q : Nat) :
    Fits outside bs k Q ↔ bs.length + 1 ≤ k ∧ product bs ≤ Q+1 := by
  constructor
  · rintro ⟨w,pos,len,span,h⟩
    have cost := span_lower (required (p := []) (bs := bs) (w := w)
      (outside := outside) nd h)
    have detents := detents_lower (p := []) (outside := outside) strict nd h
    omega
  intro limits
  obtain ⟨eq,dom⟩ := exact_ticks nd
  refine ⟨ticks bs,stops (ticks bs) outside [] bs,?_,by omega,?_⟩
  · rw [stops_count]
    exact limits.1
  exact construct (p := []) strict dom (by intro x mem; contradiction)

def faces (p : List A) : List (List A) → List (List A)
  | [] => []
  | b::bs => (p ++ b) :: faces (p ++ b) bs

section Selection

omit [DecidableEq A]

theorem earlier {t : Trial A} {p f : List A} {bs : List (List A)}
    (member : f ∈ faces p bs) (includes : Covers t f) : Covers t p := by
  induction bs generalizing p with
  | nil => contradiction
  | cons b bs ih =>
    have here : Covers t (p ++ b) := by
      rcases List.mem_cons.mp member with rfl | later
      · exact includes
      exact ih later
    exact fun x yes => here x (List.mem_append.mpr (.inl yes))

/-- Choosing only the first absent face rejects the union of the
    requested principal upsets on this chain. -/
theorem first_absent {g : Trial A → Nat} {positions : List Nat} {p : List A}
    {bs : List (List A)} (h : Supports g positions p bs) (absent : List A → Prop) :
    ∃ c ∈ positions, ∀ t, c < g t ↔
      ∃ f ∈ faces p bs, absent f ∧ Covers t f := by
  induction bs generalizing p with
  | nil =>
    obtain ⟨c,mem,cap⟩ := h
    refine ⟨c,mem,?_⟩
    intro t
    simp [faces,Nat.not_lt_of_ge (cap t)]
  | cons b bs ih =>
    obtain ⟨⟨c,mem,cut⟩,rest⟩ := h
    by_cases missing : absent (p ++ b)
    · refine ⟨c,mem,?_⟩
      intro t
      rw [cut]
      constructor
      · exact fun yes => ⟨_,List.Mem.head _,missing,yes⟩
      rintro ⟨f,used,_,covers⟩
      rcases List.mem_cons.mp used with rfl | later
      · exact covers
      exact earlier later covers
    obtain ⟨d,ok,picks⟩ := ih rest
    refine ⟨d,ok,?_⟩
    intro t
    rw [picks]
    constructor
    · rintro ⟨f,used,bad,includes⟩
      exact ⟨f,List.Mem.tail _ used,bad,includes⟩
    rintro ⟨f,used,bad,includes⟩
    have later := (List.mem_cons.mp used).resolve_left (fun eq => missing (eq ▸ bad))
    exact ⟨f,later,bad,includes⟩

end Selection

/-- Combining chains. Coverage suffices even if some faces occur more
    than once. The target is downward closed on nonempty trials. -/
theorem program {I : Type} (g : I → Trial A → Nat) (pos : I → List Nat)
    (bs : I → List (List A)) (ready : ∀ i, Supports (g i) (pos i) [] (bs i))
    (cover : ∀ t : Trial A, (∃ x, t x = true) → ∃ i f, f ∈ faces [] (bs i) ∧ pick f = t)
    (allowed : Trial A → Prop)
    (down : ∀ f t, Covers t f → (∃ x, x ∈ f) → allowed t → allowed (pick f))
    (strict : ∀ i, Strict (bs i)) :
    ∃ setting : I → Nat, (∀ i, setting i ∈ pos i) ∧
      ∀ t, (∃ x, t x = true) → ((∀ i, g i t ≤ setting i) ↔ allowed t) := by
  let cert := fun i => first_absent (ready i) (fun f => ¬ allowed (pick f))
  let setting := fun i => Classical.choose (cert i)
  have spec := fun i => Classical.choose_spec (cert i)
  refine ⟨setting,fun i => (spec i).1,?_⟩
  intro t nonempty
  constructor
  · intro pass
    obtain ⟨i,f,mem,eq⟩ := cover t nonempty
    subst t
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge (pass i) (((spec i).2 _).mpr ⟨f,mem,no,picked f⟩)
  intro ok i
  apply Nat.le_of_not_lt
  intro fail
  obtain ⟨f,mem,bad,appears⟩ := ((spec i).2 t).mp fail
  apply bad
  apply down f t appears _ ok
  have fresh := strict i
  cases eq : bs i with
  | nil => rw [eq] at mem; contradiction
  | cons b rest =>
    rw [eq] at fresh mem
    obtain ⟨x,member⟩ := fresh b (List.Mem.head _)
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨x,member⟩
    have inside : Covers (pick f) ([] ++ b) := earlier later (picked f)
    exact ⟨x,of_decide_eq_true (inside x member)⟩

/-- When any label in a face is exactly one tick above the outside
    mass, there is no freedom in the exclusion setting. -/
theorem forced_cut {w : A → Nat} {p q : List A} {c : Nat} (nd : (p ++ q).Nodup)
    (critical : ∃ x ∈ p, w x = total w q + 1) (cut : Cut (score w (p ++ q)) p c) :
    c = total w p - 1 := by
  obtain ⟨x,hx,eq⟩ := critical
  have high := (cut _).mpr (picked p)
  rw [pick_score _ _ _ nd] at high
  have low : ¬ c < score w (p ++ q) (omitOne x) := by
    intro h
    have bad := (cut _).mp h x hx
    simp [omitOne] at bad
  have exactSum := omitted w nd (List.mem_append.mpr (.inl hx))
  rw [total_append] at exactSum
  omega

/-- All exclusion positions are forced at optimum. The terminal
    all-pass position can still be raised if thresholds are uncapped. -/
theorem exact_positions {w : A → Nat} {bs : List (List A)} {p outside : List A}
    {positions : List Nat} (strict : Strict bs) (nd : (p ++ labels outside bs).Nodup)
    (h : Supports (score w (p ++ labels outside bs)) positions p bs)
    (tight : total w (labels outside bs) + 1 = product bs) :
    ∀ f ∈ faces p bs, total w f - 1 ∈ positions := by
  induction bs generalizing p with
  | nil => intro f h; contradiction
  | cons b bs ih =>
    have clean : (labels outside (b::bs)).Nodup := (List.pairwise_append.mp nd).2.1
    have dom := required nd h
    have same := rigidity (least_ticks dom)
      (Nat.succ.inj ((exact_ticks clean).1.trans tight.symm))
    have tailEq : ∀ x ∈ labels outside bs, w x = ticks bs x := by
      intro x yes
      have no : x ∉ b := fun mem => apart (p := b) (q := labels outside bs) clean mem yes
      rw [← same x (List.mem_append.mpr (.inr yes)),ticks,if_neg no]
    have tailSum := (evaluate (bs := bs) (outside := outside)
      ((List.pairwise_append.mp clean).2.1) tailEq).1
    rw [labels,← List.append_assoc] at nd h
    obtain ⟨⟨c,mem,cut⟩,rest⟩ := h
    intro f used
    rcases List.mem_cons.mp used with rfl | later
    · obtain ⟨x,yes⟩ := strict b (List.Mem.head _)
      have leaf : w x = total w (labels outside bs) + 1 := by
        rw [← same x (List.mem_append.mpr (.inl yes)),ticks,if_pos yes,tailSum]
      have eq := forced_cut nd ⟨x,List.mem_append.mpr (.inr yes),leaf⟩ cut
      exact eq ▸ mem
    exact ih (fun a yes => strict a (List.Mem.tail _ yes)) nd rest tailSum f later

omit [DecidableEq A] in
theorem ordered {w : A → Nat} {outside : List A} {bs : List (List A)}
    (strict : Strict bs) (dom : Dominates w outside bs) (p : List A) :
    (stops w outside p bs).Pairwise (· < ·) ∧
    ∀ c ∈ stops w outside p bs, total w p ≤ c ∧ c ≤ total w (p ++ labels outside bs) := by
  induction bs generalizing p with
  | nil =>
    simp [stops,labels,total_append]
  | cons b bs ih =>
    obtain ⟨big,tail⟩ := dom
    have positive : 0 < total w b := by
      obtain ⟨x,mem⟩ := strict b (List.Mem.head _)
      have le := loses w mem (t := fun _ => false) (by simp)
      have hi := big x mem
      omega
    obtain ⟨sorted,range⟩ := ih (fun a yes => strict a (List.Mem.tail _ yes)) tail (p ++ b)
    rw [stops,labels,← List.append_assoc]
    have eq := total_append w p b
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro c mem
      have lo := (range c mem).1
      omega
    intro c mem
    rcases List.mem_cons.mp mem with rfl | later
    · rw [total_append w (p ++ b)]
      omega
    have ready := range c later
    omega

/-- The two full-set chains in the paper. The number of positions
    below is local to this chain. Other rows can need more. -/
def four : List (List Nat) := [[0,1],[2,3]]
def five : List (List Nat) := [[0,1],[2],[3,4]]

theorem example_row : [0,1,2,3].map (ticks four) = [3,3,1,1] ∧
    stops (ticks four) [] [] four = [5,7,8] := by decide

theorem four_chain (k Q : Nat) : Fits [] four k Q ↔ 3 ≤ k ∧ 8 ≤ Q := by
  have strict : Strict four := by simp [Strict,four]
  have nd : (labels [] four).Nodup := by simp [labels,four]
  rw [feasible_iff strict nd]
  change (3 ≤ k ∧ 9 ≤ Q+1) ↔ _
  omega

theorem five_chain (k Q : Nat) : Fits [] five k Q ↔ 4 ≤ k ∧ 17 ≤ Q := by
  have strict : Strict five := by simp [Strict,five]
  have nd : (labels [] five).Nodup := by simp [labels,five]
  rw [feasible_iff strict nd]
  change (4 ≤ k ∧ 18 ≤ Q+1) ↔ _
  omega

end MeterProduct
