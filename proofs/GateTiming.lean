prelude
import Init

/- Gate timing. In a shortest order, each numbered switch occurs once.
   The two lists of a word are separated by the unique gate flip.
   A report retains every slot and replaces each hidden label by none. -/
namespace GateTiming

abbrev Word (A : Type) := List A × List A
abbrev Family (A : Type) := (A → Prop) → Prop
abbrev Report (A : Type) := List (Option A) × List (Option A)

variable {A : Type} {V : List A} {L R : Family A} {k : Nat}
variable {u v : Word A} {xs ys : List (Word A)}

def members (s : List A) : A → Prop := fun a => a ∈ s

def Legal (V : List A) (L : Family A) (w : Word A) : Prop :=
  (w.1 ++ w.2).Perm V ∧ w.1 ≠ [] ∧ L (members w.1)

/-- The pre-gate test on a downward closed family checks every earlier
    prefix as well. The nonempty prefix at release stays nonempty thereafter. -/
theorem prefixes (down : ∀ S T, (∀ a, S a → T a) → L T → L S) (s : List A) :
    L (members s) ↔ ∀ t r, s = t ++ r → L (members t) := by
  constructor
  · intro h t r eq
    subst s
    exact down _ _ (fun _ mem => List.mem_append.mpr (Or.inl mem)) h
  · exact fun h => h s [] (List.append_nil s).symm

/-- Every and only legal word appears. The proof even allows repetitions. -/
def Complete (V : List A) (L : Family A) (xs : List (Word A)) : Prop :=
  ∀ w, w ∈ xs ↔ Legal V L w

def Watch (V : List A) (k : Nat) (D : List A) : Prop :=
  D.Nodup ∧ (∀ a, a ∈ D → a ∈ V) ∧ D.length ≤ k

def Covers (D : List A) (w : Word A) : Prop :=
  (∀ a, a ∈ w.1 → a ∈ D) ∨ (∀ a, a ∈ w.2 → a ∈ D)

variable [DecidableEq A]

def showLabel (D : List A) (a : A) := if a ∈ D then some a else none

def report (D : List A) (w : Word A) : Report A :=
  (w.1.map (showLabel D), w.2.map (showLabel D))

def bin (xs : List (Word A)) (D : List A) (r : Report A) : Nat :=
  (xs.map (report D)).count r

def Agree (V : List A) (k : Nat) (xs ys : List (Word A)) : Prop :=
  ∀ D, Watch V k D → ∀ r, bin xs D r = bin ys D r

theorem positive (D : List A) (r : Report A) :
    0 < bin xs D r ↔ ∃ w, w ∈ xs ∧ report D w = r := by
  rw [bin,List.count_pos_iff_mem,List.mem_map]

theorem readSide {D s t : List A} (seen : ∀ a, a ∈ s → a ∈ D)
    (eq : s.map (showLabel D) = t.map (showLabel D)) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at eq
    | cons b t =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      have head := eq.1
      have mem := seen a (by simp)
      by_cases h : b ∈ D
      · simp [showLabel,mem,h] at head
        exact congr (congrArg List.cons head)
          (ih (fun x m => seen x (List.mem_cons.mpr (Or.inr m))) eq.2)
      · simp [showLabel,mem,h] at head

omit [DecidableEq A] in
theorem cancel {s t r : List A} (p : (s ++ r).Perm (t ++ r)) : s.Perm t := by
  have h : (r ++ s).Perm (r ++ t) :=
    List.perm_append_comm.trans (p.trans List.perm_append_comm)
  clear p
  induction r with
  | nil => exact h
  | cons a r ih => exact ih (List.Perm.cons_inv h)

/-- Either side completely exposed determines the unordered pre-gate face. -/
theorem identifies {D : List A} (pu : (u.1 ++ u.2).Perm V) (pv : (v.1 ++ v.2).Perm V)
    (seen : Covers D u) (eq : report D u = report D v) :
    members u.1 = members v.1 := by
  have both := Prod.mk.inj eq
  rcases seen with before | after
  · rw [readSide before both.1]
  · have tail := readSide after both.2
    have p := pu.trans pv.symm
    rw [tail] at p
    exact funext fun a => propext (cancel p).mem_iff

/-- One particular histogram bin decides the candidate face, even if
    its support is tested instead of its full multiplicity. -/
theorem oneBin {D : List A} (runs : Complete V L xs)
    (perm : (u.1 ++ u.2).Perm V) (ne : u.1 ≠ []) (seen : Covers D u) :
    0 < bin xs D (report D u) ↔ L (members u.1) := by
  rw [positive]
  constructor
  · rintro ⟨v,h,eq⟩
    obtain ⟨p,_,face⟩ := (runs v).mp h
    rw [identifies perm p seen eq.symm]
    exact face
  · exact fun face => ⟨u,(runs u).mpr ⟨perm,ne,face⟩,rfl⟩

omit [DecidableEq A] in
theorem chooseSide (uniq : V.Nodup) (perm : (u.1 ++ u.2).Perm V)
    (small : u.1.length ≤ k ∨ u.2.length ≤ k) :
    ∃ D, Watch V k D ∧ Covers D u := by
  have nd := List.pairwise_append.mp (perm.nodup_iff.mpr uniq)
  rcases small with left | right
  · exact ⟨u.1,⟨nd.1,fun a h => perm.mem_iff.mp (List.mem_append.mpr (Or.inl h)),left⟩,
      Or.inl (fun _ h => h)⟩
  · exact ⟨u.2,⟨nd.2.1,fun a h => perm.mem_iff.mp (List.mem_append.mpr (Or.inr h)),right⟩,
      Or.inr (fun _ h => h)⟩

/-- The weaker observation model retains only the support of each histogram. -/
def SameSupport (V : List A) (k : Nat) (xs ys : List (Word A)) : Prop :=
  ∀ D, Watch V k D → ∀ r, (0 < bin xs D r ↔ 0 < bin ys D r)

theorem Agree.support (h : Agree V k xs ys) : SameSupport V k xs ys := by
  intro D watch r
  rw [h D watch r]

theorem layer (uniq : V.Nodup) (cx : Complete V L xs) (cy : Complete V R ys)
    (same : SameSupport V k xs ys) (perm : (u.1 ++ u.2).Perm V)
    (ne : u.1 ≠ []) (small : u.1.length ≤ k ∨ u.2.length ≤ k) :
    L (members u.1) ↔ R (members u.1) := by
  obtain ⟨D,watch,seen⟩ := chooseSide uniq perm small
  rw [← oneBin cx perm ne seen,← oneBin cy perm ne seen]
  exact same D watch _

omit [DecidableEq A] in
theorem represent (S : A → Prop) (inside : ∀ a, S a → a ∈ V) :
    ∃ w : Word A, (w.1 ++ w.2).Perm V ∧ members w.1 = S := by
  letI := Classical.propDecidable
  let p := fun a => decide (S a)
  refine ⟨(V.filter p,V.filter (fun a => !p a)),List.filter_append_perm p V,?_⟩
  funext a
  apply propext
  change a ∈ V.filter p ↔ S a
  simpa [p] using (show (a ∈ V ∧ S a) ↔ S a from
    ⟨fun h => h.2,fun h => ⟨inside a h,h⟩⟩)

theorem recover (uniq : V.Nodup) (cx : Complete V L xs) (cy : Complete V R ys)
    (empty : L (members []) ↔ R (members []))
    (same : SameSupport V k xs ys) (bound : V.length ≤ 2*k+1)
    (S : A → Prop) (inside : ∀ a, S a → a ∈ V) : L S ↔ R S := by
  obtain ⟨w,perm,rfl⟩ := represent S inside
  by_cases h : w.1 = []
  · rw [h]
    exact empty
  · apply layer uniq cx cy same perm h
    have len := perm.length_eq
    rw [List.length_append] at len
    omega

/-- A difference with identical k-label timing histograms costs at least
    2k+2 numbered switches, or 2k+3 switches including the gate. -/
theorem lower (uniq : V.Nodup) (cx : Complete V L xs) (cy : Complete V R ys)
    (empty : L (members []) ↔ R (members [])) (same : Agree V k xs ys)
    (S : A → Prop) (inside : ∀ a, S a → a ∈ V) (diff : ¬ (L S ↔ R S)) :
    2*k+3 ≤ V.length + 1 := by
  by_cases h : V.length ≤ 2*k+1
  · exact False.elim (diff (recover uniq cx cy empty same.support h S inside))
  · omega


/- Explicit finite censuses. Permute the numbered switches, then cut
   the list at each possible gate position. Keep only legal releases. -/

omit [DecidableEq A] in
theorem bindUnique {B : Type} (f : A → List B) (s : List A) (hs : s.Nodup)
    (each : ∀ a, a ∈ s → (f a).Nodup)
    (disjoint : ∀ a b z, z ∈ f a → z ∈ f b → a = b) :
    (s.bind f).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hs
    rw [List.bind_cons]
    apply List.pairwise_append.mpr
    refine ⟨each a (by simp),ih tail (fun b h => each b (by simp [h])),?_⟩
    rintro x hx y hy rfl
    obtain ⟨b,hb,mem⟩ := List.mem_bind.mp hy
    exact fresh ((disjoint a b x hx mem).symm ▸ hb)

def permute : Nat → List A → List (List A)
  | 0, _ => [[]]
  | n+1, s => s.bind fun a => (permute n (s.erase a)).map (List.cons a)

theorem permuteUnique (n : Nat) (s : List A) (hs : s.Nodup) :
    (permute n s).Nodup := by
  induction n generalizing s with
  | zero => simp [permute]
  | succ n ih =>
    rw [permute]
    apply bindUnique _ _ hs
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) (ih _ (hs.erase a))
    · intro a b z ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,eq⟩ := List.mem_map.mp hb
      exact (List.cons.inj eq).1.symm

theorem permuteMem (n : Nat) (s w : List A) (len : s.length = n) :
    w ∈ permute n s ↔ w.Perm s := by
  induction n generalizing s w with
  | zero =>
    have z := List.length_eq_zero.mp len
    subst s
    simp [permute]
  | succ n ih =>
    have shorter (a) (ha : a ∈ s) : (s.erase a).length = n := by
      rw [List.length_erase_of_mem ha,len]
      omega
    rw [permute,List.mem_bind]
    constructor
    · rintro ⟨a,ha,m⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact (List.Perm.cons a ((ih _ _ (shorter a ha)).mp hx)).trans
        (List.perm_cons_erase ha).symm
    · intro h
      cases w with
      | nil =>
        have hlen := h.length_eq
        simp [len] at hlen
      | cons a w =>
        have ha : a ∈ s := h.mem_iff.mp (by simp)
        refine ⟨a,ha,List.mem_map.mpr ⟨w,?_,rfl⟩⟩
        exact (ih _ _ (shorter a ha)).mpr (List.Perm.cons_inv
          (h.trans (List.perm_cons_erase ha)))

def cuts : List A → List (Word A)
  | [] => [([],[])]
  | x::s => ([],x::s) :: (cuts s).map (fun w => (x::w.1,w.2))

omit [DecidableEq A] in
theorem cutsMem (s : List A) (w : Word A) : w ∈ cuts s ↔ w.1 ++ w.2 = s := by
  obtain ⟨a,b⟩ := w
  induction s generalizing a with
  | nil => simp [cuts]
  | cons x s ih =>
    cases a with
    | nil => simp [cuts,List.mem_map]
    | cons y a =>
      simp [cuts,List.mem_map,Prod.exists,ih,eq_comm]
      exact and_comm

omit [DecidableEq A] in
theorem cutsUnique (s : List A) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons x s ih =>
    rw [cuts,List.nodup_cons]
    refine ⟨by simp [List.mem_map],List.pairwise_map.mpr ?_⟩
    apply List.Pairwise.imp _ ih
    intro a b ne eq
    have p := Prod.mk.inj eq
    exact ne (Prod.ext (List.cons.inj p.1).2 p.2)

def orders (V : List A) (accept : List A → Bool) : List (Word A) :=
  ((permute V.length V).bind cuts).filter fun w => !w.1.isEmpty && accept w.1

theorem ordersUnique (V : List A) (accept : List A → Bool) (h : V.Nodup) :
    (orders V accept).Nodup := by
  unfold orders
  apply List.Pairwise.filter
  apply bindUnique _ _ (permuteUnique _ _ h)
  · exact fun s _ => cutsUnique s
  · intro s t w hs ht
    exact ((cutsMem s w).mp hs).symm.trans ((cutsMem t w).mp ht)

theorem ordersComplete (V : List A) (accept : List A → Bool)
    (spec : ∀ s, accept s = true ↔ L (members s)) :
    Complete V L (orders V accept) := by
  intro w
  have full : w ∈ (permute V.length V).bind cuts ↔ (w.1 ++ w.2).Perm V := by
    rw [List.mem_bind]
    constructor
    · rintro ⟨s,hs,hw⟩
      rw [(cutsMem s w).mp hw]
      exact (permuteMem _ _ _ rfl).mp hs
    · intro p
      exact ⟨_,(permuteMem _ _ _ rfl).mpr p,(cutsMem _ _).mpr rfl⟩
  simp [orders,List.mem_filter,full,Legal,spec]

/-- The face predicate need not be computable. A Boolean implementation,
    if available, can be supplied directly to ordersComplete above. -/
noncomputable def census (V : List A) (L : Family A) : List (Word A) :=
  orders V (fun s => @decide (L (members s)) (Classical.propDecidable _))

theorem censusUnique (h : V.Nodup) : (census V L).Nodup := ordersUnique _ _ h

theorem censusComplete : Complete V L (census V L) := by
  unfold census
  apply ordersComplete
  intro s
  simp

/-- Direct version for one copy of each shortest labelled order. -/
theorem timing (uniq : V.Nodup) (empty : L (members []) ↔ R (members []))
    (same : Agree V k (census V L) (census V R)) (bound : V.length ≤ 2*k+1)
    (S : A → Prop) (inside : ∀ a, S a → a ∈ V) : L S ↔ R S :=
  recover uniq censusComplete censusComplete empty same.support bound S inside

end GateTiming
