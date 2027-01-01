import GateTiming
import GateParity

/-!
This file joins the lower-bound model to the parity proof. It constructs
the histograms rather than assuming two lists of all successful plays.
The observations count each permitted permutation with one gate cut once.
Use python -B lab/check_gate.py for a build-free check with Lean 4.12.
-/

namespace GateThreshold

open GateTiming

abbrev Common := List Nat → Prop

def allowed (d p : Nat) (shared : Common) (s : List Nat) : Prop :=
  (GateParity.Full d s ∧ GateParity.seconds d s % 2 = p) ∨
    (¬ GateParity.Full d s ∧ shared s)

/-- For nontransversals the minimal example accepts all smaller sets and
the two common fans. The first label in each pair has an even index. -/
def fans (d : Nat) (s : List Nat) : Prop :=
  s.length < d ∨ (s.length = d ∧ ∃ i j, i < 2 ∧ i < d ∧ j < d ∧ i ≠ j ∧
    ∀ x, x ∈ s ↔ x = 2*i+1 ∨ (∃ r, r < d ∧ r ≠ j ∧ x = 2*r))

def invariant (shared : Common) : Prop :=
  ∀ u v, u.Perm v → (shared u ↔ shared v)

theorem fansInvariant (d : Nat) : invariant (fans d) := by
  intro u v perm
  simp only [fans, perm.length_eq, perm.mem_iff]

def family (d p : Nat) (shared : Common) : Family Nat :=
  fun S => ∃ s, s.Nodup ∧ S = members s ∧ allowed d p shared s

private theorem once {A : Type} [DecidableEq A] {s : List A} (h : s.Nodup) (x : A) :
    s.count x = if x ∈ s then 1 else 0 := by
  induction s with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨new,rest⟩ := List.nodup_cons.mp h
    by_cases e : x = y
    · subst y
      simp [List.count_cons,ih rest,new]
    · simp [List.count_cons,ih rest,e,Ne.symm e]

theorem read {s : List Nat} {d p : Nat} {shared : Common} (ok : invariant shared)
    (h : s.Nodup) : family d p shared (members s) ↔ allowed d p shared s := by
  constructor
  · rintro ⟨u,nd,eq,test⟩
    have perm : s.Perm u := by
      apply List.perm_iff_count.mpr
      intro x
      have mem : x ∈ s ↔ x ∈ u := Iff.of_eq (congrFun eq x)
      rw [once h,once nd]
      by_cases m : x ∈ s
      · rw [if_pos m,if_pos (mem.mp m)]
      · rw [if_neg m,if_neg (mt mem.mpr m)]
    have cnt (a : Nat) : GateParity.seconds a s = GateParity.seconds a u := by
      induction a with
      | zero => rfl
      | succ n ih => simp only [GateParity.seconds, ih, perm.mem_iff]
    simpa only [allowed, GateParity.Full, cnt, perm.length_eq, perm.mem_iff, ok s u perm]
      using test
  · exact fun test => ⟨s,h,rfl,test⟩

def convert (w : Word Nat) : GateParity.Word := ⟨w.1, w.2⟩

noncomputable def runs (n d p : Nat) (shared : Common) : List GateParity.Word :=
  (census (List.range n) (family d p shared)).map convert

theorem complete (n d p : Nat) {shared : Common} (ok : invariant shared) :
    GateParity.Census n d shared p (runs n d p shared) := by
  constructor
  · apply List.Pairwise.map convert _ (censusUnique (List.nodup_range n))
    rintro ⟨a,b⟩ ⟨c,e⟩ neq same
    exact neq (Prod.ext (congrArg GateParity.Word.before same)
                        (congrArg GateParity.Word.after same))
  · rintro ⟨s,t⟩
    have mem : GateParity.Word.mk s t ∈ runs n d p shared ↔
        (s,t) ∈ census (List.range n) (family d p shared) := by
      rw [runs, List.mem_map]
      constructor
      · rintro ⟨⟨u,v⟩,inList,e⟩
        change GateParity.Word.mk u v = GateParity.Word.mk s t at e
        cases e
        exact inList
      · exact fun h => ⟨(s,t),h,rfl⟩
    rw [mem, censusComplete]
    by_cases perm : (s ++ t).Perm (List.range n)
    · have nd : s.Nodup := (List.pairwise_append.mp
        (perm.nodup_iff.mpr (List.nodup_range n))).1
      simp only [Legal,perm,true_and,read ok nd,allowed,GateParity.Accepts,
                 GateParity.Valid]
    · simp [Legal, GateParity.Accepts, GateParity.Valid, perm]

private theorem counts {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (r : A) (out : List A) :
    @List.count A instBEqOfDecidableEq r out = List.count r out := by
  induction out with
  | nil => rfl
  | cons hd tl ih =>
    rw [@List.count_cons A instBEqOfDecidableEq, @List.count_cons A _ r hd tl, ih]
    by_cases h : hd = r
    · subst hd; simp [instBEqOfDecidableEq]
    · simp [instBEqOfDecidableEq, h]

theorem bins (watch : List Nat) (r : Report Nat) (n d p : Nat) (shared : Common) :
    GateParity.bin (runs n d p shared) watch r =
      bin (census (List.range n) (family d p shared)) watch r := by
  unfold GateParity.bin runs bin
  rw [List.map_map]
  have e : GateParity.report watch ∘ convert = report watch := by
    have label : GateParity.see watch = showLabel watch := by
      funext a
      by_cases m : a ∈ watch <;> simp [GateParity.see,showLabel,m]
    funext w
    simp only [Function.comp_apply,GateParity.report,convert,report,label]
  rw [e]
  letI : BEq Nat := instBEqOfDecidableEq
  exact counts r _

theorem indistinguishable {n d k : Nat} (room : 2*d ≤ n) (few : k < d)
    {shared : Common} (ok : invariant shared) :
    Agree (List.range n) k (census (List.range n) (family d 0 shared))
                           (census (List.range n) (family d 1 shared)) := by
  intro watch seen r
  rw [← bins, ← bins]
  exact GateParity.histogram room (Nat.lt_of_le_of_lt seen.2.2 few)
    (complete _ _ _ ok) (complete _ _ _ ok) r

theorem detect {n d : Nat} (room : 2*d ≤ n) (pos : 0 < d)
    {shared : Common} (ok : invariant shared) :
    ¬ Agree (List.range n) d (census (List.range n) (family d 0 shared))
                           (census (List.range n) (family d 1 shared)) := by
  intro h
  obtain ⟨w,r,len,nd,sub,yes,no⟩ := GateParity.sharp pos room
    (complete _ _ 0 ok) (complete _ _ 1 ok)
  have same := h w ⟨nd,fun i m => List.mem_range.mpr (sub i m),Nat.le_of_eq len⟩ r
  rw [← bins,← bins] at same
  omega

private theorem size_le {a b : List Nat} (nd : a.Nodup)
    (sub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have step := List.nodup_cons.mp nd
    have inB := sub x (by simp)
    have aux : ∀ y ∈ xs, y ∈ b.erase x := by
      intro y mem
      have ne : y ≠ x := fun eq => step.1 (eq ▸ mem)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ mem))
    have h := ih step.2 aux
    rw [List.length_erase_of_mem inB] at h
    have pos := List.length_pos_of_mem inB
    rw [List.length_cons]
    omega

/-- Every subset is permitted, so the gate-time check is enough
to guarantee all of the preceding switch positions. -/
theorem closed (d p : Nat) (S T : Nat → Prop)
    (sub : ∀ a, S a → T a) (upper : family d p (fans d) T) :
    family d p (fans d) S := by
  letI : DecidablePred S := fun x => Classical.propDecidable (S x)
  by_cases eq : S = T
  · exact eq.symm ▸ upper
  obtain ⟨t,nd,eqT,allowedT⟩ := upper
  subst T
  have size : t.length ≤ d := by
    rcases allowedT with ⟨h,_⟩ | ⟨_,h⟩
    · exact Nat.le_of_eq h.1
    · rcases h with h | h
      · exact Nat.le_of_lt h
      · exact Nat.le_of_eq h.1
  let s := t.filter (fun x => decide (S x))
  have nds : s.Nodup := List.Pairwise.filter _ nd
  have es : S = members s := by
    funext x
    apply propext
    simp only [members,s,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub x h,h⟩,fun h => h.2⟩
  have extra : ∃ a, a ∈ t ∧ a ∉ s := by
    apply Classical.byContradiction
    intro h
    apply eq
    funext x
    apply propext
    refine ⟨sub x,fun hx => ?_⟩
    rw [es]
    exact Classical.byContradiction (fun bad => h ⟨x,hx,bad⟩)
  obtain ⟨a,inside,fresh⟩ := extra
  have inc : ∀ x ∈ a :: s, x ∈ t := by
    intro x mem
    rcases List.mem_cons.mp mem with same | m
    · exact same.symm ▸ inside
    · exact (List.mem_filter.mp m).1
  have sizeS := size_le (List.nodup_cons.mpr ⟨fresh,nds⟩) inc
  rw [List.length_cons] at sizeS
  have lt : s.length < d := by omega
  exact ⟨s,nds,es,Or.inr ⟨fun f => (Nat.ne_of_lt lt) f.1,Or.inl lt⟩⟩

/-- At 2k+2 numbered switches and one gate, the order-k profiles
coincide. Some order-(k+1) observation distinguishes the boards. -/
theorem threshold (k : Nat) :
    let V := List.range (2*k+2)
    let board := fun p => family (k+1) p (fans (k+1))
    let play := fun p => census V (board p)
    (∀ p S T, (∀ a, S a → T a) → board p T → board p S) ∧
    Agree V k (play 0) (play 1) ∧ ¬Agree V (k+1) (play 0) (play 1) := by
  exact ⟨fun p => closed _ p,
    indistinguishable (by omega) (by omega) (fansInvariant _),
    detect (by omega) (by omega) (fansInvariant _)⟩

end GateThreshold
