prelude
import Init

/-!
The top F₂ boundary of the tight paired-label construction in face_trade.md.
Each label is (i,false) for aᵢ or (i,true) for bᵢ. The two distinguished
indices x,y can be any two different members of Fin d. Board parity 0
means even and parity 1 means odd. No homology library is required.
-/

namespace GateBoundary

abbrev Word (d : Nat) := Fin d → Bool
abbrev Face (d : Nat) := Fin d → Bool → Prop
abbrev Chain (d : Nat) := Face d → Bool

variable {d : Nat} {x y i j t : Fin d} {p : Nat}
variable {C : Chain d} {R F : Face d} {w v : Word d}

def sample (w : Word d) (n : Nat) : Bool :=
  if h : n < d then w ⟨n,h⟩ else false

def ones (w : Word d) : Nat → Nat
  | 0 => 0
  | n+1 => ones w n + if sample w n then 1 else 0

def parity (w : Word d) := ones w d % 2

def emptyWord (d : Nat) : Word d := fun _ => false
def single (i : Fin d) : Word d := fun k => decide (k = i)

theorem one_more (hi : w i = true) (lo : v i = false)
    (away : ∀ k, k ≠ i → w k = v k) (n : Nat) :
    ones w n = ones v n + if i.val < n then 1 else 0 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    by_cases e : n = i.val
    · subst n
      simp [ones, sample, hi, lo, ih]
    · have eq : sample w n = sample v n := by
        unfold sample
        split
        · apply away
          intro h
          exact e (congrArg Fin.val h)
        · rfl
      rw [ones,ones,ih,eq]
      split <;> split <;> split <;> omega

theorem flipped (hi : w i = true) (lo : v i = false)
    (away : ∀ k, k ≠ i → w k = v k) : parity w ≠ parity v := by
  have h := one_more hi lo away d
  rw [if_pos i.isLt] at h
  unfold parity
  omega

theorem determined (same : parity w = parity v)
    (away : ∀ k, k ≠ i → w k = v k) : w = v := by
  funext k
  by_cases e : k = i
  · subst k
    cases a : w i <;> cases b : v i
    · rfl
    · exact False.elim (flipped b a (fun k h => (away k h).symm) same.symm)
    · exact False.elim (flipped a b away same)
    · rfl
  · exact away k e

theorem zero_count (d n : Nat) : ones (emptyWord d) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones, ih]
    unfold sample
    split <;> rfl

theorem single_parity (i : Fin d) : parity (single i) = 1 := by
  have h := one_more (w := single i) (v := emptyWord d) (i := i)
    (by simp [single]) rfl (by intro k ne; simp [single, ne, emptyWord]) d
  rw [if_pos i.isLt,zero_count] at h
  unfold parity
  rw [h]

def trans (w : Word d) : Face d := fun k bit => w k = bit

/-- Replace aⱼ in the all-a face by bᵢ. The diagonal j=i is Tᵢ. -/
def fan (i j : Fin d) : Face d :=
  fun k bit => if bit then k = i else k ≠ j

theorem diagonal (i : Fin d) : trans (single i) = fan i i := by
  funext k bit
  apply propext
  cases bit <;> simp [trans,single,fan]

private theorem different (n : Nat) (h : n < d) (ne : i.val ≠ n) :
    (⟨n,h⟩ : Fin d) ≠ i := fun eq => ne (congrArg Fin.val eq.symm)

theorem other (h : 3 ≤ d) (i j : Fin d) :
    ∃ t : Fin d, t ≠ i ∧ t ≠ j := by
  by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩
  by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩
  exact ⟨⟨2,by omega⟩,different _ _ (by omega),different _ _ (by omega)⟩

def Top (x y : Fin d) (p : Nat) (F : Face d) : Prop :=
  (∃ w, parity w = p ∧ F = trans w) ∨
  (∃ i j, (i = x ∨ i = y) ∧ i ≠ j ∧ F = fan i j)

def erase (F : Face d) (t : Fin d) (b : Bool) : Face d :=
  fun k bit => F k bit ∧ (k ≠ t ∨ bit ≠ b)

/-- Two different present labels in the same face cannot be deleted
    to produce the same ridge. Counting incident faces once is enough. -/
theorem unique_deletion {b c : Bool} (present : F i b)
    (eq : erase F i b = erase F j c) : i = j ∧ b = c := by
  have gone : ¬ erase F i b i b := by simp [erase]
  rw [eq] at gone
  constructor
  · apply Classical.byContradiction
    intro ne
    exact gone ⟨present,Or.inl ne⟩
  · apply Classical.byContradiction
    intro ne
    exact gone ⟨present,Or.inr ne⟩

/-- A nonzero incidence is deletion of one present label from a
    coefficient-one face. A ridge is represented by its full label set. -/
def Inc (C : Chain d) (R F : Face d) : Prop :=
  C F = true ∧ ∃ t b, F t b ∧ erase F t b = R

/-- Sum over F₂ by counting the coefficient-one incident faces once each.
    Empty ridges and all other unused rows have the empty list. -/
def Even (P : Face d → Prop) : Prop :=
  ∃ l : List (Face d), l.Nodup ∧ (∀ F, F ∈ l ↔ P F) ∧ l.length % 2 = 0

structure Cycle (x y : Fin d) (p : Nat) (C : Chain d) : Prop where
  support : ∀ F, C F = true → Top x y p F
  boundary : ∀ R, Even (Inc C R)

theorem inside (h : Inc C R F) {k b} (hit : R k b) : F k b := by
  obtain ⟨_,t,c,_,rfl⟩ := h
  exact hit.1

theorem mate (H : Cycle x y p C) (h : Inc C R F) :
    ∃ G, Inc C R G ∧ G ≠ F := by
  obtain ⟨l,nd,mem,ev⟩ := H.boundary R
  have atF := (mem F).mpr h
  cases l with
  | nil => simp at atF
  | cons a l =>
    cases l with
    | nil => simp at ev
    | cons b l =>
      have ab : a ≠ b := by
        intro e
        exact (List.nodup_cons.mp nd).1 (by simp [e])
      by_cases e : a = F
      · exact ⟨b, (mem b).mp (by simp), fun t => ab (e.trans t.symm)⟩
      · exact ⟨a, (mem a).mp (by simp), e⟩

theorem pair_even {P : Face d → Prop} {G : Face d} (ne : F ≠ G)
    (a : P F) (b : P G) (only : ∀ H, P H → H = F ∨ H = G) : Even P := by
  refine ⟨[F,G], by simp [ne], ?_, by simp⟩
  intro H
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro e
    cases e with
    | inl e => exact e.symm ▸ a
    | inr e => exact e.symm ▸ b
  · exact only H

/-- Deleting any one of a selected transversal's labels leaves a
    ridge which must also belong to a shared face. A second selected
    transversal would agree off one position and have the same parity. -/
theorem shared_at (H : Cycle x y p C) (hw : parity w = p)
    (act : C (trans w) = true) (t : Fin d) :
    ∃ i j, (i = x ∨ i = y) ∧ ∀ k, k ≠ t → fan i j k (w k) := by
  have inc : Inc C (erase (trans w) t (w t)) (trans w) :=
    ⟨act,t,w t,rfl,rfl⟩
  obtain ⟨G,g,neq⟩ := mate H inc
  have stay : ∀ k, k ≠ t → G k (w k) :=
    fun _ ne => inside g ⟨rfl,Or.inl ne⟩
  cases H.support G g.1 with
  | inl ht =>
    obtain ⟨v,hv,rfl⟩ := ht
    have e : v = w := determined (i := t) (hv.trans hw.symm) stay
    exact False.elim (neq (congrArg trans e))
  | inr hf =>
    obtain ⟨i,j,sp,_,rfl⟩ := hf
    exact ⟨i,j,sp,stay⟩

theorem surviving_word (h : 3 ≤ d) (H : Cycle x y p C)
    (hw : parity w = p) (act : C (trans w) = true) :
    w = emptyWord d ∨ ∃ i, (i = x ∨ i = y) ∧ w = single i := by
  by_cases some : ∃ i, w i = true
  · obtain ⟨i,hi⟩ := some
    have unique : ∀ j, w j = true → (i = x ∨ i = y) ∧ i = j := by
      intro j hj
      obtain ⟨t,ti,tj⟩ := other h i j
      obtain ⟨k,l,sp,hit⟩ := shared_at H hw act t
      have ik : i = k := by simpa [fan,hi] using hit i (Ne.symm ti)
      have jk : j = k := by simpa [fan,hj] using hit j (Ne.symm tj)
      exact ⟨ik.symm ▸ sp,ik.trans jk.symm⟩
    right
    refine ⟨i,(unique i hi).1,?_⟩
    funext j
    by_cases e : j = i
    · subst j
      simp [single,hi]
    · have hj : w j ≠ true := fun a => e (unique j a).2.symm
      simp [single,e,hj]
  · left
    funext i
    have hi : w i ≠ true := fun a => some ⟨i,a⟩
    simp [emptyWord,hi]

theorem reduced (h : 3 ≤ d) (H : Cycle x y p C) (act : C F = true) :
    (p = 0 ∧ F = trans (emptyWord d)) ∨
    ∃ i j, (i = x ∨ i = y) ∧ (i ≠ j ∨ p = 1) ∧ F = fan i j := by
  cases H.support F act with
  | inl ht =>
    obtain ⟨w,pw,rfl⟩ := ht
    cases surviving_word h H pw act with
    | inl e =>
      subst w
      left
      exact ⟨by rw [← pw,parity,zero_count],rfl⟩
    | inr e =>
      obtain ⟨i,sp,rfl⟩ := e
      exact Or.inr ⟨i,i,sp,Or.inr (pw.symm.trans (single_parity i)),diagonal i⟩
  | inr hf =>
    obtain ⟨i,j,sp,ne,eq⟩ := hf
    exact Or.inr ⟨i,j,sp,Or.inl ne,eq⟩

theorem carries (i j : Fin d) : fan i j i true := by simp [fan]

theorem fan_ne_empty (i j : Fin d) : fan i j ≠ trans (emptyWord d) := by
  intro eq
  have h := carries i j
  rw [eq] at h
  simp [trans,emptyWord] at h

theorem fan_inj {k l : Fin d} (eq : fan i j = fan k l) :
    i = k ∧ j = l := by
  constructor
  · have h := carries i j
    rw [eq] at h
    exact h
  · apply Classical.byContradiction
    intro ne
    have h : fan k l j false := ne
    rw [← eq] at h
    exact h rfl

/-- Removing the sole b forgets its index. Any incident fan must omit
    the same a as before. -/
theorem erase_b (i k j : Fin d) :
    erase (fan i j) i true = erase (fan k j) k true := by
  funext r bit
  cases bit <;> simp [erase,fan]

theorem hits_b {k l : Fin d}
    (inc : Inc C (erase (fan i j) i true) (fan k l)) : l = j := by
  apply Classical.byContradiction
  intro ne
  have hit : erase (fan i j) i true l false := ⟨ne,Or.inr (by decide)⟩
  exact inside inc hit rfl

/-- Removing an a forgets which of two a labels was missing first. -/
theorem erase_a (i j t : Fin d) :
    erase (fan i j) t false = erase (fan i t) j false := by
  funext r bit
  cases bit <;> simp [erase,fan,and_comm]

theorem hits_a {k l : Fin d}
    (inc : Inc C (erase (fan i j) t false) (fan k l)) :
    k = i ∧ (l = j ∨ l = t) := by
  have hit : erase (fan i j) t false i true :=
    ⟨carries i j,Or.inr (by decide)⟩
  have ik : i = k := inside inc hit
  refine ⟨ik.symm,?_⟩
  by_cases e : l = j
  · exact Or.inl e
  right
  apply Classical.byContradiction
  intro ne
  have hit' : erase (fan i j) t false l false := ⟨e,Or.inl ne⟩
  exact inside inc hit' rfl

theorem whole_row (h : 3 ≤ d) (H : Cycle x y p C)
    (act : C (fan i j) = true) (t : Fin d) : C (fan i t) = true := by
  by_cases same : t = j
  · exact same.symm ▸ act
  have inc : Inc C (erase (fan i j) t false) (fan i j) :=
    ⟨act,t,false,same,rfl⟩
  obtain ⟨G,g,ne⟩ := mate H inc
  cases reduced h H g.1 with
  | inl pure =>
    have hit : erase (fan i j) t false i true :=
      ⟨carries i j,Or.inr (by decide)⟩
    have b := inside g hit
    rw [pure.2] at b
    simp [trans,emptyWord] at b
  | inr rem =>
    obtain ⟨k,l,_,_,rfl⟩ := rem
    obtain ⟨rfl,e⟩ := hits_a g
    cases e with
    | inl same => exact False.elim (ne (by rw [same]))
    | inr same => exact same ▸ g.1

theorem active_row_odd (h : 3 ≤ d) (H : Cycle x y p C)
    (act : C (fan i j) = true) : p = 1 := by
  have diag := whole_row h H act i
  cases reduced h H diag with
  | inl e => exact False.elim (fan_ne_empty i i e.2)
  | inr e =>
    obtain ⟨k,l,_,admissible,eq⟩ := e
    obtain ⟨rfl,rfl⟩ := fan_inj eq
    exact admissible.resolve_left (fun no => no rfl)

theorem has_row (h : 3 ≤ d) (H : Cycle x y p C) (act : C F = true) :
    ∃ i j, (i = x ∨ i = y) ∧ C (fan i j) = true := by
  cases reduced h H act with
  | inr e =>
    obtain ⟨i,j,sp,_,rfl⟩ := e
    exact ⟨i,j,sp,act⟩
  | inl e =>
    obtain ⟨_,rfl⟩ := e
    have inc : Inc C (erase (trans (emptyWord d)) x false) (trans (emptyWord d)) :=
      ⟨act,x,false,rfl,rfl⟩
    obtain ⟨G,g,ne⟩ := mate H inc
    obtain ⟨i,j,sp,_,rfl⟩ :=
      (reduced h H g.1).resolve_left (fun e => ne e.2)
    exact ⟨i,j,sp,g.1⟩

def zero (d : Nat) : Chain d := fun _ => false

noncomputable def doubleFan (x y : Fin d) : Chain d := by
  let _ := Classical.propDecidable
  exact fun F => decide (∃ i j, (i = x ∨ i = y) ∧ F = fan i j)

theorem active_double :
    doubleFan x y F = true ↔ ∃ i j, (i = x ∨ i = y) ∧ F = fan i j := by
  simp [doubleFan]

theorem nontrivial (x y : Fin d) : doubleFan x y ≠ zero d := by
  have h : doubleFan x y (fan x x) = true :=
    active_double.mpr ⟨x,x,Or.inl rfl,rfl⟩
  intro e
  rw [e] at h
  contradiction

theorem both_rows (h : 3 ≤ d) (H : Cycle x y 1 C)
    (sp : i = x ∨ i = y) (act : C (fan i j) = true) :
    ∀ k, k = x ∨ k = y → ∀ l, C (fan k l) = true := by
  have inc : Inc C (erase (fan i j) i true) (fan i j) :=
    ⟨act,i,true,carries i j,rfl⟩
  obtain ⟨G,g,ne⟩ := mate H inc
  obtain ⟨r,s,spr,_,rfl⟩ :=
    (reduced h H g.1).resolve_left (fun e => absurd e.1 (by decide))
  have eq : s = j := hits_b g
  subst s
  intro k spk l
  by_cases ki : k = i
  · subst k
    exact whole_row h H act l
  have kr : k = r := by
    cases sp <;> cases spr <;> cases spk <;> simp_all
  subst k
  exact whole_row h H g.1 l

theorem forced (h : 3 ≤ d) (H : Cycle x y p C) (act : C F = true) :
    p = 1 ∧ C = doubleFan x y := by
  obtain ⟨i,j,sp,a⟩ := has_row h H act
  have odd := active_row_odd h H a
  subst p
  refine ⟨rfl,?_⟩
  funext G
  apply Bool.eq_iff_iff.mpr
  rw [active_double]
  constructor
  · intro hg
    obtain ⟨k,l,sp',_,eq⟩ := (reduced h H hg).resolve_left (fun e => absurd e.1 (by decide))
    exact ⟨k,l,sp',eq⟩
  · intro e
    obtain ⟨k,l,sp',rfl⟩ := e
    exact both_rows h H sp a k sp' l

theorem zero_cycle (x y : Fin d) (p : Nat) : Cycle x y p (zero d) := by
  constructor
  · intro F h
    contradiction
  · intro R
    exact ⟨[],by simp,by simp [Inc,zero],by simp⟩

/-- An odd fan's b-deletion ridge is shared by exactly the two rows
    in one column. -/
theorem even_b (ne : x ≠ y) (i j : Fin d) :
    Even (Inc (doubleFan x y) (erase (fan i j) i true)) := by
  apply pair_even (F := fan x j) (G := fan y j)
  · exact fun e => ne (fan_inj e).1
  · exact ⟨active_double.mpr ⟨x,j,Or.inl rfl,rfl⟩,x,true,carries x j,erase_b x i j⟩
  · exact ⟨active_double.mpr ⟨y,j,Or.inr rfl,rfl⟩,y,true,carries y j,erase_b y i j⟩
  · intro H hit
    obtain ⟨k,l,sp,rfl⟩ := active_double.mp hit.1
    have eq := hits_b hit
    subst l
    cases sp with
    | inl e => exact Or.inl (by rw [e])
    | inr e => exact Or.inr (by rw [e])

/-- An odd fan's a-deletion ridge is shared by exactly two columns
    of the same row. -/
theorem even_a (sp : i = x ∨ i = y) (ne : t ≠ j) :
    Even (Inc (doubleFan x y) (erase (fan i j) t false)) := by
  apply pair_even (F := fan i j) (G := fan i t)
  · exact fun e => ne (fan_inj e).2.symm
  · exact ⟨active_double.mpr ⟨i,j,sp,rfl⟩,t,false,ne,rfl⟩
  · exact ⟨active_double.mpr ⟨i,t,sp,rfl⟩,j,false,Ne.symm ne,erase_a i t j⟩
  · intro H hit
    obtain ⟨k,l,_,rfl⟩ := active_double.mp hit.1
    obtain ⟨rfl,e⟩ := hits_a hit
    cases e with
    | inl eq => exact Or.inl (by rw [eq])
    | inr eq => exact Or.inr (by rw [eq])

theorem double_cycle (ne : x ≠ y) : Cycle x y 1 (doubleFan x y) := by
  constructor
  · intro F act
    obtain ⟨i,j,sp,rfl⟩ := active_double.mp act
    by_cases eq : i = j
    · subst j
      exact Or.inl ⟨single i,single_parity i,(diagonal i).symm⟩
    · exact Or.inr ⟨i,j,sp,eq,rfl⟩
  · intro R
    by_cases used : ∃ F, Inc (doubleFan x y) R F
    · obtain ⟨F,act,t,b,mem,rfl⟩ := used
      obtain ⟨i,j,sp,rfl⟩ := active_double.mp act
      cases b with
      | true =>
        have ti : t = i := mem
        subst t
        exact even_b ne i j
      | false => exact even_a sp mem
    · refine ⟨[],by simp,?_,by simp⟩
      intro F
      have none : ¬ Inc (doubleFan x y) R F := fun h => used ⟨F,h⟩
      simp [none]

/-- Exact cycle classification in top degree d−1. There is one possible
    nonzero vector on odd boards and none on even boards. -/
theorem classify (h : 3 ≤ d) (ne : x ≠ y) :
    Cycle x y p C ↔ C = zero d ∨ (p = 1 ∧ C = doubleFan x y) := by
  constructor
  · intro H
    by_cases some : ∃ F, C F = true
    · obtain ⟨F,act⟩ := some
      exact Or.inr (forced h H act)
    · left
      funext F
      have off : C F ≠ true := fun a => some ⟨F,a⟩
      simp [zero,off]
  · intro e
    cases e with
    | inl e => exact e.symm ▸ zero_cycle x y p
    | inr e =>
      obtain ⟨rfl,rfl⟩ := e
      exact double_cycle ne

theorem even_kernel (h : 3 ≤ d) (ne : x ≠ y) :
    Cycle x y 0 C ↔ C = zero d := by
  rw [classify h ne]
  simp

theorem odd_kernel (h : 3 ≤ d) (ne : x ≠ y) :
    Cycle x y 1 C ↔ C = zero d ∨ C = doubleFan x y := by
  rw [classify h ne]
  simp

/-- One Boolean degree of freedom, witnessed on the specific face Tₓ.
    Either bit occurs and each selects exactly one odd-board top cycle. -/
theorem one_bit (h : 3 ≤ d) (ne : x ≠ y) (b : Bool) :
    ∃ C : Chain d, Cycle x y 1 C ∧ C (fan x x) = b ∧
      ∀ D, Cycle x y 1 D → D (fan x x) = b → D = C := by
  have onFace : doubleFan x y (fan x x) = true :=
    active_double.mpr ⟨x,x,Or.inl rfl,rfl⟩
  cases b with
  | false =>
    refine ⟨zero d,zero_cycle x y 1,rfl,?_⟩
    intro D H off
    exact ((odd_kernel h ne).mp H).resolve_right (by
      intro eq
      rw [eq,onFace] at off
      contradiction)
  | true =>
    refine ⟨doubleFan x y,double_cycle ne,onFace,?_⟩
    intro D H hit
    exact ((odd_kernel h ne).mp H).resolve_left (by
      intro eq
      rw [eq] at hit
      contradiction)

end GateBoundary
