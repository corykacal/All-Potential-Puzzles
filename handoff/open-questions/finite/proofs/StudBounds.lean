-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
/-!
How many studs a lock needs.

A stud is a pair of positions of two bars that collide. All bars are visible here.

* `hall`: Hall's theorem on distinct representatives, for finite lists.
* `stud_bound`: a lock for "at least one of k is on" with no hidden bar has at least as many studs
  as it has off positions minus k-1.
* `lock_studs`: in a lock on three bars any two bars share a stud between off positions and at most
  one bar has a single off position. So it has at least three studs and eight positions.
* `alike_studs`: a machine on three bars for "never all three alike" has at least six studs and ten
  positions.

`Machine`, `View`, `Realizes`, `Some` are those of PairGates.lean. The tracks may be of any length.
See research/bars/or_bars.md and research/bars/two_fit.md.
-/

namespace StudBounds

open PairGates

/-! ## Counting in lists -/

section Lists

open Classical

variable {α β : Type}

/-- The number of entries with the property `p`. -/
noncomputable def cnt (X : List α) (p : α → Prop) : Nat := (X.filter fun x => decide (p x)).length

theorem cnt_cons (x : α) (X : List α) (p : α → Prop) :
    cnt (x :: X) p = (if p x then 1 else 0) + cnt X p := by
  unfold cnt
  by_cases h : p x
  · rw [List.filter_cons_of_pos (by simpa using h),if_pos h,List.length_cons]; omega
  · rw [List.filter_cons_of_neg (by simpa using h),if_neg h]; omega

theorem cnt_mono {p q : α → Prop} (X : List α) (h : ∀ x, x ∈ X → p x → q x) : cnt X p ≤ cnt X q := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons x X ih =>
    rw [cnt_cons,cnt_cons]
    have := ih fun y m => h y (.tail _ m)
    have := h x (.head _)
    by_cases k : p x
    · rw [if_pos k,if_pos (this k)]; omega
    · rw [if_neg k]; omega

theorem cnt_or (X : List α) (p q : α → Prop) :
    cnt X (fun x => p x ∨ q x) = cnt X p + cnt X fun x => q x ∧ ¬ p x := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [cnt_cons,cnt_cons,cnt_cons,ih]
    by_cases a : p x <;> by_cases b : q x <;> simp [a,b] <;> omega

theorem cnt_filter (X : List α) (p q : α → Prop) [DecidablePred p] :
    cnt (X.filter fun x => decide (p x)) q = cnt X fun x => q x ∧ p x := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [cnt_cons]
    by_cases a : p x
    · rw [List.filter_cons_of_pos (by simpa using a),cnt_cons,ih]; simp [a]
    · rw [List.filter_cons_of_neg (by simpa using a),ih]; simp [a]

theorem cnt_all (X : List α) (p : α → Prop) (h : ∀ x, x ∈ X → p x) : cnt X p = X.length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [cnt_cons,if_pos (h x (.head _)),ih fun y m => h y (.tail _ m),List.length_cons]; omega

theorem cnt_one (X : List α) (p : α → Prop) (h : 1 ≤ cnt X p) : ∃ x, x ∈ X ∧ p x := by
  apply Classical.byContradiction
  intro none
  induction X with
  | nil => exact Nat.not_succ_le_zero 0 h
  | cons x X ih =>
    rw [cnt_cons,if_neg fun k => none ⟨x,.head _,k⟩] at h
    exact ih (by omega) fun ⟨y,m,k⟩ => none ⟨y,.tail _ m,k⟩

/-- Taking one value out of a list without repetition costs at most one entry. -/
theorem drop_one {X : List α} (nd : X.Nodup) (a : α) :
    X.length ≤ (X.filter fun x => decide (x ≠ a)).length + 1 := by
  induction X with
  | nil => exact Nat.zero_le _
  | cons x X ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.1 nd
    by_cases e : x = a
    · have : X.filter (fun y => decide (y ≠ a)) = X := List.filter_eq_self.2 fun y m =>
        decide_eq_true fun k => out (e ▸ k ▸ m)
      rw [List.filter_cons_of_neg (by simpa using e),this]; exact Nat.le_refl _
    · rw [List.filter_cons_of_pos (by simpa using e)]
      have := ih nd
      simp only [List.length_cons]; omega

theorem nodup_filter {X : List α} (nd : X.Nodup) (p : α → Bool) : (X.filter p).Nodup :=
  List.Pairwise.sublist (List.filter_sublist X) nd

/-- A list without repetition inside another list is not longer. -/
theorem sub_length : ∀ {S B : List α}, S.Nodup → (∀ x, x ∈ S → x ∈ B) → S.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | x :: S, B, nd, sub => by
    obtain ⟨out,nd⟩ := List.nodup_cons.1 nd
    obtain ⟨l,r,e⟩ := List.append_of_mem (sub x (.head _))
    have := sub_length (B := l ++ r) nd fun y m => by
      have := sub y (.tail _ m)
      rw [e] at this
      rcases List.mem_append.1 this with k | k
      · exact List.mem_append_left _ k
      · cases k with
        | head => exact absurd m out
        | tail _ k => exact List.mem_append_right _ k
    rw [e]
    simp only [List.length_append,List.length_cons] at *
    omega

/-! ## Hall's theorem -/

/-- `x` can be used by one of the members of `T`. -/
def Met (R : β → α → Prop) (T : List β) (x : α) : Prop := ∃ i, i ∈ T ∧ R i x

theorem met_append (R : β → α → Prop) (S T : List β) (X : List α) :
    cnt X (Met R (S ++ T)) = cnt X (Met R S) + cnt X fun x => Met R T x ∧ ¬ Met R S x := by
  rw [← cnt_or]
  congr
  funext x
  apply propext
  constructor
  · rintro ⟨i,m,r⟩
    rcases List.mem_append.1 m with k | k
    · exact Or.inl ⟨i,k,r⟩
    · exact Or.inr ⟨i,k,r⟩
  · rintro (⟨i,m,r⟩ | ⟨i,m,r⟩)
    · exact ⟨i,List.mem_append_left _ m,r⟩
    · exact ⟨i,List.mem_append_right _ m,r⟩

theorem join_nodup {S T B : List β} (hS : S.Nodup) (hT : T.Nodup)
    (apart : ∀ i, i ∈ T → i ∈ B ∧ i ∉ S) : (S ++ T).Nodup := by
  refine List.pairwise_append.2 ⟨hS,hT,?_⟩
  intro i m j k e
  exact (apart j k).2 (e ▸ m)

/-- **Hall's theorem.** If every set of members meets at least as many entries of `X` as it has
members, all members can be given different entries. -/
theorem hall [Nonempty α] (R : β → α → Prop) : ∀ (n : Nat) (B : List β) (X : List α), B.length ≤ n →
    B.Nodup → X.Nodup →
    (∀ T, T.Nodup → (∀ i, i ∈ T → i ∈ B) → T.length ≤ cnt X (Met R T)) →
    ∃ f : β → α, (∀ i, i ∈ B → f i ∈ X ∧ R i (f i)) ∧
      ∀ i j, i ∈ B → j ∈ B → i ≠ j → f i ≠ f j := by
  intro n
  induction n with
  | zero =>
    intro B X le _ _ h
    have : B = [] := List.length_eq_zero.1 (Nat.le_zero.1 le)
    subst this
    exact ⟨fun _ => Classical.choice inferInstance,fun _ m => (List.not_mem_nil _ m).elim,
      fun _ _ m => (List.not_mem_nil _ m).elim⟩
  | succ n ih =>
    intro B X le nB nX h
    by_cases tight : ∃ T : List β, T.Nodup ∧ (∀ i, i ∈ T → i ∈ B) ∧ T ≠ [] ∧
        T.length < B.length ∧ cnt X (Met R T) ≤ T.length
    · -- a smaller set that uses up all its entries is served first
      obtain ⟨T,nT,sT,ne,small,few⟩ := tight
      obtain ⟨f,f1,f2⟩ := ih T X (by omega) nT nX fun U nU sU => h U nU fun i m => sT i (sU i m)
      let C := B.filter fun i => decide (i ∉ T)
      let Y := X.filter fun x => decide (¬ Met R T x)
      have inC : ∀ i, i ∈ C ↔ i ∈ B ∧ i ∉ T := by
        intro i
        simp only [C,List.mem_filter,decide_eq_true_eq]
      have inY : ∀ x, x ∈ Y ↔ x ∈ X ∧ ¬ Met R T x := by
        intro x
        simp only [Y,List.mem_filter,decide_eq_true_eq]
      have shorter : C.length ≤ n := by
        cases T with
        | nil => exact absurd rfl ne
        | cons t T =>
          have := sub_length (S := t :: C) (B := B)
            (List.nodup_cons.2 ⟨fun m => ((inC t).1 m).2 (.head _),nodup_filter nB _⟩)
            (fun i m => by
              cases m with
              | head => exact sT t (.head _)
              | tail _ m => exact ((inC i).1 m).1)
          rw [List.length_cons] at this
          omega
      obtain ⟨g,g1,g2⟩ := ih C Y shorter (nodup_filter nB _) (nodup_filter nX _) fun U nU sU => by
        have a := h (T ++ U) (join_nodup nT nU fun i m => (inC i).1 (sU i m)) fun i m => by
          rcases List.mem_append.1 m with k | k
          · exact sT i k
          · exact ((inC i).1 (sU i k)).1
        rw [met_append,List.length_append] at a
        have b : cnt Y (Met R U) = cnt X fun x => Met R U x ∧ ¬ Met R T x :=
          cnt_filter X (fun x => ¬ Met R T x) _
        rw [b]; omega
      refine ⟨fun i => if i ∈ T then f i else g i,?_,?_⟩
      · intro i m
        by_cases k : i ∈ T
        · simp only [if_pos k]; exact f1 i k
        · simp only [if_neg k]
          have := g1 i ((inC i).2 ⟨m,k⟩)
          exact ⟨((inY _).1 this.1).1,this.2⟩
      · intro i j mi mj ij
        by_cases ki : i ∈ T <;> by_cases kj : j ∈ T
        · simp only [if_pos ki,if_pos kj]; exact f2 i j ki kj ij
        · simp only [if_pos ki,if_neg kj]
          intro e
          exact ((inY _).1 (g1 j ((inC j).2 ⟨mj,kj⟩)).1).2 ⟨i,ki,e ▸ (f1 i ki).2⟩
        · simp only [if_neg ki,if_pos kj]
          intro e
          exact ((inY _).1 (g1 i ((inC i).2 ⟨mi,ki⟩)).1).2 ⟨j,kj,e ▸ (f1 j kj).2⟩
        · simp only [if_neg ki,if_neg kj]
          exact g2 i j ((inC i).2 ⟨mi,ki⟩) ((inC j).2 ⟨mj,kj⟩) ij
    · -- every smaller set has an entry to spare, so the first member may choose freely
      cases B with
      | nil =>
        exact ⟨fun _ => Classical.choice inferInstance,fun _ m => (List.not_mem_nil _ m).elim,
          fun _ _ m => (List.not_mem_nil _ m).elim⟩
      | cons b B =>
        obtain ⟨out,nB'⟩ := List.nodup_cons.1 nB
        rw [List.length_cons] at le
        obtain ⟨x,mx,b',mb,rx⟩ := cnt_one X _ (h [b] (by simp) (by simp))
        have mb : b' = b := by simpa using mb
        subst mb
        let Y := X.filter fun y => decide (y ≠ x)
        have inY : ∀ y, y ∈ Y ↔ y ∈ X ∧ y ≠ x := by
          intro y
          simp only [Y,List.mem_filter,decide_eq_true_eq]
        obtain ⟨g,g1,g2⟩ := ih B Y (by omega) nB' (nodup_filter nX _) fun U nU sU => by
          cases U with
          | nil => exact Nat.zero_le _
          | cons u U =>
            have short := sub_length nU sU
            have a : (u :: U).length < cnt X (Met R (u :: U)) := by
              apply Classical.byContradiction
              intro k
              exact tight ⟨u :: U,nU,fun i m => .tail _ (sU i m),by simp,
                by rw [List.length_cons (as := B)]; omega,by omega⟩
            have c : cnt Y (Met R (u :: U)) = cnt X fun y => Met R (u :: U) y ∧ y ≠ x :=
              cnt_filter X (fun y => y ≠ x) _
            have e := drop_one (nodup_filter nX fun y => decide (Met R (u :: U) y)) x
            have f : (X.filter fun y => decide (Met R (u :: U) y)).length =
              cnt X (Met R (u :: U)) := rfl
            have g : ((X.filter fun y => decide (Met R (u :: U) y)).filter
                fun y => decide (y ≠ x)).length = cnt X fun y => Met R (u :: U) y ∧ y ≠ x := by
              rw [List.filter_filter]
              unfold cnt
              congr
              funext y
              by_cases k1 : y = x <;> by_cases k2 : Met R (u :: U) y <;> simp [k1,k2]
            omega
        refine ⟨fun i => if i = b' then x else g i,?_,?_⟩
        · intro i m
          by_cases k : i = b'
          · subst k; simp only [if_true]; exact ⟨mx,rx⟩
          · simp only [if_neg k]
            have := g1 i (by cases m with
              | head => exact absurd rfl k
              | tail _ m => exact m)
            exact ⟨((inY _).1 this.1).1,this.2⟩
        · have tail : ∀ i, i ∈ b' :: B → i ≠ b' → i ∈ B := by
            intro i m k
            cases m with
            | head => exact absurd rfl k
            | tail _ m => exact m
          intro i j mi mj ij
          by_cases ki : i = b' <;> by_cases kj : j = b'
          · exact absurd (ki.trans kj.symm) ij
          · simp only [if_pos ki,if_neg kj]
            exact fun e => ((inY _).1 (g1 j (tail j mj kj)).1).2 e.symm
          · simp only [if_neg ki,if_pos kj]
            exact fun e => ((inY _).1 (g1 i (tail i mi ki)).1).2 e
          · simp only [if_neg ki,if_neg kj]
            exact g2 i j (tail i mi ki) (tail j mj kj) ij

/-! ## One choice for each block -/

/-- The pieces of a drawing. `X` holds one name for each of some pieces, and a piece is named by
`lab` at all its points. There are at least as many pieces as points minus lines. -/
theorem pieces {P : Type} (lines : List (P × P)) {pts : List P} (nd : pts.Nodup) :
    ∃ (lab : P → P) (X : List P), (∀ e, e ∈ lines → lab e.1 = lab e.2) ∧ X.Nodup ∧
      (∀ x, x ∈ X → ∃ p, p ∈ pts ∧ lab p = x) ∧ pts.length ≤ X.length + lines.length := by
  induction lines with
  | nil => exact ⟨id,pts,fun _ m => (List.not_mem_nil _ m).elim,nd,fun x m => ⟨x,m,rfl⟩,Nat.le_refl _⟩
  | cons e lines ih =>
    obtain ⟨lab,X,h1,h2,h3,h4⟩ := ih
    refine ⟨fun p => if lab p = lab e.1 then lab e.2 else lab p,
      X.filter fun x => decide (x ≠ lab e.1),?_,nodup_filter h2 _,?_,?_⟩
    · intro e' m
      cases m with
      | head => simp only [if_true]; split <;> rfl
      | tail _ m => simp only [h1 e' m]
    · intro x m
      have m := List.mem_filter.1 m
      obtain ⟨p,mp,hp⟩ := h3 x m.1
      have ne : x ≠ lab e.1 := of_decide_eq_true m.2
      exact ⟨p,mp,by
        show (if lab p = lab e.1 then lab e.2 else lab p) = x
        rw [hp,if_neg ne]⟩
    · have := drop_one h2 (lab e.1)
      rw [List.length_cons]; omega

/-- **Few pieces.** Points belong to blocks, and some pairs of points are joined by lines. Suppose
that for each block `m` one can choose a point in every other block without a line between two
chosen points. If the points outnumber the lines by at least the number of blocks, the same is
possible for all blocks together. -/
theorem choose_all {I P : Type} [Nonempty P] (block : P → I) {bars : List I} (nb : bars.Nodup)
    (all : ∀ i, i ∈ bars) {pts : List P} (np : pts.Nodup) (lines : List (P × P))
    (join : P → P → Prop)
    (covered : ∀ x y, x ∈ pts → y ∈ pts → join x y → (x,y) ∈ lines ∨ (y,x) ∈ lines)
    (most : ∀ m, ∃ g : I → P, (∀ i, i ≠ m → g i ∈ pts ∧ block (g i) = i) ∧
      ∀ i j, i ≠ m → j ≠ m → i ≠ j → ¬ join (g i) (g j))
    (many : lines.length + bars.length ≤ pts.length) :
    ∃ g : I → P, (∀ i, g i ∈ pts ∧ block (g i) = i) ∧ ∀ i j, i ≠ j → ¬ join (g i) (g j) := by
  obtain ⟨lab,X,h1,h2,h3,h4⟩ := pieces lines np
  have same : ∀ x y, x ∈ pts → y ∈ pts → join x y → lab x = lab y := by
    intro x y mx my k
    rcases covered x y mx my k with m | m
    · exact h1 _ m
    · exact (h1 _ m).symm
  let R : I → P → Prop := fun i x => ∃ p, p ∈ pts ∧ block p = i ∧ lab p = x
  have whole : cnt X (Met R bars) = X.length := cnt_all _ _ fun x m => by
    obtain ⟨p,mp,e⟩ := h3 x m
    exact ⟨block p,all _,p,mp,rfl,e⟩
  by_cases empty : bars = []
  · subst empty
    exact ⟨fun i => absurd (all i) (List.not_mem_nil _),fun i => absurd (all i) (List.not_mem_nil _),
      fun i => absurd (all i) (List.not_mem_nil _)⟩
  have pos : 0 < bars.length := List.length_pos.2 empty
  -- a largest set of blocks, not all of them, that lies in no more pieces than it has blocks
  have largest : ∃ S : List I, S.Nodup ∧ S.length < bars.length ∧ cnt X (Met R S) ≤ S.length ∧
      ∀ S' : List I, S'.Nodup → S'.length < bars.length → cnt X (Met R S') ≤ S'.length →
        S'.length ≤ S.length := by
    have climb : ∀ k (S : List I), bars.length ≤ S.length + k → S.Nodup → S.length < bars.length →
        cnt X (Met R S) ≤ S.length → ∃ S : List I, S.Nodup ∧ S.length < bars.length ∧
          cnt X (Met R S) ≤ S.length ∧ ∀ S' : List I, S'.Nodup → S'.length < bars.length →
            cnt X (Met R S') ≤ S'.length → S'.length ≤ S.length := by
      intro k
      induction k with
      | zero => intro S a _ b _; omega
      | succ k ih =>
        intro S a b c d
        by_cases more : ∃ S' : List I, S'.Nodup ∧ S'.length < bars.length ∧
            cnt X (Met R S') ≤ S'.length ∧ S.length < S'.length
        · obtain ⟨S',e1,e2,e3,e4⟩ := more
          exact ih S' (by omega) e1 e2 e3
        · refine ⟨S,b,c,d,fun S' e1 e2 e3 => ?_⟩
          exact Nat.le_of_not_lt fun e4 => more ⟨S',e1,e2,e3,e4⟩
    refine climb bars.length [] (by omega) List.nodup_nil pos ?_
    refine Nat.le_of_not_lt fun k => ?_
    obtain ⟨_,_,_,m,_⟩ := cnt_one X _ k
    exact List.not_mem_nil _ m
  obtain ⟨S,nS,small,few,top⟩ := largest
  -- some block is outside, so `S` has a good choice
  obtain ⟨m,hm⟩ : ∃ m, m ∉ S := by
    apply Classical.byContradiction
    intro none
    have := sub_length nb fun i _ => Classical.byContradiction fun k => none ⟨i,k⟩
    omega
  obtain ⟨g,g1,g2⟩ := most m
  have notm : ∀ {i}, i ∈ S → i ≠ m := fun k e => hm (e ▸ k)
  -- the other blocks get points in different pieces that `S` does not meet
  let C := bars.filter fun i => decide (i ∉ S)
  let Y := X.filter fun x => decide (¬ Met R S x)
  have inC : ∀ i, i ∈ C ↔ i ∉ S := by
    intro i
    simp only [C,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun k => k.2,fun k => ⟨all i,k⟩⟩
  have inY : ∀ x, x ∈ Y ↔ x ∈ X ∧ ¬ Met R S x := by
    intro x
    simp only [Y,List.mem_filter,decide_eq_true_eq]
  obtain ⟨f,f1,f2⟩ := hall R C.length C Y (Nat.le_refl _) (nodup_filter nb _)
    (nodup_filter h2 _) fun U nU sU => by
    have b : cnt Y (Met R U) = cnt X fun x => Met R U x ∧ ¬ Met R S x :=
      cnt_filter X (fun x => ¬ Met R S x) _
    have nSU := join_nodup nS nU (B := bars) fun i m => ⟨all i,(inC i).1 (sU i m)⟩
    have c := met_append R S U X
    by_cases full : (S ++ U).length < bars.length
    · cases U with
      | nil => exact Nat.zero_le _
      | cons u U =>
        have : ¬ cnt X (Met R (S ++ u :: U)) ≤ (S ++ u :: U).length := by
          intro k
          have := top _ nSU full k
          rw [List.length_append,List.length_cons] at this
          omega
        rw [List.length_append] at this
        omega
    · have every : ∀ i, i ∈ S ++ U := by
        intro i
        apply Classical.byContradiction
        intro k
        have := sub_length (S := i :: (S ++ U)) (B := bars) (List.nodup_cons.2 ⟨k,nSU⟩)
          fun i _ => all i
        rw [List.length_cons] at this
        omega
      have : cnt X (Met R bars) ≤ cnt X (Met R (S ++ U)) := by
        apply cnt_mono
        rintro x _ ⟨i,_,r⟩
        exact ⟨i,every i,r⟩
      have l := sub_length nSU fun i _ => all i
      rw [List.length_append] at l full
      omega
  have pick : ∀ i, i ∉ S → ∃ p, p ∈ pts ∧ block p = i ∧ lab p = f i := fun i k =>
    (f1 i ((inC i).2 k)).2
  have fresh : ∀ i, i ∉ S → ¬ Met R S (f i) := fun i k => ((inY _).1 (f1 i ((inC i).2 k)).1).2
  let h : I → P := fun i => if k : i ∈ S then g i else Classical.choose (pick i k)
  have hS : ∀ i, i ∈ S → h i = g i := fun i k => dif_pos k
  have hC : ∀ i, i ∉ S → h i ∈ pts ∧ block (h i) = i ∧ lab (h i) = f i := by
    intro i k
    have : h i = Classical.choose (pick i k) := dif_neg k
    rw [this]; exact Classical.choose_spec (pick i k)
  have hp : ∀ i, h i ∈ pts ∧ block (h i) = i := by
    intro i
    by_cases k : i ∈ S
    · rw [hS i k]; exact g1 i (notm k)
    · exact ⟨(hC i k).1,(hC i k).2.1⟩
  refine ⟨h,hp,?_⟩
  intro i j ij k
  have e := same _ _ (hp i).1 (hp j).1 k
  by_cases ki : i ∈ S <;> by_cases kj : j ∈ S
  · rw [hS i ki,hS j kj] at k
    exact g2 i j (notm ki) (notm kj) ij k
  · exact fresh j kj ⟨i,ki,h i,(hp i).1,(hp i).2,e.trans (hC j kj).2.2⟩
  · exact fresh i ki ⟨j,kj,h j,(hp j).1,(hp j).2,e.symm.trans (hC i ki).2.2⟩
  · rw [(hC i ki).2.2,(hC j kj).2.2] at e
    exact f2 i j ((inC i).2 ki) ((inC j).2 kj) ij e

end Lists

/-! ## The stud bound -/

section

variable {I : Type} {M : Machine I}

/-- Bar `i` at `x` and bar `j` at `y` collide. -/
def Stud (M : Machine I) (s t : I × Nat) : Prop :=
  s.1 ≠ t.1 ∧ ¬ (M.ok s.1 t.1 s.2 t.2 ∧ M.ok t.1 s.1 t.2 s.2)

/-- The list holds every stud that joins two of the given positions, in one of the two orders. -/
def Holds (M : Machine I) (pts : List (I × Nat)) (studs : List ((I × Nat) × (I × Nat))) : Prop :=
  ∀ s t, s ∈ pts → t ∈ pts → Stud M s t → (s,t) ∈ studs ∨ (t,s) ∈ studs

/-- **The stud bound.** Let bars without hidden ones be exact for "at least one is on". List all off
positions, each once, and all studs between them. Then there are at least as many studs as off
positions minus the number of bars, plus one. -/
theorem stud_bound {bars : List I} (nb : bars.Nodup) (all : ∀ i, i ∈ bars) (d : View I I)
    (own : ∀ i, d.bar i = i) (ex : Realizes M d Some) {off : List (I × Nat)} (no : off.Nodup)
    (isoff : ∀ i x, (i,x) ∈ off → x ≤ M.top i ∧ d.on i x = false)
    (every : ∀ i x, x ≤ M.top i → d.on i x = false → (i,x) ∈ off)
    {studs : List ((I × Nat) × (I × Nat))} (holds : Holds M off studs) :
    off.length + 1 ≤ studs.length + bars.length := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  apply Classical.byContradiction
  intro less
  have read : ∀ p i, d.read p i = d.on i (p i) := fun p i => by
    show d.on i (p (d.bar i)) = _; rw [own]
  by_cases ne : Nonempty (I × Nat)
  · obtain ⟨g,g1,g2⟩ := choose_all Prod.fst nb all no studs (Stud M) holds (fun m => by
      obtain ⟨p,lp,hp⟩ := ex.full (s := fun i => decide (i = m)) ⟨m,by simp⟩
      refine ⟨fun i => (i,p i),fun i k => ⟨every i _ (lp.low i) ?_,rfl⟩,?_⟩
      · rw [← read,hp]; simpa using k
      · intro i j _ _ ij s
        exact s.2 ⟨lp.fit i j ij,lp.fit j i ij.symm⟩) (by omega)
    have first : ∀ i, g i = (i,(g i).2) := fun i => Prod.ext (g1 i).2 rfl
    have inoff : ∀ i, (i,(g i).2) ∈ off := fun i => first i ▸ (g1 i).1
    have lp : M.Legal fun i => (g i).2 := by
      refine ⟨fun i => (isoff i _ (inoff i)).1,fun i j ij => ?_⟩
      apply Classical.byContradiction
      intro k
      apply g2 i j ij
      rw [first i,first j]
      exact ⟨ij,fun h => k h.1⟩
    obtain ⟨i,hi⟩ := ex.sound lp
    have hi : d.read (fun i => (g i).2) i = true := hi
    rw [read,(isoff i _ (inoff i)).2] at hi
    cases hi
  · have lp : M.Legal fun _ => 0 :=
      ⟨fun i => absurd ⟨(i,0)⟩ ne,fun i => absurd ⟨(i,0)⟩ ne⟩
    obtain ⟨i,_⟩ := ex.sound lp
    exact ne ⟨(i,0)⟩

/-- **The bound is attained.** The lock of PairGates.lean with 2, 3 and 3 positions has five off
positions and three studs, and 5 + 1 = 3 + 3. -/
theorem stud_bound_attained : Realizes orThree tops Some ∧
    ∃ (off : List (Fin 3 × Nat)) (studs : List ((Fin 3 × Nat) × (Fin 3 × Nat))), off.Nodup ∧
      (∀ i x, (i,x) ∈ off ↔ x ≤ orThree.top i ∧ tops.on i x = false) ∧ Holds orThree off studs ∧
      off.length + 1 = studs.length + 3 := by
  refine ⟨orThree_exact,[(0,0),(1,0),(1,1),(2,0),(2,1)],
    [((0,0),(1,0)),((0,0),(2,0)),((1,1),(2,1))],by decide,?_,?_,rfl⟩
  · intro i x
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with e | e | e <;> subst e <;> simp [orThree,tops] <;> omega
  · intro s t hs ht st
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs ht
    rcases hs with e | e | e | e | e <;> rcases ht with f | f | f | f | f <;> subst e <;>
      subst f <;> first
      | exact absurd rfl st.1
      | (left; simp; done)
      | (right; simp; done)
      | (exact absurd (by simp [orThree]) st.2)

end

/-! ## Three bars -/

section

variable {I : Type} {M : Machine I} {cut : I → Nat} {A : (I → Bool) → Prop}

/-- All bars are visible. Bar `i` is off at the positions 0 to `cut i` and on above. -/
def cuts (cut : I → Nat) : View I I where
  bar i := i
  on i x := decide (cut i < x)
  apart _ _ h := h

/-- The setting `z` with the bars in the list changed. -/
def turned [DecidableEq I] (z : I → Bool) (l : List I) : I → Bool :=
  fun i => if i ∈ l then !z i else z i

/-- **A stud next to a forbidden setting.** Three bars show a rule that forbids `z`. The settings in
which only `i`, only `j`, both `i` and `k` or both `j` and `k` differ from `z` are allowed. Then
some stud joins a position of bar `i` and a position of bar `j` that read as in `z`. -/
theorem corner_stud [DecidableEq I] (ex : Realizes M (cuts cut) A) {i j k : I} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (cover : ∀ l, l = i ∨ l = j ∨ l = k) {z : I → Bool} (no : ¬ A z)
    (h1 : A (turned z [j])) (h2 : A (turned z [j,k])) (h3 : A (turned z [i]))
    (h4 : A (turned z [i,k])) :
    ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ decide (cut i < x) = z i ∧ decide (cut j < y) = z j ∧
      Stud M (i,x) (j,y) := by
  have flip : ∀ l, k ≠ l → Flip k (turned z [l]) (turned z [l,k]) := by
    intro l kl
    refine ⟨by simp [turned,kl],fun m n => by simp [turned,n]⟩
  obtain ⟨p,p',lp,_,hp,hp',m⟩ := ex.cross h1 h2 (flip j jk.symm)
  obtain ⟨q,q',lq,_,hq,hq',mv⟩ := ex.cross h3 h4 (flip i ik.symm)
  have rd : ∀ {r s} (_ : (cuts cut).read r = s) l, decide (cut l < r l) = s l :=
    fun h l => congrFun h l
  -- bar `k` stands next to its cut in both poses
  have side : ∀ {r r' : I → Nat} {l}, k ≠ l → (cuts cut).read r = turned z [l] →
      (cuts cut).read r' = turned z [l,k] → (r' k = r k + 1 ∨ r k = r' k + 1) →
      r k = if z k then cut k + 1 else cut k := by
    intro r r' l kl e e' o
    have a := rd e k
    have b := rd e' k
    have a' : turned z [l] k = z k := by simp [turned,kl]
    have b' : turned z [l,k] k = !z k := by simp [turned]
    rw [a'] at a
    rw [b'] at b
    cases hz : z k <;> rw [hz] at a b <;> simp at a b ⊢ <;> omega
  have pk := side jk.symm hp hp' m.one
  have qk := side ik.symm hq hq' mv.one
  refine ⟨p i,q j,lp.low i,lq.low j,?_,?_,ij,?_⟩
  · rw [rd hp i]; simp [turned,ij]
  · rw [rd hq j]; simp [turned,ij.symm]
  · rintro ⟨f1,f2⟩
    let r : I → Nat := fun l => if l = j then q j else p l
    have ri : r i = p i := if_neg ij
    have rj : r j = q j := if_pos rfl
    have rk : r k = p k := if_neg jk.symm
    have pq : p k = q k := pk.trans qk.symm
    have lr : M.Legal r := by
      refine ⟨fun l => ?_,fun l l' n => ?_⟩
      · by_cases e : l = j
        · subst e; rw [rj]; exact lq.low l
        · rw [show r l = p l from if_neg e]; exact lp.low l
      · by_cases e : l = j
        · subst e
          rw [rj]
          rcases cover l' with e' | e' | e'
          · subst e'; rw [ri]; exact f2
          · exact absurd e'.symm n
          · subst e'; rw [rk,pq]; exact lq.fit _ _ n
        · by_cases e' : l' = j
          · subst e'
            rw [rj]
            rcases cover l with e' | e' | e'
            · subst e'; rw [ri]; exact f1
            · exact absurd e' e
            · subst e'; rw [rk,pq]; exact lq.fit _ _ n
          · rw [show r l = p l from if_neg e,show r l' = p l' from if_neg e']
            exact lp.fit _ _ n
    apply no
    have : (cuts cut).read r = z := by
      funext l
      show decide (cut l < r l) = z l
      rcases cover l with e | e | e
      · subst e; rw [ri,rd hp]; simp [turned,ij]
      · subst e; rw [rj,rd hq]; simp [turned,ij.symm]
      · subst e; rw [rk,rd hp]; simp [turned,jk.symm]
    exact this ▸ ex.sound lr

/-- The list holds every stud between positions on the tracks, in one of the two orders. -/
def HoldsAll (M : Machine I) (studs : List ((I × Nat) × (I × Nat))) : Prop :=
  ∀ s t, s.2 ≤ M.top s.1 → t.2 ≤ M.top t.1 → Stud M s t → (s,t) ∈ studs ∨ (t,s) ∈ studs

/-- A number for a stud that tells which of the three bars it leaves out and on which side it is. -/
def key [DecidableEq I] (cut : I → Nat) (a b : I) (e : (I × Nat) × (I × Nat)) : Nat :=
  (if e.1.1 ≠ a ∧ e.2.1 ≠ a then 0 else if e.1.1 ≠ b ∧ e.2.1 ≠ b then 1 else 2) +
    if cut e.1.1 < e.1.2 then 3 else 0

/-- A stud between positions on one side has one of the keys 0, 1, 2 or 3, 4, 5, and all three occur
if every two bars have such a stud. -/
theorem keys [DecidableEq I] {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (on : Bool)
    {studs : List ((I × Nat) × (I × Nat))} (holds : HoldsAll M studs)
    (pairs : ∀ i j, i ≠ j → ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ decide (cut i < x) = on ∧
      decide (cut j < y) = on ∧ Stud M (i,x) (j,y)) :
    ∀ n, n < 3 → (n + if on then 3 else 0) ∈ studs.map (key cut a b) := by
  have one : ∀ i j n, i ≠ j →
      (if i ≠ a ∧ j ≠ a then 0 else if i ≠ b ∧ j ≠ b then 1 else 2) = n →
      (if j ≠ a ∧ i ≠ a then 0 else if j ≠ b ∧ i ≠ b then 1 else 2) = n →
      (n + if on then 3 else 0) ∈ studs.map (key cut a b) := by
    intro i j n ij e1 e2
    obtain ⟨x,y,hx,hy,k1,k2,st⟩ := pairs i j ij
    have s1 : (if cut i < x then 3 else 0) = if on then 3 else 0 := by rw [← k1]; simp
    have s2 : (if cut j < y then 3 else 0) = if on then 3 else 0 := by rw [← k2]; simp
    rcases holds (i,x) (j,y) hx hy st with m | m
    · refine List.mem_map.2 ⟨_,m,?_⟩
      show _ + _ = _
      rw [← s1,← e1]
    · refine List.mem_map.2 ⟨_,m,?_⟩
      show _ + _ = _
      rw [← s2,← e2]
  intro n hn
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with e | e | e <;> subst e
  · exact one b c 0 bc (by simp [ab.symm,ac.symm]) (by simp [ab.symm,ac.symm])
  · exact one a c 1 ac (by simp [ab,bc.symm]) (by simp [ab,bc.symm])
  · exact one a b 2 ab (by simp) (by simp)

/-- The third of three bars. -/
theorem third_bar {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cover : ∀ l, l = a ∨ l = b ∨ l = c) (i j : I) (ij : i ≠ j) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  have go : ∀ k, i ≠ k → j ≠ k → (∀ l, l = i ∨ l = j ∨ l = k) →
      ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := fun k h1 h2 h3 => ⟨k,h1,h2,h3⟩
  rcases cover i with e | e | e <;> rcases cover j with f | f | f <;> subst e <;> subst f
  · exact absurd rfl ij
  · exact go c ac bc cover
  · exact go b ab bc.symm fun l => by rcases cover l with g | g | g <;> simp [g]
  · exact go c bc ac fun l => by rcases cover l with g | g | g <;> simp [g]
  · exact absurd rfl ij
  · exact go a ab.symm ac.symm fun l => by rcases cover l with g | g | g <;> simp [g]
  · exact go b bc.symm ab fun l => by rcases cover l with g | g | g <;> simp [g]
  · exact go a ac.symm ab.symm fun l => by rcases cover l with g | g | g <;> simp [g]
  · exact absurd rfl ij

/-- **The lock on three bars.** Let three bars without hidden ones be exact for "at least one is on".
Every two bars share a stud between off positions, at most one bar has a single off position, and
every bar has an on position. So there are at least five off positions, eight positions in all and
three studs. -/
theorem lock_studs {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cover : ∀ l, l = a ∨ l = b ∨ l = c) (ex : Realizes M (cuts cut) Some) :
    (∀ i j, i ≠ j → ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ x ≤ cut i ∧ y ≤ cut j ∧
      Stud M (i,x) (j,y)) ∧
    (∀ i j, i ≠ j → ¬ (cut i = 0 ∧ cut j = 0)) ∧
    (∀ i, cut i < M.top i) ∧
    5 ≤ (cut a + 1) + (cut b + 1) + (cut c + 1) ∧
    8 ≤ (M.top a + 1) + (M.top b + 1) + (M.top c + 1) ∧
    ∀ studs, HoldsAll M studs → 3 ≤ studs.length := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  have third := third_bar ab ac bc cover
  have lit : ∀ {l : List I} {m}, m ∈ l → Some (turned (fun _ => false) l) := fun {l m} h =>
    ⟨m,by simp [turned,h]⟩
  have pairs : ∀ i j, i ≠ j → ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ decide (cut i < x) = false ∧
      decide (cut j < y) = false ∧ Stud M (i,x) (j,y) := by
    intro i j ij
    obtain ⟨k,ik,jk,cov⟩ := third i j ij
    exact corner_stud ex ij ik jk cov (z := fun _ => false) (fun ⟨_,h⟩ => Bool.noConfusion h)
      (lit (.head _)) (lit (.head _)) (lit (.head _)) (lit (.head _))
  have two : ∀ i j, i ≠ j → ¬ (cut i = 0 ∧ cut j = 0) := by
    rintro i j ij ⟨ci,cj⟩
    obtain ⟨k,ik,jk,_⟩ := third i j ij
    obtain ⟨x,y,_,_,hx,hy,st⟩ := pairs i j ij
    obtain ⟨p,lp,hp⟩ := ex.full (lit (l := [k]) (.head _))
    have pi : decide (cut i < p i) = false := (congrFun hp i).trans (by simp [turned,ik])
    have pj : decide (cut j < p j) = false := (congrFun hp j).trans (by simp [turned,jk])
    have hx := of_decide_eq_false hx
    have hy := of_decide_eq_false hy
    have pi := of_decide_eq_false pi
    have pj := of_decide_eq_false pj
    have ex : x = p i := by omega
    have ey : y = p j := by omega
    subst ex; subst ey
    exact st.2 ⟨lp.fit i j ij,lp.fit j i ij.symm⟩
  have on : ∀ i, cut i < M.top i := by
    intro i
    obtain ⟨p,lp,hp⟩ := ex.full (lit (l := [i]) (.head _))
    have pi : decide (cut i < p i) = true := (congrFun hp i).trans (by simp [turned])
    exact Nat.lt_of_lt_of_le (of_decide_eq_true pi) (lp.low i)
  have t1 := two a b ab; have t2 := two a c ac; have t3 := two b c bc
  have o1 := on a; have o2 := on b; have o3 := on c
  refine ⟨?_,two,on,by omega,by omega,?_⟩
  · intro i j ij
    obtain ⟨x,y,h1,h2,hx,hy,st⟩ := pairs i j ij
    exact ⟨x,y,h1,h2,Nat.le_of_not_lt (of_decide_eq_false hx),
      Nat.le_of_not_lt (of_decide_eq_false hy),st⟩
  · intro studs holds
    have k := keys ab ac bc false holds pairs
    have := sub_length (S := [0,1,2]) (B := studs.map (key cut a b)) (by decide) (fun n m => by
      have hn : n < 3 := by simp at m; omega
      exact k n hn)
    rwa [List.length_map] at this

/-- Not all alike. -/
def Mixed (s : I → Bool) : Prop := (∃ i, s i = true) ∧ ∃ i, s i = false

/-- **Never all three alike.** Let three bars without hidden ones be exact for "one is on and one is
off". Every two bars share a stud between off positions and a stud between on positions. At most one
bar has a single off position and at most one has a single on position. So there are at least six
studs and ten positions. -/
theorem alike_studs {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cover : ∀ l, l = a ∨ l = b ∨ l = c) (ex : Realizes M (cuts cut) Mixed) :
    (∀ on i j, i ≠ j → ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ decide (cut i < x) = on ∧
      decide (cut j < y) = on ∧ Stud M (i,x) (j,y)) ∧
    (∀ i j, i ≠ j → ¬ (cut i = 0 ∧ cut j = 0)) ∧
    (∀ i j, i ≠ j → ¬ (M.top i = cut i + 1 ∧ M.top j = cut j + 1)) ∧
    10 ≤ (M.top a + 1) + (M.top b + 1) + (M.top c + 1) ∧
    ∀ studs, HoldsAll M studs → 6 ≤ studs.length := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  have third := third_bar ab ac bc cover
  have mix : ∀ {on : Bool} {l : List I} {m n}, m ∈ l → n ∉ l → Mixed (turned (fun _ => on) l) := by
    intro on l m n hm hn
    have e1 : turned (fun _ => on) l m = !on := by simp [turned,hm]
    have e2 : turned (fun _ => on) l n = on := by simp [turned,hn]
    cases on
    · exact ⟨⟨m,e1⟩,⟨n,e2⟩⟩
    · exact ⟨⟨n,e2⟩,⟨m,e1⟩⟩
  have pairs : ∀ on i j, i ≠ j → ∃ x y, x ≤ M.top i ∧ y ≤ M.top j ∧ decide (cut i < x) = on ∧
      decide (cut j < y) = on ∧ Stud M (i,x) (j,y) := by
    intro on i j ij
    obtain ⟨k,ik,jk,cov⟩ := third i j ij
    refine corner_stud ex ij ik jk cov (z := fun _ => on) ?_ (mix (m := j) (n := i) ?_ ?_)
      (mix (m := j) (n := i) ?_ ?_) (mix (m := i) (n := j) ?_ ?_) (mix (m := i) (n := j) ?_ ?_)
    · rintro ⟨⟨_,h1⟩,⟨_,h2⟩⟩
      have h1 : on = true := h1
      have h2 : on = false := h2
      rw [h1] at h2; cases h2
    all_goals simp [ij,ij.symm,ik,jk]
  -- a bar with one position on a side stands there whenever it is on that side
  have single : ∀ on i j, i ≠ j →
      (∀ x x', x ≤ M.top i → x' ≤ M.top i → decide (cut i < x) = on → decide (cut i < x') = on →
        x = x') →
      (∀ y y', y ≤ M.top j → y' ≤ M.top j → decide (cut j < y) = on → decide (cut j < y') = on →
        y = y') → False := by
    intro on i j ij one one'
    obtain ⟨k,ik,jk,_⟩ := third i j ij
    obtain ⟨x,y,hx,hy,kx,ky,st⟩ := pairs on i j ij
    obtain ⟨p,lp,hp⟩ := ex.full (mix (on := on) (l := [k]) (m := k) (n := i) (by simp)
      (by simp [ik]))
    have pi : decide (cut i < p i) = on := (congrFun hp i).trans (by simp [turned,ik])
    have pj : decide (cut j < p j) = on := (congrFun hp j).trans (by simp [turned,jk])
    have ex := one x (p i) hx (lp.low i) kx pi
    have ey := one' y (p j) hy (lp.low j) ky pj
    subst ex; subst ey
    exact st.2 ⟨lp.fit i j ij,lp.fit j i ij.symm⟩
  have offs : ∀ i j, i ≠ j → ¬ (cut i = 0 ∧ cut j = 0) := by
    rintro i j ij ⟨ci,cj⟩
    refine single false i j ij ?_ ?_ <;> intro x x' _ _ h h' <;>
      have h := of_decide_eq_false h <;> have h' := of_decide_eq_false h' <;> omega
  have ons : ∀ i j, i ≠ j → ¬ (M.top i = cut i + 1 ∧ M.top j = cut j + 1) := by
    rintro i j ij ⟨ci,cj⟩
    refine single true i j ij ?_ ?_ <;> intro x x' _ _ h h' <;>
      have h := of_decide_eq_true h <;> have h' := of_decide_eq_true h' <;> omega
  have on : ∀ i, cut i < M.top i := by
    intro i
    obtain ⟨j,ij⟩ : ∃ j, i ≠ j := by
      by_cases e : i = a
      · subst e; exact ⟨b,ab⟩
      · exact ⟨a,e⟩
    obtain ⟨x,_,hx,_,k,_⟩ := pairs true i j ij
    exact Nat.lt_of_lt_of_le (of_decide_eq_true k) hx
  have t1 := offs a b ab; have t2 := offs a c ac; have t3 := offs b c bc
  have u1 := ons a b ab; have u2 := ons a c ac; have u3 := ons b c bc
  have o1 := on a; have o2 := on b; have o3 := on c
  refine ⟨pairs,offs,ons,by omega,?_⟩
  intro studs holds
  have k := keys ab ac bc false holds (pairs false)
  have k' := keys ab ac bc true holds (pairs true)
  have := sub_length (S := [0,1,2,3,4,5]) (B := studs.map (key cut a b)) (by decide) (fun n m => by
    by_cases hn : n < 3
    · exact k n hn
    · have h := k' (n - 3) (by simp at m; omega)
      rwa [show n - 3 + (if true = true then 3 else 0) = n by simp; omega] at h)
  rwa [List.length_map] at this

end

end StudBounds
