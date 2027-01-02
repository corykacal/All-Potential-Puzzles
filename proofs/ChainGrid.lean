/-!
Subsequence grids for blind followers. See research/tilt/tilt_chain.md for the
role-disjoint criterion of Ron and Rosin and its use in the inverse problem.
A sublist may omit arbitrary positions. A grid cell stores a positive prefix
length (the match lies at its final position). Roles and budgets start at zero.
There is no disjointness requirement for incomparable cells.
-/

namespace ChainGrid

variable {A : Type} {a b : A} {u v w s l : List A} {i j k t q m n : Nat}

def Survives (k : Nat) (w s : List A) : Prop :=
  ∀ v, v.Sublist s → s.length ≤ v.length + k → w.Sublist v

theorem untouched (h : Survives k w s) : w.Sublist s :=
  h s (.refl _) (Nat.le_add_right _ _)

theorem weaken (h : Survives k w s) (le : t ≤ k) (sub : u.Sublist w) :
    Survives t u s :=
  fun v hv len => sub.trans (h v hv (by omega))

theorem extend_right (h : Survives k w l) (r : List A) : Survives k w (l ++ r) := by
  intro v sub len
  obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp sub
  rw [List.length_append, List.length_append] at len
  have := hy.length_le
  exact (h x hx (by omega)).trans (List.sublist_append_left x y)

theorem take_le (s : List A) (le : i ≤ j) : (s.take i).Sublist (s.take j) := by
  have p := List.take_sublist i (s.take j)
  rw [List.take_take, Nat.min_eq_left le] at p
  exact p

theorem extend (h : Survives k w (s.take i)) (le : i ≤ j) :
    Survives k w (s.take j) := by
  have e := List.take_append_drop i (s.take j)
  rw [List.take_take, Nat.min_eq_left le] at e
  rw [← e]
  exact extend_right h _

theorem last_sub (h : (w ++ [a]).Sublist (s ++ [b])) :
    w.Sublist s ∧ (a ≠ b → (w ++ [a]).Sublist s) := by
  have hh := h.reverse
  simp at hh
  rcases List.sublist_cons_iff.mp hh with sub | ⟨r,eq,sub⟩
  · have full : (w ++ [a]).Sublist s := List.reverse_sublist.mp (by simpa using sub)
    exact ⟨(List.sublist_append_left _ _).trans full, fun _ => full⟩
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact ⟨List.reverse_sublist.mp sub, fun ne => (ne rfl).elim⟩

theorem drop_last (h : Survives k (w ++ [a]) (s ++ [b])) :
    Survives k w s ∧ (a ≠ b → Survives k (w ++ [a]) s) ∧
    (0 < k → Survives (k - 1) (w ++ [a]) s) := by
  have keep : ∀ v, v.Sublist s → s.length ≤ v.length + k →
      w.Sublist v ∧ (a ≠ b → (w ++ [a]).Sublist v) := by
    intro v sub len
    exact last_sub (h (v ++ [b]) (sub.append_right _) (by simp; omega))
  refine ⟨fun v sub len => (keep v sub len).1,
    fun ne v sub len => (keep v sub len).2 ne, ?_⟩
  intro pos v sub len
  exact h v (sub.trans (List.sublist_append_left _ _)) (by simp; omega)

theorem grow (prior : Survives k w s)
    (lower : 0 < k → Survives (k - 1) (w ++ [a]) s) :
    Survives k (w ++ [a]) (s ++ [a]) := by
  intro v sub len
  obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp sub
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  rcases List.sublist_cons_iff.mp hy with z | ⟨r,rfl,z⟩ <;> cases z
  · rw [List.append_nil]
    have := hx.length_le
    simp only [List.length_nil] at len
    exact lower (by omega) _ hx (by omega)
  exact (prior _ hx (by simp only [List.length_cons, List.length_nil] at len; omega)).append_right _

abbrev Table := Nat → Nat → Nat

structure Grid (k : Nat) (w s : List A) (p : Table) : Prop where
  hit : ∀ i t, i < w.length → t ≤ k → ∃ a n, p i t = n + 1 ∧ w[i]? = some a ∧ s[n]? = some a
  row : ∀ i j t, i < j → j < w.length → t ≤ k → p i t < p j t
  col : ∀ i t q, i < w.length → t < q → q ≤ k → p i t < p i q

theorem minimum (P : Nat → Prop) (mono : ∀ i j, i ≤ j → P i → P j) (N : Nat) (h : P N) :
    ∃ m, P m ∧ ∀ r, P r → m ≤ r := by
  induction N with
  | zero => exact ⟨0,h,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases prev : P n
    · exact ih prev
    exact ⟨n+1,h,fun r hr => Nat.lt_of_not_ge (fun le => prev (mono r n le hr))⟩

def Valid (w s : List A) (i t n : Nat) := Survives t (w.take (i+1)) (s.take n)

def Least (w s : List A) (i t n : Nat) :=
  Valid w s i t n ∧ ∀ m, Valid w s i t m → n ≤ m

theorem full (h : Survives k w s) (i : Nat) (ht : t ≤ k) : Valid w s i t s.length := by
  unfold Valid
  rw [List.take_length]
  exact weaken h ht (List.take_sublist _ _)

theorem canonical (h : Survives k w s) :
    ∃ p : Table, ∀ i t, i < w.length → t ≤ k → Least w s i t (p i t) := by
  have e : ∀ i t, ∃ n, i < w.length → t ≤ k → Least w s i t n := by
    intro i t
    by_cases ht : t ≤ k
    · obtain ⟨n,hn⟩ := minimum (Valid w s i t) (fun _ _ le valid => extend valid le)
        s.length (full h i ht)
      exact ⟨n,fun _ _ => hn⟩
    exact ⟨0,fun _ le => (ht le).elim⟩
  exact ⟨fun i t => Classical.choose (e i t), fun i t => Classical.choose_spec (e i t)⟩

theorem take_eq (hit : s[i]? = some a) : s.take (i+1) = s.take i ++ [a] := by
  rw [List.take_succ, hit]
  rfl

theorem step_least (hi : i < w.length) (h : Least w s i t n) (lim : n ≤ s.length) :
    ∃ a r, n = r+1 ∧ w[i]? = some a ∧ s[r]? = some a ∧
      Survives t (w.take i) (s.take r) ∧
      (0 < t → Survives (t-1) (w.take (i+1)) (s.take r)) := by
  have wa := List.getElem?_eq_getElem hi
  have hw := take_eq wa
  have z := h.1
  unfold Valid at z
  rw [hw] at z
  cases n with
  | zero =>
    have := (untouched z).length_le
    simp at this
  | succ r =>
    have sb := List.getElem?_eq_getElem (show r < s.length by omega)
    rw [take_eq sb] at z
    obtain ⟨prev,unlessEq,bud⟩ := drop_last z
    have eq : w[i] = s[r] := by
      by_cases E : w[i] = s[r]
      · exact E
      have pre : Valid w s i t r := by
        unfold Valid
        rw [hw]
        exact unlessEq E
      have := h.2 r pre
      omega
    refine ⟨w[i],r,rfl,wa,by rw [eq]; exact sb,prev,?_⟩
    rw [hw]
    exact bud

variable {p : Table}

/-- Each shortest safe prefix must end on a matching letter. Keeping or deleting
this last position forces both predecessor cells into the shorter prefix. -/
theorem necessary (h : Survives k w s)
    (least : ∀ i t, i < w.length → t ≤ k → Least w s i t (p i t)) : Grid k w s p := by
  have step := fun i t hi ht =>
    step_least hi (least i t hi ht) ((least i t hi ht).2 _ (full h i ht))
  constructor
  · intro i t hi ht
    obtain ⟨a,r,eq,wa,sa,_⟩ := step i t hi ht
    exact ⟨a,r,eq,wa,sa⟩
  · intro i j t lt hj ht
    obtain ⟨_,r,eq,_,_,prev,_⟩ := step j t hj ht
    rw [eq]
    exact Nat.lt_succ_of_le ((least i t (by omega) ht).2 r
      (weaken prev (Nat.le_refl t) (take_le w lt)))
  · intro i t q hi lt hq
    obtain ⟨_,r,eq,_,_,_,bud⟩ := step i q hi hq
    rw [eq]
    exact Nat.lt_succ_of_le ((least i t hi (by omega)).2 r
      (weaken (bud (by omega)) (by omega) (.refl _)))

/-- Every proposed grid witnesses safe prefixes, even if it is not minimal. -/
theorem cell_sound (g : Grid k w s p) (hi : i < w.length) (ht : t ≤ k) :
    Valid w s i t (p i t) := by
  suffices ∀ n i t, i + t < n → i < w.length → t ≤ k → Valid w s i t (p i t) from
    this (i+t+1) i t (by omega) hi ht
  clear hi ht
  intro n
  induction n with
  | zero => intro i t lt; omega
  | succ n ih =>
    intro i t lt hi ht
    obtain ⟨a,r,e,wa,sa⟩ := g.hit i t hi ht
    unfold Valid
    rw [e, take_eq wa, take_eq sa]
    apply grow
    · cases i with
      | zero => exact fun _ _ _ => List.nil_sublist _
      | succ i =>
        have hrow := g.row i (i+1) t (by omega) hi ht
        rw [e] at hrow
        exact extend (ih i t (by omega) (by omega) ht) (by omega)
    intro pos
    have hcol := g.col i (t-1) t hi (by omega) ht
    rw [e] at hcol
    rw [← take_eq wa]
    exact extend (ih i (t-1) (by omega) hi (by omega)) (by omega)

theorem sufficient (g : Grid k w s p) : Survives k w s := by
  by_cases emp : w.length = 0
  · rw [List.length_eq_zero.mp emp]
    exact fun _ _ _ => List.nil_sublist _
  have z := cell_sound g (i := w.length-1) (by omega) (Nat.le_refl k)
  unfold Valid at z
  rw [show w.length-1+1 = w.length by omega, List.take_length] at z
  have result := extend_right z (s.drop (p (w.length-1) k))
  rw [List.take_append_drop] at result
  exact result

theorem criterion : Survives k w s ↔ ∃ p, Grid k w s p := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := canonical h
    exact ⟨p, necessary h hp⟩
  rintro ⟨p,g⟩
  exact sufficient g

theorem least_grid (h : Survives k w s) :
    ∃ p, Grid k w s p ∧ ∀ q, Grid k w s q →
      ∀ i t, i < w.length → t ≤ k → p i t ≤ q i t := by
  obtain ⟨p,hp⟩ := canonical h
  exact ⟨p, necessary h hp, fun _ g i t hi ht =>
    (hp i t hi ht).2 _ (cell_sound g hi ht)⟩

/- Trim the last occurrence of every symbol simultaneously. A match in any
retained column has a later match at the same role in the next column. -/

section Compression
variable [DecidableEq A]

def trim : List A → List A
  | [] => []
  | a :: s => if a ∈ s then a :: trim s else trim s

def removed : List A → List A
  | [] => []
  | a :: s => if a ∈ s then removed s else a :: removed s

def shrink : List A → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: s, n+1 => if a ∈ s then shrink s n + 1 else shrink s n

theorem accounting (s : List A) :
    (trim s).length + (removed s).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases mem : a ∈ s <;> simp [trim, removed, mem] <;> omega

theorem removed_mem : a ∈ removed s ↔ a ∈ s := by
  induction s with
  | nil => simp [removed]
  | cons b s ih =>
    by_cases mem : b ∈ s
    · simp only [removed, if_pos mem, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ mem) id⟩
    simp [removed, mem, ih]

theorem removed_nodup (s : List A) : (removed s).Nodup := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    by_cases mem : a ∈ s <;> simp [removed, mem, removed_mem, ih]

theorem shrink_mono (s : List A) (le : i ≤ j) : shrink s i ≤ shrink s j := by
  induction s generalizing i j with
  | nil => simp [shrink]
  | cons a s ih =>
    cases i with
    | zero => simp [shrink]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have := ih (i := i) (j := j) (by omega)
        by_cases mem : a ∈ s <;> simp [shrink, mem, this]

theorem retained (first : s[i]? = some a) (next : s[j]? = some a) (lt : i < j) :
    shrink s (i+1) = shrink s i + 1 ∧ (trim s)[shrink s i]? = some a := by
  induction s generalizing i j with
  | nil => simp at first
  | cons b s ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at next
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at first
        have eq := Option.some.inj first
        subst b
        have mem := List.getElem?_mem next
        simp [shrink, trim, mem]
        cases s <;> rfl
      | succ i =>
        rw [List.getElem?_cons_succ] at first
        obtain ⟨e,h⟩ := ih first next (by omega)
        by_cases mem : b ∈ s <;> simp [shrink, trim, mem, e, h]

theorem kept_cell (g : Grid (k+1) w s p) (hi : i < w.length) (ht : t ≤ k) :
    ∃ a n, p i t = n+1 ∧ w[i]? = some a ∧
      shrink s (n+1) = shrink s n+1 ∧ (trim s)[shrink s n]? = some a := by
  obtain ⟨a,n,eq,wa,sa⟩ := g.hit i t hi (by omega)
  obtain ⟨b,m,eq',wb,sb⟩ := g.hit i (t+1) hi (by omega)
  rw [wa] at wb
  cases Option.some.inj wb
  have lt := g.col i t (t+1) hi (by omega) (by omega)
  exact ⟨a,n,eq,wa,retained sa sb (by omega)⟩

theorem strict_kept (g : Grid (k+1) w s p) (hi : i < w.length) (ht : t ≤ k)
    (lt : n < p i t) : shrink s n < shrink s (p i t) := by
  obtain ⟨_,r,eq,_,e,_⟩ := kept_cell g hi ht
  rw [eq,e]
  exact Nat.lt_succ_of_le (shrink_mono s (by omega))

theorem trim_grid (g : Grid (k+1) w s p) :
    Grid k w (trim s) (fun i t => shrink s (p i t)) := by
  constructor
  · intro i t hi ht
    obtain ⟨a,n,eq,wa,e,h⟩ := kept_cell g hi ht
    exact ⟨a,shrink s n,by rw [eq,e],wa,h⟩
  · intro i j t lt hj ht
    exact strict_kept g hj ht (g.row i j t lt hj (by omega))
  · intro i t q hi lt hq
    exact strict_kept g hi hq (g.col i t q hi lt (by omega))

theorem trim_survives (h : Survives (k+1) w s) : Survives k w (trim s) := by
  obtain ⟨_,g⟩ := criterion.mp h
  exact sufficient (trim_grid g)

theorem size_le (nd : u.Nodup) (sub : u ⊆ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons a u ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    have mem : a ∈ v := sub (List.mem_cons_self _ _)
    have sub' : u ⊆ v.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => miss (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have lt := ih nd sub'
    rw [List.length_erase_of_mem mem] at lt
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

end Compression

/- A finite family of targets, including a possible empty family.
The alphabet lists precisely the symbols used by at least one target. -/

variable {ws : List (List A)} {abc : List A} {D : Nat}

def Alphabet (ws : List (List A)) (abc : List A) : Prop :=
  abc.Nodup ∧ ∀ a, a ∈ abc ↔ ∃ w, w ∈ ws ∧ a ∈ w

def Wins (k : Nat) (ws : List (List A)) (s : List A) : Prop :=
  ∀ w, w ∈ ws → Survives k w s

def Shortest (k : Nat) (ws : List (List A)) (n : Nat) : Prop :=
  (∃ s, Wins k ws s ∧ s.length = n) ∧ ∀ s, Wins k ws s → n ≤ s.length

theorem alphabet_exists (ws : List (List A)) : ∃ abc, Alphabet ws abc := by
  letI := Classical.typeDecidableEq A
  exact ⟨removed ws.join, removed_nodup _, fun _ => removed_mem.trans List.mem_join⟩

theorem save_symbols (h : Wins (k+1) ws s) (letters : Alphabet ws abc) :
    ∃ r, Wins k ws r ∧ r.length + abc.length ≤ s.length := by
  letI := Classical.typeDecidableEq A
  have sub : abc ⊆ removed s := by
    intro a ha
    obtain ⟨w,hw,mem⟩ := (letters.2 a).mp ha
    exact removed_mem.mpr ((untouched (h w hw)).subset mem)
  have le := size_le letters.1 sub
  have eq := accounting s
  exact ⟨trim s,fun w hw => trim_survives (h w hw),by omega⟩

theorem increment (letters : Alphabet ws abc)
    (left : Shortest k ws n) (right : Shortest (k+1) ws m) :
    n + abc.length ≤ m := by
  obtain ⟨s,h,rfl⟩ := right.1
  obtain ⟨r,hr,le⟩ := save_symbols h letters
  have := left.2 r hr
  omega

/-- Repeat one alphabet period. Each round either loses at least one command
or provides the very next letter. -/
def rounds (abc : List A) : Nat → List A
  | 0 => []
  | n+1 => abc ++ rounds abc n

theorem rounds_length (abc : List A) (n : Nat) :
    (rounds abc n).length = abc.length * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem rounds_safe (sub : w ⊆ abc) (le : w.length + k ≤ n) :
    Survives k w (rounds abc n) := by
  induction n generalizing k w with
  | zero =>
    have emp : w.length = 0 := by omega
    rw [List.length_eq_zero.mp emp]
    exact fun _ _ _ => List.nil_sublist _
  | succ n ih =>
    cases w with
    | nil => exact fun _ _ _ => List.nil_sublist _
    | cons a w =>
      rw [List.length_cons] at le
      intro v hv len
      rw [rounds] at hv len
      obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp hv
      rw [List.length_append, List.length_append] at len
      have := hx.length_le
      by_cases full : abc.length ≤ x.length
      · have tail : w ⊆ abc := fun _ hw => sub (List.mem_cons_of_mem _ hw)
        have head : [a].Sublist x := by
          rw [hx.eq_of_length_le full]
          exact List.singleton_sublist.mpr (sub (List.mem_cons_self _ _))
        exact head.append (ih (k := k) tail (by omega) y hy (by omega))
      have := hy.length_le
      exact (ih (k := k-1) sub (by rw [List.length_cons]; omega) y hy (by omega)).trans
        (List.sublist_append_right _ _)

theorem rounds_win (letters : Alphabet ws abc)
    (cap : ∀ w ∈ ws, w.length ≤ D) (k : Nat) :
    Wins k ws (rounds abc (D+k)) := by
  intro w hw
  have := cap w hw
  exact rounds_safe (fun a ha => (letters.2 a).mpr ⟨w,hw,ha⟩) (by omega)

theorem total_cap (ws : List (List A)) : ∀ w ∈ ws, w.length ≤ ws.join.length := by
  induction ws with
  | nil => simp
  | cons s ws ih =>
    intro w hw
    rw [List.join_cons, List.length_append]
    rcases List.mem_cons.mp hw with e | mem
    · subst s; omega
    have := ih w mem
    omega

theorem shortest_exists (k : Nat) (ws : List (List A)) : ∃ n, Shortest k ws n := by
  obtain ⟨abc,letters⟩ := alphabet_exists ws
  have h := rounds_win letters (total_cap ws) k
  let P := fun n => ∃ s, Wins k ws s ∧ s.length ≤ n
  have mono : ∀ i j, i ≤ j → P i → P j := by
    rintro i j le ⟨s,hs,len⟩
    exact ⟨s,hs,Nat.le_trans len le⟩
  obtain ⟨n,⟨s,hs,len⟩,best⟩ := minimum P mono _ ⟨_,h,Nat.le_refl _⟩
  have := best s.length ⟨s,hs,Nat.le_refl _⟩
  exact ⟨n,⟨s,hs,by omega⟩,fun r hr => best r.length ⟨r,hr,Nat.le_refl _⟩⟩

noncomputable def optimum (ws : List (List A)) (k : Nat) : Nat :=
  Classical.choose (shortest_exists k ws)

theorem optimal (ws : List (List A)) (k : Nat) : Shortest k ws (optimum ws k) :=
  Classical.choose_spec (shortest_exists k ws)

theorem length_bounds (letters : Alphabet ws abc) (cap : ∀ w ∈ ws, w.length ≤ D)
    (k : Nat) :
    optimum ws 0 + abc.length * k ≤ optimum ws k ∧
    optimum ws k ≤ abc.length * D + abc.length * k := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      have := increment letters (optimal ws k) (optimal ws (k+1))
      rw [Nat.mul_succ]
      omega
  · have le := (optimal ws k).2 _ (rounds_win letters cap k)
    rwa [rounds_length, Nat.mul_add] at le

theorem defect_mono (letters : Alphabet ws abc) (le : i ≤ j) :
    optimum ws i - abc.length * i ≤ optimum ws j - abc.length * j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := increment letters (optimal ws j) (optimal ws j.succ)
    rw [Nat.mul_succ]
    omega

theorem attain_bound (f : Nat → Nat) (N : Nat) (bounded : ∀ k, f k ≤ N) :
    ∃ K, ∀ k, f k ≤ f K := by
  have mono : ∀ i j, i ≤ j → (∀ k, f k ≤ i) → ∀ k, f k ≤ j :=
    fun _ _ le h k => Nat.le_trans (h k) le
  obtain ⟨m,upper,best⟩ := minimum (fun i => ∀ k, f k ≤ i) mono N bounded
  by_cases eq : ∃ K, m ≤ f K
  · obtain ⟨K,hK⟩ := eq
    exact ⟨K,fun k => Nat.le_trans (upper k) hK⟩
  have lo : ∀ k, f k < m := fun k => Nat.lt_of_not_ge (fun le => eq ⟨k,le⟩)
  have := lo 0
  have := best (m-1) (fun k => by have := lo k; omega)
  omega

/-- For every finite family, the eventual slope equals the number of distinct
symbols. This proof does not identify the least cutoff or compute the intercept
by the periodic optimization in the paper. D can be the longest target length. -/
theorem eventual (letters : Alphabet ws abc) (cap : ∀ w ∈ ws, w.length ≤ D) :
    ∃ K B, optimum ws 0 ≤ B ∧ B ≤ abc.length * D ∧
      (∀ k, optimum ws k ≤ abc.length * k + B) ∧
      ∀ k, K ≤ k → optimum ws k = abc.length * k + B := by
  let f := fun k => optimum ws k - abc.length * k
  have bound : ∀ k, optimum ws 0 ≤ f k ∧ f k ≤ abc.length * D := by
    intro k
    obtain ⟨lo,hi⟩ := length_bounds letters cap k
    dsimp only [f]
    omega
  obtain ⟨K,best⟩ := attain_bound f _ (fun k => (bound k).2)
  refine ⟨K,f K,(bound K).1,(bound K).2,?_,?_⟩
  · intro k
    have : optimum ws k - abc.length * k ≤ f K := best k
    omega
  intro k ge
  have lo := (length_bounds letters cap k).1
  have hi : optimum ws k - abc.length * k ≤ f K := best k
  have : f K ≤ optimum ws k - abc.length * k := defect_mono letters ge
  omega

theorem eventual_linear (ws : List (List A)) :
    ∃ abc K B, Alphabet ws abc ∧
      ∀ k, K ≤ k → optimum ws k = abc.length * k + B := by
  obtain ⟨abc,letters⟩ := alphabet_exists ws
  obtain ⟨K,B,_,_,_,eq⟩ := eventual letters (total_cap ws)
  exact ⟨abc,K,B,letters,eq⟩

end ChainGrid
