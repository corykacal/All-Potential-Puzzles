-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Tools for "two small levels always lift", research/spaces/profile_lifting.md. Unfinished.

An order has a largest level, whose elements are called poles, and smaller levels that
spread evenly over the poles. Chains that contain every pole are described by placing each
element of a smaller level on its own pole.

`hall`: Hall's theorem for finite lists.
`weighted`: an even spread can be replaced by a placement on different poles.
`between`: between two placements every number of members on marked places occurs.

Planned and not proved here: that every possible number of poles carries both levels, for two
levels on different sides of the poles and for two levels on the same side.
-/
namespace RankPairs

variable {α β γ : Type}

/-! ## Sums over lists -/

def sum : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + sum l f

theorem sum_append (l m : List α) (f : α → Nat) : sum (l ++ m) f = sum l f + sum m f := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => show f a + sum (l ++ m) f = f a + sum l f + sum m f; rw [ih]; omega

theorem sum_map (g : β → α) (l : List β) (f : α → Nat) : sum (l.map g) f = sum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => show f (g a) + sum (l.map g) f = f (g a) + _; rw [ih]

theorem sum_add (l : List α) (f g : α → Nat) : sum l (fun a => f a + g a) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a + g a + sum l _ = f a + sum l f + (g a + sum l g); rw [ih]; omega

theorem sum_le {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self _ _)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_congr {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) : sum l f = sum l g :=
  Nat.le_antisymm (sum_le fun a m => Nat.le_of_eq (h a m)) (sum_le fun a m => Nat.le_of_eq (h a m).symm)

theorem sum_if (l : List α) (p : α → Bool) (c : Nat) :
    sum l (fun a => if p a then c else 0) = l.countP p * c := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    show (if p a then c else 0) + sum l _ = _
    rw [ih, List.countP_cons]
    cases p a
    · simp
    · simp only [if_true]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sum_const (l : List α) (c : Nat) : sum l (fun _ => c) = l.length * c := by
  have h := sum_if l (fun _ => true) c
  simp only [if_true] at h
  rw [h]
  congr 1
  exact (List.countP_eq_length (fun _ => true)).2 fun _ _ => rfl

theorem sum_zero (l : List α) : sum l (fun _ => 0) = 0 := by rw [sum_const, Nat.mul_zero]

theorem sum_comm (l : List α) (m : List β) (f : α → β → Nat) :
    sum l (fun a => sum m (f a)) = sum m (fun b => sum l fun a => f a b) := by
  induction l with
  | nil => exact (sum_zero m).symm
  | cons a l ih =>
    show sum m (f a) + sum l _ = sum m (fun b => f a b + sum l fun a => f a b)
    rw [ih, sum_add]

/-! ## Counting -/

theorem count_mono {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = true → q a = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a (List.mem_cons_self _ _)
    rw [List.countP_cons, List.countP_cons]
    cases h : p a <;> cases h' : q a <;> simp_all <;> omega

theorem count_filter (l : List α) (p q : α → Bool) :
    (l.filter q).countP p = l.countP fun a => p a && q a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.countP_cons]
    cases q a
    · simp [ih]
    · simp [List.countP_cons, ih]

theorem count_split (l : List α) (p q : α → Bool) :
    l.countP p = (l.countP fun a => p a && q a) + l.countP fun a => p a && !q a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases p a <;> cases q a <;> simp <;> omega

/-- An injective relation from the chosen elements of l to the chosen elements of m. -/
theorem count_inj [DecidableEq β] (r : α → β → Prop) : ∀ (l : List α) (m : List β) (p : α → Bool) (q : β → Bool),
    l.Nodup → (∀ a ∈ l, p a = true → ∃ b ∈ m, q b = true ∧ r a b) →
    (∀ a ∈ l, ∀ a' ∈ l, ∀ b, r a b → r a' b → a = a') → l.countP p ≤ m.countP q
  | [], _, _, _, _, _, _ => Nat.zero_le _
  | a :: l, m, p, q, nd, h, inj => by
    have nd := List.nodup_cons.1 nd
    have inj' : ∀ x ∈ l, ∀ y ∈ l, ∀ b, r x b → r y b → x = y := fun x hx y hy =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons]
    cases e : p a with
    | false =>
      exact count_inj r l m p q nd.2 (fun x hx => h x (List.mem_cons_of_mem _ hx)) inj'
    | true =>
      obtain ⟨b, hb, qb, rb⟩ := h a (List.mem_cons_self _ _) e
      have step := count_inj r l m p (fun x => q x && !decide (x = b)) nd.2 (fun x hx px => by
        obtain ⟨c, hc, qc, rc⟩ := h x (List.mem_cons_of_mem _ hx) px
        refine ⟨c, hc, ?_, rc⟩
        have : c ≠ b := fun w => by
          subst w
          have := inj a (List.mem_cons_self _ _) x (List.mem_cons_of_mem _ hx) c rb rc
          subst this; exact nd.1 hx
        simp [qc, this]) inj'
      have s := count_split m q fun x => decide (x = b)
      have one : 0 < m.countP fun x => q x && decide (x = b) :=
        (List.countP_pos _).2 ⟨b, hb, by simp [qb]⟩
      simp only [if_true]; omega

/-! ## Hall's theorem -/

/-- Some chosen element of l is joined to u. -/
def Near (l : List α) (nbr : α → β → Bool) (s : α → Bool) (u : β) : Bool := l.any fun a => s a && nbr a u

theorem near_iff {l : List α} {nbr : α → β → Bool} {s : α → Bool} {u : β} :
    Near l nbr s u = true ↔ ∃ a ∈ l, s a = true ∧ nbr a u = true := by
  unfold Near
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, h, w⟩; cases u1 : s a <;> cases v : nbr a u <;> simp_all; exact ⟨a, h, u1, v⟩
  · rintro ⟨a, h, u1, v⟩; exact ⟨a, h, by rw [u1, v]; rfl⟩

/-- A choice of different neighbors for the members of l. -/
def Placed (l : List α) (m : List β) (nbr : α → β → Bool) (h : α → β) : Prop :=
  (∀ a ∈ l, h a ∈ m ∧ nbr a (h a) = true) ∧ ∀ a ∈ l, ∀ b ∈ l, h a = h b → a = b

theorem hall [DecidableEq α] [DecidableEq β] [Inhabited β] (nbr : α → β → Bool) : ∀ (n : Nat) (l : List α) (m : List β),
    l.length ≤ n → l.Nodup → m.Nodup → (∀ s, l.countP s ≤ m.countP (Near l nbr s)) →
    ∃ h, Placed l m nbr h
  | _, [], _, _, _, _, _ => ⟨fun _ => default, fun a h => absurd h (List.not_mem_nil a),
      fun a h => absurd h (List.not_mem_nil a)⟩
  | 0, _ :: _, _, len, _, _, _ => absurd len (by simp)
  | n+1, a :: l, m, len, nl, nm, hc => by
    by_cases tight : ∃ s : α → Bool, 0 < (a :: l).countP s ∧ (a :: l).countP s < (a :: l).length ∧
        m.countP (Near (a :: l) nbr s) ≤ (a :: l).countP s
    · obtain ⟨s, pos, lt, le⟩ := tight
      generalize a :: l = k at *
      have lens := count_split k (fun _ => true) s
      have all : k.countP (fun _ => true) = k.length := (List.countP_eq_length _).2 fun _ _ => rfl
      rw [all] at lens
      have lens : k.length = k.countP s + k.countP fun x => !s x := by simpa using lens
      have l1 : (k.filter s).length = k.countP s := (List.countP_eq_length_filter _ _).symm
      have l2 : (k.filter fun x => !s x).length = k.countP fun x => !s x := (List.countP_eq_length_filter _ _).symm
      obtain ⟨h1, p1⟩ := hall nbr n (k.filter s) (m.filter (Near k nbr s)) (by omega)
        (nl.sublist (List.filter_sublist _)) (nm.sublist (List.filter_sublist _)) (fun t => by
          rw [count_filter, count_filter]
          refine Nat.le_trans (hc _) (count_mono fun u _ hu => ?_)
          obtain ⟨x, hx, sx, nx⟩ := near_iff.1 hu
          have sx : t x = true ∧ s x = true := by simpa using sx
          have a1 : Near (k.filter s) nbr t u = true := near_iff.2 ⟨x, List.mem_filter.2 ⟨hx, sx.2⟩, sx.1, nx⟩
          have a2 : Near k nbr s u = true := near_iff.2 ⟨x, hx, sx.2, nx⟩
          rw [a1, a2]; rfl)
      obtain ⟨h2, p2⟩ := hall nbr n (k.filter fun x => !s x) (m.filter fun u => !Near k nbr s u) (by omega)
        (nl.sublist (List.filter_sublist _)) (nm.sublist (List.filter_sublist _)) (fun t => by
          rw [count_filter, count_filter]
          have c := hc fun x => s x || t x
          have c1 := count_split k (fun x => s x || t x) s
          have c2 := count_split m (Near k nbr fun x => s x || t x) (Near k nbr s)
          have d1 : k.countP s ≤ k.countP fun x => (s x || t x) && s x := count_mono fun x _ hx => by simp [hx]
          have d2 : (k.countP fun x => t x && !s x) ≤ k.countP fun x => (s x || t x) && !s x :=
            count_mono fun x _ hx => by
              have : t x = true ∧ s x = false := by simpa using hx
              simp [this]
          have d3 : (m.countP fun u => Near k nbr (fun x => s x || t x) u && Near k nbr s u) ≤
              m.countP (Near k nbr s) := count_mono fun u _ hu => by simp at hu; exact hu.2
          have d4 : (m.countP fun u => Near k nbr (fun x => s x || t x) u && !Near k nbr s u) ≤
              m.countP fun u => Near (k.filter fun x => !s x) nbr t u && !Near k nbr s u :=
            count_mono fun u _ hu => by
              have hu : Near k nbr (fun x => s x || t x) u = true ∧ Near k nbr s u = false := by simpa using hu
              obtain ⟨x, hx, sx, nx⟩ := near_iff.1 hu.1
              have ns : s x = false := by
                cases w : s x with
                | false => rfl
                | true => have := near_iff.2 ⟨x, hx, w, nx⟩; rw [hu.2] at this; cases this
              have tx : t x = true := by simpa [ns] using sx
              have mx : x ∈ k.filter fun x => !s x := List.mem_filter.2 ⟨hx, by simp [ns]⟩
              have := near_iff.2 ⟨x, mx, tx, nx⟩
              rw [this, hu.2]; rfl
          omega)
      have f1 : ∀ x ∈ k, s x = true → x ∈ k.filter s := fun x hx w => List.mem_filter.2 ⟨hx, w⟩
      have f2 : ∀ x ∈ k, s x = false → x ∈ k.filter fun x => !s x := fun x hx w => List.mem_filter.2 ⟨hx, by rw [w]; rfl⟩
      refine ⟨fun x => if s x then h1 x else h2 x, fun x hx => ?_, fun x hx y hy e => ?_⟩
      · show (if s x then h1 x else h2 x) ∈ m ∧ nbr x (if s x then h1 x else h2 x) = true
        cases w : s x with
        | true => have := p1.1 x (f1 x hx w); simp only [if_true]; exact ⟨(List.mem_filter.1 this.1).1, this.2⟩
        | false => have := p2.1 x (f2 x hx w); simp only [Bool.false_eq_true, if_false]; exact ⟨(List.mem_filter.1 this.1).1, this.2⟩
      · cases w : s x <;> cases v : s y <;> simp only [w, v, if_true, Bool.false_eq_true, if_false] at e
        · exact p2.2 x (f2 x hx w) y (f2 y hy v) e
        · have a1 := (List.mem_filter.1 (p2.1 x (f2 x hx w)).1).2
          have a2 := (List.mem_filter.1 (p1.1 y (f1 y hy v)).1).2
          rw [e, a2] at a1; cases a1
        · have a1 := (List.mem_filter.1 (p1.1 x (f1 x hx w)).1).2
          have a2 := (List.mem_filter.1 (p2.1 y (f2 y hy v)).1).2
          rw [← e, a1] at a2; cases a2
        · exact p1.2 x (f1 x hx w) y (f1 y hy v) e
    · have nl' := List.nodup_cons.1 nl
      have c := hc fun x => decide (x = a)
      have one : 0 < (a :: l).countP fun x => decide (x = a) :=
        (List.countP_pos _).2 ⟨a, List.mem_cons_self _ _, by simp⟩
      obtain ⟨u, hu, wu⟩ := (List.countP_pos _).1 (Nat.lt_of_lt_of_le one c)
      obtain ⟨x, _, sx, nx⟩ := near_iff.1 wu
      have : x = a := by simpa using sx
      subst this
      obtain ⟨h, p⟩ := hall nbr n l (m.filter fun v => !decide (v = u)) (by simp at len; exact len)
        nl'.2 (nm.sublist (List.filter_sublist _)) (fun t => by
          rw [count_filter]
          by_cases z : l.countP t = 0
          · rw [z]; exact Nat.zero_le _
          · have e : l.countP t ≤ (x :: l).countP fun y => t y && !decide (y = x) := by
              rw [List.countP_cons]
              refine Nat.le_trans (count_mono fun y hy ty => ?_) (Nat.le_add_right _ _)
              have : y ≠ x := fun w => nl'.1 (w ▸ hy)
              simp [ty, this]
            have e' : ((x :: l).countP fun y => t y && !decide (y = x)) < (x :: l).length := by
              rw [List.countP_cons]
              have := List.countP_le_length (fun y => t y && !decide (y = x)) (l := l)
              simp; omega
            have no : (x :: l).countP (fun y => t y && !decide (y = x)) <
                m.countP (Near (x :: l) nbr fun y => t y && !decide (y = x)) := by
              refine Nat.lt_of_not_le fun w => tight ⟨_, by omega, e', w⟩
            have sp := count_split m (Near (x :: l) nbr fun y => t y && !decide (y = x)) fun v => decide (v = u)
            have o : (m.countP fun v => Near (x :: l) nbr (fun y => t y && !decide (y = x)) v && decide (v = u)) ≤ 1 := by
              have := count_inj (fun (v : β) (_ : Unit) => v = u) m [()]
                (fun v => Near (x :: l) nbr (fun y => t y && !decide (y = x)) v && decide (v = u)) (fun _ => true) nm
                (fun v _ hv => ⟨(), List.mem_singleton.2 rfl, rfl, by simp at hv; exact hv.2⟩)
                (fun v _ w _ _ a b => a.trans b.symm)
              exact this
            have q : (m.countP fun v => Near (x :: l) nbr (fun y => t y && !decide (y = x)) v && !decide (v = u)) ≤
                m.countP fun v => Near l nbr t v && !decide (v = u) := count_mono fun v _ hv => by
              have hv : Near (x :: l) nbr (fun y => t y && !decide (y = x)) v = true ∧ ¬ v = u := by simpa using hv
              obtain ⟨y, hy, sy, ny⟩ := near_iff.1 hv.1
              have sy : t y = true ∧ ¬ y = x := by simpa using sy
              have : y ∈ l := (List.mem_cons.1 hy).resolve_left sy.2
              rw [near_iff.2 ⟨y, this, sy.1, ny⟩]; simp [hv.2]
            omega)
      have far : ∀ y ∈ l, h y ≠ u := fun y hy w => by
        have := (List.mem_filter.1 (p.1 y hy).1).2
        simp [w] at this
      have ne : ∀ y ∈ l, y ≠ x := fun y hy w => nl'.1 (w ▸ hy)
      refine ⟨fun y => if y = x then u else h y, fun y hy => ?_, fun y hy z hz e => ?_⟩
      · show (if y = x then u else h y) ∈ m ∧ nbr y (if y = x then u else h y) = true
        by_cases w : y = x
        · subst w; simp only [if_true]; exact ⟨hu, nx⟩
        · have := p.1 y ((List.mem_cons.1 hy).resolve_left w)
          simp only [if_neg w]; exact ⟨(List.mem_filter.1 this.1).1, this.2⟩
      · by_cases w : y = x <;> by_cases v : z = x
        · exact w.trans v.symm
        · simp only [if_pos w, if_neg v] at e
          exact absurd e.symm (far z ((List.mem_cons.1 hz).resolve_left v))
        · simp only [if_neg w, if_pos v] at e
          exact absurd e (far y ((List.mem_cons.1 hy).resolve_left w))
        · simp only [if_neg w, if_neg v] at e
          exact p.2 y ((List.mem_cons.1 hy).resolve_left w) z ((List.mem_cons.1 hz).resolve_left v) e

/-- If every member of l spreads N units and no member of m receives more than N, the members
of l can be placed on different members of m that receive something from them. -/
theorem weighted [DecidableEq α] [DecidableEq β] [Inhabited β] {l : List α} {m : List β} (nl : l.Nodup) (nm : m.Nodup)
    (f : α → β → Nat) {N : Nat} (pos : 0 < N) (row : ∀ a ∈ l, N ≤ sum m (f a))
    (col : ∀ b ∈ m, sum l (fun a => f a b) ≤ N) :
    ∃ h, Placed l m (fun a b => decide (0 < f a b)) h := by
  refine hall _ l.length l m (Nat.le_refl _) nl nm fun s => ?_
  refine Nat.le_of_mul_le_mul_left (c := N) ?_ pos
  rw [Nat.mul_comm N, Nat.mul_comm N]
  have e1 : l.countP s * N ≤ sum l fun a => sum m fun b => if s a then f a b else 0 := by
    rw [← sum_if]
    refine sum_le fun a ha => ?_
    cases s a
    · exact Nat.zero_le _
    · simp only [if_true]; exact row a ha
  rw [sum_comm] at e1
  refine Nat.le_trans e1 ?_
  rw [← sum_if]
  refine sum_le fun b hb => ?_
  cases w : Near l (fun a b => decide (0 < f a b)) s b with
  | true =>
    simp only [if_true]
    exact Nat.le_trans (sum_le fun a _ => by cases s a <;> simp) (col b hb)
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine Nat.le_trans (sum_le (g := fun _ => 0) fun a ha => ?_) (Nat.le_of_eq (sum_zero l))
    cases v : s a with
    | false => simp
    | true =>
      simp only [if_true]
      refine Nat.le_of_not_lt fun p => ?_
      have := near_iff (nbr := fun a b => decide (0 < f a b)) (u := b) |>.2 ⟨a, ha, v, decide_eq_true p⟩
      rw [w] at this; cases this

/-! ## Placements -/

theorem count_one [DecidableEq β] {m : List β} (nm : m.Nodup) (q : β → Bool) (u : β) :
    (m.countP fun v => q v && decide (v = u)) ≤ 1 :=
  count_inj (fun (v : β) (_ : Unit) => v = u) m [()] _ (fun _ => true) nm
    (fun v _ hv => ⟨(), List.mem_singleton.2 rfl, rfl, by simp at hv; exact hv.2⟩)
    (fun _ _ _ _ _ a b => a.trans b.symm)

/-- Some member of l is placed on p. -/
def Hit [DecidableEq β] (l : List α) (f : α → β) (p : β) : Bool := l.any fun a => decide (f a = p)

theorem hit_iff [DecidableEq β] {l : List α} {f : α → β} {p : β} : Hit l f p = true ↔ ∃ a ∈ l, f a = p := by
  unfold Hit; rw [List.any_eq_true]
  exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, of_decide_eq_true e⟩, fun ⟨a, h, e⟩ => ⟨a, h, decide_eq_true e⟩⟩

theorem count_hit [DecidableEq α] [DecidableEq β] {l : List α} {m : List β} {R : α → β → Bool} {f : α → β}
    (nl : l.Nodup) (nm : m.Nodup) (pf : Placed l m R f) (T : β → Bool) :
    (m.countP fun p => Hit l f p && T p) = l.countP fun a => T (f a) := by
  apply Nat.le_antisymm
  · refine count_inj (fun p a => f a = p) m l _ _ nm (fun p _ h => ?_) (fun _ _ _ _ _ a b => a.symm.trans b)
    have h : Hit l f p = true ∧ T p = true := by simpa using h
    obtain ⟨a, ha, e⟩ := hit_iff.1 h.1
    exact ⟨a, ha, by rw [e]; exact h.2, e⟩
  · refine count_inj (fun a p => f a = p) l m _ _ nl (fun a ha h => ⟨f a, (pf.1 a ha).1, ?_, rfl⟩)
      (fun a ha b hb p x y => pf.2 a ha b hb (x.trans y.symm))
    rw [hit_iff.2 ⟨a, ha, rfl⟩, h]; rfl

/-- A placement on a list of the same length uses every member. -/
theorem onto [DecidableEq α] [DecidableEq β] {l : List α} {m : List β} {R : α → β → Bool} {f : α → β}
    (nl : l.Nodup) (nm : m.Nodup) (pf : Placed l m R f) (len : m.length ≤ l.length) :
    ∀ p ∈ m, ∃ a ∈ l, f a = p := by
  have h := count_hit nl nm pf fun _ => true
  have a : (l.countP fun _ => true) = l.length := (List.countP_eq_length _).2 fun _ _ => rfl
  rw [a] at h
  have le := List.countP_le_length (fun p => Hit l f p && true) (l := m)
  intro p hp
  have := (List.countP_eq_length _).1 (show m.countP (fun p => Hit l f p && true) = m.length by omega) p hp
  exact hit_iff.1 (by simpa using this)

/-- Between two placements every number of members on marked places occurs. -/
theorem between [DecidableEq α] [DecidableEq β] {l : List α} {m : List β} {R : α → β → Bool} (nl : l.Nodup)
    (T : β → Bool) {k : Nat} : ∀ (n : Nat) (f g : α → β), (l.countP fun a => !decide (f a = g a)) ≤ n →
    Placed l m R f → Placed l m R g → (l.countP fun a => T (f a)) ≤ k → k ≤ (l.countP fun a => T (g a)) →
    ∃ h, Placed l m R h ∧ (l.countP fun a => T (h a)) = k := by
  intro n
  induction n with
  | zero =>
    intro f g z pf pg lo hi
    refine ⟨f, pf, Nat.le_antisymm lo (Nat.le_trans hi (count_mono fun a ha ta => ?_))⟩
    have : ¬ (!decide (f a = g a)) = true := (List.countP_eq_zero _).1 (Nat.le_zero.1 z) a ha
    have : f a = g a := by simpa using this
    rw [this]; exact ta
  | succ n ih =>
    intro f g z pf pg lo hi
    by_cases free : ∃ a ∈ l, f a ≠ g a ∧ ∀ b ∈ l, f b ≠ g a
    · obtain ⟨a, ha, ne, no⟩ := free
      by_cases e : k ≤ l.countP fun a => T (f a)
      · exact ⟨f, pf, Nat.le_antisymm lo e⟩
      let f' : α → β := fun x => if x = a then g a else f x
      have fa : f' a = g a := if_pos rfl
      have fo : ∀ x, x ≠ a → f' x = f x := fun x w => if_neg w
      refine ih f' g ?_ ⟨fun x hx => ?_, fun x hx y hy w => ?_⟩ pg ?_ hi
      · have s := count_split l (fun a => !decide (f a = g a)) fun x => decide (x = a)
        have one : 0 < l.countP fun x => !decide (f x = g x) && decide (x = a) :=
          (List.countP_pos _).2 ⟨a, ha, by simp [ne]⟩
        have le : (l.countP fun x => !decide (f' x = g x)) ≤
            l.countP fun x => !decide (f x = g x) && !decide (x = a) := count_mono fun x _ hx => by
          have hx : ¬ f' x = g x := by simpa using hx
          have w : x ≠ a := fun w => hx (by rw [w, fa])
          rw [fo x w] at hx
          simp [hx, w]
        omega
      · by_cases w : x = a
        · rw [w, fa]; exact pg.1 a ha
        · rw [fo x w]; exact pf.1 x hx
      · by_cases u : x = a <;> by_cases v : y = a
        · exact u.trans v.symm
        · rw [u, fa, fo y v] at w; exact (no y hy w.symm).elim
        · rw [v, fa, fo x u] at w; exact (no x hx w).elim
        · rw [fo x u, fo y v] at w; exact pf.2 x hx y hy w
      · have s := count_split l (fun x => T (f' x)) fun x => decide (x = a)
        have o := count_one nl (fun x => T (f' x)) a
        have le : (l.countP fun x => T (f' x) && !decide (x = a)) ≤ l.countP fun x => T (f x) :=
          count_mono fun x _ hx => by
            have hx : T (f' x) = true ∧ ¬ x = a := by simpa using hx
            rw [← fo x hx.2]; exact hx.1
        omega
    · refine ⟨f, pf, Nat.le_antisymm lo (Nat.le_trans hi ?_)⟩
      refine count_inj (fun a b => f b = g a) l l _ _ nl (fun a ha ta => ?_)
        (fun a ha a' ha' b x y => pg.2 a ha a' ha' (x.symm.trans y))
      by_cases e : f a = g a
      · exact ⟨a, ha, by rw [e]; exact ta, e⟩
      · have : ∃ b ∈ l, f b = g a := by
          by_cases w : ∃ b ∈ l, f b = g a
          · exact w
          · exact (free ⟨a, ha, e, fun b hb h => w ⟨b, hb, h⟩⟩).elim
        obtain ⟨b, hb, e⟩ := this
        exact ⟨b, hb, by rw [e]; exact ta, e⟩

/-! ## Levels that spread evenly -/

/-- Every member of l has d > 0 neighbors in m, and every member of m has e neighbors in l. -/
structure Even (l : List α) (m : List β) (R : α → β → Bool) (d e : Nat) : Prop where
  pos : 0 < d
  out : ∀ a ∈ l, m.countP (R a) = d
  into : ∀ b ∈ m, (l.countP fun a => R a b) = e

theorem Even.double {l : List α} {m : List β} {R : α → β → Bool} {d e : Nat} (h : Even l m R d e) :
    l.length * d = m.length * e := by
  have a : sum l (fun a => sum m fun b => if R a b then 1 else 0) = l.length * d := by
    rw [← sum_const]
    exact sum_congr fun a ha => by rw [sum_if, h.out a ha, Nat.mul_one]
  have b : sum m (fun b => sum l fun a => if R a b then 1 else 0) = m.length * e := by
    rw [← sum_const]
    exact sum_congr fun b hb => by rw [sum_if (p := fun a => R a b), h.into b hb, Nat.mul_one]
  rw [← a, ← b, sum_comm]

theorem sum_same [DecidableEq β] {m : List β} (nm : m.Nodup) {p : β} (hp : p ∈ m) (c : Nat) :
    sum m (fun q => if p = q then c else 0) = c := by
  have h := sum_if m (fun q => decide (p = q)) c
  simp only [decide_eq_true_eq] at h
  rw [h]
  have a : m.countP (fun q => decide (p = q)) ≤ 1 := by
    have := count_one nm (fun _ => true) p
    refine Nat.le_trans (count_mono fun q _ hq => ?_) this
    have : p = q := by simpa using hq
    simp [this]
  have b : 0 < m.countP fun q => decide (p = q) := (List.countP_pos _).2 ⟨p, hp, by simp⟩
  rw [show m.countP (fun q => decide (p = q)) = 1 by omega, Nat.one_mul]

theorem sum_same' [DecidableEq β] {m : List β} (nm : m.Nodup) {p : β} (hp : p ∈ m) (c : Nat) :
    sum m (fun q => if q = p then c else 0) = c :=
  (sum_congr fun q _ => by simp only [eq_comm]).trans (sum_same nm hp c)

end RankPairs
