/-!
Six additive rows for any number of planes on a common triangle,
research/spaces/plane_min.md. Append to PlaneMinimum.lean.

Three labels are shared by all p copies. Every copy has three private labels. In
each copy ten triples of labels are allowed, and only they and their subsets may
appear together. A row gives every label a price and rejects a set when its total
is above the cap of the row. The rows are exact when the sets that no row rejects
are the allowed ones.

PlaneMinimum.lean settles two copies. Here six rows with explicit integers work for
every p, and for p at least two no smaller number does, with prices of any additive
kind.
-/
namespace PlaneRows
open PlaneMinimum (Cut Cell Grid Price pack unpack legal)

/-- The label s i is shared and u h i is private to copy h. -/
inductive Label (p : Nat) where
  | s (i : Fin 3)
  | u (h : Fin p) (i : Fin 3)
  deriving DecidableEq

variable {p : Nat}

/-- All labels of the set are in the list. -/
def Within (g : Label p → Bool) (F : List (Label p)) : Prop := ∀ x, g x = true → x ∈ F

/-- Ten triangles for each copy, one of them common to all. Indices count modulo three. -/
def Legal (g : Label p → Bool) : Prop :=
  Within g [.s 0,.s 1,.s 2] ∨ ∃ (h : Fin p) (i : Fin 3),
    Within g [.s i,.s (i+1),.u h (i+2)] ∨ Within g [.s i,.u h i,.u h (i+1)] ∨
      Within g [.s i,.u h i,.u h (i+2)]

/-! ## Totals -/

def copies : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (copies n).map Fin.succ

theorem mem_copies : ∀ {n : Nat} (h : Fin n), h ∈ copies n
  | n+1,h => by
    cases h using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ h => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (mem_copies h))

theorem copies_nodup : ∀ n, (copies n).Nodup
  | 0 => List.nodup_nil
  | n+1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_,?_⟩
    · obtain ⟨x,_,e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x e
    exact List.pairwise_map.mpr ((copies_nodup n).imp fun ne e => ne (Fin.succ_inj.mp e))

def three (h : Fin p) : List (Label p) := [.u h 0,.u h 1,.u h 2]

def labels (p : Nat) : List (Label p) := .s 0 :: .s 1 :: .s 2 :: (copies p).bind three

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem mem_labels (x : Label p) : x ∈ labels p := by
  cases x with
  | s i => rcases fin3 i with rfl|rfl|rfl <;> simp [labels]
  | u h i =>
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_bind.mpr ⟨h,mem_copies h,?_⟩)))
    rcases fin3 i with rfl|rfl|rfl <;> simp [three]

theorem bind_nodup {A B : Type} (f : A → List B) : ∀ l : List A, l.Nodup →
    (∀ a ∈ l, (f a).Nodup) → (∀ a b x, x ∈ f a → x ∈ f b → a = b) → (l.bind f).Nodup
  | [],_,_,_ => List.nodup_nil
  | a::l,nd,each,apart => by
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [List.bind_cons]
    refine List.pairwise_append.mpr ⟨each a (List.mem_cons_self _ _),
      bind_nodup f l nd (fun b hb => each b (List.mem_cons_of_mem _ hb)) apart,?_⟩
    rintro x hx y hy rfl
    obtain ⟨b,hb,hx'⟩ := List.mem_bind.mp hy
    exact no (apart a b x hx hx' ▸ hb)

theorem labels_nodup : (labels p).Nodup := by
  have tail : ((copies p).bind three).Nodup := by
    refine bind_nodup three _ (copies_nodup p) (fun h _ => by simp [three]) ?_
    intro a b x ha hb
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with h|h|h <;> exact (Label.u.inj h).1
  have private' : ∀ i, Label.s i ∉ (copies p).bind three := by
    intro i h
    obtain ⟨a,_,h⟩ := List.mem_bind.mp h
    simp [three] at h
  have a := private' 0
  have b := private' 1
  have c := private' 2
  unfold labels
  simp only [List.nodup_cons,List.mem_cons,Label.s.injEq,not_or]
  exact ⟨⟨by decide,by decide,a⟩,⟨by decide,b⟩,c,tail⟩

section Score
variable {G : Type} [Add G] [OfNat G 0]

/-- The total price of the labels in a set. -/
def score (w : Label p → G) (g : Label p → Bool) : List (Label p) → G
  | [] => 0
  | x::l => (if g x then w x else 0) + score w g l

end Score

def sum (w : Label p → Nat) : List (Label p) → Nat
  | [] => 0
  | x::l => w x + sum w l

theorem sum_erase (w : Label p → Nat) {x : Label p} {m : List (Label p)} (h : x ∈ m) :
    sum w m = w x + sum w (m.erase x) := by
  induction m with
  | nil => cases h
  | cons y m ih =>
    by_cases e : y = x
    · subst e
      rw [List.erase_cons_head]
      rfl
    have mem := (List.mem_cons.mp h).resolve_left fun h => e h.symm
    rw [List.erase_cons_tail (by simpa using e)]
    show w y + sum w m = w x + (w y + sum w (m.erase x))
    rw [ih mem]
    omega

/-- A set inside a list costs at most the whole list. -/
theorem score_le (w : Label p → Nat) (g : Label p → Bool) : ∀ (l m : List (Label p)), l.Nodup →
    (∀ x ∈ l, g x = true → x ∈ m) → score w g l ≤ sum w m
  | [],_,_,_ => Nat.zero_le _
  | x::l,m,nd,h => by
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    show (if g x then w x else 0) + score w g l ≤ _
    by_cases yes : g x = true
    · rw [if_pos yes,sum_erase w (h x (List.mem_cons_self _ _) yes)]
      refine Nat.add_le_add_left (score_le w g l _ nd fun y hy gy => ?_) _
      refine (List.mem_erase_of_ne ?_).mpr (h y (List.mem_cons_of_mem _ hy) gy)
      rintro rfl
      exact no hy
    rw [if_neg yes,Nat.zero_add]
    exact score_le w g l m nd fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Different labels of a set cost at most the whole set. -/
theorem le_score (w : Label p → Nat) (g : Label p → Bool) : ∀ (l m : List (Label p)), m.Nodup →
    (∀ x ∈ m, g x = true ∧ x ∈ l) → sum w m ≤ score w g l
  | [],m,_,h => by
    cases m with
    | nil => exact Nat.le_refl _
    | cons x m => exact nomatch (h x (List.mem_cons_self _ _)).2
  | x::l,m,nd,h => by
    show _ ≤ (if g x then w x else 0) + score w g l
    by_cases mem : x ∈ m
    · rw [if_pos (h x mem).1,sum_erase w mem]
      refine Nat.add_le_add_left (le_score w g l _ (nd.erase x) fun y hy => ?_) _
      have ne : y ≠ x := by
        rintro rfl
        exact nd.not_mem_erase hy
      obtain ⟨gy,hy⟩ := h y (List.mem_of_mem_erase hy)
      exact ⟨gy,(List.mem_cons.mp hy).resolve_left ne⟩
    refine Nat.le_trans (le_score w g l m nd fun y hy => ?_) (Nat.le_add_left _ _)
    obtain ⟨gy,hy'⟩ := h y hy
    refine ⟨gy,(List.mem_cons.mp hy').resolve_left ?_⟩
    rintro rfl
    exact mem hy

/-! ## The six rows -/

/-- Charge two on one shared label and on the matching private label of every copy. -/
def rowA (i : Fin 3) : Label p → Nat
  | .s j => if j = i then 2 else 1
  | .u _ j => if j = i then 2 else 0

/-- Later copies pay more on two private labels and less on the third. -/
def rowB (i : Fin 3) : Label p → Nat
  | .s j => if j = i+1 then 1 else 0
  | .u h j => if j = i then 4*p - (2*h.val+2) else if j = i+1 then 2*h.val+1 else 2*h.val+2

def Passes (g : Label p → Bool) : Prop :=
  ∀ i, score (rowA i) g (labels p) ≤ 4 ∧ score (rowB i) g (labels p) ≤ 4*p

theorem within_le {g : Label p → Bool} {F : List (Label p)} (h : Within g F) (w : Label p → Nat) :
    score w g (labels p) ≤ sum w F := score_le w g _ _ labels_nodup fun x _ => h x

theorem legal_passes (pos : 0 < p) {g : Label p → Bool} (h : Legal g) : Passes g := by
  intro j
  rcases h with h|⟨c,i,h|h|h⟩ <;>
    refine ⟨Nat.le_trans (within_le h _) ?_,Nat.le_trans (within_le h _) ?_⟩
  all_goals
    try have := c.isLt
    try rcases fin3 i with rfl|rfl|rfl
  all_goals
    rcases fin3 j with rfl|rfl|rfl <;> simp [sum,rowA,rowB] <;> omega

section Back
variable {g : Label p → Bool} (h : Passes g)
include h

theorem total_le (i : Fin 3) (m : List (Label p)) (nd : m.Nodup) (on : ∀ x ∈ m, g x = true) :
    sum (rowA i) m ≤ 4 ∧ sum (rowB i) m ≤ 4*p :=
  ⟨Nat.le_trans (le_score _ g _ m nd fun x hx => ⟨on x hx,mem_labels x⟩) (h i).1,
    Nat.le_trans (le_score _ g _ m nd fun x hx => ⟨on x hx,mem_labels x⟩) (h i).2⟩

theorem one_copy {a b : Fin p} {i j : Fin 3} (x : g (.u a i) = true) (y : g (.u b j) = true) :
    a = b := by
  have order : ∀ {a b : Fin p} {i j : Fin 3}, g (.u a i) = true → g (.u b j) = true →
      ¬ a.val < b.val := by
    intro a b i j x y lt
    have ne : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ lt)
    have := (total_le h i [.u a i,.u b j] (by simp [ne]) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact x
      rcases List.mem_cons.mp hz with rfl|hz
      · exact y
      cases hz)).2
    have := a.isLt
    have := b.isLt
    rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
      simp [sum,rowB] at * <;> omega
  have := order x y
  have := order y x
  exact Fin.ext (by omega)

/-- No forbidden triple of one copy passes all six rows. -/
theorem miss (c : Fin p) (i : Fin 3) :
    ¬ (g (.s i) = true ∧ g (.s (i+1)) = true ∧ g (.u c i) = true) ∧
    ¬ (g (.s i) = true ∧ g (.s (i+1)) = true ∧ g (.u c (i+1)) = true) ∧
    ¬ (g (.s i) = true ∧ g (.u c (i+1)) = true ∧ g (.u c (i+2)) = true) ∧
    ¬ (g (.u c 0) = true ∧ g (.u c 1) = true ∧ g (.u c 2) = true) := by
  have lt := c.isLt
  have row := fun (j : Fin 3) (x y z : Label p) (nd : [x,y,z].Nodup)
      (on : g x = true ∧ g y = true ∧ g z = true) =>
    total_le h j [x,y,z] nd (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact on.1
      · exact on.2.1
      exact on.2.2)
  refine ⟨fun on => ?_,fun on => ?_,fun on => ?_,fun on => ?_⟩
  · have := (row i _ _ _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) on).1
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,rowA] at this
  · have := (row (i+1) _ _ _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) on).1
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,rowA] at this
  · have := (row (i+2) _ _ _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) on).2
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,rowB] at this <;> omega
  have := (row 0 _ _ _ (by simp) on).2
  simp [sum,rowB] at this
  omega

end Back

def tri (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

theorem tri_eq (f : Fin 3 → Bool) : tri (f 0) (f 1) (f 2) = f := by
  funext i
  rcases fin3 i with rfl|rfl|rfl <;> rfl

/-- In one copy a set with a private label and without a forbidden triple lies in an
allowed triangle. -/
theorem local_check : ∀ a0 a1 a2 b0 b1 b2 : Bool,
    let a := tri a0 a1 a2
    let b := tri b0 b1 b2
    (b 0 = true ∨ b 1 = true ∨ b 2 = true) →
    (∀ i : Fin 3, ¬ (a i = true ∧ a (i+1) = true ∧ b i = true) ∧
      ¬ (a i = true ∧ a (i+1) = true ∧ b (i+1) = true) ∧
      ¬ (a i = true ∧ b (i+1) = true ∧ b (i+2) = true) ∧
      ¬ (b 0 = true ∧ b 1 = true ∧ b 2 = true)) →
    ∃ i ∈ [(0 : Fin 3),1,2],
      (a (i+2) = false ∧ b i = false ∧ b (i+1) = false) ∨
      (a (i+1) = false ∧ a (i+2) = false ∧ b (i+2) = false) ∨
      (a (i+1) = false ∧ a (i+2) = false ∧ b (i+1) = false) := by decide

theorem off_of {g : Label p → Bool} {F : List (Label p)} (h : Within g F) (x : Label p)
    (no : x ∉ F) : g x = false := by
  cases e : g x with
  | false => rfl
  | true => exact (no (h x e)).elim

/-- When all private labels lie in copy d, three of the other labels decide each
triangle of that copy. -/
theorem triangle (g : Label p → Bool) (d : Fin p) (others : ∀ e i, e ≠ d → g (.u e i) = false)
    (i : Fin 3) :
    (Within g [.s i,.s (i+1),.u d (i+2)] ↔
      g (.s (i+2)) = false ∧ g (.u d i) = false ∧ g (.u d (i+1)) = false) ∧
    (Within g [.s i,.u d i,.u d (i+1)] ↔
      g (.s (i+1)) = false ∧ g (.s (i+2)) = false ∧ g (.u d (i+2)) = false) ∧
    (Within g [.s i,.u d i,.u d (i+2)] ↔
      g (.s (i+1)) = false ∧ g (.s (i+2)) = false ∧ g (.u d (i+1)) = false) := by
  have clash : ∀ {v : Label p}, g v = true → g v = false → False := fun a b =>
    Bool.noConfusion (a.symm.trans b)
  have same : ∀ e j, g (.u e j) = true → e = d := fun e j on =>
    Classical.byContradiction fun ne => clash on (others e j ne)
  refine ⟨⟨fun h => ⟨off_of h _ ?_,off_of h _ ?_,off_of h _ ?_⟩,fun ⟨x,y,z⟩ v hv => ?_⟩,
    ⟨fun h => ⟨off_of h _ ?_,off_of h _ ?_,off_of h _ ?_⟩,fun ⟨x,y,z⟩ v hv => ?_⟩,
    ⟨fun h => ⟨off_of h _ ?_,off_of h _ ?_,off_of h _ ?_⟩,fun ⟨x,y,z⟩ v hv => ?_⟩⟩
  any_goals (rcases fin3 i with rfl|rfl|rfl <;> simp; done)
  all_goals
    cases v with
    | s j => rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
        first | (simp; done) | exact (clash hv x).elim | exact (clash hv y).elim | exact (clash hv z).elim
    | u b j =>
      cases same b j hv
      rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
        first | (simp; done) | exact (clash hv x).elim | exact (clash hv y).elim | exact (clash hv z).elim

/-- A set passes the six rows exactly when it is allowed. -/
theorem passes_iff (pos : 0 < p) (g : Label p → Bool) : Passes g ↔ Legal g := by
  refine ⟨fun h => ?_,legal_passes pos⟩
  by_cases any : ∃ c i, g (.u c i) = true
  · obtain ⟨c,i,on⟩ := any
    have others : ∀ b j, b ≠ c → g (.u b j) = false := by
      intro b j ne
      cases e : g (.u b j) with
      | false => rfl
      | true => exact (ne (one_copy h e on)).elim
    have check := local_check (g (.s 0)) (g (.s 1)) (g (.s 2)) (g (.u c 0)) (g (.u c 1)) (g (.u c 2))
    simp only [tri_eq (fun i => g (.s i)),tri_eq (fun i => g (.u c i))] at check
    obtain ⟨i,_,h⟩ := check (by rcases fin3 i with rfl|rfl|rfl <;> simp [on]) fun i => miss h c i
    obtain ⟨x,y,z⟩ := triangle g c others i
    exact .inr ⟨c,i,h.imp x.mpr fun h => h.imp y.mpr z.mpr⟩
  refine .inl ?_
  intro v hv
  cases v with
  | s j => rcases fin3 j with rfl|rfl|rfl <;> simp
  | u b j => exact (any ⟨b,j,hv⟩).elim

/-! ## Exact sets of rows -/

/-- A row has a price for every label and a set of rejected totals. Cut says that two
accepted totals and two rejected totals never have the same sum. A cap has this
property in every ordered group. -/
structure Row (G : Type) [Add G] (p : Nat) where
  w : Label p → G
  q : G → Bool
  cut : Cut q

def Exact {G : Type} [Add G] [OfNat G 0] {n : Nat} (T : Fin n → Row G p) : Prop :=
  ∀ g, ¬ Legal g ↔ ∃ j, (T j).q (score (T j).w g (labels p)) = true

def natRow (w : Label p → Nat) (cap : Nat) : Row Nat p where
  w := w
  q x := decide (x > cap)
  cut := PlaneMinimum.nat_cut cap

def six (j : Fin 6) : Row Nat p :=
  if h : j.val < 3 then natRow (rowA ⟨j.val,h⟩) 4 else natRow (rowB ⟨j.val-3,by omega⟩) (4*p)

theorem six_exact (pos : 0 < p) : Exact (six (p:=p)) := by
  intro g
  rw [← passes_iff pos]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    refine no fun i => ⟨Nat.le_of_not_lt fun lt => none ⟨⟨i.val,by omega⟩,?_⟩,
      Nat.le_of_not_lt fun lt => none ⟨⟨i.val+3,by omega⟩,?_⟩⟩
    · rw [six,dif_pos i.isLt]
      exact decide_eq_true lt
    rw [six,dif_neg (show ¬ i.val+3 < 3 by omega)]
    exact decide_eq_true (show score (rowB ⟨i.val+3-3,_⟩) g (labels p) > 4*p from lt)
  rintro ⟨j,h⟩ pass
  unfold six at h
  split at h
  · exact Nat.not_lt.mpr (pass _).1 (of_decide_eq_true h)
  exact Nat.not_lt.mpr (pass _).2 (of_decide_eq_true h)

/-! ## Two copies are already as hard -/

section Lower
variable {q : Nat}

def c0 : Fin (q+2) := ⟨0,Nat.zero_lt_succ _⟩
def c1 : Fin (q+2) := ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

/-- A set of labels in the numbering of PlaneMinimum, placed in the first two copies. -/
def lift (g : Grid) : Label (q+2) → Bool
  | .s i => tri (g .a) (g .b) (g .e) i
  | .u ⟨0,_⟩ i => tri (g .c) (g .d) (g .f) i
  | .u ⟨1,_⟩ i => tri (g .g) (g .h) (g .i) i
  | .u ⟨_+2,_⟩ _ => false

theorem labels_split : ∃ rest : List (Label (q+2)), (∀ g, ∀ x ∈ rest, lift g x = false) ∧
    labels (q+2) = .s 0 :: .s 1 :: .s 2 :: .u c0 0 :: .u c0 1 :: .u c0 2 ::
      .u c1 0 :: .u c1 1 :: .u c1 2 :: rest := by
  refine ⟨(((copies q).map Fin.succ).map Fin.succ).bind three,?_,rfl⟩
  intro g x hx
  obtain ⟨h,hh,hx⟩ := List.mem_bind.mp hx
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hh
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp ‹h ∈ List.map Fin.succ (copies q)›
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> rfl

section Algebra
variable {G : Type} [Add G] [Std.Associative ((· + ·) : G → G → G)]
  [Std.Commutative ((· + ·) : G → G → G)]
  [OfNat G 0] [Std.LawfulIdentity ((· + ·) : G → G → G) (0:G)]

def restrict (T : Row G (q+2)) : Price G where
  w
    | .a => T.w (.s 0)
    | .b => T.w (.s 1)
    | .c => T.w (.u c0 0)
    | .d => T.w (.u c0 1)
    | .e => T.w (.s 2)
    | .f => T.w (.u c0 2)
    | .g => T.w (.u c1 0)
    | .h => T.w (.u c1 1)
    | .i => T.w (.u c1 2)
  q := T.q
  cut := T.cut

omit [Std.Associative ((· + ·) : G → G → G)] [Std.Commutative ((· + ·) : G → G → G)] in
theorem score_none (w : Label p → G) (g : Label p → Bool) (l : List (Label p))
    (off : ∀ x ∈ l, g x = false) : score w g l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (if g x then w x else 0) + score w g l = 0
    rw [off x (List.mem_cons_self _ _),ih fun y hy => off y (List.mem_cons_of_mem _ hy)]
    exact Std.LawfulIdentity.left_id _

theorem score_lift (T : Row G (q+2)) (g : Grid) :
    score T.w (lift g) (labels (q+2)) = (restrict T).score g := by
  obtain ⟨rest,off,eq⟩ := labels_split (q:=q)
  have zero := score_none T.w (lift g) rest (off g)
  rw [eq]
  simp only [score,zero]
  show (if g .a then T.w (.s 0) else 0) + ((if g .b then T.w (.s 1) else 0) +
    ((if g .e then T.w (.s 2) else 0) + ((if g .c then T.w (.u c0 0) else 0) +
    ((if g .d then T.w (.u c0 1) else 0) + ((if g .f then T.w (.u c0 2) else 0) +
    ((if g .g then T.w (.u c1 0) else 0) + ((if g .h then T.w (.u c1 1) else 0) +
    ((if g .i then T.w (.u c1 2) else 0) + 0)))))))) =
    (if g .a then T.w (.s 0) else 0) + (if g .b then T.w (.s 1) else 0) +
    (if g .c then T.w (.u c0 0) else 0) + (if g .d then T.w (.u c0 1) else 0) +
    (if g .e then T.w (.s 2) else 0) + (if g .f then T.w (.u c0 2) else 0) +
    (if g .g then T.w (.u c1 0) else 0) + (if g .h then T.w (.u c1 1) else 0) +
    (if g .i then T.w (.u c1 2) else 0)
  rw [Std.LawfulIdentity.right_id (op := ((· + ·) : G → G → G)) (o := (0:G))]
  ac_rfl

end Algebra

/-! The allowed sets agree -/

def none3 (b : Fin 3 → Bool) : Bool := !(b 0 || b 1 || b 2)

def part (a b c : Fin 3 → Bool) : Bool :=
  none3 c && [0,1,2].any fun i => (!a (i+2) && !b i && !b (i+1)) ||
    (!a (i+1) && !a (i+2) && !b (i+2)) || (!a (i+1) && !a (i+2) && !b (i+1))

def small (g : Grid) : Bool :=
  let a := tri (g .a) (g .b) (g .e)
  let b := tri (g .c) (g .d) (g .f)
  let c := tri (g .g) (g .h) (g .i)
  (none3 b && none3 c) || part a b c || part a c b

set_option maxHeartbeats 5000000 in
theorem small_eq (g : Grid) : legal g = small g := by
  have check : ∀ a b c d e f g h i : Bool,
      let t := pack a b c d e f g h i
      legal t = small t := by decide
  rw [← unpack g]
  exact check _ _ _ _ _ _ _ _ _

theorem none3_iff {d : Fin 3 → Bool} : none3 d = true ↔ ∀ i, d i = false := by
  constructor
  · intro h i
    simp only [none3,Bool.not_eq_true',Bool.or_eq_false_iff] at h
    rcases fin3 i with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    exact h.2
  intro h
  simp [none3,h]

theorem part_iff {a b c : Fin 3 → Bool} : part a b c = true ↔ (∀ i, c i = false) ∧ ∃ i,
    (a (i+2) = false ∧ b i = false ∧ b (i+1) = false) ∨
    (a (i+1) = false ∧ a (i+2) = false ∧ b (i+2) = false) ∨
    (a (i+1) = false ∧ a (i+2) = false ∧ b (i+1) = false) := by
  unfold part
  rw [Bool.and_eq_true,none3_iff,List.any_eq_true]
  refine and_congr Iff.rfl ⟨fun ⟨i,_,h⟩ => ⟨i,?_⟩,fun ⟨i,h⟩ => ⟨i,?_,?_⟩⟩
  · simpa [Bool.or_eq_true,or_assoc,and_assoc] using h
  · rcases fin3 i with rfl|rfl|rfl <;> simp
  simpa [Bool.or_eq_true,or_assoc,and_assoc] using h

/-- The two descriptions of the allowed sets agree. -/
theorem legal_lift (g : Grid) : Legal (lift (q:=q) g) ↔ legal g = true := by
  have far : ∀ (h : Fin (q+2)) i, h ≠ c0 → h ≠ c1 → lift (q:=q) g (.u h i) = false := by
    intro h i x y
    obtain ⟨h,lt⟩ := h
    match h with
    | 0 => exact (x rfl).elim
    | 1 => exact (y rfl).elim
    | h+2 => rfl
  have apart : (c1 : Fin (q+2)) ≠ c0 := fun e => nomatch congrArg Fin.val e
  have quiet : ∀ {d : Fin (q+2)} {i}, (Within (lift (q:=q) g) [.s i,.s (i+1),.u d (i+2)] ∨
      Within (lift (q:=q) g) [.s i,.u d i,.u d (i+1)] ∨
      Within (lift (q:=q) g) [.s i,.u d i,.u d (i+2)]) →
      ∀ e j, e ≠ d → lift (q:=q) g (.u e j) = false := by
    intro d i h e j ne
    rcases h with h|h|h <;> exact off_of h _ (by simp [ne])
  rw [small_eq]
  show _ ↔ (_ || part (fun i => lift (q:=q) g (.s i)) (fun i => lift (q:=q) g (.u c0 i))
    (fun i => lift (q:=q) g (.u c1 i)) || part (fun i => lift (q:=q) g (.s i))
    (fun i => lift (q:=q) g (.u c1 i)) (fun i => lift (q:=q) g (.u c0 i))) = true
  rw [Bool.or_eq_true,Bool.or_eq_true,part_iff,part_iff]
  show _ ↔ ((none3 (fun i => lift (q:=q) g (.u c0 i)) && none3 (fun i => lift (q:=q) g (.u c1 i))) = true ∨ _) ∨ _
  rw [Bool.and_eq_true,none3_iff,none3_iff]
  constructor
  · rintro (h|⟨d,i,h⟩)
    · exact .inl (.inl ⟨fun i => off_of h _ (by simp),fun i => off_of h _ (by simp)⟩)
    have rest := quiet h
    obtain ⟨x,y,z⟩ := triangle (lift g) d rest i
    have h := h.imp x.mp fun h => h.imp y.mp z.mp
    by_cases e0 : d = c0
    · subst e0
      exact .inl (.inr ⟨fun j => rest _ j apart,i,h⟩)
    by_cases e1 : d = c1
    · subst e1
      exact .inr ⟨fun j => rest _ j apart.symm,i,h⟩
    exact .inl (.inl ⟨fun j => rest _ j fun e => e0 e.symm,fun j => rest _ j fun e => e1 e.symm⟩)
  rintro ((⟨x,y⟩|⟨y,i,h⟩)|⟨x,i,h⟩)
  · refine .inl fun v hv => ?_
    cases v with
    | s j => rcases fin3 j with rfl|rfl|rfl <;> simp
    | u d j =>
      have : lift (q:=q) g (.u d j) = false := by
        by_cases e0 : d = c0
        · subst e0; exact x j
        by_cases e1 : d = c1
        · subst e1; exact y j
        exact far d j e0 e1
      exact Bool.noConfusion (hv.symm.trans this)
  · obtain ⟨a,b,c⟩ := triangle (lift (q:=q) g) c0 (fun e j ne => by
      by_cases e1 : e = c1
      · subst e1; exact y j
      exact far e j ne e1) i
    exact .inr ⟨c0,i,h.imp a.mpr fun h => h.imp b.mpr c.mpr⟩
  obtain ⟨a,b,c⟩ := triangle (lift (q:=q) g) c1 (fun e j ne => by
    by_cases e0 : e = c0
    · subst e0; exact x j
    exact far e j e0 ne) i
  exact .inr ⟨c1,i,h.imp a.mpr fun h => h.imp b.mpr c.mpr⟩

end Lower

/-- Exact rows for p copies give exact rows for two. -/
theorem at_least_six {G : Type} [Add G] [Std.Associative ((· + ·) : G → G → G)]
    [Std.Commutative ((· + ·) : G → G → G)] [OfNat G 0]
    [Std.LawfulIdentity ((· + ·) : G → G → G) (0:G)] {n : Nat} (two : 2 ≤ p)
    (T : Fin n → Row G p) (h : Exact T) : 6 ≤ n := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+2 := ⟨p-2,by omega⟩
  refine Price.at_least_six (fun j => restrict (T j)) fun g => ?_
  have eq := h (lift g)
  rw [legal_lift] at eq
  rw [← Bool.not_eq_true,eq]
  simp only [score_lift]
  rfl

/-- For two or more planes on a common triangle the fewest rows are six. -/
theorem rows_iff (two : 2 ≤ p) (n : Nat) : (∃ T : Fin n → Row Nat p, Exact T) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨T,h⟩
    exact at_least_six two T h
  intro big
  let fill : Fin n → Fin 6 := fun j => if ok : j.val < 6 then ⟨j.val,ok⟩ else 0
  refine ⟨fun j => six (fill j),fun g => ?_⟩
  rw [six_exact (by omega) g]
  constructor
  · rintro ⟨k,hk⟩
    let j : Fin n := ⟨k.val,by omega⟩
    have same : fill j = k := by simp [fill,j,k.isLt]
    exact ⟨j,by simpa only [same] using hk⟩
  rintro ⟨k,hk⟩
  exact ⟨fill k,hk⟩

end PlaneRows
