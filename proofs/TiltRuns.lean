import Init

/-!
A single moving token under full tilts. Every signed axis command is
allowed, including one that does nothing at an endpoint. The selected
maximal run and sign determine the landing. Cost counts commands.

Each arc identifier has a chosen witness with one marked use of the run
under study. An arc visiting it several times need only be counted once.
The horizon and first-return contracts below are separate hypotheses.
-/

namespace TiltRuns

abbrev Move (X : Type) := X × Bool

structure Maze (V X S L : Type) where
  port : V → S
  line : S → X → L
  endpoint : L → Bool → S

structure Visit (V X : Type) where
  src : V
  dst : V
  pre : List (Move X)
  sign : Bool
  post : List (Move X)

variable {V X S L A : Type}

def word (a : X) (u v : Visit V X) : List (Move X) :=
  u.pre ++ (a, v.sign) :: v.post

def Maze.step (D : Maze V X S L) (s : S) (m : Move X) : S :=
  D.endpoint (D.line s m.1) m.2

def walk (D : Maze V X S L) (s : S) : List (Move X) → S
  | [] => s
  | m :: w => walk D (D.step s m) w

def Uses (D : Maze V X S L) (a : X) (r : L) (u : Visit V X) :=
  D.line (walk D (D.port u.src) u.pre) a = r ∧
    walk D (D.port u.src) (word a u u) = D.port u.dst

variable {D : Maze V X S L} {a : X} {r : L} {u v : Visit V X}

private theorem walk_append (D : Maze V X S L) (s : S) (p q : List (Move X)) :
    walk D s (p ++ q) = walk D (walk D s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons m _ ih => exact ih (D.step s m)

theorem splice (hu : Uses D a r u) (hv : Uses D a r v) :
    walk D (D.port u.src) (word a u v) = D.port v.dst := by
  rw [← hv.2]
  simp only [word, walk_append, walk, Maze.step, hu.1, hv.1]

theorem splice_length (a : X) (h : u.pre.length ≤ v.pre.length) :
    (word a u v).length ≤ (word a v v).length := by
  simp only [word, List.length_append, List.length_cons]
  omega

/-- No landing at a port before the last command. -/
def Interior (D : Maze V X S L) (s : S) : List (Move X) → Prop
  | [] => True
  | m :: w => (w ≠ [] → ∀ y, D.step s m ≠ D.port y) ∧ Interior D (D.step s m) w

private def Clear (D : Maze V X S L) (s : S) : List (Move X) → Prop
  | [] => True
  | m :: w => (∀ y, D.step s m ≠ D.port y) ∧ Clear D (D.step s m) w

private theorem cut (D : Maze V X S L) (s : S) (p : List (Move X)) (m : Move X)
    (q : List (Move X)) :
    Interior D s (p ++ m :: q) ↔ Clear D s p ∧ Interior D (walk D s p) (m :: q) := by
  induction p generalizing s with
  | nil => simp [Clear, walk]
  | cons n p ih =>
    change Interior D s (n :: (p ++ m :: q)) ↔ _
    rw [Interior, ih, Clear, walk]
    simp [and_assoc]

theorem splice_interior (hu : Uses D a r u) (hv : Uses D a r v)
    (iu : Interior D (D.port u.src) (word a u u))
    (iv : Interior D (D.port v.src) (word a v v)) :
    Interior D (D.port u.src) (word a u v) := by
  unfold word at iu iv ⊢
  rw [cut] at iu iv ⊢
  refine ⟨iu.1, ?_⟩
  have h := iv.2
  simp only [Interior, Maze.step, hu.1, hv.1] at h ⊢
  exact h

private theorem shortest (cost : A → Nat) (x : A) (xs : List A) :
    ∃ i ∈ x :: xs, ∀ j ∈ x :: xs, cost i ≤ cost j := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨i, hi, h⟩ := ih y
    rcases Nat.le_total (cost x) (cost i) with hx | hx
    · refine ⟨x, by simp, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans hx (h j hm)
    · refine ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hx
      · exact h j hm

variable {W : A → Visit V X} {users : List A} {N : V → List V} {d H k : Nat}

/-- Every target lies in one list of size at most the stated bound. -/
def Covered (W : A → Visit V X) (users : List A) (size : Nat) :=
  ∃ ys : List V, ys.length ≤ size ∧ ∀ i ∈ users, (W i).dst ∈ ys

theorem common_source (nonempty : users ≠ [])
    (admissible : ∀ i ∈ users, ∀ j ∈ users, (W i).pre.length ≤ (W j).pre.length →
      (W j).dst ∈ (W i).src :: N (W i).src) :
    ∃ i ∈ users, ∀ j ∈ users, (W j).dst ∈ (W i).src :: N (W i).src := by
  cases users with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨i, hi, h⟩ := shortest (fun j => (W j).pre.length) x xs
    exact ⟨i, hi, fun j hj => admissible i hi j hj (h j hj)⟩

private theorem cover_of_splice (degree : ∀ x, (N x).length ≤ d)
    (admissible : ∀ i ∈ users, ∀ j ∈ users, (W i).pre.length ≤ (W j).pre.length →
      (W j).dst ∈ (W i).src :: N (W i).src) :
    Covered W users (d+1) := by
  by_cases h : users = []
  · exact ⟨[], Nat.zero_le _, by simp [h]⟩
  obtain ⟨i, _, hi⟩ := common_source h admissible
  exact ⟨(W i).src :: N (W i).src, Nat.succ_le_succ (degree _), hi⟩

theorem horizon_order
    (sound : ∀ x y w, List.length w ≤ H → walk D (D.port x) w = D.port y →
      y ∈ x :: N x)
    (shared : ∀ i ∈ users, Uses D a r (W i))
    (budget : ∀ i ∈ users, (word a (W i) (W i)).length ≤ H) :
    ∀ i ∈ users, ∀ j ∈ users, (W i).pre.length ≤ (W j).pre.length →
      (W j).dst ∈ (W i).src :: N (W i).src := by
  intro i hi j hj h
  exact sound _ _ _ (Nat.le_trans (splice_length a h) (budget j hj))
    (splice (shared i hi) (shared j hj))

theorem return_rectangle
    (sound : ∀ x y w, w ≠ [] → Interior D (D.port x) w →
      walk D (D.port x) w = D.port y → y ∈ x :: N x)
    (shared : ∀ i ∈ users, Uses D a r (W i))
    (clean : ∀ i ∈ users, Interior D (D.port (W i).src) (word a (W i) (W i))) :
    ∀ i ∈ users, ∀ j ∈ users, (W j).dst ∈ (W i).src :: N (W i).src := by
  intro i hi j hj
  exact sound _ _ _ (List.append_ne_nil_of_right_ne_nil _ (by simp))
    (splice_interior (shared i hi) (shared j hj) (clean i hi) (clean j hj))
    (splice (shared i hi) (shared j hj))

theorem horizon_cover (degree : ∀ x, (N x).length ≤ d)
    (sound : ∀ x y w, List.length w ≤ H → walk D (D.port x) w = D.port y →
      y ∈ x :: N x)
    (shared : ∀ i ∈ users, Uses D a r (W i))
    (budget : ∀ i ∈ users, (word a (W i) (W i)).length ≤ H) :
    Covered W users (d+1) := by
  exact cover_of_splice degree (horizon_order sound shared budget)

theorem return_cover (degree : ∀ x, (N x).length ≤ d)
    (sound : ∀ x y w, w ≠ [] → Interior D (D.port x) w →
      walk D (D.port x) w = D.port y → y ∈ x :: N x)
    (shared : ∀ i ∈ users, Uses D a r (W i))
    (clean : ∀ i ∈ users, Interior D (D.port (W i).src) (word a (W i) (W i))) :
    Covered W users (d+1) := by
  exact cover_of_splice degree (fun i hi j hj _ => return_rectangle sound shared clean i hi j hj)

private theorem subset_size [DecidableEq A] (xs ys : List A) (uniq : xs.Nodup)
    (inc : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp uniq
    have hm := inc i (by simp)
    have hpos := List.length_pos.mpr (List.ne_nil_of_mem hm)
    have bound := ih (ys.erase i) nd (fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj))).mpr
        (inc j (List.mem_cons_of_mem i hj)))
    rw [List.length_erase_of_mem hm] at bound
    rw [List.length_cons]
    omega

theorem distinct_targets [DecidableEq V] {t : Nat} {ys : List V}
    (cover : Covered W users t) (nd : ys.Nodup)
    (hit : ∀ y ∈ ys, ∃ i ∈ users, (W i).dst = y) : ys.length ≤ t := by
  obtain ⟨zs, bound, inc⟩ := cover
  refine Nat.le_trans (subset_size ys zs nd ?_) bound
  intro y hy
  obtain ⟨i, hi, rfl⟩ := hit y hy
  exact inc i hi

/-- The incoming slots hold arc identifiers. Parallel arcs may have different IDs. -/
theorem arc_bound [DecidableEq A] {t : Nat} (cover : Covered W users t)
    (nd : users.Nodup) (incoming : V → List A) (cap : ∀ y, (incoming y).length ≤ k)
    (owned : ∀ i ∈ users, i ∈ incoming (W i).dst) : users.length ≤ t * k := by
  have h (ys : List V) : (ys.bind incoming).length ≤ ys.length * k := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.bind_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hcap := cap y
      omega
  obtain ⟨ys, bound, inc⟩ := cover
  refine Nat.le_trans (subset_size users (ys.bind incoming) nd ?_)
    (Nat.le_trans (h ys) (Nat.mul_le_mul_right k bound))
  exact fun i hi => List.mem_bind.mpr ⟨(W i).dst, inc i hi, owned i hi⟩

theorem binary [DecidableEq A] (cover : Covered W users 3)
    (nd : users.Nodup) (incoming : V → List A) (cap : ∀ y, (incoming y).length ≤ 2)
    (owned : ∀ i ∈ users, i ∈ incoming (W i).dst) : users.length ≤ 6 :=
  arc_bound cover nd incoming cap owned

/-! Stronger bounds if distinct closed successor sets intersect in at most
one vertex. This is an additional hypothesis on the encoded graph. -/

def Thin (N : V → List V) :=
  ∀ x y : V, x ≠ y → ∀ p q : V, p ∈ x :: N x → q ∈ x :: N x →
    p ∈ y :: N y → q ∈ y :: N y → p = q

private theorem equal_targets (thin : Thin N)
    (order : ∀ i ∈ users, ∀ j ∈ users, (W i).pre.length ≤ (W j).pre.length →
      (W j).dst ∈ (W i).src :: N (W i).src)
    {x : V} (reach : ∀ i ∈ users, (W i).dst ∈ x :: N x)
    {i j : A} (hi : i ∈ users) (hj : j ∈ users)
    (ni : (W i).src ≠ x) (nj : (W j).src ≠ x) : (W i).dst = (W j).dst := by
  rcases Nat.le_total (W i).pre.length (W j).pre.length with h | h
  · exact thin _ _ ni _ _ (order i hi i hi (Nat.le_refl _)) (order i hi j hj h)
      (reach i hi) (reach j hj)
  · exact thin _ _ nj _ _ (order j hj i hi h) (order j hj j hj (Nat.le_refl _))
      (reach i hi) (reach j hj)

structure Slots (W : A → Visit V X) (users : List A) (d k : Nat) where
  outgoing : V → List A
  incoming : V → List A
  outCap : ∀ x, (outgoing x).length ≤ d
  inCap : ∀ x, (incoming x).length ≤ k
  outArc : ∀ i ∈ users, i ∈ outgoing (W i).src
  inArc : ∀ i ∈ users, i ∈ incoming (W i).dst

/-- A shortest prefix source accounts for at most d users.
Every remaining user has a common destination. -/
theorem two_stars [DecidableEq A] (thin : Thin N)
    (order : ∀ i ∈ users, ∀ j ∈ users, (W i).pre.length ≤ (W j).pre.length →
      (W j).dst ∈ (W i).src :: N (W i).src)
    (nd : users.Nodup) (slots : Slots W users d k) : users.length ≤ d + k := by
  by_cases empty : users = []
  · simp [empty]
  obtain ⟨i, _, reach⟩ := common_source empty order
  by_cases same : ∀ j ∈ users, (W j).src = (W i).src
  · refine Nat.le_trans (subset_size _ (slots.outgoing (W i).src) nd ?_)
      (Nat.le_trans (slots.outCap _) (Nat.le_add_right d k))
    intro j hj
    rw [← same j hj]
    exact slots.outArc j hj
  obtain ⟨j, hj, nj⟩ : ∃ j ∈ users, (W j).src ≠ (W i).src := by
    exact Classical.byContradiction fun h => same fun j hj =>
      Classical.byContradiction fun hn => h ⟨j, hj, hn⟩
  refine Nat.le_trans (subset_size _ (slots.outgoing (W i).src ++ slots.incoming (W j).dst)
    nd ?_) ?_
  · intro m hm
    apply List.mem_append.mpr
    by_cases eq : (W m).src = (W i).src
    · left
      rw [← eq]
      exact slots.outArc m hm
    · right
      rw [← equal_targets thin order reach hm hj eq nj]
      exact slots.inArc m hm
  · rw [List.length_append]
    exact Nat.add_le_add (slots.outCap _) (slots.inCap _)

/-- With all prefix/suffix pairs admissible there is a single star. -/
theorem one_star [DecidableEq A] (thin : Thin N)
    (rect : ∀ i ∈ users, ∀ j ∈ users, (W j).dst ∈ (W i).src :: N (W i).src)
    (nd : users.Nodup) (slots : Slots W users d k) : users.length ≤ max d k := by
  cases users with
  | nil => exact Nat.zero_le _
  | cons i xs =>
    have hi : i ∈ i :: xs := by simp
    by_cases same : ∀ j ∈ i :: xs, (W j).src = (W i).src
    · refine Nat.le_trans (subset_size _ (slots.outgoing (W i).src) nd ?_)
        (Nat.le_trans (slots.outCap _) (Nat.le_max_left _ _))
      intro j hj
      rw [← same j hj]
      exact slots.outArc j hj
    obtain ⟨j, hj, nj⟩ : ∃ j ∈ i :: xs, (W j).src ≠ (W i).src := by
      exact Classical.byContradiction fun h => same fun j hj =>
        Classical.byContradiction fun hn => h ⟨j, hj, hn⟩
    refine Nat.le_trans (subset_size _ (slots.incoming (W i).dst) nd ?_)
      (Nat.le_trans (slots.inCap _) (Nat.le_max_right _ _))
    intro m hm
    rw [← thin _ _ nj _ _ (rect j hj m hm) (rect j hj i hi) (rect i hi m hm) (rect i hi i hi)]
    exact slots.inArc m hm

end TiltRuns
