/-!
Prepend SectionLinks.lean. Deterministic travel on finite waypoint words.

A call p h x is the pose chosen at x after history h. Both history and
route words list the newest reading first. A rule sees no future. Charge
e x y u v for a move x to y with poses u and v. For the metric application
this is hidden displacement minus C times visible distance. The theorem
allows any symmetric charge. No triangle inequality is required.

We allow a fixed finite additive budget. Even solvability of each finite
suite by its own deterministic repeatable rule implies a single pointwise
rule with zero budget, under the compactness and openness hypotheses below.
-/
namespace SpineTravel
open SectionLinks Classical

variable {X Y R : Type}

abbrev Policy (X Y : Type) := List X → X → Y
abbrev Charge (X Y R : Type) := X → X → Y → Y → R

def Legal (V : X → Y → Prop) (p : Policy X Y) := ∀ h x, V x (p h x)

def Repeat (p : Policy X Y) :=
  ∀ (h : List X) (x : X) (middle : List X), p (middle ++ x :: h) x = p h x

def fixed (f : X → Y) : Policy X Y := fun _ => f
abbrev Choice (V : X → Y → Prop) := {f : X → Y // ∀ x, V x (f x)}
def Symm (e : Charge X Y R) := ∀ x y u v, e y x v u = e x y u v

variable {p : Policy X Y} {V : X → Y → Prop} {f : X → Y} {e : Charge X Y R}
  {h : List X} {x y : X}

theorem split_mem (hx : x ∈ h) : ∃ a b, h = a ++ x :: b := by
  induction h with
  | nil => cases hx
  | cons z h ih =>
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨[],h,rfl⟩
    obtain ⟨a,b,rfl⟩ := ih m
    exact ⟨z::a,b,rfl⟩

theorem frozen (rep : Repeat p) (hx : x ∈ h) (more : List X) :
    p (more ++ h) x = p h x := by
  obtain ⟨a,b,rfl⟩ := split_mem hx
  rw [← List.append_assoc,rep b x (more ++ a),rep b x a]

def Agrees (p : Policy X Y) (h : List X) (f : X → Y) :=
  ∀ a x b, h = a ++ x :: b → p b x = f x

theorem replay (rep : Repeat p) (h : List X) : Agrees p h (p h) := by
  intro a x b eq
  rw [eq,rep b x a]

theorem extend (agree : Agrees p h f) (next : p h x = f x) :
    Agrees p (x :: h) f := by
  intro a y b eq
  cases a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact next
  | cons z a =>
    exact agree a y b (List.cons.inj eq).2

theorem revisits (rep : Repeat p) {more : List X} (sub : ∀ z ∈ more, z ∈ h) :
    Agrees p (more ++ h) (p h) := by
  induction more with
  | nil => exact replay rep h
  | cons a more ih =>
    apply extend (ih (fun z hz => sub z (List.mem_cons_of_mem _ hz)))
    exact frozen rep (sub a (by simp)) more

variable [OfNat R 0] [Add R] [LE R]

def score (e : Charge X Y R) (p : Policy X Y) : List X → R
  | [] => 0
  | [_] => 0
  | y :: x :: h => score e p (x :: h) + e x y (p h x) (p (x :: h) y)

omit [LE R] in
theorem score_fixed (agree : Agrees p h f) :
    score e p h = score e (fixed f) h := by
  induction h with
  | nil => rfl
  | cons y t ih =>
    cases t with
    | nil => rfl
    | cons x h =>
      have tail : Agrees p (x :: h) f :=
        fun a z b eq => agree (y :: a) z b (congrArg (List.cons y) eq)
      rw [score,score,ih tail,tail [] x h rfl,agree [] y (x :: h) rfl]
      rfl

def Good (e : Charge X Y R) (f : X → Y) := ∀ x y, e x y (f x) (f y) ≤ 0

def Fits (e : Charge X Y R) (h : List X) (f : X → Y) :=
  ∀ x ∈ h, ∀ y ∈ h, e x y (f x) (f y) ≤ 0

/-- Cost after n additional out-and-back traversals, all at charge s
    per crossing, beginning with the actual accumulated score a. -/
def accrue (a s : R) : Nat → R
  | 0 => a
  | n+1 => accrue a s n + s + s

def Growth (R : Type) [OfNat R 0] [Add R] [LE R] :=
  ∀ a s b : R, ¬ s ≤ 0 → ∃ n, ¬ accrue a s n ≤ b

structure CostLaws (R : Type) [OfNat R 0] [Add R] [LE R] : Prop where
  base : (0 : R) ≤ 0
  step : ∀ {a s : R}, a ≤ 0 → s ≤ 0 → a + s ≤ 0
  pump : Growth R

theorem int_growth (a s : Int) (bad : ¬ s ≤ 0) (n : Nat) :
    a + 2 * n ≤ accrue a s n := by
  induction n with
  | zero => rw [accrue]; omega
  | succ n ih => rw [accrue]; omega

theorem int_attack (a s b : Int) (bad : ¬ s ≤ 0) :
    ¬ accrue a s ((b-a).toNat / 2 + 1) ≤ b := by
  have bound := Int.self_le_toNat (b-a)
  have h := int_growth a s bad ((b-a).toNat / 2 + 1)
  omega

theorem int_laws : CostLaws Int :=
  ⟨by omega,by intros; omega,fun a s b bad => ⟨_,int_attack a s b bad⟩⟩

theorem fixed_bound (laws : CostLaws R) (good : Good e f) (w : List X) :
    score e (fixed f) w ≤ 0 := by
  induction w with
  | nil => exact laws.base
  | cons y t ih =>
    cases t with
    | nil => exact laws.base
    | cons x h => exact laws.step ih (good x y)

def echo (x y : X) : Nat → List X
  | 0 => [x]
  | n+1 => x :: y :: echo x y n

theorem echo_head (x y : X) (n : Nat) : ∃ l, echo x y n = x :: l := by
  cases n with
  | zero => exact ⟨[],rfl⟩
  | succ n => exact ⟨y :: echo x y n,rfl⟩

theorem echo_length (x y : X) (n : Nat) : (echo x y n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [echo,List.length_cons,ih]; omega

theorem echo_old (hx : x ∈ h) (hy : y ∈ h) (n : Nat) :
    ∀ z ∈ echo x y n, z ∈ h := by
  induction n with
  | zero => simpa [echo] using hx
  | succ n ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact hx
    rcases List.mem_cons.mp h' with rfl|h'
    · exact hy
    exact ih z h'

omit [LE R] in
theorem echo_score (sym : Symm e) (f : X → Y) (h : List X) (x y : X) (n : Nat) :
    score e (fixed f) (echo x y n ++ h) =
    accrue (score e (fixed f) (x :: h)) (e x y (f x) (f y)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,eq⟩ := echo_head x y n
    rw [eq,List.cons_append] at ih
    rw [echo,eq,List.cons_append,List.cons_append,List.cons_append,score,score,ih,accrue]
    simp only [fixed,sym x y (f x) (f y)]

theorem oscillate (growth : Growth R) (sym : Symm e)
    (h : List X) (bad : ¬ e x y (f x) (f y) ≤ 0) (b : R) :
    ∃ n, ¬ score e (fixed f) (echo x y n ++ h) ≤ b := by
  obtain ⟨n,over⟩ := growth (score e (fixed f) (x :: h)) _ b bad
  exact ⟨n,by rw [echo_score sym]; exact over⟩

/-- A specific prefix fixes every pair of old poses. A violation
    produces a continuation of the very same game. -/
theorem prefix_attack (growth : Growth R) (sym : Symm e) (rep : Repeat p)
    (hx : x ∈ h) (hy : y ∈ h) (bad : ¬ e x y (p h x) (p h y) ≤ 0) (b : R) :
    ∃ n, ¬ score e p (echo x y n ++ h) ≤ b := by
  obtain ⟨n,over⟩ := oscillate growth sym h bad b
  exact ⟨n,by rw [score_fixed (revisits rep (echo_old hx hy n))]; exact over⟩

theorem prefix_fits (growth : Growth R) (sym : Symm e) (rep : Repeat p)
    {b : R} (bound : ∀ w, score e p w ≤ b) (h : List X) : Fits e h (p h) := by
  intro x hx y hy
  apply byContradiction
  intro bad
  obtain ⟨n,over⟩ := prefix_attack growth sym rep hx hy bad b
  exact over (bound _)

def Section (V : X → Y → Prop) (e : Charge X Y R) :=
  ∃ u : Choice V, Good e u.val

def Uniform (V : X → Y → Prop) (e : Charge X Y R) (b : R) :=
  ∃ p, Legal V p ∧ Repeat p ∧ ∀ w, score e p w ≤ b

theorem memoryless (laws : CostLaws R) (sec : Section V e) :
    Uniform V e 0 := by
  obtain ⟨u,g⟩ := sec
  exact ⟨fixed u.val,fun _ => u.property,fun _ _ _ => rfl,fixed_bound laws g⟩

theorem finite_iff (laws : CostLaws R) (sym : Symm e)
    (all : ∀ x, x ∈ h) :
    (∃ b, Uniform V e b) ↔ Section V e := by
  constructor
  · rintro ⟨b,p,hp,rep,bound⟩
    have ok := prefix_fits laws.pump sym rep bound h
    exact ⟨⟨p h,hp h⟩,fun x y => ok x (all x) y (all y)⟩
  · exact fun s => ⟨0,memoryless laws s⟩

/-! For an infinite base the topological input is compactness of the
    product of legal fibers and openness of strict pair violations.
    Compactness of a product is not proved here. -/

variable {T : Top (Choice V)}

def PairOpen (T : Top (Choice V)) (e : Charge X Y R) :=
  ∀ x y, T.IsOpen (fun u => ¬ e x y (u.val x) (u.val y) ≤ 0)

omit [Add R] in
theorem finite_obstruction (compact : Compact T) (op : PairOpen T e)
    (no : ¬ Section V e) :
    ∃ h : List X, ∀ u : Choice V, ∃ x ∈ h, ∃ y ∈ h, ¬ e x y (u.val x) (u.val y) ≤ 0 := by
  have witness (u : Choice V) : ∃ q : X × X, ¬ e q.1 q.2 (u.val q.1) (u.val q.2) ≤ 0 := by
    apply byContradiction
    intro none
    apply no
    refine ⟨u,fun x y => byContradiction ?_⟩
    exact fun bad => none ⟨(x,y),bad⟩
  let q (u : Choice V) := choose (witness u)
  let Q (u v : Choice V) := ¬ e (q u).1 (q u).2 (v.val (q u).1) (v.val (q u).2) ≤ 0
  obtain ⟨us,cover⟩ := compact Q (fun u => ⟨op _ _,choose_spec (witness u)⟩)
  refine ⟨us.map (fun u => (q u).1) ++ us.map (fun u => (q u).2),?_⟩
  intro v
  obtain ⟨u,hu,bad⟩ := cover v
  exact ⟨(q u).1,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u,hu,rfl⟩)),
    (q u).2,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u,hu,rfl⟩)),bad⟩

theorem compact_iff (laws : CostLaws R) (sym : Symm e)
    (compact : Compact T) (op : PairOpen T e) :
    (∃ b, Uniform V e b) ↔ Section V e := by
  constructor
  · rintro ⟨b,p,hp,rep,bound⟩
    apply byContradiction
    intro no
    obtain ⟨h,hit⟩ := finite_obstruction compact op no
    obtain ⟨x,hx,y,hy,bad⟩ := hit ⟨p h,hp h⟩
    exact bad (prefix_fits laws.pump sym rep bound h x hx y hy)
  · exact fun s => ⟨0,memoryless laws s⟩

/-! A finite menu chosen before seeing the rule. At a fixed budget b
    each branch is an oscillation between two readings in a common
    prefix. The offending branch may depend on the poses in that prefix.
    Openness is needed for finite sums at this budget as well. -/

def WordOpen (T : Top (Choice V)) (e : Charge X Y R) (b : R) :=
  ∀ w, T.IsOpen (fun u => ¬ score e (fixed u.val) w ≤ b)

def Branch (h w : List X) :=
  ∃ x ∈ h, ∃ y ∈ h, ∃ n, w = echo x y n ++ h

theorem obstruction_menu (growth : Growth R) (sym : Symm e)
    (compact : Compact T) (op : PairOpen T e) {b : R} (words : WordOpen T e b)
    (no : ¬ Section V e) :
    ∃ h : List X, ∃ menu : List (List X), (∀ w ∈ menu, Branch h w) ∧
      ∀ u : Choice V, ∃ w ∈ menu, ¬ score e (fixed u.val) w ≤ b := by
  obtain ⟨h,hit⟩ := finite_obstruction compact op no
  have witness (u : Choice V) : ∃ w, Branch h w ∧ ¬ score e (fixed u.val) w ≤ b := by
    obtain ⟨x,hx,y,hy,bad⟩ := hit u
    obtain ⟨n,over⟩ := oscillate growth sym h bad b
    exact ⟨_,⟨x,hx,y,hy,n,rfl⟩,over⟩
  let route (u : Choice V) := choose (witness u)
  let Q (u v : Choice V) := ¬ score e (fixed v.val) (route u) ≤ b
  obtain ⟨us,cover⟩ := compact Q (fun u => ⟨words _,(choose_spec (witness u)).2⟩)
  refine ⟨h,us.map route,?_,?_⟩
  · intro w mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact (choose_spec (witness u)).1
  · intro v
    obtain ⟨u,mem,over⟩ := cover v
    exact ⟨route u,List.mem_map.mpr ⟨u,mem,rfl⟩,over⟩

omit [OfNat R 0] [Add R] [LE R] in
theorem common_pose {more : List X} {g : X → Y}
    (a : Agrees p h f) (b : Agrees p (more ++ h) g) (hx : x ∈ h) :
    f x = g x := by
  obtain ⟨l,r,rfl⟩ := split_mem hx
  exact (a l x r rfl).symm.trans (b (more ++ l) x r (List.append_assoc _ _ _).symm)

omit [OfNat R 0] [Add R] [LE R] in
theorem branch_replay {w : List X} {g : X → Y}
    (a : Agrees p h f) (b : Agrees p w g) (branch : Branch h w) :
    Agrees p w f := by
  obtain ⟨x,hx,y,hy,n,rfl⟩ := branch
  intro l z r eq
  have mem : z ∈ echo x y n ++ h := by rw [eq]; simp
  have old : z ∈ h := (List.mem_append.mp mem).elim (echo_old hx hy n z) id
  exact (b _ _ _ eq).trans (common_pose a b old).symm

/-- Different routes may use different assignments. The only cross-route
    condition is the use of the same p on identical prefixes within this
    particular suite. No conditions on p are imposed outside the suite. -/
def Pass (V : X → Y → Prop) (e : Charge X Y R) (b : R) (p : Policy X Y)
    (suite : List (List X)) :=
  ∀ w ∈ suite, (∃ u : Choice V, Agrees p w u.val) ∧ score e p w ≤ b

theorem finite_test (growth : Growth R) (sym : Symm e)
    (compact : Compact T) (op : PairOpen T e) {b : R} (words : WordOpen T e b)
    (no : ¬ Section V e) :
    ∃ h : List X, ∃ menu : List (List X), (∀ w ∈ menu, Branch h w) ∧
      ∀ p, ¬ Pass V e b p (h :: menu) := by
  obtain ⟨h,menu,branches,hit⟩ := obstruction_menu growth sym compact op words no
  refine ⟨h,menu,branches,?_⟩
  intro p pass
  obtain ⟨u,a⟩ := (pass h (by simp)).1
  obtain ⟨w,mem,over⟩ := hit u
  obtain ⟨⟨v,c⟩,bound⟩ := pass w (List.mem_cons_of_mem _ mem)
  rw [score_fixed (branch_replay a c (branches w mem))] at bound
  exact over bound

theorem suite_iff (laws : CostLaws R) (sym : Symm e)
    (compact : Compact T) (op : PairOpen T e) {b : R} (words : WordOpen T e b)
    (slack : ∀ a : R, a ≤ 0 → a ≤ b) :
    (∀ suite, ∃ p, Pass V e b p suite) ↔ Section V e := by
  constructor
  · intro pass
    apply byContradiction
    intro no
    obtain ⟨h,menu,_,fails⟩ := finite_test laws.pump sym compact op words no
    obtain ⟨p,hp⟩ := pass (h :: menu)
    exact fails p hp
  · rintro ⟨u,good⟩ _
    exact ⟨fixed u.val,fun w _ =>
      ⟨⟨u,fun _ _ _ _ => rfl⟩,slack _ (fixed_bound laws good w)⟩⟩

/-! For integer charges the menu is explicit. If a bad pair costs at
    least one and no legal edge saves more than d, then after visiting
    h and returning to x there is at most b + d * length h to recover.
    Use the same number of round trips for every pair in h. -/

def trips (b d : Int) (k : Nat) := (b + d*k).toNat / 2 + 1

def tests (h : List X) (n : Nat) : List (List X) :=
  h.bind (fun x => h.map (fun y => echo x y n ++ h))

omit [OfNat R 0] [Add R] [LE R] in
theorem test_count (h : List X) (n : Nat) :
    (tests h n).length = h.length * h.length := by
  have aux (l : List X) :
      (l.bind (fun x => h.map (fun y => echo x y n ++ h))).length =
        l.length * h.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.bind_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul]
      omega
  exact aux h

omit [OfNat R 0] [Add R] [LE R] in
theorem test_size (h : List X) (n : Nat) :
    ∀ w ∈ tests h n, w.length = h.length + 2*n + 1 := by
  intro w mem
  obtain ⟨x,_,hy⟩ := List.mem_bind.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  rw [List.length_append,echo_length]
  omega

omit [OfNat R 0] [Add R] [LE R] in
theorem prefix_floor {cost : Charge X Y Int} {d : Int}
    (lower : ∀ x y u v, V x u → V y v → -d ≤ cost x y u v)
    (u : Choice V) (h : List X) (x : X) :
    -(d * h.length) ≤ score cost (fixed u.val) (x :: h) := by
  induction h generalizing x with
  | nil => simp [score]
  | cons y h ih =>
    rw [score,List.length_cons,Int.ofNat_succ,Int.mul_add,Int.mul_one]
    have a := ih y
    have c := lower y x _ _ (u.property y) (u.property x)
    simp only [fixed] at *
    omega

omit [OfNat R 0] [Add R] [LE R] in
theorem explicit_failure {cost : Charge X Y Int} {d : Int} (b : Int)
    (sym : Symm cost) (lower : ∀ x y u v, V x u → V y v → -d ≤ cost x y u v)
    (hit : ∀ u : Choice V, ∃ x ∈ h, ∃ y ∈ h, ¬ cost x y (u.val x) (u.val y) ≤ 0) :
    ∀ p, ¬ Pass V cost b p (h :: tests h (trips b d h.length)) := by
  intro p pass
  obtain ⟨u,a⟩ := (pass h (by simp)).1
  obtain ⟨x,hx,y,hy,bad⟩ := hit u
  let n := trips b d h.length
  have mem : echo x y n ++ h ∈ tests h n :=
    List.mem_bind.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  obtain ⟨⟨v,c⟩,bound⟩ := pass _ (List.mem_cons_of_mem _ mem)
  have branch : Branch h (echo x y n ++ h) := ⟨x,hx,y,hy,n,rfl⟩
  rw [score_fixed (branch_replay a c branch),echo_score sym] at bound
  have start := prefix_floor lower u h x
  have grow := int_growth (score cost (fixed u.val) (x :: h)) _ bad n
  have le := Int.self_le_toNat (b + d*h.length)
  simp only [n,trips] at grow bound
  omega

/-! Symmetry matters. A directed toll lets a player bank credit on
    the outward move and spend it on returning. A consistent starting
    mode works on every word, but no single assignment works everywhere. -/

def directed (x y u v : Bool) : Int :=
  if u != v then 1 else if x == y then 0 else if x == u then -1 else 1

def startMode : Policy Bool Bool
  | [], x => x
  | y :: h, _ => startMode h y

theorem start_fixed (h : List Bool) (x : Bool) (mid : List Bool) (z : Bool) :
    startMode (mid ++ x :: h) z = startMode h x := by
  induction mid generalizing z with
  | nil => rfl
  | cons y _ ih => exact ih y

theorem directed_score (h : List Bool) (x : Bool) :
    score directed startMode (x :: h) =
      if x == startMode h x then 0 else -1 := by
  induction h generalizing x with
  | nil => cases x <;> rfl
  | cons y h ih =>
    rw [score,ih,startMode]
    cases x <;> cases y <;> generalize startMode h _ = m <;> cases m <;> decide

theorem asymmetry_gap :
    Uniform (fun _ _ => True) directed 0 ∧
      ¬ Section (fun _ _ => True) directed := by
  constructor
  · refine ⟨startMode,fun _ _ => True.intro,fun h x m => start_fixed h x m x,?_⟩
    intro w
    cases w with
    | nil => decide
    | cons x h => rw [directed_score]; split <;> decide
  · rintro ⟨u,g⟩
    have a := g true false
    have b := g false true
    cases hu : u.val true <;> cases hv : u.val false <;>
      simp [hu,hv,directed] at a b
/-! A replacement criterion when charges are directed. On a finite
    base and with integer charges, allowing some finite credit is
    equivalent to one assignment and a vertex potential satisfying all
    directed difference inequalities. The credit may change. -/

def Potential (V : X → Y → Prop) (cost : Charge X Y Int) :=
  ∃ u : Choice V, ∃ φ : X → Int, ∀ x y,
    cost x y (u.val x) (u.val y) ≤ φ y - φ x

theorem integer_peak {A : Type} (g : A → Int) (b : Int) (bound : ∀ t, g t ≤ b) (a : A) :
    ∃ m, ∀ t, g t ≤ g m := by
  have near (n : Nat) : ∀ u, b - g u ≤ n → ∃ m, ∀ t, g t ≤ g m := by
    induction n with
    | zero =>
      intro u tight
      exact ⟨u,fun t => by have le := bound t; omega⟩
    | succ n ih =>
      intro u tight
      by_cases done : ∀ t, g t ≤ g u
      · exact ⟨u,done⟩
      obtain ⟨v,hv⟩ := Classical.not_forall.mp done
      exact ih v (by omega)
  exact near _ a (Int.self_le_toNat _)

theorem extract_potential {cost : Charge X Y Int} {b : Int}
    (all : ∀ x, x ∈ h) (play : Uniform V cost b) : Potential V cost := by
  obtain ⟨p,legal,rep,bound⟩ := play
  let val (x : X) (l : List X) := score cost p (x :: (l ++ h))
  have peak (x : X) := integer_peak (val x) b (fun _ => bound _) []
  let best (x : X) := choose (peak x)
  let φ (x : X) := val x (best x)
  refine ⟨⟨p h,legal h⟩,φ,?_⟩
  intro x y
  have step : score cost p (y :: x :: (best x ++ h)) ≤ φ y :=
    choose_spec (peak y) (x :: best x)
  have same : p (x :: (best x ++ h)) y = p h y := frozen rep (all y) (x :: best x)
  rw [score,same,frozen rep (all x)] at step
  change φ x + cost x y (p h x) (p h y) ≤ φ y at step
  change cost x y (p h x) (p h y) ≤ φ y - φ x
  omega

theorem finite_range (φ : X → Int) (h : List X) :
    ∃ B : Int, 0 ≤ B ∧ ∀ x ∈ h, -B ≤ φ x ∧ φ x ≤ B := by
  induction h with
  | nil => exact ⟨0,by omega,by simp⟩
  | cons x h ih =>
    obtain ⟨B,hB,range⟩ := ih
    refine ⟨B + (φ x).natAbs,by omega,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · omega
    · have h := range y mem
      omega

theorem potential_score {cost : Charge X Y Int} {φ : X → Int} {B : Int}
    (lower : ∀ x, -B ≤ φ x)
    (step : ∀ x y, cost x y (f x) (f y) ≤ φ y - φ x) (h : List X) (x : X) :
    score cost (fixed f) (x :: h) ≤ φ x + B := by
  induction h generalizing x with
  | nil => rw [score]; have hx := lower x; omega
  | cons y h ih =>
    rw [score]
    have edge := step y x
    have prev := ih y
    simp only [fixed] at *
    omega

theorem directed_iff {cost : Charge X Y Int} (all : ∀ x, x ∈ h) :
    (∃ b, Uniform V cost b) ↔ Potential V cost := by
  constructor
  · rintro ⟨_,play⟩
    exact extract_potential all play
  · rintro ⟨u,φ,step⟩
    obtain ⟨B,hB,range⟩ := finite_range φ h
    refine ⟨B+B,fixed u.val,fun _ => u.property,fun _ _ _ => rfl,?_⟩
    intro w
    cases w with
    | nil => rw [score]; omega
    | cons x l =>
      have cap := (range x (all x)).2
      have bound := potential_score (fun z => (range z (all z)).1) step l x
      omega

end SpineTravel
