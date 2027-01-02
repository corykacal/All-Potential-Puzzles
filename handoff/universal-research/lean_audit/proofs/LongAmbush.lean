/-!
Referee puzzles whose first ambiguous record is as long as possible, for every
number of states. This is the section "Sharp families for both ending rules" of
research/observation/sensors_lean.md. Append to Sensors.lean.

Sensors.lean proves that n states never need a test longer than n(n+1)/2-1 readings
when the player may stop early, and that h states before the end never need more
than h(h+1)/2 readings when every end is final. Here are machines of every size that
need exactly that many.

Two equal histories walk up to the last state. There one report hides which of two
edges was taken. From then on each pair of different states has a single common
report, which leads to the next pair in the order of a dictionary.
-/
namespace LongAmbush
open Sensors

/-- 1 + 2 + ... + k. -/
def tri : Nat → Nat
  | 0 => 0
  | k+1 => tri k + (k+1)

theorem tri_eq (k : Nat) : tri k = k*(k+1)/2 := by
  have : 2 * tri k = k*(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      show 2 * (tri k + (k+1)) = (k+1)*(k+2)
      rw [Nat.mul_add,ih,← Nat.add_mul,Nat.mul_comm]
  omega

inductive Report where
  | up (i : Nat)
  | fork
  | pair (i j : Nat)
  | last
  deriving DecidableEq

/-- The moves between states 0 to m-1, where m is at least two. A report of type pair
belongs to i below j and is used only when it has a next pair. -/
def Rule (m : Nat) (x : Nat) : Report → Nat → Prop
  | .up i, u => x = i ∧ u = i+1
  | .fork, u => x = m-1 ∧ (u = 0 ∨ u = 1)
  | .pair i j, u => i < j ∧ j < m ∧
      ((j+1 < m ∧ (x = i ∧ u = i ∨ x = j ∧ u = j+1)) ∨
        (j+1 = m ∧ i+2 < m ∧ (x = i ∧ u = i+1 ∨ x = j ∧ u = i+2)))
  | .last, _ => False

/-- Steps that are left before the last pair. Different states count down through the
dictionary, equal states must first climb and fork. -/
def ahead (m i j : Nat) : Nat := (m-1-j) + tri (m-2-i)

def far (m x y : Nat) : Nat :=
  if x < y then ahead m x y else if y < x then ahead m y x else (m-x) + ahead m 0 1

theorem far_symm (m x y : Nat) : far m x y = far m y x := by
  unfold far
  by_cases a : x < y
  · rw [if_pos a,if_neg (by omega),if_pos a]
  by_cases b : y < x
  · rw [if_neg a,if_pos b,if_pos b]
  have : x = y := by omega
  rw [this]

theorem far_lt {m x y : Nat} (h : x < y) : far m x y = ahead m x y := if_pos h

theorem far_same (m x : Nat) : far m x x = (m-x) + ahead m 0 1 := by
  rw [far,if_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _)]

/-- Going to the next column. -/
theorem ahead_column {m i j : Nat} (h : j+1 < m) : ahead m i j = ahead m i (j+1) + 1 := by
  unfold ahead
  omega

/-- Going to the next row. -/
theorem ahead_row {m i j : Nat} (h : j+1 = m) (k : i+2 < m) :
    ahead m i j = ahead m (i+1) (i+2) + 1 := by
  unfold ahead
  obtain ⟨r,hr⟩ : ∃ r, m-2-i = r+1 := ⟨m-3-i,by omega⟩
  have : m-2-(i+1) = r := by omega
  rw [hr,this]
  show _ + (tri r + (r+1)) = _
  omega

/-- No common report shortens the way by more than one. -/
theorem slow {m : Nat} (big : 2 ≤ m) {x y u v : Nat} {r : Report} (hx : x < m) (hy : y < m)
    (hu : u < m) (hv : v < m) (a : Rule m x r u) (b : Rule m y r v) :
    far m x y ≤ far m u v + 1 := by
  cases r with
  | up i =>
    obtain ⟨rfl,rfl⟩ := a
    obtain ⟨rfl,rfl⟩ := b
    rw [far_same,far_same]
    omega
  | fork =>
    obtain ⟨rfl,a⟩ := a
    obtain ⟨rfl,b⟩ := b
    have one := far_lt (m:=m) Nat.one_pos
    rw [far_same]
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · rw [far_same]; omega
    · rw [one]; omega
    · rw [far_symm,one]; omega
    rw [far_same]
    omega
  | pair i j =>
    obtain ⟨lt,jm,a⟩ := a
    obtain ⟨_,_,b⟩ := b
    rcases a with ⟨h,a⟩|⟨h,k,a⟩
    · rcases b with ⟨_,b⟩|⟨h',_,_⟩
      · have col := ahead_column (i:=i) h
        rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · omega
        · rw [far_lt lt,far_lt (by omega),col]
          exact Nat.le_refl _
        · rw [far_symm,far_symm m (_+1),far_lt lt,far_lt (by omega),col]
          exact Nat.le_refl _
        rw [far_same,far_same]
        omega
      omega
    rcases b with ⟨h',_⟩|⟨_,_,b⟩
    · omega
    have row := ahead_row h k
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [far_same,far_same]; omega
    · rw [far_lt lt,far_lt (Nat.lt_succ_self _),row]
      exact Nat.le_refl _
    · rw [far_symm,far_symm m (_+2),far_lt lt,far_lt (Nat.lt_succ_self _),row]
      exact Nat.le_refl _
    rw [far_same,far_same]
    omega
  | last => exact a.elim

theorem ahead_start {m : Nat} (big : 2 ≤ m) : m + ahead m 0 1 = m*(m+1)/2 - 1 := by
  rw [← tri_eq]
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  show (k+2) + ((k+2-1-1) + tri (k+2-2-0)) = (tri k + (k+1)) + (k+2) - 1
  have : k+2-2-0 = k := by omega
  rw [this]
  omega

/-! ## Following the instructions -/

section Follow
variable {S E : Type} {M : Machine S (Report × E)} {m k : Nat} (f : Fin m → S)
  (edge : ∀ (x u : Fin m) r, Rule m x.val r u.val → ∃ e, M.step (f x) (r,e) (f u))
include edge

/-- Two different states walk through the dictionary to its last pair. -/
theorem down (base : ∀ i j : Fin m, i.val+2 = m → j.val+1 = m → Conflict M Prod.fst (f i) (f j) k) :
    ∀ (n : Nat) (i j : Fin m), i < j → ahead m i.val j.val = n →
      Conflict M Prod.fst (f i) (f j) (n+k) := by
  intro n
  induction n with
  | zero =>
    intro i j lt e
    have := Fin.lt_def.mp lt
    have := j.isLt
    unfold ahead at e
    have zero : m-2-i.val = 0 := by
      cases h : m-2-i.val with
      | zero => rfl
      | succ r =>
        rw [h] at e
        have e : _ + (tri r + (r+1)) = 0 := e
        omega
    rw [Nat.zero_add]
    exact base i j (by omega) (by omega)
  | succ n ih =>
    intro i j lt e
    have lt : i.val < j.val := lt
    have hj := j.isLt
    rw [show n+1+k = (n+k)+1 by omega]
    by_cases col : j.val+1 < m
    · have next := ih i ⟨j.val+1,col⟩ (by show i.val < j.val+1; omega) (by
        have := ahead_column (i:=i.val) col
        show ahead m i.val (j.val+1) = n
        omega)
      obtain ⟨a,ha⟩ := edge i i (.pair i.val j.val) ⟨lt,hj,.inl ⟨col,.inl ⟨rfl,rfl⟩⟩⟩
      obtain ⟨b,hb⟩ := edge j ⟨j.val+1,col⟩ (.pair i.val j.val) ⟨lt,hj,.inl ⟨col,.inr ⟨rfl,rfl⟩⟩⟩
      exact .next ha hb rfl next
    have last : j.val+1 = m := by omega
    by_cases row : i.val+2 < m
    · have next := ih ⟨i.val+1,by omega⟩ ⟨i.val+2,row⟩ (Nat.lt_succ_self _) (by
        have := ahead_row last row
        show ahead m (i.val+1) (i.val+2) = n
        omega)
      obtain ⟨a,ha⟩ := edge i ⟨i.val+1,by omega⟩ (.pair i.val j.val)
        ⟨lt,hj,.inr ⟨last,row,.inl ⟨rfl,rfl⟩⟩⟩
      obtain ⟨b,hb⟩ := edge j ⟨i.val+2,row⟩ (.pair i.val j.val) ⟨lt,hj,.inr ⟨last,row,.inr ⟨rfl,rfl⟩⟩⟩
      exact .next ha hb rfl next
    have : m-2-i.val = 0 := by omega
    unfold ahead at e
    rw [this] at e
    have e : m-1-j.val+0 = n+1 := e
    omega

/-- Equal states climb to the top and part there. -/
theorem climb (big : 2 ≤ m)
    (base : ∀ i j : Fin m, i.val+2 = m → j.val+1 = m → Conflict M Prod.fst (f i) (f j) k) :
    ∀ (n : Nat) (i : Fin m), i.val+n+1 = m →
      Conflict M Prod.fst (f i) (f i) (n+1+ahead m 0 1+k) := by
  intro n
  induction n with
  | zero =>
    intro i e
    have next := down f edge base _ ⟨0,by omega⟩ ⟨1,by omega⟩ Nat.one_pos rfl
    obtain ⟨a,ha⟩ := edge i ⟨0,by omega⟩ .fork ⟨by omega,.inl rfl⟩
    obtain ⟨b,hb⟩ := edge i ⟨1,by omega⟩ .fork ⟨by omega,.inr rfl⟩
    rw [show 0+1+ahead m 0 1+k = (ahead m 0 1+k)+1 by omega]
    exact .next ha hb rfl next
  | succ n ih =>
    intro i e
    have next := ih ⟨i.val+1,by omega⟩ (by show i.val+1+n+1 = m; omega)
    obtain ⟨a,ha⟩ := edge i ⟨i.val+1,by omega⟩ (.up i.val) ⟨rfl,rfl⟩
    rw [show n+1+1+ahead m 0 1+k = (n+1+ahead m 0 1+k)+1 by omega]
    exact .next ha ha rfl next

end Follow

/-! ## Players may stop early -/

/-- The events are the edges, and the reader sees only the first part. State m-2
allows a losing stop and m-1 a winning stop. -/
def early (m : Nat) : Machine (Fin m) (Report × Fin m) where
  initial x := x.val = 0
  step x e u := e.2 = u ∧ Rule m x.val e.1 u.val
  terminal x := x.val+2 = m ∨ x.val+1 = m
  win x := decide (x.val+1 = m)

theorem early_distance {m : Nat} (big : 2 ≤ m) :
    Potential (early m) Prod.fst fun x y => far m x.val y.val := by
  constructor
  · intro x y tx ty ne
    have zero : ∀ a b : Fin m, a.val+2 = m → b.val+1 = m → far m a.val b.val = 0 := by
      intro a b ha hb
      rw [far_lt (by omega)]
      unfold ahead
      rw [show m-2-a.val = 0 by omega]
      show m-1-b.val+0 = 0
      omega
    have ne : decide (x.val+1 = m) ≠ decide (y.val+1 = m) := ne
    rcases tx with a|a <;> rcases ty with b|b
    · exact (ne (by rw [decide_eq_false (by omega),decide_eq_false (by omega)])).elim
    · exact zero x y a b
    · show far m x.val y.val = 0
      rw [far_symm]
      exact zero y x b a
    exact (ne (by rw [decide_eq_true a,decide_eq_true b])).elim
  rintro x y u v ⟨r,_⟩ ⟨r',_⟩ ⟨_,a⟩ ⟨_,b⟩ same
  cases (show r = r' from same)
  exact slow big x.isLt y.isLt u.isLt v.isLt a b

/-- With m states the first ambiguous record can have m(m+1)/2-1 readings. -/
theorem early_sharp {m : Nat} (big : 2 ≤ m) :
    let zero : Fin m := ⟨0,by omega⟩
    Conflict (early m) Prod.fst zero zero (m*(m+1)/2-1) ∧
      ∀ n, Conflict (early m) Prod.fst zero zero n → m*(m+1)/2-1 ≤ n := by
  intro zero
  have start := ahead_start big
  constructor
  · have := climb (M:=early m) (k:=0) id (fun x u r h => ⟨u,rfl,h⟩) big (fun i j a b =>
      .done (.inl a) (.inr b) (by
        show decide (i.val+1 = m) ≠ decide (j.val+1 = m)
        rw [decide_eq_false (by omega),decide_eq_true b]
        decide)) (m-1) zero (by show 0+(m-1)+1 = m; omega)
    rw [show m-1+1+ahead m 0 1+0 = m*(m+1)/2-1 by omega] at this
    exact this
  intro n h
  have := lower (early_distance big) h
  have this : far m 0 0 ≤ n := this
  rw [far_same] at this
  omega

/-- All shorter tests are passed although no exact scorer exists. So the last length
in Sensors.horizon is needed for every number of states from two on. -/
theorem early_last {m : Nat} (big : 2 ≤ m) : ¬ Exact (early m) Prod.fst ∧
    ∀ x y, (early m).initial x → (early m).initial y → ∀ n, n < m*(m+1)/2-1 →
      ¬ Conflict (early m) Prod.fst x y n := by
  obtain ⟨bad,least⟩ := early_sharp big
  constructor
  · exact fun h => product.mp h ⟨0,by omega⟩ ⟨0,by omega⟩ rfl rfl _ bad
  intro x y hx hy n small h
  have ex : x = ⟨0,by omega⟩ := Fin.ext hx
  have ey : y = ⟨0,by omega⟩ := Fin.ext hy
  rw [ex,ey] at h
  have := least n h
  omega

/-! ## Every end is final -/

inductive Spot (h : Nat) where
  | live (i : Fin h)
  | stop (won : Bool)

/-- The same walk, followed by one report that leads to the two ends. With a single
live state that report alone splits into both ends. -/
def Final (h : Nat) : Spot h → Report → Spot h → Prop
  | .live x, .last, .stop w => x.val+1 = h ∧ w = true ∨ (x.val+2 = h ∨ h = 1) ∧ w = false
  | .live x, r, .live u => 2 ≤ h ∧ Rule h x.val r u.val
  | _, _, _ => False

def final (h : Nat) : Machine (Spot h) (Report × Spot h) where
  initial x := ∃ i : Fin h, i.val = 0 ∧ x = .live i
  step x e u := e.2 = u ∧ Final h x e.1 u
  terminal x := ∃ w, x = .stop w
  win x := match x with
    | .stop w => w
    | .live _ => false

/-- No move leaves an end. -/
theorem final_stops (h : Nat) : ∀ x e y, (final h).step x e y → ¬ (final h).terminal x := by
  rintro _ ⟨r,_⟩ y ⟨_,a⟩ ⟨w,rfl⟩
  cases y <;> exact a

def count (h : Nat) : Spot h → Spot h → Nat
  | .live x, .live y => if h = 1 then 1 else far h x.val y.val + 1
  | .stop a, .stop b => if a = b then h*(h+1)/2 else 0
  | _, _ => 0

theorem final_distance {h : Nat} (pos : 1 ≤ h) : Potential (final h) Prod.fst (count h) := by
  constructor
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ne
    exact if_neg ne
  rintro x y u v ⟨r,_⟩ ⟨r',_⟩ ⟨_,a⟩ ⟨_,b⟩ same
  cases (show r = r' from same)
  cases x with
  | stop => cases u <;> exact a.elim
  | live x =>
    cases y with
    | stop => cases v <;> exact b.elim
    | live y =>
      show (if h = 1 then 1 else far h x.val y.val + 1) ≤ _
      cases u with
      | live u =>
        cases v with
        | live v =>
          have a : 2 ≤ h ∧ Rule h x.val r u.val := by cases r <;> exact a
          have b : 2 ≤ h ∧ Rule h y.val r v.val := by cases r <;> exact b
          show _ ≤ (if h = 1 then 1 else far h u.val v.val + 1) + 1
          rw [if_neg (by omega),if_neg (by omega)]
          exact Nat.succ_le_succ (slow a.1 x.isLt y.isLt u.isLt v.isLt a.2 b.2)
        | stop w =>
          cases r <;> try exact b.elim
          exact a.2.elim
      | stop w =>
        cases r <;> try exact a.elim
        cases v with
        | live v => exact b.2.elim
        | stop w' =>
          show _ ≤ (if w = w' then h*(h+1)/2 else 0) + 1
          by_cases one : h = 1
          · rw [if_pos one]
            exact Nat.le_add_left _ _
          have left : x.val+1 = h ∧ w = true ∨ (x.val+2 = h ∨ h = 1) ∧ w = false := a
          have right : y.val+1 = h ∧ w' = true ∨ (y.val+2 = h ∨ h = 1) ∧ w' = false := b
          clear a b
          have start := ahead_start (show 2 ≤ h by omega)
          have zero : ∀ i j : Fin h, i.val+2 = h → j.val+1 = h → far h i.val j.val = 0 := by
            intro i j hi hj
            rw [far_lt (by omega)]
            unfold ahead
            rw [show h-2-i.val = 0 by omega]
            show h-1-j.val+0 = 0
            omega
          rw [if_neg one]
          rcases left with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases right with ⟨b,rfl⟩|⟨b,rfl⟩
          · rw [if_pos rfl,show x.val = y.val by omega,far_same]
            omega
          · rw [far_symm,zero y x (by omega) a]
            exact Nat.le_add_left _ _
          · rw [zero x y (by omega) b]
            exact Nat.le_add_left _ _
          rw [if_pos rfl,show x.val = y.val by omega,far_same]
          omega

/-- With h live states and final ends the first ambiguous record can have h(h+1)/2
readings. -/
theorem final_sharp {h : Nat} (pos : 1 ≤ h) :
    let zero : Spot h := .live ⟨0,pos⟩
    Conflict (final h) Prod.fst zero zero (h*(h+1)/2) ∧
      ∀ n, Conflict (final h) Prod.fst zero zero n → h*(h+1)/2 ≤ n := by
  intro zero
  have ends : ∀ i j : Fin h, (i.val+2 = h ∨ h = 1) → j.val+1 = h →
      Conflict (final h) Prod.fst (.live i) (.live j) 1 := by
    intro i j a b
    have lose : Final h (.live i) .last (.stop false) := Or.inr ⟨a,rfl⟩
    have win : Final h (.live j) .last (.stop true) := Or.inl ⟨b,rfl⟩
    exact .next (e := (.last,.stop false)) (f := (.last,.stop true)) ⟨rfl,lose⟩ ⟨rfl,win⟩ rfl
      (.done ⟨_,rfl⟩ ⟨_,rfl⟩ fun e => Bool.noConfusion e)
  by_cases one : h = 1
  · subst one
    exact ⟨ends _ _ (.inr rfl) rfl,fun n c => lower (final_distance pos) c⟩
  have big : 2 ≤ h := by omega
  have start := ahead_start big
  constructor
  · have := climb (M:=final h) (k:=1) Spot.live (fun x u r a => ⟨.live u,rfl,by
      cases r <;> exact ⟨big,a⟩⟩) big (fun i j a b => ends i j (.inl a) b) (h-1) ⟨0,pos⟩
      (by show 0+(h-1)+1 = h; omega)
    rw [show h-1+1+ahead h 0 1+1 = h*(h+1)/2 by omega] at this
    exact this
  intro n c
  have := lower (final_distance pos) c
  have this : (if h = 1 then 1 else far h 0 0 + 1) ≤ n := this
  rw [if_neg one,far_same] at this
  omega

/-- All shorter tests are passed although no exact scorer exists. So the last length
in Sensors.firstHit is needed for every positive number of live states. -/
theorem final_last {h : Nat} (pos : 1 ≤ h) : ¬ Exact (final h) Prod.fst ∧
    ∀ x y, (final h).initial x → (final h).initial y → ∀ n, n < h*(h+1)/2 →
      ¬ Conflict (final h) Prod.fst x y n := by
  obtain ⟨bad,least⟩ := final_sharp pos
  constructor
  · exact fun e => product.mp e _ _ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩ _ bad
  rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ n small c
  have ei : i = ⟨0,pos⟩ := Fin.ext hi
  have ej : j = ⟨0,pos⟩ := Fin.ext hj
  rw [ei,ej] at c
  have := least n c
  omega

end LongAmbush
