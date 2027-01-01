/-!
Three group-valued passes cannot distinguish a fourth repetition after
three consecutive equal outputs along any arithmetic progression. The constants may be arbitrary. No
finiteness assumption on the group or commutativity hypothesis is used.
-/
namespace ThreePass

class Group (G : Type) extends Mul G, OfNat G 1 where
  inv : G → G
  assoc : ∀ x y z : G, x*y*z = x*(y*z)
  left : ∀ x : G, 1*x = x
  right : ∀ x : G, x*1 = x
  linv : ∀ x : G, inv x * x = 1
  rinv : ∀ x : G, x * inv x = 1

open Group
variable {G : Type} [Group G]

theorem cancel_right {x y z : G} (eq : x*z = y*z) : x = y := by
  simpa only [assoc,rinv,right] using congrArg (fun u => u * inv z) eq

theorem cancel_left {x y z : G} (eq : z*x = z*y) : x = y := by
  simpa only [← assoc,linv,left] using congrArg (fun u => inv z * u) eq

def power (x : G) : Nat → G
  | 0 => 1
  | n+1 => power x n * x

theorem power_add (x : G) (n m : Nat) : power x (n+m) = power x n * power x m := by
  induction m with
  | zero => simp [power,right]
  | succ m ih => rw [Nat.add_succ,power,ih,assoc,power]

theorem power_mul (x : G) (n m : Nat) : power x (n*m) = power (power x n) m := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.mul_succ,power_add,ih,power]

theorem commute_power {x y : G} (eq : x*y = y*x) (n : Nat) :
    power x n * y = y * power x n := by
  induction n with
  | zero => simp [power,left,right]
  | succ n ih => rw [power,assoc,eq,← assoc,ih,assoc]

theorem commute {g h k : G} (one : g*h*k = 1) (two : g*g*(h*h)*(k*k) = 1) :
    g*h = h*g := by
  have alt : g*h*(g*h)*(k*k) = 1 := by
    rw [← assoc _ k k,assoc _ (g*h) k,one,right,one]
  have eq := cancel_right (two.trans alt.symm)
  rw [← assoc,← assoc (g*h) g h] at eq
  have inner := cancel_right eq
  rw [assoc,assoc g h g] at inner
  exact cancel_left inner

theorem propagate {g h k : G} (one : g*h*k = 1) (two : g*g*(h*h)*(k*k) = 1)
    (n : Nat) : power g n * power h n * power k n = 1 := by
  have gh := commute one two
  induction n with
  | zero => simp [power,left]
  | succ n ih =>
    have eq : power k (n+1) = k * power k n := commute_power (x := k) (y := k) rfl n
    rw [eq,power,power,← assoc _ _ h,assoc _ g,← commute_power gh.symm,
        ← assoc (power g n) (power h n) g,assoc _ g h,← assoc _ k _,assoc _ (g*h) k,one,right,ih]

def conjugate (c x : G) := c*x*inv c

theorem move (c x : G) (n : Nat) :
    c * power x n = power (conjugate c x) n * c := by
  induction n with
  | zero => simp [power,left,right]
  | succ n ih =>
    rw [power,← assoc,ih,assoc,power,assoc _ (conjugate c x) c]
    simp only [conjugate,assoc,linv,right]

structure Test (G : Type) where
  c₀ : G
  a : G
  c₁ : G
  b : G
  c₂ : G
  d : G
  c₃ : G

namespace Test

variable (T : Test G)

def eval (n : Nat) :=
  T.c₀ * power T.a n * T.c₁ * power T.b n * T.c₂ * power T.d n * T.c₃

theorem normalize (n : Nat) :
    T.eval n = power (conjugate T.c₀ T.a) n *
      power (conjugate (T.c₀*T.c₁) T.b) n *
      power (conjugate (T.c₀*T.c₁*T.c₂) T.d) n * T.eval 0 := by
  have base : T.eval 0 = T.c₀*T.c₁*T.c₂*T.c₃ := by simp [eval,power,right]
  rw [base,eval,move T.c₀,assoc _ T.c₀ T.c₁,assoc _ _ (power T.b n),
      move (T.c₀*T.c₁),← assoc _ _ (T.c₀*T.c₁),assoc _ _ T.c₂,
      assoc _ _ (power T.d n),move (T.c₀*T.c₁*T.c₂)]
  simp only [assoc]

/-- Three consecutive equal readings freeze all following readings. -/
theorem constant {z : G} (zero : T.eval 0 = z) (one : T.eval 1 = z)
    (two : T.eval 2 = z) (n : Nat) : T.eval n = z := by
  let g := conjugate T.c₀ T.a
  let h := conjugate (T.c₀*T.c₁) T.b
  let k := conjugate (T.c₀*T.c₁*T.c₂) T.d
  have strip (m : Nat) (eq : T.eval m = z) :
      power g m * power h m * power k m = 1 := by
    apply cancel_right (z := T.eval 0)
    rw [left]
    exact (T.normalize m).symm.trans (eq.trans zero.symm)
  have first := strip 1 one
  have second := strip 2 two
  simp only [power,left] at first second
  have eq : T.eval n = power g n * power h n * power k n * T.eval 0 := T.normalize n
  rw [eq,propagate first second,left,zero]

def sample (p r : Nat) : Test G :=
  ⟨T.c₀ * power T.a p, power T.a r, T.c₁ * power T.b p, power T.b r,
    T.c₂ * power T.d p, power T.d r, T.c₃⟩

theorem sample_eval (p r n : Nat) : (T.sample p r).eval n = T.eval (p + r*n) := by
  simp only [eval,sample,power_add,power_mul,assoc]

theorem progression {z : G} {p r : Nat}
    (zero : T.eval p = z) (one : T.eval (p+r) = z) (two : T.eval (p+r+r) = z)
    (n : Nat) : T.eval (p + r*n) = z := by
  rw [← T.sample_eval]
  apply (T.sample p r).constant
  · simpa only [sample_eval,Nat.mul_zero,Nat.add_zero] using zero
  · simpa only [sample_eval,Nat.mul_one] using one
  rw [sample_eval,show p + r*2 = p+r+r by omega]
  exact two

theorem first_gap {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : ¬ P 3) (z : G) :
    ¬ ∀ n, T.eval n = z ↔ P n := by
  intro exactness
  exact d ((exactness 3).mp (T.constant ((exactness 0).mpr a)
    ((exactness 1).mpr b) ((exactness 2).mpr c) 3))

theorem finite_cut : ¬ ∀ n, T.eval n = 1 ↔ n ≤ 2 :=
  T.first_gap (P := fun n => n ≤ 2) (by decide) (by decide) (by decide) (by decide) 1

theorem periodic_cut : ¬ ∀ n, T.eval n = 1 ↔ n % 4 ≤ 2 :=
  T.first_gap (P := fun n => n % 4 ≤ 2) (by decide) (by decide) (by decide) (by decide) 1

end Test

variable {A : Type}

def copies (v : List A) : Nat → List A
  | 0 => []
  | n+1 => copies v n ++ v

/-- A fixed pass is a homomorphism or an antihomomorphism on input words.
    Each pass can choose its own direction and letter labels. -/
structure Scan (A G : Type) [Group G] where
  read : List A → G
  nil : read [] = 1
  direction : (∀ u v, read (u ++ v) = read u * read v) ∨
              (∀ u v, read (u ++ v) = read v * read u)

theorem repeat_read (s : Scan A G) (v : List A) (n : Nat) :
    s.read (copies v n) = power (s.read v) n := by
  induction n with
  | zero => exact s.nil
  | succ n ih =>
    rw [copies,power]
    rcases s.direction with fwd | rev
    · rw [fwd,ih]
    rw [rev,ih,commute_power (x := s.read v) (y := s.read v) rfl]

theorem frame (s : Scan A G) (u v w : List A) :
    ∃ l r : G, ∀ n, s.read (u ++ copies v n ++ w) = l * power (s.read v) n * r := by
  rcases s.direction with fwd | rev
  · exact ⟨s.read u,s.read w,fun n => by rw [fwd,fwd,repeat_read]⟩
  exact ⟨s.read w,s.read u,fun n => by rw [rev,rev,repeat_read,assoc]⟩

def readout (a b d : Scan A G) (c₀ c₁ c₂ c₃ : G) (input : List A) : G :=
  c₀ * a.read input * c₁ * b.read input * c₂ * d.read input * c₃

theorem contextual (a b d : Scan A G) (c₀ c₁ c₂ c₃ : G) (u v w : List A) :
    ∃ T : Test G, ∀ n, readout a b d c₀ c₁ c₂ c₃ (u ++ copies v n ++ w) = T.eval n := by
  obtain ⟨l,r,first⟩ := frame a u v w
  obtain ⟨m,s,second⟩ := frame b u v w
  obtain ⟨k,t,third⟩ := frame d u v w
  refine ⟨⟨c₀*l,a.read v,r*c₁*m,b.read v,s*c₂*k,d.read v,t*c₃⟩,?_⟩
  intro n
  simp only [readout,first,second,third,Test.eval,assoc]

theorem contextual_progression (a b d : Scan A G) (c₀ c₁ c₂ c₃ : G)
    (u v w : List A) (p r : Nat) (z : G) :
    let F := fun n => readout a b d c₀ c₁ c₂ c₃ (u ++ copies v n ++ w)
    F p = z → F (p+r) = z → F (p+r+r) = z → ∀ n, F (p+r*n) = z := by
  obtain ⟨T,eq⟩ := contextual a b d c₀ c₁ c₂ c₃ u v w
  dsimp only
  simp only [eq]
  exact fun zero one two => T.progression zero one two

end ThreePass
