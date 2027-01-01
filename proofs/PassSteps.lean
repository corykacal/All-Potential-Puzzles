/-!
Lower steps in the group scan hierarchy. Check after ThreePass.lean.
Each scan may independently run forwards or backwards. Both the fixed
group constants and the common target are arbitrary.
-/
namespace PassSteps

open ThreePass ThreePass.Group

variable {G A : Type} [Group G]

theorem rotate {x y : G} (eq : x*y = 1) : y*x = 1 := by
  apply cancel_left (z := x)
  rw [← assoc,eq,left,right]

def single (s : Scan A G) (l r : G) (w : List A) := l * s.read w * r

/-- Accepting the empty word makes one-pass acceptance invariant
    under all cyclic cuts, in particular ab ↦ ba. -/
theorem one_scan {s : Scan A G} {l r z : G} {u v : List A}
    (empty : single s l r [] = z) (hit : single s l r (u ++ v) = z) :
    single s l r (v ++ u) = z := by
  have eq : s.read (u ++ v) = 1 :=
    (cancel_left (cancel_right (hit.trans empty.symm))).trans s.nil
  have back : s.read (v ++ u) = 1 := by
    rcases s.direction with fwd | rev
    · rw [fwd] at eq
      rw [fwd,rotate eq]
    rw [rev] at eq
    rw [rev,rotate eq]
  rw [← empty,single,single,back,s.nil]

theorem powers {x c y : G} (eq : x*c*y = c) (n : Nat) :
    power x n * c * power y n = c := by
  induction n with
  | zero => simp [power,left,right]
  | succ n ih =>
    have step : power y (n+1) = y * power y n := commute_power (x := y) (y := y) rfl n
    rw [step,power,assoc _ x c,← assoc _ y _,assoc _ (x*c) y,eq,ih]

theorem framed {l x c y r z : G} (zero : l*c*r = z) (one : l*x*c*y*r = z)
    (n : Nat) : l * power x n * c * power y n * r = z := by
  have eq := one.trans zero.symm
  simp only [assoc l] at eq
  have mid : x*c*y = c := cancel_right (cancel_left eq)
  simp only [← zero,assoc l,powers mid n]

def double (s t : Scan A G) (l c r : G) (w : List A) := l * s.read w * c * t.read w * r

/-- The unary obstruction holds for any repeated block v. -/
theorem two_scan {s t : Scan A G} {l c r z : G} {v : List A}
    (empty : double s t l c r [] = z) (hit : double s t l c r v = z) (n : Nat) :
    double s t l c r (copies v n) = z := by
  simp only [double,s.nil,t.nil,right] at empty
  rw [double,repeat_read,repeat_read]
  exact framed empty hit n

/-- Two matching outputs on a progression fix the rest, including
    when the repeated block occurs inside a larger word. -/
theorem contextual (s t : Scan A G) (l c r : G) (u v w : List A) (p d : Nat) (z : G) :
    let F := fun n => double s t l c r (u ++ copies v n ++ w)
    F p = z → F (p+d) = z → ∀ n, F (p+d*n) = z := by
  obtain ⟨a,b,first⟩ := frame s u v w
  obtain ⟨j,k,second⟩ := frame t u v w
  intro F zero one n
  have base : (l*a*power (s.read v) p) * (b*c*j*power (t.read v) p) * (k*r) = z := by
    simpa only [F,double,first,second,assoc] using zero
  have step : (l*a*power (s.read v) p) * power (s.read v) d *
      (b*c*j*power (t.read v) p) * power (t.read v) d * (k*r) = z := by
    simpa only [F,double,first,second,power_add,assoc] using one
  simpa only [F,double,first,second,power_add,power_mul,assoc] using framed base step n

end PassSteps
