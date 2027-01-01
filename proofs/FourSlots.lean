/-!
Four-slot witnesses for the scan hierarchy. A row lists the images
of 0,1,2,3 in order. The product p*q applies p first and then q.
All finite tables below are checked by kernel reduction.
-/
namespace FourSlots

abbrev Slot := Fin 4

structure Row where
  a : Slot
  b : Slot
  c : Slot
  d : Slot
  deriving DecidableEq

def image (p : Row) (i : Slot) : Slot :=
  if i = 0 then p.a else if i = 1 then p.b else if i = 2 then p.c else p.d

instance : Mul Row := ⟨fun p q => ⟨image q p.a,image q p.b,image q p.c,image q p.d⟩⟩

def e : Row := ⟨0,1,2,3⟩

theorem action (p q : Row) (i : Slot) : image (p*q) i = image q (image p i) := by
  have all : ∀ j : Slot, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases all i with rfl | rfl | rfl | rfl <;> rfl

theorem assoc (p q r : Row) : p*q*r = p*(q*r) := by
  change Row.mk (image r (image q p.a)) (image r (image q p.b))
    (image r (image q p.c)) (image r (image q p.d)) =
    Row.mk (image (q*r) p.a) (image (q*r) p.b) (image (q*r) p.c) (image (q*r) p.d)
  simp only [action]

theorem left (p : Row) : e*p = p := rfl

theorem right (p : Row) : p*e = p := by
  have same : ∀ i : Slot, image e i = i := by decide
  change Row.mk (image e p.a) (image e p.b) (image e p.c) (image e p.d) = p
  simp only [same]

def preimage (p : Row) (i : Slot) : Slot :=
  if p.a = i then 0 else if p.b = i then 1 else if p.c = i then 2 else 3

def inv (p : Row) := Row.mk (preimage p 0) (preimage p 1) (preimage p 2) (preimage p 3)

abbrev Valid (p : Row) := inv p * p = e ∧ p * inv p = e
abbrev OrderTwo (p : Row) := p ≠ e ∧ p*p = e

def power (p : Row) : Nat → Row
  | 0 => e
  | n+1 => power p n * p

theorem power_add (p : Row) (n m : Nat) : power p (n+m) = power p n * power p m := by
  induction m with
  | zero => simp [power,right]
  | succ m ih => rw [Nat.add_succ,power,ih,assoc,power]

theorem period {p : Row} {k : Nat} (h : power p k = e) (n : Nat) :
    power p n = power p (n % k) := by
  have block (j : Nat) : power p (k*j) = e := by
    induction j with
    | zero => simp [power]
    | succ i ih => rw [Nat.mul_succ,power_add,ih,h,left]
  calc
    power p n = power p (n % k + k * (n / k)) := congrArg _ (Nat.mod_add_div n k).symm
    _ = power p (n % k) := by rw [power_add,block,right]

def a : Row := ⟨1,0,2,3⟩
def b : Row := ⟨2,0,1,3⟩
def m : Row := ⟨3,2,1,0⟩

theorem level_one (n : Nat) : power a n = e ↔ n % 2 = 0 := by
  have tab : ∀ i : Fin 2, power a i.val = e ↔ i.val = 0 := by decide
  rw [period (p := a) (k := 2) (by decide)]
  exact tab ⟨n%2,Nat.mod_lt _ (by decide)⟩

def second (t : Row) := inv t * m * t * m

theorem level_two (t : Row) (perm : Valid t) (fixed : image t 3 = 3) :
    (second t = e ↔ image t 0 = 0) ∧ (image t 0 ≠ 0 → OrderTwo (second t)) := by
  have tab : ∀ i j k : Slot, let p : Row := ⟨i,j,k,3⟩
      Valid p → (second p = e ↔ image p 0 = 0) ∧
        (image p 0 ≠ 0 → OrderTwo (second p)) := by decide
  obtain ⟨i,j,k,l⟩ := t
  change l = 3 at fixed
  subst l
  exact tab i j k perm

/-- An arbitrary right inverse suffices. Injectivity forces the six
    distinct-image conditions on a map fixing 3. -/
theorem any_inverse (t u : Row) (inverse : t*u = e) (fixed : image t 3 = 3) :
    (u*m*t*m = e ↔ image t 0 = 0) ∧ (image t 0 ≠ 0 → OrderTwo (u*m*t*m)) := by
  have ne {s v : Slot} (diff : s ≠ v) : image t s ≠ image t v := by
    intro eq
    apply diff
    have same : ∀ i : Slot, image e i = i := by decide
    have hit := congrArg (image u) eq
    rwa [← action,← action,inverse,same,same] at hit
  have valid : Valid t := by
    have tab : ∀ i j k : Slot, i ≠ j → i ≠ k → i ≠ 3 → j ≠ k → j ≠ 3 → k ≠ 3 →
        Valid ⟨i,j,k,3⟩ := by decide
    obtain ⟨i,j,k,l⟩ := t
    change l = 3 at fixed
    subst l
    exact tab i j k (ne (s := 0) (v := 1) (by decide)) (ne (s := 0) (v := 2) (by decide))
      (ne (s := 0) (v := 3) (by decide)) (ne (s := 1) (v := 2) (by decide))
      (ne (s := 1) (v := 3) (by decide)) (ne (s := 2) (v := 3) (by decide))
  have eq : u = inv t := by
    calc
      u = (inv t*t)*u := by rw [valid.1,left]
      _ = inv t := by rw [assoc,inverse,right]
  rw [eq]
  exact level_two t valid fixed

theorem cut : second e = e ∧ second (a*b) = e ∧ OrderTwo (second (b*a)) := by decide

def x : Row := ⟨1,2,0,3⟩
def y : Row := ⟨3,0,2,1⟩
def z : Row := ⟨0,3,1,2⟩

def third (n : Nat) := power x n * power y n * power z n

theorem level_three (n : Nat) : third n = if n%3 = 2 then m else e := by
  have tab : ∀ i : Fin 3, third i.val = if i.val = 2 then m else e := by decide
  rw [third,period (p := x) (k := 3) (by decide),period (p := y) (k := 3) (by decide),
      period (p := z) (k := 3) (by decide)]
  exact tab ⟨n%3,Nat.mod_lt _ (by decide)⟩

def f : Row := ⟨0,1,3,2⟩
def g : Row := ⟨1,2,3,0⟩
def h : Row := ⟨3,1,2,0⟩
def j : Row := ⟨3,0,1,2⟩
def r : Row := ⟨1,0,3,2⟩

def fourth (n : Nat) := power f n * power g n * power h n * power j n

theorem level_four (n : Nat) : fourth n = if n%4 = 3 then r else e := by
  have tab : ∀ i : Fin 4, fourth i.val = if i.val = 3 then r else e := by decide
  rw [fourth,period (p := f) (k := 4) (by decide),period (p := g) (k := 4) (by decide),
      period (p := h) (k := 4) (by decide),period (p := j) (k := 4) (by decide)]
  exact tab ⟨n%4,Nat.mod_lt _ (by decide)⟩

theorem permutations :
    Valid a ∧ Valid b ∧ Valid m ∧ Valid x ∧ Valid y ∧ Valid z ∧
    Valid f ∧ Valid g ∧ Valid h ∧ Valid j ∧ Valid r := by decide

theorem orders : OrderTwo a ∧ OrderTwo m ∧ OrderTwo r := by decide

theorem acceptance (n : Nat) :
    (third n = e ↔ n%3 ≠ 2) ∧ (fourth n = e ↔ n%4 ≠ 3) := by
  rw [level_three,level_four]
  have hm := orders.2.1.1
  have hr := orders.2.2.1
  by_cases s : n%3 = 2 <;> by_cases q : n%4 = 3 <;> simp [s,q,hm,hr]

end FourSlots
