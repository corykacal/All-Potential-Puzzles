/-!
A tape with two commuting motions. Prepend ThreePass.lean.
A state consists of a site and a point with a right group action.
Each instruction applies the current lamp at the old
site and then moves. Products of instructions are read left to right.
-/
namespace TapeAction

open ThreePass ThreePass.Group

structure Motion (S : Type) where
  run : S → S
  back : S → S
  undo : ∀ x, back (run x) = x
  redo : ∀ x, run (back x) = x

variable {S G : Type} [Group G]

theorem ext {p q : Motion S} (eq : ∀ x, p.run x = q.run x) : p = q := by
  have reverse : p.back = q.back := by
    funext y
    calc
      p.back y = p.back (q.run (q.back y)) := by rw [q.redo]
      _ = q.back y := by rw [← eq,p.undo]
  have forward := funext eq
  cases p
  cases q
  simp only at forward reverse
  cases forward
  cases reverse
  rfl

instance : Group (Motion S) where
  ofNat := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  mul p q := {
    run := fun x => q.run (p.run x)
    back := fun x => p.back (q.back x)
    undo := by intro x; simp only [q.undo,p.undo]
    redo := by intro x; simp only [p.redo,q.redo] }
  inv p := ⟨p.back,p.run,p.redo,p.undo⟩
  assoc := fun _ _ _ => ext (fun _ => rfl)
  left := fun _ => ext (fun _ => rfl)
  right := fun _ => ext (fun _ => rfl)
  linv := fun p => ext p.redo
  rinv := fun p => ext p.undo

theorem run_mul (p q : Motion S) (x : S) : (p*q).run x = q.run (p.run x) := rfl

theorem run_inv (p : Motion S) (x y : S) : (inv p).run x = y ↔ p.run y = x := by
  constructor
  · intro eq
    rw [← eq]
    exact p.redo x
  intro eq
  rw [← eq]
  exact p.undo y

structure Action (G A : Type) [Group G] where
  act : A → G → A
  idle : ∀ x, act x 1 = x
  step : ∀ x a b, act (act x a) b = act x (a*b)

variable {A : Type}

def regular (G : Type) [Group G] : Action G G := ⟨(· * ·),right,assoc⟩

def natural (A : Type) : Action (Motion A) A :=
  ⟨fun x p => p.run x,fun _ => rfl,fun _ _ _ => rfl⟩

variable (R : Action G A)

/-- Read before moving. To undo, return to the old site first. -/
def read (l : S → G) (H : Motion S) : Motion (S × A) where
  run x := (H.run x.1, R.act x.2 (l x.1))
  back x := (H.back x.1, R.act x.2 (inv (l (H.back x.1))))
  undo := by intro x; simp only [H.undo,R.step,rinv,R.idle]
  redo := by intro x; simp only [H.redo,R.step,linv,R.idle]

def drift (H : Motion S) : Motion (S × A) := read R (fun _ => 1) H

theorem read_drift (l : S → G) (H K : Motion S) :
    read R l H * drift R K = read R l (H*K) := by
  apply ext
  intro x
  simp only [run_mul,read,drift,R.idle]

theorem drift_power (H : Motion S) (t : Nat) (k : S) (x : A) :
    (power (drift R H) t).run (k,x) = ((power H t).run k,x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [power,power,run_mul,ih,run_mul]
    simp only [drift,read,R.idle]

theorem telescope (l P : S → G) (H : Motion S)
    (step : ∀ k, l k = inv (P k) * P (H.run k)) (t : Nat) (k : S) (x : A) :
    (power (read R l H) t).run (k,x) =
    ((power H t).run k, R.act x (inv (P k) * P ((power H t).run k))) := by
  induction t with
  | zero =>
    change (k,x) = (k,R.act x (inv (P k) * P k))
    rw [linv,R.idle]
  | succ t ih =>
    rw [power,power,run_mul,ih,run_mul]
    simp only [read,step,R.step]
    rw [← assoc,assoc _ (P _) (inv _),rinv,right]

/-- Shifting horizontally t times then diagonally t times reaches
    exactly the same site as shifting vertically t times. -/
theorem meet {H V : Motion S} (comm : H*V = V*H) (t : Nat) :
    power H t * power (inv H * V) t = power V t := by
  have swap : inv H * V * H = H * (inv H * V) := by
    rw [assoc,← comm,← assoc,linv,← assoc,rinv]
  induction t with
  | zero => simp [power,left]
  | succ t ih =>
    rw [power,power,power,← assoc _ _ (inv H * V),assoc _ H,
      ← commute_power swap,← assoc _ (power (inv H * V) t),ih,
      assoc,← assoc H,rinv,left]

structure Tape (S G : Type) [Group G] where
  H : Motion S
  V : Motion S
  commute : H*V = V*H
  lamp : S → G
  P : S → G
  Q : S → G
  horizontal : ∀ k, lamp k = inv (P k) * P (H.run k)
  vertical : ∀ k, lamp k = inv (Q k) * Q (V.run k)

namespace Tape
variable (T : Tape S G)

def X := read R T.lamp T.H
def Y := drift R (inv T.H * T.V)

theorem XY : T.X R * T.Y R = read R T.lamp T.V := by
  rw [X,Y,read_drift,← assoc,rinv,left]

def D (t : Nat) :=
  power (T.X R) t * power (T.Y R) t * inv (power (T.X R * T.Y R) t)

def result (t : Nat) (k : S) :=
  inv (T.P k) * T.P ((power T.H t).run k) *
    inv (T.Q ((power T.V t).run k)) * T.Q k

theorem returns (t : Nat) (k : S) (x : A) :
    (T.D R t).run (k,x) = (k,R.act x (T.result t k)) := by
  rw [D,T.XY,run_mul,run_mul,X,Y,telescope R _ _ _ T.horizontal,drift_power,
    ← run_mul,meet T.commute,run_inv,telescope R _ _ _ T.vertical,R.step]
  unfold result
  rw [← assoc,assoc _ (T.Q k) (inv _),rinv,right,
    assoc _ (inv _) (T.Q _),linv,right]

theorem square (t : Nat) (k : S) (x : A) :
    (power (T.D R t) 2).run (k,x) = (k,R.act x (T.result t k * T.result t k)) := by
  simp only [power,left,run_mul,T.returns,R.step]

theorem quiet {t : Nat} {k : S} (single : T.result t k * T.result t k = 1) (x : A) :
    (power (T.D R t) 2).run (k,x) = (k,x) := by
  rw [T.square,single,R.idle]

/-- At an off-home site, the initial discrepancy and the endpoint
    discrepancy cannot both be active. If the initial values agree,
    the surviving factor is conjugated and still squares to one. -/
theorem single_activity {t : Nat} {k : S}
    (single :
      let p := T.P k
      let q := T.Q k
      let u := T.P ((power T.H t).run k)
      let v := T.Q ((power T.V t).run k)
      (u = v ∧ (inv p*q)*(inv p*q) = 1) ∨
      (p = q ∧ (u*inv v)*(u*inv v) = 1)) :
    T.result t k * T.result t k = 1 := by
  dsimp only at single
  rcases single with ⟨eq,sq⟩ | ⟨eq,sq⟩
  · unfold result
    rw [eq,assoc _ _ (inv _),rinv,right,sq]
  let a := T.P ((power T.H t).run k) * inv (T.Q ((power T.V t).run k))
  have form : T.result t k = inv (T.Q k)*a*T.Q k := by
    rw [result,eq,assoc _ _ (inv _)]
  have two : a*a = 1 := sq
  rw [form,assoc _ (T.Q k),← assoc (T.Q k),← assoc (T.Q k),rinv,left,
      ← assoc,assoc _ a a,two,right,linv]

/-- Two endpoint labels on an otherwise normalized site.
    The vertical factor runs backwards, but b is its own inverse. -/
theorem home {t : Nat} {k : S} {a b : G}
    (startP : T.P k = 1) (startQ : T.Q k = 1)
    (endP : T.P ((power T.H t).run k) = a)
    (endQ : T.Q ((power T.V t).run k) = b)
    (twice : b*b = 1) : T.result t k = a*b := by
  have bi : inv b = b := cancel_right ((linv b).trans twice.symm)
  have one : inv (1 : G) = 1 := by simpa only [right] using linv (1 : G)
  rw [result,startP,startQ,endP,endQ,one,left,bi,right]

end Tape

section Deposit

variable [DecidableEq S]

/-- An element acting at one site and fixing all other fibres. -/
def deposit (k : S) (g : G) := read R (fun i => if i = k then g else 1) 1

theorem home_run (k : S) (g : G) (x : A) :
    (deposit R k g).run (k,x) = (k,R.act x g) := by
  simp only [deposit,read,if_true]; rfl

theorem away {k i : S} (ne : i ≠ k) (g : G) (x : A) :
    (deposit R k g).run (i,x) = (i,x) := by
  simp only [deposit,read,if_neg ne,R.idle]; rfl

theorem deposit_mul (k : S) (a b : G) :
    deposit R k a * deposit R k b = deposit R k (a*b) := by
  apply ext
  rintro ⟨i,x⟩
  by_cases here : i = k
  · subst i; rw [run_mul,home_run,home_run,home_run,R.step]
  rw [run_mul,away R here,away R here,away R here]

theorem faithful (k : S) (a b : Motion A) :
    deposit (natural A) k a = deposit (natural A) k b ↔ a = b := by
  constructor
  · intro eq
    apply ext
    intro x
    have h := congrArg (fun d => Motion.run d (k,x)) eq
    simp only [home_run,natural,Prod.mk.injEq,true_and] at h
    exact h
  exact congrArg _

theorem isolated (T : Tape S G) (t : Nat) (k : S) (g : G)
    (home : T.result t k * T.result t k = g)
    (quiet : ∀ i, i ≠ k → T.result t i * T.result t i = 1) :
    power (T.D R t) 2 = deposit R k g := by
  apply ext
  rintro ⟨i,x⟩
  by_cases here : i = k
  · subst i; rw [T.square,home,home_run]
  rw [T.quiet R (quiet i here),away R here]

end Deposit

/-! Doubling the output alphabet lets two reflections encode a prescribed
    permutation. A cycle indexed by j is reflected by j ↦ -j. On the
    doubled cycle the two maps are k ↦ -k and k ↦ 1-k, with k = 2j+b. -/

def doubled (p : Motion A) : Motion (A × Bool) where
  run u := (p.run u.1,u.2)
  back u := (p.back u.1,u.2)
  undo := by intro u; simp only [p.undo]
  redo := by intro u; simp only [p.redo]

theorem doubled_mul (p q : Motion A) : doubled p * doubled q = doubled (p*q) := rfl

theorem doubled_eq (p q : Motion A) : doubled p = doubled q ↔ p = q := by
  constructor
  · intro eq
    apply ext
    intro x
    exact congrArg (fun d => (Motion.run d (x,false)).1) eq
  exact congrArg _

structure Reflection (p : Motion A) where
  reflect : A → A
  twice : ∀ x, reflect (reflect x) = x
  reverse : ∀ x, reflect (p.run (reflect x)) = p.back x

namespace Reflection
variable {p : Motion A} (r : Reflection p)

def turn (u : A × Bool) :=
  (r.reflect (if u.2 then p.run u.1 else u.1),u.2)

def flip (u : A × Bool) := (r.reflect u.1,!u.2)

theorem turn_twice (u : A × Bool) : r.turn (r.turn u) = u := by
  obtain ⟨x,b⟩ := u
  cases b <;> simp [turn,r.twice,r.reverse,p.undo]

theorem flip_twice (u : A × Bool) : r.flip (r.flip u) = u := by
  simp only [flip,r.twice,Bool.not_not]

def a : Motion (A × Bool) := ⟨r.turn,r.turn,r.turn_twice,r.turn_twice⟩
def b : Motion (A × Bool) := ⟨r.flip,r.flip,r.flip_twice,r.flip_twice⟩

theorem involutions : r.a * r.a = 1 ∧ r.b * r.b = 1 :=
  ⟨ext r.turn_twice,ext r.flip_twice⟩

theorem successor (x : A) (bit : Bool) :
    (r.a*r.b).run (x,bit) = (if bit then p.run x else x,!bit) := by
  rw [run_mul]
  simp only [a,b,turn,flip,r.twice]

theorem realize : r.a*r.b * (r.a*r.b) = doubled p := by
  apply ext
  rintro ⟨x,bit⟩
  rw [run_mul,r.successor x bit,r.successor]
  cases bit <;> rfl

/-- The doubled-site output. The support and endpoint constraints
    on the chosen tape are explicit premises. -/
theorem readout [DecidableEq S] (T : Tape S (Motion (A × Bool))) (k : S) (t : Nat)
    (startP : T.P k = 1) (startQ : T.Q k = 1)
    (endP : T.P ((power T.H t).run k) = r.a)
    (endQ : T.Q ((power T.V t).run k) = r.b)
    (quiet : ∀ i, i ≠ k → T.result t i * T.result t i = 1) :
    power (T.D (natural _) t) 2 = deposit (natural _) k (doubled p) := by
  apply isolated _ _ _ _ _ _ quiet
  rw [T.home startP startQ endP endQ r.involutions.2,r.realize]

end Reflection

/-! Every permutation admits a reversing reflection. Pick one origin
    in each orbit. The two natural exponents below describe a signed
    displacement without choosing a cycle length. Swapping these
    exponents reverses the displacement. -/
namespace Orbit
variable (p : Motion A)

def atTime (n : Nat) (x : A) := (power p n).run x

theorem commute (n m : Nat) (x : A) :
    atTime p n (atTime p m x) = atTime p m (atTime p n x) := by
  unfold atTime
  rw [← run_mul,← run_mul,← power_add,← power_add,Nat.add_comm]

theorem injective (n : Nat) {x y : A} (eq : atTime p n x = atTime p n y) : x = y := by
  have h := congrArg (power p n).back eq
  simpa only [atTime,Motion.undo] using h

def reach (x c : A) := ∃ n m, atTime p n x = atTime p m c

def relation : Setoid A where
  r := reach p
  iseqv := by
    constructor
    · exact fun x => ⟨0,0,rfl⟩
    · rintro x y ⟨n,m,h⟩
      exact ⟨m,n,h.symm⟩
    rintro x y z ⟨n,m,h⟩ ⟨i,j,k⟩
    refine ⟨n+i,j+m,?_⟩
    change (power p (n+i)).run x = (power p (j+m)).run z
    rw [power_add,power_add,run_mul,run_mul]
    change atTime p i (atTime p n x) = atTime p m (atTime p j z)
    rw [h,commute,k]

noncomputable def origin (x : A) :=
  Classical.choose (Quotient.exists_rep (Quotient.mk (relation p) x))

theorem reaches (x : A) : reach p x (origin p x) :=
  Quotient.exact (s := relation p)
    (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (relation p) x))).symm

theorem common {x y : A} (same : reach p x y) : origin p x = origin p y :=
  congrArg (fun q : Quotient (relation p) => Classical.choose (Quotient.exists_rep q))
    (Quotient.sound (s := relation p) same)

def opposite (c x y : A) := ∃ n m,
  atTime p n x = atTime p m c ∧ atTime p m y = atTime p n c

theorem exists_opposite (x : A) : ∃ y, opposite p (origin p x) x y := by
  obtain ⟨n,m,h⟩ := reaches p x
  exact ⟨(power p m).back (atTime p n (origin p x)),n,m,h,(power p m).redo _⟩

theorem unique {c x y z : A} (first : opposite p c x y) (second : opposite p c x z) :
    y = z := by
  obtain ⟨n,m,fx,fy⟩ := first
  obtain ⟨i,j,sx,sz⟩ := second
  apply injective p m
  apply injective p j
  rw [fy,commute p j n,← sx,commute p n i,fx,commute p j m,sz,commute p i m]

noncomputable def mirror (x : A) := Classical.choose (exists_opposite p x)

theorem mirror_spec (x : A) : opposite p (origin p x) x (mirror p x) :=
  Classical.choose_spec (exists_opposite p x)

theorem opposite_mirror {x y : A} (h : opposite p (origin p x) y x) :
    mirror p y = x := by
  have same : reach p y (origin p x) := by
    obtain ⟨n,m,a,_⟩ := h
    exact ⟨n,m,a⟩
  have eq := common p ((relation p).trans same ((relation p).symm (reaches p x)))
  apply unique p (mirror_spec p y)
  rw [eq]
  exact h

theorem advance (n : Nat) (x : A) : atTime p (n+1) x = atTime p n (p.run x) := by
  unfold atTime
  rw [power,commute_power (x := p) (y := p) rfl,run_mul]

noncomputable def reflection : Reflection p where
  reflect := mirror p
  twice x := by
    obtain ⟨n,m,a,b⟩ := mirror_spec p x
    exact opposite_mirror p ⟨m,n,b,a⟩
  reverse x := by
    obtain ⟨n,m,a,b⟩ := mirror_spec p x
    apply opposite_mirror
    have same : origin p (p.back x) = origin p x := by
      apply common
      exact ⟨1,0,by rw [advance,p.redo]⟩
    rw [same]
    refine ⟨m,n+1,?_,?_⟩
    · rw [← advance]
      show (power p (m+1)).run _ = (power p (n+1)).run _
      rw [power,power,run_mul,run_mul]
      exact congrArg p.run b
    rw [advance,p.redo,a]

end Orbit

/-- No extra assumption on the target permutation is needed. -/
theorem two_reflections (p : Motion A) :
    ∃ a b : Motion (A × Bool), a*a = 1 ∧ b*b = 1 ∧ a*b*(a*b) = doubled p :=
  let r := Orbit.reflection p
  ⟨r.a,r.b,r.involutions.1,r.involutions.2,r.realize⟩

section Placement
variable [DecidableEq S] (k : S)

def place (p : Motion A) := deposit (natural _) k (doubled p)

theorem place_mul (p q : Motion A) : place k p * place k q = place k (p*q) := by
  rw [place,place,place,deposit_mul,doubled_mul]

theorem place_eq (p q : Motion A) : place k p = place k q ↔ p = q := by
  rw [place,place,faithful,doubled_eq]

theorem place_one : place k (1 : Motion A) = 1 := by
  apply ext
  rintro ⟨i,x⟩
  by_cases eq : i = k
  · subst i
    rw [place,home_run]
    rfl
  rw [place,away _ eq]
  rfl

end Placement

/-! Explicit motions on every positive side length m+1. -/
namespace Torus

abbrev Site (m : Nat) := Fin (m+1) × Fin (m+1)

variable {m : Nat}

def offset (n : Nat) (i : Fin (m+1)) : Fin (m+1) :=
  ⟨(i.val + n) % (m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem offset_add (u v : Nat) (i : Fin (m+1)) :
    offset v (offset u i) = offset (u+v) i := by
  apply Fin.ext
  simp only [offset,Nat.mod_add_mod,Nat.add_assoc]

theorem lap (i : Fin (m+1)) : offset (m+1) i = i := by
  apply Fin.ext
  simp only [offset,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

def horizontal (m : Nat) : Motion (Site m) where
  run k := (offset 1 k.1,k.2)
  back k := (offset m k.1,k.2)
  undo := by intro k; simp only [offset_add,Nat.add_comm 1 m,lap]
  redo := by intro k; simp only [offset_add,lap]

def vertical (m : Nat) : Motion (Site m) where
  run k := (k.1,offset 1 k.2)
  back k := (k.1,offset m k.2)
  undo := by intro k; simp only [offset_add,Nat.add_comm 1 m,lap]
  redo := by intro k; simp only [offset_add,lap]

theorem commute (m : Nat) : horizontal m * vertical m = vertical m * horizontal m := rfl

theorem endpoints (t : Nat) (k : Site m) :
    (power (horizontal m) t).run k = (offset t k.1,k.2) ∧
    (power (vertical m) t).run k = (k.1,offset t k.2) := by
  induction t with
  | zero =>
    have same (i : Fin (m+1)) : offset 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [same,same]; exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [power,power,run_mul,run_mul,ih.1,ih.2]
    simp only [horizontal,vertical,offset_add,and_self]

end Torus

end TapeAction
