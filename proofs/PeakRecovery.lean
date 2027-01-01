prelude
import Init

/-!
Finite peak recovery. Split a sampled suspension at ANY full-mass frame.
Read the first half forward and the second backward, each starting at
zero. On each half the penalty is H minus the maximum mass so far.
The opposite running deficit is zero since the other direction sees a
full-mass frame. The recovered coordinates take minima over both halves.

All amounts are nonnegative integers in a common unit (or rationals
after clearing denominators). H is the mass of a full frame. Variation
and weighted costs below are doubled whenever a half would be required.
No topological, compactness, or continuous variation claim is used.
-/

namespace PeakRecovery

abbrev Vec (C : Type) := C → Nat

variable {C : Type} {cs : List C} {H r : Nat}

def mass : List C → Vec C → Nat
  | [], _ => 0
  | i :: rest, f => f i + mass rest f

theorem mass_zero (cs : List C) : mass cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons _ cs ih => simp [mass,ih]

theorem mass_add (cs : List C) (f g : Vec C) :
    mass cs (fun i => f i + g i) = mass cs f + mass cs g := by
  induction cs with
  | nil => rfl
  | cons i cs ih => rw [mass,ih,mass,mass]; omega

theorem mass_mono {f g : Vec C} (h : ∀ i ∈ cs, f i ≤ g i) : mass cs f ≤ mass cs g := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons i cs ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

/-- Removing d from each gain, clamped at zero, removes at least d
in total whenever the gains sum to at least d. -/
theorem clamped (cs : List C) (f : Vec C) (d : Nat) :
    mass cs (fun i => f i - d) + min d (mass cs f) ≤ mass cs f := by
  induction cs with
  | nil => simp [mass]
  | cons i cs ih =>
    simp only [mass]
    omega

/-- One half, stored by appending frames to an implicit zero frame. -/
inductive Trace (C : Type) where
  | start
  | step (prev : Trace C) (x : Vec C)

open Trace

def tip : Trace C → Vec C
  | start => fun _ => 0
  | step _ x => x

def peak (cs : List C) : Trace C → Nat
  | start => 0
  | step t x => max (peak cs t) (mass cs x)

def rise : Trace C → Vec C
  | start => fun _ => 0
  | step t x => fun i => rise t i + (x i - tip t i)

def tv : Trace C → Vec C
  | start => fun _ => 0
  | step t x => fun i => tv t i + (x i - tip t i) + (tip t i - x i)

def score (cs : List C) (H : Nat) (t : Trace C) (i : C) :=
  tip t i + (H - peak cs t)

def low (cs : List C) (H : Nat) : Trace C → Vec C
  | start => fun _ => H
  | step t x => fun i => min (low cs H t i) (score cs H (step t x) i)

def loss (cs : List C) (H : Nat) (t : Trace C) : Vec C :=
  fun i => score cs H t i - low cs H t i

def Initial (s : Trace C) : Trace C → Prop
  | start => s = start
  | step t x => s = step t x ∨ Initial s t

theorem low_le (cs : List C) (H : Nat) {s t : Trace C} (h : Initial s t) (i : C) :
    low cs H t i ≤ score cs H s i := by
  induction t with
  | start =>
    change s = start at h
    subst s
    simp [score,tip,peak,low]
  | step t x ih =>
    simp only [low]
    rw [Initial] at h
    rcases h with rfl | prev
    · omega
    · have := ih prev
      omega

theorem attained (cs : List C) (H : Nat) (t : Trace C) (i : C) :
    ∃ s, Initial s t ∧ low cs H t i = score cs H s i := by
  induction t with
  | start => exact ⟨start,rfl,by simp [score,tip,peak,low]⟩
  | step t x ih =>
    obtain ⟨s,hs,eq⟩ := ih
    simp only [low]
    by_cases h : low cs H t i ≤ score cs H (step t x) i
    · exact ⟨s,Or.inr hs,by omega⟩
    · exact ⟨step t x,Or.inl rfl,by omega⟩

theorem tip_le (cs : List C) (t : Trace C) : mass cs (tip t) ≤ peak cs t := by
  cases t with
  | start => simp [tip,peak,mass_zero]
  | step t x => simp only [tip,peak]; omega

theorem peak_gain (cs : List C) (t : Trace C) (x : Vec C) :
    peak cs (step t x) - peak cs t ≤ mass cs (fun i => x i - tip t i) := by
  have rise_bound : mass cs x ≤ mass cs (fun i => tip t i + (x i - tip t i)) :=
    mass_mono (fun _ _ => by omega)
  rw [mass_add] at rise_bound
  have bound := tip_le cs t
  rw [peak]
  omega

theorem step_loss (cs : List C) (H : Nat) (t : Trace C) (x : Vec C)
    (cap : peak cs (step t x) ≤ H) (i : C) :
    loss cs H (step t x) i ≤
      loss cs H t i + ((x i - tip t i) - (peak cs (step t x) - peak cs t)) := by
  have grows : peak cs t ≤ peak cs (step t x) := by rw [peak]; omega
  simp only [loss,low,score,tip]
  omega

/-- Running deficit induction. The new peak gain can be charged once
against the total of the positive increments at this step. -/
theorem inward (cs : List C) (H : Nat) (t : Trace C) (cap : peak cs t ≤ H) :
    mass cs (loss cs H t) + peak cs t ≤ mass cs (rise t) := by
  induction t with
  | start => unfold loss; simp [score,tip,peak,low,rise,mass_zero]
  | step t x ih =>
    have grows : peak cs t ≤ peak cs (step t x) := by rw [peak]; omega
    have prev := ih (Nat.le_trans grows cap)
    have pay := clamped cs (fun i => x i - tip t i) (peak cs (step t x) - peak cs t)
    have enough := peak_gain cs t x
    have bound : mass cs (loss cs H (step t x)) ≤ mass cs (fun i =>
        loss cs H t i + ((x i - tip t i) - (peak cs (step t x) - peak cs t))) :=
      mass_mono (fun i _ => step_loss cs H t x cap i)
    rw [mass_add] at bound
    rw [rise,mass_add]
    omega

theorem rise_account (t : Trace C) (i : C) :
    tv t i + tip t i = 2 * rise t i ∧ tip t i ≤ tv t i := by
  induction t with
  | start => simp [tv,tip,rise]
  | step t x ih =>
    simp only [tv,tip,rise] at ih ⊢
    omega

theorem total_account (cs : List C) (t : Trace C) :
    mass cs (tv t) + mass cs (tip t) = 2 * mass cs (rise t) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    have cost := (rise_account t i).1
    simp only [mass]
    omega

variable {t u : Trace C}

/-- Two halves oriented from zero to the same full frame. No uniqueness
of the peak or monotonicity of the suspension coordinate is imposed. -/
structure Split (cs : List C) (H : Nat) (t u : Trace C) : Prop where
  join : tip t = tip u
  full : mass cs (tip t) = H
  left : peak cs t ≤ H
  right : peak cs u ≤ H

theorem Split.full_right (h : Split cs H t u) : mass cs (tip u) = H := by
  rw [← h.join,h.full]

theorem Split.peak_left (h : Split cs H t u) : peak cs t = H := by
  have := tip_le cs t
  rw [h.full] at this
  exact Nat.le_antisymm h.left this

theorem Split.peak_right (h : Split cs H t u) : peak cs u = H := by
  have := tip_le cs u
  rw [h.full_right] at this
  exact Nat.le_antisymm h.right this

def recovered (cs : List C) (H : Nat) (t u : Trace C) : Vec C :=
  fun i => min (low cs H t i) (low cs H u i)

def travel (t u : Trace C) : Vec C :=
  fun i => tv t i + tv u i

theorem initial_self (t : Trace C) : Initial t t := by
  cases t with
  | start => rfl
  | step => exact Or.inl rfl

/-- Every other full frame on either half also contains the recovered
support. More generally a full frame in any prefix has zero penalty. -/
theorem full_score {s : Trace C} (frame : mass cs (tip s) = H) (cap : peak cs s ≤ H)
    (i : C) : score cs H s i = tip s i := by
  have bound := tip_le cs s
  simp only [score]
  omega

theorem peak_mono {s : Trace C} (h : Initial s t) (cs : List C) :
    peak cs s ≤ peak cs t := by
  induction t with
  | start =>
    change s = start at h
    rw [h]
    exact Nat.le_refl _
  | step t x ih =>
    rw [Initial] at h
    rcases h with rfl | prev
    · exact Nat.le_refl _
    · have := ih prev
      rw [peak]
      omega

theorem all_peaks (h : Split cs H t u) {s : Trace C} (part : Initial s t ∨ Initial s u)
    (frame : mass cs (tip s) = H) (i : C) : recovered cs H t u i ≤ tip s i := by
  unfold recovered
  rcases part with left | right
  · have bound := low_le cs H left i
    rw [full_score frame (Nat.le_trans (peak_mono left cs) h.left)] at bound
    omega
  · have bound := low_le cs H right i
    rw [full_score frame (Nat.le_trans (peak_mono right cs) h.right)] at bound
    omega

theorem below (h : Split cs H t u) (i : C) : recovered cs H t u i ≤ tip t i :=
  all_peaks h (Or.inl (initial_self t)) h.full i

theorem recovery_mass_le (h : Split cs H t u) : mass cs (recovered cs H t u) ≤ H :=
  Nat.le_trans (mass_mono (fun i _ => below h i)) (Nat.le_of_eq h.full)

theorem loss_bound (h : Split cs H t u) :
    H ≤ mass cs (recovered cs H t u) + mass cs (loss cs H t) + mass cs (loss cs H u) := by
  have compare : mass cs (tip t) ≤ mass cs (fun i =>
      recovered cs H t u i + loss cs H t i + loss cs H u i) := by
    apply mass_mono
    intro i _
    simp only [recovered,loss,score,h.join,h.peak_left,h.peak_right]
    omega
  rw [h.full,mass_add,mass_add] at compare
  exact compare

/-- The main finite bound is written without division:
total variation + 2 times recovered mass is at least 4H. -/
theorem recovery (h : Split cs H t u) :
    4*H ≤ mass cs (travel t u) + 2 * mass cs (recovered cs H t u) := by
  have left := inward cs H t h.left
  have right := inward cs H u h.right
  rw [h.peak_left] at left
  rw [h.peak_right] at right
  have a := total_account cs t
  have b := total_account cs u
  rw [h.full] at a
  rw [h.full_right] at b
  have loss := loss_bound h
  unfold travel
  rw [mass_add]
  omega

theorem allowance (h : Split cs H t u) (budget : mass cs (travel t u) ≤ 2*(H+r)) :
    H ≤ mass cs (recovered cs H t u) + r := by
  have bound := recovery h
  omega

/- Prices. The unhalved total W is twice the paper's K.
The quantity H is one in the paper's normalization. -/

def weighted (cs : List C) (w f : Vec C) := mass cs (fun i => w i * f i)

variable {w : Vec C} {d : Nat}

theorem travel_floor (h : Split cs H t u) (i : C) :
    2 * recovered cs H t u i ≤ travel t u i := by
  have small := below h i
  have a := (rise_account t i).2
  have b := (rise_account u i).2
  rw [← h.join] at b
  unfold travel
  omega

private theorem one_price {d c y v : Nat} (cheap : d ≤ c) (enough : 2*y ≤ v) :
    2 * (c*y) + d*v ≤ c*v + 2 * (d*y) := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le cheap
  have bound := Nat.mul_le_mul_left j enough
  rw [Nat.mul_left_comm j 2 y] at bound
  rw [eq,Nat.add_mul,Nat.add_mul]
  omega

theorem price_floor (y v : Vec C) (cheap : ∀ i ∈ cs, d ≤ w i)
    (enough : ∀ i, 2*y i ≤ v i) :
    2 * weighted cs w y + d * mass cs v ≤ weighted cs w v + 2 * (d * mass cs y) := by
  unfold weighted
  induction cs with
  | nil => simp [mass]
  | cons i cs ih =>
    have one := one_price (cheap i (by simp)) (enough i)
    have tail := ih (fun k hk => cheap k (List.mem_cons_of_mem _ hk))
    simp only [mass,Nat.mul_add d]
    omega

/-- W ≥ 2 c·y + 4d(H−m), where d is any common lower price bound. -/
theorem replacement_cost (h : Split cs H t u) (cheap : ∀ i ∈ cs, d ≤ w i) :
    2 * weighted cs w (recovered cs H t u) +
    4*d * (H - mass cs (recovered cs H t u)) ≤ weighted cs w (travel t u) := by
  have floor := price_floor _ _ cheap (travel_floor h)
  have bound := Nat.mul_le_mul_left d (recovery h)
  rw [Nat.mul_add,Nat.mul_left_comm d 4,Nat.mul_left_comm d 2] at bound
  rw [Nat.mul_assoc 4 d]
  have splitH := congrArg (fun a => d*a) (Nat.add_sub_of_le (recovery_mass_le h))
  simp only [Nat.mul_add] at splitH
  omega

private theorem scale_bound {H m cost K p : Nat}
    (cap : m ≤ H) (pay : cost + p*(H-m) ≤ K) (threshold : K < p*H) :
    0 < m ∧ H * cost ≤ m * K := by
  constructor
  · by_cases zero : m = 0
    · rw [zero,Nat.sub_zero] at pay
      omega
    · omega
  · have a := Nat.mul_le_mul_left H pay
    have b := Nat.mul_le_mul_left (H-m) (Nat.le_of_lt threshold)
    have swap : (H-m)*(p*H) = H*(p*(H-m)) := by
      rw [Nat.mul_left_comm (H-m) p H,Nat.mul_comm (H-m) H,Nat.mul_left_comm p H]
    rw [Nat.mul_add] at a
    rw [swap] at b
    have splitK : H*K = m*K + (H-m)*K := by
      rw [← Nat.add_mul,Nat.add_sub_of_le cap]
    omega

/-- Below the strict cutoff the recovered vector has positive mass.
The normalized score is certified by cross-multiplication. -/
theorem normalize (h : Split cs H t u) (cheap : ∀ i ∈ cs, d ≤ w i)
    (cutoff : weighted cs w (travel t u) < 4*d*H) :
    0 < mass cs (recovered cs H t u) ∧
    H * (2 * weighted cs w (recovered cs H t u)) ≤
      mass cs (recovered cs H t u) * weighted cs w (travel t u) :=
  scale_bound (recovery_mass_le h) (replacement_cost h cheap) cutoff

section TopUp

variable [DecidableEq C]

def addAt (f : Vec C) (i : C) (a : Nat) : Vec C :=
  fun j => if j = i then f j + a else f j

private theorem addAt_absent (f : Vec C) (i : C) (a : Nat) (absent : i ∉ cs) :
    weighted cs w (addAt f i a) = weighted cs w f := by
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    have ne : j ≠ i := by intro eq; subst i; simp at absent
    have miss : i ∉ cs := fun mem => absent (List.mem_cons_of_mem _ mem)
    change w j * addAt f i a j + weighted cs w (addAt f i a) =
      w j * f j + weighted cs w f
    rw [ih miss]
    simp [addAt,ne]

theorem addAt_price (f : Vec C) (i : C) (a : Nat) (uniq : cs.Nodup) (mem : i ∈ cs) :
    weighted cs w (addAt f i a) = weighted cs w f + w i * a := by
  induction cs with
  | nil => simp at mem
  | cons j cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    change w j * addAt f i a j + weighted cs w (addAt f i a) =
      w j * f j + weighted cs w f + w i * a
    by_cases eq : j = i
    · subst j
      rw [addAt_absent f i a fresh]
      simp only [addAt,if_true,Nat.mul_add]
      omega
    · have in_tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      rw [ih tail in_tail]
      simp [addAt,eq,Nat.add_assoc]

/-- If a chosen vertex costs at most 2d, replacing all the lost weight
there costs no more than the original trace. Whether adjoining the
vertex preserves a legal face is a separate geometric hypothesis. -/
theorem replace (h : Split cs H t u) (cheap : ∀ i ∈ cs, d ≤ w i)
    (uniq : cs.Nodup) (i : C) (mem : i ∈ cs) (price : w i ≤ 2*d) :
    let y := recovered cs H t u
    let z := addAt y i (H - mass cs y)
    mass cs z = H ∧ 2 * weighted cs w z ≤ weighted cs w (travel t u) ∧
      ∀ j, 0 < z j → j = i ∨ 0 < y j := by
  dsimp only
  have cap := recovery_mass_le h
  have bound := replacement_cost h cheap
  let a := H - mass cs (recovered cs H t u)
  constructor
  · have eq := addAt_price (w := fun _ => 1) (recovered cs H t u) i a uniq mem
    simp only [weighted,Nat.one_mul] at eq
    exact eq.trans (Nat.add_sub_of_le cap)
  · constructor
    · rw [addAt_price _ _ _ uniq mem]
      have discount := Nat.mul_le_mul_right a price
      rw [Nat.mul_assoc 2 d a] at discount
      rw [Nat.mul_assoc 4 d] at bound
      dsimp only [a] at discount
      omega
    · intro j pos
      by_cases eq : j = i
      · exact Or.inl eq
      · right
        simpa only [addAt,if_neg eq] using pos

end TopUp

private theorem equal_parts {f g : Vec C} (le : ∀ i, f i ≤ g i)
    (enough : mass cs g ≤ mass cs f) (k : C) (hk : k ∈ cs) : f k = g k := by
  induction cs with
  | nil => simp at hk
  | cons i cs ih =>
    have head := le i
    have tail : mass cs f ≤ mass cs g := mass_mono (fun j _ => le j)
    simp only [mass] at enough
    rcases List.mem_cons.mp hk with rfl | mem
    · omega
    · exact ih (by omega) mem

/-- No excess travel forces exact recovery on the measured coordinates. -/
theorem fixed (h : Split cs H t u) (base : mass cs (travel t u) ≤ 2*H)
    (i : C) (mem : i ∈ cs) : recovered cs H t u i = tip t i := by
  have bound := recovery h
  exact equal_parts (cs := cs) (below h) (by rw [h.full]; omega) i mem

def Rising : Trace C → Prop
  | start => True
  | step t x => Rising t ∧ ∀ i, tip t i ≤ x i

theorem rising_tv (h : Rising t) (i : C) : tv t i = tip t i := by
  induction t with
  | start => rfl
  | step t x ih =>
    have prior := ih h.1
    have le := h.2 i
    simp only [tv,tip] at prior le ⊢
    omega

/-- In particular, independent monotone schedules on the two inward
halves are fixed on the common frame. -/
theorem canonical (h : Split cs H t u) (left : Rising t) (right : Rising u)
    (i : C) (mem : i ∈ cs) : recovered cs H t u i = tip t i := by
  apply fixed h _ i mem
  unfold travel
  rw [mass_add,show tv t = tip t from funext (rising_tv left),
    show tv u = tip u from funext (rising_tv right),h.full,h.full_right]
  omega

/-- At every scale and every requested recovered mass m, go from
zero to (H,0), cross to (m,H−m) at full mass, then return to zero.
The strict positivity cutoff fails at equality when m = 0. -/
theorem sharp (H m : Nat) (small : m ≤ H) :
    ∃ t u : Trace Bool, Split [false,true] H t u ∧
      recovered [false,true] H t u false = m ∧ recovered [false,true] H t u true = 0 ∧
      mass [false,true] (recovered [false,true] H t u) = m ∧
      mass [false,true] (travel t u) + 2*m = 4*H := by
  let x : Vec Bool := fun i => if i then 0 else H
  let y : Vec Bool := fun i => if i then H-m else m
  let t := step start x
  let u := step (step start y) x
  refine ⟨t,u,⟨rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp [t,u,x,y,mass,peak,recovered,low,score,travel,tv,tip] <;> omega

/- Refinement for unequal prices. Drops are decreases of total mass,
not the generally larger sum of individual coordinate decreases. -/

def drops (cs : List C) : Trace C → Nat
  | start => 0
  | step t x => drops cs t + (mass cs (tip t) - mass cs x)

theorem peak_debt (cs : List C) (s : Trace C) :
    peak cs s ≤ mass cs (tip s) + drops cs s := by
  induction s with
  | start => simp [peak]
  | step s x ih =>
    change max (peak cs s) (mass cs x) ≤ mass cs x +
      (drops cs s + (mass cs (tip s) - mass cs x))
    omega

theorem prefix_cost {s : Trace C} (part : Initial s t) (cs : List C) (i : C) :
    drops cs s ≤ drops cs t ∧ 2 * tip s i ≤ tv t i + tip t i := by
  induction t with
  | start =>
    change s = start at part
    subst s
    simp [tip,tv]
  | step t x ih =>
    rw [Initial] at part
    rcases part with rfl | prev
    · have := (rise_account (step t x) i).2
      omega
    · have bound := ih prev
      change drops cs s ≤ drops cs t + (mass cs (tip t) - mass cs x) ∧
        2 * tip s i ≤ tv t i + (x i - tip t i) + (tip t i - x i) + x i
      omega

theorem any_frame (h : Split cs H t u) {s : Trace C} (part : Initial s t ∨ Initial s u)
    (i : C) : 2 * tip s i ≤ travel t u i := by
  have a := (rise_account t i).2
  have b := (rise_account u i).2
  have eq := congrFun h.join i
  unfold travel
  rcases part with left | right
  · have := (prefix_cost left cs i).2
    omega
  · have := (prefix_cost right cs i).2
    omega

theorem witness (cs : List C) (H : Nat) (t u : Trace C) (i : C) :
    ∃ s, (Initial s t ∨ Initial s u) ∧ recovered cs H t u i = score cs H s i := by
  obtain ⟨a,ha,ea⟩ := attained cs H t i
  obtain ⟨b,hb,eb⟩ := attained cs H u i
  unfold recovered
  by_cases le : low cs H t i ≤ low cs H u i
  · exact ⟨a,Or.inl ha,by omega⟩
  · exact ⟨b,Or.inr hb,by omega⟩

private theorem twice_le (cs : List C) {f v : Vec C} (h : ∀ i, 2 * f i ≤ v i) :
    2 * mass cs f ≤ mass cs v := by
  induction cs with
  | nil => simp [mass]
  | cons i cs ih =>
    have := h i
    simp only [mass]
    omega

/-- Single out coordinate k. The remaining coordinates pay at least
twice the missing mass, except for the total inward mass drops. -/
theorem others {k : C} (h : Split (k :: cs) H t u) :
    let y := recovered (k :: cs) H t u
    2 * (H - mass (k :: cs) y) ≤
      (mass cs (travel t u) - 2 * mass cs y) +
        2 * (drops (k :: cs) t + drops (k :: cs) u) := by
  obtain ⟨s,part,eq⟩ := witness (k :: cs) H t u k
  have debt := peak_debt (k :: cs) s
  have pay := twice_le cs (any_frame h part)
  have spend : drops (k :: cs) s ≤ drops (k :: cs) t + drops (k :: cs) u := by
    rcases part with left | right
    · have := (prefix_cost left (k :: cs) k).1
      omega
    · have := (prefix_cost right (k :: cs) k).1
      omega
  simp only [mass] at debt ⊢
  unfold score at eq
  omega

/- Station progress measured on a scale from zero to H. Read the
reverse half with the reflected carriage position H−q. The half-speed
mass drop bound uses the tent law, without affine interpolation. -/

def tent (H q : Nat) := 2 * min q (H-q)

def Compatible (cs : List C) (H : Nat) (q : Trace C → Nat) : Trace C → Prop
  | start => q start = 0
  | step t x => Compatible cs H q t ∧ q (step t x) ≤ H ∧
      mass cs x = tent H (q (step t x))

def carriage (q : Trace C → Nat) : Trace C → Nat
  | start => 0
  | step t x => carriage q t + (q (step t x) - q t) + (q t - q (step t x))

variable {q b : Trace C → Nat}

theorem tent_mass (legal : Compatible cs H q t) : mass cs (tip t) = tent H (q t) := by
  cases t with
  | start =>
    change q start = 0 at legal
    simp [tip,mass_zero,tent,legal]
  | step => exact legal.2.2

theorem drops_paid (legal : Compatible cs H q t) :
    2 * drops cs t + mass cs (tip t) ≤ 2 * carriage q t := by
  induction t with
  | start => simp [drops,tip,mass_zero,carriage]
  | step t x ih =>
    have prev := ih legal.1
    have prior := tent_mass legal.1
    have current := legal.2.2
    unfold tent at prior current
    change 2 * (drops cs t + (mass cs (tip t) - mass cs x)) + mass cs x ≤
      2 * (carriage q t + (q (step t x) - q t) + (q t - q (step t x)))
    omega

theorem carriage_budget (h : Split cs H t u) (front : Compatible cs H q t)
    (back : Compatible cs H b u) :
    H + (drops cs t + drops cs u) ≤ carriage q t + carriage b u := by
  have a := drops_paid front
  have c := drops_paid back
  rw [h.full] at a
  rw [h.full_right] at c
  omega

variable {k : C} {g p : Nat}

private theorem other_price (y v : Vec C) (enough : ∀ i, 2 * y i ≤ v i)
    (first : d ≤ w k) (rest : ∀ i ∈ cs, d+g ≤ w i) :
    2 * weighted (k :: cs) w y + d * mass (k :: cs) v +
      g * (mass cs v - 2 * mass cs y) ≤
      weighted (k :: cs) w v + 2 * (d * mass (k :: cs) y) := by
  have one := one_price first (enough k)
  have many := price_floor y v rest enough
  have split := congrArg (fun a => g*a) (Nat.add_sub_of_le (twice_le cs enough))
  simp only [Nat.mul_add,Nat.mul_left_comm g 2] at split
  simp only [Nat.add_mul,weighted] at many
  simp only [weighted,mass,Nat.mul_add d]
  omega

private theorem extra_price (h : Split (k :: cs) H t u)
    (first : d ≤ w k) (rest : ∀ i ∈ cs, d+g ≤ w i) :
    let y := recovered (k :: cs) H t u
    2 * weighted (k :: cs) w y + 4*d * (H - mass (k :: cs) y) +
      g * (mass cs (travel t u) - 2 * mass cs y) ≤ weighted (k :: cs) w (travel t u) := by
  have floor := other_price _ _ (travel_floor h) first rest
  have bound := Nat.mul_le_mul_left d (recovery h)
  rw [Nat.mul_add,Nat.mul_left_comm d 4,Nat.mul_left_comm d 2] at bound
  have sumH := congrArg (fun a => d*a) (Nat.add_sub_of_le (recovery_mass_le h))
  simp only [Nat.mul_add] at sumH
  dsimp only
  rw [Nat.mul_assoc 4 d]
  omega

private theorem pay_gap (g p : Nat) {lost reserve extra : Nat}
    (enough : 2*lost ≤ reserve + 2*extra) :
    min (2*g) p * lost ≤ g*reserve + p*extra := by
  let a := min (2*g) p
  have pay := Nat.mul_le_mul_left a enough
  rw [Nat.mul_left_comm a 2 lost,Nat.mul_add,Nat.mul_left_comm a 2 extra] at pay
  have left := Nat.mul_le_mul_right reserve (show a ≤ 2*g by dsimp only [a]; omega)
  have right := Nat.mul_le_mul_right extra (show a ≤ p by dsimp only [a]; omega)
  rw [Nat.mul_assoc 2 g] at left
  change a * lost ≤ _
  omega

def total (cs : List C) (w : Vec C) (p : Nat) (t u : Trace C)
    (q b : Trace C → Nat) : Nat :=
  weighted cs w (travel t u) + p * (carriage q t + carriage b u)

/-- The chosen label costs at least d, and every other label at least
d+g. The extra charge per unit of lost mass is min(2g,p), in addition
to 4d. The actual coefficient need not involve any rounding of p/2. -/
theorem refined (h : Split (k :: cs) H t u)
    (first : d ≤ w k) (rest : ∀ i ∈ cs, d+g ≤ w i)
    (front : Compatible (k :: cs) H q t) (back : Compatible (k :: cs) H b u) (p : Nat) :
    let y := recovered (k :: cs) H t u
    2 * weighted (k :: cs) w y + (4*d + min (2*g) p) * (H - mass (k :: cs) y) + p*H ≤
      total (k :: cs) w p t u q b := by
  have control := extra_price h first rest
  have carriageCost := Nat.mul_le_mul_left p (carriage_budget h front back)
  rw [Nat.mul_add] at carriageCost
  have bonus := pay_gap g p (others h)
  dsimp only [total] at control ⊢
  rw [Nat.add_mul]
  omega

theorem refined_normalize (h : Split (k :: cs) H t u)
    (first : d ≤ w k) (rest : ∀ i ∈ cs, d+g ≤ w i)
    (front : Compatible (k :: cs) H q t) (back : Compatible (k :: cs) H b u)
    (cutoff : total (k :: cs) w p t u q b < (4*d + min (2*g) p)*H + p*H) :
    let y := recovered (k :: cs) H t u
    0 < mass (k :: cs) y ∧ H * (2 * weighted (k :: cs) w y) ≤
      mass (k :: cs) y * (total (k :: cs) w p t u q b - p*H) := by
  have bound := refined h first rest front back p
  dsimp only at bound ⊢
  exact scale_bound (p := 4*d + min (2*g) p) (recovery_mass_le h) (by omega) (by omega)

/-- The raised price cutoff also works for topping up at a vertex.
Compatibility of its support with the face complex remains external. -/
theorem refined_replace [DecidableEq C] (h : Split (k :: cs) H t u)
    (first : d ≤ w k) (rest : ∀ i ∈ cs, d+g ≤ w i)
    (front : Compatible (k :: cs) H q t) (back : Compatible (k :: cs) H b u)
    (uniq : (k :: cs).Nodup) (i : C) (mem : i ∈ k :: cs)
    (price : 2*w i ≤ 4*d + min (2*g) p) :
    let y := recovered (k :: cs) H t u
    let z := addAt y i (H - mass (k :: cs) y)
    mass (k :: cs) z = H ∧
      2 * weighted (k :: cs) w z + p*H ≤ total (k :: cs) w p t u q b := by
  let y := recovered (k :: cs) H t u
  let a := H - mass (k :: cs) y
  constructor
  · have eq := addAt_price (w := fun _ => 1) y i a uniq mem
    simp only [weighted,Nat.one_mul] at eq
    exact eq.trans (Nat.add_sub_of_le (recovery_mass_le h))
  · have paid := refined h first rest front back p
    have discount := Nat.mul_le_mul_right a price
    rw [Nat.mul_assoc 2] at discount
    dsimp only [a,y] at paid discount ⊢
    rw [addAt_price _ _ _ uniq mem]
    omega

/- Sharpness at scale H=2, so the midpoint has progress 1. Both
examples use only frames of mass 0 or 2. The framewise conditions can
be interpolated along a single legal edge or along one vertex. -/

def prices (d g : Nat) : Vec Bool := fun i => if i then d+g else d

def progress (s : Trace Bool) : Nat :=
  if mass [false,true] (tip s) = 0 then 0 else 1

theorem sharp_cutoff (d g p : Nat) :
    ∃ t u : Trace Bool,
      Split [false,true] 2 t u ∧
      Compatible [false,true] 2 progress t ∧ Compatible [false,true] 2 progress u ∧
      mass [false,true] (recovered [false,true] 2 t u) = 0 ∧
      total [false,true] (prices d g) p t u progress progress =
        (4*d + min (2*g) p)*2 + p*2 := by
  let x : Vec Bool := fun i => if i then 0 else 2
  let y : Vec Bool := fun i => if i then 2 else 0
  let a := step start x
  by_cases changeLabel : 2*g ≤ p
  · -- Switch from the first to the second label at the peak.
    let b := step (step start y) x
    refine ⟨a,b,⟨rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [a,b,x,y,Compatible,tent,progress,total,prices,weighted,carriage,
      mass,peak,recovered,low,score,travel,tv,tip] <;> omega
  · -- Return to zero after the first peak and rise to it again.
    let b := step (step a (fun _ => 0)) x
    refine ⟨b,a,⟨rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [a,b,x,Compatible,tent,progress,total,prices,weighted,carriage,
      mass,peak,recovered,low,score,travel,tv,tip] <;> omega

end PeakRecovery
