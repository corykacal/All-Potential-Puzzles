prelude
import Init

/-!
Finite variation calculation from research/spaces/slider_persistence.md.
All quantities are natural numbers in one common unit. This also models
nonnegative rational data after clearing a common denominator. No claim
about compactness, continuous variation, or homotopy is made here.
-/

namespace SliderRecovery

variable {C : Type} {cs : List C} {r : Nat}

def mass : List C → (C → Nat) → Nat
  | [], _ => 0
  | c :: rest, f => f c + mass rest f

theorem aggregate (cs : List C) (a b lo tv : C → Nat)
    (scalar : ∀ c ∈ cs, a c + b c ≤ 2 * lo c + tv c) :
    mass cs a + mass cs b ≤ 2 * mass cs lo + mass cs tv := by
  induction cs with
  | nil => simp [mass]
  | cons c rest ih =>
    have head := scalar c (by simp)
    have tail := ih (fun k h => scalar k (List.mem_cons_of_mem _ h))
    simp only [mass]
    omega

theorem positive (f : C → Nat) (h : 0 < mass cs f) : ∃ c ∈ cs, 0 < f c := by
  induction cs with
  | nil => simp [mass] at h
  | cons c rest ih =>
    by_cases hit : 0 < f c
    · exact ⟨c,by simp,hit⟩
    · rw [mass] at h
      obtain ⟨k,hk,pos⟩ := ih (by omega)
      exact ⟨k,List.mem_cons_of_mem _ hk,pos⟩

/-- A strict excess of the combined endpoint masses suffices. The
premises themselves exclude an empty list of coordinates. -/
theorem extract (a b lo tv : C → Nat)
    (scalar : ∀ c ∈ cs, a c + b c ≤ 2 * lo c + tv c)
    (excess : mass cs tv < mass cs a + mass cs b) :
    ∃ c ∈ cs, 0 < lo c := by
  have bound := aggregate cs a b lo tv scalar
  exact positive lo (by omega)

theorem survive (a b lo tv : C → Nat)
    (scalar : ∀ c ∈ cs, a c + b c ≤ 2 * lo c + tv c)
    (budget : mass cs tv ≤ 2*r)
    (first : r < mass cs a) (last : r < mass cs b) :
    ∃ c ∈ cs, 0 < lo c :=
  extract a b lo tv scalar (by omega)

/- A finite sample is a first vector followed by any list of later
vectors, including the possibility of just one hit. -/

def finish : (C → Nat) → List (C → Nat) → (C → Nat)
  | x, [] => x
  | _, y :: ys => finish y ys

def low : (C → Nat) → List (C → Nat) → C → Nat
  | x, [], c => x c
  | x, y :: ys, c => min (x c) (low y ys c)

def variation : (C → Nat) → List (C → Nat) → C → Nat
  | _, [], _ => 0
  | x, y :: ys, c => (x c - y c) + (y c - x c) + variation y ys c

theorem lowHead (x : C → Nat) (xs : List (C → Nat)) (c : C) :
    low x xs c ≤ x c := by
  cases xs <;> simp only [low] <;> omega

theorem lowLe (x : C → Nat) (xs : List (C → Nat)) (c : C)
    {z : C → Nat} (mem : z ∈ x :: xs) : low x xs c ≤ z c := by
  induction xs generalizing x with
  | nil =>
    have eq := List.mem_singleton.mp mem
    rw [eq,low]
    exact Nat.le_refl _
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact lowHead _ _ _
    · have bound := ih y tail
      rw [low]
      omega

theorem attained (x : C → Nat) (xs : List (C → Nat)) (c : C) :
    ∃ z ∈ x :: xs, low x xs c = z c := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨z,hz,eq⟩ := ih y
    rw [low]
    by_cases h : x c ≤ low y ys c
    · exact ⟨x,by simp,by omega⟩
    · exact ⟨z,List.mem_cons_of_mem _ hz,by omega⟩

/-- The absolute increments already pay for going down to the
coordinate minimum and back up to the final value. -/
theorem scalar (x : C → Nat) (xs : List (C → Nat)) (c : C) :
    x c + finish x xs c ≤ 2 * low x xs c + variation x xs c := by
  induction xs generalizing x with
  | nil => simp only [finish,low,variation]; omega
  | cons y ys ih =>
    have tail := ih y
    have head := lowHead y ys c
    rw [finish,low,variation]
    omega

theorem samples (x : C → Nat) (xs : List (C → Nat))
    (budget : mass cs (variation x xs) ≤ 2*r)
    (first : r < mass cs x) (last : r < mass cs (finish x xs)) :
    ∃ c ∈ cs, 0 < low x xs c ∧ ∀ z ∈ x :: xs, 0 < z c := by
  obtain ⟨c,hc,pos⟩ := survive x (finish x xs) (low x xs) (variation x xs)
    (fun k _ => scalar x xs k) budget first last
  exact ⟨c,hc,pos,fun _ mem => Nat.lt_of_lt_of_le pos (lowLe x xs c mem)⟩

def score {T : Type} (v : T → C → Nat) (p : T → Nat) (t : T) (c : C) :=
  v t c + p t

/-- Include arbitrary additional sampled times. Exactly the hit values
occur at zero penalty. The coordinate minima over all penalized samples
have positive mass and are bounded by each hit coordinatewise. -/
theorem recovery {T : Type} (v : T → C → Nat) (p : T → Nat) (t : T) (ts : List T)
    (x : C → Nat) (xs : List (C → Nat))
    (hits : ∀ z, z ∈ x :: xs ↔ ∃ u ∈ t :: ts, p u = 0 ∧ v u = z)
    (budget : mass cs (variation x xs) ≤ 2*r)
    (first : r < mass cs x) (last : r < mass cs (finish x xs)) :
    let V := low (score v p t) (ts.map (score v p))
    (∃ c ∈ cs, 0 < V c) ∧ ∀ c, ∀ z ∈ x :: xs, V c ≤ z c := by
  obtain ⟨c,hc,_,alive⟩ := samples x xs budget first last
  constructor
  · refine ⟨c,hc,?_⟩
    obtain ⟨y,mem,eq⟩ := attained (score v p t) (ts.map (score v p)) c
    change y ∈ (t :: ts).map (score v p) at mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    rw [eq,score]
    by_cases hp : p u = 0
    · have pos := alive (v u) ((hits _).mpr ⟨u,hu,hp,rfl⟩)
      omega
    · omega
  · intro k z hz
    obtain ⟨u,hu,hp,rfl⟩ := (hits z).mp hz
    have mem : score v p u ∈ (t :: ts).map (score v p) :=
      List.mem_map.mpr ⟨u,hu,rfl⟩
    have h := lowLe (score v p t) (ts.map (score v p)) k mem
    rw [score,hp,Nat.add_zero] at h
    exact h

/-- Equality can fail at every scale. The same mass r moves between
disjoint coordinates over two hits. -/
theorem sharp (r : Nat) :
    ∃ x y : Bool → Nat, mass [false,true] x = r ∧ mass [false,true] y = r ∧
      mass [false,true] (variation x [y]) = 2*r ∧ ∀ c, low x [y] c = 0 := by
  refine ⟨fun c => if c then r else 0,fun c => if c then 0 else r,?_,?_,?_,?_⟩
  · simp [mass]
  · simp [mass]
  · simp [mass,variation] <;> omega
  · intro c
    cases c <;> simp [low]

end SliderRecovery
