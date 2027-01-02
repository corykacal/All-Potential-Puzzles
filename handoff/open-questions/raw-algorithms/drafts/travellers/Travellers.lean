-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# One traveller among counting turnstiles

A counting turnstile is a passage between two places. It may be passed at most `up` net times
in one direction and at most `down` net times in the other. Turnstiles are joined at their ends
into a network and one traveller walks through it. The network has two outside doors.

Main results.
* `cut_rule`: the network behaves as the turnstile `(P, Q)` exactly when `P` and `Q` are its
  smallest cuts. The walk of the traveller is itself the augmenting path of a maximum flow.
* `simulable_iff`: a box of turnstile types builds `(P, Q)` exactly when `(P, Q)` is the
  coordinatewise minimum of two sums of types, each used in either direction.
* `toggle_divides`: the turnstile with `k` passes builds the one with `m` passes iff `k` divides `m`.
* `square_independent`: the types `(i+1, (i+1)^2)` are independent. None is built from all others.
* `no_list_of_boxes`: no list indexed by the natural numbers contains all closed boxes of types.
* `no_endless_passage`: lanes with stops never join two different places for good.
* `least_copies`: with turnstiles of one pass the turnstile `(P, Q)` needs exactly `P + Q` copies.
* `no_remote_control`: if using a passage changes only that passage, then a traveller who starts
  at `a` can change whether `d` is reachable from `c` only if it could itself have gone to `d`.
-/

namespace Travellers

/-! ## Networks and walks -/

structure Net (V : Type) where
  size : Nat
  tail : Nat → V
  head : Nat → V
  up : Nat → Nat
  down : Nat → Nat

/-- Net number of passes of every turnstile, counted from tail to head. -/
abbrev State := Nat → Int

def start : State := fun _ => 0

def bump (f : State) (i : Nat) (d : Int) : State := fun j => if j = i then f j + d else f j

/-- One pass of the traveller through one turnstile. -/
inductive Step {V : Type} (N : Net V) : V → State → V → State → Prop
  | fwd (i : Nat) (f : State) : i < N.size → f i < N.up i →
      Step N (N.tail i) f (N.head i) (bump f i 1)
  | bwd (i : Nat) (f : State) : i < N.size → -(N.down i : Int) < f i →
      Step N (N.head i) f (N.tail i) (bump f i (-1))

/-- A hidden walk of any length inside the network. -/
inductive Walk {V : Type} (N : Net V) (s : V) (f : State) : V → State → Prop
  | refl : Walk N s f s f
  | tail {x g y h} : Walk N s f x g → Step N x g y h → Walk N s f y h

/-- The two outside doors. `true` is the entrance, `false` the exit. -/
def door {V : Type} (a b : V) (p : Bool) : V := if p then a else b

/-- A play seen from outside: a list of visits, each entering at one door and leaving at one. -/
inductive Plays {V : Type} (N : Net V) (a b : V) : State → List (Bool × Bool) → State → Prop
  | nil (f) : Plays N a b f [] f
  | cons {f g h p q w} : Walk N (door a b p) f (door a b q) g → Plays N a b g w h →
      Plays N a b f ((p, q) :: w) h

/-- The plays of a single turnstile `(P, Q)` after `v` net passes. -/
def Counts (P Q : Nat) : Int → List (Bool × Bool) → Prop
  | _, [] => True
  | v, (true, false) :: w => v < P ∧ Counts P Q (v + 1) w
  | v, (false, true) :: w => -(Q : Int) < v ∧ Counts P Q (v - 1) w
  | v, (true, true) :: w => Counts P Q v w
  | v, (false, false) :: w => Counts P Q v w

/-- The network stands in for the turnstile `(P, Q)`: the same plays are legal. -/
def Simulates {V : Type} (N : Net V) (a b : V) (P Q : Nat) : Prop :=
  ∀ w, (∃ g, Plays N a b start w g) ↔ Counts P Q 0 w

/-! ## Flow across a set of places -/

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumTo n g + g n

theorem sumTo_congr {n : Nat} {g h : Nat → Int} (e : ∀ i, i < n → g i = h i) :
    sumTo n g = sumTo n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => e i (by omega)), e n (by omega)]

theorem sumTo_le {n : Nat} {g h : Nat → Int} (e : ∀ i, i < n → g i ≤ h i) :
    sumTo n g ≤ sumTo n h := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [sumTo]
    have h1 := ih (fun i hi => e i (by omega))
    have h2 := e n (by omega)
    omega

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; rfl

theorem sumTo_neg (n : Nat) (g : Nat → Int) : sumTo n (fun i => -g i) = -sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

/-- Changing one term changes the sum by as much. -/
theorem sumTo_bump {n i : Nat} (hi : i < n) (g h : Nat → Int) (d : Int)
    (same : ∀ j, j ≠ i → h j = g j) (at_i : h i = g i + d) : sumTo n h = sumTo n g + d := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases e : i = n
    · subst e
      have : sumTo i h = sumTo i g := sumTo_congr (fun j hj => same j (by omega))
      rw [this, at_i]; omega
    · rw [ih (by omega), same n (fun h => e h.symm)]; omega

open Classical in
/-- Membership as a number. -/
noncomputable def chi {V : Type} (X : V → Prop) (v : V) : Int := if X v then 1 else 0

theorem chi_in {V : Type} {X : V → Prop} {v : V} (h : X v) : chi X v = 1 := by simp [chi, h]
theorem chi_out {V : Type} {X : V → Prop} {v : V} (h : ¬ X v) : chi X v = 0 := by simp [chi, h]

/-- Net passes that leave the set `X`. -/
noncomputable def flow {V : Type} (N : Net V) (X : V → Prop) (f : State) : Int :=
  sumTo N.size (fun i => f i * (chi X (N.tail i) - chi X (N.head i)))

/-- Most net passes that can leave `X`. -/
noncomputable def cap {V : Type} (N : Net V) (X : V → Prop) : Int :=
  sumTo N.size (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
    else if chi X (N.tail i) = 1 then (N.up i : Int) else (N.down i : Int))

/-- Most net passes that can enter `X`. -/
noncomputable def capIn {V : Type} (N : Net V) (X : V → Prop) : Int :=
  sumTo N.size (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
    else if chi X (N.tail i) = 1 then (N.down i : Int) else (N.up i : Int))

theorem chi_cases {V : Type} (X : V → Prop) (v : V) : chi X v = 1 ∧ X v ∨ chi X v = 0 ∧ ¬ X v := by
  by_cases h : X v
  · exact Or.inl ⟨chi_in h, h⟩
  · exact Or.inr ⟨chi_out h, h⟩

theorem step_flow {V : Type} {N : Net V} (X : V → Prop) {x y : V} {f g : State}
    (s : Step N x f y g) : flow N X g = flow N X f + (chi X x - chi X y) := by
  cases s with
  | fwd i _ hi _ =>
    refine sumTo_bump hi _ _ _ (fun j hj => by simp [bump, hj]) ?_
    simp only [bump, if_true, Int.add_mul]; omega
  | bwd i _ hi _ =>
    refine sumTo_bump hi _ _ _ (fun j hj => by simp [bump, hj]) ?_
    simp only [bump, if_true, Int.add_mul]; omega

theorem walk_flow {V : Type} {N : Net V} (X : V → Prop) {x y : V} {f g : State}
    (w : Walk N x f y g) : flow N X g = flow N X f + (chi X x - chi X y) := by
  induction w with
  | refl => omega
  | tail _ s ih => rw [step_flow X s, ih]; omega

/-- Every turnstile is within its stops. -/
def Within {V : Type} (N : Net V) (f : State) : Prop :=
  ∀ i, i < N.size → -(N.down i : Int) ≤ f i ∧ f i ≤ N.up i

theorem within_start {V : Type} (N : Net V) : Within N start := by
  intro i _; simp only [start]; omega

theorem step_within {V : Type} {N : Net V} {x y : V} {f g : State} (s : Step N x f y g)
    (h : Within N f) : Within N g := by
  cases s with
  | fwd i _ _ hu =>
    intro j hj; have := h j hj
    by_cases e : j = i
    · subst e; simp only [bump, if_true]; omega
    · simp only [bump, e, if_false]; exact this
  | bwd i _ _ hu =>
    intro j hj; have := h j hj
    by_cases e : j = i
    · subst e; simp only [bump, if_true]; omega
    · simp only [bump, e, if_false]; exact this

theorem walk_within {V : Type} {N : Net V} {x y : V} {f g : State} (w : Walk N x f y g)
    (h : Within N f) : Within N g := by
  induction w with
  | refl => exact h
  | tail _ s ih => exact step_within s ih

theorem flow_le_cap {V : Type} {N : Net V} (X : V → Prop) {f : State} (h : Within N f) :
    flow N X f ≤ cap N X := by
  refine sumTo_le (fun i hi => ?_)
  have b := h i hi
  rcases chi_cases X (N.tail i) with ⟨t, _⟩ | ⟨t, _⟩ <;>
  rcases chi_cases X (N.head i) with ⟨u, _⟩ | ⟨u, _⟩ <;> simp [t, u] <;> omega

theorem neg_capIn_le_flow {V : Type} {N : Net V} (X : V → Prop) {f : State} (h : Within N f) :
    -capIn N X ≤ flow N X f := by
  unfold capIn flow
  rw [← sumTo_neg]
  refine sumTo_le (fun i hi => ?_)
  have b := h i hi
  rcases chi_cases X (N.tail i) with ⟨t, _⟩ | ⟨t, _⟩ <;>
  rcases chi_cases X (N.head i) with ⟨u, _⟩ | ⟨u, _⟩ <;> simp [t, u] <;> omega

/-! ## A blocked traveller sees a full cut -/

/-- The places the traveller can reach from `s` in state `f`. -/
def Reach {V : Type} (N : Net V) (s : V) (f : State) (x : V) : Prop := ∃ g, Walk N s f x g

/-- A walk changes only turnstiles with both ends within reach. -/
theorem walk_same {V : Type} {N : Net V} {s x : V} {f g : State} (w : Walk N s f x g) (i : Nat)
    (h : ¬ (Reach N s f (N.tail i) ∧ Reach N s f (N.head i))) : g i = f i := by
  induction w with
  | refl => rfl
  | @tail x g y k w st ih =>
    cases st with
    | fwd j _ hj hu =>
      by_cases e : i = j
      · subst e; exact absurd ⟨⟨_, w⟩, ⟨_, Walk.tail w (Step.fwd i _ hj hu)⟩⟩ h
      · simp only [bump, e, if_false]; exact ih
    | bwd j _ hj hu =>
      by_cases e : i = j
      · subst e; exact absurd ⟨⟨_, Walk.tail w (Step.bwd i _ hj hu)⟩, ⟨_, w⟩⟩ h
      · simp only [bump, e, if_false]; exact ih

/-- The set within reach has every turnstile on its border at the stop. -/
theorem blocked_cut {V : Type} {N : Net V} (s : V) {f : State} (h : Within N f) :
    flow N (Reach N s f) f = cap N (Reach N s f) := by
  refine sumTo_congr (fun i hi => ?_)
  have b := h i hi
  rcases chi_cases (Reach N s f) (N.tail i) with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
  rcases chi_cases (Reach N s f) (N.head i) with ⟨u, hu⟩ | ⟨u, hu⟩ <;> simp [t, u]
  · obtain ⟨g, w⟩ := ht
    have e := walk_same w i (fun c => hu c.2)
    by_cases lt : g i < N.up i
    · exact absurd ⟨_, Walk.tail w (Step.fwd i _ hi lt)⟩ hu
    · omega
  · obtain ⟨g, w⟩ := hu
    have e := walk_same w i (fun c => ht c.1)
    by_cases lt : -(N.down i : Int) < g i
    · exact absurd ⟨_, Walk.tail w (Step.bwd i _ hi lt)⟩ ht
    · omega

/-! ## The cut rule -/

/-- Net passes of a play. -/
def net : List (Bool × Bool) → Int
  | [] => 0
  | (true, false) :: w => 1 + net w
  | (false, true) :: w => -1 + net w
  | (true, true) :: w => net w
  | (false, false) :: w => net w

theorem plays_flow {V : Type} {N : Net V} {a b : V} {X : V → Prop} (ha : X a) (hb : ¬ X b)
    {f g : State} {w} (p : Plays N a b f w g) : flow N X g = flow N X f + net w := by
  induction p with
  | nil => simp [net]
  | @cons f g h p q w wk _ ih =>
    rw [ih, walk_flow X wk]
    cases p <;> cases q <;> simp [door, net, chi_in ha, chi_out hb] <;> omega

theorem plays_within {V : Type} {N : Net V} {a b : V} {f g : State} {w}
    (p : Plays N a b f w g) (h : Within N f) : Within N g := by
  induction p with
  | nil => exact h
  | cons wk _ ih => exact ih (walk_within wk h)

theorem plays_snoc {V : Type} {N : Net V} {a b : V} {f g h : State} {w p q}
    (pl : Plays N a b f w g) (wk : Walk N (door a b p) g (door a b q) h) :
    Plays N a b f (w ++ [(p, q)]) h := by
  induction pl with
  | nil => exact Plays.cons wk (Plays.nil _)
  | cons w1 _ ih => exact Plays.cons w1 (ih wk)

theorem flow_start {V : Type} (N : Net V) (X : V → Prop) : flow N X start = 0 := by
  have : flow N X start = sumTo N.size (fun _ => 0) :=
    sumTo_congr (fun i _ => by simp [start])
  rw [this, sumTo_zero]

/-- `P` is the least cut out of the entrance and `Q` the least cut into it. -/
def LeastCuts {V : Type} (N : Net V) (a b : V) (P Q : Nat) : Prop :=
  (∀ X : V → Prop, X a → ¬ X b → (P : Int) ≤ cap N X ∧ (Q : Int) ≤ capIn N X) ∧
  (∃ X : V → Prop, X a ∧ ¬ X b ∧ cap N X = P) ∧
  (∃ X : V → Prop, X a ∧ ¬ X b ∧ capIn N X = Q)

theorem counts_up (P Q n : Nat) (v : Int) (h : v + n ≤ P) :
    Counts P Q v (List.replicate n (true, false)) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, Counts]
    exact ⟨by omega, ih _ (by omega)⟩

theorem counts_up_over (P Q n : Nat) (v : Int) (h : v + n = P) :
    ¬ Counts P Q v (List.replicate n (true, false) ++ [(true, false)]) := by
  induction n generalizing v with
  | zero => simp only [List.replicate, List.nil_append, Counts]; omega
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, Counts]
    exact fun c => ih _ (by omega) c.2

theorem counts_down (P Q n : Nat) (v : Int) (h : -(Q : Int) ≤ v - n) :
    Counts P Q v (List.replicate n (false, true)) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, Counts]
    exact ⟨by omega, ih _ (by omega)⟩

theorem counts_down_over (P Q n : Nat) (v : Int) (h : v - n = -(Q : Int)) :
    ¬ Counts P Q v (List.replicate n (false, true) ++ [(false, true)]) := by
  induction n generalizing v with
  | zero => simp only [List.replicate, List.nil_append, Counts]; omega
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, Counts]
    exact fun c => ih _ (by omega) c.2

theorem net_up (n : Nat) : net (List.replicate n (true, false)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, net, ih]; omega

theorem net_down (n : Nat) : net (List.replicate n (false, true)) = -(n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, net, ih]; omega

/-- Entering `X` is leaving its complement. -/
theorem cap_compl {V : Type} (N : Net V) (X : V → Prop) :
    cap N (fun v => ¬ X v) = capIn N X ∧ capIn N (fun v => ¬ X v) = cap N X := by
  constructor <;> refine sumTo_congr (fun i _ => ?_) <;>
  by_cases t : X (N.tail i) <;> by_cases u : X (N.head i) <;> simp [chi, t, u]

theorem flow_compl {V : Type} (N : Net V) (X : V → Prop) (f : State) :
    flow N (fun v => ¬ X v) f = -flow N X f := by
  unfold flow
  rw [← sumTo_neg]
  refine sumTo_congr (fun i _ => ?_)
  by_cases t : X (N.tail i) <;> by_cases u : X (N.head i) <;> simp [chi, t, u]

/-- **A door is open exactly while the count is below the least cut**, in every state the
traveller can leave behind. Hidden walks never spoil the network. -/
theorem door_open {V : Type} {N : Net V} {a b : V} {P Q : Nat} (c : LeastCuts N a b P Q)
    {w : List (Bool × Bool)} {f : State} (pl : Plays N a b start w f) :
    ((∃ g, Walk N a f b g) ↔ net w < P) ∧ ((∃ g, Walk N b f a g) ↔ -(Q : Int) < net w) := by
  have inside := plays_within pl (within_start N)
  have fl : ∀ X : V → Prop, X a → ¬ X b → flow N X f = net w := fun X ha hb => by
    rw [plays_flow ha hb pl, flow_start]; omega
  constructor
  · constructor
    · rintro ⟨g, wk⟩
      obtain ⟨X, ha, hb, e⟩ := c.2.1
      have h1 := flow_le_cap X (walk_within wk inside)
      rw [walk_flow X wk, fl X ha hb, chi_in ha, chi_out hb, e] at h1
      omega
    · intro lt
      apply Classical.byContradiction
      intro no
      have ha : Reach N a f a := ⟨f, Walk.refl⟩
      have h1 := blocked_cut a inside
      have h2 := (c.1 (Reach N a f) ha no).1
      rw [fl _ ha no] at h1
      omega
  · constructor
    · rintro ⟨g, wk⟩
      obtain ⟨X, ha, hb, e⟩ := c.2.2
      have h1 := neg_capIn_le_flow X (walk_within wk inside)
      rw [walk_flow X wk, fl X ha hb, chi_in ha, chi_out hb, e] at h1
      omega
    · intro lt
      apply Classical.byContradiction
      intro no
      have hb : Reach N b f b := ⟨f, Walk.refl⟩
      have h1 := blocked_cut b inside
      have h2 := (c.1 (fun v => ¬ Reach N b f v) no (fun h => h hb)).2
      rw [(cap_compl N _).2] at h2
      have h3 := fl (fun v => ¬ Reach N b f v) no (fun h => h hb)
      rw [flow_compl] at h3
      omega

theorem counts_iff {V : Type} {N : Net V} {a b : V} {P Q : Nat} (c : LeastCuts N a b P Q)
    (w : List (Bool × Bool)) : ∀ (u : List (Bool × Bool)) (f : State), Plays N a b start u f →
      ((∃ g, Plays N a b f w g) ↔ Counts P Q (net u) w) := by
  have net_snoc : ∀ (u : List (Bool × Bool)) p, net (u ++ [p]) = net u + net [p] := by
    intro u p
    induction u with
    | nil => simp [net]
    | cons q u ih =>
      obtain ⟨q1, q2⟩ := q
      have e : ((q1, q2) :: u) ++ [p] = (q1, q2) :: (u ++ [p]) := rfl
      rw [e]
      generalize u ++ [p] = z at ih
      generalize net [p] = d at ih
      cases q1 <;> cases q2 <;> simp only [net, ih] <;> omega
  induction w with
  | nil => intro u f _; exact ⟨fun _ => trivial, fun _ => ⟨f, Plays.nil f⟩⟩
  | cons r w ih =>
    intro u f pu
    obtain ⟨p, q⟩ := r
    have key : (∃ g, Plays N a b f ((p, q) :: w) g) ↔
        (∃ h, Walk N (door a b p) f (door a b q) h) ∧ Counts P Q (net (u ++ [(p, q)])) w := by
      constructor
      · rintro ⟨g, pl⟩
        cases pl with
        | cons wk rest => exact ⟨⟨_, wk⟩, (ih _ _ (plays_snoc pu wk)).1 ⟨g, rest⟩⟩
      · rintro ⟨⟨h, wk⟩, ct⟩
        obtain ⟨g, rest⟩ := (ih _ _ (plays_snoc pu wk)).2 ct
        exact ⟨g, Plays.cons wk rest⟩
    rw [key, net_snoc]
    have op := door_open c pu
    cases p <;> cases q
    · simp only [Counts, net, Int.add_zero]
      exact ⟨fun h => h.2, fun h => ⟨⟨f, Walk.refl⟩, h⟩⟩
    · simp only [Counts, net, Int.add_zero, ← Int.sub_eq_add_neg]
      exact and_congr_left (fun _ => op.2)
    · simp only [Counts, net, Int.add_zero]
      exact and_congr_left (fun _ => op.1)
    · simp only [Counts, net, Int.add_zero]
      exact ⟨fun h => h.2, fun h => ⟨⟨f, Walk.refl⟩, h⟩⟩

/-- **The cut rule.** A network stands in for the turnstile `(P, Q)` exactly when its least cuts
are `P` and `Q`. -/
theorem cut_rule {V : Type} (N : Net V) (a b : V) (P Q : Nat) :
    Simulates N a b P Q ↔ LeastCuts N a b P Q := by
  constructor
  · intro sim
    obtain ⟨f, pf⟩ := (sim _).2 (counts_up P Q P 0 (by omega))
    obtain ⟨g, pg⟩ := (sim _).2 (counts_down P Q Q 0 (by omega))
    have wf := plays_within pf (within_start N)
    have wg := plays_within pg (within_start N)
    have shut : ¬ Reach N a f b := by
      rintro ⟨h, wk⟩
      exact counts_up_over P Q P 0 (by omega) ((sim _).1 ⟨h, plays_snoc (p := true) (q := false) pf wk⟩)
    have shut' : ¬ Reach N b g a := by
      rintro ⟨h, wk⟩
      exact counts_down_over P Q Q 0 (by omega)
        ((sim _).1 ⟨h, plays_snoc (p := false) (q := true) pg wk⟩)
    have ff : ∀ X : V → Prop, X a → ¬ X b → flow N X f = P := fun X ha hb => by
      rw [plays_flow ha hb pf, flow_start, net_up]; omega
    have fg : ∀ X : V → Prop, X a → ¬ X b → flow N X g = -(Q : Int) := fun X ha hb => by
      rw [plays_flow ha hb pg, flow_start, net_down]; omega
    refine ⟨fun X ha hb => ⟨?_, ?_⟩, ⟨Reach N a f, ⟨f, Walk.refl⟩, shut, ?_⟩,
      ⟨fun v => ¬ Reach N b g v, shut', fun h => h ⟨g, Walk.refl⟩, ?_⟩⟩
    · rw [← ff X ha hb]; exact flow_le_cap X wf
    · have := neg_capIn_le_flow X wg
      rw [fg X ha hb] at this; omega
    · rw [← blocked_cut a wf, ff _ ⟨f, Walk.refl⟩ shut]
    · rw [(cap_compl N _).2, ← blocked_cut b wg]
      have := fg (fun v => ¬ Reach N b g v) shut' (fun h => h ⟨g, Walk.refl⟩)
      rw [flow_compl] at this; omega
  · intro c w
    exact counts_iff c w [] start (Plays.nil _)

/-- **No endless passage.** If every lane has stops, the lead of the trips from `a` to `b` over the
trips back never exceeds the stops of the lanes that touch `a`, unless `a` and `b` are the same
place. Locks between the lanes only forbid plays, so the bound holds for interlocked lanes too. -/
theorem no_endless_passage {V : Type} {N : Net V} {a b : V} (ne : a ≠ b)
    {w : List (Bool × Bool)} {f : State} (pl : Plays N a b start w f) :
    net w ≤ cap N (fun v => v = a) := by
  have h := flow_le_cap (fun v => v = a) (plays_within pl (within_start N))
  have e := plays_flow (X := fun v => v = a) rfl (fun e => ne e.symm) pl
  rw [flow_start] at e
  omega

/-! ## What a box of turnstile types can build -/

/-- A box of types, unlimited supply of each. -/
abbrev Box := Nat → Nat → Prop

/-- The network uses only types of the box. A turnstile may be mounted either way round. -/
def Uses {V : Type} (S : Box) (N : Net V) : Prop :=
  ∀ i, i < N.size → S (N.up i) (N.down i) ∨ S (N.down i) (N.up i)

/-- Some finite network over the box stands in for the turnstile `(P, Q)`. -/
def Builds (S : Box) (P Q : Nat) : Prop :=
  ∃ (V : Type) (N : Net V) (a b : V), Uses S N ∧ Simulates N a b P Q

/-- Sums of types of the box, each in either direction. -/
inductive Sum (S : Box) : Nat → Nat → Prop
  | zero : Sum S 0 0
  | one {x y p q} : Sum S x y → S p q → Sum S (x + p) (y + q)
  | two {x y p q} : Sum S x y → S p q → Sum S (x + q) (y + p)

theorem Sum.symm {S : Box} {x y : Nat} (h : Sum S x y) : Sum S y x := by
  induction h with
  | zero => exact Sum.zero
  | one _ s ih => exact Sum.two ih s
  | two _ s ih => exact Sum.one ih s

/-- Every cut is a sum of types. -/
theorem cut_sum {V : Type} {S : Box} {N : Net V} (X : V → Prop) (u : Uses S N) :
    ∃ x y, Sum S x y ∧ cap N X = (x : Nat) ∧ capIn N X = (y : Nat) := by
  unfold cap capIn
  have : ∀ n, n ≤ N.size → ∃ x y, Sum S x y ∧
      sumTo n (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
        else if chi X (N.tail i) = 1 then (N.up i : Int) else (N.down i : Int)) = (x : Nat) ∧
      sumTo n (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
        else if chi X (N.tail i) = 1 then (N.down i : Int) else (N.up i : Int)) = (y : Nat) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, 0, Sum.zero, rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, y, s, ex, ey⟩ := ih (by omega)
      simp only [sumTo, ex, ey]
      by_cases e : chi X (N.tail n) = chi X (N.head n)
      · exact ⟨x, y, s, by simp [e], by simp [e]⟩
      · by_cases o : chi X (N.tail n) = 1
        · simp only [e, o, if_true, if_false]
          rw [o] at e
          simp only [e, if_false]
          refine ⟨x + N.up n, y + N.down n, ?_, by omega, by omega⟩
          rcases u n (by omega) with h | h
          · exact Sum.one s h
          · exact Sum.two s h
        · simp only [e, o, if_false]
          refine ⟨x + N.down n, y + N.up n, ?_, by omega, by omega⟩
          rcases u n (by omega) with h | h
          · exact Sum.two s h
          · exact Sum.one s h
  exact this N.size (Nat.le_refl _)

/-- A sum is a bundle of parallel turnstiles. -/
theorem bundle {S : Box} {x y : Nat} (h : Sum S x y) : ∃ (n : Nat) (p q : Nat → Nat),
    (∀ i, i < n → S (p i) (q i) ∨ S (q i) (p i)) ∧
    sumTo n (fun i => (p i : Int)) = x ∧ sumTo n (fun i => (q i : Int)) = y := by
  have grow : ∀ {x y : Nat} (c d : Nat), (S c d ∨ S d c) →
      (∃ (n : Nat) (p q : Nat → Nat), (∀ i, i < n → S (p i) (q i) ∨ S (q i) (p i)) ∧
        sumTo n (fun i => (p i : Int)) = x ∧ sumTo n (fun i => (q i : Int)) = y) →
      (∃ (n : Nat) (p q : Nat → Nat), (∀ i, i < n → S (p i) (q i) ∨ S (q i) (p i)) ∧
        sumTo n (fun i => (p i : Int)) = ((x + c : Nat) : Int) ∧
        sumTo n (fun i => (q i : Int)) = ((y + d : Nat) : Int)) := by
    rintro x y c d s ⟨n, p, q, u, hp, hq⟩
    refine ⟨n + 1, fun i => if i = n then c else p i, fun i => if i = n then d else q i, ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = n
      · simpa [e] using s
      · simpa [e] using u i (by omega)
    · simp only [sumTo, if_true]
      rw [sumTo_congr (h := fun i => (p i : Int)) (fun i hi => by simp [Nat.ne_of_lt hi]), hp]
      omega
    · simp only [sumTo, if_true]
      rw [sumTo_congr (h := fun i => (q i : Int)) (fun i hi => by simp [Nat.ne_of_lt hi]), hq]
      omega
  induction h with
  | zero => exact ⟨0, fun _ => 0, fun _ => 0, fun i hi => by omega, rfl, rfl⟩
  | one _ s ih => exact grow _ _ (Or.inl s) ih
  | two _ s ih => exact grow _ _ (Or.inr s) ih

theorem sumTo_append (n m : Nat) (g h : Nat → Int) :
    sumTo (n + m) (fun i => if i < n then g i else h (i - n)) = sumTo n g + sumTo m h := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, sumTo, Int.add_zero]
    exact sumTo_congr (fun i hi => by simp [hi])
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [sumTo, ih, Nat.not_lt.2 (Nat.le_add_right n m), if_false, Nat.add_sub_cancel_left]
    omega

/-- Two bundles one after the other through a middle place. -/
def twoBundles (n m : Nat) (p q r s : Nat → Nat) : Net Nat where
  size := n + m
  tail := fun i => if i < n then 0 else 1
  head := fun i => if i < n then 1 else 2
  up := fun i => if i < n then p i else r (i - n)
  down := fun i => if i < n then q i else s (i - n)

theorem twoBundles_cap (n m : Nat) (p q r s : Nat → Nat) (X : Nat → Prop) (h0 : X 0) (h2 : ¬ X 2) :
    (X 1 → cap (twoBundles n m p q r s) X = sumTo m (fun i => (r i : Int)) ∧
      capIn (twoBundles n m p q r s) X = sumTo m (fun i => (s i : Int))) ∧
    (¬ X 1 → cap (twoBundles n m p q r s) X = sumTo n (fun i => (p i : Int)) ∧
      capIn (twoBundles n m p q r s) X = sumTo n (fun i => (q i : Int))) := by
  have z : ∀ k, sumTo k (fun _ => (0 : Int)) = 0 := sumTo_zero
  constructor
  · intro h1
    constructor
    · have := sumTo_append n m (fun _ => 0) (fun i => (r i : Int))
      rw [z] at this
      rw [← Int.zero_add (sumTo m _), ← this]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < n <;> simp [twoBundles, l, chi, h0, h1, h2]
    · have := sumTo_append n m (fun _ => 0) (fun i => (s i : Int))
      rw [z] at this
      rw [← Int.zero_add (sumTo m _), ← this]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < n <;> simp [twoBundles, l, chi, h0, h1, h2]
  · intro h1
    constructor
    · have := sumTo_append n m (fun i => (p i : Int)) (fun _ => 0)
      rw [z] at this
      rw [← Int.add_zero (sumTo n _), ← this]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < n <;> simp [twoBundles, l, chi, h0, h1, h2]
    · have := sumTo_append n m (fun i => (q i : Int)) (fun _ => 0)
      rw [z] at this
      rw [← Int.add_zero (sumTo n _), ← this]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < n <;> simp [twoBundles, l, chi, h0, h1, h2]

/-- **Exactly what a box can build.** The turnstile `(P, Q)` can be built from the box iff it is
the coordinatewise minimum of two sums of types, each used either way round. Two bundles in a row
are always enough. -/
theorem builds_iff (S : Box) (P Q : Nat) :
    Builds S P Q ↔ ∃ x y, Sum S P y ∧ Q ≤ y ∧ Sum S x Q ∧ P ≤ x := by
  constructor
  · rintro ⟨V, N, a, b, u, sim⟩
    obtain ⟨all, ⟨X, ha, hb, e⟩, ⟨Y, ka, kb, k⟩⟩ := (cut_rule N a b P Q).1 sim
    obtain ⟨x1, y1, s1, c1, d1⟩ := cut_sum X u
    obtain ⟨x2, y2, s2, c2, d2⟩ := cut_sum Y u
    have b1 := (all X ha hb).2
    have b2 := (all Y ka kb).1
    have e1 : x1 = P := by omega
    have e2 : y2 = Q := by omega
    subst e1; subst e2
    exact ⟨x2, y1, s1, by omega, s2, by omega⟩
  · rintro ⟨x, y, s1, h1, s2, h2⟩
    obtain ⟨n, p, q, u, hp, hq⟩ := bundle s1
    obtain ⟨m, r, s, v, hr, hs⟩ := bundle s2
    refine ⟨Nat, twoBundles n m p q r s, 0, 2, ?_, (cut_rule _ _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · intro i hi
      by_cases l : i < n
      · simpa [twoBundles, l] using u i l
      · have hi' : i < n + m := hi
        simpa [twoBundles, l] using v (i - n) (by omega)
    · intro X h0 hb
      have c := twoBundles_cap n m p q r s X h0 hb
      by_cases h1' : X 1
      · obtain ⟨c1, c2⟩ := c.1 h1'; rw [c1, c2, hr, hs]; omega
      · obtain ⟨c1, c2⟩ := c.2 h1'; rw [c1, c2, hp, hq]; omega
    · refine ⟨fun v => v = 0, rfl, by simp, ?_⟩
      rw [((twoBundles_cap n m p q r s (fun v => v = 0) rfl (by simp)).2 (by simp)).1, hp]
    · refine ⟨fun v => v = 0 ∨ v = 1, Or.inl rfl, by simp, ?_⟩
      rw [((twoBundles_cap n m p q r s (fun v => v = 0 ∨ v = 1) (Or.inl rfl) (by simp)).1
        (Or.inr rfl)).2, hs]

/-! ## Infinitely many raw devices -/

/-- The box that holds one type. -/
def only (p q : Nat) : Box := fun x y => x = p ∧ y = q

theorem builds_self {S : Box} {p q : Nat} (h : S p q) : Builds S p q := by
  have s : Sum S (0 + p) (0 + q) := Sum.one Sum.zero h
  rw [Nat.zero_add, Nat.zero_add] at s
  exact (builds_iff S p q).2 ⟨p, q, s, Nat.le_refl _, s, Nat.le_refl _⟩

/-- **Divisibility.** A turnstile that holds `k` net passes builds one that holds `m` net passes
exactly when `k` divides `m`. Primes give infinitely many devices, none of which builds another.
Powers of two give an endless descending chain. -/
theorem toggle_divides (k m : Nat) : Builds (only k 0) m 0 ↔ k ∣ m := by
  have div : ∀ {x y}, Sum (only k 0) x y → k ∣ x := by
    intro x y h
    induction h with
    | zero => exact Nat.dvd_zero k
    | one _ s ih => obtain ⟨rfl, rfl⟩ := s; exact Nat.dvd_add ih (Nat.dvd_refl _)
    | two _ s ih => obtain ⟨rfl, rfl⟩ := s; simpa using ih
  constructor
  · intro h
    obtain ⟨x, y, s, _⟩ := (builds_iff _ _ _).1 h
    exact div s
  · rintro ⟨j, rfl⟩
    have mul : ∀ j, Sum (only k 0) (k * j) 0 := by
      intro j
      induction j with
      | zero => exact Sum.zero
      | succ j ih => exact Sum.one ih ⟨rfl, rfl⟩
    exact (builds_iff _ _ _).2 ⟨k * j, 0, mul j, Nat.le_refl _, mul j, Nat.le_refl _⟩

/-- A box of square types, one for each member of `M`. -/
def squares (M : Nat → Prop) : Box := fun p q => ∃ i, M i ∧ p = i + 1 ∧ q = (i + 1) * (i + 1)

/-- **Independent devices.** The turnstile `(n, n²)` can be built from a box of such turnstiles
only if it is already in the box. -/
theorem square_independent (M : Nat → Prop) (i : Nat) :
    Builds (squares M) (i + 1) ((i + 1) * (i + 1)) ↔ M i := by
  constructor
  · intro h
    obtain ⟨x, y, s, hy, _⟩ := (builds_iff _ _ _).1 h
    apply Classical.byContradiction
    intro no
    -- without the type itself, a sum with first count at most i+1 has slope at most i
    have slope : ∀ {x y}, Sum (squares M) x y → x ≤ i + 1 → y ≤ x * i := by
      intro x y h
      induction h with
      | zero => intro _; exact Nat.zero_le _
      | @one x y p q _ t ih =>
        intro le
        obtain ⟨j, hj, rfl, rfl⟩ := t
        have ne : j ≠ i := fun e => no (e ▸ hj)
        have lt : j + 1 ≤ i := by omega
        have h1 := ih (by omega)
        have h2 : (j + 1) * (j + 1) ≤ (j + 1) * i := Nat.mul_le_mul_left _ lt
        rw [Nat.add_mul x (j + 1) i]; omega
      | @two x y p q _ t ih =>
        intro le
        obtain ⟨j, hj, rfl, rfl⟩ := t
        have h1 := ih (by omega)
        have big : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have pos : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with z | z
          · subst z
            have ne : j ≠ 0 := fun e => no (e ▸ hj)
            have : 2 * 2 ≤ (j + 1) * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
            omega
          · exact z
        have h2 : (j + 1) * (j + 1) * 1 ≤ (j + 1) * (j + 1) * i := Nat.mul_le_mul_left _ pos
        rw [Nat.add_mul x ((j + 1) * (j + 1)) i]; omega
    have h1 := slope s (Nat.le_refl _)
    have h2 : (i + 1) * (i + 1) ≤ (i + 1) * i := Nat.le_trans hy h1
    have h3 : (i + 1) * (i + 1) = (i + 1) * i + (i + 1) := Nat.mul_succ _ _
    omega
  · intro h
    exact builds_self ⟨i, h, rfl, rfl⟩

/-- **No list of toolkits is complete.** For every list of boxes, one box for each natural number,
some box of turnstile types builds a set of turnstiles that no box of the list builds exactly. -/
theorem no_list_of_boxes (list : Nat → Box) : ∃ S : Box, ∀ n, Builds S ≠ Builds (list n) := by
  refine ⟨squares (fun i => ¬ Builds (list i) (i + 1) ((i + 1) * (i + 1))), fun n e => ?_⟩
  have h := square_independent (fun i => ¬ Builds (list i) (i + 1) ((i + 1) * (i + 1))) n
  rw [e] at h
  exact (not_iff_self h.symm).elim
where
  not_iff_self {p : Prop} (h : ¬ p ↔ p) : False := by
    have np : ¬ p := fun hp => h.2 hp hp
    exact np (h.1 np)

/-- Building is a closure: what can be built from built turnstiles can be built at once. -/
theorem builds_closed (S : Box) (P Q : Nat) : Builds (Builds S) P Q ↔ Builds S P Q := by
  have lift : ∀ {x y}, Sum (Builds S) x y → ∃ y', y ≤ y' ∧ Sum S x y' := by
    have add : ∀ {x y p q : Nat}, Sum S x y → Sum S p q → Sum S (x + p) (y + q) := by
      intro x y p q h k
      induction k with
      | zero => exact h
      | one _ s ih => rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Sum.one ih s
      | two _ s ih => rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Sum.two ih s
    intro x y h
    induction h with
    | zero => exact ⟨0, Nat.le_refl _, Sum.zero⟩
    | @one x y p q _ t ih =>
      obtain ⟨y', le, s⟩ := ih
      obtain ⟨_, q', s1, h1, _⟩ := (builds_iff S p q).1 t
      exact ⟨y' + q', by omega, add s s1⟩
    | @two x y p q _ t ih =>
      obtain ⟨y', le, s⟩ := ih
      obtain ⟨p', _, _, _, s2, h2⟩ := (builds_iff S p q).1 t
      exact ⟨y' + p', by omega, add s s2.symm⟩
  constructor
  · intro h
    obtain ⟨x, y, s1, h1, s2, h2⟩ := (builds_iff _ _ _).1 h
    obtain ⟨y', k1, t1⟩ := lift s1
    obtain ⟨x', k2, t2⟩ := lift s2.symm
    exact (builds_iff _ _ _).2 ⟨x', y', t1, by omega, t2.symm, by omega⟩
  · exact builds_self

/-! ## Exact number of copies -/

/-- A network of one-pass turnstiles that stands in for `(P, Q)` has at least `P + Q` of them. -/
theorem copies_needed {V : Type} {N : Net V} {a b : V} {P Q : Nat} (u : Uses (only 1 0) N)
    (sim : Simulates N a b P Q) : P + Q ≤ N.size := by
  obtain ⟨all, ⟨X, ha, hb, e⟩, _⟩ := (cut_rule N a b P Q).1 sim
  have q := (all X ha hb).2
  have both : ∀ n, n ≤ N.size →
      sumTo n (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
        else if chi X (N.tail i) = 1 then (N.up i : Int) else (N.down i : Int)) +
      sumTo n (fun i => if chi X (N.tail i) = chi X (N.head i) then 0
        else if chi X (N.tail i) = 1 then (N.down i : Int) else (N.up i : Int)) ≤ n := by
    intro n
    induction n with
    | zero => intro _; simp [sumTo]
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have one : N.up n + N.down n = 1 := by
        rcases u n (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      simp only [sumTo]
      by_cases e : chi X (N.tail n) = chi X (N.head n)
      · simp only [e, if_true]; omega
      · by_cases o : chi X (N.tail n) = 1
        · rw [o] at e
          simp only [o, e, if_true, if_false]; omega
        · simp only [o, e, if_false]; omega
  have h := both N.size (Nat.le_refl _)
  have e' := e
  unfold cap at e'
  unfold capIn at q
  omega

/-- `P` forward and `Q` backward one-pass turnstiles side by side. -/
def sideBySide (P Q : Nat) : Net Bool where
  size := P + Q
  tail := fun i => decide (i < P)
  head := fun i => !decide (i < P)
  up := fun _ => 1
  down := fun _ => 0

/-- **Exactly `P + Q` copies.** The least number of one-pass turnstiles that stand in for the
turnstile `(P, Q)` is `P + Q`, one less than its number of states. -/
theorem least_copies (P Q : Nat) :
    (∃ (V : Type) (N : Net V) (a b : V), Uses (only 1 0) N ∧ Simulates N a b P Q ∧
      N.size = P + Q) ∧
    ∀ (V : Type) (N : Net V) (a b : V), Uses (only 1 0) N → Simulates N a b P Q →
      P + Q ≤ N.size := by
  refine ⟨⟨Bool, sideBySide P Q, true, false, fun _ _ => Or.inl ⟨rfl, rfl⟩, ?_, rfl⟩,
    fun V N a b u sim => copies_needed u sim⟩
  have ones : ∀ n : Nat, sumTo n (fun _ => (1 : Int)) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo, ih]; omega
  have val : ∀ X : Bool → Prop, X true → ¬ X false →
      cap (sideBySide P Q) X = P ∧ capIn (sideBySide P Q) X = Q := by
    intro X ht hf
    constructor
    · have h := sumTo_append P Q (fun _ => 1) (fun _ => 0)
      rw [ones, sumTo_zero, Int.add_zero] at h
      rw [← h]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < P <;> simp [sideBySide, l, chi, ht, hf]
    · have h := sumTo_append P Q (fun _ => 0) (fun _ => 1)
      rw [ones, sumTo_zero, Int.zero_add] at h
      rw [← h]
      refine sumTo_congr (fun i _ => ?_)
      by_cases l : i < P <;> simp [sideBySide, l, chi, ht, hf]
  refine (cut_rule _ _ _ _ _).2 ⟨fun X ht hf => ?_, ⟨fun v => v = true, rfl, by simp, ?_⟩,
    ⟨fun v => v = true, rfl, by simp, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := val X ht hf
    rw [h1, h2]; exact ⟨Int.le_refl _, Int.le_refl _⟩
  · exact (val (fun v => v = true) rfl (by simp)).1
  · exact (val (fun v => v = true) rfl (by simp)).2

/-! ## No remote control

Here the devices are arbitrary. A passage may have any memory and may be one-way, random or
breakable. The only assumption is that using a passage changes nothing but that passage. -/

section Remote
variable {V W : Type}

/-- Places joined by single passes, in a world whose state changes on the way. -/
inductive Trip (pass : V → W → V → W → Prop) (x : V) (s : W) : V → W → Prop
  | refl : Trip pass x s x s
  | tail {y t z u} : Trip pass x s y t → pass y t z u → Trip pass x s z u

/-- The passage from `x` to `y` can be used now. -/
def Open (pass : V → W → V → W → Prop) (s : W) (x y : V) : Prop := ∃ t, pass x s y t

/-- Some walk leads from `x` to `y`. -/
def Can (pass : V → W → V → W → Prop) (s : W) (x y : V) : Prop := ∃ t, Trip pass x s y t

/-- Using a passage between `x` and `y` changes only passages between `x` and `y`. -/
def Local (pass : V → W → V → W → Prop) : Prop :=
  ∀ x s y t, pass x s y t → ∀ u v, ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) →
    (Open pass t u v ↔ Open pass s u v)

/-- Places joined by passages that are open now, with the world frozen. -/
inductive Frozen (pass : V → W → V → W → Prop) (s : W) (x : V) : V → Prop
  | refl : Frozen pass s x x
  | tail {y z} : Frozen pass s x y → Open pass s y z → Frozen pass s x z

variable {pass : V → W → V → W → Prop}

/-- A walk changes only passages with both ends within its reach. -/
theorem trip_same (loc : Local pass) {x y : V} {s t : W} (w : Trip pass x s y t) :
    ∀ u v, ¬ (Can pass s x u ∧ Can pass s x v) → (Open pass t u v ↔ Open pass s u v) := by
  induction w with
  | refl => exact fun _ _ _ => Iff.rfl
  | @tail y t z u w p ih =>
    intro a b h
    have cy : Can pass s x y := ⟨_, w⟩
    have cz : Can pass s x z := ⟨_, Trip.tail w p⟩
    rw [loc y t z u p a b (fun e => h ⟨e.1 ▸ cy, e.2 ▸ cz⟩) (fun e => h ⟨e.1 ▸ cz, e.2 ▸ cy⟩)]
    exact ih a b h

/-- Within reach means reachable through the passages that are open at the start. -/
theorem can_iff_frozen (loc : Local pass) {x y : V} {s : W} :
    Can pass s x y ↔ Frozen pass s x y := by
  have out : ∀ {y z}, Can pass s x y → Open pass s y z → Can pass s x z := by
    rintro y z ⟨t, w⟩ o
    apply Classical.byContradiction
    intro no
    obtain ⟨u, p⟩ := (trip_same loc w y z (fun h => no h.2)).2 o
    exact no ⟨u, Trip.tail w p⟩
  constructor
  · rintro ⟨t, w⟩
    induction w with
    | refl => exact Frozen.refl
    | @tail y t z u w p ih =>
      -- the frozen region is closed under open passages, so the first exit would be a contradiction
      apply Classical.byContradiction
      intro no
      have inside : ∀ {y t}, Trip pass x s y t → ∀ u v,
          ¬ (Frozen pass s x u ∧ Frozen pass s x v) →
          Frozen pass s x y ∧ (Open pass t u v ↔ Open pass s u v) := by
        intro y t w
        induction w with
        | refl => exact fun _ _ _ => ⟨Frozen.refl, Iff.rfl⟩
        | @tail y t z u _ p ih =>
          intro a b h
          have fy := (ih a b h).1
          have fz : Frozen pass s x z := by
            apply Classical.byContradiction
            intro no
            exact no (Frozen.tail fy ((ih y z (fun h => no h.2)).2.1 ⟨_, p⟩))
          refine ⟨fz, ?_⟩
          rw [loc y t z u p a b (fun e => h ⟨e.1 ▸ fy, e.2 ▸ fz⟩)
            (fun e => h ⟨e.1 ▸ fz, e.2 ▸ fy⟩)]
          exact (ih a b h).2
      exact no (Frozen.tail ih ((inside w y z (fun h => no h.2)).2.1 ⟨_, p⟩))
  · intro f
    induction f with
    | refl => exact ⟨s, Trip.refl⟩
    | tail _ o ih => exact out ih o

/-- **No remote control.** Suppose using a passage changes nothing but that passage. If a
traveller at `a` cannot get to `d`, then no walk from `a` changes whether `d` can be reached
from `c`. So such parts never make a switch that works at a distance. -/
theorem no_remote_control (loc : Local pass) {a b c d : V} {s t : W} (w : Trip pass a s b t)
    (far : ¬ Can pass s a d) : Can pass t c d ↔ Can pass s c d := by
  have same : ∀ u v, ¬ (Frozen pass s a u ∧ Frozen pass s a v) →
      (Open pass t u v ↔ Open pass s u v) :=
    fun u v h => trip_same loc w u v
      (fun k => h ⟨(can_iff_frozen loc).1 k.1, (can_iff_frozen loc).1 k.2⟩)
  rw [can_iff_frozen loc, can_iff_frozen loc]
  rw [can_iff_frozen loc] at far
  constructor
  · intro f
    have : ∀ {y}, Frozen pass t c y → Frozen pass s c y ∨ Frozen pass s a y := by
      intro y f
      induction f with
      | refl => exact Or.inl Frozen.refl
      | @tail y z _ o ih =>
        by_cases both : Frozen pass s a y ∧ Frozen pass s a z
        · exact Or.inr both.2
        · have o' := (same y z both).1 o
          rcases ih with h | h
          · exact Or.inl (Frozen.tail h o')
          · exact Or.inr (Frozen.tail h o')
    exact (this f).resolve_right far
  · intro f
    have : ∀ {y}, Frozen pass s c y → Frozen pass t c y ∨ Frozen pass s a y := by
      intro y f
      induction f with
      | refl => exact Or.inl Frozen.refl
      | @tail y z _ o ih =>
        rcases ih with h | h
        · by_cases both : Frozen pass s a y ∧ Frozen pass s a z
          · exact Or.inr both.2
          · exact Or.inl (Frozen.tail h ((same y z both).2 o))
        · exact Or.inr (Frozen.tail h o)
    exact (this f).resolve_right far

end Remote

#print axioms cut_rule
#print axioms no_endless_passage
#print axioms builds_iff
#print axioms toggle_divides
#print axioms square_independent
#print axioms no_list_of_boxes
#print axioms builds_closed
#print axioms least_copies
#print axioms no_remote_control

end Travellers
