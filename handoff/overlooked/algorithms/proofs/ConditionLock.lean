-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import SlackLine
set_option autoImplicit false

namespace ConditionLock

open PairGates SlackLine

variable {n g : Nat}

/-- The plan of a lock for a condition on `n` keys, with `g` gate plates. A gate plate can be
raised or dropped, and it can stand at the sides `0, ..., sides k`. Dropped at side `y` it needs all
keys and all earlier gates of a list out of its way. Key `i` is in the way when it stands at
`bad i`. A gate is in the way while it is raised. -/
structure Plan (n g : Nat) where
  bad : Fin n → Bool
  sides : Fin g → Nat
  key : Fin g → Nat → Fin n → Bool
  gate : Fin g → Nat → Fin g → Bool
  out : Fin g
  earlier : ∀ k y j, gate k y j = true → j.val < k.val
  key_mid : ∀ k a y b i, a ≤ y → y ≤ b → key k y i = true → key k a i = true ∨ key k b i = true
  gate_mid : ∀ k a y b j, a ≤ y → y ≤ b → gate k y j = true →
    gate k a j = true ∨ gate k b j = true

/-- The condition that the plan computes. Gate `k` can be dropped if at one of its sides all keys
are right and all earlier gates in question can be dropped. -/
inductive Drops (P : Plan n g) (s : Fin n → Bool) : Fin g → Prop where
  | at_ (k : Fin g) (y : Nat) : y ≤ P.sides k → (∀ i, P.key k y i = true → s i ≠ P.bad i) →
      (∀ j, P.gate k y j = true → Drops P s j) → Drops P s k

/-- Side `y` of gate `k` is clear. -/
def Clear (P : Plan n g) (s : Fin n → Bool) (k : Fin g) (y : Nat) : Prop :=
  y ≤ P.sides k ∧ (∀ i, P.key k y i = true → s i ≠ P.bad i) ∧
    ∀ j, P.gate k y j = true → Drops P s j

theorem drops_iff {P : Plan n g} {s : Fin n → Bool} {k : Fin g} :
    Drops P s k ↔ ∃ y, Clear P s k y :=
  ⟨fun h => by cases h with | at_ _ y a b c => exact ⟨y, a, b, c⟩, fun ⟨y, a, b, c⟩ => .at_ k y a b c⟩

/-- One plate for every key, one for every gate, and the bolt. -/
abbrev Part (n g : Nat) := Fin n ⊕ Fin g ⊕ Unit

/-- The lock. Keys and the bolt only go in and out. `true` means in for a key, dropped for a gate
and pulled for the bolt. A gate touches the keys and gates of its lists, and the bolt touches the
last gate. -/
def lock (P : Plan n g) : Kit (Part n g) where
  own
    | .inl _, _, y => y = 0
    | .inr (.inl k), _, y => y ≤ P.sides k
    | .inr (.inr _), _, y => y = 0
  ok
    | .inr (.inl k), .inl i, b, y, c, _ => b = true → P.key k y i = true → c ≠ P.bad i
    | .inr (.inl k), .inr (.inl j), b, y, c, _ => b = true → P.gate k y j = true → c = true
    | .inr (.inr _), .inr (.inl k), b, _, c, _ => k = P.out → b = true → c = true
    | _, _, _, _, _, _ => True

/-- The player watches the keys and the bolt. -/
def shown : Fin n ⊕ Unit → Part n g
  | .inl i => .inl i
  | .inr u => .inr (.inr u)

/-- The rule: the bolt is out only while the condition holds. -/
def Waits (P : Plan n g) (s : Fin n ⊕ Unit → Bool) : Prop :=
  s (.inr ()) = true → Drops P (fun i => s (.inl i)) P.out

variable {P : Plan n g} {p q : Pose (Part n g)} {s t u : Fin n → Bool}

/-- The same pose written by its three groups. -/
def pose (s : Fin n → Bool) (e : Fin g → Bool × Nat) (b : Bool) : Pose (Part n g)
  | .inl i => (s i, 0)
  | .inr (.inl k) => e k
  | .inr (.inr _) => (b, 0)

theorem pose_legal {e : Fin g → Bool × Nat} {b : Bool} (sides : ∀ k, (e k).2 ≤ P.sides k)
    (keys : ∀ k i, (e k).1 = true → P.key k (e k).2 i = true → s i ≠ P.bad i)
    (gates : ∀ k j, (e k).1 = true → P.gate k (e k).2 j = true → (e j).1 = true)
    (bolt : b = true → (e P.out).1 = true) : (lock P).Legal (pose s e b) := by
  constructor
  · rintro (i | k | u)
    · rfl
    · exact sides k
    · rfl
  · rintro (i | k | u) (j | l | v) _
    · trivial
    · trivial
    · trivial
    · exact fun a b => keys k j a b
    · exact fun a b => gates k l a b
    · trivial
    · trivial
    · intro a c; rw [a]; exact bolt c
    · trivial

theorem pose_of (l : (lock P).Legal p) : p = pose (fun i => (p (.inl i)).1)
    (fun k => p (.inr (.inl k))) (p (.inr (.inr ()))).1 := by
  funext x
  rcases x with i | k | u
  · exact Prod.ext rfl (l.own (.inl i))
  · rfl
  · exact Prod.ext rfl (l.own (.inr (.inr u)))

theorem sides_of (l : (lock P).Legal p) (k : Fin g) : (p (.inr (.inl k))).2 ≤ P.sides k :=
  l.own (.inr (.inl k))

theorem keys_of (l : (lock P).Legal p) {k : Fin g} {i : Fin n} (a : (p (.inr (.inl k))).1 = true)
    (b : P.key k (p (.inr (.inl k))).2 i = true) : (p (.inl i)).1 ≠ P.bad i :=
  l.fit (.inr (.inl k)) (.inl i) (fun e => by cases e) a b

theorem gates_of (l : (lock P).Legal p) {k j : Fin g} (a : (p (.inr (.inl k))).1 = true)
    (b : P.gate k (p (.inr (.inl k))).2 j = true) : (p (.inr (.inl j))).1 = true :=
  l.fit (.inr (.inl k)) (.inr (.inl j)) (fun e => by
    have e : k = j := Sum.inl.inj (Sum.inr.inj e)
    have := P.earlier k _ j b
    rw [e] at this
    exact Nat.lt_irrefl _ this) a b

theorem bolt_of (l : (lock P).Legal p) (a : (p (.inr (.inr ()))).1 = true) :
    (p (.inr (.inl P.out))).1 = true :=
  l.fit (.inr (.inr ())) (.inr (.inl P.out)) (fun e => by cases e) rfl a

/-- A dropped gate proves its condition. -/
theorem dropped (l : (lock P).Legal p) : ∀ m (k : Fin g), k.val < m →
    (p (.inr (.inl k))).1 = true → Drops P (fun i => (p (.inl i)).1) k
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m+1, k, h, d => .at_ k _ (sides_of l k) (fun _ b => keys_of l d b) fun j b =>
      dropped l m j (by have := P.earlier k _ j b; omega) (gates_of l d b)

theorem clear_of (l : (lock P).Legal p) {k : Fin g} (d : (p (.inr (.inl k))).1 = true) :
    Clear P (fun i => (p (.inl i)).1) k (p (.inr (.inl k))).2 :=
  ⟨sides_of l k, fun _ b => keys_of l d b, fun j b => dropped l _ j (Nat.lt_succ_self _)
    (gates_of l d b)⟩

open Classical in
/-- Where gate `k` rests when the keys are `s`: dropped if it can be. -/
noncomputable def rest (P : Plan n g) (s : Fin n → Bool) (k : Fin g) : Bool × Nat :=
  if h : ∃ y, Clear P s k y then (true, Classical.choose h) else (false, 0)

theorem rest_drop {k : Fin g} (h : Drops P s k) : (rest P s k).1 = true ∧
    Clear P s k (rest P s k).2 := by
  have h := drops_iff.1 h
  unfold rest
  rw [dif_pos h]
  exact ⟨rfl, Classical.choose_spec h⟩

theorem rest_up {k : Fin g} (h : ¬ Drops P s k) : rest P s k = (false, 0) := by
  unfold rest
  rw [dif_neg fun e => h (drops_iff.2 e)]

theorem rest_iff {k : Fin g} : (rest P s k).1 = true ↔ Drops P s k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    rw [rest_up no] at h; cases h
  · exact fun h => (rest_drop h).1

theorem rest_side (k : Fin g) : (rest P s k).2 ≤ P.sides k := by
  by_cases h : Drops P s k
  · exact (rest_drop h).2.1
  · rw [rest_up h]; exact Nat.zero_le _

/-- All gates at rest for the keys `u`, and the keys at `s`, which are at least as good. -/
theorem rest_legal {b : Bool} (better : ∀ i, s i = P.bad i → u i = P.bad i)
    (bolt : b = true → Drops P u P.out) : (lock P).Legal (pose s (rest P u) b) := by
  refine pose_legal rest_side ?_ ?_ fun h => rest_iff.2 (bolt h)
  · intro k i a c e
    exact (rest_drop (rest_iff.1 a)).2.2.1 i c (better i e)
  · intro k j a c
    exact rest_iff.2 ((rest_drop (rest_iff.1 a)).2.2.2 j c)

/-! ### Bringing the gates to rest, one after the other -/

/-- Gate `k` is put at `v`, the gates before it are at rest and the ones after it are as in `e`. -/
noncomputable def partly (P : Plan n g) (s : Fin n → Bool) (e : Fin g → Bool × Nat) (m : Nat)
    (v : Bool × Nat) : Fin g → Bool × Nat :=
  fun k => if k.val < m then rest P s k else if k.val = m then v else e k

theorem partly_low {e : Fin g → Bool × Nat} {m : Nat} {v : Bool × Nat} {k : Fin g}
    (h : k.val < m) : partly P s e m v k = rest P s k := if_pos h

theorem partly_at {e : Fin g → Bool × Nat} {v : Bool × Nat} (k : Fin g) :
    partly P s e k.val v k = v := by
  unfold partly; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]

theorem partly_high {e : Fin g → Bool × Nat} {m : Nat} {v : Bool × Nat} {k : Fin g}
    (h : m < k.val) : partly P s e m v k = e k := by
  unfold partly; rw [if_neg (by omega), if_neg (by omega)]

/-- Everything that a stage has to respect. -/
theorem partly_legal {e : Fin g → Bool × Nat} {b : Bool} (l : (lock P).Legal (pose s e b))
    (k : Fin g) {v : Bool × Nat} (side : v.2 ≤ P.sides k) (good : v.1 = true → Clear P s k v.2)
    (stay : (e k).1 = true → v.1 = true) : (lock P).Legal (pose s (partly P s e k.val v) b) := by
  have keep : ∀ j, (e j).1 = true → (partly P s e k.val v j).1 = true := by
    intro j h
    by_cases a : j.val < k.val
    · rw [partly_low a]; exact rest_iff.2 (dropped l _ j (Nat.lt_succ_self _) h)
    · by_cases c : j.val = k.val
      · have : j = k := Fin.ext c
        rw [this, partly_at]; rw [this] at h; exact stay h
      · rw [partly_high (by omega)]; exact h
  have low : ∀ j, j.val < k.val → Drops P s j → (partly P s e k.val v j).1 = true := by
    intro j a h
    rw [partly_low a]; exact rest_iff.2 h
  refine pose_legal ?_ ?_ ?_ fun h => keep _ (bolt_of l h)
  · intro j
    by_cases a : j.val < k.val
    · rw [partly_low a]; exact rest_side j
    · by_cases c : j.val = k.val
      · rw [show j = k from Fin.ext c, partly_at]; exact side
      · rw [partly_high (by omega)]; exact sides_of l j
  · intro j i h c
    by_cases a : j.val < k.val
    · rw [partly_low a] at h c
      exact (rest_drop (rest_iff.1 h)).2.2.1 i c
    · by_cases d : j.val = k.val
      · rw [show j = k from Fin.ext d, partly_at] at h c
        exact (good h).2.1 i c
      · rw [partly_high (by omega)] at h c
        exact keys_of l h c
  · intro j i h c
    have before := P.earlier _ _ _ c
    by_cases a : j.val < k.val
    · rw [partly_low a] at h c
      exact low i (by omega) ((rest_drop (rest_iff.1 h)).2.2.2 i c)
    · by_cases d : j.val = k.val
      · rw [show j = k from Fin.ext d, partly_at] at h c
        exact low i (by omega) ((good h).2.2 i c)
      · rw [partly_high (by omega)] at h c
        exact keep i (gates_of l h c)

theorem gate_step {e : Fin g → Bool × Nat} {b : Bool} (k : Fin g) {v v' : Bool × Nat}
    (m : (v'.1 = v.1 ∧ (v'.2 = v.2 + 1 ∨ v.2 = v'.2 + 1)) ∨ (v'.1 ≠ v.1 ∧ v'.2 = v.2)) :
    Step (.inr (.inl k)) (pose s (partly P s e k.val v) b) (pose s (partly P s e k.val v') b) := by
  constructor
  · rintro (i | j | u) ne
    · rfl
    · have : j.val ≠ k.val := fun h => ne (by rw [Fin.ext h])
      show partly P s e k.val v' j = partly P s e k.val v j
      unfold partly
      rw [if_neg this, if_neg this]
    · rfl
  · show (((partly P s e k.val v' k).1 = (partly P s e k.val v k).1 ∧ _) ∨ _)
    show ((partly P s e k.val v' k).1 = (partly P s e k.val v k).1 ∧
      ((partly P s e k.val v' k).2 = (partly P s e k.val v k).2 + 1 ∨
        (partly P s e k.val v k).2 = (partly P s e k.val v' k).2 + 1)) ∨
      ((partly P s e k.val v' k).1 ≠ (partly P s e k.val v k).1 ∧
        (partly P s e k.val v' k).2 = (partly P s e k.val v k).2)
    rw [partly_at, partly_at]
    exact m

theorem same_shown {e e' : Fin g → Bool × Nat} {b : Bool} :
    read shown (pose s e b) = read shown (pose s e' b) := by
  funext v
  rcases v with i | u <;> rfl

abbrev Goes (P : Plan n g) := Drift ((lock P).play (shown : Fin n ⊕ Unit → Part n g))

/-- Gate `k` slides sideways over clear sides, or anywhere while it is raised. -/
theorem slide_gate {e : Fin g → Bool × Nat} {b c : Bool} (l : (lock P).Legal (pose s e b))
    (k : Fin g) (stay : (e k).1 = true → c = true) : ∀ d x y, (y = x + d ∨ x = y + d) →
      (∀ z, ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) → z ≤ P.sides k ∧ (c = true → Clear P s k z)) →
      Goes P (pose s (partly P s e k.val (c, x)) b) (pose s (partly P s e k.val (c, y)) b)
  | 0, x, y, h, _ => by
    have : x = y := by omega
    rw [this]; exact .stop _
  | d+1, x, y, h, ok => by
    have legal : ∀ z, ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) →
        (lock P).Legal (pose s (partly P s e k.val (c, z)) b) := fun z hz =>
      partly_legal l k (v := (c, z)) (ok z hz).1 (ok z hz).2 stay
    rcases h with h | h
    · refine .step ⟨legal x (by omega), legal (x+1) (by omega), ⟨_, gate_step k (.inl ⟨rfl, .inl rfl⟩)⟩,
        same_shown⟩ (slide_gate l k stay d (x+1) y (by omega) fun z hz => ok z (by omega))
    · refine .step ⟨legal x (by omega), legal (x-1) (by omega),
        ⟨_, gate_step k (.inl ⟨rfl, .inr (by show x = x - 1 + 1; omega)⟩)⟩, same_shown⟩
        (slide_gate l k stay d (x-1) y (by omega) fun z hz => ok z (by omega))

/-- One gate comes to rest. -/
theorem settle {e : Fin g → Bool × Nat} {b : Bool} (l : (lock P).Legal (pose s e b)) (k : Fin g) :
    Goes P (pose s (partly P s e k.val (e k)) b) (pose s (partly P s e k.val (rest P s k)) b) := by
  have top := sides_of l k
  have top : (e k).2 ≤ P.sides k := top
  have rs := rest_side (P := P) (s := s) k
  cases d : (e k).1 with
  | true =>
    have here : Clear P s k (e k).2 := clear_of l d
    have r := rest_drop (drops_iff.2 ⟨_, here⟩)
    have a : e k = (true, (e k).2) := Prod.ext d rfl
    have c : rest P s k = (true, (rest P s k).2) := Prod.ext r.1 rfl
    rw [a, c]
    refine slide_gate l k (fun _ => rfl) ((e k).2 - (rest P s k).2 + ((rest P s k).2 - (e k).2))
      _ _ (by omega) ?_
    intro z hz
    have side : z ≤ P.sides k := by omega
    refine ⟨side, fun _ => ⟨side, ?_, ?_⟩⟩
    · intro i hi
      rcases hz with hz | hz
      · rcases P.key_mid k _ z _ i hz.1 hz.2 hi with w | w
        · exact here.2.1 i w
        · exact r.2.2.1 i w
      · rcases P.key_mid k _ z _ i hz.1 hz.2 hi with w | w
        · exact r.2.2.1 i w
        · exact here.2.1 i w
    · intro i hi
      rcases hz with hz | hz
      · rcases P.gate_mid k _ z _ i hz.1 hz.2 hi with w | w
        · exact here.2.2 i w
        · exact r.2.2.2 i w
      · rcases P.gate_mid k _ z _ i hz.1 hz.2 hi with w | w
        · exact r.2.2.2 i w
        · exact here.2.2 i w
  | false =>
    have a : e k = (false, (e k).2) := Prod.ext d rfl
    have first : Goes P (pose s (partly P s e k.val (false, (e k).2)) b)
        (pose s (partly P s e k.val (false, (rest P s k).2)) b) :=
      slide_gate l k (fun h => by rw [d] at h; cases h)
        ((e k).2 - (rest P s k).2 + ((rest P s k).2 - (e k).2)) _ _ (by omega)
        fun z hz => ⟨by omega, fun h => by cases h⟩
    rw [a]
    refine first.join ?_
    by_cases h : Drops P s k
    · have r := rest_drop h
      have c : rest P s k = (true, (rest P s k).2) := Prod.ext r.1 rfl
      have legal0 := partly_legal l k (v := (false, (rest P s k).2)) rs (fun h => by cases h)
        fun h => by rw [d] at h; cases h
      have legal1 := partly_legal l k (v := (true, (rest P s k).2)) rs (fun _ => r.2) fun _ => rfl
      rw [show pose s (partly P s e k.val (rest P s k)) b =
        pose s (partly P s e k.val (true, (rest P s k).2)) b from by rw [← c]]
      exact .step ⟨legal0, legal1, ⟨_, gate_step k (.inr ⟨by simp, rfl⟩)⟩, same_shown⟩ (.stop _)
    · rw [rest_up h]; exact .stop _

theorem settle_all {e : Fin g → Bool × Nat} {b : Bool} (l : (lock P).Legal (pose s e b)) :
    ∀ m, m ≤ g → Goes P (pose s e b) (pose s (fun k => if k.val < m then rest P s k else e k) b)
  | 0, _ => by
    have : (fun k : Fin g => if k.val < 0 then rest P s k else e k) = e := by
      funext k; rw [if_neg (Nat.not_lt_zero _)]
    rw [this]; exact .stop _
  | m+1, h => by
    have ih := settle_all l m (by omega)
    have one := settle l ⟨m, h⟩
    have a : partly P s e m (e ⟨m, h⟩) = fun k => if k.val < m then rest P s k else e k := by
      funext k
      unfold partly
      by_cases x : k.val < m
      · rw [if_pos x, if_pos x]
      · rw [if_neg x, if_neg x]
        by_cases y : k.val = m
        · rw [if_pos y, show k = ⟨m, h⟩ from Fin.ext y]
        · rw [if_neg y]
    have c : partly P s e m (rest P s ⟨m, h⟩) =
        fun k => if k.val < m + 1 then rest P s k else e k := by
      funext k
      unfold partly
      by_cases x : k.val < m
      · rw [if_pos x, if_pos (by omega)]
      · rw [if_neg x]
        by_cases y : k.val = m
        · rw [if_pos y, if_pos (by omega), show k = ⟨m, h⟩ from Fin.ext y]
        · rw [if_neg y, if_neg (by omega)]
    have one : Goes P (pose s (partly P s e m (e ⟨m, h⟩)) b)
      (pose s (partly P s e m (rest P s ⟨m, h⟩)) b) := one
    rw [a, c] at one
    exact ih.join one

/-- Every legal pose can be brought to rest without touching a key or the bolt. -/
theorem to_rest (l : (lock P).Legal p) :
    Goes P p (pose (fun i => (p (.inl i)).1) (rest P fun i => (p (.inl i)).1)
      (p (.inr (.inr ()))).1) := by
  have e := pose_of l
  rw [e] at l
  have := settle_all l g (Nat.le_refl g)
  have f : (fun k : Fin g => if k.val < g then rest P (fun i => (p (.inl i)).1) k else
      p (.inr (.inl k))) = rest P fun i => (p (.inl i)).1 := by
    funext k; rw [if_pos k.isLt]
  rw [f, ← e] at this
  exact this

theorem shown_apart (v w : Fin n ⊕ Unit) (h : (shown v : Part n g) = shown w) : v = w := by
  rcases v with i | u <;> rcases w with j | x
  · exact congrArg _ (Sum.inl.inj h)
  · cases h
  · cases h
  · rfl

theorem pose_read {e : Fin g → Bool × Nat} (s : Fin n ⊕ Unit → Bool) :
    read shown (pose (fun i => s (.inl i)) e (s (.inr ()))) = s := by
  funext v
  rcases v with i | u <;> rfl

/-- **A lock for any condition built from "and" and "or".** With one plate for each of the `n` keys,
one for each of the `g` gates and a bolt, the bolt can be out exactly while the condition holds.
Every pose of a setting can be reached from every other one without moving a key or the bolt, and
every change of a key or of the bolt that keeps the rule can be made. -/
theorem condition_lock (P : Plan n g) :
    Plays (lock P) (shown : Fin n ⊕ Unit → Part n g) (Waits P) := by
  refine plays shown_apart ?_ ?_ ?_ ?_
  · intro p l h
    exact dropped l _ P.out (Nat.lt_succ_self _) (bolt_of l h)
  · intro s h
    exact ⟨_, rest_legal (fun _ e => e) h, pose_read s⟩
  · intro p q lp lq e
    have a := to_rest lp
    have b := to_rest lq
    have k : (fun i => (p (.inl i)).1) = fun i => (q (.inl i)).1 :=
      funext fun i => congrFun e (.inl i)
    have m : (p (.inr (.inr ()))).1 = (q (.inr (.inr ()))).1 := congrFun e (.inr ())
    rw [k, m] at a
    exact a.join (drift_back b)
  · intro s t v hs ht f low
    rcases v with i | x
    · -- a key moves while the gates rest for the worse of the two settings
      have bolt : t (.inr ()) = s (.inr ()) := f.2 _ (fun e => by cases e)
      have other : ∀ j, j ≠ i → t (.inl j) = s (.inl j) := fun j ne =>
        f.2 _ fun e => ne (Sum.inl.inj e)
      have high : t (.inl i) = true := by
        have := f.1
        cases h : t (.inl i)
        · rw [h, low] at this; exact absurd rfl this
        · rfl
      obtain ⟨u, us, ut, ub⟩ : ∃ u : Fin n → Bool,
          (∀ j, s (.inl j) = P.bad j → u j = P.bad j) ∧
          (∀ j, t (.inl j) = P.bad j → u j = P.bad j) ∧
          (s (.inr ()) = true → Drops P u P.out) := by
        cases w : P.bad i with
        | false =>
          refine ⟨fun j => s (.inl j), fun _ e => e, fun j e => ?_, hs⟩
          by_cases c : j = i
          · rw [c, high, w] at e; cases e
          · show s (.inl j) = P.bad j
            rw [← other j c]; exact e
        | true =>
          refine ⟨fun j => t (.inl j), fun j e => ?_, fun _ e => e, fun h => ht (bolt.trans h)⟩
          by_cases c : j = i
          · rw [c, low, w] at e; cases e
          · show t (.inl j) = P.bad j
            rw [other j c]; exact e
      refine ⟨_, _, rest_legal us ub, rest_legal ut (b := t (.inr ())) (fun h => ub (bolt.symm.trans h)),
        pose_read s, pose_read t, ?_, .inr ⟨f.1, rfl⟩⟩
      rintro (j | k | y) ne
      · exact Prod.ext (other j fun e => ne (by rw [e]; rfl)) rfl
      · rfl
      · exact Prod.ext bolt rfl
    · -- the bolt moves
      have same : ∀ j, t (.inl j) = s (.inl j) := fun j => f.2 _ fun e => by cases e
      have high : t (.inr ()) = true := by
        have := f.1
        cases h : t (.inr ())
        · have low : s (.inr ()) = false := low
          have : t (.inr ()) ≠ s (.inr ()) := this
          rw [h, low] at this; exact absurd rfl this
        · rfl
      have cond := ht high
      refine ⟨_, _, rest_legal (u := fun i => t (.inl i)) (fun j e => (same j).trans e)
        (fun _ => cond), rest_legal (fun _ e => e) (fun _ => cond), pose_read s, pose_read t, ?_,
        .inr ⟨f.1, rfl⟩⟩
      rintro (j | k | y) ne
      · exact Prod.ext (same j) rfl
      · rfl
      · exact absurd rfl ne

/-! ## Comparing two numbers -/

section

/-- The value of the first `m` binary digits, the smallest digit first. -/
def value (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => value x m + if x m then 2^m else 0

/-- Keys `2 j` are the digits of `X`, keys `2 j + 1` are the digits of `Y`, for `j ≤ d`. Gate `j`
can be dropped while the first `j + 1` digits of `X` are at most those of `Y`. It has three sides.
At each of them it lets one of its three neighbours stand in the way: digit `j` of `X` being 1, digit
`j` of `Y` being 0, or the gate before it being raised. -/
def compare (d : Nat) : Plan (2 * (d+1)) (d+1) where
  bad i := decide (i.val % 2 = 0)
  sides _ := 2
  key k y i := (decide (i.val = 2 * k.val) && decide (y ≠ 0)) ||
    (decide (i.val = 2 * k.val + 1) && decide (y ≠ 1))
  gate k y j := decide (j.val + 1 = k.val) && decide (y ≠ 2)
  out := ⟨d, Nat.lt_succ_self d⟩
  earlier k y j h := by
    have := of_decide_eq_true ((Bool.and_eq_true_iff _ _).1 h).1
    omega
  key_mid k a y b i h h' e := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    omega
  gate_mid k a y b j h h' e := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    omega

theorem value_lt (x : Nat → Bool) : ∀ m, value x m < 2^m
  | 0 => Nat.one_pos
  | m+1 => by
    have := value_lt x m
    have e : 2^(m+1) = 2^m * 2 := Nat.pow_succ 2 m
    unfold value
    split <;> omega

/-- Digit `j` of `X` and of `Y`. -/
def digitX (d : Nat) (s : Fin (2 * (d+1)) → Bool) (j : Nat) : Bool := get s (2 * j)
def digitY (d : Nat) (s : Fin (2 * (d+1)) → Bool) (j : Nat) : Bool := get s (2 * j + 1)

theorem key_even {d : Nat} {s : Fin (2 * (d+1)) → Bool} {k y : Nat} {hk : k < d + 1} :
    (∀ i, (compare d).key ⟨k, hk⟩ y i = true → s i ≠ (compare d).bad i) ↔
      (y ≠ 0 → digitX d s k = false) ∧ (y ≠ 1 → digitY d s k = true) := by
  have a : 2 * k < 2 * (d+1) := by omega
  have b : 2 * k + 1 < 2 * (d+1) := by omega
  constructor
  · intro h
    constructor
    · intro e
      have := h ⟨2 * k, a⟩ (by simp [compare, e])
      unfold digitX
      rw [get_lt _ a]
      cases g : s ⟨2 * k, a⟩
      · rfl
      · rw [g] at this; exact absurd (by simp [compare]) this
    · intro e
      have := h ⟨2 * k + 1, b⟩ (by simp [compare, e])
      unfold digitY
      rw [get_lt _ b]
      cases g : s ⟨2 * k + 1, b⟩
      · rw [g] at this; exact absurd (by simp [compare]; omega) this
      · rfl
  · rintro ⟨h, h'⟩ i e
    simp only [compare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
    rcases e with ⟨e, f⟩ | ⟨e, f⟩
    · have := h f
      unfold digitX at this
      rw [get_lt _ a] at this
      rw [show i = ⟨2 * k, a⟩ from Fin.ext e, this]
      simp [compare]
    · have := h' f
      unfold digitY at this
      rw [get_lt _ b] at this
      rw [show i = ⟨2 * k + 1, b⟩ from Fin.ext e, this]
      simp [compare]; omega

/-- Gate `k` can be dropped exactly while the first `k + 1` digits of `X` are at most those of
`Y`. -/
theorem compare_drops {d : Nat} (s : Fin (2 * (d+1)) → Bool) : ∀ k (hk : k < d + 1),
    Drops (compare d) s ⟨k, hk⟩ ↔
      value (digitX d s) (k+1) ≤ value (digitY d s) (k+1)
  | 0, hk => by
    rw [drops_iff]
    have gates : ∀ y, ∀ j, (compare d).gate ⟨0, hk⟩ y j = true → Drops (compare d) s j := by
      intro y j h
      simp [compare] at h
    constructor
    · rintro ⟨y, _, b, _⟩
      have b := key_even.1 b
      by_cases e : y = 0
      · have := b.2 (by omega)
        simp only [value, this]; split <;> simp
      · have := b.1 e
        simp only [value, this]; simp
    · intro h
      cases x : digitX d s 0 with
      | false => exact ⟨1, by show 1 ≤ 2; omega, key_even.2 ⟨fun _ => x, fun h => absurd rfl h⟩,
          gates 1⟩
      | true =>
        have : digitY d s 0 = true := by
          cases y : digitY d s 0
          · simp [value, x, y] at h
          · rfl
        exact ⟨0, Nat.zero_le _, key_even.2 ⟨fun h => absurd rfl h, fun _ => this⟩, gates 0⟩
  | k+1, hk => by
    have ih := compare_drops s k (by omega)
    have gates : ∀ y, (∀ j, (compare d).gate ⟨k+1, hk⟩ y j = true → Drops (compare d) s j) ↔
        (y ≠ 2 → value (digitX d s) (k+1) ≤ value (digitY d s) (k+1)) := by
      intro y
      constructor
      · intro h e
        exact ih.1 (h ⟨k, by omega⟩ (by simp [compare, e]))
      · intro h j e
        simp only [compare, Bool.and_eq_true, decide_eq_true_eq] at e
        rw [show j = ⟨k, by omega⟩ from Fin.ext (by
          have : j.val + 1 = k + 1 := e.1
          show j.val = k; omega)]
        exact ih.2 (h e.2)
    have bx := value_lt (digitX d s) (k+1)
    have b_y := value_lt (digitY d s) (k+1)
    have vx : value (digitX d s) (k+1+1) =
      value (digitX d s) (k+1) + if digitX d s (k+1) then 2^(k+1) else 0 := rfl
    have vy : value (digitY d s) (k+1+1) =
      value (digitY d s) (k+1) + if digitY d s (k+1) then 2^(k+1) else 0 := rfl
    rw [vx, vy, drops_iff]
    constructor
    · rintro ⟨y, _, b, c⟩
      have b := key_even.1 b
      have c := (gates y).1 c
      cases x : digitX d s (k+1) <;> cases z : digitY d s (k+1) <;> simp
      · by_cases e : y = 2
        · have := b.2 (by omega); rw [z] at this; cases this
        · exact c e
      · omega
      · exfalso
        by_cases e : y = 0
        · have := b.2 (by omega); rw [z] at this; cases this
        · have := b.1 e; rw [x] at this; cases this
      · by_cases e : y = 2
        · have := b.1 (by omega); rw [x] at this; cases this
        · exact c e
    · intro h
      cases x : digitX d s (k+1) <;> cases z : digitY d s (k+1) <;> rw [x, z] at h <;>
        simp at h
      · exact ⟨1, by show 1 ≤ 2; omega, key_even.2 ⟨fun _ => x, fun h => absurd rfl h⟩,
          (gates 1).2 fun _ => h⟩
      · exact ⟨2, Nat.le_refl 2, key_even.2 ⟨fun _ => x, fun _ => z⟩,
          (gates 2).2 fun h => absurd rfl h⟩
      · omega
      · exact ⟨0, Nat.zero_le _, key_even.2 ⟨fun h => absurd rfl h, fun _ => z⟩,
          (gates 0).2 fun _ => h⟩

/-- **A lock that compares.** Two numbers `X` and `Y` with `d + 1` binary digits are set with
`2 (d + 1)` keys. With one more plate for each digit and a bolt, the bolt can be out exactly while
`X ≤ Y`. Each gate plate has three sides and touches at most three other plates. -/
theorem compare_lock (d : Nat) :
    Plays (lock (compare d)) (shown : Fin (2 * (d+1)) ⊕ Unit → Part (2 * (d+1)) (d+1))
      fun s => s (.inr ()) = true →
        value (digitX d fun i => s (.inl i)) (d+1) ≤ value (digitY d fun i => s (.inl i)) (d+1) := by
  have := condition_lock (compare d)
  have e : Waits (compare d) = fun s => s (.inr ()) = true →
      value (digitX d fun i => s (.inl i)) (d+1) ≤ value (digitY d fun i => s (.inl i)) (d+1) := by
    funext s
    exact propext (imp_congr_right fun _ => compare_drops _ d (Nat.lt_succ_self d))
  rwa [e] at this

end

end ConditionLock
