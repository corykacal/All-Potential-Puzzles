prelude
import Init

/-!
Symmetric row prices certifying a directed algorithm.
One physical traversal is an identified edge with a direction. Reversing it
is a different record even if a second row joins the same stations.
No spatial metric or one-way mechanism is assumed.
-/

namespace Prices

variable {S E : Type}

structure Network (S E : Type) where
  src : E → S
  dst : E → S

/-- An ordered directed walk. The list preserves the physical row identities. -/
inductive Path (G : Network S E) : S → List E → S → Prop where
  | nil (x) : Path G x [] x
  | cons (e : E) {es z} : Path G (G.dst e) es z → Path G (G.src e) (e :: es) z

variable {G : Network S E} {s t : S}

def cost (c : E → Nat) : List E → Nat
  | [] => 0
  | e :: es => c e + cost c es

/-- Only the directed prefix and suffix have to be cheap. -/
def Live (G : Network S E) (s t : S) (c : E → Nat) (cap : Nat) (e : E) : Prop :=
  ∃ a b, Path G s a (G.src e) ∧ Path G (G.dst e) b t ∧
    cost c a + c e + cost c b ≤ cap

/-- A single backwards crossing between directed walks must exceed the cap. -/
def RejectSingle (G : Network S E) (s t : S) (c : E → Nat) (cap : Nat) : Prop :=
  ∀ e a b, Path G s a (G.dst e) → Path G (G.src e) b t →
    cap < cost c a + c e + cost c b

theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases y : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := y
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_lt (fun lt => y ⟨m, lt, hm⟩)⟩

noncomputable def best (P : Nat → Prop) : Nat := by
  letI := Classical.propDecidable (∃ n, P n)
  exact if h : ∃ n, P n then Classical.choose (least h) else 0

theorem best_spec {P : Nat → Prop} {n : Nat} (hn : P n) :
    P (best P) ∧ best P ≤ n := by
  letI := Classical.propDecidable (∃ n, P n)
  have h : ∃ n, P n := ⟨n,hn⟩
  unfold best
  rw [dif_pos h]
  have a := Classical.choose_spec (least h)
  exact ⟨a.1,a.2 n hn⟩

def DistanceSet (G : Network S E) (c : E → Nat) (x y : S) (k : Nat) :=
  ∃ a, Path G x a y ∧ cost c a = k

noncomputable def D (G : Network S E) (c : E → Nat) (x y : S) :=
  best (DistanceSet G c x y)

theorem distance {x y : S} {a : List E} (h : Path G x a y) (c : E → Nat) :
    (∃ b, Path G x b y ∧ cost c b = D G c x y) ∧ D G c x y ≤ cost c a :=
  best_spec (P := DistanceSet G c x y) (n := cost c a) ⟨a,h,rfl⟩

/-- A necessary strict order, independent of any source cost or encoding rule. -/
theorem live_order {c : E → Nat} {cap : Nat} (reject : RejectSingle G s t c cap) :
    ∃ r : S → Int, ∀ e, Live G s t c cap e → r (G.src e) < r (G.dst e) := by
  refine ⟨fun v => (D G c s v : Int) - D G c v t, ?_⟩
  intro e use
  obtain ⟨a,b,ha,hb,hcost⟩ := use
  have pa := (distance ha c).2
  have pb := (distance hb c).2
  obtain ⟨x,hx,ex⟩ := (distance (Path.cons e hb) c).1
  have join : ∀ {u v w : S} {p q : List E}, Path G u p v → Path G v q w →
      Path G u (p ++ q) w := by
    intro u v w p q h
    induction h with
    | nil => exact fun h => h
    | cons f _ ih => exact fun h => Path.cons f (ih h)
  obtain ⟨y,hy,ey⟩ := (distance (join ha (Path.cons e (Path.nil _))) c).1
  have cut := reject e y x hy hx
  dsimp only
  omega

theorem no_live_cycle {c : E → Nat} {cap : Nat} (reject : RejectSingle G s t c cap)
    (all : ∀ e, Live G s t c cap e) {u : S} {es : List E}
    (cycle : Path G u es u) : es = [] := by
  obtain ⟨r,order⟩ := live_order reject
  have progress : ∀ {x y es}, Path G x es y → (x = y ∧ es = []) ∨ r x < r y := by
    intro x y es route
    induction route with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons e _ ih =>
      right
      have step := order e (all e)
      cases ih with
      | inl h => rw [← h.1]; exact step
      | inr h => exact Int.lt_trans step h
  exact (progress cycle).elim (fun h => h.2) (fun h => False.elim (Int.lt_irrefl _ h))

end Prices
