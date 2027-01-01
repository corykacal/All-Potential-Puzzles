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

/-! Constructive direction. True traverses a row as specified and false goes back. -/
abbrev Record (E : Type) := List (E × Bool)

inductive Walk (G : Network S E) : S → Record E → S → Prop where
  | nil (x) : Walk G x [] x
  | go (e : E) {r z} : Walk G (G.dst e) r z → Walk G (G.src e) ((e,true)::r) z
  | back (e : E) {r z} : Walk G (G.src e) r z → Walk G (G.dst e) ((e,false)::r) z

def encode (xs : List E) : Record E := xs.map (fun e => (e,true))

def price (c : E → Nat) (r : Record E) := cost (fun d : E × Bool => c d.1) r

/-- The first condition is exact for forward walks. The second is a sufficient
    local certificate. It need not be necessary on a particular board. -/
def Certified (G : Network S E) (w c : E → Nat) (P : S → Nat) (B : Nat) :=
  ∀ e, P (G.src e) + c e = P (G.dst e) + w e ∧
       P (G.src e) + B < P (G.dst e) + c e

variable {w c : E → Nat} {P : S → Nat} {B : Nat}

theorem lift {xs : List E} (h : Certified G w c P B) (p : Path G s xs t) :
    Walk G s (encode xs) t ∧ P s + price c (encode xs) = P t + cost w xs := by
  induction p with
  | nil => exact ⟨Walk.nil _,rfl⟩
  | @cons e es z _ ih =>
    refine ⟨Walk.go e ih.1, ?_⟩
    change P (G.src e) + (c e + price c (encode es)) = P z + (w e + cost w es)
    have a := (h e).1
    omega

theorem dichotomy {r : Record E} (h : Certified G w c P B) (p : Walk G s r t) :
    (∃ xs, Path G s xs t ∧ r = encode xs ∧ P s + price c r = P t + cost w xs)
    ∨ P t + B < P s + price c r := by
  induction p with
  | nil => exact Or.inl ⟨[],Path.nil _,rfl,rfl⟩
  | @go e r z _ ih =>
    have step := (h e).1
    cases ih with
    | inl good =>
      obtain ⟨xs,valid,equal,amount⟩ := good
      left
      refine ⟨e::xs,Path.cons e valid, ?_, ?_⟩
      · rw [equal]; rfl
      · change P (G.src e) + (c e + price c r) = P z + (w e + cost w xs)
        omega
    | inr bad =>
      right
      change P z + B < P (G.src e) + (c e + price c r)
      omega
  | @back e r z _ ih =>
    right
    have step := (h e).2
    change P z + B < P (G.dst e) + (c e + price c r)
    cases ih with
    | inl good =>
      obtain ⟨xs,_,_,amount⟩ := good
      omega
    | inr bad => omega

/-- The complete records below the shifted price ceiling are exactly the
    encodings of directed records under the original budget. -/
theorem exact_records {r : Record E} (h : Certified G w c P B) :
    (Walk G s r t ∧ P s + price c r ≤ P t + B) ↔
    ∃ xs, Path G s xs t ∧ r = encode xs ∧ cost w xs ≤ B := by
  constructor
  · rintro ⟨p,limit⟩
    cases dichotomy h p with
    | inl good =>
      obtain ⟨xs,valid,eq,amount⟩ := good
      exact ⟨xs,valid,eq,by omega⟩
    | inr bad => omega
  · rintro ⟨xs,p,rfl,limit⟩
    obtain ⟨run,eq⟩ := lift h p
    exact ⟨run,by omega⟩

theorem unique_encoding {xs ys : List E} (h : encode xs = encode ys) : xs = ys := by
  have a := congrArg (List.map Prod.fst) h
  simp [encode,List.map_map,Function.comp_def] at a
  exact a

/-- Any natural rank increasing on each row yields a positive symmetric price
    and a complete certifier, without copying states into extra layers. -/
theorem compile (G : Network S E) (w : E → Nat) (B : Nat) (rank : S → Nat)
    (inc : ∀ e, rank (G.src e) < rank (G.dst e)) :
    ∃ P c, Certified G w c P B ∧ ∀ e, 0 < c e := by
  let K := B/2 + 1
  let Q := fun x => rank x * K
  have gap (e : E) : Q (G.src e) + K ≤ Q (G.dst e) := by
    have h := Nat.mul_le_mul_right K (show rank (G.src e) + 1 ≤ rank (G.dst e) from inc e)
    rw [Nat.add_mul,Nat.one_mul] at h
    exact h
  have big : B < K + K := by
    change B < B/2 + 1 + (B/2 + 1)
    omega
  refine ⟨Q,fun e => w e + (Q (G.dst e) - Q (G.src e)),?_,?_⟩
  · intro e
    have a := gap e
    constructor <;> dsimp only <;> omega
  · intro e
    have a := gap e
    dsimp only
    omega

end Prices
