/-!
When can one price for both directions enforce a directed puzzle? This file proves
both theorems of research/universal/prices.md. Append to Prices.lean and StationBound.lean.

A source puzzle is a directed network with a weight on every arc and a budget.
Its solutions are the walks that reach the finish for the first time within the
budget. Keep only the arcs that occur in some solution. On the board a player may
use every remaining arc in both directions at one price. We want the plays within
a single cap to be exactly the solutions.

* `exact_iff`: with finitely many arcs such prices exist exactly when the remaining
  arcs contain no directed cycle.
* `endpoint_iff`: the same when walks may pass the finish and only have to end there.
* `potential`: if the prices only shift the totals of all solutions by one constant,
  then every price is the weight plus a difference of potentials.
-/
namespace PriceTheorem
open Prices (Network Path Walk cost encode)

variable {V E : Type}

structure Source (V E : Type) where
  net : Network V E
  weight : E → Nat
  start : V
  finish : V
  apart : start ≠ finish
  budget : Nat

/-- The arcs of a walk that stops at its first visit of the finish. -/
inductive Route (P : Source V E) : V → List E → Prop where
  | stop : Route P P.finish []
  | step (e : E) {es : List E} : P.net.src e ≠ P.finish → Route P (P.net.dst e) es →
      Route P (P.net.src e) (e::es)

def Solution (P : Source V E) (es : List E) : Prop :=
  Route P P.start es ∧ cost P.weight es ≤ P.budget

/-- A list contains every element of the type. -/
def Finite (A : Type) : Prop := ∃ l : List A, ∀ a, a ∈ l

variable {P : Source V E}

/-! ## Pieces of solutions -/

theorem cost_append (w : E → Nat) (a b : List E) : cost w (a ++ b) = cost w a + cost w b := by
  induction a with
  | nil => rw [List.nil_append]; exact (Nat.zero_add _).symm
  | cons e a ih =>
    show w e + cost w (a ++ b) = w e + cost w a + cost w b
    rw [ih,Nat.add_assoc]

/-- A walk from the start that has not yet left the finish. -/
inductive Ahead (P : Source V E) : List E → V → Prop where
  | here : Ahead P [] P.start
  | more {pre : List E} (e : E) : Ahead P pre (P.net.src e) → P.net.src e ≠ P.finish →
      Ahead P (pre ++ [e]) (P.net.dst e)

theorem Ahead.join {pre : List E} {v : V} (h : Ahead P pre v) : ∀ {post : List E},
    Route P v post → Route P P.start (pre ++ post) := by
  induction h with
  | here => exact fun r => r
  | @more pre e _ ne ih =>
    intro post r
    rw [List.append_assoc]
    exact ih (.step e ne r)

theorem Ahead.split {pre : List E} {v : V} (h : Ahead P pre v) : ∀ {es : List E},
    Route P v es → ∀ a b, es = a ++ b → ∃ u, Ahead P (pre ++ a) u ∧ Route P u b := by
  intro es r
  induction r generalizing pre with
  | stop =>
    intro a b e
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil.mp e.symm
    exact ⟨_,by rw [List.append_nil]; exact h,.stop⟩
  | step e ne r ih =>
    intro a b eq
    cases a with
    | nil =>
      cases eq
      exact ⟨_,by rw [List.append_nil]; exact h,.step e ne r⟩
    | cons c a =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      obtain ⟨u,x,y⟩ := ih (h.more e ne) a b eq'
      exact ⟨u,by rw [List.append_assoc] at x; exact x,y⟩

/-- The arc occurs in some solution. -/
def Useful (P : Source V E) (e : E) : Prop := ∃ es, Solution P es ∧ e ∈ es

/-- The two sides of a useful arc. -/
theorem Useful.sides {e : E} (h : Useful P e) : ∃ pre post, Ahead P pre (P.net.src e) ∧
    P.net.src e ≠ P.finish ∧ Route P (P.net.dst e) post ∧ Solution P (pre ++ e::post) := by
  obtain ⟨es,sol,mem⟩ := h
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  obtain ⟨u,a,r⟩ := Ahead.here.split sol.1 pre (e::post) rfl
  rw [List.nil_append] at a
  cases r with
  | step _ ne r => exact ⟨pre,post,a,ne,r,sol⟩

/-- f gives the least weight that is still needed, or something above the budget. -/
structure Rest (P : Source V E) (f : V → Nat) : Prop where
  low : ∀ v es, Route P v es → f v ≤ cost P.weight es
  hit : ∀ v, f v ≤ P.budget → ∃ es, Route P v es ∧ cost P.weight es = f v

theorem rest_exists (P : Source V E) : ∃ f, Rest P f := by
  have each : ∀ v, ∃ n, (∀ es, Route P v es → n ≤ cost P.weight es) ∧
      (n ≤ P.budget → ∃ es, Route P v es ∧ cost P.weight es = n) := by
    intro v
    by_cases h : ∃ n es, Route P v es ∧ cost P.weight es = n
    · obtain ⟨n,⟨es,r,e⟩,least⟩ := Prices.least h
      exact ⟨n,fun es r => least _ ⟨es,r,rfl⟩,fun _ => ⟨es,r,e⟩⟩
    exact ⟨P.budget+1,fun es r => (h ⟨_,es,r,rfl⟩).elim,
      fun le => (Nat.not_succ_le_self _ le).elim⟩
  exact ⟨fun v => Classical.choose (each v),fun v => (Classical.choose_spec (each v)).1,
    fun v => (Classical.choose_spec (each v)).2⟩

/-! ## The board on the same places -/

/-- A play on the useful arcs in both directions up to the first visit of the
finish. True means forward. -/
inductive Play (P : Source V E) : V → List (E × Bool) → Prop where
  | stop : Play P P.finish []
  | go (e : E) {q : List (E × Bool)} : Useful P e → P.net.src e ≠ P.finish →
      Play P (P.net.dst e) q → Play P (P.net.src e) ((e,true)::q)
  | back (e : E) {q : List (E × Bool)} : Useful P e → P.net.dst e ≠ P.finish →
      Play P (P.net.src e) q → Play P (P.net.dst e) ((e,false)::q)

/-- Both directions cost the same. -/
def bill (c : E → Nat) (q : List (E × Bool)) : Nat := cost (fun m => c m.1) q

theorem bill_encode (c : E → Nat) (es : List E) : bill c (encode es) = cost c es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (c e + ·) ih

/-- The plays within the cap are exactly the solutions, read forwards. -/
def Exact (P : Source V E) (c : E → Nat) (cap : Nat) : Prop :=
  ∀ q, (Play P P.start q ∧ bill c q ≤ cap) ↔ ∃ es, Solution P es ∧ q = encode es

/-- No directed cycle consists of arcs from the given set. -/
def Acyclic (G : Network V E) (A : E → Prop) : Prop :=
  ∀ v es, es ≠ [] → (∀ e ∈ es, A e) → ¬ Path G v es v

/-! ## Necessity -/

theorem rises {G : Network V E} {A : E → Prop} (r : V → Int)
    (up : ∀ e, A e → r (G.src e) < r (G.dst e)) {x y : V} {es : List E} (h : Path G x es y) :
    (∀ e ∈ es, A e) → (es = [] ∧ x = y) ∨ r x < r y := by
  induction h with
  | nil => exact fun _ => .inl ⟨rfl,rfl⟩
  | cons e _ ih =>
    intro all
    have first := up e (all e (List.mem_cons_self _ _))
    rcases ih fun f hf => all f (List.mem_cons_of_mem _ hf) with ⟨_,rfl⟩|h
    · exact .inr first
    exact .inr (Int.lt_trans first h)

theorem acyclic_of_rank {G : Network V E} {A : E → Prop} (r : V → Int)
    (up : ∀ e, A e → r (G.src e) < r (G.dst e)) : Acyclic G A := by
  intro v es ne all h
  rcases rises r up h all with ⟨e,_⟩|h
  · exact ne e
  exact Int.lt_irrefl _ h

/-- The useful arcs in the form used by StationBound. -/
def plain (P : Source V E) (c : E → Nat) : StationBound.Board V where
  goal x := x = P.finish
  row x y k := ∃ e, Useful P e ∧ P.net.src e = x ∧ P.net.dst e = y ∧ c e = k

theorem replay {c : E → Nat} {x : V} {k : Nat} {turned : Bool}
    (h : StationBound.Play (plain P c) x k turned) :
    ∃ q, Play P x q ∧ bill c q = k ∧ (turned = true → ∃ m ∈ q, m.2 = false) := by
  induction h with
  | stop g =>
    cases (show _ = P.finish from g)
    exact ⟨[],.stop,rfl,fun h => nomatch h⟩
  | go ng row _ ih =>
    obtain ⟨e,use,rfl,rfl,rfl⟩ := row
    obtain ⟨q,play,eq,old⟩ := ih
    refine ⟨(e,true)::q,.go e use ng play,congrArg (c e + ·) eq,fun h => ?_⟩
    obtain ⟨m,hm,back⟩ := old h
    exact ⟨m,List.mem_cons_of_mem _ hm,back⟩
  | back ng row _ ih =>
    obtain ⟨e,use,rfl,rfl,rfl⟩ := row
    obtain ⟨q,play,eq,_⟩ := ih
    exact ⟨(e,false)::q,.back e use ng play,congrArg (c e + ·) eq,
      fun _ => ⟨_,List.mem_cons_self _ _,rfl⟩⟩

theorem finish_of {c : E → Nat} {v : V} {es : List E} (h : Route P v es) :
    (∀ e ∈ es, Useful P e) → ∃ xs, StationBound.Finish (plain P c) v xs (cost c es) := by
  induction h with
  | stop => exact fun _ => ⟨[],.stop rfl⟩
  | step e ne _ ih =>
    intro all
    obtain ⟨xs,f⟩ := ih fun f hf => all f (List.mem_cons_of_mem _ hf)
    exact ⟨P.net.dst e::xs,.step ne ⟨e,all e (List.mem_cons_self _ _),rfl,rfl,rfl⟩ f⟩

theorem prefix_of {c : E → Nat} {v : V} {pre : List E} (h : Ahead P pre v) :
    (∀ e ∈ pre, Useful P e) → StationBound.Prefix (plain P c) P.start v (cost c pre) := by
  induction h with
  | here => exact fun _ => .here
  | @more pre e _ ne ih =>
    intro all
    rw [cost_append]
    exact .extend (ih fun f hf => all f (List.mem_append_of_mem_left _ hf)) ne
      ⟨e,all e (List.mem_append_of_mem_right _ (List.mem_cons_self _ _)),rfl,rfl,rfl⟩

/-- Exact prices order the places along every useful arc. -/
theorem ordered {c : E → Nat} {cap : Nat} (h : Exact P c cap) :
    ∃ r : V → Int, ∀ e, Useful P e → r (P.net.src e) < r (P.net.dst e) := by
  have safe : StationBound.NoReverse (plain P c) P.start cap := by
    intro k play
    obtain ⟨q,run,eq,turned⟩ := replay play
    apply Nat.lt_of_not_le
    intro cheap
    obtain ⟨m,hm,back⟩ := turned rfl
    obtain ⟨es,_,rfl⟩ := (h q).mp ⟨run,eq ▸ cheap⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
    cases back
  have cert := StationBound.derive safe
  refine ⟨StationBound.rank (plain P c) cap (StationBound.arrival (plain P c) P.start cap)
    (StationBound.remaining (plain P c) cap),fun e use => ?_⟩
  obtain ⟨pre,post,ahead,ne,route,sol⟩ := use.sides
  have all : ∀ f ∈ pre ++ e::post, Useful P f := fun f hf => ⟨_,sol,hf⟩
  have total := ((h _).mpr ⟨_,sol,rfl⟩).2
  rw [bill_encode,cost_append] at total
  have total : cost c pre + (c e + cost c post) ≤ cap := total
  have first := prefix_of (c:=c) ahead fun f hf => all f (List.mem_append_of_mem_left _ hf)
  obtain ⟨xs,last⟩ := finish_of (c:=c) route fun f hf =>
    all f (List.mem_append_of_mem_right _ (List.mem_cons_of_mem _ hf))
  have a := (StationBound.least_spec (StationBound.Prefix (plain P c) P.start (P.net.src e))
    (cap+1)).2.1 _ first
  have b := (StationBound.least_spec
    (fun b => ∃ xs, StationBound.Finish (plain P c) (P.net.dst e) xs b) (cap+1)).2.1 _ ⟨xs,last⟩
  refine cert.edge ne ⟨e,use,rfl,rfl,rfl⟩ ?_
  show StationBound.leastBelow _ _ + c e + StationBound.leastBelow _ _ ≤ cap
  omega

/-! ## Sufficiency -/

/-- A finite set of arcs without a directed cycle can be ranked. -/
theorem topological (G : Network V E) (l : List E) (h : Acyclic G (· ∈ l)) :
    ∃ r : V → Nat, ∀ e ∈ l, r (G.src e) < r (G.dst e) := by
  induction l with
  | nil => exact ⟨fun _ => 0,fun _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨r,up⟩ := ih fun v es ne all => h v es ne fun e he => List.mem_cons_of_mem _ (all e he)
    -- everything that can be reached from the head of the new arc moves up
    let Below := fun x => ∃ es, (∀ e ∈ es, e ∈ l) ∧ Path G (G.dst a) es x
    have snoc : ∀ {x y : V} {es : List E} (e : E), Path G x es y → y = G.src e →
        Path G x (es ++ [e]) (G.dst e) := by
      intro x y es e p
      induction p with
      | nil => intro h; cases h; exact .cons e (.nil _)
      | cons f _ ih => exact fun h => .cons f (ih h)
    have not : ¬ Below (G.src a) := by
      rintro ⟨es,all,p⟩
      refine h _ (a::es) (fun e => nomatch e) ?_ (.cons a p)
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact List.mem_cons_self _ _
      exact List.mem_cons_of_mem _ (all e he)
    letI := fun x => Classical.propDecidable (Below x)
    refine ⟨fun x => if Below x then r x + (r (G.src a) + 1) else r x,fun e he => ?_⟩
    show (if Below (G.src e) then _ else _) < (if Below (G.dst e) then _ else _)
    rcases List.mem_cons.mp he with rfl|he
    · rw [if_neg not,if_pos ⟨[],⟨fun _ h => (nomatch h),.nil _⟩⟩]
      omega
    have lt := up e he
    by_cases b : Below (G.src e)
    · obtain ⟨es,all,p⟩ := b
      have b' : Below (G.dst e) := by
        refine ⟨es ++ [e],fun f hf => ?_,snoc e p rfl⟩
        rcases List.mem_append.mp hf with hf|hf
        · exact all f hf
        rw [List.mem_singleton.mp hf]
        exact he
      rw [if_pos ⟨es,all,p⟩,if_pos b']
      omega
    rw [if_neg b]
    split <;> omega

/-- The network that keeps only the arcs of a set. -/
def keep (G : Network V E) (A : E → Prop) : Network V {e // A e} where
  src e := G.src e.val
  dst e := G.dst e.val

theorem ranked (G : Network V E) {A : E → Prop} (fin : Finite E) (h : Acyclic G A) :
    ∃ r : V → Nat, ∀ e : {e // A e}, r ((keep G A).src e) < r ((keep G A).dst e) := by
  obtain ⟨l,all⟩ := fin
  letI := fun e => Classical.propDecidable (A e)
  obtain ⟨r,up⟩ := topological G (l.filter fun e => decide (A e)) fun v es ne some =>
    h v es ne fun e he => of_decide_eq_true (List.mem_filter.mp (some e he)).2
  exact ⟨r,fun e => up e.val (List.mem_filter.mpr ⟨all _,decide_eq_true e.property⟩)⟩

/-- Extend prices from the kept arcs to all arcs. -/
theorem spread {A : E → Prop} (c : {e // A e} → Nat) (pos : ∀ e, 0 < c e) :
    ∃ d : E → Nat, (∀ e, d e.val = c e) ∧ ∀ e, 0 < d e := by
  letI := fun e => Classical.propDecidable (A e)
  refine ⟨fun e => if h : A e then c ⟨e,h⟩ else 1,fun e => dif_pos e.property,fun e => ?_⟩
  show 0 < if h : A e then c ⟨e,h⟩ else 1
  split
  · exact pos _
  exact Nat.one_pos

theorem cost_map {A B : Type} (f : B → Nat) (g : A → B) (xs : List A) :
    cost f (xs.map g) = cost (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f (g a) + ·) ih

/-- Lists of kept arcs. -/
theorem lower {A : E → Prop} (es : List E) (all : ∀ e ∈ es, A e) :
    ∃ xs : List {e // A e}, xs.map Subtype.val = es := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨xs,h⟩ := ih fun f hf => all f (List.mem_cons_of_mem _ hf)
    exact ⟨⟨e,all e (List.mem_cons_self _ _)⟩::xs,congrArg (e :: ·) h⟩

theorem cost_kept {A : E → Prop} {c : {e // A e} → Nat} {d : E → Nat} (same : ∀ e, d e.val = c e)
    (xs : List {e // A e}) : cost d (xs.map Subtype.val) = cost c xs := by
  rw [cost_map]
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    show d e.val + _ = c e + _
    rw [same,ih]

/-- Every play is a walk in the kept network. -/
theorem play_walk {v : V} {q : List (E × Bool)} (h : Play P v q) :
    ∃ q' : List ({e // Useful P e} × Bool), Walk (keep P.net (Useful P)) v q' P.finish ∧
      q = q'.map fun m => (m.1.val,m.2) := by
  induction h with
  | stop => exact ⟨[],.nil _,rfl⟩
  | go e use _ _ ih =>
    obtain ⟨q,w,rfl⟩ := ih
    exact ⟨(⟨e,use⟩,true)::q,.go (G := keep P.net (Useful P)) ⟨e,use⟩ w,rfl⟩
  | back e use _ _ ih =>
    obtain ⟨q,w,rfl⟩ := ih
    exact ⟨(⟨e,use⟩,false)::q,.back (G := keep P.net (Useful P)) ⟨e,use⟩ w,rfl⟩

theorem play_route {v : V} {q : List (E × Bool)} (h : Play P v q) :
    ∀ es, q = encode es → Route P v es := by
  induction h with
  | stop =>
    intro es eq
    cases es with
    | nil => exact .stop
    | cons => exact nomatch eq
  | go e _ ne _ ih =>
    intro es eq
    cases es with
    | nil => exact nomatch eq
    | cons f es =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      cases a
      exact .step e ne (ih es b)
  | back e _ _ _ _ =>
    intro es eq
    cases es with
    | nil => exact nomatch eq
    | cons f es =>
      obtain ⟨a,_⟩ := List.cons.inj eq
      cases a

theorem route_play {v : V} {es : List E} (h : Route P v es) :
    (∀ e ∈ es, Useful P e) → Play P v (encode es) := by
  induction h with
  | stop => exact fun _ => .stop
  | step e ne _ ih =>
    exact fun all => .go e (all e (List.mem_cons_self _ _)) ne
      (ih fun f hf => all f (List.mem_cons_of_mem _ hf))

theorem route_path {A : E → Prop} {v : V} {es : List E} (h : Route P v es) :
    ∀ xs : List {e // A e}, xs.map Subtype.val = es → Path (keep P.net A) v xs P.finish := by
  induction h with
  | stop =>
    intro xs eq
    rw [List.map_eq_nil.mp eq]
    exact .nil _
  | step e _ _ ih =>
    intro xs eq
    cases xs with
    | nil => exact nomatch eq
    | cons x xs =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      exact .cons (G := keep P.net A) x (ih xs eq')

/-- Without a cycle there are positive prices that accept exactly the solutions.
They add the same amount to every solution. -/
theorem priced (fin : Finite E) (some : ∃ es, Solution P es)
    (h : Acyclic P.net (Useful P)) : ∃ c cap, ∃ shift : Int, (∀ e, 0 < c e) ∧ Exact P c cap ∧
      ∀ es, Solution P es → (cost c es : Int) = cost P.weight es + shift := by
  obtain ⟨r,up⟩ := ranked P.net fin h
  obtain ⟨pot,c,cert,pos⟩ := Prices.compile (keep P.net (Useful P)) (fun e => P.weight e.val)
    P.budget r up
  obtain ⟨d,same,dpos⟩ := spread c pos
  have paid : ∀ es, Solution P es → pot P.start + cost d es = pot P.finish + cost P.weight es := by
    intro es sol
    obtain ⟨xs,rfl⟩ := lower (A := Useful P) es fun e he => ⟨_,sol,he⟩
    have a := (Prices.lift cert (route_path sol.1 xs rfl)).2
    have b : Prices.price c (encode xs) = cost c xs := bill_encode c xs
    rw [b] at a
    rw [cost_kept same,cost_map]
    exact a
  have room : pot P.start ≤ pot P.finish + P.budget := by
    obtain ⟨es,sol⟩ := some
    have := paid es sol
    have := sol.2
    omega
  refine ⟨d,pot P.finish + P.budget - pot P.start,pot P.finish - pot P.start,dpos,?_,?_⟩
  · intro q
    constructor
    · rintro ⟨play,cheap⟩
      obtain ⟨q',walk,eq⟩ := play_walk play
      have bills : bill d q = Prices.price c q' := by
        rw [eq]
        unfold bill Prices.price
        rw [cost_map]
        congr 1
        exact funext fun m => same m.1
      obtain ⟨xs,_,rfl,low⟩ := (Prices.exact_records cert).mp ⟨walk,by omega⟩
      have back : q = encode (xs.map Subtype.val) := by
        rw [eq]
        unfold encode
        rw [List.map_map,List.map_map]
        rfl
      exact ⟨_,⟨play_route play _ back,by rw [cost_map]; exact low⟩,back⟩
    rintro ⟨es,sol,rfl⟩
    refine ⟨route_play sol.1 fun e he => ⟨_,sol,he⟩,?_⟩
    have := paid es sol
    have := sol.2
    rw [bill_encode]
    omega
  intro es sol
  have := paid es sol
  omega

/-- Theorem 1 of the note. One price for both directions is possible exactly when
the useful arcs contain no directed cycle. -/
theorem exact_iff (fin : Finite E) (some : ∃ es, Solution P es) :
    (∃ c cap, (∀ e, 0 < c e) ∧ Exact P c cap) ↔ Acyclic P.net (Useful P) := by
  constructor
  · rintro ⟨c,cap,_,h⟩
    obtain ⟨r,up⟩ := ordered h
    exact acyclic_of_rank r up
  intro h
  obtain ⟨c,cap,_,pos,exact',_⟩ := priced fin some h
  exact ⟨c,cap,pos,exact'⟩

/-! ## Walks that may pass the finish -/

/-- The second convention of the note. Only the last place has to be the finish. -/
def Ending (P : Source V E) (es : List E) : Prop :=
  Path P.net P.start es P.finish ∧ cost P.weight es ≤ P.budget

def Used (P : Source V E) (e : E) : Prop := ∃ es, Ending P es ∧ e ∈ es

def ExactEnding (P : Source V E) (c : {e // Used P e} → Nat) (cap : Nat) : Prop :=
  ∀ q, (Walk (keep P.net (Used P)) P.start q P.finish ∧ Prices.price c q ≤ cap) ↔
    ∃ xs, Ending P (xs.map Subtype.val) ∧ q = encode xs

theorem path_keep {A : E → Prop} {x y : V} {es : List E} (h : Path P.net x es y) :
    ∀ xs : List {e // A e}, xs.map Subtype.val = es → Path (keep P.net A) x xs y := by
  induction h with
  | nil =>
    intro xs eq
    rw [List.map_eq_nil.mp eq]
    exact .nil _
  | cons e _ ih =>
    intro xs eq
    cases xs with
    | nil => exact nomatch eq
    | cons x xs =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      exact .cons (G := keep P.net A) x (ih xs eq')

theorem path_forget {A : E → Prop} {x y : V} {xs : List {e // A e}}
    (h : Path (keep P.net A) x xs y) : Path P.net x (xs.map Subtype.val) y := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (G := P.net) e.val ih

theorem path_cut {G : Network V E} {x y : V} {es : List E} (h : Path G x es y) :
    ∀ a b, es = a ++ b → ∃ u, Path G x a u ∧ Path G u b y := by
  induction h with
  | nil =>
    intro a b eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil.mp eq.symm
    exact ⟨_,.nil _,.nil _⟩
  | cons e p ih =>
    intro a b eq
    cases a with
    | nil => cases eq; exact ⟨_,.nil _,.cons e p⟩
    | cons c a =>
      obtain ⟨rfl,eq'⟩ := List.cons.inj eq
      obtain ⟨u,x,y⟩ := ih a b eq'
      exact ⟨u,.cons _ x,y⟩

theorem walk_of {G : Network V E} {x y : V} {es : List E} (h : Path G x es y) {r : List (E × Bool)}
    {z : V} (w : Walk G y r z) : Walk G x (encode es ++ r) z := by
  induction h with
  | nil => exact w
  | cons e _ ih => exact .go e (ih w)

/-- The same test decides the second convention. -/
theorem endpoint_iff (fin : Finite E) (some : ∃ es, Ending P es) :
    (∃ c cap, (∀ e, 0 < c e) ∧ ExactEnding P c cap) ↔ Acyclic P.net (Used P) := by
  constructor
  · rintro ⟨c,cap,_,h⟩
    have reject : Prices.RejectSingle (keep P.net (Used P)) P.start P.finish c cap := by
      intro e a b pa pb
      apply Nat.lt_of_not_le
      intro cheap
      have walk := walk_of pa (.back e (walk_of pb (.nil _)))
      obtain ⟨xs,_,eq⟩ := (h _).mp ⟨walk,by
        show cost _ (encode a ++ (e,false)::(encode b ++ [])) ≤ cap
        rw [cost_append,List.append_nil]
        show Prices.price c (encode a) + (c e + Prices.price c (encode b)) ≤ cap
        have x : Prices.price c (encode a) = cost c a := bill_encode c a
        have y : Prices.price c (encode b) = cost c b := bill_encode c b
        omega⟩
      have mem : (e,false) ∈ encode xs := by
        rw [← eq]
        exact List.mem_append_of_mem_right _ (List.mem_cons_self _ _)
      obtain ⟨f,_,bad⟩ := List.mem_map.mp mem
      cases bad
    have live : ∀ e, Prices.Live (keep P.net (Used P)) P.start P.finish c cap e := by
      intro e
      obtain ⟨es,sol,mem⟩ := e.property
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
      obtain ⟨xs,hx⟩ := lower (A := Used P) pre fun f hf =>
        ⟨_,sol,List.mem_append_of_mem_left _ hf⟩
      obtain ⟨ys,hy⟩ := lower (A := Used P) post fun f hf =>
        ⟨_,sol,List.mem_append_of_mem_right _ (List.mem_cons_of_mem _ hf)⟩
      have whole : (xs ++ e::ys).map Subtype.val = pre ++ e.val::post := by
        rw [List.map_append,List.map_cons,hx,hy]
      have total := ((h _).mpr ⟨xs ++ e::ys,by rw [whole]; exact sol,rfl⟩).2
      have eq : Prices.price c (encode (xs ++ e::ys)) = cost c (xs ++ e::ys) := bill_encode c _
      rw [eq,cost_append] at total
      obtain ⟨u,a,b⟩ := path_cut sol.1 pre (e.val::post) rfl
      generalize hl : e.val::post = l at b
      cases b with
      | nil => exact nomatch hl
      | cons f b =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hl
        exact ⟨xs,ys,path_keep a xs hx,path_keep b ys hy,by
          have : cost c xs + (c e + cost c ys) ≤ cap := total
          omega⟩
    intro v es ne all cycle
    obtain ⟨xs,rfl⟩ := lower es all
    exact ne (by rw [Prices.no_live_cycle reject live (path_keep cycle xs rfl)]; rfl)
  intro h
  obtain ⟨r,up⟩ := ranked P.net fin h
  obtain ⟨pot,c,cert,pos⟩ := Prices.compile (keep P.net (Used P)) (fun e => P.weight e.val)
    P.budget r up
  have room : pot P.start ≤ pot P.finish + P.budget := by
    obtain ⟨es,sol⟩ := some
    obtain ⟨xs,rfl⟩ := lower (A := Used P) es fun e he => ⟨_,sol,he⟩
    have a := (Prices.lift cert (path_keep sol.1 xs rfl)).2
    have b := sol.2
    rw [cost_map] at b
    omega
  refine ⟨c,pot P.finish + P.budget - pot P.start,pos,fun q => ?_⟩
  have key := Prices.exact_records (s := P.start) (t := P.finish) (r := q) cert
  constructor
  · rintro ⟨walk,cheap⟩
    obtain ⟨xs,path,eq,low⟩ := key.mp ⟨walk,by omega⟩
    exact ⟨xs,⟨path_forget path,by rw [cost_map]; exact low⟩,eq⟩
  rintro ⟨xs,sol,eq⟩
  have low := sol.2
  rw [cost_map] at low
  obtain ⟨walk,cheap⟩ := key.mpr ⟨xs,path_keep sol.1 xs rfl,eq,low⟩
  exact ⟨walk,by omega⟩

/-! ## Potentials are forced -/

/-- Theorem 2 of the note. If prices change all solutions by the same amount, then
each useful price is the weight plus a difference of potentials. -/
theorem potential (c : E → Nat) (shift : Int)
    (same : ∀ es, Solution P es → (cost c es : Int) = cost P.weight es + shift) :
    ∃ pot : V → Int, ∀ e, Useful P e →
      (c e : Int) = P.weight e + pot (P.net.dst e) - pot (P.net.src e) := by
  obtain ⟨f,rest⟩ := rest_exists P
  have each : ∀ v, ∃ p : Int, ∀ pre, Ahead P pre v → cost P.weight pre + f v ≤ P.budget →
      (cost c pre : Int) - cost P.weight pre = p := by
    intro v
    by_cases near : f v ≤ P.budget
    · obtain ⟨post,route,least⟩ := rest.hit v near
      refine ⟨cost P.weight post + shift - cost c post,fun pre ahead cheap => ?_⟩
      have := same (pre ++ post) ⟨ahead.join route,by rw [cost_append]; omega⟩
      rw [cost_append,cost_append] at this
      omega
    exact ⟨0,fun pre _ cheap => (near (by omega)).elim⟩
  refine ⟨fun v => Classical.choose (each v),fun e use => ?_⟩
  obtain ⟨pre,post,ahead,ne,route,sol⟩ := use.sides
  have total := sol.2
  rw [cost_append] at total
  have total : cost P.weight pre + (P.weight e + cost P.weight post) ≤ P.budget := total
  have a := rest.low _ _ route
  have b : f (P.net.src e) ≤ P.weight e + cost P.weight post :=
    rest.low _ _ (Route.step e ne route)
  have u := Classical.choose_spec (each (P.net.src e)) pre ahead (by omega)
  have v := Classical.choose_spec (each (P.net.dst e)) (pre ++ [e]) (ahead.more e ne) (by
    rw [cost_append]
    show cost P.weight pre + (P.weight e + 0) + _ ≤ _
    omega)
  rw [cost_append,cost_append] at v
  have v : ((cost c pre + (c e + 0) : Nat) : Int) - ((cost P.weight pre + (P.weight e + 0) : Nat) : Int) =
      Classical.choose (each (P.net.dst e)) := v
  show (c e : Int) = P.weight e + Classical.choose (each (P.net.dst e)) -
    Classical.choose (each (P.net.src e))
  omega

end PriceTheorem
