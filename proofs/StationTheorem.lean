/-!
The minimum number of stations of a reversible board, research/boards/spine.md.
Append to Prices.lean, StationBound.lean and PriceTheorem.lean.

The source puzzle and its solutions are those of PriceTheorem.lean. A board for it
has stations that carry the names of places and rows that carry the names of arcs.
A player may use a row in both directions at the same price and stops at the first
visit of the finish. The board implements the source when the plays within one cap
are exactly the solutions, each of them once, and no play within the cap uses a row
backwards.

The theorem says that the fewest stations equal the length of a shortest tape of
places from which every solution can be read by skipping.
-/
namespace StationTheorem
open Prices (Network Path Walk cost encode)
open PriceTheorem

variable {V E : Type}

/-- The places on a solution, with both ends. -/
def word (P : Source V E) (es : List E) : List V := P.start :: es.map P.net.dst

/-- Every solution can be read from the tape by skipping letters. -/
def Spine (P : Source V E) (tape : List V) : Prop :=
  ∀ es, Solution P es → (word P es).Sublist tape

structure Board (P : Source V E) where
  Station : Type
  Row : Type
  label : Station → V
  start : Station
  finish : Station
  tail : Row → Station
  head : Row → Station
  arc : Row → E
  price : Row → Nat
  cap : Nat
  start_label : label start = P.start
  finish_label : label finish = P.finish
  tail_label : ∀ r, label (tail r) = P.net.src (arc r)
  head_label : ∀ r, label (head r) = P.net.dst (arc r)
  positive : ∀ r, 0 < price r

variable {P : Source V E}

/-- A play may use every row in both directions. It stops at the first visit of
the physical finish. True means forward. -/
inductive Play (b : Board P) : b.Station → List (b.Row × Bool) → Prop where
  | stop : Play b b.finish []
  | go (r : b.Row) {q : List (b.Row × Bool)} : b.tail r ≠ b.finish → Play b (b.head r) q →
      Play b (b.tail r) ((r,true)::q)
  | back (r : b.Row) {q : List (b.Row × Bool)} : b.head r ≠ b.finish → Play b (b.tail r) q →
      Play b (b.head r) ((r,false)::q)

/-- Both directions of a row cost the same. -/
def bill (b : Board P) (q : List (b.Row × Bool)) : Nat := cost (fun m => b.price m.1) q

/-- What a reader sees are the names of the arcs, in order. -/
def reading (b : Board P) (q : List (b.Row × Bool)) : List E := q.map fun m => b.arc m.1

def Accepted (b : Board P) (q : List (b.Row × Bool)) : Prop :=
  Play b b.start q ∧ bill b q ≤ b.cap

structure Implements (b : Board P) : Prop where
  forward : ∀ q, Accepted b q → ∀ m ∈ q, m.2 = true
  sound : ∀ q, Accepted b q → Solution P (reading b q)
  once : ∀ q q', Accepted b q → Accepted b q' → reading b q = reading b q' → q = q'
  all : ∀ es, Solution P es → ∃ q, Accepted b q ∧ reading b q = es

/-- The board has exactly n stations. -/
def Stations (b : Board P) (n : Nat) : Prop :=
  ∃ l : List b.Station, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n

/-! ## Every board contains a tape -/

section Necessity
variable (b : Board P)

/-- The same board in the form used by StationBound. -/
def plain : StationBound.Board b.Station where
  goal x := x = b.finish
  row x y c := ∃ r, b.tail r = x ∧ b.head r = y ∧ b.price r = c

theorem replay {x : b.Station} {c : Nat} {turned : Bool}
    (h : StationBound.Play (plain b) x c turned) :
    ∃ q, Play b x q ∧ bill b q = c ∧ (turned = true → ∃ m ∈ q, m.2 = false) := by
  induction h with
  | stop g =>
    cases (show _ = b.finish from g)
    exact ⟨[],.stop,rfl,fun h => nomatch h⟩
  | go ng row _ ih =>
    obtain ⟨r,rfl,rfl,rfl⟩ := row
    obtain ⟨q,play,e,old⟩ := ih
    refine ⟨(r,true)::q,.go r ng play,congrArg (b.price r + ·) e,fun h => ?_⟩
    obtain ⟨m,hm,back⟩ := old h
    exact ⟨m,List.mem_cons_of_mem _ hm,back⟩
  | back ng row _ ih =>
    obtain ⟨r,rfl,rfl,rfl⟩ := row
    obtain ⟨q,play,e,_⟩ := ih
    exact ⟨(r,false)::q,.back r ng play,congrArg (b.price r + ·) e,
      fun _ => ⟨_,List.mem_cons_self _ _,rfl⟩⟩

theorem straight {x : b.Station} {q : List (b.Row × Bool)} (h : Play b x q)
    (ahead : ∀ m ∈ q, m.2 = true) :
    ∃ xs, StationBound.Finish (plain b) x xs (bill b q) ∧
      xs.map b.label = (reading b q).map P.net.dst := by
  induction h with
  | stop => exact ⟨[],.stop rfl,rfl⟩
  | go r ng _ ih =>
    obtain ⟨xs,f,e⟩ := ih fun m hm => ahead m (List.mem_cons_of_mem _ hm)
    refine ⟨b.head r::xs,.step ng ⟨r,rfl,rfl,rfl⟩ f,?_⟩
    show b.label (b.head r) :: xs.map b.label = P.net.dst (b.arc r) :: _
    rw [e,b.head_label]
    rfl
  | back r _ _ _ => exact nomatch ahead (r,false) (List.mem_cons_self _ _)

/-- The names of the stations, in a suitable order, form a tape for all solutions. -/
theorem needs {b : Board P} (h : Implements b) {n : Nat} (size : Stations b n) :
    ∃ tape, Spine P tape ∧ tape.length = n := by
  obtain ⟨l,_,all,rfl⟩ := size
  have safe : StationBound.NoReverse (plain b) b.start b.cap := by
    intro c play
    obtain ⟨q,run,e,turned⟩ := replay b play
    apply Nat.lt_of_not_le
    intro cheap
    obtain ⟨m,hm,back⟩ := turned rfl
    rw [h.forward q ⟨run,e ▸ cheap⟩ m hm] at back
    cases back
  have covers : StationBound.Covers (plain b) b.start b.cap l b.label
      (fun w => ∃ es, Solution P es ∧ w = word P es) := by
    rintro _ ⟨es,sol,rfl⟩
    obtain ⟨q,acc,rfl⟩ := h.all es sol
    obtain ⟨xs,f,e⟩ := straight b acc.1 (h.forward q acc)
    refine ⟨xs,_,f,acc.2,?_,fun x _ => all x⟩
    rw [List.map_cons,e,b.start_label]
    rfl
  obtain ⟨tape,perm,common⟩ := (StationBound.derive safe).spine covers
  refine ⟨tape,fun es sol => common _ ⟨es,sol,rfl⟩,?_⟩
  rw [perm.length_eq,List.length_map]

end Necessity

/-! ## Every tape gives a board -/

/-- The first copy of a letter after a given position. -/
theorem grab (t : List V) (v : V) (u : List V) : ∀ n i, t.length - i ≤ n →
    (v::u).Sublist (t.drop i) → ∃ (j : Nat) (lt : j < t.length), i ≤ j ∧ t[j] = v ∧
      (∀ (k : Nat) (lk : k < t.length), i ≤ k → t[k] = v → j ≤ k) ∧ u.Sublist (t.drop (j+1)) := by
  intro n
  induction n with
  | zero =>
    intro i le sub
    rw [List.drop_eq_nil_of_le (by omega)] at sub
    cases sub
  | succ n ih =>
    intro i le sub
    by_cases lt : i < t.length
    · rw [List.drop_eq_getElem_cons lt] at sub
      by_cases e : t[i] = v
      · rw [e] at sub
        exact ⟨i,lt,Nat.le_refl _,e,fun k _ le _ => le,List.cons_sublist_cons.mp sub⟩
      have sub : (v::u).Sublist (t.drop (i+1)) := by
        cases sub with
        | cons _ s => exact s
        | cons₂ => exact (e rfl).elim
      obtain ⟨j,lj,ij,ej,least,rest⟩ := ih (i+1) (by omega) sub
      refine ⟨j,lj,by omega,ej,fun k lk ik ek => least k lk ?_ ek,rest⟩
      rcases Nat.lt_or_eq_of_le ik with h|rfl
      · exact h
      exact (e ek).elim
    rw [List.drop_eq_nil_of_le (by omega)] at sub
    cases sub

theorem fins (n : Nat) : ∃ l : List (Fin n), l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n := by
  induction n with
  | zero => exact ⟨[],List.nodup_nil,fun x => x.elim0,rfl⟩
  | succ n ih =>
    obtain ⟨l,nd,all,len⟩ := ih
    refine ⟨0 :: l.map Fin.succ,List.nodup_cons.mpr ⟨?_,?_⟩,?_,?_⟩
    · intro h
      obtain ⟨x,_,e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x e
    · exact List.pairwise_map.mpr (nd.imp fun ne e => ne (Fin.succ_inj.mp e))
    · intro x
      cases x using Fin.cases with
      | zero => exact List.mem_cons_self _ _
      | succ x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (all x))
    rw [List.length_cons,List.length_map,len]

/-- A list for a type gives a list for each part of it. -/
theorem part {A : Type} (p : A → Prop) (l : List A) :
    ∃ m : List {a // p a}, ∀ a : {a // p a}, a.val ∈ l → a ∈ m := by
  induction l with
  | nil => exact ⟨[],fun _ h => nomatch h⟩
  | cons b l ih =>
    obtain ⟨m,h⟩ := ih
    by_cases yes : p b
    · refine ⟨⟨b,yes⟩::m,fun a mem => ?_⟩
      rcases List.mem_cons.mp mem with e|mem
      · rw [show a = ⟨b,yes⟩ from Subtype.ext e]
        exact List.mem_cons_self _ _
      exact List.mem_cons_of_mem _ (h a mem)
    refine ⟨m,fun a mem => ?_⟩
    rcases List.mem_cons.mp mem with e|mem
    · exact (yes (e ▸ a.property)).elim
    exact h a mem

section Build
variable (P) (mid : List V)

def tape : List V := P.start :: (mid ++ [P.finish])

/-- A row leaves position i along arc e when a later copy of its end exists. -/
def Fits (p : Fin (tape P mid).length × E) : Prop :=
  (tape P mid)[p.1] = P.net.src p.2 ∧
    ∃ j : Fin (tape P mid).length, p.1 < j ∧ (tape P mid)[j] = P.net.dst p.2

theorem next_exists (r : {p // Fits P mid p}) : ∃ j : Fin (tape P mid).length,
    r.val.1 < j ∧ (tape P mid)[j] = P.net.dst r.val.2 ∧
      ∀ k : Fin (tape P mid).length, r.val.1 < k → (tape P mid)[k] = P.net.dst r.val.2 → j ≤ k := by
  obtain ⟨⟨i,e⟩,_,j,lt,hj⟩ := r
  obtain ⟨n,⟨k,kn,ik,ek⟩,least⟩ := Prices.least
    (P := fun n => ∃ k : Fin (tape P mid).length, k.val = n ∧ i < k ∧ (tape P mid)[k] = P.net.dst e)
    ⟨_,j,rfl,lt,hj⟩
  exact ⟨k,ik,ek,fun l il el => by
    have := least l.val ⟨l,rfl,il,el⟩
    show k.val ≤ l.val
    omega⟩

/-- The earliest later copy. -/
noncomputable def next (r : {p // Fits P mid p}) := Classical.choose (next_exists P mid r)

theorem next_spec (r : {p // Fits P mid p}) : r.val.1 < next P mid r ∧
    (tape P mid)[next P mid r] = P.net.dst r.val.2 ∧
      ∀ k : Fin (tape P mid).length, r.val.1 < k → (tape P mid)[k] = P.net.dst r.val.2 →
        next P mid r ≤ k := Classical.choose_spec (next_exists P mid r)

noncomputable def layers : Network (Fin (tape P mid).length) {p // Fits P mid p} where
  src r := r.val.1
  dst := next P mid

theorem size : (tape P mid).length = mid.length + 2 := by
  rw [tape,List.length_cons,List.length_append,List.length_singleton]

def first : Fin (tape P mid).length := ⟨0,by rw [size]; omega⟩
def last : Fin (tape P mid).length := ⟨mid.length+1,by rw [size]; omega⟩

theorem first_label : (tape P mid)[first P mid] = P.start := rfl

theorem last_label : (tape P mid)[last P mid] = P.finish := by
  show (P.start :: (mid ++ [P.finish]))[mid.length+1]'_ = _
  simp

/-- Prices for the rows. They come from Prices.compile with the position as rank. -/
noncomputable def built (pot : Fin (tape P mid).length → Nat) (c : {p // Fits P mid p} → Nat)
    (pos : ∀ r, 0 < c r) : Board P where
  Station := Fin (tape P mid).length
  Row := {p // Fits P mid p}
  label i := (tape P mid)[i]
  start := first P mid
  finish := last P mid
  tail r := r.val.1
  head := next P mid
  arc r := r.val.2
  price := c
  cap := pot (last P mid) + P.budget - pot (first P mid)
  start_label := first_label P mid
  finish_label := last_label P mid
  tail_label r := r.property.1
  head_label r := (next_spec P mid r).2.1
  positive := pos

variable {P mid}

theorem below (i : Fin (tape P mid).length) : i.val ≤ (last P mid).val := by
  have := i.isLt
  have := size P mid
  show i.val ≤ mid.length+1
  omega

theorem tail_ne (r : {p // Fits P mid p}) : r.val.1 ≠ last P mid := by
  intro e
  have a : r.val.1.val < (next P mid r).val := (next_spec P mid r).1
  have b := below (next P mid r)
  rw [e] at a
  omega

theorem path_play {pot : Fin (tape P mid).length → Nat} {c : {p // Fits P mid p} → Nat}
    {pos : ∀ r, 0 < c r} {x y : Fin (tape P mid).length} {xs : List {p // Fits P mid p}}
    (h : Path (layers P mid) x xs y) (e : y = last P mid) :
    Play (built P mid pot c pos) x (encode xs) := by
  induction h with
  | nil => cases e; exact .stop
  | cons r _ ih => exact .go (b := built P mid pot c pos) r (tail_ne r) (ih e)

theorem play_walk {pot : Fin (tape P mid).length → Nat} {c : {p // Fits P mid p} → Nat}
    {pos : ∀ r, 0 < c r} {x : Fin (tape P mid).length} {q : List ({p // Fits P mid p} × Bool)}
    (h : Play (built P mid pot c pos) x q) : Walk (layers P mid) x q (last P mid) := by
  induction h with
  | stop => exact .nil _
  | go r _ _ ih => exact .go (G := layers P mid) r ih
  | back r _ _ ih => exact .back (G := layers P mid) r ih

theorem same_rows {x y z : Fin (tape P mid).length} {xs ys : List {p // Fits P mid p}}
    (h : Path (layers P mid) x xs y) (g : Path (layers P mid) x ys z)
    (e : xs.map (fun r => r.val.2) = ys.map (fun r => r.val.2)) : xs = ys := by
  induction h generalizing ys with
  | nil => exact (List.map_eq_nil.mp e.symm).symm
  | cons r _ ih =>
    generalize hx : (layers P mid).src r = x at g
    cases g with
    | nil => exact nomatch e
    | cons s rest =>
      obtain ⟨one,more⟩ := List.cons.inj e
      have eq : r = s := Subtype.ext (Prod.ext hx one)
      cases eq
      rw [ih rest more]

variable (clean : P.finish ∉ mid)
include clean

theorem only_last (i : Fin (tape P mid).length) (h : (tape P mid)[i] = P.finish) :
    i = last P mid := by
  obtain ⟨i,lt⟩ := i
  have len := size P mid
  apply Fin.ext
  show i = mid.length+1
  cases i with
  | zero => exact (P.apart h).elim
  | succ k =>
    by_cases small : k < mid.length
    · refine (clean ?_).elim
      have h : (P.start :: (mid ++ [P.finish]))[k+1]'lt = P.finish := h
      rw [List.getElem_cons_succ,List.getElem_append_left _ _ small] at h
      rw [← h]
      exact List.getElem_mem _ _ _
    omega

theorem path_route {x y : Fin (tape P mid).length} {xs : List {p // Fits P mid p}}
    (h : Path (layers P mid) x xs y) (e : y = last P mid) :
    Route P (tape P mid)[x] (xs.map fun r => r.val.2) := by
  induction h with
  | nil =>
    cases e
    rw [last_label]
    exact .stop
  | cons r _ ih =>
    have next := ih e
    have at' : (tape P mid)[(layers P mid).src r] = P.net.src r.val.2 := r.property.1
    have to' : (tape P mid)[(layers P mid).dst r] = P.net.dst r.val.2 := (next_spec P mid r).2.1
    rw [to'] at next
    rw [at']
    exact .step _ (fun h => tail_ne r (only_last clean _ (at'.trans h))) next

/-- Matching as early as possible never gets stuck. -/
theorem follow {v : V} {es : List E} (h : Route P v es) :
    ∀ i : Fin (tape P mid).length, (tape P mid)[i] = v →
      (es.map P.net.dst).Sublist ((tape P mid).drop (i.val+1)) →
      ∃ xs, Path (layers P mid) i xs (last P mid) ∧ xs.map (fun r => r.val.2) = es := by
  induction h with
  | stop =>
    intro i hi _
    exact ⟨[],only_last clean i hi ▸ .nil _,rfl⟩
  | step e _ _ ih =>
    intro i hi sub
    obtain ⟨j,lj,ij,ej,least,rest⟩ := grab _ _ _ _ _ (Nat.le_refl _) sub
    let r : {p // Fits P mid p} := ⟨(i,e),hi,⟨j,lj⟩,ij,ej⟩
    have at' : next P mid r = ⟨j,lj⟩ := by
      obtain ⟨lt,lab,small⟩ := next_spec P mid r
      have a : (next P mid r).val ≤ j := small ⟨j,lj⟩ ij ej
      have b : j ≤ (next P mid r).val := least _ (next P mid r).isLt lt lab
      exact Fin.ext (Nat.le_antisymm a b)
    obtain ⟨xs,path,arcs⟩ := ih ⟨j,lj⟩ ej rest
    refine ⟨r::xs,Path.cons (G := layers P mid) r ?_,?_⟩
    · show Path (layers P mid) (next P mid r) xs (last P mid)
      rw [at']
      exact path
    show e :: xs.map _ = e :: _
    rw [arcs]

/-- One station for each letter of the tape is enough. Finitely many arcs need
finitely many rows. -/
theorem builds (spine : Spine P (tape P mid)) (some : ∃ es, Solution P es) :
    ∃ b : Board P, Implements b ∧ Stations b (mid.length+2) ∧ (Finite E → Finite b.Row) := by
  obtain ⟨pot,c,cert,pos⟩ := Prices.compile (layers P mid) (fun r => P.weight r.val.2) P.budget
    (fun x => x.val) (fun r => (next_spec P mid r).1)
  have reach : ∀ es, Solution P es → ∃ xs, Path (layers P mid) (first P mid) xs (last P mid) ∧
      xs.map (fun r => r.val.2) = es := fun es sol =>
    follow clean sol.1 (first P mid) rfl (List.cons_sublist_cons.mp (spine es sol))
  have room : pot (first P mid) ≤ pot (last P mid) + P.budget := by
    obtain ⟨es,sol⟩ := some
    obtain ⟨xs,path,rfl⟩ := reach es sol
    have a := (Prices.lift cert path).2
    have b := sol.2
    rw [cost_map] at b
    omega
  have accepted : ∀ q, Accepted (built P mid pot c pos) q ↔
      ∃ xs, Path (layers P mid) (first P mid) xs (last P mid) ∧ q = encode xs ∧
        cost (fun r => P.weight r.val.2) xs ≤ P.budget := by
    intro q
    rw [← Prices.exact_records cert]
    have same : bill (built P mid pot c pos) q = Prices.price c q := rfl
    have cap : (built P mid pot c pos).cap = pot (last P mid) + P.budget - pot (first P mid) := rfl
    constructor
    · rintro ⟨play,cheap⟩
      refine ⟨play_walk play,?_⟩
      rw [same,cap] at cheap
      omega
    rintro ⟨walk,cheap⟩
    obtain ⟨xs,path,rfl,_⟩ := (Prices.exact_records cert).mp ⟨walk,cheap⟩
    refine ⟨path_play path rfl,?_⟩
    rw [same,cap]
    omega
  have read : ∀ xs, reading (built P mid pot c pos) (encode xs) = xs.map fun r => r.val.2 := by
    intro xs
    unfold reading encode
    rw [List.map_map]
    rfl
  refine ⟨built P mid pot c pos,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro q acc m hm
    obtain ⟨xs,_,rfl,_⟩ := (accepted q).mp acc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    rfl
  · intro q acc
    obtain ⟨xs,path,rfl,cheap⟩ := (accepted q).mp acc
    rw [read]
    exact ⟨path_route clean path rfl,by rw [cost_map]; exact cheap⟩
  · intro q q' acc acc' e
    obtain ⟨xs,path,rfl,_⟩ := (accepted q).mp acc
    obtain ⟨ys,path',rfl,_⟩ := (accepted q').mp acc'
    rw [read,read] at e
    rw [same_rows path path' e]
  · intro es sol
    obtain ⟨xs,path,rfl⟩ := reach es sol
    have cheap := sol.2
    rw [cost_map] at cheap
    exact ⟨encode xs,(accepted _).mpr ⟨xs,path,rfl,cheap⟩,read xs⟩
  · obtain ⟨l,nd,all,len⟩ := fins (tape P mid).length
    exact ⟨l,nd,all,len.trans (size P mid)⟩
  rintro ⟨arcs,every⟩
  obtain ⟨l,_,all,_⟩ := fins (tape P mid).length
  obtain ⟨rows,h⟩ := part (Fits P mid) (l.bind fun i => arcs.map fun e => (i,e))
  exact ⟨rows,fun r => h r (List.mem_bind.mpr
    ⟨r.val.1,all _,List.mem_map.mpr ⟨r.val.2,every _,rfl⟩⟩)⟩

end Build

/-! ## The shortest tape -/

/-- The first visit of the finish ends a solution. -/
theorem ends {v : V} {es : List E} (h : Route P v es) :
    ∃ u, v :: es.map P.net.dst = u ++ [P.finish] ∧ P.finish ∉ u := by
  induction h with
  | stop => exact ⟨[],rfl,List.not_mem_nil _⟩
  | step e ng _ ih =>
    obtain ⟨u,eq,no⟩ := ih
    refine ⟨P.net.src e::u,?_,?_⟩
    · rw [List.map_cons,eq]
      rfl
    intro mem
    rcases List.mem_cons.mp mem with h|h
    · exact ng h.symm
    exact no h

theorem word_ends {es : List E} (h : Solution P es) :
    ∃ u, word P es = P.start :: u ++ [P.finish] ∧ P.finish ∉ P.start :: u := by
  obtain ⟨u,eq,no⟩ := ends h.1
  cases u with
  | nil => exact (P.apart (List.cons.inj eq).1).elim
  | cons a u =>
    cases (List.cons.inj eq).1
    exact ⟨u,eq,no⟩

theorem first_split {a : V} {l : List V} (h : a ∈ l) :
    ∃ pre post, l = pre ++ a::post ∧ a ∉ pre := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases e : a = b
    · exact ⟨[],l,by rw [e]; rfl,List.not_mem_nil _⟩
    obtain ⟨pre,post,rfl,no⟩ := ih ((List.mem_cons.mp h).resolve_left e)
    refine ⟨b::pre,post,rfl,fun mem => ?_⟩
    rcases List.mem_cons.mp mem with h|h
    · exact e h
    exact no h

theorem skip_pre {a : V} {u post : List V} : ∀ {pre : List V}, a ∉ pre →
    (a::u).Sublist (pre ++ a::post) → u.Sublist post
  | [],_,h => List.cons_sublist_cons.mp h
  | b::pre,no,h => by
    have no' : a ∉ pre := fun m => no (List.mem_cons_of_mem _ m)
    cases h with
    | cons _ h => exact skip_pre no' h
    | cons₂ => exact (no (List.mem_cons_self _ _)).elim

/-- A tape can be cut down until it starts at the start and meets the finish only
at its end. -/
theorem normal {t : List V} (spine : Spine P t) (some : ∃ es, Solution P es) :
    ∃ mid, P.finish ∉ mid ∧ Spine P (tape P mid) ∧ mid.length + 2 ≤ t.length := by
  letI := Classical.typeDecidableEq V
  have strip : ∀ es, Solution P es → ∃ u, word P es = P.start :: u ++ [P.finish] ∧
      (P.start::u).Sublist (t.filter fun v => decide (v ≠ P.finish)) ∧ P.finish ∈ t := by
    intro es sol
    obtain ⟨u,eq,no⟩ := word_ends sol
    have sub := spine es sol
    rw [eq] at sub
    have small : (P.start::u).Sublist t := (List.sublist_append_left _ _).trans sub
    have f := small.filter fun v => decide (v ≠ P.finish)
    have keep : (P.start::u).filter (fun v => decide (v ≠ P.finish)) = P.start::u :=
      List.filter_eq_self.mpr fun v hv => decide_eq_true fun e => no (by rw [← e]; exact hv)
    rw [keep] at f
    exact ⟨u,eq,f,sub.subset (List.mem_append_of_mem_right _ (List.mem_cons_self _ _))⟩
  obtain ⟨es,sol⟩ := some
  obtain ⟨u,_,sub,fin⟩ := strip es sol
  obtain ⟨pre,mid,split,fresh⟩ := first_split (sub.subset (List.mem_cons_self _ _))
  refine ⟨mid,?_,?_,?_⟩
  · intro mem
    have : P.finish ∈ t.filter fun v => decide (v ≠ P.finish) := by
      rw [split]
      exact List.mem_append_of_mem_right _ (List.mem_cons_of_mem _ mem)
    exact of_decide_eq_true (List.mem_filter.mp this).2 rfl
  · intro es sol
    obtain ⟨u,eq,sub,_⟩ := strip es sol
    rw [split] at sub
    rw [eq]
    exact ((skip_pre fresh sub).append_right _).cons₂ _
  have short : (t.filter fun v => decide (v ≠ P.finish)).length < t.length := by
    apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
    intro e
    have := (List.filter_sublist (p := fun v => decide (v ≠ P.finish)) t).eq_of_length e
    rw [← this] at fin
    exact of_decide_eq_true (List.mem_filter.mp fin).2 rfl
  rw [split,List.length_append,List.length_cons] at short
  omega

/-! ## The theorem -/

/-- The fewest stations equal the length of a shortest tape. -/
theorem minimum (P : Source V E) (some : ∃ es, Solution P es) (n : Nat) :
    (∃ b : Board P, Implements b ∧ Stations b n ∧
      ∀ b' : Board P, Implements b' → ∀ m, Stations b' m → n ≤ m) ↔
    (∃ t, Spine P t ∧ t.length = n ∧ ∀ t', Spine P t' → n ≤ t'.length) := by
  constructor
  · rintro ⟨b,good,size,least⟩
    obtain ⟨t,spine,len⟩ := needs good size
    refine ⟨t,spine,len,fun t' spine' => ?_⟩
    obtain ⟨mid,clean,spine',le⟩ := normal spine' some
    obtain ⟨b',good',size',_⟩ := builds clean spine' some
    exact Nat.le_trans (least b' good' _ size') le
  rintro ⟨t,spine,rfl,least⟩
  obtain ⟨mid,clean,spine',le⟩ := normal spine some
  obtain ⟨b,good,size',_⟩ := builds clean spine' some
  have len := least _ spine'
  rw [size] at len
  refine ⟨b,good,(Nat.le_antisymm le len) ▸ size',fun b' good' m size'' => ?_⟩
  obtain ⟨t',spine'',rfl⟩ := needs good' size''
  exact least t' spine''

/-- A finite and nonempty set of solutions has a best board. It has finitely many
rows when the source has finitely many arcs. -/
theorem attained (P : Source V E) (some : ∃ es, Solution P es) (L : List (List E))
    (all : ∀ es, Solution P es → es ∈ L) :
    ∃ t, Spine P t ∧ (∀ t', Spine P t' → t.length ≤ t'.length) ∧
      (∃ b : Board P, Implements b ∧ Stations b t.length ∧ (Finite E → Finite b.Row)) ∧
      ∀ b : Board P, Implements b → ∀ n, Stations b n → t.length ≤ n := by
  have long : Spine P (L.bind (word P)) := by
    intro es sol
    have mem := all es sol
    clear all
    induction L with
    | nil => cases mem
    | cons a L ih =>
      rw [List.bind_cons]
      rcases List.mem_cons.mp mem with rfl|mem
      · exact List.sublist_append_left _ _
      exact (ih mem).trans (List.sublist_append_right _ _)
  obtain ⟨n,⟨t,spine,rfl⟩,least⟩ := Prices.least (P := fun n => ∃ t, Spine P t ∧ t.length = n)
    ⟨_,_,long,rfl⟩
  have least : ∀ t', Spine P t' → t.length ≤ t'.length := fun t' h => least _ ⟨t',h,rfl⟩
  obtain ⟨mid,clean,spine',le⟩ := normal spine some
  obtain ⟨b,good,size',rows⟩ := builds clean spine' some
  have len := least _ spine'
  rw [size] at len
  refine ⟨t,spine,least,⟨b,good,(Nat.le_antisymm le len) ▸ size',rows⟩,?_⟩
  intro b good n size
  obtain ⟨t',spine',rfl⟩ := needs good size
  exact least t' spine'

/-! ## Two orders need five stations -/

section Listing
variable [DecidableEq V] (P : Source V E) (arcs : List E)

/-- All routes with at most n arcs. -/
def routes : Nat → V → List (List E)
  | 0, v => if v = P.finish then [[]] else []
  | n+1, v => if v = P.finish then [[]] else
      (arcs.filter fun e => P.net.src e = v).bind fun e => (routes n (P.net.dst e)).map (e :: ·)

theorem listed {P : Source V E} {arcs : List E} (all : ∀ e, e ∈ arcs) {v : V} {es : List E}
    (h : Route P v es) : ∀ n, es.length ≤ n → es ∈ routes P arcs n v := by
  induction h with
  | stop =>
    intro n _
    cases n <;> rw [routes,if_pos rfl] <;> exact List.mem_cons_self _ _
  | step e ng _ ih =>
    intro n le
    cases n with
    | zero => cases le
    | succ n =>
      rw [routes,if_neg ng]
      exact List.mem_bind.mpr ⟨e,List.mem_filter.mpr ⟨all e,decide_eq_true rfl⟩,
        List.mem_map.mpr ⟨_,ih n (Nat.le_of_succ_le_succ le),rfl⟩⟩

end Listing

/-- Places S A B T are 0 1 2 3. Visit A or B, optionally the other one, then finish.
Every arc costs one and the budget is three. -/
def twoOrders : Source (Fin 4) (Fin 6) where
  net := { src := ([0,0,1,2,1,2] : List (Fin 4)).get, dst := ([1,2,2,1,3,3] : List (Fin 4)).get }
  weight _ := 1
  start := 0
  finish := 3
  apart := by decide
  budget := 3

theorem unit_cost (es : List E) : cost (fun _ => 1) es = es.length := by
  induction es with
  | nil => rfl
  | cons _ es ih =>
    show 1 + cost (fun _ => 1) es = es.length + 1
    omega

theorem two_spine : Spine twoOrders [0,1,2,1,3] := by
  intro es sol
  have short : es.length ≤ 3 := by
    have := sol.2
    rw [← unit_cost es]
    exact this
  have mem := listed (arcs := [0,1,2,3,4,5]) (by decide) sol.1 3 short
  have check : ∀ es ∈ routes twoOrders [0,1,2,3,4,5] 3 twoOrders.start,
      (word twoOrders es).Sublist [0,1,2,1,3] := by decide
  exact check es mem

theorem two_first : Solution twoOrders [0,2,5] :=
  ⟨.step (P := twoOrders) 0 (by decide) (.step (P := twoOrders) 2 (by decide)
    (.step (P := twoOrders) 5 (by decide) .stop)),by decide⟩

theorem two_second : Solution twoOrders [1,3,4] :=
  ⟨.step (P := twoOrders) 1 (by decide) (.step (P := twoOrders) 3 (by decide)
    (.step (P := twoOrders) 4 (by decide) .stop)),by decide⟩

/-- The table printed in the note has the fewest stations. -/
theorem five : (∃ b : Board twoOrders, Implements b ∧ Stations b 5) ∧
    ∀ b : Board twoOrders, Implements b → ∀ n, Stations b n → 5 ≤ n := by
  have least : ∀ t, Spine twoOrders t → 5 ≤ t.length := by
    intro t spine
    apply Nat.lt_of_not_le
    intro short
    have a := (spine _ two_first).eq_of_length_le short
    have b := (spine _ two_second).eq_of_length_le short
    exact absurd (a.trans b.symm) (by decide)
  obtain ⟨b,good,size,_⟩ := (minimum twoOrders ⟨_,two_first⟩ 5).mpr ⟨_,two_spine,rfl,least⟩
  refine ⟨⟨b,good,size⟩,fun b good n size => ?_⟩
  obtain ⟨t,spine,rfl⟩ := needs good size
  exact least t spine

end StationTheorem
