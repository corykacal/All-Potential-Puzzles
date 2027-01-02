/-!
The two-button challenge of research/boards/branch_back.md. Write r = n−1.
Depth i is red n−1−i. The last red, at depth r, can undo A forever.
Commands are total. A seat chooses a hidden branch for each command,
and a command restricted to seats choosing a given branch is injective.
Only the color and signed button, never the branch, appear in a trace.
-/
namespace SignedReturn

inductive Button | A | B
open Button

structure Machine (X : Type) where
  color : X → Bool
  go : Button → X → X

variable {X Y : Type} {M : Machine X} {Q : Machine Y} {x : X} {y : Y}
  {r i j k b t : Nat}

def Width (M : Machine X) (b : Nat) :=
  ∃ mark : Button → X → Nat, (∀ a x, mark a x < b) ∧
    ∀ a x y, M.go a x = M.go a y → mark a x = mark a y → x = y

inductive Reach (M : Machine X) (x : X) : X → Prop
  | start : Reach M x x
  | next {z} : Reach M x z → (a : Button) → Reach M x (M.go a z)

def Edge (M : Machine X) (x : X) (a : Button) (fwd : Bool) (z : X) :=
  if fwd then M.go a x = z else M.go a z = x

abbrev Event := Button × Bool × Bool

def Trace (M : Machine X) (x : X) : List Event → Prop
  | [] => True
  | (a,d,c)::w => ∃ z, Edge M x a d z ∧ M.color z = c ∧ Trace M z w

def Same (M : Machine X) (x : X) (Q : Machine Y) (y : Y) :=
  M.color x = Q.color y ∧ ∀ w, Trace M x w ↔ Trace Q y w

theorem forward (M : Machine X) (x : X) (a : Button) (c : Bool) (w : List Event) :
    Trace M x ((a,true,c)::w) ↔ M.color (M.go a x) = c ∧ Trace M (M.go a x) w := by
  simp [Trace,Edge]

theorem residual (eq : Same M x Q y) (a : Button) :
    Same M (M.go a x) Q (Q.go a y) := by
  have test (c : Bool) (w : List Event) := eq.2 ((a,true,c)::w)
  simp only [forward] at test
  have col := ((test _ []).mpr ⟨rfl,True.intro⟩).1
  exact ⟨col,fun w => ⟨fun h => ((test _ w).mp ⟨rfl,h⟩).2,
    fun h => ((test _ w).mpr ⟨rfl,h⟩).2⟩⟩

theorem reached {z : X} (eq : Same M x Q y) (reach : Reach M x z) :
    ∃ w, Same M z Q w := by
  induction reach with
  | start => exact ⟨y,eq⟩
  | next _ a ih =>
    obtain ⟨w,ok⟩ := ih
    exact ⟨_,residual ok a⟩

inductive Ref (r : Nat)
  | red (i : Nat) (hi : i ≤ r)
  | green

open Ref

def refGo (r : Nat) : Button → Ref r → Ref r
  | A,red i _ => red (min (i+1) r) (by omega)
  | A,green => green
  | B,red _ _ => green
  | B,green => red r (Nat.le_refl _)

def ref (r : Nat) : Machine (Ref r) where
  color z := match z with | red _ _ => false | green => true
  go := refGo r

def start (r : Nat) : Ref r := red 0 (Nat.zero_le r)

def undo (k : Nat) : List Event := List.replicate k (A,false,false)

theorem undo_depth (hi : i ≤ r) (k : Nat) :
    Trace (ref r) (red i hi) (undo k) ↔ i = r ∨ k ≤ i := by
  induction k generalizing i with
  | zero => simp [undo,Trace]
  | succ k ih =>
    rw [show undo (k+1) = (A,false,false)::undo k from rfl,Trace]
    constructor
    · rintro ⟨z,edge,_,play⟩
      cases z with
      | green => contradiction
      | red j hj =>
        change red (min (j+1) r) _ = red i _ at edge
        have := (ih hj).mp play
        simp only [Ref.red.injEq] at edge
        omega
    intro h
    by_cases last : i = r
    · subst i
      refine ⟨red r (by omega),?_,rfl,(ih _).mpr (.inl rfl)⟩
      simp [Edge,ref,refGo,Nat.min_eq_right (show r ≤ r+1 by omega)]
    refine ⟨red (i-1) (by omega),?_,rfl,(ih _).mpr (.inr (by omega))⟩
    simp only [Edge,Bool.false_eq_true,if_false,ref,refGo,Ref.red.injEq]
    omega

theorem positive_seat (eq : Same M x (ref r) (start r)) (hi : i < r) :
    ∃ z, M.color z = false ∧ ∀ k, Trace M z (undo k) ↔ k ≤ i := by
  have find (d : Nat) (hd : d ≤ r) : ∃ z, Same M z (ref r) (red d hd) := by
    induction d with
    | zero => exact ⟨x,eq⟩
    | succ d ih =>
      obtain ⟨z,ok⟩ := ih (by omega)
      have go := residual ok A
      have step : (ref r).go A (red d (by omega)) = red (d+1) hd := by
        simp [ref,refGo,Nat.min_eq_left hd]
      rw [step] at go
      exact ⟨_,go⟩
  obtain ⟨z,ok⟩ := find i (by omega)
  refine ⟨z,ok.1,fun k => (ok.2 _).trans ?_⟩
  rw [undo_depth]
  omega

theorem red_goes_green (eq : Same M x (ref r) (start r)) {z : X}
    (reach : Reach M x z) (redSeat : M.color z = false) :
    M.color (M.go B z) = true := by
  obtain ⟨w,ok⟩ := reached eq reach
  cases w with
  | green => exact (Bool.false_ne_true (redSeat.symm.trans ok.1)).elim
  | red _ _ => exact (residual ok B).1

theorem return_needed (eq : Same M x (ref r) (start r)) {z : X}
    (reach : Reach M x z) (greenSeat : M.color z = true) :
    ∃ u, M.go B u = z ∧ M.color u = false ∧ Trace M u (undo r) := by
  obtain ⟨w,ok⟩ := reached eq reach
  cases w with
  | red _ _ => exact (Bool.false_ne_true (ok.1.symm.trans greenSeat)).elim
  | green =>
    apply (ok.2 ((B,false,false)::undo r)).mpr
    exact ⟨red r (by omega),rfl,rfl,(undo_depth _ _).mpr (.inl rfl)⟩

/-- A finite list covers all seats. Duplicates waste budget. -/
def Fits (X : Type) (N : Nat) := ∃ xs : List X, xs.length ≤ N ∧ ∀ z, z ∈ xs

theorem thin {N : Nat} (bound : Fits X N) :
    ∃ xs : List X, xs.Nodup ∧ xs.length ≤ N ∧ ∀ z, z ∈ xs := by
  obtain ⟨xs,limit,full⟩ := bound
  have aux (l : List X) : ∃ s : List X, s.Nodup ∧ s.length ≤ l.length ∧ ∀ z ∈ l, z ∈ s := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons x xs ih =>
      obtain ⟨s,nd,len,h⟩ := ih
      by_cases seen : x ∈ s
      · exact ⟨s,nd,by simp; omega,fun z hz => by
          rcases List.mem_cons.mp hz with rfl | tail
          · exact seen
          exact h z tail⟩
      refine ⟨x::s,List.nodup_cons.mpr ⟨seen,nd⟩,by simp [len],?_⟩
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (h z))
  obtain ⟨s,nd,len,h⟩ := aux xs
  exact ⟨s,nd,Nat.le_trans len limit,fun z => h z (full z)⟩

theorem count {xs : List X} {ys : List Y} (R : X → Y → Prop) (nd : xs.Nodup)
    (cover : ∀ u ∈ xs, ∃ v ∈ ys, R u v)
    (sep : ∀ u u' v, R u v → R u' v → u = u') :
    xs.length ≤ ys.length := by
  letI := Classical.typeDecidableEq Y
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons u xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨v,hv,hit⟩ := cover u (List.mem_cons_self _ _)
    have goes (x : X) (hx : x ∈ xs) : ∃ y ∈ ys.erase v, R x y := by
      obtain ⟨y,hy,ok⟩ := cover x (List.mem_cons_of_mem _ hx)
      have ne : y ≠ v := fun eq => miss ((sep x u v (eq ▸ ok) hit) ▸ hx)
      exact ⟨y,(List.mem_erase_of_ne ne).mpr hy,ok⟩
    have le := ih nd goes
    have len := (List.perm_cons_erase hv).length_eq
    simp only [List.length_cons] at len ⊢
    omega

theorem split_size (xs : List X) (p : X → Bool) :
    (xs.filter p).length + (xs.filter fun z => !(p z)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    cases h : p z <;> simp [List.filter,h] <;> omega

def slots (ys : List X) (b : Nat) := ys.bind fun z => (List.range b).map fun j => (z,j)

theorem slot_size (ys : List X) (b : Nat) : (slots ys b).length = ys.length*b := by
  unfold slots
  induction ys with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.bind_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,ih,Nat.succ_mul]
    omega

def copies (r b : Nat) := 1+(r-1)/(b-1)

theorem copies_le (hr : 0 < r) (hb : 2 ≤ b) :
    copies r b ≤ t ↔ r ≤ t*(b-1) := by
  have h := Nat.div_lt_iff_lt_mul (k := b-1) (x := r-1) (y := t) (by omega)
  unfold copies
  omega

theorem lower {N : Nat} (hr : 0 < r) (eq : Same M x (ref r) (start r))
    (all : ∀ z, Reach M x z) (bound : Fits X N) (width : Width M b) :
    2 ≤ b ∧ r + 2*copies r b ≤ N := by
  obtain ⟨xs,nd,limit,full⟩ := thin bound
  obtain ⟨mark,branch,inject⟩ := width
  let g := xs.filter M.color
  let reds := xs.filter fun z => !(M.color z)
  let long : X → Bool := fun z => @decide (Trace M z (undo r)) (Classical.propDecidable _)
  have yes (z) : long z = true ↔ Trace M z (undo r) := by simp [long]
  have neg (z) : (!long z) = true ↔ ¬ Trace M z (undo r) := by rw [← yes]; cases long z <;> simp
  let slow := reds.filter long
  let fast := reds.filter fun z => !(long z)
  have gg (z) : z ∈ g ↔ M.color z = true := by simp [g,full]
  have rr (z) : z ∈ reds ↔ M.color z = false := by simp [reds,full]
  have gl : g.length ≤ slow.length := by
    apply count (fun z u => M.go B u = z) (nd.sublist (List.filter_sublist xs))
    · intro z hz
      obtain ⟨u,go,col,play⟩ := return_needed eq (all z) ((gg z).mp hz)
      exact ⟨u,List.mem_filter.mpr ⟨(rr u).mpr col,(yes _).mpr play⟩,go⟩
    exact fun _ _ _ h h' => h.symm.trans h'
  have rf : r ≤ fast.length := by
    rw [← List.length_range (n := r)]
    refine count (fun i z => ∀ k, Trace M z (undo k) ↔ k ≤ i) (List.nodup_range r) ?_ ?_
    · intro i hi
      obtain ⟨z,col,d⟩ := positive_seat eq (List.mem_range.mp hi)
      have no : ¬ Trace M z (undo r) := fun tr =>
        (Nat.not_le_of_lt (List.mem_range.mp hi)) ((d r).mp tr)
      exact ⟨z,List.mem_filter.mpr ⟨(rr z).mpr col,(neg _).mpr no⟩,d⟩
    intro i j z hi hj
    exact Nat.le_antisymm ((hj i).mp ((hi i).mpr (Nat.le_refl _)))
      ((hi j).mp ((hj j).mpr (Nat.le_refl _)))
  have cap : reds.length ≤ g.length*b := by
    rw [← slot_size]
    apply count (fun z p => (M.go B z, mark B z) = p) (nd.sublist (List.filter_sublist xs))
    · intro z hz
      have col := red_goes_green eq (all z) ((rr z).mp hz)
      exact ⟨_,List.mem_bind.mpr ⟨_,(gg _).mpr col,
        List.mem_map.mpr ⟨_,List.mem_range.mpr (branch B z),rfl⟩⟩,rfl⟩
    intro z u p h h'
    exact inject B z u (congrArg Prod.fst (h.trans h'.symm)) (congrArg Prod.snd (h.trans h'.symm))
  have partition : g.length + reds.length = xs.length := split_size xs M.color
  have divide : slow.length + fast.length = reds.length := split_size reds long
  have wide : 2 ≤ b := by
    by_cases bad : b ≤ 1
    · have := Nat.mul_le_mul_left g.length bad
      rw [Nat.mul_one] at this
      omega
    omega
  have use := (copies_le (t := g.length) hr wide).mpr (by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]; omega)
  exact ⟨wide,by omega⟩

/-! A matching device. Keep one seat at each depth i < r and t copies
of both the bottom red and green. The low seats form an alternating B cycle.
The s spare branches at each green seat receive the high red seats. -/

inductive Seat (r t : Nat)
  | high (i : Nat) (hi : i < r)
  | low (j : Nat) (hj : j < t)
  | win (j : Nat) (hj : j < t)

open Seat

structure Plan (r t s : Nat) : Prop where
  green : 0 < t
  spare : 0 < s
  room : r ≤ t*s

variable {s : Nat} (P : Plan r t s)

def go (P : Plan r t s) : Button → Seat r t → Seat r t
  | A,high i _ => if h : i+1 < r then high (i+1) h else low 0 P.green
  | A,low j hj => low j hj
  | A,win j hj => win j hj
  | B,high i hi => win (i/s)
      ((Nat.div_lt_iff_lt_mul P.spare).mpr (Nat.lt_of_lt_of_le hi P.room))
  | B,low j hj => win j hj
  | B,win j _ => low ((j+1)%t) (Nat.mod_lt _ P.green)

def kit (P : Plan r t s) : Machine (Seat r t) where
  color z := match z with | win _ _ => true | _ => false
  go := go P

def label (r t s : Nat) : Button → Seat r t → Nat
  | A,high _ _ => 1
  | B,high i _ => i%s + 1
  | _,_ => 0

theorem rotate_inj (hi : i < t) (hj : j < t)
    (h : (i+1)%t = (j+1)%t) : i = j := by
  have red (u : Nat) (hu : u < t) :
      (u+1)%t = if u+1 < t then u+1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [show u+1 = t by omega,Nat.mod_self]
  rw [red i hi,red j hj] at h
  split at h <;> split at h <;> omega

theorem branches (P : Plan r t s) : Width (kit P) (s+1) := by
  refine ⟨label r t s,?_,?_⟩
  · intro a z
    have := P.spare
    cases a <;> cases z <;> simp only [label] <;> try omega
    exact Nat.succ_lt_succ (Nat.mod_lt _ P.spare)
  intro a x y eq same
  cases a <;> cases x <;> cases y <;>
    simp only [kit,go,label,Seat.high.injEq,Seat.low.injEq,Seat.win.injEq,
      Nat.succ.injEq] at * <;> try contradiction
  all_goals try assumption
  · split at eq <;> split at eq <;> simp at eq <;> omega
  · rename_i i hi j hj
    have p := Nat.mod_add_div i s
    have q := Nat.mod_add_div j s
    rw [same,eq] at p
    omega
  exact rotate_inj (by assumption) (by assumption) eq

def first (t : Nat) (hr : 0 < r) : Seat r t := high 0 hr

theorem accessible (P : Plan r t s) (hr : 0 < r) (z : Seat r t) :
    Reach (kit P) (first t hr) z := by
  have highs (i : Nat) (hi : i < r) : Reach (kit P) (first t hr) (high i hi) := by
    induction i with
    | zero => exact .start
    | succ i ih =>
      have edge := (ih (by omega)).next A
      simpa only [kit,go,dif_pos hi] using edge
  have lows (j : Nat) (hj : j < t) : Reach (kit P) (first t hr) (low j hj) := by
    induction j with
    | zero =>
      have edge := (highs (r-1) (by omega)).next A
      simpa only [kit,go,dif_neg (show ¬ r-1+1 < r by omega)] using edge
    | succ j ih =>
      have edge := ((ih (by omega)).next B).next B
      simpa only [kit,go,Nat.mod_eq_of_lt hj] using edge
  cases z with
  | high _ hi => exact highs _ hi
  | low _ hj => exact lows _ hj
  | win _ hj => exact (lows _ hj).next B

theorem size (r t : Nat) : Fits (Seat r t) (r + 2*t) := by
  let range (d : Nat) (f : (i : Nat) → i < d → Seat r t) :=
    (List.range d).filterMap fun i => if h : i < d then some (f i h) else none
  have len (d : Nat) (f : (i : Nat) → i < d → Seat r t) :
      (range d f).length ≤ d := by
    have a := List.length_filterMap_le (l := List.range d)
      (f := fun i => if h : i < d then some (f i h) else none)
    simpa only [List.length_range] using a
  have mem (d : Nat) (f : (i : Nat) → i < d → Seat r t) (i : Nat) (hi : i < d) :
      f i hi ∈ range d f :=
    List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,by simp [hi]⟩
  refine ⟨range r high ++ range t low ++ range t win,?_,?_⟩
  · rw [List.length_append,List.length_append]
    have := len r high
    have := len t low
    have := len t win
    omega
  intro z
  cases z with
  | high i hi => exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (mem _ _ _ hi))))
  | low j hj => exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (mem _ _ _ hj))))
  | win j hj => exact List.mem_append.mpr (.inr (mem _ _ _ hj))

/-! Signed traces in both directions. A simulation may choose a different
predecessor from the one whose trace it has been asked to supply. -/

theorem simulate (R : X → Y → Prop)
    (color : ∀ x y, R x y → M.color x = Q.color y)
    (next : ∀ a x y, R x y → R (M.go a x) (Q.go a y))
    (back : ∀ a x y, R (M.go a x) y → ∃ v, Q.go a v = y ∧ R x v)
    (h : R x y) (w) : Trace M x w → Trace Q y w := by
  induction w generalizing x y with
  | nil => exact fun _ => True.intro
  | cons e w ih =>
    obtain ⟨a,d,c⟩ := e
    rintro ⟨z,edge,col,play⟩
    cases d with
    | true =>
      change M.go a x = z at edge
      subst z
      have rel := next a _ _ h
      exact ⟨_,rfl,(color _ _ rel).symm.trans col,ih rel play⟩
    | false =>
      change M.go a z = x at edge
      subst x
      obtain ⟨v,move,rel⟩ := back a z y h
      exact ⟨v,move,(color _ _ rel).symm.trans col,ih rel play⟩

def project : Seat r t → Ref r
  | high i hi => red i (Nat.le_of_lt hi)
  | low _ _ => red r (Nat.le_refl r)
  | win _ _ => green

theorem project_step (P : Plan r t s) (a : Button) (z : Seat r t) :
    project ((kit P).go a z) = (ref r).go a (project z) := by
  cases z <;> cases a <;> simp only [kit,go,project,ref,refGo,Ref.red.injEq]
  · rename_i i hi
    by_cases h : i+1 < r
    · simp [h,project,Nat.min_eq_left (Nat.le_of_lt h)]
    simp [h,project,Nat.min_eq_right (Nat.le_of_not_gt h)]
  omega

theorem projects (P : Plan r t s) (z : Seat r t) (w : List Event) :
    Trace (kit P) z w → Trace (ref r) (project z) w := by
  refine simulate (fun x y => project x = y) ?_ ?_ ?_ rfl w
  · rintro x _ rfl; cases x <;> rfl
  · rintro a x _ rfl; exact project_step P a x
  rintro a x _ rfl
  exact ⟨project x,(project_step P a x).symm,rfl⟩

/-- A bottom seat can supply every red trace. High seats need only
    supply the traces of their matching red depth. -/
def Follows (x : Ref r) : Seat r t → Prop
  | high i hi => x = red i (Nat.le_of_lt hi)
  | low _ _ => (ref r).color x = false
  | win _ _ => (ref r).color x = true

theorem follows_color (P : Plan r t s) (x : Ref r) (z : Seat r t) (h : Follows x z) :
    (ref r).color x = (kit P).color z := by
  cases z with
  | high i hi =>
    simp only [Follows] at h
    subst x
    rfl
  | low _ _ => exact h
  | win _ _ => exact h

theorem follows_next (P : Plan r t s) (a : Button) (x : Ref r) (z : Seat r t)
    (h : Follows x z) : Follows ((ref r).go a x) ((kit P).go a z) := by
  cases z with
  | high i hi =>
    simp only [Follows] at h
    subst x
    cases a with
    | A =>
      simp only [ref,refGo,kit,go]
      split
      · simp only [Follows,Ref.red.injEq]
        omega
      rfl
    | B => rfl
  | low _ _ | win _ _ =>
    cases x <;> cases a <;> first | rfl | contradiction

theorem predecessor (hj : j < t) : ∃ i, i < t ∧ (i+1)%t = j := by
  by_cases zero : j = 0
  · subst j
    exact ⟨t-1,by omega,by rw [show t-1+1=t by omega,Nat.mod_self]⟩
  exact ⟨j-1,by omega,by rw [show j-1+1=j by omega,Nat.mod_eq_of_lt hj]⟩

theorem follows_back (P : Plan r t s) (a : Button) (x : Ref r) (z : Seat r t)
    (h : Follows ((ref r).go a x) z) :
    ∃ v, (kit P).go a v = z ∧ Follows x v := by
  cases a <;> cases x <;> cases z <;>
    simp only [Follows,ref,refGo,Ref.red.injEq] at h <;> try contradiction
  · rename_i i hi d hd
    have lt : i+1 < r := by omega
    have eq : i+1 = d := by omega
    exact ⟨high i (by omega),by simp only [kit,go,dif_pos lt,dif_pos hd,Seat.high.injEq,eq],rfl⟩
  · rename_i i hi j hj
    exact ⟨low j hj,rfl,rfl⟩
  · rename_i j hj
    exact ⟨win j hj,rfl,rfl⟩
  · rename_i i hi j hj
    exact ⟨low j hj,rfl,rfl⟩
  · omega
  rename_i j hj
  obtain ⟨i,hi,eq⟩ := predecessor hj
  exact ⟨win i hi,by simp [kit,go,eq],rfl⟩

theorem trace_exact (P : Plan r t s) (z : Seat r t) :
    Same (kit P) z (ref r) (project z) := by
  have rel : Follows (project z) z := by cases z <;> rfl
  exact ⟨(follows_color P _ _ rel).symm,fun w =>
    ⟨projects P z w, simulate Follows (follows_color P) (follows_next P) (follows_back P) rel w⟩⟩

def Permits (r b N : Nat) :=
  ∃ (X : Type) (M : Machine X) (x : X),
    Same M x (ref r) (start r) ∧ (∀ z, Reach M x z) ∧ Fits X N ∧ Width M b

theorem upper (hr : 0 < r) (hb : 2 ≤ b) : Permits r b (r+2*copies r b) := by
  let d := copies r b
  have P : Plan r d (b-1) :=
    ⟨Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right _ _),by omega,(copies_le hr hb).mp (Nat.le_refl _)⟩
  have ok := branches P
  rw [show b-1+1 = b by omega] at ok
  exact ⟨Seat r d,kit P,first d hr,trace_exact P _,accessible P hr,size r d,ok⟩

theorem Fits.mono {N D : Nat} (ok : Fits X N) (h : N ≤ D) : Fits X D := by
  obtain ⟨xs,le,full⟩ := ok
  exact ⟨xs,Nat.le_trans le h,full⟩

/-- Exact resource tradeoff. There are n red positions and one green.
    The minimum at b=2 is 3(n−1), and width one never suffices. -/
theorem sharp {n N : Nat} (hn : 2 ≤ n) :
    Permits (n-1) b N ↔
      2 ≤ b ∧ n-1 + 2*(1+(n-2)/(b-1)) ≤ N := by
  change Permits (n-1) b N ↔ 2 ≤ b ∧ n-1 + 2*copies (n-1) b ≤ N
  constructor
  · rintro ⟨_,_,_,eq,all,fit,width⟩
    exact lower (by omega) eq all fit width
  rintro ⟨wide,le⟩
  obtain ⟨Y,Q,y,eq,all,fit,width⟩ := upper (show 0 < n-1 by omega) wide
  exact ⟨Y,Q,y,eq,all,fit.mono le,width⟩

theorem width_two {n N : Nat} (hn : 2 ≤ n) :
    Permits (n-1) 2 N ↔ 3*(n-1) ≤ N := by
  rw [sharp hn]
  simp only [show 2-1 = 1 from rfl,Nat.div_one]
  omega

/-! Observing each available successor up to bisimulation. -/

structure Bisim (M : Machine X) (Q : Machine Y) (R : X → Y → Prop) : Prop where
  color : ∀ x y, R x y → M.color x = Q.color y
  forward : ∀ a x y, R x y → R (M.go a x) (Q.go a y)
  back : ∀ a x y, R (M.go a x) y → ∃ v, Q.go a v = y ∧ R x v
  forth : ∀ a y x, R x (Q.go a y) → ∃ u, M.go a u = x ∧ R u y

theorem Bisim.same {R : X → Y → Prop} (ok : Bisim M Q R) (h : R x y) : Same M x Q y :=
  ⟨ok.color x y h,fun w => ⟨simulate R ok.color ok.forward ok.back h w,
    simulate (fun y x => R x y) (fun _ _ h => (ok.color _ _ h).symm)
      (fun a _ _ h => ok.forward a _ _ h) ok.forth h w⟩⟩

theorem red_distinct (hi : i ≤ r) (hj : j ≤ r)
    (u : Same M x (ref r) (red i hi)) (v : Same M x (ref r) (red j hj)) : i = j := by
  have test (k : Nat) : (i = r ∨ k ≤ i) ↔ (j = r ∨ k ≤ j) :=
    (undo_depth hi k).symm.trans (((u.2 _).symm.trans (v.2 _)).trans (undo_depth hj k))
  have a := test i
  have b := test j
  omega

theorem class_lower {R : X → Ref r → Prop} {N : Nat} (ok : Bisim M (ref r) R)
    (h : R x (start r)) (bound : Fits X N) (width : Width M b) :
    r+1 ≤ b ∧ r+2 ≤ N := by
  obtain ⟨mark,wide,inj⟩ := width
  obtain ⟨xs,_,len,full⟩ := thin bound
  let g := M.go B x
  have hg : R g green := ok.forward B _ _ h
  have predecessors (i : Nat) (hi : i ≤ r) :
      ∃ u, M.go B u = g ∧ R u (red i hi) := ok.forth B _ _ hg
  have distinct (u : X) (i j : Nat) (hi : i ≤ r) (hj : j ≤ r)
      (a : R u (red i hi)) (c : R u (red j hj)) : i = j :=
    red_distinct hi hj (ok.same a) (ok.same c)
  constructor
  · have len' : (List.range (r+1)).length ≤ (List.range b).length := by
      refine count (fun i j => ∃ (hi : i ≤ r) (u : X),
        M.go B u = g ∧ R u (red i hi) ∧ mark B u = j) (List.nodup_range _) ?_ ?_
      · intro i hi
        have le : i ≤ r := Nat.le_of_lt_succ (List.mem_range.mp hi)
        obtain ⟨u,edge,rel⟩ := predecessors i le
        exact ⟨_,List.mem_range.mpr (wide B u),le,u,edge,rel,rfl⟩
      rintro i j d ⟨hi,u,eu,hu,du⟩ ⟨hj,v,ev,hv,dv⟩
      have same := inj B u v (eu.trans ev.symm) (du.trans dv.symm)
      subst v
      exact distinct u i j hi hj hu hv
    simpa only [List.length_range] using len'
  have col : M.color g = true := ok.color _ _ hg
  have lowerSeats : (List.range (r+1)).length ≤ (xs.filter fun z => !(M.color z)).length := by
    refine count (fun i u => ∃ hi : i ≤ r, R u (red i hi)) (List.nodup_range _) ?_ ?_
    · intro i hi
      have le : i ≤ r := Nat.le_of_lt_succ (List.mem_range.mp hi)
      obtain ⟨u,_,rel⟩ := predecessors i le
      have redCol : M.color u = false := ok.color _ _ rel
      exact ⟨u,List.mem_filter.mpr ⟨full u,by simp [redCol]⟩,le,rel⟩
    rintro i j u ⟨hi,hu⟩ ⟨hj,hv⟩
    exact distinct u i j hi hj hu hv
  rw [List.length_range] at lowerSeats
  have nonempty : 0 < (xs.filter M.color).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨full g,col⟩)
  have := split_size xs M.color
  omega

def refMark (r : Nat) : Button → Ref r → Nat
  | A,red i _ => if i = r then 1 else 0
  | B,red i _ => i
  | _,green => 0

theorem ref_width (hr : 0 < r) (wide : r+1 ≤ b) : Width (ref r) b := by
  refine ⟨refMark r,?_,?_⟩
  · intro a v
    cases a <;> cases v <;> simp only [refMark] <;> try omega
    split <;> omega
  intro a v w eq same
  cases a <;> cases v <;> cases w <;>
    simp only [ref,refGo,refMark,Ref.red.injEq] at * <;> try contradiction
  all_goals first | trivial | split at same <;> split at same <;> omega

theorem ref_size (r : Nat) : Fits (Ref r) (r+2) := by
  let f := fun i => red (min i r) (show min i r ≤ r by omega)
  refine ⟨green :: (List.range (r+1)).map f,by simp,?_⟩
  intro z
  cases z with
  | green => exact List.mem_cons_self _ _
  | red i hi =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),
      by simp [f,Nat.min_eq_left hi]⟩)

theorem ref_reachable (r : Nat) (v : Ref r) : Reach (ref r) (start r) v := by
  cases v with
  | green => exact Reach.next Reach.start B
  | red i hi =>
    induction i with
    | zero => exact .start
    | succ i ih =>
      have m := (ih (by omega)).next A
      simpa only [ref,refGo,Nat.min_eq_left hi] using m

def BranchPermits (r b N : Nat) :=
  ∃ (X : Type) (M : Machine X) (x : X) (R : X → Ref r → Prop),
    Bisim M (ref r) R ∧ R x (start r) ∧ (∀ z, Reach M x z) ∧ Fits X N ∧ Width M b

theorem branching {n N : Nat} (hn : 2 ≤ n) :
    BranchPermits (n-1) b N ↔ n ≤ b ∧ n+1 ≤ N := by
  constructor
  · rintro ⟨_,_,_,_,ok,h,_,bound,width⟩
    have := class_lower ok h bound width
    omega
  rintro ⟨wide,le⟩
  refine ⟨Ref (n-1),ref (n-1),start _,Eq,?_,rfl,ref_reachable _,
    (ref_size _).mono (by omega),ref_width (by omega) (by omega)⟩
  exact ⟨fun _ _ h => congrArg _ h,fun a _ _ h => congrArg _ h,
    fun _ u _ h => ⟨u,h,rfl⟩,fun _ u _ h => ⟨u,h.symm,rfl⟩⟩

/-! With only forward observations the bit itself is sufficient. -/
def run (M : Machine X) (x : X) : List Button → X
  | [] => x
  | a::w => run M (M.go a x) w

def ForwardPermits (r b N : Nat) :=
  ∃ (X : Type) (M : Machine X) (x : X),
    (∀ w, M.color (run M x w) = (ref r).color (run (ref r) (start r) w)) ∧
    (∀ z, Reach M x z) ∧ Fits X N ∧ Width M b

def bit : Machine Bool where
  color x := x
  go a x := match a with | A => x | B => !x

theorem bit_exact (r : Nat) (y : Ref r) (w : List Button) :
    run bit ((ref r).color y) w = (ref r).color (run (ref r) y w) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    have step : bit.go a ((ref r).color y) = (ref r).color ((ref r).go a y) := by
      cases a <;> cases y <;> rfl
    simp only [run,step,ih]

theorem forward_only (r b N : Nat) : ForwardPermits r b N ↔ 1 ≤ b ∧ 2 ≤ N := by
  constructor
  · rintro ⟨X,M,x,eq,_,bound,tag,wide,_⟩
    obtain ⟨xs,len,full⟩ := bound
    have redBit : M.color x = false := eq []
    have greenBit : M.color (M.go B x) = true := eq [B]
    have both : [false,true].length ≤ xs.length := by
      apply count (fun c z => M.color z = c) (by simp [List.nodup_cons])
      · intro c _
        cases c
        · exact ⟨_,full x,redBit⟩
        exact ⟨_,full _,greenBit⟩
      exact fun _ _ _ h h' => h.symm.trans h'
    have := wide B x
    change 2 ≤ xs.length at both
    omega
  rintro ⟨wide,le⟩
  refine ⟨Bool,bit,false,bit_exact r (start r),?_,⟨[false,true],le,?_⟩,
    fun _ _ => 0,fun _ _ => wide,?_⟩
  · intro z
    cases z
    · exact .start
    exact Reach.next Reach.start B
  · intro z; cases z <;> simp
  intro a x y edge _
  cases a <;> cases x <;> cases y <;> first | rfl | contradiction

/-! A partial implementation cannot do better. Determinism and forward
accessibility force each command to be enabled at every seat. -/

structure Partial (X : Type) where
  color : X → Bool
  go : Button → X → Option X

namespace Partial
variable (D : Partial X)

def Width (b : Nat) :=
  ∃ mark : Button → X → Nat, (∀ a x y, D.go a x = some y → mark a x < b) ∧
    ∀ a x y z, D.go a x = some z → D.go a y = some z → mark a x = mark a y → x = y

inductive Accessible (D : Partial X) (x : X) : X → Prop
  | start : Accessible D x x
  | next {u z} : Accessible D x u → (a : Button) → D.go a u = some z → Accessible D x z

def Play (x : X) : List Event → Prop
  | [] => True
  | (a,d,c)::w => ∃ z, (if d then D.go a x = some z else D.go a z = some x) ∧
    D.color z = c ∧ Play z w

def Equivalent (x : X) (Q : Machine Y) (y : Y) :=
  D.color x = Q.color y ∧ ∀ w, D.Play x w ↔ Trace Q y w

theorem inherited (eq : D.Equivalent x Q y) {z : X} (path : D.Accessible x z) :
    ∃ q, D.Equivalent z Q q := by
  induction path with
  | start => exact ⟨y,eq⟩
  | @next u v _ a step ih =>
    obtain ⟨q,ok⟩ := ih
    have test (c : Bool) (w : List Event) :
        (D.color v = c ∧ D.Play v w) ↔
        (Q.color (Q.go a q) = c ∧ Trace Q (Q.go a q) w) := by
      simpa only [Play,if_true,step,Option.some.injEq,exists_eq_left',
        forward] using ok.2 ((a,true,c)::w)
    exact ⟨Q.go a q,((test _ []).mpr ⟨rfl,True.intro⟩).1,fun w =>
      ⟨fun h => ((test _ w).mp ⟨rfl,h⟩).2,fun h => ((test _ w).mpr ⟨rfl,h⟩).2⟩⟩

def complete : Machine X := ⟨D.color,fun a z => (D.go a z).getD z⟩

theorem enabled (eq : D.Equivalent x Q y) (all : ∀ z, D.Accessible x z)
    (a : Button) (z : X) : D.go a z = some (D.complete.go a z) := by
  obtain ⟨q,ok⟩ := D.inherited eq (all z)
  have test := (ok.2 ((a,true,Q.color (Q.go a q))::[])).mpr
    ⟨_,rfl,rfl,True.intro⟩
  obtain ⟨u,edge,_⟩ := test
  change D.go a z = some u at edge
  simp [complete,edge]

theorem transport (eq : D.Equivalent x Q y) (all : ∀ z, D.Accessible x z)
    (width : D.Width b) :
    Same D.complete x Q y ∧ (∀ z, Reach D.complete x z) ∧ SignedReturn.Width D.complete b := by
  have on := D.enabled eq all
  have play (w : List Event) (z : X) : D.Play z w ↔ Trace D.complete z w := by
    induction w generalizing z with
    | nil => rfl
    | cons e w ih =>
      obtain ⟨a,d,c⟩ := e
      cases d <;> simp only [Play,Trace,Edge,Bool.false_eq_true,if_false,if_true,
        on,Option.some.injEq,ih,show D.complete.color = D.color from rfl]
  refine ⟨⟨eq.1,fun w => (play w x).symm.trans (eq.2 w)⟩,?_,?_⟩
  · intro z
    induction all z with
    | start => exact .start
    | @next u v _ a step ih =>
      rw [Option.some.inj (step.symm.trans (on a u))]
      exact .next ih a
  obtain ⟨mark,wide,inj⟩ := width
  exact ⟨mark,fun a u => wide a u _ (on a u),
    fun a u v same => inj a u v _ (on a u) ((on a v).trans (congrArg some same.symm))⟩

theorem lower_bound {n N : Nat} (hn : 2 ≤ n) (eq : D.Equivalent x (ref (n-1)) (start (n-1)))
    (all : ∀ z, D.Accessible x z) (width : D.Width b) (fit : Fits X N) :
    2 ≤ b ∧ n-1+2*(1+(n-2)/(b-1)) ≤ N := by
  obtain ⟨same,access,wide⟩ := D.transport eq all width
  exact (sharp hn).mp ⟨X,D.complete,x,same,access,fit,wide⟩

end Partial
end SignedReturn
