/-!
Exact readout on square tori. Prepend ThreePass, TapeAction, TapeSupport
and TapePeriod in this order, dropping redundant imports.
For any indexed family of n permutations the same X and Y serve all
queries. The first schedule uses side 6n+5 and queries at lengths 3i+5.
The second uses side 6n and repeats the entire table indefinitely.
-/
namespace TapeReadout

open ThreePass ThreePass.Group TapeAction TapeAction.Torus TapeSupport

abbrev Grid (m : Nat) := Site m
abbrev Tag (n : Nat) := Fin n × Bool
variable {n : Nat} {I : Type}

/-- A schedule specifies the center of each tag, the query times and
    the selected index. Occurrences use TapeSupport's fourteen offsets.
    Size m here means a torus of side m+1, including singleton axes. -/
structure Schedule (n : Nat) (I : Type) where
  m : Nat
  address : Fin n → Nat
  time : I → Nat
  index : I → Fin n
  origin : ∀ i s p,
    wrap (m+1 : Nat) (site (time i) (address s) p) = (0,0) ↔
      Home (index i).val s.val p
  collision : ∀ i s u p q,
    wrap (m+1 : Nat) (site (time i) (address s) p) =
      wrap (m+1 : Nat) (site (time i) (address u) q) →
      Same (index i).val s.val u.val p q

def coord (n : Nat) (z : Int) : Fin (n + 1) :=
  ⟨(z % (n + 1 : Nat)).toNat,by
    have := Int.emod_lt_of_pos z (b := (n + 1 : Nat)) (by omega)
    have val := Int.toNat_of_nonneg (Int.emod_nonneg z (b := (n + 1 : Nat)) (by omega))
    omega⟩

theorem coord_val (n : Nat) (z : Int) :
    ((coord n z).val : Int) = z % (n + 1 : Nat) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem translate (n t : Nat) (z : Int) : offset t (coord n z) = coord n (z+t) := by
  apply Fin.ext
  have eq : ((offset t (coord n z)).val : Int) = (coord n (z+t)).val := by
    rw [coord_val]
    change (((((coord n z).val + t) % (n + 1) : Nat)) : Int) = _
    rw [Int.ofNat_emod,Int.natCast_add,coord_val,Int.add_emod z]
    exact (Int.add_emod _ _ _).trans (by rw [Int.emod_emod])
  omega

def cell (n : Nat) (p : Int × Int) : Grid n := (coord n p.1,coord n p.2)

theorem cell_eq (n : Nat) (a b : Int × Int) :
    cell n a = cell n b ↔ wrap (n+1 : Nat) a = wrap (n+1 : Nat) b := by
  constructor
  · intro hit
    have eq := congrArg (fun k : Grid n => ((k.1.val : Int),(k.2.val : Int))) hit
    simp only [cell,coord_val] at eq
    exact eq
  intro hit
  simp only [wrap,Prod.mk.injEq] at hit
  exact Prod.ext (Fin.ext (congrArg Int.toNat hit.1)) (Fin.ext (congrArg Int.toNat hit.2))

def home (m : Nat) := cell m (0,0)

variable (R : Schedule n I)

def center (u : Tag n) : Grid R.m :=
  if u.2 then cell R.m (0,R.address u.1) else cell R.m (R.address u.1,1)

inductive View
  | start | up | across | east | eastUp | north | northAcross
  deriving DecidableEq

open View

def look (n t : Nat) : View → Motion (Grid n)
  | start => 1
  | up => vertical _
  | across => horizontal _
  | east => power (horizontal _) t
  | eastUp => power (horizontal _) t * vertical _
  | north => power (vertical _) t
  | northAcross => power (vertical _) t * horizontal _

def occurrence : View → Bool → Occ
  | start => fun b => if b then .initR1 else .initL1
  | up => fun b => if b then .initR2 else .initL2
  | across => fun b => if b then .initR3 else .initL3
  | east => fun b => if b then .horizR1 else .horizL1
  | eastUp => fun b => if b then .horizR2 else .horizL2
  | north => fun b => if b then .vertR1 else .vertL1
  | northAcross => fun b => if b then .vertR2 else .vertL2

def point (t : Nat) (v : View) (u : Tag n) : Grid R.m :=
  cell R.m (site t (R.address u.1) (occurrence v u.2))

theorem reach (t : Nat) (v : View) (u : Tag n) :
    (look R.m t v).run (point R t v u) = center R u := by
  obtain ⟨s,b⟩ := u
  cases v <;> cases b <;>
    simp only [point,center,look,occurrence,Bool.false_eq_true,if_true,if_false,site,
      run_mul,(endpoints t _).1,(endpoints t _).2] <;>
    simp only [horizontal,vertical,cell,translate,Int.natCast_one,Int.sub_add_cancel,show -(t : Int)+t = 0 by omega] <;> rfl

theorem locate {t : Nat} {v : View} {u : Tag n} {k : Grid R.m} :
    (look R.m t v).run k = center R u ↔ k = point R t v u := by
  rw [← reach R t v]
  exact ⟨fun eq => by simpa only [Motion.undo] using congrArg (look R.m t v).back eq,
    congrArg _⟩

theorem decode {v w : View} {a b : Bool} (eq : occurrence v a = occurrence w b) :
    v = w ∧ a = b := by
  let undo : Occ → View × Bool
    | .initL1 => (start,false) | .initR1 => (start,true)
    | .initL2 => (up,false) | .initR2 => (up,true)
    | .initL3 => (across,false) | .initR3 => (across,true)
    | .horizL1 => (east,false) | .horizR1 => (east,true)
    | .horizL2 => (eastUp,false) | .horizR2 => (eastUp,true)
    | .vertL1 => (north,false) | .vertR1 => (north,true)
    | .vertL2 => (northAcross,false) | .vertR2 => (northAcross,true)
  have law (k : View) (c : Bool) : undo (occurrence k c) = (k,c) := by cases k <;> cases c <;> rfl
  have h := congrArg undo eq
  rwa [law,law,Prod.mk.injEq] at h

theorem at_origin (i : I) (v : View) (u : Tag n) :
    point R (R.time i) v u = home R.m ↔
      (v = eastUp ∧ u = (R.index i,false)) ∨ (v = north ∧ u = (R.index i,true)) := by
  unfold point home
  rw [cell_eq,show wrap (R.m+1 : Nat) (0,0) = (0,0) by simp [wrap,Int.zero_emod],R.origin]
  constructor
  · rintro ⟨same,tag⟩
    have s : u.1 = R.index i := Fin.ext (by omega)
    rcases tag with l | r
    · have p := decode (v := v) (w := eastUp) (a := u.2) (b := false) l
      exact .inl ⟨p.1,Prod.ext s p.2⟩
    have p := decode (v := v) (w := north) (a := u.2) (b := true) r
    exact .inr ⟨p.1,Prod.ext s p.2⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [occurrence,Home]

theorem collision (i : I) {v w : View} {a b : Tag n}
    (eq : point R (R.time i) v a = point R (R.time i) w b) :
    (v = w ∧ a = b) ∨ point R (R.time i) v a = home R.m := by
  unfold point at eq
  rw [cell_eq] at eq
  rcases R.collision i a.1 b.1 _ _ eq with ⟨first,same⟩ | ⟨hit,_⟩
  · have p := decode first
    have same' : a.1 = b.1 := Fin.ext (by omega)
    exact .inl ⟨p.1,Prod.ext same' p.2⟩
  right
  unfold point home
  rw [cell_eq,show wrap (R.m+1 : Nat) (0,0) = (0,0) by simp [wrap,Int.zero_emod],R.origin]
  exact hit

theorem unique_center (i : I) {a b : Tag n} (eq : center R a = center R b) : a = b := by
  have center_start (u : Tag n) : center R u = point R (R.time i) start u :=
    (reach R (R.time i) start u).symm
  rw [center_start,center_start b] at eq
  rcases collision R i eq with h | home
  · exact h.2
  simp [at_origin] at home

/-! An impulse at each center supplies both potentials. -/
variable {G : Type} [Group G]

structure Labels (R : Schedule n I) (G : Type) [Group G] where
  value : Tag n → G
  twice : ∀ u, value u * value u = 1

namespace Labels

variable {R : Schedule n I} (L : Labels R G)

noncomputable def impulse (k : Grid R.m) : G := by
  letI := Classical.propDecidable
  exact if h : ∃ u, k = center R u then L.value (Classical.choose h) else 1

theorem marked (i : I) (u : Tag n) : L.impulse (center R u) = L.value u := by
  have h : ∃ v, center R u = center R v := ⟨u,rfl⟩
  rw [impulse,dif_pos h,← unique_center R i (Classical.choose_spec h)]

theorem absent {k : Grid R.m} (off : ∀ u, k ≠ center R u) : L.impulse k = 1 := by
  have h : ¬∃ u, k = center R u := fun ⟨u,yes⟩ => off u yes
  rw [impulse,dif_neg h]

theorem involution (k : Grid R.m) : L.impulse k * L.impulse k = 1 := by
  unfold impulse
  split
  · exact L.twice _
  exact left _

noncomputable def sample (i : I) (v : View) (k : Grid R.m) :=
  L.impulse ((look R.m (R.time i) v).run k)

theorem at_home (i : I) (v : View) (a : v ≠ eastUp) (b : v ≠ north) :
    L.sample i v (home R.m) = 1 := by
  apply L.absent
  intro u eq
  have h := (at_origin R i v u).mp ((locate R).mp eq).symm
  exact h.elim (fun x => a x.1) (fun x => b x.1)

theorem selected (i : I) :
    L.sample i eastUp (home R.m) = L.value (R.index i,false) ∧
    L.sample i north (home R.m) = L.value (R.index i,true) := by
  have l := ((at_origin R i eastUp (R.index i,false)).mpr (.inl ⟨rfl,rfl⟩)).symm
  have r := ((at_origin R i north (R.index i,true)).mpr (.inr ⟨rfl,rfl⟩)).symm
  constructor
  · rw [sample,(locate R).mpr l,L.marked i]
  rw [sample,(locate R).mpr r,L.marked i]

/-- One nonidentity sample rules out every other sample off home. -/
theorem alone (i : I) {k : Grid R.m} (away : k ≠ home R.m) {v w : View}
    (diff : v ≠ w) (on : L.sample i v k ≠ 1) : L.sample i w k = 1 := by
  apply L.absent
  intro b hb
  apply on
  apply L.absent
  intro a ha
  have ea := (locate R).mp ha
  rcases collision R i (ea.symm.trans ((locate R).mp hb)) with hit | orig
  · exact diff hit.1
  exact away (ea.trans orig)

theorem initial (i : I) {k : Grid R.m} {v w : View} (diff : v ≠ w)
    (a : v ≠ eastUp) (b : v ≠ north) (on : L.sample i v k ≠ 1) :
    L.sample i w k = 1 := by
  have away : k ≠ home R.m := by intro eq; subst k; exact on (L.at_home i _ a b)
  exact L.alone i away diff on

noncomputable def P (k : Grid R.m) := L.impulse k * L.impulse ((vertical _).run k)
noncomputable def Q (k : Grid R.m) := L.impulse k * L.impulse ((horizontal _).run k)

theorem self_inverse {g : G} (sq : g*g = 1) : inv g = g :=
  cancel_right ((linv g).trans sq.symm)

theorem differences (pivot : I) (k : Grid R.m) :
    inv (L.P k) * L.P ((horizontal _).run k) =
    inv (L.Q k) * L.Q ((vertical _).run k) := by
  let z := L.impulse ((vertical _).run ((horizontal _).run k))
  change inv (L.sample pivot start k * L.sample pivot up k) *
      (L.sample pivot across k * z) =
    inv (L.sample pivot start k * L.sample pivot across k) *
      (L.sample pivot up k * z)
  have sq (v : View) : inv (L.sample pivot v k) = L.sample pivot v k :=
    self_inverse (L.involution _)
  have one : inv (1 : G) = 1 := self_inverse (left 1)
  by_cases a : L.sample pivot up k = 1
  · by_cases b : L.sample pivot across k = 1
    · rw [a,b]
    have zero := L.initial pivot (w := start) (by decide) (by decide) (by decide) b
    rw [zero,a,left,left,left,one,left,sq]
  have zero := L.initial pivot (w := start) (by decide) (by decide) (by decide) a
  have b := L.initial pivot (w := across) (by decide) (by decide) (by decide) a
  rw [zero,b,left,left,left,one,left,sq]

noncomputable def tape (pivot : I) : Tape (Grid R.m) G where
  H := horizontal _
  V := vertical _
  commute := Torus.commute _
  lamp k := inv (L.P k) * L.P ((horizontal _).run k)
  P := L.P
  Q := L.Q
  horizontal _ := rfl
  vertical := L.differences pivot

/-- The four factors in Tape.result, before substitution of the labels.
    A shared start sample occurs twice. -/
def product (F : View → G) :=
  inv (F start * F up) * (F east * F eastUp) *
    inv (F north * F northAcross) * (F start * F across)

theorem single (F : View → G) (sq : ∀ v, F v * F v = 1)
    (only : ∀ v w, v ≠ w → F v ≠ 1 → F w = 1) :
    product F * product F = 1 := by
  have one : inv (1 : G) = 1 := self_inverse (left 1)
  by_cases hot : ∃ v, F v ≠ 1
  · obtain ⟨v,on⟩ := hot
    have eq : F = fun w => if w = v then F v else 1 := by
      funext w
      by_cases same : w = v
      · simp [same]
      rw [if_neg same]
      exact only v w (Ne.symm same) on
    have rev := self_inverse (sq v)
    rw [eq]
    cases v <;> simp [product,one,left,right,rev,sq]
  have all (v : View) : F v = 1 := Classical.byContradiction (fun ne => hot ⟨v,ne⟩)
  simp only [product,all,one,left]

theorem value_eq (pivot i : I) (k : Grid R.m) :
    (L.tape pivot).result (R.time i) k = product (fun v => L.sample i v k) := rfl

theorem quiet (pivot i : I) (k : Grid R.m) (away : k ≠ home R.m) :
    let r := (L.tape pivot).result (R.time i) k
    r * r = 1 := by
  dsimp only
  rw [L.value_eq]
  exact single _ (fun _ => L.involution _) (fun _ _ => L.alone i away)

theorem chosen (pivot i : I) :
    (L.tape pivot).result (R.time i) (home R.m) = L.value (R.index i,false) * L.value (R.index i,true) := by
  have one : inv (1 : G) = 1 := self_inverse (left 1)
  rw [L.value_eq]
  have idle (v : View) (a : v ≠ eastUp) (b : v ≠ north) := L.at_home i v a b
  simp only [product,idle start (by decide) (by decide),idle up (by decide) (by decide),
    idle across (by decide) (by decide),idle east (by decide) (by decide),
    idle northAcross (by decide) (by decide),(L.selected i).1,(L.selected i).2,
    left,right,one,self_inverse (L.twice (R.index i,true))]

end Labels

variable {A : Type}

/-- A single horizontal and diagonal instruction, each shared by
    the whole table. Each site holds two interleaved copies of A. -/
abbrev Control (n : Nat) (A : Type) := Motion (Grid n × (A × Bool))

def query (X Y : G) (t : Nat) : G :=
  power (power X t * power Y t * inv (power (X*Y) t)) 2

noncomputable def labels (p : Fin n → Motion A) : Labels R (Motion (A × Bool)) where
  value u := if u.2 then (Orbit.reflection (p u.1)).b else (Orbit.reflection (p u.1)).a
  twice := by
    rintro ⟨i,b⟩
    cases b
    · exact (Orbit.reflection (p i)).involutions.1
    exact (Orbit.reflection (p i)).involutions.2

theorem compile (p : Fin n → Motion A) (pivot i : I) :
    let T := (labels R p).tape pivot
    query (T.X (natural _)) (T.Y (natural _)) (R.time i) = place (home R.m) (p (R.index i)) := by
  let L := labels R p
  have aim : L.value (R.index i,false) * L.value (R.index i,true) * (L.value (R.index i,false) * L.value (R.index i,true)) =
      doubled (p (R.index i)) := (Orbit.reflection (p (R.index i))).realize
  exact isolated (natural _) (L.tape pivot) (R.time i) (home R.m) (doubled (p (R.index i)))
    (by rw [L.chosen,aim]) (L.quiet pivot i)

/-! Consequences for every signed word in the query outputs. -/

def eval (f : I → G) : List (I × Bool) → G
  | [] => 1
  | (i,back)::w => (if back then inv (f i) else f i) * eval f w

theorem place_inv (m : Nat) (p : Motion A) :
    inv (place (home m) p) = place (home m) (inv p) := by
  apply cancel_right (z := place (home m) p)
  rw [linv,place_mul,linv,place_one]

theorem eval_place (m : Nat) (p : I → Motion A) (w : List (I × Bool)) :
    eval (fun i => place (home m) (p i)) w = place (home m) (eval p w) := by
  induction w with
  | nil => exact (place_one _).symm
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [eval,eval,ih]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,place_inv,place_mul]

theorem relations (p : Fin n → Motion A) (pivot : I) (w v : List (I × Bool)) :
    let T := (labels R p).tape pivot
    let out := fun i => query (T.X (natural _)) (T.Y (natural _)) (R.time i)
    eval out w = eval out v ↔
      eval (fun i => p (R.index i)) w = eval (fun i => p (R.index i)) v := by
  have each (i : I) :
      query (((labels R p).tape pivot).X (natural _))
        (((labels R p).tape pivot).Y (natural _)) (R.time i) =
      place (home R.m) (p (R.index i)) := compile R p pivot i
  dsimp only
  simp only [each,eval_place,place_eq]

/-- Finite table, with queries at lengths 3i+5 and side 6n+5. -/
def shortTime (i : Fin n) := 3*i.val+5

theorem allowed (i : Fin n) : Allowed n (shortTime i) := by
  unfold Allowed shortTime
  omega

theorem short_eq (i j : Fin n) :
    (shortTime i : Int) = shortTime j ↔ (i.val : Int) = j.val := by
  unfold shortTime
  omega

def compact (n : Nat) : Schedule n (Fin n) where
  m := 6*n+4
  address := shortTime
  time := shortTime
  index := id
  origin := by
    intro i s p
    have bound : Box n (0,0) := by simp only [Box]; omega
    have eq := box_injective (m := (6*n+4+1 : Nat)) (by omega)
      (site_bounds (allowed i) (allowed s) p) bound
    rw [origin (allowed i) (allowed s)] at eq
    simpa only [wrap,Int.zero_emod,Home,short_eq] using eq
  collision := by
    intro i s u p q hit
    have eq := (box_injective (m := (6*n+4+1 : Nat)) (by omega)
      (site_bounds (allowed i) (allowed s) p) (site_bounds (allowed i) (allowed u) q)).mp hit
    have result := (integer_collision (allowed i) (allowed s) (allowed u) p q).mp eq
    simpa only [Same,Home,short_eq] using result

theorem simultaneous (p : Fin n → Motion A) :
    ∃ X Y : Control (6*n+4) A, ∀ i, query X Y (3*i.val+5) = place (home (6*n+4)) (p i) := by
  by_cases pos : 0 < n
  · exact ⟨_,_,fun i => compile (compact n) p ⟨0,pos⟩ i⟩
  exact ⟨1,1,fun i => (pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim⟩

/-- Cyclic table, with queries at lengths 6i+3 for all natural i.
    The center set still has only two entries for each table position. -/
def longTime (i : Nat) := 6*i+3

theorem mark_eq (i : Nat) : (longTime i : Int) = TapePeriod.mark i := by
  unfold longTime TapePeriod.mark
  omega

def periodic (pos : 0 < n) : Schedule n Nat where
  m := 6*n-1
  address s := longTime s.val
  time := longTime
  index i := ⟨i%n,Nat.mod_lt _ pos⟩
  origin := by
    intro i s p
    have eq := TapePeriod.finite_origin (n := n) (s := s.val) i p (by omega)
    simp only [mark_eq,Int.ofNat_emod,show ((6*n-1+1 : Nat) : Int) = 6*n by omega]
    exact eq
  collision := by
    intro i s u p q
    have eq := TapePeriod.finite_collision (n := n) (s := s.val) (u := u.val) i p q
      (by omega) (by omega)
    simp only [mark_eq,Int.ofNat_emod,show ((6*n-1+1 : Nat) : Int) = 6*n by omega]
    exact eq.mp

theorem cyclic (pos : 0 < n) (p : Fin n → Motion A) :
    ∃ X Y : Control (6*n-1) A, ∀ i : Nat,
      query X Y (6*i+3) = place (home (6*n-1)) (p ⟨i%n,Nat.mod_lt _ pos⟩) :=
  ⟨_,_,compile (periodic pos) p 0⟩

end TapeReadout
