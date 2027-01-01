import Init

/-!
Splicing in systems with fixed unary and binary constraints.
The coordinate and value sets may be infinite. No topology, continuation
or geometric realization of the predicates is assumed.
-/
namespace ScalarBox
open Classical

structure Rules (I V : Type) where
  unary : I → V → Prop
  pair : I → I → V → V → Prop

variable {I V α β : Type}

def Legal (R : Rules I V) (s : I → V) : Prop :=
  (∀ i, R.unary i (s i)) ∧ ∀ i j, R.pair i j (s i) (s j)

/-- S is the set of active coordinates. Other positions are constant
    within a family and may change between families. -/
def Frozen (S : I → Prop) (A : α → I → V) : Prop :=
  ∀ i, ¬ S i → ∀ a b, A a i = A b i

def Attained (A : α → I → V) (i : I) (v : V) := ∃ a, A a i = v

def InBox (S : I → Prop) (A : α → I → V) (v : I → V) : Prop :=
  ∀ i, S i → Attained A i (v i)

def Internal (R : Rules I V) (S : I → Prop) (v : I → V) : Prop :=
  ∀ i j, S i → S j → R.pair i j (v i) (v j)

noncomputable def splice (S : I → Prop) (v c : I → V) : I → V := by
  exact fun i => if S i then v i else c i

variable {R : Rules I V} {S : I → Prop} {A : α → I → V}
  {B : β → I → V} {v c : I → V} {x y d : I}

theorem active {i : I} (h : S i) : splice S v c i = v i := by
  simp [splice,h]

theorem fixed {i : I} (h : ¬ S i) : splice S v c i = c i := by
  simp [splice,h]

/-- Every mixed pair can use its own witness from the first family.
    Only active-active constraints remain to be tested inside the box. -/
theorem replace_iff (legal : ∀ a, Legal R (A a)) (frozen : Frozen S A)
    (a : α) (box : InBox S A v) :
    Legal R (splice S v (A a)) ↔ Internal R S v := by
  constructor
  · intro h i j hi hj
    simpa only [active hi,active hj] using h.2 i j
  · intro inside
    constructor
    · intro i
      by_cases hi : S i
      · obtain ⟨b,hb⟩ := box i hi
        rw [active hi,← hb]
        exact (legal b).1 i
      · rw [fixed hi]
        exact (legal a).1 i
    · intro i j
      by_cases hi : S i <;> by_cases hj : S j
      · rw [active hi,active hj]
        exact inside i j hi hj
      · obtain ⟨b,hb⟩ := box i hi
        rw [active hi,fixed hj,← hb,frozen j hj a b]
        exact (legal b).2 i j
      · obtain ⟨b,hb⟩ := box j hj
        rw [fixed hi,active hj,← hb,frozen i hi a b]
        exact (legal b).2 i j
      · rw [fixed hi,fixed hj]
        exact (legal a).2 i j

theorem transfer (legal : ∀ a, Legal R (A a)) (frozen : Frozen S A)
    (a : α) (hv : Legal R v) (box : InBox S A v) :
    Legal R (splice S v (A a)) :=
  (replace_iff legal frozen a box).mpr (fun i j _ _ => hv.2 i j)

/-- Output pairs available with the given inactive coordinates. The
    indexing family need not enumerate all the legal completions. -/
def Output (R : Rules I V) (S : I → Prop) (c : I → V) (x y : I) (r w : V) : Prop :=
  ∃ z, Legal R z ∧ (∀ i, ¬ S i → z i = c i) ∧ z x = r ∧ z y = w

theorem common_output (la : ∀ a, Legal R (A a)) (fa : Frozen S A)
    (lb : ∀ b, Legal R (B b)) (fb : Frozen S B)
    (a : α) (b b₀ : β) (box : InBox S A (B b)) (hx : S x) (hy : S y) :
    Output R S (A a) x y (B b x) (B b y) ∧
    Output R S (B b₀) x y (B b x) (B b y) :=
  ⟨⟨_,transfer la fa a (lb b) box,fun _ h => fixed h,active hx,active hy⟩,
   ⟨B b,lb b,fun i h => fb i h b b₀,rfl,rfl⟩⟩

theorem escape (legal : ∀ a, Legal R (A a)) (frozen : Frozen S A)
    (a : α) (hv : Legal R v) (hx : S x) (hy : S y)
    (miss : ¬ Output R S (A a) x y (v x) (v y)) :
    ∃ i, S i ∧ ¬ Attained A i (v i) := by
  apply Classical.byContradiction
  intro no
  have box : InBox S A v := fun i hi =>
    Classical.byContradiction (fun h => no ⟨i,hi,h⟩)
  exact miss ⟨_,transfer legal frozen a hv box,fun _ h => fixed h,active hx,active hy⟩

def Varies (A : α → I → V) (i : I) := ∃ a b, A a i ≠ A b i

def At (R : Rules I V) (d x y : I) (k r w : V) : Prop :=
  ∃ z, Legal R z ∧ z d = k ∧ z x = r ∧ z y = w

/-- A transferred pair ruled out at dial reading k forces an auxiliary
    coordinate that both moves in A and sees a value outside its A-range
    in v. The witnesses for the two output marginals can be different. -/
theorem moving_aux {k : V} (legal : ∀ a, Legal R (A a))
    (dial : ∀ a, A a d = k) (dx : d ≠ x) (dy : d ≠ y)
    (hv : Legal R v) (ax : Attained A x (v x)) (ay : Attained A y (v y))
    (miss : ¬ At R d x y k (v x) (v y)) :
    ∃ i, i ≠ d ∧ i ≠ x ∧ i ≠ y ∧ Varies A i ∧ ¬ Attained A i (v i) := by
  let T := fun i => i = x ∨ i = y ∨ Varies A i
  have off : ¬ T d := by
    rintro (e|e|⟨a,b,h⟩)
    · exact dx e
    · exact dy e
    · exact h ((dial a).trans (dial b).symm)
  have frozen : Frozen T A := by
    intro i h a b
    exact Classical.byContradiction (fun neq => h (Or.inr (Or.inr ⟨a,b,neq⟩)))
  obtain ⟨a,ha⟩ := ax
  have no : ¬ Output R T (A a) x y (v x) (v y) := by
    rintro ⟨z,lz,fixd,zx,zy⟩
    exact miss ⟨z,lz,(fixd d off).trans (dial a),zx,zy⟩
  obtain ⟨i,hi,bad⟩ := escape legal frozen a hv (Or.inl rfl) (Or.inr (Or.inl rfl)) no
  have ix : i ≠ x := by rintro rfl; exact bad ⟨a,ha⟩
  have iy : i ≠ y := by rintro rfl; exact bad ay
  have id' : i ≠ d := by rintro rfl; exact off hi
  exact ⟨i,id',ix,iy,(hi.resolve_left ix).resolve_left iy,bad⟩

/-! Two parallel lines. The lower bound uses just three required poses
and one forbidden pose. In the continuous example, take u = 0 and
w = 1/4, with outputs (x,x) or (x,x+1/4) for x in [0,1/2]. -/

theorem four_needed {k l u w : V} (uw : u ≠ w)
    (p : At R d x y k u u) (q : At R d x y k w w)
    (r : At R d x y l u w) (bad : ¬ At R d x y k u w) :
    d ≠ x ∧ d ≠ y ∧ x ≠ y ∧ ∃ i, i ≠ d ∧ i ≠ x ∧ i ≠ y := by
  obtain ⟨a,la,ad,ax,ay⟩ := p
  obtain ⟨b,lb,bd,bx,by'⟩ := q
  obtain ⟨z,lz,_,zx,zy⟩ := r
  have dx : d ≠ x := by
    rintro rfl
    exact uw (ax.symm.trans (ad.trans (bd.symm.trans bx)))
  have dy : d ≠ y := by
    rintro rfl
    exact uw (ay.symm.trans (ad.trans (bd.symm.trans by')))
  have xy : x ≠ y := by
    rintro rfl
    exact uw (zx.symm.trans zy)
  let A : Bool → I → V := fun f => if f then b else a
  have legal : ∀ f, Legal R (A f) := by
    intro f
    cases f
    · exact la
    · exact lb
  have dial : ∀ f, A f d = k := by
    intro f
    cases f
    · exact ad
    · exact bd
  have miss : ¬ At R d x y k (z x) (z y) := by rw [zx,zy]; exact bad
  obtain ⟨i,id',ix,iy,_⟩ := moving_aux legal dial dx dy lz
    ⟨false,ax.trans zx.symm⟩ ⟨true,by'.trans zy.symm⟩ miss
  exact ⟨dx,dy,xy,i,id',ix,iy⟩

def Lines (P : V → Prop) (f : V → V) (k l t r w : V) : Prop :=
  P r ∧ ((t = k ∧ w = r) ∨ (t = l ∧ w = f r))

theorem parallel_lower {P : V → Prop} {f : V → V} {k l u : V}
    (kl : k ≠ l) (pu : P u) (pf : P (f u)) (neq : u ≠ f u)
    (exactTable : ∀ t r w, At R d x y t r w ↔ Lines P f k l t r w) :
    d ≠ x ∧ d ≠ y ∧ x ≠ y ∧ ∃ i, i ≠ d ∧ i ≠ x ∧ i ≠ y := by
  apply four_needed (d := d) (x := x) (y := y) (R := R) (k := k) (l := l) neq
  · exact (exactTable _ _ _).mpr ⟨pu,Or.inl ⟨rfl,rfl⟩⟩
  · exact (exactTable _ _ _).mpr ⟨pf,Or.inl ⟨rfl,rfl⟩⟩
  · exact (exactTable _ _ _).mpr ⟨pu,Or.inr ⟨rfl,rfl⟩⟩
  · intro h
    rcases ((exactTable _ _ _).mp h).2 with e|e
    · exact neq e.2.symm
    · exact kl e.1

/-- Four coordinates with one auxiliary tag. The three binary predicates
    require that this same tag encode each of the visible values. -/
inductive Axis | dial | left | right | tag

def controlled (T : V → V → V → Prop) (code : V → V → V → V) : Rules Axis V where
  unary _ _ := True
  pair i j h b :=
    match i, j with
    | .tag, .dial => ∃ r w, T b r w ∧ code b r w = h
    | .tag, .left => ∃ t w, T t b w ∧ code t b w = h
    | .tag, .right => ∃ t r, T t r b ∧ code t r b = h
    | _, _ => True

def Encodes (T : V → V → V → Prop) (code : V → V → V → V) : Prop :=
  ∀ t r w t' r' w', T t r w → T t' r' w' →
    code t r w = code t' r' w' → t = t' ∧ r = r' ∧ w = w'

def pose (t r w h : V) : Axis → V
  | .dial => t
  | .left => r
  | .right => w
  | .tag => h

theorem tagged_legal {T : V → V → V → Prop} {code : V → V → V → V}
    (inj : Encodes T code) (s : Axis → V) :
    Legal (controlled T code) s ↔
      T (s .dial) (s .left) (s .right) ∧
      code (s .dial) (s .left) (s .right) = s .tag := by
  constructor
  · intro h
    obtain ⟨r,w,a,ha⟩ := h.2 .tag .dial
    obtain ⟨t₁,w₁,b,hb⟩ := h.2 .tag .left
    obtain ⟨t₂,r₂,c,hc⟩ := h.2 .tag .right
    have hr := (inj _ _ _ _ _ _ a b (ha.trans hb.symm)).2.1
    have hw := (inj _ _ _ _ _ _ a c (ha.trans hc.symm)).2.2
    exact ⟨by rw [← hr,← hw]; exact a,by rw [← hr,← hw]; exact ha⟩
  · rintro ⟨h,e⟩
    refine ⟨fun _ => True.intro,?_⟩
    intro i j
    cases i <;> cases j <;> first | exact True.intro | exact ⟨_,_,h,e⟩

theorem tagged_exact {T : V → V → V → Prop} {code : V → V → V → V}
    (inj : Encodes T code) (t r w : V) :
    At (controlled T code) .dial .left .right t r w ↔ T t r w := by
  constructor
  · rintro ⟨s,h,rfl,rfl,rfl⟩
    exact ((tagged_legal inj s).mp h).1
  · intro h
    exact ⟨pose t r w (code t r w),(tagged_legal inj _).mpr ⟨h,rfl⟩,rfl,rfl,rfl⟩

/-- For two lines only the dial value and first output need encoding.
    For k = 0, l = 1 and 0 ≤ r ≤ 1/2, one example is 3*t/4 + r/2.
    The scalar separation and the physical pair tests are external. -/
theorem parallel_upper {P : V → Prop} {f : V → V} {k l : V}
    (kl : k ≠ l) (code : V → V → V)
    (sep : ∀ t r a b, (t = k ∨ t = l) → P r → (a = k ∨ a = l) → P b →
      code t r = code a b → t = a ∧ r = b) :
    ∃ R : Rules Axis V, ∀ t r w, At R .dial .left .right t r w ↔ Lines P f k l t r w := by
  let g := fun t r (_ : V) => code t r
  have inj : Encodes (Lines P f k l) g := by
    intro t r w a b c h₁ h₂ he
    have settings {t r w : V} (h : Lines P f k l t r w) : t = k ∨ t = l :=
      h.2.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1)
    obtain ⟨rfl,rfl⟩ := sep _ _ _ _ (settings h₁) h₁.1 (settings h₂) h₂.1 he
    refine ⟨rfl,rfl,?_⟩
    rcases h₁.2 with h|h <;> rcases h₂.2 with e|e
    · exact h.2.trans e.2.symm
    · exact False.elim (kl (h.1.symm.trans e.1))
    · exact False.elim (kl (e.1.symm.trans h.1))
    · exact h.2.trans e.2.symm
  exact ⟨_,tagged_exact inj⟩

/-! Countable labels for disjoint output fibers. A label specifies the
active coordinates and a set of values on each. The label of a family
must contain the active part of one marked pose, and every permitted
value must occur somewhere in that family on the specified coordinate.
The existence of such labels for scalar trajectories is external. -/

structure Label (I V : Type) where
  mask : I → Prop
  region : I → V → Prop

def Covers (C : Label I V) (A : α → I → V) (a : α) (x y : I) : Prop :=
  Frozen C.mask A ∧ C.mask x ∧ C.mask y ∧
  (∀ i, C.mask i → C.region i (A a i)) ∧
  (∀ i, C.mask i → ∀ z, C.region i z → Attained A i z)

theorem shared_label {C : Label I V} {a : α} {b : β}
    (la : ∀ r, Legal R (A r)) (ca : Covers C A a x y)
    (lb : ∀ r, Legal R (B r)) (cb : Covers C B b x y) :
    Output R C.mask (A a) x y (B b x) (B b y) ∧
    Output R C.mask (B b) x y (B b x) (B b y) := by
  have incl : InBox C.mask A (B b) :=
    fun i h => ca.2.2.2.2 i h _ (cb.2.2.2.1 i h)
  exact common_output la ca.1 lb cb.1 a b b incl ca.2.1 ca.2.2.1

theorem labels_injective {J K : Type} (catalog : K → Label I V) (code : J → K)
    (F : J → α → I → V) (pick : J → α)
    (legal : ∀ j a, Legal R (F j a))
    (cover : ∀ j, Covers (catalog (code j)) (F j) (pick j) x y)
    (separate : ∀ i j r w,
      Output R (catalog (code i)).mask (F i (pick i)) x y r w →
      Output R (catalog (code j)).mask (F j (pick j)) x y r w → i = j)
    (i j : J) (e : code i = code j) : i = j := by
  have cj := cover j
  rw [← e] at cj
  obtain ⟨out₁,out₂⟩ := shared_label (legal i) (cover i) (legal j) cj
  rw [e] at out₂
  exact separate i j _ _ out₁ out₂

theorem diagonal (code : (Nat → Bool) → Nat)
    (inj : ∀ i j, code i = code j → i = j) : False := by
  let f := fun n => decide (¬ ∃ g, code g = n ∧ g n = true)
  have d : f (code f) = true ↔ ¬ ∃ g, code g = code f ∧ g (code f) = true := by
    simp [f]
  have no : f (code f) ≠ true := fun h => d.mp h ⟨f,rfl,h⟩
  apply no
  apply d.mpr
  rintro ⟨g,e,h⟩
  rw [inj g f e] at h
  exact no h

theorem no_countable_labels (catalog : Nat → Label I V) (code : (Nat → Bool) → Nat)
    (F : (Nat → Bool) → α → I → V) (pick : (Nat → Bool) → α)
    (legal : ∀ j a, Legal R (F j a))
    (cover : ∀ j, Covers (catalog (code j)) (F j) (pick j) x y)
    (separate : ∀ i j r w,
      Output R (catalog (code i)).mask (F i (pick i)) x y r w →
      Output R (catalog (code j)).mask (F j (pick j)) x y r w → i = j) : False :=
  diagonal code (labels_injective catalog code F pick legal cover separate)

def pack (x y : Nat) := (x+y)*(x+y)+x

theorem pack_strict {x y a b : Nat} (h : x+y < a+b) : pack x y < pack a b := by
  unfold pack
  have le := Nat.mul_le_mul h h
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at le ⊢
  omega

theorem pack_injective {x y a b : Nat} (h : pack x y = pack a b) : x = a ∧ y = b := by
  have sum : x+y = a+b := by
    have p : ¬ x+y < a+b := fun e => Nat.ne_of_lt (pack_strict e) h
    have q : ¬ a+b < x+y := fun e => Nat.ne_of_lt (pack_strict e) h.symm
    omega
  unfold pack at h
  rw [sum] at h
  omega

def packVec : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => pack (f 0) (packVec n (fun i => f i.succ))

theorem vec_injective (n : Nat) (f g : Fin n → Nat)
    (e : packVec n f = packVec n g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [packVec,packVec] at e
    obtain ⟨h,t⟩ := pack_injective e
    have eq := ih _ _ t
    exact funext (Fin.cases h (fun i => congrFun eq i))

/-- One countable choice per slider suffices. An inactive dial is
    enough to turn disjoint dial fibers into disjoint frozen outputs. -/
theorem no_scalar_table {n : Nat} {R : Rules (Fin n) V} {d x y : Fin n}
    (catalog : (Fin n → Nat) → Label (Fin n) V)
    (code : (Nat → Bool) → Fin n → Nat)
    (F : (Nat → Bool) → α → Fin n → V) (pick : (Nat → Bool) → α)
    (legal : ∀ j a, Legal R (F j a))
    (cover : ∀ j, Covers (catalog (code j)) (F j) (pick j) x y)
    (off : ∀ j, ¬ (catalog (code j)).mask d)
    (separate : ∀ i j r w,
      At R d x y (F i (pick i) d) r w →
      At R d x y (F j (pick j) d) r w → i = j) : False := by
  have lift (i : Nat → Bool) (r w : V)
      (out : Output R (catalog (code i)).mask (F i (pick i)) x y r w) :
      At R d x y (F i (pick i) d) r w := by
    obtain ⟨s,hs,agree,hx,hy⟩ := out
    exact ⟨s,hs,agree _ (off i),hx,hy⟩
  apply diagonal (fun i => packVec n (code i))
  intro i j h
  exact labels_injective catalog code F pick legal cover
    (fun a b r w p q => separate a b r w (lift a r w p) (lift b r w q))
    i j (vec_injective n _ _ h)

/-- In particular it suffices to find, at one pose of each family,
    a basic neighborhood in each active coordinate's own range. -/
theorem local_obstruction {n : Nat} {R : Rules (Fin n) V} {d x y : Fin n}
    (base : Fin n → Nat → V → Prop) (F : (Nat → Bool) → α → Fin n → V)
    (pick : (Nat → Bool) → α) (S : (Nat → Bool) → Fin n → Prop)
    (legal : ∀ j a, Legal R (F j a)) (frozen : ∀ j, Frozen (S j) (F j))
    (activeXY : ∀ j, S j x ∧ S j y) (off : ∀ j, ¬ S j d)
    (near : ∀ j i, S j i → ∃ k, base i k (F j (pick j) i) ∧
      ∀ z, base i k z → Attained (F j) i z)
    (separate : ∀ i j r w,
      At R d x y (F i (pick i) d) r w →
      At R d x y (F j (pick j) d) r w → i = j) : False := by
  have keys (j : Nat → Bool) (i : Fin n) :
      ∃ k : Nat, (k ≠ 0 ↔ S j i) ∧
        (S j i → base i (k-1) (F j (pick j) i) ∧
        ∀ z, base i (k-1) z → Attained (F j) i z) := by
    by_cases h : S j i
    · obtain ⟨k,hk⟩ := near j i h
      exact ⟨k+1,by simp [h],fun _ => hk⟩
    · exact ⟨0,by simp [h],fun e => False.elim (h e)⟩
  let code := fun j i => Classical.choose (keys j i)
  let cat := fun k : Fin n → Nat =>
    Label.mk (fun i => k i ≠ 0) (fun i => base i (k i - 1))
  have mask (j : Nat → Bool) (i : Fin n) :
      (cat (code j)).mask i ↔ S j i := (Classical.choose_spec (keys j i)).1
  apply no_scalar_table cat code F pick legal _ _ separate
  · intro j
    refine ⟨?_,(mask j x).mpr (activeXY j).1,(mask j y).mpr (activeXY j).2,?_,?_⟩
    · exact fun i h => frozen j i (fun e => h ((mask j i).mpr e))
    · exact fun i h => ((Classical.choose_spec (keys j i)).2 ((mask j i).mp h)).1
    · exact fun i h => ((Classical.choose_spec (keys j i)).2 ((mask j i).mp h)).2
  · exact fun j h => off j ((mask j d).mp h)

end ScalarBox
