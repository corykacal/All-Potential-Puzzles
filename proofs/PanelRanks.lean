/-!
Prepend proofs/UniversalPanel.lean and check with Lean 4.12.

A monotone placement sends requests to settings and may identify requests.
Realizations use injective homomorphisms on the requested arrows only.
The ambient diagram may have extra arrows. The algebra below needs no
finiteness. We use the poset assumption on requests for the explicit
one-coordinate choice. Each group is assumed to admit a supplied embedding
in the same ambient group U. No embeddings between the copies are assumed.
-/

namespace PanelRanks

open UniversalPanel

variable {P Q : Type} {S : Shape P} {T : Shape Q} {G H K U : Group}

def compose (f : Hom G H) (g : Hom H K) : Hom G K where
  send := fun x => g.send (f.send x)
  unit := by simp only [f.unit,g.unit]
  mul := by intro x y; simp only [f.mul,g.mul]

def trivial (G H : Group) : Hom G H where
  send := fun _ => H.e
  unit := rfl
  mul := fun _ _ => (H.left _).symm

def same (G : Group) : Hom G G where
  send := id
  unit := rfl
  mul := fun _ _ => rfl

structure Placement (S : Shape P) (T : Shape Q) where
  rank : P → Q
  mono : ∀ {x y}, S.le x y → T.le (rank x) (rank y)

def Safe (R : Placement S T) :=
  ∀ {z x y}, S.le z x → S.le z y → T.le (R.rank x) (R.rank y) → S.le x y

def Poset (S : Shape P) := ∀ {x y}, S.le x y → S.le y x → x = y

structure Realization (R : Placement S T) (D : Diagram S) (E : Diagram T) where
  inc : ∀ x, Hom (D.obj x) (E.obj (R.rank x))
  mono : ∀ x, Faithful (inc x)
  square : ∀ {x y} (xy : S.le x y) a,
    (E.map (R.mono xy)).send ((inc x).send a) = (inc y).send ((D.map xy).send a)

variable {R : Placement S T} {D : Diagram S} {E : Diagram T} {x y z : P} {t : Q}

/-- A loss of information at one setting forces the same loss at
    every higher setting reached from the common source. -/
theorem kernel_monotone (J : Realization R D E) (zx : S.le z x) (zy : S.le z y)
    (xy : T.le (R.rank x) (R.rank y)) (a : (D.obj z).carrier)
    (killed : (D.map zx).send a = (D.obj x).e) :
    (D.map zy).send a = (D.obj y).e := by
  apply J.mono y
  rw [← J.square zy,(J.inc y).unit]
  calc
    _ = (E.map xy).send ((E.map (R.mono zx)).send ((J.inc z).send a)) :=
      (E.comp _ _ _).symm
    _ = _ := by rw [J.square zx,killed,(J.inc x).unit,Hom.unit]

/-- One generator is killed exactly on entering the upset of cut.
    The same group can be used at all requests. -/
noncomputable def across (S : Shape P) (cut : P) (G : Group) (p q : P) : Hom G G :=
  @ite (Hom G G) (¬ S.le cut p ∧ S.le cut q) (Classical.propDecidable _)
    (trivial G G) (same G)

theorem across_comp (S : Shape P) (cut : P) (G : Group) (h : S.le x y) (k : S.le y z)
    (a : G.carrier) :
    (across S cut G y z).send ((across S cut G x y).send a) =
      (across S cut G x z).send a := by
  by_cases hx : S.le cut x
  · have hy := S.trans hx h
    simp [across,hx,hy,same]
  · by_cases hy : S.le cut y
    · have hz := S.trans hy k
      simp [across,hx,hy,hz,same]
    · by_cases hz : S.le cut z
      · rw [across,if_pos (And.intro hy hz),across,if_neg (fun h => hy h.2),across,
            if_pos (And.intro hx hz)]
        rfl
      · simp [across,hz,hy,same]

noncomputable def witness (S : Shape P) (cut : P) (G : Group) : Diagram S where
  obj := fun _ => G
  map := fun {x y} _ => across S cut G x y
  ident := by
    intro p a
    have impossible : ¬ (¬ S.le cut p ∧ S.le cut p) := fun h => h.1 h.2
    change (across S cut G p p).send a = a
    rw [across,if_neg impossible]
    rfl
  comp := fun h k a => across_comp S cut G h k a

theorem obstruction (G : Group) (nontrivial : ∃ a, a ≠ G.e)
    (zx : S.le z x) (zy : S.le z y) (xy : T.le (R.rank x) (R.rank y))
    (missing : ¬ S.le x y) (J : Realization R (witness S x G) E) : False := by
  obtain ⟨a,ne⟩ := nontrivial
  have xz : ¬ S.le x z := fun h => missing (S.trans h zy)
  have dead : (across S x G z x).send a = G.e := by
    rw [across,if_pos (And.intro xz (S.refl x))]
    rfl
  have live : (across S x G z y).send a = G.e := kernel_monotone J zx zy xy a dead
  rw [across,if_neg (fun h => missing h.2)] at live
  exact ne live

def bit : Group where
  carrier := Bool
  e := false
  mul := xor
  inv := id
  assoc := Bool.xor_assoc
  left := Bool.false_xor
  right := Bool.xor_false
  linv := Bool.xor_self
  rinv := Bool.xor_self

theorem necessary (test : ∀ x, ∃ E : Diagram T, Nonempty (Realization R (witness S x bit) E)) :
    Safe R := by
  intro z x y zx zy xy
  obtain ⟨_,⟨J⟩⟩ := test x
  apply Classical.byContradiction
  exact fun missing => obstruction bit ⟨true,by change true ≠ false; decide⟩ zx zy xy missing J

/-! At most one member of a tied rank can lie above the same request.
    This gives a direct embedding into the fixed panel without colimits. -/

def Available (R : Placement S T) (x : P) (t : Q) (p : P) :=
  S.le x p ∧ R.rank p = t

theorem unique_choice (ord : Poset S) (ok : Safe R)
    {p q : P} (a : Available R x t p) (b : Available R x t q) : p = q := by
  have eq := a.2.trans b.2.symm
  exact ord (ok a.1 b.1 (by rw [eq]; exact T.refl _))
    (ok b.1 a.1 (by rw [eq]; exact T.refl _))

theorem same_choices (ok : Safe R) (xy : S.le x y) (yt : T.le (R.rank y) t) (p : P) :
    Available R x t p ↔ Available R y t p := by
  constructor
  · rintro ⟨xp,rfl⟩
    exact ⟨ok xy xp yt,rfl⟩
  · rintro ⟨yp,h⟩
    exact ⟨S.trans xy yp,h⟩

noncomputable def slot (R : Placement S T) (C : Copies D U) (x : P) (t : Q) :
    Hom (D.obj x) U :=
  @dite _ (∃ p, Available R x t p) (Classical.propDecidable _)
    (fun h => compose (D.map (Classical.choose_spec h).1) (C.j (Classical.choose h)))
    (fun _ => trivial _ _)

theorem active (ord : Poset S) (ok : Safe R) (C : Copies D U) {p : P}
    (a : Available R x t p) :
    slot R C x t = compose (D.map a.1) (C.j p) := by
  have h : ∃ p, Available R x t p := ⟨p,a⟩
  rw [slot,dif_pos h]
  have eq := unique_choice ord ok (Classical.choose_spec h) a
  exact (by cases eq; rfl)

theorem inactive (C : Copies D U) (h : ¬ ∃ p, Available R x t p) :
    slot R C x t = trivial _ _ := by
  rw [slot,dif_neg h]

theorem slot_square (ord : Poset S) (ok : Safe R) (C : Copies D U)
    (xy : S.le x y) (yt : T.le (R.rank y) t) (a : (D.obj x).carrier) :
    (slot R C x t).send a = (slot R C y t).send ((D.map xy).send a) := by
  by_cases e : ∃ p, Available R x t p
  · obtain ⟨p,h⟩ := e
    have h' := (same_choices ok xy yt p).mp h
    rw [active ord ok C h,active ord ok C h']
    exact congrArg (C.j p).send (D.comp xy h'.1 a).symm
  · have none : ¬ ∃ p, Available R y t p := by
      rintro ⟨p,h⟩
      exact e ⟨p,(same_choices ok xy yt p).mpr h⟩
    rw [inactive C e,inactive C none]
    rfl

noncomputable def packed (R : Placement S T) (C : Copies D U) (x : P) :
    Hom (D.obj x) ((panel T U).obj (R.rank x)) where
  send := fun a i => (slot R C x i.val).send a
  unit := funext (fun i => (slot R C x i.val).unit)
  mul := fun _ _ => funext (fun i => (slot R C x i.val).mul _ _)

theorem own_coordinate (ord : Poset S) (ok : Safe R) (C : Copies D U) (x : P)
    (a : (D.obj x).carrier) :
    (packed R C x).send a ⟨R.rank x,T.refl _⟩ = (C.j x).send a := by
  have own : Available R x (R.rank x) x := ⟨S.refl _,rfl⟩
  change (slot R C x (R.rank x)).send a = _
  rw [active ord ok C own]
  exact congrArg (C.j x).send (D.ident x a)

noncomputable def realize (ord : Poset S) (ok : Safe R) (C : Copies D U) :
    Realization R D (panel T U) where
  inc := packed R C
  mono := by
    intro x a b eq
    apply C.mono x
    rw [← own_coordinate ord ok C x a,← own_coordinate ord ok C x b,eq]
  square := by
    intro x y h a
    funext i
    exact slot_square ord ok C h i.property a

theorem universal_iff (ord : Poset S) (U : Group) (nontrivial : ∃ a, a ≠ U.e) :
    (∀ D : Diagram S, Copies D U → Nonempty (Realization R D (panel T U))) ↔ Safe R := by
  constructor
  · intro every z x y zx zy xy
    have copies : Copies (witness S x U) U :=
      ⟨fun _ => same U,fun _ _ _ h => h⟩
    obtain ⟨J⟩ := every _ copies
    apply Classical.byContradiction
    exact fun missing => obstruction U nontrivial zx zy xy missing J
  · exact fun ok _ C => ⟨realize ord ok C⟩

/-! A separate route through the colimits in the paper. Below a setting
    t include every request whose rank is at most t. -/

structure Cone (R : Placement S T) (D : Diagram S) (t : Q) (G : Group) where
  leg : ∀ x, T.le (R.rank x) t → Hom (D.obj x) G
  agree : ∀ {x y} (xy : S.le x y) (yt : T.le (R.rank y) t) a,
    (leg y yt).send ((D.map xy).send a) =
      (leg x (T.trans (R.mono xy) yt)).send a

noncomputable def down (D : Diagram S) (x p : P) : Hom (D.obj x) (D.obj p) :=
  @dite _ (S.le x p) (Classical.propDecidable _) (fun h => D.map h)
    (fun _ => trivial _ _)

noncomputable def down_cone (ok : Safe R) (D : Diagram S) (p : P) :
    Cone R D (R.rank p) (D.obj p) where
  leg := fun x _ => down D x p
  agree := by
    intro x y xy yp a
    change (down D y p).send ((D.map xy).send a) = (down D x p).send a
    by_cases h : S.le x p
    · have k := ok xy h yp
      rw [down,dif_pos k,down,dif_pos h]
      exact D.comp _ _ _
    · have k : ¬ S.le y p := fun e => h (S.trans xy e)
      rw [down,dif_neg k,down,dif_neg h]
      rfl

/-- We assume each colimit's object, legs and universal property.
    We will construct its transitions and check their laws. -/
structure Colimit (R : Placement S T) (D : Diagram S) (t : Q) where
  obj : Group
  cone : Cone R D t obj
  lift : ∀ {G}, Cone R D t G → Hom obj G
  factor : ∀ {G} (V : Cone R D t G) x h a,
    (lift V).send ((cone.leg x h).send a) = (V.leg x h).send a
  separate : ∀ {G} (f g : Hom obj G),
    (∀ x h a, f.send ((cone.leg x h).send a) = g.send ((cone.leg x h).send a)) →
    ∀ b, f.send b = g.send b

variable (L : ∀ t, Colimit R D t)

def canonical (p : P) := (L (R.rank p)).cone.leg p (T.refl _)

theorem retraction (ok : Safe R) (p : P) :
    ∃ f : Hom (L (R.rank p)).obj (D.obj p), ∀ a, f.send ((canonical L p).send a) = a := by
  refine ⟨(L (R.rank p)).lift (down_cone ok D p),?_⟩
  intro a
  rw [canonical,Colimit.factor]
  change (down D p p).send a = a
  rw [down,dif_pos (S.refl _),D.ident]

theorem canonical_injective (ok : Safe R) (p : P) : Faithful (canonical L p) := by
  obtain ⟨f,h⟩ := retraction L ok p
  intro a b e
  exact (h a).symm.trans ((congrArg f.send e).trans (h b))

def realized_cone (J : Realization R D E) (t : Q) : Cone R D t (E.obj t) where
  leg := fun x h => compose (J.inc x) (E.map h)
  agree := by
    intro x y xy yt a
    change (E.map yt).send ((J.inc y).send ((D.map xy).send a)) = _
    rw [← J.square xy,E.comp]
    rfl

theorem canonical_necessary (J : Realization R D E) (p : P) :
    Faithful (canonical L p) := by
  let f := (L (R.rank p)).lift (realized_cone J (R.rank p))
  have h (a : (D.obj p).carrier) : f.send ((canonical L p).send a) = (J.inc p).send a := by
    exact ((L (R.rank p)).factor (realized_cone J _) p (T.refl _) a).trans (E.ident _ _)
  intro a b e
  apply J.mono p
  exact (h a).symm.trans ((congrArg f.send e).trans (h b))

variable {t s v : Q}

def earlier (h : T.le t s) : Cone R D t (L s).obj where
  leg := fun x xt => (L s).cone.leg x (T.trans xt h)
  agree := fun xy yt a => (L s).cone.agree xy (T.trans yt h) a

def transition (h : T.le t s) : Hom (L t).obj (L s).obj :=
  (L t).lift (earlier L h)

theorem transition_leg (h : T.le t s) (x : P) (xt : T.le (R.rank x) t)
    (a : (D.obj x).carrier) :
    (transition L h).send (((L t).cone.leg x xt).send a) =
      ((L s).cone.leg x (T.trans xt h)).send a :=
  (L t).factor (earlier L h) x xt a

theorem transition_id (t : Q) (b : (L t).obj.carrier) :
    (transition L (T.refl t)).send b = b := by
  apply (L t).separate (transition L (T.refl t)) (same _)
  intro x xt a
  exact transition_leg L _ _ _ _

theorem transition_comp (h : T.le t s) (k : T.le s v) (b : (L t).obj.carrier) :
    (transition L k).send ((transition L h).send b) =
      (transition L (T.trans h k)).send b := by
  apply (L t).separate (compose (transition L h) (transition L k))
    (transition L (T.trans h k))
  intro x xt a
  simp only [compose,transition_leg]

def colimit_diagram : Diagram T where
  obj := fun t => (L t).obj
  map := fun h => transition L h
  ident := transition_id L
  comp := transition_comp L

def by_colimits (inj : ∀ p, Faithful (canonical L p)) :
    Realization R D (colimit_diagram L) where
  inc := canonical L
  mono := inj
  square := by
    intro x y xy a
    exact (transition_leg L (R.mono xy) x (T.refl _) a).trans
      ((L (R.rank y)).cone.agree xy (T.refl _) a).symm

theorem some_diagram_iff :
    (∃ E : Diagram T, Nonempty (Realization R D E)) ↔
      ∀ p, Faithful (canonical L p) := by
  constructor
  · rintro ⟨_,⟨J⟩⟩
    exact canonical_necessary L J
  · exact fun inj => ⟨_,⟨by_colimits L inj⟩⟩

def into_panel (J : Realization R D E) (C : Copies E U) :
    Realization R D (panel T U) where
  inc := fun x => compose (J.inc x) (C.embed _)
  mono := fun x a b h => J.mono x a b (C.injective _ _ _ h)
  square := fun xy a => (C.natural (R.mono xy) _).trans
    (congrArg (C.embed _).send (J.square xy a))

theorem panel_iff (C : Copies (colimit_diagram L) U) :
    Nonempty (Realization R D (panel T U)) ↔ ∀ p, Faithful (canonical L p) := by
  constructor
  · rintro ⟨J⟩
    exact canonical_necessary L J
  · exact fun inj => ⟨into_panel (by_colimits L inj) C⟩

/-! One fixed finite test when P is finite. Give every request the
    same binary group with a coordinate for each cut. All transition
    maps are diagonal masks in this one coordinate system. -/

noncomputable def mask (S : Shape P) (x y : P) :
    Hom (product bit P) (product bit P) where
  send := fun a c => (across S c bit x y).send (a c)
  unit := funext (fun c => (across S c bit x y).unit)
  mul := fun _ _ => funext (fun c => (across S c bit x y).mul _ _)

noncomputable def probe (S : Shape P) : Diagram S where
  obj := fun _ => product bit P
  map := fun {x y} _ => mask S x y
  ident := fun x a => funext fun c => (witness S c bit).ident x (a c)
  comp := fun h k a => funext fun c => across_comp S c bit h k (a c)

noncomputable def pulse (x : P) : (product bit P).carrier :=
  fun c => @ite Bool (c = x) (Classical.propDecidable _) true false

theorem erased (xz : ¬ S.le x z) : (mask S z x).send (pulse x) = (product bit P).e := by
  funext c
  change (across S c bit z x).send (pulse x c) = bit.e
  by_cases e : c = x
  · subst c
    rw [across,if_pos (And.intro xz (S.refl x))]
    rfl
  · have off : pulse x c = bit.e := if_neg e
    rw [off,Hom.unit]

theorem survives (xy : ¬ S.le x y) (z : P) :
    (mask S z y).send (pulse x) ≠ (product bit P).e := by
  intro dead
  have on := congrArg (fun a : P → bit.carrier => a x) dead
  change (across S x bit z y).send (pulse x x) = bit.e at on
  rw [across,if_neg (fun h => xy h.2)] at on
  change pulse x x = false at on
  simp [pulse] at on

theorem probe_necessary (J : Realization R (probe S) E) : Safe R := by
  intro z x y zx zy xy
  apply Classical.byContradiction
  intro missing
  have xz : ¬ S.le x z := fun h => missing (S.trans h zy)
  exact survives missing z (kernel_monotone J zx zy xy (pulse x) (erased xz))

theorem probe_iff (ord : Poset S) :
    (∃ E : Diagram T, Nonempty (Realization R (probe S) E)) ↔ Safe R := by
  constructor
  · rintro ⟨_,⟨J⟩⟩
    exact probe_necessary J
  · intro ok
    have copies : Copies (probe S) (product bit P) :=
      ⟨fun _ => same _,fun _ _ _ h => h⟩
    exact ⟨_,⟨realize ord ok copies⟩⟩

theorem probe_panel_iff (ord : Poset S) (u : Hom (product bit P) U) (inj : Faithful u) :
    Nonempty (Realization R (probe S) (panel T U)) ↔ Safe R := by
  constructor
  · rintro ⟨J⟩
    exact probe_necessary J
  · intro ok
    have copies : Copies (probe S) U := ⟨fun _ => u,fun _ => inj⟩
    exact ⟨realize ord ok copies⟩

/-! What if the same marking must be used at every setting? A single
    diagram with one compatible family per cut detects every extra
    comparison, including those between requests without a shared past. -/

def Reflects (R : Placement S T) :=
  ∀ {x y}, T.le (R.rank x) (R.rank y) → S.le x y

theorem reflects_safe (exactRanks : Reflects R) : Safe R :=
  fun _ _ h => exactRanks h

noncomputable def lights (S : Shape P) : Copies.Values (probe S) P :=
  fun p c => @ite _ (S.le c p) (Classical.propDecidable _) (product bit P).e (pulse c)

theorem lights_compatible (S : Shape P) : Copies.Compatible (lights S) := by
  intro x y xy c
  change (mask S x y).send (lights S x c) = lights S y c
  by_cases cx : S.le c x
  · rw [lights,if_pos cx,lights,if_pos (S.trans cx xy)]
    exact (mask S x y).unit
  · rw [lights,if_neg cx]
    by_cases cy : S.le c y
    · rw [lights,if_pos cy]
      funext i
      change (across S i bit x y).send (pulse c i) = bit.e
      by_cases eq : i = c
      · subst i
        rw [across,if_pos (And.intro cx cy)]
        rfl
      · have off : pulse c i = bit.e := if_neg eq
        rw [off,Hom.unit]
    · rw [lights,if_neg cy]
      funext i
      change (across S i bit x y).send (pulse c i) = pulse c i
      by_cases eq : i = c
      · subst i
        rw [across,if_neg (fun h => cy h.2)]
        rfl
      · have off : pulse c i = bit.e := if_neg eq
        rw [off,Hom.unit]

def Shared {X : Type} (J : Realization R D (panel T U)) (a : Copies.Values D X) :=
  ∃ b : X → (product U Q).carrier, ∀ p i,
    (restrict T U (R.rank p)).send (b i) = (J.inc p).send (a p i)

theorem shared_necessary (J : Realization R (probe S) (panel T U))
    (shared : Shared J (lights S)) : Reflects R := by
  obtain ⟨b,h⟩ := shared
  intro x y xy
  apply Classical.byContradiction
  intro missing
  have killed : (restrict T U (R.rank x)).send (b x) = ((panel T U).obj (R.rank x)).e := by
    rw [h,lights,if_pos (S.refl _)]
    exact (J.inc x).unit
  have e : lights S y x = ((probe S).obj y).e := by
    apply J.mono y
    rw [← h,← restrict_natural U xy,killed,Hom.unit,Hom.unit]
  rw [lights,if_neg missing] at e
  have no := congrArg (fun f : P → bit.carrier => f x) e
  change pulse x x = false at no
  simp [pulse] at no

variable {X : Type}

noncomputable def common (R : Placement S T) (C : Copies D U) (a : Copies.Values D X)
    (i : X) : (product U Q).carrier :=
  fun t => @dite _ (∃ p, R.rank p = t) (Classical.propDecidable _)
    (fun h => (C.j (Classical.choose h)).send (a (Classical.choose h) i))
    (fun _ => U.e)

theorem shared_sufficient (ord : Poset S) (exactRanks : Reflects R)
    (C : Copies D U) (a : Copies.Values D X) (ok : Copies.Compatible a) :
    Shared (realize ord (reflects_safe exactRanks) C) a := by
  refine ⟨common R C a,?_⟩
  intro x i
  funext j
  change common R C a i j.val = (slot R C x j.val).send (a x i)
  by_cases hit : ∃ p, R.rank p = j.val
  · have xp : S.le x (Classical.choose hit) :=
      exactRanks (by rw [Classical.choose_spec hit]; exact j.property)
    have avail : Available R x j.val (Classical.choose hit) := ⟨xp,Classical.choose_spec hit⟩
    rw [common,dif_pos hit,active ord (reflects_safe exactRanks) C avail]
    exact congrArg (C.j (Classical.choose hit)).send (ok xp i).symm
  · have none : ¬ ∃ p, Available R x j.val p := by
      rintro ⟨p,h⟩
      exact hit ⟨p,h.2⟩
    rw [common,dif_neg hit,inactive C none]
    rfl

theorem marked_probe_iff (ord : Poset S) (u : Hom (product bit P) U) (inj : Faithful u) :
    (∃ J : Realization R (probe S) (panel T U), Shared J (lights S)) ↔ Reflects R := by
  constructor
  · rintro ⟨J,h⟩
    exact shared_necessary J h
  · intro ref
    have C : Copies (probe S) U := ⟨fun _ => u,fun _ => inj⟩
    exact ⟨_,shared_sufficient ord ref C _ (lights_compatible S)⟩

noncomputable def indicator (S : Shape P) (x : P) (a : U.carrier) :
    Copies.Values (witness S x U) Unit :=
  fun p _ => @ite _ (S.le x p) (Classical.propDecidable _) U.e a

theorem indicator_compatible (S : Shape P) (x : P) (a : U.carrier) :
    Copies.Compatible (indicator S x a) := by
  intro p q pq i
  change (across S x U p q).send (indicator S x a p i) = indicator S x a q i
  by_cases xp : S.le x p
  · rw [indicator,if_pos xp,indicator,if_pos (S.trans xp pq)]
    exact Hom.unit _
  · rw [indicator,if_neg xp]
    by_cases xq : S.le x q
    · rw [indicator,if_pos xq,across,if_pos (And.intro xp xq)]
      rfl
    · rw [indicator,if_neg xq,across,if_neg (fun h => xq h.2)]
      rfl

theorem shared_kill {a : Copies.Values D X} (J : Realization R D (panel T U))
    (shared : Shared J a) (xy : T.le (R.rank x) (R.rank y)) (i : X)
    (zero : a x i = (D.obj x).e) : a y i = (D.obj y).e := by
  obtain ⟨b,h⟩ := shared
  apply J.mono y
  rw [← h,← restrict_natural U xy,h,zero,Hom.unit,Hom.unit,Hom.unit]

/-- Compare universal_iff. Requiring common markings changes the
    criterion. One embedding must work for every compatible assignment.
    Even a single compatible letter on each of the cut diagrams suffices
    to force order reflection. -/
theorem marked_universal_iff (ord : Poset S) (U : Group) (nontrivial : ∃ a, a ≠ U.e) :
    (∀ D : Diagram S, Copies D U →
      ∃ J : Realization R D (panel T U), ∀ (X : Type) (a : Copies.Values D X),
        Copies.Compatible a → Shared J a) ↔ Reflects R := by
  constructor
  · intro every x y xy
    obtain ⟨a,ne⟩ := nontrivial
    have C : Copies (witness S x U) U := ⟨fun _ => same U,fun _ _ _ h => h⟩
    obtain ⟨J,h⟩ := every _ C
    have shared := h Unit _ (indicator_compatible S x a)
    have zero : indicator S x a x () = U.e := if_pos (S.refl x)
    have gone : indicator S x a y () = U.e := shared_kill J shared xy () zero
    apply Classical.byContradiction
    intro nxy
    rw [indicator,if_neg nxy] at gone
    exact ne gone
  · intro ref D C
    exact ⟨_,fun _ a ok => shared_sufficient ord ref C a ok⟩

/-- Reversal obligations used in a search over numerical ranks. -/
theorem safe_iff_reversals {I : Type} (values : P → I → Nat)
    (compare : ∀ x y, T.le (R.rank x) (R.rank y) ↔ ∀ i, values x i ≤ values y i) :
    Safe R ↔ ∀ x y, (∃ z, S.le z x ∧ S.le z y) → ¬ S.le x y →
      ∃ i, values y i < values x i := by
  constructor
  · rintro ok x y ⟨z,zx,zy⟩ missing
    apply Classical.byContradiction
    intro no
    exact missing (ok zx zy ((compare x y).mpr (fun i =>
      Nat.le_of_not_gt (fun lt => no ⟨i,lt⟩))))
  · intro cover z x y zx zy xy
    apply Classical.byContradiction
    intro missing
    obtain ⟨i,lt⟩ := cover x y ⟨z,zx,zy⟩ missing
    exact (Nat.not_lt.mpr ((compare x y).mp xy i)) lt

/-- The probe needs only commuting, idempotent coordinate masks. -/
theorem mask_idempotent (S : Shape P) (x y : P) (a : (product bit P).carrier) :
    (mask S x y).send ((mask S x y).send a) = (mask S x y).send a := by
  funext c
  change (across S c bit x y).send ((across S c bit x y).send (a c)) =
    (across S c bit x y).send (a c)
  unfold across
  split <;> rfl

theorem masks_commute (S : Shape P) (x y z w : P) (a : (product bit P).carrier) :
    (mask S x y).send ((mask S z w).send a) =
      (mask S z w).send ((mask S x y).send a) := by
  funext c
  change (across S c bit x y).send ((across S c bit z w).send (a c)) =
    (across S c bit z w).send ((across S c bit x y).send (a c))
  unfold across
  split <;> split <;> rfl

end PanelRanks
