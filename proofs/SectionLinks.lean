import Init

/-!
Two steps of section_links.md independent of the manifold recognition
argument. First, derive purity, ridge connectivity and the top mod-two
cycle calculation from connectivity of link graphs. Second, construct
a continuous section and lift with both endpoint poses prescribed in
the quotient of the product. No PL or homology recognition theorem is
assumed or proved here.
-/
namespace SectionLinks
open Classical

variable {X V F : Type}

/-- An enumeration with no multiplicities. -/
structure Enum (X : Type) where
  all : List X
  each : ∀ x, x ∈ all
  nodup : all.Nodup

noncomputable def count (P : X → Prop) : List X → Nat
  | [] => 0
  | x::xs => count P xs + if P x then 1 else 0

theorem monotone {P Q : X → Prop} {xs : List X}
    (incl : ∀ x, x ∈ xs → P x → Q x) : count P xs ≤ count Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [count,count]
    have h := ih (fun y hy => incl y (List.mem_cons_of_mem _ hy))
    have k := incl x (List.mem_cons_self _ _)
    by_cases px : P x
    · rw [if_pos px,if_pos (k px)]; omega
    · rw [if_neg px]; omega

theorem one_more {P Q : X → Prop} {xs : List X} {v : X}
    (nd : xs.Nodup) (mem : v ∈ xs) (miss : ¬ P v)
    (eq : ∀ x, Q x ↔ P x ∨ x = v) : count Q xs = count P xs + 1 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [count,count]
    rcases List.mem_cons.mp mem with rfl|mem
    · have le : count Q xs ≤ count P xs := monotone (fun y hy h =>
        ((eq y).mp h).resolve_right (fun e => out (e ▸ hy)))
      have ge : count P xs ≤ count Q xs := monotone (fun y _ h => (eq y).mpr (Or.inl h))
      simp only [eq,miss,or_true,if_true,if_false]
      omega
    · have ne : x ≠ v := fun e => out (e.symm ▸ mem)
      simp only [eq,ne,or_false,ih rest mem]
      omega

def Sub (s t : V → Prop) := ∀ v, s v → t v
def AddV (s : V → Prop) (v : V) := fun w => s w ∨ w = v

/-- Facets identified by their vertex sets, with no proper containments. -/
structure Complex (V F : Type) where
  vertices : Enum V
  face : F → V → Prop
  maximal : ∀ f g, Sub (face f) (face g) → f = g

variable {K : Complex V F} {s t : V → Prop} {f g : F}

def Star (K : Complex V F) (s : V → Prop) (f : F) := Sub s (K.face f)
def Ridge (K : Complex V F) (s : V → Prop) (f : F) :=
  ∃ v, ¬ s v ∧ ∀ w, K.face f w ↔ s w ∨ w = v

def Adj (K : Complex V F) (s : V → Prop) (f g : F) :=
  ∃ r, Sub s r ∧ Ridge K r f ∧ Ridge K r g

inductive Chain (E : X → X → Prop) : X → X → Prop
  | same (x) : Chain E x x
  | step {x y z} : Chain E x y → E y z → Chain E x z

theorem concat {E : X → X → Prop} {x y z : X}
    (a : Chain E x y) (b : Chain E y z) : Chain E x z := by
  induction b with
  | same => exact a
  | step _ h ih => exact .step ih h

theorem extend_star (h : Star K s f) {v : V} (fv : K.face f v) :
    Star K (AddV s v) f := by
  rintro x (hx|rfl)
  · exact h x hx
  · exact fv

theorem outside (hg : Star K s g) (diff : f ≠ g) :
    ∃ v, ¬ s v ∧ K.face f v := by
  apply Classical.byContradiction
  intro no
  exact diff (K.maximal f g (fun v hv => hg v (Classical.byContradiction
    (fun miss => no ⟨v,miss,hv⟩))))

theorem forget_vertex {v : V} (h : Chain (Adj K (AddV s v)) f g) :
    Chain (Adj K s) f g := by
  induction h with
  | same => exact .same _
  | step _ e ih =>
    obtain ⟨r,sub,h1,h2⟩ := e
    exact .step ih ⟨r,fun x hx => sub x (Or.inl hx),h1,h2⟩

/-- Tall means the link contains at least one edge. The empty face is
    included, so connectedness of the whole target is used too. -/
def Tall (K : Complex V F) (s : V → Prop) :=
  ∃ f, Star K s f ∧ ∃ v w, ¬ s v ∧ ¬ s w ∧ v ≠ w ∧ K.face f v ∧ K.face f w

def Vertex (K : Complex V F) (s : V → Prop) (v : V) :=
  ¬ s v ∧ ∃ f, Star K s f ∧ K.face f v

def LinkEdge (K : Complex V F) (s : V → Prop) (v w : V) :=
  ¬ s v ∧ ¬ s w ∧ ∃ f, Star K s f ∧ K.face f v ∧ K.face f w

def ConnectedLinks (K : Complex V F) := ∀ s, Tall K s →
  ∀ v w, Vertex K s v → Vertex K s w → Chain (LinkEdge K s) v w

theorem short_ridge (short : ¬ Tall K s) (hf : Star K s f)
    (hg : Star K s g) (diff : f ≠ g) : Ridge K s f := by
  obtain ⟨v,hv,fv⟩ := outside hg diff
  refine ⟨v,hv,?_⟩
  intro w
  constructor
  · intro fw
    by_cases sw : s w
    · exact Or.inl sw
    · exact Or.inr (Classical.byContradiction (fun ne =>
        short ⟨f,hf,w,v,sw,hv,ne,fw,fv⟩))
  · exact extend_star hf fv w

theorem follow_link (join : ∀ v, ¬ s v → ∀ a b,
      Star K (AddV s v) a → Star K (AddV s v) b → Chain (Adj K s) a b)
    {v w : V} (path : Chain (LinkEdge K s) v w)
    (hf : Star K s f) (fv : K.face f v) (out : ¬ s v)
    (hg : Star K s g) (gw : K.face g w) : Chain (Adj K s) f g := by
  induction path generalizing g with
  | same => exact join _ out f g (extend_star hf fv) (extend_star hg gw)
  | @step y z _ e ih =>
    obtain ⟨_,nz,u,hu,uy,uz⟩ := e
    exact concat (ih hu uy) (join z nz u g (extend_star hu uz) (extend_star hg gw))

theorem ridge_connected (links : ConnectedLinks K) (hf : Star K s f) (hg : Star K s g) :
    Chain (Adj K s) f g := by
  have refineStar (m : Nat) (t : V → Prop)
      (bound : K.vertices.all.length ≤ count t K.vertices.all + m)
      (a b : F) (ha : Star K t a) (hb : Star K t b) : Chain (Adj K t) a b := by
    induction m using Nat.strongRecOn generalizing t a b with
    | ind m ih =>
      by_cases same : a = b
      · cases same; exact .same _
      by_cases tall : Tall K t
      · obtain ⟨v,hv,av⟩ := outside hb same
        obtain ⟨w,hw,bw⟩ := outside ha (Ne.symm same)
        have walk := links t tall v w ⟨hv,a,ha,av⟩ ⟨hw,b,hb,bw⟩
        refine follow_link ?_ walk ha av hv hb bw
        intro z missing i j hi hj
        have inc := one_more (Q := AddV t z) K.vertices.nodup
          (K.vertices.each z) missing (fun _ => Iff.rfl)
        have upper : ∀ xs : List V, count (AddV t z) xs ≤ xs.length := by
          intro xs
          induction xs with
          | nil => exact Nat.le_refl _
          | cons y ys hy => rw [count,List.length_cons]; split <;> omega
        have up := upper K.vertices.all
        exact forget_vertex (ih (m-1) (by omega) (AddV t z) (by omega) i j hi hj)
      · exact .step (.same _) ⟨t,fun _ h => h,short_ridge tall ha hb same,
          short_ridge tall hb ha (Ne.symm same)⟩
  exact refineStar K.vertices.all.length s (by omega) f g hf hg

theorem ridge_rank (h : Ridge K s f) :
    count (K.face f) K.vertices.all = count s K.vertices.all + 1 := by
  obtain ⟨v,hv,eq⟩ := h
  exact one_more K.vertices.nodup (K.vertices.each v) hv eq

theorem pure (links : ConnectedLinks K) (f g : F) :
    count (K.face f) K.vertices.all = count (K.face g) K.vertices.all := by
  have p := ridge_connected (s := fun _ => False) (f := f) (g := g) links
    (fun _ h => False.elim h) (fun _ h => False.elim h)
  induction p with
  | same => rfl
  | step _ e ih =>
    obtain ⟨_,_,h1,h2⟩ := e
    exact ih.trans ((ridge_rank h1).trans (ridge_rank h2).symm)

/-! Facets in the star of s index the facets of its link. Their top
cycle condition over F₂ is even incidence at every extending ridge. -/

def Thin (K : Complex V F) := ∀ r f g h, Ridge K r f →
  Star K r g → Star K r h → f = g ∨ f = h ∨ g = h

def Unpaired (K : Complex V F) (r : V → Prop) (f : F) :=
  Ridge K r f ∧ ∀ g, Star K r g → f = g

def Boundary (K : Complex V F) (s : V → Prop) :=
  ∃ r f, Sub s r ∧ Unpaired K r f

noncomputable def FaceCount (K : Complex V F) (fs : Enum F) (r : V → Prop) (c : F → Bool) :=
  count (fun f => Star K r f ∧ c f = true) fs.all

def Cycle (K : Complex V F) (fs : Enum F) (s : V → Prop) (c : F → Bool) :=
  ∀ r, Sub s r → (∃ f, Ridge K r f) → FaceCount K fs r c % 2 = 0

theorem ridge_star (h : Ridge K s f) : Star K s f := by
  obtain ⟨_,_,e⟩ := h
  exact fun x hx => (e x).mpr (Or.inl hx)

theorem star_sub (h : Sub s t) (z : Star K t f) : Star K s f :=
  fun v hv => z v (h v hv)

theorem count_empty (xs : List X) : count (fun _ => False) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [count,ih]

theorem count_one (fs : Enum F) (P : F → Prop) (f : F) (e : ∀ g, P g ↔ g = f) :
    count P fs.all = 1 := by
  have h := one_more (P := fun _ => False) (Q := P) fs.nodup (fs.each f)
    (by simp) (by simpa using e)
  simpa only [count_empty] using h

theorem count_two (fs : Enum F) (P : F → Prop) (f g : F) (ne : f ≠ g)
    (e : ∀ h, P h ↔ h = f ∨ h = g) : count P fs.all = 2 := by
  have h := one_more (P := fun i => i = f) (Q := P) fs.nodup (fs.each g)
    (Ne.symm ne) e
  rw [h,count_one fs _ f (fun _ => Iff.rfl)]

theorem no_mark (fs : Enum F) (c : F → Bool) (off : ∀ i, Star K s i → c i = false) :
    FaceCount K fs s c = 0 := by
  have e : (fun f => Star K s f ∧ c f = true) = (fun _ => False) := by
    funext f
    apply propext
    exact iff_false_intro (fun ⟨h,u⟩ => Bool.false_ne_true ((off f h).symm.trans u))
  rw [FaceCount,e,count_empty]

theorem paired (thin : Thin K) (r : Ridge K s f) (ng : Star K s g) (ne : f ≠ g)
    (h : F) : Star K s h ↔ h = f ∨ h = g := by
  constructor
  · intro z
    exact ((thin s f g h r ng z).resolve_left ne).imp Eq.symm Eq.symm
  · rintro (rfl|rfl)
    · exact ridge_star r
    · exact ng

variable {fs : Enum F} {c : F → Bool}

theorem edge_constant (thin : Thin K) (cycle : Cycle K fs s c)
    (adj : Adj K s f g) : c f = c g := by
  by_cases same : f = g
  · rw [same]
  obtain ⟨r,sub,rf,rg⟩ := adj
  have parity := cycle r sub ⟨f,rf⟩
  have members := paired thin rf (ridge_star rg) same
  cases a : c f <;> cases b : c g <;> first | rfl | skip
  · have single : FaceCount K fs r c = 1 := by
      apply count_one _ _ g
      intro h
      rw [members]
      constructor
      · rintro ⟨rfl|rfl,e⟩
        · simp [a] at e
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl,b⟩
    rw [single] at parity
    exact absurd parity (by decide)
  · have single : FaceCount K fs r c = 1 := by
      apply count_one _ _ f
      intro h
      rw [members]
      constructor
      · rintro ⟨rfl|rfl,e⟩
        · rfl
        · simp [b] at e
      · rintro rfl
        exact ⟨Or.inl rfl,a⟩
    rw [single] at parity
    exact absurd parity (by decide)

theorem star_constant (links : ConnectedLinks K) (thin : Thin K)
    (cycle : Cycle K fs s c) (hf : Star K s f) (hg : Star K s g) : c f = c g := by
  have path := ridge_connected links hf hg
  induction path with
  | same => rfl
  | step _ h ih => exact (ih (star_sub h.choose_spec.1
      (ridge_star h.choose_spec.2.1))).trans (edge_constant thin cycle h)

theorem boundary_zero (links : ConnectedLinks K) (thin : Thin K)
    (cycle : Cycle K fs s c) (boundary : Boundary K s) (hf : Star K s f) :
    c f = false := by
  obtain ⟨r,g,sub,rg,only⟩ := boundary
  rw [star_constant links thin cycle hf (star_sub sub (ridge_star rg))]
  cases mark : c g with
  | false => rfl
  | true =>
    have one : FaceCount K fs r c = 1 := by
      apply count_one _ _ g
      intro i
      constructor
      · exact fun h => (only _ h.1).symm
      · rintro rfl
        exact ⟨ridge_star rg,mark⟩
    have e := cycle r sub ⟨g,rg⟩
    rw [one] at e
    exact absurd e (by decide)

theorem all_cycle (thin : Thin K) (closed : ¬ Boundary K s)
    (all : ∀ f, Star K s f → c f = true) : Cycle K fs s c := by
  rintro r sub ⟨f,rf⟩
  have other : ∃ g, Star K r g ∧ f ≠ g := by
    apply Classical.byContradiction
    intro no
    exact closed ⟨r,f,sub,rf,fun g hg =>
      Classical.byContradiction (fun diff => no ⟨g,hg,diff⟩)⟩
  obtain ⟨g,hg,diff⟩ := other
  have two : FaceCount K fs r c = 2 := by
    apply count_two fs _ f g diff
    intro h
    rw [← paired thin rf hg diff h]
    exact ⟨And.left,fun hh => ⟨hh,all h (star_sub sub hh)⟩⟩
  rw [two]

/-- With a boundary ridge only the zero cycle survives. Otherwise
    both constant assignments work, and no others. Outside the star
    values are irrelevant. -/
theorem cycle_iff (links : ConnectedLinks K) (thin : Thin K) :
    Cycle K fs s c ↔
    (∀ f, Star K s f → c f = false) ∨
    (¬ Boundary K s ∧ ∀ f, Star K s f → c f = true) := by
  constructor
  · intro cyc
    by_cases marked : ∃ f, Star K s f ∧ c f = true
    · obtain ⟨f,hf,e⟩ := marked
      have no : ¬ Boundary K s := fun bd =>
        Bool.false_ne_true ((boundary_zero links thin cyc bd hf).symm.trans e)
      exact Or.inr ⟨no,fun g hg => (star_constant links thin cyc hg hf).trans e⟩
    · left
      intro f hf
      cases eq : c f
      · rfl
      · exact False.elim (marked ⟨f,hf,eq⟩)
  · rintro (off|⟨closed,all⟩)
    · intro r sub _
      rw [no_mark fs c (fun i hi => off i (star_sub sub hi))]
    · exact all_cycle thin closed all

/-! The same test is inherited by nonempty face links. Facets of a
    link are indexed by cofacets of the chosen base face. -/

def join (s t : V → Prop) := fun x => s x ∨ t x
def Apart (s t : V → Prop) := ∀ v, t v → ¬ s v
abbrev Around (K : Complex V F) (s : V → Prop) := {f // Star K s f}

def link (K : Complex V F) (s : V → Prop) : Complex V (Around K s) where
  vertices := K.vertices
  face f v := K.face f.val v ∧ ¬ s v
  maximal := by
    intro f g h
    apply Subtype.ext
    apply K.maximal
    intro v hv
    by_cases e : s v
    · exact g.property v e
    · exact (h v ⟨hv,e⟩).1

theorem star_link (f : Around K s) :
    Star (link K s) t f ↔ Star K (join s t) f.val ∧ Apart s t := by
  constructor
  · intro ht
    exact ⟨fun v h => h.elim (f.property v) (fun e => (ht v e).1),
      fun v h => (ht v h).2⟩
  · rintro ⟨a,b⟩ v hv
    exact ⟨a v (Or.inr hv),b v hv⟩

theorem ridge_link (f : Around K s) :
    Ridge (link K s) t f ↔ Ridge K (join s t) f.val ∧ Apart s t := by
  constructor
  · rintro ⟨v,hv,e⟩
    have ns := ((e v).mpr (Or.inr rfl)).2
    refine ⟨⟨v,fun h => h.elim ns hv,?_⟩,fun w h => ((e w).mpr (Or.inl h)).2⟩
    intro w
    constructor
    · intro hw
      by_cases sw : s w
      · exact Or.inl (Or.inl sw)
      · exact ((e w).mp ⟨hw,sw⟩).imp Or.inr id
    · rintro ((sw|tw)|h)
      · exact f.property w sw
      · exact ((e w).mpr (Or.inl tw)).1
      · exact ((e w).mpr (Or.inr h)).1
  · rintro ⟨⟨v,nv,e⟩,apart⟩
    refine ⟨v,fun h => nv (Or.inr h),?_⟩
    intro w
    constructor
    · rintro ⟨fw,nw⟩
      rcases (e w).mp fw with (sw|tw)|h
      · exact False.elim (nw sw)
      · exact Or.inl tw
      · exact Or.inr h
    · rintro (tw|rfl)
      · exact ⟨(e w).mpr (Or.inl (Or.inr tw)),apart w tw⟩
      · exact ⟨(e _).mpr (Or.inr rfl),fun h => nv (Or.inl h)⟩

theorem thin_link (thin : Thin K) (s : V → Prop) : Thin (link K s) := by
  intro r f g h rf rg rh
  have a := (ridge_link f).mp rf
  have b := (star_link g).mp rg
  have c := (star_link h).mp rh
  exact (thin _ _ _ _ a.1 b.1 c.1).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)

theorem boundary_link (apart : Apart s t) :
    Boundary (link K s) t ↔ Boundary K (join s t) := by
  constructor
  · rintro ⟨r,f,sub,rf,only⟩
    obtain ⟨rg,dis⟩ := (ridge_link f).mp rf
    refine ⟨join s r,f.val,fun v h => h.imp id (sub v),rg,?_⟩
    intro g hg
    let i : Around K s := ⟨g,fun v h => hg v (Or.inl h)⟩
    exact congrArg Subtype.val (only i ((star_link i).mpr ⟨hg,dis⟩))
  · rintro ⟨r,f,sub,rf,only⟩
    let d := fun v => r v ∧ ¬ s v
    have eq : join s d = r := by
      funext v
      apply propext
      constructor
      · exact fun h => h.elim (fun hv => sub v (Or.inl hv)) And.left
      · intro h
        by_cases sv : s v
        · exact Or.inl sv
        · exact Or.inr ⟨h,sv⟩
    let i : Around K s := ⟨f,fun v hv => ridge_star rf v (sub v (Or.inl hv))⟩
    refine ⟨d,i,fun v h => ⟨sub v (Or.inr h),apart v h⟩,?_,?_⟩
    · rw [ridge_link,eq]
      exact ⟨rf,fun _ h => h.2⟩
    · intro g hg
      rw [star_link,eq] at hg
      exact Subtype.ext (only _ hg.1)

theorem connected_link (links : ConnectedLinks K) (s : V → Prop) :
    ConnectedLinks (link K s) := by
  rintro t ⟨i,hi,v,w,nv,nw,ne,iv,iw⟩ a b va vb
  obtain ⟨co,apart⟩ := (star_link i).mp hi
  have liftV (y : V) (h : Vertex (link K s) t y) : Vertex K (join s t) y := by
    obtain ⟨yt,f,hf,fy⟩ := h
    exact ⟨fun z => z.elim fy.2 yt,f.val,((star_link f).mp hf).1,fy.1⟩
  have tall : Tall K (join s t) :=
    ⟨i.val,co,v,w,fun h => h.elim iv.2 nv,fun h => h.elim iw.2 nw,ne,iv.1,iw.1⟩
  have walk := links _ tall a b (liftV a va) (liftV b vb)
  clear va vb
  induction walk with
  | same => exact .same _
  | step _ h ih =>
    obtain ⟨ny,nz,f,hf,fy,fz⟩ := h
    let g : Around K s := ⟨f,fun x hx => hf x (Or.inl hx)⟩
    exact .step ih ⟨fun h => ny (Or.inr h),fun h => nz (Or.inr h),g,
      (star_link g).mpr ⟨hf,apart⟩,⟨fy,fun h => ny (Or.inl h)⟩,
      ⟨fz,fun h => nz (Or.inl h)⟩⟩

/-- Positive superlevel sets of the local height formula. The predicate
    H says that a coordinate is at least the chosen positive threshold.
    A point lies on a simplex, so all coordinates in H are supported
    in a common facet. If H reaches outside s, dominance puts s in H. -/
def High (K : Complex V F) (H : V → Prop) :=
  ∃ t, (∃ v, t v) ∧ (∃ f, Star K t f) ∧ ¬ Boundary K t ∧ Sub t H

theorem local_height {H : V → Prop} (boundary : Boundary K s)
    (support : ∃ f, Star K H f) (dominance : ∀ v, H v → ¬ s v → Sub s H) :
    High K H ↔ High (link K s) H := by
  constructor
  · rintro ⟨t,_,_,interior,sub⟩
    have external : ∃ v, t v ∧ ¬ s v := by
      apply Classical.byContradiction
      intro no
      obtain ⟨r,f,sr,un⟩ := boundary
      exact interior ⟨r,f,fun v h => sr v (Classical.byContradiction
        (fun e => no ⟨v,h,e⟩)),un⟩
    obtain ⟨v,hv,sv⟩ := external
    have inside := dominance v (sub v hv) sv
    obtain ⟨f,hf⟩ := support
    let g : Around K s := ⟨f,star_sub inside hf⟩
    let d := fun y => t y ∧ ¬ s y
    have dis : Apart s d := fun _ h => h.2
    have dg : Star (link K s) d g := fun y h => ⟨hf y (sub y h.1),h.2⟩
    refine ⟨d,⟨v,hv,sv⟩,⟨g,dg⟩,?_,fun y h => sub y h.1⟩
    intro bd
    obtain ⟨r,f,sr,un⟩ := (boundary_link dis).mp bd
    apply interior
    refine ⟨r,f,?_,un⟩
    intro y h
    by_cases sy : s y
    · exact sr y (Or.inl sy)
    · exact sr y (Or.inr ⟨h,sy⟩)
  · rintro ⟨t,⟨v,hv⟩,⟨f,hf⟩,interior,sub⟩
    obtain ⟨larger,apart⟩ := (star_link f).mp hf
    have inside := dominance v (sub v hv) (apart v hv)
    exact ⟨join s t,⟨v,Or.inr hv⟩,⟨f.val,larger⟩,
      fun h => interior ((boundary_link apart).mpr h),
      fun y h => h.elim (inside y) (sub y)⟩

/-! Open-set topology from first principles. The locality axiom says a
    set is open if each of its points has an open neighborhood inside it.
    The clock and the spaces below may be arbitrary topological spaces. -/

structure Top (X : Type) where
  IsOpen : (X → Prop) → Prop
  full : IsOpen (fun _ => True)
  inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  locality : ∀ U, (∀ x, U x → ∃ V, IsOpen V ∧ V x ∧ ∀ y, V y → U y) → IsOpen U

variable {Y Z U I : Type}

def Continuous (A : Top X) (B : Top Y) (f : X → Y) :=
  ∀ T, B.IsOpen T → A.IsOpen (fun x => T (f x))

def product (A : Top X) (B : Top Y) : Top (X × Y) where
  IsOpen W := ∀ p, W p → ∃ P Q, A.IsOpen P ∧ B.IsOpen Q ∧ P p.1 ∧ Q p.2 ∧
    ∀ x y, P x → Q y → W (x,y)
  full := fun _ _ => ⟨_,_,A.full,B.full,True.intro,True.intro,fun _ _ _ _ => True.intro⟩
  inter := by
    intro P Q hP hQ p hp
    obtain ⟨a,b,oa,ob,pa,pb,r⟩ := hP p hp.1
    obtain ⟨c,d,oc,od,pc,pd,s⟩ := hQ p hp.2
    exact ⟨_,_,A.inter oa oc,B.inter ob od,⟨pa,pc⟩,⟨pb,pd⟩,
      fun x y hx hy => ⟨r x y hx.1 hy.1,s x y hx.2 hy.2⟩⟩
  locality := by
    intro W hw p hp
    obtain ⟨N,hN,pN,sub⟩ := hw p hp
    obtain ⟨a,b,oa,ob,pa,pb,r⟩ := hN p pN
    exact ⟨a,b,oa,ob,pa,pb,fun x y hx hy => sub _ (r x y hx hy)⟩

/-- Final topology. This is the quotient topology for surjective f. -/
def finalTop (A : Top X) (f : X → Y) : Top Y where
  IsOpen U := A.IsOpen (fun x => U (f x))
  full := A.full
  inter := fun u v => A.inter u v
  locality := by
    intro W hw
    apply A.locality
    intro x hx
    obtain ⟨N,hN,pN,sub⟩ := hw (f x) hx
    exact ⟨_,hN,pN,fun z hz => sub (f z) hz⟩

variable {A : Top X} {B : Top Y} {C : Top Z}

theorem cont_id (A : Top X) : Continuous A A id := fun _ h => h

theorem cont_fixed (A : Top X) (B : Top Y) (y : Y) : Continuous A B (fun _ => y) := by
  intro T _
  apply A.locality
  exact fun _ h => ⟨_,A.full,True.intro,fun _ _ => h⟩

theorem cont_fst (A : Top X) (B : Top Y) : Continuous (product A B) A Prod.fst := by
  intro T h p hp
  exact ⟨T,_,h,B.full,hp,True.intro,fun _ _ hx _ => hx⟩

theorem cont_pair {a : Z → X} {b : Z → Y}
    (ha : Continuous C A a) (hb : Continuous C B b) :
    Continuous C (product A B) (fun t => (a t,b t)) := by
  intro W hw
  apply C.locality
  intro t ht
  obtain ⟨P,Q,hP,hQ,hx,hy,sub⟩ := hw (a t,b t) ht
  exact ⟨_,C.inter (ha P hP) (hb Q hQ),⟨hx,hy⟩,fun _ h => sub _ _ h.1 h.2⟩

theorem cont_comp {a : X → Y} {b : Y → Z}
    (ha : Continuous A B a) (hb : Continuous B C b) :
    Continuous A C (fun x => b (a x)) := fun W h => ha _ (hb W h)

theorem cont_final (A : Top X) (a : X → Y) :
    Continuous A (finalTop A a) a := fun _ h => h

/-- Each fiber above D is collapsed separately. -/
def collapse (D : X → Prop) (U : Type) : Setoid (X × U) where
  r p q := p.1 = q.1 ∧ (D p.1 ∨ p.2 = q.2)
  iseqv := by
    constructor
    · exact fun _ => ⟨rfl,Or.inr rfl⟩
    · rintro p q ⟨e,d|z⟩
      · exact ⟨e.symm,Or.inl (e ▸ d)⟩
      · exact ⟨e.symm,Or.inr z.symm⟩
    · rintro p q r ⟨e,h⟩ ⟨f,g⟩
      refine ⟨e.trans f,?_⟩
      rcases h with d|y
      · exact Or.inl d
      rcases g with d|z
      · exact Or.inl (e.symm ▸ d)
      · exact Or.inr (y.trans z)

abbrev Bundle (D : X → Prop) (U : Type) := Quotient (collapse D U)

def pack (D : X → Prop) (p : X × U) : Bundle D U := Quotient.mk (collapse D U) p

def read (D : X → Prop) : Bundle D U → X :=
  Quotient.lift Prod.fst (fun _ _ h => h.1)

def bundleTop (A : Top X) (S : Top U) (D : X → Prop) : Top (Bundle D U) :=
  finalTop (product A S) (pack D)

variable {D : X → Prop} {S : Top U} {T : Top I}

theorem fiber_iff (p q : X × U) :
    pack D p = pack D q ↔ p.1 = q.1 ∧ (D p.1 ∨ p.2 = q.2) :=
  ⟨Quotient.exact (s := collapse D U) (a := p) (b := q),
   Quotient.sound (s := collapse D U) (a := p) (b := q)⟩

theorem representative (p : Bundle D U) : ∃ u : U, pack D (read D p,u) = p := by
  obtain ⟨⟨x,u⟩,rfl⟩ := Quotient.exists_rep p
  exact ⟨u,rfl⟩

theorem cont_read (A : Top X) (S : Top U) (D : X → Prop) :
    Continuous (bundleTop A S D) A (read D) := cont_fst A S

theorem section_map (A : Top X) (S : Top U) (D : X → Prop) (u : U) :
    Continuous A (bundleTop A S D) (fun x => pack D (x,u)) ∧
    ∀ x, read D (pack D (x,u)) = x :=
  ⟨cont_comp (cont_pair (cont_id A) (cont_fixed A S u))
    (cont_final (product A S) (pack D)),fun _ => rfl⟩

theorem open_read {W : Bundle D U → Prop} (h : (bundleTop A S D).IsOpen W) :
    A.IsOpen (fun x => ∃ p, W p ∧ read D p = x) := by
  apply A.locality
  rintro x ⟨p,hp,rfl⟩
  obtain ⟨u,eq⟩ := representative p
  refine ⟨_,(section_map A S D u).1 _ h,?_,?_⟩
  · exact eq.symm ▸ hp
  · exact fun y hy => ⟨pack D (y,u),hy,rfl⟩

def Joins (T : Top I) (first last : I) (A : Top X) :=
  ∀ a b, ∃ γ : I → X, Continuous T A γ ∧ γ first = a ∧ γ last = b

def Exact (T : Top I) (first last : I) (P : Top Y) (A : Top X) (decode : Y → X) :=
  ∀ γ : I → X, Continuous T A γ → ∀ p q, decode p = γ first → decode q = γ last →
    ∃ η : I → Y, Continuous T P η ∧ η first = p ∧ η last = q ∧
      ∀ t, decode (η t) = γ t

/-- A continuous path of directions on the same clock suffices even at
    infinitely many boundary visits. No choice of directions off the two
    endpoints has to be recovered from a prescribed physical pose. -/
theorem both_endpoints {first last : I} (join : Joins T first last S)
    (A : Top X) (D : X → Prop) :
    Exact T first last (bundleTop A S D) A (read D) := by
  intro γ cg p q hp hq
  obtain ⟨u,hu⟩ := representative p
  obtain ⟨v,hv⟩ := representative q
  obtain ⟨δ,cδ,start,finish⟩ := join u v
  refine ⟨fun t => pack D (γ t,δ t),?_,?_,?_,fun _ => rfl⟩
  · exact cont_comp (cont_pair cg cδ) (cont_final (product A S) (pack D))
  · dsimp only; rw [start,← hp]; exact hu
  · dsimp only; rw [finish,← hq]; exact hv

/-- A converse when there is an uncollapsed fiber over a closed point.
    A path over a constant reading must stay in that copy of U. -/
theorem exact_iff_joins {first last : I} (x : X) (outside : ¬ D x)
    (closed : A.IsOpen (fun z => z ≠ x)) :
    Exact T first last (bundleTop A S D) A (read D) ↔ Joins T first last S := by
  constructor
  · intro exactPaths u v
    obtain ⟨η,cη,h0,h1,readout⟩ := exactPaths _ (cont_fixed T A x)
      (pack D (x,u)) (pack D (x,v)) rfl rfl
    let δ := fun t => Classical.choose (representative (η t))
    have at_time (t : I) : pack D (x,δ t) = η t := by
      have e := Classical.choose_spec (representative (η t))
      rw [← readout t]
      exact e
    have unique {a b : U} (eq : pack D (x,a) = pack D (x,b)) : a = b :=
      ((fiber_iff _ _).mp eq).2.resolve_left outside
    refine ⟨δ,?_,unique ((at_time first).trans h0),unique ((at_time last).trans h1)⟩
    intro Z hZ
    let W : Bundle D U → Prop := fun p => ∀ w, p = pack D (x,w) → Z w
    have openW : (bundleTop A S D).IsOpen W := by
      intro p hp
      by_cases px : p.1 = x
      · have h : Z p.2 := hp p.2 (congrArg (pack D) (Prod.ext px rfl))
        refine ⟨_,Z,A.full,hZ,True.intro,h,?_⟩
        intro y w _ hw z eq
        obtain ⟨yx,rel⟩ := (fiber_iff _ _).mp eq
        have wy : w = z := rel.resolve_left (by change y = x at yx; rw [yx]; exact outside)
        exact wy ▸ hw
      · exact ⟨_,_,closed,S.full,px,True.intro,fun y w hy _ z eq =>
          False.elim (hy ((fiber_iff _ _).mp eq).1)⟩
    have e : (fun t => Z (δ t)) = (fun t => W (η t)) := by
      funext t
      apply propext
      exact ⟨fun h w hw => (unique ((at_time t).trans hw)) ▸ h,
        fun h => h _ (at_time t).symm⟩
    rw [e]
    exact cη _ openW
  · exact fun h => both_endpoints h A D

/-! Collapsing the entire section now. The result is the quotient of
    X × U that pinches (D × U) ∪ (X × {u}) to a single point. -/

structure Homeo (A : Top X) (B : Top Y) where
  forth : X → Y
  back : Y → X
  left : ∀ x, back (forth x) = x
  right : ∀ y, forth (back y) = y
  forward : Continuous A B forth
  reverse : Continuous B A back

def Onto (q : X → Y) := ∀ y, ∃ x, q x = y

theorem quotient_map {f : X → Y} {g : X → Z} (A : Top X) (hf : Onto f)
    (h : ∀ x y, f x = f y → g x = g y) :
    ∃ k : Y → Z, (∀ x, k (f x) = g x) ∧
      Continuous (finalTop A f) (finalTop A g) k := by
  let k := fun y => g (Classical.choose (hf y))
  have eq (x : X) : k (f x) = g x := h _ _ (Classical.choose_spec (hf _))
  refine ⟨k,eq,?_⟩
  intro W hW
  change A.IsOpen (fun x => W (k (f x)))
  simp only [eq]
  exact hW

theorem same_quotient {f : X → Y} {g : X → Z} (A : Top X) (hf : Onto f) (hg : Onto g)
    (eq : ∀ x y, f x = f y ↔ g x = g y) :
    Nonempty (Homeo (finalTop A f) (finalTop A g)) := by
  obtain ⟨k,a,hk⟩ := quotient_map A hf (fun x y => (eq x y).mp)
  obtain ⟨l,b,hl⟩ := quotient_map A hg (fun x y => (eq x y).mpr)
  refine ⟨⟨k,l,?_,?_,hk,hl⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    rw [a,b]
  · intro z
    obtain ⟨x,rfl⟩ := hg z
    rw [b,a]

def pin (D : X → Prop) : Setoid X where
  r p q := p = q ∨ (D p ∧ D q)
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · intro p q h; exact h.imp Eq.symm And.symm
    · rintro a b c (rfl|⟨ha,hb⟩) (rfl|⟨hd,hc⟩) <;>
        first | exact Or.inl rfl | exact Or.inr ⟨ha,hb⟩ |
          exact Or.inr ⟨hd,hc⟩ | exact Or.inr ⟨ha,hc⟩

def pinch (D : X → Prop) := Quotient.mk (pin D)

theorem pinch_iff (D : X → Prop) (p q : X) :
    pinch D p = pinch D q ↔ p = q ∨ (D p ∧ D q) :=
  ⟨Quotient.exact (s := pin D) (a := p) (b := q),
   Quotient.sound (s := pin D) (a := p) (b := q)⟩

def standard (D : X → Prop) (u : U) (p : Bundle D U) :=
  p = pack D (read D p,u)

def wedge (D : X → Prop) (u : U) (p : X × U) := D p.1 ∨ p.2 = u

theorem in_section (u : U) (p : X × U) :
    standard D u (pack D p) ↔ wedge D u p := by
  rw [standard,fiber_iff]
  exact ⟨And.right,fun e => ⟨rfl,e⟩⟩

theorem section_kernel (D : X → Prop) (u : U) (p q : X × U) :
    pinch (standard D u) (pack D p) = pinch (standard D u) (pack D q) ↔
    pinch (wedge D u) p = pinch (wedge D u) q := by
  rw [pinch_iff,pinch_iff,in_section,in_section,fiber_iff]
  constructor
  · rintro (⟨e,h|h⟩|w)
    · exact Or.inr ⟨Or.inl h,Or.inl (e ▸ h)⟩
    · exact Or.inl (Prod.ext e h)
    · exact Or.inr w
  · rintro (rfl|w)
    · exact Or.inl ⟨rfl,Or.inr rfl⟩
    · exact Or.inr w

theorem section_quotient (A : Top X) (S : Top U) (D : X → Prop) (u : U) :
    Nonempty (Homeo (finalTop (bundleTop A S D) (pinch (standard D u)))
      (finalTop (product A S) (pinch (wedge D u)))) := by
  apply same_quotient (f := fun p => pinch (standard D u) (pack D p))
    (g := pinch (wedge D u)) (product A S) _ _ (section_kernel D u)
  · intro y
    obtain ⟨p,rfl⟩ := Quotient.exists_rep y
    obtain ⟨q,rfl⟩ := Quotient.exists_rep p
    exact ⟨q,rfl⟩
  · exact fun y => Quotient.exists_rep y

/-! The other endpoint construction in exit_links.md. This is the
    diagonal quotient of a one-ended lifting model with a direction
    space. Only the given fiber orbit condition and the map on directions
    are needed for path lifting. Freeness and recognition as a manifold
    are separate geometric questions. -/

def Departure (T : Top I) (first : I) (B : Top Y) (A : Top X) (r : Y → X) :=
  ∀ γ : I → X, Continuous T A γ → ∀ p, r p = γ first →
    ∃ η : I → Y, Continuous T B η ∧ η first = p ∧ ∀ t, r (η t) = γ t

def diagonal (flip : Y → Y) (turn : U → U) (p q : Y × U) :=
  (flip p.1,turn p.2) = q

abbrev Twisted (flip : Y → Y) (turn : U → U) := Quot (diagonal flip turn)

def foldPair (flip : Y → Y) (turn : U → U) (p : Y × U) : Twisted flip turn :=
  Quot.mk (diagonal flip turn) p

def twistedTop (B : Top Y) (S : Top U) (flip : Y → Y) (turn : U → U) :=
  finalTop (product B S) (foldPair flip turn)

variable {flip : Y → Y} {turn : U → U} {r : Y → X}

def twistedRead (r : Y → X) (inv : ∀ y, r (flip y) = r y) (turn : U → U) :
    Twisted flip turn → X :=
  Quot.lift (fun p : Y × U => r p.1) (by
    intro p q e
    change (flip p.1,turn p.2) = q at e
    cases e
    exact (inv _).symm)

theorem cont_twisted (inv : ∀ y, r (flip y) = r y) (cr : Continuous B A r)
    (turn : U → U) (S : Top U) :
    Continuous (twistedTop B S flip turn) A (twistedRead r inv turn) :=
  fun W h => cont_fst B S _ (cr W h)

theorem fold_onto (flip : Y → Y) (turn : U → U) : Onto (foldPair flip turn) := by
  intro z
  exact Quot.ind (β := fun p => ∃ a, foldPair flip turn a = p)
    (fun a => ⟨a,rfl⟩) z

theorem adjusted_end (inv : ∀ y, r (flip y) = r y)
    (orbit : ∀ y z, r y = r z → y = z ∨ flip y = z)
    (q : Twisted flip turn) (z : Y) (h : twistedRead r inv turn q = r z) :
    ∃ u, foldPair flip turn (z,u) = q := by
  obtain ⟨⟨y,v⟩,rfl⟩ := fold_onto flip turn q
  rcases orbit y z h with rfl|rfl
  · exact ⟨v,rfl⟩
  · refine ⟨turn v,?_⟩
    exact (Quot.sound (r := diagonal flip turn) (a := (y,v))
      (b := (flip y,turn v)) rfl).symm

theorem diagonal_endpoints {first last : I}
    (inv : ∀ y, r (flip y) = r y)
    (orbit : ∀ y z, r y = r z → y = z ∨ flip y = z)
    (start : Departure T first B A r)
    (join : Joins T first last S) (turn : U → U) :
    Exact T first last (twistedTop B S flip turn) A (twistedRead r inv turn) := by
  intro γ cg p q hp hq
  obtain ⟨⟨y,u⟩,rfl⟩ := fold_onto flip turn p
  obtain ⟨α,ca,at0,over⟩ := start γ cg y hp
  obtain ⟨v,eq⟩ := adjusted_end inv orbit q (α last) (hq.trans (over last).symm)
  obtain ⟨β,cb,b0,b1⟩ := join u v
  refine ⟨fun t => foldPair flip turn (α t,β t),?_,?_,?_,over⟩
  · exact cont_comp (cont_pair ca cb) (cont_final _ _)
  · dsimp only
    rw [at0,b0]
  · dsimp only
    rw [b1]
    exact eq

theorem diagonal_section (inv : ∀ y, r (flip y) = r y)
    (turn : U → U) (S : Top U) (u : U) (σ : X → Y)
    (cs : Continuous A B σ) (sec : ∀ x, r (σ x) = x) :
    Continuous A (twistedTop B S flip turn) (fun x => foldPair flip turn (σ x,u)) ∧
    ∀ x, twistedRead r inv turn (foldPair flip turn (σ x,u)) = x :=
  ⟨cont_comp (cont_pair cs (cont_fixed _ S u)) (cont_final _ _),sec⟩

/-! The same quotient handles parameter families. A direction need
    only vary continuously off the collapsed locus. A point-indexed
    open cover of a compact space has a finite subcover. -/

def Compact (S : Top U) := ∀ Q : U → U → Prop,
  (∀ u, S.IsOpen (Q u) ∧ Q u u) → ∃ us : List U, ∀ w, ∃ u ∈ us, Q u w

theorem finite_meet {x : X} {P : U → X → Prop}
    (h : ∀ u, A.IsOpen (P u) ∧ P u x) (us : List U) :
    ∃ R, A.IsOpen R ∧ R x ∧ ∀ y, R y → ∀ u ∈ us, P u y := by
  induction us with
  | nil => exact ⟨_,A.full,True.intro,fun _ _ _ h => False.elim (by simp at h)⟩
  | cons u us ih =>
    obtain ⟨R,o,xr,inside⟩ := ih
    refine ⟨_,A.inter (h u).1 o,⟨(h u).2,xr⟩,?_⟩
    intro y hy v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact hy.1
    · exact inside y hy.2 v mem

theorem tube (compact : Compact S) {W : X × U → Prop}
    (o : (product A S).IsOpen W) {x : X} (h : ∀ u, W (x,u)) :
    ∃ R, A.IsOpen R ∧ R x ∧ ∀ y, R y → ∀ v, W (y,v) := by
  let localBox := fun u => o (x,u) (h u)
  let P := fun u => choose (localBox u)
  let Q := fun u => choose (choose_spec (localBox u))
  have good (u) : A.IsOpen (P u) ∧ S.IsOpen (Q u) ∧ P u x ∧ Q u u ∧
      ∀ y v, P u y → Q u v → W (y,v) := choose_spec (choose_spec (localBox u))
  obtain ⟨us,cover⟩ := compact Q (fun u => ⟨(good u).2.1,(good u).2.2.2.1⟩)
  obtain ⟨R,r,rx,inside⟩ := finite_meet (P := P)
    (fun u => ⟨(good u).1,(good u).2.2.1⟩) us
  refine ⟨R,r,rx,?_⟩
  intro y hy v
  obtain ⟨u,hu,hv⟩ := cover v
  exact (good u).2.2.2.2 y v (inside y hy u hu) hv

def OffBoundary (T : Top I) (S : Top U) (D : X → Prop)
    (γ : I → X) (δ : I → U) := ∀ i, ¬ D (γ i) →
  ∀ N, S.IsOpen N → N (δ i) →
  ∃ R, T.IsOpen R ∧ R i ∧ ∀ j, R j → N (δ j)

/-- Continuity at boundary visits uses compactness of the whole fiber.
    This permits arbitrary oscillation of directions near that locus. -/
theorem family_lift {γ : I → X} {δ : I → U} (compact : Compact S)
    (cg : Continuous T A γ) (cd : OffBoundary T S D γ δ) :
    Continuous T (bundleTop A S D) (fun i => pack D (γ i,δ i)) := by
  intro W o
  apply T.locality
  intro i hi
  by_cases d : D (γ i)
  · have all (u : U) : W (pack D (γ i,u)) := by
      have eq := (fiber_iff (D := D) (γ i,u) (γ i,δ i)).mpr ⟨rfl,Or.inl d⟩
      rw [eq]
      exact hi
    obtain ⟨R,r,h,fits⟩ := tube (A := A) (W := fun p => W (pack D p)) compact o all
    exact ⟨_,cg R r,h,fun j hj => fits _ hj _⟩
  · obtain ⟨P,Q,hP,hQ,hx,hy,inside⟩ := o (γ i,δ i) hi
    obtain ⟨R,r,h,accept⟩ := cd i d Q hQ hy
    exact ⟨_,T.inter (cg P hP) r,⟨hx,h⟩,fun j hj =>
      inside _ _ hj.1 (accept j hj.2)⟩

theorem lift_directions {γ : I → X} {δ : I → U} (closed : A.IsOpen (fun x => ¬ D x))
    (lift : Continuous T (bundleTop A S D) (fun i => pack D (γ i,δ i))) :
    OffBoundary T S D γ δ := by
  intro i di N n h
  let W : Bundle D U → Prop := fun p =>
    ∃ x u, ¬ D x ∧ N u ∧ p = pack D (x,u)
  have lands (x : X) (u : U) : W (pack D (x,u)) → ¬ D x ∧ N u := by
    rintro ⟨y,w,ny,nw,eq⟩
    have hxy : x = y := ((fiber_iff _ _).mp eq).1
    cases hxy
    have hu : u = w := ((fiber_iff _ _).mp eq).2.resolve_left ny
    exact ⟨ny,hu.symm ▸ nw⟩
  have o : (bundleTop A S D).IsOpen W := by
    intro p hp
    obtain ⟨a,b⟩ := lands p.1 p.2 hp
    exact ⟨_,_,closed,n,a,b,fun x u hx hu => ⟨x,u,hx,hu,rfl⟩⟩
  exact ⟨_,lift W o,⟨_,_,di,h,rfl⟩,fun j hj => (lands _ _ hj).2⟩

/-- Arbitrary prescribed values can encode both endpoint families
    and an already chosen lift on part of the parameter space. -/
theorem relative_lift_iff {γ : I → X} (compact : Compact S)
    (closed : A.IsOpen (fun x => ¬ D x)) (cg : Continuous T A γ)
    (P : I → Prop) (ρ : I → Bundle D U) :
    (∃ η, Continuous T (bundleTop A S D) η ∧ (∀ i, read D (η i) = γ i) ∧
      ∀ i, P i → η i = ρ i) ↔
    (∃ δ, OffBoundary T S D γ δ ∧ ∀ i, P i → pack D (γ i,δ i) = ρ i) := by
  constructor
  · rintro ⟨η,cη,h,keep⟩
    let δ := fun i => choose (representative (η i))
    have eq (i : I) : pack D (γ i,δ i) = η i := by
      rw [← h i]
      exact choose_spec (representative (η i))
    have ce : Continuous T (bundleTop A S D) (fun i => pack D (γ i,δ i)) := by
      rw [show (fun i => pack D (γ i,δ i)) = η from funext eq]
      exact cη
    exact ⟨δ,lift_directions closed ce,fun i hi => (eq i).trans (keep i hi)⟩
  · rintro ⟨δ,cd,keep⟩
    exact ⟨_,family_lift compact cg cd,fun _ => rfl,keep⟩

end SectionLinks
