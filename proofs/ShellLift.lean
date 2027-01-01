/-!
Prepend SectionLinks.lean. The suspension transfer works on any clock
whose open subsets admit the explicit schedules below. It does not assume
finitely many visits to the cone point, a path of limiting directions,
a differentiable command, or both-endpoint controllability of the link.
-/
namespace ShellLift
open SectionLinks Classical

variable {I U V W R : Type}
  {T : Top I} {A : Top U} {B : Top V} {C : Top W} {H : Top R}
  {first : I} {f : U → V} {g : V → W}

def On (T : Top I) (A : Top U) (P : I → Prop) (η : I → U) : Prop :=
  ∀ i, P i → ∀ W, A.IsOpen W → W (η i) →
    ∃ N, T.IsOpen N ∧ N i ∧ ∀ j, N j → P j → W (η j)

def Closed (T : Top I) (P : I → Prop) := T.IsOpen (fun i => ¬ P i)

theorem along {P : I → Prop} {η : I → U} {p : I → I}
    (h : On T A P η) (cp : Continuous T T p) (inside : ∀ i, P (p i)) :
    Continuous T A (fun i => η (p i)) := by
  intro W o
  apply T.locality
  intro i hi
  obtain ⟨N,n,mem,sub⟩ := h (p i) (inside i) W o hi
  exact ⟨_,cp N n,mem,fun j hj => sub _ hj (inside j)⟩

theorem agree_on {P : I → Prop} {η ξ : I → U}
    (h : On T A P η) (eq : ∀ i, P i → ξ i = η i) : On T A P ξ := by
  intro i pi W o wi
  rw [eq i pi] at wi
  obtain ⟨N,n,mem,sub⟩ := h i pi W o wi
  exact ⟨N,n,mem,fun j h p => (eq j p).symm ▸ sub j h p⟩

theorem nearby {P : I → Prop} {η : I → U}
    (closed : Closed T P) (h : On T A P η) (i : I)
    {W : U → Prop} (o : A.IsOpen W) (wi : W (η i)) :
    ∃ N, T.IsOpen N ∧ N i ∧ ∀ j, N j → P j → W (η j) := by
  by_cases pi : P i
  · exact h i pi W o wi
  · exact ⟨_,closed,pi,fun _ no yes => False.elim (no yes)⟩

theorem paste {P Q L : I → Prop} {η : I → U}
    (cp : Closed T P) (cq : Closed T Q)
    (cover : ∀ i, L i ↔ P i ∨ Q i)
    (hp : On T A P η) (hq : On T A Q η) : On T A L η := by
  intro i _ W o wi
  obtain ⟨M,m,mi,mw⟩ := nearby cp hp i o wi
  obtain ⟨N,n,ni,nw⟩ := nearby cq hq i o wi
  exact ⟨_,T.inter m n,⟨mi,ni⟩,fun j hj lj =>
    ((cover j).mp lj).elim (mw j hj.1) (nw j hj.2)⟩

/-- Each addition is a closed interval, traversed from one end. It
    intersects the previous work at most at that end. Mapping the full
    clock onto the interval and clamping back are part of the schedule. -/
structure Tile (T : Top I) (first : I) (K L : I → Prop) where
  block : I → Prop
  closed : Closed T block
  cover : ∀ i, L i ↔ K i ∨ block i
  run : I → I
  clamp : I → I
  forward : Continuous T T run
  back : Continuous T T clamp
  inside : ∀ i, block (run i)
  recover : ∀ i, block i → run (clamp i) = i
  overlap : ∀ i, K i → block i → i = run first
  initial : clamp (run first) = first

/-- For the ordinary interval one exhausts each positive component
    outwards from a seed, interleaving the countably many components.
    A skipped stage permits a finite or empty domain. Construction of
    the schedule for real clocks is external to this file. -/
structure Schedule (T : Top I) (first : I) (P : I → Prop) where
  stage : Nat → I → Prop
  start : ∀ i, stage 0 i ↔ i = first ∧ P i
  closed : ∀ n, Closed T (stage n)
  inside : ∀ n i, stage n i → P i
  step : ∀ n, stage n = stage (n+1) ∨ Nonempty (Tile T first (stage n) (stage (n+1)))
  cover : ∀ i, P i → ∃ n N, T.IsOpen N ∧ N i ∧ ∀ j, N j → stage n j

def Clock (T : Top I) (first : I) :=
  ∀ P, T.IsOpen P → Nonempty (Schedule T first P)

def Partial (T : Top I) (A : Top U) (f : U → V) (γ : I → V) (K : I → Prop) :=
  {η : I → U // On T A K η ∧ ∀ i, K i → f (η i) = γ i}

variable {γ : I → V} {P K L : I → Prop}

theorem tile_extend (dep : Departure T first A B f) (onto : Onto f)
    (cg : On T B P γ) (tile : Tile T first K L) (ck : Closed T K)
    (inside : ∀ i, L i → P i) (η : Partial T A f γ K) :
    ∃ δ : Partial T A f γ L, ∀ i, K i → δ.val i = η.val i := by
  have param := along cg tile.forward
    (fun i => inside _ ((tile.cover _).mpr (Or.inr (tile.inside i))))
  let s := tile.run first
  have pick : ∃ u, f u = γ s ∧ (K s → u = η.val s) := by
    by_cases ks : K s
    · exact ⟨_,η.property.2 s ks,fun _ => rfl⟩
    obtain ⟨u,h⟩ := onto (γ s)
    exact ⟨u,h,fun z => False.elim (ks z)⟩
  obtain ⟨u,init,agree⟩ := pick
  obtain ⟨ξ,cξ,at0,over⟩ := dep _ param u init
  let α := fun i => ξ (tile.clamp i)
  let β := fun i => if K i then η.val i else α i
  have left (i) (ki : K i) : β i = η.val i := if_pos ki
  have right (i) (bi : tile.block i) : β i = α i := by
    by_cases ki : K i
    · have e := tile.overlap i ki bi
      rw [left i ki,e]
      dsimp only [α]
      rw [tile.initial,at0,agree (show K (tile.run first) from e ▸ ki)]
    · exact if_neg ki
  have cb : On T A tile.block β := by
    apply agree_on _ right
    intro i _ W o wi
    exact ⟨_,cont_comp tile.back cξ _ o,wi,fun _ h _ => h⟩
  have ct := paste ck tile.closed tile.cover (agree_on η.property.1 left) cb
  refine ⟨⟨β,ct,?_⟩,left⟩
  intro i li
  rcases (tile.cover i).mp li with ki|bi
  · rw [left i ki]
    exact η.property.2 i ki
  · rw [right i bi]
    dsimp only [α]
    exact (over _).trans (congrArg γ (tile.recover i bi))

theorem next_stage (dep : Departure T first A B f) (onto : Onto f)
    (cg : On T B P γ) (S : Schedule T first P)
    (n : Nat) (η : Partial T A f γ (S.stage n)) :
    ∃ δ : Partial T A f γ (S.stage (n+1)), ∀ i, S.stage n i → δ.val i = η.val i := by
  rcases S.step n with eq|tile
  · rw [← eq]
    exact ⟨η,fun _ _ => rfl⟩
  · exact tile_extend dep onto cg (Classical.choice tile) (S.closed n) (S.inside _) η

theorem nested (S : Schedule T first P) {n : Nat} {i : I}
    (h : S.stage n i) : S.stage (n+1) i := by
  rcases S.step n with e|tile
  · exact e ▸ h
  · exact ((Classical.choice tile).cover _).mpr (Or.inl h)

/-- Lift on an open subset. The result is locally continuous at every
    point of P as a map on the ambient clock. Nothing is required of its
    values on the complement. -/
theorem scheduled_lift (dep : Departure T first A B f) (onto : Onto f)
    (cg : On T B P γ) (S : Schedule T first P) (u : U)
    (init : P first → f u = γ first) :
    ∃ δ : I → U, (P first → δ first = u) ∧ (∀ i, P i → f (δ i) = γ i) ∧
      ∀ i, P i → ∀ W, A.IsOpen W → W (δ i) →
        ∃ N, T.IsOpen N ∧ N i ∧ ∀ j, N j → W (δ j) := by
  let initial : Partial T A f γ (S.stage 0) :=
    ⟨fun _ => u,fun _ _ _ _ w => ⟨_,T.full,True.intro,fun _ _ _ => w⟩,by
      intro i h
      have e := (S.start i).mp h
      exact (init (e.1 ▸ e.2)).trans (congrArg γ e.1.symm)⟩
  let seq := Nat.rec (motive := fun n => Partial T A f γ (S.stage n))
    initial (fun n e => choose (next_stage dep onto cg S n e))
  have stable (m n : Nat) (le : m ≤ n) (i : I) (mi : S.stage m i) :
      S.stage n i ∧ (seq n).val i = (seq m).val i := by
    induction le with
    | refl => exact ⟨mi,rfl⟩
    | @step n _ ih =>
      have eq := choose_spec (next_stage dep onto cg S n (seq n))
      exact ⟨nested S ih.1,(eq i ih.1).trans ih.2⟩
  have value (i : I) : ∃ v, ∀ n, S.stage n i → v = (seq n).val i := by
    by_cases pi : P i
    · obtain ⟨m,_,_,ni,inside⟩ := S.cover i pi
      have mi := inside i ni
      refine ⟨(seq m).val i,?_⟩
      intro n h
      rcases Nat.le_total m n with mn|nm
      · exact (stable m n mn i mi).2.symm
      · exact (stable n m nm i h).2
    · exact ⟨u,fun n h => False.elim (pi (S.inside n i h))⟩
  let δ := fun i => choose (value i)
  have agrees (i n) (h : S.stage n i) : δ i = (seq n).val i :=
    choose_spec (value i) n h
  refine ⟨δ,?_,?_,?_⟩
  · intro h
    rw [agrees first Nat.zero ((S.start _).mpr ⟨rfl,h⟩)]
    have base : seq Nat.zero = initial := by rfl
    exact congrArg (fun z : Partial T A f γ (S.stage 0) => z.val first) base
  · intro i pi
    obtain ⟨n,_,_,ni,inside⟩ := S.cover i pi
    have hi := inside i ni
    rw [agrees i n hi]
    exact (seq n).property.2 i hi
  · intro i pi W o wi
    obtain ⟨n,N,op,ni,sub⟩ := S.cover i pi
    have hi := sub i ni
    rw [agrees i n hi] at wi
    obtain ⟨M,om,mi,all⟩ := (seq n).property.1 i hi W o wi
    refine ⟨_,T.inter op om,⟨ni,mi⟩,?_⟩
    intro j h
    rw [agrees j n (sub j h.1)]
    exact all j h.2 (sub j h.1)

/-! Apply the link map over a base, keeping all collapsed fibers
    collapsed. For a cone take the base [0,1] and D = {0}. -/
variable {D : R → Prop}

def cone (D : R → Prop) (f : U → V) : Bundle D U → Bundle D V :=
  Quotient.lift (fun p : R × U => pack D (p.1,f p.2)) (by
    intro p q h
    exact (fiber_iff _ _).mpr ⟨h.1,h.2.imp id (congrArg f)⟩)

theorem map_pack (D : R → Prop) (f : U → V) (r : R) (u : U) :
    cone D f (pack D (r,u)) = pack D (r,f u) := rfl

theorem cont_second (H : Top R) (A : Top U) : Continuous (product H A) A Prod.snd :=
  fun _ o _ p => ⟨_,_,H.full,o,True.intro,p,fun _ _ _ h => h⟩

theorem cont_cone (H : Top R) (D : R → Prop) (cf : Continuous A B f) :
    Continuous (bundleTop H A D) (bundleTop H B D) (cone D f) := by
  intro W o
  have pair := cont_pair (cont_fst H A) (cont_comp (cont_second H A) cf)
  exact pair _ o

theorem onto_cone (D : R → Prop) (onto : Onto f) : Onto (cone D f) := by
  intro y
  obtain ⟨v,hv⟩ := representative y
  obtain ⟨u,rfl⟩ := onto v
  exact ⟨pack D (read D y,u),hv⟩

theorem right_inverse {σ : V → U} (D : R → Prop)
    (sec : ∀ v, f (σ v) = v) (y : Bundle D V) :
    cone D f (cone D σ y) = y := by
  obtain ⟨⟨r,v⟩,rfl⟩ := Quotient.exists_rep y
  change cone D f (cone D σ (pack D (r,v))) = pack D (r,v)
  rw [map_pack,map_pack,sec]

theorem cone_departure (clock : Clock T first) (closed : Closed H D)
    (compact : Compact A) (onto : Onto f) (dep : Departure T first A B f) :
    Departure T first (bundleTop H A D) (bundleTop H B D) (cone D f) := by
  intro α ca p hp
  let r := fun i => read D (α i)
  let y := fun i => choose (representative (α i))
  have eq (i) : pack D (r i,y i) = α i := choose_spec (representative _)
  have cr : Continuous T H r := cont_comp ca (cont_read H B D)
  have cy : Continuous T (bundleTop H B D) (fun i => pack D (r i,y i)) := by
    rw [show (fun i => pack D (r i,y i)) = α from funext eq]
    exact ca
  have od := lift_directions closed cy
  let P := fun i => ¬ D (r i)
  have active : On T B P y := by
    intro i pi W o hi
    obtain ⟨N,n,mem,h⟩ := od i pi W o hi
    exact ⟨N,n,mem,fun j hj _ => h j hj⟩
  obtain ⟨u,hu⟩ := representative p
  have start : pack D (read D p,f u) = pack D (r first,y first) := by
    rw [← map_pack,hu,hp,eq]
  obtain ⟨rad,ang⟩ := (fiber_iff _ _).mp start
  change read D p = r first at rad
  rw [rad] at hu
  have init (hi : P first) : f u = y first := by
    exact ang.resolve_left (show ¬ D (read D p) by rw [rad]; exact hi)
  obtain ⟨sched⟩ := clock P (cr _ closed)
  obtain ⟨δ,h0,lift,smooth⟩ := scheduled_lift dep onto active sched u init
  refine ⟨fun i => pack D (r i,δ i),family_lift compact cr smooth,?_,?_⟩
  · have matchStart : pack D (r first,δ first) = pack D (r first,u) :=
      (fiber_iff _ _).mpr ⟨rfl,Classical.or_iff_not_imp_left.mpr h0⟩
    exact matchStart.trans hu
  · intro i
    have proj : pack D (r i,f (δ i)) = pack D (r i,y i) :=
      (fiber_iff _ _).mpr ⟨rfl,Classical.or_iff_not_imp_left.mpr (lift i)⟩
    exact proj.trans (eq i)

/-- Two cones joined at the equator: the Boolean names the hemisphere.
    A fixed Boolean gives a continuous section through every source pose. -/
def discrete : Top Bool where
  IsOpen _ := True
  full := True.intro
  inter := fun _ _ => True.intro
  locality := fun _ _ => True.intro

def seam (D E : R → Prop) (p : Bundle D U) := E (read D p)

abbrev Susp (D E : R → Prop) (U : Type) :=
  Bundle (seam (U := U) D E) Bool

def suspTop (H : Top R) (A : Top U) (D E : R → Prop) : Top (Susp D E U) :=
  bundleTop (bundleTop H A D) discrete (seam D E)

def decode (D E : R → Prop) (f : U → V) (p : Susp D E U) :=
  cone D f (read (seam D E) p)

theorem cont_decode (H : Top R) (D E : R → Prop) (cf : Continuous A B f) :
    Continuous (suspTop H A D E) (bundleTop H B D) (decode D E f) :=
  cont_comp (a := read (U := Bool) (seam (U := U) D E)) (b := cone D f)
    (cont_read _ _ _) (cont_cone H D cf)

theorem suspension_onto (D E : R → Prop) (onto : Onto f) : Onto (decode D E f) := by
  intro y
  obtain ⟨p,h⟩ := onto_cone D onto y
  exact ⟨pack (seam D E) (p,true),h⟩

theorem suspension_section {σ : V → U} (H : Top R) (D E : R → Prop)
    (cs : Continuous B A σ) (sec : ∀ v, f (σ v) = v) (b : Bool) :
    ∃ s, Continuous (bundleTop H B D) (suspTop H A D E) s ∧
      ∀ y, decode D E f (s y) = y :=
  ⟨_,cont_comp (cont_cone H D cs) (section_map _ discrete (seam D E) b).1,
    right_inverse D sec⟩

theorem departure_comp (a : Departure T first A B f) (b : Departure T first B C g) :
    Departure T first A C (fun x => g (f x)) := by
  intro γ cg p init
  obtain ⟨β,cb,b0,bg⟩ := b γ cg (f p) init
  obtain ⟨α,ca,a0,ab⟩ := a β cb p b0.symm
  exact ⟨α,ca,a0,fun i => (congrArg g (ab i)).trans (bg i)⟩

theorem keep_side (T : Top I) (first : I) (H : Top R) (A : Top U)
    (D E : R → Prop) :
    Departure T first (suspTop H A D E) (bundleTop H A D) (read (seam D E)) := by
  intro γ cg p hp
  obtain ⟨b,h⟩ := representative p
  rw [hp] at h
  exact ⟨_,cont_comp cg (section_map _ discrete (seam D E) b).1,h,fun _ => rfl⟩

theorem suspension_departure (clock : Clock T first) (closed : Closed H D)
    (compact : Compact A) (onto : Onto f) (dep : Departure T first A B f) (E : R → Prop) :
    Departure T first (suspTop H A D E) (bundleTop H B D) (decode D E f) :=
  departure_comp (f := read (U := Bool) (seam (U := U) D E)) (g := cone D f)
    (keep_side _ _ _ _ _ _) (cone_departure clock closed compact onto dep)

/-- A device following paths in the intermediate source with both
    endpoints specified can track any target path from any initial
    pose. A section of the intermediate decoder gives the final choice.
    No section of the visible target is needed. -/
theorem device_transfer {last : I}
    (track : Exact T first last A B f) (onto : Onto f)
    (dep : Departure T first B C g) :
    Departure T first A C (fun p => g (f p)) := by
  apply departure_comp _ dep
  intro γ cg p hp
  obtain ⟨q,hq⟩ := onto (γ last)
  obtain ⟨η,ce,start,_,over⟩ := track γ cg p q hp hq
  exact ⟨η,ce,start,over⟩



/-- Recover a continuous link lift by restriction to any
    noncollapsed radius. Works for arbitrary parameter spaces. -/
theorem pull_slice {r : R} (outside : ¬ D r) (closed : Closed H D)
    {η : I → Bundle D U} {γ : I → V}
    (cη : Continuous T (bundleTop H A D) η)
    (over : ∀ i, cone D f (η i) = pack D (r,γ i)) :
    ∃ δ, Continuous T A δ ∧ (∀ i, pack D (r,δ i) = η i) ∧ ∀ i, f (δ i) = γ i := by
  let δ := fun i => choose (representative (η i))
  have rho (i) : pack D (read D (η i),δ i) = η i := choose_spec (representative _)
  have proj (i) : pack D (read D (η i),f (δ i)) = pack D (r,γ i) := by
    rw [← map_pack,rho]
    exact over i
  have rad (i) : read D (η i) = r := ((fiber_iff _ _).mp (proj i)).1
  have ei (i) : pack D (r,δ i) = η i := by rw [← rad i]; exact rho i
  have direct : Continuous T (bundleTop H A D) (fun i => pack D (r,δ i)) := by
    rw [show (fun i => pack D (r,δ i)) = η from funext ei]
    exact cη
  have smooth := lift_directions (γ := fun _ => r) (δ := δ) closed direct
  refine ⟨δ,?_,ei,?_⟩
  · intro W o
    apply T.locality
    exact fun i hi => smooth i outside W o hi
  · intro i
    have h : pack D (r,f (δ i)) = pack D (r,γ i) := by rw [← map_pack,ei]; exact over i
    exact ((fiber_iff _ _).mp h).2.resolve_left outside

theorem section_iff {r : R} (outside : ¬ D r) (closed : Closed H D) (E : R → Prop) :
    (∃ s, Continuous (bundleTop H B D) (suspTop H A D E) s ∧
      ∀ y, decode D E f (s y) = y) ↔ (∃ σ, Continuous B A σ ∧ ∀ v, f (σ v) = v) := by
  constructor
  · rintro ⟨s,c,inv⟩
    have slice : Continuous B (bundleTop H B D) (fun v => pack D (r,v)) :=
      cont_comp (cont_pair (cont_fixed B H r) (cont_id B)) (cont_final _ _)
    have smooth := cont_comp (cont_comp slice c) (cont_read _ _ _)
    obtain ⟨σ,h,_,e⟩ := pull_slice (f := f) (γ := id) outside closed smooth
      (fun v => inv (pack D (r,v)))
    exact ⟨σ,h,e⟩
  · rintro ⟨σ,c,h⟩
    exact suspension_section H D E c h true

/-- At any noncollapsed radius, prescribed starts in a cone recover
    prescribed starts on the link itself, with no schedule hypothesis. -/
theorem cone_reflect {r : R} (outside : ¬ D r) (closed : Closed H D)
    (dep : Departure T first (bundleTop H A D) (bundleTop H B D) (cone D f)) :
    Departure T first A B f := by
  intro γ cg u hu
  have cv : Continuous T (bundleTop H B D) (fun i => pack D (r,γ i)) :=
    cont_comp (cont_pair (cont_fixed T H r) cg) (cont_final _ _)
  obtain ⟨η,cη,at0,over⟩ := dep _ cv (pack D (r,u)) (by rw [map_pack,hu])
  obtain ⟨δ,cd,eq,proj⟩ := pull_slice (γ := γ) outside closed cη over
  exact ⟨δ,cd,((fiber_iff _ _).mp ((eq first).trans at0)).2.resolve_left outside,proj⟩

theorem suspension_iff {r : R} (outside : ¬ D r) (clock : Clock T first)
    (closed : Closed H D) (compact : Compact A) (onto : Onto f) (E : R → Prop) :
    Departure T first (suspTop H A D E) (bundleTop H B D) (decode D E f) ↔
      Departure T first A B f := by
  refine ⟨?_,fun dep => suspension_departure clock closed compact onto dep E⟩
  intro dep
  apply cone_reflect outside closed
  intro γ cg p hp
  obtain ⟨η,cη,h0,e⟩ := dep γ cg (pack (seam D E) (p,true)) hp
  exact ⟨_,cont_comp cη (cont_read _ _ _),congrArg (read (seam D E)) h0,e⟩

/-- The unmodified suspension does not provide two-ended control.
    Even a constant reading away from the seam would let a lift
    switch between the two discrete hemispheres. -/
theorem two_ends_fail {last : I} {E : R → Prop} (r : R) (away : ¬ E r)
    (closed : Closed H E) (u : U) (gap : ¬ Joins T first last discrete) :
    ¬ Exact T first last (suspTop H A D E) (bundleTop H B D) (decode D E f) := by
  intro track
  apply gap
  intro b c
  let p := pack D (r,u)
  obtain ⟨η,cη,h0,h1,over⟩ := track _ (cont_fixed T _ (pack D (r,f u)))
    (pack (seam D E) (p,b)) (pack (seam D E) (p,c)) rfl rfl
  let q := fun i => read (seam (U := U) D E) (η i)
  let δ := fun i => choose (representative (η i))
  have eq (i) : pack (seam D E) (q i,δ i) = η i := choose_spec (representative _)
  have out (i) : ¬ seam D E (q i) := by
    obtain ⟨v,hv⟩ := representative (q i)
    have e : pack D (read D (q i),f v) = pack D (r,f u) := by
      rw [← map_pack,hv]
      exact over i
    have h : read D (q i) = r := ((fiber_iff _ _).mp e).1
    unfold seam
    rw [h]
    exact away
  have cδ : Continuous T (suspTop H A D E) (fun i => pack (seam D E) (q i,δ i)) := by
    rw [show (fun i => pack (seam D E) (q i,δ i)) = η from funext eq]
    exact cη
  have cs : Closed (bundleTop H A D) (seam D E) := cont_read H A D _ closed
  have smooth := lift_directions (γ := q) (δ := δ) cs cδ
  refine ⟨δ,?_,((fiber_iff _ _).mp ((eq first).trans h0)).2.resolve_left (out first),
    ((fiber_iff _ _).mp ((eq last).trans h1)).2.resolve_left (out last)⟩
  intro W o
  apply T.locality
  exact fun i hi => smooth i (out i) W o hi

/-! Clipping the real part of a unit phase. Scalar lists exactly the
    ordered arithmetic laws used here. Think of q as 1/4, q+q as 1/2,
    d as |D| and h as the square of the requested height. -/

class Scalar (R : Type) [OfNat R 1] extends LE R, Add R, Sub R, Neg R, Mul R, Div R,
    OfNat R 0 where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  compare : ∀ a b : R, a ≤ b ∨ b ≤ a
  unit : (0 : R) ≤ 1
  add_up : ∀ {a b : R}, a ≤ b → ∀ c, c+a ≤ c+b
  mul_up : ∀ {a b c : R}, 0 ≤ c → a ≤ b → c*a ≤ c*b
  mul_symm : ∀ a b : R, a*b = b*a
  mul_neg_one : ∀ a : R, a * -1 = -a
  mul_one : ∀ a : R, a*1 = a
  mul_zero : ∀ a : R, a*0 = 0
  reverse : ∀ {a b : R}, a ≤ b → -b ≤ -a
  add_zero : ∀ a : R, a+0 = a
  undo : ∀ a b : R, (a+b)+ -b = a
  adj_sub : ∀ a b c : R, a-b ≤ c ↔ a ≤ b+c
  adj_div : ∀ {a b d : R}, 0 ≤ d → d ≠ 0 → (a/d ≤ b ↔ a ≤ d*b)

open Scalar
variable [OfNat R 1] [Scalar R]

noncomputable def high (u v : R) := if u ≤ v then v else u
noncomputable def low (u v : R) := if u ≤ v then u else v

def Pos (u : R) := 0 ≤ u ∧ u ≠ 0
def UnitCos (u : R) := -1 ≤ u ∧ u ≤ 1
def energy (q d c : R) := (q+q) + d*c
noncomputable def floorAt (q initial h : R) := high (q*h) (low initial q)
noncomputable def Feasible (q a h : R) := high q a * h ≤ a

variable {q d m a h c b : R}

theorem above (a b : R) : a ≤ high a b ∧ b ≤ high a b := by
  unfold high
  split
  · rename_i h; exact ⟨h,refl _⟩
  · rename_i h; exact ⟨refl _,(compare a b).resolve_left h⟩

theorem high_bound (x : a ≤ c) (y : b ≤ c) : high a b ≤ c := by
  unfold high
  split
  · exact y
  · exact x

theorem below (a b : R) : low a b ≤ a ∧ low a b ≤ b := by
  unfold low
  split
  · rename_i h; exact ⟨refl _,h⟩
  · rename_i h; exact ⟨(compare a b).resolve_left h,refl _⟩

theorem positive_up (ha : Pos a) (e : a ≤ b) : Pos b := by
  refine ⟨trans ha.1 e,?_⟩
  intro eq
  rw [eq] at e
  exact ha.2 (antisymm e ha.1)

theorem height_iff (ha : 0 ≤ a) (hh : 0 ≤ h) (bounded : h ≤ 1) :
    Feasible q a h ↔ q*h ≤ a := by
  constructor
  · intro ok
    have step := mul_up hh (above q a).1
    rw [mul_symm h q,mul_symm h (high q a)] at step
    exact trans step ok
  · intro ok
    unfold Feasible high
    split
    · have step := mul_up ha bounded
      rw [mul_one] at step
      exact step
    · exact ok

theorem floor_bounds (hq : Pos q) (ha : Pos a) (bounded : h ≤ 1) :
    Pos (floorAt q a h) ∧ floorAt q a h ≤ q := by
  have pos : Pos (low a q) := by
    unfold low
    split
    · exact ha
    · exact hq
  have small := mul_up hq.1 bounded
  rw [mul_one] at small
  exact ⟨positive_up pos (above _ _).2,high_bound small (below _ _).2⟩

theorem starts_feasible (ha : Pos a) (hh : 0 ≤ h) (bounded : h ≤ 1)
    (ok : Feasible q a h) : floorAt q a h ≤ a :=
  high_bound ((height_iff ha.1 hh bounded).mp ok) (below _ _).1

theorem enough {initial : R} (hq : Pos q) (ha : Pos initial)
    (hh : 0 ≤ h) (bounded : h ≤ 1) (ok : floorAt q initial h ≤ a) :
    Pos a ∧ Feasible q a h := by
  have pos := positive_up (floor_bounds hq ha bounded).1 ok
  exact ⟨pos,(height_iff pos.1 hh bounded).mpr (trans (above _ _).1 ok)⟩

theorem free_zone (hd : 0 ≤ d) (small : d ≤ q) (valid : UnitCos c) :
    q ≤ energy q d c := by
  have step : q * -1 ≤ d * -1 := by
    rw [mul_neg_one,mul_neg_one]
    exact reverse small
  have e := add_up (trans step (mul_up hd valid.1)) (q+q)
  rw [mul_neg_one,undo] at e
  exact e

def threshold (q d m : R) := (m - (q+q)) / d

/-- Clipping the absolute angle to a symmetric interval increases
    its cosine to this maximum. Thus no principal argument is needed. -/
noncomputable def clip (q d m c : R) := high c (threshold q d m)

theorem threshold_iff (hd : Pos d) :
    threshold q d m ≤ c ↔ m ≤ energy q d c := by
  rw [threshold,adj_div hd.1 hd.2,adj_sub]
  rfl

theorem threshold_nonpositive (hq : Pos q) (hd : Pos d) (upper : m ≤ q) :
    threshold q d m ≤ 0 := by
  rw [threshold_iff hd,energy,mul_zero,add_zero]
  have e := add_up hq.1 q
  rw [add_zero] at e
  exact trans upper e

theorem clip_bounds (hq : Pos q) (hd : Pos d) (upper : m ≤ q)
    (valid : UnitCos c) :
    UnitCos (clip q d m c) ∧ m ≤ energy q d (clip q d m c) := by
  have h := above c (threshold q d m)
  exact ⟨⟨trans valid.1 h.1,high_bound valid.2
    (trans (threshold_nonpositive hq hd upper) unit)⟩,(threshold_iff hd).mp h.2⟩

theorem clip_fixed (hd : Pos d) :
    clip q d m c = c ↔ m ≤ energy q d c := by
  rw [← threshold_iff hd]
  exact ⟨fun e => e ▸ (show threshold q d m ≤ clip q d m c from (above _ _).2),
    fun h => antisymm (high_bound (refl _) h) (above _ _).1⟩

theorem clip_start (hq : Pos q) (zone : q ≤ d) (initial : Pos (energy q d c))
    (hh : 0 ≤ h) (hb : h ≤ 1) (ok : Feasible q (energy q d c) h) :
    clip q d (floorAt q (energy q d c) h) c = c :=
  (clip_fixed (positive_up hq zone)).mpr (starts_feasible initial hh hb ok)

/-- On the complementary open set no control is required. Any
    extension of the prescribed cosine works there. -/
theorem clip_safe {initial : R} (hq : Pos q) (initialPos : Pos initial)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hb : h ≤ 1)
    (seed : UnitCos b) (valid : UnitCos c)
    (rule : q ≤ d → c = clip q d (floorAt q initial h) b) :
    Pos (energy q d c) ∧ Feasible q (energy q d c) h := by
  apply enough hq initialPos hh hb
  have small := (floor_bounds hq initialPos hb).2
  rcases compare q d with zone|free
  · rw [rule zone]
    exact (clip_bounds hq (positive_up hq zone) small seed).2
  · exact trans small (free_zone hd free valid)

def ClosedRays (H : Top R) :=
  ∀ b : R, Closed H (fun x => x ≤ b) ∧ Closed H (fun x => b ≤ x)

omit [OfNat R 1] [Scalar R] in
theorem closed_on {V : R → Prop} {η : I → R}
    (ck : Closed T K) (cont : On T H K η) (cv : Closed H V) :
    Closed T (fun i => K i ∧ V (η i)) := by
  apply T.locality
  intro i out
  by_cases ki : K i
  · obtain ⟨N,n,ni,inside⟩ := cont i ki _ cv (fun e => out ⟨ki,e⟩)
    exact ⟨N,n,ni,fun j nj h => inside j nj h.1 h.2⟩
  exact ⟨_,ck,ki,fun _ h e => h e.1⟩

theorem high_cont {η : I → R} (ck : Closed T K) (ord : ClosedRays H)
    (cont : On T H K η) (b : R) :
    On T H K (fun i => high b (η i)) := by
  have lower := closed_on ck cont (ord b).1
  have upper := closed_on ck cont (ord b).2
  refine paste lower upper ?_ ?_ ?_
  · intro i
    constructor
    · intro ki
      exact (compare (η i) b).imp (fun h => ⟨ki,h⟩) (fun h => ⟨ki,h⟩)
    · exact fun h => h.elim And.left And.left
  · apply agree_on (η := fun _ => b)
    · exact fun _ _ _ _ h => ⟨_,T.full,True.intro,fun _ _ _ => h⟩
    · exact fun i h => antisymm (high_bound (refl _) h.2) (above _ _).1
  · apply agree_on (η := η)
    · exact fun i ki W o h => by
        obtain ⟨N,n,ni,sub⟩ := cont i ki.1 W o h
        exact ⟨N,n,ni,fun j hj e => sub j hj e.1⟩
    · exact fun i h => antisymm (high_bound h.2 (refl _)) (above _ _).2

theorem clip_cont {d m : I → R} (q seed : R) (ord : ClosedRays H)
    (ck : Closed T K) (cont : On T H K (fun i => threshold q (d i) (m i))) :
    On T H K (fun i => clip q (d i) (m i) seed) :=
  high_cont ck ord cont seed

/-! Polynomial certificates before division. Int represents numerators
    after clearing common denominators. The equations check signs and
    factors of two without any square root or trigonometric operations. -/

def square (x : Int) := x*x
def norm (x y : Int) := square x + square y
def twice (x : Int) := x+x
def realSq (x y : Int) := square x - square y
def imagSq (x y : Int) := twice (x*y)

theorem norm_product (x y u v : Int) :
    norm (x*u-y*v) (x*v+y*u) = norm x y * norm u v := by
  simp only [norm,square,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem hopf_norm (x y u v : Int) :
    square (norm x y - norm u v) +
    norm (twice (x*u+y*v)) (twice (y*u-x*v)) =
    square (norm x y + norm u v) := by
  simp only [norm,square,twice,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem inner_amplitude (x y u v : Int) :
    norm (realSq x y + realSq u v) (imagSq x y + imagSq u v) =
    square (norm x y - norm u v) + square (twice (x*u+y*v)) := by
  simp only [realSq,imagSq,norm,square,twice,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem outer_amplitude (x y u v c s : Int) :
    twice (norm (x*s+y*c) (u*c-v*s)) =
    (norm x y + norm u v)*norm c s +
    ((realSq u v-realSq x y)*realSq c s - (imagSq u v-imagSq x y)*imagSq c s) := by
  simp only [realSq,imagSq,norm,square,twice,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem hopf_invariant (x y u v c s : Int) :
    let a := x*c-y*s
    let b := x*s+y*c
    let d := u*c-v*s
    let e := u*s+v*c
    norm a b - norm d e = norm c s * (norm x y - norm u v) ∧
    twice (a*d+b*e) = norm c s * twice (x*u+y*v) ∧
    twice (b*d-a*e) = norm c s * twice (y*u-x*v) := by
  simp only [norm,square,twice,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem phase_squared (x y u v c s : Int) :
    let a := x*c-y*s
    let b := x*s+y*c
    let d := u*c-v*s
    let e := u*s+v*c
    let re := realSq x y + realSq u v
    let im := imagSq x y + imagSq u v
    realSq a b + realSq d e = realSq c s * re - imagSq c s * im ∧
    imagSq a b + imagSq d e = imagSq c s * re + realSq c s * im := by
  simp only [realSq,imagSq,square,twice,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- Turning by a quarter turn exchanges the two complementary squared
    amplitudes. One of them is at least half of the total. -/
theorem quarter_turn (x y u v c s : Int) :
    let a := norm (x*s+y*c) (u*c-v*s)
    let b := norm (x*c-y*s) (u*s+v*c)
    let m := (norm x y + norm u v)*norm c s
    a+b = m ∧ (m ≤ twice a ∨ m ≤ twice b) := by
  have h := norm_product x y c s
  have g := norm_product u v c s
  simp only [norm,square,twice,Int.add_mul] at *
  omega

end ShellLift
