/-!
Conjugacy transfer for research/words/power_decide.md. Prepend ThreePass.lean.
Each reported edge acts by a swap on all marks, and a class function
separates different orbits. A finite list of source/target pairs admits
one common conjugator precisely when each pair lies in one orbit and
the repetition patterns agree. Malnormality keeps this criterion
valid after passing to an ambient group.
-/
namespace OrbitConjugacy

open ThreePass ThreePass.Group

variable {X G H B : Type} [Group G] [Group H]

/-- The equivalence closure of reports, with no symmetry assumption. -/
inductive Orbit (E : X → X → Prop) : X → X → Prop
  | same (i) : Orbit E i i
  | report {i j} : E i j → Orbit E i j
  | flip {i j} : Orbit E i j → Orbit E j i
  | join {i j k} : Orbit E i j → Orbit E j k → Orbit E i k

def Carries (c x y : G) := x*c = c*y

theorem conjugation {c x y : G} : Carries c x y ↔ inv c * x * c = y := by
  constructor
  · intro h
    rw [assoc,h,← assoc,linv,left]
  intro eq
  rw [Carries,← eq,← assoc,← assoc,rinv,left]

theorem stay (x : G) : Carries 1 x x := by rw [Carries,right,left]

theorem Carries.then_do {c d x y z : G} (a : Carries c x y) (b : Carries d y z) :
    Carries (c*d) x z := by
  rw [Carries,← assoc,a,assoc,b,assoc]

theorem Carries.pattern {c x y p q : G} (a : Carries c x y) (b : Carries c p q) :
    x = p ↔ y = q := by
  constructor
  · intro eq
    apply cancel_left (z := c)
    rw [← a,← b,eq]
  intro eq
  apply cancel_right (z := c)
  rw [a,b,eq]

variable {E : X → X → Prop} {m : X → G} {i j k : X}

structure Swap (m : X → G) (c : G) (i j : X) : Prop where
  forward : Carries c (m i) (m j)
  backward : Carries c (m j) (m i)
  other : ∀ x, x ≠ i → x ≠ j → Carries c (m x) (m x)

/-- The out-and-back path exchanges only the endpoints. -/
theorem splice {c d : G} (a : Swap m c i j) (b : Swap m d j k)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : Swap m (c*d*c) i k := by
  constructor
  · exact (a.forward.then_do b.forward).then_do (a.other k (Ne.symm ik) (Ne.symm jk))
  · exact ((a.other k (Ne.symm ik) (Ne.symm jk)).then_do b.backward).then_do a.backward
  intro x xi xk
  by_cases middle : x = j
  · subst x
    exact (a.backward.then_do (b.other i ij ik)).then_do a.forward
  exact ((a.other x xi middle).then_do (b.other x middle xk)).then_do (a.other x xi middle)

def Reports (E : X → X → Prop) (m : X → G) := ∀ i j, E i j → ∃ c, Swap m c i j

theorem endpoint_swap (reports : Reports E m) (path : Orbit E i j) : ∃ c, Swap m c i j := by
  induction path with
  | same => exact ⟨1,stay _,stay _,fun _ _ _ => stay _⟩
  | report edge => exact reports _ _ edge
  | flip _ ih =>
    obtain ⟨c,a⟩ := ih
    exact ⟨c,a.backward,a.forward,fun x xj xi => a.other x xi xj⟩
  | @join i j k _ _ ih jh =>
    by_cases ij : i = j
    · subst j; exact jh
    by_cases jk : j = k
    · subst k; exact ih
    by_cases ik : i = k
    · subst k; exact ⟨1,stay _,stay _,fun _ _ _ => stay _⟩
    obtain ⟨c,a⟩ := ih
    obtain ⟨d,b⟩ := jh
    exact ⟨_,splice a b ij jk ik⟩

def Matches (m : X → G) (ps : List (X × X)) (c : G) :=
  ∀ p ∈ ps, Carries c (m p.1) (m p.2)

def Compatible (E : X → X → Prop) (ps : List (X × X)) :=
  (∀ p ∈ ps, Orbit E p.1 p.2) ∧
  ∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 ↔ p.2 = q.2

/-- Extend one pair at a time. A new swap corrects the new target
    without undoing earlier matches, including duplicate requests. -/
theorem realize (reports : Reports E m) (distinct : ∀ x y, m x = m y → x = y)
    (ps : List (X × X)) (ok : Compatible E ps) :
    ∃ c, Matches m ps c ∧ ∀ x, ∃ y, Orbit E x y ∧ Carries c (m x) (m y) := by
  induction ps with
  | nil => exact ⟨1,by simp [Matches],fun x => ⟨x,.same _,stay _⟩⟩
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨c,done,total⟩ := ih ⟨fun p hp => ok.1 p (List.Mem.tail _ hp),
      fun p hp q hq => ok.2 p (List.Mem.tail _ hp) q (List.Mem.tail _ hq)⟩
    obtain ⟨k,pre,atK⟩ := total i
    have path : Orbit E k j := pre.flip.join (ok.1 _ (List.Mem.head _))
    obtain ⟨d,swap⟩ := endpoint_swap reports path
    refine ⟨c*d,?_,?_⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact atK.then_do swap.forward
      have sameSlot : i = p.1 ↔ j = p.2 := ok.2 _ (List.Mem.head _) p (List.Mem.tail _ tail)
      by_cases eq : j = p.2
      · rw [← eq,← sameSlot.mpr eq]
        exact atK.then_do swap.forward
      have old := done p tail
      have ne : p.2 ≠ k := by
        intro same
        exact eq (sameSlot.mp (distinct _ _ ((atK.pattern old).mpr (congrArg m same.symm))))
      exact old.then_do (swap.other p.2 ne (Ne.symm eq))
    intro x
    obtain ⟨y,xy,step⟩ := total x
    by_cases left : y = k
    · subst y; exact ⟨j,xy.join path,step.then_do swap.forward⟩
    by_cases right : y = j
    · subst y; exact ⟨k,xy.join path.flip,step.then_do swap.backward⟩
    exact ⟨y,xy,step.then_do (swap.other y left right)⟩

/-- A cyclic invariant may be supplied by the orbit abelianization.
    No algorithm for computing its values is required. -/
structure Separates (E : X → X → Prop) (m : X → G) (v : G → B) : Prop where
  cyclic : ∀ x y, v (x*y) = v (y*x)
  separate : ∀ i j, v (m i) = v (m j) → Orbit E i j

variable {v : G → B}

theorem separated (test : Separates E m v) {c : G} (hit : Carries c (m i) (m j)) :
    Orbit E i j := by
  apply test.separate
  have eq := conjugation.mp hit
  rw [← eq,test.cyclic,← assoc,rinv,left]

theorem orbit_iff (reports : Reports E m) (test : Separates E m v) (i j : X) :
    (∃ c, inv c * m i * c = m j) ↔ Orbit E i j := by
  constructor
  · rintro ⟨_,eq⟩
    exact separated test (conjugation.mpr eq)
  intro path
  obtain ⟨c,swap⟩ := endpoint_swap reports path
  exact ⟨c,conjugation.mp swap.forward⟩

theorem simultaneous (reports : Reports E m) (test : Separates E m v)
    (distinct : ∀ x y, m x = m y → x = y) (ps : List (X × X)) :
    (∃ c, Matches m ps c) ↔ Compatible E ps := by
  constructor
  · rintro ⟨c,all⟩
    refine ⟨fun p mem => separated test (all p mem),?_⟩
    intro p a q b
    have pat := (all p a).pattern (all q b)
    exact ⟨fun eq => distinct _ _ (pat.mp (congrArg m eq)),
      fun eq => distinct _ _ (pat.mpr (congrArg m eq))⟩
  intro ok
  obtain ⟨c,hit,_⟩ := realize reports distinct ps ok
  exact ⟨c,hit⟩

/-- Any conjugator outside the image can only return an image element
    to the image if that element is the identity. -/
structure Malnormal (f : G → H) : Prop where
  mul : ∀ x y, f (x*y) = f x * f y
  inj : ∀ x y, f x = f y → x = y
  outside : ∀ c, (∀ d, c ≠ f d) → ∀ x y, Carries c (f x) (f y) → x = 1

variable {f : G → H}

theorem lift_iff (emb : Malnormal f) (c x y : G) :
    Carries (f c) (f x) (f y) ↔ Carries c x y := by
  rw [Carries,← emb.mul,← emb.mul,Carries]
  exact ⟨emb.inj _ _,congrArg f⟩

/-- Malnormal inclusions can be chained, as in the two ambient
    extensions of the power construction. -/
theorem Malnormal.compose {J : Type} [Group J] {g : H → J}
    (outer : Malnormal g) (inner : Malnormal f) : Malnormal (g ∘ f) := by
  refine ⟨fun x y => by simp only [Function.comp_apply,inner.mul,outer.mul],
    fun x y eq => inner.inj x y (outer.inj _ _ eq),?_⟩
  intro c out x y hit
  by_cases inside : ∃ d, c = g d
  · obtain ⟨d,rfl⟩ := inside
    exact inner.outside d (fun t eq => out t (congrArg g eq)) x y
      ((lift_iff outer d _ _).mp hit)
  have eq := outer.outside c (fun d eq => inside ⟨d,eq⟩) (f x) (f y) hit
  have unit : f 1 = 1 := by
    apply cancel_right (z := f 1)
    rw [← inner.mul,left,left]
  exact inner.inj _ _ (eq.trans unit.symm)

/-- One nonidentity source suffices to pull an entire common conjugator
    back into the smaller group. The empty list is automatic. -/
theorem transfer (emb : Malnormal f) (nonzero : ∀ x, m x ≠ 1) (ps : List (X × X)) :
    (∃ c, Matches (f ∘ m) ps c) ↔ ∃ d, Matches m ps d := by
  constructor
  · rintro ⟨c,hit⟩
    cases ps with
    | nil => exact ⟨1,by simp [Matches]⟩
    | cons p ps =>
      have inside : ∃ d, c = f d := by
        apply Classical.byContradiction
        intro no
        exact nonzero p.1 (emb.outside c (fun d eq => no ⟨d,eq⟩)
          (m p.1) (m p.2) (hit p (List.Mem.head _)))
      obtain ⟨d,rfl⟩ := inside
      exact ⟨d,fun q mem => (lift_iff emb _ _ _).mp (hit q mem)⟩
  rintro ⟨d,hit⟩
  exact ⟨f d,fun p mem => (lift_iff emb _ _ _).mpr (hit p mem)⟩

theorem ambient (emb : Malnormal f) (nonzero : ∀ x, m x ≠ 1)
    (reports : Reports E m) (test : Separates E m v)
    (distinct : ∀ x y, m x = m y → x = y) (ps : List (X × X)) :
    (∃ c, Matches (f ∘ m) ps c) ↔ Compatible E ps :=
  (transfer emb nonzero ps).trans (simultaneous reports test distinct ps)

end OrbitConjugacy
