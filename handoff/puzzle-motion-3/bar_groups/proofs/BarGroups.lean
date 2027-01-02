-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
Cosets that meet in pairs, machines whose places are cosets, and closed plays that split.

Part 1. A group with commuting idempotent endomorphisms (retractions). Cosets of their images
that meet in pairs have a common element (`pairs_suffice`). It is the only one when the retractions
together kill everything (`only_one`).
Part 2. Letters with generators, one part for each letter, and rules on pairs of parts only. The legal
poses are exactly the cubes of the cover (`poses_are_cubes`, `cube_legal`), and a step leads from a cube
to a face or back (`step_is_face`), where the two faces on the two sides are different (`sides_differ`).
Part 3. Parts that each stand at one place. A list of steps that can be played twice in a row is closed
(`twice_closed`, `rounds_closed`), and when two lists without a common part together are closed,
each of them is (`split_closed`).
-/
namespace BarGroups

/-- A group, written out. -/
structure Grp (Q : Type) where
  mul : Q → Q → Q
  one : Q
  inv : Q → Q
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Commuting idempotent endomorphisms, one for each index. -/
structure Retractions {Q : Type} (G : Grp Q) (I : Type) where
  r : I → Q → Q
  hom : ∀ i a b, r i (G.mul a b) = G.mul (r i a) (r i b)
  idem : ∀ i a, r i (r i a) = r i a
  comm : ∀ i j a, r i (r j a) = r j (r i a)

variable {Q I : Type} {G : Grp Q}

theorem Grp.cancel (G : Grp Q) {a b c : Q} (h : G.mul a b = G.mul a c) : b = c := by
  have := congrArg (G.mul (G.inv a)) h
  rwa [← G.assoc, ← G.assoc, G.inv_mul, G.one_mul, G.one_mul] at this

namespace Retractions
variable (R : Retractions G I)

theorem map_one (i : I) : R.r i G.one = G.one := by
  apply G.cancel (a := R.r i G.one)
  rw [← R.hom, G.one_mul, G.mul_one]

theorem map_inv (i : I) (a : Q) : R.r i (G.inv a) = G.inv (R.r i a) := by
  apply G.cancel (a := R.r i a)
  rw [← R.hom, G.mul_inv, G.mul_inv, R.map_one]

/-- `x` lies in the coset of `c` for the image of retraction `i`. -/
def In (i : I) (c x : Q) : Prop := ∃ y, x = G.mul c (R.r i y)

/-- Projection onto this coset. -/
def proj (i : I) (c x : Q) : Q := G.mul c (G.mul (G.inv (R.r i c)) (R.r i x))

theorem proj_in (i : I) (c x : Q) : R.In i c (R.proj i c x) :=
  ⟨G.mul (G.inv c) x, by rw [R.hom, R.map_inv]; rfl⟩

theorem proj_fix {i : I} {c x : Q} (h : R.In i c x) : R.proj i c x = x := by
  obtain ⟨y, rfl⟩ := h
  unfold proj
  rw [R.hom, R.idem, ← G.assoc (G.inv _), G.inv_mul, G.one_mul]

/-- The projection is the retraction moved to any point of the coset. -/
theorem proj_at {i : I} {c p : Q} (h : R.In i c p) (x : Q) :
    R.proj i c x = G.mul p (R.r i (G.mul (G.inv p) x)) := by
  obtain ⟨y, rfl⟩ := h
  unfold proj
  have e : R.r i (G.mul (G.inv (G.mul c (R.r i y))) x)
      = G.mul (G.inv (R.r i y)) (G.mul (G.inv (R.r i c)) (R.r i x)) := by
    rw [R.hom, R.map_inv, R.hom, R.idem]
    apply G.cancel (a := G.mul (R.r i c) (R.r i y))
    rw [← G.assoc, G.mul_inv, G.one_mul, G.assoc, ← G.assoc (R.r i y), G.mul_inv, G.one_mul,
      ← G.assoc, G.mul_inv, G.one_mul]
  rw [e, G.assoc, ← G.assoc (R.r i y), G.mul_inv, G.one_mul]

/-- Two cosets that meet have commuting projections. -/
theorem proj_comm {i j : I} {c d p : Q} (hi : R.In i c p) (hj : R.In j d p) (x : Q) :
    R.proj i c (R.proj j d x) = R.proj j d (R.proj i c x) := by
  rw [R.proj_at hi, R.proj_at hj, R.proj_at hj, R.proj_at hi]
  rw [← G.assoc (G.inv p), G.inv_mul, G.one_mul, ← G.assoc (G.inv p), G.inv_mul, G.one_mul, R.comm]

/-- **Cosets that meet in pairs have a common element.** -/
theorem pairs_suffice (L : List (I × Q))
    (h : ∀ a, a ∈ L → ∀ b, b ∈ L → ∃ p, R.In a.1 a.2 p ∧ R.In b.1 b.2 p) :
    ∃ p, ∀ a, a ∈ L → R.In a.1 a.2 p := by
  suffices H : ∀ L : List (I × Q),
      (∀ a, a ∈ L → ∀ b, b ∈ L → ∃ p, R.In a.1 a.2 p ∧ R.In b.1 b.2 p) →
      ∀ x, ∀ a, a ∈ L → R.In a.1 a.2 (L.foldr (fun a y => R.proj a.1 a.2 y) x) from
    ⟨_, H L h G.one⟩
  intro L
  induction L with
  | nil => intro _ _ a ha; cases ha
  | cons b L ih =>
    intro h x a ha
    have hL := ih (fun a ha c hc => h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)) x
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact R.proj_in _ _ _
    · obtain ⟨p, hb, hp⟩ := h b (List.mem_cons_self _ _) a (List.mem_cons_of_mem _ ha)
      have e := R.proj_comm hb hp (L.foldr (fun a y => R.proj a.1 a.2 y) x)
      rw [R.proj_fix (hL a ha)] at e
      rw [e]
      exact R.proj_in _ _ _

/-- What all retractions of a list together do. -/
def all (L : List I) (x : Q) : Q := L.foldr (fun i y => R.r i y) x

theorem all_hom (L : List I) (a b : Q) : R.all L (G.mul a b) = G.mul (R.all L a) (R.all L b) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [all, List.foldr_cons] at ih ⊢; rw [ih, R.hom]

/-- **The common element is unique** when the retractions together send everything to one. -/
theorem only_one (L : List (I × Q)) (kill : ∀ x, R.all (L.map (·.1)) x = G.one) {p q : Q}
    (hp : ∀ a, a ∈ L → R.In a.1 a.2 p) (hq : ∀ a, a ∈ L → R.In a.1 a.2 q) : p = q := by
  have fix : ∀ a, a ∈ L → R.r a.1 (G.mul (G.inv p) q) = G.mul (G.inv p) q := by
    intro a ha
    have h := R.proj_at (hp a ha) q
    rw [R.proj_fix (hq a ha)] at h
    apply G.cancel (a := p)
    rw [← h, ← G.assoc, G.mul_inv, G.one_mul]
  have : ∀ M : List (I × Q), (∀ a, a ∈ M → a ∈ L) →
      R.all (M.map (·.1)) (G.mul (G.inv p) q) = G.mul (G.inv p) q := by
    intro M
    induction M with
    | nil => intro _; rfl
    | cons b M ih =>
      intro hM
      have := ih (fun a ha => hM a (List.mem_cons_of_mem _ ha))
      simp only [all, List.map_cons, List.foldr_cons] at this ⊢
      rw [this, fix b (hM b (List.mem_cons_self _ _))]
  have e := this L (fun _ h => h)
  rw [kill] at e
  apply G.cancel (a := G.inv p)
  rw [G.inv_mul, e]

end Retractions

/-! ### Machines whose places are cosets -/

/-- A group with a generator for every letter and a retraction for every set of letters. -/
structure Letters (G : Grp Q) (V : Type) where
  r : (V → Bool) → Q → Q
  hom : ∀ S a b, r S (G.mul a b) = G.mul (r S a) (r S b)
  meet : ∀ S T a, r S (r T a) = r (fun v => S v && T v) a
  none : ∀ a, r (fun _ => false) a = G.one
  whole : ∀ a, r (fun _ => true) a = a
  gen : V → Q
  keep : ∀ S v, S v = true → r S (gen v) = gen v
  kill : ∀ S v, S v = false → r S (gen v) = G.one

namespace Letters
variable {V : Type} (E : Letters G V)

/-- The retractions commute. -/
def toR : Retractions G (V → Bool) where
  r := E.r
  hom := E.hom
  idem := fun S a => by rw [E.meet]; congr 1; funext v; exact Bool.and_self _
  comm := fun S T a => by rw [E.meet, E.meet]; congr 1; funext v; exact Bool.and_comm _ _

/-- The set of letters that lie in all sets of a list. -/
def inter : List (V → Bool) → V → Bool
  | [] => fun _ => true
  | S :: L => fun v => S v && inter L v

theorem all_eq (L : List (V → Bool)) (S : V → Bool) (x : Q) :
    E.toR.all L (E.r S x) = E.r (fun v => inter L v && S v) x := by
  induction L with
  | nil => show E.r S x = _; congr 1
  | cons T L ih =>
    show E.r T (E.toR.all L (E.r S x)) = _
    rw [ih, E.meet]; congr 1; funext v; exact (Bool.and_assoc _ _ _).symm

theorem inter_false {L : List (V → Bool)} {S : V → Bool} {v : V} (h : S ∈ L) (e : S v = false) :
    inter L v = false := by
  induction L with
  | nil => cases h
  | cons T L ih =>
    show (T v && inter L v) = false
    rcases List.mem_cons.mp h with rfl | h
    · rw [e]; rfl
    · rw [ih h]; exact Bool.and_false _

/-- Sets without a common letter: together their retractions send everything to one. -/
theorem all_kill {L : List (V → Bool)} (h : ∀ v, ∃ S, S ∈ L ∧ S v = false) (ne : L ≠ []) (x : Q) :
    E.toR.all L x = G.one := by
  cases L with
  | nil => exact absurd rfl ne
  | cons T L =>
    have : ∀ M : List (V → Bool), M ≠ [] → ∃ S, E.toR.all M x = E.r S x ∧ S = inter M := by
      intro M
      induction M with
      | nil => exact fun h => absurd rfl h
      | cons A M ih =>
        intro _
        cases M with
        | nil => exact ⟨inter [A], by show E.r A x = _; congr 1; funext v; exact (Bool.and_true _).symm, rfl⟩
        | cons B M =>
          obtain ⟨S, e, rfl⟩ := ih (by intro h; cases h)
          refine ⟨inter (A :: B :: M), ?_, rfl⟩
          show E.r A (E.toR.all (B :: M) x) = _
          rw [e, E.meet]; rfl
    obtain ⟨S, e, rfl⟩ := this _ ne
    rw [e, ← E.none x]; congr 1; funext v
    obtain ⟨S, hS, hv⟩ := h v
    exact inter_false hS hv

variable [DecidableEq V] (joined : V → V → Bool)

/-- A place of a part is a coset, given by one of its elements: a wall or a region. -/
structure Spot (Q : Type) where
  wall : Bool
  rep : Q

/-- The letters that do not leave the place `s` of part `v`: the letters joined to `v` along a wall, and
all letters except `v` inside a region. -/
def span (v : V) (s : Spot Q) : V → Bool := fun u => if s.wall then joined v u else !decide (u = v)

/-- `x` belongs to the place `s` of part `v`. -/
def At (v : V) (s : Spot Q) (x : Q) : Prop := E.toR.In (span joined v s) s.rep x

/-- The rules. Each of them concerns two parts. -/
def Legal (p : V → Spot Q) : Prop := ∀ u v, u ≠ v →
  ((p u).wall = true → (p v).wall = true → joined u v = true) ∧
  ∃ x, E.At joined u (p u) x ∧ E.At joined v (p v) x

omit [DecidableEq V] in
theorem in_self (S : V → Bool) (c : Q) : E.toR.In S c c := ⟨G.one, by rw [E.toR.map_one, G.mul_one]⟩

theorem span_self (loops : ∀ v, joined v v = false) (v : V) (s : Spot Q) : span joined v s v = false := by
  unfold span
  cases s.wall with
  | true => exact loops v
  | false => simp

/-- **Every legal pose is one cube.** The places of a legal pose have exactly one common element. Together
with the set of parts that stand at walls, which are joined in pairs, it names a cube of the cover. -/
theorem poses_are_cubes (loops : ∀ v, joined v v = false) (vs : List V) (full : ∀ v, v ∈ vs)
    {p : V → Spot Q} (h : E.Legal joined p) :
    ∃ q, (∀ v, E.At joined v (p v) q) ∧ ∀ q', (∀ v, E.At joined v (p v) q') → q' = q := by
  let L : List ((V → Bool) × Q) := vs.map fun v => (span joined v (p v), (p v).rep)
  have inL : ∀ v, (span joined v (p v), (p v).rep) ∈ L := fun v => List.mem_map.mpr ⟨v, full v, rfl⟩
  obtain ⟨q, hq⟩ := E.toR.pairs_suffice L (by
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    by_cases e : u = v
    · subst e; exact ⟨_, E.in_self _ _, E.in_self _ _⟩
    · exact (h u v e).2)
  refine ⟨q, fun v => hq _ (inL v), fun q' hq' => ?_⟩
  by_cases ne : vs = []
  · -- no letters: every element is one
    have one : ∀ x : Q, x = G.one := by
      intro x
      have a : E.r (fun _ => false) x = E.r (fun _ => true) x := by
        congr 1; funext v; have := full v; rw [ne] at this; cases this
      rw [E.none, E.whole] at a
      exact a.symm
    rw [one q, one q']
  · refine E.toR.only_one L (fun x => ?_) (fun a ha => ?_) hq
    · refine E.all_kill (fun v => ⟨span joined v (p v), ?_, span_self joined loops v (p v)⟩) ?_ x
      · exact List.mem_map.mpr ⟨_, inL v, rfl⟩
      · intro e
        cases vs with
        | nil => exact ne rfl
        | cons _ _ => cases e
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      exact hq' v

/-- **Every cube is a legal pose.** The cube has the corner `q`, and its directions are the letters of `W`,
which are joined in pairs. -/
theorem cube_legal (q : Q) (W : V → Bool)
    (h : ∀ u v, u ≠ v → W u = true → W v = true → joined u v = true) :
    E.Legal joined (fun v => ⟨W v, q⟩) :=
  fun u v ne => ⟨h u v ne, q, E.in_self _ _, E.in_self _ _⟩

/-- Part `v` goes to the place `s`. The others stay. -/
def move (p : V → Spot Q) (v : V) (s : Spot Q) : V → Spot Q := fun u => if u = v then s else p u

/-- **A step leads to a face.** Part `v` leaves its wall for the region at one end of it. The new pose is legal
and is the face of the cube at that end: its common element is the old one, or the old one times `v`. -/
theorem step_is_face {p : V → Spot Q} (h : E.Legal joined p) {v : V} (wv : (p v).wall = true) {q : Q}
    (hq : ∀ u, E.At joined u (p u) q) {q' : Q} (side : q' = q ∨ q' = G.mul q (E.gen v)) :
    E.Legal joined (move p v ⟨false, q'⟩) ∧ ∀ u, E.At joined u (move p v ⟨false, q'⟩ u) q' := by
  have at' : ∀ u, E.At joined u (move p v ⟨false, q'⟩ u) q' := by
    intro u
    by_cases e : u = v
    · have : move p v ⟨false, q'⟩ u = ⟨false, q'⟩ := if_pos e
      rw [this]; exact E.in_self _ _
    · have : move p v ⟨false, q'⟩ u = p u := if_neg e
      rw [this]
      rcases side with rfl | rfl
      · exact hq u
      · obtain ⟨y, hy⟩ := hq u
        have inS : span joined u (p u) v = true := by
          unfold span
          cases hw : (p u).wall with
          | true => exact (h u v e).1 hw wv
          | false =>
            show (!decide (v = u)) = true
            rw [decide_eq_false (fun e' => e e'.symm)]; rfl
        refine ⟨G.mul y (E.gen v), ?_⟩
        show G.mul q (E.gen v) = G.mul (p u).rep (E.r (span joined u (p u)) (G.mul y (E.gen v)))
        rw [E.hom, E.keep _ _ inS, ← G.assoc]
        exact congrArg (fun z => G.mul z (E.gen v)) hy
  refine ⟨fun a b ne => ⟨fun ha hb => ?_, q', at' a, at' b⟩, at'⟩
  have na : a ≠ v := by
    intro e
    have : move p v ⟨false, q'⟩ a = ⟨false, q'⟩ := if_pos e
    rw [this] at ha; cases ha
  have nb : b ≠ v := by
    intro e
    have : move p v ⟨false, q'⟩ b = ⟨false, q'⟩ := if_pos e
    rw [this] at hb; cases hb
  have ea : move p v ⟨false, q'⟩ a = p a := if_neg na
  have eb : move p v ⟨false, q'⟩ b = p b := if_neg nb
  rw [ea] at ha; rw [eb] at hb
  exact (h a b ne).1 ha hb

/-- **The two ends of a wall do not depend on the element that names it**, when a generator commutes with the
letters joined to it. -/
theorem ends_agree (loops : ∀ v, joined v v = false)
    (slide : ∀ v y, G.mul (E.r (joined v) y) (E.gen v) = G.mul (E.gen v) (E.r (joined v) y))
    {v : V} {s : Spot Q} (ws : s.wall = true) {q : Q} (h : E.At joined v s q) :
    E.At joined v ⟨false, s.rep⟩ q ∧
    E.At joined v ⟨false, G.mul s.rep (E.gen v)⟩ (G.mul q (E.gen v)) := by
  obtain ⟨y, hy⟩ := h
  have es : span joined v s = joined v := by funext u; unfold span; rw [ws]; rfl
  have hy : q = G.mul s.rep (E.r (joined v) y) := by rw [← es]; exact hy
  have inside : ∀ c : Q, E.r (span joined v (⟨false, c⟩ : Spot Q)) (E.r (joined v) y) = E.r (joined v) y := by
    intro c
    rw [E.meet]; congr 1; funext u
    show ((!decide (u = v)) && joined v u) = joined v u
    by_cases e : u = v
    · subst e; rw [loops]; exact Bool.and_false _
    · rw [decide_eq_false e]; rfl
  constructor
  · exact ⟨E.r (joined v) y, hy.trans (congrArg (G.mul s.rep) (inside _).symm)⟩
  · refine ⟨E.r (joined v) y, ?_⟩
    show G.mul q (E.gen v) = G.mul (G.mul s.rep (E.gen v)) (E.r (span joined v ⟨false, _⟩) (E.r (joined v) y))
    rw [inside, hy, G.assoc, slide, ← G.assoc]

/-- **The two ends of a wall are different regions**, when the generator is not the identity. -/
theorem sides_differ {v : V} (ne : E.gen v ≠ G.one) (q : Q) :
    ¬ E.At joined v ⟨false, q⟩ (G.mul q (E.gen v)) := by
  rintro ⟨y, hy⟩
  have e : E.gen v = E.r (span joined v (⟨false, q⟩ : Spot Q)) y := G.cancel hy
  have off : span joined v (⟨false, q⟩ : Spot Q) v = false := by
    show (!decide (v = v)) = false
    rw [decide_eq_true rfl]; rfl
  apply ne
  have k := E.kill _ v off
  rw [e] at k
  exact e.trans ((E.toR.idem _ y).symm.trans k)

end Letters

/-! ### Closed plays -/

variable {Part Place : Type} [DecidableEq Part]

/-- A step takes a part from one place to another. -/
structure Step (Part Place : Type) where
  part : Part
  source : Place
  target : Place

/-- `Plays p w q`: the list of steps `w` can be played from pose `p` and ends in `q`. Every step starts
where its part stands. Rules between parts are not needed here. -/
inductive Plays : (Part → Place) → List (Step Part Place) → (Part → Place) → Prop
  | nil (p) : Plays p [] p
  | cons {p q : Part → Place} {s : Step Part Place} {w} (h : p s.part = s.source)
      (t : Plays (fun i => if i = s.part then s.target else p i) w q) : Plays p (s :: w) q

omit [DecidableEq Part] in
theorem first_step [DecidableEq Part] {p q : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) (i : Part) :
    ((∀ s, s ∈ w → s.part ≠ i) ∧ q i = p i) ∨
    ∃ a, p i = a ∧ ∀ p' q', Plays p' w q' → p' i = a := by
  induction h with
  | nil p => exact .inl ⟨fun _ h => (by cases h), rfl⟩
  | @cons p q s w h t ih =>
    by_cases e : i = s.part
    · refine .inr ⟨s.source, e ▸ h, ?_⟩
      intro p' q' h'
      cases h' with
      | cons h' _ => exact e ▸ h'
    · rcases ih with ⟨no, same⟩ | ⟨a, ha, all⟩
      · refine .inl ⟨?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact fun h => e h.symm
          · exact no u hu
        · rw [same]; exact if_neg e
      · refine .inr ⟨a, (if_neg e).symm.trans ha, ?_⟩
        intro p' q' h'
        cases h' with
        | cons h' t' =>
          exact (if_neg e).symm.trans (all _ _ t')

/-- **A list of steps that can be played twice in a row is closed.** -/
theorem twice_closed {p q r : Part → Place} {w : List (Step Part Place)}
    (h : Plays p w q) (h' : Plays q w r) : q = p := by
  funext i
  rcases first_step h i with ⟨_, e⟩ | ⟨a, ha, all⟩
  · exact e
  · rw [all _ _ h', ha]

theorem plays_append {p q : Part → Place} {u v : List (Step Part Place)} (h : Plays p (u ++ v) q) :
    ∃ m, Plays p u m ∧ Plays m v q := by
  induction u generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons s u ih =>
    cases h with
    | cons h t =>
      obtain ⟨m, a, b⟩ := ih t
      exact ⟨m, .cons h a, b⟩

theorem plays_end {p q r : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) (h' : Plays p w r) : q = r := by
  induction h with
  | nil p => cases h'; rfl
  | cons _ _ ih => cases h' with | cons _ t' => exact ih t'

/-- `n` rounds of `w`. -/
def rounds (w : List (Step Part Place)) : Nat → List (Step Part Place)
  | 0 => []
  | n + 1 => w ++ rounds w n

/-- **If some number of rounds brings every part back, one round does.** -/
theorem rounds_closed {p : Part → Place} {w : List (Step Part Place)} (n : Nat)
    (h : Plays p (rounds w (n + 1)) p) : Plays p w p := by
  obtain ⟨q, a, b⟩ := plays_append h
  cases n with
  | zero => cases b; exact a
  | succ n =>
    obtain ⟨_, c, _⟩ := plays_append b
    have := twice_closed a c
    subst this
    exact a

theorem not_moved {p q : Part → Place} {w : List (Step Part Place)} (h : Plays p w q) {i : Part}
    (no : ∀ s, s ∈ w → s.part ≠ i) : q i = p i := by
  induction h with
  | nil p => rfl
  | @cons p q s w h t ih =>
    rw [ih (fun u hu => no u (List.mem_cons_of_mem _ hu))]
    exact if_neg (fun e => no s (List.mem_cons_self _ _) e.symm)

/-- **If two lists of steps have no part in common and bring every part back together, each does alone.** -/
theorem split_closed {p : Part → Place} {u v : List (Step Part Place)}
    (apart : ∀ s, s ∈ u → ∀ t, t ∈ v → s.part ≠ t.part) (h : Plays p (u ++ v) p) :
    Plays p u p ∧ Plays p v p := by
  obtain ⟨m, a, b⟩ := plays_append h
  have : m = p := by
    funext i
    by_cases hi : ∃ s, s ∈ u ∧ s.part = i
    · obtain ⟨s, hs, rfl⟩ := hi
      exact (not_moved b (fun t ht e => apart s hs t ht e.symm)).symm
    · exact not_moved a (fun s hs e => hi ⟨s, hs, e⟩)
  subst this
  exact ⟨a, b⟩

end BarGroups
