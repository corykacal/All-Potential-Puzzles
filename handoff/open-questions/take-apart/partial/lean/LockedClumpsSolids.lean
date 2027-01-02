-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace LockedClumps

open Classical

/-! ## Motion -/

/-- A set of parts. -/
abbrev Group (P : Type) := P → Prop

/-- The members of `S` that are not in `A`. -/
def rest {P : Type} (S A : Group P) : Group P := fun p => S p ∧ ¬ A p

/-- Members of both. -/
def both {P : Type} (A B : Group P) : Group P := fun p => A p ∧ B p

/-- Members of one or the other. -/
def join {P : Type} (A B : Group P) : Group P := fun p => A p ∨ B p

/-- The arrangement that is `c` on the group `A` and `d` on all other parts. -/
noncomputable def mix {P X : Type} (A : Group P) (c d : P → X) : P → X :=
  fun p => if A p then c p else d p

/-- Reversible motion of parts. `step S c d` is one step from the arrangement `c` to `d` while
only the parts in `S` are present. Where the other parts are noted down does not matter. -/
structure Motion (P : Type) where
  /-- The places of one part. -/
  Place : Type
  /-- The arrangements that are allowed while only the given parts are present. -/
  fine : Group P → (P → Place) → Prop
  step : Group P → (P → Place) → (P → Place) → Prop
  back : ∀ {S c d}, step S c d → step S d c
  fewer : ∀ {S T : Group P} {c d}, (∀ p, S p → T p) → step T c d → step S c d
  same : ∀ {S : Group P} {c c' d d' : P → Place}, (∀ p, S p → c p = c' p) →
    (∀ p, S p → d p = d' p) → step S c d → step S c' d'
  fine_after : ∀ {S c d}, step S c d → fine S d

variable {P : Type}

/-- Steps in a row. Two notes of the same arrangement count as one. -/
inductive Reach (M : Motion P) (S : Group P) : (P → M.Place) → (P → M.Place) → Prop where
  | stay {c d} : (∀ p, S p → c p = d p) → Reach M S c d
  | step {c d e} : Reach M S c d → M.step S d e → Reach M S c e

section reach
variable {M : Motion P} {S T : Group P} {c d e : P → M.Place}

theorem Reach.refl (c : P → M.Place) : Reach M S c c := .stay fun _ _ => rfl

theorem Reach.end_same (h : Reach M S c d) (i : ∀ p, S p → d p = e p) : Reach M S c e := by
  cases h with
  | stay j => exact .stay fun p hp => (j p hp).trans (i p hp)
  | step r s => exact .step r (M.same (fun _ _ => rfl) i s)

theorem Reach.trans (h : Reach M S c d) (k : Reach M S d e) : Reach M S c e := by
  induction k with
  | stay i => exact h.end_same i
  | step _ s ih => exact .step ih s

theorem Reach.symm (h : Reach M S c d) : Reach M S d c := by
  induction h with
  | stay i => exact .stay fun p hp => (i p hp).symm
  | step _ s ih => exact Reach.trans (.step (.refl _) (M.back s)) ih

theorem Reach.fewer (i : ∀ p, S p → T p) (h : Reach M T c d) : Reach M S c d := by
  induction h with
  | stay j => exact .stay fun p hp => j p (i p hp)
  | step _ s ih => exact .step ih (M.fewer i s)

end reach

/-- A motion in which groups can be apart. The three laws `push`, `regroup` and `apart_fewer` are
all that is used about space.

* `push`: a group that is apart from the rest can do next to the rest what it can do alone, after
  being carried further off as a whole. It ends apart.
* `regroup`: if `A` and `B` together are apart from `C`, and `A` is apart from `B`, then `A` can be
  carried off as a whole so that it is apart from `B` and `C` together. -/
structure World (P : Type) extends Motion P where
  /-- The ways to carry a group as a whole. -/
  Carry : Type
  carry : Carry → Place → Place
  apart : Group P → Group P → (P → Place) → Prop
  fine_fewer : ∀ {S T : Group P} {c}, (∀ p, S p → T p) → fine T c → fine S c
  apart_symm : ∀ {A B c}, apart A B c → apart B A c
  apart_fewer : ∀ {A A' B B' : Group P} {c}, (∀ p, A' p → A p) → (∀ p, B' p → B p) →
    apart A B c → apart A' B' c
  apart_same : ∀ {A B : Group P} {c d}, (∀ p, A p ∨ B p → c p = d p) → apart A B c → apart A B d
  apart_carry : ∀ {A B c} (g : Carry), apart A B c → apart A B fun p => carry g (c p)
  apart_none : ∀ {A B : Group P} (c), (∀ p, ¬ A p) → apart A B c
  push : ∀ {A B : Group P} {c c'}, (∀ p, A p → ¬ B p) → fine (join A B) c → apart A B c →
    Reach toMotion A c c' → ∃ g : Carry,
      Reach toMotion (join A B) c (mix A (fun p => carry g (c' p)) c) ∧
      apart A B (mix A (fun p => carry g (c' p)) c)
  regroup : ∀ {A B C : Group P} {c}, (∀ p, A p → ¬ B p) → (∀ p, join A B p → ¬ C p) →
    fine (join (join A B) C) c → apart (join A B) C c → apart A B c → ∃ g : Carry,
      Reach toMotion (join (join A B) C) c (mix A (fun p => carry g (c p)) c) ∧
      apart A (join B C) (mix A (fun p => carry g (c p)) c)
  /-- The assembled arrangement. -/
  home : P → Place
  home_fine : ∀ S, fine S home

theorem mix_in {X : Type} {A : Group P} {c d : P → X} {p : P} (h : A p) : mix A c d p = c p :=
  if_pos h

theorem mix_out {X : Type} {A : Group P} {c d : P → X} {p : P} (h : ¬ A p) : mix A c d p = d p :=
  if_neg h

namespace World

variable (W : World P)

/-- `A` is a cut of `S`: with only `S` present, one can go from home to an arrangement in which `A`
is apart from the rest of `S`. -/
def Cut (S A : Group P) : Prop :=
  (∀ p, A p → S p) ∧ ∃ x, Reach W.toMotion S W.home x ∧ W.apart A (rest S A) x

variable {W} {S T A B K : Group P}

theorem reach_fine {x : P → W.Place} (h : Reach W.toMotion S W.home x) : ∃ y,
    (∀ p, S p → x p = y p) ∧ W.fine S y := by
  cases h with
  | stay i => exact ⟨_, fun p hp => (i p hp).symm, W.home_fine S⟩
  | step _ s => exact ⟨_, fun _ _ => rfl, W.fine_after s⟩

theorem ext_group {A B : Group P} (h : ∀ p, A p ↔ B p) : A = B := funext fun p => propext (h p)

theorem join_rest {S A : Group P} (h : ∀ p, A p → S p) : join A (rest S A) = S := ext_group fun p => by
  unfold join rest
  constructor
  · rintro (i | i)
    · exact h p i
    · exact i.1
  · intro i
    by_cases a : A p
    · exact .inl a
    · exact .inr ⟨i, a⟩

/-- A cut comes with an allowed arrangement. -/
theorem Cut.place (h : W.Cut S A) : ∃ x, Reach W.toMotion S W.home x ∧ W.apart A (rest S A) x ∧
    W.fine S x := by
  obtain ⟨sub, x, r, a⟩ := h
  obtain ⟨y, e, f⟩ := reach_fine r
  exact ⟨y, r.end_same e, W.apart_same (fun p i => e p (i.elim (sub p) And.left)) a, f⟩

theorem cut_none : W.Cut S fun _ => False :=
  ⟨fun _ h => h.elim, W.home, .refl _, W.apart_none _ fun _ h => h⟩

theorem cut_compl (h : W.Cut S A) : W.Cut S (rest S A) := by
  obtain ⟨_, x, r, a⟩ := h
  refine ⟨fun _ i => i.1, x, r, ?_⟩
  refine W.apart_fewer (fun _ i => i) (fun p i => ?_) (W.apart_symm a)
  exact Classical.byContradiction fun n => i.2 ⟨i.1, n⟩

/-- With fewer parts a cut stays a cut. -/
theorem cut_fewer (i : ∀ p, T p → S p) (h : W.Cut S A) : W.Cut T (both A T) := by
  obtain ⟨_, x, r, a⟩ := h
  exact ⟨fun _ j => j.2, x, r.fewer i,
    W.apart_fewer (fun _ j => j.1) (fun p j => ⟨i p j.1, fun n => j.2 ⟨n, j.1⟩⟩) a⟩

/-- The main step. First `K` is brought apart from the rest. Then `K` does next to the rest what
it can do alone, and that brings `B` apart. -/
theorem inner_cut (k : W.Cut S K) (b : W.Cut K B) : W.Cut S B := by
  obtain ⟨x, r, a, f⟩ := k.place
  obtain ⟨z, r', a', _⟩ := b.place
  have go : Reach W.toMotion K x z := (r.fewer k.1).symm.trans r'
  have jk : join K (rest S K) = S := join_rest k.1
  obtain ⟨g, r1, a1⟩ := W.push (fun p i j => j.2 i) (jk.symm ▸ f) a go
  rw [jk] at r1
  have jb : join B (rest K B) = K := join_rest b.1
  have near : W.apart B (rest K B) (mix K (fun p => W.carry g (z p)) x) :=
    W.apart_same (fun p i => (mix_in (i.elim (b.1 p) And.left)).symm) (W.apart_carry g a')
  obtain ⟨y, e, fy⟩ := reach_fine (r.trans r1)
  have jall : join (join B (rest K B)) (rest S K) = S := by rw [jb, jk]
  have inS : ∀ p, K p ∨ rest S K p → S p := fun p i => i.elim (k.1 p) And.left
  have a1' : W.apart (join B (rest K B)) (rest S K) y := by
    rw [jb]; exact W.apart_same (fun p i => e p (inS p i)) a1
  have near' : W.apart B (rest K B) y :=
    W.apart_same (fun p i => e p (k.1 p (i.elim (b.1 p) And.left))) near
  obtain ⟨h, r2, a2⟩ := W.regroup (fun p i j => j.2 i)
    (fun p i j => j.2 (i.elim (b.1 p) And.left)) (jall.symm ▸ fy) a1' near'
  rw [jall] at r2
  refine ⟨fun p i => k.1 p (b.1 p i), _, ((r.trans r1).end_same e).trans r2, ?_⟩
  refine W.apart_fewer (fun _ i => i) (fun p i => ?_) a2
  by_cases q : K p
  · exact .inl ⟨q, i.2⟩
  · exact .inr ⟨i.1, q⟩

/-- Inside a clump that can be carried off, the cuts are the same with and without the rest. -/
theorem cut_inner (k : W.Cut S K) (sub : ∀ p, B p → K p) : W.Cut K B ↔ W.Cut S B := by
  refine ⟨inner_cut k, fun h => ?_⟩
  have := cut_fewer k.1 h
  rwa [show both B K = B from ext_group fun p => ⟨And.left, fun i => ⟨i, sub p i⟩⟩] at this

theorem cut_both (a : W.Cut S A) (b : W.Cut S B) : W.Cut S (both A B) := by
  have := inner_cut a (cut_fewer a.1 b)
  rwa [show both B A = both A B from ext_group fun p => And.comm] at this

theorem cut_all : W.Cut S S := by
  have := cut_compl (W := W) (S := S) cut_none
  rwa [show rest S (fun _ => False) = S from
    ext_group fun p => ⟨And.left, fun i => ⟨i, fun h => h⟩⟩] at this

theorem cut_join (a : W.Cut S A) (b : W.Cut S B) : W.Cut S (join A B) := by
  have := cut_compl (cut_both (cut_compl a) (cut_compl b))
  rwa [show rest S (both (rest S A) (rest S B)) = join A B from ext_group fun p => by
    unfold rest both join
    constructor
    · intro ⟨s, n⟩
      by_cases i : A p
      · exact .inl i
      · by_cases j : B p
        · exact .inr j
        · exact (n ⟨⟨s, i⟩, s, j⟩).elim
    · rintro (i | i)
      · exact ⟨a.1 p i, fun n => n.1.2 i⟩
      · exact ⟨b.1 p i, fun n => n.2.2 i⟩] at this

/-- Work already done does not matter: the cuts can be found from every arrangement that can be
reached. -/
theorem cut_from {x : P → W.Place} (r : Reach W.toMotion S W.home x) :
    W.Cut S A ↔ (∀ p, A p → S p) ∧ ∃ y, Reach W.toMotion S x y ∧ W.apart A (rest S A) y :=
  ⟨fun ⟨s, y, h, a⟩ => ⟨s, y, r.symm.trans h, a⟩, fun ⟨s, y, h, a⟩ => ⟨s, y, r.trans h, a⟩⟩

/-! ## Locked sets and clumps -/

variable (W) in
/-- A set is locked if it is not empty and has only the two cuts that every set has. -/
def Locked (S : Group P) : Prop :=
  (∃ p, S p) ∧ ∀ A, W.Cut S A → (∀ p, S p → A p) ∨ (∀ p, S p → ¬ A p)

variable (W) in
/-- The clump of `p` in `S`: the parts that no cut of `S` tears from `p`. -/
def clump (S : Group P) (p : P) : Group P := fun q => S q ∧ ∀ A, W.Cut S A → (A p ↔ A q)

theorem locked_one (p : P) : W.Locked fun q => q = p := by
  refine ⟨⟨p, rfl⟩, fun A _ => ?_⟩
  by_cases h : A p
  · exact .inl fun q e => e ▸ h
  · exact .inr fun q e => e ▸ h

/-- Two locked sets that share a part have a locked union. -/
theorem locked_join (s : W.Locked S) (t : W.Locked T) (meet : ∃ p, S p ∧ T p) :
    W.Locked (join S T) := by
  obtain ⟨m, ms, mt⟩ := meet
  refine ⟨⟨m, .inl ms⟩, fun A c => ?_⟩
  have cs := s.2 _ (cut_fewer (fun _ => .inl) c)
  have ct := t.2 _ (cut_fewer (fun _ => .inr) c)
  rcases cs with cs | cs <;> rcases ct with ct | ct
  · exact .inl fun p i => i.elim (fun i => (cs p i).1) (fun i => (ct p i).1)
  · exact (ct m mt ⟨(cs m ms).1, mt⟩).elim
  · exact (cs m ms ⟨(ct m mt).1, ms⟩).elim
  · exact .inr fun p i a => i.elim (fun i => cs p i ⟨a, i⟩) (fun i => ct p i ⟨a, i⟩)

theorem clump_self {p : P} (h : S p) : W.clump S p p := ⟨h, fun _ _ => Iff.rfl⟩

theorem clump_eq {p q : P} (h : W.clump S p q) : W.clump S p = W.clump S q :=
  ext_group fun _ => ⟨fun i => ⟨i.1, fun A c => (h.2 A c).symm.trans (i.2 A c)⟩,
    fun i => ⟨i.1, fun A c => (h.2 A c).trans (i.2 A c)⟩⟩

/-- A clump can be carried off as a whole. Here the parts are finitely many. -/
theorem clump_cut {parts : List P} (all : ∀ p, p ∈ parts) {p : P} (hp : S p) :
    W.Cut S (W.clump S p) := by
  have key : ∀ l : List P, ∃ A, W.Cut S A ∧ A p ∧ ∀ q, q ∈ l → A q → W.clump S p q := by
    intro l
    induction l with
    | nil => exact ⟨S, cut_all, hp, fun _ h => by cases h⟩
    | cons q l ih =>
      obtain ⟨A, c, a, h⟩ := ih
      by_cases i : W.clump S p q
      · refine ⟨A, c, a, fun r m => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact fun _ => i
        · exact h r m
      by_cases s : S q
      · have : ∃ B, W.Cut S B ∧ B p ∧ ¬ B q := by
          refine Classical.byContradiction fun n => i ⟨s, fun B cB => ?_⟩
          constructor
          · intro b
            exact Classical.byContradiction fun nb => n ⟨B, cB, b, nb⟩
          · intro b
            exact Classical.byContradiction fun nb =>
              n ⟨_, cut_compl cB, ⟨hp, nb⟩, fun k => k.2 b⟩
        obtain ⟨B, cB, bp, bq⟩ := this
        refine ⟨both A B, cut_both c cB, ⟨a, bp⟩, fun r m => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact fun k => (bq k.2).elim
        · exact fun k => h r m k.1
      · refine ⟨A, c, a, fun r m => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact fun k => (s (c.1 _ k)).elim
        · exact h r m
  obtain ⟨A, c, a, h⟩ := key parts
  have : A = W.clump S p := ext_group fun q => ⟨h q (all q), fun i => (i.2 A c).1 a⟩
  exact this ▸ c

theorem clump_locked {parts : List P} (all : ∀ p, p ∈ parts) {p : P} (hp : S p) :
    W.Locked (W.clump S p) := by
  refine ⟨⟨p, clump_self hp⟩, fun A c => ?_⟩
  have c' := inner_cut (clump_cut all hp) c
  by_cases h : A p
  · exact .inl fun q i => (i.2 A c').1 h
  · exact .inr fun q i a => h ((i.2 A c').2 a)

/-- A locked subset lies in the clump of each of its parts. -/
theorem locked_in_clump (t : W.Locked T) (sub : ∀ p, T p → S p) {p q : P} (hp : T p) (hq : T q) :
    W.clump S p q := by
  refine ⟨sub q hq, fun A c => ?_⟩
  rcases t.2 _ (cut_fewer sub c) with h | h
  · exact ⟨fun _ => (h q hq).1, fun _ => (h p hp).1⟩
  · exact ⟨fun a => (h p hp ⟨a, hp⟩).elim, fun a => (h q hq ⟨a, hq⟩).elim⟩

/-- The clumps of `S` are exactly its largest locked subsets. -/
theorem clump_iff_largest {parts : List P} (all : ∀ p, p ∈ parts) (K : Group P) :
    (∃ p, S p ∧ K = W.clump S p) ↔
    (∀ p, K p → S p) ∧ W.Locked K ∧
      ∀ T : Group P, (∀ p, T p → S p) → W.Locked T → (∀ p, K p → T p) → T = K := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun q i => i.1, clump_locked all hp, fun T sub t i => ext_group fun q =>
      ⟨fun tq => locked_in_clump t sub (i p (clump_self hp)) tq, i q⟩⟩
  · rintro ⟨sub, k, top⟩
    obtain ⟨p, kp⟩ := k.1
    refine ⟨p, sub p kp, ?_⟩
    exact (top _ (fun _ i => i.1) (clump_locked all (sub p kp))
      fun q kq => locked_in_clump k sub kp kq).symm

/-- The locked sets say everything: `A` is a cut of `S` exactly when no locked subset of `S` lies
partly in `A` and partly outside. -/
theorem cut_iff_locked {parts : List P} (all : ∀ p, p ∈ parts) :
    W.Cut S A ↔ (∀ p, A p → S p) ∧ ∀ T, (∀ p, T p → S p) → W.Locked T →
      (∀ p, T p → A p) ∨ (∀ p, T p → ¬ A p) := by
  constructor
  · intro c
    refine ⟨c.1, fun T sub t => ?_⟩
    rcases t.2 _ (cut_fewer sub c) with h | h
    · exact .inl fun p i => (h p i).1
    · exact .inr fun p i a => h p i ⟨a, i⟩
  · rintro ⟨sub, h⟩
    have key : ∀ l : List P, ∃ B, W.Cut S B ∧ (∀ q, B q → A q) ∧ ∀ q, q ∈ l → A q → B q := by
      intro l
      induction l with
      | nil => exact ⟨_, cut_none, fun _ i => i.elim, fun _ i => by cases i⟩
      | cons p l ih =>
        obtain ⟨B, c, i, j⟩ := ih
        by_cases a : A p
        · refine ⟨join B (W.clump S p), cut_join c (clump_cut all (sub p a)), ?_, ?_⟩
          · rintro q (b | b)
            · exact i q b
            · rcases h _ (fun _ i => i.1) (clump_locked (W := W) all (sub p a)) with k | k
              · exact k q b
              · exact (k p (clump_self (sub p a)) a).elim
          · intro q m aq
            rcases List.mem_cons.1 m with rfl | m
            · exact .inr (clump_self (sub _ a))
            · exact .inl (j q m aq)
        · refine ⟨B, c, i, fun q m aq => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · exact (a aq).elim
          · exact j q m aq
    obtain ⟨B, c, i, j⟩ := key parts
    exact (show B = A from ext_group fun q => ⟨i q, j q (all q)⟩) ▸ c

/-! ## The order of work does not matter -/

variable (W) in
/-- Taking `S` apart cut by cut. The list holds the clumps that are there at the moment. Each time
any one of them is cut in two, both not empty, as if it were alone. -/
inductive Work (S : Group P) : List (Group P) → Prop where
  | start : Work S [S]
  | cut {l r : List (Group P)} {K A : Group P} : Work S (l ++ K :: r) → W.Cut K A →
      (∃ p, A p) → (∃ p, rest K A p) → Work S (l ++ A :: rest K A :: r)

theorem work_cuts {L : List (Group P)} (h : W.Work S L) (some : ∃ p, S p) :
    (∀ K, K ∈ L → W.Cut S K ∧ ∃ p, K p) ∧ ∀ p, S p → ∃ K, K ∈ L ∧ K p := by
  induction h with
  | start =>
    refine ⟨fun K m => ?_, fun p i => ⟨S, List.mem_singleton.2 rfl, i⟩⟩
    rw [List.mem_singleton.1 m]
    exact ⟨cut_all, some⟩
  | @cut l r K A _ c a b ih =>
    have k := (ih.1 K (by simp)).1
    constructor
    · intro B m
      simp only [List.mem_append, List.mem_cons] at m
      rcases m with m | rfl | rfl | m
      · exact ih.1 B (by simp [m])
      · exact ⟨inner_cut k c, a⟩
      · exact ⟨inner_cut k (cut_compl c), b⟩
      · exact ih.1 B (by simp [m])
    · intro p i
      obtain ⟨B, m, bp⟩ := ih.2 p i
      simp only [List.mem_append, List.mem_cons] at m
      rcases m with m | rfl | m
      · exact ⟨B, by simp [m], bp⟩
      · by_cases q : A p
        · exact ⟨A, by simp, q⟩
        · exact ⟨rest B A, by simp, bp, q⟩
      · exact ⟨B, by simp [m], bp⟩

/-- Whenever no clump can be cut any more, the clumps are those of the finest split, whatever was
cut first. -/
theorem work_ends {L : List (Group P)} (h : W.Work S L) (some : ∃ p, S p)
    (done : ∀ K, K ∈ L → W.Locked K) (K : Group P) :
    K ∈ L ↔ ∃ p, S p ∧ K = W.clump S p := by
  obtain ⟨cuts, cover⟩ := work_cuts h some
  have same : ∀ K, K ∈ L → ∀ p, K p → K = W.clump S p := fun K m p kp =>
    ext_group fun q => ⟨fun kq => locked_in_clump (done K m) (cuts K m).1.1 kp kq,
      fun i => (i.2 K (cuts K m).1).1 kp⟩
  constructor
  · intro m
    obtain ⟨p, kp⟩ := (cuts K m).2
    exact ⟨p, (cuts K m).1.1 p kp, same K m p kp⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨B, m, bp⟩ := cover p hp
    exact same B m p bp ▸ m

/-- As long as some clump is not locked, there is a next cut. -/
theorem work_goes_on {l r : List (Group P)} (h : W.Work S (l ++ K :: r)) (some : ∃ p, S p)
    (n : ¬ W.Locked K) : ∃ A, W.Work S (l ++ A :: rest K A :: r) := by
  have k := (work_cuts h some).1 K (by simp)
  refine Classical.byContradiction fun no => n ⟨k.2, fun A c => ?_⟩
  refine Classical.byContradiction fun m => no ⟨A, .cut h c ?_ ?_⟩
  · exact Classical.byContradiction fun e => m (.inr fun p _ a => e ⟨p, a⟩)
  · exact Classical.byContradiction fun e => m (.inl fun p i =>
      Classical.byContradiction fun a => e ⟨p, i, a⟩)

/-- One arrangement shows the whole finest split: all clumps are apart from each other at once. -/
theorem all_at_once {parts : List P} (all : ∀ p, p ∈ parts) (S : Group P) :
    ∃ x, Reach W.toMotion S W.home x ∧
      ∀ p q, S p → S q → ¬ W.clump S p q → W.apart (W.clump S p) (W.clump S q) x := by
  have key : ∀ l : List P, ∃ D x, W.Cut S D ∧ Reach W.toMotion S W.home x ∧
      (∀ p, p ∈ l → S p → D p) ∧ (∀ p q, D p → D q → ¬ W.clump S p q →
        W.apart (W.clump S p) (W.clump S q) x) ∧ W.apart (rest S D) D x := by
    intro l
    induction l with
    | nil => exact ⟨_, W.home, cut_none, .refl _, fun _ i => (by cases i),
        fun _ _ h => h.elim, W.apart_symm (W.apart_none _ fun _ h => h)⟩
    | cons p l ih =>
      obtain ⟨D, x, cD, r, i, j, a⟩ := ih
      refine (Classical.em (S p)).elim (fun s => ?_) fun s => ?_
      rotate_left
      · refine ⟨D, x, cD, r, fun q m sq => ?_, j, a⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact (s sq).elim
        · exact i q m sq
      by_cases d : D p
      · refine ⟨D, x, cD, r, fun q m sq => ?_, j, a⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact d
        · exact i q m sq
      have cK := clump_cut (W := W) all s
      have inD : ∀ q t, D q → W.clump S q t → D t := fun q t dq h => (h.2 D cD).1 dq
      have outD : ∀ q, W.clump S p q → ¬ D q := fun q h dq => d ((h.2 D cD).2 dq)
      -- the rest `R` is apart from `D`; inside it, bring the clump of `p` apart
      obtain ⟨z, rz, az, _⟩ := cK.place
      obtain ⟨y, e, fy⟩ := reach_fine r
      have subR : ∀ q, rest S D q → S q := fun _ h => h.1
      have jR : join (rest S D) D = S := ext_group fun q => by
        unfold join rest
        by_cases dq : D q
        · simp [dq, cD.1 q dq]
        · simp [dq]
      have a' : W.apart (rest S D) D y :=
        W.apart_same (fun q h => e q (h.elim And.left (cD.1 q))) a
      have go : Reach W.toMotion (rest S D) y z :=
        ((r.end_same e).fewer subR).symm.trans (rz.fewer subR)
      obtain ⟨g, r1, a1⟩ := W.push (fun q h dq => h.2 dq) (jR.symm ▸ fy) a' go
      rw [jR] at r1
      obtain ⟨y', e', fy'⟩ := reach_fine ((r.end_same e).trans r1)
      have a1' : W.apart (rest S D) D y' :=
        W.apart_same (fun q h => e' q (h.elim And.left (cD.1 q))) a1
      let K := W.clump S p
      let R' := rest (rest S D) K
      have kR : ∀ q, K q → rest S D q := fun q h => ⟨h.1, outD q h⟩
      have near : W.apart R' K y' := by
        refine W.apart_same (c := mix (rest S D) (fun q => W.carry g (z q)) y)
          (fun q h => e' q (h.elim (fun h => h.1.1) And.left)) ?_
        refine W.apart_same (c := fun q => W.carry g (z q))
          (fun q h => ?_) (W.apart_carry g ?_)
        · have m : rest S D q := h.elim And.left (kR q)
          exact (if_pos m).symm
        exact W.apart_symm (W.apart_fewer (fun _ h => h) (fun q h => ⟨h.1.1, h.2⟩) az)
      have jR' : join R' K = rest S D := ext_group fun q => by
        constructor
        · rintro (h | h)
          · exact h.1
          · exact kR q h
        · intro h
          by_cases kq : K q
          · exact .inr kq
          · exact .inl ⟨h, kq⟩
      obtain ⟨g', r2, a2⟩ := W.regroup (A := R') (B := K) (C := D) (fun q h k => h.2 k)
        (fun q h dq => (jR' ▸ h : rest S D q).2 dq) (by rw [jR', jR]; exact fy')
        (by rw [jR']; exact a1') near
      rw [jR', jR] at r2
      -- nothing but `R'` has moved since `y'`, and nothing in `D` since `y`
      have keepK : ∀ q, K q → mix R' (fun p => W.carry g' (y' p)) y' q = y' q :=
        fun q k => mix_out fun h => h.2 k
      have keepD : ∀ q, D q → mix R' (fun p => W.carry g' (y' p)) y' q = y' q :=
        fun q dq => mix_out fun h => h.1.2 dq
      have keepD' : ∀ q, D q → y' q = x q := fun q dq => by
        rw [← e' q (cD.1 q dq), mix_out fun h => h.2 dq, e q (cD.1 q dq)]
      refine ⟨join D K, _, cut_join cD cK, (((r.end_same e).trans r1).end_same e').trans r2,
        ?_, ?_, ?_⟩
      · intro q m sq
        rcases List.mem_cons.1 m with rfl | m
        · exact .inr (clump_self sq)
        · exact .inl (i q m sq)
      · have cross : ∀ q t, D q → K t → W.apart (W.clump S q) (W.clump S t)
            (mix R' (fun p => W.carry g' (y' p)) y') := by
          intro q t dq kt
          have kt' : W.clump S t = K := (clump_eq kt).symm
          rw [kt']
          refine W.apart_same (c := y') ?_ (W.apart_symm (W.apart_fewer kR (fun u h => inD q u dq h)
            a1'))
          rintro u (h | h)
          · exact (keepD u (inD q u dq h)).symm
          · exact (keepK u h).symm
        rintro q t (dq | kq) (dt | kt) n
        · refine W.apart_same (c := x) ?_ (j q t dq dt n)
          rintro u (h | h)
          · rw [keepD u (inD q u dq h), keepD' u (inD q u dq h)]
          · rw [keepD u (inD t u dt h), keepD' u (inD t u dt h)]
        · exact cross q t dq kt
        · exact W.apart_symm (cross t q dt kq)
        · exact (n (clump_eq kq ▸ kt)).elim
      · refine W.apart_fewer (fun q h => ?_) (fun q h => h.symm) a2
        exact ⟨⟨h.1, fun dq => h.2 (.inl dq)⟩, fun k => h.2 (.inr k)⟩
  obtain ⟨D, x, _, r, i, j, _⟩ := key parts
  exact ⟨x, r, fun p q sp sq n => j p q (i p (all p) sp) (i q (all q) sq) n⟩

end World


/-! ## Bodies in space

The three laws hold for bodies made of unit cubes in space that slide and that also turn, bend or
fold in any reversible way one likes. "Apart" means that a plane across one of the axes lies
between the two groups. -/

inductive Axis where
  | x | y | z
  deriving DecidableEq

open Axis

/-- A unit cube, named by its three whole coordinates. -/
abbrev Cell := Axis → Int

/-- The place of one part: the cubes it fills. There is at least one and they do not go on for
ever. They need not hang together here. -/
structure Body where
  has : Cell → Prop
  some : ∃ s, has s
  small : ∃ M : Int, ∀ s a, has s → -M ≤ s a ∧ s a ≤ M

theorem Body.same {b c : Body} (h : ∀ s, b.has s ↔ c.has s) : b = c := by
  cases b; cases c
  have := World.ext_group h
  simp only at this
  subst this
  rfl

/-- `n` cells along the axis `a`. -/
def along (a : Axis) (n : Int) : Cell := fun b => if b = a then n else 0

theorem along_self (a : Axis) (n : Int) : along a n a = n := if_pos rfl
theorem along_other {a b : Axis} (h : b ≠ a) (n : Int) : along a n b = 0 := if_neg h

def Body.move (v : Cell) (b : Body) : Body where
  has s := b.has fun a => s a - v a
  some := by
    obtain ⟨s, h⟩ := b.some
    refine ⟨fun a => s a + v a, ?_⟩
    show b.has _
    rwa [show (fun a => s a + v a - v a) = s from funext fun a => by omega]
  small := by
    obtain ⟨M, h⟩ := b.small
    have big : ∀ a, v a ≤ (v x).natAbs + (v y).natAbs + (v z).natAbs ∧
        -((v x).natAbs + (v y).natAbs + (v z).natAbs : Int) ≤ v a := by
      intro a; cases a <;> omega
    refine ⟨M + ((v x).natAbs + (v y).natAbs + (v z).natAbs), fun s a i => ?_⟩
    have := h _ a i
    have := big a
    simp only at *
    omega

theorem Body.move_move (u v : Cell) (b : Body) :
    (b.move u).move v = b.move fun a => u a + v a := Body.same fun s => by
  show b.has _ ↔ b.has _
  rw [show (fun a => s a - v a - u a) = fun a => s a - (u a + v a) from funext fun a => by omega]

theorem Body.move_comm (u v : Cell) (b : Body) : (b.move u).move v = (b.move v).move u := by
  rw [Body.move_move, Body.move_move]
  congr 1
  exact funext fun a => Int.add_comm _ _

theorem Body.move_zero (b : Body) {v : Cell} (h : ∀ a, v a = 0) : b.move v = b :=
  Body.same fun s => by
    show b.has _ ↔ b.has _
    rw [show (fun a => s a - v a) = s from funext fun a => by rw [h a]; omega]

/-- What a part can do besides sliding. `turn p b W c` says that the part `p` can go from the place
`b` to the place `c` while it stays inside the cubes `W`. A quarter turn, a fold or a step of a
string made of cubes are examples. It has to be reversible and the same everywhere in space. With
no such moves at all the parts only slide. -/
structure Kit (P : Type) where
  turn : P → Body → (Cell → Prop) → Body → Prop
  back : ∀ {p b W c}, turn p b W c → turn p c W b
  small : ∀ {p b W c}, turn p b W c → ∃ M : Int, ∀ s a, W s → -M ≤ s a ∧ s a ≤ M
  carried : ∀ {p b W c} (v : Cell), turn p b W c →
    turn p (b.move v) (fun s => W fun a => s a - v a) (c.move v)

/-- Parts that slide and do nothing else. -/
def sliding (P : Type) : Kit P where
  turn _ _ _ _ := False
  back h := h
  small h := h.elim
  carried _ h := h

/-- No cube is in two parts. -/
def Clear (S : Group P) (c : P → Body) : Prop :=
  ∀ p q, S p → S q → p ≠ q → ∀ s, (c p).has s → ¬ (c q).has s

/-- One step: some of the present parts slide together by one cell along an axis, or one part makes
one of its own moves while the others stand still and out of its way. -/
def BodyStep (K : Kit P) (S : Group P) (c d : P → Body) : Prop :=
  Clear S c ∧ Clear S d ∧
  ((∃ a n, (n = 1 ∨ n = -1) ∧ ∀ p, S p → d p = c p ∨ d p = (c p).move (along a n)) ∨
   ∃ p, S p ∧ (∀ q, S q → q ≠ p → d q = c q) ∧ ∃ W, K.turn p (c p) W (d p) ∧
     ∀ q, S q → q ≠ p → ∀ s, W s → ¬ (c q).has s)

def bodies (K : Kit P) : Motion P where
  Place := Body
  fine := Clear
  step := BodyStep K
  back := by
    rintro S c d ⟨f, g, h⟩
    refine ⟨g, f, ?_⟩
    rcases h with ⟨a, n, u, h⟩ | ⟨p, hp, o, W, t, h⟩
    · refine .inl ⟨a, -n, by omega, fun p hp => ?_⟩
      rcases h p hp with e | e
      · exact .inl e.symm
      · right
        rw [e, Body.move_move, Body.move_zero]
        intro b
        by_cases i : b = a
        · rw [i, along_self, along_self]; omega
        · rw [along_other i, along_other i]; rfl
    · exact .inr ⟨p, hp, fun q hq n => (o q hq n).symm, W, K.back t,
        fun q hq n s w => (o q hq n) ▸ h q hq n s w⟩
  fewer := by
    rintro S T c d i ⟨f, g, h⟩
    refine ⟨fun p q hp hq => f p q (i p hp) (i q hq), fun p q hp hq => g p q (i p hp) (i q hq), ?_⟩
    rcases h with ⟨a, n, u, h⟩ | ⟨p, _, o, W, t, h⟩
    · exact .inl ⟨a, n, u, fun p hp => h p (i p hp)⟩
    · by_cases hp : S p
      · exact .inr ⟨p, hp, fun q hq => o q (i q hq), W, t, fun q hq => h q (i q hq)⟩
      · exact .inl ⟨x, 1, .inl rfl, fun q hq => .inl (o q (i q hq) fun e => hp (e ▸ hq))⟩
  same := by
    rintro S c c' d d' i j ⟨f, g, h⟩
    refine ⟨fun p q hp hq => i p hp ▸ i q hq ▸ f p q hp hq,
      fun p q hp hq => j p hp ▸ j q hq ▸ g p q hp hq, ?_⟩
    rcases h with ⟨a, n, u, h⟩ | ⟨p, hp, o, W, t, h⟩
    · exact .inl ⟨a, n, u, fun p hp => i p hp ▸ j p hp ▸ h p hp⟩
    · exact .inr ⟨p, hp, fun q hq => i q hq ▸ j q hq ▸ o q hq, W, i p hp ▸ j p hp ▸ t,
        fun q hq => i q hq ▸ h q hq⟩
  fine_after h := h.2.1

/-- A coordinate read upward or downward. -/
def sgn (e : Bool) (n : Int) : Int := if e then n else -n

/-- Some plane across an axis has `A` on one side and `B` on the other. -/
def Apart (A B : Group P) (c : P → Body) : Prop :=
  ∃ e a k, (∀ p, A p → ∀ s, (c p).has s → k < sgn e (s a)) ∧
    ∀ p, B p → ∀ s, (c p).has s → sgn e (s a) ≤ k

theorem bounded {parts : List P} (all : ∀ p, p ∈ parts) (c : P → Body) :
    ∃ M : Int, ∀ p s a, (c p).has s → -M ≤ s a ∧ s a ≤ M := by
  have : ∀ l : List P, ∃ M : Int, ∀ p, p ∈ l → ∀ s a, (c p).has s → -M ≤ s a ∧ s a ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ i => by cases i⟩
    | cons q l ih =>
      obtain ⟨M, h⟩ := ih
      obtain ⟨N, k⟩ := (c q).small
      refine ⟨M.natAbs + N.natAbs, fun p m s a i => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · have := k s a i; omega
      · have := h p m s a i; omega
  obtain ⟨M, h⟩ := this parts
  exact ⟨M, fun p => h p (all p)⟩

/-- A group slides any distance if nothing is ever in the way. -/
theorem slide_far {K : Kit P} {S A : Group P} {c : P → Body} (a : Axis) (e : Bool)
    (free : ∀ n : Nat, Clear S (mix A (fun p => (c p).move (along a (sgn e n))) c)) (n : Nat) :
    Reach (bodies K) S c (mix A (fun p => (c p).move (along a (sgn e n))) c) := by
  induction n with
  | zero =>
    refine .stay fun p _ => ?_
    by_cases h : A p
    · rw [mix_in h, Body.move_zero]
      intro b
      unfold along sgn
      cases e <;> simp
    · rw [mix_out h]
  | succ n ih =>
    refine .step ih ⟨free n, free (n + 1), .inl ⟨a, sgn e 1, by cases e <;> simp [sgn], ?_⟩⟩
    intro p _
    by_cases h : A p
    · right
      rw [mix_in h, mix_in h, Body.move_move]
      congr 1
      funext b
      by_cases i : b = a
      · subst i
        rw [along_self, along_self, along_self]
        cases e <;> simp only [sgn] <;> simp <;> omega
      · rw [along_other i, along_other i, along_other i]; rfl
    · left
      rw [mix_out h, mix_out h]

theorem move_height {b : Body} {a : Axis} {n : Int} {s : Cell}
    (h : (b.move (along a n)).has s) : ∃ t, b.has t ∧ s a = t a + n ∧ ∀ i, i ≠ a → s i = t i :=
  ⟨_, h, by show _ = s a - _ + n; rw [along_self]; omega,
    fun i hi => by show _ = s i - _; rw [along_other hi]; omega⟩

theorem clear_mix {A B : Group P} {c d : P → Body} (inA : Clear A c) (inB : Clear B d)
    (cross : ∀ p q, A p → B q → ∀ s, (c p).has s → ¬ (d q).has s) :
    Clear (join A B) (mix A c d) := by
  intro p q hp hq n s i j
  by_cases ap : A p <;> by_cases aq : A q
  · rw [mix_in ap] at i; rw [mix_in aq] at j; exact inA p q ap aq n s i j
  · rw [mix_in ap] at i; rw [mix_out aq] at j
    exact cross p q ap (hq.resolve_left aq) s i j
  · rw [mix_out ap] at i; rw [mix_in aq] at j
    exact cross q p aq (hp.resolve_left ap) s j i
  · rw [mix_out ap] at i; rw [mix_out aq] at j
    exact inB p q (hp.resolve_left ap) (hq.resolve_left aq) n s i j

theorem clear_move {A : Group P} {c : P → Body} (v : Cell) (h : Clear A c) :
    Clear A fun p => (c p).move v := fun p q hp hq n _ i j => h p q hp hq n _ i j

/-- Far enough off, a group does next to the rest what it did alone. -/
theorem replay {K : Kit P} {parts : List P} (all : ∀ p, p ∈ parts) {A B : Group P}
    {c c' d : P → Body} {e : Bool} {a : Axis} {k : Int}
    (inB : Clear B d) (below : ∀ p, B p → ∀ s, (d p).has s → sgn e (s a) ≤ k)
    (h : Reach (bodies K) A c c') : ∃ M : Nat, ∀ N : Nat, M ≤ N →
      Reach (bodies K) (join A B) (mix A (fun p => (c p).move (along a (sgn e N))) d)
        (mix A (fun p => (c' p).move (along a (sgn e N))) d) ∧
      ∀ p, A p → ∀ s, ((c' p).move (along a (sgn e N))).has s → k < sgn e (s a) := by
  have high : ∀ c : P → Body, ∃ M : Nat, ∀ N : Nat, M ≤ N → ∀ p s,
      ((c p).move (along a (sgn e N))).has s → k < sgn e (s a) := by
    intro c
    obtain ⟨M, h⟩ := bounded all c
    refine ⟨M.natAbs + k.natAbs + 1, fun N hN p s i => ?_⟩
    obtain ⟨t, it, e1, _⟩ := move_height i
    have := h p t a it
    rw [e1]
    cases e <;> simp only [sgn] <;> simp <;> omega
  induction h with
  | @stay c' i =>
    obtain ⟨M, h⟩ := high c'
    refine ⟨M, fun N hN => ⟨.stay fun p _ => ?_, fun p _ s => h N hN p s⟩⟩
    by_cases ap : A p
    · rw [mix_in ap, mix_in ap, i p ap]
    · rw [mix_out ap, mix_out ap]
  | @step u v _ st ih =>
    obtain ⟨M, h⟩ := ih
    obtain ⟨M1, h1⟩ := high u
    obtain ⟨M2, h2⟩ := high v
    obtain ⟨f, g, st⟩ := st
    have clear : ∀ (w : P → Body) (N : Nat), Clear A w → (∀ p s,
        ((w p).move (along a (sgn e N))).has s → k < sgn e (s a)) →
        Clear (join A B) (mix A (fun p => (w p).move (along a (sgn e N))) d) := by
      intro w N cw hw
      refine clear_mix (clear_move _ cw) inB (fun p q _ hq s i j => ?_)
      have := hw p s i
      have := below q hq s j
      omega
    rcases st with ⟨b, n, un, st⟩ | ⟨p, hp, o, Z, t, st⟩
    · refine ⟨M + M1 + M2, fun N hN => ⟨?_, fun p _ s => h2 N (by omega) p s⟩⟩
      refine .step (h N (by omega)).1 ⟨clear u N f (h1 N (by omega)), clear v N g (h2 N (by omega)),
        .inl ⟨b, n, un, fun p _ => ?_⟩⟩
      by_cases ap : A p
      · rw [mix_in ap, mix_in ap]
        rcases st p ap with i | i
        · exact .inl (by rw [i])
        · exact .inr (by rw [i, Body.move_comm])
      · exact .inl (by rw [mix_out ap, mix_out ap])
    · obtain ⟨M3, h3⟩ := K.small t
      refine ⟨M + M1 + M2 + M3.natAbs + k.natAbs + 1,
        fun N hN => ⟨?_, fun p _ s => h2 N (by omega) p s⟩⟩
      refine .step (h N (by omega)).1 ⟨clear u N f (h1 N (by omega)), clear v N g (h2 N (by omega)),
        .inr ⟨p, .inl hp, fun q _ n => ?_, _,
          by rw [mix_in hp, mix_in hp]; exact K.carried (along a (sgn e N)) t,
          fun q hq n s w i => ?_⟩⟩
      · by_cases aq : A q
        · rw [mix_in aq, mix_in aq, o q aq n]
        · rw [mix_out aq, mix_out aq]
      · by_cases aq : A q
        · rw [mix_in aq] at i
          exact st q aq n _ w i
        · rw [mix_out aq] at i
          have l := below q (hq.resolve_left aq) s i
          have m := h3 _ a w
          rw [along_self] at m
          revert l m
          cases e <;> simp only [sgn] <;> simp <;> omega

theorem third_axis (a b : Axis) : ∃ c, c ≠ a ∧ c ≠ b := by
  cases a <;> cases b <;>
    first | exact ⟨x, by decide, by decide⟩ | exact ⟨y, by decide, by decide⟩
          | exact ⟨z, by decide, by decide⟩

/-- Bodies in space obey the three laws. So everything above holds for them: for sliding solids,
for solids that also turn by quarter turns, for strings and rings made of cubes, and for any mix. -/
def space (K : Kit P) {parts : List P} (all : ∀ p, p ∈ parts) (home : P → Body)
    (clear : Clear (fun _ => True) home) : World P where
  toMotion := bodies K
  Carry := Cell
  carry := Body.move
  apart := Apart
  fine_fewer i f p q hp hq := f p q (i p hp) (i q hq)
  apart_symm := by
    rintro A B c ⟨e, a, k, h, h'⟩
    refine ⟨!e, a, -k - 1, fun p i s j => ?_, fun p i s j => ?_⟩
    · have := h' p i s j
      revert this
      cases e <;> simp only [sgn] <;> simp <;> omega
    · have := h p i s j
      revert this
      cases e <;> simp only [sgn] <;> simp <;> omega
  apart_fewer := by
    rintro A A' B B' c i j ⟨e, a, k, h, h'⟩
    exact ⟨e, a, k, fun p hp => h p (i p hp), fun p hp => h' p (j p hp)⟩
  apart_same := by
    rintro A B c d i ⟨e, a, k, h, h'⟩
    exact ⟨e, a, k, fun p hp => i p (.inl hp) ▸ h p hp, fun p hp => i p (.inr hp) ▸ h' p hp⟩
  apart_carry := by
    rintro A B c g ⟨e, a, k, h, h'⟩
    refine ⟨e, a, k + sgn e (g a), fun p hp s i => ?_, fun p hp s i => ?_⟩
    · have := h p hp _ i
      revert this
      cases e <;> simp only [sgn] <;> simp <;> omega
    · have := h' p hp _ i
      revert this
      cases e <;> simp only [sgn] <;> simp <;> omega
  apart_none := by
    intro A B c h
    obtain ⟨M, i⟩ := bounded all c
    exact ⟨true, x, M, fun p hp => (h p hp).elim, fun p _ s j => (i p s x j).2⟩
  push := by
    rintro A B c c' dis f ⟨e, a, k, h, h'⟩ go
    have fA : Clear A c := fun p q hp hq => f p q (.inl hp) (.inl hq)
    have fB : Clear B c := fun p q hp hq => f p q (.inr hp) (.inr hq)
    obtain ⟨M, r⟩ := replay all fB h' go
    obtain ⟨r, up⟩ := r M (Nat.le_refl M)
    refine ⟨along a (sgn e M), ?_, e, a, k, fun p hp => ?_, fun p hp => ?_⟩
    · refine Reach.trans (slide_far a e (fun n => ?_) M) r
      refine clear_mix (clear_move _ fA) fB (fun p q hp hq s i j => ?_)
      obtain ⟨t, it, e1, _⟩ := move_height i
      have l := h p hp t it
      have m := h' q hq s j
      rw [e1] at m
      revert l m
      cases e <;> simp only [sgn] <;> simp <;> omega
    · rw [mix_in hp]; exact up p hp
    · rw [mix_out fun ap => dis p ap hp]; exact h' p hp
  regroup := by
    rintro A B C c dis dis' f ⟨e, a, k, h, h'⟩ ⟨e', a', k', i, i'⟩
    obtain ⟨t, ta, ta'⟩ := third_axis a a'
    obtain ⟨M, big⟩ := bounded all c
    have eq : join (join A B) C = join A (join B C) := World.ext_group fun p => or_assoc
    have disj : ∀ p, A p → ¬ join B C p := fun p hp k => k.elim (dis p hp) (dis' p (.inl hp))
    rw [eq] at f ⊢
    refine ⟨along t (sgn true (M.natAbs + M.natAbs + 1 : Nat)),
      slide_far t true (fun n => ?_) _, true, t, M, fun p hp => ?_, fun p hp => ?_⟩
    · refine clear_mix (clear_move _ fun p q hp hq => f p q (.inl hp) (.inl hq))
        (fun p q hp hq => f p q (.inr hp) (.inr hq)) (fun p q hp hq s u v => ?_)
      obtain ⟨w, iw, _, e2⟩ := move_height u
      rcases hq with hq | hq
      · have l := i p hp w iw
        have m := i' q hq s v
        rw [e2 a' (Ne.symm ta')] at m
        omega
      · have l := h p (.inl hp) w iw
        have m := h' q hq s v
        rw [e2 a (Ne.symm ta)] at m
        omega
    · rw [mix_in hp]
      intro s u
      obtain ⟨w, iw, e1, _⟩ := move_height u
      have := big p w t iw
      rw [e1]
      simp only [sgn]
      simp
      omega
    · rw [mix_out fun ap => disj p ap hp]
      intro s u
      have := big p s t u
      simp only [sgn]
      simp
      omega
  home := home
  home_fine _ p q _ _ := clear p q trivial trivial

/-! ## Solids from arrows

Every part is one row and one column of cubes that meet, drawn in a plane across the axis `x` with a
grid of step 8. Where the row of one part crosses the column of another, a pin of the column sits in
a ring of the row. So nothing can move sideways there. The row runs below the column, above it, or
on both sides of it. That decides which of the two can leave along `x`. -/

/-- A drawing of rows and columns. The column of `p` stands at `u p` and goes from `c p` to `d p`.
The row of `p` lies at `w p` and goes from `a p` to `b p`. -/
structure Layout (P : Type) where
  (u w a b c d : P → Int)
  u_one : ∀ {p q}, u p = u q → p = q
  w_one : ∀ {p q}, w p = w q → p = q
  row_meets : ∀ p, a p ≤ u p ∧ u p ≤ b p
  column_meets : ∀ p, c p ≤ w p ∧ w p ≤ d p
  /-- The row of the first part may run below the column of the second. -/
  low : P → P → Prop
  /-- The row of the first part may run above the column of the second. -/
  high : P → P → Prop
  through : ∀ p q, low p q ∨ high p q

namespace Layout

variable (L : Layout P)

/-- The row of `p` crosses the column of `q`. -/
def Cross (p q : P) : Prop :=
  p ≠ q ∧ (L.a p ≤ L.u q ∧ L.u q ≤ L.b p) ∧ L.c q ≤ L.w p ∧ L.w p ≤ L.d q

def Row (p : P) (s : Cell) : Prop :=
  s z = 8 * L.w p ∧ 8 * L.a p - 3 ≤ s y ∧ s y ≤ 8 * L.b p + 3 ∧ 0 ≤ s x ∧ s x ≤ 4 ∧
  ∀ q, L.Cross p q → 8 * L.u q - 1 ≤ s y → s y ≤ 8 * L.u q + 1 →
    (s x = 0 ∧ L.low p q) ∨ (s x = 4 ∧ L.high p q)

def Column (p : P) (s : Cell) : Prop :=
  s x = 2 ∧ s y = 8 * L.u p ∧ 8 * L.c p - 3 ≤ s z ∧ s z ≤ 8 * L.d p + 3

def Ring (p : P) (s : Cell) : Prop :=
  ∃ q, L.Cross p q ∧ (8 * L.u q - 1 ≤ s y ∧ s y ≤ 8 * L.u q + 1) ∧
    (8 * L.w p - 1 ≤ s z ∧ s z ≤ 8 * L.w p + 1) ∧ ¬ (s y = 8 * L.u q ∧ s z = 8 * L.w p) ∧
    ((s x = 1 ∧ L.low p q) ∨ (s x = 3 ∧ L.high p q))

def Pin (q : P) (s : Cell) : Prop :=
  ∃ p, L.Cross p q ∧ s y = 8 * L.u q ∧ s z = 8 * L.w p ∧
    ((s x = 1 ∧ L.low p q) ∨ (s x = 3 ∧ L.high p q))

/-- The cubes of the part `p`. -/
def Solid (p : P) (s : Cell) : Prop := L.Row p s ∨ L.Column p s ∨ L.Ring p s ∨ L.Pin p s

/-- `p` can not move up past `q`, because it has a cube below one of `q`. -/
def Under (p q : P) : Prop := (L.Cross p q ∧ L.low p q) ∨ (L.Cross q p ∧ L.high q p)

variable {L}

theorem row_side {p q : P} (n : p ≠ q) {s t : Cell} (hs : L.Row p s ∨ L.Ring p s)
    (ht : L.Column q t ∨ L.Pin q t) (ey : s y = t y) (ez : s z = t z) :
    L.Cross p q ∧ ((s x < t x ∧ L.low p q) ∨ (t x < s x ∧ L.high p q)) := by
  rcases hs with ⟨s1, s2, s3, s4, s5, s6⟩ | ⟨r, cr, s1, s2, s3, s4⟩ <;>
    rcases ht with ⟨t1, t2, t3, t4⟩ | ⟨r', cr', t1, t2, t3⟩
  · have cr : L.Cross p q := ⟨n, by omega, by omega⟩
    refine ⟨cr, ?_⟩
    rcases s6 q cr (by omega) (by omega) with ⟨i, j⟩ | ⟨i, j⟩
    · exact .inl ⟨by omega, j⟩
    · exact .inr ⟨by omega, j⟩
  · have e : r' = p := L.w_one (by omega)
    subst e
    refine ⟨cr', ?_⟩
    rcases s6 q cr' (by omega) (by omega) with ⟨i, j⟩ | ⟨i, j⟩
    · exact .inl ⟨by omega, j⟩
    · exact .inr ⟨by omega, j⟩
  · have e : r = q := L.u_one (by omega)
    subst e
    refine ⟨cr, ?_⟩
    rcases s4 with ⟨i, j⟩ | ⟨i, j⟩
    · exact .inl ⟨by omega, j⟩
    · exact .inr ⟨by omega, j⟩
  · have e : r = q := L.u_one (by omega)
    subst e
    have e : r' = p := L.w_one (by omega)
    subst e
    exact (s3 ⟨by omega, by omega⟩).elim

/-- Two parts share a line along `x` only where a row crosses a column, and there one of them is
below the other as the drawing says. -/
theorem line {p q : P} (n : p ≠ q) {s t : Cell} (hs : L.Solid p s) (ht : L.Solid q t)
    (ey : s y = t y) (ez : s z = t z) :
    (s x < t x ∧ L.Under p q) ∨ (t x < s x ∧ L.Under q p) := by
  have side : (L.Row p s ∨ L.Ring p s) ∨ (L.Column p s ∨ L.Pin p s) := by
    rcases hs with h | h | h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  have side' : (L.Row q t ∨ L.Ring q t) ∨ (L.Column q t ∨ L.Pin q t) := by
    rcases ht with h | h | h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  rcases side with hs | hs <;> rcases side' with ht | ht
  · refine (n (L.w_one ?_)).elim
    rcases hs with ⟨s1, _⟩ | ⟨r, _, _, s2, _⟩ <;> rcases ht with ⟨t1, _⟩ | ⟨r', _, _, t2, _⟩ <;>
      omega
  · obtain ⟨c, h⟩ := row_side n hs ht ey ez
    rcases h with ⟨i, j⟩ | ⟨i, j⟩
    · exact .inl ⟨i, .inl ⟨c, j⟩⟩
    · exact .inr ⟨i, .inr ⟨c, j⟩⟩
  · obtain ⟨c, h⟩ := row_side n.symm ht hs ey.symm ez.symm
    rcases h with ⟨i, j⟩ | ⟨i, j⟩
    · exact .inr ⟨i, .inl ⟨c, j⟩⟩
    · exact .inl ⟨i, .inr ⟨c, j⟩⟩
  · refine (n (L.u_one ?_)).elim
    rcases hs with ⟨_, s1, _⟩ | ⟨r, _, s2, _⟩ <;> rcases ht with ⟨_, t1, _⟩ | ⟨r', _, t2, _⟩ <;>
      omega

/-- The cube with the given coordinates. -/
def at' (i j k : Int) : Cell := fun a => match a with | x => i | y => j | z => k

theorem cell_eq {s t : Cell} (h1 : s x = t x) (h2 : s y = t y) (h3 : s z = t z) : s = t :=
  funext fun a => by cases a <;> assumption

/-- `p` has a cube that lies one step along `a` before a cube of `q`. -/
def Touch (L : Layout P) (p q : P) (a : Axis) (n : Int) : Prop :=
  ∃ s, L.Solid p s ∧ L.Solid q fun b => s b + along a n b

theorem touch_back {p q : P} {a : Axis} {n : Int} (h : L.Touch p q a n) : L.Touch q p a (-n) := by
  obtain ⟨s, i, j⟩ := h
  refine ⟨_, j, ?_⟩
  rwa [show (fun b => s b + along a n b + along a (-n) b) = s from funext fun b => by
    by_cases h : b = a
    · subst h; rw [along_self, along_self]; omega
    · rw [along_other h, along_other h]; omega]

theorem touch_up {p q : P} (h : L.Under p q) : L.Touch p q x 1 := by
  rcases h with ⟨c, l⟩ | ⟨c, l⟩
  · refine ⟨at' 0 (8 * L.u q) (8 * L.w p), .inl ⟨rfl, ?_, ?_, ?_, ?_, fun r _ i j => .inl ⟨rfl, ?_⟩⟩,
      .inr (.inr (.inr ⟨p, c, ?_, ?_, .inl ⟨?_, l⟩⟩))⟩
    · have := c.2.1; simp only [at']; omega
    · have := c.2.1; simp only [at']; omega
    · simp only [at']; omega
    · simp only [at']; omega
    · simp only [at'] at i j
      have : r = q := L.u_one (by omega)
      exact this ▸ l
    · simp [at', along]
    · simp [at', along]
    · simp [at', along]
  · refine ⟨at' 3 (8 * L.u p) (8 * L.w q), .inr (.inr (.inr ⟨q, c, rfl, rfl, .inr ⟨rfl, l⟩⟩)),
      .inl ⟨?_, ?_, ?_, ?_, ?_, fun r _ i j => .inr ⟨?_, ?_⟩⟩⟩
    · simp [at', along]
    · have := c.2.1; simp [at', along]; omega
    · have := c.2.1; simp [at', along]; omega
    · simp [at', along]
    · simp [at', along]
    · simp [at', along]
    · simp [at', along] at i j
      have : r = p := L.u_one (by omega)
      exact this ▸ l

theorem touch_side {p q : P} (c : L.Cross p q) {a : Axis} (ha : a ≠ x) {n : Int}
    (hn : n = 1 ∨ n = -1) : L.Touch p q a n := by
  have : ∃ i, (i = 1 ∧ L.low p q) ∨ (i = 3 ∧ L.high p q) := by
    rcases L.through p q with h | h
    · exact ⟨1, .inl ⟨rfl, h⟩⟩
    · exact ⟨3, .inr ⟨rfl, h⟩⟩
  obtain ⟨i, hi⟩ := this
  cases a with
  | x => exact (ha rfl).elim
  | y =>
    refine ⟨at' i (8 * L.u q - n) (8 * L.w p), .inr (.inr (.inl ⟨q, c, ?_, ?_, ?_, hi⟩)),
      .inr (.inr (.inr ⟨p, c, ?_, ?_, ?_⟩))⟩
    · simp only [at']; omega
    · simp only [at']; omega
    · simp only [at']; omega
    · simp [at', along]
    · simp [at', along]
    · simpa [at', along] using hi
  | z =>
    refine ⟨at' i (8 * L.u q) (8 * L.w p - n), .inr (.inr (.inl ⟨q, c, ?_, ?_, ?_, hi⟩)),
      .inr (.inr (.inr ⟨p, c, ?_, ?_, ?_⟩))⟩
    · simp only [at']; omega
    · simp only [at']; omega
    · simp only [at']; omega
    · simp [at', along]
    · simp [at', along]
    · simpa [at', along] using hi

/-- An arrow blocks the first part upward and both parts sideways. -/
theorem touch {p q : P} (h : L.Under p q) {a : Axis} {n : Int} (hn : n = 1 ∨ n = -1)
    (up : a = x → n = 1) : L.Touch p q a n := by
  by_cases ha : a = x
  · subst ha
    rw [up rfl]
    exact touch_up h
  · rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact touch_side c ha hn
    · have := touch_back (touch_side c ha (n := -n) (by omega))
      rwa [Int.neg_neg] at this

theorem bounds {p : P} {s : Cell} (h : L.Solid p s) : (0 ≤ s x ∧ s x ≤ 4) ∧
    (8 * L.a p - 3 ≤ s y ∧ s y ≤ 8 * L.b p + 3) ∧ 8 * L.c p - 3 ≤ s z ∧ s z ≤ 8 * L.d p + 3 := by
  have r := L.row_meets p
  have c := L.column_meets p
  rcases h with ⟨h1, h2, h3, h4, h5, _⟩ | ⟨h1, h2, h3, h4⟩ | ⟨q, k, h1, h2, _, h3⟩ |
    ⟨q, k, h1, h2, h3⟩
  · omega
  · omega
  · have := k.2; omega
  · have := k.2; omega

/-- The part `p` as a body. -/
def body (L : Layout P) (p : P) : Body where
  has := L.Solid p
  some := ⟨at' 2 (8 * L.u p) (8 * L.w p), .inr (.inl ⟨rfl, rfl, by
    have := L.column_meets p; simp only [at']; omega, by
    have := L.column_meets p; simp only [at']; omega⟩)⟩
  small := by
    refine ⟨4 + (8 * L.a p - 3).natAbs + (8 * L.b p + 3).natAbs + (8 * L.c p - 3).natAbs +
      (8 * L.d p + 3).natAbs, fun s a h => ?_⟩
    have := bounds h
    cases a <;> omega

theorem body_clear : Clear (fun _ : P => True) L.body := fun p q _ _ n s i j => by
  rcases line n i j rfl rfl with h | h <;> omega

/-! ### Each part hangs together -/

/-- A walk from cube to cube through common faces, inside the given set of cubes. -/
inductive Trail (X : Cell → Prop) : Cell → Cell → Prop where
  | stay (s) : Trail X s s
  | step {s t} (a : Axis) (n : Int) : (n = 1 ∨ n = -1) → Trail X s t →
      X (fun b => t b + along a n b) → Trail X s fun b => t b + along a n b

theorem Trail.trans {X : Cell → Prop} {s t r : Cell} (h : Trail X s t) (k : Trail X t r) :
    Trail X s r := by
  induction k with
  | stay => exact h
  | step a n hn _ i ih => exact .step a n hn ih i

/-- One step to a neighbour. -/
theorem Trail.next {X : Cell → Prop} {s t r : Cell} (h : Trail X s t) (i : X r) (a : Axis)
    (n : Int) (hn : n = 1 ∨ n = -1) (e : ∀ b, r b = t b + along a n b) : Trail X s r := by
  have : r = fun b => t b + along a n b := funext e
  subst this
  exact .step a n hn h i

/-- A straight line of cubes. -/
theorem Trail.run {X : Cell → Prop} {s t r : Cell} (a : Axis) (n : Nat) (e : Int)
    (he : e = 1 ∨ e = -1) (h : Trail X s t) (i : ∀ m : Nat, m ≤ n → X fun b => t b + along a (e * m) b)
    (er : ∀ b, r b = t b + along a (e * n) b) : Trail X s r := by
  have : ∀ m : Nat, m ≤ n → Trail X s fun b => t b + along a (e * m) b := by
    intro m
    induction m with
    | zero =>
      intro _
      rwa [show (fun b => t b + along a (e * (0 : Nat)) b) = t from funext fun b => by
        unfold along; split <;> simp]
    | succ m ih =>
      intro hm
      refine (ih (by omega)).next (i (m + 1) hm) a e he fun b => ?_
      by_cases hb : b = a
      · subst hb
        rw [along_self, along_self, along_self]
        rcases he with rfl | rfl <;> omega
      · rw [along_other hb, along_other hb, along_other hb]; omega
  have := this n (Nat.le_refl n)
  rwa [show r = fun b => t b + along a (e * n) b from funext er]

/-- Two cubes that differ along one axis only are joined if the line between them is there. -/
theorem Trail.line {X : Cell → Prop} {s t r : Cell} (a : Axis) (h : Trail X s t)
    (o : ∀ b, b ≠ a → r b = t b)
    (i : ∀ q : Cell, (∀ b, b ≠ a → q b = t b) → (t a ≤ q a ∧ q a ≤ r a ∨ r a ≤ q a ∧ q a ≤ t a) →
      X q) : Trail X s r := by
  have split : ∃ e : Int, (e = 1 ∨ e = -1) ∧ r a = t a + e * (r a - t a).natAbs := by
    by_cases h : t a ≤ r a
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  obtain ⟨e, he, k⟩ := split
  refine h.run a (r a - t a).natAbs e he (fun m hm => i _ (fun b hb => ?_) ?_) fun b => ?_
  · show t b + _ = _
    rw [along_other hb]; omega
  · show t a ≤ t a + _ ∧ t a + _ ≤ _ ∨ _ ≤ t a + _ ∧ t a + _ ≤ _
    rw [along_self]
    rcases he with rfl | rfl <;> omega
  · by_cases hb : b = a
    · subst hb; rw [along_self]; exact k
    · rw [along_other hb, o b hb]; omega

/-- The middle of the part `p`, where its row meets its column. -/
def center (L : Layout P) (p : P) : Cell := at' 2 (8 * L.u p) (8 * L.w p)

theorem row_trail {p : P} {s : Cell} (h : L.Row p s) : Trail (L.Solid p) (L.center p) s := by
  have rm := L.row_meets p
  -- near its own column the row is full
  have own : ∀ t : Cell, t z = 8 * L.w p → 8 * L.u p - 1 ≤ t y → t y ≤ 8 * L.u p + 1 → 0 ≤ t x →
      t x ≤ 4 → L.Row p t := fun t t1 t2 t3 t4 t5 =>
    ⟨t1, by omega, by omega, t4, t5, fun q c i j => (c.1 (L.u_one (by omega))).elim⟩
  have key : ∀ n : Nat, ∀ s : Cell, L.Row p s → (s y - 8 * L.u p).natAbs = n →
      Trail (L.Solid p) (L.center p) s := by
    intro n
    induction n with
    | zero =>
      intro s h e
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
      refine (Trail.stay _).line x (fun b hb => ?_) fun q o i => .inl (own q ?_ ?_ ?_ ?_ ?_)
      · cases b with
        | x => exact (hb rfl).elim
        | y => show s y = 8 * L.u p; omega
        | z => show s z = 8 * L.w p; omega
      all_goals
        have o1 : q y = 8 * L.u p := o y (by decide)
        have o2 : q z = 8 * L.w p := o z (by decide)
        have o3 : L.center p x = 2 := rfl
        omega
    | succ n ih =>
      intro s h e
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      -- one step back towards the middle
      have back : ∃ m : Int, (m = 1 ∨ m = -1) ∧ (s y - m - 8 * L.u p).natAbs = n ∧
          (8 * L.a p - 3 ≤ s y - m ∧ s y - m ≤ 8 * L.b p + 3) := by
        by_cases hh : 8 * L.u p ≤ s y
        · exact ⟨1, .inl rfl, by omega, by omega⟩
        · exact ⟨-1, .inr rfl, by omega, by omega⟩
      obtain ⟨m, hm, e', r'⟩ := back
      by_cases near : ∃ q, L.Cross p q ∧ 8 * L.u q - 1 ≤ s y ∧ s y ≤ 8 * L.u q + 1
      · obtain ⟨q, c, q1, q2⟩ := near
        have l := h6 q c q1 q2
        refine (ih (at' (s x) (s y - m) (s z)) ⟨h1, r'.1, r'.2, h4, h5, fun r cr i j => ?_⟩ e').next
          (.inl ⟨h1, h2, h3, h4, h5, h6⟩) y m hm fun b => ?_
        · simp only [at'] at i j ⊢
          have : r = q := L.u_one (by omega)
          exact this ▸ l
        · cases b <;> simp [at', along]
      · have full : ∀ i : Int, 0 ≤ i → i ≤ 4 → L.Row p (at' i (s y) (s z)) := fun i i1 i2 =>
          ⟨h1, h2, h3, i1, i2, fun q c j k => (near ⟨q, c, j, k⟩).elim⟩
        have some : ∃ i : Int, 0 ≤ i ∧ i ≤ 4 ∧ L.Row p (at' i (s y - m) (s z)) := by
          by_cases near' : ∃ q, L.Cross p q ∧ 8 * L.u q - 1 ≤ s y - m ∧ s y - m ≤ 8 * L.u q + 1
          · obtain ⟨q, c, q1, q2⟩ := near'
            rcases L.through p q with l | l
            · refine ⟨0, by omega, by omega, h1, r'.1, r'.2, by simp only [at']; omega,
                by simp only [at']; omega, fun r cr i j => .inl ⟨rfl, ?_⟩⟩
              simp only [at'] at i j
              have : r = q := L.u_one (by omega)
              exact this ▸ l
            · refine ⟨4, by omega, by omega, h1, r'.1, r'.2, by simp only [at']; omega,
                by simp only [at']; omega, fun r cr i j => .inr ⟨rfl, ?_⟩⟩
              simp only [at'] at i j
              have : r = q := L.u_one (by omega)
              exact this ▸ l
          · exact ⟨0, by omega, by omega, h1, r'.1, r'.2, by simp only [at']; omega,
              by simp only [at']; omega, fun q c j k => (near' ⟨q, c, j, k⟩).elim⟩
        obtain ⟨i, i1, i2, hi⟩ := some
        have t1 := ih _ hi e'
        have t2 : Trail (L.Solid p) (L.center p) (at' i (s y) (s z)) :=
          t1.next (.inl (full i i1 i2)) y m hm fun b => by cases b <;> simp [at', along]
        refine t2.line x (fun b hb => ?_) fun q o j => ?_
        · cases b with
          | x => exact (hb rfl).elim
          | y => rfl
          | z => rfl
        · have o1 : q y = s y := o y (by decide)
          have o2 : q z = s z := o z (by decide)
          have o3 : at' i (s y) (s z) x = i := rfl
          have := full (q x) (by omega) (by omega)
          rw [show q = at' (q x) (s y) (s z) from cell_eq rfl o1 o2]
          exact .inl this
  exact key _ s h rfl

theorem column_trail {p : P} {s : Cell} (h : L.Column p s) :
    Trail (L.Solid p) (L.center p) s := by
  have cm := L.column_meets p
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (Trail.stay _).line z (fun b hb => ?_) fun q o i => .inr (.inl ⟨?_, ?_, ?_, ?_⟩)
  · cases b with
    | x => exact h1
    | y => exact h2
    | z => exact (hb rfl).elim
  all_goals
    have o1 : q y = 8 * L.u p := o y (by decide)
    have o2 : q x = 2 := o x (by decide)
    have o3 : L.center p z = 8 * L.w p := rfl
    omega

/-- Every part is connected through faces. -/
theorem solid_trail {p : P} {s : Cell} (h : L.Solid p s) :
    Trail (L.Solid p) (L.center p) s := by
  rcases h with h | h | ⟨q, c, h1, h2, h3, h4⟩ | ⟨q, c, h1, h2, h3⟩
  · exact row_trail h
  · exact column_trail h
  · -- first the two ring cubes that stand on the row, then up or down, then to the middle
    have hx : (s x = 1 ∧ L.low p q) ∨ (s x = 3 ∧ L.high p q) := h4
    have ring : ∀ j k : Int, -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → ¬ (j = 0 ∧ k = 0) →
        L.Solid p (at' (s x) (8 * L.u q + j) (8 * L.w p + k)) := fun j k a b c' d n =>
      .inr (.inr (.inl ⟨q, c, by simp only [at']; omega, by simp only [at']; omega,
        by simp only [at']; omega, hx⟩))
    have foot : ∀ j : Int, j = 1 ∨ j = -1 →
        Trail (L.Solid p) (L.center p) (at' (s x) (8 * L.u q + j) (8 * L.w p + 0)) := by
      intro j hj
      have cr := c.2.1
      rcases hx with ⟨e, l⟩ | ⟨e, l⟩
      · have r : L.Row p (at' 0 (8 * L.u q + j) (8 * L.w p)) :=
          ⟨rfl, by simp only [at']; omega, by simp only [at']; omega, by simp only [at']; omega,
            by simp only [at']; omega, fun r _ i k => .inl ⟨rfl, by
              simp only [at'] at i k
              have : r = q := L.u_one (by omega)
              exact this ▸ l⟩⟩
        refine (row_trail r).next (ring j 0 (by omega) (by omega) (by omega) (by omega) (by omega))
          x 1 (.inl rfl) fun b => ?_
        cases b <;> simp [at', along, e]
      · have r : L.Row p (at' 4 (8 * L.u q + j) (8 * L.w p)) :=
          ⟨rfl, by simp only [at']; omega, by simp only [at']; omega, by simp only [at']; omega,
            by simp only [at']; omega, fun r _ i k => .inr ⟨rfl, by
              simp only [at'] at i k
              have : r = q := L.u_one (by omega)
              exact this ▸ l⟩⟩
        refine (row_trail r).next (ring j 0 (by omega) (by omega) (by omega) (by omega) (by omega))
          x (-1) (.inr rfl) fun b => ?_
        cases b <;> simp [at', along, e]
    have corner : ∀ j k : Int, j = 1 ∨ j = -1 → -1 ≤ k → k ≤ 1 →
        Trail (L.Solid p) (L.center p) (at' (s x) (8 * L.u q + j) (8 * L.w p + k)) := by
      intro j k hj k1 k2
      by_cases hk : k = 0
      · subst hk; exact foot j hj
      · refine (foot j hj).next (ring j k (by omega) (by omega) k1 k2 (by omega)) z k (by omega)
          fun b => ?_
        cases b <;> simp [at', along]
    have es : s = at' (s x) (8 * L.u q + (s y - 8 * L.u q)) (8 * L.w p + (s z - 8 * L.w p)) :=
      cell_eq rfl (by simp only [at']; omega) (by simp only [at']; omega)
    by_cases hy : s y = 8 * L.u q
    · rw [es]
      refine (corner 1 (s z - 8 * L.w p) (.inl rfl) (by omega) (by omega)).next
        (ring _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) y (-1) (.inr rfl)
        fun b => ?_
      cases b <;> simp [at', along] <;> omega
    · rw [es]
      exact corner _ _ (by omega) (by omega) (by omega)
  · -- the pin stands on the column
    have cr := c.2.2
    have k : L.Column p (at' 2 (8 * L.u p) (8 * L.w q)) :=
      ⟨rfl, rfl, by simp only [at']; omega, by simp only [at']; omega⟩
    rcases h3 with ⟨e, l⟩ | ⟨e, l⟩
    · exact (column_trail k).next (.inr (.inr (.inr ⟨q, c, h1, h2, .inl ⟨e, l⟩⟩))) x (-1) (.inr rfl)
        fun b => by cases b <;> simp [at', along] <;> omega
    · exact (column_trail k).next (.inr (.inr (.inr ⟨q, c, h1, h2, .inr ⟨e, l⟩⟩))) x 1 (.inl rfl)
        fun b => by cases b <;> simp [at', along] <;> omega

end Layout
end LockedClumps
