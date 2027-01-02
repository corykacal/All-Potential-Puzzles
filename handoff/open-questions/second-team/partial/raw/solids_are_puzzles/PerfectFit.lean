-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# A perfect fit has the same connections as every small enough gap

Take parts that fit perfectly, and make them smaller by a gap. The smaller the gap, the fewer poses
are free. This file compares the free poses with no gap at all, where the parts may touch, with the
free poses at small gaps.

**What the words mean.** `X` is a compact Hausdorff space. For solids it is a closed and bounded
region of poses, one place and one turn for every part. `F 0, F 1, F 2, ...` are closed sets of
poses, each inside the one before. Think of `F n` as the poses that are free at the n-th gap, where
the gaps go down to zero, possibly only those with one fixed light on. `Meet F` is what is left in
the end. For solids that are allowed to touch this is the set of free poses of the perfect fit.
`Joined S x y` says that one connected subset of `S` contains both `x` and `y`. For semialgebraic
sets this means that a path in `S` leads from `x` to `y`.

**What is proved.**
* `perfect_fit`. Two poses of the perfect fit are joined there exactly when they are joined at
  every gap. So a perfect fit never cuts a connection that exists at all gaps.
* `small_gap`. If two poses are not joined in the perfect fit, then there is a gap from which on
  they are not joined at any smaller gap.
* `one_gap`. For finitely many poses one gap does it for all pairs at the same time: at this gap and
  at all smaller ones they are joined exactly as in the perfect fit.
* `still_there`. If a decreasing family of closed sets never becomes empty, something is left in
  the perfect fit. So a region that exists at every gap also exists in the perfect fit.

**What is not proved here.** How small the gap has to be. That finitely many poses are enough for
all regions, which needs semialgebraic shapes. Nothing is said about sets that are not closed, such
as the poses in which no light is on, and there the statement is false without a further condition.
Lean 4.12, core library only.
-/

namespace PerfectFit

/-- A compact Hausdorff space, given by its open sets. `compact` is compactness for families of
open sets in which any two members lie in a third. Adding all finite unions to a family turns the
usual form into this one. -/
class Space (X : Type) where
  Open : (X → Prop) → Prop
  all : Open fun _ => True
  inter : ∀ {U V}, Open U → Open V → Open fun x => U x ∧ V x
  union : ∀ {F : (X → Prop) → Prop}, (∀ U, F U → Open U) → Open fun x => ∃ U, F U ∧ U x
  apart : ∀ {x y : X}, x ≠ y → ∃ U V, Open U ∧ Open V ∧ U x ∧ V y ∧ ∀ z, U z → V z → False
  compact : ∀ {F : (X → Prop) → Prop}, (∀ U, F U → Open U) → (∃ U, F U) →
    (∀ U V, F U → F V → ∃ W, F W ∧ ∀ x, U x ∨ V x → W x) → (∀ x, ∃ U, F U ∧ U x) →
    ∃ U, F U ∧ ∀ x, U x

open Space

variable {X : Type} [Space X]

/-- A set is closed if the rest is open. -/
def Closed (K : X → Prop) : Prop := Open fun x => ¬ K x

/-- A set is connected if two open sets that share none of its points cannot both meet it and
cover it. -/
def Connected (S : X → Prop) : Prop :=
  ∀ U V, Open U → Open V → (∀ x, S x → U x ∨ V x) → (∀ x, S x → U x → V x → False) →
    ∀ x y, S x → S y → U x → V y → False

/-- One connected part of `S` contains both points. -/
def Joined (S : X → Prop) (x y : X) : Prop :=
  ∃ C, Connected C ∧ (∀ z, C z → S z) ∧ C x ∧ C y

/-- What is left in the end. -/
def Meet (F : Nat → X → Prop) : X → Prop := fun x => ∀ n, F n x

theorem open_congr {U V : X → Prop} (h : ∀ x, U x ↔ V x) (o : Open U) : Open V := by
  have : U = V := funext fun x => propext (h x)
  rwa [← this]

theorem open_or {U V : X → Prop} (u : Open U) (v : Open V) : Open fun x => U x ∨ V x := by
  refine open_congr (fun x => ?_) (union (F := fun W => W = U ∨ W = V) (by
    rintro W (rfl | rfl) <;> assumption))
  constructor
  · rintro ⟨W, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨U, Or.inl rfl, h⟩
    · exact ⟨V, Or.inr rfl, h⟩

/-- A point outside a closed set can be put in an open set away from it. -/
theorem point_apart {A : X → Prop} (ca : Closed A) {b : X} (hb : ¬ A b) :
    ∃ U V, Open U ∧ Open V ∧ (∀ x, A x → U x) ∧ V b ∧ ∀ z, U z → V z → False := by
  let F : (X → Prop) → Prop := fun W => ∃ U V, Open U ∧ Open V ∧ V b ∧
    (∀ z, U z → V z → False) ∧ W = fun x => U x ∨ ¬ A x
  have hF : ∀ W, F W → Open W := by
    rintro W ⟨U, V, u, _, _, _, rfl⟩; exact open_or u ca
  obtain ⟨W, ⟨U, V, u, v, vb, d, rfl⟩, h⟩ := compact hF
    ⟨_, fun _ => False, fun _ => True,
      open_congr (fun x => by simp) (union (F := fun _ : X → Prop => False) (by simp)), all,
      trivial, fun _ h _ => h, rfl⟩
    (by
      rintro _ _ ⟨U, V, u, v, vb, d, rfl⟩ ⟨U', V', u', v', vb', d', rfl⟩
      refine ⟨_, ⟨fun x => U x ∨ U' x, fun x => V x ∧ V' x, open_or u u', inter v v', ⟨vb, vb'⟩,
        fun z h h' => h.elim (fun a => d z a h'.1) fun a => d' z a h'.2, rfl⟩, ?_⟩
      rintro x ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
    (by
      intro x
      by_cases hx : A x
      · obtain ⟨U, V, u, v, ux, vb, d⟩ := apart (x := x) (y := b) (fun e => hb (e ▸ hx))
        exact ⟨_, ⟨U, V, u, v, vb, d, rfl⟩, Or.inl ux⟩
      · refine ⟨_, ⟨fun _ => False, fun _ => True,
          open_congr (fun x => by simp) (union (F := fun _ : X → Prop => False) (by simp)), all,
          trivial, fun _ h _ => h, rfl⟩, Or.inr hx⟩)
  exact ⟨U, V, u, v, fun x hx => (h x).resolve_right fun n => n hx, vb, d⟩

/-- Two closed sets without a common point lie in two open sets without a common point. -/
theorem sets_apart {A B : X → Prop} (ca : Closed A) (cb : Closed B) (ab : ∀ x, A x → B x → False) :
    ∃ U V, Open U ∧ Open V ∧ (∀ x, A x → U x) ∧ (∀ x, B x → V x) ∧ ∀ z, U z → V z → False := by
  let F : (X → Prop) → Prop := fun W => ∃ U V, Open U ∧ Open V ∧ (∀ x, A x → U x) ∧
    (∀ z, U z → V z → False) ∧ W = fun x => V x ∨ ¬ B x
  have hF : ∀ W, F W → Open W := by
    rintro W ⟨U, V, _, v, _, _, rfl⟩; exact open_or v cb
  have none : F fun x => False ∨ ¬ B x := ⟨fun _ => True, fun _ => False, all,
    open_congr (fun x => by simp) (union (F := fun _ : X → Prop => False) (by simp)),
    fun _ _ => trivial, fun _ _ h => h, rfl⟩
  obtain ⟨W, ⟨U, V, u, v, au, d, rfl⟩, h⟩ := compact hF ⟨_, none⟩
    (by
      rintro _ _ ⟨U, V, u, v, au, d, rfl⟩ ⟨U', V', u', v', au', d', rfl⟩
      refine ⟨_, ⟨fun x => U x ∧ U' x, fun x => V x ∨ V' x, inter u u', open_or v v',
        fun x h => ⟨au x h, au' x h⟩,
        fun z h h' => h'.elim (fun a => d z h.1 a) fun a => d' z h.2 a, rfl⟩, ?_⟩
      rintro x ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
    (by
      intro x
      by_cases hx : B x
      · obtain ⟨U, V, u, v, au, vx, d⟩ := point_apart ca (b := x) fun h => ab x h hx
        exact ⟨_, ⟨U, V, u, v, au, d, rfl⟩, Or.inl vx⟩
      · exact ⟨_, none, Or.inr hx⟩)
  exact ⟨U, V, u, v, au, fun x hx => (h x).resolve_right fun n => n hx, d⟩

/-- **A region that exists at every gap exists in the perfect fit.** More exactly: if the closed
sets `K n` shrink and an open set contains all that is left in the end, it contains some `K n`. -/
theorem caught {K : Nat → X → Prop} (closed : ∀ n, Closed (K n))
    (less : ∀ m n, m ≤ n → ∀ x, K n x → K m x) {U : X → Prop} (u : Open U)
    (h : ∀ x, Meet K x → U x) : ∃ n, ∀ x, K n x → U x := by
  obtain ⟨W, ⟨n, rfl⟩, h'⟩ := compact (F := fun W => ∃ n, W = fun x => U x ∨ ¬ K n x)
    (by rintro W ⟨n, rfl⟩; exact open_or u (closed n)) ⟨_, 0, rfl⟩
    (by
      rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨_, ⟨m + n, rfl⟩, ?_⟩
      rintro x ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr fun h' => h (less m _ (by omega) x h')
      · exact Or.inl h
      · exact Or.inr fun h' => h (less n _ (by omega) x h'))
    (by
      intro x
      by_cases hx : Meet K x
      · exact ⟨_, ⟨0, rfl⟩, Or.inl (h x hx)⟩
      · obtain ⟨n, hn⟩ := Classical.not_forall.1 hx
        exact ⟨_, ⟨n, rfl⟩, Or.inr hn⟩)
  exact ⟨n, fun x hx => (h' x).resolve_right fun a => a hx⟩

theorem still_there {K : Nat → X → Prop} (closed : ∀ n, Closed (K n))
    (less : ∀ m n, m ≤ n → ∀ x, K n x → K m x) (some : ∀ n, ∃ x, K n x) : ∃ x, Meet K x := by
  apply Classical.byContradiction
  intro h
  have none : Open fun _ : X => False :=
    open_congr (fun x => by simp) (union (F := fun _ : X → Prop => False) (by simp))
  obtain ⟨n, hn⟩ := caught closed less none fun x hx => h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := some n
  exact hn x hx

/-- The points in every closed set around `S`, written with open sets. -/
def Closure (S : X → Prop) : X → Prop := fun z => ∀ U, Open U → U z → ∃ x, S x ∧ U x

theorem closure_closed (S : X → Prop) : Closed (Closure S) := by
  refine open_congr (fun z => ?_)
    (union (F := fun U => Open U ∧ ∀ x, S x → ¬ U x) fun U h => h.1)
  constructor
  · rintro ⟨U, ⟨u, h⟩, uz⟩ c
    obtain ⟨x, sx, ux⟩ := c U u uz
    exact h x sx ux
  · intro h
    obtain ⟨U, hU⟩ := Classical.not_forall.1 h
    obtain ⟨u, hU⟩ := Classical.not_imp.1 hU
    obtain ⟨uz, hU⟩ := Classical.not_imp.1 hU
    exact ⟨U, ⟨u, fun x sx ux => hU ⟨x, sx, ux⟩⟩, uz⟩

theorem subset_closure {S : X → Prop} {x : X} (h : S x) : Closure S x := fun _ _ ux => ⟨x, h, ux⟩

theorem closure_least {S K : X → Prop} (c : Closed K) (h : ∀ x, S x → K x) {x : X}
    (hx : Closure S x) : K x := by
  apply Classical.byContradiction
  intro n
  obtain ⟨y, sy, ny⟩ := hx _ c n
  exact ny (h y sy)

theorem closure_connected {S : X → Prop} (c : Connected S) : Connected (Closure S) := by
  intro U V u v cover apart x y cx cy ux vy
  obtain ⟨a, sa, ua⟩ := cx U u ux
  obtain ⟨b, sb, vb⟩ := cy V v vy
  exact c U V u v (fun z h => cover z (subset_closure h)) (fun z h => apart z (subset_closure h))
    a b sa sb ua vb

/-- All points joined to `x` form a connected set. -/
theorem joined_connected (S : X → Prop) (x : X) : Connected (Joined S x) := by
  intro U V u v cover apart a b ja jb ua vb
  obtain ⟨A, ca, sa, ax, aa⟩ := ja
  obtain ⟨B, cb, sb, bx, bb⟩ := jb
  have inA : ∀ z, A z → Joined S x z := fun z h => ⟨A, ca, sa, ax, h⟩
  have inB : ∀ z, B z → Joined S x z := fun z h => ⟨B, cb, sb, bx, h⟩
  rcases cover x (inA x ax) with h | h
  · exact cb U V u v (fun z h => cover z (inB z h)) (fun z h => apart z (inB z h)) x b bx bb h vb
  · exact ca U V u v (fun z h => cover z (inA z h)) (fun z h => apart z (inA z h)) a x aa ax ua h

theorem joined_closed {S : X → Prop} (c : Closed S) (x : X) : Closed (Joined S x) := by
  by_cases sx : Joined S x x
  · refine open_congr (fun z => ?_) (closure_closed (Joined S x))
    refine not_congr ⟨fun h => ?_, subset_closure⟩
    refine ⟨Closure (Joined S x), closure_connected (joined_connected S x),
      fun y hy => closure_least c ?_ hy, subset_closure sx, h⟩
    rintro y ⟨_, _, sub, _, hy⟩; exact sub y hy
  · refine open_congr (fun z => ?_) (all (X := X))
    exact ⟨fun _ ⟨C, cc, sub, cx, _⟩ => sx ⟨C, cc, sub, cx, cx⟩, fun _ => trivial⟩

theorem Joined.wider {S S' : X → Prop} (h : ∀ z, S z → S' z) {x y : X} (j : Joined S x y) :
    Joined S' x y := by
  obtain ⟨C, cc, sub, cx, cy⟩ := j
  exact ⟨C, cc, fun z hz => h z (sub z hz), cx, cy⟩

/-- **The perfect fit.** Two poses are joined in the perfect fit exactly when they are joined at
every gap. -/
theorem perfect_fit {F : Nat → X → Prop} (closed : ∀ n, Closed (F n))
    (less : ∀ m n, m ≤ n → ∀ x, F n x → F m x) (x y : X) :
    Joined (Meet F) x y ↔ ∀ n, Joined (F n) x y := by
  refine ⟨fun h n => h.wider fun z hz => hz n, fun h => ?_⟩
  let K : Nat → X → Prop := fun n => Joined (F n) x
  have kc : ∀ n, Closed (K n) := fun n => joined_closed (closed n) x
  have kl : ∀ m n, m ≤ n → ∀ z, K n z → K m z := fun m n mn z j => j.wider (less m n mn)
  have xx : ∀ n, K n x := fun n => by
    obtain ⟨C, cc, sub, cx, _⟩ := h n; exact ⟨C, cc, sub, cx, cx⟩
  refine ⟨Meet K, ?_, fun z hz n => ?_, xx, h⟩
  · intro U V u v cover apart a b ha hb ua vb
    have whole : Closed (Meet K) := by
      refine open_congr (fun z => ?_) (union (F := fun W => ∃ n, W = fun x => ¬ K n x) (by
        rintro W ⟨n, rfl⟩; exact kc n))
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, h⟩ h'; exact h (h' n)
      · intro h'
        obtain ⟨n, hn⟩ := Classical.not_forall.1 h'
        exact ⟨_, ⟨n, rfl⟩, hn⟩
    have without : ∀ {W : X → Prop}, Open W → Closed fun z => Meet K z ∧ ¬ W z := fun {W} w =>
      open_congr (fun z => by
        constructor
        · rintro (h | h) ⟨h1, h2⟩
          · exact h h1
          · exact h2 h
        · intro h
          by_cases hz : Meet K z
          · exact Or.inr (Classical.byContradiction fun n => h ⟨hz, n⟩)
          · exact Or.inl hz) (open_or whole w)
    obtain ⟨U', V', u', v', hu, hv, d⟩ := sets_apart (without v) (without u) (by
      rintro z ⟨h, nv⟩ ⟨_, nu⟩
      rcases cover z h with c | c
      · exact nu c
      · exact nv c)
    have into : ∀ z, Meet K z → U' z ∨ V' z := by
      intro z hz
      by_cases c : V z
      · exact Or.inr (hv z ⟨hz, fun c' => apart z hz c' c⟩)
      · exact Or.inl (hu z ⟨hz, c⟩)
    obtain ⟨n, hn⟩ := caught kc kl (open_or u' v') into
    exact joined_connected (F n) x U' V' u' v' hn (fun z _ => d z) a b (ha n) (hb n)
      (hu a ⟨ha, apart a ha ua⟩) (hv b ⟨hb, fun c => apart b hb c vb⟩)
  · obtain ⟨_, _, sub, _, hy⟩ := hz n; exact sub z hy

/-- If two poses are not joined in the perfect fit, they are not joined at any small gap. -/
theorem small_gap {F : Nat → X → Prop} (closed : ∀ n, Closed (F n))
    (less : ∀ m n, m ≤ n → ∀ x, F n x → F m x) {x y : X} (h : ¬ Joined (Meet F) x y) :
    ∃ N, ∀ n, N ≤ n → ¬ Joined (F n) x y := by
  obtain ⟨N, hN⟩ := Classical.not_forall.1 fun a => h ((perfect_fit closed less x y).2 a)
  exact ⟨N, fun n hn j => hN (j.wider (less N n hn))⟩

/-- **One gap for finitely many poses.** From some gap on, all smaller gaps join these poses
exactly as the perfect fit does. -/
theorem one_gap {F : Nat → X → Prop} (closed : ∀ n, Closed (F n))
    (less : ∀ m n, m ≤ n → ∀ x, F n x → F m x) (l : List X) :
    ∃ N, ∀ n, N ≤ n → ∀ x, x ∈ l → ∀ y, y ∈ l → (Joined (F n) x y ↔ Joined (Meet F) x y) := by
  have pair : ∀ x y, ∃ N, ∀ n, N ≤ n → (Joined (F n) x y ↔ Joined (Meet F) x y) := by
    intro x y
    by_cases h : Joined (Meet F) x y
    · exact ⟨0, fun n _ => ⟨fun _ => h, fun h => h.wider fun z hz => hz n⟩⟩
    · obtain ⟨N, hN⟩ := small_gap closed less h
      exact ⟨N, fun n hn => ⟨fun j => absurd j (hN n hn), fun j => absurd j h⟩⟩
  have row : ∀ (x : X) (l : List X), ∃ N, ∀ n, N ≤ n → ∀ y, y ∈ l →
      (Joined (F n) x y ↔ Joined (Meet F) x y) := by
    intro x l
    induction l with
    | nil => exact ⟨0, fun _ _ y hy => by simp at hy⟩
    | cons a l ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨N', hN'⟩ := pair x a
      refine ⟨N + N', fun n hn y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hN' n (by omega)
      · exact hN n (by omega) y hy
  have table : ∀ k : List X, ∃ N, ∀ n, N ≤ n → ∀ x, x ∈ k → ∀ y, y ∈ l →
      (Joined (F n) x y ↔ Joined (Meet F) x y) := by
    intro k
    induction k with
    | nil => exact ⟨0, fun _ _ x hx => by simp at hx⟩
    | cons a k ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨N', hN'⟩ := row a l
      refine ⟨N + N', fun n hn x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hN' n (by omega)
      · exact hN n (by omega) x hx
  exact table l

/-- The definitions are not empty: one point is such a space. -/
instance : Space Unit where
  Open _ := True
  all := trivial
  inter _ _ := trivial
  union _ := trivial
  apart h := absurd rfl h
  compact _ _ _ cover := by
    obtain ⟨U, hU, h⟩ := cover ()
    exact ⟨U, hU, fun _ => h⟩

end PerfectFit

#print axioms PerfectFit.perfect_fit
#print axioms PerfectFit.small_gap
#print axioms PerfectFit.one_gap
#print axioms PerfectFit.still_there
