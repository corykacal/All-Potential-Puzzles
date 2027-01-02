-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Departure

/-!
Finite and point-set steps behind research/universal/departure_limits.md and
research/universal/departure_limits_movers.md. Topological spaces, continuity and
connectedness are those of Departure.lean.

* `preimage_connected`: a closed onto reading with connected fibers pulls connected sets
  back to connected sets. This is the first half of the approximate lifting lemma.
* `glued_lift`: poses chosen off some exceptional readings, each with a single pose,
  extend to a continuous lift at all times, however often the request returns to them.
* `few_sheets`: near one pose a lift can visit at most as many sheets of a covering over
  one direction as the poses of that direction have connected pieces. `no_endless_winding`
  is the contradiction used for the finite group condition.
* `change_charts`: along a walk through simplices, each a face of the next or the other
  way around, one can pass from any vertex of the first to any vertex of the last through
  vertices of the simplex in use.
* `slice_bordered`, `slice_closed`, `enough_parts`: arithmetic of the dimension recursion
  and of the count of loose parts.

The dimension estimate, general position, the manifolds and the mechanisms themselves are
in the notes and not here.
-/
namespace DepartureLimits
open Departure Departure.Top

variable {X Y K W L I : Type} [Top X] [Top Y] [Top K] [Top W] [Top L] [Top I]

/-! ### Closed readings -/

/-- A map is closed when the readings all of whose poses lie in an open set form an open set. -/
def ClosedMap (r : X → K) := ∀ U, Op U → Op fun k => ∀ x, r x = k → U x

theorem empty_open : Op (fun _ : X => False) := around fun _ h => h.elim

theorem preimage_connected {r : X → K} (closed : ClosedMap r) (onto : ∀ k, ∃ x, r x = k)
    (fibers : ∀ k, Connected fun x => r x = k) {V : K → Prop} (hV : Connected V) :
    Connected fun x => V (r x) := by
  intro A B oA oB cover apart a b ha hb hA hB
  -- each fiber over V lies in A or in B
  have side (k : K) (hk : V k) : (∀ x, r x = k → A x) ∨ (∀ x, r x = k → B x) := by
    by_cases all : ∀ x, r x = k → A x
    · exact .inl all
    refine .inr fun y hy => ?_
    obtain ⟨z,hz⟩ := Classical.not_forall.mp all
    obtain ⟨ez,nz⟩ := Classical.not_imp.mp hz
    have bz : B z := (cover z (show V (r z) from ez.symm ▸ hk)).resolve_left nz
    rcases cover y (show V (r y) from hy.symm ▸ hk) with ay | h
    · exact (fibers k A B oA oB (fun x hx => cover x (show V (r x) from hx.symm ▸ hk))
        (fun x hx => apart x (show V (r x) from hx.symm ▸ hk)) y z hy ez ay bz).elim
    · exact h
  refine hV _ _ (closed A oA) (closed B oB) side ?_ (r a) (r b) ha hb ?_ ?_
  · intro k hk h h'
    obtain ⟨x,hx⟩ := onto k
    exact apart x (show V (r x) from hx.symm ▸ hk) (h x hx) (h' x hx)
  · rcases side _ ha with h | h
    · exact h
    · exact (apart a ha hA (h a rfl)).elim
  · rcases side _ hb with h | h
    · exact (apart b hb (h b rfl) hB).elim
    · exact h

/-- Continuity of a function on an open set of arguments. -/
def ContOn (J : I → Prop) (f : I → X) := ∀ U, Op U → Op fun t => J t ∧ U (f t)

/-- The glued lift. `tips` are readings with a single pose. The request `γ` may meet them at
any closed set of times. Off those times a lift `β` is given and continuous. -/
theorem glued_lift {r : X → K} (closed : ClosedMap r) (tips : K → Prop)
    (single : ∀ x y, tips (r x) → r y = r x → y = x) {γ : I → K} (cγ : Cont γ)
    {β : I → X} (lift : ∀ t, r (β t) = γ t)
    (off : ContOn (fun t => ¬ tips (γ t)) β) : Cont β := by
  intro U oU
  apply around
  intro t ht
  by_cases tip : tips (γ t)
  · refine ⟨_,cγ _ (closed U oU),?_,fun s hs => hs (β s) (lift s)⟩
    intro x hx
    have : x = β t := single (β t) x (by rw [lift]; exact tip) (by rw [hx,lift])
    exact this ▸ ht
  · exact ⟨_,off U oU,⟨tip,ht⟩,fun s hs => hs.2⟩

/-! ### Winding and sheets -/

/-- The poses of `N`, near a given pose, carry a continuous choice `g` of a sheet. The
poses over the direction `q` consist of `n` connected pieces. In the note `N` is the
complement of the deleted poses in a small ball and finiteness comes from algebra. -/
structure Sheets (g : X → W) (p : W → L) (N : X → Prop) (q : L) (n : Nat) where
  cont : ContOn N g
  pieces : Fin n → X → Prop
  connected : ∀ d, Connected (pieces d)
  inside : ∀ d x, pieces d x → N x ∧ p (g x) = q
  cover : ∀ x, N x → p (g x) = q → ∃ d, pieces d x

/-- What is used of a covering with a transitive deck group. -/
structure Cover (p : W → L) where
  inj : ∀ w, ∃ U, Op U ∧ U w ∧ ∀ a b, U a → U b → p a = p b → a = b
  separate : ∀ a b, p a = p b → a ≠ b → ∃ U V, Op U ∧ Op V ∧ U a ∧ V b ∧ ∀ w, U w → V w → False
  deck : ∀ a b, p a = p b → ∃ d : W → W, Cont d ∧ (∀ w, p (d w) = p w) ∧
    (∀ w w', d w = d w' → w = w') ∧ d a = b

theorem Sheets.constant {g : X → W} {p : W → L} {N : X → Prop} {q : L} {n : Nat}
    (S : Sheets g p N q n) (C : Cover p) (d : Fin n) {x y : X}
    (hx : S.pieces d x) (hy : S.pieces d y) : g x = g y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨O,oO,hO,inj⟩ := C.inj (g x)
  let other := fun w => ∃ V, Op V ∧ V w ∧ ∀ a, V a → p a = q → a = g x → False
  have oOther : Op other := by
    apply around
    rintro w ⟨V,oV,hV,no⟩
    exact ⟨V,oV,hV,fun a ha => ⟨V,oV,ha,no⟩⟩
  refine S.connected d _ _ (S.cont O oO) (S.cont other oOther) ?_ ?_ x y hx hy
    ⟨(S.inside d x hx).1,hO⟩ ⟨(S.inside d y hy).1,?_⟩
  · intro z hz
    have iz := S.inside d z hz
    by_cases e : g z = g x
    · exact .inl ⟨iz.1,show O (g z) by rw [e]; exact hO⟩
    obtain ⟨V,V',oV,_,hV,hV',dis⟩ := C.separate (g z) (g x)
      (iz.2.trans (S.inside d x hx).2.symm) e
    exact .inr ⟨iz.1,V,oV,hV,fun a ha _ e' => dis a ha (e' ▸ hV')⟩
  · rintro z hz ⟨_,h⟩ ⟨_,V,_,hV,no⟩
    have iz := S.inside d z hz
    exact no (g z) hV iz.2 (inj _ _ h hO (iz.2.trans (S.inside d x hx).2.symm))
  · obtain ⟨V,V',oV,_,hV,hV',dis⟩ := C.separate (g y) (g x)
      ((S.inside d y hy).2.trans (S.inside d x hx).2.symm) (Ne.symm ne)
    exact ⟨V,oV,hV,fun a ha _ e' => dis a ha (e' ▸ hV')⟩

/-- Two lifts of one path through a covering that agree at one time agree at all times. -/
theorem unique_lift {p : W → L} (C : Cover p) {J : I → Prop} (hJ : Connected J)
    {u v : I → W} (cu : ContOn J u) (cv : ContOn J v) (same : ∀ t, J t → p (u t) = p (v t))
    {s : I} (hs : J s) (start : u s = v s) : ∀ t, J t → u t = v t := by
  intro t ht
  apply Classical.byContradiction
  intro ne
  have oE : Op fun t => J t ∧ u t = v t := by
    apply around
    rintro a ⟨ha,e⟩
    obtain ⟨U,oU,hU,inj⟩ := C.inj (u a)
    exact ⟨_,inter (cu U oU) (cv U oU),⟨⟨ha,hU⟩,ha,e ▸ hU⟩,
      fun b hb => ⟨hb.1.1,inj _ _ hb.1.2 hb.2.2 (same b hb.1.1)⟩⟩
  have oD : Op fun t => J t ∧ u t ≠ v t := by
    apply around
    rintro a ⟨ha,e⟩
    obtain ⟨U,V,oU,oV,hU,hV,dis⟩ := C.separate _ _ (same a ha) e
    refine ⟨_,inter (cu U oU) (cv V oV),⟨⟨ha,hU⟩,ha,hV⟩,fun b hb => ⟨hb.1.1,fun e' => ?_⟩⟩
    exact dis (u b) hb.1.2 (e'.symm ▸ hb.2.2)
  exact hJ _ _ oE oD (fun a ha => (Classical.em (u a = v a)).imp (⟨ha,·⟩) (⟨ha,·⟩))
    (fun _ _ h h' => h'.2 h.2) s t hs ht ⟨hs,start⟩ ⟨ht,ne⟩

theorem small_nodup : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ i, i ∈ l → i < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l => exact absurd (h a (List.mem_cons_self _ _)) (Nat.not_lt_zero _)
  | n+1, l, nd, h => by
    have small : (l.erase n).length ≤ n := by
      refine small_nodup n _ (nd.erase n) fun i hi => ?_
      have := (List.Nodup.mem_erase_iff nd).mp hi
      have := h i this.2
      omega
    by_cases m : n ∈ l
    · have := List.length_erase_of_mem m
      have := List.length_pos_of_mem m
      omega
    · rw [List.erase_of_not_mem m] at small
      omega

theorem nodup_map_on {A B : Type} {f : A → B} {l : List A} (nd : l.Nodup)
    (inj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨fun h => ?_,ih nd fun x y hx hy => inj x y (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    exact out (inj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self _ _) e ▸ hb)

theorem nodup_of_map {A B : Type} {f : A → B} : ∀ {l : List A}, (l.map f).Nodup →
    l.Nodup ∧ ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _ => ⟨List.nodup_nil, fun _ _ h => absurd h (List.not_mem_nil _)⟩
  | c :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨nd, inj⟩ := nodup_of_map h.2
    have out : ∀ a, a ∈ l → f c ≠ f a := fun a ha e => h.1 (e ▸ List.mem_map_of_mem f ha)
    refine ⟨List.nodup_cons.mpr ⟨fun m => out c m rfl, nd⟩, fun a b ha hb e => ?_⟩
    rcases List.mem_cons.mp ha with ea | ha
    · rcases List.mem_cons.mp hb with eb | hb
      · rw [ea, eb]
      · rw [ea] at e; exact (out b hb e).elim
    · rcases List.mem_cons.mp hb with eb | hb
      · rw [eb] at e; exact (out a ha e.symm).elim
      · exact inj a b ha hb e

/-- The bound on visited sheets. `J` is a connected set of times during which the lift `e`
stays in `N`, and `w` is any path in the covering with the requested directions. Distinct
sheets over `q` that `w` visits during `J` number at most `n`. -/
theorem few_sheets {g : X → W} {p : W → L} {N : X → Prop} {q : L} {n : Nat}
    (S : Sheets g p N q n) (C : Cover p) {J : I → Prop} (hJ : Connected J) (oJ : Op J)
    {e : I → X} (ce : Cont e) {w : I → W} (cw : ContOn J w)
    (near : ∀ t, J t → N (e t)) (dir : ∀ t, J t → p (g (e t)) = p (w t))
    (times : List I) (visit : ∀ t, t ∈ times → J t ∧ p (w t) = q)
    (distinct : (times.map w).Nodup) : times.length ≤ n := by
  cases times with
  | nil => exact Nat.zero_le _
  | cons s rest =>
    obtain ⟨hs,_⟩ := visit s (List.mem_cons_self _ _)
    obtain ⟨d,cd,pd,inj,start⟩ := C.deck (w s) (g (e s)) (dir s hs).symm
    have cu : ContOn J fun t => g (e t) := by
      intro U oU
      refine around fun t ht => ⟨_,inter oJ (ce _ (S.cont U oU)),⟨ht.1,near t ht.1,ht.2⟩,
        fun t' h => ⟨h.1,h.2.2⟩⟩
    have cv : ContOn J fun t => d (w t) := fun U oU => cw _ (cd U oU)
    have agree := unique_lift C hJ cu cv (fun t ht => (dir t ht).trans (pd _).symm) hs start.symm
    have pick (t : I) (ht : t ∈ s::rest) : ∃ i : Fin n, S.pieces i (e t) := by
      obtain ⟨jt,qt⟩ := visit t ht
      exact S.cover _ (near t jt) ((dir t jt).trans qt)
    haveI : ∀ t, Decidable (t ∈ s::rest) := fun _ => Classical.propDecidable _
    let f : I → Nat := fun t => if h : t ∈ s::rest then (Classical.choose (pick t h)).val else 0
    have fval (t : I) (h : t ∈ s::rest) :
        ∃ i : Fin n, f t = i.val ∧ S.pieces i (e t) :=
      ⟨Classical.choose (pick t h),dif_pos h,Classical.choose_spec (pick t h)⟩
    obtain ⟨nd,winj⟩ := nodup_of_map distinct
    have := small_nodup n ((s::rest).map f) (nodup_map_on nd (by
        intro a b ha hb eq
        obtain ⟨i,ei,pi⟩ := fval a ha
        obtain ⟨j,ej,pj⟩ := fval b hb
        have ij : i = j := Fin.ext (by omega)
        subst ij
        have := S.constant C i pi pj
        have ga := agree a (visit a ha).1
        have gb := agree b (visit b hb).1
        exact winj a b ha hb (inj _ _ (ga.symm.trans (this.trans gb))))) (by
        intro k hk
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
        obtain ⟨i,ei,_⟩ := fval t ht
        exact ei ▸ i.isLt)
    rwa [List.length_map] at this

/-- So a request that runs through arbitrarily many sheets in every short time has no exact
lift from the given pose. -/
theorem no_endless_winding {g : X → W} {p : W → L} {N : X → Prop} {q : L} {n : Nat}
    (S : Sheets g p N q n) (C : Cover p) {J : I → Prop} (hJ : Connected J) (oJ : Op J)
    {w : I → W} (cw : ContOn J w)
    (endless : ∀ m, ∃ times : List I, times.length = m ∧ (∀ t, t ∈ times → J t ∧ p (w t) = q) ∧
      (times.map w).Nodup) :
    ¬ ∃ e : I → X, Cont e ∧ (∀ t, J t → N (e t)) ∧ ∀ t, J t → p (g (e t)) = p (w t) := by
  rintro ⟨e,ce,near,dir⟩
  obtain ⟨times,len,visit,nd⟩ := endless (n+1)
  have := few_sheets S C hJ oJ ce cw near dir times visit nd
  omega

/-! ### Changing charts along a walk through simplices -/

/-- A state is a stage of the walk and a vertex of the simplex used at that stage. One may go
on with the same vertex if the next simplex has it too, or change to another vertex of the
same simplex along an edge. -/
inductive Steps {V : Type} (face : Nat → V → Prop) : Nat × V → Nat × V → Prop
  | rest (s) : Steps face s s
  | go {s i v} : Steps face s (i,v) → face i v → face (i+1) v → Steps face s (i+1,v)
  | turn {s i v w} : Steps face s (i,v) → face i v → face i w → Steps face s (i,w)

theorem change_charts {V : Type} (face : Nat → V → Prop) (some : ∀ i, ∃ v, face i v)
    (nested : ∀ i, (∀ v, face i v → face (i+1) v) ∨ (∀ v, face (i+1) v → face i v))
    (m : Nat) {a b : V} (ha : face 0 a) (hb : face m b) : Steps face (0,a) (m,b) := by
  induction m generalizing b with
  | zero => exact .turn (.rest _) ha hb
  | succ m ih =>
    rcases nested m with up | down
    · obtain ⟨c,hc⟩ := some m
      exact .turn (.go (ih hc) hc (up c hc)) (up c hc) hb
    · exact .go (ih (down b hb)) (down b hb) hb

/-! ### Arithmetic of the recursion and of the parts -/

/-- One step replaces a slice of dimension `n` by one of dimension `n + 2 n + 1`. -/
def slice (start : Nat) : Nat → Nat
  | 0 => start
  | m+1 => slice start m + 2 * slice start m + 1

theorem slice_closed_form (start m : Nat) :
    2 * slice start m + 1 = (2 * start + 1) * 3 ^ m := by
  induction m with
  | zero => simp [slice]
  | succ m ih =>
    have e : slice start (m+1) = slice start m + 2 * slice start m + 1 := rfl
    rw [e,Nat.pow_succ,← Nat.mul_assoc,← ih]
    omega

/-- With boundary ridges the first slice has dimension four. -/
theorem slice_bordered (d : Nat) : 2 * slice 4 d + 1 = 3 ^ (d+2) := by
  rw [slice_closed_form,Nat.pow_add,Nat.mul_comm]

/-- Without boundary ridges the first slice has dimension two. -/
theorem slice_closed (d : Nat) : 2 * slice 2 d + 1 = 5 * 3 ^ d := slice_closed_form 2 d

/-- One loose part gives the graph and three scalars, every further part six. So
`(D+8)/6`, which is `(D+3)/6` rounded up, parts give `D` scalars. -/
theorem enough_parts (D : Nat) :
    D ≤ 3 + 6 * ((D+8)/6 - 1) ∧ ∀ q, D ≤ 3 + 6 * q → (D+8)/6 ≤ q + 1 := by
  refine ⟨by omega,fun q h => by omega⟩

example : slice 4 3 = 121 ∧ slice 2 3 = 67 ∧ (121+8)/6 = 21 ∧ (67+8)/6 = 12 ∧ (13+8)/6 = 3 := by
  decide

/-! ### Examples satisfying the hypotheses -/

section Examples

/-- The discrete topology on any type. -/
@[reducible] def discrete (A : Type) : Top A where
  Op := fun _ => True
  whole := True.intro
  inter := fun _ _ => True.intro
  around := fun _ => True.intro

theorem point_connected [Top X] (a : X) : Connected fun x => x = a :=
  fun U V _ _ _ dis x y hx hy u v => dis a rfl (hx ▸ u) (hy ▸ v)

/-- A two-sheeted covering of a point, read by a device whose poses are the two sheets. -/
def flipCover : @Cover Bool Unit (discrete Bool) (fun _ => ()) :=
  letI := discrete Bool
  { inj := fun w => ⟨fun x => x = w,True.intro,rfl,fun a b ha hb _ => ha.trans hb.symm⟩
    separate := fun a b _ ne => ⟨fun x => x = a,fun x => x = b,True.intro,True.intro,rfl,rfl,
      fun w h h' => ne (h.symm.trans h')⟩
    deck := fun a b _ => ⟨fun x => xor x (xor a b),fun _ _ => True.intro,fun _ => rfl,
      by intro w w' h; cases w <;> cases w' <;> cases a <;> cases b <;> simp_all,
      by cases a <;> cases b <;> rfl⟩ }

def flipSheets : @Sheets Bool Bool Unit (discrete Bool) (discrete Bool) id (fun _ => ())
    (fun _ => True) () 2 :=
  letI := discrete Bool
  { cont := fun _ _ => True.intro
    pieces := fun d x => x = (d == 1)
    connected := fun d => point_connected _
    inside := fun _ _ _ => ⟨True.intro,rfl⟩
    cover := fun x _ _ => by cases x; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩ }

/-- Both sheets are visited on a clock with a single time each, and the bound two is met by
two clocks. Here the visited list has length one. -/
example : ([()] : List Unit).length ≤ 2 :=
  letI := discrete Bool
  letI := discrete Unit
  few_sheets flipSheets flipCover (J := fun _ : Unit => True)
    (fun _ _ _ _ _ dis x y _ _ u v => dis x True.intro u (show _ from v)) True.intro
    (e := fun _ => true) (fun _ _ => True.intro) (w := fun _ => false) (fun _ _ => True.intro)
    (fun _ _ => True.intro) (fun _ _ => rfl) [()] (fun _ _ => ⟨True.intro,rfl⟩) (by simp)

/-- A path through the edge {0,1}, its vertex 1, and the edge {1,2}. -/
example : Steps (fun i v => (i = 0 ∧ v ≤ 1) ∨ (i = 1 ∧ v = 1) ∨ (2 ≤ i ∧ 1 ≤ v ∧ v ≤ 2))
    (0,0) (2,2) :=
  change_charts _ (fun i => ⟨1,by omega⟩) (fun i => by
    rcases i with _|_|i
    · exact .inr fun v h => by omega
    · exact .inl fun v h => by omega
    · exact .inl fun v h => by omega) 2 (by omega) (by omega)

/-- The identity reading meets the hypotheses of the two lifting statements, with every
reading allowed as a tip. -/
example (γ : I → K) (c : Cont γ) : Cont γ :=
  glued_lift (r := fun k : K => k) (fun U oU => around fun k h =>
      ⟨U,oU,h k rfl,fun _ h' x e => by have e' : x = _ := e; rw [e']; exact h'⟩)
    (fun _ => True) (fun _ _ _ e => e) c (β := γ) (fun _ => rfl)
    (fun _ _ => around fun _ h => (h.1 True.intro).elim)

example {V : K → Prop} (h : Connected V) : Connected fun k : K => V k :=
  preimage_connected (r := fun k : K => k) (fun U oU => around fun k h' =>
      ⟨U,oU,h' k rfl,fun _ h'' x e => by have e' : x = _ := e; rw [e']; exact h''⟩) (fun k => ⟨k,rfl⟩)
    (fun k => point_connected k) h

end Examples

end DepartureLimits

#print axioms DepartureLimits.preimage_connected
#print axioms DepartureLimits.glued_lift
#print axioms DepartureLimits.few_sheets
#print axioms DepartureLimits.no_endless_winding
#print axioms DepartureLimits.change_charts
#print axioms DepartureLimits.slice_bordered
#print axioms DepartureLimits.slice_closed
#print axioms DepartureLimits.enough_parts
