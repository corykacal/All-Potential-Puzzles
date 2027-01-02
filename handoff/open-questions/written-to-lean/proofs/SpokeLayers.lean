-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BlindTilt
/-!
How much a script costs that still works when up to k of its moves are silently omitted.

A move takes a vector x to x - b(x) a, with a fixed vector a and a fixed linear function b, so
each move changes the state along one line. Equal sharing between two cups is such a move. A
script is a list of moves, fixed before play. It starts at any vector of a set U and wins if it
ends in the subspace Z.

* `extraction`. A script that wins after every choice of at most k omissions contains k+1 scripts
  at separate positions, and each of them wins alone.
* `rule_wins`. They can be read off. Color each position by the least number of earlier omissions
  that makes its move change something. The colors 0 to k each win.
* `detects_path`, `robust_path`. That least number is the length of a shortest path through the
  script, and the same paths decide whether a script survives k omissions.
* `exact_price`. If the moves of a menu can be used again and again and keep U and Z, then the
  least price against k omissions is exactly k+1 times the ordinary least price.
* `packing`. With a finite stock of moves, each used at most once, a safe order exists exactly
  when the stock splits into k+1 winning scripts and a remainder.
* `blocks_robust`. Winning scripts played one after the other are safe for any kind of move.
* `order_matters`. Two separate winning scripts inside a given order do not make that order safe.
* `two_at_once`. Moves that change two directions at once can be cheaper than k+1 times.

What the words mean. `Robust act U Z k w` is the definition of BlindTilt.lean: every script left
from w after at most k omissions brings every start in U into Z. `layer f t w` is the list of the
moves of w at the positions i with f i = t, so different colors never share a position. `Scalars`
are the rules of a field without xy = yx, and `Space` are the rules of a vector space of any
dimension. In `extraction` the set U need not be a subspace. Prices are whole numbers or any other
amounts that can be added and compared, and none is below zero.

Not covered: the count of cups and pairs for equal sharing, the largest error at one cup, and the
table game itself. See research/puzzles/hand_spokes.md.
-/
set_option autoImplicit false
namespace SpokeLayers
open BlindTilt (run Solves Robust run_append)

/-! ## Scalars, vectors and moves -/

/-- The rules of a field. That xy = yx is not asked for, because no proof uses it. -/
class Scalars (F : Type) extends Add F, Neg F, Mul F where
  zero : F
  one : F
  inv : F → F
  add_assoc : ∀ a b c : F, a+b+c = a+(b+c)
  add_comm : ∀ a b : F, a+b = b+a
  zero_add : ∀ a : F, zero+a = a
  neg_add : ∀ a : F, -a+a = zero
  mul_assoc : ∀ a b c : F, a*b*c = a*(b*c)
  one_mul : ∀ a : F, one*a = a
  mul_one : ∀ a : F, a*one = a
  mul_add : ∀ a b c : F, a*(b+c) = a*b+a*c
  add_mul : ∀ a b c : F, (a+b)*c = a*c+b*c
  inv_mul : ∀ a : F, a ≠ zero → inv a*a = one
  one_ne_zero : one ≠ zero

/-- A commutative group of vectors. -/
class Vectors (V : Type) extends Add V, Neg V where
  origin : V
  add_assoc : ∀ x y z : V, x+y+z = x+(y+z)
  add_comm : ∀ x y : V, x+y = y+x
  zero_add : ∀ x : V, origin+x = x
  neg_add : ∀ x : V, -x+x = origin

/-- The rules of a vector space V over F. Nothing is said about the dimension. -/
class Space (F : Type) [Scalars F] (V : Type) [Vectors V] where
  scale : F → V → V
  scale_scale : ∀ (c d : F) (x : V), scale c (scale d x) = scale (c*d) x
  one_scale : ∀ x : V, scale Scalars.one x = x
  scale_add : ∀ (c : F) (x y : V), scale c (x+y) = scale c x+scale c y
  add_scale : ∀ (c d : F) (x : V), scale (c+d) x = scale c x+scale d x

open Scalars (zero one inv)
open Vectors (origin)
open Space (scale)

/-- A move whose change lies on one line. It takes x to x - b(x) a, where a is the vector `dir`
and b is the linear function `read`. -/
structure Move (F : Type) [Scalars F] (V : Type) [Vectors V] [Space F V] where
  dir : V
  read : V → F
  read_add : ∀ x y, read (x+y) = read x+read y
  read_scale : ∀ c x, read (scale c x) = c*read x

section
variable {F : Type} [Scalars F] {V : Type} [Vectors V] [Space F V]

/-- The state after a move from x. -/
def act (x : V) (m : Move F V) : V := x + -scale (m.read x) m.dir

/-- Z is a subspace. -/
structure Subspace (F : Type) [Scalars F] {V : Type} [Vectors V] [Space F V] (Z : V → Prop) :
    Prop where
  zero : Z (origin)
  add : ∀ {x y}, Z x → Z y → Z (x+y)
  scale : ∀ (c : F) {x}, Z x → Z (scale c x)

/-! ## Small rules of calculation -/

theorem add_zero (x : V) : x+origin = x := by rw [Vectors.add_comm,Vectors.zero_add]
theorem add_neg (x : V) : x+ -x = origin := by rw [Vectors.add_comm,Vectors.neg_add]
theorem cancel {x y z : V} (h : x+y = x+z) : y = z := by
  have := congrArg (fun t => -x+t) h
  simpa only [← Vectors.add_assoc,Vectors.neg_add,Vectors.zero_add] using this
theorem fcancel {x y z : F} (h : x+y = x+z) : y = z := by
  have := congrArg (fun t => -x+t) h
  simpa only [← Scalars.add_assoc,Scalars.neg_add,Scalars.zero_add] using this
theorem fadd_zero (x : F) : x+zero = x := by rw [Scalars.add_comm,Scalars.zero_add]
theorem zero_scale (x : V) : scale (zero : F) x = origin := by
  apply cancel (x := scale (zero : F) x)
  rw [← Space.add_scale,Scalars.zero_add,add_zero]
theorem scale_zero (c : F) : scale c (origin : V) = origin := by
  apply cancel (x := scale c (origin : V))
  rw [← Space.scale_add,Vectors.zero_add,add_zero]
theorem zero_mul (x : F) : zero*x = zero := by
  apply fcancel (x := zero*x)
  rw [← Scalars.add_mul,Scalars.zero_add,fadd_zero]
theorem mul_zero (x : F) : x*zero = zero := by
  apply fcancel (x := x*zero)
  rw [← Scalars.mul_add,Scalars.zero_add,fadd_zero]
theorem neg_of_add {x y : V} (h : x+y = origin) : y = -x :=
  cancel (h.trans (add_neg x).symm)
theorem neg_zero : -(origin : V) = origin := (neg_of_add (Vectors.zero_add _)).symm
theorem scale_neg (c : F) (x : V) : scale c (-x) = -scale c x :=
  neg_of_add (by rw [← Space.scale_add,add_neg,scale_zero])
theorem neg_scale (c : F) (x : V) : scale (-c) x = -scale c x :=
  neg_of_add (by
    rw [← Space.add_scale,Scalars.add_comm,Scalars.neg_add,zero_scale])
theorem neg_add_rev (x y : V) : -(x+y) = -x+ -y := by
  refine (neg_of_add ?_).symm
  rw [Vectors.add_assoc,← Vectors.add_assoc y,Vectors.add_comm y,
    Vectors.add_assoc (-x),add_neg,add_zero,add_neg]
theorem neg_eq (x : V) : -x = scale (-one : F) x := by rw [neg_scale,Space.one_scale]
theorem swap4 (a b c d : V) : a+b+(c+d) = a+c+(b+d) := by
  rw [Vectors.add_assoc,Vectors.add_assoc,← Vectors.add_assoc b,
    Vectors.add_comm b,Vectors.add_assoc c]

theorem read_zero (m : Move F V) : m.read (origin) = zero := by
  rw [← zero_scale (F:=F) (origin),m.read_scale,zero_mul]

theorem act_add (m : Move F V) (x y : V) : act (x+y) m = act x m+act y m := by
  simp only [act,m.read_add,Space.add_scale]
  rw [neg_add_rev,swap4]

theorem act_scale (m : Move F V) (c : F) (x : V) : act (scale c x) m = scale c (act x m) := by
  simp only [act,m.read_scale,Space.scale_add,scale_neg,Space.scale_scale]

theorem act_still {m : Move F V} {x : V} (h : m.read x = zero) : act x m = x := by
  rw [act,h,zero_scale,neg_zero,add_zero]

/-- What the move took away, put back. -/
theorem act_back (m : Move F V) (x : V) : act x m+scale (m.read x) m.dir = x := by
  rw [act,Vectors.add_assoc,Vectors.neg_add,add_zero]

theorem act_diff (m : Move F V) (x : V) : x+ -act x m = scale (m.read x) m.dir := by
  apply cancel (x := act x m)
  rw [act_back,Vectors.add_comm,Vectors.add_assoc,Vectors.neg_add,add_zero]

theorem Subspace.neg {Z : V → Prop} (h : Subspace F Z) {x : V} (hx : Z x) : Z (-x) := by
  rw [neg_eq (F:=F)]; exact h.scale _ hx

/-- The direction of a move lies in a subspace that holds a state and the result of the move,
if the move changes that state. This is the only place where division is used. -/
theorem Subspace.dir {Z : V → Prop} (h : Subspace F Z) {m : Move F V} {x : V} (hx : Z x)
    (hy : Z (act x m)) (n : m.read x ≠ Scalars.zero) : Z m.dir := by
  have := h.scale (inv (m.read x)) (act_diff m x ▸ h.add hx (h.neg hy))
  rwa [Space.scale_scale,Scalars.inv_mul _ n,Space.one_scale] at this

/-! ## Outputs with few omissions -/

/-- The smallest subspace that contains S. -/
inductive Span (F : Type) [Scalars F] {V : Type} [Vectors V] [Space F V] (S : V → Prop) :
    V → Prop where
  | mem {x} : S x → Span F S x
  | zero : Span F S (origin)
  | add {x y} : Span F S x → Span F S y → Span F S (x+y)
  | scale (c : F) {x} : Span F S x → Span F S (scale c x)

theorem span_sub (S : V → Prop) : Subspace F (Span F S) := ⟨.zero,.add,.scale⟩

theorem Span.into {S Z : V → Prop} (h : Subspace F Z) (s : ∀ x, S x → Z x) {x : V}
    (hx : Span F S x) : Z x := by
  induction hx with
  | mem h => exact s _ h
  | zero => exact h.zero
  | add _ _ a b => exact h.add a b
  | scale c _ a => exact h.scale c a

variable (U Z : V → Prop)

/-- The state y can be left by the script w from a start in U when at most t moves are omitted. -/
def Out (w : List (Move F V)) (t : Nat) (y : V) : Prop :=
  ∃ x v, U x ∧ v.Sublist w ∧ w.length ≤ v.length+t ∧ run act x v = y

/-- Some start and some at most t omissions in w leave a state on which m is not at rest. -/
def Detects (w : List (Move F V)) (t : Nat) (m : Move F V) : Prop :=
  ∃ y, Out U w t y ∧ m.read y ≠ zero

variable {U Z} {w : List (Move F V)} {m : Move F V} {t s : Nat} {y : V}

theorem Out.mono (h : Out U w t y) (le : t ≤ s) : Out U w s y := by
  obtain ⟨x,v,a,b,c,d⟩ := h
  exact ⟨x,v,a,b,by omega,d⟩

theorem Out.play (h : Out U w t y) (m : Move F V) : Out U (w++[m]) t (act y m) := by
  obtain ⟨x,v,a,b,c,rfl⟩ := h
  exact ⟨x,v++[m],a,b.append (.refl _),by simp; omega,run_append ..⟩

theorem Out.omit (h : Out U w t y) (m : Move F V) : Out U (w++[m]) (t+1) y := by
  obtain ⟨x,v,a,b,c,rfl⟩ := h
  exact ⟨x,v,a,b.trans (List.sublist_append_left ..),by simp; omega,rfl⟩

theorem span_mono {S T : V → Prop} (h : ∀ x, S x → T x) {x : V} (hx : Span F S x) :
    Span F T x := hx.into (span_sub T) fun _ a => .mem (h _ a)

theorem span_play (h : Span F (Out U w t) y) (m : Move F V) :
    Span F (Out U (w++[m]) t) (act y m) := by
  induction h with
  | mem h => exact .mem (h.play m)
  | zero => rw [act_still (read_zero m)]; exact .zero
  | add _ _ a b => rw [act_add]; exact a.add b
  | scale c _ a => rw [act_scale]; exact a.scale c

/-- A move that is not at rest on the span is not at rest on some output. -/
theorem detects_span (h : Span F (Out U w t) y) (n : m.read y ≠ zero) : Detects U w t m := by
  refine Classical.byContradiction fun no => n ?_
  clear n
  have rest : ∀ x, Out U w t x → m.read x = zero := fun x hx =>
    Classical.byContradiction fun c => no ⟨x,hx,c⟩
  induction h with
  | mem h => exact rest _ h
  | zero => exact read_zero m
  | add _ _ a b => rw [m.read_add,a,b,Scalars.zero_add]
  | scale c _ a => rw [m.read_scale,a,mul_zero]

theorem Detects.mono (h : Detects U w t m) (le : t ≤ s) : Detects U w s m :=
  h.imp fun _ h => ⟨h.1.mono le,h.2⟩

/-- One more omission than needed to move m puts the direction of m into the span. -/
theorem dir_out (h : Detects U w t m) : Span F (Out U (w++[m]) (t+1)) m.dir := by
  obtain ⟨y,o,n⟩ := h
  exact (span_sub _).dir (.mem (o.omit m)) (.mem ((o.play m).mono (Nat.le_succ t))) n

/-! ## Extraction -/

/-- The moves of w at the positions of color t, in their order. Positions are counted from 0. -/
def layer {M : Type} (f : Nat → Nat) (t : Nat) (w : List M) : List M :=
  (w.enum.filter fun p => f p.1 == t).map Prod.snd

theorem layer_snoc {M : Type} (f : Nat → Nat) (t : Nat) (w : List M) (m : M) :
    layer f t (w++[m]) = layer f t w++if f w.length = t then [m] else [] := by
  simp only [layer,List.enum_append,List.filter_append,List.map_append,List.enumFrom]
  congr 1
  by_cases h : f w.length = t <;> simp [h]

theorem layer_congr {M : Type} {f g : Nat → Nat} (t : Nat) (w : List M) :
    (∀ i, i < w.length → f i = g i) → layer f t w = layer g t w := by
  rcases List.eq_nil_or_concat w with rfl|⟨v,m,rfl⟩
  · intro; rfl
  intro h
  simp only [List.concat_eq_append,List.length_append,List.length_singleton] at h ⊢
  rw [layer_snoc,layer_snoc,h _ (by omega),layer_congr t v fun i hi => h i (by omega)]
termination_by w.length
decreasing_by all_goals simp_all

/-- The color of each position is the least number of earlier omissions that makes its move
change some state, if that number is at most k. All other positions have a color above k. -/
def Follows (U : V → Prop) (k : Nat) (w : List (Move F V)) (f : Nat → Nat) : Prop :=
  ∀ i, (h : i < w.length) → ∀ t, t ≤ k → (f i ≤ t ↔ Detects U (w.take i) t w[i])

theorem layer_out {k : Nat} (f : Nat → Nat) (w : List (Move F V)) :
    Follows U k w f → ∀ t, t ≤ k → ∀ x, U x → Span F (Out U w t) (run act x (layer f t w)) := by
  rcases List.eq_nil_or_concat w with rfl|⟨v,m,rfl⟩
  · intro _ t _ x hx
    exact .mem ⟨x,[],hx,.slnil,Nat.zero_le _,rfl⟩
  intro h t ht x hx
  simp only [List.concat_eq_append] at h ⊢
  have ih := layer_out f v (fun i hi t ht => by
    have := h i (by simp; omega) t ht
    rwa [List.take_append_of_le_length (Nat.le_of_lt hi),List.getElem_append_left v [m] hi] at this)
    t ht x hx
  have now : ∀ t, t ≤ k → (f v.length ≤ t ↔ Detects U v t m) := by
    intro t ht
    have := h v.length (by simp) t ht
    simpa only [List.take_left,List.getElem_concat_length] using this
  rw [layer_snoc,run_append]
  generalize run act x (layer f t v) = y at ih
  by_cases e : f v.length = t
  · rw [if_pos e]
    exact span_play ih m
  rw [if_neg e]
  show Span F _ y
  by_cases rest : m.read y = zero
  · rw [← act_still rest]
    exact span_play ih m
  have le := (now t ht).mpr (detects_span ih rest)
  obtain ⟨s,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
  rw [← act_back m y]
  exact (span_play ih m).add (.scale _ (dir_out ((now s (by omega)).mp (by omega))))
termination_by w.length
decreasing_by all_goals simp_all

/-- Some coloring follows the rule. -/
theorem follows_exists (U : V → Prop) (k : Nat) (w : List (Move F V)) : ∃ f, Follows U k w f := by
  have least : ∀ (v : List (Move F V)) (m : Move F V), ∀ n, ∃ c, ∀ t, t < n →
      (c ≤ t ↔ Detects U v t m) := by
    intro v m n
    induction n with
    | zero => exact ⟨0,fun t h => absurd h (Nat.not_lt_zero t)⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      by_cases d : Detects U v n m
      · by_cases le : c ≤ n
        · refine ⟨c,fun t ht => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
          · exact hc t h
          · exact ⟨fun _ => d,fun _ => le⟩
        · refine ⟨n,fun t ht => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
          · have := hc t h
            exact ⟨fun _ => by omega,fun a => by have := this.mpr a; omega⟩
          · exact ⟨fun _ => d,fun _ => Nat.le_refl _⟩
      · refine ⟨max c (n+1),fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
        · refine ⟨fun _ => by omega,fun a => ?_⟩
          exact absurd (a.mono (Nat.le_of_lt h)) d
        · exact ⟨fun _ => by omega,fun a => absurd a d⟩
  have all : ∀ i, ∃ c, ∀ h : i < w.length, ∀ t, t < k+1 → (c ≤ t ↔ Detects U (w.take i) t w[i]) := by
    intro i
    by_cases h : i < w.length
    · exact (least (w.take i) w[i] (k+1)).imp fun _ a _ => a
    · exact ⟨0,fun a => absurd a h⟩
  exact ⟨fun i => Classical.choose (all i),fun i h t ht =>
    Classical.choose_spec (all i) h t (Nat.lt_succ_of_le ht)⟩

/-- A script survives any k omissions exactly when all outputs with at most k omissions win. -/
theorem robust_out {k : Nat} : Robust act U Z k w ↔ ∀ y, Out U w k y → Z y := by
  constructor
  · rintro h _ ⟨x,v,a,b,c,rfl⟩
    exact h v b c x a
  · exact fun h v b c x a => h _ ⟨x,v,a,b,c,rfl⟩

/-- **The rule finds the separate solutions.** Color each position by the least number of earlier
omissions that makes its move change something. Then each of the colors 0 to k wins alone. -/
theorem rule_wins {k : Nat} {f : Nat → Nat} (hZ : Subspace F Z) (h : Robust act U Z k w)
    (hf : Follows U k w f) : ∀ t, t ≤ k → Solves act U Z (layer f t w) := by
  intro t ht x hx
  exact (layer_out f w hf t ht x hx).into hZ fun y hy => robust_out.mp h y (hy.mono ht)

/-- **Extraction.** A script of moves that each change a state along one line, and that brings
every start in U into the subspace Z after any at most k omissions, contains k+1 winning scripts
at separate positions. -/
theorem extraction {k : Nat} (hZ : Subspace F Z) (h : Robust act U Z k w) :
    ∃ f : Nat → Nat, ∀ t, t ≤ k → Solves act U Z (layer f t w) := by
  obtain ⟨f,hf⟩ := follows_exists U k w
  exact ⟨f,rule_wins hZ h hf⟩

/-! ## The test by shortest paths -/

/-- The states that decide everything: what w leaves from the starts without omissions, and what
the rest of w makes of the direction of a move that fewer than t earlier omissions can wake. -/
def Trace (U : V → Prop) (w : List (Move F V)) (t : Nat) (y : V) : Prop :=
  (∃ x, U x ∧ run act x w = y) ∨
  ∃ a m b, w = a++m::b ∧ 0 < t ∧ Detects U a (t-1) m ∧ run act m.dir b = y

theorem span_run (v : List (Move F V)) : ∀ {w : List (Move F V)} {y : V},
    Span F (Out U w t) y → Span F (Out U (w++v) t) (run act y v) := by
  induction v with
  | nil => intro w y h; simpa [run] using h
  | cons m v ih =>
    intro w y h
    have := ih (span_play h m)
    rwa [List.append_assoc] at this

theorem trace_out (h : Trace U w t y) : Span F (Out U w t) y := by
  rcases h with ⟨x,hx,rfl⟩|⟨a,m,b,rfl,pos,d,rfl⟩
  · exact .mem ⟨x,w,hx,.refl w,Nat.le_add_right ..,rfl⟩
  · obtain ⟨t,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
    have := span_run b (dir_out d)
    rwa [List.append_assoc] at this

theorem trace_play (h : Trace U w t y) (m : Move F V) : Trace U (w++[m]) t (act y m) := by
  rcases h with ⟨x,hx,rfl⟩|⟨a,n,b,rfl,pos,d,rfl⟩
  · exact .inl ⟨x,hx,run_append ..⟩
  · exact .inr ⟨a,n,b++[m],by simp,pos,d,run_append ..⟩

theorem out_trace (w : List (Move F V)) : ∀ {t : Nat} {y : V},
    Out U w t y → Span F (Trace U w t) y := by
  rcases List.eq_nil_or_concat w with rfl|⟨v,m,rfl⟩
  · rintro t _ ⟨x,v,hx,sub,-,rfl⟩
    cases sub
    exact .mem (.inl ⟨x,hx,rfl⟩)
  intro t y h
  simp only [List.concat_eq_append] at h ⊢
  have play : ∀ {y}, Out U v t y → Span F (Trace U (v++[m]) t) (act y m) := by
    intro y o
    have := out_trace v o
    clear o
    induction this with
    | mem h => exact .mem (trace_play h m)
    | zero => rw [act_still (read_zero m)]; exact .zero
    | add _ _ a b => rw [act_add]; exact a.add b
    | scale c _ a => rw [act_scale]; exact a.scale c
  obtain ⟨x,u,hx,sub,len,rfl⟩ := h
  obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
  have la := a.length_le
  simp only [List.length_append,List.length_singleton] at len
  rcases List.sublist_cons_iff.mp b with e|⟨r,rfl,e⟩ <;> obtain rfl := List.sublist_nil.mp e
  · rw [List.append_nil]
    simp only [List.length_nil] at len
    have o : Out U v (t-1) (run act x l) := ⟨x,l,hx,a,by omega,rfl⟩
    by_cases rest : m.read (run act x l) = zero
    · rw [← act_still rest]
      exact play (o.mono (Nat.sub_le ..))
    · rw [← act_back m (run act x l)]
      exact (play (o.mono (Nat.sub_le ..))).add
        (.scale _ (.mem (.inr ⟨v,m,[],rfl,by omega,⟨_,o,rest⟩,rfl⟩)))
  · rw [run_append]
    simp only [List.length_cons,List.length_nil] at len
    exact play ⟨x,l,hx,a,by omega,rfl⟩
termination_by w.length
decreasing_by all_goals simp_all

/-- **How many omissions wake a move.** At most t omissions in w can leave a state that m
changes exactly when w itself leaves one, or some earlier move n can be woken by at most t-1
omissions before it and the intact moves between n and m carry the direction of n to a state that
m changes. So the least number of omissions is the length of a shortest path. -/
theorem detects_path : Detects U w t m ↔
    (∃ x, U x ∧ m.read (run act x w) ≠ zero) ∨
    ∃ a n b, w = a++n::b ∧ 0 < t ∧ Detects U a (t-1) n ∧ m.read (run act n.dir b) ≠ zero := by
  constructor
  · rintro ⟨y,o,ne⟩
    refine Classical.byContradiction fun no => ne ?_
    have rest : ∀ x, Trace U w t x → m.read x = zero := by
      rintro _ (⟨x,hx,rfl⟩|⟨a,n,b,e,pos,d,rfl⟩) <;>
        refine Classical.byContradiction fun c => no ?_
      · exact .inl ⟨x,hx,c⟩
      · exact .inr ⟨a,n,b,e,pos,d,c⟩
    have s := out_trace w o
    clear o ne
    induction s with
    | mem h => exact rest _ h
    | zero => exact read_zero m
    | add _ _ a b => rw [m.read_add,a,b,Scalars.zero_add]
    | scale c _ a => rw [m.read_scale,a,mul_zero]
  · rintro (⟨x,hx,ne⟩|⟨a,n,b,e,pos,d,ne⟩)
    · exact detects_span (trace_out (.inl ⟨x,hx,rfl⟩)) ne
    · exact detects_span (trace_out (.inr ⟨a,n,b,e,pos,d,rfl⟩)) ne

/-- **Exact test.** A script survives any k omissions exactly when it wins without omissions and
the rest of the script carries the direction of every move that fewer than k earlier omissions
can wake into Z. -/
theorem robust_path {k : Nat} (hZ : Subspace F Z) : Robust act U Z k w ↔ Solves act U Z w ∧
    ∀ a n b, w = a++n::b → 0 < k → Detects U a (k-1) n → Z (run act n.dir b) := by
  constructor
  · intro h
    have all : ∀ y, Trace U w k y → Z y := fun y hy => (trace_out hy).into hZ (robust_out.mp h)
    exact ⟨fun x hx => all _ (.inl ⟨x,hx,rfl⟩),
      fun a n b e pos d => all _ (.inr ⟨a,n,b,e,pos,d,rfl⟩)⟩
  · rintro ⟨win,rest⟩
    refine robust_out.mpr fun y hy => (out_trace w hy).into hZ ?_
    rintro _ (⟨x,hx,rfl⟩|⟨a,n,b,e,pos,d,rfl⟩)
    · exact win x hx
    · exact rest a n b e pos d

end
/-! ## Separate winning scripts give safety, for any moves -/

section
variable {S C : Type} {step : S → C → S} {U Z : S → Prop}

/-- The move m leads from U into U. -/
def Keeps (step : S → C → S) (U : S → Prop) (m : C) : Prop := ∀ x, U x → U (step x m)

theorem keeps_run {v : List C} : (∀ m, m ∈ v → Keeps step U m) → ∀ {x}, U x → U (run step x v) := by
  induction v with
  | nil => exact fun _ _ h => h
  | cons m v ih =>
    exact fun h x hx => ih (fun n a => h n (.tail _ a)) (h m (.head _) x hx)

/-- Play more than k winning scripts one after the other, then anything. If all moves keep U and
Z, then any k omissions are harmless, because one of the scripts stays intact. No linearity is
needed. -/
theorem blocks_robust (ws : List (List C)) (rest : List C) : ∀ {k : Nat}, k < ws.length →
    (∀ w, w ∈ ws → Solves step U Z w) →
    (∀ m, m ∈ ws.join++rest → Keeps step U m ∧ Keeps step Z m) →
    Robust step U Z k (ws.join++rest) := by
  induction ws with
  | nil => intro k h; exact absurd h (Nat.not_lt_zero k)
  | cons w ws ih =>
    intro k hk win keep v sub len x hx
    rw [List.join_cons,List.append_assoc] at sub len keep
    obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
    have la := a.length_le
    have lb := b.length_le
    simp only [List.length_append,List.length_cons] at len lb hk
    rw [run_append]
    by_cases full : l.length = w.length
    · obtain rfl := a.eq_of_length full
      exact keeps_run (fun m hm => (keep m (List.mem_append_of_mem_right _ (b.subset hm))).2)
        (win l (.head _) x hx)
    · have := ih (k := k-1) (by omega) (fun u hu => win u (.tail _ hu))
        (fun m hm => keep m (List.mem_append_of_mem_right _ hm)) r b (by rw [List.length_append]; omega)
      exact this _ (keeps_run (fun m hm => (keep m (List.mem_append_of_mem_left _ (a.subset hm))).1) hx)

end

/-! ## Prices -/

/-- Amounts that can be added and compared, such as whole, rational or real numbers. -/
class Amount (G : Type) extends Add G, LE G where
  nil : G
  add_assoc : ∀ a b c : G, a+b+c = a+(b+c)
  add_comm : ∀ a b : G, a+b = b+a
  nil_add : ∀ a : G, nil+a = a
  le_refl : ∀ a : G, a ≤ a
  le_trans : ∀ {a b c : G}, a ≤ b → b ≤ c → a ≤ c
  add_le : ∀ {a b : G} (c : G), a ≤ b → a+c ≤ b+c

instance : Amount Nat where
  nil := 0
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  nil_add := Nat.zero_add
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  add_le := fun c h => Nat.add_le_add_right h c

section
variable {G : Type} [Amount G] {M : Type}
open Amount (nil)

/-- The price of a script is the sum of the prices of its moves. -/
def cost (p : M → G) : List M → G
  | [] => nil
  | m::w => p m+cost p w

/-- n times the amount c. -/
def times : Nat → G → G
  | 0, _ => nil
  | n+1, c => times n c+c

/-- The sum g 0 + ... + g (n-1). -/
def total (g : Nat → G) : Nat → G
  | 0 => nil
  | n+1 => total g n+g n

theorem add_nil (a : G) : a+nil = a := by rw [Amount.add_comm,Amount.nil_add]

theorem add_mono {a b c d : G} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  refine Amount.le_trans (Amount.add_le c h) ?_
  rw [Amount.add_comm b,Amount.add_comm b]
  exact Amount.add_le b k

theorem cost_append (p : M → G) (u v : List M) : cost p (u++v) = cost p u+cost p v := by
  induction u with
  | nil => exact (Amount.nil_add _).symm
  | cons m u ih => show p m+cost p (u++v) = p m+cost p u+cost p v; rw [ih,Amount.add_assoc]

theorem cost_join (p : M → G) (w : List M) (n : Nat) :
    cost p (List.replicate n w).join = times n (cost p w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.join_cons,cost_append,ih,Amount.add_comm]
    rfl

theorem times_le {g : Nat → G} {c : G} (n : Nat) (h : ∀ t, t < n → c ≤ g t) :
    times n c ≤ total g n := by
  induction n with
  | zero => exact Amount.le_refl _
  | succ n ih => exact add_mono (ih fun t a => h t (by omega)) (h n (Nat.lt_succ_self n))

theorem total_congr {g h : Nat → G} (n : Nat) (e : ∀ t, t < n → g t = h t) :
    total g n = total h n := by
  induction n with
  | zero => rfl
  | succ n ih => show total g n+g n = _; rw [ih fun t a => e t (by omega),e n (Nat.lt_succ_self n)]; rfl

theorem total_bump (g : Nat → G) {q : G} (pos : nil ≤ q) (c n : Nat) :
    total (fun t => g t+if c = t then q else nil) n ≤ total g n+q := by
  induction n with
  | zero =>
    show nil ≤ nil+q
    rwa [Amount.nil_add]
  | succ n ih =>
    show total _ n+(g n+_) ≤ total g n+g n+q
    by_cases e : c = n
    · rw [if_pos e,total_congr n (h := g),Amount.add_assoc]
      · exact Amount.le_refl _
      · intro t ht
        show g t+_ = g t
        rw [if_neg (by omega),add_nil]
    · rw [if_neg e,add_nil,Amount.add_assoc (total g n),Amount.add_comm (g n),
        ← Amount.add_assoc (total g n)]
      exact Amount.add_le _ ih

/-- Separate layers together cost at most as much as the whole script. -/
theorem layers_cost {p : M → G} (pos : ∀ m, nil ≤ p m) (f : Nat → Nat) (n : Nat) (w : List M) :
    total (fun t => cost p (layer f t w)) n ≤ cost p w := by
  rcases List.eq_nil_or_concat w with rfl|⟨v,m,rfl⟩
  · induction n with
    | zero => exact Amount.le_refl _
    | succ n ih =>
      show total _ n+nil ≤ _
      rw [add_nil]; exact ih
  simp only [List.concat_eq_append]
  have e : ∀ t, cost p (layer f t (v++[m])) =
      cost p (layer f t v)+if f v.length = t then p m else nil := by
    intro t
    rw [layer_snoc,cost_append]
    split
    · show _+(p m+nil) = _; rw [add_nil]
    · rfl
  rw [total_congr n fun t _ => e t,cost_append]
  show _ ≤ _+(p m+nil)
  rw [add_nil]
  exact Amount.le_trans (total_bump _ (pos m) _ n) (Amount.add_le _ (layers_cost pos f n v))
termination_by w.length
decreasing_by all_goals simp_all

/-- c is the least price of a script with the property ok. -/
def Cheapest (p : M → G) (ok : List M → Prop) (c : G) : Prop :=
  (∃ w, ok w ∧ cost p w = c) ∧ ∀ w, ok w → c ≤ cost p w

end

section
variable {F : Type} [Scalars F] {V : Type} [Vectors V] [Space F V] {U Z : V → Prop}
variable {G : Type} [Amount G]

theorem layer_sub {M : Type} (f : Nat → Nat) (t : Nat) (w : List M) : (layer f t w).Sublist w := by
  have := (List.filter_sublist (p := fun q => f q.1 == t) w.enum).map Prod.snd
  rwa [List.enum_map_snd] at this

/-- **A script safe against k omissions costs at least k+1 times the cheapest ordinary one.**
U may be any set of starts here. -/
theorem price_lower {k : Nat} {menu : Move F V → Prop} {p : Move F V → G} {c : G}
    (hZ : Subspace F Z) (pos : ∀ m, Amount.nil ≤ p m)
    (least : ∀ w, (∀ m, m ∈ w → menu m) → Solves act U Z w → c ≤ cost p w)
    {w : List (Move F V)} (hw : ∀ m, m ∈ w → menu m) (h : Robust act U Z k w) :
    times (k+1) c ≤ cost p w := by
  obtain ⟨f,hf⟩ := extraction hZ h
  exact Amount.le_trans (times_le (k+1) fun t ht => least _
    (fun m a => hw m ((layer_sub f t w).subset a)) (hf t (Nat.le_of_lt_succ ht)))
    (layers_cost pos f (k+1) w)

/-- **Exact price of safety.** Moves from a menu may be used again and again. They keep the set U
of starts and the subspace Z. If the cheapest winning script costs c, then the cheapest script
that wins after any at most k omissions costs exactly k+1 times c. -/
theorem exact_price {menu : Move F V → Prop} {p : Move F V → G} {c : G} (k : Nat)
    (hZ : Subspace F Z) (pos : ∀ m, Amount.nil ≤ p m)
    (keepU : ∀ m, menu m → Keeps act U m) (keepZ : ∀ m, menu m → Keeps act Z m)
    (least : Cheapest p (fun w => (∀ m, m ∈ w → menu m) ∧ Solves act U Z w) c) :
    Cheapest p (fun w => (∀ m, m ∈ w → menu m) ∧ Robust act U Z k w) (times (k+1) c) := by
  obtain ⟨⟨w,⟨hw,win⟩,rfl⟩,low⟩ := least
  have inside : ∀ m, m ∈ (List.replicate (k+1) w).join → menu m := by
    intro m hm
    obtain ⟨u,hu,hm⟩ := List.mem_join.mp hm
    exact hw m ((List.mem_replicate.mp hu).2 ▸ hm)
  refine ⟨⟨(List.replicate (k+1) w).join,⟨inside,?_⟩,cost_join p w _⟩,
    fun v hv => price_lower hZ pos (fun u a b => low u ⟨a,b⟩) hv.1 hv.2⟩
  have := blocks_robust (step := act) (U := U) (Z := Z) (List.replicate (k+1) w) [] (k := k)
    (by rw [List.length_replicate]; omega)
    (fun u hu => (List.mem_replicate.mp hu).2 ▸ win)
    (fun m hm => by
      rw [List.append_nil] at hm
      exact ⟨keepU m (inside m hm),keepZ m (inside m hm)⟩)
  rwa [List.append_nil] at this

/-! ## A finite stock of moves -/

theorem layers_perm {M : Type} (f : Nat → Nat) (w : List M) (n : Nat) :
    (((List.range n).map fun t => layer f t w).join++
      (w.enum.filter fun q => decide (n ≤ f q.1)).map Prod.snd).Perm w := by
  induction n with
  | zero =>
    have : (w.enum.filter fun q => decide (0 ≤ f q.1)) = w.enum :=
      List.filter_eq_self.mpr fun q _ => decide_eq_true (Nat.zero_le _)
    simp only [List.range_zero,List.map_nil,List.join_nil,List.nil_append,this,List.enum_map_snd]
    exact .refl w
  | succ n ih =>
    refine .trans ?_ ih
    rw [List.range_succ,List.map_append,List.join_append,List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [List.map_cons,List.map_nil,List.join_cons,List.join_nil,List.append_nil,layer]
    rw [← List.map_append]
    refine List.Perm.map _ ?_
    have := List.filter_append_perm (fun q : Nat × M => f q.1 == n)
      (w.enum.filter fun q => decide (n ≤ f q.1))
    rw [List.filter_filter,List.filter_filter] at this
    refine .trans (.of_eq ?_) this
    congr 1 <;> refine List.filter_congr fun q _ => ?_
    · by_cases e : f q.1 = n <;> simp [e]
    · by_cases e : f q.1 = n
      · simp [e]
      · by_cases l : n ≤ f q.1
        · simp [e,l]; omega
        · simp [e,l]; omega

/-- **A finite stock in any order.** Each item of the stock may be used once. The stock can be
ordered so that the script survives any k omissions exactly when it splits into k+1 scripts that
win alone and a remainder. -/
theorem packing {stock : List (Move F V)} (k : Nat) (hZ : Subspace F Z)
    (keepU : ∀ m, m ∈ stock → Keeps act U m) (keepZ : ∀ m, m ∈ stock → Keeps act Z m) :
    (∃ w, w.Perm stock ∧ Robust act U Z k w) ↔
    ∃ (ws : List (List (Move F V))) (rest : List (Move F V)), ws.length = k+1 ∧
      (∀ w, w ∈ ws → Solves act U Z w) ∧ (ws.join++rest).Perm stock := by
  constructor
  · rintro ⟨w,perm,h⟩
    obtain ⟨f,hf⟩ := extraction hZ h
    refine ⟨(List.range (k+1)).map fun t => layer f t w,_,by simp,?_,(layers_perm f w (k+1)).trans perm⟩
    intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact hf t (Nat.le_of_lt_succ (List.mem_range.mp ht))
  · rintro ⟨ws,rest,len,win,perm⟩
    exact ⟨_,perm,blocks_robust ws rest (by omega) win fun m hm =>
      ⟨keepU m (perm.subset hm),keepZ m (perm.subset hm)⟩⟩

/-- Leaving items of the stock unused does not help. -/
theorem use_all {stock w spare : List (Move F V)} {k : Nat} (perm : (w++spare).Perm stock)
    (keepZ : ∀ m, m ∈ stock → Keeps act Z m) (h : Robust act U Z k w) :
    Robust act U Z k (w++spare) := by
  intro v sub len x hx
  obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
  have := b.length_le
  rw [List.length_append,List.length_append] at len
  rw [run_append]
  exact keeps_run (fun m hm => keepZ m (perm.subset (List.mem_append_of_mem_right _ (b.subset hm))))
    (h l a (by omega) x hx)

end

/-! ## Small cases and two limits -/

/-- The field with two elements. -/
instance : Scalars Bool where
  add := xor
  neg := id
  mul := and
  zero := false
  one := true
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_add := by decide
  add_mul := by decide
  inv_mul := by decide
  one_ne_zero := by decide

/-- Pairs of elements of a field. -/
instance (F : Type) [Scalars F] : Vectors (F × F) where
  add x y := (x.1+y.1,x.2+y.2)
  neg x := (-x.1,-x.2)
  origin := (zero,zero)
  add_assoc _ _ _ := Prod.ext (Scalars.add_assoc ..) (Scalars.add_assoc ..)
  add_comm _ _ := Prod.ext (Scalars.add_comm ..) (Scalars.add_comm ..)
  zero_add _ := Prod.ext (Scalars.zero_add _) (Scalars.zero_add _)
  neg_add _ := Prod.ext (Scalars.neg_add _) (Scalars.neg_add _)

instance (F : Type) [Scalars F] : Space F (F × F) where
  scale c x := (c*x.1,c*x.2)
  scale_scale _ _ _ := Prod.ext (Scalars.mul_assoc ..).symm (Scalars.mul_assoc ..).symm
  one_scale _ := Prod.ext (Scalars.one_mul _) (Scalars.one_mul _)
  scale_add _ _ _ := Prod.ext (Scalars.mul_add ..) (Scalars.mul_add ..)
  add_scale _ _ _ := Prod.ext (Scalars.add_mul ..) (Scalars.add_mul ..)

/-- The move of the plane over two elements with direction a that reads b.x. -/
def plane (a b : Bool × Bool) : Move Bool (Bool × Bool) where
  dir := a
  read x := xor (x.1 && b.1) (x.2 && b.2)
  read_add := by
    rintro ⟨x,x'⟩ ⟨y,y'⟩; revert x x' y y'; rcases b with ⟨b,b'⟩; revert b b'; decide
  read_scale := by
    rintro c ⟨x,x'⟩; revert c x x'; rcases b with ⟨b,b'⟩; revert b b'; decide

/-- A script of four moves in the plane. -/
def knotted : List (Move Bool (Bool × Bool)) :=
  [plane (false,true) (false,true),plane (false,true) (true,true),
   plane (true,false) (true,true),plane (true,true) (false,true)]

/-- The script w brings every state of the plane to zero. -/
def Won (w : List (Move Bool (Bool × Bool))) : Prop :=
  Solves act (fun _ => True) (· = (false,false)) w

instance (w : List (Move Bool (Bool × Bool))) : Decidable (Won w) :=
  decidable_of_iff (∀ a b : Bool, run act (a,b) w = (false,false))
    ⟨fun h x _ => h x.1 x.2,fun h a b => h (a,b) trivial⟩

/-- **The order matters.** The first and third move of `knotted` win alone, and so do the second
and fourth. Still the script fails if only the last move is omitted. So two separate winning
scripts inside a given order do not make it safe. -/
theorem order_matters : Won (layer (· % 2) 0 knotted) ∧ Won (layer (· % 2) 1 knotted) ∧
    ¬ Robust act (fun _ => True) (· = (false,false)) 1 knotted := by
  refine ⟨by decide,by decide,fun h => ?_⟩
  have : Won (knotted.take 3) := h _ (List.take_sublist ..) (by decide)
  exact absurd this (by decide)

/-- Move i of three keeps coordinate i and sets the two others to zero. -/
def wipe {F : Type} [Scalars F] (x : Fin 3 → F) (i : Fin 3) : Fin 3 → F :=
  fun j => if j = i then x j else zero

/-- **Changes along one line are needed.** With moves that clear two of three coordinates at once,
three moves survive one omission, although a winning script needs only two moves and none has
fewer. So safety against one omission does not double the length there. -/
theorem two_at_once (F : Type) [Scalars F] :
    Robust (wipe (F:=F)) (fun _ => True) (fun x => ∀ j, x j = zero) 1 [0,1,2] ∧
    Solves (wipe (F:=F)) (fun _ => True) (fun x => ∀ j, x j = zero) [0,1] ∧
    ∀ w, Solves (wipe (F:=F)) (fun _ => True) (fun x => ∀ j, x j = zero) w → 2 ≤ w.length := by
  have two : ∀ (a b : Fin 3), a ≠ b → ∀ (x : Fin 3 → F) j, wipe (wipe x a) b j = zero := by
    intro a b ne x j
    simp only [wipe]
    split
    · rw [if_neg (by omega)]
    · rfl
  refine ⟨fun v sub len x _ => ?_,fun x _ => two 0 1 (by decide) x,fun w h => ?_⟩
  · rcases List.sublist_cons_iff.mp sub with s|⟨r,rfl,s⟩
    · obtain rfl := s.eq_of_length (by have := s.length_le; simp at len this ⊢; omega)
      exact two 1 2 (by decide) x
    rcases List.sublist_cons_iff.mp s with d|⟨q,rfl,d⟩
    · obtain rfl := d.eq_of_length (by have := d.length_le; simp at len this ⊢; omega)
      exact two 0 2 (by decide) x
    rcases List.sublist_cons_iff.mp d with e|⟨p,rfl,e⟩ <;> obtain rfl := List.sublist_nil.mp e
    · exact two 0 1 (by decide) x
    · intro j
      show wipe (wipe (wipe x 0) 1) 2 j = zero
      simp only [wipe]
      split
      · exact two 0 1 (by decide) x j
      · rfl
  · match w with
    | [] => exact absurd (h (fun _ => one) trivial 0) Scalars.one_ne_zero
    | [i] =>
      have := h (fun _ => one) trivial i
      simp only [run,wipe,if_pos] at this
      exact absurd this Scalars.one_ne_zero
    | _::_::_ => simp

end SpokeLayers
