-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FiveRegions

/-!
Which orders can be followed when every part leaves by one straight pull?

* `one_direction_fails`: five parts that are free at any time, and ten others that each wait for
  two of them. No connected solids do this with straight pulls in one direction.
* `four_levels_fail`: some finite order with four levels cannot be followed by connected solids with
  straight pulls in the six axis directions, whatever frame is allowed.

Both rest on `no_five` of FiveRegions.lean, because the shadow of a connected solid is connected. The
construction for all orders with at most three levels is a written proof in
research/apart/simplest_parts.md and is not in this file.

Known: Rival and Urrutia (1988) study the same question for convex figures. Not covered: parts that
shift before they leave. With such parts every order is possible at the level of rules (OutSets.lean).
-/

open FiveRegions

namespace StraightPulls

/-! ### Parts, frames and straight pulls -/

abbrev Cell := Int × Int × Int

inductive Axis | x | y | z
deriving DecidableEq

/-- A direction is an axis together with forward (`true`) or backward (`false`). -/
abbrev Dir := Axis × Bool

/-- The place of a cell on the plane across the axis. -/
def shadow : Axis → Cell → Pt
  | .x, c => (c.2.1, c.2.2)
  | .y, c => (c.1, c.2.2)
  | .z, c => (c.1, c.2.1)

/-- The place of a cell along the axis. -/
def place : Axis → Cell → Int
  | .x, c => c.1
  | .y, c => c.2.1
  | .z, c => c.2.2

def slide : Axis → Int → Cell → Cell
  | .x, t, c => (c.1 + t, c.2.1, c.2.2)
  | .y, t, c => (c.1, c.2.1 + t, c.2.2)
  | .z, t, c => (c.1, c.2.1, c.2.2 + t)

/-- The cell after `t` steps in direction `d`. -/
def go (d : Dir) (t : Nat) (c : Cell) : Cell := slide d.1 (if d.2 then (t : Int) else -(t : Int)) c

/-- Two cells share a face. -/
def Touch (a b : Cell) : Prop := ∃ d : Dir, b = go d 1 a

/-- A walk through cells of `A` that share faces. -/
inductive Way (A : Cell → Prop) : Cell → Cell → Prop
  | stay {a} : A a → Way A a a
  | step {a b c} : A a → Touch a b → Way A b c → Way A a c

/-- The set is one connected piece. -/
def Joined (A : Cell → Prop) : Prop := ∀ a b, A a → A b → Way A a b

/-- The set lies in some finite box. -/
def Bounded (A : Cell → Prop) : Prop :=
  ∃ N : Int, ∀ c, A c → -N ≤ c.1 ∧ c.1 ≤ N ∧ -N ≤ c.2.1 ∧ c.2.1 ≤ N ∧ -N ≤ c.2.2 ∧ c.2.2 ≤ N

/-- An assembled puzzle. Every part is a nonempty connected solid made of unit cubes, the frame is
any set of cubes, and no cube is used twice. -/
structure Kit (P : Type) where
  part : P → Cell → Prop
  frame : Cell → Prop
  filled : ∀ p, ∃ c, part p c
  joined : ∀ p, Joined (part p)
  apart : ∀ p q c, part p c → part q c → p = q
  clear : ∀ p c, part p c → ¬ frame c

variable {P : Type}

/-- With the parts of `T` at home, part `p` can slide from home in direction `d` as far as you
like. It never shares a cube with the frame or with another part of `T`. -/
def Pull (K : Kit P) (T : P → Prop) (p : P) (d : Dir) : Prop :=
  ∀ (t : Nat) (c : Cell), K.part p c → ¬ K.frame (go d t c) ∧
    ∀ q, T q → q ≠ p → ¬ K.part q (go d t c)

/-- `Out K A S`: the parts of `S` can be taken out one after the other, each by one straight pull
in one of the directions of `A`, while the others stay at home. -/
inductive Out (K : Kit P) (A : Dir → Prop) : (P → Prop) → Prop
  | none {S} : (∀ q, ¬ S q) → Out K A S
  | pull {S S'} (p : P) (d : Dir) : Out K A S → ¬ S p → A d → Pull K (fun q => ¬ S q) p d →
      (∀ q, S' q ↔ S q ∨ q = p) → Out K A S'

/-- Together with a part all parts before it are gone. -/
def Down (before : P → P → Prop) (S : P → Prop) : Prop := ∀ q p, before q p → S p → S q

/-- The puzzle follows the order: the sets that can be taken out are exactly the sets that contain
with a part all parts before it. -/
def Follows (K : Kit P) (A : Dir → Prop) (before : P → P → Prop) : Prop :=
  ∀ S, Out K A S ↔ Down before S

/-- A strict partial order. -/
structure Order (before : P → P → Prop) : Prop where
  trans : ∀ {a b c}, before a b → before b c → before a c
  irrefl : ∀ a, ¬ before a a

/-! ### Being ahead -/

def Ahead (K : Kit P) (d : Dir) (p q : P) : Prop :=
  ∃ (c : Cell) (t : Nat), K.part p c ∧ K.part q (go d t c)

theorem go_back (a : Axis) (b : Bool) (t : Nat) (c : Cell) : go (a, !b) t (go (a, b) t c) = c := by
  obtain ⟨x, y, z⟩ := c
  cases a <;> cases b <;> simp [go, slide] <;> omega

theorem ahead_flip {K : Kit P} {a : Axis} {b : Bool} {p q : P} (h : Ahead K (a, b) p q) :
    Ahead K (a, !b) q p := by
  obtain ⟨c, t, h1, h2⟩ := h
  exact ⟨_, t, h2, by rw [go_back]; exact h1⟩

theorem shadow_go (d : Dir) (t : Nat) (c : Cell) : shadow d.1 (go d t c) = shadow d.1 c := by
  obtain ⟨a, b⟩ := d
  cases a <;> rfl

theorem same_shadow {a : Axis} {c e : Cell} (h : shadow a c = shadow a e) :
    ∃ (b : Bool) (t : Nat), e = go (a, b) t c := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨u, v, w⟩ := e
  cases a <;> simp only [shadow, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · by_cases k : x ≤ u
    · exact ⟨true, (u - x).toNat, by simp [go, slide]; omega⟩
    · exact ⟨false, (x - u).toNat, by simp [go, slide]; omega⟩
  · by_cases k : y ≤ v
    · exact ⟨true, (v - y).toNat, by simp [go, slide]; omega⟩
    · exact ⟨false, (y - v).toNat, by simp [go, slide]; omega⟩
  · by_cases k : z ≤ w
    · exact ⟨true, (w - z).toNat, by simp [go, slide]; omega⟩
    · exact ⟨false, (z - w).toNat, by simp [go, slide]; omega⟩

/-- The shadow of a part. -/
def Shade (K : Kit P) (a : Axis) (p : P) (w : Pt) : Prop := ∃ c, K.part p c ∧ shadow a c = w

theorem shade_meet {K : Kit P} {a : Axis} {p q : P} {w : Pt} (h : Shade K a p w)
    (k : Shade K a q w) (b : Bool) : Ahead K (a, b) p q ∨ Ahead K (a, b) q p := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨e, he, k⟩ := k
  obtain ⟨b', t, rfl⟩ := same_shadow k.symm
  have h1 : Ahead K (a, b') p q := ⟨c, t, hc, he⟩
  cases b <;> cases b'
  · exact Or.inl h1
  · exact Or.inr (ahead_flip h1)
  · exact Or.inr (ahead_flip h1)
  · exact Or.inl h1

theorem ahead_shade {K : Kit P} {d : Dir} {p q : P} (h : Ahead K d p q) :
    ∃ w, Shade K d.1 p w ∧ Shade K d.1 q w := by
  obtain ⟨c, t, h1, h2⟩ := h
  exact ⟨_, ⟨c, h1, rfl⟩, ⟨_, h2, shadow_go d t c⟩⟩

theorem near_touch {a b : Cell} (h : Touch a b) (i : Axis) : Near (shadow i a) (shadow i b) := by
  obtain ⟨⟨j, s⟩, rfl⟩ := h
  obtain ⟨x, y, z⟩ := a
  cases i <;> cases j <;> cases s <;> simp [Near, shadow, go, slide] <;> omega

/-- The shadow of a connected part is connected. -/
theorem shade_region (K : Kit P) (a : Axis) (p : P) : Region (Shade K a p) := by
  have key : ∀ c e, Way (K.part p) c e → ∃ l, Chain (shadow a c) l ∧
      last (shadow a c) l = shadow a e ∧ ∀ w, On w (shadow a c) l → Shade K a p w := by
    intro c e h
    induction h with
    | stay h => exact ⟨[], trivial, rfl, fun w hw => by
        rcases hw with rfl | hw
        · exact ⟨_, h, rfl⟩
        · exact absurd hw (List.not_mem_nil _)⟩
    | step h t _ ih =>
      obtain ⟨l, l1, l2, l3⟩ := ih
      refine ⟨_ :: l, ⟨near_touch t a, l1⟩, l2, ?_⟩
      intro w hw
      rcases hw with rfl | hw
      · exact ⟨_, h, rfl⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact l3 _ (Or.inl rfl)
        · exact l3 _ (Or.inr hw)
  rintro _ _ ⟨c, hc, rfl⟩ ⟨e, he, rfl⟩
  exact key c e (K.joined p c e hc he)

/-! ### What following an order forces -/

section forced
variable {K : Kit P} {A : Dir → Prop} {before : P → P → Prop}

/-- Every part has a direction in which only parts before it are ahead. All parts directly before
it are ahead in this direction. -/
theorem way_out (ord : Order before) (fol : Follows K A before) (p : P) :
    ∃ d, A d ∧ (∀ q, q ≠ p → Ahead K d p q → before q p) ∧
      ∀ q, before q p → (∀ w, before q w → ¬ before w p) → Ahead K d p q := by
  have hD : Down before (fun q => before q p ∨ q = p) := by
    intro q r h hr
    rcases hr with hr | rfl
    · exact Or.inl (ord.trans h hr)
    · exact Or.inl h
  have hO := (fol _).mpr hD
  generalize hS' : (fun q => before q p ∨ q = p) = S' at hO
  cases hO with
  | none h => exact absurd (by rw [← hS']; exact Or.inr rfl) (h p)
  | @pull S _ r d h1 h2 hA h3 h4 =>
    subst hS'
    have dn := (fol _).mp h1
    have rp : r = p := by
      rcases (h4 r).mpr (Or.inr rfl) with hr | hr
      · rcases (h4 p).mp (Or.inr rfl) with hp | hp
        · exact absurd (dn r p hr hp) h2
        · exact hp.symm
      · exact hr
    subst rp
    have eqv : ∀ q, S q ↔ before q r := by
      intro q
      constructor
      · intro hq
        rcases (h4 q).mpr (Or.inl hq) with h | h
        · exact h
        · exact absurd (h ▸ hq) h2
      · intro hq
        rcases (h4 q).mp (Or.inl hq) with h | h
        · exact h
        · exact absurd (h ▸ hq) (ord.irrefl _)
    refine ⟨d, hA, ?_, ?_⟩
    · intro q hq ⟨c, t, hc, hqc⟩
      apply Classical.byContradiction
      intro n
      exact (h3 t c hc).2 q (fun s => n ((eqv q).mp s)) hq hqc
    · intro q hq cov
      apply Classical.byContradiction
      intro n
      have dn2 : Down before (fun w => before w r ∧ w ≠ q) := by
        intro u w h hw
        refine ⟨ord.trans h hw.1, ?_⟩
        rintro rfl
        exact cov w h hw.1
      have o2 := (fol _).mpr dn2
      have o3 : Out K A (fun w => (before w r ∧ w ≠ q) ∨ w = r) := by
        refine Out.pull r d o2 (fun h => ord.irrefl _ h.1) hA ?_ (fun _ => Iff.rfl)
        intro t c hc
        refine ⟨(h3 t c hc).1, ?_⟩
        intro w hw wr hwc
        by_cases e : w = q
        · subst e; exact n ⟨c, t, hc, hwc⟩
        · exact (h3 t c hc).2 w (fun s => hw ⟨(eqv w).mp s, e⟩) wr hwc
      rcases (fol _).mp o3 q r hq (Or.inr rfl) with h | h
      · exact h.2 rfl
      · subst h; exact ord.irrefl _ hq

/-- The fifteen parts of the order that has no flat drawing. Each link waits directly for its two
ends. No other two parts are comparable. -/
structure Bad (before : P → P → Prop) (v : Fin 5 → P) (e : ∀ i j : Fin 5, i < j → P) : Prop where
  ends : ∀ i j h k, before (v k) (e i j h) ↔ k = i ∨ k = j
  direct : ∀ i j h k w, before (v k) w → ¬ before w (e i j h)
  low : ∀ i j, ¬ before (v i) (v j)
  high : ∀ i j h k l g, ¬ before (e i j h) (e k l g)
  back : ∀ i j h k, ¬ before (e i j h) (v k)
  inj : ∀ i j, v i = v j → i = j
  inj' : ∀ i j h k l g, e i j h = e k l g → i = k ∧ j = l

/-- If each part uses the direction `dir p`, the ends and the links cannot share one direction. -/
theorem one_way_fails {dir : P → Dir}
    (only : ∀ p q, q ≠ p → Ahead K (dir p) p q → before q p)
    (must : ∀ p q, before q p → (∀ w, before q w → ¬ before w p) → Ahead K (dir p) p q)
    {v : Fin 5 → P} {e : ∀ i j : Fin 5, i < j → P} (bad : Bad before v e) {d : Dir}
    (hv : ∀ i, dir (v i) = d) (he : ∀ i j h, dir (e i j h) = d) : False := by
  obtain ⟨a, b⟩ := d
  have miss : ∀ p q, dir p = (a, b) → dir q = (a, b) → p ≠ q → ∀ w, Shade K a p w → Shade K a q w →
      before p q ∨ before q p := by
    intro p q hp hq n w h k
    rcases shade_meet h k b with m | m
    · exact Or.inr (only p q (Ne.symm n) (by rw [hp]; exact m))
    · exact Or.inl (only q p n (by rw [hq]; exact m))
  apply no_five (fun i => Shade K a (v i)) (fun i j w => ∃ h, Shade K a (e i j h) w)
  · intro i
    obtain ⟨c, hc⟩ := K.filled (v i)
    exact ⟨_, c, hc, rfl⟩
  · exact fun i => shade_region K a (v i)
  · intro i j h p q ⟨_, hp⟩ ⟨_, hq⟩
    obtain ⟨l, l1, l2, l3⟩ := shade_region K a (e i j h) p q hp hq
    exact ⟨l, l1, l2, fun w hw => ⟨h, l3 w hw⟩⟩
  · intro i j h
    have m := must (e i j h) (v i) ((bad.ends i j h i).mpr (Or.inl rfl)) (bad.direct i j h i)
    rw [he] at m
    obtain ⟨w, h1, h2⟩ := ahead_shade m
    exact ⟨w, h2, h, h1⟩
  · intro i j h
    have m := must (e i j h) (v j) ((bad.ends i j h j).mpr (Or.inr rfl)) (bad.direct i j h j)
    rw [he] at m
    obtain ⟨w, h1, h2⟩ := ahead_shade m
    exact ⟨w, h2, h, h1⟩
  · intro i j w h k
    apply Classical.byContradiction
    intro n
    rcases miss _ _ (hv i) (hv j) (fun x => n (bad.inj _ _ x)) w h k with m | m
    · exact bad.low _ _ m
    · exact bad.low _ _ m
  · intro k i j w h hk ⟨_, hw⟩
    by_cases n : v k = e i j h
    · exact absurd (n ▸ (bad.ends i j h i).mpr (Or.inl rfl)) (bad.low i k)
    · rcases miss _ _ (hv k) (he i j h) n w hk hw with m | m
      · exact (bad.ends i j h k).mp m
      · exact absurd m (bad.back _ _ _ _)
  · intro i j k l w h g ⟨_, h1⟩ ⟨_, h2⟩
    apply Classical.byContradiction
    intro n
    rcases miss _ _ (he i j h) (he k l g) (fun x => n (bad.inj' _ _ _ _ _ _ x)) w h1 h2 with m | m
    · exact bad.high _ _ _ _ _ _ m
    · exact bad.high _ _ _ _ _ _ m

/-- A part and a part directly before it never use opposite directions. -/
theorem opposite_fails (ord : Order before) {dir : P → Dir}
    (only : ∀ p q, q ≠ p → Ahead K (dir p) p q → before q p)
    (must : ∀ p q, before q p → (∀ w, before q w → ¬ before w p) → Ahead K (dir p) p q)
    {p q : P} (h : before q p) (cov : ∀ w, before q w → ¬ before w p) {a : Axis} {b : Bool}
    (hp : dir p = (a, b)) (hq : dir q = (a, !b)) : False := by
  have m := must p q h cov
  rw [hp] at m
  have n := only q p (by rintro rfl; exact ord.irrefl _ h) (by rw [hq]; exact ahead_flip m)
  exact ord.irrefl _ (ord.trans h n)

end forced

open Relation

/-! ### Finite lists -/

def Listed (T : Type) : Prop := ∃ l : List T, ∀ t, t ∈ l

theorem Listed.sum {S T : Type} (h : Listed S) (k : Listed T) : Listed (S ⊕ T) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  refine ⟨l.map Sum.inl ++ m.map Sum.inr, ?_⟩
  intro t
  cases t with
  | inl s => exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem _ (hl s)))
  | inr s => exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem _ (hm s)))

theorem Listed.prod {S T : Type} (h : Listed S) (k : Listed T) : Listed (S × T) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  refine ⟨l.bind (fun s => m.map (fun t => (s, t))), ?_⟩
  intro ⟨s, t⟩
  exact List.mem_bind.mpr ⟨s, hl s, List.mem_map_of_mem _ (hm t)⟩

open Classical in
theorem Listed.sub {T : Type} (h : Listed T) (p : T → Prop) : Listed {t // p t} := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l.filterMap (fun t => if k : p t then some ⟨t, k⟩ else none), ?_⟩
  intro ⟨t, k⟩
  exact List.mem_filterMap.mpr ⟨t, hl t, by simp [k]⟩

theorem listed_fin : ∀ n, Listed (Fin n)
  | 0 => ⟨[], fun t => t.elim0⟩
  | n + 1 => by
    obtain ⟨l, hl⟩ := listed_fin n
    refine ⟨0 :: l.map Fin.succ, ?_⟩
    intro t
    cases t using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (hl i))

open Classical in
/-- There are finitely many maps between finite types. -/
theorem Listed.maps {S T : Type} (h : Listed S) (k : Listed T) (t0 : T) : Listed (S → T) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  have key : ∀ l : List S, ∃ L : List (S → T), ∀ f : S → T, ∃ g : S → T, g ∈ L ∧ ∀ s, s ∈ l → g s = f s := by
    intro l
    induction l with
    | nil => exact ⟨[fun _ => t0], fun f => ⟨_, List.mem_cons_self _ _, fun s h => absurd h (List.not_mem_nil _)⟩⟩
    | cons a l ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨L.bind (fun g => m.map (fun t => fun s => if s = a then t else g s)), ?_⟩
      intro f
      obtain ⟨g, hg, e⟩ := hL f
      refine ⟨_, List.mem_bind.mpr ⟨g, hg, List.mem_map_of_mem _ (hm (f a))⟩, ?_⟩
      intro s hs
      by_cases q : s = a
      · simp [q]
      · simp only [q, if_false]
        rcases List.mem_cons.mp hs with h | h
        · exact absurd h q
        · exact e s h
  obtain ⟨L, hL⟩ := key l
  refine ⟨L, fun f => ?_⟩
  obtain ⟨g, hg, e⟩ := hL f
  have : g = f := funext fun s => e s (hl s)
  exact this ▸ hg

open Classical in
/-- The members of a finite type can be numbered. -/
theorem numbered {T : Type} (h : Listed T) :
    ∃ (n : Nat) (f : T → Nat), (∀ t, f t < n) ∧ ∀ s t, f s = f t → s = t := by
  obtain ⟨l, hl⟩ := h
  have key : ∀ l : List T, ∃ (n : Nat) (f : T → Nat), (∀ t, t ∈ l → f t < n) ∧
      ∀ s t, s ∈ l → t ∈ l → f s = f t → s = t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ => 0, fun t h => absurd h (List.not_mem_nil _),
        fun s t h => absurd h (List.not_mem_nil _)⟩
    | cons a l ih =>
      obtain ⟨n, f, h1, h2⟩ := ih
      by_cases q : a ∈ l
      · have up : ∀ t, t ∈ a :: l → t ∈ l := fun t ht => by
          rcases List.mem_cons.mp ht with h | h
          · exact h ▸ q
          · exact h
        exact ⟨n, f, fun t ht => h1 t (up t ht), fun s t hs ht => h2 s t (up s hs) (up t ht)⟩
      · refine ⟨n + 1, fun t => if t = a then n else f t, ?_, ?_⟩
        · intro t ht
          by_cases e : t = a
          · simp [e]
          · simp only [e, if_false]
            rcases List.mem_cons.mp ht with h | h
            · exact absurd h e
            · exact Nat.lt_succ_of_lt (h1 t h)
        · intro s t hs ht
          by_cases e : s = a <;> by_cases e' : t = a
          · intro _; rw [e, e']
          · simp only [e, e', if_true, if_false]
            rcases List.mem_cons.mp ht with h | h
            · exact absurd h e'
            · have := h1 t h; omega
          · simp only [e, e', if_true, if_false]
            rcases List.mem_cons.mp hs with h | h
            · exact absurd h e
            · have := h1 s h; omega
          · simp only [e, e', if_false]
            rcases List.mem_cons.mp hs with h | h
            · exact absurd h e
            · rcases List.mem_cons.mp ht with h' | h'
              · exact absurd h' e'
              · exact h2 s t h h'
  obtain ⟨n, f, h1, h2⟩ := key l
  exact ⟨n, f, fun t => h1 t (hl t), fun s t => h2 s t (hl s) (hl t)⟩

/-- If more than `m` times as many numbers as there are colours get a colour, then more than `m`
different numbers get the same colour. -/
theorem pigeon {C : Type} [DecidableEq C] (χ : Nat → C) (m : Nat) : ∀ (cs : List C) (S : List Nat),
    S.Nodup → (∀ s, s ∈ S → χ s ∈ cs) → cs.length * m < S.length →
    ∃ c, ∃ S' : List Nat, S'.Nodup ∧ m < S'.length ∧ ∀ s, s ∈ S' → s ∈ S ∧ χ s = c
  | [], S, _, h, k => by
    cases S with
    | nil => simp at k
    | cons s S => exact absurd (h s (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | c :: cs, S, nd, h, k => by
    by_cases big : m < (S.filter (fun s => χ s = c)).length
    · refine ⟨c, _, nd.sublist (List.filter_sublist _), big, ?_⟩
      intro s hs
      have := List.mem_filter.mp hs
      exact ⟨this.1, by simpa using this.2⟩
    · have split : ∀ S : List Nat, S.length = (S.filter (fun s => χ s = c)).length +
          (S.filter (fun s => ¬ χ s = c)).length := by
        intro S
        induction S with
        | nil => rfl
        | cons s S ih => by_cases e : χ s = c <;> simp [e] <;> simp at ih <;> omega
      obtain ⟨c', S', h1, h2, h3⟩ := pigeon χ m cs (S.filter (fun s => ¬ χ s = c))
        (nd.sublist (List.filter_sublist _)) (by
          intro s hs
          have hs := List.mem_filter.mp hs
          rcases List.mem_cons.mp (h s hs.1) with e | e
          · simp [e] at hs
          · exact e) (by
          have := split S
          rw [List.length_cons, Nat.succ_mul] at k
          omega)
      exact ⟨c', S', h1, h2, fun s hs => ⟨(List.mem_filter.mp (h3 s hs).1).1, (h3 s hs).2⟩⟩

theorem nodup_get {S : List Nat} (h : S.Nodup) {i j : Nat} (hi : i < S.length) (hj : j < S.length)
    (e : S[i] = S[j]) : i = j := by
  have h := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact absurd e (h i j hi hj l)
  · exact l
  · exact absurd e.symm (h j i hj hi l)

/-! ### Arrows between levels -/

/-- Finitely many parts on levels, and arrows that go up. An arrow from `u` to `v` says that `v` has
to wait for `u`. -/
structure Pic where
  V : Type
  fin : Listed V
  lev : V → Nat
  four : ∀ v, lev v < 4
  arr : V → V → Prop
  up : ∀ {u v}, arr u v → lev u < lev v

/-- The order that the arrows make. -/
def Pic.lt (P : Pic) : P.V → P.V → Prop := TransGen P.arr

theorem Pic.lt_lev (P : Pic) {u v : P.V} (h : P.lt u v) : P.lev u < P.lev v := by
  induction h with
  | single h => exact P.up h
  | tail _ h ih => exact Nat.lt_trans ih (P.up h)

theorem Pic.order (P : Pic) : Order P.lt :=
  ⟨fun h k => TransGen.trans h k, fun _ h => Nat.lt_irrefl _ (P.lt_lev h)⟩

/-- A true copy of `Q` inside `P`. Nothing of `P` outside the copy lies between two of its parts. -/
structure Copy (Q P : Pic) where
  f : Q.V → P.V
  inj : ∀ u v, f u = f v → u = v
  lev : ∀ v, P.lev (f v) = Q.lev v
  arr : ∀ {u v}, Q.arr u v → P.arr (f u) (f v)
  back : ∀ {u v}, P.lt (f u) (f v) → Q.lt u v
  between : ∀ {u v y}, P.lt (f u) y → P.lt y (f v) → ∃ w, y = f w

def Copy.trans {Q P R : Pic} (φ : Copy Q P) (ψ : Copy P R) : Copy Q R where
  f := fun v => ψ.f (φ.f v)
  inj := fun u v h => φ.inj u v (ψ.inj _ _ h)
  lev := fun v => (ψ.lev _).trans (φ.lev v)
  arr := fun h => ψ.arr (φ.arr h)
  back := fun h => φ.back (ψ.back h)
  between := by
    intro u v y h k
    obtain ⟨w, rfl⟩ := ψ.between h k
    obtain ⟨x, rfl⟩ := φ.between (ψ.back h) (ψ.back k)
    exact ⟨x, rfl⟩

def Copy.self (Q : Pic) : Copy Q Q :=
  ⟨id, fun _ _ h => h, fun _ => rfl, fun h => h, fun h => h, fun {_ _ y} _ _ => ⟨y, rfl⟩⟩

/-! ### Gluing copies along one level -/

section glue
variable (P : Pic) (k N : Nat)

/-- Ways to send the parts of level `k` to different new parts. -/
def Glue : Type := {f : P.V → Fin N // ∀ u v, P.lev u = k → P.lev v = k → f u = f v → u = v}

open Classical in
noncomputable def put (f : Glue P k N) (v : P.V) : Fin N ⊕ (Glue P k N × P.V) :=
  if P.lev v = k then Sum.inl (f.1 v) else Sum.inr (f, v)

variable {P k N}

theorem put_inl {f : Glue P k N} {v : P.V} (h : P.lev v = k) : put P k N f v = Sum.inl (f.1 v) := by
  simp [put, h]

theorem put_inr {f : Glue P k N} {v : P.V} (h : P.lev v ≠ k) : put P k N f v = Sum.inr (f, v) := by
  simp [put, h]

theorem put_inj {f : Glue P k N} {u v : P.V} (h : put P k N f u = put P k N f v) : u = v := by
  by_cases a : P.lev u = k <;> by_cases b : P.lev v = k
  · rw [put_inl a, put_inl b] at h
    exact f.2 u v a b (Sum.inl.inj h)
  · rw [put_inl a, put_inr b] at h; exact nomatch h
  · rw [put_inr a, put_inl b] at h; exact nomatch h
  · rw [put_inr a, put_inr b] at h
    exact (Prod.mk.inj (Sum.inr.inj h)).2

/-- Off level `k` a part belongs to one copy only. -/
theorem put_same {f g : Glue P k N} {u v : P.V} (h : put P k N f u = put P k N g v)
    (n : P.lev u ≠ k) : f = g ∧ u = v := by
  by_cases b : P.lev v = k
  · rw [put_inr n, put_inl b] at h; exact nomatch h
  · rw [put_inr n, put_inr b] at h
    exact Prod.mk.inj (Sum.inr.inj h)

def glueLev : Fin N ⊕ (Glue P k N × P.V) → Nat
  | .inl _ => k
  | .inr (_, v) => P.lev v

theorem glueLev_put (f : Glue P k N) (v : P.V) : glueLev (put P k N f v) = P.lev v := by
  by_cases h : P.lev v = k
  · rw [put_inl h, h]; rfl
  · rw [put_inr h]; rfl

/-- The parts of level `k` are replaced by `N` new ones, and every way to send the old parts to
different new ones gives one copy of the rest. -/
noncomputable def glue (P : Pic) (k N : Nat) (hk : k < 4) (hN : 0 < N) : Pic where
  V := Fin N ⊕ (Glue P k N × P.V)
  fin := (listed_fin N).sum (((P.fin.maps (listed_fin N) ⟨0, hN⟩).sub _).prod P.fin)
  lev := glueLev
  four := fun v => by
    cases v with
    | inl _ => exact hk
    | inr v => exact P.four v.2
  arr := fun a b => ∃ f u v, a = put P k N f u ∧ b = put P k N f v ∧ P.arr u v
  up := by
    rintro _ _ ⟨f, u, v, rfl, rfl, h⟩
    rw [glueLev_put, glueLev_put]
    exact P.up h

variable {hk : k < 4} {hN : 0 < N}

theorem above {f : Glue P k N} {y : (glue P k N hk hN).V} {v : P.V} (hv : k < P.lev v)
    (h : (glue P k N hk hN).lt y (put P k N f v)) (hy : k ≤ glueLev y) :
    ∃ w, y = put P k N f w ∧ P.lt w v := by
  generalize hz : put P k N f v = z at h
  induction h generalizing v with
  | single h =>
    obtain ⟨g, a, b, rfl, rfl, ab⟩ := h
    obtain ⟨rfl, rfl⟩ := put_same hz (Nat.ne_of_gt hv)
    exact ⟨a, rfl, .single ab⟩
  | @tail b c h1 h2 ih =>
    obtain ⟨g, a, b, rfl, rfl, ab⟩ := h2
    obtain ⟨rfl, rfl⟩ := put_same hz (Nat.ne_of_gt hv)
    have l := (glue P k N hk hN).lt_lev h1
    have e : (glue P k N hk hN).lev (put P k N f a) = P.lev a := glueLev_put f a
    rw [e] at l
    obtain ⟨w, rfl, h⟩ := ih (Nat.lt_of_le_of_lt hy l) rfl
    exact ⟨w, rfl, h.tail ab⟩

theorem below {f : Glue P k N} {y : (glue P k N hk hN).V} {u : P.V} (hu : P.lev u < k)
    (h : (glue P k N hk hN).lt (put P k N f u) y) (hy : glueLev y ≤ k) :
    ∃ w, y = put P k N f w ∧ P.lt u w := by
  induction h with
  | single h =>
    obtain ⟨g, a, b, e, rfl, ab⟩ := h
    obtain ⟨rfl, rfl⟩ := put_same e (Nat.ne_of_lt hu)
    exact ⟨b, rfl, .single ab⟩
  | tail h1 h2 ih =>
    obtain ⟨g, a, b, rfl, rfl, ab⟩ := h2
    rw [glueLev_put] at hy
    have la : P.lev a < k := Nat.lt_of_lt_of_le (P.up ab) hy
    obtain ⟨w, e, h⟩ := ih (by rw [glueLev_put]; exact Nat.le_of_lt la)
    obtain ⟨rfl, rfl⟩ := put_same e (Nat.ne_of_lt la)
    exact ⟨b, rfl, h.tail ab⟩

theorem across {f : Glue P k N} {u v : P.V} (hu : P.lev u < k) (hv : k < P.lev v)
    (h : (glue P k N hk hN).lt (put P k N f u) (put P k N f v)) : P.lt u v := by
  generalize hz : put P k N f v = z at h
  have key : ∀ z, (glue P k N hk hN).lt (put P k N f u) z → k < glueLev z →
      (∃ w, z = put P k N f w ∧ P.lt u w) ∨
        ∃ x, P.lt u x ∧ P.lev x = k ∧ (glue P k N hk hN).lt (put P k N f x) z := by
    intro z h hl
    induction h with
    | single h =>
      obtain ⟨g, a, b, e, rfl, ab⟩ := h
      obtain ⟨rfl, rfl⟩ := put_same e (Nat.ne_of_lt hu)
      exact Or.inl ⟨b, rfl, .single ab⟩
    | @tail b c h1 h2 ih =>
      rcases Nat.lt_trichotomy (glueLev b) k with l | l | l
      · obtain ⟨g, a, b, rfl, rfl, ab⟩ := h2
        obtain ⟨w, e, h⟩ := below hu h1 (Nat.le_of_lt l)
        rw [glueLev_put] at l
        obtain ⟨rfl, rfl⟩ := put_same e (Nat.ne_of_lt l)
        exact Or.inl ⟨b, rfl, h.tail ab⟩
      · obtain ⟨w, rfl, h⟩ := below hu h1 (Nat.le_of_eq l)
        rw [glueLev_put] at l
        exact Or.inr ⟨w, h, l, .single h2⟩
      · rcases ih l with ⟨w, rfl, h⟩ | ⟨x, h, e, h'⟩
        · obtain ⟨g, a, b, e, rfl, ab⟩ := h2
          rw [glueLev_put] at l
          obtain ⟨rfl, rfl⟩ := put_same e (Nat.ne_of_gt l)
          exact Or.inl ⟨b, rfl, h.tail ab⟩
        · exact Or.inr ⟨x, h, e, h'.tail h2⟩
  subst hz
  rcases key _ h (by rw [glueLev_put]; exact hv) with ⟨w, e, h⟩ | ⟨x, h, e, h'⟩
  · rw [put_inj e]; exact h
  · obtain ⟨w, e', k'⟩ := above hv h' (by rw [glueLev_put, e]; exact Nat.le_refl _)
    rw [← put_inj e'] at k'
    exact TransGen.trans h k'

noncomputable def glueCopy (f : Glue P k N) : Copy P (glue P k N hk hN) :=
  have back : ∀ {u v}, (glue P k N hk hN).lt (put P k N f u) (put P k N f v) → P.lt u v := by
    intro u v h
    have l := (glue P k N hk hN).lt_lev h
    have e : ∀ v, (glue P k N hk hN).lev (put P k N f v) = P.lev v := glueLev_put f
    rw [e, e] at l
    by_cases a : P.lev u < k
    · by_cases b : P.lev v ≤ k
      · obtain ⟨w, e, h⟩ := below a h (by rw [glueLev_put]; exact b)
        rw [put_inj e]; exact h
      · exact across a (Nat.lt_of_not_le b) h
    · obtain ⟨w, e, h⟩ := above (by omega) h (by rw [glueLev_put]; omega)
      rw [put_inj e]; exact h
  { f := put P k N f
    inj := fun _ _ => put_inj
    lev := glueLev_put f
    arr := fun h => ⟨f, _, _, rfl, rfl, h⟩
    back := back
    between := by
      intro u v y h h'
      have e : ∀ v, (glue P k N hk hN).lev (put P k N f v) = P.lev v := glueLev_put f
      have l1 := (glue P k N hk hN).lt_lev h
      have l2 := (glue P k N hk hN).lt_lev h'
      rw [e] at l1 l2
      by_cases a : glueLev y ≤ k
      · by_cases b : P.lev u < k
        · obtain ⟨w, e, _⟩ := below b h a
          exact ⟨w, e⟩
        · have : (glue P k N hk hN).lev y = glueLev y := rfl
          omega
      · have : (glue P k N hk hN).lev y = glueLev y := rfl
        obtain ⟨w, e, _⟩ := above (by omega) h' (by omega)
        exact ⟨w, e⟩ }

end glue

/-- However the parts of the glued picture get colours from a finite list, one copy has a single
colour on all of level `k`. -/
theorem glue_colour {C : Type} [DecidableEq C] (cs : List C) (hc : ∀ c, c ∈ cs) (P : Pic) (k : Nat)
    (hk : k < 4) : ∃ P' : Pic, ∀ χ : P'.V → C, ∃ (φ : Copy P P') (c : C),
      ∀ v, P.lev v = k → χ (φ.f v) = c := by
  obtain ⟨m, num, h1, h2⟩ := numbered P.fin
  refine ⟨glue P k (cs.length * m + 1) hk (Nat.succ_pos _), ?_⟩
  intro χ
  let χ' : Nat → C := fun i => if h : i < cs.length * m + 1 then χ (Sum.inl ⟨i, h⟩) else
    χ (Sum.inl ⟨0, Nat.succ_pos _⟩)
  obtain ⟨c, S, nd, big, all⟩ := pigeon χ' m cs (List.range (cs.length * m + 1))
    (List.nodup_range _) (fun s _ => hc _) (by rw [List.length_range]; exact Nat.lt_succ_self _)
  have lt : ∀ v, num v < S.length := fun v => Nat.lt_trans (h1 v) big
  have inN : ∀ v, S[num v]'(lt v) < cs.length * m + 1 := fun v =>
    List.mem_range.mp (all _ (List.getElem_mem _ _ (lt v))).1
  refine ⟨glueCopy ⟨fun v => ⟨S[num v]'(lt v), inN v⟩, ?_⟩, c, ?_⟩
  · intro u v _ _ e
    exact h2 u v (nodup_get nd (lt u) (lt v) (Fin.mk.inj e))
  · intro v hv
    show χ (put P k _ _ v) = c
    rw [put_inl hv]
    have := (all _ (List.getElem_mem _ _ (lt v))).2
    simp only [χ', inN v, dif_pos] at this
    exact this

/-- One finite picture contains, for every colouring, a copy of `Q` in which every level has a
single colour. -/
theorem all_levels {C : Type} [DecidableEq C] (cs : List C) (hc : ∀ c, c ∈ cs) (Q : Pic) :
    ∃ P : Pic, ∀ χ : P.V → C, ∃ φ : Copy Q P, ∃ col : Nat → C, ∀ v, χ (φ.f v) = col (Q.lev v) := by
  have key : ∀ n, n ≤ 4 → ∃ P : Pic, ∀ χ : P.V → C, ∃ φ : Copy Q P, ∀ k, k < n →
      ∃ c, ∀ v, Q.lev v = k → χ (φ.f v) = c := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨Q, fun _ => ⟨Copy.self Q, fun k h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨P, hP⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨P', hP'⟩ := glue_colour cs hc P n hn
      refine ⟨P', fun χ => ?_⟩
      obtain ⟨ψ, c, h1⟩ := hP' χ
      obtain ⟨φ, h2⟩ := hP (fun v => χ (ψ.f v))
      refine ⟨φ.trans ψ, fun k hk => ?_⟩
      by_cases e : k = n
      · exact ⟨c, fun v hv => h1 _ (by rw [φ.lev, hv, e])⟩
      · exact h2 k (by omega)
  obtain ⟨P, hP⟩ := key 4 (Nat.le_refl _)
  refine ⟨P, fun χ => ?_⟩
  obtain ⟨φ, h⟩ := hP χ
  by_cases e : ∃ _ : Q.V, True
  · obtain ⟨v0, _⟩ := e
    refine ⟨φ, fun k => if hk : k < 4 then (h k hk).choose else χ (φ.f v0), fun v => ?_⟩
    simp only [Q.four v, dif_pos]
    exact (h _ (Q.four v)).choose_spec v rfl
  · by_cases e' : ∃ _ : C, True
    · exact ⟨φ, fun _ => e'.choose, fun v => absurd ⟨v, trivial⟩ e⟩
    · obtain ⟨c, _⟩ := h 0 (by decide)
      exact absurd ⟨c, trivial⟩ e'

/-! ### The order on fifteen parts -/

/-- Ten links, one for every two of five ends. -/
abbrev Link := {t : Fin 5 × Fin 5 // t.1 < t.2}

/-- Five ends and ten links. -/
abbrev Fifteen := Fin 5 ⊕ Link

/-- A link waits for its two ends, and nothing else waits. -/
def waits : Fifteen → Fifteen → Prop
  | .inl a, .inr t => a = t.1.1 ∨ a = t.1.2
  | _, _ => False

theorem waits_two {a b c : Fifteen} (h : waits a b) (k : waits b c) : False := by
  cases a <;> cases b <;> cases c <;> first | exact h | exact k

theorem waits_order : Order waits :=
  ⟨fun h k => (waits_two h k).elim, fun a h => by cases a <;> exact h⟩

def link (i j : Fin 5) (h : i < j) : Fifteen := .inr ⟨(i, j), h⟩

theorem waits_bad : Bad waits Sum.inl link where
  ends := fun _ _ _ _ => Iff.rfl
  direct := fun _ _ _ _ _ h k => waits_two h k
  low := fun _ _ h => h
  high := fun _ _ _ _ _ _ h => h
  back := fun _ _ _ _ h => h
  inj := fun _ _ h => Sum.inl.inj h
  inj' := fun _ _ _ _ _ _ h => Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj h))

/-- **One direction.** Five parts can leave at any time, and each of ten others waits for two of
them. No connected solids do this with straight pulls in one direction. -/
theorem one_direction_fails (d : Dir) : ¬ ∃ K : Kit Fifteen, Follows K (· = d) waits := by
  rintro ⟨K, fol⟩
  have h := way_out waits_order fol
  exact one_way_fails (dir := fun _ => d)
    (fun p q n a => by obtain ⟨_, rfl, h1, _⟩ := h p; exact h1 q n a)
    (fun p q b c => by obtain ⟨_, rfl, _, h2⟩ := h p; exact h2 q b c) waits_bad
    (fun _ => rfl) (fun _ _ _ => rfl)

/-! ### An order with four levels -/

/-- Two different levels out of four. -/
abbrev Levels := {s : Fin 4 × Fin 4 // s.1 < s.2}

/-- Six separate copies of the order on fifteen parts, one for every two levels. -/
def six : Pic where
  V := Levels × Fifteen
  fin := (((listed_fin 4).prod (listed_fin 4)).sub _).prod
    ((listed_fin 5).sum (((listed_fin 5).prod (listed_fin 5)).sub _))
  lev := fun v => match v.2 with
    | .inl _ => v.1.1.1.1
    | .inr _ => v.1.1.2.1
  four := by
    rintro ⟨s, _ | _⟩
    · exact s.1.1.2
    · exact s.1.2.2
  arr := fun u v => u.1 = v.1 ∧ waits u.2 v.2
  up := by
    rintro ⟨s, u⟩ ⟨r, v⟩ ⟨rfl, h⟩
    cases u <;> cases v <;> first | exact s.2 | exact h.elim

theorem six_lt {u v : six.V} : six.lt u v ↔ u.1 = v.1 ∧ waits u.2 v.2 := by
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih => exact (waits_two ih.2 h.2).elim
  · exact fun h => .single h

theorem six_bad (s : Levels) :
    Bad six.lt (fun i => (s, Sum.inl i)) (fun i j h => (s, link i j h)) where
  ends := fun _ _ _ _ => six_lt.trans ⟨fun x => x.2, fun x => ⟨rfl, x⟩⟩
  direct := fun _ _ _ _ _ h k => waits_two (six_lt.mp h).2 (six_lt.mp k).2
  low := fun _ _ h => (six_lt.mp h).2
  high := fun _ _ _ _ _ _ h => (six_lt.mp h).2
  back := fun _ _ _ _ h => (six_lt.mp h).2
  inj := fun _ _ h => Sum.inl.inj (Prod.mk.inj h).2
  inj' := fun _ _ _ _ _ _ h => Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj (Prod.mk.inj h).2))

theorem Copy.lt {Q P : Pic} (φ : Copy Q P) {u v : Q.V} (h : Q.lt u v) : P.lt (φ.f u) (φ.f v) := by
  induction h with
  | single h => exact .single (φ.arr h)
  | tail _ h ih => exact ih.tail (φ.arr h)

theorem Copy.bad {Q P : Pic} (φ : Copy Q P) {v : Fin 5 → Q.V} {e : ∀ i j : Fin 5, i < j → Q.V}
    (b : Bad Q.lt v e) : Bad P.lt (fun i => φ.f (v i)) (fun i j h => φ.f (e i j h)) where
  ends := fun i j h k => ⟨fun x => (b.ends i j h k).mp (φ.back x),
    fun x => φ.lt ((b.ends i j h k).mpr x)⟩
  direct := fun i j h k w x y => by
    obtain ⟨w, rfl⟩ := φ.between x y
    exact b.direct i j h k w (φ.back x) (φ.back y)
  low := fun i j h => b.low i j (φ.back h)
  high := fun i j h k l g x => b.high i j h k l g (φ.back x)
  back := fun i j h k x => b.back i j h k (φ.back x)
  inj := fun i j h => b.inj i j (φ.inj _ _ h)
  inj' := fun i j h k l g x => b.inj' i j h k l g (φ.inj _ _ x)

def dirs : List Dir := [(.x, true), (.y, true), (.z, true), (.x, false), (.y, false), (.z, false)]

theorem all_dirs : ∀ d : Dir, d ∈ dirs := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Among four levels two use the same axis. -/
theorem two_share (c : Nat → Dir) : ∃ s : Levels, (c s.1.1.1).1 = (c s.1.2.1).1 := by
  apply Classical.byContradiction
  intro n
  have ne : ∀ i j : Fin 4, i < j → (c i.1).1 ≠ (c j.1).1 := fun i j h e => n ⟨⟨(i, j), h⟩, e⟩
  have h1 := ne 0 1 (by decide)
  have h2 := ne 0 2 (by decide)
  have h3 := ne 0 3 (by decide)
  have h4 := ne 1 2 (by decide)
  have h5 := ne 1 3 (by decide)
  have h6 := ne 2 3 (by decide)
  revert h1 h2 h3 h4 h5 h6
  generalize (c (0 : Fin 4).1).1 = x0
  generalize (c (1 : Fin 4).1).1 = x1
  generalize (c (2 : Fin 4).1).1 = x2
  generalize (c (3 : Fin 4).1).1 = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

/-- **Four levels can be too many.** There is a finite order with four levels that no connected
solids follow with straight pulls along the axes, whatever frame and whichever of the six
directions are allowed. -/
theorem four_levels_fail : ∃ (P : Type) (before : P → P → Prop) (lev : P → Nat),
    Listed P ∧ Order before ∧ (∀ q p, before q p → lev q < lev p) ∧ (∀ p, lev p < 4) ∧
    ∀ (K : Kit P) (A : Dir → Prop), ¬ Follows K A before := by
  obtain ⟨P, hP⟩ := all_levels dirs all_dirs six
  refine ⟨P.V, P.lt, P.lev, P.fin, P.order, fun _ _ => P.lt_lev, P.four, ?_⟩
  intro K A fol
  have h := way_out P.order fol
  have only : ∀ p q, q ≠ p → Ahead K (h p).choose p q → P.lt q p := fun p => (h p).choose_spec.2.1
  have must : ∀ p q, P.lt q p → (∀ w, P.lt q w → ¬ P.lt w p) → Ahead K (h p).choose p q :=
    fun p => (h p).choose_spec.2.2
  obtain ⟨φ, col, hc⟩ := hP (fun p => (h p).choose)
  obtain ⟨s, e⟩ := two_share col
  have bad := φ.bad (six_bad s)
  have lo : ∀ i, (h (φ.f (s, Sum.inl i))).choose = col s.1.1.1 := fun i => hc (s, Sum.inl i)
  have hi : ∀ i j g, (h (φ.f (s, link i j g))).choose = col s.1.2.1 := fun i j g =>
    hc (s, link i j g)
  by_cases same : col s.1.1.1 = col s.1.2.1
  · exact one_way_fails only must bad lo (fun i j g => (hi i j g).trans same.symm)
  · have g : (0 : Fin 5) < 1 := by decide
    have opp : col s.1.1.1 = ((col s.1.2.1).1, !(col s.1.2.1).2) := by
      revert e same
      generalize col s.1.1.1 = d1
      generalize col s.1.2.1 = d2
      obtain ⟨a, b⟩ := d1
      obtain ⟨a', b'⟩ := d2
      rintro rfl
      cases b <;> cases b' <;> simp
    exact opposite_fails P.order only must ((bad.ends 0 1 g 0).mpr (Or.inl rfl))
      (bad.direct 0 1 g 0) (hi 0 1 g) ((lo 0).trans opp)

end StraightPulls
